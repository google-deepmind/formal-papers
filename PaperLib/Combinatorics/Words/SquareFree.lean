module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Algebra.FreeMonoid.Basic

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

/-!
# Square-Free Words, Lothaire's Coding, and Brandenburg's Ternary Growth Bounds

This module develops finite and infinite square-free words (`List.IsSquareFree`,
`InfiniteWord.IsSquareFree`), the complete classification of binary square-free words,
Lothaire's overlap-free-to-square-free coding connecting `TauCeti.thueMorse` to infinite ternary
square-free words, exact small-length ternary square-free enumeration via `Equiv.Perm (Fin 3)`
symmetry, and Brandenburg's exponential lower and upper bounds (`6 * 1.032 ^ n` and
`6 * 1.379 ^ n`) via Brinkhuis's 18-uniform morphism and a 34-state suffix-transfer witness.

## Main declarations

- `List.IsSquareFree`, `InfiniteWord.IsSquareFree`,
  `InfiniteWord.isSquareFree_iff_forall_infPrefix`.
- `List.binarySquareFreeWords`, `List.length_le_three_of_isSquareFree_fin_two`,
  `List.isSquareFree_fin_two_iff_mem`, `List.length_le_three_of_isSquareFree`.
- `List.lothaireMorph`, `List.lothaireMap`, `List.isSquareFree_of_overlapFree_lothaireMap`,
  `List.ternarySquareFreeInf`, `List.isSquareFree_ternarySquareFreeInf`,
  `List.ternarySquareFreeInfAlt`, `List.isSquareFree_ternarySquareFreeInfAlt`.
- `List.ternarySquareFreeWords`, `List.ternarySquareFreeCount`, `List.ternarySquareFreeWords01`,
  `List.brinkhuisW0`, `List.brinkhuisW1`, `List.brinkhuisSubst`,
  `List.ternarySquareFreeCount_lower_bound`, `List.ternarySquareFreeCount_upper_bound`.

## References

* Duaa Abdullah, Jasem Hamoud, *Dynamic and Programmatic Analysis of Fibonacci Word Density*,
  arXiv:2504.04087 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

section SquareFreeBasic

variable {α β : Type*}
/-- A finite word `w : List α` is square-free if it contains no nonempty contiguous square
`u ++ u` as an infix. -/
def IsSquareFree (w : List α) : Prop := ∀ u : List α, u ≠ [] → ¬ (u ++ u <:+: w)
lemma isSquareFree_def (w : List α) :
    IsSquareFree w = ∀ u : List α, u ≠ [] → ¬ (u ++ u <:+: w) := rfl
@[simp, grind =] lemma isSquareFree_iff {w : List α} :
    IsSquareFree w ↔ ∀ u : List α, u ≠ [] → ¬ (u ++ u <:+: w) := Iff.rfl
/-- The empty word `[]` is square-free. -/
lemma isSquareFree_nil : IsSquareFree ([] : List α) := fun _ hu ⟨_, _, hst⟩ ↦
  hu (append_eq_nil_iff.mp (append_eq_nil_iff.mp (append_eq_nil_iff.mp hst).1).2).1
/-- Every single-letter word `[a]` is square-free. -/
lemma isSquareFree_singleton (a : α) : IsSquareFree [a] := fun u hu h ↦ by
  have hlen := h.length_le; have hpos := length_pos_of_ne_nil hu
  simp only [length_append, length_singleton] at hlen; omega
/-- Factor closure: every infix of a square-free word is square-free. -/
lemma IsSquareFree.of_infix {v w : List α} (hvw : v <:+: w) (hw : IsSquareFree w) :
    IsSquareFree v := fun u hu huv ↦ hw u hu (huv.trans hvw)
/-- Reversal preserves square-freeness. -/
lemma IsSquareFree.reverse {w : List α} (hw : IsSquareFree w) : IsSquareFree w.reverse := by
  intro u hu huv; have hrev : (u ++ u).reverse <:+: w.reverse.reverse := reverse_infix.mpr huv
  rw [reverse_append, reverse_reverse] at hrev
  exact hw u.reverse (by simpa only [ne_eq, reverse_eq_nil_iff] using hu) hrev
/-- Mapping a square-free word along an injective function preserves square-freeness. -/
lemma IsSquareFree.map_of_injective {f : α → β} (hf : Function.Injective f) {w : List α}
    (hw : IsSquareFree w) : IsSquareFree (w.map f) := by
  intro v hv ⟨s, t, hst⟩
  obtain ⟨st', t', rfl, heq1, _⟩ := map_eq_append_iff.mp hst.symm
  obtain ⟨s', uu', rfl, _, heq2⟩ := map_eq_append_iff.mp heq1
  obtain ⟨u₁, u₂, rfl, hu1, hu2⟩ := map_eq_append_iff.mp heq2
  have hu12 : u₁ = u₂ := map_injective_iff.mpr hf (hu1.trans hu2.symm); subst hu12
  exact hw u₁ (by rintro rfl; exact hv (by simpa using hu1.symm)) ⟨s', t', by simp [append_assoc]⟩
/-- Pulling back a square-free word along any letterwise map preserves square-freeness. -/
lemma IsSquareFree.of_map {f : α → β} {w : List α} (hw : IsSquareFree (w.map f)) :
    IsSquareFree w := fun u hu huv ↦
  hw (u.map f) (by simpa only [ne_eq, map_eq_nil_iff] using hu)
    (by simpa only [← map_append] using huv.map f)
/-- Mapping along an injective function preserves and reflects square-freeness. -/
lemma isSquareFree_map_iff_of_injective {f : α → β} (hf : Function.Injective f) {w : List α} :
    IsSquareFree (w.map f) ↔ IsSquareFree w :=
  ⟨IsSquareFree.of_map, IsSquareFree.map_of_injective hf⟩
/-- Bounded-index characterization of `IsSquareFree`: no nonempty block of length `l` repeats
immediately at `i` with `i + 2 * l ≤ w.length`. -/
lemma isSquareFree_iff_forall_indices {w : List α} : IsSquareFree w ↔
      ∀ i < w.length, ∀ l < w.length / 2 + 1, 0 < l → i + 2 * l ≤ w.length →
        (w.drop i).take l ≠ (w.drop (i + l)).take l := by
  constructor
  · intro hw i _ l _ hl hlen heq
    let u := (w.drop i).take l
    have hulen : u.length = l := length_take_of_le (by rw [length_drop]; omega)
    have hu_eq : u ++ u = (w.drop i).take (2 * l) := by
      have hsplit : (w.drop i).take (2 * l) =
          ((w.drop i).take (2 * l)).take l ++ ((w.drop i).take (2 * l)).drop l :=
        (take_append_drop l _).symm
      rw [hsplit, take_take, Nat.min_eq_left (by omega), drop_take, drop_drop,
        show 2 * l - l = l by omega, ← heq]
    exact hw u (ne_nil_of_length_pos (by omega))
      (hu_eq ▸ (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix)
  · intro h u hu ⟨s, t, hst⟩
    have hlen_w : w.length = s.length + 2 * u.length + t.length := by
      have := congrArg length hst; simp only [length_append] at this; omega
    have hl_pos : 0 < u.length := length_pos_of_ne_nil hu
    have h2u : 2 * u.length ≤ w.length := by omega
    have heq : (w.drop s.length).take u.length = (w.drop (s.length + u.length)).take u.length := by
      rw [← hst]
      have h1 : ((s ++ (u ++ u) ++ t).drop s.length).take u.length = u := by
        rw [append_assoc, drop_left, append_assoc, take_left]
      have h2 : ((s ++ (u ++ u) ++ t).drop (s.length + u.length)).take u.length = u := by
        rw [append_assoc, ← drop_drop, drop_left, append_assoc, drop_left, take_left]
      exact h1.trans h2.symm
    exact h s.length (by omega) u.length (by omega) hl_pos (by omega) heq
/-- Decidability of `List.IsSquareFree w` when `α` has decidable equality, decided via bounded
indices `i, l` with `i + 2 * l ≤ w.length` and `0 < l`. -/
instance instDecidableIsSquareFree [DecidableEq α] (w : List α) : Decidable (IsSquareFree w) :=
  decidable_of_iff _ isSquareFree_iff_forall_indices.symm
private def listPrefixEq [DecidableEq α] : ℕ → List α → List α → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _ :: _, [] => false
  | k + 1, x :: xs, y :: ys => decide (x = y) && listPrefixEq k xs ys
private lemma listPrefixEq_eq_true_iff [DecidableEq α] : ∀ (k : ℕ) (xs ys : List α),
      listPrefixEq k xs ys = true ↔ k ≤ xs.length ∧ k ≤ ys.length ∧ xs.take k = ys.take k
  | 0, _, _ => by simp [listPrefixEq]
  | _ + 1, [], _ => by simp [listPrefixEq]
  | _ + 1, _ :: _, [] => by simp [listPrefixEq]
  | k + 1, x :: xs, y :: ys => by
    simp only [listPrefixEq, Bool.and_eq_true, decide_eq_true_eq,
      listPrefixEq_eq_true_iff k xs ys, length_cons, take_succ_cons, cons.injEq]
    exact ⟨fun ⟨rfl, hx, hy, ht⟩ ↦ ⟨by omega, by omega, rfl, ht⟩,
      fun ⟨hx, hy, rfl, ht⟩ ↦ ⟨rfl, by omega, by omega, ht⟩⟩
private def hasPrefixSquareGo [DecidableEq α] (xs : List α) : ℕ → List α → List α → Bool
  | l, y :: ys, _ :: _ :: fast =>
      listPrefixEq l xs (y :: ys) || hasPrefixSquareGo xs (l + 1) ys fast
  | _, _, _ => false
private lemma hasPrefixSquareGo_eq_true_iff [DecidableEq α] (xs : List α) :
    ∀ (fast ys : List α) (l : ℕ), 0 < l → ys = xs.drop l → fast = xs.drop (2 * (l - 1)) →
      (hasPrefixSquareGo xs l ys fast = true ↔
        ∃ m : ℕ, l ≤ m ∧ 2 * m ≤ xs.length ∧ xs.take m = (xs.drop m).take m)
  | [], _, l, _, _, hfast => by
    have hlen : xs.length ≤ 2 * (l - 1) := by
      have := congrArg length hfast; simp only [length_nil, length_drop] at this; omega
    simp only [hasPrefixSquareGo, Bool.false_eq_true, false_iff, not_exists, not_and]; omega
  | [_], _, l, _, _, hfast => by
    have hlen : xs.length - 2 * (l - 1) ≤ 1 := by
      have := congrArg length hfast; simp only [length_cons, length_nil, length_drop] at this; omega
    simp only [hasPrefixSquareGo, Bool.false_eq_true, false_iff, not_exists, not_and]; omega
  | _ :: _ :: _, [], l, _, hys, _ => by
    have hlen : xs.length ≤ l := by
      have := congrArg length hys; simp only [length_nil, length_drop] at this; omega
    simp only [hasPrefixSquareGo, Bool.false_eq_true, false_iff, not_exists, not_and]; omega
  | a₁ :: a₂ :: fast', y :: ys', l, hl, hys, hfast => by
    have h2l : 2 * l ≤ xs.length := by
      have := congrArg length hfast; simp only [length_cons, length_drop] at this; omega
    have hys' : ys' = xs.drop (l + 1) := by
      have h1 : (y :: ys').drop 1 = ys' := rfl; rw [← h1, hys, drop_drop]
    have hfast' : fast' = xs.drop (2 * (l + 1 - 1)) := by
      have h1 : (a₁ :: a₂ :: fast').drop 2 = fast' := rfl
      rw [← h1, hfast, drop_drop]; congr 1; omega
    have ih := hasPrefixSquareGo_eq_true_iff xs fast' ys' (l + 1) (by omega) hys' hfast'
    simp only [hasPrefixSquareGo, Bool.or_eq_true, ih, listPrefixEq_eq_true_iff]
    constructor
    · rintro (⟨_, _, ht⟩ | ⟨m, hm, hm2, ht⟩)
      · exact ⟨l, le_rfl, h2l, by rwa [← hys]⟩
      · exact ⟨m, by omega, hm2, ht⟩
    · rintro ⟨m, hm, hm2, ht⟩
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact Or.inl ⟨by omega, by rw [hys, length_drop]; omega, by rwa [hys]⟩
      · exact Or.inr ⟨m, hlt, hm2, ht⟩
private def hasSquareList [DecidableEq α] : List α → Bool
  | [] => false
  | x :: xs => hasPrefixSquareGo (x :: xs) 1 xs (x :: xs) || hasSquareList xs
private lemma hasSquareList_eq_false_iff [DecidableEq α] :
    ∀ w : List α, hasSquareList w = false ↔ IsSquareFree w
  | [] => by simp [hasSquareList]
  | x :: xs => by
    have ih := hasSquareList_eq_false_iff xs; simp only [hasSquareList, Bool.or_eq_false_iff, ih]
    rw [← Bool.not_eq_true, hasPrefixSquareGo_eq_true_iff (x :: xs) (x :: xs) xs 1 Nat.zero_lt_one
      rfl rfl, isSquareFree_iff_forall_indices (w := x :: xs)]
    constructor
    · rintro ⟨h0, hxs⟩ i hi l _ hl_pos hbound heq
      cases i with
      | zero => simp only [drop_zero, Nat.zero_add] at heq hbound; exact h0 ⟨l, hl_pos, hbound, heq⟩
      | succ i' =>
        simp only [length_cons] at hi hbound
        rw [drop_succ_cons, show i' + 1 + l = i' + l + 1 by omega, drop_succ_cons] at heq
        exact (isSquareFree_iff_forall_indices.mp hxs) i' (by omega) l
          (by omega) hl_pos (by omega) heq
    · intro hw
      refine ⟨fun ⟨m, hm_pos, hm2, htake⟩ ↦ hw 0 (by simp) m (by omega) hm_pos
          (by simpa using hm2) (by simpa using htake), ?_⟩
      rw [isSquareFree_iff_forall_indices]; intro i hi l _ hl_pos hbound heq
      refine hw (i + 1) (by simp only [length_cons]; omega) l (by simp only [length_cons]; omega)
        hl_pos (by simp only [length_cons]; omega) ?_
      simpa only [drop_succ_cons, show i + 1 + l = i + l + 1 by omega] using heq

end SquareFreeBasic

end List

namespace InfiniteWord

section InfiniteSquareFree

variable {α β : Type*}
/-- A right-infinite word `w : ℕ → α` is square-free if no nonempty contiguous block repeats
immediately (`infSlice w i l ≠ infSlice w (i + l) l` for all `i` and `l > 0`). -/
def IsSquareFree (w : ℕ → α) : Prop := ∀ i l : ℕ, 0 < l → infSlice w i l ≠ infSlice w (i + l) l
lemma isSquareFree_def (w : ℕ → α) :
    IsSquareFree w = ∀ i l : ℕ, 0 < l → infSlice w i l ≠ infSlice w (i + l) l := rfl
@[simp, grind =] lemma isSquareFree_iff {w : ℕ → α} :
    IsSquareFree w ↔ ∀ i l : ℕ, 0 < l → infSlice w i l ≠ infSlice w (i + l) l := Iff.rfl
private lemma infSlice_eq_listInfSlice (w : ℕ → α) (i n : ℕ) :
    infSlice w i n = List.infSlice w i n := by rw [infSlice_def, List.infSlice_eq_ofFn]
/-- An infinite word `w : ℕ → α` is square-free iff every finite prefix `List.infPrefix w n` is
square-free. -/
theorem isSquareFree_iff_forall_infPrefix {w : ℕ → α} :
    IsSquareFree w ↔ ∀ n : ℕ, (List.infPrefix w n).IsSquareFree := by
  constructor
  · intro hw n; rw [List.isSquareFree_iff_forall_indices]
    intro i _ l _ hl hlen heq; rw [List.length_infPrefix] at hlen
    have hslice : infSlice w i l = infSlice w (i + l) l := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      have hj' : j < l := (by simpa using hj); have h1 := congrArg (·[j]?) heq
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
        List.getElem_take, List.getElem_drop, List.getElem_infPrefix, List.getElem_take,
        List.getElem_drop, List.getElem_infPrefix] at h1
      simpa only [getElem_infSlice, Nat.add_assoc, Option.some.injEq] using h1
    exact hw i l hl hslice
  · intro h i l hl heq
    have hinf : infSlice w i l ++ infSlice w i l <:+: List.infPrefix w (i + 2 * l) := by
      rw [infSlice_eq_listInfSlice] at heq ⊢
      have hsub := List.infSlice_infix_infPrefix w i (2 * l)
      rw [show 2 * l = l + l by omega, List.infSlice_add] at hsub
      simpa only [← infSlice_eq_listInfSlice, ← heq, show i + (l + l) = i + 2 * l by omega] using
        hsub
    exact h (i + 2 * l) (infSlice w i l) (List.ne_nil_of_length_pos (by simp [hl])) hinf
/-- Every contiguous slice of a square-free infinite word is square-free. -/
lemma IsSquareFree.isSquareFree_infSlice {w : ℕ → α} (hw : IsSquareFree w) (i n : ℕ) :
    (infSlice w i n).IsSquareFree := by
  rw [infSlice_eq_listInfSlice]
  exact ((isSquareFree_iff_forall_infPrefix.mp hw) (i + n)).of_infix
    (List.infSlice_infix_infPrefix w i n)
/-- Shifting a square-free infinite word preserves square-freeness. -/
lemma IsSquareFree.shift {w : ℕ → α} (hw : IsSquareFree w) (k : ℕ) :
    IsSquareFree (fun n ↦ w (n + k)) := by
  intro i l hl heq
  refine hw (i + k) l hl (List.ext_getElem (by simp) fun j hj _ ↦ ?_)
  have hj' : j < l := (by simpa using hj); have h1 := congrArg (·[j]?) heq
  rw [List.getElem?_eq_getElem (by simp [hj']), List.getElem?_eq_getElem (by simp [hj']),
    getElem_infSlice, getElem_infSlice] at h1
  simpa only [getElem_infSlice, Option.some.injEq, show i + k + j = i + j + k by omega,
    show i + k + l + j = i + l + j + k by omega] using h1
/-- Composing a square-free infinite word with an injective map preserves square-freeness. -/
lemma IsSquareFree.comp_of_injective {f : α → β} (hf : Function.Injective f) {w : ℕ → α}
    (hw : IsSquareFree w) : IsSquareFree (f ∘ w) := by
  rw [isSquareFree_iff_forall_infPrefix] at hw ⊢
  intro n; rw [List.infPrefix_comp]; exact (hw n).map_of_injective hf

end InfiniteSquareFree

end InfiniteWord

namespace List

section BinarySquareFree

/-- The six nonempty square-free words over the binary alphabet `Fin 2`. -/
def binarySquareFreeWords : List (List (Fin 2)) := [[0], [1], [0, 1], [1, 0], [0, 1, 0], [1, 0, 1]]
lemma binarySquareFreeWords_def :
    binarySquareFreeWords = [[0], [1], [0, 1], [1, 0], [0, 1, 0], [1, 0, 1]] := rfl
private lemma not_isSquareFree_fin_two_len_four :
    ∀ a b c d : Fin 2, ¬ IsSquareFree ([a, b, c, d] : List (Fin 2)) := by decide
/-- Every square-free word over `Fin 2` has length at most `3`. -/
theorem length_le_three_of_isSquareFree_fin_two {w : List (Fin 2)} (h : w.IsSquareFree) :
    w.length ≤ 3 := by
  by_contra! hgt
  have htake : (w.take 4).length = 4 := length_take_of_le hgt
  obtain ⟨a, b, c, d, h4⟩ : ∃ a b c d : Fin 2, w.take 4 = [a, b, c, d] := by
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at htake ⊢
  exact not_isSquareFree_fin_two_len_four a b c d (h.of_infix (h4 ▸ (take_prefix 4 w).isInfix))
private lemma mem_binarySquareFreeWords_len_one (a : Fin 2) :
    IsSquareFree [a] ↔ [a] ∈ binarySquareFreeWords := by fin_cases a <;> decide
private lemma mem_binarySquareFreeWords_len_two (a b : Fin 2) :
    IsSquareFree [a, b] ↔ [a, b] ∈ binarySquareFreeWords := by
  fin_cases a <;> fin_cases b <;> decide
private lemma mem_binarySquareFreeWords_len_three (a b c : Fin 2) :
    IsSquareFree [a, b, c] ↔ [a, b, c] ∈ binarySquareFreeWords := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
/-- A nonempty binary word over `Fin 2` is square-free iff it belongs to
`List.binarySquareFreeWords`. -/
theorem isSquareFree_fin_two_iff_mem {w : List (Fin 2)} (hne : w ≠ []) :
    w.IsSquareFree ↔ w ∈ binarySquareFreeWords := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · exact absurd rfl hne
  · exact mem_binarySquareFreeWords_len_one a
  · exact mem_binarySquareFreeWords_len_two a b
  · exact mem_binarySquareFreeWords_len_three a b c
  · refine ⟨fun h ↦ absurd (length_le_three_of_isSquareFree_fin_two h) (by simp), fun h ↦ ?_⟩
    simp only [binarySquareFreeWords, mem_cons, not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> simp at h
/-- Every square-free word over any finite alphabet of cardinality at most `2` has length at
most `3`. -/
theorem length_le_three_of_isSquareFree {α : Type*} [Fintype α] (hcard : Fintype.card α ≤ 2)
    {w : List α} (h : w.IsSquareFree) : w.length ≤ 3 := by
  classical
  let e : α ≃ Fin (Fintype.card α) := (Fintype.truncEquivFin α).out
  have hf : Function.Injective (fun x ↦ Fin.castLE hcard (e x)) :=
    (Fin.castLE_injective hcard).comp e.injective
  simpa only [length_map] using length_le_three_of_isSquareFree_fin_two (h.map_of_injective hf)

end BinarySquareFree

section LothaireMorphism

/-- Lothaire's monoid homomorphism `FreeMonoid (Fin 3) →* FreeMonoid (Fin 2)` sending
`0 ↦ 011`, `1 ↦ 01`, `2 ↦ 0`. -/
def lothaireMorph : FreeMonoid (Fin 3) →* FreeMonoid (Fin 2) :=
  FreeMonoid.lift fun x ↦ FreeMonoid.ofList (match x with
    | 0 => ([0, 1, 1] : List (Fin 2)) | 1 => [0, 1] | 2 => [0])
lemma lothaireMorph_def : lothaireMorph = FreeMonoid.lift fun x ↦ FreeMonoid.ofList (match x with
      | 0 => ([0, 1, 1] : List (Fin 2)) | 1 => [0, 1] | 2 => [0]) := rfl
@[simp, grind =] lemma lothaireMorph_of (x : Fin 3) :
    lothaireMorph (FreeMonoid.of x) = FreeMonoid.ofList (match x with
      | 0 => ([0, 1, 1] : List (Fin 2)) | 1 => [0, 1] | 2 => [0]) := rfl
/-- Lothaire's morphism on finite ternary words `List (Fin 3) → List (Fin 2)` sending
`0 ↦ [0, 1, 1]`, `1 ↦ [0, 1]`, `2 ↦ [0]`. -/
def lothaireMap (w : List (Fin 3)) : List (Fin 2) :=
  w.flatMap fun x ↦ match x with | 0 => ([0, 1, 1] : List (Fin 2)) | 1 => [0, 1] | 2 => [0]
lemma lothaireMap_def (w : List (Fin 3)) : lothaireMap w = w.flatMap fun x ↦
      match x with | 0 => ([0, 1, 1] : List (Fin 2)) | 1 => [0, 1] | 2 => [0] := rfl
@[simp, grind =] lemma lothaireMap_nil : lothaireMap [] = [] := rfl
@[simp, grind =] lemma lothaireMap_cons (x : Fin 3) (w : List (Fin 3)) :
    lothaireMap (x :: w) = (match x with
      | 0 => ([0, 1, 1] : List (Fin 2)) | 1 => [0, 1] | 2 => [0]) ++ lothaireMap w := rfl
@[simp, grind =] lemma lothaireMap_append (u v : List (Fin 3)) :
    lothaireMap (u ++ v) = lothaireMap u ++ lothaireMap v := by
  simp only [lothaireMap_def, flatMap_append]
lemma toList_lothaireMorph_ofList (w : List (Fin 3)) :
    (lothaireMorph (FreeMonoid.ofList w)).toList = lothaireMap w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.toList_mul, lothaireMorph_of,
      FreeMonoid.toList_ofList, lothaireMap_cons, ih]
private lemma exists_lothaireMap_eq_zero_cons {w : List (Fin 3)} (hw : w ≠ []) :
    ∃ r : List (Fin 2), lothaireMap w = 0 :: r := by
  rcases w with _ | ⟨x, _⟩
  · exact absurd rfl hw
  · fin_cases x <;> exact ⟨_, rfl⟩
private lemma exists_lothaireMap_append_zero (t : List (Fin 3)) :
    ∃ r : List (Fin 2), lothaireMap t ++ [0] = 0 :: r := by
  rcases t with _ | ⟨x, _⟩
  · exact ⟨[], rfl⟩
  · fin_cases x <;> exact ⟨_, rfl⟩
/-- Lothaire's square-freeness criterion: if `lothaireMap v ++ [0]` contains no overlap
`a ++ b ++ a ++ b ++ a` (`a ≠ []`), then `v : List (Fin 3)` is square-free. -/
theorem isSquareFree_of_overlapFree_lothaireMap {v : List (Fin 3)}
    (h : ∀ a b : List (Fin 2), a ≠ [] → ¬ (a ++ b ++ a ++ b ++ a <:+: lothaireMap v ++ [0])) :
    v.IsSquareFree := by
  intro u hu ⟨s, t, hst⟩
  obtain ⟨b, hb⟩ := exists_lothaireMap_eq_zero_cons hu
  obtain ⟨tail, htail⟩ := exists_lothaireMap_append_zero t
  refine h [0] b (cons_ne_nil 0 []) ⟨lothaireMap s, tail, ?_⟩
  have hmap := congrArg lothaireMap hst; simp only [lothaireMap_append] at hmap
  have hcomp : lothaireMap v ++ [0] =
      lothaireMap s ++ (lothaireMap u ++ lothaireMap u ++ (lothaireMap t ++ [0])) := by
    rw [← hmap]; simp only [append_assoc]
  rw [hcomp, hb, htail]; simp only [append_assoc, cons_append, nil_append]
/-- Position of the `n`-th occurrence of `false` in `TauCeti.thueMorse`. -/
def thueMorseFalsePos : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let p := thueMorseFalsePos n; if TauCeti.thueMorse (p + 1) = false then p + 1
    else if TauCeti.thueMorse (p + 2) = false then p + 2 else p + 3
lemma thueMorseFalsePos_def (n : ℕ) : thueMorseFalsePos n = match n with
      | 0 => 0
      | m + 1 =>
        let p := thueMorseFalsePos m; if TauCeti.thueMorse (p + 1) = false then p + 1
        else if TauCeti.thueMorse (p + 2) = false then p + 2 else p + 3 := by cases n <;> rfl
@[simp, grind =] lemma thueMorseFalsePos_zero : thueMorseFalsePos 0 = 0 := rfl
lemma thueMorseFalsePos_succ (n : ℕ) : thueMorseFalsePos (n + 1) = let p := thueMorseFalsePos n
      if TauCeti.thueMorse (p + 1) = false then p + 1
      else if TauCeti.thueMorse (p + 2) = false then p + 2 else p + 3 := rfl
lemma thueMorse_thueMorseFalsePos (n : ℕ) : TauCeti.thueMorse (thueMorseFalsePos n) = false := by
  induction n with
  | zero => exact TauCeti.thueMorse_zero
  | succ n _ =>
    rw [thueMorseFalsePos_succ]; dsimp only; split_ifs with h1 h2
    · exact h1
    · exact h2
    · cases h3 : TauCeti.thueMorse (thueMorseFalsePos n + 3)
      · rfl
      · have ht1 : TauCeti.thueMorse (thueMorseFalsePos n + 1) = true := by
          cases h : TauCeti.thueMorse (thueMorseFalsePos n + 1) <;> simp_all
        have ht2 : TauCeti.thueMorse (thueMorseFalsePos n + 2) = true := by
          cases h : TauCeti.thueMorse (thueMorseFalsePos n + 2) <;> simp_all
        exact absurd ⟨ht1.trans ht2.symm, ht2.trans h3.symm⟩
          (PaperLib.ThueMorse.not_thueMorse_three_consec (thueMorseFalsePos n + 1))
lemma thueMorseFalsePos_lt_succ (n : ℕ) : thueMorseFalsePos n < thueMorseFalsePos (n + 1) := by
  rw [thueMorseFalsePos_succ]; dsimp only; split_ifs <;> omega
/-- Canonical infinite ternary square-free word `List.ternarySquareFreeInf : ℕ → Fin 3`
constructed from gaps between consecutive `false` occurrences in `TauCeti.thueMorse`
(mapping gap `1, 2, 3` to `2, 1, 0 : Fin 3`). -/
def ternarySquareFreeInf (n : ℕ) : Fin 3 :=
  let p := thueMorseFalsePos n; if TauCeti.thueMorse (p + 1) = false then 2
  else if TauCeti.thueMorse (p + 2) = false then 1 else 0
lemma ternarySquareFreeInf_def (n : ℕ) : ternarySquareFreeInf n = let p := thueMorseFalsePos n
      if TauCeti.thueMorse (p + 1) = false then 2
      else if TauCeti.thueMorse (p + 2) = false then 1 else 0 := rfl
private lemma lothaireMap_ternarySquareFreeInf_step (n : ℕ) :
    (lothaireMap [ternarySquareFreeInf n]).map (· == (1 : Fin 2)) =
      infSlice TauCeti.thueMorse (thueMorseFalsePos n)
        (thueMorseFalsePos (n + 1) - thueMorseFalsePos n) := by
  rw [ternarySquareFreeInf_def, thueMorseFalsePos_succ]; dsimp only
  have hp : TauCeti.thueMorse (thueMorseFalsePos n) = false := thueMorse_thueMorseFalsePos n
  split_ifs with h1 h2
  · rw [show thueMorseFalsePos n + 1 - thueMorseFalsePos n = 1 by omega, infSlice_one, hp]; rfl
  · have ht1 : TauCeti.thueMorse (thueMorseFalsePos n + 1) = true := by
      cases h : TauCeti.thueMorse (thueMorseFalsePos n + 1) <;> simp_all
    rw [show thueMorseFalsePos n + 2 - thueMorseFalsePos n = 2 by omega, infSlice_succ,
      infSlice_one, hp, ht1]; rfl
  · have ht1 : TauCeti.thueMorse (thueMorseFalsePos n + 1) = true := by
      cases h : TauCeti.thueMorse (thueMorseFalsePos n + 1) <;> simp_all
    have ht2 : TauCeti.thueMorse (thueMorseFalsePos n + 2) = true := by
      cases h : TauCeti.thueMorse (thueMorseFalsePos n + 2) <;> simp_all
    rw [show thueMorseFalsePos n + 3 - thueMorseFalsePos n = 3 by omega, infSlice_succ,
      infSlice_succ, infSlice_one, hp, ht1, ht2]; rfl
private lemma lothaireMap_infPrefix_ternarySquareFreeInf (n : ℕ) :
    (lothaireMap (infPrefix ternarySquareFreeInf n)).map (· == (1 : Fin 2)) =
      infPrefix TauCeti.thueMorse (thueMorseFalsePos n) := by
  induction n with
  | zero => simp [infPrefix_zero]
  | succ n ih =>
    rw [infPrefix_succ, lothaireMap_append, map_append, ih, lothaireMap_ternarySquareFreeInf_step,
      ← infPrefix_add, Nat.add_sub_cancel' (thueMorseFalsePos_lt_succ n).le]
/-- `List.ternarySquareFreeInf` is square-free (`InfiniteWord.IsSquareFree`). -/
theorem isSquareFree_ternarySquareFreeInf : InfiniteWord.IsSquareFree ternarySquareFreeInf := by
  rw [InfiniteWord.isSquareFree_iff_forall_infPrefix]; intro n
  refine isSquareFree_of_overlapFree_lothaireMap fun a b ha ⟨s, t, hst⟩ ↦ ?_
  let f : Fin 2 → Bool := (· == (1 : Fin 2))
  have hmap := congrArg (map f) hst; simp only [map_append] at hmap
  have hprefix : (lothaireMap (infPrefix ternarySquareFreeInf n)).map f ++ map f [0] =
      infPrefix TauCeti.thueMorse (thueMorseFalsePos n + 1) := by
    rw [lothaireMap_infPrefix_ternarySquareFreeInf, infPrefix_succ, thueMorse_thueMorseFalsePos]
    rfl
  rw [hprefix] at hmap
  have hfac : IsFactorOfInf (a.map f ++ b.map f ++ a.map f ++ b.map f ++ a.map f)
      TauCeti.thueMorse :=
    isFactorOfInf_iff_exists_infix_infPrefix.mpr ⟨thueMorseFalsePos n + 1,
      ⟨s.map f, t.map f, by simpa only [append_assoc] using hmap⟩⟩
  exact PaperLib.ThueMorse.not_isFactorOfInf_overlap_thueMorse
    (by simpa only [ne_eq, map_eq_nil_iff] using ha) hfac
/-- Shifted and cyclically rotated infinite ternary square-free word starting with `[0, 1, 0]`. -/
def ternarySquareFreeInfAlt (n : ℕ) : Fin 3 := ternarySquareFreeInf (n + 2) + 1
lemma ternarySquareFreeInfAlt_def (n : ℕ) :
    ternarySquareFreeInfAlt n = ternarySquareFreeInf (n + 2) + 1 := rfl
/-- `List.ternarySquareFreeInfAlt` is square-free (`InfiniteWord.IsSquareFree`). -/
theorem isSquareFree_ternarySquareFreeInfAlt : InfiniteWord.IsSquareFree ternarySquareFreeInfAlt :=
  (isSquareFree_ternarySquareFreeInf.shift 2).comp_of_injective
    (fun (a b : Fin 3) (h : a + 1 = b + 1) ↦ by simpa using h)

end LothaireMorphism

section TernaryEnumeration

/-- The finite set of all square-free ternary words of length `n` over `Fin 3`. -/
def ternarySquareFreeWords (n : ℕ) : Finset (List (Fin 3)) :=
  (wordsOfLength (Fin 3) n).filter IsSquareFree
lemma ternarySquareFreeWords_def (n : ℕ) :
    ternarySquareFreeWords n = (wordsOfLength (Fin 3) n).filter IsSquareFree := rfl
@[simp, grind =] lemma mem_ternarySquareFreeWords_iff {n : ℕ} {w : List (Fin 3)} :
    w ∈ ternarySquareFreeWords n ↔ w.length = n ∧ w.IsSquareFree := by
  rw [ternarySquareFreeWords_def, Finset.mem_filter, mem_wordsOfLength]
/-- The number `s(n)` of square-free ternary words of length `n`. -/
def ternarySquareFreeCount (n : ℕ) : ℕ := (ternarySquareFreeWords n).card
lemma ternarySquareFreeCount_def (n : ℕ) :
    ternarySquareFreeCount n = (ternarySquareFreeWords n).card := rfl
/-- One-step square-free extension of a list of ternary words by appending `0`, `1`, or `2`. -/
def nextSFWords (L : List (List (Fin 3))) : List (List (Fin 3)) :=
  L.flatMap fun w ↦ ([0, 1, 2] : List (Fin 3)).filterMap fun c ↦
    if IsSquareFree (w ++ [c]) then some (w ++ [c]) else none
lemma nextSFWords_def (L : List (List (Fin 3))) :
    nextSFWords L = L.flatMap fun w ↦ ([0, 1, 2] : List (Fin 3)).filterMap fun c ↦
      if IsSquareFree (w ++ [c]) then some (w ++ [c]) else none := rfl
/-- Inductive list of all square-free ternary words of length `n ≥ 2` starting with `[0, 1]`. -/
def sfWords01List : ℕ → List (List (Fin 3))
  | 0 => []
  | 1 => []
  | 2 => [[0, 1]]
  | n + 3 => nextSFWords (sfWords01List (n + 2))
lemma sfWords01List_succ {n : ℕ} (hn : 2 ≤ n) :
    sfWords01List (n + 1) = nextSFWords (sfWords01List n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl
private lemma mem_nextSFWords_iff {L : List (List (Fin 3))} {w : List (Fin 3)} :
    w ∈ nextSFWords L ↔
      ∃ u ∈ L, ∃ c : Fin 3, w = u ++ [c] ∧ IsSquareFree (u ++ [c]) := by
  simp only [nextSFWords_def, mem_flatMap, mem_filterMap, mem_cons, not_mem_nil, or_false]
  constructor
  · rintro ⟨u, hu, c, _, hif⟩; split_ifs at hif with hsf; cases hif; exact ⟨u, hu, c, rfl, hsf⟩
  · rintro ⟨u, hu, c, rfl, hsf⟩
    exact ⟨u, hu, c, by fin_cases c <;> decide, by simp only [hsf, ↓reduceIte]⟩
private lemma nodup_nextSFWords {L : List (List (Fin 3))} {n : ℕ}
    (hL : L.Nodup) (hlen : ∀ u ∈ L, u.length = n) : (nextSFWords L).Nodup := by
  rw [nextSFWords_def, nodup_flatMap]
  refine ⟨fun u _ ↦ ([0, 1, 2] : List (Fin 3)).nodup_iff_pairwise_ne.mpr (by decide) |>.nodup
      |>.filterMap fun c₁ c₂ y h₁ h₂ ↦ ?_,
    hL.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hne w hw₁ hw₂ ↦ ?_⟩
  · split_ifs at h₁ with hs1
    · rw [Option.mem_def, Option.some.injEq] at h₁
      split_ifs at h₂ with hs2
      · rw [Option.mem_def, Option.some.injEq] at h₂
        exact (cons.inj (append_cancel_left (h₁.trans h₂.symm))).1
      · simp at h₂
    · simp at h₁
  · simp only [mem_filterMap, mem_cons, not_mem_nil, or_false] at hw₁ hw₂
    rcases hw₁ with ⟨c₁, _, h₁⟩; rcases hw₂ with ⟨c₂, _, h₂⟩
    split_ifs at h₁ with hs1; cases h₁; split_ifs at h₂ with hs2
    have heq : u₁ ++ [c₁] = u₂ ++ [c₂] := (Option.some.inj h₂).symm
    have h1' : (u₁ ++ [c₁]).take n = u₁ := by rw [← hlen u₁ hu₁, take_left]
    have h2' : (u₂ ++ [c₂]).take n = u₂ := by rw [← hlen u₂ hu₂, take_left]
    exact hne (by rw [← h1', heq, h2'])
private lemma mem_sfWords01List_iff : ∀ {n : ℕ} (_ : 2 ≤ n) {w : List (Fin 3)},
      w ∈ sfWords01List n ↔ w.length = n ∧ w.IsSquareFree ∧ w.take 2 = [0, 1]
  | 0, hn, _ => by omega
  | 1, hn, _ => by omega
  | 2, _, w => by
    simp only [sfWords01List, mem_cons, not_mem_nil, or_false]
    exact ⟨by rintro rfl; exact ⟨rfl, by decide, rfl⟩,
      fun ⟨hlen, _, ht⟩ ↦ by simpa only [← hlen, take_length] using ht⟩
  | n + 3, _, w => by
    rw [sfWords01List_succ (by omega), mem_nextSFWords_iff]
    have ih := fun u ↦ mem_sfWords01List_iff (n := n + 2) (by omega) (w := u)
    constructor
    · rintro ⟨u, hu, c, rfl, hsf⟩
      rcases (ih u).mp hu with ⟨hlen_u, _, htake_u⟩
      exact ⟨by simp [hlen_u], hsf, by rw [take_append_of_le_length (by omega), htake_u]⟩
    · rintro ⟨hlen_w, hsf_w, htake_w⟩
      have hne : w ≠ [] := ne_nil_of_length_pos (by omega)
      have hw_eq : w = w.dropLast ++ [w.getLast hne] := (dropLast_append_getLast hne).symm
      have htake_u : w.dropLast.take 2 = [0, 1] := by
        have ht := congrArg (take 2) hw_eq
        rwa [take_append_of_le_length (by simp [hlen_w]), htake_w, eq_comm] at ht
      exact ⟨w.dropLast, (ih _).mpr ⟨by simp [hlen_w],
        hsf_w.of_infix (hw_eq ▸ prefix_append _ _).isInfix, htake_u⟩,
        w.getLast hne, hw_eq, hw_eq ▸ hsf_w⟩
private lemma nodup_sfWords01List : ∀ {n : ℕ} (_ : 2 ≤ n), (sfWords01List n).Nodup
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => by simp [sfWords01List]
  | n + 3, _ => by
    rw [sfWords01List_succ (by omega)]
    exact nodup_nextSFWords (nodup_sfWords01List (by omega))
      fun u hu ↦ ((mem_sfWords01List_iff (by omega)).mp hu).1
/-- The finite set of square-free ternary words of length `n` starting with `[0, 1]`. -/
def ternarySquareFreeWords01 (n : ℕ) : Finset (List (Fin 3)) := (sfWords01List n).toFinset
lemma ternarySquareFreeWords01_def (n : ℕ) :
    ternarySquareFreeWords01 n = (sfWords01List n).toFinset := rfl
lemma mem_ternarySquareFreeWords01_iff {n : ℕ} (hn : 2 ≤ n) {w : List (Fin 3)} :
    w ∈ ternarySquareFreeWords01 n ↔ w ∈ ternarySquareFreeWords n ∧ w.take 2 = [0, 1] := by
  rw [ternarySquareFreeWords01_def, mem_toFinset, mem_sfWords01List_iff hn,
    mem_ternarySquareFreeWords_iff, and_assoc]
lemma card_ternarySquareFreeWords01 {n : ℕ} (hn : 2 ≤ n) :
    (ternarySquareFreeWords01 n).card = (sfWords01List n).length :=
  toFinset_card_of_nodup (nodup_sfWords01List hn)
private def permOfPairFun (a b : Fin 3) : Fin 3 → Fin 3
  | 0 => a | 1 => b | 2 => -(a + b)
private def permOfPairInvFun (a b x : Fin 3) : Fin 3 :=
  if x = a then 0 else if x = b then 1 else 2
private lemma permOfPair_left_inv :
    ∀ a b : Fin 3, a ≠ b → ∀ i : Fin 3, permOfPairInvFun a b (permOfPairFun a b i) = i := by
  decide
private lemma permOfPair_right_inv :
    ∀ a b : Fin 3, a ≠ b → ∀ x : Fin 3, permOfPairFun a b (permOfPairInvFun a b x) = x := by
  decide
private def permOfNe {a b : Fin 3} (hab : a ≠ b) : Equiv.Perm (Fin 3) :=
  ⟨permOfPairFun a b, permOfPairInvFun a b, permOfPair_left_inv a b hab,
    permOfPair_right_inv a b hab⟩
private lemma permOfNe_zero {a b : Fin 3} (hab : a ≠ b) : permOfNe hab 0 = a := rfl
private lemma permOfNe_one {a b : Fin 3} (hab : a ≠ b) : permOfNe hab 1 = b := rfl
private lemma perm_fin_three_eq_of_eq {σ₁ σ₂ : Equiv.Perm (Fin 3)}
    (h0 : σ₁ 0 = σ₂ 0) (h1 : σ₁ 1 = σ₂ 1) : σ₁ = σ₂ := by
  apply Equiv.ext; intro x; fin_cases x
  · exact h0
  · exact h1
  · change σ₁ 2 = σ₂ 2
    have h0' := congrArg Fin.val h0; have h1' := congrArg Fin.val h1
    have hab' := Fin.val_ne_of_ne (σ₂.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    have ha1' := Fin.val_ne_of_ne (σ₁.injective.ne (by decide : (2 : Fin 3) ≠ 0))
    have hb1' := Fin.val_ne_of_ne (σ₁.injective.ne (by decide : (2 : Fin 3) ≠ 1))
    have ha2' := Fin.val_ne_of_ne (σ₂.injective.ne (by decide : (2 : Fin 3) ≠ 0))
    have hb2' := Fin.val_ne_of_ne (σ₂.injective.ne (by decide : (2 : Fin 3) ≠ 1))
    exact Fin.ext (by omega)
/-- `S_3`-symmetry reduction: for every `n ≥ 2`, `ternarySquareFreeCount n = 6 *
(ternarySquareFreeWords01 n).card`. -/
theorem ternarySquareFreeCount_eq_six_mul {n : ℕ} (hn : 2 ≤ n) :
    ternarySquareFreeCount n = 6 * (ternarySquareFreeWords01 n).card := by
  rw [ternarySquareFreeCount_def]
  have hcard6 : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  rw [← hcard6, ← Finset.card_product]; symm
  refine Finset.card_bij (fun (p : Equiv.Perm (Fin 3) × List (Fin 3)) _ ↦ p.2.map p.1) ?_ ?_ ?_
  · intro ⟨σ, u⟩ hp
    obtain ⟨_, hu⟩ := Finset.mem_product.mp hp
    rw [mem_ternarySquareFreeWords01_iff hn, mem_ternarySquareFreeWords_iff] at hu
    rw [mem_ternarySquareFreeWords_iff]
    exact ⟨by simp [hu.1.1], hu.1.2.map_of_injective σ.injective⟩
  · intro ⟨σ₁, u₁⟩ hp₁ ⟨σ₂, u₂⟩ hp₂ heq
    obtain ⟨_, hu₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨_, hu₂⟩ := Finset.mem_product.mp hp₂
    rw [mem_ternarySquareFreeWords01_iff hn, mem_ternarySquareFreeWords_iff] at hu₁ hu₂
    have ht1 : (u₁.map σ₁).take 2 = [σ₁ 0, σ₁ 1] := by rw [← map_take, hu₁.2]; rfl
    have ht2 : (u₂.map σ₂).take 2 = [σ₂ 0, σ₂ 1] := by rw [← map_take, hu₂.2]; rfl
    have hpair : ([σ₁ 0, σ₁ 1] : List (Fin 3)) = [σ₂ 0, σ₂ 1] := by rw [← ht1, heq, ht2]
    have hσ := perm_fin_three_eq_of_eq (cons.inj hpair).1 (cons.inj (cons.inj hpair).2).1
    subst hσ; exact Prod.ext rfl (map_injective_iff.mpr σ₁.injective heq)
  · intro w hw
    rw [mem_ternarySquareFreeWords_iff] at hw
    have htake : w.take 2 = [w[0]'(by omega), w[1]'(by omega)] := by
      rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> [ (simp at hw; omega); (simp at hw; omega); rfl ]
    have hw01 : w[0]'(by omega) ≠ w[1]'(by omega) := fun heq_01 ↦ by
      have htake' := htake; rw [← heq_01] at htake'
      exact hw.2 [w[0]'(by omega)] (cons_ne_nil _ _)
        ((show [w[0]'(by omega)] ++ [w[0]'(by omega)] = w.take 2 from htake'.symm) ▸
          (take_prefix 2 w).isInfix)
    let σ := permOfNe hw01
    refine ⟨(σ, w.map σ.symm), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩,
      by simp only [map_map, Function.comp_def, Equiv.apply_symm_apply, map_id']⟩
    rw [mem_ternarySquareFreeWords01_iff hn, mem_ternarySquareFreeWords_iff]
    refine ⟨⟨by simp [hw.1], hw.2.map_of_injective σ.symm.injective⟩, ?_⟩
    rw [← map_take, htake]
    simp only [map_cons, map_nil, σ.symm_apply_eq.mpr (permOfNe_zero hw01).symm,
      σ.symm_apply_eq.mpr (permOfNe_one hw01).symm]
lemma ternarySquareFreeCount_zero : ternarySquareFreeCount 0 = 1 := by
  have heq : ternarySquareFreeWords 0 = {[]} := by
    ext w; rw [mem_ternarySquareFreeWords_iff, Finset.mem_singleton, length_eq_zero_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isSquareFree_nil⟩⟩
  rw [ternarySquareFreeCount_def, heq, Finset.card_singleton]
lemma ternarySquareFreeCount_one : ternarySquareFreeCount 1 = 3 := by
  have heq : ternarySquareFreeWords 1 = {[0], [1], [2]} := by
    ext w; rw [mem_ternarySquareFreeWords_iff, length_eq_one_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨⟨a, rfl⟩, _⟩; fin_cases a <;> simp,
      by rintro (rfl | rfl | rfl) <;> exact ⟨⟨_, rfl⟩, isSquareFree_singleton _⟩⟩
  rw [ternarySquareFreeCount_def, heq]; decide
lemma ternarySquareFreeCount_eq_six_mul_length {n : ℕ} (hn : 2 ≤ n) :
    ternarySquareFreeCount n = 6 * (sfWords01List n).length := by
  rw [ternarySquareFreeCount_eq_six_mul hn, card_ternarySquareFreeWords01 hn]
lemma ternarySquareFreeCount_two : ternarySquareFreeCount 2 = 6 :=
  (ternarySquareFreeCount_eq_six_mul_length (by decide)).trans (by decide)
lemma ternarySquareFreeCount_three : ternarySquareFreeCount 3 = 12 :=
  (ternarySquareFreeCount_eq_six_mul_length (by decide)).trans (by decide)
lemma ternarySquareFreeCount_four : ternarySquareFreeCount 4 = 18 :=
  (ternarySquareFreeCount_eq_six_mul_length (by decide)).trans (by decide)
lemma ternarySquareFreeCount_five : ternarySquareFreeCount 5 = 30 :=
  (ternarySquareFreeCount_eq_six_mul_length (by decide)).trans (by decide)
lemma ternarySquareFreeCount_six : ternarySquareFreeCount 6 = 42 :=
  (ternarySquareFreeCount_eq_six_mul_length (by decide)).trans (by decide)
lemma ternarySquareFreeCount_seven : ternarySquareFreeCount 7 = 60 :=
  (ternarySquareFreeCount_eq_six_mul_length (by decide)).trans (by decide)
lemma ternarySquareFreeCount_eight : ternarySquareFreeCount 8 = 78 :=
  (ternarySquareFreeCount_eq_six_mul_length (by decide)).trans (by decide)
lemma ternarySquareFreeCount_nine : ternarySquareFreeCount 9 = 108 :=
  (ternarySquareFreeCount_eq_six_mul_length (by decide)).trans (by decide)
lemma ternarySquareFreeCount_ten : ternarySquareFreeCount 10 = 144 :=
  (ternarySquareFreeCount_eq_six_mul_length (by decide)).trans (by decide)

end TernaryEnumeration

section BrinkhuisLowerBound

/-- First Brinkhuis generator block of length `18` over `Fin 3`. -/
def brinkhuisW0 : List (Fin 3) := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0]
/-- Second Brinkhuis generator block of length `18` over `Fin 3`. -/
def brinkhuisW1 : List (Fin 3) := [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
lemma brinkhuisW0_def : brinkhuisW0 = [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0] := rfl
lemma brinkhuisW1_def : brinkhuisW1 = [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0] := rfl
/-- Cyclically shifted Brinkhuis `18`-letter block for choice `c : Bool` and `a : Fin 3`. -/
def brinkhuisBlock (c : Bool) (a : Fin 3) : List (Fin 3) :=
  (if c then brinkhuisW1 else brinkhuisW0).map (· + a)
lemma brinkhuisBlock_def (c : Bool) (a : Fin 3) :
    brinkhuisBlock c a = (if c then brinkhuisW1 else brinkhuisW0).map (· + a) := rfl
@[simp, grind =] lemma length_brinkhuisBlock (c : Bool) (a : Fin 3) :
    (brinkhuisBlock c a).length = 18 := by
  cases c <;> simp [brinkhuisBlock_def, brinkhuisW0, brinkhuisW1]
private lemma getElem_brinkhuisBlock_seventeen (c : Bool) (a : Fin 3) :
    (brinkhuisBlock c a)[17]'(by simp) = a := by cases c <;> fin_cases a <;> decide
private lemma brinkhuisBlock_inj : ∀ (c₁ c₂ : Bool) (a₁ a₂ : Fin 3),
    brinkhuisBlock c₁ a₁ = brinkhuisBlock c₂ a₂ → c₁ = c₂ ∧ a₁ = a₂ := by decide
private lemma brinkhuisBlock_map_add (c : Bool) (a b : Fin 3) :
    (brinkhuisBlock c a).map (· + b) = brinkhuisBlock c (a + b) := by
  simp only [brinkhuisBlock_def, map_map, Function.comp_def, add_assoc]
/-- Brinkhuis's `18`-uniform two-choice substitution along `v : List (Fin 3)` and
`c : Fin v.length → Bool`. -/
def brinkhuisSubst (v : List (Fin 3)) (c : Fin v.length → Bool) : List (Fin 3) :=
  (finRange v.length).flatMap fun i ↦ brinkhuisBlock (c i) v[i]
lemma brinkhuisSubst_def (v : List (Fin 3)) (c : Fin v.length → Bool) :
    brinkhuisSubst v c = (finRange v.length).flatMap fun i ↦ brinkhuisBlock (c i) v[i] := rfl
@[simp, grind =] lemma length_brinkhuisSubst (v : List (Fin 3)) (c : Fin v.length → Bool) :
    (brinkhuisSubst v c).length = 18 * v.length := by
  simp only [brinkhuisSubst_def, length_flatMap, length_brinkhuisBlock, map_const',
    length_finRange, sum_replicate, smul_eq_mul, mul_comm]
private def brinkhuisWord : List (Fin 3) → (ℕ → Bool) → List (Fin 3)
  | [], _ => []
  | a :: vs, f => brinkhuisBlock (f 0) a ++ brinkhuisWord vs (fun i ↦ f (i + 1))
private lemma length_brinkhuisWord : ∀ (v : List (Fin 3)) (f : ℕ → Bool),
    (brinkhuisWord v f).length = 18 * v.length
  | [], _ => rfl
  | _ :: vs, f => by simp [brinkhuisWord, length_brinkhuisWord vs]; omega
private lemma brinkhuisWord_append : ∀ (u v : List (Fin 3)) (f : ℕ → Bool),
    brinkhuisWord (u ++ v) f = brinkhuisWord u f ++ brinkhuisWord v (fun i ↦ f (u.length + i))
  | [], _, _ => by simp [brinkhuisWord]
  | a :: us, v, f => by
    have hfun : (fun i ↦ f (us.length + i + 1)) = (fun i ↦ f (us.length + 1 + i)) := by
      funext i; congr 1; omega
    simp only [cons_append, brinkhuisWord, length_cons, brinkhuisWord_append us v, append_assoc,
      hfun]
private lemma brinkhuisWord_map_add : ∀ (v : List (Fin 3)) (f : ℕ → Bool) (b : Fin 3),
    (brinkhuisWord v f).map (· + b) = brinkhuisWord (v.map (· + b)) f
  | [], _, _ => rfl
  | _ :: vs, f, b => by
    simp only [brinkhuisWord, map_append, map_cons, brinkhuisBlock_map_add,
      brinkhuisWord_map_add vs]
private lemma brinkhuisWord_take_mul (v : List (Fin 3)) (f : ℕ → Bool) {m : ℕ} (hm : m ≤ v.length) :
    (brinkhuisWord v f).take (18 * m) = brinkhuisWord (v.take m) f := by
  conv_lhs => rw [← take_append_drop m v, brinkhuisWord_append]
  rw [take_left' (by rw [length_brinkhuisWord, length_take, Nat.min_eq_left hm])]
private lemma brinkhuisWord_drop_mul (v : List (Fin 3)) (f : ℕ → Bool) {k : ℕ} (hk : k ≤ v.length) :
    (brinkhuisWord v f).drop (18 * k) = brinkhuisWord (v.drop k) (fun i ↦ f (k + i)) := by
  conv_lhs => rw [← take_append_drop k v, brinkhuisWord_append]
  rw [drop_left' (by rw [length_brinkhuisWord, length_take, Nat.min_eq_left hk]),
    length_take_of_le hk]
private lemma brinkhuisWord_block_slice (v : List (Fin 3)) (f : ℕ → Bool) {k : ℕ}
    (hk : k < v.length) :
    ((brinkhuisWord v f).drop (18 * k)).take 18 = brinkhuisBlock (f k) v[k] := by
  rw [brinkhuisWord_drop_mul v f hk.le, drop_eq_getElem_cons hk]
  simp [brinkhuisWord, take_left' (length_brinkhuisBlock _ _)]
private lemma getElem_brinkhuisWord (v : List (Fin 3)) (f : ℕ → Bool) {k r : ℕ}
    (hk : k < v.length) (hr : r < 18) :
    (brinkhuisWord v f)[18 * k + r]'(by rw [length_brinkhuisWord]; omega) =
      (brinkhuisBlock (f k) v[k])[r]'(by simp [hr]) := by
  have h1 := congrArg (·[r]?) (brinkhuisWord_block_slice v f hk)
  have hlt1 : 18 * k + r < (brinkhuisWord v f).length := by rw [length_brinkhuisWord]; omega
  have hlt2 : r < (brinkhuisBlock (f k) v[k]).length := by simp [hr]
  rw [getElem?_take, ite_eq_left_iff.mpr (fun h ↦ absurd hr h), getElem?_drop,
    getElem?_eq_getElem hlt1, getElem?_eq_getElem hlt2] at h1
  exact Option.some.inj h1
private lemma brinkhuisSubst_eq_brinkhuisWord : ∀ (v : List (Fin 3)) (c : Fin v.length → Bool),
    brinkhuisSubst v c = brinkhuisWord v (fun i ↦ if h : i < v.length then c ⟨i, h⟩ else false)
  | [], _ => rfl
  | a :: vs, c => by
    have hcons : brinkhuisSubst (a :: vs) c =
        brinkhuisBlock (c 0) a ++ brinkhuisSubst vs (fun i ↦ c i.succ) := by
      simp only [brinkhuisSubst_def, length_cons, finRange_succ, flatMap_cons, flatMap_map]; rfl
    rw [hcons, brinkhuisSubst_eq_brinkhuisWord vs]
    simp only [brinkhuisWord, length_cons, Nat.zero_lt_succ, ↓reduceDIte]
    congr 2; ext i; split_ifs with h1 h2 <;> simp_all; omega
private lemma brinkhuisSubst_block_slice (v : List (Fin 3)) (c : Fin v.length → Bool) {k : ℕ}
    (hk : k < v.length) :
    ((brinkhuisSubst v c).drop (18 * k)).take 18 = brinkhuisBlock (c ⟨k, hk⟩) v[k] := by
  rw [brinkhuisSubst_eq_brinkhuisWord, brinkhuisWord_block_slice v _ hk]; simp [hk]
/-- Unique decodability of Brinkhuis's substitution `(v, c)` among equal-length words `v`. -/
theorem brinkhuisSubst_injective {v₁ v₂ : List (Fin 3)} (hlen : v₁.length = v₂.length)
    {c₁ : Fin v₁.length → Bool} {c₂ : Fin v₂.length → Bool}
    (h : brinkhuisSubst v₁ c₁ = brinkhuisSubst v₂ c₂) :
    v₁ = v₂ ∧ ∀ i : Fin v₁.length, c₁ i = c₂ ⟨i.val, hlen ▸ i.isLt⟩ := by
  have hpoint : ∀ (k : ℕ) (hk : k < v₁.length),
      c₁ ⟨k, hk⟩ = c₂ ⟨k, hlen ▸ hk⟩ ∧ v₁[k] = v₂[k]'(hlen ▸ hk) := by
    intro k hk; have hblk := congrArg (fun l ↦ (l.drop (18 * k)).take 18) h
    rw [brinkhuisSubst_block_slice v₁ c₁ hk,
      brinkhuisSubst_block_slice v₂ c₂ (hlen ▸ hk)] at hblk
    exact brinkhuisBlock_inj _ _ _ _ hblk
  exact ⟨ext_getElem hlen fun k hk _ ↦ (hpoint k hk).2, fun i ↦ (hpoint i.val i.isLt).1⟩
private def brinkhuisPref11List : List (List (Fin 3)) :=
  ([false, true] : List Bool).flatMap fun c ↦
    ([0, 1, 2] : List (Fin 3)).map fun x ↦ (brinkhuisBlock c x).take 11
private lemma brinkhuis_two_block_no_nonaligned_pref11 :
    ∀ (c₀ c₁ : Bool) (a : Fin 3) (off : Fin 17),
      ((brinkhuisBlock c₀ 0 ++ brinkhuisBlock c₁ a).drop (off.val + 1)).take 11 ∉
        brinkhuisPref11List := by decide
private lemma mem_brinkhuisPref11List (c : Bool) (x : Fin 3) :
    (brinkhuisBlock c x).take 11 ∈ brinkhuisPref11List := by
  cases c <;> fin_cases x <;> decide
private def sf4Templates : List (List (Fin 3)) :=
  [[0, 1, 0, 2], [0, 1, 2, 0], [0, 1, 2, 1], [0, 2, 0, 1], [0, 2, 1, 0], [0, 2, 1, 2]]
private lemma exists_prefix_sf4Templates_len_two :
    ∀ a : Fin 3, IsSquareFree [0, a] → ∃ t ∈ sf4Templates, [0, a] <+: t := by decide
private lemma exists_prefix_sf4Templates_len_three :
    ∀ a b : Fin 3, IsSquareFree [0, a, b] → ∃ t ∈ sf4Templates, [0, a, b] <+: t := by decide
private lemma exists_prefix_sf4Templates_len_four :
    ∀ a b c : Fin 3, IsSquareFree [0, a, b, c] → ∃ t ∈ sf4Templates, [0, a, b, c] <+: t := by decide
private lemma exists_prefix_sf4Templates {u : List (Fin 3)} (hpos : 0 < u.length)
    (hle : u.length ≤ 4) (h0 : u[0] = 0) (hsf : u.IsSquareFree) :
    ∃ t ∈ sf4Templates, u <+: t := by
  rcases u with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
  · simp at hpos
  · cases h0; exact ⟨[0, 1, 0, 2], by decide, ⟨[1, 0, 2], rfl⟩⟩
  · cases h0; exact exists_prefix_sf4Templates_len_two a1 hsf
  · cases h0; exact exists_prefix_sf4Templates_len_three a1 a2 hsf
  · rcases rest with _ | ⟨_, _⟩
    · cases h0; exact exists_prefix_sf4Templates_len_four a1 a2 a3 hsf
    · simp only [length_cons] at hle; omega
private lemma brinkhuis_four_block_sf :
    ∀ (t : List (Fin 3)), t ∈ sf4Templates → ∀ (b₀ b₁ b₂ b₃ : Bool),
      hasSquareList (brinkhuisBlock b₀ t[0]! ++ brinkhuisBlock b₁ t[1]! ++
        brinkhuisBlock b₂ t[2]! ++ brinkhuisBlock b₃ t[3]!) = false := by decide
private lemma isSquareFree_brinkhuisWord_sf4 {t : List (Fin 3)} (ht : t ∈ sf4Templates)
    (f : ℕ → Bool) : (brinkhuisWord t f).IsSquareFree := by
  have hbool := brinkhuis_four_block_sf t ht (f 0) (f 1) (f 2) (f 3)
  rw [hasSquareList_eq_false_iff] at hbool
  simp only [sf4Templates, mem_cons, not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · convert hbool using 1; simp [brinkhuisWord, append_assoc]
private lemma isSquareFree_brinkhuisWord {v : List (Fin 3)} (hv : v.IsSquareFree) (f : ℕ → Bool) :
    (brinkhuisWord v f).IsSquareFree := by
  rw [isSquareFree_iff_forall_indices]; intro i hi l _ hl_pos hbound heq
  set w := brinkhuisWord v f; have hlen_w : w.length = 18 * v.length := length_brinkhuisWord v f
  let k := i / 18; let r := i % 18; have hik : i = 18 * k + r := (Nat.div_add_mod i 18).symm
  have hr : r < 18 := Nat.mod_lt i (by decide); have hk : k < v.length := by omega
  by_cases hl_small : l ≤ 27
  · let m := min 4 (v.length - k)
    let subV := (v.drop k).take m
    have hsubV_len : subV.length = m := by simp [subV, length_take, length_drop]; omega
    have hsubV_sf : subV.IsSquareFree :=
      hv.of_infix ((take_prefix m _).isInfix.trans (drop_suffix k v).isInfix)
    let b0 := subV[0]'(by omega); let subV0 := subV.map (· - b0)
    have hsubV0_len : subV0.length = m := by simp [subV0, hsubV_len]
    have hsubV0_0 : subV0[0]'(by omega) = 0 := by simp [subV0, b0]
    obtain ⟨t, ht, ⟨suf, hsuf⟩⟩ := exists_prefix_sf4Templates (u := subV0) (by omega)
      (by omega) hsubV0_0 (hsubV_sf.map_of_injective (fun x y hxy ↦ by simpa using hxy))
    let g : ℕ → Bool := fun j ↦ f (k + j)
    have hpref_sub0 : brinkhuisWord subV0 g <+: brinkhuisWord t g := by
      have htake : t.take subV0.length = subV0 := by rw [← hsuf, take_left]
      rw [← htake, ← brinkhuisWord_take_mul t g (by rw [← hsuf, length_append]; omega)]
      exact take_prefix _ _
    have hsf_sub : (brinkhuisWord subV g).IsSquareFree := by
      have hsubV0_eq : subV.map (· + -b0) = subV0 := by simp [subV0, sub_eq_add_neg]
      have hmap : (brinkhuisWord subV g).map (· - b0) = brinkhuisWord subV0 g := by
        simpa only [sub_eq_add_neg, hsubV0_eq] using brinkhuisWord_map_add subV g (-b0)
      rw [← isSquareFree_map_iff_of_injective (f := fun x : Fin 3 ↦ x - b0)
        (fun x y hxy ↦ by simpa using hxy), hmap]
      exact (isSquareFree_brinkhuisWord_sf4 ht g).of_infix hpref_sub0.isInfix
    have hslice_sub : (w.drop (18 * k)).take (18 * m) = brinkhuisWord subV g := by
      rw [brinkhuisWord_drop_mul v f hk.le, brinkhuisWord_take_mul (v.drop k) g (by simp; omega)]
    have hbound_sub : r + 2 * l ≤ 18 * m := by
      have h1 : r + 2 * l ≤ 72 := (by omega); have h2 : r + 2 * l ≤ 18 * (v.length - k) := by omega
      omega
    rw [← hslice_sub, isSquareFree_iff_forall_indices] at hsf_sub
    have heq_sub : (((w.drop (18 * k)).take (18 * m)).drop r).take l =
        (((w.drop (18 * k)).take (18 * m)).drop (r + l)).take l := by
      rw [drop_take, take_take, drop_drop, Nat.min_eq_left (by omega), drop_take, take_take,
        drop_drop, Nat.min_eq_left (by omega), show 18 * k + r = i by omega,
        show 18 * k + (r + l) = i + l by omega, heq]
    have hlen_slice : ((w.drop (18 * k)).take (18 * m)).length = 18 * m :=
      length_take_of_le (by rw [length_drop, hlen_w]; omega)
    exact hsf_sub r (by omega) l (by omega) hl_pos (by omega) heq_sub
  · have hl_big : 28 ≤ l := by omega
    obtain ⟨m, hmk, hmv, him, hml⟩ :
        ∃ m : ℕ, k ≤ m ∧ m < v.length ∧ i ≤ 18 * m ∧ 18 * m + 11 ≤ i + l := by
      rcases Nat.eq_zero_or_pos r with hr0 | _
      · exact ⟨k, le_rfl, hk, by omega, by omega⟩
      · exact ⟨k + 1, by omega, by omega, by omega, by omega⟩
    have hbm_eq : (brinkhuisBlock (f m) v[m]).take 11 = (w.drop (18 * m + l)).take 11 := by
      have hblk := congrArg (take 11) (brinkhuisWord_block_slice v f hmv)
      rw [take_take, Nat.min_eq_left (by decide : 11 ≤ 18)] at hblk
      have h1 : (((w.drop i).take l).drop (18 * m - i)).take 11 =
          (brinkhuisBlock (f m) v[m]).take 11 := by
        rw [drop_take, take_take, drop_drop, Nat.min_eq_left (by omega),
          show i + (18 * m - i) = 18 * m by omega]; exact hblk
      have h2 : (((w.drop (i + l)).take l).drop (18 * m - i)).take 11 =
          (w.drop (18 * m + l)).take 11 := by
        rw [drop_take, take_take, drop_drop, Nat.min_eq_left (by omega),
          show i + l + (18 * m - i) = 18 * m + l by omega]
      rw [← h1, heq, h2]
    let m' := (18 * m + l) / 18; let off := (18 * m + l) % 18
    have hm'_eq : 18 * m + l = 18 * m' + off := (Nat.div_add_mod _ 18).symm
    have hoff_lt : off < 18 := Nat.mod_lt _ (by decide)
    have hml_bound' : 18 * m' + off + 11 ≤ 18 * v.length := by omega
    have hm'_lt : m' < v.length := by omega
    have hoff0 : off = 0 := by
      by_contra hoff_ne
      have hoff_pos : 1 ≤ off := Nat.pos_of_ne_zero hoff_ne; let c_next := f (m' + 1)
      let a_next : Fin 3 := if h : m' + 1 < v.length then v[m' + 1] else 0
      have hslice2 : (w.drop (18 * m + l)).take 11 =
          ((brinkhuisBlock (f m') v[m'] ++ brinkhuisBlock c_next a_next).drop off).take 11 := by
        refine List.ext_getElem (by simp [hlen_w]; omega) fun j hj _ ↦ ?_
        rw [length_take, length_drop, hlen_w] at hj; have hj11 : j < 11 := by omega
        rw [getElem_take, getElem_drop, getElem_take, getElem_drop]
        by_cases hjoff : off + j < 18
        · have hidx : w[18 * m + l + j]'(by rw [hlen_w]; omega) =
              w[18 * m' + (off + j)]'(by rw [hlen_w]; omega) := by congr 1; omega
          rw [hidx, getElem_brinkhuisWord v f hm'_lt hjoff,
            getElem_append_left (by simp only [length_brinkhuisBlock]; exact hjoff)]
        · have h18 : 18 ≤ off + j := by omega
          have hm'1 : m' + 1 < v.length := by
            have : 18 * m' + 19 ≤ 18 * v.length := (by omega); omega
          have hoffj : off + j - 18 < 18 := by omega
          have hidx : w[18 * m + l + j]'(by rw [hlen_w]; omega) =
              w[18 * (m' + 1) + (off + j - 18)]'(by rw [hlen_w]; omega) := by congr 1; omega
          rw [hidx, getElem_brinkhuisWord v f hm'1 hoffj,
            getElem_append_right (by simp only [length_brinkhuisBlock]; exact h18)]
          simp [c_next, a_next, hm'1]
      rw [hslice2] at hbm_eq; have hmap_eq := congrArg (map (· - v[m'])) hbm_eq
      rw [map_take, map_take,
        show (· - v[m']) = (· + (-v[m'])) from funext (fun x ↦ sub_eq_add_neg x _),
        brinkhuisBlock_map_add] at hmap_eq
      have hmap_rhs : ((((brinkhuisBlock (f m') v[m'] ++
          brinkhuisBlock c_next a_next).drop off).map (· + (-v[m']))).take 11) =
          ((brinkhuisBlock (f m') 0 ++
            brinkhuisBlock c_next (a_next - v[m'])).drop off).take 11 := by
        rw [map_drop, map_append, brinkhuisBlock_map_add, brinkhuisBlock_map_add,
          add_neg_cancel, ← sub_eq_add_neg]
      rw [hmap_rhs] at hmap_eq; have hmem := mem_brinkhuisPref11List (f m) (v[m] + (-v[m']))
      rw [hmap_eq] at hmem; have hoff17 : off - 1 < 17 := by omega
      have hno := brinkhuis_two_block_no_nonaligned_pref11 (f m') c_next (a_next - v[m'])
        ⟨off - 1, hoff17⟩
      rw [Fin.val_mk, show off - 1 + 1 = off by omega] at hno; exact hno hmem
    let d := l / 18; have hd_pos : 0 < d := by omega
    have hl_div : l = 18 * d := (by omega); have hkd : k + 2 * d ≤ v.length := by omega
    have hv_eq : ∀ (j : ℕ) (hj : j < d), v[k + j]'(by omega) = v[k + d + j]'(by omega) := by
      intro j hj
      by_cases hjr : j = 0 ∧ 0 < r
      · rcases hjr with ⟨rfl, hr_pos⟩
        have h17lt : 17 - r < l := (by omega); have hpt := congrArg (·[17 - r]?) heq
        simp only [getElem?_take, h17lt, ↓reduceIte, getElem?_drop,
          getElem?_eq_getElem (by rw [hlen_w]; omega : i + (17 - r) < w.length),
          getElem?_eq_getElem (by rw [hlen_w]; omega : i + l + (17 - r) < w.length)] at hpt
        have hL : w[i + (17 - r)]'(by rw [hlen_w]; omega) = v[k] := by
          have hidx : w[i + (17 - r)]'(by rw [hlen_w]; omega) =
              w[18 * k + 17]'(by rw [hlen_w]; omega) := by congr 1; omega
          rw [hidx, getElem_brinkhuisWord v f hk (by decide), getElem_brinkhuisBlock_seventeen]
        have hR : w[i + l + (17 - r)]'(by rw [hlen_w]; omega) = v[k + d] := by
          have hidx : w[i + l + (17 - r)]'(by rw [hlen_w]; omega) =
              w[18 * (k + d) + 17]'(by rw [hlen_w]; omega) := by congr 1; omega
          rw [hidx, getElem_brinkhuisWord v f (by omega) (by decide),
            getElem_brinkhuisBlock_seventeen]
        rw [hL, hR] at hpt; exact Option.some.inj hpt
      · have hδ : 18 * (k + j) - i + 18 ≤ l := by omega
        have hblk : (((w.drop i).take l).drop (18 * (k + j) - i)).take 18 =
            (((w.drop (i + l)).take l).drop (18 * (k + j) - i)).take 18 := by rw [heq]
        rw [drop_take, take_take, drop_drop, Nat.min_eq_left (by omega), drop_take, take_take,
          drop_drop, Nat.min_eq_left (by omega),
          show i + (18 * (k + j) - i) = 18 * (k + j) by omega,
          show i + l + (18 * (k + j) - i) = 18 * (k + d + j) by omega,
          brinkhuisWord_block_slice v f (by omega),
          brinkhuisWord_block_slice v f (by omega)] at hblk
        exact (brinkhuisBlock_inj _ _ _ _ hblk).2
    have hveq : (v.drop k).take d = (v.drop (k + d)).take d := by
      refine List.ext_getElem (by simp [length_drop]; omega) fun j hj _ ↦ ?_
      simp only [length_take, length_drop] at hj
      rw [getElem_take, getElem_drop, getElem_take, getElem_drop]; exact hv_eq j (by omega)
    exact hv ((v.drop k).take d) (ne_nil_of_length_pos (by simp; omega)) (by
      have hsplit : (v.drop k).take (2 * d) =
          ((v.drop k).take (2 * d)).take d ++ ((v.drop k).take (2 * d)).drop d :=
        (take_append_drop d _).symm
      rw [take_take, Nat.min_eq_left (by omega), drop_take, drop_drop,
        show 2 * d - d = d by omega, ← hveq] at hsplit
      exact hsplit ▸ (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix)
/-- Crochemore's criterion: Brinkhuis's `18`-uniform substitution preserves square-freeness for
every square-free ternary word `v` and every choice function `c : Fin v.length → Bool`. -/
theorem isSquareFree_brinkhuisSubst {v : List (Fin 3)} (hv : v.IsSquareFree)
    (c : Fin v.length → Bool) : (brinkhuisSubst v c).IsSquareFree := by
  rw [brinkhuisSubst_eq_brinkhuisWord]; exact isSquareFree_brinkhuisWord hv _
private def tsfPos6 : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let p := tsfPos6 n; let tm := PaperLib.ThueMorse.thueMorsePrefixWord 6
    if tm[p + 1]! = false then p + 1 else if tm[p + 2]! = false then p + 2 else p + 3
private def tsf6 (n : ℕ) : Fin 3 :=
  let p := tsfPos6 n; let tm := PaperLib.ThueMorse.thueMorsePrefixWord 6
  if tm[p + 1]! = false then 2 else if tm[p + 2]! = false then 1 else 0
private lemma tsfPos6_le : ∀ n : ℕ, tsfPos6 n ≤ 3 * n
  | 0 => le_rfl
  | n + 1 => by have ih := tsfPos6_le n; simp only [tsfPos6]; split_ifs <;> omega
private lemma thueMorse_eq_getElem!_prefixWord6 {k : ℕ} (hk : k < 64) :
    TauCeti.thueMorse k = (PaperLib.ThueMorse.thueMorsePrefixWord 6)[k]! := by
  rw [getElem!_pos _ k (by rw [PaperLib.ThueMorse.length_thueMorsePrefixWord]; exact hk),
    PaperLib.ThueMorse.getElem_thueMorsePrefixWord]
private lemma tsfPos6_eq : ∀ n ≤ 17, tsfPos6 n = thueMorseFalsePos n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := tsfPos6_eq n (by omega); have hle := tsfPos6_le n
    rw [tsfPos6, thueMorseFalsePos_succ, ih]; dsimp only
    rw [← ih, thueMorse_eq_getElem!_prefixWord6 (by omega),
      thueMorse_eq_getElem!_prefixWord6 (by omega)]
private lemma tsf6_eq {n : ℕ} (hn : n ≤ 17) : tsf6 n = ternarySquareFreeInf n := by
  have hp := tsfPos6_eq n hn; have hle := tsfPos6_le n
  rw [tsf6, ternarySquareFreeInf_def, hp]; dsimp only
  rw [← hp, thueMorse_eq_getElem!_prefixWord6 (by omega),
    thueMorse_eq_getElem!_prefixWord6 (by omega)]
private lemma infPrefix_tsf6_seventeen :
    infPrefix tsf6 17 = [0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2] := by decide
private lemma infPrefix_ternarySquareFreeInf_seventeen : infPrefix ternarySquareFreeInf 17 =
      [0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2] := by
  rw [← infPrefix_tsf6_seventeen]
  refine ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_infPrefix] at hj; simp only [getElem_infPrefix, tsf6_eq (by omega : j ≤ 17)]
private lemma infPrefix_ternarySquareFreeInf_three :
    infPrefix ternarySquareFreeInf 3 = [0, 1, 2] := by
  have h := congrArg (take 3) infPrefix_ternarySquareFreeInf_seventeen
  rw [infPrefix_take, Nat.min_eq_left (by decide : 3 ≤ 17)] at h; exact h.trans (by decide)
private lemma infPrefix_ternarySquareFreeInfAlt_three :
    infPrefix ternarySquareFreeInfAlt 3 = [0, 1, 0] := by
  have h5 := congrArg (take 5) infPrefix_ternarySquareFreeInf_seventeen
  simp only [infPrefix_take, Nat.min_eq_left (by decide : 5 ≤ 17)] at h5
  refine ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_infPrefix] at hj; have hget := congrArg (·[j + 2]?) h5
  simp only [getElem?_infPrefix, show j + 2 < 5 by omega, ↓reduceIte] at hget
  rcases j with _ | _ | _ | _ <;>
    [ (have h0 := Option.some.inj hget; simp [ternarySquareFreeInfAlt_def, h0]);
      (have h1 := Option.some.inj hget; simp [ternarySquareFreeInfAlt_def, h1]);
      (have h2 := Option.some.inj hget; simp [ternarySquareFreeInfAlt_def, h2]); omega ]
private lemma getElem_of_take_eq {α : Type*} {l₁ l₂ : List α} {m k : ℕ}
    (h : l₁.take m = l₂) (hkm : k < m) (h1 : k < l₁.length) (h2 : k < l₂.length) :
    l₁[k] = l₂[k] := by
  have hg := congrArg (·[k]?) h
  simp only [getElem?_take, hkm, ↓reduceIte, getElem?_eq_getElem h1,
    getElem?_eq_getElem h2] at hg
  exact Option.some.inj hg
private def norm01 : List (Fin 3) → List (Fin 3)
  | a :: b :: t => (a :: b :: t).map (permOfPairInvFun a b)
  | w => w
private lemma norm01_cons_eq {x : List (Fin 3)} (hx : 2 ≤ x.length) :
    norm01 x = x.map (permOfPairInvFun (x[0]'(by omega)) (x[1]'(by omega))) := by
  rcases x with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp at hx ⊢; rfl
private lemma norm01_take_mem_words01 {u : List (Fin 3)} {n : ℕ} (hn2 : 2 ≤ n)
    (hu_len : n ≤ u.length) (hu_sf : u.IsSquareFree) :
    (norm01 u).take n ∈ ternarySquareFreeWords01 n := by
  rw [norm01_cons_eq (hn2.trans hu_len), mem_ternarySquareFreeWords01_iff hn2,
    mem_ternarySquareFreeWords_iff]
  have htake2 : u.take 2 = [u[0]'(by omega), u[1]'(by omega)] := by
    rcases u with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp at hu_len; omega
    · simp at hu_len; omega
    · rfl
  have hab : u[0]'(by omega) ≠ u[1]'(by omega) := fun heq ↦ by
    have ht := htake2; rw [← heq] at ht
    exact hu_sf [u[0]'(by omega)] (cons_ne_nil _ _) (ht ▸ (take_prefix 2 u).isInfix)
  have hperm : permOfPairInvFun (u[0]'(by omega)) (u[1]'(by omega)) = (permOfNe hab).symm := rfl
  rw [hperm]
  refine ⟨⟨length_take_of_le (by simp [hu_len]),
    (hu_sf.map_of_injective (permOfNe hab).symm.injective).of_infix (take_prefix n _).isInfix⟩, ?_⟩
  rw [take_take, Nat.min_eq_left hn2, ← map_take, htake2, map_cons, map_cons, map_nil,
    (permOfNe hab).symm_apply_eq.mpr (permOfNe_zero hab).symm,
    (permOfNe hab).symm_apply_eq.mpr (permOfNe_one hab).symm]
private lemma ternarySquareFreeCount01_ge_two_of_le_five {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5) :
    2 ≤ (ternarySquareFreeWords01 n).card := by
  let wA : List (Fin 3) := [0, 1, 0, 2, 0]; let wB : List (Fin 3) := [0, 1, 2, 0, 1]
  have hmemA : (norm01 wA).take n ∈ ternarySquareFreeWords01 n :=
    norm01_take_mem_words01 (by omega) (by simp [wA]; omega) (by decide)
  have hmemB : (norm01 wB).take n ∈ ternarySquareFreeWords01 n :=
    norm01_take_mem_words01 (by omega) (by simp [wB]; omega) (by decide)
  have hne : (norm01 wA).take n ≠ (norm01 wB).take n := fun h ↦ by
    have h3 := congrArg (take 3) h
    rw [take_take, take_take, Nat.min_eq_left hn3] at h3; exact absurd h3 (by decide)
  have hsub : ({(norm01 wA).take n, (norm01 wB).take n} : Finset (List (Fin 3))) ⊆
      ternarySquareFreeWords01 n := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  simpa only [Finset.card_pair hne] using Finset.card_le_card hsub
private def low6Offsets : List ℕ := [0, 2, 4, 5, 10, 11]
private lemma low6_distinct_prefixes : (low6Offsets.map fun off ↦
      (norm01 (((infPrefix tsf6 17).drop off).take 6)).take 6).Nodup := by decide
private lemma ternarySquareFreeCount01_ge_six_of_le_53 {n : ℕ} (hn6 : 6 ≤ n) (hn53 : n ≤ 53) :
    6 ≤ (ternarySquareFreeWords01 n).card := by
  let mkWord : ℕ → List (Fin 3) := fun off ↦
    (norm01 (InfiniteWord.infSlice ternarySquareFreeInf off 53)).take n
  have hnod : (low6Offsets.map mkWord).Nodup := by
    have htake6 : (low6Offsets.map fun off ↦ (mkWord off).take 6) =
        low6Offsets.map fun off ↦
          (norm01 (((infPrefix tsf6 17).drop off).take 6)).take 6 := by
      refine map_congr_left fun off hoff ↦ ?_
      have hoff11 : off ≤ 11 := by
        simp only [low6Offsets, mem_cons, not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hslice_take : (InfiniteWord.infSlice ternarySquareFreeInf off 53).take 6 =
          ((infPrefix tsf6 17).drop off).take 6 := by
        rw [InfiniteWord.infSlice_take, Nat.min_eq_left (by omega),
          infPrefix_tsf6_seventeen.trans infPrefix_ternarySquareFreeInf_seventeen.symm,
          infPrefix_drop]
        refine ext_getElem (by simp; omega) fun j hj _ ↦ ?_
        simp only [InfiniteWord.length_infSlice] at hj
        simp [InfiniteWord.getElem_infSlice, getElem_infSlice]
      have hlen6 : (((infPrefix tsf6 17).drop off).take 6).length = 6 := by
        rw [length_take, length_drop, length_infPrefix]; omega
      have h0 := getElem_of_take_eq (m := 6) (k := 0) hslice_take (by decide) (by simp) (by omega)
      have h1 := getElem_of_take_eq (m := 6) (k := 1) hslice_take (by decide) (by simp) (by omega)
      dsimp only [mkWord]
      rw [take_take, Nat.min_eq_left hn6, norm01_cons_eq (by simp), norm01_cons_eq (by omega),
        ← map_take, ← map_take, hslice_take, take_take, h0, h1]; rfl
    have hnod6 := htake6 ▸ low6_distinct_prefixes
    rw [show (low6Offsets.map fun off ↦ (mkWord off).take 6) =
        (low6Offsets.map mkWord).map (take 6) by rw [map_map]; rfl] at hnod6
    exact Nodup.of_map (take 6) hnod6
  have hmem : ∀ w ∈ low6Offsets.map mkWord, w ∈ ternarySquareFreeWords01 n := by
    intro w hw; rw [mem_map] at hw; rcases hw with ⟨off, _, rfl⟩
    exact norm01_take_mem_words01 (by omega) (by simp; omega)
      (isSquareFree_ternarySquareFreeInf.isSquareFree_infSlice off 53)
  have hle := Finset.card_le_card (fun w hw ↦ hmem w (mem_toFinset.mp hw))
  rw [toFinset_card_of_nodup hnod, length_map] at hle; exact hle
private lemma ternarySquareFreeCount_ge_brinkhuis {n : ℕ} (hn : 54 ≤ n) :
    6 * 2 * 2 ^ (n / 18) ≤ ternarySquareFreeCount n := by
  let q := n / 18; have hq3 : 3 ≤ q := by omega
  have h18q : 18 * q ≤ n := Nat.mul_div_le n 18; have hn18 : n < 18 * (q + 1) := by omega
  let mkWord : Equiv.Perm (Fin 3) × Bool × (Fin q → Bool) → List (Fin 3) := fun ⟨σ, b, c⟩ ↦
    let v' := infPrefix (if b then ternarySquareFreeInfAlt else ternarySquareFreeInf) (q + 1)
    let c' : Fin v'.length → Bool := fun i ↦ if h : i.val < q then c ⟨i.val, h⟩ else false
    ((brinkhuisSubst v' c').take n).map σ
  have hcard_prod : (Finset.univ : Finset (Equiv.Perm (Fin 3) × Bool × (Fin q → Bool))).card =
      6 * 2 * 2 ^ q := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    simp only [Nat.factorial]; ring
  rw [← hcard_prod, ternarySquareFreeCount_def]
  refine Finset.card_le_card_of_injOn mkWord ?_ ?_
  · rintro ⟨σ, b, c⟩ _; rw [Finset.mem_coe, mem_ternarySquareFreeWords_iff]
    let baseSeq := if b then ternarySquareFreeInfAlt else ternarySquareFreeInf
    let v' := infPrefix baseSeq (q + 1)
    let c' : Fin v'.length → Bool := fun i ↦ if h : i.val < q then c ⟨i.val, h⟩ else false
    have hsf_base : InfiniteWord.IsSquareFree baseSeq := by
      cases b <;> [exact isSquareFree_ternarySquareFreeInf;
        exact isSquareFree_ternarySquareFreeInfAlt]
    have hsf_v' : v'.IsSquareFree := (InfiniteWord.isSquareFree_iff_forall_infPrefix.mp hsf_base) _
    have hlen_sub : (brinkhuisSubst v' c').length = 18 * (q + 1) := by
      rw [length_brinkhuisSubst, length_infPrefix]
    exact ⟨by simp [mkWord, baseSeq, v', c', hlen_sub, hn18.le],
      ((isSquareFree_brinkhuisSubst hsf_v' c').of_infix (take_prefix n _).isInfix).map_of_injective
        σ.injective⟩
  · rintro ⟨σ₁, b₁, c₁⟩ _ ⟨σ₂, b₂, c₂⟩ _ heq
    have htake3 : ∀ (σ : Equiv.Perm (Fin 3)) (b : Bool) (c : Fin q → Bool),
        (mkWord (σ, b, c)).take 3 = [σ 0, σ 1, σ 2] := fun σ b c ↦ by
      dsimp only [mkWord]
      let baseSeq := if b then ternarySquareFreeInfAlt else ternarySquareFreeInf
      let v' := infPrefix baseSeq (q + 1)
      let c' : Fin v'.length → Bool := fun i ↦ if h : i.val < q then c ⟨i.val, h⟩ else false
      have hv'0 : v'[0]'(by simp [v']) = 0 := by
        have h3 : v'.take 3 = infPrefix baseSeq 3 := by
          simp [v', infPrefix_take, Nat.min_eq_left (by omega : 3 ≤ q + 1)]
        have hp : infPrefix baseSeq 3 = if b then [0, 1, 0] else [0, 1, 2] := by
          cases b <;> [exact infPrefix_ternarySquareFreeInf_three;
            exact infPrefix_ternarySquareFreeInfAlt_three]
        have h0 := getElem_of_take_eq (m := 3) (k := 0) (h3.trans hp) (by decide)
          (by simp [v']) (by cases b <;> decide)
        cases b <;> exact h0
      have htake18 := brinkhuisSubst_block_slice v' c' (k := 0) (by simp [v'])
      simp only [Nat.mul_zero, drop_zero, hv'0] at htake18
      have h3_18 : ((brinkhuisSubst v' c').take 18).take 3 = (brinkhuisSubst v' c').take 3 := by
        rw [take_take, Nat.min_eq_left (by decide : 3 ≤ 18)]
      have htake3_b : ∀ b0 : Bool, (brinkhuisBlock b0 0).take 3 = [0, 1, 2] := fun b0 ↦ by
        cases b0 <;> decide
      rw [← map_take, take_take, Nat.min_eq_left (by omega : 3 ≤ n), ← h3_18, htake18, htake3_b]
      rfl
    have htake3_1 := htake3 σ₁ b₁ c₁; have htake3_2 := htake3 σ₂ b₂ c₂
    have h3_eq : ([σ₁ 0, σ₁ 1, σ₁ 2] : List (Fin 3)) = [σ₂ 0, σ₂ 1, σ₂ 2] := by
      rw [← htake3_1]; rw [← htake3_2]; exact congrArg (take 3) heq
    have hσ := perm_fin_three_eq_of_eq (cons.inj h3_eq).1 (cons.inj (cons.inj h3_eq).2).1; subst hσ
    have h18q_eq := congrArg (take (18 * q)) (map_injective_iff.mpr σ₁.injective heq)
    rw [take_take, take_take, Nat.min_eq_left h18q] at h18q_eq
    have htake_q : ∀ (b : Bool) (c : Fin q → Bool),
        (brinkhuisSubst (infPrefix (if b then ternarySquareFreeInfAlt else ternarySquareFreeInf)
          (q + 1)) (fun i ↦ if h : i.val < q then c ⟨i.val, h⟩ else false)).take (18 * q) =
          brinkhuisWord (infPrefix (if b then ternarySquareFreeInfAlt else ternarySquareFreeInf) q)
            (fun i ↦ if h : i < q then c ⟨i, h⟩ else false) := fun b c ↦ by
      rw [brinkhuisSubst_eq_brinkhuisWord, brinkhuisWord_take_mul _ _ (by simp)]
      simp only [infPrefix_take, Nat.min_eq_left (by omega : q ≤ q + 1)]; congr 1; funext i
      by_cases hi : i < q <;> [simp [hi, Nat.lt_succ_of_lt hi]; simp [hi]]
    rw [htake_q b₁ c₁, htake_q b₂ c₂] at h18q_eq
    have hb_eq : b₁ = b₂ := by
      by_contra hne
      let u₁ := infPrefix (if b₁ then ternarySquareFreeInfAlt else ternarySquareFreeInf) q
      let u₂ := infPrefix (if b₂ then ternarySquareFreeInfAlt else ternarySquareFreeInf) q
      have hu3 : u₁.take 3 = u₂.take 3 := by
        refine ext_getElem (by simp [u₁, u₂]) fun j hj _ ↦ ?_
        simp only [length_take] at hj; rw [getElem_take, getElem_take]
        have hblk := congrArg (fun l ↦ (l.drop (18 * j)).take 18) h18q_eq
        rw [brinkhuisWord_block_slice u₁ _ (by simp [u₁]; omega),
          brinkhuisWord_block_slice u₂ _ (by simp [u₂]; omega)] at hblk
        exact (brinkhuisBlock_inj _ _ _ _ hblk).2
      rw [infPrefix_take, infPrefix_take, Nat.min_eq_left hq3] at hu3
      cases b₁ <;> cases b₂ <;> [exact hne rfl;
        (simp only [Bool.false_eq_true, ↓reduceIte, infPrefix_ternarySquareFreeInf_three,
          infPrefix_ternarySquareFreeInfAlt_three] at hu3; exact absurd hu3 (by decide));
        (simp only [Bool.false_eq_true, ↓reduceIte, infPrefix_ternarySquareFreeInfAlt_three,
          infPrefix_ternarySquareFreeInf_three] at hu3; exact absurd hu3 (by decide));
        exact hne rfl]
    subst hb_eq
    have hc_fun : c₁ = c₂ := by
      ext i; have hblk := congrArg (fun l ↦ (l.drop (18 * i.val)).take 18) h18q_eq
      rw [brinkhuisWord_block_slice _ _ (by simp), brinkhuisWord_block_slice _ _ (by simp)] at hblk
      have hc0 := (brinkhuisBlock_inj _ _ _ _ hblk).1; simpa [i.isLt] using hc0
    subst hc_fun; rfl
/-- **Brandenburg lower bound**: for every `n ≥ 3`,
`6 * (1.032 : ℝ) ^ n ≤ ternarySquareFreeCount n`. -/
theorem ternarySquareFreeCount_lower_bound {n : ℕ} (hn : 3 ≤ n) :
    6 * (1.032 : ℝ) ^ n ≤ (ternarySquareFreeCount n : ℝ) := by
  by_cases hn5 : n ≤ 5
  · have hpow : (1.032 : ℝ) ^ n ≤ 2 :=
      (pow_le_pow_right₀ (by norm_num) hn5).trans (by norm_num)
    have hcntR : (12 : ℝ) ≤ (ternarySquareFreeCount n : ℝ) := by
      exact_mod_cast (by rw [ternarySquareFreeCount_eq_six_mul (by omega)]; exact
        Nat.mul_le_mul_left 6 (ternarySquareFreeCount01_ge_two_of_le_five hn hn5) :
        12 ≤ ternarySquareFreeCount n)
    linarith
  · by_cases hn53 : n ≤ 53
    · have hpow : (1.032 : ℝ) ^ n ≤ 6 :=
        (pow_le_pow_right₀ (by norm_num) hn53).trans (by norm_num)
      have hcntR : (36 : ℝ) ≤ (ternarySquareFreeCount n : ℝ) := by
        exact_mod_cast (by rw [ternarySquareFreeCount_eq_six_mul (by omega)]; exact
          Nat.mul_le_mul_left 6 (ternarySquareFreeCount01_ge_six_of_le_53 (by omega) hn53) :
          36 ≤ ternarySquareFreeCount n)
      linarith
    · have hn54 : 54 ≤ n := by omega
      let q := n / 18; let r := n % 18
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ q)
      have hbase : (1.032 : ℝ) ^ (54 + r) ≤ 16 :=
        (pow_le_pow_right₀ (by norm_num) (by omega : 54 + r ≤ 71)).trans (by norm_num)
      have hstep : (1.032 : ℝ) ^ (18 * k) ≤ (2 : ℝ) ^ k := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) k
      have hpow : (1.032 : ℝ) ^ n ≤ 2 * (2 : ℝ) ^ q := by
        rw [show n = (54 + r) + 18 * k by omega, pow_add]
        calc (1.032 : ℝ) ^ (54 + r) * (1.032 : ℝ) ^ (18 * k)
            ≤ 16 * (2 : ℝ) ^ k := mul_le_mul hbase hstep (by positivity) (by positivity)
          _ = 2 * (2 : ℝ) ^ q := by rw [hk, pow_add]; ring
      have hcntR : (6 * 2 * (2 : ℝ) ^ q) ≤ (ternarySquareFreeCount n : ℝ) := by
        exact_mod_cast ternarySquareFreeCount_ge_brinkhuis hn54
      linarith
/-- Sharpness witness for `ternarySquareFreeCount_lower_bound` at `n = 0`. -/
theorem ternarySquareFreeCount_zero_lt : (ternarySquareFreeCount 0 : ℝ) < 6 * (1.032 : ℝ) ^ 0 := by
  rw [ternarySquareFreeCount_zero]; norm_num
/-- Sharpness witness for `ternarySquareFreeCount_lower_bound` at `n = 1`. -/
theorem ternarySquareFreeCount_one_lt : (ternarySquareFreeCount 1 : ℝ) < 6 * (1.032 : ℝ) ^ 1 := by
  rw [ternarySquareFreeCount_one]; norm_num
/-- Sharpness witness for `ternarySquareFreeCount_lower_bound` at `n = 2`. -/
theorem ternarySquareFreeCount_two_lt : (ternarySquareFreeCount 2 : ℝ) < 6 * (1.032 : ℝ) ^ 2 := by
  rw [ternarySquareFreeCount_two]; norm_num

end BrinkhuisLowerBound

section BrandenburgUpperBound

private def brandenburgWeights : List ℕ :=
  [188, 102, 139, 100, 115, 157, 191, 188, 102, 100, 213, 141, 115, 115, 141, 213, 159,
   102, 115, 100, 139, 102, 188, 191, 157, 213, 159, 102, 188, 157, 100, 141, 115, 139]
private def brandenburgStep (i : ℕ) : List ℕ :=
  let w := (sfWords01List 11)[i]!
  ([0, 1, 2] : List (Fin 3)).filterMap fun c ↦
    if IsSquareFree (w ++ [c]) then
      some ((sfWords01List 11).idxOf (norm01 ((w ++ [c]).drop 1)))
    else none
private def brandenburgVec : ℕ → List ℕ
  | 0 => replicate 34 1
  | k + 1 => (range 34).map fun i ↦ ((brandenburgStep i).map fun j ↦ (brandenburgVec k)[j]!).sum
private lemma length_sfWords01List_eleven : (sfWords01List 11).length = 34 := by decide
private lemma brandenburgWeights_length : brandenburgWeights.length = 34 := by decide
private lemma brandenburgWeights_sum : brandenburgWeights.sum = 4887 := by decide
private lemma brandenburgStep_lt : ∀ i < 34, ∀ j ∈ brandenburgStep i, j < 34 := by decide
private lemma brandenburg_step_ineq :
    ∀ i < 34, 1000 * ((brandenburgStep i).map fun j ↦ brandenburgWeights[j]!).sum ≤
      1379 * brandenburgWeights[i]! := by decide
private lemma brandenburgVec_ten_le :
    ∀ i < 34, 7 * (brandenburgVec 10)[i]! ≤ brandenburgWeights[i]! := by decide
private lemma brandenburgVec_sums_le :
    ∀ k < 10, (brandenburgVec k).sum * 1000 ^ (11 + k) ≤ 1379 ^ (11 + k) := by decide
private lemma length_brandenburgVec : ∀ k : ℕ, (brandenburgVec k).length = 34
  | 0 => by simp [brandenburgVec]
  | k + 1 => by simp [brandenburgVec]
private lemma brandenburgVec_le_weights : ∀ m : ℕ, ∀ i < 34,
      7 * 1000 ^ m * (brandenburgVec (10 + m))[i]! ≤ 1379 ^ m * brandenburgWeights[i]!
  | 0, i, hi => by simpa using brandenburgVec_ten_le i hi
  | m + 1, i, hi => by
    have ih := brandenburgVec_le_weights m
    have hstep : (brandenburgVec (10 + m + 1))[i]! =
        ((brandenburgStep i).map fun j ↦ (brandenburgVec (10 + m))[j]!).sum := by
      rw [getElem!_pos _ i (by rw [length_brandenburgVec]; exact hi)]; simp [brandenburgVec]
    rw [show 10 + (m + 1) = 10 + m + 1 by omega, hstep, pow_succ, pow_succ]
    calc 7 * (1000 ^ m * 1000) *
          ((brandenburgStep i).map fun j ↦ (brandenburgVec (10 + m))[j]!).sum
        = 1000 * ((brandenburgStep i).map fun j ↦
            7 * 1000 ^ m * (brandenburgVec (10 + m))[j]!).sum := by simp [sum_map_mul_left]; ring
      _ ≤ 1000 * ((brandenburgStep i).map fun j ↦ 1379 ^ m * brandenburgWeights[j]!).sum :=
          Nat.mul_le_mul_left 1000 (sum_le_sum fun j hj ↦ ih j (brandenburgStep_lt i hi j hj))
      _ = 1379 ^ m * (1000 * ((brandenburgStep i).map fun j ↦ brandenburgWeights[j]!).sum) := by
          simp [sum_map_mul_left]; ring
      _ ≤ 1379 ^ m * (1379 * brandenburgWeights[i]!) :=
          Nat.mul_le_mul_left _ (brandenburg_step_ineq i hi)
      _ = 1379 ^ m * 1379 * brandenburgWeights[i]! := by ring
private def sfExt01 (k i : ℕ) : Finset (List (Fin 3)) :=
  (ternarySquareFreeWords01 (11 + k)).filter (fun u ↦ u.take 11 = (sfWords01List 11)[i]!)
private lemma list_sum_toFinset_le {α : Type*} [DecidableEq α] (L : List α) (f : α → ℕ) :
    (∑ j ∈ L.toFinset, f j) ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a ∈ t
    · rw [toFinset_cons, Finset.insert_eq_of_mem (mem_toFinset.mpr ha), map_cons, sum_cons]; omega
    · rw [toFinset_cons, Finset.sum_insert (by simp [ha]), map_cons, sum_cons]
      exact Nat.add_le_add_left ih (f a)
private lemma list_sum_eq_sum_range : ∀ (L : List ℕ), L.sum = ∑ i ∈ Finset.range L.length, L[i]!
  | [] => by simp
  | a :: t => by
    rw [sum_cons, length_cons, Finset.sum_range_succ', list_sum_eq_sum_range t]; simp [Nat.add_comm]
private lemma card_sfExt01_le :
    ∀ (k : ℕ) (i : ℕ) (_ : i < 34), (sfExt01 k i).card ≤ (brandenburgVec k)[i]!
  | 0, i, hi => by
    have hsub : sfExt01 0 i ⊆ {(sfWords01List 11)[i]!} := fun u hu ↦ by
      rw [sfExt01, Finset.mem_filter, mem_ternarySquareFreeWords01_iff (by omega),
        mem_ternarySquareFreeWords_iff] at hu
      have hlen : u.length = 11 := hu.1.1.1; rw [Finset.mem_singleton, ← hu.2, ← hlen, take_length]
    rw [getElem!_pos (brandenburgVec 0) i (by rw [length_brandenburgVec]; exact hi)]
    simpa only [brandenburgVec, getElem_replicate] using
      (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
  | k + 1, i, hi => by
    let w := (sfWords01List 11)[i]!
    have hw_mem : w ∈ sfWords01List 11 := by
      have hi' : i < (sfWords01List 11).length := by rw [length_sfWords01List_eleven]; exact hi
      change (sfWords01List 11)[i]! ∈ sfWords01List 11
      rw [getElem!_pos (sfWords01List 11) i hi']; exact getElem_mem hi'
    obtain ⟨hw_len, _, _⟩ := (mem_sfWords01List_iff (by decide)).mp hw_mem
    let φ : List (Fin 3) → List (Fin 3) := fun u ↦ norm01 (u.drop 1)
    have hmap_to : ∀ u ∈ sfExt01 (k + 1) i,
        φ u ∈ (brandenburgStep i).toFinset.biUnion (sfExt01 k) := fun u hu ↦ by
      rw [sfExt01, Finset.mem_filter, mem_ternarySquareFreeWords01_iff (by omega),
        mem_ternarySquareFreeWords_iff] at hu
      rcases hu with ⟨⟨⟨hu_len, hu_sf⟩, _⟩, hu_pref⟩; change u.take 11 = w at hu_pref
      have hφ_mem : φ u ∈ ternarySquareFreeWords01 (11 + k) := by
        have ht := norm01_take_mem_words01 (u := u.drop 1) (n := 11 + k) (by omega)
          (by simp [hu_len]) (hu_sf.of_infix (drop_suffix 1 u).isInfix)
        have hlen_norm : (norm01 (u.drop 1)).length = 11 + k := by
          rw [norm01_cons_eq (by simp [hu_len]; omega), length_map, length_drop, hu_len]; omega
        rwa [take_of_length_le hlen_norm.le] at ht
      let c := u[11]'(by omega)
      have hu12 : u.take 12 = w ++ [c] := by
        refine ext_getElem (by simp [hu_len, hw_len]; omega) fun j hj _ ↦ ?_
        simp only [length_take, hu_len] at hj
        by_cases hj11 : j < 11
        · rw [getElem_take, getElem_append_left (by omega),
            getElem_of_take_eq hu_pref hj11 (by omega) (by omega)]
        · obtain rfl : j = 11 := by omega
          rw [getElem_take, getElem_append_right (by omega)]; simp [hw_len, c]
      have hwc_sf : (w ++ [c]).IsSquareFree := hu_sf.of_infix (hu12 ▸ (take_prefix 12 u).isInfix)
      have hnorm_eq : norm01 ((w ++ [c]).drop 1) = (φ u).take 11 := by
        have h0 := getElem_of_take_eq hu_pref (k := 1) (by decide) (by omega) (by omega)
        have h1 := getElem_of_take_eq hu_pref (k := 2) (by decide) (by omega) (by omega)
        rw [norm01_cons_eq (by simp [hw_len]),
          show φ u = norm01 (u.drop 1) from rfl, norm01_cons_eq (by simp [hu_len]; omega)]
        have ha : ((w ++ [c]).drop 1)[0]'(by simp [hw_len]) = (u.drop 1)[0]'(by simp [hu_len]) := by
          rw [getElem_drop, getElem_append_left (by omega), getElem_drop, h0]
        have hb : ((w ++ [c]).drop 1)[1]'(by simp [hw_len]) =
            (u.drop 1)[1]'(by simp [hu_len]; omega) := by
          rw [getElem_drop, getElem_append_left (by omega), getElem_drop, h1]
        rw [ha, hb, ← map_take,
          show (w ++ [c]).drop 1 = (u.take 12).drop 1 from congrArg (drop 1) hu12.symm, drop_take]
      have hnorm_mem : (φ u).take 11 ∈ sfWords01List 11 := by
        rw [mem_ternarySquareFreeWords01_iff (by omega), mem_ternarySquareFreeWords_iff] at hφ_mem
        rw [mem_sfWords01List_iff (by decide)]
        exact ⟨length_take_of_le (by omega), hφ_mem.1.2.of_infix (take_prefix 11 _).isInfix,
          by rw [take_take, Nat.min_eq_left (by decide : 2 ≤ 11), hφ_mem.2]⟩
      let j := (sfWords01List 11).idxOf ((φ u).take 11)
      have hc_mem : ∀ x : Fin 3, x ∈ ([0, 1, 2] : List (Fin 3)) := by decide
      have hj_mem : j ∈ brandenburgStep i := by
        simp only [brandenburgStep, mem_filterMap]; refine ⟨c, hc_mem c, ?_⟩
        simp only [w, hwc_sf, ↓reduceIte, Option.some.injEq, hnorm_eq]; rfl
      have hlt := idxOf_lt_length_iff.mpr hnorm_mem
      exact Finset.mem_biUnion.mpr ⟨j, mem_toFinset.mpr hj_mem,
        Finset.mem_filter.mpr ⟨hφ_mem, by rw [getElem!_pos _ j hlt, getElem_idxOf hlt]⟩⟩
    have hinj : Set.InjOn φ (sfExt01 (k + 1) i) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      rw [Finset.mem_coe, sfExt01, Finset.mem_filter, mem_ternarySquareFreeWords01_iff (by omega),
        mem_ternarySquareFreeWords_iff] at hu₁ hu₂
      have hp1 : u₁.take 11 = w := hu₁.2; have hp2 : u₂.take 11 = w := hu₂.2
      have hu1_1 := getElem_of_take_eq hp1 (k := 1) (by decide) (by omega) (by omega)
      have hu1_2 := getElem_of_take_eq hp1 (k := 2) (by decide) (by omega) (by omega)
      have hu2_1 := getElem_of_take_eq hp2 (k := 1) (by decide) (by omega) (by omega)
      have hu2_2 := getElem_of_take_eq hp2 (k := 2) (by decide) (by omega) (by omega)
      have h12 : w[1]'(by omega) ≠ w[2]'(by omega) := fun h ↦ by
        have ht : (u₁.drop 1).take 2 = [u₁[1]'(by omega), u₁[2]'(by omega)] := by
          rcases u₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          · simp at hu₁
          · have := hu₁.1.1.1; simp at this; omega
          · have := hu₁.1.1.1; simp at this; omega
          · rfl
        rw [hu1_1, hu1_2, ← h] at ht
        exact hu₁.1.1.2 [w[1]'(by omega)] (cons_ne_nil _ _)
          (ht ▸ (take_prefix 2 _).isInfix.trans (drop_suffix 1 u₁).isInfix)
      dsimp only [φ] at heq
      rw [norm01_cons_eq (by simp [hu₁.1.1.1]; omega),
        norm01_cons_eq (by simp [hu₂.1.1.1]; omega)] at heq
      simp only [getElem_drop, Nat.add_zero, hu1_1, hu1_2, hu2_1, hu2_2] at heq
      have hdrop : u₁.drop 1 = u₂.drop 1 := map_injective_iff.mpr (permOfNe h12).symm.injective heq
      have h01 := getElem_of_take_eq (m := 2) (k := 0) hu₁.1.2 (by decide) (by omega) (by decide)
      have h02 := getElem_of_take_eq (m := 2) (k := 0) hu₂.1.2 (by decide) (by omega) (by decide)
      rcases u₁ with _ | ⟨x₁, _⟩; · simp at hu₁
      rcases u₂ with _ | ⟨x₂, _⟩; · simp at hu₂
      simp only [drop_succ_cons, drop_zero] at hdrop
      change x₁ = 0 at h01; change x₂ = 0 at h02; rw [h01, h02, hdrop]
    have hcard1 := Finset.card_le_card_of_injOn φ (fun u hu ↦ hmap_to u hu) hinj
    have hcard2 := Finset.card_biUnion_le (s := (brandenburgStep i).toFinset) (t := sfExt01 k)
    have hsum1 := Finset.sum_le_sum fun j (hj : j ∈ (brandenburgStep i).toFinset) ↦
      card_sfExt01_le k j (brandenburgStep_lt i hi j (mem_toFinset.mp hj))
    have hsum2 := list_sum_toFinset_le (brandenburgStep i) (fun j ↦ (brandenburgVec k)[j]!)
    have hvec : ((brandenburgStep i).map fun j ↦ (brandenburgVec k)[j]!).sum =
        (brandenburgVec (k + 1))[i]! := by
      rw [getElem!_pos _ i (by rw [length_brandenburgVec]; exact hi)]; simp [brandenburgVec]
    omega
private lemma card_ternarySquareFreeWords01_le_sum (k : ℕ) :
    (ternarySquareFreeWords01 (11 + k)).card ≤ (brandenburgVec k).sum := by
  have hsub : ternarySquareFreeWords01 (11 + k) ⊆ (Finset.range 34).biUnion (sfExt01 k) :=
    fun u hu ↦ by
    rw [mem_ternarySquareFreeWords01_iff (by omega), mem_ternarySquareFreeWords_iff] at hu
    have hu11 : u.take 11 ∈ sfWords01List 11 :=
      (mem_sfWords01List_iff (by decide)).mpr ⟨length_take_of_le (by omega),
        hu.1.2.of_infix (take_prefix 11 u).isInfix,
        by rw [take_take, Nat.min_eq_left (by decide : 2 ≤ 11), hu.2]⟩
    let i := (sfWords01List 11).idxOf (u.take 11); have hlt := idxOf_lt_length_iff.mpr hu11
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by
      rw [← length_sfWords01List_eleven]; exact hlt), Finset.mem_filter.mpr
      ⟨(mem_ternarySquareFreeWords01_iff (by omega)).mpr
        ⟨mem_ternarySquareFreeWords_iff.mpr hu.1, hu.2⟩,
      by rw [getElem!_pos _ i hlt, getElem_idxOf hlt]⟩⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum := Finset.sum_le_sum fun i (hi : i ∈ Finset.range 34) ↦
    card_sfExt01_le k i (Finset.mem_range.mp hi)
  have hvec_sum : (∑ i ∈ Finset.range 34, (brandenburgVec k)[i]!) = (brandenburgVec k).sum := by
    rw [list_sum_eq_sum_range (brandenburgVec k), length_brandenburgVec k]
  exact hcard.trans (hsum.trans_eq hvec_sum)
private lemma nat_pow_le_to_real_pow {n s : ℕ} (h : s * 1000 ^ n ≤ 1379 ^ n) :
    (s : ℝ) ≤ (1.379 : ℝ) ^ n := by
  have hR : (s : ℝ) * (1000 : ℝ) ^ n ≤ (1379 : ℝ) ^ n := by exact_mod_cast h
  have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 1000 ^ n)).mpr hR
  rwa [← div_pow, show (1379 : ℝ) / 1000 = 1.379 by norm_num] at hdiv
private lemma ternarySquareFreeCount_upper_small (n : ℕ) (hn : n ≤ 4 ∨ (8 ≤ n ∧ n ≤ 20)) :
    (ternarySquareFreeCount n : ℝ) ≤ 6 * (1.379 : ℝ) ^ n := by
  rcases hn with h4 | ⟨h8, h20⟩
  · interval_cases n <;> [rw [ternarySquareFreeCount_zero]; rw [ternarySquareFreeCount_one];
      rw [ternarySquareFreeCount_two]; rw [ternarySquareFreeCount_three];
      rw [ternarySquareFreeCount_four]] <;> norm_num
  · by_cases h10 : n ≤ 10
    · interval_cases n <;> [rw [ternarySquareFreeCount_eight]; rw [ternarySquareFreeCount_nine];
        rw [ternarySquareFreeCount_ten]] <;> norm_num
    · have hn11 : 11 + (n - 11) = n := by omega
      have hcnt : (ternarySquareFreeCount n : ℝ) ≤ 6 * ((brandenburgVec (n - 11)).sum : ℝ) := by
        exact_mod_cast (by rw [ternarySquareFreeCount_eq_six_mul (by omega)]; exact
          Nat.mul_le_mul_left 6 (by
            simpa only [hn11] using card_ternarySquareFreeWords01_le_sum (n - 11)) :
          ternarySquareFreeCount n ≤ 6 * (brandenburgVec (n - 11)).sum)
      have hbound : ((brandenburgVec (n - 11)).sum : ℝ) ≤ (1.379 : ℝ) ^ n := by
        conv_rhs => rw [← hn11]
        exact nat_pow_le_to_real_pow (brandenburgVec_sums_le (n - 11) (by omega))
      linarith
/-- **Brandenburg upper bound**: for every `n ≤ 4` or `n ≥ 8`,
`ternarySquareFreeCount n ≤ 6 * (1.379 : ℝ) ^ n`. -/
theorem ternarySquareFreeCount_upper_bound {n : ℕ} (hn : n ≤ 4 ∨ 8 ≤ n) :
    (ternarySquareFreeCount n : ℝ) ≤ 6 * (1.379 : ℝ) ^ n := by
  by_cases hn20 : n ≤ 20
  · exact ternarySquareFreeCount_upper_small n (by rcases hn with h | h <;> omega)
  · let m := n - 21; have hn_eq : 11 + (10 + m) = n := by omega
    have hcnt : ternarySquareFreeCount n ≤ 6 * (brandenburgVec (10 + m)).sum := by
      rw [ternarySquareFreeCount_eq_six_mul (by omega)]
      exact Nat.mul_le_mul_left 6 (by
        simpa only [hn_eq] using card_ternarySquareFreeWords01_le_sum (10 + m))
    have hvec_sum : 7 * 1000 ^ m * (brandenburgVec (10 + m)).sum ≤ 1379 ^ m * 4887 := by
      rw [list_sum_eq_sum_range, length_brandenburgVec, ← brandenburgWeights_sum,
        list_sum_eq_sum_range, brandenburgWeights_length, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ brandenburgVec_le_weights m i (Finset.mem_range.mp hi)
    have h7 : 7 * ((brandenburgVec (10 + m)).sum * 1000 ^ n) ≤ 7 * 1379 ^ n := by
      calc 7 * ((brandenburgVec (10 + m)).sum * 1000 ^ n)
          = 1000 ^ 21 * (7 * 1000 ^ m * (brandenburgVec (10 + m)).sum) := by
            rw [show n = 21 + m by omega, pow_add]; ring
        _ ≤ 1000 ^ 21 * (1379 ^ m * 4887) := Nat.mul_le_mul_left _ hvec_sum
        _ = (4887 * 1000 ^ 21) * 1379 ^ m := by ring
        _ ≤ (7 * 1379 ^ 21) * 1379 ^ m := Nat.mul_le_mul_right _ (by norm_num)
        _ = 7 * 1379 ^ n := by rw [show n = 21 + m by omega, pow_add]; ring
    have hreal := nat_pow_le_to_real_pow (Nat.le_of_mul_le_mul_left h7 (by decide))
    have hcntR : (ternarySquareFreeCount n : ℝ) ≤ 6 * ((brandenburgVec (10 + m)).sum : ℝ) := by
      exact_mod_cast hcnt
    linarith
/-- Sharpness witness for `ternarySquareFreeCount_upper_bound` at `n = 5`. -/
theorem lt_ternarySquareFreeCount_five : 6 * (1.379 : ℝ) ^ 5 < (ternarySquareFreeCount 5 : ℝ) := by
  rw [ternarySquareFreeCount_five]; norm_num
/-- Sharpness witness for `ternarySquareFreeCount_upper_bound` at `n = 6`. -/
theorem lt_ternarySquareFreeCount_six : 6 * (1.379 : ℝ) ^ 6 < (ternarySquareFreeCount 6 : ℝ) := by
  rw [ternarySquareFreeCount_six]; norm_num
/-- Sharpness witness for `ternarySquareFreeCount_upper_bound` at `n = 7`. -/
theorem lt_ternarySquareFreeCount_seven : 6 * (1.379 : ℝ) ^ 7 < (ternarySquareFreeCount 7 : ℝ) := by
  rw [ternarySquareFreeCount_seven]; norm_num

end BrandenburgUpperBound

end List
