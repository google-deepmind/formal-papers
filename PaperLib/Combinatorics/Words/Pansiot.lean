module

public import PaperLib.Combinatorics.Words.FractionalPower
public import PaperLib.Combinatorics.Words.PansiotMorphism
public import PaperLib.Combinatorics.Words.SquareFreeAvoidance

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Bool.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Pansiot's `7/5`-Power-Free Quaternary Word and Arbitrary-Alphabet Separation Existence

This module completes the proof of Pansiot's 1984 theorem on Dejean's conjecture for `4`-letter
alphabets: every finite factor of `InfiniteWord.pansiotWord : ℕ → Fin 4` avoids all fractional
exponents strictly greater than `7 / 5` (`(7 / 5)⁺`-free). It combines the binary morphism and
`S₄` frame coding from `PaperLib.Combinatorics.Words.PansiotMorphism` with Pansiot's
desubstitution lemma, weighted invariant `μ(w) = α |w|₀ + |w|₁` (`α = (1 + √17) / 2`), and
verified base-window check on length-`≤ 63` factors, and deduces the separation property,
square-freeness, sharpness (`7 / 5`-power witness of length `14`), and existence of arbitrarily
long words with the separation property over any alphabet of cardinality at least `4`, all proved
under standard Lean axioms.

## Main declarations

* `InfiniteWord.pansiotWord_isStrictPowerFreeWord`: every finite factor `infSlice pansiotWord i L`
  avoids exponents strictly greater than `7 / 5`.
* `InfiniteWord.pansiotWord_hasSeparationProperty`: every finite factor of `pansiotWord`
  satisfies the separation property.
* `InfiniteWord.isSquareFree_pansiotWord`: `pansiotWord` is a square-free one-sided infinite word.
* `InfiniteWord.pansiotWord_sharpness_seven_fifths`: `pansiotWord` contains a length-`14` factor
  that is an exact fractional `7 / 5`-power (period `10`), witnessing sharpness of `7 / 5`.
* `List.exists_isStrictPowerFreeWord_seven_fifths_fin4`, `List.exists_hasSeparationProperty_fin4`,
  `List.exists_hasSeparationProperty_of_four_le_card`: existence of words of every length avoiding
  exponents `> 7 / 5` over `Fin 4` and satisfying the separation property over any alphabet of
  cardinality at least `4`.

## Formalization notes

None.

## References

* Michał Dębski, Jarosław Grytczuk, Bartłomiej Pawlik, *Extensions and reductions of squarefree
  words*, arXiv:2209.08507 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace InfiniteWord

section Desubstitution

private inductive S4 | a0 | a1 | a2 | a3
  deriving DecidableEq

private def s4Step : Bool → S4 × S4 × S4 × S4 → S4 × S4 × S4 × S4
  | true, (x, y, z, w) => (y, z, w, x)
  | false, (x, y, z, w) => (y, z, x, w)

private def s4OfFin : Fin 4 → S4
  | 0 => .a0
  | 1 => .a1
  | 2 => .a2
  | 3 => .a3

private lemma s4OfFin_inj : Function.Injective s4OfFin := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | cases h

private def s4OfPerm (q : Equiv.Perm (Fin 4)) : S4 × S4 × S4 × S4 :=
  (s4OfFin (q 0), s4OfFin (q 1), s4OfFin (q 2), s4OfFin (q 3))

private lemma s4OfPerm_mul_pansiotPerm (q : Equiv.Perm (Fin 4)) (b : Bool) :
    s4OfPerm (q * pansiotPerm b) = s4Step b (s4OfPerm q) := by
  cases b <;>
    simp [s4OfPerm, s4Step, Equiv.Perm.mul_apply, pansiotPerm_apply_zero, pansiotPerm_apply_one,
      pansiotPerm_apply_two, pansiotPerm_apply_three]

private lemma s4OfPerm_mul_pansiotWordPerm (q : Equiv.Perm (Fin 4)) (u : List Bool) :
    s4OfPerm (q * pansiotWordPerm u) = u.foldl (fun p b ↦ s4Step b p) (s4OfPerm q) := by
  induction u generalizing q with
  | nil => simp [s4OfPerm]
  | cons b u ih =>
    simp only [pansiotWordPerm_cons, List.foldl_cons]
    rw [← mul_assoc, ih (q * pansiotPerm b), s4OfPerm_mul_pansiotPerm]

private lemma pansiotWordPerm_eq_one_iff_s4 (u : List Bool) :
    pansiotWordPerm u = 1 ↔
      u.foldl (fun p b ↦ s4Step b p) (.a0, .a1, .a2, .a3) = (.a0, .a1, .a2, .a3) := by
  have h1 : s4OfPerm (1 : Equiv.Perm (Fin 4)) = (.a0, .a1, .a2, .a3) := rfl
  rw [← h1, ← one_mul (pansiotWordPerm u), ← s4OfPerm_mul_pansiotWordPerm 1 u]
  simp only [one_mul, s4OfPerm, Prod.mk.injEq]
  constructor
  · intro h; simp [h]
  · rintro ⟨h0, h1', h2, h3⟩
    have hall : ∀ i : Fin 4, s4OfFin ((pansiotWordPerm u) i) = s4OfFin i := fun i ↦ by
      fin_cases i <;> assumption
    ext i
    exact congrArg Fin.val (s4OfFin_inj (hall i))

private def pansiotStepL (b : Bool) : List Bool :=
  if b then [true, false] else [true, false, true, true, false, true]

private def pansiotMorphL (w : List Bool) : List Bool :=
  w.flatMap pansiotStepL

private lemma pansiotStep_eq (b : Bool) : pansiotStep b = pansiotStepL b := by
  rw [pansiotStep_def]; rfl

private lemma pansiotMorph_eq (w : List Bool) : pansiotMorph w = pansiotMorphL w := by
  induction w with
  | nil => exact pansiotMorph_nil
  | cons b w ih =>
    rw [pansiotMorph_cons, pansiotStep_eq, ih]
    simp [pansiotMorphL, List.flatMap_cons]

private lemma pansiotIter_eq :
    ∀ m : ℕ, pansiotIter m = Nat.rec [true] (fun _ acc ↦ pansiotMorphL acc) m := by
  intro m
  induction m with
  | zero => exact pansiotIter_zero
  | succ m ih => rw [pansiotIter_succ, ih, pansiotMorph_eq]

private def syncBoundary : List Bool → ℕ
  | [false, true, false, true, false, true, false] => 1
  | [false, true, false, true, false, true, true] => 1
  | [false, true, false, true, true, false, true] => 1
  | [false, true, true, false, true, false, true] => 2
  | [false, true, true, false, true, true, false] => 5
  | [true, false, true, false, true, false, true] => 0
  | [true, false, true, false, true, true, false] => 0
  | [true, false, true, true, false, true, false] => 3
  | [true, false, true, true, false, true, true] => 0
  | [true, true, false, true, false, true, false] => 1
  | [true, true, false, true, false, true, true] => 1
  | [true, true, false, true, true, false, true] => 4
  | _ => 0

private def hasAdjFalseL : List Bool → Bool
  | false :: false :: _ => true
  | _ :: rest => hasAdjFalseL rest
  | [] => false

private lemma hasAdjFalseL_eq_false_of_not_infix {w : List Bool}
    (h : ¬ [false, false] <:+: w) : hasAdjFalseL w = false := by
  match w with
  | [] | [false] | [true] => rfl
  | false :: false :: rest => exact absurd ⟨[], rest, rfl⟩ h
  | false :: true :: rest =>
    exact hasAdjFalseL_eq_false_of_not_infix (w := true :: rest)
      fun h' ↦ h (h'.trans ⟨[false], [], by simp⟩)
  | true :: b :: rest =>
    exact hasAdjFalseL_eq_false_of_not_infix (w := b :: rest)
      fun h' ↦ h (h'.trans ⟨[true], [], by simp⟩)

private lemma take_drop_pansiotMorph_take4 (b₀ : Bool) (S' : List Bool) (o : ℕ)
    (ho : o < (pansiotStep b₀).length) :
    ((pansiotMorph (b₀ :: S')).drop o).take 7 =
      ((pansiotMorph ((b₀ :: S').take 4)).drop o).take 7 := by
  by_cases hlen : S'.length ≤ 3
  · rw [show (b₀ :: S').take 4 = b₀ :: S' from List.take_of_length_le (by simp; omega)]
  · push Not at hlen
    have hs : S' = S'.take 3 ++ S'.drop 3 := (List.take_append_drop 3 S').symm
    have hmin : 7 ≤ (pansiotMorph (b₀ :: S'.take 3)).length - o := by
      have htake3 : (S'.take 3).length = 3 := by simp; omega
      have hml := two_mul_length_le_length_pansiotMorph (S'.take 3)
      rw [htake3] at hml
      rw [pansiotMorph_cons, List.length_append]
      rw [pansiotStep_eq] at ho ⊢
      cases b₀ <;> simp [pansiotStepL] at ho hml ⊢ <;> omega
    conv_lhs => rw [hs]
    rw [← List.cons_append, pansiotMorph_append, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simpa using hmin)]
    rfl

private lemma syncBoundary_dec1 : ∀ (b₀ a : Bool) (oF : Fin 6),
    hasAdjFalseL [b₀, a] = false → oF.val < (pansiotStepL b₀).length →
    7 ≤ ((pansiotMorphL [b₀, a]).drop oF.val).length →
    syncBoundary (((pansiotMorphL [b₀, a]).drop oF.val).take 7) =
      if oF.val = 0 then 0 else (pansiotStepL b₀).length - oF.val := by decide

private lemma syncBoundary_dec2 : ∀ (b₀ a b : Bool) (oF : Fin 6),
    hasAdjFalseL [b₀, a, b] = false → oF.val < (pansiotStepL b₀).length →
    7 ≤ ((pansiotMorphL [b₀, a, b]).drop oF.val).length →
    syncBoundary (((pansiotMorphL [b₀, a, b]).drop oF.val).take 7) =
      if oF.val = 0 then 0 else (pansiotStepL b₀).length - oF.val := by decide

private lemma syncBoundary_dec3 : ∀ (b₀ a b c : Bool) (oF : Fin 6),
    hasAdjFalseL [b₀, a, b, c] = false → oF.val < (pansiotStepL b₀).length →
    7 ≤ ((pansiotMorphL [b₀, a, b, c]).drop oF.val).length →
    syncBoundary (((pansiotMorphL [b₀, a, b, c]).drop oF.val).take 7) =
      if oF.val = 0 then 0 else (pansiotStepL b₀).length - oF.val := by decide

private lemma syncBoundary_pansiotMorph_take4 :
    ∀ (b₀ : Bool) (S' : List Bool),
      S'.length ≤ 3 → ¬ [false, false] <:+: (b₀ :: S') →
      ∀ o < (pansiotStep b₀).length,
        7 ≤ ((pansiotMorph (b₀ :: S')).drop o).length →
        syncBoundary (((pansiotMorph (b₀ :: S')).drop o).take 7) =
          if o = 0 then 0 else (pansiotStep b₀).length - o := by
  intro b₀ S' hlen h00 o ho h7
  have hadj := hasAdjFalseL_eq_false_of_not_infix h00
  rw [pansiotStep_eq] at ho ⊢
  rw [pansiotMorph_eq] at h7 ⊢
  have ho6 : o < 6 := ho.trans_le (by cases b₀ <;> decide)
  let oF : Fin 6 := ⟨o, ho6⟩
  rcases S' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · exfalso; cases b₀ <;> simp [pansiotMorphL, pansiotStepL] at h7 <;> omega
  · exact syncBoundary_dec1 b₀ a oF hadj ho h7
  · exact syncBoundary_dec2 b₀ a b oF hadj ho h7
  · exact syncBoundary_dec3 b₀ a b c oF hadj ho h7
  · simp at hlen; omega

private lemma syncBoundary_pansiotMorph {b₀ : Bool} {S' : List Bool} {o : ℕ}
    (h00 : ¬ [false, false] <:+: (b₀ :: S')) (ho : o < (pansiotStep b₀).length)
    (h7 : 7 ≤ ((pansiotMorph (b₀ :: S')).drop o).length) :
    syncBoundary (((pansiotMorph (b₀ :: S')).drop o).take 7) =
      if o = 0 then 0 else (pansiotStep b₀).length - o := by
  rw [take_drop_pansiotMorph_take4 b₀ S' o ho]
  have h00' : ¬ [false, false] <:+: ((b₀ :: S').take 4) :=
    fun h ↦ h00 (h.trans ⟨[], (b₀ :: S').drop 4, by simp⟩)
  rcases htake : (b₀ :: S').take 4 with _ | ⟨b₀', T'⟩
  · simp at htake
  · have hb : b₀' = b₀ := by simpa using (congrArg List.head? htake).symm
    subst b₀'
    have hTlen : T'.length ≤ 3 := by
      have := congrArg List.length htake
      simp only [List.length_take, List.length_cons] at this; omega
    have h7' : 7 ≤ ((pansiotMorph (b₀ :: T')).drop o).length := by
      have hlen : (((pansiotMorph ((b₀ :: S').take 4)).drop o).take 7).length = 7 := by
        rw [← take_drop_pansiotMorph_take4 b₀ S' o ho, List.length_take]; omega
      rw [htake, List.length_take] at hlen; omega
    exact syncBoundary_pansiotMorph_take4 b₀ T' hTlen (htake ▸ h00') o ho h7'

private lemma pansiotStep_starts_with (b : Bool) :
    ∃ rest, pansiotStep b = true :: false :: rest := by
  rw [pansiotStep_eq]
  cases b <;> [exact ⟨[true, true, false, true], rfl⟩; exact ⟨[], rfl⟩]

private lemma pansiotMorph_split_pos (S : List Bool) {p : ℕ} (hp : p < (pansiotMorph S).length) :
    ∃ j : ℕ, ∃ (hj : j < S.length) (o : ℕ), o < (pansiotStep (S[j]'hj)).length ∧
      p = (pansiotMorph (S.take j)).length + o ∧
      (pansiotMorph S).drop p =
        (pansiotStep (S[j]'hj)).drop o ++ pansiotMorph (S.drop (j + 1)) := by
  induction S generalizing p with
  | nil => simp at hp
  | cons a S ih =>
    rw [pansiotMorph_cons] at hp
    by_cases hpa : p < (pansiotStep a).length
    · refine ⟨0, by simp, p, hpa, by simp, ?_⟩
      simp [pansiotMorph_cons, List.drop_append, hpa.le]
    · push Not at hpa
      have hp' : p - (pansiotStep a).length < (pansiotMorph S).length := by
        rw [List.length_append] at hp; omega
      obtain ⟨j, hj, o, ho, hpeq, hdrop⟩ := ih hp'
      refine ⟨j + 1, by simp; omega, o, ho, ?_, ?_⟩
      · simp only [List.take_succ_cons, pansiotMorph_cons, List.length_append]; omega
      · rw [pansiotMorph_cons, List.drop_append, List.drop_eq_nil_of_le hpa, List.nil_append,
          hdrop]
        simp

private lemma length_pansiotMorph_take_strictMono {S : List Bool} {a b : ℕ} (ha : a < b)
    (hb : b ≤ S.length) :
    (pansiotMorph (S.take a)).length < (pansiotMorph (S.take b)).length := by
  have hsub : S.take b = S.take a ++ (S.drop a).take (b - a) := by
    conv_lhs => rw [← List.take_append_drop a S]
    rw [List.take_append, List.take_take, Nat.min_eq_right ha.le,
      List.length_take, Nat.min_eq_left (by omega : a ≤ S.length)]
  rw [hsub, pansiotMorph_append, List.length_append]
  have hne : ((S.drop a).take (b - a)).length ≥ 1 := by simp; omega
  have := two_mul_length_le_length_pansiotMorph ((S.drop a).take (b - a))
  omega

private def commonPrefix : List Bool → List Bool → List Bool
  | a :: as, b :: bs => if a = b then a :: commonPrefix as bs else []
  | _, _ => []

private lemma commonPrefix_prefix (xs ys : List Bool) :
    commonPrefix xs ys <+: xs ∧ commonPrefix xs ys <+: ys := by
  induction xs generalizing ys with
  | nil => simp [commonPrefix]
  | cons x xs ih =>
    cases ys with
    | nil => simp [commonPrefix]
    | cons y ys =>
      simp only [commonPrefix]
      split_ifs with h
      · subst h
        obtain ⟨hl, hr⟩ := ih ys
        exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hl⟩, List.cons_prefix_cons.mpr ⟨rfl, hr⟩⟩
      · exact ⟨List.nil_prefix, List.nil_prefix⟩

private lemma prefix_commonPrefix_of_prefix {w xs ys : List Bool}
    (hx : w <+: xs) (hy : w <+: ys) : w <+: commonPrefix xs ys := by
  induction w generalizing xs ys with
  | nil => exact List.nil_prefix
  | cons a w ih =>
    rcases xs with _ | ⟨x, xs⟩
    · simp at hx
    rcases ys with _ | ⟨y, ys⟩
    · simp at hy
    have hax : a = x := by simpa using hx.head (by simp)
    have hay : a = y := by simpa using hy.head (by simp)
    subst hax hay
    simp only [commonPrefix, ↓reduceIte]
    exact List.cons_prefix_cons.mpr ⟨rfl,
      ih (List.cons_prefix_cons.mp hx).2 (List.cons_prefix_cons.mp hy).2⟩

private lemma commonPrefix_append_commonPrefix (p xs ys : List Bool) :
    commonPrefix (p ++ xs) (p ++ ys) = p ++ commonPrefix xs ys := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [commonPrefix, ih]

private lemma drop_commonPrefix_head_ne {xs ys : List Bool} :
    let cp := commonPrefix xs ys
    xs.drop cp.length = [] ∨ ys.drop cp.length = [] ∨
      ∃ a ta b tb, a ≠ b ∧ xs.drop cp.length = a :: ta ∧ ys.drop cp.length = b :: tb := by
  induction xs generalizing ys with
  | nil => left; simp [commonPrefix]
  | cons x xs ih =>
    cases ys with
    | nil => right; left; simp [commonPrefix]
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy; simpa [commonPrefix] using ih (ys := ys)
      · right; right
        exact ⟨x, xs, y, ys, hxy, by simp [commonPrefix, hxy], by simp [commonPrefix, hxy]⟩

private lemma prefix_append_of_prefix_append_left {v u T : List Bool}
    (h1 : v <+: u ++ T) (h2 : v <+: T) : v <+: u ++ v := by
  refine List.prefix_iff_getElem?.mpr fun i hi ↦ ?_
  have h1' := List.prefix_iff_getElem?.mp h1 i hi
  have h2' := List.prefix_iff_getElem?.mp h2
  by_cases hiu : i < u.length
  · rw [List.getElem?_append_left hiu] at h1' ⊢; exact h1'
  · push Not at hiu
    have hiT : i - u.length < v.length := by omega
    rw [List.getElem?_append_right hiu] at h1' ⊢
    rw [List.getElem?_eq_getElem hiT]
    exact (h2' (i - u.length) hiT).symm.trans h1'

private lemma count_pansiotStep_suffix_le (b : Bool) {o : ℕ} (ho : 0 < o) :
    ((pansiotStep b).drop o).count false ≤ 2 ∧ ((pansiotStep b).drop o).count true ≤ 3 := by
  rw [pansiotStep_eq]
  rcases o with _ | o'
  · exact absurd ho (Nat.not_lt_zero 0)
  · cases b <;> rcases o' with _ | _ | _ | _ | _ | o' <;> simp [pansiotStepL]

private lemma pansiotMorph_split_drop {S : List Bool} (h00 : ¬ [false, false] <:+: S)
    {p : ℕ} (hp : p + 7 ≤ (pansiotMorph S).length) :
    ∃ (i r : ℕ) (leftOv : List Bool),
      i ≤ S.length ∧ r ≤ 5 ∧ leftOv.length = r ∧
      leftOv.count false ≤ 2 ∧ leftOv.count true ≤ 3 ∧
      p + r = (pansiotMorph (S.take i)).length ∧
      (pansiotMorph S).drop p = leftOv ++ pansiotMorph (S.drop i) ∧
      syncBoundary (((pansiotMorph S).drop p).take 7) = r := by
  obtain ⟨j, hj, o, ho, hpeq, hdrop⟩ :=
    pansiotMorph_split_pos S (p := p) (by omega : p < (pansiotMorph S).length)
  let r := if o = 0 then 0 else (pansiotStep S[j]).length - o
  let i := if o = 0 then j else j + 1
  let leftOv := if o = 0 then [] else (pansiotStep S[j]).drop o
  refine ⟨i, r, leftOv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : o = 0 <;> simp [i, h] <;> omega
  · by_cases h : o = 0
    · simp [r, h]
    · simp only [r, h, ↓reduceIte]
      have ho' : o < (pansiotStepL S[j]).length := by simpa [pansiotStep_eq] using ho
      rw [pansiotStep_eq]
      cases hb : S[j] <;> simp [pansiotStepL, hb] at ho' ⊢ <;> omega
  · by_cases h : o = 0 <;> simp [leftOv, r, h]
  · by_cases h : o = 0
    · simp [leftOv, h]
    · simp only [leftOv, h, ↓reduceIte]
      exact (count_pansiotStep_suffix_le S[j] (Nat.pos_of_ne_zero h)).1
  · by_cases h : o = 0
    · simp [leftOv, h]
    · simp only [leftOv, h, ↓reduceIte]
      exact (count_pansiotStep_suffix_le S[j] (Nat.pos_of_ne_zero h)).2
  · by_cases h : o = 0
    · simp [i, r, h, hpeq]
    · have htake : S.take (j + 1) = S.take j ++ [S[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
      simp only [i, r, h, ↓reduceIte, htake, pansiotMorph_append, pansiotMorph_cons,
        pansiotMorph_nil, List.append_nil, List.length_append]
      omega
  · rw [hdrop]
    by_cases h : o = 0
    · simp only [h, ↓reduceIte, List.drop_zero, leftOv, i, List.nil_append]
      rw [← pansiotMorph_cons, List.getElem_cons_drop]
    · simp [leftOv, i, h]
  · have hdrop' : (pansiotMorph S).drop p = (pansiotMorph (S.drop j)).drop o := by
      conv_lhs => rw [← List.take_append_drop j S, pansiotMorph_append, hpeq, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
    have h00_j : ¬ [false, false] <:+: S.drop j := fun h ↦ h00 (h.trans ⟨S.take j, [], by simp⟩)
    have hhead : S.drop j = S[j] :: S.drop (j + 1) := (List.getElem_cons_drop hj).symm
    have h7 : 7 ≤ ((pansiotMorph (S.drop j)).drop o).length := by
      have : ((pansiotMorph S).drop p).length = (pansiotMorph S).length - p := List.length_drop
      rw [← hdrop']; omega
    rw [hdrop', hhead]
    exact syncBoundary_pansiotMorph (hhead ▸ h00_j) ho (hhead ▸ h7)

private lemma pansiot_desubstitution {S Z : List Bool} {n k : ℕ}
    (h00 : ¬ [false, false] <:+: S) (hZ : Z <:+: pansiotMorph S) (hZlen : Z.length = n + k)
    (hn : 1 ≤ n) (hk : 7 ≤ k) (hrep : Z.take k = (Z.drop n).take k) :
    ∃ Z₁ u₁ v₁ leftOv rightOv : List Bool,
      Z₁ <:+: S ∧ u₁ ≠ [] ∧ Z₁.length = u₁.length + v₁.length ∧
      u₁ = Z₁.take u₁.length ∧ v₁ = Z₁.take v₁.length ∧
      v₁ = (Z₁.drop u₁.length).take v₁.length ∧
      (Z.take n).length = (pansiotMorph u₁).length ∧
      (Z.take n).count false = (pansiotMorph u₁).count false ∧
      (Z.take n).count true = (pansiotMorph u₁).count true ∧
      (pansiotWordPerm (Z.take n) = 1 ↔ pansiotWordPerm u₁ = 1) ∧
      k ≤ (pansiotMorph v₁).length + 8 ∧
      Z.take k <+: leftOv ++ pansiotMorph v₁ ++ rightOv ∧
      leftOv.count false ≤ 2 ∧ leftOv.count true ≤ 3 ∧
      rightOv.count false ≤ 1 ∧ rightOv.count true ≤ 2 := by
  rcases hZ with ⟨l, r, hlr⟩
  set pos := l.length
  have hpos_bound : pos + n + k ≤ (pansiotMorph S).length := by
    have := congrArg List.length hlr; simp only [List.length_append, hZlen] at this; omega
  have hZ_eq : Z = ((pansiotMorph S).drop pos).take (n + k) := by
    have := congrArg (fun z ↦ (z.drop pos).take (n + k)) hlr.symm
    rw [List.append_assoc, List.drop_append_of_le_length le_rfl,
      List.drop_length, List.nil_append, List.take_left' (by omega)] at this
    exact this.symm
  obtain ⟨i₀, r₀, leftOv, hi₀, hr₀, hleftOv_len, hleftOv_c0, hleftOv_c1, hpos_i₀, hdrop_i₀,
    hsync0⟩ := pansiotMorph_split_drop h00 (p := pos) (by omega)
  obtain ⟨i₁, r₁, leftOv₁, hi₁, hr₁, hleftOv₁_len, _, _, hposn_i₁, hdrop_i₁, hsync1⟩ :=
    pansiotMorph_split_drop h00 (p := pos + n) (by omega)
  have hZ_take7 : Z.take 7 = (((pansiotMorph S).drop pos).take 7) := by
    rw [hZ_eq, List.take_take, Nat.min_eq_left (by omega)]
  have hZn_take7 : (Z.drop n).take 7 = (((pansiotMorph S).drop (pos + n)).take 7) := by
    rw [hZ_eq, List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]
  have hr_eq : r₀ = r₁ := by
    have h7 : Z.take 7 = (Z.drop n).take 7 := by
      simpa [List.take_take, Nat.min_eq_left hk] using congrArg (List.take 7) hrep
    rw [← hsync0, ← hsync1, ← hZ_take7, ← hZn_take7, h7]
  have hi_lt : i₀ < i₁ := by
    by_contra! hi_ge
    have hi_le : (pansiotMorph (S.take i₁)).length ≤ (pansiotMorph (S.take i₀)).length := by
      rcases eq_or_lt_of_le hi_ge with h | h
      · rw [h]
      · exact (length_pansiotMorph_take_strictMono h hi₀).le
    omega
  let u₁ := (S.drop i₀).take (i₁ - i₀)
  have hu₁_ne : u₁ ≠ [] := by rw [← List.length_pos_iff_ne_nil]; simp [u₁]; omega
  have hS_i₁ : S.take i₁ = S.take i₀ ++ u₁ := by
    conv_lhs => rw [← List.take_append_drop i₀ S]
    rw [List.take_append, List.take_take, Nat.min_eq_right hi_lt.le,
      List.length_take, Nat.min_eq_left (by omega : i₀ ≤ S.length)]
  have hmorph_u₁_len : (pansiotMorph u₁).length = n := by
    have := congrArg (List.length ∘ pansiotMorph) hS_i₁
    simp only [Function.comp_apply, pansiotMorph_append, List.length_append] at this
    omega
  have hS_drop_i₀ : S.drop i₀ = u₁ ++ S.drop i₁ := by
    conv_lhs => rw [← List.take_append_drop (i₁ - i₀) (S.drop i₀)]
    rw [List.drop_drop, show i₀ + (i₁ - i₀) = i₁ by omega]
  have hZ_drop_r₀ : (Z.drop n).take r₀ = Z.take r₀ := by
    simpa [List.take_take, Nat.min_eq_left (by omega : r₀ ≤ k)] using
      (congrArg (List.take r₀) hrep).symm
  have hZ_take_r₀ : Z.take r₀ = leftOv := by
    rw [hZ_eq, List.take_take, Nat.min_eq_left (by omega : r₀ ≤ n + k), hdrop_i₀,
      List.take_append_of_le_length hleftOv_len.ge, List.take_of_length_le hleftOv_len.le]
  have hconj : leftOv ++ pansiotMorph u₁ = Z.take n ++ leftOv := by
    have hlen_lu : (leftOv ++ pansiotMorph u₁).length = n + r₀ := by
      simp [hleftOv_len, hmorph_u₁_len]; omega
    have h1 : Z.take (n + r₀) = leftOv ++ pansiotMorph u₁ := by
      rw [hZ_eq, List.take_take, Nat.min_eq_left (by omega : n + r₀ ≤ n + k),
        hdrop_i₀, hS_drop_i₀, pansiotMorph_append, ← List.append_assoc, ← hlen_lu, List.take_left]
    have h2 : Z.take (n + r₀) = Z.take n ++ (Z.drop n).take r₀ := by
      conv_lhs => rw [← List.take_append_drop n Z]
      rw [List.take_append, List.take_take, Nat.min_eq_right (by omega : n ≤ n + r₀),
        List.length_take, hZlen, Nat.min_eq_left (by omega : n ≤ n + k), Nat.add_sub_cancel_left]
    rw [← h1, h2, hZ_drop_r₀, hZ_take_r₀]
  have hleftOv_eq : leftOv₁ = leftOv := by
    have h1 : (Z.drop n).take r₀ = leftOv₁ := by
      rw [hZ_eq, List.drop_take, List.take_take, Nat.min_eq_left (by omega : r₀ ≤ n + k - n),
        List.drop_drop, hdrop_i₁,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [← hZ_take_r₀, ← hZ_drop_r₀, h1]
  let T₀ := S.drop i₀
  let T₁ := S.drop i₁
  let v₁ := commonPrefix T₀ T₁
  let Z₁ := u₁ ++ v₁
  have hv₁_T₀ : v₁ <+: T₀ := (commonPrefix_prefix T₀ T₁).1
  have hv₁_T₁ : v₁ <+: T₁ := (commonPrefix_prefix T₀ T₁).2
  have hZ₁_infix : Z₁ <:+: S := by
    rcases hv₁_T₁ with ⟨t, ht⟩
    have h1 : u₁ ++ v₁ <+: u₁ ++ T₁ := ⟨t, by rw [List.append_assoc, ht]⟩
    rw [← hS_drop_i₀] at h1
    exact h1.isInfix.trans ⟨S.take i₀, [], by simp⟩
  have hv₁_pref_Z₁ : v₁ <+: Z₁ :=
    prefix_append_of_prefix_append_left (hS_drop_i₀ ▸ hv₁_T₀) hv₁_T₁
  let w := (pansiotMorph T₀).take (k - r₀)
  have hZ_k₀ : Z.take k = leftOv ++ w := by
    rw [hZ_eq, List.take_take, Nat.min_eq_left (by omega : k ≤ n + k), hdrop_i₀,
      List.take_append, List.take_of_length_le (by omega), hleftOv_len]
  have hw_T₁ : w <+: pansiotMorph T₁ := by
    have hZ_k₁ : (Z.drop n).take k = leftOv ++ (pansiotMorph T₁).take (k - r₀) := by
      rw [hZ_eq, List.drop_take, List.take_take, Nat.min_eq_left (by omega : k ≤ n + k - n),
        List.drop_drop, hdrop_i₁, List.take_append,
        List.take_of_length_le (by omega), hleftOv₁_len, ← hr_eq, hleftOv_eq]
    have hw_eq : w = (pansiotMorph T₁).take (k - r₀) :=
      List.append_cancel_left (hZ_k₀.symm.trans (hrep.trans hZ_k₁))
    rw [hw_eq]; exact List.take_prefix _ _
  let T₀' := T₀.drop v₁.length
  let T₁' := T₁.drop v₁.length
  have hT₀_eq : T₀ = v₁ ++ T₀' := by
    conv_lhs => rw [← List.take_append_drop v₁.length T₀, ← List.prefix_iff_eq_take.mp hv₁_T₀]
  have hT₁_eq : T₁ = v₁ ++ T₁' := by
    conv_lhs => rw [← List.take_append_drop v₁.length T₁, ← List.prefix_iff_eq_take.mp hv₁_T₁]
  let rightOv := commonPrefix (pansiotMorph T₀') (pansiotMorph T₁')
  have hw_pref_cp : w <+: pansiotMorph v₁ ++ rightOv := by
    have hcp := prefix_commonPrefix_of_prefix (List.take_prefix _ _) hw_T₁
    rw [hT₀_eq, hT₁_eq, pansiotMorph_append, pansiotMorph_append,
      commonPrefix_append_commonPrefix, ← pansiotMorph_append, ← hT₀_eq] at hcp
    exact hcp
  have hrightOv_sub : rightOv <+: [true, false, true] := by
    rcases drop_commonPrefix_head_ne (xs := T₀) (ys := T₁) with
      h0 | h1 | ⟨a, ta, b, tb, hab, hda, hdb⟩
    · simp [rightOv, show T₀' = [] from h0, commonPrefix]
    · simp [rightOv, show T₁' = [] from h1, commonPrefix]
    · simp only [rightOv, show T₀' = a :: ta from hda, show T₁' = b :: tb from hdb,
        pansiotMorph_cons, pansiotStep_eq]
      cases a <;> cases b
      · exact absurd rfl hab
      · cases tb with
        | nil => simp [pansiotStepL, commonPrefix]
        | cons c tc =>
          rw [pansiotMorph_cons, (pansiotStep_starts_with c).choose_spec]
          simp [pansiotStepL, commonPrefix]
      · cases ta with
        | nil => simp [pansiotStepL, commonPrefix]
        | cons c tc =>
          rw [pansiotMorph_cons, (pansiotStep_starts_with c).choose_spec]
          simp [pansiotStepL, commonPrefix]
      · exact absurd rfl hab
  have hrightOv_c0 : rightOv.count false ≤ 1 := by
    rcases hrightOv_sub with ⟨q, hq⟩
    have := congrArg (List.count false) hq; rw [List.count_append] at this
    have : ([true, false, true] : List Bool).count false = 1 := by decide
    omega
  have hrightOv_c1 : rightOv.count true ≤ 2 := by
    rcases hrightOv_sub with ⟨q, hq⟩
    have := congrArg (List.count true) hq; rw [List.count_append] at this
    have : ([true, false, true] : List Bool).count true = 2 := by decide
    omega
  have hv_pref : Z.take k <+: leftOv ++ pansiotMorph v₁ ++ rightOv := by
    rw [hZ_k₀, List.append_assoc]
    rcases hw_pref_cp with ⟨q, hq⟩
    exact ⟨q, by rw [List.append_assoc, hq]⟩
  refine ⟨Z₁, u₁, v₁, leftOv, rightOv, hZ₁_infix, hu₁_ne, List.length_append, by simp [Z₁],
    List.prefix_iff_eq_take.mp hv₁_pref_Z₁, by simp [Z₁], ?_, ?_, ?_, ?_, ?_,
    hv_pref, hleftOv_c0, hleftOv_c1, hrightOv_c0, hrightOv_c1⟩
  · have := congrArg List.length hconj; simp only [List.length_append] at this; omega
  · have := congrArg (List.count false) hconj; simp only [List.count_append] at this; omega
  · have := congrArg (List.count true) hconj; simp only [List.count_append] at this; omega
  · exact (pansiotWordPerm_eq_one_iff_of_conj hconj).symm.trans
      (pansiotWordPerm_pansiotMorph_eq_one_iff u₁)
  · have := hv_pref.length_le
    simp only [List.length_take, hZlen, Nat.min_eq_left (by omega : k ≤ n + k),
      List.length_append] at this
    have hro := hrightOv_sub.length_le; simp at hro; omega

end Desubstitution

section WeightedInequality

private noncomputable def pansiotAlpha : ℝ := (1 + Real.sqrt 17) / 2

private lemma pansiotAlpha_gt : (5 / 2 : ℝ) < pansiotAlpha := by
  have h4 : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold pansiotAlpha; linarith

private lemma pansiotAlpha_lt : pansiotAlpha < (13 / 5 : ℝ) := by
  have h21 : Real.sqrt 17 < (21 / 5 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold pansiotAlpha; linarith

private lemma pansiotAlpha_sq : pansiotAlpha ^ 2 = pansiotAlpha + 4 := by
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  unfold pansiotAlpha; linarith [show ((1 + Real.sqrt 17) / 2) ^ 2 =
    (1 + 2 * Real.sqrt 17 + Real.sqrt 17 ^ 2) / 4 by ring]

private noncomputable def pansiotMu (w : List Bool) : ℝ :=
  pansiotAlpha * (w.count false : ℝ) + (w.count true : ℝ)

private lemma pansiotMu_pansiotMorph (w : List Bool) :
    pansiotMu (pansiotMorph w) = (pansiotAlpha + 1) * pansiotMu w := by
  simp only [pansiotMu, count_false_pansiotMorph, count_true_pansiotMorph]
  push_cast
  have hsq := pansiotAlpha_sq
  have : pansiotAlpha ^ 2 = pansiotAlpha * pansiotAlpha := sq pansiotAlpha
  nlinarith

private lemma pansiotMu_le_of_prefix_append {v A B C : List Bool} (h : v <+: A ++ B ++ C) :
    pansiotMu v ≤ pansiotMu A + pansiotMu B + pansiotMu C := by
  rcases h with ⟨q, hq⟩
  have hc0 : (v.count false : ℝ) ≤ (A.count false : ℝ) + B.count false + C.count false := by
    exact_mod_cast (by have := congrArg (List.count false) hq; simp at this; omega :
      v.count false ≤ A.count false + B.count false + C.count false)
  have hc1 : (v.count true : ℝ) ≤ (A.count true : ℝ) + B.count true + C.count true := by
    exact_mod_cast (by have := congrArg (List.count true) hq; simp at this; omega :
      v.count true ≤ A.count true + B.count true + C.count true)
  have ha0 : (0 : ℝ) ≤ pansiotAlpha := by linarith [pansiotAlpha_gt]
  simp only [pansiotMu]; nlinarith

private lemma pansiotMu_lower_of_avoids_ttt {v : List Bool}
    (hv : ¬ [true, true, true] <:+: v) :
    (3 / 2 : ℝ) * (v.length : ℝ) - 1 ≤ pansiotMu v := by
  have hlen : (v.length : ℝ) ≤ 3 * (v.count false : ℝ) + 2 := by
    exact_mod_cast length_le_three_mul_count_false_add_two hv
  have hc' : (v.count false : ℝ) + v.count true = v.length := by
    exact_mod_cast List.count_false_add_count_true v
  have ha := pansiotAlpha_gt
  have h0 : (0 : ℝ) ≤ (v.count false : ℝ) := Nat.cast_nonneg _
  simp only [pansiotMu]; nlinarith

private lemma pansiotMu_nonneg (w : List Bool) : 0 ≤ pansiotMu w := by
  have ha0 : (0 : ℝ) ≤ pansiotAlpha := by linarith [pansiotAlpha_gt]
  have h0 : (0 : ℝ) ≤ (w.count false : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (w.count true : ℝ) := Nat.cast_nonneg _
  simp only [pansiotMu]; nlinarith

private lemma two_mul_pansiotMu_le_length_morph (w : List Bool) :
    2 * pansiotMu w ≤ ((pansiotMorph w).length : ℝ) := by
  have ha := pansiotAlpha_lt
  have h0 : (0 : ℝ) ≤ (w.count false : ℝ) := Nat.cast_nonneg _
  have hlen : ((pansiotMorph w).length : ℝ) =
      6 * (w.count false : ℝ) + 2 * (w.count true : ℝ) := by
    exact_mod_cast length_pansiotMorph w
  simp only [pansiotMu, hlen]; nlinarith

private lemma length_morph_le_twelve_fifths_pansiotMu (w : List Bool) :
    ((pansiotMorph w).length : ℝ) ≤ (12 / 5 : ℝ) * pansiotMu w := by
  have ha := pansiotAlpha_gt
  have h0 : (0 : ℝ) ≤ (w.count false : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (w.count true : ℝ) := Nat.cast_nonneg _
  have hlen : ((pansiotMorph w).length : ℝ) =
      6 * (w.count false : ℝ) + 2 * (w.count true : ℝ) := by
    exact_mod_cast length_pansiotMorph w
  simp only [pansiotMu, hlen]; nlinarith

private lemma pansiotMu_upper_of_length (v : List Bool) :
    pansiotMu v ≤ (13 / 5 : ℝ) * (v.length : ℝ) := by
  have ha := pansiotAlpha_lt
  have h0 : (0 : ℝ) ≤ (v.count false : ℝ) := Nat.cast_nonneg _
  have h1 : (0 : ℝ) ≤ (v.count true : ℝ) := Nat.cast_nonneg _
  have hc : (v.count false : ℝ) + v.count true = v.length := by
    exact_mod_cast List.count_false_add_count_true v
  simp only [pansiotMu]; nlinarith

private lemma pansiotMu_bound_of_rational {u v : List Bool}
    (hmu : 52 * v.count false + 20 * v.count true + 104 ≤ 15 * u.count false + 6 * u.count true) :
    pansiotMu v + 5 ≤ (3 / 10 : ℝ) * pansiotMu u := by
  have ha1 := pansiotAlpha_gt
  have ha2 := pansiotAlpha_lt
  have h0v : (0 : ℝ) ≤ (v.count false : ℝ) := Nat.cast_nonneg _
  have h0u : (0 : ℝ) ≤ (u.count false : ℝ) := Nat.cast_nonneg _
  have hrat : (52 : ℝ) * (v.count false : ℝ) + 20 * (v.count true : ℝ) + 104 ≤
      15 * (u.count false : ℝ) + 6 * (u.count true : ℝ) := by exact_mod_cast hmu
  simp only [pansiotMu]; nlinarith

private lemma pansiotMu_step_bound_three_tenths {Z u₁ v₁ leftOv rightOv : List Bool}
    (hconj_c0 : (Z.take (pansiotMorph u₁).length).count false = (pansiotMorph u₁).count false)
    (hconj_c1 : (Z.take (pansiotMorph u₁).length).count true = (pansiotMorph u₁).count true)
    (hv_pref : Z.take (Z.length - (pansiotMorph u₁).length) <+:
      leftOv ++ pansiotMorph v₁ ++ rightOv)
    (hl0 : leftOv.count false ≤ 2) (hl1 : leftOv.count true ≤ 3)
    (hr0 : rightOv.count false ≤ 1) (hr1 : rightOv.count true ≤ 2)
    (hmu1 : pansiotMu v₁ + 5 ≤ (3 / 10 : ℝ) * pansiotMu u₁) :
    pansiotMu (Z.take (Z.length - (pansiotMorph u₁).length)) + 5 ≤
      (3 / 10 : ℝ) * pansiotMu (Z.take (pansiotMorph u₁).length) := by
  have ha0 : (0 : ℝ) ≤ pansiotAlpha := by linarith [pansiotAlpha_gt]
  have hleft : pansiotMu leftOv ≤ 2 * pansiotAlpha + 3 := by
    have : (leftOv.count false : ℝ) ≤ 2 := by exact_mod_cast hl0
    have : (leftOv.count true : ℝ) ≤ 3 := by exact_mod_cast hl1
    simp only [pansiotMu]; nlinarith
  have hright : pansiotMu rightOv ≤ pansiotAlpha + 2 := by
    have : (rightOv.count false : ℝ) ≤ 1 := by exact_mod_cast hr0
    have : (rightOv.count true : ℝ) ≤ 2 := by exact_mod_cast hr1
    simp only [pansiotMu]; nlinarith
  have hsub := pansiotMu_le_of_prefix_append hv_pref
  have hmorph_v := pansiotMu_pansiotMorph v₁
  have hmorph_u := pansiotMu_pansiotMorph u₁
  have hZu : pansiotMu (Z.take (pansiotMorph u₁).length) = pansiotMu (pansiotMorph u₁) := by
    simp only [pansiotMu, hconj_c0, hconj_c1]
  have hmul := mul_le_mul_of_nonneg_left hmu1
    (by linarith [pansiotAlpha_gt] : 0 ≤ pansiotAlpha + 1)
  have ha_gt := pansiotAlpha_gt
  rw [hZu, hmorph_u]; nlinarith

private def pansiotStep4 (b : Bool) : List Bool :=
  pansiotMorphL (pansiotMorphL (pansiotMorphL (pansiotStepL b)))

private lemma pansiotStep4_eq (b : Bool) :
    pansiotStep4 b = pansiotMorph (pansiotMorph (pansiotMorph (pansiotStep b))) := by
  simp only [pansiotStep4, pansiotMorph_eq, pansiotStep_eq]

private lemma pansiotMorph_four_iter_add (m : ℕ) :
    pansiotIter (m + 4) = (pansiotIter m).flatMap pansiotStep4 := by
  have hm : ∀ u : List Bool,
      pansiotMorph (pansiotMorph (pansiotMorph (pansiotMorph u))) = u.flatMap pansiotStep4 := by
    intro u
    induction u with
    | nil => simp [pansiotMorph_nil]
    | cons b u ih =>
      simp only [pansiotMorph_cons, pansiotMorph_append, List.flatMap_cons, pansiotStep4_eq, ih]
  simpa [pansiotIter_succ] using hm (pansiotIter m)

private def w4f : List Bool := pansiotStep4 false

private def w4t : List Bool := pansiotStep4 true

private def w4A : List Bool := w4f ++ w4t.take 62

private def w4B : List Bool := w4t ++ w4t.take 62

private lemma pansiotStep4_take62_eq : w4f.take 62 = w4t.take 62 := by decide

private lemma w4t_length_eq : w4t.length = 100 := by
  simp only [w4t, pansiotStep4_eq, length_pansiotMorph, count_false_pansiotMorph,
    count_true_pansiotMorph, pansiotStep_eq]; decide

private lemma w4f_length_eq : w4f.length = 256 := by
  simp only [w4f, pansiotStep4_eq, length_pansiotMorph, count_false_pansiotMorph,
    count_true_pansiotMorph, pansiotStep_eq]; decide

private lemma infix_w4A_or_w4B_of_flatMap {S W : List Bool} (h00 : ¬ [false, false] <:+: S)
    (hW : W <:+: S.flatMap pansiotStep4) (hWlen : W.length ≤ 63) :
    W <:+: w4A ∨ W <:+: w4B := by
  induction S generalizing W with
  | nil =>
    left
    rcases hW with ⟨l, r, hlr⟩
    have hnil : W = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length hlr
      simp only [List.flatMap_nil, List.length_append, List.length_nil] at this; omega)
    subst hnil; exact List.nil_infix
  | cons b S ih =>
    have h00' : ¬ [false, false] <:+: S := fun h ↦ h00 (h.trans ⟨[b], [], by simp⟩)
    rcases hW with ⟨l, r, hlr⟩
    rw [List.flatMap_cons] at hlr
    let A := pansiotStep4 b
    let B := S.flatMap pansiotStep4
    by_cases hright : A.length ≤ l.length
    · refine ih h00' ⟨l.drop A.length, r, ?_⟩ hWlen
      have := congrArg (List.drop A.length) hlr
      rw [List.append_assoc, List.drop_append_of_le_length hright, List.drop_left,
        ← List.append_assoc] at this
      exact this
    · push Not at hright
      have hW_take : W <:+: A ++ B.take 62 := by
        refine ⟨l, (A ++ B.take 62).drop (l.length + W.length), ?_⟩
        have hsum : l.length + W.length ≤ A.length + 62 := by omega
        have hpre : l ++ W <+: A ++ B := ⟨r, by simpa [List.append_assoc] using hlr⟩
        have hslice : (A ++ B).take (A.length + 62) = A ++ B.take 62 := by
          rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left]
        have hlw : l ++ W = (A ++ B.take 62).take (l.length + W.length) := by
          have h1 := List.prefix_iff_eq_take.mp hpre
          rw [List.length_append] at h1
          have h2 := congrArg (List.take (l.length + W.length)) hslice
          rw [List.take_take, Nat.min_eq_left hsum] at h2
          rw [h1, h2]
        rw [hlw, List.take_append_drop]
      have hBtake : B = [] ∨ B.take 62 = w4t.take 62 := by
        cases S with
        | nil => left; rfl
        | cons c S' =>
          have h62 : 62 ≤ (pansiotStep4 c).length := by
            cases c
            · exact w4f_length_eq ▸ by omega
            · exact w4t_length_eq ▸ by omega
          right
          rw [show B.take 62 = (pansiotStep4 c).take 62 from by
            simp only [B, List.flatMap_cons, List.take_append_of_le_length h62]]
          cases c <;> [exact pansiotStep4_take62_eq; rfl]
      cases b <;> [left; right] <;> rcases hBtake with hnil | h62
      · rw [hnil, List.take_nil, List.append_nil] at hW_take
        exact hW_take.trans ⟨[], w4t.take 62, rfl⟩
      · rwa [h62] at hW_take
      · rw [hnil, List.take_nil, List.append_nil] at hW_take
        exact hW_take.trans ⟨[], w4t.take 62, rfl⟩
      · rwa [h62] at hW_take

private lemma infix_w4A_or_w4B {m : ℕ} {W : List Bool} (hW : W <:+: pansiotIter m)
    (hWlen : W.length ≤ 63) : W <:+: w4A ∨ W <:+: w4B := by
  by_cases hm : m ≤ 4
  · right
    have hp := pansiotIter_prefix_of_le hm
    have h4 : pansiotIter 4 = w4t := by rw [pansiotIter_eq]; rfl
    exact (h4 ▸ hW.trans hp.isInfix).trans ⟨[], w4t.take 62, by simp [w4B]⟩
  · push Not at hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 4 := ⟨m - 4, by omega⟩
    rw [pansiotMorph_four_iter_add] at hW
    exact infix_w4A_or_w4B_of_flatMap (pansiotIter_avoids_false_false m') hW hWlen

private def isS4Id : S4 × S4 × S4 × S4 → Bool
  | (.a0, .a1, .a2, .a3) => true
  | _ => false

private lemma isS4Id_eq_true_iff (q : S4 × S4 × S4 × S4) :
    isS4Id q = true ↔ q = (.a0, .a1, .a2, .a3) := by
  rcases q with ⟨x, y, z, w⟩
  cases x <;> cases y <;> cases z <;> cases w <;> simp [isS4Id]

private def checkPrefixK : ℕ → List Bool → List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | _, [], _, _, _, _, _, _, _ => true
  | _, _, [], _, _, _, _, _, _ => true
  | fuel + 1, b :: vrest, b2 :: rest'', n, c0u, c1u, k, c0v, c1v =>
    let ok5 := Nat.ble (5 * (k + 3)) (2 * n)
    let okMu := if Nat.ble 12 n then
      Nat.ble (52 * c0v + 20 * c1v + 104) (15 * c0u + 6 * c1u) else true
    if ok5 && okMu then
      if (if b then b2 else !b2) then
        checkPrefixK fuel vrest rest'' n c0u c1u (k + 1)
          (if b then c0v else c0v + 1) (if b then c1v + 1 else c1v)
      else true
    else false

private def checkStart (orig : List Bool) :
    ℕ → ℕ → ℕ → ℕ → S4 × S4 × S4 × S4 → List Bool → Bool
  | 0, _, _, _, _, _ => true
  | _, _, _, _, _, [] => true
  | fuel + 1, n, c0u, c1u, q, b :: bs =>
    let q' := s4Step b q
    let c0u' := if b then c0u else c0u + 1
    let c1u' := if b then c1u + 1 else c1u
    let ok := if isS4Id q' then
      checkPrefixK 16 orig bs n c0u' c1u' 0 0 0 else true
    if ok then checkStart orig fuel (n + 1) c0u' c1u' q' bs else false

private def checkN : ℕ → List Bool → Bool
  | 0, _ => true
  | _, [] => true
  | N + 1, w@(_ :: ws) => checkStart w 46 1 0 0 (.a0, .a1, .a2, .a3) w && checkN N ws

private lemma check4A1 : checkN 64 w4A = true := by decide

private lemma check4A2 : checkN 64 (w4A.drop 64) = true := by decide

private lemma check4A3 : checkN 64 (w4A.drop 128) = true := by decide

private lemma check4A4 : checkN 64 (w4A.drop 192) = true := by decide

private lemma check4B : checkN 100 w4B = true := by decide

private lemma checkPrefixK_ite_true {a b : Bool} (h : (if a = true then b else false) = true) :
    a = true ∧ b = true := by
  cases a <;> simp_all

private lemma checkPrefixK_sound {fuel : ℕ} {orig rest' : List Bool} {n c0u c1u k c0v c1v : ℕ}
    (hchk : checkPrefixK fuel orig rest' n c0u c1u k c0v c1v = true)
    (v : List Bool) (hv_orig : v <+: orig) (hv_rest : v <+: rest')
    (horig_gt : v.length < orig.length) (hrest_gt : v.length < rest'.length) :
    5 * (k + v.length + 3) ≤ 2 * n ∧
      (12 ≤ n → 52 * (c0v + v.count false) + 20 * (c1v + v.count true) + 104 ≤
        15 * c0u + 6 * c1u) := by
  induction v generalizing fuel orig rest' k c0v c1v with
  | nil =>
    rcases fuel with _ | fuel'; · simp [checkPrefixK] at hchk
    rcases orig with _ | ⟨b, vrest⟩; · simp at horig_gt
    rcases rest' with _ | ⟨b2, rest''⟩; · simp at hrest_gt
    simp only [checkPrefixK] at hchk
    have hok := (checkPrefixK_ite_true hchk).1
    simp only [Bool.and_eq_true, Nat.ble_eq] at hok
    refine ⟨by simpa using hok.1, fun hn ↦ ?_⟩
    have h2 := hok.2
    simp only [hn, ↓reduceIte] at h2
    exact by simpa using Nat.ble_eq.mp h2
  | cons x v ih =>
    rcases fuel with _ | fuel'; · simp [checkPrefixK] at hchk
    rcases orig with _ | ⟨b, vrest⟩; · simp at horig_gt
    rcases rest' with _ | ⟨b2, rest''⟩; · simp at hrest_gt
    have hxb : x = b := by simpa using hv_orig.head (by simp)
    have hxb2 : x = b2 := by simpa using hv_rest.head (by simp)
    subst hxb
    have hbb2 : (if x then b2 else !b2) = true := by cases x <;> simp [hxb2]
    have hv_orig' : v <+: vrest := (List.cons_prefix_cons.mp hv_orig).2
    have hv_rest' : v <+: rest'' := (List.cons_prefix_cons.mp hv_rest).2
    simp only [checkPrefixK, hbb2, ↓reduceIte] at hchk
    have hnext := (checkPrefixK_ite_true hchk).2
    have hrec := ih hnext hv_orig' hv_rest' (by simp at horig_gt; omega)
      (by simp at hrest_gt; omega)
    refine ⟨by simp; omega, fun hn12 ↦ ?_⟩
    have h12' := hrec.2 hn12
    cases x <;> simp at h12' ⊢ <;> omega

private lemma checkStart_sound {orig bs : List Bool} {fuel n c0u c1u : ℕ}
    {q : S4 × S4 × S4 × S4}
    (hn1 : 1 ≤ n) (hchk : checkStart orig fuel n c0u c1u q bs = true)
    (u₁ v₁ : List Bool) (huv : u₁ ++ v₁ <+: bs)
    (hu_ne : u₁ ≠ []) (hfuel : u₁.length ≤ fuel)
    (hc0 : c0u = (orig.take (n - 1)).count false)
    (hc1 : c1u = (orig.take (n - 1)).count true)
    (hq : q = (orig.take (n - 1)).foldl (fun p b ↦ s4Step b p) (.a0, .a1, .a2, .a3))
    (horig : orig = orig.take (n - 1) ++ bs)
    (hperm : pansiotWordPerm (orig.take (n - 1) ++ u₁) = 1)
    (hv_orig : v₁ <+: orig) (hrest_gt : v₁.length < (bs.drop u₁.length).length) :
    5 * (v₁.length + 3) ≤ 2 * (n - 1 + u₁.length) ∧
      (12 ≤ n - 1 + u₁.length →
        52 * v₁.count false + 20 * v₁.count true + 104 ≤
          15 * (orig.take (n - 1) ++ u₁).count false +
            6 * (orig.take (n - 1) ++ u₁).count true) := by
  induction u₁ generalizing fuel bs n c0u c1u q with
  | nil => exact absurd rfl hu_ne
  | cons b u₁' ih =>
    rcases fuel with _ | fuel'; · simp at hfuel
    rcases bs with _ | ⟨b', bs'⟩; · simp at huv
    have hbb' : b = b' := (List.cons_prefix_cons.mp huv).1
    subst hbb'
    have huv' : u₁' ++ v₁ <+: bs' := (List.cons_prefix_cons.mp huv).2
    simp only [checkStart] at hchk
    have hlen_t : (orig.take (n - 1)).length = n - 1 := by
      have := congrArg List.length horig
      simp only [List.length_append, List.length_cons] at this
      rw [List.length_take] at this ⊢; omega
    have hlen_lt : n - 1 < orig.length := by
      have := congrArg List.length horig
      simp only [List.length_append, List.length_cons] at this; omega
    have hdrop : orig.drop (n - 1) = b :: bs' := by
      have := congrArg (List.drop (n - 1)) horig
      rwa [List.drop_left' hlen_t] at this
    have hb_eq : orig[n - 1]'hlen_lt = b := by
      rw [List.drop_eq_getElem_cons hlen_lt] at hdrop; exact (List.cons.inj hdrop).1
    have htake_succ : orig.take n = orig.take (n - 1) ++ [b] := by
      have hs : (n - 1) + 1 = n := by omega
      conv_lhs => rw [← hs]
      rw [List.take_add_one, List.getElem?_eq_getElem hlen_lt, hb_eq, Option.toList_some]
    have hq' : s4Step b q =
        (orig.take n).foldl (fun p x ↦ s4Step x p) (.a0, .a1, .a2, .a3) := by
      rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hq]
    have hc0' : (if b then c0u else c0u + 1) = (orig.take n).count false := by
      rw [htake_succ, List.count_append, hc0]; cases b <;> simp
    have hc1' : (if b then c1u + 1 else c1u) = (orig.take n).count true := by
      rw [htake_succ, List.count_append, hc1]; cases b <;> simp
    have horig' : orig = orig.take n ++ bs' := by
      rw [htake_succ, List.append_assoc, List.singleton_append]; exact horig
    have hchk_if : (if isS4Id (s4Step b q) then
        checkPrefixK 16 orig bs' n (if b then c0u else c0u + 1)
          (if b then c1u + 1 else c1u) 0 0 0 else true) = true ∧
        checkStart orig fuel' (n + 1) (if b then c0u else c0u + 1)
          (if b then c1u + 1 else c1u) (s4Step b q) bs' = true := by
      by_cases hcond : (if isS4Id (s4Step b q) then
          checkPrefixK 16 orig bs' n (if b then c0u else c0u + 1)
            (if b then c1u + 1 else c1u) 0 0 0 else true) = true
      · simp only [hcond, ↓reduceIte] at hchk; exact ⟨hcond, hchk⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
    cases u₁' with
    | nil =>
      rw [htake_succ.symm] at hperm
      have hs4 := (pansiotWordPerm_eq_one_iff_s4 (orig.take n)).mp hperm
      rw [← hq'] at hs4
      have hid : isS4Id (s4Step b q) = true := (isS4Id_eq_true_iff _).mpr hs4
      have hchkK : checkPrefixK 16 orig bs' n (if b then c0u else c0u + 1)
          (if b then c1u + 1 else c1u) 0 0 0 = true := by
        simpa [hid] using hchk_if.1
      have horig_gt : v₁.length < orig.length := by
        have := congrArg List.length horig'; simp only [List.length_append] at this
        have : (orig.take n).length = n := List.length_take_of_le (by omega)
        simp only [List.length_cons, List.length_nil, Nat.zero_add, List.drop_succ_cons,
          List.drop_zero] at hrest_gt; omega
      have hk := checkPrefixK_sound hchkK v₁ hv_orig (by simpa using huv') horig_gt
        (by simpa [List.drop_succ_cons] using hrest_gt)
      rw [show n - 1 + ([b] : List Bool).length = n by simp; omega, htake_succ.symm]
      refine ⟨by simpa using hk.1, fun hn12 ↦ ?_⟩
      have h12' := hk.2 hn12; rw [← hc0', ← hc1']; simpa using h12'
    | cons b2 u₁'' =>
      have heq_cat : orig.take (n - 1) ++ (b :: b2 :: u₁'') = orig.take n ++ (b2 :: u₁'') := by
        rw [htake_succ, List.append_assoc, List.singleton_append]
      rw [heq_cat] at hperm ⊢
      rw [show n - 1 + (b :: b2 :: u₁'').length = (n + 1) - 1 + (b2 :: u₁'').length by
        simp; omega]
      exact ih (by omega) hchk_if.2 huv' (List.cons_ne_nil _ _)
        (by simp at hfuel ⊢; omega) hc0' hc1' hq' horig' hperm
        (by simpa [List.drop_succ_cons] using hrest_gt)

private lemma prefix_of_prefix_self_append {v u w : List Bool}
    (h1 : u ++ v <+: w) (h2 : v <+: u ++ v) : v <+: w := by
  rcases h1 with ⟨r, hr⟩
  refine List.prefix_iff_getElem?.mpr fun i hi ↦ ?_
  have h2' := List.prefix_iff_getElem?.mp h2 i hi
  have h1' : w[i]? = (u ++ v)[i]? := by
    rw [← hr, List.getElem?_append_left (by simp; omega)]
  exact h1'.trans h2'

private lemma checkN_sound {N : ℕ} {W : List Bool} (hchk : checkN N W = true)
    (l u₁ v₁ : List Bool) (hl : l.length < N) (hlW : l ++ u₁ ++ v₁ <+: W)
    (hu_ne : u₁ ≠ []) (hu_le : u₁.length ≤ 46)
    (hperm : pansiotWordPerm u₁ = 1) (hv_u : v₁ <+: u₁ ++ v₁)
    (hdrop : v₁.length < (W.drop (l.length + u₁.length)).length) :
    5 * (v₁.length + 3) ≤ 2 * u₁.length ∧
      (12 ≤ u₁.length →
        52 * v₁.count false + 20 * v₁.count true + 104 ≤
          15 * u₁.count false + 6 * u₁.count true) := by
  induction N generalizing l W with
  | zero => omega
  | succ N ih =>
    rcases W with _ | ⟨x, ws⟩
    · have hlen := hlW.length_le; have hpos := List.length_pos_of_ne_nil hu_ne
      simp only [List.length_append, List.length_nil] at hlen; omega
    · simp only [checkN, Bool.and_eq_true] at hchk
      rcases l with _ | ⟨a', ls⟩
      · simp only [List.nil_append] at hlW
        simpa using checkStart_sound le_rfl hchk.1 u₁ v₁ hlW hu_ne hu_le rfl rfl rfl rfl
          (by simpa using hperm) (prefix_of_prefix_self_append hlW hv_u) (by simpa using hdrop)
      · have ha : a' = x := (List.cons_prefix_cons.mp hlW).1
        subst ha
        have hlW' : ls ++ u₁ ++ v₁ <+: ws := (List.cons_prefix_cons.mp hlW).2
        have hdrop' : v₁.length < (ws.drop (ls.length + u₁.length)).length := by
          simpa [List.length_cons, Nat.succ_add, List.drop_succ_cons] using hdrop
        exact ih hchk.2 ls (by simp at hl; omega) hlW' hdrop'

private lemma checkN_drop_sound {k : ℕ} {W : List Bool} (hchk : checkN 64 (W.drop k) = true)
    (l u₁ v₁ : List Bool) (hl1 : k ≤ l.length) (hl2 : l.length < k + 64)
    (hlW : l ++ u₁ ++ v₁ <+: W) (hu_ne : u₁ ≠ []) (hu_le : u₁.length ≤ 46)
    (hperm : pansiotWordPerm u₁ = 1) (hv_u : v₁ <+: u₁ ++ v₁)
    (hdrop : v₁.length < (W.drop (l.length + u₁.length)).length) :
    5 * (v₁.length + 3) ≤ 2 * u₁.length ∧
      (12 ≤ u₁.length →
        52 * v₁.count false + 20 * v₁.count true + 104 ≤
          15 * u₁.count false + 6 * u₁.count true) := by
  have hpre : l.drop k ++ u₁ ++ v₁ <+: W.drop k := by
    rcases hlW with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    have := congrArg (List.drop k) hr
    rwa [List.append_assoc, List.append_assoc, List.drop_append_of_le_length hl1,
      ← List.append_assoc, ← List.append_assoc] at this
  have hdrop' : v₁.length < ((W.drop k).drop ((l.drop k).length + u₁.length)).length := by
    simp only [List.drop_drop, List.length_drop]
    rw [show k + (l.length - k + u₁.length) = l.length + u₁.length by omega]
    simpa [List.length_drop] using hdrop
  exact checkN_sound hchk (l.drop k) u₁ v₁ (by simp; omega) hpre hu_ne hu_le hperm hv_u hdrop'

private lemma checkW4_tail_of_drop {W₀ : List Bool} {k : ℕ} (hk : W₀.length = k)
    {l r Z' : List Bool} (hlk : k ≤ l.length)
    (hlr : l ++ Z' ++ r = W₀ ++ w4t.take 62) :
    ∃ l' r', l'.length < 100 ∧ l' ++ Z' ++ r' = w4B := by
  have hdrop_W : (W₀ ++ w4t.take 62).drop k = w4t.take 62 := by
    rw [← hk, List.drop_left]
  have hsub_take : l.drop k ++ Z' ++ r = w4t.take 62 := by
    have := congrArg (List.drop k) hlr
    rwa [hdrop_W, List.append_assoc, List.drop_append_of_le_length hlk,
      ← List.append_assoc] at this
  have hl100 : (l.drop k).length < 100 := by
    have h1 := congrArg List.length hsub_take
    have h2 : (w4t.take 62).length = 62 := List.length_take_of_le (by rw [w4t_length_eq]; omega)
    rw [List.length_append, List.length_append, h2] at h1; omega
  refine ⟨l.drop k, r ++ w4t.drop 62 ++ w4t.take 62, hl100, ?_⟩
  calc
    l.drop k ++ Z' ++ (r ++ w4t.drop 62 ++ w4t.take 62) =
        ((l.drop k ++ Z' ++ r) ++ w4t.drop 62) ++ w4t.take 62 := by simp [List.append_assoc]
    _ = (w4t.take 62 ++ w4t.drop 62) ++ w4t.take 62 := by rw [hsub_take]
    _ = w4B := by rw [List.take_append_drop]; rfl

private lemma pansiot_base_check_of_w4A_or_w4B {Z' u v : List Bool}
    (hZ' : Z' <:+: w4A ∨ Z' <:+: w4B)
    (hZ_eq_uv : ∃ c, Z' = u ++ v ++ [c]) (hu_ne : u ≠ []) (hu_le : u.length ≤ 46)
    (hperm : pansiotWordPerm u = 1) (hv_u : v <+: u ++ v) :
    5 * (v.length + 3) ≤ 2 * u.length ∧
      (12 ≤ u.length →
        52 * v.count false + 20 * v.count true + 104 ≤
          15 * u.count false + 6 * u.count true) := by
  obtain ⟨c, hZ'eq⟩ := hZ_eq_uv
  have helper_B : ∀ l r : List Bool, l ++ Z' ++ r = w4B → l.length < 100 →
      5 * (v.length + 3) ≤ 2 * u.length ∧
        (12 ≤ u.length → 52 * v.count false + 20 * v.count true + 104 ≤
          15 * u.count false + 6 * u.count true) := by
    intro l r hlr hl100
    have hlW : l ++ u ++ v <+: w4B := ⟨[c] ++ r, by rw [← hlr, hZ'eq]; simp [List.append_assoc]⟩
    have hdrop : v.length < (w4B.drop (l.length + u.length)).length := by
      have htot := congrArg List.length hlr
      simp only [List.length_append, hZ'eq, List.length_singleton] at htot
      rw [List.length_drop]; omega
    exact checkN_sound check4B l u v hl100 hlW hu_ne hu_le hperm hv_u hdrop
  rcases hZ' with ⟨l, r, hlr⟩ | ⟨l, r, hlr⟩
  · by_cases hl256 : l.length < 256
    · have hlW : l ++ u ++ v <+: w4A :=
        ⟨[c] ++ r, by rw [← hlr, hZ'eq]; simp [List.append_assoc]⟩
      have hdrop : v.length < (w4A.drop (l.length + u.length)).length := by
        have htot := congrArg List.length hlr
        simp only [List.length_append, hZ'eq, List.length_singleton] at htot
        rw [List.length_drop]; omega
      by_cases hl64 : l.length < 64
      · exact checkN_sound check4A1 l u v hl64 hlW hu_ne hu_le hperm hv_u hdrop
      · by_cases hl128 : l.length < 128
        · exact checkN_drop_sound check4A2 l u v (by omega) hl128 hlW hu_ne hu_le hperm hv_u
            hdrop
        · by_cases hl192 : l.length < 192
          · exact checkN_drop_sound check4A3 l u v (by omega) hl192 hlW hu_ne hu_le hperm hv_u
              hdrop
          · exact checkN_drop_sound check4A4 l u v (by omega) (by omega) hlW hu_ne hu_le hperm
              hv_u hdrop
    · obtain ⟨l', r', hl', hlr'⟩ := checkW4_tail_of_drop w4f_length_eq (by omega) hlr
      exact helper_B l' r' hlr' hl'
  · by_cases hl100 : l.length < 100
    · exact helper_B l r hlr hl100
    · obtain ⟨l', r', hl', hlr'⟩ := checkW4_tail_of_drop w4t_length_eq (by omega) hlr
      exact helper_B l' r' hlr' hl'

private lemma base_case_pansiot_binary_small_v {m : ℕ} {Z u v : List Bool}
    (hZ : Z <:+: pansiotIter m) (hu_ne : u ≠ []) (hZlen : Z.length = u.length + v.length)
    (hu_eq : u = Z.take u.length) (hv_Z : v = Z.take v.length)
    (hv_drop : v = (Z.drop u.length).take v.length)
    (hperm : pansiotWordPerm u = 1) (hu_le : u.length ≤ 46) (hv_le : v.length ≤ 16) :
    5 * (v.length + 3) ≤ 2 * u.length ∧
      (12 ≤ u.length → pansiotMu v + 5 ≤ (3 / 10 : ℝ) * pansiotMu u) := by
  have hZ_eq_uv : Z = u ++ v := by
    have hv_eq : Z.drop u.length = v := by
      have h1 : (Z.drop u.length).length = v.length := by rw [List.length_drop, hZlen]; omega
      rw [← h1, List.take_length] at hv_drop; exact hv_drop.symm
    conv_lhs => rw [← List.take_append_drop u.length Z, ← hu_eq, hv_eq]
  have hv_u : v <+: u ++ v := by
    have h1 : v <+: Z := ⟨Z.drop v.length, by
      have h := List.take_append_drop v.length Z
      rwa [← hv_Z] at h⟩
    rwa [← hZ_eq_uv]
  have hZ_plus1 : ∃ m' c, Z ++ [c] <:+: pansiotIter m' ∧ (Z ++ [c]).length ≤ 63 := by
    rcases hZ with ⟨l, r, hlr⟩
    rcases r with _ | ⟨c, r'⟩
    · obtain ⟨t, ht⟩ := pansiotIter_prefix_succ m
      have ht_ne : t ≠ [] := by
        intro hnil; rw [hnil, List.append_nil] at ht
        have h2 := two_mul_length_le_length_pansiotMorph (pansiotIter m)
        have hm1 : 1 ≤ (pansiotIter m).length :=
          (Nat.one_le_two_pow).trans (two_pow_le_length_pansiotIter m)
        have := congrArg List.length ht; simp only [pansiotIter_succ] at this; omega
      rcases List.exists_cons_of_ne_nil ht_ne with ⟨c, t', hct⟩
      refine ⟨m + 1, c, ⟨l, t', ?_⟩, by simp; omega⟩
      rw [← ht, hct, ← hlr]; simp [List.append_assoc]
    · refine ⟨m, c, ⟨l, r', ?_⟩, by simp; omega⟩
      rw [← hlr]; simp [List.append_assoc]
  obtain ⟨m', c, hZ', hZ'len⟩ := hZ_plus1
  have hcheck := pansiot_base_check_of_w4A_or_w4B (infix_w4A_or_w4B hZ' hZ'len)
    ⟨c, by rw [hZ_eq_uv]⟩ hu_ne hu_le hperm hv_u
  exact ⟨hcheck.1, fun hu12 ↦ pansiotMu_bound_of_rational (hcheck.2 hu12)⟩

private lemma base_case_pansiot_binary {m : ℕ} {Z u v : List Bool}
    (hZ : Z <:+: pansiotIter m) (hu_ne : u ≠ []) (hZlen : Z.length = u.length + v.length)
    (hu_eq : u = Z.take u.length) (hv_Z : v = Z.take v.length)
    (hv_drop : v = (Z.drop u.length).take v.length)
    (hperm : pansiotWordPerm u = 1) (hu_le : u.length ≤ 46) :
    5 * (v.length + 3) ≤ 2 * u.length ∧
      (12 ≤ u.length → pansiotMu v + 5 ≤ (3 / 10 : ℝ) * pansiotMu u) := by
  by_cases hv_le : v.length ≤ 16
  · exact base_case_pansiot_binary_small_v hZ hu_ne hZlen hu_eq hv_Z hv_drop hperm hu_le hv_le
  · exfalso; push Not at hv_le
    let v' := v.take 16
    have hv'len : v'.length = 16 := List.length_take_of_le (by omega)
    have hZ_uv : Z = u ++ v := by
      have hv_eq : Z.drop u.length = v := by
        have hlen : (Z.drop u.length).length = v.length := by rw [List.length_drop, hZlen]; omega
        rw [← hlen, List.take_length] at hv_drop; exact hv_drop.symm
      conv_lhs => rw [← List.take_append_drop u.length Z, ← hu_eq, hv_eq]
    let Z' := u ++ v'
    have hZ'_pre : Z' <+: u ++ v := ⟨v.drop 16, by simp [Z', v', List.append_assoc]⟩
    have hZ'_infix : Z' <:+: pansiotIter m := hZ'_pre.isInfix.trans (hZ_uv ▸ hZ)
    have hv'_Z : v' = Z'.take v'.length := by
      have h1 : v' = (u ++ v).take v'.length := by
        have : v' = Z.take v'.length := by
          calc v' = v.take 16 := rfl
            _ = (Z.take v.length).take 16 := congrArg (List.take 16) hv_Z
            _ = Z.take v'.length := by rw [List.take_take, hv'len, Nat.min_eq_left (by omega)]
        rwa [← hZ_uv]
      have hsub : (u ++ v).take v'.length = (u ++ v').take v'.length := by
        by_cases hvu : v'.length ≤ u.length
        · rw [List.take_append_of_le_length hvu, List.take_append_of_le_length hvu]
        · push Not at hvu
          rw [List.take_append, List.take_append, List.take_of_length_le hvu.le,
            List.take_take, hv'len, Nat.min_eq_left (by omega : 16 - u.length ≤ 16)]
      rwa [hsub] at h1
    have h5 := (base_case_pansiot_binary_small_v hZ'_infix hu_ne List.length_append
      (by simp [Z']) hv'_Z (by simp [Z', hv'len]) hperm hu_le (by omega)).1
    rw [hv'len] at h5; omega

private lemma pansiot_binary_rep_bounds :
    ∀ (m : ℕ) (Z u v : List Bool),
      Z <:+: pansiotIter m → u ≠ [] → Z.length = u.length + v.length →
      u = Z.take u.length → v = Z.take v.length →
      v = (Z.drop u.length).take v.length → pansiotWordPerm u = 1 →
      5 * (v.length + 3) ≤ 2 * u.length ∧
        (12 ≤ u.length → pansiotMu v + 5 ≤ (3 / 10 : ℝ) * pansiotMu u) := by
  intro m
  induction m with
  | zero =>
    intro Z u v hZ hu_ne hZlen hu_eq hv_Z hv_drop hperm
    have hu46 : u.length ≤ 46 := by
      have := hZ.length_le; have : (pansiotIter 0).length = 1 := by rw [pansiotIter_zero]; rfl
      omega
    exact base_case_pansiot_binary hZ hu_ne hZlen hu_eq hv_Z hv_drop hperm hu46
  | succ m ih =>
    intro Z u v hZ hu_ne hZlen hu_eq hv_Z hv_drop hperm
    by_cases hu46 : u.length ≤ 46
    · exact base_case_pansiot_binary hZ hu_ne hZlen hu_eq hv_Z hv_drop hperm hu46
    · push Not at hu46
      by_cases hk7 : 7 ≤ v.length
      · have hZ' : Z <:+: pansiotMorph (pansiotIter m) := by rwa [← pansiotIter_succ]
        obtain ⟨Z₁, u₁, v₁, leftOv, rightOv, hZ₁, hu₁_ne, hZ₁len, hu₁_eq, hv₁_Z, hv₁_drop,
          hulen, hc0, hc1, hperm_iff, _, hv_pref, hl0, hl1, hr0, hr1⟩ :=
          pansiot_desubstitution (pansiotIter_avoids_false_false m) hZ' hZlen
            (List.length_pos_of_ne_nil hu_ne) hk7 (hv_Z.symm.trans hv_drop)
        have hperm₁ : pansiotWordPerm u₁ = 1 := hu₁_eq ▸ hperm_iff.mp (hu_eq ▸ hperm)
        have hu₁_pre : u₁ <+: Z₁ := ⟨Z₁.drop u₁.length, by
          have h := List.take_append_drop u₁.length Z₁
          rwa [← hu₁_eq] at h⟩
        have hu₁_ff : ¬ [false, false] <:+: u₁ :=
          fun h ↦ pansiotIter_avoids_false_false m (h.trans (hu₁_pre.isInfix.trans hZ₁))
        have hlen_tu : (Z.take u.length).length = u.length := List.length_take_of_le (by omega)
        have hu₁_12 : 12 ≤ u₁.length := by
          have := two_mul_count_false_le_length_add_one hu₁_ff
          have := length_pansiotMorph u₁; have := List.count_false_add_count_true u₁
          rw [hlen_tu] at hulen; omega
        have hmu_1' := (ih Z₁ u₁ v₁ hZ₁ hu₁_ne hZ₁len hu₁_eq hv₁_Z hv₁_drop hperm₁).2 hu₁_12
        have hZ_sub : Z.length - (pansiotMorph u₁).length = v.length := by omega
        have hu_len_eq : (pansiotMorph u₁).length = u.length := by rw [← hulen, hlen_tu]
        have hc0' : (Z.take (pansiotMorph u₁).length).count false =
            (pansiotMorph u₁).count false := by
          rw [hu_len_eq]; exact hc0
        have hc1' : (Z.take (pansiotMorph u₁).length).count true =
            (pansiotMorph u₁).count true := by
          rw [hu_len_eq]; exact hc1
        have hvp' : Z.take (Z.length - (pansiotMorph u₁).length) <+:
            leftOv ++ pansiotMorph v₁ ++ rightOv := by
          rw [hZ_sub]; exact hv_Z ▸ hv_pref
        have hstep := pansiotMu_step_bound_three_tenths hc0' hc1' hvp' hl0 hl1 hr0 hr1 hmu_1'
        have hstep' : pansiotMu v + 5 ≤ (3 / 10 : ℝ) * pansiotMu u := by
          rw [hZ_sub, ← hv_Z, hu_len_eq, ← hu_eq] at hstep; exact hstep
        have hv_len_le : (v.length : ℝ) ≤ ((pansiotMorph v₁).length : ℝ) + 8 := by
          have hpref_len := hv_pref.length_le
          have htv : (Z.take v.length).length = v.length := List.length_take_of_le (by omega)
          have := List.count_false_add_count_true leftOv
          have := List.count_false_add_count_true rightOv
          simp only [List.length_append, htv] at hpref_len
          exact_mod_cast (by omega : v.length ≤ (pansiotMorph v₁).length + 8)
        have hmorph_v := length_morph_le_twelve_fifths_pansiotMu v₁
        have hmorph_u := two_mul_pansiotMu_le_length_morph u₁
        have hu₁_nn := pansiotMu_nonneg u₁
        have hu_len_r : (u.length : ℝ) = ((pansiotMorph u₁).length : ℝ) := by
          exact_mod_cast hlen_tu.symm.trans hulen
        have h5_r : (5 : ℝ) * ((v.length : ℝ) + 3) ≤ 2 * (u.length : ℝ) := by nlinarith
        exact ⟨by exact_mod_cast h5_r, fun _ ↦ hstep'⟩
      · push Not at hk7
        refine ⟨by omega, fun _ ↦ ?_⟩
        have hu_in_Z : u <+: Z := ⟨Z.drop u.length, by
          have h := List.take_append_drop u.length Z
          rwa [← hu_eq] at h⟩
        have hu_ttt : ¬ [true, true, true] <:+: u :=
          fun h ↦ pansiotIter_avoids_true_true_true (m + 1) (h.trans (hu_in_Z.isInfix.trans hZ))
        have hu_lo := pansiotMu_lower_of_avoids_ttt hu_ttt
        have hv_up := pansiotMu_upper_of_length v
        have hv6 : (v.length : ℝ) ≤ 6 := by exact_mod_cast (by omega : v.length ≤ 6)
        have hu47 : (47 : ℝ) ≤ (u.length : ℝ) := by exact_mod_cast hu46
        nlinarith

end WeightedInequality

section PansiotMain

/-- **Pansiot's theorem (1984)**: every finite factor `infSlice pansiotWord i L` of Pansiot's
quaternary word avoids all fractional exponents strictly greater than `7 / 5`. -/
theorem pansiotWord_isStrictPowerFreeWord (i L : ℕ) :
    (infSlice pansiotWord i L).IsStrictPowerFreeWord (7 / 5) := by
  rw [List.isStrictPowerFreeWord_iff_hasBoundedPeriod]
  intro w hw n hper
  rcases hw with ⟨l, r, hlr⟩
  have htotal : l.length + w.length + r.length = L := by
    have := congrArg List.length hlr; simpa [length_infSlice, Nat.add_assoc] using this
  let a := i + l.length
  have hn1 : 1 ≤ n := hper.pos
  have hn_le : n ≤ w.length := hper.le_length
  let q := w.length - n
  have hw_len : w.length = n + q := by omega
  have hw_slice : w = infSlice pansiotWord a (n + q) := by
    refine List.ext_getElem (by simp [hw_len]) fun j hj₁ hj₂ ↦ ?_
    have hj : j < w.length := hj₁
    have hlr' : l ++ (w ++ r) = infSlice pansiotWord i L := by simpa [List.append_assoc] using hlr
    have hget := congrArg (·[l.length + j]?) hlr'
    have h1 : (l ++ (w ++ r))[l.length + j]? = some w[j] := by
      rw [List.getElem?_append_right (by omega), show l.length + j - l.length = j by omega,
        List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
    have h2 : (infSlice pansiotWord i L)[l.length + j]? =
        some ((infSlice pansiotWord i L)[l.length + j]'(by rw [length_infSlice]; omega)) :=
      List.getElem?_eq_getElem (by rw [length_infSlice]; omega)
    simpa [a, getElem_infSlice, Nat.add_assoc] using
      Option.some.inj (h1.symm.trans (hget.trans h2))
  have hq_match : infSlice pansiotWord a q = infSlice pansiotWord (a + n) q := by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
    have hj : j < q := by simpa using hj₁
    rw [getElem_infSlice, getElem_infSlice]
    have h12 : w[j] = w[n + j] := by
      simpa [Nat.add_comm n j] using hper.getElem_eq_add (i := j) (by omega)
    have h1 : w[j] = pansiotWord (a + j) := by
      have hg := congrArg (·[j]?) hw_slice
      rw [List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice] at hg
      exact Option.some.inj hg
    have h2 : w[n + j] = pansiotWord (a + n + j) := by
      have hg := congrArg (·[n + j]?) hw_slice
      rw [List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by rw [length_infSlice]; omega), getElem_infSlice] at hg
      simpa [Nat.add_assoc] using Option.some.inj hg
    exact h1.symm.trans (h12.trans h2)
  have h57_nat : 5 * w.length ≤ 7 * n := by
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q) with hq0 | hq1 | hq2 | hq3
    · omega
    · have hn3 := (pansiotWord_match_one_or_two_cases a n 1 hn1 (Or.inl rfl)
        (hq1 ▸ hq_match)).1 rfl
      omega
    · have hn5 := (pansiotWord_match_one_or_two_cases a n 2 hn1 (Or.inr rfl)
        (hq2 ▸ hq_match)).2 rfl
      omega
    · obtain ⟨k, hqk⟩ : ∃ k, q = k + 3 := ⟨q - 3, by omega⟩
      obtain ⟨hperm, hbin_eq⟩ := (pansiotWord_match_ge_three_iff a n k).mp (hqk ▸ hq_match)
      let Z := infSlice pansiotBinary a (n + k)
      let u := infSlice pansiotBinary a n
      let v := infSlice pansiotBinary a k
      have hm : a + (n + k) ≤ (pansiotIter (a + (n + k))).length :=
        (Nat.lt_two_pow_self).le.trans (two_pow_le_length_pansiotIter (a + (n + k)))
      have h5 := (pansiot_binary_rep_bounds (a + (n + k)) Z u v
        (infSlice_pansiotBinary_infix_pansiotIter hm)
        (by rw [← List.length_pos_iff_ne_nil, length_infSlice]; exact hn1)
        (by simp [Z, u, v]) (by simp [Z, u, infSlice_take]) (by simp [Z, v, infSlice_take])
        (by simp only [Z, u, v, length_infSlice, infSlice_drop, infSlice_take,
              Nat.min_eq_left (by omega : k ≤ n + k - n)]; exact hbin_eq)
        hperm).1
      simp only [u, v, length_infSlice] at h5
      omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [lt_div_iff₀ hn_pos]
  have h57 : (5 : ℝ) * (w.length : ℝ) ≤ 7 * (n : ℝ) := by exact_mod_cast h57_nat
  linarith

/-- Every finite factor `infSlice pansiotWord i L` of Pansiot's word satisfies the separation
property. -/
theorem pansiotWord_hasSeparationProperty (i L : ℕ) :
    (infSlice pansiotWord i L).HasSeparationProperty :=
  (pansiotWord_isStrictPowerFreeWord i L).hasSeparationProperty_of_lt (by norm_num)

/-- Pansiot's quaternary word `InfiniteWord.pansiotWord` is a square-free one-sided infinite
word. -/
theorem isSquareFree_pansiotWord : IsSquareFree pansiotWord := by
  rw [isSquareFree_iff]
  intro i l hl heq
  have hinf : (infSlice pansiotWord i l ++ infSlice pansiotWord i l) <:+:
      infSlice pansiotWord i (2 * l) :=
    ⟨[], [], by rw [two_mul, infSlice_add, heq, List.nil_append, List.append_nil]⟩
  exact (pansiotWord_hasSeparationProperty i (2 * l)).not_square_infix
    (List.ne_nil_of_length_pos (by simp [hl])) hinf

private lemma pansiotIter_four_prefix_16 :
    (pansiotIter 4).take 16 =
      [true, false, true, false, true, true, false, true, true, false, true, false, true, true,
        false, true] := by
  rw [pansiotIter_eq]; decide

private lemma pansiotWord_prefix_19 :
    infSlice pansiotWord 0 19 =
      [0, 1, 2, 3, 1, 0, 3, 2, 1, 3, 0, 2, 3, 1, 2, 0, 3, 2, 1] := by
  let b16 : List Bool :=
    [true, false, true, false, true, true, false, true, true, false, true, false, true, true,
      false, true]
  have h16 : (16 : ℕ) ≤ (pansiotIter 4).length :=
    (by decide : 16 ≤ 2 ^ 4).trans (two_pow_le_length_pansiotIter 4)
  have hb : infSlice pansiotBinary 0 16 = b16 := by
    rw [show b16 = (pansiotIter 4).take 16 from pansiotIter_four_prefix_16.symm]
    refine List.ext_getElem (by rw [length_infSlice, List.length_take_of_le h16]) fun j hj₁ _ ↦ ?_
    have hj : j < 16 := by simpa using hj₁
    rw [getElem_infSlice, Nat.zero_add, List.getElem_take,
      pansiotBinary_eq_getElem (m := 4) (hj.trans_le h16)]
  have hF : ∀ n ≤ 16, pansiotFrame n = pansiotWordPerm (b16.take n) := by
    intro n hn
    induction n with
    | zero => simp [pansiotFrame_zero, pansiotWordPerm_nil]
    | succ n ih =>
      have hbin : pansiotBinary n = b16[n]'(by simp [b16]; omega) := by
        have hget := congrArg (·[n]?) hb
        rw [List.getElem?_eq_getElem (by simp; omega), getElem_infSlice, Nat.zero_add,
          List.getElem?_eq_getElem (by simp [b16]; omega)] at hget
        exact Option.some.inj hget
      rw [pansiotFrame_succ, ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by simp [b16]; omega), Option.toList_some,
        pansiotWordPerm_append, pansiotWordPerm_cons, pansiotWordPerm_nil, mul_one, hbin]
  have hstep : ∀ (u : List Bool),
      s4OfPerm (pansiotWordPerm u) = u.foldl (fun p b ↦ s4Step b p) (.a0, .a1, .a2, .a3) := by
    intro u
    have h1 := s4OfPerm_mul_pansiotWordPerm 1 u; rw [one_mul] at h1
    exact h1.trans rfl
  let w19 : List (Fin 4) := [0, 1, 2, 3, 1, 0, 3, 2, 1, 3, 0, 2, 3, 1, 2, 0, 3, 2, 1]
  have hdec0 : ∀ j : Fin 17,
      ((b16.take j.val).foldl (fun p b ↦ s4Step b p) (.a0, .a1, .a2, .a3)).1 =
        s4OfFin (w19[j.val]'(by simp [w19]; omega)) := by decide
  have hdec16 : (b16.foldl (fun p b ↦ s4Step b p) (.a0, .a1, .a2, .a3)) =
      (s4OfFin (w19[16]), s4OfFin (w19[17]), s4OfFin (w19[18]), .a0) := by decide
  have hF16_1 : pansiotFrame 16 1 = w19[17] := by
    have h1 := hstep b16
    rw [← show pansiotFrame 16 = pansiotWordPerm b16 from hF 16 le_rfl, hdec16] at h1
    exact s4OfFin_inj (congrArg (·.2.1) h1)
  have hF16_2 : pansiotFrame 16 2 = w19[18] := by
    have h1 := hstep b16
    rw [← show pansiotFrame 16 = pansiotWordPerm b16 from hF 16 le_rfl, hdec16] at h1
    exact s4OfFin_inj (congrArg (·.2.2.1) h1)
  refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
  have hj : j < 19 := by simpa using hj₁
  rw [getElem_infSlice, Nat.zero_add]
  by_cases hj16 : j ≤ 16
  · rw [pansiotWord_def, hF j hj16]
    exact s4OfFin_inj ((congrArg Prod.fst (hstep (b16.take j))).trans (hdec0 ⟨j, by omega⟩))
  · rcases (by omega : j = 17 ∨ j = 18) with rfl | rfl
    · exact (pansiotWord_add_one 16).trans hF16_1
    · exact (pansiotWord_add_two 16).trans hF16_2

/-- Sharpness of `7 / 5` for Pansiot's word: the length-`14` factor at index `5`
(`[0, 3, 2, 1, 3, 0, 2, 3, 1, 2, 0, 3, 2, 1]`) has period `10` (fractional `(7 / 5)`-power). -/
theorem pansiotWord_sharpness_seven_fifths :
    ∃ i : ℕ, (infSlice pansiotWord i 14).IsFractionalPower 10 := by
  have hslice : infSlice pansiotWord 5 14 =
      [0, 3, 2, 1, 3, 0, 2, 3, 1, 2, 0, 3, 2, 1] := by
    have htail : (infSlice pansiotWord 0 19).drop 5 = infSlice pansiotWord 5 14 := by
      rw [infSlice_drop]
    rw [← htail, pansiotWord_prefix_19]; rfl
  refine ⟨5, ?_⟩
  rw [List.isFractionalPower_iff]
  refine ⟨[0, 3, 2, 1, 3, 0, 2, 3, 1, 2], [0, 3, 2, 1], 1, by decide, by decide, le_rfl,
    ⟨[3, 0, 2, 3, 1, 2], by decide⟩, ?_⟩
  simpa using hslice

end PansiotMain

end InfiniteWord

private lemma exists_inj_fin4_of_four_le_card {α : Type*} (hα : 4 ≤ ENat.card α) :
    ∃ f : Fin 4 → α, Function.Injective f := by
  classical
  have : Nonempty α := (ENat.card_pos_iff_nonempty α).mp (lt_of_lt_of_le (by decide) hα)
  have : Nontrivial α := (ENat.one_lt_card_iff_nontrivial α).mp (lt_of_lt_of_le (by decide) hα)
  let x : α := Classical.arbitrary α
  obtain ⟨y, hyx⟩ := exists_ne x
  obtain ⟨z, hzx, hzy⟩ := ENat.exists_ne_ne_of_three_le (le_trans (by decide) hα) x y
  have hw_ex : ∃ w : α, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    by_contra! hcov
    let g : α → Fin 3 := fun u ↦ if u = x then 0 else if u = y then 1 else 2
    have hg : Function.Injective g := fun a b hab ↦ by
      by_cases hax : a = x <;> by_cases hay : a = y <;>
        by_cases hbx : b = x <;> by_cases hby : b = y <;>
        simp_all [g, Fin.ext_iff]
    exact absurd (hα.trans (by simpa using ENat.card_le_card_of_injective hg)) (by decide)
  obtain ⟨w, hwx, hwy, hwz⟩ := hw_ex
  exact ⟨![x, y, z, w], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [hyx.symm, hzx.symm, hzy.symm, hwx.symm,
      hwy.symm, hwz.symm]⟩

namespace List

/-- Over `Fin 4`, there exists a word of every length `n : ℕ` avoiding exponents strictly greater
than `7 / 5`. -/
theorem exists_isStrictPowerFreeWord_seven_fifths_fin4 (n : ℕ) :
    ∃ w : List (Fin 4), w.length = n ∧ w.IsStrictPowerFreeWord (7 / 5) :=
  ⟨InfiniteWord.infSlice InfiniteWord.pansiotWord 0 n,
    InfiniteWord.length_infSlice _ _ _,
    InfiniteWord.pansiotWord_isStrictPowerFreeWord 0 n⟩

/-- Over `Fin 4`, there exists a word of every length `n : ℕ` satisfying the separation
property. -/
theorem exists_hasSeparationProperty_fin4 (n : ℕ) :
    ∃ w : List (Fin 4), w.length = n ∧ w.HasSeparationProperty :=
  ⟨InfiniteWord.infSlice InfiniteWord.pansiotWord 0 n,
    InfiniteWord.length_infSlice _ _ _,
    InfiniteWord.pansiotWord_hasSeparationProperty 0 n⟩

/-- Over any alphabet `α` with `4 ≤ ENat.card α`, there exists a word of every length `n : ℕ`
satisfying the separation property. -/
theorem exists_hasSeparationProperty_of_four_le_card {α : Type*} (hα : 4 ≤ ENat.card α)
    (n : ℕ) : ∃ w : List α, w.length = n ∧ w.HasSeparationProperty := by
  obtain ⟨f, hf⟩ := exists_inj_fin4_of_four_le_card hα
  obtain ⟨u, hulen, husep⟩ := exists_hasSeparationProperty_fin4 n
  exact ⟨u.map f, by simpa using hulen, husep.map_of_injective hf⟩

end List
