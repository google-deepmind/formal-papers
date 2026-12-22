module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Set.Card
public import Mathlib.Order.PiLex

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Non-Integer Base Expansions, Digit Words, and Univoque Sets

Foundational symbolic and analytic theory of non-integer base $q$-expansions over the digit
alphabet $\{0, 1, \dots, M\}$ (modeled by `Fin (M + 1)`), on the compact sequence space
`ℕ → Fin (M + 1)` and finite words `List (Fin (M + 1))`.

## Main declarations

* `PaperLib.Real.BetaExpansion.shiftSeq`, `PaperLib.Real.BetaExpansion.reflectSeq`,
  `PaperLib.Real.BetaExpansion.reflectWord`, `PaperLib.Real.BetaExpansion.prependWord`,
  `PaperLib.Real.BetaExpansion.appendZeroSeq`, `PaperLib.Real.BetaExpansion.periodicSeq`,
  `PaperLib.Real.BetaExpansion.wordSucc`, `PaperLib.Real.BetaExpansion.wordPred`:
  sequence and word operations.
* `PaperLib.Real.BetaExpansion.IsInfiniteSeq`, `PaperLib.Real.BetaExpansion.lexLt_iff`,
  `PaperLib.Real.BetaExpansion.lexLe_iff_prefix`,
  `PaperLib.Real.BetaExpansion.lexLe_iff_fin_prefix`,
  `PaperLib.Real.BetaExpansion.shiftSeq_lexLt_of_eq_prefix`, `PaperLib.Real.BetaExpansion.wordLt`:
  infinite-sequence predicate and lexicographic order helpers via `Mathlib.Order.PiLex`.
* `PaperLib.Real.BetaExpansion.piBase`, `PaperLib.Real.BetaExpansion.expansionInterval`,
  `PaperLib.Real.BetaExpansion.surjOn_piBase`: base-$q$ projection $\pi_q$ on `[0, M / (q - 1)]`,
  summability, bounds, shift/reflection laws, continuity, monotonicity, and $q \to 1^+$ behavior.
* `PaperLib.Real.BetaExpansion.univoqueSet`, `PaperLib.Real.BetaExpansion.univoqueCodeSet`,
  `PaperLib.Real.BetaExpansion.univoqueBases`, `PaperLib.Real.BetaExpansion.twoExpansionsBases`,
  `PaperLib.Real.BetaExpansion.univoqueBases_subset_Ioc`,
  `PaperLib.Real.BetaExpansion.add_one_mem_univoqueBases`,
  `PaperLib.Real.BetaExpansion.univoqueBases_subset_twoExpansionsBases`:
  univoque sets/bases and witnesses.

## References

* Derong Kong, Wenxia Li, Fan Lü, Martijn de Vries, *Univoque bases and Hausdorff dimensions*,
  arXiv:1606.03791 (2016) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace PaperLib.Real.BetaExpansion

/-! ### Sequence and Word Operations -/

section ShiftSeq

/-- Left shift on infinite sequences: `(shiftSeq d) n = d (n + 1)`. -/
def shiftSeq {α : Type*} (d : ℕ → α) (n : ℕ) : α := d (n + 1)

/-- Definitional unfolding of `shiftSeq`. -/
lemma shiftSeq_def {α : Type*} (d : ℕ → α) : shiftSeq d = fun n ↦ d (n + 1) := by rfl

@[simp, grind =] lemma shiftSeq_apply {α : Type*} (d : ℕ → α) (n : ℕ) :
    shiftSeq d n = d (n + 1) := by rfl

@[simp, grind =] lemma shiftSeq_iterate {α : Type*} (k : ℕ) (d : ℕ → α) (n : ℕ) :
    (shiftSeq^[k] d) n = d (n + k) := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, shiftSeq_apply, Nat.add_assoc]

@[simp] lemma shiftSeq_zero {α : Type*} [Zero α] : shiftSeq (0 : ℕ → α) = 0 := by rfl

/-- The left shift `shiftSeq` is continuous with respect to the product topology. -/
@[fun_prop] lemma continuous_shiftSeq {α : Type*} [TopologicalSpace α] :
    Continuous (shiftSeq (α := α)) := continuous_pi fun n ↦ continuous_apply (n + 1)

end ShiftSeq

section Reflect

/-- Digitwise reflection of an infinite sequence over `{0, ..., M}`: `d n ↦ M - d n`. -/
def reflectSeq {M : ℕ} (d : ℕ → Fin (M + 1)) (n : ℕ) : Fin (M + 1) := Fin.rev (d n)

/-- Definitional unfolding of `reflectSeq`. -/
lemma reflectSeq_def {M : ℕ} (d : ℕ → Fin (M + 1)) : reflectSeq d = fun n ↦ Fin.rev (d n) := by rfl

@[simp, grind =] lemma reflectSeq_apply {M : ℕ} (d : ℕ → Fin (M + 1)) (n : ℕ) :
    reflectSeq d n = Fin.rev (d n) := by rfl

/-- Sequence reflection is an involution. -/
lemma reflectSeq_involutive {M : ℕ} : Function.Involutive (reflectSeq (M := M)) := fun _ ↦ by
  ext n; simp

@[simp, grind =] lemma reflectSeq_reflectSeq {M : ℕ} (d : ℕ → Fin (M + 1)) :
    reflectSeq (reflectSeq d) = d := reflectSeq_involutive d

lemma reflectSeq_injective {M : ℕ} :
    Function.Injective (reflectSeq (M := M)) := reflectSeq_involutive.injective

@[simp] lemma reflectSeq_inj {M : ℕ} {c d : ℕ → Fin (M + 1)} :
    reflectSeq c = reflectSeq d ↔ c = d := reflectSeq_injective.eq_iff

/-- Reflection commutes with `shiftSeq`. -/
lemma reflectSeq_shift {M : ℕ} (d : ℕ → Fin (M + 1)) :
    reflectSeq (shiftSeq d) = shiftSeq (reflectSeq d) := by rfl

lemma reflectSeq_shift_iterate {M : ℕ} (k : ℕ) (d : ℕ → Fin (M + 1)) :
    reflectSeq (shiftSeq^[k] d) = shiftSeq^[k] (reflectSeq d) := by ext n; simp

@[simp] lemma reflectSeq_zero {M : ℕ} :
    reflectSeq (0 : ℕ → Fin (M + 1)) = fun _ ↦ Fin.last M := by ext n; simp

@[simp] lemma reflectSeq_const_last {M : ℕ} :
    reflectSeq (fun _ ↦ Fin.last M) = (0 : ℕ → Fin (M + 1)) := by ext n; simp

@[fun_prop] lemma continuous_reflectSeq {M : ℕ} : Continuous (reflectSeq (M := M)) :=
  continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)

/-- Sequence reflection reverses the strict lexicographic order on `Lex (ℕ → Fin (M + 1))`. -/
lemma strictAnti_reflectSeq_lex {M : ℕ} :
    StrictAnti (fun d : Lex (ℕ → Fin (M + 1)) ↦ toLex (reflectSeq (ofLex d))) := by
  rintro c d ⟨n, hpre, hlt⟩
  exact ⟨n, fun i hi ↦ by simp [hpre i hi], by simpa [Fin.rev_lt_rev] using hlt⟩

@[simp] lemma toLex_reflectSeq_lt_iff {M : ℕ} {c d : ℕ → Fin (M + 1)} :
    toLex (reflectSeq c) < toLex (reflectSeq d) ↔ toLex d < toLex c :=
  strictAnti_reflectSeq_lex.lt_iff_gt

@[simp] lemma toLex_reflectSeq_le_iff {M : ℕ} {c d : ℕ → Fin (M + 1)} :
    toLex (reflectSeq c) ≤ toLex (reflectSeq d) ↔ toLex d ≤ toLex c :=
  strictAnti_reflectSeq_lex.le_iff_ge

/-- Digitwise reflection of a finite word over `{0, ..., M}`. -/
def reflectWord {M : ℕ} (w : List (Fin (M + 1))) : List (Fin (M + 1)) := w.map Fin.rev

/-- Definitional unfolding of `reflectWord`. -/
lemma reflectWord_def {M : ℕ} (w : List (Fin (M + 1))) : reflectWord w = w.map Fin.rev := by rfl

@[simp, grind =] lemma reflectWord_length {M : ℕ} (w : List (Fin (M + 1))) :
    (reflectWord w).length = w.length := List.length_map _

@[simp] lemma reflectWord_nil {M : ℕ} : reflectWord (M := M) [] = [] := by rfl

@[simp] lemma reflectWord_cons {M : ℕ} (a : Fin (M + 1)) (w : List (Fin (M + 1))) :
    reflectWord (a :: w) = Fin.rev a :: reflectWord w := by rfl

@[simp] lemma reflectWord_getElem {M : ℕ} (w : List (Fin (M + 1))) (i : ℕ)
    (hi : i < (reflectWord w).length) :
    (reflectWord w)[i] = Fin.rev (w[i]'(by simpa using hi)) := List.getElem_map _

@[simp] lemma reflectWord_append {M : ℕ} (u v : List (Fin (M + 1))) :
    reflectWord (u ++ v) = reflectWord u ++ reflectWord v := List.map_append

/-- Word reflection is an involution. -/
lemma reflectWord_involutive {M : ℕ} : Function.Involutive (reflectWord (M := M)) :=
  fun w ↦ by simp [reflectWord_def, Function.comp_def]

@[simp, grind =] lemma reflectWord_reflectWord {M : ℕ} (w : List (Fin (M + 1))) :
    reflectWord (reflectWord w) = w := reflectWord_involutive w

@[simp] lemma reflectWord_eq_nil_iff {M : ℕ} {w : List (Fin (M + 1))} :
    reflectWord w = [] ↔ w = [] := by cases w <;> simp

@[simp] lemma reflectWord_inj {M : ℕ} {u v : List (Fin (M + 1))} :
    reflectWord u = reflectWord v ↔ u = v := reflectWord_involutive.injective.eq_iff

end Reflect

section PrependAndPeriodic

/-- Prepend a finite word `w` to an infinite sequence `d`. -/
def prependWord {α : Type*} (w : List α) (d : ℕ → α) (n : ℕ) : α :=
  if h : n < w.length then w[n] else d (n - w.length)

/-- Definitional unfolding of `prependWord`. -/
lemma prependWord_def {α : Type*} (w : List α) (d : ℕ → α) :
    prependWord w d = fun n ↦ if h : n < w.length then w[n] else d (n - w.length) := by rfl

@[simp] lemma prependWord_nil {α : Type*} (d : ℕ → α) : prependWord [] d = d := by
  ext n; simp [prependWord_def]

lemma prependWord_cons_zero {α : Type*} (a : α) (w : List α) (d : ℕ → α) :
    prependWord (a :: w) d 0 = a := by rfl

@[simp] lemma prependWord_cons_succ {α : Type*} (a : α) (w : List α) (d : ℕ → α) (n : ℕ) :
    prependWord (a :: w) d (n + 1) = prependWord w d n := by simp [prependWord_def]

@[simp] lemma shiftSeq_prependWord_cons {α : Type*} (a : α) (w : List α) (d : ℕ → α) :
    shiftSeq (prependWord (a :: w) d) = prependWord w d := by ext n; simp

@[simp] lemma prependWord_append {α : Type*} (w u : List α) (d : ℕ → α) :
    prependWord (w ++ u) d = prependWord w (prependWord u d) := by
  ext n; by_cases h1 : n < w.length
  · simp [prependWord_def, h1, show n < w.length + u.length by omega, List.getElem_append_left h1]
  · by_cases h2 : n < w.length + u.length
    · simp [prependWord_def, h1, h2, show n - w.length < u.length by omega,
        List.getElem_append_right (Nat.le_of_not_lt h1)]
    · simp [prependWord_def, h1, h2, show ¬ n - w.length < u.length by omega, Nat.sub_sub]

@[simp] lemma prependWord_of_lt {α : Type*} (w : List α) (d : ℕ → α) {n : ℕ} (hn : n < w.length) :
    prependWord w d n = w[n] := dite_eq_left hn

@[simp] lemma prependWord_of_le {α : Type*} (w : List α) (d : ℕ → α) {n : ℕ} (hn : w.length ≤ n) :
    prependWord w d n = d (n - w.length) := dite_eq_right (Nat.not_lt_of_le hn)

@[simp] lemma shiftSeq_iterate_prependWord {α : Type*} (w : List α) (d : ℕ → α) :
    shiftSeq^[w.length] (prependWord w d) = d := by ext n; simp

@[simp] lemma reflectSeq_prependWord {M : ℕ} (w : List (Fin (M + 1))) (d : ℕ → Fin (M + 1)) :
    reflectSeq (prependWord w d) = prependWord (reflectWord w) (reflectSeq d) := by
  ext n; simp only [reflectSeq_apply, prependWord_def, reflectWord_length]; split_ifs <;> simp

@[fun_prop] lemma continuous_prependWord {α : Type*} [TopologicalSpace α] (w : List α) :
    Continuous (prependWord w : (ℕ → α) → ℕ → α) := by
  refine continuous_pi fun n ↦ ?_; by_cases hn : n < w.length
  · simpa [hn] using continuous_const
  · simpa [Nat.le_of_not_lt hn] using continuous_apply (n - w.length)

/-- Extend a finite word `w` into an infinite sequence by appending infinitely many zeros. -/
def appendZeroSeq {M : ℕ} (w : List (Fin (M + 1))) : ℕ → Fin (M + 1) := prependWord w 0

/-- Definitional unfolding of `appendZeroSeq`. -/
lemma appendZeroSeq_def {M : ℕ} (w : List (Fin (M + 1))) :
    appendZeroSeq w = prependWord w 0 := by rfl

@[simp, grind =] lemma appendZeroSeq_apply {M : ℕ} (w : List (Fin (M + 1))) (n : ℕ) :
    appendZeroSeq w n = prependWord w 0 n := by rfl

@[simp] lemma appendZeroSeq_nil {M : ℕ} :
    appendZeroSeq (M := M) [] = 0 := by simp [appendZeroSeq_def]

lemma appendZeroSeq_of_lt {M : ℕ} (w : List (Fin (M + 1))) {n : ℕ} (hn : n < w.length) :
    appendZeroSeq w n = w[n] := by simp [hn]

lemma appendZeroSeq_of_le {M : ℕ} (w : List (Fin (M + 1))) {n : ℕ} (hn : w.length ≤ n) :
    appendZeroSeq w n = 0 := by simp [hn]

@[simp] lemma shiftSeq_iterate_appendZeroSeq {M : ℕ} (w : List (Fin (M + 1))) :
    shiftSeq^[w.length] (appendZeroSeq w) = 0 := by simp [appendZeroSeq_def]

/-- Purely periodic infinite sequence `w ^∞` generated by a nonempty finite word `w`. -/
def periodicSeq {M : ℕ} (w : List (Fin (M + 1))) (hw : 0 < w.length) (n : ℕ) : Fin (M + 1) :=
  w[n % w.length]'(Nat.mod_lt n hw)

/-- Definitional unfolding of `periodicSeq`. -/
lemma periodicSeq_def {M : ℕ} (w : List (Fin (M + 1))) (hw : 0 < w.length) :
    periodicSeq w hw = fun n ↦ w[n % w.length]'(Nat.mod_lt n hw) := by rfl

@[simp, grind =] lemma periodicSeq_apply {M : ℕ} (w : List (Fin (M + 1))) (hw : 0 < w.length)
    (n : ℕ) : periodicSeq w hw n = w[n % w.length]'(Nat.mod_lt n hw) := by rfl

lemma periodicSeq_of_lt {M : ℕ} (w : List (Fin (M + 1))) (hw : 0 < w.length) {n : ℕ}
    (hn : n < w.length) : periodicSeq w hw n = w[n] := by simp [Nat.mod_eq_of_lt hn]

lemma periodicSeq_add_length {M : ℕ} (w : List (Fin (M + 1))) (hw : 0 < w.length)
    (n : ℕ) : periodicSeq w hw (n + w.length) = periodicSeq w hw n := by simp [Nat.add_mod_right]

lemma periodicSeq_mul_length_add {M : ℕ} (w : List (Fin (M + 1))) (hw : 0 < w.length)
    (k n : ℕ) : periodicSeq w hw (k * w.length + n) = periodicSeq w hw n := by simp

@[simp] lemma shiftSeq_iterate_periodicSeq {M : ℕ} (w : List (Fin (M + 1))) (hw : 0 < w.length) :
    shiftSeq^[w.length] (periodicSeq w hw) = periodicSeq w hw := by ext n; simp

@[simp] lemma reflectSeq_periodicSeq {M : ℕ} (w : List (Fin (M + 1))) (hw : 0 < w.length) :
    reflectSeq (periodicSeq w hw) = periodicSeq (reflectWord w) (by simpa using hw) := by
  ext n; simp
end PrependAndPeriodic

section WordSuccPred

private def mapLast {α : Type*} (f : α → α) : List α → List α
  | [] => []
  | [a] => [f a]
  | a :: b :: w => a :: mapLast f (b :: w)

private lemma mapLast_length {α : Type*} (f : α → α) (w : List α) :
    (mapLast f w).length = w.length := by
  match w with | [] | [_] => rfl | _ :: b :: w => simp [mapLast, mapLast_length f (b :: w)]

private lemma mapLast_getElem {α : Type*} (f : α → α) (w : List α) (i : ℕ)
    (hi : i < (mapLast f w).length) :
    (mapLast f w)[i] = if i + 1 < w.length then w[i]'(by rwa [mapLast_length] at hi)
      else f (w[i]'(by rwa [mapLast_length] at hi)) := by
  induction w generalizing i with
  | nil => simp [mapLast] at hi
  | cons a w ih =>
    cases w with
    | nil => obtain rfl : i = 0 := by simpa [mapLast] using hi
             simp [mapLast]
    | cons b w =>
      cases i with
      | zero => simp [mapLast]
      | succ j => simpa [mapLast, Nat.add_lt_add_iff_right] using ih j (by simpa [mapLast] using hi)

private lemma mapLast_append_singleton {α : Type*} (f : α → α) (u : List α) (a : α) :
    mapLast f (u ++ [a]) = u ++ [f a] := by
  induction u with | nil => rfl | cons x xs ih =>
    cases xs with | nil => rfl | cons y ys => exact congrArg (x :: ·) ih

private lemma mapLast_def {α : Type*} (f : α → α) (w : List α) :
    mapLast f w = if h : w = [] then [] else w.dropLast ++ [f (w.getLast h)] := by
  cases w with | nil => rfl | cons x xs =>
    have hne : x :: xs ≠ [] := List.cons_ne_nil x xs; rw [dite_eq_right hne]
    conv_lhs => rw [← List.dropLast_concat_getLast hne]
    exact mapLast_append_singleton f _ _

private lemma map_mapLast {α : Type*} (g f₁ f₂ : α → α) (h : ∀ a, g (f₁ a) = f₂ (g a))
    (w : List α) : (mapLast f₁ w).map g = mapLast f₂ (w.map g) := by
  match w with
  | [] => rfl
  | [a] => simp [mapLast, h a]
  | a :: b :: w => exact congrArg (g a :: ·) (map_mapLast g f₁ f₂ h (b :: w))

private lemma mapLast_mapLast_eq_self {α : Type*} {f g : α → α} {w : List α}
    (h : ∀ hw : w ≠ [], g (f (w.getLast hw)) = w.getLast hw) : mapLast g (mapLast f w) = w := by
  match w with
  | [] => rfl | [a] => simpa [mapLast] using h (List.cons_ne_nil a [])
  | a :: b :: w =>
    have hne : mapLast f (b :: w) ≠ [] := fun h0 ↦ by
      have := congrArg List.length h0; simp [mapLast_length] at this
    obtain ⟨c, ys, hcw⟩ := List.exists_cons_of_ne_nil hne
    have ih : mapLast g (mapLast f (b :: w)) = b :: w := mapLast_mapLast_eq_self fun _ ↦ by
      simpa [List.getLast_cons (List.cons_ne_nil b w)] using h (List.cons_ne_nil a (b :: w))
    rw [mapLast, hcw, mapLast, ← hcw]; exact congrArg (a :: ·) ih

/-- Increment the last digit of a nonempty word when `< Fin.last M`. -/
def wordSucc {M : ℕ} : List (Fin (M + 1)) → List (Fin (M + 1))
  | [] => []
  | [a] => [if a < Fin.last M then a + 1 else a]
  | a :: b :: w => a :: wordSucc (b :: w)

/-- Decrement the last digit of a nonempty word when `> 0`. -/
def wordPred {M : ℕ} : List (Fin (M + 1)) → List (Fin (M + 1))
  | [] => []
  | [a] => [if 0 < a then a - 1 else a]
  | a :: b :: w => a :: wordPred (b :: w)

private lemma wordSucc_eq_mapLast {M : ℕ} (w : List (Fin (M + 1))) :
    wordSucc w = mapLast (fun a ↦ if a < Fin.last M then a + 1 else a) w := by
  match w with | [] | [_] => rfl | a :: b :: w => exact congrArg (a :: ·) (wordSucc_eq_mapLast _)

private lemma wordPred_eq_mapLast {M : ℕ} (w : List (Fin (M + 1))) :
    wordPred w = mapLast (fun a ↦ if 0 < a then a - 1 else a) w := by
  match w with | [] | [_] => rfl | a :: b :: w => exact congrArg (a :: ·) (wordPred_eq_mapLast _)

@[simp] lemma wordSucc_nil {M : ℕ} : wordSucc (M := M) [] = [] := by rfl

@[simp] lemma wordSucc_singleton {M : ℕ} (a : Fin (M + 1)) :
    wordSucc [a] = [if a < Fin.last M then a + 1 else a] := by rfl

@[simp] lemma wordSucc_cons_cons {M : ℕ} (a b : Fin (M + 1)) (w : List (Fin (M + 1))) :
    wordSucc (a :: b :: w) = a :: wordSucc (b :: w) := by rfl

@[simp, grind =] lemma wordSucc_length {M : ℕ} (w : List (Fin (M + 1))) :
    (wordSucc w).length = w.length := by rw [wordSucc_eq_mapLast, mapLast_length]

@[simp] lemma wordSucc_eq_nil_iff {M : ℕ} {w : List (Fin (M + 1))} : wordSucc w = [] ↔ w = [] := by
  rw [← List.length_eq_zero_iff, wordSucc_length, List.length_eq_zero_iff]

@[simp] lemma wordSucc_getElem {M : ℕ} (w : List (Fin (M + 1))) (i : ℕ)
    (hi : i < (wordSucc w).length) : (wordSucc w)[i] = if i + 1 < w.length then
      w[i]'(by simpa using hi) else if w[i]'(by simpa using hi) < Fin.last M then
      w[i]'(by simpa using hi) + 1 else w[i]'(by simpa using hi) := by
  simp only [wordSucc_eq_mapLast]; exact mapLast_getElem _ w i (by rwa [← wordSucc_eq_mapLast])

lemma wordSucc_getElem_of_lt {M : ℕ} (w : List (Fin (M + 1))) {i : ℕ} (hi : i + 1 < w.length) :
    (wordSucc w)[i]'(by rw [wordSucc_length]; omega) = w[i] := by simp [hi]

lemma wordSucc_getLast {M : ℕ} {w : List (Fin (M + 1))} (hw : w ≠ []) :
    (wordSucc w).getLast (by simpa using hw) =
      if w.getLast hw < Fin.last M then w.getLast hw + 1 else w.getLast hw := by
  simp [List.getLast_eq_getElem, Nat.sub_add_cancel (List.length_pos_of_ne_nil hw)]

/-- Unfolding of `wordSucc` via `dropLast` and `getLast`. -/
lemma wordSucc_def {M : ℕ} (w : List (Fin (M + 1))) :
    wordSucc w = if h : w = [] then [] else
      w.dropLast ++ [if w.getLast h < Fin.last M then w.getLast h + 1 else w.getLast h] := by
  rw [wordSucc_eq_mapLast]; exact mapLast_def _ w

@[simp] lemma wordPred_nil {M : ℕ} : wordPred (M := M) [] = [] := by rfl

@[simp] lemma wordPred_singleton {M : ℕ} (a : Fin (M + 1)) :
    wordPred [a] = [if 0 < a then a - 1 else a] := by rfl

@[simp] lemma wordPred_cons_cons {M : ℕ} (a b : Fin (M + 1)) (w : List (Fin (M + 1))) :
    wordPred (a :: b :: w) = a :: wordPred (b :: w) := by rfl

@[simp, grind =] lemma wordPred_length {M : ℕ} (w : List (Fin (M + 1))) :
    (wordPred w).length = w.length := by rw [wordPred_eq_mapLast, mapLast_length]

@[simp] lemma wordPred_eq_nil_iff {M : ℕ} {w : List (Fin (M + 1))} : wordPred w = [] ↔ w = [] := by
  rw [← List.length_eq_zero_iff, wordPred_length, List.length_eq_zero_iff]

@[simp] lemma wordPred_getElem {M : ℕ} (w : List (Fin (M + 1))) (i : ℕ)
    (hi : i < (wordPred w).length) : (wordPred w)[i] = if i + 1 < w.length then
      w[i]'(by simpa using hi) else if 0 < w[i]'(by simpa using hi) then
      w[i]'(by simpa using hi) - 1 else w[i]'(by simpa using hi) := by
  simp only [wordPred_eq_mapLast]; exact mapLast_getElem _ w i (by rwa [← wordPred_eq_mapLast])

lemma wordPred_getElem_of_lt {M : ℕ} (w : List (Fin (M + 1))) {i : ℕ} (hi : i + 1 < w.length) :
    (wordPred w)[i]'(by rw [wordPred_length]; omega) = w[i] := by simp [hi]

lemma wordPred_getLast {M : ℕ} {w : List (Fin (M + 1))} (hw : w ≠ []) :
    (wordPred w).getLast (by simpa using hw) =
      if 0 < w.getLast hw then w.getLast hw - 1 else w.getLast hw := by
  simp [List.getLast_eq_getElem, Nat.sub_add_cancel (List.length_pos_of_ne_nil hw)]

/-- Unfolding of `wordPred` via `dropLast` and `getLast`. -/
lemma wordPred_def {M : ℕ} (w : List (Fin (M + 1))) :
    wordPred w = if h : w = [] then [] else
      w.dropLast ++ [if 0 < w.getLast h then w.getLast h - 1 else w.getLast h] := by
  rw [wordPred_eq_mapLast]; exact mapLast_def _ w

private lemma fin_val_add_one {M : ℕ} {a : Fin (M + 1)} (ha : a < Fin.last M) :
    (a + 1 : Fin (M + 1)).val = a.val + 1 := by
  rw [Fin.lt_def, Fin.val_last] at ha
  have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (by omega))
  rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ ha)

private lemma fin_val_sub_one {M : ℕ} {a : Fin (M + 1)} (ha : 0 < a) :
    (a - 1 : Fin (M + 1)).val = a.val - 1 := by
  rw [Fin.lt_def, Fin.val_zero] at ha
  have haM : a.val ≤ M := Fin.is_le a
  have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (by omega))
  rw [Fin.sub_val_of_le (by rw [Fin.le_def, h1]; exact ha), h1]

/-- Reflecting `wordSucc w` gives `wordPred (reflectWord w)`. -/
@[simp] lemma reflectWord_wordSucc {M : ℕ} (w : List (Fin (M + 1))) :
    reflectWord (wordSucc w) = wordPred (reflectWord w) := by
  rw [reflectWord_def, reflectWord_def, wordSucc_eq_mapLast, wordPred_eq_mapLast]
  refine map_mapLast Fin.rev _ _ (fun a ↦ ?_) w
  by_cases ha : a < Fin.last M
  · have hrev : 0 < Fin.rev a := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_rev]; have : a.val < M := ha; omega
    simp only [ha, ↓reduceIte, hrev]
    ext; rw [Fin.val_rev, fin_val_add_one ha, fin_val_sub_one hrev, Fin.val_rev]; omega
  · have hrev : ¬ 0 < Fin.rev a := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_rev]; have : M ≤ a.val := Nat.le_of_not_lt ha; omega
    simp [ha, hrev]

/-- Reflecting `wordPred w` gives `wordSucc (reflectWord w)`. -/
@[simp] lemma reflectWord_wordPred {M : ℕ} (w : List (Fin (M + 1))) :
    reflectWord (wordPred w) = wordSucc (reflectWord w) := by
  rw [← reflectWord_inj, reflectWord_wordSucc, reflectWord_reflectWord, reflectWord_reflectWord]

lemma wordPred_wordSucc {M : ℕ} {w : List (Fin (M + 1))} (hw : w ≠ [])
    (hlast : w.getLast hw < Fin.last M) : wordPred (wordSucc w) = w := by
  rw [wordPred_eq_mapLast, wordSucc_eq_mapLast]
  refine mapLast_mapLast_eq_self fun _ ↦ ?_
  have hpos : 0 < w.getLast hw + 1 := by
    rw [Fin.lt_def, Fin.val_zero, fin_val_add_one hlast]; omega
  simp only [hlast, ↓reduceIte, hpos]
  ext; rw [fin_val_sub_one hpos, fin_val_add_one hlast]; omega

lemma wordSucc_wordPred {M : ℕ} {w : List (Fin (M + 1))} (hw : w ≠ [])
    (hlast : 0 < w.getLast hw) : wordSucc (wordPred w) = w := by
  rw [← reflectWord_inj, reflectWord_wordSucc, reflectWord_wordPred]
  apply wordPred_wordSucc (by simpa using hw)
  have hpos := List.length_pos_of_ne_nil hw
  simp only [List.getLast_eq_getElem, reflectWord_length, reflectWord_getElem]
  rw [Fin.lt_def, Fin.val_rev, Fin.val_last]
  have h0 : 0 < (w[w.length - 1]'(Nat.sub_lt hpos zero_lt_one)).val := by
    simpa [List.getLast_eq_getElem] using hlast
  omega

end WordSuccPred

section InfiniteSeq

/-- A sequence over `{0, ..., M}` is *infinite* if it is `0` or has infinitely many nonzero
digits. -/
def IsInfiniteSeq {M : ℕ} (d : ℕ → Fin (M + 1)) : Prop := d = 0 ∨ ∀ N, ∃ n ≥ N, d n ≠ 0

/-- Definitional unfolding of `IsInfiniteSeq`. -/
lemma isInfiniteSeq_def {M : ℕ} (d : ℕ → Fin (M + 1)) :
    IsInfiniteSeq d ↔ d = 0 ∨ ∀ N, ∃ n ≥ N, d n ≠ 0 := Iff.rfl

@[grind =] lemma isInfiniteSeq_iff {M : ℕ} {d : ℕ → Fin (M + 1)} :
    IsInfiniteSeq d ↔ d = 0 ∨ ∀ N, ∃ n ≥ N, d n ≠ 0 := Iff.rfl

lemma isInfiniteSeq_zero {M : ℕ} : IsInfiniteSeq (0 : ℕ → Fin (M + 1)) := Or.inl rfl

lemma isInfiniteSeq_iff_forall_ne_zero {M : ℕ} {d : ℕ → Fin (M + 1)} (hd : d ≠ 0) :
    IsInfiniteSeq d ↔ ∀ N, ∃ n ≥ N, d n ≠ 0 := by simp [isInfiniteSeq_iff, hd]

/-- Shifting an infinite sequence yields an infinite sequence. -/
lemma IsInfiniteSeq.shift {M : ℕ} {d : ℕ → Fin (M + 1)} (hd : IsInfiniteSeq d) :
    IsInfiniteSeq (shiftSeq d) := by
  rcases hd with rfl | h
  · exact Or.inl rfl
  · right; intro N; obtain ⟨n, hn, hdn⟩ := h (N + 1)
    exact ⟨n - 1, by omega, by simpa [shiftSeq_apply, Nat.sub_add_cancel (by omega : 1 ≤ n)]⟩

lemma IsInfiniteSeq.shift_iterate {M : ℕ} {d : ℕ → Fin (M + 1)} (hd : IsInfiniteSeq d) (k : ℕ) :
    IsInfiniteSeq (shiftSeq^[k] d) := by
  induction k with
  | zero => exact hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.shift

/-- Shifting preserves infiniteness unless `shiftSeq d = 0`. -/
lemma isInfiniteSeq_shift_iff {M : ℕ} {d : ℕ → Fin (M + 1)} :
    IsInfiniteSeq (shiftSeq d) ↔ shiftSeq d = 0 ∨ IsInfiniteSeq d := by
  refine ⟨fun h ↦ h.elim Or.inl fun hinf ↦ Or.inr <| Or.inr fun N ↦ ?_,
    fun h ↦ h.elim Or.inl IsInfiniteSeq.shift⟩
  obtain ⟨n, hn, hdn⟩ := hinf N; exact ⟨n + 1, by omega, hdn⟩

lemma isInfiniteSeq_shift_iff_of_ne_zero {M : ℕ} {d : ℕ → Fin (M + 1)} (hs : shiftSeq d ≠ 0) :
    IsInfiniteSeq (shiftSeq d) ↔ IsInfiniteSeq d := by rw [isInfiniteSeq_shift_iff]; simp [hs]

/-- Exact characterization of when `prependWord w d` is an infinite sequence. -/
lemma isInfiniteSeq_prependWord_iff {M : ℕ} (w : List (Fin (M + 1))) (d : ℕ → Fin (M + 1)) :
    IsInfiniteSeq (prependWord w d) ↔ (d = 0 ∧ ∀ a ∈ w, a = 0) ∨ ∀ N, ∃ n ≥ N, d n ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rintro (h0 | hinf)
    · left; refine ⟨by ext n; simpa [Nat.le_add_left] using congrFun h0 (n + w.length),
        fun a ha ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha; simpa [hi] using congrFun h0 i
    · right; intro N; obtain ⟨n, hn, hdn⟩ := hinf (N + w.length)
      exact ⟨n - w.length, by omega, by simpa [show w.length ≤ n by omega] using hdn⟩
  · rintro (⟨rfl, hw⟩ | hinf)
    · left; ext n; by_cases hn : n < w.length
      · simp [hn, hw _ (List.getElem_mem hn)]
      · simp [Nat.le_of_not_lt hn]
    · right; intro N; obtain ⟨k, hk, hdk⟩ := hinf N
      exact ⟨k + w.length, by omega, by simpa [Nat.le_add_left] using hdk⟩

lemma isInfiniteSeq_prependWord_of_ne_zero {M : ℕ} (w : List (Fin (M + 1))) {d : ℕ → Fin (M + 1)}
    (hd : d ≠ 0) : IsInfiniteSeq (prependWord w d) ↔ IsInfiniteSeq d := by
  rw [isInfiniteSeq_prependWord_iff, isInfiniteSeq_iff_forall_ne_zero hd]; simp [hd]

lemma isInfiniteSeq_periodicSeq {M : ℕ} (w : List (Fin (M + 1))) (hw : 0 < w.length) :
    IsInfiniteSeq (periodicSeq w hw) := by
  by_cases h0 : periodicSeq w hw = 0
  · exact Or.inl h0
  · have hne : periodicSeq w hw ≠ 0 := h0; rw [Function.ne_iff] at hne; obtain ⟨k, hk⟩ := hne
    right; intro N; exact ⟨N * w.length + k % w.length,
      Nat.le_add_right_of_le (Nat.le_mul_of_pos_right N hw), by simpa [periodicSeq_apply] using hk⟩

end InfiniteSeq

section LexOrder

/-- Strict lexicographic inequality on `ℕ → α` unfolded at the first differing coordinate. -/
lemma lexLt_iff {α : Type*} [LT α] {c d : ℕ → α} :
    toLex c < toLex d ↔ ∃ n, (∀ i < n, c i = d i) ∧ c n < d n := Iff.rfl

/-- Weak lexicographic inequality on `ℕ → α` characterized prefix-by-prefix. -/
lemma lexLe_iff_prefix {α : Type*} [LinearOrder α] {c d : ℕ → α} :
    toLex c ≤ toLex d ↔ ∀ n, (∀ i < n, c i = d i) → c n ≤ d n := by
  refine ⟨fun hle n hpre ↦ Pi.apply_le_of_toLex hle fun j hj ↦ hpre j hj, fun h ↦ ?_⟩
  by_cases hcd : c = d
  · subst hcd; exact le_rfl
  · apply le_of_lt; have hne : c ≠ d := hcd; rw [Function.ne_iff] at hne; classical
    let n := Nat.find hne
    have hpre : ∀ i < n, c i = d i := fun i hi ↦ not_not.mp (Nat.find_min hne hi)
    exact ⟨n, hpre, lt_of_le_of_ne (h n hpre) (Nat.find_spec hne)⟩

/-- Weak lexicographic inequality on `ℕ → α` characterized via finite prefix vectors. -/
lemma lexLe_iff_fin_prefix {α : Type*} [LinearOrder α] {c d : ℕ → α} :
    toLex c ≤ toLex d ↔ ∀ n : ℕ, toLex (fun i : Fin n ↦ c i) ≤ toLex (fun i : Fin n ↦ d i) := by
  rw [lexLe_iff_prefix]; refine ⟨fun h n ↦ ?_, fun h n hpre ↦ ?_⟩
  · rw [← not_lt]; rintro ⟨i, hpre, hlt⟩
    exact (h i fun j hj ↦ by
      simpa using (hpre ⟨j, lt_trans hj i.isLt⟩ (by simpa [Fin.lt_def] using hj)).symm).not_gt hlt
  · exact Pi.apply_le_of_toLex (h (n + 1)) (i := ⟨n, Nat.lt_succ_self n⟩)
      fun j hj ↦ by simpa using hpre j (by simpa [Fin.lt_def] using hj)

/-- Iterated shifting preserves strict lexicographic inequality when an initial prefix agrees. -/
lemma shiftSeq_lexLt_of_eq_prefix {α : Type*} [Preorder α] {c d : ℕ → α} {k : ℕ}
    (hpre : ∀ i < k, c i = d i) (hlt : toLex c < toLex d) :
    toLex (shiftSeq^[k] c) < toLex (shiftSeq^[k] d) := by
  obtain ⟨n, hni, hlt_n⟩ := lexLt_iff.mp hlt
  have hkn : k ≤ n := by by_contra hlt_k; exact ne_of_lt hlt_n (hpre n (Nat.lt_of_not_le hlt_k))
  exact ⟨n - k, fun i hi ↦ by simpa [shiftSeq_iterate] using hni (i + k) (by omega),
    by simpa [shiftSeq_iterate, Nat.sub_add_cancel hkn] using hlt_n⟩

lemma lexLt_iff_shiftSeq_of_eq_prefix {α : Type*} [Preorder α] {c d : ℕ → α} {k : ℕ}
    (hpre : ∀ i < k, c i = d i) :
    toLex c < toLex d ↔ toLex (shiftSeq^[k] c) < toLex (shiftSeq^[k] d) := by
  refine ⟨shiftSeq_lexLt_of_eq_prefix hpre, fun ⟨m, hm, hlt_m⟩ ↦ ⟨m + k, fun i hi ↦ ?_, ?_⟩⟩
  · by_cases hik : i < k
    · exact hpre i hik
    · simpa [shiftSeq_iterate, Nat.sub_add_cancel (Nat.le_of_not_lt hik)] using
        hm (i - k) (by omega)
  · simpa [shiftSeq_iterate] using hlt_m

/-- Strict lexicographic order on finite digit words via zero-padded extensions. -/
def wordLt {M : ℕ} (u v : List (Fin (M + 1))) : Prop :=
  toLex (appendZeroSeq u) < toLex (appendZeroSeq v)

/-- Definitional unfolding of `wordLt`. -/
lemma wordLt_def {M : ℕ} (u v : List (Fin (M + 1))) :
    wordLt u v ↔ toLex (appendZeroSeq u) < toLex (appendZeroSeq v) := Iff.rfl

@[simp, grind =] lemma wordLt_iff {M : ℕ} {u v : List (Fin (M + 1))} :
    wordLt u v ↔ toLex (appendZeroSeq u) < toLex (appendZeroSeq v) := Iff.rfl

lemma wordLt_iff_of_length_eq {M : ℕ} {u v : List (Fin (M + 1))} (hlen : u.length = v.length) :
    wordLt u v ↔ ∃ i, ∃ hi : i < u.length, (∀ j (hj : j < i),
      u[j]'(lt_trans hj hi) = v[j]'(hlen ▸ lt_trans hj hi)) ∧ u[i] < v[i]'(hlen ▸ hi) := by
  refine ⟨fun ⟨n, hn, hlt⟩ ↦ ?_, fun ⟨i, hi, hpre, hlt⟩ ↦ ⟨i, fun j hj ↦ ?_, ?_⟩⟩
  · have hnu : n < u.length := by
      by_contra hle; have h1 : u.length ≤ n := Nat.le_of_not_lt hle
      simp only [Pi.toLex_apply, appendZeroSeq_apply, prependWord_of_le _ _ h1,
        prependWord_of_le _ _ (hlen ▸ h1), Pi.zero_apply] at hlt
      exact lt_irrefl 0 hlt
    refine ⟨n, hnu, fun j hj ↦ ?_, ?_⟩
    · simpa [appendZeroSeq_apply, lt_trans hj hnu, hlen ▸ lt_trans hj hnu] using hn j hj
    · simpa [appendZeroSeq_apply, hnu, hlen ▸ hnu] using hlt
  · simp [appendZeroSeq_apply, lt_trans hj hi, hlen ▸ lt_trans hj hi, hpre j hj]
  · simpa [appendZeroSeq_apply, hi, hlen ▸ hi] using hlt

lemma prependWord_lexLt_of_wordLt {M : ℕ} {u v : List (Fin (M + 1))} (hlen : u.length = v.length)
    (huv : wordLt u v) (c d : ℕ → Fin (M + 1)) :
    toLex (prependWord u c) < toLex (prependWord v d) := by
  obtain ⟨i, hi, hpre, hlt⟩ := (wordLt_iff_of_length_eq hlen).mp huv
  exact ⟨i, fun j hj ↦ by simp [lt_trans hj hi, hlen ▸ lt_trans hj hi, hpre j hj],
    by simpa [hi, hlen ▸ hi] using hlt⟩

lemma wordLt_wordSucc {M : ℕ} {w : List (Fin (M + 1))} (hw : w ≠ [])
    (hlast : w.getLast hw < Fin.last M) : wordLt w (wordSucc w) := by
  rw [wordLt_iff_of_length_eq (wordSucc_length w).symm]
  have hpos := List.length_pos_of_ne_nil hw
  refine ⟨w.length - 1, Nat.sub_lt hpos zero_lt_one,
    fun j hj ↦ by rw [wordSucc_getElem_of_lt w (by omega)], ?_⟩
  have hwlast : w[w.length - 1] < Fin.last M := by simpa [List.getLast_eq_getElem] using hlast
  have hnot : ¬ (w.length - 1 + 1 < w.length) := by omega
  simp only [wordSucc_getElem, hnot, ↓reduceIte, hwlast]; rw [Fin.lt_def, fin_val_add_one hwlast]
  omega

lemma wordPred_wordLt {M : ℕ} {w : List (Fin (M + 1))} (hw : w ≠ [])
    (hlast : 0 < w.getLast hw) : wordLt (wordPred w) w := by
  have hlen := wordPred_length w; rw [wordLt_iff_of_length_eq hlen]
  have hpos := List.length_pos_of_ne_nil hw
  refine ⟨w.length - 1, by rw [hlen]; exact Nat.sub_lt hpos zero_lt_one,
    fun j hj ↦ wordPred_getElem_of_lt w (by omega), ?_⟩
  have hwlast : 0 < w[w.length - 1] := by simpa [List.getLast_eq_getElem] using hlast
  have hnot : ¬ (w.length - 1 + 1 < w.length) := by omega
  simp only [wordPred_getElem, hnot, ↓reduceIte, hwlast]; rw [Fin.lt_def, fin_val_sub_one hwlast]
  have hpos_val : 0 < (w[w.length - 1]).val := hwlast; omega
end LexOrder

/-! ### Projection Map `piBase` and Expansion Interval -/

section PiBase

/-- Base-`q` evaluation (projection) map $\pi_q(d) = \sum_{n=0}^\infty d_n q^{-(n+1)}$. -/
noncomputable def piBase {M : ℕ} (q : ℝ) (d : ℕ → Fin (M + 1)) : ℝ :=
  ∑' n : ℕ, (d n : ℝ) / q ^ (n + 1)

/-- Definitional unfolding of `piBase`. -/
lemma piBase_def {M : ℕ} (q : ℝ) (d : ℕ → Fin (M + 1)) :
    piBase q d = ∑' n : ℕ, (d n : ℝ) / q ^ (n + 1) := by rfl

private lemma summable_const_div_pow {q : ℝ} (hq : 1 < q) (c : ℝ) :
    Summable fun n : ℕ ↦ c / q ^ (n + 1) := by
  have hgeom : Summable fun n : ℕ ↦ (q⁻¹) ^ n :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)
  have hterm : (fun n : ℕ ↦ c / q ^ (n + 1)) = fun n : ℕ ↦ (c / q) * (q⁻¹) ^ n := by
    ext n; rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]; ring
  rw [hterm]; exact hgeom.mul_left (c / q)

private lemma tsum_const_div_pow {q : ℝ} (hq : 1 < q) (c : ℝ) :
    (∑' n : ℕ, c / q ^ (n + 1)) = c / (q - 1) := by
  have hsum : Summable fun n : ℕ ↦ (q⁻¹) ^ n :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  calc (∑' n : ℕ, c / q ^ (n + 1)) = ∑' n : ℕ, (c / q) * (q⁻¹) ^ n := by
        congr 1; ext n; rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]; ring
    _ = (c / q) * (1 - q⁻¹)⁻¹ := by
        rw [hsum.tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq)]
    _ = c / (q - 1) := by field_simp [hq0, hq1]

/-- For `1 < q`, the series defining `piBase q d` is summable. -/
theorem summable_piBase {M : ℕ} {q : ℝ} (hq : 1 < q) (d : ℕ → Fin (M + 1)) :
    Summable fun n : ℕ ↦ (d n : ℝ) / q ^ (n + 1) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_const_div_pow hq (M : ℝ))
  exact div_le_div_of_nonneg_right (mod_cast Nat.le_of_lt_succ (d n).isLt) (by positivity)

/-- For `0 ≤ q`, `piBase q d` is nonnegative. -/
theorem piBase_nonneg {M : ℕ} {q : ℝ} (hq : 0 ≤ q) (d : ℕ → Fin (M + 1)) : 0 ≤ piBase q d :=
  tsum_nonneg fun _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)

/-- Evaluation of `piBase` on the identically zero sequence. -/
@[simp, grind =] theorem piBase_zero {M : ℕ} (q : ℝ) :
    piBase q (0 : ℕ → Fin (M + 1)) = 0 := by simp [piBase_def]

/-- For `1 < q`, `piBase q (fun _ ↦ Fin.last M) = M / (q - 1)`. -/
theorem piBase_const_last {M : ℕ} {q : ℝ} (hq : 1 < q) :
    piBase q (fun _ ↦ Fin.last M) = (M : ℝ) / (q - 1) := by
  simpa [piBase_def] using tsum_const_div_pow hq (M : ℝ)

/-- For `1 < q`, `piBase q d ≤ M / (q - 1)`. -/
theorem piBase_le {M : ℕ} {q : ℝ} (hq : 1 < q) (d : ℕ → Fin (M + 1)) :
    piBase q d ≤ (M : ℝ) / (q - 1) := by
  rw [piBase_def, ← tsum_const_div_pow hq (M : ℝ)]
  exact (summable_piBase hq d).tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right
    (mod_cast Nat.le_of_lt_succ (d n).isLt) (by positivity)) (summable_const_div_pow hq (M : ℝ))

/-- For `1 < q`, `piBase q d = 0` if and only if `d = 0`. -/
theorem piBase_eq_zero_iff {M : ℕ} {q : ℝ} (hq : 1 < q) {d : ℕ → Fin (M + 1)} :
    piBase q d = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext n
  have hle := (summable_piBase hq d).le_tsum n (fun _ _ ↦ by positivity)
  have h0 : (d n : ℝ) / q ^ (n + 1) = 0 := le_antisymm (hle.trans h.le) (by positivity)
  have hdn : ((d n : ℕ) : ℝ) = 0 :=
    (div_eq_zero_iff.mp h0).resolve_right (by positivity : (0 : ℝ) < q ^ (n + 1)).ne'
  simp [Nat.cast_eq_zero.mp hdn]

/-- For `1 < q`, `piBase q d > 0` if and only if `d ≠ 0`. -/
theorem piBase_pos_iff {M : ℕ} {q : ℝ} (hq : 1 < q) {d : ℕ → Fin (M + 1)} :
    0 < piBase q d ↔ d ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (piBase_nonneg (by linarith) d), ne_comm,
    not_iff_not, piBase_eq_zero_iff hq]

/-- For `1 < q`, `piBase q d = (d 0 : ℝ) / q + piBase q (shiftSeq d) / q`. -/
theorem piBase_shift {M : ℕ} {q : ℝ} (hq : 1 < q) (d : ℕ → Fin (M + 1)) :
    piBase q d = (d 0 : ℝ) / q + piBase q (shiftSeq d) / q := by
  rw [piBase_def, (summable_piBase hq d).tsum_eq_zero_add, piBase_def, ← tsum_div_const]
  simp only [zero_add, pow_one, shiftSeq_apply]
  congr 1; refine tsum_congr fun n ↦ ?_; rw [pow_succ, div_div]

/-- Partial-sum and shifted-tail decomposition of `piBase q d`. -/
theorem piBase_eq_sum_add_shift {M : ℕ} {q : ℝ} (hq : 1 < q) (d : ℕ → Fin (M + 1)) (n : ℕ) :
    piBase q d = (∑ i ∈ Finset.range n, (d i : ℝ) / q ^ (i + 1)) +
      piBase q (shiftSeq^[n] d) / q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]; congr 1
    rw [piBase_shift hq (shiftSeq^[n] d), shiftSeq_iterate, zero_add,
      ← Function.iterate_succ_apply' shiftSeq n d]; ring

/-- Reflection identity: `piBase q (reflectSeq d) = M / (q - 1) - piBase q d` for `1 < q`. -/
theorem piBase_reflect {M : ℕ} {q : ℝ} (hq : 1 < q) (d : ℕ → Fin (M + 1)) :
    piBase q (reflectSeq d) = (M : ℝ) / (q - 1) - piBase q d := by
  have hsum : piBase q (reflectSeq d) + piBase q d = (M : ℝ) / (q - 1) := by
    rw [piBase_def, piBase_def,
      ← (summable_piBase hq (reflectSeq d)).tsum_add (summable_piBase hq d),
      ← tsum_const_div_pow hq (M : ℝ)]
    refine tsum_congr fun n ↦ ?_
    have hval : ((Fin.rev (d n) : ℕ) : ℝ) + ((d n : ℕ) : ℝ) = (M : ℝ) := by
      exact_mod_cast Fin.rev_add_cast (d n)
    simp only [reflectSeq_apply, ← add_div, hval]
  linarith

/-- For `1 < q`, `piBase q d = M / (q - 1)` if and only if `d = fun _ ↦ Fin.last M`. -/
theorem piBase_eq_top_iff {M : ℕ} {q : ℝ} (hq : 1 < q) {d : ℕ → Fin (M + 1)} :
    piBase q d = (M : ℝ) / (q - 1) ↔ d = fun _ ↦ Fin.last M := by
  have hiff : piBase q d = (M : ℝ) / (q - 1) ↔ piBase q (reflectSeq d) = 0 := by
    rw [piBase_reflect hq d, sub_eq_zero, eq_comm]
  rw [hiff, piBase_eq_zero_iff hq]
  exact ⟨fun h ↦ calc d = reflectSeq (reflectSeq d) := (reflectSeq_reflectSeq d).symm
    _ = reflectSeq 0 := by rw [h]
    _ = fun _ ↦ Fin.last M := reflectSeq_zero, by rintro rfl; exact reflectSeq_const_last⟩

/-- For fixed `q > 1`, `piBase q` is continuous on the sequence space `ℕ → Fin (M + 1)`. -/
@[fun_prop] theorem continuous_piBase {M : ℕ} {q : ℝ} (hq : 1 < q) :
    Continuous (piBase (M := M) q) := by
  refine continuous_tsum (u := fun n : ℕ ↦ (M : ℝ) / q ^ (n + 1)) (fun n ↦ ?_)
    (summable_const_div_pow hq (M : ℝ)) (fun n d ↦ ?_)
  · exact ((continuous_of_discreteTopology (α := Fin (M + 1))
      (f := fun x : Fin (M + 1) ↦ (x : ℝ))).comp (continuous_apply n)).div_const _
  · rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (mod_cast Nat.le_of_lt_succ (d n).isLt) (by positivity)

/-- For fixed sequence `d`, `q ↦ piBase q d` is continuous on `(1, ∞)`. -/
theorem continuousOn_piBase_base {M : ℕ} (d : ℕ → Fin (M + 1)) :
    ContinuousOn (fun q ↦ piBase q d) (Set.Ioi 1) := by
  intro q₀ hq₀; have hq₀' : 1 < q₀ := hq₀; let r : ℝ := (1 + q₀) / 2
  have hr1 : 1 < r := by dsimp only [r]; linarith
  have hrq₀ : r < q₀ := by dsimp only [r]; linarith
  have hcont_r : ContinuousOn (fun q : ℝ ↦ piBase q d) (Set.Ioi r) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ (M : ℝ) / r ^ (n + 1)) (fun n ↦ ?_)
      (summable_const_div_pow hr1 (M : ℝ)) (fun n q hq ↦ ?_)
    · exact continuousOn_const.div (ContinuousOn.pow continuousOn_id _)
        fun q hq ↦ pow_ne_zero _ (by have hq1 : 1 < q := lt_trans hr1 hq; linarith)
    · have hqr : r < q := hq; have hq0 : 0 < q := by linarith
      have hr0 : 0 < r := by linarith
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _))]
      exact div_le_div₀ (Nat.cast_nonneg _) (mod_cast Nat.le_of_lt_succ (d n).isLt)
        (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le hqr.le _)
  exact (hcont_r.continuousAt (Ioi_mem_nhds hrq₀)).continuousWithinAt

/-- For any nonzero sequence `d ≠ 0`, `q ↦ piBase q d` is strictly decreasing on `(1, ∞)`. -/
theorem strictAntiOn_piBase_base {M : ℕ} {d : ℕ → Fin (M + 1)} (hd : d ≠ 0) :
    StrictAntiOn (fun q ↦ piBase q d) (Set.Ioi 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt; have hq₁' : 1 < q₁ := hq₁; have hq₂' : 1 < q₂ := hq₂
  rw [Function.ne_iff] at hd; obtain ⟨n₀, hn₀⟩ := hd
  have hpos : (0 : ℝ) < (d n₀ : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_ne_zero.mpr hn₀)
  refine (summable_piBase hq₁' d).tsum_lt_tsum_of_nonneg (i := n₀) (fun _ ↦ by positivity)
    (fun n ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_left₀ (by linarith) hlt.le _))
    (div_lt_div_of_pos_left hpos (by positivity)
      (pow_lt_pow_left₀ hlt (by linarith) (Nat.succ_ne_zero n₀)))

private lemma exists_finset_card_eq_and_ne_zero {M : ℕ} {d : ℕ → Fin (M + 1)}
    (hd_inf : IsInfiniteSeq d) (hd : d ≠ 0) (K : ℕ) :
    ∃ S : Finset ℕ, S.card = K ∧ ∀ n ∈ S, d n ≠ 0 := by
  have hinf := (isInfiniteSeq_iff_forall_ne_zero hd).mp hd_inf
  induction K with
  | zero => exact ⟨∅, rfl, fun _ h ↦ by simp at h⟩
  | succ K ih =>
    obtain ⟨S, hcard, hS⟩ := ih
    let N : ℕ := if hne : S.Nonempty then S.max' hne + 1 else 0
    obtain ⟨n, hn, hdn⟩ := hinf N
    have hnS : n ∉ S := fun hmem ↦ by
      have hne : S.Nonempty := ⟨n, hmem⟩; have hle := S.le_max' n hmem
      have hN : N = S.max' hne + 1 := dite_eq_left hne; omega
    refine ⟨insert n S, by rw [Finset.card_insert_of_notMem hnS, hcard], fun m hm ↦ ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hmS <;> [exact hdn; exact hS m hmS]

/-- For any nonzero infinite sequence `d`, `piBase q d → +∞` as `q → 1⁺`. -/
theorem tendsto_piBase_nhdsGT_one {M : ℕ} {d : ℕ → Fin (M + 1)}
    (hd_inf : IsInfiniteSeq d) (hd : d ≠ 0) : Tendsto (fun q ↦ piBase q d) (𝓝[>] 1) atTop := by
  rw [tendsto_atTop]; intro B; obtain ⟨K, hKB⟩ := exists_nat_gt B
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_and_ne_zero hd_inf hd K
  have hlim : Tendsto (fun q : ℝ ↦ ∑ n ∈ S, (d n : ℝ) / q ^ (n + 1))
      (𝓝[>] 1) (𝓝 (∑ n ∈ S, (d n : ℝ))) :=
    tendsto_finsetSum S fun n _ ↦ by
      have hc : ContinuousWithinAt (fun q : ℝ ↦ (d n : ℝ) / q ^ (n + 1)) (Set.Ioi 1) 1 :=
        (continuousAt_const.div (continuousAt_id.pow _) (by norm_num)).continuousWithinAt
      simpa using hc.tendsto
  have hsum_ge : (K : ℝ) ≤ ∑ n ∈ S, (d n : ℝ) := by
    calc (K : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp [hcard]
      _ ≤ ∑ n ∈ S, (d n : ℝ) := Finset.sum_le_sum fun n hn ↦ by
        exact_mod_cast Nat.succ_le_of_lt (Fin.pos_iff_ne_zero.mpr (hS n hn))
  filter_upwards [hlim.eventually (Ioi_mem_nhds (lt_of_lt_of_le hKB hsum_ge)),
    self_mem_nhdsWithin] with q hq_sum hq1
  have hq1' : 1 < q := hq1
  exact le_trans hq_sum.le ((summable_piBase hq1' d).sum_le_tsum S (fun _ _ ↦ by positivity))

/-- Sharpness witness for `tendsto_piBase_nhdsGT_one`: `1 0^∞` satisfies `piBase q (1 0^∞) < 1`
for all `q > 1`, so it does not diverge to `+∞` as `q → 1⁺`. -/
theorem not_tendsto_piBase_nhdsGT_one_appendZeroSeq {M : ℕ} (hM : 0 < M) :
    ¬ Tendsto (fun q ↦ piBase q (appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))]))
      (𝓝[>] 1) atTop := by
  intro htend
  obtain ⟨q, hq_pi, hq1⟩ := ((htend.eventually (Ioi_mem_atTop 1)).and self_mem_nhdsWithin).exists
  have hq1' : 1 < q := hq1
  have heval : piBase q (appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))]) = q⁻¹ := by
    rw [piBase_shift hq1', appendZeroSeq_apply, prependWord_of_lt _ _ (by simp)]
    have hshift : shiftSeq (appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))]) = 0 := by
      simpa using shiftSeq_iterate_appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))]
    rw [hshift, piBase_zero, Fin.val_mk]; simp [one_div]
  linarith [inv_lt_one_of_one_lt₀ hq1']

private noncomputable def greedyRem (M : ℕ) (q x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => q * greedyRem M q x n - (min M ⌊q * greedyRem M q x n⌋₊ : ℝ)

private noncomputable def greedyDigit (M : ℕ) (q x : ℝ) (n : ℕ) : Fin (M + 1) :=
  ⟨min M ⌊q * greedyRem M q x n⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

private lemma greedyRem_bounds {M : ℕ} {q : ℝ} (hq1 : 1 < q) (hqM : q ≤ M + 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ (M : ℝ) / (q - 1)) (n : ℕ) :
    0 ≤ greedyRem M q x n ∧ greedyRem M q x n ≤ (M : ℝ) / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have hq_sub : 0 < q - 1 := by linarith
  have h1M : 1 ≤ (M : ℝ) / (q - 1) := (one_le_div hq_sub).mpr (by linarith)
  induction n with
  | zero => exact ⟨hx0, hxM⟩
  | succ n ih =>
    obtain ⟨hn0, hnM⟩ := ih; simp only [greedyRem]
    have hmul0 : 0 ≤ q * greedyRem M q x n := mul_nonneg hq0.le hn0
    refine ⟨sub_nonneg.mpr (le_trans (by exact_mod_cast min_le_right M _) (Nat.floor_le hmul0)),
      ?_⟩
    by_cases hlt : ⌊q * greedyRem M q x n⌋₊ < M
    · have hmin : (min M ⌊q * greedyRem M q x n⌋₊ : ℝ) = (⌊q * greedyRem M q x n⌋₊ : ℝ) := by
        exact_mod_cast min_eq_right hlt.le
      rw [hmin]; linarith [Nat.lt_floor_add_one (q * greedyRem M q x n)]
    · have hmin : (min M ⌊q * greedyRem M q x n⌋₊ : ℝ) = (M : ℝ) := by
        exact_mod_cast min_eq_left (Nat.le_of_not_lt hlt)
      rw [hmin]
      calc q * greedyRem M q x n - (M : ℝ) ≤ q * ((M : ℝ) / (q - 1)) - (M : ℝ) := by gcongr
        _ = (M : ℝ) / (q - 1) := by field_simp [hq_sub.ne']; ring

private lemma greedyRem_sum_eq {M : ℕ} {q : ℝ} (hq0 : q ≠ 0) (x : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (greedyDigit M q x i : ℝ) / q ^ (i + 1)) +
      greedyRem M q x n / q ^ n = x := by
  induction n with
  | zero => simp [greedyRem]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : (greedyDigit M q x n : ℝ) / q ^ (n + 1) +
        greedyRem M q x (n + 1) / q ^ (n + 1) = greedyRem M q x n / q ^ n := by
      simp only [greedyDigit, greedyRem, Fin.val_mk, Nat.cast_min]; field_simp [hq0]; ring
    linarith

/-- For `1 < q ≤ M + 1`, `piBase q` maps `ℕ → Fin (M + 1)` surjectively onto `[0, M / (q - 1)]`. -/
theorem surjOn_piBase {M : ℕ} {q : ℝ} (hq1 : 1 < q) (hqM : q ≤ M + 1) :
    Set.SurjOn (piBase (M := M) q) Set.univ (Set.Icc 0 ((M : ℝ) / (q - 1))) := by
  intro x hx; refine ⟨greedyDigit M q x, Set.mem_univ _, ?_⟩
  have hq0 : 0 < q := by linarith
  have hsum : Tendsto
      (fun n ↦ ∑ i ∈ Finset.range n, (greedyDigit M q x i : ℝ) / q ^ (i + 1))
      atTop (𝓝 (piBase q (greedyDigit M q x))) :=
    (summable_piBase hq1 (greedyDigit M q x)).hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun n ↦ greedyRem M q x n / q ^ n) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun n : ℕ ↦ ((M : ℝ) / (q - 1)) * (q⁻¹) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hq1)).const_mul ((M : ℝ) / (q - 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun n ↦ div_nonneg (greedyRem_bounds hq1 hqM hx.1 hx.2 n).1 (by positivity)) fun n ↦ ?_
    simpa [div_eq_mul_inv, inv_pow, mul_comm] using mul_le_mul_of_nonneg_right
      (greedyRem_bounds hq1 hqM hx.1 hx.2 n).2 (by positivity : (0 : ℝ) ≤ (q ^ n)⁻¹)
  have hadd := hsum.add hrem; rw [add_zero] at hadd
  have hconst : (fun n ↦ (∑ i ∈ Finset.range n, (greedyDigit M q x i : ℝ) / q ^ (i + 1)) +
      greedyRem M q x n / q ^ n) = fun _ ↦ x := by ext n; exact greedyRem_sum_eq hq0.ne' x n
  rw [hconst] at hadd; exact tendsto_nhds_unique hadd tendsto_const_nhds
end PiBase

/-! ### Univoque Sets and Bases -/

section UnivoqueSets

/-- The expansion interval `I_{M,q} = [0, M / (q - 1)]`. -/
noncomputable def expansionInterval (M : ℕ) (q : ℝ) : Set ℝ := Set.Icc 0 ((M : ℝ) / (q - 1))

/-- Definitional unfolding of `expansionInterval`. -/
lemma expansionInterval_def (M : ℕ) (q : ℝ) :
    expansionInterval M q = Set.Icc 0 ((M : ℝ) / (q - 1)) := by rfl

@[simp, grind =] lemma mem_expansionInterval_iff (M : ℕ) (q x : ℝ) :
    x ∈ expansionInterval M q ↔ 0 ≤ x ∧ x ≤ (M : ℝ) / (q - 1) := Iff.rfl

/-- The univoque set `U_{M,q}` of real numbers having a unique base-`q` expansion. -/
def univoqueSet (M : ℕ) (q : ℝ) : Set ℝ := {x : ℝ | ∃! d : ℕ → Fin (M + 1), piBase q d = x}

/-- Definitional unfolding of `univoqueSet`. -/
lemma univoqueSet_def (M : ℕ) (q : ℝ) :
    univoqueSet M q = {x : ℝ | ∃! d : ℕ → Fin (M + 1), piBase q d = x} := by rfl

@[grind =] lemma mem_univoqueSet_iff (M : ℕ) (q x : ℝ) :
    x ∈ univoqueSet M q ↔ ∃! d : ℕ → Fin (M + 1), piBase q d = x := Iff.rfl

/-- The symbolic univoque code set `U'_{M,q}` of sequences uniquely determined by `piBase q`. -/
def univoqueCodeSet (M : ℕ) (q : ℝ) : Set (ℕ → Fin (M + 1)) :=
  {d | ∀ e : ℕ → Fin (M + 1), piBase q e = piBase q d → e = d}

/-- Definitional unfolding of `univoqueCodeSet`. -/
lemma univoqueCodeSet_def (M : ℕ) (q : ℝ) : univoqueCodeSet M q =
    {d : ℕ → Fin (M + 1) | ∀ e : ℕ → Fin (M + 1), piBase q e = piBase q d → e = d} := by rfl

@[grind =] lemma mem_univoqueCodeSet_iff (M : ℕ) (q : ℝ) (d : ℕ → Fin (M + 1)) :
    d ∈ univoqueCodeSet M q ↔ ∀ e : ℕ → Fin (M + 1), piBase q e = piBase q d → e = d := Iff.rfl

lemma piBase_mem_univoqueSet_iff {M : ℕ} {q : ℝ} {d : ℕ → Fin (M + 1)} :
    piBase q d ∈ univoqueSet M q ↔ d ∈ univoqueCodeSet M q :=
  ⟨fun ⟨_, _, hd'⟩ e he ↦ (hd' e he).trans (hd' d rfl).symm, fun hd ↦ ⟨d, rfl, hd⟩⟩

lemma piBase_image_univoqueCodeSet (M : ℕ) (q : ℝ) :
    piBase q '' univoqueCodeSet M q = univoqueSet M q := by
  ext x; exact ⟨fun ⟨_, hd, hx⟩ ↦ hx ▸ piBase_mem_univoqueSet_iff.mpr hd,
    fun ⟨d, hd, huniq⟩ ↦ ⟨d, fun e he ↦ huniq e (he.trans hd), hd⟩⟩

lemma univoqueSet_subset_expansionInterval {M : ℕ} {q : ℝ} (hq : 1 < q) :
    univoqueSet M q ⊆ expansionInterval M q := by
  rintro x ⟨d, rfl, -⟩; exact ⟨piBase_nonneg (by linarith) d, piBase_le hq d⟩

lemma zero_mem_univoqueSet {M : ℕ} {q : ℝ} (hq : 1 < q) : (0 : ℝ) ∈ univoqueSet M q :=
  ⟨0, piBase_zero q, fun _ he ↦ (piBase_eq_zero_iff hq).mp he⟩

lemma top_mem_univoqueSet {M : ℕ} {q : ℝ} (hq : 1 < q) :
    (M : ℝ) / (q - 1) ∈ univoqueSet M q :=
  ⟨fun _ ↦ Fin.last M, piBase_const_last hq, fun _ he ↦ (piBase_eq_top_iff hq).mp he⟩

/-- The set of univoque bases `U(M)` of bases `q > 1` in which `1` has a unique `q`-expansion. -/
def univoqueBases (M : ℕ) : Set ℝ :=
  {q : ℝ | 1 < q ∧ ∃! d : ℕ → Fin (M + 1), piBase q d = 1}

/-- Definitional unfolding of `univoqueBases`. -/
lemma univoqueBases_def (M : ℕ) :
    univoqueBases M = {q : ℝ | 1 < q ∧ ∃! d : ℕ → Fin (M + 1), piBase q d = 1} := by rfl

@[grind =] lemma mem_univoqueBases_iff (M : ℕ) (q : ℝ) :
    q ∈ univoqueBases M ↔ 1 < q ∧ ∃! d : ℕ → Fin (M + 1), piBase q d = 1 := Iff.rfl

lemma mem_univoqueBases_iff_mem_univoqueSet (M : ℕ) (q : ℝ) :
    q ∈ univoqueBases M ↔ 1 < q ∧ 1 ∈ univoqueSet M q := Iff.rfl

/-- The set `B₂(M)` of bases `q ∈ (1, M + 1]` for which some point in `I_{M,q}` admits
precisely two distinct `q`-expansions. -/
def twoExpansionsBases (M : ℕ) : Set ℝ :=
  {q : ℝ | q ∈ Set.Ioc 1 ((M : ℝ) + 1) ∧
    ∃ x ∈ expansionInterval M q, {d : ℕ → Fin (M + 1) | piBase q d = x}.encard = 2}

/-- Definitional unfolding of `twoExpansionsBases`. -/
lemma twoExpansionsBases_def (M : ℕ) :
    twoExpansionsBases M = {q : ℝ | q ∈ Set.Ioc 1 ((M : ℝ) + 1) ∧
      ∃ x ∈ expansionInterval M q, {d : ℕ → Fin (M + 1) | piBase q d = x}.encard = 2} := by rfl

@[grind =] lemma mem_twoExpansionsBases_iff (M : ℕ) (q : ℝ) :
    q ∈ twoExpansionsBases M ↔ q ∈ Set.Ioc 1 ((M : ℝ) + 1) ∧
      ∃ x ∈ expansionInterval M q, {d : ℕ → Fin (M + 1) | piBase q d = x}.encard = 2 := Iff.rfl

/-- Every univoque base satisfies `1 < q ≤ M + 1`. -/
theorem univoqueBases_subset_Ioc (M : ℕ) : univoqueBases M ⊆ Set.Ioc 1 ((M : ℝ) + 1) := by
  rintro q ⟨hq1, d, hd1, -⟩; refine ⟨hq1, ?_⟩
  by_contra hgt; have hqM : (M : ℝ) + 1 < q := lt_of_not_ge hgt
  have hlt1 : (M : ℝ) / (q - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith [piBase_le hq1 d]

/-- For `0 < M`, the integer base `M + 1` belongs to `univoqueBases M` with unique expansion
`M^∞`. -/
theorem add_one_mem_univoqueBases {M : ℕ} (hM : 0 < M) : (M : ℝ) + 1 ∈ univoqueBases M := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hq1 : 1 < (M : ℝ) + 1 := by linarith
  have hval : (M : ℝ) / (((M : ℝ) + 1) - 1) = 1 := by rw [add_sub_cancel_right, div_self hM_pos.ne']
  refine ⟨hq1, fun _ ↦ Fin.last M, ?_, fun e he ↦ ?_⟩
  · dsimp only; rw [piBase_const_last (M := M) hq1, hval]
  · nth_rw 2 [← hval] at he; exact (piBase_eq_top_iff (M := M) hq1).mp he

/-- For `q ∈ univoqueBases M` (`M ≥ 1`), `q⁻¹` lies in `expansionInterval M q` and has precisely
two `q`-expansions (`1 0^∞` and `0 α`). -/
theorem inv_twoExpansions_of_mem_univoqueBases {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ univoqueBases M) :
    q⁻¹ ∈ expansionInterval M q ∧ {d : ℕ → Fin (M + 1) | piBase q d = q⁻¹}.encard = 2 := by
  obtain ⟨hq1, α, hα, hα_uniq⟩ := hq
  let d₁ : ℕ → Fin (M + 1) := prependWord [⟨1, by omega⟩] 0
  let d₂ : ℕ → Fin (M + 1) := prependWord [0] α
  have hd₁_eq : piBase q d₁ = q⁻¹ := by
    rw [piBase_shift hq1, show shiftSeq d₁ = 0 by simp [d₁], piBase_zero]; norm_num [d₁, one_div]
  have hd₂_eq : piBase q d₂ = q⁻¹ := by
    rw [piBase_shift hq1, show shiftSeq d₂ = α by simp [d₂], hα]; norm_num [d₂, one_div]
  have hne : d₁ ≠ d₂ := fun heq ↦ by
    have h0 := congrFun heq 0
    simp only [d₁, d₂, prependWord_cons_zero, Fin.ext_iff, Fin.val_zero] at h0; omega
  have hint : q⁻¹ ∈ expansionInterval M q := by
    rw [← hd₁_eq]; exact ⟨piBase_nonneg (by linarith) d₁, piBase_le hq1 d₁⟩
  have hset : {d : ℕ → Fin (M + 1) | piBase q d = q⁻¹} = {d₁, d₂} := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hd ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hd₁_eq) (fun h ↦ h ▸ hd₂_eq)⟩
    rw [piBase_shift hq1] at hd
    have hq0 : (0 : ℝ) < q := by linarith
    have hmul : (d 0 : ℝ) + piBase q (shiftSeq d) = 1 :=
      (div_left_inj₀ hq0.ne').mp (by simpa [add_div, one_div] using hd)
    have hnonneg : 0 ≤ piBase q (shiftSeq d) := piBase_nonneg (by linarith) (shiftSeq d)
    have hd0_le : (d 0 : ℕ) ≤ 1 := by exact_mod_cast (by linarith : ((d 0 : ℕ) : ℝ) ≤ 1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd0_le with hd0 | hd0
    · right; have hshift := hα_uniq (shiftSeq d) (by
        linarith [show ((d 0 : ℕ) : ℝ) = 0 from mod_cast hd0])
      funext n; cases n with
      | zero => exact Fin.ext hd0 | succ n => simpa [d₂] using congrFun hshift n
    · left; have hshift := (piBase_eq_zero_iff hq1).mp (by
        linarith [show ((d 0 : ℕ) : ℝ) = 1 from mod_cast hd0])
      funext n; cases n with
      | zero => exact Fin.ext hd0 | succ n => simpa [d₁] using congrFun hshift n
  rw [hset, Set.encard_pair hne]; exact ⟨hint, rfl⟩

/-- Every univoque base admits some point in `I_{M,q}` with precisely two expansions
(`U(M) ⊆ B₂(M)`). -/
theorem univoqueBases_subset_twoExpansionsBases {M : ℕ} (hM : 0 < M) :
    univoqueBases M ⊆ twoExpansionsBases M :=
  fun q hq ↦ ⟨univoqueBases_subset_Ioc M hq, q⁻¹, inv_twoExpansions_of_mem_univoqueBases hM hq⟩

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- `0` is not a univoque base. -/
theorem zero_notMem_univoqueBases (M : ℕ) : (0 : ℝ) ∉ univoqueBases M := fun h ↦ by linarith [h.1]

/-- `1` is not a univoque base. -/
theorem one_notMem_univoqueBases (M : ℕ) : (1 : ℝ) ∉ univoqueBases M := fun h ↦ lt_irrefl 1 h.1

/-- `2` belongs to `univoqueBases 1`. -/
theorem two_mem_univoqueBases_one : (2 : ℝ) ∈ univoqueBases 1 := by
  convert add_one_mem_univoqueBases (M := 1) one_pos; norm_num

/-- Over `{0, 1}` in base `2`, the all-ones sequence evaluates to `1`. -/
theorem piBase_two_const_one : piBase (M := 1) 2 (fun _ ↦ 1) = 1 := by
  have h := piBase_const_last (M := 1) (q := 2) one_lt_two; norm_num at h; simpa using h

/-- `2` belongs to `twoExpansionsBases 1`. -/
theorem two_mem_twoExpansionsBases_one : (2 : ℝ) ∈ twoExpansionsBases 1 :=
  univoqueBases_subset_twoExpansionsBases one_pos two_mem_univoqueBases_one

/-- Over `{0, 1, 2}`, `2` lies in `(1, 3]` yet is not a univoque base. -/
theorem two_notMem_univoqueBases_two : (2 : ℝ) ∉ univoqueBases 2 := by
  rintro ⟨-, d, -, huniq⟩
  let d₁ : ℕ → Fin 3 := prependWord [2] 0; let d₂ : ℕ → Fin 3 := fun _ ↦ 1
  have h1 : piBase (M := 2) 2 d₁ = 1 := by
    rw [piBase_shift one_lt_two, show shiftSeq d₁ = 0 by simp [d₁], piBase_zero]; norm_num [d₁]
  have h2 : piBase (M := 2) 2 d₂ = 1 := by
    have hc : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (n + 1)) = 1 := by
      rw [tsum_const_div_pow one_lt_two 1]; norm_num
    simpa [piBase_def, d₂] using hc
  have h0 := congrFun ((huniq d₁ h1).trans (huniq d₂ h2).symm) 0; simp [d₁, d₂] at h0

/-- For `M = 1`, `3` exceeds `M + 1 = 2` and therefore is not a univoque base. -/
theorem three_notMem_univoqueBases_one : (3 : ℝ) ∉ univoqueBases 1 := fun h ↦ by
  have hm := univoqueBases_subset_Ioc 1 h; norm_num at hm

/-- Over `{0, 1}` in base `2`, `1 / 2` does not belong to `univoqueSet 1 2`. -/
theorem half_notMem_univoqueSet_one_two : (1 / 2 : ℝ) ∉ univoqueSet 1 2 := by
  rintro ⟨d, -, huniq⟩
  let d₁ : ℕ → Fin 2 := prependWord [1] 0; let d₂ : ℕ → Fin 2 := prependWord [0] (fun _ ↦ 1)
  have h1 : piBase (M := 1) 2 d₁ = 1 / 2 := by
    rw [piBase_shift one_lt_two, show shiftSeq d₁ = 0 by simp [d₁], piBase_zero]; norm_num [d₁]
  have h2 : piBase (M := 1) 2 d₂ = 1 / 2 := by
    rw [piBase_shift one_lt_two, show shiftSeq d₂ = fun _ ↦ 1 by simp [d₂], piBase_two_const_one]
    norm_num [d₂]
  have h0 := congrFun ((huniq d₁ h1).trans (huniq d₂ h2).symm) 0; simp [d₁, d₂] at h0
end UnivoqueSets

end PaperLib.Real.BetaExpansion
