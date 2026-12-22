module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Computability.AutomaticSequence.ThueMorse

import PaperLib.Combinatorics.Words.Antipower.ThueMorseOverlap

/-!
# Thue's Ternary Squarefree Word and the Bean–Ehrenfeucht–McNulty Theorem

This module constructs Thue's infinite squarefree ternary word `List.thueTernaryWord : ℕ → Fin 3`
from adjacent transitions of the binary Thue–Morse sequence `TauCeti.thueMorse`, proves its
squarefreeness in both indexed and finite-factor forms, and establishes the
**Bean–Ehrenfeucht–McNulty theorem**: the set of squarefree right-infinite words over `Fin 3` is
uncountable.

Concretely:
1. **Squarefree equivalence and Thue's ternary word**: `List.thueTernaryWord` maps indices where
   `thueMorse n = thueMorse (n + 1)` to `0` (including every index `4 * n + 1`), `(false, true)` to
   `1`, and `(true, false)` to `2`. Overlap-freeness of `thueMorse` implies that `thueTernaryWord`
   avoids all nonempty squares `u ++ u`.
2. **Bit-modulated quaternary lift and `18`-uniform comma-free morphism**: for each bit stream
   `β : ℕ → Bool`, `List.modulatedQuaternaryWord β : ℕ → Fin 4` splits the `0`-positions at
   `n ≡ 1 (mod 4)` according to `β (n / 4)` while projecting back onto `thueTernaryWord`. Applying
   the injective `18`-uniform block map `List.ternaryLiftBlock : Fin 4 → List (Fin 3)` produces the
   continuum family `List.ternaryContinuumWord : (ℕ → Bool) → ℕ → Fin 3` of pairwise distinct
   squarefree ternary infinite words.
3. **Uncountability**: combining `List.ternaryContinuumWord_injective` and
   `List.not_isFactorOfInf_append_self_ternaryContinuumWord` with Cantor's theorem yields
   `List.not_countable_ternary_squarefree_factors`.

## Main declarations

- `List.forall_not_isFactorOfInf_append_self_iff`: equivalence between finite-factor squarefreeness
  and indexed squarefreeness of a right-infinite word `w : ℕ → α`.
- `List.thueTernaryWord`, `List.thueTernaryWord_def`, `List.thueTernaryWord_zero`,
  `List.thueTernaryWord_one`, `List.thueTernaryWord_two`, `List.thueTernaryWord_three`,
  `List.thueTernaryWord_four_mul_add_one`, `List.thueTernaryWord_ne_succ`,
  `List.not_thueTernaryWord_square`, `List.not_isFactorOfInf_append_self_thueTernaryWord`:
  Thue's infinite ternary word and its squarefreeness.
- `List.modulatedQuaternaryWord`, `List.modulatedQuaternaryWord_def`,
  `List.modulatedQuaternaryWord_four_mul_add_one`, `List.modulatedQuaternaryWord_injective`:
  injective bit-stream modulation over `Fin 4` fibering over `thueTernaryWord`.
- `List.ternaryLiftBlock`, `List.ternaryLiftBlock_def`, `List.length_ternaryLiftBlock`,
  `List.ternaryLiftBlock_injective`, `List.ternaryContinuumWord`, `List.ternaryContinuumWord_def`,
  `List.ternaryContinuumWord_eighteen_mul_add`, `List.ternaryContinuumWord_injective`,
  `List.not_ternaryContinuumWord_square`,
  `List.not_isFactorOfInf_append_self_ternaryContinuumWord`:
  comma-free `18`-uniform ternary lift and continuum embedding into squarefree ternary words.
- `List.not_countable_ternary_squarefree_factors`,
  `List.not_countable_ternary_squarefree_indexed`:
  the Bean–Ehrenfeucht–McNulty uncountability theorem for infinite ternary squarefree words.

## References

* Jeffrey Shallit, *Ten Squares Force an Overlap*, arXiv:2605.28570 (2026) (source licensed
  under CC BY 4.0).
-/

namespace List

/-! ### Squarefree factor characterization on right-infinite words -/

section SquarefreeEquiv

/-- A right-infinite word `w : ℕ → α` avoids all nonempty square factors `u ++ u` if and only if
no positive half-length `m > 0` and starting index `i` satisfy `w (i + j) = w (i + m + j)` for all
`j < m`. -/
public theorem forall_not_isFactorOfInf_append_self_iff {α : Type*} {w : ℕ → α} :
    (∀ u : List α, u ≠ [] → ¬ IsFactorOfInf (u ++ u) w) ↔
      ∀ {m : ℕ}, 0 < m → ∀ i : ℕ, ¬ ∀ j < m, w (i + j) = w (i + m + j) := by
  constructor
  · intro hfac m hm i hsq
    let u : List α := infSlice w i m
    have hu : u ≠ [] := ne_nil_of_length_pos (by simp only [u, length_infSlice]; exact hm)
    refine hfac u hu (isFactorOfInf_iff.mpr ⟨i, ?_⟩)
    rw [length_append, length_infSlice, infSlice_add]
    congr 1
    refine ext_getElem (by simp only [u, length_infSlice]) fun j hj1 hj2 ↦ ?_
    have hj : j < m := by simpa only [length_infSlice] using hj1
    simp only [u, getElem_infSlice]
    exact (hsq j hj).symm
  · intro hsq u hu hfac
    rw [isFactorOfInf_iff] at hfac
    rcases hfac with ⟨i, hi⟩
    have hm : 0 < u.length := length_pos_of_ne_nil hu
    rw [length_append, infSlice_add] at hi
    obtain ⟨h1, h2⟩ := append_inj hi (length_infSlice w i u.length)
    have h12 : infSlice w i u.length = infSlice w (i + u.length) u.length := h1.trans h2.symm
    refine hsq hm i fun j hj ↦ ?_
    have hget := congrArg (fun l ↦ l[j]?) h12
    simpa only [getElem?_infSlice, hj, ↓reduceIte, Option.some.injEq] using hget

end SquarefreeEquiv

/-! ### Thue's infinite ternary squarefree word -/

section ThueTernaryWord

/-- **Thue's infinite ternary word** `thueTernaryWord : ℕ → Fin 3`, assigning `0` when
`TauCeti.thueMorse n = TauCeti.thueMorse (n + 1)`, `2` when `TauCeti.thueMorse n = true` and
`TauCeti.thueMorse (n + 1) = false`, and `1` when `TauCeti.thueMorse n = false` and
`TauCeti.thueMorse (n + 1) = true`. -/
@[expose] public def thueTernaryWord (n : ℕ) : Fin 3 :=
  if TauCeti.thueMorse n = TauCeti.thueMorse (n + 1) then 0
  else if TauCeti.thueMorse n then 2 else 1

/-- Explicit conditional formula for `thueTernaryWord`. -/
public theorem thueTernaryWord_def (n : ℕ) :
    thueTernaryWord n =
      if TauCeti.thueMorse n = TauCeti.thueMorse (n + 1) then 0
      else if TauCeti.thueMorse n then 2 else 1 :=
  rfl

/-- At `n = 0`, `thueTernaryWord 0 = 1`. -/
@[simp, grind =]
public theorem thueTernaryWord_zero : thueTernaryWord 0 = 1 := by
  rw [thueTernaryWord_def, TauCeti.thueMorse_zero, TauCeti.thueMorse_one]
  decide

/-- At `n = 1`, `thueTernaryWord 1 = 0`. -/
@[simp, grind =]
public theorem thueTernaryWord_one : thueTernaryWord 1 = 0 := by
  have h2 : TauCeti.thueMorse 2 = true := by
    rw [show (2 : ℕ) = 2 * 1 from rfl, TauCeti.thueMorse_two_mul, TauCeti.thueMorse_one]
  rw [thueTernaryWord_def, TauCeti.thueMorse_one, h2]
  decide

/-- At `n = 2`, `thueTernaryWord 2 = 2`. -/
@[simp, grind =]
public theorem thueTernaryWord_two : thueTernaryWord 2 = 2 := by
  have h2 : TauCeti.thueMorse 2 = true := by
    rw [show (2 : ℕ) = 2 * 1 from rfl, TauCeti.thueMorse_two_mul, TauCeti.thueMorse_one]
  have h3 : TauCeti.thueMorse 3 = false := by
    rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, TauCeti.thueMorse_two_mul_add_one,
      TauCeti.thueMorse_one]
    rfl
  rw [thueTernaryWord_def, h2, h3]
  decide

/-- At `n = 3`, `thueTernaryWord 3 = 1`. -/
@[simp, grind =]
public theorem thueTernaryWord_three : thueTernaryWord 3 = 1 := by
  have h3 : TauCeti.thueMorse 3 = false := by
    rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, TauCeti.thueMorse_two_mul_add_one,
      TauCeti.thueMorse_one]
    rfl
  have h4 : TauCeti.thueMorse 4 = true := by
    simpa only [show (2 ^ 2 : ℕ) = 4 by decide] using TauCeti.thueMorse_two_pow 2
  rw [thueTernaryWord_def, h3, h4]
  decide

/-- At every index congruent to `1` modulo `4`, `thueTernaryWord (4 * n + 1) = 0`. -/
public theorem thueTernaryWord_four_mul_add_one (n : ℕ) : thueTernaryWord (4 * n + 1) = 0 := by
  have h1 : TauCeti.thueMorse (4 * n + 1) = !TauCeti.thueMorse n := by
    rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega, TauCeti.thueMorse_two_mul_add_one,
      TauCeti.thueMorse_two_mul]
  have h2 : TauCeti.thueMorse (4 * n + 1 + 1) = !TauCeti.thueMorse n := by
    rw [show 4 * n + 1 + 1 = 2 * (2 * n + 1) by omega, TauCeti.thueMorse_two_mul,
      TauCeti.thueMorse_two_mul_add_one]
  rw [thueTernaryWord_def, h1, h2]
  simp only [↓reduceIte]

private lemma thueMorse_succ_eq_iff_of_thueTernaryWord_eq {k k' : ℕ}
    (h : thueTernaryWord k = thueTernaryWord k') :
    TauCeti.thueMorse (k + 1) = TauCeti.thueMorse (k' + 1) ↔
      TauCeti.thueMorse k = TauCeti.thueMorse k' := by
  rw [thueTernaryWord_def, thueTernaryWord_def] at h
  revert h
  cases TauCeti.thueMorse k <;> cases TauCeti.thueMorse (k + 1) <;>
    cases TauCeti.thueMorse k' <;> cases TauCeti.thueMorse (k' + 1) <;> decide

private lemma thueMorse_eq_of_thueTernaryWord_eq_of_ne_zero {k k' : ℕ}
    (h : thueTernaryWord k = thueTernaryWord k') (hne : thueTernaryWord k ≠ 0) :
    TauCeti.thueMorse k = TauCeti.thueMorse k' := by
  rw [thueTernaryWord_def, thueTernaryWord_def] at h
  rw [thueTernaryWord_def] at hne
  revert h hne
  cases TauCeti.thueMorse k <;> cases TauCeti.thueMorse (k + 1) <;>
    cases TauCeti.thueMorse k' <;> cases TauCeti.thueMorse (k' + 1) <;> decide

/-- Adjacent letters of `thueTernaryWord` are always distinct. -/
public theorem thueTernaryWord_ne_succ (n : ℕ) :
    thueTernaryWord n ≠ thueTernaryWord (n + 1) := by
  intro heq
  have h3 := PaperLib.ThueMorse.not_thueMorse_three_consec n
  rw [thueTernaryWord_def, thueTernaryWord_def, show n + 1 + 1 = n + 2 by omega] at heq
  revert heq h3
  cases TauCeti.thueMorse n <;> cases TauCeti.thueMorse (n + 1) <;>
    cases TauCeti.thueMorse (n + 2) <;> decide

/-- **Thue's ternary squarefree theorem (indexed form)**: for every positive half-length `m > 0`
and starting index `i`, `thueTernaryWord` never repeats a block of length `m` at adjacent positions
`i` and `i + m`. -/
public theorem not_thueTernaryWord_square {m : ℕ} (hm : 0 < m) (i : ℕ) :
    ¬ ∀ j < m, thueTernaryWord (i + j) = thueTernaryWord (i + m + j) := by
  intro hsq
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · have h0 := hsq 0 (by omega)
    simp only [Nat.add_zero] at h0
    exact thueTernaryWord_ne_succ i h0
  · have ht0 : TauCeti.thueMorse i = TauCeti.thueMorse (i + m) := by
      have h0 : thueTernaryWord i = thueTernaryWord (i + m) := by
        simpa only [Nat.add_zero] using hsq 0 hm
      by_cases hz : thueTernaryWord i = 0
      · have hne1 : thueTernaryWord (i + 1) ≠ 0 := by
          intro hz1
          exact thueTernaryWord_ne_succ i (hz.trans hz1.symm)
        have ht1 : TauCeti.thueMorse (i + 1) = TauCeti.thueMorse (i + m + 1) :=
          thueMorse_eq_of_thueTernaryWord_eq_of_ne_zero (hsq 1 hm2) hne1
        exact (thueMorse_succ_eq_iff_of_thueTernaryWord_eq h0).mp ht1
      · exact thueMorse_eq_of_thueTernaryWord_eq_of_ne_zero h0 hz
    refine PaperLib.ThueMorse.not_thueMorse_overlap hm i ?_
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [Nat.add_zero] using ht0
    | succ j ih =>
      intro hj
      have hj_lt : j < m := Nat.lt_of_succ_le hj
      have hstep :=
        (thueMorse_succ_eq_iff_of_thueTernaryWord_eq (hsq j hj_lt)).mpr (ih hj_lt.le)
      simpa only [Nat.add_assoc] using hstep

/-- **Thue's ternary squarefree theorem (factor form)**: no nonempty square `u ++ u` occurs as a
factor of `thueTernaryWord`. -/
public theorem not_isFactorOfInf_append_self_thueTernaryWord {u : List (Fin 3)} (hu : u ≠ []) :
    ¬ IsFactorOfInf (u ++ u) thueTernaryWord :=
  (forall_not_isFactorOfInf_append_self_iff.mpr fun hm i ↦ not_thueTernaryWord_square hm i) u hu

end ThueTernaryWord

/-! ### Bit-modulated quaternary lift and `18`-uniform comma-free continuum family -/

section ContinuumEmbedding

/-- Auxiliary projection `Fin 4 → Fin 3` collapsing `0` and `1` to `0`, `2` to `1`, and `3` to
`2`. -/
private def proj4to3 : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2

/-- For a bit stream `β : ℕ → Bool`, `modulatedQuaternaryWord β : ℕ → Fin 4` splits the positions
`n ≡ 1 (mod 4)` into `1` or `0` according to `β (n / 4)` and lifts `0, 1, 2` of
`thueTernaryWord n` to `0, 2, 3` elsewhere. -/
@[expose] public def modulatedQuaternaryWord (β : ℕ → Bool) (n : ℕ) : Fin 4 :=
  if n % 4 = 1 then (if β (n / 4) then 1 else 0)
  else match thueTernaryWord n with
    | 0 => 0
    | 1 => 2
    | 2 => 3

/-- Explicit definition of `modulatedQuaternaryWord`. -/
public theorem modulatedQuaternaryWord_def (β : ℕ → Bool) (n : ℕ) :
    modulatedQuaternaryWord β n =
      if n % 4 = 1 then (if β (n / 4) then 1 else 0)
      else match thueTernaryWord n with
        | 0 => 0
        | 1 => 2
        | 2 => 3 :=
  rfl

/-- Reading `modulatedQuaternaryWord β` at `4 * k + 1` yields `1` if `β k = true` and `0` if
`β k = false`. -/
@[simp, grind =]
public theorem modulatedQuaternaryWord_four_mul_add_one (β : ℕ → Bool) (k : ℕ) :
    modulatedQuaternaryWord β (4 * k + 1) = if β k then 1 else 0 := by
  have hmod : (4 * k + 1) % 4 = 1 := by omega
  have hdiv : (4 * k + 1) / 4 = k := by omega
  simp only [modulatedQuaternaryWord_def, hmod, ↓reduceIte, hdiv]

/-- The map `β ↦ modulatedQuaternaryWord β` is injective on `ℕ → Bool`. -/
public theorem modulatedQuaternaryWord_injective :
    Function.Injective modulatedQuaternaryWord := by
  intro β₁ β₂ h
  funext k
  have hk := congrFun h (4 * k + 1)
  simp only [modulatedQuaternaryWord_four_mul_add_one] at hk
  cases h1 : β₁ k <;> cases h2 : β₂ k <;> simp_all

private lemma proj4to3_modulatedQuaternaryWord (β : ℕ → Bool) (n : ℕ) :
    proj4to3 (modulatedQuaternaryWord β n) = thueTernaryWord n := by
  rw [modulatedQuaternaryWord_def]
  by_cases hmod : n % 4 = 1
  · simp only [hmod, ↓reduceIte]
    have hn : n = 4 * (n / 4) + 1 := by omega
    conv_rhs => rw [hn, thueTernaryWord_four_mul_add_one]
    cases β (n / 4) <;> rfl
  · simp only [hmod, ↓reduceIte]
    have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hfin3 (thueTernaryWord n) with hx | hx | hx <;> rw [hx] <;> rfl

private lemma proj4to3_modulatedQuaternaryWord_ne_succ (β : ℕ → Bool) (n : ℕ) :
    proj4to3 (modulatedQuaternaryWord β n) ≠ proj4to3 (modulatedQuaternaryWord β (n + 1)) := by
  rw [proj4to3_modulatedQuaternaryWord, proj4to3_modulatedQuaternaryWord]
  exact thueTernaryWord_ne_succ n

/-- The `18`-uniform comma-free squarefree morphism blocks `Fin 4 → List (Fin 3)` lifting
quaternary sequences whose `proj4to3`-projections have distinct adjacent letters to squarefree
ternary words. -/
@[expose] public def ternaryLiftBlock : Fin 4 → List (Fin 3)
  | 0 => [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0]
  | 1 => [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
  | 2 => [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1]
  | 3 => [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2]

/-- Explicit case formula for `ternaryLiftBlock`. -/
public theorem ternaryLiftBlock_def (a : Fin 4) :
    ternaryLiftBlock a = match a with
      | 0 => [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0]
      | 1 => [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
      | 2 => [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1]
      | 3 => [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2] :=
  rfl

/-- Evaluation of `ternaryLiftBlock` at `0 : Fin 4`. -/
@[simp, grind =]
public theorem ternaryLiftBlock_zero :
    ternaryLiftBlock 0 = [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0] :=
  rfl

/-- Evaluation of `ternaryLiftBlock` at `1 : Fin 4`. -/
@[simp, grind =]
public theorem ternaryLiftBlock_one :
    ternaryLiftBlock 1 = [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0] :=
  rfl

/-- Evaluation of `ternaryLiftBlock` at `2 : Fin 4`. -/
@[simp, grind =]
public theorem ternaryLiftBlock_two :
    ternaryLiftBlock 2 = [1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1] :=
  rfl

/-- Evaluation of `ternaryLiftBlock` at `3 : Fin 4`. -/
@[simp, grind =]
public theorem ternaryLiftBlock_three :
    ternaryLiftBlock 3 = [2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2] :=
  rfl

/-- Every block `ternaryLiftBlock a` has length `18`. -/
@[simp, grind =]
public theorem length_ternaryLiftBlock (a : Fin 4) : (ternaryLiftBlock a).length = 18 := by
  revert a
  decide

/-- The block map `ternaryLiftBlock : Fin 4 → List (Fin 3)` is injective. -/
public theorem ternaryLiftBlock_injective : Function.Injective ternaryLiftBlock := by
  intro a b h
  revert a b h
  decide

private lemma getElem_ternaryLiftBlock_seventeen (c : Fin 4) :
    (ternaryLiftBlock c)[17]'(by rw [length_ternaryLiftBlock]; decide) = proj4to3 c := by
  revert c
  decide

/-- The continuum family `ternaryContinuumWord : (ℕ → Bool) → ℕ → Fin 3` obtained by applying the
`18`-uniform block substitution `ternaryLiftBlock` to `modulatedQuaternaryWord β`. -/
def ternaryContinuumWord (β : ℕ → Bool) (n : ℕ) : Fin 3 :=
  (ternaryLiftBlock (modulatedQuaternaryWord β (n / 18)))[n % 18]'(by
    rw [length_ternaryLiftBlock]
    exact Nat.mod_lt n (by decide))

/-- Explicit block-indexing formula for `ternaryContinuumWord`. -/
theorem ternaryContinuumWord_def (β : ℕ → Bool) (n : ℕ) :
    ternaryContinuumWord β n =
      (ternaryLiftBlock (modulatedQuaternaryWord β (n / 18)))[n % 18]'(by
        rw [length_ternaryLiftBlock]
        exact Nat.mod_lt n (by decide)) :=
  rfl

/-- Evaluating `ternaryContinuumWord β` at `18 * p + d` (`d < 18`) reads index `d` of the `p`-th
block `ternaryLiftBlock (modulatedQuaternaryWord β p)`. -/
@[simp, grind =]
theorem ternaryContinuumWord_eighteen_mul_add (β : ℕ → Bool) (p : ℕ) {d : ℕ} (hd : d < 18) :
    ternaryContinuumWord β (18 * p + d) =
      (ternaryLiftBlock (modulatedQuaternaryWord β p))[d]'(by
        rw [length_ternaryLiftBlock]; exact hd) := by
  have hdiv : (18 * p + d) / 18 = p := by omega
  have hmod : (18 * p + d) % 18 = d := by omega
  simp only [ternaryContinuumWord_def, hdiv, hmod]

/-- The continuum word map `ternaryContinuumWord : (ℕ → Bool) → ℕ → Fin 3` is injective. -/
theorem ternaryContinuumWord_injective : Function.Injective ternaryContinuumWord := by
  intro β₁ β₂ h
  refine modulatedQuaternaryWord_injective (funext fun p ↦ ternaryLiftBlock_injective ?_)
  refine ext_getElem (by simp only [length_ternaryLiftBlock]) fun d hd1 hd2 ↦ ?_
  have hd : d < 18 := by simpa only [length_ternaryLiftBlock] using hd1
  have hstep := congrFun h (18 * p + d)
  simpa only [ternaryContinuumWord_eighteen_mul_add _ p hd] using hstep

private lemma getElem_two_blocks (β : ℕ → Bool) (p : ℕ) {k : ℕ} (hk : k < 36) :
    (ternaryLiftBlock (modulatedQuaternaryWord β p) ++
      ternaryLiftBlock (modulatedQuaternaryWord β (p + 1)))[k]'(by
        simp only [length_append, length_ternaryLiftBlock]; omega) =
      ternaryContinuumWord β (18 * p + k) := by
  by_cases hk18 : k < 18
  · rw [getElem_append_left (by simp only [length_ternaryLiftBlock]; exact hk18),
      ternaryContinuumWord_eighteen_mul_add β p hk18]
  · have hge : (ternaryLiftBlock (modulatedQuaternaryWord β p)).length ≤ k := by
      rw [length_ternaryLiftBlock]; omega
    have hsub : k - 18 < 18 := by omega
    rw [getElem_append_right hge]
    simp only [length_ternaryLiftBlock]
    rw [show 18 * p + k = 18 * (p + 1) + (k - 18) by omega,
      ternaryContinuumWord_eighteen_mul_add β (p + 1) hsub]

private lemma getElem_three_blocks (β : ℕ → Bool) (p : ℕ) {k : ℕ} (hk : k < 54) :
    ((ternaryLiftBlock (modulatedQuaternaryWord β p) ++
      ternaryLiftBlock (modulatedQuaternaryWord β (p + 1))) ++
      ternaryLiftBlock (modulatedQuaternaryWord β (p + 2)))[k]'(by
        simp only [length_append, length_ternaryLiftBlock]; omega) =
      ternaryContinuumWord β (18 * p + k) := by
  by_cases hk36 : k < 36
  · rw [getElem_append_left (by simp only [length_append, length_ternaryLiftBlock]; exact hk36),
      getElem_two_blocks β p hk36]
  · have hge : (ternaryLiftBlock (modulatedQuaternaryWord β p) ++
        ternaryLiftBlock (modulatedQuaternaryWord β (p + 1))).length ≤ k := by
      simp only [length_append, length_ternaryLiftBlock]; omega
    have hsub : k - 36 < 18 := by omega
    rw [getElem_append_right hge]
    simp only [length_append, length_ternaryLiftBlock]
    rw [show 18 * p + k = 18 * (p + 2) + (k - 36) by omega,
      ternaryContinuumWord_eighteen_mul_add β (p + 2) hsub]

/-- Boolean check that `L` contains no square of half-length `1 ≤ m ≤ 13` starting at any offset
`r < 18`. -/
private def isSquarefreeUpTo13 (L : List (Fin 3)) : Bool :=
  let N := L.map Fin.val
  (range 13).all fun m0 ↦
    let m := m0 + 1
    (range 18).all fun r ↦
      (N.drop r).take m != (N.drop (r + m)).take m

private lemma isSquarefreeUpTo13_three_blocks :
    ∀ t : Fin 4 × Fin 4 × Fin 4,
      proj4to3 t.1 ≠ proj4to3 t.2.1 →
      proj4to3 t.2.1 ≠ proj4to3 t.2.2 →
      isSquarefreeUpTo13
        ((ternaryLiftBlock t.1 ++ ternaryLiftBlock t.2.1) ++ ternaryLiftBlock t.2.2) = true := by
  decide

/-- Boolean check that matching length-`14` slices inside two-block concatenations force equal
offsets modulo `18`. -/
private def syncCheck14 (a₁ b₁ a₂ b₂ : Fin 4) : Bool :=
  let W₁ := (ternaryLiftBlock a₁ ++ ternaryLiftBlock b₁).map Fin.val
  let W₂ := (ternaryLiftBlock a₂ ++ ternaryLiftBlock b₂).map Fin.val
  (range 18).all fun r₁ ↦
    let S₁ := (W₁.drop r₁).take 14
    (range 18).all fun r₂ ↦
      r₁ == r₂ || S₁ != (W₂.drop r₂).take 14

private lemma syncCheck14_triple (a₁ : Fin 4) :
    ∀ t : Fin 4 × Fin 4 × Fin 4,
      proj4to3 a₁ ≠ proj4to3 t.1 →
      proj4to3 t.2.1 ≠ proj4to3 t.2.2 →
      syncCheck14 a₁ t.1 t.2.1 t.2.2 = true := by
  have ha4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases ha4 a₁ with rfl | rfl | rfl | rfl <;> decide

/-- **Squarefreeness of the continuum family (indexed form)**: for every bit stream `β : ℕ → Bool`,
positive half-length `m > 0`, and starting index `i`, `ternaryContinuumWord β` never repeats a
block of length `m` at adjacent positions `i` and `i + m`. -/
theorem not_ternaryContinuumWord_square (β : ℕ → Bool) {m : ℕ} (hm : 0 < m) (i : ℕ) :
    ¬ ∀ j < m, ternaryContinuumWord β (i + j) = ternaryContinuumWord β (i + m + j) := by
  intro hsq
  by_cases hm13 : m ≤ 13
  · let p := i / 18
    let r := i % 18
    have hr : r < 18 := Nat.mod_lt i (by decide)
    have hi : 18 * p + r = i := Nat.div_add_mod i 18
    let T := (ternaryLiftBlock (modulatedQuaternaryWord β p) ++
      ternaryLiftBlock (modulatedQuaternaryWord β (p + 1))) ++
      ternaryLiftBlock (modulatedQuaternaryWord β (p + 2))
    have hT_len : T.length = 54 := by simp only [T, length_append, length_ternaryLiftBlock]
    have hchk : isSquarefreeUpTo13 T = true :=
      isSquarefreeUpTo13_three_blocks
        (modulatedQuaternaryWord β p, modulatedQuaternaryWord β (p + 1),
          modulatedQuaternaryWord β (p + 2))
        (proj4to3_modulatedQuaternaryWord_ne_succ β p)
        (proj4to3_modulatedQuaternaryWord_ne_succ β (p + 1))
    rw [isSquarefreeUpTo13, all_eq_true] at hchk
    have hm_mem : m - 1 ∈ range 13 := mem_range.mpr (by omega)
    have hchk_m := hchk (m - 1) hm_mem
    rw [show m - 1 + 1 = m by omega, all_eq_true] at hchk_m
    have hchk_r := hchk_m r (mem_range.mpr hr)
    rw [bne_iff_ne, ← map_drop, ← map_take, ← map_drop, ← map_take] at hchk_r
    refine hchk_r (congrArg (map Fin.val) (ext_getElem ?_ fun j hj1 hj2 ↦ ?_))
    · simp only [length_take, length_drop, hT_len]
      omega
    · have hj : j < m := by
        simp only [length_take, length_drop, hT_len] at hj1
        omega
      simp only [getElem_take, getElem_drop]
      have h1 : T[r + j]'(by rw [hT_len]; omega) = ternaryContinuumWord β (i + j) := by
        rw [getElem_three_blocks β p (by omega), show 18 * p + (r + j) = i + j by omega]
      have h2 : T[r + m + j]'(by rw [hT_len]; omega) = ternaryContinuumWord β (i + m + j) := by
        rw [getElem_three_blocks β p (by omega), show 18 * p + (r + m + j) = i + m + j by omega]
      exact h1.trans ((hsq j hj).trans h2.symm)
  · have hm14 : 14 ≤ m := by omega
    let p₁ := i / 18
    let r₁ := i % 18
    let p₂ := (i + m) / 18
    let r₂ := (i + m) % 18
    have hr₁ : r₁ < 18 := Nat.mod_lt i (by decide)
    have hr₂ : r₂ < 18 := Nat.mod_lt (i + m) (by decide)
    have hi₁ : 18 * p₁ + r₁ = i := Nat.div_add_mod i 18
    have hi₂ : 18 * p₂ + r₂ = i + m := Nat.div_add_mod (i + m) 18
    let W₁ := ternaryLiftBlock (modulatedQuaternaryWord β p₁) ++
      ternaryLiftBlock (modulatedQuaternaryWord β (p₁ + 1))
    let W₂ := ternaryLiftBlock (modulatedQuaternaryWord β p₂) ++
      ternaryLiftBlock (modulatedQuaternaryWord β (p₂ + 1))
    have hW₁_len : W₁.length = 36 := by simp only [W₁, length_append, length_ternaryLiftBlock]
    have hW₂_len : W₂.length = 36 := by simp only [W₂, length_append, length_ternaryLiftBlock]
    have hslice14 : (W₁.drop r₁).take 14 = (W₂.drop r₂).take 14 := by
      refine ext_getElem (by simp only [length_take, length_drop, hW₁_len, hW₂_len]; omega)
        fun j hj1 hj2 ↦ ?_
      have hj14 : j < 14 := by
        simp only [length_take, length_drop, hW₁_len] at hj1
        omega
      simp only [getElem_take, getElem_drop]
      have h1 : W₁[r₁ + j]'(by rw [hW₁_len]; omega) = ternaryContinuumWord β (i + j) := by
        rw [getElem_two_blocks β p₁ (by omega), show 18 * p₁ + (r₁ + j) = i + j by omega]
      have h2 : W₂[r₂ + j]'(by rw [hW₂_len]; omega) = ternaryContinuumWord β (i + m + j) := by
        rw [getElem_two_blocks β p₂ (by omega), show 18 * p₂ + (r₂ + j) = i + m + j by omega]
      exact h1.trans ((hsq j (by omega)).trans h2.symm)
    have hsync := syncCheck14_triple (modulatedQuaternaryWord β p₁)
      (modulatedQuaternaryWord β (p₁ + 1), modulatedQuaternaryWord β p₂,
        modulatedQuaternaryWord β (p₂ + 1))
      (proj4to3_modulatedQuaternaryWord_ne_succ β p₁)
      (proj4to3_modulatedQuaternaryWord_ne_succ β p₂)
    rw [syncCheck14, all_eq_true] at hsync
    have hsync₁ := hsync r₁ (mem_range.mpr hr₁)
    rw [all_eq_true] at hsync₁
    have hsync₂ := hsync₁ r₂ (mem_range.mpr hr₂)
    have hmap14 : ((W₁.map Fin.val).drop r₁).take 14 = ((W₂.map Fin.val).drop r₂).take 14 := by
      simpa only [← map_drop, ← map_take] using congrArg (map Fin.val) hslice14
    rw [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hsync₂
    have hr_eq : r₁ = r₂ := hsync₂.resolve_right fun hne ↦ hne hmap14
    have hm_mod : m % 18 = 0 := by omega
    let q := m / 18
    have hmq : m = 18 * q := by omega
    have hq_pos : 0 < q := by omega
    refine not_thueTernaryWord_square hq_pos p₁ fun t ht ↦ ?_
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp only [Nat.add_zero]
      have hj_lt : 17 - r₁ < m := by omega
      have hstep := hsq (17 - r₁) hj_lt
      have hidx₁ : i + (17 - r₁) = 18 * p₁ + 17 := by omega
      have hidx₂ : i + m + (17 - r₁) = 18 * (p₁ + q) + 17 := by omega
      rw [hidx₁, hidx₂,
        ternaryContinuumWord_eighteen_mul_add β p₁ (by decide : 17 < 18),
        ternaryContinuumWord_eighteen_mul_add β (p₁ + q) (by decide : 17 < 18),
        getElem_ternaryLiftBlock_seventeen, getElem_ternaryLiftBlock_seventeen,
        proj4to3_modulatedQuaternaryWord, proj4to3_modulatedQuaternaryWord] at hstep
      exact hstep
    · have hblk : ternaryLiftBlock (modulatedQuaternaryWord β (p₁ + t)) =
          ternaryLiftBlock (modulatedQuaternaryWord β (p₁ + q + t)) := by
        refine ext_getElem (by simp only [length_ternaryLiftBlock]) fun d hd1 hd2 ↦ ?_
        have hd : d < 18 := by simpa only [length_ternaryLiftBlock] using hd1
        have hj_lt : 18 * t - r₁ + d < m := by omega
        have hstep := hsq (18 * t - r₁ + d) hj_lt
        have hidx₁ : i + (18 * t - r₁ + d) = 18 * (p₁ + t) + d := by omega
        have hidx₂ : i + m + (18 * t - r₁ + d) = 18 * (p₁ + q + t) + d := by omega
        rw [hidx₁, hidx₂,
          ternaryContinuumWord_eighteen_mul_add β (p₁ + t) hd,
          ternaryContinuumWord_eighteen_mul_add β (p₁ + q + t) hd] at hstep
        exact hstep
      have hw_eq := ternaryLiftBlock_injective hblk
      rw [← proj4to3_modulatedQuaternaryWord β (p₁ + t),
        ← proj4to3_modulatedQuaternaryWord β (p₁ + q + t), hw_eq]

/-- **Squarefreeness of the continuum family (factor form)**: for every bit stream `β : ℕ → Bool`,
no nonempty square `u ++ u` occurs as a factor of `ternaryContinuumWord β`. -/
theorem not_isFactorOfInf_append_self_ternaryContinuumWord (β : ℕ → Bool) {u : List (Fin 3)}
    (hu : u ≠ []) : ¬ IsFactorOfInf (u ++ u) (ternaryContinuumWord β) :=
  (forall_not_isFactorOfInf_append_self_iff.mpr
    fun hm i ↦ not_ternaryContinuumWord_square β hm i) u hu

end ContinuumEmbedding

/-! ### The Bean–Ehrenfeucht–McNulty uncountability theorem -/

section BeanEhrenfeuchtMcNulty

/-- **Bean–Ehrenfeucht–McNulty theorem**: the set of right-infinite words over `Fin 3` avoiding all
nonempty square factors `u ++ u` is uncountable. -/
theorem not_countable_ternary_squarefree_factors :
    ¬ ({z : ℕ → Fin 3 | ∀ u : List (Fin 3), u ≠ [] → ¬ IsFactorOfInf (u ++ u) z}).Countable := by
  classical
  intro hc
  rw [Set.countable_iff_exists_injOn] at hc
  obtain ⟨f, hf⟩ := hc
  let g : Set ℕ → ℕ → Fin 3 := fun A ↦ ternaryContinuumWord (fun k ↦ decide (k ∈ A))
  have hg_mem : ∀ A : Set ℕ,
      g A ∈ {z : ℕ → Fin 3 | ∀ u : List (Fin 3), u ≠ [] → ¬ IsFactorOfInf (u ++ u) z} :=
    fun A _ hu ↦ not_isFactorOfInf_append_self_ternaryContinuumWord _ hu
  refine Function.cantor_injective (fun A : Set ℕ ↦ f (g A)) fun A B hAB ↦ ?_
  have hgAB : g A = g B := hf (hg_mem A) (hg_mem B) hAB
  have hdec := ternaryContinuumWord_injective hgAB
  ext k
  simpa only [decide_eq_decide] using congrFun hdec k

/-- Indexed-square formulation of the **Bean–Ehrenfeucht–McNulty theorem**: the set of
right-infinite words `z : ℕ → Fin 3` without adjacent equal blocks of positive half-length `m > 0`
is uncountable. -/
theorem not_countable_ternary_squarefree_indexed :
    ¬ ({z : ℕ → Fin 3 |
        ∀ m : ℕ, 0 < m → ∀ i : ℕ, ¬ ∀ j < m, z (i + j) = z (i + m + j)}).Countable := by
  have heq :
      {z : ℕ → Fin 3 | ∀ u : List (Fin 3), u ≠ [] → ¬ IsFactorOfInf (u ++ u) z} =
        {z : ℕ → Fin 3 |
          ∀ m : ℕ, 0 < m → ∀ i : ℕ, ¬ ∀ j < m, z (i + j) = z (i + m + j)} :=
    Set.ext fun _ ↦ forall_not_isFactorOfInf_append_self_iff
  rw [← heq]
  exact not_countable_ternary_squarefree_factors

end BeanEhrenfeuchtMcNulty

end List
