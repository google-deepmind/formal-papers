module

public import PaperLib.Algebra.ContinuedFractions.ReducedMatrix
public import Mathlib.Algebra.ContinuedFractions.Computation.Basic

import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Canonical Regular Continued Fractions and the van der Poorten–Shallit Folding Lemma

Develops zero-quotient collapse identities, `GenContFract.IsRegularCF` with uniqueness and bridge
to `GenContFract.of` on `ℚ`, unit-interval continuant characterizations and complement/dual-parity
laws, the van der Poorten–Shallit folding lemma in continuant/matrix and rational `evalCF` forms,
and the foldable endpoint invariant `GenContFract.IsFoldableTail`.

## Main declarations

- **Zero-quotient collapse**: `GenContFract.simpStepMatrix_mul_zero_mul`,
  `GenContFract.continuantMatrix_append_zero_collapse`,
  `GenContFract.continuant_append_zero_collapse`, `GenContFract.evalCF_append_zero_collapse`,
  `GenContFract.evalCF_append_split_last`.
- **Canonical regular CFs & `GenContFract.of` bridge**: `GenContFract.IsRegularCF`,
  `GenContFract.isRegularCF_def`, `GenContFract.isRegularCF_singleton`,
  `GenContFract.not_isRegularCF_nil`, `GenContFract.isRegularCF_cons_iff`,
  `GenContFract.isRegularCF_regularCF`, `GenContFract.evalCF_regularCF`,
  `GenContFract.regularCF_unique`, `GenContFract.regularCF_eq_iff`, `GenContFract.regularCF_int`,
  `GenContFract.regularCF_tail_eq_nil_iff`, `GenContFract.regularCF_length_eq_one_iff`,
  `GenContFract.of_h_eq_regularCF_head`, `GenContFract.of_partDens_get?_eq_regularCF_tail`,
  `GenContFract.of_terminatedAt_iff_regularCF_tail_length_le`.
- **Unit-interval, dual-parity, and complement laws**: `GenContFract.regularCF_div_eq_zero_cons`,
  `GenContFract.regularCF_div_tail_ne_nil`, `GenContFract.continuant_regularCF_div_tail`,
  `GenContFract.continuant_regularCF_div`, `GenContFract.regularCF_continuant_div`,
  `GenContFract.regularCF_div_tail_length_eq_one_iff`, `GenContFract.regularCF_one_div`,
  `GenContFract.regularCF_sub_one_div`, `GenContFract.continuant_append_sub_one_one`,
  `GenContFract.length_dropLast_append_sub_one_one`,
  `GenContFract.pos_of_mem_dropLast_append_sub_one_one`,
  `GenContFract.continuant_dropLast_append_sub_one_one`,
  `GenContFract.continuant_zero_cons_dropLast_append_sub_one_one`,
  `GenContFract.evalCF_zero_cons_dropLast_append_sub_one_one`,
  `GenContFract.evalCF_zero_cons_add_one`, `GenContFract.regularCF_one_sub_evalCF`.
- **van der Poorten–Shallit folding lemma**: `GenContFract.continuantMatrix_folding_middle`,
  `GenContFract.continuant_folding_den`, `GenContFract.continuant_folding_num`,
  `GenContFract.isCoprime_folding_num_den`, `GenContFract.continuant_folding_den_one`,
  `GenContFract.continuant_folding_num_one`, `GenContFract.continuant_folding_alt_den`,
  `GenContFract.continuant_folding_alt_num`, `GenContFract.evalCF_folding_rat`,
  `GenContFract.evalCF_folding_rat_alt`.
- **Canonical folded expansions & foldable invariant**: `GenContFract.IsFoldableTail`,
  `GenContFract.isFoldableTail_def`, `GenContFract.not_isFoldableTail_nil`,
  `GenContFract.not_isFoldableTail_singleton`, `GenContFract.IsFoldableTail.mono`,
  `GenContFract.IsFoldableTail.ne_nil`, `GenContFract.IsFoldableTail.isRegularCF_zero_cons`,
  `GenContFract.regularCF_fold_one`, `GenContFract.regularCF_fold_of_two_le`,
  `GenContFract.exists_coprime_isFoldableTail_mul_sq`, `GenContFract.regularCF_singleton_fold_one`,
  `GenContFract.regularCF_singleton_fold_of_two_le`, `GenContFract.regularCF_two_fold_of_two_le`.
- **Witnesses**: `GenContFract.folding_two_ninths_witness`,
  `GenContFract.isFoldableTail_witness`, `GenContFract.evalCF_folding_zero_sharpness_witness`.

## References

* Nikita Shulga, *Radical bound for Zaremba's conjecture*, arXiv:2310.09801 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace GenContFract

/-! ### 1. Zero-Quotient Collapse -/

section ZeroCollapse

section Semiring

variable {R : Type*} [Semiring R]

/-- Collapsing a zero partial quotient in step-matrix products:
`S(x) * S(0) * S(y) = S(x + y)` over any semiring `R`. -/
theorem simpStepMatrix_mul_zero_mul (x y : R) :
    simpStepMatrix x * simpStepMatrix 0 * simpStepMatrix y = simpStepMatrix (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Zero-quotient collapse inside a continuant transfer matrix product over any semiring `R`. -/
theorem continuantMatrix_append_zero_collapse (p s : List R) (x y : R) :
    continuantMatrix (p ++ [x, 0, y] ++ s) = continuantMatrix (p ++ [x + y] ++ s) := by
  simp only [continuantMatrix_append, continuantMatrix_cons, continuantMatrix_nil, Matrix.mul_one,
    ← Matrix.mul_assoc, simpStepMatrix_mul_zero_mul]

/-- Zero-quotient collapse inside an Euler continuant over any semiring `R`. -/
theorem continuant_append_zero_collapse (p s : List R) (x y : R) :
    continuant (p ++ [x, 0, y] ++ s) = continuant (p ++ [x + y] ++ s) := by
  rw [← continuantMatrix_zero_zero, continuantMatrix_append_zero_collapse,
    continuantMatrix_zero_zero]

end Semiring

section DivisionRing

variable {K : Type*} [DivisionRing K]

private lemma evalCF_cons_of_ne_nil (a : K) {l : List K} (hl : l ≠ []) :
    evalCF (a :: l) = a + (evalCF l)⁻¹ := by
  cases l with | nil => exact absurd rfl hl | cons b rest => exact evalCF_cons_cons a b rest

/-- Unconditional zero-quotient collapse for `evalCF` over any division ring `K` (including
totalized `0⁻¹ = 0`). -/
theorem evalCF_append_zero_collapse (p s : List K) (x y : K) :
    evalCF (p ++ [x, 0, y] ++ s) = evalCF (p ++ [x + y] ++ s) := by
  induction p with
  | nil =>
    cases s with
    | nil => simp
    | cons z t =>
      simp only [List.nil_append, List.cons_append, evalCF_cons_cons, zero_add, inv_inv, add_assoc]
  | cons a p' ih =>
    simp only [List.cons_append]
    rw [evalCF_cons_of_ne_nil a (by simp), evalCF_cons_of_ne_nil a (by simp)]
    simp only [List.append_assoc] at ih ⊢; rw [ih]

/-- Splitting the terminal partial quotient `z` as `z - 1, 1` preserves `evalCF` over any
division ring `K`. -/
theorem evalCF_append_split_last (l : List K) (z : K) :
    evalCF (l ++ [z - 1, 1]) = evalCF (l ++ [z]) := by
  rw [← evalCF_append_singleton_evalCF l (l₂ := [z - 1, 1]) (by simp)]; simp

end DivisionRing

end ZeroCollapse

/-! ### 2. Canonical Regular Continued Fractions and `GenContFract.of` Bridge -/

section RegularCF

/-- Predicate characterizing canonical regular continued-fraction lists: `l` is nonempty, every
tail entry is strictly positive, and if `l.tail` is nonempty then its final entry is at least `2`.
-/
def IsRegularCF (l : List ℤ) : Prop :=
  l ≠ [] ∧ (∀ x ∈ l.tail, 0 < x) ∧ ∀ h : l.tail ≠ [], 2 ≤ l.tail.getLast h

/-- Defining characterization of `GenContFract.IsRegularCF`. -/
theorem isRegularCF_def (l : List ℤ) :
    IsRegularCF l ↔
      l ≠ [] ∧ (∀ x ∈ l.tail, 0 < x) ∧ ∀ h : l.tail ≠ [], 2 ≤ l.tail.getLast h :=
  Iff.rfl

/-- Every singleton integer list `[a]` is a canonical regular continued fraction. -/
theorem isRegularCF_singleton (a : ℤ) : IsRegularCF [a] := by simp [IsRegularCF]

/-- The empty list is not a canonical regular continued fraction. -/
@[simp] theorem not_isRegularCF_nil : ¬ IsRegularCF [] := by simp [IsRegularCF]

/-- Characterization of `IsRegularCF` on `a :: t`. -/
@[simp, grind =]
theorem isRegularCF_cons_iff {a : ℤ} {t : List ℤ} :
    IsRegularCF (a :: t) ↔ (∀ x ∈ t, 0 < x) ∧ ∀ h : t ≠ [], 2 ≤ t.getLast h := by
  simp [IsRegularCF]

private lemma rat_inv_sub_floor_den_lt {q : ℚ} (hq : q - (⌊q⌋ : ℚ) ≠ 0) :
    (q - (⌊q⌋ : ℚ))⁻¹.den < q.den := by
  set r : ℚ := q - (⌊q⌋ : ℚ)
  have hr_pos : 0 < r := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le q) (Ne.symm (sub_ne_zero.mp hq)))
  have hden_le : r.den ≤ q.den := Nat.le_of_dvd q.den_pos (by simp [r])
  have hlt_q : (r.num : ℚ) < (r.den : ℚ) :=
    (div_lt_one (Nat.cast_pos.mpr r.den_pos)).mp (by
      rw [Rat.num_div_den]; exact sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q))
  have hnum_lt : r.num < (r.den : ℤ) := Int.cast_lt (R := ℚ).mp (by simpa using hlt_q)
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hinv_den : r⁻¹.den = r.num.natAbs := Rat.den_inv_of_ne_zero hq
  omega

private lemma regularCF_spec_aux (q : ℚ) :
    IsRegularCF (regularCF q) ∧ evalCF ((regularCF q).map (Int.cast : ℤ → ℚ)) = q ∧
      (1 < q → 0 < (regularCF q).head (regularCF_ne_nil q) ∧
        ((regularCF q).tail = [] → 2 ≤ (regularCF q).head (regularCF_ne_nil q))) := by
  induction hn : q.den using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    by_cases hr : q - (⌊q⌋ : ℚ) = 0
    · have hrc : regularCF q = [⌊q⌋] := by rw [regularCF_def]; simp only [hr, ↓reduceIte]
      have hq : (⌊q⌋ : ℚ) = q := by linarith
      refine ⟨by rw [hrc]; exact isRegularCF_singleton ⌊q⌋, by simp [hrc, hq], fun hgt ↦ ?_⟩
      have h1 : (1 : ℤ) < ⌊q⌋ := by exact_mod_cast (show (1 : ℚ) < (⌊q⌋ : ℚ) by linarith)
      exact ⟨by simp [hrc]; omega, fun _ ↦ by simp [hrc]; omega⟩
    · have hrc : regularCF q = ⌊q⌋ :: regularCF (q - (⌊q⌋ : ℚ))⁻¹ := by
        rw [regularCF_def]; simp only [hr, ↓reduceIte]
      set r : ℚ := q - (⌊q⌋ : ℚ)
      have hr_pos : 0 < r :=
        sub_pos.mpr (lt_of_le_of_ne (Int.floor_le q) (Ne.symm (sub_ne_zero.mp hr)))
      have hinv_gt : 1 < r⁻¹ :=
        (one_lt_inv₀ hr_pos).mpr (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q))
      obtain ⟨hreg_r, heval_r, hhead_r⟩ := ih r⁻¹.den (hn ▸ rat_inv_sub_floor_den_lt hr) r⁻¹ rfl
      have hne_r := regularCF_ne_nil r⁻¹
      obtain ⟨hpos_r, hsing_r⟩ := hhead_r hinv_gt
      have hreg_q : IsRegularCF (regularCF q) := by
        rw [hrc, isRegularCF_cons_iff]
        cases htr : regularCF r⁻¹ with
        | nil => exact absurd htr hne_r
        | cons b u =>
          refine ⟨fun x hx ↦ ?_, fun _ ↦ ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hxu
            · simpa [htr] using hpos_r
            · exact hreg_r.2.1 x (by simpa [htr] using hxu)
          · cases u with
            | nil => simpa [htr] using hsing_r (by simp [htr])
            | cons c v =>
              have h22 := hreg_r.2.2; simp only [htr, List.tail_cons] at h22
              simpa using h22 (List.cons_ne_nil c v)
      have heval_q : evalCF ((regularCF q).map (Int.cast : ℤ → ℚ)) = q := by
        rw [hrc]
        cases htr : regularCF r⁻¹ with
        | nil => exact absurd htr hne_r
        | cons b u =>
          simp only [List.map_cons, evalCF_cons_cons]
          rw [← List.map_cons, ← htr, heval_r, inv_inv]; linarith
      refine ⟨hreg_q, heval_q, fun hq1 ↦ ?_⟩
      have hfl : (1 : ℤ) ≤ ⌊q⌋ := Int.le_floor.mpr (by exact_mod_cast hq1.le)
      exact ⟨by simp [hrc]; omega,
        fun ht ↦ by simp only [hrc, List.tail_cons] at ht; exact absurd ht hne_r⟩

/-- Every rational `regularCF q` satisfies `IsRegularCF`. -/
theorem isRegularCF_regularCF (q : ℚ) : IsRegularCF (regularCF q) := (regularCF_spec_aux q).1

/-- Evaluating `regularCF q` in `ℚ` recovers `q`. -/
@[simp]
theorem evalCF_regularCF (q : ℚ) : evalCF ((regularCF q).map (Int.cast : ℤ → ℚ)) = q :=
  (regularCF_spec_aux q).2.1

private def toOddCF (l : List ℤ) (hl : l ≠ []) : List ℤ :=
  if l.length % 2 = 1 then l else l.dropLast ++ [l.getLast hl - 1, 1]

private lemma toOddCF_spec {l : List ℤ} (hl : IsRegularCF l) :
    IsOddRegularCF (toOddCF l hl.1) ∧
      evalCF ((toOddCF l hl.1).map (Int.cast : ℤ → ℚ)) = evalCF (l.map (Int.cast : ℤ → ℚ)) := by
  by_cases hodd : l.length % 2 = 1
  · simp only [toOddCF, hodd, ↓reduceIte]
    refine ⟨⟨Nat.odd_iff.mpr hodd, fun i hi hi0 ↦ ?_⟩, trivial⟩
    cases l with
    | nil => exact absurd rfl hl.1
    | cons a t =>
      cases i with
      | zero => omega
      | succ j => exact hl.2.1 _ (List.getElem_mem (by simp at hi ⊢; omega))
  · simp only [toOddCF, hodd, ↓reduceIte]
    have hlen2 : 2 ≤ l.length := by have := List.length_pos_iff.mpr hl.1; omega
    have hlast2 : 2 ≤ l.getLast hl.1 := by
      cases l with
      | nil => exact absurd rfl hl.1
      | cons a t => cases t with | nil => simp at hlen2 | cons b u => simpa using hl.2.2 (by simp)
    refine ⟨⟨⟨l.length / 2, by simp [List.length_dropLast]; omega⟩, fun i hi hi0 ↦ ?_⟩, ?_⟩
    · by_cases hilt : i < l.dropLast.length
      · have hilt' : i < l.length := by rw [List.length_dropLast] at hilt; omega
        rw [List.getElem_append_left hilt, List.getElem_dropLast]
        cases l with
        | nil => exact absurd rfl hl.1
        | cons a t =>
          cases i with
          | zero => omega
          | succ j => exact hl.2.1 _ (List.getElem_mem (by simp at hilt' ⊢; omega))
      · rw [List.getElem_append_right (by omega)]
        have hhi : i < l.dropLast.length + 2 := by simpa using hi
        rcases (by omega : i - l.dropLast.length = 0 ∨ i - l.dropLast.length = 1) with h0 | h1
        · simp only [h0, List.getElem_cons_zero]; omega
        · simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]; omega
    · simp only [List.map_append, List.map_cons, List.map_nil, Int.cast_sub, Int.cast_one]
      rw [evalCF_append_split_last, ← List.map_singleton (f := (Int.cast : ℤ → ℚ)),
        ← List.map_append, List.dropLast_append_getLast hl.1]

private lemma eq_of_toOddCF_eq {l₁ l₂ : List ℤ} (h₁ : IsRegularCF l₁) (h₂ : IsRegularCF l₂)
    (heq : toOddCF l₁ h₁.1 = toOddCF l₂ h₂.1) : l₁ = l₂ := by
  have hnot : ∀ {u v : List ℤ} (hu : IsRegularCF u) (hv : IsRegularCF v),
      u.length % 2 = 1 → v.length % 2 ≠ 1 → toOddCF u hu.1 = toOddCF v hv.1 → False := by
    intro u v hu hv huo hvo huv
    simp only [toOddCF, huo, ↓reduceIte, hvo] at huv
    have hulen3 : 3 ≤ u.length := by
      have hvlen : 2 ≤ v.length := by have := List.length_pos_iff.mpr hv.1; omega
      have := congrArg List.length huv; simp [List.length_dropLast] at this; omega
    have hulast : 2 ≤ u.getLast hu.1 := by
      cases u with
      | nil => exact absurd rfl hu.1
      | cons a t => cases t with | nil => simp at hulen3 | cons b w => simpa using hu.2.2 (by simp)
    have hlast_eq := congrArg (·.getLast?) huv
    rw [List.getLast?_eq_some_getLast hu.1,
      List.getLast?_eq_some_getLast (by simp : v.dropLast ++ [v.getLast hv.1 - 1, 1] ≠ []),
      List.getLast_append_of_ne_nil _ (by simp)] at hlast_eq
    simp only [Option.some.injEq] at hlast_eq
    have h1 : ([v.getLast hv.1 - 1, 1] : List ℤ).getLast (by simp) = 1 := rfl
    omega
  by_cases h1 : l₁.length % 2 = 1 <;> by_cases h2 : l₂.length % 2 = 1
  · simpa [toOddCF, h1, h2] using heq
  · exact absurd heq (hnot h₁ h₂ h1 h2)
  · exact absurd heq.symm (hnot h₂ h₁ h2 h1)
  · simp only [toOddCF, h1, ↓reduceIte, h2] at heq
    have hlen : l₁.dropLast.length = l₂.dropLast.length := by
      have := congrArg List.length heq
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    obtain ⟨hdl, htail⟩ := List.append_inj heq hlen
    have hgl : l₁.getLast h₁.1 = l₂.getLast h₂.1 := by
      have h0 := congrArg List.head? htail; simp only [List.head?_cons, Option.some.injEq] at h0
      omega
    rw [← List.dropLast_append_getLast h₁.1, ← List.dropLast_append_getLast h₂.1, hdl, hgl]

/-- Uniqueness of canonical regular continued fraction expansions over `ℚ`. -/
theorem regularCF_unique {l₁ l₂ : List ℤ} (h₁ : IsRegularCF l₁) (h₂ : IsRegularCF l₂)
    (heq : evalCF (l₁.map (Int.cast : ℤ → ℚ)) = evalCF (l₂.map (Int.cast : ℤ → ℚ))) :
    l₁ = l₂ :=
  eq_of_toOddCF_eq h₁ h₂ <| oddRegularCF_unique (toOddCF_spec h₁).1 (toOddCF_spec h₂).1
    (by rw [(toOddCF_spec h₁).2, (toOddCF_spec h₂).2, heq])

/-- Characterization of `regularCF q = l` via `IsRegularCF` and rational `evalCF`. -/
theorem regularCF_eq_iff {q : ℚ} {l : List ℤ} :
    regularCF q = l ↔ IsRegularCF l ∧ evalCF (l.map (Int.cast : ℤ → ℚ)) = q :=
  ⟨fun h ↦ h ▸ ⟨isRegularCF_regularCF q, evalCF_regularCF q⟩,
    fun ⟨hl, he⟩ ↦ regularCF_unique (isRegularCF_regularCF q) hl (by rw [evalCF_regularCF, he])⟩

/-- Canonical regular continued fraction of an integer `n : ℤ`. -/
@[simp] theorem regularCF_int (n : ℤ) : regularCF (n : ℚ) = [n] :=
  regularCF_eq_iff.mpr ⟨isRegularCF_singleton n, by simp⟩

/-- `(regularCF q).tail = []` if and only if `q` is an integer (`(⌊q⌋ : ℚ) = q`). -/
theorem regularCF_tail_eq_nil_iff {q : ℚ} : (regularCF q).tail = [] ↔ (⌊q⌋ : ℚ) = q := by
  constructor
  · intro htail
    cases hrc : regularCF q with
    | nil => exact absurd hrc (regularCF_ne_nil q)
    | cons a t =>
      rw [hrc, List.tail_cons] at htail; subst htail
      have hq : (a : ℚ) = q := by simpa [hrc] using evalCF_regularCF q
      rw [← hq, Int.floor_intCast]
  · intro hq; rw [← hq, regularCF_int, List.tail_cons]

/-- `(regularCF q).length = 1` if and only if `q` is an integer (`(⌊q⌋ : ℚ) = q`). -/
theorem regularCF_length_eq_one_iff {q : ℚ} : (regularCF q).length = 1 ↔ (⌊q⌋ : ℚ) = q := by
  rw [← regularCF_tail_eq_nil_iff]
  cases hrc : regularCF q with | nil => exact absurd hrc (regularCF_ne_nil q) | cons a t => simp

/-- The head term of `GenContFract.of q` matches the head partial quotient of `regularCF q`. -/
theorem of_h_eq_regularCF_head (q : ℚ) :
    (GenContFract.of q).h = ((regularCF q).head (regularCF_ne_nil q) : ℚ) := by
  rw [of_h_eq_floor]; congr 1
  rw [← Option.some_inj, ← List.head?_eq_some_head (regularCF_ne_nil q), regularCF_def]
  split_ifs <;> rfl

/-- Exact correspondence between the partial denominators of `Mathlib`'s `GenContFract.of q` and the
tail of `regularCF q`. -/
theorem of_partDens_get?_eq_regularCF_tail (q : ℚ) (k : ℕ) :
    (GenContFract.of q).partDens.get? k = (regularCF q).tail[k]?.map (Int.cast : ℤ → ℚ) := by
  induction k generalizing q with
  | zero =>
    by_cases hr : q - (⌊q⌋ : ℚ) = 0
    · have hq : q = (⌊q⌋ : ℚ) := sub_eq_zero.mp hr
      rw [regularCF_def]
      simp only [hr, ↓reduceIte, List.tail_cons, List.getElem?_nil, Option.map_none]
      rw [hq, partDen_none_iff_s_none.mpr (by rw [of_s_of_int, Stream'.Seq.get?_nil])]
    · have hhead : (GenContFract.of q).partDens.get? 0 = some (⌊(Int.fract q)⁻¹⌋ : ℚ) :=
        partDen_eq_s_b (of_s_head hr)
      rw [hhead, regularCF_def]; simp only [hr, ↓reduceIte, List.tail_cons]
      have hhead_rcf : (regularCF (q - (⌊q⌋ : ℚ))⁻¹)[0]? = some ⌊(Int.fract q)⁻¹⌋ := by
        rw [regularCF_def]; split_ifs <;> rfl
      rw [hhead_rcf, Option.map_some]
  | succ k ih =>
    by_cases hr : q - (⌊q⌋ : ℚ) = 0
    · have hq : q = (⌊q⌋ : ℚ) := sub_eq_zero.mp hr
      rw [regularCF_def]
      simp only [hr, ↓reduceIte, List.tail_cons, List.getElem?_nil, Option.map_none]
      rw [hq, partDen_none_iff_s_none.mpr (by rw [of_s_of_int, Stream'.Seq.get?_nil])]
    · have hpart : (GenContFract.of q).partDens.get? (k + 1) =
          (GenContFract.of (Int.fract q)⁻¹).partDens.get? k := by
        rw [partDens, Stream'.Seq.map_get?, of_s_succ, ← Stream'.Seq.map_get?, ← partDens]
      rw [hpart, ih (Int.fract q)⁻¹, regularCF_def q]
      simp only [hr, ↓reduceIte, List.tail_cons]
      rw [show (q - (⌊q⌋ : ℚ))⁻¹ = (Int.fract q)⁻¹ from rfl]
      cases hrc : regularCF (Int.fract q)⁻¹ with
      | nil => exact absurd hrc (regularCF_ne_nil _)
      | cons a t => rfl

/-- Termination index of `GenContFract.of q` matches the length of `(regularCF q).tail`. -/
theorem of_terminatedAt_iff_regularCF_tail_length_le (q : ℚ) (k : ℕ) :
    (GenContFract.of q).TerminatedAt k ↔ (regularCF q).tail.length ≤ k := by
  rw [terminatedAt_iff_partDen_none, of_partDens_get?_eq_regularCF_tail,
    Option.map_eq_none_iff, List.getElem?_eq_none_iff]

end RegularCF

/-! ### 3. Reduced Rationals in `(0, 1)`, Dual-Parity Expansion, and Complement Law -/

section UnitInterval

private lemma div_pos_lt_one_floor {a q : ℕ} (ha : 1 ≤ a) (haq : a < q) :
    ⌊(a : ℚ) / q⌋ = 0 := by
  have ha0 : (0 : ℚ) < a := Nat.cast_pos.mpr (by omega)
  have hq0 : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
  exact Int.floor_eq_zero_iff.mpr
    ⟨(div_pos ha0 hq0).le, (div_lt_one hq0).mpr (by exact_mod_cast haq)⟩

/-- For `1 ≤ a < q`, `regularCF (a / q)` has leading partial quotient `0`. -/
theorem regularCF_div_eq_zero_cons {a q : ℕ} (ha : 1 ≤ a) (haq : a < q) :
    regularCF ((a : ℚ) / q) = 0 :: (regularCF ((a : ℚ) / q)).tail := by
  have hfl : ⌊(a : ℚ) / q⌋ = 0 := div_pos_lt_one_floor ha haq
  have ha0 : (0 : ℚ) < a := Nat.cast_pos.mpr (by omega)
  have hq0 : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
  have hne : (a : ℚ) / q - ((0 : ℤ) : ℚ) ≠ 0 := by
    rw [Int.cast_zero, sub_zero]; exact (div_pos ha0 hq0).ne'
  rw [regularCF_def, hfl]; simp only [hne, ↓reduceIte, List.tail_cons]

/-- For `1 ≤ a < q`, `(regularCF (a / q)).tail` is nonempty. -/
theorem regularCF_div_tail_ne_nil {a q : ℕ} (ha : 1 ≤ a) (haq : a < q) :
    (regularCF ((a : ℚ) / q)).tail ≠ [] := by
  intro hnil
  have hfl := (regularCF_tail_eq_nil_iff (q := (a : ℚ) / q)).mp hnil
  rw [div_pos_lt_one_floor ha haq, Int.cast_zero] at hfl
  have ha0 : (0 : ℚ) < a := Nat.cast_pos.mpr (by omega)
  have hq0 : (0 : ℚ) < q := Nat.cast_pos.mpr (by omega)
  linarith [div_pos ha0 hq0]

private lemma continuant_regularCF_div_pair {a q : ℕ} (ha : 1 ≤ a) (haq : a < q)
    (hcop : a.Coprime q) :
    continuant (regularCF ((a : ℚ) / q)) = (a : ℤ) ∧
      continuant ((regularCF ((a : ℚ) / q)).tail) = (q : ℤ) := by
  set t := (regularCF ((a : ℚ) / q)).tail
  have hcons : regularCF ((a : ℚ) / q) = 0 :: t := regularCF_div_eq_zero_cons ha haq
  have htne : t ≠ [] := regularCF_div_tail_ne_nil ha haq
  have hpos : ∀ x ∈ t, 0 < x := (isRegularCF_regularCF ((a : ℚ) / q)).2.1
  have hev : ((continuant (0 :: t) : ℤ) : ℚ) / ((continuant t : ℤ) : ℚ) = (a : ℚ) / q := by
    rw [← evalCF_map_intCast_eq_continuant_div 0 hpos, ← hcons, evalCF_regularCF]
  have hKt_pos : 0 < continuant t := continuant_pos (fun x hx ↦ hpos x hx)
  have hK0t_pos : 0 < continuant (0 :: t) := by
    cases hteq : t with
    | nil => exact absurd hteq htne
    | cons b u =>
      rw [continuant_cons_cons, zero_mul, zero_add]
      exact continuant_pos (fun x hx ↦ hpos x (hteq ▸ List.mem_cons_of_mem b hx))
  have hcross : continuant (0 :: t) * (q : ℤ) = (a : ℤ) * continuant t := by
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hKt0 : ((continuant t : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hKt_pos.ne'
    exact_mod_cast (div_eq_div_iff hKt0 hq0).mp hev
  obtain ⟨u, v, huv⟩ := isCoprime_continuant_cons (0 : ℤ) t
  obtain ⟨u', v', hu'v'⟩ := hcop.isCoprime
  have hdvd1 : continuant (0 :: t) ∣ (a : ℤ) := ⟨(a : ℤ) * u + v * (q : ℤ), by
    calc (a : ℤ) = (a : ℤ) * (u * continuant (0 :: t) + v * continuant t) := by rw [huv, mul_one]
      _ = (a : ℤ) * u * continuant (0 :: t) + v * (continuant (0 :: t) * (q : ℤ)) := by
          linear_combination -v * hcross
      _ = continuant (0 :: t) * ((a : ℤ) * u + v * (q : ℤ)) := by ring⟩
  have hdvd2 : (a : ℤ) ∣ continuant (0 :: t) := ⟨continuant (0 :: t) * u' + v' * continuant t, by
    calc continuant (0 :: t)
        = continuant (0 :: t) * (u' * (a : ℤ) + v' * (q : ℤ)) := by rw [hu'v', mul_one]
      _ = continuant (0 :: t) * u' * (a : ℤ) + v' * ((a : ℤ) * continuant t) := by
          linear_combination v' * hcross
      _ = (a : ℤ) * (continuant (0 :: t) * u' + v' * continuant t) := by ring⟩
  have ha_eq : continuant (0 :: t) = (a : ℤ) :=
    Int.dvd_antisymm hK0t_pos.le (Int.natCast_nonneg a) hdvd1 hdvd2
  exact ⟨hcons ▸ ha_eq, (mul_left_cancel₀ (Int.natCast_ne_zero.mpr (by omega))
    (ha_eq ▸ hcross)).symm⟩

/-- For coprime `1 ≤ a < q`, the continuant of `(regularCF (a / q)).tail` equals `q`. -/
theorem continuant_regularCF_div_tail {a q : ℕ} (ha : 1 ≤ a) (haq : a < q) (hcop : a.Coprime q) :
    continuant ((regularCF ((a : ℚ) / q)).tail) = (q : ℤ) :=
  (continuant_regularCF_div_pair ha haq hcop).2

/-- For coprime `1 ≤ a < q`, the continuant of `regularCF (a / q)` equals `a`. -/
theorem continuant_regularCF_div {a q : ℕ} (ha : 1 ≤ a) (haq : a < q) (hcop : a.Coprime q) :
    continuant (regularCF ((a : ℚ) / q)) = (a : ℤ) :=
  (continuant_regularCF_div_pair ha haq hcop).1

/-- For coprime `1 ≤ a < q`, `(regularCF (a / q)).tail` has length `1` if and only if `a = 1`. -/
theorem regularCF_div_tail_length_eq_one_iff {a q : ℕ} (ha : 1 ≤ a) (haq : a < q)
    (hcop : a.Coprime q) :
    (regularCF ((a : ℚ) / q)).tail.length = 1 ↔ a = 1 := by
  constructor
  · intro hlen
    cases ht : (regularCF ((a : ℚ) / q)).tail with
    | nil => simp [ht] at hlen
    | cons c u =>
      have hu : u = [] :=
        List.eq_nil_of_length_eq_zero (by rw [ht, List.length_cons] at hlen; omega)
      subst hu
      have hcont := continuant_regularCF_div ha haq hcop
      rw [regularCF_div_eq_zero_cons ha haq, ht, continuant_cons_cons, zero_mul, zero_add,
        continuant_nil] at hcont
      omega
  · rintro rfl
    have hreg : IsRegularCF [0, (q : ℤ)] := isRegularCF_cons_iff.mpr
      ⟨fun x hx ↦ by simp at hx; omega, fun _ ↦ by simpa using (by omega : (2 : ℤ) ≤ q)⟩
    have hev : evalCF (([0, (q : ℤ)] : List ℤ).map (Int.cast : ℤ → ℚ)) = ((1 : ℕ) : ℚ) / q := by
      simp [one_div]
    rw [regularCF_eq_iff.mpr ⟨hreg, hev⟩]; simp

/-- Converse continuant characterization for canonical regular continued fractions in `(0, 1)`. -/
theorem regularCF_continuant_div {l : List ℤ} (hl : l ≠ []) (hpos : ∀ x ∈ l, 0 < x)
    (hlast : 2 ≤ l.getLast hl) :
    let a := (continuant (0 :: l)).toNat
    let q := (continuant l).toNat
    (a : ℤ) = continuant (0 :: l) ∧ (q : ℤ) = continuant l ∧
      1 ≤ a ∧ a < q ∧ a.Coprime q ∧ regularCF ((a : ℚ) / q) = 0 :: l := by
  dsimp only
  have hK0_pos : 0 < continuant (0 :: l) := by
    cases l with
    | nil => exact absurd rfl hl
    | cons b u =>
      rw [continuant_cons_cons, zero_mul, zero_add]
      exact continuant_pos (fun x hx ↦ hpos x (List.mem_cons_of_mem b hx))
  have hKl_pos : 0 < continuant l := continuant_pos (fun x hx ↦ hpos x hx)
  have hK0_lt_Kl : continuant (0 :: l) < continuant l := by
    cases l with
    | nil => exact absurd rfl hl
    | cons b u =>
      rw [continuant_cons_cons, zero_mul, zero_add]
      cases u with
      | nil => simp only [continuant_nil, continuant_singleton]; simp at hlast; omega
      | cons c v =>
        exact continuant_lt_cons (hpos b List.mem_cons_self) (List.cons_ne_nil c v)
          (fun x hx ↦ hpos x (List.mem_cons_of_mem b hx))
  have ha_cast : ((continuant (0 :: l)).toNat : ℤ) = continuant (0 :: l) :=
    Int.toNat_of_nonneg hK0_pos.le
  have hq_cast : ((continuant l).toNat : ℤ) = continuant l := Int.toNat_of_nonneg hKl_pos.le
  have hcop : (continuant (0 :: l)).toNat.Coprime (continuant l).toNat :=
    Nat.isCoprime_iff_coprime.mp (by rw [ha_cast, hq_cast]; exact isCoprime_continuant_cons 0 l)
  have hev : evalCF ((0 :: l).map (Int.cast : ℤ → ℚ)) =
      ((continuant (0 :: l)).toNat : ℚ) / (continuant l).toNat := by
    rw [evalCF_map_intCast_eq_continuant_div 0 hpos]
    congr 1 <;> exact_mod_cast (by first | exact ha_cast.symm | exact hq_cast.symm)
  exact ⟨ha_cast, hq_cast, by omega, by omega, hcop,
    regularCF_eq_iff.mpr ⟨isRegularCF_cons_iff.mpr ⟨hpos, fun _ ↦ hlast⟩, hev⟩⟩

/-- Canonical regular continued fraction of `1 / q` for `2 ≤ q`. -/
theorem regularCF_one_div {q : ℕ} (hq : 2 ≤ q) : regularCF ((1 : ℚ) / q) = [0, (q : ℤ)] :=
  regularCF_eq_iff.mpr ⟨isRegularCF_cons_iff.mpr
    ⟨fun x hx ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega,
      fun _ ↦ by simpa using (by omega : (2 : ℤ) ≤ q)⟩, by simp [one_div]⟩

/-- Canonical regular continued fraction of `(q - 1) / q` for `3 ≤ q`. -/
theorem regularCF_sub_one_div {q : ℕ} (hq : 3 ≤ q) :
    regularCF (((q - 1 : ℕ) : ℚ) / q) = [0, 1, (q : ℤ) - 1] := by
  have hpos : ∀ x ∈ [(1 : ℤ), (q : ℤ) - 1], 0 < x := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have hev : evalCF (([0, 1, (q : ℤ) - 1] : List ℤ).map (Int.cast : ℤ → ℚ)) =
      ((q - 1 : ℕ) : ℚ) / q := by
    rw [evalCF_map_intCast_eq_continuant_div 0 hpos]
    simp only [continuant_cons_cons, zero_mul, zero_add, continuant_singleton, continuant_nil,
      one_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  exact regularCF_eq_iff.mpr ⟨isRegularCF_cons_iff.mpr ⟨hpos, fun _ ↦ by simp; omega⟩, hev⟩

/-- Splitting the last entry `z` of a continuant into `[z - 1, 1]` preserves `continuant` over
any ring `R`. -/
theorem continuant_append_sub_one_one {R : Type*} [Ring R] (l : List R) (z : R) :
    continuant (l ++ [z - 1, 1]) = continuant (l ++ [z]) := by
  rcases l.eq_nil_or_concat with rfl | ⟨p, w, rfl⟩
  · simp
  · rw [List.concat_eq_append,
      show (p ++ [w]) ++ [z - 1, 1] = p ++ [w, z - 1] ++ [1] by simp [List.append_assoc],
      show (p ++ [w]) ++ [z] = p ++ [w, z] by simp [List.append_assoc]]
    have h1 : continuant (p ++ [w, z - 1] ++ [1]) =
        continuant (p ++ [w, z - 1]) * 1 + continuant (p ++ [w]) := by
      simpa [List.append_assoc] using continuant_concat_two (p ++ [w]) (z - 1) 1
    rw [h1, mul_one, continuant_concat_two p w (z - 1), continuant_concat_two p w z,
      mul_sub, mul_one, sub_eq_add_neg, add_assoc, add_comm (continuant p), ← add_assoc,
      neg_add_cancel_right]

/-- Length of the dual-parity expansion `l.dropLast ++ [l.getLast hl - 1, 1]`. -/
theorem length_dropLast_append_sub_one_one {l : List ℤ} (hl : l ≠ []) :
    (l.dropLast ++ [l.getLast hl - 1, 1]).length = l.length + 1 := by
  have := List.length_pos_iff.mpr hl; simp [List.length_dropLast]; omega

/-- Positivity of entries in `l.dropLast ++ [l.getLast hl - 1, 1]`. -/
theorem pos_of_mem_dropLast_append_sub_one_one {l : List ℤ} (hl : l ≠ [])
    (hpos : ∀ x ∈ l, 0 < x) (hlast : 2 ≤ l.getLast hl) :
    ∀ x ∈ l.dropLast ++ [l.getLast hl - 1, 1], 0 < x := by
  intro x hx
  rcases List.mem_append.mp hx with hxm | hxt
  · exact hpos x (List.dropLast_subset l hxm)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxt
    rcases hxt with rfl | rfl <;> omega

/-- The dual-parity expansion preserves `continuant l`. -/
theorem continuant_dropLast_append_sub_one_one {l : List ℤ} (hl : l ≠ []) :
    continuant (l.dropLast ++ [l.getLast hl - 1, 1]) = continuant l := by
  rw [continuant_append_sub_one_one, List.dropLast_append_getLast hl]

/-- The dual-parity expansion preserves `continuant (0 :: l)`. -/
theorem continuant_zero_cons_dropLast_append_sub_one_one {l : List ℤ} (hl : l ≠ []) :
    continuant (0 :: (l.dropLast ++ [l.getLast hl - 1, 1])) = continuant (0 :: l) := by
  rw [← List.cons_append, continuant_append_sub_one_one, List.cons_append,
    List.dropLast_append_getLast hl]

/-- The dual-parity expansion preserves `evalCF` in `ℚ`. -/
theorem evalCF_zero_cons_dropLast_append_sub_one_one {l : List ℤ} (hl : l ≠ []) :
    evalCF ((0 :: (l.dropLast ++ [l.getLast hl - 1, 1])).map (Int.cast : ℤ → ℚ)) =
      evalCF ((0 :: l).map (Int.cast : ℤ → ℚ)) := by
  have h1 : (0 :: (l.dropLast ++ [l.getLast hl - 1, 1])).map (Int.cast : ℤ → ℚ) =
      (0 :: l.dropLast).map (Int.cast : ℤ → ℚ) ++ [(l.getLast hl : ℚ) - 1, 1] := by simp
  have h2 : (0 :: l).map (Int.cast : ℤ → ℚ) =
      (0 :: l.dropLast).map (Int.cast : ℤ → ℚ) ++ [(l.getLast hl : ℚ)] := by
    conv_lhs => rw [← List.dropLast_append_getLast hl]
    simp
  rw [h1, h2, evalCF_append_split_last]

private lemma evalCF_succ_head_eq (b : ℤ) (rest : List ℤ) :
    evalCF (((b + 1) :: rest).map (Int.cast : ℤ → ℚ)) =
      evalCF ((b :: rest).map (Int.cast : ℤ → ℚ)) + 1 := by
  cases rest with
  | nil => simp
  | cons c t => simp only [List.map_cons, evalCF_cons_cons, Int.cast_add, Int.cast_one]; ring

/-- Complement law for `evalCF` on `(0, 1)`:
`[0; b + 1, rest] = 1 - [0; 1, b, rest]` whenever `1 ≤ b` and all entries of `rest` are positive.
-/
theorem evalCF_zero_cons_add_one {b : ℤ} {rest : List ℤ} (hb : 1 ≤ b)
    (hrest : ∀ x ∈ rest, 0 < x) :
    evalCF ((0 :: (b + 1) :: rest).map (Int.cast : ℤ → ℚ)) =
      1 - evalCF ((0 :: 1 :: b :: rest).map (Int.cast : ℤ → ℚ)) := by
  set y : ℚ := evalCF ((b :: rest).map (Int.cast : ℤ → ℚ))
  have hy_pos : 0 < y := evalCF_pos_of_pos (List.cons_ne_nil b rest) (fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hxr <;> first | omega | exact hrest x hxr)
  have h1 : evalCF ((0 :: (b + 1) :: rest).map (Int.cast : ℤ → ℚ)) = (y + 1)⁻¹ := by
    simp only [List.map_cons, evalCF_cons_cons, Int.cast_zero, zero_add]
    rw [← List.map_cons, evalCF_succ_head_eq]
  have h2 : evalCF ((0 :: 1 :: b :: rest).map (Int.cast : ℤ → ℚ)) = (1 + y⁻¹)⁻¹ := by
    simp only [List.map_cons, evalCF_cons_cons, Int.cast_zero, Int.cast_one, zero_add]; rfl
  rw [h1, h2]
  have hy0 : y ≠ 0 := hy_pos.ne'
  have hy1 : y + 1 ≠ 0 := by linarith
  have h1y : 1 + y⁻¹ ≠ 0 := by positivity
  field_simp; ring

/-- Canonical `regularCF` complement law on `(0, 1)`. -/
theorem regularCF_one_sub_evalCF {b : ℤ} {rest : List ℤ} (hb : 1 ≤ b)
    (hrest : ∀ x ∈ rest, 0 < x) (hlast : ∀ h : rest ≠ [], 2 ≤ rest.getLast h) :
    regularCF (1 - evalCF ((0 :: 1 :: b :: rest).map (Int.cast : ℤ → ℚ))) =
      0 :: (b + 1) :: rest := by
  refine regularCF_eq_iff.mpr ⟨isRegularCF_cons_iff.mpr ⟨fun x hx ↦ ?_, fun _ ↦ ?_⟩,
    evalCF_zero_cons_add_one hb hrest⟩
  · rcases List.mem_cons.mp hx with rfl | hxr <;> first | omega | exact hrest x hxr
  · cases rest with
    | nil => simp only [List.getLast_singleton]; omega
    | cons c t => simpa using hlast (List.cons_ne_nil c t)

end UnitInterval

/-! ### 4. van der Poorten–Shallit Folding Lemma -/

section FoldingLemma

section CommRing

variable {R : Type*} [CommRing R]

/-- Fundamental `2 × 2` middle-matrix identity for the van der Poorten–Shallit folding lemma over
any commutative ring `R`: `M([z, c - 1, 1, z - 1]) = S(z) * [[c, -1], [1, 0]] * S(z)`. -/
theorem continuantMatrix_folding_middle (z c : R) :
    continuantMatrix [z, c - 1, 1, z - 1] =
      simpStepMatrix z * Matrix.of ![![c, -1], ![1, 0]] * simpStepMatrix z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma folding_matrix_decomp (init : List R) (z c : R) :
    continuantMatrix (init ++ [z] ++ [c - 1, 1, z - 1] ++ init.reverse) =
      continuantMatrix (init ++ [z]) * Matrix.of ![![c, -1], ![1, 0]] *
        (continuantMatrix (init ++ [z]))ᵀ := by
  rw [show init ++ [z] ++ [c - 1, 1, z - 1] ++ init.reverse =
      init ++ [z, c - 1, 1, z - 1] ++ init.reverse by simp [List.append_assoc],
    continuantMatrix_append, continuantMatrix_append, continuantMatrix_folding_middle,
    ← transpose_continuantMatrix init, continuantMatrix_append, continuantMatrix_singleton,
    Matrix.transpose_mul, transpose_simpStepMatrix]
  simp only [Matrix.mul_assoc]

private lemma continuant_zero_cons_eq_one_zero (l : List R) :
    continuant (0 :: l) = continuantMatrix l 1 0 := by
  rw [← continuantMatrix_zero_zero, continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; simp

/-- **Denominator continuant folding identity** over any commutative ring `R`. -/
theorem continuant_folding_den (init : List R) (z c : R) :
    continuant (init ++ [z] ++ [c - 1, 1, z - 1] ++ init.reverse) =
      c * (continuant (init ++ [z])) ^ 2 := by
  rw [← continuantMatrix_zero_zero, folding_matrix_decomp]
  set P := continuantMatrix (init ++ [z])
  have hP00 : P 0 0 = continuant (init ++ [z]) := continuantMatrix_zero_zero _
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hP00]; ring

/-- **Numerator continuant folding identity** over any commutative ring `R`. -/
theorem continuant_folding_num (init : List R) (z c : R) :
    continuant (0 :: (init ++ [z] ++ [c - 1, 1, z - 1] ++ init.reverse)) =
      c * continuant (0 :: (init ++ [z])) * continuant (init ++ [z]) +
        (-1) ^ (init ++ [z]).length := by
  rw [continuant_zero_cons_eq_one_zero, folding_matrix_decomp]
  set P := continuantMatrix (init ++ [z])
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = (-1 : R) ^ (init ++ [z]).length := by
    rw [← Matrix.det_fin_two, det_continuantMatrix]
  have hP00 : P 0 0 = continuant (init ++ [z]) := continuantMatrix_zero_zero _
  have hP10 : P 1 0 = continuant (0 :: (init ++ [z])) :=
    (continuant_zero_cons_eq_one_zero (init ++ [z])).symm
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← hP00, ← hP10]; linear_combination hdet

/-- **Universal folding Bézout coprimality** over any commutative ring `R`. -/
theorem isCoprime_folding_num_den (init : List R) (z c : R) :
    IsCoprime
      (c * continuant (0 :: (init ++ [z])) * continuant (init ++ [z]) +
        (-1) ^ (init ++ [z]).length)
      (c * (continuant (init ++ [z])) ^ 2) := by
  set a := continuant (0 :: (init ++ [z]))
  set q := continuant (init ++ [z])
  set u : R := (-1) ^ (init ++ [z]).length
  have hu2 : u * u = 1 := by dsimp [u]; rw [← mul_pow]; simp
  exact ⟨u - c * a * q, c * a ^ 2, by linear_combination hu2⟩

/-- Collapsed `c = 1` denominator continuant folding identity over any commutative ring `R`. -/
theorem continuant_folding_den_one (init : List R) (z : R) :
    continuant (init ++ [z + 1, z - 1] ++ init.reverse) = (continuant (init ++ [z])) ^ 2 := by
  have hcol := continuant_append_zero_collapse init ([z - 1] ++ init.reverse) z 1
  rw [show init ++ [z + 1, z - 1] ++ init.reverse =
      init ++ [z + 1] ++ ([z - 1] ++ init.reverse) by simp [List.append_assoc], ← hcol,
    show init ++ [z, 0, 1] ++ ([z - 1] ++ init.reverse) =
      init ++ [z] ++ [1 - 1, 1, z - 1] ++ init.reverse by simp [List.append_assoc],
    continuant_folding_den, one_mul]

/-- Collapsed `c = 1` numerator continuant folding identity over any commutative ring `R`. -/
theorem continuant_folding_num_one (init : List R) (z : R) :
    continuant (0 :: (init ++ [z + 1, z - 1] ++ init.reverse)) =
      continuant (0 :: (init ++ [z])) * continuant (init ++ [z]) +
        (-1) ^ (init ++ [z]).length := by
  have hcol := continuant_append_zero_collapse (0 :: init) ([z - 1] ++ init.reverse) z 1
  rw [show 0 :: (init ++ [z + 1, z - 1] ++ init.reverse) =
      (0 :: init) ++ [z + 1] ++ ([z - 1] ++ init.reverse) by simp [List.append_assoc], ← hcol,
    show (0 :: init) ++ [z, 0, 1] ++ ([z - 1] ++ init.reverse) =
      0 :: (init ++ [z] ++ [1 - 1, 1, z - 1] ++ init.reverse) by simp [List.append_assoc],
    continuant_folding_num, one_mul]

/-- Opposite-parity denominator continuant folding identity over any commutative ring `R`. -/
theorem continuant_folding_alt_den (init : List R) (z c : R) :
    continuant (init ++ [z - 1, 1, c - 1, z] ++ init.reverse) =
      c * (continuant (init ++ [z])) ^ 2 := by
  have hrev : (init ++ [z - 1, 1, c - 1, z] ++ init.reverse).reverse =
      init ++ [z] ++ [c - 1, 1, z - 1] ++ init.reverse := by
    simp [List.reverse_append, List.append_assoc]
  rw [← continuant_reverse, hrev, continuant_folding_den]

private lemma folding_alt_matrix_decomp (init : List R) (z c : R) :
    continuantMatrix (init ++ [z - 1, 1, c - 1, z] ++ init.reverse) =
      continuantMatrix (init ++ [z]) * (Matrix.of ![![c, -1], ![1, 0]])ᵀ *
        (continuantMatrix (init ++ [z]))ᵀ := by
  have hmid : continuantMatrix [z - 1, 1, c - 1, z] =
      simpStepMatrix z * (Matrix.of ![![c, -1], ![1, 0]])ᵀ * simpStepMatrix z := by
    rw [show [z - 1, 1, c - 1, z] = ([z, c - 1, 1, z - 1] : List R).reverse by simp,
      ← transpose_continuantMatrix, continuantMatrix_folding_middle, Matrix.transpose_mul,
      Matrix.transpose_mul, transpose_simpStepMatrix, Matrix.mul_assoc]
  rw [continuantMatrix_append, continuantMatrix_append, hmid, ← transpose_continuantMatrix init,
    continuantMatrix_append, continuantMatrix_singleton, Matrix.transpose_mul,
    transpose_simpStepMatrix]
  simp only [Matrix.mul_assoc]

/-- Opposite-parity numerator continuant folding identity over any commutative ring `R`. -/
theorem continuant_folding_alt_num (init : List R) (z c : R) :
    continuant (0 :: (init ++ [z - 1, 1, c - 1, z] ++ init.reverse)) =
      c * continuant (0 :: (init ++ [z])) * continuant (init ++ [z]) -
        (-1) ^ (init ++ [z]).length := by
  rw [continuant_zero_cons_eq_one_zero, folding_alt_matrix_decomp]
  set P := continuantMatrix (init ++ [z])
  have hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 = (-1 : R) ^ (init ++ [z]).length := by
    rw [← Matrix.det_fin_two, det_continuantMatrix]
  have hP00 : P 0 0 = continuant (init ++ [z]) := continuantMatrix_zero_zero _
  have hP10 : P 1 0 = continuant (0 :: (init ++ [z])) :=
    (continuant_zero_cons_eq_one_zero (init ++ [z])).symm
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← hP00, ← hP10]; linear_combination -hdet

end CommRing

/-- **Rational van der Poorten–Shallit Folding Lemma** for `1 ≤ b`. -/
theorem evalCF_folding_rat {init : List ℤ} {z b : ℤ}
    (hinit : ∀ x ∈ init, 0 < x) (hz : 2 ≤ z) (hb : 1 ≤ b) :
    evalCF ((0 :: ((init ++ [z]) ++ [b - 1, 1, z - 1] ++ init.reverse)).map
        (Int.cast : ℤ → ℚ)) =
      evalCF ((0 :: (init ++ [z])).map (Int.cast : ℤ → ℚ)) +
        (-1 : ℚ) ^ (init ++ [z]).length /
          ((b : ℚ) * ((continuant (init ++ [z]) : ℤ) : ℚ) ^ 2) := by
  have hiz_pos : ∀ x ∈ init ++ [z], 0 < x := fun x hx ↦ by
    rcases List.mem_append.mp hx with hxi | hxz <;>
      first | exact hinit x hxi | (rw [List.mem_singleton.mp hxz]; omega)
  have hq0 : ((continuant (init ++ [z]) : ℤ) : ℚ) ≠ 0 :=
    (Int.cast_pos.mpr (continuant_pos (fun x hx ↦ hiz_pos x hx))).ne'
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [evalCF_map_intCast_eq_continuant_div 0 hiz_pos]
  rcases eq_or_lt_of_le hb with rfl | hb2
  · have hcol : evalCF ((0 :: ((init ++ [z]) ++ [1 - 1, 1, z - 1] ++ init.reverse)).map
        (Int.cast : ℤ → ℚ)) =
        evalCF ((0 :: (init ++ [z + 1, z - 1] ++ init.reverse)).map (Int.cast : ℤ → ℚ)) := by
      have hm1 : (0 :: ((init ++ [z]) ++ [1 - 1, 1, z - 1] ++ init.reverse)).map
          (Int.cast : ℤ → ℚ) = ((0 :: init).map Int.cast) ++ [(z : ℚ), 0, 1] ++
            (([z - 1] ++ init.reverse).map Int.cast) := by simp [List.append_assoc]
      have hm2 : (0 :: (init ++ [z + 1, z - 1] ++ init.reverse)).map (Int.cast : ℤ → ℚ) =
          ((0 :: init).map Int.cast) ++ [(z : ℚ) + 1] ++
            (([z - 1] ++ init.reverse).map Int.cast) := by simp [List.append_assoc]
      rw [hm1, hm2, evalCF_append_zero_collapse]
    have htail_pos : ∀ x ∈ init ++ [z + 1, z - 1] ++ init.reverse, 0 < x := fun x hx ↦ by
      simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
        at hx
      rcases hx with (hxi | rfl | rfl) | hxr <;>
        first | exact hinit x hxi | exact hinit x hxr | omega
    rw [hcol, evalCF_map_intCast_eq_continuant_div 0 htail_pos, continuant_folding_den_one,
      continuant_folding_num_one]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; field_simp
  · have htail_pos : ∀ x ∈ (init ++ [z]) ++ [b - 1, 1, z - 1] ++ init.reverse, 0 < x := by
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
        at hx
      rcases hx with ((hxi | rfl) | (rfl | rfl | rfl)) | hxr <;>
        first | exact hinit x hxi | exact hinit x hxr | omega
    rw [evalCF_map_intCast_eq_continuant_div 0 htail_pos,
      show (init ++ [z]) ++ [b - 1, 1, z - 1] ++ init.reverse =
        init ++ [z] ++ [b - 1, 1, z - 1] ++ init.reverse by simp [List.append_assoc],
      continuant_folding_den, continuant_folding_num]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; field_simp

/-- **Opposite-parity rational van der Poorten–Shallit Folding Lemma** for `1 ≤ b`. -/
theorem evalCF_folding_rat_alt {init : List ℤ} {z b : ℤ}
    (hinit : ∀ x ∈ init, 0 < x) (hz : 2 ≤ z) (hb : 1 ≤ b) :
    evalCF ((0 :: (init ++ [z - 1, 1, b - 1, z] ++ init.reverse)).map (Int.cast : ℤ → ℚ)) =
      evalCF ((0 :: (init ++ [z])).map (Int.cast : ℤ → ℚ)) -
        (-1 : ℚ) ^ (init ++ [z]).length /
          ((b : ℚ) * ((continuant (init ++ [z]) : ℤ) : ℚ) ^ 2) := by
  have hiz_pos : ∀ x ∈ init ++ [z], 0 < x := fun x hx ↦ by
    rcases List.mem_append.mp hx with hxi | hxz <;>
      first | exact hinit x hxi | (rw [List.mem_singleton.mp hxz]; omega)
  have hq0 : ((continuant (init ++ [z]) : ℤ) : ℚ) ≠ 0 :=
    (Int.cast_pos.mpr (continuant_pos (fun x hx ↦ hiz_pos x hx))).ne'
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [evalCF_map_intCast_eq_continuant_div 0 hiz_pos]
  rcases eq_or_lt_of_le hb with rfl | hb2
  · have hcol : evalCF ((0 :: (init ++ [z - 1, 1, 1 - 1, z] ++ init.reverse)).map
        (Int.cast : ℤ → ℚ)) =
        evalCF ((0 :: (init ++ [z - 1, z + 1] ++ init.reverse)).map (Int.cast : ℤ → ℚ)) := by
      have hm1 : (0 :: (init ++ [z - 1, 1, 1 - 1, z] ++ init.reverse)).map (Int.cast : ℤ → ℚ) =
          ((0 :: (init ++ [z - 1])).map Int.cast) ++ [1, 0, (z : ℚ)] ++
            (init.reverse.map Int.cast) := by simp [List.append_assoc]
      have hm2 : (0 :: (init ++ [z - 1, z + 1] ++ init.reverse)).map (Int.cast : ℤ → ℚ) =
          ((0 :: (init ++ [z - 1])).map Int.cast) ++ [1 + (z : ℚ)] ++
            (init.reverse.map Int.cast) := by simp [List.append_assoc, add_comm]
      rw [hm1, hm2, evalCF_append_zero_collapse]
    have htail_pos : ∀ x ∈ init ++ [z - 1, z + 1] ++ init.reverse, 0 < x := fun x hx ↦ by
      simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
        at hx
      rcases hx with (hxi | rfl | rfl) | hxr <;>
        first | exact hinit x hxi | exact hinit x hxr | omega
    have hden1 : continuant (init ++ [z - 1, z + 1] ++ init.reverse) =
        (continuant (init ++ [z])) ^ 2 := by
      rw [show init ++ [z - 1, z + 1] ++ init.reverse =
          (init ++ [z - 1]) ++ [1 + z] ++ init.reverse by simp [List.append_assoc, add_comm],
        ← continuant_append_zero_collapse,
        show (init ++ [z - 1]) ++ [1, 0, z] ++ init.reverse =
          init ++ [z - 1, 1, 1 - 1, z] ++ init.reverse by simp [List.append_assoc],
        continuant_folding_alt_den, one_mul]
    have hnum1 : continuant (0 :: (init ++ [z - 1, z + 1] ++ init.reverse)) =
        continuant (0 :: (init ++ [z])) * continuant (init ++ [z]) -
          (-1) ^ (init ++ [z]).length := by
      rw [show 0 :: (init ++ [z - 1, z + 1] ++ init.reverse) =
          (0 :: (init ++ [z - 1])) ++ [1 + z] ++ init.reverse by simp [List.append_assoc, add_comm],
        ← continuant_append_zero_collapse,
        show (0 :: (init ++ [z - 1])) ++ [1, 0, z] ++ init.reverse =
          0 :: (init ++ [z - 1, 1, 1 - 1, z] ++ init.reverse) by simp [List.append_assoc],
        continuant_folding_alt_num, one_mul]
    rw [hcol, evalCF_map_intCast_eq_continuant_div 0 htail_pos, hden1, hnum1]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; field_simp
  · have htail_pos : ∀ x ∈ init ++ [z - 1, 1, b - 1, z] ++ init.reverse, 0 < x := fun x hx ↦ by
      simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
        at hx
      rcases hx with (hxi | rfl | rfl | rfl | rfl) | hxr <;>
        first | exact hinit x hxi | exact hinit x hxr | omega
    rw [evalCF_map_intCast_eq_continuant_div 0 htail_pos, continuant_folding_alt_den,
      continuant_folding_alt_num]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; field_simp

end FoldingLemma

/-! ### 5. Canonical Folded Rationals and Foldable Endpoint Invariant -/

section FoldableInvariant

/-- A partial-quotient tail `l : List ℤ` is `(E, M)`-**foldable** if `l.length ≥ 2`, all entries
lie in `[1, M]`, and both endpoints `l.head` and `l.getLast` lie in `[2, E]`. -/
def IsFoldableTail (E M : ℕ) (l : List ℤ) : Prop :=
  2 ≤ l.length ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ (M : ℤ)) ∧
    ∀ h : l ≠ [], 2 ≤ l.head h ∧ l.head h ≤ (E : ℤ) ∧ 2 ≤ l.getLast h ∧ l.getLast h ≤ (E : ℤ)

/-- Defining characterization of `GenContFract.IsFoldableTail`. -/
theorem isFoldableTail_def (E M : ℕ) (l : List ℤ) :
    IsFoldableTail E M l ↔
      2 ≤ l.length ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ (M : ℤ)) ∧
        ∀ h : l ≠ [], 2 ≤ l.head h ∧ l.head h ≤ (E : ℤ) ∧
          2 ≤ l.getLast h ∧ l.getLast h ≤ (E : ℤ) :=
  Iff.rfl

/-- The empty list is never `(E, M)`-foldable. -/
@[simp] theorem not_isFoldableTail_nil (E M : ℕ) : ¬ IsFoldableTail E M [] := by
  simp [IsFoldableTail]

/-- A singleton list is never `(E, M)`-foldable. -/
@[simp] theorem not_isFoldableTail_singleton (E M : ℕ) (a : ℤ) : ¬ IsFoldableTail E M [a] := by
  simp [IsFoldableTail]

/-- Monotonicity of `IsFoldableTail E M l` in both `E` and `M`. -/
theorem IsFoldableTail.mono {E₁ E₂ M₁ M₂ : ℕ} {l : List ℤ} (hE : E₁ ≤ E₂) (hM : M₁ ≤ M₂)
    (h : IsFoldableTail E₁ M₁ l) : IsFoldableTail E₂ M₂ l := by
  refine ⟨h.1, fun x hx ↦ ⟨(h.2.1 x hx).1, (h.2.1 x hx).2.trans (by exact_mod_cast hM)⟩,
    fun hne ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2.2 hne
  exact ⟨h1, h2.trans (by exact_mod_cast hE), h3, h4.trans (by exact_mod_cast hE)⟩

/-- Any `(E, M)`-foldable list is nonempty. -/
theorem IsFoldableTail.ne_nil {E M : ℕ} {l : List ℤ} (h : IsFoldableTail E M l) : l ≠ [] :=
  List.ne_nil_of_length_pos (by have := h.1; omega)

/-- Prepending `0` to an `(E, M)`-foldable list yields a canonical `IsRegularCF`. -/
theorem IsFoldableTail.isRegularCF_zero_cons {E M : ℕ} {l : List ℤ} (h : IsFoldableTail E M l) :
    IsRegularCF (0 :: l) :=
  isRegularCF_cons_iff.mpr ⟨fun x hx ↦ (h.2.1 x hx).1, fun hne ↦ (h.2.2 hne).2.2.1⟩

private lemma fold_params_bounds {l : List ℤ} (hl_len : 2 ≤ l.length) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hlast : 2 ≤ l.getLast (List.ne_nil_of_length_pos (by omega))) (b : ℕ) (hb : 1 ≤ b) :
    let a := (continuant (0 :: l)).toNat
    let q := (continuant l).toNat
    let a' := Int.toNat ((b : ℤ) * a * q + (-1) ^ l.length)
    (a : ℤ) = continuant (0 :: l) ∧ (q : ℤ) = continuant l ∧ 1 ≤ a ∧ 2 ≤ q ∧
      ((a' : ℤ) = (b : ℤ) * a * q + (-1) ^ l.length) ∧
      1 ≤ a' ∧ a' < b * q ^ 2 ∧ a'.Coprime (b * q ^ 2) := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨ha_eq, hq_eq, ha1, haq, _, _⟩ := regularCF_continuant_div hne hpos hlast
  set a := (continuant (0 :: l)).toNat
  set q := (continuant l).toNat
  set a' := Int.toNat ((b : ℤ) * a * q + (-1) ^ l.length)
  have hpow_ge : (-1 : ℤ) ≤ (-1) ^ l.length := by
    rcases neg_one_pow_eq_or ℤ l.length with hp | hp <;> omega
  have hpow_le : (-1 : ℤ) ^ l.length ≤ 1 := by
    rcases neg_one_pow_eq_or ℤ l.length with hp | hp <;> omega
  have hbZ : (1 : ℤ) ≤ b := by exact_mod_cast hb
  have haZ : (1 : ℤ) ≤ a := by exact_mod_cast ha1
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
  have hba : (1 : ℤ) ≤ (b : ℤ) * a := by nlinarith
  have hbaq : (2 : ℤ) ≤ (b : ℤ) * a * q := by nlinarith
  have ha'_cast : (a' : ℤ) = (b : ℤ) * a * q + (-1) ^ l.length := Int.toNat_of_nonneg (by omega)
  have ha'_lt : a' < b * q ^ 2 := by
    have ha_le : (a : ℤ) ≤ (q : ℤ) - 1 := by omega
    have hbq : (2 : ℤ) ≤ (b : ℤ) * q := by nlinarith
    have hbound : (b : ℤ) * a * q ≤ (b : ℤ) * ((q : ℤ) - 1) * q := by
      nlinarith [mul_le_mul_of_nonneg_left ha_le (by positivity : (0 : ℤ) ≤ b)]
    have hltZ : (a' : ℤ) < ((b * q ^ 2 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast hltZ
  have hcop : a'.Coprime (b * q ^ 2) := by
    have hcop_fold := isCoprime_folding_num_den l.dropLast (l.getLast hne) (b : ℤ)
    rw [List.dropLast_append_getLast hne, ← ha_eq, ← hq_eq, ← ha'_cast] at hcop_fold
    exact Nat.isCoprime_iff_coprime.mp (by simpa [mul_assoc] using hcop_fold)
  exact ⟨ha_eq, hq_eq, ha1, by omega, ha'_cast, by omega, ha'_lt, hcop⟩

private lemma dropLast_reverse_ne_nil_of_two_le_length {l : List ℤ} (hl : 2 ≤ l.length) :
    l.dropLast.reverse ≠ [] := by
  simp only [ne_eq, List.reverse_eq_nil_iff]
  intro hnil; have := congrArg List.length hnil; simp [List.length_dropLast] at this; omega

private lemma dropLast_reverse_getLast_eq_head {l : List ℤ} (hl : 2 ≤ l.length) :
    ∀ (hne : l ≠ []) (hrev : l.dropLast.reverse ≠ []),
      l.dropLast.reverse.getLast hrev = l.head hne := by
  intro hne hrev
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => cases t with | nil => simp at hl | cons b u => simp

private lemma dropLast_append_append_head {l m r : List ℤ} (hl : 2 ≤ l.length) :
    ∀ (hne : l ≠ []) (h : l.dropLast ++ m ++ r ≠ []),
      (l.dropLast ++ m ++ r).head h = l.head hne := by
  intro hne h
  have hdl : l.dropLast ≠ [] := by
    simpa [List.reverse_eq_nil_iff] using dropLast_reverse_ne_nil_of_two_le_length hl
  rw [← Option.some_inj, ← List.head?_eq_some_head h, List.append_assoc,
    List.head?_append_of_ne_nil _ hdl, List.head?_eq_some_head hdl]
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => cases t with | nil => simp at hl | cons b u => simp

private lemma self_append_append_head {l m r : List ℤ} :
    ∀ (hne : l ≠ []) (h : l ++ m ++ r ≠ []), (l ++ m ++ r).head h = l.head hne := by
  intro hne h
  rw [← Option.some_inj, ← List.head?_eq_some_head h, List.append_assoc,
    List.head?_append_of_ne_nil _ hne, List.head?_eq_some_head hne]

/-- Canonical `regularCF` of a folded rational at multiplier `b = 1`. -/
theorem regularCF_fold_one {l : List ℤ} (hl_len : 2 ≤ l.length) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hhead : 2 ≤ l.head (List.ne_nil_of_length_pos (by omega)))
    (hlast : 2 ≤ l.getLast (List.ne_nil_of_length_pos (by omega))) :
    let hne := List.ne_nil_of_length_pos (by omega : 0 < l.length)
    let a := (continuant (0 :: l)).toNat
    let q := (continuant l).toNat
    let a' := Int.toNat ((a : ℤ) * q + (-1) ^ l.length)
    1 ≤ a' ∧ a' < q ^ 2 ∧ a'.Coprime (q ^ 2) ∧
      regularCF ((a' : ℚ) / (q ^ 2 : ℕ)) =
        0 :: (l.dropLast ++ [l.getLast hne + 1, l.getLast hne - 1] ++ l.dropLast.reverse) := by
  have hne := List.ne_nil_of_length_pos (by omega : 0 < l.length)
  obtain ⟨ha_eq, hq_eq, _, hq2, ha'_cast, ha'_ge1, ha'_lt, hcop⟩ :=
    fold_params_bounds hl_len hpos hlast 1 le_rfl
  dsimp only at ha_eq hq_eq ha'_cast ha'_ge1 ha'_lt hcop ⊢
  simp only [Nat.cast_one, one_mul] at ha'_cast ha'_lt hcop ha'_ge1
  set a := (continuant (0 :: l)).toNat
  set q := (continuant l).toNat
  set a' := Int.toNat ((a : ℤ) * q + (-1) ^ l.length)
  set tail' := l.dropLast ++ [l.getLast hne + 1, l.getLast hne - 1] ++ l.dropLast.reverse
  have hdl_pos : ∀ x ∈ l.dropLast, 0 < x := fun x hx ↦ hpos x (List.dropLast_subset l hx)
  have htail'_pos : ∀ x ∈ tail', 0 < x := fun x hx ↦ by
    simp only [tail', List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
      at hx
    rcases hx with (hxd | rfl | rfl) | hxr <;>
      first | exact hdl_pos x hxd | exact hdl_pos x hxr | omega
  have hrev_ne := dropLast_reverse_ne_nil_of_two_le_length hl_len
  have hreg : IsRegularCF (0 :: tail') := isRegularCF_cons_iff.mpr ⟨htail'_pos, fun h ↦ by
    rw [show tail'.getLast h = l.dropLast.reverse.getLast hrev_ne from by
      simp only [tail', List.getLast_append_of_ne_nil _ hrev_ne],
      dropLast_reverse_getLast_eq_head hl_len hne hrev_ne]
    exact hhead⟩
  have hev : evalCF ((0 :: tail').map (Int.cast : ℤ → ℚ)) = (a' : ℚ) / (q ^ 2 : ℕ) := by
    have hm1 : (0 :: tail').map (Int.cast : ℤ → ℚ) = ((0 :: l.dropLast).map Int.cast) ++
        [((l.getLast hne : ℤ) : ℚ) + 1] ++
        (([l.getLast hne - 1] ++ l.dropLast.reverse).map Int.cast) := by
      simp [tail', List.append_assoc]
    have hm2 : (0 :: (l.dropLast ++ [l.getLast hne] ++
        [1 - 1, 1, l.getLast hne - 1] ++ l.dropLast.reverse)).map (Int.cast : ℤ → ℚ) =
        ((0 :: l.dropLast).map Int.cast) ++ [((l.getLast hne : ℤ) : ℚ), 0, 1] ++
          (([l.getLast hne - 1] ++ l.dropLast.reverse).map Int.cast) := by
      simp [List.append_assoc]
    have hcol : evalCF ((0 :: tail').map (Int.cast : ℤ → ℚ)) =
        evalCF ((0 :: (l.dropLast ++ [l.getLast hne] ++
          [1 - 1, 1, l.getLast hne - 1] ++ l.dropLast.reverse)).map (Int.cast : ℤ → ℚ)) := by
      rw [hm1, hm2, evalCF_append_zero_collapse]
    have hfold := evalCF_folding_rat (init := l.dropLast) (z := l.getLast hne) (b := 1)
      hdl_pos hlast le_rfl
    rw [hcol, hfold, List.dropLast_append_getLast hne,
      evalCF_map_intCast_eq_continuant_div 0 (fun x hx ↦ hpos x hx), ← ha_eq, ← hq_eq]
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha'_Q : (a' : ℚ) = (a : ℚ) * q + (-1 : ℚ) ^ l.length := by exact_mod_cast ha'_cast
    simp only [Int.cast_natCast, Int.cast_one, Nat.cast_pow, ha'_Q]; field_simp
  exact ⟨ha'_ge1, ha'_lt, hcop, regularCF_eq_iff.mpr ⟨hreg, hev⟩⟩

/-- Canonical `regularCF` of a folded rational at multiplier `2 ≤ b`. -/
theorem regularCF_fold_of_two_le {l : List ℤ} (hl_len : 2 ≤ l.length) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hhead : 2 ≤ l.head (List.ne_nil_of_length_pos (by omega)))
    (hlast : 2 ≤ l.getLast (List.ne_nil_of_length_pos (by omega)))
    {b : ℕ} (hb : 2 ≤ b) :
    let hne := List.ne_nil_of_length_pos (by omega : 0 < l.length)
    let a := (continuant (0 :: l)).toNat
    let q := (continuant l).toNat
    let a' := Int.toNat ((b : ℤ) * a * q + (-1) ^ l.length)
    1 ≤ a' ∧ a' < b * q ^ 2 ∧ a'.Coprime (b * q ^ 2) ∧
      regularCF ((a' : ℚ) / (b * q ^ 2 : ℕ)) =
        0 :: (l ++ [(b : ℤ) - 1, 1, l.getLast hne - 1] ++ l.dropLast.reverse) := by
  have hne := List.ne_nil_of_length_pos (by omega : 0 < l.length)
  obtain ⟨ha_eq, hq_eq, _, hq2, ha'_cast, ha'_ge1, ha'_lt, hcop⟩ :=
    fold_params_bounds hl_len hpos hlast b (by omega)
  dsimp only at ha_eq hq_eq ha'_cast ha'_ge1 ha'_lt hcop ⊢
  set a := (continuant (0 :: l)).toNat
  set q := (continuant l).toNat
  set a' := Int.toNat ((b : ℤ) * a * q + (-1) ^ l.length)
  set tail' := l ++ [(b : ℤ) - 1, 1, l.getLast hne - 1] ++ l.dropLast.reverse
  have hdl_pos : ∀ x ∈ l.dropLast, 0 < x := fun x hx ↦ hpos x (List.dropLast_subset l hx)
  have htail'_pos : ∀ x ∈ tail', 0 < x := fun x hx ↦ by
    simp only [tail', List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
      at hx
    rcases hx with (hxl | rfl | rfl | rfl) | hxr <;>
      first | exact hpos x hxl | exact hdl_pos x hxr | omega
  have hrev_ne := dropLast_reverse_ne_nil_of_two_le_length hl_len
  have hreg : IsRegularCF (0 :: tail') := isRegularCF_cons_iff.mpr ⟨htail'_pos, fun h ↦ by
    rw [show tail'.getLast h = l.dropLast.reverse.getLast hrev_ne from by
      simp only [tail', List.getLast_append_of_ne_nil _ hrev_ne],
      dropLast_reverse_getLast_eq_head hl_len hne hrev_ne]
    exact hhead⟩
  have hev : evalCF ((0 :: tail').map (Int.cast : ℤ → ℚ)) = (a' : ℚ) / (b * q ^ 2 : ℕ) := by
    have hfold := evalCF_folding_rat (init := l.dropLast) (z := l.getLast hne) (b := (b : ℤ))
      hdl_pos hlast (by exact_mod_cast (by omega : 1 ≤ b))
    rw [List.dropLast_append_getLast hne] at hfold
    rw [show tail' = l ++ [(b : ℤ) - 1, 1, l.getLast hne - 1] ++ l.dropLast.reverse from rfl,
      hfold, evalCF_map_intCast_eq_continuant_div 0 (fun x hx ↦ hpos x hx), ← ha_eq, ← hq_eq]
    have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha'_Q : (a' : ℚ) = (b : ℚ) * a * q + (-1 : ℚ) ^ l.length := by exact_mod_cast ha'_cast
    simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, ha'_Q]; field_simp
  exact ⟨ha'_ge1, ha'_lt, hcop, regularCF_eq_iff.mpr ⟨hreg, hev⟩⟩

/-- **Foldable Endpoint Step Theorem**: if `a / q` (`1 ≤ a < q`, `a.Coprime q`) has
`(E, M)`-foldable regular continued-fraction tail with `E + 1 ≤ M`, then for every multiplier
`1 ≤ b ≤ M + 1` there exists `a' : ℕ` with `1 ≤ a' < b * q ^ 2`, `a'.Coprime (b * q ^ 2)`,
and `(E, M)`-foldable tail for `a' / (b * q ^ 2)`. -/
theorem exists_coprime_isFoldableTail_mul_sq {E M a q b : ℕ} (ha : 1 ≤ a) (haq : a < q)
    (hcop : a.Coprime q) (hfold : IsFoldableTail E M (regularCF ((a : ℚ) / q)).tail)
    (hEM : E + 1 ≤ M) (hb1 : 1 ≤ b) (hbM : b ≤ M + 1) :
    ∃ a' : ℕ, 1 ≤ a' ∧ a' < b * q ^ 2 ∧ a'.Coprime (b * q ^ 2) ∧
      IsFoldableTail E M (regularCF ((a' : ℚ) / ((b * q ^ 2 : ℕ) : ℚ))).tail := by
  set l := (regularCF ((a : ℚ) / q)).tail
  have hne : l ≠ [] := hfold.ne_nil
  have hl_len : 2 ≤ l.length := hfold.1
  have hpos : ∀ x ∈ l, 1 ≤ x := fun x hx ↦ (hfold.2.1 x hx).1
  obtain ⟨hhead2, hheadE, hlast2, hlastE⟩ := hfold.2.2 hne
  have ha_eq : a = (continuant (0 :: l)).toNat := by
    have h0 := continuant_regularCF_div ha haq hcop
    rw [regularCF_div_eq_zero_cons ha haq] at h0
    rw [h0, Int.toNat_natCast]
  have hq_eq : q = (continuant l).toNat := by
    change q = (continuant (regularCF ((a : ℚ) / q)).tail).toNat
    rw [continuant_regularCF_div_tail ha haq hcop, Int.toNat_natCast]
  have hrev_ne := dropLast_reverse_ne_nil_of_two_le_length hl_len
  have hEMZ : (E : ℤ) + 1 ≤ M := by exact_mod_cast hEM
  rcases eq_or_lt_of_le hb1 with rfl | hb2
  · obtain ⟨ha'1, ha'q, hcop', hrc⟩ := regularCF_fold_one hl_len hpos hhead2 hlast2
    rw [← ha_eq, ← hq_eq] at ha'1 ha'q hcop' hrc
    refine ⟨_, ha'1, by simpa using ha'q, by simpa using hcop', ?_⟩
    have htail_eq : (regularCF (((Int.toNat ((a : ℤ) * q + (-1) ^ l.length) : ℕ) : ℚ) /
        ((1 * q ^ 2 : ℕ) : ℚ))).tail =
        l.dropLast ++ [l.getLast hne + 1, l.getLast hne - 1] ++ l.dropLast.reverse := by
      simpa using congrArg List.tail hrc
    rw [htail_eq, isFoldableTail_def]
    refine ⟨by simp [List.length_dropLast]; omega, fun x hx ↦ ?_, fun hne' ↦ ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
        at hx
      rcases hx with (hxd | rfl | rfl) | hxr
      · exact hfold.2.1 x (List.dropLast_subset l hxd)
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact hfold.2.1 x (List.dropLast_subset l hxr)
    · rw [dropLast_append_append_head hl_len hne hne',
        List.getLast_append_of_ne_nil _ hrev_ne,
        dropLast_reverse_getLast_eq_head hl_len hne hrev_ne]
      exact ⟨hhead2, hheadE, hhead2, hheadE⟩
  · obtain ⟨ha'1, ha'q, hcop', hrc⟩ := regularCF_fold_of_two_le hl_len hpos hhead2 hlast2 hb2
    rw [← ha_eq, ← hq_eq] at ha'1 ha'q hcop' hrc
    refine ⟨_, ha'1, ha'q, hcop', ?_⟩
    have htail_eq : (regularCF (((Int.toNat ((b : ℤ) * a * q + (-1) ^ l.length) : ℕ) : ℚ) /
        ((b * q ^ 2 : ℕ) : ℚ))).tail =
        l ++ [(b : ℤ) - 1, 1, l.getLast hne - 1] ++ l.dropLast.reverse := by
      simpa using congrArg List.tail hrc
    rw [htail_eq, isFoldableTail_def]
    have hbMZ : (b : ℤ) ≤ M + 1 := by exact_mod_cast hbM
    refine ⟨by simp; omega, fun x hx ↦ ?_, fun hne' ↦ ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false]
        at hx
      rcases hx with (hxl | rfl | rfl | rfl) | hxr
      · exact hfold.2.1 x hxl
      · exact ⟨by omega, by omega⟩
      · exact ⟨le_rfl, by omega⟩
      · exact ⟨by omega, by omega⟩
      · exact hfold.2.1 x (List.dropLast_subset l hxr)
    · rw [self_append_append_head hne hne', List.getLast_append_of_ne_nil _ hrev_ne,
        dropLast_reverse_getLast_eq_head hl_len hne hrev_ne]
      exact ⟨hhead2, hheadE, hhead2, hheadE⟩

/-- Singleton folding at `b = 1` for `3 ≤ q`. -/
theorem regularCF_singleton_fold_one {q : ℕ} (hq : 3 ≤ q) :
    regularCF (((q - 1 : ℕ) : ℚ) / ((q ^ 2 : ℕ) : ℚ)) = [0, (q : ℤ) + 1, (q : ℤ) - 1] ∧
      (q - 1).Coprime (q ^ 2) := by
  have hpos : ∀ x ∈ [(q : ℤ) + 1, (q : ℤ) - 1], 0 < x := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have hev : evalCF (([0, (q : ℤ) + 1, (q : ℤ) - 1] : List ℤ).map (Int.cast : ℤ → ℚ)) =
      ((q - 1 : ℕ) : ℚ) / ((q ^ 2 : ℕ) : ℚ) := by
    rw [evalCF_map_intCast_eq_continuant_div 0 hpos]
    have hden : continuant [(q : ℤ) + 1, (q : ℤ) - 1] = (q : ℤ) ^ 2 := by
      simp [continuant_cons_cons, continuant_singleton]; ring
    have hnum : continuant [0, (q : ℤ) + 1, (q : ℤ) - 1] = (q : ℤ) - 1 := by
      simp [continuant_cons_cons, continuant_singleton]
    rw [hden, hnum]
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one]
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hcop : (q - 1).Coprime (q ^ 2) := Nat.isCoprime_iff_coprime.mp (by
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_pow]
    exact ⟨-((q : ℤ) + 1), 1, by ring⟩)
  exact ⟨regularCF_eq_iff.mpr ⟨isRegularCF_cons_iff.mpr ⟨hpos, fun _ ↦ by simp; omega⟩, hev⟩, hcop⟩

/-- Singleton folding at `2 ≤ b` for `3 ≤ q`. -/
theorem regularCF_singleton_fold_of_two_le {q b : ℕ} (hq : 3 ≤ q) (hb : 2 ≤ b) :
    regularCF (((b * q - 1 : ℕ) : ℚ) / ((b * q ^ 2 : ℕ) : ℚ)) =
        [0, (q : ℤ), (b : ℤ) - 1, 1, (q : ℤ) - 1] ∧
      (b * q - 1).Coprime (b * q ^ 2) := by
  have hpos : ∀ x ∈ [(q : ℤ), (b : ℤ) - 1, 1, (q : ℤ) - 1], 0 < x := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hev : evalCF (([0, (q : ℤ), (b : ℤ) - 1, 1, (q : ℤ) - 1] : List ℤ).map
      (Int.cast : ℤ → ℚ)) = ((b * q - 1 : ℕ) : ℚ) / ((b * q ^ 2 : ℕ) : ℚ) := by
    rw [evalCF_map_intCast_eq_continuant_div 0 hpos]
    have hden := continuant_folding_den ([] : List ℤ) (q : ℤ) (b : ℤ)
    have hnum := continuant_folding_num ([] : List ℤ) (q : ℤ) (b : ℤ)
    simp only [List.nil_append, List.reverse_nil, List.append_nil, continuant_singleton,
      continuant_cons_cons, zero_mul, zero_add, continuant_nil, mul_one, List.length_singleton,
      pow_one] at hden hnum
    rw [show [(q : ℤ), (b : ℤ) - 1, 1, (q : ℤ) - 1] =
        [(q : ℤ)] ++ [(b : ℤ) - 1, 1, (q : ℤ) - 1] from rfl, hden, hnum]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      Int.cast_pow]
    rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]; ring
  have hcop : (b * q - 1).Coprime (b * q ^ 2) := by
    have hcop_fold := isCoprime_folding_num_den ([] : List ℤ) (q : ℤ) (b : ℤ)
    simp only [List.nil_append, continuant_cons_cons, zero_mul, zero_add, continuant_nil,
      mul_one, continuant_singleton, List.length_singleton, pow_one] at hcop_fold
    exact Nat.isCoprime_iff_coprime.mp (by
      rw [Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_one, Nat.cast_mul, Nat.cast_pow]
      simpa [sub_eq_add_neg] using hcop_fold)
  exact ⟨regularCF_eq_iff.mpr ⟨isRegularCF_cons_iff.mpr ⟨hpos, fun _ ↦ by simp; omega⟩, hev⟩, hcop⟩

/-- Singleton folding at `q = 2` and `2 ≤ b`. -/
theorem regularCF_two_fold_of_two_le {b : ℕ} (hb : 2 ≤ b) :
    regularCF (((2 * b - 1 : ℕ) : ℚ) / ((4 * b : ℕ) : ℚ)) = [0, 2, (b : ℤ) - 1, 2] ∧
      (2 * b - 1).Coprime (4 * b) := by
  have hpos : ∀ x ∈ [(2 : ℤ), (b : ℤ) - 1, 2], 0 < x := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  have hev : evalCF (([0, 2, (b : ℤ) - 1, 2] : List ℤ).map (Int.cast : ℤ → ℚ)) =
      ((2 * b - 1 : ℕ) : ℚ) / ((4 * b : ℕ) : ℚ) := by
    rw [evalCF_map_intCast_eq_continuant_div 0 hpos]
    simp only [continuant_cons_cons, zero_mul, zero_add, continuant_singleton, continuant_nil,
      Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat]; ring
  have hcop : (2 * b - 1).Coprime (4 * b) := Nat.isCoprime_iff_coprime.mp (by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat]
    exact ⟨-(2 * (b : ℤ) + 1), (b : ℤ), by ring⟩)
  exact ⟨regularCF_eq_iff.mpr ⟨isRegularCF_cons_iff.mpr ⟨hpos, fun _ ↦ by simp⟩, hev⟩, hcop⟩

end FoldableInvariant

/-! ### 6. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive folding witnesses on `2 / 9 = [0, 4, 2]`: folding with `b = 3` produces
`55 / 243 = [0, 4, 2, 2, 1, 1, 4]` and folding with `b = 1` produces
`19 / 81 = [0, 4, 3, 1, 4]`. -/
theorem folding_two_ninths_witness :
    regularCF (2 / 9 : ℚ) = [0, 4, 2] ∧
      regularCF (55 / 243 : ℚ) = [0, 4, 2, 2, 1, 1, 4] ∧
      regularCF (19 / 81 : ℚ) = [0, 4, 3, 1, 4] := by
  have hpos : ∀ x ∈ ([4, 2] : List ℤ), 1 ≤ x := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  have h29 : regularCF (2 / 9 : ℚ) = [0, 4, 2] :=
    regularCF_eq_iff.mpr ⟨isRegularCF_cons_iff.mpr ⟨hpos, fun _ ↦ by simp⟩,
      by simp [evalCF_cons_cons, evalCF_singleton]; norm_num⟩
  have hf3 := (regularCF_fold_of_two_le (l := [4, 2]) (by simp) hpos (by simp) (by simp)
    (b := 3) (by omega)).2.2.2
  have hf1 := (regularCF_fold_one (l := [4, 2]) (by simp) hpos (by simp) (by simp)).2.2.2
  have ha : (continuant (0 :: ([4, 2] : List ℤ))).toNat = 2 := by
    simp [continuant_cons_cons, continuant_singleton]
  have hq : (continuant ([4, 2] : List ℤ)).toNat = 9 := by
    simp [continuant_cons_cons, continuant_singleton]
  rw [ha, hq] at hf3 hf1; norm_num at hf3 hf1
  exact ⟨h29, hf3, hf1⟩

/-- Positive and negative witnesses for `IsFoldableTail`: `[2, 1, 2]` satisfies
`IsFoldableTail 2 3`, whereas `[1, 3]` fails `IsFoldableTail 2 3` at its leading entry. -/
theorem isFoldableTail_witness :
    IsFoldableTail 2 3 [2, 1, 2] ∧ ¬ IsFoldableTail 2 3 [1, 3] := by
  refine ⟨⟨by simp, fun x hx ↦ ?_, fun _ ↦ by simp⟩, fun h ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · have h2 := (h.2.2 (List.cons_ne_nil 1 [3])).1; simp at h2

/-- Sharpness witness for `b ≥ 1` in `evalCF_folding_rat`: at `2 / 9 = [0, 4, 2]` and `b = 0`,
`[0, 4, 2, -1, 1, 1, 4]` evaluates to `0 ≠ 2 / 9` via totalized zero inversion. -/
theorem evalCF_folding_zero_sharpness_witness :
    evalCF (([0, 4, 2, -1, 1, 1, 4] : List ℤ).map (Int.cast : ℤ → ℚ)) = 0 ∧
      (0 : ℚ) ≠ 2 / 9 := by
  refine ⟨?_, by norm_num⟩
  simp only [List.map_cons, List.map_nil, evalCF_cons_cons, evalCF_singleton]; norm_num

end Witnesses

end GenContFract
