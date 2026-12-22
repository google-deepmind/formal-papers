module

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# Framed Permutations and Combinatorial Josuat-Vergès Polynomials

This module formalizes top-framed and zero-top-framed value words of permutations on `Fin n`, the
resulting interior double-ascent, double-descent, valley, and peak classifications, their four-way
partition and linear telescoping identities, and Josuat-Vergès' combinatorial interpretations and
largest-element gap-insertion recurrences for Hoffman's derivative polynomials. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Equiv.Perm.topFramedVal`, `PaperLib.Equiv.Perm.zeroTopFramedVal`: framed value words
  `Fin (n + 2) → ℕ` prepending `n + 1` or `0` at `0`, shifting interior values of
  `σ : Perm (Fin n)` into `{1, ..., n}`, and appending `n + 1` at `n + 1`.
* `PaperLib.Equiv.Perm.IsTopDoubleAscent`, `PaperLib.Equiv.Perm.IsTopDoubleDescent`,
  `PaperLib.Equiv.Perm.IsTopValley`, `PaperLib.Equiv.Perm.IsTopPeak`,
  `PaperLib.Equiv.Perm.topDoubleAscentSet`, `PaperLib.Equiv.Perm.topDoubleDescentSet`,
  `PaperLib.Equiv.Perm.topValleySet`, `PaperLib.Equiv.Perm.topPeakSet`,
  `PaperLib.Equiv.Perm.topDoubleAscents`, `PaperLib.Equiv.Perm.topDoubleDescents`,
  `PaperLib.Equiv.Perm.topValleys`, `PaperLib.Equiv.Perm.topPeaks`,
  `PaperLib.Equiv.Perm.topDoubleMonotone`: interior run, valley, and peak predicates, finsets,
  and counts under `(n + 1, n + 1)`-framing.
* `PaperLib.Equiv.Perm.IsZeroTopDoubleAscent`, `PaperLib.Equiv.Perm.IsZeroTopDoubleDescent`,
  `PaperLib.Equiv.Perm.IsZeroTopValley`, `PaperLib.Equiv.Perm.IsZeroTopPeak`,
  `PaperLib.Equiv.Perm.zeroTopDoubleAscentSet`, `PaperLib.Equiv.Perm.zeroTopDoubleDescentSet`,
  `PaperLib.Equiv.Perm.zeroTopValleySet`, `PaperLib.Equiv.Perm.zeroTopPeakSet`,
  `PaperLib.Equiv.Perm.zeroTopDoubleAscents`, `PaperLib.Equiv.Perm.zeroTopDoubleDescents`,
  `PaperLib.Equiv.Perm.zeroTopValleys`, `PaperLib.Equiv.Perm.zeroTopPeaks`,
  `PaperLib.Equiv.Perm.zeroTopDoubleMonotone`: interior run, valley, and peak predicates,
  finsets, and counts under `(0, n + 1)`-framing.
* `PaperLib.Equiv.Perm.josuatVergesP`, `PaperLib.Equiv.Perm.josuatVergesQ`: combinatorial
  Josuat-Vergès polynomials in `Polynomial ℤ`.

## Main results

* `PaperLib.Equiv.Perm.union_topFramedSets`, `PaperLib.Equiv.Perm.sum_topFramedCounts`,
  `PaperLib.Equiv.Perm.topValleys_eq_topPeaks_add_one`,
  `PaperLib.Equiv.Perm.two_mul_topValleys_add_topDoubleMonotone`,
  `PaperLib.Equiv.Perm.topValleys_zero`, `PaperLib.Equiv.Perm.topPeaks_zero`: four-way partition
  and linear counting identities under `(n + 1, n + 1)`-framing, with sharpness at `n = 0`.
* `PaperLib.Equiv.Perm.union_zeroTopFramedSets`, `PaperLib.Equiv.Perm.sum_zeroTopFramedCounts`,
  `PaperLib.Equiv.Perm.zeroTopValleys_eq_zeroTopPeaks`,
  `PaperLib.Equiv.Perm.two_mul_zeroTopValleys_add_zeroTopDoubleMonotone`: four-way partition and
  linear counting identities under `(0, n + 1)`-framing.
* `PaperLib.Equiv.Perm.josuatVergesP_succ`, `PaperLib.Equiv.Perm.josuatVergesQ_succ`,
  `PaperLib.Equiv.Perm.eval_zero_josuatVergesP`, `PaperLib.Equiv.Perm.eval_zero_josuatVergesQ`,
  `PaperLib.Equiv.Perm.eval_zero_josuatVergesP_add_josuatVergesQ`: largest-element insertion
  differential recurrences and constant-term evaluations in terms of `Nat.eulerZigzag`.

## References

* J. Françon and G. Viennot (1979), *Permutations selon leurs pics, creux, doubles montées et
  double descentes, nombres d'euler et nombres de Genocchi*, Discrete Math.,
  doi:10.1016/0012-365x(79)90182-1.
* D. Foata and V. Strehl (1974), *Rearrangements of the symmetric group and enumerative properties
  of the tangent and secant numbers*, Math. Z., doi:10.1007/bf01237393.
* M. E. Hoffman (1995), *Derivative Polynomials For Tangent and Secant*, Amer. Math. Monthly,
  doi:10.1080/00029890.1995.11990528.
* R. P. Stanley (1999), *Enumerative Combinatorics*, Vol. 2, Cambridge University Press,
  doi:10.1017/cbo9780511609589.
* R. P. Stanley (2010), *A survey of alternating permutations*, Contemp. Math.,
  doi:10.1090/conm/531/10466.
* Qiongqiong Pan, *A new combinatorial formula for alternating descent polynomials*,
  arXiv:2207.06212 (2022) (CC BY 4.0).
-/

public section

open Equiv Equiv.Perm

namespace PaperLib.Equiv.Perm

/-! ### Framed value words -/

section FramedWords

/-- Top-framed value word of `σ : Perm (Fin n)` on `Fin (n + 2)`, mapping `0 ↦ n + 1`,
`n + 1 ↦ n + 1`, and each interior index `1 ≤ i ≤ n` to `(σ (i - 1)).val + 1`. -/
@[expose] def topFramedVal {n : ℕ} (σ : Perm (Fin n)) (i : Fin (n + 2)) : ℕ :=
  if h0 : i.val = 0 then n + 1
  else if hn : i.val = n + 1 then n + 1
  else (σ ⟨i.val - 1, by omega⟩).val + 1

theorem topFramedVal_def {n : ℕ} (σ : Perm (Fin n)) (i : Fin (n + 2)) :
    topFramedVal σ i =
      if h0 : i.val = 0 then n + 1
      else if hn : i.val = n + 1 then n + 1
      else (σ ⟨i.val - 1, by omega⟩).val + 1 := rfl

@[simp, grind =] theorem topFramedVal_zero {n : ℕ} (σ : Perm (Fin n)) :
    topFramedVal σ 0 = n + 1 := by simp [topFramedVal_def]
@[simp, grind =] theorem topFramedVal_last {n : ℕ} (σ : Perm (Fin n)) :
    topFramedVal σ (Fin.last (n + 1)) = n + 1 := by simp [topFramedVal_def]

@[simp, grind =] theorem topFramedVal_mk_add_one {n : ℕ} (σ : Perm (Fin n)) (k : Fin n)
    (hk : k.val + 1 < n + 2) :
    topFramedVal σ ⟨k.val + 1, hk⟩ = (σ k).val + 1 := by
  have h0 : k.val + 1 ≠ 0 := by omega
  have hn : k.val + 1 ≠ n + 1 := by omega
  simp only [topFramedVal_def, h0, hn, ↓reduceDIte]
  exact congrArg (fun x : Fin n ↦ (σ x).val + 1) (Fin.ext (Nat.add_sub_cancel k.val 1))

@[simp, grind =] theorem topFramedVal_castSucc_succ {n : ℕ} (σ : Perm (Fin n)) (k : Fin n) :
    topFramedVal σ k.castSucc.succ = (σ k).val + 1 :=
  topFramedVal_mk_add_one σ k (by omega)

/-- Zero-top-framed value word of `σ : Perm (Fin n)` on `Fin (n + 2)`, mapping `0 ↦ 0`,
`n + 1 ↦ n + 1`, and each interior index `1 ≤ i ≤ n` to `(σ (i - 1)).val + 1`. -/
@[expose] def zeroTopFramedVal {n : ℕ} (σ : Perm (Fin n)) (i : Fin (n + 2)) : ℕ :=
  if h0 : i.val = 0 then 0
  else if hn : i.val = n + 1 then n + 1
  else (σ ⟨i.val - 1, by omega⟩).val + 1

theorem zeroTopFramedVal_def {n : ℕ} (σ : Perm (Fin n)) (i : Fin (n + 2)) :
    zeroTopFramedVal σ i =
      if h0 : i.val = 0 then 0
      else if hn : i.val = n + 1 then n + 1
      else (σ ⟨i.val - 1, by omega⟩).val + 1 := rfl

@[simp, grind =] theorem zeroTopFramedVal_zero {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopFramedVal σ 0 = 0 := by simp [zeroTopFramedVal_def]
@[simp, grind =] theorem zeroTopFramedVal_last {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopFramedVal σ (Fin.last (n + 1)) = n + 1 := by simp [zeroTopFramedVal_def]

@[simp, grind =] theorem zeroTopFramedVal_mk_add_one {n : ℕ} (σ : Perm (Fin n)) (k : Fin n)
    (hk : k.val + 1 < n + 2) :
    zeroTopFramedVal σ ⟨k.val + 1, hk⟩ = (σ k).val + 1 := by
  have h0 : k.val + 1 ≠ 0 := by omega
  have hn : k.val + 1 ≠ n + 1 := by omega
  simp only [zeroTopFramedVal_def, h0, hn, ↓reduceDIte]
  exact congrArg (fun x : Fin n ↦ (σ x).val + 1) (Fin.ext (Nat.add_sub_cancel k.val 1))

@[simp, grind =] theorem zeroTopFramedVal_castSucc_succ {n : ℕ} (σ : Perm (Fin n)) (k : Fin n) :
    zeroTopFramedVal σ k.castSucc.succ = (σ k).val + 1 :=
  zeroTopFramedVal_mk_add_one σ k (by omega)

end FramedWords

/-! ### Interior position classification under `(n + 1, n + 1)` and `(0, n + 1)` framings -/

section Classification

/-- Interior index `i : Fin n` is a top-framed double ascent (`w(i) < w(i + 1) < w(i + 2)`). -/
@[expose] def IsTopDoubleAscent {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  topFramedVal σ ⟨i.val, by omega⟩ < topFramedVal σ ⟨i.val + 1, by omega⟩ ∧
    topFramedVal σ ⟨i.val + 1, by omega⟩ < topFramedVal σ ⟨i.val + 2, by omega⟩
@[simp, grind =] theorem isTopDoubleAscent_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsTopDoubleAscent σ i ↔
      topFramedVal σ ⟨i.val, by omega⟩ < topFramedVal σ ⟨i.val + 1, by omega⟩ ∧
        topFramedVal σ ⟨i.val + 1, by omega⟩ < topFramedVal σ ⟨i.val + 2, by omega⟩ := Iff.rfl

/-- Interior index `i : Fin n` is a top-framed double descent (`w(i) > w(i + 1) > w(i + 2)`). -/
@[expose] def IsTopDoubleDescent {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  topFramedVal σ ⟨i.val + 1, by omega⟩ < topFramedVal σ ⟨i.val, by omega⟩ ∧
    topFramedVal σ ⟨i.val + 2, by omega⟩ < topFramedVal σ ⟨i.val + 1, by omega⟩
@[simp, grind =] theorem isTopDoubleDescent_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsTopDoubleDescent σ i ↔
      topFramedVal σ ⟨i.val + 1, by omega⟩ < topFramedVal σ ⟨i.val, by omega⟩ ∧
        topFramedVal σ ⟨i.val + 2, by omega⟩ < topFramedVal σ ⟨i.val + 1, by omega⟩ := Iff.rfl

/-- Interior index `i : Fin n` is a top-framed valley (`w(i) > w(i + 1) < w(i + 2)`). -/
@[expose] def IsTopValley {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  topFramedVal σ ⟨i.val + 1, by omega⟩ < topFramedVal σ ⟨i.val, by omega⟩ ∧
    topFramedVal σ ⟨i.val + 1, by omega⟩ < topFramedVal σ ⟨i.val + 2, by omega⟩
@[simp, grind =] theorem isTopValley_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsTopValley σ i ↔
      topFramedVal σ ⟨i.val + 1, by omega⟩ < topFramedVal σ ⟨i.val, by omega⟩ ∧
        topFramedVal σ ⟨i.val + 1, by omega⟩ < topFramedVal σ ⟨i.val + 2, by omega⟩ := Iff.rfl

/-- Interior index `i : Fin n` is a top-framed peak (`w(i) < w(i + 1) > w(i + 2)`). -/
@[expose] def IsTopPeak {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  topFramedVal σ ⟨i.val, by omega⟩ < topFramedVal σ ⟨i.val + 1, by omega⟩ ∧
    topFramedVal σ ⟨i.val + 2, by omega⟩ < topFramedVal σ ⟨i.val + 1, by omega⟩
@[simp, grind =] theorem isTopPeak_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsTopPeak σ i ↔
      topFramedVal σ ⟨i.val, by omega⟩ < topFramedVal σ ⟨i.val + 1, by omega⟩ ∧
        topFramedVal σ ⟨i.val + 2, by omega⟩ < topFramedVal σ ⟨i.val + 1, by omega⟩ := Iff.rfl

/-- Computable decidability of `IsTopDoubleAscent`. -/
instance instDecidableIsTopDoubleAscent {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (IsTopDoubleAscent σ i) := inferInstanceAs (Decidable (_ ∧ _))
/-- Computable decidability of `IsTopDoubleDescent`. -/
instance instDecidableIsTopDoubleDescent {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (IsTopDoubleDescent σ i) := inferInstanceAs (Decidable (_ ∧ _))
/-- Computable decidability of `IsTopValley`. -/
instance instDecidableIsTopValley {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (IsTopValley σ i) := inferInstanceAs (Decidable (_ ∧ _))
/-- Computable decidability of `IsTopPeak`. -/
instance instDecidableIsTopPeak {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (IsTopPeak σ i) := inferInstanceAs (Decidable (_ ∧ _))

/-- Finset of top-framed double-ascent positions of `σ : Perm (Fin n)`. -/
@[expose] def topDoubleAscentSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsTopDoubleAscent σ)
theorem topDoubleAscentSet_def {n : ℕ} (σ : Perm (Fin n)) :
    topDoubleAscentSet σ = Finset.univ.filter (IsTopDoubleAscent σ) := rfl
@[simp, grind =] theorem mem_topDoubleAscentSet_iff {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} :
    i ∈ topDoubleAscentSet σ ↔ IsTopDoubleAscent σ i := by simp [topDoubleAscentSet_def]

/-- Finset of top-framed double-descent positions of `σ : Perm (Fin n)`. -/
@[expose] def topDoubleDescentSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsTopDoubleDescent σ)
theorem topDoubleDescentSet_def {n : ℕ} (σ : Perm (Fin n)) :
    topDoubleDescentSet σ = Finset.univ.filter (IsTopDoubleDescent σ) := rfl
@[simp, grind =] theorem mem_topDoubleDescentSet_iff {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} :
    i ∈ topDoubleDescentSet σ ↔ IsTopDoubleDescent σ i := by simp [topDoubleDescentSet_def]

/-- Finset of top-framed valley positions of `σ : Perm (Fin n)`. -/
@[expose] def topValleySet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsTopValley σ)
theorem topValleySet_def {n : ℕ} (σ : Perm (Fin n)) :
    topValleySet σ = Finset.univ.filter (IsTopValley σ) := rfl
@[simp, grind =] theorem mem_topValleySet_iff {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} :
    i ∈ topValleySet σ ↔ IsTopValley σ i := by simp [topValleySet_def]

/-- Finset of top-framed peak positions of `σ : Perm (Fin n)`. -/
@[expose] def topPeakSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsTopPeak σ)
theorem topPeakSet_def {n : ℕ} (σ : Perm (Fin n)) :
    topPeakSet σ = Finset.univ.filter (IsTopPeak σ) := rfl
@[simp, grind =] theorem mem_topPeakSet_iff {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} :
    i ∈ topPeakSet σ ↔ IsTopPeak σ i := by simp [topPeakSet_def]

/-- Number of top-framed double ascents of `σ : Perm (Fin n)`. -/
@[expose] def topDoubleAscents {n : ℕ} (σ : Perm (Fin n)) : ℕ := (topDoubleAscentSet σ).card
theorem topDoubleAscents_def {n : ℕ} (σ : Perm (Fin n)) :
    topDoubleAscents σ = (topDoubleAscentSet σ).card := rfl

/-- Number of top-framed double descents of `σ : Perm (Fin n)`. -/
@[expose] def topDoubleDescents {n : ℕ} (σ : Perm (Fin n)) : ℕ := (topDoubleDescentSet σ).card
theorem topDoubleDescents_def {n : ℕ} (σ : Perm (Fin n)) :
    topDoubleDescents σ = (topDoubleDescentSet σ).card := rfl

/-- Number of top-framed valleys of `σ : Perm (Fin n)`. -/
@[expose] def topValleys {n : ℕ} (σ : Perm (Fin n)) : ℕ := (topValleySet σ).card
theorem topValleys_def {n : ℕ} (σ : Perm (Fin n)) : topValleys σ = (topValleySet σ).card := rfl

/-- Number of top-framed peaks of `σ : Perm (Fin n)`. -/
@[expose] def topPeaks {n : ℕ} (σ : Perm (Fin n)) : ℕ := (topPeakSet σ).card
theorem topPeaks_def {n : ℕ} (σ : Perm (Fin n)) : topPeaks σ = (topPeakSet σ).card := rfl

/-- Total number of top-framed double-monotone positions (`da + dd`) of `σ : Perm (Fin n)`. -/
@[expose] def topDoubleMonotone {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  topDoubleAscents σ + topDoubleDescents σ
theorem topDoubleMonotone_def {n : ℕ} (σ : Perm (Fin n)) :
    topDoubleMonotone σ = topDoubleAscents σ + topDoubleDescents σ := rfl

/-- Interior index `i : Fin n` is a zero-top-framed double ascent (`w(i) < w(i + 1) < w(i + 2)`). -/
@[expose] def IsZeroTopDoubleAscent {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  zeroTopFramedVal σ ⟨i.val, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ ∧
    zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 2, by omega⟩
@[simp, grind =] theorem isZeroTopDoubleAscent_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsZeroTopDoubleAscent σ i ↔
      zeroTopFramedVal σ ⟨i.val, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ ∧
        zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 2, by omega⟩ :=
  Iff.rfl

/-- Interior index `i : Fin n` is a zero-top-framed double descent
(`w(i) > w(i + 1) > w(i + 2)`). -/
@[expose] def IsZeroTopDoubleDescent {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ < zeroTopFramedVal σ ⟨i.val, by omega⟩ ∧
    zeroTopFramedVal σ ⟨i.val + 2, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 1, by omega⟩
@[simp, grind =] theorem isZeroTopDoubleDescent_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsZeroTopDoubleDescent σ i ↔
      zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ < zeroTopFramedVal σ ⟨i.val, by omega⟩ ∧
        zeroTopFramedVal σ ⟨i.val + 2, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ :=
  Iff.rfl

/-- Interior index `i : Fin n` is a zero-top-framed valley (`w(i) > w(i + 1) < w(i + 2)`). -/
@[expose] def IsZeroTopValley {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ < zeroTopFramedVal σ ⟨i.val, by omega⟩ ∧
    zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 2, by omega⟩
@[simp, grind =] theorem isZeroTopValley_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsZeroTopValley σ i ↔
      zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ < zeroTopFramedVal σ ⟨i.val, by omega⟩ ∧
        zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 2, by omega⟩ :=
  Iff.rfl

/-- Interior index `i : Fin n` is a zero-top-framed peak (`w(i) < w(i + 1) > w(i + 2)`). -/
@[expose] def IsZeroTopPeak {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  zeroTopFramedVal σ ⟨i.val, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ ∧
    zeroTopFramedVal σ ⟨i.val + 2, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 1, by omega⟩
@[simp, grind =] theorem isZeroTopPeak_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsZeroTopPeak σ i ↔
      zeroTopFramedVal σ ⟨i.val, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ ∧
        zeroTopFramedVal σ ⟨i.val + 2, by omega⟩ < zeroTopFramedVal σ ⟨i.val + 1, by omega⟩ :=
  Iff.rfl

/-- Computable decidability of `IsZeroTopDoubleAscent`. -/
instance instDecidableIsZeroTopDoubleAscent {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (IsZeroTopDoubleAscent σ i) := inferInstanceAs (Decidable (_ ∧ _))
/-- Computable decidability of `IsZeroTopDoubleDescent`. -/
instance instDecidableIsZeroTopDoubleDescent {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (IsZeroTopDoubleDescent σ i) := inferInstanceAs (Decidable (_ ∧ _))
/-- Computable decidability of `IsZeroTopValley`. -/
instance instDecidableIsZeroTopValley {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (IsZeroTopValley σ i) := inferInstanceAs (Decidable (_ ∧ _))
/-- Computable decidability of `IsZeroTopPeak`. -/
instance instDecidableIsZeroTopPeak {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    Decidable (IsZeroTopPeak σ i) := inferInstanceAs (Decidable (_ ∧ _))

/-- Finset of zero-top-framed double-ascent positions of `σ : Perm (Fin n)`. -/
@[expose] def zeroTopDoubleAscentSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsZeroTopDoubleAscent σ)
theorem zeroTopDoubleAscentSet_def {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleAscentSet σ = Finset.univ.filter (IsZeroTopDoubleAscent σ) := rfl
@[simp, grind =] theorem mem_zeroTopDoubleAscentSet_iff {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} :
    i ∈ zeroTopDoubleAscentSet σ ↔ IsZeroTopDoubleAscent σ i := by
  simp [zeroTopDoubleAscentSet_def]

/-- Finset of zero-top-framed double-descent positions of `σ : Perm (Fin n)`. -/
@[expose] def zeroTopDoubleDescentSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsZeroTopDoubleDescent σ)
theorem zeroTopDoubleDescentSet_def {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleDescentSet σ = Finset.univ.filter (IsZeroTopDoubleDescent σ) := rfl
@[simp, grind =] theorem mem_zeroTopDoubleDescentSet_iff {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} :
    i ∈ zeroTopDoubleDescentSet σ ↔ IsZeroTopDoubleDescent σ i := by
  simp [zeroTopDoubleDescentSet_def]

/-- Finset of zero-top-framed valley positions of `σ : Perm (Fin n)`. -/
@[expose] def zeroTopValleySet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsZeroTopValley σ)
theorem zeroTopValleySet_def {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopValleySet σ = Finset.univ.filter (IsZeroTopValley σ) := rfl
@[simp, grind =] theorem mem_zeroTopValleySet_iff {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} :
    i ∈ zeroTopValleySet σ ↔ IsZeroTopValley σ i := by simp [zeroTopValleySet_def]

/-- Finset of zero-top-framed peak positions of `σ : Perm (Fin n)`. -/
@[expose] def zeroTopPeakSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsZeroTopPeak σ)
theorem zeroTopPeakSet_def {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopPeakSet σ = Finset.univ.filter (IsZeroTopPeak σ) := rfl
@[simp, grind =] theorem mem_zeroTopPeakSet_iff {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} :
    i ∈ zeroTopPeakSet σ ↔ IsZeroTopPeak σ i := by simp [zeroTopPeakSet_def]

/-- Number of zero-top-framed double ascents of `σ : Perm (Fin n)`. -/
@[expose] def zeroTopDoubleAscents {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  (zeroTopDoubleAscentSet σ).card
theorem zeroTopDoubleAscents_def {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleAscents σ = (zeroTopDoubleAscentSet σ).card := rfl

/-- Number of zero-top-framed double descents of `σ : Perm (Fin n)`. -/
@[expose] def zeroTopDoubleDescents {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  (zeroTopDoubleDescentSet σ).card
theorem zeroTopDoubleDescents_def {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleDescents σ = (zeroTopDoubleDescentSet σ).card := rfl

/-- Number of zero-top-framed valleys of `σ : Perm (Fin n)`. -/
@[expose] def zeroTopValleys {n : ℕ} (σ : Perm (Fin n)) : ℕ := (zeroTopValleySet σ).card
theorem zeroTopValleys_def {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopValleys σ = (zeroTopValleySet σ).card := rfl

/-- Number of zero-top-framed peaks of `σ : Perm (Fin n)`. -/
@[expose] def zeroTopPeaks {n : ℕ} (σ : Perm (Fin n)) : ℕ := (zeroTopPeakSet σ).card
theorem zeroTopPeaks_def {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopPeaks σ = (zeroTopPeakSet σ).card := rfl

/-- Total number of zero-top-framed double-monotone positions (`da + dd`) of `σ : Perm (Fin n)`. -/
@[expose] def zeroTopDoubleMonotone {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  zeroTopDoubleAscents σ + zeroTopDoubleDescents σ
theorem zeroTopDoubleMonotone_def {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleMonotone σ = zeroTopDoubleAscents σ + zeroTopDoubleDescents σ := rfl

end Classification

/-! ### Private binary step-word infrastructure -/

section StepWord

private def bDASet {n : ℕ} (s : Fin (n + 1) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ s i.castSucc = true ∧ s i.succ = true
private def bDDSet {n : ℕ} (s : Fin (n + 1) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ s i.castSucc = false ∧ s i.succ = false
private def bValSet {n : ℕ} (s : Fin (n + 1) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ s i.castSucc = false ∧ s i.succ = true
private def bPkSet {n : ℕ} (s : Fin (n + 1) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ s i.castSucc = true ∧ s i.succ = false
private def bDMSet {n : ℕ} (s : Fin (n + 1) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ s i.castSucc = s i.succ

private lemma disjoint_bDASet_bDDSet {n : ℕ} (s : Fin (n + 1) → Bool) :
    _root_.Disjoint (bDASet s) (bDDSet s) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp_all [bDASet, bDDSet]
private lemma disjoint_bDASet_bValSet {n : ℕ} (s : Fin (n + 1) → Bool) :
    _root_.Disjoint (bDASet s) (bValSet s) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp_all [bDASet, bValSet]
private lemma disjoint_bDASet_bPkSet {n : ℕ} (s : Fin (n + 1) → Bool) :
    _root_.Disjoint (bDASet s) (bPkSet s) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp_all [bDASet, bPkSet]
private lemma disjoint_bDDSet_bValSet {n : ℕ} (s : Fin (n + 1) → Bool) :
    _root_.Disjoint (bDDSet s) (bValSet s) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp_all [bDDSet, bValSet]
private lemma disjoint_bDDSet_bPkSet {n : ℕ} (s : Fin (n + 1) → Bool) :
    _root_.Disjoint (bDDSet s) (bPkSet s) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp_all [bDDSet, bPkSet]
private lemma disjoint_bValSet_bPkSet {n : ℕ} (s : Fin (n + 1) → Bool) :
    _root_.Disjoint (bValSet s) (bPkSet s) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp_all [bValSet, bPkSet]

private lemma union_bSets {n : ℕ} (s : Fin (n + 1) → Bool) :
    bDASet s ∪ bDDSet s ∪ bValSet s ∪ bPkSet s = Finset.univ := by
  ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
    bDASet, bDDSet, bValSet, bPkSet]; cases s i.castSucc <;> cases s i.succ <;> simp

private lemma card_bDASet_add_card_bDDSet {n : ℕ} (s : Fin (n + 1) → Bool) :
    (bDASet s).card + (bDDSet s).card = (bDMSet s).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_bDASet_bDDSet s)]; refine congrArg Finset.card ?_
  ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, bDASet, bDDSet,
    bDMSet]; cases s i.castSucc <;> cases s i.succ <;> simp

private lemma sum_card_bSets {n : ℕ} (s : Fin (n + 1) → Bool) :
    (bDASet s).card + (bDDSet s).card + (bValSet s).card + (bPkSet s).card = n := by
  have h1 : _root_.Disjoint (bDASet s ∪ bDDSet s) (bValSet s) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_bDASet_bValSet s, disjoint_bDDSet_bValSet s⟩
  have h2 : _root_.Disjoint (bDASet s ∪ bDDSet s ∪ bValSet s) (bPkSet s) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨disjoint_bDASet_bPkSet s, disjoint_bDDSet_bPkSet s⟩,
        disjoint_bValSet_bPkSet s⟩
  rw [← Finset.card_union_of_disjoint (disjoint_bDASet_bDDSet s),
    ← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2, union_bSets,
    Finset.card_fin]

private lemma telescope_fin_sub {n : ℕ} (f : Fin (n + 1) → ℤ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => rw [show (Fin.last 0 : Fin 1) = 0 from rfl, sub_self]; simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc,
      show (∑ x : Fin m, (f x.castSucc.succ - f x.castSucc.castSucc)) =
        ∑ x : Fin m, (f x.succ.castSucc - f x.castSucc.castSucc) from
        Finset.sum_congr rfl fun x _ ↦ by rw [Fin.succ_castSucc],
      ih (fun j : Fin (m + 1) ↦ f j.castSucc), Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma card_bValSet_sub_card_bPkSet {n : ℕ} (s : Fin (n + 1) → Bool) :
    ((bValSet s).card : ℤ) - ((bPkSet s).card : ℤ) =
      ((s (Fin.last n)).toNat : ℤ) - ((s 0).toNat : ℤ) := by
  rw [← telescope_fin_sub (fun j : Fin (n + 1) ↦ ((s j).toNat : ℤ))]
  have hpt : ∀ i : Fin n,
      ((s i.succ).toNat : ℤ) - ((s i.castSucc).toNat : ℤ) =
        (if i ∈ bValSet s then (1 : ℤ) else 0) - (if i ∈ bPkSet s then (1 : ℤ) else 0) := by
    intro i
    simp only [bValSet, bPkSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases s i.castSucc <;> cases s i.succ <;> simp
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]; simp

private def framedVal {n : ℕ} (left : ℕ) (σ : Perm (Fin n)) (i : Fin (n + 2)) : ℕ :=
  if h0 : i.val = 0 then left
  else if hn : i.val = n + 1 then n + 1
  else (σ ⟨i.val - 1, by omega⟩).val + 1

private def framedStep {n : ℕ} (left : ℕ) (σ : Perm (Fin n)) (j : Fin (n + 1)) : Bool :=
  decide (framedVal left σ j.castSucc < framedVal left σ j.succ)

private lemma framedVal_adjacent_ne {n left : ℕ} (hleft : left = 0 ∨ (1 ≤ n ∧ left = n + 1))
    (σ : Perm (Fin n)) (j : Fin (n + 1)) :
    framedVal left σ j.castSucc ≠ framedVal left σ j.succ := by
  dsimp only [framedVal, Fin.val_castSucc, Fin.val_succ]
  by_cases hj0 : j.val = 0
  · by_cases hn0 : n = 0
    · rcases hleft with rfl | ⟨hn, _⟩ <;> [simp [hj0, hn0]; omega]
    · have h2 : 0 + 1 ≠ n + 1 := by omega
      simp only [hj0, Nat.succ_ne_zero, h2, ↓reduceDIte]
      have := (σ ⟨0 + 1 - 1, by omega⟩).isLt; rcases hleft with rfl | ⟨_, rfl⟩ <;> omega
  · by_cases hjn : j.val = n
    · have h1 : j.val ≠ n + 1 := by omega
      have h3 : j.val + 1 = n + 1 := by omega
      simp only [hj0, h1, Nat.succ_ne_zero, h3, ↓reduceDIte]
      have := (σ ⟨j.val - 1, by omega⟩).isLt; omega
    · have h1 : j.val ≠ n + 1 := by omega
      have h3 : j.val + 1 ≠ n + 1 := by omega
      simp only [hj0, h1, Nat.succ_ne_zero, h3, ↓reduceDIte]; intro heq
      have hinj := congrArg Fin.val (σ.injective (Fin.ext (Nat.add_right_cancel heq)))
      dsimp only at hinj; omega

private lemma framedStep_eq_true_iff {n : ℕ} (left : ℕ) (σ : Perm (Fin n)) (j : Fin (n + 1)) :
    framedStep left σ j = true ↔ framedVal left σ j.castSucc < framedVal left σ j.succ := by
  simp [framedStep]
private lemma framedStep_eq_false_iff {n left : ℕ}
    (hleft : left = 0 ∨ (1 ≤ n ∧ left = n + 1)) (σ : Perm (Fin n)) (j : Fin (n + 1)) :
    framedStep left σ j = false ↔ framedVal left σ j.succ < framedVal left σ j.castSucc := by
  rw [framedStep, decide_eq_false_iff_not, not_lt]
  exact ⟨fun h ↦ lt_of_le_of_ne h (framedVal_adjacent_ne hleft σ j).symm, le_of_lt⟩

private lemma topStep_zero {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    framedStep (n + 1) σ 0 = false := by
  rw [framedStep_eq_false_iff (Or.inr ⟨hn, rfl⟩)]; dsimp only [framedVal]
  have h1 : (0 : Fin (n + 1)).succ.val ≠ 0 := by simp
  have h2 : (0 : Fin (n + 1)).succ.val ≠ n + 1 := by simp only [Fin.val_succ, Fin.val_zero]; omega
  simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceDIte, h1, h2]
  exact Nat.add_lt_add_right (σ _).isLt 1

private lemma zeroTopStep_zero {n : ℕ} (σ : Perm (Fin n)) :
    framedStep 0 σ 0 = true := by
  rw [framedStep_eq_true_iff]; dsimp only [framedVal]
  by_cases hn : n = 0; · simp [hn]
  · have h1 : (0 : Fin (n + 1)).succ.val ≠ 0 := by simp
    have h2 : (0 : Fin (n + 1)).succ.val ≠ n + 1 := by simp only [Fin.val_succ, Fin.val_zero]; omega
    simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceDIte, h1, h2]; omega

private lemma framedStep_last {n left : ℕ} (hleft : left = 0 ∨ (1 ≤ n ∧ left = n + 1))
    (σ : Perm (Fin n)) : framedStep left σ (Fin.last n) = true := by
  rw [framedStep_eq_true_iff]; dsimp only [framedVal]
  by_cases hn : n = 0
  · rcases hleft with rfl | ⟨hn1, _⟩ <;> [simp [hn]; omega]
  · have h1 : (Fin.last n).castSucc.val ≠ 0 := by simp [hn]
    have h2 : (Fin.last n).castSucc.val ≠ n + 1 := by simp
    have h4 : (Fin.last n).succ.val = n + 1 := by simp
    simp only [h1, h2, h4, Nat.succ_ne_zero, ↓reduceDIte]; exact Nat.add_lt_add_right (σ _).isLt 1

private lemma topSets_eq_bSets {n : ℕ} (σ : Perm (Fin n)) :
    topDoubleAscentSet σ = bDASet (framedStep (n + 1) σ) ∧
      topDoubleDescentSet σ = bDDSet (framedStep (n + 1) σ) ∧
      topValleySet σ = bValSet (framedStep (n + 1) σ) ∧
      topPeakSet σ = bPkSet (framedStep (n + 1) σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> (have hn : 1 ≤ n := by have := i.isLt; omega)
  · simp only [mem_topDoubleAscentSet_iff, isTopDoubleAscent_iff, bDASet, Finset.mem_filter,
      Finset.mem_univ, true_and, framedStep_eq_true_iff]; rfl
  · simp only [mem_topDoubleDescentSet_iff, isTopDoubleDescent_iff, bDDSet, Finset.mem_filter,
      Finset.mem_univ, true_and, framedStep_eq_false_iff (Or.inr ⟨hn, rfl⟩)]; rfl
  · simp only [mem_topValleySet_iff, isTopValley_iff, bValSet, Finset.mem_filter, Finset.mem_univ,
      true_and, framedStep_eq_false_iff (Or.inr ⟨hn, rfl⟩), framedStep_eq_true_iff]; rfl
  · simp only [mem_topPeakSet_iff, isTopPeak_iff, bPkSet, Finset.mem_filter, Finset.mem_univ,
      true_and, framedStep_eq_true_iff, framedStep_eq_false_iff (Or.inr ⟨hn, rfl⟩)]; rfl

private lemma zeroTopSets_eq_bSets {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleAscentSet σ = bDASet (framedStep 0 σ) ∧
      zeroTopDoubleDescentSet σ = bDDSet (framedStep 0 σ) ∧
      zeroTopValleySet σ = bValSet (framedStep 0 σ) ∧
      zeroTopPeakSet σ = bPkSet (framedStep 0 σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i
  · simp only [mem_zeroTopDoubleAscentSet_iff, isZeroTopDoubleAscent_iff, bDASet, Finset.mem_filter,
      Finset.mem_univ, true_and, framedStep_eq_true_iff]; rfl
  · simp only [mem_zeroTopDoubleDescentSet_iff, isZeroTopDoubleDescent_iff, bDDSet,
      Finset.mem_filter, Finset.mem_univ, true_and, framedStep_eq_false_iff (Or.inl rfl)]; rfl
  · simp only [mem_zeroTopValleySet_iff, isZeroTopValley_iff, bValSet, Finset.mem_filter,
      Finset.mem_univ, true_and, framedStep_eq_false_iff (Or.inl rfl), framedStep_eq_true_iff]; rfl
  · simp only [mem_zeroTopPeakSet_iff, isZeroTopPeak_iff, bPkSet, Finset.mem_filter,
      Finset.mem_univ, true_and, framedStep_eq_true_iff, framedStep_eq_false_iff (Or.inl rfl)]; rfl

private lemma topDoubleMonotone_eq_card_bDMSet {n : ℕ} (σ : Perm (Fin n)) :
    topDoubleMonotone σ = (bDMSet (framedStep (n + 1) σ)).card := by
  rcases topSets_eq_bSets σ with ⟨h1, h2, _, _⟩
  rw [topDoubleMonotone_def, topDoubleAscents_def, topDoubleDescents_def, h1, h2,
    card_bDASet_add_card_bDDSet]

private lemma zeroTopDoubleMonotone_eq_card_bDMSet {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleMonotone σ = (bDMSet (framedStep 0 σ)).card := by
  rcases zeroTopSets_eq_bSets σ with ⟨h1, h2, _, _⟩
  rw [zeroTopDoubleMonotone_def, zeroTopDoubleAscents_def, zeroTopDoubleDescents_def, h1, h2,
    card_bDASet_add_card_bDDSet]

end StepWord

/-! ### Partition and linear counting identities -/

section CountingIdentities

/-- Disjointness of `topDoubleAscentSet` and `topDoubleDescentSet`. -/
theorem disjoint_topDoubleAscentSet_topDoubleDescentSet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (topDoubleAscentSet σ) (topDoubleDescentSet σ) := by
  rcases topSets_eq_bSets σ with ⟨h1, h2, _, _⟩; rw [h1, h2]; exact disjoint_bDASet_bDDSet _
/-- Disjointness of `topDoubleAscentSet` and `topValleySet`. -/
theorem disjoint_topDoubleAscentSet_topValleySet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (topDoubleAscentSet σ) (topValleySet σ) := by
  rcases topSets_eq_bSets σ with ⟨h1, _, h3, _⟩; rw [h1, h3]; exact disjoint_bDASet_bValSet _
/-- Disjointness of `topDoubleAscentSet` and `topPeakSet`. -/
theorem disjoint_topDoubleAscentSet_topPeakSet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (topDoubleAscentSet σ) (topPeakSet σ) := by
  rcases topSets_eq_bSets σ with ⟨h1, _, _, h4⟩; rw [h1, h4]; exact disjoint_bDASet_bPkSet _
/-- Disjointness of `topDoubleDescentSet` and `topValleySet`. -/
theorem disjoint_topDoubleDescentSet_topValleySet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (topDoubleDescentSet σ) (topValleySet σ) := by
  rcases topSets_eq_bSets σ with ⟨_, h2, h3, _⟩; rw [h2, h3]; exact disjoint_bDDSet_bValSet _
/-- Disjointness of `topDoubleDescentSet` and `topPeakSet`. -/
theorem disjoint_topDoubleDescentSet_topPeakSet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (topDoubleDescentSet σ) (topPeakSet σ) := by
  rcases topSets_eq_bSets σ with ⟨_, h2, _, h4⟩; rw [h2, h4]; exact disjoint_bDDSet_bPkSet _
/-- Disjointness of `topValleySet` and `topPeakSet`. -/
theorem disjoint_topValleySet_topPeakSet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (topValleySet σ) (topPeakSet σ) := by
  rcases topSets_eq_bSets σ with ⟨_, _, h3, h4⟩; rw [h3, h4]; exact disjoint_bValSet_bPkSet _

/-- The four top-framed position finsets cover `Finset.univ : Finset (Fin n)`. -/
theorem union_topFramedSets {n : ℕ} (σ : Perm (Fin n)) :
    topDoubleAscentSet σ ∪ topDoubleDescentSet σ ∪ topValleySet σ ∪ topPeakSet σ =
      Finset.univ := by
  rcases topSets_eq_bSets σ with ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]; exact union_bSets _

/-- Four-way count partition under `(n + 1, n + 1)`-framing:
`da(σ) + dd(σ) + val(σ) + pk(σ) = n`. -/
theorem sum_topFramedCounts {n : ℕ} (σ : Perm (Fin n)) :
    topDoubleAscents σ + topDoubleDescents σ + topValleys σ + topPeaks σ = n := by
  rcases topSets_eq_bSets σ with ⟨h1, h2, h3, h4⟩
  rw [topDoubleAscents_def, topDoubleDescents_def, topValleys_def, topPeaks_def, h1, h2, h3, h4]
  exact sum_card_bSets _

/-- For `1 ≤ n`, every permutation `σ : Perm (Fin n)` has one more top-framed valley than
top-framed peak: `topValleys σ = topPeaks σ + 1`. -/
theorem topValleys_eq_topPeaks_add_one {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    topValleys σ = topPeaks σ + 1 := by
  rcases topSets_eq_bSets σ with ⟨_, _, h3, h4⟩
  have h := card_bValSet_sub_card_bPkSet (framedStep (n + 1) σ)
  rw [← h3, ← h4, ← topValleys_def, ← topPeaks_def,
    framedStep_last (Or.inr ⟨hn, rfl⟩), topStep_zero hn] at h
  simp only [Bool.toNat_true, Bool.toNat_false] at h; omega

/-- For `1 ≤ n`, every permutation `σ : Perm (Fin n)` satisfies
`2 * topValleys σ + topDoubleMonotone σ = n + 1`. -/
theorem two_mul_topValleys_add_topDoubleMonotone {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    2 * topValleys σ + topDoubleMonotone σ = n + 1 := by
  have hsum := sum_topFramedCounts σ
  have hvp := topValleys_eq_topPeaks_add_one hn σ
  rw [topDoubleMonotone_def]; omega

/-- Sharpness at `n = 0`: `topValleys σ = 0` on `Perm (Fin 0)`. -/
@[simp, grind =] theorem topValleys_zero (σ : Perm (Fin 0)) : topValleys σ = 0 := by
  simp [topValleys_def, topValleySet_def]
/-- Sharpness at `n = 0`: `topPeaks σ = 0` on `Perm (Fin 0)`. -/
@[simp, grind =] theorem topPeaks_zero (σ : Perm (Fin 0)) : topPeaks σ = 0 := by
  simp [topPeaks_def, topPeakSet_def]

/-- Disjointness of `zeroTopDoubleAscentSet` and `zeroTopDoubleDescentSet`. -/
theorem disjoint_zeroTopDoubleAscentSet_zeroTopDoubleDescentSet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (zeroTopDoubleAscentSet σ) (zeroTopDoubleDescentSet σ) := by
  rcases zeroTopSets_eq_bSets σ with ⟨h1, h2, _, _⟩; rw [h1, h2]; exact disjoint_bDASet_bDDSet _
/-- Disjointness of `zeroTopDoubleAscentSet` and `zeroTopValleySet`. -/
theorem disjoint_zeroTopDoubleAscentSet_zeroTopValleySet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (zeroTopDoubleAscentSet σ) (zeroTopValleySet σ) := by
  rcases zeroTopSets_eq_bSets σ with ⟨h1, _, h3, _⟩; rw [h1, h3]; exact disjoint_bDASet_bValSet _
/-- Disjointness of `zeroTopDoubleAscentSet` and `zeroTopPeakSet`. -/
theorem disjoint_zeroTopDoubleAscentSet_zeroTopPeakSet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (zeroTopDoubleAscentSet σ) (zeroTopPeakSet σ) := by
  rcases zeroTopSets_eq_bSets σ with ⟨h1, _, _, h4⟩; rw [h1, h4]; exact disjoint_bDASet_bPkSet _
/-- Disjointness of `zeroTopDoubleDescentSet` and `zeroTopValleySet`. -/
theorem disjoint_zeroTopDoubleDescentSet_zeroTopValleySet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (zeroTopDoubleDescentSet σ) (zeroTopValleySet σ) := by
  rcases zeroTopSets_eq_bSets σ with ⟨_, h2, h3, _⟩; rw [h2, h3]; exact disjoint_bDDSet_bValSet _
/-- Disjointness of `zeroTopDoubleDescentSet` and `zeroTopPeakSet`. -/
theorem disjoint_zeroTopDoubleDescentSet_zeroTopPeakSet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (zeroTopDoubleDescentSet σ) (zeroTopPeakSet σ) := by
  rcases zeroTopSets_eq_bSets σ with ⟨_, h2, _, h4⟩; rw [h2, h4]; exact disjoint_bDDSet_bPkSet _
/-- Disjointness of `zeroTopValleySet` and `zeroTopPeakSet`. -/
theorem disjoint_zeroTopValleySet_zeroTopPeakSet {n : ℕ} (σ : Perm (Fin n)) :
    _root_.Disjoint (zeroTopValleySet σ) (zeroTopPeakSet σ) := by
  rcases zeroTopSets_eq_bSets σ with ⟨_, _, h3, h4⟩; rw [h3, h4]; exact disjoint_bValSet_bPkSet _

/-- The four zero-top-framed position finsets cover `Finset.univ : Finset (Fin n)`. -/
theorem union_zeroTopFramedSets {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleAscentSet σ ∪ zeroTopDoubleDescentSet σ ∪ zeroTopValleySet σ ∪
        zeroTopPeakSet σ = Finset.univ := by
  rcases zeroTopSets_eq_bSets σ with ⟨h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]; exact union_bSets _

/-- Four-way count partition under `(0, n + 1)`-framing:
`da₀(σ) + dd₀(σ) + val₀(σ) + pk₀(σ) = n`. -/
theorem sum_zeroTopFramedCounts {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleAscents σ + zeroTopDoubleDescents σ + zeroTopValleys σ + zeroTopPeaks σ = n := by
  rcases zeroTopSets_eq_bSets σ with ⟨h1, h2, h3, h4⟩
  rw [zeroTopDoubleAscents_def, zeroTopDoubleDescents_def, zeroTopValleys_def, zeroTopPeaks_def,
    h1, h2, h3, h4]
  exact sum_card_bSets _

/-- For every `n : ℕ` and `σ : Perm (Fin n)`, zero-top-framed valleys equal zero-top-framed
peaks: `zeroTopValleys σ = zeroTopPeaks σ`. -/
theorem zeroTopValleys_eq_zeroTopPeaks {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopValleys σ = zeroTopPeaks σ := by
  rcases zeroTopSets_eq_bSets σ with ⟨_, _, h3, h4⟩
  have h := card_bValSet_sub_card_bPkSet (framedStep 0 σ)
  rw [← h3, ← h4, ← zeroTopValleys_def, ← zeroTopPeaks_def,
    framedStep_last (Or.inl rfl), zeroTopStep_zero, sub_self] at h
  omega

/-- For every `n : ℕ` and `σ : Perm (Fin n)`,
`2 * zeroTopValleys σ + zeroTopDoubleMonotone σ = n`. -/
theorem two_mul_zeroTopValleys_add_zeroTopDoubleMonotone {n : ℕ} (σ : Perm (Fin n)) :
    2 * zeroTopValleys σ + zeroTopDoubleMonotone σ = n := by
  have hsum := sum_zeroTopFramedCounts σ
  have hvp := zeroTopValleys_eq_zeroTopPeaks σ
  rw [zeroTopDoubleMonotone_def]; omega

end CountingIdentities

/-! ### Josuat-Vergès polynomials, largest-element insertion, and differential recurrences -/

section JosuatVerges

/-- Combinatorial Josuat-Vergès tangent derivative polynomial
`P_n(X) = ∑ σ ∈ S_n, X^(dda(σ)) * (1 + X^2)^(val(σ))` under `(n + 1, n + 1)`-framing. -/
noncomputable def josuatVergesP (n : ℕ) : Polynomial ℤ :=
  ∑ σ : Perm (Fin n),
    Polynomial.X ^ topDoubleMonotone σ * (1 + Polynomial.X ^ 2) ^ topValleys σ
theorem josuatVergesP_def (n : ℕ) :
    josuatVergesP n =
      ∑ σ : Perm (Fin n),
        Polynomial.X ^ topDoubleMonotone σ * (1 + Polynomial.X ^ 2) ^ topValleys σ := by rfl

/-- Combinatorial Josuat-Vergès secant derivative polynomial
`Q_n(X) = ∑ σ ∈ S_n, X^(dda₀(σ)) * (1 + X^2)^(val₀(σ))` under `(0, n + 1)`-framing. -/
noncomputable def josuatVergesQ (n : ℕ) : Polynomial ℤ :=
  ∑ σ : Perm (Fin n),
    Polynomial.X ^ zeroTopDoubleMonotone σ * (1 + Polynomial.X ^ 2) ^ zeroTopValleys σ
theorem josuatVergesQ_def (n : ℕ) :
    josuatVergesQ n =
      ∑ σ : Perm (Fin n),
        Polynomial.X ^ zeroTopDoubleMonotone σ * (1 + Polynomial.X ^ 2) ^ zeroTopValleys σ := by
  rfl

/-- Base evaluation `josuatVergesP 0 = 1`. -/
@[simp, grind =] theorem josuatVergesP_zero : josuatVergesP 0 = 1 := by
  rw [josuatVergesP_def, Finset.univ_unique]
  simp [topDoubleMonotone_def, topDoubleAscents_def, topDoubleDescents_def,
    topDoubleAscentSet_def, topDoubleDescentSet_def]

/-- Base evaluation `josuatVergesP 1 = 1 + X^2`. -/
@[simp, grind =] theorem josuatVergesP_one : josuatVergesP 1 = 1 + Polynomial.X ^ 2 := by
  rw [josuatVergesP_def, Finset.univ_unique, Finset.sum_singleton]
  have hd : topDoubleMonotone (default : Perm (Fin 1)) = 0 := by decide
  have hv : topValleys (default : Perm (Fin 1)) = 1 := by decide
  rw [hd, hv]; simp

/-- Base evaluation `josuatVergesQ 0 = 1`. -/
@[simp, grind =] theorem josuatVergesQ_zero : josuatVergesQ 0 = 1 := by
  rw [josuatVergesQ_def, Finset.univ_unique]
  simp [zeroTopDoubleMonotone_def, zeroTopDoubleAscents_def, zeroTopDoubleDescents_def,
    zeroTopDoubleAscentSet_def, zeroTopDoubleDescentSet_def, zeroTopValleys_def,
    zeroTopValleySet_def]

/-- Base evaluation `josuatVergesQ 1 = X`. -/
@[simp, grind =] theorem josuatVergesQ_one : josuatVergesQ 1 = Polynomial.X := by
  rw [josuatVergesQ_def, Finset.univ_unique, Finset.sum_singleton]
  have hd : zeroTopDoubleMonotone (default : Perm (Fin 1)) = 1 := by decide
  have hv : zeroTopValleys (default : Perm (Fin 1)) = 0 := by decide
  rw [hd, hv]; simp

private def insertMaxFun {n : ℕ} (p : Fin (n + 1)) (σ : Perm (Fin n)) (j : Fin (n + 1)) :
    Fin (n + 1) :=
  if hlt : j.val < p.val then (σ ⟨j.val, by omega⟩).castSucc
  else if heq : j.val = p.val then Fin.last n else (σ ⟨j.val - 1, by omega⟩).castSucc

private lemma val_insertMaxFun {n : ℕ} (p : Fin (n + 1)) (σ : Perm (Fin n)) (j : Fin (n + 1)) :
    (insertMaxFun p σ j).val = if hlt : j.val < p.val then (σ ⟨j.val, by omega⟩).val
      else if heq : j.val = p.val then n else (σ ⟨j.val - 1, by omega⟩).val := by
  dsimp only [insertMaxFun]; split_ifs <;> rfl

private noncomputable def insertMax {n : ℕ} (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    Perm (Fin (n + 1)) :=
  Equiv.ofBijective (insertMaxFun p σ) <| by
    rw [Nat.bijective_iff_injective_and_card]; refine ⟨fun x y hxy ↦ ?_, rfl⟩
    have hv := congrArg Fin.val hxy; rw [val_insertMaxFun, val_insertMaxFun] at hv
    split_ifs at hv
    · have h := congrArg Fin.val (σ.injective (Fin.ext hv)); exact Fin.ext h
    · exact absurd hv.symm (ne_of_gt (σ _).isLt)
    · have h := congrArg Fin.val (σ.injective (Fin.ext hv)); dsimp only at h; omega
    · exact absurd hv (ne_of_gt (σ _).isLt)
    · exact Fin.ext (by omega)
    · exact absurd hv (ne_of_gt (σ _).isLt)
    · have h := congrArg Fin.val (σ.injective (Fin.ext hv)); dsimp only at h; omega
    · exact absurd hv.symm (ne_of_gt (σ _).isLt)
    · have h := congrArg Fin.val (σ.injective (Fin.ext hv)); dsimp only at h
      exact Fin.ext (by omega)

private lemma val_insertMax {n : ℕ} (p : Fin (n + 1)) (σ : Perm (Fin n)) (j : Fin (n + 1)) :
    (insertMax p σ j).val = if hlt : j.val < p.val then (σ ⟨j.val, by omega⟩).val
      else if heq : j.val = p.val then n else (σ ⟨j.val - 1, by omega⟩).val :=
  val_insertMaxFun p σ j

private noncomputable def insertMaxEquiv (n : ℕ) :
    Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  Equiv.ofBijective (fun x ↦ insertMax x.1 x.2) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ⟨p₁, σ₁⟩ ⟨p₂, σ₂⟩ h ↦ ?_, by
      simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]⟩
    have hp : p₁ = p₂ := by
      have hv := congrArg (fun τ : Perm (Fin (n + 1)) ↦ (τ p₁).val) h
      dsimp only at hv; rw [val_insertMax, val_insertMax] at hv
      have hnot : ¬ p₁.val < p₁.val := Nat.lt_irrefl _; simp only [hnot, ↓reduceDIte] at hv
      by_cases hlt : p₁.val < p₂.val
      · simp only [hlt, ↓reduceDIte] at hv; have := (σ₂ ⟨p₁.val, by omega⟩).isLt; omega
      · by_cases heq : p₁.val = p₂.val; · exact Fin.ext heq
        · simp only [hlt, heq, ↓reduceDIte] at hv; have := (σ₂ ⟨p₁.val - 1, by omega⟩).isLt; omega
    subst hp; refine Prod.ext rfl (Equiv.ext fun k ↦ Fin.ext ?_)
    by_cases hk : k.val < p₁.val
    · have hv := congrArg (fun τ : Perm (Fin (n + 1)) ↦ (τ ⟨k.val, by omega⟩).val) h
      dsimp only at hv; rw [val_insertMax, val_insertMax] at hv
      simpa only [show (⟨k.val, by omega⟩ : Fin (n + 1)).val < p₁.val from hk, ↓reduceDIte] using hv
    · have hv := congrArg (fun τ : Perm (Fin (n + 1)) ↦ (τ ⟨k.val + 1, by omega⟩).val) h
      dsimp only at hv; rw [val_insertMax, val_insertMax] at hv
      have h1 : ¬ (⟨k.val + 1, by omega⟩ : Fin (n + 1)).val < p₁.val := by dsimp only; omega
      have h2 : (⟨k.val + 1, by omega⟩ : Fin (n + 1)).val ≠ p₁.val := by dsimp only; omega
      simp only [h1, h2, ↓reduceDIte] at hv; simpa only [Nat.add_sub_cancel] using hv

private def spliceStep {n : ℕ} (s : Fin (n + 1) → Bool) (p : Fin (n + 1)) (q : Fin (n + 2)) :
    Bool :=
  if h1 : q.val < p.val then s ⟨q.val, by omega⟩
  else if q.val = p.val then (if p.val = 0 then s 0 else true)
  else if q.val = p.val + 1 then decide (p.val = n) else s ⟨q.val - 1, by omega⟩

private lemma spliceStep_of_lt {n : ℕ} (s : Fin (n + 1) → Bool) (p : Fin (n + 1))
    {q : Fin (n + 2)} (hq : q.val < p.val) :
    spliceStep s p q = s ⟨q.val, by omega⟩ := by simp [spliceStep, hq]
private lemma spliceStep_of_eq {n : ℕ} (s : Fin (n + 1) → Bool) (p : Fin (n + 1))
    {q : Fin (n + 2)} (hq : q.val = p.val) :
    spliceStep s p q = if p.val = 0 then s 0 else true := by simp [spliceStep, hq]
private lemma spliceStep_of_eq_add_one {n : ℕ} (s : Fin (n + 1) → Bool) (p : Fin (n + 1))
    {q : Fin (n + 2)} (hq : q.val = p.val + 1) :
    spliceStep s p q = decide (p.val = n) := by simp [spliceStep, hq]
private lemma spliceStep_of_gt {n : ℕ} (s : Fin (n + 1) → Bool) (p : Fin (n + 1))
    {q : Fin (n + 2)} (hq : p.val + 1 < q.val) :
    spliceStep s p q = s ⟨q.val - 1, by omega⟩ := by
  have h1 : ¬ q.val < p.val := by omega
  have h2 : q.val ≠ p.val := by omega
  have h3 : q.val ≠ p.val + 1 := by omega
  simp [spliceStep, h1, h2, h3]

private lemma framedVal_insertMax_interior {n left₁ left₂ : ℕ} (p : Fin (n + 1))
    (σ : Perm (Fin n)) (r : Fin (n + 3)) (hr0 : 0 < r.val) (hrn : r.val < n + 2) :
    framedVal left₂ (insertMax p σ) r =
      if _ : r.val ≤ p.val then framedVal left₁ σ ⟨r.val, by omega⟩
      else if r.val = p.val + 1 then n + 1 else framedVal left₁ σ ⟨r.val - 1, by omega⟩ := by
  dsimp only [framedVal]; simp only [val_insertMax]; split_ifs <;> first | rfl | omega

private lemma framedStep_insertMax {n left₁ left₂ : ℕ}
    (hleft : (left₁ = 0 ∧ left₂ = 0) ∨ (1 ≤ n ∧ left₁ = n + 1 ∧ left₂ = n + 2))
    (p : Fin (n + 1)) (σ : Perm (Fin n)) :
    framedStep left₂ (insertMax p σ) = spliceStep (framedStep left₁ σ) p := by
  have hl1 : left₁ = 0 ∨ (1 ≤ n ∧ left₁ = n + 1) :=
    hleft.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr ⟨h.1, h.2.1⟩)
  have hl2 : left₂ = 0 ∨ (1 ≤ n + 1 ∧ left₂ = n + 2) :=
    hleft.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr ⟨by omega, h.2.2⟩)
  have hfv := framedVal_insertMax_interior (left₁ := left₁) (left₂ := left₂) p σ
  ext q
  by_cases h1 : q.val < p.val
  · rw [spliceStep_of_lt _ _ h1]
    by_cases hq0 : q.val = 0
    · rw [show (⟨q.val, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext hq0, show q = 0 from Fin.ext hq0]
      rcases hleft with ⟨rfl, rfl⟩ | ⟨hn, rfl, rfl⟩
      · rw [zeroTopStep_zero, zeroTopStep_zero]
      · rw [topStep_zero (by omega), topStep_zero hn]
    · dsimp only [framedStep]
      rw [hfv q.castSucc (by simp only [Fin.val_castSucc]; omega)
          (by simp only [Fin.val_castSucc]; omega),
        hfv q.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)]
      have hc : q.castSucc.val ≤ p.val := by simp only [Fin.val_castSucc]; omega
      have hs : q.succ.val ≤ p.val := by simp only [Fin.val_succ]; omega
      simp only [hc, hs, ↓reduceDIte]; rfl
  · by_cases h2 : q.val = p.val
    · rw [spliceStep_of_eq _ _ h2]
      by_cases hp0 : p.val = 0
      · simp only [hp0, ↓reduceIte]; rw [show q = 0 from Fin.ext (h2.trans hp0)]
        rcases hleft with ⟨rfl, rfl⟩ | ⟨hn, rfl, rfl⟩
        · rw [zeroTopStep_zero, zeroTopStep_zero]
        · rw [topStep_zero (by omega), topStep_zero hn]
      · simp only [hp0, ↓reduceIte, framedStep_eq_true_iff]
        rw [hfv q.castSucc (by simp only [Fin.val_castSucc]; omega)
            (by simp only [Fin.val_castSucc]; omega),
          hfv q.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)]
        have hc : q.castSucc.val ≤ p.val := by simp only [Fin.val_castSucc]; omega
        have hs2 : q.succ.val = p.val + 1 := by simp only [Fin.val_succ, h2]
        have hp2 : ¬ p.val + 1 ≤ p.val := by omega
        simp only [hc, hs2, hp2, ↓reduceDIte, ↓reduceIte]; dsimp only [framedVal]
        have hm0 : q.castSucc.val ≠ 0 := by simp only [Fin.val_castSucc]; omega
        have hm1 : q.castSucc.val ≠ n + 1 := by simp only [Fin.val_castSucc]; omega
        simp only [hm0, hm1, ↓reduceDIte]; exact Nat.add_lt_add_right (σ _).isLt 1
    · by_cases h3 : q.val = p.val + 1
      · rw [spliceStep_of_eq_add_one _ _ h3]
        by_cases hpn : p.val = n
        · simp only [hpn, decide_true]
          rw [show q = Fin.last (n + 1) from Fin.ext (by simp [h3, hpn]), framedStep_last hl2]
        · simp only [hpn, decide_false, framedStep_eq_false_iff hl2]
          rw [hfv q.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega),
            hfv q.castSucc (by simp only [Fin.val_castSucc]; omega)
              (by simp only [Fin.val_castSucc]; omega)]
          have hc2 : q.castSucc.val = p.val + 1 := by simp only [Fin.val_castSucc, h3]
          have hp2 : ¬ p.val + 1 ≤ p.val := by omega
          have hs1 : ¬ q.succ.val ≤ p.val := by simp only [Fin.val_succ]; omega
          have hs2 : q.succ.val ≠ p.val + 1 := by simp only [Fin.val_succ]; omega
          simp only [hc2, hp2, hs1, hs2, ↓reduceDIte, ↓reduceIte]; dsimp only [framedVal]
          have hm1 : q.succ.val - 1 ≠ 0 := by simp only [Fin.val_succ]; omega
          have hm2 : q.succ.val - 1 ≠ n + 1 := by simp only [Fin.val_succ]; omega
          simp only [hm1, hm2, ↓reduceDIte]; exact Nat.add_lt_add_right (σ _).isLt 1
      · rw [spliceStep_of_gt _ _ (by omega)]
        by_cases hqn : q.val = n + 1
        · rw [show (⟨q.val - 1, by omega⟩ : Fin (n + 1)) = Fin.last n from
              Fin.ext (by dsimp only [Fin.val_last]; omega),
            show q = Fin.last (n + 1) from Fin.ext hqn, framedStep_last hl2, framedStep_last hl1]
        · dsimp only [framedStep]
          rw [hfv q.castSucc (by simp only [Fin.val_castSucc]; omega)
              (by simp only [Fin.val_castSucc]; omega),
            hfv q.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)]
          have hc1 : ¬ q.castSucc.val ≤ p.val := by simp only [Fin.val_castSucc]; omega
          have hc2 : q.castSucc.val ≠ p.val + 1 := by simp only [Fin.val_castSucc]; omega
          have hs1 : ¬ q.succ.val ≤ p.val := by simp only [Fin.val_succ]; omega
          have hs2 : q.succ.val ≠ p.val + 1 := by simp only [Fin.val_succ]; omega
          simp only [hc1, hc2, hs1, hs2, ↓reduceDIte, ↓reduceIte]
          rw [show (⟨q.castSucc.val - 1, by omega⟩ : Fin (n + 2)) =
              (⟨q.val - 1, by omega⟩ : Fin (n + 1)).castSucc from Fin.ext rfl,
            show (⟨q.succ.val - 1, by omega⟩ : Fin (n + 2)) = (⟨q.val - 1, by omega⟩ :
              Fin (n + 1)).succ from Fin.ext (by dsimp only [Fin.val_succ]; omega)]

private def pairSumZ {m : ℕ} (φ : Bool → Bool → ℤ) (w : Fin (m + 1) → Bool) : ℤ :=
  ∑ i : Fin m, φ (w i.castSucc) (w i.succ)

private lemma val_succAbove_of_lt {n : ℕ} (p : Fin (n + 1)) (k : Fin n) (hk : k.val < p.val) :
    (p.succAbove k).val = k.val := by
  rw [Fin.succAbove_of_castSucc_lt p k (Fin.lt_def.mpr hk)]; rfl
private lemma val_succAbove_of_ge {n : ℕ} (p : Fin (n + 1)) (k : Fin n) (hk : p.val ≤ k.val) :
    (p.succAbove k).val = k.val + 1 := by
  rw [Fin.succAbove_of_le_castSucc p k (Fin.le_def.mpr hk)]; rfl

private lemma succAbove_pair_unchanged {n : ℕ} (s : Fin (n + 1) → Bool) (p : Fin (n + 1))
    (k : Fin n) (hne1 : k.val + 1 ≠ p.val) (hne2 : k.val ≠ p.val) :
    spliceStep s p (p.succAbove k).castSucc = s k.castSucc ∧
      spliceStep s p (p.succAbove k).succ = s k.succ := by
  by_cases hk : k.val < p.val
  · have hsa := val_succAbove_of_lt p k hk
    rw [spliceStep_of_lt _ _ (by simp only [Fin.val_castSucc, hsa]; omega),
      spliceStep_of_lt _ _ (by simp only [Fin.val_succ, hsa]; omega)]
    exact ⟨congrArg s (Fin.ext (by dsimp only [Fin.val_castSucc]; omega)),
      congrArg s (Fin.ext (by dsimp only [Fin.val_succ]; omega))⟩
  · have hsa := val_succAbove_of_ge p k (by omega)
    rw [spliceStep_of_gt _ _ (by simp only [Fin.val_castSucc]; omega),
      spliceStep_of_gt _ _ (by simp only [Fin.val_succ]; omega)]
    exact ⟨congrArg s (Fin.ext (by dsimp only [Fin.val_castSucc]; omega)),
      congrArg s (Fin.ext (by dsimp only [Fin.val_succ]; omega))⟩

private lemma succAbove_left_neighbor {n : ℕ} (s : Fin (n + 1) → Bool) (p : Fin (n + 1))
    (hp0 : 0 < p.val) :
    spliceStep s p (p.succAbove ⟨p.val - 1, by omega⟩).castSucc = s ⟨p.val - 1, by omega⟩ ∧
      spliceStep s p (p.succAbove ⟨p.val - 1, by omega⟩).succ =
        (if p.val = 0 then s 0 else true) := by
  have hsa := val_succAbove_of_lt p ⟨p.val - 1, by omega⟩ (by dsimp only; omega)
  dsimp only at hsa
  rw [spliceStep_of_lt _ _ (by simp only [Fin.val_castSucc]; omega),
    spliceStep_of_eq _ _ (by simp only [Fin.val_succ]; omega)]
  exact ⟨congrArg s (Fin.ext (by dsimp only [Fin.val_castSucc]; omega)), rfl⟩

private lemma succAbove_right_neighbor {n : ℕ} (s : Fin (n + 1) → Bool) (p : Fin (n + 1))
    (hpn : p.val < n) :
    spliceStep s p (p.succAbove ⟨p.val, hpn⟩).castSucc = decide (p.val = n) ∧
      spliceStep s p (p.succAbove ⟨p.val, hpn⟩).succ = s ⟨p.val + 1, by omega⟩ := by
  have hsa := val_succAbove_of_ge p ⟨p.val, hpn⟩ le_rfl; dsimp only at hsa
  rw [spliceStep_of_eq_add_one _ _ (by simp only [Fin.val_castSucc, hsa]),
    spliceStep_of_gt _ _ (by simp only [Fin.val_succ]; omega)]
  exact ⟨rfl, congrArg s (Fin.ext (by dsimp only [Fin.val_succ]; omega))⟩

private lemma pairSumZ_spliceStep_sub {n : ℕ} (φ : Bool → Bool → ℤ)
    (s : Fin (n + 1) → Bool) (p : Fin (n + 1)) :
    pairSumZ φ (spliceStep s p) - pairSumZ φ s =
      φ (if p.val = 0 then s 0 else true) (decide (p.val = n)) +
        ∑ k : Fin n, (φ (spliceStep s p (p.succAbove k).castSucc)
          (spliceStep s p (p.succAbove k).succ) - φ (s k.castSucc) (s k.succ)) := by
  dsimp only [pairSumZ]
  rw [Fin.sum_univ_succAbove _ p, spliceStep_of_eq _ _ rfl, spliceStep_of_eq_add_one _ _ rfl,
    add_sub_assoc, ← Finset.sum_sub_distrib]

private def isDecGap {n : ℕ} (s : Fin (n + 1) → Bool) (p : Fin (n + 1)) : Prop :=
  (∃ _ : p.val < n, s ⟨p.val, by omega⟩ = true ∧ s ⟨p.val + 1, by omega⟩ = true) ∨
    (∃ _ : 0 < p.val, s ⟨p.val - 1, by omega⟩ = false ∧ s ⟨p.val, by omega⟩ = false)

private lemma pairSumZ_spliceStep_zero_lt {n : ℕ} (φ : Bool → Bool → ℤ)
    (s : Fin (n + 1) → Bool) (p : Fin (n + 1)) (hp0 : p.val = 0) (hpn : 0 < n) :
    pairSumZ φ (spliceStep s p) - pairSumZ φ s =
      φ (s 0) false + φ false (s ⟨1, by omega⟩) - φ (s 0) (s ⟨1, by omega⟩) := by
  rw [pairSumZ_spliceStep_sub]
  have hd : decide (p.val = n) = false := decide_eq_false (by omega)
  have hi : (if p.val = 0 then s 0 else true) = s 0 := by simp only [hp0, ↓reduceIte]
  rw [hi, hd, show (∑ k : Fin n,
      (φ (spliceStep s p (p.succAbove k).castSucc) (spliceStep s p (p.succAbove k).succ) -
        φ (s k.castSucc) (s k.succ))) = φ false (s ⟨1, by omega⟩) - φ (s 0) (s ⟨1, by omega⟩) by
    rw [Finset.sum_eq_single ⟨0, hpn⟩]
    · rcases succAbove_right_neighbor s p (by omega) with ⟨hr1, hr2⟩
      have hk : (⟨p.val, by omega⟩ : Fin n) = ⟨0, hpn⟩ := Fin.ext hp0
      rw [hk] at hr1 hr2; rw [hr1, hr2, hd, show (⟨p.val + 1, by omega⟩ : Fin (n + 1)) =
        ⟨1, by omega⟩ from Fin.ext (by simp [hp0])]; rfl
    · intro k _ hkne
      rcases succAbove_pair_unchanged s p k (by omega)
        (fun hk ↦ hkne (Fin.ext (hk.trans hp0))) with ⟨u1, u2⟩; rw [u1, u2, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h]; ring

private lemma pairSumZ_spliceStep_last {n : ℕ} (φ : Bool → Bool → ℤ)
    (s : Fin (n + 1) → Bool) (p : Fin (n + 1)) (hp0 : 0 < p.val) (hpn : p.val = n) :
    pairSumZ φ (spliceStep s p) - pairSumZ φ s =
      φ true true + φ (s ⟨n - 1, by omega⟩) true -
        φ (s ⟨n - 1, by omega⟩) (s (Fin.last n)) := by
  rw [pairSumZ_spliceStep_sub]
  have hne : p.val ≠ 0 := by omega
  have hi : (if p.val = 0 then s 0 else true) = true := by simp only [hne, ↓reduceIte]
  have hd : decide (p.val = n) = true := decide_eq_true hpn
  rw [hi, hd, show (∑ k : Fin n,
      (φ (spliceStep s p (p.succAbove k).castSucc) (spliceStep s p (p.succAbove k).succ) -
        φ (s k.castSucc) (s k.succ))) =
      φ (s ⟨n - 1, by omega⟩) true - φ (s ⟨n - 1, by omega⟩) (s (Fin.last n)) by
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · rcases succAbove_left_neighbor s p hp0 with ⟨hl1, hl2⟩
      have hk : (⟨p.val - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hk] at hl1 hl2; rw [hl1, hl2, hi,
        show (⟨p.val - 1, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ from
          Fin.ext (by dsimp only; omega),
        show (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n from
          Fin.ext (by dsimp only [Fin.val_succ, Fin.val_last]; omega)]; rfl
    · intro k _ hkne
      rcases succAbove_pair_unchanged s p k
        (fun hk ↦ hkne (Fin.ext (by dsimp only; omega))) (by omega) with ⟨u1, u2⟩
      rw [u1, u2, sub_self]
    · intro h; exact absurd (Finset.mem_univ _) h]; ring

private lemma pairSumZ_spliceStep_interior {n : ℕ} (φ : Bool → Bool → ℤ)
    (s : Fin (n + 1) → Bool) (p : Fin (n + 1)) (hp0 : 0 < p.val) (hpn : p.val < n) :
    pairSumZ φ (spliceStep s p) - pairSumZ φ s =
      φ true false + (φ (s ⟨p.val - 1, by omega⟩) true - φ (s ⟨p.val - 1, by omega⟩) (s p)) +
        (φ false (s ⟨p.val + 1, by omega⟩) - φ (s p) (s ⟨p.val + 1, by omega⟩)) := by
  rw [pairSumZ_spliceStep_sub]
  have hne0 : p.val ≠ 0 := by omega
  have hi : (if p.val = 0 then s 0 else true) = true := by simp only [hne0, ↓reduceIte]
  have hd : decide (p.val = n) = false := decide_eq_false (by omega)
  let k₁ : Fin n := ⟨p.val - 1, by omega⟩; let k₂ : Fin n := ⟨p.val, hpn⟩
  have hk12 : k₁ ≠ k₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp only [k₁, k₂] at hv; omega
  rw [hi, hd, show (∑ k : Fin n,
      (φ (spliceStep s p (p.succAbove k).castSucc) (spliceStep s p (p.succAbove k).succ) -
        φ (s k.castSucc) (s k.succ))) =
      (φ (s ⟨p.val - 1, by omega⟩) true - φ (s ⟨p.val - 1, by omega⟩) (s p)) +
        (φ false (s ⟨p.val + 1, by omega⟩) - φ (s p) (s ⟨p.val + 1, by omega⟩)) by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk12.symm, Finset.mem_univ k₂⟩)]
    have hzero : ∑ x ∈ (Finset.univ.erase k₁).erase k₂,
        (φ (spliceStep s p (p.succAbove x).castSucc) (spliceStep s p (p.succAbove x).succ) -
          φ (s x.castSucc) (s x.succ)) = 0 := Finset.sum_eq_zero fun x hx ↦ by
      rcases succAbove_pair_unchanged s p x
        (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          (Fin.ext (by dsimp only [k₁]; omega)))
        (fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)) with ⟨u1, u2⟩
      rw [u1, u2, sub_self]
    rw [hzero, add_zero]
    rcases succAbove_left_neighbor s p hp0 with ⟨hl1, hl2⟩
    rcases succAbove_right_neighbor s p hpn with ⟨hr1, hr2⟩
    rw [hl1, hl2, hr1, hr2, hi, hd,
      show k₁.succ = p from Fin.ext (by dsimp only [Fin.val_succ, k₁]; omega),
      show k₂.castSucc = p from Fin.ext rfl]; rfl]; ring

private def dmInd : Bool → Bool → ℤ | true, true => 1 | false, false => 1 | _, _ => 0
private def valInd : Bool → Bool → ℤ | false, true => 1 | _, _ => 0

private lemma card_bDMSet_eq_pairSumZ {m : ℕ} (w : Fin (m + 1) → Bool) :
    ((bDMSet w).card : ℤ) = pairSumZ dmInd w := by
  dsimp only [bDMSet, pairSumZ]; rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by cases w i.castSucc <;> cases w i.succ <;> rfl
private lemma card_bValSet_eq_pairSumZ {m : ℕ} (w : Fin (m + 1) → Bool) :
    ((bValSet w).card : ℤ) = pairSumZ valInd w := by
  dsimp only [bValSet, pairSumZ]; rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by cases w i.castSucc <;> cases w i.succ <;> rfl

private lemma card_bDMSet_pos_of_isDecGap {n : ℕ} {s : Fin (n + 1) → Bool} {p : Fin (n + 1)}
    (hdec : isDecGap s p) : 1 ≤ (bDMSet s).card := by
  rcases hdec with ⟨hp, h1, h2⟩ | ⟨hp0, h1, h2⟩
  · exact Finset.card_pos.mpr ⟨⟨p.val, hp⟩, by
      simp only [bDMSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact h1.trans h2.symm⟩
  · refine Finset.card_pos.mpr ⟨⟨p.val - 1, by omega⟩, ?_⟩
    simp only [bDMSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show (⟨p.val - 1, by omega⟩ : Fin n).succ = ⟨p.val, by omega⟩ from
      Fin.ext (by dsimp only [Fin.val_succ]; omega)]; exact h1.trans h2.symm

private lemma spliceStep_stats {n : ℕ} {s : Fin (n + 1) → Bool} (hs : s (Fin.last n) = true)
    (p : Fin (n + 1)) [Decidable (isDecGap s p)] :
    ((bDMSet (spliceStep s p)).card =
        if isDecGap s p then (bDMSet s).card - 1 else (bDMSet s).card + 1) ∧
      ((bValSet (spliceStep s p)).card =
        if isDecGap s p then (bValSet s).card + 1 else (bValSet s).card) := by
  have hpos : isDecGap s p → 1 ≤ (bDMSet s).card := card_bDMSet_pos_of_isDecGap
  by_cases hp0 : p.val = 0
  · by_cases hpn : n = 0
    · subst hpn; have hndec : ¬ isDecGap s p := by rintro (⟨hp, _⟩ | ⟨hp0', _⟩) <;> omega
      simp only [hndec, ↓reduceIte]; have hs0 : s 0 = true := hs
      have hdm := pairSumZ_spliceStep_sub dmInd s p; have hvl := pairSumZ_spliceStep_sub valInd s p
      simp only [Fin.val_eq_zero, ↓reduceIte, decide_true, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero, hs0] at hdm hvl
      rw [← card_bDMSet_eq_pairSumZ, ← card_bDMSet_eq_pairSumZ] at hdm
      rw [← card_bValSet_eq_pairSumZ, ← card_bValSet_eq_pairSumZ] at hvl
      dsimp only [dmInd, valInd] at hdm hvl; omega
    · have hdm := pairSumZ_spliceStep_zero_lt dmInd s p hp0 (by omega)
      have hvl := pairSumZ_spliceStep_zero_lt valInd s p hp0 (by omega)
      rw [← card_bDMSet_eq_pairSumZ, ← card_bDMSet_eq_pairSumZ] at hdm
      rw [← card_bValSet_eq_pairSumZ, ← card_bValSet_eq_pairSumZ] at hvl
      have hiff : isDecGap s p ↔ (s 0 = true ∧ s ⟨1, by omega⟩ = true) :=
        ⟨fun h ↦ h.elim (fun ⟨_, h1, h2⟩ ↦ ⟨by
          simpa [show (⟨p.val, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext hp0] using h1,
          by simpa [show (⟨p.val + 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ from
            Fin.ext (by simp [hp0])] using h2⟩) (fun ⟨hp0', _⟩ ↦ by omega),
          fun ⟨h1, h2⟩ ↦ Or.inl ⟨by omega,
            by simpa [show (⟨p.val, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext hp0] using h1,
            by simpa [show (⟨p.val + 1, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ from
              Fin.ext (by simp [hp0])] using h2⟩⟩
      simp only [hiff] at hpos ⊢
      generalize (bDMSet (spliceStep s p)).card = d1, (bDMSet s).card = d0 at hdm hpos ⊢
      generalize (bValSet (spliceStep s p)).card = v1, (bValSet s).card = v0 at hvl ⊢
      generalize s 0 = b0, s ⟨1, by omega⟩ = b1 at hpos hdm hvl ⊢
      cases b0 <;> cases b1 <;> dsimp only [dmInd, valInd] at hdm hvl <;> simp at hpos ⊢ <;> omega
  · by_cases hpn : p.val = n
    · have hndec : ¬ isDecGap s p := by
        rintro (⟨hp, _⟩ | ⟨_, _, h2⟩); · omega
        · rw [show (⟨p.val, by omega⟩ : Fin (n + 1)) = Fin.last n from Fin.ext hpn, hs] at h2
          cases h2
      simp only [hndec, ↓reduceIte]
      have hdm := pairSumZ_spliceStep_last dmInd s p (by omega) hpn
      have hvl := pairSumZ_spliceStep_last valInd s p (by omega) hpn
      rw [← card_bDMSet_eq_pairSumZ, ← card_bDMSet_eq_pairSumZ, hs] at hdm
      rw [← card_bValSet_eq_pairSumZ, ← card_bValSet_eq_pairSumZ, hs] at hvl
      generalize (bDMSet (spliceStep s p)).card = d1, (bDMSet s).card = d0 at hdm ⊢
      generalize (bValSet (spliceStep s p)).card = v1, (bValSet s).card = v0 at hvl ⊢
      generalize s ⟨n - 1, by omega⟩ = a at hdm hvl
      cases a <;> dsimp only [dmInd, valInd] at hdm hvl <;> omega
    · have hdm := pairSumZ_spliceStep_interior dmInd s p (by omega) (by omega)
      have hvl := pairSumZ_spliceStep_interior valInd s p (by omega) (by omega)
      rw [← card_bDMSet_eq_pairSumZ, ← card_bDMSet_eq_pairSumZ] at hdm
      rw [← card_bValSet_eq_pairSumZ, ← card_bValSet_eq_pairSumZ] at hvl
      have hiff : isDecGap s p ↔ ((s p = true ∧ s ⟨p.val + 1, by omega⟩ = true) ∨
          (s ⟨p.val - 1, by omega⟩ = false ∧ s p = false)) :=
        ⟨fun h ↦ h.elim (fun ⟨_, h1, h2⟩ ↦ Or.inl ⟨by simpa using h1, h2⟩)
          (fun ⟨_, h1, h2⟩ ↦ Or.inr ⟨h1, by simpa using h2⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨by omega, by simpa using h1, h2⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inr ⟨by omega, h1, by simpa using h2⟩)⟩
      simp only [hiff] at hpos ⊢
      generalize (bDMSet (spliceStep s p)).card = d1, (bDMSet s).card = d0 at hdm hpos ⊢
      generalize (bValSet (spliceStep s p)).card = v1, (bValSet s).card = v0 at hvl ⊢
      generalize s ⟨p.val - 1, by omega⟩ = a, s p = m at hpos hdm hvl ⊢
      generalize s ⟨p.val + 1, by omega⟩ = c at hpos hdm hvl ⊢
      cases a <;> cases m <;> cases c <;> dsimp only [dmInd, valInd] at hdm hvl <;>
        simp at hpos ⊢ <;> omega

private lemma card_filter_isDecGap {n : ℕ} (s : Fin (n + 1) → Bool)
    [DecidablePred (isDecGap s)] :
    (Finset.univ.filter (isDecGap s)).card = (bDMSet s).card := by
  have heq : Finset.univ.filter (isDecGap s) =
      (bDASet s).map Fin.castSuccEmb ∪ (bDDSet s).map (Fin.succEmb n) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      Fin.castSuccEmb_apply, Fin.coe_succEmb, bDASet, bDDSet, isDecGap]
    constructor
    · rintro (⟨hp, h1, h2⟩ | ⟨hp0, h1, h2⟩)
      · exact Or.inl ⟨⟨p.val, hp⟩, ⟨h1, h2⟩, Fin.ext rfl⟩
      · refine Or.inr ⟨⟨p.val - 1, by omega⟩, ⟨h1, ?_⟩,
          Fin.ext (by dsimp only [Fin.val_succ]; omega)⟩
        rwa [show (⟨p.val - 1, by omega⟩ : Fin n).succ = ⟨p.val, by omega⟩ from
          Fin.ext (by dsimp only [Fin.val_succ]; omega)]
    · rintro (⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩)
      · exact Or.inl ⟨i.isLt, h1, h2⟩
      · exact Or.inr ⟨by simp, congrArg s (Fin.ext rfl) ▸ h1, congrArg s (Fin.ext rfl) ▸ h2⟩
  have hdisj : _root_.Disjoint ((bDASet s).map Fin.castSuccEmb)
      ((bDDSet s).map (Fin.succEmb n)) := by
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    rcases Finset.mem_map.mp hp1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hp2 with ⟨j, hj, hjeq⟩
    have hi1 : s i.castSucc = true := (Finset.mem_filter.mp hi).2.1
    have hj2 : s j.succ = false := (Finset.mem_filter.mp hj).2.2
    rw [Fin.coe_succEmb, Fin.castSuccEmb_apply] at hjeq
    rw [← hjeq, hj2] at hi1; cases hi1
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    card_bDASet_add_card_bDDSet]

private noncomputable def jvTerm (d v : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ d * (1 + Polynomial.X ^ 2) ^ v

private lemma one_add_X_sq_mul_derivative_jvTerm (d v : ℕ) :
    (1 + Polynomial.X ^ 2) * Polynomial.derivative (jvTerm d v) =
      (d : Polynomial ℤ) * jvTerm (d - 1) (v + 1) +
        ((2 * v : ℕ) : Polynomial ℤ) * jvTerm (d + 1) v := by
  dsimp only [jvTerm]
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_pow]
  have hd : Polynomial.derivative (1 + Polynomial.X ^ 2 : Polynomial ℤ) = 2 * Polynomial.X := by
    rw [Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
      Polynomial.derivative_X_pow]; simp
  rw [hd]
  cases v with
  | zero =>
    simp only [Nat.cast_zero, Polynomial.C_0, Polynomial.C_eq_natCast, mul_zero, zero_mul,
      add_zero, pow_zero, mul_one]; ring
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_ofNat, Polynomial.C_eq_natCast]
    rw [pow_succ' _ (k + 1), pow_succ' _ k, pow_succ Polynomial.X d]; ring

private lemma sum_spliceStep_jvTerm {n : ℕ} (s : Fin (n + 1) → Bool)
    (hs : s (Fin.last n) = true) :
    (∑ p : Fin (n + 1),
        jvTerm (bDMSet (spliceStep s p)).card (bValSet (spliceStep s p)).card) =
      ((bDMSet s).card : Polynomial ℤ) * jvTerm ((bDMSet s).card - 1) ((bValSet s).card + 1) +
        (((n + 1) - (bDMSet s).card : ℕ) : Polynomial ℤ) *
          jvTerm ((bDMSet s).card + 1) (bValSet s).card := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (isDecGap s)]
  have h1 : ∑ p ∈ Finset.univ.filter (isDecGap s),
      jvTerm (bDMSet (spliceStep s p)).card (bValSet (spliceStep s p)).card =
      ((bDMSet s).card : Polynomial ℤ) *
        jvTerm ((bDMSet s).card - 1) ((bValSet s).card + 1) := by
    rw [Finset.sum_congr rfl fun p hp ↦ by
      rcases spliceStep_stats hs p with ⟨hd, hv⟩
      simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte] at hd hv
      rw [hd, hv], Finset.sum_const, card_filter_isDecGap, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun p ↦ ¬ isDecGap s p)).card =
      (n + 1) - (bDMSet s).card := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (isDecGap s)
    rw [card_filter_isDecGap, Finset.card_univ, Fintype.card_fin] at hc; omega
  have h2 : ∑ p ∈ Finset.univ.filter (fun p ↦ ¬ isDecGap s p),
      jvTerm (bDMSet (spliceStep s p)).card (bValSet (spliceStep s p)).card =
      (((n + 1) - (bDMSet s).card : ℕ) : Polynomial ℤ) *
        jvTerm ((bDMSet s).card + 1) (bValSet s).card := by
    rw [Finset.sum_congr rfl fun p hp ↦ by
      rcases spliceStep_stats hs p with ⟨hd, hv⟩
      simp only [(Finset.mem_filter.mp hp).2, ↓reduceIte] at hd hv
      rw [hd, hv], Finset.sum_const, hcard, nsmul_eq_mul]
  rw [h1, h2]

private lemma sum_insertMax_jvTerm {n left₁ left₂ : ℕ}
    (hleft : (left₁ = 0 ∧ left₂ = 0) ∨ (1 ≤ n ∧ left₁ = n + 1 ∧ left₂ = n + 2))
    (σ : Perm (Fin n)) :
    (∑ p : Fin (n + 1),
        jvTerm (bDMSet (framedStep left₂ ((insertMaxEquiv n) (p, σ)))).card
          (bValSet (framedStep left₂ ((insertMaxEquiv n) (p, σ)))).card) =
      ((bDMSet (framedStep left₁ σ)).card : Polynomial ℤ) *
          jvTerm ((bDMSet (framedStep left₁ σ)).card - 1)
            ((bValSet (framedStep left₁ σ)).card + 1) +
        (((n + 1) - (bDMSet (framedStep left₁ σ)).card : ℕ) : Polynomial ℤ) *
          jvTerm ((bDMSet (framedStep left₁ σ)).card + 1)
            (bValSet (framedStep left₁ σ)).card := by
  have hl1 : left₁ = 0 ∨ (1 ≤ n ∧ left₁ = n + 1) :=
    hleft.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr ⟨h.1, h.2.1⟩)
  have hcongr : ∀ p : Fin (n + 1),
      jvTerm (bDMSet (framedStep left₂ ((insertMaxEquiv n) (p, σ)))).card
          (bValSet (framedStep left₂ ((insertMaxEquiv n) (p, σ)))).card =
        jvTerm (bDMSet (spliceStep (framedStep left₁ σ) p)).card
          (bValSet (spliceStep (framedStep left₁ σ) p)).card := fun p ↦ by
    change jvTerm (bDMSet (framedStep left₂ (insertMax p σ))).card
      (bValSet (framedStep left₂ (insertMax p σ))).card = _
    rw [framedStep_insertMax hleft p σ]
  simp_rw [hcongr]
  exact sum_spliceStep_jvTerm (framedStep left₁ σ) (framedStep_last hl1 σ)

/-- Largest-element gap-insertion differential recurrence for `josuatVergesP`: for `1 ≤ n`,
`josuatVergesP (n + 1) = (1 + X^2) * derivative (josuatVergesP n)`. -/
theorem josuatVergesP_succ {n : ℕ} (hn : 1 ≤ n) :
    josuatVergesP (n + 1) = (1 + Polynomial.X ^ 2) * Polynomial.derivative (josuatVergesP n) := by
  rw [josuatVergesP_def (n + 1), ← (insertMaxEquiv n).sum_comp, Fintype.sum_prod_type_right,
    josuatVergesP_def n, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hτ : ∀ τ : Perm (Fin (n + 1)), Polynomial.X ^ topDoubleMonotone τ *
      (1 + Polynomial.X ^ 2) ^ topValleys τ =
      jvTerm (bDMSet (framedStep (n + 2) τ)).card
        (bValSet (framedStep (n + 2) τ)).card := fun τ ↦ by
    rcases topSets_eq_bSets τ with ⟨_, _, hv, _⟩
    rw [topDoubleMonotone_eq_card_bDMSet, topValleys_def, hv]; rfl
  simp_rw [hτ]; rcases topSets_eq_bSets σ with ⟨_, _, hvσ, _⟩
  rw [sum_insertMax_jvTerm (Or.inr ⟨hn, rfl, rfl⟩) σ, ← topDoubleMonotone_eq_card_bDMSet, ← hvσ,
    ← topValleys_def]
  have hlin := two_mul_topValleys_add_topDoubleMonotone hn σ
  rw [show (n + 1) - topDoubleMonotone σ = 2 * topValleys σ by omega,
    ← one_add_X_sq_mul_derivative_jvTerm]; rfl

/-- Largest-element gap-insertion differential recurrence for `josuatVergesQ`: for every `n : ℕ`,
`josuatVergesQ (n + 1) = X * josuatVergesQ n + (1 + X^2) * derivative (josuatVergesQ n)`. -/
theorem josuatVergesQ_succ (n : ℕ) :
    josuatVergesQ (n + 1) =
      Polynomial.X * josuatVergesQ n +
        (1 + Polynomial.X ^ 2) * Polynomial.derivative (josuatVergesQ n) := by
  rw [josuatVergesQ_def (n + 1), ← (insertMaxEquiv n).sum_comp, Fintype.sum_prod_type_right,
    josuatVergesQ_def n, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hτ : ∀ τ : Perm (Fin (n + 1)), Polynomial.X ^ zeroTopDoubleMonotone τ *
      (1 + Polynomial.X ^ 2) ^ zeroTopValleys τ =
      jvTerm (bDMSet (framedStep 0 τ)).card (bValSet (framedStep 0 τ)).card := fun τ ↦ by
    rcases zeroTopSets_eq_bSets τ with ⟨_, _, hv, _⟩
    rw [zeroTopDoubleMonotone_eq_card_bDMSet, zeroTopValleys_def, hv]; rfl
  simp_rw [hτ]; rcases zeroTopSets_eq_bSets σ with ⟨_, _, hvσ, _⟩
  rw [sum_insertMax_jvTerm (Or.inl ⟨rfl, rfl⟩) σ, ← zeroTopDoubleMonotone_eq_card_bDMSet, ← hvσ,
    ← zeroTopValleys_def]
  have hlin := two_mul_zeroTopValleys_add_zeroTopDoubleMonotone σ
  rw [show (n + 1) - zeroTopDoubleMonotone σ = 2 * zeroTopValleys σ + 1 by omega]
  change _ = Polynomial.X * jvTerm (zeroTopDoubleMonotone σ) (zeroTopValleys σ) +
    (1 + Polynomial.X ^ 2) * Polynomial.derivative
      (jvTerm (zeroTopDoubleMonotone σ) (zeroTopValleys σ))
  rw [one_add_X_sq_mul_derivative_jvTerm,
    show Polynomial.X * jvTerm (zeroTopDoubleMonotone σ) (zeroTopValleys σ) =
      jvTerm (zeroTopDoubleMonotone σ + 1) (zeroTopValleys σ) by
      dsimp only [jvTerm]; rw [pow_succ']; ring,
    Nat.cast_add, Nat.cast_one]; ring

/-! ### Constant-term alternating-permutation evaluations -/

private lemma bDMSet_eq_empty_iff {n : ℕ} (s : Fin (n + 1) → Bool) :
    bDMSet s = ∅ ↔ ∀ j : Fin (n + 1), s j = if Even j.val then s 0 else !(s 0) := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [bDMSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h ⟨j, hj⟩
    change s ⟨j, hj⟩ = if Even j then s 0 else !(s 0)
    induction j with
    | zero => simp [Even.zero]
    | succ k ih =>
      have hk := ih (by omega); have hne := h ⟨k, by omega⟩
      have hcs : (⟨k, by omega⟩ : Fin n).castSucc = ⟨k, by omega⟩ := rfl
      have hsu : (⟨k, by omega⟩ : Fin n).succ = ⟨k + 1, hj⟩ := rfl
      rw [hcs, hsu, hk] at hne
      by_cases hev : Even k <;> simp only [Nat.even_add_one, hev, not_true_eq_false,
          not_false_eq_true, ↓reduceIte] at hne ⊢ <;>
        (generalize s 0 = b0 at hne ⊢; generalize s ⟨k + 1, hj⟩ = b1 at hne ⊢;
          cases b0 <;> cases b1 <;> simp at hne ⊢)
  · intro h i
    have h1 := h i.castSucc; have h2 := h i.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; rw [h1, h2]
    by_cases hev : Even i.val <;>
      simp only [Nat.even_add_one, hev, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
      cases s 0 <;> simp

private lemma eval_zero_jvSum {n : ℕ} (d v : Perm (Fin n) → ℕ) :
    (∑ σ : Perm (Fin n), Polynomial.X ^ d σ * (1 + Polynomial.X ^ 2) ^ v σ :
        Polynomial ℤ).eval 0 =
      ((Finset.univ.filter fun σ : Perm (Fin n) ↦ d σ = 0).card : ℤ) := by
  rw [← Polynomial.coe_evalRingHom, map_sum]
  have hterm : ∀ σ : Perm (Fin n),
      (Polynomial.evalRingHom 0)
          (Polynomial.X ^ d σ * (1 + Polynomial.X ^ 2) ^ v σ : Polynomial ℤ) =
        if d σ = 0 then 1 else 0 := fun σ ↦ by
    rw [Polynomial.coe_evalRingHom]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add,
      Polynomial.eval_one]
    rcases Nat.eq_zero_or_pos (d σ) with hd | hd
    · simp [hd]
    · simp [Nat.ne_of_gt hd, zero_pow (Nat.ne_of_gt hd)]
  simp_rw [hterm, Finset.sum_boole]

private lemma framedStep_interior_iff {n left : ℕ}
    (hleft : left = 0 ∨ (1 ≤ n ∧ left = n + 1)) (σ : Perm (Fin n)) (k : ℕ) (hk : k + 1 < n) :
    (framedStep left σ ⟨k + 1, by omega⟩ = true ↔ σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩) ∧
      (framedStep left σ ⟨k + 1, by omega⟩ = false ↔ σ ⟨k + 1, hk⟩ < σ ⟨k, by omega⟩) := by
  rw [framedStep_eq_true_iff, framedStep_eq_false_iff hleft]
  dsimp only [framedVal]
  have h1 : (⟨k + 1, by omega⟩ : Fin (n + 1)).castSucc.val ≠ 0 := by simp
  have h2 : (⟨k + 1, by omega⟩ : Fin (n + 1)).castSucc.val ≠ n + 1 := by
    simp only [Fin.val_castSucc]; omega
  have h3 : (⟨k + 1, by omega⟩ : Fin (n + 1)).succ.val ≠ 0 := by simp
  have h4 : (⟨k + 1, by omega⟩ : Fin (n + 1)).succ.val ≠ n + 1 := by
    simp only [Fin.val_succ]; omega
  simp only [h1, h2, h3, h4, ↓reduceDIte, Fin.lt_def]
  rw [show (⟨(⟨k + 1, by omega⟩ : Fin (n + 1)).castSucc.val - 1, by omega⟩ : Fin n) =
      ⟨k, by omega⟩ from Fin.ext (by simp),
    show (⟨(⟨k + 1, by omega⟩ : Fin (n + 1)).succ.val - 1, by omega⟩ : Fin n) =
      ⟨k + 1, hk⟩ from Fin.ext (by simp)]
  constructor <;> exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma bDMSet_framedStep_eq_empty_iff {n left : ℕ} (b : Bool)
    (hleft : left = 0 ∨ (1 ≤ n ∧ left = n + 1)) (σ : Perm (Fin n))
    (h0 : framedStep left σ 0 = b) :
    bDMSet (framedStep left σ) = ∅ ↔
      (if Even n then b else !b) = true ∧
        ∀ k : ℕ, (hk : k + 1 < n) →
          if Even k then
            (if (!b) = true then σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩
              else σ ⟨k + 1, hk⟩ < σ ⟨k, by omega⟩)
          else
            (if b = true then σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩
              else σ ⟨k + 1, hk⟩ < σ ⟨k, by omega⟩) := by
  rw [bDMSet_eq_empty_iff, h0]
  constructor
  · intro h
    have hl := h (Fin.last n); rw [framedStep_last hleft, Fin.val_last] at hl
    refine ⟨hl.symm, fun k hk ↦ ?_⟩
    have hk' := h ⟨k + 1, by omega⟩
    change framedStep left σ ⟨k + 1, by omega⟩ = if Even (k + 1) then b else !b at hk'
    rcases framedStep_interior_iff hleft σ k hk with ⟨ht, hf⟩
    by_cases hev : Even k
    · have hodd : ¬ Even (k + 1) := by simp [Nat.even_add_one, hev]
      simp only [hev, ↓reduceIte]; simp only [hodd, ↓reduceIte] at hk'
      cases b <;> [exact ht.mp hk'; exact hf.mp hk']
    · have hev' : Even (k + 1) := by simp [Nat.even_add_one, hev]
      simp only [hev, ↓reduceIte]; simp only [hev', ↓reduceIte] at hk'
      cases b <;> [exact hf.mp hk'; exact ht.mp hk']
  · rintro ⟨hpar, hint⟩ j
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0]; simp [Even.zero, h0]
    · by_cases hjn : j.val = n
      · rw [show j = Fin.last n from Fin.ext hjn]; simp [framedStep_last hleft, hpar]
      · let k := j.val - 1
        have hk : k + 1 < n := by omega
        rw [show j = ⟨k + 1, by omega⟩ from Fin.ext (by dsimp only [k]; omega)]
        change framedStep left σ ⟨k + 1, by omega⟩ = if Even (k + 1) then b else !b
        have hik := hint k hk; rcases framedStep_interior_iff hleft σ k hk with ⟨ht, hf⟩
        by_cases hev : Even k
        · have hodd : ¬ Even (k + 1) := by simp [Nat.even_add_one, hev]
          simp only [hev, ↓reduceIte] at hik; simp only [hodd, ↓reduceIte]
          cases b <;> [exact ht.mpr hik; exact hf.mpr hik]
        · have hev' : Even (k + 1) := by simp [Nat.even_add_one, hev]
          simp only [hev, ↓reduceIte] at hik; simp only [hev', ↓reduceIte]
          cases b <;> [exact hf.mpr hik; exact ht.mpr hik]

private lemma topDoubleMonotone_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    topDoubleMonotone σ = 0 ↔ ¬ Even n ∧ σ.IsUpDown := by
  rw [topDoubleMonotone_eq_card_bDMSet, Finset.card_eq_zero,
    bDMSet_framedStep_eq_empty_iff false (Or.inr ⟨hn, rfl⟩) σ (topStep_zero hn σ), isUpDown_iff]
  simp
private lemma zeroTopDoubleMonotone_eq_zero_iff {n : ℕ} (σ : Perm (Fin n)) :
    zeroTopDoubleMonotone σ = 0 ↔ Even n ∧ σ.IsDownUp := by
  rw [zeroTopDoubleMonotone_eq_card_bDMSet, Finset.card_eq_zero,
    bDMSet_framedStep_eq_empty_iff true (Or.inl rfl) σ (zeroTopStep_zero σ), isDownUp_iff]
  simp

/-- For `1 ≤ n`, the constant term `(josuatVergesP n).eval 0` vanishes for even `n` and equals the
Euler zigzag number `Nat.eulerZigzag n` for odd `n`. -/
theorem eval_zero_josuatVergesP {n : ℕ} (hn : 1 ≤ n) :
    (josuatVergesP n).eval 0 = if Even n then 0 else (Nat.eulerZigzag n : ℤ) := by
  rw [josuatVergesP_def, eval_zero_jvSum]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte, show (Finset.univ.filter fun σ : Perm (Fin n) ↦
      topDoubleMonotone σ = 0) = ∅ by ext σ; simp [topDoubleMonotone_eq_zero_iff hn, hev]]; simp
  · simp only [hev, ↓reduceIte, Nat.eulerZigzag_def, show (Finset.univ.filter fun σ : Perm (Fin n) ↦
      topDoubleMonotone σ = 0) = upDownPerms n by
      ext σ; simp [topDoubleMonotone_eq_zero_iff hn, hev, mem_upDownPerms_iff]]

/-- For every `n : ℕ`, the constant term `(josuatVergesQ n).eval 0` equals the Euler zigzag number
`Nat.eulerZigzag n` for even `n` and vanishes for odd `n`. -/
theorem eval_zero_josuatVergesQ (n : ℕ) :
    (josuatVergesQ n).eval 0 = if Even n then (Nat.eulerZigzag n : ℤ) else 0 := by
  rw [josuatVergesQ_def, eval_zero_jvSum]
  by_cases hev : Even n
  · simp only [hev, ↓reduceIte, Nat.eulerZigzag_def, ← card_downUpPerms_eq_card_upDownPerms,
      show (Finset.univ.filter fun σ : Perm (Fin n) ↦ zeroTopDoubleMonotone σ = 0) =
        downUpPerms n by
        ext σ; simp [zeroTopDoubleMonotone_eq_zero_iff, hev, mem_downUpPerms_iff]]
  · simp only [hev, ↓reduceIte, show (Finset.univ.filter fun σ : Perm (Fin n) ↦
      zeroTopDoubleMonotone σ = 0) = ∅ by ext σ; simp [zeroTopDoubleMonotone_eq_zero_iff, hev]]
    simp

/-- For `1 ≤ n`, the sum of the constant terms of `josuatVergesP n` and `josuatVergesQ n` equals
the Euler zigzag number `Nat.eulerZigzag n`. -/
theorem eval_zero_josuatVergesP_add_josuatVergesQ {n : ℕ} (hn : 1 ≤ n) :
    (josuatVergesP n).eval 0 + (josuatVergesQ n).eval 0 = (Nat.eulerZigzag n : ℤ) := by
  rw [eval_zero_josuatVergesP hn, eval_zero_josuatVergesQ]; split_ifs <;> simp

end JosuatVerges

/-! ### Non-vacuity and benchmark witnesses on `Perm (Fin 3)` -/

section Witnesses

/-- Non-vacuity witness on `Perm (Fin 3)` realizing a top-framed double ascent, double descent,
valley, and peak simultaneously across permutations of `Fin 3`. -/
theorem exists_topFramedClassifications_fin3 :
    (∃ (σ : Perm (Fin 3)) (i : Fin 3), IsTopDoubleAscent σ i) ∧
      (∃ (σ : Perm (Fin 3)) (i : Fin 3), IsTopDoubleDescent σ i) ∧
      (∃ (σ : Perm (Fin 3)) (i : Fin 3), IsTopValley σ i) ∧
      (∃ (σ : Perm (Fin 3)) (i : Fin 3), IsTopPeak σ i) :=
  ⟨⟨1, 1, by decide⟩, ⟨Fin.revPerm, 0, by decide⟩, ⟨1, 0, by decide⟩,
    ⟨Equiv.swap 1 2, 1, by decide⟩⟩

/-- Non-vacuity witness on `Perm (Fin 3)` realizing a zero-top-framed double ascent, double
descent, valley, and peak across permutations of `Fin 3`. -/
theorem exists_zeroTopFramedClassifications_fin3 :
    (∃ (σ : Perm (Fin 3)) (i : Fin 3), IsZeroTopDoubleAscent σ i) ∧
      (∃ (σ : Perm (Fin 3)) (i : Fin 3), IsZeroTopDoubleDescent σ i) ∧
      (∃ (σ : Perm (Fin 3)) (i : Fin 3), IsZeroTopValley σ i) ∧
      (∃ (σ : Perm (Fin 3)) (i : Fin 3), IsZeroTopPeak σ i) :=
  ⟨⟨1, 0, by decide⟩, ⟨Fin.revPerm, 1, by decide⟩, ⟨Fin.revPerm, 2, by decide⟩,
    ⟨Fin.revPerm, 0, by decide⟩⟩

/-- Concrete benchmark evaluation of `josuatVergesP 3 = 2 + 8 X^2 + 6 X^4` via the insertion
recurrence on `Perm (Fin 3)`. -/
theorem josuatVergesP_three :
    josuatVergesP 3 = 2 + 8 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 4 := by
  have h2 : josuatVergesP 2 =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 3 := by
    rw [josuatVergesP_succ (by omega), josuatVergesP_one, Polynomial.derivative_add,
      Polynomial.derivative_one, zero_add, Polynomial.derivative_X_pow]
    simp only [map_ofNat, Nat.cast_ofNat]; ring
  rw [josuatVergesP_succ (by omega), h2, Polynomial.derivative_add, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  simp only [map_ofNat, Nat.cast_ofNat]; ring

/-- Concrete benchmark evaluation of `josuatVergesQ 3 = 5 X + 6 X^3` via the insertion recurrence
on `Perm (Fin 3)`. -/
theorem josuatVergesQ_three :
    josuatVergesQ 3 = 5 * Polynomial.X + 6 * Polynomial.X ^ 3 := by
  have h2 : josuatVergesQ 2 = 1 + Polynomial.C 2 * Polynomial.X ^ 2 := by
    rw [josuatVergesQ_succ 1, josuatVergesQ_one, Polynomial.derivative_X]
    simp only [map_ofNat]; ring
  rw [josuatVergesQ_succ 2, h2, Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
    Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  simp only [map_ofNat, Nat.cast_ofNat]; ring

end Witnesses

end PaperLib.Equiv.Perm
