/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import Mathlib.Basic.Finite.Sum
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Binary Gaussian Elimination over $\mathbb{Z}/2\mathbb{Z}$

Formalizes an executable Gauss–Jordan elimination algorithm over `List Bool` for linear systems
`A *ᵥ x = b` over `ZMod 2`, proves exact soundness and completeness via a column-prefix loop
invariant, establishes `ComputableInPolyTime` and `InP` membership via `ArrayMachine` combinators
under standard Lean axioms, and exhibits concrete $2 \times 2$ solvable and unsolvable witnesses.

## Main definitions

- `PaperLib.Computability.boolToZMod2`: canonical embedding of `Bool` into `ZMod 2`.
- `PaperLib.Computability.binaryGaussJordanInit`,
  `PaperLib.Computability.binaryGaussJordanStep`,
  `PaperLib.Computability.binaryGaussJordanRun`,
  `PaperLib.Computability.binaryGaussJordanConsistent`: executable Gauss–Jordan elimination over
  `List Bool` and its consistency check.

## Main results

- `PaperLib.Computability.boolToZMod2_xor`, `PaperLib.Computability.boolToZMod2_and`,
  `PaperLib.Computability.boolToZMod2_injective`: algebraic homomorphism and injectivity
  properties of `boolToZMod2`.
- `PaperLib.Computability.binaryGaussJordanConsistent_eq_true_iff`: exact soundness and
  completeness of executable Gauss–Jordan elimination over `ZMod 2`.
- `PaperLib.Computability.ComputableInPolyTime.exists_zmod_two_mulVec_eq`,
  `PaperLib.Computability.InP.of_exists_zmod_two_mulVec_eq`: deterministic polynomial-time
  computability and `InP` membership for `ZMod 2` linear-system solvability.

## References

- J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, `ISBN 978-1-107-03903-2`.
- T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*, 2nd ed.,
  MIT Press, 2001, `ISBN 0-262-03293-7`.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, `ISBN 978-0-521-42426-4`.
- J. Edmonds, *Systems of distinct representatives and linear algebra*, Journal of Research of the
  National Bureau of Standards, Section B **71B** (1967), no. 4, 241–245,
  `doi:10.6028/jres.071b.033`.
* J. A. De Loera, C. Hillar, P. N. Malkin, M. Omar, *Recognizing Graph Theoretic Properties with
  Polynomial Ideals*, arXiv:1002.4435 (2010) (source licensed under CC BY 3.0).
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### Section 1: Canonical `Bool` to `ZMod 2` Conversion -/

/-- Canonical embedding of Boolean values into `ZMod 2`, mapping `false` to `0` and `true`
to `1`. -/
@[expose]
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Definitional unfolding of `PaperLib.Computability.boolToZMod2`. -/
theorem boolToZMod2_def (b : Bool) : boolToZMod2 b = if b then 1 else 0 := by rfl

/-- Evaluation of `PaperLib.Computability.boolToZMod2` on `false`. -/
@[simp, grind =]
theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl

/-- Evaluation of `PaperLib.Computability.boolToZMod2` on `true`. -/
@[simp, grind =]
theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

/-- `PaperLib.Computability.boolToZMod2` converts Boolean exclusive-or to addition in `ZMod 2`. -/
@[simp]
theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

/-- `PaperLib.Computability.boolToZMod2` converts Boolean conjunction to multiplication in
`ZMod 2`. -/
@[simp, grind =]
theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> simp

/-- Injectivity of `PaperLib.Computability.boolToZMod2`. -/
theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h; cases a <;> cases b <;> simp_all

/-- Equivalence of equality under `PaperLib.Computability.boolToZMod2`. -/
@[simp, grind =]
theorem boolToZMod2_eq_iff (a b : Bool) : boolToZMod2 a = boolToZMod2 b ↔ a = b :=
  boolToZMod2_injective.eq_iff

/-- `boolToZMod2 b = 0` holds if and only if `b = false`. -/
@[simp, grind =]
theorem boolToZMod2_eq_zero_iff (b : Bool) : boolToZMod2 b = 0 ↔ b = false := by
  cases b <;> decide

/-- `boolToZMod2 b = 1` holds if and only if `b = true`. -/
@[simp, grind =]
theorem boolToZMod2_eq_one_iff (b : Bool) : boolToZMod2 b = 1 ↔ b = true := by
  cases b <;> decide

/-! ### Section 2: Executable Gauss--Jordan State and Step Functions over `List Bool` -/

/-- Initial bit-array state of length `rows * (cols + 1) + rows` encoding `[M | rhs]` in
row-major order followed by `rows` cleared pivot-used flags (`false`). -/
@[expose]
def binaryGaussJordanInit (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    List Bool :=
  (List.range (rows * (cols + 1) + rows)).map fun idx ↦
    if idx < rows * (cols + 1) then
      if idx % (cols + 1) < cols then coeff (idx / (cols + 1)) (idx % (cols + 1))
      else rhs (idx / (cols + 1))
    else false

/-- Definitional unfolding of `PaperLib.Computability.binaryGaussJordanInit`. -/
theorem binaryGaussJordanInit_def (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    binaryGaussJordanInit rows cols coeff rhs =
      (List.range (rows * (cols + 1) + rows)).map fun idx ↦
        if idx < rows * (cols + 1) then
          if idx % (cols + 1) < cols then coeff (idx / (cols + 1)) (idx % (cols + 1))
          else rhs (idx / (cols + 1))
        else false := by rfl

/-- Length of the initial Gauss–Jordan state `binaryGaussJordanInit`. -/
@[simp, grind =]
theorem length_binaryGaussJordanInit (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    (binaryGaussJordanInit rows cols coeff rhs).length = rows * (cols + 1) + rows := by
  simp [binaryGaussJordanInit]

/-- One column-elimination step of Gauss–Jordan over `ZMod 2` at column `c`: selects the least
unused row `p < rows` with entry `true` at column `c` (when `c < cols`), marks `p` as used, and
adds row `p` modulo `2` to every other row `r ≠ p` having entry `true` at column `c`. -/
@[expose]
def binaryGaussJordanStep (rows cols c : ℕ) (st : List Bool) : List Bool :=
  let isCand (p : ℕ) : Bool :=
    decide (c < cols) && !(st.getD (rows * (cols + 1) + p) false) &&
      st.getD (p * (cols + 1) + c) false
  let isPivot (p : ℕ) : Bool := isCand p && (List.range p).all fun q ↦ !(isCand q)
  (List.range (rows * (cols + 1) + rows)).map fun idx ↦
    if idx < rows * (cols + 1) then
      let r := idx / (cols + 1); let j := idx % (cols + 1)
      let doXor := (List.range rows).any fun p ↦
        isPivot p && !(decide (p = r)) &&
          st.getD (r * (cols + 1) + c) false && st.getD (p * (cols + 1) + j) false
      xor (st.getD (r * (cols + 1) + j) false) doXor
    else st.getD (rows * (cols + 1) + (idx - rows * (cols + 1))) false ||
      isPivot (idx - rows * (cols + 1))

/-- Definitional unfolding of `PaperLib.Computability.binaryGaussJordanStep`. -/
theorem binaryGaussJordanStep_def (rows cols c : ℕ) (st : List Bool) :
    binaryGaussJordanStep rows cols c st =
      let isCand (p : ℕ) : Bool :=
        decide (c < cols) && !(st.getD (rows * (cols + 1) + p) false) &&
          st.getD (p * (cols + 1) + c) false
      let isPivot (p : ℕ) : Bool := isCand p && (List.range p).all fun q ↦ !(isCand q)
      (List.range (rows * (cols + 1) + rows)).map fun idx ↦
        if idx < rows * (cols + 1) then
          let r := idx / (cols + 1); let j := idx % (cols + 1)
          let doXor := (List.range rows).any fun p ↦
            isPivot p && !(decide (p = r)) &&
              st.getD (r * (cols + 1) + c) false && st.getD (p * (cols + 1) + j) false
          xor (st.getD (r * (cols + 1) + j) false) doXor
        else st.getD (rows * (cols + 1) + (idx - rows * (cols + 1))) false ||
          isPivot (idx - rows * (cols + 1)) := by rfl

/-- Length of the state returned by `binaryGaussJordanStep`. -/
@[simp, grind =]
theorem length_binaryGaussJordanStep (rows cols c : ℕ) (st : List Bool) :
    (binaryGaussJordanStep rows cols c st).length = rows * (cols + 1) + rows := by
  simp [binaryGaussJordanStep]

/-- Full Gauss–Jordan elimination over columns `c = 0, ..., cols - 1`, via `iterUnary`. -/
@[expose]
def binaryGaussJordanRun (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    List Bool :=
  iterUnary (fun p ↦ binaryGaussJordanStep rows cols p.1.2 p.2)
    (fun _ ↦ binaryGaussJordanInit rows cols coeff rhs) () cols

/-- Definitional unfolding of `PaperLib.Computability.binaryGaussJordanRun`. -/
theorem binaryGaussJordanRun_def (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    binaryGaussJordanRun rows cols coeff rhs =
      iterUnary (fun p ↦ binaryGaussJordanStep rows cols p.1.2 p.2)
        (fun _ ↦ binaryGaussJordanInit rows cols coeff rhs) () cols := by rfl

/-- Length of the final Gauss–Jordan state `binaryGaussJordanRun`. -/
@[simp, grind =]
theorem length_binaryGaussJordanRun (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    (binaryGaussJordanRun rows cols coeff rhs).length = rows * (cols + 1) + rows := by
  rw [binaryGaussJordanRun_def]
  cases cols with
  | zero => rw [iterUnary_zero]; exact length_binaryGaussJordanInit rows 0 coeff rhs
  | succ k => rw [iterUnary_succ]; exact length_binaryGaussJordanStep rows (k + 1) k _

/-- Consistency check on a reduced Gauss–Jordan state: `true` iff every unused row `r < rows`
has right-hand side entry `false`. -/
@[expose]
def binaryGaussJordanConsistent (rows cols : ℕ) (st : List Bool) : Bool :=
  (List.range rows).all fun r ↦
    st.getD (rows * (cols + 1) + r) false || !(st.getD (r * (cols + 1) + cols) false)

/-- Definitional unfolding of `PaperLib.Computability.binaryGaussJordanConsistent`. -/
theorem binaryGaussJordanConsistent_def (rows cols : ℕ) (st : List Bool) :
    binaryGaussJordanConsistent rows cols st =
      (List.range rows).all fun r ↦
        st.getD (rows * (cols + 1) + r) false ||
          !(st.getD (r * (cols + 1) + cols) false) := by rfl

/-! ### Section 3: Loop-Invariant Correctness over `ZMod 2` -/

private def gjEntry (st : List Bool) (cols r j : ℕ) : Bool :=
  st.getD (r * (cols + 1) + j) false

private def gjUsed (st : List Bool) (rows cols r : ℕ) : Bool :=
  st.getD (rows * (cols + 1) + r) false

private def gjPivotCand (rows cols c : ℕ) (st : List Bool) (p : ℕ) : Bool :=
  decide (c < cols) && !(gjUsed st rows cols p) && gjEntry st cols p c

private def gjFirstPivot (rows cols c : ℕ) (st : List Bool) (p : ℕ) : Bool :=
  gjPivotCand rows cols c st p && (List.range p).all fun q ↦ !(gjPivotCand rows cols c st q)

private def gjXorPivot (rows cols c : ℕ) (st : List Bool) (r j : ℕ) : Bool :=
  (List.range rows).any fun p ↦
    gjFirstPivot rows cols c st p && !(decide (p = r)) &&
      gjEntry st cols r c && gjEntry st cols p j

private lemma getD_map_range {n : ℕ} (f : ℕ → Bool) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private lemma entry_idx_lt {rows cols r j : ℕ} (hr : r < rows) (hj : j ≤ cols) :
    r * (cols + 1) + j < rows * (cols + 1) :=
  (by rw [Nat.add_one_mul]; omega : r * (cols + 1) + j < (r + 1) * (cols + 1)).trans_le
    (Nat.mul_le_mul_right _ hr)

private lemma entry_idx_div_mod {cols r j : ℕ} (hj : j ≤ cols) :
    (r * (cols + 1) + j) / (cols + 1) = r ∧ (r * (cols + 1) + j) % (cols + 1) = j := by
  have hpos := Nat.succ_pos cols
  have hlt := Nat.lt_succ_of_le hj
  refine ⟨?_, ?_⟩
  · rw [Nat.mul_comm r (cols + 1), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
  · rw [Nat.mul_comm r (cols + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma gjEntry_init {rows cols : ℕ} (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool)
    {r j : ℕ} (hr : r < rows) (hj : j ≤ cols) :
    gjEntry (binaryGaussJordanInit rows cols coeff rhs) cols r j =
      if j < cols then coeff r j else rhs r := by
  have hlt := entry_idx_lt hr hj
  obtain ⟨hdiv, hmod⟩ := entry_idx_div_mod (r := r) hj
  simp only [gjEntry, binaryGaussJordanInit]
  rw [getD_map_range _ (by omega : r * (cols + 1) + j < rows * (cols + 1) + rows),
    ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc, hdiv, hmod]

private lemma gjUsed_init {rows cols : ℕ} (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool)
    {r : ℕ} (hr : r < rows) :
    gjUsed (binaryGaussJordanInit rows cols coeff rhs) rows cols r = false := by
  simp only [gjUsed, binaryGaussJordanInit]
  rw [getD_map_range _ (by omega : rows * (cols + 1) + r < rows * (cols + 1) + rows),
    ite_eq_right_iff.mpr fun hc ↦ by omega]

private lemma gjEntry_step {rows cols c : ℕ} (st : List Bool)
    {r j : ℕ} (hr : r < rows) (hj : j ≤ cols) :
    gjEntry (binaryGaussJordanStep rows cols c st) cols r j =
      xor (gjEntry st cols r j) (gjXorPivot rows cols c st r j) := by
  have hlt := entry_idx_lt hr hj
  obtain ⟨hdiv, hmod⟩ := entry_idx_div_mod (r := r) hj
  simp only [gjEntry, binaryGaussJordanStep]
  rw [getD_map_range _ (by omega : r * (cols + 1) + j < rows * (cols + 1) + rows),
    ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc, hdiv, hmod]; rfl

private lemma gjUsed_step {rows cols c : ℕ} (st : List Bool) {r : ℕ} (hr : r < rows) :
    gjUsed (binaryGaussJordanStep rows cols c st) rows cols r =
      (gjUsed st rows cols r || gjFirstPivot rows cols c st r) := by
  simp only [gjUsed, binaryGaussJordanStep]
  rw [getD_map_range _ (by omega : rows * (cols + 1) + r < rows * (cols + 1) + rows),
    ite_eq_right_iff.mpr fun hc ↦ by omega]
  simp only [Nat.add_sub_cancel_left]; rfl

private lemma exists_unique_gjFirstPivot {rows cols c : ℕ} {st : List Bool}
    (h : ∃ p < rows, gjPivotCand rows cols c st p = true) :
    ∃ p₀ < rows, gjPivotCand rows cols c st p₀ = true ∧
      ∀ p < rows, gjFirstPivot rows cols c st p = decide (p = p₀) := by
  let p₀ := Nat.find h
  have hp₀ : p₀ < rows ∧ gjPivotCand rows cols c st p₀ = true := Nat.find_spec h
  have hmin : ∀ q < p₀, gjPivotCand rows cols c st q = false := fun q hq ↦
    Bool.eq_false_iff.mpr fun hq' ↦ Nat.find_min h hq ⟨hq.trans hp₀.1, hq'⟩
  refine ⟨p₀, hp₀.1, hp₀.2, fun p _ ↦ ?_⟩
  rcases lt_trichotomy p p₀ with hlt | hpeq | hgt
  · simp [gjFirstPivot, hmin p hlt, hlt.ne]
  · simp only [gjFirstPivot, hpeq, hp₀.2, decide_true, Bool.true_and, List.all_eq_true,
      List.mem_range, Bool.not_eq_true']
    exact hmin
  · have hfa : ((List.range p).all fun q ↦ !(gjPivotCand rows cols c st q)) = false := by
      rw [Bool.eq_false_iff]; intro hall; rw [List.all_eq_true] at hall
      have hq := hall p₀ (List.mem_range.mpr hgt); simp [hp₀.2] at hq
    simp [gjFirstPivot, hfa, hgt.ne']

private lemma gjFirstPivot_eq_false_of_none {rows cols c : ℕ} {st : List Bool}
    (h : ¬ ∃ p < rows, gjPivotCand rows cols c st p = true) {p : ℕ} (hp : p < rows) :
    gjFirstPivot rows cols c st p = false := by
  simp [gjFirstPivot, Bool.eq_false_iff.mpr fun hc ↦ h ⟨p, hp, hc⟩]

private lemma gjXorPivot_of_none {rows cols c : ℕ} {st : List Bool}
    (h : ¬ ∃ p < rows, gjPivotCand rows cols c st p = true) (r j : ℕ) :
    gjXorPivot rows cols c st r j = false := by
  simp only [gjXorPivot, List.any_eq_false, List.mem_range]
  intro p hp; simp [gjFirstPivot_eq_false_of_none h hp]

private lemma gjXorPivot_of_unique {rows cols c p₀ : ℕ} {st : List Bool} (hp₀ : p₀ < rows)
    (huniq : ∀ p < rows, gjFirstPivot rows cols c st p = decide (p = p₀)) (r j : ℕ) :
    gjXorPivot rows cols c st r j =
      (!(decide (r = p₀)) && gjEntry st cols r c && gjEntry st cols p₀ j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [gjXorPivot, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨p, hp, ⟨⟨⟨hfp, hpr⟩, hrc⟩, hpj⟩⟩
    rw [huniq p hp, decide_eq_true_eq] at hfp; subst hfp
    exact ⟨⟨Ne.symm hpr, hrc⟩, hpj⟩
  · rintro ⟨⟨hrp, hrc⟩, hpj⟩
    exact ⟨p₀, hp₀, ⟨⟨⟨by rw [huniq p₀ hp₀]; simp, Ne.symm hrp⟩, hrc⟩, hpj⟩⟩

private def gjRowSum {rows : ℕ} (st : List Bool) (cols : ℕ) (x : Fin cols → ZMod 2)
    (r : Fin rows) : ZMod 2 :=
  ∑ c : Fin cols, boolToZMod2 (gjEntry st cols r.val c.val) * x c

private def GaussJordanInv (rows cols k : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool)
    (st : List Bool) : Prop :=
  st.length = rows * (cols + 1) + rows ∧
  (∀ x : Fin cols → ZMod 2,
    (∀ r : Fin rows, ∑ c : Fin cols, boolToZMod2 (coeff r.val c.val) * x c =
        boolToZMod2 (rhs r.val)) ↔
      (∀ r : Fin rows, gjRowSum st cols x r = boolToZMod2 (gjEntry st cols r.val cols))) ∧
  (∀ r < rows, gjUsed st rows cols r = true →
    ∃ p < k, gjEntry st cols r p = true ∧
      (∀ j < p, gjEntry st cols r j = false) ∧
      (∀ r' < rows, r' ≠ r → gjEntry st cols r' p = false)) ∧
  (∀ r < rows, gjUsed st rows cols r = false → ∀ j < k, gjEntry st cols r j = false)

private lemma gjRowSum_congr {rows cols : ℕ} {st₁ st₂ : List Bool} {x : Fin cols → ZMod 2}
    {r : Fin rows} (h : ∀ j < cols, gjEntry st₁ cols r.val j = gjEntry st₂ cols r.val j) :
    gjRowSum st₁ cols x r = gjRowSum st₂ cols x r :=
  Finset.sum_congr rfl fun c _ ↦ by rw [h c.val c.isLt]

private lemma gjRowSum_xor {rows cols : ℕ} {st₁ st₂ : List Bool} {x : Fin cols → ZMod 2}
    {r p₀ : Fin rows}
    (h : ∀ j < cols,
      gjEntry st₁ cols r.val j = xor (gjEntry st₂ cols r.val j) (gjEntry st₂ cols p₀.val j)) :
    gjRowSum st₁ cols x r = gjRowSum st₂ cols x r + gjRowSum st₂ cols x p₀ := by
  simp only [gjRowSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ by rw [h c.val c.isLt, boolToZMod2_xor, add_mul]

private lemma gaussJordanInv_init (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    GaussJordanInv rows cols 0 coeff rhs (binaryGaussJordanInit rows cols coeff rhs) := by
  let st₀ := binaryGaussJordanInit rows cols coeff rhs
  have hsum : ∀ (x : Fin cols → ZMod 2) (r : Fin rows),
      gjRowSum st₀ cols x r = ∑ c : Fin cols, boolToZMod2 (coeff r.val c.val) * x c := fun x r ↦
    Finset.sum_congr rfl fun c _ ↦ by
      rw [gjEntry_init coeff rhs r.isLt (Nat.le_of_lt c.isLt)]; simp [c.isLt]
  have hrhs : ∀ r : Fin rows, gjEntry st₀ cols r.val cols = rhs r.val := fun r ↦ by
    rw [gjEntry_init coeff rhs r.isLt le_rfl]; simp
  refine ⟨length_binaryGaussJordanInit rows cols coeff rhs, fun x ↦ ?_, ?_, ?_⟩
  · constructor <;> intro hx r
    · rw [hsum x r, hrhs r]; exact hx r
    · have h := hx r; rwa [hsum x r, hrhs r] at h
  · intro r hr hused; rw [gjUsed_init coeff rhs hr] at hused; cases hused
  · intro r _ _ j hj; exact absurd hj (Nat.not_lt_zero j)

private lemma gjEntry_step_pivot_col {rows cols k p₀ r : ℕ} {st : List Bool}
    (hk : k < cols) (hp₀ : p₀ < rows) (hr : r < rows)
    (hp₀_entry : gjEntry st cols p₀ k = true)
    (huniq : ∀ p < rows, gjFirstPivot rows cols k st p = decide (p = p₀)) :
    gjEntry (binaryGaussJordanStep rows cols k st) cols r k = decide (r = p₀) := by
  rw [gjEntry_step st hr (Nat.le_of_lt hk), gjXorPivot_of_unique hp₀ huniq r k]
  by_cases h : r = p₀
  · simp [h, hp₀_entry]
  · cases gjEntry st cols r k <;> simp [h, hp₀_entry]

private lemma gaussJordanInv_step_of_pivot {rows cols k : ℕ} {coeff : ℕ → ℕ → Bool}
    {rhs : ℕ → Bool} {st : List Bool} (hk : k < cols)
    (hsol : ∀ x : Fin cols → ZMod 2,
      (∀ r : Fin rows, ∑ c : Fin cols, boolToZMod2 (coeff r.val c.val) * x c =
        boolToZMod2 (rhs r.val)) ↔
        (∀ r : Fin rows, gjRowSum st cols x r = boolToZMod2 (gjEntry st cols r.val cols)))
    (hused : ∀ r < rows, gjUsed st rows cols r = true →
      ∃ p < k, gjEntry st cols r p = true ∧
        (∀ j < p, gjEntry st cols r j = false) ∧
        (∀ r' < rows, r' ≠ r → gjEntry st cols r' p = false))
    (hunused : ∀ r < rows, gjUsed st rows cols r = false → ∀ j < k, gjEntry st cols r j = false)
    (hpiv : ∃ p < rows, gjPivotCand rows cols k st p = true) :
    GaussJordanInv rows cols (k + 1) coeff rhs (binaryGaussJordanStep rows cols k st) := by
  let st' := binaryGaussJordanStep rows cols k st
  obtain ⟨p₀, hp₀, hp₀_cand, huniq⟩ := exists_unique_gjFirstPivot hpiv
  simp only [gjPivotCand, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp₀_cand
  obtain ⟨⟨_, hp₀_unused⟩, hp₀_entry⟩ := hp₀_cand
  have hx_entry : ∀ r < rows, ∀ j ≤ cols, gjEntry st' cols r j =
      if (!(decide (r = p₀)) && gjEntry st cols r k) = true then
        xor (gjEntry st cols r j) (gjEntry st cols p₀ j)
      else gjEntry st cols r j := fun r hr j hj ↦ by
    rw [gjEntry_step st hr hj, gjXorPivot_of_unique hp₀ huniq r j]
    cases (!(decide (r = p₀)) && gjEntry st cols r k) <;> simp
  have hlt_k : ∀ r < rows, ∀ j < k, gjEntry st' cols r j = gjEntry st cols r j :=
    fun r hr j hj ↦ by
      rw [gjEntry_step st hr (Nat.le_of_lt (hj.trans hk)),
        gjXorPivot_of_unique hp₀ huniq r j, hunused p₀ hp₀ hp₀_unused j hj]; simp
  refine ⟨length_binaryGaussJordanStep rows cols k st, ?_, ?_, ?_⟩
  · -- Step 1: Row-addition preserves solution equivalence over ZMod 2.
    intro x; rw [hsol x]
    have hrow_xor : ∀ r : Fin rows, (!(decide (r.val = p₀)) && gjEntry st cols r.val k) = true →
        gjRowSum st' cols x r = gjRowSum st cols x r + gjRowSum st cols x ⟨p₀, hp₀⟩ ∧
        gjEntry st' cols r.val cols = xor (gjEntry st cols r.val cols) (gjEntry st cols p₀ cols) :=
      fun r ha ↦ ⟨gjRowSum_xor fun j hj ↦ by
        rw [hx_entry r.val r.isLt j (Nat.le_of_lt hj), ite_eq_left_iff.mpr fun hn ↦ absurd ha hn],
        by rw [hx_entry r.val r.isLt cols le_rfl, ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]⟩
    have hrow_keep : ∀ r : Fin rows, ¬((!(decide (r.val = p₀)) && gjEntry st cols r.val k) = true) →
        gjRowSum st' cols x r = gjRowSum st cols x r ∧
        gjEntry st' cols r.val cols = gjEntry st cols r.val cols :=
      fun r ha ↦ ⟨gjRowSum_congr fun j hj ↦ by
        rw [hx_entry r.val r.isLt j (Nat.le_of_lt hj), ite_eq_right_iff.mpr fun hp ↦ absurd hp ha],
        by rw [hx_entry r.val r.isLt cols le_rfl, ite_eq_right_iff.mpr fun hp ↦ absurd hp ha]⟩
    constructor
    · intro hst r
      by_cases ha : (!(decide (r.val = p₀)) && gjEntry st cols r.val k) = true
      · rcases hrow_xor r ha with ⟨hs, hr⟩; rw [hs, hr, boolToZMod2_xor, hst r, hst ⟨p₀, hp₀⟩]
      · rcases hrow_keep r ha with ⟨hs, hr⟩; rw [hs, hr]; exact hst r
    · intro hst' r
      have hp₀_k := hrow_keep ⟨p₀, hp₀⟩ (by simp)
      have hp₀_eq : gjRowSum st cols x ⟨p₀, hp₀⟩ = boolToZMod2 (gjEntry st cols p₀ cols) := by
        have h := hst' ⟨p₀, hp₀⟩; rwa [hp₀_k.1, hp₀_k.2] at h
      by_cases ha : (!(decide (r.val = p₀)) && gjEntry st cols r.val k) = true
      · rcases hrow_xor r ha with ⟨hs, hr⟩
        have h := hst' r; rw [hs, hr, boolToZMod2_xor, hp₀_eq] at h; exact add_right_cancel h
      · rcases hrow_keep r ha with ⟨hs, hr⟩; have h := hst' r; rwa [hs, hr] at h
  · -- Step 2: Pivot invariant for used rows, including the new pivot row p₀ at column k.
    intro r hr hused'
    rw [gjUsed_step st hr, huniq r hr] at hused'
    by_cases hrp : r = p₀
    · rw [hrp]; refine ⟨k, Nat.lt_succ_self k, ?_, ?_, ?_⟩
      · simpa using gjEntry_step_pivot_col hk hp₀ hp₀ hp₀_entry huniq
      · intro j hj; rw [hlt_k p₀ hp₀ j hj]; exact hunused p₀ hp₀ hp₀_unused j hj
      · intro r' hr' hne
        simpa [hne] using gjEntry_step_pivot_col hk hp₀ hr' hp₀_entry huniq
    · obtain ⟨p, hpk, hpr, hjp, hcol⟩ := hused r hr (by simpa [hrp] using hused')
      exact ⟨p, Nat.lt_succ_of_lt hpk, by rwa [hlt_k r hr p hpk],
        fun j hj ↦ by rw [hlt_k r hr j (hj.trans hpk)]; exact hjp j hj,
        fun r' hr' hne ↦ by rw [hlt_k r' hr' p hpk]; exact hcol r' hr' hne⟩
  · -- Step 3: Remaining unused rows stay zero across all columns < k + 1.
    intro r hr hunused' j hj
    rw [gjUsed_step st hr, huniq r hr, Bool.or_eq_false_iff] at hunused'
    have hne : r ≠ p₀ := by simpa using hunused'.2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjeq
    · rw [gjEntry_step st hr (Nat.le_of_lt (hjk.trans hk)),
        gjXorPivot_of_unique hp₀ huniq r j, hunused p₀ hp₀ hp₀_unused j hjk]
      simpa using hunused r hr hunused'.1 j hjk
    · rw [hjeq]
      simpa [hne] using gjEntry_step_pivot_col hk hp₀ hr hp₀_entry huniq

private lemma gaussJordanInv_step_of_no_pivot {rows cols k : ℕ} {coeff : ℕ → ℕ → Bool}
    {rhs : ℕ → Bool} {st : List Bool} (hk : k < cols)
    (hsol : ∀ x : Fin cols → ZMod 2,
      (∀ r : Fin rows, ∑ c : Fin cols, boolToZMod2 (coeff r.val c.val) * x c =
        boolToZMod2 (rhs r.val)) ↔
        (∀ r : Fin rows, gjRowSum st cols x r = boolToZMod2 (gjEntry st cols r.val cols)))
    (hused : ∀ r < rows, gjUsed st rows cols r = true →
      ∃ p < k, gjEntry st cols r p = true ∧
        (∀ j < p, gjEntry st cols r j = false) ∧
        (∀ r' < rows, r' ≠ r → gjEntry st cols r' p = false))
    (hunused : ∀ r < rows, gjUsed st rows cols r = false → ∀ j < k, gjEntry st cols r j = false)
    (hpiv : ¬ ∃ p < rows, gjPivotCand rows cols k st p = true) :
    GaussJordanInv rows cols (k + 1) coeff rhs (binaryGaussJordanStep rows cols k st) := by
  let st' := binaryGaussJordanStep rows cols k st
  have hsame : ∀ r < rows, ∀ j ≤ cols, gjEntry st' cols r j = gjEntry st cols r j :=
    fun r hr j hj ↦ by rw [gjEntry_step st hr hj, gjXorPivot_of_none hpiv r j]; simp
  refine ⟨length_binaryGaussJordanStep rows cols k st, ?_, ?_, ?_⟩
  · intro x; rw [hsol x]
    have hrow : ∀ r : Fin rows, gjRowSum st' cols x r = gjRowSum st cols x r ∧
        gjEntry st' cols r.val cols = gjEntry st cols r.val cols := fun r ↦
      ⟨gjRowSum_congr fun j hj ↦ hsame r.val r.isLt j
          (Nat.le_of_lt hj), hsame r.val r.isLt cols le_rfl⟩
    constructor <;> intro h r
    · rw [(hrow r).1, (hrow r).2]; exact h r
    · have hr := h r; rwa [(hrow r).1, (hrow r).2] at hr
  · intro r hr hused'
    rw [gjUsed_step st hr, gjFirstPivot_eq_false_of_none hpiv hr, Bool.or_false] at hused'
    obtain ⟨p, hpk, hpr, hjp, hcol⟩ := hused r hr hused'
    exact ⟨p, Nat.lt_succ_of_lt hpk, by rwa [hsame r hr p (Nat.le_of_lt (hpk.trans hk))],
      fun j hj ↦ by rw [hsame r hr j (Nat.le_of_lt ((hj.trans hpk).trans hk))]; exact hjp j hj,
      fun r' hr' hne ↦ by
        rw [hsame r' hr' p (Nat.le_of_lt (hpk.trans hk))]; exact hcol r' hr' hne⟩
  · intro r hr hunused' j hj
    rw [gjUsed_step st hr, gjFirstPivot_eq_false_of_none hpiv hr, Bool.or_false] at hunused'
    rw [hsame r hr j (by omega : j ≤ cols)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjeq
    · exact hunused r hr hunused' j hjk
    · rw [hjeq]; by_contra htrue
      exact hpiv ⟨r, hr, by simp [gjPivotCand, hk, hunused', Bool.eq_true_of_not_eq_false htrue]⟩

private lemma gaussJordanInv_step {rows cols k : ℕ} {coeff : ℕ → ℕ → Bool} {rhs : ℕ → Bool}
    {st : List Bool} (hk : k < cols) (hinv : GaussJordanInv rows cols k coeff rhs st) :
    GaussJordanInv rows cols (k + 1) coeff rhs (binaryGaussJordanStep rows cols k st) := by
  rcases hinv with ⟨_, hsol, hused, hunused⟩
  by_cases hpiv : ∃ p < rows, gjPivotCand rows cols k st p = true
  · exact gaussJordanInv_step_of_pivot hk hsol hused hunused hpiv
  · exact gaussJordanInv_step_of_no_pivot hk hsol hused hunused hpiv

private lemma gaussJordanInv_prefix (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    ∀ k ≤ cols, GaussJordanInv rows cols k coeff rhs
      (iterUnary (fun p ↦ binaryGaussJordanStep rows cols p.1.2 p.2)
        (fun _ ↦ binaryGaussJordanInit rows cols coeff rhs) () k) := by
  intro k hk; induction k with
  | zero => rw [iterUnary_zero]; exact gaussJordanInv_init rows cols coeff rhs
  | succ k ih => rw [iterUnary_succ]; exact gaussJordanInv_step hk (ih (Nat.le_of_lt hk))

/-- Exact soundness and completeness of executable Gauss–Jordan elimination over `ZMod 2`:
`binaryGaussJordanConsistent rows cols (binaryGaussJordanRun rows cols coeff rhs) = true` holds if
and only if the linear system `A *ᵥ x = b` has a solution `x : Fin cols → ZMod 2`. -/
theorem binaryGaussJordanConsistent_eq_true_iff (rows cols : ℕ)
    (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    binaryGaussJordanConsistent rows cols (binaryGaussJordanRun rows cols coeff rhs) = true ↔
      ∃ x : Fin cols → ZMod 2, ∀ r : Fin rows,
        ∑ c : Fin cols, boolToZMod2 (coeff r.val c.val) * x c = boolToZMod2 (rhs r.val) := by
  classical
  -- Step 1: Extract the terminal column-prefix loop invariant and unpack consistency.
  let st := binaryGaussJordanRun rows cols coeff rhs
  have hinv := gaussJordanInv_prefix rows cols coeff rhs cols le_rfl
  change GaussJordanInv rows cols cols coeff rhs st at hinv
  rcases hinv with ⟨_, hsol, hused, hunused⟩
  have hcons : binaryGaussJordanConsistent rows cols st = true ↔
      ∀ r < rows, gjUsed st rows cols r = false → gjEntry st cols r cols = false := by
    simp only [binaryGaussJordanConsistent_def, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨fun h r hr hf ↦ (h r hr).resolve_left fun ht ↦ Bool.noConfusion (hf.symm.trans ht),
      fun h r hr ↦ by by_cases hu : gjUsed st rows cols r = true
                      · exact Or.inl hu
                      · exact Or.inr (h r hr (Bool.eq_false_iff.mpr hu))⟩
  rw [hcons]
  constructor
  · -- Step 2: Completeness (consistent final state yields a ZMod 2 solution via pivot columns).
    intro hok
    let isPivotCol (r : Fin rows) (c : Fin cols) : Prop :=
      gjUsed st rows cols r.val = true ∧ gjEntry st cols r.val c.val = true ∧
      (∀ j < c.val, gjEntry st cols r.val j = false) ∧
      ∀ r' < rows, r' ≠ r.val → gjEntry st cols r' c.val = false
    let x : Fin cols → ZMod 2 := fun c ↦
      if h : ∃ r : Fin rows, isPivotCol r c then
        boolToZMod2 (gjEntry st cols (Classical.choose h).val cols)
      else 0
    refine ⟨x, (hsol x).mpr fun r ↦ ?_⟩
    by_cases hu : gjUsed st rows cols r.val = true
    · obtain ⟨p, hp, hpr, hjp, hcol⟩ := hused r.val r.isLt hu
      let pFin : Fin cols := ⟨p, hp⟩
      have hx_p : x pFin = boolToZMod2 (gjEntry st cols r.val cols) := by
        have h : ∃ r₀ : Fin rows, isPivotCol r₀ pFin := ⟨r, hu, hpr, hjp, hcol⟩
        have hr₀ : Classical.choose h = r := by
          by_contra hne
          exact Bool.noConfusion ((Classical.choose_spec h).2.1.symm.trans
            (hcol (Classical.choose h).val (Classical.choose h).isLt (fun heq ↦ hne (Fin.ext heq))))
        dsimp only [x]; rw [dite_eq_left_of_eq_true (eq_true h), hr₀]
      rw [gjRowSum, Finset.sum_eq_single pFin]
      · rw [hx_p, hpr, boolToZMod2_true, one_mul]
      · intro c _ hcp
        by_cases hc : ∃ r₀ : Fin rows, isPivotCol r₀ c
        · have hr₀_ne : (Classical.choose hc).val ≠ r.val := by
            intro heq
            have hcr : isPivotCol r c := by
              simpa [show Classical.choose hc = r from Fin.ext heq] using Classical.choose_spec hc
            rcases lt_trichotomy c.val p with hlt | heqc | hgt
            · exact Bool.noConfusion ((hcr.2.1).symm.trans (hjp c.val hlt))
            · exact hcp (Fin.ext heqc)
            · exact Bool.noConfusion (hpr.symm.trans (hcr.2.2.1 p hgt))
          have hzero := (Classical.choose_spec hc).2.2.2 r.val r.isLt (Ne.symm hr₀_ne)
          dsimp only [x]
          rw [dite_eq_left_of_eq_true (eq_true hc), hzero, boolToZMod2_false, zero_mul]
        · dsimp only [x]; rw [dite_eq_right_of_eq_false (eq_false hc), mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_univ pFin) hmem
    · have huf := Bool.eq_false_iff.mpr hu
      have hsum0 : gjRowSum st cols x r = 0 := Finset.sum_eq_zero fun c _ ↦ by
        rw [hunused r.val r.isLt huf c.val c.isLt, boolToZMod2_false, zero_mul]
      rw [hsum0, hok r.val r.isLt huf, boolToZMod2_false]
  · -- Step 3: Soundness (any ZMod 2 solution forces unused rows to have zero RHS entry).
    rintro ⟨x, hx⟩ r hr huf
    have hx' := (hsol x).mp hx ⟨r, hr⟩
    have hsum0 : gjRowSum st cols x ⟨r, hr⟩ = 0 := Finset.sum_eq_zero fun c _ ↦ by
      rw [hunused r hr huf c.val c.isLt, boolToZMod2_false, zero_mul]
    rw [hsum0] at hx'
    exact (boolToZMod2_eq_zero_iff (gjEntry st cols r cols)).mp hx'.symm

/-! ### Section 4: Polynomial-Time Combinators via `ArrayMachine` -/

private abbrev CU {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) :=
  ComputableInPolyTime ea unaryUnit f

private abbrev CB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) :=
  ComputableInPolyTime ea encodeBool f

private abbrev CL {α αΓ : Type} (ea : α → List αΓ) (f : α → List Bool) :=
  ComputableInPolyTime ea (id : List Bool → List Bool) f

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pfstU [Finite αΓ] :
    ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst :=
  computableInPolyTime_fst ea unaryUnit

private lemma psndU [Finite αΓ] : CU (encodeProdList ea unaryUnit) Prod.snd :=
  computableInPolyTime_snd ea unaryUnit

private lemma psucc {f : α → ℕ} (hf : CU ea f) : CU ea (fun x ↦ f x + 1) :=
  (hf.comp computableInPolyTime_succ_unary).of_eq fun _ ↦ rfl

private lemma padd {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CB ea (fun x ↦ decide (f x < g x)) := (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : CU ea f) (hg : CU ea g) :
    CB ea (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : CL ea f) (hg : CU ea g) :
    CB ea (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pxor {f g : α → Bool} (hf : CB ea f) (hg : CB ea g) :
    CB ea (fun x ↦ xor (f x) (g x)) :=
  (hf.beq_bool hg).not.of_eq fun x ↦ by cases f x <;> cases g x <;> rfl
end LocalCombinators

private lemma p_gjEntry {α αΓ : Type} {ea : α → List αΓ} {fst : α → List Bool} {fcols fr fj : α → ℕ}
    (hst : CL ea fst) (hcols : CU ea fcols) (hr : CU ea fr) (hj : CU ea fj) :
    CB ea (fun x ↦ gjEntry (fst x) (fcols x) (fr x) (fj x)) :=
  pgetD hst (padd (pmul hr (psucc hcols)) hj)

private lemma p_gjUsed {α αΓ : Type} {ea : α → List αΓ} {fst : α → List Bool}
    {frows fcols fr : α → ℕ} (hst : CL ea fst) (hrows : CU ea frows) (hcols : CU ea fcols)
    (hr : CU ea fr) : CB ea (fun x ↦ gjUsed (fst x) (frows x) (fcols x) (fr x)) :=
  pgetD hst (padd (pmul hrows (psucc hcols)) hr)

private lemma p_gjPivotCand {α αΓ : Type} {ea : α → List αΓ} {frows fcols fc fp : α → ℕ}
    {fst : α → List Bool} (hrows : CU ea frows) (hcols : CU ea fcols) (hc : CU ea fc)
    (hst : CL ea fst) (hp : CU ea fp) :
    CB ea (fun x ↦ gjPivotCand (frows x) (fcols x) (fc x) (fst x) (fp x)) :=
  ((plt hc hcols).and (p_gjUsed hst hrows hcols hp).not).and (p_gjEntry hst hcols hp hc)

private lemma p_gjFirstPivot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {frows fcols fc fp : α → ℕ} {fst : α → List Bool} (hrows : CU ea frows) (hcols : CU ea fcols)
    (hc : CU ea fc) (hst : CL ea fst) (hp : CU ea fp) :
    CB ea (fun x ↦ gjFirstPivot (frows x) (fcols x) (fc x) (fst x) (fp x)) :=
  (p_gjPivotCand hrows hcols hc hst hp).and
    (hp.forall_lt
      (p_gjPivotCand (pfstU.comp hrows) (pfstU.comp hcols) (pfstU.comp hc)
        (pfstU.comp hst) psndU).not)

private lemma p_gjXorPivot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {frows fcols fc fr fj : α → ℕ} {fst : α → List Bool} (hrows : CU ea frows) (hcols : CU ea fcols)
    (hc : CU ea fc) (hst : CL ea fst) (hr : CU ea fr) (hj : CU ea fj) :
    CB ea (fun x ↦ gjXorPivot (frows x) (fcols x) (fc x) (fst x) (fr x) (fj x)) :=
  hrows.exists_lt
    ((((p_gjFirstPivot (pfstU.comp hrows) (pfstU.comp hcols) (pfstU.comp hc)
          (pfstU.comp hst) psndU).and
        (peq (psndU (ea := ea)) (pfstU.comp hr)).not).and
      (p_gjEntry (pfstU.comp hst) (pfstU.comp hcols) (pfstU.comp hr) (pfstU.comp hc))).and
      (p_gjEntry (pfstU.comp hst) (pfstU.comp hcols) psndU (pfstU.comp hj)))

private lemma binaryGaussJordanStep_eq_helpers (rows cols c : ℕ) (st : List Bool) :
    binaryGaussJordanStep rows cols c st =
      (List.range (rows * (cols + 1) + rows)).map fun idx ↦
        if idx < rows * (cols + 1) then
          xor (gjEntry st cols (idx / (cols + 1)) (idx % (cols + 1)))
            (gjXorPivot rows cols c st (idx / (cols + 1)) (idx % (cols + 1)))
        else
          gjUsed st rows cols (idx - rows * (cols + 1)) ||
            gjFirstPivot rows cols c st (idx - rows * (cols + 1)) := by rfl

private lemma iterUnary_run_eq {α : Type} (rows cols : α → ℕ)
    (coeff : α × ℕ × ℕ → Bool) (rhs : α × ℕ → Bool) (a : α) (k : ℕ) :
    iterUnary (fun p : (α × ℕ) × List Bool ↦
        binaryGaussJordanStep (rows p.1.1) (cols p.1.1) p.1.2 p.2)
      (fun x ↦ binaryGaussJordanInit (rows x) (cols x) (fun r c ↦ coeff (x, r, c))
        (fun r ↦ rhs (x, r))) a k =
    iterUnary (fun p : (Unit × ℕ) × List Bool ↦
        binaryGaussJordanStep (rows a) (cols a) p.1.2 p.2)
      (fun _ ↦ binaryGaussJordanInit (rows a) (cols a) (fun r c ↦ coeff (a, r, c))
        (fun r ↦ rhs (a, r))) () k := by
  induction k with
  | zero => rw [iterUnary_zero, iterUnary_zero]
  | succ k ih => rw [iterUnary_succ, iterUnary_succ, ih]

/-- Polynomial-time computability of `ZMod 2` linear-system solvability: if `rows`, `cols`,
`coeff`, and `rhs` are all computable in polynomial time under encoding `ea`, then the
Gauss–Jordan consistency decider is computable in polynomial time. -/
theorem ComputableInPolyTime.exists_zmod_two_mulVec_eq
    {α αΓ : Type} {ea : α → List αΓ}
    {rows cols : α → ℕ} {coeff : α × ℕ × ℕ → Bool} {rhs : α × ℕ → Bool}
    (hrows : ComputableInPolyTime ea unaryUnit rows)
    (hcols : ComputableInPolyTime ea unaryUnit cols)
    (hcoeff : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool coeff)
    (hrhs : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool rhs) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ binaryGaussJordanConsistent (rows a) (cols a)
        (binaryGaussJordanRun (rows a) (cols a)
          (fun r c ↦ coeff (a, r, c)) (fun r ↦ rhs (a, r)))) := by
  rcases computableInPolyTime_iff.mp hrows with ⟨Mrows⟩
  let instΓk₀ := Mrows.tm.Γk₀Fin
  let instαΓ : Fintype αΓ := Fintype.ofEquiv _ Mrows.inputAlphabet
  -- Step 1: Build the initial state binaryGaussJordanInit in polynomial time.
  let initFn : α → List Bool := fun a ↦
    binaryGaussJordanInit (rows a) (cols a) (fun r c ↦ coeff (a, r, c)) (fun r ↦ rhs (a, r))
  have hinit : CL ea initFn := by
    let enc := encodeProdList ea unaryUnit
    have hbound := padd (pmul hrows (psucc hcols)) hrows
    have hrows' : CU enc (fun p : α × ℕ ↦ rows p.1) := pfstU.comp hrows
    have hcols' : CU enc (fun p : α × ℕ ↦ cols p.1) := pfstU.comp hcols
    have hcols1 := psucc hcols'; have hrc := pmul hrows' hcols1
    have hr := pdiv (psndU (ea := ea)) hcols1; have hj := pmod (psndU (ea := ea)) hcols1
    have hco := (pfstU.prodMk (hr.prodMk hj)).comp hcoeff
    have hrh := (pfstU.prodMk hr).comp hrhs
    have hbit := ComputableInPolyTime.ite (plt psndU hrc)
      (ComputableInPolyTime.ite (plt hj hcols') hco hrh) (computableInPolyTime_const _ _ false)
    exact (hbound.build_bool_list hbit).of_eq fun a ↦ by
      simp only [initFn, binaryGaussJordanInit_def, decide_eq_true_eq, Function.comp_apply]
  -- Step 2: Build the single column-elimination transition stepFn in polynomial time.
  let stepFn : (α × ℕ) × List Bool → List Bool := fun q ↦
    binaryGaussJordanStep (rows q.1.1) (cols q.1.1) q.1.2 q.2
  have hstep : CL (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      stepFn := by
    let enc0 := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
    let enc := encodeProdList enc0 unaryUnit
    have hrows0 : CU enc0 (fun q : (α × ℕ) × List Bool ↦ rows q.1.1) := (pfst.comp pfstU).comp hrows
    have hcols0 : CU enc0 (fun q : (α × ℕ) × List Bool ↦ cols q.1.1) := (pfst.comp pfstU).comp hcols
    have hbound := padd (pmul hrows0 (psucc hcols0)) hrows0
    have hrows' : CU enc (fun p : ((α × ℕ) × List Bool) × ℕ ↦ rows p.1.1.1) := pfstU.comp hrows0
    have hcols' : CU enc (fun p : ((α × ℕ) × List Bool) × ℕ ↦ cols p.1.1.1) := pfstU.comp hcols0
    have hc' : CU enc (fun p : ((α × ℕ) × List Bool) × ℕ ↦ p.1.1.2) :=
      pfstU.comp (pfst.comp psndU)
    have hst' : CL enc (fun p : ((α × ℕ) × List Bool) × ℕ ↦ p.1.2) := pfstU.comp psnd
    have hidx : CU enc (fun p : ((α × ℕ) × List Bool) × ℕ ↦ p.2) := psndU
    have hcols1 := psucc hcols'; have hrc := pmul hrows' hcols1
    have hr := pdiv hidx hcols1; have hj := pmod hidx hcols1
    have hEntryBit := pxor (p_gjEntry hst' hcols' hr hj) (p_gjXorPivot hrows' hcols' hc' hst' hr hj)
    have hUsedBit := (p_gjUsed hst' hrows' hcols' (psub hidx hrc)).or
      (p_gjFirstPivot hrows' hcols' hc' hst' (psub hidx hrc))
    exact (hbound.build_bool_list
        (ComputableInPolyTime.ite (plt hidx hrc) hEntryBit hUsedBit)).of_eq
      fun q ↦ by simp only [stepFn, binaryGaussJordanStep_eq_helpers, decide_eq_true_eq]
  -- Step 3: Iterate stepFn for cols(a) rounds under the polynomial length envelope S.
  rcases hrows.exists_output_length_poly with ⟨Br, hBr⟩
  rcases hcols.exists_output_length_poly with ⟨Bc, hBc⟩
  let S : Polynomial ℕ := Br * (Bc + 1) + Br
  have hrun : CL ea (fun a ↦ binaryGaussJordanRun (rows a) (cols a)
      (fun r c ↦ coeff (a, r, c)) (fun r ↦ rhs (a, r))) := by
    refine (hcols.iterate_unary hinit hstep S fun a j _ ↦ ?_).of_eq fun a ↦ by
      rw [binaryGaussJordanRun_def]; exact iterUnary_run_eq rows cols coeff rhs a (cols a)
    have hlen : (iterUnary stepFn initFn a j).length = rows a * (cols a + 1) + rows a := by
      cases j with
      | zero => rw [iterUnary_zero]; exact length_binaryGaussJordanInit (rows a) (cols a) _ _
      | succ j => rw [iterUnary_succ]; exact length_binaryGaussJordanStep (rows a) (cols a) j _
    have hr_le : rows a ≤ Br.eval (ea a).length := by simpa [length_unaryUnit] using hBr a
    have hc_le : cols a ≤ Bc.eval (ea a).length := by simpa [length_unaryUnit] using hBc a
    rw [hlen]; simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
    exact Nat.add_le_add (Nat.mul_le_mul hr_le (Nat.add_le_add_right hc_le 1)) hr_le
  -- Step 4: Evaluate the consistency check across rows 0, ..., rows(a) - 1.
  exact (hrows.forall_lt
    ((p_gjUsed (pfstU.comp hrun) (pfstU.comp hrows) (pfstU.comp hcols) psndU).or
      (p_gjEntry (pfstU.comp hrun) (pfstU.comp hcols) psndU (pfstU.comp hcols)).not)).of_eq
    fun a ↦ by simp only [binaryGaussJordanConsistent_def, gjUsed, gjEntry, Function.comp_apply]

/-- Decision complexity membership `InP` for `ZMod 2` linear-system solvability whenever `rows`,
`cols`, `coeff`, and `rhs` are computable in polynomial time under `ea`. -/
theorem InP.of_exists_zmod_two_mulVec_eq
    {α αΓ : Type} {ea : α → List αΓ}
    {rows cols : α → ℕ} {coeff : α × ℕ × ℕ → Bool} {rhs : α × ℕ → Bool}
    (hrows : ComputableInPolyTime ea unaryUnit rows)
    (hcols : ComputableInPolyTime ea unaryUnit cols)
    (hcoeff : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool coeff)
    (hrhs : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool rhs) :
    InP ea {a : α | ∃ x : Fin (cols a) → ZMod 2, ∀ r : Fin (rows a),
      ∑ c : Fin (cols a), boolToZMod2 (coeff (a, r.val, c.val)) * x c =
        boolToZMod2 (rhs (a, r.val))} := by
  let dec : α → Bool := fun a ↦ binaryGaussJordanConsistent (rows a) (cols a)
    (binaryGaussJordanRun (rows a) (cols a) (fun r c ↦ coeff (a, r, c)) (fun r ↦ rhs (a, r)))
  have hset : {a : α | ∃ x : Fin (cols a) → ZMod 2, ∀ r : Fin (rows a),
      ∑ c : Fin (cols a), boolToZMod2 (coeff (a, r.val, c.val)) * x c =
        boolToZMod2 (rhs (a, r.val))} = {a : α | dec a = true} := by
    ext a
    exact (binaryGaussJordanConsistent_eq_true_iff (rows a) (cols a)
      (fun r c ↦ coeff (a, r, c)) (fun r ↦ rhs (a, r))).symm
  rw [hset]
  exact InP.of_bool_computableInPolyTime dec
    (ComputableInPolyTime.exists_zmod_two_mulVec_eq hrows hcols hcoeff hrhs)

/-! ### Section 5: Non-Vacuity Concrete $2 \times 2$ Witnesses -/

/-- Coefficient matrix `[[1, 1], [1, 0]]` of a concrete solvable $2 \times 2$ system. -/
@[expose]
def solvableBinarySystemCoeff (r c : ℕ) : Bool :=
  (r == 0 && (c == 0 || c == 1)) || (r == 1 && c == 0)

/-- Definitional unfolding of `PaperLib.Computability.solvableBinarySystemCoeff`. -/
theorem solvableBinarySystemCoeff_def (r c : ℕ) :
    solvableBinarySystemCoeff r c =
      ((r == 0 && (c == 0 || c == 1)) || (r == 1 && c == 0)) := by rfl

/-- Right-hand side `[0, 1]` of the concrete solvable $2 \times 2$ system. -/
@[expose]
def solvableBinarySystemRhs (r : ℕ) : Bool := r == 1

/-- Definitional unfolding of `PaperLib.Computability.solvableBinarySystemRhs`. -/
theorem solvableBinarySystemRhs_def (r : ℕ) : solvableBinarySystemRhs r = (r == 1) := by rfl

/-- Coefficient matrix `[[1, 1], [1, 1]]` of a concrete unsolvable $2 \times 2$ system. -/
@[expose]
def unsolvableBinarySystemCoeff (r c : ℕ) : Bool := (r == 0 || r == 1) && (c == 0 || c == 1)

/-- Definitional unfolding of `PaperLib.Computability.unsolvableBinarySystemCoeff`. -/
theorem unsolvableBinarySystemCoeff_def (r c : ℕ) :
    unsolvableBinarySystemCoeff r c = ((r == 0 || r == 1) && (c == 0 || c == 1)) := by rfl

/-- Right-hand side `[0, 1]` of the concrete unsolvable $2 \times 2$ system. -/
@[expose]
def unsolvableBinarySystemRhs (r : ℕ) : Bool := r == 1

/-- Definitional unfolding of `PaperLib.Computability.unsolvableBinarySystemRhs`. -/
theorem unsolvableBinarySystemRhs_def (r : ℕ) : unsolvableBinarySystemRhs r = (r == 1) := by rfl

/-- Solvable $2 \times 2$ non-vacuity witness: `binaryGaussJordanConsistent` evaluates to `true`
and the system admits a solution over `ZMod 2`. -/
theorem binaryGaussJordan_solvable_two_by_two :
    binaryGaussJordanConsistent 2 2
      (binaryGaussJordanRun 2 2 solvableBinarySystemCoeff solvableBinarySystemRhs) = true ∧
    ∃ x : Fin 2 → ZMod 2, ∀ r : Fin 2,
      ∑ c : Fin 2, boolToZMod2 (solvableBinarySystemCoeff r.val c.val) * x c =
        boolToZMod2 (solvableBinarySystemRhs r.val) := by
  have h : binaryGaussJordanConsistent 2 2
      (binaryGaussJordanRun 2 2 solvableBinarySystemCoeff solvableBinarySystemRhs) = true := by
    rw [binaryGaussJordanConsistent_def, binaryGaussJordanRun_def, iterUnary_succ, iterUnary_succ,
      iterUnary_zero, binaryGaussJordanStep_def, binaryGaussJordanStep_def,
      binaryGaussJordanInit_def]
    simp only [solvableBinarySystemCoeff_def, solvableBinarySystemRhs_def]; decide
  exact ⟨h, (binaryGaussJordanConsistent_eq_true_iff 2 2 _ _).mp h⟩

/-- Unsolvable $2 \times 2$ non-vacuity witness: `binaryGaussJordanConsistent` evaluates to
`false` and the system has no solution over `ZMod 2`. -/
theorem binaryGaussJordan_unsolvable_two_by_two :
    binaryGaussJordanConsistent 2 2
      (binaryGaussJordanRun 2 2 unsolvableBinarySystemCoeff unsolvableBinarySystemRhs) = false ∧
    ¬ ∃ x : Fin 2 → ZMod 2, ∀ r : Fin 2,
      ∑ c : Fin 2, boolToZMod2 (unsolvableBinarySystemCoeff r.val c.val) * x c =
        boolToZMod2 (unsolvableBinarySystemRhs r.val) := by
  have h : binaryGaussJordanConsistent 2 2
      (binaryGaussJordanRun 2 2 unsolvableBinarySystemCoeff unsolvableBinarySystemRhs) = false := by
    rw [binaryGaussJordanConsistent_def, binaryGaussJordanRun_def, iterUnary_succ, iterUnary_succ,
      iterUnary_zero, binaryGaussJordanStep_def, binaryGaussJordanStep_def,
      binaryGaussJordanInit_def]
    simp only [unsolvableBinarySystemCoeff_def, unsolvableBinarySystemRhs_def]; decide
  refine ⟨h, fun hex ↦ Bool.noConfusion (h.symm.trans
    ((binaryGaussJordanConsistent_eq_true_iff 2 2 _ _).mpr hex))⟩

end PaperLib.Computability
