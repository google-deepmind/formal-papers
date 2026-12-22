module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Matrix
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Log

/-!
# The Calkin–Wilf (Raney) Tree of Positive Rationals

This module develops the Calkin–Wilf (or Raney) complete binary tree of positive reduced rational
numbers, proves its exact correspondence with the Stern–Brocot shear matrices and Dijkstra's
`Nat.fusc` sequence, and establishes the Berstel–de Luca / Calkin–Wilf bijections identifying
binary tree paths `List Bool` with coprime positive integer pairs and with `{q : ℚ // 0 < q}`.

## Main declarations

- `PaperLib.CalkinWilf.step`, `PaperLib.CalkinWilf.pair`, `PaperLib.CalkinWilf.rat`: binary tree
  step `(a, b) ↦ (a, a + b)` (`false`) and `(a, b) ↦ (a + b, b)` (`true`), pair evaluation from
  root `(1, 1)`, and rational value `(a : ℚ) / b`.
- `PaperLib.CalkinWilf.pair_pos`, `PaperLib.CalkinWilf.pair_coprime`, `PaperLib.CalkinWilf.rat_pos`,
  `PaperLib.CalkinWilf.rat_num`, `PaperLib.CalkinWilf.rat_den`,
  `PaperLib.CalkinWilf.rat_append_false`, `PaperLib.CalkinWilf.rat_append_true`: positivity,
  coprimality, reduced fraction recovery, and fractional child rules $q / (q + 1)$ and $q + 1$.
- `PaperLib.CalkinWilf.pair_eq_vecMul_sternWordMatrix`, `PaperLib.CalkinWilf.pair_sternBinaryWord`,
  `PaperLib.CalkinWilf.rat_sternBinaryWord`: row-vector Stern matrix and `Nat.fusc` evaluation
  formulas.
- `PaperLib.CalkinWilf.pathPair`, `PaperLib.CalkinWilf.pairEquiv`, `PaperLib.CalkinWilf.ratEquiv`,
  `PaperLib.CalkinWilf.natEquiv`: Euclidean ancestor path recovery and exact bijections from
  `List Bool` and `{m : ℕ // 0 < m}` onto
  `{p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2}` and `{q : ℚ // 0 < q}`.

## References

* Mélodie Lapointe, *Number of orbits of Discrete Interval Exchanges*, arXiv:1810.13000 (2018)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.CalkinWilf

section CalkinWilfTree

/-- Single left/right branching step in the Calkin–Wilf (Raney) tree: `false` sends `(a, b)` to
the left child `(a, a + b)` and `true` sends `(a, b)` to the right child `(a + b, b)`. -/
@[expose]
def step : Bool → ℕ × ℕ → ℕ × ℕ
  | false, (a, b) => (a, a + b)
  | true, (a, b) => (a + b, b)

/-- Definitional unfolding of `PaperLib.CalkinWilf.step`. -/
lemma step_def (c : Bool) (p : ℕ × ℕ) :
    step c p = if c then (p.1 + p.2, p.2) else (p.1, p.1 + p.2) := by
  cases c <;> rfl

@[simp, grind =]
lemma step_false (p : ℕ × ℕ) : step false p = (p.1, p.1 + p.2) := rfl

@[simp, grind =]
lemma step_true (p : ℕ × ℕ) : step true p = (p.1 + p.2, p.2) := rfl

/-- The Calkin–Wilf pair `(a, b) ∈ ℕ × ℕ` reached from root `(1, 1)` along path `w : List Bool`
(`false` = left child `(a, a + b)`, `true` = right child `(a + b, b)`). -/
@[expose]
def pair (w : List Bool) : ℕ × ℕ :=
  w.foldl (fun p c ↦ step c p) (1, 1)

/-- Definitional unfolding of `PaperLib.CalkinWilf.pair`. -/
lemma pair_def (w : List Bool) :
    pair w = w.foldl (fun p c ↦ step c p) (1, 1) := rfl

@[simp, grind =]
lemma pair_nil : pair [] = (1, 1) := rfl

@[simp, grind =]
lemma pair_append (w : List Bool) (c : Bool) :
    pair (w ++ [c]) = step c (pair w) := by
  simp [pair_def]

lemma pair_append_false (w : List Bool) :
    pair (w ++ [false]) = ((pair w).1, (pair w).1 + (pair w).2) := by
  simp [pair_append]

lemma pair_append_true (w : List Bool) :
    pair (w ++ [true]) = ((pair w).1 + (pair w).2, (pair w).2) := by
  simp [pair_append]

/-- The rational number `a / b ∈ ℚ` at path `w : List Bool` in the Calkin–Wilf (Raney) tree. -/
@[expose]
def rat (w : List Bool) : ℚ :=
  ((pair w).1 : ℚ) / ((pair w).2 : ℚ)

/-- Definitional unfolding of `PaperLib.CalkinWilf.rat`. -/
lemma rat_def (w : List Bool) :
    rat w = ((pair w).1 : ℚ) / ((pair w).2 : ℚ) := rfl

@[simp, grind =]
lemma rat_nil : rat [] = 1 := by
  simp [rat_def]

/-- Both entries of `PaperLib.CalkinWilf.pair w` are strictly positive for every path
`w : List Bool`. -/
theorem pair_pos (w : List Bool) :
    0 < (pair w).1 ∧ 0 < (pair w).2 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w c _ =>
    cases c <;> simp only [pair_append_false, pair_append_true] <;> omega

/-- The two entries of `PaperLib.CalkinWilf.pair w` are coprime for every path `w : List Bool`. -/
theorem pair_coprime (w : List Bool) :
    Nat.Coprime (pair w).1 (pair w).2 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w c ih =>
    cases c
    · simp only [pair_append_false]
      exact Nat.coprime_self_add_right.mpr ih
    · simp only [pair_append_true]
      exact Nat.coprime_add_self_left.mpr ih

/-- Every Calkin–Wilf rational value `PaperLib.CalkinWilf.rat w` is strictly positive. -/
theorem rat_pos (w : List Bool) : 0 < rat w := by
  have hpos := pair_pos w
  rw [rat_def]
  exact div_pos (Nat.cast_pos.mpr hpos.1) (Nat.cast_pos.mpr hpos.2)

/-- The reduced numerator of `PaperLib.CalkinWilf.rat w` is `(PaperLib.CalkinWilf.pair w).1`. -/
@[simp, grind =]
theorem rat_num (w : List Bool) :
    (rat w).num = ((pair w).1 : ℤ) := by
  have hpos := pair_pos w
  have hcop : (((pair w).1 : ℤ).natAbs).Coprime (pair w).2 := by
    simpa only [Int.natAbs_natCast] using pair_coprime w
  rw [rat_def, ← Int.cast_natCast (R := ℚ), ← Int.cast_natCast (R := ℚ)]
  exact Rat.num_div_eq_of_coprime (Int.natCast_pos.mpr hpos.2) hcop

/-- The reduced denominator of `PaperLib.CalkinWilf.rat w` is `(PaperLib.CalkinWilf.pair w).2`. -/
@[simp, grind =]
theorem rat_den (w : List Bool) :
    (rat w).den = (pair w).2 := by
  have hpos := pair_pos w
  have hcop : (((pair w).1 : ℤ).natAbs).Coprime (pair w).2 := by
    simpa only [Int.natAbs_natCast] using pair_coprime w
  rw [rat_def, ← Int.cast_natCast (R := ℚ), ← Int.cast_natCast (R := ℚ)]
  have hden := Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr hpos.2) hcop
  exact Int.ofNat.inj hden

/-- Left-child recurrence in `ℚ`: `PaperLib.CalkinWilf.rat (w ++ [false])` equals
`PaperLib.CalkinWilf.rat w / (PaperLib.CalkinWilf.rat w + 1)`. -/
@[simp, grind =]
theorem rat_append_false (w : List Bool) :
    rat (w ++ [false]) = rat w / (rat w + 1) := by
  have hpos := pair_pos w
  have ha : ((pair w).1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.1.ne'
  have hb : ((pair w).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.2.ne'
  have hab : ((pair w).1 : ℚ) + ((pair w).2 : ℚ) ≠ 0 := by positivity
  rw [rat_def, pair_append_false, rat_def]
  push_cast
  field_simp

/-- Right-child recurrence in `ℚ`:
`PaperLib.CalkinWilf.rat (w ++ [true]) = PaperLib.CalkinWilf.rat w + 1`. -/
@[simp, grind =]
theorem rat_append_true (w : List Bool) :
    rat (w ++ [true]) = rat w + 1 := by
  have hpos := pair_pos w
  have hb : ((pair w).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.2.ne'
  rw [rat_def, pair_append_true, rat_def]
  push_cast
  field_simp

/-- Row-vector Stern matrix identity: `PaperLib.CalkinWilf.pair w` equals the entries of
`Matrix.vecMul ![1, 1] (PaperLib.sternWordMatrix ℕ w)`. -/
theorem pair_eq_vecMul_sternWordMatrix (w : List Bool) :
    pair w =
      (Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w) 0,
       Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w) 1) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w c ih =>
    rw [pair_append, PaperLib.sternWordMatrix_append, PaperLib.sternWordMatrix_singleton,
      ← Matrix.vecMul_vecMul]
    have hv : Matrix.vecMul ![(1 : ℕ), 1] (PaperLib.sternWordMatrix ℕ w) =
        ![(pair w).1, (pair w).2] := by
      ext i
      fin_cases i <;> simp [ih]
    rw [hv]
    cases c <;> simp

/-- Evaluation of `PaperLib.CalkinWilf.pair` along the big-endian `n`-bit binary word
`PaperLib.sternBinaryWord n k` recovers the consecutive `PaperLib.Nat.fusc` pair
`(PaperLib.Nat.fusc (2 ^ n + k), PaperLib.Nat.fusc (2 ^ n + k + 1))`. -/
theorem pair_sternBinaryWord (n k : ℕ) (hk : k < 2 ^ n) :
    pair (PaperLib.sternBinaryWord n k) =
      (PaperLib.Nat.fusc (2 ^ n + k), PaperLib.Nat.fusc (2 ^ n + k + 1)) := by
  rw [pair_eq_vecMul_sternWordMatrix, ← PaperLib.sternBinaryMatrix_def,
    PaperLib.vecMul_one_one_sternBinaryMatrix_nat n k hk]
  simp

/-- Evaluation of `PaperLib.CalkinWilf.rat` along `PaperLib.sternBinaryWord n k` recovers the
Calkin–Wilf fraction `PaperLib.Nat.fusc (2 ^ n + k) / PaperLib.Nat.fusc (2 ^ n + k + 1)`. -/
theorem rat_sternBinaryWord (n k : ℕ) (hk : k < 2 ^ n) :
    rat (PaperLib.sternBinaryWord n k) =
      (PaperLib.Nat.fusc (2 ^ n + k) : ℚ) / (PaperLib.Nat.fusc (2 ^ n + k + 1) : ℚ) := by
  rw [rat_def, pair_sternBinaryWord n k hk]

end CalkinWilfTree

section CalkinWilfBijection

/-- Euclidean ancestor path from `(a, b) ∈ ℕ × ℕ` back to `(1, 1)` in the Calkin–Wilf tree.
Returns `[]` on boundary cases (`a = 0`, `b = 0`, or `a = b`), appends `false` when `a < b`
(left child of `(a, b - a)`), and appends `true` when `b < a` (right child of `(a - b, b)`). -/
@[expose]
def pathPair : ℕ → ℕ → List Bool
  | a, b =>
    if a = 0 ∨ b = 0 ∨ a = b then []
    else if a < b then pathPair a (b - a) ++ [false]
    else pathPair (a - b) b ++ [true]
termination_by a b => a + b
decreasing_by
  · omega
  · omega

@[simp, grind =]
lemma pathPair_self (a : ℕ) : pathPair a a = [] := by
  rw [pathPair]
  simp

lemma pathPair_lt {a b : ℕ} (ha : 0 < a) (hlt : a < b) :
    pathPair a b = pathPair a (b - a) ++ [false] := by
  rw [pathPair]
  have h1 : ¬ (a = 0 ∨ b = 0 ∨ a = b) := by omega
  simp [h1, hlt]

lemma pathPair_gt {a b : ℕ} (hb : 0 < b) (hgt : b < a) :
    pathPair a b = pathPair (a - b) b ++ [true] := by
  rw [pathPair]
  have h1 : ¬ (a = 0 ∨ b = 0 ∨ a = b) := by omega
  have h2 : ¬ (a < b) := by omega
  simp [h1, h2]

/-- `PaperLib.CalkinWilf.pathPair` is a left inverse to `PaperLib.CalkinWilf.pair` on all
`List Bool`. -/
@[simp, grind =]
theorem pathPair_pair (w : List Bool) :
    pathPair (pair w).1 (pair w).2 = w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w c ih =>
    have hpos := pair_pos w
    cases c
    · rw [pair_append_false, pathPair_lt hpos.1 (by omega),
        Nat.add_sub_cancel_left, ih]
    · rw [pair_append_true, pathPair_gt hpos.2 (by omega),
        Nat.add_sub_cancel, ih]

/-- `PaperLib.CalkinWilf.pair` is a left inverse to `PaperLib.CalkinWilf.pathPair` on all coprime
positive pairs. -/
theorem pair_pathPair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) :
    pair (pathPair a b) = (a, b) := by
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hcop' : Nat.Coprime a (b - a) := (Nat.coprime_sub_self_right hlt.le).mpr hcop
      have ih_step := ih (a + (b - a)) (by omega) ha (by omega) hcop' rfl
      rw [pathPair_lt ha hlt, pair_append_false, ih_step]
      ext <;> dsimp
      exact Nat.add_sub_cancel' hlt.le
    · have ha1 : a = 1 := by simpa using hcop
      subst ha1
      simp
    · have hcop' : Nat.Coprime (a - b) b := (Nat.coprime_sub_self_left hgt.le).mpr hcop
      have ih_step := ih ((a - b) + b) (by omega) (by omega) hb hcop' rfl
      rw [pathPair_gt hb hgt, pair_append_true, ih_step]
      ext <;> dsimp
      exact Nat.sub_add_cancel hgt.le

/-- Bijection between binary tree paths `List Bool` and coprime pairs of positive integers
(Berstel–de Luca / Calkin–Wilf bijection on pairs). -/
@[expose]
def pairEquiv :
    List Bool ≃ {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2} where
  toFun w := ⟨pair w, (pair_pos w).1, (pair_pos w).2, pair_coprime w⟩
  invFun p := pathPair p.val.1 p.val.2
  left_inv w := pathPair_pair w
  right_inv p := Subtype.ext (pair_pathPair p.property.1 p.property.2.1 p.property.2.2)

@[simp]
lemma pairEquiv_apply (w : List Bool) :
    (pairEquiv w).val = pair w := rfl

@[simp]
lemma pairEquiv_symm_apply
    (p : {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ Nat.Coprime p.1 p.2}) :
    pairEquiv.symm p = pathPair p.val.1 p.val.2 := rfl

/-- Bijection between binary tree paths `List Bool` and positive rational numbers `{q : ℚ // 0 < q}`
(the Raney / Calkin–Wilf tree contains every reduced positive rational number exactly once). -/
@[expose]
def ratEquiv : List Bool ≃ {q : ℚ // 0 < q} where
  toFun w := ⟨rat w, rat_pos w⟩
  invFun q := pathPair q.val.num.natAbs q.val.den
  left_inv w := by
    change pathPair (rat w).num.natAbs (rat w).den = w
    rw [rat_num, rat_den, Int.natAbs_natCast]
    exact pathPair_pair w
  right_inv q := by
    apply Subtype.ext
    have hnum_pos : 0 < q.val.num := Rat.num_pos.mpr q.property
    have hnum_abs_pos : 0 < q.val.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
    have heq := pair_pathPair hnum_abs_pos q.val.den_pos q.val.reduced
    change rat (pathPair q.val.num.natAbs q.val.den) = q.val
    rw [rat_def, heq]
    have hnat : (q.val.num.natAbs : ℤ) = q.val.num := Int.natAbs_of_nonneg hnum_pos.le
    have hcast : ((q.val.num.natAbs : ℕ) : ℚ) = (q.val.num : ℚ) := by
      rw [← Int.cast_natCast (R := ℚ), hnat]
    rw [hcast, Rat.num_div_den]

@[simp]
lemma ratEquiv_apply (w : List Bool) :
    (ratEquiv w).val = rat w := rfl

@[simp]
lemma ratEquiv_symm_apply (q : {q : ℚ // 0 < q}) :
    ratEquiv.symm q = pathPair q.val.num.natAbs q.val.den := rfl

/-- Convert a positive integer $m \ge 1$ to its Calkin–Wilf binary path via the big-endian
binary expansion `PaperLib.sternBinaryWord (Nat.log2 m) (m - 2 ^ Nat.log2 m)`. -/
@[expose]
def natToWord (m : {m : ℕ // 0 < m}) : List Bool :=
  PaperLib.sternBinaryWord (Nat.log2 m.val) (m.val - 2 ^ Nat.log2 m.val)

lemma natToWord_def (m : {m : ℕ // 0 < m}) :
    natToWord m = PaperLib.sternBinaryWord (Nat.log2 m.val) (m.val - 2 ^ Nat.log2 m.val) := rfl

/-- Convert a binary path `w : List Bool` to the positive integer
$1 \cdot 2^{|w|} + \mathrm{val}(w)$ indexing its position in the breadth-first enumeration of the
Calkin–Wilf tree. -/
@[expose]
def wordToNat (w : List Bool) : {m : ℕ // 0 < m} :=
  ⟨w.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 1, by
    induction w using List.reverseRecOn with
    | nil => decide
    | append_singleton w b ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      omega⟩

lemma wordToNat_nil : (wordToNat []).val = 1 := rfl

lemma wordToNat_append (w : List Bool) (c : Bool) :
    (wordToNat (w ++ [c])).val = 2 * (wordToNat w).val + if c then 1 else 0 := by
  simp [wordToNat]

private lemma wordToNat_lt (w : List Bool) :
    2 ^ w.length ≤ (wordToNat w).val ∧
      (wordToNat w).val < 2 ^ (w.length + 1) := by
  induction w using List.reverseRecOn with
  | nil => simp [wordToNat_nil]
  | append_singleton w c ih =>
    rw [wordToNat_append, List.length_append, List.length_singleton, pow_succ',
      pow_succ']
    cases c <;> simp <;> omega

private lemma log2_wordToNat (w : List Bool) :
    Nat.log2 (wordToNat w).val = w.length := by
  have hlt := wordToNat_lt w
  rw [Nat.log2_eq_iff (wordToNat w).property.ne']
  exact hlt

lemma wordToNat_sternBinaryWord (n k : ℕ) (hk : k < 2 ^ n) :
    (wordToNat (PaperLib.sternBinaryWord n k)).val = 2 ^ n + k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [wordToNat_nil]
  | succ n ih =>
    have hdiv : k / 2 < 2 ^ n := by rw [pow_succ'] at hk; omega
    rw [PaperLib.sternBinaryWord_succ, wordToNat_append, ih (k / 2) hdiv, pow_succ']
    cases hmod : decide (k % 2 = 1) <;> simp_all <;> omega

@[simp, grind =]
lemma natToWord_wordToNat (w : List Bool) :
    natToWord (wordToNat w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp [natToWord_def, wordToNat_nil]
  | append_singleton w c ih =>
    have hlog : Nat.log2 (wordToNat (w ++ [c])).val = w.length + 1 := by
      rw [log2_wordToNat, List.length_append, List.length_singleton]
    have hlt := wordToNat_lt w
    have hsub : (wordToNat (w ++ [c])).val - 2 ^ (w.length + 1) =
        2 * ((wordToNat w).val - 2 ^ w.length) + if c then 1 else 0 := by
      rw [wordToNat_append, pow_succ']
      cases c <;> simp <;> omega
    have hlog_w : Nat.log2 (wordToNat w).val = w.length := log2_wordToNat w
    have hih : PaperLib.sternBinaryWord w.length ((wordToNat w).val - 2 ^ w.length) = w := by
      simpa only [natToWord_def, hlog_w] using ih
    rw [natToWord_def, hlog, hsub]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero,
        PaperLib.sternBinaryWord_succ_two_mul]
      rw [hih]
    · simp only [↓reduceIte, PaperLib.sternBinaryWord_succ_two_mul_add_one]
      rw [hih]

/-- Explicit bijection between positive integers `{m : ℕ // 0 < m}` and positive rationals
`{q : ℚ // 0 < q}` via Calkin–Wilf's `fusc` enumeration
`m ↦ PaperLib.Nat.fusc m / PaperLib.Nat.fusc (m + 1)`. -/
@[expose]
def natEquiv : {m : ℕ // 0 < m} ≃ {q : ℚ // 0 < q} where
  toFun m := ⟨(PaperLib.Nat.fusc m.val : ℚ) / (PaperLib.Nat.fusc (m.val + 1) : ℚ), by
    have h1 : 0 < PaperLib.Nat.fusc m.val := PaperLib.Nat.fusc_pos m.property
    have h2 : 0 < PaperLib.Nat.fusc (m.val + 1) := PaperLib.Nat.fusc_pos (Nat.succ_pos m.val)
    exact div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)⟩
  invFun q := wordToNat (ratEquiv.symm q)
  left_inv m := by
    apply Subtype.ext
    dsimp only
    have hl : 2 ^ Nat.log2 m.val ≤ m.val ∧ m.val < 2 ^ (Nat.log2 m.val + 1) :=
      (Nat.log2_eq_iff m.property.ne').mp rfl
    have hk : m.val - 2 ^ Nat.log2 m.val < 2 ^ Nat.log2 m.val := by rw [pow_succ'] at hl; omega
    have hm : 2 ^ Nat.log2 m.val + (m.val - 2 ^ Nat.log2 m.val) = m.val := Nat.add_sub_cancel' hl.1
    have hrat : (⟨(PaperLib.Nat.fusc m.val : ℚ) / (PaperLib.Nat.fusc (m.val + 1) : ℚ), by
        have h1 : 0 < PaperLib.Nat.fusc m.val := PaperLib.Nat.fusc_pos m.property
        have h2 : 0 < PaperLib.Nat.fusc (m.val + 1) := PaperLib.Nat.fusc_pos (Nat.succ_pos m.val)
        exact div_pos (Nat.cast_pos.mpr h1) (Nat.cast_pos.mpr h2)⟩ : {q : ℚ // 0 < q}) =
        ratEquiv (natToWord m) := by
      apply Subtype.ext
      dsimp only [ratEquiv_apply]
      rw [natToWord_def, rat_sternBinaryWord _ _ hk, hm]
    rw [hrat, Equiv.symm_apply_apply, natToWord_def,
      wordToNat_sternBinaryWord _ _ hk, hm]
  right_inv q := by
    apply Subtype.ext
    dsimp only
    set w := ratEquiv.symm q
    have hlog := log2_wordToNat w
    have hlt := wordToNat_lt w
    have hk : (wordToNat w).val - 2 ^ w.length < 2 ^ w.length := by
      rw [pow_succ'] at hlt; omega
    have hw : PaperLib.sternBinaryWord w.length ((wordToNat w).val - 2 ^ w.length) = w := by
      simpa only [natToWord_def, hlog] using natToWord_wordToNat w
    have hrat :=
      rat_sternBinaryWord w.length ((wordToNat w).val - 2 ^ w.length) hk
    rw [hw, Nat.add_sub_cancel' hlt.1] at hrat
    rw [← hrat]
    exact congrArg Subtype.val (ratEquiv.apply_symm_apply q)

@[simp]
lemma natEquiv_apply (m : {m : ℕ // 0 < m}) :
    (natEquiv m).val = (PaperLib.Nat.fusc m.val : ℚ) / (PaperLib.Nat.fusc (m.val + 1) : ℚ) := rfl

end CalkinWilfBijection

end PaperLib.CalkinWilf
