module

public import Mathlib.Data.List.Palindrome
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Christoffel Words, Central Palindromes, and Mechanical Sturmian Words

This module develops the (under standard Lean axioms) combinatorics of binary Christoffel words,
central palindromes,
cyclic shifts, periodic extensions, prefix surplus series, and mechanical Sturmian words over
`Bool` (`false` representing $0$ and `true` representing $1$), following
Berstel--Lauve--Reutenauer--Saliola (*Combinatorics on Words: Christoffel Words and Repetitions
in Words*, 2009) and Dance--Silander (2019).

## Main declarations

- `List.countTrue`, `List.cyclicShift`, `List.IsPrimitive`, `List.periodicWord`,
  `List.prefixCount`: binary word weight $|w|_1$, cyclic shifts, word primitivity, periodic
  extensions of nonempty words, and finite prefix `1`-counts of infinite binary words.
- `List.lowerChristoffel`, `List.upperChristoffel`, `List.centralWord`:
  lower and upper Christoffel words of slope $b / a$ (length $a + b$ with $a$ zeros and $b$ ones)
  and the central word $p$ of length $a + b - 2$.
- `List.length_lowerChristoffel`, `List.countTrue_lowerChristoffel`,
  `List.lowerChristoffel_eq_false_append_central_append_true`,
  `List.centralWord_reverse`, `List.palindrome_centralWord`,
  `List.upperChristoffel_eq_true_append_central_append_false`,
  `List.isCyclicShift_lowerChristoffel_one_zero_central`,
  `List.isCyclicShift_lowerChristoffel_zero_one_central`,
  `List.isPrimitive_of_coprime_length_countTrue`,
  `List.isPrimitive_lowerChristoffel`, `List.lowerChristoffel_primitive`:
  structural factorizations, the central palindrome theorem, conjugacy of $10p$ and $01p$, and
  primitivity for coprime positive $(a, b)$.
- `List.prefixSurplus`, `List.prefixSurplusReal`,
  `List.prefixSurplus_periodic_one_zero_zero_one`,
  `List.discounted_prefixSurplusReal_periodic_one_zero_zero_one`,
  `List.prefixSurplus_one_zero_zero_one_tail`,
  `List.discounted_prefixSurplusReal_one_zero_zero_one_tail`,
  `List.prefixSurplus_all_one_zero_all_one`,
  `List.discounted_prefixSurplusReal_all_one_zero_all_one`:
  integer and real prefix-surplus functionals and their exact discounted Abelian generating series.
- `List.lowerSturmian`, `List.upperSturmian`, `List.characteristicSturmian`,
  `List.prefixCount_lowerSturmian`, `List.abs_prefixCount_lowerSturmian_sub_mul_le_one`,
  `List.lowerSturmian_balance`, `List.lowerSturmian_zero`, `List.upperSturmian_zero`,
  `List.lowerSturmian_succ_eq_upperSturmian_succ`:
  lower, upper, and characteristic mechanical Sturmian words, exact prefix count
  $\lfloor n \alpha \rfloor$, discrepancy bound $\le 1$, factor $1$-balance, and coincidence on
  positive indices for irrational slopes.
-/

@[expose] public section

namespace List

/-! ### Binary word weight, cyclic shifts, primitivity, and periodic extensions -/

section BinaryBasic

/-- Number of `true` (`1`) letters in a binary word `w : List Bool`, written $|w|_1$. -/
def countTrue (w : List Bool) : ℕ := w.count true

lemma countTrue_def (w : List Bool) : countTrue w = w.count true := rfl

@[simp, grind =] lemma countTrue_nil : countTrue [] = 0 := rfl

@[simp, grind =] lemma countTrue_cons (b : Bool) (w : List Bool) :
    countTrue (b :: w) = countTrue w + if b then 1 else 0 := by cases b <;> simp [countTrue]

@[simp, grind =] lemma countTrue_append (u v : List Bool) :
    countTrue (u ++ v) = countTrue u + countTrue v := by simp only [countTrue, count_append]

@[simp, grind =] lemma countTrue_reverse (w : List Bool) :
    countTrue w.reverse = countTrue w := by simp only [countTrue, count_reverse]

@[simp, grind =] lemma countTrue_rotate (w : List Bool) (k : ℕ) :
    countTrue (w.rotate k) = countTrue w := (rotate_perm w k).count_eq true

lemma countTrue_le_length (w : List Bool) : countTrue w ≤ w.length := count_le_length

/-- The `k`-step left cyclic shift of a finite word `w : List α`. -/
def cyclicShift {α : Type*} (w : List α) (k : ℕ) : List α := w.rotate k

lemma cyclicShift_def {α : Type*} (w : List α) (k : ℕ) : cyclicShift w k = w.rotate k := rfl

@[simp, grind =] lemma length_cyclicShift {α : Type*} (w : List α) (k : ℕ) :
    (cyclicShift w k).length = w.length := length_rotate w k

@[simp, grind =] lemma countTrue_cyclicShift (w : List Bool) (k : ℕ) :
    countTrue (cyclicShift w k) = countTrue w := countTrue_rotate w k

@[simp, grind =] lemma cyclicShift_zero {α : Type*} (w : List α) :
    cyclicShift w 0 = w := rotate_zero w

@[simp, grind =] lemma cyclicShift_length {α : Type*} (w : List α) :
    cyclicShift w w.length = w := rotate_length w

@[simp, grind =] lemma cyclicShift_add {α : Type*} (w : List α) (j k : ℕ) :
    cyclicShift (cyclicShift w j) k = cyclicShift w (j + k) := rotate_rotate w j k

/-- A finite word `w : List α` is primitive if it is nonempty and admits no nontrivial cyclic
self-symmetry `w.rotate d = w` with `0 < d < w.length`. -/
def IsPrimitive {α : Type*} (w : List α) : Prop :=
  w ≠ [] ∧ ∀ d, 0 < d → d < w.length → w.rotate d ≠ w

lemma isPrimitive_def {α : Type*} (w : List α) :
    IsPrimitive w = (w ≠ [] ∧ ∀ d, 0 < d → d < w.length → w.rotate d ≠ w) := rfl

@[simp, grind =] lemma isPrimitive_iff {α : Type*} {w : List α} :
    IsPrimitive w ↔ w ≠ [] ∧ ∀ d, 0 < d → d < w.length → w.rotate d ≠ w := Iff.rfl

/-- The right-infinite periodic word $w^\omega$ generated by a nonempty finite word `w`. -/
def periodicWord {α : Type*} (w : List α) (hw : w ≠ []) : ℕ → α :=
  fun n ↦ w[n % w.length]'(Nat.mod_lt _ (length_pos_of_ne_nil hw))

lemma periodicWord_def {α : Type*} (w : List α) (hw : w ≠ []) (n : ℕ) :
    periodicWord w hw n = w[n % w.length]'(Nat.mod_lt _ (length_pos_of_ne_nil hw)) := rfl

@[simp, grind =] lemma periodicWord_of_lt {α : Type*} (w : List α) (hw : w ≠ []) {n : ℕ}
    (hn : n < w.length) : periodicWord w hw n = w[n] := by
  simp only [periodicWord, Nat.mod_eq_of_lt hn]

/-- Periodicity of `periodicWord w hw` with period `w.length`. -/
@[simp, grind =] lemma periodicWord_add_length {α : Type*} (w : List α) (hw : w ≠ []) (n : ℕ) :
    periodicWord w hw (n + w.length) = periodicWord w hw n := by
  simp only [periodicWord, Nat.add_mod_right]

lemma periodicWord_add_mul_length {α : Type*} (w : List α) (hw : w ≠ []) (n m : ℕ) :
    periodicWord w hw (n + m * w.length) = periodicWord w hw n := by
  simp only [periodicWord, Nat.add_mul_mod_self_right]

/-- Rotating a nonempty word by `k` shifts its periodic extension left by `k`. -/
@[simp, grind =] lemma periodicWord_rotate {α : Type*} (w : List α) (hw : w ≠ []) (k n : ℕ) :
    periodicWord (w.rotate k) (by simpa [rotate_eq_nil_iff] using hw) n =
      periodicWord w hw (n + k) := by
  simp only [periodicWord, getElem_rotate, length_rotate]; congr 1; rw [Nat.mod_add_mod]

/-- Number of `true` (`1`) letters among the first `k` symbols of an infinite binary word `u`. -/
def prefixCount (u : ℕ → Bool) (k : ℕ) : ℕ :=
  (ofFn (fun i : Fin k ↦ u i)).count true

lemma prefixCount_def (u : ℕ → Bool) (k : ℕ) :
    prefixCount u k = (ofFn (fun i : Fin k ↦ u i)).count true := rfl

@[simp, grind =] lemma prefixCount_zero (u : ℕ → Bool) : prefixCount u 0 = 0 := rfl

@[simp, grind =] lemma prefixCount_succ (u : ℕ → Bool) (k : ℕ) :
    prefixCount u (k + 1) = prefixCount u k + if u k then 1 else 0 := by
  simp only [prefixCount, ofFn_succ', concat_eq_append, count_append, count_cons, count_nil,
    Fin.val_last, Fin.val_castSucc]
  cases u k <;> simp

lemma prefixCount_eq_sum (u : ℕ → Bool) (k : ℕ) :
    prefixCount u k = ∑ i ∈ Finset.range k, if u i then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [prefixCount_succ, Finset.sum_range_succ, ih]

lemma prefixCount_le (u : ℕ → Bool) (k : ℕ) : prefixCount u k ≤ k := by
  rw [prefixCount_eq_sum]
  exact (Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ by cases u i <;> simp).trans (by simp)

lemma prefixCount_periodicWord_length (w : List Bool) (hw : w ≠ []) :
    prefixCount (periodicWord w hw) w.length = countTrue w := by
  have hof : ofFn (fun i : Fin w.length ↦ periodicWord w hw i) = w :=
    ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [prefixCount, hof, countTrue]

private lemma prefixCount_mul_of_periodic {u : ℕ → Bool} {g : ℕ}
    (hper : ∀ n, u (n + g) = u n) (m : ℕ) :
    prefixCount u (m * g) = m * prefixCount u g := by
  have hmul : ∀ k n, u (n + k * g) = u n := fun k ↦ by
    induction k with
    | zero => intro n; simp
    | succ k ih => intro n; rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, prefixCount_eq_sum, Finset.sum_range_add, ← prefixCount_eq_sum, ih]
    have hblk : ∑ i ∈ Finset.range g, (if u (m * g + i) then 1 else 0) = prefixCount u g := by
      rw [prefixCount_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm, hmul]
    rw [hblk, Nat.succ_mul]

/-- The `1`-count on `m` full periods of `periodicWord w hw` equals `m * countTrue w`. -/
theorem prefixCount_periodicWord_mul_length (w : List Bool) (hw : w ≠ []) (m : ℕ) :
    prefixCount (periodicWord w hw) (m * w.length) = m * countTrue w := by
  rw [prefixCount_mul_of_periodic (periodicWord_add_length w hw) m,
    prefixCount_periodicWord_length]

/-- Prefix `1`-count bounds for a periodic binary word: for any `k`,
`(k / w.length) * countTrue w ≤ prefixCount (periodicWord w hw) k ≤
(k / w.length + 1) * countTrue w`. -/
theorem prefixCount_periodicWord_le (w : List Bool) (hw : w ≠ []) (k : ℕ) :
    (k / w.length) * countTrue w ≤ prefixCount (periodicWord w hw) k ∧
      prefixCount (periodicWord w hw) k ≤ (k / w.length + 1) * countTrue w := by
  have hpos : 0 < w.length := length_pos_of_ne_nil hw
  set q := k / w.length
  set r := k % w.length
  have hk : k = q * w.length + r := by
    have := Nat.div_add_mod k w.length; rw [Nat.mul_comm] at this; exact this.symm
  rw [hk, prefixCount_eq_sum, Finset.sum_range_add, ← prefixCount_eq_sum,
    prefixCount_periodicWord_mul_length]
  have hrem : ∑ i ∈ Finset.range r, (if periodicWord w hw (q * w.length + i) then 1 else 0) ≤
      countTrue w := by
    have hcongr : ∑ i ∈ Finset.range r, (if periodicWord w hw (q * w.length + i) then 1 else 0) =
        ∑ i ∈ Finset.range r, (if periodicWord w hw i then 1 else 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm, periodicWord_add_mul_length]
    rw [hcongr, ← prefixCount_periodicWord_length w hw, prefixCount_eq_sum]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.mod_lt k hpos).le)
  exact ⟨Nat.le_add_right _ _, by rw [Nat.succ_mul]; exact Nat.add_le_add_left hrem _⟩

private lemma rotate_mul_eq_self {α : Type*} {w : List α} {d : ℕ}
    (h : w.rotate d = w) (k : ℕ) : w.rotate (d * k) = w := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← rotate_rotate, ih, h]

private lemma rotate_gcd_eq_self {α : Type*} {w : List α} :
    ∀ a b, w.rotate a = w → w.rotate b = w → w.rotate (Nat.gcd a b) = w := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha hb
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simpa using hb
    · rw [Nat.gcd_rec]
      have hmod : w.rotate (b % a) = w := by
        calc w.rotate (b % a) = (w.rotate (a * (b / a))).rotate (b % a) := by
              rw [rotate_mul_eq_self ha]
          _ = w.rotate (a * (b / a) + b % a) := rotate_rotate w _ _
          _ = w.rotate b := by rw [Nat.div_add_mod]
          _ = w := hb
      exact ih (b % a) (Nat.mod_lt b hpos) a hmod ha

/-- Any nonempty binary word whose length and `1`-count are coprime is primitive. -/
theorem isPrimitive_of_coprime_length_countTrue {w : List Bool} (hw : w ≠ [])
    (hcop : Nat.Coprime w.length (countTrue w)) : IsPrimitive w := by
  refine ⟨hw, fun d hd0 hdl hrot ↦ ?_⟩
  set g := Nat.gcd d w.length
  have hrot_g : w.rotate g = w := rotate_gcd_eq_self d w.length hrot (rotate_length w)
  have hg_le : g ≤ d := Nat.gcd_le_left w.length hd0
  have hper_g : ∀ n, periodicWord w hw (n + g) = periodicWord w hw n := fun n ↦ by
    rw [← periodicWord_rotate w hw g n]; simp only [periodicWord, hrot_g]
  set m := w.length / g
  have hmg : m * g = w.length := Nat.div_mul_cancel (Nat.gcd_dvd_right d w.length)
  have hcnt : countTrue w = m * prefixCount (periodicWord w hw) g := by
    rw [← prefixCount_periodicWord_length w hw, ← hmg, prefixCount_mul_of_periodic hper_g m]
  have hm_eq_one : m = 1 := Nat.eq_one_of_dvd_one <| by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd ⟨g, hmg.symm⟩ ⟨prefixCount (periodicWord w hw) g, hcnt⟩
  rw [hm_eq_one, Nat.one_mul] at hmg
  omega

end BinaryBasic

/-! ### Lower/upper Christoffel words, central palindromes, and primitivity -/

section ChristoffelWords

/-- The lower Christoffel word of parameters `(a, b)`, of length `a + b`, whose `i`-th letter is
`true` (`1`) iff `((i + 1) * b) / (a + b) > (i * b) / (a + b)`. -/
def lowerChristoffel (a b : ℕ) : List Bool :=
  ofFn fun i : Fin (a + b) ↦ decide (((i.val + 1) * b) / (a + b) > (i.val * b) / (a + b))

lemma lowerChristoffel_def (a b : ℕ) :
    lowerChristoffel a b =
      ofFn fun i : Fin (a + b) ↦ decide (((i.val + 1) * b) / (a + b) > (i.val * b) / (a + b)) := rfl

/-- The upper Christoffel word of parameters `(a, b)`, defined as the reversal of
`lowerChristoffel a b`. -/
def upperChristoffel (a b : ℕ) : List Bool := (lowerChristoffel a b).reverse

lemma upperChristoffel_def (a b : ℕ) :
    upperChristoffel a b = (lowerChristoffel a b).reverse := rfl

/-- The central word of parameters `(a, b)`, of length `a + b - 2`, obtained by deleting the
initial and final letters of `lowerChristoffel a b`. -/
def centralWord (a b : ℕ) : List Bool :=
  ofFn fun i : Fin (a + b - 2) ↦
    decide (((i.val + 2) * b) / (a + b) > ((i.val + 1) * b) / (a + b))

lemma centralWord_def (a b : ℕ) :
    centralWord a b =
      ofFn fun i : Fin (a + b - 2) ↦
        decide (((i.val + 2) * b) / (a + b) > ((i.val + 1) * b) / (a + b)) := rfl

@[simp, grind =] lemma length_lowerChristoffel (a b : ℕ) :
    (lowerChristoffel a b).length = a + b := by simp only [lowerChristoffel, length_ofFn]

@[simp, grind =] lemma length_upperChristoffel (a b : ℕ) :
    (upperChristoffel a b).length = a + b := by
  simp only [upperChristoffel, length_reverse, length_lowerChristoffel]

@[simp, grind =] lemma length_centralWord (a b : ℕ) :
    (centralWord a b).length = a + b - 2 := by simp only [centralWord, length_ofFn]

lemma getElem_lowerChristoffel (a b : ℕ) {i : ℕ} (hi : i < a + b) :
    (lowerChristoffel a b)[i]'(by simpa [length_lowerChristoffel] using hi) =
      decide (((i + 1) * b) / (a + b) > (i * b) / (a + b)) := by simp [lowerChristoffel]

lemma getElem_centralWord (a b : ℕ) {i : ℕ} (hi : i < a + b - 2) :
    (centralWord a b)[i]'(by simpa [length_centralWord] using hi) =
      decide (((i + 2) * b) / (a + b) > ((i + 1) * b) / (a + b)) := by simp [centralWord]

private lemma christoffel_step_mono (a b i : ℕ) :
    (i * b) / (a + b) ≤ ((i + 1) * b) / (a + b) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right b (Nat.le_succ i))

private lemma christoffel_step_le_one (a b i : ℕ) :
    ((i + 1) * b) / (a + b) ≤ (i * b) / (a + b) + 1 := by
  by_cases h0 : a + b = 0
  · simp [h0]
  · have hpos : 0 < a + b := Nat.pos_of_ne_zero h0
    have hmul : (i + 1) * b ≤ i * b + (a + b) := by
      have : b ≤ a + b := Nat.le_add_left b a; linarith
    exact (Nat.div_le_div_right hmul).trans_eq (Nat.add_div_right (i * b) hpos)

private lemma count_true_ofFn {n : ℕ} (f : Fin n → Bool) :
    (ofFn f).count true =
      ∑ i ∈ Finset.range n, if h : i < n then (if f ⟨i, h⟩ then 1 else 0) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ofFn_succ', concat_eq_append, count_append, count_cons, count_nil, Finset.sum_range_succ]
    simp only [Nat.lt_add_one, ↓reduceDIte]
    have hsum : ∑ i ∈ Finset.range n,
        (if h : i < n + 1 then if f ⟨i, h⟩ then 1 else 0 else 0) =
        ∑ i ∈ Finset.range n,
        (if h : i < n then if f (Fin.castSucc ⟨i, h⟩) then 1 else 0 else 0) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hin : i < n := Finset.mem_range.mp hi; simp [hin, Nat.lt_succ_of_lt hin]
    rw [hsum, ← ih (fun i : Fin n ↦ f i.castSucc)]
    have hlast : f (Fin.last n) = f ⟨n, Nat.lt_add_one n⟩ := rfl
    rw [hlast]; cases f ⟨n, Nat.lt_add_one n⟩ <;> simp

private lemma telescoping_div_sum (a b k : ℕ) :
    ∑ i ∈ Finset.range k, (((i + 1) * b) / (a + b) - (i * b) / (a + b)) =
      (k * b) / (a + b) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; have := christoffel_step_mono a b k; omega

/-- The lower Christoffel word of parameters `(a, b)` with `0 < a + b` contains exactly `b` ones. -/
theorem countTrue_lowerChristoffel {a b : ℕ} (hpos : 0 < a + b) :
    countTrue (lowerChristoffel a b) = b := by
  rw [countTrue, lowerChristoffel, count_true_ofFn]
  have hsum : ∑ i ∈ Finset.range (a + b),
      (if h : i < a + b then
        if decide (((i + 1) * b) / (a + b) > (i * b) / (a + b)) then 1 else 0
      else 0) =
      ∑ i ∈ Finset.range (a + b), (((i + 1) * b) / (a + b) - (i * b) / (a + b)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < a + b := Finset.mem_range.mp hi
    have hle := christoffel_step_mono a b i
    have hstep := christoffel_step_le_one a b i
    simp only [hlt, ↓reduceDIte]
    by_cases hgt : ((i + 1) * b) / (a + b) > (i * b) / (a + b)
    · simp only [decide_eq_true_eq, hgt, ↓reduceIte]; omega
    · simp only [decide_eq_true_eq, hgt, ↓reduceIte]; omega
  rw [hsum, telescoping_div_sum, Nat.mul_div_cancel_left b hpos]

/-- The upper Christoffel word of parameters `(a, b)` with `0 < a + b` contains exactly `b` ones. -/
theorem countTrue_upperChristoffel {a b : ℕ} (hpos : 0 < a + b) :
    countTrue (upperChristoffel a b) = b := by
  rw [upperChristoffel, countTrue_reverse, countTrue_lowerChristoffel hpos]

/-- For `a ≥ 1` and `b ≥ 1`, the lower Christoffel word decomposes as
`false :: centralWord a b ++ [true]`. -/
theorem lowerChristoffel_eq_false_append_central_append_true {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    lowerChristoffel a b = false :: centralWord a b ++ [true] := by
  have hlen : (lowerChristoffel a b).length = (false :: centralWord a b ++ [true]).length := by
    simp only [length_lowerChristoffel, length_cons, length_append, length_centralWord, length_nil]
    omega
  refine ext_getElem hlen fun i hi hi' ↦ ?_
  have hi_ab : i < a + b := by simpa [length_lowerChristoffel] using hi
  rw [getElem_lowerChristoffel a b hi_ab]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.zero_div, gt_iff_lt,
      cons_append, getElem_cons_zero, decide_eq_false_iff_not, not_lt, Nat.le_zero]
    exact Nat.div_eq_of_lt (by omega)
  · by_cases hilast : i = a + b - 1
    · subst hilast
      have hpos : 0 < a + b := by omega
      have h1 : (a + b - 1 + 1) * b / (a + b) = b := by
        rw [show a + b - 1 + 1 = a + b by omega, Nat.mul_div_cancel_left b hpos]
      have h2 : (a + b - 1) * b / (a + b) < b := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        have : (a + b - 1) * b + b = (a + b) * b := by
          rw [← Nat.add_one_mul, show a + b - 1 + 1 = a + b by omega]
        linarith
      have hrhs : (false :: centralWord a b ++ [true])[a + b - 1]'hi' = true := by
        have hlen_c : (false :: centralWord a b).length = a + b - 1 := by
          simp only [length_cons, length_centralWord]; omega
        rw [getElem_append_right (by omega : (false :: centralWord a b).length ≤ a + b - 1)]
        simp [hlen_c]
      rw [hrhs, h1]; exact decide_eq_true h2
    · have himid : i - 1 < (centralWord a b).length := by
        simp only [length_centralWord]; omega
      have hrhs : (false :: centralWord a b ++ [true])[i]'hi' =
          (centralWord a b)[i - 1]'himid := by
        rw [getElem_append_left (by simp only [length_cons, length_centralWord]; omega)]
        cases i with
        | zero => contradiction
        | succ k => simp
      rw [hrhs, getElem_centralWord a b (by simpa [length_centralWord] using himid)]
      rw [show i - 1 + 2 = i + 1 by omega, show i - 1 + 1 = i by omega]

private lemma not_dvd_mul_of_coprime {a b k : ℕ} (hcop : Nat.Coprime a b)
    (hk0 : 0 < k) (hk : k < a + b) : ¬ (a + b) ∣ k * b := by
  intro hdvd
  have hcop' : Nat.Coprime (a + b) b := by simpa [Nat.coprime_add_self_left] using hcop
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hk0 (hcop'.dvd_of_dvd_mul_right hdvd)) hk

private lemma div_sub_mul_of_not_dvd {a b k : ℕ} (hcop : Nat.Coprime a b)
    (hk0 : 0 < k) (hk : k < a + b) :
    ((a + b - k) * b) / (a + b) = b - 1 - (k * b) / (a + b) := by
  have hpos : 0 < a + b := by omega
  have hndvd := not_dvd_mul_of_coprime hcop hk0 hk
  have hmod_pos : 0 < (k * b) % (a + b) :=
    Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hmod_lt : (k * b) % (a + b) < a + b := Nat.mod_lt _ hpos
  have hdiv : (a + b) * ((k * b) / (a + b)) + (k * b) % (a + b) = k * b := Nat.div_add_mod _ _
  have hb_pos : 0 < b := by
    by_contra hb0; have hb' : b = 0 := by omega
    subst hb'; simp at hndvd
  have hq_lt : (k * b) / (a + b) < b := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    have : k * b < (a + b) * b := Nat.mul_lt_mul_of_pos_right hk hb_pos
    linarith
  have hsum : (a + b - k) * b + k * b = (a + b) * b := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hk.le]
  set q := (k * b) / (a + b)
  set r := (k * b) % (a + b)
  have hdecomp : (a + b - k) * b = (a + b) * (b - 1 - q) + (a + b - r) := by
    have hsub_q : ((b - 1 - q : ℕ) : ℤ) = (b : ℤ) - 1 - (q : ℤ) := by omega
    zify [hk.le, hmod_lt.le] at hsum hdiv ⊢
    rw [hsub_q]; linarith
  rw [hdecomp, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : a + b - r < a + b), Nat.add_zero]

/-- **Central Palindrome Theorem**: for coprime `a ≥ 1, b ≥ 1`, the central word `centralWord a b`
is a palindrome, i.e., `(centralWord a b).reverse = centralWord a b`. -/
theorem centralWord_reverse {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    (centralWord a b).reverse = centralWord a b := by
  refine ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi_len : i < a + b - 2 := by simpa [length_centralWord] using hi
  rw [getElem_reverse, getElem_centralWord a b (by simp [length_centralWord]; omega),
    getElem_centralWord a b hi_len]
  simp only [length_centralWord]
  rw [show a + b - 2 - 1 - i + 2 = a + b - (i + 1) by omega,
    show a + b - 2 - 1 - i + 1 = a + b - (i + 2) by omega,
    div_sub_mul_of_not_dvd hcop (k := i + 1) (by omega) (by omega),
    div_sub_mul_of_not_dvd hcop (k := i + 2) (by omega) (by omega)]
  have hq : ∀ m < a + b, (m * b) / (a + b) < b := fun m hm ↦ by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : m * b < (a + b) * b := Nat.mul_lt_mul_of_pos_right hm (by omega)
    linarith
  have := hq (i + 1) (by omega)
  have := hq (i + 2) (by omega)
  congr 1; exact propext (by omega)

/-- The central word of coprime positive `(a, b)` satisfies `List.Palindrome`. -/
theorem palindrome_centralWord {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    Palindrome (centralWord a b) :=
  Palindrome.of_reverse_eq (centralWord_reverse ha hb hcop)

/-- For coprime `a ≥ 1, b ≥ 1`, the upper Christoffel word decomposes as
`true :: centralWord a b ++ [false]`. -/
theorem upperChristoffel_eq_true_append_central_append_false {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    upperChristoffel a b = true :: centralWord a b ++ [false] := by
  rw [upperChristoffel, lowerChristoffel_eq_false_append_central_append_true ha hb]
  simp only [reverse_cons, reverse_append, reverse_nil, nil_append,
    centralWord_reverse ha hb hcop, cons_append]

/-- The conjugate word `true :: false :: centralWord a b` (`10p`) equals the `(a + b - 1)`-step
cyclic shift of `lowerChristoffel a b` (`0p1`). -/
theorem isCyclicShift_lowerChristoffel_one_zero_central {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    true :: false :: centralWord a b = (lowerChristoffel a b).rotate (a + b - 1) := by
  rw [lowerChristoffel_eq_false_append_central_append_true ha hb]
  have hlen : (false :: centralWord a b).length = a + b - 1 := by
    simp only [length_cons, length_centralWord]; omega
  rw [show false :: centralWord a b ++ [true] = (false :: centralWord a b) ++ [true] from rfl,
    ← hlen, rotate_append_length_eq]
  rfl

private lemma christoffel_letter_iff_mod_ge {a b : ℕ} (hpos : 0 < a + b) (m : ℕ) :
    decide (((m + 1) * b) / (a + b) > (m * b) / (a + b)) = decide (a ≤ (m * b) % (a + b)) := by
  have hdiv : (a + b) * ((m * b) / (a + b)) + (m * b) % (a + b) = m * b := Nat.div_add_mod _ _
  have hstep : (m + 1) * b = (a + b) * ((m * b) / (a + b)) + ((m * b) % (a + b) + b) := by
    linarith
  rw [hstep, Nat.mul_add_div hpos]
  congr 1
  exact propext ⟨fun h ↦ by
    have hge := (Nat.div_pos_iff.mp (by omega : 0 < ((m * b) % (a + b) + b) / (a + b))).2
    omega,
    fun h ↦ by have := Nat.div_pos (by omega : a + b ≤ (m * b) % (a + b) + b) hpos; omega⟩

private lemma exists_shift_mul_mod_eq_pred {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    ∃ k < a + b, ((k + 1) * b) % (a + b) = a + b - 1 := by
  have hcop' : Nat.Coprime b (a + b) := by simpa [Nat.coprime_add_self_right] using hcop.symm
  set x : ℤ := (-Nat.gcdA b (a + b) - 1) % (a + b : ℤ)
  have hx_nn : 0 ≤ x := Int.emod_nonneg _ (by omega)
  have hx_lt : x < (a + b : ℤ) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨x.toNat, by omega, ?_⟩
  have hbez : (b : ℤ) * Nat.gcdA b (a + b) + (a + b : ℤ) * Nat.gcdB b (a + b) = 1 := by
    have := Nat.gcd_eq_gcd_ab b (a + b); rw [hcop'.gcd_eq_one] at this; push_cast at this; linarith
  have hmod_eq : ((x + 1) * (b : ℤ)) % (a + b : ℤ) = (a + b - 1 : ℤ) := by
    have hsub : (x + 1) % (a + b : ℤ) = (-Nat.gcdA b (a + b)) % (a + b : ℤ) := by
      simp only [x, Int.emod_add_emod]; ring_nf
    rw [Int.mul_emod, hsub, ← Int.mul_emod,
      show (-Nat.gcdA b (a + b)) * (b : ℤ) =
        (a + b - 1 : ℤ) + (a + b : ℤ) * (Nat.gcdB b (a + b) - 1) by linarith,
      Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hcast : ((((x.toNat + 1) * b) % (a + b) : ℕ) : ℤ) = ((x + 1) * (b : ℤ)) % (a + b : ℤ) := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_add, Int.natCast_add,
      Int.toNat_of_nonneg hx_nn, Int.natCast_one]
  omega

/-- The conjugate word `false :: true :: centralWord a b` (`01p`) is a cyclic shift of
`lowerChristoffel a b` (`0p1`) when `a ≥ 1, b ≥ 1, Nat.Coprime a b`. -/
theorem isCyclicShift_lowerChristoffel_zero_one_central {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) :
    ∃ k, false :: true :: centralWord a b = (lowerChristoffel a b).rotate k := by
  have hpos : 0 < a + b := by omega
  rcases exists_shift_mul_mod_eq_pred ha hb hcop with ⟨k, _, hkb⟩
  refine ⟨k, ext_getElem (by simp only [length_cons, length_centralWord, length_rotate,
    length_lowerChristoffel]; omega) fun i hi hi' ↦ ?_⟩
  have hi_ab : i < a + b := by simpa [length_rotate, length_lowerChristoffel] using hi'
  rw [getElem_rotate]
  have hget : (lowerChristoffel a b)[(i + k) % (lowerChristoffel a b).length]'(Nat.mod_lt _
      (by simpa [length_lowerChristoffel] using hpos)) =
      decide ((((i + k) % (a + b) + 1) * b) / (a + b) > (((i + k) % (a + b)) * b) / (a + b)) := by
    simpa only [length_lowerChristoffel] using
      getElem_lowerChristoffel a b (i := (i + k) % (a + b)) (Nat.mod_lt _ hpos)
  rw [hget, christoffel_letter_iff_mod_ge hpos, Nat.mod_mul_mod]
  cases i with
  | zero =>
    simp only [Nat.zero_add, getElem_cons_zero]
    have hlt : (k * b) % (a + b) < a + b := Nat.mod_lt _ hpos
    have hmod2 : ((k * b) % (a + b) + b) % (a + b) = a + b - 1 := by
      simpa [Nat.succ_mul, Nat.mod_add_mod] using hkb
    have hk_mod : (k * b) % (a + b) = a - 1 := by
      by_cases hcmp : (k * b) % (a + b) + b < a + b
      · rw [Nat.mod_eq_of_lt hcmp] at hmod2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod2; omega
    rw [hk_mod]; exact (decide_eq_false (by omega)).symm
  | succ i' =>
    cases i' with
    | zero =>
      simp only [getElem_cons_succ, getElem_cons_zero, Nat.add_comm 1 k, hkb]
      exact (decide_eq_true (by omega)).symm
    | succ r =>
      have hr : r < a + b - 2 := by omega
      simp only [getElem_cons_succ]
      rw [getElem_centralWord a b hr, christoffel_letter_iff_mod_ge hpos (r + 1)]
      set s := ((r + 1) * b) % (a + b)
      have hs_lt : s < a + b := Nat.mod_lt _ hpos
      have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 ↦
        not_dvd_mul_of_coprime hcop (k := r + 1) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hs0)
      have hs_ne_a : s ≠ a := fun hsa ↦
        not_dvd_mul_of_coprime hcop (k := r + 2) (by omega) (by omega) <|
          Nat.dvd_of_mod_eq_zero <| by
            rw [show (r + 2) * b = (r + 1) * b + b by ring, ← Nat.mod_add_mod,
              show ((r + 1) * b) % (a + b) = s from rfl, hsa, Nat.mod_self]
      have hmod_r : ((r + 2 + k) * b) % (a + b) = s - 1 := by
        rw [show (r + 2 + k) * b = (r + 1) * b + (k + 1) * b by ring, Nat.add_mod, hkb]
        change (s + (a + b - 1)) % (a + b) = s - 1
        rw [show s + (a + b - 1) = (s - 1) + (a + b) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hmod_r]; congr 1; exact propext (by omega)

/-- The conjugate word `true :: false :: centralWord a b` has length `a + b` and weight `b`. -/
theorem length_and_countTrue_one_zero_central {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (true :: false :: centralWord a b).length = a + b ∧
      countTrue (true :: false :: centralWord a b) = b := by
  rw [isCyclicShift_lowerChristoffel_one_zero_central ha hb, length_rotate,
    length_lowerChristoffel, countTrue_rotate, countTrue_lowerChristoffel (by omega)]
  exact ⟨rfl, rfl⟩

/-- The conjugate word `false :: true :: centralWord a b` has length `a + b` and weight `b`. -/
theorem length_and_countTrue_zero_one_central {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) :
    (false :: true :: centralWord a b).length = a + b ∧
      countTrue (false :: true :: centralWord a b) = b := by
  rcases isCyclicShift_lowerChristoffel_zero_one_central ha hb hcop with ⟨k, hk⟩
  rw [hk, length_rotate, length_lowerChristoffel, countTrue_rotate,
    countTrue_lowerChristoffel (by omega)]
  exact ⟨rfl, rfl⟩

/-- Every lower Christoffel word with coprime `a ≥ 1, b ≥ 1` is primitive. -/
theorem isPrimitive_lowerChristoffel {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) : IsPrimitive (lowerChristoffel a b) := by
  have hne : lowerChristoffel a b ≠ [] := fun h ↦ by
    have hlen := congrArg length h
    simp only [length_lowerChristoffel, length_nil] at hlen; omega
  refine isPrimitive_of_coprime_length_countTrue hne ?_
  rw [length_lowerChristoffel, countTrue_lowerChristoffel (by omega)]
  simpa [Nat.coprime_add_self_left] using hcop

/-- Direct primitivity form for `lowerChristoffel a b`: no nontrivial rotation `0 < d < a + b`
fixes `lowerChristoffel a b`. -/
theorem lowerChristoffel_primitive {a b d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (hd0 : 0 < d) (hd : d < a + b)
    (hrot : (lowerChristoffel a b).rotate d = lowerChristoffel a b) : False :=
  (isPrimitive_lowerChristoffel ha hb hcop).2 d hd0 (by simpa [length_lowerChristoffel] using hd)
    hrot

end ChristoffelWords

/-! ### Prefix surplus and discounted Abelian generating series -/

section PrefixSurplus

/-- Integer prefix surplus of `1`-counts between two infinite binary words `u` and `v` at
horizon `k`: $|u_{[0,k)}|_1 - |v_{[0,k)}|_1$. -/
def prefixSurplus (u v : ℕ → Bool) (k : ℕ) : ℤ :=
  (prefixCount u k : ℤ) - (prefixCount v k : ℤ)

lemma prefixSurplus_def (u v : ℕ → Bool) (k : ℕ) :
    prefixSurplus u v k = (prefixCount u k : ℤ) - (prefixCount v k : ℤ) := rfl

/-- Real-valued prefix surplus of `1`-counts between `u` and `v` at horizon `k`. -/
def prefixSurplusReal (u v : ℕ → Bool) (k : ℕ) : ℝ := (prefixSurplus u v k : ℝ)

lemma prefixSurplusReal_def (u v : ℕ → Bool) (k : ℕ) :
    prefixSurplusReal u v k = (prefixSurplus u v k : ℝ) := rfl

@[simp, grind =] lemma prefixSurplus_zero (u v : ℕ → Bool) : prefixSurplus u v 0 = 0 := rfl

@[simp, grind =] lemma prefixSurplusReal_zero (u v : ℕ → Bool) :
    prefixSurplusReal u v 0 = 0 := by simp [prefixSurplusReal]

lemma prefixSurplus_succ (u v : ℕ → Bool) (k : ℕ) :
    prefixSurplus u v (k + 1) =
      prefixSurplus u v k + ((if u k then (1 : ℤ) else 0) - (if v k then 1 else 0)) := by
  simp only [prefixSurplus, prefixCount_succ, Nat.cast_add]
  cases u k <;> cases v k <;> simp <;> ring

lemma prefixSurplusReal_eq_sum (u v : ℕ → Bool) (k : ℕ) :
    prefixSurplusReal u v k =
      ∑ i ∈ Finset.range k, ((if u i then (1 : ℝ) else 0) - (if v i then 1 else 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prefixSurplusReal, prefixSurplus_succ, Int.cast_add, Int.cast_sub, Finset.sum_range_succ,
      ← prefixSurplusReal, ih]
    cases u k <;> cases v k <;> simp

/-- For any finite binary word `p`, the periodic extensions `(10p)^∞` and `(01p)^∞` have prefix
surplus `1` iff `k % (p.length + 2) = 1`, and `0` otherwise. -/
theorem prefixSurplus_periodic_one_zero_zero_one (p : List Bool) (k : ℕ) :
    prefixSurplus (periodicWord (true :: false :: p) (cons_ne_nil _ _))
      (periodicWord (false :: true :: p) (cons_ne_nil _ _)) k =
      if k % (p.length + 2) = 1 then 1 else 0 := by
  set n := p.length + 2
  have hn : 2 ≤ n := by omega
  have hlen1 : (true :: false :: p).length = n := by simp [n]
  have hlen2 : (false :: true :: p).length = n := by simp [n]
  induction k with
  | zero => simp [Nat.zero_mod]
  | succ k ih =>
    rw [prefixSurplus_succ, ih]
    have hlt : k % n < n := Nat.mod_lt k (by omega)
    have hu : periodicWord (true :: false :: p) (cons_ne_nil _ _) k =
        (true :: false :: p)[k % n]'(by simpa [hlen1] using hlt) := by
      simp only [periodicWord, hlen1]
    have hv : periodicWord (false :: true :: p) (cons_ne_nil _ _) k =
        (false :: true :: p)[k % n]'(by simpa [hlen2] using hlt) := by
      simp only [periodicWord, hlen2]
    rw [hu, hv]
    by_cases hr0 : k % n = 0
    · have hmod1 : (k + 1) % n = 1 := by
        rw [Nat.add_mod, hr0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 1 < n)]
      simp [hr0, hmod1]
    · by_cases hr1 : k % n = 1
      · have hmod2 : (k + 1) % n ≠ 1 := by
          rw [Nat.add_mod, hr1]
          by_cases hn2 : n = 2
          · rw [hn2]; decide
          · rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]; omega
        simp [hr1, hmod2]
      · obtain ⟨r', hr'⟩ : ∃ r', k % n = r' + 2 := ⟨k % n - 2, by omega⟩
        have hmod3 : (k + 1) % n ≠ 1 := by
          rw [Nat.add_mod, hr', Nat.mod_eq_of_lt (by omega : 1 < n)]
          by_cases htop : r' + 2 + 1 = n
          · rw [htop, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega : r' + 2 + 1 < n)]; omega
        have heq_elem :
            (true :: false :: p)[k % n]'(by simpa [hlen1] using hlt) =
              (false :: true :: p)[k % n]'(by simpa [hlen2] using hlt) := by simp [hr']
        rw [heq_elem]; simp [hr1, hmod3]

/-- Exact discounted prefix-surplus generating series for `(10p)^∞` versus `(01p)^∞`: for any
`p : List Bool` and `0 ≤ β < 1`,
`(1 - β) * ∑' k, β ^ k * prefixSurplusReal u v (k + 1) = (1 - β) / (1 - β ^ (p.length + 2))`. -/
theorem discounted_prefixSurplusReal_periodic_one_zero_zero_one (p : List Bool) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (1 - β) *
        ∑' k : ℕ,
          β ^ k *
            prefixSurplusReal (periodicWord (true :: false :: p) (cons_ne_nil _ _))
              (periodicWord (false :: true :: p) (cons_ne_nil _ _)) (k + 1) =
      (1 - β) / (1 - β ^ (p.length + 2)) := by
  set n := p.length + 2
  have hn : 2 ≤ n := by omega
  have hterm : ∀ k : ℕ,
      β ^ k * prefixSurplusReal (periodicWord (true :: false :: p) (cons_ne_nil _ _))
        (periodicWord (false :: true :: p) (cons_ne_nil _ _)) (k + 1) =
      if k % n = 0 then β ^ k else 0 := by
    intro k
    rw [prefixSurplusReal, prefixSurplus_periodic_one_zero_zero_one]
    have hiff : (k + 1) % n = 1 ↔ k % n = 0 := ⟨fun h ↦ by
      have hlt : k % n < n := Nat.mod_lt k (by omega)
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] at h
      by_cases htop : k % n + 1 = n
      · rw [htop, Nat.mod_self] at h; omega
      · rw [Nat.mod_eq_of_lt (by omega : k % n + 1 < n)] at h; omega,
      fun h ↦ by
        rw [Nat.add_mod, h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 1 < n)]⟩
    change β ^ k * ((if (k + 1) % n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) =
      if k % n = 0 then β ^ k else 0
    by_cases hk : k % n = 0
    · have hk1 : (k + 1) % n = 1 := hiff.mpr hk; simp [hk, hk1]
    · have hk1 : (k + 1) % n ≠ 1 := mt hiff.mp hk; simp [hk, hk1]
  simp_rw [hterm]
  have hinj : Function.Injective (fun j : ℕ ↦ j * n) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) h
  have hsupp : Function.support (fun k : ℕ ↦ if k % n = 0 then β ^ k else 0) ⊆
      Set.range (fun j : ℕ ↦ j * n) := by
    intro k hk
    have h0 : k % n = 0 := by by_contra hne; exact hk (by simp [hne])
    refine ⟨k / n, ?_⟩
    have hdiv := Nat.div_add_mod k n; rw [h0, Nat.add_zero, Nat.mul_comm] at hdiv; exact hdiv
  have htsum : (∑' k : ℕ, if k % n = 0 then β ^ k else 0) = ∑' j : ℕ, (β ^ n) ^ j := by
    rw [← hinj.tsum_eq hsupp]
    exact tsum_congr fun j ↦ by simp only [Nat.mul_mod_left, ↓reduceIte]; rw [Nat.mul_comm, pow_mul]
  rw [htsum, tsum_geometric_of_lt_one (pow_nonneg hβ0 n) (pow_lt_one₀ hβ0 hβ1 (by omega)),
    div_eq_mul_inv]

/-- For any right-infinite binary tail `s : ℕ → Bool`, the words `10s` and `01s` have prefix
surplus `1` at `k = 1` and `0` for all `k ≥ 2`. -/
theorem prefixSurplus_one_zero_zero_one_tail (s : ℕ → Bool) :
    prefixSurplus (fun n ↦ match n with | 0 => true | 1 => false | k + 2 => s k)
      (fun n ↦ match n with | 0 => false | 1 => true | k + 2 => s k) 1 = 1 ∧
    ∀ k, 2 ≤ k →
      prefixSurplus (fun n ↦ match n with | 0 => true | 1 => false | k + 2 => s k)
        (fun n ↦ match n with | 0 => false | 1 => true | k + 2 => s k) k = 0 := by
  set u : ℕ → Bool := fun n ↦ match n with | 0 => true | 1 => false | k + 2 => s k
  set v : ℕ → Bool := fun n ↦ match n with | 0 => false | 1 => true | k + 2 => s k
  have h1 : prefixSurplus u v 1 = 1 := by rw [prefixSurplus_succ, prefixSurplus_zero]; simp [u, v]
  refine ⟨h1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => rw [Nat.add_zero, prefixSurplus_succ, h1]; simp [u, v]
  | succ m ih =>
    rw [← Nat.add_assoc, prefixSurplus_succ, ih]
    have huv : u (2 + m) = v (2 + m) := by rw [Nat.add_comm 2 m]
    simp [huv]

/-- Exact discounted prefix-surplus generating series for `10s` versus `01s`: for every
`s : ℕ → Bool` and every `β : ℝ`,
`(1 - β) * ∑' k, β ^ k * prefixSurplusReal (10s) (01s) (k + 1) = 1 - β`. -/
theorem discounted_prefixSurplusReal_one_zero_zero_one_tail (s : ℕ → Bool) (β : ℝ) :
    (1 - β) *
        ∑' k : ℕ,
          β ^ k *
            prefixSurplusReal (fun n ↦ match n with | 0 => true | 1 => false | k + 2 => s k)
              (fun n ↦ match n with | 0 => false | 1 => true | k + 2 => s k) (k + 1) =
      1 - β := by
  have ⟨h1, hge⟩ := prefixSurplus_one_zero_zero_one_tail s
  rw [tsum_eq_single 0]
  · simp [prefixSurplusReal, h1]
  · intro k hk; simp [prefixSurplusReal, hge (k + 1) (by omega)]

/-- The all-ones word `1^∞` and `01^∞` have constant prefix surplus `1` at every horizon `k ≥ 1`. -/
theorem prefixSurplus_all_one_zero_all_one {k : ℕ} (hk : 1 ≤ k) :
    prefixSurplus (fun _ ↦ true) (fun n ↦ decide (n ≠ 0)) k = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => rw [Nat.add_zero, prefixSurplus_succ, prefixSurplus_zero]; simp
  | succ m ih => rw [← Nat.add_assoc, prefixSurplus_succ, ih]; simp

/-- Exact discounted prefix-surplus generating series for `1^∞` versus `01^∞`: for `0 ≤ β < 1`,
`(1 - β) * ∑' k, β ^ k * prefixSurplusReal (1^∞) (01^∞) (k + 1) = 1`. -/
theorem discounted_prefixSurplusReal_all_one_zero_all_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (1 - β) *
        ∑' k : ℕ,
          β ^ k * prefixSurplusReal (fun _ ↦ true) (fun n ↦ decide (n ≠ 0)) (k + 1) = 1 := by
  have hterm : ∀ k : ℕ,
      β ^ k * prefixSurplusReal (fun _ ↦ true) (fun n ↦ decide (n ≠ 0)) (k + 1) = β ^ k :=
    fun k ↦ by
      rw [prefixSurplusReal, prefixSurplus_all_one_zero_all_one (Nat.succ_le_succ (Nat.zero_le k))]
      simp
  simp_rw [hterm]
  rw [tsum_geometric_of_lt_one hβ0 hβ1, mul_inv_cancel₀ (by linarith)]

end PrefixSurplus

/-! ### Mechanical Sturmian words -/

section SturmianWords

/-- The lower mechanical Sturmian word of slope `α : ℝ`, whose `n`-th letter is `true` (`1`) iff
`⌊(n + 1) * α⌋ > ⌊n * α⌋`. -/
noncomputable def lowerSturmian (α : ℝ) (n : ℕ) : Bool :=
  decide (⌊((n + 1 : ℕ) : ℝ) * α⌋ > ⌊(n : ℝ) * α⌋)

lemma lowerSturmian_def (α : ℝ) (n : ℕ) :
    lowerSturmian α n = decide (⌊((n + 1 : ℕ) : ℝ) * α⌋ > ⌊(n : ℝ) * α⌋) := rfl

/-- The upper mechanical Sturmian word of slope `α : ℝ`, whose `n`-th letter is `true` (`1`) iff
`⌈(n + 1) * α⌉ > ⌈n * α⌉`. -/
noncomputable def upperSturmian (α : ℝ) (n : ℕ) : Bool :=
  decide (⌈((n + 1 : ℕ) : ℝ) * α⌉ > ⌈(n : ℝ) * α⌉)

lemma upperSturmian_def (α : ℝ) (n : ℕ) :
    upperSturmian α n = decide (⌈((n + 1 : ℕ) : ℝ) * α⌉ > ⌈(n : ℝ) * α⌉) := rfl

/-- The characteristic Sturmian word of slope `α : ℝ`, obtained by deleting the initial letter of
`lowerSturmian α`. -/
noncomputable def characteristicSturmian (α : ℝ) (n : ℕ) : Bool := lowerSturmian α (n + 1)

lemma characteristicSturmian_def (α : ℝ) (n : ℕ) :
    characteristicSturmian α n = lowerSturmian α (n + 1) := rfl

/-- For `α ∈ [0, 1)`, the initial letter of `lowerSturmian α` is `false` (`0`). -/
theorem lowerSturmian_zero {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    lowerSturmian α 0 = false := by
  rw [lowerSturmian]
  simp only [Nat.cast_zero, zero_mul, Int.floor_zero, Nat.zero_add, Nat.cast_one, one_mul,
    gt_iff_lt, decide_eq_false_iff_not, not_lt]
  have := Int.floor_eq_zero_iff.mpr ⟨hα0, hα1⟩; omega

/-- For `α ∈ (0, 1]`, the initial letter of `upperSturmian α` is `true` (`1`). -/
theorem upperSturmian_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    upperSturmian α 0 = true := by
  rw [upperSturmian]
  simp only [Nat.cast_zero, zero_mul, Int.ceil_zero, Nat.zero_add, Nat.cast_one, one_mul,
    gt_iff_lt, decide_eq_true_eq]
  have hcl : ⌈α⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by simpa using hα1⟩
  omega

private lemma lowerSturmian_step_int {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (k : ℕ) :
    (if lowerSturmian α k then (1 : ℤ) else 0) =
      ⌊((k + 1 : ℕ) : ℝ) * α⌋ - ⌊(k : ℝ) * α⌋ := by
  have heq : ((k + 1 : ℕ) : ℝ) * α = (k : ℝ) * α + α := by push_cast; ring
  have hmono : ⌊(k : ℝ) * α⌋ ≤ ⌊((k + 1 : ℕ) : ℝ) * α⌋ := Int.floor_mono (by linarith)
  have hstep : ⌊((k + 1 : ℕ) : ℝ) * α⌋ ≤ ⌊(k : ℝ) * α⌋ + 1 := by
    have hlt : ((k + 1 : ℕ) : ℝ) * α < ((⌊(k : ℝ) * α⌋ + 2 : ℤ) : ℝ) := by
      push_cast; linarith [Int.lt_floor_add_one ((k : ℝ) * α)]
    have := Int.floor_lt.mpr hlt; omega
  rw [lowerSturmian]
  by_cases hgt : ⌊((k + 1 : ℕ) : ℝ) * α⌋ > ⌊(k : ℝ) * α⌋
  · simp only [decide_eq_true_eq, hgt, ↓reduceIte]; omega
  · simp only [decide_eq_true_eq, hgt, ↓reduceIte]; omega

/-- Exact prefix `1`-count of the lower Sturmian word: for `0 ≤ α < 1` and all `n : ℕ`,
`(prefixCount (lowerSturmian α) n : ℤ) = ⌊(n : ℝ) * α⌋`. -/
theorem prefixCount_lowerSturmian {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (n : ℕ) :
    (prefixCount (lowerSturmian α) n : ℤ) = ⌊(n : ℝ) * α⌋ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefixCount_succ, Nat.cast_add, ih]
    have hcast : ((if lowerSturmian α n then (1 : ℕ) else 0 : ℕ) : ℤ) =
        if lowerSturmian α n then (1 : ℤ) else 0 := by cases lowerSturmian α n <;> simp
    rw [hcast, lowerSturmian_step_int hα0 hα1 n]; ring

/-- Discrepancy bound for the lower Sturmian word: for `0 ≤ α < 1` and all `n : ℕ`,
`|(prefixCount (lowerSturmian α) n : ℝ) - (n : ℝ) * α| ≤ 1`. -/
theorem abs_prefixCount_lowerSturmian_sub_mul_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (n : ℕ) :
    |(prefixCount (lowerSturmian α) n : ℝ) - (n : ℝ) * α| ≤ 1 := by
  have hcnt : (prefixCount (lowerSturmian α) n : ℝ) = (⌊(n : ℝ) * α⌋ : ℝ) := by
    exact_mod_cast prefixCount_lowerSturmian hα0 hα1 n
  rw [hcnt, abs_le]
  exact ⟨by linarith [Int.lt_floor_add_one ((n : ℝ) * α)], by linarith [Int.floor_le ((n : ℝ) * α)]⟩

/-- **Sturmian $1$-balance**: for `0 ≤ α < 1`, any two length-`n` factors of `lowerSturmian α`
differ in `1`-count by at most `1`. -/
theorem lowerSturmian_balance {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (i j n : ℕ) :
    |(prefixCount (fun k ↦ lowerSturmian α (i + k)) n : ℤ) -
      (prefixCount (fun k ↦ lowerSturmian α (j + k)) n : ℤ)| ≤ 1 := by
  have hslice : ∀ m : ℕ,
      (prefixCount (fun k ↦ lowerSturmian α (m + k)) n : ℤ) =
        ⌊((m + n : ℕ) : ℝ) * α⌋ - ⌊(m : ℝ) * α⌋ := fun m ↦ by
    have hadd : prefixCount (lowerSturmian α) (m + n) =
        prefixCount (lowerSturmian α) m + prefixCount (fun k ↦ lowerSturmian α (m + k)) n := by
      rw [prefixCount_eq_sum, Finset.sum_range_add, ← prefixCount_eq_sum, ← prefixCount_eq_sum]
    have := prefixCount_lowerSturmian hα0 hα1 (m + n)
    have := prefixCount_lowerSturmian hα0 hα1 m
    omega
  rw [hslice i, hslice j]
  have hbound : ∀ m : ℕ,
      ⌊(n : ℝ) * α⌋ ≤ ⌊((m + n : ℕ) : ℝ) * α⌋ - ⌊(m : ℝ) * α⌋ ∧
      ⌊((m + n : ℕ) : ℝ) * α⌋ - ⌊(m : ℝ) * α⌋ ≤ ⌊(n : ℝ) * α⌋ + 1 := fun m ↦ by
    have hsum : ((m + n : ℕ) : ℝ) * α = (m : ℝ) * α + (n : ℝ) * α := by push_cast; ring
    have hlo : ((⌊(m : ℝ) * α⌋ + ⌊(n : ℝ) * α⌋ : ℤ) : ℝ) ≤ ((m + n : ℕ) : ℝ) * α := by
      push_cast; linarith [Int.floor_le ((m : ℝ) * α), Int.floor_le ((n : ℝ) * α)]
    have hhi : ((m + n : ℕ) : ℝ) * α < ((⌊(m : ℝ) * α⌋ + ⌊(n : ℝ) * α⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.lt_floor_add_one ((m : ℝ) * α), Int.lt_floor_add_one ((n : ℝ) * α)]
    have := Int.le_floor.mpr hlo; have := Int.floor_lt.mpr hhi; omega
  have := hbound i; have := hbound j; rw [abs_le]; omega

private lemma ceil_eq_floor_add_one_of_irrational_mul {α : ℝ} (hα : Irrational α) {m : ℕ}
    (hm : 0 < m) : ⌈(m : ℝ) * α⌉ = ⌊(m : ℝ) * α⌋ + 1 := by
  have hne : ∀ z : ℤ, (m : ℝ) * α ≠ (z : ℝ) := fun z hz ↦ by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    exact hα ⟨(z : ℚ) / (m : ℚ), by push_cast; field_simp [hm0]; linarith⟩
  refine Int.ceil_eq_iff.mpr ⟨?_, ?_⟩
  · push_cast
    linarith [lt_of_le_of_ne (Int.floor_le ((m : ℝ) * α)) (Ne.symm (hne ⌊(m : ℝ) * α⌋))]
  · push_cast; linarith [Int.lt_floor_add_one ((m : ℝ) * α)]

/-- For any irrational slope `α`, the lower and upper Sturmian words coincide at every positive
index `n + 1` (and equal `characteristicSturmian α n`). -/
theorem lowerSturmian_succ_eq_upperSturmian_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    lowerSturmian α (n + 1) = upperSturmian α (n + 1) := by
  rw [lowerSturmian, upperSturmian,
    ceil_eq_floor_add_one_of_irrational_mul hα (Nat.succ_pos (n + 1)),
    ceil_eq_floor_add_one_of_irrational_mul hα (Nat.succ_pos n)]
  congr 1
  change (⌊((n + 1 + 1 : ℕ) : ℝ) * α⌋ > ⌊((n + 1 : ℕ) : ℝ) * α⌋) =
    (⌊((n + 1 + 1 : ℕ) : ℝ) * α⌋ + 1 > ⌊((n + 1 : ℕ) : ℝ) * α⌋ + 1)
  exact propext (by omega)

end SturmianWords

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- Concrete witness: `lowerChristoffel 1 1 = [false, true]`. -/
theorem lowerChristoffel_one_one : lowerChristoffel 1 1 = [false, true] := by decide

/-- Concrete witness: `lowerChristoffel 2 3 = [false, true, false, true, true]`. -/
theorem lowerChristoffel_two_three :
    lowerChristoffel 2 3 = [false, true, false, true, true] := by decide

/-- Concrete witness: `centralWord 2 3 = [true, false, true]`. -/
theorem centralWord_two_three : centralWord 2 3 = [true, false, true] := by decide

/-- Non-palindrome witness on `List Bool`. -/
theorem not_palindrome_false_true : ¬ Palindrome [false, true] := by
  rw [Palindrome.iff_reverse_eq]; decide

/-- Positive witness for `IsPrimitive`: `lowerChristoffel 2 3` is primitive. -/
theorem isPrimitive_lowerChristoffel_two_three : IsPrimitive (lowerChristoffel 2 3) :=
  isPrimitive_lowerChristoffel (by omega) (by omega) (by decide)

/-- Negative witness for `IsPrimitive`: `[false, true, false, true]` is not primitive. -/
theorem not_isPrimitive_false_true_false_true : ¬ IsPrimitive [false, true, false, true] :=
  fun h ↦ h.2 2 (by omega) (by decide) (by decide)

/-- Concrete irrational Sturmian witness at slope `α = √2 - 1 ∈ (0, 1)`. -/
theorem sturmian_sqrt_two_sub_one_witness :
    Irrational (Real.sqrt 2 - 1) ∧ 0 < Real.sqrt 2 - 1 ∧ Real.sqrt 2 - 1 < 1 ∧
      lowerSturmian (Real.sqrt 2 - 1) 0 = false ∧ upperSturmian (Real.sqrt 2 - 1) 0 = true ∧
      ∀ n, lowerSturmian (Real.sqrt 2 - 1) (n + 1) = upperSturmian (Real.sqrt 2 - 1) (n + 1) := by
  have hirr : Irrational (Real.sqrt 2 - 1) := by
    simpa [sub_eq_add_neg] using irrational_sqrt_two.sub_ratCast 1
  have hgt : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h0 : 0 < Real.sqrt 2 - 1 := by linarith
  have h1 : Real.sqrt 2 - 1 < 1 := by linarith
  exact ⟨hirr, h0, h1, lowerSturmian_zero h0.le h1, upperSturmian_zero h0 h1.le,
    lowerSturmian_succ_eq_upperSturmian_succ hirr⟩

end Witnesses

end List
