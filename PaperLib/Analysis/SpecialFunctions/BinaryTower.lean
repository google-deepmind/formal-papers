module

public import PaperLib.Computability.Primrec.KalmarElementary
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Base-2 Exponential Towers and Iterated Base-2 Logarithms

This module develops the real iterated base-`2` exponential `Real.iterExpTwo`, the `1`-indexed
binary exponential tower `Real.binaryTower` ($\mathrm{twr}_1(x) = x$,
$\mathrm{twr}_{i+1}(x) = 2^{\mathrm{twr}_i(x)}$ for $i \ge 1$), and the iterated base-`2`
logarithm `Real.iteratedLogTwo`, together with compatibility with `Nat.iterExpTwo`, monotonicity
and global growth bounds, power-absorption and scaling inequalities, left and right cancellation
across sharp domain thresholds, divergence to $+\infty$, and concrete positive and negative
witnesses.

## Main declarations

* `Real.iterExpTwo`, `Real.iterExpTwo_def`, `Real.iterExpTwo_zero`, `Real.iterExpTwo_succ`,
  `Real.iterExpTwo_one`, `Real.iterExpTwo_add`, `Real.iterExpTwo_succ_apply`,
  `Real.iterExpTwo_succ_zero`, `Real.iterExpTwo_natCast`: real iterated base-`2` exponential and
  compatibility with `Nat.iterExpTwo`.
* `Real.iterExpTwo_pos`, `Real.iterExpTwo_nonneg`, `Real.one_le_iterExpTwo`,
  `Real.two_le_iterExpTwo`, `Real.strictMono_iterExpTwo`, `Real.monotone_iterExpTwo`,
  `Real.lt_two_rpow_self`, `Real.iterExpTwo_lt_iterExpTwo_succ`, `Real.iterExpTwo_le_of_le`,
  `Real.iterExpTwo_lt_of_lt`, `Real.iterExpTwo_zero_lt_one`: positivity, monotonicity, and height
  growth bounds for `Real.iterExpTwo`.
* `Real.two_mul_le_iterExpTwo_add_one`, `Real.iterExpTwo_add_one_le`, `Real.nat_mul_le_pow_self`,
  `Real.pow_le_iterExpTwo_mul`, `Real.nat_mul_iterExpTwo_le_iterExpTwo_mul`,
  `Real.rpow_le_iterExpTwo_mul`, `Real.mul_iterExpTwo_le_iterExpTwo_mul`: power-absorption and
  multiplicative scaling inequalities.
* `Real.binaryTower`, `Real.binaryTower_def`, `Real.binaryTower_one`, `Real.binaryTower_two`,
  `Real.binaryTower_succ_of_one_le`, `Real.binaryTower_add_one_eq_iterExpTwo`,
  `Real.strictMono_binaryTower`, `Real.monotone_binaryTower`, `Real.binaryTower_pos`,
  `Real.one_le_binaryTower`: `1`-indexed binary exponential tower theory.
* `Real.iteratedLogTwo`, `Real.iteratedLogTwo_def`, `Real.iteratedLogTwo_zero`,
  `Real.iteratedLogTwo_succ`, `Real.iteratedLogTwo_one`, `Real.iteratedLogTwo_add`,
  `Real.iteratedLogTwo_iterExpTwo_of_le`, `Real.iteratedLogTwo_iterExpTwo`,
  `Real.iterExpTwo_sub_lt_iteratedLogTwo`, `Real.iterExpTwo_sub_le_iteratedLogTwo`,
  `Real.iteratedLogTwo_pos_of_iterExpTwo_lt`, `Real.iteratedLogTwo_pos`,
  `Real.one_le_iteratedLogTwo`, `Real.iterExpTwo_iteratedLogTwo_succ`,
  `Real.iterExpTwo_iteratedLogTwo_of_lt`, `Real.binaryTower_succ_iteratedLogTwo_eq`,
  `Real.strictMonoOn_iteratedLogTwo_succ`, `Real.strictMonoOn_iteratedLogTwo`,
  `Real.strictMonoOn_iteratedLogTwo_of_pos`, `Real.monotoneOn_iteratedLogTwo`,
  `Real.tendsto_iteratedLogTwo_atTop`: iterated base-`2` logarithm cancellation, monotonicity, and
  asymptotic divergence.
* `Real.iterExpTwo_two_two`, `Real.binaryTower_three_two`, `Real.iteratedLogTwo_two_sixteen`,
  `Real.iterExpTwo_two_iteratedLogTwo_two_one_ne`, `Real.not_pow_le_iterExpTwo_mul_zero`,
  `Real.not_two_mul_le_iterExpTwo_add_one_zero`, `Real.not_nat_mul_le_pow_self_three_halves`:
  concrete evaluations and hypothesis-sharpness witnesses.

## References

* Anurag Bishnoi, Gaurav Kucheriya, *Multicolor vector space Ramsey numbers over the binary
  field*, arXiv:2607.17263 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set

namespace Real

/-! ### Iterated base-2 exponentials -/

/-- The `d`-fold iterated real base-`2` exponential: `iterExpTwo 0 = id` and
`iterExpTwo (d + 1) = (fun y : ℝ ↦ (2 : ℝ) ^ y) ∘ iterExpTwo d`. -/
def iterExpTwo : ℕ → ℝ → ℝ
  | 0 => id
  | d + 1 => (fun y : ℝ ↦ (2 : ℝ) ^ y) ∘ iterExpTwo d

/-- Pointwise iteration formula `Real.iterExpTwo d x = (fun y : ℝ ↦ (2 : ℝ) ^ y)^[d] x`. -/
theorem iterExpTwo_def (d : ℕ) (x : ℝ) :
    iterExpTwo d x = (fun y : ℝ ↦ (2 : ℝ) ^ y)^[d] x := by
  induction d with
  | zero => rfl
  | succ d ih => simp [iterExpTwo, Function.iterate_succ_apply', ih]

/-- Base case `Real.iterExpTwo 0 x = x`. -/
@[simp, grind =]
theorem iterExpTwo_zero (x : ℝ) : iterExpTwo 0 x = x := rfl

/-- Recursive step `Real.iterExpTwo (d + 1) x = (2 : ℝ) ^ Real.iterExpTwo d x`. -/
@[simp, grind =]
theorem iterExpTwo_succ (d : ℕ) (x : ℝ) :
    iterExpTwo (d + 1) x = (2 : ℝ) ^ iterExpTwo d x := rfl

/-- Height-one base-`2` exponential `Real.iterExpTwo 1 x = (2 : ℝ) ^ x`. -/
theorem iterExpTwo_one (x : ℝ) : iterExpTwo 1 x = (2 : ℝ) ^ x := rfl

/-- Additive composition law:
`Real.iterExpTwo (a + b) x = Real.iterExpTwo a (Real.iterExpTwo b x)`. -/
theorem iterExpTwo_add (a b : ℕ) (x : ℝ) :
    iterExpTwo (a + b) x = iterExpTwo a (iterExpTwo b x) := by
  induction a with
  | zero => simp
  | succ a ih => simp [Nat.succ_add, ih]

/-- Right-side step identity `Real.iterExpTwo (d + 1) x = Real.iterExpTwo d ((2 : ℝ) ^ x)`. -/
theorem iterExpTwo_succ_apply (d : ℕ) (x : ℝ) :
    iterExpTwo (d + 1) x = iterExpTwo d ((2 : ℝ) ^ x) := by
  simpa [iterExpTwo_one] using iterExpTwo_add d 1 x

/-- Shift identity at zero: `Real.iterExpTwo (d + 1) 0 = Real.iterExpTwo d 1`. -/
theorem iterExpTwo_succ_zero (d : ℕ) : iterExpTwo (d + 1) 0 = iterExpTwo d 1 := by
  rw [iterExpTwo_succ_apply, rpow_zero]

/-- Compatibility with `Nat.iterExpTwo`: `(Nat.iterExpTwo d n : ℝ) = Real.iterExpTwo d n`. -/
theorem iterExpTwo_natCast (d n : ℕ) : (Nat.iterExpTwo d n : ℝ) = iterExpTwo d n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.iterExpTwo_succ, Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast, ih, iterExpTwo_succ]

/-- Positivity of `Real.iterExpTwo d x` whenever `1 ≤ d ∨ 0 < x`. -/
theorem iterExpTwo_pos {d : ℕ} {x : ℝ} (h : 1 ≤ d ∨ 0 < x) : 0 < iterExpTwo d x := by
  cases d with
  | zero =>
    rcases h with hd | hx
    · omega
    · exact hx
  | succ m => exact rpow_pos_of_pos zero_lt_two _

/-- Nonnegativity of `Real.iterExpTwo d x` whenever `0 ≤ x`. -/
theorem iterExpTwo_nonneg {d : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ iterExpTwo d x := by
  cases d with
  | zero => exact hx
  | succ m => exact (iterExpTwo_pos (Or.inl (by omega))).le

/-- Unit lower bound `1 ≤ Real.iterExpTwo d x` whenever `(1 ≤ d ∧ 0 ≤ x) ∨ 1 ≤ x`. -/
theorem one_le_iterExpTwo {d : ℕ} {x : ℝ} (h : 1 ≤ d ∧ 0 ≤ x ∨ 1 ≤ x) :
    1 ≤ iterExpTwo d x := by
  rcases h with ⟨hd, hx⟩ | hx
  · cases d with
    | zero => omega
    | succ m => exact one_le_rpow one_le_two (iterExpTwo_nonneg hx)
  · induction d with
    | zero => exact hx
    | succ d ih => exact one_le_rpow one_le_two (zero_le_one.trans ih)

/-- Lower bound `2 ≤ Real.iterExpTwo d x` whenever `1 ≤ d` and `1 ≤ x`. -/
theorem two_le_iterExpTwo {d : ℕ} {x : ℝ} (hd : 1 ≤ d) (hx : 1 ≤ x) :
    2 ≤ iterExpTwo d x := by
  cases d with
  | zero => omega
  | succ m =>
    have h1 : 1 ≤ iterExpTwo m x := one_le_iterExpTwo (Or.inr hx)
    simpa [iterExpTwo_succ] using rpow_le_rpow_of_exponent_le one_le_two h1

/-- Each `Real.iterExpTwo d` is strictly monotone on `ℝ`. -/
theorem strictMono_iterExpTwo (d : ℕ) : StrictMono (iterExpTwo d) := by
  induction d with
  | zero => exact strictMono_id
  | succ d ih => exact fun _ _ hab ↦ (rpow_lt_rpow_left_iff one_lt_two).mpr (ih hab)

/-- Each `Real.iterExpTwo d` is monotone on `ℝ`. -/
theorem monotone_iterExpTwo (d : ℕ) : Monotone (iterExpTwo d) :=
  (strictMono_iterExpTwo d).monotone

/-- Every real number is strictly smaller than its base-`2` exponential: `y < (2 : ℝ) ^ y`. -/
theorem lt_two_rpow_self (y : ℝ) : y < (2 : ℝ) ^ y := by
  rcases le_or_gt y 0 with hy | hy
  · exact hy.trans_lt (rpow_pos_of_pos zero_lt_two y)
  · rcases lt_or_ge y 2 with hy2 | hy2
    · rcases le_or_gt y 1 with hy1 | hy1
      · calc
          y ≤ 1 := hy1
          _ = (2 : ℝ) ^ (0 : ℝ) := (rpow_zero 2).symm
          _ < (2 : ℝ) ^ y := rpow_lt_rpow_of_exponent_lt one_lt_two hy
      · calc
          y < 2 := hy2
          _ = (2 : ℝ) ^ (1 : ℝ) := (rpow_one 2).symm
          _ < (2 : ℝ) ^ y := rpow_lt_rpow_of_exponent_lt one_lt_two hy1
    · set n : ℕ := ⌊y⌋₊
      have hn2 : 2 ≤ n := Nat.le_floor (by norm_cast)
      have hpow : ∀ m : ℕ, 2 ≤ m → m + 1 ≤ 2 ^ m := fun m hm ↦ by
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          rw [pow_succ']
          omega
      have hnat : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n : ℝ) := by
        have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
          Nat.cast_le.mpr (hpow n hn2)
        simpa [Nat.cast_add, Nat.cast_pow, rpow_natCast] using hcast
      calc
        y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
        _ ≤ (2 : ℝ) ^ (n : ℝ) := hnat
        _ ≤ (2 : ℝ) ^ y := rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hy.le)

/-- Strict growth in the height parameter: `Real.iterExpTwo d x < Real.iterExpTwo (d + 1) x` for
every `d : ℕ` and `x : ℝ`. -/
theorem iterExpTwo_lt_iterExpTwo_succ (d : ℕ) (x : ℝ) :
    iterExpTwo d x < iterExpTwo (d + 1) x :=
  lt_two_rpow_self (iterExpTwo d x)

/-- Monotonicity of `Real.iterExpTwo · x` with respect to the height parameter. -/
theorem iterExpTwo_le_of_le {i j : ℕ} (hij : i ≤ j) (x : ℝ) :
    iterExpTwo i x ≤ iterExpTwo j x := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (iterExpTwo_lt_iterExpTwo_succ _ x).le

/-- Strict monotonicity of `Real.iterExpTwo · x` with respect to strict inequalities of
heights. -/
theorem iterExpTwo_lt_of_lt {i j : ℕ} (hij : i < j) (x : ℝ) :
    iterExpTwo i x < iterExpTwo j x :=
  (iterExpTwo_lt_iterExpTwo_succ i x).trans_le (iterExpTwo_le_of_le hij x)

/-- Strict separation at zero and one: `Real.iterExpTwo d 0 < Real.iterExpTwo d 1`. -/
theorem iterExpTwo_zero_lt_one (d : ℕ) : iterExpTwo d 0 < iterExpTwo d 1 :=
  strictMono_iterExpTwo d zero_lt_one

/-! ### Power-absorption and scaling inequalities -/

/-- Doubling absorption for positive-height towers: for `1 ≤ d` and `0 ≤ x`,
`2 * Real.iterExpTwo d x ≤ Real.iterExpTwo d (x + 1)`. -/
theorem two_mul_le_iterExpTwo_add_one {d : ℕ} {x : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x) :
    2 * iterExpTwo d x ≤ iterExpTwo d (x + 1) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [iterExpTwo_one, iterExpTwo_one, rpow_add_one two_ne_zero x, mul_comm]
  | succ k hk ih =>
    have h1 : 1 ≤ iterExpTwo k x := one_le_iterExpTwo (Or.inl ⟨hk, hx⟩)
    have hstep : iterExpTwo k x + 1 ≤ iterExpTwo k (x + 1) := by linarith [ih]
    calc
      2 * iterExpTwo (k + 1) x = (2 : ℝ) ^ iterExpTwo k x * 2 := by
        rw [iterExpTwo_succ, mul_comm]
      _ = (2 : ℝ) ^ (iterExpTwo k x + 1) := (rpow_add_one two_ne_zero _).symm
      _ ≤ (2 : ℝ) ^ iterExpTwo k (x + 1) := rpow_le_rpow_of_exponent_le one_le_two hstep
      _ = iterExpTwo (k + 1) (x + 1) := rfl

/-- Unit increment absorption for positive-height towers: for `1 ≤ d` and `0 ≤ x`,
`Real.iterExpTwo d x + 1 ≤ Real.iterExpTwo d (x + 1)`. -/
theorem iterExpTwo_add_one_le {d : ℕ} {x : ℝ} (hd : 1 ≤ d) (hx : 0 ≤ x) :
    iterExpTwo d x + 1 ≤ iterExpTwo d (x + 1) := by
  have h1 : 1 ≤ iterExpTwo d x := one_le_iterExpTwo (Or.inl ⟨hd, hx⟩)
  linarith [two_mul_le_iterExpTwo_add_one hd hx]

/-- Polynomial dominance of natural scalar multiples: for `1 ≤ c : ℕ` and `2 ≤ y : ℝ`,
`(c : ℝ) * y ≤ y ^ c`. -/
theorem nat_mul_le_pow_self {c : ℕ} {y : ℝ} (hc : 1 ≤ c) (hy : 2 ≤ y) :
    (c : ℝ) * y ≤ y ^ c := by
  induction c, hc using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hy0 : 0 ≤ y := by linarith
    have h2pow : 2 * y ^ k ≤ y ^ (k + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hy (pow_nonneg hy0 k)
    have hcy : y ≤ (k : ℝ) * y := le_mul_of_one_le_left hy0 hk1
    calc
      ((k + 1 : ℕ) : ℝ) * y = (k : ℝ) * y + y := by push_cast; ring
      _ ≤ 2 * ((k : ℝ) * y) := by linarith
      _ ≤ 2 * y ^ k := by linarith
      _ ≤ y ^ (k + 1) := h2pow

/-- Natural power absorption for positive-height towers: for `1 ≤ d`, `1 ≤ c : ℕ`, and `1 ≤ x`,
`Real.iterExpTwo d x ^ c ≤ Real.iterExpTwo d ((c : ℝ) * x)`. -/
theorem pow_le_iterExpTwo_mul {d c : ℕ} {x : ℝ} (hd : 1 ≤ d) (hc : 1 ≤ c) (hx : 1 ≤ x) :
    iterExpTwo d x ^ c ≤ iterExpTwo d ((c : ℝ) * x) := by
  induction d, hd using Nat.le_induction with
  | base =>
    rw [iterExpTwo_one, iterExpTwo_one, ← rpow_natCast, ← rpow_mul zero_le_two, mul_comm x]
  | succ k hk ih =>
    have hy2 : 2 ≤ iterExpTwo k x := two_le_iterExpTwo hk hx
    have hmul : (c : ℝ) * iterExpTwo k x ≤ iterExpTwo k ((c : ℝ) * x) :=
      (nat_mul_le_pow_self hc hy2).trans ih
    calc
      iterExpTwo (k + 1) x ^ c = ((2 : ℝ) ^ iterExpTwo k x) ^ c := rfl
      _ = (2 : ℝ) ^ (iterExpTwo k x * (c : ℝ)) := by
        rw [← rpow_natCast, ← rpow_mul zero_le_two]
      _ = (2 : ℝ) ^ ((c : ℝ) * iterExpTwo k x) := by rw [mul_comm]
      _ ≤ (2 : ℝ) ^ iterExpTwo k ((c : ℝ) * x) :=
        rpow_le_rpow_of_exponent_le one_le_two hmul
      _ = iterExpTwo (k + 1) ((c : ℝ) * x) := rfl

/-- Natural scalar multiplication absorption: for `1 ≤ d`, `1 ≤ c : ℕ`, and `1 ≤ x`,
`(c : ℝ) * Real.iterExpTwo d x ≤ Real.iterExpTwo d ((c : ℝ) * x)`. -/
theorem nat_mul_iterExpTwo_le_iterExpTwo_mul {d c : ℕ} {x : ℝ} (hd : 1 ≤ d) (hc : 1 ≤ c)
    (hx : 1 ≤ x) : (c : ℝ) * iterExpTwo d x ≤ iterExpTwo d ((c : ℝ) * x) :=
  (nat_mul_le_pow_self hc (two_le_iterExpTwo hd hx)).trans (pow_le_iterExpTwo_mul hd hc hx)

/-- Real power absorption for positive-height towers: for `1 ≤ d`, `1 ≤ c : ℝ`, and `1 ≤ x`,
`Real.iterExpTwo d x ^ c ≤ Real.iterExpTwo d (2 * c * x)`. -/
theorem rpow_le_iterExpTwo_mul {d : ℕ} {c x : ℝ} (hd : 1 ≤ d) (hc : 1 ≤ c) (hx : 1 ≤ x) :
    iterExpTwo d x ^ c ≤ iterExpTwo d (2 * c * x) := by
  set k : ℕ := ⌊c⌋₊ + 1
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hck : c ≤ (k : ℝ) := by
    simpa [k, Nat.cast_add] using (Nat.lt_floor_add_one c).le
  have hk2c : (k : ℝ) ≤ 2 * c := by
    have hfl : (⌊c⌋₊ : ℝ) ≤ c := Nat.floor_le (by linarith)
    push_cast [k]
    linarith
  have h1y : 1 ≤ iterExpTwo d x := one_le_iterExpTwo (Or.inr hx)
  calc
    iterExpTwo d x ^ c ≤ iterExpTwo d x ^ (k : ℝ) :=
      rpow_le_rpow_of_exponent_le h1y hck
    _ = iterExpTwo d x ^ k := rpow_natCast _ _
    _ ≤ iterExpTwo d ((k : ℝ) * x) := pow_le_iterExpTwo_mul hd hk1 hx
    _ ≤ iterExpTwo d (2 * c * x) :=
      monotone_iterExpTwo d (mul_le_mul_of_nonneg_right hk2c (by linarith))

/-- Real scalar multiplication absorption: for `1 ≤ d`, `1 ≤ c : ℝ`, and `1 ≤ x`,
`c * Real.iterExpTwo d x ≤ Real.iterExpTwo d (2 * c * x)`. -/
theorem mul_iterExpTwo_le_iterExpTwo_mul {d : ℕ} {c x : ℝ} (hd : 1 ≤ d) (hc : 1 ≤ c)
    (hx : 1 ≤ x) : c * iterExpTwo d x ≤ iterExpTwo d (2 * c * x) := by
  set k : ℕ := ⌊c⌋₊ + 1
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hck : c ≤ (k : ℝ) := by
    simpa [k, Nat.cast_add] using (Nat.lt_floor_add_one c).le
  have hk2c : (k : ℝ) ≤ 2 * c := by
    have hfl : (⌊c⌋₊ : ℝ) ≤ c := Nat.floor_le (by linarith)
    push_cast [k]
    linarith
  have hy0 : 0 ≤ iterExpTwo d x := iterExpTwo_nonneg (by linarith)
  calc
    c * iterExpTwo d x ≤ (k : ℝ) * iterExpTwo d x :=
      mul_le_mul_of_nonneg_right hck hy0
    _ ≤ iterExpTwo d ((k : ℝ) * x) := nat_mul_iterExpTwo_le_iterExpTwo_mul hd hk1 hx
    _ ≤ iterExpTwo d (2 * c * x) :=
      monotone_iterExpTwo d (mul_le_mul_of_nonneg_right hk2c (by linarith))

/-! ### The 1-indexed binary exponential tower -/

/-- The `1`-indexed real binary exponential tower: `binaryTower 1 x = x` and
`binaryTower (i + 1) x = (2 : ℝ) ^ binaryTower i x` for `1 ≤ i` (extended to `i = 0` by
`binaryTower 0 x = x`). -/
def binaryTower (i : ℕ) (x : ℝ) : ℝ :=
  iterExpTwo (i - 1) x

/-- Definitional expansion of `Real.binaryTower`. -/
theorem binaryTower_def (i : ℕ) (x : ℝ) : binaryTower i x = iterExpTwo (i - 1) x := rfl

/-- Base case `Real.binaryTower 1 x = x`. -/
@[simp, grind =]
theorem binaryTower_one (x : ℝ) : binaryTower 1 x = x := rfl

/-- Height-two evaluation `Real.binaryTower 2 x = (2 : ℝ) ^ x`. -/
theorem binaryTower_two (x : ℝ) : binaryTower 2 x = (2 : ℝ) ^ x := rfl

/-- Successor recurrence for `1 ≤ i`:
`Real.binaryTower (i + 1) x = (2 : ℝ) ^ Real.binaryTower i x`. -/
theorem binaryTower_succ_of_one_le {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    binaryTower (i + 1) x = (2 : ℝ) ^ binaryTower i x := by
  have hsub : (i + 1) - 1 = (i - 1) + 1 := by omega
  rw [binaryTower_def, binaryTower_def, hsub, iterExpTwo_succ]

/-- Index shift identity `Real.binaryTower (i + 1) x = Real.iterExpTwo i x`. -/
theorem binaryTower_add_one_eq_iterExpTwo (i : ℕ) (x : ℝ) :
    binaryTower (i + 1) x = iterExpTwo i x := rfl

/-- Strict monotonicity of `Real.binaryTower i` for every `1 ≤ i`. -/
theorem strictMono_binaryTower {i : ℕ} (hi : 1 ≤ i) : StrictMono (binaryTower i) := by
  cases i with
  | zero => omega
  | succ m => exact strictMono_iterExpTwo m

/-- Monotonicity of `Real.binaryTower i` for every `i : ℕ`. -/
theorem monotone_binaryTower (i : ℕ) : Monotone (binaryTower i) :=
  (strictMono_iterExpTwo (i - 1)).monotone

/-- Positivity of `Real.binaryTower i x` whenever `2 ≤ i ∨ 0 < x`. -/
theorem binaryTower_pos {i : ℕ} {x : ℝ} (h : 2 ≤ i ∨ 0 < x) : 0 < binaryTower i x := by
  refine iterExpTwo_pos ?_
  rcases h with hi | hx
  · exact Or.inl (by omega)
  · exact Or.inr hx

/-- Unit lower bound `1 ≤ Real.binaryTower i x` whenever `1 ≤ x`. -/
theorem one_le_binaryTower {i : ℕ} {x : ℝ} (hx : 1 ≤ x) : 1 ≤ binaryTower i x :=
  one_le_iterExpTwo (Or.inr hx)

/-! ### Iterated base-2 logarithms -/

/-- The `j`-fold iterated real base-`2` logarithm: `iteratedLogTwo 0 = id` and
`iteratedLogTwo (j + 1) = Real.logb 2 ∘ iteratedLogTwo j`. -/
def iteratedLogTwo : ℕ → ℝ → ℝ
  | 0 => id
  | j + 1 => logb 2 ∘ iteratedLogTwo j

/-- Pointwise iteration formula `Real.iteratedLogTwo j x = (Real.logb 2)^[j] x`. -/
theorem iteratedLogTwo_def (j : ℕ) (x : ℝ) :
    iteratedLogTwo j x = (logb 2)^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih => simp [iteratedLogTwo, Function.iterate_succ_apply', ih]

/-- Base case `Real.iteratedLogTwo 0 x = x`. -/
@[simp, grind =]
theorem iteratedLogTwo_zero (x : ℝ) : iteratedLogTwo 0 x = x := rfl

/-- Recursive step `Real.iteratedLogTwo (j + 1) x = Real.logb 2 (Real.iteratedLogTwo j x)`. -/
@[simp, grind =]
theorem iteratedLogTwo_succ (j : ℕ) (x : ℝ) :
    iteratedLogTwo (j + 1) x = logb 2 (iteratedLogTwo j x) := rfl

/-- Order-one iterated base-`2` logarithm agrees with `Real.logb 2`. -/
theorem iteratedLogTwo_one (x : ℝ) : iteratedLogTwo 1 x = logb 2 x := rfl

private lemma iteratedLogTwo_one_eq : iteratedLogTwo 1 = logb 2 :=
  funext iteratedLogTwo_one

/-- Additive composition law:
`Real.iteratedLogTwo (i + j) x = Real.iteratedLogTwo i (Real.iteratedLogTwo j x)`. -/
theorem iteratedLogTwo_add (i j : ℕ) (x : ℝ) :
    iteratedLogTwo (i + j) x = iteratedLogTwo i (iteratedLogTwo j x) := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add, ih]

/-- Left cancellation: for `j ≤ k`,
`Real.iteratedLogTwo j (Real.iterExpTwo k x) = Real.iterExpTwo (k - j) x` for all `x : ℝ`. -/
theorem iteratedLogTwo_iterExpTwo_of_le {j k : ℕ} (hjk : j ≤ k) (x : ℝ) :
    iteratedLogTwo j (iterExpTwo k x) = iterExpTwo (k - j) x := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : j ≤ k := Nat.le_of_succ_le hjk
    have hk : k - j = (k - (j + 1)) + 1 := by omega
    rw [iteratedLogTwo_succ, ih hj, hk, iterExpTwo_succ, logb_rpow zero_lt_two (by norm_num)]

/-- Exact left cancellation `Real.iteratedLogTwo k (Real.iterExpTwo k x) = x`. -/
theorem iteratedLogTwo_iterExpTwo (k : ℕ) (x : ℝ) :
    iteratedLogTwo k (iterExpTwo k x) = x := by
  simpa using iteratedLogTwo_iterExpTwo_of_le (le_refl k) x

/-- Propagation of strict lower bounds under `Real.iteratedLogTwo`: if `i ≤ j` and
`Real.iterExpTwo j 0 < r`, then `Real.iterExpTwo (j - i) 0 < Real.iteratedLogTwo i r`. -/
theorem iterExpTwo_sub_lt_iteratedLogTwo {i j : ℕ} (hij : i ≤ j) {r : ℝ}
    (hr : iterExpTwo j 0 < r) : iterExpTwo (j - i) 0 < iteratedLogTwo i r := by
  induction i with
  | zero => simpa using hr
  | succ i ih =>
    have hpos : 0 < iterExpTwo (j - i) 0 := iterExpTwo_pos (Or.inl (by omega))
    have h1 : iterExpTwo (j - i) 0 < iteratedLogTwo i r := ih (Nat.le_of_succ_le hij)
    have hstep : j - i = (j - (i + 1)) + 1 := by omega
    rw [iteratedLogTwo_succ]
    calc
      iterExpTwo (j - (i + 1)) 0
          = logb 2 ((2 : ℝ) ^ iterExpTwo (j - (i + 1)) 0) :=
            (logb_rpow zero_lt_two (by norm_num)).symm
      _ = logb 2 (iterExpTwo (j - i) 0) := by rw [hstep, iterExpTwo_succ]
      _ < logb 2 (iteratedLogTwo i r) := logb_lt_logb one_lt_two hpos h1

/-- Propagation of weak lower bounds under `Real.iteratedLogTwo`: if `i ≤ j` and
`Real.iterExpTwo j 0 ≤ r`, then `Real.iterExpTwo (j - i) 0 ≤ Real.iteratedLogTwo i r`. -/
theorem iterExpTwo_sub_le_iteratedLogTwo {i j : ℕ} (hij : i ≤ j) {r : ℝ}
    (hr : iterExpTwo j 0 ≤ r) : iterExpTwo (j - i) 0 ≤ iteratedLogTwo i r := by
  induction i with
  | zero => simpa using hr
  | succ i ih =>
    have hpos : 0 < iterExpTwo (j - i) 0 := iterExpTwo_pos (Or.inl (by omega))
    have h1 : iterExpTwo (j - i) 0 ≤ iteratedLogTwo i r := ih (Nat.le_of_succ_le hij)
    have hstep : j - i = (j - (i + 1)) + 1 := by omega
    rw [iteratedLogTwo_succ]
    calc
      iterExpTwo (j - (i + 1)) 0
          = logb 2 ((2 : ℝ) ^ iterExpTwo (j - (i + 1)) 0) :=
            (logb_rpow zero_lt_two (by norm_num)).symm
      _ = logb 2 (iterExpTwo (j - i) 0) := by rw [hstep, iterExpTwo_succ]
      _ ≤ logb 2 (iteratedLogTwo i r) := logb_le_logb_of_le one_lt_two hpos h1

/-- Positivity of `Real.iteratedLogTwo j r` whenever `j ≤ k` and `Real.iterExpTwo k 0 < r`. -/
theorem iteratedLogTwo_pos_of_iterExpTwo_lt {j k : ℕ} (hjk : j ≤ k) {r : ℝ}
    (hr : iterExpTwo k 0 < r) : 0 < iteratedLogTwo j r := by
  have h := iterExpTwo_sub_lt_iteratedLogTwo hjk hr
  by_cases hkj : k = j
  · subst hkj; simpa using h
  · exact lt_trans (iterExpTwo_pos (Or.inl (by omega))) h

/-- Positivity `0 < Real.iteratedLogTwo j r` whenever `j ≤ k` and `Real.iterExpTwo k 1 ≤ r`. -/
theorem iteratedLogTwo_pos {j k : ℕ} (hjk : j ≤ k) {r : ℝ} (hr : iterExpTwo k 1 ≤ r) :
    0 < iteratedLogTwo j r :=
  iteratedLogTwo_pos_of_iterExpTwo_lt hjk ((iterExpTwo_zero_lt_one k).trans_le hr)

/-- Lower bound `1 ≤ Real.iteratedLogTwo j r` whenever `j ≤ k` and `Real.iterExpTwo k 1 ≤ r`. -/
theorem one_le_iteratedLogTwo {j k : ℕ} (hjk : j ≤ k) {r : ℝ} (hr : iterExpTwo k 1 ≤ r) :
    1 ≤ iteratedLogTwo j r := by
  have hr' : iterExpTwo (k + 1) 0 ≤ r := by rwa [iterExpTwo_succ_zero]
  have h := iterExpTwo_sub_le_iteratedLogTwo (by omega : j ≤ k + 1) hr'
  have hk : k + 1 - j = (k - j) + 1 := by omega
  rw [hk, iterExpTwo_succ_zero] at h
  exact (one_le_iterExpTwo (Or.inr le_rfl)).trans h

/-- Right cancellation: `Real.iterExpTwo (j + 1) (Real.iteratedLogTwo (j + 1) r) = r` whenever
`Real.iterExpTwo j 0 < r`. -/
theorem iterExpTwo_iteratedLogTwo_succ {j : ℕ} {r : ℝ} (hr : iterExpTwo j 0 < r) :
    iterExpTwo (j + 1) (iteratedLogTwo (j + 1) r) = r := by
  induction j with
  | zero => exact rpow_logb zero_lt_two (by norm_num) (by simpa using hr)
  | succ j ih =>
    have hpos : 0 < iteratedLogTwo (j + 1) r := iteratedLogTwo_pos_of_iterExpTwo_lt le_rfl hr
    rw [iteratedLogTwo_succ, iterExpTwo_succ_apply, rpow_logb zero_lt_two (by norm_num) hpos]
    exact ih ((iterExpTwo_lt_iterExpTwo_succ j 0).trans hr)

/-- Unified right cancellation: `Real.iterExpTwo j (Real.iteratedLogTwo j r) = r` whenever
`j = 0 ∨ Real.iterExpTwo (j - 1) 0 < r`. -/
theorem iterExpTwo_iteratedLogTwo_of_lt {j : ℕ} {r : ℝ}
    (hr : j = 0 ∨ iterExpTwo (j - 1) 0 < r) :
    iterExpTwo j (iteratedLogTwo j r) = r := by
  cases j with
  | zero => simp
  | succ m =>
    rcases hr with h0 | hr
    · omega
    · exact iterExpTwo_iteratedLogTwo_succ hr

/-- Binary-tower right cancellation:
`Real.binaryTower (i + 1) (Real.iteratedLogTwo i r) = r` whenever
`i = 0 ∨ Real.iterExpTwo (i - 1) 0 < r`. -/
theorem binaryTower_succ_iteratedLogTwo_eq {i : ℕ} {r : ℝ}
    (hr : i = 0 ∨ iterExpTwo (i - 1) 0 < r) :
    binaryTower (i + 1) (iteratedLogTwo i r) = r := by
  rw [binaryTower_add_one_eq_iterExpTwo]
  exact iterExpTwo_iteratedLogTwo_of_lt hr

/-- Strict monotonicity of `Real.iteratedLogTwo (j + 1)` on `(Real.iterExpTwo j 0, ∞)`. -/
theorem strictMonoOn_iteratedLogTwo_succ (j : ℕ) :
    StrictMonoOn (iteratedLogTwo (j + 1)) (Set.Ioi (iterExpTwo j 0)) := by
  induction j with
  | zero =>
    rw [iteratedLogTwo_one_eq]
    simpa using strictMonoOn_logb one_lt_two
  | succ j ih =>
    intro x hx y hy hxy
    have hx' : iterExpTwo j 0 < x := (iterExpTwo_lt_iterExpTwo_succ j 0).trans hx
    have hy' : iterExpTwo j 0 < y := (iterExpTwo_lt_iterExpTwo_succ j 0).trans hy
    have hpos : 0 < iteratedLogTwo (j + 1) x := iteratedLogTwo_pos_of_iterExpTwo_lt le_rfl hx
    exact logb_lt_logb one_lt_two hpos (ih hx' hy' hxy)

/-- Strict monotonicity of `Real.iteratedLogTwo j` on `(Real.iterExpTwo j 0, ∞)`. -/
theorem strictMonoOn_iteratedLogTwo (j : ℕ) :
    StrictMonoOn (iteratedLogTwo j) (Set.Ioi (iterExpTwo j 0)) := by
  cases j with
  | zero => exact fun _ _ _ _ hxy ↦ hxy
  | succ j =>
    exact (strictMonoOn_iteratedLogTwo_succ j).mono fun _ hx ↦
      (iterExpTwo_lt_iterExpTwo_succ j 0).trans hx

/-- Strict monotonicity of `Real.iteratedLogTwo j` on `(Real.iterExpTwo (j - 1) 0, ∞)` when
`1 ≤ j`. -/
theorem strictMonoOn_iteratedLogTwo_of_pos {j : ℕ} (hj : 1 ≤ j) :
    StrictMonoOn (iteratedLogTwo j) (Set.Ioi (iterExpTwo (j - 1) 0)) := by
  cases j with
  | zero => omega
  | succ m => exact strictMonoOn_iteratedLogTwo_succ m

/-- Monotonicity of `Real.iteratedLogTwo j` on `(Real.iterExpTwo j 0, ∞)`. -/
theorem monotoneOn_iteratedLogTwo (j : ℕ) :
    MonotoneOn (iteratedLogTwo j) (Set.Ioi (iterExpTwo j 0)) :=
  (strictMonoOn_iteratedLogTwo j).monotoneOn

/-- Divergence of `Real.iteratedLogTwo j` to `+∞` as `r → +∞`. -/
theorem tendsto_iteratedLogTwo_atTop (j : ℕ) : Tendsto (iteratedLogTwo j) atTop atTop := by
  induction j with
  | zero => exact tendsto_id
  | succ j ih => exact (tendsto_logb_atTop one_lt_two).comp ih

/-! ### Concrete evaluations and sharpness witnesses -/

/-- Concrete base-`2` tower evaluation: `Real.iterExpTwo 2 2 = 16`. -/
theorem iterExpTwo_two_two : iterExpTwo 2 2 = 16 := by
  norm_num [iterExpTwo_succ, iterExpTwo_zero]

/-- Concrete `1`-indexed binary tower evaluation: `Real.binaryTower 3 2 = 16`. -/
theorem binaryTower_three_two : binaryTower 3 2 = 16 := by
  rw [binaryTower_add_one_eq_iterExpTwo]
  exact iterExpTwo_two_two

/-- Concrete iterated base-`2` logarithm evaluation: `Real.iteratedLogTwo 2 16 = 2`. -/
theorem iteratedLogTwo_two_sixteen : iteratedLogTwo 2 16 = 2 := by
  rw [← iterExpTwo_two_two, iteratedLogTwo_iterExpTwo]

/-- Non-cancellation witness at the threshold `r = 1 = Real.iterExpTwo 1 0`:
`Real.iterExpTwo 2 (Real.iteratedLogTwo 2 1) ≠ 1`. -/
theorem iterExpTwo_two_iteratedLogTwo_two_one_ne :
    iterExpTwo 2 (iteratedLogTwo 2 1) ≠ 1 := by
  simp only [iteratedLogTwo_succ, iteratedLogTwo_zero, logb_one, logb_zero,
    iterExpTwo_succ, iterExpTwo_zero, rpow_zero, rpow_one]
  norm_num

/-- Sharpness witness showing `1 ≤ d` is necessary in `Real.pow_le_iterExpTwo_mul`: at
`d = 0`, `c = 3`, `x = 2`, `(Real.iterExpTwo 0 2) ^ 3 > Real.iterExpTwo 0 ((3 : ℝ) * 2)`. -/
theorem not_pow_le_iterExpTwo_mul_zero :
    ¬ (iterExpTwo 0 2 ^ 3 ≤ iterExpTwo 0 ((3 : ℕ) * 2)) := by
  norm_num [iterExpTwo_zero]

/-- Sharpness witness showing `1 ≤ d` is necessary in `Real.two_mul_le_iterExpTwo_add_one`:
at `d = 0`, `x = 2`, `2 * Real.iterExpTwo 0 2 > Real.iterExpTwo 0 (2 + 1)`. -/
theorem not_two_mul_le_iterExpTwo_add_one_zero :
    ¬ (2 * iterExpTwo 0 2 ≤ iterExpTwo 0 (2 + 1)) := by
  norm_num [iterExpTwo_zero]

/-- Sharpness witness showing `2 ≤ y` is necessary in `Real.nat_mul_le_pow_self`: at
`c = 2`, `y = 3 / 2`, `(2 : ℕ) * (3 / 2) > (3 / 2) ^ 2`. -/
theorem not_nat_mul_le_pow_self_three_halves :
    ¬ (((2 : ℕ) : ℝ) * (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2) := by
  norm_num

end Real
