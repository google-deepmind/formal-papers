module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Algebra.Polynomial.Div

/-!
# Negative-Base Radix Representations of Integers

For an integer radix $-b$ with $b \in \mathbb{N}$ and $b > 1$, every integer $z \in \mathbb{Z}$
admits a unique canonical expansion
$$z = \sum_{j = 0}^{\ell - 1} u_j (-b)^j$$
with $\ell \ge 1$, digits $u_j \in \{0, \dots, b - 1\}$, and $(\ell = 1 \lor u_{\ell - 1} \ne 0)$
(no leading zeros except for the single-digit representation $[0]$ of $0$). Positive integers are
precisely the nonzero integers of odd digit length, negative integers are precisely those of even
digit length, and each digit-length stratum forms a contiguous integer interval partitioned into
$b - 1$ contiguous sub-intervals by the leading digit.

## Main definitions

* `PaperLib.Int.negRadixDiv`, `PaperLib.Int.negRadixMod`: Euclidean quotient and remainder upon
  division by $-b$, satisfying
  $z = (-b) \cdot \mathrm{negRadixDiv}(b, z) + \mathrm{negRadixMod}(b, z)$ and
  $\mathrm{negRadixMod}(b, z) < b$ for $1 \le b$.
* `PaperLib.Int.negRadixDigitsAux`, `PaperLib.Int.negRadixDigits`: little-endian digit list of
  $z \in \mathbb{Z}$ in base $-b$, with `[0]` at $z = 0$ and nonzero leading digit for $z \ne 0$.
* `PaperLib.Int.negRadixPoly`: canonical digit polynomial
  $\sum_{j = 0}^{\ell - 1} u_j X^j \in \mathbb{Z}[X]$ evaluating to $z$ at $-b$.
* `PaperLib.Int.negRadixLen`, `PaperLib.Int.negRadixLead`: canonical base-$(-b)$ digit length and
  most significant digit of $z \in \mathbb{Z}$.

## Main results

* `PaperLib.Int.eq_neg_mul_negRadixDiv_add_negRadixMod`, `PaperLib.Int.negRadixMod_lt`,
  `PaperLib.Int.ofDigits_negRadixDigits`, `PaperLib.Int.negRadixDigits_unique`: existence and
  uniqueness of canonical base-$(-b)$ representations.
* `PaperLib.Int.negRadixLen_eq_two_mul_add_one_iff`, `PaperLib.Int.negRadixLen_eq_two_mul_iff`,
  `PaperLib.Int.odd_negRadixLen_iff`, `PaperLib.Int.even_negRadixLen_iff`,
  `PaperLib.Int.range_negRadixLen`, `PaperLib.Int.monotoneOn_negRadixLen`,
  `PaperLib.Int.antitoneOn_negRadixLen`: contiguous interval characterizations, sign--parity laws,
  surjectivity onto $\{1, 2, \dots\}$, and ray monotonicity.
* `PaperLib.Int.negRadixDigits_max_pos`, `PaperLib.Int.negRadixDigits_min_pos_succ`,
  `PaperLib.Int.negRadixDigits_min_neg`, `PaperLib.Int.negRadixDigits_max_neg`,
  `PaperLib.Int.negRadixLead_mono_of_pos`, `PaperLib.Int.negRadixLead_anti_of_neg`: explicit
  extremal expansions and fixed-length monotonicity of `PaperLib.Int.negRadixLead`.
* `PaperLib.Int.negRadixLen_add_le_or_eq_add_two`, `PaperLib.Int.negRadixLen_natCast_add_one`,
  `PaperLib.Int.negRadixLen_neg_natCast_add_one`, `PaperLib.Int.exists_negRadixLen_mul`: sharp
  addition, unit-step, and multiplication length laws.

## References

* Jean-Paul Allouche and Jeffrey Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  DOI:10.1017/cbo9780511546563.
* Imre Kátai and Béla Kovács, *Canonical number systems in imaginary quadratic fields*, Acta
  Mathematica Academiae Scientiarum Hungaricae 37 (1981), 159–164, DOI:10.1007/bf01904880.
* Horst Brunotte, *A remark on Penney's algorithm*, arXiv:2309.15481 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Int

/-! ### 1. Euclidean `(-b)`-Division and Termination Measure -/

/-- Euclidean quotient upon dividing `z : ℤ` by `-(b : ℤ)` with non-negative remainder in
`{0, ..., b - 1}`, defined by `-(z / (b : ℤ))`. -/
@[expose]
def negRadixDiv (b : ℕ) (z : ℤ) : ℤ := -(z / (b : ℤ))

/-- Definitional equality for `PaperLib.Int.negRadixDiv`. -/
theorem negRadixDiv_def (b : ℕ) (z : ℤ) : negRadixDiv b z = -(z / (b : ℤ)) := rfl

@[simp, grind =]
theorem negRadixDiv_zero (b : ℕ) : negRadixDiv b 0 = 0 := by simp [negRadixDiv]

@[simp, grind =]
theorem negRadixDiv_zero_left (z : ℤ) : negRadixDiv 0 z = 0 := by simp [negRadixDiv]

/-- Non-negative Euclidean remainder in `{0, ..., b - 1}` upon dividing `z : ℤ` by `-(b : ℤ)`,
defined by `(z % (b : ℤ)).toNat`. -/
@[expose]
def negRadixMod (b : ℕ) (z : ℤ) : ℕ := (z % (b : ℤ)).toNat

/-- Definitional equality for `PaperLib.Int.negRadixMod`. -/
theorem negRadixMod_def (b : ℕ) (z : ℤ) : negRadixMod b z = (z % (b : ℤ)).toNat := rfl

@[simp, grind =]
theorem negRadixMod_zero (b : ℕ) : negRadixMod b 0 = 0 := by simp [negRadixMod]

/-- Euclidean division identity in base `-b`: for every `b ≥ 1` and `z : ℤ`,
`z = (-(b : ℤ)) * negRadixDiv b z + negRadixMod b z`. -/
theorem eq_neg_mul_negRadixDiv_add_negRadixMod {b : ℕ} (hb : 1 ≤ b) (z : ℤ) :
    z = (-(b : ℤ)) * negRadixDiv b z + negRadixMod b z := by
  rw [negRadixDiv_def, negRadixMod_def,
    _root_.Int.toNat_of_nonneg (_root_.Int.emod_nonneg z (by omega))]
  linarith [_root_.Int.mul_ediv_add_emod z (b : ℤ)]

/-- Remainder bound for base-`(-b)` Euclidean division: for `b ≥ 1`, `negRadixMod b z < b`. -/
theorem negRadixMod_lt {b : ℕ} (hb : 1 ≤ b) (z : ℤ) : negRadixMod b z < b := by
  rw [negRadixMod_def]
  have := _root_.Int.emod_lt_of_pos z (show (0 : ℤ) < b by omega)
  have := _root_.Int.emod_nonneg z (show (b : ℤ) ≠ 0 by omega)
  omega

/-- Base-`(-b)` Euclidean remainder of `(-b) * q + r` for `r < b`. -/
@[grind =]
theorem negRadixMod_neg_mul_add {b r : ℕ} (hr : r < b) (q : ℤ) :
    negRadixMod b ((-(b : ℤ)) * q + r) = r := by
  rw [negRadixMod_def, show (-(b : ℤ)) * q + r = (r : ℤ) + (b : ℤ) * (-q) by ring,
    _root_.Int.add_mul_emod_self_left, _root_.Int.emod_eq_of_lt (by omega) (by omega),
    _root_.Int.toNat_natCast]

/-- Base-`(-b)` Euclidean quotient of `(-b) * q + r` for `r < b`. -/
@[grind =]
theorem negRadixDiv_neg_mul_add {b r : ℕ} (hr : r < b) (q : ℤ) :
    negRadixDiv b ((-(b : ℤ)) * q + r) = q := by
  rw [negRadixDiv_def, show (-(b : ℤ)) * q + r = (r : ℤ) + (b : ℤ) * (-q) by ring,
    _root_.Int.add_mul_ediv_left _ _ (by omega),
    _root_.Int.ediv_eq_zero_of_lt (by omega) (by omega)]
  omega

@[simp, grind =]
theorem negRadixMod_natCast_of_lt {b r : ℕ} (hr : r < b) : negRadixMod b r = r := by
  simpa using negRadixMod_neg_mul_add hr 0

@[simp, grind =]
theorem negRadixDiv_natCast_of_lt {b r : ℕ} (hr : r < b) : negRadixDiv b r = 0 := by
  simpa using negRadixDiv_neg_mul_add hr 0

/-- Strict decrease of the termination measure `2 * z.natAbs + (if z < 0 then 1 else 0)` under
`negRadixDiv b` whenever `1 < b` and `z ≠ 0`. -/
theorem negRadixDiv_measure_lt {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z ≠ 0) :
    2 * (negRadixDiv b z).natAbs + (if negRadixDiv b z < 0 then 1 else 0) <
      2 * z.natAbs + (if z < 0 then 1 else 0) := by
  rw [negRadixDiv_def]
  have hb_ediv : (b : ℤ) * (z / (b : ℤ)) + z % (b : ℤ) = z :=
    _root_.Int.mul_ediv_add_emod z (b : ℤ)
  have hmod_nonneg : 0 ≤ z % (b : ℤ) := _root_.Int.emod_nonneg z (by omega)
  have hmod_lt : z % (b : ℤ) < (b : ℤ) := _root_.Int.emod_lt_of_pos z (by omega)
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hq_neg : z / (b : ℤ) < 0 := by
      by_contra hge
      linarith [mul_nonneg (show (0 : ℤ) ≤ b by omega) (show 0 ≤ z / (b : ℤ) by omega)]
    have h_not_lt : ¬ -(z / (b : ℤ)) < 0 := by omega
    simp only [hneg, h_not_lt, ↓reduceIte]
    have hbound : -(z / (b : ℤ)) ≤ -z := by
      by_contra hgt
      linarith [mul_le_mul_of_nonneg_right (show -z + 1 ≤ -(z / (b : ℤ)) by omega)
        (show (0 : ℤ) ≤ b by omega),
        mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ b by omega) (show 0 ≤ -z by omega)]
    omega
  · have h_not_neg : ¬ z < 0 := by omega
    simp only [h_not_neg, ↓reduceIte]
    rcases eq_or_lt_of_le (_root_.Int.ediv_nonneg (a := z) (b := b) (by omega) (by omega)) with
      hq0 | hq_pos
    · rw [← hq0]
      simp only [neg_zero, lt_self_iff_false, ↓reduceIte, _root_.Int.natAbs_zero, mul_zero]
      omega
    · have hneg_q : -(z / (b : ℤ)) < 0 := by omega
      simp only [hneg_q, ↓reduceIte]
      have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ b by omega)
        (show 0 ≤ z / (b : ℤ) by omega)
      have := mul_le_mul_of_nonneg_left (show 1 ≤ z / (b : ℤ) by omega)
        (show (0 : ℤ) ≤ b by omega)
      omega

/-! ### 2. Canonical `(-b)`-Radix Digits, Polynomial, Length, and Leading Digit -/

/-- Auxiliary little-endian digit list of `z : ℤ` in base `-b` (empty when `z = 0` or `b ≤ 1`). -/
@[expose]
def negRadixDigitsAux (b : ℕ) (z : ℤ) : List ℕ :=
  if 1 < b then
    if z = 0 then [] else negRadixMod b z :: negRadixDigitsAux b (negRadixDiv b z)
  else []
termination_by 2 * z.natAbs + (if z < 0 then 1 else 0)
decreasing_by rename_i hb hz; exact negRadixDiv_measure_lt hb hz

/-- Definitional unfolding of `PaperLib.Int.negRadixDigitsAux`. -/
theorem negRadixDigitsAux_def (b : ℕ) (z : ℤ) :
    negRadixDigitsAux b z =
      if 1 < b then
        if z = 0 then [] else negRadixMod b z :: negRadixDigitsAux b (negRadixDiv b z)
      else [] := by rw [negRadixDigitsAux]

@[simp, grind =]
theorem negRadixDigitsAux_zero (b : ℕ) : negRadixDigitsAux b 0 = [] := by
  rw [negRadixDigitsAux_def]; simp

/-- When `b ≤ 1`, `negRadixDigitsAux b z` is empty. -/
theorem negRadixDigitsAux_of_le_one {b : ℕ} (hb : b ≤ 1) (z : ℤ) :
    negRadixDigitsAux b z = [] := by
  have hnb : ¬ 1 < b := by omega
  rw [negRadixDigitsAux_def]; simp [hnb]

/-- Recursive unfolding of `negRadixDigitsAux` for `1 < b` and `z ≠ 0`. -/
theorem negRadixDigitsAux_of_ne_zero {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z ≠ 0) :
    negRadixDigitsAux b z = negRadixMod b z :: negRadixDigitsAux b (negRadixDiv b z) := by
  rw [negRadixDigitsAux_def]; simp [hb, hz]

@[simp, grind =]
theorem negRadixDigitsAux_eq_nil_iff {b : ℕ} (hb : 1 < b) {z : ℤ} :
    negRadixDigitsAux b z = [] ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ negRadixDigitsAux_zero b⟩
  by_contra hz; rw [negRadixDigitsAux_of_ne_zero hb hz] at h; cases h

private theorem lt_of_mem_negRadixDigitsAux {b : ℕ} (hb : 1 < b) :
    ∀ (z : ℤ) {d : ℕ}, d ∈ negRadixDigitsAux b z → d < b := by
  intro z; induction z using negRadixDigitsAux.induct b with
  | case1 _ => simp
  | case2 z _ hz ih =>
    intro d hd; rw [negRadixDigitsAux_of_ne_zero hb hz] at hd
    rcases List.mem_cons.mp hd with rfl | hmem
    · exact negRadixMod_lt hb.le _
    · exact ih hmem
  | case3 _ hnb => exact (hnb hb).elim

private theorem getLast?_negRadixDigitsAux_ne_some_zero {b : ℕ} (hb : 1 < b) :
    ∀ {z : ℤ}, z ≠ 0 → (negRadixDigitsAux b z).getLast? ≠ some 0 := by
  intro z; induction z using negRadixDigitsAux.induct b with
  | case1 _ => intro hz; exact (hz rfl).elim
  | case2 z _ hz ih =>
    intro _; rw [negRadixDigitsAux_of_ne_zero hb hz]
    by_cases hdiv : negRadixDiv b z = 0
    · rw [hdiv, negRadixDigitsAux_zero, List.getLast?_singleton]
      intro hmod
      have heq := eq_neg_mul_negRadixDiv_add_negRadixMod hb.le z
      rw [hdiv, Option.some.inj hmod] at heq
      exact hz (by simpa using heq)
    · rw [List.getLast?_cons_of_ne_nil ((negRadixDigitsAux_eq_nil_iff hb).not.mpr hdiv)]
      exact ih hdiv
  | case3 _ hnb => exact (hnb hb).elim

private theorem ofDigits_negRadixDigitsAux {b : ℕ} (hb : 1 < b) :
    ∀ z : ℤ, Nat.ofDigits (-(b : ℤ)) (negRadixDigitsAux b z) = z := by
  intro z; induction z using negRadixDigitsAux.induct b with
  | case1 _ => rw [negRadixDigitsAux_zero]; rfl
  | case2 z _ hz ih =>
    rw [negRadixDigitsAux_of_ne_zero hb hz]
    change (negRadixMod b z : ℤ) + (-(b : ℤ)) *
      Nat.ofDigits (-(b : ℤ)) (negRadixDigitsAux b (negRadixDiv b z)) = z
    rw [ih]; linarith [eq_neg_mul_negRadixDiv_add_negRadixMod hb.le z]
  | case3 _ hnb => exact (hnb hb).elim

/-- Canonical little-endian digit list of `z : ℤ` in base `-b`: `[0]` when `z = 0`, and
`negRadixDigitsAux b z` when `z ≠ 0`. -/
@[expose]
def negRadixDigits (b : ℕ) (z : ℤ) : List ℕ :=
  if z = 0 then [0] else negRadixDigitsAux b z

/-- Definitional equality for `PaperLib.Int.negRadixDigits`. -/
theorem negRadixDigits_def (b : ℕ) (z : ℤ) :
    negRadixDigits b z = if z = 0 then [0] else negRadixDigitsAux b z := rfl

@[simp, grind =]
theorem negRadixDigits_zero (b : ℕ) : negRadixDigits b 0 = [0] := rfl

/-- For `z ≠ 0`, `negRadixDigits b z` coincides with `negRadixDigitsAux b z`. -/
theorem negRadixDigits_of_ne_zero (b : ℕ) {z : ℤ} (hz : z ≠ 0) :
    negRadixDigits b z = negRadixDigitsAux b z := by rw [negRadixDigits_def]; simp [hz]

/-- Recursive step of `negRadixDigits` when `negRadixDiv b z ≠ 0`. -/
theorem negRadixDigits_step {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : negRadixDiv b z ≠ 0) :
    negRadixDigits b z = negRadixMod b z :: negRadixDigits b (negRadixDiv b z) := by
  have hz0 : z ≠ 0 := by rintro rfl; exact hz (negRadixDiv_zero b)
  rw [negRadixDigits_of_ne_zero b hz0, negRadixDigitsAux_of_ne_zero hb hz0,
    negRadixDigits_of_ne_zero b hz]

/-- Single-digit canonical representation of `u < b` in base `-b` (`1 < b`). -/
@[simp, grind =]
theorem negRadixDigits_natCast_of_lt {b u : ℕ} (hb : 1 < b) (hu : u < b) :
    negRadixDigits b u = [u] := by
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hz : (u : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hu0
    rw [negRadixDigits_of_ne_zero b hz, negRadixDigitsAux_of_ne_zero hb hz,
      negRadixMod_natCast_of_lt hu, negRadixDiv_natCast_of_lt hu, negRadixDigitsAux_zero]

/-- For `1 < b`, `negRadixDigits b z` is never empty. -/
theorem negRadixDigits_ne_nil {b : ℕ} (hb : 1 < b) (z : ℤ) : negRadixDigits b z ≠ [] := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [negRadixDigits_of_ne_zero b hz]; exact (negRadixDigitsAux_eq_nil_iff hb).not.mpr hz

/-- For `1 < b` and all `z : ℤ`, `1 ≤ (negRadixDigits b z).length`. -/
theorem one_le_length_negRadixDigits {b : ℕ} (hb : 1 < b) (z : ℤ) :
    1 ≤ (negRadixDigits b z).length := List.length_pos_iff.mpr (negRadixDigits_ne_nil hb z)

/-- Every digit in `negRadixDigits b z` (`1 < b`) is strictly less than `b`. -/
theorem lt_of_mem_negRadixDigits {b : ℕ} (hb : 1 < b) {z : ℤ} {d : ℕ}
    (hd : d ∈ negRadixDigits b z) : d < b := by
  by_cases hz : z = 0
  · subst hz; simp only [negRadixDigits_zero, List.mem_singleton] at hd; omega
  · rw [negRadixDigits_of_ne_zero b hz] at hd; exact lt_of_mem_negRadixDigitsAux hb z hd

/-- Universal digit bound `∀ d ∈ negRadixDigits b z, d < b` for `1 < b`. -/
theorem forall_mem_negRadixDigits_lt {b : ℕ} (hb : 1 < b) (z : ℤ) :
    ∀ d ∈ negRadixDigits b z, d < b := fun _ hd ↦ lt_of_mem_negRadixDigits hb hd

/-- For `1 < b` and `z ≠ 0`, the last optional digit of `negRadixDigits b z` is not `some 0`. -/
theorem getLast?_negRadixDigits_ne_some_zero {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z ≠ 0) :
    (negRadixDigits b z).getLast? ≠ some 0 := by
  rw [negRadixDigits_of_ne_zero b hz]; exact getLast?_negRadixDigitsAux_ne_some_zero hb hz

/-- For `1 < b` and `z ≠ 0`, the leading digit `(negRadixDigits b z).getLast ...` is nonzero. -/
theorem getLast_negRadixDigits_ne_zero {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z ≠ 0)
    (hne : negRadixDigits b z ≠ [] := negRadixDigits_ne_nil hb z) :
    (negRadixDigits b z).getLast hne ≠ 0 := by
  intro h0; apply getLast?_negRadixDigits_ne_some_zero hb hz
  rw [List.getLast?_eq_some_getLast hne, h0]

/-- Evaluation of `negRadixDigits b z` via `Nat.ofDigits` at `-(b : ℤ)` recovers `z`. -/
@[simp, grind =]
theorem ofDigits_negRadixDigits {b : ℕ} (hb : 1 < b) (z : ℤ) :
    Nat.ofDigits (-(b : ℤ)) (negRadixDigits b z) = z := by
  by_cases hz : z = 0
  · subst hz; simp [Nat.ofDigits]
  · rw [negRadixDigits_of_ne_zero b hz]; exact ofDigits_negRadixDigitsAux hb z

private theorem ofDigits_eq_sum_getD {R : Type*} [CommSemiring R] (r : R) (L : List ℕ) :
    Nat.ofDigits r L = ∑ j ∈ Finset.range L.length, (L.getD j 0 : R) * r ^ j := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    change (d : R) + r * Nat.ofDigits r t = _
    rw [ih, Finset.mul_sum]
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, pow_succ']
    ring_nf

/-- Power-series evaluation identity: for `1 < b` and every `z : ℤ`, the sum
`∑ j ∈ Finset.range (negRadixDigits b z).length, ((negRadixDigits b z).getD j 0 : ℤ) * (-b) ^ j`
equals `z`. -/
theorem sum_negRadixDigits {b : ℕ} (hb : 1 < b) (z : ℤ) :
    ∑ j ∈ Finset.range (negRadixDigits b z).length,
      ((negRadixDigits b z).getD j 0 : ℤ) * (-(b : ℤ)) ^ j = z := by
  rw [← ofDigits_eq_sum_getD, ofDigits_negRadixDigits hb]

private theorem eq_zero_of_ofDigits_neg_eq_zero {b : ℕ} {L : List ℕ}
    (hbound : ∀ d ∈ L, d < b) (hval : Nat.ofDigits (-(b : ℤ)) L = 0) : ∀ d ∈ L, d = 0 := by
  induction L with
  | nil => intro _ hd; cases hd
  | cons d t ih =>
    have hd_lt : d < b := hbound d List.mem_cons_self
    change (d : ℤ) + (-(b : ℤ)) * Nat.ofDigits (-(b : ℤ)) t = 0 at hval
    have heq : (-(b : ℤ)) * Nat.ofDigits (-(b : ℤ)) t + d = 0 := by linarith
    have hd0 : d = 0 := by
      have hm := negRadixMod_neg_mul_add hd_lt (Nat.ofDigits (-(b : ℤ)) t)
      rw [heq, negRadixMod_zero] at hm; exact hm.symm
    have ht0 : Nat.ofDigits (-(b : ℤ)) t = 0 := by
      have hdv := negRadixDiv_neg_mul_add hd_lt (Nat.ofDigits (-(b : ℤ)) t)
      rw [heq, negRadixDiv_zero] at hdv; exact hdv.symm
    intro x hx; rcases List.mem_cons.mp hx with rfl | hxt
    · exact hd0
    · exact ih (fun y hy ↦ hbound y (List.mem_cons_of_mem d hy)) ht0 x hxt

private theorem eq_negRadixDigits_of_ofDigits {b : ℕ} (hb : 1 < b) {L : List ℕ} {z : ℤ}
    (hne : L ≠ []) (hbound : ∀ d ∈ L, d < b) (hlead : L.length = 1 ∨ L.getLast? ≠ some 0)
    (hval : Nat.ofDigits (-(b : ℤ)) L = z) : L = negRadixDigits b z := by
  induction L generalizing z with
  | nil => exact (hne rfl).elim
  | cons d t ih =>
    have hd_lt : d < b := hbound d List.mem_cons_self
    cases t with
    | nil =>
      change (d : ℤ) + (-(b : ℤ)) * 0 = z at hval
      obtain rfl : z = d := by linarith
      exact (negRadixDigits_natCast_of_lt hb hd_lt).symm
    | cons d' rest =>
      have ht_ne : d' :: rest ≠ [] := List.cons_ne_nil d' rest
      have ht_bound : ∀ x ∈ d' :: rest, x < b := fun x hx ↦ hbound x (List.mem_cons_of_mem d hx)
      have ht_last : (d' :: rest).getLast? ≠ some 0 := by
        rcases hlead with hlen | hlast
        · simp at hlen
        · rwa [List.getLast?_cons_of_ne_nil ht_ne] at hlast
      have hq_ne : Nat.ofDigits (-(b : ℤ)) (d' :: rest) ≠ 0 := fun hq0 ↦ ht_last <| by
        rw [List.getLast?_eq_some_getLast ht_ne,
          eq_zero_of_ofDigits_neg_eq_zero ht_bound hq0 _ (List.getLast_mem ht_ne)]
      change (d : ℤ) + (-(b : ℤ)) * Nat.ofDigits (-(b : ℤ)) (d' :: rest) = z at hval
      have hz_eq : z = (-(b : ℤ)) * Nat.ofDigits (-(b : ℤ)) (d' :: rest) + d := by linarith
      have hdiv : negRadixDiv b z = Nat.ofDigits (-(b : ℤ)) (d' :: rest) := by
        rw [hz_eq, negRadixDiv_neg_mul_add hd_lt]
      rw [negRadixDigits_step hb (hdiv ▸ hq_ne), hz_eq, negRadixMod_neg_mul_add hd_lt,
        negRadixDiv_neg_mul_add hd_lt, ← ih ht_ne ht_bound (Or.inr ht_last) rfl]

/-- List-level uniqueness of canonical base-`(-b)` expansions: if `1 ≤ ℓ`, `∀ j < ℓ, u j < b`,
`ℓ = 1 ∨ u (ℓ - 1) ≠ 0`, and `∑ j ∈ Finset.range ℓ, (u j : ℤ) * (-b) ^ j = z`, then
`(List.range ℓ).map u = negRadixDigits b z`. -/
theorem eq_negRadixDigits_of_sum_eq {b : ℕ} (hb : 1 < b) {ℓ : ℕ} {u : ℕ → ℕ} {z : ℤ}
    (hℓ : 1 ≤ ℓ) (hu : ∀ j < ℓ, u j < b) (hlead : ℓ = 1 ∨ u (ℓ - 1) ≠ 0)
    (hsum : ∑ j ∈ Finset.range ℓ, (u j : ℤ) * (-(b : ℤ)) ^ j = z) :
    (List.range ℓ).map u = negRadixDigits b z := by
  apply eq_negRadixDigits_of_ofDigits hb (by simp [Nat.ne_of_gt hℓ])
  · intro d hd; rcases List.mem_map.mp hd with ⟨j, hj, rfl⟩; exact hu j (List.mem_range.mp hj)
  · rcases hlead with rfl | hne
    · left; simp
    · right
      have hne_nil : (List.range ℓ).map u ≠ [] := by simp [Nat.ne_of_gt hℓ]
      rw [List.getLast?_eq_some_getLast hne_nil, ne_eq, Option.some.injEq, List.getLast_eq_getElem]
      simpa using hne
  · rw [ofDigits_eq_sum_getD, List.length_map, List.length_range, ← hsum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hidx : j < ((List.range ℓ).map u).length := by simp [Finset.mem_range.mp hj]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
      List.getElem_map, List.getElem_range]

/-- Uniqueness of canonical base-`(-b)` representations: if `1 ≤ ℓ`, `∀ j < ℓ, u j < b`,
`ℓ = 1 ∨ u (ℓ - 1) ≠ 0`, and `∑ j ∈ Finset.range ℓ, (u j : ℤ) * (-b) ^ j = z`, then
`ℓ = (negRadixDigits b z).length` and `∀ j < ℓ, u j = (negRadixDigits b z).getD j 0`. -/
theorem negRadixDigits_unique {b : ℕ} (hb : 1 < b) {ℓ : ℕ} {u : ℕ → ℕ} {z : ℤ}
    (hℓ : 1 ≤ ℓ) (hu : ∀ j < ℓ, u j < b) (hlead : ℓ = 1 ∨ u (ℓ - 1) ≠ 0)
    (hsum : ∑ j ∈ Finset.range ℓ, (u j : ℤ) * (-(b : ℤ)) ^ j = z) :
    ℓ = (negRadixDigits b z).length ∧ ∀ j < ℓ, u j = (negRadixDigits b z).getD j 0 := by
  have hlist := eq_negRadixDigits_of_sum_eq hb hℓ hu hlead hsum
  refine ⟨by rw [← hlist, List.length_map, List.length_range], fun j hj ↦ ?_⟩
  have hidx : j < ((List.range ℓ).map u).length := by simp [hj]
  rw [← hlist, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
    List.getElem_map, List.getElem_range]

/-- Canonical base-`(-b)` digit polynomial `∑ j ∈ Finset.range ℓ, C (u_j : ℤ) * X ^ j` in `ℤ[X]`. -/
@[expose]
noncomputable def negRadixPoly (b : ℕ) (z : ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (negRadixDigits b z).length,
    Polynomial.C ((negRadixDigits b z).getD j 0 : ℤ) * Polynomial.X ^ j

/-- Definitional equality for `PaperLib.Int.negRadixPoly`. -/
theorem negRadixPoly_def (b : ℕ) (z : ℤ) :
    negRadixPoly b z =
      ∑ j ∈ Finset.range (negRadixDigits b z).length,
        Polynomial.C ((negRadixDigits b z).getD j 0 : ℤ) * Polynomial.X ^ j := rfl

/-- At `z = 0`, `negRadixPoly b 0 = 0`. -/
@[simp, grind =]
theorem negRadixPoly_zero (b : ℕ) : negRadixPoly b 0 = 0 := by simp [negRadixPoly]

/-- Evaluating `negRadixPoly b z` at `-(b : ℤ)` recovers `z` (`1 < b`). -/
@[simp, grind =]
theorem eval_neg_negRadixPoly {b : ℕ} (hb : 1 < b) (z : ℤ) :
    (negRadixPoly b z).eval (-(b : ℤ)) = z := by
  rw [negRadixPoly_def, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact sum_negRadixDigits hb z

/-- In `ℤ[X]`, `X + C b` divides `negRadixPoly b z - C z` (`1 < b`). -/
theorem X_add_C_dvd_negRadixPoly_sub_C {b : ℕ} (hb : 1 < b) (z : ℤ) :
    Polynomial.X + Polynomial.C (b : ℤ) ∣ negRadixPoly b z - Polynomial.C z := by
  rw [show Polynomial.X + Polynomial.C (b : ℤ) = Polynomial.X - Polynomial.C (-(b : ℤ)) by
      rw [map_neg, sub_neg_eq_add],
    Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
    eval_neg_negRadixPoly hb, Polynomial.eval_C, sub_self]

/-- For `1 < b` and `z ≠ 0`, `(negRadixPoly b z).natDegree + 1 = (negRadixDigits b z).length`. -/
theorem natDegree_negRadixPoly_add_one {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z ≠ 0) :
    (negRadixPoly b z).natDegree + 1 = (negRadixDigits b z).length := by
  have hcoeff : ∀ k : ℕ, (negRadixPoly b z).coeff k =
      if k < (negRadixDigits b z).length then ((negRadixDigits b z).getD k 0 : ℤ) else 0 := by
    intro k; rw [negRadixPoly_def, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_range]
  have hlen : 1 ≤ (negRadixDigits b z).length := one_le_length_negRadixDigits hb z
  have hdeg : (negRadixPoly b z).natDegree = (negRadixDigits b z).length - 1 := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      have hnot : ¬ k < (negRadixDigits b z).length := by omega
      rw [hcoeff k]; simp [hnot]
    · have hlt : (negRadixDigits b z).length - 1 < (negRadixDigits b z).length := by omega
      have hne : negRadixDigits b z ≠ [] := negRadixDigits_ne_nil hb z
      rw [hcoeff]; simp only [hlt, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        ← List.getLast_eq_getElem hne]
      exact Nat.cast_ne_zero.mpr (getLast_negRadixDigits_ne_zero hb hz hne)
  omega

/-- Canonical base-`(-b)` digit length `(negRadixDigits b z).length` of `z : ℤ`. -/
@[expose]
def negRadixLen (b : ℕ) (z : ℤ) : ℕ := (negRadixDigits b z).length

/-- Definitional equality for `PaperLib.Int.negRadixLen`. -/
theorem negRadixLen_def (b : ℕ) (z : ℤ) : negRadixLen b z = (negRadixDigits b z).length := rfl

@[simp, grind =]
theorem negRadixLen_zero (b : ℕ) : negRadixLen b 0 = 1 := rfl

/-- For `1 < b` and all `z : ℤ`, `1 ≤ negRadixLen b z`. -/
theorem negRadixLen_pos {b : ℕ} (hb : 1 < b) (z : ℤ) : 1 ≤ negRadixLen b z :=
  one_le_length_negRadixDigits hb z

/-- Any natural number `u < b` (`1 < b`) has base-`(-b)` digit length `1`. -/
@[simp, grind =]
theorem negRadixLen_of_lt {b : ℕ} (hb : 1 < b) {u : ℕ} (hu : u < b) : negRadixLen b u = 1 := by
  rw [negRadixLen_def, negRadixDigits_natCast_of_lt hb hu, List.length_singleton]

/-- One-step recurrence for `negRadixLen` whenever `negRadixDiv b z ≠ 0`. -/
theorem negRadixLen_step {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : negRadixDiv b z ≠ 0) :
    negRadixLen b z = negRadixLen b (negRadixDiv b z) + 1 := by
  rw [negRadixLen_def, negRadixDigits_step hb hz, List.length_cons, ← negRadixLen_def]

/-- Most significant (leading) base-`(-b)` digit `(negRadixDigits b z).getLastD 0` of `z : ℤ`. -/
@[expose]
def negRadixLead (b : ℕ) (z : ℤ) : ℕ := (negRadixDigits b z).getLastD 0

/-- Definitional equality for `PaperLib.Int.negRadixLead`. -/
theorem negRadixLead_def (b : ℕ) (z : ℤ) : negRadixLead b z = (negRadixDigits b z).getLastD 0 :=
  rfl

@[simp, grind =]
theorem negRadixLead_zero (b : ℕ) : negRadixLead b 0 = 0 := rfl

/-- Expressing `negRadixLead b z` (`1 < b`) as the `(negRadixLen b z - 1)`-th entry of
`negRadixDigits b z`. -/
theorem negRadixLead_eq_getD {b : ℕ} (hb : 1 < b) (z : ℤ) :
    negRadixLead b z = (negRadixDigits b z).getD (negRadixLen b z - 1) 0 := by
  have hne : negRadixDigits b z ≠ [] := negRadixDigits_ne_nil hb z
  have hlt : (negRadixDigits b z).length - 1 < (negRadixDigits b z).length := by
    have := one_le_length_negRadixDigits hb z; omega
  rw [negRadixLead_def, negRadixLen_def, List.getLastD_eq_getLast?,
    List.getLast?_eq_some_getLast hne, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlt, Option.getD_some, Option.getD_some, List.getLast_eq_getElem hne]

/-- For `1 < b` and `z ≠ 0`, `1 ≤ negRadixLead b z`. -/
theorem one_le_negRadixLead {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z ≠ 0) :
    1 ≤ negRadixLead b z := by
  have hne : negRadixDigits b z ≠ [] := negRadixDigits_ne_nil hb z
  rw [negRadixLead_def, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne,
    Option.getD_some]
  exact Nat.one_le_iff_ne_zero.mpr (getLast_negRadixDigits_ne_zero hb hz hne)

/-- For `1 < b` and every `z : ℤ`, `negRadixLead b z < b`. -/
theorem negRadixLead_lt {b : ℕ} (hb : 1 < b) (z : ℤ) : negRadixLead b z < b := by
  have hne : negRadixDigits b z ≠ [] := negRadixDigits_ne_nil hb z
  rw [negRadixLead_def, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne,
    Option.getD_some]
  exact lt_of_mem_negRadixDigits hb (List.getLast_mem hne)

/-- For `u < b` (`1 < b`), `negRadixLead b u = u`. -/
@[simp, grind =]
theorem negRadixLead_of_lt {b u : ℕ} (hb : 1 < b) (hu : u < b) : negRadixLead b u = u := by
  rw [negRadixLead_def, negRadixDigits_natCast_of_lt hb hu]; rfl

/-- Invariance of `negRadixLead` under `negRadixDiv` when `negRadixDiv b z ≠ 0`. -/
theorem negRadixLead_step {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : negRadixDiv b z ≠ 0) :
    negRadixLead b z = negRadixLead b (negRadixDiv b z) := by
  have hne : negRadixDigits b (negRadixDiv b z) ≠ [] := negRadixDigits_ne_nil hb _
  rw [negRadixLead_def, negRadixDigits_step hb hz, List.getLastD_eq_getLast?,
    List.getLast?_cons_of_ne_nil hne, ← List.getLastD_eq_getLast?, ← negRadixLead_def]

/-! ### 3. Contiguous Interval Partition, Sign--Parity, and Monotonicity -/

private def posMaxAux (b k : ℕ) : ℕ := (b ^ (2 * k) - 1) / (b + 1)

private theorem neg_pow_two_mul (b k : ℕ) : (-(b : ℤ)) ^ (2 * k) = (b : ℤ) ^ (2 * k) := by
  rw [pow_mul, neg_sq, ← pow_mul]

private theorem neg_pow_two_mul_add_one (b k : ℕ) :
    (-(b : ℤ)) ^ (2 * k + 1) = -(b : ℤ) ^ (2 * k + 1) := by
  rw [pow_succ, neg_pow_two_mul]; ring

private theorem getD_negRadixDigits_lt {b : ℕ} (hb : 1 < b) {z : ℤ} {j : ℕ}
    (hj : j < negRadixLen b z) : (negRadixDigits b z).getD j 0 < b := by
  rw [negRadixLen_def] at hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact lt_of_mem_negRadixDigits hb (List.getElem_mem hj)

private theorem add_one_dvd_pow_two_mul_sub_one (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    b + 1 ∣ b ^ (2 * k) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : b ^ (2 * (k + 1)) - 1 = b ^ 2 * (b ^ (2 * k) - 1) + (b + 1) * (b - 1) := by
      zify [Nat.one_le_pow (2 * k) b hb, Nat.one_le_pow (2 * (k + 1)) b hb, hb]; ring
    rcases ih with ⟨m, hm⟩
    exact ⟨b ^ 2 * m + (b - 1), by rw [heq, hm]; ring⟩

private theorem mul_posMaxAux (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    ((b : ℤ) + 1) * (posMaxAux b k : ℤ) = (b : ℤ) ^ (2 * k) - 1 := by
  have hnat : (b + 1) * posMaxAux b k = b ^ (2 * k) - 1 :=
    Nat.mul_div_cancel' (add_one_dvd_pow_two_mul_sub_one b hb k)
  zify [Nat.one_le_pow (2 * k) b hb] at hnat; exact hnat

private theorem posMaxAux_zero (b : ℕ) : posMaxAux b 0 = 0 := by simp [posMaxAux]

private theorem posMaxAux_succ (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    (posMaxAux b (k + 1) : ℤ) = (posMaxAux b k : ℤ) + ((b : ℤ) - 1) * (b : ℤ) ^ (2 * k) := by
  apply mul_left_cancel₀ (a := (b : ℤ) + 1) (by omega)
  rw [mul_add, mul_posMaxAux b hb (k + 1), mul_posMaxAux b hb k]; ring

private theorem posMaxAux_strictMono {b : ℕ} (hb : 1 < b) : StrictMono (posMaxAux b) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have := posMaxAux_succ b hb.le k
  have : (0 : ℤ) < ((b : ℤ) - 1) * (b : ℤ) ^ (2 * k) := mul_pos (by omega) (pow_pos (by omega) _)
  omega

private theorem pow_two_mul_add_div_eq (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    (b ^ (2 * k) + b) / (b + 1) = posMaxAux b k + 1 := by
  have hnat : b ^ (2 * k) + b = (b + 1) * (posMaxAux b k + 1) := by
    zify; linarith [mul_posMaxAux b hb k]
  rw [hnat, Nat.mul_div_right _ (by omega)]

private theorem mul_pow_two_mul_add_one_add_one_div_eq (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    b * (b ^ (2 * k + 1) + 1) / (b + 1) = posMaxAux b (k + 1) + 1 := by
  have hnat : b * (b ^ (2 * k + 1) + 1) = (b + 1) * (posMaxAux b (k + 1) + 1) := by
    zify; have : (b : ℤ) * ((b : ℤ) ^ (2 * k + 1) + 1) = (b : ℤ) ^ (2 * (k + 1)) + b := by ring
    linarith [mul_posMaxAux b hb (k + 1)]
  rw [hnat, Nat.mul_div_right _ (by omega)]

private theorem pow_two_mul_add_one_add_one_div_eq (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    (b ^ (2 * k + 1) + 1) / (b + 1) = b * posMaxAux b k + 1 := by
  have hnat : b ^ (2 * k + 1) + 1 = (b + 1) * (b * posMaxAux b k + 1) := by
    zify; nlinarith [mul_posMaxAux b hb k, show (b : ℤ) ^ (2 * k + 1) = b * (b : ℤ) ^ (2 * k)
      from pow_succ' _ _]
  rw [hnat, Nat.mul_div_right _ (by omega)]

private theorem mul_pow_two_mul_sub_one_div_eq (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    b * (b ^ (2 * k) - 1) / (b + 1) = b * posMaxAux b k := by
  rw [Nat.mul_div_assoc _ (add_one_dvd_pow_two_mul_sub_one b hb k), posMaxAux]

private theorem sum_range_two_mul_bounds {b : ℕ} (hb : 1 < b) (k : ℕ) {u : ℕ → ℕ}
    (hu : ∀ j < 2 * k, u j < b) :
    -(b : ℤ) * posMaxAux b k ≤ ∑ j ∈ Finset.range (2 * k), (u j : ℤ) * (-(b : ℤ)) ^ j ∧
      ∑ j ∈ Finset.range (2 * k), (u j : ℤ) * (-(b : ℤ)) ^ j ≤ posMaxAux b k := by
  induction k with
  | zero => simp [posMaxAux_zero]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      neg_pow_two_mul, neg_pow_two_mul_add_one]
    obtain ⟨ihL, ihU⟩ := ih (fun j hj ↦ hu j (by omega))
    have hp1 : (0 : ℤ) ≤ (b : ℤ) ^ (2 * k) := pow_nonneg (by omega) _
    have hp2 : (0 : ℤ) ≤ (b : ℤ) ^ (2 * k + 1) := pow_nonneg (by omega) _
    have := mul_nonneg (Nat.cast_nonneg (u (2 * k))) hp1
    have := mul_le_mul_of_nonneg_right
      (show (u (2 * k) : ℤ) ≤ b - 1 by have := hu (2 * k) (by omega); omega) hp1
    have := mul_nonneg (Nat.cast_nonneg (u (2 * k + 1))) hp2
    have := mul_le_mul_of_nonneg_right
      (show (u (2 * k + 1) : ℤ) ≤ b - 1 by have := hu (2 * k + 1) (by omega); omega) hp2
    constructor <;> nlinarith [posMaxAux_succ b hb.le k, pow_succ' (b : ℤ) (2 * k)]

private theorem sum_range_two_mul_even_digit (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k),
      ((if Even j then b - 1 else 0 : ℕ) : ℤ) * (-(b : ℤ)) ^ j = posMaxAux b k := by
  induction k with
  | zero => simp [posMaxAux_zero]
  | succ k ih =>
    have he0 : Even (2 * k) := ⟨k, by omega⟩
    have he1 : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, posMaxAux_succ b hb k]
    simp only [he0, he1, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, neg_pow_two_mul,
      Nat.cast_sub hb, Nat.cast_one]

private theorem sum_range_two_mul_odd_digit (b : ℕ) (hb : 1 ≤ b) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k),
      ((if Odd j then b - 1 else 0 : ℕ) : ℤ) * (-(b : ℤ)) ^ j = -(b : ℤ) * posMaxAux b k := by
  induction k with
  | zero => simp [posMaxAux_zero]
  | succ k ih =>
    have ho0 : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
    have ho1 : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, posMaxAux_succ b hb k, neg_pow_two_mul_add_one, pow_succ']
    simp only [ho0, ho1, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero, Nat.cast_sub hb,
      Nat.cast_one]
    ring

private theorem odd_len_lead_bounds {b : ℕ} (hb : 1 < b) {z : ℤ} {k : ℕ}
    (hlen : negRadixLen b z = 2 * k + 1) :
    (negRadixLead b z : ℤ) * (b : ℤ) ^ (2 * k) - (b : ℤ) * posMaxAux b k ≤ z ∧
      z ≤ (negRadixLead b z : ℤ) * (b : ℤ) ^ (2 * k) + posMaxAux b k := by
  have hsum := sum_negRadixDigits hb z
  rw [← negRadixLen_def, hlen, Finset.sum_range_succ, neg_pow_two_mul,
    show (negRadixDigits b z).getD (2 * k) 0 = negRadixLead b z by
      rw [negRadixLead_eq_getD hb z, hlen]; rfl] at hsum
  have hbd := sum_range_two_mul_bounds hb k (u := fun j ↦ (negRadixDigits b z).getD j 0)
    fun j hj ↦ getD_negRadixDigits_lt hb (by omega)
  constructor <;> linarith

private theorem even_len_lead_bounds {b : ℕ} (hb : 1 < b) {z : ℤ} {k : ℕ}
    (hlen : negRadixLen b z = 2 * k + 2) :
    -(negRadixLead b z : ℤ) * (b : ℤ) ^ (2 * k + 1) - (b : ℤ) * posMaxAux b k ≤ z ∧
      z ≤ -(negRadixLead b z : ℤ) * (b : ℤ) ^ (2 * k + 1) + posMaxAux b (k + 1) := by
  have hsum := sum_negRadixDigits hb z
  rw [← negRadixLen_def, hlen, show 2 * k + 2 = 2 * k + 1 + 1 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, neg_pow_two_mul, neg_pow_two_mul_add_one,
    show (negRadixDigits b z).getD (2 * k + 1) 0 = negRadixLead b z by
      rw [negRadixLead_eq_getD hb z, hlen]; rfl] at hsum
  have hu2k_lt : (negRadixDigits b z).getD (2 * k) 0 < b := getD_negRadixDigits_lt hb (by omega)
  have hp : (0 : ℤ) ≤ (b : ℤ) ^ (2 * k) := pow_nonneg (by omega) _
  have := mul_nonneg (Nat.cast_nonneg ((negRadixDigits b z).getD (2 * k) 0)) hp
  have := mul_le_mul_of_nonneg_right
    (show (((negRadixDigits b z).getD (2 * k) 0 : ℕ) : ℤ) ≤ b - 1 by omega) hp
  have hbd := sum_range_two_mul_bounds hb k (u := fun j ↦ (negRadixDigits b z).getD j 0)
    fun j hj ↦ getD_negRadixDigits_lt hb (by omega)
  constructor <;> linarith [posMaxAux_succ b hb.le k]

private theorem odd_len_bounds {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z ≠ 0) {k : ℕ}
    (hlen : negRadixLen b z = 2 * k + 1) :
    (posMaxAux b k : ℤ) + 1 ≤ z ∧ z ≤ posMaxAux b (k + 1) := by
  obtain ⟨hL, hU⟩ := odd_len_lead_bounds hb hlen
  have hc1 := one_le_negRadixLead hb hz
  have hcb := negRadixLead_lt hb z
  have hp := pow_nonneg (show (0 : ℤ) ≤ b by omega) (2 * k)
  have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ negRadixLead b z by omega) hp
  have := mul_le_mul_of_nonneg_right (show (negRadixLead b z : ℤ) ≤ b - 1 by omega) hp
  constructor <;> linarith [mul_posMaxAux b hb.le k, posMaxAux_succ b hb.le k]

private theorem even_len_bounds {b : ℕ} (hb : 1 < b) {z : ℤ} {k : ℕ}
    (hlen : negRadixLen b z = 2 * k + 2) :
    -(b : ℤ) * posMaxAux b (k + 1) ≤ z ∧ z ≤ -((b : ℤ) * posMaxAux b k + 1) := by
  have hz : z ≠ 0 := by rintro rfl; rw [negRadixLen_zero] at hlen; omega
  obtain ⟨hL, hU⟩ := even_len_lead_bounds hb hlen
  have hc1 := one_le_negRadixLead hb hz
  have hcb := negRadixLead_lt hb z
  have hp := pow_nonneg (show (0 : ℤ) ≤ b by omega) (2 * k + 1)
  have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ negRadixLead b z by omega) hp
  have := mul_le_mul_of_nonneg_right (show (negRadixLead b z : ℤ) ≤ b - 1 by omega) hp
  constructor <;> nlinarith [mul_posMaxAux b hb.le k, posMaxAux_succ b hb.le k,
    pow_succ' (b : ℤ) (2 * k)]

/-- Contiguous interval characterization of odd base-`(-b)` digit lengths: for `1 < b`, `z ≠ 0`,
and `k : ℕ`, `negRadixLen b z = 2 * k + 1` if and only if
`((b ^ (2 * k) + b) / (b + 1) : ℕ) ≤ z ≤ ((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ)`. -/
theorem negRadixLen_eq_two_mul_add_one_iff {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z ≠ 0) (k : ℕ) :
    negRadixLen b z = 2 * k + 1 ↔
      (((b ^ (2 * k) + b) / (b + 1) : ℕ) : ℤ) ≤ z ∧
        z ≤ (((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ) : ℤ) := by
  rw [pow_two_mul_add_div_eq b hb.le k, Nat.cast_add, Nat.cast_one]
  change negRadixLen b z = 2 * k + 1 ↔ (posMaxAux b k : ℤ) + 1 ≤ z ∧ z ≤ posMaxAux b (k + 1)
  refine ⟨odd_len_bounds hb hz, fun ⟨hL, hU⟩ ↦ ?_⟩
  rcases Nat.even_or_odd' (negRadixLen b z) with ⟨m, hm | hm⟩
  · rcases m with _ | m
    · have := negRadixLen_pos hb z; omega
    · obtain ⟨_, hneg⟩ := even_len_bounds hb (z := z) (k := m) (by omega)
      have : 0 ≤ (b : ℤ) * posMaxAux b m := mul_nonneg (by omega) (by omega); omega
  · obtain ⟨hmL, hmU⟩ := odd_len_bounds hb hz hm
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · have := (posMaxAux_strictMono hb).monotone (show m + 1 ≤ k by omega); omega
    · exact hm
    · have := (posMaxAux_strictMono hb).monotone (show k + 1 ≤ m by omega); omega

/-- Positive-integer specialization of `negRadixLen_eq_two_mul_add_one_iff` (`1 < b`, `0 < z`). -/
theorem negRadixLen_eq_two_mul_add_one_iff_of_pos {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : 0 < z)
    (k : ℕ) :
    negRadixLen b z = 2 * k + 1 ↔
      (((b ^ (2 * k) + b) / (b + 1) : ℕ) : ℤ) ≤ z ∧
        z ≤ (((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ) : ℤ) :=
  negRadixLen_eq_two_mul_add_one_iff hb (ne_of_gt hz) k

/-- Contiguous interval characterization of even base-`(-b)` digit lengths (`1 < b`, `1 ≤ k`):
`negRadixLen b z = 2 * k` iff
`-((b * (b ^ (2 * k) - 1) / (b + 1) : ℕ) : ℤ) ≤ z` and
`z ≤ -(((b ^ (2 * k - 1) + 1) / (b + 1) : ℕ) : ℤ)`. -/
theorem negRadixLen_eq_two_mul_iff {b k : ℕ} (hb : 1 < b) (hk : 1 ≤ k) (z : ℤ) :
    negRadixLen b z = 2 * k ↔
      -(((b * (b ^ (2 * k) - 1) / (b + 1)) : ℕ) : ℤ) ≤ z ∧
        z ≤ -((((b ^ (2 * k - 1) + 1) / (b + 1)) : ℕ) : ℤ) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega,
    mul_pow_two_mul_sub_one_div_eq b hb.le (k' + 1),
    pow_two_mul_add_one_add_one_div_eq b hb.le k', show 2 * (k' + 1) = 2 * k' + 2 by omega]
  push_cast
  refine ⟨fun hlen ↦ ?_, fun ⟨hL, hU⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := even_len_bounds hb hlen; exact ⟨by linarith, by linarith⟩
  · have hnn : 0 ≤ (b : ℤ) * posMaxAux b k' := mul_nonneg (by omega) (by omega)
    rcases Nat.even_or_odd' (negRadixLen b z) with ⟨m, hm | hm⟩
    · rcases m with _ | m
      · have := negRadixLen_pos hb z; omega
      · obtain ⟨hmL, hmU⟩ := even_len_bounds hb (z := z) (k := m) (by omega)
        rcases lt_trichotomy m k' with hlt | rfl | hgt
        · have := (posMaxAux_strictMono hb).monotone (show m + 1 ≤ k' by omega); nlinarith
        · omega
        · have := (posMaxAux_strictMono hb).monotone (show k' + 1 ≤ m by omega); nlinarith
    · obtain ⟨hmL, _⟩ := odd_len_bounds hb (by omega) hm; omega

/-- Parity characterization of odd base-`(-b)` digit length (`1 < b`):
`Odd (negRadixLen b z) ↔ 0 ≤ z`. -/
@[simp, grind =]
theorem odd_negRadixLen_iff {b : ℕ} (hb : 1 < b) {z : ℤ} :
    Odd (negRadixLen b z) ↔ 0 ≤ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · refine ⟨fun ⟨k, hk⟩ ↦ by obtain ⟨hL, _⟩ := odd_len_bounds hb hz hk; omega, fun hnonneg ↦ ?_⟩
    by_contra hnot
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot
    rcases m with _ | m
    · have := negRadixLen_pos hb z; omega
    · obtain ⟨_, hU⟩ := even_len_bounds hb (z := z) (k := m) (by omega)
      have : 0 ≤ (b : ℤ) * posMaxAux b m := mul_nonneg (by omega) (by omega); omega

/-- Parity characterization of even base-`(-b)` digit length (`1 < b`):
`Even (negRadixLen b z) ↔ z < 0`. -/
@[simp, grind =]
theorem even_negRadixLen_iff {b : ℕ} (hb : 1 < b) {z : ℤ} :
    Even (negRadixLen b z) ↔ z < 0 := by
  rw [← Nat.not_odd_iff_even, odd_negRadixLen_iff hb, not_le]

/-- Every positive integer `n ≥ 1` has odd base-`(-b)` digit length (`1 < b`). -/
theorem odd_negRadixLen_natCast {b n : ℕ} (hb : 1 < b) (hn : 1 ≤ n) :
    Odd (negRadixLen b n) := by rw [odd_negRadixLen_iff hb]; omega

/-- Every negative integer `-n` (`n ≥ 1`) has even base-`(-b)` digit length (`1 < b`). -/
theorem even_negRadixLen_neg_natCast {b n : ℕ} (hb : 1 < b) (hn : 1 ≤ n) :
    Even (negRadixLen b (-(n : ℤ))) := by rw [even_negRadixLen_iff hb]; omega

/-- Monotonicity of `negRadixLen b` on the non-negative integers `{z : ℤ | 0 ≤ z}` (`1 < b`). -/
theorem monotoneOn_negRadixLen {b : ℕ} (hb : 1 < b) :
    MonotoneOn (negRadixLen b) {z : ℤ | 0 ≤ z} := by
  intro z₁ hz₁ z₂ hz₂ hle
  rcases eq_or_ne z₁ 0 with rfl | hz₁0
  · exact negRadixLen_pos hb z₂
  · obtain ⟨k₁, hk₁⟩ := (odd_negRadixLen_iff hb).mpr hz₁
    obtain ⟨k₂, hk₂⟩ := (odd_negRadixLen_iff hb).mpr hz₂
    obtain ⟨hL₁, _⟩ := odd_len_bounds hb hz₁0 hk₁
    obtain ⟨_, hU₂⟩ := odd_len_bounds hb (by omega) hk₂
    by_contra hgt
    have := (posMaxAux_strictMono hb).monotone (show k₂ + 1 ≤ k₁ by omega)
    omega

/-- Antitonicity of `negRadixLen b` on the negative integers `{z : ℤ | z < 0}` (`1 < b`). -/
theorem antitoneOn_negRadixLen {b : ℕ} (hb : 1 < b) :
    AntitoneOn (negRadixLen b) {z : ℤ | z < 0} := by
  intro z₁ hz₁ z₂ hz₂ hle
  obtain ⟨_ | k₁, hm₁⟩ := (even_negRadixLen_iff hb).mpr hz₁
  · have := negRadixLen_pos hb z₁; omega
  · obtain ⟨_ | k₂, hm₂⟩ := (even_negRadixLen_iff hb).mpr hz₂
    · have := negRadixLen_pos hb z₂; omega
    · obtain ⟨hL₁, _⟩ := even_len_bounds hb (z := z₁) (k := k₁) (by omega)
      obtain ⟨_, hU₂⟩ := even_len_bounds hb (z := z₂) (k := k₂) (by omega)
      by_contra hgt
      have := (posMaxAux_strictMono hb).monotone (show k₁ + 1 ≤ k₂ by omega)
      nlinarith

/-! ### 4. Exact Extremal Integers, Explicit Digit Lists, Surjectivity, and `negRadixLead` -/

/-- Explicit canonical base-`(-b)` digits of the largest integer `(b ^ (2 * (k + 1)) - 1) / (b + 1)`
of odd digit length `2 * k + 1` (`1 < b`). -/
theorem negRadixDigits_max_pos {b : ℕ} (hb : 1 < b) (k : ℕ) :
    negRadixDigits b (((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ) : ℤ) =
      (List.range (2 * k + 1)).map (fun j ↦ if Even j then b - 1 else 0) := by
  symm
  apply eq_negRadixDigits_of_sum_eq hb (by omega) (fun _ _ ↦ by split_ifs <;> omega)
  · right; have he : Even (2 * k) := ⟨k, by omega⟩; simp [he]; omega
  · rw [Finset.sum_range_succ, sum_range_two_mul_even_digit b hb.le k]
    have he : Even (2 * k) := ⟨k, by omega⟩
    simp only [he, ↓reduceIte, neg_pow_two_mul, Nat.cast_sub hb.le, Nat.cast_one]
    exact (posMaxAux_succ b hb.le k).symm

/-- The integer `(b ^ (2 * (k + 1)) - 1) / (b + 1)` has base-`(-b)` digit length `2 * k + 1`. -/
@[grind =]
theorem negRadixLen_max_pos {b : ℕ} (hb : 1 < b) (k : ℕ) :
    negRadixLen b (((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ) : ℤ) = 2 * k + 1 := by
  rw [negRadixLen_def, negRadixDigits_max_pos hb k, List.length_map, List.length_range]

/-- The integer `(b ^ (2 * (k + 1)) - 1) / (b + 1)` has leading base-`(-b)` digit `b - 1`. -/
@[grind =]
theorem negRadixLead_max_pos {b : ℕ} (hb : 1 < b) (k : ℕ) :
    negRadixLead b (((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ) : ℤ) = b - 1 := by
  rw [negRadixLead_eq_getD hb, negRadixLen_max_pos hb k, negRadixDigits_max_pos hb k]
  have hidx : 2 * k < ((List.range (2 * k + 1)).map
      (fun j ↦ if Even j then b - 1 else 0)).length := by simp
  have he : Even (2 * k) := ⟨k, by omega⟩
  rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx,
    Option.getD_some, List.getElem_map, List.getElem_range]
  simp [he]

/-- Sublevel characterization of non-negative integers of digit length at most `2 * k + 1`
(`1 < b`, `0 ≤ z`): `negRadixLen b z ≤ 2 * k + 1 ↔ z ≤ ((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ)`. -/
theorem negRadixLen_le_two_mul_add_one_iff {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : 0 ≤ z) (k : ℕ) :
    negRadixLen b z ≤ 2 * k + 1 ↔ z ≤ (((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ) : ℤ) := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz0
    · exact Nat.cast_nonneg _
    · obtain ⟨m, hm⟩ := (odd_negRadixLen_iff hb).mpr hz
      obtain ⟨_, hU⟩ := odd_len_bounds hb hz0 hm
      have : posMaxAux b (m + 1) ≤ posMaxAux b (k + 1) :=
        (posMaxAux_strictMono hb).monotone (by omega)
      exact le_trans hU (Nat.cast_le.mpr this)
  · exact negRadixLen_max_pos hb k ▸ monotoneOn_negRadixLen hb hz
      (show (0 : ℤ) ≤ (((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ) : ℤ) from Nat.cast_nonneg _) hle

/-- Explicit canonical base-`(-b)` digits of the least integer
`b * (b ^ (2 * k + 1) + 1) / (b + 1)` of odd digit length `2 * k + 3` (`1 < b`). -/
theorem negRadixDigits_min_pos_succ {b : ℕ} (hb : 1 < b) (k : ℕ) :
    negRadixDigits b ((b * (b ^ (2 * k + 1) + 1) / (b + 1) : ℕ) : ℤ) =
      (List.range (2 * k + 3)).map
        (fun j ↦ if j = 2 * k + 2 then 1 else if Odd j then b - 1 else 0) := by
  symm
  apply eq_negRadixDigits_of_sum_eq hb (by omega) (fun _ _ ↦ by split_ifs <;> omega) (by simp)
  rw [mul_pow_two_mul_add_one_add_one_div_eq b hb.le k, Nat.cast_add, Nat.cast_one,
    show 2 * k + 3 = 2 * (k + 1) + 1 by omega, Finset.sum_range_succ]
  have hpre : ∑ j ∈ Finset.range (2 * (k + 1)),
      ((if j = 2 * k + 2 then 1 else if Odd j then b - 1 else 0 : ℕ) : ℤ) * (-(b : ℤ)) ^ j =
      ∑ j ∈ Finset.range (2 * (k + 1)),
        ((if Odd j then b - 1 else 0 : ℕ) : ℤ) * (-(b : ℤ)) ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j ≠ 2 * k + 2 := by have := Finset.mem_range.mp hj; omega
      simp [hj']
  have heq_idx : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hpre, sum_range_two_mul_odd_digit b hb.le (k + 1), neg_pow_two_mul]
  simp only [heq_idx, ↓reduceIte, Nat.cast_one, one_mul]
  rw [← heq_idx]; linarith [mul_posMaxAux b hb.le (k + 1)]

/-- The integer `b * (b ^ (2 * k + 1) + 1) / (b + 1)` has base-`(-b)` digit length `2 * k + 3`. -/
@[grind =]
theorem negRadixLen_min_pos_succ {b : ℕ} (hb : 1 < b) (k : ℕ) :
    negRadixLen b ((b * (b ^ (2 * k + 1) + 1) / (b + 1) : ℕ) : ℤ) = 2 * k + 3 := by
  rw [negRadixLen_def, negRadixDigits_min_pos_succ hb k, List.length_map, List.length_range]

/-- The integer `b * (b ^ (2 * k + 1) + 1) / (b + 1)` has leading base-`(-b)` digit `1`. -/
@[grind =]
theorem negRadixLead_min_pos_succ {b : ℕ} (hb : 1 < b) (k : ℕ) :
    negRadixLead b ((b * (b ^ (2 * k + 1) + 1) / (b + 1) : ℕ) : ℤ) = 1 := by
  rw [negRadixLead_eq_getD hb, negRadixLen_min_pos_succ hb k, negRadixDigits_min_pos_succ hb k,
    show 2 * k + 3 - 1 = 2 * k + 2 by omega]
  have hidx : 2 * k + 2 < ((List.range (2 * k + 3)).map
      (fun j ↦ if j = 2 * k + 2 then 1 else if Odd j then b - 1 else 0)).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
    List.getElem_map, List.getElem_range]
  simp

/-- Superlevel characterization of non-negative integers of digit length at least `2 * k + 3`
(`1 < b`, `0 ≤ z`):
`2 * k + 3 ≤ negRadixLen b z ↔ ((b * (b ^ (2 * k + 1) + 1) / (b + 1) : ℕ) : ℤ) ≤ z`. -/
theorem two_mul_add_three_le_negRadixLen_iff {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : 0 ≤ z) (k : ℕ) :
    2 * k + 3 ≤ negRadixLen b z ↔ ((b * (b ^ (2 * k + 1) + 1) / (b + 1) : ℕ) : ℤ) ≤ z := by
  obtain ⟨m, hm⟩ := (odd_negRadixLen_iff hb).mpr hz
  rw [mul_pow_two_mul_add_one_add_one_div_eq b hb.le k, Nat.cast_add, Nat.cast_one]
  have hiff := negRadixLen_le_two_mul_add_one_iff hb hz k
  change negRadixLen b z ≤ 2 * k + 1 ↔ z ≤ posMaxAux b (k + 1) at hiff
  omega

/-- Explicit canonical base-`(-b)` digits of the least integer
`-((b * (b ^ (2 * k) - 1) / (b + 1) : ℕ) : ℤ)` of even digit length `2 * k` (`1 < b`, `1 ≤ k`). -/
theorem negRadixDigits_min_neg {b k : ℕ} (hb : 1 < b) (hk : 1 ≤ k) :
    negRadixDigits b (-(((b * (b ^ (2 * k) - 1) / (b + 1)) : ℕ) : ℤ)) =
      (List.range (2 * k)).map (fun j ↦ if Odd j then b - 1 else 0) := by
  symm
  apply eq_negRadixDigits_of_sum_eq hb (by omega) (fun _ _ ↦ by split_ifs <;> omega)
  · right
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]; simp only [ho, ↓reduceIte]; omega
  · rw [sum_range_two_mul_odd_digit b hb.le k, mul_pow_two_mul_sub_one_div_eq b hb.le k]
    push_cast; ring

/-- For `1 < b` and `1 ≤ k`, `-((b * (b ^ (2 * k) - 1) / (b + 1) : ℕ) : ℤ)` has digit length
`2 * k`. -/
@[grind =]
theorem negRadixLen_min_neg {b k : ℕ} (hb : 1 < b) (hk : 1 ≤ k) :
    negRadixLen b (-(((b * (b ^ (2 * k) - 1) / (b + 1)) : ℕ) : ℤ)) = 2 * k := by
  rw [negRadixLen_def, negRadixDigits_min_neg hb hk, List.length_map, List.length_range]

/-- For `1 < b` and `1 ≤ k`, `-((b * (b ^ (2 * k) - 1) / (b + 1) : ℕ) : ℤ)` has leading digit
`b - 1`. -/
@[grind =]
theorem negRadixLead_min_neg {b k : ℕ} (hb : 1 < b) (hk : 1 ≤ k) :
    negRadixLead b (-(((b * (b ^ (2 * k) - 1) / (b + 1)) : ℕ) : ℤ)) = b - 1 := by
  rw [negRadixLead_eq_getD hb, negRadixLen_min_neg hb hk, negRadixDigits_min_neg hb hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  have hidx : 2 * m + 1 < ((List.range (2 * (m + 1))).map
      (fun j ↦ if Odd j then b - 1 else 0)).length := by simp; omega
  have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
    List.getElem_map, List.getElem_range]
  simp [ho]

/-- Sublevel characterization of negative integers of digit length at most `2 * k`
(`1 < b`, `1 ≤ k`, `z < 0`):
`negRadixLen b z ≤ 2 * k ↔ -((b * (b ^ (2 * k) - 1) / (b + 1) : ℕ) : ℤ) ≤ z`. -/
theorem negRadixLen_le_two_mul_iff {b k : ℕ} (hb : 1 < b) (hk : 1 ≤ k) {z : ℤ} (hz : z < 0) :
    negRadixLen b z ≤ 2 * k ↔ -(((b * (b ^ (2 * k) - 1) / (b + 1)) : ℕ) : ℤ) ≤ z := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨_ | m, hm⟩ := (even_negRadixLen_iff hb).mpr hz
    · have := negRadixLen_pos hb z; omega
    · obtain ⟨hL, _⟩ := even_len_bounds hb (z := z) (k := m) (by omega)
      rw [mul_pow_two_mul_sub_one_div_eq b hb.le (k' + 1)]
      push_cast
      have := (posMaxAux_strictMono hb).monotone (show m + 1 ≤ k' + 1 by omega)
      nlinarith
  · have hpos : 0 < b * (b ^ (2 * (k' + 1)) - 1) / (b + 1) := by
      rw [mul_pow_two_mul_sub_one_div_eq b hb.le (k' + 1)]
      exact Nat.mul_pos (by omega)
        (by simpa [posMaxAux_zero] using posMaxAux_strictMono hb (Nat.zero_lt_succ k'))
    have hlt : -(((b * (b ^ (2 * (k' + 1)) - 1) / (b + 1)) : ℕ) : ℤ) < 0 := by omega
    exact negRadixLen_min_neg hb (Nat.succ_pos k') ▸ antitoneOn_negRadixLen hb hlt hz hle

/-- Explicit canonical base-`(-b)` digits of the greatest negative integer
`-(((b ^ (2 * k + 1) + 1) / (b + 1) : ℕ) : ℤ)` of even digit length `2 * (k + 1)` (`1 < b`). -/
theorem negRadixDigits_max_neg {b : ℕ} (hb : 1 < b) (k : ℕ) :
    negRadixDigits b (-((((b ^ (2 * k + 1) + 1) / (b + 1)) : ℕ) : ℤ)) =
      (List.range (2 * k + 2)).map
        (fun j ↦ if j = 2 * k + 1 then 1 else if Even j then b - 1 else 0) := by
  symm
  apply eq_negRadixDigits_of_sum_eq hb (by omega) (fun _ _ ↦ by split_ifs <;> omega) (by simp)
  rw [pow_two_mul_add_one_add_one_div_eq b hb.le k, show 2 * k + 2 = 2 * k + 1 + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hpre : ∑ j ∈ Finset.range (2 * k),
      ((if j = 2 * k + 1 then 1 else if Even j then b - 1 else 0 : ℕ) : ℤ) * (-(b : ℤ)) ^ j =
      ∑ j ∈ Finset.range (2 * k),
        ((if Even j then b - 1 else 0 : ℕ) : ℤ) * (-(b : ℤ)) ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hj' : j ≠ 2 * k + 1 := by have := Finset.mem_range.mp hj; omega
      simp [hj']
  have he0 : Even (2 * k) := ⟨k, by omega⟩
  have hne0 : 2 * k ≠ 2 * k + 1 := by omega
  rw [hpre, sum_range_two_mul_even_digit b hb.le k, neg_pow_two_mul, neg_pow_two_mul_add_one,
    pow_succ']
  simp only [hne0, he0, ↓reduceIte, Nat.cast_sub hb.le, Nat.cast_one, Nat.cast_add, Nat.cast_mul]
  nlinarith [mul_posMaxAux b hb.le k]

/-- For `1 < b` and `k : ℕ`, `-(((b ^ (2 * k + 1) + 1) / (b + 1) : ℕ) : ℤ)` has digit length
`2 * (k + 1)`. -/
@[grind =]
theorem negRadixLen_max_neg {b : ℕ} (hb : 1 < b) (k : ℕ) :
    negRadixLen b (-((((b ^ (2 * k + 1) + 1) / (b + 1)) : ℕ) : ℤ)) = 2 * (k + 1) := by
  rw [negRadixLen_def, negRadixDigits_max_neg hb k, List.length_map, List.length_range]; omega

/-- For `1 < b` and `k : ℕ`, `-(((b ^ (2 * k + 1) + 1) / (b + 1) : ℕ) : ℤ)` has leading
digit `1`. -/
@[grind =]
theorem negRadixLead_max_neg {b : ℕ} (hb : 1 < b) (k : ℕ) :
    negRadixLead b (-((((b ^ (2 * k + 1) + 1) / (b + 1)) : ℕ) : ℤ)) = 1 := by
  rw [negRadixLead_eq_getD hb, negRadixLen_max_neg hb k, negRadixDigits_max_neg hb k,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  have hidx : 2 * k + 1 < ((List.range (2 * k + 2)).map
      (fun j ↦ if j = 2 * k + 1 then 1 else if Even j then b - 1 else 0)).length := by simp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some,
    List.getElem_map, List.getElem_range]
  simp

/-- Superlevel characterization of negative integers of digit length at least `2 * (k + 1)`
(`1 < b`, `z < 0`):
`2 * (k + 1) ≤ negRadixLen b z ↔ z ≤ -(((b ^ (2 * k + 1) + 1) / (b + 1) : ℕ) : ℤ)`. -/
theorem two_mul_le_negRadixLen_iff {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z < 0) (k : ℕ) :
    2 * (k + 1) ≤ negRadixLen b z ↔ z ≤ -((((b ^ (2 * k + 1) + 1) / (b + 1)) : ℕ) : ℤ) := by
  obtain ⟨_ | m, hm⟩ := (even_negRadixLen_iff hb).mpr hz
  · have := negRadixLen_pos hb z; omega
  · rcases k with _ | k
    · rw [show (b ^ (2 * 0 + 1) + 1) / (b + 1) = 1 from by
        simp only [mul_zero, zero_add, pow_one]; exact Nat.div_self (by omega)]
      omega
    · rw [pow_two_mul_add_one_add_one_div_eq b hb.le (k + 1)]
      have hiff := negRadixLen_le_two_mul_iff hb (Nat.succ_pos k) hz
      rw [mul_pow_two_mul_sub_one_div_eq b hb.le (k + 1)] at hiff
      push_cast at hiff ⊢
      omega

/-- Canonical base-`(-b)` digits of `1` (`1 < b`): `negRadixDigits b 1 = [1]`. -/
@[simp, grind =]
theorem negRadixDigits_one {b : ℕ} (hb : 1 < b) : negRadixDigits b 1 = [1] :=
  negRadixDigits_natCast_of_lt hb hb

/-- Canonical base-`(-b)` digit length of `1` (`1 < b`): `negRadixLen b 1 = 1`. -/
@[simp, grind =]
theorem negRadixLen_one {b : ℕ} (hb : 1 < b) : negRadixLen b 1 = 1 := negRadixLen_of_lt hb hb

/-- Leading base-`(-b)` digit of `1` (`1 < b`): `negRadixLead b 1 = 1`. -/
@[simp, grind =]
theorem negRadixLead_one {b : ℕ} (hb : 1 < b) : negRadixLead b 1 = 1 := negRadixLead_of_lt hb hb

/-- Canonical base-`(-b)` digits of `-1` (`1 < b`): `negRadixDigits b (-1) = [b - 1, 1]`. -/
@[simp, grind =]
theorem negRadixDigits_neg_one {b : ℕ} (hb : 1 < b) : negRadixDigits b (-1) = [b - 1, 1] := by
  have h := negRadixDigits_max_neg hb 0
  rw [show (b ^ (2 * 0 + 1) + 1) / (b + 1) = 1 from by
    simp only [mul_zero, zero_add, pow_one]; exact Nat.div_self (by omega)] at h
  simpa [List.range_succ] using h

/-- Canonical base-`(-b)` digit length of `-1` (`1 < b`): `negRadixLen b (-1) = 2`. -/
@[simp, grind =]
theorem negRadixLen_neg_one {b : ℕ} (hb : 1 < b) : negRadixLen b (-1) = 2 := by
  rw [negRadixLen_def, negRadixDigits_neg_one hb]; rfl

/-- Leading base-`(-b)` digit of `-1` (`1 < b`): `negRadixLead b (-1) = 1`. -/
@[simp, grind =]
theorem negRadixLead_neg_one {b : ℕ} (hb : 1 < b) : negRadixLead b (-1) = 1 := by
  rw [negRadixLead_def, negRadixDigits_neg_one hb]; rfl

/-- Surjectivity of `negRadixLen b` (`1 < b`) onto `{ℓ : ℕ | 1 ≤ ℓ}`. -/
theorem range_negRadixLen {b : ℕ} (hb : 1 < b) :
    Set.range (negRadixLen b) = {ℓ : ℕ | 1 ≤ ℓ} := by
  ext ℓ; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨z, hz⟩ ↦ hz ▸ negRadixLen_pos hb z, fun hℓ ↦ ?_⟩
  rcases Nat.even_or_odd' ℓ with ⟨k, rfl | rfl⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    exact ⟨-((((b ^ (2 * m + 1) + 1) / (b + 1)) : ℕ) : ℤ), negRadixLen_max_neg hb m⟩
  · exact ⟨(((b ^ (2 * (k + 1)) - 1) / (b + 1) : ℕ) : ℤ), negRadixLen_max_pos hb k⟩

/-- Within a fixed positive digit length, `negRadixLead b` is monotone (`1 < b`). -/
theorem negRadixLead_mono_of_pos {b : ℕ} (hb : 1 < b) {z₁ z₂ : ℤ}
    (hz₁ : 0 < z₁) (hle : z₁ ≤ z₂) (hlen : negRadixLen b z₁ = negRadixLen b z₂) :
    negRadixLead b z₁ ≤ negRadixLead b z₂ := by
  obtain ⟨k, hk⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt hz₁)
  obtain ⟨hL₁, _⟩ := odd_len_lead_bounds hb hk
  obtain ⟨_, hU₂⟩ := odd_len_lead_bounds hb (hlen.symm.trans hk)
  by_contra hgt
  have := mul_le_mul_of_nonneg_right
    (show (negRadixLead b z₂ : ℤ) + 1 ≤ negRadixLead b z₁ by omega)
    (pow_nonneg (show (0 : ℤ) ≤ b by omega) (2 * k))
  linarith [mul_posMaxAux b hb.le k]

/-- Within a fixed negative digit length, `negRadixLead b` increases as `z` becomes more negative:
if `z₂ ≤ z₁ < 0` and `negRadixLen b z₁ = negRadixLen b z₂`, then
`negRadixLead b z₁ ≤ negRadixLead b z₂`. -/
theorem negRadixLead_anti_of_neg {b : ℕ} (hb : 1 < b) {z₁ z₂ : ℤ}
    (hle : z₂ ≤ z₁) (hz₁ : z₁ < 0) (hlen : negRadixLen b z₁ = negRadixLen b z₂) :
    negRadixLead b z₁ ≤ negRadixLead b z₂ := by
  obtain ⟨_ | k, hm⟩ := (even_negRadixLen_iff hb).mpr hz₁
  · have := negRadixLen_pos hb z₁; omega
  · have hk₁ : negRadixLen b z₁ = 2 * k + 2 := by omega
    obtain ⟨_, hU₁⟩ := even_len_lead_bounds hb hk₁
    obtain ⟨hL₂, _⟩ := even_len_lead_bounds hb (hlen.symm.trans hk₁)
    by_contra hgt
    have := mul_le_mul_of_nonneg_right
      (show (negRadixLead b z₂ : ℤ) + 1 ≤ negRadixLead b z₁ by omega)
      (pow_nonneg (show (0 : ℤ) ≤ b by omega) (2 * k + 1))
    nlinarith [mul_posMaxAux b hb.le k, posMaxAux_succ b hb.le k, pow_succ' (b : ℤ) (2 * k)]

/-! ### 5. Sharp Addition, Unit-Step, and Multiplication Length Laws -/

private theorem add_len_and_lead_aux {b : ℕ} (hb : 1 < b) (x y : ℤ) :
    negRadixLen b (x + y) ≤ max (negRadixLen b x) (negRadixLen b y) ∨
      (negRadixLen b (x + y) = max (negRadixLen b x) (negRadixLen b y) + 2 ∧
        negRadixLead b (x + y) = 1) := by
  rcases lt_trichotomy (x + y) 0 with hsum_neg | hsum_zero | hsum_pos
  · by_cases hboth : x < 0 ∧ y < 0
    · obtain ⟨_ | k₁, hm₁⟩ := (even_negRadixLen_iff hb).mpr hboth.1
      · have := negRadixLen_pos hb x; omega
      · obtain ⟨_ | k₂, hm₂⟩ := (even_negRadixLen_iff hb).mpr hboth.2
        · have := negRadixLen_pos hb y; omega
        · obtain ⟨_ | ks, hms⟩ := (even_negRadixLen_iff hb).mpr hsum_neg
          · have := negRadixLen_pos hb (x + y); omega
          · let k := max k₁ k₂
            have hxL : -(b : ℤ) * posMaxAux b (k + 1) ≤ x := by
              obtain ⟨hL, _⟩ := even_len_bounds hb (z := x) (k := k₁) (by omega)
              have := (posMaxAux_strictMono hb).monotone (show k₁ + 1 ≤ k + 1 by omega); nlinarith
            have hyL : -(b : ℤ) * posMaxAux b (k + 1) ≤ y := by
              obtain ⟨hL, _⟩ := even_len_bounds hb (z := y) (k := k₂) (by omega)
              have := (posMaxAux_strictMono hb).monotone (show k₂ + 1 ≤ k + 1 by omega); nlinarith
            have hlt_lead : -2 * (b : ℤ) ^ (2 * (k + 1) + 1) + posMaxAux b (k + 2) <
                -2 * ((b : ℤ) * posMaxAux b (k + 1)) := by
              have : (1 : ℤ) ≤ (b : ℤ) ^ (2 * (k + 1)) := one_le_pow₀ (by omega)
              nlinarith [mul_posMaxAux b hb.le (k + 1), posMaxAux_succ b hb.le (k + 1),
                pow_succ' (b : ℤ) (2 * (k + 1))]
            have hmax : max (negRadixLen b x) (negRadixLen b y) = 2 * k + 2 := by omega
            rcases le_or_gt ks k with hle | hgt
            · left; omega
            · have hks_eq : ks = k + 1 := by
                by_contra hne_ks
                obtain ⟨_, hsU⟩ := even_len_bounds hb (z := x + y) (k := ks) (by omega)
                have := (posMaxAux_strictMono hb).monotone (show k + 2 ≤ ks by omega)
                nlinarith [mul_posMaxAux b hb.le (k + 1), posMaxAux_succ b hb.le (k + 1),
                  pow_succ' (b : ℤ) (2 * (k + 1))]
              right
              have hlen_s : negRadixLen b (x + y) = 2 * (k + 1) + 2 := by omega
              refine ⟨by omega, ?_⟩
              have hc1 := one_le_negRadixLead hb (show x + y ≠ 0 by omega)
              obtain ⟨_, hU⟩ := even_len_lead_bounds hb hlen_s
              by_contra hne1
              have := mul_le_mul_of_nonneg_right
                (show (2 : ℤ) ≤ negRadixLead b (x + y) by omega)
                (pow_nonneg (show (0 : ℤ) ≤ b by omega) (2 * (k + 1) + 1))
              linarith
    · left
      rcases le_or_gt 0 x with hx0 | hx_neg
      · exact (antitoneOn_negRadixLen hb (show y < 0 by omega) hsum_neg
          (by omega)).trans (le_max_right _ _)
      · exact (antitoneOn_negRadixLen hb hx_neg hsum_neg (by omega)).trans (le_max_left _ _)
  · left; rw [hsum_zero, negRadixLen_zero]; exact (negRadixLen_pos hb x).trans (le_max_left _ _)
  · by_cases hboth : 0 < x ∧ 0 < y
    · obtain ⟨k₁, hk₁⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt hboth.1)
      obtain ⟨k₂, hk₂⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt hboth.2)
      obtain ⟨ks, hks⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt hsum_pos)
      let k := max k₁ k₂
      have hxU : x ≤ posMaxAux b (k + 1) := by
        obtain ⟨_, hU⟩ := odd_len_bounds hb (by omega) hk₁
        have := (posMaxAux_strictMono hb).monotone (show k₁ + 1 ≤ k + 1 by omega); omega
      have hyU : y ≤ posMaxAux b (k + 1) := by
        obtain ⟨_, hU⟩ := odd_len_bounds hb (by omega) hk₂
        have := (posMaxAux_strictMono hb).monotone (show k₂ + 1 ≤ k + 1 by omega); omega
      have hlt_lead : 2 * (posMaxAux b (k + 1) : ℤ) <
          2 * (b : ℤ) ^ (2 * (k + 1)) - (b : ℤ) * posMaxAux b (k + 1) := by
        have : (1 : ℤ) ≤ (b : ℤ) ^ (2 * (k + 1)) := one_le_pow₀ (by omega)
        nlinarith [mul_posMaxAux b hb.le (k + 1)]
      have hmax : max (negRadixLen b x) (negRadixLen b y) = 2 * k + 1 := by omega
      rcases le_or_gt ks k with hle | hgt
      · left; omega
      · have hks_eq : ks = k + 1 := by
          by_contra hne_ks
          obtain ⟨hsL, _⟩ := odd_len_bounds hb (by omega) hks
          have := (posMaxAux_strictMono hb).monotone (show k + 2 ≤ ks by omega)
          have : (1 : ℤ) ≤ (b : ℤ) ^ (2 * (k + 1)) := one_le_pow₀ (by omega)
          nlinarith [posMaxAux_succ b hb.le (k + 1)]
        right
        have hlen_s : negRadixLen b (x + y) = 2 * (k + 1) + 1 := by omega
        refine ⟨by omega, ?_⟩
        have hc1 := one_le_negRadixLead hb (show x + y ≠ 0 by omega)
        obtain ⟨hL, _⟩ := odd_len_lead_bounds hb hlen_s
        by_contra hne1
        have := mul_le_mul_of_nonneg_right (show (2 : ℤ) ≤ negRadixLead b (x + y) by omega)
          (pow_nonneg (show (0 : ℤ) ≤ b by omega) (2 * (k + 1)))
        linarith
    · left
      rcases le_or_gt x 0 with hx0 | hx_pos
      · exact (monotoneOn_negRadixLen hb (le_of_lt hsum_pos) (show 0 ≤ y by omega)
          (by omega)).trans (le_max_right _ _)
      · exact (monotoneOn_negRadixLen hb (le_of_lt hsum_pos) (le_of_lt hx_pos)
          (by omega)).trans (le_max_left _ _)

/-- Sharp addition length disjunction (`1 < b`): for all `x, y : ℤ`, either
`negRadixLen b (x + y) ≤ max (negRadixLen b x) (negRadixLen b y)` or
`negRadixLen b (x + y) = max (negRadixLen b x) (negRadixLen b y) + 2`. -/
theorem negRadixLen_add_le_or_eq_add_two {b : ℕ} (hb : 1 < b) (x y : ℤ) :
    negRadixLen b (x + y) ≤ max (negRadixLen b x) (negRadixLen b y) ∨
      negRadixLen b (x + y) = max (negRadixLen b x) (negRadixLen b y) + 2 :=
  (add_len_and_lead_aux hb x y).imp_right And.left

/-- Upper bound on the base-`(-b)` digit length of a sum (`1 < b`):
`negRadixLen b (x + y) ≤ max (negRadixLen b x) (negRadixLen b y) + 2`. -/
theorem negRadixLen_add_le {b : ℕ} (hb : 1 < b) (x y : ℤ) :
    negRadixLen b (x + y) ≤ max (negRadixLen b x) (negRadixLen b y) + 2 := by
  rcases negRadixLen_add_le_or_eq_add_two hb x y with h | h <;> omega

/-- Whenever `negRadixLen b (x + y) = max (negRadixLen b x) (negRadixLen b y) + 2` (`1 < b`), the
leading base-`(-b)` digit of `x + y` is `1`. -/
theorem negRadixLead_add_eq_one_of_negRadixLen_eq {b : ℕ} (hb : 1 < b) {x y : ℤ}
    (hlen : negRadixLen b (x + y) = max (negRadixLen b x) (negRadixLen b y) + 2) :
    negRadixLead b (x + y) = 1 := by
  rcases add_len_and_lead_aux hb x y with hle | ⟨_, hlead⟩
  · omega
  · exact hlead

/-- Unit-step jump law on non-negative integers (`1 < b`): incrementing `n : ℕ` either preserves
`negRadixLen b` or increases it by `2`. -/
theorem negRadixLen_natCast_add_one {b : ℕ} (hb : 1 < b) (n : ℕ) :
    negRadixLen b ((n : ℤ) + 1) = negRadixLen b n ∨
      negRadixLen b ((n : ℤ) + 1) = negRadixLen b n + 2 := by
  have hmono : negRadixLen b n ≤ negRadixLen b ((n : ℤ) + 1) :=
    monotoneOn_negRadixLen hb (show (0 : ℤ) ≤ n from Nat.cast_nonneg n)
      (show (0 : ℤ) ≤ (n : ℤ) + 1 by omega) (by omega)
  have hmax : max (negRadixLen b n) (negRadixLen b 1) = negRadixLen b n := by
    rw [negRadixLen_one hb]; exact max_eq_left (negRadixLen_pos hb n)
  rcases negRadixLen_add_le_or_eq_add_two hb n 1 with h | h <;> rw [hmax] at h <;> omega

/-- Unit-step jump law on negative integers (`1 < b`, `1 ≤ n`): decrementing `-(n : ℤ)` to
`-(n + 1 : ℤ)` either preserves `negRadixLen b` or increases it by `2`. -/
theorem negRadixLen_neg_natCast_add_one {b n : ℕ} (hb : 1 < b) (hn : 1 ≤ n) :
    negRadixLen b (-((n : ℤ) + 1)) = negRadixLen b (-(n : ℤ)) ∨
      negRadixLen b (-((n : ℤ) + 1)) = negRadixLen b (-(n : ℤ)) + 2 := by
  have hanti : negRadixLen b (-(n : ℤ)) ≤ negRadixLen b (-((n : ℤ) + 1)) :=
    antitoneOn_negRadixLen hb (show -((n : ℤ) + 1) < 0 by omega) (show -(n : ℤ) < 0 by omega)
      (by omega)
  have h2le : 2 ≤ negRadixLen b (-(n : ℤ)) := by
    obtain ⟨m, hm⟩ := even_negRadixLen_neg_natCast hb hn
    have := negRadixLen_pos hb (-(n : ℤ)); omega
  have heq : -((n : ℤ) + 1) = -(n : ℤ) + (-1) := by ring
  have hmax : max (negRadixLen b (-(n : ℤ))) (negRadixLen b (-1)) = negRadixLen b (-(n : ℤ)) := by
    rw [negRadixLen_neg_one hb]; exact max_eq_left h2le
  rcases negRadixLen_add_le_or_eq_add_two hb (-(n : ℤ)) (-1) with h | h <;>
    rw [← heq, hmax] at h <;> omega

/-- For `1 < b`, `(b : ℤ) - 1` has base-`(-b)` digit length `1`. -/
@[simp, grind =]
theorem negRadixLen_sub_one {b : ℕ} (hb : 1 < b) : negRadixLen b ((b : ℤ) - 1) = 1 := by
  rw [show ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) by omega, negRadixLen_of_lt hb (by omega)]

/-- For `1 < b`, `(b : ℤ)` has base-`(-b)` digit length `3` (digits `[0, b - 1, 1]`). -/
@[simp, grind =]
theorem negRadixLen_self {b : ℕ} (hb : 1 < b) : negRadixLen b b = 3 := by
  have h := negRadixLen_min_pos_succ hb 0
  rwa [show b * (b ^ (2 * 0 + 1) + 1) / (b + 1) = b from by
    simp only [mul_zero, zero_add, pow_one]; exact Nat.mul_div_left b (by omega)] at h

/-- Sharpness witness for the `+ 2` addition bound (`1 < b`): `(b - 1) + 1 = b` jumps in length
from `1` to `3`, violating `≤ max 1 1 + 1`. -/
theorem not_negRadixLen_sub_one_add_one_le {b : ℕ} (hb : 1 < b) :
    ¬ (negRadixLen b (((b : ℤ) - 1) + 1) ≤
      max (negRadixLen b ((b : ℤ) - 1)) (negRadixLen b 1) + 1) := by
  rw [sub_add_cancel, negRadixLen_self hb, negRadixLen_sub_one hb, negRadixLen_one hb]; omega

private theorem natAbs_mul_add_one_bounds {b : ℕ} (hb : 1 < b) {z : ℤ} (hz : z ≠ 0) :
    b ^ (negRadixLen b z - 1) + 1 ≤ (b + 1) * z.natAbs ∧
      (b + 1) * z.natAbs ≤ b ^ (negRadixLen b z + 1) - 1 := by
  have hp_ge : 1 ≤ b ^ (negRadixLen b z + 1) := Nat.one_le_pow _ _ hb.le
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · obtain ⟨_ | k, hm⟩ := (even_negRadixLen_iff hb).mpr hneg
    · have := negRadixLen_pos hb z; omega
    · obtain ⟨hL, hU⟩ := even_len_bounds hb (z := z) (k := k) (by omega)
      zify [hp_ge]
      rw [abs_of_neg hneg, show negRadixLen b z - 1 = 2 * k + 1 by omega,
        show negRadixLen b z + 1 = 2 * (k + 1) + 1 by omega, pow_succ', pow_succ']
      constructor <;> nlinarith [mul_posMaxAux b hb.le k, mul_posMaxAux b hb.le (k + 1)]
  · obtain ⟨k, hk⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt hpos)
    obtain ⟨hL, hU⟩ := odd_len_bounds hb hz hk
    zify [hp_ge]
    rw [abs_of_pos hpos, show negRadixLen b z - 1 = 2 * k by omega,
      show negRadixLen b z + 1 = 2 * (k + 1) by omega]
    constructor <;> nlinarith [mul_posMaxAux b hb.le k, mul_posMaxAux b hb.le (k + 1)]

/-- Sharp nonzero multiplication length law (`1 < b`): for all nonzero `x, y : ℤ`,
`negRadixLen b (x * y) = negRadixLen b x + negRadixLen b y + e` for some `e ∈ {-3, -1, 1}`. -/
theorem exists_negRadixLen_mul {b : ℕ} (hb : 1 < b) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ e ∈ ({-3, -1, 1} : Set ℤ),
      (negRadixLen b (x * y) : ℤ) = negRadixLen b x + negRadixLen b y + e := by
  obtain ⟨hxL, hxU⟩ := natAbs_mul_add_one_bounds hb hx
  obtain ⟨hyL, hyU⟩ := natAbs_mul_add_one_bounds hb hy
  obtain ⟨hpL, hpU⟩ := natAbs_mul_add_one_bounds hb (mul_ne_zero hx hy)
  have hprod_eq : (b + 1) ^ 2 * (x * y).natAbs = ((b + 1) * x.natAbs) * ((b + 1) * y.natAbs) := by
    rw [_root_.Int.natAbs_mul]; ring
  have hlen_x := negRadixLen_pos hb x
  have hlen_y := negRadixLen_pos hb y
  have hlen_xy := negRadixLen_pos hb (x * y)
  have hupper : negRadixLen b (x * y) ≤ negRadixLen b x + negRadixLen b y + 1 := by
    by_contra hgt
    have hpow_le : b ^ (negRadixLen b x + negRadixLen b y + 2) ≤ b ^ (negRadixLen b (x * y)) :=
      Nat.pow_le_pow_right hb.le (by omega)
    have hlow : b ^ (negRadixLen b (x * y)) < (b + 1) ^ 2 * (x * y).natAbs := by
      have h1 : (b + 1) * (b ^ (negRadixLen b (x * y) - 1) + 1) ≤
          (b + 1) ^ 2 * (x * y).natAbs := by
        rw [sq, mul_assoc]; exact Nat.mul_le_mul_left _ hpL
      have h2 : b ^ (negRadixLen b (x * y)) = b * b ^ (negRadixLen b (x * y) - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hlen_xy, pow_succ']
      have : b * b ^ (negRadixLen b (x * y) - 1) <
          (b + 1) * (b ^ (negRadixLen b (x * y) - 1) + 1) := by ring_nf; omega
      omega
    have hhigh : (b + 1) ^ 2 * (x * y).natAbs < b ^ (negRadixLen b x + negRadixLen b y + 2) := by
      rw [hprod_eq]
      have hpx : (b + 1) * x.natAbs < b ^ (negRadixLen b x + 1) := by
        have := Nat.one_le_pow (negRadixLen b x + 1) b hb.le; omega
      have hpy : (b + 1) * y.natAbs < b ^ (negRadixLen b y + 1) := by
        have := Nat.one_le_pow (negRadixLen b y + 1) b hb.le; omega
      calc ((b + 1) * x.natAbs) * ((b + 1) * y.natAbs)
          < b ^ (negRadixLen b x + 1) * b ^ (negRadixLen b y + 1) := Nat.mul_lt_mul'' hpx hpy
        _ = b ^ (negRadixLen b x + negRadixLen b y + 2) := by rw [← pow_add]; congr 1; omega
    omega
  have hlower : negRadixLen b x + negRadixLen b y < negRadixLen b (x * y) + 5 := by
    by_contra hle
    have hhigh : (b + 1) ^ 2 * (x * y).natAbs < b ^ (negRadixLen b x + negRadixLen b y - 2) := by
      have h1 : (b + 1) ^ 2 * (x * y).natAbs ≤
          (b + 1) * (b ^ (negRadixLen b (x * y) + 1) - 1) := by
        rw [sq, mul_assoc]; exact Nat.mul_le_mul_left _ hpU
      have h2 : b ^ (negRadixLen b (x * y) + 1) - 1 < b ^ (negRadixLen b (x * y) + 1) := by
        have := Nat.one_le_pow (negRadixLen b (x * y) + 1) b hb.le; omega
      calc (b + 1) ^ 2 * (x * y).natAbs
          < (b + 1) * b ^ (negRadixLen b (x * y) + 1) :=
            lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left h2 (by omega))
        _ ≤ b ^ 2 * b ^ (negRadixLen b (x * y) + 1) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = b ^ (negRadixLen b (x * y) + 3) := by rw [← pow_add]; congr 1; omega
        _ ≤ b ^ (negRadixLen b x + negRadixLen b y - 2) := Nat.pow_le_pow_right hb.le (by omega)
    have hlow : b ^ (negRadixLen b x + negRadixLen b y - 2) < (b + 1) ^ 2 * (x * y).natAbs := by
      rw [hprod_eq]
      calc b ^ (negRadixLen b x + negRadixLen b y - 2)
          = b ^ (negRadixLen b x - 1) * b ^ (negRadixLen b y - 1) := by
            rw [← pow_add]; congr 1; omega
        _ < (b ^ (negRadixLen b x - 1) + 1) * (b ^ (negRadixLen b y - 1) + 1) :=
            Nat.mul_lt_mul'' (Nat.lt_succ_self _) (Nat.lt_succ_self _)
        _ ≤ ((b + 1) * x.natAbs) * ((b + 1) * y.natAbs) := Nat.mul_le_mul hxL hyL
    omega
  have hodd : Odd ((negRadixLen b (x * y) : ℤ) - (negRadixLen b x + negRadixLen b y)) := by
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos <;>
      rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · obtain ⟨m₁, hm₁⟩ := (even_negRadixLen_iff hb).mpr hx_neg
      obtain ⟨m₂, hm₂⟩ := (even_negRadixLen_iff hb).mpr hy_neg
      obtain ⟨ks, hks⟩ :=
        (odd_negRadixLen_iff hb).mpr (le_of_lt (mul_pos_of_neg_of_neg hx_neg hy_neg))
      exact ⟨ks - m₁ - m₂, by omega⟩
    · obtain ⟨m₁, hm₁⟩ := (even_negRadixLen_iff hb).mpr hx_neg
      obtain ⟨k₂, hk₂⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt hy_pos)
      obtain ⟨ms, hms⟩ := (even_negRadixLen_iff hb).mpr (mul_neg_of_neg_of_pos hx_neg hy_pos)
      exact ⟨ms - m₁ - k₂ - 1, by omega⟩
    · obtain ⟨k₁, hk₁⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt hx_pos)
      obtain ⟨m₂, hm₂⟩ := (even_negRadixLen_iff hb).mpr hy_neg
      obtain ⟨ms, hms⟩ := (even_negRadixLen_iff hb).mpr (mul_neg_of_pos_of_neg hx_pos hy_neg)
      exact ⟨ms - k₁ - m₂ - 1, by omega⟩
    · obtain ⟨k₁, hk₁⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt hx_pos)
      obtain ⟨k₂, hk₂⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt hy_pos)
      obtain ⟨ks, hks⟩ := (odd_negRadixLen_iff hb).mpr (le_of_lt (mul_pos hx_pos hy_pos))
      exact ⟨ks - k₁ - k₂ - 1, by omega⟩
  refine ⟨(negRadixLen b (x * y) : ℤ) - (negRadixLen b x + negRadixLen b y), ?_, by ring⟩
  rcases hodd with ⟨t, ht⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Zero-factor sharpness witness (`1 < b`): `x = 0, y = -1` has `negRadixLen b (0 * (-1)) = 1`
while `negRadixLen b 0 + negRadixLen b (-1) = 3`, so the offset `-2` lies outside `{-3, -1, 1}`. -/
theorem not_exists_negRadixLen_zero_mul_neg_one {b : ℕ} (hb : 1 < b) :
    ¬ ∃ e ∈ ({-3, -1, 1} : Set ℤ),
      (negRadixLen b (0 * (-1)) : ℤ) = negRadixLen b 0 + negRadixLen b (-1) + e := by
  rw [zero_mul, negRadixLen_zero, negRadixLen_neg_one hb]
  rintro ⟨e, he, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he; omega

end PaperLib.Int
