module

public import Mathlib.Data.Set.Card
public import TauCeti.Computability.AutomaticSequence.Kernel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import TauCeti.Computability.AutomaticSequence.Cobham

/-!
# The Rudin–Shapiro and Regular Paperfolding Sequences

This module develops two canonical `4`-state binary automatic sequences in `namespace TauCeti` —
the Rudin–Shapiro sequence `TauCeti.rudinShapiro : ℕ → Bool` (with its `±1` companion
`TauCeti.rudinShapiroSign : ℕ → ℤ`) and the regular paperfolding sequence
`TauCeti.paperfolding : ℕ → Bool`:
1. **Rudin–Shapiro binary and dyadic recurrences**: evaluation at `0`, `1`, `2 * n`, `2 * n + 1`,
   `4 * n`, `4 * n + 1`, `4 * n + 3`, and `2 ^ m`, sign laws, and dyadic block identities at
   `2 ^ (N + 1) + r` and `2 ^ (N + 1) + 2 ^ N + r` (`r < 2 ^ N`).
2. **Exact `2`-kernel and Rudin–Shapiro polynomials**: exact `4`-element `2`-kernel of
   `rudinShapiro`, `2`-automaticity of `rudinShapiro` and `rudinShapiroSign`, and the coupled
   Rudin–Shapiro polynomials `rudinShapiroPolyP` and `rudinShapiroPolyQ` with their bilinear
   recurrence and `2 ^ (N + 1)` norm identity whenever `x * y = 1`.
3. **Partial Rudin–Shapiro sums and square-root cancellation**: binary and all eight base-`4`
   recurrences for `rudinShapiroSum` and `rudinShapiroAltSum`, the sharp base-`4` envelope
   `|S(n)|, |T(n)| ≤ 2 ^ (m + 1) - 1` for `n ≤ 4 ^ m` (attained at `n = 1, 3, 11`), and the
   universal bounds `S(n) ^ 2 ≤ 16 * n` and `T(n) ^ 2 ≤ 16 * n`.
4. **Regular paperfolding, non-periodicity, and Cobham base dependence**: binary recurrences and
   exact `4`-element `2`-kernel of `paperfolding`, non-eventual-periodicity of both `rudinShapiro`
   and `paperfolding`, and non-`b`-automaticity in every base `b ≥ 2` multiplicatively independent
   of `2` (in particular, every odd base `b ≥ 3`).

## Main declarations

- `TauCeti.rudinShapiro`, `TauCeti.rudinShapiro_def`, `TauCeti.rudinShapiroSign`,
  `TauCeti.rudinShapiroSign_def`: the Boolean and `±1`-valued Rudin–Shapiro sequences.
- `TauCeti.rudinShapiro_zero`, `TauCeti.rudinShapiro_one`, `TauCeti.rudinShapiro_two_mul`,
  `TauCeti.rudinShapiro_two_mul_add_one`, `TauCeti.rudinShapiro_four_mul`,
  `TauCeti.rudinShapiro_four_mul_add_one`, `TauCeti.rudinShapiro_four_mul_add_three`,
  `TauCeti.rudinShapiro_two_pow`, `TauCeti.rudinShapiroSign_zero`, `TauCeti.rudinShapiroSign_one`,
  `TauCeti.rudinShapiroSign_two_mul`, `TauCeti.rudinShapiroSign_two_mul_add_one`,
  `TauCeti.rudinShapiroSign_two_pow`, `TauCeti.rudinShapiroSign_sq`,
  `TauCeti.abs_rudinShapiroSign`: binary, base-`4`, and sign laws.
- `TauCeti.rudinShapiro_two_pow_succ_add`, `TauCeti.rudinShapiro_two_pow_succ_add_two_pow_add`,
  `TauCeti.rudinShapiroSign_two_pow_succ_add`,
  `TauCeti.rudinShapiroSign_two_pow_succ_add_two_pow_add`: dyadic block laws.
- `TauCeti.kernel_rudinShapiro`, `TauCeti.ncard_kernel_rudinShapiro`,
  `TauCeti.isAutomatic_rudinShapiro`, `TauCeti.isAutomatic_rudinShapiroSign`: exact `2`-kernel and
  `2`-automaticity of Rudin–Shapiro.
- `TauCeti.rudinShapiroPolyP`, `TauCeti.rudinShapiroPolyP_def`, `TauCeti.rudinShapiroPolyQ`,
  `TauCeti.rudinShapiroPolyQ_def`, `TauCeti.rudinShapiroPolyP_zero`,
  `TauCeti.rudinShapiroPolyQ_zero`, `TauCeti.rudinShapiroPolyP_succ`,
  `TauCeti.rudinShapiroPolyQ_succ`, `TauCeti.rudinShapiroPolyP_mul_add_rudinShapiroPolyQ_mul_succ`,
  `TauCeti.rudinShapiroPolyP_mul_add_rudinShapiroPolyQ_mul_of_mul_eq_one`: Rudin–Shapiro
  polynomials and their bilinear norm identity.
- `TauCeti.rudinShapiroSum`, `TauCeti.rudinShapiroSum_def`, `TauCeti.rudinShapiroAltSum`,
  `TauCeti.rudinShapiroAltSum_def`, `TauCeti.rudinShapiroSum_zero`,
  `TauCeti.rudinShapiroAltSum_zero`, `TauCeti.rudinShapiroSum_succ`,
  `TauCeti.rudinShapiroAltSum_succ`, `TauCeti.rudinShapiroSum_two_mul`,
  `TauCeti.rudinShapiroAltSum_two_mul`, `TauCeti.rudinShapiroSum_two_mul_add_one`,
  `TauCeti.rudinShapiroAltSum_two_mul_add_one`, `TauCeti.rudinShapiroSum_four_mul`,
  `TauCeti.rudinShapiroAltSum_four_mul`, `TauCeti.rudinShapiroSum_four_mul_add_one`,
  `TauCeti.rudinShapiroAltSum_four_mul_add_one`, `TauCeti.rudinShapiroSum_four_mul_add_two`,
  `TauCeti.rudinShapiroAltSum_four_mul_add_two`, `TauCeti.rudinShapiroSum_four_mul_add_three`,
  `TauCeti.rudinShapiroAltSum_four_mul_add_three`,
  `TauCeti.abs_rudinShapiroSum_le_of_le_four_pow`,
  `TauCeti.abs_rudinShapiroAltSum_le_of_le_four_pow`, `TauCeti.rudinShapiroSum_sq_le`,
  `TauCeti.rudinShapiroAltSum_sq_le`, `TauCeti.rudinShapiroSum_one`,
  `TauCeti.rudinShapiroSum_three`, `TauCeti.rudinShapiroSum_eleven`: partial Rudin–Shapiro sums,
  discrepancy bounds, and sharpness witnesses.
- `TauCeti.paperfolding`, `TauCeti.paperfolding_def`, `TauCeti.paperfolding_zero`,
  `TauCeti.paperfolding_one`, `TauCeti.paperfolding_two_mul`,
  `TauCeti.paperfolding_two_mul_add_one`, `TauCeti.paperfolding_four_mul`,
  `TauCeti.paperfolding_four_mul_add_two`, `TauCeti.paperfolding_two_pow_mul_add_pred`,
  `TauCeti.kernel_paperfolding`, `TauCeti.ncard_kernel_paperfolding`,
  `TauCeti.isAutomatic_paperfolding`: regular paperfolding sequence and its `2`-kernel.
- `TauCeti.not_eventually_periodic_rudinShapiro`,
  `TauCeti.not_isAutomatic_rudinShapiro_of_mulIndep`,
  `TauCeti.not_isAutomatic_rudinShapiro_of_odd`,
  `TauCeti.not_eventually_periodic_paperfolding`,
  `TauCeti.not_isAutomatic_paperfolding_of_mulIndep`,
  `TauCeti.not_isAutomatic_paperfolding_of_odd`: non-periodicity and Cobham base dependence.

## References

* Tamás Erdélyi, *On the oscillations of the modulus of Rudin-Shapiro polynomials around the
  middle of their ranges*, arXiv:2210.04385 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

/-! ### Rudin–Shapiro sequence, sign laws, and dyadic block identities -/

/-- The **Rudin–Shapiro sequence** `r_RS : ℕ → Bool`, counting modulo `2` the number of
potentially overlapping occurrences of `11` in the binary expansion of `n`: `r_RS(0) = false`,
`r_RS(2n) = r_RS(n)`, and `r_RS(2n + 1)` negates `r_RS(n)` precisely when `n` is odd. -/
def rudinShapiro (n : ℕ) : Bool :=
  if h : n = 0 then false
  else if n % 4 = 3 then !rudinShapiro (n / 2) else rudinShapiro (n / 2)

/-- The `±1`-valued **Rudin–Shapiro sign sequence** `ε_RS : ℕ → ℤ`, equal to `-1` when
`rudinShapiro n` is `true` and `1` when `rudinShapiro n` is `false`. -/
def rudinShapiroSign (n : ℕ) : ℤ :=
  if rudinShapiro n then -1 else 1

/-- The Rudin–Shapiro sequence evaluates to `false` at $0$. -/
@[simp, grind =]
theorem rudinShapiro_zero : rudinShapiro 0 = false := by
  rw [rudinShapiro.eq_def]
  simp

/-- Unfolded binary-step equation for `rudinShapiro`. -/
theorem rudinShapiro_def (n : ℕ) :
    rudinShapiro n = if n % 4 = 3 then !rudinShapiro (n / 2) else rudinShapiro (n / 2) := by
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · conv_lhs => rw [rudinShapiro.eq_def]
    simp [h0]

/-- Explicit Boolean conditional formula for `rudinShapiroSign`. -/
theorem rudinShapiroSign_def (n : ℕ) : rudinShapiroSign n = if rudinShapiro n then -1 else 1 := by
  rfl

/-- Appending a trailing zero binary digit preserves `rudinShapiro`. -/
@[simp, grind =]
theorem rudinShapiro_two_mul (n : ℕ) : rudinShapiro (2 * n) = rudinShapiro n := by
  rw [rudinShapiro_def]
  have h4 : (2 * n) % 4 ≠ 3 := by omega
  simp [h4]

/-- Binary odd-index recurrence for `rudinShapiro`, negating precisely when $n$ is odd. -/
@[simp, grind =]
theorem rudinShapiro_two_mul_add_one (n : ℕ) :
    rudinShapiro (2 * n + 1) = if n % 2 = 1 then !rudinShapiro n else rudinShapiro n := by
  rw [rudinShapiro_def]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hdiv]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have h4 : (2 * n + 1) % 4 ≠ 3 := by omega
    simp [hn, h4]
  · have h4 : (2 * n + 1) % 4 = 3 := by omega
    simp [hn, h4]

/-- The Rudin–Shapiro sequence evaluates to `false` at $1$. -/
@[simp, grind =]
theorem rudinShapiro_one : rudinShapiro 1 = false := by
  simpa using rudinShapiro_two_mul_add_one 0

/-- Base-$4$ recurrence `rudinShapiro (4 * n) = rudinShapiro n`. -/
@[simp, grind =]
theorem rudinShapiro_four_mul (n : ℕ) : rudinShapiro (4 * n) = rudinShapiro n := by
  rw [show 4 * n = 2 * (2 * n) by ring, rudinShapiro_two_mul, rudinShapiro_two_mul]

/-- Base-$4$ recurrence `rudinShapiro (4 * n + 1) = rudinShapiro n`. -/
@[simp, grind =]
theorem rudinShapiro_four_mul_add_one (n : ℕ) : rudinShapiro (4 * n + 1) = rudinShapiro n := by
  rw [show 4 * n + 1 = 2 * (2 * n) + 1 by ring, rudinShapiro_two_mul_add_one]
  simp

/-- Base-$4$ recurrence `rudinShapiro (4 * n + 3) = !rudinShapiro (2 * n + 1)`. -/
@[simp, grind =]
theorem rudinShapiro_four_mul_add_three (n : ℕ) :
    rudinShapiro (4 * n + 3) = !rudinShapiro (2 * n + 1) := by
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by ring, rudinShapiro_two_mul_add_one]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  simp [hmod]

/-- At every power of two $2^m$, `rudinShapiro (2 ^ m) = false`. -/
@[simp, grind =]
theorem rudinShapiro_two_pow (m : ℕ) : rudinShapiro (2 ^ m) = false := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', rudinShapiro_two_mul, ih]

/-- The Rudin–Shapiro sign evaluates to $1$ at $0$. -/
@[simp, grind =]
theorem rudinShapiroSign_zero : rudinShapiroSign 0 = 1 := by
  simp [rudinShapiroSign]

/-- The Rudin–Shapiro sign evaluates to $1$ at $1$. -/
@[simp, grind =]
theorem rudinShapiroSign_one : rudinShapiroSign 1 = 1 := by
  simp [rudinShapiroSign]

/-- Doubling an index preserves `rudinShapiroSign`. -/
@[simp, grind =]
theorem rudinShapiroSign_two_mul (n : ℕ) : rudinShapiroSign (2 * n) = rudinShapiroSign n := by
  simp [rudinShapiroSign]

/-- Binary odd-index recurrence `ε_RS(2n + 1) = (-1) ^ n * ε_RS(n)`. -/
@[simp, grind =]
theorem rudinShapiroSign_two_mul_add_one (n : ℕ) :
    rudinShapiroSign (2 * n + 1) = (-1 : ℤ) ^ n * rudinShapiroSign n := by
  rw [rudinShapiroSign_def, rudinShapiroSign_def, rudinShapiro_two_mul_add_one]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have heven : Even n := Nat.even_iff.mpr hn
    simp [hn, heven.neg_one_pow]
  · have hodd : Odd n := Nat.odd_iff.mpr hn
    cases rudinShapiro n <;> simp [hn, hodd.neg_one_pow]

/-- At every power of two $2^m$, `rudinShapiroSign (2 ^ m) = 1`. -/
@[simp, grind =]
theorem rudinShapiroSign_two_pow (m : ℕ) : rudinShapiroSign (2 ^ m) = 1 := by
  simp [rudinShapiroSign]

/-- Every value of `rudinShapiroSign` squares to $1$. -/
@[simp, grind =]
theorem rudinShapiroSign_sq (n : ℕ) : rudinShapiroSign n ^ 2 = 1 := by
  rw [rudinShapiroSign_def]
  cases rudinShapiro n <;> rfl

/-- Every value of `rudinShapiroSign` has absolute value $1$. -/
@[simp, grind =]
theorem abs_rudinShapiroSign (n : ℕ) : |rudinShapiroSign n| = 1 := by
  rw [rudinShapiroSign_def]
  cases rudinShapiro n <;> rfl

private lemma rudinShapiro_dyadic_blocks :
    ∀ N r : ℕ, r < 2 ^ N →
      rudinShapiro (2 ^ (N + 1) + r) = rudinShapiro r ∧
        rudinShapiro (2 ^ (N + 1) + 2 ^ N + r) = !rudinShapiro (2 ^ N + r) := by
  intro N
  induction N with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := by simpa using hr
    refine ⟨by simpa using rudinShapiro_two_pow 1, ?_⟩
    simpa using rudinShapiro_four_mul_add_three 0
  | succ N ih =>
    intro r hr
    have hq : r / 2 < 2 ^ N := by rw [pow_succ] at hr; omega
    obtain ⟨ih1, ih2⟩ := ih (r / 2) hq
    have hdiv : 2 * (r / 2) + r % 2 = r := Nat.div_add_mod r 2
    have hmod_low : (2 ^ (N + 1) + r / 2) % 2 = (r / 2) % 2 := by
      rw [pow_succ', Nat.mul_add_mod_self_left]
    have hmod_high : (2 ^ (N + 1) + 2 ^ N + r / 2) % 2 = (2 ^ N + r / 2) % 2 := by
      rw [add_assoc, pow_succ', Nat.mul_add_mod_self_left]
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · have hr0 : r = 2 * (r / 2) := by omega
      have ha : 2 ^ (N + 2) + r = 2 * (2 ^ (N + 1) + r / 2) := by rw [pow_succ' 2 (N + 1)]; omega
      have hb : 2 ^ (N + 2) + 2 ^ (N + 1) + r = 2 * (2 ^ (N + 1) + 2 ^ N + r / 2) := by
        rw [pow_succ' 2 (N + 1), pow_succ' 2 N]; omega
      have hc : 2 ^ (N + 1) + r = 2 * (2 ^ N + r / 2) := by rw [pow_succ' 2 N]; omega
      refine ⟨?_, ?_⟩
      · rw [ha, rudinShapiro_two_mul, ih1]
        conv_rhs => rw [hr0, rudinShapiro_two_mul]
      · rw [hb, rudinShapiro_two_mul, ih2, hc, rudinShapiro_two_mul]
    · have hr1 : r = 2 * (r / 2) + 1 := by omega
      have ha : 2 ^ (N + 2) + r = 2 * (2 ^ (N + 1) + r / 2) + 1 := by
        rw [pow_succ' 2 (N + 1)]; omega
      have hb : 2 ^ (N + 2) + 2 ^ (N + 1) + r = 2 * (2 ^ (N + 1) + 2 ^ N + r / 2) + 1 := by
        rw [pow_succ' 2 (N + 1), pow_succ' 2 N]; omega
      have hc : 2 ^ (N + 1) + r = 2 * (2 ^ N + r / 2) + 1 := by rw [pow_succ' 2 N]; omega
      refine ⟨?_, ?_⟩
      · rw [ha, rudinShapiro_two_mul_add_one, hmod_low, ih1]
        conv_rhs => rw [hr1, rudinShapiro_two_mul_add_one]
      · rw [hb, rudinShapiro_two_mul_add_one, hmod_high, ih2, hc, rudinShapiro_two_mul_add_one]
        by_cases hp : (2 ^ N + r / 2) % 2 = 1 <;> simp [hp]

/-- Lower-half dyadic block law: `rudinShapiro (2 ^ (N + 1) + r) = rudinShapiro r` for `r < 2 ^ N`
(since `2 ^ N` separates the leading bit from `r` by at least one zero bit). -/
theorem rudinShapiro_two_pow_succ_add {N r : ℕ} (hr : r < 2 ^ N) :
    rudinShapiro (2 ^ (N + 1) + r) = rudinShapiro r :=
  (rudinShapiro_dyadic_blocks N r hr).1

/-- Upper-half dyadic block law: adding `2 ^ (N + 1)` to `2 ^ N + r` (`r < 2 ^ N`) creates one new
adjacent `11` pair and negates `rudinShapiro`. -/
theorem rudinShapiro_two_pow_succ_add_two_pow_add {N r : ℕ} (hr : r < 2 ^ N) :
    rudinShapiro (2 ^ (N + 1) + 2 ^ N + r) = !rudinShapiro (2 ^ N + r) :=
  (rudinShapiro_dyadic_blocks N r hr).2

/-- Lower-half dyadic block law for `rudinShapiroSign`. -/
theorem rudinShapiroSign_two_pow_succ_add {N r : ℕ} (hr : r < 2 ^ N) :
    rudinShapiroSign (2 ^ (N + 1) + r) = rudinShapiroSign r := by
  rw [rudinShapiroSign_def, rudinShapiroSign_def, rudinShapiro_two_pow_succ_add hr]

/-- Upper-half dyadic block law for `rudinShapiroSign`. -/
theorem rudinShapiroSign_two_pow_succ_add_two_pow_add {N r : ℕ} (hr : r < 2 ^ N) :
    rudinShapiroSign (2 ^ (N + 1) + 2 ^ N + r) = -rudinShapiroSign (2 ^ N + r) := by
  rw [rudinShapiroSign_def, rudinShapiroSign_def, rudinShapiro_two_pow_succ_add_two_pow_add hr]
  cases rudinShapiro (2 ^ N + r) <;> rfl

/-! ### Exact `2`-kernel and `2`-automaticity of Rudin–Shapiro -/

/-- The `2`-kernel of `rudinShapiro` consists of the four sequences `rudinShapiro`,
`n ↦ rudinShapiro (2 * n + 1)`, and their pointwise Boolean negations. -/
theorem kernel_rudinShapiro :
    kernel 2 rudinShapiro =
      {rudinShapiro, (fun n ↦ rudinShapiro (2 * n + 1)),
        (fun n ↦ !rudinShapiro n), (fun n ↦ !rudinShapiro (2 * n + 1))} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine kernel_subset_of_mem_of_forall (by simp) ?_
    rintro b (rfl | rfl | rfl | rfl) d hd
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · left; funext n; exact rudinShapiro_two_mul n
      · right; left; rfl
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · left; funext n; simp [show 2 * (2 * n) + 1 = 4 * n + 1 by ring]
      · right; right; right; funext n; simp [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring]
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · right; right; left; funext n; simp [rudinShapiro_two_mul]
      · right; right; right; rfl
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · right; right; left; funext n; simp [show 2 * (2 * n) + 1 = 4 * n + 1 by ring]
      · right; left; funext n; simp [show 2 * (2 * n + 1) + 1 = 4 * n + 3 by ring]
  · rintro b (rfl | rfl | rfl | rfl)
    · exact self_mem_kernel 2 rudinShapiro
    · exact apply_mul_add_mem_kernel one_lt_two
    · rw [mem_kernel]
      refine ⟨3, 3, by decide, funext fun n ↦ ?_⟩
      rw [show 2 ^ 3 * n + 3 = 4 * (2 * n) + 3 by ring, rudinShapiro_four_mul_add_three,
        show 2 * (2 * n) + 1 = 4 * n + 1 by ring, rudinShapiro_four_mul_add_one]
    · rw [mem_kernel]
      refine ⟨2, 3, by decide, funext fun n ↦ ?_⟩
      rw [show 2 ^ 2 * n + 3 = 4 * n + 3 by ring, rudinShapiro_four_mul_add_three]

/-- The `2`-kernel of `rudinShapiro` has cardinality `4`. -/
theorem ncard_kernel_rudinShapiro : (kernel 2 rudinShapiro).ncard = 4 := by
  rw [kernel_rudinShapiro]
  have h3 : rudinShapiro 3 = true := by simpa using rudinShapiro_four_mul_add_three 0
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton]
  · intro h
    have h1 := congrFun (Set.mem_singleton_iff.mp h) 1
    simp [h3] at h1
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · have h0 := congrFun h 0; simp at h0
    · have h1 := congrFun h 1; simp [h3] at h1
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    · have h1 := congrFun h 1; simp [h3] at h1
    · have h0 := congrFun h 0; simp at h0
    · have h0 := congrFun h 0; simp at h0

/-- The Boolean Rudin–Shapiro sequence is `2`-automatic. -/
theorem isAutomatic_rudinShapiro : IsAutomatic 2 rudinShapiro := by
  refine isAutomatic_of_finite_kernel le_rfl ?_
  rw [kernel_rudinShapiro]
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- The `±1`-valued Rudin–Shapiro sign sequence is `2`-automatic. -/
theorem isAutomatic_rudinShapiroSign : IsAutomatic 2 rudinShapiroSign :=
  isAutomatic_rudinShapiro.map fun b ↦ if b then (-1 : ℤ) else 1

/-! ### Rudin–Shapiro polynomials and bilinear norm identity -/

section RudinShapiroPolynomials

/-- The `N`-th **Rudin–Shapiro polynomial** `P_N(x) = ∑_{n < 2 ^ N} ε_RS(n) x ^ n` evaluated in a
ring `R`. -/
def rudinShapiroPolyP {R : Type*} [Ring R] (N : ℕ) (x : R) : R :=
  ∑ n ∈ Finset.range (2 ^ N), (rudinShapiroSign n : R) * x ^ n

/-- The companion `N`-th **Rudin–Shapiro polynomial**
`Q_N(x) = ∑_{n < 2 ^ N} ε_RS(2 ^ N + n) x ^ n` evaluated in a ring `R`. -/
def rudinShapiroPolyQ {R : Type*} [Ring R] (N : ℕ) (x : R) : R :=
  ∑ n ∈ Finset.range (2 ^ N), (rudinShapiroSign (2 ^ N + n) : R) * x ^ n

/-- Explicit finite-sum formula for `rudinShapiroPolyP`. -/
theorem rudinShapiroPolyP_def {R : Type*} [Ring R] (N : ℕ) (x : R) :
    rudinShapiroPolyP N x = ∑ n ∈ Finset.range (2 ^ N), (rudinShapiroSign n : R) * x ^ n := by
  rfl

/-- Explicit finite-sum formula for `rudinShapiroPolyQ`. -/
theorem rudinShapiroPolyQ_def {R : Type*} [Ring R] (N : ℕ) (x : R) :
    rudinShapiroPolyQ N x =
      ∑ n ∈ Finset.range (2 ^ N), (rudinShapiroSign (2 ^ N + n) : R) * x ^ n := by
  rfl

/-- The `0`-th Rudin–Shapiro polynomial `P_0(x)` equals `1`. -/
@[simp, grind =]
theorem rudinShapiroPolyP_zero {R : Type*} [Ring R] (x : R) : rudinShapiroPolyP 0 x = 1 := by
  simp [rudinShapiroPolyP]

/-- The `0`-th companion Rudin–Shapiro polynomial `Q_0(x)` equals `1`. -/
@[simp, grind =]
theorem rudinShapiroPolyQ_zero {R : Type*} [Ring R] (x : R) : rudinShapiroPolyQ 0 x = 1 := by
  simp [rudinShapiroPolyQ]

/-- Coupled recurrence `P_{N+1}(x) = P_N(x) + x ^ (2 ^ N) * Q_N(x)`. -/
theorem rudinShapiroPolyP_succ {R : Type*} [Ring R] (N : ℕ) (x : R) :
    rudinShapiroPolyP (N + 1) x = rudinShapiroPolyP N x + x ^ (2 ^ N) * rudinShapiroPolyQ N x := by
  rw [rudinShapiroPolyP_def, show 2 ^ (N + 1) = 2 ^ N + 2 ^ N by rw [pow_succ', two_mul],
    Finset.sum_range_add, ← rudinShapiroPolyP_def, rudinShapiroPolyQ_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pow_add, ← mul_assoc, Int.cast_comm, mul_assoc]

/-- Coupled recurrence `Q_{N+1}(x) = P_N(x) - x ^ (2 ^ N) * Q_N(x)`. -/
theorem rudinShapiroPolyQ_succ {R : Type*} [Ring R] (N : ℕ) (x : R) :
    rudinShapiroPolyQ (N + 1) x = rudinShapiroPolyP N x - x ^ (2 ^ N) * rudinShapiroPolyQ N x := by
  rw [rudinShapiroPolyQ_def, show 2 ^ (N + 1) = 2 ^ N + 2 ^ N by rw [pow_succ', two_mul],
    Finset.sum_range_add]
  have h1 :
      ∑ r ∈ Finset.range (2 ^ N), (rudinShapiroSign (2 ^ N + 2 ^ N + r) : R) * x ^ r =
        rudinShapiroPolyP N x := by
    rw [rudinShapiroPolyP_def]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [show 2 ^ N + 2 ^ N = 2 ^ (N + 1) by rw [pow_succ', two_mul],
      rudinShapiroSign_two_pow_succ_add (Finset.mem_range.mp hr)]
  have h2 :
      ∑ r ∈ Finset.range (2 ^ N),
          (rudinShapiroSign (2 ^ N + 2 ^ N + (2 ^ N + r)) : R) * x ^ (2 ^ N + r) =
        -(x ^ (2 ^ N) * rudinShapiroPolyQ N x) := by
    rw [rudinShapiroPolyQ_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hidx : 2 ^ N + 2 ^ N + (2 ^ N + r) = 2 ^ (N + 1) + 2 ^ N + r := by
      rw [pow_succ' 2 N, two_mul, ← add_assoc]
    rw [hidx, rudinShapiroSign_two_pow_succ_add_two_pow_add (Finset.mem_range.mp hr), Int.cast_neg,
      pow_add, neg_mul, ← mul_assoc, Int.cast_comm, mul_assoc]
  rw [h1, h2, ← sub_eq_add_neg]

/-- Bilinear recurrence for Rudin–Shapiro polynomials in a commutative ring `R`:
`P_{N+1}(x) P_{N+1}(y) + Q_{N+1}(x) Q_{N+1}(y) = 2 P_N(x) P_N(y) + 2 (x y)^(2^N) Q_N(x) Q_N(y)`. -/
theorem rudinShapiroPolyP_mul_add_rudinShapiroPolyQ_mul_succ {R : Type*} [CommRing R] (N : ℕ)
    (x y : R) :
    rudinShapiroPolyP (N + 1) x * rudinShapiroPolyP (N + 1) y +
        rudinShapiroPolyQ (N + 1) x * rudinShapiroPolyQ (N + 1) y =
      2 * rudinShapiroPolyP N x * rudinShapiroPolyP N y +
        2 * (x * y) ^ (2 ^ N) * rudinShapiroPolyQ N x * rudinShapiroPolyQ N y := by
  rw [rudinShapiroPolyP_succ, rudinShapiroPolyP_succ, rudinShapiroPolyQ_succ,
    rudinShapiroPolyQ_succ, mul_pow]
  ring

/-- **Rudin–Shapiro norm identity**: in any commutative ring `R`, whenever `x * y = 1`, one has
`P_N(x) * P_N(y) + Q_N(x) * Q_N(y) = 2 ^ (N + 1)` for every `N : ℕ`. -/
theorem rudinShapiroPolyP_mul_add_rudinShapiroPolyQ_mul_of_mul_eq_one {R : Type*} [CommRing R]
    (N : ℕ) {x y : R} (hxy : x * y = 1) :
    rudinShapiroPolyP N x * rudinShapiroPolyP N y +
        rudinShapiroPolyQ N x * rudinShapiroPolyQ N y = (2 : R) ^ (N + 1) := by
  induction N with
  | zero =>
    simp only [rudinShapiroPolyP_zero, rudinShapiroPolyQ_zero, mul_one, zero_add, pow_one]
    norm_num
  | succ N ih =>
    rw [rudinShapiroPolyP_mul_add_rudinShapiroPolyQ_mul_succ, hxy, one_pow, mul_one]
    calc
      2 * rudinShapiroPolyP N x * rudinShapiroPolyP N y +
          2 * rudinShapiroPolyQ N x * rudinShapiroPolyQ N y
        = 2 * (rudinShapiroPolyP N x * rudinShapiroPolyP N y +
            rudinShapiroPolyQ N x * rudinShapiroPolyQ N y) := by ring
      _ = 2 * (2 : R) ^ (N + 1) := by rw [ih]
      _ = (2 : R) ^ (N + 1 + 1) := by rw [pow_succ' (2 : R) (N + 1)]

end RudinShapiroPolynomials

/-! ### Partial Rudin–Shapiro sums and bounded discrepancy -/

section RudinShapiroDiscrepancy

/-- Partial sum `S(n) = ∑_{j < n} ε_RS(j)` of the Rudin–Shapiro sign sequence. -/
def rudinShapiroSum (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, rudinShapiroSign j

/-- Alternating partial sum `T(n) = ∑_{j < n} (-1) ^ j * ε_RS(j)` of the Rudin–Shapiro sign
sequence. -/
def rudinShapiroAltSum (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * rudinShapiroSign j

/-- Explicit finite-sum formula for `rudinShapiroSum`. -/
theorem rudinShapiroSum_def (n : ℕ) :
    rudinShapiroSum n = ∑ j ∈ Finset.range n, rudinShapiroSign j := by
  rfl

/-- Explicit finite-sum formula for `rudinShapiroAltSum`. -/
theorem rudinShapiroAltSum_def (n : ℕ) :
    rudinShapiroAltSum n = ∑ j ∈ Finset.range n, (-1 : ℤ) ^ j * rudinShapiroSign j := by
  rfl

/-- The empty partial sum `S(0)` equals `0`. -/
@[simp, grind =]
theorem rudinShapiroSum_zero : rudinShapiroSum 0 = 0 := by
  simp [rudinShapiroSum]

/-- The empty alternating partial sum `T(0)` equals `0`. -/
@[simp, grind =]
theorem rudinShapiroAltSum_zero : rudinShapiroAltSum 0 = 0 := by
  simp [rudinShapiroAltSum]

/-- One-step recurrence `S(n + 1) = S(n) + ε_RS(n)`. -/
theorem rudinShapiroSum_succ (n : ℕ) :
    rudinShapiroSum (n + 1) = rudinShapiroSum n + rudinShapiroSign n := by
  rw [rudinShapiroSum_def, Finset.sum_range_succ, ← rudinShapiroSum_def]

/-- One-step recurrence `T(n + 1) = T(n) + (-1) ^ n * ε_RS(n)`. -/
theorem rudinShapiroAltSum_succ (n : ℕ) :
    rudinShapiroAltSum (n + 1) = rudinShapiroAltSum n + (-1 : ℤ) ^ n * rudinShapiroSign n := by
  rw [rudinShapiroAltSum_def, Finset.sum_range_succ, ← rudinShapiroAltSum_def]

/-- Coupled binary recurrence `S(2m) = S(m) + T(m)`. -/
theorem rudinShapiroSum_two_mul (m : ℕ) :
    rudinShapiroSum (2 * m) = rudinShapiroSum m + rudinShapiroAltSum m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, rudinShapiroSum_succ, rudinShapiroSum_succ,
      rudinShapiroSign_two_mul, rudinShapiroSign_two_mul_add_one, ih, rudinShapiroSum_succ,
      rudinShapiroAltSum_succ]
    ring

/-- Coupled binary recurrence `T(2m) = S(m) - T(m)`. -/
theorem rudinShapiroAltSum_two_mul (m : ℕ) :
    rudinShapiroAltSum (2 * m) = rudinShapiroSum m - rudinShapiroAltSum m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heven : (-1 : ℤ) ^ (2 * m) = 1 := (even_two_mul m).neg_one_pow
    have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := (odd_two_mul_add_one m).neg_one_pow
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, rudinShapiroAltSum_succ,
      rudinShapiroAltSum_succ, heven, hodd, rudinShapiroSign_two_mul,
      rudinShapiroSign_two_mul_add_one, ih, rudinShapiroSum_succ, rudinShapiroAltSum_succ]
    ring

/-- Coupled binary recurrence `S(2m + 1) = S(m + 1) + T(m)`. -/
theorem rudinShapiroSum_two_mul_add_one (m : ℕ) :
    rudinShapiroSum (2 * m + 1) = rudinShapiroSum (m + 1) + rudinShapiroAltSum m := by
  rw [rudinShapiroSum_succ, rudinShapiroSum_two_mul, rudinShapiroSign_two_mul,
    rudinShapiroSum_succ]
  ring

/-- Coupled binary recurrence `T(2m + 1) = S(m + 1) - T(m)`. -/
theorem rudinShapiroAltSum_two_mul_add_one (m : ℕ) :
    rudinShapiroAltSum (2 * m + 1) = rudinShapiroSum (m + 1) - rudinShapiroAltSum m := by
  have heven : (-1 : ℤ) ^ (2 * m) = 1 := (even_two_mul m).neg_one_pow
  rw [rudinShapiroAltSum_succ, rudinShapiroAltSum_two_mul, heven, one_mul,
    rudinShapiroSign_two_mul, rudinShapiroSum_succ]
  ring

/-- Base-`4` recurrence `S(4k) = 2 * S(k)`. -/
theorem rudinShapiroSum_four_mul (k : ℕ) :
    rudinShapiroSum (4 * k) = 2 * rudinShapiroSum k := by
  rw [show 4 * k = 2 * (2 * k) by ring, rudinShapiroSum_two_mul, rudinShapiroSum_two_mul,
    rudinShapiroAltSum_two_mul]
  ring

/-- Base-`4` recurrence `T(4k) = 2 * T(k)`. -/
theorem rudinShapiroAltSum_four_mul (k : ℕ) :
    rudinShapiroAltSum (4 * k) = 2 * rudinShapiroAltSum k := by
  rw [show 4 * k = 2 * (2 * k) by ring, rudinShapiroAltSum_two_mul, rudinShapiroSum_two_mul,
    rudinShapiroAltSum_two_mul]
  ring

/-- Base-`4` recurrence `S(4k + 1) = S(k) + S(k + 1)`. -/
theorem rudinShapiroSum_four_mul_add_one (k : ℕ) :
    rudinShapiroSum (4 * k + 1) = rudinShapiroSum k + rudinShapiroSum (k + 1) := by
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, rudinShapiroSum_two_mul_add_one,
    rudinShapiroSum_two_mul_add_one, rudinShapiroAltSum_two_mul]
  ring

/-- Base-`4` recurrence `T(4k + 1) = 2 * T(k) + ε_RS(k)`. -/
theorem rudinShapiroAltSum_four_mul_add_one (k : ℕ) :
    rudinShapiroAltSum (4 * k + 1) = 2 * rudinShapiroAltSum k + rudinShapiroSign k := by
  rw [show 4 * k + 1 = 2 * (2 * k) + 1 by ring, rudinShapiroAltSum_two_mul_add_one,
    rudinShapiroSum_two_mul_add_one, rudinShapiroAltSum_two_mul, rudinShapiroSum_succ]
  ring

/-- Base-`4` recurrence `S(4k + 2) = 2 * S(k + 1)`. -/
theorem rudinShapiroSum_four_mul_add_two (k : ℕ) :
    rudinShapiroSum (4 * k + 2) = 2 * rudinShapiroSum (k + 1) := by
  rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, rudinShapiroSum_two_mul,
    rudinShapiroSum_two_mul_add_one, rudinShapiroAltSum_two_mul_add_one]
  ring

/-- Base-`4` recurrence `T(4k + 2) = 2 * T(k)`. -/
theorem rudinShapiroAltSum_four_mul_add_two (k : ℕ) :
    rudinShapiroAltSum (4 * k + 2) = 2 * rudinShapiroAltSum k := by
  rw [show 4 * k + 2 = 2 * (2 * k + 1) by ring, rudinShapiroAltSum_two_mul,
    rudinShapiroSum_two_mul_add_one, rudinShapiroAltSum_two_mul_add_one]
  ring

/-- Base-`4` recurrence `S(4k + 3) = 2 * S(k + 1) + (-1) ^ k * ε_RS(k)`. -/
theorem rudinShapiroSum_four_mul_add_three (k : ℕ) :
    rudinShapiroSum (4 * k + 3) =
      2 * rudinShapiroSum (k + 1) + (-1 : ℤ) ^ k * rudinShapiroSign k := by
  rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, rudinShapiroSum_two_mul_add_one,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega, rudinShapiroSum_two_mul,
    rudinShapiroAltSum_two_mul_add_one, rudinShapiroAltSum_succ]
  ring

/-- Base-`4` recurrence `T(4k + 3) = T(k) + T(k + 1)`. -/
theorem rudinShapiroAltSum_four_mul_add_three (k : ℕ) :
    rudinShapiroAltSum (4 * k + 3) = rudinShapiroAltSum k + rudinShapiroAltSum (k + 1) := by
  rw [show 4 * k + 3 = 2 * (2 * k + 1) + 1 by ring, rudinShapiroAltSum_two_mul_add_one,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega, rudinShapiroSum_two_mul,
    rudinShapiroAltSum_two_mul_add_one]
  ring

/-- Sharpness witness at `m = 0`: `S(1) = 1 = 2 ^ 1 - 1`. -/
@[simp, grind =]
theorem rudinShapiroSum_one : rudinShapiroSum 1 = 1 := by
  rw [rudinShapiroSum_succ, rudinShapiroSum_zero, zero_add, rudinShapiroSign_zero]

/-- Sharpness witness at `m = 1`: `S(3) = 3 = 2 ^ 2 - 1`. -/
theorem rudinShapiroSum_three : rudinShapiroSum 3 = 3 := by
  simpa using rudinShapiroSum_four_mul_add_three 0

/-- Sharpness witness at `m = 2`: `S(11) = 7 = 2 ^ 3 - 1`. -/
theorem rudinShapiroSum_eleven : rudinShapiroSum 11 = 7 := by
  have h := rudinShapiroSum_four_mul_add_three 2
  have hs2 : rudinShapiroSign 2 = 1 := rudinShapiroSign_two_pow 1
  norm_num [rudinShapiroSum_three, hs2] at h
  exact h

/-- **Sharp base-`4` Rudin–Shapiro envelope** for `S(n)`: for every `m : ℕ` and `n ≤ 4 ^ m`,
`|S(n)| ≤ 2 ^ (m + 1) - 1`. -/
theorem abs_rudinShapiroSum_le_of_le_four_pow {m n : ℕ} (hn : n ≤ 4 ^ m) :
    |rudinShapiroSum n| ≤ (2 : ℤ) ^ (m + 1) - 1 := by
  induction m generalizing n with
  | zero =>
    have hn1 : n ≤ 1 := by simpa using hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp
    · norm_num [rudinShapiroSum_one]
  | succ m ih =>
    have hb : (2 : ℤ) ^ (m + 2) - 1 = 2 * ((2 : ℤ) ^ (m + 1) - 1) + 1 := by
      rw [pow_succ' (2 : ℤ) (m + 1)]; ring
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [pow_succ' 4 m, rudinShapiroSum_four_mul, abs_mul, show |(2 : ℤ)| = 2 by rfl]
      linarith [ih (le_refl (4 ^ m))]
    · have hk : n / 4 < 4 ^ m := by rw [pow_succ' 4 m] at hlt; omega
      have hk0 := ih hk.le
      have hk1 := ih (Nat.succ_le_of_lt hk)
      have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
      obtain hmod | hmod | hmod | hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      · rw [show n = 4 * (n / 4) by omega, rudinShapiroSum_four_mul, abs_mul,
          show |(2 : ℤ)| = 2 by rfl]
        linarith
      · rw [show n = 4 * (n / 4) + 1 by omega, rudinShapiroSum_four_mul_add_one]
        linarith [abs_add_le (rudinShapiroSum (n / 4)) (rudinShapiroSum (n / 4 + 1))]
      · rw [show n = 4 * (n / 4) + 2 by omega, rudinShapiroSum_four_mul_add_two, abs_mul,
          show |(2 : ℤ)| = 2 by rfl]
        linarith
      · rw [show n = 4 * (n / 4) + 3 by omega, rudinShapiroSum_four_mul_add_three]
        have hsign : |(-1 : ℤ) ^ (n / 4) * rudinShapiroSign (n / 4)| = 1 := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_rudinShapiroSign]
        have htri := abs_add_le (2 * rudinShapiroSum (n / 4 + 1))
          ((-1 : ℤ) ^ (n / 4) * rudinShapiroSign (n / 4))
        rw [abs_mul, show |(2 : ℤ)| = 2 by rfl, hsign] at htri
        linarith

/-- **Sharp base-`4` Rudin–Shapiro envelope** for `T(n)`: for every `m : ℕ` and `n ≤ 4 ^ m`,
`|T(n)| ≤ 2 ^ (m + 1) - 1`. -/
theorem abs_rudinShapiroAltSum_le_of_le_four_pow {m n : ℕ} (hn : n ≤ 4 ^ m) :
    |rudinShapiroAltSum n| ≤ (2 : ℤ) ^ (m + 1) - 1 := by
  induction m generalizing n with
  | zero =>
    have hn1 : n ≤ 1 := by simpa using hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp
    · norm_num [rudinShapiroAltSum_succ]
  | succ m ih =>
    have hb : (2 : ℤ) ^ (m + 2) - 1 = 2 * ((2 : ℤ) ^ (m + 1) - 1) + 1 := by
      rw [pow_succ' (2 : ℤ) (m + 1)]; ring
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [pow_succ' 4 m, rudinShapiroAltSum_four_mul, abs_mul, show |(2 : ℤ)| = 2 by rfl]
      linarith [ih (le_refl (4 ^ m))]
    · have hk : n / 4 < 4 ^ m := by rw [pow_succ' 4 m] at hlt; omega
      have hk0 := ih hk.le
      have hk1 := ih (Nat.succ_le_of_lt hk)
      have hdiv : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
      obtain hmod | hmod | hmod | hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      · rw [show n = 4 * (n / 4) by omega, rudinShapiroAltSum_four_mul, abs_mul,
          show |(2 : ℤ)| = 2 by rfl]
        linarith
      · rw [show n = 4 * (n / 4) + 1 by omega, rudinShapiroAltSum_four_mul_add_one]
        have htri := abs_add_le (2 * rudinShapiroAltSum (n / 4)) (rudinShapiroSign (n / 4))
        rw [abs_mul, show |(2 : ℤ)| = 2 by rfl, abs_rudinShapiroSign] at htri
        linarith
      · rw [show n = 4 * (n / 4) + 2 by omega, rudinShapiroAltSum_four_mul_add_two, abs_mul,
          show |(2 : ℤ)| = 2 by rfl]
        linarith
      · rw [show n = 4 * (n / 4) + 3 by omega, rudinShapiroAltSum_four_mul_add_three]
        linarith [abs_add_le (rudinShapiroAltSum (n / 4)) (rudinShapiroAltSum (n / 4 + 1))]

private lemma exists_four_pow_lt_and_le : ∀ {n : ℕ}, 2 ≤ n → ∃ m : ℕ, 4 ^ m < n ∧ n ≤ 4 ^ (m + 1)
  | 2, _ => ⟨0, by decide, by decide⟩
  | n + 3, _ => by
    obtain ⟨m, hlt, hle⟩ := exists_four_pow_lt_and_le (n := n + 2) (by omega)
    by_cases hnext : n + 3 ≤ 4 ^ (m + 1)
    · exact ⟨m, by omega, hnext⟩
    · have heq : n + 2 = 4 ^ (m + 1) := by omega
      refine ⟨m + 1, by omega, ?_⟩
      have hpos : 0 < 4 ^ (m + 1) := by positivity
      rw [pow_succ' 4 (m + 1)]
      omega

private lemma sq_le_sixteen_mul_of_envelope {F : ℕ → ℤ} (h0 : F 0 = 0)
    (henv : ∀ m n : ℕ, n ≤ 4 ^ m → |F n| ≤ (2 : ℤ) ^ (m + 1) - 1) (n : ℕ) :
    F n ^ 2 ≤ 16 * (n : ℤ) := by
  rcases n with _ | _ | k
  · simp [h0]
  · have h1 : |F 1| ≤ 1 := by simpa using henv 0 1 le_rfl
    have hsq1 : F 1 ^ 2 ≤ 1 ^ 2 := by
      rw [← sq_abs (F 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    exact hsq1.trans (by norm_num)
  · obtain ⟨m, hlt, hle⟩ := exists_four_pow_lt_and_le (n := k + 2) (by omega)
    have hbound : |F (k + 2)| ≤ 4 * (2 : ℤ) ^ m := by
      have hm := henv (m + 1) (k + 2) hle
      have hpow : (2 : ℤ) ^ (m + 1 + 1) = 4 * (2 : ℤ) ^ m := by
        rw [pow_succ' (2 : ℤ) (m + 1), pow_succ' (2 : ℤ) m, ← mul_assoc]; norm_num
      linarith
    have hsq1 : F (k + 2) ^ 2 ≤ (4 * (2 : ℤ) ^ m) ^ 2 := by
      rw [← sq_abs (F (k + 2))]
      exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
    have h4 : ((2 : ℤ) ^ m) ^ 2 = ((4 ^ m : ℕ) : ℤ) := by
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have h4le : ((4 ^ m : ℕ) : ℤ) ≤ ((k + 2 : ℕ) : ℤ) := by exact_mod_cast hlt.le
    calc
      F (k + 2) ^ 2 ≤ (4 * (2 : ℤ) ^ m) ^ 2 := hsq1
      _ = 16 * ((2 : ℤ) ^ m) ^ 2 := by ring
      _ = 16 * ((4 ^ m : ℕ) : ℤ) := by rw [h4]
      _ ≤ 16 * ((k + 2 : ℕ) : ℤ) := by linarith

/-- **Universal Rudin–Shapiro square-root cancellation bound** for `S(n)`: `S(n) ^ 2 ≤ 16 * n` for
all `n : ℕ`. -/
theorem rudinShapiroSum_sq_le (n : ℕ) : rudinShapiroSum n ^ 2 ≤ 16 * (n : ℤ) :=
  sq_le_sixteen_mul_of_envelope rudinShapiroSum_zero
    (fun _ _ hn ↦ abs_rudinShapiroSum_le_of_le_four_pow hn) n

/-- **Universal Rudin–Shapiro square-root cancellation bound** for `T(n)`: `T(n) ^ 2 ≤ 16 * n` for
all `n : ℕ`. -/
theorem rudinShapiroAltSum_sq_le (n : ℕ) : rudinShapiroAltSum n ^ 2 ≤ 16 * (n : ℤ) :=
  sq_le_sixteen_mul_of_envelope rudinShapiroAltSum_zero
    (fun _ _ hn ↦ abs_rudinShapiroAltSum_le_of_le_four_pow hn) n

end RudinShapiroDiscrepancy

/-! ### Regular paperfolding sequence and its `2`-kernel -/

/-- The **regular paperfolding sequence** `p_PF : ℕ → Bool` (`0`-indexed), satisfying
`p_PF(2n) = decide (n % 2 = 1)` and `p_PF(2n + 1) = p_PF(n)` for all `n : ℕ`. -/
def paperfolding (n : ℕ) : Bool :=
  if h : n % 2 = 0 then decide ((n / 2) % 2 = 1) else paperfolding (n / 2)

/-- Unfolded binary-step equation for `paperfolding`. -/
theorem paperfolding_def (n : ℕ) :
    paperfolding n = if n % 2 = 0 then decide ((n / 2) % 2 = 1) else paperfolding (n / 2) := by
  conv_lhs => rw [paperfolding.eq_def]
  split_ifs with h <;> rfl

/-- The `0`-th term of the regular paperfolding sequence is `false`. -/
@[simp, grind =]
theorem paperfolding_zero : paperfolding 0 = false := by
  rw [paperfolding_def]
  simp

/-- On even indices `2n`, `paperfolding (2 * n)` tests whether `n` is odd. -/
@[simp, grind =]
theorem paperfolding_two_mul (n : ℕ) : paperfolding (2 * n) = decide (n % 2 = 1) := by
  rw [paperfolding_def]
  simp

/-- On odd indices `2n + 1`, `paperfolding` satisfies the self-similarity `p_PF(2n + 1) = p_PF(n)`.
-/
@[simp, grind =]
theorem paperfolding_two_mul_add_one (n : ℕ) : paperfolding (2 * n + 1) = paperfolding n := by
  rw [paperfolding_def]
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

/-- The `1`-st term of the regular paperfolding sequence is `false`. -/
@[simp, grind =]
theorem paperfolding_one : paperfolding 1 = false := by
  simpa using paperfolding_two_mul_add_one 0

/-- Every index divisible by `4` has paperfolding value `false`. -/
@[simp, grind =]
theorem paperfolding_four_mul (n : ℕ) : paperfolding (4 * n) = false := by
  rw [show 4 * n = 2 * (2 * n) by ring, paperfolding_two_mul]
  simp

/-- Every index congruent to `2` modulo `4` has paperfolding value `true`. -/
@[simp, grind =]
theorem paperfolding_four_mul_add_two (n : ℕ) : paperfolding (4 * n + 2) = true := by
  rw [show 4 * n + 2 = 2 * (2 * n + 1) by ring, paperfolding_two_mul]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  simp [hmod]

/-- Appending `e` trailing `1`-bits in binary preserves `paperfolding`:
`paperfolding (2 ^ e * x + (2 ^ e - 1)) = paperfolding x`. -/
@[simp, grind =]
theorem paperfolding_two_pow_mul_add_pred (e x : ℕ) :
    paperfolding (2 ^ e * x + (2 ^ e - 1)) = paperfolding x := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    have hpos : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hrewrite : 2 ^ (e + 1) * x + (2 ^ (e + 1) - 1) = 2 ^ e * (2 * x + 1) + (2 ^ e - 1) := by
      rw [pow_succ 2 e]
      zify [hpos, show 1 ≤ 2 ^ e * 2 by omega]
      ring
    rw [hrewrite, ih (2 * x + 1), paperfolding_two_mul_add_one]

/-- The `2`-kernel of `paperfolding` consists of the four sequences `paperfolding`,
`n ↦ decide (n % 2 = 1)`, `fun _ ↦ false`, and `fun _ ↦ true`. -/
theorem kernel_paperfolding :
    kernel 2 paperfolding =
      {paperfolding, (fun n ↦ decide (n % 2 = 1)), (fun _ ↦ false), (fun _ ↦ true)} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine kernel_subset_of_mem_of_forall (by simp) ?_
    rintro b (rfl | rfl | rfl | rfl) d hd
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · right; left; funext n; simp
      · left; funext n; exact paperfolding_two_mul_add_one n
    · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
      · right; right; left; funext n; simp
      · right; right; right; funext n
        have hmod : (2 * n + 1) % 2 = 1 := by omega
        simp [hmod]
    · right; right; left; rfl
    · right; right; right; rfl
  · rintro b (rfl | rfl | rfl | rfl)
    · exact self_mem_kernel 2 paperfolding
    · rw [mem_kernel]
      exact ⟨1, 0, by decide, funext fun n ↦ (paperfolding_two_mul n).symm⟩
    · rw [mem_kernel]
      refine ⟨2, 0, by decide, funext fun n ↦ ?_⟩
      rw [show 2 ^ 2 * n + 0 = 4 * n by ring, paperfolding_four_mul]
    · rw [mem_kernel]
      refine ⟨2, 2, by decide, funext fun n ↦ ?_⟩
      rw [show 2 ^ 2 * n + 2 = 4 * n + 2 by ring, paperfolding_four_mul_add_two]

/-- The `2`-kernel of `paperfolding` has cardinality `4`. -/
theorem ncard_kernel_paperfolding : (kernel 2 paperfolding).ncard = 4 := by
  rw [kernel_paperfolding]
  have hp2 : paperfolding 2 = true := by simpa using paperfolding_two_mul 1
  rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
    Set.ncard_singleton]
  · intro h
    have h0 := congrFun (Set.mem_singleton_iff.mp h) 0; simp at h0
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h)
    · have h1 := congrFun h 1; simp at h1
    · have h0 := congrFun h 0; simp at h0
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (h | h | h)
    · have h1 := congrFun h 1; simp at h1
    · have h2 := congrFun h 2; simp [hp2] at h2
    · have h0 := congrFun h 0; simp at h0

/-- The regular paperfolding sequence is `2`-automatic. -/
theorem isAutomatic_paperfolding : IsAutomatic 2 paperfolding := by
  refine isAutomatic_of_finite_kernel le_rfl ?_
  rw [kernel_paperfolding]
  exact (((Set.finite_singleton _).insert _).insert _).insert _

/-! ### Non-eventual-periodicity and Cobham base dependence -/

private lemma two_pow_ne_pow_of_odd {b m n : ℕ} (hm : 0 < m) (hodd : Odd b) :
    2 ^ m ≠ b ^ n := fun hpow ↦ by
  have heven : Even (2 ^ m) := even_two.pow_of_ne_zero hm.ne'
  rw [hpow] at heven
  exact (Nat.not_even_iff_odd.mpr hodd.pow) heven

private lemma exists_eq_two_pow_mul_odd_of_pos {p : ℕ} (hp : 0 < p) :
    ∃ e q : ℕ, Odd q ∧ p = 2 ^ e * q := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    rcases Nat.even_or_odd p with ⟨k, rfl⟩ | hodd
    · have hk : 0 < k := by omega
      obtain ⟨e, q, hq, hk_eq⟩ := ih k (by omega) hk
      exact ⟨e + 1, q, hq, by rw [← two_mul, hk_eq, pow_succ', mul_assoc]⟩
    · exact ⟨0, p, hodd, by simp⟩

/-- The Rudin–Shapiro sequence is not eventually periodic. -/
theorem not_eventually_periodic_rudinShapiro :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → rudinShapiro (n + p) = rudinShapiro n := by
  rintro ⟨N, p, hp, hper⟩
  let M : ℕ := N + p + 1
  have hM : N + p < 2 ^ M := (Nat.lt_succ_self (N + p)).trans Nat.lt_two_pow_self
  obtain ⟨s, hsp⟩ : ∃ s : ℕ, s + p = 2 ^ M :=
    ⟨2 ^ M - p, Nat.sub_add_cancel ((Nat.le_add_left p N).trans hM.le)⟩
  have hsN : N ≤ s := by omega
  have hsM : s < 2 ^ M := by omega
  have hrp : 2 ^ M + s + p = 2 ^ (M + 1) := by
    rw [add_assoc, hsp, pow_succ 2 M, mul_two]
  have hrp2 : 2 ^ (M + 1) + 2 ^ M + s + p = 2 ^ (M + 2) := by
    rw [add_assoc (2 ^ (M + 1)) (2 ^ M) s, add_assoc (2 ^ (M + 1)) _ p, hrp,
      pow_succ 2 (M + 1), mul_two]
  have h1 : rudinShapiro (2 ^ M + s) = false := by
    have h := hper (2 ^ M + s) (hsN.trans (Nat.le_add_left s (2 ^ M)))
    rw [hrp, rudinShapiro_two_pow] at h
    exact h.symm
  have h2 : rudinShapiro (2 ^ (M + 1) + 2 ^ M + s) = false := by
    have h := hper (2 ^ (M + 1) + 2 ^ M + s) (by omega)
    rw [hrp2, rudinShapiro_two_pow] at h
    exact h.symm
  rw [rudinShapiro_two_pow_succ_add_two_pow_add hsM, h1] at h2
  simp at h2

/-- By Cobham's theorem, `rudinShapiro` is not `b`-automatic in any base `b ≥ 2` that is
multiplicatively independent of `2`. -/
theorem not_isAutomatic_rudinShapiro_of_mulIndep {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    (hind : ∀ m n, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) : ¬ IsAutomatic b rudinShapiro := fun hb_auto ↦
  not_eventually_periodic_rudinShapiro
    (isAutomatic_rudinShapiro.exists_periodic_tail le_rfl hb hind hb_auto)

/-- In particular, `rudinShapiro` is not `b`-automatic in any odd base `b ≥ 3`. -/
theorem not_isAutomatic_rudinShapiro_of_odd {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) :
    ¬ IsAutomatic b rudinShapiro :=
  not_isAutomatic_rudinShapiro_of_mulIndep (Nat.le_of_succ_le hb) fun _ _ hm _ ↦
    two_pow_ne_pow_of_odd hm hodd

/-- The regular paperfolding sequence is not eventually periodic. -/
theorem not_eventually_periodic_paperfolding :
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → paperfolding (n + p) = paperfolding n := by
  rintro ⟨N, p, hp, hper⟩
  obtain ⟨e, q, hq, hp_eq⟩ := exists_eq_two_pow_mul_odd_of_pos hp
  let j : ℕ := N + 1
  let n₀ : ℕ := 4 * j * p + (2 ^ e - 1)
  have hjN : N ≤ 4 * j * p := by
    have h1 : N + 1 ≤ 4 * j := by omega
    exact (Nat.le_succ N).trans (h1.trans (Nat.le_mul_of_pos_right _ hp))
  have hn₀N : N ≤ n₀ := hjN.trans (Nat.le_add_right _ _)
  have hper1 : paperfolding (n₀ + p) = paperfolding n₀ := hper n₀ hn₀N
  have hper2 : paperfolding (n₀ + 2 * p) = paperfolding n₀ := by
    rw [show n₀ + 2 * p = (n₀ + p) + p by ring, hper (n₀ + p) (hn₀N.trans (Nat.le_add_right _ _)),
      hper1]
  have hval0 : paperfolding n₀ = false := by
    have heq : n₀ = 2 ^ e * (2 * (2 * (j * q))) + (2 ^ e - 1) := by
      change 4 * j * p + (2 ^ e - 1) = 2 ^ e * (2 * (2 * (j * q))) + (2 ^ e - 1)
      rw [hp_eq]; ring
    rw [heq, paperfolding_two_pow_mul_add_pred, paperfolding_two_mul]
    simp
  have hval2 : paperfolding (n₀ + 2 * p) = true := by
    have heq : n₀ + 2 * p = 2 ^ e * (2 * ((2 * j + 1) * q)) + (2 ^ e - 1) := by
      change 4 * j * p + (2 ^ e - 1) + 2 * p = 2 ^ e * (2 * ((2 * j + 1) * q)) + (2 ^ e - 1)
      rw [hp_eq]; ring
    have hodd_prod : Odd ((2 * j + 1) * q) := (odd_two_mul_add_one j).mul hq
    rw [heq, paperfolding_two_pow_mul_add_pred, paperfolding_two_mul, Nat.odd_iff.mp hodd_prod]
    rfl
  rw [hval0, hval2] at hper2
  exact Bool.false_ne_true hper2.symm

/-- By Cobham's theorem, `paperfolding` is not `b`-automatic in any base `b ≥ 2` that is
multiplicatively independent of `2`. -/
theorem not_isAutomatic_paperfolding_of_mulIndep {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    (hind : ∀ m n, 0 < m → 0 < n → 2 ^ m ≠ b ^ n) : ¬ IsAutomatic b paperfolding := fun hb_auto ↦
  not_eventually_periodic_paperfolding
    (isAutomatic_paperfolding.exists_periodic_tail le_rfl hb hind hb_auto)

/-- In particular, `paperfolding` is not `b`-automatic in any odd base `b ≥ 3`. -/
theorem not_isAutomatic_paperfolding_of_odd {b : ℕ} [NeZero b] (hb : 3 ≤ b) (hodd : Odd b) :
    ¬ IsAutomatic b paperfolding :=
  not_isAutomatic_paperfolding_of_mulIndep (Nat.le_of_succ_le hb) fun _ _ hm _ ↦
    two_pow_ne_pow_of_odd hm hodd

end TauCeti
