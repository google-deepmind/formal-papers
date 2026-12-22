module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.Polynomial.GaussLemma

import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic

/-!
# Binary Exponentiation, Lamé's Euclidean Bound, Incremental CRT, and Gauss's Lemma GCD

This module formalizes fundamental integer and polynomial algorithms from algorithmic number
theory under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Right-to-left binary exponentiation** (`PaperLib.Computability.rtlBinaryPow`,
   `PaperLib.Computability.rtlBinaryPowSteps`): computes `a ^ e` in any monoid `M` in
   `⌊log₂ e⌋ + 1` squaring-and-multiplication steps, specializing to modular exponentiation in
   `ZMod n`.
2. **Lamé's theorem on the Euclidean algorithm** (`PaperLib.Computability.euclidSteps`): exact
   step count `k` on consecutive Fibonacci inputs `(F_{k+2}, F_{k+1})`, Fibonacci lower bound
   `F_{k+1} ≤ b` for all `0 < b ≤ a`, and matching golden-ratio logarithmic upper and worst-case
   lower bounds `euclidSteps a b ≤ log_φ(b) + 1` and
   `log_φ(F_{k+1}) ≤ euclidSteps F_{k+2} F_{k+1}`.
3. **Unrestricted extended Euclidean algorithm** (`PaperLib.Computability.unrestrictedExtGcd`):
   lifts any restricted Bézout subroutine accepting only `0 ≤ b ≤ a` to all signed integer
   pairs `(a, b)`.
4. **Incremental Chinese Remainder Theorem** (`PaperLib.Computability.incrementalCRT`,
   `PaperLib.Computability.listIncrementalCRT`): iterative pairwise and multi-modulus CRT
   reconstruction in `[0, ∏ nᵢ)` with uniqueness modulo `∏ nᵢ`.
5. **Gauss's lemma polynomial GCD** (`PaperLib.Computability.intPolyGcdFromRat`,
   `PaperLib.Computability.intPolyGcd_spec_of_ratGcd`): lifts any rational polynomial GCD over
   `ℚ[X]` and the integer content GCD to an exact GCD over `ℤ[X]`.

## Main definitions

* `PaperLib.Computability.rtlBinaryPowAux`, `PaperLib.Computability.rtlBinaryPow`,
  `PaperLib.Computability.rtlBinaryPowSteps`.
* `PaperLib.Computability.euclidSteps`.
* `PaperLib.Computability.IsRestrictedExtGcd`, `PaperLib.Computability.unrestrictedExtGcd`,
  `PaperLib.Computability.natRestrictedExtGcd`.
* `PaperLib.Computability.incrementalCRT`, `PaperLib.Computability.listIncrementalCRT`.
* `PaperLib.Computability.intPolyGcdFromRat`.

## Main results

* `PaperLib.Computability.rtlBinaryPow_eq_pow`,
  `PaperLib.Computability.rtlBinaryPowSteps_eq_log_add_one`,
  `PaperLib.Computability.rtlBinaryPow_zmod_val`.
* `PaperLib.Computability.euclidSteps_fib`, `PaperLib.Computability.fib_le_of_euclidSteps`,
  `PaperLib.Computability.euclidSteps_le_log_goldenRatio`,
  `PaperLib.Computability.log_goldenRatio_le_euclidSteps_fib`.
* `PaperLib.Computability.unrestrictedExtGcd_spec`.
* `PaperLib.Computability.incrementalCRT_modEq_left`,
  `PaperLib.Computability.incrementalCRT_modEq_right`,
  `PaperLib.Computability.incrementalCRT_mem_Ico`,
  `PaperLib.Computability.incrementalCRT_unique`,
  `PaperLib.Computability.listIncrementalCRT_spec`.
* `PaperLib.Computability.intPolyGcd_spec_of_ratGcd`,
  `PaperLib.Computability.intPolyGcdFromRat_spec`.

## References

* D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*, 2nd ed.,
  Addison-Wesley, Reading, Mass., 1981.
* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, DOI `10.1017/cbo9781139856065`.
* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, 2nd ed., Cambridge
  University Press, 2008, DOI `10.1017/cbo9780511814549`.
* Andres M. Salazar, *Exact Formulas for Coprime Representations of Even Integers Avoiding a
  Prime*, arXiv:2604.02386 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

open Polynomial

/-! ### Right-to-Left Binary Exponentiation -/

/-- Auxiliary accumulator loop for right-to-left binary exponentiation in a monoid `M`. -/
@[expose] def rtlBinaryPowAux {M : Type*} [Monoid M] (acc base : M) : ℕ → M
  | 0 => acc
  | e + 1 =>
    let n := e + 1
    if n % 2 = 1 then
      rtlBinaryPowAux (acc * base) (base * base) (n / 2)
    else
      rtlBinaryPowAux acc (base * base) (n / 2)
termination_by e => e
decreasing_by all_goals omega

/-- Right-to-left binary exponentiation computing `a ^ e` in any monoid `M`. -/
def rtlBinaryPow {M : Type*} [Monoid M] (a : M) (e : ℕ) : M :=
  rtlBinaryPowAux 1 a e

lemma rtlBinaryPow_def {M : Type*} [Monoid M] (a : M) (e : ℕ) :
    rtlBinaryPow a e = rtlBinaryPowAux 1 a e := by
  rw [rtlBinaryPow]

/-- Number of loop iterations executed by `rtlBinaryPow a e`. -/
@[expose] def rtlBinaryPowSteps : ℕ → ℕ
  | 0 => 0
  | e + 1 => 1 + rtlBinaryPowSteps ((e + 1) / 2)
termination_by e => e
decreasing_by omega

@[simp]
lemma rtlBinaryPowSteps_zero : rtlBinaryPowSteps 0 = 0 := by
  rw [rtlBinaryPowSteps]

lemma rtlBinaryPowSteps_of_pos {e : ℕ} (he : 0 < e) :
    rtlBinaryPowSteps e = 1 + rtlBinaryPowSteps (e / 2) := by
  cases e with
  | zero => omega
  | succ k => rw [rtlBinaryPowSteps]

/-- Loop invariant of `rtlBinaryPowAux`. -/
theorem rtlBinaryPowAux_eq {M : Type*} [Monoid M] (acc base : M) (e : ℕ) :
    rtlBinaryPowAux acc base e = acc * base ^ e := by
  induction e using Nat.strong_induction_on generalizing acc base with
  | ind n ih =>
    cases n with
    | zero =>
      rw [rtlBinaryPowAux, pow_zero, mul_one]
    | succ k =>
      rw [rtlBinaryPowAux]
      dsimp only
      have hlt : (k + 1) / 2 < k + 1 := by omega
      have _hdiv : 2 * ((k + 1) / 2) + (k + 1) % 2 = k + 1 := Nat.div_add_mod (k + 1) 2
      split_ifs with hodd
      · rw [ih _ hlt]
        have hexp : base ^ (k + 1) = base * (base * base) ^ ((k + 1) / 2) := by
          rw [← sq, ← pow_mul, ← pow_succ']
          congr 1
          omega
        rw [mul_assoc, ← hexp]
      · rw [ih _ hlt]
        have hexp : base ^ (k + 1) = (base * base) ^ ((k + 1) / 2) := by
          rw [← sq, ← pow_mul]
          congr 1
          omega
        rw [← hexp]

/-- Right-to-left binary exponentiation equals `a ^ e` in every monoid. -/
@[simp]
theorem rtlBinaryPow_eq_pow {M : Type*} [Monoid M] (a : M) (e : ℕ) :
    rtlBinaryPow a e = a ^ e := by
  rw [rtlBinaryPow_def, rtlBinaryPowAux_eq, one_mul]

/-- For every positive exponent `e`, `rtlBinaryPow` performs exactly `⌊log₂ e⌋ + 1`
iterations. -/
theorem rtlBinaryPowSteps_eq_log_add_one {e : ℕ} (he : 0 < e) :
    rtlBinaryPowSteps e = Nat.log 2 e + 1 := by
  induction e using Nat.strong_induction_on with
  | ind n ih =>
    rw [rtlBinaryPowSteps_of_pos he]
    by_cases h1 : n = 1
    · subst h1
      simp
    · have h2 : 2 ≤ n := by omega
      have hdiv_pos : 0 < n / 2 := by omega
      have hdiv_lt : n / 2 < n := by omega
      rw [ih (n / 2) hdiv_lt hdiv_pos, Nat.log_of_one_lt_of_le (by omega) h2]
      omega

/-- Modular exponentiation specialization: `rtlBinaryPow` in `ZMod n` computes `a ^ e mod n`. -/
theorem rtlBinaryPow_zmod_val {n : ℕ} (hn : 0 < n) (a e : ℕ) :
    ZMod.val (rtlBinaryPow (a : ZMod n) e) = a ^ e % n := by
  have : NeZero n := ⟨by omega⟩
  rw [rtlBinaryPow_eq_pow, ← Nat.cast_pow, ZMod.val_natCast]

/-! ### Euclidean Algorithm Step Count and Lamé's Theorem -/

/-- Number of Euclidean division steps executed on `(a, b)` until the second argument is `0`. -/
@[expose] def euclidSteps (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => 1 + euclidSteps (b + 1) (a % (b + 1))
termination_by b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

@[simp]
lemma euclidSteps_zero (a : ℕ) : euclidSteps a 0 = 0 := by
  rw [euclidSteps]

lemma euclidSteps_of_pos (a : ℕ) {b : ℕ} (hb : 0 < b) :
    euclidSteps a b = 1 + euclidSteps b (a % b) := by
  cases b with
  | zero => omega
  | succ k => rw [euclidSteps]

/-- For every `k ≥ 2`, `F_{k+2} mod F_{k+1} = F_k`. -/
theorem fib_add_two_mod_fib_add_one {k : ℕ} (hk : 2 ≤ k) :
    Nat.fib (k + 2) % Nat.fib (k + 1) = Nat.fib k := by
  rw [Nat.fib_add_two, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (Nat.fib_lt_fib_succ hk)

/-- Consecutive Fibonacci numbers `(F_{k+2}, F_{k+1})` trigger exactly `k` Euclidean steps
for every `k ≥ 1`. -/
theorem euclidSteps_fib {k : ℕ} (hk : 1 ≤ k) :
    euclidSteps (Nat.fib (k + 2)) (Nat.fib (k + 1)) = k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp [Nat.fib_add_two, euclidSteps_of_pos]
    | succ r =>
      have hpos : 0 < Nat.fib (r + 1 + 1 + 1) := Nat.fib_pos.mpr (by omega)
      rw [euclidSteps_of_pos _ hpos, fib_add_two_mod_fib_add_one (by omega), ih (by omega)]
      omega

/-- **Lamé's Fibonacci lower bound**: if `0 < b ≤ a` and `k = euclidSteps a b`, then
`F_{k+1} ≤ b`, and whenever `b < a`, also `F_{k+2} ≤ a`. -/
theorem fib_le_of_euclidSteps {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    Nat.fib (euclidSteps a b + 1) ≤ b ∧ (b < a → Nat.fib (euclidSteps a b + 2) ≤ a) := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rw [euclidSteps_of_pos a hb]
    by_cases hrem : a % b = 0
    · rw [hrem, euclidSteps_zero]
      simp only [add_zero, zero_add, Nat.fib_add_two, Nat.fib_zero, Nat.fib_one]
      refine ⟨by omega, fun hlt ↦ by omega⟩
    · have hrpos : 0 < a % b := Nat.pos_of_ne_zero hrem
      have hrlt : a % b < b := Nat.mod_lt a hb
      have hrec := ih (a % b) hrlt hrpos (le_of_lt hrlt)
      have hb_ge : Nat.fib (euclidSteps b (a % b) + 2) ≤ b := hrec.2 hrlt
      have _hr_ge : Nat.fib (euclidSteps b (a % b) + 1) ≤ a % b := hrec.1
      have hstep : 1 + euclidSteps b (a % b) + 1 = euclidSteps b (a % b) + 2 := by omega
      have hstep2 : 1 + euclidSteps b (a % b) + 2 = euclidSteps b (a % b) + 3 := by omega
      refine ⟨by rwa [hstep], fun _hlt ↦ ?_⟩
      rw [hstep2, show euclidSteps b (a % b) + 3 = (euclidSteps b (a % b) + 1) + 2 by omega,
        Nat.fib_add_two, show euclidSteps b (a % b) + 1 + 1 = euclidSteps b (a % b) + 2 by omega]
      have hq : 1 ≤ a / b := Nat.div_pos hba hb
      have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
      have hmul : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b (by omega)
      omega

/-- Exponential lower bound `φ ^ k ≤ F_{k+2}` for all `k : ℕ`. -/
theorem goldenRatio_pow_le_fib (k : ℕ) : Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Nat.fib_two]
    | 1 =>
      rw [pow_one]
      have hlt := Real.goldenRatio_lt_two
      have hfib : (Nat.fib 3 : ℝ) = 2 := by norm_num [Nat.fib_add_two]
      linarith
    | m + 2 =>
      have hrec : Real.goldenRatio ^ (m + 2) =
          Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
        linarith [Real.goldenRatio_pow_sub_goldenRatio_pow m]
      rw [hrec, show m + 2 + 2 = (m + 2) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      linarith

/-- Exponential upper bound `F_{k+1} ≤ φ ^ k` for all `k : ℕ`. -/
theorem fib_le_goldenRatio_pow (k : ℕ) : (Nat.fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Nat.fib_one]
    | 1 =>
      rw [pow_one]
      have hgt := Real.one_lt_goldenRatio
      have hfib : (Nat.fib 2 : ℝ) = 1 := by norm_num [Nat.fib_two]
      linarith
    | m + 2 =>
      have hrec : Real.goldenRatio ^ (m + 2) =
          Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
        linarith [Real.goldenRatio_pow_sub_goldenRatio_pow m]
      rw [hrec, show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two, Nat.cast_add]
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      linarith

/-- **Lamé's logarithmic upper bound**: for all `0 < b ≤ a`, the Euclidean algorithm takes at
most `log b / log φ + 1` division steps. -/
theorem euclidSteps_le_log_goldenRatio {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    (euclidSteps a b : ℝ) ≤ Real.log b / Real.log Real.goldenRatio + 1 := by
  have hkpos : 1 ≤ euclidSteps a b := by
    rw [euclidSteps_of_pos a hb]
    omega
  have hfib : Nat.fib (euclidSteps a b + 1) ≤ b := (fib_le_of_euclidSteps hb hba).1
  have hpow : Real.goldenRatio ^ (euclidSteps a b - 1) ≤ (b : ℝ) := by
    calc
      Real.goldenRatio ^ (euclidSteps a b - 1)
          ≤ (Nat.fib (euclidSteps a b - 1 + 2) : ℝ) := goldenRatio_pow_le_fib _
      _ = (Nat.fib (euclidSteps a b + 1) : ℝ) := by
        congr 2
        omega
      _ ≤ (b : ℝ) := by exact_mod_cast hfib
  have hphi_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hlog_phi_pos : 0 < Real.log Real.goldenRatio :=
    Real.log_pos Real.one_lt_goldenRatio
  have hlog_le : Real.log (Real.goldenRatio ^ (euclidSteps a b - 1)) ≤ Real.log b :=
    Real.log_le_log (pow_pos hphi_pos _) hpow
  rw [Real.log_pow] at hlog_le
  have hdiv : ((euclidSteps a b - 1 : ℕ) : ℝ) ≤ Real.log b / Real.log Real.goldenRatio :=
    (le_div_iff₀ hlog_phi_pos).mpr hlog_le
  rw [Nat.cast_sub hkpos, Nat.cast_one] at hdiv
  linarith

/-- Worst-case tightness of Lamé's bound on consecutive Fibonacci inputs: for every `k ≥ 1`,
`euclidSteps (F_{k+2}) (F_{k+1}) = k ≥ log (F_{k+1}) / log φ`. -/
theorem log_goldenRatio_le_euclidSteps_fib {k : ℕ} (hk : 1 ≤ k) :
    Real.log (Nat.fib (k + 1)) / Real.log Real.goldenRatio ≤
      (euclidSteps (Nat.fib (k + 2)) (Nat.fib (k + 1)) : ℝ) := by
  rw [euclidSteps_fib hk]
  have hlog_phi_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hfib_pos : (0 : ℝ) < (Nat.fib (k + 1) : ℝ) := by
    exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hlog_le : Real.log (Nat.fib (k + 1)) ≤ Real.log (Real.goldenRatio ^ k) :=
    Real.log_le_log hfib_pos (fib_le_goldenRatio_pow k)
  rw [Real.log_pow] at hlog_le
  exact (div_le_iff₀ hlog_phi_pos).mpr hlog_le

/-! ### Unrestricted Extended Euclidean Algorithm -/

/-- Specification of a restricted extended Euclidean subroutine defined on pairs `0 ≤ b ≤ a`. -/
def IsRestrictedExtGcd (f : ∀ a b : ℕ, b ≤ a → ℕ × ℤ × ℤ) : Prop :=
  ∀ a b (h : b ≤ a),
    (f a b h).1 = Nat.gcd a b ∧
    (a : ℤ) * (f a b h).2.1 + (b : ℤ) * (f a b h).2.2 = (Nat.gcd a b : ℤ)

lemma isRestrictedExtGcd_def (f : ∀ a b : ℕ, b ≤ a → ℕ × ℤ × ℤ) :
    IsRestrictedExtGcd f ↔
      ∀ a b (h : b ≤ a),
        (f a b h).1 = Nat.gcd a b ∧
        (a : ℤ) * (f a b h).2.1 + (b : ℤ) * (f a b h).2.2 = (Nat.gcd a b : ℤ) :=
  Iff.rfl

/-- Lifts a restricted extended Euclidean subroutine `f` (accepting only `b ≤ a`) to all integer
pairs `(a, b)`. -/
def unrestrictedExtGcd (f : ∀ a b : ℕ, b ≤ a → ℕ × ℤ × ℤ) (a b : ℤ) :
    ℕ × ℤ × ℤ :=
  if h : b.natAbs ≤ a.natAbs then
    let res := f a.natAbs b.natAbs h
    (res.1, a.sign * res.2.1, b.sign * res.2.2)
  else
    let res := f b.natAbs a.natAbs (Nat.le_of_not_ge h)
    (res.1, a.sign * res.2.2, b.sign * res.2.1)

lemma unrestrictedExtGcd_def (f : ∀ a b : ℕ, b ≤ a → ℕ × ℤ × ℤ) (a b : ℤ) :
    unrestrictedExtGcd f a b =
      if h : b.natAbs ≤ a.natAbs then
        let res := f a.natAbs b.natAbs h
        (res.1, a.sign * res.2.1, b.sign * res.2.2)
      else
        let res := f b.natAbs a.natAbs (Nat.le_of_not_ge h)
        (res.1, a.sign * res.2.2, b.sign * res.2.1) := by
  rw [unrestrictedExtGcd]

/-- Correctness of `unrestrictedExtGcd`: given any valid restricted subroutine,
`unrestrictedExtGcd` computes `Int.gcd a b` and Bézout coefficients satisfying
`a * u + b * v = Int.gcd a b` for all integers `a, b`. -/
theorem unrestrictedExtGcd_spec {f : ∀ a b : ℕ, b ≤ a → ℕ × ℤ × ℤ}
    (hf : IsRestrictedExtGcd f) (a b : ℤ) :
    (unrestrictedExtGcd f a b).1 = Int.gcd a b ∧
    a * (unrestrictedExtGcd f a b).2.1 + b * (unrestrictedExtGcd f a b).2.2 =
      (Int.gcd a b : ℤ) := by
  have hsign : ∀ x : ℤ, x * x.sign = (x.natAbs : ℤ) := fun x ↦ by
    rcases Int.natAbs_eq x with hx | hx
    · by_cases hx0 : x = 0
      · subst hx0; simp
      · have hpos : 0 < x := by omega
        rw [Int.sign_eq_one_of_pos hpos, mul_one, ← hx]
    · by_cases hx0 : x = 0
      · subst hx0; simp
      · have hneg : x < 0 := by omega
        rw [Int.sign_eq_neg_one_of_neg hneg]
        omega
  rw [unrestrictedExtGcd_def]
  split_ifs with h
  · rcases hf a.natAbs b.natAbs h with ⟨hd, hbez⟩
    refine ⟨by simpa [Int.gcd] using hd, ?_⟩
    dsimp only
    calc
      a * (a.sign * (f a.natAbs b.natAbs h).2.1) + b * (b.sign * (f a.natAbs b.natAbs h).2.2)
          = (a * a.sign) * (f a.natAbs b.natAbs h).2.1 +
              (b * b.sign) * (f a.natAbs b.natAbs h).2.2 := by ring
      _ = (a.natAbs : ℤ) * (f a.natAbs b.natAbs h).2.1 +
            (b.natAbs : ℤ) * (f a.natAbs b.natAbs h).2.2 := by rw [hsign a, hsign b]
      _ = (Nat.gcd a.natAbs b.natAbs : ℤ) := hbez
      _ = (Int.gcd a b : ℤ) := rfl
  · rcases hf b.natAbs a.natAbs (Nat.le_of_not_ge h) with ⟨hd, hbez⟩
    refine ⟨by simpa [Int.gcd, Nat.gcd_comm] using hd, ?_⟩
    dsimp only
    calc
      a * (a.sign * (f b.natAbs a.natAbs (Nat.le_of_not_ge h)).2.2) +
          b * (b.sign * (f b.natAbs a.natAbs (Nat.le_of_not_ge h)).2.1)
          = (b * b.sign) * (f b.natAbs a.natAbs (Nat.le_of_not_ge h)).2.1 +
              (a * a.sign) * (f b.natAbs a.natAbs (Nat.le_of_not_ge h)).2.2 := by ring
      _ = (b.natAbs : ℤ) * (f b.natAbs a.natAbs (Nat.le_of_not_ge h)).2.1 +
            (a.natAbs : ℤ) * (f b.natAbs a.natAbs (Nat.le_of_not_ge h)).2.2 := by
          rw [hsign a, hsign b]
      _ = (Nat.gcd b.natAbs a.natAbs : ℤ) := hbez
      _ = (Int.gcd a b : ℤ) := by rw [Nat.gcd_comm]; rfl

/-- Standard restricted extended Euclidean subroutine built from `Nat.gcd`, `Nat.gcdA`,
`Nat.gcdB`. -/
def natRestrictedExtGcd (a b : ℕ) (_ : b ≤ a) : ℕ × ℤ × ℤ :=
  (Nat.gcd a b, Nat.gcdA a b, Nat.gcdB a b)

/-- Definitional unfolding of `natRestrictedExtGcd`. -/
lemma natRestrictedExtGcd_def (a b : ℕ) (h : b ≤ a) :
    natRestrictedExtGcd a b h = (Nat.gcd a b, Nat.gcdA a b, Nat.gcdB a b) := by
  rw [natRestrictedExtGcd]

/-- Positive and negative witnesses for `IsRestrictedExtGcd`. -/
private theorem exists_isRestrictedExtGcd_witness :
    IsRestrictedExtGcd natRestrictedExtGcd ∧
    ¬ IsRestrictedExtGcd (fun _ _ _ ↦ (0, 0, 0)) := by
  refine ⟨fun a b _ ↦ ⟨rfl, (Nat.gcd_eq_gcd_ab a b).symm⟩, fun hbad ↦ ?_⟩
  have h1 := (hbad 1 1 (le_refl 1)).1
  norm_num at h1

/-! ### Incremental Chinese Remainder Theorem -/

/-- Incremental two-modulus CRT step computing `r₁ + n₁ * (((r₂ - r₁) * s) % n₂)`, where
`n₁ * s + n₂ * t = gcd(n₁, n₂)`. -/
def incrementalCRT (n₁ n₂ : ℕ) (r₁ r₂ : ℤ) : ℤ :=
  r₁ + (n₁ : ℤ) * (((r₂ - r₁) * Nat.gcdA n₁ n₂) % (n₂ : ℤ))

lemma incrementalCRT_def (n₁ n₂ : ℕ) (r₁ r₂ : ℤ) :
    incrementalCRT n₁ n₂ r₁ r₂ =
      r₁ + (n₁ : ℤ) * (((r₂ - r₁) * Nat.gcdA n₁ n₂) % (n₂ : ℤ)) := by
  rw [incrementalCRT]

/-- The incremental CRT output is congruent to `r₁` modulo `n₁`. -/
theorem incrementalCRT_modEq_left (n₁ n₂ : ℕ) (r₁ r₂ : ℤ) :
    incrementalCRT n₁ n₂ r₁ r₂ ≡ r₁ [ZMOD n₁] := by
  rw [incrementalCRT_def, Int.modEq_iff_dvd]
  exact ⟨-(((r₂ - r₁) * Nat.gcdA n₁ n₂) % (n₂ : ℤ)), by ring⟩

/-- When `n₁` and `n₂` are coprime, the incremental CRT output is congruent to `r₂`
modulo `n₂`. -/
theorem incrementalCRT_modEq_right {n₁ n₂ : ℕ} (hcop : Nat.Coprime n₁ n₂)
    (r₁ r₂ : ℤ) :
    incrementalCRT n₁ n₂ r₁ r₂ ≡ r₂ [ZMOD n₂] := by
  rw [incrementalCRT_def]
  have hbez : (n₁ : ℤ) * Nat.gcdA n₁ n₂ + (n₂ : ℤ) * Nat.gcdB n₁ n₂ = 1 := by
    have h := (Nat.gcd_eq_gcd_ab n₁ n₂).symm
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have hmod1 :
      ((r₂ - r₁) * Nat.gcdA n₁ n₂) % (n₂ : ℤ) ≡
        (r₂ - r₁) * Nat.gcdA n₁ n₂ [ZMOD n₂] :=
    Int.mod_modEq _ _
  have hmod2 :
      r₁ + (n₁ : ℤ) * (((r₂ - r₁) * Nat.gcdA n₁ n₂) % (n₂ : ℤ)) ≡
        r₁ + (n₁ : ℤ) * ((r₂ - r₁) * Nat.gcdA n₁ n₂) [ZMOD n₂] :=
    (hmod1.mul_left (n₁ : ℤ)).add_left r₁
  refine hmod2.trans ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨(r₂ - r₁) * Nat.gcdB n₁ n₂, ?_⟩
  have h1 : (n₁ : ℤ) * Nat.gcdA n₁ n₂ = 1 - (n₂ : ℤ) * Nat.gcdB n₁ n₂ := by linarith
  calc
    r₂ - (r₁ + (n₁ : ℤ) * ((r₂ - r₁) * Nat.gcdA n₁ n₂))
        = (r₂ - r₁) * (1 - (n₁ : ℤ) * Nat.gcdA n₁ n₂) := by ring
    _ = (r₂ - r₁) * ((n₂ : ℤ) * Nat.gcdB n₁ n₂) := by rw [h1]; ring
    _ = (n₂ : ℤ) * ((r₂ - r₁) * Nat.gcdB n₁ n₂) := by ring

/-- Range preservation: if `0 ≤ r₁ < n₁` and `0 < n₂`, then
`0 ≤ incrementalCRT n₁ n₂ r₁ r₂ < n₁ * n₂`. -/
theorem incrementalCRT_mem_Ico {n₁ n₂ : ℕ} (hn₂ : 0 < n₂) {r₁ : ℤ}
    (hr₁0 : 0 ≤ r₁) (hr₁ : r₁ < n₁) (r₂ : ℤ) :
    0 ≤ incrementalCRT n₁ n₂ r₁ r₂ ∧
      incrementalCRT n₁ n₂ r₁ r₂ < (n₁ * n₂ : ℕ) := by
  rw [incrementalCRT_def, Nat.cast_mul]
  have hmod0 : 0 ≤ ((r₂ - r₁) * Nat.gcdA n₁ n₂) % (n₂ : ℤ) :=
    Int.emod_nonneg _ (by positivity)
  have hmod_lt : ((r₂ - r₁) * Nat.gcdA n₁ n₂) % (n₂ : ℤ) < n₂ :=
    Int.emod_lt_of_pos _ (by positivity)
  have _hn₁0 : (0 : ℤ) ≤ n₁ := by positivity
  constructor <;> nlinarith

/-- Uniqueness modulo `n₁ * n₂`: any integer solving both congruences is congruent to
`incrementalCRT n₁ n₂ r₁ r₂` modulo `n₁ * n₂`. -/
theorem incrementalCRT_unique {n₁ n₂ : ℕ} (hcop : Nat.Coprime n₁ n₂) {r₁ r₂ x : ℤ}
    (hx₁ : x ≡ r₁ [ZMOD n₁]) (hx₂ : x ≡ r₂ [ZMOD n₂]) :
    x ≡ incrementalCRT n₁ n₂ r₁ r₂ [ZMOD (n₁ * n₂ : ℕ)] := by
  have hd₁ : (n₁ : ℤ) ∣ incrementalCRT n₁ n₂ r₁ r₂ - x :=
    Int.modEq_iff_dvd.mp (hx₁.trans (incrementalCRT_modEq_left n₁ n₂ r₁ r₂).symm)
  have hd₂ : (n₂ : ℤ) ∣ incrementalCRT n₁ n₂ r₁ r₂ - x :=
    Int.modEq_iff_dvd.mp (hx₂.trans (incrementalCRT_modEq_right hcop r₁ r₂).symm)
  rw [Int.modEq_iff_dvd]
  exact Int.natCast_dvd.mpr
    (hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd₁) (Int.natCast_dvd.mp hd₂))

/-- Multi-modulus incremental CRT folding a list of `(residue, modulus)` pairs into a combined
solution `(x, M)`. -/
@[expose] def listIncrementalCRT : List (ℤ × ℕ) → ℤ × ℕ
  | [] => (0, 1)
  | (r, n) :: rest =>
    let (x, M) := listIncrementalCRT rest
    (incrementalCRT M n x r, M * n)

@[simp]
lemma listIncrementalCRT_nil : listIncrementalCRT [] = (0, 1) := rfl

lemma listIncrementalCRT_cons (r : ℤ) (n : ℕ) (rest : List (ℤ × ℕ)) :
    listIncrementalCRT ((r, n) :: rest) =
      let p := listIncrementalCRT rest
      (incrementalCRT p.2 n p.1 r, p.2 * n) :=
  rfl

/-- Correctness and uniqueness of `listIncrementalCRT` for any list of pairwise coprime positive
moduli. -/
theorem listIncrementalCRT_spec (ms : List (ℤ × ℕ))
    (hpos : ∀ p ∈ ms, 0 < p.2)
    (hcop : ms.Pairwise (fun p q ↦ Nat.Coprime p.2 q.2)) :
    (listIncrementalCRT ms).2 = (ms.map Prod.snd).prod ∧
    0 ≤ (listIncrementalCRT ms).1 ∧
    (listIncrementalCRT ms).1 < ((listIncrementalCRT ms).2 : ℤ) ∧
    (∀ p ∈ ms, (listIncrementalCRT ms).1 ≡ p.1 [ZMOD p.2]) ∧
    (∀ y : ℤ, (∀ p ∈ ms, y ≡ p.1 [ZMOD p.2]) →
      y ≡ (listIncrementalCRT ms).1 [ZMOD (listIncrementalCRT ms).2]) := by
  induction ms with
  | nil =>
    refine ⟨rfl, le_refl 0, by simp, fun _ h ↦ (List.not_mem_nil h).elim, fun y _ ↦ ?_⟩
    simp [Int.modEq_one]
  | cons hd tl ih =>
    rcases hd with ⟨r, n⟩
    rw [List.pairwise_cons] at hcop
    have hpos_tl : ∀ p ∈ tl, 0 < p.2 := fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp)
    have hn_pos : 0 < n := hpos (r, n) List.mem_cons_self
    rcases ih hpos_tl hcop.2 with ⟨hM, hx0, hxlt, hsol, huniq⟩
    have hcop_prod : Nat.Coprime (listIncrementalCRT tl).2 n := by
      rw [hM, Nat.coprime_comm]
      exact Nat.coprime_list_prod_right_iff.mpr fun m hm ↦ by
        rcases List.mem_map.mp hm with ⟨q, hq, rfl⟩
        exact hcop.1 q hq
    rw [listIncrementalCRT_cons]
    dsimp only
    have hrange := incrementalCRT_mem_Ico hn_pos hx0 hxlt r
    refine ⟨?_, hrange.1, by simpa [Nat.cast_mul] using hrange.2, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, hM, mul_comm]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hptl
      · exact incrementalCRT_modEq_right hcop_prod _ _
      · have hmodM := incrementalCRT_modEq_left (listIncrementalCRT tl).2 n
          (listIncrementalCRT tl).1 r
        have hdvd : (p.2 : ℤ) ∣ ((listIncrementalCRT tl).2 : ℤ) := by
          rw [hM]
          exact_mod_cast List.dvd_prod (List.mem_map_of_mem hptl)
        exact (Int.ModEq.of_dvd hdvd hmodM).trans (hsol p hptl)
    · intro y hy
      have hyM := huniq y (fun p hp ↦ hy p (List.mem_cons_of_mem _ hp))
      have hyn := hy (r, n) List.mem_cons_self
      exact incrementalCRT_unique hcop_prod hyM hyn

/-! ### Integer Polynomial GCD via Gauss's Lemma -/

/-- Black-box lifting of any rational polynomial GCD over `ℚ[X]` to an exact GCD over `ℤ[X]`:
if `d₀ : ℤ[X]` is primitive and its image in `ℚ[X]` is a GCD of `fℚ` and `gℚ`, then
`C (Int.gcd f.content g.content) * d₀` is a GCD of `f` and `g` in `ℤ[X]`. -/
theorem intPolyGcd_spec_of_ratGcd (f g d₀ : ℤ[X]) (hd₀ : d₀.IsPrimitive)
    (hdiv_f : d₀.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ))
    (hdiv_g : d₀.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ))
    (hmax : ∀ q : ℚ[X],
      q ∣ f.map (Int.castRingHom ℚ) → q ∣ g.map (Int.castRingHom ℚ) →
        q ∣ d₀.map (Int.castRingHom ℚ)) :
    let d := C (Int.gcd f.content g.content : ℤ) * d₀
    d ∣ f ∧ d ∣ g ∧ ∀ h : ℤ[X], h ∣ f → h ∣ g → h ∣ d := by
  intro d
  have hd_content : (Int.gcd f.content g.content : ℤ) ∣ f.content ∧
      (Int.gcd f.content g.content : ℤ) ∣ g.content :=
    ⟨Int.gcd_dvd_left f.content g.content, Int.gcd_dvd_right f.content g.content⟩
  have hd₀_f : d₀ ∣ f :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast d₀ f hd₀).mpr hdiv_f
  have hd₀_g : d₀ ∣ g :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast d₀ g hd₀).mpr hdiv_g
  have hd_dvd : ∀ p : ℤ[X],
      (Int.gcd f.content g.content : ℤ) ∣ p.content → d₀ ∣ p → d ∣ p := by
    intro p hcp hdp
    by_cases hp0 : p = 0
    · subst hp0; exact dvd_zero d
    · rw [dvd_iff_content_dvd_content_and_primPart_dvd_primPart hp0]
      have hd_cont : d.content = (Int.gcd f.content g.content : ℤ) := by
        dsimp [d]
        rw [content_C_mul, hd₀.content_eq_one, mul_one]
        exact Int.normalize_of_nonneg (by positivity)
      have hd_prim : d.primPart ∣ p.primPart := by
        have h1 : d₀ ∣ p.primPart := (hd₀.dvd_primPart_iff_dvd hp0).mpr hdp
        by_cases hc0 : (Int.gcd f.content g.content : ℤ) = 0
        · have hcp0 : p.content = 0 := zero_dvd_iff.mp (hc0 ▸ hcp)
          exact absurd (content_eq_zero_iff.mp hcp0) hp0
        · have hassoc : Associated d.primPart d₀ := by
            have hmul : C (Int.gcd f.content g.content : ℤ) * d₀ =
                C d.content * d.primPart := eq_C_content_mul_primPart d
            rw [hd_cont] at hmul
            have hCne : C (Int.gcd f.content g.content : ℤ) ≠ 0 := by
              simpa using hc0
            have hEq : d₀ = d.primPart := mul_left_cancel₀ hCne hmul
            exact hEq ▸ Associated.refl d₀
          exact hassoc.dvd_iff_dvd_left.mpr h1
      exact ⟨hd_cont ▸ hcp, hd_prim⟩
  refine ⟨hd_dvd f hd_content.1 hd₀_f, hd_dvd g hd_content.2 hd₀_g, fun h hhf hhg ↦ ?_⟩
  by_cases hh0 : h = 0
  · subst hh0
    have hf0 : f = 0 := zero_dvd_iff.mp hhf
    have hg0 : g = 0 := zero_dvd_iff.mp hhg
    subst hf0; subst hg0
    simp [d, content_zero]
  · have h_cont_f : h.content ∣ f.content := by
      rw [dvd_content_iff_C_dvd]
      exact (C_content_dvd h).trans hhf
    have h_cont_g : h.content ∣ g.content := by
      rw [dvd_content_iff_C_dvd]
      exact (C_content_dvd h).trans hhg
    have h_cont_d : h.content ∣ (Int.gcd f.content g.content : ℤ) := by
      rw [Int.dvd_natCast]
      exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr h_cont_f) (Int.natAbs_dvd_natAbs.mpr h_cont_g)
    have h_prim_f : h.primPart.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) :=
      map_dvd _ ((primPart_dvd h).trans hhf)
    have h_prim_g : h.primPart.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) :=
      map_dvd _ ((primPart_dvd h).trans hhg)
    have h_prim_d₀ : h.primPart ∣ d₀ :=
      (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast h.primPart d₀ h.isPrimitive_primPart).mpr
        (hmax _ h_prim_f h_prim_g)
    rw [h.eq_C_content_mul_primPart]
    exact mul_dvd_mul (map_dvd C h_cont_d) h_prim_d₀

/-- Integer polynomial GCD constructed by lifting the Euclidean GCD in `ℚ[X]` via Gauss's lemma
and multiplying by the integer GCD of contents. -/
noncomputable def intPolyGcdFromRat (f g : ℤ[X]) : ℤ[X] :=
  let dQ := EuclideanDomain.gcd (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))
  C (Int.gcd f.content g.content : ℤ) *
    (IsLocalization.integerNormalization (nonZeroDivisors ℤ) dQ).primPart

lemma intPolyGcdFromRat_def (f g : ℤ[X]) :
    intPolyGcdFromRat f g =
      let dQ := EuclideanDomain.gcd (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))
      C (Int.gcd f.content g.content : ℤ) *
        (IsLocalization.integerNormalization (nonZeroDivisors ℤ) dQ).primPart := by
  rw [intPolyGcdFromRat]

/-- `intPolyGcdFromRat f g` is a genuine greatest common divisor of `f` and `g` in `ℤ[X]` for all
`f, g : ℤ[X]`. -/
theorem intPolyGcdFromRat_spec (f g : ℤ[X]) :
    intPolyGcdFromRat f g ∣ f ∧
    intPolyGcdFromRat f g ∣ g ∧
    ∀ h : ℤ[X], h ∣ f → h ∣ g → h ∣ intPolyGcdFromRat f g := by
  by_cases hfg : f = 0 ∧ g = 0
  · rcases hfg with ⟨rfl, rfl⟩
    simp [intPolyGcdFromRat_def, content_zero]
  · let dQ := EuclideanDomain.gcd (f.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))
    let dInt := IsLocalization.integerNormalization (nonZeroDivisors ℤ) dQ
    let d₀ := dInt.primPart
    have hdQ_ne : dQ ≠ 0 := by
      intro h0
      have hfQ : f.map (Int.castRingHom ℚ) = 0 :=
        zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left _ _)
      have hgQ : g.map (Int.castRingHom ℚ) = 0 :=
        zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _)
      have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
      have hf0 : f = 0 := map_injective _ hinj (by simpa using hfQ)
      have hg0 : g = 0 := map_injective _ hinj (by simpa using hgQ)
      exact hfg ⟨hf0, hg0⟩
    have hnorm_ne : dInt ≠ 0 :=
      mt (IsLocalization.integerNormalization_eq_zero_iff (le_refl (nonZeroDivisors ℤ)) dQ).mp
        hdQ_ne
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) dQ
    have hassoc : Associated (d₀.map (Int.castRingHom ℚ)) dQ := by
      have h1 : dInt.map (Int.castRingHom ℚ) = C (c : ℚ) * dQ := by
        simpa [dInt, Algebra.smul_def, map_C] using hc_eq
      have h2 : dInt.map (Int.castRingHom ℚ) =
          C ((dInt.content : ℤ) : ℚ) * d₀.map (Int.castRingHom ℚ) := by
        have hdecomp := dInt.eq_C_content_mul_primPart
        simpa [d₀, map_mul, map_C] using congrArg (Polynomial.map (Int.castRingHom ℚ)) hdecomp
      have hc_ne : (c : ℚ) ≠ 0 := by
        exact_mod_cast nonZeroDivisors.ne_zero hc_mem
      have hcont_ne : ((dInt.content : ℤ) : ℚ) ≠ 0 := by
        have : dInt.content ≠ 0 := mt content_eq_zero_iff.mp hnorm_ne
        exact_mod_cast this
      have hEq : d₀.map (Int.castRingHom ℚ) *
          C (((dInt.content : ℤ) : ℚ) * (c : ℚ)⁻¹) = dQ := by
        have h3 : C ((dInt.content : ℤ) : ℚ) * d₀.map (Int.castRingHom ℚ) =
            C (c : ℚ) * dQ := h2.symm.trans h1
        calc
          d₀.map (Int.castRingHom ℚ) * C (((dInt.content : ℤ) : ℚ) * (c : ℚ)⁻¹)
              = C ((c : ℚ)⁻¹) *
                  (C ((dInt.content : ℤ) : ℚ) * d₀.map (Int.castRingHom ℚ)) := by
                rw [map_mul]; ring
          _ = C ((c : ℚ)⁻¹) * (C (c : ℚ) * dQ) := by rw [h3]
          _ = C ((c : ℚ)⁻¹ * (c : ℚ)) * dQ := by rw [← mul_assoc, ← map_mul]
          _ = dQ := by rw [inv_mul_cancel₀ hc_ne, map_one, one_mul]
      have hu : IsUnit (C (((dInt.content : ℤ) : ℚ) * (c : ℚ)⁻¹)) :=
        isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero hcont_ne (inv_ne_zero hc_ne)))
      exact ⟨hu.unit, hEq⟩
    have hdiv_f : d₀.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) :=
      hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left _ _)
    have hdiv_g : d₀.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) :=
      hassoc.dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right _ _)
    have hmax : ∀ q : ℚ[X],
        q ∣ f.map (Int.castRingHom ℚ) → q ∣ g.map (Int.castRingHom ℚ) →
          q ∣ d₀.map (Int.castRingHom ℚ) := fun q hqf hqg ↦
      hassoc.dvd_iff_dvd_right.mpr (EuclideanDomain.dvd_gcd hqf hqg)
    simpa [intPolyGcdFromRat_def, dQ, dInt, d₀] using
      intPolyGcd_spec_of_ratGcd f g d₀ (isPrimitive_primPart _) hdiv_f hdiv_g hmax

end PaperLib.Computability
