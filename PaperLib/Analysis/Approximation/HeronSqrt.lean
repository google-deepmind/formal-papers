module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Heron's Square-Root Iteration and Binary Bit-Length Modulus

This module develops the real-analytic convergence theory of **Heron's square-root iteration**
`PaperLib.Real.heronSeq x` starting from `1` (`heronSeq x 0 = 1` and
`heronSeq x (n + 1) = (heronSeq x n + x / heronSeq x n) / 2`), together with the computable
**binary bit-length modulus** `PaperLib.PNat.posLog` on positive integers `ℕ+`.

For every `x ≥ 0`, the iterates satisfy the unconditional positivity lower bound
`2 ^ (-(n : ℤ)) ≤ heronSeq x n`, making division safe at every step, and satisfy the exact
quadratic error identity
`heronSeq x (n + 1) - √x = (heronSeq x n - √x) ^ 2 / (2 * heronSeq x n)`.
On `[0, 1]`, the sequence decreases monotonically onto `√x` with geometric contraction
`|heronSeq x n - √x| ≤ 2 ^ (-(n : ℤ))`. On `[1 / 4, 1]`, the uniform lower bound
`1 / 2 ≤ heronSeq x n` upgrades the error recurrence to `Δ_{n+1} ≤ Δ_n ^ 2`, yielding
doubly exponential decay `|heronSeq x n - √x| ≤ 2 ^ (-(2 ^ n : ℤ))` and hence the logarithmic
convergence modulus `PaperLib.PNat.posLog p = Nat.clog 2 p` satisfying
`|heronSeq x n - √x| ≤ 2 ^ (-(p : ℤ))` whenever `PaperLib.PNat.posLog p ≤ n`.

## Main declarations

* `PaperLib.Real.heronSeq`, `PaperLib.Real.heronSeq_def`, `PaperLib.Real.heronSeq_zero`,
  `PaperLib.Real.heronSeq_succ`:
  Heron's iterative square-root sequence starting at `1` and its recursive API.
* `PaperLib.Real.inv_two_pow_le_heronSeq`, `PaperLib.Real.heronSeq_pos`,
  `PaperLib.Real.heronSeq_ne_zero`:
  dyadic lower bound `(2 : ℝ) ^ (-(n : ℤ)) ≤ heronSeq x n` and positivity for `0 ≤ x`.
* `PaperLib.Real.heronSeq_sub_sqrt_succ`, `PaperLib.Real.sqrt_le_heronSeq`,
  `PaperLib.Real.heronSeq_succ_le_heronSeq`, `PaperLib.Real.antitone_heronSeq`,
  `PaperLib.Real.heronSeq_le_one`, `PaperLib.Real.heronSeq_sub_sqrt_succ_le_half`,
  `PaperLib.Real.abs_heronSeq_sub_sqrt_le`, `PaperLib.Real.tendsto_heronSeq_sqrt`:
  error identity, monotone convergence to `√x`, linear `2 ^ (-n)` rate, and limit on `[0, 1]`.
* `PaperLib.Real.half_le_heronSeq`, `PaperLib.Real.heronSeq_sub_sqrt_succ_le_sq`,
  `PaperLib.Real.abs_heronSeq_sub_sqrt_le_quadratic`:
  quadratic error step and doubly exponential `2 ^ (-2 ^ n)` convergence on `[1 / 4, 1]`.
* `PaperLib.PNat.auxLog`, `PaperLib.PNat.posLog`, `PaperLib.PNat.posLog_eq_clog`,
  `PaperLib.PNat.le_two_pow_posLog`, `PaperLib.PNat.posLog_le_iff`, `PaperLib.PNat.lt_posLog_iff`,
  `PaperLib.PNat.posLog_eq_zero_iff`, `PaperLib.PNat.posLog_pos`, `PaperLib.PNat.monotone_posLog`,
  `PaperLib.Real.abs_heronSeq_sub_sqrt_le_of_posLog_le`:
  binary bit-length modulus `PaperLib.PNat.posLog` via tail-recursive `PaperLib.PNat.auxLog`,
  equivalence with `Nat.clog 2`, Galois characterization, monotonicity, and quadratic error
  guarantee.
* `PaperLib.Real.heronSeq_one`, `PaperLib.Real.heronSeq_zero_eq`,
  `PaperLib.Real.heronSeq_quarter_one`, `PaperLib.Real.abs_heronSeq_zero_one_sub_sqrt_gt`,
  `PaperLib.PNat.posLog_one`, `PaperLib.PNat.posLog_two`, `PaperLib.PNat.posLog_three`,
  `PaperLib.PNat.posLog_four`, `PaperLib.PNat.posLog_five`:
  concrete exact evaluations, boundary witnesses, and separation from quadratic convergence at `0`.

## References

* Franziskus Wiesnet, Nils Köpp, *Limits of real numbers in the binary signed digit
  representation*, arXiv:2103.15702 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

namespace PaperLib.Real

/-! ### Heron's square-root sequence -/

section HeronSeq

/-- Heron's iterative square-root sequence starting at `1`: `heronSeq x 0 = 1` and
`heronSeq x (n + 1) = (heronSeq x n + x / heronSeq x n) / 2`. -/
@[expose] noncomputable def heronSeq (x : ℝ) (n : ℕ) : ℝ :=
  Nat.rec 1 (fun _ prev ↦ (prev + x / prev) / 2) n

/-- Definitional expansion of `PaperLib.Real.heronSeq` as a `Nat.rec` sequence starting at `1`. -/
theorem heronSeq_def (x : ℝ) :
    heronSeq x = Nat.rec 1 (fun _ prev ↦ (prev + x / prev) / 2) := rfl

/-- The zeroth iterate of `PaperLib.Real.heronSeq x` is `1`. -/
@[simp]
theorem heronSeq_zero (x : ℝ) : heronSeq x 0 = 1 := rfl

/-- Step recurrence for `PaperLib.Real.heronSeq x`. -/
theorem heronSeq_succ (x : ℝ) (n : ℕ) :
    heronSeq x (n + 1) = (heronSeq x n + x / heronSeq x n) / 2 := rfl

end HeronSeq

/-! ### Positivity and dyadic lower bounds -/

section Positivity

private lemma two_zpow_neg_succ (n : ℕ) :
    (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) / 2 := by
  push_cast
  rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]
  ring

/-- For any `0 ≤ x` and `n : ℕ`, the `n`-th Heron iterate is bounded below by
`(2 : ℝ) ^ (-(n : ℤ))`. -/
theorem inv_two_pow_le_heronSeq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) ≤ heronSeq x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos two_pos _
    have hn_pos : 0 < heronSeq x n := hpow_pos.trans_le ih
    have hdiv_nonneg : 0 ≤ x / heronSeq x n := div_nonneg hx hn_pos.le
    rw [heronSeq_succ, two_zpow_neg_succ]
    linarith

/-- For any `0 ≤ x` and `n : ℕ`, `heronSeq x n` is strictly positive. -/
theorem heronSeq_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 < heronSeq x n :=
  lt_of_lt_of_le (zpow_pos two_pos _) (inv_two_pow_le_heronSeq hx n)

/-- For any `0 ≤ x` and `n : ℕ`, `heronSeq x n` is nonzero. -/
theorem heronSeq_ne_zero {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : heronSeq x n ≠ 0 :=
  (heronSeq_pos hx n).ne'

end Positivity

/-! ### Monotone linear convergence on `[0, 1]` -/

section LinearConvergence

/-- Exact error step identity for `0 ≤ x`:
`heronSeq x (n + 1) - √x = (heronSeq x n - √x) ^ 2 / (2 * heronSeq x n)`. -/
theorem heronSeq_sub_sqrt_succ {x : ℝ} (hx₀ : 0 ≤ x) (n : ℕ) :
    heronSeq x (n + 1) - √x = (heronSeq x n - √x) ^ 2 / (2 * heronSeq x n) := by
  have hne : heronSeq x n ≠ 0 := heronSeq_ne_zero hx₀ n
  rw [heronSeq_succ]
  field_simp
  nlinarith [_root_.Real.sq_sqrt hx₀]

/-- For `x ∈ [0, 1]`, every Heron iterate bounds `√x` from above. -/
theorem sqrt_le_heronSeq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    √x ≤ heronSeq x n := by
  cases n with
  | zero =>
    rw [heronSeq_zero]
    exact _root_.Real.sqrt_le_one.mpr hx₁
  | succ n =>
    rw [← sub_nonneg, heronSeq_sub_sqrt_succ hx₀ n]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (heronSeq_pos hx₀ n).le)

/-- For `x ∈ [0, 1]`, the Heron sequence is nonincreasing at every step:
`heronSeq x (n + 1) ≤ heronSeq x n`. -/
theorem heronSeq_succ_le_heronSeq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    heronSeq x (n + 1) ≤ heronSeq x n := by
  have hpos : 0 < heronSeq x n := heronSeq_pos hx₀ n
  have hsqrt_le : √x ≤ heronSeq x n := sqrt_le_heronSeq hx₀ hx₁ n
  have hx_le_sq : x ≤ heronSeq x n ^ 2 := by
    calc
      x = √x ^ 2 := (_root_.Real.sq_sqrt hx₀).symm
      _ ≤ heronSeq x n ^ 2 := pow_le_pow_left₀ (_root_.Real.sqrt_nonneg x) hsqrt_le 2
  have hdiv_le : x / heronSeq x n ≤ heronSeq x n := by
    rw [div_le_iff₀ hpos, ← sq]
    exact hx_le_sq
  rw [heronSeq_succ]
  linarith

/-- For `x ∈ [0, 1]`, `heronSeq x` is antitone. -/
theorem antitone_heronSeq {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Antitone (heronSeq x) :=
  antitone_nat_of_succ_le (heronSeq_succ_le_heronSeq hx₀ hx₁)

/-- For `x ∈ [0, 1]`, every Heron iterate stays bounded above by `1`. -/
theorem heronSeq_le_one {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    heronSeq x n ≤ 1 := by
  simpa only [heronSeq_zero] using antitone_heronSeq hx₀ hx₁ (Nat.zero_le n)

/-- For `x ∈ [0, 1]`, the nonnegative error `heronSeq x n - √x` contracts by at least `1 / 2`
at each step. -/
theorem heronSeq_sub_sqrt_succ_le_half {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    heronSeq x (n + 1) - √x ≤ (heronSeq x n - √x) / 2 := by
  have hpos : 0 < heronSeq x n := heronSeq_pos hx₀ n
  have hdiff_nn : 0 ≤ heronSeq x n - √x := sub_nonneg.mpr (sqrt_le_heronSeq hx₀ hx₁ n)
  have hdiff_le : heronSeq x n - √x ≤ heronSeq x n :=
    sub_le_self _ (_root_.Real.sqrt_nonneg x)
  rw [heronSeq_sub_sqrt_succ hx₀ n, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Geometric error decay `|heronSeq x n - √x| ≤ (2 : ℝ) ^ (-(n : ℤ))` for `x ∈ [0, 1]`. -/
theorem abs_heronSeq_sub_sqrt_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    |heronSeq x n - √x| ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (sqrt_le_heronSeq hx₀ hx₁ n))]
  induction n with
  | zero =>
    rw [heronSeq_zero, Nat.cast_zero, neg_zero, zpow_zero]
    linarith [_root_.Real.sqrt_nonneg x]
  | succ n ih =>
    have hstep := heronSeq_sub_sqrt_succ_le_half hx₀ hx₁ n
    rw [two_zpow_neg_succ]
    linarith

/-- For every `x ∈ [0, 1]`, `heronSeq x` converges to `√x`. -/
theorem tendsto_heronSeq_sqrt {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    Filter.Tendsto (heronSeq x) Filter.atTop (𝓝 √x) := by
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 0) := by
    refine hhalf.congr fun n ↦ ?_
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hupper : Filter.Tendsto (fun n : ℕ ↦ √x + (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (𝓝 √x) := by
    simpa using tendsto_const_nhds.add hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ sqrt_le_heronSeq hx₀ hx₁ n) fun n ↦ ?_
  have hle := abs_heronSeq_sub_sqrt_le hx₀ hx₁ n
  rw [abs_of_nonneg (sub_nonneg.mpr (sqrt_le_heronSeq hx₀ hx₁ n))] at hle
  linarith

end LinearConvergence

/-! ### Quadratic convergence on `[1 / 4, 1]` -/

section QuadraticConvergence

private lemma half_le_sqrt_of_quarter_le {x : ℝ} (hx₀ : 1 / 4 ≤ x) : (1 / 2 : ℝ) ≤ √x := by
  have h14 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, _root_.Real.sqrt_sq (by norm_num)]
  exact h14 ▸ _root_.Real.sqrt_le_sqrt hx₀

/-- On `[1 / 4, 1]`, every Heron iterate is bounded below by `1 / 2`. -/
theorem half_le_heronSeq {x : ℝ} (hx₀ : 1 / 4 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    1 / 2 ≤ heronSeq x n :=
  (half_le_sqrt_of_quarter_le hx₀).trans (sqrt_le_heronSeq (by linarith) hx₁ n)

/-- On `[1 / 4, 1]`, the error satisfies `heronSeq x (n + 1) - √x ≤ (heronSeq x n - √x) ^ 2`. -/
theorem heronSeq_sub_sqrt_succ_le_sq {x : ℝ} (hx₀ : 1 / 4 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    heronSeq x (n + 1) - √x ≤ (heronSeq x n - √x) ^ 2 := by
  have h2ge1 : 1 ≤ 2 * heronSeq x n := by linarith [half_le_heronSeq hx₀ hx₁ n]
  rw [heronSeq_sub_sqrt_succ (by linarith) n]
  exact div_le_self (sq_nonneg _) h2ge1

/-- Doubly exponential error decay `|heronSeq x n - √x| ≤ (2 : ℝ) ^ (-(2 ^ n : ℤ))` for
`x ∈ [1 / 4, 1]`. -/
theorem abs_heronSeq_sub_sqrt_le_quadratic {x : ℝ} (hx₀ : 1 / 4 ≤ x) (hx₁ : x ≤ 1) (n : ℕ) :
    |heronSeq x n - √x| ≤ (2 : ℝ) ^ (-(2 ^ n : ℤ)) := by
  have hx0 : 0 ≤ x := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (sqrt_le_heronSeq hx0 hx₁ n))]
  induction n with
  | zero =>
    have hhalf_sqrt := half_le_sqrt_of_quarter_le hx₀
    rw [heronSeq_zero]
    norm_num
    linarith
  | succ n ih =>
    have hdiff_nn : 0 ≤ heronSeq x n - √x := sub_nonneg.mpr (sqrt_le_heronSeq hx0 hx₁ n)
    have hsq := pow_le_pow_left₀ hdiff_nn ih 2
    have hstep := heronSeq_sub_sqrt_succ_le_sq hx₀ hx₁ n
    have hpow : ((2 : ℝ) ^ (-(2 ^ n : ℤ))) ^ 2 = (2 : ℝ) ^ (-(2 ^ (n + 1) : ℤ)) := by
      rw [← zpow_natCast ((2 : ℝ) ^ _), ← zpow_mul]
      congr 1
      push_cast
      ring
    exact hstep.trans (hsq.trans_eq hpow)

end QuadraticConvergence

end PaperLib.Real

/-! ### Binary bit-length modulus `PaperLib.PNat.posLog` -/

namespace PaperLib.PNat

section PosLog

/-- Auxiliary tail-recursive search returning the least integer `k ≥ n` with `(p : ℕ) ≤ 2 ^ k`. -/
@[expose] def auxLog (p : ℕ+) (n : ℕ) : ℕ :=
  if h : (p : ℕ) ≤ 2 ^ n then n else auxLog p (n + 1)
termination_by (p : ℕ) - n
decreasing_by
  have hpow : n < 2 ^ n := Nat.lt_two_pow_self
  exact Nat.sub_lt_sub_left (lt_of_lt_of_le hpow (Nat.lt_of_not_ge h).le) (Nat.lt_succ_self n)

/-- Definitional unfolding of `PaperLib.PNat.auxLog`. -/
theorem auxLog_def (p : ℕ+) (n : ℕ) :
    auxLog p n = if (p : ℕ) ≤ 2 ^ n then n else auxLog p (n + 1) := by
  rw [auxLog, dite_eq_ite]

/-- When `(p : ℕ) ≤ 2 ^ n`, `PaperLib.PNat.auxLog p n` terminates immediately at `n`. -/
@[simp]
theorem auxLog_of_le {p : ℕ+} {n : ℕ} (h : (p : ℕ) ≤ 2 ^ n) : auxLog p n = n := by
  rw [auxLog_def]
  split_ifs
  rfl

/-- When `2 ^ n < (p : ℕ)`, `PaperLib.PNat.auxLog p n` advances to `n + 1`. -/
theorem auxLog_of_lt {p : ℕ+} {n : ℕ} (h : 2 ^ n < (p : ℕ)) :
    auxLog p n = auxLog p (n + 1) := by
  rw [auxLog_def]
  split_ifs with hc
  · exact absurd hc (Nat.not_le_of_gt h)
  · rfl

/-- Binary bit-length modulus on `ℕ+`: the least natural number `n` satisfying `(p : ℕ) ≤ 2 ^ n`,
computed via `PaperLib.PNat.auxLog p 0`. -/
@[expose] def posLog (p : ℕ+) : ℕ :=
  auxLog p 0

/-- Definitional expansion of `PaperLib.PNat.posLog`. -/
theorem posLog_def (p : ℕ+) : posLog p = auxLog p 0 := rfl

private theorem auxLog_eq_max_clog (p : ℕ+) (n : ℕ) :
    auxLog p n = max n (Nat.clog 2 p) := by
  by_cases h : (p : ℕ) ≤ 2 ^ n
  · rw [auxLog_of_le h]
    have hclog : Nat.clog 2 p ≤ n := (Nat.clog_le_iff_le_pow one_lt_two).mpr h
    exact (Nat.max_eq_left hclog).symm
  · have hlt : 2 ^ n < (p : ℕ) := Nat.lt_of_not_ge h
    have hlt_clog : n < Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr hlt
    rw [auxLog_of_lt hlt, auxLog_eq_max_clog p (n + 1)]
    have h1 : n + 1 ≤ Nat.clog 2 p := hlt_clog
    rw [Nat.max_eq_right h1, Nat.max_eq_right hlt_clog.le]
termination_by (p : ℕ) - n
decreasing_by
  have hpow : n < 2 ^ n := Nat.lt_two_pow_self
  exact Nat.sub_lt_sub_left (lt_of_lt_of_le hpow hlt.le) (Nat.lt_succ_self n)

/-- `PaperLib.PNat.posLog p` coincides with `Nat.clog 2 p`. -/
theorem posLog_eq_clog (p : ℕ+) : posLog p = Nat.clog 2 p := by
  rw [posLog_def, auxLog_eq_max_clog, Nat.zero_max]

/-- Every positive integer `p` satisfies `(p : ℕ) ≤ 2 ^ posLog p`. -/
theorem le_two_pow_posLog (p : ℕ+) : (p : ℕ) ≤ 2 ^ posLog p := by
  rw [posLog_eq_clog]
  exact Nat.le_pow_clog one_lt_two p

/-- Galois connection characterization: `posLog p ≤ n ↔ (p : ℕ) ≤ 2 ^ n`. -/
theorem posLog_le_iff {p : ℕ+} {n : ℕ} : posLog p ≤ n ↔ (p : ℕ) ≤ 2 ^ n := by
  rw [posLog_eq_clog, Nat.clog_le_iff_le_pow one_lt_two]

/-- Strict threshold equivalence: `n < posLog p ↔ 2 ^ n < (p : ℕ)`. -/
theorem lt_posLog_iff {p : ℕ+} {n : ℕ} : n < posLog p ↔ 2 ^ n < (p : ℕ) := by
  rw [posLog_eq_clog, Nat.lt_clog_iff_pow_lt one_lt_two]

/-- Characterization of when `PaperLib.PNat.posLog p` vanishes: `posLog p = 0 ↔ p = 1`. -/
theorem posLog_eq_zero_iff {p : ℕ+} : posLog p = 0 ↔ p = 1 := by
  rw [← Nat.le_zero, posLog_le_iff, pow_zero, ← _root_.PNat.coe_eq_one_iff]
  exact ⟨fun h ↦ le_antisymm h p.pos, fun h ↦ h.le⟩

/-- `PaperLib.PNat.posLog p` is strictly positive whenever `1 < p`. -/
theorem posLog_pos {p : ℕ+} (hp : 1 < p) : 0 < posLog p :=
  lt_posLog_iff.mpr
    (by simpa only [pow_zero, _root_.PNat.one_coe] using (_root_.PNat.coe_lt_coe 1 p).mpr hp)

/-- `PaperLib.PNat.posLog` is monotone on `ℕ+`. -/
theorem monotone_posLog : Monotone posLog := by
  intro p q hpq
  simp only [posLog_eq_clog]
  exact Nat.clog_monotone 2 hpq

end PosLog

end PaperLib.PNat

namespace PaperLib.Real

/-! ### Logarithmic modulus theorem for Heron's method -/

section Modulus

/-- On `[1 / 4, 1]`, `PaperLib.PNat.posLog` is a quadratic-speed convergence modulus for
`heronSeq x`: whenever `PaperLib.PNat.posLog p ≤ n`,
`|heronSeq x n - √x| ≤ (2 : ℝ) ^ (-(p : ℤ))`. -/
theorem abs_heronSeq_sub_sqrt_le_of_posLog_le {x : ℝ} (hx₀ : 1 / 4 ≤ x) (hx₁ : x ≤ 1)
    (p : ℕ+) {n : ℕ} (hn : PaperLib.PNat.posLog p ≤ n) :
    |heronSeq x n - √x| ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
  have hp_le_pow : (p : ℕ) ≤ 2 ^ n := PaperLib.PNat.posLog_le_iff.mp hn
  have hexp : -(2 ^ n : ℤ) ≤ -(p : ℤ) := by
    have hz : ((p : ℕ) : ℤ) ≤ ((2 ^ n : ℕ) : ℤ) := Int.ofNat_le.mpr hp_le_pow
    push_cast at hz
    omega
  have hzpow_le : (2 : ℝ) ^ (-(2 ^ n : ℤ)) ≤ (2 : ℝ) ^ (-(p : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) hexp
  exact (abs_heronSeq_sub_sqrt_le_quadratic hx₀ hx₁ n).trans hzpow_le

end Modulus

/-! ### Concrete evaluations and separation witnesses -/

section Witnesses

/-- Fixed-point evaluation: `heronSeq 1 n = 1` for all `n`. -/
@[simp]
theorem heronSeq_one (n : ℕ) : heronSeq 1 n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [heronSeq_succ, ih]
    norm_num

/-- Boundary evaluation at `x = 0`: `heronSeq 0 n = (2 : ℝ) ^ (-(n : ℤ))` for all `n`. -/
theorem heronSeq_zero_eq (n : ℕ) : heronSeq 0 n = (2 : ℝ) ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [heronSeq_succ, ih, zero_div, add_zero, two_zpow_neg_succ]

/-- Explicit first step at `x = 1 / 4`: `heronSeq (1 / 4) 1 = 5 / 8`. -/
theorem heronSeq_quarter_one : heronSeq (1 / 4) 1 = 5 / 8 := by
  rw [heronSeq_succ, heronSeq_zero]
  norm_num

/-- Separation witness showing that the `1 / 4 ≤ x` hypothesis is required for quadratic decay:
at `x = 0` and `n = 1`, `|heronSeq 0 1 - √0| = 1 / 2 > 1 / 4 = (2 : ℝ) ^ (-(2 ^ 1 : ℤ))`. -/
theorem abs_heronSeq_zero_one_sub_sqrt_gt :
    (2 : ℝ) ^ (-(2 ^ 1 : ℤ)) < |heronSeq 0 1 - √0| := by
  rw [heronSeq_zero_eq 1, _root_.Real.sqrt_zero, sub_zero]
  norm_num

end Witnesses

end PaperLib.Real

namespace PaperLib.PNat

section Witnesses

/-- Concrete evaluation `posLog 1 = 0`. -/
@[simp]
theorem posLog_one : posLog 1 = 0 := by
  rw [posLog_eq_clog]
  decide

/-- Concrete evaluation `posLog 2 = 1`. -/
theorem posLog_two : posLog 2 = 1 := by
  rw [posLog_eq_clog]
  decide

/-- Concrete evaluation `posLog 3 = 2`. -/
theorem posLog_three : posLog 3 = 2 := by
  rw [posLog_eq_clog]
  decide

/-- Concrete evaluation `posLog 4 = 2`. -/
theorem posLog_four : posLog 4 = 2 := by
  rw [posLog_eq_clog]
  decide

/-- Concrete evaluation `posLog 5 = 3`. -/
theorem posLog_five : posLog 5 = 3 := by
  rw [posLog_eq_clog]
  decide

end Witnesses

end PaperLib.PNat
