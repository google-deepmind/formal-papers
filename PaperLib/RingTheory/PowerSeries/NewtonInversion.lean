module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Newton–Raphson Inversion and Coefficient Bounds for Formal Power Series

This module formalizes quadratic-convergence Newton–Raphson inversion and truncated series division
for univariate formal power series over commutative rings under standard Lean axioms, together with
the exponential coefficient-growth bound for inverses of integer power series with unit constant
term.

For a commutative ring `R`, a formal power series `φ : R⟦X⟧`, and a unit `u : Rˣ` with
`PowerSeries.constantCoeff φ = ↑u`, the Newton–Raphson operator `g ↦ g + g * (1 - φ * g)` squares
the residual `1 - φ * g` at every step:
`1 - φ * (g + g * (1 - φ * g)) = (1 - φ * g) ^ 2`.
Starting from `C ↑u⁻¹`, the `k`-th iterate agrees with `PowerSeries.invOfUnit φ u` on all
coefficients of index `< 2 ^ k`, even when every intermediate iterate is truncated to degree
`< 2 ^ k` in `R[X]`. Over `ℤ`, if `constantCoeff φ = 1` and `|coeff i φ| ≤ B` for all `1 ≤ i < N`
(with `1 ≤ B`), then `|coeff n (invOfUnit φ 1)| ≤ B * (B + 1) ^ (n - 1)` for all `1 ≤ n < N`; in
particular, if `|coeff i φ| < 2 ^ M`, then `|coeff n (invOfUnit φ 1)| < 2 ^ (n * M)`.

## Main definitions

* `PaperLib.PowerSeries.newtonInvStep`: one Newton–Raphson step `g + g * (1 - φ * g)` in `R⟦X⟧`.
* `PaperLib.PowerSeries.newtonInv`: untruncated Newton–Raphson sequence in `R⟦X⟧`.
* `PaperLib.PowerSeries.newtonInvPoly`: degree-truncated Newton–Raphson sequence in `R[X]`.
* `PaperLib.PowerSeries.divSeriesPoly`: truncated power series division in `R[X]` via
  `newtonInvPoly`.

## Main results

* `PaperLib.PowerSeries.newtonInv_zero`, `PaperLib.PowerSeries.newtonInv_succ`,
  `PaperLib.PowerSeries.newtonInv_succ_eq_add`, `PaperLib.PowerSeries.newtonInvPoly_zero`:
  defining recurrences for Newton–Raphson power series inversion.
* `PaperLib.PowerSeries.one_sub_mul_newtonInvStep`: residual squaring identity
  `1 - φ * newtonInvStep φ g = (1 - φ * g) ^ 2`.
* `PaperLib.PowerSeries.coeff_newtonInv_eq_invOfUnit`: `k` Newton steps match `invOfUnit φ u` on
  all coefficients `< 2 ^ k`.
* `PaperLib.PowerSeries.coeff_newtonInvPoly_eq_invOfUnit`: truncated polynomial Newton iteration
  matches `invOfUnit φ u` on all coefficients `< 2 ^ k`.
* `PaperLib.PowerSeries.coeff_divSeriesPoly_eq`: truncated division matches
  `ψ * invOfUnit φ u` on all coefficients `< N`.
* `PaperLib.PowerSeries.abs_coeff_invOfUnit_le`: over `ℤ`, `|coeff n (invOfUnit φ 1)| ≤
  B * (B + 1) ^ (n - 1)` for `1 ≤ n < N` when `|coeff i φ| ≤ B`.
* `PaperLib.PowerSeries.abs_coeff_invOfUnit_lt_two_pow`: bit-size growth bound
  `|coeff n (invOfUnit φ 1)| < 2 ^ (n * M)` when `|coeff i φ| < 2 ^ M` and `1 ≤ M`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 2nd ed., Cambridge University Press,
  Cambridge, 2003, Chapter 9, Theorems 9.2, 9.4, and 9.6, ISBN 978-0-521-82646-4.
* D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*, 3rd ed.,
  Addison-Wesley, Reading, MA, 1998, Section 4.7, ISBN 0-201-89684-2.
* Christian Elsholtz, Clemens Heuberger, Daniel Krenn, *Algorithmic counting of nonequivalent
  compact Huffman codes*, arXiv:1901.11343 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- One step of Newton–Raphson power series inversion for `φ : R⟦X⟧`:
`g ↦ g + g * (1 - φ * g)`. -/
noncomputable def newtonInvStep (φ g : _root_.PowerSeries R) : _root_.PowerSeries R :=
  g + g * (1 - φ * g)

/-- Untruncated Newton–Raphson sequence approximating `(invOfUnit φ u)` in `R⟦X⟧`, starting from
`C ↑u⁻¹`. -/
noncomputable def newtonInv (φ : _root_.PowerSeries R) (u : Rˣ) : ℕ → _root_.PowerSeries R
  | 0 => _root_.PowerSeries.C (↑(u⁻¹) : R)
  | k + 1 => newtonInvStep φ (newtonInv φ u k)

/-- Truncated polynomial Newton–Raphson sequence in `R[X]`, truncating the `k`-th iterate to degree
`< 2 ^ k` at every step. -/
noncomputable def newtonInvPoly (φ : _root_.PowerSeries R) (u : Rˣ) : ℕ → Polynomial R
  | 0 => Polynomial.C (↑(u⁻¹) : R)
  | k + 1 =>
    let g : _root_.PowerSeries R := ↑(newtonInvPoly φ u k)
    let φTrunc : _root_.PowerSeries R := ↑(_root_.PowerSeries.trunc (2 ^ (k + 1)) φ)
    _root_.PowerSeries.trunc (2 ^ (k + 1)) (newtonInvStep φTrunc g)

/-- Truncated formal power series division of `ψ` by `φ` (with `constantCoeff φ = ↑u`) to precision
`N`, computed via `Nat.clog 2 N` truncated Newton–Raphson steps followed by one truncated
multiplication. -/
noncomputable def divSeriesPoly (ψ φ : _root_.PowerSeries R) (u : Rˣ) (N : ℕ) : Polynomial R :=
  let g : _root_.PowerSeries R := ↑(newtonInvPoly φ u (Nat.clog 2 N))
  let ψTrunc : _root_.PowerSeries R := ↑(_root_.PowerSeries.trunc N ψ)
  _root_.PowerSeries.trunc N (ψTrunc * g)

/-- Initial iterate of untruncated Newton–Raphson power series inversion. -/
@[simp]
theorem newtonInv_zero (φ : _root_.PowerSeries R) (u : Rˣ) :
    newtonInv φ u 0 = _root_.PowerSeries.C (↑(u⁻¹) : R) := by
  unfold newtonInv; rfl

/-- Successor step of untruncated Newton–Raphson power series inversion. -/
@[simp]
theorem newtonInv_succ (φ : _root_.PowerSeries R) (u : Rˣ) (k : ℕ) :
    newtonInv φ u (k + 1) = newtonInvStep φ (newtonInv φ u k) := by
  conv_lhs => unfold newtonInv

/-- Expanded recurrence for untruncated Newton–Raphson power series inversion. -/
theorem newtonInv_succ_eq_add (φ : _root_.PowerSeries R) (u : Rˣ) (k : ℕ) :
    newtonInv φ u (k + 1) =
      newtonInv φ u k + newtonInv φ u k * (1 - φ * newtonInv φ u k) := by
  conv_lhs => unfold newtonInv
  unfold newtonInvStep
  rfl

/-- Initial iterate of truncated polynomial Newton–Raphson power series inversion. -/
@[simp]
theorem newtonInvPoly_zero (φ : _root_.PowerSeries R) (u : Rˣ) :
    newtonInvPoly φ u 0 = Polynomial.C (↑(u⁻¹) : R) := by
  unfold newtonInvPoly; rfl

/-- **Residual Squaring Identity**: one Newton–Raphson step squares the residual `1 - φ * g`. -/
theorem one_sub_mul_newtonInvStep (φ g : _root_.PowerSeries R) :
    1 - φ * newtonInvStep φ g = (1 - φ * g) ^ 2 := by
  unfold newtonInvStep
  ring

/-- After `k` untruncated Newton–Raphson steps, the residual equals
`(1 - φ * C ↑u⁻¹) ^ (2 ^ k)`. -/
theorem one_sub_mul_newtonInv (φ : _root_.PowerSeries R) (u : Rˣ) (k : ℕ) :
    1 - φ * newtonInv φ u k = (1 - φ * _root_.PowerSeries.C (↑(u⁻¹) : R)) ^ (2 ^ k) := by
  induction k with
  | zero => simp only [newtonInv_zero, pow_zero, pow_one]
  | succ k ih =>
    rw [newtonInv_succ, one_sub_mul_newtonInvStep, ih, ← pow_mul, pow_succ]

private lemma coeff_eq_zero_of_lt_pow {ψ : _root_.PowerSeries R}
    (hψ : _root_.PowerSeries.constantCoeff ψ = 0) :
    ∀ {m n : ℕ}, n < m → _root_.PowerSeries.coeff n (ψ ^ m) = 0
  | 0, n, hn => absurd hn (Nat.not_lt_zero n)
  | m + 1, n, hn => by
    rw [pow_succ', _root_.PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : a = 0
    · subst ha
      rw [_root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, hψ, zero_mul]
    · have hb : b < m := by omega
      rw [coeff_eq_zero_of_lt_pow hψ hb, mul_zero]

private lemma coeff_mul_eq_zero_of_prefix_zero {α β : _root_.PowerSeries R} {m : ℕ}
    (hβ : ∀ i < m, _root_.PowerSeries.coeff i β = 0) {n : ℕ} (hn : n < m) :
    _root_.PowerSeries.coeff n (α * β) = 0 := by
  rw [_root_.PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  rw [hβ b (by omega), mul_zero]

private lemma coeff_sq_eq_zero_of_prefix_zero {ψ : _root_.PowerSeries R} {m : ℕ}
    (hψ : ∀ i < m, _root_.PowerSeries.coeff i ψ = 0) {n : ℕ} (hn : n < 2 * m) :
    _root_.PowerSeries.coeff n (ψ ^ 2) = 0 := by
  rw [sq, _root_.PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a, b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  by_cases ha : a < m
  · rw [hψ a ha, zero_mul]
  · have hb : b < m := by omega
    rw [hψ b hb, mul_zero]

/-- If `constantCoeff φ = ↑u`, then `newtonInv φ u k` agrees with `PowerSeries.invOfUnit φ u` on
all coefficients of index `n < 2 ^ k`. -/
theorem coeff_newtonInv_eq_invOfUnit {φ : _root_.PowerSeries R} {u : Rˣ}
    (hφ : _root_.PowerSeries.constantCoeff φ = ↑u) (k : ℕ) {n : ℕ} (hn : n < 2 ^ k) :
    _root_.PowerSeries.coeff n (newtonInv φ u k) =
      _root_.PowerSeries.coeff n (_root_.PowerSeries.invOfUnit φ u) := by
  have hconst :
      _root_.PowerSeries.constantCoeff (1 - φ * _root_.PowerSeries.C (↑(u⁻¹) : R)) = 0 := by
    simp only [map_sub, map_one, map_mul, hφ, _root_.PowerSeries.constantCoeff_C,
      Units.mul_inv, sub_self]
  have hres : ∀ i < 2 ^ k, _root_.PowerSeries.coeff i (1 - φ * newtonInv φ u k) = 0 := by
    intro i hi
    rw [one_sub_mul_newtonInv]
    exact coeff_eq_zero_of_lt_pow hconst hi
  have hdiff : _root_.PowerSeries.invOfUnit φ u - newtonInv φ u k =
      _root_.PowerSeries.invOfUnit φ u * (1 - φ * newtonInv φ u k) := by
    rw [mul_sub, mul_one, ← mul_assoc, _root_.PowerSeries.invOfUnit_mul φ u hφ, one_mul]
  have hzero : _root_.PowerSeries.coeff n
      (_root_.PowerSeries.invOfUnit φ u - newtonInv φ u k) = 0 := by
    rw [hdiff]
    exact coeff_mul_eq_zero_of_prefix_zero hres hn
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

private lemma coeff_residual_newtonInvPoly_eq_zero {φ : _root_.PowerSeries R} {u : Rˣ}
    (hφ : _root_.PowerSeries.constantCoeff φ = ↑u) :
    ∀ (k : ℕ) {n : ℕ}, n < 2 ^ k →
      _root_.PowerSeries.coeff n
        (1 - φ * (↑(newtonInvPoly φ u k) : _root_.PowerSeries R)) = 0
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    rw [_root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, newtonInvPoly_zero,
      Polynomial.coe_C]
    simp only [map_sub, map_one, map_mul, hφ, _root_.PowerSeries.constantCoeff_C,
      Units.mul_inv, sub_self]
  | k + 1, n, hn => by
    set g : _root_.PowerSeries R := ↑(newtonInvPoly φ u k)
    set M := 2 ^ (k + 1)
    set φT : _root_.PowerSeries R := ↑(_root_.PowerSeries.trunc M φ)
    have hM : M = 2 * 2 ^ k := by dsimp only [M]; rw [pow_succ']
    have hpoly : (↑(newtonInvPoly φ u (k + 1)) : _root_.PowerSeries R) =
        (↑(_root_.PowerSeries.trunc M (newtonInvStep φT g)) : _root_.PowerSeries R) := rfl
    have hstep_agree :
        _root_.PowerSeries.coeff n
          (1 - φ * (↑(newtonInvPoly φ u (k + 1)) : _root_.PowerSeries R)) =
        _root_.PowerSeries.coeff n (1 - φ * newtonInvStep φ g) := by
      rw [hpoly, map_sub, map_sub]
      congr 1
      rw [_root_.PowerSeries.coeff_mul, _root_.PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      have hb : b < M := by omega
      congr 1
      rw [_root_.PowerSeries.coeff_coe_trunc_of_lt hb]
      simp only [newtonInvStep, map_add, add_right_inj]
      rw [_root_.PowerSeries.coeff_mul, _root_.PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨c, d⟩ hcd ↦ ?_
      rw [Finset.mem_antidiagonal] at hcd
      congr 1
      simp only [map_sub, sub_right_inj]
      rw [_root_.PowerSeries.coeff_mul, _root_.PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨e, f⟩ hef ↦ ?_
      rw [Finset.mem_antidiagonal] at hef
      have he : e < M := by omega
      rw [_root_.PowerSeries.coeff_coe_trunc_of_lt he]
    rw [hstep_agree, one_sub_mul_newtonInvStep]
    refine coeff_sq_eq_zero_of_prefix_zero (m := 2 ^ k) ?_ (by omega)
    intro i hi
    exact coeff_residual_newtonInvPoly_eq_zero hφ k hi

/-- **Truncated Newton–Raphson Inversion Correctness**: for `constantCoeff φ = ↑u`, the `k`-th
truncated polynomial iterate `newtonInvPoly φ u k` agrees with `PowerSeries.invOfUnit φ u` on all
coefficients of index `n < 2 ^ k`. -/
theorem coeff_newtonInvPoly_eq_invOfUnit {φ : _root_.PowerSeries R} {u : Rˣ}
    (hφ : _root_.PowerSeries.constantCoeff φ = ↑u) (k : ℕ) {n : ℕ} (hn : n < 2 ^ k) :
    (newtonInvPoly φ u k).coeff n =
      _root_.PowerSeries.coeff n (_root_.PowerSeries.invOfUnit φ u) := by
  set g : _root_.PowerSeries R := ↑(newtonInvPoly φ u k)
  have hcoe : (newtonInvPoly φ u k).coeff n = _root_.PowerSeries.coeff n g :=
    (Polynomial.coeff_coe (newtonInvPoly φ u k) n).symm
  rw [hcoe]
  have hdiff : _root_.PowerSeries.invOfUnit φ u - g =
      _root_.PowerSeries.invOfUnit φ u * (1 - φ * g) := by
    rw [mul_sub, mul_one, ← mul_assoc, _root_.PowerSeries.invOfUnit_mul φ u hφ, one_mul]
  have hzero : _root_.PowerSeries.coeff n (_root_.PowerSeries.invOfUnit φ u - g) = 0 := by
    rw [hdiff]
    exact coeff_mul_eq_zero_of_prefix_zero
      (fun i hi ↦ coeff_residual_newtonInvPoly_eq_zero hφ k hi) hn
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero.symm

/-- **Truncated Power Series Division Correctness**: for `constantCoeff φ = ↑u`,
`divSeriesPoly ψ φ u N` agrees with `ψ * PowerSeries.invOfUnit φ u` on all coefficients `n < N`
(and vanishes for `n ≥ N`). -/
theorem coeff_divSeriesPoly_eq {ψ φ : _root_.PowerSeries R} {u : Rˣ}
    (hφ : _root_.PowerSeries.constantCoeff φ = ↑u) (N n : ℕ) :
    (divSeriesPoly ψ φ u N).coeff n =
      if n < N then _root_.PowerSeries.coeff n (ψ * _root_.PowerSeries.invOfUnit φ u) else 0 := by
  unfold divSeriesPoly
  rw [_root_.PowerSeries.coeff_trunc]
  split_ifs with hn
  · rw [_root_.PowerSeries.coeff_mul, _root_.PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    have ha : a < N := by omega
    have hb_N : b < N := by omega
    have hb_pow : b < 2 ^ Nat.clog 2 N :=
      lt_of_lt_of_le hb_N (Nat.le_pow_clog (by decide) N)
    rw [_root_.PowerSeries.coeff_coe_trunc_of_lt ha, Polynomial.coeff_coe,
      coeff_newtonInvPoly_eq_invOfUnit hφ (Nat.clog 2 N) hb_pow]
  · rfl

end CommRing

/-! ### Coefficient growth bounds for integer power series inversion -/

section IntBounds

private lemma sum_geometric_telescope (B : ℤ) (m : ℕ) :
    1 + (∑ j ∈ Finset.range m, B * (B + 1) ^ j) = (B + 1) ^ m := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]
    ring

/-- **Coefficient Growth Bound for Power Series Inversion** (von zur Gathen–Gerhard, Theorem 9.6):
if `φ : ℤ⟦X⟧` satisfies `constantCoeff φ = 1` and `|coeff i φ| ≤ B` for all `1 ≤ i < N` (with
`0 ≤ B`), then for every `n` with `1 ≤ n < N`,
`|coeff n (invOfUnit φ 1)| ≤ B * (B + 1) ^ (n - 1)`. -/
theorem abs_coeff_invOfUnit_le {φ : _root_.PowerSeries ℤ}
    (hφ₀ : _root_.PowerSeries.constantCoeff φ = 1) {N : ℕ} {B : ℤ} (hB : 0 ≤ B)
    (hφ : ∀ i : ℕ, 1 ≤ i → i < N → |_root_.PowerSeries.coeff i φ| ≤ B) :
    ∀ {n : ℕ}, 1 ≤ n → n < N →
      |_root_.PowerSeries.coeff n (_root_.PowerSeries.invOfUnit φ 1)| ≤
        B * (B + 1) ^ (n - 1) := by
  intro n hn₁ hnN
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hφ_unit : _root_.PowerSeries.constantCoeff φ = ↑(1 : ℤˣ) := hφ₀
    have hprod0 :
        _root_.PowerSeries.coeff n (φ * _root_.PowerSeries.invOfUnit φ 1) = 0 := by
      rw [_root_.PowerSeries.mul_invOfUnit φ 1 hφ_unit, _root_.PowerSeries.coeff_one,
        ite_eq_right (by omega)]
    rw [_root_.PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ _root_.PowerSeries.coeff a φ *
          _root_.PowerSeries.coeff b (_root_.PowerSeries.invOfUnit φ 1)),
      Finset.sum_range_succ', _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ₀,
      one_mul, Nat.sub_zero] at hprod0
    have hneg_eq :
        _root_.PowerSeries.coeff n (_root_.PowerSeries.invOfUnit φ 1) =
          -(∑ j ∈ Finset.range n,
              _root_.PowerSeries.coeff (n - j) φ *
                _root_.PowerSeries.coeff j (_root_.PowerSeries.invOfUnit φ 1)) := by
      have hrefl :
          (∑ k ∈ Finset.range n,
            _root_.PowerSeries.coeff (k + 1) φ *
              _root_.PowerSeries.coeff (n - (k + 1)) (_root_.PowerSeries.invOfUnit φ 1)) =
          ∑ j ∈ Finset.range n,
            _root_.PowerSeries.coeff (n - j) φ *
              _root_.PowerSeries.coeff j (_root_.PowerSeries.invOfUnit φ 1) := by
        rw [← Finset.sum_range_reflect (fun j ↦
          _root_.PowerSeries.coeff (n - j) φ *
            _root_.PowerSeries.coeff j (_root_.PowerSeries.invOfUnit φ 1)) n]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have h1 : k + 1 = n - (n - 1 - k) := by omega
        have h2 : n - (k + 1) = n - 1 - k := by omega
        rw [h2, h1]
      rw [hrefl] at hprod0
      linarith
    rw [hneg_eq, abs_neg]
    calc |∑ j ∈ Finset.range n,
            _root_.PowerSeries.coeff (n - j) φ *
              _root_.PowerSeries.coeff j (_root_.PowerSeries.invOfUnit φ 1)|
        ≤ ∑ j ∈ Finset.range n,
            |_root_.PowerSeries.coeff (n - j) φ *
              _root_.PowerSeries.coeff j (_root_.PowerSeries.invOfUnit φ 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range n,
            |_root_.PowerSeries.coeff (n - j) φ| *
              |_root_.PowerSeries.coeff j (_root_.PowerSeries.invOfUnit φ 1)| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j ∈ Finset.range n,
            B * |_root_.PowerSeries.coeff j (_root_.PowerSeries.invOfUnit φ 1)| := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact mul_le_mul_of_nonneg_right (hφ (n - j) (by omega) (by omega)) (abs_nonneg _)
      _ = B * ∑ j ∈ Finset.range n,
            |_root_.PowerSeries.coeff j (_root_.PowerSeries.invOfUnit φ 1)| := by
          rw [Finset.mul_sum]
      _ ≤ B * (B + 1) ^ (n - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ hB
          rcases n with _ | m
          · omega
          · rw [Nat.add_sub_cancel, Finset.sum_range_succ']
            have h0 : |_root_.PowerSeries.coeff 0 (_root_.PowerSeries.invOfUnit φ 1)| = 1 := by
              rw [_root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
                _root_.PowerSeries.constantCoeff_invOfUnit]
              rfl
            rw [h0, add_comm]
            calc 1 + ∑ k ∈ Finset.range m,
                    |_root_.PowerSeries.coeff (k + 1) (_root_.PowerSeries.invOfUnit φ 1)|
                ≤ 1 + ∑ k ∈ Finset.range m, B * (B + 1) ^ k := by
                  gcongr with k hk
                  rw [Finset.mem_range] at hk
                  simpa only [Nat.add_sub_cancel] using ih (k + 1) (by omega) (by omega) (by omega)
              _ = (B + 1) ^ m := sum_geometric_telescope B m

/-- **Bit-Size Growth Bound for Power Series Inversion**: if `φ : ℤ⟦X⟧` has `constantCoeff φ = 1`
and `|coeff i φ| < 2 ^ M` for all `1 ≤ i < N` (with `1 ≤ M`), then for every `n` with `1 ≤ n < N`,
`|coeff n (invOfUnit φ 1)| < (2 : ℤ) ^ (n * M)`. -/
theorem abs_coeff_invOfUnit_lt_two_pow {φ : _root_.PowerSeries ℤ}
    (hφ₀ : _root_.PowerSeries.constantCoeff φ = 1) {N M : ℕ} (hM : 1 ≤ M)
    (hφ : ∀ i : ℕ, 1 ≤ i → i < N → |_root_.PowerSeries.coeff i φ| < (2 : ℤ) ^ M)
    {n : ℕ} (hn₁ : 1 ≤ n) (hnN : n < N) :
    |_root_.PowerSeries.coeff n (_root_.PowerSeries.invOfUnit φ 1)| < (2 : ℤ) ^ (n * M) := by
  set B : ℤ := (2 : ℤ) ^ M - 1
  have h2M_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ M := by
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℤ) ^ M := pow_le_pow_right₀ (by decide) hM
  have hB_nonneg : 0 ≤ B := by omega
  have hφ_le : ∀ i : ℕ, 1 ≤ i → i < N → |_root_.PowerSeries.coeff i φ| ≤ B := by
    intro i hi₁ hiN
    have := hφ i hi₁ hiN
    omega
  have hle := abs_coeff_invOfUnit_le hφ₀ hB_nonneg hφ_le hn₁ hnN
  have hB1 : B + 1 = (2 : ℤ) ^ M := sub_add_cancel _ _
  rw [hB1] at hle
  have hpow_pos : (0 : ℤ) < ((2 : ℤ) ^ M) ^ (n - 1) := by positivity
  calc |_root_.PowerSeries.coeff n (_root_.PowerSeries.invOfUnit φ 1)|
      ≤ ((2 : ℤ) ^ M - 1) * ((2 : ℤ) ^ M) ^ (n - 1) := hle
    _ < (2 : ℤ) ^ M * ((2 : ℤ) ^ M) ^ (n - 1) :=
        mul_lt_mul_of_pos_right (sub_one_lt _) hpow_pos
    _ = ((2 : ℤ) ^ M) ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel hn₁]
    _ = (2 : ℤ) ^ (n * M) := by
        rw [← pow_mul, mul_comm]

private example :
    let φ : _root_.PowerSeries ℤ := 1 - _root_.PowerSeries.C 3 * _root_.PowerSeries.X
    _root_.PowerSeries.coeff 1 (_root_.PowerSeries.invOfUnit φ 1) = 3 ∧
      |_root_.PowerSeries.coeff 2 (_root_.PowerSeries.invOfUnit φ 1)| < (2 : ℤ) ^ (2 * 2) := by
  intro φ
  have hφ₀ : _root_.PowerSeries.constantCoeff φ = 1 := by
    simp only [φ, map_sub, map_one, map_mul, _root_.PowerSeries.constantCoeff_C,
      _root_.PowerSeries.constantCoeff_X, mul_zero, sub_zero]
  have hcoeff1 : _root_.PowerSeries.coeff 1 φ = -3 := by
    rw [show φ = 1 - _root_.PowerSeries.C 3 * _root_.PowerSeries.X from rfl, map_sub,
      _root_.PowerSeries.coeff_one, ite_eq_right (by decide), _root_.PowerSeries.coeff_C_mul,
      _root_.PowerSeries.coeff_one_X]
    norm_num
  have hcoeff2 : _root_.PowerSeries.coeff 2 φ = 0 := by
    rw [show φ = 1 - _root_.PowerSeries.C 3 * _root_.PowerSeries.X from rfl, map_sub,
      _root_.PowerSeries.coeff_one, ite_eq_right (by decide), _root_.PowerSeries.coeff_C_mul,
      _root_.PowerSeries.coeff_X, ite_eq_right (by decide)]
    norm_num
  have h1 : _root_.PowerSeries.coeff 1 (_root_.PowerSeries.invOfUnit φ 1) = 3 := by
    rw [_root_.PowerSeries.coeff_invOfUnit, ite_eq_right (by decide), inv_one, Units.val_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b ↦
        if b < 1 then
          _root_.PowerSeries.coeff a φ *
            _root_.PowerSeries.coeff b (_root_.PowerSeries.invOfUnit φ 1)
        else 0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, lt_self_iff_false, ↓reduceIte, add_zero, zero_lt_one,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply,
      _root_.PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one, hcoeff1]
    norm_num
  refine ⟨h1, abs_coeff_invOfUnit_lt_two_pow hφ₀ (N := 3) (M := 2) (by decide) ?_ (by decide)
    (by decide)⟩
  intro i hi₁ hi₃
  have hi_cases : i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl
  · rw [hcoeff1]; norm_num
  · rw [hcoeff2]; norm_num

end IntBounds

end PowerSeries

end PaperLib
