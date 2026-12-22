module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Homogeneous Order-Two Difference Equations, Casoratians, and Minimal Solutions

This module develops foundational algebraic and analytic infrastructure for linear homogeneous
second-order difference equations `x (n + 2) = p n * x (n + 1) + q n * x n`:

1. **Tail and global solution predicates (`DifferenceEquation.IsOrderTwoSolFrom`,
   `DifferenceEquation.IsOrderTwoSol`)**: linearity, uniqueness from two consecutive values,
   shift equivalence, and explicit backward extension from a tail index `N` whenever `q k ≠ 0`
   for `k < N` (`DifferenceEquation.extendFromTail`).
2. **Discrete Casoratian and variation of parameters (`DifferenceEquation.casoratian`)**:
   one-step and `m`-step product identities, basis spanning without nonvanishing hypotheses on
   `q`, and discrete Lagrange variation of parameters
   (`DifferenceEquation.isOrderTwoSolFrom_of_casoratian_variation`).
3. **Minimal (subdominant) solutions (`DifferenceEquation.IsMinimalSol`)**: uniqueness up to
   nonzero scalar multiple, automatic nonvanishing of the Casoratian with any non-proportional
   eventually nonzero solution (`DifferenceEquation.casoratian_ne_zero_of_tendsto_div_zero`), and
   characterization and backward extension of minimality without requiring `q n ≠ 0` on the tail
   (`DifferenceEquation.isMinimalSol_of_tendsto_div_zero`,
   `DifferenceEquation.isMinimalSol_extendFromTail`).
4. **Weighted sequence contractions, discrete tail envelopes, and infinite products**:
   pointwise-box Banach fixed-point theorem
   (`DifferenceEquation.exists_seq_fixedPoint_of_contraction`), backward one-step fixed points
   (`DifferenceEquation.exists_tail_backward_fixedPoint`), `c₀`/`ℓ¹`/`ℓ²` step-envelope propagation
   (`DifferenceEquation.tendsto_zero_of_le_add_mul`, `DifferenceEquation.summable_of_le_add_mul`,
   `DifferenceEquation.summable_sq_of_le_add_mul`), and convergent nonvanishing infinite
   products over complete normed fields (`DifferenceEquation.tendsto_prod_one_add_of_summable_norm`,
   `DifferenceEquation.tendsto_div_prod_of_ratio_summable`).

## Main declarations

* `DifferenceEquation.IsOrderTwoSolFrom`, `DifferenceEquation.IsOrderTwoSol`,
  `DifferenceEquation.extendFromTail`, `DifferenceEquation.isOrderTwoSol_extendFromTail`
* `DifferenceEquation.casoratian`, `DifferenceEquation.casoratian_eq_prod_of_isOrderTwoSol`,
  `DifferenceEquation.exists_linear_comb_of_casoratian_ne_zero`,
  `DifferenceEquation.isOrderTwoSolFrom_of_casoratian_variation`
* `DifferenceEquation.IsMinimalSol`, `DifferenceEquation.IsMinimalSol.unique_up_to_const`,
  `DifferenceEquation.casoratian_ne_zero_of_tendsto_div_zero`,
  `DifferenceEquation.isMinimalSol_of_tendsto_div_zero`,
  `DifferenceEquation.isMinimalSol_extendFromTail`
* `DifferenceEquation.exists_seq_fixedPoint_of_contraction`,
  `DifferenceEquation.exists_tail_backward_fixedPoint`
* `DifferenceEquation.tendsto_zero_of_le_add_mul`, `DifferenceEquation.summable_of_le_add_mul`,
  `DifferenceEquation.summable_sq_of_le_add_mul`
* `DifferenceEquation.tendsto_prod_one_add_of_summable_norm`,
  `DifferenceEquation.tendsto_div_prod_of_ratio_summable`

## References

* Davide Batic, Marek Nowakowski, *The mathematical foundations of the asymptotic iteration
  method*, arXiv:2303.03262 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric
open scoped Topology

namespace DifferenceEquation

/-! ### 1. Order-two homogeneous difference equations and tail extension -/

section OrderTwoSemiring

variable {R : Type*} [Semiring R]

/-- A sequence `x : ℕ → R` solves the homogeneous order-two difference equation
`x (n + 2) = p n * x (n + 1) + q n * x n` from tail index `N` onward. -/
@[expose] def IsOrderTwoSolFrom (p q : ℕ → R) (N : ℕ) (x : ℕ → R) : Prop :=
  ∀ n : ℕ, N ≤ n → x (n + 2) = p n * x (n + 1) + q n * x n

/-- Definitional formula for `DifferenceEquation.IsOrderTwoSolFrom`. -/
theorem isOrderTwoSolFrom_def (p q : ℕ → R) (N : ℕ) (x : ℕ → R) :
    IsOrderTwoSolFrom p q N x = ∀ n : ℕ, N ≤ n → x (n + 2) = p n * x (n + 1) + q n * x n :=
  rfl

/-- Characterization of `DifferenceEquation.IsOrderTwoSolFrom`. -/
@[simp, grind =]
theorem isOrderTwoSolFrom_iff {p q : ℕ → R} {N : ℕ} {x : ℕ → R} :
    IsOrderTwoSolFrom p q N x ↔ ∀ n : ℕ, N ≤ n → x (n + 2) = p n * x (n + 1) + q n * x n :=
  Iff.rfl

/-- A sequence `x : ℕ → R` solves the homogeneous order-two difference equation
`x (n + 2) = p n * x (n + 1) + q n * x n` for all `n : ℕ`. -/
@[expose] def IsOrderTwoSol (p q : ℕ → R) (x : ℕ → R) : Prop :=
  ∀ n : ℕ, x (n + 2) = p n * x (n + 1) + q n * x n

/-- Definitional formula for `DifferenceEquation.IsOrderTwoSol`. -/
theorem isOrderTwoSol_def (p q : ℕ → R) (x : ℕ → R) :
    IsOrderTwoSol p q x = ∀ n : ℕ, x (n + 2) = p n * x (n + 1) + q n * x n :=
  rfl

/-- Characterization of `DifferenceEquation.IsOrderTwoSol`. -/
@[simp, grind =]
theorem isOrderTwoSol_iff {p q : ℕ → R} {x : ℕ → R} :
    IsOrderTwoSol p q x ↔ ∀ n : ℕ, x (n + 2) = p n * x (n + 1) + q n * x n :=
  Iff.rfl

/-- Global solutions coincide with tail solutions starting at `N = 0`. -/
theorem isOrderTwoSol_iff_isOrderTwoSolFrom_zero {p q x : ℕ → R} :
    IsOrderTwoSol p q x ↔ IsOrderTwoSolFrom p q 0 x := by
  simp [isOrderTwoSol_iff, isOrderTwoSolFrom_iff]

/-- Every global solution restricts to a tail solution from any index `N`. -/
theorem IsOrderTwoSol.isOrderTwoSolFrom {p q x : ℕ → R} (hx : IsOrderTwoSol p q x) (N : ℕ) :
    IsOrderTwoSolFrom p q N x :=
  fun n _ ↦ hx n

/-- Tail monotonicity of `DifferenceEquation.IsOrderTwoSolFrom`. -/
theorem IsOrderTwoSolFrom.mono {p q x : ℕ → R} {M N : ℕ}
    (hx : IsOrderTwoSolFrom p q M x) (hMN : M ≤ N) :
    IsOrderTwoSolFrom p q N x :=
  fun n hn ↦ hx n (le_trans hMN hn)

/-- Congruence of `DifferenceEquation.IsOrderTwoSolFrom` on `{n | N ≤ n}`. -/
theorem IsOrderTwoSolFrom.congr {p p' q q' x x' : ℕ → R} {N : ℕ}
    (hx : IsOrderTwoSolFrom p q N x)
    (hp : Set.EqOn p p' (Set.Ici N)) (hq : Set.EqOn q q' (Set.Ici N))
    (hxx' : Set.EqOn x x' (Set.Ici N)) :
    IsOrderTwoSolFrom p' q' N x' := by
  intro n hn
  have h1 : N ≤ n + 1 := Nat.le_succ_of_le hn
  have h2 : N ≤ n + 2 := Nat.le_succ_of_le h1
  rw [← hxx' h2, ← hxx' h1, ← hxx' hn, ← hp hn, ← hq hn]
  exact hx n hn

/-- Shifting a sequence by `N` turns a tail solution from `N` into a global solution of the
shifted equation. -/
theorem isOrderTwoSol_shift_iff {p q x : ℕ → R} {N : ℕ} :
    IsOrderTwoSol (fun k ↦ p (N + k)) (fun k ↦ q (N + k)) (fun k ↦ x (N + k)) ↔
      IsOrderTwoSolFrom p q N x := by
  constructor
  · intro h n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa [Nat.add_assoc] using h k
  · intro h k
    simpa [Nat.add_assoc] using h (N + k) (Nat.le_add_right N k)

/-- The zero sequence solves every homogeneous order-two equation from any index `N`. -/
theorem isOrderTwoSolFrom_zero (p q : ℕ → R) (N : ℕ) : IsOrderTwoSolFrom p q N 0 := by
  simp [isOrderTwoSolFrom_iff]

/-- The zero sequence solves every global homogeneous order-two equation. -/
theorem isOrderTwoSol_zero (p q : ℕ → R) : IsOrderTwoSol p q 0 := by
  simp [isOrderTwoSol_iff]

/-- Sum of two tail solutions. -/
theorem IsOrderTwoSolFrom.add {p q x y : ℕ → R} {N : ℕ}
    (hx : IsOrderTwoSolFrom p q N x) (hy : IsOrderTwoSolFrom p q N y) :
    IsOrderTwoSolFrom p q N (x + y) := by
  intro n hn
  simp only [Pi.add_apply, hx n hn, hy n hn, mul_add]
  abel_nf

/-- Sum of two global solutions. -/
theorem IsOrderTwoSol.add {p q x y : ℕ → R}
    (hx : IsOrderTwoSol p q x) (hy : IsOrderTwoSol p q y) :
    IsOrderTwoSol p q (x + y) :=
  isOrderTwoSol_iff_isOrderTwoSolFrom_zero.mpr
    ((hx.isOrderTwoSolFrom 0).add (hy.isOrderTwoSolFrom 0))

/-- Right scalar multiplication preserves tail solutions over any semiring. -/
theorem IsOrderTwoSolFrom.mul_const {p q x : ℕ → R} {N : ℕ}
    (hx : IsOrderTwoSolFrom p q N x) (c : R) :
    IsOrderTwoSolFrom p q N (fun n ↦ x n * c) := by
  intro n hn
  dsimp only
  rw [hx n hn, add_mul, mul_assoc, mul_assoc]

/-- Right scalar multiplication preserves global solutions over any semiring. -/
theorem IsOrderTwoSol.mul_const {p q x : ℕ → R}
    (hx : IsOrderTwoSol p q x) (c : R) :
    IsOrderTwoSol p q (fun n ↦ x n * c) :=
  isOrderTwoSol_iff_isOrderTwoSolFrom_zero.mpr ((hx.isOrderTwoSolFrom 0).mul_const c)

/-- Tail uniqueness: two tail solutions from `N` agreeing at `N` and `N + 1` agree for all
`n ≥ N`. -/
theorem eqOn_Ici_of_isOrderTwoSolFrom {p q x y : ℕ → R} {N : ℕ}
    (hx : IsOrderTwoSolFrom p q N x) (hy : IsOrderTwoSolFrom p q N y)
    (h0 : x N = y N) (h1 : x (N + 1) = y (N + 1)) :
    ∀ n : ℕ, N ≤ n → x n = y n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | m + 2 =>
      have hm : x (N + m) = y (N + m) := ih m (by omega)
      have hm1 : x (N + (m + 1)) = y (N + (m + 1)) := ih (m + 1) (by omega)
      rw [show N + (m + 2) = (N + m) + 2 by omega, hx (N + m) (Nat.le_add_right N m),
        hy (N + m) (Nat.le_add_right N m), show (N + m) + 1 = N + (m + 1) by omega, hm, hm1]

/-- Global uniqueness: two global solutions agreeing at `0` and `1` are identical. -/
theorem eq_of_isOrderTwoSol {p q x y : ℕ → R}
    (hx : IsOrderTwoSol p q x) (hy : IsOrderTwoSol p q y)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y :=
  funext fun n ↦ eqOn_Ici_of_isOrderTwoSolFrom (hx.isOrderTwoSolFrom 0) (hy.isOrderTwoSolFrom 0)
    h0 h1 n (Nat.zero_le n)

end OrderTwoSemiring

section OrderTwoCommAndRing

/-- Left scalar multiplication preserves tail solutions over a commutative semiring. -/
theorem IsOrderTwoSolFrom.const_mul {R : Type*} [CommSemiring R] {p q x : ℕ → R} {N : ℕ}
    (hx : IsOrderTwoSolFrom p q N x) (c : R) :
    IsOrderTwoSolFrom p q N (fun n ↦ c * x n) := by
  simpa only [mul_comm _ c] using hx.mul_const c

/-- Left scalar multiplication preserves global solutions over a commutative semiring. -/
theorem IsOrderTwoSol.const_mul {R : Type*} [CommSemiring R] {p q x : ℕ → R}
    (hx : IsOrderTwoSol p q x) (c : R) :
    IsOrderTwoSol p q (fun n ↦ c * x n) :=
  isOrderTwoSol_iff_isOrderTwoSolFrom_zero.mpr ((hx.isOrderTwoSolFrom 0).const_mul c)

/-- Negation preserves tail solutions over a ring. -/
theorem IsOrderTwoSolFrom.neg {R : Type*} [Ring R] {p q x : ℕ → R} {N : ℕ}
    (hx : IsOrderTwoSolFrom p q N x) :
    IsOrderTwoSolFrom p q N (-x) := by
  intro n hn
  simp only [Pi.neg_apply, hx n hn, mul_neg, neg_add]

/-- Negation preserves global solutions over a ring. -/
theorem IsOrderTwoSol.neg {R : Type*} [Ring R] {p q x : ℕ → R}
    (hx : IsOrderTwoSol p q x) :
    IsOrderTwoSol p q (-x) :=
  isOrderTwoSol_iff_isOrderTwoSolFrom_zero.mpr (hx.isOrderTwoSolFrom 0).neg

/-- Difference of two tail solutions over a ring. -/
theorem IsOrderTwoSolFrom.sub {R : Type*} [Ring R] {p q x y : ℕ → R} {N : ℕ}
    (hx : IsOrderTwoSolFrom p q N x) (hy : IsOrderTwoSolFrom p q N y) :
    IsOrderTwoSolFrom p q N (x - y) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

/-- Difference of two global solutions over a ring. -/
theorem IsOrderTwoSol.sub {R : Type*} [Ring R] {p q x y : ℕ → R}
    (hx : IsOrderTwoSol p q x) (hy : IsOrderTwoSol p q y) :
    IsOrderTwoSol p q (x - y) :=
  isOrderTwoSol_iff_isOrderTwoSolFrom_zero.mpr
    ((hx.isOrderTwoSolFrom 0).sub (hy.isOrderTwoSolFrom 0))

end OrderTwoCommAndRing

section TailExtension

variable {K : Type*} [Field K]

/-- Single backward step extending a sequence solving `x (n + 2) = p n * x (n + 1) + q n * x n`
from `k + 1` back to `k` by setting value `(u (k + 2) - p k * u (k + 1)) / q k` at index `k`. -/
@[expose] def extendStep (p q : ℕ → K) (k : ℕ) (u : ℕ → K) (n : ℕ) : K :=
  if n = k then (u (k + 2) - p k * u (k + 1)) / q k else u n

/-- Definitional formula for `DifferenceEquation.extendStep`. -/
theorem extendStep_def (p q : ℕ → K) (k : ℕ) (u : ℕ → K) (n : ℕ) :
    extendStep p q k u n = if n = k then (u (k + 2) - p k * u (k + 1)) / q k else u n :=
  rfl

/-- Evaluation of `DifferenceEquation.extendStep` at the newly filled index `k`. -/
@[simp, grind =]
theorem extendStep_self (p q : ℕ → K) (k : ℕ) (u : ℕ → K) :
    extendStep p q k u k = (u (k + 2) - p k * u (k + 1)) / q k := by
  simp [extendStep]

/-- Evaluation of `DifferenceEquation.extendStep` away from index `k`. -/
theorem extendStep_of_ne (p q : ℕ → K) {k n : ℕ} (hnk : n ≠ k) (u : ℕ → K) :
    extendStep p q k u n = u n := by
  simp [extendStep, hnk]

/-- Recursive backward extension of a tail sequence `u` from index `N` down to `0` along
`x (n + 2) = p n * x (n + 1) + q n * x n`. -/
@[expose] def extendFromTail (p q : ℕ → K) : ℕ → (ℕ → K) → ℕ → K
  | 0, u => u
  | k + 1, u => extendFromTail p q k (extendStep p q k u)

/-- Base evaluation of `DifferenceEquation.extendFromTail` at `N = 0`. -/
@[simp, grind =]
theorem extendFromTail_zero (p q u : ℕ → K) : extendFromTail p q 0 u = u := rfl

/-- Step identity for `DifferenceEquation.extendFromTail`. -/
@[simp, grind =]
theorem extendFromTail_succ (p q : ℕ → K) (k : ℕ) (u : ℕ → K) :
    extendFromTail p q (k + 1) u = extendFromTail p q k (extendStep p q k u) := rfl

/-- `DifferenceEquation.extendFromTail` agrees with `u` on all tail indices `n ≥ N`. -/
theorem extendFromTail_eq_of_le (p q : ℕ → K) :
    ∀ (N : ℕ) (u : ℕ → K) {n : ℕ}, N ≤ n → extendFromTail p q N u n = u n
  | 0, _, _, _ => rfl
  | k + 1, u, n, hn => by
    rw [extendFromTail_succ, extendFromTail_eq_of_le p q k (extendStep p q k u) (by omega),
      extendStep_of_ne p q (by omega)]

/-- If `u` solves `x (n + 2) = p n * x (n + 1) + q n * x n` from `N` onward and `q k ≠ 0` for
all `k < N`, then `extendFromTail p q N u` is a global solution. -/
theorem isOrderTwoSol_extendFromTail {p q u : ℕ → K} :
    ∀ {N : ℕ}, (∀ k < N, q k ≠ 0) → IsOrderTwoSolFrom p q N u →
      IsOrderTwoSol p q (extendFromTail p q N u)
  | 0, _, hu => isOrderTwoSol_iff_isOrderTwoSolFrom_zero.mpr hu
  | k + 1, hq, hu => by
    rw [extendFromTail_succ]
    refine isOrderTwoSol_extendFromTail (fun j hj ↦ hq j (Nat.lt_succ_of_lt hj)) ?_
    intro n hn
    by_cases hnk : n = k
    · subst hnk
      have hqk : q n ≠ 0 := hq n (Nat.lt_succ_self n)
      simp only [extendStep_self, extendStep_of_ne p q (by omega : n + 1 ≠ n),
        extendStep_of_ne p q (by omega : n + 2 ≠ n)]
      field_simp [hqk]
      ring
    · have hk1 : k + 1 ≤ n := Nat.lt_of_le_of_ne hn (Ne.symm hnk)
      simp only [extendStep_of_ne p q (by omega : n ≠ k),
        extendStep_of_ne p q (by omega : n + 1 ≠ k),
        extendStep_of_ne p q (by omega : n + 2 ≠ k)]
      exact hu n hk1

end TailExtension

/-! ### 2. Discrete Casoratian and Lagrange variation of parameters -/

section CasoratianRing

/-- The discrete Casoratian `W(x, y)(n) = x n * y (n + 1) - x (n + 1) * y n` of two sequences. -/
@[expose] def casoratian {R : Type*} [Ring R] (x y : ℕ → R) (n : ℕ) : R :=
  x n * y (n + 1) - x (n + 1) * y n

/-- Definitional formula for `DifferenceEquation.casoratian`. -/
theorem casoratian_def {R : Type*} [Ring R] (x y : ℕ → R) (n : ℕ) :
    casoratian x y n = x n * y (n + 1) - x (n + 1) * y n :=
  rfl

/-- Unfolding helper for `DifferenceEquation.casoratian`. -/
@[grind =]
theorem casoratian_apply {R : Type*} [Ring R] (x y : ℕ → R) (n : ℕ) :
    casoratian x y n = x n * y (n + 1) - x (n + 1) * y n :=
  rfl

end CasoratianRing

section CasoratianCommRing

variable {R : Type*} [CommRing R]

/-- The Casoratian of a sequence with itself vanishes identically. -/
@[simp]
theorem casoratian_self (x : ℕ → R) (n : ℕ) : casoratian x x n = 0 := by
  simp [casoratian_def, mul_comm]

/-- Antisymmetry of the discrete Casoratian. -/
theorem casoratian_antisymm (x y : ℕ → R) (n : ℕ) :
    casoratian x y n = -casoratian y x n := by
  simp only [casoratian_def]
  ring

/-- Left scalar linearity of the discrete Casoratian. -/
theorem casoratian_const_mul_left (c : R) (x y : ℕ → R) (n : ℕ) :
    casoratian (fun k ↦ c * x k) y n = c * casoratian x y n := by
  simp only [casoratian_def]
  ring

/-- Right scalar linearity of the discrete Casoratian. -/
theorem casoratian_const_mul_right (c : R) (x y : ℕ → R) (n : ℕ) :
    casoratian x (fun k ↦ c * y k) n = c * casoratian x y n := by
  simp only [casoratian_def]
  ring

/-- One-step recurrence for the Casoratian of two tail solutions:
`casoratian x y (n + 1) = (-q n) * casoratian x y n` for `n ≥ N`. -/
theorem casoratian_succ_eq_of_isOrderTwoSolFrom {p q x y : ℕ → R} {N n : ℕ}
    (hx : IsOrderTwoSolFrom p q N x) (hy : IsOrderTwoSolFrom p q N y) (hn : N ≤ n) :
    casoratian x y (n + 1) = (-q n) * casoratian x y n := by
  simp only [casoratian_def, hx n hn, hy n hn]
  ring

/-- `m`-step product formula for the Casoratian of two tail solutions from index `N`. -/
theorem casoratian_add_eq_prod_of_isOrderTwoSolFrom {p q x y : ℕ → R} {N : ℕ}
    (hx : IsOrderTwoSolFrom p q N x) (hy : IsOrderTwoSolFrom p q N y) (m : ℕ) :
    casoratian x y (N + m) = (∏ j ∈ Finset.range m, (-q (N + j))) * casoratian x y N := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show N + (m + 1) = (N + m) + 1 by omega,
      casoratian_succ_eq_of_isOrderTwoSolFrom hx hy (Nat.le_add_right N m),
      ih, Finset.prod_range_succ]
    ring

/-- Global product formula `W(x, y)(m) = (∏ j < m, -q j) * W(x, y)(0)` for global solutions. -/
theorem casoratian_eq_prod_of_isOrderTwoSol {p q x y : ℕ → R}
    (hx : IsOrderTwoSol p q x) (hy : IsOrderTwoSol p q y) (m : ℕ) :
    casoratian x y m = (∏ j ∈ Finset.range m, (-q j)) * casoratian x y 0 := by
  simpa using casoratian_add_eq_prod_of_isOrderTwoSolFrom
    (hx.isOrderTwoSolFrom 0) (hy.isOrderTwoSolFrom 0) m

end CasoratianCommRing

section CasoratianField

variable {K : Type*} [Field K]

/-- Over a field, any two tail solutions from `N` with `casoratian x y N ≠ 0` span every
tail solution from `N` on `{n | N ≤ n}`, without requiring `q n ≠ 0`. -/
theorem exists_linear_comb_of_casoratian_ne_zero {p q x y z : ℕ → K} {N : ℕ}
    (hx : IsOrderTwoSolFrom p q N x) (hy : IsOrderTwoSolFrom p q N y)
    (hW : casoratian x y N ≠ 0) (hz : IsOrderTwoSolFrom p q N z) :
    ∃ a b : K, ∀ n : ℕ, N ≤ n → z n = a * x n + b * y n := by
  let a : K := (z N * y (N + 1) - z (N + 1) * y N) / casoratian x y N
  let b : K := (x N * z (N + 1) - x (N + 1) * z N) / casoratian x y N
  have ha0 : a * x N + b * y N = z N := by
    dsimp only [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hW, casoratian_def]
    ring
  have ha1 : a * x (N + 1) + b * y (N + 1) = z (N + 1) := by
    dsimp only [a, b]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hW, casoratian_def]
    ring
  exact ⟨a, b, eqOn_Ici_of_isOrderTwoSolFrom hz ((hx.const_mul a).add (hy.const_mul b))
    ha0.symm ha1.symm⟩

/-- Global spanning property: two global solutions with `casoratian x y 0 ≠ 0` span every global
solution over `K`. -/
theorem exists_linear_comb_of_casoratian_zero_ne_zero {p q x y z : ℕ → K}
    (hx : IsOrderTwoSol p q x) (hy : IsOrderTwoSol p q y)
    (hW : casoratian x y 0 ≠ 0) (hz : IsOrderTwoSol p q z) :
    ∃ a b : K, z = fun n ↦ a * x n + b * y n := by
  obtain ⟨a, b, hab⟩ := exists_linear_comb_of_casoratian_ne_zero
    (hx.isOrderTwoSolFrom 0) (hy.isOrderTwoSolFrom 0) hW (hz.isOrderTwoSolFrom 0)
  exact ⟨a, b, funext fun n ↦ hab n (Nat.zero_le n)⟩

/-- **Discrete Lagrange variation of parameters**: given arbitrary ansatz sequences `y₁, y₂` with
nonvanishing shifted Casoratians `W n = casoratian y₁ y₂ (n + 1) ≠ 0` for `n ≥ N`, if `(α, β)`
solves the first-order difference system driven by the residuals
`Rᵢ n = yᵢ (n + 2) - p n * yᵢ (n + 1) - q n * yᵢ n`, then `x n = α n * y₁ n + β n * y₂ n`
solves `x (n + 2) = p n * x (n + 1) + q n * x n` for all `n ≥ N`. -/
theorem isOrderTwoSolFrom_of_casoratian_variation {p q y₁ y₂ α β : ℕ → K} {N : ℕ}
    (hW : ∀ n, N ≤ n → casoratian y₁ y₂ (n + 1) ≠ 0)
    (hα : ∀ n, N ≤ n → α (n + 1) - α n =
      y₂ (n + 1) * (α n * (y₁ (n + 2) - p n * y₁ (n + 1) - q n * y₁ n) +
        β n * (y₂ (n + 2) - p n * y₂ (n + 1) - q n * y₂ n)) / casoratian y₁ y₂ (n + 1))
    (hβ : ∀ n, N ≤ n → β (n + 1) - β n =
      -(y₁ (n + 1) * (α n * (y₁ (n + 2) - p n * y₁ (n + 1) - q n * y₁ n) +
        β n * (y₂ (n + 2) - p n * y₂ (n + 1) - q n * y₂ n))) / casoratian y₁ y₂ (n + 1)) :
    IsOrderTwoSolFrom p q N (fun n ↦ α n * y₁ n + β n * y₂ n) := by
  intro n hn
  have hWn : casoratian y₁ y₂ (n + 1) ≠ 0 := hW n hn
  have hWn1 : casoratian y₁ y₂ (n + 2) ≠ 0 := hW (n + 1) (Nat.le_succ_of_le hn)
  have hαn := hα n hn
  have hβn := hβ n hn
  have hαn1 := hα (n + 1) (Nat.le_succ_of_le hn)
  have hβn1 := hβ (n + 1) (Nat.le_succ_of_le hn)
  have hαn_eq : α (n + 1) = α n +
      y₂ (n + 1) * (α n * (y₁ (n + 2) - p n * y₁ (n + 1) - q n * y₁ n) +
        β n * (y₂ (n + 2) - p n * y₂ (n + 1) - q n * y₂ n)) / casoratian y₁ y₂ (n + 1) :=
    eq_add_of_sub_eq' hαn
  have hβn_eq : β (n + 1) = β n +
      -(y₁ (n + 1) * (α n * (y₁ (n + 2) - p n * y₁ (n + 1) - q n * y₁ n) +
        β n * (y₂ (n + 2) - p n * y₂ (n + 1) - q n * y₂ n))) / casoratian y₁ y₂ (n + 1) :=
    eq_add_of_sub_eq' hβn
  have hαn1_eq : α (n + 2) = α (n + 1) +
      y₂ (n + 2) * (α (n + 1) * (y₁ (n + 3) - p (n + 1) * y₁ (n + 2) - q (n + 1) * y₁ (n + 1)) +
        β (n + 1) * (y₂ (n + 3) - p (n + 1) * y₂ (n + 2) - q (n + 1) * y₂ (n + 1))) /
        casoratian y₁ y₂ (n + 2) :=
    eq_add_of_sub_eq' hαn1
  have hβn1_eq : β (n + 2) = β (n + 1) +
      -(y₁ (n + 2) * (α (n + 1) * (y₁ (n + 3) - p (n + 1) * y₁ (n + 2) - q (n + 1) * y₁ (n + 1)) +
        β (n + 1) * (y₂ (n + 3) - p (n + 1) * y₂ (n + 2) - q (n + 1) * y₂ (n + 1)))) /
        casoratian y₁ y₂ (n + 2) :=
    eq_add_of_sub_eq' hβn1
  have h1 : α (n + 2) * y₁ (n + 2) + β (n + 2) * y₂ (n + 2) =
      α (n + 1) * y₁ (n + 2) + β (n + 1) * y₂ (n + 2) := by
    rw [hαn1_eq, hβn1_eq]
    ring
  have h3 : α (n + 1) * y₁ (n + 1) + β (n + 1) * y₂ (n + 1) =
      α n * y₁ (n + 1) + β n * y₂ (n + 1) := by
    rw [hαn_eq, hβn_eq]
    ring
  have h2 : α (n + 1) * y₁ (n + 2) + β (n + 1) * y₂ (n + 2) =
      α n * y₁ (n + 2) + β n * y₂ (n + 2) -
        (α n * (y₁ (n + 2) - p n * y₁ (n + 1) - q n * y₁ n) +
          β n * (y₂ (n + 2) - p n * y₂ (n + 1) - q n * y₂ n)) *
            casoratian y₁ y₂ (n + 1) / casoratian y₁ y₂ (n + 1) := by
    rw [hαn_eq, hβn_eq, casoratian_def]
    ring
  dsimp only
  rw [h1, h3, h2, mul_div_cancel_right₀ _ hWn]
  ring

end CasoratianField

/-! ### 3. Minimal solutions of order-two difference equations -/

section MinimalSol

variable {K : Type*} [NormedField K]

/-- A global solution `ψ` of `x (n + 2) = p n * x (n + 1) + q n * x n` is *minimal* (subdominant)
if it is not identically zero and every non-proportional global solution `x` is eventually nonzero
with `ψ n / x n → 0`. -/
@[expose] def IsMinimalSol (p q ψ : ℕ → K) : Prop :=
  IsOrderTwoSol p q ψ ∧ (∃ n : ℕ, ψ n ≠ 0) ∧
    ∀ x : ℕ → K, IsOrderTwoSol p q x → (∀ c : K, ∃ n : ℕ, x n ≠ c * ψ n) →
      (∀ᶠ n in atTop, x n ≠ 0) ∧ Tendsto (fun n ↦ ψ n / x n) atTop (𝓝 0)

/-- Definitional formula for `DifferenceEquation.IsMinimalSol`. -/
theorem isMinimalSol_def (p q ψ : ℕ → K) :
    IsMinimalSol p q ψ = (IsOrderTwoSol p q ψ ∧ (∃ n : ℕ, ψ n ≠ 0) ∧
      ∀ x : ℕ → K, IsOrderTwoSol p q x → (∀ c : K, ∃ n : ℕ, x n ≠ c * ψ n) →
        (∀ᶠ n in atTop, x n ≠ 0) ∧ Tendsto (fun n ↦ ψ n / x n) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `DifferenceEquation.IsMinimalSol`. -/
@[simp, grind =]
theorem isMinimalSol_iff {p q ψ : ℕ → K} :
    IsMinimalSol p q ψ ↔ IsOrderTwoSol p q ψ ∧ (∃ n : ℕ, ψ n ≠ 0) ∧
      ∀ x : ℕ → K, IsOrderTwoSol p q x → (∀ c : K, ∃ n : ℕ, x n ≠ c * ψ n) →
        (∀ᶠ n in atTop, x n ≠ 0) ∧ Tendsto (fun n ↦ ψ n / x n) atTop (𝓝 0) :=
  Iff.rfl

/-- A minimal solution is in particular a global solution. -/
theorem IsMinimalSol.isOrderTwoSol {p q ψ : ℕ → K} (hψ : IsMinimalSol p q ψ) :
    IsOrderTwoSol p q ψ :=
  hψ.1

/-- A minimal solution takes a nonzero value at some index. -/
theorem IsMinimalSol.exists_ne_zero {p q ψ : ℕ → K} (hψ : IsMinimalSol p q ψ) :
    ∃ n : ℕ, ψ n ≠ 0 :=
  hψ.2.1

/-- Nonzero scalar multiples of a minimal solution remain minimal. -/
theorem IsMinimalSol.const_mul {p q ψ : ℕ → K} (hψ : IsMinimalSol p q ψ) {c : K} (hc : c ≠ 0) :
    IsMinimalSol p q (fun n ↦ c * ψ n) := by
  refine ⟨hψ.1.const_mul c, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hψ.2.1
    exact ⟨n, mul_ne_zero hc hn⟩
  · intro x hx hnp
    have hnp' : ∀ d : K, ∃ n : ℕ, x n ≠ d * ψ n := by
      intro d
      obtain ⟨n, hn⟩ := hnp (d * c⁻¹)
      refine ⟨n, fun h ↦ hn ?_⟩
      rw [h, ← mul_assoc, mul_assoc d c⁻¹ c, inv_mul_cancel₀ hc, mul_one]
    obtain ⟨hnev, hlim⟩ := hψ.2.2 x hx hnp'
    refine ⟨hnev, ?_⟩
    simpa only [mul_div_assoc, mul_zero] using hlim.const_mul c

/-- Any two minimal solutions of the same equation differ by a nonzero constant factor. -/
theorem IsMinimalSol.unique_up_to_const {p q ψ φ : ℕ → K}
    (hψ : IsMinimalSol p q ψ) (hφ : IsMinimalSol p q φ) :
    ∃ c : K, c ≠ 0 ∧ φ = fun n ↦ c * ψ n := by
  by_contra hnone
  have hnot_mul_ψ : ∀ c : K, ∃ n : ℕ, φ n ≠ c * ψ n := by
    intro c
    by_contra hc
    push Not at hc
    obtain ⟨n, hn⟩ := hφ.2.1
    have hc0 : c ≠ 0 := fun h0 ↦ hn (by rw [hc n, h0, zero_mul])
    exact hnone ⟨c, hc0, funext hc⟩
  have hnot_mul_φ : ∀ d : K, ∃ n : ℕ, ψ n ≠ d * φ n := by
    intro d
    by_contra hd
    push Not at hd
    obtain ⟨n, hn⟩ := hψ.2.1
    have hd0 : d ≠ 0 := fun h0 ↦ hn (by rw [hd n, h0, zero_mul])
    exact hnot_mul_ψ d⁻¹ |>.elim fun k hk ↦ hk <| by
      rw [hd k, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
  obtain ⟨hφev, hψdiv⟩ := hψ.2.2 φ hφ.1 hnot_mul_ψ
  obtain ⟨hψev, hφdiv⟩ := hφ.2.2 ψ hψ.1 hnot_mul_φ
  have hone : (fun _ : ℕ ↦ (1 : K)) =ᶠ[atTop] fun n ↦ (ψ n / φ n) * (φ n / ψ n) := by
    filter_upwards [hψev, hφev] with n hψn hφn
    field_simp [hψn, hφn]
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : K)) atTop (𝓝 0) := by
    simpa using (hψdiv.mul hφdiv).congr' hone.symm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1)

/-- If two tail solutions `ψ` and `u` from `N` satisfy `∃ n ≥ N, ψ n ≠ 0`, `∀ᶠ n, u n ≠ 0`,
and `ψ n / u n → 0`, then `casoratian ψ u N ≠ 0` (without requiring `q n ≠ 0`). -/
theorem casoratian_ne_zero_of_tendsto_div_zero {p q ψ u : ℕ → K} {N : ℕ}
    (hψ : IsOrderTwoSolFrom p q N ψ) (hu : IsOrderTwoSolFrom p q N u)
    (hψnz : ∃ n : ℕ, N ≤ n ∧ ψ n ≠ 0) (huev : ∀ᶠ n in atTop, u n ≠ 0)
    (hlim : Tendsto (fun n ↦ ψ n / u n) atTop (𝓝 0)) :
    casoratian ψ u N ≠ 0 := by
  intro hW
  have hpair : ∃ c : K, ψ N = c * u N ∧ ψ (N + 1) = c * u (N + 1) := by
    by_cases huN : u N = 0
    · by_cases huN1 : u (N + 1) = 0
      · have hzero := eqOn_Ici_of_isOrderTwoSolFrom hu (isOrderTwoSolFrom_zero p q N) huN huN1
        obtain ⟨n, hn⟩ := eventually_atTop.mp huev
        exact (hn (max n N) (le_max_left n N) (hzero (max n N) (le_max_right n N))).elim
      · refine ⟨ψ (N + 1) / u (N + 1), ?_, (div_mul_cancel₀ _ huN1).symm⟩
        rw [casoratian_def] at hW
        have hmul : ψ N * u (N + 1) = ψ (N + 1) * u N := sub_eq_zero.mp hW
        rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_right₀ _ huN1]
    · refine ⟨ψ N / u N, (div_mul_cancel₀ _ huN).symm, ?_⟩
      rw [casoratian_def] at hW
      have hmul : ψ N * u (N + 1) = ψ (N + 1) * u N := sub_eq_zero.mp hW
      rw [div_mul_eq_mul_div, hmul, mul_div_cancel_right₀ _ huN]
  obtain ⟨c, hc0, hc1⟩ := hpair
  have hprop : ∀ n : ℕ, N ≤ n → ψ n = c * u n :=
    eqOn_Ici_of_isOrderTwoSolFrom hψ (hu.const_mul c) hc0 hc1
  by_cases hc : c = 0
  · obtain ⟨n, hnN, hnψ⟩ := hψnz
    exact hnψ (by rw [hprop n hnN, hc, zero_mul])
  · have hev : (fun _ : ℕ ↦ c) =ᶠ[atTop] fun n ↦ ψ n / u n := by
      filter_upwards [huev, eventually_ge_atTop N] with n hne hnN
      rw [hprop n hnN, mul_div_cancel_right₀ _ hne]
    exact hc (tendsto_nhds_unique tendsto_const_nhds (hlim.congr' hev.symm))

/-- Every solution pair `(ψ, u)` of `x (n + 2) = p n * x (n + 1) + q n * x n` with `ψ`
nontrivial, `u` eventually nonzero, and `ψ n / u n → 0` certifies that `ψ` is minimal. -/
theorem isMinimalSol_of_tendsto_div_zero {p q ψ u : ℕ → K}
    (hψ : IsOrderTwoSol p q ψ) (hu : IsOrderTwoSol p q u)
    (hψnz : ∃ n : ℕ, ψ n ≠ 0) (huev : ∀ᶠ n in atTop, u n ≠ 0)
    (hlim : Tendsto (fun n ↦ ψ n / u n) atTop (𝓝 0)) :
    IsMinimalSol p q ψ := by
  have hW : casoratian ψ u 0 ≠ 0 :=
    casoratian_ne_zero_of_tendsto_div_zero (hψ.isOrderTwoSolFrom 0) (hu.isOrderTwoSolFrom 0)
      (by obtain ⟨n, hn⟩ := hψnz; exact ⟨n, Nat.zero_le n, hn⟩) huev hlim
  refine ⟨hψ, hψnz, fun x hx hnp ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_linear_comb_of_casoratian_zero_ne_zero hψ hu hW hx
  have hb : b ≠ 0 := by
    intro hb0
    obtain ⟨n, hn⟩ := hnp a
    exact hn (by simp [hb0])
  have hratio : Tendsto (fun n ↦ (a * ψ n + b * u n) / u n) atTop (𝓝 b) := by
    have hev : (fun n ↦ a * (ψ n / u n) + b) =ᶠ[atTop] fun n ↦ (a * ψ n + b * u n) / u n := by
      filter_upwards [huev] with n hn
      field_simp [hn]
    have ht : Tendsto (fun n ↦ a * (ψ n / u n) + b) atTop (𝓝 b) := by
      simpa using (hlim.const_mul a).add tendsto_const_nhds
    exact ht.congr' hev
  have hxev : ∀ᶠ n in atTop, a * ψ n + b * u n ≠ 0 := by
    filter_upwards [hratio.eventually_ne hb, huev] with n hne hnu
    intro hx0
    apply hne
    rw [hx0, zero_div]
  have hψx : Tendsto (fun n ↦ ψ n / (a * ψ n + b * u n)) atTop (𝓝 0) := by
    have hev : (fun n ↦ (ψ n / u n) / ((a * ψ n + b * u n) / u n)) =ᶠ[atTop]
        fun n ↦ ψ n / (a * ψ n + b * u n) := by
      filter_upwards [huev] with n hnu
      rw [div_div_div_cancel_right₀ hnu]
    simpa [zero_div] using (hlim.div hratio hb).congr' hev
  exact ⟨hxev, hψx⟩

/-- Backward extension of a subdominant tail pair `(ψ₀, u₀)` from `N` to `0` yields a global
minimal solution `extendFromTail p q N ψ₀` whenever `q k ≠ 0` for all `k < N`. -/
theorem isMinimalSol_extendFromTail {p q ψ₀ u₀ : ℕ → K} {N : ℕ}
    (hq : ∀ k < N, q k ≠ 0)
    (hψ₀ : IsOrderTwoSolFrom p q N ψ₀) (hu₀ : IsOrderTwoSolFrom p q N u₀)
    (hψnz : ∃ n : ℕ, N ≤ n ∧ ψ₀ n ≠ 0) (huev : ∀ᶠ n in atTop, u₀ n ≠ 0)
    (hlim : Tendsto (fun n ↦ ψ₀ n / u₀ n) atTop (𝓝 0)) :
    IsMinimalSol p q (extendFromTail p q N ψ₀) := by
  let ψ := extendFromTail p q N ψ₀
  let u := extendFromTail p q N u₀
  have hψ : IsOrderTwoSol p q ψ := isOrderTwoSol_extendFromTail hq hψ₀
  have hu : IsOrderTwoSol p q u := isOrderTwoSol_extendFromTail hq hu₀
  have hψnz' : ∃ n : ℕ, ψ n ≠ 0 := by
    obtain ⟨n, hn, hne⟩ := hψnz
    exact ⟨n, by simpa only [ψ, extendFromTail_eq_of_le p q N ψ₀ hn] using hne⟩
  have huev' : ∀ᶠ n in atTop, u n ≠ 0 := by
    filter_upwards [huev, eventually_ge_atTop N] with n hne hn
    simpa only [u, extendFromTail_eq_of_le p q N u₀ hn] using hne
  have hlim' : Tendsto (fun n ↦ ψ n / u n) atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [ψ, u, extendFromTail_eq_of_le p q N _ hn]
  exact isMinimalSol_of_tendsto_div_zero hψ hu hψnz' huev' hlim'

end MinimalSol

/-! ### 4. Weighted-box Banach fixed point and discrete step envelopes -/

section BanachFixedPoint

/-- Weighted-box Banach fixed-point theorem for sequence operators `T : (ℕ → E) → (ℕ → E)` in a
complete normed additive commutative group `E`: any contraction with factor `θ ∈ [0, 1)`
preserving the pointwise box `{u | ∀ n, ‖u n - u₀ n‖ ≤ M n}` admits a unique fixed point in that
box. -/
theorem exists_seq_fixedPoint_of_contraction
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {T : (ℕ → E) → (ℕ → E)} {u₀ : ℕ → E} {M : ℕ → ℝ} {θ : ℝ}
    (hM : ∀ n : ℕ, 0 ≤ M n) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hmap : ∀ u : ℕ → E, (∀ n : ℕ, ‖u n - u₀ n‖ ≤ M n) → ∀ n : ℕ, ‖T u n - u₀ n‖ ≤ M n)
    (hlip : ∀ u v : ℕ → E, (∀ n : ℕ, ‖u n - u₀ n‖ ≤ M n) → (∀ n : ℕ, ‖v n - u₀ n‖ ≤ M n) →
      ∀ c : ℝ, 0 ≤ c → (∀ n : ℕ, ‖u n - v n‖ ≤ c * M n) →
      ∀ n : ℕ, ‖T u n - T v n‖ ≤ (θ * c) * M n) :
    ∃! u : ℕ → E, (∀ n : ℕ, ‖u n - u₀ n‖ ≤ M n) ∧ T u = u := by
  let iter : ℕ → (ℕ → E) := fun k ↦ Nat.iterate T k u₀
  have hiter_box : ∀ k n : ℕ, ‖iter k n - u₀ n‖ ≤ M n := by
    intro k
    induction k with
    | zero => intro n; simpa [iter] using hM n
    | succ k ih =>
      intro n
      simpa only [iter, Function.iterate_succ_apply'] using hmap (iter k) ih n
  have hiter_diff : ∀ k n : ℕ, ‖iter (k + 1) n - iter k n‖ ≤ θ ^ k * M n := by
    intro k
    induction k with
    | zero =>
      intro n
      simpa [iter] using hmap u₀ (fun m ↦ by simpa using hM m) n
    | succ k ih =>
      intro n
      have h1 := hlip (iter (k + 1)) (iter k) (hiter_box (k + 1)) (hiter_box k)
        (θ ^ k) (pow_nonneg hθ₀ k) ih n
      simpa only [iter, Function.iterate_succ_apply', pow_succ'] using h1
  have hcauchy : ∀ n : ℕ, CauchySeq (fun k ↦ iter k n) := fun n ↦
    cauchySeq_of_le_geometric θ (M n) hθ₁ fun k ↦ by
      rw [dist_eq_norm, norm_sub_rev]
      simpa only [mul_comm (M n)] using hiter_diff k n
  let uStar : ℕ → E := fun n ↦ limUnder atTop (fun k ↦ iter k n)
  have huStar_tend : ∀ n : ℕ, Tendsto (fun k ↦ iter k n) atTop (𝓝 (uStar n)) := fun n ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy n))
  have huStar_box : ∀ n : ℕ, ‖uStar n - u₀ n‖ ≤ M n := fun n ↦
    le_of_tendsto ((huStar_tend n).sub tendsto_const_nhds).norm
      (Eventually.of_forall fun k ↦ hiter_box k n)
  have huStar_dist : ∀ k n : ℕ, ‖iter k n - uStar n‖ ≤ (θ ^ k / (1 - θ)) * M n := by
    intro k n
    have hle := dist_le_of_le_geometric_of_tendsto θ (M n) hθ₁
      (fun j ↦ by
        rw [dist_eq_norm, norm_sub_rev]
        simpa only [mul_comm (M n)] using hiter_diff j n)
      (huStar_tend n) k
    rw [dist_eq_norm] at hle
    simpa only [div_mul_eq_mul_div, mul_comm (M n)] using hle
  have huStar_fix : T uStar = uStar := by
    ext n
    have hT_tend : Tendsto (fun k ↦ T (iter k) n) atTop (𝓝 (T uStar n)) := by
      have hbound : ∀ k : ℕ,
          ‖T (iter k) n - T uStar n‖ ≤ (θ * (θ ^ k / (1 - θ))) * M n :=
        fun k ↦ hlip (iter k) uStar (hiter_box k) huStar_box (θ ^ k / (1 - θ))
          (div_nonneg (pow_nonneg hθ₀ k) (by linarith)) (huStar_dist k) n
      have hzero : Tendsto (fun k ↦ (θ * (θ ^ k / (1 - θ))) * M n) atTop (𝓝 0) := by
        have hpow : Tendsto (fun k : ℕ ↦ θ ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁
        simpa using (((hpow.div_const (1 - θ)).const_mul θ).mul_const (M n))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun _ ↦ norm_nonneg _) hbound
    have hshift : Tendsto (fun k ↦ T (iter k) n) atTop (𝓝 (uStar n)) := by
      simpa only [Function.comp_def, iter, Function.iterate_succ_apply'] using
        (huStar_tend n).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hT_tend hshift
  refine ⟨uStar, ⟨huStar_box, huStar_fix⟩, ?_⟩
  rintro v ⟨hv_box, hv_fix⟩
  ext n
  have hstep : ∀ k m : ℕ, ‖v m - uStar m‖ ≤ (2 * θ ^ k) * M m := by
    intro k
    induction k with
    | zero =>
      intro m
      simpa [two_mul] using (norm_sub_le_norm_sub_add_norm_sub (v m) (u₀ m) (uStar m)).trans
        (add_le_add (hv_box m) (by simpa [norm_sub_rev] using huStar_box m))
    | succ k ih =>
      intro m
      rw [← hv_fix, ← huStar_fix]
      have h1 := hlip v uStar hv_box huStar_box (2 * θ ^ k) (by positivity) ih m
      simpa only [pow_succ', show θ * (2 * θ ^ k) = 2 * (θ * θ ^ k) by ring] using h1
  have hzero : Tendsto (fun k ↦ (2 * θ ^ k) * M n) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).const_mul 2).mul_const (M n))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds hzero
    (Eventually.of_forall fun k ↦ hstep k n)))

/-- Backward one-step contraction fixed-point theorem: if `f n` preserves `‖f n y - u₀ n‖ ≤ M n`
from `n ≥ N` and is `θ`-Lipschitz relative to `M (n + 1) ≤ M n`, then there exists a tail
solution `u` satisfying `u n = f n (u (n + 1))` and `‖u n - u₀ n‖ ≤ M n` for all `n ≥ N`. -/
theorem exists_tail_backward_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E → E} {u₀ : ℕ → E} {M : ℕ → ℝ} {N : ℕ} {θ : ℝ}
    (hM : ∀ n : ℕ, N ≤ n → 0 ≤ M n) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hmap : ∀ n : ℕ, N ≤ n → ∀ y : E, ‖y - u₀ (n + 1)‖ ≤ M (n + 1) → ‖f n y - u₀ n‖ ≤ M n)
    (hlip : ∀ n : ℕ, N ≤ n → ∀ y₁ y₂ : E,
      ‖y₁ - u₀ (n + 1)‖ ≤ M (n + 1) → ‖y₂ - u₀ (n + 1)‖ ≤ M (n + 1) →
      ∀ c : ℝ, 0 ≤ c → ‖y₁ - y₂‖ ≤ c * M (n + 1) → ‖f n y₁ - f n y₂‖ ≤ (θ * c) * M n) :
    ∃ u : ℕ → E, ∀ n : ℕ, N ≤ n → ‖u n - u₀ n‖ ≤ M n ∧ u n = f n (u (n + 1)) := by
  let M' : ℕ → ℝ := fun n ↦ if N ≤ n then M n else 0
  let T : (ℕ → E) → (ℕ → E) := fun u n ↦ if N ≤ n then f n (u (n + 1)) else u₀ n
  have hM' : ∀ n : ℕ, 0 ≤ M' n := fun n ↦ by
    by_cases hn : N ≤ n <;> simp [M', hn, hM]
  have hmap' : ∀ u : ℕ → E, (∀ n : ℕ, ‖u n - u₀ n‖ ≤ M' n) →
      ∀ n : ℕ, ‖T u n - u₀ n‖ ≤ M' n := fun u hu n ↦ by
    by_cases hn : N ≤ n
    · simp only [T, M', hn, ↓reduceIte]
      refine hmap n hn (u (n + 1)) ?_
      simpa only [M', Nat.le_succ_of_le hn, ↓reduceIte] using hu (n + 1)
    · simp [T, M', hn]
  have hlip' : ∀ u v : ℕ → E, (∀ n : ℕ, ‖u n - u₀ n‖ ≤ M' n) →
      (∀ n : ℕ, ‖v n - u₀ n‖ ≤ M' n) → ∀ c : ℝ, 0 ≤ c →
      (∀ n : ℕ, ‖u n - v n‖ ≤ c * M' n) → ∀ n : ℕ, ‖T u n - T v n‖ ≤ (θ * c) * M' n :=
    fun u v hu hv c hc huv n ↦ by
      by_cases hn : N ≤ n
      · simp only [T, M', hn, ↓reduceIte]
        exact hlip n hn (u (n + 1)) (v (n + 1))
          (by simpa only [M', Nat.le_succ_of_le hn, ↓reduceIte] using hu (n + 1))
          (by simpa only [M', Nat.le_succ_of_le hn, ↓reduceIte] using hv (n + 1))
          c hc (by simpa only [M', Nat.le_succ_of_le hn, ↓reduceIte] using huv (n + 1))
      · simp [T, M', hn]
  obtain ⟨u, ⟨hu_box, hu_fix⟩, -⟩ :=
    exists_seq_fixedPoint_of_contraction hM' hθ₀ hθ₁ hmap' hlip'
  refine ⟨u, fun n hn ↦ ⟨?_, ?_⟩⟩
  · simpa only [M', hn, ↓reduceIte] using hu_box n
  · have := congrFun hu_fix n
    simpa only [T, hn, ↓reduceIte] using this.symm

end BanachFixedPoint

section StepEnvelopes

/-- `c₀` propagation for contractive forward envelopes: if `0 ≤ a n ≤ B n + θ * a (n + 1)`
for `n ≥ N` with `θ ∈ [0, 1)`, `a` bounded on `[N, ∞)`, and `B n → 0`, then `a n → 0`. -/
theorem tendsto_zero_of_le_add_mul {a B : ℕ → ℝ} {N : ℕ} {θ C : ℝ}
    (ha₀ : ∀ n : ℕ, N ≤ n → 0 ≤ a n)
    (hstep : ∀ n : ℕ, N ≤ n → a n ≤ B n + θ * a (n + 1))
    (hbound : ∀ n : ℕ, N ≤ n → a n ≤ C)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hB : Tendsto B atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  have hC : 0 ≤ C := le_trans (ha₀ N le_rfl) (hbound N le_rfl)
  have hiter : ∀ k : ℕ, ∀ n : ℕ, N ≤ n →
      a n ≤ (∑ j ∈ Finset.range k, θ ^ j * B (n + j)) + θ ^ k * a (n + k) := by
    intro k
    induction k with
    | zero => intro n _; simp
    | succ k ih =>
      intro n hn
      have hkn : N ≤ n + k := le_trans hn (Nat.le_add_right n k)
      have h1 := ih n hn
      have h2 := hstep (n + k) hkn
      have hcomb : θ ^ k * (B (n + k) + θ * a (n + k + 1)) =
          θ ^ k * B (n + k) + θ ^ (k + 1) * a (n + (k + 1)) := by
        rw [pow_succ', Nat.add_assoc]
        ring
      calc a n ≤ (∑ j ∈ Finset.range k, θ ^ j * B (n + j)) + θ ^ k * a (n + k) := h1
        _ ≤ (∑ j ∈ Finset.range k, θ ^ j * B (n + j)) +
              θ ^ k * (B (n + k) + θ * a (n + k + 1)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left h2 (pow_nonneg hθ₀ k)) _
        _ = (∑ j ∈ Finset.range (k + 1), θ ^ j * B (n + j)) + θ ^ (k + 1) * a (n + (k + 1)) := by
            rw [Finset.sum_range_succ, hcomb]
            ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ ↦ θ ^ k * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ₀ hθ₁).mul_const C
  obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds (half_pos hε))).exists
  have hBsmall : ∀ᶠ m in atTop, B m < (1 - θ) * (ε / 2) :=
    hB.eventually (gt_mem_nhds (by positivity))
  obtain ⟨M, hM⟩ := eventually_atTop.mp hBsmall
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N M) hn
  have hnM : M ≤ n := le_trans (le_max_right N M) hn
  have hsum_le : ∑ j ∈ Finset.range k, θ ^ j * B (n + j) ≤
      ((1 - θ) * (ε / 2)) * ∑ j ∈ Finset.range k, θ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc θ ^ j * B (n + j)
      _ ≤ θ ^ j * ((1 - θ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left (hM (n + j) (le_trans hnM (Nat.le_add_right n j))).le
            (pow_nonneg hθ₀ j)
      _ = (1 - θ) * (ε / 2) * θ ^ j := mul_comm _ _
  have hgeom : (1 - θ) * ∑ j ∈ Finset.range k, θ ^ j = 1 - θ ^ k := by
    simpa only [mul_comm (1 - θ)] using geom_sum_mul_neg θ k
  have hsum_bound : ∑ j ∈ Finset.range k, θ ^ j * B (n + j) ≤ (1 - θ ^ k) * (ε / 2) := by
    calc ∑ j ∈ Finset.range k, θ ^ j * B (n + j)
      _ ≤ ((1 - θ) * (ε / 2)) * ∑ j ∈ Finset.range k, θ ^ j := hsum_le
      _ = ((1 - θ) * ∑ j ∈ Finset.range k, θ ^ j) * (ε / 2) := by ring
      _ = (1 - θ ^ k) * (ε / 2) := by rw [hgeom]
  have hrem_bound : θ ^ k * a (n + k) ≤ θ ^ k * C :=
    mul_le_mul_of_nonneg_left (hbound (n + k) (le_trans hnN (Nat.le_add_right n k)))
      (pow_nonneg hθ₀ k)
  have ha_nonneg : 0 ≤ a n := ha₀ n hnN
  have hlt : a n < ε := by
    have hle1 : a n ≤ (1 - θ ^ k) * (ε / 2) + θ ^ k * C :=
      (hiter k n hnN).trans (add_le_add hsum_bound hrem_bound)
    have hpow_nn : 0 ≤ θ ^ k := pow_nonneg hθ₀ k
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ha_nonneg]
  exact hlt

/-- `ℓ¹` propagation for contractive forward envelopes: if `0 ≤ a n ≤ B n + θ * a (n + 1)`
for `n ≥ N` with `θ ∈ [0, 1)`, `a` bounded on `[N, ∞)`, and `Summable B`, then `Summable a`. -/
theorem summable_of_le_add_mul {a B : ℕ → ℝ} {N : ℕ} {θ C : ℝ}
    (ha₀ : ∀ n : ℕ, N ≤ n → 0 ≤ a n)
    (hstep : ∀ n : ℕ, N ≤ n → a n ≤ B n + θ * a (n + 1))
    (hbound : ∀ n : ℕ, N ≤ n → a n ≤ C)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hB₀ : ∀ n : ℕ, N ≤ n → 0 ≤ B n) (hB : Summable B) :
    Summable a := by
  have hBshift : Summable fun k : ℕ ↦ B (N + k) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff N).mpr hB
  have hsum_tail : Summable fun k : ℕ ↦ a (N + k) := by
    have hshift_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, a (N + (k + 1)) ≤
        ∑ k ∈ Finset.range M, a (N + k) + a (N + M) := by
      intro M
      induction M with
      | zero => simp [ha₀ N le_rfl]
      | succ M ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    refine summable_of_sum_range_le
      (c := ((∑' k : ℕ, B (N + k)) + θ * C) / (1 - θ))
      (fun k ↦ ha₀ (N + k) (Nat.le_add_right N k)) fun M ↦ ?_
    have hsum_le : ∑ k ∈ Finset.range M, a (N + k) ≤
        ∑ k ∈ Finset.range M, B (N + k) + θ * ∑ k ∈ Finset.range M, a (N + (k + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      simpa only [Nat.add_assoc] using hstep (N + k) (Nat.le_add_right N k)
    have hC : 0 ≤ C := le_trans (ha₀ N le_rfl) (hbound N le_rfl)
    have haNM : a (N + M) ≤ C := hbound (N + M) (Nat.le_add_right N M)
    have hBS : ∑ k ∈ Finset.range M, B (N + k) ≤ ∑' k : ℕ, B (N + k) :=
      hBshift.sum_le_tsum (Finset.range M) fun k _ ↦ hB₀ (N + k) (Nat.le_add_right N k)
    have hcomb : (1 - θ) * ∑ k ∈ Finset.range M, a (N + k) ≤
        (∑' k : ℕ, B (N + k)) + θ * C := by
      have : θ * ∑ k ∈ Finset.range M, a (N + (k + 1)) ≤
          θ * ∑ k ∈ Finset.range M, a (N + k) + θ * C := by
        calc θ * ∑ k ∈ Finset.range M, a (N + (k + 1))
          _ ≤ θ * (∑ k ∈ Finset.range M, a (N + k) + a (N + M)) :=
              mul_le_mul_of_nonneg_left (hshift_le M) hθ₀
          _ ≤ θ * (∑ k ∈ Finset.range M, a (N + k) + C) := by gcongr
          _ = θ * ∑ k ∈ Finset.range M, a (N + k) + θ * C := by ring
      linarith
    exact (le_div_iff₀ (by linarith)).mpr (by simpa only [mul_comm (1 - θ)] using hcomb)
  exact (summable_nat_add_iff N).mp (by simpa only [Nat.add_comm] using hsum_tail)

/-- `ℓ²` propagation for contractive forward envelopes: if `0 ≤ a n ≤ B n + θ * a (n + 1)` for
`n ≥ N` with `θ ∈ [0, 1)`, `a` bounded on `[N, ∞)`, `0 ≤ B n` on `[N, ∞)`, and
`Summable (fun n ↦ (B n) ^ 2)`, then `Summable (fun n ↦ (a n) ^ 2)`. -/
theorem summable_sq_of_le_add_mul {a B : ℕ → ℝ} {N : ℕ} {θ C : ℝ}
    (ha₀ : ∀ n : ℕ, N ≤ n → 0 ≤ a n)
    (hstep : ∀ n : ℕ, N ≤ n → a n ≤ B n + θ * a (n + 1))
    (hbound : ∀ n : ℕ, N ≤ n → a n ≤ C)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hB₀ : ∀ n : ℕ, N ≤ n → 0 ≤ B n) (hB : Summable fun n : ℕ ↦ (B n) ^ 2) :
    Summable fun n : ℕ ↦ (a n) ^ 2 := by
  have hsq_step : ∀ n : ℕ, N ≤ n → (a n) ^ 2 ≤ (B n) ^ 2 / (1 - θ) + θ * (a (n + 1)) ^ 2 := by
    intro n hn
    have han : 0 ≤ a n := ha₀ n hn
    have han1 : 0 ≤ a (n + 1) := ha₀ (n + 1) (Nat.le_succ_of_le hn)
    have hBn : 0 ≤ B n := hB₀ n hn
    have h1 : (a n) ^ 2 ≤ (B n + θ * a (n + 1)) ^ 2 := by
      have hle := hstep n hn
      nlinarith
    have hpos : 0 < 1 - θ := sub_pos.mpr hθ₁
    have hdiff : 0 ≤ θ * (B n - (1 - θ) * a (n + 1)) ^ 2 :=
      mul_nonneg hθ₀ (sq_nonneg _)
    have hmul : (B n + θ * a (n + 1)) ^ 2 * (1 - θ) ≤
        ((B n) ^ 2 / (1 - θ) + θ * (a (n + 1)) ^ 2) * (1 - θ) := by
      calc (B n + θ * a (n + 1)) ^ 2 * (1 - θ)
        _ ≤ (B n + θ * a (n + 1)) ^ 2 * (1 - θ) + θ * (B n - (1 - θ) * a (n + 1)) ^ 2 :=
            le_add_of_nonneg_right hdiff
        _ = (B n) ^ 2 + θ * (1 - θ) * (a (n + 1)) ^ 2 := by ring
        _ = ((B n) ^ 2 / (1 - θ) + θ * (a (n + 1)) ^ 2) * (1 - θ) := by
            field_simp [hpos.ne']
    exact h1.trans (le_of_mul_le_mul_right hmul hpos)
  have hbound_sq : ∀ n : ℕ, N ≤ n → (a n) ^ 2 ≤ C ^ 2 := fun n hn ↦ by
    have han := ha₀ n hn
    have hCn := hbound n hn
    nlinarith
  exact summable_of_le_add_mul (a := fun n ↦ (a n) ^ 2) (B := fun n ↦ (B n) ^ 2 / (1 - θ))
    (fun _ _ ↦ sq_nonneg _) hsq_step hbound_sq hθ₀ hθ₁
    (fun _ _ ↦ div_nonneg (sq_nonneg _) (sub_pos.mpr hθ₁).le) (hB.div_const (1 - θ))

end StepEnvelopes

/-! ### 5. Convergent infinite products in complete normed fields -/

section InfiniteProducts

variable {K : Type*} [NormedField K] [CompleteSpace K]

omit [CompleteSpace K] in
private lemma prod_Ico_one_add_sub_one (w : ℕ → K) (M₀ : ℕ) :
    ∀ M : ℕ, M₀ ≤ M →
      (∏ k ∈ Finset.Ico M₀ M, (1 + w k)) - 1 =
        ∑ k ∈ Finset.Ico M₀ M, (∏ j ∈ Finset.Ico M₀ k, (1 + w j)) * w k := by
  intro M hM
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.prod_Ico_succ_top (Nat.le_add_right M₀ d),
      Finset.sum_Ico_succ_top (Nat.le_add_right M₀ d)]
    have ih' := ih (Nat.le_add_right M₀ d)
    calc (∏ k ∈ Finset.Ico M₀ (M₀ + d), (1 + w k)) * (1 + w (M₀ + d)) - 1
      _ = ((∏ k ∈ Finset.Ico M₀ (M₀ + d), (1 + w k)) - 1) +
            (∏ j ∈ Finset.Ico M₀ (M₀ + d), (1 + w j)) * w (M₀ + d) := by ring
      _ = (∑ k ∈ Finset.Ico M₀ (M₀ + d), (∏ j ∈ Finset.Ico M₀ k, (1 + w j)) * w k) +
            (∏ j ∈ Finset.Ico M₀ (M₀ + d), (1 + w j)) * w (M₀ + d) := by rw [ih']

omit [CompleteSpace K] in
private lemma norm_prod_Ico_one_add_le (w : ℕ → K) (M₀ M : ℕ) :
    ‖∏ k ∈ Finset.Ico M₀ M, (1 + w k)‖ ≤ Real.exp (∑ k ∈ Finset.Ico M₀ M, ‖w k‖) := by
  rw [norm_prod, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
  calc ‖1 + w k‖ ≤ ‖(1 : K)‖ + ‖w k‖ := norm_add_le _ _
    _ = ‖w k‖ + 1 := by rw [norm_one, add_comm]
    _ ≤ Real.exp ‖w k‖ := Real.add_one_le_exp _

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc Real.exp x
    _ = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - x)⁻¹ := inv_anti₀ hpos hexp

/-- An infinite product `∏ k ≥ N, (1 + w k)` with `Summable (fun k ↦ ‖w k‖)` in a complete
normed field `K` converges to a limit `L`, and `L ≠ 0` whenever every factor `1 + w k` (`k ≥ N`)
is nonzero. -/
theorem tendsto_prod_one_add_of_summable_norm {w : ℕ → K}
    (hw : Summable fun k : ℕ ↦ ‖w k‖) (N : ℕ) :
    ∃ L : K, Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.Ico N M, (1 + w k)) atTop (𝓝 L) ∧
      ((∀ k : ℕ, N ≤ k → 1 + w k ≠ 0) → L ≠ 0) := by
  let E : ℝ := Real.exp (∑' k : ℕ, ‖w k‖)
  let Δ : ℕ → K := fun k ↦ if N ≤ k then (∏ j ∈ Finset.Ico N k, (1 + w j)) * w k else 0
  have hΔ_bound : ∀ k : ℕ, ‖Δ k‖ ≤ E * ‖w k‖ := fun k ↦ by
    by_cases hk : N ≤ k
    · simp only [Δ, hk, ↓reduceIte, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_prod_Ico_one_add_le w N k).trans (Real.exp_le_exp.mpr ?_)
      exact hw.sum_le_tsum (Finset.Ico N k) fun j _ ↦ norm_nonneg _
    · simp only [Δ, hk, ↓reduceIte, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hΔ_sum : Summable Δ :=
    Summable.of_norm_bounded (hw.mul_left E) hΔ_bound
  let L : K := 1 + ∑' k : ℕ, Δ k
  have hL_tend : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.Ico N M, (1 + w k)) atTop (𝓝 L) := by
    have hsum_tend : Tendsto (fun M : ℕ ↦ 1 + ∑ k ∈ Finset.range M, Δ k) atTop (𝓝 L) :=
      tendsto_const_nhds.add hΔ_sum.hasSum.tendsto_sum_nat
    refine hsum_tend.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    have hsplit : ∑ k ∈ Finset.range M, Δ k = ∑ k ∈ Finset.Ico N M, Δ k := by
      rw [← Finset.sum_range_add_sum_Ico Δ hM,
        Finset.sum_eq_zero (fun k hk ↦ by simp [Δ, not_le.mpr (Finset.mem_range.mp hk)]), zero_add]
    have hcongr : ∑ k ∈ Finset.Ico N M, Δ k =
        ∑ k ∈ Finset.Ico N M, (∏ j ∈ Finset.Ico N k, (1 + w j)) * w k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Δ, (Finset.mem_Ico.mp hk).1]
    rw [hsplit, hcongr, ← prod_Ico_one_add_sub_one w N M hM]
    ring
  refine ⟨L, hL_tend, fun hnz ↦ ?_⟩
  have htail_small : ∃ M₀ : ℕ, N ≤ M₀ ∧ ∑' k : ℕ, ‖w (k + M₀)‖ ≤ (1 : ℝ) / 4 := by
    have ht : Tendsto (fun m : ℕ ↦ ∑' k : ℕ, ‖w (k + m)‖) atTop (𝓝 0) :=
      tendsto_sum_nat_add (fun k ↦ ‖w k‖)
    obtain ⟨M₁, hM₁⟩ :=
      eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    exact ⟨max N M₁, le_max_left N M₁, (hM₁ (max N M₁) (le_max_right N M₁)).le⟩
  obtain ⟨M₀, hNM₀, hM₀_sum⟩ := htail_small
  have hsub_le : ∀ M : ℕ, M₀ ≤ M → ∑ k ∈ Finset.Ico M₀ M, ‖w k‖ ≤ 1 / 4 := by
    intro M hM
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
    have hshift_eq : ∑ k ∈ Finset.Ico M₀ (M₀ + d), ‖w k‖ = ∑ k ∈ Finset.range d, ‖w (k + M₀)‖ := by
      rw [Finset.sum_Ico_eq_sum_range (fun k ↦ ‖w k‖) M₀ (M₀ + d)]
      simp only [Nat.add_sub_cancel_left]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm M₀ k]
    rw [hshift_eq]
    have hsw : Summable fun k : ℕ ↦ ‖w (k + M₀)‖ := (summable_nat_add_iff M₀).mpr hw
    exact (hsw.sum_le_tsum (Finset.range d) fun _ _ ↦ norm_nonneg _).trans hM₀_sum
  have hprod_tail : ∀ M : ℕ, M₀ ≤ M → (2 : ℝ) / 3 ≤ ‖∏ k ∈ Finset.Ico M₀ M, (1 + w k)‖ := by
    intro M hM
    have hdiff : ‖(∏ k ∈ Finset.Ico M₀ M, (1 + w k)) - 1‖ ≤ (1 : ℝ) / 3 := by
      rw [prod_Ico_one_add_sub_one w M₀ M hM]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.Ico M₀ M,
          ‖(∏ j ∈ Finset.Ico M₀ k, (1 + w j)) * w k‖ ≤ (4 / 3 : ℝ) * ‖w k‖ := by
        intro k hk
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hle : ∑ j ∈ Finset.Ico M₀ k, ‖w j‖ ≤ 1 / 4 :=
          (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Ico_subset_Ico_right (Finset.mem_Ico.mp hk).2.le)
            (fun _ _ _ ↦ norm_nonneg _)).trans (hsub_le M hM)
        exact (norm_prod_Ico_one_add_le w M₀ k).trans
          ((Real.exp_le_exp.mpr hle).trans (by
            have h14 := exp_le_inv_one_sub (x := (1 : ℝ) / 4) (by norm_num)
            norm_num at h14
            exact h14))
      calc ∑ k ∈ Finset.Ico M₀ M, ‖(∏ j ∈ Finset.Ico M₀ k, (1 + w j)) * w k‖
        _ ≤ ∑ k ∈ Finset.Ico M₀ M, (4 / 3 : ℝ) * ‖w k‖ := Finset.sum_le_sum hterm
        _ = (4 / 3 : ℝ) * ∑ k ∈ Finset.Ico M₀ M, ‖w k‖ := by rw [← Finset.mul_sum]
        _ ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left (hsub_le M hM) (by norm_num)
        _ = 1 / 3 := by norm_num
    have htri := norm_sub_norm_le (1 : K) (∏ k ∈ Finset.Ico M₀ M, (1 + w k))
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hprefix_ne : ∏ k ∈ Finset.Ico N M₀, (1 + w k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hnz k (Finset.mem_Ico.mp hk).1
  have hlow : ∀ M : ℕ, M₀ ≤ M →
      (2 : ℝ) / 3 * ‖∏ k ∈ Finset.Ico N M₀, (1 + w k)‖ ≤
        ‖∏ k ∈ Finset.Ico N M, (1 + w k)‖ := by
    intro M hM
    rw [← Finset.prod_Ico_consecutive (fun k ↦ 1 + w k) hNM₀ hM, norm_mul]
    calc (2 : ℝ) / 3 * ‖∏ k ∈ Finset.Ico N M₀, (1 + w k)‖
      _ ≤ ‖∏ k ∈ Finset.Ico M₀ M, (1 + w k)‖ * ‖∏ k ∈ Finset.Ico N M₀, (1 + w k)‖ :=
          mul_le_mul_of_nonneg_right (hprod_tail M hM) (norm_nonneg _)
      _ = ‖∏ k ∈ Finset.Ico N M₀, (1 + w k)‖ * ‖∏ k ∈ Finset.Ico M₀ M, (1 + w k)‖ :=
          mul_comm _ _
  have hL_ge : (2 : ℝ) / 3 * ‖∏ k ∈ Finset.Ico N M₀, (1 + w k)‖ ≤ ‖L‖ :=
    ge_of_tendsto hL_tend.norm (eventually_atTop.mpr ⟨M₀, hlow⟩)
  intro hL0
  have hpos : 0 < (2 : ℝ) / 3 * ‖∏ k ∈ Finset.Ico N M₀, (1 + w k)‖ :=
    mul_pos (by norm_num) (norm_pos_iff.mpr hprefix_ne)
  rw [hL0, norm_zero] at hL_ge
  linarith

/-- Multiplicative ratio asymptotics: if `u (k + 1) = b k * (1 + e k) * u k` for `k ≥ N` with
`b k ≠ 0` and `Summable (fun k ↦ ‖e k‖)`, then `u n / ∏ k ∈ Finset.Ico N n, b k` converges to
a limit `L : K`, and `L ≠ 0` provided `u N ≠ 0` and `1 + e k ≠ 0` for all `k ≥ N`. -/
theorem tendsto_div_prod_of_ratio_summable {u b e : ℕ → K} {N : ℕ}
    (hb : ∀ k : ℕ, N ≤ k → b k ≠ 0)
    (he : Summable fun k : ℕ ↦ ‖e k‖)
    (hrec : ∀ k : ℕ, N ≤ k → u (k + 1) = b k * (1 + e k) * u k) :
    ∃ L : K, Tendsto (fun n : ℕ ↦ u n / ∏ k ∈ Finset.Ico N n, b k) atTop (𝓝 L) ∧
      (u N ≠ 0 → (∀ k : ℕ, N ≤ k → 1 + e k ≠ 0) → L ≠ 0) := by
  obtain ⟨P, hP_tend, hP_nz⟩ := tendsto_prod_one_add_of_summable_norm he N
  refine ⟨u N * P, ?_, ?_⟩
  · have hev : (fun n : ℕ ↦ u N * ∏ k ∈ Finset.Ico N n, (1 + e k)) =ᶠ[atTop]
        fun n : ℕ ↦ u n / ∏ k ∈ Finset.Ico N n, b k := by
      filter_upwards [eventually_ge_atTop N] with n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction d with
      | zero => simp
      | succ d ih =>
        have ih' := ih (Nat.le_add_right N d)
        have hbn : b (N + d) ≠ 0 := hb (N + d) (Nat.le_add_right N d)
        have hpn : ∏ k ∈ Finset.Ico N (N + d), b k ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦ hb k (Finset.mem_Ico.mp hk).1
        rw [Nat.add_succ, Finset.prod_Ico_succ_top (Nat.le_add_right N d),
          Finset.prod_Ico_succ_top (Nat.le_add_right N d), hrec (N + d) (Nat.le_add_right N d)]
        calc u N * ((∏ k ∈ Finset.Ico N (N + d), (1 + e k)) * (1 + e (N + d)))
          _ = (u N * ∏ k ∈ Finset.Ico N (N + d), (1 + e k)) * (1 + e (N + d)) := by ring
          _ = (u (N + d) / ∏ k ∈ Finset.Ico N (N + d), b k) * (1 + e (N + d)) := by rw [ih']
          _ = (b (N + d) * (1 + e (N + d)) * u (N + d)) /
                ((∏ k ∈ Finset.Ico N (N + d), b k) * b (N + d)) := by
              field_simp [hbn, hpn]
    exact (hP_tend.const_mul (u N)).congr' hev
  · intro huN he_nz
    exact mul_ne_zero huN (hP_nz he_nz)

end InfiniteProducts

/-! ### 6. Non-vacuity and sharpness witnesses on `ℚ` and `ℝ` -/

/-- Concrete active witness on `ℚ`: the recurrence `x (n + 2) = (5 / 2) * x (n + 1) - x n` has
explicit minimal solution `ψ n = 2⁻¹ ^ n` alongside dominant solution `u n = 2 ^ n`, with
nonvanishing Casoratian `3 / 2`. -/
example :
    let p : ℕ → ℚ := fun _ ↦ (5 : ℚ) / 2
    let q : ℕ → ℚ := fun _ ↦ (-1 : ℚ)
    let ψ : ℕ → ℚ := fun n ↦ ((2 : ℚ)⁻¹) ^ n
    let u : ℕ → ℚ := fun n ↦ (2 : ℚ) ^ n
    IsOrderTwoSol p q ψ ∧ IsOrderTwoSol p q u ∧ casoratian ψ u 0 = 3 / 2 ∧
      IsMinimalSol p q ψ := by
  dsimp only
  set p : ℕ → ℚ := fun _ ↦ (5 : ℚ) / 2
  set q : ℕ → ℚ := fun _ ↦ (-1 : ℚ)
  set ψ : ℕ → ℚ := fun n ↦ ((2 : ℚ)⁻¹) ^ n
  set u : ℕ → ℚ := fun n ↦ (2 : ℚ) ^ n
  have hψ : IsOrderTwoSol p q ψ := fun n ↦ by
    simp only [ψ, p, q, pow_succ]
    ring
  have hu : IsOrderTwoSol p q u := fun n ↦ by
    simp only [u, p, q, pow_succ]
    ring
  have hW : casoratian ψ u 0 = 3 / 2 := by
    simp only [casoratian_def, ψ, u]
    norm_num
  have hmin : IsMinimalSol p q ψ := by
    refine isMinimalSol_of_tendsto_div_zero hψ hu ⟨0, by norm_num [ψ]⟩
      (Eventually.of_forall fun n ↦ by positivity) ?_
    have hfun : (fun n ↦ ψ n / u n) = fun n ↦ ((1 : ℚ) / 4) ^ n := funext fun n ↦ by
      simp only [ψ, u, div_eq_mul_inv, ← inv_pow, ← mul_pow]
      norm_num
    rw [hfun]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ⟨hψ, hu, hW, hmin⟩

/-- Sharpness witness for `DifferenceEquation.isOrderTwoSol_extendFromTail`: when `q 0 = 0`,
a tail solution on `[1, ∞)` can fail to admit any global extension satisfying index `0`. -/
example :
    ∃ (p q u : ℕ → ℝ), IsOrderTwoSolFrom p q 1 u ∧ q 0 = 0 ∧
      ¬ ∃ v : ℕ → ℝ, IsOrderTwoSol p q v ∧ ∀ n : ℕ, 1 ≤ n → v n = u n := by
  refine ⟨fun n ↦ if n = 0 then (0 : ℝ) else 1, fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ),
    fun n hn ↦ ?_, rfl, ?_⟩
  · have hn0 : n ≠ 0 := by omega
    simp [hn0]
  · rintro ⟨v, hv, hveq⟩
    have hv2 := hv 0
    rw [hveq 2 (by omega)] at hv2
    norm_num at hv2

end DifferenceEquation
