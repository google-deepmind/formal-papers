/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ParametricLinear
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Unitary Dyson Propagators, Ordered Product Derivatives, and Discrete Adjoint Pullbacks

This module develops unitary evolution for skew-adjoint Dyson propagators in real Banach
star-algebras and complex matrix groups, translation and interval-clamping invariance for
two-parameter propagators, left-ordered products with grid factorization and Fréchet product rules,
and Frobenius-adjoint backward/running pullback calculus for discrete matrix evolutions:

1. **Unitary Dyson propagators and shifted interval evolutions**: using upstream
   `TauCeti.star_dysonSeriesLeft` and `TauCeti.dysonSeriesLeft_mem_unitary` for a continuous
   skew-adjoint path `p : ℝ → B`, we derive unitarity of `linearPropagator`, `extendIcc` clampings,
   and specializations to `Matrix.unitaryGroup` and `NormedSpace.exp (t • A)`. We also establish
   `TauCeti.extendIcc_add`, `TauCeti.dysonSeriesLeft_shift`,
   `TauCeti.linearPropagator_extendIcc_eq_dysonSeriesLeft_shift`, and `Set.EqOn` propagator
   coincidence theorems on compact intervals.
2. **Left-ordered products, grid factorization, and differentiation**: we define
   `TauCeti.leftOrderedProd` and `TauCeti.leftSegmentProd`, prove unitarity closure and propagator
   grid factorization (`TauCeti.linearPropagator_grid_eq_leftOrderedProd`,
   `TauCeti.dysonSeriesLeft_grid_eq_leftOrderedProd`), single-step splitting
   (`TauCeti.leftOrderedProd_split`), the general Fréchet product rule
   (`TauCeti.hasFDerivAt_leftOrderedProd`), and single-coordinate differentiation corollaries.
3. **Trace calculus and Frobenius discrete adjoints**: keeping `Matrix.Norms.Operator` and
   `Matrix.Norms.Frobenius` in strictly separated sections to avoid norm diamonds, we prove
   operator-norm trace Fréchet derivatives (`Matrix.hasFDerivAt_trace_conjTranspose_mul_right`,
   `Matrix.hasFDerivAt_norm_sq_trace_conjTranspose_mul_right`,
   `Matrix.hasFDerivAt_re_trace_conjTranspose_mul_hermitian`), Hermitian Frobenius symmetry,
   backward and running discrete adjoint recursions (`Matrix.backwardAdjoint`,
   `Matrix.runningAdjoint`) with exact pullback theorems, and entrywise Fréchet derivative bridges.
4. **Nontrivial `Fin 2` witnesses**: we exhibit a skew-Hermitian `2 × 2` generator yielding
   unitary Dyson propagators, a non-unitary `Matrix.shearFinTwo` counterexample, and concrete
   `Fin 2` evaluations of the backward and running discrete adjoint pullback identities.

## Main declarations

* `TauCeti.linearPropagator_mem_unitary`, `TauCeti.dysonSeriesLeft_extendIcc_mem_unitary`,
  `TauCeti.linearPropagator_extendIcc_mem_unitary`.
* `Matrix.dysonSeriesLeft_mem_unitaryGroup`, `Matrix.linearPropagator_mem_unitaryGroup`,
  `Matrix.dysonSeriesLeft_extendIcc_mem_unitaryGroup`,
  `Matrix.linearPropagator_extendIcc_mem_unitaryGroup`,
  `Matrix.exp_mem_unitaryGroup_of_isSkewAdjoint`.
* `TauCeti.extendIcc_add`, `TauCeti.dysonSeriesLeft_shift`,
  `TauCeti.linearPropagator_extendIcc_eq_dysonSeriesLeft_shift`,
  `TauCeti.linearPropagator_eq_of_eqOn_uIcc`, `TauCeti.linearPropagator_eq_of_eqOn`,
  `TauCeti.linearPropagator_eq_linearPropagator_extendIcc_of_eqOn`,
  `TauCeti.dysonSeriesLeft_eq_dysonSeriesLeft_extendIcc_of_eqOn`.
* `TauCeti.leftOrderedProd`, `TauCeti.leftSegmentProd`,
  `TauCeti.leftOrderedProd_mem_unitary`, `Matrix.leftOrderedProd_mem_unitaryGroup`,
  `TauCeti.linearPropagator_grid_eq_leftOrderedProd`,
  `TauCeti.dysonSeriesLeft_grid_eq_leftOrderedProd`, `TauCeti.leftOrderedProd_split`,
  `TauCeti.hasFDerivAt_leftOrderedProd`, `TauCeti.hasDerivAt_leftOrderedProd_update`,
  `TauCeti.hasDerivAt_leftOrderedProd_single_update`.
* `Matrix.traceConjTransposeMulCLM`, `Matrix.linftyOpEntryCLM`,
  `Matrix.hasFDerivAt_trace_conjTranspose_mul_right`,
  `Matrix.hasFDerivAt_norm_sq_trace_conjTranspose_mul_right`,
  `Matrix.hasFDerivAt_re_trace_conjTranspose_mul_hermitian`.
* `Matrix.backwardAdjoint`, `Matrix.runningAdjoint`, `Matrix.frobenius_inner_isHermitian_re_comm`,
  `Matrix.frobenius_inner_leftSegmentProd_mul_eq_backwardAdjoint`,
  `Matrix.sum_smul_frobenius_inner_leftSegmentProd_eq_runningAdjoint`,
  `Matrix.entrywiseMatrixCLM`, `Matrix.frobeniusInnerLeftCLM`,
  `Matrix.hasFDerivAt_norm_sq_frobenius_inner_of_entries`,
  `Matrix.hasFDerivAt_re_frobenius_inner_mul_left_of_entries`.
* `Matrix.unitaryRotGenFinTwo`, `Matrix.dysonSeriesLeft_unitaryRotGenFinTwo_mem_unitaryGroup`,
  `Matrix.dysonSeriesLeft_time_smul_unitaryRotGenFinTwo_mem_unitaryGroup`,
  `Matrix.linearPropagator_unitaryRotGenFinTwo_mem_unitaryGroup`,
  `Matrix.not_dysonSeriesLeft_shearFinTwo_mem_unitaryGroup`,
  `Matrix.backwardAdjoint_finTwo_witness`, `Matrix.runningAdjoint_finTwo_witness`.

## References

* Ryan H. Vogt, N. Anders Petersson, *Binary Optimal Control Of Single-Flux-Quantum Pulse
  Sequences*, arXiv:2106.10329 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set intervalIntegral
open scoped ComplexConjugate

namespace TauCeti

/-! ### Unitary Dyson Propagators and Shifted / Clamped Evolutions -/

section UnitaryDyson

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  [StarRing B] [ContinuousStar B]

/-- The two-parameter linear propagator of a continuous skew-adjoint path `p : ℝ → B` takes
unitary values for all `t, s : ℝ`. -/
theorem linearPropagator_mem_unitary {p : ℝ → B} (hp : Continuous p)
    (hskew : ∀ r, star (p r) = -p r) (t s : ℝ) :
    linearPropagator p t s ∈ unitary B := by
  rw [linearPropagator_def, ← show (fun r ↦ star (p r)) = -p from funext hskew,
    ← star_dysonSeriesLeft hp s]
  exact (unitary B).mul_mem (dysonSeriesLeft_mem_unitary hp hskew t)
    (Unitary.star_mem (dysonSeriesLeft_mem_unitary hp hskew s))

/-- The left Dyson series of the clamped extension `extendIcc a b hab M` of a continuous
skew-adjoint path on `[a, b]` is unitary at every time `t : ℝ`. -/
theorem dysonSeriesLeft_extendIcc_mem_unitary {a b : ℝ} (hab : a ≤ b) {M : ℝ → B}
    (hM : ContinuousOn M (Icc a b)) (hskew : ∀ r ∈ Icc a b, star (M r) = -M r) (t : ℝ) :
    dysonSeriesLeft (extendIcc a b hab M) t ∈ unitary B :=
  dysonSeriesLeft_mem_unitary (continuous_extendIcc_of_continuousOn hab hM)
    (fun r ↦ by rw [extendIcc_apply]; exact hskew _ (Set.projIcc a b hab r).property) t

/-- The two-parameter linear propagator of the clamped extension `extendIcc a b hab M` of a
continuous skew-adjoint path on `[a, b]` is unitary for all `t, s : ℝ`. -/
theorem linearPropagator_extendIcc_mem_unitary {a b : ℝ} (hab : a ≤ b) {M : ℝ → B}
    (hM : ContinuousOn M (Icc a b)) (hskew : ∀ r ∈ Icc a b, star (M r) = -M r) (t s : ℝ) :
    linearPropagator (extendIcc a b hab M) t s ∈ unitary B :=
  linearPropagator_mem_unitary (continuous_extendIcc_of_continuousOn hab hM)
    (fun r ↦ by rw [extendIcc_apply]; exact hskew _ (Set.projIcc a b hab r).property) t s

end UnitaryDyson

section ShiftAndEqOn

/-- Translation covariance of `TauCeti.extendIcc`: evaluating `extendIcc a b hab M` at `a + s`
equals evaluating `extendIcc 0 (b - a) _ (fun u ↦ M (a + u))` at `s`. -/
theorem extendIcc_add {β : Type*} {a b : ℝ} (hab : a ≤ b) (M : ℝ → β) (s : ℝ) :
    extendIcc a b hab M (a + s) =
      extendIcc 0 (b - a) (sub_nonneg.mpr hab) (fun u ↦ M (a + u)) s := by
  rw [extendIcc_apply, extendIcc_apply]
  congr 1
  simp only [Set.coe_projIcc, max_def, min_def]
  split_ifs <;> linarith

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- **Time-translation formula for Dyson propagators.** For a continuous path `p : ℝ → B` and
`t, a : ℝ`, the left Dyson series of the shifted path `u ↦ p (a + u)` at elapsed time `t - a`
equals the two-parameter linear propagator `linearPropagator p t a`. -/
theorem dysonSeriesLeft_shift {p : ℝ → B} (hp : Continuous p) (t a : ℝ) :
    dysonSeriesLeft (fun u ↦ p (a + u)) (t - a) = linearPropagator p t a := by
  have hp_shift : Continuous fun u ↦ p (a + u) := hp.comp (continuous_const.add continuous_id)
  have hderiv : ∀ s : ℝ, HasDerivAt (fun σ ↦ linearPropagator p (a + σ) a)
      (p (a + s) * linearPropagator p (a + s) a) s := fun s ↦ by
    have hadd : HasDerivAt (fun σ ↦ a + σ) 1 s := by simpa using (hasDerivAt_id s).const_add a
    simpa only [Function.comp_def, one_smul] using
      (hasDerivAt_linearPropagator_left hp (a + s) a).scomp s hadd
  have h := eq_dysonSeriesLeft_mul hp_shift hderiv (t - a)
  simpa only [add_zero, linearPropagator_self hp a, mul_one, add_sub_cancel] using h.symm

/-- Clamped shift identity: for `M : ℝ → B` continuous on `[a, b]`, the two-parameter propagator
`linearPropagator (extendIcc a b hab M) t a` equals the left Dyson series of the shifted clamped
path on `[0, b - a]` evaluated at `t - a`. -/
theorem linearPropagator_extendIcc_eq_dysonSeriesLeft_shift {a b : ℝ} (hab : a ≤ b) {M : ℝ → B}
    (hM : ContinuousOn M (Icc a b)) (t : ℝ) :
    linearPropagator (extendIcc a b hab M) t a =
      dysonSeriesLeft (extendIcc 0 (b - a) (sub_nonneg.mpr hab) (fun u ↦ M (a + u))) (t - a) := by
  have hfun : (fun u ↦ extendIcc a b hab M (a + u)) =
      extendIcc 0 (b - a) (sub_nonneg.mpr hab) (fun u ↦ M (a + u)) :=
    funext (extendIcc_add hab M)
  rw [← hfun, dysonSeriesLeft_shift (continuous_extendIcc_of_continuousOn hab hM) t a]

/-- **Unordered-interval localization of two-parameter propagators.** If two continuous paths
`p, q : ℝ → B` agree on `Set.uIcc s t`, then `linearPropagator p t s = linearPropagator q t s`. -/
theorem linearPropagator_eq_of_eqOn_uIcc {p q : ℝ → B} (hp : Continuous p) (hq : Continuous q)
    {t s : ℝ} (hpq : EqOn p q (uIcc s t)) :
    linearPropagator p t s = linearPropagator q t s := by
  have hdiff := linearPropagator_sub_linearPropagator hp hq t s
  have hzero :
      ∫ σ in s..t, linearPropagator p t σ * (q σ - p σ) * linearPropagator q σ s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : B)) fun σ hσ ↦ ?_]
    · exact intervalIntegral.integral_zero
    · rw [hpq hσ, sub_self, mul_zero, zero_mul]
  rw [hzero] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

/-- **Compact-interval localization of two-parameter propagators.** If two continuous paths
`p, q : ℝ → B` agree on `[a, b]` and `t, s ∈ [a, b]`, then
`linearPropagator p t s = linearPropagator q t s`. -/
theorem linearPropagator_eq_of_eqOn {p q : ℝ → B} (hp : Continuous p) (hq : Continuous q)
    {a b t s : ℝ} (hpq : EqOn p q (Icc a b)) (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    linearPropagator p t s = linearPropagator q t s :=
  linearPropagator_eq_of_eqOn_uIcc hp hq (hpq.mono (Set.uIcc_subset_Icc hs ht))

/-- If a global continuous path `p : ℝ → B` agrees on `[a, b]` with a path `q : ℝ → B` that is
continuous on `[a, b]`, then for all `t, s ∈ [a, b]`, `linearPropagator p t s` equals
`linearPropagator (extendIcc a b hab q) t s`. -/
theorem linearPropagator_eq_linearPropagator_extendIcc_of_eqOn {p q : ℝ → B} (hp : Continuous p)
    {a b : ℝ} (hab : a ≤ b) (hq : ContinuousOn q (Icc a b)) (hpq : EqOn p q (Icc a b))
    {t s : ℝ} (ht : t ∈ Icc a b) (hs : s ∈ Icc a b) :
    linearPropagator p t s = linearPropagator (extendIcc a b hab q) t s := by
  refine linearPropagator_eq_of_eqOn hp (continuous_extendIcc_of_continuousOn hab hq) ?_ ht hs
  intro r hr
  rw [extendIcc_of_mem hab q hr]
  exact hpq hr

/-- If a global continuous path `p : ℝ → B` agrees on `[a, b]` with `q : ℝ → B` continuous on
`[a, b]`, and `0, t ∈ [a, b]`, then `dysonSeriesLeft p t` equals
`dysonSeriesLeft (extendIcc a b hab q) t`. -/
theorem dysonSeriesLeft_eq_dysonSeriesLeft_extendIcc_of_eqOn {p q : ℝ → B} (hp : Continuous p)
    {a b : ℝ} (hab : a ≤ b) (hq : ContinuousOn q (Icc a b)) (hpq : EqOn p q (Icc a b))
    (h0 : (0 : ℝ) ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc a b) :
    dysonSeriesLeft p t = dysonSeriesLeft (extendIcc a b hab q) t := by
  simpa only [linearPropagator_zero_right] using
    linearPropagator_eq_linearPropagator_extendIcc_of_eqOn hp hab hq hpq ht h0

end ShiftAndEqOn

/-! ### Left-Ordered Products, Grid Factorization, and Product-Rule Derivatives -/

section LeftOrderedProd

/-- **Left-ordered finite product** `A (n - 1) * ⋯ * A 0` in a multiplicative unital type `M`. -/
def leftOrderedProd {M : Type*} [One M] [Mul M] : ℕ → (ℕ → M) → M
  | 0, _ => 1
  | k + 1, A => A k * leftOrderedProd k A

@[simp, grind =]
theorem leftOrderedProd_zero {M : Type*} [One M] [Mul M] (A : ℕ → M) :
    leftOrderedProd 0 A = 1 := rfl

@[simp, grind =]
theorem leftOrderedProd_succ {M : Type*} [One M] [Mul M] (k : ℕ) (A : ℕ → M) :
    leftOrderedProd (k + 1) A = A k * leftOrderedProd k A := rfl

/-- Defining equality for `TauCeti.leftOrderedProd` in `ℕ.rec` form. -/
theorem leftOrderedProd_def {M : Type*} [One M] [Mul M] (n : ℕ) (A : ℕ → M) :
    leftOrderedProd n A = Nat.rec 1 (fun k ih ↦ A k * ih) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [leftOrderedProd_succ, ih]

/-- Congruence for `TauCeti.leftOrderedProd`: if `A` and `B` agree on all indices `k < n`, then
`leftOrderedProd n A = leftOrderedProd n B`. -/
theorem leftOrderedProd_congr {M : Type*} [One M] [Mul M] {n : ℕ} {A B : ℕ → M}
    (h : ∀ k < n, A k = B k) :
    leftOrderedProd n A = leftOrderedProd n B := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [leftOrderedProd_succ, leftOrderedProd_succ, h k (Nat.lt_succ_self k),
      ih fun m hm ↦ h m (Nat.lt_succ_of_lt hm)]

/-- **Left-ordered segment product** `A (hi - 1) * ⋯ * A lo` over the half-open index block
`[lo, hi)`, returning `1` whenever `hi ≤ lo`. -/
def leftSegmentProd {M : Type*} [One M] [Mul M] (A : ℕ → M) (lo : ℕ) : ℕ → M
  | 0 => 1
  | m + 1 => if lo ≤ m then A m * leftSegmentProd A lo m else 1

@[simp, grind =]
theorem leftSegmentProd_zero {M : Type*} [One M] [Mul M] (A : ℕ → M) (lo : ℕ) :
    leftSegmentProd A lo 0 = 1 := rfl

@[simp, grind =]
theorem leftSegmentProd_succ {M : Type*} [One M] [Mul M] (A : ℕ → M) (lo m : ℕ) :
    leftSegmentProd A lo (m + 1) = if lo ≤ m then A m * leftSegmentProd A lo m else 1 := rfl

/-- Defining equality for `TauCeti.leftSegmentProd`. -/
theorem leftSegmentProd_def {M : Type*} [One M] [Mul M] (A : ℕ → M) (lo hi : ℕ) :
    leftSegmentProd A lo hi =
      Nat.rec 1 (fun m ih ↦ if lo ≤ m then A m * ih else 1) hi := by
  induction hi with
  | zero => rfl
  | succ m ih => rw [leftSegmentProd_succ, ih]

/-- Whenever `hi ≤ lo`, the segment product `leftSegmentProd A lo hi` equals `1`. -/
theorem leftSegmentProd_of_le {M : Type*} [One M] [Mul M] (A : ℕ → M) {lo hi : ℕ} (h : hi ≤ lo) :
    leftSegmentProd A lo hi = 1 := by
  cases hi with
  | zero => rfl
  | succ m =>
    have hnot : ¬ lo ≤ m := by omega
    rw [leftSegmentProd_succ, ite_eq_right_iff.mpr fun hm ↦ False.elim (hnot hm)]

/-- At coinciding endpoints `lo = hi`, `leftSegmentProd A lo lo = 1`. -/
@[simp]
theorem leftSegmentProd_self {M : Type*} [One M] [Mul M] (A : ℕ → M) (lo : ℕ) :
    leftSegmentProd A lo lo = 1 :=
  leftSegmentProd_of_le A le_rfl

/-- Stepping the upper endpoint of `leftSegmentProd` when `lo ≤ m`. -/
theorem leftSegmentProd_succ_of_le {M : Type*} [One M] [Mul M] (A : ℕ → M) {lo m : ℕ}
    (h : lo ≤ m) :
    leftSegmentProd A lo (m + 1) = A m * leftSegmentProd A lo m := by
  rw [leftSegmentProd_succ, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)]

/-- Anchoring `leftSegmentProd` at lower endpoint `0` recovers `leftOrderedProd`. -/
@[simp]
theorem leftSegmentProd_zero_left {M : Type*} [One M] [Mul M] (A : ℕ → M) (n : ℕ) :
    leftSegmentProd A 0 n = leftOrderedProd n A := by
  induction n with
  | zero => rfl
  | succ m ih => rw [leftSegmentProd_succ_of_le A (Nat.zero_le m), ih, leftOrderedProd_succ]

/-- Congruence for `TauCeti.leftSegmentProd` on `[lo, hi)`. -/
theorem leftSegmentProd_congr {M : Type*} [One M] [Mul M] {lo hi : ℕ} {A B : ℕ → M}
    (h : ∀ k, lo ≤ k → k < hi → A k = B k) :
    leftSegmentProd A lo hi = leftSegmentProd B lo hi := by
  induction hi with
  | zero => rfl
  | succ m ih =>
    by_cases hlm : lo ≤ m
    · rw [leftSegmentProd_succ_of_le A hlm, leftSegmentProd_succ_of_le B hlm,
        h m hlm (Nat.lt_succ_self m), ih fun k hk1 hk2 ↦ h k hk1 (Nat.lt_succ_of_lt hk2)]
    · have hml : m + 1 ≤ lo := by omega
      rw [leftSegmentProd_of_le A hml, leftSegmentProd_of_le B hml]

section Monoid

variable {M : Type*} [Monoid M]

/-- Peeling off the rightmost factor `A k` from `leftSegmentProd A k n` when `k < n`. -/
theorem leftSegmentProd_succ_left (A : ℕ → M) {k n : ℕ} (h : k < n) :
    leftSegmentProd A k n = leftSegmentProd A (k + 1) n * A k := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm
      rw [leftSegmentProd_succ_of_le A le_rfl, leftSegmentProd_self, leftSegmentProd_self,
        mul_one, one_mul]
    · have hklt : k < m := by omega
      have hk1 : k + 1 ≤ m := hklt
      rw [leftSegmentProd_succ_of_le A hklt.le, leftSegmentProd_succ_of_le A hk1,
        ih hklt, mul_assoc]

/-- Concatenation of adjacent left-ordered segment products: for `k ≤ m ≤ n`,
`leftSegmentProd A m n * leftSegmentProd A k m = leftSegmentProd A k n`. -/
theorem leftSegmentProd_mul_leftSegmentProd (A : ℕ → M) {k m n : ℕ} (hkm : k ≤ m)
    (hmn : m ≤ n) :
    leftSegmentProd A m n * leftSegmentProd A k m = leftSegmentProd A k n := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hm0; subst hk0
    simp
  | succ r ih =>
    by_cases hmr : m = r + 1
    · subst hmr
      rw [leftSegmentProd_self, one_mul]
    · have hmr' : m ≤ r := by omega
      have hkr' : k ≤ r := hkm.trans hmr'
      rw [leftSegmentProd_succ_of_le A hmr', leftSegmentProd_succ_of_le A hkr', mul_assoc, ih hmr']

/-- Factoring `leftOrderedProd n A` at an intermediate index `k ≤ n`:
`leftSegmentProd A k n * leftOrderedProd k A = leftOrderedProd n A`. -/
theorem leftSegmentProd_mul_leftOrderedProd (A : ℕ → M) {k n : ℕ} (hkn : k ≤ n) :
    leftSegmentProd A k n * leftOrderedProd k A = leftOrderedProd n A := by
  rw [← leftSegmentProd_zero_left, ← leftSegmentProd_zero_left]
  exact leftSegmentProd_mul_leftSegmentProd A (Nat.zero_le k) hkn

/-- **Single-factor replacement splitting for `leftOrderedProd`.** For `k < j`, replacing the
`k`-th entry of `A` by `X` gives
`leftOrderedProd j (Function.update A k X) =
  leftSegmentProd A (k + 1) j * X * leftOrderedProd k A`. -/
theorem leftOrderedProd_split (A : ℕ → M) (X : M) {k j : ℕ} (hkj : k < j) :
    leftOrderedProd j (Function.update A k X) =
      leftSegmentProd A (k + 1) j * X * leftOrderedProd k A := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k = m
    · subst hkm
      have hcongr : leftOrderedProd k (Function.update A k X) = leftOrderedProd k A :=
        leftOrderedProd_congr fun r hr ↦ Function.update_of_ne hr.ne _ _
      rw [leftOrderedProd_succ, Function.update_self, hcongr, leftSegmentProd_self, one_mul]
    · have hklt : k < m := by omega
      have hk1 : k + 1 ≤ m := hklt
      have hne : m ≠ k := Ne.symm hkm
      rw [leftOrderedProd_succ, Function.update_of_ne hne, ih hklt,
        leftSegmentProd_succ_of_le A hk1, ← mul_assoc, ← mul_assoc]

end Monoid

section UnitaryProd

variable {M : Type*} [Monoid M] [StarMul M]

/-- Left-ordered products of unitary factors are unitary. -/
theorem leftOrderedProd_mem_unitary {n : ℕ} {A : ℕ → M} (hA : ∀ k < n, A k ∈ unitary M) :
    leftOrderedProd n A ∈ unitary M := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [leftOrderedProd_succ]
    exact (unitary M).mul_mem (hA k (Nat.lt_succ_self k))
      (ih fun m hm ↦ hA m (Nat.lt_succ_of_lt hm))

/-- Left-ordered segment products of unitary factors are unitary. -/
theorem leftSegmentProd_mem_unitary {lo hi : ℕ} {A : ℕ → M}
    (hA : ∀ k, lo ≤ k → k < hi → A k ∈ unitary M) :
    leftSegmentProd A lo hi ∈ unitary M := by
  induction hi with
  | zero => simp
  | succ m ih =>
    by_cases hlm : lo ≤ m
    · rw [leftSegmentProd_succ_of_le A hlm]
      exact (unitary M).mul_mem (hA m hlm (Nat.lt_succ_self m))
        (ih fun k hk1 hk2 ↦ hA k hk1 (Nat.lt_succ_of_lt hk2))
    · rw [leftSegmentProd_of_le A (by omega)]
      exact (unitary M).one_mem

end UnitaryProd

section GridFactorization

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- **Grid factorization for two-parameter linear propagators.** For any continuous path
`p : ℝ → B`, any time grid `τ : ℕ → ℝ`, and any `n : ℕ`,
`linearPropagator p (τ n) (τ 0) =
  leftOrderedProd n (fun k ↦ linearPropagator p (τ (k + 1)) (τ k))`. -/
theorem linearPropagator_grid_eq_leftOrderedProd {p : ℝ → B} (hp : Continuous p) (τ : ℕ → ℝ)
    (n : ℕ) :
    linearPropagator p (τ n) (τ 0) =
      leftOrderedProd n (fun k ↦ linearPropagator p (τ (k + 1)) (τ k)) := by
  induction n with
  | zero => simp [linearPropagator_self hp]
  | succ k ih =>
    rw [leftOrderedProd_succ, ← ih, linearPropagator_mul_linearPropagator hp]

/-- **Grid factorization for left Dyson series.** When `τ 0 = 0`,
`dysonSeriesLeft p (τ n) = leftOrderedProd n (fun k ↦ linearPropagator p (τ (k + 1)) (τ k))`. -/
theorem dysonSeriesLeft_grid_eq_leftOrderedProd {p : ℝ → B} (hp : Continuous p) {τ : ℕ → ℝ}
    (hτ : τ 0 = 0) (n : ℕ) :
    dysonSeriesLeft p (τ n) =
      leftOrderedProd n (fun k ↦ linearPropagator p (τ (k + 1)) (τ k)) := by
  rw [← linearPropagator_zero_right, ← hτ]
  exact linearPropagator_grid_eq_leftOrderedProd hp τ n

end GridFactorization

section LeftOrderedProdFDeriv

variable {𝕜 E B : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing B] [NormedAlgebra 𝕜 B]

/-- **Product rule for Fréchet derivatives of `TauCeti.leftOrderedProd`.** If each factor
`x ↦ A x k` for `k < j` has Fréchet derivative `DA k` at `x₀`, then `x ↦ leftOrderedProd j (A x)`
has Fréchet derivative `∑ k ∈ Finset.range j, (mulLeftRight 𝕜 B (leftSegmentProd (A x₀) (k + 1) j)
(leftOrderedProd k (A x₀))).comp (DA k)` at `x₀`. -/
theorem hasFDerivAt_leftOrderedProd {A : E → ℕ → B} {DA : ℕ → E →L[𝕜] B} {x₀ : E} {j : ℕ}
    (hA : ∀ k < j, HasFDerivAt (fun x ↦ A x k) (DA k) x₀) :
    HasFDerivAt (fun x ↦ leftOrderedProd j (A x))
      (∑ k ∈ Finset.range j,
        (ContinuousLinearMap.mulLeftRight 𝕜 B
          (leftSegmentProd (A x₀) (k + 1) j) (leftOrderedProd k (A x₀))).comp (DA k)) x₀ := by
  induction j with
  | zero =>
    simpa only [leftOrderedProd_zero, Finset.range_zero, Finset.sum_empty] using
      hasFDerivAt_const (1 : B) x₀
  | succ m ih =>
    have ih' := ih fun k hk ↦ hA k (Nat.lt_succ_of_lt hk)
    have hm := hA m (Nat.lt_succ_self m)
    have hmul := hm.mul' ih'
    refine hmul.congr_fderiv ?_
    ext v
    simp only [Finset.sum_range_succ, add_apply, sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply, smul_apply,
      smul_eq_mul, op_smul_eq_mul, leftSegmentProd_self, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
    rw [leftSegmentProd_succ_of_le (A x₀) hkm]
    simp only [mul_assoc]

/-- **Single-factor derivative of `TauCeti.leftOrderedProd` under `Function.update`.** For `k < j`
and a differentiable curve `C : 𝕜 → B` at `r₀`, the map
`r ↦ leftOrderedProd j (Function.update A k (C r))`
has derivative `leftSegmentProd A (k + 1) j * C' * leftOrderedProd k A` at `r₀`. -/
theorem hasDerivAt_leftOrderedProd_update {A : ℕ → B} {C : 𝕜 → B} {C' : B} {r₀ : 𝕜}
    {k j : ℕ} (hkj : k < j) (hC : HasDerivAt C C' r₀) :
    HasDerivAt (fun r ↦ leftOrderedProd j (Function.update A k (C r)))
      (leftSegmentProd A (k + 1) j * C' * leftOrderedProd k A) r₀ := by
  have hfun : (fun r ↦ leftOrderedProd j (Function.update A k (C r))) =
      fun r ↦ leftSegmentProd A (k + 1) j * C r * leftOrderedProd k A :=
    funext fun r ↦ leftOrderedProd_split A (C r) hkj
  rw [hfun]
  exact ((hC.const_mul (leftSegmentProd A (k + 1) j)).mul_const (leftOrderedProd k A))

/-- **Single-coordinate derivative of `TauCeti.leftOrderedProd` for decoupled factor maps.**
When each factor depends on a single coordinate `k ↦ C k (u k)`, perturbing coordinate `k < j` via
`Function.update u k r` differentiates to
`leftSegmentProd (fun m ↦ C m (u m)) (k + 1) j * C' * leftOrderedProd k (fun m ↦ C m (u m))`. -/
theorem hasDerivAt_leftOrderedProd_single_update {C : ℕ → 𝕜 → B} {u : ℕ → 𝕜} {C' : B}
    {k j : ℕ} (hkj : k < j) (hC : HasDerivAt (C k) C' (u k)) :
    HasDerivAt (fun r ↦ leftOrderedProd j (fun m ↦ C m (Function.update u k r m)))
      (leftSegmentProd (fun m ↦ C m (u m)) (k + 1) j * C' *
        leftOrderedProd k (fun m ↦ C m (u m))) (u k) := by
  have hfun : (fun r ↦ leftOrderedProd j (fun m ↦ C m (Function.update u k r m))) =
      fun r ↦ leftOrderedProd j (Function.update (fun m ↦ C m (u m)) k (C k r)) := by
    ext r
    refine leftOrderedProd_congr fun m _ ↦ ?_
    by_cases hm : m = k
    · subst hm; simp
    · simp [Function.update_of_ne hm]
  rw [hfun]
  exact hasDerivAt_leftOrderedProd_update hkj hC

end LeftOrderedProdFDeriv

end LeftOrderedProd

end TauCeti

/-! ### Matrix Unitary Propagators and Trace-Form Operator Derivatives -/

namespace Matrix

section OperatorUnitaryAndTrace

open scoped Matrix Matrix.Norms.Operator

section UnitaryGroupPropagators

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

attribute [local instance] Matrix.linftyOpContinuousStar

/-- The left Dyson series of a continuous skew-Hermitian matrix path `M : ℝ → Matrix n n 𝕜`
(`∀ t, (M t)ᴴ = -M t`) lies in `Matrix.unitaryGroup n 𝕜` for every `t : ℝ`. -/
theorem dysonSeriesLeft_mem_unitaryGroup {M : ℝ → Matrix n n 𝕜} (hM : Continuous M)
    (hskew : ∀ t, (M t)ᴴ = -M t) (t : ℝ) :
    TauCeti.dysonSeriesLeft M t ∈ Matrix.unitaryGroup n 𝕜 :=
  TauCeti.dysonSeriesLeft_mem_unitary hM
    (fun r ↦ (star_eq_conjTranspose (M r)).trans (hskew r)) t

/-- The two-parameter linear propagator of a continuous skew-Hermitian matrix path lies in
`Matrix.unitaryGroup n 𝕜` for all `t, s : ℝ`. -/
theorem linearPropagator_mem_unitaryGroup {M : ℝ → Matrix n n 𝕜} (hM : Continuous M)
    (hskew : ∀ r, (M r)ᴴ = -M r) (t s : ℝ) :
    TauCeti.linearPropagator M t s ∈ Matrix.unitaryGroup n 𝕜 :=
  TauCeti.linearPropagator_mem_unitary hM
    (fun r ↦ (star_eq_conjTranspose (M r)).trans (hskew r)) t s

/-- The left Dyson series of the clamped extension `TauCeti.extendIcc a b hab M` of a skew-Hermitian
matrix path continuous on `[a, b]` lies in `Matrix.unitaryGroup n 𝕜` for every `t : ℝ`. -/
theorem dysonSeriesLeft_extendIcc_mem_unitaryGroup {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix n n 𝕜} (hM : ContinuousOn M (Icc a b))
    (hskew : ∀ r ∈ Icc a b, (M r)ᴴ = -M r) (t : ℝ) :
    TauCeti.dysonSeriesLeft (TauCeti.extendIcc a b hab M) t ∈ Matrix.unitaryGroup n 𝕜 :=
  TauCeti.dysonSeriesLeft_extendIcc_mem_unitary hab hM
    (fun r hr ↦ (star_eq_conjTranspose (M r)).trans (hskew r hr)) t

/-- The two-parameter linear propagator of the clamped extension `TauCeti.extendIcc a b hab M` of a
skew-Hermitian matrix path continuous on `[a, b]` lies in `Matrix.unitaryGroup n 𝕜` for all
`t, s : ℝ`. -/
theorem linearPropagator_extendIcc_mem_unitaryGroup {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix n n 𝕜} (hM : ContinuousOn M (Icc a b))
    (hskew : ∀ r ∈ Icc a b, (M r)ᴴ = -M r) (t s : ℝ) :
    TauCeti.linearPropagator (TauCeti.extendIcc a b hab M) t s ∈ Matrix.unitaryGroup n 𝕜 :=
  TauCeti.linearPropagator_extendIcc_mem_unitary hab hM
    (fun r hr ↦ (star_eq_conjTranspose (M r)).trans (hskew r hr)) t s

/-- For any skew-Hermitian matrix `A : Matrix n n 𝕜` (`Aᴴ = -A`) and `t : ℝ`, the exponential
`NormedSpace.exp (t • A)` lies in `Matrix.unitaryGroup n 𝕜`. -/
theorem exp_mem_unitaryGroup_of_isSkewAdjoint {A : Matrix n n 𝕜} (hA : Aᴴ = -A) (t : ℝ) :
    NormedSpace.exp (t • A) ∈ Matrix.unitaryGroup n 𝕜 := by
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_smul, star_trivial, hA, smul_neg]

end UnitaryGroupPropagators

section TraceFDeriv

variable {E m k : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype k]

/-- Continuous `ℝ`-linear map `A ↦ (Aᴴ * V).trace` on `Matrix m k ℂ` equipped with
`Matrix.Norms.Operator`. -/
def traceConjTransposeMulCLM (V : Matrix m k ℂ) : Matrix m k ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ (Aᴴ * V).trace
      map_add' := fun A B ↦ by rw [conjTranspose_add, Matrix.add_mul, trace_add]
      map_smul' := fun r A ↦ by
        simp only [RingHom.id_apply, conjTranspose_smul, star_trivial, Matrix.smul_mul,
          trace_smul] }
    (∑ j : k, ∑ i : m, ‖V i j‖)
    fun A ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, trace, diag_apply, Matrix.mul_apply,
        conjTranspose_apply, RCLike.star_def]
      calc ‖∑ j : k, ∑ i : m, starRingEnd ℂ (A i j) * V i j‖
          ≤ ∑ j : k, ‖∑ i : m, starRingEnd ℂ (A i j) * V i j‖ := norm_sum_le _ _
        _ ≤ ∑ j : k, ∑ i : m, ‖starRingEnd ℂ (A i j) * V i j‖ :=
            Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
        _ ≤ ∑ j : k, ∑ i : m, ‖V i j‖ * ‖A‖ := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul, Complex.norm_conj, mul_comm]
            exact mul_le_mul_of_nonneg_left (norm_apply_le_linfty_opNorm A i j) (norm_nonneg _)
        _ = (∑ j : k, ∑ i : m, ‖V i j‖) * ‖A‖ := by
            simp only [← Finset.sum_mul]

/-- Unfolded formula for `Matrix.traceConjTransposeMulCLM`. -/
theorem traceConjTransposeMulCLM_def (V : Matrix m k ℂ) :
    ⇑(traceConjTransposeMulCLM V) = fun A ↦ (Aᴴ * V).trace := rfl

/-- Pointwise evaluation of `Matrix.traceConjTransposeMulCLM`. -/
@[simp, grind =]
theorem traceConjTransposeMulCLM_apply (V A : Matrix m k ℂ) :
    traceConjTransposeMulCLM V A = (Aᴴ * V).trace := rfl

/-- Continuous `ℝ`-linear entry evaluation `A ↦ A i j` on `Matrix m k ℂ` equipped with
`Matrix.Norms.Operator`. -/
def linftyOpEntryCLM (i : m) (j : k) : Matrix m k ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact norm_apply_le_linfty_opNorm A i j

/-- Unfolded formula for `Matrix.linftyOpEntryCLM`. -/
theorem linftyOpEntryCLM_def (i : m) (j : k) :
    ⇑(linftyOpEntryCLM (m := m) (k := k) i j) = fun A ↦ A i j := rfl

/-- Pointwise evaluation of `Matrix.linftyOpEntryCLM`. -/
@[simp, grind =]
theorem linftyOpEntryCLM_apply (i : m) (j : k) (A : Matrix m k ℂ) :
    linftyOpEntryCLM i j A = A i j := rfl

/-- **Trace-form Fréchet derivative.** If `F : E → Matrix m k ℂ` has Fréchet derivative `DF` at
`x₀` (in the operator norm), then `x ↦ ((F x)ᴴ * V).trace` has Fréchet derivative
`(traceConjTransposeMulCLM V).comp DF` at `x₀`. -/
theorem hasFDerivAt_trace_conjTranspose_mul_right {F : E → Matrix m k ℂ}
    {DF : E →L[ℝ] Matrix m k ℂ} (V : Matrix m k ℂ) {x₀ : E} (hF : HasFDerivAt F DF x₀) :
    HasFDerivAt (fun x ↦ ((F x)ᴴ * V).trace) ((traceConjTransposeMulCLM V).comp DF) x₀ :=
  (traceConjTransposeMulCLM V).hasFDerivAt.comp x₀ hF

/-- **Squared trace-overlap Fréchet derivative.** If `F : E → Matrix m k ℂ` has Fréchet
derivative `DF` at `x₀` (in the operator norm), then `x ↦ ‖((F x)ᴴ * V).trace‖ ^ 2` has Fréchet
derivative `2 • (innerSL ℝ (((F x₀)ᴴ * V).trace)).comp ((traceConjTransposeMulCLM V).comp DF)`
at `x₀`. -/
theorem hasFDerivAt_norm_sq_trace_conjTranspose_mul_right {F : E → Matrix m k ℂ}
    {DF : E →L[ℝ] Matrix m k ℂ} (V : Matrix m k ℂ) {x₀ : E} (hF : HasFDerivAt F DF x₀) :
    HasFDerivAt (fun x ↦ ‖((F x)ᴴ * V).trace‖ ^ 2)
      (2 • (innerSL ℝ (((F x₀)ᴴ * V).trace)).comp ((traceConjTransposeMulCLM V).comp DF)) x₀ :=
  (hasFDerivAt_trace_conjTranspose_mul_right V hF).norm_sq

/-- **Hermitian quadratic trace-form Fréchet derivative.** If `W : Matrix m m ℂ` is Hermitian and
`F : E → Matrix m k ℂ` has Fréchet derivative `DF` at `x₀` (in the operator norm), then
`x ↦ ((F x)ᴴ * W * F x).trace.re` has Fréchet derivative
`2 • Complex.reCLM.comp ((traceConjTransposeMulCLM (W * F x₀)).comp DF)` at `x₀`. -/
theorem hasFDerivAt_re_trace_conjTranspose_mul_hermitian {F : E → Matrix m k ℂ}
    {DF : E →L[ℝ] Matrix m k ℂ} {W : Matrix m m ℂ} (hW : W.IsHermitian) {x₀ : E}
    (hF : HasFDerivAt F DF x₀) :
    HasFDerivAt (fun x ↦ ((F x)ᴴ * W * F x).trace.re)
      (2 • Complex.reCLM.comp ((traceConjTransposeMulCLM (W * F x₀)).comp DF)) x₀ := by
  let B₀ : Matrix m k ℂ →L[ℝ] Matrix m k ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous₂
      { toFun := fun A ↦
          { toFun := fun C ↦ (Aᴴ * W * C).trace
            map_add' := fun C₁ C₂ ↦ by rw [Matrix.mul_add, trace_add]
            map_smul' := fun r C ↦ by
              simp only [RingHom.id_apply, Matrix.mul_smul, trace_smul] }
        map_add' := fun A₁ A₂ ↦ by
          ext C
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, conjTranspose_add,
            Matrix.add_mul, trace_add]
        map_smul' := fun r A ↦ by
          ext C
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
            conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul] }
      (∑ j : k, ∑ i : m, ∑ l : m, ‖W i l‖)
      fun A C ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, trace, diag_apply, Matrix.mul_apply,
          conjTranspose_apply, RCLike.star_def]
        calc ‖∑ j : k, ∑ i : m, (∑ l : m, starRingEnd ℂ (A l j) * W l i) * C i j‖
            ≤ ∑ j : k, ‖∑ i : m, (∑ l : m, starRingEnd ℂ (A l j) * W l i) * C i j‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j : k, ∑ i : m, ‖(∑ l : m, starRingEnd ℂ (A l j) * W l i) * C i j‖ :=
              Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
          _ ≤ ∑ j : k, ∑ i : m, ∑ l : m, ‖starRingEnd ℂ (A l j) * W l i * C i j‖ := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
              rw [Finset.sum_mul]
              exact norm_sum_le _ _
          _ ≤ ∑ j : k, ∑ i : m, ∑ l : m, ‖W l i‖ * ‖A‖ * ‖C‖ := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
                Finset.sum_le_sum fun l _ ↦ ?_
              rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm ‖A l j‖ ‖W l i‖]
              gcongr
              · exact norm_apply_le_linfty_opNorm A l j
              · exact norm_apply_le_linfty_opNorm C i j
          _ = (∑ j : k, ∑ i : m, ∑ l : m, ‖W i l‖) * ‖A‖ * ‖C‖ := by
              simp only [← Finset.sum_mul]
              congr 2
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              exact Finset.sum_comm
  have hB := (B₀.isBoundedBilinearMap.hasFDerivAt (F x₀, F x₀)).comp x₀ (hF.prodMk hF)
  have hre := Complex.reCLM.hasFDerivAt.comp x₀ hB
  refine hre.congr_fderiv ?_
  ext v
  have hsym : ((F x₀)ᴴ * W * DF v).trace.re = ((DF v)ᴴ * W * F x₀).trace.re := by
    have hconj : star ((F x₀)ᴴ * W * DF v).trace = ((DF v)ᴴ * W * F x₀).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        hW.eq, Matrix.mul_assoc]
    calc ((F x₀)ᴴ * W * DF v).trace.re
        = (star ((F x₀)ᴴ * W * DF v).trace).re := (Complex.conj_re _).symm
      _ = ((DF v)ᴴ * W * F x₀).trace.re := by rw [hconj]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    traceConjTransposeMulCLM_apply, IsBoundedBilinearMap.deriv_apply]
  change (B₀ (F x₀) (DF v) + B₀ (DF v) (F x₀)).re = 2 • ((DF v)ᴴ * (W * F x₀)).trace.re
  have hB1 : B₀ (F x₀) (DF v) = ((F x₀)ᴴ * W * DF v).trace := rfl
  have hB2 : B₀ (DF v) (F x₀) = ((DF v)ᴴ * W * F x₀).trace := rfl
  rw [hB1, hB2, Complex.add_re, hsym, Matrix.mul_assoc, nsmul_eq_mul]
  ring

end TraceFDeriv

end OperatorUnitaryAndTrace

/-! ### Algebraic Left-Ordered Product Unitarity and Discrete Adjoint Definitions -/

section DiscreteAdjointDefs

/-- Matrix specialization of `TauCeti.leftOrderedProd_mem_unitary`: left-ordered products of
matrices in `Matrix.unitaryGroup n α` remain in `Matrix.unitaryGroup n α`. -/
theorem leftOrderedProd_mem_unitaryGroup {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    [StarRing α] {m : ℕ} {A : ℕ → Matrix n n α} (hA : ∀ k < m, A k ∈ Matrix.unitaryGroup n α) :
    TauCeti.leftOrderedProd m A ∈ Matrix.unitaryGroup n α :=
  TauCeti.leftOrderedProd_mem_unitary hA

variable {m k : Type*} [Fintype m]

/-- **Backward discrete adjoint** (terminal-costate pullback) for a sequence of transition matrices
`A : ℕ → Matrix m m ℂ` and terminal matrix `V : Matrix m k ℂ`:
`backwardAdjoint A V p j = V` for `p ≤ j` and `(A j)ᴴ * backwardAdjoint A V p (j + 1)` for
`j < p`. -/
def backwardAdjoint (A : ℕ → Matrix m m ℂ) (V : Matrix m k ℂ) (p j : ℕ) : Matrix m k ℂ :=
  if p ≤ j then V else (A j)ᴴ * backwardAdjoint A V p (j + 1)
termination_by p - j

/-- Unfolded recursion for `Matrix.backwardAdjoint`. -/
theorem backwardAdjoint_def (A : ℕ → Matrix m m ℂ) (V : Matrix m k ℂ) (p j : ℕ) :
    backwardAdjoint A V p j = if p ≤ j then V else (A j)ᴴ * backwardAdjoint A V p (j + 1) := by
  rw [backwardAdjoint]

/-- For `p ≤ j`, `Matrix.backwardAdjoint A V p j` equals `V`. -/
theorem backwardAdjoint_of_le (A : ℕ → Matrix m m ℂ) (V : Matrix m k ℂ) {p j : ℕ} (h : p ≤ j) :
    backwardAdjoint A V p j = V := by
  rw [backwardAdjoint_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)]

/-- At the terminal index `j = p`, `Matrix.backwardAdjoint A V p p = V`. -/
@[simp, grind =]
theorem backwardAdjoint_self (A : ℕ → Matrix m m ℂ) (V : Matrix m k ℂ) (p : ℕ) :
    backwardAdjoint A V p p = V :=
  backwardAdjoint_of_le A V le_rfl

/-- Backward recurrence step for `Matrix.backwardAdjoint` when `j < p`. -/
theorem backwardAdjoint_succ (A : ℕ → Matrix m m ℂ) (V : Matrix m k ℂ) {p j : ℕ} (h : j < p) :
    backwardAdjoint A V p j = (A j)ᴴ * backwardAdjoint A V p (j + 1) := by
  rw [backwardAdjoint_def, ite_eq_right_iff.mpr fun hle ↦ False.elim (Nat.not_le_of_lt h hle)]

variable [DecidableEq m]

/-- **Running discrete adjoint** (weighted state-tracking costate accumulation) for transition
matrices `A : ℕ → Matrix m m ℂ`, weight matrix `W : Matrix m m ℂ`, initial state matrix
`P : Matrix m k ℂ`, and scalar weights `w : ℕ → ℝ`. -/
def runningAdjoint (A : ℕ → Matrix m m ℂ) (W : Matrix m m ℂ) (P : Matrix m k ℂ) (w : ℕ → ℝ)
    (p j : ℕ) : Matrix m k ℂ :=
  if p ≤ j then (w p : ℂ) • (W * TauCeti.leftOrderedProd p A * P)
  else (w j : ℂ) • (W * TauCeti.leftOrderedProd j A * P) +
    (A j)ᴴ * runningAdjoint A W P w p (j + 1)
termination_by p - j

/-- Unfolded recursion for `Matrix.runningAdjoint`. -/
theorem runningAdjoint_def (A : ℕ → Matrix m m ℂ) (W : Matrix m m ℂ) (P : Matrix m k ℂ)
    (w : ℕ → ℝ) (p j : ℕ) :
    runningAdjoint A W P w p j =
      if p ≤ j then (w p : ℂ) • (W * TauCeti.leftOrderedProd p A * P)
      else (w j : ℂ) • (W * TauCeti.leftOrderedProd j A * P) +
        (A j)ᴴ * runningAdjoint A W P w p (j + 1) := by
  rw [runningAdjoint]

/-- For `p ≤ j`, `Matrix.runningAdjoint A W P w p j` equals the terminal weighted term. -/
theorem runningAdjoint_of_le (A : ℕ → Matrix m m ℂ) (W : Matrix m m ℂ) (P : Matrix m k ℂ)
    (w : ℕ → ℝ) {p j : ℕ} (h : p ≤ j) :
    runningAdjoint A W P w p j = (w p : ℂ) • (W * TauCeti.leftOrderedProd p A * P) := by
  rw [runningAdjoint_def, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)]

/-- At the terminal index `j = p`, `Matrix.runningAdjoint A W P w p p` equals
`(w p : ℂ) • (W * TauCeti.leftOrderedProd p A * P)`. -/
@[simp, grind =]
theorem runningAdjoint_self (A : ℕ → Matrix m m ℂ) (W : Matrix m m ℂ) (P : Matrix m k ℂ)
    (w : ℕ → ℝ) (p : ℕ) :
    runningAdjoint A W P w p p = (w p : ℂ) • (W * TauCeti.leftOrderedProd p A * P) :=
  runningAdjoint_of_le A W P w le_rfl

/-- Backward recurrence step for `Matrix.runningAdjoint` when `j < p`. -/
theorem runningAdjoint_succ (A : ℕ → Matrix m m ℂ) (W : Matrix m m ℂ) (P : Matrix m k ℂ)
    (w : ℕ → ℝ) {p j : ℕ} (h : j < p) :
    runningAdjoint A W P w p j =
      (w j : ℂ) • (W * TauCeti.leftOrderedProd j A * P) +
        (A j)ᴴ * runningAdjoint A W P w p (j + 1) := by
  rw [runningAdjoint_def, ite_eq_right_iff.mpr fun hle ↦ False.elim (Nat.not_le_of_lt h hle)]

end DiscreteAdjointDefs

/-! ### Frobenius Inner-Product Calculus, Pullbacks, and Entrywise Derivative Bridges -/

section FrobeniusCalculus

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section AdjointPullbacks

/-- When `W : Matrix m m ℂ` is Hermitian, `(⟪X, W * Y⟫_ℂ).re = (⟪Y, W * X⟫_ℂ).re`. -/
theorem frobenius_inner_isHermitian_re_comm {m k : Type*} [Fintype m] [Fintype k]
    {W : Matrix m m ℂ} (hW : W.IsHermitian) (X Y : Matrix m k ℂ) :
    (⟪X, W * Y⟫_ℂ).re = (⟪Y, W * X⟫_ℂ).re := by
  calc (⟪X, W * Y⟫_ℂ).re
      = (starRingEnd ℂ ⟪X, W * Y⟫_ℂ).re := (Complex.conj_re _).symm
    _ = (⟪W * Y, X⟫_ℂ).re := by rw [inner_conj_symm]
    _ = (⟪Wᴴ * Y, X⟫_ℂ).re := by rw [hW.eq]
    _ = (⟪Y, W * X⟫_ℂ).re := by rw [frobenius_inner_conjTranspose_mul_left]

/-- **Backward discrete adjoint pullback identity.** For `j ≤ p`,
`⟪TauCeti.leftSegmentProd A j p * X, V⟫_ℂ = ⟪X, Matrix.backwardAdjoint A V p j⟫_ℂ`. -/
theorem frobenius_inner_leftSegmentProd_mul_eq_backwardAdjoint {m k : Type*} [Fintype m]
    [DecidableEq m] [Fintype k] (A : ℕ → Matrix m m ℂ) (V : Matrix m k ℂ) (X : Matrix m k ℂ)
    {p j : ℕ} (hjp : j ≤ p) :
    ⟪TauCeti.leftSegmentProd A j p * X, V⟫_ℂ = ⟪X, backwardAdjoint A V p j⟫_ℂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hjp
  induction d generalizing j X with
  | zero =>
    have hj : j = p := by omega
    subst hj
    rw [TauCeti.leftSegmentProd_self, Matrix.one_mul, backwardAdjoint_self]
  | succ d ih =>
    have hlt : j < p := by omega
    have hstep : p = d + (j + 1) := by omega
    rw [TauCeti.leftSegmentProd_succ_left A hlt, Matrix.mul_assoc,
      ih (A j * X) (by omega) hstep, ← conjTranspose_conjTranspose (A j),
      frobenius_inner_conjTranspose_mul_left, ← backwardAdjoint_succ A V hlt]

/-- **Running discrete adjoint pullback identity.** For `lo ≤ p`,
`∑ j ∈ Finset.Icc lo p, (w j : ℂ) * ⟪TauCeti.leftSegmentProd A lo j * X,
W * TauCeti.leftOrderedProd j A * P⟫_ℂ = ⟪X, Matrix.runningAdjoint A W P w p lo⟫_ℂ`. -/
theorem sum_smul_frobenius_inner_leftSegmentProd_eq_runningAdjoint {m k : Type*} [Fintype m]
    [DecidableEq m] [Fintype k] (A : ℕ → Matrix m m ℂ) (W : Matrix m m ℂ) (P : Matrix m k ℂ)
    (w : ℕ → ℝ) (X : Matrix m k ℂ) {p lo : ℕ} (hlp : lo ≤ p) :
    ∑ j ∈ Finset.Icc lo p,
        (w j : ℂ) * ⟪TauCeti.leftSegmentProd A lo j * X, W * TauCeti.leftOrderedProd j A * P⟫_ℂ =
      ⟪X, runningAdjoint A W P w p lo⟫_ℂ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hlp
  induction d generalizing lo X with
  | zero =>
    have hlo : lo = p := by omega
    subst hlo
    rw [Finset.Icc_self, Finset.sum_singleton, TauCeti.leftSegmentProd_self, Matrix.one_mul,
      runningAdjoint_self]
    simp only [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul, trace_smul,
      smul_eq_mul]
  | succ d ih =>
    have hlt : lo < p := by omega
    have hstep : p = d + (lo + 1) := by omega
    rw [← Finset.insert_Icc_succ_left_eq_Icc hlp, Order.succ_eq_add_one, Finset.sum_insert
      (by simp only [Finset.mem_Icc, not_and, not_le]; omega)]
    have htail : ∑ j ∈ Finset.Icc (lo + 1) p, (w j : ℂ) *
        ⟪TauCeti.leftSegmentProd A lo j * X, W * TauCeti.leftOrderedProd j A * P⟫_ℂ =
        ⟪X, (A lo)ᴴ * runningAdjoint A W P w p (lo + 1)⟫_ℂ := by
      have hcongr : ∑ j ∈ Finset.Icc (lo + 1) p, (w j : ℂ) *
          ⟪TauCeti.leftSegmentProd A lo j * X, W * TauCeti.leftOrderedProd j A * P⟫_ℂ =
          ∑ j ∈ Finset.Icc (lo + 1) p, (w j : ℂ) *
            ⟪TauCeti.leftSegmentProd A (lo + 1) j * (A lo * X),
              W * TauCeti.leftOrderedProd j A * P⟫_ℂ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlo_lt : lo < j := by
          have := (Finset.mem_Icc.mp hj).1
          omega
        rw [TauCeti.leftSegmentProd_succ_left A hlo_lt, Matrix.mul_assoc]
      rw [hcongr, ih (A lo * X) (by omega) hstep, ← frobenius_inner_conjTranspose_mul_left,
        conjTranspose_conjTranspose]
    rw [htail, TauCeti.leftSegmentProd_self, Matrix.one_mul, runningAdjoint_succ A W P w hlt]
    simp only [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_add, trace_add,
      Matrix.mul_smul, trace_smul, smul_eq_mul]

end AdjointPullbacks

section EntrywiseFDeriv

variable {E m k : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype m] [Fintype k]

private lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  calc ∑ i ∈ s, f i ^ 2
      = ∑ i ∈ s, f i * f i := by simp only [sq]
    _ ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum hf hi) (hf i hi)
    _ = (∑ i ∈ s, f i) ^ 2 := by rw [← Finset.sum_mul, sq]

/-- Continuous `ℝ`-linear map assembling entrywise continuous linear maps `DF : m → k → E →L[ℝ] ℂ`
into `E →L[ℝ] Matrix m k ℂ` equipped with `Matrix.Norms.Frobenius`. -/
def entrywiseMatrixCLM (DF : m → k → E →L[ℝ] ℂ) : E →L[ℝ] Matrix m k ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ Matrix.of fun i j ↦ DF i j v
      map_add' := fun u v ↦ by ext i j; simp
      map_smul' := fun r v ↦ by ext i j; simp }
    (∑ i : m, ∑ j : k, ‖DF i j‖)
    fun v ↦ by
      have hsq : ‖Matrix.of (fun i j ↦ DF i j v)‖ ^ 2 ≤
          ((∑ i : m, ∑ j : k, ‖DF i j‖) * ‖v‖) ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_normSq]
        simp only [Matrix.of_apply, Complex.normSq_eq_norm_sq]
        have h1 : ∑ i : m, ∑ j : k, ‖DF i j v‖ ^ 2 ≤
            ∑ i : m, (∑ j : k, ‖DF i j v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ sum_sq_le_sq_sum_nonneg _ fun j _ ↦ norm_nonneg _
        have h2 : ∑ i : m, (∑ j : k, ‖DF i j v‖) ^ 2 ≤
            (∑ i : m, ∑ j : k, ‖DF i j v‖) ^ 2 :=
          sum_sq_le_sq_sum_nonneg _ fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
        have h3 : ∑ i : m, ∑ j : k, ‖DF i j v‖ ≤ (∑ i : m, ∑ j : k, ‖DF i j‖) * ‖v‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ ↦ (DF i j).le_opNorm v
        have hsum_nonneg : 0 ≤ ∑ i : m, ∑ j : k, ‖DF i j v‖ :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        exact (h1.trans h2).trans (pow_le_pow_left₀ hsum_nonneg h3 2)
      have hrhs : 0 ≤ (∑ i : m, ∑ j : k, ‖DF i j‖) * ‖v‖ :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (norm_nonneg _)
      exact (sq_le_sq₀ (norm_nonneg _) hrhs).mp hsq

/-- Unfolded formula for `Matrix.entrywiseMatrixCLM`. -/
theorem entrywiseMatrixCLM_def (DF : m → k → E →L[ℝ] ℂ) :
    ⇑(entrywiseMatrixCLM DF) = fun v ↦ Matrix.of fun i j ↦ DF i j v := rfl

/-- Pointwise evaluation of `Matrix.entrywiseMatrixCLM`. -/
@[simp, grind =]
theorem entrywiseMatrixCLM_apply (DF : m → k → E →L[ℝ] ℂ) (v : E) :
    entrywiseMatrixCLM DF v = Matrix.of fun i j ↦ DF i j v := rfl

/-- Continuous `ℝ`-linear map `A ↦ ⟪A, V⟫_ℂ` on `Matrix m k ℂ` equipped with
`Matrix.Norms.Frobenius`. -/
def frobeniusInnerLeftCLM (V : Matrix m k ℂ) : Matrix m k ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ ⟪A, V⟫_ℂ
      map_add' := fun A B ↦ inner_add_left A B V
      map_smul' := fun r A ↦ by
        change ⟪r • A, V⟫_ℂ = r • ⟪A, V⟫_ℂ
        rw [frobenius_inner_eq_sum_conj_mul, frobenius_inner_eq_sum_conj_mul,
          Complex.real_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change starRingEnd ℂ (r • A i j) * V i j = ↑r * (starRingEnd ℂ (A i j) * V i j)
        rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc] }
    ‖V‖
    fun A ↦ by
      change ‖⟪A, V⟫_ℂ‖ ≤ ‖V‖ * ‖A‖
      rw [mul_comm]
      exact norm_inner_le_norm A V

/-- Unfolded formula for `Matrix.frobeniusInnerLeftCLM`. -/
theorem frobeniusInnerLeftCLM_def (V : Matrix m k ℂ) :
    ⇑(frobeniusInnerLeftCLM V) = fun A ↦ ⟪A, V⟫_ℂ := rfl

/-- Pointwise evaluation of `Matrix.frobeniusInnerLeftCLM`. -/
@[simp, grind =]
theorem frobeniusInnerLeftCLM_apply (V A : Matrix m k ℂ) :
    frobeniusInnerLeftCLM V A = ⟪A, V⟫_ℂ := rfl

private theorem hasFDerivAt_frobenius_inner_of_entries {F : E → Matrix m k ℂ}
    {DF : m → k → E →L[ℝ] ℂ} (V : Matrix m k ℂ) {x₀ : E}
    (hF : ∀ i j, HasFDerivAt (fun x ↦ F x i j) (DF i j) x₀) :
    HasFDerivAt (fun x ↦ ⟪F x, V⟫_ℂ)
      ((frobeniusInnerLeftCLM V).comp (entrywiseMatrixCLM DF)) x₀ := by
  have hfun : (fun x ↦ ⟪F x, V⟫_ℂ) = fun x ↦ ∑ i : m, ∑ j : k, star (F x i j) * V i j := by
    ext x
    exact frobenius_inner_eq_sum_conj_mul (F x) V
  rw [hfun]
  have hterm : ∀ i j, HasFDerivAt (fun x ↦ star (F x i j) * V i j)
      (((ContinuousLinearMap.mul ℝ ℂ).flip (V i j)).comp
        (((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp (DF i j))) x₀ := fun i j ↦ by
    have hs := (hF i j).star.mul_const (V i j)
    refine hs.congr_fderiv ?_
    ext v
    simp
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', frobeniusInnerLeftCLM_apply, entrywiseMatrixCLM_apply,
    frobenius_inner_eq_sum_conj_mul, of_apply]
  rfl

/-- **Entrywise derivative bridge for squared Frobenius overlap.** Given entrywise Fréchet
derivatives `hF : ∀ i j, HasFDerivAt (fun x ↦ F x i j) (DF i j) x₀`, the squared Frobenius
inner product `x ↦ ‖⟪F x, V⟫_ℂ‖ ^ 2` has Fréchet derivative
`2 • (innerSL ℝ ⟪F x₀, V⟫_ℂ).comp ((frobeniusInnerLeftCLM V).comp (entrywiseMatrixCLM DF))`
at `x₀`. -/
theorem hasFDerivAt_norm_sq_frobenius_inner_of_entries {F : E → Matrix m k ℂ}
    {DF : m → k → E →L[ℝ] ℂ} (V : Matrix m k ℂ) {x₀ : E}
    (hF : ∀ i j, HasFDerivAt (fun x ↦ F x i j) (DF i j) x₀) :
    HasFDerivAt (fun x ↦ ‖⟪F x, V⟫_ℂ‖ ^ 2)
      (2 • (innerSL ℝ ⟪F x₀, V⟫_ℂ).comp
        ((frobeniusInnerLeftCLM V).comp (entrywiseMatrixCLM DF))) x₀ :=
  (hasFDerivAt_frobenius_inner_of_entries V hF).norm_sq

/-- **Entrywise derivative bridge for Hermitian quadratic Frobenius forms.** Given Hermitian
`W : Matrix m m ℂ` and entrywise Fréchet derivatives
`hF : ∀ i j, HasFDerivAt (fun x ↦ F x i j) (DF i j) x₀`, the quadratic form
`x ↦ (⟪F x, W * F x⟫_ℂ).re` has Fréchet derivative
`2 • Complex.reCLM.comp ((frobeniusInnerLeftCLM (W * F x₀)).comp (entrywiseMatrixCLM DF))`
at `x₀`. -/
theorem hasFDerivAt_re_frobenius_inner_mul_left_of_entries {F : E → Matrix m k ℂ}
    {DF : m → k → E →L[ℝ] ℂ} {W : Matrix m m ℂ} (hW : W.IsHermitian) {x₀ : E}
    (hF : ∀ i j, HasFDerivAt (fun x ↦ F x i j) (DF i j) x₀) :
    HasFDerivAt (fun x ↦ (⟪F x, W * F x⟫_ℂ).re)
      (2 • Complex.reCLM.comp
        ((frobeniusInnerLeftCLM (W * F x₀)).comp (entrywiseMatrixCLM DF))) x₀ := by
  have hfun : (fun x ↦ ⟪F x, W * F x⟫_ℂ) =
      fun x ↦ ∑ i : m, ∑ j : k, ∑ l : m, (star (F x i j) * W i l) * F x l j := by
    ext x
    rw [frobenius_inner_eq_sum_conj_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.mul_sum, mul_assoc, RCLike.star_def]
  have hterm : ∀ i j l, HasFDerivAt (fun x ↦ (star (F x i j) * W i l) * F x l j)
      (((star (F x₀ i j) * W i l) • DF l j) +
        (((ContinuousLinearMap.mul ℝ ℂ).flip (F x₀ l j * W i l)).comp
          (((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp (DF i j)))) x₀ := fun i j l ↦ by
    have h1 := ((hF i j).star.mul_const (W i l)).mul (hF l j)
    refine h1.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    have hst : ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (DF i j v) = star (DF i j v) := rfl
    rw [hst]
    ring
  have hsum : HasFDerivAt (fun x ↦ ⟪F x, W * F x⟫_ℂ)
      (∑ i : m, ∑ j : k, ∑ l : m,
        (((star (F x₀ i j) * W i l) • DF l j) +
          (((ContinuousLinearMap.mul ℝ ℂ).flip (F x₀ l j * W i l)).comp
            (((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp (DF i j))))) x₀ := by
    rw [hfun]
    exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦ hterm i j l
  have hre := Complex.reCLM.hasFDerivAt.comp x₀ hsum
  refine hre.congr_fderiv ?_
  ext v
  let δF : Matrix m k ℂ := entrywiseMatrixCLM DF v
  have hsum_eval :
      (∑ i : m, ∑ j : k, ∑ l : m,
        ((star (F x₀ i j) * W i l) * DF l j v +
          (((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (DF i j v)) * (F x₀ l j * W i l))) =
        ⟪F x₀, W * δF⟫_ℂ + ⟪δF, W * F x₀⟫_ℂ := by
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [frobenius_inner_eq_sum_conj_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [δF, entrywiseMatrixCLM_apply, of_apply, Matrix.mul_apply, Finset.mul_sum,
        mul_assoc, RCLike.star_def]
    · rw [frobenius_inner_eq_sum_conj_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hst : ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (DF i j v) = star (DF i j v) := rfl
      rw [hst]
      simp only [δF, entrywiseMatrixCLM_apply, of_apply, Matrix.mul_apply, Finset.mul_sum,
        RCLike.star_def]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
  have hsym := frobenius_inner_isHermitian_re_comm hW (F x₀) δF
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
    frobeniusInnerLeftCLM_apply, smul_eq_mul, sum_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
  rw [congrArg Complex.re hsum_eval, Complex.add_re, hsym, nsmul_eq_mul]
  ring

end EntrywiseFDeriv

end FrobeniusCalculus

/-! ### Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Skew-Hermitian `2 × 2` complex rotation generator `[[0, 1], [-1, 0]]`. -/
def unitaryRotGenFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Unfolded `Matrix.of` formula for `Matrix.unitaryRotGenFinTwo`. -/
theorem unitaryRotGenFinTwo_def :
    unitaryRotGenFinTwo = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (1 : ℂ) else if i = 1 ∧ j = 0 then -1 else 0) := rfl

/-- Entrywise evaluation of `Matrix.unitaryRotGenFinTwo`. -/
@[simp, grind =]
theorem unitaryRotGenFinTwo_apply (i j : Fin 2) :
    unitaryRotGenFinTwo i j =
      if i = 0 ∧ j = 1 then (1 : ℂ) else if i = 1 ∧ j = 0 then -1 else 0 := rfl

/-- `Matrix.unitaryRotGenFinTwo` is nonzero. -/
theorem unitaryRotGenFinTwo_ne_zero : unitaryRotGenFinTwo ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01

/-- `Matrix.unitaryRotGenFinTwo` is skew-Hermitian
(`unitaryRotGenFinTwoᴴ = -unitaryRotGenFinTwo`). -/
@[simp]
theorem unitaryRotGenFinTwo_conjTranspose : unitaryRotGenFinTwoᴴ = -unitaryRotGenFinTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

section OperatorWitnesses

open scoped Matrix Matrix.Norms.Operator

/-- Positive unitary witness: the left Dyson series of the constant skew-Hermitian generator
`unitaryRotGenFinTwo` lies in `Matrix.unitaryGroup (Fin 2) ℂ` for every `t : ℝ`. -/
theorem dysonSeriesLeft_unitaryRotGenFinTwo_mem_unitaryGroup (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ unitaryRotGenFinTwo) t ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  dysonSeriesLeft_mem_unitaryGroup continuous_const (fun _ ↦ unitaryRotGenFinTwo_conjTranspose) t

/-- Positive non-autonomous unitary witness: the left Dyson series of `s ↦ s • unitaryRotGenFinTwo`
lies in `Matrix.unitaryGroup (Fin 2) ℂ` for every `t : ℝ`. -/
theorem dysonSeriesLeft_time_smul_unitaryRotGenFinTwo_mem_unitaryGroup (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s : ℝ ↦ s • unitaryRotGenFinTwo) t ∈
      Matrix.unitaryGroup (Fin 2) ℂ :=
  dysonSeriesLeft_mem_unitaryGroup
    (M := fun s : ℝ ↦ s • unitaryRotGenFinTwo) (continuous_id.smul continuous_const)
    (fun s ↦ by
      rw [conjTranspose_smul, star_trivial, unitaryRotGenFinTwo_conjTranspose, smul_neg]) t

/-- Positive two-parameter unitary witness: the linear propagator of `unitaryRotGenFinTwo` lies
in `Matrix.unitaryGroup (Fin 2) ℂ` for all `t, s : ℝ`. -/
theorem linearPropagator_unitaryRotGenFinTwo_mem_unitaryGroup (t s : ℝ) :
    TauCeti.linearPropagator (fun _ : ℝ ↦ unitaryRotGenFinTwo) t s ∈
      Matrix.unitaryGroup (Fin 2) ℂ :=
  linearPropagator_mem_unitaryGroup continuous_const (fun _ ↦ unitaryRotGenFinTwo_conjTranspose) t s

/-- Negative non-unitary witness: the left Dyson series of `Matrix.shearFinTwo` at `t = 1`
equals `1 + shearFinTwo` and fails to lie in `Matrix.unitaryGroup (Fin 2) ℝ`. -/
theorem not_dysonSeriesLeft_shearFinTwo_mem_unitaryGroup :
    TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ shearFinTwo) 1 ∉ Matrix.unitaryGroup (Fin 2) ℝ := by
  have hval : TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ shearFinTwo) 1 = 1 + shearFinTwo := by
    simpa only [one_mul, one_smul] using dysonSeriesLeft_smul_shearFinTwo 1 1
  rw [hval, mem_unitaryGroup_iff, star_eq_conjTranspose]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp [conjTranspose_apply, shearFinTwo_apply] at h00

end OperatorWitnesses

section FrobeniusWitnesses

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

private lemma neg_unitaryRotGenFinTwo_mul_self :
    -unitaryRotGenFinTwo * unitaryRotGenFinTwo = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  rw [Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Concrete `Fin 2` backward-adjoint pullback witness: for the two-step transition sequence
`0 ↦ unitaryRotGenFinTwo`, `1 ↦ 1`, `X = 1`, and `V = unitaryRotGenFinTwo`, the Frobenius pullback
identity `⟪leftSegmentProd A 0 2 * 1, V⟫_ℂ = ⟪1, backwardAdjoint A V 2 0⟫_ℂ` holds with nonzero
value `2`. -/
theorem backwardAdjoint_finTwo_witness :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k = 0 then unitaryRotGenFinTwo else 1
    let V : Matrix (Fin 2) (Fin 2) ℂ := unitaryRotGenFinTwo
    ⟪TauCeti.leftSegmentProd A 0 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ), V⟫_ℂ =
      ⟪(1 : Matrix (Fin 2) (Fin 2) ℂ), backwardAdjoint A V 2 0⟫_ℂ ∧
    ⟪(1 : Matrix (Fin 2) (Fin 2) ℂ), backwardAdjoint A V 2 0⟫_ℂ = 2 := by
  intro A V
  have hpull := frobenius_inner_leftSegmentProd_mul_eq_backwardAdjoint A
    V (1 : Matrix (Fin 2) (Fin 2) ℂ) (by decide : 0 ≤ 2)
  refine ⟨hpull, ?_⟩
  rw [backwardAdjoint_succ A _ (by decide : 0 < 2),
    backwardAdjoint_succ A _ (by decide : 1 < 2), backwardAdjoint_self]
  simp only [A, V, ↓reduceIte, one_ne_zero, conjTranspose_one, one_mul,
    unitaryRotGenFinTwo_conjTranspose, frobenius_inner_eq_trace_conjTranspose_mul,
    trace, diag_apply, Fin.sum_univ_two]
  rw [neg_unitaryRotGenFinTwo_mul_self]
  simp only [Matrix.one_apply_eq]
  norm_num

/-- Concrete `Fin 2` running-adjoint pullback witness: for `A k = unitaryRotGenFinTwo`, `W = 1`,
`P = 1`, `X = 1`, `w _ = 1`, and horizon `p = 1`, both sides of the running-adjoint pullback
identity equal `4`. -/
theorem runningAdjoint_finTwo_witness :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ unitaryRotGenFinTwo
    let W : Matrix (Fin 2) (Fin 2) ℂ := 1
    let P : Matrix (Fin 2) (Fin 2) ℂ := 1
    let w : ℕ → ℝ := fun _ ↦ 1
    (∑ j ∈ Finset.Icc 0 1,
      (w j : ℂ) * ⟪TauCeti.leftSegmentProd A 0 j * (1 : Matrix (Fin 2) (Fin 2) ℂ),
        W * TauCeti.leftOrderedProd j A * P⟫_ℂ) =
      ⟪(1 : Matrix (Fin 2) (Fin 2) ℂ), runningAdjoint A W P w 1 0⟫_ℂ ∧
    ⟪(1 : Matrix (Fin 2) (Fin 2) ℂ), runningAdjoint A W P w 1 0⟫_ℂ = 4 := by
  intro A W P w
  have hpull := sum_smul_frobenius_inner_leftSegmentProd_eq_runningAdjoint A W P w
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (by decide : 0 ≤ 1)
  refine ⟨hpull, ?_⟩
  rw [runningAdjoint_succ A W P w (by decide : 0 < 1), runningAdjoint_self]
  simp only [A, W, P, w, Complex.ofReal_one, one_smul, one_mul, mul_one,
    TauCeti.leftOrderedProd_zero, TauCeti.leftOrderedProd_succ,
    unitaryRotGenFinTwo_conjTranspose, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_one, trace, diag_apply, Fin.sum_univ_two]
  rw [neg_unitaryRotGenFinTwo_mul_self]
  simp only [Matrix.add_apply, Matrix.one_apply_eq]
  norm_num

end FrobeniusWitnesses

end Witnesses

end Matrix

end
