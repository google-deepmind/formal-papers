/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Floquet
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Real Companion Systems, Jet Propagator Equivalence, and Monodromy Determinants

This module develops the real $n$-th order companion matrix `ODE.realCompanionMatrix`, regularity
and periodicity transfer, equivalence between the scalar $n$-th order homogeneous linear ODE
`ODE.IsScalarLinearODE n a y` and first-order companion jet systems `v' = A_a *ᵥ v`, Dyson
propagator representations, and the Liouville–Floquet monodromy determinant.

## Main declarations

* `ODE.realCompanionMatrix`, `ODE.realCompanionMatrix_def`, `ODE.realCompanionMatrix_apply`,
  `ODE.realCompanionMatrix_mulVec_apply_of_lt`, `ODE.realCompanionMatrix_mulVec_apply_of_not_lt`:
  real $n \times n$ companion matrix and rowwise matrix-vector action.
* `ODE.continuous_realCompanionMatrix`, `ODE.continuous_realCompanionMatrix_iff`,
  `ODE.periodic_realCompanionMatrix`, `ODE.periodic_realCompanionMatrix_iff`,
  `ODE.trace_realCompanionMatrix`: trace `-a (n - 1) t` and exact continuity/periodicity transfer.
* `ODE.IsScalarLinearODE`, `ODE.isScalarLinearODE_def`, `ODE.isScalarLinearODE_iff`,
  `ODE.hasDerivAt_jet_of_isScalarLinearODE`,
  `ODE.eq_iteratedDeriv_of_hasDerivAt_realCompanionMatrix`,
  `ODE.isScalarLinearODE_iff_hasDerivAt_jet`: scalar-to-jet equivalence.
* `ODE.eq_dysonSeriesLeft_jet_of_isScalarLinearODE`, `ODE.det_monodromy_realCompanionMatrix`:
  Dyson propagator representation and Liouville–Jacobi monodromy determinant.

## References

* Helen E. Read, Giada Risso, Adel Djellouli, Katia Bertoldi, Arnaud Lazarus, *Wave-number
  lock-in in buckled elastic structures: an analogue to parametric instabilities*,
  arXiv:2509.01805 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator

namespace ODE

section RealCompanion

/-- The real `n × n` companion matrix associated with the scalar `n`-th order linear differential
equation `y^{(n)}(t) + ∑ j : Fin n, a j t * y^{(j)}(t) = 0`. -/
def realCompanionMatrix (n : ℕ) (a : Fin n → ℝ → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else -a j t

/-- Unfolded `Matrix.of` formula for `ODE.realCompanionMatrix`. -/
theorem realCompanionMatrix_def (n : ℕ) (a : Fin n → ℝ → ℝ) (t : ℝ) :
    realCompanionMatrix n a t = Matrix.of fun i j ↦
      if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else -a j t := rfl

/-- Entrywise evaluation of `ODE.realCompanionMatrix`. -/
@[simp, grind =] theorem realCompanionMatrix_apply (n : ℕ) (a : Fin n → ℝ → ℝ) (t : ℝ)
    (i j : Fin n) : realCompanionMatrix n a t i j =
      if i.val + 1 < n then (if j.val = i.val + 1 then 1 else 0) else -a j t := rfl

/-- Matrix-vector product row evaluation of `ODE.realCompanionMatrix` for shift rows `i + 1 < n`. -/
theorem realCompanionMatrix_mulVec_apply_of_lt {n : ℕ} (a : Fin n → ℝ → ℝ) (t : ℝ)
    (v : Fin n → ℝ) {i : Fin n} (hi : i.val + 1 < n) :
    (realCompanionMatrix n a t *ᵥ v) i = v ⟨i.val + 1, hi⟩ := by
  simp only [Matrix.mulVec, dotProduct, realCompanionMatrix_apply, hi, ↓reduceIte]
  have heq : ∀ j : Fin n, (if j.val = i.val + 1 then (1 : ℝ) else 0) * v j =
      if j = ⟨i.val + 1, hi⟩ then v ⟨i.val + 1, hi⟩ else 0 := fun j ↦ by
    by_cases hj : j = ⟨i.val + 1, hi⟩
    · subst hj; simp
    · simp [hj, show j.val ≠ i.val + 1 from fun h ↦ hj (Fin.ext h)]
  simp_rw [heq]; simp

/-- Matrix-vector product evaluation on the bottom row `¬ (i + 1 < n)` of
`ODE.realCompanionMatrix`. -/
theorem realCompanionMatrix_mulVec_apply_of_not_lt {n : ℕ} (a : Fin n → ℝ → ℝ) (t : ℝ)
    (v : Fin n → ℝ) {i : Fin n} (hi : ¬ i.val + 1 < n) :
    (realCompanionMatrix n a t *ᵥ v) i = -∑ j : Fin n, a j t * v j := by
  simp [Matrix.mulVec, dotProduct, hi, Finset.sum_neg_distrib]

/-- Continuity of all coefficient functions `a j` implies continuity of
`ODE.realCompanionMatrix n a`. -/
theorem continuous_realCompanionMatrix {n : ℕ} {a : Fin n → ℝ → ℝ}
    (ha : ∀ j, Continuous (a j)) : Continuous (realCompanionMatrix n a) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hi : i.val + 1 < n
  · simp only [realCompanionMatrix_apply, hi, ↓reduceIte]; exact continuous_const
  · simp only [realCompanionMatrix_apply, hi, ↓reduceIte]; exact (ha j).neg

/-- Continuity of `ODE.realCompanionMatrix n a` is equivalent to continuity of all coefficients
`a j`. -/
theorem continuous_realCompanionMatrix_iff {n : ℕ} {a : Fin n → ℝ → ℝ} :
    Continuous (realCompanionMatrix n a) ↔ ∀ j, Continuous (a j) := by
  refine ⟨fun h j ↦ ?_, continuous_realCompanionMatrix⟩
  have hnot : ¬ (⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩ : Fin n).val + 1 < n := by dsimp; omega
  have hcont : Continuous
      (fun t ↦ -realCompanionMatrix n a t ⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩ j) :=
    (((continuous_apply j).comp
      (continuous_apply ⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩)).comp h).neg
  exact hcont.congr fun t ↦ by simp [realCompanionMatrix_apply, hnot]

/-- Simultaneous `T`-periodicity of all coefficient functions `a j` transfers to
`ODE.realCompanionMatrix n a`. -/
theorem periodic_realCompanionMatrix {n : ℕ} {a : Fin n → ℝ → ℝ} {T : ℝ}
    (hper : ∀ j, Function.Periodic (a j) T) : Function.Periodic (realCompanionMatrix n a) T :=
  fun t ↦ by ext i j; by_cases hi : i.val + 1 < n <;> simp [hi, hper j t]

/-- `T`-periodicity of `ODE.realCompanionMatrix n a` is equivalent to `T`-periodicity of all
coefficients `a j`. -/
theorem periodic_realCompanionMatrix_iff {n : ℕ} {a : Fin n → ℝ → ℝ} {T : ℝ} :
    Function.Periodic (realCompanionMatrix n a) T ↔ ∀ j, Function.Periodic (a j) T := by
  refine ⟨fun h j t ↦ ?_, periodic_realCompanionMatrix⟩
  have hnot : ¬ (⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩ : Fin n).val + 1 < n := by dsimp; omega
  have heq := congrArg
    (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M ⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩ j) (h t)
  simpa [realCompanionMatrix_apply, hnot] using heq

/-- When `1 ≤ n`, the trace of `ODE.realCompanionMatrix n a t` equals `-a (n - 1) t`. -/
@[simp, grind =] theorem trace_realCompanionMatrix {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ → ℝ)
    (t : ℝ) : (realCompanionMatrix n a t).trace = -a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ t := by
  rw [Matrix.trace]
  have hterm : ∀ i : Fin n, (realCompanionMatrix n a t).diag i =
      if i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ then
        -a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ t else 0 := fun i ↦ by
    simp only [Matrix.diag, realCompanionMatrix_apply]
    by_cases hi : i.val + 1 < n
    · have hne : i ≠ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hi, hne]
    · have hi_lt : i.val < n := i.isLt
      have heq : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (show i.val = n - 1 by omega)
      subst heq; simp [hi]
  simp_rw [hterm]; simp

/-- `IsScalarLinearODE n a y` asserts that `y : ℝ → ℝ` is `Cⁿ` on `ℝ` and solves the homogeneous
`n`-th order scalar linear ODE `y^{(n)}(t) + ∑ j : Fin n, a j t * y^{(j)}(t) = 0`. -/
def IsScalarLinearODE (n : ℕ) (a : Fin n → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ContDiff ℝ n y ∧ ∀ t : ℝ, iteratedDeriv n y t + ∑ j : Fin n, a j t * iteratedDeriv j.val y t = 0

/-- Unfolded conjunction defining `ODE.IsScalarLinearODE`. -/
theorem isScalarLinearODE_def (n : ℕ) (a : Fin n → ℝ → ℝ) (y : ℝ → ℝ) :
    IsScalarLinearODE n a y = (ContDiff ℝ n y ∧
      ∀ t : ℝ, iteratedDeriv n y t + ∑ j : Fin n, a j t * iteratedDeriv j.val y t = 0) := rfl

/-- Characterization of `ODE.IsScalarLinearODE`. -/
@[grind =] theorem isScalarLinearODE_iff (n : ℕ) (a : Fin n → ℝ → ℝ) (y : ℝ → ℝ) :
    IsScalarLinearODE n a y ↔ ContDiff ℝ n y ∧
      ∀ t : ℝ, iteratedDeriv n y t + ∑ j : Fin n, a j t * iteratedDeriv j.val y t = 0 := Iff.rfl

/-- Any solution `y` of `ODE.IsScalarLinearODE n a` induces a `Fin n`-jet trajectory solving
`x'(t) = realCompanionMatrix n a t *ᵥ x(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_jet_of_isScalarLinearODE {n : ℕ} {a : Fin n → ℝ → ℝ} {y : ℝ → ℝ}
    (hy : IsScalarLinearODE n a y) (t : ℝ) :
    HasDerivAt (fun s (j : Fin n) ↦ iteratedDeriv j.val y s)
      (realCompanionMatrix n a t *ᵥ (fun j : Fin n ↦ iteratedDeriv j.val y t)) t := by
  rw [hasDerivAt_pi]; intro j
  have hd : HasDerivAt (iteratedDeriv j.val y) (iteratedDeriv (j.val + 1) y t) t := by
    rw [iteratedDeriv_succ]
    exact (hy.1.differentiable_iteratedDeriv j.val (by exact_mod_cast j.isLt) t).hasDerivAt
  by_cases hj : j.val + 1 < n
  · rwa [realCompanionMatrix_mulVec_apply_of_lt a t _ hj]
  · have hjn : j.val + 1 = n := by omega
    rw [realCompanionMatrix_mulVec_apply_of_not_lt a t _ hj]
    exact hd.congr_deriv (by rw [hjn]; linarith [hy.2 t])

/-- Every solution `v : ℝ → Fin n → ℝ` of `v'(t) = realCompanionMatrix n a t *ᵥ v(t)` recovers
the iterated derivatives of its zeroth component `y t = v t ⟨0, hn⟩`. -/
theorem eq_iteratedDeriv_of_hasDerivAt_realCompanionMatrix {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ → ℝ} {v : ℝ → Fin n → ℝ}
    (hv : ∀ t, HasDerivAt v (realCompanionMatrix n a t *ᵥ v t) t) (k : ℕ) (hk : k < n) :
    (fun t ↦ v t ⟨k, hk⟩) = iteratedDeriv k (fun u ↦ v u ⟨0, hn⟩) := by
  induction k with
  | zero => ext t; simp [iteratedDeriv_zero]
  | succ k ih =>
    have hk0 : k < n := Nat.lt_of_succ_lt hk
    ext t
    have hdk : HasDerivAt (fun u ↦ v u ⟨k, hk0⟩) (v t ⟨k + 1, hk⟩) t := by
      have hcomp := (hasDerivAt_pi.mp (hv t)) ⟨k, hk0⟩
      rwa [realCompanionMatrix_mulVec_apply_of_lt a t (v t) hk] at hcomp
    rw [ih hk0] at hdk; rw [iteratedDeriv_succ, hdk.deriv]

/-- **Companion-system equivalence for `n`-th order scalar linear ODEs.** For `1 ≤ n` and
continuous coefficients `a`, `y` solves `ODE.IsScalarLinearODE n a y` if and only if `y` is the
zeroth coordinate of a global vector solution `v` of `v'(t) = realCompanionMatrix n a t *ᵥ v(t)`. -/
theorem isScalarLinearODE_iff_hasDerivAt_jet {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ → ℝ}
    (ha : ∀ j, Continuous (a j)) (y : ℝ → ℝ) :
    IsScalarLinearODE n a y ↔
      ∃ v : ℝ → Fin n → ℝ,
        (∀ t, v t ⟨0, hn⟩ = y t) ∧
          ∀ t, HasDerivAt v (realCompanionMatrix n a t *ᵥ v t) t := by
  constructor
  · exact fun hy ↦ ⟨fun t j ↦ iteratedDeriv j.val y t, fun _ ↦ by simp [iteratedDeriv_zero],
      hasDerivAt_jet_of_isScalarLinearODE hy⟩
  · rintro ⟨v, hv0, hv⟩
    have hy_eq : (fun u ↦ v u ⟨0, hn⟩) = y := funext hv0
    have hjet : ∀ (k : ℕ) (hk : k < n), (fun t ↦ v t ⟨k, hk⟩) = iteratedDeriv k y := fun k hk ↦ by
      rw [← hy_eq]; exact eq_iteratedDeriv_of_hasDerivAt_realCompanionMatrix hn hv k hk
    have hdiff_lt : ∀ m : ℕ, m < n → Differentiable ℝ (iteratedDeriv m y) := fun m hm t ↦ by
      rw [← hjet m hm]; exact ((hasDerivAt_pi.mp (hv t)) ⟨m, hm⟩).differentiableAt
    have htop : ∀ t : ℝ,
        iteratedDeriv n y t + ∑ j : Fin n, a j t * iteratedDeriv j.val y t = 0 := by
      intro t
      have hnm1 : n - 1 < n := Nat.sub_lt hn zero_lt_one
      have hnot : ¬ (⟨n - 1, hnm1⟩ : Fin n).val + 1 < n := by dsimp; omega
      have hdt : HasDerivAt (fun u ↦ v u ⟨n - 1, hnm1⟩) (-∑ j : Fin n, a j t * v t j) t := by
        have hcomp := (hasDerivAt_pi.mp (hv t)) ⟨n - 1, hnm1⟩
        rwa [realCompanionMatrix_mulVec_apply_of_not_lt a t (v t) hnot] at hcomp
      rw [hjet (n - 1) hnm1] at hdt
      have hderiv_succ : iteratedDeriv n y t = deriv (iteratedDeriv (n - 1) y) t := by
        have hn_eq : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn_eq, iteratedDeriv_succ]
      have hderiv_n : iteratedDeriv n y t = -∑ j : Fin n, a j t * iteratedDeriv j.val y t := by
        rw [hderiv_succ, hdt.deriv]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show v t j =
              iteratedDeriv j.val y t from by simpa using congrFun (hjet j.val j.isLt) t]
      linarith
    have hcont_n : Continuous (iteratedDeriv n y) := by
      rw [show iteratedDeriv n y = fun t ↦ -∑ j : Fin n, a j t * iteratedDeriv j.val y t from
        funext fun t ↦ by linarith [htop t]]
      have hterm : ∀ j : Fin n, Continuous (fun t ↦ a j t * iteratedDeriv j.val y t) :=
        fun j ↦ (ha j).mul (hdiff_lt j.val j.isLt).continuous
      have hsum : Continuous (fun t ↦ ∑ j : Fin n, a j t * iteratedDeriv j.val y t) := by fun_prop
      exact hsum.neg
    refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨fun m hm ↦ ?_, hdiff_lt⟩, htop⟩
    rcases eq_or_lt_of_le hm with rfl | hmlt
    · exact hcont_n
    · exact (hdiff_lt m hmlt).continuous

/-- **Dyson propagator formula for `n`-th order scalar linear ODEs.** For continuous coefficients
`a` and any `y` satisfying `ODE.IsScalarLinearODE n a y`, the jet vector of `y` at `t` equals
`TauCeti.dysonSeriesLeft (realCompanionMatrix n a) t` applied to the initial jet at `0`. -/
theorem eq_dysonSeriesLeft_jet_of_isScalarLinearODE {n : ℕ} {a : Fin n → ℝ → ℝ}
    (ha : ∀ j, Continuous (a j)) {y : ℝ → ℝ} (hy : IsScalarLinearODE n a y) (t : ℝ) :
    (fun j : Fin n ↦ iteratedDeriv j.val y t) =
      TauCeti.dysonSeriesLeft (realCompanionMatrix n a) t *ᵥ
        (fun j : Fin n ↦ iteratedDeriv j.val y 0) :=
  TauCeti.eq_dysonSeriesLeft_mulVec (continuous_realCompanionMatrix ha)
    (hasDerivAt_jet_of_isScalarLinearODE hy) t

/-- **Liouville–Floquet monodromy determinant for scalar `n`-th order periodic linear ODEs.** -/
theorem det_monodromy_realCompanionMatrix {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ → ℝ}
    (ha : ∀ j, Continuous (a j)) {T : ℝ} (hper : ∀ j, Function.Periodic (a j) T) (t₀ : ℝ) :
    (TauCeti.monodromyOp (realCompanionMatrix n a) T t₀).det =
      Real.exp (-∫ t in (0 : ℝ)..T, a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ t) := by
  rw [TauCeti.det_monodromyOp_eq_exp_integral_trace (continuous_realCompanionMatrix ha)
    (periodic_realCompanionMatrix hper) t₀]
  simp_rw [trace_realCompanionMatrix hn a, intervalIntegral.integral_neg]

end RealCompanion

end ODE
