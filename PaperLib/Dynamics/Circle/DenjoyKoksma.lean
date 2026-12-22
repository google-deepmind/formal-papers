/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Circle.OstrowskiBirkhoff
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Centered Periodic Birkhoff Sums and Classical Denjoy–Koksma Inequality

This module develops the centered periodic circle-rotation Birkhoff sum
`Dynamics.periodicBirkhoffSum` and the classical Denjoy–Koksma inequality at continuant
denominators `Dynamics.convDen α k` for observables valued in real Banach spaces (and `ℝ`),
together with circle vs. half-open total-variation bridges, Ostrowski-numeration telescoping
bounds, a `ContDiff ℝ 1` bounded-variation criterion, and sawtooth/step-indicator sharpness and
endpoint-jump witnesses. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Dynamics.periodicBirkhoffSum`: centered circle-rotation Birkhoff sum
  `S_N(f, α, q) = (∑ n ∈ Icc 1 N, f (n * α + q)) - N • ∫ x in Ico 0 1, f x` for
  vector-valued observables `f : ℝ → E`, with cocycle additivity, integer phase/rotation
  invariance, translation, linearity, congruence, and sawtooth specialization to
  `Dynamics.fractCenteredBirkhoffSum`.
- `Dynamics.eVariationOn_shift_Icc_of_periodic`,
  `Dynamics.intervalIntegral_shift_of_periodic`,
  `Dynamics.eVariationOn_Icc_le_two_mul_Ico_of_periodic`,
  `Dynamics.boundedVariationOn_Icc_iff_Ico_of_periodic`,
  `Dynamics.toReal_eVariationOn_Icc_le_two_mul_Ico_of_periodic`,
  `Dynamics.eVariationOn_Icc_eq_Ico_of_periodic_of_tendsto`: shift invariance of circle total
  variation `eVariationOn f (Icc 0 1)` and interval integrals under `1`-periodicity, and exact
  bridges to half-open variation on `Ico 0 1`.
- `Dynamics.norm_periodicBirkhoffSum_convDen_le`, `Dynamics.abs_periodicBirkhoffSum_convDen_le`,
  `Dynamics.norm_periodicBirkhoffSum_convDen_zero_le_Ico`,
  `Dynamics.abs_periodicBirkhoffSum_convDen_zero_le_Ico`,
  `Dynamics.norm_periodicBirkhoffSum_convDen_le_Ico_of_tendsto`,
  `Dynamics.abs_periodicBirkhoffSum_convDen_le_Ico_of_tendsto`,
  `Dynamics.norm_periodicBirkhoffSum_convDen_le_two_mul_Ico`,
  `Dynamics.abs_periodicBirkhoffSum_convDen_le_two_mul_Ico`,
  `Dynamics.norm_periodicBirkhoffSum_le_mul_sum_ostrowskiDigit`,
  `Dynamics.abs_periodicBirkhoffSum_le_mul_sum_ostrowskiDigit`,
  `Dynamics.norm_periodicBirkhoffSum_le_mul_sum_cfPartQuotNat`,
  `Dynamics.abs_periodicBirkhoffSum_le_mul_sum_cfPartQuotNat`,
  `Dynamics.norm_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_ostrowskiDigit`,
  `Dynamics.abs_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_ostrowskiDigit`,
  `Dynamics.norm_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_cfPartQuotNat`,
  `Dynamics.abs_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_cfPartQuotNat`: Banach-space and
  real-valued Denjoy–Koksma inequalities at `convDen α k` and Ostrowski telescoping bounds.
- `Dynamics.lipschitzOnWith_of_continuous_deriv`, `Dynamics.boundedVariationOn_Icc_of_contDiff`:
  `C^1` Lipschitz and bounded-variation criteria on compact intervals.
- `Dynamics.eVariationOn_sawtooth_Ico`, `Dynamics.abs_periodicBirkhoffSum_sawtooth_one_neg_sub`,
  `Dynamics.eVariationOn_step_half_Ico`, `Dynamics.abs_periodicBirkhoffSum_step_half_sqrt_two`,
  `Dynamics.not_forall_abs_periodicBirkhoffSum_convDen_le_Ico`: sawtooth and step-indicator
  witnesses and the endpoint-jump counterexample. Specifically, for a `1`-periodic observable
  `f : ℝ → E`, the constant-`1` Denjoy–Koksma bound `‖S_{q_k(α)}(f, α, q)‖ ≤ Var(f)` holds for
  arbitrary initial phase `q ∈ ℝ` with respect to circle total variation
  `Var_{[0, 1]}(f) = (eVariationOn f (Set.Icc 0 1)).toReal`
  (`Dynamics.norm_periodicBirkhoffSum_convDen_le`), as well as at `q = 0`
  (`Dynamics.norm_periodicBirkhoffSum_convDen_zero_le_Ico`) or when `f(1⁻) = f(0)`
  (`Dynamics.norm_periodicBirkhoffSum_convDen_le_Ico_of_tendsto`) against half-open variation
  `Var_{[0, 1)}(f) = (eVariationOn f (Set.Ico 0 1)).toReal`. Because omitting `1` drops the
  wraparound jump `‖f(0) - f(1⁻)‖`, for arbitrary phase `q ∈ ℝ` against `Var_{[0, 1)}(f)` the
  sharp constant is `2` (`Dynamics.norm_periodicBirkhoffSum_convDen_le_two_mul_Ico`), witnessed by
  `f(x) = 1_{[0, 29/50)}({x})` at `α = √2, k = 1, q = 17 / 100` where `Var_{[0, 1)}(f) = 1` and
  `|S_{q_1(√2)}(f, √2, 17 / 100)| = 29 / 25 > 1`
  (`Dynamics.not_forall_abs_periodicBirkhoffSum_convDen_le_Ico`).

## References

- M.-R. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des
  rotations*, Publ. Math. Inst. Hautes Études Sci. **49** (1979), 5–233,
  doi:10.1007/bf02684798.
- A. Iwanik, M. Lemańczyk, and D. Rudolph, *Absolutely continuous cocycles over irrational
  rotations*, Israel J. Math. **83** (1993), 73–95, doi:10.1007/bf02764637.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications **54**, Cambridge University Press, 1995,
  ISBN 0-521-34187-6, doi:10.1017/cbo9780511809187, Section 12.1.
- W. de Melo and S. van Strien, *One-Dimensional Dynamics*, Springer-Verlag, Berlin, 1993,
  ISBN 978-3-642-78043-1, doi:10.1007/978-3-642-78043-1.
* Lorenz Frühwirth, Manuel Hauke, *On the metric upper density of Birkhoff sums for irrational
  rotations*, arXiv:2303.15992 (2023) (source licensed under CC BY 4.0).
## Tags

circle rotation, Birkhoff sum, Denjoy-Koksma inequality, bounded variation, Ostrowski numeration
-/

public section

open Finset Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Dynamics

open PaperLib.Dynamics

/-! ### Centered Periodic Circle-Rotation Birkhoff Sums -/

section PeriodicBirkhoffSum

/-- Centered circle-rotation Birkhoff sum
`S_N(f, α, q) = (∑ n ∈ Icc 1 N, f (n * α + q)) - N • ∫ x in Ico 0 1, f x`. -/
@[expose]
noncomputable def periodicBirkhoffSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (α q : ℝ) (N : ℕ) : E :=
  (∑ n ∈ Finset.Icc 1 N, f ((n : ℝ) * α + q)) - (N : ℝ) • ∫ x in Set.Ico (0 : ℝ) 1, f x

/-- Definitional formula for `Dynamics.periodicBirkhoffSum`. -/
theorem periodicBirkhoffSum_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum f α q N =
      (∑ n ∈ Finset.Icc 1 N, f ((n : ℝ) * α + q)) -
        (N : ℝ) • ∫ x in Set.Ico (0 : ℝ) 1, f x := rfl

/-- At horizon `N = 0`, `periodicBirkhoffSum f α q 0 = 0`. -/
@[simp, grind =]
theorem periodicBirkhoffSum_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (α q : ℝ) :
    periodicBirkhoffSum f α q 0 = 0 := by simp [periodicBirkhoffSum_def]

/-- One-step recurrence for `periodicBirkhoffSum f α q (N + 1)`. -/
theorem periodicBirkhoffSum_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum f α q (N + 1) =
      periodicBirkhoffSum f α q N +
        (f (((N + 1 : ℕ) : ℝ) * α + q) - ∫ x in Set.Ico (0 : ℝ) 1, f x) := by
  rw [periodicBirkhoffSum_def, periodicBirkhoffSum_def,
    Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]
  push_cast
  rw [add_smul, one_smul]
  abel

/-- At horizon `N = 1`, `periodicBirkhoffSum f α q 1 = f (α + q) - ∫ x in Ico 0 1, f x`. -/
@[simp, grind =]
theorem periodicBirkhoffSum_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (α q : ℝ) :
    periodicBirkhoffSum f α q 1 = f (α + q) - ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  simp [periodicBirkhoffSum_succ]

/-- Bridge to Mathlib's `birkhoffSum`: `periodicBirkhoffSum f α q N` is the centered `N`-step
Birkhoff sum of `f` along `x ↦ x + α` starting from `α + q`. -/
theorem periodicBirkhoffSum_eq_birkhoffSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum f α q N =
      birkhoffSum (· + α) f N (α + q) - (N : ℝ) • ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [periodicBirkhoffSum_succ, ih, birkhoffSum_succ, Pi.add_apply, Function.comp_apply]
    have hiter : ∀ k : ℕ, (· + α)^[k] (α + q) = ((k + 1 : ℕ) : ℝ) * α + q := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk => rw [Function.iterate_succ_apply', ihk]; push_cast; ring
    rw [hiter N]
    push_cast
    rw [add_smul, one_smul]
    abel

/-- Cocycle additivity `S_{M + N}(f, α, q) = S_M(f, α, q) + S_N(f, α, q + M * α)`. -/
theorem periodicBirkhoffSum_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (α q : ℝ) (M N : ℕ) :
    periodicBirkhoffSum f α q (M + N) =
      periodicBirkhoffSum f α q M + periodicBirkhoffSum f α (q + (M : ℝ) * α) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← Nat.add_assoc, periodicBirkhoffSum_succ, ih, periodicBirkhoffSum_succ]
    have harg : ((M + N + 1 : ℕ) : ℝ) * α + q = ((N + 1 : ℕ) : ℝ) * α + (q + (M : ℝ) * α) := by
      push_cast; ring
    rw [harg, add_assoc]

/-- Integer phase invariance `S_N(f, α, q + m) = S_N(f, α, q)` for `1`-periodic `f` and `m : ℤ`. -/
theorem periodicBirkhoffSum_add_int_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (α q : ℝ) (m : ℤ) (N : ℕ) :
    periodicBirkhoffSum f α (q + (m : ℝ)) N = periodicBirkhoffSum f α q N := by
  simp only [periodicBirkhoffSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← add_assoc]
  simpa using hf.int_mul m ((n : ℝ) * α + q)

/-- Unit phase invariance `S_N(f, α, q + 1) = S_N(f, α, q)` for `1`-periodic `f`. -/
theorem periodicBirkhoffSum_add_one_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum f α (q + 1) N = periodicBirkhoffSum f α q N := by
  simpa using periodicBirkhoffSum_add_int_phase hf α q 1 N

/-- Integer rotation invariance `S_N(f, α + m, q) = S_N(f, α, q)` for `1`-periodic `f` and
`m : ℤ`. -/
theorem periodicBirkhoffSum_add_int_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (α q : ℝ) (m : ℤ) (N : ℕ) :
    periodicBirkhoffSum f (α + (m : ℝ)) q N = periodicBirkhoffSum f α q N := by
  simp only [periodicBirkhoffSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hshift : (n : ℝ) * (α + (m : ℝ)) + q = ((n : ℝ) * α + q) + ((n * m : ℤ) : ℝ) * 1 := by
    push_cast; ring
  rw [hshift]
  exact hf.int_mul (n * m) ((n : ℝ) * α + q)

/-- Unit rotation invariance `S_N(f, α + 1, q) = S_N(f, α, q)` for `1`-periodic `f`. -/
theorem periodicBirkhoffSum_add_one_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum f (α + 1) q N = periodicBirkhoffSum f α q N := by
  simpa using periodicBirkhoffSum_add_int_rot hf α q 1 N

/-- Fractional-part phase reduction `S_N(f, α, Int.fract q) = S_N(f, α, q)` for `1`-periodic `f`.
-/
theorem periodicBirkhoffSum_fract_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum f α (Int.fract q) N = periodicBirkhoffSum f α q N := by
  have h := periodicBirkhoffSum_add_int_phase hf α q (-⌊q⌋) N
  rwa [Int.cast_neg, ← sub_eq_add_neg, ← Int.fract] at h

/-- Fractional-part rotation reduction `S_N(f, Int.fract α, q) = S_N(f, α, q)` for `1`-periodic
`f`. -/
theorem periodicBirkhoffSum_fract_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum f (Int.fract α) q N = periodicBirkhoffSum f α q N := by
  have h := periodicBirkhoffSum_add_int_rot hf α q (-⌊α⌋) N
  rwa [Int.cast_neg, ← sub_eq_add_neg, ← Int.fract] at h

private lemma setIntegral_Ico_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ico a b, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]

/-- The interval integral over `[0, 1]` of a `1`-periodic function into a normed real vector
space is invariant under arbitrary real translations. -/
theorem intervalIntegral_shift_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hper : Function.Periodic f 1) (x : ℝ) :
    ∫ t in (0 : ℝ)..1, f (x + t) = ∫ t in (0 : ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  simpa only [zero_add] using hper.intervalIntegral_add_eq x 0

/-- Observable translation `S_N(x ↦ f (x + y), α, q) = S_N(f, α, q + y)` for `1`-periodic `f`. -/
theorem periodicBirkhoffSum_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (y α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ f (x + y)) α q N = periodicBirkhoffSum f α (q + y) N := by
  simp only [periodicBirkhoffSum_def]
  have hsum : (∑ n ∈ Finset.Icc 1 N, f (((n : ℝ) * α + q) + y)) =
      ∑ n ∈ Finset.Icc 1 N, f ((n : ℝ) * α + (q + y)) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [add_assoc]
  have hint : ∫ x in Set.Ico (0 : ℝ) 1, f (x + y) = ∫ x in Set.Ico (0 : ℝ) 1, f x := by
    rw [setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one,
      setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one]
    simpa only [add_comm y] using intervalIntegral_shift_of_periodic hf y
  rw [hsum, hint]

/-- Additivity of `periodicBirkhoffSum` in the observable under `IntegrableOn` on `[0, 1)`. -/
theorem periodicBirkhoffSum_add_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1))
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1)) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ f x + g x) α q N =
      periodicBirkhoffSum f α q N + periodicBirkhoffSum g α q N := by
  simp only [periodicBirkhoffSum_def, Finset.sum_add_distrib]
  rw [MeasureTheory.integral_add hf hg, smul_add]
  abel

/-- Negation of `periodicBirkhoffSum` in the observable. -/
@[simp]
theorem periodicBirkhoffSum_neg_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ -f x) α q N = -periodicBirkhoffSum f α q N := by
  simp only [periodicBirkhoffSum_def, Finset.sum_neg_distrib, MeasureTheory.integral_neg,
    smul_neg]
  abel

/-- Subtraction of `periodicBirkhoffSum` in the observable under `IntegrableOn` on `[0, 1)`. -/
theorem periodicBirkhoffSum_sub_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : IntegrableOn f (Set.Ico (0 : ℝ) 1))
    (hg : IntegrableOn g (Set.Ico (0 : ℝ) 1)) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ f x - g x) α q N =
      periodicBirkhoffSum f α q N - periodicBirkhoffSum g α q N := by
  have h := periodicBirkhoffSum_add_fun hf hg.neg α q N
  have hneg : periodicBirkhoffSum (fun x ↦ -g x) α q N = -periodicBirkhoffSum g α q N :=
    periodicBirkhoffSum_neg_fun g α q N
  simp only [sub_eq_add_neg]
  change periodicBirkhoffSum (fun x ↦ f x + (-g) x) α q N =
    periodicBirkhoffSum f α q N + -periodicBirkhoffSum g α q N
  rw [h]
  exact congrArg (periodicBirkhoffSum f α q N + ·) hneg

/-- Scalar multiplication of `periodicBirkhoffSum` in a normed vector space observable. -/
theorem periodicBirkhoffSum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ → E) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ c • f x) α q N = c • periodicBirkhoffSum f α q N := by
  simp only [periodicBirkhoffSum_def, ← Finset.smul_sum, MeasureTheory.integral_smul,
    smul_sub, smul_comm (N : ℝ) c]

/-- Scalar multiplication of `periodicBirkhoffSum` in a real-valued observable. -/
theorem periodicBirkhoffSum_smul_fun (c : ℝ) (f : ℝ → ℝ) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ c * f x) α q N = c * periodicBirkhoffSum f α q N :=
  periodicBirkhoffSum_smul c f α q N

/-- Constant observables have vanishing centered Birkhoff sums. -/
@[simp]
theorem periodicBirkhoffSum_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) (α q : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun _ ↦ c) α q N = 0 := by
  rw [periodicBirkhoffSum_def, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    MeasureTheory.setIntegral_const, Real.volume_real_Ico, sub_zero, max_eq_left zero_le_one,
    one_smul, Nat.cast_smul_eq_nsmul, sub_self]

/-- Congruence of `periodicBirkhoffSum` when two observables agree along the finite orbit and have
equal integrals over `[0, 1)`. -/
theorem periodicBirkhoffSum_congr_orbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {α q : ℝ} {N : ℕ}
    (horb : ∀ n ∈ Finset.Icc 1 N, f ((n : ℝ) * α + q) = g ((n : ℝ) * α + q))
    (hint : ∫ x in Set.Ico (0 : ℝ) 1, f x = ∫ x in Set.Ico (0 : ℝ) 1, g x) :
    periodicBirkhoffSum f α q N = periodicBirkhoffSum g α q N := by
  rw [periodicBirkhoffSum_def, periodicBirkhoffSum_def, Finset.sum_congr rfl horb, hint]

/-- Specialization to the centered sawtooth `x ↦ Int.fract x - 1 / 2` at phase `q = 0`, recovering
`Dynamics.fractCenteredBirkhoffSum`. -/
theorem periodicBirkhoffSum_sawtooth_zero (α : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ Int.fract x - 1 / 2) α 0 N = fractCenteredBirkhoffSum α N := by
  rw [periodicBirkhoffSum_def, fractCenteredBirkhoffSum_def, smul_eq_mul]
  have hsum : (∑ n ∈ Finset.Icc 1 N, (Int.fract ((n : ℝ) * α + 0) - 1 / 2)) =
      ∑ n ∈ Finset.Icc 1 N, (Int.fract ((n : ℝ) * α) - 1 / 2) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [add_zero]
  have heq : Set.EqOn (fun x : ℝ ↦ Int.fract x - 1 / 2) (fun x : ℝ ↦ x - 1 / 2)
      (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by dsimp only; rw [Int.fract_eq_self.mpr hx]
  have hint : ∫ x in Set.Ico (0 : ℝ) 1, (Int.fract x - 1 / 2) = 0 := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq,
      setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t / 2) (x - 1 / 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * x / 2) x := by
        simpa using (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      convert h1.sub h2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num
  rw [hsum, hint, mul_zero, sub_zero]

end PeriodicBirkhoffSum

/-! ### Classical Denjoy–Koksma Inequality and Ostrowski Telescoping Bounds -/

section DenjoyKoksma

private lemma eVariationOn_Icc_add_right {E : Type*} [PseudoEMetricSpace E] (f : ℝ → E)
    (a b c : ℝ) :
    eVariationOn f (Set.Icc (a + c) (b + c)) =
      eVariationOn (fun x ↦ f (x + c)) (Set.Icc a b) := by
  let φ : ℝ → ℝ := fun x ↦ x + c
  have hmono : MonotoneOn φ (Set.Icc a b) := fun _ _ _ _ h ↦ by dsimp only [φ]; linarith
  have himg : φ '' Set.Icc a b = Set.Icc (a + c) (b + c) := by
    ext y; simp only [φ, Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hy ↦ ⟨y - c, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn f φ hmono]; rfl

/-- The total variation on `[0, 1]` of a `1`-periodic function into any pseudo-extended-metric
space is invariant under arbitrary real translations. -/
theorem eVariationOn_shift_Icc_of_periodic {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E}
    (hper : Function.Periodic f 1) (x : ℝ) :
    eVariationOn (fun t ↦ f (x + t)) (Set.Icc 0 1) = eVariationOn f (Set.Icc 0 1) := by
  have hfun : (fun t ↦ f (x + t)) = fun t ↦ f (t + x) := funext fun t ↦ by rw [add_comm]
  rw [hfun, ← eVariationOn_Icc_add_right, zero_add, add_comm 1 x]
  exact hper.eVariationOn_Icc_add x

/-- For a `1`-periodic function `f : ℝ → E`, the circle total variation on `[0, 1]` is at most
twice the half-open total variation on `[0, 1)`. -/
theorem eVariationOn_Icc_le_two_mul_Ico_of_periodic {E : Type*} [PseudoEMetricSpace E]
    {f : ℝ → E} (hf : Function.Periodic f 1) :
    eVariationOn f (Set.Icc (0 : ℝ) 1) ≤ 2 * eVariationOn f (Set.Ico (0 : ℝ) 1) := by
  rw [eVariationOn.eVariationOn_eq_strictMonoOn]
  refine iSup_le ?_; rintro ⟨n, u, hu_mono, hu_mem⟩
  rcases (hu_mem n (Set.mem_Iic.mpr le_rfl)).2.lt_or_eq with hun_lt | hun_eq
  · have hmem : ∀ i ≤ n, u i ∈ Set.Ico (0 : ℝ) 1 := fun i hi ↦
      ⟨(hu_mem i (Set.mem_Iic.mpr hi)).1,
        (hu_mono.monotoneOn (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr le_rfl) hi).trans_lt hun_lt⟩
    exact (eVariationOn.sum_le_of_monotoneOn_Iic hu_mono.monotoneOn hmem).trans
      (by rw [two_mul]; exact le_self_add)
  · cases n with
    | zero => simp
    | succ m =>
      have hum_lt : u m < 1 :=
        hun_eq ▸ hu_mono (Set.mem_Iic.mpr (Nat.le_succ m)) (Set.mem_Iic.mpr le_rfl)
          (Nat.lt_succ_self m)
      have hmem : ∀ i ≤ m, u i ∈ Set.Ico (0 : ℝ) 1 := fun i hi ↦
        ⟨(hu_mem i (Set.mem_Iic.mpr (hi.trans (Nat.le_succ m)))).1,
          (hu_mono.monotoneOn (Set.mem_Iic.mpr (hi.trans (Nat.le_succ m)))
            (Set.mem_Iic.mpr (Nat.le_succ m)) hi).trans_lt hum_lt⟩
      change (∑ i ∈ Finset.range (m + 1), edist (f (u (i + 1))) (f (u i))) ≤
        2 * eVariationOn f (Set.Ico (0 : ℝ) 1)
      rw [Finset.sum_range_succ, hun_eq, show f 1 = f 0 by simpa using hf 0, two_mul]
      exact add_le_add (eVariationOn.sum_le_of_monotoneOn_Iic
          (hu_mono.monotoneOn.mono (Set.Iic_subset_Iic.mpr (Nat.le_succ m))) hmem)
        (eVariationOn.edist_le f ⟨le_rfl, zero_lt_one⟩ (hmem m le_rfl))

/-- For a `1`-periodic function `f : ℝ → E`, `BoundedVariationOn f (Icc 0 1)` holds if and only
if `BoundedVariationOn f (Ico 0 1)` holds. -/
theorem boundedVariationOn_Icc_iff_Ico_of_periodic {E : Type*} [PseudoEMetricSpace E]
    {f : ℝ → E} (hf : Function.Periodic f 1) :
    BoundedVariationOn f (Set.Icc (0 : ℝ) 1) ↔ BoundedVariationOn f (Set.Ico (0 : ℝ) 1) :=
  ⟨fun h ↦ h.mono Set.Ico_subset_Icc_self, fun h ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) h)
      (eVariationOn_Icc_le_two_mul_Ico_of_periodic hf)⟩

/-- Real-valued total variation comparison `Var_{[0, 1]}(f) ≤ 2 * Var_{[0, 1)}(f)` for `1`-periodic
`f`. -/
theorem toReal_eVariationOn_Icc_le_two_mul_Ico_of_periodic {E : Type*} [PseudoEMetricSpace E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (hbv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1)) :
    (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal ≤
      2 * (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal := by
  have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hbv)
    (eVariationOn_Icc_le_two_mul_Ico_of_periodic hf)
  simpa [ENNReal.toReal_mul] using hle

/-- When a `1`-periodic function `f : ℝ → E` has left limit `f 0` at `1`, its circle total
variation on `[0, 1]` coincides with its half-open total variation on `[0, 1)`. -/
theorem eVariationOn_Icc_eq_Ico_of_periodic_of_tendsto {E : Type*} [PseudoEMetricSpace E]
    {f : ℝ → E} (hf : Function.Periodic f 1) (htend : Tendsto f (𝓝[<] 1) (𝓝 (f 0))) :
    eVariationOn f (Set.Icc (0 : ℝ) 1) = eVariationOn f (Set.Ico (0 : ℝ) 1) := by
  have hcont : ContinuousWithinAt f (Set.Ici (0 : ℝ) ∩ Set.Iic 1) 1 := by
    have h1 : ContinuousWithinAt f (Set.Iio 1) 1 := by
      rw [ContinuousWithinAt, show f 1 = f 0 by simpa using hf 0]; exact htend
    exact (continuousWithinAt_Iio_iff_Iic.mp h1).mono Set.inter_subset_right
  have hne : (𝓝[Set.Ici (0 : ℝ) ∩ Set.Iio 1] (1 : ℝ)).NeBot := by
    rw [Set.inter_comm,
      nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds zero_lt_one))]
    exact nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  exact (eVariationOn.eVariationOn_inter_Iio_eq_inter_Iic_of_continuousWithinAt hne hcont).symm

private lemma intervalIntegrable_of_boundedVariationOn_Ico {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {a : ℝ} (hf : BoundedVariationOn f (Set.Ico a (a + 1))) :
    IntervalIntegrable f volume a (a + 1) := by
  let g : ℝ → E := fun x ↦ f (a + Int.fract (x - a))
  have hg_per : Function.Periodic (fun x ↦ g (x + a)) 1 := fun x ↦ by
    dsimp only [g]; simp [show x + 1 + a - a = (x + a - a) + 1 by ring]
  have hg_eq : Set.EqOn (fun x ↦ g (x + a)) (fun x ↦ f (x + a)) (Set.Ico (0 : ℝ) 1) := by
    intro x hx; dsimp only [g]; rw [add_sub_cancel_right, Int.fract_eq_self.mpr hx, add_comm a x]
  have hbv_shift : BoundedVariationOn (fun x ↦ f (x + a)) (Set.Ico (0 : ℝ) 1) := by
    let φ : ℝ → ℝ := fun x ↦ x + a
    have hmono : MonotoneOn φ (Set.Ico 0 1) := fun _ _ _ _ h ↦ by dsimp only [φ]; linarith
    have himg : φ '' Set.Ico (0 : ℝ) 1 = Set.Ico a (a + 1) := by
      ext y; simp only [φ, Set.mem_image, Set.mem_Ico]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
        fun hy ↦ ⟨y - a, ⟨by linarith, by linarith⟩, by ring⟩⟩
    have hvar : eVariationOn (fun x ↦ f (x + a)) (Set.Ico (0 : ℝ) 1) =
        eVariationOn f (Set.Ico a (a + 1)) := by
      rw [← himg]; exact eVariationOn.comp_eq_of_monotoneOn f φ hmono
    rwa [BoundedVariationOn, hvar]
  have hbv_g0 : BoundedVariationOn (fun x ↦ g (x + a)) (Set.Ico (0 : ℝ) 1) := by
    rwa [BoundedVariationOn, eVariationOn.congr hg_eq]
  have hint_g0 : IntervalIntegrable (fun x ↦ g (x + a)) volume 0 1 :=
    ((boundedVariationOn_Icc_iff_Ico_of_periodic hg_per).mpr hbv_g0).intervalIntegrable
      (by rw [Set.uIcc_of_le zero_le_one])
  have hint_f0 : IntervalIntegrable (fun x ↦ f (x + a)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one] at hint_g0 ⊢
    exact hint_g0.congr_fun hg_eq measurableSet_Ico
  have hcomp := hint_f0.comp_add_right (-a)
  simpa [sub_neg_eq_add, zero_add, add_comm 1 a] using hcomp

private lemma sum_norm_sub_le_toReal_eVariationOn {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {s : Set ℝ} (hf : BoundedVariationOn f s) {a : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : Set.Ico a (a + 1) ⊆ s) {t x : ℕ → ℝ}
    (ht : ∀ i < m, t i ∈ Set.Ico (a + (i : ℝ) / (m : ℝ)) (a + ((i + 1 : ℕ) : ℝ) / (m : ℝ)))
    (hx : ∀ i < m, x i ∈ Set.Ico (a + (i : ℝ) / (m : ℝ)) (a + ((i + 1 : ℕ) : ℝ) / (m : ℝ))) :
    ∑ i ∈ Finset.range m, ‖f (t i) - f (x i)‖ ≤ (eVariationOn f s).toReal := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let v : ℕ → ℝ := fun r ↦
    if r / 2 < m then
      if r % 2 = 0 then min (t (r / 2)) (x (r / 2)) else max (t (r / 2)) (x (r / 2))
    else max (t (m - 1)) (x (m - 1))
  have hv_mono : Monotone v := monotone_nat_of_le_succ fun r ↦ by
    by_cases hr : r / 2 < m
    · by_cases hmod : r % 2 = 0
      · have hdiv : (r + 1) / 2 = r / 2 := by omega
        have hmod1 : (r + 1) % 2 ≠ 0 := by omega
        simp only [v, hr, hdiv, hmod, hmod1, ↓reduceIte]; exact min_le_max
      · have hdiv : (r + 1) / 2 = r / 2 + 1 := by omega
        have hmod1 : (r + 1) % 2 = 0 := by omega
        by_cases hr1 : r / 2 + 1 < m
        · simp only [v, hr, hdiv, hr1, hmod, hmod1, ↓reduceIte]
          exact le_min (max_le (ht (r / 2) hr).2.le (hx (r / 2) hr).2.le |>.trans
              (ht (r / 2 + 1) hr1).1)
            (max_le (ht (r / 2) hr).2.le (hx (r / 2) hr).2.le |>.trans (hx (r / 2 + 1) hr1).1)
        · have hrm : r / 2 = m - 1 := by omega
          have hnot_hr1 : ¬ (r + 1) / 2 < m := by omega
          dsimp only [v]
          rw [ite_eq_left hr, ite_eq_right hmod, ite_eq_right hnot_hr1, hrm]
    · simp only [v, hr, show ¬ (r + 1) / 2 < m by omega, ↓reduceIte, le_rfl]
  have hv_mem : ∀ r, v r ∈ s := fun r ↦ by
    have hmem_pair : ∀ j (hj : j < m), min (t j) (x j) ∈ s ∧ max (t j) (x j) ∈ s := fun j hj ↦ by
      have hsub : Set.Ico (a + (j : ℝ) / (m : ℝ)) (a + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) ⊆ s := by
        refine Set.Subset.trans (fun z hz ↦ ?_) hs
        refine ⟨by linarith [div_nonneg (Nat.cast_nonneg j) hmR.le, hz.1], ?_⟩
        have hle1 : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hj)
        linarith [hz.2]
      rcases le_total (t j) (x j) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact ⟨hsub (ht j hj), hsub (hx j hj)⟩
      · rw [min_eq_right hle, max_eq_left hle]; exact ⟨hsub (hx j hj), hsub (ht j hj)⟩
    dsimp only [v]; split_ifs with hr hmod
    · exact (hmem_pair (r / 2) hr).1
    · exact (hmem_pair (r / 2) hr).2
    · exact (hmem_pair (m - 1) (by omega)).2
  let F : ℕ → ℝ≥0∞ := fun r ↦ edist (f (v (r + 1))) (f (v r))
  have hsum_edist : (∑ i ∈ Finset.range m, F (2 * i)) ≤ ∑ r ∈ Finset.range (2 * m), F r := by
    have hinj : Set.InjOn (fun i : ℕ ↦ 2 * i) (Finset.range m) := fun _ _ _ _ h ↦ by
      dsimp only at h; omega
    have hmap : (Finset.range m).image (fun i : ℕ ↦ 2 * i) ⊆ Finset.range (2 * m) := fun r hr ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
    exact (Finset.sum_image (f := F) hinj).symm.trans_le (Finset.sum_le_sum_of_subset hmap)
  have hterm : ∀ i ∈ Finset.range m, ENNReal.ofReal ‖f (t i) - f (x i)‖ = F (2 * i) := fun i hi ↦ by
    have him : i < m := Finset.mem_range.mp hi
    have hv0 : v (2 * i) = min (t i) (x i) := by
      simp [v, show (2 * i) / 2 = i by omega, him, show (2 * i) % 2 = 0 by omega]
    have hv1 : v (2 * i + 1) = max (t i) (x i) := by
      simp [v, show (2 * i + 1) / 2 = i by omega, him]
    dsimp only [F]; rw [hv0, hv1, edist_dist, dist_eq_norm]
    rcases le_total (t i) (x i) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, norm_sub_rev]
    · rw [min_eq_right hle, max_eq_left hle]
  have hofReal : ENNReal.ofReal (∑ i ∈ Finset.range m, ‖f (t i) - f (x i)‖) ≤ eVariationOn f s := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, Finset.sum_congr rfl hterm]
    exact hsum_edist.trans (eVariationOn.sum_le hv_mono hv_mem)
  exact (ENNReal.ofReal_le_iff_le_toReal hf).mp hofReal

private lemma norm_sum_sub_integral_le_eVariationOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {s : Set ℝ}
    (hf : BoundedVariationOn f s) {a : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : Set.Ico a (a + 1) ⊆ s) {t : ℕ → ℝ}
    (ht : ∀ i < m, t i ∈ Set.Ico (a + (i : ℝ) / (m : ℝ)) (a + ((i + 1 : ℕ) : ℝ) / (m : ℝ))) :
    ‖(∑ i ∈ Finset.range m, f (t i)) - (m : ℝ) • ∫ x in Set.Ico a (a + 1), f x‖ ≤
      (eVariationOn f s).toReal := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hbv_Ico : BoundedVariationOn f (Set.Ico a (a + 1)) := hf.mono hs
  have hint_a : IntervalIntegrable f volume a (a + 1) :=
    intervalIntegrable_of_boundedVariationOn_Ico hbv_Ico
  have hint_piece : ∀ i < m, IntervalIntegrable
      (fun u : ℝ ↦ f (a + ((i : ℝ) + u) / (m : ℝ))) volume 0 1 := fun i hi ↦ by
    let φ : ℝ → ℝ := fun u ↦ a + ((i : ℝ) + u) / (m : ℝ)
    have hφ_mono : MonotoneOn φ (Set.Ico (0 : ℝ) (0 + 1)) := fun _ _ _ _ h ↦ by
      dsimp only [φ]; gcongr
    have hφ_maps : Set.MapsTo φ (Set.Ico (0 : ℝ) (0 + 1)) (Set.Ico a (a + 1)) := fun u hu ↦ by
      dsimp only [φ]
      refine ⟨by have : (0 : ℝ) ≤ ((i : ℝ) + u) / (m : ℝ) :=
          div_nonneg (add_nonneg (Nat.cast_nonneg i) hu.1) hmR.le; linarith, ?_⟩
      have hlt : ((i : ℝ) + u) / (m : ℝ) < 1 := (div_lt_one hmR).mpr (by
        have : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
        linarith [hu.2])
      linarith
    have hbv_comp : BoundedVariationOn (fun u ↦ f (a + ((i : ℝ) + u) / (m : ℝ)))
        (Set.Ico 0 (0 + 1)) :=
      ne_top_of_le_ne_top hbv_Ico (eVariationOn.comp_le_of_monotoneOn f φ hφ_mono hφ_maps)
    simpa only [zero_add] using intervalIntegrable_of_boundedVariationOn_Ico hbv_comp
  have hpiece_eq : ∀ i < m,
      ∫ u in (0 : ℝ)..1, f (a + ((i : ℝ) + u) / (m : ℝ)) =
        (m : ℝ) •
          ∫ x in (a + (i : ℝ) / (m : ℝ))..(a + ((i + 1 : ℕ) : ℝ) / (m : ℝ)), f x := fun i _ ↦ by
    have hlin : (fun u : ℝ ↦ f (a + ((i : ℝ) + u) / (m : ℝ))) =
        fun u : ℝ ↦ f ((1 / (m : ℝ)) * u + (a + (i : ℝ) / (m : ℝ))) := by
      ext u; congr 1; ring
    rw [hlin, intervalIntegral.integral_comp_mul_add f (one_div_ne_zero hmR.ne'),
      show (1 / (m : ℝ)) * 0 + (a + (i : ℝ) / (m : ℝ)) = a + (i : ℝ) / (m : ℝ) by ring,
      show (1 / (m : ℝ)) * 1 + (a + (i : ℝ) / (m : ℝ)) = a + ((i + 1 : ℕ) : ℝ) / (m : ℝ) by
        push_cast; ring,
      one_div, inv_inv]
  have hadj : (∑ i ∈ Finset.range m,
        ∫ x in (a + (i : ℝ) / (m : ℝ))..(a + ((i + 1 : ℕ) : ℝ) / (m : ℝ)), f x) =
      ∫ x in a..(a + 1), f x := by
    have hsub_int : ∀ k < m, IntervalIntegrable f volume
        (a + (k : ℝ) / (m : ℝ)) (a + ((k + 1 : ℕ) : ℝ) / (m : ℝ)) := fun k hk ↦ by
      refine hint_a.mono_set ?_
      rw [Set.uIcc_of_le (by gcongr; omega), Set.uIcc_of_le (by linarith)]
      refine Set.Icc_subset_Icc (by linarith [div_nonneg (Nat.cast_nonneg k) hmR.le]) ?_
      have h1 : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr (by exact_mod_cast hk)
      linarith
    simpa [div_self hmR.ne'] using intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ ↦ a + (k : ℝ) / (m : ℝ)) hsub_int
  have hdecomp : (∑ i ∈ Finset.range m, f (t i)) - (m : ℝ) • ∫ x in Set.Ico a (a + 1), f x =
      ∫ u in Set.Ico (0 : ℝ) 1,
        ∑ i ∈ Finset.range m, (f (t i) - f (a + ((i : ℝ) + u) / (m : ℝ))) := by
    rw [setIntegral_Ico_eq_intervalIntegral _ a (a + 1) (by linarith),
      setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one, intervalIntegral.integral_finsetSum]
    · have hterm_int : ∀ i ∈ Finset.range m,
          ∫ u in (0 : ℝ)..1, (f (t i) - f (a + ((i : ℝ) + u) / (m : ℝ))) =
            f (t i) - (m : ℝ) •
              ∫ x in (a + (i : ℝ) / (m : ℝ))..(a + ((i + 1 : ℕ) : ℝ) / (m : ℝ)), f x :=
        fun i hi ↦ by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
            (hint_piece i (Finset.mem_range.mp hi)),
          intervalIntegral.integral_const, sub_zero, one_smul,
          hpiece_eq i (Finset.mem_range.mp hi)]
      rw [Finset.sum_congr rfl hterm_int, Finset.sum_sub_distrib, ← Finset.smul_sum, hadj]
    · exact fun i hi ↦ intervalIntegrable_const.sub (hint_piece i (Finset.mem_range.mp hi))
  rw [hdecomp]
  have hpt : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      ‖∑ i ∈ Finset.range m, (f (t i) - f (a + ((i : ℝ) + u) / (m : ℝ)))‖ ≤
        (eVariationOn f s).toReal := fun u hu ↦ by
    calc ‖∑ i ∈ Finset.range m, (f (t i) - f (a + ((i : ℝ) + u) / (m : ℝ)))‖
        ≤ ∑ i ∈ Finset.range m, ‖f (t i) - f (a + ((i : ℝ) + u) / (m : ℝ))‖ := norm_sum_le _ _
      _ ≤ (eVariationOn f s).toReal := by
          refine sum_norm_sub_le_toReal_eVariationOn hf hm hs ht fun i _ ↦ ⟨?_, ?_⟩
          · have h1 := div_le_div_of_nonneg_right
              (le_add_of_nonneg_right hu.1 : (i : ℝ) ≤ i + u) hmR.le
            linarith
          · have : (i : ℝ) + u < ((i + 1 : ℕ) : ℝ) := by push_cast; linarith [hu.2]
            have := div_lt_div_of_pos_right this hmR; linarith
  calc ‖∫ u in Set.Ico (0 : ℝ) 1,
        ∑ i ∈ Finset.range m, (f (t i) - f (a + ((i : ℝ) + u) / (m : ℝ)))‖
      ≤ (eVariationOn f s).toReal * volume.real (Set.Ico (0 : ℝ) 1) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const (by simp) hpt
    _ = (eVariationOn f s).toReal := by simp [Real.volume_real_Ico]

private lemma exists_convDen_perm_shifted (α : ℝ) (hα : Irrational α) (k : ℕ) (a : ℤ) :
    ∃ g : ℕ → ℕ,
      (∀ i < convDen α k, g i ∈ Finset.Icc 1 (convDen α k)) ∧
      Set.BijOn g (Finset.range (convDen α k)) (Finset.Icc 1 (convDen α k)) ∧
      ∀ i < convDen α k, ∃ c : ℤ,
        (a : ℝ) + (g i : ℝ) * (convNum α k : ℝ) = (c : ℝ) * (convDen α k : ℝ) + (i : ℝ) := by
  classical
  let m := convDen α k; let p := convNum α k
  have hm : 1 ≤ m := one_le_convDen hα k
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  let res : ℕ → ℕ := fun n ↦ ((a + (n : ℤ) * p) % (m : ℤ)).toNat
  have hres_cast : ∀ n, (res n : ℤ) = (a + (n : ℤ) * p) % (m : ℤ) := fun n ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hres_lt : ∀ n, res n < m := fun n ↦ by
    have hlt := Int.emod_lt_of_pos (a + (n : ℤ) * p) hmZ
    rw [← hres_cast n] at hlt; exact_mod_cast hlt
  have hinj : Set.InjOn res (Finset.Icc 1 m) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    have hmod : (a + (n₁ : ℤ) * p) % (m : ℤ) = (a + (n₂ : ℤ) * p) % (m : ℤ) := by
      rw [← hres_cast n₁, ← hres_cast n₂, heq]
    have hdvd_p : (m : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) * p := by
      have hsub : (a + (n₁ : ℤ) * p) - (a + (n₂ : ℤ) * p) = ((n₁ : ℤ) - (n₂ : ℤ)) * p := by ring
      rw [← hsub, Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    have hcop := (isCoprime_convNum_convDen_of_le_cfLength α k).symm
    obtain ⟨d, hd⟩ := hcop.dvd_of_dvd_mul_right hdvd_p
    have hd0 : d = 0 := by nlinarith
    rw [hd0, mul_zero] at hd; omega
  have himg : (Finset.Icc 1 m).image res = Finset.range m := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_range.mpr (hres_lt n)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hsurj : ∀ i < m, ∃ n ∈ Finset.Icc 1 m, res n = i := fun i hi ↦
    Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr hi)
  let g : ℕ → ℕ := fun i ↦ if hi : i < m then (hsurj i hi).choose else 0
  have hg_mem : ∀ i < m, g i ∈ Finset.Icc 1 m := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.1
  have hg_res : ∀ i < m, res (g i) = i := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.2
  refine ⟨g, hg_mem, ⟨fun i hi ↦ Finset.mem_coe.mpr (hg_mem i (Finset.mem_range.mp hi)),
    fun i₁ hi₁ i₂ hi₂ heq ↦ ?_, fun n hn ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    rw [← hg_res i₁ hi₁, ← hg_res i₂ hi₂, heq]
  · rw [Finset.mem_coe] at hn
    exact ⟨res n, Finset.mem_coe.mpr (Finset.mem_range.mpr (hres_lt n)),
      hinj (hg_mem (res n) (hres_lt n)) hn (hg_res (res n) (hres_lt n))⟩
  · refine ⟨(a + (g i : ℤ) * p) / (m : ℤ), ?_⟩
    have hdiv := (Int.mul_ediv_add_emod (a + (g i : ℤ) * p) (m : ℤ)).symm
    rw [← hres_cast (g i), hg_res i hi, mul_comm (m : ℤ)] at hdiv; exact_mod_cast hdiv

private lemma abs_convDen_mul_sub_convNum_lt_inv_convDen {α : ℝ} (hα : Irrational α) (k : ℕ) :
    |(convDen α k : ℝ) * α - (convNum α k : ℝ)| < 1 / (convDen α k : ℝ) ∧
      (convDen α k : ℝ) * α - (convNum α k : ℝ) ≠ 0 := by
  have hm_pos : (0 : ℝ) < (convDen α k : ℝ) := by exact_mod_cast one_le_convDen hα k
  have hlt : |(convDen α k : ℝ) * α - (convNum α k : ℝ)| < 1 / (convDen α k : ℝ) := by
    rw [← cfApproxDist_def]
    exact (cfApproxDist_lt_one_div_convDen hα k).trans_le
      (one_div_le_one_div_of_le hm_pos (by exact_mod_cast convDen_le_succ hα k))
  refine ⟨hlt, fun h0 ↦ ?_⟩
  let r : ℚ := (convNum α k : ℚ) / (convDen α k : ℚ)
  have hrat : α = (r : ℝ) := by push_cast [r]; field_simp [hm_pos.ne']; linarith
  exact hα ⟨r, hrat.symm⟩

private lemma convDen_orbit_decomp {E : Type*} [AddCommMonoid E] {f : ℝ → E}
    (hf_per : Function.Periodic f 1) {α : ℝ} (hα : Irrational α) (k : ℕ) (q : ℝ) :
    let m := convDen α k; let δ := (m : ℝ) * α - (convNum α k : ℝ); let r := Int.fract ((m : ℝ) * q)
    ∃ g : ℕ → ℕ, (∀ i < m, g i ∈ Finset.Icc 1 m) ∧
      (∑ n ∈ Finset.Icc 1 m, f ((n : ℝ) * α + q)) =
        ∑ i ∈ Finset.range m, f (((i : ℝ) + r + (g i : ℝ) * δ) / (m : ℝ)) ∧
      ∀ i < m,
        (δ < 0 → ((i : ℝ) + r + (g i : ℝ) * δ) / (m : ℝ) ∈
          Set.Ico ((r - 1) / (m : ℝ) + (i : ℝ) / (m : ℝ))
            ((r - 1) / (m : ℝ) + ((i + 1 : ℕ) : ℝ) / (m : ℝ))) ∧
        (0 < δ → ((i : ℝ) + r + (g i : ℝ) * δ) / (m : ℝ) ∈
          Set.Ico (r / (m : ℝ) + (i : ℝ) / (m : ℝ))
            (r / (m : ℝ) + ((i + 1 : ℕ) : ℝ) / (m : ℝ))) := by
  let m : ℕ := convDen α k
  have hm : 1 ≤ m := one_le_convDen hα k
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let p : ℤ := convNum α k; let δ : ℝ := (m : ℝ) * α - (p : ℝ)
  obtain ⟨hδ_abs, _⟩ := abs_convDen_mul_sub_convNum_lt_inv_convDen hα k
  have hmδ_lt : (m : ℝ) * |δ| < 1 :=
    (mul_lt_mul_of_pos_left hδ_abs hmR).trans_eq (mul_one_div_cancel hmR.ne')
  let aℤ : ℤ := ⌊(m : ℝ) * q⌋; let r : ℝ := Int.fract ((m : ℝ) * q)
  have hmq : (m : ℝ) * q = (aℤ : ℝ) + r := (Int.floor_add_fract ((m : ℝ) * q)).symm
  obtain ⟨g, hg_mem, hg_bij, hg_div⟩ := exists_convDen_perm_shifted α hα k aℤ
  refine ⟨g, hg_mem, ?_, fun i hi ↦ ?_⟩
  · rw [← Finset.sum_bij (fun i _ ↦ g i) (fun i hi ↦ hg_bij.mapsTo hi)
      (fun i₁ hi₁ i₂ hi₂ h ↦ hg_bij.injOn hi₁ hi₂ h)
      (fun n hn ↦ let ⟨i, hi, hgi⟩ := hg_bij.surjOn hn; ⟨i, Finset.mem_coe.mpr hi, hgi⟩)
      (fun _ _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨c, hc⟩ := hg_div i (Finset.mem_range.mp hi)
    have hc' : (aℤ : ℝ) + (g i : ℝ) * (p : ℝ) = (c : ℝ) * (m : ℝ) + (i : ℝ) := hc
    have harg : (g i : ℝ) * α + q = ((i : ℝ) + r + (g i : ℝ) * δ) / (m : ℝ) + (c : ℝ) * 1 := by
      dsimp only [δ]
      have hq_eq : q = ((aℤ : ℝ) + r) / (m : ℝ) := by rw [← hmq, mul_div_cancel_left₀ _ hmR.ne']
      rw [hq_eq]; field_simp [hmR.ne']; linarith
    rw [harg, hf_per.int_mul c _]
  · have hgi_bounds := Finset.mem_Icc.mp (hg_mem i hi)
    have hgi_pos : (0 : ℝ) < (g i : ℝ) := by exact_mod_cast hgi_bounds.1
    have hgim : (g i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgi_bounds.2
    refine ⟨fun hδ_neg ↦ ?_, fun hδ_pos ↦ ?_⟩
    · have hneg1 : -1 < (g i : ℝ) * δ := by
        have : (g i : ℝ) * (-δ) ≤ (m : ℝ) * |δ| := by
          rw [abs_of_neg hδ_neg]; exact mul_le_mul_of_nonneg_right hgim (by linarith)
        linarith
      have hneg2 : (g i : ℝ) * δ < 0 := mul_neg_of_pos_of_neg hgi_pos hδ_neg
      refine ⟨?_, ?_⟩
      · rw [show (r - 1) / (m : ℝ) + (i : ℝ) / (m : ℝ) = ((r - 1) + (i : ℝ)) / (m : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hmR.le
      · rw [show (r - 1) / (m : ℝ) + ((i + 1 : ℕ) : ℝ) / (m : ℝ) =
          ((r - 1) + ((i + 1 : ℕ) : ℝ)) / (m : ℝ) by ring]
        exact div_lt_div_of_pos_right (by push_cast; linarith) hmR
    · have hpos1 : 0 < (g i : ℝ) * δ := mul_pos hgi_pos hδ_pos
      have hpos2 : (g i : ℝ) * δ < 1 :=
        (by rw [abs_of_pos hδ_pos]; exact mul_le_mul_of_nonneg_right hgim hδ_pos.le :
          (g i : ℝ) * δ ≤ (m : ℝ) * |δ|).trans_lt hmδ_lt
      refine ⟨?_, ?_⟩
      · rw [show r / (m : ℝ) + (i : ℝ) / (m : ℝ) = (r + (i : ℝ)) / (m : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hmR.le
      · rw [show r / (m : ℝ) + ((i + 1 : ℕ) : ℝ) / (m : ℝ) =
          (r + ((i + 1 : ℕ) : ℝ)) / (m : ℝ) by ring]
        exact div_lt_div_of_pos_right (by push_cast; linarith) hmR

/-- **Classical Denjoy–Koksma inequality** in a real Banach space (circle variation form): for any
`1`-periodic `f : ℝ → E` of bounded variation on `[0, 1]`, any irrational `α : ℝ`, any `k : ℕ`,
and any initial phase `q : ℝ`, `‖S_{q_k(α)}(f, α, q)‖ ≤ Var_{[0, 1]}(f)`. -/
theorem norm_periodicBirkhoffSum_convDen_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf_per : Function.Periodic f 1)
    (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {α : ℝ} (hα : Irrational α)
    (k : ℕ) (q : ℝ) :
    ‖periodicBirkhoffSum f α q (convDen α k)‖ ≤ (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal := by
  let m : ℕ := convDen α k
  have hm : 1 ≤ m := one_le_convDen hα k
  let δ : ℝ := (m : ℝ) * α - (convNum α k : ℝ)
  let r : ℝ := Int.fract ((m : ℝ) * q)
  obtain ⟨_, hδ_ne⟩ := abs_convDen_mul_sub_convNum_lt_inv_convDen hα k
  obtain ⟨g, _, hsum_eq, hy_bounds⟩ := convDen_orbit_decomp hf_per hα k q
  let base : ℝ := if 0 < δ then r / (m : ℝ) else (r - 1) / (m : ℝ)
  have hy_mem : ∀ i < m, ((i : ℝ) + r + (g i : ℝ) * δ) / (m : ℝ) ∈
      Set.Ico (base + (i : ℝ) / (m : ℝ)) (base + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) := fun i hi ↦ by
    rcases lt_or_gt_of_ne (hδ_ne : δ ≠ 0) with hδ_neg | hδ_pos
    · rw [show base = (r - 1) / (m : ℝ) from ite_eq_right (not_lt.mpr hδ_neg.le)]
      exact (hy_bounds i hi).1 hδ_neg
    · rw [show base = r / (m : ℝ) from ite_eq_left hδ_pos]; exact (hy_bounds i hi).2 hδ_pos
  have hint_eq : ∫ x in Set.Ico (0 : ℝ) 1, f x = ∫ x in Set.Ico base (base + 1), f x := by
    rw [setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one,
      setIntegral_Ico_eq_intervalIntegral _ base (base + 1) (by linarith)]
    simpa using (hf_per.intervalIntegral_add_eq base 0).symm
  have hvar_eq := hf_per.eVariationOn_Icc_add base
  have hbv_base : BoundedVariationOn f (Set.Icc base (base + 1)) := by
    rwa [BoundedVariationOn, hvar_eq]
  rw [periodicBirkhoffSum_def, hsum_eq, hint_eq, ← hvar_eq]
  exact norm_sum_sub_integral_le_eVariationOn hbv_base hm Set.Ico_subset_Icc_self hy_mem

/-- **Classical Denjoy–Koksma inequality** (circle variation form): for any `1`-periodic `f : ℝ → ℝ`
of bounded variation on `[0, 1]`, any irrational `α : ℝ`, any `k : ℕ`, and any initial phase
`q : ℝ`, `|S_{q_k(α)}(f, α, q)| ≤ Var_{[0, 1]}(f)`. -/
theorem abs_periodicBirkhoffSum_convDen_le {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {α : ℝ} (hα : Irrational α)
    (k : ℕ) (q : ℝ) :
    |periodicBirkhoffSum f α q (convDen α k)| ≤ (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal :=
  (Real.norm_eq_abs _).symm.trans_le
    (norm_periodicBirkhoffSum_convDen_le hf_per hf_bv hα k q)

/-- **Zero-phase Denjoy–Koksma inequality on `[0, 1)`** in a real Banach space: for any
`1`-periodic `f : ℝ → E` of bounded variation on `[0, 1)`, any irrational `α : ℝ`, and any
`k : ℕ`, `‖S_{q_k(α)}(f, α, 0)‖ ≤ Var_{[0, 1)}(f)`. -/
theorem norm_periodicBirkhoffSum_convDen_zero_le_Ico {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf_per : Function.Periodic f 1)
    (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1)) {α : ℝ} (hα : Irrational α) (k : ℕ) :
    ‖periodicBirkhoffSum f α 0 (convDen α k)‖ ≤ (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal := by
  let m : ℕ := convDen α k
  have hm : 1 ≤ m := one_le_convDen hα k
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let δ : ℝ := (m : ℝ) * α - (convNum α k : ℝ)
  obtain ⟨_, hδ_ne⟩ := abs_convDen_mul_sub_convNum_lt_inv_convDen hα k
  obtain ⟨g, _, hsum_eq, hy_bounds⟩ := convDen_orbit_decomp hf_per hα k 0
  have hr0 : Int.fract ((m : ℝ) * 0) = 0 := by simp
  let y : ℕ → ℝ := fun i ↦ ((i : ℝ) + 0 + (g i : ℝ) * δ) / (m : ℝ)
  have hsum_y : (∑ n ∈ Finset.Icc 1 m, f ((n : ℝ) * α + 0)) = ∑ i ∈ Finset.range m, f (y i) := by
    simpa [y, hr0] using hsum_eq
  have hsub0 : Set.Ico (0 : ℝ) (0 + 1) ⊆ Set.Ico (0 : ℝ) 1 := by rw [zero_add]
  rcases lt_or_gt_of_ne (hδ_ne : δ ≠ 0) with hδ_neg | hδ_pos
  · let t : ℕ → ℝ := fun i ↦ if i + 1 < m then y (i + 1) else y 0 + 1
    have hsum_t : (∑ i ∈ Finset.range m, f (y i)) = ∑ i ∈ Finset.range m, f (t i) := by
      obtain ⟨m', hm_eq⟩ := Nat.exists_eq_add_of_le' hm
      rw [hm_eq, Finset.sum_range_succ', Finset.sum_range_succ]
      have hcongr : (∑ i ∈ Finset.range m', f (y (i + 1))) = ∑ i ∈ Finset.range m', f (t i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          dsimp only [t]; rw [ite_eq_left (by have := Finset.mem_range.mp hi; omega)]
      have hlast : f (t m') = f (y 0) := by
        dsimp only [t]; rw [ite_eq_right (by omega)]; exact hf_per (y 0)
      rw [hcongr, hlast, add_comm]
    have ht_mem : ∀ i < m, t i ∈ Set.Ico (0 + (i : ℝ) / (m : ℝ))
        (0 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) := fun i hi ↦ by
      by_cases hi1 : i + 1 < m
      · have hb := (hy_bounds (i + 1) hi1).1 hδ_neg
        have hb' : y (i + 1) ∈ Set.Ico ((-1 : ℝ) / (m : ℝ) + ((i + 1 : ℕ) : ℝ) / (m : ℝ))
            ((-1 : ℝ) / (m : ℝ) + ((i + 1 + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          dsimp only [y, δ, m]; simpa [hr0] using hb
        rw [show t i = y (i + 1) from ite_eq_left hi1]
        have hlo : (-1 : ℝ) / (m : ℝ) + ((i + 1 : ℕ) : ℝ) / (m : ℝ) = (i : ℝ) / (m : ℝ) := by
          push_cast; ring
        have hhi : (-1 : ℝ) / (m : ℝ) + ((i + 1 + 1 : ℕ) : ℝ) / (m : ℝ) =
            ((i + 1 : ℕ) : ℝ) / (m : ℝ) := by push_cast; ring
        exact ⟨by linarith [hb'.1], by linarith [hb'.2]⟩
      · have hi_eq : i = m - 1 := by omega
        have hb := (hy_bounds 0 hm).1 hδ_neg
        have hb' : y 0 ∈ Set.Ico ((-1 : ℝ) / (m : ℝ)) ((-1 : ℝ) / (m : ℝ) + (1 : ℝ) / (m : ℝ)) := by
          dsimp only [y, δ, m]; simpa [hr0] using hb
        rw [show t i = y 0 + 1 from ite_eq_right hi1, hi_eq, Nat.sub_add_cancel hm]
        have hlo : (-1 : ℝ) / (m : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [Nat.cast_sub hm, Nat.cast_one]; field_simp [hmR.ne']; ring
        have hhi : (0 : ℝ) + (m : ℝ) / (m : ℝ) = 1 := by rw [zero_add, div_self hmR.ne']
        have hsum1 : (-1 : ℝ) / (m : ℝ) + (1 : ℝ) / (m : ℝ) + 1 = 1 := by
          have : (-1 : ℝ) / (m : ℝ) + (1 : ℝ) / (m : ℝ) = 0 := by ring
          linarith
        exact ⟨by linarith [hb'.1], by linarith [hb'.2]⟩
    rw [periodicBirkhoffSum_def, show (∑ n ∈ Finset.Icc 1 (convDen α k), f (↑n * α + 0)) =
      ∑ i ∈ Finset.range m, f (t i) from hsum_y.trans hsum_t]
    simpa only [zero_add] using norm_sum_sub_integral_le_eVariationOn hf_bv hm hsub0 ht_mem
  · have hy_mem : ∀ i < m, y i ∈ Set.Ico (0 + (i : ℝ) / (m : ℝ))
        (0 + ((i + 1 : ℕ) : ℝ) / (m : ℝ)) := fun i hi ↦ by
      simpa [y, hr0] using (hy_bounds i hi).2 hδ_pos
    rw [periodicBirkhoffSum_def, show (∑ n ∈ Finset.Icc 1 (convDen α k), f (↑n * α + 0)) =
      ∑ i ∈ Finset.range m, f (y i) from hsum_y]
    simpa only [zero_add] using norm_sum_sub_integral_le_eVariationOn hf_bv hm hsub0 hy_mem

/-- **Zero-phase Denjoy–Koksma inequality on `[0, 1)`**: for any `1`-periodic `f : ℝ → ℝ` of
bounded variation on `[0, 1)`, any irrational `α : ℝ`, and any `k : ℕ`,
`|S_{q_k(α)}(f, α, 0)| ≤ Var_{[0, 1)}(f)`. -/
theorem abs_periodicBirkhoffSum_convDen_zero_le_Ico {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1)) {α : ℝ} (hα : Irrational α) (k : ℕ) :
    |periodicBirkhoffSum f α 0 (convDen α k)| ≤ (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal :=
  (Real.norm_eq_abs _).symm.trans_le
    (norm_periodicBirkhoffSum_convDen_zero_le_Ico hf_per hf_bv hα k)

/-- Constant-`1` Denjoy–Koksma inequality in a real Banach space against half-open variation
`Var_{[0, 1)}(f)` for all phases `q : ℝ` whenever `f` has no wraparound jump at `1`. -/
theorem norm_periodicBirkhoffSum_convDen_le_Ico_of_tendsto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf_per : Function.Periodic f 1)
    (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1)) (htend : Tendsto f (𝓝[<] 1) (𝓝 (f 0)))
    {α : ℝ} (hα : Irrational α) (k : ℕ) (q : ℝ) :
    ‖periodicBirkhoffSum f α q (convDen α k)‖ ≤ (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal := by
  rw [← eVariationOn_Icc_eq_Ico_of_periodic_of_tendsto hf_per htend]
  exact norm_periodicBirkhoffSum_convDen_le hf_per
    ((boundedVariationOn_Icc_iff_Ico_of_periodic hf_per).mpr hf_bv) hα k q

/-- Constant-`1` Denjoy–Koksma inequality against half-open variation `Var_{[0, 1)}(f)` for all
phases `q : ℝ` whenever `f` has no wraparound jump at `1` (`Tendsto f (𝓝[<] 1) (𝓝 (f 0))`). -/
theorem abs_periodicBirkhoffSum_convDen_le_Ico_of_tendsto {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1))
    (htend : Tendsto f (𝓝[<] 1) (𝓝 (f 0))) {α : ℝ} (hα : Irrational α) (k : ℕ) (q : ℝ) :
    |periodicBirkhoffSum f α q (convDen α k)| ≤ (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal :=
  (Real.norm_eq_abs _).symm.trans_le
    (norm_periodicBirkhoffSum_convDen_le_Ico_of_tendsto hf_per hf_bv htend hα k q)

/-- Sharp general-phase Denjoy–Koksma inequality in a real Banach space against half-open
variation `Var_{[0, 1)}(f)`: `‖S_{q_k(α)}(f, α, q)‖ ≤ 2 * Var_{[0, 1)}(f)`. -/
theorem norm_periodicBirkhoffSum_convDen_le_two_mul_Ico {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf_per : Function.Periodic f 1)
    (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1)) {α : ℝ} (hα : Irrational α)
    (k : ℕ) (q : ℝ) :
    ‖periodicBirkhoffSum f α q (convDen α k)‖ ≤
      2 * (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal :=
  (norm_periodicBirkhoffSum_convDen_le hf_per
    ((boundedVariationOn_Icc_iff_Ico_of_periodic hf_per).mpr hf_bv) hα k q).trans
    (toReal_eVariationOn_Icc_le_two_mul_Ico_of_periodic hf_per hf_bv)

/-- Sharp general-phase Denjoy–Koksma inequality against half-open variation `Var_{[0, 1)}(f)`:
`|S_{q_k(α)}(f, α, q)| ≤ 2 * Var_{[0, 1)}(f)` for all `1`-periodic `f` of bounded variation on
`[0, 1)`, irrational `α`, `k : ℕ`, and `q : ℝ`. -/
theorem abs_periodicBirkhoffSum_convDen_le_two_mul_Ico {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1))
    {α : ℝ} (hα : Irrational α) (k : ℕ) (q : ℝ) :
    |periodicBirkhoffSum f α q (convDen α k)| ≤
      2 * (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal :=
  (Real.norm_eq_abs _).symm.trans_le
    (norm_periodicBirkhoffSum_convDen_le_two_mul_Ico hf_per hf_bv hα k q)

private lemma norm_periodicBirkhoffSum_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {α : ℝ} {M : ℕ} {B : ℝ}
    (hB : ∀ q : ℝ, ‖periodicBirkhoffSum f α q M‖ ≤ B) (b : ℕ) (q : ℝ) :
    ‖periodicBirkhoffSum f α q (b * M)‖ ≤ (b : ℝ) * B := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, periodicBirkhoffSum_add]
    calc ‖periodicBirkhoffSum f α q (b * M) +
            periodicBirkhoffSum f α (q + ((b * M : ℕ) : ℝ) * α) M‖
        ≤ ‖periodicBirkhoffSum f α q (b * M)‖ +
            ‖periodicBirkhoffSum f α (q + ((b * M : ℕ) : ℝ) * α) M‖ := norm_add_le _ _
      _ ≤ (b : ℝ) * B + B := add_le_add ih (hB _)
      _ = ((b + 1 : ℕ) : ℝ) * B := by push_cast; ring

private lemma norm_periodicBirkhoffSum_sum_convDen_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {α : ℝ} {K : ℕ} {B : ℝ}
    (hB : ∀ ℓ < K, ∀ q : ℝ, ‖periodicBirkhoffSum f α q (convDen α ℓ)‖ ≤ B)
    (d : ℕ → ℕ) (q : ℝ) :
    ‖periodicBirkhoffSum f α q (∑ ℓ ∈ Finset.range K, d ℓ * convDen α ℓ)‖ ≤
      B * ∑ ℓ ∈ Finset.range K, (d ℓ : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, periodicBirkhoffSum_add]
    have ih' := ih fun ℓ hℓ ↦ hB ℓ (Nat.lt_succ_of_lt hℓ)
    have hlast := norm_periodicBirkhoffSum_mul_le (hB K (Nat.lt_succ_self K)) (d K)
      (q + ((∑ ℓ ∈ Finset.range K, d ℓ * convDen α ℓ : ℕ) : ℝ) * α)
    exact (norm_add_le _ _).trans ((add_le_add ih' hlast).trans_eq (by ring))

private lemma sum_ostrowskiDigit_le_sum_cfPartQuotNat {α : ℝ} (hα : Irrational α) {K N : ℕ}
    (hN : N < convDen α K) :
    (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ)) ≤
      ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) := by
  have hK : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hK hN
  refine (Finset.sum_le_sum fun ℓ hℓ ↦
    Nat.cast_le.mpr (hadm.2.1 ℓ (Finset.mem_range.mp hℓ))).trans_eq ?_
  exact Finset.sum_bij (fun ℓ _ ↦ ℓ + 1)
    (fun ℓ hℓ ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hℓ; omega⟩)
    (fun ℓ₁ _ ℓ₂ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := Finset.mem_Icc.mp hi; omega⟩)
    (fun _ _ ↦ rfl)

/-- **Ostrowski telescoping bound** (Banach-space digit sum form): for `1`-periodic `f : ℝ → E` of
bounded variation on `[0, 1]`, irrational `α : ℝ`, `N < q_K(α)`, and `q : ℝ`,
`‖S_N(f, α, q)‖ ≤ Var_{[0, 1]}(f) * ∑ ℓ < K, b_ℓ(N)`. -/
theorem norm_periodicBirkhoffSum_le_mul_sum_ostrowskiDigit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf_per : Function.Periodic f 1)
    (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {α : ℝ} (hα : Irrational α)
    {K N : ℕ} (hN : N < convDen α K) (q : ℝ) :
    ‖periodicBirkhoffSum f α q N‖ ≤
      (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal *
        ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) := by
  have hK : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  conv_lhs => rw [← sum_ostrowskiDigit_mul_convDen_eq hK hN]
  exact norm_periodicBirkhoffSum_sum_convDen_le
    (fun ℓ _ q' ↦ norm_periodicBirkhoffSum_convDen_le hf_per hf_bv hα ℓ q')
    (ostrowskiDigit α N) q

/-- **Ostrowski telescoping bound** (digit sum form): for `1`-periodic `f : ℝ → ℝ` of bounded
variation on `[0, 1]`, irrational `α : ℝ`, `N < q_K(α)`, and `q : ℝ`,
`|S_N(f, α, q)| ≤ Var_{[0, 1]}(f) * ∑ ℓ < K, b_ℓ(N)`. -/
theorem abs_periodicBirkhoffSum_le_mul_sum_ostrowskiDigit {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1))
    {α : ℝ} (hα : Irrational α) {K N : ℕ} (hN : N < convDen α K) (q : ℝ) :
    |periodicBirkhoffSum f α q N| ≤
      (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal *
        ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) :=
  (Real.norm_eq_abs _).symm.trans_le
    (norm_periodicBirkhoffSum_le_mul_sum_ostrowskiDigit hf_per hf_bv hα hN q)

/-- **Ostrowski telescoping bound** (Banach-space partial-quotient sum form): for `1`-periodic
`f : ℝ → E` of bounded variation on `[0, 1]`, irrational `α : ℝ`, `N < q_K(α)`, and `q : ℝ`,
`‖S_N(f, α, q)‖ ≤ Var_{[0, 1]}(f) * ∑ i ∈ Icc 1 K, a_i(α)`. -/
theorem norm_periodicBirkhoffSum_le_mul_sum_cfPartQuotNat {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf_per : Function.Periodic f 1)
    (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {α : ℝ} (hα : Irrational α)
    {K N : ℕ} (hN : N < convDen α K) (q : ℝ) :
    ‖periodicBirkhoffSum f α q N‖ ≤
      (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal *
        ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
  (norm_periodicBirkhoffSum_le_mul_sum_ostrowskiDigit hf_per hf_bv hα hN q).trans
    (mul_le_mul_of_nonneg_left (sum_ostrowskiDigit_le_sum_cfPartQuotNat hα hN)
      ENNReal.toReal_nonneg)

/-- **Ostrowski telescoping bound** (partial-quotient sum form): for `1`-periodic `f : ℝ → ℝ` of
bounded variation on `[0, 1]`, irrational `α : ℝ`, `N < q_K(α)`, and `q : ℝ`,
`|S_N(f, α, q)| ≤ Var_{[0, 1]}(f) * ∑ i ∈ Icc 1 K, a_i(α)`. -/
theorem abs_periodicBirkhoffSum_le_mul_sum_cfPartQuotNat {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1))
    {α : ℝ} (hα : Irrational α) {K N : ℕ} (hN : N < convDen α K) (q : ℝ) :
    |periodicBirkhoffSum f α q N| ≤
      (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal *
        ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
  (Real.norm_eq_abs _).symm.trans_le
    (norm_periodicBirkhoffSum_le_mul_sum_cfPartQuotNat hf_per hf_bv hα hN q)

/-- Ostrowski digit-sum bound in a real Banach space in terms of half-open variation
`Var_{[0, 1)}(f)`: `‖S_N(f, α, q)‖ ≤ 2 * Var_{[0, 1)}(f) * ∑ ℓ < K, b_ℓ(N)`. -/
theorem norm_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_ostrowskiDigit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1))
    {α : ℝ} (hα : Irrational α) {K N : ℕ} (hN : N < convDen α K) (q : ℝ) :
    ‖periodicBirkhoffSum f α q N‖ ≤
      2 * (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal *
        ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) :=
  (norm_periodicBirkhoffSum_le_mul_sum_ostrowskiDigit hf_per
    ((boundedVariationOn_Icc_iff_Ico_of_periodic hf_per).mpr hf_bv) hα hN q).trans
    (mul_le_mul_of_nonneg_right (toReal_eVariationOn_Icc_le_two_mul_Ico_of_periodic hf_per hf_bv)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))

/-- Ostrowski digit-sum bound in terms of half-open variation `Var_{[0, 1)}(f)`:
`|S_N(f, α, q)| ≤ 2 * Var_{[0, 1)}(f) * ∑ ℓ < K, b_ℓ(N)`. -/
theorem abs_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_ostrowskiDigit {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1))
    {α : ℝ} (hα : Irrational α) {K N : ℕ} (hN : N < convDen α K) (q : ℝ) :
    |periodicBirkhoffSum f α q N| ≤
      2 * (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal *
        ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N ℓ : ℝ) :=
  (Real.norm_eq_abs _).symm.trans_le
    (norm_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_ostrowskiDigit hf_per hf_bv hα hN q)

/-- Ostrowski partial-quotient-sum bound in a real Banach space in terms of half-open variation
`Var_{[0, 1)}(f)`: `‖S_N(f, α, q)‖ ≤ 2 * Var_{[0, 1)}(f) * ∑ i ∈ Icc 1 K, a_i(α)`. -/
theorem norm_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_cfPartQuotNat {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1))
    {α : ℝ} (hα : Irrational α) {K N : ℕ} (hN : N < convDen α K) (q : ℝ) :
    ‖periodicBirkhoffSum f α q N‖ ≤
      2 * (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal *
        ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
  (norm_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_ostrowskiDigit hf_per hf_bv hα hN q).trans
    (mul_le_mul_of_nonneg_left (sum_ostrowskiDigit_le_sum_cfPartQuotNat hα hN) (by positivity))

/-- Ostrowski partial-quotient-sum bound in terms of half-open variation `Var_{[0, 1)}(f)`:
`|S_N(f, α, q)| ≤ 2 * Var_{[0, 1)}(f) * ∑ i ∈ Icc 1 K, a_i(α)`. -/
theorem abs_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_cfPartQuotNat {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1))
    {α : ℝ} (hα : Irrational α) {K N : ℕ} (hN : N < convDen α K) (q : ℝ) :
    |periodicBirkhoffSum f α q N| ≤
      2 * (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal *
        ∑ i ∈ Finset.Icc 1 K, (cfPartQuotNat α i : ℝ) :=
  (Real.norm_eq_abs _).symm.trans_le
    (norm_periodicBirkhoffSum_le_two_mul_Ico_mul_sum_cfPartQuotNat hf_per hf_bv hα hN q)

/-- A differentiable function on `ℝ` with continuous derivative is Lipschitz on every compact
interval `[a, b]`. -/
theorem lipschitzOnWith_of_continuous_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hd : Differentiable ℝ f) (hc : Continuous (deriv f)) (a b : ℝ) :
    ∃ C : NNReal, LipschitzOnWith C f (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_norm.comp hc).continuousOn (s := Set.Icc a b)
  refine ⟨Real.toNNReal (max M 0), ?_⟩
  refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ ↦ hd x) ?_
  intro x hx
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
  simpa only [Function.comp_apply, norm_norm] using (hM x hx).trans (le_max_left M 0)

/-- Every `ContDiff ℝ 1` function `f : ℝ → E` has bounded variation on any compact interval
`[a, b]`. -/
theorem boundedVariationOn_Icc_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    BoundedVariationOn f (Set.Icc a b) := by
  obtain ⟨C, hLip⟩ := lipschitzOnWith_of_continuous_deriv hf.differentiable_one
    hf.continuous_deriv_one a b
  exact hLip.comp_boundedVariationOn (Set.mapsTo_id _) (BoundedVariationOn.id_Icc a b)

/-- The centered sawtooth observable `x ↦ Int.fract x - 1 / 2` has total variation `1` on
`[0, 1)`. -/
theorem eVariationOn_sawtooth_Ico :
    eVariationOn (fun x : ℝ ↦ Int.fract x - 1 / 2) (Set.Ico (0 : ℝ) 1) = 1 := by
  have heq : Set.EqOn (fun x : ℝ ↦ Int.fract x - 1 / 2) (fun x : ℝ ↦ x - 1 / 2)
      (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by dsimp only; rw [Int.fract_eq_self.mpr hx]
  rw [eVariationOn.congr heq]
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_; rintro ⟨n, u, hu_mono, hu_mem⟩
    have hterm : ∀ i ∈ Finset.range n,
        edist (u (i + 1) - (1 / 2 : ℝ)) (u i - 1 / 2) =
          ENNReal.ofReal (u (i + 1) - u i) := fun i _ ↦ by
      rw [edist_dist, Real.dist_eq,
        show (u (i + 1) - 1 / 2) - (u i - 1 / 2) = u (i + 1) - u i by ring,
        abs_of_nonneg (sub_nonneg.mpr (hu_mono (Nat.le_succ i)))]
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sub_nonneg.mpr (hu_mono (Nat.le_succ i)),
      Finset.sum_range_sub]
    simpa using ENNReal.ofReal_le_ofReal (by linarith [(hu_mem n).2, (hu_mem 0).1] : u n - u 0 ≤ 1)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let δ : ℝ := min ((ε : ℝ) / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_mem : 1 - δ ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have hed := eVariationOn.edist_le (fun x : ℝ ↦ x - 1 / 2) hδ_mem h0_mem
    rw [edist_dist, Real.dist_eq, show (1 - δ - 1 / 2) - (0 - 1 / 2) = 1 - δ by ring,
      abs_of_nonneg (by linarith)] at hed
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - δ) + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by linarith) hδ_pos.le, sub_add_cancel, ENNReal.ofReal_one]
    have h2 : ENNReal.ofReal δ ≤ (ε : ℝ≥0∞) :=
      (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by linarith [ε.coe_nonneg]))).trans_eq
        ENNReal.ofReal_coe_nnreal
    exact h1.trans (add_le_add hed h2)

/-- Sawtooth evaluation `|S_1(x ↦ {x} - 1 / 2, α, -α - ε)| = 1 / 2 - ε` for `0 < ε ≤ 1 / 2`. -/
theorem abs_periodicBirkhoffSum_sawtooth_one_neg_sub {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (α : ℝ) :
    |periodicBirkhoffSum (fun x ↦ Int.fract x - 1 / 2) α (-α - ε) 1| = 1 / 2 - ε := by
  have hint : ∫ x in Set.Ico (0 : ℝ) 1, (Int.fract x - 1 / 2) = 0 := by
    have h := periodicBirkhoffSum_sawtooth_zero 0 1
    rw [periodicBirkhoffSum_one, fractCenteredBirkhoffSum_one, add_zero] at h; linarith
  have harg : α + (-α - ε) = ((-1 : ℤ) : ℝ) + (1 - ε) := by push_cast; ring
  rw [periodicBirkhoffSum_one, hint, harg, Int.fract_intCast_add,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩, sub_zero,
    show 1 - ε - 1 / 2 = 1 / 2 - ε by ring, abs_of_nonneg (by linarith)]

private lemma eVariationOn_step_lt_Ico {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    eVariationOn (fun x : ℝ ↦ if Int.fract x < c then (1 : ℝ) else 0) (Set.Ico (0 : ℝ) 1) = 1 := by
  let f : ℝ → ℝ := fun x ↦ if Int.fract x < c then 1 else 0
  let g : ℝ → ℝ := fun x ↦ if x < c then 0 else 1
  have hg_mono : MonotoneOn g (Set.Ico (0 : ℝ) 1) := fun x _ y _ hxy ↦ by
    dsimp only [g]; split_ifs with hx hy <;> [exact le_rfl; norm_num; linarith; exact le_rfl]
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_; rintro ⟨n, u, hu_mono, hu_mem⟩
    have hterm : ∀ i ∈ Finset.range n,
        edist (f (u (i + 1))) (f (u i)) = ENNReal.ofReal (g (u (i + 1)) - g (u i)) := fun i _ ↦ by
      have hf_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, f x = 1 - g x := fun x hx ↦ by
        dsimp only [f, g]; rw [Int.fract_eq_self.mpr hx]; split_ifs <;> norm_num
      have hle_i := hg_mono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))
      rw [hf_eq _ (hu_mem (i + 1)), hf_eq _ (hu_mem i), edist_dist, Real.dist_eq,
        show (1 - g (u (i + 1))) - (1 - g (u i)) = -(g (u (i + 1)) - g (u i)) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hle_i)]
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        sub_nonneg.mpr (hg_mono (hu_mem i) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))),
      Finset.sum_range_sub (fun i ↦ g (u i))]
    have hg1 : g (u n) ≤ 1 := by dsimp only [g]; split_ifs <;> norm_num
    have hg0 : 0 ≤ g (u 0) := by dsimp only [g]; split_ifs <;> norm_num
    simpa using ENNReal.ofReal_le_ofReal (by linarith : g (u n) - g (u 0) ≤ 1)
  · have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have hc_mem : c ∈ Set.Ico (0 : ℝ) 1 := ⟨hc0.le, hc1⟩
    have hed := eVariationOn.edist_le f h0_mem hc_mem
    have hf0 : f 0 = 1 := by simp [f, hc0]
    have hfc : f c = 0 := by
      dsimp only [f]; rw [Int.fract_eq_self.mpr hc_mem, ite_eq_right (lt_irrefl c)]
    simpa [hf0, hfc] using hed

/-- The step indicator `x ↦ if Int.fract x < 1 / 2 then 1 else 0` has total variation `1` on
`[0, 1)`. -/
theorem eVariationOn_step_half_Ico :
    eVariationOn (fun x : ℝ ↦ if Int.fract x < 1 / 2 then (1 : ℝ) else 0)
      (Set.Ico (0 : ℝ) 1) = 1 :=
  eVariationOn_step_lt_Ico (by norm_num) (by norm_num)

private lemma integral_step_lt_Ico {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ x in Set.Ico (0 : ℝ) 1, (if Int.fract x < c then (1 : ℝ) else 0) = c := by
  have heq : Set.EqOn (fun x : ℝ ↦ if Int.fract x < c then (1 : ℝ) else 0)
      ((Set.Ico (0 : ℝ) c).indicator fun _ ↦ (1 : ℝ)) (Set.Ico (0 : ℝ) 1) := by
    intro x hx; dsimp only; rw [Int.fract_eq_self.mpr hx]
    by_cases hxc : x < c
    · have hm : x ∈ Set.Ico (0 : ℝ) c := ⟨hx.1, hxc⟩
      rw [ite_eq_left hxc, Set.indicator_of_mem hm]
    · have hnm : x ∉ Set.Ico (0 : ℝ) c := fun h ↦ hxc h.2
      rw [ite_eq_right hxc, Set.indicator_of_notMem hnm]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq,
    MeasureTheory.setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr (Set.Ico_subset_Ico_right hc1),
    MeasureTheory.setIntegral_const, Real.volume_real_Ico, sub_zero, smul_eq_mul, mul_one,
    max_eq_left hc0]

/-- Step-indicator evaluation `|S_1(1_{[0, 1/2)}({·}), √2, 0)| = 1 / 2`. -/
theorem abs_periodicBirkhoffSum_step_half_sqrt_two :
    |periodicBirkhoffSum (fun x ↦ if Int.fract x < 1 / 2 then (1 : ℝ) else 0) (Real.sqrt 2) 0 1| =
      1 / 2 := by
  rw [periodicBirkhoffSum_one, add_zero, integral_step_lt_Ico (by norm_num) (by norm_num)]
  have hsq1 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2 : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfr : Int.fract (Real.sqrt 2) = Real.sqrt 2 - 1 :=
    Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
  have hlt : Int.fract (Real.sqrt 2) < 1 / 2 := by linarith
  rw [ite_eq_left hlt]; norm_num

/-- **Counterexample to unguarded constant `1` against half-open variation `Var_{[0, 1)}(f)`**:
there exist a `1`-periodic function `f : ℝ → ℝ` of bounded variation on `[0, 1)` (namely
`f(x) = 1_{[0, 29/50)}({x})`, with `Var_{[0, 1)}(f) = 1`), an irrational rotation `α = √2`, a
continuant level `k = 1` (`q_1(√2) = 2`), and a phase `q = 17 / 100` such that
`|S_{q_1(√2)}(f, √2, 17 / 100)| = 29 / 25 > 1 = Var_{[0, 1)}(f)`. -/
theorem not_forall_abs_periodicBirkhoffSum_convDen_le_Ico :
    ∃ (f : ℝ → ℝ) (α : ℝ) (k : ℕ) (q : ℝ),
      Function.Periodic f 1 ∧
      BoundedVariationOn f (Set.Ico (0 : ℝ) 1) ∧
      Irrational α ∧
      (eVariationOn f (Set.Ico (0 : ℝ) 1)).toReal <
        |periodicBirkhoffSum f α q (convDen α k)| := by
  let f : ℝ → ℝ := fun x ↦ if Int.fract x < 29 / 50 then 1 else 0
  have hf_per : Function.Periodic f 1 := fun x ↦ by simp [f]
  have hf_var : eVariationOn f (Set.Ico (0 : ℝ) 1) = 1 :=
    eVariationOn_step_lt_Ico (by norm_num) (by norm_num)
  have hf_bv : BoundedVariationOn f (Set.Ico (0 : ℝ) 1) := by
    rw [BoundedVariationOn, hf_var]; exact ENNReal.one_ne_top
  have hsq_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_hi : Real.sqrt 2 < 14143 / 10000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14143 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq1 : convDen (Real.sqrt 2) 1 = 2 := by
    rw [convDen_one, cfPartQuotNat_def, cfPartQuot_def, cfIter_succ, cfIter_zero]
    have hfr2 : Int.fract (Real.sqrt 2) = Real.sqrt 2 - 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
    have hinv : (Real.sqrt 2 - 1)⁻¹ = Real.sqrt 2 + 1 := by
      apply inv_eq_of_mul_eq_one_right
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    have hfl : ⌊Real.sqrt 2 + 1⌋ = (2 : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [hfr2, hinv, hfl]; rfl
  refine ⟨f, Real.sqrt 2, 1, 17 / 100, hf_per, hf_bv, irrational_sqrt_two, ?_⟩
  rw [hf_var, ENNReal.toReal_one, hq1, periodicBirkhoffSum_def, smul_eq_mul,
    integral_step_lt_Ico (by norm_num) (by norm_num)]
  have hsum : (∑ n ∈ Finset.Icc (1 : ℕ) 2, f ((n : ℝ) * Real.sqrt 2 + 17 / 100)) = 0 := by
    rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by rfl, Finset.sum_pair (by decide)]
    have hfr1 : ¬ (Int.fract (Real.sqrt 2 + 17 / 100) < 29 / 50) := by
      have heq : Real.sqrt 2 + 17 / 100 = ((1 : ℤ) : ℝ) + (Real.sqrt 2 - 83 / 100) := by
        push_cast; ring
      rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      linarith
    have hfr2 : ¬ (Int.fract (2 * Real.sqrt 2 + 17 / 100) < 29 / 50) := by
      have heq : 2 * Real.sqrt 2 + 17 / 100 = ((2 : ℤ) : ℝ) + (2 * Real.sqrt 2 - 183 / 100) := by
        push_cast; ring
      rw [heq, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      linarith
    simp [f, ite_eq_right hfr1, ite_eq_right hfr2]
  rw [hsum]; norm_num

end DenjoyKoksma

end Dynamics
