module

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Basic

/-!
# Space-Time Conformable Traveling-Wave Calculus

Extends `PaperLib.Analysis.FractionalCalculus.Conformable` with partial sequential conformable
operators `conformableDerivX`, `conformableDerivT`, `iteratedConformableDerivX`, and
`iteratedConformableDerivT`, the two-exponent space-time traveling-wave coordinate
`conformableSpaceTimeWaveCoord α β ω x t = x ^ β / β + ω * (t ^ α / α)`, the $n$-th order local
fractional-power change of variables along `s ↦ c * (s ^ α / α) + d` for arbitrary real normed
spaces `E`, and mixed conformable-time / classical-space traveling-wave reduction formulas.

## Main declarations

* `FractionalCalculus.hasConformableDerivAt_rpow_div_self`,
  `FractionalCalculus.conformableDeriv_rpow_div_self`:
  conformable derivative of the normalized fractional coordinate `s ↦ s ^ α / α` equals `1` on
  `(0, ∞)` (`α ≠ 0`).
* `FractionalCalculus.conformableDerivX`, `FractionalCalculus.conformableDerivX_def`,
  `FractionalCalculus.conformableDerivT`, `FractionalCalculus.conformableDerivT_def`,
  `FractionalCalculus.iteratedConformableDerivX`,
  `FractionalCalculus.iteratedConformableDerivX_def`,
  `FractionalCalculus.iteratedConformableDerivX_zero`,
  `FractionalCalculus.iteratedConformableDerivX_one`,
  `FractionalCalculus.iteratedConformableDerivX_succ`,
  `FractionalCalculus.iteratedConformableDerivT`,
  `FractionalCalculus.iteratedConformableDerivT_def`,
  `FractionalCalculus.iteratedConformableDerivT_zero`,
  `FractionalCalculus.iteratedConformableDerivT_one`,
  `FractionalCalculus.iteratedConformableDerivT_succ`:
  partial first-order and $n$-fold sequential conformable operators in space `x` and time `t`.
* `FractionalCalculus.conformableSpaceTimeWaveCoord`,
  `FractionalCalculus.conformableSpaceTimeWaveCoord_def`,
  `FractionalCalculus.conformableSpaceTimeWaveCoord_one_right`:
  two-exponent space-time traveling-wave coordinate `x ^ β / β + ω * (t ^ α / α)` and its `β = 1`
  specialization `x + ω * (t ^ α / α)`.
* `FractionalCalculus.conformableDeriv_comp_rpow_div`,
  `FractionalCalculus.conformableDeriv_comp_rpow_div_real`,
  `FractionalCalculus.iteratedConformableDeriv_comp_rpow_div`,
  `FractionalCalculus.iteratedConformableDeriv_comp_rpow_div_real`:
  first-order and local $n$-th order fractional-power change of variables along
  `s ↦ c * (s ^ α / α) + d` for normed-space-valued and real-valued profiles.
* `FractionalCalculus.conformableDerivX_wave`, `FractionalCalculus.conformableDerivT_wave`,
  `FractionalCalculus.conformableDerivT_wave_real`,
  `FractionalCalculus.iteratedConformableDerivX_wave`,
  `FractionalCalculus.iteratedConformableDerivT_wave`,
  `FractionalCalculus.iteratedConformableDerivT_wave_real`,
  `FractionalCalculus.conformableDerivT_iteratedConformableDerivX_wave`:
  pure spatial, pure temporal, and mixed conformable traveling-wave reductions.
* `FractionalCalculus.deriv_wave_x`, `FractionalCalculus.iteratedDeriv_wave_x`,
  `FractionalCalculus.conformableDeriv_iteratedDeriv_wave_x`,
  `FractionalCalculus.conformableDeriv_iteratedDeriv_wave_x_real`,
  `FractionalCalculus.conformableDeriv_iteratedDeriv_two_wave_x`,
  `FractionalCalculus.conformableDeriv_iteratedDeriv_two_wave_x_real`,
  `FractionalCalculus.deriv_iteratedDeriv_wave_x_t`:
  classical spatial differentiation at `β = 1` and comparison between conformable and classical
  mixed time-space dispersion operators.

## References

* Sirendaoreji, *Exponential--Weierstrass type, exponential--Jacobi type and solitary type
  solutions to some conformable fractional equations*, arXiv:2011.05635 (2020) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

namespace FractionalCalculus

open Filter Set
open scoped Topology

/-! ### Partial conformable operators and space-time wave coordinate -/

section PartialOperatorsAndCoord

/-- Partial conformable derivative of order `β` with respect to the spatial variable `x`. -/
def conformableDerivX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) : E :=
  conformableDeriv β (fun x' ↦ u x' t) x

/-- Definitional unfolding of `conformableDerivX`. -/
theorem conformableDerivX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    conformableDerivX β u x t = conformableDeriv β (fun x' ↦ u x' t) x := by
  rfl

/-- Partial conformable derivative of order `α` with respect to the temporal variable `t`. -/
def conformableDerivT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) : E :=
  conformableDeriv α (fun t' ↦ u x t') t

/-- Definitional unfolding of `conformableDerivT`. -/
theorem conformableDerivT_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    conformableDerivT α u x t = conformableDeriv α (fun t' ↦ u x t') t := by
  rfl

/-- Sequential `n`-th partial conformable derivative of order `β` with respect to `x`. -/
def iteratedConformableDerivX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (β : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) : E :=
  iteratedConformableDeriv n β (fun x' ↦ u x' t) x

/-- Definitional unfolding of `iteratedConformableDerivX`. -/
theorem iteratedConformableDerivX_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (β : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    iteratedConformableDerivX n β u x t = iteratedConformableDeriv n β (fun x' ↦ u x' t) x := by
  rfl

/-- Sequential `n`-th partial conformable derivative of order `α` with respect to `t`. -/
def iteratedConformableDerivT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (α : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) : E :=
  iteratedConformableDeriv n α (fun t' ↦ u x t') t

/-- Definitional unfolding of `iteratedConformableDerivT`. -/
theorem iteratedConformableDerivT_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (α : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    iteratedConformableDerivT n α u x t = iteratedConformableDeriv n α (fun t' ↦ u x t') t := by
  rfl

/-- Zeroth spatial sequential conformable derivative reduces to pointwise evaluation. -/
@[simp, grind =]
theorem iteratedConformableDerivX_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    iteratedConformableDerivX 0 β u x t = u x t := by
  rfl

/-- Zeroth temporal sequential conformable derivative reduces to pointwise evaluation. -/
@[simp, grind =]
theorem iteratedConformableDerivT_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    iteratedConformableDerivT 0 α u x t = u x t := by
  rfl

/-- First spatial sequential conformable derivative agrees with `conformableDerivX`. -/
@[simp, grind =]
theorem iteratedConformableDerivX_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    iteratedConformableDerivX 1 β u x t = conformableDerivX β u x t := by
  rfl

/-- First temporal sequential conformable derivative agrees with `conformableDerivT`. -/
@[simp, grind =]
theorem iteratedConformableDerivT_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    iteratedConformableDerivT 1 α u x t = conformableDerivT α u x t := by
  rfl

/-- Step recurrence for `iteratedConformableDerivX` at order `n + 1`. -/
theorem iteratedConformableDerivX_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (β : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    iteratedConformableDerivX (n + 1) β u x t =
      conformableDerivX β (iteratedConformableDerivX n β u) x t :=
  congr_fun (iteratedConformableDeriv_succ n β (fun x' ↦ u x' t)) x

/-- Step recurrence for `iteratedConformableDerivT` at order `n + 1`. -/
theorem iteratedConformableDerivT_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (α : ℝ) (u : ℝ → ℝ → E) (x t : ℝ) :
    iteratedConformableDerivT (n + 1) α u x t =
      conformableDerivT α (iteratedConformableDerivT n α u) x t :=
  congr_fun (iteratedConformableDeriv_succ n α (fun t' ↦ u x t')) t

/-- Space-time conformable traveling-wave coordinate `ξ(x, t) = x ^ β / β + ω * (t ^ α / α)`. -/
def conformableSpaceTimeWaveCoord (α β ω x t : ℝ) : ℝ :=
  x ^ β / β + ω * (t ^ α / α)

/-- Definitional unfolding of `conformableSpaceTimeWaveCoord`. -/
theorem conformableSpaceTimeWaveCoord_def (α β ω x t : ℝ) :
    conformableSpaceTimeWaveCoord α β ω x t = x ^ β / β + ω * (t ^ α / α) := by
  rfl

/-- At spatial order `β = 1`, `conformableSpaceTimeWaveCoord α 1 ω x t = x + ω * (t ^ α / α)`
for every `x ∈ ℝ`. -/
@[simp, grind =]
theorem conformableSpaceTimeWaveCoord_one_right (α ω x t : ℝ) :
    conformableSpaceTimeWaveCoord α 1 ω x t = x + ω * (t ^ α / α) := by
  simp [conformableSpaceTimeWaveCoord_def]

end PartialOperatorsAndCoord

/-! ### Local fractional-power change of variables and wave reductions -/

section WaveReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For `α ≠ 0` and `t > 0`, `s ↦ s ^ α / α` has conformable derivative `1` of order `α` at `t`. -/
theorem hasConformableDerivAt_rpow_div_self {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    HasConformableDerivAt α (fun s : ℝ ↦ s ^ α / α) 1 t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ α / α) (t ^ (α - 1)) t := by
    have hpow := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α
    refine hpow.congr_deriv ?_
    field_simp [hα]
  have hc := hd.hasConformableDerivAt_real α ht
  convert hc using 1
  rw [← Real.rpow_add ht]
  simp

/-- Evaluated conformable derivative of `s ↦ s ^ α / α` at `t > 0` (`α ≠ 0`). -/
theorem conformableDeriv_rpow_div_self {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    conformableDeriv α (fun s : ℝ ↦ s ^ α / α) t = 1 :=
  (hasConformableDerivAt_rpow_div_self hα ht).conformableDeriv

private lemma hasDerivAt_affine_rpow_div {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) (c d : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * (s ^ α / α) + d) (c * t ^ (α - 1)) t := by
  have hpow := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).div_const α).const_mul c
    |>.add_const d
  refine hpow.congr_deriv ?_
  field_simp [hα]

private lemma hasConformableDerivAt_comp_affine_rpow_div {U : ℝ → E} {dU : E} {α c d t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : HasDerivAt U dU (c * (t ^ α / α) + d)) :
    HasConformableDerivAt α (fun s ↦ U (c * (s ^ α / α) + d)) (c • dU) t := by
  have hφ := hasDerivAt_affine_rpow_div hα ht c d
  have hcomp := (hU.scomp t hφ).hasConformableDerivAt α ht
  rw [smul_smul, mul_left_comm, ← Real.rpow_add ht] at hcomp
  simpa [Function.comp_def] using hcomp

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt {U : ℝ → E} {n : ℕ} {ξ₀ : ℝ}
    (hU : ContDiffAt ℝ (n + 1 : ℕ) U ξ₀) :
    HasDerivAt (iteratedDeriv n U) (iteratedDeriv (n + 1) U ξ₀) ξ₀ := by
  rw [iteratedDeriv_succ]
  have hd : DifferentiableAt ℝ (iteratedDeriv n U) ξ₀ := by
    rw [← differentiableWithinAt_univ, ← iteratedDerivWithin_univ]
    exact (contDiffWithinAt_univ.mpr hU).differentiableWithinAt_iteratedDerivWithin
      (Nat.cast_lt.mpr n.lt_succ_self) (by simp [uniqueDiffOn_univ])
  exact hd.hasDerivAt

/-- First-order fractional-power change of variables under `DifferentiableAt ℝ U`. -/
theorem conformableDeriv_comp_rpow_div {U : ℝ → E} {α c d t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : DifferentiableAt ℝ U (c * (t ^ α / α) + d)) :
    conformableDeriv α (fun s ↦ U (c * (s ^ α / α) + d)) t =
      c • deriv U (c * (t ^ α / α) + d) :=
  (hasConformableDerivAt_comp_affine_rpow_div hα ht hU.hasDerivAt).conformableDeriv

/-- Scalar specialization of `conformableDeriv_comp_rpow_div`. -/
theorem conformableDeriv_comp_rpow_div_real {U : ℝ → ℝ} {α c d t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : DifferentiableAt ℝ U (c * (t ^ α / α) + d)) :
    conformableDeriv α (fun s ↦ U (c * (s ^ α / α) + d)) t =
      c * deriv U (c * (t ^ α / α) + d) := by
  simpa [smul_eq_mul] using conformableDeriv_comp_rpow_div hα ht hU

/-- Local `n`-th order fractional-power change of variables under `ContDiffAt ℝ n U`. -/
theorem iteratedConformableDeriv_comp_rpow_div {U : ℝ → E} {n : ℕ} {α c d t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ n U (c * (t ^ α / α) + d)) :
    iteratedConformableDeriv n α (fun s ↦ U (c * (s ^ α / α) + d)) t =
      c ^ n • iteratedDeriv n U (c * (t ^ α / α) + d) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    let φ : ℝ → ℝ := fun s ↦ c * (s ^ α / α) + d
    have hφ : ContinuousAt φ t := (hasDerivAt_affine_rpow_div hα ht c d).continuousAt
    have hU' : ContDiffAt ℝ (n + 1 : ℕ) U (φ t) := hU
    have hU_n : ContDiffAt ℝ n U (φ t) := hU'.of_le (by norm_cast; omega)
    have hev_s : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ n U (φ s) :=
      hφ.eventually (hU_n.eventually (by simp))
    have heq : iteratedConformableDeriv n α (fun s ↦ U (φ s)) =ᶠ[𝓝 t]
        fun s ↦ c ^ n • iteratedDeriv n U (φ s) := by
      filter_upwards [Ioi_mem_nhds ht, hev_s] with s hs hsU using ih hs hsU
    have hdU := hasDerivAt_iteratedDeriv_of_contDiffAt hU'
    have hcomp := hasConformableDerivAt_comp_affine_rpow_div hα ht hdU
    have hdiff : ConformableDifferentiableAt α (fun s ↦ iteratedDeriv n U (φ s)) t :=
      hcomp.conformableDifferentiableAt
    rw [iteratedConformableDeriv_succ, conformableDeriv_congr_of_eventuallyEq heq ht,
      conformableDeriv_const_smul (c ^ n) hdiff, hcomp.conformableDeriv, smul_smul, ← pow_succ]

/-- Scalar specialization of `iteratedConformableDeriv_comp_rpow_div`. -/
theorem iteratedConformableDeriv_comp_rpow_div_real {U : ℝ → ℝ} {n : ℕ} {α c d t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ n U (c * (t ^ α / α) + d)) :
    iteratedConformableDeriv n α (fun s ↦ U (c * (s ^ α / α) + d)) t =
      c ^ n * iteratedDeriv n U (c * (t ^ α / α) + d) := by
  simpa [smul_eq_mul] using iteratedConformableDeriv_comp_rpow_div hα ht hU

/-- First spatial conformable derivative of
`(x', t') ↦ U (conformableSpaceTimeWaveCoord α β ω x' t')`. -/
theorem conformableDerivX_wave {U : ℝ → E} {α β ω x t : ℝ} (hβ : β ≠ 0) (hx : 0 < x)
    (hU : DifferentiableAt ℝ U (conformableSpaceTimeWaveCoord α β ω x t)) :
    conformableDerivX β (fun x' t' ↦ U (conformableSpaceTimeWaveCoord α β ω x' t')) x t =
      deriv U (conformableSpaceTimeWaveCoord α β ω x t) := by
  have hU' : DifferentiableAt ℝ U (1 * (x ^ β / β) + ω * (t ^ α / α)) := by
    simpa [conformableSpaceTimeWaveCoord_def] using hU
  simpa [conformableDerivX_def, conformableSpaceTimeWaveCoord_def] using
    conformableDeriv_comp_rpow_div hβ hx hU'

/-- First temporal conformable derivative of
`(x', t') ↦ U (conformableSpaceTimeWaveCoord α β ω x' t')`. -/
theorem conformableDerivT_wave {U : ℝ → E} {α β ω x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (conformableSpaceTimeWaveCoord α β ω x t)) :
    conformableDerivT α (fun x' t' ↦ U (conformableSpaceTimeWaveCoord α β ω x' t')) x t =
      ω • deriv U (conformableSpaceTimeWaveCoord α β ω x t) := by
  have hU' : DifferentiableAt ℝ U (ω * (t ^ α / α) + x ^ β / β) := by
    simpa [conformableSpaceTimeWaveCoord_def, add_comm] using hU
  simpa [conformableDerivT_def, conformableSpaceTimeWaveCoord_def, add_comm] using
    conformableDeriv_comp_rpow_div hα ht hU'

/-- Scalar specialization of `conformableDerivT_wave`. -/
theorem conformableDerivT_wave_real {U : ℝ → ℝ} {α β ω x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hU : DifferentiableAt ℝ U (conformableSpaceTimeWaveCoord α β ω x t)) :
    conformableDerivT α (fun x' t' ↦ U (conformableSpaceTimeWaveCoord α β ω x' t')) x t =
      ω * deriv U (conformableSpaceTimeWaveCoord α β ω x t) := by
  simpa [smul_eq_mul] using conformableDerivT_wave hα ht hU

/-- `n`-th sequential spatial conformable derivative of a traveling-wave profile under local
`ContDiffAt ℝ n U`. -/
theorem iteratedConformableDerivX_wave {U : ℝ → E} {n : ℕ} {α β ω x t : ℝ}
    (hβ : β ≠ 0) (hx : 0 < x) (hU : ContDiffAt ℝ n U (conformableSpaceTimeWaveCoord α β ω x t)) :
    iteratedConformableDerivX n β
        (fun x' t' ↦ U (conformableSpaceTimeWaveCoord α β ω x' t')) x t =
      iteratedDeriv n U (conformableSpaceTimeWaveCoord α β ω x t) := by
  have hU' : ContDiffAt ℝ n U (1 * (x ^ β / β) + ω * (t ^ α / α)) := by
    simpa [conformableSpaceTimeWaveCoord_def] using hU
  simpa [iteratedConformableDerivX_def, conformableSpaceTimeWaveCoord_def] using
    iteratedConformableDeriv_comp_rpow_div hβ hx hU'

/-- `n`-th sequential temporal conformable derivative of a traveling-wave profile under local
`ContDiffAt ℝ n U` (`x` and `β` unrestricted). -/
theorem iteratedConformableDerivT_wave {U : ℝ → E} {n : ℕ} {α β ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ n U (conformableSpaceTimeWaveCoord α β ω x t)) :
    iteratedConformableDerivT n α
        (fun x' t' ↦ U (conformableSpaceTimeWaveCoord α β ω x' t')) x t =
      ω ^ n • iteratedDeriv n U (conformableSpaceTimeWaveCoord α β ω x t) := by
  have hU' : ContDiffAt ℝ n U (ω * (t ^ α / α) + x ^ β / β) := by
    simpa [conformableSpaceTimeWaveCoord_def, add_comm] using hU
  simpa [iteratedConformableDerivT_def, conformableSpaceTimeWaveCoord_def, add_comm] using
    iteratedConformableDeriv_comp_rpow_div hα ht hU'

/-- Scalar specialization of `iteratedConformableDerivT_wave`. -/
theorem iteratedConformableDerivT_wave_real {U : ℝ → ℝ} {n : ℕ} {α β ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ n U (conformableSpaceTimeWaveCoord α β ω x t)) :
    iteratedConformableDerivT n α
        (fun x' t' ↦ U (conformableSpaceTimeWaveCoord α β ω x' t')) x t =
      ω ^ n * iteratedDeriv n U (conformableSpaceTimeWaveCoord α β ω x t) := by
  simpa [smul_eq_mul] using iteratedConformableDerivT_wave hα ht hU

/-- Mixed temporal-spatial conformable derivative `D_t^α (D_x^{n β} u)` on a traveling-wave
profile under local `ContDiffAt ℝ (n + 1) U`. -/
theorem conformableDerivT_iteratedConformableDerivX_wave {U : ℝ → E} {n : ℕ} {α β ω x t : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hU : ContDiffAt ℝ (n + 1 : ℕ) U (conformableSpaceTimeWaveCoord α β ω x t)) :
    conformableDerivT α (iteratedConformableDerivX n β
        fun x' t' ↦ U (conformableSpaceTimeWaveCoord α β ω x' t')) x t =
      ω • iteratedDeriv (n + 1) U (conformableSpaceTimeWaveCoord α β ω x t) := by
  let ψ : ℝ → ℝ := fun t' ↦ conformableSpaceTimeWaveCoord α β ω x t'
  have hψ_cont : ContinuousAt ψ t := by
    rw [show ψ = fun t' ↦ ω * (t' ^ α / α) + x ^ β / β from
      funext fun _ ↦ add_comm _ _]
    exact (hasDerivAt_affine_rpow_div hα ht ω (x ^ β / β)).continuousAt
  have hU_n : ContDiffAt ℝ n U (ψ t) := hU.of_le (by norm_cast; omega)
  have heq : (fun t' ↦ iteratedConformableDerivX n β
        (fun x' s ↦ U (conformableSpaceTimeWaveCoord α β ω x' s)) x t') =ᶠ[𝓝 t]
      fun t' ↦ iteratedDeriv n U (conformableSpaceTimeWaveCoord α β ω x t') := by
    filter_upwards [hψ_cont.eventually (hU_n.eventually (by simp))] with t' ht'
    exact iteratedConformableDerivX_wave hβ hx ht'
  rw [conformableDerivT_def, conformableDeriv_congr_of_eventuallyEq heq ht]
  exact (conformableDerivT_wave (U := iteratedDeriv n U) hα ht
    (hasDerivAt_iteratedDeriv_of_contDiffAt hU).differentiableAt).trans
    (by rw [(hasDerivAt_iteratedDeriv_of_contDiffAt hU).deriv])

/-- Classical spatial derivative of `x' ↦ U (x' + ω * (t ^ α / α))` for `x ∈ ℝ`. -/
theorem deriv_wave_x {U : ℝ → E} {α ω x t : ℝ}
    (hU : DifferentiableAt ℝ U (x + ω * (t ^ α / α))) :
    deriv (fun x' ↦ U (x' + ω * (t ^ α / α))) x = deriv U (x + ω * (t ^ α / α)) := by
  have hd : HasDerivAt (fun x' : ℝ ↦ x' + ω * (t ^ α / α)) 1 x := by
    simpa using (hasDerivAt_id x).add_const (ω * (t ^ α / α))
  have hcomp := (HasDerivAt.scomp (g₁ := U) (h := fun x' : ℝ ↦ x' + ω * (t ^ α / α)) x
    hU.hasDerivAt hd).deriv
  simpa [Function.comp_def] using hcomp

/-- `n`-th classical spatial derivative of `x' ↦ U (x' + ω * (t ^ α / α))` for `x ∈ ℝ`. -/
theorem iteratedDeriv_wave_x {U : ℝ → E} (n : ℕ) (α ω x t : ℝ) :
    iteratedDeriv n (fun x' ↦ U (x' + ω * (t ^ α / α))) x =
      iteratedDeriv n U (x + ω * (t ^ α / α)) :=
  congr_fun (iteratedDeriv_comp_add_const n U (ω * (t ^ α / α))) x

/-- Mixed conformable-time / `n`-th classical-space derivative of `U (x + ω * (t ^ α / α))` under
local `ContDiffAt ℝ (n + 1) U`. -/
theorem conformableDeriv_iteratedDeriv_wave_x {U : ℝ → E} {n : ℕ} {α ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ (n + 1 : ℕ) U (x + ω * (t ^ α / α))) :
    conformableDeriv α (fun t' ↦ iteratedDeriv n (fun x' ↦ U (x' + ω * (t' ^ α / α))) x) t =
      ω • iteratedDeriv (n + 1) U (x + ω * (t ^ α / α)) := by
  simp only [iteratedDeriv_wave_x]
  have hU' : ContDiffAt ℝ (n + 1 : ℕ) U (ω * (t ^ α / α) + x) := by rwa [add_comm (ω * _)]
  have hd := hasDerivAt_iteratedDeriv_of_contDiffAt hU'
  have hc := conformableDeriv_comp_rpow_div hα ht hd.differentiableAt
  rw [hd.deriv] at hc
  simpa [add_comm] using hc

/-- Scalar specialization of `conformableDeriv_iteratedDeriv_wave_x`. -/
theorem conformableDeriv_iteratedDeriv_wave_x_real {U : ℝ → ℝ} {n : ℕ} {α ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ (n + 1 : ℕ) U (x + ω * (t ^ α / α))) :
    conformableDeriv α (fun t' ↦ iteratedDeriv n (fun x' ↦ U (x' + ω * (t' ^ α / α))) x) t =
      ω * iteratedDeriv (n + 1) U (x + ω * (t ^ α / α)) := by
  simpa [smul_eq_mul] using conformableDeriv_iteratedDeriv_wave_x hα ht hU

/-- Mixed conformable-time / second classical-space derivative (`D_t^α u_{xx}`) of
`U (x + ω * (t ^ α / α))` under local `ContDiffAt ℝ 3 U`. -/
theorem conformableDeriv_iteratedDeriv_two_wave_x {U : ℝ → E} {α ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ 3 U (x + ω * (t ^ α / α))) :
    conformableDeriv α (fun t' ↦ iteratedDeriv 2 (fun x' ↦ U (x' + ω * (t' ^ α / α))) x) t =
      ω • iteratedDeriv 3 U (x + ω * (t ^ α / α)) :=
  conformableDeriv_iteratedDeriv_wave_x (n := 2) hα ht hU

/-- Scalar specialization of `conformableDeriv_iteratedDeriv_two_wave_x`. -/
theorem conformableDeriv_iteratedDeriv_two_wave_x_real {U : ℝ → ℝ} {α ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ 3 U (x + ω * (t ^ α / α))) :
    conformableDeriv α (fun t' ↦ iteratedDeriv 2 (fun x' ↦ U (x' + ω * (t' ^ α / α))) x) t =
      ω * iteratedDeriv 3 U (x + ω * (t ^ α / α)) := by
  simpa [smul_eq_mul] using conformableDeriv_iteratedDeriv_two_wave_x hα ht hU

/-- Mixed classical-time / `n`-th classical-space derivative (`∂_t ∂_x^n u`) of
`U (x + ω * (t ^ α / α))` for `t > 0`, carrying the explicit `t ^ (α - 1)` Jacobian factor. -/
theorem deriv_iteratedDeriv_wave_x_t {U : ℝ → E} {n : ℕ} {α ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ (n + 1 : ℕ) U (x + ω * (t ^ α / α))) :
    deriv (fun t' ↦ iteratedDeriv n (fun x' ↦ U (x' + ω * (t' ^ α / α))) x) t =
      (ω * t ^ (α - 1)) • iteratedDeriv (n + 1) U (x + ω * (t ^ α / α)) := by
  simp only [iteratedDeriv_wave_x]
  have hcoord : HasDerivAt (fun t' : ℝ ↦ x + ω * (t' ^ α / α)) (ω * t ^ (α - 1)) t := by
    have h := hasDerivAt_affine_rpow_div hα ht ω x
    simpa [add_comm] using h
  exact ((hasDerivAt_iteratedDeriv_of_contDiffAt hU).scomp t hcoord).deriv

end WaveReduction

end FractionalCalculus
