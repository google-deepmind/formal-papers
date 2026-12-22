module

public import PaperLib.Dynamics.Billiard.AngularTwist
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Discrete Jacobi Operators and Locally Maximizing Planar Billiard Orbits

This module develops two-sided orbits, exact generating-function tangent formulas, discrete Jacobi
operators and Jacobi fields, finite-segment billiard action functionals, locally maximizing orbits,
and their second-variation quadratic form characterization for `Dynamics.billiardMap` on
`Dynamics.billiardPhaseSpace`.

## Main declarations

- `Dynamics.billiardOrbit`, `Dynamics.billiardS11`, `Dynamics.billiardS12`,
  `Dynamics.billiardS22`: two-sided billiard orbits in symplectic coordinates and generating
  function second-derivative shorthands along the phase space.
- `Dynamics.fderiv_billiardMap_generating`, `Dynamics.fderiv_billiardMap_snd`,
  `Dynamics.fderiv_billiardMap_fst`, `Dynamics.jacobiOff`, `Dynamics.jacobiDiag`,
  `Dynamics.IsJacobiField`, `Dynamics.isJacobiField_of_tangentOrbit`: exact tangent map of
  `Dynamics.billiardMap` in $(p, \varphi)$ coordinates and the discrete Jacobi equation.
- `Dynamics.extendEndpoints`, `Dynamics.billiardFiniteAction`, `Dynamics.IsLocallyMaxOrbit`,
  `Dynamics.locallyMaxSet`, `Dynamics.jacobiQuadForm`,
  `Dynamics.isLocallyMaxOrbit_iff_forall_jacobiQuadForm_nonpos`,
  `Dynamics.isClosed_locallyMaxSet_in_phaseSpace`, `Dynamics.measurableSet_locallyMaxSet`:
  finite-segment billiard action, locally maximizing orbits, tridiagonal second-variation quadratic
  form characterization, invariance, relative closedness, and Borel measurability.

## References

* Misha Bialy, *Effective rigidity away from the boundary for centrally-symmetric billiards*,
  arXiv:2209.12743 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff

/-! ### Part 1: Two-sided billiard orbits and generating-derivative shorthands -/

section OrbitAndPartials

private lemma contDiff_one_deriv_of_two {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 1 (deriv h) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) h from hh)).2.2

private lemma continuous_deriv_two {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    Continuous (deriv (deriv h)) :=
  (contDiff_succ_iff_deriv.mp
    (show ContDiff ℝ (0 + 1) (deriv h) from contDiff_one_deriv_of_two hh)).2.2.continuous

private lemma hasDerivAt_jet_of_two {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (x : ℝ) :
    HasDerivAt h (deriv h x) x ∧ HasDerivAt (deriv h) (deriv (deriv h) x) x :=
  ⟨((hh.differentiable two_ne_zero) x).hasDerivAt,
    (((contDiff_one_deriv_of_two hh).differentiable one_ne_zero) x).hasDerivAt⟩

private lemma periodic_deriv_of_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : Periodic f (2 * Real.pi)) : Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  have hd : HasDerivAt (fun u : ℝ ↦ f (u + 2 * Real.pi)) (deriv f (x + 2 * Real.pi)) x :=
    (((hf.differentiable one_ne_zero) (x + 2 * Real.pi)).hasDerivAt).comp_add_const x (2 * Real.pi)
  rw [show (fun u : ℝ ↦ f (u + 2 * Real.pi)) = f from funext hper] at hd
  exact hd.unique ((hf.differentiable one_ne_zero) x).hasDerivAt

/-- Two-sided orbit $z_n = T_h^n(z)$ of the planar Birkhoff billiard map in symplectic coordinates:
$(T_h)^n(z)$ for $n \ge 0$ and $(T_h^{-1})^{-n}(z)$ for $n < 0$. -/
noncomputable def billiardOrbit (h : ℝ → ℝ) (z : ℝ × ℝ) (n : ℤ) : ℝ × ℝ :=
  if 0 ≤ n then (billiardMap h)^[n.toNat] z else (billiardMapInv h)^[(-n).toNat] z

lemma billiardOrbit_def (h : ℝ → ℝ) (z : ℝ × ℝ) (n : ℤ) :
    billiardOrbit h z n =
      if 0 ≤ n then (billiardMap h)^[n.toNat] z else (billiardMapInv h)^[(-n).toNat] z := rfl

@[simp, grind =]
lemma billiardOrbit_zero (h : ℝ → ℝ) (z : ℝ × ℝ) : billiardOrbit h z 0 = z := by
  simp [billiardOrbit_def]

@[simp]
lemma billiardOrbit_natCast (h : ℝ → ℝ) (z : ℝ × ℝ) (k : ℕ) :
    billiardOrbit h z k = (billiardMap h)^[k] z := by simp [billiardOrbit_def]

@[simp]
lemma billiardOrbit_neg_natCast (h : ℝ → ℝ) (z : ℝ × ℝ) (k : ℕ) :
    billiardOrbit h z (-(k : ℤ)) = (billiardMapInv h)^[k] z := by
  rcases k with _ | m <;> [simp; (rw [billiardOrbit_def]; split_ifs <;> [omega; simp])]

private lemma iterate_billiardMap_mem_phaseSpace {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (k : ℕ) :
    (billiardMap h)^[k] z ∈ billiardPhaseSpace h := by
  induction k with
  | zero => exact hz
  | succ k ih => rw [Function.iterate_succ_apply']; exact (bijOn_billiardMap hh hper hρ).mapsTo ih

private lemma iterate_billiardMapInv_mem_phaseSpace {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (k : ℕ) :
    (billiardMapInv h)^[k] z ∈ billiardPhaseSpace h := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    rw [Function.iterate_succ_apply']; exact (bijOn_billiardMapInv hh hper hρ).mapsTo ih

/-- Every point along a two-sided billiard orbit starting in `Dynamics.billiardPhaseSpace` remains
in `Dynamics.billiardPhaseSpace`. -/
theorem billiardOrbit_mem_phaseSpace {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (n : ℤ) :
    billiardOrbit h z n ∈ billiardPhaseSpace h := by
  rw [billiardOrbit_def]; split_ifs
  · exact iterate_billiardMap_mem_phaseSpace hh hper hρ hz n.toNat
  · exact iterate_billiardMapInv_mem_phaseSpace hh hper hρ hz (-n).toNat

/-- Forward step identity `billiardOrbit h z (n + 1) = billiardMap h (billiardOrbit h z n)` on
`Dynamics.billiardPhaseSpace`. -/
theorem billiardOrbit_add_one {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (n : ℤ) :
    billiardOrbit h z (n + 1) = billiardMap h (billiardOrbit h z n) := by
  rcases Int.lt_trichotomy n (-1) with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 2 : ℕ) : ℤ) := ⟨(-n - 2).toNat, by omega⟩
    rw [show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by omega, billiardOrbit_neg_natCast,
      billiardOrbit_neg_natCast, show k + 2 = (k + 1) + 1 from rfl,
      Function.iterate_succ_apply' (billiardMapInv h) (k + 1)]
    exact (billiardMap_billiardMapInv hh hper hρ
      (iterate_billiardMapInv_mem_phaseSpace hh hper hρ hz (k + 1))).symm
  · rw [show (-1 : ℤ) + 1 = 0 by ring, billiardOrbit_zero,
      show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, billiardOrbit_neg_natCast]
    exact (billiardMap_billiardMapInv hh hper hρ hz).symm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    rw [← Nat.cast_add_one, billiardOrbit_natCast, billiardOrbit_natCast,
      Function.iterate_succ_apply']

/-- Backward step identity `billiardOrbit h z (n - 1) = billiardMapInv h (billiardOrbit h z n)` on
`Dynamics.billiardPhaseSpace`. -/
theorem billiardOrbit_sub_one {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (n : ℤ) :
    billiardOrbit h z (n - 1) = billiardMapInv h (billiardOrbit h z n) := by
  have hstep := billiardOrbit_add_one hh hper hρ hz (n - 1)
  rw [sub_add_cancel] at hstep
  rw [hstep, billiardMapInv_billiardMap hh hper hρ
    (billiardOrbit_mem_phaseSpace hh hper hρ hz (n - 1))]

/-- Shift identity `billiardOrbit h (billiardMap h z) n = billiardOrbit h z (n + 1)` on
`Dynamics.billiardPhaseSpace`. -/
theorem billiardOrbit_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (n : ℤ) :
    billiardOrbit h (billiardMap h z) n = billiardOrbit h z (n + 1) := by
  have hTz : billiardMap h z ∈ billiardPhaseSpace h := (bijOn_billiardMap hh hper hρ).mapsTo hz
  induction n using Int.induction_on with
  | zero => simpa using (billiardOrbit_add_one hh hper hρ hz 0).symm
  | succ k ih =>
    rw [billiardOrbit_add_one hh hper hρ hTz k, ih,
      ← billiardOrbit_add_one hh hper hρ hz ((k : ℤ) + 1)]
  | pred k ih =>
    rw [billiardOrbit_sub_one hh hper hρ hTz (-(k : ℤ)), ih,
      show -(k : ℤ) - 1 + 1 = -(k : ℤ) + 1 - 1 by ring,
      billiardOrbit_sub_one hh hper hρ hz (-(k : ℤ) + 1)]

/-- Backward shift identity `billiardOrbit h (billiardMapInv h z) n = billiardOrbit h z (n - 1)` on
`Dynamics.billiardPhaseSpace`. -/
theorem billiardOrbit_billiardMapInv {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (n : ℤ) :
    billiardOrbit h (billiardMapInv h z) n = billiardOrbit h z (n - 1) := by
  have h1 := billiardOrbit_billiardMap hh hper hρ ((bijOn_billiardMapInv hh hper hρ).mapsTo hz)
    (n - 1)
  rw [billiardMap_billiardMapInv hh hper hρ hz, sub_add_cancel] at h1; exact h1.symm

/-- Flow cocycle identity `billiardOrbit h (billiardOrbit h z m) n = billiardOrbit h z (m + n)` on
`Dynamics.billiardPhaseSpace`. -/
theorem billiardOrbit_add {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (m n : ℤ) :
    billiardOrbit h (billiardOrbit h z m) n = billiardOrbit h z (m + n) := by
  have hzm := billiardOrbit_mem_phaseSpace hh hper hρ hz m
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [billiardOrbit_add_one hh hper hρ hzm k, ih, ← add_assoc,
      ← billiardOrbit_add_one hh hper hρ hz (m + k)]
  | pred k ih =>
    rw [billiardOrbit_sub_one hh hper hρ hzm (-(k : ℤ)), ih,
      show m + (-(k : ℤ) - 1) = m + -(k : ℤ) - 1 by ring,
      ← billiardOrbit_sub_one hh hper hρ hz (m + -(k : ℤ))]

/-- Exact $2\pi$-equivariance of `Dynamics.billiardOrbit` for any $2\pi$-periodic $C^1$ support
function $h$. -/
theorem billiardOrbit_add_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : Periodic h (2 * Real.pi)) (p φ : ℝ) (n : ℤ) :
    billiardOrbit h (p, φ + 2 * Real.pi) n =
      ((billiardOrbit h (p, φ) n).1, (billiardOrbit h (p, φ) n).2 + 2 * Real.pi) := by
  rw [billiardOrbit_def, billiardOrbit_def]; split_ifs
  · induction n.toNat with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        billiardMap_add_two_pi hh hper]
  · induction (-n).toNat with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        billiardMapInv_add_two_pi hh hper]

/-- $C^1$ smoothness of `z ↦ billiardOrbit h z n` on `Dynamics.billiardPhaseSpace`. -/
theorem contDiffOn_billiardOrbit {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (n : ℤ) :
    ContDiffOn ℝ 1 (fun z ↦ billiardOrbit h z n) (billiardPhaseSpace h) := by
  have heq : (fun z ↦ billiardOrbit h z n) =
      if 0 ≤ n then (billiardMap h)^[n.toNat] else (billiardMapInv h)^[(-n).toNat] := by
    funext z; rw [billiardOrbit_def]; split_ifs <;> rfl
  rw [heq]; split_ifs
  · induction n.toNat with
    | zero => exact contDiffOn_id
    | succ k ih =>
      exact Function.iterate_succ' _ _ ▸ (contDiffOn_billiardMap hh hρ).comp ih fun z hz ↦
        iterate_billiardMap_mem_phaseSpace hh hper hρ hz k
  · induction (-n).toNat with
    | zero => exact contDiffOn_id
    | succ k ih =>
      exact Function.iterate_succ' _ _ ▸ (contDiffOn_billiardMapInv hh hper hρ).comp ih fun z hz ↦
        iterate_billiardMapInv_mem_phaseSpace hh hper hρ hz k

/-- Continuity of `z ↦ billiardOrbit h z n` on `Dynamics.billiardPhaseSpace`. -/
theorem continuousOn_billiardOrbit {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (n : ℤ) :
    ContinuousOn (fun z ↦ billiardOrbit h z n) (billiardPhaseSpace h) :=
  (contDiffOn_billiardOrbit hh hper hρ n).continuousOn

/-- Second partial derivative $S_{11}(\varphi, \varphi_1)$ evaluated at $z = (p, \varphi)$ via
$q = \Phi_h^{-1}(z)$. -/
noncomputable def billiardS11 (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  bmS11 (h (angularOfSymplectic h z).1) (deriv h (angularOfSymplectic h z).1)
    (deriv (deriv h) (angularOfSymplectic h z).1) (angularOfSymplectic h z).2

lemma billiardS11_def (h : ℝ → ℝ) (z : ℝ × ℝ) : billiardS11 h z =
    bmS11 (h (angularOfSymplectic h z).1) (deriv h (angularOfSymplectic h z).1)
      (deriv (deriv h) (angularOfSymplectic h z).1) (angularOfSymplectic h z).2 := rfl

lemma billiardS11_apply (h : ℝ → ℝ) (z : ℝ × ℝ) : billiardS11 h z =
    bmS11 (h (angularOfSymplectic h z).1) (deriv h (angularOfSymplectic h z).1)
      (deriv (deriv h) (angularOfSymplectic h z).1) (angularOfSymplectic h z).2 := rfl

/-- Mixed second partial derivative $S_{12}(\varphi, \varphi_1)$ evaluated at $z = (p, \varphi)$
via $q = \Phi_h^{-1}(z)$. -/
noncomputable def billiardS12 (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  bmS12 (h (angularOfSymplectic h z).1) (deriv (deriv h) (angularOfSymplectic h z).1)
    (angularOfSymplectic h z).2

lemma billiardS12_def (h : ℝ → ℝ) (z : ℝ × ℝ) : billiardS12 h z =
    bmS12 (h (angularOfSymplectic h z).1) (deriv (deriv h) (angularOfSymplectic h z).1)
      (angularOfSymplectic h z).2 := rfl

lemma billiardS12_apply (h : ℝ → ℝ) (z : ℝ × ℝ) : billiardS12 h z =
    bmS12 (h (angularOfSymplectic h z).1) (deriv (deriv h) (angularOfSymplectic h z).1)
      (angularOfSymplectic h z).2 := rfl

/-- Second partial derivative $S_{22}(\varphi, \varphi_1)$ evaluated at $z = (p, \varphi)$ via
$q = \Phi_h^{-1}(z)$. -/
noncomputable def billiardS22 (h : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  bmS22 (h (angularOfSymplectic h z).1) (deriv h (angularOfSymplectic h z).1)
    (deriv (deriv h) (angularOfSymplectic h z).1) (angularOfSymplectic h z).2

lemma billiardS22_def (h : ℝ → ℝ) (z : ℝ × ℝ) : billiardS22 h z =
    bmS22 (h (angularOfSymplectic h z).1) (deriv h (angularOfSymplectic h z).1)
      (deriv (deriv h) (angularOfSymplectic h z).1) (angularOfSymplectic h z).2 := rfl

lemma billiardS22_apply (h : ℝ → ℝ) (z : ℝ × ℝ) : billiardS22 h z =
    bmS22 (h (angularOfSymplectic h z).1) (deriv h (angularOfSymplectic h z).1)
      (deriv (deriv h) (angularOfSymplectic h z).1) (angularOfSymplectic h z).2 := rfl

private lemma angularOfSymplectic_add_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hper : Periodic h (2 * Real.pi)) (p φ : ℝ) :
    angularOfSymplectic h (p, φ + 2 * Real.pi) =
      ((angularOfSymplectic h (p, φ)).1 + 2 * Real.pi, (angularOfSymplectic h (p, φ)).2) := by
  have hdper := periodic_deriv_of_one hh hper
  have hpred : (fun δ : ℝ ↦ δ ∈ Ioo 0 Real.pi ∧
      bmMomentumP (h (φ + 2 * Real.pi + δ)) (deriv h (φ + 2 * Real.pi + δ)) δ = p) =
      (fun δ : ℝ ↦ δ ∈ Ioo 0 Real.pi ∧ bmMomentumP (h (φ + δ)) (deriv h (φ + δ)) δ = p) := by
    ext δ
    rw [show φ + 2 * Real.pi + δ = (φ + δ) + 2 * Real.pi by ring, hper (φ + δ), hdper (φ + δ)]
  rw [angularOfSymplectic_def, angularOfSymplectic_def]; dsimp only
  have hcongr : (∃ δ, δ ∈ Ioo 0 Real.pi ∧
      bmMomentumP (h (φ + 2 * Real.pi + δ)) (deriv h (φ + 2 * Real.pi + δ)) δ = p) ↔
      (∃ δ, δ ∈ Ioo 0 Real.pi ∧ bmMomentumP (h (φ + δ)) (deriv h (φ + δ)) δ = p) := by
    simp_rw [hpred]
  by_cases hex : ∃ δ, δ ∈ Ioo 0 Real.pi ∧ bmMomentumP (h (φ + δ)) (deriv h (φ + δ)) δ = p
  · have hex' := hcongr.mpr hex
    rw [dite_eq_left_of_eq_true (eq_true hex'), dite_eq_left_of_eq_true (eq_true hex)]
    have hchoose : Classical.choose hex' = Classical.choose hex := by simp_rw [hpred]
    rw [hchoose]; ext <;> [ (dsimp only; ring); rfl ]
  · have hex' : ¬ ∃ δ, δ ∈ Ioo 0 Real.pi ∧
        bmMomentumP (h (φ + 2 * Real.pi + δ)) (deriv h (φ + 2 * Real.pi + δ)) δ = p :=
      fun h1 ↦ hex (hcongr.mp h1)
    rw [dite_eq_right_of_eq_false (eq_false hex'), dite_eq_right_of_eq_false (eq_false hex)]

private lemma jet_periodic_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) :
    Periodic (deriv h) (2 * Real.pi) ∧ Periodic (deriv (deriv h)) (2 * Real.pi) := by
  have hd := periodic_deriv_of_one (hh.of_le one_le_two) hper
  exact ⟨hd, periodic_deriv_of_one (contDiff_one_deriv_of_two hh) hd⟩

/-- $2\pi$-periodicity of `Dynamics.billiardS11` in the angle coordinate. -/
theorem billiardS11_add_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (p φ : ℝ) :
    billiardS11 h (p, φ + 2 * Real.pi) = billiardS11 h (p, φ) := by
  obtain ⟨hd, hdd⟩ := jet_periodic_two_pi hh hper
  rw [billiardS11_apply, angularOfSymplectic_add_two_pi (hh.of_le one_le_two) hper,
    hper, hd, hdd, billiardS11_apply]

/-- $2\pi$-periodicity of `Dynamics.billiardS12` in the angle coordinate. -/
theorem billiardS12_add_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (p φ : ℝ) :
    billiardS12 h (p, φ + 2 * Real.pi) = billiardS12 h (p, φ) := by
  obtain ⟨_, hdd⟩ := jet_periodic_two_pi hh hper
  rw [billiardS12_apply, angularOfSymplectic_add_two_pi (hh.of_le one_le_two) hper,
    hper, hdd, billiardS12_apply]

/-- $2\pi$-periodicity of `Dynamics.billiardS22` in the angle coordinate. -/
theorem billiardS22_add_two_pi {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (p φ : ℝ) :
    billiardS22 h (p, φ + 2 * Real.pi) = billiardS22 h (p, φ) := by
  obtain ⟨hd, hdd⟩ := jet_periodic_two_pi hh hper
  rw [billiardS22_apply, angularOfSymplectic_add_two_pi (hh.of_le one_le_two) hper,
    hper, hd, hdd, billiardS22_apply]

/-- Continuity of `Dynamics.billiardS11` on `Dynamics.billiardPhaseSpace`. -/
theorem continuousOn_billiardS11 {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    ContinuousOn (billiardS11 h) (billiardPhaseSpace h) := by
  have hc0 := hh.continuous; have hc1 := (contDiff_one_deriv_of_two hh).continuous
  have hc2 := continuous_deriv_two hh
  have hF : Continuous fun q : ℝ × ℝ ↦
      1 / 2 * (deriv (deriv h) q.1 - h q.1) * Real.sin q.2 - deriv h q.1 * Real.cos q.2 := by
    fun_prop
  exact hF.comp_continuousOn (contDiffOn_angularOfSymplectic hh hρ).continuousOn

/-- Continuity of `Dynamics.billiardS12` on `Dynamics.billiardPhaseSpace`. -/
theorem continuousOn_billiardS12 {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    ContinuousOn (billiardS12 h) (billiardPhaseSpace h) := by
  have hc0 := hh.continuous; have hc2 := continuous_deriv_two hh
  have hF : Continuous fun q : ℝ × ℝ ↦
      1 / 2 * (h q.1 + deriv (deriv h) q.1) * Real.sin q.2 := by fun_prop
  exact hF.comp_continuousOn (contDiffOn_angularOfSymplectic hh hρ).continuousOn

/-- Continuity of `Dynamics.billiardS22` on `Dynamics.billiardPhaseSpace`. -/
theorem continuousOn_billiardS22 {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    ContinuousOn (billiardS22 h) (billiardPhaseSpace h) := by
  have hc0 := hh.continuous; have hc1 := (contDiff_one_deriv_of_two hh).continuous
  have hc2 := continuous_deriv_two hh
  have hF : Continuous fun q : ℝ × ℝ ↦
      1 / 2 * (deriv (deriv h) q.1 - h q.1) * Real.sin q.2 + deriv h q.1 * Real.cos q.2 := by
    fun_prop
  exact hF.comp_continuousOn (contDiffOn_angularOfSymplectic hh hρ).continuousOn

/-- Strict twist positivity `0 < billiardS12 h z` on `Dynamics.billiardPhaseSpace`. -/
theorem billiardS12_pos {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) :
    0 < billiardS12 h z := by
  obtain ⟨hq, _⟩ := angularToSymplectic_angularOfSymplectic hh hρ hz
  rw [billiardS12_apply]
  exact bmS12_pos (hρ _) (Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2)

/-- Sum of second partial derivatives at $z$:
$S_{11}(z) + 2 S_{12}(z) + S_{22}(z) = 2 h''(\psi) \sin \delta$, where
$(\psi, \delta) = \Phi_h^{-1}(z)$. -/
theorem billiardS11_add_two_mul_billiardS12_add_billiardS22 (h : ℝ → ℝ) (z : ℝ × ℝ) :
    billiardS11 h z + 2 * billiardS12 h z + billiardS22 h z =
      2 * deriv (deriv h) (angularOfSymplectic h z).1 * Real.sin (angularOfSymplectic h z).2 := by
  simp only [billiardS11_apply, billiardS12_apply, billiardS22_apply]
  exact bmS11_add_two_mul_bmS12_add_bmS22 _ _ _ _

private lemma bmPsi_bmDelta_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) :
    bmPsi z.2 (billiardMap h z).2 = (angularOfSymplectic h z).1 ∧
      bmDelta z.2 (billiardMap h z).2 = (angularOfSymplectic h z).2 := by
  obtain ⟨_, hqz⟩ := angularToSymplectic_angularOfSymplectic hh hρ hz
  have hφ : z.2 = (angularOfSymplectic h z).1 - (angularOfSymplectic h z).2 := by
    simpa [angularToSymplectic_apply] using (congrArg Prod.snd hqz).symm
  have hφ₁ : (billiardMap h z).2 = (angularOfSymplectic h z).1 + (angularOfSymplectic h z).2 := rfl
  exact ⟨by rw [bmPsi_apply, hφ, hφ₁]; ring, by rw [bmDelta_apply, hφ, hφ₁]; ring⟩

end OrbitAndPartials

/-! ### Part 2: Tangent map of `billiardMap` and discrete Jacobi equation -/

section TangentAndJacobi

/-- Exact generating-function differential equations for `fderiv ℝ (billiardMap h) z`: for
$z \in \text{billiardPhaseSpace } h$, $v = (\delta p, \delta \varphi)$, and
$(\delta p_1, \delta \varphi_1) = DT_h(z)(v)$, one has
$\delta p = -S_{11}(z)\,\delta \varphi - S_{12}(z)\,\delta \varphi_1$ and
$\delta p_1 = S_{12}(z)\,\delta \varphi + S_{22}(z)\,\delta \varphi_1$. -/
theorem fderiv_billiardMap_generating {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h)
    (v : ℝ × ℝ) :
    v.1 = -billiardS11 h z * v.2 - billiardS12 h z * (fderiv ℝ (billiardMap h) z v).2 ∧
      (fderiv ℝ (billiardMap h) z v).1 =
        billiardS12 h z * v.2 + billiardS22 h z * (fderiv ℝ (billiardMap h) z v).2 := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hopen := isOpen_billiardPhaseSpace hh.continuous
  have hdiff_T : DifferentiableAt ℝ (billiardMap h) z :=
    ((contDiffOn_billiardMap hh hρ).contDiffAt (hopen.mem_nhds hz)).differentiableAt one_ne_zero
  set γ : ℝ → ℝ × ℝ := fun t ↦ z + t • v
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ_deriv : HasDerivAt γ v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z).congr_deriv (one_smul ℝ v)
  set w := fderiv ℝ (billiardMap h) z v
  have hT_at_γ0 : HasFDerivAt (billiardMap h) (fderiv ℝ (billiardMap h) z) (γ 0) := by
    rw [hγ0]; exact hdiff_T.hasFDerivAt
  have hTγ_deriv : HasDerivAt (fun t ↦ billiardMap h (γ t)) w 0 :=
    hT_at_γ0.comp_hasDerivAt 0 hγ_deriv
  have hγ1 : HasDerivAt (fun t ↦ (γ t).1) v.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  have hγ2 : HasDerivAt (fun t ↦ (γ t).2) v.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  have hTγ1 : HasDerivAt (fun t ↦ (billiardMap h (γ t)).1) w.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hTγ_deriv
  have hTγ2 : HasDerivAt (fun t ↦ (billiardMap h (γ t)).2) w.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hTγ_deriv
  set ψ : ℝ → ℝ := fun t ↦ bmPsi (γ t).2 (billiardMap h (γ t)).2
  set δ : ℝ → ℝ := fun t ↦ bmDelta (γ t).2 (billiardMap h (γ t)).2
  obtain ⟨hψ0, hδ0⟩ := bmPsi_bmDelta_billiardMap hh hρ hz
  have hψ_at0 : ψ 0 = (angularOfSymplectic h z).1 := by dsimp only [ψ]; rw [hγ0, hψ0]
  have hδ_at0 : δ 0 = (angularOfSymplectic h z).2 := by dsimp only [δ]; rw [hγ0, hδ0]
  have hψ_deriv : HasDerivAt ψ ((v.2 + w.2) / 2) 0 := (hγ2.add hTγ2).div_const 2
  have hδ_deriv : HasDerivAt δ ((w.2 - v.2) / 2) 0 := (hTγ2.sub hγ2).div_const 2
  obtain ⟨hd0, hd1⟩ := hasDerivAt_jet_of_two hh (angularOfSymplectic h z).1
  rw [← hψ_at0] at hd0 hd1
  have hhψ := hd0.comp 0 hψ_deriv; have hdhψ := hd1.comp 0 hψ_deriv
  have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ billiardPhaseSpace h :=
    hγ_deriv.continuousAt.tendsto (hγ0.symm ▸ hopen.mem_nhds hz)
  have hev_p : (fun t ↦ (γ t).1) =ᶠ[𝓝 0]
      fun t ↦ h (ψ t) * Real.cos (δ t) - deriv h (ψ t) * Real.sin (δ t) := by
    filter_upwards [hnhds] with t ht
    obtain ⟨_, hp_eq, _⟩ := billiardMap_generating_relations hh hρ ht
    rw [hp_eq, deriv_fst_bialyMironovGenFunc hh1, neg_neg, bmMomentumP_apply]
  have hev_p1 : (fun t ↦ (billiardMap h (γ t)).1) =ᶠ[𝓝 0]
      fun t ↦ h (ψ t) * Real.cos (δ t) + deriv h (ψ t) * Real.sin (δ t) := by
    filter_upwards [hnhds] with t ht
    obtain ⟨_, _, hp1_eq⟩ := billiardMap_generating_relations hh hρ ht
    rw [hp1_eq, deriv_snd_bialyMironovGenFunc hh1, bmMomentumPPrime_apply]
  have hv1_eq := (hγ1.congr_of_eventuallyEq hev_p.symm).unique
    ((hhψ.mul hδ_deriv.cos).sub (hdhψ.mul hδ_deriv.sin))
  have hw1_eq := (hTγ1.congr_of_eventuallyEq hev_p1.symm).unique
    ((hhψ.mul hδ_deriv.cos).add (hdhψ.mul hδ_deriv.sin))
  dsimp only [Function.comp_def] at hv1_eq hw1_eq; rw [hψ_at0, hδ_at0] at hv1_eq hw1_eq
  exact ⟨by rw [hv1_eq, billiardS11_apply, billiardS12_apply, bmS11_apply, bmS12_apply]; ring,
    by rw [hw1_eq, billiardS12_apply, billiardS22_apply, bmS12_apply, bmS22_apply]; ring⟩

/-- Explicit formula for the second component $\delta \varphi_1$ of `fderiv ℝ (billiardMap h) z v`
on `Dynamics.billiardPhaseSpace`. -/
theorem fderiv_billiardMap_snd {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h)
    (v : ℝ × ℝ) :
    (fderiv ℝ (billiardMap h) z v).2 = -(v.1 + billiardS11 h z * v.2) / billiardS12 h z := by
  have h1 := (fderiv_billiardMap_generating hh hρ hz v).1
  have hne : billiardS12 h z ≠ 0 := (billiardS12_pos hh hρ hz).ne'
  rw [eq_div_iff hne]; linarith

/-- Explicit formula for the first component $\delta p_1$ of `fderiv ℝ (billiardMap h) z v` on
`Dynamics.billiardPhaseSpace`. -/
theorem fderiv_billiardMap_fst {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h)
    (v : ℝ × ℝ) :
    (fderiv ℝ (billiardMap h) z v).1 =
      billiardS12 h z * v.2 + billiardS22 h z * (fderiv ℝ (billiardMap h) z v).2 :=
  (fderiv_billiardMap_generating hh hρ hz v).2

/-- Off-diagonal coefficient $b_n = S_{12}(z_n)$ of the discrete Jacobi operator along the orbit of
$z$. -/
noncomputable def jacobiOff (h : ℝ → ℝ) (z : ℝ × ℝ) (n : ℤ) : ℝ :=
  billiardS12 h (billiardOrbit h z n)

lemma jacobiOff_def (h : ℝ → ℝ) (z : ℝ × ℝ) (n : ℤ) :
    jacobiOff h z n = billiardS12 h (billiardOrbit h z n) := rfl

lemma jacobiOff_apply (h : ℝ → ℝ) (z : ℝ × ℝ) (n : ℤ) :
    jacobiOff h z n = billiardS12 h (billiardOrbit h z n) := rfl

/-- Strict positivity $b_n > 0$ of `Dynamics.jacobiOff` along any orbit in
`Dynamics.billiardPhaseSpace`. -/
theorem jacobiOff_pos {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (n : ℤ) : 0 < jacobiOff h z n :=
  billiardS12_pos hh hρ (billiardOrbit_mem_phaseSpace hh hper hρ hz n)

/-- Diagonal coefficient $a_n = S_{22}(z_{n-1}) + S_{11}(z_n)$ of the discrete Jacobi operator
along the orbit of $z$. -/
noncomputable def jacobiDiag (h : ℝ → ℝ) (z : ℝ × ℝ) (n : ℤ) : ℝ :=
  billiardS22 h (billiardOrbit h z (n - 1)) + billiardS11 h (billiardOrbit h z n)

lemma jacobiDiag_def (h : ℝ → ℝ) (z : ℝ × ℝ) (n : ℤ) : jacobiDiag h z n =
    billiardS22 h (billiardOrbit h z (n - 1)) + billiardS11 h (billiardOrbit h z n) := rfl

lemma jacobiDiag_apply (h : ℝ → ℝ) (z : ℝ × ℝ) (n : ℤ) : jacobiDiag h z n =
    billiardS22 h (billiardOrbit h z (n - 1)) + billiardS11 h (billiardOrbit h z n) := rfl

/-- A sequence $u : \mathbb{Z} \to \mathbb{R}$ is a discrete Jacobi field along the billiard orbit
of $z$ if $b_{n-1} u_{n-1} + a_n u_n + b_n u_{n+1} = 0$ for all $n \in \mathbb{Z}$. -/
def IsJacobiField (h : ℝ → ℝ) (z : ℝ × ℝ) (u : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, jacobiOff h z (n - 1) * u (n - 1) + jacobiDiag h z n * u n +
    jacobiOff h z n * u (n + 1) = 0

lemma isJacobiField_def (h : ℝ → ℝ) (z : ℝ × ℝ) (u : ℤ → ℝ) :
    IsJacobiField h z u = ∀ n : ℤ, jacobiOff h z (n - 1) * u (n - 1) +
      jacobiDiag h z n * u n + jacobiOff h z n * u (n + 1) = 0 := rfl

lemma isJacobiField_iff {h : ℝ → ℝ} {z : ℝ × ℝ} {u : ℤ → ℝ} :
    IsJacobiField h z u ↔ ∀ n : ℤ, jacobiOff h z (n - 1) * u (n - 1) +
      jacobiDiag h z n * u n + jacobiOff h z n * u (n + 1) = 0 := Iff.rfl

/-- Along any invariant tangent field $V_{n+1} = DT_h(z_n)(V_n)$ over an orbit in
`Dynamics.billiardPhaseSpace`, the angle variation $u_n = (V_n)_2$ satisfies the discrete Jacobi
equation `Dynamics.IsJacobiField`. -/
theorem isJacobiField_of_tangentOrbit {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) {V : ℤ → ℝ × ℝ}
    (hV : ∀ n : ℤ, V (n + 1) = fderiv ℝ (billiardMap h) (billiardOrbit h z n) (V n)) :
    IsJacobiField h z (fun n ↦ (V n).2) := fun n ↦ by
  have hprev := (fderiv_billiardMap_generating hh hρ
    (billiardOrbit_mem_phaseSpace hh hper hρ hz (n - 1)) (V (n - 1))).2
  have hstep_prev : V n = fderiv ℝ (billiardMap h) (billiardOrbit h z (n - 1)) (V (n - 1)) := by
    simpa [sub_add_cancel] using hV (n - 1)
  have hcurr := (fderiv_billiardMap_generating hh hρ
    (billiardOrbit_mem_phaseSpace hh hper hρ hz n) (V n)).1
  rw [← hstep_prev] at hprev; rw [← hV n] at hcurr
  simp only [jacobiOff_apply, jacobiDiag_apply]; linarith

end TangentAndJacobi

/-! ### Part 3: Finite action functional, local maximality, and second variation -/

section ActionAndMaximality

/-- Extend an interior configuration $x : \mathrm{Fin}\, K \to \mathbb{R}$ by fixed boundary angles
$\varphi_L$ at index $0$ and $\varphi_R$ at index $K + 1$. -/
def extendEndpoints (φL φR : ℝ) {K : ℕ} (x : Fin K → ℝ) (j : Fin (K + 2)) : ℝ :=
  if h0 : (j : ℕ) = 0 then φL else if hK : (j : ℕ) = K + 1 then φR else x ⟨(j : ℕ) - 1, by omega⟩

lemma extendEndpoints_def (φL φR : ℝ) {K : ℕ} (x : Fin K → ℝ) (j : Fin (K + 2)) :
    extendEndpoints φL φR x j = if h0 : (j : ℕ) = 0 then φL
      else if hK : (j : ℕ) = K + 1 then φR else x ⟨(j : ℕ) - 1, by omega⟩ := rfl

@[simp, grind =] lemma extendEndpoints_zero (φL φR : ℝ) {K : ℕ} (x : Fin K → ℝ) :
    extendEndpoints φL φR x 0 = φL := by simp [extendEndpoints_def]

@[simp, grind =] lemma extendEndpoints_last (φL φR : ℝ) {K : ℕ} (x : Fin K → ℝ) :
    extendEndpoints φL φR x (Fin.last (K + 1)) = φR := by simp [extendEndpoints_def]

@[simp, grind =] lemma extendEndpoints_succ_castSucc (φL φR : ℝ) {K : ℕ} (x : Fin K → ℝ)
    (i : Fin K) : extendEndpoints φL φR x (Fin.castSucc i).succ = x i := by
  rw [extendEndpoints_def]; split_ifs with h0 hK
  · simp at h0
  · simp [Fin.val_castSucc] at hK; omega
  · simp [Fin.val_castSucc]

private lemma extendEndpoints_zero_vec {K : ℕ} (j : Fin (K + 2)) :
    extendEndpoints 0 0 (0 : Fin K → ℝ) j = 0 := by rw [extendEndpoints_def]; split_ifs <;> rfl

private lemma extendEndpoints_add_smul (φL φR t : ℝ) {K : ℕ} (x v : Fin K → ℝ) (j : Fin (K + 2)) :
    extendEndpoints φL φR (x + t • v) j =
      extendEndpoints φL φR x j + t * extendEndpoints 0 0 v j := by
  simp only [extendEndpoints_def]; split_ifs <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma castSucc_succ_eq {n : ℕ} (i : Fin n) :
    Fin.castSucc i.succ = (Fin.castSucc i).succ := by ext; simp [Fin.val_castSucc]

/-- Finite-segment billiard action functional
$\mathcal{S}_{\varphi_L, \varphi_R}(x_0, \dots, x_{K-1}) = \sum_{j=0}^{K} S(y_j, y_{j+1})$
for fixed endpoints $\varphi_L, \varphi_R$ and interior angles
$x : \mathrm{Fin}\, K \to \mathbb{R}$, where
$y = \mathrm{extendEndpoints}\, \varphi_L\, \varphi_R\, x$. -/
noncomputable def billiardFiniteAction (h : ℝ → ℝ) (φL φR : ℝ) {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  ∑ j : Fin (K + 1), bialyMironovGenFunc h
    (extendEndpoints φL φR x (Fin.castSucc j)) (extendEndpoints φL φR x j.succ)

lemma billiardFiniteAction_def (h : ℝ → ℝ) (φL φR : ℝ) {K : ℕ} (x : Fin K → ℝ) :
    billiardFiniteAction h φL φR x = ∑ j : Fin (K + 1), bialyMironovGenFunc h
      (extendEndpoints φL φR x (Fin.castSucc j)) (extendEndpoints φL φR x j.succ) := rfl

/-- For $K = 0$ interior vertices, `Dynamics.billiardFiniteAction` equals the single-chord
generating function `bialyMironovGenFunc h φL φR`. -/
@[simp] theorem billiardFiniteAction_zero (h : ℝ → ℝ) (φL φR : ℝ) (x : Fin 0 → ℝ) :
    billiardFiniteAction h φL φR x = bialyMironovGenFunc h φL φR := by
  rw [billiardFiniteAction_def, Fin.sum_univ_one]; rfl

/-- For $K \ge 1$ interior vertices, `Dynamics.billiardFiniteAction` decomposes into the left
boundary chord, the $K - 1$ interior chords, and the right boundary chord. -/
theorem billiardFiniteAction_pos (h : ℝ → ℝ) (φL φR : ℝ) {K : ℕ} (hK : 1 ≤ K) (x : Fin K → ℝ) :
    billiardFiniteAction h φL φR x = bialyMironovGenFunc h φL (x ⟨0, by omega⟩) +
      (∑ i : Fin (K - 1), bialyMironovGenFunc h (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩)) +
      bialyMironovGenFunc h (x ⟨K - 1, by omega⟩) φR := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 1 := ⟨K - 1, by omega⟩
  change (∑ j : Fin (m + 2), bialyMironovGenFunc h
      (extendEndpoints φL φR x (Fin.castSucc j)) (extendEndpoints φL φR x j.succ)) =
    bialyMironovGenFunc h φL (x ⟨0, by omega⟩) +
      (∑ i : Fin m, bialyMironovGenFunc h (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩)) +
      bialyMironovGenFunc h (x ⟨m, by omega⟩) φR
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hfirst : bialyMironovGenFunc h (extendEndpoints φL φR x (Fin.castSucc (0 : Fin (m + 2))))
      (extendEndpoints φL φR x (0 : Fin (m + 2)).succ) =
      bialyMironovGenFunc h φL (x ⟨0, by omega⟩) := by
    rw [show Fin.castSucc (0 : Fin (m + 2)) = 0 from rfl, show (0 : Fin (m + 2)).succ =
      (Fin.castSucc (0 : Fin (m + 1))).succ from rfl, extendEndpoints_zero,
      extendEndpoints_succ_castSucc]; rfl
  have hlast : bialyMironovGenFunc h (extendEndpoints φL φR x (Fin.castSucc (Fin.last m).succ))
      (extendEndpoints φL φR x (Fin.last m).succ.succ) =
      bialyMironovGenFunc h (x ⟨m, by omega⟩) φR := by
    rw [castSucc_succ_eq, show (Fin.last m).succ.succ = Fin.last (m + 2) by ext; simp,
      extendEndpoints_succ_castSucc, extendEndpoints_last]; rfl
  have hmid : (∑ i : Fin m, bialyMironovGenFunc h
      (extendEndpoints φL φR x (Fin.castSucc (Fin.castSucc i).succ))
      (extendEndpoints φL φR x (Fin.castSucc i).succ.succ)) =
      ∑ i : Fin m, bialyMironovGenFunc h (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [castSucc_succ_eq, ← castSucc_succ_eq i, extendEndpoints_succ_castSucc,
        extendEndpoints_succ_castSucc]; rfl
  rw [hfirst, hlast, hmid]; ring

/-- A point $z \in \mathbb{R} \times \mathbb{R}$ generates a locally maximizing billiard orbit
(an $m$-orbit) if $z \in \text{billiardPhaseSpace } h$ and every finite orbit segment
$(\varphi_{M+1}, \dots, \varphi_{M+K})$ ($K \ge 1$) is a local maximum of
`Dynamics.billiardFiniteAction` with fixed endpoints $\varphi_M$ and $\varphi_{M+K+1}$. -/
def IsLocallyMaxOrbit (h : ℝ → ℝ) (z : ℝ × ℝ) : Prop :=
  z ∈ billiardPhaseSpace h ∧ ∀ (M : ℤ) (K : ℕ), 1 ≤ K → IsLocalMax
    (billiardFiniteAction h (billiardOrbit h z M).2 (billiardOrbit h z (M + K + 1)).2)
    (fun i : Fin K ↦ (billiardOrbit h z (M + 1 + (i : ℕ))).2)

lemma isLocallyMaxOrbit_def (h : ℝ → ℝ) (z : ℝ × ℝ) :
    IsLocallyMaxOrbit h z = (z ∈ billiardPhaseSpace h ∧ ∀ (M : ℤ) (K : ℕ), 1 ≤ K → IsLocalMax
      (billiardFiniteAction h (billiardOrbit h z M).2 (billiardOrbit h z (M + K + 1)).2)
      (fun i : Fin K ↦ (billiardOrbit h z (M + 1 + (i : ℕ))).2)) := rfl

lemma isLocallyMaxOrbit_iff {h : ℝ → ℝ} {z : ℝ × ℝ} :
    IsLocallyMaxOrbit h z ↔ z ∈ billiardPhaseSpace h ∧ ∀ (M : ℤ) (K : ℕ), 1 ≤ K → IsLocalMax
      (billiardFiniteAction h (billiardOrbit h z M).2 (billiardOrbit h z (M + K + 1)).2)
      (fun i : Fin K ↦ (billiardOrbit h z (M + 1 + (i : ℕ))).2) := Iff.rfl

/-- The set $\mathcal{M}_h \subseteq \mathbb{R} \times \mathbb{R}$ of points generating locally
maximizing billiard orbits. -/
def locallyMaxSet (h : ℝ → ℝ) : Set (ℝ × ℝ) := {z | IsLocallyMaxOrbit h z}

lemma locallyMaxSet_def (h : ℝ → ℝ) : locallyMaxSet h = {z | IsLocallyMaxOrbit h z} := rfl

@[simp, grind =] lemma mem_locallyMaxSet_iff {h : ℝ → ℝ} {z : ℝ × ℝ} :
    z ∈ locallyMaxSet h ↔ IsLocallyMaxOrbit h z := Iff.rfl

/-- Every point of `Dynamics.locallyMaxSet` lies in `Dynamics.billiardPhaseSpace`. -/
theorem locallyMaxSet_subset_phaseSpace (h : ℝ → ℝ) :
    locallyMaxSet h ⊆ billiardPhaseSpace h := fun _ hz ↦ hz.1

/-- Second-variation quadratic form of `Dynamics.billiardFiniteAction` along the orbit segment
$(z_{M+1}, \dots, z_{M+K})$:
$\sum_{i=0}^{K-1} a_{M+1+i} v_i^2 + 2 \sum_{i=0}^{K-2} b_{M+1+i} v_i v_{i+1}$. -/
noncomputable def jacobiQuadForm (h : ℝ → ℝ) (z : ℝ × ℝ) (M : ℤ) (K : ℕ) (v : Fin K → ℝ) : ℝ :=
  (∑ i : Fin K, jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2) + 2 * ∑ i : Fin (K - 1),
    jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩

lemma jacobiQuadForm_def (h : ℝ → ℝ) (z : ℝ × ℝ) (M : ℤ) (K : ℕ) (v : Fin K → ℝ) :
    jacobiQuadForm h z M K v = (∑ i : Fin K, jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2) +
      2 * ∑ i : Fin (K - 1),
        jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ := rfl

@[simp] lemma jacobiQuadForm_zero_len (h : ℝ → ℝ) (z : ℝ × ℝ) (M : ℤ) (v : Fin 0 → ℝ) :
    jacobiQuadForm h z M 0 v = 0 := by simp [jacobiQuadForm_def]

lemma jacobiQuadForm_one_len (h : ℝ → ℝ) (z : ℝ × ℝ) (M : ℤ) (v : Fin 1 → ℝ) :
    jacobiQuadForm h z M 1 v = jacobiDiag h z (M + 1) * v 0 ^ 2 := by simp [jacobiQuadForm_def]

lemma jacobiQuadForm_smul (h : ℝ → ℝ) (z : ℝ × ℝ) (M : ℤ) (K : ℕ) (c : ℝ) (v : Fin K → ℝ) :
    jacobiQuadForm h z M K (c • v) = c ^ 2 * jacobiQuadForm h z M K v := by
  simp only [jacobiQuadForm_def, Pi.smul_apply, smul_eq_mul]
  have h1 : (∑ i : Fin K, jacobiDiag h z (M + 1 + (i : ℕ)) * (c * v i) ^ 2) =
      c ^ 2 * ∑ i : Fin K, jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i : Fin (K - 1), jacobiOff h z (M + 1 + (i : ℕ)) * (c * v ⟨i.val, by omega⟩) *
        (c * v ⟨i.val + 1, by omega⟩)) = c ^ 2 * ∑ i : Fin (K - 1),
        jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

/-- Right-endpoint recursive splitting of `Dynamics.jacobiQuadForm` on `k + 2` interior vertices. -/
theorem jacobiQuadForm_succ_right (h : ℝ → ℝ) (z : ℝ × ℝ) (M : ℤ) (k : ℕ)
    (v : Fin (k + 2) → ℝ) : jacobiQuadForm h z M (k + 2) v =
      jacobiQuadForm h z M (k + 1) (fun i ↦ v (Fin.castSucc i)) +
        2 * jacobiOff h z (M + 1 + (k : ℤ)) * v ⟨k, by omega⟩ * v (Fin.last (k + 1)) +
        jacobiDiag h z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2 := by
  have hdiag : (∑ i : Fin (k + 2), jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2) =
      (∑ i : Fin (k + 1), jacobiDiag h z (M + 1 + (i : ℕ)) * v (Fin.castSucc i) ^ 2) +
        jacobiDiag h z (M + 2 + (k : ℤ)) * v (Fin.last (k + 1)) ^ 2 := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add,
      Nat.cast_one, show M + 1 + ((k : ℤ) + 1) = M + 2 + (k : ℤ) by ring]
  have hoff : (∑ i : Fin (k + 1),
      jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩) =
      (∑ i : Fin k, jacobiOff h z (M + 1 + (i : ℕ)) *
        v (Fin.castSucc ⟨i.val, by omega⟩) * v (Fin.castSucc ⟨i.val + 1, by omega⟩)) +
        jacobiOff h z (M + 1 + (k : ℤ)) * v ⟨k, by omega⟩ * v (Fin.last (k + 1)) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rfl
  have hlhs : jacobiQuadForm h z M (k + 2) v =
      (∑ i : Fin (k + 2), jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2) + 2 * ∑ i : Fin (k + 1),
        jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ := rfl
  have hrhs : jacobiQuadForm h z M (k + 1) (fun i ↦ v (Fin.castSucc i)) =
      (∑ i : Fin (k + 1), jacobiDiag h z (M + 1 + (i : ℕ)) * v (Fin.castSucc i) ^ 2) +
        2 * ∑ i : Fin k, jacobiOff h z (M + 1 + (i : ℕ)) *
          v (Fin.castSucc ⟨i.val, by omega⟩) * v (Fin.castSucc ⟨i.val + 1, by omega⟩) := rfl
  rw [hlhs, hrhs, hdiag, hoff]; ring

private lemma extendEndpoints_orbit (h : ℝ → ℝ) (z : ℝ × ℝ) (M : ℤ) (K : ℕ) (j : Fin (K + 2)) :
    extendEndpoints (billiardOrbit h z M).2 (billiardOrbit h z (M + K + 1)).2
      (fun i : Fin K ↦ (billiardOrbit h z (M + 1 + (i : ℕ))).2) j =
      (billiardOrbit h z (M + (j : ℕ))).2 := by
  rw [extendEndpoints_def]; split_ifs with h0 hK
  · simp [h0]
  · simp [hK]; ring_nf
  · dsimp only; rw [show M + 1 + (((j : ℕ) - 1 : ℕ) : ℤ) = M + (j : ℕ) by omega]

private noncomputable def chordFirstDeriv (h : ℝ → ℝ) (a b u w : ℝ) : ℝ :=
  -bmMomentumP (h (bmPsi a b)) (deriv h (bmPsi a b)) (bmDelta a b) * u +
    bmMomentumPPrime (h (bmPsi a b)) (deriv h (bmPsi a b)) (bmDelta a b) * w

private noncomputable def chordSecondDeriv (h : ℝ → ℝ) (a b u w : ℝ) : ℝ :=
  bmS11 (h (bmPsi a b)) (deriv h (bmPsi a b)) (deriv (deriv h) (bmPsi a b)) (bmDelta a b) * u ^ 2 +
    2 * bmS12 (h (bmPsi a b)) (deriv (deriv h) (bmPsi a b)) (bmDelta a b) * u * w +
    bmS22 (h (bmPsi a b)) (deriv h (bmPsi a b)) (deriv (deriv h) (bmPsi a b)) (bmDelta a b) * w ^ 2

private lemma hasDerivAt_bmPsi_bmDelta_line (a b u w t : ℝ) :
    HasDerivAt (fun s ↦ bmPsi (a + s * u) (b + s * w)) ((u + w) / 2) t ∧
      HasDerivAt (fun s ↦ bmDelta (a + s * u) (b + s * w)) ((w - u) / 2) t := by
  have ha := ((hasDerivAt_id t).mul_const u).const_add a
  have hb := ((hasDerivAt_id t).mul_const w).const_add b
  exact ⟨((ha.add hb).div_const 2).congr_deriv (by ring),
    ((hb.sub ha).div_const 2).congr_deriv (by ring)⟩

private lemma hasDerivAt_chord_first {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (a b u w t : ℝ) :
    HasDerivAt (fun s ↦ bialyMironovGenFunc h (a + s * u) (b + s * w))
      (chordFirstDeriv h (a + t * u) (b + t * w) u w) t := by
  obtain ⟨hψ, hδ⟩ := hasDerivAt_bmPsi_bmDelta_line a b u w t
  obtain ⟨hd0, _⟩ := hasDerivAt_jet_of_two hh (bmPsi (a + t * u) (b + t * w))
  exact (((hd0.comp t hψ).const_mul 2).mul hδ.sin).congr_deriv (by
    dsimp only [Function.comp_def, chordFirstDeriv]
    rw [bmMomentumP_apply, bmMomentumPPrime_apply]; ring)

private lemma hasDerivAt_chord_second {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (a b u w t : ℝ) :
    HasDerivAt (fun s ↦ chordFirstDeriv h (a + s * u) (b + s * w) u w)
      (chordSecondDeriv h (a + t * u) (b + t * w) u w) t := by
  obtain ⟨hψ, hδ⟩ := hasDerivAt_bmPsi_bmDelta_line a b u w t
  obtain ⟨hd0, hd1⟩ := hasDerivAt_jet_of_two hh (bmPsi (a + t * u) (b + t * w))
  have hhψ := hd0.comp t hψ; have hdhψ := hd1.comp t hψ
  have hp := (hhψ.mul hδ.cos).sub (hdhψ.mul hδ.sin)
  have hp' := (hhψ.mul hδ.cos).add (hdhψ.mul hδ.sin)
  exact ((hp.neg.mul_const u).add (hp'.mul_const w)).congr_deriv (by
    dsimp only [Function.comp_def, chordSecondDeriv]
    rw [bmS11_apply, bmS12_apply, bmS22_apply]; ring)

private lemma sum_sub_fin_succ {m : ℕ} (f : Fin (m + 1) → ℝ) :
    (∑ j : Fin m, (f j.succ - f (Fin.castSucc j))) = f (Fin.last m) - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin m, (f (Fin.castSucc i).succ - f (Fin.castSucc (Fin.castSucc i)))) =
        ∑ j : Fin m, (f (Fin.castSucc j.succ) - f (Fin.castSucc (Fin.castSucc j))) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [castSucc_succ_eq]
    rw [hcongr, ih (fun r ↦ f (Fin.castSucc r))]; simp only [Fin.castSucc_zero]
    have hl : (Fin.last m).succ = Fin.last (m + 1) := rfl; rw [hl]; ring

private lemma sum_chord_first_orbit_eq_zero {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (M : ℤ) {K : ℕ} (v : Fin K → ℝ) :
    (∑ j : Fin (K + 1), chordFirstDeriv h (billiardOrbit h z (M + (j : ℕ))).2
      (billiardOrbit h z (M + (j.succ : ℕ))).2 (extendEndpoints 0 0 v (Fin.castSucc j))
      (extendEndpoints 0 0 v j.succ)) = 0 := by
  have hterm : ∀ j : Fin (K + 1),
      chordFirstDeriv h (billiardOrbit h z (M + (j : ℕ))).2
        (billiardOrbit h z (M + (j.succ : ℕ))).2 (extendEndpoints 0 0 v (Fin.castSucc j))
        (extendEndpoints 0 0 v j.succ) =
        (billiardOrbit h z (M + (j.succ : ℕ))).1 * extendEndpoints 0 0 v j.succ -
          (billiardOrbit h z (M + (j : ℕ))).1 * extendEndpoints 0 0 v (Fin.castSucc j) := by
    intro j
    set zj := billiardOrbit h z (M + (j : ℕ))
    have hzj := billiardOrbit_mem_phaseSpace hh hper hρ hz (M + (j : ℕ))
    have hnext : billiardOrbit h z (M + (j.succ : ℕ)) = billiardMap h zj := by
      rw [show M + ((j.succ : ℕ) : ℤ) = (M + (j : ℕ)) + 1 by simp [Fin.val_succ]; ring,
        billiardOrbit_add_one hh hper hρ hz]
    rw [hnext, chordFirstDeriv]
    obtain ⟨hψ, hδ⟩ := bmPsi_bmDelta_billiardMap hh hρ hzj
    obtain ⟨_, hqz⟩ := angularToSymplectic_angularOfSymplectic hh hρ hzj
    have hp : zj.1 = bmMomentumP (h (angularOfSymplectic h zj).1)
        (deriv h (angularOfSymplectic h zj).1) (angularOfSymplectic h zj).2 := by
      simpa [angularToSymplectic_apply] using (congrArg Prod.fst hqz).symm
    have hp1 : (billiardMap h zj).1 = bmMomentumPPrime (h (angularOfSymplectic h zj).1)
        (deriv h (angularOfSymplectic h zj).1) (angularOfSymplectic h zj).2 := rfl
    rw [hψ, hδ, ← hp, ← hp1]; ring
  simp_rw [hterm]
  let f : Fin (K + 2) → ℝ := fun r ↦ (billiardOrbit h z (M + (r : ℕ))).1 * extendEndpoints 0 0 v r
  have hrew : (∑ j : Fin (K + 1),
      ((billiardOrbit h z (M + (j.succ : ℕ))).1 * extendEndpoints 0 0 v j.succ -
        (billiardOrbit h z (M + (j : ℕ))).1 * extendEndpoints 0 0 v (Fin.castSucc j))) =
      ∑ j : Fin (K + 1), (f j.succ - f (Fin.castSucc j)) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [f, Fin.val_castSucc]
  rw [hrew, sum_sub_fin_succ]; simp [f]

private lemma sum_chord_second_orbit_eq_jacobiQuadForm {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (M : ℤ) {K : ℕ} (v : Fin K → ℝ) :
    (∑ j : Fin (K + 1), chordSecondDeriv h (billiardOrbit h z (M + (j : ℕ))).2
      (billiardOrbit h z (M + (j.succ : ℕ))).2 (extendEndpoints 0 0 v (Fin.castSucc j))
      (extendEndpoints 0 0 v j.succ)) = jacobiQuadForm h z M K v := by
  have hterm : ∀ j : Fin (K + 1),
      chordSecondDeriv h (billiardOrbit h z (M + (j : ℕ))).2
        (billiardOrbit h z (M + (j.succ : ℕ))).2 (extendEndpoints 0 0 v (Fin.castSucc j))
        (extendEndpoints 0 0 v j.succ) =
        billiardS11 h (billiardOrbit h z (M + (j : ℕ))) *
            extendEndpoints 0 0 v (Fin.castSucc j) ^ 2 +
          2 * billiardS12 h (billiardOrbit h z (M + (j : ℕ))) *
            extendEndpoints 0 0 v (Fin.castSucc j) * extendEndpoints 0 0 v j.succ +
          billiardS22 h (billiardOrbit h z (M + (j : ℕ))) *
            extendEndpoints 0 0 v j.succ ^ 2 := by
    intro j
    set zj := billiardOrbit h z (M + (j : ℕ))
    have hzj := billiardOrbit_mem_phaseSpace hh hper hρ hz (M + (j : ℕ))
    have hnext : billiardOrbit h z (M + (j.succ : ℕ)) = billiardMap h zj := by
      rw [show M + ((j.succ : ℕ) : ℤ) = (M + (j : ℕ)) + 1 by simp [Fin.val_succ]; ring,
        billiardOrbit_add_one hh hper hρ hz]
    rw [hnext, chordSecondDeriv]
    obtain ⟨hψ, hδ⟩ := bmPsi_bmDelta_billiardMap hh hρ hzj
    rw [hψ, hδ, ← billiardS11_apply, ← billiardS12_apply, ← billiardS22_apply]
  simp_rw [hterm]; rcases K with _ | m
  · rw [Fin.sum_univ_one, jacobiQuadForm_zero_len]
    rw [show Fin.castSucc (0 : Fin 1) = (0 : Fin 2) from rfl,
      show (0 : Fin 1).succ = Fin.last 1 from rfl, extendEndpoints_zero, extendEndpoints_last]; ring
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs11 : (∑ j : Fin (m + 2), billiardS11 h (billiardOrbit h z (M + (j : ℕ))) *
          extendEndpoints 0 0 v (Fin.castSucc j) ^ 2) =
        ∑ i : Fin (m + 1), billiardS11 h (billiardOrbit h z (M + 1 + (i : ℕ))) * v i ^ 2 := by
      rw [Fin.sum_univ_succ, show Fin.castSucc (0 : Fin (m + 2)) = 0 from rfl, extendEndpoints_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [castSucc_succ_eq, extendEndpoints_succ_castSucc,
          show M + ((i.succ : ℕ) : ℤ) = M + 1 + (i : ℕ) by simp [Fin.val_succ]; ring]
    have hs22 : (∑ j : Fin (m + 2), billiardS22 h (billiardOrbit h z (M + (j : ℕ))) *
          extendEndpoints 0 0 v j.succ ^ 2) =
        ∑ i : Fin (m + 1),
          billiardS22 h (billiardOrbit h z ((M + 1 + (i : ℕ)) - 1)) * v i ^ 2 := by
      rw [Fin.sum_univ_castSucc, show (Fin.last (m + 1)).succ = Fin.last (m + 2) from rfl,
        extendEndpoints_last]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [extendEndpoints_succ_castSucc, show M + ((Fin.castSucc i : ℕ) : ℤ) =
          (M + 1 + (i : ℕ)) - 1 by simp [Fin.val_castSucc]; ring]
    have hs12 : (∑ j : Fin (m + 2), 2 * billiardS12 h (billiardOrbit h z (M + (j : ℕ))) *
          extendEndpoints 0 0 v (Fin.castSucc j) * extendEndpoints 0 0 v j.succ) =
        2 * ∑ i : Fin m,
          jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ := by
      rw [Fin.sum_univ_succ, show Fin.castSucc (0 : Fin (m + 2)) = 0 from rfl, extendEndpoints_zero,
        mul_zero, zero_mul, zero_add, Fin.sum_univ_castSucc,
        show (Fin.last m).succ.succ = Fin.last (m + 2) by ext; simp,
        extendEndpoints_last, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [castSucc_succ_eq, ← castSucc_succ_eq i, extendEndpoints_succ_castSucc,
        extendEndpoints_succ_castSucc, show M + ((Fin.castSucc i.succ : ℕ) : ℤ) =
          M + 1 + (i : ℕ) by simp [Fin.val_castSucc, Fin.val_succ]; ring, ← jacobiOff_apply]
      change 2 * jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, _⟩ * v ⟨i.val + 1, _⟩ = _; ring
    have hrhs : jacobiQuadForm h z M (m + 1) v =
        (∑ i : Fin (m + 1), jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2) +
          2 * ∑ i : Fin m,
            jacobiOff h z (M + 1 + (i : ℕ)) * v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ := rfl
    have hdiag_sum : (∑ i : Fin (m + 1),
          billiardS11 h (billiardOrbit h z (M + 1 + (i : ℕ))) * v i ^ 2) +
        (∑ i : Fin (m + 1),
          billiardS22 h (billiardOrbit h z ((M + 1 + (i : ℕ)) - 1)) * v i ^ 2) =
        ∑ i : Fin (m + 1), jacobiDiag h z (M + 1 + (i : ℕ)) * v i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [jacobiDiag_apply]; ring
    rw [hs11, hs22, hs12, hrhs]; linarith

private noncomputable def actionLineDeriv (h : ℝ → ℝ) (φL φR : ℝ) {K : ℕ}
    (x w : Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin (K + 1), chordFirstDeriv h
    (extendEndpoints φL φR x (Fin.castSucc j) + t * extendEndpoints 0 0 w (Fin.castSucc j))
    (extendEndpoints φL φR x j.succ + t * extendEndpoints 0 0 w j.succ)
    (extendEndpoints 0 0 w (Fin.castSucc j)) (extendEndpoints 0 0 w j.succ)

private noncomputable def actionHessian (h : ℝ → ℝ) (φL φR : ℝ) {K : ℕ}
    (y w : Fin K → ℝ) : ℝ :=
  ∑ j : Fin (K + 1), chordSecondDeriv h
    (extendEndpoints φL φR y (Fin.castSucc j)) (extendEndpoints φL φR y j.succ)
    (extendEndpoints 0 0 w (Fin.castSucc j)) (extendEndpoints 0 0 w j.succ)

private lemma hasDerivAt_action_line {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φL φR : ℝ) {K : ℕ}
    (x w : Fin K → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ billiardFiniteAction h φL φR (x + s • w))
      (actionLineDeriv h φL φR x w t) t := by
  have hd := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hasDerivAt_chord_first hh
    (extendEndpoints φL φR x (Fin.castSucc j)) (extendEndpoints φL φR x j.succ)
    (extendEndpoints 0 0 w (Fin.castSucc j)) (extendEndpoints 0 0 w j.succ) t
  have hfun : (∑ j ∈ Finset.univ, fun s ↦ bialyMironovGenFunc h
      (extendEndpoints φL φR x (Fin.castSucc j) + s * extendEndpoints 0 0 w (Fin.castSucc j))
      (extendEndpoints φL φR x j.succ + s * extendEndpoints 0 0 w j.succ)) =
      fun s ↦ billiardFiniteAction h φL φR (x + s • w) := by
    ext s; simp [Finset.sum_apply, billiardFiniteAction_def, extendEndpoints_add_smul]
  rwa [hfun] at hd

private lemma hasDerivAt_actionLineDeriv {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φL φR : ℝ) {K : ℕ}
    (x w : Fin K → ℝ) (t : ℝ) :
    HasDerivAt (actionLineDeriv h φL φR x w) (actionHessian h φL φR (x + t • w) w) t := by
  have hd := HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hasDerivAt_chord_second hh
    (extendEndpoints φL φR x (Fin.castSucc j)) (extendEndpoints φL φR x j.succ)
    (extendEndpoints 0 0 w (Fin.castSucc j)) (extendEndpoints 0 0 w j.succ) t
  have hfun : (∑ j ∈ Finset.univ, fun s ↦ chordFirstDeriv h
      (extendEndpoints φL φR x (Fin.castSucc j) + s * extendEndpoints 0 0 w (Fin.castSucc j))
      (extendEndpoints φL φR x j.succ + s * extendEndpoints 0 0 w j.succ)
      (extendEndpoints 0 0 w (Fin.castSucc j)) (extendEndpoints 0 0 w j.succ)) =
      actionLineDeriv h φL φR x w := by ext s; simp [Finset.sum_apply, actionLineDeriv]
  rw [hfun] at hd
  exact hd.congr_deriv (Finset.sum_congr rfl fun j _ ↦ by simp [extendEndpoints_add_smul])

private lemma actionLineDeriv_orbit_zero {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (M : ℤ) {K : ℕ} (w : Fin K → ℝ) :
    actionLineDeriv h (billiardOrbit h z M).2 (billiardOrbit h z (M + K + 1)).2
      (fun i ↦ (billiardOrbit h z (M + 1 + (i : ℕ))).2) w 0 = 0 := by
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_chord_first_orbit_eq_zero hh hper hρ hz M w)
  have he1 := extendEndpoints_orbit h z M K (Fin.castSucc j)
  have he2 := extendEndpoints_orbit h z M K j.succ
  rw [Fin.val_castSucc] at he1; rw [zero_mul, add_zero, zero_mul, add_zero, he1, he2]

private lemma actionHessian_orbit {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (M : ℤ) {K : ℕ} (w : Fin K → ℝ) :
    actionHessian h (billiardOrbit h z M).2 (billiardOrbit h z (M + K + 1)).2
      (fun i ↦ (billiardOrbit h z (M + 1 + (i : ℕ))).2) w = jacobiQuadForm h z M K w := by
  rw [← sum_chord_second_orbit_eq_jacobiQuadForm hh hper hρ hz M w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he1 := extendEndpoints_orbit h z M K (Fin.castSucc j)
  have he2 := extendEndpoints_orbit h z M K j.succ
  rw [Fin.val_castSucc] at he1; rw [he1, he2]

/-- Necessary condition for local maximality: along any locally maximizing billiard orbit, every
finite-segment second-variation quadratic form `Dynamics.jacobiQuadForm` is nonpositive. -/
theorem jacobiQuadForm_nonpos_of_isLocallyMaxOrbit {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : IsLocallyMaxOrbit h z) (M : ℤ) (K : ℕ) (v : Fin K → ℝ) :
    jacobiQuadForm h z M K v ≤ 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp
  set φL := (billiardOrbit h z M).2; set φR := (billiardOrbit h z (M + K + 1)).2
  set x₀ : Fin K → ℝ := fun i ↦ (billiardOrbit h z (M + 1 + (i : ℕ))).2
  set g : ℝ → ℝ := fun t ↦ billiardFiniteAction h φL φR (x₀ + t • v)
  have hline_cont : Continuous (fun t : ℝ ↦ x₀ + t • v) := by fun_prop
  have hlmax_g : IsLocalMax g 0 := by
    have htend : Tendsto (fun t : ℝ ↦ x₀ + t • v) (𝓝 0) (𝓝 x₀) := by
      have h1 := (hline_cont.continuousAt (x := (0 : ℝ))).tendsto
      rwa [zero_smul, add_zero] at h1
    simpa [IsLocalMax, IsMaxFilter, g] using htend.eventually (hz.2 M K hKpos)
  set g' := actionLineDeriv h φL φR x₀ v
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := hasDerivAt_action_line hh φL φR x₀ v
  have hg'0 : g' 0 = 0 := actionLineDeriv_orbit_zero hh hper hρ hz.1 M v
  have hg''0 : HasDerivAt g' (jacobiQuadForm h z M K v) 0 := by
    have hd := hasDerivAt_actionLineDeriv hh φL φR x₀ v 0
    rw [zero_smul, add_zero, actionHessian_orbit hh hper hρ hz.1 M v] at hd; exact hd
  by_contra hpos; push Not at hpos
  have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (g' t - g' 0) := by
    simpa [smul_eq_mul] using hg''0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  rcases hev_pos with ⟨δ₁, hδ₁, hpos_on⟩
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hlmax_g
  rcases hlmax_g with ⟨δ₂, hδ₂, hle_on⟩
  set t₀ := min (δ₁ / 2) (δ₂ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt
  have hmono : StrictMonoOn g (Icc 0 t₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₀) hg_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hg_deriv t).deriv]
    have ht_dist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2.trans_le ((min_le_left _ _).trans (half_le_self hδ₁.le))
    have hmul := hpos_on ht_dist ht.1
    rw [hg'0, sub_zero] at hmul; exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht.1)).mp hmul
  have hlt : g 0 < g t₀ :=
    hmono (left_mem_Icc.mpr ht₀_pos.le) (right_mem_Icc.mpr ht₀_pos.le) ht₀_pos
  have ht₀_dist : dist t₀ 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
  exact not_le_of_gt hlt (hle_on ht₀_dist)

/-- Tridiagonal strictness upgrade: if every finite-segment quadratic form `Dynamics.jacobiQuadForm`
along an orbit in `Dynamics.billiardPhaseSpace` is nonpositive, then every nonzero variation
$v \ne 0$ on $K \ge 1$ vertices has strictly negative quadratic form. -/
theorem jacobiQuadForm_neg_of_forall_nonpos {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h)
    (hnonpos : ∀ (M : ℤ) (K : ℕ) (v : Fin K → ℝ), jacobiQuadForm h z M K v ≤ 0)
    (M : ℤ) {K : ℕ} (_hK : 1 ≤ K) {v : Fin K → ℝ} (hv : v ≠ 0) :
    jacobiQuadForm h z M K v < 0 := by
  have hzero_imp : ∀ (L : ℕ) (N : ℤ) (u : Fin L → ℝ), jacobiQuadForm h z N L u = 0 → u = 0 := by
    intro L; induction L with
    | zero => intro _ u _; exact Subsingleton.elim u 0
    | succ k ih =>
      intro N u hu0
      set b := jacobiOff h z (N + 1 + (k : ℤ)); set a := jacobiDiag h z (N + 2 + (k : ℤ))
      have hb : 0 < b := jacobiOff_pos hh hper hρ hz (N + 1 + (k : ℤ))
      have hquad : ∀ t : ℝ, 2 * b * u (Fin.last k) * t + a * t ^ 2 ≤ 0 := fun t ↦ by
        let w : Fin (k + 2) → ℝ := fun r ↦ if hr : (r : ℕ) < k + 1 then u ⟨r, hr⟩ else t
        have hw_le := hnonpos N (k + 2) w; rw [jacobiQuadForm_succ_right] at hw_le
        have hinit : (fun i : Fin (k + 1) ↦ w (Fin.castSucc i)) = u := by
          ext i; dsimp only [w]; split_ifs with hr <;> [rfl; exact absurd i.isLt hr]
        have hwk : w ⟨k, by omega⟩ = u (Fin.last k) := by simp [w]; rfl
        have hwlast : w (Fin.last (k + 1)) = t := by simp [w]
        rwa [hinit, hwk, hwlast, hu0, zero_add] at hw_le
      have hulast : u (Fin.last k) = 0 := by
        set c := 2 * b * u (Fin.last k)
        have hc0 : c = 0 := by
          by_contra hcne
          set s := c / (2 * (|a| + 1))
          have hden : 0 < 2 * (|a| + 1) := by positivity
          have hsq : 0 < c ^ 2 := sq_pos_of_ne_zero hcne; have hval := hquad s
          have heq : c * s + a * s ^ 2 = c ^ 2 * (2 * (|a| + 1) + a) / (2 * (|a| + 1)) ^ 2 := by
            simp only [s]; field_simp [hden.ne']
          have hnum : 0 < 2 * (|a| + 1) + a := by linarith [neg_abs_le a]
          have hgt : 0 < c * s + a * s ^ 2 := by rw [heq]; positivity
          linarith
        exact (mul_eq_zero.mp (show (2 * b) * u (Fin.last k) = 0 from hc0)).resolve_left
          (by positivity)
      rcases k with _ | m
      · ext i; fin_cases i; exact hulast
      · have hu_split := jacobiQuadForm_succ_right h z N m u; rw [hu0, hulast] at hu_split
        simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero] at hu_split
        have hinit0 := ih N (fun i ↦ u (Fin.castSucc i)) hu_split.symm
        ext i; exact Fin.lastCases hulast (fun j ↦ congrFun hinit0 j) i
  exact lt_of_le_of_ne (hnonpos M K v) fun heq ↦ hv (hzero_imp K M v heq)

private lemma quad_perturbation_le_abs {a b c u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    a * u ^ 2 + 2 * b * u * v + c * v ^ 2 ≤ |a| + 2 * |b| + |c| := by
  have hsq1 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  have hsq2 : v ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
  have hprod : |u * v| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg v]
  have habs := le_abs_self (b * (u * v)); rw [abs_mul] at habs
  nlinarith [le_abs_self a, le_abs_self c, sq_nonneg u, sq_nonneg v,
    abs_nonneg a, abs_nonneg b, abs_nonneg c]

private lemma exists_ball_actionHessian_nonpos {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (φL φR : ℝ)
    {K : ℕ} (hK : 1 ≤ K) (x₀ : Fin K → ℝ)
    (hH_neg : ∀ u : Fin K → ℝ, u ≠ 0 → actionHessian h φL φR x₀ u < 0) :
    ∃ δ > 0, ∀ y ∈ Metric.ball x₀ δ, ∀ u : Fin K → ℝ,
      (∑ i : Fin K, u i ^ 2 = 1) → actionHessian h φL φR y u ≤ 0 := by
  set H := actionHessian h φL φR; set S : Set (Fin K → ℝ) := {u | ∑ i : Fin K, u i ^ 2 = 1}
  have hS_sub : S ⊆ Metric.closedBall (0 : Fin K → ℝ) 1 := fun u hu ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]; intro i
    have hle := Finset.single_le_sum (fun r _ ↦ sq_nonneg (u r)) (Finset.mem_univ i)
    rw [hu, ← sq_abs] at hle; rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (u i)]
  have hS_comp : IsCompact S :=
    (isCompact_closedBall (0 : Fin K → ℝ) 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) hS_sub
  have hS_ne : S.Nonempty := by
    classical
    let e₀ : Fin K → ℝ := fun i ↦ if i = ⟨0, by omega⟩ then 1 else 0
    refine ⟨e₀, ?_⟩; change (∑ i : Fin K, e₀ i ^ 2) = 1
    rw [Finset.sum_eq_single ⟨0, by omega⟩] <;>
      [simp [e₀]; (intro i _ hi; simp [e₀, hi]); (intro h; exact (h (Finset.mem_univ _)).elim)]
  have hc0 := hh.continuous; have hc1 := (contDiff_one_deriv_of_two hh).continuous
  have hc2 := continuous_deriv_two hh
  have hcont_ext : ∀ (aL aR : ℝ) (r : Fin (K + 2)),
      Continuous fun y : Fin K → ℝ ↦ extendEndpoints aL aR y r := fun aL aR r ↦ by
    have heq : (fun y : Fin K → ℝ ↦ extendEndpoints aL aR y r) =
        if h0 : (r : ℕ) = 0 then fun _ ↦ aL else if hK' : (r : ℕ) = K + 1 then fun _ ↦ aR
        else fun y ↦ y ⟨(r : ℕ) - 1, by omega⟩ := by
      ext y; rw [extendEndpoints_def]; split_ifs <;> rfl
    rw [heq]; split_ifs <;>
      [exact continuous_const; exact continuous_const; exact continuous_apply _]
  have hH0_cont : Continuous (fun u : Fin K → ℝ ↦ H x₀ u) := by
    have h_each : ∀ j : Fin (K + 1), Continuous fun u : Fin K → ℝ ↦ chordSecondDeriv h
        (extendEndpoints φL φR x₀ (Fin.castSucc j)) (extendEndpoints φL φR x₀ j.succ)
        (extendEndpoints 0 0 u (Fin.castSucc j)) (extendEndpoints 0 0 u j.succ) := fun j ↦ by
      have ha := hcont_ext 0 0 (Fin.castSucc j); have hb := hcont_ext 0 0 j.succ
      simp only [chordSecondDeriv]; fun_prop
    simp only [H, actionHessian]; fun_prop
  obtain ⟨u_max, hu_max_S, hu_max⟩ := hS_comp.exists_isMaxOn hS_ne hH0_cont.continuousOn
  have hu_max_ne : u_max ≠ 0 := fun h0 ↦ by
    have h1 : (∑ i : Fin K, u_max i ^ 2) = 1 := hu_max_S; simp [h0] at h1
  have hmax_neg : H x₀ u_max < 0 := hH_neg u_max hu_max_ne
  set c := -H x₀ u_max / 2; have hc_pos : 0 < c := by simp only [c]; linarith
  set coeff11 : (Fin K → ℝ) → Fin (K + 1) → ℝ := fun y j ↦
    let a := extendEndpoints φL φR y (Fin.castSucc j); let b := extendEndpoints φL φR y j.succ
    bmS11 (h (bmPsi a b)) (deriv h (bmPsi a b)) (deriv (deriv h) (bmPsi a b)) (bmDelta a b)
  set coeff12 : (Fin K → ℝ) → Fin (K + 1) → ℝ := fun y j ↦
    let a := extendEndpoints φL φR y (Fin.castSucc j); let b := extendEndpoints φL φR y j.succ
    bmS12 (h (bmPsi a b)) (deriv (deriv h) (bmPsi a b)) (bmDelta a b)
  set coeff22 : (Fin K → ℝ) → Fin (K + 1) → ℝ := fun y j ↦
    let a := extendEndpoints φL φR y (Fin.castSucc j); let b := extendEndpoints φL φR y j.succ
    bmS22 (h (bmPsi a b)) (deriv h (bmPsi a b)) (deriv (deriv h) (bmPsi a b)) (bmDelta a b)
  set err : (Fin K → ℝ) → ℝ := fun y ↦ ∑ j : Fin (K + 1),
    (|coeff11 y j - coeff11 x₀ j| + 2 * |coeff12 y j - coeff12 x₀ j| + |coeff22 y j - coeff22 x₀ j|)
  have herr_cont : Continuous err := by
    have hc_each : ∀ j : Fin (K + 1), Continuous fun y ↦ |coeff11 y j - coeff11 x₀ j| +
        2 * |coeff12 y j - coeff12 x₀ j| + |coeff22 y j - coeff22 x₀ j| := fun j ↦ by
      have ha := hcont_ext φL φR (Fin.castSucc j); have hb := hcont_ext φL φR j.succ
      have hc11 : Continuous fun y ↦ coeff11 y j := by
        simp only [coeff11, bmS11_apply, bmPsi_apply, bmDelta_apply]; fun_prop
      have hc12 : Continuous fun y ↦ coeff12 y j := by
        simp only [coeff12, bmS12_apply, bmPsi_apply, bmDelta_apply]; fun_prop
      have hc22 : Continuous fun y ↦ coeff22 y j := by
        simp only [coeff22, bmS22_apply, bmPsi_apply, bmDelta_apply]; fun_prop
      fun_prop
    fun_prop
  have herr_x0 : err x₀ = 0 := by simp [err]
  rcases Metric.mem_nhds_iff.mp
    (herr_cont.continuousAt.preimage_mem_nhds (herr_x0.symm ▸ Iio_mem_nhds hc_pos)) with
    ⟨δ, hδ_pos, hball⟩
  refine ⟨δ, hδ_pos, fun y hy u hu ↦ ?_⟩
  have hW_le_one : ∀ r : Fin (K + 2), |extendEndpoints 0 0 u r| ≤ 1 := fun r ↦ by
    rw [extendEndpoints_def]; split_ifs
    · simp
    · simp
    · have hmem := hS_sub hu
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hmem
      simpa [Real.norm_eq_abs] using hmem _
  have herr_lt : err y < c := hball hy
  have hdiff_le : H y u - H x₀ u ≤ err y := by
    have hsub : H y u - H x₀ u = ∑ j : Fin (K + 1),
        ((coeff11 y j - coeff11 x₀ j) * extendEndpoints 0 0 u (Fin.castSucc j) ^ 2 +
          2 * (coeff12 y j - coeff12 x₀ j) *
            extendEndpoints 0 0 u (Fin.castSucc j) * extendEndpoints 0 0 u j.succ +
          (coeff22 y j - coeff22 x₀ j) * extendEndpoints 0 0 u j.succ ^ 2) := by
      simp only [H, actionHessian, chordSecondDeriv, coeff11, coeff12, coeff22,
        ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsub]; exact Finset.sum_le_sum fun j _ ↦
      quad_perturbation_le_abs (hW_le_one (Fin.castSucc j)) (hW_le_one j.succ)
  have hm : H x₀ u ≤ H x₀ u_max := hu_max hu; simp only [c] at herr_lt; linarith

/-- Sufficient condition for local maximality: if $z \in \text{billiardPhaseSpace } h$ and every
nonzero finite-segment variation has strictly negative `Dynamics.jacobiQuadForm`, then
`IsLocallyMaxOrbit h z`. -/
theorem isLocallyMaxOrbit_of_forall_jacobiQuadForm_neg {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h)
    (hneg : ∀ (M : ℤ) (K : ℕ), 1 ≤ K → ∀ v : Fin K → ℝ, v ≠ 0 → jacobiQuadForm h z M K v < 0) :
    IsLocallyMaxOrbit h z := by
  refine ⟨hz, fun M K hK ↦ ?_⟩
  set φL := (billiardOrbit h z M).2; set φR := (billiardOrbit h z (M + K + 1)).2
  set x₀ : Fin K → ℝ := fun i ↦ (billiardOrbit h z (M + 1 + (i : ℕ))).2
  set H := actionHessian h φL φR
  have hH_smul : ∀ (y : Fin K → ℝ) (c : ℝ) (v : Fin K → ℝ), H y (c • v) = c ^ 2 * H y v := by
    intro y c v; simp only [H, actionHessian, chordSecondDeriv]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw : ∀ r : Fin (K + 2), extendEndpoints 0 0 (c • v) r = c * extendEndpoints 0 0 v r := by
      intro r
      have h1 := extendEndpoints_add_smul 0 0 c (0 : Fin K → ℝ) v r
      rwa [zero_add, extendEndpoints_zero_vec, zero_add] at h1
    rw [hw (Fin.castSucc j), hw j.succ]; ring
  obtain ⟨δ, hδ_pos, hH_neg_ball⟩ := exists_ball_actionHessian_nonpos hh φL φR hK x₀ fun u hu ↦ by
    rw [actionHessian_orbit hh hper hρ hz M]; exact hneg M K hK u hu
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun {x} hx ↦ ?_⟩
  by_cases hwx : x = x₀
  · rw [hwx]
  set w := x - x₀
  have hsum_pos : 0 < ∑ i : Fin K, w i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hwx)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun r _ ↦ sq_nonneg (w r)) (Finset.mem_univ i₀))
  set r := Real.sqrt (∑ i : Fin K, w i ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
  set u := r⁻¹ • w
  have hu_S : ∑ i : Fin K, u i ^ 2 = 1 := by
    change (∑ i : Fin K, (r⁻¹ * w i) ^ 2) = 1
    have hmul : (∑ i : Fin K, (r⁻¹ * w i) ^ 2) = (r⁻¹) ^ 2 * ∑ i : Fin K, w i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, inv_pow, Real.sq_sqrt hsum_pos.le, inv_mul_cancel₀ hsum_pos.ne']
  have hw_eq : w = r • u := by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
  set g : ℝ → ℝ := fun t ↦ billiardFiniteAction h φL φR (x₀ + t • w)
  set g' := actionLineDeriv h φL φR x₀ w
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := hasDerivAt_action_line hh φL φR x₀ w
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (H (x₀ + t • w) w) t :=
    hasDerivAt_actionLineDeriv hh φL φR x₀ w
  have hg'0 : g' 0 = 0 := actionLineDeriv_orbit_zero hh hper hρ hz M w
  have hg'_cont : Continuous g' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg'_deriv t).continuousAt
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt
  have hg'_anti : AntitoneOn g' (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg'_cont.continuousOn
      (fun t _ ↦ (hg'_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hg'_deriv t).deriv, hw_eq, hH_smul]
    have hmem_ball : x₀ + t • r • u ∈ Metric.ball x₀ δ := by
      rw [← hw_eq, show x₀ + t • w = (1 - t) • x₀ + t • x by simp [w, smul_sub, sub_smul]; abel]
      exact (convex_ball x₀ δ) (Metric.mem_ball_self hδ_pos) hx (by linarith [ht.2]) ht.1.le
        (by ring)
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (hH_neg_ball _ hmem_ball u hu_S)
  have hg_anti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont.continuousOn
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hg_deriv t).deriv, ← hg'0]
    exact hg'_anti (left_mem_Icc.mpr zero_le_one) ⟨ht.1.le, ht.2.le⟩ ht.1.le
  simpa [g, w] using hg_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_le_one

/-- Exact second-variation characterization of locally maximizing billiard orbits:
`IsLocallyMaxOrbit h z` holds if and only if $z \in \text{billiardPhaseSpace } h$ and every
finite-segment quadratic form `Dynamics.jacobiQuadForm` is nonpositive. -/
theorem isLocallyMaxOrbit_iff_forall_jacobiQuadForm_nonpos {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) {z : ℝ × ℝ} :
    IsLocallyMaxOrbit h z ↔ z ∈ billiardPhaseSpace h ∧
      ∀ (M : ℤ) (K : ℕ) (v : Fin K → ℝ), jacobiQuadForm h z M K v ≤ 0 := by
  refine ⟨fun hz ↦ ⟨hz.1, jacobiQuadForm_nonpos_of_isLocallyMaxOrbit hh hper hρ hz⟩, ?_⟩
  rintro ⟨hz, hnonpos⟩
  exact isLocallyMaxOrbit_of_forall_jacobiQuadForm_neg hh hper hρ hz
    fun M K hK v hv ↦ jacobiQuadForm_neg_of_forall_nonpos hh hper hρ hz hnonpos M hK hv

private lemma billiardMap_mem_phaseSpace_iff {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (z : ℝ × ℝ) :
    billiardMap h z ∈ billiardPhaseSpace h ↔ z ∈ billiardPhaseSpace h := by
  refine ⟨fun hTz ↦ ?_, fun hz ↦ (bijOn_billiardMap hh hper hρ).mapsTo hz⟩
  by_contra hz
  have hno : ¬ ∃ δ ∈ Ioo 0 Real.pi,
      bmMomentumP (h (z.2 + δ)) (deriv h (z.2 + δ)) δ = z.1 := fun ⟨δ, hδ, hp⟩ ↦ by
    have himg : angularToSymplectic h (z.2 + δ, δ) = z := by
      ext <;> [simpa [angularToSymplectic_apply] using hp; simp [angularToSymplectic_apply]]
    exact hz (himg ▸ mapsTo_angularToSymplectic hh hρ hδ)
  have hang : angularOfSymplectic h z = (z.2, 0) := by
    rw [angularOfSymplectic_def, dite_eq_right_of_eq_false (eq_false hno)]
  rw [billiardMap_apply, hang, angularToNextSymplectic_apply, mem_billiardPhaseSpace_iff] at hTz
  simp [bmMomentumPPrime_apply] at hTz

private lemma billiardMapInv_mem_phaseSpace_iff {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (z : ℝ × ℝ) :
    billiardMapInv h z ∈ billiardPhaseSpace h ↔ z ∈ billiardPhaseSpace h := by
  refine ⟨fun hTz ↦ ?_, fun hz ↦ (bijOn_billiardMapInv hh hper hρ).mapsTo hz⟩
  by_contra hz
  have hno : ¬ ∃ δ ∈ Ioo 0 Real.pi,
      bmMomentumPPrime (h (z.2 - δ)) (deriv h (z.2 - δ)) δ = z.1 := fun ⟨δ, hδ, hp⟩ ↦ by
    have himg : angularToNextSymplectic h (z.2 - δ, δ) = z := by
      ext <;> [simpa [angularToNextSymplectic_apply] using hp; simp [angularToNextSymplectic_apply]]
    exact hz (himg ▸ mapsTo_angularToNextSymplectic hh hper hρ hδ)
  have hang : angularOfNextSymplectic h z = (z.2, 0) := by
    rw [angularOfNextSymplectic_def, dite_eq_right_of_eq_false (eq_false hno)]
  rw [billiardMapInv_apply, hang, angularToSymplectic_apply, mem_billiardPhaseSpace_iff] at hTz
  simp [bmMomentumP_apply] at hTz

/-- Index-shift identity for `Dynamics.jacobiQuadForm` under `Dynamics.billiardMap` on
`Dynamics.billiardPhaseSpace`. -/
theorem jacobiQuadForm_billiardMap {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ)
    {z : ℝ × ℝ} (hz : z ∈ billiardPhaseSpace h) (M : ℤ) (K : ℕ) (v : Fin K → ℝ) :
    jacobiQuadForm h (billiardMap h z) M K v = jacobiQuadForm h z (M + 1) K v := by
  simp only [jacobiQuadForm_def, jacobiDiag_apply, jacobiOff_apply,
    billiardOrbit_billiardMap hh hper hρ hz]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show M + 1 + (i : ℕ) - 1 + 1 = M + 1 + 1 + (i : ℕ) - 1 by ring,
        show M + 1 + (i : ℕ) + 1 = M + 1 + 1 + (i : ℕ) by ring]
  · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show M + 1 + (i : ℕ) + 1 = M + 1 + 1 + (i : ℕ) by ring]

/-- Invariance of `Dynamics.IsLocallyMaxOrbit` under `Dynamics.billiardMap`. -/
theorem isLocallyMaxOrbit_billiardMap_iff {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (z : ℝ × ℝ) :
    IsLocallyMaxOrbit h (billiardMap h z) ↔ IsLocallyMaxOrbit h z := by
  rw [isLocallyMaxOrbit_iff_forall_jacobiQuadForm_nonpos hh hper hρ,
    isLocallyMaxOrbit_iff_forall_jacobiQuadForm_nonpos hh hper hρ,
    billiardMap_mem_phaseSpace_iff hh hper hρ]
  refine and_congr_right fun hz ↦ ?_; simp_rw [jacobiQuadForm_billiardMap hh hper hρ hz]
  exact ⟨fun h1 M K v ↦ by simpa using h1 (M - 1) K v, fun h1 M K v ↦ h1 (M + 1) K v⟩

/-- Invariance of `Dynamics.IsLocallyMaxOrbit` under `Dynamics.billiardMapInv`. -/
theorem isLocallyMaxOrbit_billiardMapInv_iff {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (z : ℝ × ℝ) :
    IsLocallyMaxOrbit h (billiardMapInv h z) ↔ IsLocallyMaxOrbit h z := by
  by_cases hz : z ∈ billiardPhaseSpace h
  · rw [← isLocallyMaxOrbit_billiardMap_iff hh hper hρ (billiardMapInv h z),
      billiardMap_billiardMapInv hh hper hρ hz]
  · have hz' := mt (billiardMapInv_mem_phaseSpace_iff hh hper hρ z).mp hz
    exact ⟨fun h1 ↦ (hz' h1.1).elim, fun h1 ↦ (hz h1.1).elim⟩

/-- $2\pi$-periodicity of `Dynamics.IsLocallyMaxOrbit` in the angle coordinate. -/
theorem isLocallyMaxOrbit_add_two_pi_iff {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) (p φ : ℝ) :
    IsLocallyMaxOrbit h (p, φ + 2 * Real.pi) ↔ IsLocallyMaxOrbit h (p, φ) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  rw [isLocallyMaxOrbit_iff_forall_jacobiQuadForm_nonpos hh hper hρ,
    isLocallyMaxOrbit_iff_forall_jacobiQuadForm_nonpos hh hper hρ,
    mem_billiardPhaseSpace_add_two_pi hper]
  have hQ : ∀ (M : ℤ) (K : ℕ) (v : Fin K → ℝ),
      jacobiQuadForm h (p, φ + 2 * Real.pi) M K v = jacobiQuadForm h (p, φ) M K v := fun M K v ↦ by
    simp only [jacobiQuadForm_def, jacobiDiag_apply, jacobiOff_apply,
      billiardOrbit_add_two_pi hh1 hper, billiardS11_add_two_pi hh hper,
      billiardS12_add_two_pi hh hper, billiardS22_add_two_pi hh hper]
  simp_rw [hQ]

/-- Relative closedness of `Dynamics.locallyMaxSet` inside `Dynamics.billiardPhaseSpace`. -/
theorem isClosed_locallyMaxSet_in_phaseSpace {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    ∃ F : Set (ℝ × ℝ), IsClosed F ∧ locallyMaxSet h = F ∩ billiardPhaseSpace h := by
  set U := billiardPhaseSpace h
  have horb_cont := fun n ↦ continuousOn_billiardOrbit hh hper hρ n
  have horb_mem : ∀ n, MapsTo (fun z ↦ billiardOrbit h z n) U U :=
    fun n _ hz ↦ billiardOrbit_mem_phaseSpace hh hper hρ hz n
  have hcont_Q : ∀ (M : ℤ) (K : ℕ) (v : Fin K → ℝ),
      ContinuousOn (fun z ↦ jacobiQuadForm h z M K v) U := fun M K v ↦ by
    simp only [jacobiQuadForm_def, jacobiDiag_apply, jacobiOff_apply]
    have hc_diag : ∀ i : Fin K, ContinuousOn (fun z ↦
        (billiardS22 h (billiardOrbit h z (M + 1 + (i : ℕ) - 1)) +
          billiardS11 h (billiardOrbit h z (M + 1 + (i : ℕ)))) * v i ^ 2) U := fun i ↦
      (((continuousOn_billiardS22 hh hρ).comp (horb_cont _) (horb_mem _)).add
        ((continuousOn_billiardS11 hh hρ).comp (horb_cont _) (horb_mem _))).mul continuousOn_const
    have hc_off : ∀ i : Fin (K - 1), ContinuousOn (fun z ↦
        billiardS12 h (billiardOrbit h z (M + 1 + (i : ℕ))) *
          v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩) U := fun i ↦
      (((continuousOn_billiardS12 hh hρ).comp (horb_cont _) (horb_mem _)).mul
        continuousOn_const).mul continuousOn_const
    fun_prop
  set S_sub : Set U := ⋂ (M : ℤ) (K : ℕ) (v : Fin K → ℝ), {x : U | jacobiQuadForm h x.val M K v ≤ 0}
  have hS_closed : IsClosed S_sub := isClosed_iInter fun M ↦ isClosed_iInter fun K ↦
    isClosed_iInter fun v ↦
      isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp (hcont_Q M K v))
  obtain ⟨F, hF_closed, hF_pre⟩ := isClosed_induced_iff.mp hS_closed
  refine ⟨F, hF_closed, Set.ext fun z ↦ ?_⟩
  rw [mem_locallyMaxSet_iff, isLocallyMaxOrbit_iff_forall_jacobiQuadForm_nonpos hh hper hρ]
  refine ⟨fun ⟨hz, hall⟩ ↦ ?_, fun ⟨hzF, hzU⟩ ↦ ?_⟩
  · have hx : (⟨z, hz⟩ : U) ∈ S_sub := by simp [S_sub, hall]
    rw [← hF_pre] at hx; exact ⟨hx, hz⟩
  · have hx : (⟨z, hzU⟩ : U) ∈ S_sub := by rw [← hF_pre]; exact hzF
    simp only [S_sub, mem_iInter] at hx; exact ⟨hzU, fun M K v ↦ hx M K v⟩

/-- Borel measurability of `Dynamics.locallyMaxSet`. -/
theorem measurableSet_locallyMaxSet {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (hper : Periodic h (2 * Real.pi)) (hρ : ∀ ψ, 0 < h ψ + deriv (deriv h) ψ) :
    MeasurableSet (locallyMaxSet h) := by
  obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_locallyMaxSet_in_phaseSpace hh hper hρ
  exact hF_eq ▸ hF_closed.measurableSet.inter (measurableSet_billiardPhaseSpace hh.continuous)

end ActionAndMaximality

end Dynamics
