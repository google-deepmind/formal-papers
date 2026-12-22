/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.DysonSeries
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

/-!
# The Magnus Expansion in Banach Algebras and Lie Algebras

This module develops the recursive Magnus expansion series in a complete normed real algebra `R`
on top of the global exponential–logarithm inversion, Bernoulli `dexp` inverse, Magnus ODE, and
Dyson Picard propagator established in `PaperLib.Geometry.Lie.DysonSeries`: quadratic majorant
convergence for `∫₀ᵀ ‖A‖ < 1 / 2`, explicit truncation error bounds, exact solution of the Magnus
differential equation and identification `exp (Ω_A(t)) = Y_A(t)`, closed Lie-subalgebra
invariance, abelian collapse and explicit low-order terms `Ω₁, Ω₂, Ω₃`, special orthogonal flow
preservation in `SO(n)`, and commuting and non-commuting `so(3)` matrix witnesses.

## Main declarations

* `LieGroup.magnusMajorantQ`, `LieGroup.magnusMajorant`, `LieGroup.majorantBracket`,
  `LieGroup.sum_majorantBracket_eq`, `LieGroup.sum_magnusMajorant_le`,
  `LieGroup.summable_succ_mul_magnusMajorant`: the Catalan-like quadratic majorant sequence
  `N_n` solving `y = X + (1 / 2) y^2` and its partial-sum bound `1 - √(1 - 2x)` on `[0, 1 / 2]`.
* `LieGroup.magnusBracket`, `LieGroup.magnusIntegrand`, `LieGroup.magnusTerm`,
  `LieGroup.magnusSum`, `LieGroup.norm_magnusTerm_le`,
  `LieGroup.norm_magnusSum_sub_partialSum_le`: the recursive Magnus expansion series, quadratic
  majorant convergence for `∫₀ᵀ ‖A‖ < 1 / 2`, and truncation remainder estimate.
* `LieGroup.magnusSum_eq_integral_magnusDexpInv`, `LieGroup.hasDerivWithinAt_magnusSum`,
  `LieGroup.exp_magnusSum_eq_dysonSeries`, `LieGroup.magnusSum_eq_log_dysonSeries`:
  the Magnus ODE solution theorem, identification `exp (magnusSum A t) = dysonSeries A t`, and
  logarithmic recovery when `‖magnusSum A t‖ < Real.log 2`.
* `LieGroup.magnusTerm_mem_of_isClosed`, `LieGroup.magnusSum_mem_of_isClosed`,
  `LieGroup.magnusTerm_eq_zero_of_commute`, `LieGroup.magnusSum_eq_integral_of_commute`,
  `LieGroup.dysonSeries_eq_exp_integral_of_commute`,
  `LieGroup.magnusTerm_one`, `LieGroup.magnusTerm_two`, `LieGroup.magnusTerm_three`:
  closed Lie-subalgebra invariance, abelian collapse, and explicit low-order Magnus terms.
* `LieGroup.magnusSum_mem_so`, `LieGroup.exp_magnusSum_mem_specialOrthogonalGroup`,
  `LieGroup.exp_partialSum_magnusTerm_mem_specialOrthogonalGroup`,
  `LieGroup.magnusSum_scalar_mul`, `LieGroup.so3Witness`,
  `LieGroup.so3Witness_magnusTerm_two_ne_zero`,
  `LieGroup.so3Witness_magnusSum_mem_specialOrthogonalGroup`: special orthogonal flow
  preservation and commuting / non-commuting `so(3)` witnesses.

## References

* L. Blanco, F. Jiménez Alburquerque, J. de Lucas, C. Sardón, *Geometry preserving numerical
  methods for physical systems with finite-dimensional Lie algebras*, arXiv:2308.00820 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Nat Set TauCeti TauCeti.Lie Topology
open scoped BigOperators Interval NNReal Topology

noncomputable section

/-! ### 1. The Recursive Magnus Series, Majorant Convergence, and Main Theorem -/

namespace LieGroup

section MagnusSeries

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Rational scalar majorant sequence `N_n` defined by `N₀ = 0`, `N₁ = 1`, and
`N_{n+2} = (1 / 2) ∑_{j=1}^{n+1} N_j N_{n+2-j}`. -/
def magnusMajorantQ : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 => (1 / 2 : ℚ) * ∑ j ∈ (Finset.Icc 1 (n + 1)).attach,
      magnusMajorantQ j.val * magnusMajorantQ (n + 2 - j.val)
termination_by n => n
decreasing_by all_goals (have := Finset.mem_Icc.mp j.property; omega)

@[simp]
theorem magnusMajorantQ_zero : magnusMajorantQ 0 = 0 := by simp [magnusMajorantQ]

@[simp]
theorem magnusMajorantQ_one : magnusMajorantQ 1 = 1 := by simp [magnusMajorantQ]

theorem magnusMajorantQ_succ_succ (n : ℕ) :
    magnusMajorantQ (n + 2) =
      (1 / 2 : ℚ) * ∑ j ∈ Finset.Icc 1 (n + 1),
        magnusMajorantQ j * magnusMajorantQ (n + 2 - j) := by
  rw [magnusMajorantQ, Finset.sum_attach (Finset.Icc 1 (n + 1)) fun j ↦
    magnusMajorantQ j * magnusMajorantQ (n + 2 - j)]

/-- Real-valued scalar majorant sequence `N_n` for the Magnus terms. -/
def magnusMajorant (n : ℕ) : ℝ := (magnusMajorantQ n : ℝ)

theorem magnusMajorant_def (n : ℕ) : magnusMajorant n = (magnusMajorantQ n : ℝ) := rfl

@[simp]
theorem magnusMajorant_zero : magnusMajorant 0 = 0 := by simp [magnusMajorant]

@[simp]
theorem magnusMajorant_one : magnusMajorant 1 = 1 := by simp [magnusMajorant]

@[simp]
theorem magnusMajorant_two : magnusMajorant 2 = 1 / 2 := by
  rw [magnusMajorant, magnusMajorantQ_succ_succ]
  norm_num

theorem magnusMajorant_nonneg : ∀ n : ℕ, 0 ≤ magnusMajorant n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [magnusMajorant_def, magnusMajorantQ_succ_succ]
    push_cast
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj ↦ by
      have _ := Finset.mem_Icc.mp hj
      exact mul_nonneg (magnusMajorant_nonneg j) (magnusMajorant_nonneg (n + 2 - j)))
termination_by n => n
decreasing_by all_goals (have := Finset.mem_Icc.mp hj; omega)

/-- Nested composition majorant `M(k, m) = ∑_{j₁ + ... + j_k = m} N_{j₁} ⋯ N_{j_k}`. -/
def majorantBracket : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, m => ∑ j ∈ Finset.Icc 1 m, magnusMajorant j * majorantBracket k (m - j)

@[simp]
theorem majorantBracket_zero_zero : majorantBracket 0 0 = 1 := rfl

@[simp]
theorem majorantBracket_zero_succ (m : ℕ) : majorantBracket 0 (m + 1) = 0 := rfl

theorem majorantBracket_succ (k m : ℕ) :
    majorantBracket (k + 1) m =
      ∑ j ∈ Finset.Icc 1 m, magnusMajorant j * majorantBracket k (m - j) := rfl

theorem majorantBracket_nonneg : ∀ k m : ℕ, 0 ≤ majorantBracket k m
  | 0, 0 => zero_le_one
  | 0, _ + 1 => le_rfl
  | k + 1, m => Finset.sum_nonneg fun j _ ↦
    mul_nonneg (magnusMajorant_nonneg j) (majorantBracket_nonneg k (m - j))

theorem majorantBracket_eq_zero_of_lt : ∀ {k m : ℕ}, m < k → majorantBracket k m = 0
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, hm => by
    rw [majorantBracket_succ]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; rw [majorantBracket_eq_zero_of_lt (by omega), mul_zero]

private def magnusMajorantPS : PowerSeries ℚ := PowerSeries.mk magnusMajorantQ

private theorem magnusMajorantPS_eq :
    magnusMajorantPS = PowerSeries.X + (1 / 2 : ℚ) • magnusMajorantPS ^ 2 := by
  ext n
  rcases n with _ | _ | n
  · simp [magnusMajorantPS, sq]
  · simp [magnusMajorantPS, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  · simp only [magnusMajorantPS, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_smul,
      smul_eq_mul, sq, PowerSeries.coeff_mul]
    have hX : PowerSeries.coeff (n + 2) (PowerSeries.X : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X, ite_eq_right_iff]; intro h; omega
    rw [hX, zero_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsplit :
        (∑ x ∈ Finset.range (n + 3), magnusMajorantQ x * magnusMajorantQ (n + 2 - x)) =
          ∑ x ∈ Finset.Icc 1 (n + 1), magnusMajorantQ x * magnusMajorantQ (n + 2 - x) := by
      rw [Finset.sum_range_succ, show n + 2 - (n + 2) = 0 from Nat.sub_self _,
        magnusMajorantQ_zero, mul_zero, add_zero, Finset.sum_range_succ', Nat.sub_zero,
        magnusMajorantQ_zero, zero_mul, add_zero]
      refine Finset.sum_bij (fun i _ ↦ i + 1)
        (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Icc] at hj; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit, magnusMajorantQ_succ_succ]

private theorem majorantBracket_eq_coeff_pow :
    ∀ k m : ℕ, majorantBracket k m = ((PowerSeries.coeff m (magnusMajorantPS ^ k) : ℚ) : ℝ)
  | 0, 0 => by simp
  | 0, m + 1 => by simp
  | k + 1, m => by
    rw [majorantBracket_succ, _root_.pow_succ', PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rw [Finset.sum_range_succ']
    have h0 : PowerSeries.coeff 0 magnusMajorantPS = 0 := by simp [magnusMajorantPS]
    rw [h0, Rat.cast_zero, zero_mul, add_zero]
    refine (Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩) (fun i _ ↦ by
      rw [magnusMajorant_def, magnusMajorantPS, PowerSeries.coeff_mk,
        majorantBracket_eq_coeff_pow k (m - (i + 1))]; rfl)).symm

/-- Exact generating-function identity for `majorantBracket`. -/
theorem sum_majorantBracket_eq (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), majorantBracket k m) =
      ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) := by
  have hderiv := congrArg (PowerSeries.derivative (R := ℚ)) magnusMajorantPS_eq
  rw [map_add, PowerSeries.derivative_X, Derivation.map_smul,
    PowerSeries.derivative_pow] at hderiv
  have hmul : (1 - magnusMajorantPS) * PowerSeries.derivative magnusMajorantPS = 1 := by
    have hsmul : (1 / 2 : ℚ) • ((↑(2 : ℕ) : PowerSeries ℚ) * magnusMajorantPS ^ (2 - 1) *
        PowerSeries.derivative magnusMajorantPS) =
        magnusMajorantPS * PowerSeries.derivative magnusMajorantPS := by
      rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, ← smul_mul_assoc,
        ← smul_mul_assoc, Algebra.smul_def,
        ← map_ofNat (algebraMap ℚ (PowerSeries ℚ)) 2, ← map_mul,
        show (1 / 2 : ℚ) * 2 = 1 from by norm_num, map_one, one_mul]
    have h1 : PowerSeries.derivative magnusMajorantPS =
        1 + magnusMajorantPS * PowerSeries.derivative magnusMajorantPS :=
      hderiv.trans (by rw [hsmul])
    rw [sub_mul, one_mul, sub_eq_iff_eq_add]
    exact h1
  have hgeom := congrArg
    (fun p : PowerSeries ℚ ↦ (∑ k ∈ Finset.range (m + 1), magnusMajorantPS ^ k) * p) hmul
  rw [mul_one, ← mul_assoc, geom_sum_mul_neg] at hgeom
  have hcoeff := congrArg (PowerSeries.coeff m) hgeom
  have hzero : ∀ d j : ℕ, j < d → PowerSeries.coeff j (magnusMajorantPS ^ d) = 0 := by
    intro d
    induction d with
    | zero => intro _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ d ih =>
      intro j hj
      rw [_root_.pow_succ', PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_antidiagonal] at hq
      rcases eq_or_ne q.1 0 with hq1 | hq1
      · simp [hq1, magnusMajorantPS]
      · rw [ih q.2 (by omega), mul_zero]
  have hpow0 : PowerSeries.coeff m (magnusMajorantPS ^ (m + 1) *
      PowerSeries.derivative magnusMajorantPS) = 0 := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rw [hzero (m + 1) p.1 (by omega), zero_mul]
  rw [sub_mul, one_mul, map_sub, hpow0, sub_zero, map_sum, PowerSeries.coeff_derivative] at hcoeff
  have hcast := congrArg ((↑) : ℚ → ℝ) hcoeff
  push_cast at hcast
  calc
    (∑ k ∈ Finset.range (m + 1), majorantBracket k m)
        = ∑ k ∈ Finset.range (m + 1), ((PowerSeries.coeff m (magnusMajorantPS ^ k) : ℚ) : ℝ) :=
      Finset.sum_congr rfl fun k _ ↦ majorantBracket_eq_coeff_pow k m
    _ = ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) := by
      push_cast
      rw [← hcast, mul_comm, magnusMajorant_def, magnusMajorantPS, PowerSeries.coeff_mk]

/-- Every partial sum of `magnusMajorant n * x ^ n` for `0 ≤ x ≤ 1/2` is bounded by
`1 - √(1 - 2 * x) ≤ 1`. -/
theorem sum_magnusMajorant_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    ∀ K : ℕ, ∑ n ∈ Finset.range (K + 1), magnusMajorant n * x ^ n ≤ 1 - Real.sqrt (1 - 2 * x)
  | 0 => by
    simp only [Nat.zero_add, Finset.sum_range_one, magnusMajorant_zero, zero_mul]
    have hsqrt1 : Real.sqrt (1 - 2 * x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    linarith
  | 1 => by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      magnusMajorant_zero, zero_mul, magnusMajorant_one, one_mul, pow_one]
    have hsqrt : Real.sqrt (1 - 2 * x) ≤ 1 - x :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith
  | K + 2 => by
    have ih := sum_magnusMajorant_le hx0 hx (K + 1)
    let S : ℝ := ∑ n ∈ Finset.range (K + 2), magnusMajorant n * x ^ n
    let y : ℝ := 1 - Real.sqrt (1 - 2 * x)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun n _ ↦
      mul_nonneg (magnusMajorant_nonneg n) (pow_nonneg hx0 n)
    have hy_eq : x + (1 / 2 : ℝ) * y ^ 2 = y := by
      have hsq : (Real.sqrt (1 - 2 * x)) ^ 2 = 1 - 2 * x := Real.sq_sqrt (by linarith)
      dsimp only [y]; linarith [hsq]
    let f : ℕ × ℕ → ℝ := fun p ↦
      (magnusMajorant p.1 * x ^ p.1) * (magnusMajorant p.2 * x ^ p.2)
    have hrec (m : ℕ) : magnusMajorant (m + 2) * x ^ (m + 2) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc 1 (m + 1), f (j, m + 2 - j) := by
      rw [magnusMajorant_def, magnusMajorantQ_succ_succ]; push_cast
      rw [mul_assoc, Finset.sum_mul]
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [Finset.mem_Icc] at hj
      have hexp : x ^ (m + 2) = x ^ j * x ^ (m + 2 - j) := by rw [← pow_add]; congr 1; omega
      simp only [f, magnusMajorant_def]; rw [hexp]; ring
    have hsum_split :
        (∑ n ∈ Finset.range (K + 3), magnusMajorant n * x ^ n) =
          x + (1 / 2 : ℝ) * ∑ m ∈ Finset.range (K + 1),
            ∑ j ∈ Finset.Icc 1 (m + 1), f (j, m + 2 - j) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', magnusMajorant_zero, zero_mul,
        add_zero, magnusMajorant_one, one_mul, pow_one]
      have hshift :
          (∑ i ∈ Finset.range (K + 1), magnusMajorant (i + 1 + 1) * x ^ (i + 1 + 1)) =
            ∑ m ∈ Finset.range (K + 1), magnusMajorant (m + 2) * x ^ (m + 2) := rfl
      rw [hshift]
      simp_rw [hrec, ← Finset.mul_sum]
      ring
    have hdiag_le :
        (∑ m ∈ Finset.range (K + 1),
          ∑ j ∈ Finset.Icc 1 (m + 1), f (j, m + 2 - j)) ≤ S ^ 2 := by
      rw [sq]
      let dom := (Finset.range (K + 1)).sigma (fun m ↦ Finset.Icc 1 (m + 1))
      have hsig :
          (∑ m ∈ Finset.range (K + 1), ∑ j ∈ Finset.Icc 1 (m + 1), f (j, m + 2 - j)) =
            ∑ q ∈ dom, f (q.2, q.1 + 2 - q.2) :=
        (Finset.sum_sigma (Finset.range (K + 1)) (fun m ↦ Finset.Icc 1 (m + 1))
          (fun q ↦ f (q.2, q.1 + 2 - q.2))).symm
      have hinj : ∀ q₁ ∈ dom, ∀ q₂ ∈ dom,
          (q₁.2, q₁.1 + 2 - q₁.2) = (q₂.2, q₂.1 + 2 - q₂.2) → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ heq
        simp only [dom, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hq₁ hq₂
        have h1 : q₁.2 = q₂.2 := congrArg Prod.fst heq
        have h2 : q₁.1 + 2 - q₁.2 = q₂.1 + 2 - q₂.2 := congrArg Prod.snd heq
        exact Sigma.ext (by omega) (by rw [h1])
      have himg : ∑ q ∈ dom, f (q.2, q.1 + 2 - q.2) =
          ∑ p ∈ dom.image (fun q : Sigma (fun _ : ℕ ↦ ℕ) ↦ (q.2, q.1 + 2 - q.2)), f p :=
        (Finset.sum_image (f := f) fun q₁ hq₁ q₂ hq₂ heq ↦
          hinj q₁ (Finset.mem_coe.mp hq₁) q₂ (Finset.mem_coe.mp hq₂) heq).symm
      rw [hsig, himg]
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (t := Finset.range (K + 2) ×ˢ Finset.range (K + 2)) ?_ fun _ _ _ ↦
        mul_nonneg (mul_nonneg (magnusMajorant_nonneg _) (pow_nonneg hx0 _))
          (mul_nonneg (magnusMajorant_nonneg _) (pow_nonneg hx0 _))).trans_eq ?_
      · intro p hp
        simp only [dom, Finset.mem_image, Finset.mem_sigma, Finset.mem_range,
          Finset.mem_Icc] at hp
        rcases hp with ⟨q, hq, rfl⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      · rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
    calc
      ∑ n ∈ Finset.range (K + 3), magnusMajorant n * x ^ n
          = x + (1 / 2 : ℝ) * ∑ m ∈ Finset.range (K + 1),
              ∑ j ∈ Finset.Icc 1 (m + 1), f (j, m + 2 - j) := hsum_split
      _ ≤ x + (1 / 2 : ℝ) * S ^ 2 := by gcongr
      _ ≤ x + (1 / 2 : ℝ) * y ^ 2 := by gcongr
      _ = y := hy_eq

/-- Summability of `magnusMajorant n * x ^ n` for `0 ≤ x ≤ 1 / 2`. -/
theorem summable_magnusMajorant {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Summable fun n : ℕ ↦ magnusMajorant n * x ^ n :=
  summable_of_sum_range_le (fun n ↦ mul_nonneg (magnusMajorant_nonneg n) (pow_nonneg hx0 n))
    fun K ↦ match K with
    | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty]
      have hsqrt1 : Real.sqrt (1 - 2 * x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      linarith
    | K + 1 => sum_magnusMajorant_le hx0 hx K

/-- Sum bound `∑' n, magnusMajorant n * x ^ n ≤ 1 - √(1 - 2 * x)` for `0 ≤ x ≤ 1 / 2`. -/
theorem tsum_magnusMajorant_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (∑' n : ℕ, magnusMajorant n * x ^ n) ≤ 1 - Real.sqrt (1 - 2 * x) :=
  Real.tsum_le_of_sum_range_le
    (fun n ↦ mul_nonneg (magnusMajorant_nonneg n) (pow_nonneg hx0 n))
    fun K ↦ match K with
    | 0 => by
      simp only [Finset.range_zero, Finset.sum_empty]
      have hsqrt1 : Real.sqrt (1 - 2 * x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      linarith
    | K + 1 => sum_magnusMajorant_le hx0 hx K

/-- Derivative majorant summability `∑' m, (m + 1) * magnusMajorant (m + 1) * x ^ m` for
`0 ≤ x < 1 / 2`. -/
theorem summable_succ_mul_magnusMajorant {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 2) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) * x ^ m := by
  obtain ⟨r₁, hr₁_pos, hr₁_lt, hxr₁⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < 1 / 2 ∧ x < r₁ :=
    ⟨(x + 1 / 2) / 2, by linarith, by linarith, by linarith⟩
  have hs_r₁ := summable_magnusMajorant hr₁_pos.le hr₁_lt.le
  have htsum_r₁ : ∑' n : ℕ, magnusMajorant n * r₁ ^ n ≤ 1 :=
    (tsum_magnusMajorant_le hr₁_pos.le hr₁_lt.le).trans (by
      linarith [Real.sqrt_nonneg (1 - 2 * r₁)])
  have hterm_le (m : ℕ) : magnusMajorant (m + 1) * r₁ ^ (m + 1) ≤ 1 :=
    (hs_r₁.le_tsum (m + 1) fun n _ ↦ mul_nonneg (magnusMajorant_nonneg n)
      (pow_nonneg hr₁_pos.le n)).trans htsum_r₁
  have hlt : ‖x / r₁‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one hr₁_pos]; exact hxr₁
  have hgeom : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (x / r₁) ^ m * r₁⁻¹ := by
    have h1 : Summable fun m : ℕ ↦ (m : ℝ) * (x / r₁) ^ m := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hlt
    have h2 : Summable fun m : ℕ ↦ (x / r₁) ^ m := summable_geometric_of_norm_lt_one hlt
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      (h1.add h2).mul_right r₁⁻¹
  refine hgeom.of_nonneg_of_le (fun m ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (magnusMajorant_nonneg _)) (pow_nonneg hx0 _)) fun m ↦ ?_
  have hpow : r₁ ^ (m + 1) = r₁ * r₁ ^ m := _root_.pow_succ' r₁ m
  calc
    ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) * x ^ m
        = ((m + 1 : ℕ) : ℝ) * (magnusMajorant (m + 1) * r₁ ^ (m + 1)) * (x / r₁) ^ m * r₁⁻¹ := by
          rw [div_pow, hpow]; field_simp [hr₁_pos.ne']
    _ ≤ ((m + 1 : ℕ) : ℝ) * 1 * (x / r₁) ^ m * r₁⁻¹ := by gcongr; exact hterm_le m
    _ = ((m + 1 : ℕ) : ℝ) * (x / r₁) ^ m * r₁⁻¹ := by ring

/-- Nested commutator coefficient `S_m^{(k)}(ω; t)` in the Magnus expansion recursion. -/
def magnusBracket (A : ℝ → R) (ω : ℕ → ℝ → R) : ℕ → ℕ → ℝ → R
  | 0, 0, t => A t
  | 0, _ + 1, _ => 0
  | k + 1, m, t => ∑ j ∈ Finset.Icc 1 m, (ω j t * magnusBracket A ω k (m - j) t -
      magnusBracket A ω k (m - j) t * ω j t)

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
@[simp]
theorem magnusBracket_zero_zero (A : ℝ → R) (ω : ℕ → ℝ → R) (t : ℝ) :
    magnusBracket A ω 0 0 t = A t := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
@[simp]
theorem magnusBracket_zero_succ (A : ℝ → R) (ω : ℕ → ℝ → R) (m : ℕ) (t : ℝ) :
    magnusBracket A ω 0 (m + 1) t = 0 := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem magnusBracket_succ (A : ℝ → R) (ω : ℕ → ℝ → R) (k m : ℕ) (t : ℝ) :
    magnusBracket A ω (k + 1) m t = ∑ j ∈ Finset.Icc 1 m,
      (ω j t * magnusBracket A ω k (m - j) t - magnusBracket A ω k (m - j) t * ω j t) := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem magnusBracket_eq_zero_of_lt (A : ℝ → R) (ω : ℕ → ℝ → R) :
    ∀ {k m : ℕ} (t : ℝ), m < k → magnusBracket A ω k m t = 0
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, t, hm => by
    rw [magnusBracket_succ]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      rw [magnusBracket_eq_zero_of_lt A ω t (by omega), mul_zero, zero_mul, sub_self]

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem magnusBracket_congr (A : ℝ → R) {ω₁ ω₂ : ℕ → ℝ → R} {m : ℕ} {t : ℝ}
    (hω : ∀ j ∈ Finset.Icc 1 m, ω₁ j t = ω₂ j t) :
    ∀ k p : ℕ, p ≤ m → magnusBracket A ω₁ k p t = magnusBracket A ω₂ k p t
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | k + 1, p, hp => by
    rw [magnusBracket_succ, magnusBracket_succ]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [hω j (Finset.mem_Icc.mpr ⟨hj.1, hj.2.trans hp⟩),
      magnusBracket_congr A hω k (p - j) (by omega)]

/-- The recursive `n`-th Magnus expansion term `Ω_n(t)`. -/
def magnusTerm (A : ℝ → R) : ℕ → ℝ → R
  | 0, _ => 0
  | m + 1, t => ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range (m + 1),
      ((bernoulli k / k.factorial : ℚ) : ℝ) •
        magnusBracket A (fun j u ↦ if _hjm : j ≤ m then magnusTerm A j u else 0) k m s
termination_by n _ => n
decreasing_by exact Nat.lt_succ_of_le ‹_›

omit [CompleteSpace R] in
@[simp]
theorem magnusTerm_zero (A : ℝ → R) (t : ℝ) : magnusTerm A 0 t = 0 := by simp [magnusTerm]

/-- Integrand `ω_{m+1}(s)` whose integral from `0` to `t` is `magnusTerm A (m + 1) t`. -/
def magnusIntegrand (A : ℝ → R) (m : ℕ) (s : ℝ) : R :=
  ∑ k ∈ Finset.range (m + 1),
    ((bernoulli k / k.factorial : ℚ) : ℝ) • magnusBracket A (magnusTerm A) k m s

omit [CompleteSpace R] in
theorem magnusIntegrand_def (A : ℝ → R) (m : ℕ) (s : ℝ) :
    magnusIntegrand A m s = ∑ k ∈ Finset.range (m + 1),
      ((bernoulli k / k.factorial : ℚ) : ℝ) • magnusBracket A (magnusTerm A) k m s := rfl

omit [CompleteSpace R] in
/-- Recurrence `magnusTerm A (m + 1) t = ∫ s in 0..t, magnusIntegrand A m s`. -/
theorem magnusTerm_succ (A : ℝ → R) (m : ℕ) (t : ℝ) :
    magnusTerm A (m + 1) t = ∫ s in (0 : ℝ)..t, magnusIntegrand A m s := by
  conv_lhs => rw [magnusTerm]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [magnusIntegrand_def]
  refine Finset.sum_congr rfl fun k _ ↦
    congrArg _ (magnusBracket_congr A (fun j hj ↦ ?_) k m le_rfl)
  rw [Finset.mem_Icc] at hj; simp [hj.2]

omit [CompleteSpace R] in
@[simp]
theorem magnusTerm_succ_zero (A : ℝ → R) (m : ℕ) : magnusTerm A (m + 1) 0 = 0 := by
  rw [magnusTerm_succ, intervalIntegral.integral_same]

/-- The **Magnus expansion series** `Ω_A(t) = ∑' n, magnusTerm A n t`. -/
def magnusSum (A : ℝ → R) (t : ℝ) : R := ∑' n : ℕ, magnusTerm A n t

omit [CompleteSpace R] in
theorem magnusSum_def (A : ℝ → R) (t : ℝ) : magnusSum A t = ∑' n : ℕ, magnusTerm A n t := rfl

omit [CompleteSpace R] in
@[simp]
theorem magnusSum_zero (A : ℝ → R) : magnusSum A 0 = 0 := by
  rw [magnusSum_def, tsum_eq_single 0]
  · simp
  · intro n hn; cases n with | zero => exact (hn rfl).elim | succ m => simp

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem continuousOn_magnusBracket {A : ℝ → R} {ω : ℕ → ℝ → R} {T : ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hω : ∀ j, ContinuousOn (ω j) (Icc 0 T)) :
    ∀ k m : ℕ, ContinuousOn (magnusBracket A ω k m) (Icc 0 T)
  | 0, 0 => hA
  | 0, _ + 1 => continuousOn_const
  | k + 1, m => by
    rw [show magnusBracket A ω (k + 1) m = fun t ↦ ∑ j ∈ Finset.Icc 1 m,
        (ω j t * magnusBracket A ω k (m - j) t -
          magnusBracket A ω k (m - j) t * ω j t) from funext (magnusBracket_succ A ω k m)]
    refine Finset.Icc 1 m |>.induction_on continuousOn_const fun j s hj ih ↦ ?_
    simp_rw [Finset.sum_insert hj]
    exact (((hω j).mul (continuousOn_magnusBracket hA hω k (m - j))).sub
      ((continuousOn_magnusBracket hA hω k (m - j)).mul (hω j))).add ih

omit [CompleteSpace R] in
/-- Continuity of every `magnusTerm A n` on `[0, T]` when `A` is continuous on `[0, T]`. -/
theorem continuousOn_magnusTerm {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) :
    ∀ n : ℕ, ContinuousOn (magnusTerm A n) (Icc 0 T) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [show magnusTerm A 0 = fun _ ↦ 0 from funext (magnusTerm_zero A)]
      exact continuousOn_const
    | succ m =>
      have hint_c : ContinuousOn (magnusIntegrand A m) (Icc 0 T) := by
        rw [show magnusIntegrand A m = fun s ↦ ∑ k ∈ Finset.range (m + 1),
            ((bernoulli k / k.factorial : ℚ) : ℝ) • magnusBracket A (magnusTerm A) k m s from
          funext (magnusIntegrand_def A m)]
        refine Finset.range (m + 1) |>.induction_on continuousOn_const fun k fs hk ihs ↦ ?_
        have hsub : ContinuousOn
            (magnusBracket A (fun j u ↦ if j ≤ m then magnusTerm A j u else 0) k m) (Icc 0 T) :=
          continuousOn_magnusBracket hA (fun j ↦ by
            by_cases hj : j ≤ m
            · simpa [hj] using ih j (Nat.lt_succ_of_le hj)
            · simpa [hj] using continuousOn_const) k m
        have hcongr : ContinuousOn (magnusBracket A (magnusTerm A) k m) (Icc 0 T) :=
          hsub.congr fun s _ ↦ magnusBracket_congr A (fun j hj ↦ by
            rw [Finset.mem_Icc] at hj; simp [hj.2]) k m le_rfl
        simp_rw [Finset.sum_insert hk]
        exact (ContinuousOn.smul continuousOn_const hcongr).add ihs
      rw [show magnusTerm A (m + 1) = fun t ↦ ∫ s in (0 : ℝ)..t, magnusIntegrand A m s from
        funext (magnusTerm_succ A m)]
      exact continuousOn_primitive_Icc hT hint_c

omit [CompleteSpace R] in
/-- Continuity of `magnusIntegrand A m` on `[0, T]`. -/
theorem continuousOn_magnusIntegrand {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (m : ℕ) :
    ContinuousOn (magnusIntegrand A m) (Icc 0 T) := by
  rw [show magnusIntegrand A m = fun s ↦ ∑ k ∈ Finset.range (m + 1),
      ((bernoulli k / k.factorial : ℚ) : ℝ) • magnusBracket A (magnusTerm A) k m s from
    funext (magnusIntegrand_def A m)]
  induction (Finset.range (m + 1)) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert k fs hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (ContinuousOn.smul continuousOn_const
      (continuousOn_magnusBracket hA (continuousOn_magnusTerm hT hA) k m)).add ih

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private theorem norm_magnusBracket_le {A : ℝ → R} {ω : ℕ → ℝ → R} {a : ℝ} {m : ℕ} {s : ℝ}
    (ha : 0 ≤ a) (hω : ∀ j ∈ Finset.Icc 1 m, ‖ω j s‖ ≤ magnusMajorant j * a ^ j) :
    ∀ k p : ℕ, p ≤ m →
      ‖magnusBracket A ω k p s‖ ≤ 2 ^ k * majorantBracket k p * a ^ p * ‖A s‖
  | 0, 0, _ => by simp
  | 0, _ + 1, _ => by simp
  | k + 1, p, hp => by
    rw [magnusBracket_succ, majorantBracket_succ]
    calc
      ‖∑ j ∈ Finset.Icc 1 p, (ω j s * magnusBracket A ω k (p - j) s -
          magnusBracket A ω k (p - j) s * ω j s)‖
          ≤ ∑ j ∈ Finset.Icc 1 p, (2 * ‖ω j s‖ * ‖magnusBracket A ω k (p - j) s‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          have h1 : ‖ω j s * magnusBracket A ω k (p - j) s -
              magnusBracket A ω k (p - j) s * ω j s‖ ≤
              ‖ω j s‖ * ‖magnusBracket A ω k (p - j) s‖ +
              ‖magnusBracket A ω k (p - j) s‖ * ‖ω j s‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
          linarith)
      _ ≤ ∑ j ∈ Finset.Icc 1 p, 2 * (magnusMajorant j * a ^ j) *
            (2 ^ k * majorantBracket k (p - j) * a ^ (p - j) * ‖A s‖) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have h0 : 0 ≤ magnusMajorant j * a ^ j :=
            mul_nonneg (magnusMajorant_nonneg j) (pow_nonneg ha j)
          gcongr
          · exact hω j (Finset.mem_Icc.mpr ⟨hj.1, hj.2.trans hp⟩)
          · exact norm_magnusBracket_le ha hω k (p - j) (by omega)
      _ = 2 ^ (k + 1) * (∑ j ∈ Finset.Icc 1 p, magnusMajorant j * majorantBracket k (p - j)) *
            a ^ p * ‖A s‖ := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          have hexp : a ^ j * a ^ (p - j) = a ^ p := by rw [← pow_add]; congr 1; omega
          calc
            2 * (magnusMajorant j * a ^ j) *
                (2 ^ k * majorantBracket k (p - j) * a ^ (p - j) * ‖A s‖)
                = (2 * 2 ^ k) * (magnusMajorant j * majorantBracket k (p - j)) *
                    (a ^ j * a ^ (p - j)) * ‖A s‖ := by ring
            _ = 2 ^ (k + 1) * (magnusMajorant j * majorantBracket k (p - j)) *
                  a ^ p * ‖A s‖ := by rw [← _root_.pow_succ' 2 k, hexp]

omit [CompleteSpace R] in
private theorem sum_norm_bernoulliBracket_le {A : ℝ → R} {m : ℕ} {s : ℝ}
    (ha : 0 ≤ ∫ u in (0 : ℝ)..s, ‖A u‖)
    (hω : ∀ j ∈ Finset.Icc 1 m,
      ‖magnusTerm A j s‖ ≤ magnusMajorant j * (∫ u in (0 : ℝ)..s, ‖A u‖) ^ j) :
    (∑ k ∈ Finset.range (m + 1), ‖((bernoulli k / k.factorial : ℚ) : ℝ) •
        magnusBracket A (magnusTerm A) k m s‖) ≤
      ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) *
        ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖) := by
  calc
    ∑ k ∈ Finset.range (m + 1),
        ‖((bernoulli k / k.factorial : ℚ) : ℝ) • magnusBracket A (magnusTerm A) k m s‖
        ≤ ∑ k ∈ Finset.range (m + 1), |((bernoulli k / k.factorial : ℚ) : ℝ)| *
            (2 ^ k * majorantBracket k m * (∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (norm_magnusBracket_le ha hω k m le_rfl) (abs_nonneg _)
    _ ≤ ∑ k ∈ Finset.range (m + 1),
          majorantBracket k m * ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hBr : |((bernoulli k / k.factorial : ℚ) : ℝ)| * 2 ^ k ≤ 1 := by
            simpa only [Rat.cast_div, Rat.cast_natCast] using
              NormedSpace.abs_bernoulli_div_factorial_mul_two_pow_le_one k
          rw [show |((bernoulli k / k.factorial : ℚ) : ℝ)| *
              (2 ^ k * majorantBracket k m * (∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖) =
              (|((bernoulli k / k.factorial : ℚ) : ℝ)| * 2 ^ k) *
                (majorantBracket k m * ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖)) by ring]
          exact mul_le_of_le_one_left (mul_nonneg (majorantBracket_nonneg k m)
            (mul_nonneg (pow_nonneg ha m) (norm_nonneg _))) hBr
    _ = ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) *
          ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖) := by
          rw [← Finset.sum_mul, sum_majorantBracket_eq]

omit [CompleteSpace R] in
/-- Quadratic majorant norm estimate for `magnusTerm A n t`. -/
theorem norm_magnusTerm_le {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T)) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Icc 0 T →
      ‖magnusTerm A n t‖ ≤ magnusMajorant n * (∫ u in (0 : ℝ)..t, ‖A u‖) ^ n
  | 0, _, _ => by simp
  | m + 1, t, ht => by
    have ih (j : ℕ) (_hj : j ≤ m) {s : ℝ} (hs : s ∈ Icc 0 T) :
        ‖magnusTerm A j s‖ ≤ magnusMajorant j * (∫ u in (0 : ℝ)..s, ‖A u‖) ^ j :=
      norm_magnusTerm_le hT hA j hs
    have hna : ContinuousOn (fun s ↦ ‖A s‖) (Icc 0 T) := continuous_norm.comp_continuousOn hA
    have ha_cont := continuousOn_primitive_Icc hT hna
    have hbound_int : IntervalIntegrable (fun s ↦ ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) *
        ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖)) volume 0 t :=
      (ContinuousOn.const_mul (((ha_cont.mono (Icc_subset_Icc_right ht.2)).pow m).mul
        (hna.mono (Icc_subset_Icc_right ht.2))) _).intervalIntegrable_of_Icc ht.1
    rw [magnusTerm_succ]
    have hnorm_le :
        ‖∫ s in (0 : ℝ)..t, magnusIntegrand A m s‖ ≤
          ∫ s in (0 : ℝ)..t, ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) *
            ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs ↦ ?_) hbound_int
      have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..s, ‖A u‖ :=
        intervalIntegral.integral_nonneg hsIcc.1 fun _ _ ↦ norm_nonneg _
      rw [magnusIntegrand_def]
      exact (norm_sum_le _ _).trans (sum_norm_bernoulliBracket_le ha_nn fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; exact ih j hj.2 hsIcc)
    refine hnorm_le.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_norm_eq hT hA m ht]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
termination_by n => n

omit [CompleteSpace R] in
/-- Norm estimate for `magnusIntegrand A m s` on `[0, T]`. -/
theorem norm_magnusIntegrand_le {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (m : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖magnusIntegrand A m s‖ ≤ ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) *
      ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖) := by
  have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..s, ‖A u‖ :=
    intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ norm_nonneg _
  rw [magnusIntegrand_def]
  exact (norm_sum_le _ _).trans (sum_norm_bernoulliBracket_le ha_nn
    fun j _ ↦ norm_magnusTerm_le hT hA j hs)

omit [CompleteSpace R] in
/-- Uniform norm summability for `magnusSum A t` when `∫₀ᵀ ‖A‖ ≤ 1 / 2`. -/
theorem summable_norm_magnusTerm {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ s in (0 : ℝ)..T, ‖A s‖ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable fun n : ℕ ↦ ‖magnusTerm A n t‖ := by
  have ha_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖A s‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  exact (summable_magnusMajorant ha_nn ((integral_norm_mono hT hA ht).trans hbound)).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ norm_magnusTerm_le hT hA n ht

omit [CompleteSpace R] in
/-- Quantitative norm bound `‖magnusSum A t‖ ≤ 1 - √(1 - 2 ∫₀ᵗ ‖A‖)`. -/
theorem norm_magnusSum_le {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (hbound : ∫ s in (0 : ℝ)..T, ‖A s‖ ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖magnusSum A t‖ ≤ 1 - Real.sqrt (1 - 2 * ∫ s in (0 : ℝ)..t, ‖A s‖) := by
  have ha_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖A s‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  have ha_le : ∫ s in (0 : ℝ)..t, ‖A s‖ ≤ 1 / 2 := (integral_norm_mono hT hA ht).trans hbound
  have hsum_t := summable_norm_magnusTerm hT hA hbound ht
  rw [magnusSum_def]
  exact (norm_tsum_le_tsum_norm hsum_t).trans
    ((hsum_t.tsum_le_tsum (fun n ↦ norm_magnusTerm_le hT hA n ht)
      (summable_magnusMajorant ha_nn ha_le)).trans (tsum_magnusMajorant_le ha_nn ha_le))

/-- Truncation error bound for partial sums of the Magnus expansion. -/
theorem norm_magnusSum_sub_partialSum_le {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ s in (0 : ℝ)..T, ‖A s‖ ≤ 1 / 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) :
    ‖magnusSum A t - ∑ n ∈ Finset.range N, magnusTerm A n t‖ ≤
      ∑' n : ℕ, magnusMajorant (n + N) * (∫ s in (0 : ℝ)..t, ‖A s‖) ^ (n + N) := by
  have ha_nn : 0 ≤ ∫ s in (0 : ℝ)..t, ‖A s‖ :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
  have hs := (summable_norm_magnusTerm hT hA hbound ht).of_norm
  have hsplit : magnusSum A t - ∑ n ∈ Finset.range N, magnusTerm A n t =
      ∑' n : ℕ, magnusTerm A (n + N) t := by
    rw [magnusSum_def, ← hs.sum_add_tsum_nat_add N]; abel
  have hs_shift : Summable fun n : ℕ ↦ ‖magnusTerm A (n + N) t‖ :=
    (summable_norm_magnusTerm hT hA hbound ht).comp_injective (add_left_injective N)
  have hm_shift : Summable fun n : ℕ ↦
      magnusMajorant (n + N) * (∫ s in (0 : ℝ)..t, ‖A s‖) ^ (n + N) :=
    (summable_magnusMajorant ha_nn ((integral_norm_mono hT hA ht).trans hbound)).comp_injective
      (add_left_injective N)
  rw [hsplit]
  exact (norm_tsum_le_tsum_norm hs_shift).trans
    (hs_shift.tsum_le_tsum (fun n ↦ norm_magnusTerm_le hT hA (n + N) ht) hm_shift)

/-- Continuity of `magnusSum A` on `[0, T]` when `∫₀ᵀ ‖A‖ ≤ 1 / 2`. -/
theorem continuousOn_magnusSum {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ s in (0 : ℝ)..T, ‖A s‖ ≤ 1 / 2) :
    ContinuousOn (magnusSum A) (Icc 0 T) := by
  have hT_nn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖A s‖ :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hunif : TendstoUniformlyOn (fun fs t ↦ ∑ n ∈ fs, magnusTerm A n t)
      (magnusSum A) atTop (Icc 0 T) := by
    refine tendstoUniformlyOn_tsum (summable_magnusMajorant hT_nn hbound) fun n t ht ↦ ?_
    have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..t, ‖A u‖ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
    exact (norm_magnusTerm_le hT hA n ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_nn (integral_norm_mono hT hA ht) n)
        (magnusMajorant_nonneg n))
  refine hunif.continuousOn (Eventually.of_forall fun fs ↦ ?_).frequently
  induction fs using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert n fs hn ih =>
    simp_rw [Finset.sum_insert hn]
    exact (continuousOn_magnusTerm hT hA n).add ih

omit [CompleteSpace R] in
private theorem summable_norm_magnusBracket {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2)
    {s : ℝ} (hs : s ∈ Icc 0 T) (k : ℕ) :
    Summable fun m : ℕ ↦ ‖magnusBracket A (magnusTerm A) k m s‖ := by
  have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..s, ‖A u‖ :=
    intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ norm_nonneg _
  have ha_lt : ∫ u in (0 : ℝ)..s, ‖A u‖ < 1 / 2 := (integral_norm_mono hT hA hs).trans_lt hbound
  have hmaj : Summable fun m : ℕ ↦
      2 ^ k * (((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) * (∫ u in (0 : ℝ)..s, ‖A u‖) ^ m) *
        ‖A s‖ :=
    ((summable_succ_mul_magnusMajorant ha_nn ha_lt).mul_left (2 ^ k)).mul_right ‖A s‖
  refine hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  have hmb_le : majorantBracket k m ≤ ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) := by
    rw [← sum_majorantBracket_eq m]
    rcases le_or_gt k m with hkm | hkm
    · exact Finset.single_le_sum (fun j _ ↦ majorantBracket_nonneg j m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
    · rw [majorantBracket_eq_zero_of_lt hkm]
      exact Finset.sum_nonneg fun j _ ↦ majorantBracket_nonneg j m
  calc
    ‖magnusBracket A (magnusTerm A) k m s‖
        ≤ 2 ^ k * majorantBracket k m * (∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖ :=
      norm_magnusBracket_le ha_nn (fun j _ ↦ norm_magnusTerm_le hT hA j hs) k m le_rfl
    _ ≤ 2 ^ k * (((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1)) *
          (∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖ := by gcongr
    _ = _ := by ring

private theorem continuousCommutator_pow_apply_eq_tsum {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∀ k : ℕ, ((continuousCommutator ℝ (magnusSum A s)) ^ k) (A s) =
      ∑' m : ℕ, magnusBracket A (magnusTerm A) k m s
  | 0 => by
    change A s = ∑' m : ℕ, magnusBracket A (magnusTerm A) 0 m s
    rw [tsum_eq_single 0]
    · simp
    · intro m hm; cases m with | zero => exact (hm rfl).elim | succ m => simp
  | k + 1 => by
    have ih := continuousCommutator_pow_apply_eq_tsum hT hA hbound hs k
    have hsum_S := summable_norm_magnusBracket hT hA hbound hs k
    have hsum_Ω := summable_norm_magnusTerm hT hA hbound.le hs
    rw [show (continuousCommutator ℝ (magnusSum A s)) ^ (k + 1) =
        continuousCommutator ℝ (magnusSum A s) *
          (continuousCommutator ℝ (magnusSum A s)) ^ k from _root_.pow_succ' _ k]
    change continuousCommutator ℝ (magnusSum A s)
        (((continuousCommutator ℝ (magnusSum A s)) ^ k) (A s)) =
      ∑' m : ℕ, magnusBracket A (magnusTerm A) (k + 1) m s
    rw [continuousCommutator_apply, ih, magnusSum_def,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_Ω hsum_S,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_S hsum_Ω]
    have hsum_L := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_Ω hsum_S).of_norm
    have hsum_R := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsum_S hsum_Ω).of_norm
    rw [← hsum_L.tsum_sub hsum_R]
    refine tsum_congr fun m ↦ ?_
    have hswapR :
        (∑ kl ∈ Finset.antidiagonal m,
            magnusBracket A (magnusTerm A) k kl.1 s * magnusTerm A kl.2 s) =
          ∑ kl ∈ Finset.antidiagonal m,
            magnusBracket A (magnusTerm A) k kl.2 s * magnusTerm A kl.1 s :=
      Finset.Nat.sum_antidiagonal_swap (n := m)
        (f := fun p : ℕ × ℕ ↦ magnusBracket A (magnusTerm A) k p.2 s * magnusTerm A p.1 s)
    rw [hswapR, ← Finset.sum_sub_distrib, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ', magnusTerm_zero, zero_mul, mul_zero, sub_self, add_zero,
      magnusBracket_succ]
    refine Finset.sum_bij (fun i _ ↦ i + 1)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ rfl)

private theorem tsum_magnusIntegrand_eq_magnusDexpInv {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    (∑' m : ℕ, magnusIntegrand A m s) = magnusDexpInv (magnusSum A s) (A s) := by
  have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..s, ‖A u‖ :=
    intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ norm_nonneg _
  have ha_lt : ∫ u in (0 : ℝ)..s, ‖A u‖ < 1 / 2 := (integral_norm_mono hT hA hs).trans_lt hbound
  have hnorm_sum : ‖magnusSum A s‖ < Real.pi := by
    have hsqrt : 0 < Real.sqrt (1 - 2 * ∫ u in (0 : ℝ)..s, ‖A u‖) := Real.sqrt_pos.mpr (by linarith)
    exact (norm_magnusSum_le hT hA hbound.le hs).trans_lt (by linarith [Real.pi_gt_three])
  have had : ‖continuousCommutator ℝ (magnusSum A s)‖ < 2 * Real.pi :=
    (norm_continuousCommutator_le _).trans_lt (by linarith)
  let F : ℕ × ℕ → R := fun mk ↦
    ((bernoulli mk.2 / mk.2.factorial : ℚ) : ℝ) • magnusBracket A (magnusTerm A) mk.2 mk.1 s
  have h_unc : Summable fun mk : ℕ × ℕ ↦ ‖F mk‖ := by
    have h_m (m : ℕ) : Summable fun k : ℕ ↦ ‖F (m, k)‖ :=
      summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        simp [F, magnusBracket_eq_zero_of_lt A (magnusTerm A) s hk]
    have h_sum_m : Summable fun m : ℕ ↦ ∑' k : ℕ, ‖F (m, k)‖ := by
      have hmaj : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) *
          (∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖ :=
        (summable_succ_mul_magnusMajorant ha_nn ha_lt).mul_right ‖A s‖
      refine hmaj.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
      have hfin : (∑' k : ℕ, ‖F (m, k)‖) = ∑ k ∈ Finset.range (m + 1), ‖F (m, k)‖ :=
        tsum_eq_sum fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          simp [F, magnusBracket_eq_zero_of_lt A (magnusTerm A) s hk]
      rw [hfin]
      exact (sum_norm_bernoulliBracket_le ha_nn fun j _ ↦ norm_magnusTerm_le hT hA j hs).trans_eq
        (by ring)
    exact (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨h_m, h_sum_m⟩
  have hF_sum : Summable F := h_unc.of_norm
  have hF_unc : Summable (Function.uncurry fun m k ↦ F (m, k)) :=
    hF_sum.congr fun ⟨_, _⟩ ↦ rfl
  have hswap : (∑' m : ℕ, ∑' k : ℕ, F (m, k)) = ∑' k : ℕ, ∑' m : ℕ, F (m, k) :=
    (Summable.tsum_comm' (f := fun m k ↦ F (m, k)) hF_unc
      (fun m ↦ hF_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2)
      (fun k ↦ hF_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1)).symm
  have h_lhs : (∑' m : ℕ, magnusIntegrand A m s) = ∑' m : ℕ, ∑' k : ℕ, F (m, k) :=
    tsum_congr fun m ↦ (tsum_eq_sum fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [magnusBracket_eq_zero_of_lt A (magnusTerm A) s hk]).symm
  have h_rhs : magnusDexpInv (magnusSum A s) (A s) = ∑' k : ℕ, ∑' m : ℕ, F (m, k) := by
    have hap := (ContinuousLinearMap.apply ℝ R (A s)).map_tsum
      (NormedSpace.summable_bernoulliDivExpSubOne had)
    rw [magnusDexpInv_def, NormedSpace.bernoulliDivExpSubOne_def]
    change ContinuousLinearMap.apply ℝ R (A s) _ = _
    rw [hap]
    refine tsum_congr fun k ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, smul_apply,
      continuousCommutator_pow_apply_eq_tsum hT hA hbound hs k]
    exact ((summable_norm_magnusBracket hT hA hbound hs k).of_norm.tsum_const_smul _).symm
  rw [h_lhs, h_rhs, hswap]

private theorem continuousOn_tsum_magnusIntegrand {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2) :
    ContinuousOn (fun s ↦ ∑' m : ℕ, magnusIntegrand A m s) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hT_nn : 0 ≤ ∫ u in (0 : ℝ)..T, ‖A u‖ :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _
  have hsum := (summable_succ_mul_magnusMajorant hT_nn hbound).mul_right (max M 0)
  have hunif : TendstoUniformlyOn (fun fs s ↦ ∑ m ∈ fs, magnusIntegrand A m s)
      (fun s ↦ ∑' m : ℕ, magnusIntegrand A m s) atTop (Icc 0 T) := by
    refine tendstoUniformlyOn_tsum hsum fun m s hs ↦ ?_
    have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..s, ‖A u‖ :=
      intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ norm_nonneg _
    have hAs : ‖A s‖ ≤ max M 0 := (hM s hs).trans (le_max_left _ _)
    refine (norm_magnusIntegrand_le hT hA m hs).trans ?_
    have hpow : (∫ u in (0 : ℝ)..s, ‖A u‖) ^ m ≤ (∫ u in (0 : ℝ)..T, ‖A u‖) ^ m :=
      pow_le_pow_left₀ ha_nn (integral_norm_mono hT hA hs) m
    have hmul := mul_le_mul hpow hAs (norm_nonneg _) (pow_nonneg hT_nn m)
    exact (mul_le_mul_of_nonneg_left hmul (mul_nonneg (Nat.cast_nonneg _)
      (magnusMajorant_nonneg (m + 1)))).trans_eq (by ring)
  refine hunif.continuousOn (Eventually.of_forall fun fs ↦ ?_).frequently
  induction fs using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert m fs hm ih =>
    simp_rw [Finset.sum_insert hm]
    exact (continuousOn_magnusIntegrand hT hA m).add ih

/-- Integral equation `magnusSum A t = ∫ s in 0..t, magnusDexpInv (magnusSum A s) (A s)` on
`[0, T]` when `∫₀ᵀ ‖A‖ < 1 / 2`. -/
theorem magnusSum_eq_integral_magnusDexpInv {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    magnusSum A t = ∫ s in (0 : ℝ)..t, magnusDexpInv (magnusSum A s) (A s) := by
  have h_integrable (m : ℕ) :
      Integrable (magnusIntegrand A m) (volume.restrict (Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp
      (((continuousOn_magnusIntegrand hT hA m).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
  have h_norm_sum : Summable fun m : ℕ ↦ ∫ s in Ioc 0 t, ‖magnusIntegrand A m s‖ := by
    have ha_nn : 0 ≤ ∫ u in (0 : ℝ)..t, ‖A u‖ :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ norm_nonneg _
    have hmaj : Summable fun m : ℕ ↦
        magnusMajorant (m + 1) * (∫ u in (0 : ℝ)..t, ‖A u‖) ^ (m + 1) :=
      (summable_magnusMajorant ha_nn
        ((integral_norm_mono hT hA ht).trans hbound.le)).comp_injective Nat.succ_injective
    refine hmaj.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hna : ContinuousOn (fun s ↦ ‖A s‖) (Icc 0 T) := continuous_norm.comp_continuousOn hA
    have ha_cont := continuousOn_primitive_Icc hT hna
    have hbound_int : IntervalIntegrable (fun s ↦ ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) *
        ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖)) volume 0 t :=
      (ContinuousOn.const_mul (((ha_cont.mono (Icc_subset_Icc_right ht.2)).pow m).mul
        (hna.mono (Icc_subset_Icc_right ht.2))) _).intervalIntegrable_of_Icc ht.1
    have hle : (∫ s in Ioc 0 t, ‖magnusIntegrand A m s‖) ≤
        ∫ s in (0 : ℝ)..t, ((m + 1 : ℕ) : ℝ) * magnusMajorant (m + 1) *
          ((∫ u in (0 : ℝ)..s, ‖A u‖) ^ m * ‖A s‖) := by
      rw [← intervalIntegral.integral_of_le ht.1]
      refine intervalIntegral.integral_mono_on ht.1
        (((continuousOn_magnusIntegrand hT hA m).norm.mono
          (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1) hbound_int fun s hs ↦
        norm_magnusIntegrand_le hT hA m ⟨hs.1, hs.2.trans ht.2⟩
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_norm_eq hT hA m ht]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm h_integrable h_norm_sum
  have hcongr : (∫ s in (0 : ℝ)..t, magnusDexpInv (magnusSum A s) (A s)) =
      ∫ s in Ioc 0 t, ∑' m : ℕ, magnusIntegrand A m s := by
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      (tsum_magnusIntegrand_eq_magnusDexpInv hT hA hbound ⟨hs.1.le, hs.2.trans ht.2⟩).symm
  rw [hcongr, ← htsum]
  have hs_t := (summable_norm_magnusTerm hT hA hbound.le ht).of_norm
  rw [magnusSum_def, hs_t.tsum_eq_zero_add, magnusTerm_zero, zero_add]
  exact tsum_congr fun m ↦ by rw [magnusTerm_succ, intervalIntegral.integral_of_le ht.1]

/-- **Magnus Expansion ODE Theorem**: for `∫₀ᵀ ‖A‖ < 1 / 2`, `magnusSum A` solves the Magnus
differential equation within `[0, T]`. -/
theorem hasDerivWithinAt_magnusSum {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (magnusSum A) (magnusDexpInv (magnusSum A t) (A t)) (Icc 0 T) t := by
  have hcont_rhs : ContinuousOn (fun s ↦ magnusDexpInv (magnusSum A s) (A s)) (Icc 0 T) :=
    (continuousOn_tsum_magnusIntegrand hT hA hbound).congr fun s hs ↦
      (tsum_magnusIntegrand_eq_magnusDexpInv hT hA hbound hs).symm
  exact (continuousOn_integral_hasDerivWithinAt hT hcont_rhs ht).congr_of_mem
    (fun s hs ↦ by simp [magnusSum_eq_integral_magnusDexpInv hT hA hbound hs]) ht

/-- **Main Magnus Expansion Theorem**: for `A` continuous on `[0, T]` with `∫₀ᵀ ‖A‖ < 1 / 2`,
`exp (magnusSum A t) = dysonSeries A t` on `[0, T]`. -/
theorem exp_magnusSum_eq_dysonSeries {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2) :
    EqOn (fun t ↦ NormedSpace.exp (magnusSum A t)) (dysonSeries A) (Icc 0 T) := by
  have hexp_cont : ContinuousOn (fun t ↦ NormedSpace.exp (magnusSum A t)) (Icc 0 T) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt).continuousOn.comp
      (continuousOn_magnusSum hT hA hbound.le) (fun _ _ ↦ mem_univ _)
  have hexp_deriv : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s ↦ NormedSpace.exp (magnusSum A s))
        (A t * NormedSpace.exp (magnusSum A t)) (Ici t) t := by
    intro t ht
    have htIcc := Ico_subset_Icc_self ht
    have hΩ_ici := (hasDerivWithinAt_magnusSum hT hA hbound htIcc).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, ht.2, fun _ hx ↦
        ⟨ht.1.trans (mem_Ici.mp hx.2), hx.1.le⟩⟩)
    have hnorm : ‖magnusSum A t‖ < Real.pi := by
      have ha_lt : ∫ u in (0 : ℝ)..t, ‖A u‖ < 1 / 2 :=
        (integral_norm_mono hT hA htIcc).trans_lt hbound
      have hsqrt : 0 < Real.sqrt (1 - 2 * ∫ u in (0 : ℝ)..t, ‖A u‖) :=
        Real.sqrt_pos.mpr (by linarith)
      exact (norm_magnusSum_le hT hA hbound.le htIcc).trans_lt (by linarith [Real.pi_gt_three])
    exact (hasDerivWithinAt_exp_iff_hasDerivWithinAt_magnusODE hΩ_ici
      (uniqueDiffWithinAt_Ici t) hnorm).mpr rfl
  exact eqOn_dysonSeries_of_hasDerivWithinAt hT hA hexp_cont hexp_deriv (by simp)

/-- Whenever `‖magnusSum A t‖ < Real.log 2`, `magnusSum A t = NormedSpace.log (dysonSeries A t)`. -/
theorem magnusSum_eq_log_dysonSeries {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hlog : ‖magnusSum A t‖ < Real.log 2) :
    magnusSum A t = NormedSpace.log (dysonSeries A t) := by
  rw [← exp_magnusSum_eq_dysonSeries hT hA hbound ht]
  exact (NormedSpace.log_exp_of_norm_lt_log_two hlog).symm

private theorem intervalIntegral_mem_of_isClosed (S : Submodule ℝ R) (hS : IsClosed (S : Set R))
    {f : ℝ → R} {a b : ℝ} (hf : ∀ t ∈ uIcc a b, f t ∈ S) :
    (∫ t in a..b, f t) ∈ S := by
  let _ : CompleteSpace S := hS.completeSpace_coe
  let e : S →ₗᵢ[ℝ] R := ⟨S.subtype, fun _ ↦ rfl⟩
  let clamp : ℝ → ℝ := fun t ↦ max (min a b) (min t (max a b))
  have hclamp_mem (t : ℝ) : clamp t ∈ uIcc a b :=
    ⟨le_max_left _ _, max_le inf_le_sup (min_le_right _ _)⟩
  have hclamp_eq {t : ℝ} (ht : t ∈ uIcc a b) : clamp t = t := by
    simp only [clamp, min_eq_left ht.2, max_eq_right ht.1]
  let g : ℝ → S := fun t ↦ ⟨f (clamp t), hf (clamp t) (hclamp_mem t)⟩
  have hcongr : (∫ t in a..b, f t) = ∫ t in a..b, e (g t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      have hc := hclamp_eq ht
      change f t = S.subtype ⟨f (clamp t), hf (clamp t) (hclamp_mem t)⟩
      simp [hc]
  rw [hcongr, e.intervalIntegral_comp_comm]
  exact (∫ t in a..b, g t).property

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Every Magnus term lies in any closed real Lie subalgebra `g` containing the values of `A`. -/
theorem magnusTerm_mem_of_isClosed (g : LieSubalgebra ℝ R) (hg : IsClosed (g : Set R))
    {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T) (hA : ∀ s ∈ Icc 0 T, A s ∈ g) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Icc 0 T → magnusTerm A n t ∈ g
  | 0, _, _ => by simp
  | m + 1, t, ht => by
    have ih (j : ℕ) (_hj : j ≤ m) {s : ℝ} (hs : s ∈ Icc 0 T) : magnusTerm A j s ∈ g :=
      magnusTerm_mem_of_isClosed g hg hT hA j hs
    have hbr : ∀ (k p : ℕ) {s : ℝ}, s ∈ Icc 0 T → p ≤ m →
        magnusBracket A (magnusTerm A) k p s ∈ g := by
      intro k; induction k with
      | zero =>
        intro p s hs _
        cases p with | zero => exact hA s hs | succ _ => exact g.zero_mem
      | succ k ihk =>
        intro p s hs hp
        rw [magnusBracket_succ]
        exact g.toSubmodule.sum_mem fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact g.lie_mem (ih j (hj.2.trans hp) hs) (ihk (p - j) hs (by omega))
    rw [magnusTerm_succ]
    refine intervalIntegral_mem_of_isClosed g.toSubmodule hg fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    rw [magnusIntegrand_def]
    exact g.toSubmodule.sum_mem fun k _ ↦ g.smul_mem _ (hbr k m ⟨hs.1, hs.2.trans ht.2⟩ le_rfl)
termination_by n _ _ => n

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Closed Lie-Subalgebra Preservation** for `magnusSum A t`. -/
theorem magnusSum_mem_of_isClosed (g : LieSubalgebra ℝ R) (hg : IsClosed (g : Set R))
    {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T) (hA_cont : ContinuousOn A (Icc 0 T))
    (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ ≤ 1 / 2) (hA : ∀ s ∈ Icc 0 T, A s ∈ g)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    magnusSum A t ∈ g := by
  rw [magnusSum_def]
  exact hg.mem_of_tendsto (summable_norm_magnusTerm hT hA_cont hbound ht).of_norm.hasSum
    (Eventually.of_forall fun fs ↦ g.toSubmodule.sum_mem fun n _ ↦
      magnusTerm_mem_of_isClosed g hg hT hA n ht)

/-- **Abelian Collapse**: if all values `A(s₁), A(s₂)` commute on `[0, T]`, then
`magnusTerm A n t = 0` for all `n ≥ 2` and `t ∈ [0, T]`. -/
theorem magnusTerm_eq_zero_of_commute {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hcomm : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, Commute (A s₁) (A s₂)) :
    ∀ (n : ℕ) {t : ℝ}, 2 ≤ n → t ∈ Icc 0 T → magnusTerm A n t = 0 := by
  have hcomm_term : ∀ (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) {s : ℝ} (hs : s ∈ Icc 0 T),
      Commute (magnusTerm A n t) (A s) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t ht s hs
      cases n with
      | zero => simp [Commute, SemiconjBy]
      | succ m =>
        have ih' (j : ℕ) (hj : j ≤ m) {u : ℝ} (hu : u ∈ Icc 0 T) := ih j (by omega) hu hs
        have hbr_comm : ∀ (k p : ℕ) {u : ℝ} (hu : u ∈ Icc 0 T), p ≤ m →
            Commute (magnusBracket A (magnusTerm A) k p u) (A s) := by
          intro k; induction k with
          | zero =>
            intro p u hu _
            cases p with | zero => exact hcomm u hu s hs | succ _ => simp [Commute, SemiconjBy]
          | succ k ihk =>
            intro p u hu hp
            rw [magnusBracket_succ]
            exact Commute.sum_left _ _ _ fun j hj ↦ by
              rw [Finset.mem_Icc] at hj
              exact ((ih' j (hj.2.trans hp) hu).mul_left (ihk (p - j) hu (by omega))).sub_left
                ((ihk (p - j) hu (by omega)).mul_left (ih' j (hj.2.trans hp) hu))
        rw [magnusTerm_succ]
        have hint : IntervalIntegrable (magnusIntegrand A m) volume 0 t :=
          ((continuousOn_magnusIntegrand hT hA_cont m).mono
            (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
        have hL := ((ContinuousLinearMap.mul ℝ R).flip (A s)).intervalIntegral_comp_comm hint
        have hR := (ContinuousLinearMap.mul ℝ R (A s)).intervalIntegral_comp_comm hint
        change (∫ u in (0 : ℝ)..t, magnusIntegrand A m u * A s) =
          (∫ u in (0 : ℝ)..t, magnusIntegrand A m u) * A s at hL
        change (∫ u in (0 : ℝ)..t, A s * magnusIntegrand A m u) =
          A s * ∫ u in (0 : ℝ)..t, magnusIntegrand A m u at hR
        rw [Commute, SemiconjBy, ← hL, ← hR]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [uIcc_of_le ht.1] at hu
        rw [magnusIntegrand_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          (hbr_comm k m ⟨hu.1, hu.2.trans ht.2⟩ le_rfl).eq]
  intro n t hn ht
  rcases n with _ | _ | k
  · omega
  · omega
  · have hbr_zero : ∀ (j p : ℕ) {s : ℝ} (hs : s ∈ Icc 0 T), 1 ≤ j →
        magnusBracket A (magnusTerm A) j p s = 0 := by
      intro j; induction j with
      | zero => intro _ _ _ h; omega
      | succ j ihj =>
        intro p s hs _
        rw [magnusBracket_succ]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        rcases j with _ | j
        · cases hpi : p - i with
          | zero => rw [magnusBracket_zero_zero]; exact sub_eq_zero.mpr (hcomm_term i hs hs).eq
          | succ _ => simp
        · rw [ihj (p - i) hs (Nat.succ_pos _), mul_zero, zero_mul, sub_self]
    rw [magnusTerm_succ]
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le ht.1] at hs
    rw [magnusIntegrand_def]
    exact Finset.sum_eq_zero fun j _ ↦ match j with
      | 0 => by simp
      | j + 1 => by rw [hbr_zero (j + 1) (k + 1) ⟨hs.1, hs.2.trans ht.2⟩ (Nat.succ_pos _),
        smul_zero]

/-- In the commuting case, `magnusSum A t = ∫ s in 0..t, A s`. -/
theorem magnusSum_eq_integral_of_commute {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hcomm : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, Commute (A s₁) (A s₂))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    magnusSum A t = ∫ s in (0 : ℝ)..t, A s := by
  rw [magnusSum_def, tsum_eq_single 1]
  · simp [magnusTerm_succ, magnusIntegrand_def]
  · intro n hn
    rcases n with _ | _ | k
    · exact magnusTerm_zero A t
    · exact (hn rfl).elim
    · exact magnusTerm_eq_zero_of_commute hT hA_cont hcomm (k + 2) (by omega) ht

/-- In the commuting case with `∫₀ᵀ ‖A‖ < 1 / 2`, `dysonSeries A t = exp (∫ s in 0..t, A s)`. -/
theorem dysonSeries_eq_exp_integral_of_commute {A : ℝ → R} {T : ℝ} (hT : 0 ≤ T)
    (hA_cont : ContinuousOn A (Icc 0 T)) (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ < 1 / 2)
    (hcomm : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, Commute (A s₁) (A s₂))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    dysonSeries A t = NormedSpace.exp (∫ s in (0 : ℝ)..t, A s) := by
  rw [← exp_magnusSum_eq_dysonSeries hT hA_cont hbound ht]
  dsimp only
  rw [magnusSum_eq_integral_of_commute hT hA_cont hcomm ht]

omit [CompleteSpace R] in
/-- Explicit first Magnus term: `Ω₁(t) = ∫ s in 0..t, A s`. -/
theorem magnusTerm_one (A : ℝ → R) (t : ℝ) :
    magnusTerm A 1 t = ∫ s in (0 : ℝ)..t, A s := by
  rw [magnusTerm_succ]; simp [magnusIntegrand_def]

omit [CompleteSpace R] in
/-- Explicit second Magnus term:
`Ω₂(t) = (1 / 2) • ∫ s₁ in 0..t, (A s₁ * Ω₁(s₁) - Ω₁(s₁) * A s₁)`. -/
theorem magnusTerm_two (A : ℝ → R) (t : ℝ) :
    magnusTerm A 2 t = (1 / 2 : ℝ) •
      ∫ s₁ in (0 : ℝ)..t, (A s₁ * magnusTerm A 1 s₁ - magnusTerm A 1 s₁ * A s₁) := by
  rw [magnusTerm_succ, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [magnusIntegrand_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one, Rat.cast_one, one_smul,
    magnusBracket_zero_succ, bernoulli_one, Nat.factorial_one, magnusBracket_succ,
    Finset.Icc_self, Finset.sum_singleton]
  norm_num [sub_eq_add_neg, smul_add, add_smul, neg_smul]; abel

omit [CompleteSpace R] in
/-- Explicit third Magnus term:
`Ω₃(t) = ∫ s in 0..t, ((-1 / 2) • [Ω₂(s), A(s)] + (1 / 12) • [Ω₁(s), [Ω₁(s), A(s)]])`. -/
theorem magnusTerm_three (A : ℝ → R) (t : ℝ) :
    magnusTerm A 3 t = ∫ s in (0 : ℝ)..t,
      ((-1 / 2 : ℝ) • (magnusTerm A 2 s * A s - A s * magnusTerm A 2 s) +
        (1 / 12 : ℝ) • (magnusTerm A 1 s * (magnusTerm A 1 s * A s - A s * magnusTerm A 1 s) -
          (magnusTerm A 1 s * A s - A s * magnusTerm A 1 s) * magnusTerm A 1 s)) := by
  rw [magnusTerm_succ]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hB2 : bernoulli 2 = 1 / 6 := by simp [bernoulli_two]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [magnusIntegrand_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, magnusBracket_zero_succ, smul_zero, bernoulli_one, Nat.factorial_one, Nat.cast_one,
    div_one, hB2, Nat.factorial_two, magnusBracket_succ, hIcc,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), sub_self, show 2 - 1 = 1 from rfl,
    Finset.Icc_self, Finset.sum_singleton, mul_zero, zero_mul, add_zero, zero_add]
  norm_num

end MagnusSeries

end LieGroup

/-! ### 2. Special Orthogonal Flow Preservation and Concrete Matrix Witnesses -/

namespace LieGroup

section OrthogonalAndWitnesses

open scoped Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Special Orthogonal Flow Preservation**: for any continuous curve `A : ℝ → Matrix n n ℝ`
taking values in `so n ℝ` with `∫₀ᵀ ‖A‖ ≤ 1 / 2`, `magnusSum A t ∈ so n ℝ`. -/
theorem magnusSum_mem_so {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T) (hA_cont : ContinuousOn A (Icc 0 T))
    (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ ≤ 1 / 2)
    (hA_so : ∀ s ∈ Icc 0 T, A s ∈ LieAlgebra.Orthogonal.so n ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    magnusSum A t ∈ LieAlgebra.Orthogonal.so n ℝ := by
  let _ : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ (Matrix n n ℝ)
  exact magnusSum_mem_of_isClosed (LieAlgebra.Orthogonal.so n ℝ)
    (LieAlgebra.Orthogonal.so n ℝ).toSubmodule.isClosed_of_finiteDimensional hT hA_cont hbound
    hA_so ht

/-- Exponential of `magnusSum A t` remains in `specialOrthogonalGroup n ℝ`. -/
theorem exp_magnusSum_mem_specialOrthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T) (hA_cont : ContinuousOn A (Icc 0 T))
    (hbound : ∫ u in (0 : ℝ)..T, ‖A u‖ ≤ 1 / 2)
    (hA_so : ∀ s ∈ Icc 0 T, A s ∈ LieAlgebra.Orthogonal.so n ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    NormedSpace.exp (magnusSum A t) ∈ Matrix.specialOrthogonalGroup n ℝ :=
  Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _
    (magnusSum_mem_so hT hA_cont hbound hA_so ht)

/-- Truncated Magnus approximants preserve `so n ℝ` and `specialOrthogonalGroup n ℝ`. -/
theorem exp_partialSum_magnusTerm_mem_specialOrthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hA_so : ∀ s ∈ Icc 0 T, A s ∈ LieAlgebra.Orthogonal.so n ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (N : ℕ) :
    NormedSpace.exp (∑ k ∈ Finset.range N, magnusTerm A k t) ∈
      Matrix.specialOrthogonalGroup n ℝ := by
  let _ : CompleteSpace (Matrix n n ℝ) := FiniteDimensional.completeSpace ℝ (Matrix n n ℝ)
  have hclosed : IsClosed ((LieAlgebra.Orthogonal.so n ℝ : LieSubalgebra ℝ (Matrix n n ℝ)) :
      Set (Matrix n n ℝ)) :=
    (LieAlgebra.Orthogonal.so n ℝ).toSubmodule.isClosed_of_finiteDimensional
  exact Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _
    ((LieAlgebra.Orthogonal.so n ℝ).toSubmodule.sum_mem fun k _ ↦
      magnusTerm_mem_of_isClosed (LieAlgebra.Orthogonal.so n ℝ) hclosed hT hA_so k ht)

/-- **Commuting Scalar-Multiple Witness**: for `A(t) = f(t) • C` in any Banach algebra `R`,
the Magnus sum collapses to `(∫ s in 0..t, f s) • C`. -/
theorem magnusSum_scalar_mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (f : ℝ → ℝ) (C : R) {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    magnusSum (fun s ↦ f s • C) t = (∫ s in (0 : ℝ)..t, f s) • C := by
  have hcomm : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, Commute (f s₁ • C) (f s₂ • C) := fun s₁ _ s₂ _ ↦
    ((Commute.refl C).smul_left (f s₁)).smul_right (f s₂)
  have hcont : ContinuousOn (fun s ↦ f s • C) (Icc 0 T) := hf.smul continuousOn_const
  rw [magnusSum_eq_integral_of_commute hT hcont hcomm ht]
  simp

/-- Canonical infinitesimal rotation generator `J₁` in `so (Fin 3) ℝ`. -/
def so3J1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![ ![0, 0, 0], ![0, 0, -1], ![0, 1, 0] ]

/-- Second canonical generator `J₂` in `so (Fin 3) ℝ`. -/
def so3J2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![ ![0, 0, 1], ![0, 0, 0], ![-1, 0, 0] ]

/-- Third canonical generator `J₃` in `so (Fin 3) ℝ`, satisfying `[J₁, J₂] = J₃`. -/
def so3J3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![ ![0, -1, 0], ![1, 0, 0], ![0, 0, 0] ]

/-- Commutator identity `so3J1 * so3J2 - so3J2 * so3J1 = so3J3`. -/
theorem so3J1_comm_so3J2 : so3J1 * so3J2 - so3J2 * so3J1 = so3J3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so3J1, so3J2, so3J3]

theorem so3J1_mem_so : so3J1 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j; fin_cases i <;> fin_cases j <;> simp [so3J1]

theorem so3J2_mem_so : so3J2 ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  ext i j; fin_cases i <;> fin_cases j <;> simp [so3J2]

theorem so3J3_ne_zero : so3J3 ≠ 0 := by
  intro h; have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h; simp [so3J3] at h01

/-- Non-commuting affine trajectory `t ↦ J₁ + t • J₂` in `so (Fin 3) ℝ`. -/
def so3Witness (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := so3J1 + t • so3J2

theorem so3Witness_def (t : ℝ) : so3Witness t = so3J1 + t • so3J2 := rfl

theorem so3Witness_mem_so (t : ℝ) : so3Witness t ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  (LieAlgebra.Orthogonal.so (Fin 3) ℝ).add_mem so3J1_mem_so
    ((LieAlgebra.Orthogonal.so (Fin 3) ℝ).smul_mem t so3J2_mem_so)

/-- Explicit first Magnus term of `so3Witness`: `Ω₁(t) = t • J₁ + (t ^ 2 / 2) • J₂`. -/
theorem so3Witness_magnusTerm_one (t : ℝ) :
    magnusTerm so3Witness 1 t = t • so3J1 + (t ^ 2 / 2) • so3J2 := by
  let _ : CompleteSpace (Matrix (Fin 3) (Fin 3) ℝ) := FiniteDimensional.completeSpace ℝ _
  rw [magnusTerm_one]; simp_rw [so3Witness_def]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) 0 t),
    intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul_const, integral_id]
  simp

/-- Explicit nonvanishing second Magnus term of `so3Witness`: `Ω₂(t) = -(t ^ 3 / 12) • J₃`. -/
theorem so3Witness_magnusTerm_two (t : ℝ) :
    magnusTerm so3Witness 2 t = (-(t ^ 3 / 12)) • so3J3 := by
  let _ : CompleteSpace (Matrix (Fin 3) (Fin 3) ℝ) := FiniteDimensional.completeSpace ℝ _
  rw [magnusTerm_two]
  have hcomm (s : ℝ) :
      so3Witness s * magnusTerm so3Witness 1 s - magnusTerm so3Witness 1 s * so3Witness s =
        (-(s ^ 2 / 2)) • so3J3 := by
    rw [so3Witness_def, so3Witness_magnusTerm_one]
    have hcalc : (so3J1 + s • so3J2) * (s • so3J1 + (s ^ 2 / 2) • so3J2) -
        (s • so3J1 + (s ^ 2 / 2) • so3J2) * (so3J1 + s • so3J2) =
        (-(s ^ 2 / 2)) • (so3J1 * so3J2 - so3J2 * so3J1) := by
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; module
    rw [hcalc, so3J1_comm_so3J2]
  simp_rw [hcomm, intervalIntegral.integral_smul_const, smul_smul]
  rw [show (∫ s in (0 : ℝ)..t, -(s ^ 2 / 2)) = -(t ^ 3 / 6) by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_div, integral_pow]; ring]
  congr 1; ring

theorem so3Witness_magnusTerm_two_ne_zero {t : ℝ} (ht : t ≠ 0) :
    magnusTerm so3Witness 2 t ≠ 0 := by
  rw [so3Witness_magnusTerm_two]
  intro h
  rcases smul_eq_zero.mp h with hc | hJ
  · have ht3 : t ^ 3 = 0 := by linarith
    exact pow_ne_zero 3 ht ht3
  · exact so3J3_ne_zero hJ

/-- Convergence and `SO(3)` flow preservation for `so3Witness` on `[0, 1 / 4]`. -/
theorem so3Witness_magnusSum_mem_specialOrthogonalGroup {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 4)) :
    magnusSum so3Witness t ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ ∧
      NormedSpace.exp (magnusSum so3Witness t) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  let _ : CompleteSpace (Matrix (Fin 3) (Fin 3) ℝ) := FiniteDimensional.completeSpace ℝ _
  have hnorm1 : ‖so3J1‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    norm_cast
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i <;> simp [so3J1, Fin.sum_univ_three]
  have hnorm2 : ‖so3J2‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    norm_cast
    refine Finset.sup_le fun i _ ↦ ?_
    fin_cases i <;> simp [so3J2, Fin.sum_univ_three]
  have hcont : ContinuousOn so3Witness (Icc 0 (1 / 4)) := by
    have : Continuous so3Witness := by
      rw [show so3Witness = fun s ↦ so3J1 + s • so3J2 from funext so3Witness_def]; fun_prop
    exact this.continuousOn
  have hbound : ∫ u in (0 : ℝ)..(1 / 4 : ℝ), ‖so3Witness u‖ ≤ 1 / 2 := by
    have hle : (∫ u in (0 : ℝ)..(1 / 4 : ℝ), ‖so3Witness u‖) ≤
        ∫ u in (0 : ℝ)..(1 / 4 : ℝ), (1 + u) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_norm.comp_continuousOn hcont).intervalIntegrable_of_Icc (by norm_num))
        (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 4)) fun u hu ↦ ?_
      rw [so3Witness_def]
      have hu0 : 0 ≤ u := hu.1
      calc
        ‖so3J1 + u • so3J2‖ ≤ ‖so3J1‖ + |u| * ‖so3J2‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ 1 + u * 1 := by
          rw [abs_of_nonneg hu0]
          gcongr
        _ = 1 + u := by ring
    refine hle.trans (by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 4)),
        intervalIntegral.integral_const, integral_id]
      norm_num)
  exact ⟨magnusSum_mem_so (by norm_num) hcont hbound (fun s _ ↦ so3Witness_mem_so s) ht,
    exp_magnusSum_mem_specialOrthogonalGroup (by norm_num) hcont hbound
      (fun s _ ↦ so3Witness_mem_so s) ht⟩

end OrthogonalAndWitnesses

end LieGroup
