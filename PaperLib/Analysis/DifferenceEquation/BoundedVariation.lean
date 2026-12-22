module

public import PaperLib.Analysis.DifferenceEquation.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Bounded-Variation Oscillatory Asymptotics for Second-Order Difference Equations

This module develops the discrete Levinson–Elaydi bounded-variation asymptotic basis and the
resulting non-existence of minimal solutions for normalized real-coefficient second-order linear
difference equations `y (n + 2) = 2 * y (n + 1) - c n * y n` in the elliptic (oscillatory) regime
where `c : ℕ → ℝ` satisfies `c n → q` with `1 < q` and `∑ |c (n + 1) - c n| < ∞`.

1. **Characteristic root sequences (`DifferenceEquation.bvRootPos`,
   `DifferenceEquation.bvRootNeg`)**: complex-conjugate roots `1 ± i √(c n - 1)` with exact
   algebraic, norm, and quadratic-equation identities.
2. **Discrete Levinson–Elaydi oscillatory basis
   (`DifferenceEquation.exists_boundedVariation_asymptotic_tail`,
   `DifferenceEquation.exists_boundedVariation_asymptotic_global`)**: explicit eigenvector
   diagonalization and weighted-box Banach contraction yielding conjugate tail and global
   solutions `yPos, yNeg` with nonvanishing Casoratian and exact product asymptotics
   `yPos n / ∏ m ∈ Ico N n, bvRootPos c m → 1` and `yNeg n / ∏ m ∈ Ico N n, bvRootNeg c m → 1`.
3. **Oscillatory non-existence of minimal solutions
   (`DifferenceEquation.not_exists_isMinimalSol_of_boundedVariation_complex`,
   `DifferenceEquation.not_exists_isMinimalSol_of_boundedVariation_real`)**: when `c n ≠ 0` for
   all `n`, neither the complex nor the real recurrence admits a minimal solution.
4. **Domain-authentic and sharpness witnesses
   (`DifferenceEquation.exists_boundedVariation_witness`,
   `DifferenceEquation.exists_minimalSol_of_boundedVariation_zero_init`)**: a non-constant
   bounded-variation example `c n = 2 + 1 / (n + 1)` and a sharpness witness `c 0 = 0`,
   `c (n + 1) = 3` demonstrating that the nonvanishing hypothesis `∀ n, c n ≠ 0` is essential.

## Main declarations

* `DifferenceEquation.bvRootPos`, `DifferenceEquation.bvRootNeg`
* `DifferenceEquation.exists_boundedVariation_asymptotic_tail`,
  `DifferenceEquation.exists_boundedVariation_asymptotic_global`
* `DifferenceEquation.not_exists_isMinimalSol_of_boundedVariation_complex`,
  `DifferenceEquation.not_exists_isMinimalSol_of_boundedVariation_real`
* `DifferenceEquation.exists_boundedVariation_witness`,
  `DifferenceEquation.exists_minimalSol_of_boundedVariation_zero_init`

## References

* Davide Batic, Marek Nowakowski, *The mathematical foundations of the asymptotic iteration
  method*, arXiv:2303.03262 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric
open scoped Topology

namespace DifferenceEquation

/-! ### 1. Characteristic root sequences -/

section CharacteristicRoots

/-- Upper characteristic root `1 + i √(c n - 1)` of `y (n + 2) = 2 * y (n + 1) - c n * y n`. -/
@[expose] noncomputable def bvRootPos (c : ℕ → ℝ) (n : ℕ) : ℂ :=
  1 + Complex.I * (Real.sqrt (c n - 1) : ℂ)

/-- Lower characteristic root `1 - i √(c n - 1)` of `y (n + 2) = 2 * y (n + 1) - c n * y n`. -/
@[expose] noncomputable def bvRootNeg (c : ℕ → ℝ) (n : ℕ) : ℂ :=
  1 - Complex.I * (Real.sqrt (c n - 1) : ℂ)

/-- Definitional formula for `DifferenceEquation.bvRootPos`. -/
theorem bvRootPos_def (c : ℕ → ℝ) (n : ℕ) :
    bvRootPos c n = 1 + Complex.I * (Real.sqrt (c n - 1) : ℂ) :=
  rfl

/-- Definitional formula for `DifferenceEquation.bvRootNeg`. -/
theorem bvRootNeg_def (c : ℕ → ℝ) (n : ℕ) :
    bvRootNeg c n = 1 - Complex.I * (Real.sqrt (c n - 1) : ℂ) :=
  rfl

/-- Real part of `DifferenceEquation.bvRootPos`. -/
@[simp, grind =]
theorem bvRootPos_re (c : ℕ → ℝ) (n : ℕ) : (bvRootPos c n).re = 1 := by
  simp [bvRootPos_def]

/-- Imaginary part of `DifferenceEquation.bvRootPos`. -/
@[simp, grind =]
theorem bvRootPos_im (c : ℕ → ℝ) (n : ℕ) : (bvRootPos c n).im = Real.sqrt (c n - 1) := by
  simp [bvRootPos_def]

/-- Real part of `DifferenceEquation.bvRootNeg`. -/
@[simp, grind =]
theorem bvRootNeg_re (c : ℕ → ℝ) (n : ℕ) : (bvRootNeg c n).re = 1 := by
  simp [bvRootNeg_def]

/-- Imaginary part of `DifferenceEquation.bvRootNeg`. -/
@[simp, grind =]
theorem bvRootNeg_im (c : ℕ → ℝ) (n : ℕ) : (bvRootNeg c n).im = -Real.sqrt (c n - 1) := by
  simp [bvRootNeg_def]

/-- `DifferenceEquation.bvRootPos` never vanishes (its real part equals `1`). -/
@[simp]
theorem bvRootPos_ne_zero (c : ℕ → ℝ) (n : ℕ) : bvRootPos c n ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp at hre

/-- `DifferenceEquation.bvRootNeg` never vanishes (its real part equals `1`). -/
@[simp]
theorem bvRootNeg_ne_zero (c : ℕ → ℝ) (n : ℕ) : bvRootNeg c n ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp at hre

/-- Complex conjugation maps `DifferenceEquation.bvRootPos` to `DifferenceEquation.bvRootNeg`. -/
@[simp, grind =]
theorem star_bvRootPos (c : ℕ → ℝ) (n : ℕ) : star (bvRootPos c n) = bvRootNeg c n := by
  apply Complex.ext <;> simp

/-- Complex conjugation maps `DifferenceEquation.bvRootNeg` to `DifferenceEquation.bvRootPos`. -/
@[simp, grind =]
theorem star_bvRootNeg (c : ℕ → ℝ) (n : ℕ) : star (bvRootNeg c n) = bvRootPos c n := by
  apply Complex.ext <;> simp

/-- Sum of the conjugate characteristic roots equals `2`. -/
@[simp, grind =]
theorem bvRootPos_add_bvRootNeg (c : ℕ → ℝ) (n : ℕ) : bvRootPos c n + bvRootNeg c n = 2 := by
  simp only [bvRootPos_def, bvRootNeg_def]
  ring

/-- Difference of the conjugate characteristic roots equals `2 i √(c n - 1)`. -/
theorem bvRootPos_sub_bvRootNeg (c : ℕ → ℝ) (n : ℕ) :
    bvRootPos c n - bvRootNeg c n = 2 * Complex.I * (Real.sqrt (c n - 1) : ℂ) := by
  simp only [bvRootPos_def, bvRootNeg_def]
  ring

/-- Product of the conjugate characteristic roots equals `c n` when `1 ≤ c n`. -/
theorem bvRootPos_mul_bvRootNeg {c : ℕ → ℝ} {n : ℕ} (hc : 1 ≤ c n) :
    bvRootPos c n * bvRootNeg c n = (c n : ℂ) := by
  have hsq : (Real.sqrt (c n - 1) : ℂ) ^ 2 = ((c n - 1 : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr hc)
  have hcalc : bvRootPos c n * bvRootNeg c n =
      1 - Complex.I ^ 2 * (Real.sqrt (c n - 1) : ℂ) ^ 2 := by
    simp only [bvRootPos_def, bvRootNeg_def]
    ring
  rw [hcalc, Complex.I_sq, hsq]
  push_cast
  ring

/-- Modulus of `DifferenceEquation.bvRootPos` equals `√(c n)` when `1 ≤ c n`. -/
theorem norm_bvRootPos {c : ℕ → ℝ} {n : ℕ} (hc : 1 ≤ c n) :
    ‖bvRootPos c n‖ = Real.sqrt (c n) := by
  rw [Complex.norm_def, Complex.normSq_apply, bvRootPos_re, bvRootPos_im,
    mul_one, ← sq, Real.sq_sqrt (sub_nonneg.mpr hc)]
  ring_nf

/-- Modulus of `DifferenceEquation.bvRootNeg` equals `√(c n)` when `1 ≤ c n`. -/
theorem norm_bvRootNeg {c : ℕ → ℝ} {n : ℕ} (hc : 1 ≤ c n) :
    ‖bvRootNeg c n‖ = Real.sqrt (c n) := by
  rw [← star_bvRootPos, norm_star, norm_bvRootPos hc]

/-- The characteristic root ratio `bvRootNeg c n / bvRootPos c n` always has unit modulus. -/
theorem norm_bvRootNeg_div_bvRootPos (c : ℕ → ℝ) (n : ℕ) :
    ‖bvRootNeg c n / bvRootPos c n‖ = 1 := by
  rw [norm_div, ← star_bvRootPos, norm_star,
    div_self (norm_ne_zero_iff.mpr (bvRootPos_ne_zero c n))]

/-- `DifferenceEquation.bvRootPos` solves `β^2 - 2 β + c n = 0` whenever `1 ≤ c n`. -/
theorem bvRootPos_sq_sub_two_mul_add_eq_zero {c : ℕ → ℝ} {n : ℕ} (hc : 1 ≤ c n) :
    bvRootPos c n ^ 2 - 2 * bvRootPos c n + (c n : ℂ) = 0 := by
  rw [← bvRootPos_mul_bvRootNeg hc, ← bvRootPos_add_bvRootNeg c n]
  ring

/-- `DifferenceEquation.bvRootNeg` solves `β^2 - 2 β + c n = 0` whenever `1 ≤ c n`. -/
theorem bvRootNeg_sq_sub_two_mul_add_eq_zero {c : ℕ → ℝ} {n : ℕ} (hc : 1 ≤ c n) :
    bvRootNeg c n ^ 2 - 2 * bvRootNeg c n + (c n : ℂ) = 0 := by
  rw [← bvRootPos_mul_bvRootNeg hc, ← bvRootPos_add_bvRootNeg c n]
  ring

end CharacteristicRoots

/-! ### 2. Discrete Levinson–Elaydi oscillatory asymptotic basis -/

section BoundedVariationBasis

private lemma isOrderTwoSolFrom_star_of_real {c : ℕ → ℝ} {N : ℕ} {y : ℕ → ℂ}
    (hy : IsOrderTwoSolFrom (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) N y) :
    IsOrderTwoSolFrom (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) N (fun n ↦ star (y n)) := by
  intro n hn
  have h := congrArg star (hy n hn)
  simpa only [star_add, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal,
    map_ofNat] using h

private lemma isOrderTwoSol_star_of_real {c : ℕ → ℝ} {y : ℕ → ℂ}
    (hy : IsOrderTwoSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) y) :
    IsOrderTwoSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) (fun n ↦ star (y n)) :=
  isOrderTwoSol_iff_isOrderTwoSolFrom_zero.mpr
    (isOrderTwoSolFrom_star_of_real (hy.isOrderTwoSolFrom 0))

private lemma prod_bvRootPos_ne_zero (c : ℕ → ℝ) (N n : ℕ) :
    ∏ m ∈ Finset.Ico N n, bvRootPos c m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun m _ ↦ bvRootPos_ne_zero c m

private lemma prod_bvRootNeg_eq_star_prod_bvRootPos (c : ℕ → ℝ) (N n : ℕ) :
    ∏ m ∈ Finset.Ico N n, bvRootNeg c m = star (∏ m ∈ Finset.Ico N n, bvRootPos c m) := by
  simp only [Complex.star_def, map_prod]
  exact Finset.prod_congr rfl fun m _ ↦ (star_bvRootPos c m).symm

private lemma norm_prod_bvRootNeg_div_prod_bvRootPos (c : ℕ → ℝ) (N n : ℕ) :
    ‖(∏ m ∈ Finset.Ico N n, bvRootNeg c m) / (∏ m ∈ Finset.Ico N n, bvRootPos c m)‖ = 1 := by
  rw [prod_bvRootNeg_eq_star_prod_bvRootPos, norm_div, norm_star,
    div_self (norm_ne_zero_iff.mpr (prod_bvRootPos_ne_zero c N n))]

private lemma isOrderTwoSolFrom_of_diag_step {c : ℕ → ℝ} {N : ℕ}
    (hc : ∀ n : ℕ, N ≤ n → 1 < c n) {v : ℕ → ℂ × ℂ}
    (hrec : ∀ n : ℕ, N ≤ n →
      let s := fun k : ℕ ↦ Real.sqrt (c k - 1)
      let e := (s n - s (n + 1)) / (2 * s (n + 1))
      let φ := (∏ m ∈ Finset.Ico N (n + 1), bvRootNeg c m) /
        (∏ m ∈ Finset.Ico N (n + 1), bvRootPos c m)
      (v (n + 1)).1 - (v n).1 = (e : ℂ) * ((v n).1 - φ * (v n).2) ∧
      (v (n + 1)).2 - (v n).2 = (e : ℂ) * ((v n).2 - φ⁻¹ * (v n).1)) :
    let y : ℕ → ℂ := fun n ↦
      (∏ m ∈ Finset.Ico N n, bvRootPos c m) * (v n).1 +
        (∏ m ∈ Finset.Ico N n, bvRootNeg c m) * (v n).2
    IsOrderTwoSolFrom (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) N y ∧
      casoratian y (fun n ↦ star (y n)) N =
        (bvRootNeg c N - bvRootPos c N) * (((‖(v N).1‖ ^ 2 - ‖(v N).2‖ ^ 2 : ℝ) : ℂ)) := by
  set PPos : ℕ → ℂ := fun n ↦ ∏ m ∈ Finset.Ico N n, bvRootPos c m
  set PNeg : ℕ → ℂ := fun n ↦ ∏ m ∈ Finset.Ico N n, bvRootNeg c m
  set s : ℕ → ℝ := fun k ↦ Real.sqrt (c k - 1)
  set e : ℕ → ℝ := fun k ↦ (s k - s (k + 1)) / (2 * s (k + 1))
  set y : ℕ → ℂ := fun n ↦ PPos n * (v n).1 + PNeg n * (v n).2
  have hPPos_nz : ∀ n : ℕ, PPos n ≠ 0 := fun n ↦ prod_bvRootPos_ne_zero c N n
  have hPNeg_nz : ∀ n : ℕ, PNeg n ≠ 0 := fun n ↦
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ bvRootNeg_ne_zero c m
  have hstep1 : ∀ n : ℕ, N ≤ n → PPos (n + 1) * (v (n + 1)).1 =
      PPos (n + 1) * (v n).1 + (e n : ℂ) * (PPos (n + 1) * (v n).1 - PNeg (n + 1) * (v n).2) := by
    intro n hn
    have hmul := congrArg (fun z : ℂ ↦ PPos (n + 1) * z) (hrec n hn).1
    have hcan : PPos (n + 1) * ((PNeg (n + 1) / PPos (n + 1)) * (v n).2) =
        PNeg (n + 1) * (v n).2 := by
      field_simp [hPPos_nz (n + 1)]
    refine eq_add_of_sub_eq' ?_
    calc PPos (n + 1) * (v (n + 1)).1 - PPos (n + 1) * (v n).1
      _ = PPos (n + 1) * ((v (n + 1)).1 - (v n).1) := by ring
      _ = PPos (n + 1) * ((e n : ℂ) * ((v n).1 - (PNeg (n + 1) / PPos (n + 1)) * (v n).2)) := hmul
      _ = (e n : ℂ) * (PPos (n + 1) * (v n).1 -
            PPos (n + 1) * ((PNeg (n + 1) / PPos (n + 1)) * (v n).2)) := by ring
      _ = (e n : ℂ) * (PPos (n + 1) * (v n).1 - PNeg (n + 1) * (v n).2) := by rw [hcan]
  have hstep2 : ∀ n : ℕ, N ≤ n → PNeg (n + 1) * (v (n + 1)).2 =
      PNeg (n + 1) * (v n).2 + (e n : ℂ) * (PNeg (n + 1) * (v n).2 - PPos (n + 1) * (v n).1) := by
    intro n hn
    have hmul := congrArg (fun z : ℂ ↦ PNeg (n + 1) * z) (hrec n hn).2
    have hcan : PNeg (n + 1) * ((PNeg (n + 1) / PPos (n + 1))⁻¹ * (v n).1) =
        PPos (n + 1) * (v n).1 := by
      field_simp [hPPos_nz (n + 1), hPNeg_nz (n + 1)]
    refine eq_add_of_sub_eq' ?_
    calc PNeg (n + 1) * (v (n + 1)).2 - PNeg (n + 1) * (v n).2
      _ = PNeg (n + 1) * ((v (n + 1)).2 - (v n).2) := by ring
      _ = PNeg (n + 1) *
            ((e n : ℂ) * ((v n).2 - (PNeg (n + 1) / PPos (n + 1))⁻¹ * (v n).1)) := hmul
      _ = (e n : ℂ) * (PNeg (n + 1) * (v n).2 -
            PNeg (n + 1) * ((PNeg (n + 1) / PPos (n + 1))⁻¹ * (v n).1)) := by ring
      _ = (e n : ℂ) * (PNeg (n + 1) * (v n).2 - PPos (n + 1) * (v n).1) := by rw [hcan]
  have hPPos_s : ∀ n : ℕ, N ≤ n → PPos (n + 1) = PPos n * bvRootPos c n := fun n hn ↦
    Finset.prod_Ico_succ_top hn _
  have hPNeg_s : ∀ n : ℕ, N ≤ n → PNeg (n + 1) = PNeg n * bvRootNeg c n := fun n hn ↦
    Finset.prod_Ico_succ_top hn _
  have hy_succ : ∀ n : ℕ, N ≤ n →
      y (n + 1) = bvRootPos c n * (PPos n * (v n).1) + bvRootNeg c n * (PNeg n * (v n).2) := by
    intro n hn
    calc y (n + 1) = PPos (n + 1) * (v (n + 1)).1 + PNeg (n + 1) * (v (n + 1)).2 := rfl
      _ = PPos (n + 1) * (v n).1 + PNeg (n + 1) * (v n).2 := by rw [hstep1 n hn, hstep2 n hn]; ring
      _ = bvRootPos c n * (PPos n * (v n).1) + bvRootNeg c n * (PNeg n * (v n).2) := by
            rw [hPPos_s n hn, hPNeg_s n hn]; ring
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have hs_pos : 0 < s (n + 1) := Real.sqrt_pos.mpr (sub_pos.mpr (hc (n + 1) (by omega)))
    have hs_id : (s (n + 1) : ℂ) * (1 + 2 * (e n : ℂ)) = (s n : ℂ) := by
      have hreal : s (n + 1) * (1 + 2 * e n) = s n := by
        dsimp only [e]; field_simp [hs_pos.ne']; ring
      exact_mod_cast hreal
    have hquadPos : bvRootPos c n ^ 2 = 2 * bvRootPos c n - (c n : ℂ) := by
      linear_combination bvRootPos_sq_sub_two_mul_add_eq_zero (hc n hn).le
    have hquadNeg : bvRootNeg c n ^ 2 = 2 * bvRootNeg c n - (c n : ℂ) := by
      linear_combination bvRootNeg_sq_sub_two_mul_add_eq_zero (hc n hn).le
    have hdiag :
        bvRootPos c (n + 1) * (PPos (n + 1) * (v (n + 1)).1) +
          bvRootNeg c (n + 1) * (PNeg (n + 1) * (v (n + 1)).2) =
        bvRootPos c n * (PPos (n + 1) * (v n).1) + bvRootNeg c n * (PNeg (n + 1) * (v n).2) := by
      rw [hstep1 n hn, hstep2 n hn, bvRootPos_def, bvRootNeg_def, bvRootPos_def, bvRootNeg_def]
      change (1 + Complex.I * (s (n + 1) : ℂ)) *
            (PPos (n + 1) * (v n).1 + (e n : ℂ) * (PPos (n + 1) * (v n).1 - PNeg (n + 1) * (v n).2))
          + (1 - Complex.I * (s (n + 1) : ℂ)) *
            (PNeg (n + 1) * (v n).2 + (e n : ℂ) * (PNeg (n + 1) * (v n).2 - PPos (n + 1) * (v n).1))
        = (1 + Complex.I * (s n : ℂ)) * (PPos (n + 1) * (v n).1) +
            (1 - Complex.I * (s n : ℂ)) * (PNeg (n + 1) * (v n).2)
      linear_combination Complex.I * (PPos (n + 1) * (v n).1 - PNeg (n + 1) * (v n).2) * hs_id
    calc y (n + 2)
      _ = bvRootPos c n * (PPos (n + 1) * (v n).1) + bvRootNeg c n * (PNeg (n + 1) * (v n).2) := by
            rw [hy_succ (n + 1) (Nat.le_succ_of_le hn), hdiag]
      _ = bvRootPos c n ^ 2 * (PPos n * (v n).1) + bvRootNeg c n ^ 2 * (PNeg n * (v n).2) := by
            rw [hPPos_s n hn, hPNeg_s n hn]; ring
      _ = (2 * bvRootPos c n - (c n : ℂ)) * (PPos n * (v n).1) +
            (2 * bvRootNeg c n - (c n : ℂ)) * (PNeg n * (v n).2) := by rw [hquadPos, hquadNeg]
      _ = 2 * (bvRootPos c n * (PPos n * (v n).1) + bvRootNeg c n * (PNeg n * (v n).2)) +
            -(c n : ℂ) * (PPos n * (v n).1 + PNeg n * (v n).2) := by ring
      _ = 2 * y (n + 1) + -(c n : ℂ) * y n := by rw [← hy_succ n hn]
  · have hPPosN : PPos N = 1 := by simp [PPos]
    have hPNegN : PNeg N = 1 := by simp [PNeg]
    have hyN : y N = (v N).1 + (v N).2 := by simp [y, hPPosN, hPNegN]
    have hyN1 : y (N + 1) = bvRootPos c N * (v N).1 + bvRootNeg c N * (v N).2 := by
      simpa only [hPPosN, hPNegN, one_mul] using hy_succ N le_rfl
    have hsyN : star (y N) = star (v N).1 + star (v N).2 := by rw [hyN, star_add]
    have hsyN1 : star (y (N + 1)) =
        bvRootNeg c N * star (v N).1 + bvRootPos c N * star (v N).2 := by
      rw [hyN1, star_add, star_mul', star_mul', star_bvRootPos, star_bvRootNeg]
    have hnorm1 : (v N).1 * star (v N).1 = ((‖(v N).1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnorm2 : (v N).2 * star (v N).2 = ((‖(v N).2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [casoratian_def, hsyN, hsyN1, hyN, hyN1, Complex.ofReal_sub, ← hnorm1, ← hnorm2]
    ring

private lemma exists_tail_summable_bvStepErr {c : ℕ → ℝ} {q : ℝ}
    (hq : 1 < q) (hc : Tendsto c atTop (𝓝 q))
    (hvar : Summable fun n : ℕ ↦ |c (n + 1) - c n|) :
    ∃ N : ℕ, (∀ n : ℕ, N ≤ n → 1 < c n) ∧
      (let e : ℕ → ℝ := fun k ↦
        (Real.sqrt (c k - 1) - Real.sqrt (c (k + 1) - 1)) / (2 * Real.sqrt (c (k + 1) - 1))
      Summable (fun k : ℕ ↦ 2 * |e (N + k)|) ∧ (∑' k : ℕ, 2 * |e (N + k)|) ≤ (1 : ℝ) / 6) := by
  let δ : ℝ := (q - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have h1δ : 1 + δ < q := by dsimp only [δ]; linarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hc.eventually (lt_mem_nhds h1δ))
  let e : ℕ → ℝ := fun k ↦
    (Real.sqrt (c k - 1) - Real.sqrt (c (k + 1) - 1)) / (2 * Real.sqrt (c (k + 1) - 1))
  let g₀ : ℕ → ℝ := fun k ↦ 2 * |e (N₀ + k)|
  have hg₀_bound : ∀ k : ℕ, g₀ k ≤ (1 / (2 * δ)) * |c (N₀ + k + 1) - c (N₀ + k)| := by
    intro k
    have hc1 : δ ≤ c (N₀ + k) - 1 := by linarith [hN₀ (N₀ + k) (Nat.le_add_right N₀ k)]
    have hc2 : δ ≤ c (N₀ + k + 1) - 1 := by linarith [hN₀ (N₀ + k + 1) (by omega)]
    set s₁ : ℝ := Real.sqrt (c (N₀ + k) - 1)
    set s₂ : ℝ := Real.sqrt (c (N₀ + k + 1) - 1)
    have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    have hs₁ : Real.sqrt δ ≤ s₁ := Real.sqrt_le_sqrt hc1
    have hs₂ : Real.sqrt δ ≤ s₂ := Real.sqrt_le_sqrt hc2
    have hs₂_pos : 0 < s₂ := lt_of_lt_of_le hsδ hs₂
    have hsum_pos : 0 < s₁ + s₂ := by linarith
    have hdiff_eq : s₁ - s₂ = (c (N₀ + k) - c (N₀ + k + 1)) / (s₁ + s₂) := by
      have hsq : s₁ ^ 2 - s₂ ^ 2 = c (N₀ + k) - c (N₀ + k + 1) := by
        rw [Real.sq_sqrt (le_trans hδ.le hc1), Real.sq_sqrt (le_trans hδ.le hc2)]; ring
      rw [eq_div_iff hsum_pos.ne']; nlinarith
    have hden_ge : 2 * δ ≤ s₂ * (s₁ + s₂) := by
      have hsqδ : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
      nlinarith
    have hg₀_eq : g₀ k = |c (N₀ + k + 1) - c (N₀ + k)| / (s₂ * (s₁ + s₂)) := by
      dsimp only [g₀, e]
      rw [show s₁ = Real.sqrt (c (N₀ + k) - 1) from rfl,
        show s₂ = Real.sqrt (c (N₀ + k + 1) - 1) from rfl] at *
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs₂_pos,
        hdiff_eq, abs_div, abs_of_pos hsum_pos, abs_sub_comm]
      field_simp [hs₂_pos.ne', hsum_pos.ne']
    rw [hg₀_eq, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
  have hvar₀ : Summable fun k : ℕ ↦ |c (N₀ + k + 1) - c (N₀ + k)| := by
    simpa only [Nat.add_comm N₀, Nat.add_assoc] using (summable_nat_add_iff N₀).mpr hvar
  have hg₀_sum : Summable g₀ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hg₀_bound (hvar₀.mul_left (1 / (2 * δ)))
  obtain ⟨m, hm⟩ :=
    ((tendsto_sum_nat_add g₀).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))).exists
  have heq : (fun k : ℕ ↦ 2 * |e (N₀ + m + k)|) = fun k : ℕ ↦ g₀ (k + m) := funext fun k ↦ by
    dsimp only [g₀, e]; rw [show N₀ + (k + m) = N₀ + m + k by omega]
  refine ⟨N₀ + m, fun n hn ↦ by linarith [hN₀ n (by omega)], ?_, by rw [heq]; exact hm.le⟩
  rw [heq]; exact (summable_nat_add_iff m).mpr hg₀_sum

/-- **Discrete Levinson–Elaydi oscillatory basis (tail version)**: for
`y (n + 2) = 2 * y (n + 1) - c n * y n` with `c n → q > 1` and `∑ |c (n + 1) - c n| < ∞`,
there exist a tail index `N` and complex-conjugate tail solutions `yPos, yNeg` with nonvanishing
Casoratian at `N` and product asymptotics
`yPos n / ∏ m ∈ Ico N n, bvRootPos c m → 1`, `yNeg n / ∏ m ∈ Ico N n, bvRootNeg c m → 1`. -/
theorem exists_boundedVariation_asymptotic_tail {c : ℕ → ℝ} {q : ℝ}
    (hq : 1 < q) (hc : Tendsto c atTop (𝓝 q))
    (hvar : Summable fun n : ℕ ↦ |c (n + 1) - c n|) :
    ∃ (N : ℕ) (yPos yNeg : ℕ → ℂ),
      IsOrderTwoSolFrom (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) N yPos ∧
      IsOrderTwoSolFrom (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) N yNeg ∧
      yNeg = (fun n ↦ star (yPos n)) ∧
      casoratian yPos yNeg N ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ yPos n / ∏ m ∈ Finset.Ico N n, bvRootPos c m) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ yNeg n / ∏ m ∈ Finset.Ico N n, bvRootNeg c m) atTop (𝓝 1) := by
  obtain ⟨N, hcN, hg_sum, hg_le⟩ := exists_tail_summable_bvStepErr hq hc hvar
  set e : ℕ → ℝ := fun k ↦
    (Real.sqrt (c k - 1) - Real.sqrt (c (k + 1) - 1)) / (2 * Real.sqrt (c (k + 1) - 1))
  set g : ℕ → ℝ := fun k ↦ 2 * |e (N + k)|
  set PPos : ℕ → ℂ := fun n ↦ ∏ m ∈ Finset.Ico N n, bvRootPos c m
  set PNeg : ℕ → ℂ := fun n ↦ ∏ m ∈ Finset.Ico N n, bvRootNeg c m
  set φ : ℕ → ℂ := fun n ↦ PNeg n / PPos n
  have hφ_norm : ∀ n : ℕ, ‖φ n‖ = 1 := fun n ↦ norm_prod_bvRootNeg_div_prod_bvRootPos c N n
  have hφ_inv_norm : ∀ n : ℕ, ‖(φ n)⁻¹‖ = 1 := fun n ↦ by rw [norm_inv, hφ_norm n, inv_one]
  let G : ℕ → ℂ × ℂ → ℂ × ℂ := fun k z ↦
    ((e (N + k) : ℂ) * (z.1 - φ (N + k + 1) * z.2),
      (e (N + k) : ℂ) * (z.2 - (φ (N + k + 1))⁻¹ * z.1))
  have hG_sub : ∀ k : ℕ, ∀ z₁ z₂ : ℂ × ℂ, G k z₁ - G k z₂ = G k (z₁ - z₂) := fun k z₁ z₂ ↦ by
    ext <;> dsimp only [G, Prod.fst_sub, Prod.snd_sub] <;> ring
  have hG_norm : ∀ k : ℕ, ∀ z : ℂ × ℂ, ‖G k z‖ ≤ g k * ‖z‖ := by
    intro k z
    rw [Prod.norm_def, max_le_iff]
    constructor <;> dsimp only [G, g] <;> rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    · have h1 : ‖z.1 - φ (N + k + 1) * z.2‖ ≤ 2 * ‖z‖ := by
        calc ‖z.1 - φ (N + k + 1) * z.2‖
          _ ≤ ‖z.1‖ + ‖φ (N + k + 1) * z.2‖ := norm_sub_le _ _
          _ = ‖z.1‖ + ‖z.2‖ := by rw [norm_mul, hφ_norm, one_mul]
          _ ≤ ‖z‖ + ‖z‖ := add_le_add (norm_fst_le z) (norm_snd_le z)
          _ = 2 * ‖z‖ := (two_mul _).symm
      calc |e (N + k)| * ‖z.1 - φ (N + k + 1) * z.2‖
        _ ≤ |e (N + k)| * (2 * ‖z‖) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (2 * |e (N + k)|) * ‖z‖ := by ring
    · have h2 : ‖z.2 - (φ (N + k + 1))⁻¹ * z.1‖ ≤ 2 * ‖z‖ := by
        calc ‖z.2 - (φ (N + k + 1))⁻¹ * z.1‖
          _ ≤ ‖z.2‖ + ‖(φ (N + k + 1))⁻¹ * z.1‖ := norm_sub_le _ _
          _ = ‖z.2‖ + ‖z.1‖ := by rw [norm_mul, hφ_inv_norm, one_mul]
          _ ≤ ‖z‖ + ‖z‖ := add_le_add (norm_snd_le z) (norm_fst_le z)
          _ = 2 * ‖z‖ := (two_mul _).symm
      calc |e (N + k)| * ‖z.2 - (φ (N + k + 1))⁻¹ * z.1‖
        _ ≤ |e (N + k)| * (2 * ‖z‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = (2 * |e (N + k)|) * ‖z‖ := by ring
  have hg_shift_sum : ∀ k : ℕ, Summable fun j : ℕ ↦ g (k + j) := fun k ↦ by
    simpa only [Nat.add_comm] using (summable_nat_add_iff k).mpr hg_sum
  have hg_tail_le : ∀ k : ℕ, (∑' j : ℕ, g (k + j)) ≤ (1 : ℝ) / 6 := fun k ↦ by
    have hsplit := hg_sum.sum_add_tsum_nat_add k
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range k, g j := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hcomm : (∑' j : ℕ, g (k + j)) = ∑' j : ℕ, g (j + k) :=
      tsum_congr fun j ↦ by rw [Nat.add_comm]
    linarith
  let u₀ : ℕ → ℂ × ℂ := fun _ ↦ (1, 0)
  have hu₀_norm : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  let T : (ℕ → ℂ × ℂ) → (ℕ → ℂ × ℂ) := fun w k ↦ (1, 0) - ∑' j : ℕ, G (k + j) (w (k + j))
  have hnorm_in_box : ∀ w : ℕ → ℂ × ℂ, (∀ m : ℕ, ‖w m - u₀ m‖ ≤ (1 : ℝ) / 3) →
      ∀ m : ℕ, ‖w m‖ ≤ (4 : ℝ) / 3 := fun w hw m ↦ by
    have htri := norm_le_norm_sub_add (w m) (u₀ m)
    have hwm := hw m
    dsimp only [u₀] at htri hwm
    rw [hu₀_norm] at htri
    linarith
  have hsum_norm_in_box : ∀ w : ℕ → ℂ × ℂ, (∀ m : ℕ, ‖w m - u₀ m‖ ≤ (1 : ℝ) / 3) →
      ∀ k : ℕ, Summable fun j : ℕ ↦ ‖G (k + j) (w (k + j))‖ := fun w hw k ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hG_norm (k + j) (w (k + j))).trans
        (mul_le_mul_of_nonneg_left (hnorm_in_box w hw (k + j)) (by positivity)))
      ((hg_shift_sum k).mul_right ((4 : ℝ) / 3))
  have hsum_in_box : ∀ w : ℕ → ℂ × ℂ, (∀ m : ℕ, ‖w m - u₀ m‖ ≤ (1 : ℝ) / 3) →
      ∀ k : ℕ, Summable fun j : ℕ ↦ G (k + j) (w (k + j)) := fun w hw k ↦
    (hsum_norm_in_box w hw k).of_norm
  have htsum_bound : ∀ w : ℕ → ℂ × ℂ, (∀ m : ℕ, ‖w m - u₀ m‖ ≤ (1 : ℝ) / 3) →
      ∀ k : ℕ, ‖∑' j : ℕ, G (k + j) (w (k + j))‖ ≤ (4 : ℝ) / 3 * ∑' j : ℕ, g (k + j) := by
    intro w hw k
    have h1 := norm_tsum_le_tsum_norm (hsum_norm_in_box w hw k)
    have h2 : (∑' j : ℕ, ‖G (k + j) (w (k + j))‖) ≤ ∑' j : ℕ, g (k + j) * ((4 : ℝ) / 3) :=
      (hsum_norm_in_box w hw k).tsum_le_tsum
        (fun j ↦ (hG_norm (k + j) (w (k + j))).trans
          (mul_le_mul_of_nonneg_left (hnorm_in_box w hw (k + j)) (by positivity)))
        ((hg_shift_sum k).mul_right ((4 : ℝ) / 3))
    rw [tsum_mul_right] at h2
    linarith
  have hmap : ∀ w : ℕ → ℂ × ℂ, (∀ m : ℕ, ‖w m - u₀ m‖ ≤ (1 : ℝ) / 3) →
      ∀ k : ℕ, ‖T w k - u₀ k‖ ≤ (1 : ℝ) / 3 := fun w hw k ↦ by
    have hsub : T w k - u₀ k = -(∑' j : ℕ, G (k + j) (w (k + j))) := by dsimp only [T, u₀]; abel
    rw [hsub, norm_neg]
    linarith [htsum_bound w hw k, hg_tail_le k]
  have hlip : ∀ w₁ w₂ : ℕ → ℂ × ℂ,
      (∀ m : ℕ, ‖w₁ m - u₀ m‖ ≤ (1 : ℝ) / 3) → (∀ m : ℕ, ‖w₂ m - u₀ m‖ ≤ (1 : ℝ) / 3) →
      ∀ r : ℝ, 0 ≤ r → (∀ m : ℕ, ‖w₁ m - w₂ m‖ ≤ r * ((1 : ℝ) / 3)) →
      ∀ k : ℕ, ‖T w₁ k - T w₂ k‖ ≤ ((1 : ℝ) / 6 * r) * ((1 : ℝ) / 3) := by
    intro w₁ w₂ hw₁ hw₂ r hr hdiff k
    have hs1 := hsum_in_box w₁ hw₁ k
    have hs2 := hsum_in_box w₂ hw₂ k
    have hsub_eq : T w₁ k - T w₂ k = ∑' j : ℕ, G (k + j) (w₂ (k + j) - w₁ (k + j)) := by
      dsimp only [T]
      rw [sub_sub_sub_cancel_left, ← hs2.tsum_sub hs1]
      exact tsum_congr fun j ↦ hG_sub (k + j) (w₂ (k + j)) (w₁ (k + j))
    rw [hsub_eq]
    have hbound : ∀ j : ℕ, ‖G (k + j) (w₂ (k + j) - w₁ (k + j))‖ ≤
        g (k + j) * (r * ((1 : ℝ) / 3)) := fun j ↦ by
      refine (hG_norm (k + j) (w₂ (k + j) - w₁ (k + j))).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (hdiff (k + j)) (by positivity)
    have hsum_diff_norm : Summable fun j : ℕ ↦ ‖G (k + j) (w₂ (k + j) - w₁ (k + j))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound ((hg_shift_sum k).mul_right _)
    calc ‖∑' j : ℕ, G (k + j) (w₂ (k + j) - w₁ (k + j))‖
      _ ≤ ∑' j : ℕ, ‖G (k + j) (w₂ (k + j) - w₁ (k + j))‖ := norm_tsum_le_tsum_norm hsum_diff_norm
      _ ≤ ∑' j : ℕ, g (k + j) * (r * ((1 : ℝ) / 3)) :=
            hsum_diff_norm.tsum_le_tsum hbound ((hg_shift_sum k).mul_right _)
      _ = (∑' j : ℕ, g (k + j)) * (r * ((1 : ℝ) / 3)) := tsum_mul_right
      _ ≤ ((1 : ℝ) / 6) * (r * ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right (hg_tail_le k) (by positivity)
      _ = ((1 : ℝ) / 6 * r) * ((1 : ℝ) / 3) := by ring
  obtain ⟨w, ⟨hw_box, hw_fix⟩, -⟩ :=
    exists_seq_fixedPoint_of_contraction (M := fun _ ↦ (1 : ℝ) / 3) (θ := (1 : ℝ) / 6)
      (fun _ ↦ by norm_num) (by norm_num) (by norm_num) hmap hlip
  have hw_eq : ∀ k : ℕ, w k = (1, 0) - ∑' j : ℕ, G (k + j) (w (k + j)) := fun k ↦
    (congrFun hw_fix k).symm
  have hw_step : ∀ k : ℕ, w (k + 1) - w k = G k (w k) := fun k ↦ by
    have htsum : (∑' j : ℕ, G (k + j) (w (k + j))) =
        G k (w k) + ∑' j : ℕ, G (k + 1 + j) (w (k + 1 + j)) := by
      simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_comm 1] using
        (hsum_in_box w hw_box k).tsum_eq_zero_add
    have hwk : w k = (1, 0) - (G k (w k) + ∑' j : ℕ, G (k + 1 + j) (w (k + 1 + j))) := by
      rw [← htsum]
      exact hw_eq k
    calc w (k + 1) - w k
      _ = ((1, 0) - ∑' j : ℕ, G (k + 1 + j) (w (k + 1 + j))) -
            ((1, 0) - (G k (w k) + ∑' j : ℕ, G (k + 1 + j) (w (k + 1 + j)))) := by
          rw [← hw_eq (k + 1), ← hwk]
      _ = G k (w k) := by abel
  have hw_tend : Tendsto w atTop (𝓝 ((1 : ℂ), (0 : ℂ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ k : ℕ, ‖w k - ((1 : ℂ), (0 : ℂ))‖ ≤ (4 : ℝ) / 3 * ∑' j : ℕ, g (j + k) := by
      intro k
      have hsub : w k - ((1 : ℂ), (0 : ℂ)) = -(∑' j : ℕ, G (k + j) (w (k + j))) := by
        rw [hw_eq k]; abel
      rw [hsub, norm_neg]
      have hcomm : (∑' j : ℕ, g (k + j)) = ∑' j : ℕ, g (j + k) :=
        tsum_congr fun j ↦ by rw [Nat.add_comm]
      rw [← hcomm]
      exact htsum_bound w hw_box k
    have hzero : Tendsto (fun k : ℕ ↦ (4 : ℝ) / 3 * ∑' j : ℕ, g (j + k)) atTop (𝓝 0) := by
      simpa using (tendsto_sum_nat_add g).const_mul ((4 : ℝ) / 3)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ norm_nonneg _) hbound
  let v : ℕ → ℂ × ℂ := fun n ↦ w (n - N)
  have hv_rec : ∀ n : ℕ, N ≤ n →
      (v (n + 1)).1 - (v n).1 = (e n : ℂ) * ((v n).1 - φ (n + 1) * (v n).2) ∧
      (v (n + 1)).2 - (v n).2 = (e n : ℂ) * ((v n).2 - (φ (n + 1))⁻¹ * (v n).1) := fun n hn ↦ by
    have h1 := hw_step (n - N)
    have hsub1 : n + 1 - N = n - N + 1 := by omega
    have hadd : N + (n - N) = n := by omega
    have hfst := congrArg Prod.fst h1
    have hsnd := congrArg Prod.snd h1
    dsimp only [v, G, Prod.fst_sub, Prod.snd_sub] at hfst hsnd ⊢
    rw [hadd] at hfst hsnd
    rw [hsub1]
    exact ⟨hfst, hsnd⟩
  obtain ⟨hyPos_sol, hW_eq⟩ := isOrderTwoSolFrom_of_diag_step hcN hv_rec
  let yPos : ℕ → ℂ := fun n ↦ PPos n * (v n).1 + PNeg n * (v n).2
  let yNeg : ℕ → ℂ := fun n ↦ star (yPos n)
  have hW_ne : casoratian yPos yNeg N ≠ 0 := by
    change casoratian yPos (fun n ↦ star (yPos n)) N ≠ 0
    rw [hW_eq]
    have hdiff_ne : bvRootNeg c N - bvRootPos c N ≠ 0 := by
      rw [show bvRootNeg c N - bvRootPos c N = -(bvRootPos c N - bvRootNeg c N) by ring,
        bvRootPos_sub_bvRootNeg]
      have hsN : 0 < Real.sqrt (c N - 1) := Real.sqrt_pos.mpr (sub_pos.mpr (hcN N le_rfl))
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hsN.ne'))
    have hbox0 : ‖w 0 - ((1 : ℂ), (0 : ℂ))‖ ≤ (1 : ℝ) / 3 := hw_box 0
    have hfst0 : ‖(w 0).1 - 1‖ ≤ (1 : ℝ) / 3 := (norm_fst_le (w 0 - (1, 0))).trans hbox0
    have hsnd0 : ‖(w 0).2‖ ≤ (1 : ℝ) / 3 := by
      simpa only [Prod.snd_sub, sub_zero] using (norm_snd_le (w 0 - (1, 0))).trans hbox0
    have hfst_ge : (2 : ℝ) / 3 ≤ ‖(w 0).1‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (w 0).1
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hsq_pos : 0 < ‖(v N).1‖ ^ 2 - ‖(v N).2‖ ^ 2 := by
      have hvN : v N = w 0 := by simp [v]
      rw [hvN]
      nlinarith [norm_nonneg (w 0).1, norm_nonneg (w 0).2]
    exact mul_ne_zero hdiff_ne (Complex.ofReal_ne_zero.mpr hsq_pos.ne')
  have hv_tend : Tendsto v atTop (𝓝 ((1 : ℂ), (0 : ℂ))) :=
    (tendsto_add_atTop_iff_nat N).mp (by simpa only [v, Nat.add_sub_cancel] using hw_tend)
  have hterm2_tend : Tendsto (fun n : ℕ ↦ φ n * (v n).2) atTop (𝓝 (0 : ℂ)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun n : ℕ ↦ ‖φ n * (v n).2‖) = fun n : ℕ ↦ ‖(v n).2‖ := funext fun n ↦ by
      rw [norm_mul, hφ_norm n, one_mul]
    rw [hnorm_eq]
    simpa only [Function.comp_def, norm_zero] using ((continuous_snd.tendsto _).comp hv_tend).norm
  have hyPos_asymp : Tendsto (fun n : ℕ ↦ yPos n / PPos n) atTop (𝓝 1) := by
    have hsum : Tendsto (fun n : ℕ ↦ (v n).1 + φ n * (v n).2) atTop (𝓝 1) := by
      simpa only [Function.comp_def, add_zero] using
        ((continuous_fst.tendsto _).comp hv_tend).add hterm2_tend
    refine hsum.congr fun n ↦ ?_
    have hP : PPos n ≠ 0 := prod_bvRootPos_ne_zero c N n
    dsimp only [yPos, φ]
    field_simp [hP]
  have hyNeg_asymp : Tendsto (fun n : ℕ ↦ yNeg n / PNeg n) atTop (𝓝 1) := by
    have hstar_tend : Tendsto (fun n : ℕ ↦ star (yPos n / PPos n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, star_one] using
        (continuous_star.tendsto (1 : ℂ)).comp hyPos_asymp
    refine hstar_tend.congr fun n ↦ ?_
    dsimp only [yNeg, PNeg, PPos]
    rw [star_div₀, prod_bvRootNeg_eq_star_prod_bvRootPos]
  exact ⟨N, yPos, yNeg, hyPos_sol, isOrderTwoSolFrom_star_of_real hyPos_sol, rfl, hW_ne,
    hyPos_asymp, hyNeg_asymp⟩

/-- **Discrete Levinson–Elaydi oscillatory basis (global version)**: when `c n → q > 1`,
`∑ |c (n + 1) - c n| < ∞`, and `∀ n, c n ≠ 0`, backward tail extension yields global
complex-conjugate solutions `yPos, yNeg` with `casoratian yPos yNeg 0 ≠ 0` and exact product
asymptotics along `bvRootPos c` and `bvRootNeg c`. -/
theorem exists_boundedVariation_asymptotic_global {c : ℕ → ℝ} {q : ℝ}
    (hq : 1 < q) (hc : Tendsto c atTop (𝓝 q))
    (hvar : Summable fun n : ℕ ↦ |c (n + 1) - c n|)
    (hcnz : ∀ n : ℕ, c n ≠ 0) :
    ∃ (N : ℕ) (yPos yNeg : ℕ → ℂ),
      IsOrderTwoSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) yPos ∧
      IsOrderTwoSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) yNeg ∧
      yNeg = (fun n ↦ star (yPos n)) ∧
      casoratian yPos yNeg 0 ≠ 0 ∧
      Tendsto (fun n : ℕ ↦ yPos n / ∏ m ∈ Finset.Ico N n, bvRootPos c m) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ yNeg n / ∏ m ∈ Finset.Ico N n, bvRootNeg c m) atTop (𝓝 1) := by
  obtain ⟨N, yPos₀, yNeg₀, hyPos₀_sol, _, hstar₀, hWN, hyPos₀_asymp, hyNeg₀_asymp⟩ :=
    exists_boundedVariation_asymptotic_tail hq hc hvar
  let p : ℕ → ℂ := fun _ ↦ (2 : ℂ)
  let q_c : ℕ → ℂ := fun n ↦ -(c n : ℂ)
  let yPos : ℕ → ℂ := extendFromTail p q_c N yPos₀
  let yNeg : ℕ → ℂ := fun n ↦ star (yPos n)
  have hq_nz : ∀ k < N, q_c k ≠ 0 := fun k _ ↦
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hcnz k))
  have hyPos_sol : IsOrderTwoSol p q_c yPos := isOrderTwoSol_extendFromTail hq_nz hyPos₀_sol
  have hyNeg_sol : IsOrderTwoSol p q_c yNeg := isOrderTwoSol_star_of_real hyPos_sol
  have hyPos_tail : ∀ n : ℕ, N ≤ n → yPos n = yPos₀ n := fun n hn ↦
    extendFromTail_eq_of_le p q_c N yPos₀ hn
  have hyNeg_tail : ∀ n : ℕ, N ≤ n → yNeg n = yNeg₀ n := fun n hn ↦ by
    dsimp only [yNeg]; rw [hyPos_tail n hn, hstar₀]
  have hWN' : casoratian yPos yNeg N ≠ 0 := by
    rw [casoratian_def, hyPos_tail N le_rfl, hyPos_tail (N + 1) (Nat.le_succ N),
      hyNeg_tail N le_rfl, hyNeg_tail (N + 1) (Nat.le_succ N)]
    exact hWN
  have hW0 : casoratian yPos yNeg 0 ≠ 0 := fun h0 ↦ by
    have hprod := casoratian_eq_prod_of_isOrderTwoSol hyPos_sol hyNeg_sol N
    rw [h0, mul_zero] at hprod
    exact hWN' hprod
  have hyPos_asymp :
      Tendsto (fun n : ℕ ↦ yPos n / ∏ m ∈ Finset.Ico N n, bvRootPos c m) atTop (𝓝 1) := by
    refine hyPos₀_asymp.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hyPos_tail n hn]
  have hyNeg_asymp :
      Tendsto (fun n : ℕ ↦ yNeg n / ∏ m ∈ Finset.Ico N n, bvRootNeg c m) atTop (𝓝 1) := by
    refine hyNeg₀_asymp.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [hyNeg_tail n hn]
  exact ⟨N, yPos, yNeg, hyPos_sol, hyNeg_sol, rfl, hW0, hyPos_asymp, hyNeg_asymp⟩

end BoundedVariationBasis

/-! ### 3. Non-existence of complex and real minimal solutions -/

section NonExistenceMinimal

private lemma tendsto_bvRootPos_of_tendsto {c : ℕ → ℝ} {q : ℝ} (hc : Tendsto c atTop (𝓝 q)) :
    Tendsto (bvRootPos c) atTop (𝓝 (1 + Complex.I * (Real.sqrt (q - 1) : ℂ))) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (c n - 1)) atTop (𝓝 (Real.sqrt (q - 1))) :=
    (Real.continuous_sqrt.tendsto (q - 1)).comp (hc.sub_const 1)
  have hcast : Tendsto (fun n : ℕ ↦ (Real.sqrt (c n - 1) : ℂ)) atTop
      (𝓝 ((Real.sqrt (q - 1) : ℂ))) :=
    (Complex.continuous_ofReal.tendsto _).comp hsqrt
  exact tendsto_const_nhds.add (hcast.const_mul Complex.I)

private lemma eventually_ne_zero_and_tendsto_ratio_of_asymp {c : ℕ → ℝ} {q : ℝ} {N : ℕ}
    {yPos : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 q))
    (hasymp : Tendsto (fun n : ℕ ↦ yPos n / ∏ m ∈ Finset.Ico N n, bvRootPos c m) atTop (𝓝 1)) :
    (∀ᶠ n in atTop, yPos n ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ yPos (n + 1) / yPos n) atTop
        (𝓝 (1 + Complex.I * (Real.sqrt (q - 1) : ℂ))) := by
  have hne : ∀ᶠ n in atTop, yPos n ≠ 0 := by
    filter_upwards [hasymp.eventually_ne one_ne_zero] with n hn hy0
    exact hn (by rw [hy0, zero_div])
  refine ⟨hne, ?_⟩
  have hsucc : Tendsto (fun n : ℕ ↦ yPos (n + 1) / ∏ m ∈ Finset.Ico N (n + 1), bvRootPos c m)
      atTop (𝓝 1) :=
    hasymp.comp (tendsto_add_atTop_nat 1)
  have hquot : Tendsto (fun n : ℕ ↦
      ((yPos (n + 1) / ∏ m ∈ Finset.Ico N (n + 1), bvRootPos c m) /
        (yPos n / ∏ m ∈ Finset.Ico N n, bvRootPos c m)) * bvRootPos c n) atTop
      (𝓝 (1 + Complex.I * (Real.sqrt (q - 1) : ℂ))) := by
    simpa only [Pi.div_apply, div_one, one_mul] using
      (hsucc.div hasymp one_ne_zero).mul (tendsto_bvRootPos_of_tendsto hc)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop N, hne] with n hn hyn
  rw [Finset.prod_Ico_succ_top hn]
  field_simp [prod_bvRootPos_ne_zero c N n, bvRootPos_ne_zero c n, hyn]

/-- **Non-existence of complex minimal solutions in the bounded-variation oscillatory regime**:
when `c n → q > 1`, `∑ |c (n + 1) - c n| < ∞`, and `∀ n, c n ≠ 0`, the complex recurrence
`y (n + 2) = 2 * y (n + 1) - c n * y n` admits no minimal solution. -/
theorem not_exists_isMinimalSol_of_boundedVariation_complex {c : ℕ → ℝ} {q : ℝ}
    (hq : 1 < q) (hc : Tendsto c atTop (𝓝 q))
    (hvar : Summable fun n : ℕ ↦ |c (n + 1) - c n|)
    (hcnz : ∀ n : ℕ, c n ≠ 0) :
    ¬ ∃ ψ : ℕ → ℂ, IsMinimalSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) ψ := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨N, yPos, yNeg, hyPos, hyNeg, hstar, hW, hyPos_asymp, _⟩ :=
    exists_boundedVariation_asymptotic_global hq hc hvar hcnz
  obtain ⟨_, hyPos_ratio⟩ := eventually_ne_zero_and_tendsto_ratio_of_asymp hc hyPos_asymp
  obtain ⟨a, b, rfl⟩ :=
    exists_linear_comb_of_casoratian_zero_ne_zero hyPos hyNeg hW hψ.isOrderTwoSol
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by
      obtain ⟨n, hn⟩ := hψ.exists_ne_zero
      intro ha0; exact hn (by simp [ha0])
    have hnp : ∀ d : ℂ, ∃ n : ℕ, yNeg n ≠ d * (a * yPos n + 0 * yNeg n) := fun d ↦ by
      by_contra hd; push Not at hd
      exact hW (by rw [casoratian_def, hd 0, hd 1]; ring)
    obtain ⟨hyNeg_ne, hdiv⟩ := hψ.2.2 yNeg hyNeg hnp
    have hnorm_ev : (fun n : ℕ ↦ ‖(a * yPos n + 0 * yNeg n) / yNeg n‖) =ᶠ[atTop] fun _ ↦ ‖a‖ := by
      filter_upwards [hyNeg_ne] with n hne
      have hnorm_eq : ‖yPos n‖ = ‖yNeg n‖ := by rw [hstar, norm_star]
      rw [zero_mul, add_zero, norm_div, norm_mul, hnorm_eq,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hne)]
    have h0 : ‖a‖ = 0 := tendsto_nhds_unique tendsto_const_nhds
      (by simpa only [norm_zero] using hdiv.norm.congr' hnorm_ev)
    exact ha (norm_eq_zero.mp h0)
  · have hnp : ∀ d : ℂ, ∃ n : ℕ, yPos n ≠ d * (a * yPos n + b * yNeg n) := fun d ↦ by
      by_contra hd; push Not at hd
      have hW0 : d * b * casoratian yPos yNeg 0 = 0 := by
        have heq : yPos 0 * (d * (a * yPos 1 + b * yNeg 1)) -
            yPos 1 * (d * (a * yPos 0 + b * yNeg 0)) = d * b * casoratian yPos yNeg 0 := by
          rw [casoratian_def]; ring
        rw [← heq, ← hd 0, ← hd 1]
        ring
      have hd0 : d = 0 :=
        ((mul_eq_zero.mp hW0).resolve_right hW |> mul_eq_zero.mp).resolve_right hb
      have hy0 : yPos 0 = 0 := by simpa [hd0] using hd 0
      have hy1 : yPos 1 = 0 := by simpa [hd0] using hd 1
      exact hW (by simp [casoratian_def, hy0, hy1])
    obtain ⟨hyPos_ev, hdiv⟩ := hψ.2.2 yPos hyPos hnp
    have hr_tend : Tendsto (fun n : ℕ ↦ yNeg n / yPos n) atTop (𝓝 (-(a / b))) := by
      have hlin : Tendsto (fun n : ℕ ↦ ((a * yPos n + b * yNeg n) / yPos n - a) / b) atTop
          (𝓝 (-(a / b))) := by
        simpa only [zero_sub, neg_div] using (hdiv.sub_const a).div_const b
      refine hlin.congr' ?_
      filter_upwards [hyPos_ev] with n hne
      field_simp [hne, hb]; ring
    have hL_norm : ‖-(a / b)‖ = 1 := by
      have hnorm_ev : (fun n : ℕ ↦ ‖yNeg n / yPos n‖) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hyPos_ev] with n hne
        rw [norm_div, hstar, norm_star, div_self (norm_ne_zero_iff.mpr hne)]
      exact tendsto_nhds_unique (hr_tend.norm.congr' hnorm_ev) tendsto_const_nhds
    have hL_ne : -(a / b) ≠ 0 := norm_ne_zero_iff.mp (by rw [hL_norm]; exact one_ne_zero)
    have hlim1 :
        Tendsto (fun n : ℕ ↦ (yNeg (n + 1) / yPos (n + 1)) / (yNeg n / yPos n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Pi.div_def, div_self hL_ne] using
        (hr_tend.comp (tendsto_add_atTop_nat 1)).div hr_tend hL_ne
    let betaPos : ℂ := 1 + Complex.I * (Real.sqrt (q - 1) : ℂ)
    let betaNeg : ℂ := 1 - Complex.I * (Real.sqrt (q - 1) : ℂ)
    have hbetaPos_ne : betaPos ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp [betaPos] at hre
    have hyNeg_ratio : Tendsto (fun n : ℕ ↦ yNeg (n + 1) / yNeg n) atTop (𝓝 betaNeg) := by
      have hst : Tendsto (fun n : ℕ ↦ star (yPos (n + 1) / yPos n)) atTop (𝓝 (star betaPos)) :=
        (continuous_star.tendsto betaPos).comp hyPos_ratio
      have hsβ : star betaPos = betaNeg := by apply Complex.ext <;> simp [betaPos, betaNeg]
      rw [hsβ] at hst
      exact hst.congr fun n ↦ by rw [hstar, star_div₀]
    have hlim2 : Tendsto (fun n : ℕ ↦ (yNeg (n + 1) / yPos (n + 1)) / (yNeg n / yPos n)) atTop
        (𝓝 (betaNeg / betaPos)) := by
      refine (hyNeg_ratio.div hyPos_ratio hbetaPos_ne).congr' ?_
      filter_upwards [hyPos_ev, (tendsto_add_atTop_nat 1).eventually hyPos_ev] with n hn hn1
      have hyn : yNeg n ≠ 0 := by rw [hstar]; exact star_ne_zero.mpr hn
      dsimp only [Pi.div_apply]
      field_simp [hn, hn1, hyn]
    have hβeq : betaNeg = betaPos :=
      (div_eq_one_iff_eq hbetaPos_ne).mp (tendsto_nhds_unique hlim2 hlim1)
    have him := congrArg Complex.im hβeq
    simp only [betaPos, betaNeg, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
      zero_add, zero_sub] at him
    linarith [Real.sqrt_pos.mpr (sub_pos.mpr hq)]

/-- **Non-existence of real minimal solutions in the bounded-variation oscillatory regime**:
when `c n → q > 1`, `∑ |c (n + 1) - c n| < ∞`, and `∀ n, c n ≠ 0`, the real recurrence
`y (n + 2) = 2 * y (n + 1) - c n * y n` admits no minimal solution. -/
theorem not_exists_isMinimalSol_of_boundedVariation_real {c : ℕ → ℝ} {q : ℝ}
    (hq : 1 < q) (hc : Tendsto c atTop (𝓝 q))
    (hvar : Summable fun n : ℕ ↦ |c (n + 1) - c n|)
    (hcnz : ∀ n : ℕ, c n ≠ 0) :
    ¬ ∃ ψ : ℕ → ℝ, IsMinimalSol (fun _ ↦ (2 : ℝ)) (fun n ↦ -c n) ψ := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨N, yPos, yNeg, hyPos, _, hstar, hW, hyPos_asymp, _⟩ :=
    exists_boundedVariation_asymptotic_global hq hc hvar hcnz
  obtain ⟨hyPos_ne, hyPos_ratio⟩ := eventually_ne_zero_and_tendsto_ratio_of_asymp hc hyPos_asymp
  let u₁ : ℕ → ℝ := fun n ↦ (yPos n).re
  let u₂ : ℕ → ℝ := fun n ↦ (yPos n).im
  have hu₁ : IsOrderTwoSol (fun _ ↦ (2 : ℝ)) (fun n ↦ -c n) u₁ := fun n ↦ by
    have h := congrArg Complex.re (hyPos n)
    simpa only [u₁, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, neg_zero] using h
  have hu₂ : IsOrderTwoSol (fun _ ↦ (2 : ℝ)) (fun n ↦ -c n) u₂ := fun n ↦ by
    have h := congrArg Complex.im (hyPos n)
    simpa only [u₂, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, neg_zero] using h
  have hW_real : casoratian u₁ u₂ 0 ≠ 0 := fun h0 ↦ by
    apply hW
    have hrel : casoratian yPos yNeg 0 = -2 * Complex.I * ((casoratian u₁ u₂ 0 : ℝ) : ℂ) := by
      have hdecomp : ∀ k : ℕ, yPos k = (u₁ k : ℂ) + (u₂ k : ℂ) * Complex.I := fun k ↦
        (Complex.re_add_im (yPos k)).symm
      have hdecomp' : ∀ k : ℕ, yNeg k = (u₁ k : ℂ) - (u₂ k : ℂ) * Complex.I := fun k ↦ by
        rw [hstar]; dsimp only
        rw [hdecomp k, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [casoratian_def, casoratian_def, hdecomp 0, hdecomp 1, hdecomp' 0, hdecomp' 1]
      push_cast; ring
    rw [hrel, h0, Complex.ofReal_zero, mul_zero]
  obtain ⟨a, b, hψ_eq⟩ :=
    exists_linear_comb_of_casoratian_zero_ne_zero hu₁ hu₂ hW_real hψ.isOrderTwoSol
  let z : ℂ := ⟨a, -b⟩
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have ha0 : a = 0 := congrArg Complex.re hz0
    have hb0 : b = 0 := neg_eq_zero.mp (congrArg Complex.im hz0)
    obtain ⟨n, hn⟩ := hψ.exists_ne_zero
    exact hn (by rw [hψ_eq]; simp [ha0, hb0])
  have hψ_re : ∀ n : ℕ, ψ n = (z * yPos n).re := fun n ↦ by
    rw [hψ_eq]; simp [z, u₁, u₂, Complex.mul_re]
  let v : ℕ → ℝ := fun n ↦ (z * yPos n).im
  have hv_eq : ∀ n : ℕ, v n = -b * u₁ n + a * u₂ n := fun n ↦ by
    simp only [v, z, u₁, u₂, Complex.mul_im]; ring
  have hv_sol : IsOrderTwoSol (fun _ ↦ (2 : ℝ)) (fun n ↦ -c n) v := fun n ↦ by
    simpa only [hv_eq, Pi.add_apply] using ((hu₁.const_mul (-b)).add (hu₂.const_mul a)) n
  have hW_ψv : casoratian ψ v 0 ≠ 0 := by
    have hcalc : casoratian ψ v 0 = (a ^ 2 + b ^ 2) * casoratian u₁ u₂ 0 := by
      rw [casoratian_def, casoratian_def, hψ_eq, hv_eq 0, hv_eq 1]; ring
    rw [hcalc]
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      by_contra hle
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact hz_ne (Complex.ext ha0 (by simp [z, hb0]))
    exact mul_ne_zero hpos.ne' hW_real
  have hnp : ∀ d : ℝ, ∃ n : ℕ, v n ≠ d * ψ n := fun d ↦ by
    by_contra hd; push Not at hd
    exact hW_ψv (by rw [casoratian_def, hd 0, hd 1]; ring)
  obtain ⟨hv_ev, hdiv⟩ := hψ.2.2 v hv_sol hnp
  let w : ℕ → ℂ := fun n ↦ ((ψ n / v n : ℝ) : ℂ) + Complex.I
  have hw_tend : Tendsto w atTop (𝓝 Complex.I) := by
    have hcast : Tendsto (fun n : ℕ ↦ ((ψ n / v n : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hdiv
    simpa only [zero_add] using hcast.add tendsto_const_nhds
  have hw_eq : ∀ᶠ n in atTop, w n = z * yPos n / (v n : ℂ) := by
    filter_upwards [hv_ev] with n hvn
    have hvnC : (v n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvn
    have hzy : z * yPos n = (ψ n : ℂ) + (v n : ℂ) * Complex.I := by
      rw [hψ_re n]; exact (Complex.re_add_im (z * yPos n)).symm
    dsimp only [w]; rw [hzy]; push_cast; field_simp [hvnC]
  let betaPos : ℂ := 1 + Complex.I * (Real.sqrt (q - 1) : ℂ)
  have hbetaPos_ne : betaPos ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [betaPos] at hre
  have hquot_tend : Tendsto (fun n : ℕ ↦ (w (n + 1) / w n) / (yPos (n + 1) / yPos n))
      atTop (𝓝 betaPos⁻¹) := by
    have hw_ratio : Tendsto (fun n : ℕ ↦ w (n + 1) / w n) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Pi.div_def, div_self Complex.I_ne_zero] using
        (hw_tend.comp (tendsto_add_atTop_nat 1)).div hw_tend Complex.I_ne_zero
    simpa only [Pi.div_def, one_div] using hw_ratio.div hyPos_ratio hbetaPos_ne
  have him_zero : ∀ᶠ n in atTop, ((w (n + 1) / w n) / (yPos (n + 1) / yPos n)).im = 0 := by
    filter_upwards [hw_eq, (tendsto_add_atTop_nat 1).eventually hw_eq, hv_ev,
      (tendsto_add_atTop_nat 1).eventually hv_ev, hyPos_ne,
      (tendsto_add_atTop_nat 1).eventually hyPos_ne] with n hwn hwn1 hvn hvn1 hyn hyn1
    have hvnC : (v n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvn
    have hvn1C : (v (n + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvn1
    have hreal_eq : (w (n + 1) / w n) / (yPos (n + 1) / yPos n) = ((v n / v (n + 1) : ℝ) : ℂ) := by
      rw [hwn, hwn1]; push_cast; field_simp [hz_ne, hyn, hyn1, hvnC, hvn1C]
    rw [hreal_eq, Complex.ofReal_im]
  have hβ_inv_im : (betaPos⁻¹).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hquot_tend)
      (tendsto_const_nhds.congr' (him_zero.mono fun _ h ↦ h.symm))
  have him_neg : (betaPos⁻¹).im = -Real.sqrt (q - 1) / Complex.normSq betaPos := by
    rw [Complex.inv_im]; simp [betaPos]
  have hne0 : -Real.sqrt (q - 1) / Complex.normSq betaPos ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hq)).ne')
      (Complex.normSq_pos.mpr hbetaPos_ne).ne'
  exact hne0 (him_neg.symm.trans hβ_inv_im)

end NonExistenceMinimal

/-! ### 4. Domain-authentic and sharpness witnesses -/

section Witnesses

/-- Concrete non-constant bounded-variation witness `c n = 2 + 1 / (n + 1)`: satisfies `c n → 2`,
`∑ |c (n + 1) - c n| < ∞`, and `∀ n, c n ≠ 0`, yielding both the global oscillatory asymptotic
basis and non-existence of complex and real minimal solutions. -/
theorem exists_boundedVariation_witness :
    let c : ℕ → ℝ := fun n ↦ 2 + 1 / ((n : ℝ) + 1)
    c 0 ≠ c 1 ∧ Tendsto c atTop (𝓝 (2 : ℝ)) ∧
      Summable (fun n : ℕ ↦ |c (n + 1) - c n|) ∧ (∀ n : ℕ, c n ≠ 0) ∧
      (∃ (N : ℕ) (yPos yNeg : ℕ → ℂ),
        IsOrderTwoSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) yPos ∧
        IsOrderTwoSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) yNeg ∧
        yNeg = (fun n ↦ star (yPos n)) ∧ casoratian yPos yNeg 0 ≠ 0 ∧
        Tendsto (fun n : ℕ ↦ yPos n / ∏ m ∈ Finset.Ico N n, bvRootPos c m) atTop (𝓝 1) ∧
        Tendsto (fun n : ℕ ↦ yNeg n / ∏ m ∈ Finset.Ico N n, bvRootNeg c m) atTop (𝓝 1)) ∧
      (¬ ∃ ψ : ℕ → ℂ, IsMinimalSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) ψ) ∧
      (¬ ∃ ψ : ℕ → ℝ, IsMinimalSol (fun _ ↦ (2 : ℝ)) (fun n ↦ -c n) ψ) := by
  dsimp only
  set c : ℕ → ℝ := fun n ↦ 2 + 1 / ((n : ℝ) + 1)
  have hnc : c 0 ≠ c 1 := by norm_num [c]
  have hctend : Tendsto c atTop (𝓝 (2 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add h0
  have hvar : Summable fun n : ℕ ↦ |c (n + 1) - c n| := by
    have heq : (fun n : ℕ ↦ |c (n + 1) - c n|) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := funext fun n ↦ by
      have hsub : c (n + 1) - c n = -(1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
        dsimp only [c]; push_cast; ring
      have hnonneg : 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      rw [hsub, abs_neg, abs_of_nonneg hnonneg]
    rw [heq]
    refine summable_of_sum_range_le (c := (1 : ℝ)) (fun n ↦ ?_) fun M ↦ ?_
    · rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have htel : ∑ k ∈ Finset.range M, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 - 1 / ((M : ℝ) + 1) := by
        induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      rw [htel]
      linarith [show (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) by positivity]
  have hcnz : ∀ n : ℕ, c n ≠ 0 := fun n ↦ by dsimp only [c]; positivity
  exact ⟨hnc, hctend, hvar, hcnz,
    exists_boundedVariation_asymptotic_global (by norm_num : (1 : ℝ) < 2) hctend hvar hcnz,
    not_exists_isMinimalSol_of_boundedVariation_complex
      (by norm_num : (1 : ℝ) < 2) hctend hvar hcnz,
    not_exists_isMinimalSol_of_boundedVariation_real
      (by norm_num : (1 : ℝ) < 2) hctend hvar hcnz⟩

private def sharpnessTailSeq : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | k + 2 => 2 * sharpnessTailSeq (k + 1) - 3 * sharpnessTailSeq k

private lemma sharpnessTailSeq_ne_zero (k : ℕ) : sharpnessTailSeq k ≠ 0 := by
  have hmod : ∀ n : ℕ, sharpnessTailSeq n % 3 ≠ 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => norm_num [sharpnessTailSeq]
      | 1 => norm_num [sharpnessTailSeq]
      | m + 2 =>
        have hm1 : sharpnessTailSeq (m + 1) % 3 ≠ 0 := ih (m + 1) (by omega)
        dsimp only [sharpnessTailSeq]; omega
  intro h0
  exact hmod k (by rw [h0]; rfl)

private lemma isMinimalSol_zero_init_aux {K : Type} [NormedField K] [CharZero K] :
    IsMinimalSol (fun _ ↦ (2 : K)) (fun n ↦ if n = 0 then (0 : K) else -(3 : K))
      (fun n ↦ if n = 0 then (1 : K) else 0) := by
  let pK : ℕ → K := fun _ ↦ (2 : K)
  let qK : ℕ → K := fun n ↦ if n = 0 then (0 : K) else -(3 : K)
  let ψK : ℕ → K := fun n ↦ if n = 0 then (1 : K) else 0
  have hψK : IsOrderTwoSol pK qK ψK := fun n ↦ by cases n <;> simp [pK, qK, ψK]
  refine ⟨hψK, ⟨0, by simp⟩, fun x hx hnp ↦ ?_⟩
  have hv_sol : IsOrderTwoSol (fun _ ↦ (2 : K)) (fun _ ↦ -(3 : K))
      (fun k ↦ (sharpnessTailSeq k : K)) := fun k ↦ by
    change (sharpnessTailSeq (k + 2) : K) =
      2 * (sharpnessTailSeq (k + 1) : K) + -(3 : K) * (sharpnessTailSeq k : K)
    simp only [sharpnessTailSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  have hx_shift : IsOrderTwoSol (fun _ ↦ (2 : K)) (fun _ ↦ -(3 : K)) (fun k ↦ x (k + 1)) := fun k ↦
    by simpa only [pK, qK, Nat.succ_ne_zero, ↓reduceIte] using hx (k + 1)
  have hx2 : x 2 = x 1 * (2 : K) := by
    have h0 := hx 0
    simp only [↓reduceIte, zero_mul, add_zero] at h0
    rw [h0, mul_comm]
  have hx_tail : ∀ k : ℕ, x (k + 1) = x 1 * (sharpnessTailSeq k : K) :=
    congrFun (eq_of_isOrderTwoSol hx_shift (hv_sol.const_mul (x 1))
      (by simp [sharpnessTailSeq]) (by simpa [sharpnessTailSeq] using hx2))
  have hx1_ne : x 1 ≠ 0 := by
    intro hx1
    obtain ⟨n, hn⟩ := hnp (x 0)
    cases n with
    | zero => exact hn (by simp)
    | succ k => exact hn (by simp [hx_tail k, hx1])
  have hx_ev : ∀ᶠ n in atTop, x n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hx_tail k]
    exact mul_ne_zero hx1_ne (Int.cast_ne_zero.mpr (sharpnessTailSeq_ne_zero k))
  have hdiv : Tendsto (fun n : ℕ ↦ ψK n / x n) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [ψK, show n ≠ 0 by omega]
  exact ⟨hx_ev, hdiv⟩

/-- Sharpness witness showing that the nonvanishing hypothesis `∀ n, c n ≠ 0` in
`DifferenceEquation.not_exists_isMinimalSol_of_boundedVariation_real` and
`DifferenceEquation.not_exists_isMinimalSol_of_boundedVariation_complex` cannot be omitted:
for `c 0 = 0`, `c (n + 1) = 3`, we have `c n → 3 > 1` and `∑ |c (n + 1) - c n| < ∞`, yet
`ψ 0 = 1`, `ψ (n + 1) = 0` is a minimal solution over both `ℝ` and `ℂ`. -/
theorem exists_minimalSol_of_boundedVariation_zero_init :
    let c : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 3
    let ψ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
    Tendsto c atTop (𝓝 (3 : ℝ)) ∧
      Summable (fun n : ℕ ↦ |c (n + 1) - c n|) ∧ c 0 = 0 ∧
      IsMinimalSol (fun _ ↦ (2 : ℝ)) (fun n ↦ -c n) ψ ∧
      IsMinimalSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) (fun n ↦ (ψ n : ℂ)) := by
  dsimp only
  set c : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 3
  set ψ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hctend : Tendsto c atTop (𝓝 (3 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [c, show n ≠ 0 by omega]
  have hvar : Summable fun n : ℕ ↦ |c (n + 1) - c n| := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [c, hn0]
  have hminR : IsMinimalSol (fun _ ↦ (2 : ℝ)) (fun n ↦ -c n) ψ := by
    have hqR : (fun n : ℕ ↦ -c n) = fun n ↦ if n = 0 then (0 : ℝ) else -(3 : ℝ) :=
      funext fun n ↦ by by_cases h : n = 0 <;> simp [c, h]
    rw [hqR]
    exact isMinimalSol_zero_init_aux
  have hminC : IsMinimalSol (fun _ ↦ (2 : ℂ)) (fun n ↦ -(c n : ℂ)) (fun n ↦ (ψ n : ℂ)) := by
    have hqC : (fun n : ℕ ↦ -(c n : ℂ)) = fun n ↦ if n = 0 then (0 : ℂ) else -(3 : ℂ) :=
      funext fun n ↦ by by_cases h : n = 0 <;> simp [c, h]
    have hψC : (fun n : ℕ ↦ (ψ n : ℂ)) = fun n ↦ if n = 0 then (1 : ℂ) else 0 :=
      funext fun n ↦ by by_cases h : n = 0 <;> simp [ψ, h]
    rw [hqC, hψC]
    exact isMinimalSol_zero_init_aux
  exact ⟨hctend, hvar, rfl, hminR, hminC⟩

end Witnesses

end DifferenceEquation
