module

public import PaperLib.NumberTheory.LSeries.DirichletZeroDensity
public import TauCeti.NumberTheory.LFunctions.Hecke.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Dirichlet

import PaperLib.NumberTheory.ClassFieldHecke.DirichletZeroDetection
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.CoefficientBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ExceptionalPole
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Horizontal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.LeftContour
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PoleRemoved
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PowerLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Principal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Repulsion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ResidueClass
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.SafeHeight
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Truncation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion
import TauCeti.NumberTheory.DirichletCharacter.Primitive.RayClass
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic
import TauCeti.NumberTheory.LSeries.SmoothedSum.Contour
import TauCeti.NumberTheory.LSeries.SmoothedSum.ContourEstimate
import TauCeti.NumberTheory.LSeries.SmoothedSum.MoebiusMollifier
import TauCeti.NumberTheory.LSeries.SmoothedSum.Prefix
import TauCeti.NumberTheory.LSeries.SmoothedSum.ZeroFreeRegion

/-!
# Dirichlet–Hecke Bridge and Zero-Free Box Mellin Shift over `ℚ`

This auxiliary module provides the (under standard Lean axioms) analytic bridge between primitive
Dirichlet characters and primitive ray-class characters of `ℚ`, the zero-free box bound for
`logDeriv χ.LFunction` (via Borel–Carathéodory + Schwarz on a zero-free disc), and the smoothed
von Mangoldt Mellin contour shift used by `PaperLib.NumberTheory.ClassFieldHecke.ArtinShortEuler`.

## Main declarations

- `DirichletCharacter.toPrimitiveRayClassRat`,
  `DirichletCharacter.heckeLFunctionC_toPrimitiveRayClassRat`: for primitive `χ mod q` (`q ≥ 2`),
  `heckeLFunctionC χ.toPrimitiveRayClassRat.character s = χ.LFunction s` for all `s : ℂ`.
- `DirichletCharacter.norm_logDeriv_LFunction_le_of_hasNoZeroInBox`: explicit Borel–Carathéodory
  bound for `logDeriv χ.LFunction` on `1 - η / 2 ≤ s.re ≤ 2`, `|s.im| ≤ H - 2` inside a zero-free
  box `[1 - η, 1] × [-H, H]`.
- `DirichletCharacter.exists_norm_tsum_vonMangoldt_smooth_add_logDeriv_le`: universal smoothed
  von Mangoldt Mellin contour shift inside a zero-free box.
-/

public noncomputable section

open Complex Real Filter MeasureTheory Finset TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped Topology ArithmeticFunction DirichletCharacter

namespace DirichletCharacter

open PaperLib.DirichletCharacter

/-! ### 1. Primitive Dirichlet–Hecke Bridge over `ℚ` -/

/-- The `PrimitiveRayClassCharacter ℚ` attached to a Dirichlet character `χ` of modulus `q ≥ 1`. -/
@[expose] def toPrimitiveRayClassRat {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    PrimitiveRayClassCharacter ℚ :=
  PrimitiveRayClassCharacter.of ((ratDirichletEquiv q (NeZero.ne q)).symm χ)

/-- Definitional expansion of `DirichletCharacter.toPrimitiveRayClassRat`. -/
theorem toPrimitiveRayClassRat_def {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ.toPrimitiveRayClassRat =
      PrimitiveRayClassCharacter.of ((ratDirichletEquiv q (NeZero.ne q)).symm χ) := rfl

/-- **Full analytic bridge over `ℚ`**: for any primitive Dirichlet character `χ` of modulus `q ≥ 2`,
`heckeLFunctionC χ.toPrimitiveRayClassRat.character s = χ.LFunction s` for every `s : ℂ`. -/
theorem heckeLFunctionC_toPrimitiveRayClassRat {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hq : 2 ≤ q) (hprim : χ.IsPrimitive) (s : ℂ) :
    heckeLFunctionC χ.toPrimitiveRayClassRat.character s = χ.LFunction s := by
  have hχne1 : χ ≠ 1 := fun h1 ↦ by
    have hc := (isPrimitive_def χ).mp hprim; rw [h1, conductor_one] at hc; omega
  let ψ : PrimitiveDirichletCharacter := ⟨⟨q, NeZero.pos q⟩, χ, hprim⟩
  have hψ : ψ.toPrimitiveRayClassCharacter = χ.toPrimitiveRayClassRat :=
    PrimitiveDirichletCharacter.toPrimitiveRayClassCharacter_apply ψ
  rw [← hψ]
  exact PrimitiveDirichletCharacter.heckeLFunctionC_toPrimitiveRayClassCharacter_apply ψ
    (Or.inr hχne1)

/-! ### 2. Zero-Free Box Bound for `logDeriv χ.LFunction` via Borel–Carathéodory -/

/-- Uniform bound `‖logDeriv χ.LFunction s‖ ≤ 2` on the half-plane `Re s > 2`. -/
private lemma norm_logDeriv_LFunction_le_two_of_two_lt_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 < s.re) :
    ‖logDeriv χ.LFunction s‖ ≤ 2 := by
  rw [χ.logDeriv_LFunction_eq_neg_LSeries (by linarith), norm_neg, LSeries]
  have hdom : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun n ↦ by
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
  have hterm_le : ∀ n : ℕ, ‖LSeries.term ((fun k : ℕ ↦ χ k) * (fun k : ℕ ↦ (Λ k : ℂ))) s n‖ ≤
      if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0 := fun n ↦ by
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [LSeries.term]
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hlog_le : Λ n ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos
          (div_pos (Real.rpow_pos_of_pos hn_pos (1 / 2)) (Real.exp_pos 1))
        rw [Real.log_div (Real.rpow_pos_of_pos hn_pos (1 / 2)).ne' (Real.exp_pos 1).ne',
          Real.log_rpow hn_pos, Real.log_exp] at h1
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : (n : ℝ) ^ (1 / 2 : ℝ) / Real.exp 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) / 2 :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) two_pos he
        exact ArithmeticFunction.vonMangoldt_le_log.trans (by linarith)
      rw [ite_eq_left hn, LSeries.norm_term_eq, ite_eq_right hn0, Pi.mul_apply, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hpow_le : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le
          (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)) hs.le
      calc ‖χ n‖ * Λ n / (n : ℝ) ^ s.re
          ≤ 1 * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ (2 : ℝ) := by
            gcongr; exact χ.norm_le_one n
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [one_mul, ← Real.rpow_sub hn_pos]; congr 1; norm_num
  have hsum2 : Summable fun n : ℕ ↦ if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0 :=
    hdom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun n ↦ by by_cases h : 2 ≤ n <;> simp [h, Real.rpow_nonneg])
  have hsum_norm : Summable fun n : ℕ ↦
      ‖LSeries.term ((fun k : ℕ ↦ χ k) * (fun k : ℕ ↦ (Λ k : ℂ))) s n‖ :=
    hsum2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ((hsum_norm.tsum_le_tsum hterm_le hsum2).trans ?_)
  have htele_step : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        2 * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsq1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
    have hsq1_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
    have hdiff : Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) =
        1 / (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      have h1 := Real.sq_sqrt hn_pos.le
      have h2 : (Real.sqrt ((n - 1 : ℕ) : ℝ)) ^ 2 = (n : ℝ) - 1 := by
        rw [Real.sq_sqrt hn1_pos.le, Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith
    have hinv_diff : (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹ =
        1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
          (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
      rw [inv_sub_inv hsq1_pos.ne' hsq_pos.ne', hdiff]; field_simp [hsq1_pos.ne', hsq_pos.ne']
    rw [hinv_diff]
    have hden : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have hpow32 : (n : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (n : ℝ) * (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
      have hsq_eq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      rw [hpow32]
      nlinarith [mul_nonneg hsq1_pos.le hsq_pos.le]
    rw [Real.rpow_neg hn_pos.le, ← one_div]
    calc 1 / (n : ℝ) ^ (3 / 2 : ℝ) = 2 * (1 / (2 * (n : ℝ) ^ (3 / 2 : ℝ))) := by ring
      _ ≤ 2 * (1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
            (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)))) := by gcongr
  refine hsum2.tsum_le_of_sum_range_le fun N ↦ ?_
  have htel : ∑ n ∈ Finset.Icc 2 N,
      2 * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) ≤ 2 := by
    rcases lt_or_ge N 2 with hN | hN
    · simp [Finset.Icc_eq_empty_of_lt hN]
    · have heq : ∑ n ∈ Finset.Icc 2 N,
          2 * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) =
          2 * (1 - (Real.sqrt (N : ℝ))⁻¹) := by
        induction N, hN using Nat.le_induction with
        | base => simp
        | succ m hm ihm =>
          rw [Finset.sum_Icc_succ_top (by omega), ihm, Nat.add_sub_cancel]; ring
      rw [heq]; linarith [inv_nonneg.mpr (Real.sqrt_nonneg (N : ℝ))]
  have hsub_fin : (Finset.range N).filter (2 ≤ ·) ⊆ Finset.Icc 2 N := fun n hn ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨hn.2, hn.1.le⟩
  calc ∑ n ∈ Finset.range N, (if 2 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0)
      = ∑ n ∈ (Finset.range N).filter (2 ≤ ·), (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [Finset.sum_filter]
    _ ≤ ∑ n ∈ (Finset.range N).filter (2 ≤ ·),
          2 * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) :=
          Finset.sum_le_sum fun n hn ↦ htele_step n (Finset.mem_filter.mp hn).2
    _ ≤ ∑ n ∈ Finset.Icc 2 N,
          2 * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ - (Real.sqrt (n : ℝ))⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun n hn _ ↦
            (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans
              (htele_step n (Finset.mem_Icc.mp hn).1)
    _ ≤ 2 := htel

/-- Uniform upper bound `‖LSeries χ.eulerLogCoeff s‖ ≤ 2` on `Re s ≥ 2`. -/
private lemma norm_LSeries_eulerLogCoeff_le_two {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 2 ≤ s.re) : ‖LSeries χ.eulerLogCoeff s‖ ≤ 2 := by
  rw [LSeries]
  have hdom : Summable fun n : ℕ ↦
      (if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0) := by
    have h1 : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2 := by
      simp [one_div]
    refine (h1.mul_left 2).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun n ↦ ?_
    split_ifs with hn
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))
          ≤ 1 / ((n : ℝ) * ((n : ℝ) / 2)) :=
            one_div_le_one_div_of_le (by positivity) (by gcongr)
        _ = 2 * (1 / (n : ℝ) ^ 2) := by field_simp [hn_pos.ne']
    · positivity
  have hpt : ∀ n : ℕ, ‖LSeries.term χ.eulerLogCoeff s n‖ ≤
      if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0 := fun n ↦ by
    rcases lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp [LSeries.term]
    · have hn0 : n ≠ 0 := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [ite_eq_left hn, LSeries.norm_term_eq, ite_eq_right hn0]
      have hpow_ge : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le
          (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n)) hs
      calc ‖χ.eulerLogCoeff n‖ / (n : ℝ) ^ s.re
          ≤ 1 / (n : ℝ) ^ (2 : ℝ) :=
            div_le_div₀ zero_le_one (χ.norm_eulerLogCoeff_le_one n) (by positivity) hpow_ge
        _ = 1 / ((n : ℝ) ^ 2) := by rw [Real.rpow_two]
        _ ≤ 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
            refine one_div_le_one_div_of_le (by
              have : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega); positivity) ?_
            have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            nlinarith
  have hsum_norm : Summable fun n : ℕ ↦ ‖LSeries.term χ.eulerLogCoeff s n‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt
  have htel : ∑' n : ℕ, (if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0) ≤ 1 := by
    refine hdom.tsum_le_of_sum_range_le fun N ↦ ?_
    have hstep : ∀ n : ℕ, 2 ≤ n →
        (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) =
          1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      have hsub1 : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      field_simp [hn_pos.ne', hn1_pos.ne']; linarith
    have hsum_Icc : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
      rcases lt_or_ge N 2 with hN | hN
      · simp [Finset.Icc_eq_empty_of_lt hN]
      · have heq : ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) =
            1 - 1 / (N : ℝ) := by
          induction N, hN using Nat.le_induction with
          | base => norm_num
          | succ m hm ihm =>
            rw [Finset.sum_Icc_succ_top (by omega), ihm, hstep (m + 1) (by omega),
              Nat.add_sub_cancel]; ring
        rw [heq]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
    have hsub : (Finset.range N).filter (2 ≤ ·) ⊆ Finset.Icc 2 N := fun n hn ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨hn.2, hn.1.le⟩
    calc ∑ n ∈ Finset.range N, (if 2 ≤ n then (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0)
        = ∑ n ∈ (Finset.range N).filter (2 ≤ ·), (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_filter]
      _ ≤ ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 1 := hsum_Icc
  exact ((norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hpt hdom).trans htel)).trans (by norm_num)

/-- **Zero-free box bound for `logDeriv χ.LFunction`** via Borel–Carathéodory + Schwarz:
if a nonprincipal Dirichlet character `χ` of modulus `q ≥ 2` has no zeros in
`[1 - η, 1] × [-H, H]` (`0 < η ≤ 1 / 4`, `4 ≤ H`), then on `1 - η / 2 ≤ s.re ≤ 2`,
`|s.im| ≤ H - 2`,
`‖logDeriv χ.LFunction s‖ ≤ (1600 / η ^ 2) * (Real.log q + Real.log (H + 4))`. -/
theorem norm_logDeriv_LFunction_le_of_hasNoZeroInBox {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hq : 2 ≤ q) (hχ : χ ≠ 1) {η H : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hH : 4 ≤ H) (hZF : HasNoZeroInBox χ (1 - η) H)
    {s : ℂ} (hs_lo : 1 - η / 2 ≤ s.re) (hs_hi : s.re ≤ 2) (hs_im : |s.im| ≤ H - 2) :
    ‖logDeriv χ.LFunction s‖ ≤
      (1600 / η ^ 2) * (Real.log (q : ℝ) + Real.log (H + 4)) := by
  set c : ℂ := (2 : ℂ) + (s.im : ℂ) * I
  set R : ℝ := 1 + 7 * η / 8
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_lt2 : R < 2 := by dsimp [R]; linarith
  have hball_ne : 0 ∉ χ.LFunction '' Metric.ball c R := by
    rintro ⟨z, hz, hz0⟩
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have hre_ge : 1 - η < z.re := by
      have h1 : |z.re - 2| ≤ ‖z - c‖ := by
        simpa [c] using Complex.abs_re_le_norm (z - c)
      rw [abs_le] at h1; dsimp [R] at hz; linarith
    have him_le : |z.im| ≤ H := by
      have h1 : |z.im - s.im| ≤ ‖z - c‖ := by
        simpa [c] using Complex.abs_im_le_norm (z - c)
      have h2 : |z.im| - |s.im| ≤ |z.im - s.im| := abs_sub_abs_le_abs_sub z.im s.im
      linarith
    by_cases hre1 : 1 ≤ z.re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hre1 hz0
    · exact (hasNoZeroInBox_iff χ (1 - η) H).mp hZF z hre_ge.le (by linarith) him_le hz0
  have hsc : IsSimplyConnected (Metric.ball c R) :=
    have : ContractibleSpace (Metric.ball c R) :=
      Convex.contractibleSpace (convex_ball c R) (Metric.nonempty_ball.mpr hR_pos)
    SimplyConnectedSpace.ofContractible _
  obtain ⟨F₀, hF₀d, hF₀exp⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc
    Metric.isOpen_ball (DirichletCharacter.differentiable_LFunction hχ).differentiableOn hball_ne
  set F : ℂ → ℂ := fun z ↦ F₀ z - F₀ c + LSeries χ.eulerLogCoeff c
  have hFd : DifferentiableOn ℂ F (Metric.ball c R) :=
    (hF₀d.sub_const _).add_const _
  have hFexp : Set.EqOn (Complex.exp ∘ F) χ.LFunction (Metric.ball c R) := fun z hz ↦ by
    have hc_mem : c ∈ Metric.ball c R := Metric.mem_ball_self hR_pos
    have hexp_c : Complex.exp (LSeries χ.eulerLogCoeff c) = Complex.exp (F₀ c) := by
      rw [χ.exp_LSeries_eulerLogCoeff (by simp [c]), ← hF₀exp hc_mem]; rfl
    dsimp [F, Function.comp]
    rw [Complex.exp_add, Complex.exp_sub, hexp_c, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
    exact hF₀exp hz
  have hFc_norm : ‖F c‖ ≤ 2 := by
    have : F c = LSeries χ.eulerLogCoeff c := by simp [F]
    rw [this]; exact norm_LSeries_eulerLogCoeff_le_two χ (by simp [c])
  set M : ℝ := Real.log (q : ℝ) + Real.log (H + 4) + 2
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hlogH_ge1 : 1 ≤ Real.log (H + 4) := by
    simpa using Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ H + 4)
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hFre_le : ∀ z ∈ Metric.ball c R, (F z).re ≤ M := fun z hz ↦ by
    have hz_norm_lt : ‖z - c‖ < R := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have hre_ge : (1 / 2 : ℝ) < z.re := by
      have h1 : |z.re - 2| ≤ ‖z - c‖ := by simpa [c] using Complex.abs_re_le_norm (z - c)
      rw [abs_le] at h1; dsimp [R] at hz_norm_lt; linarith
    have hre_le : z.re ≤ 4 := by
      have h1 : |z.re - 2| ≤ ‖z - c‖ := by simpa [c] using Complex.abs_re_le_norm (z - c)
      rw [abs_le] at h1; linarith
    have him_le : |z.im| ≤ H := by
      have h1 : |z.im - s.im| ≤ ‖z - c‖ := by simpa [c] using Complex.abs_im_le_norm (z - c)
      have h2 : |z.im| - |s.im| ≤ |z.im - s.im| := abs_sub_abs_le_abs_sub z.im s.im
      linarith
    have hz_norm : ‖z‖ ≤ H + 4 := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos (by linarith : 0 < z.re)] at h1; linarith
    have hL_bd : ‖χ.LFunction z‖ ≤ 2 * (q : ℝ) * (H + 4) := by
      have h1 := χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith)
      calc ‖χ.LFunction z‖ ≤ (q : ℝ) * ‖z‖ / z.re := h1
        _ ≤ (q : ℝ) * (H + 4) / (1 / 2) := by
            exact div_le_div₀ (by positivity) (by gcongr) (by norm_num) hre_ge.le
        _ = 2 * (q : ℝ) * (H + 4) := by ring
    have hexp_bd : Real.exp (F z).re ≤ 2 * (q : ℝ) * (H + 4) := by
      rw [← Complex.norm_exp, show Complex.exp (F z) = χ.LFunction z from hFexp hz]
      exact hL_bd
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_bd
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul two_pos.ne' (by positivity)] at hlog
    have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
    dsimp [M]; linarith
  set r₁ : ℝ := 1 + 3 * η / 4
  have hr₁_lt : r₁ < R := by dsimp [r₁, R]; linarith
  have hF_bd_r₁ : ∀ z ∈ Metric.ball c r₁, ‖F z - F c‖ ≤ 32 / η * (M + 2) := fun z hz ↦ by
    set g : ℂ → ℂ := fun w ↦ F (c + w) - F c
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R) := by
      intro w hw
      have hw' : c + w ∈ Metric.ball c R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hcomp : DifferentiableAt ℂ (fun u : ℂ ↦ F (c + u)) w :=
        (hFd.differentiableAt (Metric.isOpen_ball.mem_nhds hw')).comp w
          ((differentiableAt_const c).add differentiableAt_id)
      exact (hcomp.sub_const _).differentiableWithinAt
    have hg_re : Set.MapsTo g (Metric.ball 0 R) {u : ℂ | u.re ≤ M + 2} := fun w hw ↦ by
      have hw' : c + w ∈ Metric.ball c R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      simp only [Set.mem_ofPred_eq, g, sub_re]
      have h1 := hFre_le (c + w) hw'
      have h2 : -(F c).re ≤ 2 := by linarith [neg_le_abs (F c).re, Complex.abs_re_le_norm (F c)]
      linarith
    have hw_mem : z - c ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).trans hr₁_lt
    have hbc := Complex.borelCaratheodory_zero (by linarith : 0 < M + 2) hg_diff hg_re hR_pos
      hw_mem (by simp [g])
    have hnorm_lt : ‖z - c‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hden : η / 8 ≤ R - ‖z - c‖ := by dsimp [R, r₁] at hnorm_lt ⊢; linarith
    have hnum : ‖z - c‖ ≤ 2 := by dsimp [r₁] at hnorm_lt; linarith
    have hgz : g (z - c) = F z - F c := by simp [g]
    rw [hgz] at hbc
    calc ‖F z - F c‖ ≤ 2 * (M + 2) * ‖z - c‖ / (R - ‖z - c‖) := hbc
      _ ≤ 2 * (M + 2) * 2 / (η / 8) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
      _ = 32 / η * (M + 2) := by ring
  have hs_mem_r₁ : s ∈ Metric.ball c r₁ := by
    rw [Metric.mem_ball, Complex.dist_eq]
    have hsub : s - c = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [c]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    dsimp [r₁]; linarith
  have hball_sub : Metric.ball s (η / 4) ⊆ Metric.ball c r₁ := fun z hz ↦ by
    rw [Metric.mem_ball] at hz ⊢
    have hsc_dist : dist s c ≤ 1 + η / 2 := by
      rw [Complex.dist_eq]
      have hsub : s - c = ((s.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [c]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    calc dist z c ≤ dist z s + dist s c := dist_triangle z s c
      _ < η / 4 + (1 + η / 2) := by linarith
      _ = r₁ := by dsimp [r₁]; ring
  have hmaps : Set.MapsTo F (Metric.ball s (η / 4))
      (Metric.closedBall (F s) (64 / η * (M + 2))) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖F z - F s‖ = ‖(F z - F c) - (F s - F c)‖ := by ring_nf
      _ ≤ ‖F z - F c‖ + ‖F s - F c‖ := norm_sub_le _ _
      _ ≤ 32 / η * (M + 2) + 32 / η * (M + 2) :=
          add_le_add (hF_bd_r₁ z (hball_sub hz)) (hF_bd_r₁ s hs_mem_r₁)
      _ = 64 / η * (M + 2) := by ring
  have hderiv_le := Complex.norm_deriv_le_div_of_mapsTo_ball
    (hFd.mono (hball_sub.trans (Metric.ball_subset_ball hr₁_lt.le))) hmaps (by positivity)
  have hder_eq : deriv F s = logDeriv χ.LFunction s :=
    TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp Metric.isOpen_ball hFd hFexp
      (Metric.ball_subset_ball hr₁_lt.le hs_mem_r₁)
  rw [hder_eq] at hderiv_le
  have hM_le : M + 2 ≤ 5 * (Real.log (q : ℝ) + Real.log (H + 4)) := by dsimp [M]; linarith
  calc ‖logDeriv χ.LFunction s‖
      ≤ 64 / η * (M + 2) / (η / 4) := hderiv_le
    _ = (256 / η ^ 2) * (M + 2) := by field_simp [hη0.ne']; ring
    _ ≤ (256 / η ^ 2) * (5 * (Real.log (q : ℝ) + Real.log (H + 4))) := by gcongr
    _ = (1280 / η ^ 2) * (Real.log (q : ℝ) + Real.log (H + 4)) := by ring
    _ ≤ (1600 / η ^ 2) * (Real.log (q : ℝ) + Real.log (H + 4)) := by gcongr; norm_num

/-! ### 3. Smoothed von Mangoldt Mellin Contour Shift -/

/-- Universal smoothed von Mangoldt Mellin contour shift inside a zero-free box
`[1 - η, 1] × [-H, H]`: there exists an absolute constant `C_sm > 0` such that for every primitive
`χ mod q` (`q ≥ 2`), `η ∈ (0, 1 / 4]`, `H ≥ 8`, `X ≥ 2`, `σ ∈ [1, 2]` with
`HasNoZeroInBox χ (1 - η) H`,
`‖∑' n, χ(n) Λ(n) n^{-σ} e^{-n/X} + logDeriv χ.LFunction σ‖ ≤ C_sm * (1 / η^3) * ...`. -/
theorem exists_norm_tsum_vonMangoldt_smooth_add_logDeriv_le :
    ∃ C_sm : ℝ, 0 < C_sm ∧
      ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
        2 ≤ q → χ.IsPrimitive → ∀ {η H X σ : ℝ},
          0 < η → η ≤ 1 / 4 → 8 ≤ H → 2 ≤ X → 1 ≤ σ → σ ≤ 2 →
          HasNoZeroInBox χ (1 - η) H →
          ‖(∑' n : ℕ, χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) *
                (Real.exp (-(n : ℝ) / X) : ℂ)) +
              logDeriv χ.LFunction (σ : ℂ)‖ ≤
            C_sm * (1 / η ^ 3) * (Real.log (q : ℝ) + Real.log (H + 4)) *
              (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2)) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_exp_le
  refine ⟨40000 * CΓ, by positivity,
    fun {q} _ {χ} hq hprim {η H X σ} hη0 hη1 hH hX hσ1 hσ2 hZF ↦ ?_⟩
  set M_ld : ℝ := (1600 / η ^ 2) * (Real.log (q : ℝ) + Real.log (H + 4))
  set H₀ : ℝ := H - 2
  have hH₀ : 6 ≤ H₀ := by dsimp [H₀]; linarith
  have hX_pos : 0 < X := by linarith
  have hχne1 : χ ≠ 1 := fun h1 ↦ by
    have hc := (isPrimitive_def χ).mp hprim; rw [h1, conductor_one] at hc; omega
  set u₀ : ℝ := -(η / 2)
  have hu₀_lo : (-1 / 8 : ℝ) ≤ u₀ := by dsimp [u₀]; linarith
  have hu₀_neg : u₀ < 0 := by dsimp [u₀]; linarith
  set f : ℕ → ℂ := fun n ↦ χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ))
  have hterm_eq : ∀ (w : ℂ) (n : ℕ),
      LSeries.term f w n = LSeries.term (fun k ↦ χ k * (Λ k : ℂ)) (w + (σ : ℂ)) n := fun w n ↦ by
    rcases eq_or_ne n 0 with rfl | hn; · simp [LSeries.term]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term, hn, ↓reduceIte, f, Complex.cpow_add _ _ hn0, Complex.cpow_neg]
      field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)]
  have hL_sum : LSeriesSummable f (2 : ℂ) := by
    have h1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ
      (s := (2 : ℂ) + (σ : ℂ)) (by simp; linarith)
    exact h1.congr fun n ↦ by
      rw [hterm_eq]; rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn]
  have hhasSum := TauCeti.LSeries.hasSum_mellinInv_Gamma_mul_LSeries (f := f)
    (by simp [f]) (by norm_num : (0 : ℝ) < 2) hL_sum (inv_pos.mpr hX_pos)
  set G : ℂ → ℂ := fun w ↦ (X : ℂ) ^ w * Complex.Gamma w * (-logDeriv χ.LFunction (w + (σ : ℂ)))
  have hinv_cpow : ∀ z : ℂ, ((X⁻¹ : ℝ) : ℂ) ^ (-z) = (X : ℂ) ^ z := fun z ↦ by
    rw [ofReal_inv, inv_cpow_eq_ite]; split_ifs with h
    · exfalso; rw [Complex.arg_ofReal_of_nonneg hX_pos.le] at h; exact Real.pi_ne_zero h.symm
    · rw [Complex.cpow_neg, inv_inv]
  have hmel_eq : mellinInv 2 (fun w ↦ Complex.Gamma w * LSeries f w) X⁻¹ =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I) := by
    rw [mellinInv, Complex.real_smul, one_div, ofReal_inv]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hre : 1 < ((2 : ℂ) + (v : ℂ) * I + (σ : ℂ)).re := by simp; linarith
    have hLw : LSeries f ((2 : ℂ) + (v : ℂ) * I) =
        -logDeriv χ.LFunction ((2 : ℂ) + (v : ℂ) * I + (σ : ℂ)) := by
      have hfn_eq : (fun k : ℕ ↦ χ k * (Λ k : ℂ)) =
          (fun k : ℕ ↦ χ k) * (fun k : ℕ ↦ (Λ k : ℂ)) := by ext k; rfl
      rw [show LSeries f ((2 : ℂ) + (v : ℂ) * I) =
            LSeries (fun k ↦ χ k * (Λ k : ℂ)) ((2 : ℂ) + (v : ℂ) * I + (σ : ℂ)) from
            tsum_congr (hterm_eq _),
        hfn_eq, χ.logDeriv_LFunction_eq_neg_LSeries hre, neg_neg]
    simp only [smul_eq_mul, G]
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, hinv_cpow, hLw]; ring
  have hsum_eq : (∑' n : ℕ, χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) *
        (Real.exp (-(n : ℝ) / X) : ℂ)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I) := by
    have h1 : HasSum (fun n : ℕ ↦ χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) *
        (Real.exp (-(n : ℝ) / X) : ℂ))
        (mellinInv 2 (fun s ↦ Complex.Gamma s * LSeries f s) X⁻¹) :=
      hhasSum.congr_fun fun n ↦ by dsimp only [f]; rw [div_eq_mul_inv]
    rw [h1.tsum_eq, hmel_eq]
  have hM_ge2 : 2 ≤ M_ld := by
    have h1 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have h2 : 1 ≤ Real.log (H + 4) := by
      simpa using Real.log_le_log (Real.exp_pos 1)
        (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ H + 4)
    have h3 : (16 : ℝ) ≤ 1 / η ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have h4 : (25600 : ℝ) ≤ 1600 / η ^ 2 := by
      rw [show (1600 : ℝ) / η ^ 2 = 1600 * (1 / η ^ 2) by ring]; linarith
    dsimp [M_ld]; nlinarith
  have hld_box : ∀ w : ℂ, u₀ ≤ w.re → w.re ≤ 2 → |w.im| ≤ H₀ →
      ‖logDeriv χ.LFunction (w + (σ : ℂ))‖ ≤ M_ld := fun w hlo hhi him ↦ by
    have hre_lo : 1 - η / 2 ≤ (w + (σ : ℂ)).re := by simp [u₀] at hlo ⊢; linarith
    have him_le : |(w + (σ : ℂ)).im| ≤ H - 2 := by simpa [H₀] using him
    by_cases hre2 : (w + (σ : ℂ)).re ≤ 2
    · exact norm_logDeriv_LFunction_le_of_hasNoZeroInBox hq hχne1 hη0 hη1 (by linarith) hZF
        hre_lo hre2 him_le
    · push Not at hre2
      exact (norm_logDeriv_LFunction_le_two_of_two_lt_re χ hre2).trans hM_ge2
  set z_bl : ℂ := (u₀ : ℂ) + ((-H₀ : ℝ) : ℂ) * I
  set w_tr : ℂ := (2 : ℂ) + (H₀ : ℂ) * I
  set U : Set ℂ := {w : ℂ | -(3 * η / 4) < w.re ∧ w.re < 3 ∧ |w.im| < H - 1}
  set S_sing : Finset ℂ := {0}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun w hw ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, show z_bl.re = u₀ by simp [z_bl],
      show w_tr.re = 2 by simp [w_tr], show z_bl.im = -H₀ by simp [z_bl],
      show w_tr.im = H₀ by simp [w_tr], Set.uIcc_of_le (by linarith),
      Set.uIcc_of_le (by linarith)] at hw
    refine ⟨by dsimp [u₀] at hw ⊢; linarith [hw.1.1], by linarith [hw.1.2], ?_⟩
    rw [abs_lt]; dsimp [H₀] at hw; constructor <;> linarith [hw.2.1, hw.2.2]
  have hL_ne_U : ∀ w ∈ U, χ.LFunction (w + (σ : ℂ)) ≠ 0 := fun w hw ↦ by
    by_cases h1 : 1 ≤ (w + (σ : ℂ)).re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχne1) h1
    · exact (hasNoZeroInBox_iff χ (1 - η) H).mp hZF (w + (σ : ℂ)) (by simp; linarith [hw.1])
        (by linarith) (by simp; linarith [hw.2.2])
  have hld_an_U : ∀ w ∈ U, AnalyticAt ℂ (fun z : ℂ ↦ -logDeriv χ.LFunction (z + (σ : ℂ))) w := by
    intro w hw
    have hL_an : AnalyticAt ℂ (fun z : ℂ ↦ χ.LFunction (z + (σ : ℂ))) w :=
      ((DirichletCharacter.differentiable_LFunction hχne1).comp
        (differentiable_id.add_const (σ : ℂ))).analyticAt w
    have hD_eq : (fun z : ℂ ↦ -logDeriv χ.LFunction (z + (σ : ℂ))) =
        fun z ↦ -(deriv (fun t ↦ χ.LFunction (t + (σ : ℂ))) z / χ.LFunction (z + (σ : ℂ))) := by
      ext z; rw [logDeriv_apply, deriv_comp_add_const]
    rw [hD_eq]
    exact (hL_an.deriv.div hL_an (hL_ne_U w hw)).neg
  have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ (X : ℂ) ^ z) :=
    Differentiable.const_cpow differentiable_id (Or.inl (ofReal_ne_zero.mpr hX_pos.ne'))
  have hG_diff : DifferentiableOn ℂ G (U \ (S_sing : Set ℂ)) := fun w ⟨hwU, hwS⟩ ↦ by
    have hw0 : w ≠ 0 := fun h ↦ hwS (Finset.mem_coe.mpr (by simp [S_sing, h]))
    have hΓd : DifferentiableAt ℂ Complex.Gamma w :=
      Complex.differentiableAt_Gamma w fun m hm ↦ by
        have hre : w.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
        rcases m with _ | m; · exact hw0 (by simpa using hm)
        · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          linarith [hwU.1]
    exact (((hpow_diff w).mul hΓd).mul (hld_an_U w hwU).differentiableAt).differentiableWithinAt
  have h0_mem_U : (0 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num, by simp; linarith⟩
  have hGamma1_an0 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 1)) 0 :=
    (Complex.analyticAt_iff_eventually_differentiableAt.mpr (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (0 : ℝ) < ((0 : ℂ) + 1).re)] with z hz
      exact Complex.differentiableAt_Gamma z fun m hm ↦ by
        have := congrArg Complex.re hm; simp at this
        linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])).comp
      (f := fun w : ℂ ↦ w + 1) (analyticAt_id.add analyticAt_const)
  have hnum_an0 : AnalyticAt ℂ (fun w : ℂ ↦ (X : ℂ) ^ w * Complex.Gamma (w + 1) *
      (-logDeriv χ.LFunction (w + (σ : ℂ)))) 0 :=
    ((hpow_diff.analyticAt 0).mul hGamma1_an0).mul (hld_an_U 0 h0_mem_U)
  have hmero0 : MeromorphicAt G 0 := by
    have heq : G =ᶠ[𝓝[≠] 0] fun w ↦ (w - 0)⁻¹ * ((X : ℂ) ^ w * Complex.Gamma (w + 1) *
        (-logDeriv χ.LFunction (w + (σ : ℂ)))) := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      dsimp only [G]; rw [sub_zero, Complex.Gamma_add_one w hw]; field_simp [hw]
    exact ((analyticAt_id.sub analyticAt_const).meromorphicAt.inv.mul
      hnum_an0.meromorphicAt).congr heq.symm
  have hres0 : TauCeti.Contour.residue G 0 = -logDeriv χ.LFunction (σ : ℂ) := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero0 ?_
    have hlim : Tendsto (fun w : ℂ ↦ (X : ℂ) ^ w * Complex.Gamma (w + 1) *
        (-logDeriv χ.LFunction (w + (σ : ℂ)))) (𝓝[≠] 0) (𝓝 (-logDeriv χ.LFunction (σ : ℂ))) := by
      simpa [Complex.Gamma_one] using
        hnum_an0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact hlim.congr' (by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      dsimp only [G]; rw [sub_zero, Complex.Gamma_add_one w hw]; ring)
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_sing : Set ℂ) := by
    intro s hs hmem
    have hs0 : s = 0 := by simpa [S_sing] using hmem
    rw [hs0, Complex.frontier_rectangle z_bl w_tr, show z_bl.re = u₀ by simp [z_bl],
      show w_tr.re = 2 by simp [w_tr], show z_bl.im = -H₀ by simp [z_bl],
      show w_tr.im = H₀ by simp [w_tr], Set.uIcc_of_le (by linarith),
      Set.uIcc_of_le (by linarith)] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc, Complex.zero_re, Complex.zero_im] at hs
    rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hG_diff
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp) (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  have hrect_int := Complex.integral_rectBoundary (hG_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  have hwind0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one
      (by
        rw [Complex.mem_reProdIm]
        exact ⟨⟨by simp [z_bl]; linarith, by simp [w_tr]⟩,
          ⟨by simp [z_bl]; linarith, by simp [w_tr]; linarith⟩⟩)
  rw [show z_bl.re = u₀ by simp [z_bl], show w_tr.re = 2 by simp [w_tr],
    show z_bl.im = -H₀ by simp [z_bl], show w_tr.im = H₀ by simp [w_tr],
    show (∫ y in (-H₀)..H₀, G (((2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ v in (-H₀)..H₀, G ((2 : ℂ) + (v : ℂ) * I) by simp only [ofReal_ofNat]] at hrect_int
  rw [hrect_int, show ∑ s ∈ S_sing,
    TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s •
      TauCeti.Contour.residue G s = -logDeriv χ.LFunction (σ : ℂ) by
      simp [S_sing, hwind0, hres0], smul_eq_mul (a := 2 * (π : ℂ) * I)] at hres_thm
  have hrect_id : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-H₀)..H₀, G ((2 : ℂ) + (v : ℂ) * I)) +
      logDeriv χ.LFunction (σ : ℂ) =
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-H₀)..H₀, G ((u₀ : ℂ) + (v : ℂ) * I)) +
      (2 * (π : ℂ) * I)⁻¹ * ((∫ u in u₀..2, G ((u : ℂ) + (H₀ : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-H₀ : ℝ) : ℂ) * I))) := by
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hres_thm
    have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    rw [inv_mul_cancel_left₀ h2piI] at hmul
    apply eq_of_sub_eq_zero
    have hrew : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-H₀)..H₀, G ((2 : ℂ) + (v : ℂ) * I)) +
        logDeriv χ.LFunction (σ : ℂ) -
        (((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-H₀)..H₀, G ((u₀ : ℂ) + (v : ℂ) * I)) +
          (2 * (π : ℂ) * I)⁻¹ * ((∫ u in u₀..2, G ((u : ℂ) + (H₀ : ℂ) * I)) -
            (∫ u in u₀..2, G ((u : ℂ) + ((-H₀ : ℝ) : ℂ) * I)))) =
        (2 * (π : ℂ) * I)⁻¹ *
          ((((∫ x in u₀..2, G ((x : ℂ) + ((-H₀ : ℝ) : ℂ) * I)) -
              (∫ x in u₀..2, G ((x : ℂ) + (H₀ : ℂ) * I))) +
            I • (∫ v in (-H₀)..H₀, G ((2 : ℂ) + (v : ℂ) * I))) -
            I • (∫ y in (-H₀)..H₀, G ((u₀ : ℂ) + (y : ℂ) * I))) +
          logDeriv χ.LFunction (σ : ℂ) := by
      simp only [smul_eq_mul, ofReal_mul, ofReal_ofNat]
      field_simp [ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]; ring_nf
    rw [hrew, hmul]; ring
  have hG_right_pt : ∀ v : ℝ,
      ‖G ((2 : ℂ) + (v : ℂ) * I)‖ ≤ X ^ (2 : ℝ) * CΓ * 2 * Real.exp (-|v|) := fun v ↦ by
    set w : ℂ := (2 : ℂ) + (v : ℂ) * I
    have hre : w.re = 2 := by simp [w]
    have him : w.im = v := by simp [w]
    have hnorm : (1 / 12 : ℝ) ≤ ‖w‖ :=
      (by norm_num : (1 / 12 : ℝ) ≤ 2).trans (hre ▸ Complex.re_le_norm w)
    have hGw : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-|v|) := by
      simpa [him] using hΓ w (by linarith) (by linarith) hnorm
    have hld2 : ‖-logDeriv χ.LFunction (w + (σ : ℂ))‖ ≤ 2 := by
      rw [norm_neg]
      exact norm_logDeriv_LFunction_le_two_of_two_lt_re χ (by simp [w]; linarith)
    dsimp only [G]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos w, hre]
    calc X ^ (2 : ℝ) * ‖Complex.Gamma w‖ * ‖-logDeriv χ.LFunction (w + (σ : ℂ))‖
        ≤ X ^ (2 : ℝ) * (CΓ * Real.exp (-|v|)) * 2 := by gcongr
      _ = X ^ (2 : ℝ) * CΓ * 2 * Real.exp (-|v|) := by ring
  have hexp_abs_int : Integrable (fun v : ℝ ↦ Real.exp (-|v|)) volume :=
    (RiemannZeta.integrable_exp_neg_abs_mul zero_lt_one).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hInt_right : Integrable (fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I)) volume := by
    let line : ℝ → ℂ := fun v ↦ (2 : ℂ) + (v : ℂ) * I
    have hcont : Continuous fun v : ℝ ↦ G (line v) := continuous_iff_continuousAt.mpr fun v ↦ by
      have hline : Continuous line :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hre_gt1 : 1 < (line v + (σ : ℂ)).re := by simp [line]; linarith
      have hG_at : DifferentiableAt ℂ G (line v) := by
        have hΓd : DifferentiableAt ℂ Complex.Gamma (line v) :=
          Complex.differentiableAt_Gamma _ fun m hm ↦ by
            have := congrArg Complex.re hm; simp [line] at this
            linarith [Nat.cast_nonneg (α := ℝ) m]
        have hLd : DifferentiableAt ℂ (fun z ↦ -logDeriv χ.LFunction (z + (σ : ℂ))) (line v) := by
          have hL_an : AnalyticAt ℂ (fun z : ℂ ↦ χ.LFunction (z + (σ : ℂ))) (line v) :=
            ((DirichletCharacter.differentiable_LFunction hχne1).comp
              (differentiable_id.add_const (σ : ℂ))).analyticAt _
          have hne : χ.LFunction (line v + (σ : ℂ)) ≠ 0 :=
            DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχne1) hre_gt1.le
          have hD_eq : (fun z : ℂ ↦ -logDeriv χ.LFunction (z + (σ : ℂ))) =
              fun z ↦ -(deriv (fun t ↦ χ.LFunction (t + (σ : ℂ))) z /
                χ.LFunction (z + (σ : ℂ))) := by
            ext z; rw [logDeriv_apply, deriv_comp_add_const]
          rw [hD_eq]; exact (hL_an.deriv.div hL_an hne).neg.differentiableAt
        exact ((hpow_diff (line v)).mul hΓd).mul hLd
      exact ContinuousAt.comp hG_at.continuousAt (hline.continuousAt (x := v))
    exact (hexp_abs_int.const_mul (X ^ (2 : ℝ) * CΓ * 2)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall hG_right_pt)
  have htail_right : ‖(∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) -
      (∫ v in (-H₀)..H₀, G ((2 : ℂ) + (v : ℂ) * I))‖ ≤
      4 * X ^ (2 : ℝ) * CΓ * Real.exp (-H₀) := by
    have hsplit : (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) -
        (∫ v in (-H₀)..H₀, G ((2 : ℂ) + (v : ℂ) * I)) =
        ∫ v in (Set.Ioc (-H₀) H₀)ᶜ, G ((2 : ℂ) + (v : ℂ) * I) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have h1 := integral_add_compl (s := Set.Ioc (-H₀) H₀) measurableSet_Ioc hInt_right
      exact sub_eq_of_eq_add' h1.symm
    rw [hsplit]
    have hdom_int : IntegrableOn (fun v : ℝ ↦ X ^ (2 : ℝ) * CΓ * 2 * Real.exp (-|v|))
        (Set.Ioc (-H₀) H₀)ᶜ volume :=
      (hexp_abs_int.const_mul _).integrableOn
    have hle1 : ‖∫ v in (Set.Ioc (-H₀) H₀)ᶜ, G ((2 : ℂ) + (v : ℂ) * I)‖ ≤
        X ^ (2 : ℝ) * CΓ * 2 * ∫ v in (Set.Ioc (-H₀) H₀)ᶜ, Real.exp (-|v|) := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact setIntegral_mono_on hInt_right.norm.integrableOn hdom_int measurableSet_Ioc.compl
        fun v _ ↦ hG_right_pt v
    have hcompl_eq : (Set.Ioc (-H₀) H₀)ᶜ = Set.Iic (-H₀) ∪ Set.Ioi H₀ := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iic, Set.mem_Ioi]
      constructor
      · intro h; by_cases h1 : v ≤ -H₀
        · exact Or.inl h1
        · exact Or.inr (lt_of_not_ge fun h2 ↦ h ⟨lt_of_not_ge h1, h2⟩)
      · rintro (h1 | h2) ⟨h3, h4⟩ <;> linarith
    have htail_exp : ∫ v in (Set.Ioc (-H₀) H₀)ᶜ, Real.exp (-|v|) ≤ 2 * Real.exp (-H₀) := by
      rw [hcompl_eq, setIntegral_union (Set.disjoint_iff.mpr fun v ⟨h1, h2⟩ ↦ by
            simp only [Set.mem_Iic, Set.mem_Ioi] at h1 h2; linarith)
          measurableSet_Ioi hexp_abs_int.integrableOn hexp_abs_int.integrableOn]
      have hpos_int : ∫ v in Set.Ioi H₀, Real.exp (-|v|) = Real.exp (-H₀) := by
        have heq : Set.EqOn (fun v : ℝ ↦ Real.exp (-|v|)) (fun v : ℝ ↦ Real.exp (-v))
            (Set.Ioi H₀) := fun v hv ↦ by
          dsimp only; rw [abs_of_pos (lt_trans (by linarith : (0 : ℝ) < H₀) hv)]
        rw [setIntegral_congr_fun measurableSet_Ioi heq]
        simpa using integral_exp_neg_Ioi H₀
      have hneg_int : ∫ v in Set.Iic (-H₀), Real.exp (-|v|) = Real.exp (-H₀) := by
        have heq : Set.EqOn (fun v : ℝ ↦ Real.exp (-|v|)) (fun v : ℝ ↦ Real.exp v)
            (Set.Iic (-H₀)) := fun v hv ↦ by
          dsimp only; rw [abs_of_neg (lt_of_le_of_lt hv (by linarith : -H₀ < 0)), neg_neg]
        rw [setIntegral_congr_fun measurableSet_Iic heq]
        have hcomp := integral_comp_neg_Iic (f := fun v : ℝ ↦ Real.exp (-v)) (-H₀)
        simp only [neg_neg] at hcomp
        rw [hcomp]
        simpa using integral_exp_neg_Ioi H₀
      linarith
    calc ‖∫ v in (Set.Ioc (-H₀) H₀)ᶜ, G ((2 : ℂ) + (v : ℂ) * I)‖
        ≤ X ^ (2 : ℝ) * CΓ * 2 * (2 * Real.exp (-H₀)) := hle1.trans (by gcongr)
      _ = 4 * X ^ (2 : ℝ) * CΓ * Real.exp (-H₀) := by ring
  have hleft_bd : ‖∫ v in (-H₀)..H₀, G ((u₀ : ℂ) + (v : ℂ) * I)‖ ≤
      24 * CΓ * (1 / η) * M_ld * X ^ (-(η / 2)) := by
    have hpt : ∀ v ∈ Set.Icc (-H₀) H₀,
        ‖G ((u₀ : ℂ) + (v : ℂ) * I)‖ ≤
          (12 / η) * CΓ * M_ld * X ^ (-(η / 2)) * Real.exp (-|v|) := by
      intro v hv
      set w : ℂ := (u₀ : ℂ) + (v : ℂ) * I
      have hw_re : w.re = -(η / 2) := by simp [w, u₀]
      have hw_im : w.im = v := by simp [w]
      have hldw : ‖-logDeriv χ.LFunction (w + (σ : ℂ))‖ ≤ M_ld := by
        rw [norm_neg]; exact hld_box w (by simp [w]) (by simp [w]; linarith)
          (by simpa [hw_im, abs_le] using hv)
      have hGw : ‖Complex.Gamma w‖ ≤ (12 / η) * CΓ * Real.exp (-|v|) := by
        by_cases hn12 : (1 / 12 : ℝ) ≤ ‖w‖
        · have h1 := hΓ w (by rw [hw_re]; linarith) (by rw [hw_re]; linarith) hn12
          rw [hw_im] at h1
          have h12 : (1 : ℝ) ≤ 12 / η := by rw [one_le_div hη0]; linarith
          calc ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-|v|) := h1
            _ ≤ (12 / η) * (CΓ * Real.exp (-|v|)) :=
                le_mul_of_one_le_left (by positivity) h12
            _ = (12 / η) * CΓ * Real.exp (-|v|) := by ring
        · push Not at hn12
          have hw0 : w ≠ 0 := fun h ↦ by
            have := congrArg Complex.re h; simp [w, u₀] at this; linarith
          have hnorm_ge : η / 2 ≤ ‖w‖ := by
            have h1 := Complex.abs_re_le_norm w
            rw [hw_re, abs_neg, abs_of_pos (by positivity)] at h1; exact h1
          have hw1_norm : (1 / 12 : ℝ) ≤ ‖w + 1‖ := by
            have h1 := Complex.re_le_norm (w + 1)
            have h2 : (w + 1).re = 1 - η / 2 := by simp [w, u₀]; ring
            linarith
          have hG1 := hΓ (w + 1) (by simp [hw_re]; linarith) (by simp [hw_re]; linarith) hw1_norm
          rw [show (w + 1).im = v by simp [hw_im]] at hG1
          rw [show Complex.Gamma w = Complex.Gamma (w + 1) / w by
            rw [Complex.Gamma_add_one w hw0, mul_div_cancel_left₀ _ hw0], norm_div]
          calc ‖Complex.Gamma (w + 1)‖ / ‖w‖
              ≤ (CΓ * Real.exp (-|v|)) / (η / 2) :=
                div_le_div₀ (by positivity) hG1 (by positivity) hnorm_ge
            _ = (2 / η) * CΓ * Real.exp (-|v|) := by ring
            _ ≤ (12 / η) * CΓ * Real.exp (-|v|) := by gcongr; norm_num
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos w, hw_re]
      calc X ^ (-(η / 2)) * ‖Complex.Gamma w‖ * ‖-logDeriv χ.LFunction (w + (σ : ℂ))‖
          ≤ X ^ (-(η / 2)) * ((12 / η) * CΓ * Real.exp (-|v|)) * M_ld := by gcongr
        _ = (12 / η) * CΓ * M_ld * X ^ (-(η / 2)) * Real.exp (-|v|) := by ring
    have hint_bd : ∫ v in (-H₀)..H₀, Real.exp (-|v|) ≤ 2 := by
      have htot : ∫ v : ℝ, Real.exp (-|v|) = 2 := by
        have hsp := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hexp_abs_int
        have hpos : ∫ v in (Set.Iic (0 : ℝ))ᶜ, Real.exp (-|v|) = 1 := by
          rw [show (Set.Iic (0 : ℝ))ᶜ = Set.Ioi (0 : ℝ) by ext x; simp]
          have heq : Set.EqOn (fun v : ℝ ↦ Real.exp (-|v|)) (fun v : ℝ ↦ Real.exp (-v))
              (Set.Ioi 0) := fun v hv ↦ by dsimp only; rw [abs_of_pos hv]
          rw [setIntegral_congr_fun measurableSet_Ioi heq]
          simpa using integral_exp_neg_Ioi (0 : ℝ)
        have hneg : ∫ v in Set.Iic (0 : ℝ), Real.exp (-|v|) = 1 := by
          have heq : Set.EqOn (fun v : ℝ ↦ Real.exp (-|v|)) (fun v : ℝ ↦ Real.exp v)
              (Set.Iic 0) := fun v hv ↦ by dsimp only; rw [abs_of_nonpos hv, neg_neg]
          rw [setIntegral_congr_fun measurableSet_Iic heq]
          have hcomp := integral_comp_neg_Iic (f := fun v : ℝ ↦ Real.exp (-v)) (0 : ℝ)
          simp only [neg_neg, neg_zero] at hcomp
          rw [hcomp]
          simpa using integral_exp_neg_Ioi (0 : ℝ)
        linarith
      rw [intervalIntegral.integral_of_le (by linarith)]
      calc ∫ v in Set.Ioc (-H₀) H₀, Real.exp (-|v|)
          ≤ ∫ v : ℝ, Real.exp (-|v|) :=
            setIntegral_le_integral hexp_abs_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        _ = 2 := htot
    have hnorm_le : ‖∫ v in (-H₀)..H₀, G ((u₀ : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v in (-H₀)..H₀, ((12 / η) * CΓ * M_ld * X ^ (-(η / 2)) * Real.exp (-|v|)) := by
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ hpt
      · have hcont_left : ContinuousOn (fun v : ℝ ↦ ‖G ((u₀ : ℂ) + (v : ℂ) * I)‖)
            (Set.Icc (-H₀) H₀) := (hG_diff.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun v hv ↦ by
            have hmem : (u₀ : ℂ) + (v : ℂ) * I ∈ Complex.Rectangle z_bl w_tr := by
              rw [Complex.Rectangle, Complex.mem_reProdIm, show z_bl.re = u₀ by simp [z_bl],
                show w_tr.re = 2 by simp [w_tr], show z_bl.im = -H₀ by simp [z_bl],
                show w_tr.im = H₀ by simp [w_tr], Set.uIcc_of_le (by linarith),
                Set.uIcc_of_le (by linarith)]
              exact ⟨⟨by simp, by simp; linarith⟩, by simpa using hv⟩
            refine ⟨hRect_sub hmem, fun hS ↦ ?_⟩
            have h0 : (u₀ : ℂ) + (v : ℂ) * I = 0 := by simpa [S_sing] using hS
            have := congrArg Complex.re h0; simp [u₀] at this; linarith).norm
        exact hcont_left.intervalIntegrable_of_Icc (by linarith)
      · exact (hexp_abs_int.const_mul _).intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hnorm_le
    calc ‖∫ v in (-H₀)..H₀, G ((u₀ : ℂ) + (v : ℂ) * I)‖
        ≤ (12 / η) * CΓ * M_ld * X ^ (-(η / 2)) * 2 :=
          hnorm_le.trans (mul_le_mul_of_nonneg_left hint_bd (by positivity))
      _ = 24 * CΓ * (1 / η) * M_ld * X ^ (-(η / 2)) := by ring
  have hhor_bd : ∀ sgn : ℝ, |sgn| = 1 →
      ‖∫ u in u₀..2, G ((u : ℂ) + ((sgn * H₀ : ℝ) : ℂ) * I)‖ ≤
        3 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) := fun sgn hsgn ↦ by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
      X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀)) fun u hu ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hu
      set w : ℂ := (u : ℂ) + ((sgn * H₀ : ℝ) : ℂ) * I
      have hw_re : w.re = u := by simp [w]
      have hw_im : |w.im| = H₀ := by
        simp [w, abs_mul, hsgn, abs_of_pos (by linarith : 0 < H₀)]
      have hnorm : (1 / 12 : ℝ) ≤ ‖w‖ := by
        have := Complex.abs_im_le_norm w; rw [hw_im] at this; linarith
      have hGw : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-H₀) := by
        simpa [hw_im] using hΓ w (by rw [hw_re]; linarith [hu.1]) (by rw [hw_re]; exact hu.2) hnorm
      have hldw : ‖-logDeriv χ.LFunction (w + (σ : ℂ))‖ ≤ M_ld := by
        rw [norm_neg]; exact hld_box w (by rw [hw_re]; exact hu.1.le) (by rw [hw_re]; exact hu.2)
          (by rw [hw_im])
      have hXu : X ^ u ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hu.2
      dsimp only [G]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX_pos w, hw_re]
      calc X ^ u * ‖Complex.Gamma w‖ * ‖-logDeriv χ.LFunction (w + (σ : ℂ))‖
          ≤ X ^ (2 : ℝ) * (CΓ * Real.exp (-H₀)) * M_ld := by gcongr
        _ = X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) := by ring
    · rw [abs_of_nonneg (by linarith : 0 ≤ 2 - u₀)]
      have hlen : 2 - u₀ ≤ 3 := by dsimp [u₀]; linarith
      calc X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) * (2 - u₀)
          ≤ X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) * 3 := by gcongr
        _ = 3 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) := by ring
  have hpi_le : ‖((2 * π : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hpiI_le : ‖(2 * (π : ℂ) * I)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg Real.pi_pos.le]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hexp_le : Real.exp (-H₀) ≤ Real.exp (-H₀ / 2) := Real.exp_le_exp.mpr (by linarith)
  have hdecomp : (∑' n : ℕ, χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(σ : ℂ)) *
        (Real.exp (-(n : ℝ) / X) : ℂ)) + logDeriv χ.LFunction (σ : ℂ) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) -
        (∫ v in (-H₀)..H₀, G ((2 : ℂ) + (v : ℂ) * I))) +
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-H₀)..H₀, G ((u₀ : ℂ) + (v : ℂ) * I)) +
      (2 * (π : ℂ) * I)⁻¹ * ((∫ u in u₀..2, G ((u : ℂ) + (H₀ : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-H₀ : ℝ) : ℂ) * I))) := by
    rw [hsum_eq, add_assoc, ← hrect_id]; ring
  have hhor1 := hhor_bd 1 (by norm_num); simp only [one_mul] at hhor1
  have hhor2 := hhor_bd (-1) (by norm_num); simp only [neg_one_mul] at hhor2
  have hη_inv_ge : 4 ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
  rw [hdecomp]
  calc ‖_ + _ + _‖
      ≤ ‖((2 * π : ℝ) : ℂ)⁻¹ * ((∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) -
          (∫ v in (-H₀)..H₀, G ((2 : ℂ) + (v : ℂ) * I)))‖ +
        ‖((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-H₀)..H₀, G ((u₀ : ℂ) + (v : ℂ) * I))‖ +
        ‖(2 * (π : ℂ) * I)⁻¹ * ((∫ u in u₀..2, G ((u : ℂ) + (H₀ : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-H₀ : ℝ) : ℂ) * I)))‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 1 * (4 * X ^ (2 : ℝ) * CΓ * Real.exp (-H₀)) +
        1 * (24 * CΓ * (1 / η) * M_ld * X ^ (-(η / 2))) +
        1 * (3 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) +
          3 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀)) := by
        rw [norm_mul, norm_mul, norm_mul]
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hhor1 hhor2)
    _ ≤ 24 * CΓ * (1 / η) * M_ld * (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-H₀ / 2)) := by
        have hM_ge1 : 1 ≤ M_ld := by linarith
        have h1 : 4 * X ^ (2 : ℝ) * CΓ * Real.exp (-H₀) +
            (3 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) +
              3 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀)) ≤
            10 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀ / 2) := by
          have h4 : 4 * X ^ (2 : ℝ) * CΓ * Real.exp (-H₀) ≤
              4 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) := by
            calc 4 * X ^ (2 : ℝ) * CΓ * Real.exp (-H₀)
                = (4 * X ^ (2 : ℝ) * CΓ * Real.exp (-H₀)) * 1 := (mul_one _).symm
              _ ≤ (4 * X ^ (2 : ℝ) * CΓ * Real.exp (-H₀)) * M_ld := by gcongr
              _ = 4 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) := by ring
          calc 4 * X ^ (2 : ℝ) * CΓ * Real.exp (-H₀) +
                (3 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) +
                  3 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀))
              ≤ 10 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀) := by linarith
            _ ≤ 10 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀ / 2) := by gcongr
        have h2 : 10 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀ / 2) ≤
            24 * CΓ * (1 / η) * M_ld * (X ^ (2 : ℝ) * Real.exp (-H₀ / 2)) := by
          have : (10 : ℝ) ≤ 24 * (1 / η) := by linarith
          calc 10 * X ^ (2 : ℝ) * CΓ * M_ld * Real.exp (-H₀ / 2)
              = 10 * (CΓ * M_ld * (X ^ (2 : ℝ) * Real.exp (-H₀ / 2))) := by ring
            _ ≤ (24 * (1 / η)) * (CΓ * M_ld * (X ^ (2 : ℝ) * Real.exp (-H₀ / 2))) := by gcongr
            _ = 24 * CΓ * (1 / η) * M_ld * (X ^ (2 : ℝ) * Real.exp (-H₀ / 2)) := by ring
        linarith
    _ = 38400 * CΓ * (1 / η ^ 3) * (Real.log (q : ℝ) + Real.log (H + 4)) *
          (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2)) := by
        dsimp only [M_ld, H₀]; rw [neg_sub]; ring
    _ ≤ 40000 * CΓ * (1 / η ^ 3) * (Real.log (q : ℝ) + Real.log (H + 4)) *
          (X ^ (-(η / 2)) + X ^ (2 : ℝ) * Real.exp (-(H - 2) / 2)) := by
        have hlog_nn : 0 ≤ Real.log (q : ℝ) + Real.log (H + 4) := by
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
          linarith [Real.log_nonneg hq1, Real.log_nonneg (by linarith : (1 : ℝ) ≤ H + 4)]
        gcongr; norm_num

end DirichletCharacter
