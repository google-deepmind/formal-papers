/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.DiscriminantTower
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.QuadraticIdealSum
import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.PartialSum
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.SumCoeff
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Stark's Effective Quadratic Zero Lower Bound

This file establishes Stark's 1974 effective lower bound on real zeros of Dedekind zeta
functions of quadratic number fields (Lemma 10 of Stark 1974), re-exporting the discriminant
tower bounds from `DiscriminantTower.lean`:

* `TauCeti.LFunctions.stark_quadratic_lower_bound`: there exists an explicit absolute constant
  `c_quad > 0` such that every real zero `β₁ ∈ (0, 1)` of `dedekindZetaC E` for a quadratic
  field `E` satisfies `c_quad / √|d_E| ≤ 1 - β₁`.
-/

public section

open scoped NumberField nonZeroDivisors

namespace TauCeti.LFunctions

/-! ### 1. Quadratic Hyperbola Estimate, Cutoff Integral, and Zeta Lower Bound -/

section QuadraticCutoffIntegral

/-- Partial-summation tail bound for `L(1, ψ)` via
`DirichletCharacter.LFunction_eq_mul_integral`. -/
private theorem abs_residue_sub_sum_char_div_le {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) {Y : ℕ} (hY : 1 ≤ Y) :
    |NumberField.dedekindZeta_residue E -
      ∑ d ∈ Finset.Icc 1 Y,
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr E)
          (@NumberField.QuadraticField.isFundamentalDiscr_discr E _ _ ⟨hdeg⟩) d : ℤ) : ℝ) /
          (d : ℝ)| ≤
      2 * ((NumberField.discr E).natAbs : ℝ) / (Y : ℝ) := by
  set D : ℕ := (NumberField.discr E).natAbs
  let _ : NeZero D := ⟨(Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)).ne'⟩
  let ψ := TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr E)
    (@NumberField.QuadraticField.isFundamentalDiscr_discr E _ _ ⟨hdeg⟩)
  let χ : DirichletCharacter ℂ D := ψ.ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 :=
    TauCeti.Multiquadratic.ringHomComp_fundamentalDiscriminantChar_discr_ne_one hdeg
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, ((ψ k : ℤ) : ℝ)
  have hS_bound (n : ℕ) : |S n| ≤ (D : ℝ) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real,
      show ((S n : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 n, χ k by simp [S, χ]]
    exact DirichletCharacter.norm_sum_Icc_le_level χ hχ n
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-((1 : ℂ) + 1)))
      (fun t : ℝ ↦ ((S ⌊t⌋₊ * t ^ (-(2 : ℝ)) : ℝ) : ℂ)) (Set.Ioi 1) := fun t ht ↦ by
    dsimp only
    rw [show (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ k) = ((S ⌊t⌋₊ : ℝ) : ℂ) by simp [S, χ],
      show -((1 : ℂ) + 1) = ((-(2 : ℝ) : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (zero_le_one.trans (Set.mem_Ioi.mp ht).le), Complex.ofReal_mul]
  have hL_int : NumberField.dedekindZeta_residue E =
      ∫ t in Set.Ioi (1 : ℝ), S ⌊t⌋₊ * t ^ (-(2 : ℝ)) := by
    have hL := (TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one hdeg).trans
      (DirichletCharacter.LFunction_eq_mul_integral χ hχ (by norm_num : 0 < (1 : ℂ).re))
    rw [one_mul, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_complex_ofReal] at hL
    exact Complex.ofReal_injective hL
  have hχ_O : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, χ k) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨(D : ℝ), Filter.Eventually.of_forall fun n ↦ by
      simpa using DirichletCharacter.norm_sum_Icc_le_level χ hχ n⟩
  have hint_all : MeasureTheory.IntegrableOn (fun t : ℝ ↦ S ⌊t⌋₊ * t ^ (-(2 : ℝ))) (Set.Ioi 1) :=
    ((TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO (fun n ↦ χ n) (r := 0)
      hχ_O (by norm_num : (0 : ℝ) < (1 : ℂ).re)).congr_fun hcongr measurableSet_Ioi).re
  have hhead : ∀ m : ℕ, 1 ≤ m →
      ∫ t in Set.Ioc (1 : ℝ) (m : ℝ), S ⌊t⌋₊ * t ^ (-(2 : ℝ)) =
        (∑ d ∈ Finset.Icc 1 m, ((ψ d : ℤ) : ℝ) / (d : ℝ)) - S m / (m : ℝ) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp [S]
    | succ k hk ih =>
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by linarith
      rw [← Set.Ioc_union_Ioc_eq_Ioc hk1 hk_le,
        MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_all.mono_set Set.Ioc_subset_Ioi_self)
          (hint_all.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hk1))), ih]
      have hstep_int : ∫ t in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), S ⌊t⌋₊ * t ^ (-(2 : ℝ)) =
          S k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
        rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
            have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (by linarith [ht.1])).mpr
              ⟨ht.1.le, by push_cast at ht; exact ht.2⟩
            rw [hfl]),
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hk_le,
          intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, by
            rw [Set.uIcc_of_le hk_le]; rintro ⟨h0, _⟩; linarith⟩),
          show -(2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one]
        ring
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hstep_int, hIcc, Finset.sum_insert (by simp)]
      have hSk1 : S (k + 1) = S k + ((ψ ↑(k + 1) : ℤ) : ℝ) := by
        dsimp only [S]; rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Finset.Icc 1 k), add_comm]
      rw [hSk1]; field_simp [hkpos.ne', hk1pos.ne']; ring
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  rw [hL_int, ← Set.Ioc_union_Ioi_eq_Ioi hY1, MeasureTheory.setIntegral_union
    Set.Ioc_disjoint_Ioi_same measurableSet_Ioi (hint_all.mono_set Set.Ioc_subset_Ioi_self)
    (hint_all.mono_set (Set.Ioi_subset_Ioi hY1)), hhead Y hY]
  have htail_le : |∫ t in Set.Ioi (Y : ℝ), S ⌊t⌋₊ * t ^ (-(2 : ℝ))| ≤ (D : ℝ) / (Y : ℝ) := by
    have hdom : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (D : ℝ) * t ^ (-(2 : ℝ))) (Set.Ioi (Y : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hYpos).const_mul _
    calc |∫ t in Set.Ioi (Y : ℝ), S ⌊t⌋₊ * t ^ (-(2 : ℝ))|
        ≤ ∫ t in Set.Ioi (Y : ℝ), |S ⌊t⌋₊ * t ^ (-(2 : ℝ))| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioi (Y : ℝ), (D : ℝ) * t ^ (-(2 : ℝ)) := by
          refine MeasureTheory.setIntegral_mono_on
            (hint_all.mono_set (Set.Ioi_subset_Ioi hY1)).abs hdom measurableSet_Ioi fun t ht ↦ ?_
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hYpos.trans ht) _)]
          exact mul_le_mul_of_nonneg_right (hS_bound _) (Real.rpow_nonneg (hYpos.trans ht).le _)
      _ = (D : ℝ) / (Y : ℝ) := by
          rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hYpos,
            show -(2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
  have hterm_le : |S Y / (Y : ℝ)| ≤ (D : ℝ) / (Y : ℝ) := by
    rw [abs_div, abs_of_pos hYpos]; exact div_le_div_of_nonneg_right (hS_bound Y) hYpos.le
  rw [show (∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) / (d : ℝ)) - S Y / (Y : ℝ) +
      (∫ t in Set.Ioi (Y : ℝ), S ⌊t⌋₊ * t ^ (-(2 : ℝ))) -
      ∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) / (d : ℝ) =
      (∫ t in Set.Ioi (Y : ℝ), S ⌊t⌋₊ * t ^ (-(2 : ℝ))) - S Y / (Y : ℝ) by ring]
  change _ ≤ 2 * (D : ℝ) / (Y : ℝ); rw [mul_div_assoc]; exact (abs_sub _ _).trans (by linarith)

/-- **Dirichlet hyperbola estimate** for a quadratic field `E`: for `|d_E| ≤ N`,
`|∑_{n=1}^N r_E(n) - L(1, ψ_E) * N| ≤ 7 * √(|d_E| * N)`. -/
private theorem abs_sum_dedekindZetaCoeff_sub_le {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) {N : ℕ} (hN : (NumberField.discr E).natAbs ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, (TauCeti.dedekindZetaCoeff E n : ℝ) -
      NumberField.dedekindZeta_residue E * (N : ℝ)| ≤
      7 * Real.sqrt (((NumberField.discr E).natAbs : ℝ) * (N : ℝ)) := by
  set D : ℕ := (NumberField.discr E).natAbs
  let _ : NeZero D := ⟨(Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)).ne'⟩
  let ψ := TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr E)
    (@NumberField.QuadraticField.isFundamentalDiscr_discr E _ _ ⟨hdeg⟩)
  let χ : DirichletCharacter ℂ D := ψ.ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 :=
    TauCeti.Multiquadratic.ringHomComp_fundamentalDiscriminantChar_discr_ne_one hdeg
  have hD_pos : 0 < D := Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
  have hS_bound (n : ℕ) : |∑ k ∈ Finset.Icc 1 n, ((ψ k : ℤ) : ℝ)| ≤ (D : ℝ) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real,
      show ((∑ k ∈ Finset.Icc 1 n, ((ψ k : ℤ) : ℝ) : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc 1 n, χ k by simp [χ]]
    exact DirichletCharacter.norm_sum_Icc_le_level χ hχ n
  have hψ_abs (d : ℕ) : |((ψ d : ℤ) : ℝ)| ≤ 1 := by
    rcases TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic
      (@NumberField.QuadraticField.isFundamentalDiscr_discr E _ _ ⟨hdeg⟩) d with h | h | h <;>
      simp [ψ, h]
  have hconv : ∑ n ∈ Finset.Icc 1 N, (TauCeti.dedekindZetaCoeff E n : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ((ψ d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) := by
    have hint : ∑ n ∈ Finset.Icc 1 N, (TauCeti.dedekindZetaCoeff E n : ℤ) =
        ∑ d ∈ Finset.Icc 1 N, (ψ d : ℤ) * ((N / d : ℕ) : ℤ) := by
      calc ∑ n ∈ Finset.Icc 1 N, (TauCeti.dedekindZetaCoeff E n : ℤ)
          = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (ψ d : ℤ) :=
            Finset.sum_congr rfl fun n hn ↦ TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors
              hdeg (by simp only [Finset.mem_Icc] at hn; omega)
        _ = ∑ d ∈ Finset.Icc 1 N, ∑ _m ∈ Finset.Icc 1 (N / d), (ψ d : ℤ) := by
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 / p.2⟩) (fun q ↦ ⟨q.1 * q.2, q.1⟩)
              (fun ⟨n, d⟩ h ↦ ?_) (fun ⟨d, m⟩ h ↦ ?_) (fun ⟨n, d⟩ h ↦ ?_) (fun ⟨d, m⟩ h ↦ ?_)
              (fun _ _ ↦ rfl)
            · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
              exact ⟨⟨Nat.pos_of_dvd_of_pos h.2.1 (by omega),
                (Nat.le_of_dvd (by omega) h.2.1).trans h.1.2⟩,
                ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h.2.1)
                  (Nat.pos_of_dvd_of_pos h.2.1 (by omega)), Nat.div_le_div_right h.1.2⟩⟩
            · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
              have hm : d * m ≤ N := (Nat.mul_le_mul_left d h.2.2).trans (Nat.mul_div_le N d)
              exact ⟨⟨by nlinarith, hm⟩, dvd_mul_right d m, by nlinarith⟩
            · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
              exact Sigma.ext (Nat.mul_div_cancel' h.2.1) (by simp)
            · simp only [Finset.mem_sigma, Finset.mem_Icc] at h
              exact Sigma.ext rfl (by simp [Nat.mul_div_cancel_left _ (by omega : 0 < d)])
        _ = ∑ d ∈ Finset.Icc 1 N, (ψ d : ℤ) * ((N / d : ℕ) : ℤ) :=
            Finset.sum_congr rfl fun d _ ↦ by simp [mul_comm]
    have hR : ((∑ n ∈ Finset.Icc 1 N, (TauCeti.dedekindZetaCoeff E n : ℤ) : ℤ) : ℝ) =
        ((∑ d ∈ Finset.Icc 1 N, (ψ d : ℤ) * ((N / d : ℕ) : ℤ) : ℤ) : ℝ) := congrArg Int.cast hint
    push_cast at hR; exact hR
  let Y : ℕ := ⌊Real.sqrt ((D : ℝ) * (N : ℝ))⌋₊
  have hN0 : 0 < N := by omega
  have hDN_pos : (0 : ℝ) < (D : ℝ) * (N : ℝ) := by positivity
  have hY_ge1 : 1 ≤ Y := Nat.le_floor <| by
    rw [Nat.cast_one, Real.le_sqrt zero_le_one hDN_pos.le]
    exact_mod_cast (show 1 ≤ D * N by nlinarith)
  have hY_le_N : Y ≤ N := Nat.floor_le_of_le <| Real.sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg N, by rw [sq]; exact_mod_cast (show D * N ≤ N * N by nlinarith)⟩
  rw [hconv, show Finset.Icc 1 N = Finset.Icc 1 Y ∪ Finset.Icc (Y + 1) N by
      ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
  have hpart1_eq : ∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) =
      (N : ℝ) * (∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) / (d : ℝ)) -
        ∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) * ((N % d : ℕ) : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hd; omega)
    have hdiv : ((N : ℝ)) = (d : ℝ) * ((N / d : ℕ) : ℝ) + ((N % d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N d).symm
    field_simp [hd0]; linear_combination -((ψ d : ℤ) : ℝ) * hdiv
  have hmain_err : |(N : ℝ) * (∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) / (d : ℝ) -
      NumberField.dedekindZeta_residue E)| ≤ 4 * Real.sqrt ((D : ℝ) * (N : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_sub_comm]
    have hY_gt : Real.sqrt ((D : ℝ) * (N : ℝ)) / 2 ≤ (Y : ℝ) := by
      have := Nat.lt_floor_add_one (Real.sqrt ((D : ℝ) * (N : ℝ)))
      have : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY_ge1
      linarith
    calc (N : ℝ) * |NumberField.dedekindZeta_residue E -
            ∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) / (d : ℝ)|
        ≤ (N : ℝ) * (2 * (D : ℝ) / (Y : ℝ)) := mul_le_mul_of_nonneg_left
          (abs_residue_sub_sum_char_div_le hdeg hY_ge1) (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) * (2 * (D : ℝ) / (Real.sqrt ((D : ℝ) * (N : ℝ)) / 2)) := by gcongr
      _ = 4 * Real.sqrt ((D : ℝ) * (N : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hDN_pos).ne']; rw [Real.sq_sqrt (by positivity)]; ring
  have hrem_err : |∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) * ((N % d : ℕ) : ℝ) / (d : ℝ)| ≤
      Real.sqrt ((D : ℝ) * (N : ℝ)) := by
    calc |∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) * ((N % d : ℕ) : ℝ) / (d : ℝ)|
        ≤ ∑ d ∈ Finset.Icc 1 Y, |((ψ d : ℤ) : ℝ) * ((N % d : ℕ) : ℝ) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 Y, (1 : ℝ) := Finset.sum_le_sum fun d hd ↦ by
          have hdpos : (0 : ℝ) < (d : ℝ) :=
            Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hd; omega)
          have hmod : ((N % d : ℕ) : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast (Nat.mod_lt N (by simp only [Finset.mem_Icc] at hd; omega)).le
          rw [abs_div, abs_mul, show |((N % d : ℕ) : ℝ)| = ((N % d : ℕ) : ℝ) from
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hdpos, div_le_one hdpos]
          nlinarith [hψ_abs d, Nat.cast_nonneg (α := ℝ) (N % d)]
      _ = (Y : ℝ) := by simp
      _ ≤ Real.sqrt ((D : ℝ) * (N : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hpart2_err : |∑ d ∈ Finset.Icc (Y + 1) N, ((ψ d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ)| ≤
      2 * Real.sqrt ((D : ℝ) * (N : ℝ)) := by
    have hswap : ∑ d ∈ Finset.Icc (Y + 1) N, ((ψ d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) =
        ∑ m ∈ Finset.Icc 1 (N / (Y + 1)), ∑ d ∈ Finset.Icc (Y + 1) (N / m), ((ψ d : ℤ) : ℝ) := by
      rw [show ∑ d ∈ Finset.Icc (Y + 1) N, ((ψ d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) =
          ∑ d ∈ Finset.Icc (Y + 1) N, ∑ _m ∈ Finset.Icc 1 (N / d), ((ψ d : ℤ) : ℝ) from
          Finset.sum_congr rfl fun d _ ↦ by simp [mul_comm], Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩)
        (fun ⟨d, m⟩ h ↦ ?_) (fun ⟨m, d⟩ h ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
        exact ⟨⟨h.2.1, h.2.2.trans (Nat.div_le_div_left h.1.1 (by omega))⟩,
          ⟨h.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr
            (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp h.2.2)⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc] at h ⊢
        exact ⟨⟨h.2.1, h.2.2.trans (Nat.div_le_self N m)⟩,
          ⟨h.1.1, (Nat.le_div_iff_mul_le (by omega)).mpr
            (by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp h.2.2)⟩⟩
    rw [hswap]
    have hinner (m : ℕ) : |∑ d ∈ Finset.Icc (Y + 1) (N / m), ((ψ d : ℤ) : ℝ)| ≤ 2 * (D : ℝ) := by
      by_cases hle : Y ≤ N / m
      · rw [show ∑ d ∈ Finset.Icc (Y + 1) (N / m), ((ψ d : ℤ) : ℝ) =
            (∑ d ∈ Finset.Icc 1 (N / m), ((ψ d : ℤ) : ℝ)) -
              ∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) by
          rw [show Finset.Icc 1 (N / m) = Finset.Icc 1 Y ∪ Finset.Icc (Y + 1) (N / m) by
              ext d; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
            Finset.sum_union (Finset.disjoint_left.mpr fun d h1 h2 ↦ by
              simp only [Finset.mem_Icc] at h1 h2; omega)]; ring]
        exact (abs_sub _ _).trans (by linarith [hS_bound (N / m), hS_bound Y])
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]; positivity
    have hM_le : ((N / (Y + 1) : ℕ) : ℝ) ≤ (N : ℝ) / Real.sqrt ((D : ℝ) * (N : ℝ)) := by
      have h1 : ((N / (Y + 1) : ℕ) : ℝ) * ((Y + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self N (Y + 1)
      have h2 : Real.sqrt ((D : ℝ) * (N : ℝ)) < ((Y + 1 : ℕ) : ℝ) := by
        simpa [Y] using Nat.lt_floor_add_one (Real.sqrt ((D : ℝ) * (N : ℝ)))
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hDN_pos)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (N / (Y + 1))]
    calc |∑ m ∈ Finset.Icc 1 (N / (Y + 1)), ∑ d ∈ Finset.Icc (Y + 1) (N / m), ((ψ d : ℤ) : ℝ)|
        ≤ ∑ m ∈ Finset.Icc 1 (N / (Y + 1)), |∑ d ∈ Finset.Icc (Y + 1) (N / m), ((ψ d : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ((N / (Y + 1) : ℕ) : ℝ) * (2 * (D : ℝ)) :=
          (Finset.sum_le_sum fun m _ ↦ hinner m).trans (by simp)
      _ ≤ ((N : ℝ) / Real.sqrt ((D : ℝ) * (N : ℝ))) * (2 * (D : ℝ)) := by gcongr
      _ = 2 * Real.sqrt ((D : ℝ) * (N : ℝ)) := by
          field_simp [(Real.sqrt_pos.mpr hDN_pos).ne']; rw [Real.sq_sqrt (by positivity)]
  rw [show ∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) +
      ∑ d ∈ Finset.Icc (Y + 1) N, ((ψ d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) -
      NumberField.dedekindZeta_residue E * (N : ℝ) =
      ((N : ℝ) * (∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) / (d : ℝ) -
        NumberField.dedekindZeta_residue E) -
      ∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) * ((N % d : ℕ) : ℝ) / (d : ℝ)) +
      ∑ d ∈ Finset.Icc (Y + 1) N, ((ψ d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) by rw [hpart1_eq]; ring]
  have habs_sub := abs_sub
    ((N : ℝ) * (∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) / (d : ℝ) -
      NumberField.dedekindZeta_residue E))
    (∑ d ∈ Finset.Icc 1 Y, ((ψ d : ℤ) : ℝ) * ((N % d : ℕ) : ℝ) / (d : ℝ))
  change _ ≤ 7 * Real.sqrt ((D : ℝ) * (N : ℝ))
  exact (abs_add_le _ _).trans (by linarith)

/-- Shared bound for partial sums of the cutoff coefficient `g_E(n) = (r_E(n) - L) · 1_{n > D}`. -/
private theorem norm_sum_cutoff_le {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n,
      (if k ≤ (NumberField.discr E).natAbs then (0 : ℂ)
        else ((TauCeti.dedekindZetaCoeff E k : ℝ) - NumberField.dedekindZeta_residue E : ℂ))‖ ≤
      14 * Real.sqrt (((NumberField.discr E).natAbs : ℝ) * (n : ℝ)) := by
  set D : ℕ := (NumberField.discr E).natAbs; set L : ℝ := NumberField.dedekindZeta_residue E
  let g : ℕ → ℂ := fun k ↦ if k ≤ D then 0 else ((TauCeti.dedekindZetaCoeff E k : ℝ) - L : ℂ)
  change ‖∑ k ∈ Finset.Icc 1 n, g k‖ ≤ 14 * Real.sqrt ((D : ℝ) * (n : ℝ))
  by_cases hle : n ≤ D
  · rw [Finset.sum_eq_zero fun k hk ↦ by simp [g, (Finset.mem_Icc.mp hk).2.trans hle], norm_zero]
    positivity
  · have hDn : D ≤ n := by omega
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 D ∪ Finset.Icc (D + 1) n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) n) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
    have heq : ∑ k ∈ Finset.Icc 1 n, g k =
        (((∑ k ∈ Finset.Icc 1 n, (TauCeti.dedekindZetaCoeff E k : ℝ) - L * (n : ℝ)) -
          (∑ k ∈ Finset.Icc 1 D, (TauCeti.dedekindZetaCoeff E k : ℝ) - L * (D : ℝ)) : ℝ) : ℂ) := by
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_eq_zero fun k hk ↦ by simp [g, (Finset.mem_Icc.mp hk).2], zero_add]
      have h2 : ∑ k ∈ Finset.Icc (D + 1) n, g k =
          (((∑ k ∈ Finset.Icc (D + 1) n, (TauCeti.dedekindZetaCoeff E k : ℝ)) -
            L * ((n : ℝ) - (D : ℝ)) : ℝ) : ℂ) := by
        rw [Finset.sum_congr rfl fun k hk ↦ by
            have hgt : ¬ k ≤ D := by simp only [Finset.mem_Icc] at hk; omega
            simp only [g, hgt, ↓reduceIte]; exact (Complex.ofReal_sub _ _).symm,
          ← Complex.ofReal_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul, show ((n + 1 - (D + 1) : ℕ) : ℝ) = (n : ℝ) - (D : ℝ) by
            rw [show n + 1 - (D + 1) = n - D by omega, Nat.cast_sub hDn]]
        ring_nf
      rw [h2]; congr 1; rw [Finset.sum_union hdisj]; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    have hDD : Real.sqrt ((D : ℝ) * (D : ℝ)) ≤ Real.sqrt ((D : ℝ) * (n : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by exact_mod_cast hDn) (Nat.cast_nonneg D))
    exact (abs_sub _ _).trans (by linarith [abs_sum_dedekindZetaCoeff_sub_le hdeg hDn,
      abs_sum_dedekindZetaCoeff_sub_le hdeg le_rfl])

private theorem norm_sum_cutoff_isBigO {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
      (if k ≤ (NumberField.discr E).natAbs then (0 : ℂ)
        else ((TauCeti.dedekindZetaCoeff E k : ℝ) - NumberField.dedekindZeta_residue E : ℂ)))
      =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ) :=
  Asymptotics.isBigO_iff.mpr ⟨14 * Real.sqrt ((NumberField.discr E).natAbs : ℝ),
    Filter.Eventually.of_forall fun n ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), ← Real.sqrt_eq_rpow]
      exact (norm_sum_cutoff_le hdeg n).trans_eq
        (by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring)⟩

/-- Explicit lower bound `-(riemannZeta σ).re ≥ (1 / 4) / (1 - σ)` for `σ ∈ (3/4, 1)`. -/
private theorem neg_riemannZeta_re_ge {σ : ℝ} (hlo : 3 / 4 < σ) (hhi : σ < 1) :
    (1 / 4) / (1 - σ) ≤ -(riemannZeta (σ : ℂ)).re := by
  have hsum_alt (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k + 1) = if Even n then 0 else 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih, pow_add, pow_add, pow_one]
      simp only [mul_neg, mul_one, neg_neg]
      by_cases hk : Even k
      · simp [hk, Nat.even_add_one, hk.neg_one_pow]
      · simp [hk, Nat.even_add_one, (Nat.not_even_iff_odd.mp hk).neg_one_pow]
  set F : ℝ → ℂ := fun t ↦
    (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (-1 : ℂ) ^ (k + 1)) * (t : ℂ) ^ (-((σ : ℂ) + 1))
  set g : ℝ → ℝ := fun t ↦ if Even ⌊t⌋₊ then 0 else t ^ (-(σ + 1))
  have hFg : Set.EqOn F (fun t ↦ (g t : ℂ)) (Set.Ioi 1) := fun t ht ↦ by
    dsimp only [F, g]; rw [hsum_alt]; split_ifs
    · simp
    · rw [one_mul, Complex.ofReal_cpow (zero_le_one.trans ht.le), Complex.ofReal_neg,
        Complex.ofReal_add, Complex.ofReal_one]
  have hgint : MeasureTheory.IntegrableOn g (Set.Ioi 1) :=
    ((TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO _ (r := 0)
      (Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun n ↦ by
        rw [hsum_alt]; split_ifs <;> simp⟩) (by simp; linarith)).congr_fun
      hFg measurableSet_Ioi).re
  have hg_ge : (1 - (2 : ℝ) ^ (-σ)) / σ ≤ ∫ t in Set.Ioi (1 : ℝ), g t := by
    rw [show (1 - (2 : ℝ) ^ (-σ)) / σ = ∫ t in Set.Ioc (1 : ℝ) 2, g t by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun (g := fun t : ℝ ↦ t ^ (-(σ + 1))) measurableSet_Ioo
          (fun t ht ↦ by
            have hfl : ⌊t⌋₊ = 1 := (Nat.floor_eq_iff (by linarith [ht.1])).mpr
              ⟨by simpa using ht.1.le, by norm_num; exact ht.2⟩
            simp only [g, hfl, Nat.not_even_one, ↓reduceIte]),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le one_le_two,
        integral_rpow (r := -(σ + 1))
          (Or.inr ⟨by linarith, by rw [Set.uIcc_of_le one_le_two]; norm_num⟩),
        show -(σ + 1) + 1 = -σ by ring, Real.one_rpow]
      field_simp [show σ ≠ 0 by linarith]; ring]
    exact MeasureTheory.setIntegral_mono_set hgint
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 ≤ t := zero_le_one.trans (Set.mem_Ioi.mp ht).le
        simp only [g]; split_ifs <;> positivity) Set.Ioc_subset_Ioi_self.eventuallySubset
  have hrep := TauCeti.one_sub_two_cpow_mul_riemannZeta_eq_mul_integral (s := (σ : ℂ))
    (by simp; linarith) (by exact_mod_cast hhi.ne)
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hFg, integral_complex_ofReal,
    show (2 : ℂ) ^ (1 - (σ : ℂ)) = (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow zero_le_two, Complex.ofReal_ofNat, Complex.ofReal_sub,
        Complex.ofReal_one]] at hrep
  have hre : ((2 : ℝ) ^ (1 - σ) - 1) * (-(riemannZeta (σ : ℂ)).re) =
      σ * ∫ t in Set.Ioi (1 : ℝ), g t := by
    have h1 := congrArg Complex.re hrep
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul] at h1; linarith
  have hnum : (1 / 4 : ℝ) ≤ σ * ∫ t in Set.Ioi (1 : ℝ), g t := by
    have hmul := mul_le_mul_of_nonneg_left hg_ge (show 0 ≤ σ by linarith)
    rw [mul_div_cancel₀ _ (by linarith : σ ≠ 0)] at hmul
    have h2pow : (2 : ℝ) ^ (-σ) ≤ 3 / 4 := by
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : -σ ≤ -(1 / 2))).trans ?_
      rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow,
        inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr two_pos)]
      linarith [(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num : (4 / 3 : ℝ) ^ 2 ≤ 2)]
    linarith
  have hden_pos : 0 < (2 : ℝ) ^ (1 - σ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by linarith))
  have hden_le : (2 : ℝ) ^ (1 - σ) - 1 ≤ 1 - σ := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
      (show 0 ≤ σ by linarith) (show 0 ≤ 1 - σ by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log two_pos] at hconv
    rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]; linarith
  rw [div_le_iff₀ (sub_pos.mpr hhi)]
  have hneg_pos : 0 ≤ -(riemannZeta (σ : ℂ)).re := by nlinarith
  nlinarith

/-- Analytic continuation of `dedekindZetaC E s - L(1, ψ_E) * riemannZeta s` to `1/2 < Re s`
via cutoff partial summation at `D = |d_E|`. -/
private theorem dedekindZetaC_sub_L_mul_riemannZeta_eq {E : Type*} [Field E] [NumberField E]
    (hdeg : Module.finrank ℚ E = 2) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    let D := (NumberField.discr E).natAbs
    let L := NumberField.dedekindZeta_residue E
    let g : ℕ → ℂ := fun n ↦ if n ≤ D then 0 else ((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ)
    dedekindZetaC E s - (L : ℂ) * riemannZeta s =
      (∑ n ∈ Finset.Icc 1 D, ((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ) * (n : ℂ) ^ (-s)) +
        s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-(s + 1)) := by
  intro D L g
  have hO := norm_sum_cutoff_isBigO hdeg
  let _ : NeZero D := ⟨(Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)).ne'⟩
  let χ : DirichletCharacter ℂ D :=
    (TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr E)
      (@NumberField.QuadraticField.isFundamentalDiscr_discr E _ _ ⟨hdeg⟩)).ringHomComp
      (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 :=
    TauCeti.Multiquadratic.ringHomComp_fundamentalDiscriminantChar_discr_ne_one hdeg
  have hopen : IsOpen {z : ℂ | 1 / 2 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  let F1 : ℂ → ℂ := fun z ↦ riemannZeta₁ z * (χ.LFunction z - (L : ℂ))
  let F2 : ℂ → ℂ := fun z ↦ (z - 1) *
    ((∑ n ∈ Finset.Icc 1 D, ((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ) * (n : ℂ) ^ (-z)) +
      z * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-(z + 1)))
  have hF1 : AnalyticOnNhd ℂ F1 {z : ℂ | 1 / 2 < z.re} :=
    (differentiable_riemannZeta₁.differentiableOn.mul
      ((DirichletCharacter.differentiable_LFunction hχ).sub_const _).differentiableOn).analyticOnNhd
      hopen
  have hF2 : AnalyticOnNhd ℂ F2 {z : ℂ | 1 / 2 < z.re} :=
    ((differentiableOn_id.sub_const 1).mul
      ((DifferentiableOn.fun_sum fun n hn ↦ DifferentiableOn.const_mul
        ((differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr
          (by simp only [Finset.mem_Icc] at hn; omega)))).differentiableOn) _).add
        (TauCeti.LSeries.differentiableOn_mul_integral_of_isBigO g hO))).analyticOnNhd hopen
  have hev : F1 =ᶠ[nhds (2 : ℂ)] F2 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hsum_r : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff E n : ℂ)) z :=
      (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff E).mpr hz
    have hsum_L : LSeriesSummable (fun _ ↦ (L : ℂ)) z :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := ‖(L : ℂ)‖) (fun _ _ ↦ le_rfl) hz
    have hsum_cut : LSeriesSummable
        (fun n ↦ if n ≤ D then ((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ) else 0) z :=
      LSeriesSummable_of_bounded_of_one_lt_re (m := (Finset.Icc 0 D).sup' ⟨0, by simp⟩
        (fun n ↦ ‖((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ)‖)) (fun n _ ↦ by
          split_ifs with h
          · exact Finset.le_sup' (fun k ↦ ‖((TauCeti.dedekindZetaCoeff E k : ℝ) - L : ℂ)‖)
              (Finset.mem_Icc.mpr ⟨Nat.zero_le _, h⟩)
          · rw [norm_zero]
            exact Finset.le_sup'_of_le _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le D⟩)
              (norm_nonneg _)) hz
    have hg_eq : g = ((fun n ↦ (TauCeti.dedekindZetaCoeff E n : ℂ)) - (fun _ ↦ (L : ℂ))) -
        (fun n ↦ if n ≤ D then ((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ) else 0) := by
      ext n; simp only [g, Pi.sub_apply, Complex.ofReal_natCast]; split_ifs <;> ring
    have hsum_g : LSeriesSummable g z := by
      rw [hg_eq]; exact (LSeriesSummable.sub hsum_r hsum_L).sub hsum_cut
    have hg_LSeries : LSeries g z =
        (NumberField.dedekindZeta E z - (L : ℂ) * riemannZeta z) -
          ∑ n ∈ Finset.Icc 1 D, ((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ) * (n : ℂ) ^ (-z) := by
      rw [hg_eq, LSeries_sub (LSeriesSummable.sub hsum_r hsum_L) hsum_cut]
      congr 1
      · rw [LSeries_sub hsum_r hsum_L, ← TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff E z,
          show LSeries (fun _ ↦ (L : ℂ)) z = (L : ℂ) * riemannZeta z by
            rw [show (fun _ : ℕ ↦ (L : ℂ)) = (L : ℂ) • (1 : ℕ → ℂ) by ext; simp,
              LSeries_smul, LSeries_one_eq_riemannZeta hz]]
      · rw [LSeries, tsum_eq_sum (s := Finset.Icc 1 D) fun n hn ↦ by
          by_cases h0 : n = 0
          · simp [h0, LSeries.term]
          · have hgt : ¬ n ≤ D := fun h ↦ hn (Finset.mem_Icc.mpr ⟨by omega, h⟩)
            simp [LSeries.term, h0, hgt]]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have h1 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
        rw [LSeries.term_of_ne_zero h1,
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_Icc.mp hn).2).elim,
          div_eq_mul_inv, Complex.cpow_neg]
    have hL_int_g := LSeries_eq_mul_integral g (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by linarith : (1 / 2 : ℝ) < z.re) hsum_g hO
    simp only [F1, F2]
    rw [← hL_int_g, hg_LSeries,
      TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction hdeg hz,
      riemannZeta_eq_inv_sub_mul hz1]
    field_simp [sub_ne_zero.mpr hz1]; ring
  have hEq := hF1.eqOn_of_preconnected_of_eventuallyEq hF2
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 / 2 < z.re}) hev hs
  simp only [F1, F2] at hEq
  rw [dedekindZetaC_eq_riemannZeta_mul_LFunction hdeg hs1, riemannZeta_eq_inv_sub_mul hs1]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  calc ((s - 1)⁻¹ * riemannZeta₁ s) * χ.LFunction s - (L : ℂ) * ((s - 1)⁻¹ * riemannZeta₁ s)
      = (s - 1)⁻¹ * (riemannZeta₁ s * (χ.LFunction s - (L : ℂ))) := by ring
    _ = (s - 1)⁻¹ * ((s - 1) * _) := by rw [hEq]
    _ = _ := inv_mul_cancel_left₀ hs1' _

end QuadraticCutoffIntegral

/-! ### 2. Effective Quadratic Stark Lower Bound -/

section StarkQuadraticBound

/-- **Stark's effective quadratic lower bound (Lemma 10 of Stark 1974).**
There exists an absolute constant `c_quad > 0` such that for every quadratic number field `E`
and every real zero `β₁ ∈ (0, 1)` of `dedekindZetaC E`, `c_quad / √|d_E| ≤ 1 - β₁`. -/
theorem stark_quadratic_lower_bound :
    ∃ c_quad : ℝ, 0 < c_quad ∧
      ∀ (E : Type*) [Field E] [NumberField E], Module.finrank ℚ E = 2 →
        ∀ β₁ : ℝ, 0 < β₁ → β₁ < 1 → dedekindZetaC E (β₁ : ℂ) = 0 →
          c_quad / Real.sqrt ((NumberField.discr E).natAbs : ℝ) ≤ 1 - β₁ := by
  obtain ⟨R₀, C, hR₀_pos, hC_pos₀, hquad⟩ := exists_quadratic_regulator_and_idealSum_bound
  let c_quad : ℝ := min (1 / 4) (min (Real.log 2 / 2) ((1 / 6) / (2 * C + 112 / R₀)))
  have hc_pos : 0 < c_quad := by
    dsimp only [c_quad]; have := Real.log_pos one_lt_two; positivity
  refine ⟨c_quad, hc_pos, fun E _ _ hdeg β₁ hβ0 hβ1 hzero ↦ ?_⟩
  set D : ℕ := (NumberField.discr E).natAbs
  have hD_pos : (0 : ℝ) < (D : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E))
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)
  have hsD_pos : 0 < Real.sqrt (D : ℝ) := Real.sqrt_pos.mpr hD_pos
  have hsD_ge1 : 1 ≤ Real.sqrt (D : ℝ) := by rw [Real.le_sqrt zero_le_one hD_pos.le]; linarith
  by_cases hβ34 : β₁ ≤ 3 / 4
  · exact ((div_le_div_of_nonneg_left hc_pos.le zero_lt_one hsD_ge1).trans_eq
      (div_one _)).trans ((min_le_left _ _).trans (by linarith))
  push Not at hβ34
  by_cases hpow2 : 2 ≤ (D : ℝ) ^ (1 - β₁)
  · have hlog2 : Real.log 2 ≤ (1 - β₁) * Real.log (D : ℝ) := by
      rw [← Real.log_rpow hD_pos]; exact Real.log_le_log two_pos hpow2
    have hlogD : Real.log (D : ℝ) ≤ 2 * Real.sqrt (D : ℝ) := by
      have h1 := (Real.log_le_sub_one_of_pos hsD_pos).trans
        (by linarith : Real.sqrt (D : ℝ) - 1 ≤ Real.sqrt (D : ℝ))
      rw [Real.log_sqrt hD_pos.le] at h1; linarith
    have hdiv : Real.log 2 / 2 / Real.sqrt (D : ℝ) ≤ 1 - β₁ := by
      rw [div_le_iff₀ hsD_pos]
      nlinarith [mul_le_mul_of_nonneg_left hlogD (show 0 ≤ 1 - β₁ by linarith)]
    exact (div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hsD_pos.le).trans hdiv
  push Not at hpow2
  set L : ℝ := NumberField.dedekindZeta_residue E
  let g : ℕ → ℂ := fun n ↦ if n ≤ D then 0 else ((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ)
  have hrep := dedekindZetaC_sub_L_mul_riemannZeta_eq hdeg (s := (β₁ : ℂ))
    (by simp; linarith) (by exact_mod_cast hβ1.ne)
  dsimp only at hrep; rw [hzero, zero_sub] at hrep; have hre_eq := congrArg Complex.re hrep
  have hsum_re : (∑ n ∈ Finset.Icc 1 D,
      ((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ) * (n : ℂ) ^ (-(β₁ : ℂ))).re =
      (∑ n ∈ Finset.Icc 1 D, (TauCeti.dedekindZetaCoeff E n : ℝ) * (n : ℝ) ^ (-β₁)) -
        L * ∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-β₁) := by
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show ((n : ℂ) ^ (-(β₁ : ℂ))) = (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          Complex.ofReal_cpow (Nat.cast_nonneg n)],
      show (((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ) * (((n : ℝ) ^ (-β₁) : ℝ) : ℂ)) =
        ((((TauCeti.dedekindZetaCoeff E n : ℝ) - L) * (n : ℝ) ^ (-β₁) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]; ring
  have hlhs_ge : L * ((1 / 4) / (1 - β₁)) ≤ L * (-(riemannZeta (β₁ : ℂ)).re) :=
    mul_le_mul_of_nonneg_left (neg_riemannZeta_re_ge hβ34 hβ1)
      (NumberField.dedekindZeta_residue_pos E).le
  have hpos_sum : 0 ≤ L * ∑ n ∈ Finset.Icc 1 D, (n : ℝ) ^ (-β₁) :=
    mul_nonneg (NumberField.dedekindZeta_residue_pos E).le
      (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hfin_le : ∑ n ∈ Finset.Icc 1 D, (TauCeti.dedekindZetaCoeff E n : ℝ) * (n : ℝ) ^ (-β₁) ≤
      2 * C * (NumberField.classNumber E : ℝ) * NumberField.Units.regulator E := by
    calc ∑ n ∈ Finset.Icc 1 D, (TauCeti.dedekindZetaCoeff E n : ℝ) * (n : ℝ) ^ (-β₁)
        ≤ 2 * ∑ n ∈ Finset.Icc 1 D, (TauCeti.dedekindZetaCoeff E n : ℝ) / (n : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) :=
            Nat.cast_pos.mpr (by simp only [Finset.mem_Icc] at hn; omega)
          have hn_le : (n : ℝ) ^ (1 - β₁) ≤ 2 := (Real.rpow_le_rpow hn_pos.le
            (by exact_mod_cast (Finset.mem_Icc.mp hn).2) (by linarith)).trans hpow2.le
          have hpow : (n : ℝ) ^ (-β₁) = (n : ℝ) ^ (1 - β₁) / (n : ℝ) := by
            rw [eq_div_iff hn_pos.ne', ← Real.rpow_add_one hn_pos.ne']; congr 1; ring
          rw [hpow, ← mul_div_assoc, ← mul_div_assoc, mul_comm (2 : ℝ)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn_le (Nat.cast_nonneg _)) hn_pos.le
      _ ≤ 2 * (C * (NumberField.classNumber E : ℝ) *
            NumberField.Units.regulator E) :=
          mul_le_mul_of_nonneg_left ((hquad E hdeg).2) zero_le_two
      _ = _ := by ring
  have hint_le : ((β₁ : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))).re ≤ 112 := by
    have hre_le := Complex.re_le_norm ((β₁ : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1)))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ0] at hre_le
    have hgt_bound (t : ℝ) (ht : t ∈ Set.Ioi (D : ℝ)) :
        ‖(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))‖ ≤
          14 * Real.sqrt (D : ℝ) * t ^ (-(β₁ + 1 / 2)) := by
      have ht_pos : 0 < t := hD_pos.trans ht
      have hsum_bd : ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k‖ ≤ 14 * Real.sqrt ((D : ℝ) * t) :=
        (norm_sum_cutoff_le hdeg ⌊t⌋₊).trans <| mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.floor_le ht_pos.le) hD_pos.le))
          (by norm_num)
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
        show (-((β₁ : ℂ) + 1)).re = -(β₁ + 1) by simp]
      calc ‖∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k‖ * t ^ (-(β₁ + 1))
          ≤ 14 * Real.sqrt ((D : ℝ) * t) * t ^ (-(β₁ + 1)) :=
            mul_le_mul_of_nonneg_right hsum_bd (Real.rpow_nonneg ht_pos.le _)
        _ = 14 * Real.sqrt (D : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ (-(β₁ + 1))) := by
            rw [Real.sqrt_mul hD_pos.le, Real.sqrt_eq_rpow t]; ring
        _ = 14 * Real.sqrt (D : ℝ) * t ^ (-(β₁ + 1 / 2)) := by
            rw [← Real.rpow_add ht_pos]; congr 2; ring
    have hint_g : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))) (Set.Ioi 1) :=
      TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO g (r := 1 / 2)
        (norm_sum_cutoff_isBigO hdeg) (by simp; linarith)
    have hsplit_int : ∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1)) =
        ∫ t in Set.Ioi (D : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hD_ge1,
        MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_g.mono_set Set.Ioc_subset_Ioi_self) (hint_g.mono_set (Set.Ioi_subset_Ioi hD_ge1)),
        MeasureTheory.setIntegral_congr_fun (g := fun _ ↦ (0 : ℂ)) measurableSet_Ioc (fun t ht ↦ by
          have h0 : ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k = 0 := Finset.sum_eq_zero fun k hk ↦ by
            simp [g, (Finset.mem_Icc.mp hk).2.trans (Nat.floor_le_of_le ht.2)]
          simp [h0]), MeasureTheory.integral_zero, zero_add]
    have hnorm_le : ‖∫ t in Set.Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))‖ ≤
        14 * (D : ℝ) ^ (1 - β₁) / (β₁ - 1 / 2) := by
      rw [hsplit_int]
      calc ‖∫ t in Set.Ioi (D : ℝ),
              (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))‖
          ≤ ∫ t in Set.Ioi (D : ℝ),
              ‖(∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi (D : ℝ), 14 * Real.sqrt (D : ℝ) * t ^ (-(β₁ + 1 / 2)) :=
            MeasureTheory.setIntegral_mono_on (hint_g.mono_set (Set.Ioi_subset_Ioi hD_ge1)).norm
              ((integrableOn_Ioi_rpow_of_lt (by linarith) hD_pos).const_mul _)
              measurableSet_Ioi hgt_bound
        _ = 14 * Real.sqrt (D : ℝ) * (-(D : ℝ) ^ (-(β₁ + 1 / 2) + 1) / (-(β₁ + 1 / 2) + 1)) := by
            rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hD_pos]
        _ = 14 * (D : ℝ) ^ (1 - β₁) / (β₁ - 1 / 2) := by
            rw [Real.sqrt_eq_rpow, show -(β₁ + 1 / 2) + 1 = 1 / 2 - β₁ by ring]
            have hpow_mul :
                (D : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 - β₁) = (D : ℝ) ^ (1 - β₁) := by
              rw [← Real.rpow_add hD_pos]; congr 1; ring
            rw [← mul_div_assoc, mul_neg, mul_assoc (14 : ℝ), hpow_mul,
              div_eq_mul_inv, neg_mul, ← mul_neg,
              show -(1 / 2 - β₁)⁻¹ = (β₁ - 1 / 2)⁻¹ by rw [← inv_neg]; congr 1; ring,
              ← div_eq_mul_inv]
    have hquot : 14 * (D : ℝ) ^ (1 - β₁) / (β₁ - 1 / 2) ≤ 112 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    exact hre_le.trans ((mul_le_mul hβ1.le (hnorm_le.trans hquot) (norm_nonneg _) zero_le_one).trans
      (by norm_num))
  have hL_ge : (2 / 3) * ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) /
      Real.sqrt (D : ℝ) ≤ L := by
    dsimp only [L]; rw [NumberField.dedekindZeta_residue_def,
      show (|NumberField.discr E| : ℝ) = (D : ℝ) by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]]
    have htor_le : (NumberField.Units.torsionOrder E : ℝ) ≤ 6 := by
      rcases TauCeti.NumberField.Units.torsionOrder_eq_two_or_four_or_six hdeg.le with
        h | h | h <;> rw [h] <;> norm_num
    have htor_pos : (0 : ℝ) < (NumberField.Units.torsionOrder E : ℝ) :=
      Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos E)
    have harch : (4 : ℝ) ≤ 2 ^ NumberField.InfinitePlace.nrRealPlaces E *
        (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces E := by
      have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank E
      rcases (show (NumberField.InfinitePlace.nrRealPlaces E = 2 ∧
          NumberField.InfinitePlace.nrComplexPlaces E = 0) ∨
          (NumberField.InfinitePlace.nrRealPlaces E = 0 ∧
          NumberField.InfinitePlace.nrComplexPlaces E = 1) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num; linarith [Real.pi_gt_three]
    rw [div_le_div_iff₀ hsD_pos (mul_pos htor_pos hsD_pos)]
    have hhR : 0 ≤ (NumberField.classNumber E : ℝ) * NumberField.Units.regulator E :=
      mul_nonneg (Nat.cast_nonneg _) (NumberField.Units.regulator_pos E).le
    have h1 := mul_le_mul_of_nonneg_right harch hhR
    have h2 : (2 / 3 : ℝ) * ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) *
        ((NumberField.Units.torsionOrder E : ℝ) * Real.sqrt (D : ℝ)) ≤
        4 * ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) *
          Real.sqrt (D : ℝ) := by
      have h4 : (2 / 3 : ℝ) * (NumberField.Units.torsionOrder E : ℝ) ≤ 4 := by linarith
      have h4' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hhR) hsD_pos.le
      linarith
    have h3 : 4 * ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) *
        Real.sqrt (D : ℝ) ≤ 2 ^ NumberField.InfinitePlace.nrRealPlaces E *
          (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces E *
          NumberField.Units.regulator E * (NumberField.classNumber E : ℝ) * Real.sqrt (D : ℝ) := by
      rw [show 2 ^ NumberField.InfinitePlace.nrRealPlaces E *
            (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces E *
            NumberField.Units.regulator E * (NumberField.classNumber E : ℝ) =
          2 ^ NumberField.InfinitePlace.nrRealPlaces E *
            (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces E *
            ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) by ring]
      exact mul_le_mul_of_nonneg_right h1 hsD_pos.le
    exact h2.trans h3
  have h112_le : (112 : ℝ) ≤
      (112 / R₀) * ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) := by
    have hh1 : (1 : ℝ) ≤ (NumberField.classNumber E : ℝ) := by
      exact_mod_cast NumberField.classNumber_pos E
    have hR1 : R₀ ≤ NumberField.Units.regulator E := (hquad E hdeg).1
    rw [div_mul_eq_mul_div, le_div_iff₀ hR₀_pos]; nlinarith [hR₀_pos]
  have hkey : L * ((1 / 4) / (1 - β₁)) ≤
      (2 * C + 112 / R₀) *
        ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) := by
    rw [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re] at hre_eq
    change -(L * (riemannZeta (β₁ : ℂ)).re) =
      (∑ n ∈ Finset.Icc 1 D,
        ((TauCeti.dedekindZetaCoeff E n : ℝ) - L : ℂ) * (n : ℂ) ^ (-(β₁ : ℂ))).re +
        ((β₁ : ℂ) * ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, g k) * (t : ℂ) ^ (-((β₁ : ℂ) + 1))).re at hre_eq
    rw [hsum_re] at hre_eq; linarith
  have hhR_pos : 0 < (NumberField.classNumber E : ℝ) * NumberField.Units.regulator E :=
    mul_pos (Nat.cast_pos.mpr (NumberField.classNumber_pos E)) (NumberField.Units.regulator_pos E)
  have hchain : (1 / 6) / (Real.sqrt (D : ℝ) * (1 - β₁)) ≤
      2 * C + 112 / R₀ := by
    have h2 : (1 / 6) * ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) /
        (Real.sqrt (D : ℝ) * (1 - β₁)) ≤
        (2 * C + 112 / R₀) *
          ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) :=
      calc (1 / 6) * ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) /
              (Real.sqrt (D : ℝ) * (1 - β₁))
          = (2 / 3) * ((NumberField.classNumber E : ℝ) * NumberField.Units.regulator E) /
              Real.sqrt (D : ℝ) * ((1 / 4) / (1 - β₁)) := by
              field_simp [hsD_pos.ne', (sub_pos.mpr hβ1).ne']; ring
        _ ≤ L * ((1 / 4) / (1 - β₁)) :=
            mul_le_mul_of_nonneg_right hL_ge (div_nonneg (by norm_num) (sub_pos.mpr hβ1).le)
        _ ≤ _ := hkey
    exact le_of_mul_le_mul_right (by simpa [div_mul_eq_mul_div, mul_comm (1 / 6)] using h2) hhR_pos
  have hC_pos : 0 < 2 * C + 112 / R₀ := by
    have := hC_pos₀; have := hR₀_pos; positivity
  have hfinal : ((1 / 6) / (2 * C + 112 / R₀)) / Real.sqrt (D : ℝ) ≤
      1 - β₁ := by
    rw [div_div, div_le_iff₀ (mul_pos hC_pos hsD_pos)]
    linarith [(div_le_iff₀ (mul_pos hsD_pos (sub_pos.mpr hβ1))).mp hchain]
  exact (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hsD_pos.le).trans
    hfinal

end StarkQuadraticBound

end TauCeti.LFunctions
