module

public import PaperLib.NumberTheory.ZetaValue.ShintaniConeZeta

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Dirichlet Series Identification for the 2D Shintani Cone Zeta Function

This module identifies the Mellin-regularized analytic continuation
`PaperLib.NumberTheory.shintaniConeZeta α β` on the real half-line $\sigma > 1$ with the double
Dirichlet series
$$\sum_{p = 1}^{\infty} \sum_{q = 0}^{\infty}
  \bigl((p + q\alpha)(p + q\beta)\bigr)^{-\sigma},$$
completing the analytic-continuation bridge for the Shintani–Zagier decomposition of real
quadratic Dedekind zeta functions.

## Main results

- `PaperLib.NumberTheory.shintaniConeZeta_eq_tsum_of_real_gt_one`: for $\alpha, \beta > 0$ and
  real $\sigma > 1$, `shintaniConeZeta α β (σ : ℂ)` equals the double Dirichlet series
  $\sum_{p=0}^{\infty} \sum_{q=0}^{\infty} (((p + 1) + q\alpha)((p + 1) + q\beta))^{-\sigma}$.

## References

- T. Shintani, *On evaluation of zeta functions of totally real algebraic number fields at
  non-positive integers*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. **23** (1976), 393–417,
  DOI `10.15083/00039702`, zbMATH `0349.12007`.
- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, DOI `10.5169/seals-48175`,
  zbMATH `0327.12008`.
-/

public section

open Complex Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PaperLib.NumberTheory

/-! ### 4. Agreement with the Double Dirichlet Series for Real $\sigma > 1$ -/

private lemma integral_Ioo_rpow_eq {r : ℝ} (hr : -1 < r) :
    ∫ x in Ioo (0 : ℝ) 1, x ^ r = 1 / (r + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

private lemma coneKernel_eq_div (a b t x : ℝ) :
    coneKernel a b t x =
      phiMinus (t * (1 + x)) * phiPlus (t * (a + b * x)) / ((1 + x) * (a + b * x)) := rfl

private lemma coneKernel_split_two (α β t x : ℝ) :
    coneKernel α β t x =
      coneKernelZero α t + coneKernelDerivZero α β 1 t * x + coneKernelRemX α β 2 t x := by
  have h : coneKernelRemX α β 2 t x =
      coneKernel α β t x -
        ∑ m ∈ Finset.range 2, coneKernelDerivZero α β m t / (m.factorial : ℝ) * x ^ m := rfl
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coneKernelDerivZero_zero,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, mul_one]
  ring

private lemma coneKernel_split_five (α β t x : ℝ) :
    coneKernel α β t x =
      (∑ k : Fin 5, coneCoeffZero α k * t ^ (k : ℕ)) +
      (∑ k : Fin 5, coneCoeffDerivZero α β k 1 * t ^ (k : ℕ)) * x +
      (∑ k : Fin 5, coneCoeffRem α β k 2 x * t ^ (k : ℕ)) +
      coneRemZero α 5 t +
      coneRemDerivZero α β 5 1 t * x +
      coneRemBoth α β 5 2 t x := by
  have h1 : coneRemBoth α β 5 2 t x =
      coneKernelRemX α β 2 t x - ∑ k ∈ Finset.range 5, coneCoeffRem α β k 2 x * t ^ k := rfl
  have h2 : coneRemZero α 5 t =
      coneKernelZero α t - ∑ k ∈ Finset.range 5, coneCoeffZero α k * t ^ k := rfl
  have h3 : coneRemDerivZero α β 5 1 t =
      coneKernelDerivZero α β 1 t -
        ∑ k ∈ Finset.range 5, coneCoeffDerivZero α β k 1 * t ^ k := rfl
  rw [h1, h2, h3, coneKernel_split_two α β t x]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_five,
    Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl]
  ring

private lemma shintaniHalf_eq_integral_of_real_gt_one {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 1 < σ) :
    shintaniHalf α β (σ : ℂ) =
      ((σ ^ 2 * (σ + 1) ^ 2 *
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
          coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) : ℝ) : ℂ) := by
  have hσ0 : σ ≠ 0 := by linarith
  have hσ1 : σ + 1 ≠ 0 := by linarith
  have h2m2 : 2 * σ - 2 ≠ 0 := by linarith
  have h2m1 : 2 * σ - 1 ≠ 0 := by linarith
  have h2p1 : 2 * σ + 1 ≠ 0 := by linarith
  -- Convert all complex integrals in shintaniHalf α β (σ : ℂ) to real integrals
  have hc_Ioo : ∀ (f : ℝ → ℝ) (r : ℝ),
      ∫ x in Ioo (0 : ℝ) 1, (f x : ℂ) * (x : ℂ) ^ (r : ℂ) =
        ((∫ x in Ioo (0 : ℝ) 1, f x * x ^ r : ℝ) : ℂ) := by
    intro f r
    have heq : EqOn (fun x : ℝ ↦ (f x : ℂ) * (x : ℂ) ^ (r : ℂ))
        (fun x : ℝ ↦ ((f x * x ^ r : ℝ) : ℂ)) (Ioo 0 1) := fun x hx ↦ by
      dsimp only
      rw [← Complex.ofReal_cpow hx.1.le r, ← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo heq]
    exact integral_ofReal (f := fun x ↦ f x * x ^ r)
  have hc_Ioi : ∀ (f : ℝ → ℝ) (r : ℝ),
      ∫ t in Ioi (1 : ℝ), (f t : ℂ) * (t : ℂ) ^ (r : ℂ) =
        ((∫ t in Ioi (1 : ℝ), f t * t ^ r : ℝ) : ℂ) := by
    intro f r
    have heq : EqOn (fun t : ℝ ↦ (f t : ℂ) * (t : ℂ) ^ (r : ℂ))
        (fun t : ℝ ↦ ((f t * t ^ r : ℝ) : ℂ)) (Ioi 1) := fun t ht ↦ by
      dsimp only
      rw [← Complex.ofReal_cpow (lt_trans zero_lt_one ht).le r, ← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    exact integral_ofReal (f := fun t ↦ f t * t ^ r)
  have hc_prod : ∀ (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
      (hSpos : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2) (f : ℝ × ℝ → ℝ),
      ∫ p in S, (f p : ℂ) * (p.1 : ℂ) ^ ((2 * σ - 3 : ℝ) : ℂ) *
          (p.2 : ℂ) ^ ((σ - 1 : ℝ) : ℂ) =
        ((∫ p in S, f p * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) : ℝ) : ℂ) := by
    intro S hS hSpos f
    have heq : EqOn (fun p : ℝ × ℝ ↦ (f p : ℂ) * (p.1 : ℂ) ^ ((2 * σ - 3 : ℝ) : ℂ) *
        (p.2 : ℂ) ^ ((σ - 1 : ℝ) : ℂ))
        (fun p : ℝ × ℝ ↦ ((f p * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) : ℝ) : ℂ)) S := by
      intro p hp
      dsimp only
      rw [← Complex.ofReal_cpow (hSpos p hp).1, ← Complex.ofReal_cpow (hSpos p hp).2]
      push_cast; rfl
    rw [setIntegral_congr_fun hS heq]
    exact integral_ofReal (f := fun p : ℝ × ℝ ↦ f p * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))
  have hcast : shintaniHalf α β (σ : ℂ) =
      ((coneCoeffZero α 0 * σ * (σ + 1) ^ 2 / (2 * σ - 2) +
        coneCoeffZero α 1 * σ * (σ + 1) ^ 2 / (2 * σ - 1) +
        coneCoeffZero α 2 * (σ + 1) ^ 2 / 2 +
        coneCoeffZero α 3 * σ * (σ + 1) ^ 2 / (2 * σ + 1) +
        coneCoeffZero α 4 * σ * (σ + 1) / 2 +
        coneCoeffDerivZero α β 0 1 * σ ^ 2 * (σ + 1) / (2 * σ - 2) +
        coneCoeffDerivZero α β 1 1 * σ ^ 2 * (σ + 1) / (2 * σ - 1) +
        coneCoeffDerivZero α β 2 1 * σ * (σ + 1) / 2 +
        coneCoeffDerivZero α β 3 1 * σ ^ 2 * (σ + 1) / (2 * σ + 1) +
        coneCoeffDerivZero α β 4 1 * σ ^ 2 / 2 +
        σ ^ 2 * (σ + 1) ^ 2 / (2 * σ - 2) *
          (∫ x in Ioo (0 : ℝ) 1, coneCoeffRem α β 0 2 x * x ^ (σ - 1)) +
        σ ^ 2 * (σ + 1) ^ 2 / (2 * σ - 1) *
          (∫ x in Ioo (0 : ℝ) 1, coneCoeffRem α β 1 2 x * x ^ (σ - 1)) +
        σ * (σ + 1) ^ 2 / 2 *
          (∫ x in Ioo (0 : ℝ) 1, coneCoeffRem α β 2 2 x * x ^ (σ - 1)) +
        σ ^ 2 * (σ + 1) / 2 *
          (∫ x in Ioo (0 : ℝ) 1, coneCoeffRem α β 4 2 x * x ^ (σ - 1)) +
        σ * (σ + 1) ^ 2 *
          ((∫ t in Ioo (0 : ℝ) 1, coneRemZero α 5 t * t ^ (2 * σ - 3)) +
           (∫ t in Ioi (1 : ℝ), coneKernelZero α t * t ^ (2 * σ - 3))) +
        σ ^ 2 * (σ + 1) *
          ((∫ t in Ioo (0 : ℝ) 1, coneRemDerivZero α β 5 1 t * t ^ (2 * σ - 3)) +
           (∫ t in Ioi (1 : ℝ), coneKernelDerivZero α β 1 t * t ^ (2 * σ - 3))) +
        σ ^ 2 * (σ + 1) ^ 2 *
          ((∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
              coneRemBoth α β 5 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1)) +
           (∫ p in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
              coneKernelRemX α β 2 p.1 p.2 *
                p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))) : ℝ) : ℂ) := by
    rw [shintaniHalf_def]
    have h1 : (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) := by push_cast; rfl
    have h2 : 2 * (σ : ℂ) - 3 = ((2 * σ - 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2]
    simp only [hc_Ioo, hc_Ioi,
      hc_prod (Ioo 0 1 ×ˢ Ioo 0 1) (measurableSet_Ioo.prod measurableSet_Ioo)
        (fun p hp ↦ ⟨hp.1.1.le, hp.2.1.le⟩),
      hc_prod (Ioi 1 ×ˢ Ioo 0 1) (measurableSet_Ioi.prod measurableSet_Ioo)
        (fun p hp ↦ ⟨(lt_trans zero_lt_one hp.1).le, hp.2.1.le⟩)]
    push_cast; rfl
  rw [hcast]
  congr 1
  -- Now prove the real-valued recombination identity!
  have hrpow_t : ∀ k : Fin 5,
      IntegrableOn (fun t : ℝ ↦ t ^ (2 * σ - 3 + (k : ℕ))) (Ioo 0 1) :=
    fun k ↦ (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by
      have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _; linarith)
  have hrpow_x1 : IntegrableOn (fun x : ℝ ↦ x ^ (σ - 1)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hrpow_x2 : IntegrableOn (fun x : ℝ ↦ x ^ σ) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  obtain ⟨Cr, hCr, hr⟩ := abs_coneRem_bounds hα hβ 5 2
  obtain ⟨Ce, hCe, he⟩ := abs_coneKernel_expDecay hα hβ 2
  have hint_coeffRem : ∀ k : Fin 5,
      IntegrableOn (fun x : ℝ ↦ coneCoeffRem α β k 2 x * x ^ (σ - 1)) (Ioo 0 1) := by
    intro k
    obtain ⟨Ck, hCk, hk⟩ := abs_coneCoeffRem_le hα hβ k 2
    have hdom : IntegrableOn (fun x : ℝ ↦ Ck * x ^ (σ + 1)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul Ck
    refine hdom.mono' (((continuousOn_coneCoeffRem hα hβ k 2).aestronglyMeasurable
      measurableSet_Ioo).mul (hrpow_x1.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
    calc |coneCoeffRem α β k 2 x| * x ^ (σ - 1) ≤ (Ck * x ^ 2) * x ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (hk x (Ioo_subset_Icc_self hx)) (Real.rpow_nonneg hx.1.le _)
      _ = Ck * (x ^ (2 : ℝ) * x ^ (σ - 1)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = Ck * x ^ (σ + 1) := by rw [← Real.rpow_add hx.1]; congr 2; ring
  have hint_rem0 :
      IntegrableOn (fun t : ℝ ↦ coneRemZero α 5 t * t ^ (2 * σ - 3)) (Ioo 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ Cr * t ^ (2 * σ + 2)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul Cr
    refine hdom.mono'
      ((((continuousOn_coneRemZero α 5).mono Ioo_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioo).mul
        (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith : -1 < 2 * σ - 3)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    calc |coneRemZero α 5 t| * t ^ (2 * σ - 3) ≤ (Cr * t ^ 5) * t ^ (2 * σ - 3) :=
          mul_le_mul_of_nonneg_right (hr t (Ioo_subset_Icc_self ht) 0 ⟨le_rfl, zero_le_one⟩).1
            (Real.rpow_nonneg ht.1.le _)
      _ = Cr * (t ^ (5 : ℝ) * t ^ (2 * σ - 3)) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = Cr * t ^ (2 * σ + 2) := by rw [← Real.rpow_add ht.1]; congr 2; ring
  have hint_rem1 :
      IntegrableOn (fun t : ℝ ↦ coneRemDerivZero α β 5 1 t * t ^ (2 * σ - 3)) (Ioo 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ Cr * t ^ (2 * σ + 2)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul Cr
    refine hdom.mono'
      ((((continuousOn_coneRemDerivZero hα β 5 1).mono
        Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo).mul
        (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith : -1 < 2 * σ - 3)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    calc |coneRemDerivZero α β 5 1 t| * t ^ (2 * σ - 3) ≤ (Cr * t ^ 5) * t ^ (2 * σ - 3) :=
          mul_le_mul_of_nonneg_right
            ((hr t (Ioo_subset_Icc_self ht) 0 ⟨le_rfl, zero_le_one⟩).2.1 1 (by decide))
            (Real.rpow_nonneg ht.1.le _)
      _ = Cr * (t ^ (5 : ℝ) * t ^ (2 * σ - 3)) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = Cr * t ^ (2 * σ + 2) := by rw [← Real.rpow_add ht.1]; congr 2; ring
  obtain ⟨Ke, hKe, hKebd⟩ := rpow_mul_exp_neg_le (2 * σ + 3) (by linarith)
  have hint_ker0 :
      IntegrableOn (fun t : ℝ ↦ coneKernelZero α t * t ^ (2 * σ - 3)) (Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (Ce * Ke) * Real.exp (-(1 / 2) * t)) (Ioi 1) :=
      (exp_neg_integrableOn_Ioi 1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine hdom.mono' ((((continuousOn_coneKernelZero α).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi).mul
      ((ContinuousOn.rpow_const (continuousOn_id (s := Ioi (1 : ℝ))) fun t ht ↦
        Or.inl (lt_trans zero_lt_one ht).ne').aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    calc |coneKernelZero α t| * t ^ (2 * σ - 3)
        ≤ (Ce * t ^ (2 + 2) * Real.exp (-t)) * t ^ (2 * σ - 3) :=
          mul_le_mul_of_nonneg_right (he t ht.le 0 ⟨le_rfl, zero_le_one⟩).1
            (Real.rpow_nonneg ht0.le _)
      _ ≤ (Ce * t ^ 6 * Real.exp (-t)) * t ^ (2 * σ - 3) := by
          have ht46 : t ^ (2 + 2) ≤ t ^ 6 := pow_le_pow_right₀ ht.le (by decide)
          have hnn : 0 ≤ t ^ (2 * σ - 3) := Real.rpow_nonneg ht0.le _
          gcongr
      _ = Ce * ((t ^ (6 : ℝ) * t ^ (2 * σ - 3)) * Real.exp (-t)) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = Ce * (t ^ (2 * σ + 3) * Real.exp (-t)) := by rw [← Real.rpow_add ht0]; congr 3; ring
      _ ≤ Ce * (Ke * Real.exp (-(1 / 2) * t)) := mul_le_mul_of_nonneg_left (hKebd t ht.le) hCe
      _ = (Ce * Ke) * Real.exp (-(1 / 2) * t) := by ring
  have hint_ker1 :
      IntegrableOn (fun t : ℝ ↦ coneKernelDerivZero α β 1 t * t ^ (2 * σ - 3)) (Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (Ce * Ke) * Real.exp (-(1 / 2) * t)) (Ioi 1) :=
      (exp_neg_integrableOn_Ioi 1 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine hdom.mono' ((((continuousOn_coneKernelDerivZero hα β 1).mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi).mul
      ((ContinuousOn.rpow_const (continuousOn_id (s := Ioi (1 : ℝ))) fun t ht ↦
        Or.inl (lt_trans zero_lt_one ht).ne').aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    calc |coneKernelDerivZero α β 1 t| * t ^ (2 * σ - 3)
        ≤ (Ce * t ^ (2 + 2) * Real.exp (-t)) * t ^ (2 * σ - 3) :=
          mul_le_mul_of_nonneg_right ((he t ht.le 0 ⟨le_rfl, zero_le_one⟩).2.1 1 (by decide))
            (Real.rpow_nonneg ht0.le _)
      _ ≤ (Ce * t ^ 6 * Real.exp (-t)) * t ^ (2 * σ - 3) := by
          have ht46 : t ^ (2 + 2) ≤ t ^ 6 := pow_le_pow_right₀ ht.le (by decide)
          have hnn : 0 ≤ t ^ (2 * σ - 3) := Real.rpow_nonneg ht0.le _
          gcongr
      _ = Ce * ((t ^ (6 : ℝ) * t ^ (2 * σ - 3)) * Real.exp (-t)) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = Ce * (t ^ (2 * σ + 3) * Real.exp (-t)) := by rw [← Real.rpow_add ht0]; congr 3; ring
      _ ≤ Ce * (Ke * Real.exp (-(1 / 2) * t)) := mul_le_mul_of_nonneg_left (hKebd t ht.le) hCe
      _ = (Ce * Ke) * Real.exp (-(1 / 2) * t) := by ring
  have hint_both : IntegrableOn
      (fun p : ℝ × ℝ ↦ coneRemBoth α β 5 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))
      (Ioo 0 1 ×ˢ Ioo 0 1) := by
    have hdom : IntegrableOn (fun p : ℝ × ℝ ↦ Cr * (p.1 ^ (2 * σ + 2) * p.2 ^ (σ + 1)))
        (Ioo 0 1 ×ˢ Ioo 0 1) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).mul_prod
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith))).const_mul Cr
    refine hdom.mono' (((((continuousOn_coneRemBoth hα hβ 5 2).mono
        (prod_mono Ioo_subset_Ioi_self Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo)).mul
      ((ContinuousOn.rpow_const (continuousOn_fst (s := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
        fun p hp ↦ Or.inl hp.1.1.ne').aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo))).mul
      ((ContinuousOn.rpow_const (continuousOn_snd (s := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1))
        fun p hp ↦ Or.inl hp.2.1.ne').aestronglyMeasurable
        (measurableSet_Ioo.prod measurableSet_Ioo))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp.1.1 _),
      abs_of_pos (Real.rpow_pos_of_pos hp.2.1 _)]
    calc |coneRemBoth α β 5 2 p.1 p.2| * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1)
        ≤ (Cr * p.1 ^ 5 * p.2 ^ 2) * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hr p.1 (Ioo_subset_Icc_self hp.1) p.2 (Ioo_subset_Icc_self hp.2)).2.2
            (Real.rpow_nonneg hp.1.1.le _)) (Real.rpow_nonneg hp.2.1.le _)
      _ = Cr * ((p.1 ^ (5 : ℝ) * p.1 ^ (2 * σ - 3)) * (p.2 ^ (2 : ℝ) * p.2 ^ (σ - 1))) := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast]; ring
      _ = Cr * (p.1 ^ (2 * σ + 2) * p.2 ^ (σ + 1)) := by
          rw [← Real.rpow_add hp.1.1, ← Real.rpow_add hp.2.1]
          congr 2 <;> congr 1 <;> ring
  have hint_remX : IntegrableOn
      (fun p : ℝ × ℝ ↦ coneKernelRemX α β 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))
      (Ioi 1 ×ˢ Ioo 0 1) := by
    have hdom : IntegrableOn
        (fun p : ℝ × ℝ ↦ (Ce * Ke) * (Real.exp (-(1 / 2) * p.1) * p.2 ^ (σ + 1)))
        (Ioi 1 ×ˢ Ioo 0 1) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ((exp_neg_integrableOn_Ioi 1 (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith))).const_mul _
    refine hdom.mono' (((((continuousOn_coneKernelRemX hα hβ 2).mono
        (prod_mono (Ioi_subset_Ioi zero_le_one) Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioo)).mul
      ((ContinuousOn.rpow_const (continuousOn_fst (s := Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1))
        fun p hp ↦ Or.inl (lt_trans zero_lt_one hp.1).ne').aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioo))).mul
      ((ContinuousOn.rpow_const (continuousOn_snd (s := Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1))
        fun p hp ↦ Or.inl hp.2.1.ne').aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioo))) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have ht0 : 0 < p.1 := lt_trans zero_lt_one hp.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      abs_of_pos (Real.rpow_pos_of_pos hp.2.1 _)]
    calc |coneKernelRemX α β 2 p.1 p.2| * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1)
        ≤ (Ce * p.1 ^ (2 + 2) * Real.exp (-p.1) * p.2 ^ 2) *
            p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (he p.1 hp.1.le p.2 (Ioo_subset_Icc_self hp.2)).2.2
            (Real.rpow_nonneg ht0.le _)) (Real.rpow_nonneg hp.2.1.le _)
      _ ≤ (Ce * p.1 ^ 6 * Real.exp (-p.1) * p.2 ^ 2) *
            p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) := by
          have ht46 : p.1 ^ (2 + 2) ≤ p.1 ^ 6 := pow_le_pow_right₀ hp.1.le (by decide)
          have hnn1 : 0 ≤ p.1 ^ (2 * σ - 3) := Real.rpow_nonneg ht0.le _
          have hnn2 : 0 ≤ p.2 ^ (σ - 1) := Real.rpow_nonneg hp.2.1.le _
          gcongr
      _ = Ce * (((p.1 ^ (6 : ℝ) * p.1 ^ (2 * σ - 3)) * Real.exp (-p.1)) *
          (p.2 ^ (2 : ℝ) * p.2 ^ (σ - 1))) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, Real.rpow_natCast]; ring
      _ = Ce * ((p.1 ^ (2 * σ + 3) * Real.exp (-p.1)) * p.2 ^ (σ + 1)) := by
          rw [← Real.rpow_add ht0, ← Real.rpow_add hp.2.1]
          congr 2
          · congr 2; ring
          · congr 1; ring
      _ ≤ Ce * ((Ke * Real.exp (-(1 / 2) * p.1)) * p.2 ^ (σ + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hKebd p.1 hp.1.le)
            (Real.rpow_nonneg hp.2.1.le _)) hCe
      _ = (Ce * Ke) * (Real.exp (-(1 / 2) * p.1) * p.2 ^ (σ + 1)) := by ring
  -- Recombine the integral on Ioo 0 1 ×ˢ Ioo 0 1
  have hIoo_prod : ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) =
      (∑ k : Fin 5, coneCoeffZero α k / ((2 * σ - 2 + (k : ℕ)) * σ)) +
      (∑ k : Fin 5, coneCoeffDerivZero α β k 1 / ((2 * σ - 2 + (k : ℕ)) * (σ + 1))) +
      (∑ k : Fin 5, (1 / (2 * σ - 2 + (k : ℕ))) *
        ∫ x in Ioo (0 : ℝ) 1, coneCoeffRem α β k 2 x * x ^ (σ - 1)) +
      (1 / σ) * (∫ t in Ioo (0 : ℝ) 1, coneRemZero α 5 t * t ^ (2 * σ - 3)) +
      (1 / (σ + 1)) * (∫ t in Ioo (0 : ℝ) 1, coneRemDerivZero α β 5 1 t * t ^ (2 * σ - 3)) +
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        coneRemBoth α β 5 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) := by
    let S1 := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    have hsplit : ∀ p ∈ S1, coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) =
        (∑ k : Fin 5, (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1)) +
        (∑ k : Fin 5, (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ σ) +
        (∑ k : Fin 5,
          p.1 ^ (2 * σ - 3 + (k : ℕ)) * (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1))) +
        (coneRemZero α 5 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1) +
        (coneRemDerivZero α β 5 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ +
        coneRemBoth α β 5 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) := by
      intro p hp
      have hp1 : ∀ k : Fin 5,
          p.1 ^ (2 * σ - 3 + (k : ℕ)) = p.1 ^ (k : ℕ) * p.1 ^ (2 * σ - 3) := by
        intro k; rw [Real.rpow_add hp.1.1, Real.rpow_natCast, mul_comm]
      have hp2 : p.2 ^ σ = p.2 * p.2 ^ (σ - 1) := by
        nth_rw 1 [show σ = 1 + (σ - 1) by ring]
        rw [Real.rpow_add hp.2.1, Real.rpow_one]
      simp_rw [hp1, hp2]
      rw [coneKernel_split_five α β p.1 p.2]
      simp only [Fin.sum_univ_five]
      ring
    have hi1 : ∀ k : Fin 5, IntegrableOn
        (fun p : ℝ × ℝ ↦ (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) *
          p.2 ^ (σ - 1)) S1 := by
      intro k; rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ((hrpow_t k).const_mul _).mul_prod hrpow_x1
    have hi2 : ∀ k : Fin 5, IntegrableOn
        (fun p : ℝ × ℝ ↦ (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) *
          p.2 ^ σ) S1 := by
      intro k; rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ((hrpow_t k).const_mul _).mul_prod hrpow_x2
    have hi3 : ∀ k : Fin 5, IntegrableOn
        (fun p : ℝ × ℝ ↦ p.1 ^ (2 * σ - 3 + (k : ℕ)) *
          (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1))) S1 := by
      intro k; rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (hrpow_t k).mul_prod (hint_coeffRem k)
    have hi4 : IntegrableOn
        (fun p : ℝ × ℝ ↦
          (coneRemZero α 5 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1)) S1 := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hint_rem0.mul_prod hrpow_x1
    have hi5 : IntegrableOn
        (fun p : ℝ × ℝ ↦
          (coneRemDerivZero α β 5 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ) S1 := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hint_rem1.mul_prod hrpow_x2
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hsplit]
    have hsum1 : IntegrableOn (fun p : ℝ × ℝ ↦
        ∑ k : Fin 5, (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1)) S1 :=
      integrable_finsetSum _ fun k _ ↦ hi1 k
    have hsum2 : IntegrableOn (fun p : ℝ × ℝ ↦
        ∑ k : Fin 5, (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) *
          p.2 ^ σ) S1 :=
      integrable_finsetSum _ fun k _ ↦ hi2 k
    have hsum3 : IntegrableOn (fun p : ℝ × ℝ ↦
        ∑ k : Fin 5, p.1 ^ (2 * σ - 3 + (k : ℕ)) *
          (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1))) S1 :=
      integrable_finsetSum _ fun k _ ↦ hi3 k
    have hs12 : IntegrableOn (fun p : ℝ × ℝ ↦
        (∑ k : Fin 5, (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1)) +
        (∑ k : Fin 5,
          (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ σ)) S1 :=
      hsum1.add hsum2
    have hs123 : IntegrableOn (fun p : ℝ × ℝ ↦
        (∑ k : Fin 5, (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1)) +
        (∑ k : Fin 5, (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ σ) +
        (∑ k : Fin 5, p.1 ^ (2 * σ - 3 + (k : ℕ)) *
          (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1)))) S1 :=
      hs12.add hsum3
    have hs1234 : IntegrableOn (fun p : ℝ × ℝ ↦
        (∑ k : Fin 5, (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1)) +
        (∑ k : Fin 5, (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ σ) +
        (∑ k : Fin 5, p.1 ^ (2 * σ - 3 + (k : ℕ)) *
          (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1))) +
        (coneRemZero α 5 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1)) S1 :=
      hs123.add hi4
    have hs12345 : IntegrableOn (fun p : ℝ × ℝ ↦
        (∑ k : Fin 5, (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1)) +
        (∑ k : Fin 5, (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ σ) +
        (∑ k : Fin 5, p.1 ^ (2 * σ - 3 + (k : ℕ)) *
          (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1))) +
        (coneRemZero α 5 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1) +
        (coneRemDerivZero α β 5 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ) S1 :=
      hs1234.add hi5
    rw [integral_add hs12345 hint_both, integral_add hs1234 hi5, integral_add hs123 hi4,
      integral_add hs12 hsum3, integral_add hsum1 hsum2,
      integral_finsetSum _ fun k _ ↦ hi1 k,
      integral_finsetSum _ fun k _ ↦ hi2 k,
      integral_finsetSum _ fun k _ ↦ hi3 k]
    have hmprod : ∀ (f g : ℝ → ℝ),
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, f p.1 * g p.2 =
          (∫ t in Ioo (0 : ℝ) 1, f t) * (∫ x in Ioo (0 : ℝ) 1, g x) := by
      intro f g; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact integral_prod_mul f g
    have h1eq : ∀ k : Fin 5,
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1) =
        (coneCoeffZero α k * ∫ t in Ioo (0 : ℝ) 1, t ^ (2 * σ - 3 + (k : ℕ))) *
          ∫ x in Ioo (0 : ℝ) 1, x ^ (σ - 1) := fun k ↦ by
      rw [hmprod (fun t ↦ coneCoeffZero α k * t ^ (2 * σ - 3 + (k : ℕ)))
        (fun x ↦ x ^ (σ - 1)), integral_const_mul]
    have h2eq : ∀ k : Fin 5,
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ σ =
        (coneCoeffDerivZero α β k 1 * ∫ t in Ioo (0 : ℝ) 1, t ^ (2 * σ - 3 + (k : ℕ))) *
          ∫ x in Ioo (0 : ℝ) 1, x ^ σ := fun k ↦ by
      rw [hmprod (fun t ↦ coneCoeffDerivZero α β k 1 * t ^ (2 * σ - 3 + (k : ℕ)))
        (fun x ↦ x ^ σ), integral_const_mul]
    have h3eq : ∀ k : Fin 5,
        ∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          p.1 ^ (2 * σ - 3 + (k : ℕ)) * (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1)) =
        (∫ t in Ioo (0 : ℝ) 1, t ^ (2 * σ - 3 + (k : ℕ))) *
          ∫ x in Ioo (0 : ℝ) 1, coneCoeffRem α β k 2 x * x ^ (σ - 1) := fun k ↦
      hmprod (fun t ↦ t ^ (2 * σ - 3 + (k : ℕ)))
        (fun x ↦ coneCoeffRem α β k 2 x * x ^ (σ - 1))
    dsimp only [S1]
    simp_rw [h1eq, h2eq, h3eq]
    rw [hmprod (fun t ↦ coneRemZero α 5 t * t ^ (2 * σ - 3)) (fun x ↦ x ^ (σ - 1)),
      hmprod (fun t ↦ coneRemDerivZero α β 5 1 t * t ^ (2 * σ - 3)) (fun x ↦ x ^ σ)]
    have hix1 : ∫ x in Ioo (0 : ℝ) 1, x ^ (σ - 1) = 1 / σ := by
      simpa [sub_add_cancel] using integral_Ioo_rpow_eq (by linarith : -1 < σ - 1)
    have hix2 : ∫ x in Ioo (0 : ℝ) 1, x ^ σ = 1 / (σ + 1) :=
      integral_Ioo_rpow_eq (by linarith : -1 < σ)
    have hit : ∀ k : Fin 5, ∫ t in Ioo (0 : ℝ) 1, t ^ (2 * σ - 3 + (k : ℕ)) =
        1 / (2 * σ - 2 + (k : ℕ)) := fun k ↦ by
      have h := integral_Ioo_rpow_eq (r := 2 * σ - 3 + (k : ℕ))
        (by have : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _; linarith)
      rw [h]; congr 1; ring
    simp_rw [hix1, hix2, hit]
    have hs1 : ∑ k : Fin 5, coneCoeffZero α k * (1 / (2 * σ - 2 + (k : ℕ))) * (1 / σ) =
        ∑ k : Fin 5, coneCoeffZero α k / ((2 * σ - 2 + (k : ℕ)) * σ) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
        field_simp [show (2 * σ - 2 + (k : ℕ)) ≠ 0 by linarith, show σ ≠ 0 by linarith]
    have hs2 : ∑ k : Fin 5, coneCoeffDerivZero α β k 1 * (1 / (2 * σ - 2 + (k : ℕ))) *
          (1 / (σ + 1)) =
        ∑ k : Fin 5, coneCoeffDerivZero α β k 1 / ((2 * σ - 2 + (k : ℕ)) * (σ + 1)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
        field_simp [show (2 * σ - 2 + (k : ℕ)) ≠ 0 by linarith, show σ + 1 ≠ 0 by linarith]
    have hs3 : ∑ k : Fin 5, (1 / (2 * σ - 2 + (k : ℕ))) *
          ∫ x in Ioo (0 : ℝ) 1, coneCoeffRem α β k 2 x * x ^ (σ - 1) =
        ∑ k : Fin 5, (∫ x in Ioo (0 : ℝ) 1, coneCoeffRem α β k 2 x * x ^ (σ - 1)) /
          (2 * σ - 2 + (k : ℕ)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hs1, hs2, hs3]
    ring
  -- Recombine the integral on Ioi 1 ×ˢ Ioo 0 1
  have hIoi_prod : ∫ p in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) =
      (1 / σ) * (∫ t in Ioi (1 : ℝ), coneKernelZero α t * t ^ (2 * σ - 3)) +
      (1 / (σ + 1)) * (∫ t in Ioi (1 : ℝ), coneKernelDerivZero α β 1 t * t ^ (2 * σ - 3)) +
      ∫ p in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
        coneKernelRemX α β 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) := by
    let S2 := Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1
    have hsplit : ∀ p ∈ S2, coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) =
        (coneKernelZero α p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1) +
        (coneKernelDerivZero α β 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ +
        coneKernelRemX α β 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) := by
      intro p hp
      have hp2 : p.2 ^ σ = p.2 * p.2 ^ (σ - 1) := by
        nth_rw 1 [show σ = 1 + (σ - 1) by ring]
        rw [Real.rpow_add hp.2.1, Real.rpow_one]
      rw [hp2, coneKernel_split_two α β p.1 p.2]; ring
    have hi4 : IntegrableOn
        (fun p : ℝ × ℝ ↦
          (coneKernelZero α p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1)) S2 := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hint_ker0.mul_prod hrpow_x1
    have hi5 : IntegrableOn
        (fun p : ℝ × ℝ ↦
          (coneKernelDerivZero α β 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ) S2 := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hint_ker1.mul_prod hrpow_x2
    have hi45 : IntegrableOn (fun p : ℝ × ℝ ↦
        (coneKernelZero α p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1) +
        (coneKernelDerivZero α β 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ) S2 :=
      hi4.add hi5
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hsplit,
      integral_add hi45 hint_remX, integral_add hi4 hi5]
    have hmprod : ∀ (f g : ℝ → ℝ),
        ∫ p in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1, f p.1 * g p.2 =
          (∫ t in Ioi (1 : ℝ), f t) * (∫ x in Ioo (0 : ℝ) 1, g x) := by
      intro f g; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact integral_prod_mul f g
    rw [hmprod (fun t ↦ coneKernelZero α t * t ^ (2 * σ - 3)) (fun x ↦ x ^ (σ - 1)),
      hmprod (fun t ↦ coneKernelDerivZero α β 1 t * t ^ (2 * σ - 3)) (fun x ↦ x ^ σ)]
    have hix1 : ∫ x in Ioo (0 : ℝ) 1, x ^ (σ - 1) = 1 / σ := by
      simpa [sub_add_cancel] using integral_Ioo_rpow_eq (by linarith : -1 < σ - 1)
    have hix2 : ∫ x in Ioo (0 : ℝ) 1, x ^ σ = 1 / (σ + 1) :=
      integral_Ioo_rpow_eq (by linarith : -1 < σ)
    rw [hix1, hix2]; ring
  -- Combine Ioo 0 1 ×ˢ Ioo 0 1 and Ioi 1 ×ˢ Ioo 0 1 into Ioi 0 ×ˢ Ioo 0 1
  have hIoi0_split : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) =
      (∫ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1)) +
      (∫ p in Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
        coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1)) := by
    have hdisj : Disjoint (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
        (Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
      Set.disjoint_left.mpr fun p hp1 hp2 ↦ not_lt.mpr hp1.1.2.le hp2.1
    have hae : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∪ (Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (t := ({(1 : ℝ)} ×ˢ Ioo (0 : ℝ) 1)) ?_ ?_,
        measure_mono_null (t := ∅) ?_ measure_empty⟩
      · intro p hp
        rcases hp with ⟨⟨hp1, hp2⟩, hnot⟩
        refine ⟨?_, hp2⟩
        simp only [mem_singleton_iff]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot (Or.inl ⟨⟨hp1, hlt⟩, hp2⟩)
        · exact hnot (Or.inr ⟨hgt, hp2⟩)
      · rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
      · intro p hp
        rcases hp with ⟨hmem, hnot⟩
        exfalso; apply hnot
        rcases hmem with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · exact ⟨hp1.1, hp2⟩
        · exact ⟨lt_trans zero_lt_one hp1, hp2⟩
    have hint1 : IntegrableOn
        (fun p : ℝ × ℝ ↦ coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))
        (Ioo 0 1 ×ˢ Ioo 0 1) := by
      have hsplit : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
          coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) =
          (∑ k : Fin 5, (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1)) +
          (∑ k : Fin 5,
            (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ σ) +
          (∑ k : Fin 5,
            p.1 ^ (2 * σ - 3 + (k : ℕ)) * (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1))) +
          (coneRemZero α 5 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1) +
          (coneRemDerivZero α β 5 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ +
          coneRemBoth α β 5 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) := by
        intro p hp
        have hp1 : ∀ k : Fin 5,
            p.1 ^ (2 * σ - 3 + (k : ℕ)) = p.1 ^ (k : ℕ) * p.1 ^ (2 * σ - 3) := by
          intro k; rw [Real.rpow_add hp.1.1, Real.rpow_natCast, mul_comm]
        have hp2 : p.2 ^ σ = p.2 * p.2 ^ (σ - 1) := by
          nth_rw 1 [show σ = 1 + (σ - 1) by ring]
          rw [Real.rpow_add hp.2.1, Real.rpow_one]
        simp_rw [hp1, hp2]
        rw [coneKernel_split_five α β p.1 p.2]
        simp only [Fin.sum_univ_five]
        ring
      have hsum_int : IntegrableOn (fun p : ℝ × ℝ ↦
          (∑ k : Fin 5, (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1)) +
          (∑ k : Fin 5,
            (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ σ) +
          (∑ k : Fin 5,
            p.1 ^ (2 * σ - 3 + (k : ℕ)) * (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1))) +
          (coneRemZero α 5 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1) +
          (coneRemDerivZero α β 5 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ +
          coneRemBoth α β 5 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))
          (Ioo 0 1 ×ˢ Ioo 0 1) := by
        have hA : IntegrableOn (fun p : ℝ × ℝ ↦
            ∑ k : Fin 5, (coneCoeffZero α k * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ (σ - 1))
            (Ioo 0 1 ×ˢ Ioo 0 1) :=
          integrable_finsetSum _ fun k _ ↦ by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
            exact ((hrpow_t k).const_mul _).mul_prod hrpow_x1
        have hB : IntegrableOn (fun p : ℝ × ℝ ↦
            ∑ k : Fin 5,
              (coneCoeffDerivZero α β k 1 * p.1 ^ (2 * σ - 3 + (k : ℕ))) * p.2 ^ σ)
            (Ioo 0 1 ×ˢ Ioo 0 1) :=
          integrable_finsetSum _ fun k _ ↦ by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
            exact ((hrpow_t k).const_mul _).mul_prod hrpow_x2
        have hC : IntegrableOn (fun p : ℝ × ℝ ↦
            ∑ k : Fin 5,
              p.1 ^ (2 * σ - 3 + (k : ℕ)) * (coneCoeffRem α β k 2 p.2 * p.2 ^ (σ - 1)))
            (Ioo 0 1 ×ˢ Ioo 0 1) :=
          integrable_finsetSum _ fun k _ ↦ by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
            exact (hrpow_t k).mul_prod (hint_coeffRem k)
        have hD : IntegrableOn (fun p : ℝ × ℝ ↦
            (coneRemZero α 5 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1))
            (Ioo 0 1 ×ˢ Ioo 0 1) := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact hint_rem0.mul_prod hrpow_x1
        have hE : IntegrableOn (fun p : ℝ × ℝ ↦
            (coneRemDerivZero α β 5 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ)
            (Ioo 0 1 ×ˢ Ioo 0 1) := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact hint_rem1.mul_prod hrpow_x2
        exact ((((hA.add hB).add hC).add hD).add hE).add hint_both
      exact hsum_int.congr_fun (fun p hp ↦ (hsplit p hp).symm)
        (measurableSet_Ioo.prod measurableSet_Ioo)
    have hint2 : IntegrableOn
        (fun p : ℝ × ℝ ↦ coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))
        (Ioi 1 ×ˢ Ioo 0 1) := by
      have hsplit : ∀ p ∈ Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
          coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) =
          (coneKernelZero α p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1) +
          (coneKernelDerivZero α β 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ +
          coneKernelRemX α β 2 p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) := by
        intro p hp
        have hp2 : p.2 ^ σ = p.2 * p.2 ^ (σ - 1) := by
          nth_rw 1 [show σ = 1 + (σ - 1) by ring]
          rw [Real.rpow_add hp.2.1, Real.rpow_one]
        rw [hp2, coneKernel_split_two α β p.1 p.2]; ring
      have hA : IntegrableOn (fun p : ℝ × ℝ ↦
          (coneKernelZero α p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ (σ - 1))
          (Ioi 1 ×ˢ Ioo 0 1) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hint_ker0.mul_prod hrpow_x1
      have hB : IntegrableOn (fun p : ℝ × ℝ ↦
          (coneKernelDerivZero α β 1 p.1 * p.1 ^ (2 * σ - 3)) * p.2 ^ σ)
          (Ioi 1 ×ˢ Ioo 0 1) := by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact hint_ker1.mul_prod hrpow_x2
      exact ((hA.add hB).add hint_remX).congr_fun (fun p hp ↦ (hsplit p hp).symm)
        (measurableSet_Ioi.prod measurableSet_Ioo)
    rw [setIntegral_congr_set hae, setIntegral_union hdisj
      (measurableSet_Ioi.prod measurableSet_Ioo) hint1 hint2]
  rw [hIoi0_split, hIoo_prod, hIoi_prod]
  have hrem3 : ∫ x in Ioo (0 : ℝ) 1, coneCoeffRem α β 3 2 x * x ^ (σ - 1) = 0 := by
    simp only [coneCoeffRem_three_eq_zero α β (M := 2) (by decide), zero_mul, integral_zero]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hrem3, mul_zero, add_zero]
  rw [show 2 * σ - 2 + 1 = 2 * σ - 1 by ring,
    show 2 * σ - 2 + 2 = 2 * σ by ring,
    show 2 * σ - 2 + 3 = 2 * σ + 1 by ring,
    show 2 * σ - 2 + 4 = 2 * (σ + 1) by ring]
  field_simp [hσ0, hσ1, h2m2, h2m1, h2p1]
  ring

private lemma lintegral_Ioo_comp_mul_left {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x in Ioo (0 : ℝ) 1, f (t * x) =
      ENNReal.ofReal t⁻¹ * ∫⁻ u in Ioo (0 : ℝ) t, f u := by
  have hmap : Measure.map (t * ·) (volume : Measure ℝ) = ENNReal.ofReal t⁻¹ • volume := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_const_mul t) hs, Real.volume_preimage_mul_left ht.ne',
      abs_of_pos (inv_pos.mpr ht), smul_apply, smul_eq_mul]
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  have hind : (Ioo (0 : ℝ) 1).indicator (fun x ↦ f (t * x)) =
      fun x ↦ (Ioo (0 : ℝ) t).indicator f (t * x) := by
    ext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have htx : t * x ∈ Ioo (0 : ℝ) t := ⟨mul_pos ht hx.1, by nlinarith [hx.2]⟩
      simp [hx, htx]
    · have htx : t * x ∉ Ioo (0 : ℝ) t :=
        fun h ↦ hx ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
      simp [hx, htx]
  rw [hind, ← lintegral_map (hf.indicator measurableSet_Ioo) (measurable_const_mul t), hmap,
    lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_exp_mul_rpow_Ioi {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * t)) * t ^ (σ - 1)) =
      ENNReal.ofReal (c ^ (-σ) * Real.Gamma σ) := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * t)) * t ^ (σ - 1)) (Ioi 0) := by
    have hgam : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (σ - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent hσ
    have hcomp := (integrable_indicator_iff measurableSet_Ioi).mpr hgam
    have hcomp2 := hcomp.comp_mul_left' hc.ne'
    have hsm : IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * t)) * (c * t) ^ (σ - 1)) (Ioi 0) := by
      refine (integrable_indicator_iff measurableSet_Ioi).mp ?_
      refine hcomp2.congr (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : 0 < t
      · simp [ht, mul_pos hc ht]
      · have hct : ¬(0 < c * t) := fun h ↦ ht (by nlinarith)
        simp [ht, hct]
    have hsm2 : IntegrableOn
        (fun t : ℝ ↦ c ^ (-(σ - 1)) * (Real.exp (-(c * t)) * (c * t) ^ (σ - 1))) (Ioi 0) :=
      hsm.const_mul (c ^ (-(σ - 1)))
    refine hsm2.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.mul_rpow hc.le ht.le, ← mul_assoc, mul_comm (c ^ (-(σ - 1))) _,
      mul_assoc _ (c ^ (-(σ - 1))), ← mul_assoc (c ^ (-(σ - 1))), ← Real.rpow_add hc,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have hval : ∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) * t ^ (σ - 1) =
      c ^ (-σ) * Real.Gamma σ := by
    rw [Real.Gamma_eq_integral hσ]
    have h1 := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u) * u ^ (σ - 1)) 0 hc
    simp only [mul_zero, smul_eq_mul] at h1
    have h2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) * (c * t) ^ (σ - 1) =
        c ^ (σ - 1) * ∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) * t ^ (σ - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [Real.mul_rpow hc.le ht.le]; ring
    rw [h2] at h1
    have hc1 : c ^ (σ - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    have h3 : ∫ t in Ioi (0 : ℝ), Real.exp (-(c * t)) * t ^ (σ - 1) =
        (c ^ (σ - 1))⁻¹ * (c⁻¹ * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (σ - 1)) := by
      rw [← h1, ← mul_assoc, inv_mul_cancel₀ hc1, one_mul]
    rw [h3, ← mul_assoc]
    congr 1
    rw [← Real.rpow_neg hc.le, ← Real.rpow_neg_one, ← Real.rpow_add hc]
    congr 1; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)), hval]

private noncomputable def shintaniQuadKernel (σ a b t u : ℝ) : ℝ :=
  (phiMinus (t + u) / (t + u)) * (phiPlus (a * t + b * u) / (a * t + b * u)) *
    t ^ (σ - 1) * u ^ (σ - 1)

private lemma measurable_ofReal_shintaniQuadKernel (σ a b : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (shintaniQuadKernel σ a b p.1 p.2)) := by
  have hpm_m : Measurable phiMinus := by
    rw [show phiMinus = fun u ↦ if u = 0 then 1 else u / (Real.exp u - 1) from funext phiMinus_def]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_id.div (Real.measurable_exp.sub measurable_const))
  have hpp_m : Measurable phiPlus := hpm_m.add measurable_id
  refine ENNReal.measurable_ofReal.comp ?_
  unfold shintaniQuadKernel
  exact ((((hpm_m.comp (measurable_fst.add measurable_snd)).div
    (measurable_fst.add measurable_snd)).mul
    ((hpp_m.comp ((measurable_const.mul measurable_fst).add
      (measurable_const.mul measurable_snd))).div
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)))).mul
    (measurable_fst.pow_const _)).mul (measurable_snd.pow_const _)

private lemma coneKernel_sector_alg {P Q A B t u1 u2 x1 : ℝ}
    (hA : A ≠ 0) (hB : B ≠ 0) (ht : t ≠ 0) (hpow : u1 * t = u2 * u2) :
    P * Q / (A * B) * u1 * x1 =
      t * (P / (t * A) * (Q / (t * B)) * u2 * (u2 * x1)) := by
  field_simp [hA, hB, ht]
  linear_combination P * Q * x1 * hpow

private lemma measurable_ofReal_coneKernel_sector (σ a b : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (coneKernel a b p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))) := by
  have hpm_m : Measurable phiMinus :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_id.div (Real.measurable_exp.sub measurable_const))
  have hpp_m : Measurable phiPlus := hpm_m.add measurable_id
  have hA : Measurable (fun p : ℝ × ℝ ↦ 1 + p.2) := measurable_const.add measurable_snd
  have hB : Measurable (fun p : ℝ × ℝ ↦ a + b * p.2) :=
    measurable_const.add (measurable_const.mul measurable_snd)
  have hnum1 : Measurable (fun p : ℝ × ℝ ↦ phiMinus (p.1 * (1 + p.2))) :=
    hpm_m.comp (measurable_fst.mul hA)
  have hnum2 : Measurable (fun p : ℝ × ℝ ↦ phiPlus (p.1 * (a + b * p.2))) :=
    hpp_m.comp (measurable_fst.mul hB)
  have hck : Measurable (fun p : ℝ × ℝ ↦ coneKernel a b p.1 p.2) :=
    (hnum1.mul hnum2).div (hA.mul hB)
  have hp1 : Measurable (fun p : ℝ × ℝ ↦ p.1 ^ (2 * σ - 3)) := measurable_fst.pow_const _
  have hp2 : Measurable (fun p : ℝ × ℝ ↦ p.2 ^ (σ - 1)) := measurable_snd.pow_const _
  exact ENNReal.measurable_ofReal.comp ((hck.mul hp1).mul hp2)

private lemma coneKernel_sector_eq_mul_quad {σ a b t x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hx : 0 < x) :
    coneKernel a b t x * t ^ (2 * σ - 3) * x ^ (σ - 1) =
      t * shintaniQuadKernel σ a b t (t * x) := by
  have hA : 1 + x ≠ 0 := by linarith
  have hB : a + b * x ≠ 0 := by nlinarith
  have ht_ne : t ≠ 0 := ht.ne'
  have htx : (t * x) ^ (σ - 1) = t ^ (σ - 1) * x ^ (σ - 1) := Real.mul_rpow ht.le hx.le
  have htpow : t ^ (2 * σ - 3) * t = t ^ (σ - 1) * t ^ (σ - 1) := by
    rw [← Real.rpow_add_one ht_ne, ← Real.rpow_add ht]
    congr 1; ring
  unfold shintaniQuadKernel
  rw [coneKernel_eq_div, htx, show t + t * x = t * (1 + x) by ring,
    show a * t + b * (t * x) = t * (a + b * x) by ring]
  exact coneKernel_sector_alg hA hB ht_ne htpow

private lemma lintegral_sector_eq_of_mul_scale (F G : ℝ × ℝ → ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G)
    (heq : ∀ t > 0, ∀ x ∈ Ioo (0 : ℝ) 1, F (t, x) = ENNReal.ofReal t * G (t, t * x)) :
    ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1, F p =
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) t, G (t, u) := by
  have h1 : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1, F p =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Ioo (0 : ℝ) 1, F (t, x) := by
    rw [Measure.volume_eq_prod]
    exact setLIntegral_prod F hF.aemeasurable
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  let f : ℝ → ℝ≥0∞ := fun u ↦ G (t, u)
  have hf : Measurable f := hG.comp (measurable_const.prodMk measurable_id)
  have hft : Measurable (fun x : ℝ ↦ f (t * x)) := hf.comp (measurable_const_mul t)
  calc ∫⁻ x in Ioo (0 : ℝ) 1, F (t, x)
      = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal t * f (t * x) :=
        setLIntegral_congr_fun measurableSet_Ioo (heq t ht)
    _ = ENNReal.ofReal t * ∫⁻ x in Ioo (0 : ℝ) 1, f (t * x) :=
        lintegral_const_mul (ENNReal.ofReal t) hft
    _ = ENNReal.ofReal t * (ENNReal.ofReal t⁻¹ * ∫⁻ u in Ioo (0 : ℝ) t, f u) := by
        rw [lintegral_Ioo_comp_mul_left ht hf]
    _ = ∫⁻ u in Ioo (0 : ℝ) t, f u := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne',
          ENNReal.ofReal_one, one_mul]

private lemma lintegral_coneKernel_sector_eq {σ a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (coneKernel a b p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1)) =
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) t,
      ENNReal.ofReal (shintaniQuadKernel σ a b t u) :=
  lintegral_sector_eq_of_mul_scale
    (fun p ↦ ENNReal.ofReal (coneKernel a b p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1)))
    (fun p ↦ ENNReal.ofReal (shintaniQuadKernel σ a b p.1 p.2))
    (measurable_ofReal_coneKernel_sector σ a b)
    (measurable_ofReal_shintaniQuadKernel σ a b)
    (fun t ht x hx ↦ by rw [coneKernel_sector_eq_mul_quad ha hb ht hx.1, ENNReal.ofReal_mul ht.le])

private lemma lintegral_quadrant_sum_sectors {σ α β : ℝ} :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) t,
      ENNReal.ofReal (shintaniQuadKernel σ α β t u)) +
    (∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u,
      ENNReal.ofReal (shintaniQuadKernel σ β α u t)) =
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (shintaniQuadKernel σ α β t u) := by
  have hswap :
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u,
        ENNReal.ofReal (shintaniQuadKernel σ β α u t) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi t,
        ENNReal.ofReal (shintaniQuadKernel σ α β t u) := by
    have h1 : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioo (0 : ℝ) u,
          ENNReal.ofReal (shintaniQuadKernel σ β α u t) =
        ∫⁻ u in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          ({p : ℝ × ℝ | p.1 < p.2}).indicator
            (fun p ↦ ENNReal.ofReal (shintaniQuadKernel σ α β p.1 p.2)) (t, u) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Ioo (0 : ℝ) u
      · have hKsym : shintaniQuadKernel σ β α u t = shintaniQuadKernel σ α β t u := by
          unfold shintaniQuadKernel
          rw [add_comm u t, add_comm (β * u) (α * t)]; ring
        simp [ht, ht.1, ht.2, hKsym]
      · simp only [mem_Ioo, not_and_or, not_lt] at ht
        rcases ht with ht0 | htu
        · simp [show t ∉ Ioo (0 : ℝ) u from fun h ↦ not_le.mpr h.1 ht0,
            show t ∉ Ioi (0 : ℝ) from not_lt.mpr ht0]
        · have hnot1 : t ∉ Ioo (0 : ℝ) u := fun h ↦ not_le.mpr h.2 htu
          have hnot2 : (t, u) ∉ {p : ℝ × ℝ | p.1 < p.2} := not_lt.mpr htu
          by_cases ht0 : t ∈ Ioi (0 : ℝ) <;> simp [hnot1, hnot2, ht0]
    rw [h1, lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : t < u
      · have hu0 : 0 < u := lt_trans ht hu
        simp [hu, hu0]
      · simp [hu]
    · exact (((measurable_ofReal_shintaniQuadKernel σ α β).indicator
        (measurableSet_lt measurable_fst measurable_snd)).comp
        measurable_swap).aemeasurable
  rw [hswap, ← lintegral_add_left]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hdisj : Disjoint (Ioo (0 : ℝ) t) (Ioi t) :=
      Set.disjoint_left.mpr fun u hu1 hu2 ↦ not_lt.mpr hu1.2.le hu2
    have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) t ∪ Ioi t := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (t := {t}) ?_ (measure_singleton t),
        measure_mono_null (t := ∅) ?_ measure_empty⟩
      · intro u hu
        rcases hu with ⟨hu0, hnot⟩
        simp only [mem_singleton_iff]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hnot (Or.inl ⟨hu0, hlt⟩)
        · exact hnot (Or.inr hgt)
      · intro u hu
        rcases hu with ⟨hmem, hnot⟩
        exfalso; apply hnot
        rcases hmem with hu1 | hu2
        · exact hu1.1
        · exact lt_trans ht hu2
    rw [← lintegral_union measurableSet_Ioi hdisj, setLIntegral_congr hae]
  · have hm : Measurable (fun t : ℝ ↦
        ∫⁻ u : ℝ, ({q : ℝ × ℝ | q.2 ∈ Ioo (0 : ℝ) q.1}).indicator
          (fun q ↦ ENNReal.ofReal (shintaniQuadKernel σ α β q.1 q.2)) (t, u)) :=
      Measurable.lintegral_prod_right' ((measurable_ofReal_shintaniQuadKernel σ α β).indicator
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst)))
    convert hm using 1
    ext t
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl

private lemma lintegral_quadrant_eq_tsum {σ α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 0 < σ) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (shintaniQuadKernel σ α β t u) =
    ENNReal.ofReal (Real.Gamma σ ^ 2) *
      ∑' p : ℕ, ∑' q : ℕ,
        ENNReal.ofReal
          (((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) *
            (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β)) ^ (-σ)) := by
  have hK_tsum : ∀ t ∈ Ioi (0 : ℝ), ∀ u ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (shintaniQuadKernel σ α β t u) =
      ∑' p : ℕ, ∑' q : ℕ,
        ENNReal.ofReal
          (Real.exp (-((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) * t)) * t ^ (σ - 1)) *
        ENNReal.ofReal
          (Real.exp (-((((p + 1 : ℕ) : ℝ) + (q : ℝ) * β) * u)) * u ^ (σ - 1)) := by
    intro t ht u hu
    have ht0 : 0 < t := ht
    have hu0 : 0 < u := hu
    have htu : 0 < t + u := by linarith
    have hab : 0 < α * t + β * u := by positivity
    have hs1 : Summable fun p : ℕ ↦ Real.exp (-((p + 1 : ℕ) : ℝ) * (t + u)) := by
      have hlt : Real.exp (-(t + u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hg := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
        (Real.exp (-(t + u)))
      refine hg.congr fun p ↦ ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have hs2 : Summable fun q : ℕ ↦ Real.exp (-(q : ℝ) * (α * t + β * u)) := by
      have hlt : Real.exp (-(α * t + β * u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      refine (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).congr fun q ↦ ?_
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have h1 : ENNReal.ofReal (phiMinus (t + u) / (t + u)) =
        ∑' p : ℕ, ENNReal.ofReal (Real.exp (-((p + 1 : ℕ) : ℝ) * (t + u))) := by
      rw [phiMinus_div_eq_tsum htu,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hs1]
    have h2 : ENNReal.ofReal (phiPlus (α * t + β * u) / (α * t + β * u)) =
        ∑' q : ℕ, ENNReal.ofReal (Real.exp (-(q : ℝ) * (α * t + β * u))) := by
      rw [phiPlus_div_eq_tsum hab,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hs2]
    have hpm_nn : 0 ≤ phiMinus (t + u) / (t + u) := by
      rw [phiMinus_div_eq_tsum htu]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have hpp_nn : 0 ≤ phiPlus (α * t + β * u) / (α * t + β * u) := by
      rw [phiPlus_div_eq_tsum hab]; exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have htr_nn : 0 ≤ t ^ (σ - 1) := Real.rpow_nonneg ht0.le _
    unfold shintaniQuadKernel
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hpm_nn hpp_nn) htr_nn),
      ENNReal.ofReal_mul (mul_nonneg hpm_nn hpp_nn),
      ENNReal.ofReal_mul hpm_nn, h1, h2, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p ↦ ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun q ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        htr_nn),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le htr_nn)]
    congr 1
    have hexp_eq : -((p + 1 : ℕ) : ℝ) * (t + u) + -(q : ℝ) * (α * t + β * u) =
        -((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) * t) +
        -((((p + 1 : ℕ) : ℝ) + (q : ℝ) * β) * u) := by ring
    rw [← Real.exp_add, hexp_eq, Real.exp_add]; ring
  have hm_exp : ∀ c : ℝ, Measurable (fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-(c * x)) * x ^ (σ - 1))) := fun c ↦
    ENNReal.measurable_ofReal.comp
      ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
        (measurable_id.pow_const _))
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (shintaniQuadKernel σ α β t u) =
      ∑' p : ℕ, ∑' q : ℕ,
        ENNReal.ofReal
          (Real.exp (-((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) * t)) * t ^ (σ - 1)) *
        ENNReal.ofReal ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * β) ^ (-σ) * Real.Gamma σ) := by
    intro t ht
    rw [setLIntegral_congr_fun measurableSet_Ioi (hK_tsum t ht)]
    have hm_f : ∀ p q : ℕ, Measurable (fun u : ℝ ↦
        ENNReal.ofReal
          (Real.exp (-((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) * t)) * t ^ (σ - 1)) *
        ENNReal.ofReal
          (Real.exp (-((((p + 1 : ℕ) : ℝ) + (q : ℝ) * β) * u)) * u ^ (σ - 1))) :=
      fun p q ↦ measurable_const.mul (hm_exp (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β))
    rw [lintegral_tsum fun p ↦ (Measurable.tsum (hm_f p)).aemeasurable]
    refine tsum_congr fun p ↦ ?_
    rw [lintegral_tsum fun q ↦ (hm_f p q).aemeasurable]
    refine tsum_congr fun q ↦ ?_
    rw [lintegral_const_mul _ (hm_exp (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β)),
      lintegral_exp_mul_rpow_Ioi (by positivity) hσ]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  have hm_g : ∀ p q : ℕ, Measurable (fun t : ℝ ↦
      ENNReal.ofReal
        (Real.exp (-((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) * t)) * t ^ (σ - 1)) *
      ENNReal.ofReal ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * β) ^ (-σ) * Real.Gamma σ)) :=
    fun p q ↦ (hm_exp (((p + 1 : ℕ) : ℝ) + (q : ℝ) * α)).mul measurable_const
  rw [lintegral_tsum fun p ↦ (Measurable.tsum (hm_g p)).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  rw [lintegral_tsum fun q ↦ (hm_g p q).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  rw [lintegral_mul_const _ (hm_exp (((p + 1 : ℕ) : ℝ) + (q : ℝ) * α)),
    lintegral_exp_mul_rpow_Ioi (by positivity) hσ]
  have hgam_pos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity)]
  ring

private lemma coneKernel_nonneg {a b t x : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hx : 0 < x) : 0 ≤ coneKernel a b t x := by
  have h1 : 0 < t * (1 + x) := mul_pos ht (by linarith)
  have h2 : 0 < t * (a + b * x) := mul_pos ht (by positivity)
  have hpm : 0 ≤ phiMinus (t * (1 + x)) := by
    rw [phiMinus_of_ne_zero h1.ne']
    exact div_nonneg h1.le (by linarith [Real.add_one_le_exp (t * (1 + x))])
  have hpp : 0 ≤ phiPlus (t * (a + b * x)) := by
    rw [phiPlus_def]
    have : 0 ≤ phiMinus (t * (a + b * x)) := by
      rw [phiMinus_of_ne_zero h2.ne']
      exact div_nonneg h2.le (by linarith [Real.add_one_le_exp (t * (a + b * x))])
    linarith
  rw [coneKernel_eq_div]
  have hA : 0 < 1 + x := by linarith
  have hB : 0 < a + b * x := by positivity
  positivity

private lemma integrableOn_coneKernel_sector {σ a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hσ : 1 < σ) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ coneKernel a b p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))
      (Ioi 0 ×ˢ Ioo 0 1) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ coneKernel a b p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))
      (volume.restrict (Ioi 0 ×ˢ Ioo 0 1)) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ coneKernel a b p.1 p.2)
        (volume.restrict (Ioi 0 ×ˢ Ioo 0 1)) :=
      ((continuousOn_coneKernel ha hb).mono
        (prod_mono Subset.rfl Ioo_subset_Icc_self)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_Ioo)
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 ^ (2 * σ - 3))
        (volume.restrict (Ioi 0 ×ˢ Ioo 0 1)) :=
      (ContinuousOn.rpow_const
        (continuousOn_fst (s := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)) fun p hp ↦
        Or.inl hp.1.ne').aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 ^ (σ - 1))
        (volume.restrict (Ioi 0 ×ˢ Ioo 0 1)) :=
      (ContinuousOn.rpow_const
        (continuousOn_snd (s := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)) fun p hp ↦
        Or.inl hp.2.1.ne').aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioo)
    exact (h1.mul h2).mul h3
  obtain ⟨C1, hC1, hbd1⟩ := abs_coneKernel_expDecay ha hb 2
  obtain ⟨K1, hK1, hK1bd⟩ := rpow_mul_exp_neg_le (2 * σ + 3) (by linarith)
  have hphi_le1 : ∀ u : ℝ, 0 < u → phiMinus u ≤ 1 := fun u hu ↦ by
    rw [phiMinus_of_ne_zero hu.ne']
    rw [div_le_one (by linarith [Real.add_one_le_exp u])]
    linarith [Real.add_one_le_exp u]
  have hK_small : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
      |coneKernel a b p.1 p.2| ≤ (1 + a + b) / a := by
    intro p hp
    have hp1 : 0 < p.1 := hp.1.1
    have hp2 : 0 < p.2 := hp.2.1
    have h1 : 0 < p.1 * (1 + p.2) := mul_pos hp1 (by linarith)
    have h2 : 0 < p.1 * (a + b * p.2) := mul_pos hp1 (by positivity)
    have hA : 1 ≤ 1 + p.2 := by linarith
    have hB : a ≤ a + b * p.2 := by nlinarith
    have hpm_le : phiMinus (p.1 * (1 + p.2)) ≤ 1 := hphi_le1 _ h1
    have hpp_le : phiPlus (p.1 * (a + b * p.2)) ≤ 1 + a + b := by
      rw [phiPlus_def]
      have : phiMinus (p.1 * (a + b * p.2)) ≤ 1 := hphi_le1 _ h2
      have : p.1 * (a + b * p.2) ≤ a + b := by nlinarith [hp.1.2, hp.2.2]
      linarith
    rw [abs_of_nonneg (coneKernel_nonneg ha hb hp1 hp2), coneKernel_eq_div]
    have hnum : phiMinus (p.1 * (1 + p.2)) * phiPlus (p.1 * (a + b * p.2)) ≤ 1 + a + b := by
      have hpm_nn : 0 ≤ phiMinus (p.1 * (1 + p.2)) := by
        rw [phiMinus_of_ne_zero h1.ne']
        exact div_nonneg h1.le (by linarith [Real.add_one_le_exp (p.1 * (1 + p.2))])
      have hpp_nn : 0 ≤ phiPlus (p.1 * (a + b * p.2)) := by
        rw [phiPlus_def]
        have : 0 ≤ phiMinus (p.1 * (a + b * p.2)) := by
          rw [phiMinus_of_ne_zero h2.ne']
          exact div_nonneg h2.le (by linarith [Real.add_one_le_exp (p.1 * (a + b * p.2))])
        linarith
      calc _ ≤ 1 * (1 + a + b) := mul_le_mul hpm_le hpp_le hpp_nn zero_le_one
        _ = 1 + a + b := one_mul _
    have hden : a ≤ (1 + p.2) * (a + b * p.2) := by nlinarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) ha hden)
  have hK_large : ∀ p ∈ Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
      |coneKernel a b p.1 p.2| ≤ (3 * C1) * p.1 ^ 6 * Real.exp (-p.1) := by
    intro p hp
    obtain ⟨h0, h1, h2⟩ := hbd1 p.1 hp.1.le p.2 (Ioo_subset_Icc_self hp.2)
    have hp46 : p.1 ^ (2 + 2) ≤ p.1 ^ 6 := pow_le_pow_right₀ hp.1.le (by decide)
    have h46 : C1 * p.1 ^ (2 + 2) * Real.exp (-p.1) ≤ C1 * p.1 ^ 6 * Real.exp (-p.1) := by
      gcongr
    rw [coneKernel_split_two a b p.1 p.2]
    have hx1 : p.2 ≤ 1 := hp.2.2.le
    have hx2 : p.2 ^ 2 ≤ 1 := by nlinarith [hp.2.1]
    calc _ ≤ |coneKernelZero a p.1 + coneKernelDerivZero a b 1 p.1 * p.2| +
            |coneKernelRemX a b 2 p.1 p.2| := abs_add_le _ _
      _ ≤ |coneKernelZero a p.1| + |coneKernelDerivZero a b 1 p.1 * p.2| +
            |coneKernelRemX a b 2 p.1 p.2| := by gcongr; exact abs_add_le _ _
      _ = |coneKernelZero a p.1| + |coneKernelDerivZero a b 1 p.1| * p.2 +
            |coneKernelRemX a b 2 p.1 p.2| := by rw [abs_mul, abs_of_pos hp.2.1]
      _ ≤ C1 * p.1 ^ 6 * Real.exp (-p.1) + (C1 * p.1 ^ 6 * Real.exp (-p.1)) * 1 +
            (C1 * p.1 ^ 6 * Real.exp (-p.1)) * 1 := by
          have hnn' : 0 ≤ C1 * p.1 ^ 6 * Real.exp (-p.1) := by positivity
          have ha0 : |coneKernelZero a p.1| ≤ C1 * p.1 ^ 6 * Real.exp (-p.1) :=
            h0.trans h46
          have ha' : |coneKernelDerivZero a b 1 p.1| * p.2 ≤
              (C1 * p.1 ^ 6 * Real.exp (-p.1)) * 1 :=
            mul_le_mul ((h1 1 (by decide)).trans h46) hx1 hp.2.1.le hnn'
          have hb' : |coneKernelRemX a b 2 p.1 p.2| ≤
              (C1 * p.1 ^ 6 * Real.exp (-p.1)) * 1 :=
            (h2.trans (mul_le_mul_of_nonneg_right h46 (sq_nonneg _))).trans
              (mul_le_mul_of_nonneg_left hx2 hnn')
          linarith
      _ = (3 * C1) * p.1 ^ 6 * Real.exp (-p.1) := by ring
  have hae : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume]
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∪ (Ioi (1 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (t := ({(1 : ℝ)} ×ˢ Ioo (0 : ℝ) 1)) ?_ ?_,
      measure_mono_null (t := ∅) ?_ measure_empty⟩
    · intro p hp
      rcases hp with ⟨⟨hp1, hp2⟩, hnot⟩
      refine ⟨?_, hp2⟩
      simp only [mem_singleton_iff]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnot (Or.inl ⟨⟨hp1, hlt⟩, hp2⟩)
      · exact hnot (Or.inr ⟨hgt, hp2⟩)
    · rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    · intro p hp
      rcases hp with ⟨hmem, hnot⟩
      exfalso; apply hnot
      rcases hmem with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · exact ⟨hp1.1, hp2⟩
      · exact ⟨lt_trans zero_lt_one hp1, hp2⟩
  rw [IntegrableOn, Measure.restrict_congr_set hae]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn
        (fun p : ℝ × ℝ ↦ ((1 + a + b) / a) * (p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1)))
        (Ioo 0 1 ×ˢ Ioo 0 1) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
        (by linarith)).mul_prod
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith))).const_mul _
    refine hdom.mono' (hmeas.mono_set (prod_mono Ioo_subset_Ioi_self Subset.rfl)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp.1.1 _),
      abs_of_pos (Real.rpow_pos_of_pos hp.2.1 _)]
    calc _ ≤ ((1 + a + b) / a) * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK_small p hp)
            (Real.rpow_nonneg hp.1.1.le _)) (Real.rpow_nonneg hp.2.1.le _)
      _ = _ := by ring
  · have hdom : IntegrableOn
        (fun p : ℝ × ℝ ↦ (3 * C1 * K1) * (Real.exp (-(1 / 2) * p.1) * p.2 ^ (σ - 1)))
        (Ioi 1 ×ˢ Ioo 0 1) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ((exp_neg_integrableOn_Ioi 1 (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
        ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
          (by linarith))).const_mul _
    refine hdom.mono' (hmeas.mono_set
      (prod_mono (Ioi_subset_Ioi zero_le_one) Subset.rfl)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    have ht0 : 0 < p.1 := lt_trans zero_lt_one hp.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      abs_of_pos (Real.rpow_pos_of_pos hp.2.1 _)]
    calc _ ≤ ((3 * C1) * p.1 ^ 6 * Real.exp (-p.1)) * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK_large p hp)
            (Real.rpow_nonneg ht0.le _)) (Real.rpow_nonneg hp.2.1.le _)
      _ = (3 * C1) * ((p.1 ^ (6 : ℝ) * p.1 ^ (2 * σ - 3)) * Real.exp (-p.1)) *
            p.2 ^ (σ - 1) := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = (3 * C1) * (p.1 ^ (2 * σ + 3) * Real.exp (-p.1)) * p.2 ^ (σ - 1) := by
          rw [← Real.rpow_add ht0]
          congr 3; congr 1; ring
      _ ≤ (3 * C1) * (K1 * Real.exp (-(1 / 2) * p.1)) * p.2 ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK1bd p.1 hp.1.le)
            (by positivity)) (Real.rpow_nonneg hp.2.1.le _)
      _ = _ := by ring

/-- **Dirichlet-series identification of the 2D Shintani cone zeta function for real $\sigma > 1$**:
for all $\alpha, \beta > 0$ and real $\sigma > 1$,
$$Z(\sigma; \alpha, \beta)
= \sum_{p = 0}^{\infty} \sum_{q = 0}^{\infty}
  \bigl(((p + 1) + q\alpha)((p + 1) + q\beta)\bigr)^{-\sigma}.$$ -/
theorem shintaniConeZeta_eq_tsum_of_real_gt_one {α β σ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hσ : 1 < σ) :
    shintaniConeZeta α β (σ : ℂ) =
      ((∑' p : ℕ, ∑' q : ℕ,
        ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) *
          (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β)) ^ (-σ) : ℝ) : ℂ) := by
  have hσ0 : 0 < σ := by linarith
  rw [shintaniConeZeta_def, shintaniHalf_eq_integral_of_real_gt_one hα hβ hσ,
    shintaniHalf_eq_integral_of_real_gt_one hβ hα hσ]
  have hgam_cast : Complex.Gamma ((σ : ℂ) + 2) = (Real.Gamma (σ + 2) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_add, Complex.Gamma_ofReal]
  have hgam_rel : Real.Gamma (σ + 2) = (σ + 1) * σ * Real.Gamma σ := by
    rw [show σ + 2 = (σ + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one hσ0.ne']; ring
  rw [hgam_cast, ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_div]
  congr 1
  rw [hgam_rel]
  have hσ_ne : σ ≠ 0 := hσ0.ne'
  have hσ1_ne : σ + 1 ≠ 0 := by linarith
  have hgam_pos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have hsimp_pre : ∀ I1 I2 : ℝ,
      (σ ^ 2 * (σ + 1) ^ 2 * I1 + σ ^ 2 * (σ + 1) ^ 2 * I2) /
        ((σ + 1) * σ * Real.Gamma σ) ^ 2 = (I1 + I2) / Real.Gamma σ ^ 2 := by
    intro I1 I2; field_simp [hσ_ne, hσ1_ne, hgam_pos.ne']
  rw [hsimp_pre]
  let term : ℕ → ℕ → ℝ := fun p q ↦
    ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) * (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β)) ^ (-σ)
  have hnn_sec : ∀ {a b : ℝ}, 0 < a → 0 < b →
      0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1)]
        fun p : ℝ × ℝ ↦ coneKernel a b p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1) := by
    intro a b ha hb
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    exact mul_nonneg (mul_nonneg (coneKernel_nonneg ha hb hp.1 hp.2.1)
      (Real.rpow_nonneg hp.1.le _)) (Real.rpow_nonneg hp.2.1.le _)
  have hofReal_sum :
      ENNReal.ofReal ((∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
          coneKernel α β p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1)) +
        (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1,
          coneKernel β α p.1 p.2 * p.1 ^ (2 * σ - 3) * p.2 ^ (σ - 1))) =
      ENNReal.ofReal (Real.Gamma σ ^ 2) *
        ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term p q) := by
    rw [ENNReal.ofReal_add (integral_nonneg_of_ae (hnn_sec hα hβ))
      (integral_nonneg_of_ae (hnn_sec hβ hα)),
      ofReal_integral_eq_lintegral_ofReal (integrableOn_coneKernel_sector hα hβ hσ)
        (hnn_sec hα hβ),
      ofReal_integral_eq_lintegral_ofReal (integrableOn_coneKernel_sector hβ hα hσ)
        (hnn_sec hβ hα),
      lintegral_coneKernel_sector_eq hα hβ,
      lintegral_coneKernel_sector_eq hβ hα,
      lintegral_quadrant_sum_sectors,
      lintegral_quadrant_eq_tsum hα hβ hσ0]
  have htsum_ne_top : (∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term p q)) ≠ ⊤ := by
    intro htop
    have hprod : ENNReal.ofReal (Real.Gamma σ ^ 2) * ⊤ = ⊤ :=
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hgam_pos)).ne'
    rw [htop, hprod] at hofReal_sum
    exact ENNReal.ofReal_ne_top hofReal_sum
  have hs_inner : ∀ p : ℕ, Summable fun q : ℕ ↦ term p q := by
    intro p
    have hle : (∑' q : ℕ, ENNReal.ofReal (term p q)) ≤
        ∑' p' : ℕ, ∑' q : ℕ, ENNReal.ofReal (term p' q) :=
      le_tsum (fun p' ↦ ∑' q : ℕ, ENNReal.ofReal (term p' q)) p
    exact (ENNReal.summable_toReal (ne_top_of_le_ne_top htsum_ne_top hle)).congr fun q ↦
      ENNReal.toReal_ofReal (by dsimp [term]; positivity)
  have hs_outer : Summable fun p : ℕ ↦ ∑' q : ℕ, term p q := by
    have hrew : ∀ p : ℕ,
        ENNReal.ofReal (∑' q : ℕ, term p q) = ∑' q : ℕ, ENNReal.ofReal (term p q) :=
      fun p ↦ ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [term]; positivity) (hs_inner p)
    have hsum_ofReal : (∑' p : ℕ, ENNReal.ofReal (∑' q : ℕ, term p q)) ≠ ⊤ := by
      simpa only [hrew] using htsum_ne_top
    exact (ENNReal.summable_toReal hsum_ofReal).congr fun p ↦
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by dsimp [term]; positivity)
  have htsum_ofReal :
      ENNReal.ofReal (∑' p : ℕ, ∑' q : ℕ, term p q) =
      ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term p q) := by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp [term]; positivity) hs_outer]
    refine tsum_congr fun p ↦
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by dsimp [term]; positivity) (hs_inner p)
  rw [← htsum_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)] at hofReal_sum
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff
    (add_nonneg (integral_nonneg_of_ae (hnn_sec hα hβ)) (integral_nonneg_of_ae (hnn_sec hβ hα)))
    (mul_nonneg (sq_nonneg _)
      (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ by dsimp [term]; positivity))).mp
    hofReal_sum
  rw [hreal_eq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hgam_pos.ne')]

end PaperLib.NumberTheory
