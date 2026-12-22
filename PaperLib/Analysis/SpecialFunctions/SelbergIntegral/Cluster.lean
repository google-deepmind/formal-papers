/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.ChordalCluster
public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.ChordalMetric
public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.ClusterTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cluster Integrability Bounds for Selberg and Dotsenko--Fateev Kernels

This module establishes sharp integrability and uniform compact-parameter box domination for the
negative-coupling Dotsenko--Fateev absolute kernel on $\mathbb{C}^n$ (in the Forrester--Warnaar
convergence domain) and the real Selberg absolute kernel on $(0, 1)^n$.

## Main declarations

* `Complex.dotsenkoFateevAbsKernel`, `Complex.dotsenkoFateevAbsKernel_def`,
  `Complex.dotsenkoFateevAbsKernel_zero`, `Complex.dotsenkoFateevAbsKernel_nonneg`,
  `Complex.measurable_dotsenkoFateevAbsKernel`: the complex Dotsenko--Fateev absolute kernel and
  its basic properties.
* `Complex.dotsenkoFateevAbsKernelENNReal`, `Complex.dotsenkoFateevAbsKernelENNReal_def`,
  `Complex.dotsenkoFateevAbsKernelENNReal_zero`,
  `Complex.measurable_dotsenkoFateevAbsKernelENNReal`,
  `Complex.dotsenkoFateevAbsKernelENNReal_eq_enorm`,
  `Complex.dotsenkoFateevAbsKernelENNReal_eq_prod_enorm_rpow`: the `ℝ≥0∞`-valued counterpart and
  enorm bridge.
* `Complex.integrable_dotsenkoFateevAbsKernel_zero`,
  `Complex.lintegral_dotsenkoFateevAbsKernelENNReal_lt_top`,
  `Complex.integrable_dotsenkoFateevAbsKernel`,
  `Complex.exists_integrable_dom_dotsenkoFateev`: integrability of the complex kernel in the
  Forrester--Warnaar domain and uniform dominating integrable functions on compact parameter boxes.
* `Real.selbergAbsKernel`, `Real.selbergAbsKernel_def`, `Real.selbergAbsKernel_zero`,
  `Real.selbergAbsKernel_nonneg`, `Real.measurable_selbergAbsKernel`: the real Selberg absolute
  kernel and its basic properties.
* `Real.integrableOn_selbergAbsKernel_zero`, `Real.integrableOn_selbergAbsKernel`,
  `Real.exists_integrableOn_dom_selberg`: integrability of the real kernel on $(0, 1)^n$ and
  uniform dominating integrable functions on compact parameter boxes.

## Source correspondence

* P. J. Forrester and S. O. Warnaar, *The importance of the Selberg integral*, Bull. Amer. Math.
  Soc. (N.S.) 45 (2008), 489–534; G. E. Andrews, R. Askey, and R. Roy, *Special functions*,
  Cambridge University Press (1999), Chapter 8.

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal OnePoint Real

namespace Complex

/-! ### Complex Dotsenko--Fateev absolute kernel definitions and basic API -/

/-- The absolute Dotsenko--Fateev (complex Selberg) kernel on $\mathbb{C}^n$:
$$
  \prod_{i=0}^{n-1} \|z_i\|^{2\sigma - 2}\,\|1 - z_i\|^{2\tau - 2}
  \prod_{0 \le i < j < n} \|z_i - z_j\|^{4\theta}.
$$ -/
@[expose] noncomputable def dotsenkoFateevAbsKernel (σ τ θ : ℝ) (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  (∏ i : Fin n, ‖z i‖ ^ (2 * σ - 2) * ‖1 - z i‖ ^ (2 * τ - 2)) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ (4 * θ)

/-- Definitional unfolding of `Complex.dotsenkoFateevAbsKernel`. -/
theorem dotsenkoFateevAbsKernel_def (σ τ θ : ℝ) (n : ℕ) (z : Fin n → ℂ) :
    dotsenkoFateevAbsKernel σ τ θ n z =
      (∏ i : Fin n, ‖z i‖ ^ (2 * σ - 2) * ‖1 - z i‖ ^ (2 * τ - 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ (4 * θ) := rfl

/-- In dimension $0$, `Complex.dotsenkoFateevAbsKernel` is identically $1$. -/
@[simp, grind =]
theorem dotsenkoFateevAbsKernel_zero (σ τ θ : ℝ) (z : Fin 0 → ℂ) :
    dotsenkoFateevAbsKernel σ τ θ 0 z = 1 := by
  simp [dotsenkoFateevAbsKernel]

/-- `Complex.dotsenkoFateevAbsKernel` is everywhere nonnegative. -/
theorem dotsenkoFateevAbsKernel_nonneg (σ τ θ : ℝ) (n : ℕ) (z : Fin n → ℂ) :
    0 ≤ dotsenkoFateevAbsKernel σ τ θ n z := by
  rw [dotsenkoFateevAbsKernel_def]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Finset.prod_nonneg fun i _ ↦ ?_)
  · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- Measurability of `Complex.dotsenkoFateevAbsKernel`. -/
theorem measurable_dotsenkoFateevAbsKernel (σ τ θ : ℝ) (n : ℕ) :
    Measurable (dotsenkoFateevAbsKernel σ τ θ n) := by
  have hfun : dotsenkoFateevAbsKernel σ τ θ n = fun z ↦
      (∏ i : Fin n, ‖z i‖ ^ (2 * σ - 2) * ‖1 - z i‖ ^ (2 * τ - 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ (4 * θ) :=
    funext (dotsenkoFateevAbsKernel_def σ τ θ n)
  rw [hfun]
  refine (Finset.measurable_prod Finset.univ fun i _ ↦ ?_).mul
    (Finset.measurable_prod Finset.univ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_)
  · exact ((continuous_apply i).norm.measurable.pow_const _).mul
      ((continuous_const.sub (continuous_apply i)).norm.measurable.pow_const _)
  · exact ((continuous_apply i).sub (continuous_apply j)).norm.measurable.pow_const _

/-- The `ℝ≥0∞`-valued counterpart of `Complex.dotsenkoFateevAbsKernel`. -/
@[expose] noncomputable def dotsenkoFateevAbsKernelENNReal (σ τ θ : ℝ) (n : ℕ)
    (z : Fin n → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (dotsenkoFateevAbsKernel σ τ θ n z)

/-- Definitional unfolding of `Complex.dotsenkoFateevAbsKernelENNReal`. -/
theorem dotsenkoFateevAbsKernelENNReal_def (σ τ θ : ℝ) (n : ℕ) (z : Fin n → ℂ) :
    dotsenkoFateevAbsKernelENNReal σ τ θ n z =
      ENNReal.ofReal (dotsenkoFateevAbsKernel σ τ θ n z) := rfl

/-- In dimension $0$, `Complex.dotsenkoFateevAbsKernelENNReal` is identically $1$. -/
@[simp, grind =]
theorem dotsenkoFateevAbsKernelENNReal_zero (σ τ θ : ℝ) (z : Fin 0 → ℂ) :
    dotsenkoFateevAbsKernelENNReal σ τ θ 0 z = 1 := by
  simp [dotsenkoFateevAbsKernelENNReal]

/-- Measurability of `Complex.dotsenkoFateevAbsKernelENNReal`. -/
theorem measurable_dotsenkoFateevAbsKernelENNReal (σ τ θ : ℝ) (n : ℕ) :
    Measurable (dotsenkoFateevAbsKernelENNReal σ τ θ n) :=
  ENNReal.measurable_ofReal.comp (measurable_dotsenkoFateevAbsKernel σ τ θ n)

/-- `Complex.dotsenkoFateevAbsKernelENNReal` coincides everywhere with the `enorm` of
`Complex.dotsenkoFateevAbsKernel`. -/
theorem dotsenkoFateevAbsKernelENNReal_eq_enorm (σ τ θ : ℝ) (n : ℕ) (z : Fin n → ℂ) :
    dotsenkoFateevAbsKernelENNReal σ τ θ n z =
      ‖dotsenkoFateevAbsKernel σ τ θ n z‖ₑ := by
  rw [dotsenkoFateevAbsKernelENNReal_def,
    Real.eNorm_eq_ofReal (dotsenkoFateevAbsKernel_nonneg _ _ _ _ _)]

/-- On configurations with `z i ≠ 0`, `z i ≠ 1`, and pairwise distinct coordinates,
`Complex.dotsenkoFateevAbsKernelENNReal` factors into `enorm` powers. -/
theorem dotsenkoFateevAbsKernelENNReal_eq_prod_enorm_rpow (σ τ θ : ℝ) (n : ℕ) {z : Fin n → ℂ}
    (hz0 : ∀ i, z i ≠ 0) (hz1 : ∀ i, z i ≠ 1) (hzd : ∀ i j, i ≠ j → z i ≠ z j) :
    dotsenkoFateevAbsKernelENNReal σ τ θ n z =
      (∏ i : Fin n, ‖z i‖ₑ ^ (2 * σ - 2) * ‖1 - z i‖ₑ ^ (2 * τ - 2)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ₑ ^ (4 * θ) := by
  rw [dotsenkoFateevAbsKernelENNReal_def, dotsenkoFateevAbsKernel_def,
    ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))]
  congr 1
  · rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (hz0 i)),
      ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz1 i).symm)),
      ofReal_norm, ofReal_norm]
  · rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
    rw [← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hzd i j hij))),
      ofReal_norm]

end Complex

namespace Real

/-! ### Real Selberg absolute kernel definition and basic API -/

/-- The absolute Selberg kernel on $\mathbb{R}^n$:
$$
  \prod_{i=0}^{n-1} |x_i|^{\sigma - 1}\,|1 - x_i|^{\tau - 1}
  \prod_{0 \le i < j < n} |x_i - x_j|^{2\theta}.
$$ -/
@[expose] noncomputable def selbergAbsKernel (σ τ θ : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, |x i| ^ (σ - 1) * |1 - x i| ^ (τ - 1)) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 * θ)

/-- Definitional unfolding of `Real.selbergAbsKernel`. -/
theorem selbergAbsKernel_def (σ τ θ : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    selbergAbsKernel σ τ θ n x =
      (∏ i : Fin n, |x i| ^ (σ - 1) * |1 - x i| ^ (τ - 1)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 * θ) := rfl

/-- In dimension $0$, `Real.selbergAbsKernel` is identically $1$. -/
@[simp, grind =]
theorem selbergAbsKernel_zero (σ τ θ : ℝ) (x : Fin 0 → ℝ) :
    selbergAbsKernel σ τ θ 0 x = 1 := by
  simp [selbergAbsKernel]

/-- `Real.selbergAbsKernel` is everywhere nonnegative. -/
theorem selbergAbsKernel_nonneg (σ τ θ : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ selbergAbsKernel σ τ θ n x := by
  rw [selbergAbsKernel_def]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Finset.prod_nonneg fun i _ ↦ ?_)
  · exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  · exact Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Measurability of `Real.selbergAbsKernel`. -/
theorem measurable_selbergAbsKernel (σ τ θ : ℝ) (n : ℕ) :
    Measurable (selbergAbsKernel σ τ θ n) := by
  have hfun : selbergAbsKernel σ τ θ n = fun x ↦
      (∏ i : Fin n, |x i| ^ (σ - 1) * |1 - x i| ^ (τ - 1)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 * θ) :=
    funext (selbergAbsKernel_def σ τ θ n)
  rw [hfun]
  refine (Finset.measurable_prod Finset.univ fun i _ ↦ ?_).mul
    (Finset.measurable_prod Finset.univ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_)
  · exact (((continuous_apply i).abs.measurable).pow_const _).mul
      (((continuous_const.sub (continuous_apply i)).abs.measurable).pow_const _)
  · exact (((continuous_apply i).sub (continuous_apply j)).abs.measurable).pow_const _

end Real

namespace Complex

/-! ### Complex Dotsenko--Fateev cluster integrability and uniform box domination -/

private lemma prod_Ioi_mul_eq_prod_pow {n : ℕ} (f : Fin n → ℝ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i * f j) = ∏ i : Fin n, f i ^ (n - 1) := by
  have hsplit : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i * f j) =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, f i) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j := by
    simp_rw [Finset.prod_mul_distrib]
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j) =
      ∏ j : Fin n, ∏ _i ∈ Finset.Iio j, f j := by
    rw [← Finset.prod_sigma (Finset.univ : Finset (Fin n)) Finset.Ioi (fun p ↦ f p.2),
      ← Finset.prod_sigma (Finset.univ : Finset (Fin n)) Finset.Iio (fun p ↦ f p.1)]
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
        true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h; cases p₁; cases p₂; cases h; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and]
      exact hq
  rw [hsplit, hswap]
  simp_rw [Finset.prod_const]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hi : i.val < n := i.isLt
  rw [← pow_add, Fin.card_Ioi, Fin.card_Iio, show n - 1 - i.val + i.val = n - 1 by omega]

private lemma dotsenkoFateevAbsKernel_eq_chordalDFKernel (σ τ θ : ℝ) {n : ℕ} (hn : 0 < n)
    (z : Fin n → ℂ) :
    dotsenkoFateevAbsKernel σ τ θ n z =
      2 ^ ((n : ℝ) * (τ - 1)) *
        chordalDFKernel σ τ (1 - σ - τ - 2 * (n - 1 : ℝ) * θ) θ n z := by
  let α₂ := 1 - σ - τ - 2 * (n - 1 : ℝ) * θ
  have hrpow : ∀ a x : ℝ, 0 < x → (Real.sqrt x)⁻¹ ^ a = x ^ (-a / 2) := fun a x hx ↦ by
    rw [← Real.rpow_neg_one (Real.sqrt x), Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le,
      ← Real.rpow_mul hx.le]
    congr 1; ring
  have h1z : ∀ w : ℂ,
      onePointChordalDist w ((0 : ℂ) : OnePoint ℂ) ^ (2 * σ - 2) * (1 + ‖w‖ ^ 2) ^ (σ - 1) =
        ‖w‖ ^ (2 * σ - 2) := fun w ↦ by
    have hp : 0 < 1 + ‖w‖ ^ 2 := by positivity
    rw [chordalDist_coe_zero, div_eq_mul_inv,
      Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_assoc,
      hrpow _ _ hp, ← Real.rpow_add hp,
      show -(2 * σ - 2) / 2 + (σ - 1) = 0 by ring, Real.rpow_zero, mul_one]
  have h2z : ∀ w : ℂ,
      2 ^ (τ - 1) * onePointChordalDist w ((1 : ℂ) : OnePoint ℂ) ^ (2 * τ - 2) *
          (1 + ‖w‖ ^ 2) ^ (τ - 1) =
        ‖1 - w‖ ^ (2 * τ - 2) := fun w ↦ by
    have hp : 0 < 1 + ‖w‖ ^ 2 := by positivity
    rw [chordalDist_coe_one, div_eq_mul_inv, mul_inv,
      Real.mul_rpow (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))),
      Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg 2)) (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hrpow _ 2 zero_lt_two, hrpow _ _ hp]
    calc 2 ^ (τ - 1) * (‖1 - w‖ ^ (2 * τ - 2) * (2 ^ (-(2 * τ - 2) / 2) *
          (1 + ‖w‖ ^ 2) ^ (-(2 * τ - 2) / 2))) * (1 + ‖w‖ ^ 2) ^ (τ - 1)
        = ‖1 - w‖ ^ (2 * τ - 2) * (2 ^ (τ - 1) * 2 ^ (-(2 * τ - 2) / 2)) *
            ((1 + ‖w‖ ^ 2) ^ (-(2 * τ - 2) / 2) * (1 + ‖w‖ ^ 2) ^ (τ - 1)) := by ring
      _ = ‖1 - w‖ ^ (2 * τ - 2) * 2 ^ ((τ - 1) + -(2 * τ - 2) / 2) *
            (1 + ‖w‖ ^ 2) ^ (-(2 * τ - 2) / 2 + (τ - 1)) := by
            rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add hp]
      _ = ‖1 - w‖ ^ (2 * τ - 2) := by
            rw [show (τ - 1) + -(2 * τ - 2) / 2 = 0 by ring,
              show -(2 * τ - 2) / 2 + (τ - 1) = 0 by ring, Real.rpow_zero, Real.rpow_zero,
              mul_one, mul_one]
  have hinfz : ∀ w : ℂ,
      onePointChordalDist w (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) * sphericalDensityReal w =
        (1 + ‖w‖ ^ 2) ^ (σ - 1 + (τ - 1) + 2 * (n - 1 : ℝ) * θ) := fun w ↦ by
    have hp : 0 < 1 + ‖w‖ ^ 2 := by positivity
    rw [chordalDist_coe_infty, one_div, hrpow _ _ hp, sphericalDensityReal_def, ← Real.rpow_add hp]
    congr 1; simp only [α₂]; ring
  have hpair_eq : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ (4 * θ)) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ)) *
        ∏ i : Fin n, (1 + ‖z i‖ ^ 2) ^ (2 * (n - 1 : ℝ) * θ) := by
    have hfac : ∀ i j : Fin n, ‖z i - z j‖ ^ (4 * θ) =
        onePointChordalDist (z i) (z j) ^ (4 * θ) *
          ((1 + ‖z i‖ ^ 2) ^ (2 * θ) * (1 + ‖z j‖ ^ 2) ^ (2 * θ)) := fun i j ↦ by
      have hi : 0 < 1 + ‖z i‖ ^ 2 := by positivity
      have hj : 0 < 1 + ‖z j‖ ^ 2 := by positivity
      rw [chordalDist_coe_coe, div_eq_mul_inv, mul_inv,
        Real.mul_rpow (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (inv_nonneg.mpr (Real.sqrt_nonneg _))),
        Real.mul_rpow (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        hrpow _ _ hi, hrpow _ _ hj, show -(4 * θ) / 2 = -(2 * θ) by ring]
      calc ‖z i - z j‖ ^ (4 * θ)
          = ‖z i - z j‖ ^ (4 * θ) * ((1 + ‖z i‖ ^ 2) ^ (-(2 * θ) + 2 * θ) *
              (1 + ‖z j‖ ^ 2) ^ (-(2 * θ) + 2 * θ)) := by
              rw [neg_add_cancel, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
        _ = _ := by rw [Real.rpow_add hi, Real.rpow_add hj]; ring
    calc (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ‖z i - z j‖ ^ (4 * θ))
        = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ) *
            ((1 + ‖z i‖ ^ 2) ^ (2 * θ) * (1 + ‖z j‖ ^ 2) ^ (2 * θ)) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hfac i j
      _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ)) *
            ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (1 + ‖z i‖ ^ 2) ^ (2 * θ) * (1 + ‖z j‖ ^ 2) ^ (2 * θ) := by
          simp_rw [Finset.prod_mul_distrib]
      _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ)) *
            ∏ i : Fin n, (1 + ‖z i‖ ^ 2) ^ (2 * (n - 1 : ℝ) * θ) := by
          congr 1; rw [prod_Ioi_mul_eq_prod_pow]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi : 0 < 1 + ‖z i‖ ^ 2 := by positivity
          rw [← Real.rpow_natCast, ← Real.rpow_mul hi.le, Nat.cast_sub (Nat.succ_le_of_lt hn),
            Nat.cast_one]
          congr 1; ring
  have h2pow : 2 ^ ((n : ℝ) * (τ - 1)) = ∏ _i : Fin n, (2 : ℝ) ^ (τ - 1) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, mul_comm]
  rw [dotsenkoFateevAbsKernel_def, chordalDFKernel_def, h2pow, hpair_eq]
  calc (∏ i : Fin n, ‖z i‖ ^ (2 * σ - 2) * ‖1 - z i‖ ^ (2 * τ - 2)) *
        ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ)) *
          ∏ i : Fin n, (1 + ‖z i‖ ^ 2) ^ (2 * (n - 1 : ℝ) * θ))
      = ((∏ i : Fin n, ‖z i‖ ^ (2 * σ - 2) * ‖1 - z i‖ ^ (2 * τ - 2)) *
            ∏ i : Fin n, (1 + ‖z i‖ ^ 2) ^ (2 * (n - 1 : ℝ) * θ)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ) := by
          ring
    _ = ((∏ i : Fin n, (‖z i‖ ^ (2 * σ - 2) * ‖1 - z i‖ ^ (2 * τ - 2)) *
            (1 + ‖z i‖ ^ 2) ^ (2 * (n - 1 : ℝ) * θ))) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ) := by
          rw [← Finset.prod_mul_distrib]
    _ = ((∏ i : Fin n, (2 : ℝ) ^ (τ - 1)) *
          (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * σ - 2) *
              onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * τ - 2) *
              onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ -
                2) * sphericalDensityReal (z i))) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ) := by
          congr 1; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← h1z (z i), ← h2z (z i)]
          have hi : 0 < 1 + ‖z i‖ ^ 2 := by positivity
          calc onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * σ - 2) * (1 +
            ‖z i‖ ^ 2) ^ (σ - 1) *
                (2 ^ (τ - 1) * onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * τ - 2) *
                  (1 + ‖z i‖ ^ 2) ^ (τ - 1)) *
                (1 + ‖z i‖ ^ 2) ^ (2 * (n - 1 : ℝ) * θ)
              = 2 ^ (τ - 1) * (onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * σ - 2) *
                  onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * τ - 2) *
                  ((1 + ‖z i‖ ^ 2) ^ (σ - 1) * (1 + ‖z i‖ ^ 2) ^ (τ - 1) *
                    (1 + ‖z i‖ ^ 2) ^ (2 * (n - 1 : ℝ) * θ))) := by ring
            _ = 2 ^ (τ - 1) * (onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * σ - 2) *
                  onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * τ - 2) *
                  (1 + ‖z i‖ ^ 2) ^ (σ - 1 + (τ - 1) + 2 * (n - 1 : ℝ) * θ)) := by
                  rw [← Real.rpow_add hi, ← Real.rpow_add hi]
            _ = 2 ^ (τ - 1) * (onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * σ - 2) *
                  onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * τ - 2) *
                  (onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) *
                    sphericalDensityReal (z i))) := by rw [← hinfz (z i)]
            _ = _ := by ring
    _ = _ := by ring

/-- In dimension $0$, `Complex.dotsenkoFateevAbsKernel` is integrable on $\mathbb{C}^0$. -/
theorem integrable_dotsenkoFateevAbsKernel_zero (σ τ θ : ℝ) :
    Integrable (dotsenkoFateevAbsKernel σ τ θ 0) := by
  have hfun : dotsenkoFateevAbsKernel σ τ θ 0 = fun _ ↦ 1 :=
    funext (dotsenkoFateevAbsKernel_zero σ τ θ)
  rw [hfun]
  refine integrable_const 1

/-- Under the Forrester--Warnaar convergence conditions, `Complex.dotsenkoFateevAbsKernel` is
integrable on $\mathbb{C}^n$. -/
theorem integrable_dotsenkoFateevAbsKernel {σ τ θ : ℝ} {n : ℕ} (hn : 0 < n)
    (hσ : 0 < σ) (hτ : 0 < τ) (hθ : -(1 : ℝ) / n < θ)
    (hσθ : 0 < σ + (n - 1 : ℝ) * θ) (hτθ : 0 < τ + (n - 1 : ℝ) * θ)
    (hστθ₁ : σ + τ + 2 * (n - 1 : ℝ) * θ < 1)
    (hστθ₂ : σ + τ + (n - 1 : ℝ) * θ < 1) :
    Integrable (dotsenkoFateevAbsKernel σ τ θ n) := by
  have hfun : dotsenkoFateevAbsKernel σ τ θ n = fun z ↦
      2 ^ ((n : ℝ) * (τ - 1)) *
        chordalDFKernel σ τ (1 - σ - τ - 2 * (n - 1 : ℝ) * θ) θ n z :=
    funext (dotsenkoFateevAbsKernel_eq_chordalDFKernel σ τ θ hn)
  rw [hfun]
  exact (integrable_chordalDFKernel hn hσ hτ (by linarith) hθ hσθ hτθ
    (by linarith)).const_mul _

/-- Under the Forrester--Warnaar convergence conditions, the `ℝ≥0∞`-valued kernel
`Complex.dotsenkoFateevAbsKernelENNReal` has finite Lebesgue integral on $\mathbb{C}^n$. -/
theorem lintegral_dotsenkoFateevAbsKernelENNReal_lt_top {σ τ θ : ℝ} {n : ℕ} (hn : 0 < n)
    (hσ : 0 < σ) (hτ : 0 < τ) (hθ : -(1 : ℝ) / n < θ)
    (hσθ : 0 < σ + (n - 1 : ℝ) * θ) (hτθ : 0 < τ + (n - 1 : ℝ) * θ)
    (hστθ₁ : σ + τ + 2 * (n - 1 : ℝ) * θ < 1)
    (hστθ₂ : σ + τ + (n - 1 : ℝ) * θ < 1) :
    (∫⁻ z : Fin n → ℂ, dotsenkoFateevAbsKernelENNReal σ τ θ n z) < ⊤ := by
  have hint :=
    (integrable_dotsenkoFateevAbsKernel hn hσ hτ hθ hσθ hτθ hστθ₁ hστθ₂).hasFiniteIntegral
  rw [HasFiniteIntegral] at hint
  simpa only [dotsenkoFateevAbsKernelENNReal_eq_enorm] using hint

/-- Uniform integrable domination on compact parameter boxes inside the Forrester--Warnaar
convergence region for `Complex.dotsenkoFateevAbsKernel`. -/
theorem exists_integrable_dom_dotsenkoFateev {n : ℕ} (hn : 0 < n)
    {σ₀ σ₁ τ₀ τ₁ θ₀ θ₁ : ℝ} (hθ₀₁ : θ₀ ≤ θ₁)
    (hσ₀ : 0 < σ₀) (hτ₀ : 0 < τ₀) (hθ₀ : -(1 : ℝ) / n < θ₀)
    (hσθ : 0 < σ₀ + (n - 1 : ℝ) * θ₀) (hτθ : 0 < τ₀ + (n - 1 : ℝ) * θ₀)
    (hστθ₁ : σ₁ + τ₁ + 2 * (n - 1 : ℝ) * θ₁ < 1)
    (hστθ₂ : σ₁ + τ₁ + (n - 1 : ℝ) * θ₁ < 1) :
    ∃ g : (Fin n → ℂ) → ℝ, Integrable g ∧
      ∀ ⦃σ τ θ : ℝ⦄, σ ∈ Icc σ₀ σ₁ → τ ∈ Icc τ₀ τ₁ → θ ∈ Icc θ₀ θ₁ →
        ∀ z : Fin n → ℂ, dotsenkoFateevAbsKernel σ τ θ n z ≤ g z := by
  classical
  have hn1 : (0 : ℝ) ≤ n - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let good : Set (Fin n → ℂ) :=
    {z | (∀ i, z i ≠ 0) ∧ (∀ i, z i ≠ 1) ∧ (∀ i j, i ≠ j → z i ≠ z j)}
  have hgood_null : volume goodᶜ = 0 := by
    have hsub : goodᶜ ⊆ (⋃ i : Fin n, {z : Fin n → ℂ | z i = 0}) ∪
        (⋃ i : Fin n, {z : Fin n → ℂ | z i = 1}) ∪
        ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {z : Fin n → ℂ | z i = z j} := by
      intro z hz
      simp only [mem_compl_iff, good, mem_ofPred_eq, not_and, not_forall, not_not] at hz
      by_cases h0 : ∃ i, z i = 0
      · obtain ⟨i, hi⟩ := h0; left; left; exact mem_iUnion.mpr ⟨i, hi⟩
      · push Not at h0
        by_cases h1 : ∃ i, z i = 1
        · obtain ⟨i, hi⟩ := h1; left; right; exact mem_iUnion.mpr ⟨i, hi⟩
        · push Not at h1
          obtain ⟨i, j, hij, hzij⟩ := hz h0 h1
          right; exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, hzij⟩⟩⟩
    refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_) ?_)
    · rw [measure_iUnion_null_iff]; intro i
      exact (Measure.pi_eval_preimage_null (fun _ : Fin n ↦ (volume : Measure ℂ))
        (by simp : (volume : Measure ℂ) {0} = 0))
    · rw [measure_iUnion_null_iff]; intro i
      exact (Measure.pi_eval_preimage_null (fun _ : Fin n ↦ (volume : Measure ℂ))
        (by simp : (volume : Measure ℂ) {1} = 0))
    · rw [measure_iUnion_null_iff]; intro i
      rw [measure_iUnion_null_iff]; intro j
      rw [measure_iUnion_null_iff]; intro hij
      rw [volume_pi]
      exact measure_pi_coord_eq_null volume
        (isClosed_eq continuous_fst continuous_snd).measurableSet
        (fun x ↦ measure_singleton x) hij
  have hchordal_mono : ∀ ⦃z : Fin n → ℂ⦄, z ∈ good →
      ∀ ⦃a₀ a b₀ b c₀ c t₀ t : ℝ⦄, a₀ ≤ a → b₀ ≤ b → c₀ ≤ c → t₀ ≤ t →
      chordalDFKernel a b c t n z ≤ chordalDFKernel a₀ b₀ c₀ t₀ n z := by
    intro z hz a₀ a b₀ b c₀ c t₀ t ha hb hc ht
    have hz0 : ∀ i, 0 < onePointChordalDist (z i : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) := fun i ↦
      chordalDist_pos_of_ne (hz.1 i)
    have hz1 : ∀ i, 0 < onePointChordalDist (z i : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) := fun i ↦
      chordalDist_pos_of_ne (hz.2.1 i)
    have hz2 : ∀ i, 0 < onePointChordalDist (z i : OnePoint ℂ) (∞ : OnePoint ℂ) := fun i ↦
      chordalDist_infty_pos (z i)
    have hzp : ∀ i j, i ≠ j → 0 < onePointChordalDist (z i : OnePoint ℂ) (z j : OnePoint ℂ) :=
      fun i j hij ↦ chordalDist_pos_of_ne (hz.2.2 i j hij)
    rw [chordalDFKernel_def, chordalDFKernel_def]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_)
      (Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦
        Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _) fun i _ ↦
        Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
          fun j hj ↦ ?_)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
      (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
        (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
        (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)) (sphericalDensityReal_nonneg _))
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
        (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
        (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)) (sphericalDensityReal_nonneg _)
    · refine mul_le_mul_of_nonneg_right ?_ (sphericalDensityReal_nonneg _)
      refine mul_le_mul (mul_le_mul
        (Real.rpow_le_rpow_of_exponent_ge (hz0 i) (onePointChordalDist_le_one _ _) (by linarith))
        (Real.rpow_le_rpow_of_exponent_ge (hz1 i) (onePointChordalDist_le_one _ _) (by linarith))
        (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
        (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
        (Real.rpow_le_rpow_of_exponent_ge (hz2 i) (onePointChordalDist_le_one _ _) (by linarith))
        (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
        (mul_nonneg (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
          (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
    · exact Real.rpow_le_rpow_of_exponent_ge (hzp _ _ (Finset.mem_Ioi.mp hj).ne)
        (onePointChordalDist_le_one _ _) (by linarith)
  let g_nonneg : (Fin n → ℂ) → ℝ := fun z ↦
    2 ^ ((n : ℝ) * (τ₁ - 1)) *
      chordalDFKernel σ₀ τ₀ (1 - σ₁ - τ₁ - 2 * (n - 1 : ℝ) * θ₁) 0 n z
  have hg_nonneg_int : Integrable g_nonneg := by
    refine Integrable.const_mul ?_ _
    have hneg1n : -(1 : ℝ) / n < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hn)
    refine integrable_chordalDFKernel hn hσ₀ hτ₀ (by linarith) hneg1n
      (by linarith) (by linarith) ?_
    rcases le_or_gt 0 θ₁ with hθ₁_nn | hθ₁_neg
    · linarith [mul_nonneg hn1 hθ₁_nn]
    · linarith
  have hg_nonneg_dom : ∀ ⦃σ τ θ : ℝ⦄, σ ∈ Icc σ₀ σ₁ → τ ∈ Icc τ₀ τ₁ →
      θ ∈ Icc θ₀ θ₁ → 0 ≤ θ → ∀ ⦃z : Fin n → ℂ⦄, z ∈ good →
      dotsenkoFateevAbsKernel σ τ θ n z ≤ g_nonneg z := by
    intro σ τ θ hσ hτ hθ hθ_nn z hz
    rw [dotsenkoFateevAbsKernel_eq_chordalDFKernel σ τ θ hn]
    have h2 : (2 : ℝ) ^ ((n : ℝ) * (τ - 1)) ≤ 2 ^ ((n : ℝ) * (τ₁ - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [hτ.2])
    have hk := hchordal_mono hz hσ.1 hτ.1
      (show 1 - σ₁ - τ₁ - 2 * (n - 1 : ℝ) * θ₁ ≤ 1 - σ - τ - 2 * (n - 1 : ℝ) * θ by
        nlinarith [hσ.2, hτ.2, hθ.2, hn1]) hθ_nn
    exact mul_le_mul h2 hk (chordalDFKernel_nonneg _ _ _ _ _ _)
      (Real.rpow_pos_of_pos zero_lt_two _).le
  let b_neg := min θ₁ 0
  let δ₂ := 1 - σ₁ - τ₁ - (n - 1 : ℝ) * θ₁
  have hδ₂ : 0 < δ₂ := by linarith
  obtain ⟨M, hM_pos, hM_step⟩ : ∃ M : ℕ, 0 < M ∧
      (n - 1 : ℝ) * (max 0 (b_neg - θ₀)) / M < δ₂ / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((n - 1 : ℝ) * (max 0 (b_neg - θ₀)) / (δ₂ / 2))
    refine ⟨M + 1, Nat.succ_pos M, ?_⟩
    have hMp : (0 : ℝ) < (M + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos M)
    have hlt : (n - 1 : ℝ) * (max 0 (b_neg - θ₀)) / (δ₂ / 2) < (M + 1 : ℕ) :=
      hM.trans (by exact_mod_cast Nat.lt_succ_self M)
    rw [div_lt_iff₀ (half_pos hδ₂)] at hlt
    rw [div_lt_iff₀ hMp]; linarith
  let t : ℕ → ℝ := fun k ↦ θ₀ + (k : ℝ) * (b_neg - θ₀) / M
  let α₂k : ℕ → ℝ := fun k ↦ 1 - σ₁ - τ₁ - 2 * (n - 1 : ℝ) * t (k + 1)
  let g_neg_k : Fin M → (Fin n → ℂ) → ℝ := fun k z ↦
    2 ^ ((n : ℝ) * (τ₁ - 1)) * chordalDFKernel σ₀ τ₀ (α₂k k.val) (t k.val) n z
  have hg_neg_int : θ₀ < 0 → ∀ k : Fin M, Integrable (g_neg_k k) := fun hθ₀_neg k ↦ by
    have hb_ge : θ₀ ≤ b_neg := le_min hθ₀₁ hθ₀_neg.le
    have htk_ge : θ₀ ≤ t k.val := by
      simp only [t]; have : 0 ≤ (k.val : ℝ) * (b_neg - θ₀) / M := by positivity
      linarith
    have htk1_le : t (k.val + 1) ≤ b_neg := by
      simp only [t]
      have hkle : ((k.val + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast k.isLt
      have hdiv : ((k.val + 1 : ℕ) : ℝ) * (b_neg - θ₀) / M ≤ b_neg - θ₀ := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
        nlinarith [sub_nonneg.mpr hb_ge]
      linarith
    have htk1_θ₁ : t (k.val + 1) ≤ θ₁ := htk1_le.trans (min_le_left _ _)
    have hα₂k_pos : 0 < α₂k k.val := by
      simp only [α₂k]
      nlinarith [hστθ₁, htk1_θ₁, hn1]
    have hα₂k_θ : 0 < α₂k k.val + (n - 1 : ℝ) * t k.val := by
      simp only [α₂k, t]
      have hstep_le : (n - 1 : ℝ) * (b_neg - θ₀) / M ≤
          (n - 1 : ℝ) * max 0 (b_neg - θ₀) / M := by
        gcongr; exact le_max_right _ _
      have heq : 1 - σ₁ - τ₁ - 2 * (n - 1 : ℝ) * (θ₀ + ((k.val + 1 : ℕ) : ℝ) * (b_neg - θ₀) / M) +
            (n - 1 : ℝ) * (θ₀ + (k.val : ℝ) * (b_neg - θ₀) / M) =
          1 - σ₁ - τ₁ - (n - 1 : ℝ) * (θ₀ + ((k.val + 1 : ℕ) : ℝ) * (b_neg - θ₀) / M) -
            (n - 1 : ℝ) * (b_neg - θ₀) / M := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rw [heq]
      have htk1_bound : 1 - σ₁ - τ₁ - (n - 1 : ℝ) * t (k.val + 1) ≥ δ₂ := by
        simp only [δ₂]; nlinarith [htk1_θ₁, hn1]
      dsimp only [t] at htk1_bound
      linarith [hM_step]
    refine (integrable_chordalDFKernel hn hσ₀ hτ₀ hα₂k_pos (hθ₀.trans_le htk_ge)
      (by nlinarith [hσθ, htk_ge, hn1]) (by nlinarith [hτθ, htk_ge, hn1]) hα₂k_θ).const_mul _
  let g_core : (Fin n → ℂ) → ℝ := fun z ↦
    (if 0 ≤ θ₁ then g_nonneg z else 0) +
      if θ₀ < 0 then ∑ k : Fin M, g_neg_k k z else 0
  have hg_core_int : Integrable g_core := by
    refine Integrable.add ?_ ?_
    · by_cases h : 0 ≤ θ₁
      · simp only [h, ↓reduceIte]; exact hg_nonneg_int
      · simp only [h, ↓reduceIte]; exact integrable_zero _ _ _
    · by_cases h : θ₀ < 0
      · simp only [h, ↓reduceIte]
        have hsum : ∀ S : Finset (Fin M), Integrable (fun z ↦ ∑ k ∈ S, g_neg_k k z) := fun S ↦
          Finset.induction_on S
            (by have h0 : Integrable (fun _ : Fin n → ℂ ↦ (0 : ℝ)) volume := integrable_zero _ _ _
                simpa only [Finset.sum_empty] using h0)
            fun a s has ih ↦ by
              simp_rw [Finset.sum_insert has]
              exact (hg_neg_int h a).add ih
        exact hsum Finset.univ
      · simp only [h, ↓reduceIte]; exact integrable_zero _ _ _
  have hg_core_dom : ∀ ⦃σ τ θ : ℝ⦄, σ ∈ Icc σ₀ σ₁ → τ ∈ Icc τ₀ τ₁ →
      θ ∈ Icc θ₀ θ₁ → ∀ ⦃z : Fin n → ℂ⦄, z ∈ good →
      dotsenkoFateevAbsKernel σ τ θ n z ≤ g_core z := by
    intro σ τ θ hσ hτ hθ z hz
    by_cases hθ_nn : 0 ≤ θ
    · have hθ₁_nn : 0 ≤ θ₁ := hθ_nn.trans hθ.2
      have h1 := hg_nonneg_dom hσ hτ hθ hθ_nn hz
      have hnn : 0 ≤ if θ₀ < 0 then ∑ k : Fin M, g_neg_k k z else 0 := by
        split_ifs
        · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
            (Real.rpow_pos_of_pos zero_lt_two _).le (chordalDFKernel_nonneg _ _ _ _ _ _)
        · exact le_rfl
      dsimp only [g_core]; simp only [hθ₁_nn, ↓reduceIte]; linarith
    · have hθ_neg : θ < 0 := not_le.mp hθ_nn
      have hθ₀_neg : θ₀ < 0 := hθ.1.trans_lt hθ_neg
      have hθ_le_b : θ ≤ b_neg := le_min hθ.2 hθ_neg.le
      have hb_ge : θ₀ ≤ b_neg := hθ.1.trans hθ_le_b
      have hex_k : ∃ k : Fin M, θ ∈ Icc (t k.val) (t (k.val + 1)) := by
        by_cases hlen : b_neg = θ₀
        · refine ⟨⟨0, hM_pos⟩, ?_, ?_⟩
          · simp only [t, hlen, sub_self, mul_zero, zero_div, add_zero]; exact hθ.1
          · simp only [t, hlen, sub_self, mul_zero, zero_div, add_zero]; exact hθ_le_b.trans hlen.le
        · have hdiff : 0 < b_neg - θ₀ := sub_pos.mpr (lt_of_le_of_ne hb_ge (Ne.symm hlen))
          have hstep_pos : 0 < (b_neg - θ₀) / M := div_pos hdiff (Nat.cast_pos.mpr hM_pos)
          let idx := Nat.floor ((θ - θ₀) / ((b_neg - θ₀) / M))
          have hidx_nonneg : 0 ≤ (θ - θ₀) / ((b_neg - θ₀) / M) :=
            div_nonneg (sub_nonneg.mpr hθ.1) hstep_pos.le
          have hidx_le : (θ - θ₀) / ((b_neg - θ₀) / M) ≤ M := by
            rw [div_le_iff₀ hstep_pos]
            calc θ - θ₀ ≤ b_neg - θ₀ := sub_le_sub_right hθ_le_b _
              _ = M * ((b_neg - θ₀) / M) := by field_simp [(Nat.cast_pos.mpr hM_pos).ne']
          by_cases htop : idx < M
          · refine ⟨⟨idx, htop⟩, ?_, ?_⟩
            · have hfl : (idx : ℝ) * ((b_neg - θ₀) / M) ≤ θ - θ₀ := by
                change (Nat.floor ((θ - θ₀) / ((b_neg - θ₀) / M)) : ℝ) * _ ≤ _
                exact (le_div_iff₀ hstep_pos).mp (Nat.floor_le hidx_nonneg)
              simp only [t]; rw [mul_div_assoc]; linarith
            · have hlt : θ - θ₀ ≤ ((idx : ℝ) + 1) * ((b_neg - θ₀) / M) := by
                change _ ≤ (Nat.floor ((θ - θ₀) / ((b_neg - θ₀) / M)) + 1 : ℝ) * _
                exact (div_le_iff₀ hstep_pos).mp
                  (Nat.lt_floor_add_one ((θ - θ₀) / ((b_neg - θ₀) / M))).le
              simp only [t, Nat.cast_add, Nat.cast_one]; rw [mul_div_assoc]; linarith
          · have hgeM : (M : ℝ) ≤ idx := by exact_mod_cast not_lt.mp htop
            have hfl := Nat.floor_le hidx_nonneg
            have hθ_eq : θ = b_neg := by
              have h1 := hgeM.trans hfl
              rw [le_div_iff₀ hstep_pos] at h1
              have h2 : M * ((b_neg - θ₀) / M) = b_neg - θ₀ := by
                field_simp [(Nat.cast_pos.mpr hM_pos).ne']
              linarith
            refine ⟨⟨M - 1, Nat.sub_lt hM_pos one_pos⟩, ?_, ?_⟩
            · simp only [t]
              have hM1 : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
              have : ((M - 1 : ℕ) : ℝ) * (b_neg - θ₀) / M ≤ b_neg - θ₀ := by
                rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
                nlinarith [hdiff]
              linarith [hθ_eq]
            · simp only [t]; rw [show M - 1 + 1 = M from Nat.sub_add_cancel hM_pos]
              rw [show θ₀ + (M : ℝ) * (b_neg - θ₀) / M = b_neg by
                field_simp [(Nat.cast_pos.mpr hM_pos).ne']; ring]
              exact hθ_le_b
      obtain ⟨k, htk_le, htk1_ge⟩ := hex_k
      have hdom_k : dotsenkoFateevAbsKernel σ τ θ n z ≤ g_neg_k k z := by
        rw [dotsenkoFateevAbsKernel_eq_chordalDFKernel σ τ θ hn]
        have h2 : (2 : ℝ) ^ ((n : ℝ) * (τ - 1)) ≤ 2 ^ ((n : ℝ) * (τ₁ - 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith [hτ.2])
        have hk := hchordal_mono hz hσ.1 hτ.1
          (show α₂k k.val ≤ 1 - σ - τ - 2 * (n - 1 : ℝ) * θ by
            simp only [α₂k]; nlinarith [hσ.2, hτ.2, htk1_ge, hn1]) htk_le
        exact mul_le_mul h2 hk (chordalDFKernel_nonneg _ _ _ _ _ _)
          (Real.rpow_pos_of_pos zero_lt_two _).le
      have hsum_le : g_neg_k k z ≤ ∑ j : Fin M, g_neg_k j z :=
        Finset.single_le_sum (f := fun j : Fin M ↦ g_neg_k j z)
          (fun j _ ↦ mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
            (chordalDFKernel_nonneg _ _ _ _ _ _)) (Finset.mem_univ k)
      have hnn1 : 0 ≤ if 0 ≤ θ₁ then g_nonneg z else 0 := by
        split_ifs
        · exact mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
            (chordalDFKernel_nonneg _ _ _ _ _ _)
        · exact le_rfl
      dsimp only [g_core]; simp only [hθ₀_neg, ↓reduceIte]; linarith
  let g_null : (Fin n → ℂ) → ℝ := fun z ↦
    (∏ i : Fin n, (1 + ‖z i‖ ^ (2 * σ₀ - 2) + ‖z i‖ ^ (2 * σ₁ - 2)) *
        (1 + ‖1 - z i‖ ^ (2 * τ₀ - 2) + ‖1 - z i‖ ^ (2 * τ₁ - 2))) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 + ‖z i - z j‖ ^ (4 * θ₀) + ‖z i - z j‖ ^ (4 * θ₁))
  let g : (Fin n → ℂ) → ℝ := fun z ↦ if z ∈ good then g_core z else g_null z
  have hg_int : Integrable g := by
    have hae : g =ᵐ[volume] g_core := by
      have hcompl : ∀ᵐ z : Fin n → ℂ, z ∈ good := by rw [ae_iff]; convert hgood_null
      filter_upwards [hcompl] with z hz
      simp [g, hz]
    refine hg_core_int.congr hae.symm
  refine ⟨g, hg_int, fun σ τ θ hσ hτ hθ z ↦ ?_⟩
  by_cases hz : z ∈ good
  · simp only [g, hz, ↓reduceIte]; exact hg_core_dom hσ hτ hθ hz
  · simp only [g, hz, ↓reduceIte]
    have hpow_box : ∀ {u a₀ a a₁ : ℝ}, 0 ≤ u → a₀ ≤ a → a ≤ a₁ →
        u ^ a ≤ 1 + u ^ a₀ + u ^ a₁ := fun {u a₀ a a₁} hu ha0 ha1 ↦ by
      rcases hu.eq_or_lt with rfl | hup
      · by_cases ha : a = 0
        · subst ha; rw [Real.rpow_zero]
          linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) a₀, Real.rpow_nonneg (le_refl (0 : ℝ)) a₁]
        · rw [Real.zero_rpow ha]
          linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) a₀, Real.rpow_nonneg (le_refl (0 : ℝ)) a₁]
      · rcases le_or_gt u 1 with hu1 | hu1
        · calc u ^ a ≤ u ^ a₀ := Real.rpow_le_rpow_of_exponent_ge hup hu1 ha0
            _ ≤ 1 + u ^ a₀ + u ^ a₁ := by linarith [Real.rpow_nonneg hu a₁]
        · calc u ^ a ≤ u ^ a₁ := Real.rpow_le_rpow_of_exponent_le hu1.le ha1
            _ ≤ 1 + u ^ a₀ + u ^ a₁ := by linarith [Real.rpow_nonneg hu a₀]
    rw [dotsenkoFateevAbsKernel_def]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
        fun i _ ↦ mul_le_mul (hpow_box (norm_nonneg _) (by linarith [hσ.1]) (by linarith [hσ.2]))
          (hpow_box (norm_nonneg _) (by linarith [hτ.1]) (by linarith [hτ.2]))
          (Real.rpow_nonneg (norm_nonneg _) _) (by positivity))
      (Finset.prod_le_prod₀ (fun i _ ↦ Finset.prod_nonneg fun j _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) fun i _ ↦
        Finset.prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun j _ ↦
          hpow_box (norm_nonneg _) (by linarith [hθ.1]) (by linarith [hθ.2]))
      (Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.prod_nonneg fun i _ ↦ by positivity)

end Complex

namespace Real

/-! ### Real Selberg cluster integrability on $(0, 1)^n$ and uniform box domination -/

/-- In dimension $0$, `Real.selbergAbsKernel` is integrable on $(0, 1)^0$. -/
theorem integrableOn_selbergAbsKernel_zero (σ τ θ : ℝ) :
    IntegrableOn (selbergAbsKernel σ τ θ 0) (Set.pi univ fun _ : Fin 0 ↦ Ioo (0 : ℝ) 1) := by
  have hfun : selbergAbsKernel σ τ θ 0 = fun _ ↦ 1 := funext (selbergAbsKernel_zero σ τ θ)
  rw [hfun]
  exact integrableOn_const (by simp [volume_pi])

private lemma selberg_one_dim_le {σ τ x : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    |x| ^ (σ - 1) * |1 - x| ^ (τ - 1) ≤ 2 * realRootDist x ^ (min (min σ τ) 1 - 1) := by
  let α₀ := min (min σ τ) 1
  have hrx_pos : 0 < realRootDist x := realRootDist_pos hx
  have hα0_σ : α₀ ≤ σ := (min_le_left _ _).trans (min_le_left _ _)
  have hα0_τ : α₀ ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  have hx_pos : 0 < |x| := abs_pos.mpr hx.1.ne'
  have hx1_pos : 0 < |1 - x| := abs_pos.mpr (sub_pos.mpr hx.2).ne'
  have hx_le1 : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
  have hx1_le1 : |1 - x| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hx.2)]; linarith [hx.1]
  rcases le_total x (1 / 2) with hhalf | hhalf
  · have hmin : realRootDist x = |x| := by
      simp only [realRootDist_def, abs_of_pos hx.1, abs_of_pos (sub_pos.mpr hx.2)]
      exact min_eq_left (by linarith)
    have h1x_ge : (1 / 2 : ℝ) ≤ |1 - x| := by
      rw [abs_of_pos (sub_pos.mpr hx.2)]; linarith
    have h1x_le : |1 - x| ^ (τ - 1) ≤ 2 := by
      by_cases hτ1 : τ ≤ 1
      · calc |1 - x| ^ (τ - 1) ≤ (1 / 2 : ℝ) ^ (τ - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) h1x_ge (by linarith)
          _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ = 2 := by norm_num
      · exact (Real.rpow_le_one (abs_nonneg _) hx1_le1 (by linarith)).trans (by norm_num)
    calc |x| ^ (σ - 1) * |1 - x| ^ (τ - 1)
        ≤ realRootDist x ^ (α₀ - 1) * 2 := mul_le_mul
            (by rw [hmin]; exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by linarith))
            h1x_le (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hrx_pos.le _)
      _ = 2 * realRootDist x ^ (α₀ - 1) := mul_comm _ _
  · have hmin : realRootDist x = |1 - x| := by
      simp only [realRootDist_def, abs_of_pos hx.1, abs_of_pos (sub_pos.mpr hx.2)]
      exact min_eq_right (by linarith)
    have hx_ge : (1 / 2 : ℝ) ≤ |x| := by rw [abs_of_pos hx.1]; exact hhalf
    have hx_le : |x| ^ (σ - 1) ≤ 2 := by
      by_cases hσ1 : σ ≤ 1
      · calc |x| ^ (σ - 1) ≤ (1 / 2 : ℝ) ^ (σ - 1) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx_ge (by linarith)
          _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ = 2 := by norm_num
      · exact (Real.rpow_le_one (abs_nonneg _) hx_le1 (by linarith)).trans (by norm_num)
    exact mul_le_mul hx_le
      (by rw [hmin]; exact Real.rpow_le_rpow_of_exponent_ge hx1_pos hx1_le1 (by linarith))
      (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)

/-- On $(0, 1)^n$, `Real.selbergAbsKernel` is integrable under the Selberg convergence
conditions. -/
theorem integrableOn_selbergAbsKernel {σ τ θ : ℝ} {n : ℕ} (hn : 0 < n)
    (hσ : 0 < σ) (hτ : 0 < τ) (hθ : -(1 : ℝ) / n < θ)
    (hσθ : 0 < σ + (n - 1 : ℝ) * θ) (hτθ : 0 < τ + (n - 1 : ℝ) * θ) :
    IntegrableOn (selbergAbsKernel σ τ θ n) (Set.pi univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
  let μI : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hfin_I : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hsig_I : SigmaFinite μI := @IsFiniteMeasure.toSigmaFinite _ _ μI hfin_I
  have hpi_eq : (volume : Measure (Fin n → ℝ)).restrict
        (Set.pi univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1) =
      Measure.pi fun _ : Fin n ↦ μI := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [IntegrableOn, hpi_eq]
  refine ⟨(measurable_selbergAbsKernel σ τ θ n).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  let α₀ := min (min σ τ) 1
  have hα0_pos : 0 < α₀ := lt_min (lt_min hσ hτ) zero_lt_one
  have hα0_le : α₀ ≤ 1 := min_le_right _ _
  have hnull_Ioo : μI (Ioo (0 : ℝ) 1)ᶜ = 0 := by simp [μI]
  rcases le_or_gt 0 θ with hθ_nn | hθ_neg
  · let g1D : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (2 * realRootDist y ^ (α₀ - 1))
    have hg1D_meas : Measurable g1D :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_realRootDist.pow_const _))
    have hg1D_lt : (∫⁻ y : ℝ, g1D y ∂μI) < ⊤ := by
      have hcongr : (∫⁻ y : ℝ, g1D y ∂μI) = ∫⁻ y : ℝ, ENNReal.ofReal 2 *
          ({y : ℝ | 0 < realRootDist y ∧ realRootDist y ≤ 1}).indicator
            (fun y ↦ ENNReal.ofReal (realRootDist y ^ (α₀ - 1))) y ∂μI := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        have hmem : y ∈ {y : ℝ | 0 < realRootDist y ∧ realRootDist y ≤ 1} :=
          ⟨realRootDist_pos hy, realRootDist_le_one hy⟩
        rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul zero_le_two]
      rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((real_root_annulus_bound_pos (b := 1) zero_le_one (by linarith)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
    have hpt : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μI),
        ‖selbergAbsKernel σ τ θ n x‖ₑ ≤ ∏ i : Fin n, g1D (x i) := by
      have hpi_mem : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μI),
          x ∈ Set.pi univ (fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
        rw [← hpi_eq]; exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
      filter_upwards [hpi_mem] with x hx
      rw [Real.eNorm_eq_ofReal (selbergAbsKernel_nonneg _ _ _ _ _), selbergAbsKernel_def]
      have hpair_le1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 * θ)) ≤ 1 := by
        calc _ ≤ ∏ _i : Fin n, ∏ _j ∈ Finset.Ioi _i, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
                  Real.rpow_nonneg (abs_nonneg _) _)
                fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
                  fun j _ ↦ Real.rpow_le_one (abs_nonneg _)
                    (realPairDist_le_one (hx i (mem_univ _)) (hx j (mem_univ _))) (by linarith)
          _ = 1 := by simp
      have h1 : selbergAbsKernel σ τ θ n x ≤ ∏ i : Fin n, 2 * realRootDist (x i) ^ (α₀ - 1) := by
        rw [selbergAbsKernel_def]
        calc (∏ i : Fin n, |x i| ^ (σ - 1) * |1 - x i| ^ (τ - 1)) *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 * θ)
            ≤ (∏ i : Fin n, |x i| ^ (σ - 1) * |1 - x i| ^ (τ - 1)) * 1 :=
              mul_le_mul_of_nonneg_left hpair_le1 (Finset.prod_nonneg fun _ _ ↦
                mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
          _ = ∏ i : Fin n, |x i| ^ (σ - 1) * |1 - x i| ^ (τ - 1) := mul_one _
          _ ≤ ∏ i : Fin n, 2 * realRootDist (x i) ^ (α₀ - 1) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg (abs_nonneg _) _)) fun i _ ↦
                selberg_one_dim_le hσ.le hτ.le (hx i (mem_univ _))
      calc ENNReal.ofReal ((∏ i : Fin n, |x i| ^ (σ - 1) * |1 - x i| ^ (τ - 1)) *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 * θ))
          ≤ ENNReal.ofReal (∏ i : Fin n, 2 * realRootDist (x i) ^ (α₀ - 1)) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ∏ i : Fin n, g1D (x i) := ENNReal.ofReal_prod_of_nonneg fun i _ ↦
            mul_nonneg zero_le_two (Real.rpow_nonneg (realRootDist_pos (hx i (mem_univ _))).le _)
    have hprod_lt : (∫⁻ x : Fin n → ℝ, ∏ i : Fin n, g1D (x i) ∂(Measure.pi fun _ ↦ μI)) < ⊤ := by
      have hg_int : Integrable (fun y ↦ (g1D y).toReal) μI := by
        refine ⟨hg1D_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        have hto : ∀ y, ENNReal.ofReal ‖(g1D y).toReal‖ = g1D y := fun y ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
        simpa only [hto] using hg1D_lt
      have hfin := (Integrable.fintype_prod (f := fun _ : Fin n ↦ fun y ↦ (g1D y).toReal)
        (μ := fun _ : Fin n ↦ μI) (fun _ ↦ hg_int)).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at hfin
      convert hfin using 1
      refine lintegral_congr fun x ↦ ?_
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal ENNReal.ofReal_ne_top).symm
    exact (lintegral_mono_ae hpt).trans_lt hprod_lt
  · have hpt : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μI),
        ‖selbergAbsKernel σ τ θ n x‖ₑ ≤ ENNReal.ofReal (2 ^ n) *
          ({x : Fin n → ℝ | (∀ i, 0 < realRootDist (x i)) ∧
              (∀ i j, i ≠ j → 0 < realPairDist (x i) (x j))}).indicator
            (fun x ↦ (∏ i : Fin n, ENNReal.ofReal (realRootDist (x i) ^ (1 * (α₀ - 1)))) *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                ENNReal.ofReal (realPairDist (x i) (x j) ^ (2 * 1 * θ))) x := by
      have hpi_mem : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μI),
          x ∈ Set.pi univ (fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
        rw [← hpi_eq]; exact ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
      filter_upwards [hpi_mem] with x hx
      rw [Real.eNorm_eq_ofReal (selbergAbsKernel_nonneg _ _ _ _ _)]
      by_cases hxp : ∀ i j, i ≠ j → 0 < realPairDist (x i) (x j)
      · have hxr : ∀ i, 0 < realRootDist (x i) := fun i ↦ realRootDist_pos (hx i (mem_univ _))
        have hmem : x ∈ {x : Fin n → ℝ | (∀ i, 0 < realRootDist (x i)) ∧
            (∀ i j, i ≠ j → 0 < realPairDist (x i) (x j))} := ⟨hxr, hxp⟩
        rw [indicator_of_mem hmem]
        have h1 : selbergAbsKernel σ τ θ n x ≤
            2 ^ n * ((∏ i : Fin n, realRootDist (x i) ^ (1 * (α₀ - 1))) *
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, realPairDist (x i) (x j) ^ (2 * 1 * θ)) := by
          rw [selbergAbsKernel_def]
          have hleft : (∏ i : Fin n, |x i| ^ (σ - 1) * |1 - x i| ^ (τ - 1)) ≤
              2 ^ n * ∏ i : Fin n, realRootDist (x i) ^ (1 * (α₀ - 1)) := by
            calc (∏ i : Fin n, |x i| ^ (σ - 1) * |1 - x i| ^ (τ - 1))
                ≤ ∏ i : Fin n, 2 * realRootDist (x i) ^ (α₀ - 1) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                    (Real.rpow_nonneg (abs_nonneg _) _)) fun i _ ↦
                    selberg_one_dim_le hσ.le hτ.le (hx i (mem_univ _))
              _ = 2 ^ n * ∏ i : Fin n, realRootDist (x i) ^ (1 * (α₀ - 1)) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                    Fintype.card_fin]
                  simp only [one_mul]
          have hright : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 * θ)) =
              ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, realPairDist (x i) (x j) ^ (2 * 1 * θ) :=
            Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
              simp only [realPairDist_def, mul_one]
          rw [hright, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hleft (Finset.prod_nonneg fun _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by
              rw [realPairDist_def]; exact abs_nonneg _) _)
        calc ENNReal.ofReal (selbergAbsKernel σ τ θ n x)
            ≤ ENNReal.ofReal (2 ^ n * ((∏ i : Fin n, realRootDist (x i) ^ (1 * (α₀ - 1))) *
                ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, realPairDist (x i) (x j) ^ (2 * 1 * θ))) :=
              ENNReal.ofReal_le_ofReal h1
          _ = ENNReal.ofReal (2 ^ n) * ((∏ i : Fin n, ENNReal.ofReal
                (realRootDist (x i) ^ (1 * (α₀ - 1)))) *
                ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ENNReal.ofReal
                  (realPairDist (x i) (x j) ^ (2 * 1 * θ))) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul
                  (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (hxr _).le _),
                ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (hxr _).le _,
                ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
                  Real.rpow_nonneg (by rw [realPairDist_def]; exact abs_nonneg _) _]
              congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_
              exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
                Real.rpow_nonneg (by rw [realPairDist_def]; exact abs_nonneg _) _
      · push Not at hxp
        obtain ⟨i₀, j₀, hij, hle0⟩ := hxp
        have hp0 : |x i₀ - x j₀| = 0 := by
          rw [realPairDist_def] at hle0
          exact le_antisymm hle0 (abs_nonneg _)
        have hpair0 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (2 * θ)) = 0 := by
          rcases hij.lt_or_gt with hlt | hgt
          · exact Finset.prod_eq_zero (Finset.mem_univ i₀) <|
              Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt)
                (by rw [hp0, Real.zero_rpow (by linarith)])
          · exact Finset.prod_eq_zero (Finset.mem_univ j₀) <|
              Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) (by
                rw [abs_sub_comm, hp0, Real.zero_rpow (by linarith)])
        simp [selbergAbsKernel_def, hpair0]
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1θ_pos : 0 < 1 + (n - 1 : ℝ) * θ := by
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1n : 0 < 1 + (n : ℝ) * θ := by
        calc 0 = 1 + (n : ℝ) * (-(1 : ℝ) / n) := by field_simp [hn'.ne']; ring
          _ < 1 + (n : ℝ) * θ := by gcongr
      linarith [show (n - 1 : ℝ) * θ ≥ (n : ℝ) * θ by nlinarith [hθ_neg] ]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact @lintegral_cluster_kernel_lt_top ℝ _ μI hsig_I (Ioo 0 1) measurableSet_Ioo hnull_Ioo
      realRootDist realPairDist realPairDist_comm measurable_realRootDist measurable_realPairDist
      (fun _ hx ↦ realRootDist_le_one hx) (fun _ hx _ hy ↦ realPairDist_le_one hx hy)
      1 2 zero_lt_one
      (fun {b γ} hb0 _ hγ ↦ real_root_annulus_bound_pos hb0 hγ)
      (fun {a γ} ha0 _ hγ ↦ real_root_annulus_bound_neg ha0 hγ)
      (fun z {b γ} hb0 _ hγ ↦ real_pair_annulus_bound_pos z hb0 hγ)
      (fun z {a γ} ha0 _ hγ ↦ real_pair_annulus_bound_neg z ha0 hγ)
      n hn (fun _ ↦ α₀) θ (fun _ ↦ hα0_le) hθ_neg hθ fun _ ↦ by
      rw [min_add, min_add]; exact lt_min (lt_min hσθ hτθ) h1θ_pos

/-- Uniform integrable domination on compact parameter boxes inside the Selberg convergence
region on $(0, 1)^n$. -/
theorem exists_integrableOn_dom_selberg {n : ℕ} (hn : 0 < n)
    {σ₀ σ₁ τ₀ τ₁ θ₀ θ₁ : ℝ}
    (hσ₀ : 0 < σ₀) (hτ₀ : 0 < τ₀) (hθ₀ : -(1 : ℝ) / n < θ₀)
    (hσθ : 0 < σ₀ + (n - 1 : ℝ) * θ₀) (hτθ : 0 < τ₀ + (n - 1 : ℝ) * θ₀) :
    ∃ g : (Fin n → ℝ) → ℝ,
      IntegrableOn g (Set.pi univ fun _ : Fin n ↦ Ioo (0 : ℝ) 1) ∧
      ∀ ⦃σ τ θ : ℝ⦄, σ ∈ Icc σ₀ σ₁ → τ ∈ Icc τ₀ τ₁ → θ ∈ Icc θ₀ θ₁ →
        ∀ x ∈ Set.pi univ (fun _ : Fin n ↦ Ioo (0 : ℝ) 1),
          selbergAbsKernel σ τ θ n x ≤ g x := by
  classical
  let box : Set (Fin n → ℝ) := Set.pi univ fun _ ↦ Ioo (0 : ℝ) 1
  let good : Set (Fin n → ℝ) := {x | x ∈ box ∧ ∀ i j, i ≠ j → x i ≠ x j}
  have hgood_null : volume (box \ good) = 0 := by
    have hsub : box \ good ⊆
        ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j), {x : Fin n → ℝ | x i = x j} := by
      intro x ⟨hx_box, hx_ngood⟩
      simp only [good, mem_ofPred_eq, not_and, not_forall, not_not] at hx_ngood
      obtain ⟨i, j, hij, hxij⟩ := hx_ngood hx_box
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, hxij⟩⟩⟩
    refine measure_mono_null hsub ?_
    rw [measure_iUnion_null_iff]; intro i
    rw [measure_iUnion_null_iff]; intro j
    rw [measure_iUnion_null_iff]; intro hij
    rw [volume_pi]
    exact measure_pi_coord_eq_null volume
      (isClosed_eq continuous_fst continuous_snd).measurableSet
      (fun x ↦ measure_singleton x) hij
  let g_core : (Fin n → ℝ) → ℝ := fun x ↦
    (if 0 ≤ θ₁ then selbergAbsKernel σ₀ τ₀ 0 n x else 0) +
      if θ₀ < 0 then selbergAbsKernel σ₀ τ₀ θ₀ n x else 0
  have hg_core_int : IntegrableOn g_core box := by
    refine IntegrableOn.add ?_ ?_
    · by_cases h : 0 ≤ θ₁
      · simp only [h, ↓reduceIte]
        have hneg1n : -(1 : ℝ) / n < 0 :=
          div_neg_of_neg_of_pos (by norm_num) (Nat.cast_pos.mpr hn)
        exact integrableOn_selbergAbsKernel hn hσ₀ hτ₀ (θ := 0) hneg1n
          (by simp [hσ₀]) (by simp [hτ₀])
      · simp only [h, ↓reduceIte]; exact integrableOn_zero
    · by_cases h : θ₀ < 0
      · simp only [h, ↓reduceIte]
        exact integrableOn_selbergAbsKernel hn hσ₀ hτ₀ hθ₀ hσθ hτθ
      · simp only [h, ↓reduceIte]; exact integrableOn_zero
  let g_null : (Fin n → ℝ) → ℝ := fun x ↦
    (∏ i : Fin n, |x i| ^ (σ₀ - 1) * |1 - x i| ^ (τ₀ - 1)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 + |x i - x j| ^ (2 * θ₀) + |x i - x j| ^ (2 * θ₁))
  let g : (Fin n → ℝ) → ℝ := fun x ↦ if x ∈ good then g_core x else g_null x
  have hg_int : IntegrableOn g box := by
    have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hae : g =ᵐ[volume.restrict box] g_core := by
      have hcompl : ∀ᵐ x ∂(volume.restrict box), x ∈ good := by
        rw [ae_restrict_iff' hbox_meas, ae_iff]
        convert hgood_null using 2; ext x; simp
      filter_upwards [hcompl] with x hx
      simp [g, hx]
    exact hg_core_int.congr_fun_ae hae.symm
  refine ⟨g, hg_int, fun σ τ θ hσ hτ hθ x hx_box ↦ ?_⟩
  by_cases hx_good : x ∈ good
  · simp only [g, hx_good, ↓reduceIte]
    have hx_Ioo : ∀ i, x i ∈ Ioo (0 : ℝ) 1 := fun i ↦ hx_box i (mem_univ _)
    have hmono_base : ∀ ⦃θ' : ℝ⦄, θ' ≤ θ →
        selbergAbsKernel σ τ θ n x ≤ selbergAbsKernel σ₀ τ₀ θ' n x := fun θ' hθ' ↦ by
      rw [selbergAbsKernel_def, selbergAbsKernel_def]
      refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg
          (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
          fun i _ ↦ ?_)
        (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) fun i _ ↦
          Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun j hj ↦ ?_)
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _))
      · have hxi := hx_Ioo i
        have hx_pos : 0 < |x i| := abs_pos.mpr hxi.1.ne'
        have hx1_pos : 0 < |1 - x i| := abs_pos.mpr (sub_pos.mpr hxi.2).ne'
        have hx_le1 : |x i| ≤ 1 := by rw [abs_of_pos hxi.1]; exact hxi.2.le
        have hx1_le1 : |1 - x i| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hxi.2)]; linarith [hxi.1]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by linarith [hσ.1]))
          (Real.rpow_le_rpow_of_exponent_ge hx1_pos hx1_le1 (by linarith [hτ.1]))
          (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      · have hij := (Finset.mem_Ioi.mp hj).ne
        have hp_pos : 0 < |x i - x j| := abs_pos.mpr (sub_ne_zero.mpr (hx_good.2 i j hij))
        have hp_le1 : |x i - x j| ≤ 1 := by
          rw [← realPairDist_def]
          exact realPairDist_le_one (hx_Ioo i) (hx_Ioo j)
        exact Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le1 (by linarith)
    by_cases hθ_nn : 0 ≤ θ
    · have hθ₁_nn : 0 ≤ θ₁ := hθ_nn.trans hθ.2
      have h1 := hmono_base hθ_nn
      have hnn : 0 ≤ if θ₀ < 0 then selbergAbsKernel σ₀ τ₀ θ₀ n x else 0 := by
        split_ifs <;> [exact selbergAbsKernel_nonneg _ _ _ _ _; exact le_rfl]
      dsimp only [g_core]; simp only [hθ₁_nn, ↓reduceIte]; linarith
    · have hθ_neg : θ < 0 := not_le.mp hθ_nn
      have hθ₀_neg : θ₀ < 0 := hθ.1.trans_lt hθ_neg
      have h1 := hmono_base hθ.1
      have hnn : 0 ≤ if 0 ≤ θ₁ then selbergAbsKernel σ₀ τ₀ 0 n x else 0 := by
        split_ifs <;> [exact selbergAbsKernel_nonneg _ _ _ _ _; exact le_rfl]
      dsimp only [g_core]; simp only [hθ₀_neg, ↓reduceIte]; linarith
  · simp only [g, hx_good, ↓reduceIte]
    have hx_Ioo : ∀ i, x i ∈ Ioo (0 : ℝ) 1 := fun i ↦ hx_box i (mem_univ _)
    have hpow_box : ∀ {u a₀ a a₁ : ℝ}, 0 ≤ u → a₀ ≤ a → a ≤ a₁ →
        u ^ a ≤ 1 + u ^ a₀ + u ^ a₁ := fun {u a₀ a a₁} hu ha0 ha1 ↦ by
      rcases hu.eq_or_lt with rfl | hup
      · by_cases ha : a = 0
        · subst ha; rw [Real.rpow_zero]
          linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) a₀, Real.rpow_nonneg (le_refl (0 : ℝ)) a₁]
        · rw [Real.zero_rpow ha]
          linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) a₀, Real.rpow_nonneg (le_refl (0 : ℝ)) a₁]
      · rcases le_or_gt u 1 with hu1 | hu1
        · calc u ^ a ≤ u ^ a₀ := Real.rpow_le_rpow_of_exponent_ge hup hu1 ha0
            _ ≤ 1 + u ^ a₀ + u ^ a₁ := by linarith [Real.rpow_nonneg hu a₁]
        · calc u ^ a ≤ u ^ a₁ := Real.rpow_le_rpow_of_exponent_le hu1.le ha1
            _ ≤ 1 + u ^ a₀ + u ^ a₁ := by linarith [Real.rpow_nonneg hu a₀]
    rw [selbergAbsKernel_def]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)) fun i _ ↦ ?_)
      (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) fun i _ ↦
        Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun j _ ↦
          hpow_box (abs_nonneg _) (by linarith [hθ.1]) (by linarith [hθ.2]))
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))
    have hxi := hx_Ioo i
    have hx_pos : 0 < |x i| := abs_pos.mpr hxi.1.ne'
    have hx1_pos : 0 < |1 - x i| := abs_pos.mpr (sub_pos.mpr hxi.2).ne'
    have hx_le1 : |x i| ≤ 1 := by rw [abs_of_pos hxi.1]; exact hxi.2.le
    have hx1_le1 : |1 - x i| ≤ 1 := by rw [abs_of_pos (sub_pos.mpr hxi.2)]; linarith [hxi.1]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hx_pos hx_le1 (by linarith [hσ.1]))
      (Real.rpow_le_rpow_of_exponent_ge hx1_pos hx1_le1 (by linarith [hτ.1]))
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

end Real
