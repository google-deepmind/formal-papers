/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.ChordalMetric
public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.ClusterTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chordal Dotsenko--Fateev Kernel Integrability

This module defines the spherical chordal-metric counterpart `Complex.chordalDFKernel` of the
Dotsenko--Fateev absolute kernel and proves its `L¹` integrability on $\mathbb{C}^n$ under the
Forrester--Warnaar pole and coupling conditions via the three-pole partition and
`MeasureTheory.lintegral_cluster_kernel_lt_top`.

## Main declarations

* `Complex.chordalDFKernel`, `Complex.chordalDFKernel_def`, `Complex.chordalDFKernel_nonneg`,
  `Complex.measurable_chordalDFKernel`: spherical chordal kernel and basic properties.
* `Complex.integrable_chordalDFKernel`: integrability of `Complex.chordalDFKernel` on
  $\mathbb{C}^n$ for `0 < n`, `0 < α₀, α₁, α₂`, `-1 / n < θ`, and `0 < αᵢ + (n - 1) * θ`.

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal OnePoint Real

namespace Complex

/-- Spherical chordal-metric kernel on $\mathbb{C}^n$ with three-pole exponents
$\alpha_0, \alpha_1, \alpha_2$ at $0, 1, \infty$ and pair coupling $\theta$. -/
@[expose] noncomputable def chordalDFKernel (α₀ α₁ α₂ θ : ℝ) (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
      onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
      onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) *
      sphericalDensityReal (z i)) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ)

/-- Definitional unfolding of `Complex.chordalDFKernel`. -/
theorem chordalDFKernel_def (α₀ α₁ α₂ θ : ℝ) (n : ℕ) (z : Fin n → ℂ) :
    chordalDFKernel α₀ α₁ α₂ θ n z =
      (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
          onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
          onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) *
          sphericalDensityReal (z i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ) := rfl

/-- `Complex.chordalDFKernel` is everywhere nonnegative. -/
theorem chordalDFKernel_nonneg (α₀ α₁ α₂ θ : ℝ) (n : ℕ) (z : Fin n → ℂ) :
    0 ≤ chordalDFKernel α₀ α₁ α₂ θ n z := by
  rw [chordalDFKernel_def]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Finset.prod_nonneg fun i _ ↦
    Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
  refine mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
    (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
    (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)) (sphericalDensityReal_nonneg _)

/-- Measurability of `Complex.chordalDFKernel`. -/
theorem measurable_chordalDFKernel (α₀ α₁ α₂ θ : ℝ) (n : ℕ) :
    Measurable (chordalDFKernel α₀ α₁ α₂ θ n) := by
  have hfun : chordalDFKernel α₀ α₁ α₂ θ n = fun z ↦
      (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
          onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
          onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) *
          sphericalDensityReal (z i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ) :=
    funext (chordalDFKernel_def α₀ α₁ α₂ θ n)
  rw [hfun]
  have hpi : ∀ i : Fin n, Measurable (fun z : Fin n → ℂ ↦ z i) := fun i ↦
    (continuous_apply i).measurable
  refine (Finset.measurable_prod Finset.univ fun i _ ↦ ?_).mul
    (Finset.measurable_prod Finset.univ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_)
  · have h0 := ((measurable_chordalDist_coe ((0 : ℂ) : OnePoint ℂ)).comp (hpi i)).pow_const
      (2 * α₀ - 2)
    have h1 := ((measurable_chordalDist_coe ((1 : ℂ) : OnePoint ℂ)).comp (hpi i)).pow_const
      (2 * α₁ - 2)
    have h2 := ((measurable_chordalDist_coe (∞ : OnePoint ℂ)).comp (hpi i)).pow_const
      (2 * α₂ - 2)
    have h3 : Measurable fun z : Fin n → ℂ ↦ sphericalDensityReal (z i) := by
      simp_rw [sphericalDensityReal_def]
      exact (measurable_const.add (((continuous_apply i).norm.pow 2).measurable)).pow_const _
    exact ((h0.mul h1).mul h2).mul h3
  · exact (measurable_chordalDist_pair.comp ((hpi i).prodMk (hpi j))).pow_const _

private lemma chordal_pole_bound_at {α₀ α₁ α₂ : ℝ} (h0 : 0 ≤ α₀) (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂)
    (z : ℂ) :
    ∃ p₀ : Fin 3,
      let poles : Fin 3 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞]
      let α : Fin 3 → ℝ := ![α₀, α₁, α₂]
      onePointChordalDist z ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
          onePointChordalDist z ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
          onePointChordalDist z (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) ≤
        256 * onePointChordalDist z (poles p₀) ^ (2 * min (α p₀) 1 - 2) := by
  let poles : Fin 3 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞]
  let α : Fin 3 → ℝ := ![α₀, α₁, α₂]
  have hα_nn : ∀ q : Fin 3, 0 ≤ α q := fun q ↦ by fin_cases q <;> assumption
  obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ
    (fun p ↦ onePointChordalDist z (poles p)) ⟨0, Finset.mem_univ _⟩
  refine ⟨p₀, ?_⟩
  have hother : ∀ q : Fin 3, q ≠ p₀ → (1 / 4 : ℝ) ≤ onePointChordalDist z (poles q) := by
    intro q hqp
    have htri := onePointChordalDist_triangle (poles p₀) z (poles q)
    have hpole := chordalDist_pole_ge p₀ q hqp.symm
    rw [onePointChordalDist_comm (poles p₀) z] at htri
    linarith [hp₀ q (Finset.mem_univ _)]
  have hpow_le : ∀ q : Fin 3, q ≠ p₀ →
      onePointChordalDist z (poles q) ^ (2 * α q - 2) ≤ 16 := fun q hqp ↦ by
    have hq4 : (1 / 4 : ℝ) ≤ onePointChordalDist z (poles q) := hother q hqp
    by_cases hexp : 2 * α q - 2 ≤ 0
    · have hle := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 4) hq4 hexp
      have h16 : (1 / 4 : ℝ) ^ (2 * α q - 2) ≤ 16 := by
        calc (1 / 4 : ℝ) ^ (2 * α q - 2) ≤ (1 / 4 : ℝ) ^ (-2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hα_nn q])
          _ = 16 := by norm_num
      exact hle.trans h16
    · exact (Real.rpow_le_one (onePointChordalDist_nonneg _ _) (onePointChordalDist_le_one _ _)
        (not_le.mp hexp).le).trans (by norm_num)
  have hp₀_le : onePointChordalDist z (poles p₀) ^ (2 * α p₀ - 2) ≤
      onePointChordalDist z (poles p₀) ^ (2 * min (α p₀) 1 - 2) := by
    rcases (onePointChordalDist_nonneg z (poles p₀)).eq_or_lt with hz0 | hz_pos
    · rw [← hz0]
      by_cases hα1 : 1 ≤ α p₀
      · rw [min_eq_right hα1, show (2 : ℝ) * 1 - 2 = 0 by ring, Real.rpow_zero]
        by_cases hα1' : 2 * α p₀ - 2 = 0
        · rw [hα1', Real.rpow_zero]
        · rw [Real.zero_rpow hα1']; exact zero_le_one
      · rw [min_eq_left (not_le.mp hα1).le]
    · exact Real.rpow_le_rpow_of_exponent_ge hz_pos (onePointChordalDist_le_one _ _)
        (by linarith [min_le_left (α p₀) 1])
  have hprod_eq : onePointChordalDist z ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
        onePointChordalDist z ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
        onePointChordalDist z (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) =
      ∏ p : Fin 3, onePointChordalDist z (poles p) ^ (2 * α p - 2) := by
    rw [Fin.prod_univ_three]; simp [poles, α, mul_assoc]
  rw [hprod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
  have hprod_other : (∏ q ∈ Finset.univ.erase p₀,
      onePointChordalDist z (poles q) ^ (2 * α q - 2)) ≤ 256 := by
    calc (∏ q ∈ Finset.univ.erase p₀, onePointChordalDist z (poles q) ^ (2 * α q - 2))
        ≤ ∏ _q ∈ Finset.univ.erase p₀, (16 : ℝ) :=
          Finset.prod_le_prod₀ (fun q _ ↦ Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
            fun q hq ↦ hpow_le q (Finset.mem_erase.mp hq).1
      _ = 256 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ p₀),
            Finset.card_univ, Fintype.card_fin]
          norm_num
  calc onePointChordalDist z (poles p₀) ^ (2 * α p₀ - 2) *
        ∏ q ∈ Finset.univ.erase p₀, onePointChordalDist z (poles q) ^ (2 * α q - 2)
      ≤ onePointChordalDist z (poles p₀) ^ (2 * min (α p₀) 1 - 2) * 256 :=
        mul_le_mul hp₀_le hprod_other
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
          (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
    _ = 256 * onePointChordalDist z (poles p₀) ^ (2 * min (α p₀) 1 - 2) := mul_comm _ _

private lemma chordal_pole_sum_bound {α₀ α₁ α₂ : ℝ} (h0 : 0 ≤ α₀) (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂)
    (z : ℂ) :
    onePointChordalDist z ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
        onePointChordalDist z ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
        onePointChordalDist z (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) ≤
      256 * (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ) ^ (2 * min α₀ 1 - 2) +
        onePointChordalDist z ((1 : ℂ) : OnePoint ℂ) ^ (2 * min α₁ 1 - 2) +
        onePointChordalDist z (∞ : OnePoint ℂ) ^ (2 * min α₂ 1 - 2)) := by
  obtain ⟨p₀, hp₀⟩ := chordal_pole_bound_at h0 h1 h2 z
  dsimp only at hp₀
  refine hp₀.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  fin_cases p₀
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl
      (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
        (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
  · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
      (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _) le_rfl)
      (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
  · exact le_add_of_nonneg_of_le (add_nonneg (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
      (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)) le_rfl

private lemma lintegral_chordalDist_pole_lt_top (u : OnePoint ℂ)
    (hu : u = ((0 : ℂ) : OnePoint ℂ) ∨ u = ((1 : ℂ) : OnePoint ℂ) ∨ u = (∞ : OnePoint ℂ))
    {αq : ℝ} (hαq : 0 < αq) :
    (∫⁻ z : ℂ, ENNReal.ofReal (onePointChordalDist z u ^ (2 * min αq 1 - 2))
      ∂sphericalMeasure) < ⊤ := by
  have hnull : sphericalMeasure {z : ℂ | onePointChordalDist z u = 0} = 0 := by
    have hsub : {z : ℂ | onePointChordalDist z u = 0} ⊆ ({0, 1} : Set ℂ) := by
      intro z hz
      rcases hu with rfl | rfl | rfl
      · have hz' : z = 0 := by
          by_contra hne; exact (chordalDist_pos_of_ne hne).ne' hz
        simp [hz']
      · have hz' : z = 1 := by
          by_contra hne; exact (chordalDist_pos_of_ne hne).ne' hz
        simp [hz']
      · exact absurd hz (chordalDist_infty_pos z).ne'
    have hvol : volume {z : ℂ | onePointChordalDist z u = 0} = 0 :=
      measure_mono_null hsub ((Set.toFinite ({0, 1} : Set ℂ)).measure_zero _)
    rw [sphericalMeasure_def]
    exact withDensity_absolutelyContinuous volume sphericalDensity hvol
  have hae : ∀ᵐ z : ℂ ∂sphericalMeasure, 0 < onePointChordalDist z u := by
    rw [ae_iff]
    convert hnull using 2; ext z
    simp only [mem_ofPred_eq, not_lt]
    exact ⟨fun h ↦ le_antisymm h (onePointChordalDist_nonneg _ _), fun h ↦ h.le⟩
  have hcongr : (∫⁻ z : ℂ, ENNReal.ofReal (onePointChordalDist z u ^
        (2 * min αq 1 - 2)) ∂sphericalMeasure) =
      ∫⁻ z : ℂ, ({z : ℂ | 0 < onePointChordalDist z u ∧
          onePointChordalDist z u ≤ 1}).indicator
        (fun z ↦ ENNReal.ofReal (onePointChordalDist z u ^
          (2 * min αq 1 - 2))) z ∂sphericalMeasure := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    have hmem : z ∈ {z : ℂ | 0 < onePointChordalDist z u ∧ onePointChordalDist z u ≤ 1} :=
      ⟨hz, onePointChordalDist_le_one _ _⟩
    rw [indicator_of_mem hmem]
  rw [hcongr]
  have hpos_q : 0 < (2 * min αq 1 - 2) + 2 := by linarith [lt_min hαq zero_lt_one]
  exact (spherical_annulus_bound_pos u (b := 1) zero_le_one hpos_q).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Integrability of `Complex.chordalDFKernel` on $\mathbb{C}^n$ for `0 < n`, positive pole
exponents `0 < α₀, α₁, α₂`, and pair coupling `-1 / n < θ` with `0 < αᵢ + (n - 1) * θ`. -/
theorem integrable_chordalDFKernel {α₀ α₁ α₂ θ : ℝ} {n : ℕ} (hn : 0 < n)
    (h0 : 0 < α₀) (h1 : 0 < α₁) (h2 : 0 < α₂) (hθ : -(1 : ℝ) / n < θ)
    (h0θ : 0 < α₀ + (n - 1 : ℝ) * θ) (h1θ : 0 < α₁ + (n - 1 : ℝ) * θ)
    (h2θ : 0 < α₂ + (n - 1 : ℝ) * θ) :
    Integrable (chordalDFKernel α₀ α₁ α₂ θ n) := by
  refine ⟨(measurable_chordalDFKernel α₀ α₁ α₂ θ n).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hsig : SigmaFinite sphericalMeasure :=
    @IsFiniteMeasure.toSigmaFinite _ _ sphericalMeasure isFiniteMeasure_sphericalMeasure
  have hpi : ∀ i : Fin n, Measurable (fun z : Fin n → ℂ ↦ z i) := fun i ↦
    (continuous_apply i).measurable
  let poles : Fin 3 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞]
  let αv : Fin 3 → ℝ := ![α₀, α₁, α₂]
  have hαv_pos : ∀ q, 0 < αv q := fun q ↦ by fin_cases q <;> assumption
  have hαv_θ : ∀ q, 0 < αv q + (n - 1 : ℝ) * θ := fun q ↦ by fin_cases q <;> assumption
  have h_enorm : (∫⁻ z : Fin n → ℂ, ‖chordalDFKernel α₀ α₁ α₂ θ n z‖ₑ) =
      ∫⁻ z : Fin n → ℂ, (∏ i : Fin n, sphericalDensity (z i)) *
        (ENNReal.ofReal ((∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ -
          2) *
            onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
            onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2)) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ))) := by
    refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal (chordalDFKernel_nonneg _ _ _ _ _ _)]
    have hprod_split : (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ -
      2) *
          onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
          onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) * sphericalDensityReal (z i)) =
        (∏ i : Fin n, sphericalDensityReal (z i)) *
          (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
            onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
            onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by ring
    have hd_nn : 0 ≤ ∏ i : Fin n, sphericalDensityReal (z i) :=
      Finset.prod_nonneg fun i _ ↦ sphericalDensityReal_nonneg (z i)
    rw [chordalDFKernel_def, hprod_split, mul_assoc, ENNReal.ofReal_mul hd_nn]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sphericalDensityReal_nonneg (z i)]
    simp_rw [sphericalDensity_def]
  let F_nodens : (Fin n → ℂ) → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal ((∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
        onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
        onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2)) *
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ))
  have hF_meas : Measurable F_nodens := by
    refine ENNReal.measurable_ofReal.comp ((Finset.measurable_prod Finset.univ fun i _ ↦ ?_).mul
      (Finset.measurable_prod Finset.univ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦ ?_))
    · exact (((((measurable_chordalDist_coe ((0 : ℂ) : OnePoint ℂ)).comp (hpi i)).pow_const _).mul
        (((measurable_chordalDist_coe ((1 : ℂ) : OnePoint ℂ)).comp (hpi i)).pow_const _)).mul
        (((measurable_chordalDist_coe (∞ : OnePoint ℂ)).comp (hpi i)).pow_const _))
    · exact (measurable_chordalDist_pair.comp ((hpi i).prodMk (hpi j))).pow_const _
  rw [h_enorm, ← lintegral_pi_sphericalMeasure n F_nodens hF_meas]
  rcases le_or_gt 0 θ with hθ_nn | hθ_neg
  · let g1D : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (256 *
      (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ) ^ (2 * min α₀ 1 - 2) +
        onePointChordalDist z ((1 : ℂ) : OnePoint ℂ) ^ (2 * min α₁ 1 - 2) +
        onePointChordalDist z (∞ : OnePoint ℂ) ^ (2 * min α₂ 1 - 2)))
    have hg1D_meas : Measurable g1D := ENNReal.measurable_ofReal.comp <| measurable_const.mul <|
      (((measurable_chordalDist_coe ((0 : ℂ) : OnePoint ℂ)).pow_const _).add
        ((measurable_chordalDist_coe ((1 : ℂ) : OnePoint ℂ)).pow_const _)).add
        ((measurable_chordalDist_coe (∞ : OnePoint ℂ)).pow_const _)
    have hg1D_lt : (∫⁻ z : ℂ, g1D z ∂sphericalMeasure) < ⊤ := by
      have hpole_lt : ∀ q : Fin 3,
          (∫⁻ z : ℂ, ENNReal.ofReal (onePointChordalDist z (poles q) ^ (2 * min (αv q) 1 - 2))
            ∂sphericalMeasure) < ⊤ := fun q ↦ by
        fin_cases q
        · exact lintegral_chordalDist_pole_lt_top ((0 : ℂ) : OnePoint ℂ) (Or.inl rfl) h0
        · exact lintegral_chordalDist_pole_lt_top ((1 : ℂ) : OnePoint ℂ) (Or.inr (Or.inl rfl)) h1
        · exact lintegral_chordalDist_pole_lt_top (∞ : OnePoint ℂ) (Or.inr (Or.inr rfl)) h2
      have hsum_le : ∀ z : ℂ, g1D z ≤ ENNReal.ofReal 256 *
          ∑ q : Fin 3,
            ENNReal.ofReal (onePointChordalDist z (poles q) ^ (2 * min (αv q) 1 - 2)) := by
        intro z
        simp only [g1D, Fin.sum_univ_three, poles, αv, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
            (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _),
          ← ENNReal.ofReal_add (add_nonneg (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
            (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
            (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _),
          ← ENNReal.ofReal_mul (by norm_num)]
      refine (lintegral_mono hsum_le).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_finsetSum (f := fun q (z : ℂ) ↦
          ENNReal.ofReal (onePointChordalDist z (poles q) ^ (2 * min (αv q) 1 - 2))) Finset.univ
        fun q _ ↦ ENNReal.measurable_ofReal.comp
          ((measurable_chordalDist_coe (poles q)).pow_const _)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun q _ ↦ hpole_lt q)
    have hpt : ∀ z : Fin n → ℂ, F_nodens z ≤ ∏ i : Fin n, g1D (z i) := fun z ↦ by
      have hpair_le1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          onePointChordalDist (z i) (z j) ^ (4 * θ)) ≤ 1 := by
        calc _ ≤ ∏ _i : Fin n, ∏ _j ∈ Finset.Ioi _i, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
                  Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _) fun i _ ↦
                Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
                  fun j _ ↦ Real.rpow_le_one (onePointChordalDist_nonneg _ _)
                    (onePointChordalDist_le_one _ _)
                    (by linarith)
          _ = 1 := by simp
      have h1 : (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
            onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
            onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, onePointChordalDist (z i) (z j) ^ (4 * θ)) ≤
          ∏ i : Fin n, 256 * (onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * min α₀ 1 -
            2) +
            onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * min α₁ 1 - 2) +
            onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * min α₂ 1 - 2)) := by
        calc _ ≤ (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
                onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
                onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2)) * 1 :=
              mul_le_mul_of_nonneg_left hpair_le1 (Finset.prod_nonneg fun i _ ↦
                mul_nonneg (mul_nonneg (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
                  (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
                  (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
          _ = ∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
                onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
                onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) := mul_one _
          _ ≤ _ := Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (mul_nonneg
                (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
                (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
                (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
              fun i _ ↦ chordal_pole_sum_bound h0.le h1.le h2.le (z i)
      calc F_nodens z ≤ ENNReal.ofReal (∏ i : Fin n, 256 *
              (onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * min α₀ 1 - 2) +
                onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * min α₁ 1 - 2) +
                onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * min α₂ 1 - 2))) :=
              ENNReal.ofReal_le_ofReal h1
        _ = ∏ i : Fin n, g1D (z i) :=
            ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg (by norm_num)
              (add_nonneg (add_nonneg (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
                (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
                (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
    have hprod_int : (∫⁻ z : Fin n → ℂ, ∏ i : Fin n, g1D (z i)
        ∂(Measure.pi fun _ ↦ sphericalMeasure)) < ⊤ := by
      have hg_int : Integrable (fun z ↦ (g1D z).toReal) sphericalMeasure := by
        refine ⟨hg1D_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_norm]
        have hto : ∀ z, ENNReal.ofReal ‖(g1D z).toReal‖ = g1D z := fun z ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
        simpa only [hto] using hg1D_lt
      have hfin := (Integrable.fintype_prod (f := fun _ : Fin n ↦ fun z ↦ (g1D z).toReal)
        (μ := fun _ : Fin n ↦ sphericalMeasure) (fun _ ↦ hg_int)).hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at hfin
      convert hfin using 1
      refine lintegral_congr fun z ↦ ?_
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
      exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal ENNReal.ofReal_ne_top).symm
    exact (lintegral_mono hpt).trans_lt hprod_int
  · let rootDist : ℂ → ℝ := fun z ↦
      min (onePointChordalDist z ((0 : ℂ) : OnePoint ℂ))
        (min (onePointChordalDist z ((1 : ℂ) : OnePoint ℂ))
          (onePointChordalDist z (∞ : OnePoint ℂ)))
    let pairDist : ℂ → ℂ → ℝ := fun z w ↦ onePointChordalDist z w
    have hrm : Measurable rootDist :=
      ((measurable_chordalDist_coe ((0 : ℂ) : OnePoint ℂ)).min
        ((measurable_chordalDist_coe ((1 : ℂ) : OnePoint ℂ)).min
          (measurable_chordalDist_coe (∞ : OnePoint ℂ))))
    have hpm : Measurable (Function.uncurry pairDist) := measurable_chordalDist_pair
    have hsymm : ∀ a b, pairDist a b = pairDist b a := fun a b ↦ onePointChordalDist_comm _ _
    have hnull_root : sphericalMeasure ({z : ℂ | 0 < rootDist z}ᶜ) = 0 := by
      have hsub : {z : ℂ | 0 < rootDist z}ᶜ ⊆ ({0, 1} : Set ℂ) := by
        intro z hz
        simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hz
        by_contra hnot
        have hz0 : z ≠ 0 := fun h ↦ hnot (by simp [h])
        have hz1 : z ≠ 1 := fun h ↦ hnot (by simp [h])
        have hpos : 0 < rootDist z := lt_min (chordalDist_pos_of_ne hz0)
          (lt_min (chordalDist_pos_of_ne hz1) (chordalDist_infty_pos z))
        linarith
      rw [sphericalMeasure_def]
      exact withDensity_absolutelyContinuous volume sphericalDensity
        (measure_mono_null hsub ((Set.toFinite ({0, 1} : Set ℂ)).measure_zero _))
    have hach : ∀ y : ℂ, ∃ q : Fin 3, rootDist y = onePointChordalDist y (poles q) := fun y ↦ by
      rcases min_choice (onePointChordalDist y ((0 : ℂ) : OnePoint ℂ))
          (min (onePointChordalDist y ((1 : ℂ) : OnePoint ℂ))
            (onePointChordalDist y (∞ : OnePoint ℂ))) with h | h
      · exact ⟨0, h⟩
      · rcases min_choice (onePointChordalDist y ((1 : ℂ) : OnePoint ℂ))
            (onePointChordalDist y (∞ : OnePoint ℂ)) with h' | h'
        · exact ⟨1, h.trans h'⟩
        · exact ⟨2, h.trans h'⟩
    have hr_pos : ∀ {b γ : ℝ}, 0 ≤ b → b ≤ 1 → 0 < γ + 2 →
        (∫⁻ y : ℂ, ({y : ℂ | 0 < rootDist y ∧ rootDist y ≤ b}).indicator
          (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ∂sphericalMeasure) ≤
          ENNReal.ofReal ((6 * π) / (γ + 2)) * ENNReal.ofReal (b ^ (γ + 2)) := by
      intro b γ hb0 _ hγ
      have hpt : ∀ y : ℂ, ({y : ℂ | 0 < rootDist y ∧ rootDist y ≤ b}).indicator
            (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ≤
          ∑ q : Fin 3, ({y : ℂ | 0 < onePointChordalDist y (poles q) ∧
              onePointChordalDist y (poles q) ≤ b}).indicator
            (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y := fun y ↦ by
        by_cases hy : 0 < rootDist y ∧ rootDist y ≤ b
        · rw [indicator_of_mem hy]
          obtain ⟨q, hq⟩ := hach y
          have hyq : y ∈ {y : ℂ | 0 < onePointChordalDist y (poles q) ∧
              onePointChordalDist y (poles q) ≤ b} := by
            change 0 < onePointChordalDist y (poles q) ∧ onePointChordalDist y (poles q) ≤ b
            rw [← hq]; exact hy
          calc ENNReal.ofReal (rootDist y ^ γ)
              = ({y : ℂ | 0 < onePointChordalDist y (poles q) ∧
                    onePointChordalDist y (poles q) ≤ b}).indicator
                  (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y := by
                  rw [indicator_of_mem hyq, hq]
            _ ≤ _ := Finset.single_le_sum (f := fun q : Fin 3 ↦
                  ({y : ℂ | 0 < onePointChordalDist y (poles q) ∧
                    onePointChordalDist y (poles q) ≤ b}).indicator
                  (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y)
                (fun _ _ ↦ zero_le) (Finset.mem_univ q)
        · rw [indicator_of_notMem hy]; exact zero_le
      calc (∫⁻ y : ℂ, ({y : ℂ | 0 < rootDist y ∧ rootDist y ≤ b}).indicator
              (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ∂sphericalMeasure)
          ≤ ∫⁻ y : ℂ, ∑ q : Fin 3, ({y : ℂ | 0 < onePointChordalDist y (poles q) ∧
                onePointChordalDist y (poles q) ≤ b}).indicator
              (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y
              ∂sphericalMeasure := lintegral_mono hpt
        _ = ∑ q : Fin 3, ∫⁻ y : ℂ, ({y : ℂ | 0 < onePointChordalDist y (poles q) ∧
                onePointChordalDist y (poles q) ≤ b}).indicator
              (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y
              ∂sphericalMeasure := lintegral_finsetSum Finset.univ fun q _ ↦
              (ENNReal.measurable_ofReal.comp
                ((measurable_chordalDist_coe (poles q)).pow_const γ)).indicator
                ((measurableSet_lt measurable_const (measurable_chordalDist_coe (poles q))).inter
                  (measurableSet_le (measurable_chordalDist_coe (poles q)) measurable_const))
        _ ≤ ∑ _q : Fin 3, ENNReal.ofReal ((2 * π) / (γ + 2)) * ENNReal.ofReal (b ^ (γ + 2)) :=
            Finset.sum_le_sum fun q _ ↦ spherical_annulus_bound_pos (poles q) hb0 hγ
        _ = ENNReal.ofReal ((6 * π) / (γ + 2)) * ENNReal.ofReal (b ^ (γ + 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat, ← mul_assoc, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    have hr_neg : ∀ {a γ : ℝ}, 0 < a → a ≤ 1 → γ + 2 < 0 →
        (∫⁻ y : ℂ, ({y : ℂ | a ≤ rootDist y}).indicator
          (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ∂sphericalMeasure) ≤
          ENNReal.ofReal ((6 * π) / -(γ + 2)) * ENNReal.ofReal (a ^ (γ + 2)) := by
      intro a γ ha0 ha1 hγ
      have hpt : ∀ y : ℂ, ({y : ℂ | a ≤ rootDist y}).indicator
            (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ≤
          ∑ q : Fin 3, ({y : ℂ | a ≤ onePointChordalDist y (poles q)}).indicator
            (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y := fun y ↦ by
        by_cases hy : a ≤ rootDist y
        · rw [indicator_of_mem hy]
          obtain ⟨q, hq⟩ := hach y
          have hyq : y ∈ {y : ℂ | a ≤ onePointChordalDist y (poles q)} := by
            change a ≤ onePointChordalDist y (poles q); rw [← hq]; exact hy
          calc ENNReal.ofReal (rootDist y ^ γ)
              = ({y : ℂ | a ≤ onePointChordalDist y (poles q)}).indicator
                  (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y := by
                  rw [indicator_of_mem hyq, hq]
            _ ≤ _ := Finset.single_le_sum (f := fun q : Fin 3 ↦
                  ({y : ℂ | a ≤ onePointChordalDist y (poles q)}).indicator
                  (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y)
                (fun _ _ ↦ zero_le) (Finset.mem_univ q)
        · rw [indicator_of_notMem hy]; exact zero_le
      calc (∫⁻ y : ℂ, ({y : ℂ | a ≤ rootDist y}).indicator
              (fun y ↦ ENNReal.ofReal (rootDist y ^ γ)) y ∂sphericalMeasure)
          ≤ ∫⁻ y : ℂ, ∑ q : Fin 3, ({y : ℂ | a ≤ onePointChordalDist y (poles q)}).indicator
              (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y
              ∂sphericalMeasure := lintegral_mono hpt
        _ = ∑ q : Fin 3, ∫⁻ y : ℂ, ({y : ℂ | a ≤ onePointChordalDist y (poles q)}).indicator
              (fun y ↦ ENNReal.ofReal (onePointChordalDist y (poles q) ^ γ)) y
              ∂sphericalMeasure := lintegral_finsetSum Finset.univ fun q _ ↦
              (ENNReal.measurable_ofReal.comp
                ((measurable_chordalDist_coe (poles q)).pow_const γ)).indicator
                (measurableSet_le measurable_const (measurable_chordalDist_coe (poles q)))
        _ ≤ ∑ _q : Fin 3, ENNReal.ofReal ((2 * π) / -(γ + 2)) * ENNReal.ofReal (a ^ (γ + 2)) :=
            Finset.sum_le_sum fun q _ ↦ spherical_annulus_bound_neg (poles q) ha0 ha1 hγ
        _ = ENNReal.ofReal ((6 * π) / -(γ + 2)) * ENNReal.ofReal (a ^ (γ + 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_ofNat, ← mul_assoc, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    have hp_pos : ∀ (w : ℂ) {b γ : ℝ}, 0 ≤ b → b ≤ 1 → 0 < γ + 2 →
        (∫⁻ y : ℂ, ({y : ℂ | 0 < pairDist y w ∧ pairDist y w ≤ b}).indicator
          (fun y ↦ ENNReal.ofReal (pairDist y w ^ γ)) y ∂sphericalMeasure) ≤
          ENNReal.ofReal ((6 * π) / (γ + 2)) * ENNReal.ofReal (b ^ (γ + 2)) :=
      fun w {b γ} hb0 _ hγ ↦ by
        refine (spherical_annulus_bound_pos w hb0 hγ).trans ?_
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by simp)
        exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hγ.le
    have hp_neg : ∀ (w : ℂ) {a γ : ℝ}, 0 < a → a ≤ 1 → γ + 2 < 0 →
        (∫⁻ y : ℂ, ({y : ℂ | a ≤ pairDist y w}).indicator
          (fun y ↦ ENNReal.ofReal (pairDist y w ^ γ)) y ∂sphericalMeasure) ≤
          ENNReal.ofReal ((6 * π) / -(γ + 2)) * ENNReal.ofReal (a ^ (γ + 2)) :=
      fun w {a γ} ha0 ha1 hγ ↦ by
        refine (spherical_annulus_bound_neg w ha0 ha1 hγ).trans ?_
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by simp)
        exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (neg_pos.mpr hγ).le
    have hpt : ∀ z : Fin n → ℂ,
        ({z : Fin n → ℂ | ∀ i, 0 < rootDist (z i)}).indicator F_nodens z ≤
          ∑ p : Fin n → Fin 3, ENNReal.ofReal (256 ^ n) *
            ({z : Fin n → ℂ | (∀ i, 0 < rootDist (z i)) ∧
                (∀ i j, i ≠ j → 0 < pairDist (z i) (z j))}).indicator
              (fun z ↦ (∏ i : Fin n, ENNReal.ofReal (rootDist (z i) ^
                  (2 * (min (αv (p i)) 1 - 1)))) *
                ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                  ENNReal.ofReal (pairDist (z i) (z j) ^ (2 * 2 * θ))) z := by
      intro z
      by_cases hzr : ∀ i, 0 < rootDist (z i)
      · rw [indicator_of_mem hzr]
        by_cases hzp : ∀ i j, i ≠ j → 0 < pairDist (z i) (z j)
        · have hp_ex : ∀ i : Fin n, ∃ q : Fin 3,
              onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ - 2) *
                onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
                onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2) ≤
                256 * onePointChordalDist (z i) (poles q) ^ (2 * min (αv q) 1 - 2) ∧
              rootDist (z i) ≤ onePointChordalDist (z i) (poles q) := fun i ↦ by
            obtain ⟨q, hq⟩ := chordal_pole_bound_at h0.le h1.le h2.le (z i)
            refine ⟨q, hq, ?_⟩
            fin_cases q
            · exact min_le_left _ _
            · exact (min_le_right _ _).trans (min_le_left _ _)
            · exact (min_le_right _ _).trans (min_le_right _ _)
          choose p hp_bnd hp_min using hp_ex
          have hF_le_p : F_nodens z ≤ ENNReal.ofReal (256 ^ n) *
              ((∏ i : Fin n, ENNReal.ofReal (rootDist (z i) ^ (2 * (min (αv (p i)) 1 - 1)))) *
                ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                  ENNReal.ofReal (pairDist (z i) (z j) ^ (2 * 2 * θ))) := by
            have h1 : (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ -
              2) *
                  onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
                  onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2)) ≤
                256 ^ n * ∏ i : Fin n, rootDist (z i) ^ (2 * (min (αv (p i)) 1 - 1)) := by
              calc _ ≤ ∏ i : Fin n, (256 * onePointChordalDist (z i) (poles (p i)) ^
                      (2 * min (αv (p i)) 1 - 2)) :=
                    Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (mul_nonneg
                      (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
                      (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _))
                      (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)) fun i _ ↦ hp_bnd i
                _ ≤ ∏ i : Fin n, (256 * rootDist (z i) ^ (2 * (min (αv (p i)) 1 - 1))) := by
                    refine Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (by norm_num)
                      (Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)) fun i _ ↦ ?_
                    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                    rw [show 2 * (min (αv (p i)) 1 - 1) = 2 * min (αv (p i)) 1 - 2 by ring]
                    exact Real.rpow_le_rpow_of_nonpos (hzr i) (hp_min i)
                      (by linarith [min_le_right (αv (p i)) 1])
                _ = 256 ^ n * ∏ i : Fin n, rootDist (z i) ^ (2 * (min (αv (p i)) 1 - 1)) := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                      Fintype.card_fin]
            have h2 : (∏ i : Fin n, onePointChordalDist (z i) ((0 : ℂ) : OnePoint ℂ) ^ (2 * α₀ -
              2) *
                  onePointChordalDist (z i) ((1 : ℂ) : OnePoint ℂ) ^ (2 * α₁ - 2) *
                  onePointChordalDist (z i) (∞ : OnePoint ℂ) ^ (2 * α₂ - 2)) *
                (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                  onePointChordalDist (z i) (z j) ^ (4 * θ)) ≤
                256 ^ n * ((∏ i : Fin n, rootDist (z i) ^ (2 * (min (αv (p i)) 1 - 1))) *
                  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, pairDist (z i) (z j) ^ (2 * 2 * θ)) := by
              rw [show 2 * 2 * θ = 4 * θ by ring, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ ↦
                Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _)
            calc F_nodens z ≤ ENNReal.ofReal (256 ^ n *
                  ((∏ i : Fin n, rootDist (z i) ^ (2 * (min (αv (p i)) 1 - 1))) *
                    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, pairDist (z i) (z j) ^ (2 * 2 * θ))) :=
                  ENNReal.ofReal_le_ofReal h2
              _ = ENNReal.ofReal (256 ^ n) *
                  ((∏ i : Fin n, ENNReal.ofReal (rootDist (z i) ^ (2 * (min (αv (p i)) 1 - 1)))) *
                    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                      ENNReal.ofReal (pairDist (z i) (z j) ^ (2 * 2 * θ))) := by
                  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul
                      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (hzr _).le _),
                    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.rpow_nonneg (hzr _).le _,
                    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
                      Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _]
                  congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_
                  exact ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
                    Real.rpow_nonneg (onePointChordalDist_nonneg _ _) _
          have hmem : z ∈ {z : Fin n → ℂ | (∀ i, 0 < rootDist (z i)) ∧
              (∀ i j, i ≠ j → 0 < pairDist (z i) (z j))} := ⟨hzr, hzp⟩
          calc F_nodens z ≤ ENNReal.ofReal (256 ^ n) *
                ({z : Fin n → ℂ | (∀ i, 0 < rootDist (z i)) ∧
                    (∀ i j, i ≠ j → 0 < pairDist (z i) (z j))}).indicator
                  (fun z ↦ (∏ i : Fin n, ENNReal.ofReal (rootDist (z i) ^
                      (2 * (min (αv (p i)) 1 - 1)))) *
                    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                      ENNReal.ofReal (pairDist (z i) (z j) ^ (2 * 2 * θ))) z := by
                  rw [indicator_of_mem hmem]; exact hF_le_p
            _ ≤ _ := Finset.single_le_sum (f := fun p : Fin n → Fin 3 ↦ ENNReal.ofReal (256 ^ n) *
                  ({z : Fin n → ℂ | (∀ i, 0 < rootDist (z i)) ∧
                      (∀ i j, i ≠ j → 0 < pairDist (z i) (z j))}).indicator
                    (fun z ↦ (∏ i : Fin n, ENNReal.ofReal (rootDist (z i) ^
                        (2 * (min (αv (p i)) 1 - 1)))) *
                      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
                        ENNReal.ofReal (pairDist (z i) (z j) ^ (2 * 2 * θ))) z)
                (fun _ _ ↦ zero_le) (Finset.mem_univ p)
        · push Not at hzp
          obtain ⟨i₀, j₀, hij, hle0⟩ := hzp
          have hp0 : pairDist (z i₀) (z j₀) = 0 :=
            le_antisymm hle0 (onePointChordalDist_nonneg _ _)
          have hpair0 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              onePointChordalDist (z i) (z j) ^ (4 * θ)) = 0 := by
            rcases hij.lt_or_gt with hlt | hgt
            · refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
              exact Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by
                rw [show onePointChordalDist (z i₀) (z j₀) = 0 from hp0,
                  Real.zero_rpow (by linarith)])
            · refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
              refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) ?_
              rw [onePointChordalDist_comm, show onePointChordalDist (z i₀) (z j₀) = 0 from hp0,
                Real.zero_rpow (by linarith)]
          simp [F_nodens, hpair0]
      · rw [indicator_of_notMem hzr]; exact zero_le
    have hL_ae : (∫⁻ z : Fin n → ℂ, F_nodens z ∂(Measure.pi fun _ ↦ sphericalMeasure)) =
        ∫⁻ z : Fin n → ℂ, ({z : Fin n → ℂ | ∀ i, 0 < rootDist (z i)}).indicator F_nodens z
          ∂(Measure.pi fun _ ↦ sphericalMeasure) := by
      have hnull_pi : (Measure.pi fun _ : Fin n ↦ sphericalMeasure)
          {z : Fin n → ℂ | ¬ ∀ i, 0 < rootDist (z i)} = 0 := by
        rw [show {z : Fin n → ℂ | ¬ ∀ i, 0 < rootDist (z i)} =
            ⋃ i : Fin n, (fun z ↦ z i) ⁻¹' ({z : ℂ | 0 < rootDist z}ᶜ) by ext z; simp]
        exact measure_iUnion_null fun i ↦ Measure.pi_eval_preimage_null _ hnull_root
      refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.mpr hnull_pi] with z hz
      rw [indicator_of_mem hz]
    rw [hL_ae]
    let termFn (p : Fin n → Fin 3) (z : Fin n → ℂ) : ℝ≥0∞ :=
      ({z : Fin n → ℂ | (∀ i, 0 < rootDist (z i)) ∧
          (∀ i j, i ≠ j → 0 < pairDist (z i) (z j))}).indicator
        (fun z ↦ (∏ i : Fin n, ENNReal.ofReal (rootDist (z i) ^
            (2 * (min (αv (p i)) 1 - 1)))) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            ENNReal.ofReal (pairDist (z i) (z j) ^ (2 * 2 * θ))) z
    have hsum_eq : (∫⁻ z : Fin n → ℂ, ∑ p : Fin n → Fin 3, ENNReal.ofReal (256 ^ n) * termFn p z
          ∂(Measure.pi fun _ ↦ sphericalMeasure)) =
        ∑ p : Fin n → Fin 3, ENNReal.ofReal (256 ^ n) *
          ∫⁻ z : Fin n → ℂ, termFn p z ∂(Measure.pi fun _ ↦ sphericalMeasure) := by
      have hs_meas : MeasurableSet {z : Fin n → ℂ | (∀ i, 0 < rootDist (z i)) ∧
          (∀ i j, i ≠ j → 0 < pairDist (z i) (z j))} := by
        rw [Set.ofPred_and]
        refine MeasurableSet.inter ?_ ?_
        · rw [Set.ofPred_forall]
          exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (hrm.comp (hpi i))
        · simp_rw [Set.ofPred_forall]
          exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
            MeasurableSet.iInter fun _ ↦
              measurableSet_lt measurable_const (hpm.comp ((hpi i).prodMk (hpi j)))
      have hm_term : ∀ p : Fin n → Fin 3, Measurable (termFn p) := fun p ↦
        Measurable.indicator ((Finset.measurable_prod Finset.univ fun i _ ↦
          ENNReal.measurable_ofReal.comp ((hrm.comp (hpi i)).pow_const _)).mul
          (Finset.measurable_prod Finset.univ fun i _ ↦ Finset.measurable_prod _ fun j _ ↦
            ENNReal.measurable_ofReal.comp ((hpm.comp ((hpi i).prodMk (hpi j))).pow_const _)))
          hs_meas
      rw [lintegral_finsetSum (f := fun p z ↦ ENNReal.ofReal (256 ^ n) * termFn p z) Finset.univ
        fun p _ ↦ (hm_term p).const_mul _]
      exact Finset.sum_congr rfl fun p _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    refine (lintegral_mono hpt).trans_lt ?_
    change (∫⁻ z : Fin n → ℂ, ∑ p : Fin n → Fin 3, ENNReal.ofReal (256 ^ n) * termFn p z
      ∂(Measure.pi fun _ ↦ sphericalMeasure)) < ⊤
    rw [hsum_eq]
    refine ENNReal.sum_lt_top.mpr fun p _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have h1θ_pos : 0 < 1 + (n - 1 : ℝ) * θ := by
      have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1n : 0 < 1 + (n : ℝ) * θ := by
        calc 0 = 1 + (n : ℝ) * (-(1 : ℝ) / n) := by field_simp [hn'.ne']; ring
          _ < 1 + (n : ℝ) * θ := by gcongr
      linarith [show (n - 1 : ℝ) * θ ≥ (n : ℝ) * θ by nlinarith [hθ_neg] ]
    refine @lintegral_cluster_kernel_lt_top ℂ _ sphericalMeasure hsig univ MeasurableSet.univ
      (by simp) rootDist pairDist hsymm hrm hpm (fun x _ ↦ (min_le_right _ _).trans
        ((min_le_right _ _).trans (onePointChordalDist_le_one _ _)))
      (fun x _ y _ ↦ onePointChordalDist_le_one _ _) 2 (6 * π) zero_lt_two
      (fun {b γ} ↦ hr_pos) (fun {a γ} ↦ hr_neg) hp_pos hp_neg n hn
      (fun i ↦ min (αv (p i)) 1) θ (fun _ ↦ min_le_right _ _) hθ_neg hθ fun i ↦ by
      rw [min_add]; exact lt_min (hαv_θ (p i)) h1θ_pos

end Complex
