/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.WeightedBanach.Bergman
public import PaperLib.Analysis.Complex.WeightedBanach.Basic
public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergman

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.RingTheory.Binomial
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Weighted Bergman $L^2$ Parseval Identity and Diagonal Bidisc Restriction

This module bridges `Complex.NormalizedWeightedBergmanSpace p α` and
`Complex.DiskWeightedBergmanSpace p α`, establishes the $L^2$-Parseval identity and weight
monotonicity for normalized weighted Bergman spaces on the unit disc, proves the Chu--Vandermonde
convolution identity for rising-factorial coefficients `Complex.risingCoeff_add`, and derives
the diagonal Bergman restriction inequality on the bidisc.

## Main declarations

* `Complex.normalizedWeightedDiskAreaMeasure_eq_smul`,
  `Complex.NormalizedWeightedBergmanSpace.equivDiskWeightedBergman`,
  `Complex.NormalizedWeightedBergmanSpace.equivDiskWeightedBergman_apply`,
  `Complex.NormalizedWeightedBergmanSpace.equivDiskWeightedBergman_symm_apply`,
  `Complex.NormalizedWeightedBergmanSpace.norm_rpow_equivDiskWeightedBergman`,
  `Complex.NormalizedWeightedBergmanSpace.taylorCoeff`,
  `Complex.NormalizedWeightedBergmanSpace.taylorCoeff_def`,
  `Complex.NormalizedWeightedBergmanSpace.hasSum_taylorCoeff_mul_pow`,
  `Complex.NormalizedWeightedBergmanSpace.taylorCoeff_monomial`.
* `Complex.bergmanMonomialNormSq`, `Complex.bergmanMonomialNormSq_def`,
  `Complex.inv_bergmanMonomialNormSq_eq_risingCoeff`,
  `Complex.bergmanMonomialNormSq_eq_inv_risingCoeff`, `Complex.bergmanMonomialNormSq_pos`,
  `Complex.bergmanMonomialNormSq_anti`,
  `Complex.lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum`,
  `Complex.NormalizedWeightedBergmanSpace.norm_sq_monomial`,
  `Complex.NormalizedWeightedBergmanSpace.hasSum_bergmanMonomialNormSq_mul_norm_sq_taylorCoeff`,
  `Complex.NormalizedWeightedBergmanSpace.lintegral_lt_top_iff_summable_taylorCoeff`,
  `Complex.lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_mono`.
* `Complex.risingCoeff_add`.
* `Complex.lintegral_norm_sq_diag_le_double_lintegral`.

## References

* Jianjun Jin, *Sharp multiplier estimates for the higher-order Schwarzian derivatives of the
  Koebe function*, arXiv:2604.20326 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Complex

private lemma enorm_sq_eq_ofReal_norm_sq (z : ℂ) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (_root_.norm_nonneg z) 2]

private lemma ae_mem_ball_normalizedWeightedDiskAreaMeasure (α : ℝ) :
    ∀ᵐ z ∂normalizedWeightedDiskAreaMeasure α, z ∈ ball (0 : ℂ) 1 := by
  rw [normalizedWeightedDiskAreaMeasure_def,
    ae_withDensity_iff (measurable_normalizedWeightedDiskAreaDensity α)]
  exact Eventually.of_forall fun z hz ↦ by
    by_contra hnot; exact hz (normalizedWeightedDiskAreaDensity_of_notMem α hnot)

private lemma measurable_ball_indicator_enorm_sq {f : ℂ → ℂ}
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) :
    Measurable ((ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ₑ ^ 2)) := by
  classical
  have hc : ContinuousOn (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) (ball (0 : ℂ) 1) :=
    ENNReal.continuous_ofReal.continuousOn.comp
      ((continuous_norm.comp_continuousOn hf).pow 2) (Set.mapsTo_univ _ _)
  have heq : (ball (0 : ℂ) 1).indicator (fun z ↦ ‖f z‖ₑ ^ 2) =
      (ball (0 : ℂ) 1).piecewise (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) 0 := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [hz, indicator_of_mem, piecewise_eq_of_mem, enorm_sq_eq_ofReal_norm_sq]
    · simp [hz]
  rw [heq]; exact hc.measurable_piecewise continuousOn_const isOpen_ball.measurableSet

private lemma taylorCoeff_of_hasSum_pow {c : ℕ → ℂ} {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hc : Summable fun n ↦ ‖c n‖ * R ^ n)
    (hf : (fun z : ℂ ↦ ∑' n : ℕ, c n * z ^ n) =ᶠ[𝓝 (0 : ℂ)] f) (n : ℕ) :
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = c n := by
  have hs := hasSum_iteratedDeriv_of_summable_norm (F := fun k z ↦ c k * z ^ k) hc
    (fun k ↦ (differentiableOn_const (c k)).mul (differentiableOn_pow k)) isOpen_ball
    (fun k z hz ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le k) (norm_nonneg _))
    n (mem_ball_self hR)
  rw [hf.iteratedDeriv_eq n] at hs
  have hs' : HasSum (fun k : ℕ ↦ if k = n then c n * (n.factorial : ℂ) else 0)
      (iteratedDeriv n f 0) :=
    hs.congr_fun fun k ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn, Ne.symm hkn]
  rw [hs'.unique (hasSum_ite_eq n (c n * (n.factorial : ℂ))), mul_comm (c n),
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/-! ### Section 1: Measure and Space Bridge with `DiskWeightedBergmanSpace` -/

section MeasureAndSpaceBridge

/-- Exact scaling relation between `Complex.normalizedWeightedDiskAreaMeasure α` and
`Complex.weightedDiskAreaMeasure α` for `-1 < α`. -/
theorem normalizedWeightedDiskAreaMeasure_eq_smul {α : ℝ} (hα : -1 < α) :
    normalizedWeightedDiskAreaMeasure α =
      ENNReal.ofReal (α + 1) • weightedDiskAreaMeasure α := by
  have hα1 : 0 < α + 1 := by linarith
  ext s hs
  rw [normalizedWeightedDiskAreaMeasure_def, withDensity_apply _ hs, smul_apply, smul_eq_mul,
    weightedDiskAreaMeasure_def, withDensity_apply _ hs, diskAreaMeasure_def,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul hα1.le, Measure.restrict_restrict hs]
  have hmeas_w : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  rw [← lintegral_const_mul _ hmeas_w, ← lintegral_indicator hs,
    ← lintegral_indicator (hs.inter measurableSet_ball)]
  refine lintegral_congr fun z ↦ ?_
  by_cases hzs : z ∈ s <;> by_cases hzb : z ∈ ball (0 : ℂ) 1
  · rw [indicator_of_mem hzs, indicator_of_mem (Set.mem_inter hzs hzb),
      normalizedWeightedDiskAreaDensity_of_mem α hzb,
      ← ENNReal.ofReal_mul (mul_nonneg hα1.le (inv_nonneg.mpr Real.pi_pos.le))]
    congr 1
  · simp [hzs, hzb, normalizedWeightedDiskAreaDensity_of_notMem]
  · simp [hzs, hzb]
  · simp [hzs, hzb]

namespace NormalizedWeightedBergmanSpace

private lemma memLp_of_lintegral_lt_top {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α)
    (f : NormalizedWeightedBergmanSpace p α) :
    MemLp (f : ℂ → ℂ) (ENNReal.ofReal p) (weightedDiskAreaMeasure α) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hα1 : 0 < α + 1 := by linarith
  have hlt := f.lintegral_lt_top
  simp_rw [guardedEnormRpow_of_pos hp0] at hlt
  rw [normalizedWeightedDiskAreaMeasure_eq_smul hα, lintegral_smul_measure, smul_eq_mul] at hlt
  have hfin_w : ∫⁻ z, ‖f z‖ₑ ^ p ∂weightedDiskAreaMeasure α < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα1).ne'] at hlt; exact lt_irrefl ⊤ hlt
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top f.measurable.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  exact hfin_w

private lemma lintegral_lt_top_of_memLp {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α)
    (f : DiskWeightedBergmanSpace p α) :
    ∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow p (f z)
      ∂normalizedWeightedDiskAreaMeasure α < ⊤ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  simp_rw [guardedEnormRpow_of_pos hp0]
  have hsub : (∫⁻ z in ball (0 : ℂ) 1, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α) ≤
      ∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α :=
    (lintegral_mono_set (subset_univ _)).trans_eq (setLIntegral_univ _)
  have hfin : ∫⁻ z, ‖f z‖ₑ ^ p ∂weightedDiskAreaMeasure α < ⊤ := by
    have he := f.memLp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top f.memLp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, one_div] at he
    have hp_eq : (∫⁻ z, ‖f z‖ₑ ^ p ∂weightedDiskAreaMeasure α) =
        ((∫⁻ z, ‖f z‖ₑ ^ p ∂weightedDiskAreaMeasure α) ^ p⁻¹) ^ p := by
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    rw [hp_eq]; exact ENNReal.rpow_lt_top_of_nonneg hp0.le he.ne
  have hfin_norm : ∫⁻ z, ‖f z‖ₑ ^ p ∂normalizedWeightedDiskAreaMeasure α < ⊤ := by
    rw [normalizedWeightedDiskAreaMeasure_eq_smul hα, lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  exact hsub.trans_lt hfin_norm

/-- Canonical complex-linear equivalence between `NormalizedWeightedBergmanSpace p α` and
`DiskWeightedBergmanSpace p α` for `1 ≤ p` and `-1 < α`. -/
def equivDiskWeightedBergman {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α) :
    NormalizedWeightedBergmanSpace p α ≃ₗ[ℂ] DiskWeightedBergmanSpace p α where
  toFun f := ⟨f, f.differentiableOn, memLp_of_lintegral_lt_top hp hα f,
    fun _ hz ↦ f.eq_zero_of_notMem hz⟩
  invFun f := ⟨f, f.differentiableOn, fun _ hz ↦ f.eq_zero_of_notMem hz, by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
    have heq : (fun z : ℂ ↦ guardedEnormRpow p (f z)) =
        (ball (0 : ℂ) 1).indicator (fun z ↦ guardedEnormRpow p (f z)) := by
      ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz]
      · rw [indicator_of_notMem hz, f.eq_zero_of_notMem hz, guardedEnormRpow_of_pos hp0,
          eNorm_zero, ENNReal.zero_rpow_of_pos hp0]
    rw [heq, lintegral_indicator isOpen_ball.measurableSet]
    exact lintegral_lt_top_of_memLp hp hα f⟩
  map_add' _ _ := by ext z _; rfl
  map_smul' _ _ := by ext z _; rfl
  left_inv _ := by ext z _; rfl
  right_inv _ := by ext z _; rfl

@[simp]
theorem equivDiskWeightedBergman_apply {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α)
    (f : NormalizedWeightedBergmanSpace p α) (z : ℂ) :
    equivDiskWeightedBergman hp hα f z = f z := by rw [equivDiskWeightedBergman]; rfl

@[simp]
theorem equivDiskWeightedBergman_symm_apply {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α)
    (f : DiskWeightedBergmanSpace p α) (z : ℂ) :
    (equivDiskWeightedBergman hp hα).symm f z = f z := by rw [equivDiskWeightedBergman]; rfl

/-- Exact scaling relation `‖f‖ ^ p = (α + 1) * ‖equivDiskWeightedBergman Fact.out hα f‖ ^ p`
for `[Fact (1 ≤ p)]` and `-1 < α`. -/
theorem norm_rpow_equivDiskWeightedBergman (p : ℝ) {α : ℝ} [Fact (1 ≤ p)] (hα : -1 < α)
    (f : NormalizedWeightedBergmanSpace p α) :
    ‖f‖ ^ p = (α + 1) * ‖equivDiskWeightedBergman (Fact.out : 1 ≤ p) hα f‖ ^ p := by
  have hp : 1 ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hα1 : 0 < α + 1 := by linarith
  let F : DiskWeightedBergmanSpace p α := equivDiskWeightedBergman hp hα f
  rw [norm_rpow_eq_lintegral hp0, normalizedWeightedDiskAreaMeasure_eq_smul hα,
    lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα1.le,
    F.norm_rpow_eq_integral, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)
      F.integrable_norm_rpow.aestronglyMeasurable]
  congr 2; refine lintegral_congr fun z ↦ ?_
  rw [equivDiskWeightedBergman_apply, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp0.le]

/-- The `n`-th Taylor coefficient `(n!)⁻¹ * iteratedDeriv n f 0` of
`f : NormalizedWeightedBergmanSpace p α`. -/
def taylorCoeff {p α : ℝ} (f : NormalizedWeightedBergmanSpace p α) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

/-- Definitional formula for `NormalizedWeightedBergmanSpace.taylorCoeff`. -/
theorem taylorCoeff_def {p α : ℝ} (f : NormalizedWeightedBergmanSpace p α) (n : ℕ) :
    taylorCoeff f n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by rw [taylorCoeff]

/-- Taylor series representation of `f : NormalizedWeightedBergmanSpace p α` on
`Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeff_mul_pow {p α : ℝ} (f : NormalizedWeightedBergmanSpace p α)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * z ^ n) (f z) :=
  (Complex.hasSum_taylorSeries_on_ball f.differentiableOn hz).congr_fun fun n ↦ by
    simp only [taylorCoeff_def, sub_zero, smul_eq_mul]; ring

/-- The `n`-th Taylor coefficient of `monomial p α hα m` is `1` if `n = m` and `0` otherwise. -/
theorem taylorCoeff_monomial {p α : ℝ} (hα : -1 < α) (n m : ℕ) :
    taylorCoeff (monomial p α hα m) n = if n = m then 1 else 0 := by
  have hev : (monomial p α hα m : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ m) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
      fun _ hz ↦ monomial_apply_of_mem p α hα m hz
  rw [taylorCoeff_def, hev.iteratedDeriv_eq n, iteratedDeriv_fun_pow_zero]
  by_cases h : n = m
  · subst h; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · simp [h]

end NormalizedWeightedBergmanSpace

end MeasureAndSpaceBridge

/-! ### Section 2: Weighted Bergman $L^2$ Parseval Identity and Weight Monotonicity -/

section BergmanParseval

/-- Exact $A_\alpha^2(\mathbb{D})$ squared norm of the monomial $z^n$ (`-1 < α`):
`bergmanMonomialNormSq α n = n! * Γ(α + 2) / Γ(n + α + 2)`. -/
def bergmanMonomialNormSq (α : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * Real.Gamma (α + 2) / Real.Gamma ((n : ℝ) + α + 2)

/-- Definitional formula for `Complex.bergmanMonomialNormSq`. -/
theorem bergmanMonomialNormSq_def (α : ℝ) (n : ℕ) :
    bergmanMonomialNormSq α n =
      (n.factorial : ℝ) * Real.Gamma (α + 2) / Real.Gamma ((n : ℝ) + α + 2) := by
  rw [bergmanMonomialNormSq]

private lemma real_Gamma_add_nat_div {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.Gamma (s + (n : ℝ)) / Real.Gamma s = ∏ i ∈ Finset.range n, (s + (i : ℝ)) := by
  induction n with
  | zero => simp [(Real.Gamma_pos_of_pos hs).ne']
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, ih, Finset.prod_range_succ, mul_comm]

/-- Exact identity `(bergmanMonomialNormSq α n)⁻¹ = risingCoeff (α + 2) n` for `-1 < α`. -/
theorem inv_bergmanMonomialNormSq_eq_risingCoeff {α : ℝ} (hα : -1 < α) (n : ℕ) :
    (bergmanMonomialNormSq α n)⁻¹ = risingCoeff (α + 2) n := by
  have hα2 : 0 < α + 2 := by linarith
  rw [bergmanMonomialNormSq_def, inv_div, risingCoeff_def, ← real_Gamma_add_nat_div hα2 n,
    show α + 2 + (n : ℝ) = (n : ℝ) + α + 2 by ring]
  field_simp [(Real.Gamma_pos_of_pos hα2).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Exact identity `bergmanMonomialNormSq α n = (risingCoeff (α + 2) n)⁻¹` for `-1 < α`. -/
theorem bergmanMonomialNormSq_eq_inv_risingCoeff {α : ℝ} (hα : -1 < α) (n : ℕ) :
    bergmanMonomialNormSq α n = (risingCoeff (α + 2) n)⁻¹ := by
  rw [← inv_bergmanMonomialNormSq_eq_risingCoeff hα n, inv_inv]

/-- Positivity of `Complex.bergmanMonomialNormSq α n` for `-1 < α`. -/
theorem bergmanMonomialNormSq_pos {α : ℝ} (hα : -1 < α) (n : ℕ) :
    0 < bergmanMonomialNormSq α n := by
  rw [bergmanMonomialNormSq_def]
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))

/-- Antitonicity of `Complex.bergmanMonomialNormSq α n` in the weight parameter `α`:
if `-1 < α` and `α ≤ β`, then `bergmanMonomialNormSq β n ≤ bergmanMonomialNormSq α n`. -/
theorem bergmanMonomialNormSq_anti {α β : ℝ} (hα : -1 < α) (hαβ : α ≤ β) (n : ℕ) :
    bergmanMonomialNormSq β n ≤ bergmanMonomialNormSq α n := by
  have hβ : -1 < β := lt_of_lt_of_le hα hαβ
  rw [bergmanMonomialNormSq_eq_inv_risingCoeff hα n, bergmanMonomialNormSq_eq_inv_risingCoeff hβ n]
  have hrc_pos : 0 < risingCoeff (α + 2) n :=
    inv_bergmanMonomialNormSq_eq_risingCoeff hα n ▸ inv_pos.mpr (bergmanMonomialNormSq_pos hα n)
  refine inv_anti₀ hrc_pos ?_
  rw [risingCoeff_def, risingCoeff_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  clear hrc_pos
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (Finset.prod_nonneg fun i _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) i])

private lemma summable_taylor_coeff_norm_mul_pow {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖((n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0) * (r : ℂ) ^ n‖ := by
  let R : ℝ := (1 + r) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hdiff : DiffContOnCl ℂ g (ball (0 : ℂ) R) :=
    ⟨hg.mono (ball_subset_ball hR_lt.le),
      hg.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_lt))⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    (hg.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hR_lt)))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (div_nonneg hr0 hR_pos.le)
      ((div_lt_one hR_pos).mpr (by dsimp only [R]; linarith))).mul_left C)
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hdiff hC
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_of_nonneg hr0]
  calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n g 0‖ * r ^ n
      ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * C / R ^ n) * r ^ n := by gcongr
    _ = C * (r / R) ^ n := by
      rw [show (n.factorial : ℝ)⁻¹ * (n.factorial * C / R ^ n) * r ^ n =
          ((n.factorial : ℝ)⁻¹ * n.factorial) * C * (r ^ n / R ^ n) by ring,
        inv_mul_cancel₀ hfac.ne', one_mul, ← div_pow]

/-- **Universal `ℝ≥0∞` Parseval identity in $A_\alpha^2(\mathbb{D})$**: for any `-1 < α` and any
holomorphic `g : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1` (with Taylor coefficients `a_n`),
`∫⁻ z, ‖g z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure α =
  ∑' n, ENNReal.ofReal (bergmanMonomialNormSq α n * ‖a_n‖ ^ 2)`. -/
theorem lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum {α : ℝ} (hα : -1 < α)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ∫⁻ z, ‖g z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure α =
      ∑' n : ℕ, ENNReal.ofReal
        (bergmanMonomialNormSq α n * ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0‖ ^ 2) := by
  let a : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0
  let G : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ‖g z‖ₑ ^ 2)
  have hae : (∫⁻ z, ‖g z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure α) =
      ∫⁻ z, G z ∂normalizedWeightedDiskAreaMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun _ hz ↦ by
      simp [G, hz])
  rw [hae, lintegral_normalizedWeightedDiskAreaMeasure hα
    (measurable_ball_indicator_enorm_sq hg.continuousOn)]
  have hinner : ∀ r ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α) *
        (∫⁻ ψ : AddCircle (1 : ℝ), G ((r : ℂ) * PolydiscHardyCore.circleChar ψ)
          ∂PolydiscHardyCore.unitCircleMeasure) =
      ∑' n : ℕ, ENNReal.ofReal (‖a n‖ ^ 2) *
        ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ n) := by
    intro r ⟨hr0, hr1⟩
    have hdens_nn : 0 ≤ 2 * (α + 1) * r * (1 - r ^ 2) ^ α := by
      have : 0 < 1 - r ^ 2 := by nlinarith
      have : 0 < α + 1 := by linarith
      positivity
    have hmem : ∀ ψ : AddCircle (1 : ℝ),
        (r : ℂ) * PolydiscHardyCore.circleChar ψ ∈ ball (0 : ℂ) 1 := fun ψ ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        PolydiscHardyCore.norm_circleChar, mul_one]; exact hr1
    have hparseval' : HasSum (fun n : ℕ ↦ (r ^ 2) ^ n * ‖a n‖ ^ 2)
        (∫ ψ : AddCircle (1 : ℝ), ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2
          ∂PolydiscHardyCore.unitCircleMeasure) :=
      (hasSum_norm_sq_unitCircle (summable_taylor_coeff_norm_mul_pow hg hr0.le hr1)
        fun ψ ↦ (Complex.hasSum_taylorSeries_on_ball hg (hmem ψ)).congr_fun fun n ↦ by
          simp only [sub_zero, smul_eq_mul, mul_pow]; ring).congr_fun fun n ↦ by
        simp only [a, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le]; ring
    have hcont : Continuous (fun ψ : AddCircle (1 : ℝ) ↦
        ‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2) :=
      (Continuous.norm (hg.continuousOn.comp_continuous
        (continuous_const.mul PolydiscHardyCore.continuous_circleChar) hmem)).pow 2
    have hofReal_int := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (μ := PolydiscHardyCore.unitCircleMeasure)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
    rw [← hparseval'.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hparseval'.summable] at hofReal_int
    have hcongr_G :
        (∫⁻ ψ : AddCircle (1 : ℝ), G ((r : ℂ) * PolydiscHardyCore.circleChar ψ)
          ∂PolydiscHardyCore.unitCircleMeasure) =
        ∫⁻ ψ : AddCircle (1 : ℝ),
          ENNReal.ofReal (‖g ((r : ℂ) * PolydiscHardyCore.circleChar ψ)‖ ^ 2)
          ∂PolydiscHardyCore.unitCircleMeasure :=
      lintegral_congr fun ψ ↦ by
        simp only [G, indicator_of_mem (hmem ψ), enorm_sq_eq_ofReal_norm_sq]
    rw [hcongr_G, ← hofReal_int, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← ENNReal.ofReal_mul hdens_nn, ← ENNReal.ofReal_mul (sq_nonneg _)]; congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hmeas_r : ∀ n : ℕ, Measurable (fun r : ℝ ↦
      ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ n)) := fun n ↦
    ENNReal.continuous_ofReal.measurable.comp
      (((measurable_const.mul measurable_id).mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const α)).mul
        ((measurable_id.pow_const 2).pow_const n))
  rw [MeasureTheory.lintegral_tsum (f := fun n r ↦ ENNReal.ofReal (‖a n‖ ^ 2) *
      ENNReal.ofReal (2 * (α + 1) * r * (1 - r ^ 2) ^ α * (r ^ 2) ^ n))
    (fun n ↦ (measurable_const.mul (hmeas_r n)).aemeasurable)]
  refine tsum_congr fun n ↦ ?_
  rw [lintegral_const_mul _ (hmeas_r n), lintegral_radial_pow_mul_one_sub_sq_rpow hα n,
    ← bergmanMonomialNormSq_eq_inv_risingCoeff hα n, ← ENNReal.ofReal_mul (sq_nonneg _),
    mul_comm (‖a n‖ ^ 2)]

namespace NormalizedWeightedBergmanSpace

/-- Exact $L^2$-norm formula `‖monomial 2 α hα n‖ ^ 2 = bergmanMonomialNormSq α n` in
`NormalizedWeightedBergmanSpace 2 α` for `-1 < α`. -/
theorem norm_sq_monomial {α : ℝ} (hα : -1 < α) (n : ℕ) :
    ‖monomial 2 α hα n‖ ^ 2 = bergmanMonomialNormSq α n := by
  have hpow : ‖monomial 2 α hα n‖ ^ 2 =
      (∫⁻ z, ‖monomial 2 α hα n z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure α).toReal := by
    simpa only [Real.rpow_two, ENNReal.rpow_two] using
      norm_rpow_eq_lintegral zero_lt_two (monomial 2 α hα n)
  rw [hpow, lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hα
    (monomial 2 α hα n).differentiableOn]
  have hterm : ∀ m : ℕ,
      ENNReal.ofReal (bergmanMonomialNormSq α m *
        ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m (monomial 2 α hα n) 0‖ ^ 2) =
      if m = n then ENNReal.ofReal (bergmanMonomialNormSq α n) else 0 := fun m ↦ by
    change ENNReal.ofReal
      (bergmanMonomialNormSq α m * ‖taylorCoeff (monomial 2 α hα n) m‖ ^ 2) = _
    rw [taylorCoeff_monomial hα m n]; split_ifs with hmn <;> simp [hmn]
  simp_rw [hterm, tsum_ite_eq, ENNReal.toReal_ofReal (bergmanMonomialNormSq_pos hα n).le]

/-- **Parseval identity in `NormalizedWeightedBergmanSpace 2 α`**: for `-1 < α` and
`f : NormalizedWeightedBergmanSpace 2 α`,
`HasSum (fun n ↦ bergmanMonomialNormSq α n * ‖taylorCoeff f n‖ ^ 2) (‖f‖ ^ 2)`. -/
theorem hasSum_bergmanMonomialNormSq_mul_norm_sq_taylorCoeff {α : ℝ} (hα : -1 < α)
    (f : NormalizedWeightedBergmanSpace 2 α) :
    HasSum (fun n : ℕ ↦ bergmanMonomialNormSq α n * ‖taylorCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
  have hnn : ∀ n : ℕ, 0 ≤ bergmanMonomialNormSq α n * ‖taylorCoeff f n‖ ^ 2 := fun n ↦
    mul_nonneg (bergmanMonomialNormSq_pos hα n).le (sq_nonneg _)
  have heq_int := lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hα f.differentiableOn
  have heq_f :
      (∫⁻ z, ‖f z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure α) = ENNReal.ofReal (‖f‖ ^ 2) := by
    simpa only [ENNReal.rpow_two, Real.rpow_two] using
      lintegral_enorm_rpow_eq_ofReal_norm_rpow zero_lt_two f
  rw [heq_f] at heq_int
  have hsum : Summable (fun n : ℕ ↦ bergmanMonomialNormSq α n * ‖taylorCoeff f n‖ ^ 2) :=
    summable_of_sum_le (c := ‖f‖ ^ 2) hnn fun s ↦ by
      rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖f‖),
        ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n, heq_int]
      exact sum_le_tsum s
  have htsum : ∑' n : ℕ, bergmanMonomialNormSq α n * ‖taylorCoeff f n‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) (sq_nonneg ‖f‖),
      ENNReal.ofReal_tsum_of_nonneg hnn hsum]; exact heq_int.symm
  exact htsum ▸ hsum.hasSum

/-- **Membership criterion in $A_\alpha^2(\mathbb{D})$**: a holomorphic function `g` on
`Metric.ball (0 : ℂ) 1` has finite $L^2(dA_\alpha)$ integral iff
`Summable (fun n ↦ bergmanMonomialNormSq α n * ‖(n!)⁻¹ * iteratedDeriv n g 0‖ ^ 2)`. -/
theorem lintegral_lt_top_iff_summable_taylorCoeff {α : ℝ} (hα : -1 < α) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    (∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow 2 (g z) ∂normalizedWeightedDiskAreaMeasure α < ⊤) ↔
      Summable (fun n : ℕ ↦
        bergmanMonomialNormSq α n * ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0‖ ^ 2) := by
  let term : ℕ → ℝ := fun n ↦
    bergmanMonomialNormSq α n * ‖(n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0‖ ^ 2
  have hnn : ∀ n : ℕ, 0 ≤ term n := fun n ↦
    mul_nonneg (bergmanMonomialNormSq_pos hα n).le (sq_nonneg _)
  have hind :
      (∫⁻ z in ball (0 : ℂ) 1, guardedEnormRpow 2 (g z) ∂normalizedWeightedDiskAreaMeasure α) =
        ∑' n : ℕ, ENNReal.ofReal (term n) := by
    rw [← lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hα hg]
    simp_rw [guardedEnormRpow_of_pos zero_lt_two, ENNReal.rpow_two]
    rw [← lintegral_indicator measurableSet_ball]
    exact lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun _ hz ↦ by
      simp [hz])
  rw [hind]; constructor
  · intro hlt
    refine summable_of_sum_le (c := (∑' n : ℕ, ENNReal.ofReal (term n)).toReal) hnn fun s ↦ ?_
    rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnn n), ENNReal.ofReal_toReal hlt.ne]
    exact sum_le_tsum s
  · intro hsum; rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]; exact ENNReal.ofReal_lt_top

end NormalizedWeightedBergmanSpace

/-- **Weight monotonicity of $L^2(dA_\alpha)$ norms**: for `-1 < α ≤ β` and any holomorphic
`g` on `Metric.ball (0 : ℂ) 1`,
`∫⁻ z, ‖g z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
  ∫⁻ z, ‖g z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure α`. -/
theorem lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_mono {α β : ℝ} (hα : -1 < α)
    (hαβ : α ≤ β) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ∫⁻ z, ‖g z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure β ≤
      ∫⁻ z, ‖g z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure α := by
  rw [lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum (lt_of_lt_of_le hα hαβ) hg,
    lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hα hg]
  exact tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (bergmanMonomialNormSq_anti hα hαβ n) (sq_nonneg _))

end BergmanParseval

private lemma ascPochhammer_eval_eq_prod (s : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval s = ∏ i ∈ Finset.range n, (s + (i : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma risingCoeff_eq_multichoose (s : ℝ) (n : ℕ) :
    risingCoeff s n = Ring.multichoose s n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_eval_eq_prod] at h
  rw [risingCoeff_def, ← h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Convolution (Chu–Vandermonde) identity for rising-factorial coefficients:
`risingCoeff (s + t) k = ∑ ij ∈ Finset.antidiagonal k, risingCoeff s ij.1 * risingCoeff t ij.2`. -/
theorem risingCoeff_add (s t : ℝ) (k : ℕ) :
    risingCoeff (s + t) k =
      ∑ ij ∈ Finset.antidiagonal k, risingCoeff s ij.1 * risingCoeff t ij.2 := by
  simp_rw [risingCoeff_eq_multichoose]
  have hinv : ∀ (r : ℝ) (n : ℕ), Ring.multichoose r n = Int.negOnePow n • Ring.choose (-r) n :=
    fun r n ↦ by
      rw [Ring.choose_neg', ← mul_smul, ← Int.negOnePow_add,
        Int.negOnePow_even ((n : ℤ) + n) ⟨n, rfl⟩, one_smul]
  rw [hinv (s + t) k, neg_add, Ring.add_choose_eq k (Commute.all (-s) (-t)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hk : (ij.1 : ℤ) + (ij.2 : ℤ) = (k : ℤ) := by exact_mod_cast Finset.mem_antidiagonal.mp hij
  rw [Ring.choose_neg', Ring.choose_neg', smul_mul_smul_comm, smul_smul,
    ← Int.negOnePow_add, hk, ← Int.negOnePow_add, Int.negOnePow_even ((k : ℤ) + k) ⟨k, rfl⟩,
    one_smul]


/-! ### Section 6: Diagonal Bergman Restriction Inequality on the Bidisc -/

section DiagonalRestriction

private lemma lintegral_comp_real_mul_le {η : ℝ} (hη : -1 < η) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∫⁻ z, ‖f ((r : ℂ) * z)‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure η ≤
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure η := by
  have hmap : Set.MapsTo ((r : ℂ) * ·) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
    nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  change (∫⁻ z, ‖(f ∘ fun y : ℂ ↦ (r : ℂ) * y) z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure η) ≤ _
  rw [lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hη
      (hf.comp (differentiableOn_id.const_mul (r : ℂ)) hmap),
    lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hη hf]
  refine tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
  have hid : iteratedDeriv n (fun z ↦ f ((r : ℂ) * z)) 0 = (r : ℂ) ^ n * iteratedDeriv n f 0 := by
    rw [← iteratedDerivWithin_of_isOpen isOpen_ball (mem_ball_self zero_lt_one),
      iteratedDerivWithin_comp_const_smul (mem_ball_self zero_lt_one) isOpen_ball.uniqueDiffOn
        ((hf.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn) (r : ℂ) hmap,
      mul_zero, smul_eq_mul,
      iteratedDerivWithin_of_isOpen isOpen_ball (mem_ball_self zero_lt_one)]
  dsimp only [Function.comp_def]
  rw [hid, show (n.factorial : ℂ)⁻¹ * ((r : ℂ) ^ n * iteratedDeriv n f 0) =
      (r : ℂ) ^ n * ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) by ring,
    norm_mul, norm_pow, Complex.norm_of_nonneg hr0, mul_pow]
  have hr2 : (r ^ n) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg hr0 n) (pow_le_one₀ hr0 hr1.le)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hr2)
    (bergmanMonomialNormSq_pos hη n).le

private lemma lintegral_lintegral_swap_ball {μw νw : ℝ} (hμ : -1 < μw) (hν : -1 < νw)
    {f : ℂ → ℂ → ℝ}
    (hf : ContinuousOn (fun p : ℂ × ℂ ↦ f p.1 p.2) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (f x y) ∂normalizedWeightedDiskAreaMeasure νw)
        ∂normalizedWeightedDiskAreaMeasure μw =
      ∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ∂normalizedWeightedDiskAreaMeasure μw)
        ∂normalizedWeightedDiskAreaMeasure νw := by
  classical
  let F : ℂ × ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1).piecewise (fun p ↦ ENNReal.ofReal (f p.1 p.2)) 0
  have hF_meas : Measurable F :=
    (ENNReal.continuous_ofReal.continuousOn.comp hf
      (Set.mapsTo_univ _ _)).measurable_piecewise continuousOn_const
      (isOpen_ball.prod isOpen_ball).measurableSet
  have h1 : (∫⁻ x, (∫⁻ y, ENNReal.ofReal (f x y) ∂normalizedWeightedDiskAreaMeasure νw)
        ∂normalizedWeightedDiskAreaMeasure μw) =
      ∫⁻ x, (∫⁻ y, F (x, y) ∂normalizedWeightedDiskAreaMeasure νw)
        ∂normalizedWeightedDiskAreaMeasure μw :=
    lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure μw).mono fun _ hx ↦
      lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure νw).mono fun _ hy ↦ by
        simp [F, hx, hy]))
  have h2 : (∫⁻ y, (∫⁻ x, ENNReal.ofReal (f x y) ∂normalizedWeightedDiskAreaMeasure μw)
        ∂normalizedWeightedDiskAreaMeasure νw) =
      ∫⁻ y, (∫⁻ x, F (x, y) ∂normalizedWeightedDiskAreaMeasure μw)
        ∂normalizedWeightedDiskAreaMeasure νw :=
    lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure νw).mono fun _ hy ↦
      lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure μw).mono fun _ hx ↦ by
        simp [F, hx, hy]))
  have : Fact (-1 < μw) := ⟨hμ⟩; have : Fact (-1 < νw) := ⟨hν⟩
  rw [h1, h2]; exact MeasureTheory.lintegral_lintegral_swap hF_meas.aemeasurable

private def sigmaAntidiagonalEquivProdNat : (Σ k : ℕ, ↥(Finset.antidiagonal k)) ≃ ℕ × ℕ where
  toFun q := q.2.val
  invFun p := ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv q := by rcases q with ⟨k, ⟨p, hp⟩⟩; have h := Finset.mem_antidiagonal.mp hp; subst h; rfl
  right_inv _ := rfl

private lemma lintegral_diag_dilated_le {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {H : ℂ → ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ (Function.uncurry H) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫⁻ z, ‖H ((r : ℂ) * z) ((r : ℂ) * z)‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2) ≤
      ∫⁻ w, (∫⁻ z, ‖H ((r : ℂ) * z) ((r : ℂ) * w)‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
        ∂normalizedWeightedDiskAreaMeasure δ := by
  have hγδ : -1 < γ + δ + 2 := by linarith
  let R : ℝ := (1 + r) / 2
  have hRr : r < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  have hR_pos : 0 < R := hr0.trans hRr
  let f : (Fin 2 → ℂ) → ℂ := fun p ↦ H (p 0) (p 1)
  have hf_sub : ∀ p ∈ univ.pi (fun _ : Fin 2 ↦ closedBall (0 : ℂ) R),
      (p 0, p 1) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := fun p hp ↦
    ⟨closedBall_subset_ball hR1 (hp 0 trivial), closedBall_subset_ball hR1 (hp 1 trivial)⟩
  have hf_cont : ContinuousOn f (univ.pi fun _ : Fin 2 ↦ closedBall (0 : ℂ) R) :=
    hH.continuousOn.comp ((continuous_apply 0).prodMk (continuous_apply 1)).continuousOn hf_sub
  have hf_diff : ∀ p ∈ univ.pi (fun _ : Fin 2 ↦ closedBall (0 : ℂ) R), ∀ i : Fin 2,
      p i ∈ ball (0 : ℂ) R → DifferentiableAt ℂ (fun x ↦ f (Function.update p i x)) (p i) := by
    intro p hp i _
    have hda := (hH (p 0, p 1) (hf_sub p hp)).differentiableAt
    fin_cases i
    · change DifferentiableAt ℂ (fun x ↦ Function.uncurry H (x, p 1)) (p 0)
      exact hda.comp (p 0) ((differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const (p 1)))
    · change DifferentiableAt ℂ (fun x ↦ Function.uncurry H (p 0, x)) (p 1)
      exact hda.comp (p 1) ((differentiableAt_const (p 0)).prodMk (differentiableAt_id (𝕜 := ℂ)))
  let a : ℕ → ℕ → ℂ := fun m n ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ 2 •
    ∯ z in T(0, fun _ : Fin 2 ↦ R), (∏ i : Fin 2, z i ^ (![m, n] i + 1))⁻¹ • f z
  let b : ℕ → ℕ → ℂ := fun m n ↦ a m n * (r : ℂ) ^ m * (r : ℂ) ^ n
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) R)
    |>.exists_bound_of_continuousOn (hH.continuousOn.mono
      (Set.prod_mono (closedBall_subset_ball hR1) (closedBall_subset_ball hR1)))
  have hM_sph : ∀ z ∈ univ.pi (fun _ : Fin 2 ↦ sphere (0 : ℂ) R), ‖f z‖ ≤ M := fun z hz ↦
    hM (z 0, z 1) ⟨sphere_subset_closedBall (hz 0 trivial), sphere_subset_closedBall (hz 1 trivial)⟩
  have hb_bound : ∀ m n : ℕ, ‖b m n‖ ≤ M * (r / R) ^ m * (r / R) ^ n := fun m n ↦ by
    have ha_le : ‖a m n‖ ≤ M * (R⁻¹ ^ m * R⁻¹ ^ n) := by
      dsimp only [a]
      simpa only [sub_zero, Pi.zero_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        TauCeti.norm_torusIntegral_cauchyCoeff_le (c := 0) (R := fun _ : Fin 2 ↦ R)
          (fun _ ↦ hR_pos) hM_sph ![m, n]
    dsimp only [b]; rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg hr0.le]
    calc ‖a m n‖ * r ^ m * r ^ n ≤ (M * (R⁻¹ ^ m * R⁻¹ ^ n)) * r ^ m * r ^ n := by gcongr
      _ = M * (r / R) ^ m * (r / R) ^ n := by rw [div_eq_mul_inv, mul_pow, mul_pow]; ring
  have hgeo_sum : Summable (fun k : ℕ ↦ (r / R) ^ k) :=
    summable_geometric_of_lt_one (div_nonneg hr0.le hR_pos.le) ((div_lt_one hR_pos).mpr hRr)
  have hb_prod_sum : Summable (fun p : ℕ × ℕ ↦ ‖b p.1 p.2‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ hb_bound p.1 p.2)
      (by simpa only [mul_assoc] using (hgeo_sum.mul_of_nonneg hgeo_sum
        (fun _ ↦ pow_nonneg (div_nonneg hr0.le hR_pos.le) _)
        (fun _ ↦ pow_nonneg (div_nonneg hr0.le hR_pos.le) _)).mul_left M)
  have hb_row_sum : ∀ m : ℕ, Summable (fun n : ℕ ↦ ‖b m n‖) := fun m ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hb_bound m n)
      (hgeo_sum.mul_left (M * (r / R) ^ m))
  let e2 : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun α ↦ (α 0, α 1),
      left_inv := fun _ ↦ rfl, right_inv := fun α ↦ by ext i; fin_cases i <;> rfl }
  have hHr_hasSum : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
      HasSum (fun p : ℕ × ℕ ↦ b p.1 p.2 * z ^ p.1 * w ^ p.2)
        (H ((r : ℂ) * z) ((r : ℂ) * w)) := fun z hz w hw ↦ by
    have hw_lt : ∀ i : Fin 2, ‖![(r : ℂ) * z, (r : ℂ) * w] i‖ < R := fun i ↦ by
      fin_cases i
      · change ‖(r : ℂ) * z‖ < R; rw [norm_mul, Complex.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp hz)).trans_lt hRr
      · change ‖(r : ℂ) * w‖ < R; rw [norm_mul, Complex.norm_of_nonneg hr0.le]
        exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.mp hw)).trans_lt hRr
    have hc := hf_cont.hasSum_torusIntegral_cauchyCoeff (c := 0) hf_diff hw_lt
    rw [zero_add] at hc
    change HasSum _ (H ((r : ℂ) * z) ((r : ℂ) * w)) at hc
    have he2_0 : ∀ p : ℕ × ℕ, e2 p 0 = p.1 := fun _ ↦ rfl
    have he2_1 : ∀ p : ℕ × ℕ, e2 p 1 = p.2 := fun _ ↦ rfl
    refine (e2.hasSum_iff.mpr hc).congr_fun fun p ↦ ?_
    simp only [Function.comp_def, he2_0, he2_1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.prod_univ_two, sub_zero, Pi.zero_apply, smul_eq_mul, b, a]
    ring
  let d : ℕ → ℂ → ℂ := fun m w ↦ ∑' n : ℕ, b m n * w ^ n
  have hd_diff : ∀ m : ℕ, DifferentiableOn ℂ (d m) (ball (0 : ℂ) 1) := fun m ↦
    Complex.differentiableOn_tsum_of_summable_norm (hb_row_sum m)
      (fun n ↦ (differentiableOn_const _).mul (differentiableOn_pow _)) isOpen_ball
      fun n w hw ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le)
  have hd_coeff : ∀ m n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n (d m) 0 = b m n := fun m n ↦
    taylorCoeff_of_hasSum_pow zero_lt_one (by simpa using hb_row_sum m) EventuallyEq.rfl n
  let Hr : ℂ → ℂ → ℂ := fun z w ↦ H ((r : ℂ) * z) ((r : ℂ) * w)
  have hHr_slice : ∀ w ∈ ball (0 : ℂ) 1,
      DifferentiableOn ℂ (fun z ↦ Hr z w) (ball (0 : ℂ) 1) := fun w hw z hz ↦ by
    have hz_in : ((r : ℂ) * z, (r : ℂ) * w) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := ⟨by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz], by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]⟩
    have hm : DifferentiableAt ℂ (fun x : ℂ ↦ ((r : ℂ) * x, (r : ℂ) * w)) z :=
      ((differentiableAt_id (𝕜 := ℂ)).const_mul (r : ℂ)).prodMk
        (differentiableAt_const ((r : ℂ) * w))
    exact ((hH _ hz_in).differentiableAt.comp z hm).differentiableWithinAt
  have hsum_d : Summable (fun j : ℕ ↦ ∑' n : ℕ, ‖b j n‖) := by
    refine Summable.of_nonneg_of_le (fun j ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hgeo_sum.mul_left (M * ∑' n : ℕ, (r / R) ^ n))
    calc ∑' n : ℕ, ‖b j n‖
        ≤ ∑' n : ℕ, (M * (r / R) ^ j) * (r / R) ^ n :=
          (hb_row_sum j).tsum_le_tsum (fun n ↦ by simpa [mul_assoc] using hb_bound j n)
            (hgeo_sum.mul_left _)
      _ = (M * ∑' n : ℕ, (r / R) ^ n) * (r / R) ^ j := by rw [tsum_mul_left]; ring
  have hHr_slice_coeff : ∀ w ∈ ball (0 : ℂ) 1, ∀ m : ℕ,
      (m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun z ↦ Hr z w) 0 = d m w := fun w hw m ↦ by
    have heq_slice : (fun z : ℂ ↦ ∑' j : ℕ, d j w * z ^ j) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ Hr z w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      have hb1 : ∀ {x y : ℂ}, x ∈ ball (0 : ℂ) 1 → y ∈ ball (0 : ℂ) 1 → ∀ m n,
          ‖b m n * x ^ m * y ^ n‖ ≤ ‖b m n‖ := fun {x y} hx hy m n ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        calc ‖b m n‖ * ‖x‖ ^ m * ‖y‖ ^ n ≤ ‖b m n‖ * 1 * 1 := by
              gcongr
              · exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hx).le
              · exact pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hy).le
          _ = ‖b m n‖ := by ring
      have hsum_p : Summable (fun p : ℕ × ℕ ↦ b p.1 p.2 * z ^ p.1 * w ^ p.2) :=
        Summable.of_norm_bounded hb_prod_sum fun p ↦ hb1 hz hw p.1 p.2
      have hsum_r : ∀ j : ℕ, Summable (fun n : ℕ ↦ b j n * z ^ j * w ^ n) := fun j ↦
        Summable.of_norm_bounded (hb_row_sum j) fun n ↦ hb1 hz hw j n
      dsimp only [Hr]
      rw [← (hHr_hasSum z (ball_subset_closedBall hz) w (ball_subset_closedBall hw)).tsum_eq,
        hsum_p.tsum_prod' hsum_r]
      refine tsum_congr fun j ↦ ?_
      dsimp only [d]; rw [← tsum_mul_right]; refine tsum_congr fun n ↦ by ring
    have hdw_sum : Summable fun j : ℕ ↦ ‖d j w‖ * (1 : ℝ) ^ j := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hsum_d
      rw [one_pow, mul_one]
      have hsum_w : Summable (fun n : ℕ ↦ ‖b j n * w ^ n‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le)) (hb_row_sum j)
      exact (norm_tsum_le_tsum_norm hsum_w).trans (hsum_w.tsum_le_tsum (fun n ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw).le)) (hb_row_sum j))
    exact taylorCoeff_of_hasSum_pow zero_lt_one hdw_sum heq_slice m
  have hdiag_diff : DifferentiableOn ℂ (fun z ↦ Hr z z) (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hz_in : ((r : ℂ) * z, (r : ℂ) * z) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := ⟨by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz], by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]⟩
    have hm : DifferentiableAt ℂ (fun x : ℂ ↦ ((r : ℂ) * x, (r : ℂ) * x)) z :=
      ((differentiableAt_id (𝕜 := ℂ)).const_mul (r : ℂ)).prodMk
        ((differentiableAt_id (𝕜 := ℂ)).const_mul (r : ℂ))
    exact ((hH _ hz_in).differentiableAt.comp z hm).differentiableWithinAt
  have hdiag_coeff : ∀ k : ℕ, (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun z ↦ Hr z z) 0 =
      ∑ p ∈ Finset.antidiagonal k, b p.1 p.2 := fun k ↦ by
    have heq_diag : (fun z : ℂ ↦ ∑' p : ℕ × ℕ, b p.1 p.2 * z ^ (p.1 + p.2)) =ᶠ[𝓝 (0 : ℂ)]
        (fun z ↦ Hr z z) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      exact ((hHr_hasSum z (ball_subset_closedBall hz) z (ball_subset_closedBall hz)).congr_fun
        fun p ↦ by rw [pow_add]; ring).tsum_eq
    have hs := hasSum_iteratedDeriv_of_summable_norm
      (F := fun (p : ℕ × ℕ) (z : ℂ) ↦ b p.1 p.2 * z ^ (p.1 + p.2)) hb_prod_sum
      (fun p ↦ (differentiableOn_const _).mul (differentiableOn_pow _)) isOpen_ball
      (fun p z hz ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le))
      k (mem_ball_self zero_lt_one)
    rw [heq_diag.iteratedDeriv_eq k] at hs
    have hs' : HasSum (fun p : ℕ × ℕ ↦
        if p ∈ Finset.antidiagonal k then b p.1 p.2 * (k.factorial : ℂ) else 0)
        (iteratedDeriv k (fun z ↦ Hr z z) 0) :=
      hs.congr_fun fun p ↦ by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
        by_cases hpk : p.1 + p.2 = k
        · simp [Finset.mem_antidiagonal, hpk]
        · simp [Finset.mem_antidiagonal, hpk, Ne.symm hpk]
    have hsum_fin : HasSum (fun p : ℕ × ℕ ↦
        if p ∈ Finset.antidiagonal k then b p.1 p.2 * (k.factorial : ℂ) else 0)
        (∑ p ∈ Finset.antidiagonal k, b p.1 p.2 * (k.factorial : ℂ)) := by
      have h_sum_ite : (∑ p ∈ Finset.antidiagonal k,
          if p ∈ Finset.antidiagonal k then b p.1 p.2 * (k.factorial : ℂ) else 0) =
          ∑ p ∈ Finset.antidiagonal k, b p.1 p.2 * (k.factorial : ℂ) :=
        Finset.sum_congr rfl fun p hp ↦ by simp [hp]
      rw [← h_sum_ite]
      exact hasSum_sum_of_ne_finset_zero fun p hp ↦ by simp [hp]
    rw [hs'.unique hsum_fin, ← Finset.sum_mul,
      mul_comm _ (k.factorial : ℂ), ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  have hLHS : (∫⁻ z, ‖Hr z z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2)) =
      ∑' k : ℕ, ENNReal.ofReal (bergmanMonomialNormSq (γ + δ + 2) k *
        ‖∑ p ∈ Finset.antidiagonal k, b p.1 p.2‖ ^ 2) := by
    rw [lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hγδ hdiag_diff]
    simp_rw [hdiag_coeff]
  have hterm_le : ∀ k : ℕ, ENNReal.ofReal (bergmanMonomialNormSq (γ + δ + 2) k *
        ‖∑ p ∈ Finset.antidiagonal k, b p.1 p.2‖ ^ 2) ≤
      ∑ p ∈ Finset.antidiagonal k, ENNReal.ofReal
        (bergmanMonomialNormSq γ p.1 * bergmanMonomialNormSq δ p.2 * ‖b p.1 p.2‖ ^ 2) := fun k ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ mul_nonneg (mul_nonneg
      (bergmanMonomialNormSq_pos hγ p.1).le (bergmanMonomialNormSq_pos hδ p.2).le) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm_sq : ‖∑ p ∈ Finset.antidiagonal k, b p.1 p.2‖ ^ 2 ≤
        (∑ p ∈ Finset.antidiagonal k, ‖b p.1 p.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have htitu := Finset.sq_sum_div_le_sum_sq_div (Finset.antidiagonal k) (fun p ↦ ‖b p.1 p.2‖)
      (g := fun p ↦ (bergmanMonomialNormSq γ p.1 * bergmanMonomialNormSq δ p.2)⁻¹)
      fun p _ ↦ inv_pos.mpr (mul_pos (bergmanMonomialNormSq_pos hγ p.1)
        (bergmanMonomialNormSq_pos hδ p.2))
    have hsum_w : (∑ p ∈ Finset.antidiagonal k,
        (bergmanMonomialNormSq γ p.1 * bergmanMonomialNormSq δ p.2)⁻¹) =
        (bergmanMonomialNormSq (γ + δ + 2) k)⁻¹ := by
      have hrc := risingCoeff_add (γ + 2) (δ + 2) k
      rw [show (γ + 2) + (δ + 2) = (γ + δ + 2) + 2 by ring,
        ← inv_bergmanMonomialNormSq_eq_risingCoeff hγδ k] at hrc
      rw [hrc]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_inv, ← inv_bergmanMonomialNormSq_eq_risingCoeff hγ p.1,
        ← inv_bergmanMonomialNormSq_eq_risingCoeff hδ p.2]
    rw [hsum_w, div_inv_eq_mul, mul_comm _ (bergmanMonomialNormSq (γ + δ + 2) k)] at htitu
    refine ((mul_le_mul_of_nonneg_left hnorm_sq (bergmanMonomialNormSq_pos hγδ k).le).trans
      htitu).trans_eq (Finset.sum_congr rfl fun p _ ↦ by
        rw [div_inv_eq_mul, mul_comm (‖b p.1 p.2‖ ^ 2)])
  have hRHS : (∫⁻ w, (∫⁻ z, ‖Hr z w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
        ∂normalizedWeightedDiskAreaMeasure δ) =
      ∑' m : ℕ, ∑' n : ℕ, ENNReal.ofReal
        (bergmanMonomialNormSq γ m * bergmanMonomialNormSq δ n * ‖b m n‖ ^ 2) := by
    have hinner_w : ∀ᵐ w ∂normalizedWeightedDiskAreaMeasure δ,
        (∫⁻ z, ‖Hr z w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ) =
        ∑' m : ℕ, ENNReal.ofReal (bergmanMonomialNormSq γ m) *
          (ball (0 : ℂ) 1).indicator (fun w ↦ ‖d m w‖ₑ ^ 2) w :=
      (ae_mem_ball_normalizedWeightedDiskAreaMeasure δ).mono fun w hw ↦ by
        rw [lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hγ (hHr_slice w hw)]
        refine tsum_congr fun m ↦ ?_
        rw [hHr_slice_coeff w hw m, indicator_of_mem hw,
          ENNReal.ofReal_mul (bergmanMonomialNormSq_pos hγ m).le, enorm_sq_eq_ofReal_norm_sq]
    rw [lintegral_congr_ae hinner_w, MeasureTheory.lintegral_tsum
      (f := fun m w ↦ ENNReal.ofReal (bergmanMonomialNormSq γ m) *
        (ball (0 : ℂ) 1).indicator (fun w ↦ ‖d m w‖ₑ ^ 2) w)
      (fun m ↦ (measurable_const.mul (measurable_ball_indicator_enorm_sq
        (hd_diff m).continuousOn)).aemeasurable)]
    refine tsum_congr fun m ↦ ?_
    have hmeas_eq :
        (∫⁻ w, (ball (0 : ℂ) 1).indicator (fun w ↦ ‖d m w‖ₑ ^ 2) w
          ∂normalizedWeightedDiskAreaMeasure δ) =
        ∫⁻ w, ‖d m w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure δ :=
      lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure δ).mono fun w hw ↦
        Set.indicator_of_mem hw (fun w ↦ ‖d m w‖ₑ ^ 2))
    rw [lintegral_const_mul _ (measurable_ball_indicator_enorm_sq (hd_diff m).continuousOn),
      hmeas_eq, lintegral_norm_sq_normalizedWeightedDiskAreaMeasure_eq_tsum hδ (hd_diff m),
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [hd_coeff m n, ← ENNReal.ofReal_mul (bergmanMonomialNormSq_pos hγ m).le, mul_assoc]
  rw [hLHS, hRHS]
  refine (tsum_le_tsum hterm_le).trans_eq ?_
  let G : ℕ × ℕ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (bergmanMonomialNormSq γ p.1 * bergmanMonomialNormSq δ p.2 * ‖b p.1 p.2‖ ^ 2)
  calc ∑' k : ℕ, ∑ p ∈ Finset.antidiagonal k, G p
      = ∑' k : ℕ, ∑' p : ↥(Finset.antidiagonal k), G (sigmaAntidiagonalEquivProdNat ⟨k, p⟩) := by
          refine tsum_congr fun k ↦ ?_
          rw [← Finset.sum_coe_sort (Finset.antidiagonal k) G,
            ← tsum_fintype (L := .unconditional _)]
          rfl
    _ = ∑' q : (Σ k : ℕ, ↥(Finset.antidiagonal k)), G (sigmaAntidiagonalEquivProdNat q) :=
          (tsum_sigma' fun q : (Σ k : ℕ, ↥(Finset.antidiagonal k)) ↦
            G (sigmaAntidiagonalEquivProdNat q)).symm
    _ = ∑' p : ℕ × ℕ, G p := tsum_comp_eq_tsum_of_equiv sigmaAntidiagonalEquivProdNat G
    _ = ∑' m : ℕ, ∑' n : ℕ, G (m, n) := tsum_prod'

private lemma double_lintegral_dilated_le {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {H : ℂ → ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ (Function.uncurry H) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ w, (∫⁻ z, ‖H ((r : ℂ) * z) ((r : ℂ) * w)‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
        ∂normalizedWeightedDiskAreaMeasure δ ≤
      ∫⁻ w, (∫⁻ z, ‖H z w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
        ∂normalizedWeightedDiskAreaMeasure δ := by
  have h1 : (∫⁻ w, (∫⁻ z, ‖H ((r : ℂ) * z) ((r : ℂ) * w)‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
        ∂normalizedWeightedDiskAreaMeasure δ) ≤
      ∫⁻ w, (∫⁻ z, ‖H z ((r : ℂ) * w)‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
        ∂normalizedWeightedDiskAreaMeasure δ := by
    refine lintegral_mono_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure δ).mono fun w hw ↦ ?_)
    refine lintegral_comp_real_mul_le hγ hr0 hr1 (f := fun z ↦ H z ((r : ℂ) * w)) fun z hz ↦ ?_
    have hz_in : (z, (r : ℂ) * w) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := ⟨hz, by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
      nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]⟩
    have hm : DifferentiableAt ℂ (fun x : ℂ ↦ (x, (r : ℂ) * w)) z :=
      (differentiableAt_id (𝕜 := ℂ)).prodMk (differentiableAt_const ((r : ℂ) * w))
    exact ((hH _ hz_in).differentiableAt.comp z hm).differentiableWithinAt
  have hswap1 :
      (∫⁻ w, (∫⁻ z, ‖H z ((r : ℂ) * w)‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
        ∂normalizedWeightedDiskAreaMeasure δ) =
      ∫⁻ z, (∫⁻ w, ‖H z ((r : ℂ) * w)‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure δ)
        ∂normalizedWeightedDiskAreaMeasure γ := by
    simp_rw [enorm_sq_eq_ofReal_norm_sq]
    refine lintegral_lintegral_swap_ball hδ hγ ?_
    have hcont : ContinuousOn (fun p : ℂ × ℂ ↦ H p.2 ((r : ℂ) * p.1))
        (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :=
      hH.continuousOn.comp
        (continuous_snd.prodMk (continuous_const.mul continuous_fst)).continuousOn
        fun p hp ↦ ⟨hp.2, by
          dsimp only [Pi.mul_apply]; rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
          nlinarith [norm_nonneg p.1, mem_ball_zero_iff.mp hp.1]⟩
    exact (continuous_norm.comp_continuousOn hcont).pow 2
  have h2 : (∫⁻ z, (∫⁻ w, ‖H z ((r : ℂ) * w)‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure δ)
        ∂normalizedWeightedDiskAreaMeasure γ) ≤
      ∫⁻ z, (∫⁻ w, ‖H z w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure δ)
        ∂normalizedWeightedDiskAreaMeasure γ := by
    refine lintegral_mono_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure γ).mono fun z hz ↦ ?_)
    refine lintegral_comp_real_mul_le hδ hr0 hr1 (f := fun w ↦ H z w) fun w hw ↦ ?_
    have hm : DifferentiableAt ℂ (fun x : ℂ ↦ (z, x)) w :=
      (differentiableAt_const z).prodMk (differentiableAt_id (𝕜 := ℂ))
    exact ((hH (z, w) ⟨hz, hw⟩).differentiableAt.comp w hm).differentiableWithinAt
  have hswap2 :
      (∫⁻ z, (∫⁻ w, ‖H z w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure δ)
        ∂normalizedWeightedDiskAreaMeasure γ) =
      ∫⁻ w, (∫⁻ z, ‖H z w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
        ∂normalizedWeightedDiskAreaMeasure δ := by
    simp_rw [enorm_sq_eq_ofReal_norm_sq]
    exact lintegral_lintegral_swap_ball hγ hδ
      ((continuous_norm.comp_continuousOn hH.continuousOn).pow 2)
  exact h1.trans (hswap1.trans_le (h2.trans_eq hswap2))

/-- **Diagonal Bergman restriction inequality on the bidisc**: for `-1 < γ`, `-1 < δ`, and any
jointly holomorphic `H : ℂ → ℂ → ℂ` on `Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1`,
`∫⁻ z, ‖H z z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2) ≤
  ∫⁻ w, (∫⁻ z, ‖H z w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
    ∂normalizedWeightedDiskAreaMeasure δ`. -/
theorem lintegral_norm_sq_diag_le_double_lintegral {γ δ : ℝ} (hγ : -1 < γ) (hδ : -1 < δ)
    {H : ℂ → ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ (Function.uncurry H) (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)) :
    ∫⁻ z, ‖H z z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2) ≤
      ∫⁻ w, (∫⁻ z, ‖H z w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
        ∂normalizedWeightedDiskAreaMeasure δ := by
  have hγδ : -1 < γ + δ + 2 := by linarith
  let r : ℕ → ℝ := fun k ↦ 1 - ((k + 2 : ℝ)⁻¹)
  have hr0 : ∀ k : ℕ, 0 < r k := fun k ↦ by
    dsimp only [r]; have : (1 : ℝ) < (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [inv_lt_one_of_one_lt₀ this]
  have hr1 : ∀ k : ℕ, r k < 1 := fun k ↦ by
    dsimp only [r]; have : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    linarith [inv_pos.mpr this]
  have hr_tend : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hinv
  let F_seq : ℕ → ℂ → ℝ≥0∞ := fun k z ↦
    (ball (0 : ℂ) 1).indicator (fun z ↦ ‖H ((r k : ℂ) * z) ((r k : ℂ) * z)‖ₑ ^ 2) z
  let F_lim : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ‖H z z‖ₑ ^ 2)
  have hF_meas : ∀ k : ℕ,
      AEMeasurable (F_seq k) (normalizedWeightedDiskAreaMeasure (γ + δ + 2)) := fun k ↦
    (measurable_ball_indicator_enorm_sq (hH.continuousOn.comp
      ((continuous_const.mul continuous_id).prodMk (continuous_const.mul continuous_id)
        ).continuousOn fun z hz ↦ ⟨by
          dsimp only [Pi.mul_apply]
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr0 k).le, id_eq]
          nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz, hr1 k], by
          dsimp only [Pi.mul_apply]
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr0 k).le, id_eq]
          nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz, hr1 k]⟩)).aemeasurable
  have hF_tend : ∀ z : ℂ, Tendsto (fun k ↦ F_seq k z) atTop (𝓝 (F_lim z)) := fun z ↦ by
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [F_seq, F_lim, indicator_of_mem hz, enorm_sq_eq_ofReal_norm_sq]
      have h1 : Tendsto (fun k : ℕ ↦ (r k : ℂ) * z) atTop (𝓝 z) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend).mul_const z
      have hcont := (hH.continuousOn.continuousAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hz, hz⟩)).tendsto.comp (h1.prodMk_nhds h1)
      dsimp only [Function.comp_def, Function.uncurry] at hcont
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_norm.continuousAt.tendsto.comp hcont).pow 2)
    · simp [F_seq, F_lim, indicator_of_notMem hz]
  have hliminf : ∫⁻ z, F_lim z ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2) ≤
      liminf (fun k ↦ ∫⁻ z, F_seq k z ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2)) atTop := by
    have heq_lim : F_lim = fun z ↦ liminf (fun k ↦ F_seq k z) atTop := by
      ext z; exact (hF_tend z).liminf_eq.symm
    rw [heq_lim]; exact MeasureTheory.lintegral_liminf_le' hF_meas
  have hae_lim : (∫⁻ z, ‖H z z‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2)) =
      ∫⁻ z, F_lim z ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2) :=
    lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure (γ + δ + 2)).mono
      fun z hz ↦ by simp [F_lim, hz])
  have hk_bound : ∀ k : ℕ,
      (∫⁻ z, F_seq k z ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2)) ≤
        ∫⁻ w, (∫⁻ z, ‖H z w‖ₑ ^ 2 ∂normalizedWeightedDiskAreaMeasure γ)
          ∂normalizedWeightedDiskAreaMeasure δ := fun k ↦ by
    have hae_k : (∫⁻ z, F_seq k z ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2)) =
        ∫⁻ z, ‖H ((r k : ℂ) * z) ((r k : ℂ) * z)‖ₑ ^ 2
          ∂normalizedWeightedDiskAreaMeasure (γ + δ + 2) :=
      lintegral_congr_ae ((ae_mem_ball_normalizedWeightedDiskAreaMeasure (γ + δ + 2)).mono
        fun z hz ↦ by simp [F_seq, hz])
    rw [hae_k]
    exact (lintegral_diag_dilated_le hγ hδ hH (hr0 k) (hr1 k)).trans
      (double_lintegral_dilated_le hγ hδ hH (hr0 k).le (hr1 k))
  rw [hae_lim]
  exact hliminf.trans (liminf_le_of_frequently_le (Eventually.of_forall hk_bound).frequently)

end DiagonalRestriction

end Complex
