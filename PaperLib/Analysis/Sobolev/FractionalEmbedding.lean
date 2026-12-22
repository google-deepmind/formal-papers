/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.GagliardoWsp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Fractional Sobolev Embeddings, Poincaré Inequality, and Rellich–Kondrachov Compactness

This module establishes the fundamental embedding, Poincaré, and compactness theorems for
fractional Gagliardo–Sobolev spaces `W^{s,p}` and `W_0^{s,p}(Ω)` (`TauCeti.MemWsp`,
`TauCeti.MemWspZero`) on finite-dimensional real inner product spaces `E` (`N = finrank ℝ E ≥ 1`)
under standard Lean axioms, following the elementary potential-free methods of
Di Nezza–Palatucci–Valdinoci, *Bull. Sci. Math.* **136** (2012), §§6–7:

1. **Quantitative `L^p` translation continuity and fractional Poincaré inequality**:
   ball-averaging of increments bounds `∫ |u(x + h) - u(x)|^p dx` by
   `fracTransConst N p s * ‖h‖^(s * p) * [u]_{W^{s,p}(E)}^p`, yielding the fractional Poincaré
   inequality on bounded domains `Ω ⊆ E` for `u ∈ W_0^{s,p}(Ω)` with explicit constant
   `fracPoincareConst p s Ω` uniformly bounded on compact intervals `p ∈ [1, 2]`.
2. **Fractional Rellich–Kondrachov `L^p` compactness**:
   combining the quantitative translation bound, the fractional Poincaré inequality, the
   Fréchet–Kolmogorov criterion
   (`TauCeti.isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl`),
   and subsequence extraction (`TauCeti.exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral`)
   yields `L^p` and almost-everywhere sequential compactness for seminorm-bounded sequences in
   `W_0^{s,p}(Ω)` on bounded domains.
3. **Non-vacuity and sharpness witnesses**:
   strictly positive smooth witness in `W_0^{s,p}(ball 0 1)`, failure of fractional Poincaré on
   `W^{s,p}(ball 0 1)` without exterior vanishing, and failure of `L^p` compactness on `Set.univ`
   under spatial translations.

## Main declarations

* `MeasureTheory.fracTransConst`, `MeasureTheory.lintegral_enorm_add_sub_rpow_le_gagliardoEnergy`,
  `MeasureTheory.integral_abs_add_sub_rpow_le_gagliardoSeminorm_rpow`,
  `MeasureTheory.eLpNorm_add_sub_le_gagliardoSeminorm`,
  `MeasureTheory.eLpNorm_add_sub_toReal_le_gagliardoSeminorm`
* `MeasureTheory.fracPoincareConst`,
  `MeasureTheory.eLpNorm_toReal_le_gagliardoSeminorm_of_memWspZero`,
  `MeasureTheory.integral_abs_rpow_le_gagliardoSeminorm_rpow_of_memWspZero`,
  `MeasureTheory.exists_fracPoincareConst_le_on_Icc`
* `MeasureTheory.isCompact_closure_lp_of_memWspZero_le`,
  `MeasureTheory.exists_subseq_tendsto_lp_and_ae_of_memWspZero`
* `MeasureTheory.exists_pos_memWspZero_ball_one`,
  `MeasureTheory.not_exists_poincare_const_memWsp_ball_one`,
  `MeasureTheory.exists_memWsp_univ_seq_no_lp_convergent_subseq`

## References

* Dingding Li, Chao Zhang, *On the solutions of nonlocal 1-Laplacian equation with $L^1$-data*,
  arXiv:2311.00218 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Quantitative `L^p` Translation Estimate and Fractional Poincaré Inequality -/

section TranslationAndPoincare

/-- Quantitative dimensional factor in the fractional `L^p` translation increment inequality on an
`N`-dimensional Euclidean space:
`2 ^ (p - 1) * (2 ^ (N + s * p) + 1) / (√π ^ N / Γ(N / 2 + 1))`. -/
@[expose]
def fracTransConst (N : ℕ) (p s : ℝ) : ℝ :=
  (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ ((N : ℝ) + s * p) + 1) /
    (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1))

theorem fracTransConst_def :
    fracTransConst = fun (N : ℕ) (p s : ℝ) ↦
      (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ ((N : ℝ) + s * p) + 1) /
        (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1)) :=
  rfl

@[simp, grind =]
theorem fracTransConst_apply (N : ℕ) (p s : ℝ) :
    fracTransConst N p s =
      (2 : ℝ) ^ (p - 1) * ((2 : ℝ) ^ ((N : ℝ) + s * p) + 1) /
        (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1)) :=
  rfl

/-- Strict positivity of `MeasureTheory.fracTransConst`. -/
theorem fracTransConst_pos (N : ℕ) (p s : ℝ) : 0 < fracTransConst N p s := by
  rw [fracTransConst_apply]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgam : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

private lemma volume_real_unitBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (volume : Measure E).real (ball (0 : E) 1) =
      Real.sqrt Real.pi ^ Module.finrank ℝ E /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
  have hpos : 0 ≤ Real.sqrt Real.pi ^ Module.finrank ℝ E /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2 + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity
  rw [measureReal_def, InnerProductSpace.volume_ball (0 : E) 1, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal hpos]

private lemma enorm_add_rpow_le_two_rpow_sub_one {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    ‖a + b‖ₑ ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hconv := (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg a))
    (mem_Ici.mpr (abs_nonneg b)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  have hlhs : ((1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b|) ^ p =
      (2 : ℝ) ^ (-p) * (|a| + |b|) ^ p := by
    rw [show (1 / 2 : ℝ) * |a| + (1 / 2 : ℝ) * |b| = (2 : ℝ)⁻¹ * (|a| + |b|) by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      Real.rpow_neg (by positivity)]
  rw [hlhs] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
  have h2p : (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p) * (|a| + |b|) ^ p) = (|a| + |b|) ^ p := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel,
      Real.rpow_zero, one_mul]
  have hrhs : (2 : ℝ) ^ p * ((1 / 2 : ℝ) * |a| ^ p + (1 / 2 : ℝ) * |b| ^ p) =
      (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
    rw [show (1 / 2 : ℝ) * |a| ^ p + (1 / 2 : ℝ) * |b| ^ p =
        (2 : ℝ) ^ (-1 : ℝ) * (|a| ^ p + |b| ^ p) by norm_num; ring,
      ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
  rw [h2p, hrhs] at hmul
  have htri : |a + b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) :=
    (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) hp0).trans hmul
  have heq : ∀ x : ℝ, ‖x‖ₑ ^ p = ENNReal.ofReal (|x| ^ p) := fun x ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) hp0]
  rw [heq, heq, heq, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal htri

private lemma gagliardoEnergy_univ_eq_lintegral_increment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p s : ℝ} {u : E → ℝ} (hu : AEMeasurable u volume) :
    gagliardoEnergy p s Set.univ u =
      ∫⁻ w : E, (‖w‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ *
        ∫⁻ x : E, ‖u (x + w) - u x‖ₑ ^ p ∂volume ∂volume := by
  have hu_eq : u =ᵐ[volume] hu.mk u := hu.ae_eq_mk
  have hcongr_lhs : gagliardoEnergy p s Set.univ u = gagliardoEnergy p s Set.univ (hu.mk u) :=
    gagliardoEnergy_congr_ae (by simpa using hu_eq)
  have hcongr_rhs :
      ∫⁻ w : E, (‖w‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ *
        ∫⁻ x : E, ‖u (x + w) - u x‖ₑ ^ p ∂volume ∂volume =
      ∫⁻ w : E, (‖w‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s))⁻¹ *
        ∫⁻ x : E, ‖hu.mk u (x + w) - hu.mk u x‖ₑ ^ p ∂volume ∂volume := by
    refine lintegral_congr fun w ↦ congrArg _ (lintegral_congr_ae ?_)
    have hshift : (fun x : E ↦ u (x + w)) =ᵐ[volume] fun x : E ↦ hu.mk u (x + w) :=
      (measurePreserving_add_right volume w).quasiMeasurePreserving.ae_eq_comp hu_eq
    filter_upwards [hu_eq, hshift] with x hx1 hx2
    rw [hx1, hx2]
  rw [hcongr_lhs, hcongr_rhs]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  rw [gagliardoEnergy_def, Measure.restrict_univ]
  have hinner_eq : ∀ x : E,
      ∫⁻ y : E, ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume =
      ∫⁻ w : E, ‖u' (x + w) - u' x‖ₑ ^ p / ‖w‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume := by
    intro x
    rw [← lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun y : E ↦ ‖u' x - u' y‖ₑ ^ p / ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) x]
    exact lintegral_congr fun w ↦ by simp only [sub_add_cancel_left, eNorm_neg, eNorm_sub_rev]
  simp_rw [hinner_eq]
  have hjoint : Measurable (fun z : E × E ↦
      ‖u' (z.1 + z.2) - u' z.1‖ₑ ^ p / ‖z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) :=
    ((((hu'_m.comp (measurable_fst.add measurable_snd)).sub
      (hu'_m.comp measurable_fst)).eNorm).pow_const p).div ((measurable_snd.eNorm).pow_const _)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  refine lintegral_congr fun w ↦ ?_
  have hm_x : Measurable (fun x : E ↦ ‖u' (x + w) - u' x‖ₑ ^ p) :=
    (((hu'_m.comp (measurable_id.add measurable_const)).sub hu'_m).eNorm).pow_const p
  rw [← lintegral_const_mul _ hm_x]
  exact lintegral_congr fun x ↦ by rw [div_eq_mul_inv, mul_comm]

section AmbientSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Quantitative `L^p` translation bound in `ℝ≥0∞` (energy form).**
For `1 ≤ p`, `0 < s`, an a.e. measurable `u : E → ℝ`, and any shift `h : E`, averaging
`u(x + h) - u(x) = (u(x + h) - u(x + z)) + (u(x + z) - u(x))` over `z ∈ ball 0 ‖h‖` bounds the
`L^p` increment integral by `fracTransConst (finrank ℝ E) p s * ‖h‖ ^ (s * p)` times
`gagliardoEnergy p s Set.univ u`. -/
theorem lintegral_enorm_add_sub_rpow_le_gagliardoEnergy {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    {u : E → ℝ} (hu : AEMeasurable u volume) (h : E) :
    ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal (fracTransConst (Module.finrank ℝ E) p s * ‖h‖ ^ (s * p)) *
        gagliardoEnergy p s Set.univ u := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsp_pos : 0 < s * p := mul_pos hs0 hp_pos
  rcases eq_or_ne h 0 with rfl | hh
  · simp [ENNReal.zero_rpow_of_pos hp_pos, Real.zero_rpow hsp_pos.ne']
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  set N : ℕ := Module.finrank ℝ E
  set γ : ℝ := (N : ℝ) + p * s
  have hγ_pos : 0 < γ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) (mul_pos hp_pos hs0)
  have hu_eq : u =ᵐ[volume] hu.mk u := hu.ae_eq_mk
  have hlhs_eq : ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume =
      ∫⁻ x : E, ‖hu.mk u (x + h) - hu.mk u x‖ₑ ^ p ∂volume := by
    refine lintegral_congr_ae ?_
    have hshift := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hu_eq
    filter_upwards [hu_eq, hshift] with x hx1 hx2
    dsimp only [Function.comp_def] at hx2
    rw [hx1, hx2]
  rw [hlhs_eq, gagliardoEnergy_congr_ae (by simpa using hu_eq)]
  generalize hu' : hu.mk u = u'
  have hu'_m : Measurable u' := hu' ▸ hu.measurable_mk
  set B : Set E := ball (0 : E) ‖h‖
  have hB_pos : 0 < (volume : Measure E) B := measure_ball_pos volume 0 hh_pos
  have hB_lt : (volume : Measure E) B < ⊤ := measure_ball_lt_top
  set J : E → ℝ≥0∞ := fun w ↦ ∫⁻ x : E, ‖u' (x + w) - u' x‖ₑ ^ p ∂volume
  have hJ_meas : Measurable J := by
    have hjoint : Measurable (fun q : E × E ↦ ‖u' (q.2 + q.1) - u' q.2‖ₑ ^ p) :=
      (((hu'_m.comp (measurable_snd.add measurable_fst)).sub
        (hu'_m.comp measurable_snd)).eNorm).pow_const p
    exact hjoint.lintegral_prod_right'
  have hJ_zero : J 0 = 0 := by simp [J, ENNReal.zero_rpow_of_pos hp_pos]
  have hstep_z : ∀ z ∈ B, J h ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (J (h - z) + J z) := fun z _ ↦ by
    have hpt : ∀ x : E, ‖u' (x + h) - u' x‖ₑ ^ p ≤
        ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
          (‖u' ((x + z) + (h - z)) - u' (x + z)‖ₑ ^ p + ‖u' (x + z) - u' x‖ₑ ^ p) := fun x ↦ by
      have hsplit : u' (x + h) - u' x =
          (u' ((x + z) + (h - z)) - u' (x + z)) + (u' (x + z) - u' x) := by
        have h1 : (x + z) + (h - z) = x + h := by abel
        rw [h1]; ring
      rw [hsplit]
      exact enorm_add_rpow_le_two_rpow_sub_one hp _ _
    have hm1 : Measurable (fun x : E ↦ ‖u' ((x + z) + (h - z)) - u' (x + z)‖ₑ ^ p) :=
      (((hu'_m.comp ((measurable_id.add measurable_const).add measurable_const)).sub
        (hu'_m.comp (measurable_id.add measurable_const))).eNorm).pow_const p
    have hm2 : Measurable (fun x : E ↦ ‖u' (x + z) - u' x‖ₑ ^ p) :=
      (((hu'_m.comp (measurable_id.add measurable_const)).sub hu'_m).eNorm).pow_const p
    calc J h
        ≤ ∫⁻ x : E, ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            (‖u' ((x + z) + (h - z)) - u' (x + z)‖ₑ ^ p +
              ‖u' (x + z) - u' x‖ₑ ^ p) ∂volume := lintegral_mono hpt
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            ((∫⁻ x : E, ‖u' ((x + z) + (h - z)) - u' (x + z)‖ₑ ^ p ∂volume) + J z) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (J (h - z) + J z) := by
          congr 2
          exact lintegral_add_right_eq_self (fun y : E ↦ ‖u' (y + (h - z)) - u' y‖ₑ ^ p) z
  have hker_bound : ∀ {R : ℝ}, 0 < R → ∀ w : E, ‖w‖ < R →
      J w ≤ ENNReal.ofReal (R ^ γ) * ((‖w‖ₑ ^ γ)⁻¹ * J w) := fun {R} hR w hw ↦ by
    by_cases hw0 : w = 0
    · simp [hw0, hJ_zero]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hle : ‖w‖ₑ ^ γ ≤ ENNReal.ofReal (R ^ γ) := by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hw_pos]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hw_pos.le hw.le hγ_pos.le)
      have hne0 : ‖w‖ₑ ^ γ ≠ 0 := (ENNReal.rpow_pos (eNorm_pos.mpr hw0) eNorm_lt_top.ne).ne'
      have hnet : ‖w‖ₑ ^ γ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      calc J w = ‖w‖ₑ ^ γ * ((‖w‖ₑ ^ γ)⁻¹ * J w) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnet, one_mul]
        _ ≤ ENNReal.ofReal (R ^ γ) * ((‖w‖ₑ ^ γ)⁻¹ * J w) := by gcongr
  have hint_B2 : ∫⁻ z in B, J z ∂volume ≤
      ENNReal.ofReal (‖h‖ ^ γ) * gagliardoEnergy p s Set.univ u' := by
    calc ∫⁻ z in B, J z ∂volume
        ≤ ∫⁻ z in B, ENNReal.ofReal (‖h‖ ^ γ) * ((‖z‖ₑ ^ γ)⁻¹ * J z) ∂volume :=
          setLIntegral_mono' measurableSet_ball fun z hz ↦
            hker_bound hh_pos z (by simpa [B] using hz)
      _ ≤ ∫⁻ z : E, ENNReal.ofReal (‖h‖ ^ γ) * ((‖z‖ₑ ^ γ)⁻¹ * J z) ∂volume :=
          setLIntegral_le_lintegral B _
      _ = ENNReal.ofReal (‖h‖ ^ γ) * gagliardoEnergy p s Set.univ u' := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            gagliardoEnergy_univ_eq_lintegral_increment hu'_m.aemeasurable]
  have hint_B1 : ∫⁻ z in B, J (h - z) ∂volume ≤
      ENNReal.ofReal ((2 * ‖h‖) ^ γ) * gagliardoEnergy p s Set.univ u' := by
    have hind : ∫⁻ z in B, J (h - z) ∂volume =
        ∫⁻ z : E, B.indicator (fun z ↦ J (h - z)) z ∂volume := by
      rw [lintegral_indicator measurableSet_ball]
    have hsub_mp : ∫⁻ z : E, B.indicator (fun z ↦ J (h - z)) z ∂volume =
        ∫⁻ w : E, B.indicator (fun z ↦ J (h - z)) (h - w) ∂volume := by
      simpa using (lintegral_sub_left_eq_self
        (fun w : E ↦ B.indicator (fun z ↦ J (h - z)) w) h).symm
    rw [hind, hsub_mp]
    calc ∫⁻ w : E, B.indicator (fun z ↦ J (h - z)) (h - w) ∂volume
        ≤ ∫⁻ w : E, ENNReal.ofReal ((2 * ‖h‖) ^ γ) * ((‖w‖ₑ ^ γ)⁻¹ * J w) ∂volume := by
          refine lintegral_mono fun w ↦ ?_
          by_cases hwB : h - w ∈ B
          · rw [Set.indicator_of_mem hwB, sub_sub_cancel]
            have hw2 : ‖w‖ < 2 * ‖h‖ := by
              have h1 : ‖h - w‖ < ‖h‖ := by simpa [B] using hwB
              have h2 : ‖w‖ ≤ ‖h‖ + ‖h - w‖ := by
                simpa [sub_eq_add_neg, norm_neg] using norm_sub_le h (h - w)
              linarith
            exact hker_bound (by positivity) w hw2
          · rw [Set.indicator_of_notMem hwB]; exact bot_le
      _ = ENNReal.ofReal ((2 * ‖h‖) ^ γ) * gagliardoEnergy p s Set.univ u' := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            gagliardoEnergy_univ_eq_lintegral_increment hu'_m.aemeasurable]
  have havg : (volume : Measure E) B * J h ≤
      ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * ((2 * ‖h‖) ^ γ + ‖h‖ ^ γ)) *
        gagliardoEnergy p s Set.univ u' := by
    calc (volume : Measure E) B * J h
        = ∫⁻ _z in B, J h ∂volume := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in B, ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) * (J (h - z) + J z) ∂volume :=
          setLIntegral_mono' measurableSet_ball hstep_z
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            ((∫⁻ z in B, J (h - z) ∂volume) + ∫⁻ z in B, J z ∂volume) := by
          have hm_sub : Measurable (fun z : E ↦ J (h - z)) :=
            hJ_meas.comp (measurable_const.sub measurable_id)
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm_sub]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (p - 1)) *
            (ENNReal.ofReal ((2 * ‖h‖) ^ γ) * gagliardoEnergy p s Set.univ u' +
              ENNReal.ofReal (‖h‖ ^ γ) * gagliardoEnergy p s Set.univ u') := by
          gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * ((2 * ‖h‖) ^ γ + ‖h‖ ^ γ)) *
            gagliardoEnergy p s Set.univ u' := by
          rw [← add_mul, ← mul_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hvolB : (volume : Measure E) B =
      ENNReal.ofReal (‖h‖ ^ N *
        (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1))) := by
    rw [Measure.addHaar_ball volume (0 : E) hh_pos.le, ← ofReal_measureReal measure_ball_lt_top.ne,
      volume_real_unitBall, ENNReal.ofReal_mul (by positivity)]
  have hconst_id :
      ((2 : ℝ) ^ (p - 1) * ((2 * ‖h‖) ^ γ + ‖h‖ ^ γ)) /
        (‖h‖ ^ N * (Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1))) =
      fracTransConst N p s * ‖h‖ ^ (s * p) := by
    have hω_pos : 0 < Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1) := by
      have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hgam : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have h2γ : (2 * ‖h‖) ^ γ + ‖h‖ ^ γ = ((2 : ℝ) ^ γ + 1) * ‖h‖ ^ γ := by
      rw [Real.mul_rpow (by positivity) hh_pos.le]; ring
    have hhγ : ‖h‖ ^ γ = ‖h‖ ^ N * ‖h‖ ^ (s * p) := by
      dsimp only [γ]
      rw [mul_comm p s, Real.rpow_add hh_pos, Real.rpow_natCast]
    have hhN_ne : ‖h‖ ^ N ≠ 0 := pow_ne_zero N hh_pos.ne'
    rw [h2γ, hhγ, fracTransConst_apply]
    have hγ_eq : (N : ℝ) + s * p = γ := by dsimp only [γ]; ring
    rw [hγ_eq]
    field_simp [hω_pos.ne', hhN_ne]
  calc J h
      = ((volume : Measure E) B)⁻¹ * ((volume : Measure E) B * J h) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hB_pos.ne' hB_lt.ne, one_mul]
    _ ≤ ((volume : Measure E) B)⁻¹ *
          (ENNReal.ofReal ((2 : ℝ) ^ (p - 1) * ((2 * ‖h‖) ^ γ + ‖h‖ ^ γ)) *
            gagliardoEnergy p s Set.univ u') := mul_le_mul_right havg _
    _ = ENNReal.ofReal (fracTransConst N p s * ‖h‖ ^ (s * p)) *
          gagliardoEnergy p s Set.univ u' := by
          rw [← mul_assoc, hvolB, ← ENNReal.ofReal_inv_of_pos (by
              have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
              have hgam : 0 < Real.Gamma ((N : ℝ) / 2 + 1) :=
                Real.Gamma_pos_of_pos (by positivity)
              positivity),
            ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div, hconst_id]

/-- **Quantitative `L^p` translation bound (Bochner integral form).**
For `1 ≤ p`, `0 < s`, an a.e. measurable `u : E → ℝ` with finite whole-space Gagliardo energy,
and any `h : E`, the increment power `x ↦ |u(x + h) - u(x)| ^ p` is integrable and bounded by
`fracTransConst (finrank ℝ E) p s * ‖h‖ ^ (s * p) * (gagliardoSeminorm p s Set.univ u) ^ p`. -/
theorem integral_abs_add_sub_rpow_le_gagliardoSeminorm_rpow {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    {u : E → ℝ} (hu_m : AEMeasurable u volume) (hu_g : gagliardoEnergy p s Set.univ u ≠ ⊤)
    (h : E) :
    Integrable (fun x : E ↦ |u (x + h) - u x| ^ p) volume ∧
      ∫ x : E, |u (x + h) - u x| ^ p ∂volume ≤
        fracTransConst (Module.finrank ℝ E) p s * ‖h‖ ^ (s * p) *
          (gagliardoSeminorm p s Set.univ u) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hbd := lintegral_enorm_add_sub_rpow_le_gagliardoEnergy hp hs0 hu_m h
  have hrhs_lt : ENNReal.ofReal (fracTransConst (Module.finrank ℝ E) p s * ‖h‖ ^ (s * p)) *
      gagliardoEnergy p s Set.univ u < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_g.lt_top
  have hshift_m : AEMeasurable (fun x : E ↦ u (x + h)) volume :=
    hu_m.comp_quasiMeasurePreserving (measurePreserving_add_right volume h).quasiMeasurePreserving
  have hf_m : AEStronglyMeasurable (fun x : E ↦ |u (x + h) - u x| ^ p) volume :=
    ((hshift_m.sub hu_m).aestronglyMeasurable.norm.aemeasurable.pow_const
      p).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hlint_eq : (∫⁻ x : E, ‖|u (x + h) - u x| ^ p‖ₑ ∂volume) =
      ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
      Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hint : Integrable (fun x : E ↦ |u (x + h) - u x| ^ p) volume :=
    ⟨hf_m, by rw [hasFiniteIntegral_iff_eNorm, hlint_eq]; exact hbd.trans_lt hrhs_lt⟩
  refine ⟨hint, ?_⟩
  have hofReal : ENNReal.ofReal (∫ x : E, |u (x + h) - u x| ^ p ∂volume) =
      ∫⁻ x : E, ‖u (x + h) - u x‖ₑ ^ p ∂volume := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  have hsem : (gagliardoSeminorm p s Set.univ u) ^ p = (gagliardoEnergy p s Set.univ u).toReal := by
    rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne',
      Real.rpow_one]
  have hreal := ENNReal.toReal_mono hrhs_lt.ne (hofReal.trans_le hbd)
  have hnn : 0 ≤ fracTransConst (Module.finrank ℝ E) p s * ‖h‖ ^ (s * p) :=
    mul_nonneg (fracTransConst_pos _ p s).le (Real.rpow_nonneg (norm_nonneg h) _)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, ← hsem] at hreal

/-- **Quantitative `L^p` translation bound (`eLpNorm` form).** -/
theorem eLpNorm_add_sub_le_gagliardoSeminorm {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    {u : E → ℝ} (hu_m : AEMeasurable u volume) (hu_g : gagliardoEnergy p s Set.univ u ≠ ⊤)
    (h : E) :
    eLpNorm (fun x : E ↦ u (x + h) - u x) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) * ‖h‖ ^ s *
        gagliardoSeminorm p s Set.univ u) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hshift_m : AEMeasurable (fun x : E ↦ u (x + h)) volume :=
    hu_m.comp_quasiMeasurePreserving (measurePreserving_add_right volume h).quasiMeasurePreserving
  have hdiff_m : AEStronglyMeasurable (fun x : E ↦ u (x + h) - u x) volume :=
    (hshift_m.sub hu_m).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hdiff_m,
    ENNReal.toReal_ofReal hp_pos.le]
  have hbd := ENNReal.rpow_le_rpow
    (lintegral_enorm_add_sub_rpow_le_gagliardoEnergy hp hs0 hu_m h) (one_div_pos.mpr hp_pos).le
  refine hbd.trans_eq ?_
  have hc_nn : 0 ≤ fracTransConst (Module.finrank ℝ E) p s := (fracTransConst_pos _ p s).le
  have hsp_nn : 0 ≤ ‖h‖ ^ (s * p) := Real.rpow_nonneg (norm_nonneg h) _
  have h1p : 0 ≤ 1 / p := (one_div_pos.mpr hp_pos).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1p,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc_nn hsp_nn) h1p,
    ← ENNReal.ofReal_toReal hu_g,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1p,
    ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow hc_nn hsp_nn,
    ← Real.rpow_mul (norm_nonneg h),
    show s * p * (1 / p) = s by field_simp [hp_pos.ne'], gagliardoSeminorm_def]

/-- Real-valued `eLpNorm` form of the quantitative fractional `L^p` translation estimate. -/
theorem eLpNorm_add_sub_toReal_le_gagliardoSeminorm {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    {u : E → ℝ} (hu_m : AEMeasurable u volume) (hu_g : gagliardoEnergy p s Set.univ u ≠ ⊤)
    (h : E) :
    (eLpNorm (fun x : E ↦ u (x + h) - u x) (ENNReal.ofReal p) volume).toReal ≤
      fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) * ‖h‖ ^ s *
        gagliardoSeminorm p s Set.univ u := by
  have hbd := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNorm_add_sub_le_gagliardoSeminorm hp hs0 hu_m hu_g h)
  have hnn : 0 ≤ fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) * ‖h‖ ^ s *
      gagliardoSeminorm p s Set.univ u :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (fracTransConst_pos _ p s).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (gagliardoSeminorm_nonneg p s Set.univ u)
  rwa [ENNReal.toReal_ofReal hnn] at hbd

end AmbientSpace

/-- Explicit fractional Poincaré constant for `W_0^{s,p}(Ω)` on a bounded domain `Ω ⊆ E`,
obtained by evaluating the translation bound at shift length
`2 * (max 0 (sSup (norm '' Ω)) + 1) + 1`. -/
@[expose]
def fracPoincareConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p s : ℝ) (Ω : Set E) : ℝ :=
  fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) *
    (2 * (max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) + 1) + 1) ^ s

theorem fracPoincareConst_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    fracPoincareConst (E := E) = fun (p s : ℝ) (Ω : Set E) ↦
      fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) *
        (2 * (max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) + 1) + 1) ^ s :=
  rfl

@[simp, grind =]
theorem fracPoincareConst_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p s : ℝ) (Ω : Set E) :
    fracPoincareConst p s Ω =
      fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) *
        (2 * (max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) + 1) + 1) ^ s :=
  rfl

/-- Strict positivity of `MeasureTheory.fracPoincareConst`. -/
theorem fracPoincareConst_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p s : ℝ) (Ω : Set E) : 0 < fracPoincareConst p s Ω := by
  rw [fracPoincareConst_apply]
  have hc : 0 < fracTransConst (Module.finrank ℝ E) p s := fracTransConst_pos _ p s
  have hR : 0 < 2 * (max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) + 1) + 1 := by
    have h0 : 0 ≤ max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) := le_max_left 0 _
    linarith
  positivity

private lemma subset_ball_diamBound {E : Type*} [NormedAddCommGroup E] {Ω : Set E}
    (hb : Bornology.IsBounded Ω) :
    Ω ⊆ ball (0 : E) (max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) + 1) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
  have hbdd : BddAbove ((fun x : E ↦ ‖x‖) '' Ω) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩
  intro x hx
  have hx_le : ‖x‖ ≤ max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) :=
    (le_csSup hbdd ⟨x, hx, rfl⟩).trans (le_max_right 0 _)
  rw [mem_ball_zero_iff]
  linarith

section PoincareAmbient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Fractional Poincaré inequality on bounded domains (`eLpNorm` form).**
For any bounded set `Ω ⊆ E`, `1 ≤ p`, `0 < s`, and `u ∈ W_0^{s,p}(Ω)`, choosing a shift `h` of
length `2 * R + 1` (with `Ω ⊆ ball 0 R`, so `u(x + h) = 0` a.e. on `ball 0 R`) yields
`(eLpNorm u (ENNReal.ofReal p) volume).toReal ≤
  fracPoincareConst p s Ω * gagliardoSeminorm p s Set.univ u`. -/
theorem eLpNorm_toReal_le_gagliardoSeminorm_of_memWspZero {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    (eLpNorm u (ENNReal.ofReal p) volume).toReal ≤
      fracPoincareConst p s Ω * gagliardoSeminorm p s Set.univ u := by
  set R : ℝ := max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) + 1
  have hR1 : 1 ≤ R := by have := le_max_left 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)); linarith
  have hΩ_sub : Ω ⊆ ball (0 : E) R := subset_ball_diamBound hb
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set L : ℝ := 2 * R + 1
  have hL_pos : 0 < L := by linarith
  set h : E := (L / ‖v₀‖) • v₀
  have hh_norm : ‖h‖ = L := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hL_pos.le (norm_nonneg v₀)),
      div_mul_cancel₀ L (norm_pos_iff.mpr hv₀).ne']
  have hu_compl_ball : ∀ᵐ x ∂volume.restrict (ball (0 : E) R)ᶜ, u x = 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr hΩ_sub) hu.ae_eq_zero_compl
  have hu_outside : ∀ᵐ x ∂volume, x ∉ ball (0 : E) R → u x = 0 :=
    (ae_restrict_iff' measurableSet_ball.compl).mp hu_compl_ball
  have hu_shift : ∀ᵐ x ∂volume, x + h ∉ ball (0 : E) R → u (x + h) = 0 := by
    have hmp := (measurePreserving_add_right (volume : Measure E) h).quasiMeasurePreserving
    exact hmp.ae hu_outside
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hle_pt : ∀ᵐ x ∂volume, ‖u x‖ₑ ≤ ‖u (x + h) - u x‖ₑ := by
    filter_upwards [hu_outside, hu_shift] with x hx_out hx_sh
    by_cases hxB : x ∈ ball (0 : E) R
    · have hxh_notB : x + h ∉ ball (0 : E) R := by
        rw [mem_ball_zero_iff] at hxB ⊢
        have htri : ‖h‖ ≤ ‖x + h‖ + ‖x‖ := by
          simpa [add_comm x h, norm_neg] using norm_sub_le (x + h) x
        linarith [hh_norm]
      rw [hx_sh hxh_notB, zero_sub, eNorm_neg]
    · rw [hx_out hxB, eNorm_zero]; exact bot_le
  have hu_lp : MemLp u (ENNReal.ofReal p) volume := by simpa using hu.memWsp_univ.memLp
  have hle_eLp : eLpNorm u (ENNReal.ofReal p) volume ≤
      eLpNorm (fun x : E ↦ u (x + h) - u x) (ENNReal.ofReal p) volume :=
    eLpNorm_mono_eNorm_ae hu_lp.aestronglyMeasurable hle_pt
  have htrans := eLpNorm_add_sub_le_gagliardoSeminorm hp hs0
    hu_lp.aestronglyMeasurable.aemeasurable hu.memWsp_univ.gagliardoEnergy_ne_top h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_eLp.trans htrans)
  have hnn : 0 ≤ fracPoincareConst p s Ω * gagliardoSeminorm p s Set.univ u :=
    mul_nonneg (fracPoincareConst_pos p s Ω).le (gagliardoSeminorm_nonneg p s Set.univ u)
  rw [hh_norm, show fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) * L ^ s *
      gagliardoSeminorm p s Set.univ u =
      fracPoincareConst p s Ω * gagliardoSeminorm p s Set.univ u by
      rw [fracPoincareConst_apply, mul_assoc],
    ENNReal.toReal_ofReal hnn] at hreal
  exact hreal

/-- **Fractional Poincaré inequality on bounded domains (integral power form).** -/
theorem integral_abs_rpow_le_gagliardoSeminorm_rpow_of_memWspZero {Ω : Set E}
    (hb : Bornology.IsBounded Ω) {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) {u : E → ℝ}
    (hu : MemWspZero p s Ω u) :
    ∫ x in Ω, |u x| ^ p ∂volume ≤
      fracPoincareConst p s Ω ^ p * (gagliardoSeminorm p s Set.univ u) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hu_lp : MemLp u (ENNReal.ofReal p) volume := by simpa using hu.memWsp_univ.memLp
  have hint : Integrable (fun x : E ↦ |u x| ^ p) volume := by
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using
      hu_lp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hset_le : ∫ x in Ω, |u x| ^ p ∂volume ≤ ∫ x : E, |u x| ^ p ∂volume :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) p)
  have hnorm_p : ∫ x : E, |u x| ^ p ∂volume =
      ((eLpNorm u (ENNReal.ofReal p) volume).toReal) ^ p := by
    have heq : (∫⁻ x : E, ‖u x‖ₑ ^ p ∂volume) =
        ∫⁻ x : E, ENNReal.ofReal (|u x| ^ p) ∂volume :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
        hu_lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow,
      ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one, heq,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  refine hset_le.trans (hnorm_p.trans_le ?_)
  have hpoinc := eLpNorm_toReal_le_gagliardoSeminorm_of_memWspZero hb hp hs0 hu
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hpoinc hp_pos.le).trans_eq
    (Real.mul_rpow (fracPoincareConst_pos p s Ω).le (gagliardoSeminorm_nonneg p s Set.univ u))

/-- **Uniform fractional Poincaré constant on `p ∈ [1, 2]`.**
For any bounded domain `Ω ⊆ E` and `0 < s < 1`, there exists `C > 0` (depending only on `E`, `s`,
and `Ω`) bounding both `fracPoincareConst p s Ω` and `fracPoincareConst p s Ω ^ p` uniformly across
`p ∈ [1, 2]`, and hence giving `∫_Ω |u|^p ≤ C * [u]_{W^{s,p}(E)}^p` uniformly for all `p ∈ [1, 2]`
and `u ∈ W_0^{s,p}(Ω)`. -/
theorem exists_fracPoincareConst_le_on_Icc {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p ∈ Set.Icc (1 : ℝ) 2,
        fracPoincareConst p s Ω ≤ C ∧ fracPoincareConst p s Ω ^ p ≤ C) ∧
      (∀ p ∈ Set.Icc (1 : ℝ) 2, ∀ u : E → ℝ, MemWspZero p s Ω u →
        ∫ x in Ω, |u x| ^ p ∂volume ≤ C * (gagliardoSeminorm p s Set.univ u) ^ p) := by
  set N : ℕ := Module.finrank ℝ E
  set ω : ℝ := Real.sqrt Real.pi ^ N / Real.Gamma ((N : ℝ) / 2 + 1)
  have hω_pos : 0 < ω := by
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hgam : 0 < Real.Gamma ((N : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  set L : ℝ := 2 * (max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) + 1) + 1
  have hL_ge : 1 ≤ L := by
    have h0 : 0 ≤ max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) := le_max_left 0 _
    linarith
  set M_tr : ℝ := 2 * ((2 : ℝ) ^ ((N : ℝ) + 2) + 1) / ω
  have hM_tr_pos : 0 < M_tr := by positivity
  set C : ℝ := (M_tr + 1) * L ^ (2 : ℝ) + 1
  refine ⟨C, by positivity, fun p hp ↦ ?_, fun p hp u hu ↦ ?_⟩
  · rcases hp with ⟨hp1, hp2⟩
    have hp_pos : 0 < p := zero_lt_one.trans_le hp1
    have htr_le : fracTransConst N p s ≤ M_tr := by
      rw [fracTransConst_apply]
      refine div_le_div_of_nonneg_right ?_ hω_pos.le
      have h2p : (2 : ℝ) ^ (p - 1) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : p - 1 ≤ 1)
      have h2N : (2 : ℝ) ^ ((N : ℝ) + s * p) ≤ (2 : ℝ) ^ ((N : ℝ) + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith)
      exact mul_le_mul h2p (by linarith) (by positivity) (by positivity)
    have htr_rpow : fracTransConst N p s ^ (1 / p) ≤ M_tr + 1 := by
      rcases le_total (fracTransConst N p s) 1 with hle1 | hge1
      · have h1 : fracTransConst N p s ^ (1 / p) ≤ 1 :=
          Real.rpow_le_one (fracTransConst_pos N p s).le hle1 (one_div_pos.mpr hp_pos).le
        linarith
      · have h1 : fracTransConst N p s ^ (1 / p) ≤ fracTransConst N p s := by
          simpa using Real.rpow_le_rpow_of_exponent_le hge1
            (div_le_self zero_le_one hp1 : 1 / p ≤ 1)
        linarith
    have hLs_le : L ^ s ≤ L ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge (by linarith)
    have hLsp_le : L ^ (s * p) ≤ L ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge (by nlinarith)
    have hP_le : fracPoincareConst p s Ω ≤ C := by
      rw [fracPoincareConst_apply]
      have hprod : fracTransConst N p s ^ (1 / p) * L ^ s ≤ (M_tr + 1) * L ^ (2 : ℝ) :=
        mul_le_mul htr_rpow hLs_le (by positivity) (by positivity)
      linarith
    have hPp_le : fracPoincareConst p s Ω ^ p ≤ C := by
      rw [fracPoincareConst_apply,
        Real.mul_rpow (Real.rpow_nonneg (fracTransConst_pos N p s).le _)
          (Real.rpow_nonneg (zero_le_one.trans hL_ge) s),
        ← Real.rpow_mul (fracTransConst_pos N p s).le, one_div_mul_cancel hp_pos.ne',
        Real.rpow_one, ← Real.rpow_mul (zero_le_one.trans hL_ge)]
      have hprod : fracTransConst N p s * L ^ (s * p) ≤ (M_tr + 1) * L ^ (2 : ℝ) :=
        mul_le_mul (by linarith) hLsp_le (by positivity) (by positivity)
      linarith
    exact ⟨hP_le, hPp_le⟩
  · have hp1 : 1 ≤ p := hp.1
    have hp2 : p ≤ 2 := hp.2
    have htr_le : fracTransConst N p s ≤ M_tr := by
      rw [fracTransConst_apply]
      refine div_le_div_of_nonneg_right ?_ hω_pos.le
      have h2p : (2 : ℝ) ^ (p - 1) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : p - 1 ≤ 1)
      have h2N : (2 : ℝ) ^ ((N : ℝ) + s * p) ≤ (2 : ℝ) ^ ((N : ℝ) + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith)
      exact mul_le_mul h2p (by linarith) (by positivity) (by positivity)
    have hp_pos : 0 < p := zero_lt_one.trans_le hp1
    have hLsp_le : L ^ (s * p) ≤ L ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL_ge (by nlinarith)
    have hPp_le : fracPoincareConst p s Ω ^ p ≤ C := by
      rw [fracPoincareConst_apply,
        Real.mul_rpow (Real.rpow_nonneg (fracTransConst_pos N p s).le _)
          (Real.rpow_nonneg (zero_le_one.trans hL_ge) s),
        ← Real.rpow_mul (fracTransConst_pos N p s).le, one_div_mul_cancel hp_pos.ne',
        Real.rpow_one, ← Real.rpow_mul (zero_le_one.trans hL_ge)]
      have hprod : fracTransConst N p s * L ^ (s * p) ≤ (M_tr + 1) * L ^ (2 : ℝ) :=
        mul_le_mul (by linarith) hLsp_le (by positivity) (by positivity)
      linarith
    refine (integral_abs_rpow_le_gagliardoSeminorm_rpow_of_memWspZero hb hp1 hs0 hu).trans ?_
    exact mul_le_mul_of_nonneg_right hPp_le
      (Real.rpow_nonneg (gagliardoSeminorm_nonneg p s Set.univ u) p)

end PoincareAmbient

end TranslationAndPoincare

/-! ### 2. Fractional Rellich–Kondrachov `L^p` Compactness on Bounded Domains -/

section RellichKondrachov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Relative `L^p` compactness of seminorm-bounded subsets of `W_0^{s,p}(Ω)`** (`1 ≤ p < ∞`,
`0 < s`). Any set of `L^p` classes represented by `u ∈ W_0^{s,p}(Ω)` on a bounded domain `Ω`
with `gagliardoSeminorm p s Set.univ u ≤ M` has compact closure in `Lp ℝ (ENNReal.ofReal p) volume`.
-/
theorem isCompact_closure_lp_of_memWspZero_le {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (M : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    IsCompact (closure
      {f : Lp ℝ (ENNReal.ofReal p) (volume : Measure E) |
        ∃ u : E → ℝ, MemWspZero p s Ω u ∧ gagliardoSeminorm p s Set.univ u ≤ M ∧
          ∃ hu : MemLp u (ENNReal.ofReal p) volume, hu.toLp u = f}) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set M_lp : ℝ := fracPoincareConst p s Ω * max M 0
  have hM_lp_nn : 0 ≤ M_lp := mul_nonneg (fracPoincareConst_pos p s Ω).le (le_max_right M 0)
  set S : Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure E)) :=
    {f | ∃ u : E → ℝ, MemWspZero p s Ω u ∧ gagliardoSeminorm p s Set.univ u ≤ M ∧
      ∃ hu : MemLp u (ENNReal.ofReal p) volume, hu.toLp u = f}
  set R : ℝ := max 0 (sSup ((fun x : E ↦ ‖x‖) '' Ω)) + 1
  have hΩ_sub : Ω ⊆ ball (0 : E) R := subset_ball_diamBound hb
  refine isCompact_closure_of_comp_add_sub_of_isBounded_of_ae_eq_zero_compl
    ENNReal.ofReal_ne_top (isBounded_ball : Bornology.IsBounded (ball (0 : E) R))
    ?_ (M := ENNReal.ofReal M_lp) ENNReal.ofReal_ne_top ?_ ?_
  · rintro f ⟨u, hu, _, hu_lp, rfl⟩
    have hae := hu_lp.coeFn_toLp
    have hcomp_ball : ∀ᵐ x ∂volume.restrict (ball (0 : E) R)ᶜ, u x = 0 :=
      ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr hΩ_sub) hu.ae_eq_zero_compl
    have hcomp : ∀ᵐ x ∂volume, x ∉ ball (0 : E) R → u x = 0 :=
      (ae_restrict_iff' measurableSet_ball.compl).mp hcomp_ball
    filter_upwards [hae, hcomp] with x hfx hx hnotB
    rw [hfx, hx hnotB]
  · rintro f ⟨u, hu, hu_M, hu_lp, rfl⟩
    rw [eLpNorm_congr_ae hu_lp.coeFn_toLp]
    have hpoinc := eLpNorm_toReal_le_gagliardoSeminorm_of_memWspZero hb hp hs0 hu
    have hbd : (eLpNorm u (ENNReal.ofReal p) volume).toReal ≤ M_lp :=
      hpoinc.trans (mul_le_mul_of_nonneg_left (hu_M.trans (le_max_left M 0))
        (fracPoincareConst_pos p s Ω).le)
    rw [← ENNReal.ofReal_toReal hu_lp.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hbd
  · intro ε hε
    have hC_pos : 0 < fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) :=
      Real.rpow_pos_of_pos (fracTransConst_pos _ p s) _
    set A : ℝ := fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) * max M 0 + 1
    have hA_pos : 0 < A := by
      have : 0 ≤ fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) * max M 0 :=
        mul_nonneg hC_pos.le (le_max_right M 0)
      linarith
    obtain ⟨ε₀, hε₀_nn, hε₀_pos, hε₀_le⟩ := ENNReal.lt_iff_exists_real_btwn.mp
      (lt_min hε (zero_lt_one' ℝ≥0∞))
    have hε₀_real : 0 < ε₀ := by
      by_contra hle
      push Not at hle
      have h0 : ENNReal.ofReal ε₀ = 0 := ENNReal.ofReal_of_nonpos hle
      rw [h0] at hε₀_pos
      exact lt_irrefl 0 hε₀_pos
    set δ : ℝ := (ε₀ / A) ^ (1 / s)
    refine ⟨δ, Real.rpow_pos_of_pos (div_pos hε₀_real hA_pos) _, fun f hf h hh_lt ↦ ?_⟩
    rcases hf with ⟨u, hu, hu_M, hu_lp, rfl⟩
    have hae_eq := hu_lp.coeFn_toLp
    have hshift_eq : (fun x : E ↦ (hu_lp.toLp u) (x + h)) =ᵐ[volume] fun x : E ↦ u (x + h) :=
      (measurePreserving_add_right (volume : Measure E) h).quasiMeasurePreserving.ae_eq_comp hae_eq
    rw [eLpNorm_congr_ae (show (fun x : E ↦ (hu_lp.toLp u) (x + h) - (hu_lp.toLp u) x) =ᵐ[volume]
      fun x : E ↦ u (x + h) - u x from hshift_eq.sub hae_eq)]
    have htrans := eLpNorm_add_sub_le_gagliardoSeminorm hp hs0
      hu_lp.aestronglyMeasurable.aemeasurable hu.memWsp_univ.gagliardoEnergy_ne_top h
    have hh_rpow : ‖h‖ ^ s ≤ ε₀ / A := by
      calc ‖h‖ ^ s ≤ δ ^ s := Real.rpow_le_rpow (norm_nonneg h) hh_lt.le hs0.le
        _ = ε₀ / A := by
            dsimp only [δ]
            rw [← Real.rpow_mul (div_pos hε₀_real hA_pos).le,
              one_div_mul_cancel hs0.ne', Real.rpow_one]
    have hprod : fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) * ‖h‖ ^ s *
        gagliardoSeminorm p s Set.univ u ≤ ε₀ := by
      have h1 : fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) *
          gagliardoSeminorm p s Set.univ u ≤ A := by
        have hM_le : gagliardoSeminorm p s Set.univ u ≤ max M 0 := hu_M.trans (le_max_left M 0)
        linarith [mul_le_mul_of_nonneg_left hM_le hC_pos.le]
      calc fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) * ‖h‖ ^ s *
            gagliardoSeminorm p s Set.univ u
          = (fracTransConst (Module.finrank ℝ E) p s ^ (1 / p) *
              gagliardoSeminorm p s Set.univ u) * ‖h‖ ^ s := by ring
        _ ≤ A * (ε₀ / A) := mul_le_mul h1 hh_rpow (Real.rpow_nonneg (norm_nonneg h) s) hA_pos.le
        _ = ε₀ := mul_div_cancel₀ ε₀ hA_pos.ne'
    exact htrans.trans ((ENNReal.ofReal_le_ofReal hprod).trans (hε₀_le.le.trans (min_le_left _ _)))

/-- **Sequential Fractional Rellich–Kondrachov Compactness Theorem.**
Let `Ω ⊆ E` be bounded, `1 ≤ p`, `0 < s < 1`, and let `u : ℕ → E → ℝ` be a sequence in
`W_0^{s,p}(Ω)` satisfying `gagliardoSeminorm p s Set.univ (u n) ≤ M`. Then there exist
`u₀ : E → ℝ` with `MemLp u₀ (ENNReal.ofReal p) volume` and `u₀ = 0` a.e. on `Ωᶜ`, together with
a strictly increasing extraction `φ : ℕ → ℕ`, such that
`eLpNorm (u (φ k) - u₀) (ENNReal.ofReal p) volume → 0` and
`∀ᵐ x ∂volume, u (φ k) x → u₀ x` as `k → ∞`. -/
theorem exists_subseq_tendsto_lp_and_ae_of_memWspZero {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) {M : ℝ} {u : ℕ → E → ℝ}
    (hu : ∀ n : ℕ, MemWspZero p s Ω (u n))
    (hu_bd : ∀ n : ℕ, gagliardoSeminorm p s Set.univ (u n) ≤ M) :
    ∃ (u₀ : E → ℝ) (φ : ℕ → ℕ),
      MemLp u₀ (ENNReal.ofReal p) volume ∧
      (∀ᵐ x ∂volume.restrict Ωᶜ, u₀ x = 0) ∧
      StrictMono φ ∧
      Tendsto (fun k : ℕ ↦ eLpNorm (u (φ k) - u₀) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
      ∀ᵐ x ∂volume, Tendsto (fun k : ℕ ↦ u (φ k) x) atTop (𝓝 (u₀ x)) := by
  have _ := hs1
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  let _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hcomp := isCompact_closure_lp_of_memWspZero_le (E := E) hb hp hs0 M
  let S : Set (Lp ℝ (ENNReal.ofReal p) (volume : Measure E)) :=
    {f | ∃ v : E → ℝ, MemWspZero p s Ω v ∧ gagliardoSeminorm p s Set.univ v ≤ M ∧
      ∃ hv : MemLp v (ENNReal.ofReal p) volume, hv.toLp v = f}
  have hu_lp : ∀ n : ℕ, MemLp (u n) (ENNReal.ofReal p) volume :=
    fun n ↦ by simpa using (hu n).memWsp_univ.memLp
  let seq : ℕ → Lp ℝ (ENNReal.ofReal p) (volume : Measure E) :=
    fun n ↦ (hu_lp n).toLp (u n)
  have hseq_mem : ∀ n : ℕ, seq n ∈ closure S :=
    fun n ↦ subset_closure ⟨u n, hu n, hu_bd n, hu_lp n, rfl⟩
  obtain ⟨f₀, _, ψ, hψ_mono, hψ_lim⟩ := hcomp.tendsto_subseq hseq_mem
  have htend_eLp_ψ :
      Tendsto (fun k : ℕ ↦ eLpNorm (fun x : E ↦ u (ψ k) x - f₀ x) (ENNReal.ofReal p) volume)
        atTop (𝓝 0) := by
    have hnorm_lim :
        Tendsto (fun k : ℕ ↦ ENNReal.ofReal ‖seq (ψ k) - f₀‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ ‖seq (ψ k) - f₀‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim
      have h0' := (ENNReal.continuous_ofReal.tendsto 0).comp h0
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h0'
    have heq_norm : ∀ k : ℕ,
        eLpNorm (fun x : E ↦ u (ψ k) x - f₀ x) (ENNReal.ofReal p) volume =
          ENNReal.ofReal ‖seq (ψ k) - f₀‖ := fun k ↦ by
      have hae1 := (hu_lp (ψ k)).coeFn_toLp
      have hae_sub : (fun x : E ↦ u (ψ k) x - f₀ x) =ᵐ[volume]
          fun x : E ↦ (seq (ψ k) - f₀) x := by
        filter_upwards [hae1, Lp.coeFn_sub (seq (ψ k)) f₀] with x hx hsub
        rw [hsub]; simp only [Pi.sub_apply, seq, hx]
      rw [eLpNorm_congr_ae hae_sub, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    simp_rw [heq_norm]
    exact hnorm_lim
  have hpow_lim :
      Tendsto (fun k : ℕ ↦ ∫⁻ x : E, ‖u (ψ k) x - f₀ x‖ₑ ^ p ∂volume) atTop (𝓝 0) := by
    have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x : E ↦ u (ψ k) x - f₀ x) volume :=
      fun k ↦ (hu_lp (ψ k)).aestronglyMeasurable.sub (Lp.aestronglyMeasurable f₀)
    have h_eq : ∀ k : ℕ,
        ∫⁻ x : E, ‖u (ψ k) x - f₀ x‖ₑ ^ p ∂volume =
          (eLpNorm (fun x : E ↦ u (ψ k) x - f₀ x) (ENNReal.ofReal p) volume) ^ p := fun k ↦ by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top (hmeas k),
        ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    simp_rw [h_eq]
    have hcont : Continuous fun t : ℝ≥0∞ ↦ t ^ p := ENNReal.continuous_rpow_const (y := p)
    have h0' := (hcont.tendsto 0).comp htend_eLp_ψ
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using h0'
  have hF_meas : ∀ k : ℕ, AEMeasurable (fun x : E ↦ ‖u (ψ k) x - f₀ x‖ₑ ^ p) volume :=
    fun k ↦ ((hu_lp (ψ k)).aestronglyMeasurable.sub
      (Lp.aestronglyMeasurable f₀)).aemeasurable.eNorm.pow_const p
  obtain ⟨χ, hχ_mono, hae_zero⟩ :=
    exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral hF_meas hpow_lim
  have hae_lim : ∀ᵐ x ∂volume,
      Tendsto (fun k : ℕ ↦ u (ψ (χ k)) x) atTop (𝓝 (f₀ x)) := by
    filter_upwards [hae_zero] with x hx
    have hnorm : Tendsto (fun k : ℕ ↦ ‖u (ψ (χ k)) x - f₀ x‖ₑ) atTop (𝓝 0) := by
      have h_eq : ∀ k : ℕ, ‖u (ψ (χ k)) x - f₀ x‖ₑ =
          (‖u (ψ (χ k)) x - f₀ x‖ₑ ^ p) ^ (1 / p) := fun k ↦ by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      have hcont := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp hx
      rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] at hcont
      exact hcont.congr fun k ↦ (h_eq k).symm
    rw [tendsto_iff_edist_tendsto_0]
    exact hnorm.congr fun k ↦ (eDist_eq_eNorm_sub _ _).symm
  have hcompl_ae : ∀ᵐ x ∂volume.restrict Ωᶜ, f₀ x = 0 := by
    have hae_all : ∀ᵐ x ∂volume.restrict Ωᶜ, ∀ k : ℕ, u (ψ (χ k)) x = 0 :=
      ae_all_iff.mpr fun k ↦ (hu (ψ (χ k))).ae_eq_zero_compl
    have hae_lim_restr : ∀ᵐ x ∂volume.restrict Ωᶜ,
        Tendsto (fun k : ℕ ↦ u (ψ (χ k)) x) atTop (𝓝 (f₀ x)) :=
      ae_restrict_of_ae hae_lim
    filter_upwards [hae_all, hae_lim_restr] with x hx0 hxlim
    exact tendsto_nhds_unique hxlim (tendsto_const_nhds.congr fun k ↦ (hx0 k).symm)
  refine ⟨f₀, ψ ∘ χ, Lp.memLp f₀, hcompl_ae, hψ_mono.comp hχ_mono,
    htend_eLp_ψ.comp hχ_mono.tendsto_atTop, hae_lim⟩

end RellichKondrachov

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Distributions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private lemma memWspZero_bump_ball_one {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    let bump : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
    MemWspZero p s (ball (0 : E) 1) bump ∧ 0 < gagliardoSeminorm p s Set.univ bump ∧
      0 < eLpNorm (bump : E → ℝ) (ENNReal.ofReal p) volume := by
  let B : Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  let bump : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓(B, ℝ) := ⟨bump, bump.contDiff, bump.hasCompactSupport, by
    rw [bump.tsupport_eq]; exact closedBall_subset_ball (by norm_num)⟩
  have hFact_p : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  let w : W1p0 (volume : Measure E) B (ENNReal.ofReal p) :=
    ⟨W1p.ofTestFunctionₗ volume B (ENNReal.ofReal p) φ,
      W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  have hw_mem := W1p0.memWspZero_indicator ENNReal.ofReal_ne_top hs0 hs1 w
  rw [ENNReal.toReal_ofReal (zero_lt_one.trans_le hp).le] at hw_mem
  have hae_bump : (ball (0 : E) 1).indicator
      (W1p.value (w : W1p (volume : Measure E) B (ENNReal.ofReal p))) =ᵐ[volume] bump :=
    ((ae_eq_restrict_iff_indicator_ae_eq isOpen_ball.measurableSet).mp
      (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B) (p := ENNReal.ofReal p)
        φ)).trans (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ ball (0 : E) 1
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx]
        exact (image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (φ.tsupport_subset hxt)).symm)
  have hbump_mem : MemWspZero p s (ball (0 : E) 1) bump := by
    rw [memWspZero_iff]
    have hae_B : ((B : Set E).indicator
        (W1p.value (w : W1p (volume : Measure E) B (ENNReal.ofReal p)))) =ᵐ[volume] bump :=
      hae_bump
    refine ⟨hw_mem.memWsp_univ.congr_ae (by simpa only [Measure.restrict_univ] using hae_B), ?_⟩
    filter_upwards [hw_mem.ae_eq_zero_compl, ae_restrict_of_ae hae_bump] with x hx1 hx2
    exact hx2.symm.trans hx1
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hu_lp : MemLp (bump : E → ℝ) (ENNReal.ofReal p) volume :=
    by simpa using hbump_mem.memWsp_univ.memLp
  have hpos_int : 0 < ∫ x in ball (0 : E) 1, |bump x| ^ p ∂volume := by
    have hint : IntegrableOn (fun x : E ↦ |bump x| ^ p) (ball (0 : E) 1) volume := by
      have hi := hu_lp.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp_pos.le] at hi
      exact (hi.congr (Filter.Eventually.of_forall fun _ ↦ rfl)).integrableOn
    have hsub : ball (0 : E) (1 / 4) ⊆ ball (0 : E) 1 := ball_subset_ball (by norm_num)
    have hvol : (volume : Measure E).real (ball (0 : E) (1 / 4)) ≤
        ∫ x in ball (0 : E) (1 / 4), |bump x| ^ p ∂volume := by
      rw [← show ∫ _ in ball (0 : E) (1 / 4), (1 : ℝ) ∂volume =
        (volume : Measure E).real (ball (0 : E) (1 / 4)) by simp]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint.mono_set hsub) isOpen_ball.measurableSet fun x hx ↦ ?_
      rw [bump.one_of_mem_closedBall (ball_subset_closedBall hx), abs_one, Real.one_rpow]
    have hmono : ∫ x in ball (0 : E) (1 / 4), |bump x| ^ p ∂volume ≤
        ∫ x in ball (0 : E) 1, |bump x| ^ p ∂volume :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall fun _ ↦
        Real.rpow_nonneg (abs_nonneg _) p) hsub.eventuallySubset
    have hvol_pos : 0 < (volume : Measure E).real (ball (0 : E) (1 / 4)) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) (by norm_num)).ne'
        measure_ball_lt_top.ne
    linarith
  have hpoinc := integral_abs_rpow_le_gagliardoSeminorm_rpow_of_memWspZero
    (isBounded_ball (x := (0 : E)) (r := 1)) hp hs0 hbump_mem
  have hsem_pos : 0 < gagliardoSeminorm p s Set.univ bump := by
    by_contra hle
    push Not at hle
    have h0 : gagliardoSeminorm p s Set.univ bump = 0 :=
      le_antisymm hle (gagliardoSeminorm_nonneg p s Set.univ bump)
    rw [h0, Real.zero_rpow hp_pos.ne', mul_zero] at hpoinc
    linarith
  have heLp_pos : 0 < eLpNorm (bump : E → ℝ) (ENNReal.ofReal p) volume := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hae0 : (bump : E → ℝ) =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hp0).mp h0
    have hint0 : ∫ x in ball (0 : E) 1, |bump x| ^ p ∂volume = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae (s := ball (0 : E) 1) hae0] with x hx
      rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hp_pos.ne']
    linarith
  exact ⟨hbump_mem, hsem_pos, heLp_pos⟩

/-- **Non-vacuity witness:** for any `1 ≤ p` and `0 < s < 1`, the unit ball `ball (0 : E) 1` admits
a nontrivial nonnegative function `u ∈ W_0^{s,p}(ball 0 1)` with strictly positive
`gagliardoSeminorm p s Set.univ u`. -/
theorem exists_pos_memWspZero_ball_one {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ u : E → ℝ, (∀ x : E, 0 ≤ u x) ∧ (∃ x ∈ ball (0 : E) 1, 0 < u x) ∧
      MemWspZero p s (ball (0 : E) 1) u ∧ 0 < gagliardoSeminorm p s Set.univ u := by
  let bump : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb := memWspZero_bump_ball_one (E := E) hp hs0 hs1
  exact ⟨bump, fun _ ↦ bump.nonneg, ⟨0, mem_ball_self zero_lt_one, by
    rw [bump.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]; norm_num⟩,
    hb.1, hb.2.1⟩

omit [Nontrivial E] in
/-- **Sharpness witness 1:** without the exterior-vanishing condition `MemWspZero`, the
fractional Poincaré inequality fails on `W^{s,p}(ball 0 1)` (constant functions have zero Gagliardo
seminorm on `ball 0 1` while having strictly positive `L^p(ball 0 1)` integral). -/
theorem not_exists_poincare_const_memWsp_ball_one {p s : ℝ} (hp : 0 < p) :
    ¬ ∃ C : ℝ, ∀ u : E → ℝ, MemWsp p s (ball (0 : E) 1) u →
      ∫ x in ball (0 : E) 1, |u x| ^ p ∂volume ≤
        C * (gagliardoSeminorm p s (ball (0 : E) 1) u) ^ p := by
  rintro ⟨C, hC⟩
  have hmem := memWsp_const_of_measure_lt_top (E := E) hp s
    (measure_ball_lt_top : (volume : Measure E) (ball (0 : E) 1) < ⊤) (1 : ℝ)
  have hle := hC (fun _ ↦ 1) hmem
  rw [gagliardoSeminorm_const hp, Real.zero_rpow hp.ne', mul_zero] at hle
  have hvol : ∫ x in ball (0 : E) 1, |(1 : ℝ)| ^ p ∂volume =
      (volume : Measure E).real (ball (0 : E) 1) := by simp
  have hpos : 0 < (volume : Measure E).real (ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  linarith

/-- **Sharpness witness 2:** on `Set.univ`, boundedness in `W^{s,p}(E)` alone does not imply
relative `L^p(E)` compactness: spatial translates `x ↦ u₀ (x - n • v)` (`v ≠ 0`) have constant
`W^{s,p}` norm and stay mutually separated in `L^p(E)`, hence admit no `L^p(E)`-convergent
subsequence. -/
theorem exists_memWsp_univ_seq_no_lp_convergent_subseq {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s)
    (hs1 : s < 1) :
    ∃ u : ℕ → E → ℝ, (∀ n : ℕ, MemWsp p s Set.univ (u n)) ∧
      (∃ M : ℝ, ∀ n : ℕ, gagliardoSeminorm p s Set.univ (u n) ≤ M) ∧
      (¬ ∃ (u₀ : E → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun k : ℕ ↦ eLpNorm (u (φ k) - u₀) (ENNReal.ofReal p) volume) atTop (𝓝 0)) := by
  let bump : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb := memWspZero_bump_ball_one (E := E) hp hs0 hs1
  let u₀ : E → ℝ := bump
  have hu₀_wsp0 : MemWspZero p s (ball (0 : E) 1) u₀ := hb.1
  have hu₀_eLp_pos : 0 < eLpNorm u₀ (ENNReal.ofReal p) volume := hb.2.2
  have hu₀_supp : ∀ x : E, x ∉ ball (0 : E) 1 → u₀ x = 0 := fun x hx ↦ by
    have hx_not : x ∉ tsupport (bump : E → ℝ) := fun hxt ↦ by
      rw [bump.tsupport_eq] at hxt
      exact hx (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) hxt)
    exact image_eq_zero_of_notMem_tsupport hx_not
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set dir : E := (3 / ‖v‖) • v
  have hdir_norm : ‖dir‖ = 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ 3 hv_pos.ne']
  let u : ℕ → E → ℝ := fun n x ↦ u₀ (x - (n : ℝ) • dir)
  have hu₀_lp : MemLp u₀ (ENNReal.ofReal p) volume := by simpa using hu₀_wsp0.memWsp_univ.memLp
  have hg_eq : ∀ n : ℕ, gagliardoEnergy p s Set.univ (u n) = gagliardoEnergy p s Set.univ u₀ :=
    fun n ↦ by
      rw [gagliardoEnergy_def, gagliardoEnergy_def, Measure.restrict_univ]
      have h1 : ∀ x : E,
          ∫⁻ y : E, ‖u₀ (x - (n : ℝ) • dir) - u₀ (y - (n : ℝ) • dir)‖ₑ ^ p /
            ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume =
          ∫⁻ y' : E, ‖u₀ (x - (n : ℝ) • dir) - u₀ y'‖ₑ ^ p /
            ‖(x - (n : ℝ) • dir) - y'‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume := fun x ↦ by
        rw [← lintegral_sub_right_eq_self (μ := (volume : Measure E))
          (fun y' : E ↦ ‖u₀ (x - (n : ℝ) • dir) - u₀ y'‖ₑ ^ p /
            ‖(x - (n : ℝ) • dir) - y'‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s)) ((n : ℝ) • dir)]
        refine lintegral_congr fun y ↦ ?_
        congr 2; congr 1; abel
      simp_rw [u, h1]
      exact lintegral_sub_right_eq_self
        (fun x' : E ↦ ∫⁻ y' : E, ‖u₀ x' - u₀ y'‖ₑ ^ p /
          ‖x' - y'‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) ∂volume) ((n : ℝ) • dir)
  have hu_mem : ∀ n : ℕ, MemWsp p s Set.univ (u n) := fun n ↦
    (memWsp_iff _ _ _ _).mpr ⟨by
      have hmp := hu₀_lp.comp_measurePreserving (measurePreserving_sub_right volume ((n : ℝ) • dir))
      rw [Measure.restrict_univ]
      exact hmp,
      by rw [hg_eq n]; exact hu₀_wsp0.memWsp_univ.gagliardoEnergy_ne_top⟩
  refine ⟨u, hu_mem, ⟨gagliardoSeminorm p s Set.univ u₀, fun n ↦ by
    rw [gagliardoSeminorm_def, gagliardoSeminorm_def, hg_eq n]⟩, ?_⟩
  rintro ⟨w₀, φ, hφ_mono, hlim⟩
  have hsep : ∀ j k : ℕ, j < k →
      eLpNorm u₀ (ENNReal.ofReal p) volume ≤
        eLpNorm (u (φ j) - u (φ k)) (ENNReal.ofReal p) volume := by
    intro j k hjk
    have hdisj : ∀ x : E, x - (φ j : ℝ) • dir ∈ ball (0 : E) 1 →
        x - (φ k : ℝ) • dir ∉ ball (0 : E) 1 := by
      intro x hxj hxk
      rw [mem_ball_zero_iff] at hxj hxk
      have hdiff_sub : ((φ k : ℝ) - (φ j : ℝ)) • dir =
          (x - (φ j : ℝ) • dir) - (x - (φ k : ℝ) • dir) := by
        rw [sub_smul]; abel
      have hge3 : 3 ≤ ‖((φ k : ℝ) - (φ j : ℝ)) • dir‖ := by
        have hk_gt : (1 : ℝ) ≤ (φ k : ℝ) - (φ j : ℝ) := by
          have : φ j + 1 ≤ φ k := hφ_mono hjk
          have : (φ j : ℝ) + 1 ≤ (φ k : ℝ) := by exact_mod_cast this
          linarith
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hdir_norm]
        nlinarith
      have htri : ‖((φ k : ℝ) - (φ j : ℝ)) • dir‖ ≤
          ‖x - (φ j : ℝ) • dir‖ + ‖x - (φ k : ℝ) • dir‖ := by
        rw [hdiff_sub]; exact norm_sub_le _ _
      linarith
    have hmp := measurePreserving_sub_right (volume : Measure E) ((φ j : ℝ) • dir)
    have heq_u0 : eLpNorm u₀ (ENNReal.ofReal p) volume =
        eLpNorm (fun x : E ↦ u₀ (x - (φ j : ℝ) • dir)) (ENNReal.ofReal p) volume :=
      (eLpNorm_comp_measurePreserving hu₀_lp.aestronglyMeasurable hmp).symm
    rw [heq_u0]
    refine eLpNorm_mono_eNorm_ae
      ((hu₀_lp.comp_measurePreserving hmp).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxj : x - (φ j : ℝ) • dir ∈ ball (0 : E) 1
    · have h0 : u₀ (x - (φ k : ℝ) • dir) = 0 := hu₀_supp _ (hdisj x hxj)
      simp only [Pi.sub_apply, u, h0, sub_zero, le_rfl]
    · have h0 : u₀ (x - (φ j : ℝ) • dir) = 0 := hu₀_supp _ hxj
      simp [u, h0]
  have h1p : ENNReal.ofReal 1 ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.ofReal_one] at h1p
  have htri_eLp : ∀ j k : ℕ,
      eLpNorm (u (φ j) - u (φ k)) (ENNReal.ofReal p) volume ≤
        eLpNorm (u (φ j) - w₀) (ENNReal.ofReal p) volume +
        eLpNorm (u (φ k) - w₀) (ENNReal.ofReal p) volume := fun j k ↦ by
    have hsplit : u (φ j) - u (φ k) = (u (φ j) - w₀) - (u (φ k) - w₀) := by ext x; simp
    rw [hsplit]
    exact eLpNorm_sub_le h1p
  have hhalf_pos : 0 < eLpNorm u₀ (ENNReal.ofReal p) volume / 2 :=
    ENNReal.half_pos hu₀_eLp_pos.ne'
  have hN : ∀ᶠ k in atTop,
      eLpNorm (u (φ k) - w₀) (ENNReal.ofReal p) volume <
        eLpNorm u₀ (ENNReal.ofReal p) volume / 2 :=
    (Filter.Tendsto.eventually_lt hlim tendsto_const_nhds hhalf_pos)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hN
  have hle_sep := hsep K (K + 1) (Nat.lt_succ_self K)
  have hle_tri := htri_eLp K (K + 1)
  have hsum_lt :
      eLpNorm (u (φ K) - w₀) (ENNReal.ofReal p) volume +
        eLpNorm (u (φ (K + 1)) - w₀) (ENNReal.ofReal p) volume <
      eLpNorm u₀ (ENNReal.ofReal p) volume / 2 +
        eLpNorm u₀ (ENNReal.ofReal p) volume / 2 :=
    ENNReal.add_lt_add (hK K le_rfl) (hK (K + 1) (Nat.le_succ K))
  rw [ENNReal.add_halves] at hsum_lt
  exact (hle_sep.trans hle_tri).not_gt hsum_lt

end Witnesses

end MeasureTheory

