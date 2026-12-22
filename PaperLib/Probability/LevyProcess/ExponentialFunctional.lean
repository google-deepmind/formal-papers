/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.LevyMaximal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.LevyProcess.TwoSidedExit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.StrongLaw

/-!
# Exponential Functionals of Lévy Processes: Markov Shift, Positivity, and Negative Moments

Develops the exponential functional $I_\xi = \int_0^\infty e^{-\xi_t}\,\mathrm{d}t$ and its
shifted tail $J_\xi(T) = \int_T^\infty e^{-\xi_t}\,\mathrm{d}t$ for a real càdlàg Lévy process
$\xi$, establishing measurability, Markov shift independence and stationarity, almost-sure
finiteness and strict positivity under positive drift, and integrability of negative moments under
standard Lean axioms.

## References

* Martin Minchev, *On a moment determinacy conjecture of Bertoin and Yor*, arXiv:2607.00132
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal NNRat ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Definition, Markov Shift, and Measurability -/

section DefinitionsAndMarkov

variable {Ω : Type*}

/-- The exponential functional $I_\xi(\omega) = \int_0^\infty e^{-\xi_t(\omega)}\,\mathrm{d}t$. -/
def expFunctional (ξ : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ξ t ω)

/-- Unapplied defining identity for `expFunctional`. -/
theorem expFunctional_def (ξ : ℝ → Ω → ℝ) :
    expFunctional ξ = fun ω ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ξ t ω) := (rfl)

/-- Pointwise evaluation formula for `expFunctional`. -/
@[simp, grind =]
theorem expFunctional_apply (ξ : ℝ → Ω → ℝ) (ω : Ω) :
    expFunctional ξ ω = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ξ t ω) := (rfl)

/-- The exponential functional is everywhere nonnegative. -/
theorem expFunctional_nonneg (ξ : ℝ → Ω → ℝ) (ω : Ω) : 0 ≤ expFunctional ξ ω := by
  rw [expFunctional_apply]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- The tail exponential functional
$J_\xi(T, \omega) = \int_T^\infty e^{-\xi_t(\omega)}\,\mathrm{d}t$. -/
def expFunctionalTail (ξ : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ :=
  ∫ t in Set.Ioi T, Real.exp (-ξ t ω)

/-- Unapplied defining identity for `expFunctionalTail`. -/
theorem expFunctionalTail_def (ξ : ℝ → Ω → ℝ) (T : ℝ) :
    expFunctionalTail ξ T = fun ω ↦ ∫ t in Set.Ioi T, Real.exp (-ξ t ω) := (rfl)

/-- Pointwise evaluation formula for `expFunctionalTail`. -/
@[simp, grind =]
theorem expFunctionalTail_apply (ξ : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    expFunctionalTail ξ T ω = ∫ t in Set.Ioi T, Real.exp (-ξ t ω) := (rfl)

/-- The tail exponential functional is everywhere nonnegative. -/
theorem expFunctionalTail_nonneg (ξ : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    0 ≤ expFunctionalTail ξ T ω := by
  rw [expFunctionalTail_apply]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Splitting `expFunctional ξ ω` at `T ≥ 0` into a finite interval integral and tail. -/
theorem expFunctional_eq_intervalIntegral_add_tail {ξ : ℝ → Ω → ℝ} {ω : Ω}
    (hint : IntegrableOn (fun t ↦ Real.exp (-ξ t ω)) (Set.Ioi 0) volume)
    {T : ℝ} (hT : 0 ≤ T) :
    expFunctional ξ ω =
      (∫ t in (0 : ℝ)..T, Real.exp (-ξ t ω)) + expFunctionalTail ξ T ω := by
  rw [expFunctional_apply, (Set.Ioc_union_Ioi_eq_Ioi hT).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Ioi_self) (hint.mono_set (Set.Ioi_subset_Ioi hT)),
    intervalIntegral.integral_of_le hT, expFunctionalTail_apply]

/-- Factorization of the tail exponential functional at time `T` via the shifted process. -/
theorem expFunctionalTail_eq_exp_neg_mul (ξ : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) :
    expFunctionalTail ξ T ω =
      Real.exp (-ξ T ω) * expFunctional (fun u ω ↦ ξ (T + u) ω - ξ T ω) ω := by
  rw [expFunctionalTail_apply, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self _ T]
  have hind : (fun u : ℝ ↦ (Set.Ioi T).indicator (fun t ↦ Real.exp (-ξ t ω)) (T + u)) =
      (Set.Ioi (0 : ℝ)).indicator
        (fun u ↦ Real.exp (-ξ T ω) * Real.exp (-(ξ (T + u) ω - ξ T ω))) := by
    ext u; by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (show T + u ∈ Set.Ioi T by simp [hu]),
        Set.indicator_of_mem hu, ← Real.exp_add]; ring_nf
    · rw [Set.indicator_of_notMem (show T + u ∉ Set.Ioi T by simp [hu]),
        Set.indicator_of_notMem hu]
  rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul, expFunctional_apply]

/-- Antitonicity of `expFunctional` under pointwise domination on `(0, ∞)` when the bounding
exponential path is integrable on `(0, ∞)`. -/
theorem expFunctional_mono_of_le {f g : ℝ → Ω → ℝ} {ω : Ω}
    (hfg : ∀ t ∈ Set.Ioi (0 : ℝ), f t ω ≤ g t ω)
    (hint : IntegrableOn (fun t ↦ Real.exp (-f t ω)) (Set.Ioi 0) volume) :
    expFunctional g ω ≤ expFunctional f ω := by
  rw [expFunctional_apply, expFunctional_apply]
  exact setIntegral_mono_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)
    (fun t ht ↦ Real.exp_le_exp.mpr (neg_le_neg (hfg t ht))) hint

private def dyadicRight (s : ℝ) (k : ℕ) : ℝ := ((⌊(2 : ℝ) ^ k * s⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k

private lemma dyadicRight_gt (s : ℝ) (k : ℕ) : s < dyadicRight s k := by
  rw [dyadicRight, lt_div_iff₀ (by positivity), mul_comm s]; exact Nat.lt_floor_add_one _

private lemma dyadicRight_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (k : ℕ) :
    dyadicRight s k ≤ 1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [dyadicRight, div_le_one h2k]
  exact_mod_cast (Nat.floor_lt (mul_nonneg h2k.le hs0)).mpr
    ((mul_lt_mul_of_pos_left hs1 h2k).trans_eq (by push_cast; ring))

private lemma tendsto_dyadicRight {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (dyadicRight s) atTop (𝓝[Set.Ici s] s) := by
  have hle (k : ℕ) : dyadicRight s k ≤ s + ((2 : ℝ) ^ k)⁻¹ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc dyadicRight s k = (⌊(2 : ℝ) ^ k * s⌋₊ : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          simp [dyadicRight, add_div, one_div]
      _ ≤ ((2 : ℝ) ^ k * s) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = s + ((2 : ℝ) ^ k)⁻¹ := by rw [mul_div_cancel_left₀ _ h2.ne']
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add s)
    (fun k ↦ (dyadicRight_gt s k).le) hle, Eventually.of_forall fun k ↦ (dyadicRight_gt s k).le⟩

private def riemannExpSumQ (N k : ℕ) (g : ℚ≥0 → ℝ) : ℝ :=
  (((N : ℝ) + 1) / (2 : ℝ) ^ k) * ∑ j ∈ Finset.range (2 ^ k),
    Real.exp (-g (((j + 1 : ℕ) * (N + 1 : ℕ) : ℚ≥0) / ((2 : ℚ≥0) ^ k)))

private def expFunctionalSkeleton (g : ℚ≥0 → ℝ) : ℝ :=
  (⨆ N : ℕ, liminf (fun k ↦ ENNReal.ofReal (riemannExpSumQ N k g)) atTop).toReal

private lemma measurable_expFunctionalSkeleton : Measurable expFunctionalSkeleton :=
  Measurable.ennreal_toReal (Measurable.iSup fun _ ↦ Measurable.liminf fun _ ↦
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
      Real.continuous_exp.measurable.comp (measurable_pi_apply _).neg)))

private lemma riemannExpSumQ_and_integrableOn {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (N : ℕ) :
    IntegrableOn (fun t ↦ Real.exp (-f t)) (Set.Ioc 0 ((N : ℝ) + 1)) volume ∧
      Tendsto (fun k ↦ riemannExpSumQ N k (fun q ↦ f (q : ℝ))) atTop
        (𝓝 (∫ t in Set.Ioc (0 : ℝ) ((N : ℝ) + 1), Real.exp (-f t))) := by
  let L : ℝ := (N : ℝ) + 1
  have hL : 0 < L := by positivity
  have hcad_exp : IsCadlag (fun s : ℝ≥0 ↦ Real.exp (-f (s : ℝ))) :=
    hf.continuous_comp (Real.continuous_exp.comp continuous_neg)
  obtain ⟨M, _, hM⟩ :=
    ((isCadlag_bdd_Icc (f := fun t ↦ Real.exp (-f t)) hcad_exp hL.le).1).exists_ge 0
  let s (k : ℕ) (t : ℝ) : ℝ := L * dyadicRight (t / L) k
  have hs_gt (k : ℕ) {t : ℝ} : t < s k t := by
    simpa [s, mul_div_cancel₀ _ hL.ne'] using mul_lt_mul_of_pos_left (dyadicRight_gt (t / L) k) hL
  have hs_le (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htL : t < L) : s k t ≤ L := by
    simpa [s] using mul_le_mul_of_nonneg_left
      (dyadicRight_le_one (div_nonneg ht0 hL.le) ((div_lt_one hL).mpr htL) k) hL.le
  have hstep_meas (k : ℕ) : Measurable (fun t : ℝ ↦ Real.exp (-f (s k t))) :=
    Measurable.comp (g := fun n : ℕ ↦ Real.exp (-f (L * (((n : ℝ) + 1) / (2 : ℝ) ^ k))))
      measurable_from_top (Measurable.nat_floor (measurable_const.mul (measurable_id.div_const L)))
  have hint_eq (k : ℕ) :
      ∫ t in Set.Ioc (0 : ℝ) L, Real.exp (-f (s k t)) =
        riemannExpSumQ N k (fun q ↦ f (q : ℝ)) := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [setIntegral_congr_set Ico_ae_eq_Ioc.symm]
    let B (j : ℕ) : Set ℝ :=
      Set.Ico ((j : ℝ) * L / (2 : ℝ) ^ k) (((j + 1 : ℕ) : ℝ) * L / (2 : ℝ) ^ k)
    have hfl_iff (t : ℝ) (ht0 : 0 ≤ t) (j : ℕ) : t ∈ B j ↔ ⌊(2 : ℝ) ^ k * (t / L)⌋₊ = j := by
      have heq : (2 : ℝ) ^ k * (t / L) = t * (2 : ℝ) ^ k / L := by ring
      rw [Nat.floor_eq_iff (by positivity), heq, le_div_iff₀ hL, div_lt_iff₀ hL]
      simp only [B, Set.mem_Ico, div_le_iff₀ h2k, lt_div_iff₀ h2k, Nat.cast_add, Nat.cast_one]
    have hU : Set.Ico (0 : ℝ) L = ⋃ j ∈ Finset.range (2 ^ k), B j := by
      ext t; simp only [Set.mem_Ico, Set.mem_iUnion, Finset.mem_range, exists_prop]
      refine ⟨fun ⟨ht0, htL⟩ ↦ ⟨⌊(2 : ℝ) ^ k * (t / L)⌋₊, ?_, (hfl_iff t ht0 _).mpr rfl⟩,
        fun ⟨j, hj, h1, h2⟩ ↦ ⟨le_trans (by positivity) h1, h2.trans_le ((div_le_iff₀ h2k).mpr (by
          have : ((j + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hj
          nlinarith))⟩⟩
      rw [Nat.floor_lt (by positivity)]
      calc (2 : ℝ) ^ k * (t / L) < (2 : ℝ) ^ k * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one hL).mpr htL) h2k
        _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ k) : Set ℕ) B := fun i _ j _ hij ↦
      Set.disjoint_left.mpr fun t hti htj ↦ hij (by
        have ht0 : 0 ≤ t := le_trans (by positivity) hti.1
        rw [← (hfl_iff t ht0 i).mp hti, ← (hfl_iff t ht0 j).mp htj])
    have hconst (j : ℕ) : Set.EqOn (fun t : ℝ ↦ Real.exp (-f (s k t)))
        (fun _ ↦ Real.exp (-f (L * (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)))) (B j) := fun t ht ↦ by
      simp only [s, dyadicRight, (hfl_iff t (le_trans (by positivity) ht.1) j).mp ht,
        Nat.cast_add, Nat.cast_one]
    rw [hU, integral_biUnion_finset (Finset.range (2 ^ k)) (fun _ _ ↦ measurableSet_Ico) hdisj
      fun j _ ↦ (integrableOn_const (hs := measure_Ico_lt_top.ne)).congr_fun (hconst j).symm
        measurableSet_Ico]
    simp only [riemannExpSumQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ico (hconst j), setIntegral_const,
      Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr (by gcongr; exact_mod_cast Nat.le_succ j)),
      show ((j + 1 : ℕ) : ℝ) * L / (2 : ℝ) ^ k - (j : ℝ) * L / (2 : ℝ) ^ k = L / (2 : ℝ) ^ k by
        push_cast; ring, smul_eq_mul]
    rw [show L = (N : ℝ) + 1 from rfl]
    congr 2; push_cast; ring
  have hneL : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) L)), t ∈ Set.Ico 0 L := by
    have hsub : Set.Ioc (0 : ℝ) L \ Set.Ico 0 L ⊆ ({L} : Set ℝ) :=
      fun t ⟨⟨ht0, htL⟩, hnot⟩ ↦ by
        simp only [Set.mem_Ico, not_and, not_lt] at hnot
        exact Set.mem_singleton_iff.mpr (le_antisymm htL (hnot ht0.le))
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hsub Real.volume_singleton)]
      with t ht hI
    by_contra hnot; exact ht ⟨hI, hnot⟩
  have hlim_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) L)),
      Tendsto (fun k ↦ Real.exp (-f (s k t))) atTop (𝓝 (Real.exp (-f t))) :=
    hneL.mono fun t ht ↦
      (continuousWithinAt_Ici_of_isCadlag (f := fun x ↦ Real.exp (-f x))
        hcad_exp ht.1).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨by simpa [mul_div_cancel₀ _ hL.ne'] using
          ((tendsto_nhdsWithin_iff.mp (tendsto_dyadicRight (div_nonneg ht.1 hL.le))).1.const_mul
            L), Eventually.of_forall fun k ↦ (hs_gt k).le⟩)
  have hbound (k : ℕ) : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) L)),
      ‖Real.exp (-f (s k t))‖ ≤ M := hneL.mono fun t ht ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hM _ (Set.mem_image_of_mem _ ⟨ht.1.trans (hs_gt k).le, hs_le k ht.1 ht.2⟩)
  refine ⟨(integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M)).mono'
    (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hstep_meas k).aestronglyMeasurable)
      hlim_ae) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hM _ (Set.mem_image_of_mem _ ⟨ht.1.le, ht.2⟩)
  · simpa only [hint_eq] using tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ (hstep_meas k).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hbound hlim_ae

/-- For a real càdlàg path `f` and `N : ℕ`, `t ↦ Real.exp (-f t)` is integrable on
`(0, N + 1]`. -/
theorem integrableOn_exp_neg_Ioc_of_isCadlag {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) (N : ℕ) :
    IntegrableOn (fun t ↦ Real.exp (-f t)) (Set.Ioc 0 ((N : ℝ) + 1)) volume :=
  (riemannExpSumQ_and_integrableOn hf N).1

/-- For a real càdlàg path `f`, `t ↦ Real.exp (-f t)` is `AEStronglyMeasurable` on
`volume.restrict (Set.Ioi 0)`. -/
theorem aestronglyMeasurable_exp_neg_Ioi {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) :
    AEStronglyMeasurable (fun t ↦ Real.exp (-f t)) (volume.restrict (Set.Ioi 0)) := by
  have hU : Set.Ioi (0 : ℝ) = ⋃ N : ℕ, Set.Ioc (0 : ℝ) ((N : ℝ) + 1) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun ht ↦ let ⟨N, hN⟩ := exists_nat_gt t; ⟨N, ht, by linarith⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [hU, aestronglyMeasurable_iUnion_iff]
  exact fun N ↦ (integrableOn_exp_neg_Ioc_of_isCadlag hf N).aestronglyMeasurable

private lemma setIntegral_exp_neg_eq_skeleton {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-f t) =
      expFunctionalSkeleton (fun q ↦ f (q : ℝ)) := by
  have hlim_N (N : ℕ) :
      liminf (fun k ↦ ENNReal.ofReal (riemannExpSumQ N k (fun q ↦ f (q : ℝ)))) atTop =
        ∫⁻ t in Set.Ioc (0 : ℝ) ((N : ℝ) + 1), ENNReal.ofReal (Real.exp (-f t)) := by
    obtain ⟨hintN, hten⟩ := riemannExpSumQ_and_integrableOn hf N
    have hlim := ((ENNReal.continuous_ofReal.tendsto _).comp hten).liminf_eq
    simp only [Function.comp_def] at hlim
    rw [hlim, ofReal_integral_eq_lintegral_ofReal hintN (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hsup : (⨆ N : ℕ, ∫⁻ t in Set.Ioc (0 : ℝ) ((N : ℝ) + 1),
        ENNReal.ofReal (Real.exp (-f t))) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-f t)) := by
    have hind : (Set.Ioi (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (Real.exp (-f t))) =
        ⨆ N : ℕ, (Set.Ioc (0 : ℝ) ((N : ℝ) + 1)).indicator
          (fun t ↦ ENNReal.ofReal (Real.exp (-f t))) := by
      ext t; simp only [iSup_apply]
      by_cases ht : 0 < t
      · obtain ⟨N₀, hN₀⟩ := exists_nat_gt t
        rw [Set.indicator_of_mem ht]
        exact le_antisymm
          (le_iSup_of_le N₀ (by rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, by linarith⟩)]))
          (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
      · rw [Set.indicator_of_notMem ht]
        simp [show ∀ N : ℕ, t ∉ Set.Ioc (0 : ℝ) ((N : ℝ) + 1) from fun _ h ↦ ht h.1]
    have hmono : ∀ t : ℝ, Monotone fun N : ℕ ↦
        (Set.Ioc (0 : ℝ) ((N : ℝ) + 1)).indicator
          (fun s ↦ ENNReal.ofReal (Real.exp (-f s))) t := by
      intro t m n hmn
      by_cases htm : t ∈ Set.Ioc (0 : ℝ) ((m : ℝ) + 1)
      · dsimp only
        rw [Set.indicator_of_mem htm,
          Set.indicator_of_mem (⟨htm.1, htm.2.trans (by gcongr)⟩ : t ∈ Set.Ioc 0 ((n : ℝ) + 1))]
      · dsimp only
        rw [Set.indicator_of_notMem htm]; exact zero_le
    simp_rw [← lintegral_indicator measurableSet_Ioc]
    rw [← lintegral_iSup' (fun N ↦ (aemeasurable_indicator_iff measurableSet_Ioc).mpr
        ((integrableOn_exp_neg_Ioc_of_isCadlag hf N).aestronglyMeasurable
          |>.aemeasurable.ennreal_ofReal))
      (ae_of_all _ hmono),
      lintegral_congr fun t ↦ by simpa only [iSup_apply] using (congrFun hind t).symm,
      lintegral_indicator measurableSet_Ioi]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      (aestronglyMeasurable_exp_neg_Ioi hf), expFunctionalSkeleton]
  simp_rw [hlim_N, hsup]

/-- For a real càdlàg Lévy process `ξ`, `expFunctional ξ` is measurable. -/
theorem measurable_expFunctional {ξ : ℝ → Ω → ℝ} [MeasurableSpace Ω] {P : Measure Ω}
    (hξ : IsLevyProcess P ξ) : Measurable (expFunctional ξ) := by
  rw [show expFunctional ξ = expFunctionalSkeleton ∘ (fun ω (q : ℚ≥0) ↦ ξ (q : ℝ) ω) from
    funext fun ω ↦ by
      rw [expFunctional_apply]
      exact setIntegral_exp_neg_eq_skeleton (hξ.isCadlag ω)]
  exact measurable_expFunctionalSkeleton.comp
    (Measurable.of_eval fun q ↦ hξ.measurable_eval (NNRat.cast_nonneg q))

/-- Shifting a real càdlàg Lévy process by a deterministic time `T ≥ 0` yields a Lévy process. -/
theorem IsLevyProcess.shift [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}
    (hξ : IsLevyProcess P ξ) {T : ℝ} (hT : 0 ≤ T) :
    IsLevyProcess P (fun u ω ↦ ξ (T + u) ω - ξ T ω) := by
  have hP := hξ.isProbabilityMeasure
  refine ⟨⟨hP, fun t ht ↦ (hξ.measurable_eval (add_nonneg hT ht)).sub (hξ.measurable_eval hT),
      ae_of_all _ fun ω ↦ by simp, ?_, fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩,
    fun ω ↦ ?_, fun ω ↦ by simp⟩
  · intro n t ht
    convert hξ.hasIndepIncrements n (fun k ↦ (⟨T, hT⟩ : ℝ≥0) + t k)
      (fun _ _ hij ↦ add_le_add le_rfl (ht hij)) using 2 with i
    ext ω; simp; rfl
  · have hsub : (fun ω ↦ (ξ (T + t) ω - ξ T ω) - (ξ (T + s) ω - ξ T ω)) =
        fun ω ↦ ξ (T + t) ω - ξ (T + s) ω := by ext ω; ring
    have h1 := hξ.map_sub_eq (add_nonneg hT hs) (by linarith : T + s ≤ T + t)
    have h2 := hξ.map_sub_eq hT (le_add_of_nonneg_right (sub_nonneg.mpr hst) : T ≤ T + (t - s))
    rw [add_sub_add_left_eq_sub] at h1; rw [add_sub_cancel_left] at h2
    rw [hsub, h1, ← h2]
  · simp_rw [show ∀ s ω, (ξ (T + s) ω - ξ T ω) - (ξ (T + t) ω - ξ T ω) =
        ξ (T + s) ω - ξ (T + t) ω by intro s ω; ring]
    exact (hξ.tendsto_measure_norm_sub_gt (add_nonneg hT ht) hε).comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.add continuous_id).tendsto t |>.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun _ hs ↦ add_nonneg hT hs⟩)
  · have hcad := hξ.isCadlag ω
    let Tnn : ℝ≥0 := ⟨T, hT⟩
    refine IsCadlag.sub ⟨fun a ↦ ((hcad.isRightContinuous (Tnn + a)).comp
        ((continuous_const.add continuous_id).continuousWithinAt (s := Set.Ioi a))
        (fun (_ : ℝ≥0) (hx : a < _) ↦ add_lt_add_right hx Tnn)).congr (fun _ _ ↦ rfl) rfl,
      fun a ↦ ?_⟩ IsCadlag.const
    obtain ⟨l, hl⟩ := hcad.tendsto_nhdsLT (Tnn + a)
    exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.add continuous_id).tendsto a).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ (hb : _ < a) ↦ add_lt_add_right hb Tnn⟩)⟩

/-- For a real càdlàg Lévy process `ξ` and `T ≥ 0`, `expFunctionalTail ξ T` is measurable. -/
theorem measurable_expFunctionalTail [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}
    (hξ : IsLevyProcess P ξ) {T : ℝ} (hT : 0 ≤ T) :
    Measurable (expFunctionalTail ξ T) := by
  rw [show expFunctionalTail ξ T =
      fun ω ↦ Real.exp (-ξ T ω) * expFunctional (fun u ω ↦ ξ (T + u) ω - ξ T ω) ω from
    funext (expFunctionalTail_eq_exp_neg_mul ξ T)]
  exact (Real.continuous_exp.measurable.comp (hξ.measurable_eval hT).neg).mul
    (measurable_expFunctional (hξ.shift hT))

/-- Independence between the path on `[0, T]` and the post-`T` shifted exponential functional. -/
theorem indepFun_past_expFunctional_future [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}
    (hξ : IsLevyProcess P ξ) {T : ℝ} (hT : 0 ≤ T) :
    IndepFun (fun ω (s : Set.Icc (0 : ℝ) T) ↦ ξ s.val ω)
      (expFunctional (fun u ω ↦ ξ (T + u) ω - ξ T ω)) P := by
  rw [show expFunctional (fun u ω ↦ ξ (T + u) ω - ξ T ω) =
      (expFunctionalSkeleton ∘ fun (f : ℝ≥0 → ℝ) (q : ℚ≥0) ↦ f (q : ℝ≥0)) ∘
        fun ω (s : ℝ≥0) ↦ ξ (T + s) ω - ξ T ω from
      funext fun ω ↦ by
        rw [expFunctional_apply]
        exact setIntegral_exp_neg_eq_skeleton ((hξ.shift hT).isCadlag ω)]
  exact (hξ.indepFun_past_future hT).comp measurable_id
    (measurable_expFunctionalSkeleton.comp (Measurable.of_eval fun q ↦ measurable_pi_apply _))

/-- The post-`T` shifted exponential functional has the same distribution as `expFunctional ξ`. -/
theorem identDistrib_expFunctional_future [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}
    (hξ : IsLevyProcess P ξ) {T : ℝ} (hT : 0 ≤ T) :
    IdentDistrib (expFunctional (fun u ω ↦ ξ (T + u) ω - ξ T ω)) (expFunctional ξ) P P := by
  rw [show expFunctional (fun u ω ↦ ξ (T + u) ω - ξ T ω) =
        expFunctionalSkeleton ∘ (fun ω (q : ℚ≥0) ↦ ξ (T + (q : ℝ)) ω - ξ T ω) from
      funext fun ω ↦ by
        rw [expFunctional_apply]
        exact setIntegral_exp_neg_eq_skeleton ((hξ.shift hT).isCadlag ω),
    show expFunctional ξ = expFunctionalSkeleton ∘ (fun ω (q : ℚ≥0) ↦ ξ (q : ℝ) ω) from
      funext fun ω ↦ by
        rw [expFunctional_apply]
        exact setIntegral_exp_neg_eq_skeleton (hξ.isCadlag ω)]
  exact (identDistrib_future_nnrat hξ hT).comp measurable_expFunctionalSkeleton

end DefinitionsAndMarkov

/-! ### Section 2: Almost-Sure Positivity and Negative-Moment Integrability -/

section PositivityAndNegativeMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℝ → Ω → ℝ}

private def sSupAbsSkeleton (g : ℚ≥0 → ℝ) : ℝ :=
  (⨆ m : ℕ, ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
    fun k : Fin (2 ^ m + 1) ↦ |g ((k.val : ℚ≥0) / ((2 : ℚ≥0) ^ m))|)).toReal

private lemma measurable_sSupAbsSkeleton : Measurable sSupAbsSkeleton := by
  refine Measurable.ennreal_toReal (Measurable.iSup fun m ↦ ENNReal.measurable_ofReal.comp ?_)
  have h := Finset.measurable_sup' (s := Finset.univ) Finset.univ_nonempty
    (f := fun (k : Fin (2 ^ m + 1)) (g : ℚ≥0 → ℝ) ↦ |g ((k.val : ℚ≥0) / ((2 : ℚ≥0) ^ m))|)
    fun k _ ↦ continuous_abs.measurable.comp (measurable_pi_apply _)
  convert h using 1; ext g; simp only [Finset.sup'_apply]

private lemma lt_sSup_Icc_zero_one_of_dyadic {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {c : ℝ}
    (hlt : c < sSup ((fun s ↦ f s) '' Set.Icc 0 1)) :
    ∃ m : ℕ, c < Finset.univ.sup' Finset.univ_nonempty
      (fun k : Fin (2 ^ m + 1) ↦ f ((k.val : ℝ) / (2 : ℝ) ^ m)) := by
  have hne : ((fun s ↦ f s) '' Set.Icc 0 1).Nonempty :=
    ⟨f 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hls⟩ := exists_lt_of_lt_csSup hne hlt
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · exact ⟨0, (Finset.lt_sup'_iff Finset.univ_nonempty).mpr
      ⟨(1 : Fin (2 ^ 0 + 1)), Finset.mem_univ _, by simpa using hls⟩⟩
  · obtain ⟨δ, hδ, hrc⟩ := Metric.continuousWithinAt_iff.mp
      (continuousWithinAt_Ici_of_isCadlag hf hs.1) (f s - c) (sub_pos.mpr hls)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / min (1 - s) δ)
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hlt_m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    have hm_pos : 0 < min (1 - s) δ := lt_min (sub_pos.mpr hs1) hδ
    have hstep : 1 / (2 : ℝ) ^ m < min (1 - s) δ :=
      (div_lt_iff₀ h2m).mpr <| by nlinarith [(div_lt_iff₀ hm_pos).mp hm, hm_pos]
    let k : ℕ := ⌊(2 : ℝ) ^ m * s⌋₊ + 1
    have hk_gt : s < (k : ℝ) / (2 : ℝ) ^ m := by
      simpa [k, dyadicRight, Nat.cast_add, Nat.cast_one] using dyadicRight_gt s m
    have hk_le_add : (k : ℝ) / (2 : ℝ) ^ m ≤ s + 1 / (2 : ℝ) ^ m := by
      have hfl : (⌊(2 : ℝ) ^ m * s⌋₊ : ℝ) ≤ (2 : ℝ) ^ m * s :=
        Nat.floor_le (mul_nonneg h2m.le hs.1)
      calc (k : ℝ) / (2 : ℝ) ^ m = (⌊(2 : ℝ) ^ m * s⌋₊ : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by
            simp only [k, Nat.cast_add, Nat.cast_one]; ring
        _ ≤ ((2 : ℝ) ^ m * s) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by gcongr
        _ = s + 1 / (2 : ℝ) ^ m := by field_simp
    have hk_le : k ≤ 2 ^ m := Nat.le_of_lt (by
      exact_mod_cast (div_lt_one h2m).mp
        (show (k : ℝ) / (2 : ℝ) ^ m < 1 by linarith [hk_le_add, hstep, min_le_left (1 - s) δ]))
    have hdist := hrc hk_gt.le (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hk_gt)]
      linarith [hk_le_add, hstep, min_le_right (1 - s) δ])
    rw [Real.dist_eq] at hdist
    exact ⟨m, (Finset.lt_sup'_iff Finset.univ_nonempty).mpr
      ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, Finset.mem_univ _, by linarith [(abs_lt.mp hdist).1]⟩⟩

private lemma sSup_abs_eq_skeleton {f : ℝ → ℝ} (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) :
    sSup ((fun s ↦ |f s|) '' Set.Icc 0 1) = sSupAbsSkeleton (fun q ↦ f (q : ℝ)) := by
  let g (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ := (k.val : ℝ) / (2 : ℝ) ^ m
  have hg_mem (m : ℕ) (k : Fin (2 ^ m + 1)) : g m k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt) (by positivity)⟩
  let M (m : ℕ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (2 ^ m + 1) ↦ |f (g m k)|
  have hM_nn (m : ℕ) : 0 ≤ M m := le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |f (g m k)|)
    (Finset.mem_univ (0 : Fin (2 ^ m + 1))))
  let S : ℝ := sSup ((fun s ↦ |f s|) '' Set.Icc 0 1)
  have hbdd :=
    (isCadlag_bdd_Icc (f := fun s ↦ |f s|) (hf.continuous_comp continuous_abs) zero_le_one).1
  have hM_le (m : ℕ) : M m ≤ S := Finset.sup'_le _ _ fun k _ ↦
    le_csSup hbdd (Set.mem_image_of_mem _ (hg_mem m k))
  have hsup : ⨆ m : ℕ, ENNReal.ofReal (M m) = ENNReal.ofReal S := by
    refine le_antisymm (iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (hM_le m))
      (le_of_forall_lt fun c hc ↦ ?_)
    rcases eq_or_lt_of_le (le_top : c ≤ ⊤) with rfl | hct
    · exact absurd hc (not_lt_of_ge le_top)
    · have hS_pos : 0 < S := by
        by_contra hle; rw [not_lt] at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hc; exact not_lt_zero hc
      have hcr : c.toReal < S :=
        (ENNReal.ofReal_lt_ofReal_iff hS_pos).mp (by rwa [ENNReal.ofReal_toReal hct.ne])
      obtain ⟨m, hm⟩ := lt_sSup_Icc_zero_one_of_dyadic
        (hf.continuous_comp continuous_abs) hcr
      exact lt_iSup_iff.mpr ⟨m, by
        rw [← ENNReal.ofReal_toReal hct.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hm)).mpr hm⟩
  rw [sSupAbsSkeleton, show (fun m : ℕ ↦ ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty
      fun k : Fin (2 ^ m + 1) ↦ |f (((k.val : ℚ≥0) / ((2 : ℚ≥0) ^ m) : ℚ≥0) : ℝ)|)) =
      fun m ↦ ENNReal.ofReal (M m) from by ext m; congr 1; simp [M, g],
    hsup, ENNReal.toReal_ofReal ((hM_nn 0).trans (hM_le 0))]

/-- If `ξ 1` is integrable with positive mean, then `t ↦ exp (-ξ t ω)` is a.s. integrable on
`(0, ∞)`. -/
theorem ae_integrableOn_exp_neg_Ioi (hξ : IsLevyProcess P ξ) (h1 : Integrable (ξ 1) P)
    (hmean : 0 < ∫ ω, ξ 1 ω ∂P) :
    ∀ᵐ ω ∂P, IntegrableOn (fun t ↦ Real.exp (-ξ t ω)) (Set.Ioi 0) volume := by
  have hP := hξ.isProbabilityMeasure
  let μ : ℝ := ∫ ω, ξ 1 ω ∂P
  let Δ (n : ℕ) (ω : Ω) : ℝ := ξ (((n + 1 : ℕ) : ℝ)) ω - ξ (n : ℝ) ω
  have hΔ_ind : Pairwise ((· ⟂ᵢ[P] ·) on Δ) :=
    fun _ _ hij ↦ (hξ.hasIndepIncrements.nat fun _ _ h ↦ Nat.cast_le.mpr h).indepFun hij
  have hΔ_id (n : ℕ) : IdentDistrib (Δ n) (Δ 0) P P := by
    have h1n := hξ.identDistrib_sub (Nat.cast_nonneg n)
      (by push_cast; linarith : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring] at h1n
    simpa [Δ, hξ.zero_apply] using h1n
  have hslln : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ξ (n : ℝ) ω) atTop (𝓝 μ) := by
    have hs := strong_law_ae Δ (by simpa [Δ, hξ.zero_apply] using h1) hΔ_ind hΔ_id
    filter_upwards [hs] with ω hω
    have hsum (n : ℕ) : ∑ i ∈ Finset.range n, Δ i ω = ξ (n : ℝ) ω := by
      simpa [Δ, hξ.zero_apply ω] using Finset.sum_range_sub (fun j : ℕ ↦ ξ (j : ℝ) ω) n
    rw [show (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Δ i ω) =
        fun (n : ℕ) ↦ (n : ℝ)⁻¹ * ξ (n : ℝ) ω from by ext n; simp [hsum n, smul_eq_mul]] at hω
    simpa [Δ, hξ.zero_apply] using hω
  let W (n : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun s ↦ |ξ ((n : ℝ) + s) ω - ξ (n : ℝ) ω|) '' Set.Icc 0 1)
  have hW_meas (n : ℕ) : Measurable (W n) := by
    rw [show W n = sSupAbsSkeleton ∘
        fun ω (q : ℚ≥0) ↦ ξ ((n : ℝ) + (q : ℝ)) ω - ξ (n : ℝ) ω from by
      ext ω; exact sSup_abs_eq_skeleton ((hξ.shift (Nat.cast_nonneg n)).isCadlag ω)]
    exact measurable_sSupAbsSkeleton.comp (Measurable.of_eval fun q ↦
      (hξ.measurable_eval (by positivity)).sub (hξ.measurable_eval (Nat.cast_nonneg n)))
  have hW_id (n : ℕ) : IdentDistrib (W n) (W 0) P P := by
    rw [show W n = sSupAbsSkeleton ∘
          fun ω (q : ℚ≥0) ↦ ξ ((n : ℝ) + (q : ℝ)) ω - ξ (n : ℝ) ω from by
        ext ω; exact sSup_abs_eq_skeleton ((hξ.shift (Nat.cast_nonneg n)).isCadlag ω),
      show W 0 = sSupAbsSkeleton ∘ fun ω (q : ℚ≥0) ↦ ξ (q : ℝ) ω from by
        ext ω; simpa [W, hξ.zero_apply ω] using sSup_abs_eq_skeleton (hξ.isCadlag ω)]
    exact (identDistrib_future_nnrat hξ (Nat.cast_nonneg n)).comp measurable_sSupAbsSkeleton
  have hW0_eq : W 0 = fun ω ↦ sSup ((fun s ↦ |ξ s ω|) '' Set.Icc 0 1) := by
    ext ω; simp [W, hξ.zero_apply ω]
  have hW0_nn (ω : Ω) : 0 ≤ W 0 ω := by
    rw [hW0_eq]
    exact (abs_nonneg _).trans (le_csSup (isCadlag_bdd_Icc (f := fun s ↦ |ξ s ω|)
      ((hξ.isCadlag ω).continuous_comp continuous_abs) zero_le_one).1
      (Set.mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩))
  let A (n : ℕ) : Set Ω := {ω | (μ / 4) * (n : ℝ) ≤ W n ω}
  have hA_sum : ∑' n : ℕ, P (A n) ≠ ⊤ := by
    have heq (n : ℕ) : P (A n) = P {ω | (n : ℝ) ≤ W 0 ω / (μ / 4)} := by
      have hS : MeasurableSet {x : ℝ | (μ / 4) * (n : ℝ) ≤ x} :=
        measurableSet_le measurable_const measurable_id
      rw [show A n = W n ⁻¹' {x : ℝ | (μ / 4) * (n : ℝ) ≤ x} from rfl,
        ← Measure.map_apply (hW_meas n) hS, (hW_id n).map_eq, Measure.map_apply (hW_meas 0) hS]
      congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq,
        le_div_iff₀ (show 0 < μ / 4 by positivity), mul_comm]
    have htsum_pt (ω : Ω) :
        ∑' n : ℕ, ({ω' : Ω | (n : ℝ) ≤ W 0 ω' / (μ / 4)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
          ENNReal.ofReal (W 0 ω / (μ / 4) + 1) := by
      let Y : ℝ := W 0 ω / (μ / 4)
      have hY : 0 ≤ Y := div_nonneg (hW0_nn ω) (by positivity)
      rw [tsum_eq_sum (s := Finset.range (⌊Y⌋₊ + 1)) fun n hn ↦ by
        rw [Set.indicator_of_notMem]; intro (hle : (n : ℝ) ≤ Y)
        have hle' : (⌊Y⌋₊ + 1 : ℝ) ≤ n :=
          by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hn)
        linarith [Nat.lt_floor_add_one Y]]
      calc ∑ n ∈ Finset.range (⌊Y⌋₊ + 1),
            ({ω' : Ω | (n : ℝ) ≤ W 0 ω' / (μ / 4)}).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
          ≤ ∑ _n ∈ Finset.range (⌊Y⌋₊ + 1), (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun _ _ ↦
              Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
        _ = ((⌊Y⌋₊ + 1 : ℕ) : ℝ≥0∞) := by simp
        _ ≤ ENNReal.ofReal (Y + 1) := by
            rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (by
              push_cast; linarith [Nat.floor_le hY])
    have hsum_eq : ∑' n : ℕ, P (A n) =
        ∫⁻ ω, ∑' n : ℕ, ({ω' : Ω | (n : ℝ) ≤ W 0 ω' / (μ / 4)}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
      simp_rw [heq]
      rw [lintegral_tsum fun n ↦ (measurable_const.indicator
        (measurableSet_le measurable_const ((hW_meas 0).div_const _))).aemeasurable]
      congr 1; ext n
      rw [lintegral_indicator (measurableSet_le measurable_const ((hW_meas 0).div_const _)),
        setLIntegral_one]
    have hfin : ∫⁻ ω, ENNReal.ofReal (W 0 ω / (μ / 4) + 1) ∂P < ⊤ := by
      rw [← ofReal_integral_eq_lintegral_ofReal
          (((hW0_eq ▸ integrable_sSup_abs_Icc_zero_one hξ h1).div_const _).add
            (integrable_const 1))
          (ae_of_all _ fun ω ↦ add_nonneg (div_nonneg (hW0_nn ω) (by positivity)) zero_le_one)]
      exact ENNReal.ofReal_lt_top
    exact (hsum_eq ▸ (lintegral_mono htsum_pt).trans_lt hfin).ne
  have hW_ev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, W n ω < (μ / 4) * (n : ℝ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_limsup_atTop_eq_zero (μ := P) hA_sum)]
      with ω hω
    change ¬ ω ∈ limsup A atTop at hω
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
    exact hω.mono fun n hn ↦ lt_of_not_ge hn
  filter_upwards [hslln, hW_ev] with ω hω_lln hω_W
  have hω_lln' : ∀ᶠ n : ℕ in atTop, (3 / 4 : ℝ) * μ ≤ (n : ℝ)⁻¹ * ξ (n : ℝ) ω :=
    (hω_lln.eventually (Ici_mem_nhds (by linarith : (3 / 4 : ℝ) * μ < μ))).mono fun _ hn ↦ hn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hω_lln'.and hω_W)
  have hbound : ∀ t ∈ Set.Ioi ((max N₀ 1 : ℕ) : ℝ),
      ‖Real.exp (-ξ t ω)‖ ≤ Real.exp (μ / 2) * Real.exp (-(μ / 2) * t) := by
    intro t ht
    have ht_ge : ((max N₀ 1 : ℕ) : ℝ) ≤ t := ht.le
    let n : ℕ := ⌊t⌋₊
    have hn_ge : max N₀ 1 ≤ n := Nat.le_floor ht_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn_ge)
    have h_lln : (3 / 4 : ℝ) * μ * (n : ℝ) ≤ ξ (n : ℝ) ω := by
      have hmul := mul_le_mul_of_nonneg_right (hN₀ n ((le_max_left _ _).trans hn_ge)).1 hn_pos.le
      calc (3 / 4 : ℝ) * μ * (n : ℝ) ≤ ((n : ℝ)⁻¹ * ξ (n : ℝ) ω) * (n : ℝ) := hmul
        _ = ξ (n : ℝ) ω := by field_simp [hn_pos.ne']
    have h_W := (hN₀ n ((le_max_left _ _).trans hn_ge)).2
    have hn_le_t : (n : ℝ) ≤ t := Nat.floor_le (le_trans (Nat.cast_nonneg _) ht_ge)
    have hdiff_le : |ξ t ω - ξ (n : ℝ) ω| ≤ W n ω := by
      rw [show ξ t ω - ξ (n : ℝ) ω = ξ ((n : ℝ) + (t - (n : ℝ))) ω - ξ (n : ℝ) ω by ring_nf]
      exact le_csSup (isCadlag_bdd_Icc (f := fun s ↦ |ξ ((n : ℝ) + s) ω - ξ (n : ℝ) ω|)
        (((hξ.shift (Nat.cast_nonneg n)).isCadlag ω).continuous_comp continuous_abs)
        zero_le_one).1
        (Set.mem_image_of_mem _ ⟨sub_nonneg.mpr hn_le_t,
          (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one t)).le⟩)
    have h_lower : (μ / 2) * (t - 1) ≤ ξ t ω := by
      have h1 : (μ / 2) * (n : ℝ) ≤ ξ t ω := by
        linarith [h_lln, h_W, (abs_le.mp (hdiff_le.trans h_W.le)).1]
      have hn_gt : t - 1 ≤ (n : ℝ) := by linarith [Nat.lt_floor_add_one t]
      exact (mul_le_mul_of_nonneg_left hn_gt (by positivity)).trans h1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hint_tail :
      IntegrableOn (fun t ↦ Real.exp (-ξ t ω)) (Set.Ioi ((max N₀ 1 : ℕ) : ℝ)) volume :=
    ((integrableOn_exp_mul_Ioi (by linarith : -(μ / 2) < 0) _).const_mul _).mono'
      ((aestronglyMeasurable_exp_neg_Ioi (hξ.isCadlag ω)).mono_measure
        (Measure.restrict_mono (Set.Ioi_subset_Ioi (Nat.cast_nonneg _)) le_rfl))
      (ae_restrict_iff' measurableSet_Ioi |>.mpr (ae_of_all _ hbound))
  have hint_init :
      IntegrableOn (fun t ↦ Real.exp (-ξ t ω)) (Set.Ioc 0 ((max N₀ 1 : ℕ) : ℝ)) volume :=
    (integrableOn_exp_neg_Ioc_of_isCadlag (hξ.isCadlag ω) (max N₀ 1)).mono_set
      (Set.Ioc_subset_Ioc_right (by linarith))
  rw [← Set.Ioc_union_Ioi_eq_Ioi (Nat.cast_nonneg (max N₀ 1))]
  exact hint_init.union hint_tail

/-- Strict positivity of `∫ t in Set.Ioi T, Real.exp (-f t)` for any càdlàg path `f` for
which the tail integral converges on `(T, ∞)` (`T ≥ 0`). -/
theorem pos_expFunctionalTail_of_integrableOn {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {T : ℝ} (hT : 0 ≤ T)
    (hint : IntegrableOn (fun t ↦ Real.exp (-f t)) (Set.Ioi T) volume) :
    0 < ∫ t in Set.Ioi T, Real.exp (-f t) := by
  have hrc : ContinuousWithinAt (fun t ↦ Real.exp (-f t)) (Set.Ici T) T :=
    continuousWithinAt_Ici_of_isCadlag (f := fun t ↦ Real.exp (-f t))
      (hf.continuous_comp (Real.continuous_exp.comp continuous_neg)) hT
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hrc (Real.exp (-f T) / 2)
    (half_pos (Real.exp_pos _))
  have hsub : Set.Ioc T (T + δ / 2) ⊆ Set.Ioi T := Set.Ioc_subset_Ioi_self
  have hpos_const : 0 < ∫ _t in Set.Ioc T (T + δ / 2), Real.exp (-f T) / 2 := by
    rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (by linarith),
      show T + δ / 2 - T = δ / 2 by ring, smul_eq_mul]
    exact mul_pos (half_pos hδ) (half_pos (Real.exp_pos _))
  have hle1 : ∫ _t in Set.Ioc T (T + δ / 2), Real.exp (-f T) / 2 ≤
      ∫ t in Set.Ioc T (T + δ / 2), Real.exp (-f t) :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Ioc fun t ht ↦ by
        have hdist := hball ht.1.le (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]; linarith [ht.2, hδ])
        rw [Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).1]
  exact hpos_const.trans_le (hle1.trans (setIntegral_mono_set hint
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hsub.eventuallySubset))

/-- If `ξ 1` is integrable with positive mean, then `0 < expFunctional ξ` and
`t ↦ exp (-ξ t)` is integrable on `(0, ∞)` almost surely. -/
theorem ae_expFunctional_pos_and_lt (hξ : IsLevyProcess P ξ) (h1 : Integrable (ξ 1) P)
    (hmean : 0 < ∫ ω, ξ 1 ω ∂P) :
    ∀ᵐ ω ∂P, 0 < expFunctional ξ ω ∧
      IntegrableOn (fun t ↦ Real.exp (-ξ t ω)) (Set.Ioi 0) volume :=
  (ae_integrableOn_exp_neg_Ioi hξ h1 hmean).mono fun ω hint ↦
    ⟨by
      rw [expFunctional_apply]
      exact pos_expFunctionalTail_of_integrableOn (hξ.isCadlag ω) le_rfl hint, hint⟩

/-- If `ξ 1` is integrable with positive mean, then `0 < expFunctional ξ` almost surely. -/
theorem ae_pos_expFunctional (hξ : IsLevyProcess P ξ) (h1 : Integrable (ξ 1) P)
    (hmean : 0 < ∫ ω, ξ 1 ω ∂P) :
    ∀ᵐ ω ∂P, 0 < expFunctional ξ ω :=
  (ae_expFunctional_pos_and_lt hξ h1 hmean).mono fun _ h ↦ h.1

/-- All negative real moments `(expFunctional ξ) ^ (-r)` (`r ≥ 0`) are integrable when `ξ 1` has
positive mean and finite exponential moments of all nonnegative orders. -/
theorem integrable_rpow_neg_expFunctional (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    (h1 : Integrable (ξ 1) P) (hmean : 0 < ∫ ω, ξ 1 ω ∂P) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ω ↦ (expFunctional ξ ω) ^ (-r)) P := by
  let S (ω : Ω) : ℝ := sSup ((fun s ↦ ξ s ω) '' Set.Icc 0 1)
  refine (integrable_exp_mul_sSup_Icc_zero_one hξ hexp hr).mono'
    ((measurable_expFunctional hξ).pow_const (-r)).aestronglyMeasurable ?_
  filter_upwards [ae_integrableOn_exp_neg_Ioi hξ h1 hmean] with ω hint
  have hbdd := (isCadlag_bdd_Icc (f := fun s ↦ ξ s ω) (hξ.isCadlag ω) zero_le_one).1
  have hlow : Real.exp (-S ω) ≤ expFunctional ξ ω := by
    have hconst : Real.exp (-S ω) = ∫ _t in Set.Ioc (0 : ℝ) 1, Real.exp (-S ω) := by
      rw [setIntegral_const, Real.volume_real_Ioc]; simp
    have hle1 : ∫ _t in Set.Ioc (0 : ℝ) 1, Real.exp (-S ω) ≤
        ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-ξ t ω) :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦
          Real.exp_le_exp.mpr
            (neg_le_neg (le_csSup hbdd (Set.mem_image_of_mem _ ⟨ht.1.le, ht.2⟩)))
    have hle2 : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-ξ t ω) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ξ t ω) :=
      setIntegral_mono_set hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0).eventuallySubset
    rw [expFunctional_apply]
    exact hconst.symm ▸ hle1.trans hle2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (expFunctional_nonneg ξ ω) (-r))]
  calc (expFunctional ξ ω) ^ (-r) ≤ (Real.exp (-S ω)) ^ (-r) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hlow (neg_nonpos.mpr hr)
    _ = Real.exp (r * S ω) := by rw [← Real.exp_mul]; ring_nf

/-- All negative integer moments `(expFunctional ξ)⁻¹ ^ k` (`k : ℕ`) are integrable when `ξ 1`
has positive mean and finite exponential moments of all nonnegative orders. -/
theorem integrable_inv_pow_expFunctional (hξ : IsLevyProcess P ξ)
    (hexp : ∀ q : ℝ, 0 ≤ q → Integrable (fun ω ↦ Real.exp (q * ξ 1 ω)) P)
    (h1 : Integrable (ξ 1) P) (hmean : 0 < ∫ ω, ξ 1 ω ∂P) (k : ℕ) :
    Integrable (fun ω ↦ (expFunctional ξ ω)⁻¹ ^ k) P := by
  rw [show (fun ω ↦ (expFunctional ξ ω)⁻¹ ^ k) =
      fun ω ↦ (expFunctional ξ ω) ^ (-(k : ℝ)) from
    funext fun ω ↦ by rw [Real.rpow_neg (expFunctional_nonneg ξ ω), Real.rpow_natCast, inv_pow]]
  exact integrable_rpow_neg_expFunctional hξ hexp h1 hmean (Nat.cast_nonneg k)

end PositivityAndNegativeMoments

end ProbabilityTheory
