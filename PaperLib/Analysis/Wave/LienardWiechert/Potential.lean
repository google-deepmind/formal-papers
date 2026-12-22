/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.LienardWiechert.CausalUniqueness
public import PaperLib.Analysis.Wave.LienardWiechert.RetardedTime
public import PaperLib.Analysis.Wave.PointSource

import PaperLib.Analysis.Wave.EuclideanWave
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Causal Liénard–Wiechert Potentials of Subsonic Moving Point Sources

This module constructs the velocity-clamped $C^1$ interval extension `tangentExtendIcc`, the causal
moving point-source impulse `movingPointSourceImpulse` representing $\lambda H(t)\delta(x - b(t))$
on `Spacetime 3`, and the causal Liénard–Wiechert scalar field `lienardWiechertFun` and distribution
`lienardWiechertDist` radiated by a subsonic point source at wave speed $c > 0$. We establish
retarded-to-instantaneous distance comparability, local $L^1$ and $L^2$ integrability, continuity
of $t \mapsto \phi_{c,\lambda,b}(\cdot, t)$ into $L^2(K)$ on compact $K \subseteq \mathbb{R}^3$,
classical $C^1$ regularity off the wavefront and worldline contrasted with the spherical wavefront
jump at $t = \|x - b(0)\| / c$, and $\square_c \Phi_{c,\lambda,b} = \lambda H(t)\delta(x - b(t))$
with global and local-in-time causal uniqueness.

## Main declarations

* `LienardWiechert.tangentExtendIcc`, `LienardWiechert.eqOn_tangentExtendIcc`,
  `LienardWiechert.hasDerivAt_tangentExtendIcc_of_mem_Icc`,
  `LienardWiechert.contDiff_one_tangentExtendIcc`, `LienardWiechert.norm_deriv_tangentExtendIcc_le`,
  `LienardWiechert.lipschitzWith_tangentExtendIcc`,
  `LienardWiechert.dopplerFactor_tangentExtendIcc_eq_within`,
  `LienardWiechert.retardedTime_tangentExtendIcc_eq_clampIcc`.
* `LienardWiechert.movingPointSourceImpulse`, `LienardWiechert.lienardWiechertFun`,
  `LienardWiechert.lienardWiechertFun_const_one`, `LienardWiechert.lienardWiechertDist`.
* `LienardWiechert.norm_sub_retardedTime_ge`, `LienardWiechert.norm_sub_retardedTime_le`,
  `LienardWiechert.abs_lienardWiechertFun_le`,
  `LienardWiechert.locallyIntegrable_lienardWiechertFun`,
  `LienardWiechert.memLp_two_lienardWiechertFun_of_isCompact`,
  `LienardWiechert.continuous_timeSlice_memLp_two`,
  `LienardWiechert.isVanishingOn_lienardWiechertDist_lt_zero`,
  `LienardWiechert.contDiffOn_lienardWiechertFun`,
  `LienardWiechert.contDiffOn_lienardWiechertFun_tangentExtendIcc`,
  `LienardWiechert.not_continuousAt_lienardWiechertFun_wavefront`.
* `LienardWiechert.waveOpDist_lienardWiechertDist`,
  `LienardWiechert.eq_lienardWiechertDist_of_waveOpDist_eq`,
  `LienardWiechert.existsUnique_waveOpDist_eq_movingPointSourceImpulse`,
  `LienardWiechert.isVanishingOn_sub_lienardWiechertDist_of_waveOpDist`.

## References

* Hanin Al Jebawy, Abdellatif El Badia, Faouzi Triki, *Inverse moving point source problem for
  the wave equation*, arXiv:2203.07164 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Distribution Filter Function InnerProductSpace Laplacian LineDeriv
  MeasureTheory Metric PaperLib Set TauCeti TopologicalSpace Topology WithLp
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal NNReal RealInnerProductSpace

namespace LienardWiechert

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Velocity-clamped $C^1$ interval extension (`tangentExtendIcc`) -/

section TangentExtendNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Velocity-clamped $C^1$ tangent extension of `γ : ℝ → E` from `[a, b_hi]` to `ℝ`. -/
def tangentExtendIcc (a b_hi : ℝ) (γ : ℝ → E) (s : ℝ) : E :=
  if s < a then γ a + (s - a) • derivWithin γ (Set.Icc a b_hi) a
  else if b_hi < s then γ b_hi + (s - b_hi) • derivWithin γ (Set.Icc a b_hi) b_hi else γ s

theorem tangentExtendIcc_def (a b_hi : ℝ) (γ : ℝ → E) :
    tangentExtendIcc a b_hi γ = fun s ↦
      if s < a then γ a + (s - a) • derivWithin γ (Set.Icc a b_hi) a
      else if b_hi < s then γ b_hi + (s - b_hi) • derivWithin γ (Set.Icc a b_hi) b_hi else γ s := by
  rfl

@[grind =]
theorem tangentExtendIcc_apply (a b_hi : ℝ) (γ : ℝ → E) (s : ℝ) :
    tangentExtendIcc a b_hi γ s =
      if s < a then γ a + (s - a) • derivWithin γ (Set.Icc a b_hi) a
      else if b_hi < s then γ b_hi + (s - b_hi) • derivWithin γ (Set.Icc a b_hi) b_hi else γ s := by
  rfl

/-- `tangentExtendIcc a b_hi γ` agrees with `γ` on `Set.Icc a b_hi`. -/
theorem eqOn_tangentExtendIcc (a b_hi : ℝ) (γ : ℝ → E) :
    Set.EqOn (tangentExtendIcc a b_hi γ) γ (Set.Icc a b_hi) := fun s hs ↦ by
  rw [tangentExtendIcc_apply]; split_ifs with h1 h2
  · exact absurd h1 (not_lt.mpr hs.1)
  · exact absurd h2 (not_lt.mpr hs.2)
  · rfl

private lemma hasDerivAt_affine_ray (y v : E) (a s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ y + (u - a) • v) v s := by
  simpa using ((hasDerivAt_id s).sub_const a).smul_const v |>.const_add y

private lemma hasDerivAt_tangentExtendIcc {a b_hi : ℝ} {γ : ℝ → E} (hab : a < b_hi)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi)) (s : ℝ) :
    HasDerivAt (tangentExtendIcc a b_hi γ)
      (clampIcc a b_hi (derivWithin γ (Set.Icc a b_hi)) s) s := by
  set I := Set.Icc a b_hi; set v := derivWithin γ I
  have hdiff := hγ.differentiableOn one_ne_zero
  have ha_mem : a ∈ I := ⟨le_rfl, hab.le⟩; have hb_mem : b_hi ∈ I := ⟨hab.le, le_rfl⟩
  rcases lt_trichotomy a s with has | rfl | hsa
  · rcases lt_trichotomy b_hi s with hbs | rfl | hsb
    · rw [clampIcc_apply, min_eq_left hbs.le, max_eq_right hab.le]
      refine (hasDerivAt_affine_ray (γ b_hi) (v b_hi) b_hi s).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hbs] with u (hu : b_hi < u)
      rw [tangentExtendIcc_apply]; simp [not_lt.mpr (hab.trans hu).le, hu, v, I]
    · rw [eqOn_clampIcc a b_hi v hb_mem]
      have hl : HasDerivWithinAt (tangentExtendIcc a b_hi γ) (v b_hi) I b_hi :=
        (hdiff b_hi hb_mem).hasDerivWithinAt.congr (eqOn_tangentExtendIcc a b_hi γ)
          (eqOn_tangentExtendIcc a b_hi γ hb_mem)
      have hr : HasDerivWithinAt (tangentExtendIcc a b_hi γ) (v b_hi) (Set.Ici b_hi) b_hi :=
        (hasDerivAt_affine_ray (γ b_hi) (v b_hi) b_hi b_hi).hasDerivWithinAt.congr (fun u hu ↦ by
          rcases eq_or_lt_of_le hu with rfl | hlt
          · rw [eqOn_tangentExtendIcc a b_hi γ hb_mem, sub_self, zero_smul, add_zero]
          · rw [tangentExtendIcc_apply]; simp [not_lt.mpr (hab.trans hlt).le, hlt, v, I])
          (by rw [eqOn_tangentExtendIcc a b_hi γ hb_mem, sub_self, zero_smul, add_zero])
      exact (hl.union hr).hasDerivAt <| Filter.mem_of_superset (isOpen_Ioi.mem_nhds hab)
        fun u (hu : a < u) ↦ (le_total u b_hi).imp (fun hus ↦ ⟨hu.le, hus⟩) id
    · rw [eqOn_clampIcc a b_hi v ⟨has.le, hsb.le⟩]
      exact ((hdiff s ⟨has.le, hsb.le⟩).hasDerivWithinAt.congr (eqOn_tangentExtendIcc a b_hi γ)
        (eqOn_tangentExtendIcc a b_hi γ ⟨has.le, hsb.le⟩)).hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨has, hsb⟩) Set.Ioo_subset_Icc_self)
  · rw [eqOn_clampIcc a b_hi v ha_mem]
    have hl : HasDerivWithinAt (tangentExtendIcc a b_hi γ) (v a) (Set.Iic a) a :=
      (hasDerivAt_affine_ray (γ a) (v a) a a).hasDerivWithinAt.congr (fun u hu ↦ by
        rcases eq_or_lt_of_le hu with rfl | hlt
        · rw [eqOn_tangentExtendIcc u b_hi γ ha_mem, sub_self, zero_smul, add_zero]
        · rw [tangentExtendIcc_apply]; simp [hlt, v, I])
        (by rw [eqOn_tangentExtendIcc a b_hi γ ha_mem, sub_self, zero_smul, add_zero])
    have hr : HasDerivWithinAt (tangentExtendIcc a b_hi γ) (v a) I a :=
      (hdiff a ha_mem).hasDerivWithinAt.congr (eqOn_tangentExtendIcc a b_hi γ)
        (eqOn_tangentExtendIcc a b_hi γ ha_mem)
    exact (hl.union hr).hasDerivAt <| Filter.mem_of_superset (isOpen_Iio.mem_nhds hab)
      fun u (hu : u < b_hi) ↦ (le_total u a).imp id fun hau ↦ ⟨hau, hu.le⟩
  · rw [clampIcc_apply, min_eq_right (hsa.trans hab).le, max_eq_left hsa.le]
    refine (hasDerivAt_affine_ray (γ a) (v a) a s).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hsa] with u (hu : u < a)
    rw [tangentExtendIcc_apply]; simp [hu, v, I]

/-- On `Set.Icc a b_hi` (including endpoints), `tangentExtendIcc a b_hi γ` has global derivative
`derivWithin γ (Set.Icc a b_hi) s`. -/
theorem hasDerivAt_tangentExtendIcc_of_mem_Icc {a b_hi : ℝ} {γ : ℝ → E} (hab : a < b_hi)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi)) {s : ℝ} (hs : s ∈ Set.Icc a b_hi) :
    HasDerivAt (tangentExtendIcc a b_hi γ) (derivWithin γ (Set.Icc a b_hi) s) s := by
  simpa only [eqOn_clampIcc a b_hi (derivWithin γ (Set.Icc a b_hi)) hs] using
    hasDerivAt_tangentExtendIcc hab hγ s

/-- On `Set.Icc a b_hi` (including endpoints), `deriv (tangentExtendIcc a b_hi γ)` agrees with
`derivWithin γ (Set.Icc a b_hi)`. -/
theorem deriv_tangentExtendIcc_of_mem_Icc {a b_hi : ℝ} {γ : ℝ → E} (hab : a < b_hi)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi)) {s : ℝ} (hs : s ∈ Set.Icc a b_hi) :
    deriv (tangentExtendIcc a b_hi γ) s = derivWithin γ (Set.Icc a b_hi) s :=
  (hasDerivAt_tangentExtendIcc_of_mem_Icc hab hγ hs).deriv

/-- Global $C^1$ regularity of `tangentExtendIcc a b_hi γ` on `ℝ`. -/
theorem contDiff_one_tangentExtendIcc {a b_hi : ℝ} {γ : ℝ → E} (hab : a < b_hi)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi)) : ContDiff ℝ 1 (tangentExtendIcc a b_hi γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_tangentExtendIcc hab hγ s).differentiableAt, ?_⟩
  rw [funext fun s ↦ (hasDerivAt_tangentExtendIcc hab hγ s).deriv, clampIcc_def]
  exact (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun s ↦
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩

/-- Global uniform velocity bound `‖deriv (tangentExtendIcc a b_hi γ) s‖ ≤ c₀` across `ℝ`. -/
theorem norm_deriv_tangentExtendIcc_le {a b_hi c₀ : ℝ} {γ : ℝ → E} (hab : a < b_hi)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi))
    (hderiv : ∀ s ∈ Set.Icc a b_hi, ‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀) (s : ℝ) :
    ‖deriv (tangentExtendIcc a b_hi γ) s‖ ≤ c₀ := by
  rw [(hasDerivAt_tangentExtendIcc hab hγ s).deriv]
  exact clampIcc_mem (D := {w : E | ‖w‖ ≤ c₀}) hab.le hderiv s

/-- Global `c₀`-Lipschitz continuity of `tangentExtendIcc a b_hi γ` on `ℝ`. -/
theorem lipschitzWith_tangentExtendIcc {a b_hi c₀ : ℝ} {γ : ℝ → E} (hab : a < b_hi) (hc₀ : 0 ≤ c₀)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi))
    (hderiv : ∀ s ∈ Set.Icc a b_hi, ‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀) :
    LipschitzWith ⟨c₀, hc₀⟩ (tangentExtendIcc a b_hi γ) :=
  lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_tangentExtendIcc hab hγ s).differentiableAt)
    fun s ↦ NNReal.coe_le_coe.mp <| by
      rw [coe_nnNorm]; exact norm_deriv_tangentExtendIcc_le hab hγ hderiv s

/-- Agreement of `retardedTime` between `tangentExtendIcc a b_hi γ` and `clampIcc a b_hi γ` on
`Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)`. -/
theorem retardedTime_tangentExtendIcc_eq_clampIcc {a b_hi c c₀ : ℝ} {γ : ℝ → E} {x : E} {t : ℝ}
    (hab : a < b_hi) (hc : 0 < c) (hc₀ : 0 ≤ c₀) (hc₀c : c₀ < c)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi))
    (hderiv : ∀ s ∈ Set.Icc a b_hi, ‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀)
    (ht : t ∈ Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)) :
    retardedTime c (tangentExtendIcc a b_hi γ) x t = retardedTime c (clampIcc a b_hi γ) x t := by
  have hb_cl := lipschitzWith_clampIcc hab.le hc₀ hγ hderiv
  exact retardedTime_congr_on hc hb_cl hc₀c (lipschitzWith_tangentExtendIcc hab hc₀ hγ hderiv) hc₀c
    (fun s hs ↦ (eqOn_clampIcc a b_hi γ hs).trans (eqOn_tangentExtendIcc a b_hi γ hs).symm)
    (retardedTime_clampIcc_mem_Icc hab.le hc hb_cl hc₀c ht)

/-- On `Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)`, the retarded time of
`tangentExtendIcc a b_hi γ` lies in `Set.Icc a b_hi`. -/
theorem retardedTime_tangentExtendIcc_mem_Icc {a b_hi c c₀ : ℝ} {γ : ℝ → E} {x : E} {t : ℝ}
    (hab : a < b_hi) (hc : 0 < c) (hc₀ : 0 ≤ c₀) (hc₀c : c₀ < c)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi))
    (hderiv : ∀ s ∈ Set.Icc a b_hi, ‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀)
    (ht : t ∈ Set.Icc (arrivalTimeMap c γ x a) (arrivalTimeMap c γ x b_hi)) :
    retardedTime c (tangentExtendIcc a b_hi γ) x t ∈ Set.Icc a b_hi := by
  rw [retardedTime_tangentExtendIcc_eq_clampIcc hab hc hc₀ hc₀c hγ hderiv ht]
  exact retardedTime_clampIcc_mem_Icc hab.le hc
    (lipschitzWith_clampIcc hab.le hc₀ hγ hderiv) hc₀c ht

/-- Before `‖x - γ 0‖ / c`, `retardedTime c (tangentExtendIcc 0 S γ) x t < 0` (`0 < S`). -/
theorem retardedTime_tangentExtendIcc_neg_of_lt {S c c₀ : ℝ} {γ : ℝ → E} {x : E} {t : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hc₀ : 0 ≤ c₀) (hc₀c : c₀ < c) (hγ : ContDiffOn ℝ 1 γ (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin γ (Set.Icc 0 S) s‖ ≤ c₀) (ht : t < ‖x - γ 0‖ / c) :
    retardedTime c (tangentExtendIcc 0 S γ) x t < 0 := by
  rwa [retardedTime_neg_iff hc (lipschitzWith_tangentExtendIcc hS hc₀ hγ hderiv) hc₀c,
    eqOn_tangentExtendIcc 0 S γ ⟨le_rfl, hS.le⟩]

end TangentExtendNormedSpace

section TangentExtendInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On `Set.Icc a b_hi`, `dopplerFactor` of `tangentExtendIcc a b_hi γ` equals
`dopplerFactorWithin c γ (Set.Icc a b_hi)`. -/
theorem dopplerFactor_tangentExtendIcc_eq_within {a b_hi : ℝ} (c : ℝ) {γ : ℝ → E} (hab : a < b_hi)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b_hi)) (x : E) {s : ℝ} (hs : s ∈ Set.Icc a b_hi) :
    dopplerFactor c (tangentExtendIcc a b_hi γ) x s =
      dopplerFactorWithin c γ (Set.Icc a b_hi) x s := by
  rw [dopplerFactor_apply, dopplerFactorWithin_apply,
    deriv_tangentExtendIcc_of_mem_Icc hab hγ hs, eqOn_tangentExtendIcc a b_hi γ hs]

end TangentExtendInnerProduct

/-! ### Causal moving point-source impulse and Liénard–Wiechert potential -/

section PotentialDefs

/-- The causal moving point-source impulse distribution $\lambda H(t)\delta(x - b(t))$ on
`Spacetime 3`, evaluating to `((lam * ∫ t in Set.Ici 0, φ (toLp 2 (b t, t)) : ℝ) : ℂ)` when `b` is
continuous (and `0` otherwise). -/
def movingPointSourceImpulse (lam : ℝ) (b : ℝ → E3) : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ) := by
  classical exact if Continuous b then
    (Distribution.ofFun (⊤ : Opens (Spacetime 3)) (fun _ ↦ (lam : ℂ))
      (Measure.map (fun t : ℝ ↦ toLp 2 (b t, t)) (volume.restrict (Set.Ici (0 : ℝ)))) ⊤)
  else 0

private lemma locallyIntegrableOn_worldline_pushforward (lam : ℝ) {b : ℝ → E3} (hb : Continuous b) :
    LocallyIntegrableOn (fun _ : Spacetime 3 ↦ (lam : ℂ)) (⊤ : Opens (Spacetime 3))
      (Measure.map (fun t : ℝ ↦ toLp 2 (b t, t)) (volume.restrict (Set.Ici (0 : ℝ)))) := by
  have hγ : Measurable (fun t : ℝ ↦ toLp 2 (b t, t)) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
      (hb.prodMk continuous_id)).measurable
  rw [show ((⊤ : Opens (Spacetime 3)) : Set (Spacetime 3)) = Set.univ from rfl,
    locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK; obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : Spacetime 3)
  refine integrableOn_const (hs := ?_); rw [Measure.map_apply hγ hK.isClosed.measurableSet]
  have hpre : (fun t : ℝ ↦ toLp 2 (b t, t)) ⁻¹' K ⊆ Set.Icc (-max 0 B) (max 0 B) := fun t ht ↦ by
    have hsnd : |t| ≤ ‖(toLp 2 (b t, t) : Spacetime 3)‖ := by
      simpa [Real.norm_eq_abs] using @WithLp.norm_snd_le (2 : ℝ≥0∞) E3 ℝ _ _ _ (toLp 2 (b t, t))
    exact abs_le.mp <| hsnd.trans ((mem_closedBall_zero_iff.mp (hB ht)).trans (le_max_right 0 B))
  exact ((Measure.restrict_apply_le _ _).trans (measure_mono hpre) |>.trans_lt
    isCompact_Icc.measure_lt_top).ne

/-- Evaluation of `movingPointSourceImpulse lam b` for a continuous trajectory `b`. -/
theorem movingPointSourceImpulse_apply_of_continuous {b : ℝ → E3} (hb : Continuous b) (lam : ℝ)
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) : movingPointSourceImpulse lam b φ =
      ((lam * ∫ t in Set.Ici (0 : ℝ), φ (toLp 2 (b t, t)) : ℝ) : ℂ) := by
  have hγ : Continuous (fun t : ℝ ↦ toLp 2 (b t, t)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp (hb.prodMk continuous_id)
  have hsmul_c : Continuous (fun x : Spacetime 3 ↦ φ x • (lam : ℂ)) :=
    φ.contDiff.continuous.smul continuous_const
  classical rw [movingPointSourceImpulse]; split_ifs
  rw [Distribution.ofFun_apply (locallyIntegrableOn_worldline_pushforward lam hb),
    integral_map hγ.measurable.aemeasurable hsmul_c.aestronglyMeasurable]
  simp_rw [show ∀ t : ℝ, φ (toLp 2 (b t, t)) • (lam : ℂ) = ((lam * φ (toLp 2 (b t, t)) : ℝ) : ℂ)
    from fun t ↦ by simp [Complex.real_smul, mul_comm]]
  have hcast : (∫ t in Set.Ici (0 : ℝ), ((lam * φ (toLp 2 (b t, t)) : ℝ) : ℂ)) =
      ((∫ t in Set.Ici (0 : ℝ), lam * φ (toLp 2 (b t, t)) : ℝ) : ℂ) := integral_ofReal
  rw [hcast, integral_const_mul]

/-- Fallback value of `movingPointSourceImpulse lam b` when `b` is not continuous. -/
theorem movingPointSourceImpulse_of_not_continuous {b : ℝ → E3} (hb : ¬Continuous b) (lam : ℝ) :
    movingPointSourceImpulse lam b = 0 := by
  classical rw [movingPointSourceImpulse]; split_ifs; rfl

/-- Pointwise evaluation of `movingPointSourceImpulse lam b` on any real test function `φ`. -/
theorem movingPointSourceImpulse_def (lam : ℝ) (b : ℝ → E3)
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    movingPointSourceImpulse lam b φ = @ite ℂ (Continuous b) (Classical.propDecidable _)
      ((lam * ∫ t in Set.Ici (0 : ℝ), φ (toLp 2 (b t, t)) : ℝ) : ℂ) 0 := by
  by_cases hb : Continuous b
  · simp [hb, movingPointSourceImpulse_apply_of_continuous hb]
  · simp [hb, movingPointSourceImpulse_of_not_continuous hb]

/-- Static benchmark:
`movingPointSourceImpulse (4π) (fun _ ↦ p) = (4π : ℂ) • pointSourceImpulse p`. -/
@[simp]
theorem movingPointSourceImpulse_const_four_pi (p : E3) :
    movingPointSourceImpulse (4 * Real.pi) (fun _ ↦ p) =
      ((4 * Real.pi : ℝ) : ℂ) • pointSourceImpulse p := by
  ext φ
  rw [movingPointSourceImpulse_apply_of_continuous continuous_const, smul_apply,
    pointSourceImpulse_apply, smul_eq_mul]
  have hcast : (∫ t in Set.Ici (0 : ℝ), (φ (toLp 2 (p, t)) : ℂ)) =
      ((∫ t in Set.Ici (0 : ℝ), φ (toLp 2 (p, t)) : ℝ) : ℂ) := integral_ofReal
  rw [hcast, ← Complex.ofReal_mul]

/-- The causal moving point-source impulse vanishes on the strict past `{z | z.snd < 0}`. -/
theorem isVanishingOn_movingPointSourceImpulse_lt_zero (lam : ℝ) (b : ℝ → E3) :
    IsVanishingOn (movingPointSourceImpulse lam b) {z : Spacetime 3 | z.snd < 0} := by
  by_cases hb : Continuous b
  · intro φ hφ; rw [movingPointSourceImpulse_apply_of_continuous hb]
    have h0 : ∫ t in Set.Ici (0 : ℝ), φ (toLp 2 (b t, t)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 ≤ t) ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ (hφ hmem).not_ge ht
    rw [h0, mul_zero, Complex.ofReal_zero]
  · rw [movingPointSourceImpulse_of_not_continuous hb]; exact fun _ _ ↦ rfl

/-- The causal Liénard–Wiechert scalar field on `Spacetime 3`. -/
def lienardWiechertFun (c lam : ℝ) (b : ℝ → E3) (z : Spacetime 3) : ℝ :=
  if 0 ≤ retardedTime c b z.fst z.snd then
    (lam / (4 * Real.pi)) / (‖z.fst - b (retardedTime c b z.fst z.snd)‖ *
      dopplerFactor c b z.fst (retardedTime c b z.fst z.snd)) else 0

theorem lienardWiechertFun_def (c lam : ℝ) (b : ℝ → E3) :
    lienardWiechertFun c lam b = fun z ↦ if 0 ≤ retardedTime c b z.fst z.snd then
      (lam / (4 * Real.pi)) / (‖z.fst - b (retardedTime c b z.fst z.snd)‖ *
        dopplerFactor c b z.fst (retardedTime c b z.fst z.snd)) else 0 := by rfl

@[grind =]
theorem lienardWiechertFun_apply (c lam : ℝ) (b : ℝ → E3) (z : Spacetime 3) :
    lienardWiechertFun c lam b z = if 0 ≤ retardedTime c b z.fst z.snd then
      (lam / (4 * Real.pi)) / (‖z.fst - b (retardedTime c b z.fst z.snd)‖ *
        dopplerFactor c b z.fst (retardedTime c b z.fst z.snd)) else 0 := by rfl

/-- Static unit-speed benchmark: `lienardWiechertFun 1 (4π) (fun _ ↦ p) = euclPointSourceFun p`. -/
@[simp]
theorem lienardWiechertFun_const_one (p : E3) :
    lienardWiechertFun 1 (4 * Real.pi) (fun _ ↦ p) = euclPointSourceFun p := by
  ext z; have hb : LipschitzWith 0 (fun _ : ℝ ↦ p) := LipschitzWith.const p
  have hr : retardedTime 1 (fun _ ↦ p) z.fst z.snd = z.snd - ‖z.fst - p‖ := by
    simpa [div_one] using retardedTime_eq_sub_norm_div zero_lt_one hb zero_lt_one z.fst z.snd
  have hκ : dopplerFactor 1 (fun _ ↦ p) z.fst (z.snd - ‖z.fst - p‖) = 1 := by
    rw [dopplerFactor_apply, deriv_const, inner_zero_left, zero_div, sub_zero]
  rw [lienardWiechertFun_apply, euclPointSourceFun_apply, hr, hκ, mul_one,
    div_self (by positivity : 4 * Real.pi ≠ 0), one_div]
  by_cases h : ‖z.fst - p‖ ≤ z.snd <;> simp [h, sub_nonneg]

/-- The causal Liénard–Wiechert distribution on `Spacetime 3` induced by `lienardWiechertFun`. -/
def lienardWiechertDist (c lam : ℝ) (b : ℝ → E3) : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ) :=
  Distribution.ofFun (⊤ : Opens (Spacetime 3))
    (fun z ↦ (lienardWiechertFun c lam b z : ℂ)) MeasureTheory.volume ⊤

theorem lienardWiechertDist_def (c lam : ℝ) (b : ℝ → E3) :
    lienardWiechertDist c lam b = Distribution.ofFun (⊤ : Opens (Spacetime 3))
      (fun z ↦ (lienardWiechertFun c lam b z : ℂ)) MeasureTheory.volume ⊤ := by rfl

/-- Static benchmark: `lienardWiechertDist 1 (4π) (fun _ ↦ p) = euclPointSourceDist p`. -/
@[simp]
theorem lienardWiechertDist_const_one (p : E3) :
    lienardWiechertDist 1 (4 * Real.pi) (fun _ ↦ p) = euclPointSourceDist p := by
  rw [lienardWiechertDist_def, lienardWiechertFun_const_one, euclPointSourceDist_def]

end PotentialDefs

/-! ### Distance comparability, integrability, $L^2_{\mathrm{loc}}$ continuity, wavefront jump -/

section DistanceComparability

variable {E : Type*} [NormedAddCommGroup E] {c : ℝ} {K : ℝ≥0} {b : ℝ → E}

private lemma norm_trajectory_sub_retardedTime_le (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (x : E) (t : ℝ) :
    ‖b t - b (retardedTime c b x t)‖ ≤ ((K : ℝ) / c) * ‖x - b (retardedTime c b x t)‖ := by
  set r := retardedTime c b x t; have hr : r ≤ t := retardedTime_le_self hc hb hKc x t
  calc
    ‖b t - b r‖ ≤ (K : ℝ) * dist t r := by rw [← dist_eq_norm]; exact hb.dist_le_mul t r
    _ = ((K : ℝ) / c) * (c * (t - r)) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr)]; field_simp [hc.ne']
    _ = ((K : ℝ) / c) * ‖x - b r‖ := by rw [norm_sub_eq_mul_sub_retardedTime hc hb hKc x t]

/-- Lower retarded-to-instantaneous distance comparability. -/
theorem norm_sub_retardedTime_ge (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (t : ℝ) : (1 + (K : ℝ) / c)⁻¹ * ‖x - b t‖ ≤ ‖x - b (retardedTime c b x t)‖ := by
  set r := retardedTime c b x t; refine (inv_mul_le_iff₀ (by positivity)).mpr ?_
  calc
    ‖x - b t‖ = ‖(x - b r) - (b t - b r)‖ := by congr 1; abel
    _ ≤ ‖x - b r‖ + ((K : ℝ) / c) * ‖x - b r‖ := (norm_sub_le _ _).trans
      (add_le_add_right (norm_trajectory_sub_retardedTime_le hc hb hKc x t) _)
    _ = (1 + (K : ℝ) / c) * ‖x - b r‖ := by ring

/-- Upper retarded-to-instantaneous distance comparability. -/
theorem norm_sub_retardedTime_le (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (x : E) (t : ℝ) : ‖x - b (retardedTime c b x t)‖ ≤ (1 - (K : ℝ) / c)⁻¹ * ‖x - b t‖ := by
  set r := retardedTime c b x t
  have htri : ‖x - b r‖ ≤ ‖x - b t‖ + ((K : ℝ) / c) * ‖x - b r‖ :=
    (by congr 1; abel : ‖x - b r‖ = ‖(x - b t) + (b t - b r)‖).trans_le <| (norm_add_le _ _).trans
      (add_le_add_right (norm_trajectory_sub_retardedTime_le hc hb hKc x t) _)
  exact (le_inv_mul_iff₀ (sub_pos.mpr ((div_lt_one hc).mpr hKc))).mpr (by linarith)

end DistanceComparability

section PotentialRegularity

variable {c : ℝ} {K : ℝ≥0} {b : ℝ → E3}

/-- Instantaneous Coulomb domination of `lienardWiechertFun`. -/
theorem abs_lienardWiechertFun_le (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (lam : ℝ) (z : Spacetime 3) :
    |lienardWiechertFun c lam b z| ≤
      (|lam| / (4 * Real.pi)) * ((1 + (K : ℝ) / c) / (1 - (K : ℝ) / c)) * ‖z.fst - b z.snd‖⁻¹ := by
  set x := z.fst; set t := z.snd; set r := retardedTime c b x t
  have h1sub : 0 < 1 - (K : ℝ) / c := sub_pos.mpr ((div_lt_one hc).mpr hKc)
  have h1add : 0 < 1 + (K : ℝ) / c := by positivity
  have hκ_ge := dopplerFactor_ge_of_norm_deriv_le (x := x) (r := r) hc
    (norm_deriv_le_of_lipschitz hb)
  have hκ_pos : 0 < dopplerFactor c b x r := h1sub.trans_le hκ_ge
  rw [lienardWiechertFun_apply]; split_ifs with hr0
  · rcases eq_or_ne x (b t) with hxt | hxt
    · have hxr : x = b r := (eq_worldline_retardedTime_iff hc hb hKc).mpr hxt
      change |(lam / (4 * Real.pi)) / (‖x - b r‖ * dopplerFactor c b x r)| ≤
        (|lam| / (4 * Real.pi)) * ((1 + (K : ℝ) / c) / (1 - (K : ℝ) / c)) * ‖x - b t‖⁻¹
      rw [norm_eq_zero.mpr (sub_eq_zero.mpr hxr), norm_eq_zero.mpr (sub_eq_zero.mpr hxt)]; simp
    · have hge := norm_sub_retardedTime_ge hc hb hKc x t
      have hlo_pos := mul_pos (inv_pos.mpr h1add) (norm_pos_iff.mpr (sub_ne_zero.mpr hxt))
      have hinv_norm : ‖x - b r‖⁻¹ ≤ (1 + (K : ℝ) / c) * ‖x - b t‖⁻¹ :=
        (inv_anti₀ hlo_pos hge).trans_eq (by rw [mul_inv, inv_inv])
      rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi),
        abs_of_pos (mul_pos (hlo_pos.trans_le hge) hκ_pos), div_eq_mul_inv (_ / _), mul_inv]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hinv_norm (inv_anti₀ h1sub hκ_ge)
        (inv_nonneg.mpr hκ_pos.le) (by positivity)) (by positivity)).trans_eq (by ring)
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg h1add.le h1sub.le))
      (inv_nonneg.mpr (norm_nonneg _))

private lemma measurable_lienardWiechertFun (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) :
    Measurable (lienardWiechertFun c lam b) := by
  have hr_cont := (continuous_retardedTime_uncurry hc hb hKc).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).continuous
  have hdisp : Continuous (fun z : Spacetime 3 ↦ z.fst - b (retardedTime c b z.fst z.snd)) :=
    (WithLp.fstL 2 ℝ E3 ℝ).continuous.sub (hb.continuous.comp hr_cont)
  have hκ_meas : Measurable
      (fun z : Spacetime 3 ↦ dopplerFactor c b z.fst (retardedTime c b z.fst z.snd)) := by
    rw [funext fun z : Spacetime 3 ↦ dopplerFactor_apply c b z.fst (retardedTime c b z.fst z.snd)]
    exact measurable_const.sub (((hb_c1.continuous_deriv_one.comp hr_cont).inner
      hdisp).measurable.div (continuous_const.mul hdisp.norm).measurable)
  rw [lienardWiechertFun_def]
  exact Measurable.ite (isClosed_le continuous_const hr_cont).measurableSet
    (measurable_const.div (hdisp.norm.measurable.mul hκ_meas)) measurable_const

private lemma integrableOn_ball_inv_pow (p : E3) {k : ℕ} (hk : k = 1 ∨ k = 2) {R : ℝ}
    (hR : 0 ≤ R) : IntegrableOn (fun x : E3 ↦ (‖x - p‖ ^ k)⁻¹) (ball p R) volume := by
  rcases eq_or_lt_of_le hR with rfl | _; · simp
  rw [integrableOn_fun_norm_sub_addHaar (f := fun y : ℝ ↦ (y ^ k)⁻¹), finrank_euclideanSpace_fin]
  rcases hk with rfl | rfl
  · refine (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioo
    change y = y ^ 2 * (y ^ 1)⁻¹; field_simp [hy.1.ne']
  · refine ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    change (1 : ℝ) = y ^ 2 * (y ^ 2)⁻¹; exact (mul_inv_cancel₀ (pow_ne_zero 2 hy.1.ne')).symm

private lemma setIntegral_ball_inv_pow_translate (p : E3) (k : ℕ) (R : ℝ) :
    ∫ x in ball p R, (‖x - p‖ ^ k)⁻¹ = ∫ y in ball (0 : E3) R, (‖y‖ ^ k)⁻¹ := by
  rw [← integral_indicator measurableSet_ball,
    show (ball p R).indicator (fun x : E3 ↦ (‖x - p‖ ^ k)⁻¹) =
      fun x ↦ (ball (0 : E3) R).indicator (fun y : E3 ↦ (‖y‖ ^ k)⁻¹) (x - p) from funext fun x ↦
        by simp [indicator, mem_ball, dist_eq_norm],
    integral_sub_right_eq_self, integral_indicator measurableSet_ball]

private lemma setIntegral_ball_inv_sq (p : E3) {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in ball p R, (‖x - p‖ ^ 2)⁻¹ = 4 * Real.pi * R := by
  rcases eq_or_lt_of_le hR with rfl | _; · simp
  rw [setIntegral_ball_inv_pow_translate p 2 R, setIntegral_ball_zero_eq_integral_Ioo
    ((integrableOn_ball_inv_pow 0 (Or.inr rfl) hR).congr_fun (fun y _ ↦ by simp)
      measurableSet_ball), finrank_euclideanSpace_fin]
  have hrad : EqOn (fun s : ℝ ↦ s ^ (3 - 1) • ∫ θ : sphere (0 : E3) 1, (‖s • (θ : E3)‖ ^ 2)⁻¹
      ∂(volume : Measure E3).toSphere) (fun _ ↦ 4 * Real.pi) (Ioo 0 R) := fun s hs ↦ by
    simp_rw [fun θ : sphere (0 : E3) 1 ↦ show ‖s • (θ : E3)‖ = s by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]]
    rw [integral_const, volume_toSphere_univ_of_finrank_three finrank_euclideanSpace_fin,
      smul_eq_mul, smul_eq_mul]; field_simp [hs.1.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hrad, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm]

private lemma integrableOn_box_trajectory_inv_pow (hb : LipschitzWith K b) {k : ℕ}
    (hk : k = 1 ∨ k = 2) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) :
    IntegrableOn (fun q : E3 × ℝ ↦ (‖q.1 - b q.2‖ ^ k)⁻¹)
      (closedBall (0 : E3) R ×ˢ Set.Icc (-M) M) (volume.prod volume) := by
  let S := closedBall (0 : E3) R; let T := Set.Icc (-M) M
  let R_big := R + ‖b 0‖ + (K : ℝ) * M + 1; have hRb : 0 ≤ R_big := by positivity
  have hsub : ∀ t ∈ T, S ⊆ ball (b t) R_big := fun t ht x hx ↦ by
    rw [mem_closedBall_zero_iff] at hx; rw [mem_ball, dist_eq_norm]
    have hbt : ‖b t‖ ≤ ‖b 0‖ + (K : ℝ) * M := by
      calc
        ‖b t‖ ≤ ‖b 0‖ + dist (b t) (b 0) := by
          rw [dist_eq_norm]; simpa using norm_add_le (b 0) (b t - b 0)
        _ ≤ ‖b 0‖ + (K : ℝ) * M := (add_le_add_right (hb.dist_le_mul t 0) _).trans <| by
          rw [Real.dist_eq, sub_zero]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (abs_le.mpr ht) K.coe_nonneg) _
    linarith [norm_sub_le x (b t)]
  rw [IntegrableOn, ← Measure.prod_restrict]
  have hsm : StronglyMeasurable (fun q : E3 × ℝ ↦ (‖q.1 - b q.2‖ ^ k)⁻¹) :=
    ((continuous_fst.sub (hb.continuous.comp continuous_snd)).norm.pow k).measurable.inv
      |>.stronglyMeasurable
  rw [integrable_prod_iff' hsm.aestronglyMeasurable]
  have : IsFiniteMeasure (volume.restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  refine ⟨?_, (integrable_const (∫ y in ball (0 : E3) R_big, (‖y‖ ^ k)⁻¹)).mono'
    hsm.norm.integral_prod_left'.aestronglyMeasurable ?_⟩
  · filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with t ht
    exact (integrableOn_ball_inv_pow (b t) hk hRb).mono_set (hsub t ht)
  · filter_upwards [ae_restrict_mem isClosed_Icc.measurableSet] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      setIntegral_congr_fun isClosed_closedBall.measurableSet fun x _ ↦
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)),
      ← setIntegral_ball_inv_pow_translate (b t) k R_big]
    exact setIntegral_mono_set (integrableOn_ball_inv_pow (b t) hk hRb)
      (ae_of_all _ fun x ↦ inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _))
      (Eventually.of_forall (hsub t ht))

private lemma integrableOn_pow_lienardWiechertFun (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {K_sp : Set (Spacetime 3)} (hK_sp : IsCompact K_sp) :
    IntegrableOn (fun z : Spacetime 3 ↦ |lienardWiechertFun c lam b z| ^ k) K_sp volume := by
  obtain ⟨B, hB⟩ := hK_sp.isBounded.subset_closedBall (0 : Spacetime 3)
  let M := max 0 B; have hM : 0 ≤ M := le_max_left _ _
  have hsub : K_sp ⊆ WithLp.ofLp ⁻¹' (closedBall (0 : E3) M ×ˢ Set.Icc (-M) M) := fun z hz ↦ by
    have hnorm : ‖z‖ ≤ M := (mem_closedBall_zero_iff.mp (hB hz)).trans (le_max_right 0 B)
    have hsnd : |z.snd| ≤ ‖z‖ := by
      simpa [Real.norm_eq_abs] using @WithLp.norm_snd_le (2 : ℝ≥0∞) E3 ℝ _ _ _ z
    exact ⟨mem_closedBall_zero_iff.mpr
      ((@WithLp.norm_fst_le (2 : ℝ≥0∞) E3 ℝ _ _ _ z).trans hnorm), abs_le.mp (hsnd.trans hnorm)⟩
  let C_lw : ℝ := (|lam| / (4 * Real.pi)) * ((1 + (K : ℝ) / c) / (1 - (K : ℝ) / c))
  let e : Spacetime 3 ≃ᵐ E3 × ℝ := (MeasurableEquiv.toLp 2 (E3 × ℝ)).symm
  have hbox : IntegrableOn (fun z : Spacetime 3 ↦ C_lw ^ k * (‖z.fst - b z.snd‖ ^ k)⁻¹)
      (WithLp.ofLp ⁻¹' (closedBall (0 : E3) M ×ˢ Set.Icc (-M) M)) volume :=
    ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E3 ℝ).integrableOn_comp_preimage
      e.measurableEmbedding).mpr
        ((integrableOn_box_trajectory_inv_pow hb hk hM hM).const_mul (C_lw ^ k))
  refine (hbox.mono_set hsub).mono'
    (((measurable_lienardWiechertFun hc hb hKc hb_c1 lam).norm.pow_const k).aestronglyMeasurable
      |>.restrict) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _), ← inv_pow, ← mul_pow C_lw]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_lienardWiechertFun_le hc hb hKc lam z) k

private lemma locallyIntegrable_lienardWiechertFun_real (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) :
    LocallyIntegrable (lienardWiechertFun c lam b) volume :=
  locallyIntegrable_iff.mpr fun _ hK_sp ↦
    (integrableOn_pow_lienardWiechertFun hc hb hKc hb_c1 lam (Or.inl rfl) hK_sp).mono'
      (measurable_lienardWiechertFun hc hb hKc hb_c1 lam).aestronglyMeasurable.restrict
      (Eventually.of_forall fun z ↦ by rw [pow_one, Real.norm_eq_abs])

/-- Local `L¹` integrability of `z ↦ (lienardWiechertFun c lam b z : ℂ)` on `Spacetime 3`. -/
theorem locallyIntegrable_lienardWiechertFun (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) :
    LocallyIntegrable (fun z : Spacetime 3 ↦ (lienardWiechertFun c lam b z : ℂ)) volume :=
  locallyIntegrable_iff.mpr fun _ hK_sp ↦ Complex.ofRealCLM.integrable_comp
    ((locallyIntegrable_lienardWiechertFun_real hc hb hKc hb_c1 lam).integrableOn_isCompact hK_sp)

/-- Evaluation of `lienardWiechertDist` against a real test function for a $C^1$ subsonic `b`. -/
theorem lienardWiechertDist_apply (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    lienardWiechertDist c lam b φ =
      ∫ z : Spacetime 3, (φ z : ℂ) * (lienardWiechertFun c lam b z : ℂ) := by
  rw [lienardWiechertDist_def, Distribution.ofFun_apply
    ((locallyIntegrable_lienardWiechertFun hc hb hKc hb_c1 lam).locallyIntegrableOn _)]
  simp [Complex.real_smul]

/-- Local `L²` integrability of `lienardWiechertFun` on every compact subset of `Spacetime 3`. -/
theorem memLp_two_lienardWiechertFun_of_isCompact (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) {K_sp : Set (Spacetime 3)}
    (hK_sp : IsCompact K_sp) :
    MemLp (fun z : Spacetime 3 ↦ (lienardWiechertFun c lam b z : ℂ)) 2 (volume.restrict K_sp) := by
  have hmeas : AEStronglyMeasurable (fun z : Spacetime 3 ↦ (lienardWiechertFun c lam b z : ℂ))
      volume := (Complex.continuous_ofReal.measurable.comp
        (measurable_lienardWiechertFun hc hb hKc hb_c1 lam)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas.restrict]
  exact (integrableOn_pow_lienardWiechertFun hc hb hKc hb_c1 lam (Or.inr rfl) hK_sp).congr_fun
    (fun z _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]) hK_sp.isClosed.measurableSet

/-- Spatial `L²` integrability of `x ↦ lienardWiechertFun c lam b (toLp 2 (x, t))` on compact sets
in `ℝ³`. -/
theorem memLp_two_timeSlice_lienardWiechertFun (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) {K_set : Set E3}
    (hK_set : IsCompact K_set) (t : ℝ) :
    MemLp (fun x ↦ lienardWiechertFun c lam b (toLp 2 (x, t))) 2 (volume.restrict K_set) := by
  have hslice_meas : Measurable (fun x : E3 ↦ lienardWiechertFun c lam b (toLp 2 (x, t))) :=
    (measurable_lienardWiechertFun hc hb hKc hb_c1 lam).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).measurable
  rw [memLp_two_iff_integrable_sq hslice_meas.aestronglyMeasurable]
  obtain ⟨R, hR_sub⟩ := hK_set.isBounded.subset_closedBall (b t)
  let R' := max 1 (R + 1)
  have hsub_ball : K_set ⊆ ball (b t) R' :=
    hR_sub.trans (closedBall_subset_ball (by dsimp [R']; linarith [le_max_right 1 (R + 1)]))
  let C_lw : ℝ := (|lam| / (4 * Real.pi)) * ((1 + (K : ℝ) / c) / (1 - (K : ℝ) / c))
  refine (IntegrableOn.mono_set ((integrableOn_ball_inv_pow (b t) (Or.inr rfl)
    (by positivity : 0 ≤ R')).const_mul (C_lw ^ 2)) hsub_ball).mono'
      (hslice_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hsq : |lienardWiechertFun c lam b (toLp 2 (x, t))| ^ 2 ≤ C_lw ^ 2 * (‖x - b t‖ ^ 2)⁻¹ := by
    have hpow := pow_le_pow_left₀ (abs_nonneg _)
      (abs_lienardWiechertFun_le hc hb hKc lam (toLp 2 (x, t))) 2
    simpa only [C_lw, WithLp.toLp_fst, WithLp.toLp_snd, mul_pow, inv_pow] using hpow
  rwa [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]

private lemma continuousAt_lienardWiechertQuot (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) {x : E3} {t₀ : ℝ}
    (hxr₀ : x ≠ b (retardedTime c b x t₀)) :
    ContinuousAt (fun t ↦ (lam / (4 * Real.pi)) /
      (‖x - b (retardedTime c b x t)‖ * dopplerFactor c b x (retardedTime c b x t))) t₀ := by
  have hr_cont : Continuous (retardedTime c b x) := continuous_retardedTime hc hb hKc x
  have hdisp_cont : Continuous (fun t ↦ x - b (retardedTime c b x t)) :=
    (continuous_const (y := x)).sub (hb.continuous.comp hr_cont)
  have hκ_cont : ContinuousAt (fun t ↦ dopplerFactor c b x (retardedTime c b x t)) t₀ := by
    rw [funext fun t ↦ dopplerFactor_apply c b x (retardedTime c b x t)]
    exact continuousAt_const.sub ((((hb_c1.continuous_deriv_one.comp hr_cont).inner
      hdisp_cont).continuousAt).div (continuous_const.mul hdisp_cont.norm).continuousAt
        (mul_ne_zero hc.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxr₀))))
  exact continuousAt_const.div (hdisp_cont.norm.continuousAt.mul hκ_cont)
    (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxr₀))
      (dopplerFactor_pos_of_norm_deriv_lt hc ((norm_deriv_le_of_lipschitz hb).trans_lt hKc)).ne')

private lemma continuousAt_lienardWiechertFun_timeSlice (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) {x : E3} {t₀ : ℝ}
    (hxt₀ : x ≠ b t₀) (hx_sph : x ∉ sphere (b 0) (c * t₀)) :
    ContinuousAt (fun t ↦ lienardWiechertFun c lam b (toLp 2 (x, t))) t₀ := by
  have hr_cont := continuous_retardedTime hc hb hKc x
  have hr0_ne : retardedTime c b x t₀ ≠ 0 := fun hr0 ↦ hx_sph <| by
    rw [mem_sphere, dist_eq_norm]; have heq := (eq_retardedTime_iff hc hb hKc).mp hr0.symm
    linarith [(div_eq_iff hc.ne').mp (by linarith : ‖x - b 0‖ / c = t₀)]
  rcases lt_or_gt_of_ne hr0_ne with hneg | hpos
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hr_cont continuous_const).mem_nhds hneg] with t (ht : _ < 0)
    rw [lienardWiechertFun_apply, WithLp.toLp_fst, WithLp.toLp_snd]; simp [not_le.mpr ht]
  · refine (continuousAt_lienardWiechertQuot hc hb hKc hb_c1 lam
      (mt (eq_worldline_retardedTime_iff hc hb hKc).mp hxt₀)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hr_cont).mem_nhds hpos] with t (ht : 0 < _)
    rw [lienardWiechertFun_apply, WithLp.toLp_fst, WithLp.toLp_snd]; simp [ht.le]

/-- Continuity in time into `L²(K_set)` for every compact `K_set ⊆ ℝ³`:
`eLpNorm (φ(·, t) - φ(·, t₀)) 2 (volume.restrict K_set) → 0` as `t → t₀`. -/
theorem continuous_timeSlice_memLp_two (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) {K_set : Set E3}
    (hK_set : IsCompact K_set) (t₀ : ℝ) :
    Tendsto (fun t ↦ eLpNorm
      (fun x ↦ lienardWiechertFun c lam b (toLp 2 (x, t)) -
        lienardWiechertFun c lam b (toLp 2 (x, t₀))) 2 (volume.restrict K_set)) (𝓝 t₀) (𝓝 0) := by
  let u : ℝ → E3 → ℝ := fun t x ↦ lienardWiechertFun c lam b (toLp 2 (x, t))
  change Tendsto (fun t ↦ eLpNorm (fun x ↦ u t x - u t₀ x) 2 (volume.restrict K_set)) (𝓝 t₀) (𝓝 0)
  let C_lw : ℝ := (|lam| / (4 * Real.pi)) * ((1 + (K : ℝ) / c) / (1 - (K : ℝ) / c))
  have hC_nonneg : 0 ≤ C_lw := mul_nonneg (by positivity)
    (div_nonneg (by positivity) (sub_nonneg.mpr ((div_lt_one hc).mpr hKc).le))
  have hdiff_memLp : ∀ t : ℝ, MemLp (fun x ↦ u t x - u t₀ x) 2 (volume.restrict K_set) := fun t ↦
    (memLp_two_timeSlice_lienardWiechertFun hc hb hKc hb_c1 lam hK_set t).sub
      (memLp_two_timeSlice_lienardWiechertFun hc hb hKc hb_c1 lam hK_set t₀)
  suffices hsq_tendsto : Tendsto (fun t ↦ ∫ x in K_set, (u t x - u t₀ x) ^ 2) (𝓝 t₀) (𝓝 0) by
    have hel_eq : ∀ t : ℝ, eLpNorm (fun x ↦ u t x - u t₀ x) 2 (volume.restrict K_set) =
        (ENNReal.ofReal (∫ x in K_set, (u t x - u t₀ x) ^ 2)) ^ (1 / (2 : ℝ)) := fun t ↦ by
      rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top
        (hdiff_memLp t).aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofNat,
        ofReal_integral_eq_lintegral_ofReal (hdiff_memLp t).integrable_sq
          (ae_of_all _ fun x ↦ sq_nonneg _)]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [hel_eq]; rw [← show (ENNReal.ofReal 0) ^ (1 / (2 : ℝ)) = 0 by
      rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]]
    exact (ENNReal.continuous_rpow_const.tendsto (ENNReal.ofReal 0)).comp
      (ENNReal.continuous_ofReal.tendsto 0 |>.comp hsq_tendsto)
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / (100 * Real.pi * (C_lw ^ 2 + 1)); have hδ : 0 < δ := by positivity
  let B : Set E3 := ball (b t₀) (2 * δ); let K_rem : Set E3 := K_set \ B
  have hK_rem_cpt : IsCompact K_rem := hK_set.diff isOpen_ball
  have hK_rem_meas : MeasurableSet K_rem := hK_rem_cpt.isClosed.measurableSet
  have hnear_b := hb.continuous.continuousAt.tendsto (ball_mem_nhds (b t₀) hδ)
  have hint_sq : ∀ t : ℝ, IntegrableOn (fun x ↦ (u t x - u t₀ x) ^ 2) K_set volume :=
    fun t ↦ (hdiff_memLp t).integrable_sq
  have hrem_tendsto : Tendsto (fun t ↦ ∫ x in K_rem, (u t x - u t₀ x) ^ 2) (𝓝 t₀) (𝓝 0) := by
    have : IsFiniteMeasure (volume.restrict K_rem) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK_rem_cpt.measure_lt_top⟩
    rw [show (0 : ℝ) = ∫ _ in K_rem, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : E3 ↦ 4 * C_lw ^ 2 * δ⁻¹ ^ 2)
      (Eventually.of_forall fun t ↦ ((hint_sq t).mono_set sdiff_subset).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [hnear_b] with t hbt; filter_upwards [ae_restrict_mem hK_rem_meas] with x hx
      have hx_out : 2 * δ ≤ ‖x - b t₀‖ := by simpa [B, mem_ball, dist_eq_norm, not_lt] using hx.2
      have hbt' : ‖b t - b t₀‖ < δ := by simpa [dist_eq_norm] using hbt
      have hx_bt : δ ≤ ‖x - b t‖ := by
        have htri : ‖x - b t₀‖ ≤ ‖x - b t‖ + ‖b t - b t₀‖ := by
          simpa using norm_add_le (x - b t) (b t - b t₀)
        linarith
      have hu_t : |u t x| ≤ C_lw * δ⁻¹ := (abs_lienardWiechertFun_le hc hb hKc lam (toLp 2 (x, t)))
        |>.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hδ (by simpa using hx_bt)) hC_nonneg)
      have hu_t0 : |u t₀ x| ≤ C_lw * δ⁻¹ :=
        (abs_lienardWiechertFun_le hc hb hKc lam (toLp 2 (x, t₀))).trans
          (mul_le_mul_of_nonneg_left (inv_anti₀ hδ (by change δ ≤ ‖x - b t₀‖; linarith)) hC_nonneg)
      have habs : |u t x - u t₀ x| ≤ 2 * (C_lw * δ⁻¹) := (abs_sub _ _).trans (by linarith)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    · filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp
        (Measure.addHaar_sphere volume (b 0) (c * t₀))), ae_restrict_mem hK_rem_meas]
        with x hxsph hx
      have hxt₀ : x ≠ b t₀ := fun heq ↦ by
        have hx_out : 2 * δ ≤ ‖x - b t₀‖ := by simpa [B, mem_ball, dist_eq_norm, not_lt] using hx.2
        rw [heq, sub_self, norm_zero] at hx_out; linarith
      have hsub_c : ContinuousAt (fun n ↦ (u n x - u t₀ x) ^ 2) t₀ :=
        ((continuousAt_lienardWiechertFun_timeSlice hc hb hKc hb_c1 lam hxt₀ hxsph).sub
          continuousAt_const).pow 2
      simpa [sub_self] using hsub_c.tendsto
  filter_upwards [hnear_b, (Metric.tendsto_nhds.mp hrem_tendsto) (ε / 2) (half_pos hε)]
    with t hbt hrem_lt
  have hball_sub_t : K_set ∩ B ⊆ ball (b t) (3 * δ) := fun x hx ↦ mem_ball.mpr <|
    (dist_triangle x (b t₀) (b t)).trans_lt
      ((add_lt_add hx.2 (by rwa [dist_comm])).trans_eq (by ring))
  have hball_est : ∫ x in K_set ∩ B, (u t x - u t₀ x) ^ 2 < ε / 2 := by
    have hpw : ∀ x : E3, (u t x - u t₀ x) ^ 2 ≤
        2 * C_lw ^ 2 * (‖x - b t‖ ^ 2)⁻¹ + 2 * C_lw ^ 2 * (‖x - b t₀‖ ^ 2)⁻¹ := fun x ↦ by
      have ht1 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_lienardWiechertFun_le hc hb hKc lam (toLp 2 (x, t))) 2
      have ht2 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_lienardWiechertFun_le hc hb hKc lam (toLp 2 (x, t₀))) 2
      rw [sq_abs, WithLp.toLp_fst, WithLp.toLp_snd, mul_pow C_lw, inv_pow] at ht1 ht2
      nlinarith [sq_nonneg (u t x + u t₀ x)]
    have h1 := integrableOn_ball_inv_pow (b t) (Or.inr rfl) (by positivity : 0 ≤ 3 * δ)
    have h2 := integrableOn_ball_inv_pow (b t₀) (Or.inr rfl) (by positivity : 0 ≤ 2 * δ)
    have hi1 : IntegrableOn (fun x ↦ 2 * C_lw ^ 2 * (‖x - b t‖ ^ 2)⁻¹) (K_set ∩ B) volume :=
      IntegrableOn.mono_set (h1.const_mul _) hball_sub_t
    have hi2 : IntegrableOn (fun x ↦ 2 * C_lw ^ 2 * (‖x - b t₀‖ ^ 2)⁻¹) (K_set ∩ B) volume :=
      IntegrableOn.mono_set (h2.const_mul _) inter_subset_right
    have hle1 := (integral_mono ((hint_sq t).mono_set inter_subset_left) (hi1.add hi2) hpw).trans_eq
      (integral_add hi1 hi2)
    have hb1 : ∫ x in K_set ∩ B, 2 * C_lw ^ 2 * (‖x - b t‖ ^ 2)⁻¹ ≤
        2 * C_lw ^ 2 * (4 * Real.pi * (3 * δ)) := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set h1
        (ae_of_all _ fun x ↦ inv_nonneg.mpr (sq_nonneg _))
        (Eventually.of_forall hball_sub_t)).trans_eq
          (setIntegral_ball_inv_sq (b t) (by positivity))) (by positivity)
    have hb2 : ∫ x in K_set ∩ B, 2 * C_lw ^ 2 * (‖x - b t₀‖ ^ 2)⁻¹ ≤
        2 * C_lw ^ 2 * (4 * Real.pi * (2 * δ)) := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set h2
        (ae_of_all _ fun x ↦ inv_nonneg.mpr (sq_nonneg _))
        (Eventually.of_forall inter_subset_right)).trans_eq
          (setIntegral_ball_inv_sq (b t₀) (by positivity))) (by positivity)
    have hval : 40 * Real.pi * (C_lw ^ 2 + 1) * δ = (2 / 5 : ℝ) * ε := by
      dsimp [δ]; field_simp [Real.pi_ne_zero]; ring
    nlinarith [Real.pi_pos, hδ]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg _)] at hrem_lt ⊢
  have hunion : ∫ x in K_set, (u t x - u t₀ x) ^ 2 =
      (∫ x in K_set ∩ B, (u t x - u t₀ x) ^ 2) + ∫ x in K_rem, (u t x - u t₀ x) ^ 2 := by
    conv_lhs => rw [(inter_union_sdiff K_set B).symm]
    exact setIntegral_union (disjoint_left.mpr fun x hx1 hx2 ↦ hx2.2 hx1.2) hK_rem_meas
      ((hint_sq t).mono_set inter_subset_left) ((hint_sq t).mono_set sdiff_subset)
  linarith

/-- Past vanishing of `lienardWiechertFun` before the initial wavefront `‖x - b 0‖ / c`. -/
theorem lienardWiechertFun_eq_zero_of_lt_wavefront (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (lam : ℝ) {z : Spacetime 3} (hz : z.snd < ‖z.fst - b 0‖ / c) :
    lienardWiechertFun c lam b z = 0 := by
  rw [lienardWiechertFun_apply]; simp [not_le.mpr ((retardedTime_neg_iff hc hb hKc).mpr hz)]

/-- Causal vanishing: `lienardWiechertDist c lam b` vanishes on `{z : Spacetime 3 | z.snd < 0}`. -/
theorem isVanishingOn_lienardWiechertDist_lt_zero (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (lam : ℝ) :
    IsVanishingOn (lienardWiechertDist c lam b) {z : Spacetime 3 | z.snd < 0} := by
  by_cases hloc : LocallyIntegrableOn (fun z : Spacetime 3 ↦ (lienardWiechertFun c lam b z : ℂ))
      (⊤ : Opens (Spacetime 3)) volume
  · intro φ hφ; rw [lienardWiechertDist_def, Distribution.ofFun_apply hloc]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ tsupport φ
    · simp [lienardWiechertFun_eq_zero_of_lt_wavefront hc hb hKc lam
        ((hφ hz).trans_le (div_nonneg (norm_nonneg _) hc.le))]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · rw [lienardWiechertDist_def, Distribution.ofFun_eq_zero hloc]; exact fun _ _ ↦ rfl

/-- Joint $C^1$ regularity of `lienardWiechertFun c lam b` off `{r = 0}` and `{x = b(r)}` when `b`
is $C^2$. -/
theorem contDiffOn_lienardWiechertFun (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (hb_c2 : ContDiff ℝ 2 b) (lam : ℝ) :
    ContDiffOn ℝ 1 (lienardWiechertFun c lam b)
      {z : Spacetime 3 |
        retardedTime c b z.fst z.snd ≠ 0 ∧ z.fst ≠ b (retardedTime c b z.fst z.snd)} := by
  have hb_c1 : ContDiff ℝ 1 b := hb_c2.of_le (by norm_num)
  have hr_cont := (continuous_retardedTime_uncurry hc hb hKc).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).continuous
  have hU_open := (isOpen_ne_worldline hc hb hKc).preimage
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).continuous
  intro z₀ hz₀; rcases lt_or_gt_of_ne hz₀.1 with hneg | hpos
  · have hO_neg : IsOpen {z : Spacetime 3 | retardedTime c b z.fst z.snd < 0} :=
      isOpen_lt hr_cont continuous_const
    refine ((contDiffOn_const (c := (0 : ℝ))).contDiffAt
      (hO_neg.mem_nhds hneg)).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [hO_neg.mem_nhds hneg] with z (hz : _ < 0)
    rw [lienardWiechertFun_apply]; simp [not_le.mpr hz]
  · set O_pos := {z : Spacetime 3 |
      0 < retardedTime c b z.fst z.snd ∧ z.fst ≠ b (retardedTime c b z.fst z.snd)}
    have hO_pos_open : IsOpen O_pos := (isOpen_lt continuous_const hr_cont).inter hU_open
    have hr_c1 : ContDiffOn ℝ 1 (fun z : Spacetime 3 ↦ retardedTime c b z.fst z.snd) O_pos :=
      (contDiffOn_retardedTime_uncurry hc hb hKc hb_c1).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).contDiff.contDiffOn fun z hz ↦ hz.2
    have hdisp_c1 := (WithLp.fstL 2 ℝ E3 ℝ).contDiff.contDiffOn.sub (hb_c1.comp_contDiffOn hr_c1)
    have hnorm_c1 := hdisp_c1.norm ℝ fun z hz ↦ sub_ne_zero.mpr hz.2
    have hnorm_ne : ∀ z ∈ O_pos, ‖z.fst - b (retardedTime c b z.fst z.snd)‖ ≠ 0 :=
      fun z hz ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2)
    have hκ_c1 : ContDiffOn ℝ 1
        (fun z : Spacetime 3 ↦ dopplerFactor c b z.fst (retardedTime c b z.fst z.snd)) O_pos := by
      rw [funext fun z : Spacetime 3 ↦ dopplerFactor_apply c b z.fst (retardedTime c b z.fst z.snd)]
      exact contDiffOn_const.sub (((hb_c2.deriv'.comp_contDiffOn hr_c1).inner ℝ hdisp_c1).div
        (contDiffOn_const.mul hnorm_c1) fun z hz ↦ mul_ne_zero hc.ne' (hnorm_ne z hz))
    have hquot := (contDiffOn_const (c := lam / (4 * Real.pi))).div (hnorm_c1.mul hκ_c1)
      fun z hz ↦ mul_ne_zero (hnorm_ne z hz)
        (dopplerFactor_pos_of_norm_deriv_lt hc ((norm_deriv_le_of_lipschitz hb).trans_lt hKc)).ne'
    refine (hquot.contDiffAt (hO_pos_open.mem_nhds ⟨hpos, hz₀.2⟩)).congr_of_eventuallyEq ?_
      |>.contDiffWithinAt
    filter_upwards [hO_pos_open.mem_nhds ⟨hpos, hz₀.2⟩] with z hz
    rw [lienardWiechertFun_apply]; simp [hz.1.le]

/-- Closed-interval $C^1$ regularity of `t ↦ lienardWiechertFun c lam (tangentExtendIcc 0 S γ)` on
`Set.Icc (‖x - γ 0‖ / c) (S + ‖x - γ S‖ / c)` for a $C^2$ subsonic curve `γ` avoiding `x`. -/
theorem contDiffOn_lienardWiechertFun_tangentExtendIcc {S c₀ : ℝ} {γ : ℝ → E3} {x : E3}
    (hS : 0 < S) (hc : 0 < c) (hc₀ : 0 ≤ c₀) (hc₀c : c₀ < c) (hγ : ContDiffOn ℝ 2 γ (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin γ (Set.Icc 0 S) s‖ ≤ c₀)
    (hx : ∀ s ∈ Set.Icc 0 S, x ≠ γ s) (lam : ℝ) :
    ContDiffOn ℝ 1 (fun t ↦ lienardWiechertFun c lam (tangentExtendIcc 0 S γ) (toLp 2 (x, t)))
      (Set.Icc (‖x - γ 0‖ / c) (S + ‖x - γ S‖ / c)) := by
  set I := Set.Icc (0 : ℝ) S; set J := Set.Icc (arrivalTimeMap c γ x 0) (arrivalTimeMap c γ x S)
  rw [← show J = Set.Icc (‖x - γ 0‖ / c) (S + ‖x - γ S‖ / c) by
    dsimp only [J]; rw [arrivalTimeMap_zero, arrivalTimeMap_apply]]
  have hγ1 : ContDiffOn ℝ 1 γ I := hγ.of_le (by norm_num)
  have hb_cl := lipschitzWith_clampIcc hS.le hc₀ hγ1 hderiv
  have hr_maps : Set.MapsTo (retardedTime c (clampIcc 0 S γ) x) J I :=
    fun _ ht ↦ retardedTime_clampIcc_mem_Icc hS.le hc hb_cl hc₀c ht
  have hnorm_I := (contDiffOn_const.sub hγ1).norm ℝ fun r hr ↦ sub_ne_zero.mpr (hx r hr)
  have hprofile_I := (contDiffOn_const (c := lam / (4 * Real.pi))).div
    (hnorm_I.mul (contDiffOn_dopplerFactorWithin hS hc hγ hx)) fun r hr ↦
      mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx r hr)))
        (dopplerFactorWithin_pos_of_norm_derivWithin_lt hc ((hderiv r hr).trans_lt hc₀c)).ne'
  refine (hprofile_I.comp (contDiffOn_retardedTime_clampIcc hS hc hc₀ hc₀c hγ1 hderiv hx)
    hr_maps).congr fun t ht ↦ ?_
  have hr_eq := retardedTime_tangentExtendIcc_eq_clampIcc hS hc hc₀ hc₀c hγ1 hderiv ht
  have hr_mem : retardedTime c (clampIcc 0 S γ) x t ∈ I := hr_maps ht
  rw [lienardWiechertFun_apply, WithLp.toLp_fst, WithLp.toLp_snd, hr_eq,
    eqOn_tangentExtendIcc 0 S γ hr_mem,
    dopplerFactor_tangentExtendIcc_eq_within c hS hγ1 x hr_mem]
  simp [hr_mem.1]

/-- Evaluation of `lienardWiechertFun` at the initial wavefront arrival time `‖x - b 0‖ / c`. -/
theorem lienardWiechertFun_wavefront (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (lam : ℝ) (x : E3) : lienardWiechertFun c lam b (toLp 2 (x, ‖x - b 0‖ / c)) =
      (lam / (4 * Real.pi)) / (‖x - b 0‖ * dopplerFactor c b x 0) := by
  rw [lienardWiechertFun_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    retardedTime_zero_arrival hc hb hKc x]; simp

/-- Left-hand limit `0` approaching the wavefront arrival time `‖x - b 0‖ / c` from below. -/
theorem tendsto_lienardWiechertFun_wavefront_left (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (lam : ℝ) (x : E3) :
    Tendsto (fun t ↦ lienardWiechertFun c lam b (toLp 2 (x, t)))
      (𝓝[<] (‖x - b 0‖ / c)) (𝓝 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < ‖x - b 0‖ / c)
    exact (lienardWiechertFun_eq_zero_of_lt_wavefront hc hb hKc lam (z := toLp 2 (x, t)) ht).symm

/-- Right-hand limit at the wavefront arrival time `‖x - b 0‖ / c` for `ContDiff ℝ 1 b` and
`x ≠ b 0`. -/
theorem tendsto_lienardWiechertFun_wavefront_right (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) {x : E3} (hx : x ≠ b 0) :
    Tendsto (fun t ↦ lienardWiechertFun c lam b (toLp 2 (x, t))) (𝓝[≥] (‖x - b 0‖ / c))
      (𝓝 ((lam / (4 * Real.pi)) / (‖x - b 0‖ * dopplerFactor c b x 0))) := by
  set t_x := ‖x - b 0‖ / c; have hr_tx := retardedTime_zero_arrival hc hb hKc x
  have hmain := continuousAt_lienardWiechertQuot hc hb hKc hb_c1 lam
    (x := x) (t₀ := t_x) (by rw [hr_tx]; exact hx)
  rw [← show (lam / (4 * Real.pi)) /
      (‖x - b (retardedTime c b x t_x)‖ * dopplerFactor c b x (retardedTime c b x t_x)) =
      (lam / (4 * Real.pi)) / (‖x - b 0‖ * dopplerFactor c b x 0) by rw [hr_tx]]
  refine (hmain.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t_x ≤ t)
  rw [lienardWiechertFun_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  simp [(retardedTime_nonneg_iff hc hb hKc).mpr ht]

/-- Jump discontinuity of `t ↦ lienardWiechertFun c lam b (toLp 2 (x, t))` at `‖x - b 0‖ / c`
whenever `lam ≠ 0` and `x ≠ b 0`. -/
theorem not_continuousAt_lienardWiechertFun_wavefront {lam : ℝ} (hc : 0 < c)
    (hb : LipschitzWith K b) (hKc : (K : ℝ) < c) (hlam : lam ≠ 0) {x : E3} (hx : x ≠ b 0) :
    ¬ContinuousAt (fun t ↦ lienardWiechertFun c lam b (toLp 2 (x, t))) (‖x - b 0‖ / c) := by
  intro hcont
  have hval := tendsto_nhds_unique
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (‖x - b 0‖ / c))))
    (tendsto_lienardWiechertFun_wavefront_left hc hb hKc lam x)
  rw [lienardWiechertFun_wavefront hc hb hKc lam x] at hval
  have hκ : dopplerFactor c b x 0 ≠ 0 :=
    (dopplerFactor_pos_of_norm_deriv_lt hc ((norm_deriv_le_of_lipschitz hb).trans_lt hKc)).ne'
  exact (div_ne_zero (div_ne_zero hlam (by positivity))
    (mul_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) hκ)) hval

end PotentialRegularity

/-! ### Fundamental distributional Liénard–Wiechert PDE and causal uniqueness -/

section FundamentalPDE

variable {c : ℝ} {K : ℝ≥0} {b : ℝ → E3}

private lemma volume_range_eq_zero_of_lipschitz (hb : LipschitzWith K b) :
    volume (Set.range b) = 0 := by
  have hdim : dimH (Set.range b) < (3 : ℝ≥0) := by
    calc
      dimH (Set.range b) ≤ dimH (Set.univ : Set ℝ) := hb.dimH_range_le
      _ = 1 := by rw [Real.dimH_univ_eq_finrank ℝ, Module.finrank_self, Nat.cast_one]
      _ < (3 : ℝ≥0) := by norm_num
  refine measure_zero_of_dimH_lt ?_ hdim
  rw [show (μH[(3 : ℝ≥0)] : Measure E3) = μH[Module.finrank ℝ E3] by
    rw [finrank_euclideanSpace_fin]; rfl]
  exact Measure.absolutelyContinuous_isAddHaarMeasure volume μH[Module.finrank ℝ E3]

private lemma integral_mul_lienardWiechertFun (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) :
    (∫ z : Spacetime 3, ψ z * lienardWiechertFun c lam b z) =
      lam * ∫ r in Set.Ici (0 : ℝ), ∫ u in Set.Ioi (0 : ℝ),
        u * sphericalMean (fun y ↦ ψ (toLp 2 (y, r + u / c))) u (b r) := by
  obtain ⟨R, _, hψ_zero⟩ := exists_spacetime_support_bound ψ 0
  let Cψ : ℝ := ‖ψ.toBoundedContinuousFunction‖
  have hψ_bound : ∀ z : Spacetime 3, ‖ψ z‖ ≤ Cψ :=
    ψ.toBoundedContinuousFunction.norm_coe_le_norm
  let F : E3 × ℝ → ℝ := fun q ↦ ψ (toLp 2 q) * lienardWiechertFun c lam b (toLp 2 q)
  let e : Spacetime 3 ≃ᵐ E3 × ℝ := (MeasurableEquiv.toLp 2 (E3 × ℝ)).symm
  have hFz_int : Integrable (fun z : Spacetime 3 ↦ ψ z * lienardWiechertFun c lam b z) volume := by
    simpa only [smul_eq_mul] using ψ.integrable_smul
      ((locallyIntegrable_lienardWiechertFun_real hc hb hKc hb_c1 lam).locallyIntegrableOn _)
  have hF_int : Integrable F (volume.prod volume) :=
    ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E3 ℝ).integrable_comp_emb
      e.measurableEmbedding).mp (show Integrable (F ∘ e) volume from hFz_int)
  have htrans : (∫ z : Spacetime 3, ψ z * lienardWiechertFun c lam b z) =
      ∫ x : E3, ∫ t : ℝ, F (x, t) := by
    rw [show (∫ z : Spacetime 3, ψ z * lienardWiechertFun c lam b z) = ∫ z, F (e z) from rfl,
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E3 ℝ).integral_comp
        e.measurableEmbedding F]; exact MeasureTheory.integral_prod F hF_int
  rw [htrans]
  let G : E3 × ℝ → ℝ := fun q ↦
    if 0 ≤ q.2 then ‖q.1 - b q.2‖⁻¹ * ψ (toLp 2 (q.1, arrivalTimeMap c b q.1 q.2)) else 0
  have hinner_ae : ∀ᵐ x : E3 ∂volume, ∫ t : ℝ, F (x, t) =
      (lam / (4 * Real.pi)) * ∫ r : ℝ, G (x, r) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_range_eq_zero_of_lipschitz hb)]
      with x hx_range
    have hx : ∀ r : ℝ, x ≠ b r := fun r hr ↦ hx_range ⟨r, hr.symm⟩
    have himg : arrivalTimeMap c b x '' Set.univ = Set.univ := by
      rw [image_univ, ← funext (retardedTimeHomeomorph_symm_apply hc hb hKc x)]
      exact (retardedTimeHomeomorph hc hb hKc x).symm.surjective.range_eq
    rw [← setIntegral_univ (f := fun t ↦ F (x, t)), ← himg,
      integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
        (fun r _ ↦ ((hasDerivAt_arrivalTimeMap c (hb_c1.differentiable one_ne_zero r).hasDerivAt
          (hx r)).congr_deriv (dopplerFactor_apply c b x r).symm).hasDerivWithinAt)
        (strictMono_arrivalTimeMap hc hb hKc x).injective.injOn,
      setIntegral_univ, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    have hκ_pos : 0 < dopplerFactor c b x r :=
      dopplerFactor_pos_of_norm_deriv_lt hc ((norm_deriv_le_of_lipschitz hb).trans_lt hKc)
    dsimp only [F, G]; rw [abs_of_pos hκ_pos, smul_eq_mul, lienardWiechertFun_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, retardedTime_arrivalTimeMap hc hb hKc x r]
    by_cases hr : 0 ≤ r
    · simp only [hr, ↓reduceIte]; field_simp [hκ_pos.ne']
    · simp only [hr, ↓reduceIte, mul_zero]
  rw [integral_congr_ae hinner_ae, integral_const_mul]
  have hG_meas : AEStronglyMeasurable G (volume.prod volume) := by
    have hτ_cont : Continuous (fun q : E3 × ℝ ↦
        (toLp 2 (q.1, arrivalTimeMap c b q.1 q.2) : Spacetime 3)) := by
      simp_rw [arrivalTimeMap_apply]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp (by fun_prop)
    exact (((continuous_fst.sub (hb.continuous.comp continuous_snd)).norm.measurable.inv.mul
      (ψ.contDiff.continuous.comp hτ_cont).measurable).ite
        (isClosed_le continuous_const continuous_snd).measurableSet measurable_const)
      |>.aestronglyMeasurable
  have hG_int : Integrable G (volume.prod volume) := by
    have hR0 : 0 ≤ R := by linarith
    have hbox : IntegrableOn (fun q : E3 × ℝ ↦ Cψ * (‖q.1 - b q.2‖ ^ 1)⁻¹)
        (closedBall (0 : E3) R ×ˢ Set.Icc (-R) R) (volume.prod volume) :=
      (integrableOn_box_trajectory_inv_pow hb (Or.inl rfl) hR0 hR0).const_mul Cψ
    refine (IntegrableOn.integrable_indicator hbox
      (isClosed_closedBall.measurableSet.prod isClosed_Icc.measurableSet)).mono' hG_meas
      (Eventually.of_forall fun q ↦ ?_)
    by_cases hq : q ∈ closedBall (0 : E3) R ×ˢ Set.Icc (-R) R
    · rw [indicator_of_mem hq, pow_one]; dsimp only [G]; split_ifs
      · rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hψ_bound _) (inv_nonneg.mpr (norm_nonneg _))
      · rw [norm_zero]; positivity
    · rw [indicator_of_notMem hq]; dsimp only [G]; split_ifs with hq2
      · have h0 : ψ (toLp 2 (q.1, arrivalTimeMap c b q.1 q.2)) = 0 := hψ_zero q.1 _ <| by
          rw [sub_zero]; by_cases h1 : ‖q.1‖ ≤ R
          · right; have hq2_gt : R < q.2 := not_le.mp fun hle ↦
              hq ⟨mem_closedBall_zero_iff.mpr h1, by linarith, hle⟩
            have harr : q.2 ≤ arrivalTimeMap c b q.1 q.2 := by
              rw [arrivalTimeMap_apply]; linarith [div_nonneg (norm_nonneg (q.1 - b q.2)) hc.le]
            exact (hq2_gt.trans_le harr).trans_le (le_abs_self _)
          · exact Or.inl (not_le.mp h1)
        simp [h0]
      · simp
  rw [← MeasureTheory.integral_prod _ hG_int, MeasureTheory.integral_prod_symm _ hG_int]
  have hr_ae : ∀ᵐ r : ℝ ∂volume, ∫ x : E3, G (x, r) = (Set.Ici (0 : ℝ)).indicator (fun r ↦
      (4 * Real.pi) * ∫ u in Set.Ioi (0 : ℝ),
        u * sphericalMean (fun y ↦ ψ (toLp 2 (y, r + u / c))) u (b r)) r := by
    filter_upwards [hG_int.prod_left_ae] with r hh_int
    by_cases hr : 0 ≤ r
    · rw [indicator_of_mem hr, ← integral_add_left_eq_self (fun x ↦ G (x, r)) (b r),
        integral_eq_integral_Ioi_integral_toSphere _ (hh_int.comp_add_left (b r)),
        finrank_euclideanSpace_fin]
      have hrad : EqOn (fun u : ℝ ↦ u ^ (3 - 1) • ∫ θ : sphere (0 : E3) 1,
          G (b r + u • (θ : E3), r) ∂(volume : Measure E3).toSphere)
          (fun u : ℝ ↦ (4 * Real.pi) *
            (u * sphericalMean (fun y ↦ ψ (toLp 2 (y, r + u / c))) u (b r))) (Set.Ioi 0) :=
        fun u (hu : 0 < u) ↦ by
          dsimp only [G]; simp only [hr, ↓reduceIte, arrivalTimeMap_apply]
          simp_rw [fun θ : sphere (0 : E3) 1 ↦ show ‖(b r + u • (θ : E3)) - b r‖ = u by
            rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
              Real.norm_of_nonneg hu.le]]
          rw [integral_const_mul, sphericalMean_eq_integral,
            volume_toSphere_univ_of_finrank_three finrank_euclideanSpace_fin, smul_eq_mul,
            smul_eq_mul]; field_simp [hu.ne', Real.pi_ne_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi hrad, integral_const_mul]
    · rw [indicator_of_notMem hr]
      exact integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by dsimp only [G]; simp [hr])
  rw [integral_congr_ae hr_ae, integral_indicator measurableSet_Ici, integral_const_mul,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity : 4 * Real.pi ≠ 0)]

private lemma testFun_time_deriv_eq_lineDeriv (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (x : E3) (t : ℝ) :
    deriv (fun s ↦ φ (toLp 2 (x, s))) t =
      (∂_{(spacetimeBasisTime (n := 3))} φ) (toLp 2 (x, t)) := by
  have hd := φ.contDiff.differentiable (by simp) (toLp 2 (x, t))
  rw [TestFunction.lineDerivOp_apply, hd.lineDeriv_eq_fderiv]
  have hγ : HasDerivAt (fun s : ℝ ↦ (toLp 2 (x, s) : Spacetime 3))
      (spacetimeBasisTime (n := 3)) t :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  simpa [Function.comp_def] using (hd.hasFDerivAt.comp_hasDerivAt t hγ).deriv

private lemma integrable_toSphere_mul_testFun (a : ℝ) (ψ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ))
    (p : E3) (u s : ℝ) :
    Integrable (fun θ : sphere (0 : E3) 1 ↦ a * ψ (toLp 2 (p + u • (θ : E3), s)))
      (volume : Measure E3).toSphere := by
  have hc_sph : Continuous (fun θ : sphere (0 : E3) 1 ↦
      (toLp 2 (p + u • (θ : E3), s) : Spacetime 3)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp (by fun_prop)
  exact (continuous_const.mul (ψ.contDiff.continuous.comp hc_sph)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma exists_darboux_light_ray_primitive (hc : 0 < c)
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (p : E3) (r : ℝ) :
    ∃ Q : ℝ → ℝ, Q 0 = -φ (toLp 2 (p, r)) ∧ Tendsto Q atTop (𝓝 0) ∧
      ∀ u : ℝ, HasDerivAt Q
        (u * sphericalMean (fun y ↦ waveOpTestFunReal c φ (toLp 2 (y, r + u / c))) u p) u := by
  generalize hφ₁ : (∂_{(spacetimeBasisTime (n := 3))} φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) = φ₁
  generalize hφ₂ : (∂_{(spacetimeBasisTime (n := 3))} φ₁ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) = φ₂
  generalize hψ_w : waveOpTestFunReal c φ = ψ_w
  let H : ℝ × ℝ → ℝ := fun q ↦ q.1 * sphericalMean (fun y ↦ φ (toLp 2 (y, q.2))) q.1 p
  have hH_sm : ContDiff ℝ ∞ H := contDiff_fst.mul (contDiff_sphericalMean_uncurry
    (g := fun y t ↦ φ (toLp 2 (y, t)))
    (φ.contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff) p)
  let H_u : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ H q (1, 0)
  let H_s : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ H q (0, 1)
  have hHu_sm : ContDiff ℝ ∞ H_u :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp
      (hH_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hHs_sm : ContDiff ℝ ∞ H_s :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hH_sm.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  have hsymm (q : ℝ × ℝ) : fderiv ℝ H_s q (1, 0) = fderiv ℝ H_u q (0, 1) := by
    have hd := (hH_sm.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable one_ne_zero q
    have hu_fd : fderiv ℝ H_u q =
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ H) q) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    have hs_fd : fderiv ℝ H_s q =
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ H) q) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    rw [hs_fd, hu_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact (hH_sm.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  let Q : ℝ → ℝ := fun u ↦ c⁻¹ * H_s (u, r + u / c) - H_u (u, r + u / c)
  have hHs_eq (u s : ℝ) : H_s (u, s) = u * sphericalMean (fun y ↦ φ₁ (toLp 2 (y, s))) u p := by
    have h1 := (hH_sm.differentiable (by simp) (u, s)).hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_const s u) (hasDerivAt_id s))
    have h2 := (hasDerivAt_sphericalMean_time φ p u s).const_mul u
    rw [hφ₁] at h2; exact h1.unique h2
  have hHs2_eq (u s : ℝ) :
      fderiv ℝ H_s (u, s) (0, 1) = u * sphericalMean (fun y ↦ φ₂ (toLp 2 (y, s))) u p := by
    have h1 := (hHs_sm.differentiable (by simp) (u, s)).hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_const s u) (hasDerivAt_id s))
    have hraw := (hasDerivAt_sphericalMean_time φ₁ p u s).const_mul u; rw [hφ₂] at hraw
    exact h1.unique (by simpa only [Function.comp_def, funext (hHs_eq u)] using hraw)
  have hHu_eq (u s : ℝ) :
      H_u (u, s) = deriv (fun v ↦ v * sphericalMean (fun y ↦ φ (toLp 2 (y, s))) v p) u := by
    simpa [Function.comp_def] using ((hH_sm.differentiable (by simp) (u, s)).hasFDerivAt
      |>.comp_hasDerivAt u (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u s))).deriv.symm
  have hslice_sm (s : ℝ) : ContDiff ℝ ∞ (fun y : E3 ↦ (toLp 2 (y, s) : Spacetime 3)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const)
  refine ⟨Q, ?_, ?_, fun u ↦ ?_⟩
  · let f_r : E3 → ℝ := fun y ↦ φ (toLp 2 (y, r))
    have hf_r : ContDiff ℝ 1 f_r := (φ.contDiff.comp (hslice_sm r)).of_le (by simp)
    have hprod := (hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_sphericalMean hf_r 0 p)
    have hu_0 : H_u (0, r) = φ (toLp 2 (p, r)) := by
      rw [hHu_eq, show (fun v : ℝ ↦ v * sphericalMean (fun y ↦ φ (toLp 2 (y, r))) v p) =
        fun v ↦ v * sphericalMean f_r v p from rfl, hprod.deriv]; simp [f_r]
    dsimp only [Q]; rw [show r + (0 : ℝ) / c = r by simp, hHs_eq 0 r, zero_mul, hu_0]; ring
  · obtain ⟨Rφ, _, hφ_zero⟩ := exists_spacetime_support_bound φ p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (c * (|r| + Rφ + 1))] with u hu
    have hdiv : |r| + Rφ + 1 < u / c := (lt_div_iff₀ hc).mpr (by linarith)
    have habs : Rφ < |r + u / c| :=
      (by linarith [neg_le_abs r] : Rφ < r + u / c).trans_le (le_abs_self _)
    have hev : H =ᶠ[𝓝 (u, r + u / c)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).mem_nhds
        habs] with q hq
      dsimp only [H]; rw [sphericalMean_eq_integral]
      simp [fun θ : sphere (0 : E3) 1 ↦ hφ_zero (p + q.1 • (θ : E3)) q.2 (Or.inr hq)]
    simp [Q, H_s, H_u, hev.fderiv_eq]
  · set s := r + u / c
    have hγ : HasDerivAt (fun v : ℝ ↦ (v, r + v / c)) ((1 : ℝ), c⁻¹) u := HasDerivAt.prodMk
      (hasDerivAt_id u) (by simpa [one_div] using ((hasDerivAt_id u).div_const c).const_add r)
    have hds := (hHs_sm.differentiable (by simp) (u, s)).hasFDerivAt.comp_hasDerivAt u hγ
    have hdu := (hHu_sm.differentiable (by simp) (u, s)).hasFDerivAt.comp_hasDerivAt u hγ
    refine ((hds.const_mul c⁻¹).sub hdu).congr_deriv ?_
    have h1 : c⁻¹ * fderiv ℝ H_s (u, s) (1, c⁻¹) - fderiv ℝ H_u (u, s) (1, c⁻¹) =
        (c ^ 2)⁻¹ * fderiv ℝ H_s (u, s) (0, 1) - fderiv ℝ H_u (u, s) (1, 0) := by
      rw [show ((1 : ℝ), c⁻¹) = (1, 0) + c⁻¹ • (0, 1) by ext <;> simp, map_add, map_smul, map_add,
        map_smul, smul_eq_mul, smul_eq_mul, hsymm (u, s)]; ring
    have hf_s : ContDiff ℝ 2 (fun x : E3 ↦ φ (toLp 2 (x, s))) :=
      (φ.contDiff.comp (hslice_sm s)).of_le (by simp)
    have hHu2 : fderiv ℝ H_u (u, s) (1, 0) =
        u * sphericalMean (Δ (fun y ↦ φ (toLp 2 (y, s)))) u p := by
      have hd_u : fderiv ℝ H_u (u, s) (1, 0) = deriv (fun v ↦ H_u (v, s)) u := by
        simpa [Function.comp_def] using
          ((hHu_sm.differentiable (by simp) (u, s)).hasFDerivAt.comp_hasDerivAt u
            (HasDerivAt.prodMk (hasDerivAt_id u) (hasDerivAt_const u s))).deriv.symm
      have hdarb := deriv_deriv_mul_sphericalMean_three finrank_euclideanSpace_fin hf_s p u
      rw [hd_u, funext fun v ↦ hHu_eq v s]; simpa only [smul_eq_mul] using hdarb.1.trans hdarb.2
    have hwave (y : E3) : ψ_w (toLp 2 (y, s)) =
        (c ^ 2)⁻¹ * φ₂ (toLp 2 (y, s)) - Δ (fun x ↦ φ (toLp 2 (x, s))) y := by
      rw [← hψ_w, waveOpTestFunReal_apply_eq_waveOpClassical, waveOpClassical_def]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]; congr 2
      have hd1 : ∀ t₁, deriv (fun t₂ ↦ φ (toLp 2 (y, t₂))) t₁ = φ₁ (toLp 2 (y, t₁)) :=
        fun t₁ ↦ by rw [← hφ₁]; exact testFun_time_deriv_eq_lineDeriv φ y t₁
      rw [funext hd1, ← hφ₂]; exact testFun_time_deriv_eq_lineDeriv φ₁ y s
    have hc_map : Continuous (fun θ : sphere (0 : E3) 1 ↦ p + u • (θ : E3)) := by fun_prop
    have hi_x : Integrable (fun θ : sphere (0 : E3) 1 ↦
        Δ (fun x ↦ φ (toLp 2 (x, s))) (p + u • (θ : E3))) (volume : Measure E3).toSphere :=
      (hf_s.continuous_laplacian.comp hc_map).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [h1, hHs2_eq u s, hHu2, show (fun y : E3 ↦ ψ_w (toLp 2 (y, s))) = _ from funext hwave]
    have hsub := sphericalMean_sub (E := E3) (F := ℝ) (r := u) (x := p)
      (f := fun y ↦ (c ^ 2)⁻¹ * φ₂ (toLp 2 (y, s))) (g := Δ (fun x ↦ φ (toLp 2 (x, s))))
      (integrable_toSphere_mul_testFun (c ^ 2)⁻¹ φ₂ p u s) hi_x
    have hsmul := sphericalMean_smul (E := E3) (F := ℝ) (c ^ 2)⁻¹
      (fun y ↦ φ₂ (toLp 2 (y, s))) u p
    change (c ^ 2)⁻¹ * (u * _) - u * _ = u * sphericalMean
      ((fun y ↦ (c ^ 2)⁻¹ * φ₂ (toLp 2 (y, s))) - Δ (fun x ↦ φ (toLp 2 (x, s)))) u p
    rw [hsub]
    change _ = u * (sphericalMean ((c ^ 2)⁻¹ • fun y ↦ φ₂ (toLp 2 (y, s))) u p - _)
    rw [hsmul, smul_eq_mul]; ring

private lemma integral_Ioi_sphericalMean_waveOpTestFunReal (hc : 0 < c)
    (φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ)) (p : E3) (r : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ),
      u * sphericalMean (fun y ↦ waveOpTestFunReal c φ (toLp 2 (y, r + u / c))) u p) =
      φ (toLp 2 (p, r)) := by
  obtain ⟨Q, hQ0, hQ_top, hQ'⟩ := exists_darboux_light_ray_primitive hc φ p r
  generalize waveOpTestFunReal c φ = ψ_w at hQ' ⊢
  let g_ray : ℝ → ℝ := fun u ↦ u * sphericalMean (fun y ↦ ψ_w (toLp 2 (y, r + u / c))) u p
  obtain ⟨Rψ, _, hψ_zero⟩ := exists_spacetime_support_bound ψ_w p
  have hg_cont : Continuous g_ray :=
    continuous_id.mul ((contDiff_sphericalMean_uncurry (g := fun y t ↦ ψ_w (toLp 2 (y, t)))
      (ψ_w.contDiff.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.contDiff) p).continuous
      |>.comp (continuous_id.prodMk (continuous_const.add (continuous_id.div_const c))))
  let U₁ : ℝ := c * (|r| + Rψ + 1)
  have hg_supp : HasCompactSupport g_ray :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -U₁) (b := U₁)) fun u hu ↦ by
      rw [Function.mem_support] at hu; by_contra hout; apply hu
      have habs_u : U₁ < |u| := by rwa [mem_Icc, ← abs_le, not_le] at hout
      have hdiv : |r| + Rψ + 1 < |u| / c := (lt_div_iff₀ hc).mpr (by dsimp [U₁] at habs_u; linarith)
      have habs_s : Rψ < |r + u / c| := by
        have htri : |u / c| - |r| ≤ |r + u / c| := by
          simpa [add_comm] using abs_sub_abs_le_abs_sub (u / c) (-r)
        rw [abs_div, abs_of_pos hc] at htri; linarith
      dsimp only [g_ray]; rw [sphericalMean_eq_integral]
      simp [fun θ : sphere (0 : E3) 1 ↦ hψ_zero (p + u • (θ : E3)) _ (Or.inr habs_s)]
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hQ' u)
    (hg_cont.integrable_of_hasCompactSupport hg_supp).integrableOn hQ_top, hQ0]; ring

/-- **Fundamental distributional PDE of the causal Liénard–Wiechert potential.**
For `c > 0` and any $C^1$ subsonic trajectory `b : ℝ → ℝ³`,
`waveOpDist c (lienardWiechertDist c lam b) = movingPointSourceImpulse lam b`. -/
theorem waveOpDist_lienardWiechertDist (hc : 0 < c) (hb : LipschitzWith K b) (hKc : (K : ℝ) < c)
    (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) :
    waveOpDist c (lienardWiechertDist c lam b) = movingPointSourceImpulse lam b := by
  ext φ; rw [waveOpDist_apply, lienardWiechertDist_apply hc hb hKc hb_c1 lam,
    movingPointSourceImpulse_apply_of_continuous hb.continuous]
  have hcast : (∫ z : Spacetime 3,
      ((waveOpTestFunReal c φ z : ℂ) * (lienardWiechertFun c lam b z : ℂ))) =
      ((∫ z : Spacetime 3, waveOpTestFunReal c φ z * lienardWiechertFun c lam b z : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact integral_ofReal
  rw [hcast]; congr 1
  rw [integral_mul_lienardWiechertFun hc hb hKc hb_c1 lam (waveOpTestFunReal c φ)]; congr 1
  exact setIntegral_congr_fun measurableSet_Ici fun r _ ↦
    integral_Ioi_sphericalMean_waveOpTestFunReal hc φ (b r) r

/-- **Global causal uniqueness of the Liénard–Wiechert distribution.**
Any complex distribution `U` on `Spacetime 3` vanishing on `{z | z.snd < 0}` with
`waveOpDist c U = movingPointSourceImpulse lam b` equals `lienardWiechertDist c lam b`. -/
theorem eq_lienardWiechertDist_of_waveOpDist_eq (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU_past : IsVanishingOn U {z : Spacetime 3 | z.snd < 0})
    (hU_wave : waveOpDist c U = movingPointSourceImpulse lam b) :
    U = lienardWiechertDist c lam b :=
  eq_of_waveOpDist_eq hc hU_past (isVanishingOn_lienardWiechertDist_lt_zero hc hb hKc lam)
    (hU_wave.trans (waveOpDist_lienardWiechertDist hc hb hKc hb_c1 lam).symm)

/-- **Unique causal fundamental-solution characterization.**
`lienardWiechertDist c lam b` is the unique distribution on `Spacetime 3` vanishing on
`{z | z.snd < 0}` that solves `waveOpDist c U = movingPointSourceImpulse lam b`. -/
theorem existsUnique_waveOpDist_eq_movingPointSourceImpulse (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam : ℝ) :
    ∃! U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ),
      IsVanishingOn U {z : Spacetime 3 | z.snd < 0} ∧
        waveOpDist c U = movingPointSourceImpulse lam b :=
  ⟨lienardWiechertDist c lam b,
    ⟨isVanishingOn_lienardWiechertDist_lt_zero hc hb hKc lam,
      waveOpDist_lienardWiechertDist hc hb hKc hb_c1 lam⟩,
    fun _ ⟨hpast, hwave⟩ ↦ eq_lienardWiechertDist_of_waveOpDist_eq hc hb hKc hb_c1 lam hpast hwave⟩

/-- **Local-in-time causal uniqueness on `{z | z.snd < S}`.**
If `U` vanishes on `{z | z.snd < 0}` and `waveOpDist c U - movingPointSourceImpulse lam b`
vanishes on `{z | z.snd < S}`, then `U - lienardWiechertDist c lam b` vanishes on
`{z | z.snd < S}`. -/
theorem isVanishingOn_sub_lienardWiechertDist_of_waveOpDist (hc : 0 < c) (hb : LipschitzWith K b)
    (hKc : (K : ℝ) < c) (hb_c1 : ContDiff ℝ 1 b) (lam S : ℝ)
    {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU_past : IsVanishingOn U {z : Spacetime 3 | z.snd < 0})
    (hU_wave : IsVanishingOn (waveOpDist c U - movingPointSourceImpulse lam b)
      {z : Spacetime 3 | z.snd < S}) :
    IsVanishingOn (U - lienardWiechertDist c lam b) {z : Spacetime 3 | z.snd < S} := by
  refine isVanishingOn_sub_of_isVanishingOn_waveOpDist_sub hc S hU_past
    (isVanishingOn_lienardWiechertDist_lt_zero hc hb hKc lam) ?_
  rwa [waveOpDist_lienardWiechertDist hc hb hKc hb_c1 lam]

end FundamentalPDE

end LienardWiechert
