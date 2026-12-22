/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.RealOrder

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.IteratedGradient.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Smoothness Criteria and Sharpness Witnesses for Real-Order `H^s(Ω)`

This module establishes classical smoothness sufficient criteria for membership in the real-order
Hilbertian Sobolev–Slobodeckij space `MeasureTheory.MemHs Ω s` (`s ≥ 0`), together with positive
non-vacuity and jump-discontinuity sharpness witnesses.

## Main declarations

* `MeasureTheory.memHs_of_contDiffOn_nat`, `MeasureTheory.memHs_of_contDiffOn_gagliardo`:
  `C^k` sufficient criteria for `H^k(Ω)` and `H^{k + σ}(Ω)` (`0 < σ < 1`).
* `MeasureTheory.memHs_of_contDiffOn_of_lipschitzOnWith`,
  `MeasureTheory.memHs_of_contDiff_of_isBounded`: Lipschitz top-derivative and global `C^∞`
  membership criteria on bounded open sets.
* `MeasureTheory.exists_ne_zero_memHs_all`: every nonempty bounded open set admits a nonzero
  function lying in `H^s(Ω)` for all `s ≥ 0`.
* `MeasureTheory.exists_memHs_quarter_not_memHs_half_step`: on `(-1, 1) ⊆ ℝ`, the Heaviside step
  function lies in `H^{1/4}(-1, 1)` yet fails `H^{1/2}(-1, 1)`.

## References

* Thomas Apel, Philipp Zilk, *Isogeometric analysis of the Laplace eigenvalue problem on
  circular sectors: Regularity properties, graded meshes & variational crimes*, arXiv:2402.16589
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### Classical `C^k` and smooth-function criteria -/

section SmoothCriteria

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A `C^k` function on `Ω` whose classical derivatives through order `k` lie in `L^2(Ω)` belongs
to `H^k(Ω)`. -/
theorem memHs_of_contDiffOn_nat (Ω : Opens E) (k : ℕ) {f : E → ℝ}
    (hf : ContDiffOn ℝ k f (Ω : Set E))
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 (volume.restrict (Ω : Set E))) :
    MemHs Ω (k : ℝ) f :=
  (memHs_natCast_iff Ω k f).mpr (Wkp.exists_value_ae_eq_of_contDiffOn k hf hmem)

/-- A `C^k` function on `Ω` with `L^2` derivatives through order `k` and finite order-`k`
Slobodeckij energy of order `σ ∈ (0, 1)` belongs to `H^{k + σ}(Ω)`. -/
theorem memHs_of_contDiffOn_gagliardo (Ω : Opens E) (k : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f (Ω : Set E))
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 (volume.restrict (Ω : Set E)))
    (hslob : gagliardoVecEnergy 2 σ (Ω : Set E) (iteratedFDeriv ℝ k f) ≠ ⊤) :
    MemHs Ω ((k : ℝ) + σ) f := by
  have hs0 : 0 ≤ (k : ℝ) + σ := by positivity
  have hfl : ⌊(k : ℝ) + σ⌋₊ = k :=
    Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := Ω)
    (p := 2) k hf hmem
  refine memHs_of_floor_eq hs0 hfl.symm w hw fun _ ↦ ?_
  have hrem : (k : ℝ) + σ - (k : ℝ) = σ := by ring
  rw [hrem]
  have htop_le : hsTopSlobodeckijEnergy Ω σ k w ≤
      gagliardoVecEnergy 2 σ (Ω : Set E) (iteratedFDeriv ℝ k f) := by
    cases k with
    | zero =>
        rw [Wkp.value_zero] at hw
        rw [hsTopSlobodeckijEnergy_zero, gagliardoEnergy_congr_ae hw,
          ← gagliardoVecEnergy_eq_gagliardoEnergy]
        simpa [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] using
          gagliardoVecEnergy_le_of_norm_sub_le zero_le_two σ Ω.isOpen.measurableSet
            zero_le_one f (iteratedFDeriv ℝ 0 f) fun x _ y _ ↦ by
              rw [one_mul, iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
                ← map_sub, LinearIsometryEquiv.norm_map]
    | succ j =>
        have hgrad := Wkp.iteratedGradient_ae_eq_of_contDiffOn j w hf hw
        rw [hsTopSlobodeckijEnergy_succ, gagliardoVecEnergy_congr_ae hgrad]
        simpa [ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] using
          gagliardoVecEnergy_le_of_norm_sub_le zero_le_two σ Ω.isOpen.measurableSet
            zero_le_one (iteratedGradientChain f j) (iteratedFDeriv ℝ (j + 1) f) fun x _ y _ ↦ by
              rw [one_mul, norm_iteratedGradientChain_sub_eq]
  exact ne_top_of_le_ne_top hslob htop_le

/-- A `C^k` function on a bounded open set `Ω` with `L^2` derivatives through order `k` whose
`k`-th derivative is Lipschitz on `Ω` belongs to `H^{k + σ}(Ω)` for every `0 < σ < 1`. -/
theorem memHs_of_contDiffOn_of_lipschitzOnWith (Ω : Opens E)
    (hb : IsBounded (Ω : Set E)) (k : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f : E → ℝ} (hf : ContDiffOn ℝ k f (Ω : Set E))
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 (volume.restrict (Ω : Set E)))
    {L : ℝ≥0} (hlip : LipschitzOnWith L (iteratedFDeriv ℝ k f) (Ω : Set E)) :
    MemHs Ω ((k : ℝ) + σ) f := by
  refine memHs_of_contDiffOn_gagliardo Ω k hσ0 hσ1 hf hmem ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hpt0 : ∀ x y : E,
        ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ₑ ^ (2 : ℝ) /
          ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) = 0 := fun x y ↦ by
      rw [Subsingleton.elim x y, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two,
        ENNReal.zero_div]
    rw [gagliardoVecEnergy_def]
    simp_rw [hpt0, lintegral_zero]
    exact ENNReal.zero_ne_top
  obtain ⟨R, hRpos, hΩR⟩ := hb.subset_ball_lt 0 (0 : E)
  set C_ball : ℝ≥0∞ := ∫⁻ h in closedBall (0 : E) (2 * R),
    ‖h‖ₑ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * σ)) ∂volume
  have hC_lt : C_ball < ⊤ := by
    have hexp : -(Module.finrank ℝ E : ℝ) < 2 - ((Module.finrank ℝ E : ℝ) + 2 * σ) := by linarith
    have h0 := setLIntegral_closedBall_enorm_sub_rpow (E := E) (mu := volume) hexp
      (by positivity : 0 ≤ 2 * R) (0 : E)
    have heq : C_ball = ∫⁻ h in closedBall (0 : E) (2 * R),
        ‖(0 : E) - h‖ₑ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * σ)) ∂volume :=
      lintegral_congr fun h ↦ by simp [zero_sub]
    rw [heq, h0]
    exact ENNReal.ofReal_lt_top
  have hpt (x : E) (hx : x ∈ (Ω : Set E)) (y : E) (hy : y ∈ (Ω : Set E)) :
      ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ₑ ^ (2 : ℝ) /
        ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) ≤
      (L : ℝ≥0∞) ^ (2 : ℝ) * ‖x - y‖ₑ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * σ)) := by
    have hnd : ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ₑ ≤ (L : ℝ≥0∞) * ‖x - y‖ₑ := by
      simpa only [eDist_eq_eNorm_sub] using hlip hx hy
    have hsq := ENNReal.rpow_le_rpow hnd zero_le_two
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two] at hsq
    refine (ENNReal.div_le_div_right hsq _).trans ?_
    rw [mul_div_assoc]
    gcongr
    by_cases hxy : x = y
    · subst hxy
      simp [ENNReal.zero_rpow_of_pos zero_lt_two]
    · have hne0 : ‖x - y‖ₑ ≠ 0 := by
        simpa [sub_eq_zero] using hxy
      rw [div_eq_mul_inv, ← ENNReal.rpow_neg,
        ← ENNReal.rpow_add _ _ hne0 eNorm_lt_top.ne, ← sub_eq_add_neg 2]
  have hinner (x : E) (hx : x ∈ (Ω : Set E)) :
      ∫⁻ y in (Ω : Set E),
        ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ₑ ^ (2 : ℝ) /
          ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) ∂volume ≤
      (L : ℝ≥0∞) ^ (2 : ℝ) * C_ball := by
    have hsub : (Ω : Set E) ⊆ closedBall x (2 * R) := fun y hy ↦ by
      have hx' : dist 0 x < R := by rw [dist_comm]; exact hΩR hx
      have hy' : dist y 0 < R := hΩR hy
      simpa [mem_closedBall] using
        ((dist_triangle y 0 x).trans_lt (show dist y 0 + dist 0 x < 2 * R by linarith)).le
    calc ∫⁻ y in (Ω : Set E),
          ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ₑ ^ (2 : ℝ) /
            ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) ∂volume
        ≤ ∫⁻ y in (Ω : Set E),
            (L : ℝ≥0∞) ^ (2 : ℝ) * ‖x - y‖ₑ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * σ)) ∂volume :=
          setLIntegral_mono_ae' Ω.isOpen.measurableSet (.of_forall fun y hy ↦ hpt x hx y hy)
      _ ≤ ∫⁻ y in closedBall x (2 * R),
            (L : ℝ≥0∞) ^ (2 : ℝ) * ‖x - y‖ₑ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * σ)) ∂volume :=
          lintegral_mono_set hsub
      _ = (L : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ y in closedBall x (2 * R),
            ‖x - y‖ₑ ^ (2 - ((Module.finrank ℝ E : ℝ) + 2 * σ)) ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top)
      _ = (L : ℝ≥0∞) ^ (2 : ℝ) * C_ball := by
          congr 1
          have hsub_cb : closedBall x (2 * R) =
              (fun h : E ↦ x - h) '' closedBall (0 : E) (2 * R) := by
            ext y
            simp only [mem_closedBall, mem_image, dist_eq_norm]
            exact ⟨fun hy ↦ ⟨x - y, by simpa [norm_sub_rev] using hy, sub_sub_cancel x y⟩,
              fun ⟨h, hh, hhy⟩ ↦ by subst hhy; simpa [sub_sub_cancel_left, norm_neg] using hh⟩
          have hmp : MeasurePreserving (fun h : E ↦ x - h) volume volume :=
            (volume : Measure E).measurePreserving_sub_left x
          have hemb : MeasurableEmbedding (fun h : E ↦ x - h) :=
            (Homeomorph.subLeft x).measurableEmbedding
          rw [hsub_cb, ← hmp.setLIntegral_comp_emb hemb]
          exact lintegral_congr fun h ↦ by simp
  have houter :
      gagliardoVecEnergy 2 σ (Ω : Set E) (iteratedFDeriv ℝ k f) ≤
        ((L : ℝ≥0∞) ^ (2 : ℝ) * C_ball) * volume (Ω : Set E) := by
    rw [gagliardoVecEnergy_def]
    calc ∫⁻ x in (Ω : Set E), ∫⁻ y in (Ω : Set E),
          ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ₑ ^ (2 : ℝ) /
            ‖x - y‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * σ) ∂volume ∂volume
        ≤ ∫⁻ _ in (Ω : Set E), (L : ℝ≥0∞) ^ (2 : ℝ) * C_ball ∂volume :=
          setLIntegral_mono_ae' Ω.isOpen.measurableSet (.of_forall hinner)
      _ = ((L : ℝ≥0∞) ^ (2 : ℝ) * C_ball) * volume (Ω : Set E) := setLIntegral_const _ _
  refine ne_top_of_le_ne_top ?_ houter
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg zero_le_two ENNReal.coe_ne_top) hC_lt.ne)
    hb.measure_lt_top.ne

/-- Every globally `C^∞` function on `E` belongs to `H^s(Ω)` for every `s ≥ 0` on any bounded
open set `Ω`. -/
theorem memHs_of_contDiff_of_isBounded (Ω : Opens E) (hb : IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {s : ℝ} (hs : 0 ≤ s) : MemHs Ω s f := by
  set k : ℕ := ⌊s⌋₊
  obtain ⟨R, hRpos, hΩR⟩ := hb.subset_ball_lt 0 (0 : E)
  have hK : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hΩK : (Ω : Set E) ⊆ closedBall (0 : E) R := fun _ hx ↦ ball_subset_closedBall (hΩR hx)
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := Ω)
    (p := 2) k isOpen_univ (hf.contDiffOn.of_le (mod_cast le_top)) hK hΩK (subset_univ _)
  have hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i f) 2 (volume.restrict (Ω : Set E)) :=
    Wkp.memLp_iteratedFDeriv_of_contDiffOn k w (hf.contDiffOn.of_le (mod_cast le_top)) hw
  by_cases hrem : 0 < s - (k : ℝ)
  · have hrem1 : s - (k : ℝ) < 1 := by
      have hlt : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
      linarith
    have hcont_d : ContinuousOn (fun x ↦ ‖fderiv ℝ (iteratedFDeriv ℝ k f) x‖)
        (closedBall (0 : E) R) :=
      ((hf.continuous_iteratedFDeriv (m := k + 1)
        (mod_cast le_top)).norm.comp continuous_id).continuousOn.congr fun x _ ↦ by
          rw [norm_fderiv_iteratedFDeriv]; rfl
    have hbdd : ∃ M : ℝ≥0, ∀ x ∈ closedBall (0 : E) R,
        ‖fderiv ℝ (iteratedFDeriv ℝ k f) x‖₊ ≤ M := by
      rcases (isCompact_closedBall (0 : E) R).bddAbove_image hcont_d with ⟨B, hB⟩
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, mem_closedBall_self hRpos.le, rfl⟩)
      exact ⟨⟨B, hB0⟩, fun x hx ↦ hB ⟨x, hx, rfl⟩⟩
    obtain ⟨M, hM⟩ := hbdd
    have hlip : LipschitzOnWith M (iteratedFDeriv ℝ k f) (Ω : Set E) := by
      have hconv : LipschitzOnWith M (iteratedFDeriv ℝ k f) (closedBall (0 : E) R) :=
        (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnNorm_fderiv_le
          (fun x _ ↦ hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top k) x) hM
      exact hconv.mono hΩK
    have hres := memHs_of_contDiffOn_of_lipschitzOnWith Ω hb k hrem hrem1
      (hf.contDiffOn.of_le (mod_cast le_top)) hmem hlip
    simpa [k] using hres
  · have heq : s = (k : ℝ) := by
      have hge : (k : ℝ) ≤ s := Nat.floor_le hs
      linarith
    rw [heq]
    exact memHs_of_contDiffOn_nat Ω k (hf.contDiffOn.of_le (mod_cast le_top)) hmem

end SmoothCriteria

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Positive non-vacuity witness for `MeasureTheory.MemHs`: on every bounded nonempty open set
`Ω ⊆ E`, there exists a nonzero smooth compactly supported function lying in `H^s(Ω)` for every
`s ≥ 0`. -/
theorem exists_ne_zero_memHs_all {Ω : Opens E} (hne : (Ω : Set E).Nonempty)
    (hb : IsBounded (Ω : Set E)) :
    ∃ u : E → ℝ, (∃ x ∈ (Ω : Set E), u x ≠ 0) ∧ ∀ s : ℝ, 0 ≤ s → MemHs Ω s u := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨g, _, _, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx₀)
  exact ⟨g, ⟨x₀, hx₀, by linarith⟩, fun _ hs ↦
    memHs_of_contDiff_of_isBounded Ω hb (by simpa using hg) hs⟩

/-- Negative sharpness witness at `s = 1 / 2`: on `(-1, 1) ⊆ ℝ`, the Heaviside step function
belongs to `H^{1/4}(-1, 1)` (hence `L^2`) yet fails `H^{1/2}(-1, 1)`. -/
theorem exists_memHs_quarter_not_memHs_half_step :
    let Ω : Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩
    let u : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else 0
    MemHs Ω (1 / 4) u ∧ ¬ MemHs Ω (1 / 2) u := by
  intro Ω u
  have : IsFiniteMeasure (volume.restrict (Ω : Set ℝ)) := isFiniteMeasure_restrict.2 (by simp [Ω])
  have hmem_lp : MemLp u 2 (volume.restrict (Ω : Set ℝ)) :=
    MemLp.of_bound
      (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable
      1 (by filter_upwards with x; dsimp [u]; split_ifs <;> norm_num)
  have h_quarter : MemHs Ω (1 / 4) u := by
    rw [memHs_iff_memWsp Ω (by norm_num) (by norm_num), memWsp_def, ENNReal.ofReal_ofNat]
    refine ⟨hmem_lp, ?_⟩
    rw [← gagliardoVecEnergy_eq_gagliardoEnergy]
    have hsplit : gagliardoVecEnergy 2 (1 / 4) (Ω : Set ℝ) u ≤
        gagliardoVecEnergy 2 (1 / 4) ((Ω : Set ℝ) ∩ Ici 0) u +
          gagliardoVecEnergy 2 (1 / 4) ((Ω : Set ℝ) ∩ Iio 0) u +
          gagliardoVecCrossEnergy 2 (1 / 4) ((Ω : Set ℝ) ∩ Ici 0) ((Ω : Set ℝ) ∩ Iio 0) u +
          gagliardoVecCrossEnergy 2 (1 / 4) ((Ω : Set ℝ) ∩ Iio 0) ((Ω : Set ℝ) ∩ Ici 0) u :=
      gagliardoVecEnergy_le_split 2 (1 / 4) Ω.isOpen.measurableSet
        (.of_forall fun x ↦ by rcases le_or_gt 0 x with h | h <;> [exact Or.inl h; exact Or.inr h])
        hmem_lp.aestronglyMeasurable
    have hz1 : gagliardoVecEnergy 2 (1 / 4) ((Ω : Set ℝ) ∩ Ici 0) u = 0 := by
      rw [gagliardoVecEnergy_congr_ae (v := fun _ ↦ (1 : ℝ))
        ((ae_restrict_iff' (Ω.isOpen.measurableSet.inter measurableSet_Ici)).mpr
          (.of_forall fun x hx ↦ by simp [u, show 0 ≤ x from hx.2]))]
      exact gagliardoVecEnergy_const zero_lt_two _ _ _
    have hz2 : gagliardoVecEnergy 2 (1 / 4) ((Ω : Set ℝ) ∩ Iio 0) u = 0 := by
      rw [gagliardoVecEnergy_congr_ae (v := fun _ ↦ (0 : ℝ))
        ((ae_restrict_iff' (Ω.isOpen.measurableSet.inter measurableSet_Iio)).mpr
          (.of_forall fun x hx ↦ by simp [u, not_le.mpr hx.2]))]
      exact gagliardoVecEnergy_const zero_lt_two _ _ _
    have hdom_pos : (Ω : Set ℝ) ∩ Ici 0 = Ico (0 : ℝ) 1 := by
      ext x; simp only [Ω, TopologicalSpace.Opens.coe_mk, mem_inter_iff, mem_Ioo, mem_Ici,
        mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1.2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
    have hdom_neg : (Ω : Set ℝ) ∩ Iio 0 = Ioo (-1 : ℝ) 0 := by
      ext x; simp only [Ω, TopologicalSpace.Opens.coe_mk, mem_inter_iff, mem_Ioo, mem_Iio]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, h2⟩⟩
    have hIco_ae : (Ico (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 := by
      rw [Filter.eventuallyEqSet_iff, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (Real.volume_singleton (a := (0 : ℝ)))
      simp only [mem_Ico, mem_Ioo, mem_singleton_iff] at hx ⊢
      by_contra h0
      exact hx ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm h0), h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩
    have hint_rpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 4 : ℝ))) (Ioo 0 1) volume := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)]; norm_num
    set I_pos : ℝ≥0∞ := ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(3 / 4 : ℝ))) ∂volume
    have hlt_rpow : I_pos < ⊤ := by
      dsimp [I_pos]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦ Real.rpow_nonneg hx.1.le _)]
      exact ENNReal.ofReal_lt_top
    have hsub_neg : Ioo (-1 : ℝ) 0 = Neg.neg '' Ioo (0 : ℝ) 1 := by
      ext y; simp only [mem_image, mem_Ioo]
      exact ⟨fun hy ↦ ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩,
        fun ⟨t, ht, hty⟩ ↦ by subst hty; exact ⟨by linarith, by linarith⟩⟩
    have hneg_eq :
        ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal ((-y) ^ (-(3 / 4 : ℝ))) ∂volume = I_pos := by
      rw [hsub_neg, ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_emb
        (Homeomorph.neg ℝ).measurableEmbedding]
      exact lintegral_congr fun t ↦ by simp
    have hcross_pos_neg :
        gagliardoVecCrossEnergy 2 (1 / 4) (Ioo (0 : ℝ) 1) (Ioo (-1 : ℝ) 0) u ≤ I_pos * I_pos := by
      rw [gagliardoVecCrossEnergy_def]
      calc ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (-1 : ℝ) 0,
            ‖u x - u y‖ₑ ^ (2 : ℝ) /
              ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 4 : ℝ)) ∂volume ∂volume
          ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (-1 : ℝ) 0,
              ENNReal.ofReal (x ^ (-(3 / 4 : ℝ))) *
                ENNReal.ofReal ((-y) ^ (-(3 / 4 : ℝ))) ∂volume ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun x hx ↦ ?_)
            refine setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun y hy ↦ ?_)
            have hux : u x = 1 := by simp only [u, hx.1.le, ↓reduceIte]
            have huy : u y = 0 := by simp only [u, not_le.mpr hy.2, ↓reduceIte]
            have hxy_pos : 0 < x - y := by linarith [hx.1, hy.2]
            have hnum : ‖u x - u y‖ₑ ^ (2 : ℝ) = 1 := by simp [hux, huy]
            have hexp : (Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 4 : ℝ) = 3 / 2 := by
              rw [Module.finrank_self]; norm_num
            have hden : ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 4 : ℝ)) =
                ENNReal.ofReal ((x + (-y)) ^ (3 / 2 : ℝ)) := by
              rw [hexp, Real.eNorm_eq_ofReal_abs, abs_of_pos hxy_pos,
                ENNReal.ofReal_rpow_of_pos hxy_pos, sub_eq_add_neg]
            rw [hnum, hden, one_div,
              ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (by linarith [hx.1, hy.2]) _),
              ← Real.rpow_neg (by linarith [hx.1, hy.2]),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.1.le _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hxt : x * (-y) ≤ (x + (-y)) ^ 2 := by nlinarith [hx.1, hy.2]
            calc (x + (-y)) ^ (-(3 / 2 : ℝ))
                = ((x + (-y)) ^ (2 : ℝ)) ^ (-(3 / 4 : ℝ)) := by
                    rw [← Real.rpow_mul (by linarith [hx.1, hy.2])]; norm_num
              _ ≤ (x * (-y)) ^ (-(3 / 4 : ℝ)) := by
                    refine Real.rpow_le_rpow_of_nonpos (mul_pos hx.1 (neg_pos.mpr hy.2)) ?_
                      (by norm_num)
                    simpa [Real.rpow_two] using hxt
              _ = x ^ (-(3 / 4 : ℝ)) * (-y) ^ (-(3 / 4 : ℝ)) :=
                    Real.mul_rpow hx.1.le (neg_pos.mpr hy.2).le
        _ = ∫⁻ x in Ioo (0 : ℝ) 1,
              ENNReal.ofReal (x ^ (-(3 / 4 : ℝ))) * I_pos ∂volume := by
            refine lintegral_congr fun x ↦ ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hneg_eq]
        _ = I_pos * I_pos := lintegral_mul_const' _ _ hlt_rpow.ne
    have hcross1 :
        gagliardoVecCrossEnergy 2 (1 / 4) ((Ω : Set ℝ) ∩ Ici 0) ((Ω : Set ℝ) ∩ Iio 0) u ≤
          I_pos * I_pos := by
      rw [hdom_pos, hdom_neg, gagliardoVecCrossEnergy_def, Measure.restrict_congr_set hIco_ae]
      simpa only [← gagliardoVecCrossEnergy_def] using hcross_pos_neg
    have hcross2 :
        gagliardoVecCrossEnergy 2 (1 / 4) ((Ω : Set ℝ) ∩ Iio 0) ((Ω : Set ℝ) ∩ Ici 0) u ≤
          I_pos * I_pos := by
      rw [hdom_pos, hdom_neg, gagliardoVecCrossEnergy_def]
      simp_rw [Measure.restrict_congr_set hIco_ae]
      have hm : Measurable (fun z : ℝ × ℝ ↦
          ‖u z.1 - u z.2‖ₑ ^ (2 : ℝ) /
            ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 4 : ℝ))) := by
        have hu_m : Measurable u :=
          Measurable.ite measurableSet_Ici measurable_const measurable_const
        exact ((((hu_m.comp measurable_fst).sub (hu_m.comp measurable_snd)).eNorm).pow_const 2).div
          (((measurable_fst.sub measurable_snd).eNorm).pow_const _)
      rw [lintegral_lintegral_swap hm.aemeasurable]
      refine le_trans ?_ hcross_pos_neg
      rw [gagliardoVecCrossEnergy_def]
      exact (lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
        rw [eNorm_sub_rev (u y) (u x), eNorm_sub_rev y x]).le
    have hlt_total : gagliardoVecEnergy 2 (1 / 4) (Ω : Set ℝ) u < ⊤ :=
      hsplit.trans_lt (by
        rw [hz1, hz2, zero_add, zero_add]
        exact (add_le_add hcross1 hcross2).trans_lt
          (ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top hlt_rpow hlt_rpow, ENNReal.mul_lt_top hlt_rpow hlt_rpow⟩))
    exact hlt_total.ne
  have h_half : ¬ MemHs Ω (1 / 2) u := by
    rw [memHs_iff_memWsp Ω (by norm_num) (by norm_num), memWsp_def]
    rintro ⟨_, hfin⟩
    apply hfin
    rw [gagliardoEnergy_def]
    have hinv_top : ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal x⁻¹ = ⊤ := by
      have hdiv : ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 (1 / 2)) volume := by
        rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
      by_contra hne
      refine hdiv ⟨((ContinuousOn.inv₀ continuousOn_id
        fun _ (hx : _ ∈ Ioo (0 : ℝ) (1 / 2)) ↦ hx.1.ne').aestronglyMeasurable
        measurableSet_Ioo).congr
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ (Real.rpow_neg_one x).symm), ?_⟩
      refine (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans_lt
        (lt_top_iff_ne_top.mpr hne)
      dsimp only
      rw [Real.rpow_neg_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1)]
    have hlow : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal ((4 : ℝ)⁻¹ * x⁻¹) ≤
          ∫⁻ y in (Ω : Set ℝ),
            ‖u x - u y‖ₑ ^ (2 : ℝ) /
              ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ)) ∂volume := fun x hx ↦ by
      have hsub_y : Ioo (-x) 0 ⊆ (Ω : Set ℝ) := fun y hy ↦
        ⟨by linarith [hx.2, hy.1], by linarith [hy.2]⟩
      calc ENNReal.ofReal ((4 : ℝ)⁻¹ * x⁻¹)
          = ENNReal.ofReal ((2 * x)⁻¹ ^ 2) * volume (Ioo (-x) 0) := by
              rw [Real.volume_Ioo, sub_neg_eq_add, zero_add, ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hx.1.ne']; ring
        _ = ∫⁻ _ in Ioo (-x) 0, ENNReal.ofReal ((2 * x)⁻¹ ^ 2) ∂volume :=
              (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Ioo (-x) 0,
              ‖u x - u y‖ₑ ^ (2 : ℝ) /
                ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ)) ∂volume := by
              refine setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ?_
              have hux : u x = 1 := by simp only [u, hx.1.le, ↓reduceIte]
              have huy : u y = 0 := by simp only [u, not_le.mpr hy.2, ↓reduceIte]
              have hxy_pos : 0 < x - y := by linarith [hx.1, hy.2]
              have hnum : ‖u x - u y‖ₑ ^ (2 : ℝ) = 1 := by simp [hux, huy]
              have hexp : (Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ) = 2 := by
                rw [Module.finrank_self]; norm_num
              have hden : ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ)) =
                  ENNReal.ofReal ((x - y) ^ 2) := by
                rw [hexp, Real.eNorm_eq_ofReal_abs, abs_of_pos hxy_pos,
                  ENNReal.ofReal_rpow_of_pos hxy_pos, Real.rpow_two]
              rw [hnum, hden, one_div, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hxy_pos)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [inv_pow]
              exact inv_anti₀ (sq_pos_of_pos hxy_pos)
                ((sq_le_sq₀ hxy_pos.le (by linarith [hx.1])).2 (by linarith [hy.1]))
        _ ≤ ∫⁻ y in (Ω : Set ℝ),
              ‖u x - u y‖ₑ ^ (2 : ℝ) /
                ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 : ℝ)) ∂volume :=
              lintegral_mono_set hsub_y
    have hsub_x : Ioo (0 : ℝ) (1 / 2) ⊆ (Ω : Set ℝ) := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have htop_lower :
        ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal ((4 : ℝ)⁻¹ * x⁻¹) ∂volume = ⊤ := by
      rw [setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ENNReal.ofReal_mul (by norm_num),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hinv_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne']
    exact top_unique (htop_lower ▸ (setLIntegral_mono' measurableSet_Ioo hlow).trans
      (lintegral_mono_set hsub_x))
  exact ⟨h_quarter, h_half⟩

end Witnesses

end MeasureTheory
end
