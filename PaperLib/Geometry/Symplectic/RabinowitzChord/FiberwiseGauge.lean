/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Symplectic.RabinowitzChord.ModCoriolisHam

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fiberwise Minkowski Gauge and Smoothed Hamiltonian Chord Reduction

Develops the fiberwise Minkowski gauge of `{H = 0}` for a general fiberwise star-shaped
Hamiltonian `H : E × StrongDual ℝ E → ℝ`, smooths its square into a globally regular
quadratic-like Hamiltonian, reduces Hamiltonian chords of the smoothed Hamiltonian to positive-time
cotangent Reeb chords of `(H, 0)`, and instantiates the theory to `modPlanarCoriolisHam h R₀`.

## Main declarations

* `PaperLib.RabinowitzFloer.fiberwiseGauge`: fiberwise Minkowski gauge of `{H = 0}`, with linear
  bounds (`linear_bounds_fiberwiseGauge`, `exists_linear_bounds_fiberwiseGauge`), `C^n` (`1 ≤ n`)
  regularity (`contDiffAt_fiberwiseGauge`), derivative formula (`fderiv_fiberwiseGauge_apply`),
  and Euler homogeneity (`fderiv_fiberwiseGauge_zero_self`).
* `PaperLib.RabinowitzFloer.gaugeSmoothCutoff`,
  `PaperLib.RabinowitzFloer.smoothedFiberwiseGaugeHam`,
  `PaperLib.RabinowitzFloer.smoothedFiberwiseGaugeHamEuclid`: smoothed gauge Hamiltonians and
  quadratic fiber bounds (`exists_quadraticFiberBounds_smoothedFiberwiseGaugeHamEuclid`).
* `PaperLib.RabinowitzFloer.exists_posTime_reebChord_of_smoothedGaugeChord`: general chord
  reduction theorem.
* `PaperLib.RabinowitzFloer.modCoriolisGauge`, `PaperLib.RabinowitzFloer.smoothedGaugeHam`,
  `PaperLib.RabinowitzFloer.smoothedGaugeHamEuclid`, and
  `PaperLib.RabinowitzFloer.exists_posTime_reebChord_modCoriolis_of_smoothedGaugeChord`:
  instantiations to `modPlanarCoriolisHam`.

## References

* H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994,
  doi:10.1007/978-3-0348-8540-9.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  doi:10.1515/9781400873173.
* P. H. Rabinowitz, *Periodic solutions of Hamiltonian systems*, Comm. Pure Appl. Math. 31
  (1978), doi:10.1002/cpa.3160310203.
* K. Cieliebak and U. Frauenfelder, *A Floer homology for exact contact embeddings*, Pacific J.
  Math. 239 (2009), 251–316, doi:10.2140/pjm.2009.239.251.
* K. Cieliebak, U. Frauenfelder, and A. Oancea, *Rabinowitz Floer homology and symplectic
  homology*, Ann. Sci. Éc. Norm. Supér. 43 (2010), 957–1015, doi:10.24033/asens.2137.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval

namespace PaperLib.RabinowitzFloer

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "T*E₂" => E₂ × StrongDual ℝ E₂

private lemma hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s, g s)) (f', g') t :=
  (hf.hasFDerivAt.prodMk hg.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)

private lemma hasDerivWithinAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun u ↦ (f u, g u)) (f', g') s t :=
  (hf.hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp)

/-! ### 1. General Fiberwise Minkowski Gauge -/

section FiberwiseGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fiberwise Minkowski gauge of `{H = 0}` for `H : E × StrongDual ℝ E → ℝ`, defined as the
chosen `r > 0` satisfying `H (x.1, r⁻¹ • x.2) = 0`, and `0` if no such `r > 0` exists. -/
def fiberwiseGauge (H : E × StrongDual ℝ E → ℝ) (x : E × StrongDual ℝ E) : ℝ :=
  @dite ℝ (∃ r : ℝ, 0 < r ∧ H (x.1, r⁻¹ • x.2) = 0)
    (Classical.propDecidable _) (fun hx ↦ Classical.choose hx) (fun _ ↦ 0)

/-- Definitional expansion of `fiberwiseGauge`. -/
theorem fiberwiseGauge_def (H : E × StrongDual ℝ E → ℝ) (x : E × StrongDual ℝ E) :
    fiberwiseGauge H x =
      @dite ℝ (∃ r : ℝ, 0 < r ∧ H (x.1, r⁻¹ • x.2) = 0)
        (Classical.propDecidable _) (fun hx ↦ Classical.choose hx) (fun _ ↦ 0) := by
  rw [fiberwiseGauge]

/-- Non-negativity of `fiberwiseGauge H x` everywhere on `E × StrongDual ℝ E`. -/
theorem fiberwiseGauge_nonneg (H : E × StrongDual ℝ E → ℝ) (x : E × StrongDual ℝ E) :
    0 ≤ fiberwiseGauge H x := by
  classical rw [fiberwiseGauge_def]; split_ifs with hx
  · exact (Classical.choose_spec hx).1.le
  · exact le_rfl

/-- Along the zero section `x.2 = 0`, `fiberwiseGauge H (q, 0) = 0` whenever `H (q, 0) ≠ 0`. -/
theorem fiberwiseGauge_zero_snd {H : E × StrongDual ℝ E → ℝ} {q : E} (hq : H (q, 0) ≠ 0) :
    fiberwiseGauge H (q, 0) = 0 := by
  classical rw [fiberwiseGauge_def]; split_ifs with hx
  · exfalso; rcases hx with ⟨r, _, hzero⟩; rw [smul_zero] at hzero; exact hq hzero
  · rfl

private lemma eventually_pos_right_of_hasDerivAt_pos {f : ℝ → ℝ} {a d : ℝ}
    (hf : HasDerivAt f d a) (hf0 : f a = 0) (hd : 0 < d) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo a (a + ε), 0 < f t := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hf.tendsto_slope_zero_right.eventually (isOpen_Ioi.mem_nhds hd)))
  refine ⟨ε, hε, fun t ht ↦ ?_⟩; have hdt : 0 < t - a := sub_pos.mpr ht.1
  have hpos := hp (by rw [Real.dist_eq, sub_zero, abs_of_pos hdt]; linarith [ht.2]) hdt
  simp only [smul_eq_mul, add_sub_cancel, hf0, sub_zero] at hpos
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hdt)).mp
    (by simpa only [add_comm a (t - a), sub_add_cancel] using hpos)

private lemma eventually_neg_left_of_hasDerivAt_pos {f : ℝ → ℝ} {a d : ℝ}
    (hf : HasDerivAt f d a) (hf0 : f a = 0) (hd : 0 < d) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (a - δ) a, f t < 0 := by
  obtain ⟨δ, hδ, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hf.tendsto_slope_zero_left.eventually (isOpen_Ioi.mem_nhds hd)))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩; have hdt : t - a < 0 := sub_neg.mpr ht.2
  have hpos := hp (by rw [Real.dist_eq, sub_zero, abs_of_neg hdt]; linarith [ht.1]) hdt
  simp only [smul_eq_mul, hf0, sub_zero] at hpos
  have hpos' : 0 < (t - a)⁻¹ * f t := by simpa only [add_comm a (t - a), sub_add_cancel] using hpos
  nlinarith [inv_lt_zero.mpr hdt]

private lemma eq_of_zero_of_deriv_pos_at_zeros {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) (hf_pos : ∀ s > 0, f s = 0 → 0 < deriv f s)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hf₁ : f s₁ = 0) (hf₂ : f s₂ = 0) : s₁ = s₂ := by
  by_contra hne; wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · exact this hs₂ hs₁ hf₂ hf₁ (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨ε, hε, hpos_r⟩ := eventually_pos_right_of_hasDerivAt_pos
    ((hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hs₁)).hasDerivAt) hf₁ (hf_pos s₁ hs₁ hf₁)
  have hε_le : s₁ + ε ≤ s₂ := by by_contra h2; push Not at h2; linarith [hpos_r s₂ ⟨hlt, h2⟩]
  set a : ℝ := s₁ + ε / 2 with ha_def; have hfa : 0 < f a := hpos_r a ⟨by linarith, by linarith⟩
  have hf_cont : ContinuousOn f (Set.Icc a s₂) :=
    hf_diff.continuousOn.mono fun t ht ↦ lt_of_lt_of_le hs₁ (by linarith [ht.1])
  obtain ⟨sStar, hsS_mem, hsS_min⟩ := (isCompact_Icc.of_isClosed_subset
    (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    Set.inter_subset_left).exists_isMinOn ⟨s₂, ⟨by linarith, le_rfl⟩, hf₂⟩ continuousOn_id
  have hsS_zero : f sStar = 0 := hsS_mem.2
  have hsS_gt : a < sStar := lt_of_le_of_ne hsS_mem.1.1 fun h ↦ by rw [← h] at hsS_zero; linarith
  have hsS_pos : 0 < sStar := lt_trans hs₁ (by linarith)
  obtain ⟨δ, hδ, hneg_l⟩ := eventually_neg_left_of_hasDerivAt_pos
    ((hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hsS_pos)).hasDerivAt) hsS_zero
    (hf_pos sStar hsS_pos hsS_zero)
  set b : ℝ := sStar - min (δ / 2) ((sStar - a) / 2) with hb_def
  have hb_gt : a < b := by linarith [min_le_right (δ / 2) ((sStar - a) / 2)]
  have hb_lt : b < sStar := by linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hsS_gt))]
  have hfb : f b < 0 := hneg_l b ⟨by linarith [min_le_left (δ / 2) ((sStar - a) / 2)], hb_lt⟩
  obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_Icc' hb_gt.le
    (hf_cont.mono (Set.Icc_subset_Icc_right (hb_lt.le.trans hsS_mem.1.2))) ⟨hfb.le, hfa.le⟩
  exact not_lt_of_ge (hsS_min ⟨⟨hc_mem.1, hc_mem.2.trans (hb_lt.le.trans hsS_mem.1.2)⟩, hfc⟩)
    (lt_of_le_of_lt hc_mem.2 hb_lt)

private lemma ray_deriv_pos_at_zero_gen {H : E × StrongDual ℝ E → ℝ}
    (hH_diff : Differentiable ℝ H) {q : E}
    (hH_liouv : ∀ p : StrongDual ℝ E, H (q, p) = 0 →
      0 < fderiv ℝ H (q, p) (TauCeti.cotangentLiouvilleField (q, p)))
    (p : StrongDual ℝ E) {s : ℝ} (hs : 0 < s) (hzero : H (q, s • p) = 0) :
    0 < deriv (fun t : ℝ ↦ H (q, t • p)) s := by
  have hγ : HasDerivAt (fun t : ℝ ↦ (q, t • p)) ((0 : E), p) s := by
    simpa only [one_smul] using
      hasDerivAt_prodMk (hasDerivAt_const s q) ((hasDerivAt_id' s).smul_const p)
  have hcomp : HasDerivAt (fun t : ℝ ↦ H (q, t • p)) (fderiv ℝ H (q, s • p) (0, p)) s :=
    (hH_diff (q, s • p)).hasFDerivAt.comp_hasDerivAt s hγ
  rw [hcomp.deriv]
  have hsmul : s * fderiv ℝ H (q, s • p) (0, p) =
      fderiv ℝ H (q, s • p) (TauCeti.cotangentLiouvilleField (q, s • p)) := by
    rw [TauCeti.cotangentLiouvilleField_apply, ← smul_eq_mul, ← map_smul]; simp [Prod.smul_mk]
  exact (mul_pos_iff_of_pos_left hs).mp (hsmul ▸ hH_liouv (s • p) hzero)

/-- Existence and positivity of `fiberwiseGauge H x` along any fiber ray where `H (x.1, 0) < 0`
and `H (x.1, s • x.2) ≥ 0` for some `s > 0`, together with the zero-level identity
`H (x.1, (fiberwiseGauge H x)⁻¹ • x.2) = 0`. -/
theorem fiberwiseGauge_pos_and_eq_zero {H : E × StrongDual ℝ E → ℝ} {x : E × StrongDual ℝ E}
    (hH_cont : Continuous fun s : ℝ ↦ H (x.1, s • x.2)) (hH_zero : H (x.1, 0) < 0)
    (hH_coerc : ∃ s : ℝ, 0 < s ∧ 0 ≤ H (x.1, s • x.2)) :
    0 < fiberwiseGauge H x ∧ H (x.1, (fiberwiseGauge H x)⁻¹ • x.2) = 0 := by
  classical obtain ⟨sHi, hsHi_pos, hsHi_nn⟩ := hH_coerc
  obtain ⟨s₀, hs₀_mem, hfs₀⟩ := intermediate_value_Icc hsHi_pos.le hH_cont.continuousOn
    ⟨by simpa only [zero_smul] using hH_zero.le, hsHi_nn⟩
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 fun h0 ↦ by
    dsimp at hfs₀; rw [← h0, zero_smul] at hfs₀; linarith
  have hex : ∃ r : ℝ, 0 < r ∧ H (x.1, r⁻¹ • x.2) = 0 :=
    ⟨s₀⁻¹, inv_pos.mpr hs₀_pos, by simpa only [inv_inv] using hfs₀⟩
  rw [fiberwiseGauge_def, dite_eq_left hex]; exact Classical.choose_spec hex

private lemma fiberwiseGauge_pos_and_eq_zero_cont {H : E × StrongDual ℝ E → ℝ}
    (hH_cont : Continuous H) {x : E × StrongDual ℝ E} (hH_zero : H (x.1, 0) < 0)
    (hH_coerc : ∃ s : ℝ, 0 < s ∧ 0 ≤ H (x.1, s • x.2)) :
    0 < fiberwiseGauge H x ∧ H (x.1, (fiberwiseGauge H x)⁻¹ • x.2) = 0 :=
  fiberwiseGauge_pos_and_eq_zero
    (hH_cont.comp (continuous_const.prodMk (continuous_id.smul continuous_const))) hH_zero hH_coerc

/-- Uniqueness of the positive fiberwise scaling `r > 0` placing `(x.1, r⁻¹ • x.2)` on `{H = 0}`
under Liouville transversality `dH(Y) > 0` along `{H = 0}`. -/
theorem fiberwiseGauge_eq_of_level {H : E × StrongDual ℝ E → ℝ} {x : E × StrongDual ℝ E}
    (hH_diff : Differentiable ℝ H) (hH_zero : H (x.1, 0) < 0)
    (hH_liouv : ∀ p : StrongDual ℝ E, H (x.1, p) = 0 →
      0 < fderiv ℝ H (x.1, p) (TauCeti.cotangentLiouvilleField (x.1, p)))
    {r : ℝ} (hr : 0 < r) (hlevel : H (x.1, r⁻¹ • x.2) = 0) :
    fiberwiseGauge H x = r := by
  obtain ⟨hρ_pos, hρ_lv⟩ :=
    fiberwiseGauge_pos_and_eq_zero_cont hH_diff.continuous hH_zero ⟨r⁻¹, inv_pos.mpr hr, hlevel.ge⟩
  have hf_diff : DifferentiableOn ℝ (fun s : ℝ ↦ H (x.1, s • x.2)) (Set.Ioi 0) :=
    (hH_diff.comp ((differentiable_const x.1).prodMk
      (differentiable_id.smul_const x.2))).differentiableOn
  exact inv_injective (eq_of_zero_of_deriv_pos_at_zeros hf_diff
    (fun s hs h0 ↦ ray_deriv_pos_at_zero_gen hH_diff hH_liouv x.2 hs h0)
    (inv_pos.mpr hρ_pos) (inv_pos.mpr hr) hρ_lv hlevel)

/-- Positive `1`-homogeneity of `fiberwiseGauge H` in the fiber variable. -/
theorem fiberwiseGauge_smul_snd {H : E × StrongDual ℝ E → ℝ}
    (hH_diff : Differentiable ℝ H) {q : E} (hH_zero : H (q, 0) < 0)
    (hH_liouv : ∀ p : StrongDual ℝ E, H (q, p) = 0 →
      0 < fderiv ℝ H (q, p) (TauCeti.cotangentLiouvilleField (q, p)))
    (p : StrongDual ℝ E) (hH_coerc : p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    {c : ℝ} (hc : 0 < c) :
    fiberwiseGauge H (q, c • p) = c * fiberwiseGauge H (q, p) := by
  by_cases hp : p = 0
  · subst hp; rw [smul_zero, fiberwiseGauge_zero_snd hH_zero.ne, mul_zero]
  · obtain ⟨hρ_pos, _⟩ :=
      fiberwiseGauge_pos_and_eq_zero_cont hH_diff.continuous (x := (q, p)) hH_zero (hH_coerc hp)
    refine fiberwiseGauge_eq_of_level hH_diff hH_zero hH_liouv (mul_pos hc hρ_pos) ?_
    rwa [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Explicit linear fiber bounds `rMax⁻¹ * ‖x.2‖ ≤ fiberwiseGauge H x ≤ rMin⁻¹ * ‖x.2‖` when
`{H = 0}` is uniformly confined to the fiber annulus `rMin ≤ ‖p‖ ≤ rMax`. -/
theorem linear_bounds_fiberwiseGauge {H : E × StrongDual ℝ E → ℝ}
    (hH_cont : Continuous H) {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrMax : rMin ≤ rMax)
    (h_neg : ∀ q p, ‖p‖ < rMin → H (q, p) < 0)
    (h_pos : ∀ q p, rMax < ‖p‖ → 0 < H (q, p)) (x : E × StrongDual ℝ E) :
    rMax⁻¹ * ‖x.2‖ ≤ fiberwiseGauge H x ∧ fiberwiseGauge H x ≤ rMin⁻¹ * ‖x.2‖ := by
  have hrMax_p := lt_of_lt_of_le hrMin hrMax
  by_cases hp : x.2 = 0
  · rcases x with ⟨q, p⟩; dsimp at hp; subst hp
    rw [fiberwiseGauge_zero_snd (h_neg q 0 (by simpa only [norm_zero] using hrMin)).ne,
      norm_zero, mul_zero, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · have hp_p := norm_pos_iff.mpr hp
    have hcoerc : ∃ s : ℝ, 0 < s ∧ 0 ≤ H (x.1, s • x.2) := by
      refine ⟨(rMax + 1) / ‖x.2‖, div_pos (by linarith) hp_p, (h_pos x.1 _ ?_).le⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp_p.ne']; linarith
    obtain ⟨hρ_p, _⟩ := fiberwiseGauge_pos_and_eq_zero_cont hH_cont
      (h_neg x.1 0 (by simpa only [norm_zero] using hrMin)) hcoerc
    set r := fiberwiseGauge H x
    have ht_eq : ‖r⁻¹ • x.2‖ = r⁻¹ * ‖x.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_p.le)]
    have hrMin_le : rMin ≤ ‖r⁻¹ • x.2‖ := by_contra fun h ↦ by linarith [h_neg x.1 _ (not_le.mp h)]
    have ht_le : ‖r⁻¹ • x.2‖ ≤ rMax := by_contra fun h ↦ by linarith [h_pos x.1 _ (not_le.mp h)]
    constructor
    · have h1 := mul_le_mul_of_nonneg_right (ht_eq ▸ ht_le) hρ_p.le
      rw [mul_comm _ ‖x.2‖, mul_assoc, inv_mul_cancel₀ hρ_p.ne', mul_one] at h1
      exact (inv_mul_le_iff₀ hrMax_p).mpr h1
    · have h1 := mul_le_mul_of_nonneg_right (ht_eq ▸ hrMin_le) hρ_p.le
      rw [mul_comm _ ‖x.2‖, mul_assoc, inv_mul_cancel₀ hρ_p.ne', mul_one] at h1
      exact (le_inv_mul_iff₀ hrMin).mpr h1

/-- Existential linear fiber bounds `c₁ * ‖x.2‖ ≤ fiberwiseGauge H x ≤ c₂ * ‖x.2‖` under
uniform annular confinement of `{H = 0}`. -/
theorem exists_linear_bounds_fiberwiseGauge {H : E × StrongDual ℝ E → ℝ}
    (hH_cont : Continuous H) {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrMax : rMin ≤ rMax)
    (h_neg : ∀ q p, ‖p‖ < rMin → H (q, p) < 0) (h_pos : ∀ q p, rMax < ‖p‖ → 0 < H (q, p)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x : E × StrongDual ℝ E, c₁ * ‖x.2‖ ≤ fiberwiseGauge H x ∧
        fiberwiseGauge H x ≤ c₂ * ‖x.2‖ :=
  ⟨rMax⁻¹, rMin⁻¹, inv_pos.mpr (lt_of_lt_of_le hrMin hrMax), inv_anti₀ hrMin hrMax,
    linear_bounds_fiberwiseGauge hH_cont hrMin hrMax h_neg h_pos⟩

section Regularity

variable [CompleteSpace E]

private def lowerTriEquiv (A : (E × StrongDual ℝ E) →L[ℝ] ℝ) {b : ℝ} (hb : b ≠ 0) :
    ((E × StrongDual ℝ E) × ℝ) ≃L[ℝ] ((E × StrongDual ℝ E) × ℝ) where
  toFun v := (v.1, A v.1 + b * v.2)
  invFun w := (w.1, b⁻¹ * (w.2 - A w.1))
  map_add' _ _ := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
  map_smul' _ _ := Prod.ext rfl
    (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]; ring)
  left_inv _ := Prod.ext rfl (by dsimp; field_simp [hb]; ring)
  right_inv _ := Prod.ext rfl (by dsimp; field_simp [hb]; ring)
  continuous_toFun := continuous_fst.prodMk
    ((A.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (continuous_const.mul (continuous_snd.sub (A.continuous.comp continuous_fst)))

omit [CompleteSpace E] in
private lemma hasFDerivAt_inv_smul_snd (x : E × StrongDual ℝ E) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    HasFDerivAt (fun w : (E × StrongDual ℝ E) × ℝ ↦ (w.1.1, w.2⁻¹ • w.1.2))
      (((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).comp
          (ContinuousLinearMap.fst ℝ (E × StrongDual ℝ E) ℝ)).prod
        (r₀⁻¹ • ((ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).comp
            (ContinuousLinearMap.fst ℝ (E × StrongDual ℝ E) ℝ)) -
          ((r₀⁻¹ ^ 2) • (ContinuousLinearMap.snd ℝ (E × StrongDual ℝ E) ℝ)).smulRight x.2))
      (x, r₀) := by
  have hinv : HasFDerivAt (fun w : (E × StrongDual ℝ E) × ℝ ↦ w.2⁻¹)
      ((-r₀⁻¹ ^ 2) • ContinuousLinearMap.snd ℝ (E × StrongDual ℝ E) ℝ) (x, r₀) :=
    ((hasDerivAt_inv hr₀).comp_hasFDerivAt (x, r₀)
      (ContinuousLinearMap.snd ℝ (E × StrongDual ℝ E) ℝ).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by
        simp only [smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]; ring)
  refine (((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).hasFDerivAt.comp (x, r₀)
    (ContinuousLinearMap.fst ℝ (E × StrongDual ℝ E) ℝ).hasFDerivAt).prodMk
    (hinv.smul ((ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)).hasFDerivAt.comp (x, r₀)
      (ContinuousLinearMap.fst ℝ (E × StrongDual ℝ E) ℝ).hasFDerivAt))).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ Prod.ext rfl ?_)
  simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [neg_mul, neg_smul, sub_eq_add_neg]

private lemma fiberwiseGauge_localInverse_spec {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ n H) (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    {x : E × StrongDual ℝ E} (hx : x.2 ≠ 0) :
    ContDiffAt ℝ n (fiberwiseGauge H) x ∧
    HasFDerivAt (fiberwiseGauge H)
      (let r := fiberwiseGauge H x
       let y : E × StrongDual ℝ E := (x.1, r⁻¹ • x.2)
       let Δ := fderiv ℝ H y (TauCeti.cotangentLiouvilleField y)
       (r / Δ) • ((fderiv ℝ H y).comp
         (((ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).prod
           (r⁻¹ • ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)))))) x := by
  have hn_ne : n ≠ 0 := fun h0 ↦ absurd (h0 ▸ hn) (by decide)
  have hH_diff : Differentiable ℝ H := (hH_cd.of_le hn).differentiable one_ne_zero
  set r₀ := fiberwiseGauge H x; set y := (x.1, r₀⁻¹ • x.2)
  obtain ⟨hr_pos, hr_lv⟩ :=
    fiberwiseGauge_pos_and_eq_zero_cont hH_diff.continuous (hH_zero x.1) (hH_coerc x.1 x.2 hx)
  set Δ := fderiv ℝ H y (TauCeti.cotangentLiouvilleField y); have hΔ_pos := hH_liouv y hr_lv
  let b := -r₀⁻¹ * Δ
  have hb_ne := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hr_pos.ne')) hΔ_pos.ne'
  let M : (E × StrongDual ℝ E) →L[ℝ] (E × StrongDual ℝ E) :=
    (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).prod
      (r₀⁻¹ • ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))
  let A := (fderiv ℝ H y).comp M
  let Φ (w : (E × StrongDual ℝ E) × ℝ) : (E × StrongDual ℝ E) × ℝ :=
    (w.1, H (w.1.1, w.2⁻¹ • w.1.2))
  have hΦ_sm : ContDiffAt ℝ n Φ (x, r₀) := contDiffAt_fst.prodMk (hH_cd.contDiffAt.comp (x, r₀)
    ((contDiffAt_fst.comp (x, r₀) contDiffAt_fst).prodMk
      (((contDiffAt_inv ℝ hr_pos.ne').comp (x, r₀) contDiffAt_snd).smul
        (contDiffAt_snd.comp (x, r₀) contDiffAt_fst))))
  have hΦ_fd : HasFDerivAt Φ ((lowerTriEquiv A hb_ne :
      ((E × StrongDual ℝ E) × ℝ) ≃L[ℝ] _) : ((E × StrongDual ℝ E) × ℝ) →L[ℝ] _) (x, r₀) := by
    refine ((ContinuousLinearMap.fst ℝ (E × StrongDual ℝ E) ℝ).hasFDerivAt.prodMk
      ((hH_diff y).hasFDerivAt.comp (x, r₀) (hasFDerivAt_inv_smul_snd x hr_pos.ne'))).congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ Prod.ext rfl ?_)
    change fderiv ℝ H y (δ.1.1, r₀⁻¹ • δ.1.2 - (r₀⁻¹ ^ 2 * δ.2) • x.2) = A δ.1 + b * δ.2
    have hsplit : (δ.1.1, r₀⁻¹ • δ.1.2 - (r₀⁻¹ ^ 2 * δ.2) • x.2) =
        M δ.1 + (-r₀⁻¹ * δ.2) • TauCeti.cotangentLiouvilleField y := by
      refine Prod.ext (by simp [M, TauCeti.cotangentLiouvilleField_apply]) (by
        simp only [M, y, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
          smul_apply, TauCeti.cotangentLiouvilleField_apply, Prod.snd_add, Prod.smul_snd, smul_smul]
        ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring)
    rw [hsplit, map_add, map_smul, smul_eq_mul]; simp only [A, b, Δ, ContinuousLinearMap.comp_apply]
    ring
  have hΦ_st := hΦ_sm.hasStrictFDerivAt hΦ_fd hn_ne
  have hΦ_val : Φ (x, r₀) = (x, 0) := Prod.ext rfl hr_lv
  let g := hΦ_sm.localInverse hΦ_fd hn_ne
  have hg_sm : ContDiffAt ℝ n g (x, 0) := hΦ_val ▸ hΦ_sm.to_localInverse hΦ_fd hn_ne
  have hg_st := hΦ_val ▸ hΦ_st.to_localInverse
  have hg_right := hΦ_val ▸ hΦ_st.eventually_right_inverse
  have hg_val : g (x, 0) = (x, r₀) := hΦ_val ▸ hΦ_st.localInverse_apply_image
  let ι : E × StrongDual ℝ E → (E × StrongDual ℝ E) × ℝ := (·, 0)
  have hι_cont : ContinuousAt ι x := (continuous_id.prodMk continuous_const).continuousAt
  have hpos_ev : ∀ᶠ z in 𝓝 x, 0 < (g (ι z)).2 :=
    (continuousAt_snd.comp (hg_st.continuousAt.comp (f := ι) (x := x) hι_cont)).eventually
      (isOpen_Ioi.mem_nhds (by change 0 < (g (x, 0)).2; rw [hg_val]; exact hr_pos))
  have hev : fiberwiseGauge H =ᶠ[𝓝 x] fun z ↦ (g (ι z)).2 := by
    filter_upwards [hpos_ev, hι_cont.eventually hg_right] with z hz_pos hz_eq
    have hsnd := congrArg Prod.snd hz_eq
    dsimp [Φ] at hsnd; rw [congrArg Prod.fst hz_eq] at hsnd
    exact fiberwiseGauge_eq_of_level hH_diff (hH_zero z.1) (fun p hp ↦ hH_liouv (z.1, p) hp)
      hz_pos hsnd
  refine ⟨(contDiffAt_snd.comp x
    (hg_sm.comp x (contDiffAt_id.prodMk contDiffAt_const))).congr_of_eventuallyEq hev, ?_⟩
  refine (((ContinuousLinearMap.snd ℝ (E × StrongDual ℝ E) ℝ).hasFDerivAt.comp x
    (hg_st.hasFDerivAt.comp x
      (ContinuousLinearMap.inl ℝ (E × StrongDual ℝ E) ℝ).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ ?_)).congr_of_eventuallyEq hev
  change b⁻¹ * (0 - A δ) = (r₀ / Δ) * A δ; dsimp [b]; field_simp [hr_pos.ne', hΔ_pos.ne']; ring

/-- Higher regularity (`ContDiffAt ℝ n` for `1 ≤ n`) of `fiberwiseGauge H` away from `x.2 = 0`
when `E` is complete and `H` is `C^n` and fiberwise star-shaped. -/
theorem contDiffAt_fiberwiseGauge {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ n H) (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    {x : E × StrongDual ℝ E} (hx : x.2 ≠ 0) :
    ContDiffAt ℝ n (fiberwiseGauge H) x :=
  (fiberwiseGauge_localInverse_spec hn hH_cd hH_zero hH_liouv hH_coerc hx).1

/-- Explicit Fréchet derivative identity for `fiberwiseGauge H` away from the zero section. -/
theorem fderiv_fiberwiseGauge_apply {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ 1 H)
    (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    {x : E × StrongDual ℝ E} (hx : x.2 ≠ 0) (δq : E) (δp : StrongDual ℝ E) :
    fderiv ℝ (fiberwiseGauge H) x (δq, δp) =
      (fiberwiseGauge H x *
          fderiv ℝ H (x.1, (fiberwiseGauge H x)⁻¹ • x.2) (δq, 0) +
        fderiv ℝ H (x.1, (fiberwiseGauge H x)⁻¹ • x.2) (0, δp)) /
        fderiv ℝ H (x.1, (fiberwiseGauge H x)⁻¹ • x.2)
          (TauCeti.cotangentLiouvilleField (x.1, (fiberwiseGauge H x)⁻¹ • x.2)) := by
  have hfd := (fiberwiseGauge_localInverse_spec le_rfl hH_cd hH_zero hH_liouv hH_coerc hx).2
  set r := fiberwiseGauge H x; set y := (x.1, r⁻¹ • x.2)
  have hr_ne : r ≠ 0 := (fiberwiseGauge_pos_and_eq_zero_cont hH_cd.continuous (hH_zero x.1)
    (hH_coerc x.1 x.2 hx)).1.ne'
  rw [hfd.fderiv]; set Δ := fderiv ℝ H y (TauCeti.cotangentLiouvilleField y)
  change (r / Δ) * fderiv ℝ H y (δq, r⁻¹ • δp) =
    (r * fderiv ℝ H y (δq, 0) + fderiv ℝ H y (0, δp)) / Δ
  rw [show (δq, r⁻¹ • δp) = (δq, (0 : StrongDual ℝ E)) + r⁻¹ • ((0 : E), δp) from
    Prod.ext (by simp) (by simp), map_add, map_smul, smul_eq_mul]; field_simp [hr_ne]

/-- Euler homogeneity identity `d(ρ_H)_x(0, x.2) = ρ_H(x)` for `x.2 ≠ 0`. -/
theorem fderiv_fiberwiseGauge_zero_self {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ 1 H)
    (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    {x : E × StrongDual ℝ E} (hx : x.2 ≠ 0) :
    fderiv ℝ (fiberwiseGauge H) x (0, x.2) = fiberwiseGauge H x := by
  set r := fiberwiseGauge H x; set y := (x.1, r⁻¹ • x.2)
  obtain ⟨hr_pos, hr_level⟩ :=
    fiberwiseGauge_pos_and_eq_zero_cont hH_cd.continuous (hH_zero x.1) (hH_coerc x.1 x.2 hx)
  rw [fderiv_fiberwiseGauge_apply hH_cd hH_zero hH_liouv hH_coerc hx 0 x.2]
  have hΔ_pos := hH_liouv y hr_level
  have hscale : ((0 : E), x.2) = r • TauCeti.cotangentLiouvilleField y := by
    rw [TauCeti.cotangentLiouvilleField_apply]
    exact Prod.ext (by simp) (by
      simp only [y, Prod.smul_snd, smul_smul]; rw [mul_inv_cancel₀ hr_pos.ne', one_smul])
  rw [show ((0 : E), (0 : StrongDual ℝ E)) = 0 from rfl, map_zero, mul_zero, zero_add, hscale,
    map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hΔ_pos.ne']

end Regularity

end FiberwiseGauge

/-! ### 2. Integrated Cutoff and Smoothed Quadratic-Like Gauge Hamiltonian -/

section SmoothedGaugeHam

/-- Smooth integrated cutoff `ψ(s) = ∫₀ˢ smoothTransition (u - 1) du`, vanishing identically on
`(-∞, 1]` and asymptotic to `s` as `s → +∞`. -/
def gaugeSmoothCutoff (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, Real.smoothTransition (u - 1)

/-- Definitional expansion of `gaugeSmoothCutoff`. -/
theorem gaugeSmoothCutoff_def (s : ℝ) :
    gaugeSmoothCutoff s = ∫ u in (0 : ℝ)..s, Real.smoothTransition (u - 1) := by
  rw [gaugeSmoothCutoff]

private lemma continuous_smoothTransition_sub_one :
    Continuous fun u : ℝ ↦ Real.smoothTransition (u - 1) :=
  (Real.smoothTransition.contDiff (n := 0)).continuous.comp (continuous_id.sub continuous_const)

/-- Exact derivative of `gaugeSmoothCutoff`: `ψ'(s) = smoothTransition (s - 1)`. -/
theorem hasDerivAt_gaugeSmoothCutoff (s : ℝ) :
    HasDerivAt gaugeSmoothCutoff (Real.smoothTransition (s - 1)) s :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_smoothTransition_sub_one.intervalIntegrable 0 s)
    (continuous_smoothTransition_sub_one.stronglyMeasurableAtFilter volume (𝓝 s))
    continuous_smoothTransition_sub_one.continuousAt

/-- `gaugeSmoothCutoff` is `C^∞` on `ℝ`. -/
theorem contDiff_infty_gaugeSmoothCutoff : ContDiff ℝ ∞ gaugeSmoothCutoff := by
  rw [contDiff_infty]; intro m; induction m with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_gaugeSmoothCutoff s).continuousAt
  | succ m _ =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_gaugeSmoothCutoff s).differentiableAt, by simp, ?_⟩
    rw [show deriv gaugeSmoothCutoff = fun s : ℝ ↦ Real.smoothTransition (s - 1) from
      funext fun s ↦ (hasDerivAt_gaugeSmoothCutoff s).deriv]
    exact (Real.smoothTransition.contDiff (n := m)).comp (contDiff_id.sub contDiff_const)

/-- `gaugeSmoothCutoff` is `C^n` on `ℝ` for every `n : ℕ∞`. -/
theorem contDiff_gaugeSmoothCutoff {n : ℕ∞} : ContDiff ℝ n gaugeSmoothCutoff :=
  contDiff_infty_gaugeSmoothCutoff.of_le (WithTop.coe_le_coe.mpr le_top)

/-- `gaugeSmoothCutoff s = 0` for all `s ≤ 1`. -/
theorem gaugeSmoothCutoff_eq_zero_of_le_one {s : ℝ} (hs : s ≤ 1) : gaugeSmoothCutoff s = 0 := by
  rw [gaugeSmoothCutoff_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun _ hu ↦
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hu.2.trans (max_le zero_le_one hs))),
    intervalIntegral.integral_zero]

/-- `gaugeSmoothCutoff 0 = 0`. -/
@[simp] theorem gaugeSmoothCutoff_zero : gaugeSmoothCutoff 0 = 0 :=
  gaugeSmoothCutoff_eq_zero_of_le_one zero_le_one

/-- `gaugeSmoothCutoff 1 = 0`. -/
@[simp] theorem gaugeSmoothCutoff_one : gaugeSmoothCutoff 1 = 0 :=
  gaugeSmoothCutoff_eq_zero_of_le_one le_rfl

/-- Non-negativity and linear upper bound `0 ≤ gaugeSmoothCutoff s ≤ s` for `s ≥ 0`. -/
theorem gaugeSmoothCutoff_nonneg_and_le {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ gaugeSmoothCutoff s ∧ gaugeSmoothCutoff s ≤ s := by
  rw [gaugeSmoothCutoff_def]
  refine ⟨intervalIntegral.integral_nonneg hs fun _ _ ↦ Real.smoothTransition.nonneg _, ?_⟩
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] using
    intervalIntegral.integral_mono_on hs
      (continuous_smoothTransition_sub_one.intervalIntegrable (μ := volume) 0 s)
      (continuous_const.intervalIntegrable (μ := volume) 0 s) fun _ _ ↦
        Real.smoothTransition.le_one _

/-- Asymptotic lower bound `s - 2 ≤ gaugeSmoothCutoff s` for all `s ≥ 0`. -/
theorem sub_two_le_gaugeSmoothCutoff {s : ℝ} (hs : 0 ≤ s) : s - 2 ≤ gaugeSmoothCutoff s := by
  by_cases h2 : s ≤ 2
  · linarith [(gaugeSmoothCutoff_nonneg_and_le hs).1]
  · push Not at h2; rw [gaugeSmoothCutoff_def]
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (continuous_smoothTransition_sub_one.intervalIntegrable (μ := volume) 0 2)
      (continuous_smoothTransition_sub_one.intervalIntegrable (μ := volume) 2 s)
    have h1 : 0 ≤ ∫ u in (0 : ℝ)..2, Real.smoothTransition (u - 1) :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.smoothTransition.nonneg _
    have h2' : (∫ u in (2 : ℝ)..s, Real.smoothTransition (u - 1)) = s - 2 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun u hu ↦
        Real.smoothTransition.one_of_one_le (by rw [uIcc_of_le h2.le] at hu; linarith [hu.1])]
      simp
    linarith

/-- Convexity bound `gaugeSmoothCutoff s ≤ s * Real.smoothTransition (s - 1)` for `s ≥ 0`. -/
theorem gaugeSmoothCutoff_le_mul_smoothTransition {s : ℝ} (hs : 0 ≤ s) :
    gaugeSmoothCutoff s ≤ s * Real.smoothTransition (s - 1) := by
  rw [gaugeSmoothCutoff_def]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using
    intervalIntegral.integral_mono_on hs
      (continuous_smoothTransition_sub_one.intervalIntegrable (μ := volume) 0 s)
      (continuous_const.intervalIntegrable (μ := volume) 0 s) fun _ hu ↦
        Real.smoothTransition.monotone (sub_le_sub_right hu.2 1)

/-- Strict monotonicity of `gaugeSmoothCutoff` on `[1, ∞)`. -/
theorem gaugeSmoothCutoff_strictMonoOn_Ici : StrictMonoOn gaugeSmoothCutoff (Set.Ici 1) := by
  intro a ha b _ hab; set m : ℝ := (a + b) / 2 with hm_def; have ha1 : (1 : ℝ) ≤ a := ha
  have hI (u v : ℝ) := continuous_smoothTransition_sub_one.intervalIntegrable (μ := volume) u v
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a b)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (hI a m) (hI m b)
  have hnn : 0 ≤ ∫ u in a..m, Real.smoothTransition (u - 1) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ Real.smoothTransition.nonneg _
  have hpm := Real.smoothTransition.pos_of_pos (sub_pos.mpr (by linarith : 1 < m))
  have htl : (b - m) * Real.smoothTransition (m - 1) ≤
      ∫ u in m..b, Real.smoothTransition (u - 1) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on (by linarith : m ≤ b)
        (continuous_const.intervalIntegrable (μ := volume) m b) (hI m b) fun _ hu ↦
          Real.smoothTransition.monotone (sub_le_sub_right hu.1 1)
  have hpt := mul_pos (by linarith : 0 < b - m) hpm
  rw [gaugeSmoothCutoff_def, gaugeSmoothCutoff_def]; linarith

/-- Positivity characterization `0 < gaugeSmoothCutoff s ↔ 1 < s`. -/
theorem gaugeSmoothCutoff_pos_iff (s : ℝ) : 0 < gaugeSmoothCutoff s ↔ 1 < s := by
  refine ⟨fun hp ↦ by_contra fun hle ↦ ?_, fun hs ↦ ?_⟩
  · push Not at hle; rw [gaugeSmoothCutoff_eq_zero_of_le_one hle] at hp; exact lt_irrefl 0 hp
  · linarith [gaugeSmoothCutoff_one, gaugeSmoothCutoff_strictMonoOn_Ici Set.self_mem_Ici hs.le hs]

section GeneralSmoothedHam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smoothed quadratic-like Hamiltonian `G_H(x) = (1 / 2) * ψ(ρ_H(x)²)` on
`E × StrongDual ℝ E`. -/
def smoothedFiberwiseGaugeHam (H : E × StrongDual ℝ E → ℝ) (x : E × StrongDual ℝ E) : ℝ :=
  1 / 2 * gaugeSmoothCutoff (fiberwiseGauge H x ^ 2)

/-- Definitional expansion of `smoothedFiberwiseGaugeHam`. -/
theorem smoothedFiberwiseGaugeHam_def (H : E × StrongDual ℝ E → ℝ) (x : E × StrongDual ℝ E) :
    smoothedFiberwiseGaugeHam H x = 1 / 2 * gaugeSmoothCutoff (fiberwiseGauge H x ^ 2) := by
  rw [smoothedFiberwiseGaugeHam]

/-- Along the zero section `x.2 = 0`, `smoothedFiberwiseGaugeHam H (q, 0) = 0` whenever
`H (q, 0) ≠ 0`. -/
theorem smoothedFiberwiseGaugeHam_zero_snd {H : E × StrongDual ℝ E → ℝ} {q : E}
    (hq : H (q, 0) ≠ 0) : smoothedFiberwiseGaugeHam H (q, 0) = 0 := by
  rw [smoothedFiberwiseGaugeHam_def, fiberwiseGauge_zero_snd hq, zero_pow two_ne_zero,
    gaugeSmoothCutoff_zero, mul_zero]

private lemma smoothedFiberwiseGaugeHam_eventually_zero_near_zero_snd
    {H : E × StrongDual ℝ E → ℝ} (hH_cont : Continuous H) (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    (q : E) : smoothedFiberwiseGaugeHam H =ᶠ[𝓝 (q, (0 : StrongDual ℝ E))] fun _ ↦ (0 : ℝ) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hH_cont continuous_const)
    (q, (0 : StrongDual ℝ E)) (hH_zero q)
  filter_upwards [Metric.ball_mem_nhds (q, (0 : StrongDual ℝ E)) hδ] with z hz
  have hρ_nn := fiberwiseGauge_nonneg H z
  have hρ_lt : fiberwiseGauge H z < 1 := by
    by_cases hz2 : z.2 = 0
    · rcases z with ⟨z1, z2⟩; dsimp at hz2; subst hz2
      rw [fiberwiseGauge_zero_snd (hH_zero z1).ne]; exact zero_lt_one
    · obtain ⟨hρ_pos, _⟩ :=
        fiberwiseGauge_pos_and_eq_zero_cont hH_cont (hH_zero z.1) (hH_coerc z.1 z.2 hz2)
      by_contra hge; push Not at hge
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hz
      linarith [show H (z.1, (fiberwiseGauge H z)⁻¹ • z.2) < 0 from hball (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
        exact ⟨hz.1, (mul_le_of_le_one_left (norm_nonneg _)
          ((inv_le_one_iff₀).mpr (Or.inr hge))).trans_lt hz.2⟩)]
  rw [smoothedFiberwiseGaugeHam_def, gaugeSmoothCutoff_eq_zero_of_le_one (by nlinarith), mul_zero]

/-- Global `C^n` (`1 ≤ n ≤ ∞`) regularity of `smoothedFiberwiseGaugeHam H` on
`E × StrongDual ℝ E` when `E` is complete and `H` is `C^n` and fiberwise star-shaped. -/
theorem contDiff_smoothedFiberwiseGaugeHam [CompleteSpace E] {n : ℕ∞} (hn : 1 ≤ n)
    {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ n H) (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p)) :
    ContDiff ℝ n (smoothedFiberwiseGaugeHam H) := by
  rw [contDiff_iff_contDiffAt]; intro x; by_cases hx : x.2 = 0
  · rcases x with ⟨q, p⟩; dsimp at hx; subst hx; exact contDiffAt_const.congr_of_eventuallyEq
      (smoothedFiberwiseGaugeHam_eventually_zero_near_zero_snd hH_cd.continuous hH_zero hH_coerc q)
  · exact (contDiffAt_const.mul ((contDiff_gaugeSmoothCutoff (n := n)).contDiffAt.comp x
      ((contDiffAt_fiberwiseGauge (WithTop.coe_le_coe.mpr hn) hH_cd hH_zero hH_liouv hH_coerc
        hx).pow 2))).congr_of_eventuallyEq (Eventually.of_forall (smoothedFiberwiseGaugeHam_def H))

/-- Exact Fréchet derivative of `smoothedFiberwiseGaugeHam H` at any point `x` with `x.2 ≠ 0`. -/
theorem fderiv_smoothedFiberwiseGaugeHam_apply_of_ne_zero [CompleteSpace E]
    {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ 1 H) (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    {x : E × StrongDual ℝ E} (hx : x.2 ≠ 0) (δ : E × StrongDual ℝ E) :
    fderiv ℝ (smoothedFiberwiseGaugeHam H) x δ =
      Real.smoothTransition (fiberwiseGauge H x ^ 2 - 1) *
        fiberwiseGauge H x * fderiv ℝ (fiberwiseGauge H) x δ := by
  have hρ := ((contDiffAt_fiberwiseGauge le_rfl hH_cd hH_zero hH_liouv hH_coerc hx).differentiableAt
    one_ne_zero).hasFDerivAt
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * fiberwiseGauge H x) (fiberwiseGauge H x) := by
    simpa using hasDerivAt_pow 2 (fiberwiseGauge H x)
  have hψ := ((hasDerivAt_gaugeSmoothCutoff (fiberwiseGauge H x ^ 2)).comp_hasFDerivAt x
    (hsq.comp_hasFDerivAt x hρ)).const_mul (1 / 2 : ℝ)
  rw [(hψ.congr_of_eventuallyEq (Eventually.of_forall (smoothedFiberwiseGaugeHam_def H))).fderiv]
  simp only [smul_apply, smul_eq_mul]; ring

end GeneralSmoothedHam

section GeneralEuclidBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Euclidean twin of `smoothedFiberwiseGaugeHam H` on `E × E` via the Riesz isometry `toDual`. -/
def smoothedFiberwiseGaugeHamEuclid (H : E × StrongDual ℝ E → ℝ) (z : E × E) : ℝ :=
  smoothedFiberwiseGaugeHam H (z.1, InnerProductSpace.toDual ℝ E z.2)

/-- Definitional expansion of `smoothedFiberwiseGaugeHamEuclid`. -/
theorem smoothedFiberwiseGaugeHamEuclid_def (H : E × StrongDual ℝ E → ℝ) (z : E × E) :
    smoothedFiberwiseGaugeHamEuclid H z =
      smoothedFiberwiseGaugeHam H (z.1, InnerProductSpace.toDual ℝ E z.2) := by
  rw [smoothedFiberwiseGaugeHamEuclid]

/-- Evaluation of `smoothedFiberwiseGaugeHamEuclid` on `(q, p)`. -/
theorem smoothedFiberwiseGaugeHamEuclid_apply (H : E × StrongDual ℝ E → ℝ) (q p : E) :
    smoothedFiberwiseGaugeHamEuclid H (q, p) =
      smoothedFiberwiseGaugeHam H (q, InnerProductSpace.toDual ℝ E p) :=
  smoothedFiberwiseGaugeHamEuclid_def H (q, p)

private def euclidToCotangentCLMGen : (E × E) →L[ℝ] (E × StrongDual ℝ E) :=
  (ContinuousLinearMap.fst ℝ E E).prod
    ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ E E))

private lemma fderiv_smoothedFiberwiseGaugeHamEuclid_apply {H : E × StrongDual ℝ E → ℝ}
    (hH_cd : ContDiff ℝ 1 H) (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    (z δ : E × E) :
    fderiv ℝ (smoothedFiberwiseGaugeHamEuclid H) z δ =
      fderiv ℝ (smoothedFiberwiseGaugeHam H) (z.1, InnerProductSpace.toDual ℝ E z.2)
        (δ.1, InnerProductSpace.toDual ℝ E δ.2) := by
  have heq : smoothedFiberwiseGaugeHamEuclid H =
      smoothedFiberwiseGaugeHam H ∘ euclidToCotangentCLMGen (E := E) :=
    funext (smoothedFiberwiseGaugeHamEuclid_def H)
  have hG := contDiff_smoothedFiberwiseGaugeHam (E := E) le_rfl hH_cd hH_zero hH_liouv hH_coerc
  rw [heq, ((hG.differentiable one_ne_zero
    (euclidToCotangentCLMGen (E := E) z)).hasFDerivAt.comp z
      ((euclidToCotangentCLMGen (E := E)).hasFDerivAt (x := z))).fderiv]; rfl

omit [CompleteSpace E] in
private lemma fderiv_smoothedFiberwiseGaugeHam_zero_snd {H : E × StrongDual ℝ E → ℝ}
    (hH_cont : Continuous H) (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    (q : E) : fderiv ℝ (smoothedFiberwiseGaugeHam H) (q, (0 : StrongDual ℝ E)) = 0 :=
  ((hasFDerivAt_const (0 : ℝ) (q, (0 : StrongDual ℝ E))).congr_of_eventuallyEq
    (smoothedFiberwiseGaugeHam_eventually_zero_near_zero_snd hH_cont hH_zero hH_coerc q)).fderiv

private lemma smoothedEuclid_fderiv_le {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ 1 H)
    (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    {c₂ : ℝ} (hlin : ∀ x : E × StrongDual ℝ E, fiberwiseGauge H x ≤ c₂ * ‖x.2‖)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      δ₀ ≤ fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (q p : E) (δ : E × E) (B : ℝ) (hB_nonneg : 0 ≤ B)
    (hB : ∀ r y, 0 < r → r ≤ c₂ * ‖p‖ →
      y = (q, r⁻¹ • InnerProductSpace.toDual ℝ E p) → H y = 0 →
      |r * fderiv ℝ H y (δ.1, 0) + fderiv ℝ H y (0, InnerProductSpace.toDual ℝ E δ.2)| ≤ B) :
    |fderiv ℝ (smoothedFiberwiseGaugeHamEuclid H) (q, p) δ| ≤ c₂ * ‖p‖ * (B / δ₀) := by
  by_cases hp : p = 0
  · subst hp; rw [fderiv_smoothedFiberwiseGaugeHamEuclid_apply hH_cd hH_zero hH_liouv hH_coerc,
      map_zero, fderiv_smoothedFiberwiseGaugeHam_zero_snd hH_cd.continuous hH_zero hH_coerc q,
      zero_apply, abs_zero, norm_zero, mul_zero, zero_mul]
  · have hp_d : InnerProductSpace.toDual ℝ E p ≠ 0 :=
      fun h0 ↦ hp ((InnerProductSpace.toDual ℝ E).injective (by simpa using h0))
    set x := (q, InnerProductSpace.toDual ℝ E p); set r := fiberwiseGauge H x
    set y := (q, r⁻¹ • x.2)
    obtain ⟨hr_pos, hr_lv⟩ := fiberwiseGauge_pos_and_eq_zero_cont (x := x) hH_cd.continuous
      (hH_zero q) (hH_coerc q _ hp_d)
    have hΔ_ge := h_liouv y hr_lv; have hΔ_pos := lt_of_lt_of_le hδ₀ hΔ_ge
    have hr_le : r ≤ c₂ * ‖p‖ := by
      simpa only [x, (InnerProductSpace.toDual ℝ E).norm_map] using hlin x
    have hB_le := hB r y hr_pos hr_le rfl hr_lv; have hc₂p : 0 ≤ c₂ * ‖p‖ := hr_pos.le.trans hr_le
    rw [fderiv_smoothedFiberwiseGaugeHamEuclid_apply hH_cd hH_zero hH_liouv hH_coerc,
      fderiv_smoothedFiberwiseGaugeHam_apply_of_ne_zero hH_cd hH_zero hH_liouv hH_coerc hp_d,
      fderiv_fiberwiseGauge_apply hH_cd hH_zero hH_liouv hH_coerc hp_d δ.1
        (InnerProductSpace.toDual ℝ E δ.2), abs_mul, abs_mul, abs_div,
      abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_pos hr_pos, abs_of_pos hΔ_pos]
    have hφ_le := Real.smoothTransition.le_one (r ^ 2 - 1)
    have hdiv := (div_le_div_of_nonneg_right hB_le hΔ_pos.le).trans
      (div_le_div_of_nonneg_left hB_nonneg hδ₀ hΔ_ge)
    calc Real.smoothTransition (r ^ 2 - 1) * r * _ ≤ 1 * (c₂ * ‖p‖) * (B / δ₀) := by gcongr
      _ = c₂ * ‖p‖ * (B / δ₀) := by ring

/-- Global `C¹` regularity and quadratic fiber bounds for `smoothedFiberwiseGaugeHamEuclid H`
under uniform annular confinement, uniform Liouville transversality, and derivative bounds on
`{H = 0}`. -/
theorem exists_quadraticFiberBounds_smoothedFiberwiseGaugeHamEuclid
    {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ 1 H)
    {rMin rMax : ℝ} (hrMin : 0 < rMin) (hrMax : rMin ≤ rMax)
    (h_neg : ∀ q p, ‖p‖ < rMin → H (q, p) < 0) (h_pos : ∀ q p, rMax < ‖p‖ → 0 < H (q, p))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      δ₀ ≤ fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h_vert : ∀ y : E × StrongDual ℝ E, H y = 0 → ∀ δp : StrongDual ℝ E,
      |fderiv ℝ H y (0, δp)| ≤ K₁ * ‖δp‖)
    (h_horiz : ∀ y : E × StrongDual ℝ E, H y = 0 → ∀ δq : E,
      |fderiv ℝ H y (δq, 0)| ≤ K₂ * ‖δq‖) :
    ContDiff ℝ 1 (smoothedFiberwiseGaugeHamEuclid H) ∧
    ∃ (cLo cHi C₀ C₁ C₂ : ℝ),
      0 < cLo ∧ 0 < cHi ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ q p : E, 0 ≤ smoothedFiberwiseGaugeHamEuclid H (q, p)) ∧
      (∀ q p : E, smoothedFiberwiseGaugeHamEuclid H (q, p) ≤ cHi * ‖p‖ ^ 2) ∧
      (∀ q p : E, cLo * ‖p‖ ^ 2 - C₀ ≤ smoothedFiberwiseGaugeHamEuclid H (q, p)) ∧
      (∀ q p : E, cLo * ‖p‖ ^ 2 - C₀ ≤
        fderiv ℝ (smoothedFiberwiseGaugeHamEuclid H) (q, p) (0, p) -
          smoothedFiberwiseGaugeHamEuclid H (q, p)) ∧
      (∀ q p δp : E,
        |fderiv ℝ (smoothedFiberwiseGaugeHamEuclid H) (q, p) (0, δp)| ≤ C₁ * ‖p‖ * ‖δp‖) ∧
      (∀ q p δq : E,
        |fderiv ℝ (smoothedFiberwiseGaugeHamEuclid H) (q, p) (δq, 0)| ≤ C₂ * ‖p‖ ^ 2 * ‖δq‖) := by
  have hrMax_p : 0 < rMax := lt_of_lt_of_le hrMin hrMax
  have hH_zero : ∀ q : E, H (q, 0) < 0 := fun q ↦ h_neg q 0 (by simpa only [norm_zero] using hrMin)
  have hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y) :=
    fun y hy ↦ lt_of_lt_of_le hδ₀ (h_liouv y hy)
  have hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p) :=
    fun q p hp ↦ by
      have hp_p : 0 < ‖p‖ := norm_pos_iff.mpr hp
      refine ⟨(rMax + 1) / ‖p‖, div_pos (by linarith) hp_p, (h_pos q _ ?_).le⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp_p.ne']; linarith
  have hGE_sm : ContDiff ℝ 1 (smoothedFiberwiseGaugeHamEuclid H) :=
    (contDiff_smoothedFiberwiseGaugeHam le_rfl hH_cd hH_zero hH_liouv hH_coerc).comp
      (euclidToCotangentCLMGen (E := E)).contDiff
  set c₁ := rMax⁻¹; set c₂ := rMin⁻¹; have hc₁ : 0 < c₁ := inv_pos.mpr hrMax_p
  have hc₂ : 0 < c₂ := inv_pos.mpr hrMin
  have hlin := linear_bounds_fiberwiseGauge hH_cd.continuous hrMin hrMax h_neg h_pos
  set cLo := 1 / 2 * c₁ ^ 2; set cHi := 1 / 2 * c₂ ^ 2; set C₀ : ℝ := 1
  set C₁ := c₂ * K₁ / δ₀; set C₂ := c₂ ^ 2 * K₂ / δ₀
  have hnd := (InnerProductSpace.toDual ℝ E).norm_map
  have hlo : ∀ q p : E, cLo * ‖p‖ ^ 2 - C₀ ≤ smoothedFiberwiseGaugeHamEuclid H (q, p) := by
    intro q p; rw [smoothedFiberwiseGaugeHamEuclid_def, smoothedFiberwiseGaugeHam_def]
    set r := fiberwiseGauge H (q, InnerProductSpace.toDual ℝ E p)
    have h1 : c₁ * ‖p‖ ≤ r := by simpa only [hnd] using (hlin (q, InnerProductSpace.toDual ℝ E p)).1
    have h2 : 0 ≤ c₁ * ‖p‖ := mul_nonneg hc₁.le (norm_nonneg _)
    have hsq : c₁ ^ 2 * ‖p‖ ^ 2 ≤ r ^ 2 := by nlinarith
    dsimp [cLo, C₀]; linarith [sub_two_le_gaugeSmoothCutoff (sq_nonneg r)]
  refine ⟨hGE_sm, cLo, cHi, C₀, C₁, C₂, by positivity, by positivity, by positivity, by positivity,
    by positivity, fun q p ↦ ?_, fun q p ↦ ?_, hlo, fun q p ↦ ?_, fun q p δp ↦ ?_, fun q p δq ↦ ?_⟩
  · rw [smoothedFiberwiseGaugeHamEuclid_def, smoothedFiberwiseGaugeHam_def]
    exact mul_nonneg (by norm_num) (gaugeSmoothCutoff_nonneg_and_le (sq_nonneg _)).1
  · rw [smoothedFiberwiseGaugeHamEuclid_def, smoothedFiberwiseGaugeHam_def]
    set r := fiberwiseGauge H (q, InnerProductSpace.toDual ℝ E p)
    have hr_nn : 0 ≤ r := fiberwiseGauge_nonneg H _
    have hr_le : r ≤ c₂ * ‖p‖ := by
      simpa only [hnd] using (hlin (q, InnerProductSpace.toDual ℝ E p)).2
    have hsq : r ^ 2 ≤ c₂ ^ 2 * ‖p‖ ^ 2 := by nlinarith
    dsimp [cHi]; linarith [(gaugeSmoothCutoff_nonneg_and_le (sq_nonneg r)).2]
  · by_cases hp : p = 0
    · subst hp; rw [fderiv_smoothedFiberwiseGaugeHamEuclid_apply hH_cd hH_zero hH_liouv hH_coerc,
        map_zero, fderiv_smoothedFiberwiseGaugeHam_zero_snd hH_cd.continuous hH_zero hH_coerc q,
        zero_apply, smoothedFiberwiseGaugeHamEuclid_def, smoothedFiberwiseGaugeHam_def, map_zero,
        fiberwiseGauge_zero_snd (hH_zero q).ne, zero_pow two_ne_zero, gaugeSmoothCutoff_zero,
        mul_zero, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]; dsimp [C₀]; linarith
    · have hp_d : InnerProductSpace.toDual ℝ E p ≠ 0 :=
        fun h0 ↦ hp ((InnerProductSpace.toDual ℝ E).injective (by simpa using h0))
      rw [fderiv_smoothedFiberwiseGaugeHamEuclid_apply hH_cd hH_zero hH_liouv hH_coerc,
        fderiv_smoothedFiberwiseGaugeHam_apply_of_ne_zero hH_cd hH_zero hH_liouv hH_coerc hp_d,
        fderiv_fiberwiseGauge_zero_self hH_cd hH_zero hH_liouv hH_coerc hp_d,
        smoothedFiberwiseGaugeHamEuclid_def, smoothedFiberwiseGaugeHam_def]
      set r := fiberwiseGauge H (q, InnerProductSpace.toDual ℝ E p)
      have hG_ge := hlo q p
      rw [smoothedFiberwiseGaugeHamEuclid_def, smoothedFiberwiseGaugeHam_def] at hG_ge
      rw [show Real.smoothTransition (r ^ 2 - 1) * r * r =
        r ^ 2 * Real.smoothTransition (r ^ 2 - 1) by ring]
      linarith [gaugeSmoothCutoff_le_mul_smoothTransition (sq_nonneg r)]
  · refine (smoothedEuclid_fderiv_le hH_cd hH_zero hH_liouv hH_coerc (fun x ↦ (hlin x).2)
      hδ₀ h_liouv q p (0, δp) (K₁ * ‖δp‖) (mul_nonneg hK₁ (norm_nonneg _))
      fun r y _ _ _ hy ↦ ?_).trans_eq (by dsimp [C₁]; ring)
    simpa only [show ((0 : E), (0 : StrongDual ℝ E)) = 0 from rfl, map_zero, mul_zero, zero_add,
      hnd] using h_vert y hy (InnerProductSpace.toDual ℝ E δp)
  · refine (smoothedEuclid_fderiv_le hH_cd hH_zero hH_liouv hH_coerc (fun x ↦ (hlin x).2)
      hδ₀ h_liouv q p (δq, 0) (c₂ * ‖p‖ * (K₂ * ‖δq‖)) (by positivity)
      fun r y hr_pos hr_le _ hy ↦ ?_).trans_eq (by dsimp [C₂]; ring)
    rw [map_zero, show ((0 : E), (0 : StrongDual ℝ E)) = 0 from rfl, map_zero, add_zero,
      abs_mul, abs_of_pos hr_pos]
    exact mul_le_mul hr_le (h_horiz y hy δq) (abs_nonneg _) (by positivity)

end GeneralEuclidBounds

end SmoothedGaugeHam

/-! ### 3. General Chord Reduction Theorem -/

section ChordReduction

private lemma const_on_Icc_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f 0 (Set.Icc 0 1) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = f 0 := fun t ht ↦ by
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ (0 : E))
      (s := Set.Icc (0 : ℝ) 1) (C := 0) hf (fun _ _ ↦ by simp) (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one) ht

private lemma continuous_cotangentHamVecField_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ 1 H) :
    Continuous (_root_.RabinowitzFloer.cotangentHamVecField H) := by
  have hfd := hH_cd.continuous_fderiv one_ne_zero
  let inrD : E →L[ℝ] (E × StrongDual ℝ E) := (ContinuousLinearMap.inr ℝ E (StrongDual ℝ E)).comp
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have heq : _root_.RabinowitzFloer.cotangentHamVecField H = fun x ↦
      ((InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ H x).comp inrD),
       -((fderiv ℝ H x).comp (ContinuousLinearMap.inl ℝ E (StrongDual ℝ E)))) := by
    funext x; apply _root_.RabinowitzFloer.cotangentHamVecField_eq_of_hasFDerivAt
    refine (hH_cd.differentiable one_ne_zero x).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun δ ↦ ?_)
    conv_lhs => rw [show δ = (δ.1, (0 : StrongDual ℝ E)) + ((0 : E), δ.2) from
      Prod.ext (by simp) (by simp)]
    rw [map_add]; simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, neg_neg,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.inl_apply]
    congr 1; let w := (InnerProductSpace.toDual ℝ E).symm δ.2
    have hw : δ.2 = InnerProductSpace.toDual ℝ E w :=
      (LinearIsometryEquiv.apply_symm_apply _ _).symm
    conv_rhs => rw [hw]
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
      ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    exact congrArg (fun u ↦ fderiv ℝ H x (0, u)) hw
  rw [heq]; exact ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (hfd.clm_comp continuous_const)).prodMk ((hfd.clm_comp continuous_const).neg)

private lemma hamVecField_rescaled_match_gen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ 1 H) (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    {q p : E} {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_eq : fiberwiseGauge H (q, InnerProductSpace.toDual ℝ E p) = lam) (hp_ne : p ≠ 0) :
    let G := smoothedFiberwiseGaugeHamEuclid H
    let q' := (InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ G (q, p)).comp (ContinuousLinearMap.inr ℝ E E))
    let p' := -((InnerProductSpace.toDual ℝ E).symm
      ((fderiv ℝ G (q, p)).comp (ContinuousLinearMap.inl ℝ E E)))
    let y : E × StrongDual ℝ E := (q, lam⁻¹ • InnerProductSpace.toDual ℝ E p)
    let cφ := Real.smoothTransition (lam ^ 2 - 1)
    let a := (lam * cφ) / fderiv ℝ H y (TauCeti.cotangentLiouvilleField y)
    0 < cφ → (q', lam⁻¹ • InnerProductSpace.toDual ℝ E p') =
        a • _root_.RabinowitzFloer.cotangentHamVecField H y := by
  intro G q' p' y cφ a hcφ_pos
  have hp_d : InnerProductSpace.toDual ℝ E p ≠ 0 :=
    fun h0 ↦ hp_ne ((InnerProductSpace.toDual ℝ E).injective (by simpa using h0))
  have hlv : H y = 0 := by simpa only [y, hlam_eq] using (fiberwiseGauge_pos_and_eq_zero_cont
    (x := (q, InnerProductSpace.toDual ℝ E p)) hH_cd.continuous (hH_zero q) (hH_coerc q _ hp_d)).2
  set Δ := fderiv ℝ H y (TauCeti.cotangentLiouvilleField y); have hΔ : 0 < Δ := hH_liouv y hlv
  have ha : 0 < a := div_pos (mul_pos hlam_pos hcφ_pos) hΔ
  have hsymp : _root_.RabinowitzFloer.cotangentHamVecField H y =
      (a⁻¹ • q', a⁻¹ • (lam⁻¹ • InnerProductSpace.toDual ℝ E p')) := by
    rw [_root_.RabinowitzFloer.cotangentHamVecField_def, eq_comm,
      TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
    intro δ; rw [TauCeti.strongDualCotangentSymplecticForm_apply]
    have hδp : δ.2 q' = a * fderiv ℝ H y (0, δ.2) := by
      let w := (InnerProductSpace.toDual ℝ E).symm δ.2
      rw [show δ.2 q' = ⟪w, q'⟫_ℝ from by
          rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply],
        real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
        LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply,
        fderiv_smoothedFiberwiseGaugeHamEuclid_apply hH_cd hH_zero hH_liouv hH_coerc,
        fderiv_smoothedFiberwiseGaugeHam_apply_of_ne_zero hH_cd hH_zero hH_liouv hH_coerc hp_d,
        fderiv_fiberwiseGauge_apply hH_cd hH_zero hH_liouv hH_coerc hp_d 0
          (InnerProductSpace.toDual ℝ E w),
        LinearIsometryEquiv.apply_symm_apply, show ((0 : E), (0 : StrongDual ℝ E)) = 0 from rfl]
      simp only [hlam_eq, map_zero, mul_zero, zero_add]
      change cφ * lam * (fderiv ℝ H y (0, δ.2) / Δ) = a * fderiv ℝ H y (0, δ.2); dsimp [a, Δ]; ring
    have hδq : -(lam⁻¹ • InnerProductSpace.toDual ℝ E p') δ.1 = a * fderiv ℝ H y (δ.1, 0) := by
      have h1 : InnerProductSpace.toDual ℝ E p' =
          -((fderiv ℝ G (q, p)).comp (ContinuousLinearMap.inl ℝ E E)) := by
        dsimp [p']; rw [map_neg, LinearIsometryEquiv.apply_symm_apply]
      rw [smul_apply, h1, neg_apply, smul_neg, neg_neg, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, smul_eq_mul,
        fderiv_smoothedFiberwiseGaugeHamEuclid_apply hH_cd hH_zero hH_liouv hH_coerc, map_zero,
        fderiv_smoothedFiberwiseGaugeHam_apply_of_ne_zero hH_cd hH_zero hH_liouv hH_coerc hp_d,
        fderiv_fiberwiseGauge_apply hH_cd hH_zero hH_liouv hH_coerc hp_d δ.1 0,
        show ((0 : E), (0 : StrongDual ℝ E)) = 0 from rfl, map_zero, add_zero, hlam_eq]
      change lam⁻¹ * (cφ * lam * (lam * fderiv ℝ H y (δ.1, 0) / Δ)) = a * fderiv ℝ H y (δ.1, 0)
      dsimp [a, Δ]; field_simp [hlam_pos.ne']
    rw [map_smul, smul_eq_mul, smul_apply, smul_eq_mul, hδp, sub_eq_add_neg,
      show -(a⁻¹ * (lam⁻¹ • InnerProductSpace.toDual ℝ E p') δ.1) =
        a⁻¹ * (-(lam⁻¹ • InnerProductSpace.toDual ℝ E p') δ.1) by ring, hδq]
    conv_rhs => rw [show δ = (δ.1, (0 : StrongDual ℝ E)) + ((0 : E), δ.2) from
      Prod.ext (by simp) (by simp)]
    rw [map_add]; field_simp [ha.ne']; ring
  rw [hsymp, Prod.smul_mk, smul_smul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, one_smul]

private lemma reebChord_of_rescaled_ode
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ 1 H) {q₀ q₁ : E}
    {v₁ : ℝ → E × StrongDual ℝ E} (hv₁_cont : ContinuousOn v₁ (Set.Icc 0 1))
    (hv₁_0 : (v₁ 0).1 = q₀) (hv₁_1 : (v₁ 1).1 = q₁)
    (hv₁_level : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (v₁ t) = 0)
    {a : ℝ → ℝ} (ha_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < a t)
    (ha_cont : ContinuousOn a (Set.Icc 0 1))
    (hv₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt v₁ (a t • _root_.RabinowitzFloer.cotangentHamVecField H (v₁ t))
        (Set.Icc 0 1) t) :
    ∃ (v : _root_.RabinowitzFloer.CotangentW12Path E) (η : ℝ),
      0 < η ∧ _root_.RabinowitzFloer.IsCotangentReebChord H 0 q₀ q₁ v η := by
  let aExt : ℝ → ℝ := fun t ↦ a (Set.projIcc 0 1 zero_le_one t)
  have haE_c : Continuous aExt := ha_cont.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun t ↦
      (Set.projIcc 0 1 zero_le_one t).property
  obtain ⟨tmin, htm, htmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ ha_cont
  let aMin := a tmin; have haM_p : 0 < aMin := ha_pos tmin htm
  have haE_ge : ∀ t : ℝ, aMin ≤ aExt t := fun t ↦ htmin (Set.projIcc 0 1 zero_le_one t).property
  have hI (u v : ℝ) := haE_c.intervalIntegrable (μ := volume) u v
  let η : ℝ := ∫ t in (0 : ℝ)..1, aExt t
  have hη_p : 0 < η := lt_of_lt_of_le haM_p (by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using
      integral_mono_on zero_le_one (continuous_const.intervalIntegrable (μ := volume) 0 1) (hI 0 1)
        fun t _ ↦ haE_ge t)
  let τ : ℝ → ℝ := fun t ↦ η⁻¹ * ∫ s in (0 : ℝ)..t, aExt s
  have hτ_d : ∀ t, HasDerivAt τ (η⁻¹ * aExt t) t := fun t ↦ (integral_hasDerivAt_right
    (hI 0 t) (haE_c.stronglyMeasurableAtFilter volume (𝓝 t)) haE_c.continuousAt).const_mul η⁻¹
  have hτ_sub : ∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → η⁻¹ * aMin * (t₂ - t₁) ≤ τ t₂ - τ t₁ := fun t₁ t₂ hle ↦ by
    have hsp := integral_add_adjacent_intervals (hI 0 t₁) (hI t₁ t₂)
    have hmn := integral_mono_on hle (continuous_const.intervalIntegrable (μ := volume) t₁ t₂)
      (hI t₁ t₂) fun s _ ↦ haE_ge s
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmn
    rw [show τ t₂ - τ t₁ = η⁻¹ * ∫ s in t₁..t₂, aExt s by dsimp [τ]; rw [← hsp, mul_add]; ring]
    linarith [mul_le_mul_of_nonneg_left hmn (inv_nonneg.mpr hη_p.le)]
  have hτ_sm : StrictMono τ := fun t₁ t₂ hlt ↦ by
    have := mul_pos (mul_pos (inv_pos.mpr hη_p) haM_p) (sub_pos.mpr hlt)
    linarith [hτ_sub _ _ hlt.le]
  have hτ_surj : Function.Surjective τ := by
    have hs := mul_pos (inv_pos.mpr hη_p) haM_p
    refine (continuous_iff_continuousAt.mpr fun t ↦ (hτ_d t).continuousAt).surjective ?_ ?_
    · refine tendsto_atTop_atTop.mpr fun B ↦ ⟨max 0 (B / (η⁻¹ * aMin)), fun t ht ↦ ?_⟩
      linarith [show τ 0 = 0 by simp [τ], hτ_sub 0 t (le_trans (le_max_left _ _) ht),
        (div_le_iff₀' hs).mp (le_trans (le_max_right _ _) ht)]
    · refine tendsto_atBot_atBot.mpr fun B ↦ ⟨min 0 (B / (η⁻¹ * aMin)), fun t ht ↦ ?_⟩
      linarith [show τ 0 = 0 by simp [τ], hτ_sub t 0 (le_trans ht (min_le_left _ _)),
        (le_div_iff₀' hs).mp (le_trans ht (min_le_right _ _))]
  let τI := StrictMono.orderIsoOfSurjective τ hτ_sm hτ_surj
  let σ : ℝ → ℝ := τI.symm; have hσ_c : Continuous σ := τI.symm.toHomeomorph.continuous
  have hσ0 : σ 0 = 0 :=
    by simpa only [σ, show τI 0 = 0 by simp [τI, τ] ] using τI.symm_apply_apply 0
  have hσ1 : σ 1 = 1 := by
    simpa only [σ, show τI 1 = 1 by simp [τI, τ, η, inv_mul_cancel₀ hη_p.ne'] ] using
      τI.symm_apply_apply 1
  have hσ_m : Set.MapsTo σ (Set.Icc 0 1) (Set.Icc 0 1) := fun _ hs ↦
    ⟨by rw [← hσ0]; exact τI.symm.monotone hs.1, by rw [← hσ1]; exact τI.symm.monotone hs.2⟩
  have hσ_d : ∀ s : ℝ, HasDerivAt σ (η / aExt (σ s)) s := fun s ↦ by
    have hne := (lt_of_lt_of_le haM_p (haE_ge (σ s))).ne'
    refine (HasDerivAt.of_local_left_inverse hσ_c.continuousAt (hτ_d (σ s))
      (mul_ne_zero (inv_ne_zero hη_p.ne') hne)
      (Eventually.of_forall τI.apply_symm_apply)).congr_deriv ?_
    field_simp [hη_p.ne', hne]
  let vRaw : ℝ → E × StrongDual ℝ E := fun s ↦ v₁ (σ (Set.projIcc 0 1 zero_le_one s))
  have hvR_c : Continuous vRaw := hv₁_cont.comp_continuous
    (hσ_c.comp (continuous_subtypeVal.comp continuous_projIcc)) fun t ↦
      hσ_m (Set.projIcc 0 1 _ t).property
  let v' : ℝ → E × StrongDual ℝ E :=
    fun s ↦ η • _root_.RabinowitzFloer.cotangentHamVecField H (vRaw s)
  have hv'_c : Continuous v' :=
    ((continuous_cotangentHamVecField_of_contDiff hH_cd).comp hvR_c).const_smul η
  have hcd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (v₁ ∘ σ)
      (η • _root_.RabinowitzFloer.cotangentHamVecField H (v₁ (σ s))) (Set.Icc 0 1) s :=
    fun s hs ↦ by
      have h2 : HasDerivWithinAt σ (η / a (σ s)) (Set.Icc 0 1) s := by
        simpa only [aExt, Set.projIcc_of_mem zero_le_one (hσ_m hs)] using (hσ_d s).hasDerivWithinAt
      refine (HasDerivWithinAt.scomp s (hv₁_deriv (σ s) (hσ_m hs)) h2 hσ_m).congr_deriv ?_
      rw [smul_smul, div_mul_cancel₀ η (ha_pos (σ s) (hσ_m hs)).ne']
  have hftc : ∀ t ∈ Set.Icc (0 : ℝ) 1, vRaw t = vRaw 0 + ∫ s in (0 : ℝ)..t, v' s := fun t ht ↦ by
    have hi := integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hv₁_cont.comp hσ_c.continuousOn hσ_m).mono (Set.Icc_subset_Icc_right ht.2)) (fun s hs ↦ by
        have hI : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
        refine ((hcd s (Set.Ioo_subset_Icc_self hI)).hasDerivAt
          (Icc_mem_nhds hI.1 hI.2)).congr_deriv ?_
        dsimp [v', vRaw]; rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hI)])
      (hv'_c.intervalIntegrable 0 t)
    dsimp [vRaw]; rw [Set.projIcc_of_mem zero_le_one ht, Set.projIcc_of_mem zero_le_one (by simp)]
    simpa only [Function.comp_apply, add_sub_cancel] using
      (add_sub_cancel (v₁ (σ 0)) (v₁ (σ t))).symm.trans (congrArg (v₁ (σ 0) + ·) hi.symm)
  have hwk : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ vRaw v' 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Set.Ioo 0 1, isOpen_Ioo⟩) (v := (1 : ℝ))
      (vRaw 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        (hv'_c.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) (a := (0 : ℝ))
        (b := (1 : ℝ)))).congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          (hftc t (Set.Ioo_subset_Icc_self ht)).symm) |>.congr_ae_deriv
      (Eventually.of_forall fun _ ↦ by simp)
  obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv'_c.continuousOn
  let v : _root_.RabinowitzFloer.CotangentW12Path E :=
    { toContinuousMap := ⟨fun s ↦ vRaw s.val, hvR_c.comp continuous_subtypeVal⟩
      hasWeakDeriv := ⟨v', hwk.congr_ae (Eventually.of_forall fun t ↦ by
        dsimp [vRaw, ContinuousMap.coe_mk]
        rw [Set.projIcc_of_mem zero_le_one (Set.projIcc 0 1 _ t).property]),
        MemLp.of_bound hv'_c.aestronglyMeasurable Cv (ae_restrict_of_forall_mem measurableSet_Ioo
          fun t ht ↦ hCv t (Set.Ioo_subset_Icc_self ht))⟩ }
  have hv_ap : ∀ t : ℝ, v t = vRaw t := fun t ↦ by
    rw [_root_.RabinowitzFloer.CotangentW12Path.apply_def]; dsimp [v, vRaw, ContinuousMap.coe_mk]
    rw [Set.projIcc_of_mem zero_le_one (Set.projIcc 0 1 zero_le_one t).property]
  refine ⟨v, η, hη_p, ?_⟩; rw [_root_.RabinowitzFloer.isCotangentReebChord_iff]
  refine ⟨?_, ?_, fun t ht ↦ ?_, (hwk.congr_ae (Eventually.of_forall fun t ↦
    (hv_ap t).symm)).congr_ae_deriv (Eventually.of_forall fun t ↦ by
      dsimp [v']; congr 2; exact (hv_ap t).symm)⟩
  · rw [hv_ap 0]; dsimp [vRaw]; rw [Set.projIcc_of_mem zero_le_one (by simp), hσ0, hv₁_0]
  · rw [hv_ap 1]; dsimp [vRaw]; rw [Set.projIcc_of_mem zero_le_one (by simp), hσ1, hv₁_1]
  · rw [hv_ap t]; dsimp [vRaw]
    rw [Set.projIcc_of_mem zero_le_one ht]; exact hv₁_level (σ t) (hσ_m ht)

/-- **General Chord Reduction Theorem**: for any `C¹` fiberwise star-shaped Hamiltonian
`H : E × StrongDual ℝ E → ℝ` on a finite-dimensional real inner product space `E`, every `C¹`
Hamiltonian chord `(q, p)` on `[0, 1]` of `smoothedFiberwiseGaugeHamEuclid H` joining distinct
basepoints `q₀ ≠ q₁` rescales and reparametrizes to a positive-time cotangent Reeb chord `(v, η)`
(`η > 0`) of `(H, 0)` joining `q₀` to `q₁`. -/
theorem exists_posTime_reebChord_of_smoothedGaugeChord
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E × StrongDual ℝ E → ℝ} (hH_cd : ContDiff ℝ 1 H) (hH_zero : ∀ q : E, H (q, 0) < 0)
    (hH_liouv : ∀ y : E × StrongDual ℝ E, H y = 0 →
      0 < fderiv ℝ H y (TauCeti.cotangentLiouvilleField y))
    (hH_coerc : ∀ (q : E) (p : StrongDual ℝ E), p ≠ 0 → ∃ s : ℝ, 0 < s ∧ 0 ≤ H (q, s • p))
    {q₀ q₁ : E} (hq : q₀ ≠ q₁) {q p : ℝ → E}
    (hq_cont : ContinuousOn q (Set.Icc 0 1)) (hp_cont : ContinuousOn p (Set.Icc 0 1))
    (hq0 : q 0 = q₀) (hq1 : q 1 = q₁)
    (hq_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt q ((InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (smoothedFiberwiseGaugeHamEuclid H) (q t, p t)).comp
          (ContinuousLinearMap.inr ℝ E E))) (Set.Icc 0 1) t)
    (hp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt p (-((InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (smoothedFiberwiseGaugeHamEuclid H) (q t, p t)).comp
          (ContinuousLinearMap.inl ℝ E E)))) (Set.Icc 0 1) t) :
    ∃ (v : _root_.RabinowitzFloer.CotangentW12Path E) (η : ℝ),
      0 < η ∧ _root_.RabinowitzFloer.IsCotangentReebChord H 0 q₀ q₁ v η := by
  have hE_c : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      smoothedFiberwiseGaugeHamEuclid H (q t, p t) = smoothedFiberwiseGaugeHamEuclid H (q 0, p 0) :=
    const_on_Icc_of_hasDerivWithinAt_zero fun t ht ↦ by
      have hG : ContDiff ℝ 1 (smoothedFiberwiseGaugeHamEuclid H) :=
        (contDiff_smoothedFiberwiseGaugeHam le_rfl hH_cd hH_zero hH_liouv hH_coerc).comp
          (euclidToCotangentCLMGen (E := E)).contDiff
      refine (((hG.differentiable one_ne_zero (q t, p t)).hasFDerivAt).comp_hasDerivWithinAt t
        (hasDerivWithinAt_prodMk (hq_deriv t ht) (hp_deriv t ht))).congr_deriv ?_
      set L := fderiv ℝ (smoothedFiberwiseGaugeHamEuclid H) (q t, p t)
      set u := (InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inr ℝ E E))
      set w := (InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E E))
      rw [show (u, -w) = (u, (0 : E)) + ((0 : E), -w) from Prod.ext (by simp) (by simp), map_add,
        show L (u, 0) = ⟪w, u⟫_ℝ by
          change (L.comp (ContinuousLinearMap.inl ℝ E E)) u = ⟪w, u⟫_ℝ
          rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply],
        show L (0, -w) = -⟪u, w⟫_ℝ by
          change (L.comp (ContinuousLinearMap.inr ℝ E E)) (-w) = -⟪u, w⟫_ℝ
          rw [map_neg, ← InnerProductSpace.toDual_apply_apply,
            LinearIsometryEquiv.apply_symm_apply], real_inner_comm w u, add_neg_cancel]
  set E_val := smoothedFiberwiseGaugeHamEuclid H (q 0, p 0) with hE_def
  have hE_p : 0 < E_val := by
    by_contra hle; push Not at hle
    have hE_nn : 0 ≤ E_val :=
      mul_nonneg (by norm_num) (gaugeSmoothCutoff_nonneg_and_le (sq_nonneg _)).1
    have hq0' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt q 0 (Set.Icc 0 1) t := fun t ht ↦ by
      have hGt := (hE_c t ht).trans (le_antisymm hle hE_nn)
      have hfd0 : fderiv ℝ (smoothedFiberwiseGaugeHamEuclid H) (q t, p t) = 0 := by
        apply ContinuousLinearMap.ext; intro δ
        rw [fderiv_smoothedFiberwiseGaugeHamEuclid_apply hH_cd hH_zero hH_liouv hH_coerc,
          zero_apply]
        by_cases hpt : p t = 0
        · rw [hpt, map_zero, fderiv_smoothedFiberwiseGaugeHam_zero_snd hH_cd.continuous hH_zero
            hH_coerc (q t), zero_apply]
        · have hp_d : InnerProductSpace.toDual ℝ E (p t) ≠ 0 :=
            fun h0 ↦ hpt ((InnerProductSpace.toDual ℝ E).injective (by simpa using h0))
          rw [fderiv_smoothedFiberwiseGaugeHam_apply_of_ne_zero hH_cd hH_zero hH_liouv
            hH_coerc hp_d]
          rw [smoothedFiberwiseGaugeHamEuclid_def, smoothedFiberwiseGaugeHam_def] at hGt
          have hsq : fiberwiseGauge H (q t, InnerProductSpace.toDual ℝ E (p t)) ^ 2 ≤ 1 := by
            by_contra hgt; push Not at hgt; linarith [(gaugeSmoothCutoff_pos_iff _).mpr hgt]
          rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hsq), zero_mul, zero_mul]
      simpa only [hfd0, ContinuousLinearMap.zero_comp, map_zero] using hq_deriv t ht
    have hq1' := const_on_Icc_of_hasDerivWithinAt_zero hq0' 1 (Set.right_mem_Icc.mpr zero_le_one)
    rw [hq1, hq0] at hq1'; exact hq hq1'.symm
  set lam := fiberwiseGauge H (q 0, InnerProductSpace.toDual ℝ E (p 0))
  have hlam_sq : 1 < lam ^ 2 := by
    rw [← gaugeSmoothCutoff_pos_iff]; rw [hE_def, smoothedFiberwiseGaugeHamEuclid_def,
      smoothedFiberwiseGaugeHam_def] at hE_p; linarith
  have hlam_p : 0 < lam := by
    have := fiberwiseGauge_nonneg H (q 0, InnerProductSpace.toDual ℝ E (p 0)); nlinarith
  have hcφ_p := Real.smoothTransition.pos_of_pos (sub_pos.mpr hlam_sq)
  have hρ_c : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fiberwiseGauge H (q t, InnerProductSpace.toDual ℝ E (p t)) = lam := fun t ht ↦ by
    set r := fiberwiseGauge H (q t, InnerProductSpace.toDual ℝ E (p t))
    have hψ : gaugeSmoothCutoff (r ^ 2) = gaugeSmoothCutoff (lam ^ 2) := by
      have h1 := hE_c t ht
      rw [hE_def, smoothedFiberwiseGaugeHamEuclid_def, smoothedFiberwiseGaugeHam_def,
        smoothedFiberwiseGaugeHamEuclid_def, smoothedFiberwiseGaugeHam_def] at h1; linarith
    have hr_sq : 1 < r ^ 2 := by
      rw [← gaugeSmoothCutoff_pos_iff, hψ, gaugeSmoothCutoff_pos_iff]; exact hlam_sq
    have hsq := gaugeSmoothCutoff_strictMonoOn_Ici.injOn hr_sq.le hlam_sq.le hψ
    have := fiberwiseGauge_nonneg H (q t, InnerProductSpace.toDual ℝ E (p t)); nlinarith
  have hp_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ≠ 0 := fun t ht h0 ↦ by
    have h1 := hρ_c t ht
    rw [h0, map_zero, fiberwiseGauge_zero_snd (hH_zero (q t)).ne] at h1; linarith
  let v₁ : ℝ → E × StrongDual ℝ E := fun t ↦ (q t, lam⁻¹ • InnerProductSpace.toDual ℝ E (p t))
  have hv₁_c : ContinuousOn v₁ (Set.Icc 0 1) := hq_cont.prodMk ((continuous_const_smul
    lam⁻¹).comp_continuousOn ((InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hp_cont))
  have hv₁_lv : ∀ t ∈ Set.Icc (0 : ℝ) 1, H (v₁ t) = 0 := fun t ht ↦ by
    have hp_d : InnerProductSpace.toDual ℝ E (p t) ≠ 0 :=
      fun h0 ↦ hp_ne t ht ((InnerProductSpace.toDual ℝ E).injective (by simpa using h0))
    simpa only [v₁, hρ_c t ht] using (fiberwiseGauge_pos_and_eq_zero_cont
      (x := (q t, InnerProductSpace.toDual ℝ E (p t))) hH_cd.continuous (hH_zero (q t))
      (hH_coerc (q t) _ hp_d)).2
  have hΔ_p : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < fderiv ℝ H (v₁ t) (TauCeti.cotangentLiouvilleField (v₁ t)) :=
    fun t ht ↦ hH_liouv (v₁ t) (hv₁_lv t ht)
  let Ld : E →L[ℝ] StrongDual ℝ E :=
    lam⁻¹ • (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  exact reebChord_of_rescaled_ode hH_cd hv₁_c (by simpa [v₁] using hq0) (by simpa [v₁] using hq1)
    hv₁_lv (fun t ht ↦ div_pos (mul_pos hlam_p hcφ_p) (hΔ_p t ht))
    (continuousOn_const.div (((hH_cd.continuous_fderiv one_ne_zero).clm_apply
      TauCeti.cotangentLiouvilleField.continuous).comp_continuousOn hv₁_c)
      fun t ht ↦ (hΔ_p t ht).ne') fun t ht ↦
    (hasDerivWithinAt_prodMk (hq_deriv t ht) (Ld.hasFDerivAt.comp_hasDerivWithinAt t
      (hp_deriv t ht))).congr_deriv (hamVecField_rescaled_match_gen hH_cd hH_zero hH_liouv hH_coerc
        hlam_p (hρ_c t ht) (hp_ne t ht) hcφ_p)

end ChordReduction

/-! ### 4. Instantiation to the Modified Planar Magnetic Coriolis Hamiltonian -/

section ModCoriolisInstantiation

open _root_.RabinowitzFloer

private lemma planarAngMom_zero_snd (q : E₂) : planarAngMom (q, (0 : StrongDual ℝ E₂)) = 0 := by
  simp [planarAngMom_def, planarMomVec_def]

private lemma abs_planarAngMom_le' (x : T*E₂) : |planarAngMom x| ≤ ‖x.2‖ * ‖x.1‖ :=
  (show planarAngMom x = ⟪planarRotVec (planarMomVec x.2), x.1⟫_ℝ by
    rw [planarAngMom_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, planarRotVec_apply_zero, planarRotVec_apply_one,
      star_trivial]; ring) ▸ (abs_real_inner_le_norm _ _).trans (by
    rw [norm_planarRotVec, norm_planarMomVec])

private lemma modH_cd {n : ℕ∞} {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ : ℝ} (hR₀ : 0 < R₀) : ContDiff ℝ n (modPlanarCoriolisHam h R₀) :=
  (contDiff_modPlanarCoriolisHam hR₀ (((mem_planarMagneticPerturbations_iff h).mp hh).1.of_le
    (WithTop.coe_le_coe.mpr le_top))).of_le (WithTop.coe_le_coe.mpr le_top)

private lemma modPlanarCoriolisHam_ray_bounds {h : T*E₂ → ℝ} {R₀ M₁ hMin hMax : ℝ}
    (hR₀ : 0 < R₀) (hM₁ : ∀ r : ℝ, 0 ≤ r → r * coriolisRadialCutoff R₀ r ≤ M₁)
    (hh_b : ∀ x : T*E₂, hMin ≤ h x ∧ h x ≤ hMax) (q : E₂) (p : StrongDual ℝ E₂) :
    1 / 2 * ‖p‖ ^ 2 - M₁ * ‖p‖ - hMax ≤ modPlanarCoriolisHam h R₀ (q, p) ∧
    modPlanarCoriolisHam h R₀ (q, p) ≤ 1 / 2 * ‖p‖ ^ 2 + M₁ * ‖p‖ - hMin := by
  rw [modPlanarCoriolisHam_def]; have hχ := coriolisRadialCutoff_pos hR₀ ‖q‖
  have hang : |coriolisRadialCutoff R₀ ‖q‖ * planarAngMom (q, p)| ≤ M₁ * ‖p‖ := by
    rw [abs_mul, abs_of_pos hχ]
    nlinarith [abs_planarAngMom_le' (q, p), hM₁ ‖q‖ (norm_nonneg _), norm_nonneg p, hχ.le]
  have hb := hh_b (q, p); constructor <;> linarith [(abs_le.mp hang).1, (abs_le.mp hang).2]

private lemma modPlanarCoriolisHam_starShaped_data {h : T*E₂ → ℝ}
    (hh : h ∈ planarMagneticPerturbations) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ (rMin rMax δ₀ K₁ K₂ : ℝ), 0 < rMin ∧ rMin ≤ rMax ∧ 0 < δ₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ q p, ‖p‖ < rMin → modPlanarCoriolisHam h R₀ (q, p) < 0) ∧
      (∀ q p, rMax < ‖p‖ → 0 < modPlanarCoriolisHam h R₀ (q, p)) ∧
      (∀ y : T*E₂, modPlanarCoriolisHam h R₀ y = 0 →
        δ₀ ≤ fderiv ℝ (modPlanarCoriolisHam h R₀) y (TauCeti.cotangentLiouvilleField y)) ∧
      (∀ y : T*E₂, modPlanarCoriolisHam h R₀ y = 0 → ∀ δp : StrongDual ℝ E₂,
        |fderiv ℝ (modPlanarCoriolisHam h R₀) y (0, δp)| ≤ K₁ * ‖δp‖) ∧
      (∀ y : T*E₂, modPlanarCoriolisHam h R₀ y = 0 → ∀ δq : E₂,
        |fderiv ℝ (modPlanarCoriolisHam h R₀) y (δq, 0)| ≤ K₂ * ‖δq‖) := by
  obtain ⟨_, _, hMin, hMax, δ₀, Dh, _, _, hhMin_p, _, hδ₀, hDh_nn, _, hh_b, hliouv, hDh⟩ :=
    exists_const_outside_ball_of_mem_planarMagneticPerturbations hh
  obtain ⟨M₁, M₂, _, hM₂_nn, hM₁, hM₂⟩ := exists_bounds_coriolisRadialCutoff hR₀
  have hh1 : ContDiff ℝ 1 h := ((mem_planarMagneticPerturbations_iff h).mp hh).1.of_le (by simp)
  set rMax := 2 * M₁ + 2 * hMax + 2; set rMin := min 1 (hMin / (2 * (1 / 2 + M₁)))
  have hrMin_p : 0 < rMin := lt_min zero_lt_one (div_pos hhMin_p (by linarith))
  have hrLe : rMin ≤ rMax := le_trans (min_le_left _ _) (by linarith)
  have h_neg : ∀ q p, ‖p‖ < rMin → modPlanarCoriolisHam h R₀ (q, p) < 0 := fun q p hp ↦ by
    have hb := (modPlanarCoriolisHam_ray_bounds hR₀ hM₁ hh_b q p).2
    have hsq : ‖p‖ ^ 2 ≤ ‖p‖ := by nlinarith [norm_nonneg p, hp.le.trans (min_le_left _ _)]
    have h2 := (lt_div_iff₀ (by linarith : 0 < 2 * (1 / 2 + M₁))).mp
      (lt_of_lt_of_le hp (min_le_right _ _)); nlinarith
  have h_pos : ∀ q p, rMax < ‖p‖ → 0 < modPlanarCoriolisHam h R₀ (q, p) := fun q p hp ↦ by
    have hb := (modPlanarCoriolisHam_ray_bounds hR₀ hM₁ hh_b q p).1
    have hq : 0 < ‖p‖ * (1 / 2 * ‖p‖ - M₁) - hMax := by nlinarith
    linarith [show 1 / 2 * ‖p‖ ^ 2 - M₁ * ‖p‖ - hMax = ‖p‖ * (1 / 2 * ‖p‖ - M₁) - hMax by ring]
  have hy_le : ∀ y : T*E₂, modPlanarCoriolisHam h R₀ y = 0 → ‖y.2‖ ≤ rMax := fun y hy ↦ by
    by_contra hgt; push Not at hgt; linarith [h_pos y.1 y.2 hgt]
  refine ⟨rMin, rMax, δ₀, rMax + M₁ + Dh, M₂ / (R₀ + 1) * rMax + rMax + Dh, hrMin_p, hrLe, hδ₀,
    by linarith, by nlinarith [div_nonneg hM₂_nn (by linarith : 0 ≤ R₀ + 1), hrMin_p.le.trans hrLe],
    h_neg, h_pos, fun y hy ↦ by
      rw [fderiv_modPlanarCoriolisHam_cotangentLiouvilleField hR₀ hh1 y, hy]
      linarith [hliouv y, show (0 : ℝ) ≤ 1 / 2 * ‖y.2‖ ^ 2 by positivity],
    fun y hy δp ↦ (Real.norm_eq_abs _ ▸
      fderiv_modPlanarCoriolisHam_zero_snd_norm_le hR₀ hh1 hM₁ hDh y δp).trans
      (mul_le_mul_of_nonneg_right (by linarith [hy_le y hy]) (norm_nonneg _)),
    fun y hy δq ↦ (Real.norm_eq_abs _ ▸ fderiv_modPlanarCoriolisHam_fst_zero_norm_le hR₀ hh1
      hM₂_nn hM₂ hDh y δq).trans (mul_le_mul_of_nonneg_right (by
        have := mul_le_mul_of_nonneg_left (hy_le y hy)
          (div_nonneg hM₂_nn (by linarith : 0 ≤ R₀ + 1))
        linarith [hy_le y hy]) (norm_nonneg _))⟩

private lemma modH_hyp {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations) {R₀ : ℝ}
    (hR₀ : 0 < R₀) :
    (∀ q : E₂, modPlanarCoriolisHam h R₀ (q, 0) < 0) ∧
    (∀ y : T*E₂, modPlanarCoriolisHam h R₀ y = 0 →
      0 < fderiv ℝ (modPlanarCoriolisHam h R₀) y (TauCeti.cotangentLiouvilleField y)) ∧
    (∀ (q : E₂) (p : StrongDual ℝ E₂), p ≠ 0 →
      ∃ s : ℝ, 0 < s ∧ 0 ≤ modPlanarCoriolisHam h R₀ (q, s • p)) := by
  obtain ⟨rMin, rMax, δ₀, _, _, hrMin, hrLe, hδ₀, _, _, h_neg, h_pos, h_liouv, _, _⟩ :=
    modPlanarCoriolisHam_starShaped_data hh hR₀
  refine ⟨fun q ↦ h_neg q 0 (by simpa only [norm_zero] using hrMin),
    fun y hy ↦ lt_of_lt_of_le hδ₀ (h_liouv y hy), fun q p hp ↦ ?_⟩
  have hp_p := norm_pos_iff.mpr hp; have hrMax := lt_of_lt_of_le hrMin hrLe
  refine ⟨(rMax + 1) / ‖p‖, div_pos (by linarith) hp_p, (h_pos q _ ?_).le⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hp_p.ne']; linarith

/-- Fiberwise Minkowski gauge of `{modPlanarCoriolisHam h R₀ = 0}`, defined as
`fiberwiseGauge (modPlanarCoriolisHam h R₀)`. -/
def modCoriolisGauge (h : T*E₂ → ℝ) (R₀ : ℝ) (x : T*E₂) : ℝ :=
  fiberwiseGauge (modPlanarCoriolisHam h R₀) x

/-- Definitional expansion of `modCoriolisGauge`. -/
theorem modCoriolisGauge_def (h : T*E₂ → ℝ) (R₀ : ℝ) (x : T*E₂) :
    modCoriolisGauge h R₀ x =
      @dite ℝ (∃ r : ℝ, 0 < r ∧ modPlanarCoriolisHam h R₀ (x.1, r⁻¹ • x.2) = 0)
        (Classical.propDecidable _) (fun hx ↦ Classical.choose hx) (fun _ ↦ 0) :=
  fiberwiseGauge_def (modPlanarCoriolisHam h R₀) x

/-- Along the zero section `x.2 = 0`, `modCoriolisGauge h R₀ (q, 0) = 0`. -/
@[simp]
theorem modCoriolisGauge_zero_snd {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    (R₀ : ℝ) (q : E₂) : modCoriolisGauge h R₀ (q, 0) = 0 := by
  refine fiberwiseGauge_zero_snd ?_
  rw [modPlanarCoriolisHam_def, norm_zero, zero_pow two_ne_zero, mul_zero,
    planarAngMom_zero_snd, mul_zero, add_zero, zero_sub]
  linarith [((mem_planarMagneticPerturbations_iff h).mp hh).2.2.1 (q, 0)]

/-- Existence and positivity of `modCoriolisGauge h R₀ x` away from `x.2 = 0`, together with the
zero-level identity `modPlanarCoriolisHam h R₀ (x.1, (ρ x)⁻¹ • x.2) = 0`. -/
theorem modCoriolisGauge_pos_and_eq_zero {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {x : T*E₂} (hx : x.2 ≠ 0) :
    0 < modCoriolisGauge h R₀ x ∧
      modPlanarCoriolisHam h R₀ (x.1, (modCoriolisGauge h R₀ x)⁻¹ • x.2) = 0 :=
  fiberwiseGauge_pos_and_eq_zero_cont (modH_cd (n := 1) hh hR₀).continuous
    ((modH_hyp hh hR₀).1 x.1) ((modH_hyp hh hR₀).2.2 x.1 x.2 hx)

/-- Uniqueness of the positive scaling `r > 0` placing `(x.1, r⁻¹ • x.2)` on `{H_mod = 0}`. -/
theorem modCoriolisGauge_eq_of_level {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {x : T*E₂} {r : ℝ} (hr : 0 < r)
    (hlevel : modPlanarCoriolisHam h R₀ (x.1, r⁻¹ • x.2) = 0) :
    modCoriolisGauge h R₀ x = r :=
  fiberwiseGauge_eq_of_level ((modH_cd (n := 1) hh hR₀).differentiable one_ne_zero)
    ((modH_hyp hh hR₀).1 x.1) (fun p hp ↦ (modH_hyp hh hR₀).2.1 (x.1, p) hp) hr hlevel

/-- Positive `1`-homogeneity of `modCoriolisGauge` in the fiber variable. -/
theorem modCoriolisGauge_smul_snd {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (q : E₂) (p : StrongDual ℝ E₂) {c : ℝ} (hc : 0 < c) :
    modCoriolisGauge h R₀ (q, c • p) = c * modCoriolisGauge h R₀ (q, p) :=
  fiberwiseGauge_smul_snd ((modH_cd (n := 1) hh hR₀).differentiable one_ne_zero)
    ((modH_hyp hh hR₀).1 q) (fun p' hp' ↦ (modH_hyp hh hR₀).2.1 (q, p') hp') p
    ((modH_hyp hh hR₀).2.2 q p) hc

/-- Global linear fiber bounds `c₁ * ‖x.2‖ ≤ modCoriolisGauge h R₀ x ≤ c₂ * ‖x.2‖`. -/
theorem exists_linear_bounds_modCoriolisGauge {h : T*E₂ → ℝ}
    (hh : h ∈ planarMagneticPerturbations) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x : T*E₂, c₁ * ‖x.2‖ ≤ modCoriolisGauge h R₀ x ∧ modCoriolisGauge h R₀ x ≤ c₂ * ‖x.2‖ := by
  obtain ⟨rMin, rMax, _, _, _, hrMin, hrMax, _, _, _, h_neg, h_pos, _, _, _⟩ :=
    modPlanarCoriolisHam_starShaped_data hh hR₀
  exact exists_linear_bounds_fiberwiseGauge (modH_cd (n := 1) hh hR₀).continuous hrMin hrMax
    h_neg h_pos

/-- Regularity (`ContDiffAt ℝ n` for `1 ≤ n ≤ ∞`) of `modCoriolisGauge h R₀` away from `x.2 = 0`.
-/
theorem contDiffAt_modCoriolisGauge {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {n : ℕ∞} (hn : 1 ≤ n) {x : T*E₂} (hx : x.2 ≠ 0) :
    ContDiffAt ℝ n (modCoriolisGauge h R₀) x :=
  contDiffAt_fiberwiseGauge (WithTop.coe_le_coe.mpr hn) (modH_cd hh hR₀)
    (modH_hyp hh hR₀).1 (modH_hyp hh hR₀).2.1 (modH_hyp hh hR₀).2.2 hx

/-- Explicit Fréchet derivative identity for `modCoriolisGauge h R₀` away from the zero section. -/
theorem fderiv_modCoriolisGauge_apply {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {x : T*E₂} (hx : x.2 ≠ 0) (δq : E₂) (δp : StrongDual ℝ E₂) :
    fderiv ℝ (modCoriolisGauge h R₀) x (δq, δp) =
      (modCoriolisGauge h R₀ x *
          fderiv ℝ (modPlanarCoriolisHam h R₀)
            (x.1, (modCoriolisGauge h R₀ x)⁻¹ • x.2) (δq, 0) +
        fderiv ℝ (modPlanarCoriolisHam h R₀)
          (x.1, (modCoriolisGauge h R₀ x)⁻¹ • x.2) (0, δp)) /
        fderiv ℝ (modPlanarCoriolisHam h R₀)
          (x.1, (modCoriolisGauge h R₀ x)⁻¹ • x.2)
          (TauCeti.cotangentLiouvilleField (x.1, (modCoriolisGauge h R₀ x)⁻¹ • x.2)) :=
  fderiv_fiberwiseGauge_apply (modH_cd (n := 1) hh hR₀)
    (modH_hyp hh hR₀).1 (modH_hyp hh hR₀).2.1 (modH_hyp hh hR₀).2.2 hx δq δp

/-- Euler homogeneity identity `dρ_x(0, x.2) = ρ(x)` for `x.2 ≠ 0`. -/
theorem fderiv_modCoriolisGauge_zero_self {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {x : T*E₂} (hx : x.2 ≠ 0) :
    fderiv ℝ (modCoriolisGauge h R₀) x (0, x.2) = modCoriolisGauge h R₀ x :=
  fderiv_fiberwiseGauge_zero_self (modH_cd (n := 1) hh hR₀)
    (modH_hyp hh hR₀).1 (modH_hyp hh hR₀).2.1 (modH_hyp hh hR₀).2.2 hx

/-- Smoothed quadratic-like Hamiltonian `G(x) = (1 / 2) * ψ(ρ(x)²)` on `T*E₂`. -/
def smoothedGaugeHam (h : T*E₂ → ℝ) (R₀ : ℝ) (x : T*E₂) : ℝ :=
  smoothedFiberwiseGaugeHam (modPlanarCoriolisHam h R₀) x

/-- Definitional expansion of `smoothedGaugeHam`. -/
theorem smoothedGaugeHam_def (h : T*E₂ → ℝ) (R₀ : ℝ) (x : T*E₂) :
    smoothedGaugeHam h R₀ x = 1 / 2 * gaugeSmoothCutoff (modCoriolisGauge h R₀ x ^ 2) := by
  rw [smoothedGaugeHam, smoothedFiberwiseGaugeHam_def, modCoriolisGauge]

/-- Along the zero section `x.2 = 0`, `smoothedGaugeHam h R₀ (q, 0) = 0`. -/
@[simp]
theorem smoothedGaugeHam_zero_snd {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    (R₀ : ℝ) (q : E₂) : smoothedGaugeHam h R₀ (q, 0) = 0 := by
  rw [smoothedGaugeHam_def, modCoriolisGauge_zero_snd hh R₀ q, zero_pow two_ne_zero,
    gaugeSmoothCutoff_zero, mul_zero]

/-- Euclidean twin of `smoothedGaugeHam` on `E₂ × E₂` via the Riesz isometry `toDual`. -/
def smoothedGaugeHamEuclid (h : T*E₂ → ℝ) (R₀ : ℝ) (z : E₂ × E₂) : ℝ :=
  smoothedFiberwiseGaugeHamEuclid (modPlanarCoriolisHam h R₀) z

/-- Definitional expansion of `smoothedGaugeHamEuclid`. -/
theorem smoothedGaugeHamEuclid_def (h : T*E₂ → ℝ) (R₀ : ℝ) (z : E₂ × E₂) :
    smoothedGaugeHamEuclid h R₀ z =
      smoothedGaugeHam h R₀ (z.1, InnerProductSpace.toDual ℝ E₂ z.2) := by
  rw [smoothedGaugeHamEuclid, smoothedFiberwiseGaugeHamEuclid_def, smoothedGaugeHam]

/-- Evaluation of `smoothedGaugeHamEuclid` on a pair `(q, p)`. -/
theorem smoothedGaugeHamEuclid_apply (h : T*E₂ → ℝ) (R₀ : ℝ) (q p : E₂) :
    smoothedGaugeHamEuclid h R₀ (q, p) =
      smoothedGaugeHam h R₀ (q, InnerProductSpace.toDual ℝ E₂ p) :=
  smoothedGaugeHamEuclid_def h R₀ (q, p)

/-- `smoothedGaugeHam h R₀` is globally `C^n` (`1 ≤ n ≤ ∞`) on `T*E₂`. -/
theorem contDiff_smoothedGaugeHam {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {n : ℕ∞} (hn : 1 ≤ n) : ContDiff ℝ n (smoothedGaugeHam h R₀) :=
  contDiff_smoothedFiberwiseGaugeHam hn (modH_cd hh hR₀)
    (modH_hyp hh hR₀).1 (modH_hyp hh hR₀).2.1 (modH_hyp hh hR₀).2.2

/-- Exact Fréchet derivative of `smoothedGaugeHam h R₀` at any point `x` with `x.2 ≠ 0`. -/
theorem fderiv_smoothedGaugeHam_apply_of_ne_zero {h : T*E₂ → ℝ}
    (hh : h ∈ planarMagneticPerturbations) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {x : T*E₂} (hx : x.2 ≠ 0) (δ : T*E₂) :
    fderiv ℝ (smoothedGaugeHam h R₀) x δ =
      Real.smoothTransition (modCoriolisGauge h R₀ x ^ 2 - 1) *
        modCoriolisGauge h R₀ x * fderiv ℝ (modCoriolisGauge h R₀) x δ :=
  fderiv_smoothedFiberwiseGaugeHam_apply_of_ne_zero (modH_cd (n := 1) hh hR₀)
    (modH_hyp hh hR₀).1 (modH_hyp hh hR₀).2.1 (modH_hyp hh hR₀).2.2 hx δ

/-- Global `C¹` regularity and quadratic fiber bounds for `smoothedGaugeHamEuclid h R₀`. -/
theorem exists_quadraticFiberBounds_smoothedGaugeHamEuclid
    {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ContDiff ℝ 1 (smoothedGaugeHamEuclid h R₀) ∧
    ∃ (cLo cHi C₀ C₁ C₂ : ℝ),
      0 < cLo ∧ 0 < cHi ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ q p : E₂, 0 ≤ smoothedGaugeHamEuclid h R₀ (q, p)) ∧
      (∀ q p : E₂, smoothedGaugeHamEuclid h R₀ (q, p) ≤ cHi * ‖p‖ ^ 2) ∧
      (∀ q p : E₂, cLo * ‖p‖ ^ 2 - C₀ ≤ smoothedGaugeHamEuclid h R₀ (q, p)) ∧
      (∀ q p : E₂, cLo * ‖p‖ ^ 2 - C₀ ≤
        fderiv ℝ (smoothedGaugeHamEuclid h R₀) (q, p) (0, p) -
          smoothedGaugeHamEuclid h R₀ (q, p)) ∧
      (∀ q p δp : E₂,
        |fderiv ℝ (smoothedGaugeHamEuclid h R₀) (q, p) (0, δp)| ≤ C₁ * ‖p‖ * ‖δp‖) ∧
      (∀ q p δq : E₂,
        |fderiv ℝ (smoothedGaugeHamEuclid h R₀) (q, p) (δq, 0)| ≤ C₂ * ‖p‖ ^ 2 * ‖δq‖) := by
  obtain ⟨rMin, rMax, δ₀, K₁, K₂, hrMin, hrMax, hδ₀, hK₁, hK₂,
    h_neg, h_pos, h_liouv, h_vert, h_horiz⟩ := modPlanarCoriolisHam_starShaped_data hh hR₀
  exact exists_quadraticFiberBounds_smoothedFiberwiseGaugeHamEuclid (modH_cd (n := 1) hh hR₀)
    hrMin hrMax h_neg h_pos hδ₀ h_liouv hK₁ hK₂ h_vert h_horiz

/-- **Chord Reduction Theorem** for `modPlanarCoriolisHam h R₀`: every `C¹` Hamiltonian chord
`(q, p)` on `[0, 1]` of `smoothedGaugeHamEuclid h R₀` joining distinct basepoints `q₀ ≠ q₁` rescales
and reparametrizes to a positive-time cotangent Reeb chord `(v, η)` (`η > 0`) of
`(modPlanarCoriolisHam h R₀, 0)` joining `q₀` to `q₁`. -/
theorem exists_posTime_reebChord_modCoriolis_of_smoothedGaugeChord
    {h : T*E₂ → ℝ} (hh : h ∈ planarMagneticPerturbations) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {q₀ q₁ : E₂} (hq : q₀ ≠ q₁) {q p : ℝ → E₂}
    (hq_cont : ContinuousOn q (Set.Icc 0 1)) (hp_cont : ContinuousOn p (Set.Icc 0 1))
    (hq0 : q 0 = q₀) (hq1 : q 1 = q₁)
    (hq_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt q ((InnerProductSpace.toDual ℝ E₂).symm
        ((fderiv ℝ (smoothedGaugeHamEuclid h R₀) (q t, p t)).comp
          (ContinuousLinearMap.inr ℝ E₂ E₂))) (Set.Icc 0 1) t)
    (hp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt p (-((InnerProductSpace.toDual ℝ E₂).symm
        ((fderiv ℝ (smoothedGaugeHamEuclid h R₀) (q t, p t)).comp
          (ContinuousLinearMap.inl ℝ E₂ E₂)))) (Set.Icc 0 1) t) :
    ∃ (v : CotangentW12Path E₂) (η : ℝ),
      0 < η ∧ IsCotangentReebChord (modPlanarCoriolisHam h R₀) 0 q₀ q₁ v η :=
  exists_posTime_reebChord_of_smoothedGaugeChord (modH_cd (n := 1) hh hR₀)
    (modH_hyp hh hR₀).1 (modH_hyp hh hR₀).2.1 (modH_hyp hh hR₀).2.2 hq hq_cont hp_cont hq0 hq1
    hq_deriv hp_deriv

end ModCoriolisInstantiation

/-! ### 5. Non-Vacuity Witness (under standard Lean axioms) -/

section Witness

example (x : ℝ × StrongDual ℝ ℝ) (hx : x.2 ≠ 0) :
    ContDiffAt ℝ ∞
      (fiberwiseGauge (fun z : ℝ × StrongDual ℝ ℝ ↦ 1 / 2 * (z.2 1) ^ 2 - 1)) x := by
  let eval1 : (ℝ × StrongDual ℝ ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ))
  let H : ℝ × StrongDual ℝ ℝ → ℝ := fun z ↦ 1 / 2 * (eval1 z) ^ 2 - 1
  have hH_cd : ContDiff ℝ ∞ H := (contDiff_const.mul (eval1.contDiff.pow 2)).sub contDiff_const
  refine contDiffAt_fiberwiseGauge (WithTop.coe_le_coe.mpr le_top) hH_cd
    (fun q ↦ by simp [H, eval1]) (fun y hy ↦ ?_) (fun q p hp ↦ ?_) hx
  · have hγ : HasDerivAt (fun s : ℝ ↦ (y.1, s • y.2)) (TauCeti.cotangentLiouvilleField y) 1 := by
      rw [TauCeti.cotangentLiouvilleField_apply]; simpa only [one_smul] using
        hasDerivAt_prodMk (hasDerivAt_const 1 y.1) ((hasDerivAt_id' 1).smul_const y.2)
    have hfd : HasFDerivAt H (fderiv ℝ H y) (y.1, (1 : ℝ) • y.2) := by
      simpa only [one_smul] using ((hH_cd.of_le (by simp)).differentiable one_ne_zero y).hasFDerivAt
    have hfun : (fun s : ℝ ↦ H (y.1, s • y.2)) = fun s : ℝ ↦ 1 / 2 * (y.2 1) ^ 2 * s ^ 2 - 1 := by
      ext s; simp only [H, eval1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul]; ring
    have hcomp := hfd.comp_hasDerivAt (1 : ℝ) hγ
    change HasDerivAt (fun s : ℝ ↦ H (y.1, s • y.2)) _ 1 at hcomp; rw [hfun] at hcomp
    have hder : HasDerivAt (fun s : ℝ ↦ 1 / 2 * (y.2 1) ^ 2 * s ^ 2 - 1) ((y.2 1) ^ 2) 1 :=
      (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 * (y.2 1) ^ 2)).sub_const 1).congr_deriv
        (by norm_num; ring)
    have hval := hcomp.unique hder
    change 1 / 2 * (y.2 1) ^ 2 - 1 = 0 at hy; linarith
  · have hp1 : p 1 ≠ 0 := fun h0 ↦ hp (ContinuousLinearMap.ext fun t ↦ by
      rw [show t = t • (1 : ℝ) by simp, map_smul, h0, smul_zero]; rfl)
    refine ⟨2 / |p 1|, div_pos two_pos (abs_pos.mpr hp1), ?_⟩
    simp only [H, eval1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul]
    rw [mul_pow, div_pow, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 hp1)]; norm_num

end Witness

end PaperLib.RabinowitzFloer

end
