module

public import PaperLib.Analysis.Holder.PointwiseMonofractal
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Pointwise Hölder Bounds, Global Hölder Regularity, and Spectrum Witnesses

This module establishes the local window geometry, local-to-set oscillation comparison, and
two-sided power-law characterization of the extended-real local Hölder exponent, proves global
Hölder continuity of strongly uniformly oscillating functions on compact intervals with nonempty
interior, and constructs explicit benchmark families witnessing constant (`⊤`), jump-discontinuity
(`0`), affine monofractal (`1`), and bifractal root-singularity (`{α, 1}`) local Hölder spectra.

## Main declarations

* `Monofractal.min_le_volume_real_Icc_inter_Icc`,
  `Monofractal.localOscWithin_le_oscOn_inter_Icc`,
  `Monofractal.oscOn_inter_Icc_le_two_mul_localOscWithin`,
  `Monofractal.localHolderExponentWithin_eq_of_eventually_bounds`: local intersection window
  lower length bounds, comparison between punctured local oscillation and set oscillation, and
  power-law evaluation of `localHolderExponentWithin`.
* `Monofractal.IsStronglyUniformlyOscillatingOn.exists_holderOnWith`: global `β`-Hölder continuity
  of strongly uniformly oscillating maps on compact order-connected sets with nonempty interior.
* `Monofractal.localHolderExponentWithin_const`, `Monofractal.avgOsc_const`,
  `Monofractal.not_isMonofractalOn_const`, `Monofractal.not_isUniformlyOscillatingOn_const`:
  constant-function oscillation and non-monofractality / non-uniform-oscillation benchmarks.
* `Monofractal.isMonofractalOn_affine`, `Monofractal.isUniformlyOscillatingOn_affine`,
  `Monofractal.not_isStronglyUniformlyOscillatingOn_affine`: nonzero affine witnesses separating
  monofractality and uniform oscillation at exponent `1` from strong uniform oscillation.
* `Monofractal.localHolderExponentWithin_rpow_sub_left`,
  `Monofractal.localHolderExponentWithin_rpow_sub_Ioc`,
  `Monofractal.not_isMonofractalOn_rpow_sub`: bifractal root singularity `x ↦ (x - a) ^ α` on
  `[a, b]` with `α ∈ (0, 1)`.
* `Monofractal.localHolderExponentWithin_indicator_midpoint`,
  `Monofractal.localHolderExponentWithin_indicator_ne_midpoint`: midpoint step-function witness
  attaining local Hölder exponent `0` at `(a + b) / 2` and `⊤` elsewhere on `[a, b]`.

## References

* Faustin Adiceam, Volodymyr Pavlenkov, Evgeniy Zorin, *Rational Points near Monofractal Curves
  and the Strong Oscillation Principle*, arXiv:2609.16377 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Asymptotics
open scoped ENNReal NNReal Topology

namespace Monofractal

/-! ### 1. Local window geometry and pointwise Hölder power-law bounds -/

/-- For any point `x` of a nondegenerate closed interval `[a, b]` and any positive radius `η > 0`,
the real Lebesgue measure of `[a, b] ∩ [x - η, x + η]` is at least `min η (b - a)`. -/
theorem min_le_volume_real_Icc_inter_Icc {a b x η : ℝ} (hab : a < b)
    (hx : x ∈ Set.Icc a b) (hη : 0 < η) :
    min η (b - a) ≤
      MeasureTheory.volume.real (Set.Icc a b ∩ Set.Icc (x - η) (x + η)) := by
  let δ : ℝ := min η (b - a)
  have hδ_pos : 0 < δ := lt_min hη (sub_pos.mpr hab)
  have hδ_le_η : δ ≤ η := min_le_left _ _
  have hδ_le_ba : δ ≤ b - a := min_le_right _ _
  obtain ⟨u, v, huv, hv_sub_u, hsub⟩ :=
    exists_Icc_subset_inter_Icc_of_le_length hab hx hδ_pos hδ_le_ba
  have hsub_η : Set.Icc u v ⊆ Set.Icc a b ∩ Set.Icc (x - η) (x + η) := by
    intro t ht
    obtain ⟨htI, htx⟩ := hsub ht
    exact ⟨htI, ⟨by linarith [htx.1], by linarith [htx.2]⟩⟩
  have hfin : MeasureTheory.volume (Set.Icc a b ∩ Set.Icc (x - η) (x + η)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Icc])
      (MeasureTheory.measure_mono Set.inter_subset_left)
  calc
    min η (b - a) = v - u := hv_sub_u.symm
    _ = MeasureTheory.volume.real (Set.Icc u v) := (Real.volume_real_Icc_of_le huv.le).symm
    _ ≤ MeasureTheory.volume.real (Set.Icc a b ∩ Set.Icc (x - η) (x + η)) := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
      exact ENNReal.toReal_mono hfin (MeasureTheory.measure_mono hsub_η)

/-- When `f '' I` is bounded, `x ∈ I`, and `0 ≤ η`, the punctured local oscillation
`localOscWithin f I x η` is bounded above by the set oscillation on `I ∩ [x - η, x + η]`. -/
theorem localOscWithin_le_oscOn_inter_Icc {f : ℝ → ℝ} {I : Set ℝ}
    (hbdd : Bornology.IsBounded (f '' I)) {x η : ℝ} (hx : x ∈ I) (hη : 0 ≤ η) :
    localOscWithin f I x η ≤ oscOn f (I ∩ Set.Icc (x - η) (x + η)) := by
  have hbdd_inter : Bornology.IsBounded (f '' (I ∩ Set.Icc (x - η) (x + η))) :=
    hbdd.subset (Set.image_mono Set.inter_subset_left)
  have hx_mem : x ∈ I ∩ Set.Icc (x - η) (x + η) :=
    ⟨hx, sub_le_self x hη, le_add_of_nonneg_right hη⟩
  rw [localOscWithin_le_iff hbdd (oscOn_nonneg f _)]
  intro y hy _ hle
  have hy_mem : y ∈ I ∩ Set.Icc (x - η) (x + η) := by
    obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hle
    exact ⟨hy, by linarith, by linarith⟩
  exact abs_sub_le_oscOn hbdd_inter hx_mem hy_mem

/-- When `f '' I` is bounded, `x ∈ I`, and `0 ≤ η`, the set oscillation of `f` on
`I ∩ [x - η, x + η]` is at most `2 * localOscWithin f I x η`. -/
theorem oscOn_inter_Icc_le_two_mul_localOscWithin {f : ℝ → ℝ} {I : Set ℝ}
    (hbdd : Bornology.IsBounded (f '' I)) {x η : ℝ} (hx : x ∈ I) (hη : 0 ≤ η) :
    oscOn f (I ∩ Set.Icc (x - η) (x + η)) ≤ 2 * localOscWithin f I x η := by
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · have hinter : I ∩ Set.Icc (x - 0) (x + 0) = {x} := by
      rw [sub_zero, add_zero, Set.Icc_self, Set.inter_eq_right]
      exact Set.singleton_subset_iff.mpr hx
    rw [hinter, oscOn_singleton]
    linarith [localOscWithin_nonneg f I x 0]
  · have hbdd_inter : Bornology.IsBounded (f '' (I ∩ Set.Icc (x - η) (x + η))) :=
      hbdd.subset (Set.image_mono Set.inter_subset_left)
    have hnonneg : 0 ≤ 2 * localOscWithin f I x η := by
      linarith [localOscWithin_nonneg f I x η]
    rw [oscOn_le_iff hbdd_inter hnonneg]
    have hpt : ∀ u ∈ I ∩ Set.Icc (x - η) (x + η), |f x - f u| ≤ localOscWithin f I x η := by
      intro u hu
      rcases eq_or_ne x u with rfl | hxu
      · rw [sub_self, abs_zero]
        exact localOscWithin_nonneg f I x η
      · have hle : |x - u| ≤ η := abs_sub_le_iff.mpr ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩
        exact abs_sub_le_localOscWithin hbdd hu.1 (abs_sub_pos.mpr hxu) hle
    intro u hu v hv
    calc
      |f u - f v| = |(f x - f v) - (f x - f u)| := by ring_nf
      _ ≤ |f x - f v| + |f x - f u| := abs_sub _ _
      _ ≤ localOscWithin f I x η + localOscWithin f I x η := add_le_add (hpt v hv) (hpt u hu)
      _ = 2 * localOscWithin f I x η := by ring

private lemma eLocalOscWithin_ne_top_of_isBounded {f : ℝ → ℝ} {I : Set ℝ}
    (hbdd : Bornology.IsBounded (f '' I)) (x η : ℝ) :
    eLocalOscWithin f I x η ≠ ⊤ := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hle : eLocalOscWithin f I x η ≤ ENNReal.ofReal (|f x| + M) := by
    rw [eLocalOscWithin_def]
    refine iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    have hfy : |f y| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM (f y) (Set.mem_image_of_mem f hy.1)
    calc
      |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ |f x| + M := by linarith
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- If `f '' I` is bounded and `localOscWithin f I x η` satisfies a two-sided power-law bound
`c * η ^ γ ≤ localOscWithin f I x η ≤ C * η ^ γ` on `(0, η₀]` for positive constants
`c, C, η₀ > 0`, then `localHolderExponentWithin f I x = γ`. -/
theorem localHolderExponentWithin_eq_of_eventually_bounds {f : ℝ → ℝ} {I : Set ℝ}
    (hbdd : Bornology.IsBounded (f '' I)) {x γ c C η₀ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hη₀ : 0 < η₀)
    (hbounds : ∀ η ∈ Set.Ioc 0 η₀,
      c * η ^ γ ≤ localOscWithin f I x η ∧ localOscWithin f I x η ≤ C * η ^ γ) :
    localHolderExponentWithin f I x = (γ : EReal) := by
  rw [localHolderExponentWithin_def]
  have htend_log : Filter.Tendsto Real.log (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Real.tendsto_log_nhdsGT_zero
  have htend_lo :
      Filter.Tendsto (fun η : ℝ ↦ γ + Real.log C / Real.log η)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds γ) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atBot htend_log)
  have htend_hi :
      Filter.Tendsto (fun η : ℝ ↦ γ + Real.log c / Real.log η)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds γ) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atBot htend_log)
  have hmem : Set.Ioo 0 (min η₀ 1) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (lt_min hη₀ zero_lt_one)
  have hreal_tend :
      Filter.Tendsto (fun η : ℝ ↦ Real.log (localOscWithin f I x η) / Real.log η)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds γ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi ?_ ?_
    · filter_upwards [hmem] with η hη
      have hη_pos : 0 < η := hη.1
      have hη_le : η ≤ η₀ := hη.2.le.trans (min_le_left _ _)
      have hη_lt_one : η < 1 := hη.2.trans_le (min_le_right _ _)
      obtain ⟨hlo, hhi⟩ := hbounds η ⟨hη_pos, hη_le⟩
      have hrpow_pos : 0 < η ^ γ := Real.rpow_pos_of_pos hη_pos γ
      have hosc_pos : 0 < localOscWithin f I x η := (mul_pos hc hrpow_pos).trans_le hlo
      have hlog_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt_one
      have hlog_le : Real.log (localOscWithin f I x η) ≤ Real.log C + γ * Real.log η := by
        calc
          Real.log (localOscWithin f I x η) ≤ Real.log (C * η ^ γ) :=
            Real.log_le_log hosc_pos hhi
          _ = Real.log C + Real.log (η ^ γ) := Real.log_mul hC.ne' hrpow_pos.ne'
          _ = Real.log C + γ * Real.log η := by rw [Real.log_rpow hη_pos]
      have hdiv :
          (Real.log C + γ * Real.log η) / Real.log η ≤
            Real.log (localOscWithin f I x η) / Real.log η :=
        div_le_div_of_nonpos_of_le hlog_neg.le hlog_le
      have hsplit : (Real.log C + γ * Real.log η) / Real.log η = γ + Real.log C / Real.log η := by
        rw [add_div, mul_div_cancel_right₀ γ hlog_neg.ne, add_comm]
      exact hsplit ▸ hdiv
    · filter_upwards [hmem] with η hη
      have hη_pos : 0 < η := hη.1
      have hη_le : η ≤ η₀ := hη.2.le.trans (min_le_left _ _)
      have hη_lt_one : η < 1 := hη.2.trans_le (min_le_right _ _)
      obtain ⟨hlo, _⟩ := hbounds η ⟨hη_pos, hη_le⟩
      have hrpow_pos : 0 < η ^ γ := Real.rpow_pos_of_pos hη_pos γ
      have hc_pos : 0 < c * η ^ γ := mul_pos hc hrpow_pos
      have hlog_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt_one
      have hlog_ge : Real.log c + γ * Real.log η ≤ Real.log (localOscWithin f I x η) := by
        calc
          Real.log c + γ * Real.log η = Real.log c + Real.log (η ^ γ) := by
            rw [Real.log_rpow hη_pos]
          _ = Real.log (c * η ^ γ) := (Real.log_mul hc.ne' hrpow_pos.ne').symm
          _ ≤ Real.log (localOscWithin f I x η) := Real.log_le_log hc_pos hlo
      have hdiv :
          Real.log (localOscWithin f I x η) / Real.log η ≤
            (Real.log c + γ * Real.log η) / Real.log η :=
        div_le_div_of_nonpos_of_le hlog_neg.le hlog_ge
      have hsplit : (Real.log c + γ * Real.log η) / Real.log η = γ + Real.log c / Real.log η := by
        rw [add_div, mul_div_cancel_right₀ γ hlog_neg.ne, add_comm]
      exact hsplit ▸ hdiv
  have hereal_tend :
      Filter.Tendsto
        (fun η : ℝ ↦ ENNReal.log (eLocalOscWithin f I x η) / (Real.log η : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (γ : EReal)) := by
    have hcoe :
        Filter.Tendsto
          (fun η : ℝ ↦ ((Real.log (localOscWithin f I x η) / Real.log η : ℝ) : EReal))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (γ : EReal)) :=
      (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp hreal_tend
    refine hcoe.congr' ?_
    filter_upwards [hmem] with η hη
    have hη_pos : 0 < η := hη.1
    have hη_le : η ≤ η₀ := hη.2.le.trans (min_le_left _ _)
    obtain ⟨hlo, _⟩ := hbounds η ⟨hη_pos, hη_le⟩
    have hosc_pos : 0 < localOscWithin f I x η :=
      (mul_pos hc (Real.rpow_pos_of_pos hη_pos γ)).trans_le hlo
    have hne_top : eLocalOscWithin f I x η ≠ ⊤ := eLocalOscWithin_ne_top_of_isBounded hbdd x η
    have hne_zero : eLocalOscWithin f I x η ≠ 0 := by
      intro hzero
      rw [localOscWithin_def, hzero, ENNReal.toReal_zero] at hosc_pos
      exact lt_irrefl 0 hosc_pos
    rw [ENNReal.log_pos_real hne_zero hne_top, ← localOscWithin_def, EReal.coe_div]
  exact hereal_tend.liminf_eq

/-! ### 2. Global Hölder continuity of strongly uniformly oscillating maps -/

/-- Any strongly uniformly oscillating function with exponent `β` on a compact order-connected set
`I` with nonempty interior is globally `β`-Hölder continuous on `I`. -/
theorem IsStronglyUniformlyOscillatingOn.exists_holderOnWith {f : ℝ → ℝ} {I : Set ℝ}
    (hK : IsCompact I) (hO : I.OrdConnected) (hI : (interior I).Nonempty) {β : ℝ}
    (hf : IsStronglyUniformlyOscillatingOn f I β) :
    ∃ C : NNReal, HolderOnWith C ⟨β, hf.1.1.le⟩ f I := by
  obtain ⟨hβ, _, C₀, η, _, hC₀, hη, huv_est⟩ :=
    (isStronglyUniformlyOscillatingOn_iff_Icc hK hO hI).mp hf
  have hbddI : Bornology.IsBounded (f '' I) := hf.isBounded_image hK hO hI
  let K : ℝ := max C₀ (oscOn f I * η ^ (-β))
  have hK_nonneg : 0 ≤ K := le_max_of_le_left hC₀.le
  let K_nn : NNReal := ⟨K, hK_nonneg⟩
  refine ⟨K_nn, fun x hx y hy ↦ ?_⟩
  have hdist_le : |f x - f y| ≤ K * |x - y| ^ β := by
    rcases eq_or_ne x y with rfl | hxy
    · simp only [sub_self, abs_zero, Real.zero_rpow hβ.1.ne', mul_zero, le_rfl]
    · by_cases hle : |x - y| ≤ η
      · let u : ℝ := min x y
        let v : ℝ := max x y
        have huv : u < v := min_lt_max.mpr hxy
        have hsub : Set.Icc u v ⊆ I := by
          rcases le_total x y with hxy_le | hyx_le
          · simpa only [u, v, min_eq_left hxy_le, max_eq_right hxy_le] using hO.out hx hy
          · simpa only [u, v, min_eq_right hyx_le, max_eq_left hyx_le] using hO.out hy hx
        have hv_sub_u : v - u = |x - y| := by
          dsimp [u, v]
          rw [max_sub_min_eq_abs, abs_sub_comm]
        obtain ⟨hbdd_uv, _, hhi⟩ := huv_est u v huv hsub (hv_sub_u ▸ hle)
        calc
          |f x - f y| ≤ oscOn f (Set.Icc u v) :=
            abs_sub_le_oscOn hbdd_uv ⟨min_le_left x y, le_max_left x y⟩
              ⟨min_le_right x y, le_max_right x y⟩
          _ ≤ C₀ * (v - u) ^ β := hhi
          _ = C₀ * |x - y| ^ β := by rw [hv_sub_u]
          _ ≤ K * |x - y| ^ β :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) β)
      · have hgt : η < |x - y| := not_le.mp hle
        have hone_le : 1 ≤ η ^ (-β) * |x - y| ^ β := by
          have hrpow_le : η ^ β ≤ |x - y| ^ β := Real.rpow_le_rpow hη.le hgt.le hβ.1.le
          calc
            1 = η ^ (-β + β) := by rw [neg_add_cancel, Real.rpow_zero]
            _ = η ^ (-β) * η ^ β := Real.rpow_add hη (-β) β
            _ ≤ η ^ (-β) * |x - y| ^ β :=
              mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hη.le (-β))
        calc
          |f x - f y| ≤ oscOn f I := abs_sub_le_oscOn hbddI hx hy
          _ = oscOn f I * 1 := (mul_one _).symm
          _ ≤ oscOn f I * (η ^ (-β) * |x - y| ^ β) :=
            mul_le_mul_of_nonneg_left hone_le (oscOn_nonneg f I)
          _ = oscOn f I * η ^ (-β) * |x - y| ^ β := (mul_assoc _ _ _).symm
          _ ≤ K * |x - y| ^ β :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) β)
  have hK_coe : (K_nn : ℝ≥0∞) = ENNReal.ofReal K := (ENNReal.ofReal_coe_nnreal).symm
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, hK_coe]
  change ENNReal.ofReal |f x - f y| ≤ ENNReal.ofReal K * ENNReal.ofReal |x - y| ^ β
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hβ.1.le, ← ENNReal.ofReal_mul hK_nonneg]
  exact ENNReal.ofReal_le_ofReal hdist_le

/-! ### 3. Explicit pointwise Hölder spectrum witnesses -/

private lemma oscOn_const (c : ℝ) (J : Set ℝ) : oscOn (fun _ ↦ c) J = 0 := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact oscOn_empty _
  · rw [oscOn_def, hne.image_const, Metric.diam_singleton]

/-- Every constant function `x ↦ c` has local Hölder exponent `⊤` within any set `I` at every
point `x`. -/
@[simp]
theorem localHolderExponentWithin_const (c : ℝ) (I : Set ℝ) (x : ℝ) :
    localHolderExponentWithin (fun _ ↦ c) I x = ⊤ :=
  localHolderExponentWithin_eq_top_of_locallyConstant zero_lt_one fun _ _ _ ↦ rfl

/-- Every constant function `x ↦ c` has zero dyadic average oscillation of every order `k` over any
set `J`. -/
@[simp]
theorem avgOsc_const (c : ℝ) (J : Set ℝ) (k : ℕ) :
    avgOsc (fun _ ↦ c) J k = 0 := by
  rw [avgOsc_def]
  simp [oscOn_const]

/-- On any nondegenerate closed interval `[a, b]` (`a < b`), no constant function `x ↦ c` is
monofractal for any real exponent `γ`. -/
theorem not_isMonofractalOn_const {a b : ℝ} (hab : a < b) (c γ : ℝ) :
    ¬ IsMonofractalOn (fun _ ↦ c) (Set.Icc a b) γ := by
  intro h
  rw [isMonofractalOn_iff] at h
  have ha : localHolderExponentWithin (fun _ ↦ c) (Set.Icc a b) a = (γ : EReal) :=
    h.2 a ⟨le_rfl, hab.le⟩
  rw [localHolderExponentWithin_const] at ha
  exact EReal.coe_ne_top γ ha.symm

/-- On any nondegenerate closed interval `[a, b]` (`a < b`), no constant function `x ↦ c` is
uniformly oscillating for any real exponent `β`. -/
theorem not_isUniformlyOscillatingOn_const {a b : ℝ} (hab : a < b) (c β : ℝ) :
    ¬ IsUniformlyOscillatingOn (fun _ ↦ c) (Set.Icc a b) β := by
  intro h
  rw [isUniformlyOscillatingOn_iff] at h
  have hθ := h.2 (Set.Icc a b) (mem_dyadicIntervals_self _)
  simp only [avgOsc_const] at hθ
  have hev :
      (fun k : ℕ ↦ (MeasureTheory.volume.real (Set.Icc a b) / (2 : ℝ) ^ (k + 1)) ^ β)
        =ᶠ[Filter.atTop] (0 : ℕ → ℝ) :=
    Asymptotics.isBigO_zero_right_iff.mp hθ.isBigO_symm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hzero : (MeasureTheory.volume.real (Set.Icc a b) / (2 : ℝ) ^ (N + 1)) ^ β = 0 :=
    hN N le_rfl
  rw [Real.volume_real_Icc_of_le hab.le] at hzero
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpos : 0 < ((b - a) / (2 : ℝ) ^ (N + 1)) ^ β :=
    Real.rpow_pos_of_pos (div_pos hba (by positivity)) β
  exact hpos.ne' hzero

private lemma exists_mem_Icc_abs_sub_eq {a b x η : ℝ} (hx : x ∈ Set.Icc a b) (hη_pos : 0 < η)
    (hη_le : η ≤ (b - a) / 2) :
    ∃ y ∈ Set.Icc a b, |x - y| = η := by
  by_cases hxb : x + η ≤ b
  · refine ⟨x + η, ⟨by linarith [hx.1], hxb⟩, ?_⟩
    have hsub : x - (x + η) = -η := by ring
    rw [hsub, abs_neg, abs_of_pos hη_pos]
  · refine ⟨x - η, ⟨by linarith, by linarith [hx.2]⟩, ?_⟩
    have hsub : x - (x - η) = η := by ring
    rw [hsub, abs_of_pos hη_pos]

/-- Every nonconstant affine function `x ↦ m * x + d` (`m ≠ 0`) is monofractal with exponent `1`
on any nondegenerate closed interval `[a, b]` (`a < b`). -/
theorem isMonofractalOn_affine {a b : ℝ} (hab : a < b) {m : ℝ} (hm : m ≠ 0) (d : ℝ) :
    IsMonofractalOn (fun x ↦ m * x + d) (Set.Icc a b) 1 := by
  rw [isMonofractalOn_iff]
  refine ⟨⟨zero_le_one, le_rfl⟩, fun x hx ↦ ?_⟩
  have hcont : ContinuousOn (fun t ↦ m * t + d) (Set.Icc a b) := by fun_prop
  have hbdd : Bornology.IsBounded ((fun t ↦ m * t + d) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont).isBounded
  have hm_pos : 0 < |m| := abs_pos.mpr hm
  have hη₀ : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  refine localHolderExponentWithin_eq_of_eventually_bounds hbdd hm_pos hm_pos hη₀ fun η hη ↦ ?_
  rw [Real.rpow_one]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hxy⟩ := exists_mem_Icc_abs_sub_eq hx hη.1 hη.2
    calc
      |m| * η = |m| * |x - y| := by rw [hxy]
      _ = |(m * x + d) - (m * y + d)| := by
        rw [← abs_mul]
        congr 1
        ring
      _ ≤ localOscWithin (fun t ↦ m * t + d) (Set.Icc a b) x η :=
        abs_sub_le_localOscWithin hbdd hy (hxy.symm ▸ hη.1) hxy.le
  · rw [localOscWithin_le_iff hbdd (mul_nonneg (abs_nonneg m) hη.1.le)]
    intro y _ _ hle
    calc
      |(m * x + d) - (m * y + d)| = |m * (x - y)| := by congr 1; ring
      _ = |m| * |x - y| := abs_mul m (x - y)
      _ ≤ |m| * η := mul_le_mul_of_nonneg_left hle (abs_nonneg m)

private lemma oscOn_affine_Icc {u v : ℝ} (huv : u ≤ v) (m d : ℝ) :
    oscOn (fun x ↦ m * x + d) (Set.Icc u v) = |m| * (v - u) := by
  have hcont : ContinuousOn (fun x ↦ m * x + d) (Set.Icc u v) := by fun_prop
  have hbdd : Bornology.IsBounded ((fun x ↦ m * x + d) '' Set.Icc u v) :=
    (isCompact_Icc.image_of_continuousOn hcont).isBounded
  have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
  apply le_antisymm
  · rw [oscOn_le_iff hbdd (by positivity)]
    intro x hx y hy
    have hxy : |x - y| ≤ v - u :=
      abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
    calc
      |(m * x + d) - (m * y + d)| = |m * (x - y)| := by congr 1; ring
      _ = |m| * |x - y| := abs_mul m (x - y)
      _ ≤ |m| * (v - u) := mul_le_mul_of_nonneg_left hxy (abs_nonneg m)
  · calc
      |m| * (v - u) = |m| * |u - v| := by rw [abs_sub_comm, abs_of_nonneg hvu]
      _ = |(m * u + d) - (m * v + d)| := by
        rw [← abs_mul]
        congr 1
        ring
      _ ≤ oscOn (fun x ↦ m * x + d) (Set.Icc u v) :=
        abs_sub_le_oscOn hbdd ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩

/-- Every nonconstant affine function `x ↦ m * x + d` (`m ≠ 0`) is uniformly oscillating with
exponent `1` on any nondegenerate closed interval `[a, b]` (`a < b`). -/
theorem isUniformlyOscillatingOn_affine {a b : ℝ} (hab : a < b) {m : ℝ} (hm : m ≠ 0) (d : ℝ) :
    IsUniformlyOscillatingOn (fun x ↦ m * x + d) (Set.Icc a b) 1 := by
  rw [isUniformlyOscillatingOn_iff]
  have hcont : ContinuousOn (fun x ↦ m * x + d) (Set.Icc a b) := by fun_prop
  refine ⟨(isCompact_Icc.image_of_continuousOn hcont).isBounded, fun J hJ ↦ ?_⟩
  obtain ⟨n, i, rfl⟩ := (mem_dyadicIntervals_Icc_iff hab.le).mp hJ
  let u₀ : ℝ := a + (i : ℝ) * (b - a) / (2 : ℝ) ^ n
  let v₀ : ℝ := a + ((i : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n
  have hJeq : dyadicSubinterval (Set.Icc a b) n i = Set.Icc u₀ v₀ :=
    dyadicSubinterval_Icc_eq hab.le n i
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hstep : 0 ≤ (b - a) / (2 : ℝ) ^ n := by positivity
  have huv₀ : u₀ ≤ v₀ := by
    have hdiff : v₀ - u₀ = (b - a) / (2 : ℝ) ^ n := by dsimp [u₀, v₀]; ring
    linarith
  have havg_eq : ∀ k : ℕ,
      avgOsc (fun x ↦ m * x + d) (Set.Icc u₀ v₀) (k + 1) =
        |m| * (MeasureTheory.volume.real (Set.Icc u₀ v₀) / (2 : ℝ) ^ (k + 1)) ^ (1 : ℝ) := by
    intro k
    rw [avgOsc_def, Real.volume_real_Icc_of_le huv₀, Real.rpow_one]
    have hterm : ∀ j : Fin (2 ^ (k + 1)),
        oscOn (fun x ↦ m * x + d) (dyadicSubinterval (Set.Icc u₀ v₀) (k + 1) j) =
          |m| * ((v₀ - u₀) / (2 : ℝ) ^ (k + 1)) := by
      intro j
      rw [dyadicSubinterval_Icc_eq huv₀ (k + 1) j]
      have hvu₀ : 0 ≤ v₀ - u₀ := sub_nonneg.mpr huv₀
      have hstep_k : 0 ≤ (v₀ - u₀) / (2 : ℝ) ^ (k + 1) := by positivity
      have hle_j :
          u₀ + (j : ℝ) * (v₀ - u₀) / (2 : ℝ) ^ (k + 1) ≤
            u₀ + ((j : ℝ) + 1) * (v₀ - u₀) / (2 : ℝ) ^ (k + 1) := by
        have hdiff_j :
            u₀ + ((j : ℝ) + 1) * (v₀ - u₀) / (2 : ℝ) ^ (k + 1) -
              (u₀ + (j : ℝ) * (v₀ - u₀) / (2 : ℝ) ^ (k + 1)) =
                (v₀ - u₀) / (2 : ℝ) ^ (k + 1) := by ring
        linarith
      rw [oscOn_affine_Icc hle_j]
      congr 1
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hpow_ne]
  rw [hJeq]
  simp_rw [havg_eq]
  exact (Asymptotics.isTheta_const_mul_left (abs_ne_zero.mpr hm)).mpr Asymptotics.isTheta_rfl

/-- On any nondegenerate closed interval `[a, b]` (`a < b`), no affine function `x ↦ m * x + d` is
strongly uniformly oscillating for any real exponent `β`. -/
theorem not_isStronglyUniformlyOscillatingOn_affine {a b : ℝ} (hab : a < b) (m d β : ℝ) :
    ¬ IsStronglyUniformlyOscillatingOn (fun x ↦ m * x + d) (Set.Icc a b) β := by
  have hI : (interior (Set.Icc a b)).Nonempty := by
    rw [interior_Icc, Set.nonempty_Ioo]
    exact hab
  have hlip : LipschitzOnWith ‖m‖₊ (fun x ↦ m * x + d) (Set.Icc a b) := by
    refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y ↦ ?_)
    simp only [Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
    exact le_of_eq <| calc
      |(m * x + d) - (m * y + d)| = |m * (x - y)| := by congr 1; ring
      _ = |m| * |x - y| := abs_mul m (x - y)
  exact not_isStronglyUniformlyOscillatingOn_of_lipschitzOnWith isCompact_Icc Set.ordConnected_Icc
    hI hlip β

/-- For `a < b` and `α ∈ (0, 1)`, the root-singularity function `x ↦ (x - a) ^ α` has local Hölder
exponent `α` within `[a, b]` at the left endpoint `a`. -/
theorem localHolderExponentWithin_rpow_sub_left {a b : ℝ} (hab : a < b) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) :
    localHolderExponentWithin (fun x ↦ (x - a) ^ α) (Set.Icc a b) a = (α : EReal) := by
  let f : ℝ → ℝ := fun x ↦ (x - a) ^ α
  have hcont : ContinuousOn f (Set.Icc a b) :=
    (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα.1.le
  have hbdd : Bornology.IsBounded (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont).isBounded
  have hba : 0 < b - a := sub_pos.mpr hab
  refine localHolderExponentWithin_eq_of_eventually_bounds hbdd zero_lt_one zero_lt_one hba
    fun η hη ↦ ?_
  rw [one_mul]
  refine ⟨?_, ?_⟩
  · have hy_mem : a + η ∈ Set.Icc a b := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have hdiff : |a - (a + η)| = η := by
      have hsub : a - (a + η) = -η := by ring
      rw [hsub, abs_neg, abs_of_pos hη.1]
    have hf_val : |f a - f (a + η)| = η ^ α := by
      dsimp [f]
      rw [sub_self, Real.zero_rpow hα.1.ne', add_sub_cancel_left, zero_sub, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos hη.1 α)]
    exact hf_val ▸ abs_sub_le_localOscWithin hbdd hy_mem (hdiff.symm ▸ hη.1) hdiff.le
  · rw [localOscWithin_le_iff hbdd (Real.rpow_nonneg hη.1.le α)]
    intro y hy _ hle
    have hya_nonneg : 0 ≤ y - a := sub_nonneg.mpr hy.1
    have hya_le : y - a ≤ η := by
      have habs : |a - y| = y - a := by rw [abs_sub_comm, abs_of_nonneg hya_nonneg]
      exact habs ▸ hle
    dsimp [f]
    rw [sub_self, Real.zero_rpow hα.1.ne', zero_sub, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg hya_nonneg α)]
    exact Real.rpow_le_rpow hya_nonneg hya_le hα.1.le

/-- For `a < b` and `α ∈ (0, 1)`, the root-singularity function `x ↦ (x - a) ^ α` has local Hölder
exponent `1` within `[a, b]` at every point `x ∈ (a, b]`. -/
theorem localHolderExponentWithin_rpow_sub_Ioc {a b : ℝ} (hab : a < b) {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {x : ℝ} (hx : x ∈ Set.Ioc a b) :
    localHolderExponentWithin (fun x ↦ (x - a) ^ α) (Set.Icc a b) x = 1 := by
  let f : ℝ → ℝ := fun t ↦ (t - a) ^ α
  have hcont : ContinuousOn f (Set.Icc a b) :=
    (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα.1.le
  have hbdd : Bornology.IsBounded (f '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont).isBounded
  let d : ℝ := (x - a) / 2
  have hd_pos : 0 < d := half_pos (sub_pos.mpr hx.1)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let c : ℝ := α * (b - a) ^ (α - 1)
  let C : ℝ := α * d ^ (α - 1)
  have hc_pos : 0 < c := mul_pos hα.1 (Real.rpow_pos_of_pos hba_pos (α - 1))
  have hC_pos : 0 < C := mul_pos hα.1 (Real.rpow_pos_of_pos hd_pos (α - 1))
  let η₀ : ℝ := min d ((b - a) / 2)
  have hη₀_pos : 0 < η₀ := lt_min hd_pos (half_pos hba_pos)
  have hmvt : ∀ u v : ℝ, u ∈ Set.Icc (x - d) b → v ∈ Set.Icc (x - d) b → u < v →
      c * (v - u) ≤ |f v - f u| ∧ |f v - f u| ≤ C * (v - u) := by
    intro u v hu hv huv
    have hcont_uv : ContinuousOn f (Set.Icc u v) :=
      hcont.mono (Set.Icc_subset_Icc (by dsimp [d] at hu; linarith [hu.1, hx.1]) hv.2)
    have hderiv : ∀ t ∈ Set.Ioo u v, HasDerivAt f (α * (t - a) ^ (α - 1)) t := by
      intro t ht
      have hta_pos : 0 < t - a := by dsimp [d] at hu; linarith [hu.1, ht.1, hx.1]
      have hsub_deriv : HasDerivAt (fun s ↦ s - a) 1 t := by
        simpa using (hasDerivAt_id t).sub_const a
      simpa only [one_mul] using hsub_deriv.rpow_const (Or.inl hta_pos.ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ huv hcont_uv hderiv
    have hξ_lo : d ≤ ξ - a := by dsimp [d] at hu ⊢; linarith [hu.1, hξ.1]
    have hξ_pos : 0 < ξ - a := hd_pos.trans_le hξ_lo
    have hξ_hi : ξ - a ≤ b - a := by linarith [hv.2, hξ.2]
    have hexp_nonpos : α - 1 ≤ 0 := sub_nonpos.mpr hα.2.le
    have hslope_lo : c ≤ (f v - f u) / (v - u) := by
      rw [← hslope]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hξ_pos hξ_hi hexp_nonpos) hα.1.le
    have hslope_hi : (f v - f u) / (v - u) ≤ C := by
      rw [← hslope]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hd_pos hξ_lo hexp_nonpos) hα.1.le
    have hvu_pos : 0 < v - u := sub_pos.mpr huv
    have hfv_sub_lo : c * (v - u) ≤ f v - f u := (le_div_iff₀ hvu_pos).mp hslope_lo
    have hfv_sub_hi : f v - f u ≤ C * (v - u) := (div_le_iff₀ hvu_pos).mp hslope_hi
    have hfv_nonneg : 0 ≤ f v - f u := (mul_pos hc_pos hvu_pos).le.trans hfv_sub_lo
    rw [abs_of_nonneg hfv_nonneg]
    exact ⟨hfv_sub_lo, hfv_sub_hi⟩
  have hpair : ∀ y ∈ Set.Icc (x - d) b, y ≠ x →
      c * |x - y| ≤ |f x - f y| ∧ |f x - f y| ≤ C * |x - y| := by
    intro y hy hyx
    have hx_mem : x ∈ Set.Icc (x - d) b := ⟨by linarith, hx.2⟩
    rcases lt_or_gt_of_ne hyx with hy_lt | hx_lt
    · obtain ⟨hlo, hhi⟩ := hmvt y x hy hx_mem hy_lt
      have hxy : x - y = |x - y| := (abs_of_pos (sub_pos.mpr hy_lt)).symm
      exact ⟨by rwa [← hxy], by rwa [← hxy]⟩
    · obtain ⟨hlo, hhi⟩ := hmvt x y hx_mem hy hx_lt
      have hxy : y - x = |x - y| := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx_lt)]
      rw [abs_sub_comm (f x) (f y)]
      exact ⟨by rwa [← hxy], by rwa [← hxy]⟩
  have heq := localHolderExponentWithin_eq_of_eventually_bounds hbdd hc_pos hC_pos hη₀_pos
    fun η hη ↦ by
      rw [Real.rpow_one]
      have hη_le_d : η ≤ d := hη.2.trans (min_le_left _ _)
      have hη_le_ba : η ≤ (b - a) / 2 := hη.2.trans (min_le_right _ _)
      refine ⟨?_, ?_⟩
      · obtain ⟨y, hy, hxy⟩ := exists_mem_Icc_abs_sub_eq ⟨hx.1.le, hx.2⟩ hη.1 hη_le_ba
        have hy_win : y ∈ Set.Icc (x - d) b := by
          obtain ⟨h1, _⟩ := abs_sub_le_iff.mp hxy.le
          exact ⟨by linarith, hy.2⟩
        have hy_ne : y ≠ x := by
          rintro rfl
          rw [sub_self, abs_zero] at hxy
          exact hη.1.ne hxy
        calc
          c * η = c * |x - y| := by rw [hxy]
          _ ≤ |f x - f y| := (hpair y hy_win hy_ne).1
          _ ≤ localOscWithin f (Set.Icc a b) x η :=
            abs_sub_le_localOscWithin hbdd hy (hxy.symm ▸ hη.1) hxy.le
      · rw [localOscWithin_le_iff hbdd (mul_nonneg hC_pos.le hη.1.le)]
        intro y hy hpos hle
        have hy_win : y ∈ Set.Icc (x - d) b := by
          obtain ⟨h1, _⟩ := abs_sub_le_iff.mp hle
          exact ⟨by linarith, hy.2⟩
        have hy_ne : y ≠ x := by
          rintro rfl
          rw [sub_self, abs_zero] at hpos
          exact lt_irrefl 0 hpos
        exact (hpair y hy_win hy_ne).2.trans (mul_le_mul_of_nonneg_left hle hC_pos.le)
  simpa only [EReal.coe_one] using heq

/-- For `a < b` and `α ∈ (0, 1)`, the root-singularity function `x ↦ (x - a) ^ α` is not
monofractal on `[a, b]` for any real exponent `γ`. -/
theorem not_isMonofractalOn_rpow_sub {a b : ℝ} (hab : a < b) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (γ : ℝ) :
    ¬ IsMonofractalOn (fun x ↦ (x - a) ^ α) (Set.Icc a b) γ := by
  intro h
  rw [isMonofractalOn_iff] at h
  have ha : (α : EReal) = (γ : EReal) := by
    rw [← localHolderExponentWithin_rpow_sub_left hab hα]
    exact h.2 a ⟨le_rfl, hab.le⟩
  have hb : ((1 : ℝ) : EReal) = (γ : EReal) := by
    rw [EReal.coe_one, ← localHolderExponentWithin_rpow_sub_Ioc hab hα ⟨hab, le_rfl⟩]
    exact h.2 b ⟨hab.le, le_rfl⟩
  have hα_eq_one : α = 1 := EReal.coe_eq_coe_iff.mp (ha.trans hb.symm)
  exact hα.2.ne hα_eq_one

/-- For `a < b`, the indicator step function of `[(a + b) / 2, b]` has local Hölder exponent `0`
within `[a, b]` at the midpoint `(a + b) / 2`. -/
theorem localHolderExponentWithin_indicator_midpoint {a b : ℝ} (hab : a < b) :
    localHolderExponentWithin
      (Set.indicator (Set.Icc ((a + b) / 2) b) (fun _ ↦ (1 : ℝ)))
      (Set.Icc a b) ((a + b) / 2) = 0 := by
  let c₀ : ℝ := (a + b) / 2
  let f : ℝ → ℝ := Set.indicator (Set.Icc c₀ b) (fun _ ↦ (1 : ℝ))
  have hmem_range : ∀ t : ℝ, f t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    dsimp [f]
    by_cases ht : t ∈ Set.Icc c₀ b
    · simp [ht]
    · simp [ht]
  have hbdd : Bornology.IsBounded (f '' Set.Icc a b) :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset (by rintro _ ⟨t, _, rfl⟩; exact hmem_range t)
  have hfc₀_mem : c₀ ∈ Set.Icc c₀ b := ⟨le_rfl, by dsimp [c₀]; linarith⟩
  have hfc₀ : f c₀ = 1 := Set.indicator_of_mem hfc₀_mem (fun _ ↦ (1 : ℝ))
  have hη₀ : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  have heq := localHolderExponentWithin_eq_of_eventually_bounds hbdd zero_lt_one zero_lt_one hη₀
    fun η hη ↦ by
      rw [Real.rpow_zero, mul_one]
      refine ⟨?_, ?_⟩
      · let y : ℝ := c₀ - η
        have hy_Icc : y ∈ Set.Icc a b := ⟨by dsimp [y, c₀]; linarith [hη.2],
          by dsimp [y, c₀]; linarith [hη.1, hab]⟩
        have hy_not_mem : y ∉ Set.Icc c₀ b := fun hy_mem ↦ by
          dsimp [y] at hy_mem
          linarith [hη.1, hy_mem.1]
        have hfy : f y = 0 := Set.indicator_of_notMem hy_not_mem (fun _ ↦ (1 : ℝ))
        have hxy : |c₀ - y| = η := by
          have hsub : c₀ - y = η := by dsimp [y]; ring
          rw [hsub, abs_of_pos hη.1]
        have hf_diff : |f c₀ - f y| = 1 := by simp [hfc₀, hfy]
        exact hf_diff ▸ abs_sub_le_localOscWithin hbdd hy_Icc (hxy.symm ▸ hη.1) hxy.le
      · rw [localOscWithin_le_iff hbdd zero_le_one]
        intro y _ _ _
        obtain ⟨hlo, hhi⟩ := hmem_range y
        rw [hfc₀]
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  simpa only [EReal.coe_zero] using heq

/-- At every point `x ∈ [a, b]` distinct from `(a + b) / 2`, the indicator step function of
`[(a + b) / 2, b]` has local Hölder exponent `⊤` within `[a, b]`. -/
theorem localHolderExponentWithin_indicator_ne_midpoint {a b x : ℝ} (hx : x ∈ Set.Icc a b)
    (hne : x ≠ (a + b) / 2) :
    localHolderExponentWithin
      (Set.indicator (Set.Icc ((a + b) / 2) b) (fun _ ↦ (1 : ℝ)))
      (Set.Icc a b) x = ⊤ := by
  let c₀ : ℝ := (a + b) / 2
  have hη₀ : 0 < |x - c₀| / 2 := half_pos (abs_sub_pos.mpr hne)
  refine localHolderExponentWithin_eq_top_of_locallyConstant hη₀ fun y hy hxy ↦ ?_
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hxy
  rcases lt_or_gt_of_ne hne with hx_lt | hx_gt
  · have hxc₀ : |x - c₀| = c₀ - x := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hx_lt)]
    have hy_lt : y < c₀ := by linarith
    have hx_not : x ∉ Set.Icc c₀ b := fun h ↦ hx_lt.not_ge h.1
    have hy_not : y ∉ Set.Icc c₀ b := fun h ↦ hy_lt.not_ge h.1
    rw [Set.indicator_of_notMem hy_not, Set.indicator_of_notMem hx_not]
  · have hxc₀ : |x - c₀| = x - c₀ := abs_of_pos (sub_pos.mpr hx_gt)
    have hy_gt : c₀ < y := by linarith
    have hx_mem : x ∈ Set.Icc c₀ b := ⟨hx_gt.le, hx.2⟩
    have hy_mem : y ∈ Set.Icc c₀ b := ⟨hy_gt.le, hy.2⟩
    rw [Set.indicator_of_mem hy_mem, Set.indicator_of_mem hx_mem]

end Monofractal
