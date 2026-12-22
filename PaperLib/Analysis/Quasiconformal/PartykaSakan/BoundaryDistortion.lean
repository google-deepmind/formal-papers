/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Contributors
-/
module

public import PaperLib.Analysis.Quasiconformal.PartykaSakan.RectMap

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Boundary Chord Distortion for Quasiconformal Self-Mappings of the Unit Disk

This module proves the sharp Mori--Hersch--Pfluger boundary chord-ratio distortion estimates for
$C^1$ $K$-quasiconformal self-diffeomorphisms of `Metric.ball 0 1` fixing `0` (and in particular
for $K$-quasiconformal harmonic self-mappings fixing `0`).

Using the conformal rectangle map `diskToRect` from `RectMap`, the horizontal-line length--area
method on the odd square-root lift `F̃`, and the Hersch--Pfluger inequality `herschPfluger_le`
from `EllipticModulus`, we prove for `0 < |t₂ - t₁| ≤ π`:
$$2^{5(1-K)/2} \left(\frac{|t_2 - t_1|}{\pi}\right)^{K-1} \|e^{i t_2} - e^{i t_1}\|
  \le \|F(e^{i t_2}) - F(e^{i t_1})\|
  \le 2^{5(1-K^{-1})/2} \left(\frac{|t_2 - t_1|}{\pi}\right)^{K^{-1}-1}
    \|e^{i t_2} - e^{i t_1}\|.$$

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., AMS, 2006, Ch. III.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973,
  Ch. II, §3.
* D. Partyka and K.-I. Sakan, *On bi-Lipschitz type inequalities for quasiconformal harmonic
  mappings*, Ann. Acad. Sci. Fenn. Math. **32** (2007), no. 2, 579--594.
-/

public section

noncomputable section

namespace PaperLib

open Bornology Complex Filter MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal

/-! ### Horizontal-line length--area modulus inequality on the square-root lift -/

private lemma volume_reProdIm_Ioo {a b c d : ℝ} (hab : a ≤ b) (_hcd : c ≤ d) :
    volume (Ioo a b ×ℂ Ioo c d) = ENNReal.ofReal ((b - a) * (d - c)) := by
  have hpre : Ioo a b ×ℂ Ioo c d = Complex.measurableEquivRealProd ⁻¹' (Ioo a b ×ˢ Ioo c d) := by
    ext z; rfl
  rw [hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private lemma tan_half_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    Real.tan (a / 2) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith), ?_⟩
  rw [← Real.tan_pi_div_four]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma sin_le_herschPfluger_of_odd_quasiconformal {K a b : ℝ} {Ftilde : ℂ → ℂ}
    (ha0 : 0 < a) (ha1 : a < π / 2) (hb0 : 0 < b) (hb1 : b < π / 2)
    (hFt_cont : ContinuousOn Ftilde (closedBall (0 : ℂ) 1))
    (hFt0 : Ftilde 0 = 0)
    (hFt_neg : ∀ w ∈ closedBall (0 : ℂ) 1, Ftilde (-w) = -Ftilde w)
    (hFt_qc : IsQuasiconformalDiffeoOn K Ftilde (ball (0 : ℂ) 1 \ {0}) (ball (0 : ℂ) 1 \ {0}))
    (harc : (∀ θ ∈ Icc a (π - a), ∃ ψ ∈ Icc b (π - b),
        Ftilde (Complex.exp ((θ : ℂ) * I)) = Complex.exp ((ψ : ℂ) * I)) ∨
      (∀ θ ∈ Icc a (π - a), ∃ ψ ∈ Icc (-(π - b)) (-b),
        Ftilde (Complex.exp ((θ : ℂ) * I)) = Complex.exp ((ψ : ℂ) * I))) :
    Real.sin b ≤ 4 ^ (1 - K⁻¹) * Real.sin a ^ K⁻¹ := by
  set k₁ := Real.tan (a / 2) ^ 2
  set k₂ := Real.tan (b / 2) ^ 2
  set K₁ := completeEllipticK k₁
  set K₁' := completeEllipticK' k₁
  set K₂ := completeEllipticK k₂
  set K₂' := completeEllipticK' k₂
  have ht₁ := tan_half_mem_Ioo ha0 ha1
  have ht₂ := tan_half_mem_Ioo hb0 hb1
  have hk₁0 : 0 < k₁ := sq_pos_of_pos ht₁.1
  have hk₁1 : k₁ < 1 := by nlinarith [ht₁.1, ht₁.2]
  have hk₂0 : 0 < k₂ := sq_pos_of_pos ht₂.1
  have hk₂1 : k₂ < 1 := by nlinarith [ht₂.1, ht₂.2]
  have hK₁_pos : 0 < K₁ := completeEllipticK_pos hk₁0 hk₁1
  have hK₁'_pos : 0 < K₁' := completeEllipticK'_pos hk₁0 hk₁1
  have hK₂_pos : 0 < K₂ := completeEllipticK_pos hk₂0 hk₂1
  have hK₂'_pos : 0 < K₂' := completeEllipticK'_pos hk₂0 hk₂1
  set R₁ : Set ℂ := Ioo (-K₁) K₁ ×ℂ Ioo 0 K₁'
  set R₂ : Set ℂ := Ioo (-K₂) K₂ ×ℂ Ioo 0 K₂'
  set Φ₁ := diskToRect a
  set Φ₂ := diskToRect b
  have hΦ₁_qc : IsQuasiconformalDiffeoOn 1 Φ₁ (ball (0 : ℂ) 1) R₁ :=
    isQuasiconformalDiffeoOn_diskToRect ha0 ha1
  have hΦ₂_qc : IsQuasiconformalDiffeoOn 1 Φ₂ (ball (0 : ℂ) 1) R₂ :=
    isQuasiconformalDiffeoOn_diskToRect hb0 hb1
  have hΦ₁_cont : ContinuousOn Φ₁ (closedBall (0 : ℂ) 1) := continuousOn_diskToRect ha0 ha1
  have hΦ₂_cont : ContinuousOn Φ₂ (closedBall (0 : ℂ) 1) := continuousOn_diskToRect hb0 hb1
  set p₀ := Φ₁ 0
  set q₀ := Φ₂ 0
  have hp₀ : p₀ ∈ R₁ := hΦ₁_qc.2.2.2.1.mapsTo (by simp [mem_ball])
  have hq₀ : q₀ ∈ R₂ := hΦ₂_qc.2.2.2.1.mapsTo (by simp [mem_ball])
  -- Restrict `Φ₁⁻¹` and `Φ₂` to the punctured domains so `H = Φ₂ ∘ Ftilde ∘ Φ₁⁻¹` is $K$-qc.
  set Ψ₁ := Function.invFunOn Φ₁ (ball (0 : ℂ) 1)
  have hΨ₁_qc_full : IsQuasiconformalDiffeoOn 1 Ψ₁ R₁ (ball (0 : ℂ) 1) := hΦ₁_qc.symm
  have hΨ₁_bij_punc : Set.BijOn Ψ₁ (R₁ \ {p₀}) (ball (0 : ℂ) 1 \ {0}) := by
    have hinv := hΦ₁_qc.2.2.2.1.invOn_invFunOn
    have hbij := hΨ₁_qc_full.2.2.2.1
    refine ⟨fun w hw ↦ ⟨hbij.mapsTo hw.1, fun h0 ↦ hw.2 ?_⟩,
      hbij.injOn.mono sdiff_subset, fun z hz ↦ ⟨Φ₁ z, ⟨hΦ₁_qc.2.2.2.1.mapsTo hz.1,
        fun h0 ↦ hz.2 (hΦ₁_qc.2.2.2.1.injOn hz.1 (by simp [mem_ball]) h0)⟩,
        hinv.1 hz.1⟩⟩
    have h1 : Φ₁ (Ψ₁ w) = w := hinv.2 hw.1
    rw [h0] at h1
    exact h1.symm
  have hΨ₁_qc : IsQuasiconformalDiffeoOn 1 Ψ₁ (R₁ \ {p₀}) (ball (0 : ℂ) 1 \ {0}) :=
    hΨ₁_qc_full.mono (isOpen_Ioo.reProdIm isOpen_Ioo |>.sdiff isClosed_singleton)
      (isOpen_ball.sdiff isClosed_singleton) sdiff_subset sdiff_subset hΨ₁_bij_punc
  have hΦ₂_bij_punc : Set.BijOn Φ₂ (ball (0 : ℂ) 1 \ {0}) (R₂ \ {q₀}) := by
    have hbij := hΦ₂_qc.2.2.2.1
    refine ⟨fun z hz ↦ ⟨hbij.mapsTo hz.1, fun h0 ↦ hz.2 (hbij.injOn hz.1 (by simp [mem_ball]) h0)⟩,
      hbij.injOn.mono sdiff_subset, fun w hw ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw.1
    exact ⟨z, ⟨hz, fun h0 ↦ hw.2 (by simpa [q₀] using congrArg Φ₂ h0)⟩, rfl⟩
  have hΦ₂_qc_punc : IsQuasiconformalDiffeoOn 1 Φ₂ (ball (0 : ℂ) 1 \ {0}) (R₂ \ {q₀}) :=
    hΦ₂_qc.mono (isOpen_ball.sdiff isClosed_singleton)
      (isOpen_Ioo.reProdIm isOpen_Ioo |>.sdiff isClosed_singleton)
      sdiff_subset sdiff_subset hΦ₂_bij_punc
  set H : ℂ → ℂ := Φ₂ ∘ (Ftilde ∘ Ψ₁)
  have hH_qc : IsQuasiconformalDiffeoOn K H (R₁ \ {p₀}) (R₂ \ {q₀}) := by
    have h1 := hΦ₂_qc_punc.comp (hFt_qc.comp hΨ₁_qc)
    simpa only [one_mul, mul_one] using h1
  -- Extract sign `s ∈ {1, -1}` of boundary real parts on the two vertical arcs.
  have harc_re : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ θ ∈ Icc a (π - a), (Φ₂ (Ftilde (Complex.exp ((θ : ℂ) * I)))).re = s * K₂) ∧
      (∀ θ ∈ Icc (-(π - a)) (-a), (Φ₂ (Ftilde (Complex.exp ((θ : ℂ) * I)))).re = -s * K₂) := by
    have hneg_exp : ∀ θ : ℝ, -Complex.exp ((θ : ℂ) * I) = Complex.exp (((θ - π : ℝ) : ℂ) * I) := by
      intro θ
      rw [show (((θ - π : ℝ) : ℂ) * I) = (θ : ℂ) * I + (-(π * I)) by push_cast; ring,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    have hneg_exp' : ∀ θ : ℝ, -Complex.exp ((θ : ℂ) * I) = Complex.exp (((θ + π : ℝ) : ℂ) * I) := by
      intro θ
      rw [show (((θ + π : ℝ) : ℂ) * I) = (θ : ℂ) * I + π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    rcases harc with hpos | hneg
    · refine ⟨1, Or.inl rfl, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
      · obtain ⟨ψ, hψ, hfeq⟩ := hpos θ hθ
        rw [hfeq, one_mul]; exact re_diskToRect_exp_eq_completeEllipticK hb0 hb1 hψ
      · have hθ' : θ + π ∈ Icc a (π - a) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        obtain ⟨ψ, hψ, hfeq⟩ := hpos (θ + π) hθ'
        have hexp_neg : Complex.exp ((θ : ℂ) * I) = -Complex.exp (((θ + π : ℝ) : ℂ) * I) := by
          rw [← hneg_exp', neg_neg]
        have hmem : Complex.exp (((θ + π : ℝ) : ℂ) * I) ∈ closedBall (0 : ℂ) 1 := by
          simp only [mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]; exact le_rfl
        rw [hexp_neg, hFt_neg _ hmem, hfeq, hneg_exp ψ]
        have hψ' : ψ - π ∈ Icc (-(π - b)) (-b) := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
        simpa using re_diskToRect_exp_eq_neg_completeEllipticK hb0 hb1 hψ'
    · refine ⟨-1, Or.inr rfl, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
      · obtain ⟨ψ, hψ, hfeq⟩ := hneg θ hθ
        rw [hfeq, neg_one_mul]; exact re_diskToRect_exp_eq_neg_completeEllipticK hb0 hb1 hψ
      · have hθ' : θ + π ∈ Icc a (π - a) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        obtain ⟨ψ, hψ, hfeq⟩ := hneg (θ + π) hθ'
        have hexp_neg : Complex.exp ((θ : ℂ) * I) = -Complex.exp (((θ + π : ℝ) : ℂ) * I) := by
          rw [← hneg_exp', neg_neg]
        have hmem : Complex.exp (((θ + π : ℝ) : ℂ) * I) ∈ closedBall (0 : ℂ) 1 := by
          simp only [mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]; exact le_rfl
        rw [hexp_neg, hFt_neg _ hmem, hfeq, hneg_exp' ψ]
        have hψ' : ψ + π ∈ Icc b (π - b) := ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
        simpa using re_diskToRect_exp_eq_completeEllipticK hb0 hb1 hψ'
  obtain ⟨s, hs_pm, hre_right, hre_left⟩ := harc_re
  -- Horizontal line length lower bound for every `y ∈ Ioo 0 K₁' \ {p₀.im}`.
  have hline_lb : ∀ y ∈ Ioo 0 K₁', y ≠ p₀.im →
      ENNReal.ofReal (2 * K₂) ≤ ∫⁻ x in Ioo (-K₁) K₁, ‖fderiv ℝ H ((x : ℂ) + (y : ℂ) * I)‖ₑ := by
    intro y hy hy_ne
    have hmaps_Ftilde : Set.MapsTo Ftilde (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
      intro w hw
      by_cases hw0 : w = 0
      · simp [hw0, hFt0, mem_closedBall]
      · by_cases hw1 : ‖w‖ < 1
        · exact ball_subset_closedBall (hFt_qc.2.2.2.1.mapsTo ⟨by simpa [mem_ball], hw0⟩).1
        · -- Continuity on `closedBall 0 1` preserves `closedBall 0 1` by radial approximation.
          have hnorm_le : ‖Ftilde w‖ ≤ 1 := by
            have htend_r : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ)) • w) atTop (𝓝 w) := by
              have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ))) atTop (𝓝 1) := by
                have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n + 2 : ℝ)) atTop (𝓝 (1 - 0)) := by
                  refine tendsto_const_nhds.sub ?_
                  exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp
                    (tendsto_add_atTop_nat 1)).congr fun n ↦ by
                    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
                simpa using hlim.congr fun n ↦ by
                  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
                  field_simp [hn]; ring
              simpa using h1.smul (tendsto_const_nhds (x := w))
            have hmem_cb : ∀ n : ℕ, ((n + 1 : ℝ) / (n + 2 : ℝ)) • w ∈ closedBall (0 : ℂ) 1 := by
              intro n
              simp only [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
                abs_of_pos (by positivity : 0 < ((n + 1 : ℝ) / (n + 2 : ℝ)))]
              have hle1 : (n + 1 : ℝ) / (n + 2 : ℝ) ≤ 1 := by
                rw [div_le_one (by positivity)]; linarith
              have hwle : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw
              nlinarith [norm_nonneg w]
            have hnorm_n : ∀ n : ℕ, ‖Ftilde (((n + 1 : ℝ) / (n + 2 : ℝ)) • w)‖ ≤ 1 := by
              intro n
              have hlt : ‖((n + 1 : ℝ) / (n + 2 : ℝ)) • w‖ < 1 := by
                simp only [norm_smul, Real.norm_eq_abs,
                  abs_of_pos (by positivity : 0 < ((n + 1 : ℝ) / (n + 2 : ℝ)))]
                have hlt1 : (n + 1 : ℝ) / (n + 2 : ℝ) < 1 := by
                  rw [div_lt_one (by positivity)]; linarith
                have hwle : ‖w‖ ≤ 1 := by simpa [mem_closedBall] using hw
                have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
                nlinarith
              have hne_n : ((n + 1 : ℝ) / (n + 2 : ℝ)) • w ≠ 0 :=
                smul_ne_zero (by positivity) hw0
              have hm := (hFt_qc.2.2.2.1.mapsTo ⟨by simpa [mem_ball] using hlt, hne_n⟩).1
              exact (by simpa [mem_ball] using hm : ‖_‖ < 1).le
            have htend_F : Tendsto (fun n : ℕ ↦ ‖Ftilde (((n + 1 : ℝ) / (n + 2 : ℝ)) • w)‖)
                atTop (𝓝 ‖Ftilde w‖) :=
              ((hFt_cont.continuousWithinAt hw).norm.tendsto).comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_r
                  (Eventually.of_forall hmem_cb))
            exact le_of_tendsto htend_F (Eventually.of_forall hnorm_n)
          simpa [mem_closedBall] using hnorm_le
    have hcomp_cont : ContinuousOn (Φ₂ ∘ Ftilde) (closedBall (0 : ℂ) 1) :=
      hΦ₂_cont.comp hFt_cont hmaps_Ftilde
    -- Choose sequences approaching the right and left endpoints of the horizontal line `Im = y`.
    set ε : ℕ → ℝ := fun n ↦ K₁ / (n + 2 : ℝ)
    have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos hK₁_pos (by positivity)
    have hε_lt : ∀ n, ε n < K₁ := fun n ↦ by
      dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
      simpa [ε, div_eq_mul_inv] using h1.const_mul K₁
    set zR : ℕ → ℂ := fun n ↦ Ψ₁ (((K₁ - ε n : ℝ) : ℂ) + (y : ℂ) * I)
    set zL : ℕ → ℂ := fun n ↦ Ψ₁ (((-K₁ + ε n : ℝ) : ℂ) + (y : ℂ) * I)
    have hzR_memR₁ : ∀ n, (((K₁ - ε n : ℝ) : ℂ) + (y : ℂ) * I) ∈ R₁ := fun n ↦
      ⟨by simp; constructor <;> linarith [hε_pos n, hε_lt n], by simpa using hy⟩
    have hzL_memR₁ : ∀ n, (((-K₁ + ε n : ℝ) : ℂ) + (y : ℂ) * I) ∈ R₁ := fun n ↦
      ⟨by simp; constructor <;> linarith [hε_pos n, hε_lt n], by simpa using hy⟩
    have hzR_ball : ∀ n, zR n ∈ ball (0 : ℂ) 1 := fun n ↦
      hΨ₁_qc_full.2.2.2.1.mapsTo (hzR_memR₁ n)
    have hzL_ball : ∀ n, zL n ∈ ball (0 : ℂ) 1 := fun n ↦
      hΨ₁_qc_full.2.2.2.1.mapsTo (hzL_memR₁ n)
    obtain ⟨ζR, hζR_mem, φ₁, hφ₁_mono, hζR_tend⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq (fun n ↦ ball_subset_closedBall (hzR_ball n))
    obtain ⟨ζL, hζL_mem, φ₂, hφ₂_mono, hζL_tend⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
        (fun n ↦ ball_subset_closedBall (hzL_ball (φ₁ n)))
    set φ := φ₁ ∘ φ₂
    have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
    have hζR_tend' : Tendsto (zR ∘ φ) atTop (𝓝 ζR) := hζR_tend.comp hφ₂_mono.tendsto_atTop
    have hΦ₁_ζR : Φ₁ ζR = (K₁ : ℂ) + (y : ℂ) * I := by
      have ht1 : Tendsto (fun n ↦ Φ₁ (zR (φ n))) atTop (𝓝 (Φ₁ ζR)) :=
        (hΦ₁_cont.continuousWithinAt hζR_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζR_tend'
            (Eventually.of_forall fun n ↦ ball_subset_closedBall (hzR_ball (φ n))))
      have ht2 : Tendsto (fun n ↦ Φ₁ (zR (φ n))) atTop (𝓝 ((K₁ : ℂ) + (y : ℂ) * I)) := by
        have heq : ∀ n, Φ₁ (zR (φ n)) = ((K₁ - ε (φ n) : ℝ) : ℂ) + (y : ℂ) * I := fun n ↦
          hΦ₁_qc.2.2.2.1.invOn_invFunOn.2 (hzR_memR₁ (φ n))
        simp_rw [heq]
        have hεφ : Tendsto (fun n ↦ ε (φ n)) atTop (𝓝 0) := hε_tend.comp hφ_mono.tendsto_atTop
        have hsub : Tendsto (fun n ↦ K₁ - ε (φ n)) atTop (𝓝 (K₁ - 0)) :=
          tendsto_const_nhds.sub hεφ
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hsub).add
          tendsto_const_nhds
      exact tendsto_nhds_unique ht1 ht2
    have hΦ₁_ζL : Φ₁ ζL = (-K₁ : ℂ) + (y : ℂ) * I := by
      have ht1 : Tendsto (fun n ↦ Φ₁ (zL (φ n))) atTop (𝓝 (Φ₁ ζL)) :=
        (hΦ₁_cont.continuousWithinAt hζL_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζL_tend
            (Eventually.of_forall fun n ↦ ball_subset_closedBall (hzL_ball (φ n))))
      have ht2 : Tendsto (fun n ↦ Φ₁ (zL (φ n))) atTop (𝓝 ((-K₁ : ℂ) + (y : ℂ) * I)) := by
        have heq : ∀ n, Φ₁ (zL (φ n)) = ((-K₁ + ε (φ n) : ℝ) : ℂ) + (y : ℂ) * I := fun n ↦
          hΦ₁_qc.2.2.2.1.invOn_invFunOn.2 (hzL_memR₁ (φ n))
        simp_rw [heq]
        have hεφ : Tendsto (fun n ↦ ε (φ n)) atTop (𝓝 0) := hε_tend.comp hφ_mono.tendsto_atTop
        have hadd : Tendsto (fun n ↦ -K₁ + ε (φ n)) atTop (𝓝 (-K₁ + 0)) :=
          tendsto_const_nhds.add hεφ
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hadd).add
          tendsto_const_nhds
      exact tendsto_nhds_unique ht1 ht2
    obtain ⟨θR, hθR, hζR_eq⟩ :=
      exists_exp_of_re_diskToRect_eq_completeEllipticK ha0 ha1 hζR_mem
        (by change (Φ₁ ζR).re = K₁; rw [hΦ₁_ζR]; simp)
        (by change (Φ₁ ζR).im ∈ Ioo 0 K₁'; rw [hΦ₁_ζR]; simpa using hy)
    obtain ⟨θL, hθL, hζL_eq⟩ :=
      exists_exp_of_re_diskToRect_eq_neg_completeEllipticK ha0 ha1 hζL_mem
        (by change (Φ₁ ζL).re = -K₁; rw [hΦ₁_ζL]; simp)
        (by change (Φ₁ ζL).im ∈ Ioo 0 K₁'; rw [hΦ₁_ζL]; simpa using hy)
    have hHR_tend : Tendsto (fun n ↦ (H (((K₁ - ε (φ n) : ℝ) : ℂ) + (y : ℂ) * I)).re)
        atTop (𝓝 (s * K₂)) := by
      have h1 : Tendsto (fun n ↦ ((Φ₂ ∘ Ftilde) (zR (φ n))).re) atTop
          (𝓝 ((Φ₂ (Ftilde ζR)).re)) :=
        (Complex.continuous_re.continuousAt.tendsto.comp
          ((hcomp_cont.continuousWithinAt hζR_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζR_tend'
              (Eventually.of_forall fun n ↦ ball_subset_closedBall (hzR_ball (φ n))))))
      rwa [hζR_eq, hre_right θR (Ioo_subset_Icc_self hθR)] at h1
    have hHL_tend : Tendsto (fun n ↦ (H (((-K₁ + ε (φ n) : ℝ) : ℂ) + (y : ℂ) * I)).re)
        atTop (𝓝 (-s * K₂)) := by
      have h1 : Tendsto (fun n ↦ ((Φ₂ ∘ Ftilde) (zL (φ n))).re) atTop
          (𝓝 ((Φ₂ (Ftilde ζL)).re)) :=
        (Complex.continuous_re.continuousAt.tendsto.comp
          ((hcomp_cont.continuousWithinAt hζL_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hζL_tend
              (Eventually.of_forall fun n ↦ ball_subset_closedBall (hzL_ball (φ n))))))
      rwa [hζL_eq, hre_left θL (Ioo_subset_Icc_self hθL)] at h1
    have hdiff_tend : Tendsto (fun n ↦
        |(H (((K₁ - ε (φ n) : ℝ) : ℂ) + (y : ℂ) * I)).re -
          (H (((-K₁ + ε (φ n) : ℝ) : ℂ) + (y : ℂ) * I)).re|) atTop (𝓝 (2 * K₂)) := by
      have hsub := (hHR_tend.sub hHL_tend).abs
      have hval : |s * K₂ - -s * K₂| = 2 * K₂ := by
        rcases hs_pm with rfl | rfl
        · rw [show (1 : ℝ) * K₂ - -(1 : ℝ) * K₂ = 2 * K₂ by ring, abs_of_pos (by positivity)]
        · rw [show (-1 : ℝ) * K₂ - -(-1 : ℝ) * K₂ = -(2 * K₂) by ring, abs_neg,
            abs_of_pos (by positivity)]
      rwa [hval] at hsub
    -- If the lintegral is `⊤`, the inequality is trivial; otherwise pass to `toReal`.
    by_cases htop : ∫⁻ x in Ioo (-K₁) K₁, ‖fderiv ℝ H ((x : ℂ) + (y : ℂ) * I)‖ₑ = ⊤
    · rw [htop]; exact le_top
    rw [← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal (le_of_tendsto hdiff_tend (Eventually.of_forall fun n ↦ ?_))
    set c := -K₁ + ε (φ n)
    set d := K₁ - ε (φ n)
    have hcd : c ≤ d := by
      dsimp only [c, d, ε]
      have hle : K₁ / (φ n + 2 : ℝ) ≤ K₁ / 2 :=
        div_le_div_of_nonneg_left hK₁_pos.le two_pos (by linarith [Nat.cast_nonneg (α := ℝ) (φ n)])
      linarith
    have hsub_Ioo : Icc c d ⊆ Ioo (-K₁) K₁ := fun x hx ↦
      ⟨by linarith [hx.1, hε_pos (φ n)], by linarith [hx.2, hε_pos (φ n)]⟩
    have hline_mem : ∀ x ∈ Ioo (-K₁) K₁, ((x : ℂ) + (y : ℂ) * I) ∈ R₁ \ {p₀} := fun x hx ↦
      ⟨⟨by simpa using hx, by simpa using hy⟩, fun h0 ↦ hy_ne (by
        have := congrArg Complex.im h0; simpa using this)⟩
    have hderiv_re : ∀ x ∈ uIcc c d,
        HasDerivAt (fun t : ℝ ↦ (H ((t : ℂ) + (y : ℂ) * I)).re)
          ((fderiv ℝ H ((x : ℂ) + (y : ℂ) * I) 1).re) x := by
      intro x hx
      rw [uIcc_of_le hcd] at hx
      have hH_cd : ContDiffAt ℝ 1 H ((x : ℂ) + (y : ℂ) * I) :=
        hH_qc.2.2.2.2.1.contDiffAt (hH_qc.2.1.mem_nhds (hline_mem x (hsub_Ioo hx)))
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
      have h2 := (hH_cd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x h1
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2
    have hcont_fd : ContinuousOn (fun t : ℝ ↦ fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)) (Icc c d) := by
      have hcd_R : ContDiffOn ℝ 1 H (R₁ \ {p₀}) := hH_qc.2.2.2.2.1
      have hfd_cont : ContinuousOn (fderiv ℝ H) (R₁ \ {p₀}) :=
        hcd_R.continuousOn_fderiv_of_isOpen hH_qc.2.1 le_rfl
      refine hfd_cont.comp (by fun_prop) (fun x hx ↦ hline_mem x (hsub_Ioo hx))
    have hint_re : IntervalIntegrable
        (fun t : ℝ ↦ (fderiv ℝ H ((t : ℂ) + (y : ℂ) * I) 1).re) volume c d := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hcd]
      have hc1 : ContinuousOn (fun t : ℝ ↦ (fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)) 1) (Icc c d) :=
        (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hcont_fd
      exact Complex.continuous_re.comp_continuousOn hc1
    have hint_norm : IntervalIntegrable
        (fun t : ℝ ↦ ‖fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)‖) volume c d := by
      rw [← uIcc_of_le hcd] at hcont_fd
      exact hcont_fd.norm.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_re hint_re
    calc |(H ((d : ℂ) + (y : ℂ) * I)).re - (H ((c : ℂ) + (y : ℂ) * I)).re|
        = |∫ t in c..d, (fderiv ℝ H ((t : ℂ) + (y : ℂ) * I) 1).re| := by rw [hftc]
      _ ≤ ∫ t in c..d, |(fderiv ℝ H ((t : ℂ) + (y : ℂ) * I) 1).re| :=
          intervalIntegral.abs_integral_le_integral_abs hcd
      _ ≤ ∫ t in c..d, ‖fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)‖ := by
          refine intervalIntegral.integral_mono_on hcd hint_re.abs hint_norm fun t _ ↦ ?_
          calc |(fderiv ℝ H ((t : ℂ) + (y : ℂ) * I) 1).re|
              ≤ ‖fderiv ℝ H ((t : ℂ) + (y : ℂ) * I) 1‖ := Complex.abs_re_le_norm _
            _ ≤ ‖fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)‖ * ‖(1 : ℂ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)‖ := by simp
      _ = (∫⁻ t in Ioc c d, ‖fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)‖ₑ).toReal := by
          rw [intervalIntegral.integral_of_le hcd]
          have hnn : ∀ t : ℝ, 0 ≤ ‖fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)‖ := fun _ ↦ norm_nonneg _
          rw [integral_eq_lintegral_of_nonneg_ae
            (f := fun t : ℝ ↦ ‖fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)‖)
            (Eventually.of_forall hnn) ((hint_norm.1).aestronglyMeasurable)]
          simp only [← ofReal_norm]
      _ ≤ (∫⁻ t in Ioo (-K₁) K₁, ‖fderiv ℝ H ((t : ℂ) + (y : ℂ) * I)‖ₑ).toReal := by
          refine ENNReal.toReal_mono htop (lintegral_mono_set ?_)
          exact fun t ht ↦ hsub_Ioo ⟨ht.1.le, ht.2⟩
  -- Integrate over `y ∈ Ioo 0 K₁'` via Tonelli and apply Cauchy--Schwarz on `R₁ \ {p₀}`.
  have hL1_lb : ENNReal.ofReal (2 * K₂ * K₁') ≤ ∫⁻ w in R₁ \ {p₀}, ‖fderiv ℝ H w‖ₑ := by
    have hvol_y : ∫⁻ y in Ioo 0 K₁', ENNReal.ofReal (2 * K₂) = ENNReal.ofReal (2 * K₂ * K₁') := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    have hstep1 : ENNReal.ofReal (2 * K₂ * K₁') ≤
        ∫⁻ y in Ioo 0 K₁', ∫⁻ x in Ioo (-K₁) K₁, ‖fderiv ℝ H ((x : ℂ) + (y : ℂ) * I)‖ₑ := by
      rw [← hvol_y]
      refine lintegral_mono_ae ?_
      have hne_ae : ∀ᵐ y ∂(volume.restrict (Ioo 0 K₁')), y ≠ p₀.im := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]; simp
      filter_upwards [hne_ae, ae_restrict_mem measurableSet_Ioo] with y hy_ne hy_mem
      exact hline_lb y hy_mem hy_ne
    have htonelli : ∫⁻ y in Ioo 0 K₁', ∫⁻ x in Ioo (-K₁) K₁,
          ‖fderiv ℝ H ((x : ℂ) + (y : ℂ) * I)‖ₑ =
        ∫⁻ w in R₁, ‖fderiv ℝ H w‖ₑ := by
      have hmeas_g : Measurable (fun w : ℂ ↦ ‖fderiv ℝ H w‖ₑ) :=
        (measurable_fderiv ℝ H).eNorm
      have hmp := Complex.volume_preserving_equiv_real_prod.symm
      have himg : Complex.measurableEquivRealProd.symm '' (Ioo (-K₁) K₁ ×ˢ Ioo 0 K₁') = R₁ := by
        ext w
        simp only [mem_image, mem_prod, R₁, mem_reProdIm]
        refine ⟨fun ⟨p, hp, hpw⟩ ↦ ?_, fun hw ↦ ⟨(w.re, w.im), hw, Complex.ext rfl rfl⟩⟩
        rw [← hpw]
        exact hp
      have h1 : ∫⁻ w in R₁, ‖fderiv ℝ H w‖ₑ =
          ∫⁻ p in Ioo (-K₁) K₁ ×ˢ Ioo 0 K₁',
            ‖fderiv ℝ H (Complex.measurableEquivRealProd.symm p)‖ₑ := by
        rw [← himg,
          (hmp.setLIntegral_comp_emb
            Complex.measurableEquivRealProd.symm.measurableEmbedding
            (fun w ↦ ‖fderiv ℝ H w‖ₑ) (Ioo (-K₁) K₁ ×ˢ Ioo 0 K₁')).symm]
      rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_symm (fun p : ℝ × ℝ ↦ ‖fderiv ℝ H (Complex.measurableEquivRealProd.symm p)‖ₑ)
          (hmeas_g.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦
        setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      have hpt : Complex.measurableEquivRealProd.symm (x, y) = (x : ℂ) + (y : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hpt]
    have hdiff_eq : ∫⁻ w in R₁ \ {p₀}, ‖fderiv ℝ H w‖ₑ = ∫⁻ w in R₁, ‖fderiv ℝ H w‖ₑ := by
      refine setLIntegral_congr ?_
      exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (by simp))
    rw [hdiff_eq, ← htonelli]
    exact hstep1
  have hL2_ub : ∫⁻ w in R₁ \ {p₀}, ‖fderiv ℝ H w‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (K * (2 * K₂ * K₂')) := by
    have hsq := hH_qc.lintegral_enorm_fderiv_sq_le
    have hvol2 : volume (R₂ \ {q₀}) = ENNReal.ofReal (2 * K₂ * K₂') := by
      have heq : volume (R₂ \ {q₀}) = volume R₂ := measure_sdiff_null (by simp)
      rw [heq, volume_reProdIm_Ioo (by linarith) hK₂'_pos.le]
      congr 1; ring
    have hK0 : 0 ≤ K := le_trans zero_le_one hH_qc.1
    rw [hvol2, ← ENNReal.ofReal_mul hK0] at hsq
    simpa only [ENNReal.rpow_two] using hsq
  have hvol1 : volume (R₁ \ {p₀}) = ENNReal.ofReal (2 * K₁ * K₁') := by
    have heq : volume (R₁ \ {p₀}) = volume R₁ := measure_sdiff_null (by simp)
    rw [heq, volume_reProdIm_Ioo (by linarith) hK₁'_pos.le]
    congr 1; ring
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (R₁ \ {p₀}))
    Real.HolderConjugate.two_two (f := fun _ : ℂ ↦ (1 : ℝ≥0∞))
    (g := fun w : ℂ ↦ ‖fderiv ℝ H w‖ₑ) aemeasurable_const
    ((measurable_fderiv ℝ H).eNorm.aemeasurable)
  have hL1_ub : ∫⁻ w in R₁ \ {p₀}, ‖fderiv ℝ H w‖ₑ ≤
      (ENNReal.ofReal (2 * K₁ * K₁')) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (K * (2 * K₂ * K₂'))) ^ (1 / 2 : ℝ) := by
    have hlhs : ∫⁻ w in R₁ \ {p₀}, ((fun _ : ℂ ↦ (1 : ℝ≥0∞)) * fun w ↦ ‖fderiv ℝ H w‖ₑ) w =
        ∫⁻ w in R₁ \ {p₀}, ‖fderiv ℝ H w‖ₑ := by simp [Pi.mul_apply]
    have h1int : ∫⁻ _ in R₁ \ {p₀}, (1 : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (2 * K₁ * K₁') := by
      simp [hvol1]
    rw [hlhs, h1int] at hcs
    exact hcs.trans (by gcongr)
  have hK0 : 0 ≤ K := le_trans zero_le_one hH_qc.1
  have hineq_enn : ENNReal.ofReal (2 * K₂ * K₁') ≤
      ENNReal.ofReal ((2 * K₁ * K₁') ^ (1 / 2 : ℝ) * (K * (2 * K₂ * K₂')) ^ (1 / 2 : ℝ)) := by
    calc ENNReal.ofReal (2 * K₂ * K₁')
        ≤ ∫⁻ w in R₁ \ {p₀}, ‖fderiv ℝ H w‖ₑ := hL1_lb
      _ ≤ (ENNReal.ofReal (2 * K₁ * K₁')) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (K * (2 * K₂ * K₂'))) ^ (1 / 2 : ℝ) := hL1_ub
      _ = ENNReal.ofReal ((2 * K₁ * K₁') ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ((K * (2 * K₂ * K₂')) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      _ = ENNReal.ofReal ((2 * K₁ * K₁') ^ (1 / 2 : ℝ) * (K * (2 * K₂ * K₂')) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_mul (by positivity)]
  have hineq_real : 2 * K₂ * K₁' ≤
      (2 * K₁ * K₁') ^ (1 / 2 : ℝ) * (K * (2 * K₂ * K₂')) ^ (1 / 2 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq_enn
  have hsq_real : (2 * K₂ * K₁') ^ 2 ≤ (2 * K₁ * K₁') * (K * (2 * K₂ * K₂')) := by
    calc (2 * K₂ * K₁') ^ 2
        ≤ ((2 * K₁ * K₁') ^ (1 / 2 : ℝ) * (K * (2 * K₂ * K₂')) ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hineq_real 2
      _ = ((2 * K₁ * K₁') ^ (1 / 2 : ℝ)) ^ (2 : ℝ) *
            ((K * (2 * K₂ * K₂')) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
          rw [mul_pow, Real.rpow_two, Real.rpow_two]
      _ = (2 * K₁ * K₁') * (K * (2 * K₂ * K₂')) := by
          rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
          norm_num
  have hmod_k : grotzschModulus k₁ ≤ K * grotzschModulus k₂ := by
    rw [grotzschModulus_def k₁, grotzschModulus_def k₂]
    have hratio : K₁' / K₁ ≤ K * (K₂' / K₂) := by
      rw [div_le_iff₀ hK₁_pos]
      have hmul : K₁' * K₂ ≤ K * K₁ * K₂' := by
        have hpos : 0 < 4 * K₂ * K₁' := by positivity
        nlinarith [hsq_real, hpos]
      calc K₁' = (K₁' * K₂) / K₂ := (mul_div_cancel_right₀ _ hK₂_pos.ne').symm
        _ ≤ (K * K₁ * K₂') / K₂ := div_le_div_of_nonneg_right hmul hK₂_pos.le
        _ = K * (K₂' / K₂) * K₁ := by ring
    have hpi2 : 0 ≤ π / 2 := by positivity
    calc π / 2 * K₁' / K₁ = (π / 2) * (K₁' / K₁) := by ring
      _ ≤ (π / 2) * (K * (K₂' / K₂)) := mul_le_mul_of_nonneg_left hratio hpi2
      _ = K * (π / 2 * K₂' / K₂) := by ring
  have hmod_sin : grotzschModulus (Real.sin a) ≤ K * grotzschModulus (Real.sin b) := by
    rw [grotzschModulus_tan_half_sq ha0 ha1, grotzschModulus_tan_half_sq hb0 hb1] at hmod_k
    linarith
  have hsin_a0 : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
  have hsin_a1 : Real.sin a < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl ha1
  have hsin_b0 : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
  have hsin_b1 : Real.sin b < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hb1
  exact herschPfluger_le hsin_a0 hsin_a1 hsin_b0 hsin_b1 hH_qc.1 hmod_sin

/-! ### Chord-ratio upper and lower bounds for quasiconformal self-mappings -/

private lemma sin_quarter_ge_inv_sqrt_two_mul_div_pi {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ π) :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (τ / π) ≤ Real.sin (τ / 4) := by
  have hconc : ConcaveOn ℝ (Icc (0 : ℝ) π) Real.sin := strictConcaveOn_sin_Icc.concaveOn
  set u : ℝ := τ / π
  have hu0 : 0 ≤ u := div_nonneg hτ0 Real.pi_pos.le
  have hu1 : u ≤ 1 := (div_le_one Real.pi_pos).mpr hτ1
  have h1 : (1 - u) * Real.sin 0 + u * Real.sin (π / 4) ≤
      Real.sin ((1 - u) * 0 + u * (π / 4)) :=
    hconc.2 ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith) hu0 (by ring)
  rw [Real.sin_zero, mul_zero, zero_add, zero_add, Real.sin_pi_div_four] at h1
  have harg : u * (π / 4) = τ / 4 := by dsimp only [u]; field_simp [Real.pi_pos.ne']
  rw [harg] at h1
  have hsqrt : √2 / 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hs]
    linarith
  rw [hsqrt] at h1
  linarith

private lemma norm_exp_sub_exp_eq_two_mul_sin (t₁ t₂ : ℝ) :
    ‖Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I)‖ =
      2 * |Real.sin ((t₂ - t₁) / 2)| := by
  set m := (t₁ + t₂) / 2
  set h := (t₂ - t₁) / 2
  have hfact : Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I) =
      Complex.exp ((m : ℂ) * I) * (2 * I * (Real.sin h : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI2 : I * I = -1 := Complex.I_mul_I
    have he1 : Complex.exp ((m : ℂ) * I) * Complex.exp ((h : ℂ) * I) =
        Complex.exp ((t₂ : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [m, h]; push_cast; ring
    have he2 : Complex.exp ((m : ℂ) * I) * Complex.exp (-((h : ℂ) * I)) =
        Complex.exp ((t₁ : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [m, h]; push_cast; ring
    have hmul : (2 : ℂ) * I * ((Complex.exp (-((h : ℂ) * I)) - Complex.exp ((h : ℂ) * I)) * I / 2) =
        Complex.exp ((h : ℂ) * I) - Complex.exp (-((h : ℂ) * I)) := by
      linear_combination (Complex.exp (-((h : ℂ) * I)) - Complex.exp ((h : ℂ) * I)) * hI2
    rw [neg_mul, hmul, mul_sub, he1, he2]
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  norm_num

private lemma bijOn_rotate_closedBall (γ : ℝ) :
    Set.BijOn (fun z : ℂ ↦ Complex.exp ((γ : ℂ) * I) * z)
      (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  refine ⟨fun z hz ↦ by simpa [mem_closedBall, norm_mul, Complex.norm_exp_ofReal_mul_I] using hz,
    fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.exp_ne_zero _) h, fun w hw ↦ ?_⟩
  refine ⟨Complex.exp (((-γ : ℝ) : ℂ) * I) * w, ?_, ?_⟩
  · have hneg : ‖Complex.exp (((-γ : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (-γ)
    simp only [mem_closedBall, dist_zero_right, norm_mul, hneg, one_mul] at hw ⊢; exact hw
  · dsimp only
    rw [← mul_assoc, ← Complex.exp_add,
      show (γ : ℂ) * I + ((-γ : ℝ) : ℂ) * I = 0 by push_cast; ring, Complex.exp_zero, one_mul]

private lemma bijOn_rotate_sphere (γ : ℝ) :
    Set.BijOn (fun z : ℂ ↦ Complex.exp ((γ : ℂ) * I) * z)
      (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
  refine ⟨fun z hz ↦ by simpa [mem_sphere, norm_mul, Complex.norm_exp_ofReal_mul_I] using hz,
    fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.exp_ne_zero _) h, fun w hw ↦ ?_⟩
  refine ⟨Complex.exp (((-γ : ℝ) : ℂ) * I) * w, ?_, ?_⟩
  · have hneg : ‖Complex.exp (((-γ : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (-γ)
    simp only [mem_sphere, dist_zero_right, norm_mul, hneg, one_mul] at hw ⊢; exact hw
  · dsimp only
    rw [← mul_assoc, ← Complex.exp_add,
      show (γ : ℂ) * I + ((-γ : ℝ) : ℂ) * I = 0 by push_cast; ring, Complex.exp_zero, one_mul]

private lemma isQuasiconformalDiffeoOn_rotate_punctured (γ : ℝ) :
    IsQuasiconformalDiffeoOn 1 (fun z : ℂ ↦ Complex.exp ((γ : ℂ) * I) * z)
      (ball (0 : ℂ) 1 \ {0}) (ball (0 : ℂ) 1 \ {0}) := by
  refine isQuasiconformalDiffeoOn_one_of_holomorphic
    (isOpen_ball.sdiff isClosed_singleton) (isOpen_ball.sdiff isClosed_singleton) ?_
    (differentiableOn_const _ |>.mul differentiableOn_id) fun z _ ↦ ?_
  · refine ⟨fun z hz ↦ ⟨by simpa [mem_ball, norm_mul, Complex.norm_exp_ofReal_mul_I] using hz.1,
        mul_ne_zero (Complex.exp_ne_zero _) hz.2⟩,
      fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.exp_ne_zero _) h, fun w hw ↦ ?_⟩
    refine ⟨Complex.exp (((-γ : ℝ) : ℂ) * I) * w,
      ⟨?_, mul_ne_zero (Complex.exp_ne_zero _) hw.2⟩, ?_⟩
    · have hneg : ‖Complex.exp (((-γ : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (-γ)
      simp only [mem_ball, dist_zero_right, norm_mul, hneg, one_mul]
      exact by simpa [mem_ball] using hw.1
    · dsimp only
      rw [← mul_assoc, ← Complex.exp_add,
        show (γ : ℂ) * I + ((-γ : ℝ) : ℂ) * I = 0 by push_cast; ring, Complex.exp_zero, one_mul]
  · have hda : HasDerivAt (fun z : ℂ ↦ Complex.exp ((γ : ℂ) * I) * z)
        (Complex.exp ((γ : ℂ) * I)) z := by
      simpa using (hasDerivAt_id z).const_mul (Complex.exp ((γ : ℂ) * I))
    rw [hda.deriv]; exact Complex.exp_ne_zero _

private lemma sin_quarter_image_le_of_isQuasiconformalDiffeoOn {K : ℝ} {f F : ℂ → ℂ}
    (hf : IsQuasiconformalDiffeoOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_bij : Set.BijOn F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hF_sph : Set.BijOn F (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1))
    {t₁ t₂ : ℝ} (ht_pos : 0 < t₂ - t₁) (ht_le : t₂ - t₁ ≤ π) :
    ∃ φ : ℝ, 0 < φ ∧ φ < 2 * π ∧
      ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ =
        2 * Real.sin (φ / 2) ∧
      Real.sin (φ / 4) ≤ 4 ^ (1 - K⁻¹) * Real.sin ((t₂ - t₁) / 4) ^ K⁻¹ := by
  set α := (t₁ + t₂) / 2
  set τ := t₂ - t₁
  set f₁ : ℂ → ℂ := fun z ↦ f (Complex.exp ((α : ℂ) * I) * z)
  set F₁ : ℂ → ℂ := fun z ↦ F (Complex.exp ((α : ℂ) * I) * z)
  have hf₁ : IsQuasiconformalDiffeoOn K f₁ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    simpa [f₁] using isQuasiconformalDiffeoOn_rotate hf α 0
  have hf₁0 : f₁ 0 = 0 := by simp [f₁, hf0]
  have hF₁_cont : ContinuousOn F₁ (closedBall (0 : ℂ) 1) :=
    hF_cont.comp (continuous_const.mul continuous_id).continuousOn
      (bijOn_rotate_closedBall α).mapsTo
  have hF₁_eq : Set.EqOn F₁ f₁ (ball (0 : ℂ) 1) := fun z hz ↦
    hF_eq (by simpa [mem_ball, norm_mul, Complex.norm_exp_ofReal_mul_I] using hz)
  obtain ⟨Ft₁, φ₁, d₁, hFt₁_cont, hFt₁0, -, hFt₁_neg, hFt₁_qc, -, hφ₁_mono, hφ₁_per,
      hF₁_exp, hFt₁_sph⟩ :=
    exists_sqrt_lift_of_isQuasiconformalDiffeoOn hf₁ hf₁0 hF₁_cont hF₁_eq
      (hF_bij.comp (bijOn_rotate_closedBall α)) (hF_sph.comp (bijOn_rotate_sphere α))
  set ψ₁ := φ₁ (-(τ / 2))
  set ψ₂ := φ₁ (τ / 2)
  set β := -(ψ₁ + ψ₂) / 2
  set φ_arc := |ψ₂ - ψ₁|
  have hφ_pos : 0 < φ_arc := by
    dsimp only [φ_arc, ψ₁, ψ₂]
    rcases hφ₁_mono with ⟨hinc, _⟩ | ⟨hdec, _⟩
    · exact abs_pos.mpr (sub_pos.mpr (hinc (by linarith))).ne'
    · exact abs_pos.mpr (sub_neg.mpr (hdec (by linarith))).ne
  have hφ_lt : φ_arc < 2 * π := by
    dsimp only [φ_arc, ψ₁, ψ₂]
    have hlt_per : τ / 2 < -(τ / 2) + 2 * π := by linarith
    rcases hφ₁_mono with ⟨hinc, rfl⟩ | ⟨hdec, rfl⟩
    · have h1 := hinc hlt_per
      rw [hφ₁_per, Int.cast_one, one_mul] at h1
      have h2 := hinc (show -(τ / 2) < τ / 2 by linarith)
      rw [abs_of_pos (by linarith)]; linarith
    · have h1 := hdec hlt_per
      rw [hφ₁_per, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
      have h2 := hdec (show -(τ / 2) < τ / 2 by linarith)
      rw [abs_of_neg (by linarith)]; linarith
  have hchord : ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ =
      2 * Real.sin (φ_arc / 2) := by
    have ht2_eq : Complex.exp ((t₂ : ℂ) * I) =
        Complex.exp ((α : ℂ) * I) * Complex.exp (((τ / 2 : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [α, τ]; push_cast; ring
    have ht1_eq : Complex.exp ((t₁ : ℂ) * I) =
        Complex.exp ((α : ℂ) * I) * Complex.exp (((-(τ / 2) : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [α, τ]; push_cast; ring
    rw [ht2_eq, ht1_eq]
    change ‖F₁ (Complex.exp (((τ / 2 : ℝ) : ℂ) * I)) -
      F₁ (Complex.exp (((-(τ / 2) : ℝ) : ℂ) * I))‖ = _
    rw [hF₁_exp, hF₁_exp, norm_exp_sub_exp_eq_two_mul_sin]
    dsimp only [φ_arc, ψ₁, ψ₂]
    have hpos : 0 ≤ Real.sin (|φ₁ (τ / 2) - φ₁ (-(τ / 2))| / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hφ_lt])
    rcases le_total 0 (φ₁ (τ / 2) - φ₁ (-(τ / 2))) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by rwa [abs_of_nonneg h] at hpos)]
    · rw [abs_of_nonpos h, show (φ₁ (τ / 2) - φ₁ (-(τ / 2))) / 2 =
          -(-(φ₁ (τ / 2) - φ₁ (-(τ / 2))) / 2) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (by rwa [abs_of_nonpos h] at hpos)]
  -- Rotate `Ft₁` by `β / 2` to obtain an odd $K$-qc lift matching the symmetric arcs.
  set Ft₂ : ℂ → ℂ := fun w ↦ Complex.exp (((β / 2 : ℝ) : ℂ) * I) * Ft₁ w
  have hFt₂_cont : ContinuousOn Ft₂ (closedBall (0 : ℂ) 1) := continuousOn_const.mul hFt₁_cont
  have hFt₂0 : Ft₂ 0 = 0 := by simp [Ft₂, hFt₁0]
  have hFt₂_neg : ∀ w ∈ closedBall (0 : ℂ) 1, Ft₂ (-w) = -Ft₂ w := fun w hw ↦ by
    simp [Ft₂, hFt₁_neg w hw]
  have hFt₂_qc : IsQuasiconformalDiffeoOn K Ft₂ (ball (0 : ℂ) 1 \ {0}) (ball (0 : ℂ) 1 \ {0}) := by
    have h1 := (isQuasiconformalDiffeoOn_rotate_punctured (β / 2)).comp hFt₁_qc
    simpa only [one_mul, mul_one, Function.comp_def] using h1
  have hFt₂_sph : ∀ θ : ℝ, Ft₂ (Complex.exp ((θ : ℂ) * I)) =
      Complex.exp ((((φ₁ (2 * θ) + β) / 2 : ℝ) : ℂ) * I) := by
    intro θ
    simp only [Ft₂, hFt₁_sph θ, ← Complex.exp_add]
    congr 1; push_cast; ring
  have harc : (∀ θ ∈ Icc (τ / 4) (π - τ / 4), ∃ ψ ∈ Icc (φ_arc / 4) (π - φ_arc / 4),
        Ft₂ (Complex.exp ((θ : ℂ) * I)) = Complex.exp ((ψ : ℂ) * I)) ∨
      (∀ θ ∈ Icc (τ / 4) (π - τ / 4), ∃ ψ ∈ Icc (-(π - φ_arc / 4)) (-(φ_arc / 4)),
        Ft₂ (Complex.exp ((θ : ℂ) * I)) = Complex.exp ((ψ : ℂ) * I)) := by
    rcases hφ₁_mono with ⟨hinc, rfl⟩ | ⟨hdec, rfl⟩
    · refine Or.inl fun θ hθ ↦ ⟨(φ₁ (2 * θ) + β) / 2, ⟨?_, ?_⟩, hFt₂_sph θ⟩
      · have h1 : ψ₂ ≤ φ₁ (2 * θ) := hinc.monotone (by linarith [hθ.1])
        have hpos : 0 ≤ ψ₂ - ψ₁ := sub_nonneg.mpr (hinc.monotone (by linarith))
        dsimp only [φ_arc, β]; rw [abs_of_nonneg hpos]; linarith
      · have h1 : φ₁ (2 * θ) ≤ φ₁ (-(τ / 2) + 2 * π) := hinc.monotone (by linarith [hθ.2])
        rw [hφ₁_per, Int.cast_one, one_mul] at h1
        have hpos : 0 ≤ ψ₂ - ψ₁ := sub_nonneg.mpr (hinc.monotone (by linarith))
        dsimp only [φ_arc, β]; rw [abs_of_nonneg hpos]; linarith
    · refine Or.inr fun θ hθ ↦ ⟨(φ₁ (2 * θ) + β) / 2, ⟨?_, ?_⟩, hFt₂_sph θ⟩
      · have h1 : φ₁ (-(τ / 2) + 2 * π) ≤ φ₁ (2 * θ) := hdec.antitone (by linarith [hθ.2])
        rw [hφ₁_per, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
        have hneg : ψ₂ - ψ₁ ≤ 0 := sub_nonpos.mpr (hdec.antitone (by linarith))
        dsimp only [φ_arc, β]; rw [abs_of_nonpos hneg]; linarith
      · have h1 : φ₁ (2 * θ) ≤ ψ₂ := hdec.antitone (by linarith [hθ.1])
        have hneg : ψ₂ - ψ₁ ≤ 0 := sub_nonpos.mpr (hdec.antitone (by linarith))
        dsimp only [φ_arc, β]; rw [abs_of_nonpos hneg]; linarith
  exact ⟨φ_arc, hφ_pos, hφ_lt, hchord,
    sin_le_herschPfluger_of_odd_quasiconformal (by linarith) (by linarith)
      (by linarith) (by linarith) hFt₂_cont hFt₂0 hFt₂_neg hFt₂_qc harc⟩

private lemma sin_half_le_chord_bound {K τ φ : ℝ} (hK : 1 ≤ K)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ π) (hφ0 : 0 < φ) (hφ1 : φ < 2 * π)
    (hsin : Real.sin (φ / 4) ≤ 4 ^ (1 - K⁻¹) * Real.sin (τ / 4) ^ K⁻¹) :
    Real.sin (φ / 2) ≤ (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (τ / π) ^ (K⁻¹ - 1) * Real.sin (τ / 2) := by
  set u := Real.sin (τ / 4)
  set v := Real.sin (φ / 4)
  have hu0 : 0 < u := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hv0 : 0 < v := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_u : 0 < Real.cos (τ / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_v : 0 ≤ Real.cos (φ / 4) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsin_τ : Real.sin (τ / 2) = 2 * u * Real.cos (τ / 4) := by
    rw [show τ / 2 = 2 * (τ / 4) by ring, Real.sin_two_mul]
  have hsin_φ : Real.sin (φ / 2) = 2 * v * Real.cos (φ / 4) := by
    rw [show φ / 2 = 2 * (φ / 4) by ring, Real.sin_two_mul]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have h1mK : 0 ≤ 1 - K⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hK)
  have hfac_ge_one : 1 ≤ (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (τ / π) ^ (K⁻¹ - 1) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) :=
      Real.one_le_rpow one_le_two (by positivity)
    have h2 : (1 : ℝ) ≤ (τ / π) ^ (K⁻¹ - 1) := by
      have hdiv_le : τ / π ≤ 1 := (div_le_one Real.pi_pos).mpr hτ1
      have hdiv_pos : 0 < τ / π := div_pos hτ0 Real.pi_pos
      calc (1 : ℝ) = (τ / π) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (τ / π) ^ (K⁻¹ - 1) := Real.rpow_le_rpow_of_exponent_ge hdiv_pos hdiv_le (by linarith)
    nlinarith
  rcases le_or_gt v u with hvu | huv
  · -- Case 1: `v ≤ u ≤ 1 / √2`, so `sin (φ/2) ≤ sin (τ/2)`.
    have hφ_le_τ : φ / 4 ≤ τ / 4 := by
      by_contra hlt
      push Not at hlt
      have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hlt
      linarith
    have hsin_le : Real.sin (φ / 2) ≤ Real.sin (τ / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    calc Real.sin (φ / 2) ≤ 1 * Real.sin (τ / 2) := by linarith
      _ ≤ (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (τ / π) ^ (K⁻¹ - 1) * Real.sin (τ / 2) :=
          mul_le_mul_of_nonneg_right hfac_ge_one (by rw [hsin_τ]; positivity)
  · -- Case 2: `v > u`, so `cos (φ/4) ≤ cos (τ/4)` and `sin (φ/2) / sin (τ/2) ≤ v / u`.
    have hcos_le : Real.cos (φ / 4) ≤ Real.cos (τ / 4) := by
      have hsq : Real.cos (φ / 4) ^ 2 ≤ Real.cos (τ / 4) ^ 2 := by
        have hc1 := Real.sin_sq_add_cos_sq (φ / 4)
        have hc2 := Real.sin_sq_add_cos_sq (τ / 4)
        nlinarith [sq_lt_sq₀ hu0.le hv0.le |>.mpr huv]
      nlinarith
    have hu_lb : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (τ / π) ≤ u :=
      sin_quarter_ge_inv_sqrt_two_mul_div_pi hτ0.le hτ1
    have hu_pow : u ^ (K⁻¹ - 1) ≤
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (τ / π)) ^ (K⁻¹ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hu_lb (by linarith)
    have hvu_bound : v / u ≤ (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (τ / π) ^ (K⁻¹ - 1) := by
      calc v / u ≤ 4 ^ (1 - K⁻¹) * u ^ K⁻¹ / u := div_le_div_of_nonneg_right hsin hu0.le
        _ = 4 ^ (1 - K⁻¹) * (u ^ K⁻¹ / u ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 ^ (1 - K⁻¹) * u ^ (K⁻¹ - 1) := by rw [← Real.rpow_sub hu0]
        _ ≤ 4 ^ (1 - K⁻¹) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (τ / π)) ^ (K⁻¹ - 1) :=
            mul_le_mul_of_nonneg_left hu_pow (by positivity)
        _ = 4 ^ (1 - K⁻¹) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (K⁻¹ - 1) * (τ / π) ^ (K⁻¹ - 1) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        _ = (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (τ / π) ^ (K⁻¹ - 1) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
            congr 2; ring
    rw [hsin_φ, hsin_τ]
    calc 2 * v * Real.cos (φ / 4)
        ≤ 2 * v * Real.cos (τ / 4) := by
          have : 0 ≤ 2 * v := by positivity
          exact mul_le_mul_of_nonneg_left hcos_le this
      _ = (v / u) * (2 * u * Real.cos (τ / 4)) := by field_simp [hu0.ne']
      _ ≤ (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (τ / π) ^ (K⁻¹ - 1) * (2 * u * Real.cos (τ / 4)) :=
          mul_le_mul_of_nonneg_right hvu_bound (by positivity)

private lemma sin_half_ge_chord_bound {K τ φ' : ℝ} (hK : 1 ≤ K)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ π) (hφ0 : 0 < φ') (hφ1 : φ' ≤ π)
    (hsin : Real.sin (τ / 4) ≤ 4 ^ (1 - K⁻¹) * Real.sin (φ' / 4) ^ K⁻¹) :
    (2 : ℝ) ^ (5 * (1 - K) / 2) * (τ / π) ^ (K - 1) * Real.sin (τ / 2) ≤ Real.sin (φ' / 2) := by
  set u := Real.sin (τ / 4)
  set v := Real.sin (φ' / 4)
  have hu0 : 0 < u := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hv0 : 0 < v := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_u : 0 < Real.cos (τ / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_v : 0 < Real.cos (φ' / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_τ : Real.sin (τ / 2) = 2 * u * Real.cos (τ / 4) := by
    rw [show τ / 2 = 2 * (τ / 4) by ring, Real.sin_two_mul]
  have hsin_φ : Real.sin (φ' / 2) = 2 * v * Real.cos (φ' / 4) := by
    rw [show φ' / 2 = 2 * (φ' / 4) by ring, Real.sin_two_mul]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hfac_le_one : (2 : ℝ) ^ (5 * (1 - K) / 2) * (τ / π) ^ (K - 1) ≤ 1 := by
    have h1 : (2 : ℝ) ^ (5 * (1 - K) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    have h2 : (τ / π) ^ (K - 1) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hτ0.le Real.pi_pos.le) ((div_le_one Real.pi_pos).mpr hτ1)
        (by linarith)
    nlinarith [Real.rpow_nonneg (div_nonneg hτ0.le Real.pi_pos.le) (K - 1)]
  rcases le_or_gt u v with huv | hvu
  · have hτ_le_φ : τ / 4 ≤ φ' / 4 := by
      by_contra hlt
      push Not at hlt
      have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hlt
      linarith
    have hsin_le : Real.sin (τ / 2) ≤ Real.sin (φ' / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    calc (2 : ℝ) ^ (5 * (1 - K) / 2) * (τ / π) ^ (K - 1) * Real.sin (τ / 2)
        ≤ 1 * Real.sin (τ / 2) :=
          mul_le_mul_of_nonneg_right hfac_le_one (by rw [hsin_τ]; positivity)
      _ ≤ Real.sin (φ' / 2) := by linarith
  · have hcos_ge : Real.cos (τ / 4) ≤ Real.cos (φ' / 4) := by
      have hsq : Real.cos (τ / 4) ^ 2 ≤ Real.cos (φ' / 4) ^ 2 := by
        have hc1 := Real.sin_sq_add_cos_sq (φ' / 4)
        have hc2 := Real.sin_sq_add_cos_sq (τ / 4)
        nlinarith [sq_lt_sq₀ hv0.le hu0.le |>.mpr hvu]
      nlinarith
    have hpowK := Real.rpow_le_rpow hu0.le hsin hKpos.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_four,
      ← Real.rpow_mul hv0.le, inv_mul_cancel₀ hKpos.ne', Real.rpow_one] at hpowK
    have hv_ge : 4 ^ (1 - K) * u ^ K ≤ v := by
      have hexp : (1 - K⁻¹) * K = K - 1 := by field_simp [hKpos.ne']
      rw [hexp] at hpowK
      calc 4 ^ (1 - K) * u ^ K ≤ 4 ^ (1 - K) * (4 ^ (K - 1) * v) :=
            mul_le_mul_of_nonneg_left hpowK (by positivity)
        _ = (4 ^ (1 - K) * 4 ^ (K - 1)) * v := by ring
        _ = v := by rw [← Real.rpow_add four_pos]; simp
    have hu_lb : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (τ / π) ≤ u :=
      sin_quarter_ge_inv_sqrt_two_mul_div_pi hτ0.le hτ1
    have hu_pow : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (τ / π)) ^ (K - 1) ≤ u ^ (K - 1) :=
      Real.rpow_le_rpow (by positivity) hu_lb (by linarith)
    have hvu_lb : (2 : ℝ) ^ (5 * (1 - K) / 2) * (τ / π) ^ (K - 1) ≤ v / u := by
      calc (2 : ℝ) ^ (5 * (1 - K) / 2) * (τ / π) ^ (K - 1)
          = 4 ^ (1 - K) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (K - 1) * (τ / π) ^ (K - 1) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
            congr 2; ring
        _ = 4 ^ (1 - K) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (τ / π)) ^ (K - 1) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; ring
        _ ≤ 4 ^ (1 - K) * u ^ (K - 1) := mul_le_mul_of_nonneg_left hu_pow (by positivity)
        _ = 4 ^ (1 - K) * (u ^ K / u ^ (1 : ℝ)) := by rw [← Real.rpow_sub hu0]
        _ = (4 ^ (1 - K) * u ^ K) / u := by rw [Real.rpow_one]; ring
        _ ≤ v / u := div_le_div_of_nonneg_right hv_ge hu0.le
    rw [hsin_φ, hsin_τ]
    calc (2 : ℝ) ^ (5 * (1 - K) / 2) * (τ / π) ^ (K - 1) * (2 * u * Real.cos (τ / 4))
        ≤ (v / u) * (2 * u * Real.cos (τ / 4)) :=
          mul_le_mul_of_nonneg_right hvu_lb (by positivity)
      _ = 2 * v * Real.cos (τ / 4) := by field_simp [hu0.ne']
      _ ≤ 2 * v * Real.cos (φ' / 4) :=
          mul_le_mul_of_nonneg_left hcos_ge (by positivity)

/-- **Mori--Hersch--Pfluger boundary chord-ratio distortion theorem** for $C^1$ $K$-quasiconformal
self-diffeomorphisms of `Metric.ball 0 1` fixing `0`: for any `t₁, t₂ : ℝ` with
`0 < |t₂ - t₁| ≤ π`,
$$2^{5(1-K)/2} (|t_2 - t_1|/\pi)^{K-1} \|e^{i t_2} - e^{i t_1}\|
  \le \|F(e^{i t_2}) - F(e^{i t_1})\|
  \le 2^{5(1-K^{-1})/2} (|t_2 - t_1|/\pi)^{K^{-1}-1} \|e^{i t_2} - e^{i t_1}\|.$$ -/
theorem boundary_chord_distortion_of_isQuasiconformalDiffeoOn_unitBall {K : ℝ} {f F : ℂ → ℂ}
    (hf : IsQuasiconformalDiffeoOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_bij : Set.BijOn F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hF_sph : Set.BijOn F (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1))
    {t₁ t₂ : ℝ} (ht_pos : 0 < |t₂ - t₁|) (ht_le : |t₂ - t₁| ≤ π) :
    (2 : ℝ) ^ (5 * (1 - K) / 2) * (|t₂ - t₁| / π) ^ (K - 1) *
        ‖Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I)‖ ≤
      ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ ∧
    ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ ≤
      (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (|t₂ - t₁| / π) ^ (K⁻¹ - 1) *
        ‖Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I)‖ := by
  -- Reduce to `t₁ < t₂` by symmetry.
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · have hne : t₁ ≠ t₂ := fun h ↦ by simp [h] at ht_pos
    have hgt : t₂ < t₁ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hsym := this (by simpa [abs_sub_comm] using ht_pos)
      (by simpa [abs_sub_comm] using ht_le) hgt
    simpa only [abs_sub_comm, norm_sub_rev] using hsym
  set τ := t₂ - t₁
  have hτ0 : 0 < τ := sub_pos.mpr hlt
  have hτ_abs : |t₂ - t₁| = τ := abs_of_pos hτ0
  have hτ1 : τ ≤ π := hτ_abs ▸ ht_le
  have hdom_chord : ‖Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I)‖ =
      2 * Real.sin (τ / 2) := by
    rw [norm_exp_sub_exp_eq_two_mul_sin,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  rw [hτ_abs, hdom_chord]
  -- Upper bound directly from `sin_quarter_image_le_of_isQuasiconformalDiffeoOn`.
  obtain ⟨φ, hφ0, hφ1, hF_chord, hsin_ub⟩ :=
    sin_quarter_image_le_of_isQuasiconformalDiffeoOn hf hf0 hF_cont hF_eq hF_bij hF_sph hτ0 hτ1
  have hub : ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ ≤
      (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (τ / π) ^ (K⁻¹ - 1) * (2 * Real.sin (τ / 2)) := by
    rw [hF_chord]
    have h := sin_half_le_chord_bound hf.1 hτ0 hτ1 hφ0 hφ1 hsin_ub
    linarith
  -- Lower bound by applying `sin_quarter_image_le_of_isQuasiconformalDiffeoOn` to `f⁻¹`.
  set g := Function.invFunOn f (ball (0 : ℂ) 1)
  set G := Function.invFunOn F (closedBall (0 : ℂ) 1)
  have hg : IsQuasiconformalDiffeoOn K g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := hf.symm
  have hg0 : g 0 = 0 := by
    have hinv := hf.2.2.2.1.invOn_invFunOn
    simpa [g, hf0] using hinv.1 (by simp [mem_ball] : (0 : ℂ) ∈ ball (0 : ℂ) 1)
  have hG_bij : Set.BijOn G (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    have hinv := hF_bij.invOn_invFunOn
    refine ⟨fun w hw ↦ ?_, hinv.2.injOn, fun z hz ↦ ⟨F z, hF_bij.mapsTo hz, hinv.1 hz⟩⟩
    obtain ⟨z, hz, rfl⟩ := hF_bij.surjOn hw
    change Function.invFunOn F (closedBall (0 : ℂ) 1) (F z) ∈ _
    rwa [hinv.1 hz]
  have hG_cont : ContinuousOn G (closedBall (0 : ℂ) 1) := by
    have hcomp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
    let e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (fun z : closedBall (0 : ℂ) 1 ↦
          (⟨F z.val, hF_bij.mapsTo z.property⟩ : closedBall (0 : ℂ) 1))
          ⟨fun z₁ z₂ h ↦ Subtype.ext (hF_bij.injOn z₁.property z₂.property
              (congrArg Subtype.val h)),
            fun w ↦ let ⟨z, hz, hfz⟩ := hF_bij.surjOn w.property; ⟨⟨z, hz⟩, Subtype.ext hfz⟩⟩)
        (by exact (hF_cont.domRestrict.subtype_mk fun z ↦ hF_bij.mapsTo z.property))
    have hG_eq_e : ∀ w : closedBall (0 : ℂ) 1, G w.val = (e.symm w).val := fun w ↦ by
      have h1 : F (e.symm w).val = w.val := congrArg Subtype.val (e.apply_symm_apply w)
      exact hF_bij.injOn (hG_bij.mapsTo w.property) (e.symm w).property
          (by rw [hF_bij.invOn_invFunOn.2 w.property, h1])
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun w : closedBall (0 : ℂ) 1 ↦ (e.symm w).val) :=
      continuous_subtypeVal.comp e.symm.continuous
    exact hc.congr fun w ↦ (hG_eq_e w).symm
  have hG_eq : Set.EqOn G g (ball (0 : ℂ) 1) := fun w hw ↦ by
    have h1 : g w ∈ ball (0 : ℂ) 1 := hg.2.2.2.1.mapsTo hw
    have h2 : F (g w) = w := by rw [hF_eq h1]; exact hf.2.2.2.1.invOn_invFunOn.2 hw
    exact hF_bij.injOn (hG_bij.mapsTo (ball_subset_closedBall hw)) (ball_subset_closedBall h1)
      (by rw [hF_bij.invOn_invFunOn.2 (ball_subset_closedBall hw), h2])
  have hG_sph : Set.BijOn G (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
    refine ⟨fun w hw ↦ ?_, hG_bij.injOn.mono sphere_subset_closedBall, fun z hz ↦ ?_⟩
    · obtain ⟨z, hz, hfz⟩ := hF_sph.surjOn hw
      have hGz : G w = z := by
        rw [← hfz]; exact hF_bij.invOn_invFunOn.1 (sphere_subset_closedBall hz)
      rwa [hGz]
    · exact ⟨F z, hF_sph.mapsTo hz, hF_bij.invOn_invFunOn.1 (sphere_subset_closedBall hz)⟩
  -- Pick `s₁, s₂ : ℝ` with `F (exp (t₁ I)) = exp (s₁ I)`, `F (exp (t₂ I)) = exp (s₂ I)`,
  -- and `0 < s₂ - s₁ ≤ π`.
  have hw1_sph : F (Complex.exp ((t₁ : ℂ) * I)) ∈ sphere (0 : ℂ) 1 :=
    hF_sph.mapsTo (by simp [Complex.norm_exp_ofReal_mul_I])
  have hw2_sph : F (Complex.exp ((t₂ : ℂ) * I)) ∈ sphere (0 : ℂ) 1 :=
    hF_sph.mapsTo (by simp [Complex.norm_exp_ofReal_mul_I])
  set w₁ := F (Complex.exp ((t₁ : ℂ) * I))
  set w₂ := F (Complex.exp ((t₂ : ℂ) * I))
  have hw1_ne_w2 : w₁ ≠ w₂ := fun heq ↦ by
    have h1 : Complex.exp ((t₁ : ℂ) * I) = Complex.exp ((t₂ : ℂ) * I) :=
      hF_bij.injOn (by simp [mem_closedBall, Complex.norm_exp_ofReal_mul_I])
        (by simp [mem_closedBall, Complex.norm_exp_ofReal_mul_I]) heq
    rw [← sub_eq_zero] at h1
    have hnorm := congrArg norm h1
    rw [norm_sub_rev, hdom_chord, norm_zero] at hnorm
    have hsp : 0 < Real.sin (τ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith
  set φ' := min φ (2 * π - φ)
  have hφ'0 : 0 < φ' := lt_min hφ0 (by linarith)
  have hφ'1 : φ' ≤ π := by
    dsimp only [φ']
    rcases le_total φ π with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hsin_φ' : Real.sin (φ' / 2) = Real.sin (φ / 2) := by
    dsimp only [φ']
    rcases le_total φ (2 * π - φ) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, show (2 * π - φ) / 2 = π - φ / 2 by ring, Real.sin_pi_sub]
  -- Parametrize `w₁, w₂` as `exp (s₁ I), exp (s₂ I)` with `s₂ - s₁ = φ' ∈ (0, π]`.
  have hex_s : ∃ s₁ s₂ : ℝ, s₂ - s₁ = φ' ∧
      ({Complex.exp ((s₁ : ℂ) * I), Complex.exp ((s₂ : ℂ) * I)} : Set ℂ) = {w₁, w₂} := by
    set u₁ := w₁.arg
    set u₂ := w₂.arg
    have hw1_e : Complex.exp ((u₁ : ℂ) * I) = w₁ := by
      have h := Complex.norm_mul_exp_arg_mul_I w₁
      rw [show ‖w₁‖ = 1 by simpa [mem_sphere] using hw1_sph, ofReal_one, one_mul] at h
      exact h
    have hw2_e : Complex.exp ((u₂ : ℂ) * I) = w₂ := by
      have h := Complex.norm_mul_exp_arg_mul_I w₂
      rw [show ‖w₂‖ = 1 by simpa [mem_sphere] using hw2_sph, ofReal_one, one_mul] at h
      exact h
    set δ := (w₂ / w₁).arg
    have hdiv_norm : ‖w₂ / w₁‖ = 1 := by
      rw [norm_div, show ‖w₁‖ = 1 by simpa [mem_sphere] using hw1_sph,
        show ‖w₂‖ = 1 by simpa [mem_sphere] using hw2_sph, div_one]
    have hdiv_e : Complex.exp ((δ : ℂ) * I) = w₂ / w₁ := by
      have h := Complex.norm_mul_exp_arg_mul_I (w₂ / w₁)
      rw [hdiv_norm, ofReal_one, one_mul] at h; exact h
    have hw2_from_δ : Complex.exp (((u₁ + δ : ℝ) : ℂ) * I) = w₂ := by
      rw [ofReal_add, add_mul, Complex.exp_add, hw1_e, hdiv_e]
      have hw1_ne : w₁ ≠ 0 := by
        intro h0; have : ‖w₁‖ = 1 := by simpa [mem_sphere] using hw1_sph
        rw [h0, norm_zero] at this; norm_num at this
      exact mul_div_cancel₀ w₂ hw1_ne
    have hsin_δ : |Real.sin (δ / 2)| = Real.sin (φ' / 2) := by
      have h1 : ‖w₂ - w₁‖ = 2 * |Real.sin (δ / 2)| := by
        rw [← hw2_from_δ, ← hw1_e, norm_exp_sub_exp_eq_two_mul_sin]
        simp
      have h2 : ‖w₂ - w₁‖ = 2 * Real.sin (φ' / 2) := by rw [hF_chord, hsin_φ']
      linarith
    have hδ_abs : |δ| = φ' := by
      have hδ_le : |δ| ≤ π := Complex.abs_arg_le_pi _
      have h1 : Real.sin (|δ| / 2) = Real.sin (φ' / 2) := by
        rw [← hsin_δ]
        rcases le_total 0 δ with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith) (by linarith [abs_le.mp hδ_le]))]
        · rw [abs_of_nonpos h, show δ / 2 = -((-δ) / 2) by ring, Real.sin_neg, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
              (by linarith [abs_le.mp hδ_le]))]
      have hinj := Real.strictMonoOn_sin.injOn
        (⟨by linarith [abs_nonneg δ], by linarith [hδ_le]⟩ : |δ| / 2 ∈ Icc (-(π / 2)) (π / 2))
        (⟨by linarith [hφ'0], by linarith [hφ'1]⟩ : φ' / 2 ∈ Icc (-(π / 2)) (π / 2)) h1
      linarith
    rcases le_total 0 δ with hδ0 | hδ0
    · refine ⟨u₁, u₁ + δ, by rw [← hδ_abs, abs_of_nonneg hδ0]; ring, ?_⟩
      rw [hw1_e, hw2_from_δ]
    · refine ⟨u₁ + δ, u₁, by rw [← hδ_abs, abs_of_nonpos hδ0]; ring, ?_⟩
      rw [hw1_e, hw2_from_δ, pair_comm]
  obtain ⟨s₁, s₂, hs_diff, hs_pair⟩ := hex_s
  obtain ⟨τ', hτ'0, hτ'1, hG_chord, hsin_inv⟩ :=
    sin_quarter_image_le_of_isQuasiconformalDiffeoOn hg hg0 hG_cont hG_eq hG_bij hG_sph
      (hs_diff.symm ▸ hφ'0) (hs_diff.symm ▸ hφ'1)
  rw [hs_diff] at hsin_inv
  have hG_chord_eq : ‖G (Complex.exp ((s₂ : ℂ) * I)) - G (Complex.exp ((s₁ : ℂ) * I))‖ =
      2 * Real.sin (τ / 2) := by
    have he1 : G w₁ = Complex.exp ((t₁ : ℂ) * I) :=
      hF_bij.invOn_invFunOn.1 (by simp [mem_closedBall, Complex.norm_exp_ofReal_mul_I])
    have he2 : G w₂ = Complex.exp ((t₂ : ℂ) * I) :=
      hF_bij.invOn_invFunOn.1 (by simp [mem_closedBall, Complex.norm_exp_ofReal_mul_I])
    have hmem1 : Complex.exp ((s₁ : ℂ) * I) ∈ ({w₁, w₂} : Set ℂ) := by
      rw [← hs_pair]; exact mem_insert _ _
    have hmem2 : Complex.exp ((s₂ : ℂ) * I) ∈ ({w₁, w₂} : Set ℂ) := by
      rw [← hs_pair]; exact mem_insert_of_mem _ (mem_singleton _)
    have hs_ne : Complex.exp ((s₁ : ℂ) * I) ≠ Complex.exp ((s₂ : ℂ) * I) := by
      intro h0
      have h1 : ‖Complex.exp ((s₂ : ℂ) * I) - Complex.exp ((s₁ : ℂ) * I)‖ = 0 := by
        rw [h0, sub_self, norm_zero]
      rw [norm_exp_sub_exp_eq_two_mul_sin, hs_diff,
        abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))] at h1
      linarith [Real.sin_pos_of_pos_of_lt_pi (x := φ' / 2) (by linarith) (by linarith)]
    rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hs_ne
    · rw [h1, h2, he1, he2, hdom_chord]
    · rw [h1, h2, he1, he2, norm_sub_rev, hdom_chord]
    · exact absurd (h1.trans h2.symm) hs_ne
  have hsin_τ'_eq : Real.sin (τ' / 2) = Real.sin (τ / 2) := by linarith
  have hsin_τ_le_τ' : Real.sin (τ / 4) ≤ Real.sin (τ' / 4) := by
    have hcase : τ' = τ ∨ τ' = 2 * π - τ := by
      rcases le_total τ' π with h | h
      · left
        have hinj := Real.strictMonoOn_sin.injOn
          (⟨by linarith, by linarith⟩ : τ' / 2 ∈ Icc (-(π / 2)) (π / 2))
          (⟨by linarith, by linarith⟩ : τ / 2 ∈ Icc (-(π / 2)) (π / 2)) hsin_τ'_eq
        linarith
      · right
        have hsin2 : Real.sin ((2 * π - τ') / 2) = Real.sin (τ / 2) := by
          rw [show (2 * π - τ') / 2 = π - τ' / 2 by ring, Real.sin_pi_sub, hsin_τ'_eq]
        have hinj := Real.strictMonoOn_sin.injOn
          (⟨by linarith, by linarith⟩ : (2 * π - τ') / 2 ∈ Icc (-(π / 2)) (π / 2))
          (⟨by linarith, by linarith⟩ : τ / 2 ∈ Icc (-(π / 2)) (π / 2)) hsin2
        linarith
    rcases hcase with rfl | rfl
    · exact le_rfl
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hlb : (2 : ℝ) ^ (5 * (1 - K) / 2) * (τ / π) ^ (K - 1) * (2 * Real.sin (τ / 2)) ≤
      ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ := by
    rw [hF_chord, ← hsin_φ']
    have h := sin_half_ge_chord_bound hf.1 hτ0 hτ1 hφ'0 hφ'1 (hsin_τ_le_τ'.trans hsin_inv)
    linarith
  exact ⟨hlb, hub⟩

/-- **Mori--Hersch--Pfluger boundary chord-ratio distortion theorem** specialized to
$K$-quasiconformal harmonic self-mappings of `Metric.ball 0 1` fixing `0`. -/
theorem boundary_chord_distortion_of_isQuasiconformalHarmonicOn_unitBall {K : ℝ} {f F : ℂ → ℂ}
    (hf : Complex.IsQuasiconformalHarmonicOn K f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_eq : Set.EqOn F f (ball (0 : ℂ) 1))
    (hF_bij : Set.BijOn F (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hF_sph : Set.BijOn F (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1))
    {t₁ t₂ : ℝ} (ht_pos : 0 < |t₂ - t₁|) (ht_le : |t₂ - t₁| ≤ π) :
    (2 : ℝ) ^ (5 * (1 - K) / 2) * (|t₂ - t₁| / π) ^ (K - 1) *
        ‖Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I)‖ ≤
      ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ ∧
    ‖F (Complex.exp ((t₂ : ℂ) * I)) - F (Complex.exp ((t₁ : ℂ) * I))‖ ≤
      (2 : ℝ) ^ (5 * (1 - K⁻¹) / 2) * (|t₂ - t₁| / π) ^ (K⁻¹ - 1) *
        ‖Complex.exp ((t₂ : ℂ) * I) - Complex.exp ((t₁ : ℂ) * I)‖ :=
  boundary_chord_distortion_of_isQuasiconformalDiffeoOn_unitBall
    (isQuasiconformalDiffeoOn_of_harmonic isOpen_ball isOpen_ball hf) hf0 hF_cont hF_eq hF_bij
    hF_sph ht_pos ht_le

end PaperLib

end

