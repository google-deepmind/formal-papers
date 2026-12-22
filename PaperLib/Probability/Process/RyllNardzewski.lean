/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.ZeroOne

/-!
# Ryll–Nardzewski Theorem on Natural Boundaries of Random Power Series

This module proves the classical theorem of Ryll–Nardzewski (1953) characterizing independent
complex random power series with convergence radius `1` that fail to have the unit circle as a
natural boundary almost surely: following Kahane's proof via Kolmogorov's zero–one law,
coordinate-swap invariance on sequence space, and rotation gluing, there exists a deterministic
centering power series `g : ℂ⟦X⟧` such that `(PowerSeries.mk (fun j ↦ a j ω) - g).radius > 1`
almost surely.

## Main declarations

* `ProbabilityTheory.ryllNardzewski_naturalBoundary`: unconditional proof under standard Lean
  axioms of the Ryll–Nardzewski dichotomy for independent measurable coefficient sequences on any
  probability space `(Ω, μ)`.

## References

* Stamatis Dostoglou, Petros Valettas, *On the clustering of Pad\'e zeros and poles of random
  power series*, arXiv:2401.11532 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal PowerSeries

namespace ProbabilityTheory

section CircleGeometry

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have hnn : 0 ≤ (Complex.exp ((θ : ℂ) * Complex.I) - 1).re ^ 2 +
        (Complex.exp ((θ : ℂ) * Complex.I) - 1).im ^ 2 := by positivity
    rw [Real.sq_sqrt hnn]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    have hpyth := Real.sin_sq_add_cos_sq θ
    linarith
  have habs_le : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |2 * Real.sin (θ / 2)| := by
    have hle : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |2 * Real.sin (θ / 2)| ^ 2 := by
      rw [hsq, sq_abs]
    nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1),
      abs_nonneg (2 * Real.sin (θ / 2))]
  calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
      ≤ |2 * Real.sin (θ / 2)| := habs_le
    _ = 2 * |Real.sin (θ / 2)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |θ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have heq : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    push_cast
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; ring
  rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_exp_ofReal_mul_I_sub_one_le (a - b)

private lemma exists_rat_exp_dist_lt {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, ‖Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) - z₀‖ < ε := by
  set θ : ℝ := Complex.arg z₀
  have hpi : 0 < 2 * Real.pi := by positivity
  have hδ : 0 < ε / (2 * Real.pi) := div_pos hε hpi
  obtain ⟨q, hq1, hq2⟩ :=
    exists_rat_btwn (sub_lt_self (θ / (2 * Real.pi)) hδ |>.trans
      (lt_add_of_pos_right (θ / (2 * Real.pi)) hδ))
  have hz_eq : z₀ = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I z₀
    rw [hz₀, Complex.ofReal_one, one_mul] at h
    exact h.symm
  have hlow : θ - ε < 2 * Real.pi * (q : ℝ) := by
    have hm := mul_lt_mul_of_pos_left hq1 hpi
    have hlhs : 2 * Real.pi * (θ / (2 * Real.pi) - ε / (2 * Real.pi)) = θ - ε := by
      field_simp [hpi.ne']
    linarith
  have hhigh : 2 * Real.pi * (q : ℝ) < θ + ε := by
    have hm := mul_lt_mul_of_pos_left hq2 hpi
    have hrhs : 2 * Real.pi * (θ / (2 * Real.pi) + ε / (2 * Real.pi)) = θ + ε := by
      field_simp [hpi.ne']
    linarith
  have habs_q : |2 * Real.pi * (q : ℝ) - θ| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨q, ?_⟩
  rw [hz_eq]
  have harg : (2 * Real.pi * Complex.I * (q : ℂ)) =
      (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg]
  exact (norm_exp_ofReal_mul_I_sub_le (2 * Real.pi * (q : ℝ)) θ).trans_lt habs_q

private lemma exists_pow_exp_dist_lt {Q : ℕ} (hQ : 0 < Q) {ζ₀ z : ℂ}
    (hζ₀ : ‖ζ₀‖ = 1) (hz : ‖z‖ = 1) :
    ∃ l : Fin Q,
      ‖z - Complex.exp (2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / (Q : ℂ)) * ζ₀‖ <
        2 * Real.pi / (Q : ℝ) := by
  set u : ℂ := z / ζ₀
  have hu : ‖u‖ = 1 := by simp [u, hz, hζ₀]
  set θ : ℝ := Complex.arg u
  set θ' : ℝ := if 0 ≤ θ then θ else θ + 2 * Real.pi
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg u
  have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi u
  have hθ'_nn : 0 ≤ θ' := by
    dsimp [θ']; split_ifs with h
    · exact h
    · linarith
  have hθ'_lt : θ' < 2 * Real.pi := by
    dsimp [θ']; split_ifs with h
    · linarith [Real.pi_pos]
    · linarith
  have hexp_u : Complex.exp ((θ' : ℂ) * Complex.I) = u := by
    have h0 : Complex.exp ((θ : ℂ) * Complex.I) = u := by
      have h := Complex.norm_mul_exp_arg_mul_I u
      rw [hu, Complex.ofReal_one, one_mul] at h
      exact h
    dsimp [θ']; split_ifs with h
    · exact h0
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show (2 : ℂ) * Real.pi * Complex.I = (2 * Real.pi * Complex.I) by ring,
        Complex.exp_two_pi_mul_I, mul_one]
      exact h0
  have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have h2pi : 0 < 2 * Real.pi := by positivity
  set t : ℝ := (Q : ℝ) * θ' / (2 * Real.pi)
  have ht_nn : 0 ≤ t := by positivity
  have ht_lt : t < (Q : ℝ) := by
    rw [div_lt_iff₀ h2pi]
    exact mul_lt_mul_of_pos_left hθ'_lt hQR
  set k : ℕ := Nat.floor t
  have hk_lt : k < Q := (Nat.floor_lt ht_nn).mpr ht_lt
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht_nn
  have hlt_k1 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  have habs : |θ' - 2 * Real.pi * (k : ℝ) / (Q : ℝ)| < 2 * Real.pi / (Q : ℝ) := by
    have h1 : 2 * Real.pi * (k : ℝ) / (Q : ℝ) ≤ θ' := by
      rw [div_le_iff₀ hQR]
      have := (le_div_iff₀ h2pi).mp hk_le
      linarith
    have h2 : θ' < 2 * Real.pi * ((k : ℝ) + 1) / (Q : ℝ) := by
      rw [lt_div_iff₀ hQR]
      have := (div_lt_iff₀ h2pi).mp hlt_k1
      linarith
    rw [abs_lt]
    constructor <;> linarith [show 2 * Real.pi * ((k : ℝ) + 1) / (Q : ℝ) =
      2 * Real.pi * (k : ℝ) / (Q : ℝ) + 2 * Real.pi / (Q : ℝ) by ring]
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  have hζ₀_ne : ζ₀ ≠ 0 := by intro h; simp [h] at hζ₀
  have hfactor : z - Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (Q : ℂ)) * ζ₀ =
      (u - Complex.exp (((2 * Real.pi * (k : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I)) * ζ₀ := by
    rw [sub_mul, div_mul_cancel₀ _ hζ₀_ne]
    congr 3; push_cast; ring
  rw [hfactor, norm_mul, hζ₀, mul_one, ← hexp_u]
  exact (norm_exp_ofReal_mul_I_sub_le θ' (2 * Real.pi * (k : ℝ) / (Q : ℝ))).trans_lt habs

end CircleGeometry

section TaylorSeriesAndTailEvents

private noncomputable def taylorCoeff (x : ℕ → ℂ) (w : ℂ) (n : ℕ) : ℂ :=
  ∑' l : ℕ, ((n + l).choose l : ℂ) * x (n + l) * w ^ l

private lemma summable_taylorCoeff {x : ℕ → ℂ} (hx : (PowerSeries.mk x).HasConvergenceRadius 1)
    {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) :
    Summable fun l : ℕ ↦ ((n + l).choose l : ℂ) * x (n + l) * w ^ l := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ x
  have hp_rad : p.radius = 1 := by
    have heq := PowerSeries.radius_eq_radius_ofScalars ℂ (PowerSeries.mk x)
    have hcoeff : (fun m ↦ PowerSeries.coeff m (PowerSeries.mk x)) = x := funext fun m ↦ by simp
    rw [hcoeff] at heq
    rw [← heq, hx.radius_eq, ENNReal.ofReal_one]
  have hwr : (‖w‖₊ : ℝ≥0∞) < p.radius := by
    rw [hp_rad]
    simpa [ENNReal.coe_lt_one_iff, ← coe_nnNorm] using hw
  have haux := (NNReal.summable_sigma.1 (p.changeOriginSeries_summable_aux₂ hwr n)).2
  have hpnorm : ∀ k, ‖p k‖₊ = ‖x k‖₊ := fun k ↦ by
    rw [← NNReal.coe_inj, coe_nnNorm, coe_nnNorm, FormalMultilinearSeries.ofScalars_norm]
  have haux' : Summable fun l : ℕ ↦
      ∑' (_ : { s : Finset (Fin (n + l)) // s.card = l }), ‖x (n + l)‖₊ * ‖w‖₊ ^ l := by
    refine haux.congr fun l ↦ tsum_congr fun _ ↦ ?_
    dsimp only
    exact congrArg (· * ‖w‖₊ ^ l) (hpnorm (n + l))
  have hnn : Summable fun l : ℕ ↦ ‖((n + l).choose l : ℂ) * x (n + l) * w ^ l‖₊ := by
    refine haux'.congr fun l ↦ ?_
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun s : Finset (Fin (n + l)) ↦ s.card = l) =
        (Finset.univ : Finset (Fin (n + l))).powersetCard l := by
      ext s; simp
    have hcard : Fintype.card { s : Finset (Fin (n + l)) // s.card = l } = (n + l).choose l := by
      rw [Fintype.card_subtype, hfilt, Finset.card_powersetCard, Finset.card_fin]
    have hnn_nat : ‖((n + l).choose l : ℂ)‖₊ = ((n + l).choose l : ℝ≥0) := by
      ext; simp
    rw [hcard]
    simp only [nnNorm_mul, nnNorm_pow, hnn_nat]
    ring
  exact Summable.of_nnNorm hnn

private lemma changeOrigin_ofScalars_apply_one {x : ℕ → ℂ}
    (hx : (PowerSeries.mk x).HasConvergenceRadius 1) {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) :
    (FormalMultilinearSeries.ofScalars ℂ x).changeOrigin w n (fun _ ↦ 1) =
      taylorCoeff x w n := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ x
  have hp_rad : p.radius = 1 := by
    have heq := PowerSeries.radius_eq_radius_ofScalars ℂ (PowerSeries.mk x)
    have hcoeff : (fun m ↦ PowerSeries.coeff m (PowerSeries.mk x)) = x := funext fun m ↦ by simp
    rw [hcoeff] at heq
    rw [← heq, hx.radius_eq, ENNReal.ofReal_one]
  have hwr : (‖w‖₊ : ℝ≥0∞) < (p.changeOriginSeries n).radius := by
    refine lt_of_lt_of_le ?_ (p.le_changeOriginSeries_radius n)
    rw [hp_rad]
    simpa [ENNReal.coe_lt_one_iff, ← coe_nnNorm] using hw
  have hsum : Summable fun l : ℕ ↦ p.changeOriginSeries n l (fun _ ↦ w) :=
    (p.changeOriginSeries n).summable (by simpa [eNorm_eq_nnNorm] using hwr)
  let ev : (ℂ [×n]→L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousMultilinearMap.apply ℂ (fun _ : Fin n ↦ ℂ) ℂ (fun _ ↦ 1)
  change ev ((p.changeOriginSeries n).sum w) = taylorCoeff x w n
  rw [FormalMultilinearSeries.sum, ev.map_tsum hsum]
  refine tsum_congr fun l ↦ ?_
  change (p.changeOriginSeries n l fun _ ↦ w) (fun _ ↦ 1) =
    ((n + l).choose l : ℂ) * x (n + l) * w ^ l
  simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply]
  have hterm : ∀ s : { s : Finset (Fin (n + l)) // s.card = l },
      (p.changeOriginSeriesTerm n l s.val s.property (fun _ ↦ w)) (fun _ ↦ 1) =
        x (n + l) * w ^ l := fun ⟨s, hs⟩ ↦ by
    rw [FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn]
    have hpw : (∏ i : Fin (n + l), s.piecewise (fun _ ↦ w) (fun _ ↦ (1 : ℂ)) i) =
        ∏ i : Fin (n + l), if i ∈ s then w else 1 :=
      Finset.prod_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    have hfilt : (Finset.univ.filter (· ∈ s)).card = l := by
      simpa [Finset.filter_mem_eq_inter] using hs
    have hprod : (∏ i : Fin (n + l), if i ∈ s then w else (1 : ℂ)) = w ^ l := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfilt]
    rw [hpw, hprod]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hfilt : (Finset.univ.filter fun s : Finset (Fin (n + l)) ↦ s.card = l) =
      (Finset.univ : Finset (Fin (n + l))).powersetCard l := by
    ext s; simp
  have hcard : Fintype.card { s : Finset (Fin (n + l)) // s.card = l } = (n + l).choose l := by
    rw [Fintype.card_subtype, hfilt, Finset.card_powersetCard, Finset.card_fin]
  rw [hcard]
  ring

private lemma norm_multilinear_eq_norm_apply_one {n : ℕ} (q : ℂ [×n]→L[ℂ] ℂ) :
    ‖q‖ = ‖q fun _ ↦ 1‖ := by
  conv_lhs => rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self q]
  exact ContinuousMultilinearMap.norm_mkPiRing (q fun _ ↦ 1)

private noncomputable def tailRho (k : ℕ) : ℝ := 1 / (k + 4 : ℝ)

private noncomputable def tailSRad (k : ℕ) : ℝ := tailRho k / 2

private noncomputable def tailROne (k : ℕ) : ℝ := 3 / 4 * tailRho k

private noncomputable def tailCenter (q : ℚ) (k : ℕ) : ℂ :=
  ((1 - tailSRad k : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))

private def tailEvent (q : ℚ) (k : ℕ) : Set (ℕ → ℂ) :=
  {x : ℕ → ℂ | (PowerSeries.mk x).HasConvergenceRadius 1 ∧
    ∃ N : ℕ, ∀ n ≥ N, ‖taylorCoeff x (tailCenter q k) n‖ * (tailROne k) ^ n ≤ 1}

private lemma tailRho_pos (k : ℕ) : 0 < tailRho k := by
  dsimp [tailRho]; positivity

private lemma tailRho_le_fourth (k : ℕ) : tailRho k ≤ 1 / 4 := by
  dsimp [tailRho]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma tailSRad_pos (k : ℕ) : 0 < tailSRad k := by
  dsimp [tailSRad]; linarith [tailRho_pos k]

private lemma tailROne_pos (k : ℕ) : 0 < tailROne k := by
  dsimp [tailROne]; linarith [tailRho_pos k]

private lemma tailSRad_lt_tailROne (k : ℕ) : tailSRad k < tailROne k := by
  dsimp [tailSRad, tailROne]; linarith [tailRho_pos k]

private lemma tailROne_lt_tailRho (k : ℕ) : tailROne k < tailRho k := by
  dsimp [tailROne]; linarith [tailRho_pos k]

private lemma norm_tailCenter (q : ℚ) (k : ℕ) :
    ‖tailCenter q k‖ = 1 - tailSRad k := by
  dsimp [tailCenter]
  rw [norm_mul, Complex.norm_real]
  have harg : (2 * Real.pi * Complex.I * (q : ℂ)) =
      (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg]
  dsimp [tailSRad]; linarith [tailRho_le_fourth k]

private lemma norm_tailCenter_lt_one (q : ℚ) (k : ℕ) : ‖tailCenter q k‖ < 1 := by
  rw [norm_tailCenter]; linarith [tailSRad_pos k]

private lemma dist_zeta_tailCenter (q : ℚ) (k : ℕ) :
    dist (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) (tailCenter q k) = tailSRad k := by
  rw [dist_eq_norm]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))
  have hζ : ‖ζ‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I * (q : ℂ)) =
        (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [show ζ = Complex.exp (((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) * Complex.I) from
      congrArg Complex.exp harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hsub : ζ - tailCenter q k = ((tailSRad k : ℝ) : ℂ) * ζ := by
    calc ζ - tailCenter q k = ζ - ((1 - tailSRad k : ℝ) : ℂ) * ζ := rfl
      _ = ((tailSRad k : ℝ) : ℂ) * ζ := by push_cast; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (tailSRad_pos k).le, hζ, mul_one]

private lemma hasConvergenceRadius_one_iff_rat_bounds (x : ℕ → ℂ) :
    (PowerSeries.mk x).HasConvergenceRadius 1 ↔
      (∀ q : {q : ℚ // 0 < q ∧ q < 1}, ∀ k : ℕ, ∃ N : ℕ, ∀ j ≥ N,
        ‖x j‖ * (q.val : ℝ) ^ j ≤ 1 / (k + 1 : ℝ)) ∧
      (∀ q : {q : ℚ // 1 < q}, ∀ N : ℕ, ∃ j ≥ N,
        1 ≤ ‖x j‖ * (q.val : ℝ) ^ j) := by
  constructor
  · intro hf
    refine ⟨fun ⟨q, hq0, hq1⟩ k ↦ ?_, fun ⟨q, hq1⟩ N ↦ ?_⟩
    · have hq0R : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
      have hnorm_q : ‖((q : ℝ) : ℂ)‖ = (q : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hq0R.le]
      have hsum := hf.summable_of_norm_lt (z := ((q : ℝ) : ℂ)) (by rw [hnorm_q]; exact_mod_cast hq1)
      have htend : Tendsto (fun j ↦ ‖x j‖ * (q : ℝ) ^ j) atTop (𝓝 0) := by
        simpa [PowerSeries.coeff_mk, norm_mul, norm_pow, hnorm_q, abs_of_pos hq0R] using
          hsum.tendsto_atTop_zero.norm
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))))
      exact ⟨N, fun j hj ↦ (hN j hj).le⟩
    · obtain ⟨r, hr1, hrq⟩ := exists_rat_btwn hq1
      have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (zero_lt_one.trans hr1)
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (zero_lt_one.trans hq1)
      have hnorm_r : ‖((r : ℝ) : ℂ)‖ = (r : ℝ) := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hdiv : ¬ Summable fun j ↦ x j * ((r : ℝ) : ℂ) ^ j := by
        simpa [PowerSeries.coeff_mk] using
          hf.not_summable_of_lt_norm (z := ((r : ℝ) : ℂ)) (by rw [hnorm_r]; exact_mod_cast hr1)
      by_contra hnot; push Not at hnot
      refine hdiv (Summable.of_norm_bounded_eventually_nat (g := fun j ↦ ((r : ℝ) / (q : ℝ)) ^ j)
        (summable_geometric_of_lt_one (by positivity)
          ((div_lt_one hq0).mpr (by exact_mod_cast hrq))) ?_)
      filter_upwards [eventually_ge_atTop N] with j hj
      rw [norm_mul, norm_pow, hnorm_r, div_pow]
      calc ‖x j‖ * (r : ℝ) ^ j
          = (‖x j‖ * (q : ℝ) ^ j) * ((r : ℝ) ^ j / (q : ℝ) ^ j) := by field_simp [hq0.ne']
        _ ≤ 1 * ((r : ℝ) ^ j / (q : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right (hnot j hj).le (by positivity)
        _ = (r : ℝ) ^ j / (q : ℝ) ^ j := one_mul _
  · rintro ⟨h1, h2⟩
    rw [PowerSeries.hasConvergenceRadius_def]
    refine ⟨zero_lt_one, fun z hz ↦ ?_, fun z hz hsum ↦ ?_⟩
    · obtain ⟨q, hzq, hq1⟩ := exists_rat_btwn hz
      have hq_pos : 0 < q := by
        have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (norm_nonneg z) hzq; exact_mod_cast this
      obtain ⟨N, hN⟩ := h1 ⟨q, hq_pos, by exact_mod_cast hq1⟩ 0
      have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      refine Summable.of_norm_bounded_eventually_nat (g := fun j ↦ (‖z‖ / (q : ℝ)) ^ j)
        (summable_geometric_of_lt_one (by positivity) ((div_lt_one hq0).mpr hzq)) ?_
      filter_upwards [eventually_ge_atTop N] with j hj
      have hj1 : ‖x j‖ * (q : ℝ) ^ j ≤ 1 := by simpa using hN j hj
      rw [PowerSeries.coeff_mk, norm_mul, norm_pow, div_pow]
      calc ‖x j‖ * ‖z‖ ^ j
          = (‖x j‖ * (q : ℝ) ^ j) * (‖z‖ ^ j / (q : ℝ) ^ j) := by field_simp [hq0.ne']
        _ ≤ 1 * (‖z‖ ^ j / (q : ℝ) ^ j) := mul_le_mul_of_nonneg_right hj1 (by positivity)
        _ = ‖z‖ ^ j / (q : ℝ) ^ j := one_mul _
    · obtain ⟨q, h1q, hqz⟩ := exists_rat_btwn hz
      have htend : Tendsto (fun j ↦ ‖x j‖ * ‖z‖ ^ j) atTop (𝓝 0) := by
        simpa [PowerSeries.coeff_mk, norm_mul, norm_pow] using hsum.tendsto_atTop_zero.norm
      obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
      obtain ⟨j, hjN, hjge⟩ := h2 ⟨q, by exact_mod_cast h1q⟩ N
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (zero_lt_one.trans h1q).le
      have hj1 : ‖x j‖ * (q : ℝ) ^ j ≤ ‖x j‖ * ‖z‖ ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqz.le j) (norm_nonneg _)
      linarith [hN j hjN]

@[instance_reducible]
private noncomputable def coordSigma (j : ℕ) : MeasurableSpace (ℕ → ℂ) :=
  MeasurableSpace.comap (fun x : ℕ → ℂ ↦ x j) inferInstance

@[instance_reducible]
private noncomputable def tailSigma (M : ℕ) : MeasurableSpace (ℕ → ℂ) :=
  ⨆ j : ℕ, ⨆ (_ : M ≤ j), coordSigma j

private lemma measurable_coord_tailSigma {M j : ℕ} (hj : M ≤ j) :
    Measurable[tailSigma M] (fun x : ℕ → ℂ ↦ x j) := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)

private lemma measurableSet_tail_hasConvergenceRadius_one (M : ℕ) :
    MeasurableSet[tailSigma M] {x : ℕ → ℂ | (PowerSeries.mk x).HasConvergenceRadius 1} := by
  let _ : MeasurableSpace (ℕ → ℂ) := tailSigma M
  have heq : {x : ℕ → ℂ | (PowerSeries.mk x).HasConvergenceRadius 1} =
      (⋂ q : {q : ℚ // 0 < q ∧ q < 1}, ⋂ k : ℕ, ⋃ N : ℕ, ⋂ j : ℕ, ⋂ _ : max N M ≤ j,
        {x : ℕ → ℂ | ‖x j‖ * (q.val : ℝ) ^ j ≤ 1 / (k + 1 : ℝ)}) ∩
      (⋂ q : {q : ℚ // 1 < q}, ⋂ N : ℕ, ⋃ j : ℕ, ⋃ _ : max N M ≤ j,
        {x : ℕ → ℂ | 1 ≤ ‖x j‖ * (q.val : ℝ) ^ j}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      hasConvergenceRadius_one_iff_rat_bounds]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun q k ↦ ?_, fun q N ↦ ?_⟩
      · obtain ⟨N, hN⟩ := h1 q k
        exact ⟨N, fun j hj ↦ hN j (le_trans (le_max_left N M) hj)⟩
      · obtain ⟨j, hj, hge⟩ := h2 q (max N M)
        exact ⟨j, hj, hge⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun q k ↦ ?_, fun q N ↦ ?_⟩
      · obtain ⟨N, hN⟩ := h1 q k
        exact ⟨max N M, hN⟩
      · obtain ⟨j, hj, hge⟩ := h2 q N
        exact ⟨j, le_trans (le_max_left N M) hj, hge⟩
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun hj ↦ ?_
    have hjM : M ≤ j := le_trans (le_max_right _ M) hj
    exact measurableSet_le (((measurable_coord_tailSigma hjM).norm).mul_const _) measurable_const
  · refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun hj ↦ ?_
    have hjM : M ≤ j := le_trans (le_max_right _ M) hj
    exact measurableSet_le measurable_const (((measurable_coord_tailSigma hjM).norm).mul_const _)

private lemma measurableSet_limsup_tailEvent (q : ℚ) (k : ℕ) :
    MeasurableSet[limsup coordSigma atTop] (tailEvent q k) := by
  classical
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  change MeasurableSet[⨅ M : ℕ, tailSigma M] (tailEvent q k)
  rw [MeasurableSpace.measurableSet_iInf]
  intro M
  let _ : MeasurableSpace (ℕ → ℂ) := tailSigma M
  let R : Set (ℕ → ℂ) := {x : ℕ → ℂ | (PowerSeries.mk x).HasConvergenceRadius 1}
  have hR_meas : MeasurableSet R := measurableSet_tail_hasConvergenceRadius_one M
  have hw : ‖tailCenter q k‖ < 1 := norm_tailCenter_lt_one q k
  have htc_meas : ∀ n : ℕ, M ≤ n →
      Measurable (fun x : ℕ → ℂ ↦ if x ∈ R then taylorCoeff x (tailCenter q k) n else 0) := by
    intro n hn
    let S : ℕ → (ℕ → ℂ) → ℂ := fun K x ↦
      if x ∈ R then
        ∑ l ∈ Finset.range K,
          (((n + l).choose l : ℂ) * x (n + l) * (tailCenter q k) ^ l)
      else 0
    have hS_meas : ∀ K : ℕ, Measurable (S K) := fun K ↦ by
      refine Measurable.ite hR_meas ?_ measurable_const
      refine Finset.measurable_sum _ fun l _ ↦ ?_
      have hnl : M ≤ n + l := le_trans hn (Nat.le_add_right n l)
      exact (measurable_const.mul (measurable_coord_tailSigma hnl)).mul_const _
    have hlim : Tendsto S atTop
        (𝓝 fun x : ℕ → ℂ ↦ if x ∈ R then taylorCoeff x (tailCenter q k) n else 0) := by
      rw [tendsto_pi_nhds]
      intro x
      by_cases hx : x ∈ R
      · simp only [S, hx, ↓reduceIte]
        exact (summable_taylorCoeff hx hw n).hasSum.tendsto_sum_nat
      · simp only [S, hx, ↓reduceIte]
        exact tendsto_const_nhds
    exact measurable_of_tendsto_metrizable hS_meas hlim
  have heq : tailEvent q k =
      R ∩ ⋃ N : ℕ, ⋃ _ : M ≤ N, ⋂ n : ℕ, ⋂ _ : N ≤ n,
        {x : ℕ → ℂ | ‖if x ∈ R then taylorCoeff x (tailCenter q k) n else 0‖ *
          (tailROne k) ^ n ≤ 1} := by
    ext x
    simp only [tailEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, R]
    constructor
    · rintro ⟨hxR, N, hN⟩
      refine ⟨hxR, max N M, le_max_right N M, fun n hn ↦ ?_⟩
      simpa [hxR] using hN n (le_trans (le_max_left N M) hn)
    · rintro ⟨hxR, N, _, hN⟩
      refine ⟨hxR, N, fun n hn ↦ ?_⟩
      simpa [hxR] using hN n hn
  rw [heq]
  refine MeasurableSet.inter hR_meas ?_
  refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iUnion fun hMN ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hNn ↦ ?_
  exact measurableSet_le
    (((htc_meas n (le_trans hMN hNn)).norm).mul_const _) measurable_const

private lemma mem_tailEvent_of_hasAnalyticContinuationAt {x : ℕ → ℂ}
    (hx : (PowerSeries.mk x).HasConvergenceRadius 1) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    (hcont : (PowerSeries.mk x).HasAnalyticContinuationAt 1 z₀) :
    ∃ (q : ℚ) (k : ℕ), x ∈ tailEvent q k := by
  rw [PowerSeries.hasAnalyticContinuationAt_def] at hcont
  obtain ⟨U, G, hU_open, hz₀_U, hG_an, hG_eq⟩ := hcont
  obtain ⟨δ, hδ_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀_U
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by positivity)
  have h3ρ : 3 * tailRho k < δ := by
    have hk' : tailRho k < δ / 3 := by
      dsimp [tailRho]
      calc 1 / (k + 4 : ℝ) < 1 / (k + 1 : ℝ) := by gcongr; linarith
        _ < δ / 3 := hk
    linarith
  obtain ⟨q, hq_dist⟩ := exists_rat_exp_dist_lt hz₀ (tailRho_pos k)
  set w : ℂ := tailCenter q k
  have hclosed_sub : Metric.closedBall w (tailRho k) ⊆ U := by
    intro z hz
    apply hball_U
    rw [Metric.mem_ball, dist_eq_norm]
    have htri : ‖z - z₀‖ ≤ ‖z - w‖ + ‖w - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))‖ +
        ‖Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) - z₀‖ := by
      calc ‖z - z₀‖
          = ‖(z - w) + (w - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))) +
              (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) - z₀)‖ := by ring_nf
        _ ≤ ‖(z - w) + (w - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)))‖ +
              ‖Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) - z₀‖ := norm_add_le _ _
        _ ≤ ‖z - w‖ + ‖w - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))‖ +
              ‖Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)) - z₀‖ := by
              gcongr; exact norm_add_le _ _
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hζw : ‖w - Complex.exp (2 * Real.pi * Complex.I * (q : ℂ))‖ = tailSRad k := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact dist_zeta_tailCenter q k
    have hs_lt : tailSRad k < tailRho k := by dsimp [tailSRad]; linarith [tailRho_pos k]
    linarith
  have hG_diff : DifferentiableOn ℂ G (Metric.closedBall w (tailRho k)) :=
    (hG_an.differentiableOn).mono hclosed_sub
  let ρNN : ℝ≥0 := ⟨tailRho k, (tailRho_pos k).le⟩
  have hρNN_pos : 0 < ρNN := tailRho_pos k
  have hfps_G : HasFPowerSeriesOnBall G (cauchyPowerSeries G w ρNN) w (ρNN : ℝ≥0∞) :=
    hG_diff.hasFPowerSeriesOnBall hρNN_pos
  have hf_fps0 : HasFPowerSeriesOnBall (PowerSeries.mk x).evalSeries
      (FormalMultilinearSeries.ofScalars ℂ x) 0 1 := by
    have h := hx.hasFPowerSeriesOnBall
    have hcoeff : (fun m ↦ PowerSeries.coeff m (PowerSeries.mk x)) = x := funext fun m ↦ by simp
    simpa [hcoeff, ENNReal.ofReal_one] using h
  have hw_ball : (‖w‖₊ : ℝ≥0∞) < 1 := by
    simpa [ENNReal.coe_lt_one_iff, ← coe_nnNorm] using norm_tailCenter_lt_one q k
  have hf_fps_w := hf_fps0.changeOrigin hw_ball
  have hU_inter_open : IsOpen (U ∩ Metric.ball (0 : ℂ) 1) := hU_open.inter Metric.isOpen_ball
  have hw_U_inter : w ∈ U ∩ Metric.ball (0 : ℂ) 1 :=
    ⟨hclosed_sub (Metric.mem_closedBall_self (tailRho_pos k).le),
      mem_ball_zero_iff.mpr (norm_tailCenter_lt_one q k)⟩
  have hev : G =ᶠ[𝓝 w] (PowerSeries.mk x).evalSeries :=
    Filter.eventually_of_mem (hU_inter_open.mem_nhds hw_U_inter) fun z hz ↦ hG_eq z hz
  have hseries_eq : cauchyPowerSeries G w ρNN =
      (FormalMultilinearSeries.ofScalars ℂ x).changeOrigin w :=
    hfps_G.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      (by simpa [zero_add] using hf_fps_w.hasFPowerSeriesAt) hev
  have hrad_ge : (ρNN : ℝ≥0∞) ≤
      ((FormalMultilinearSeries.ofScalars ℂ x).changeOrigin w).radius := by
    rw [← hseries_eq]
    exact hfps_G.r_le
  let r₁NN : ℝ≥0 := ⟨tailROne k, (tailROne_pos k).le⟩
  have hr₁_lt_rad : (r₁NN : ℝ≥0∞) <
      ((FormalMultilinearSeries.ofScalars ℂ x).changeOrigin w).radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (tailROne_lt_tailRho k)) hrad_ge
  have htend := ((FormalMultilinearSeries.ofScalars ℂ x).changeOrigin w).isLittleO_one_of_lt_radius
    hr₁_lt_rad
  have hnorm_tend : Tendsto (fun n ↦
      ‖(FormalMultilinearSeries.ofScalars ℂ x).changeOrigin w n‖ * (r₁NN : ℝ) ^ n)
      atTop (𝓝 0) := by
    simpa only [div_one] using htend.tendsto_div_nhds_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm_tend.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨q, k, hx, N, fun n hn ↦ ?_⟩
  have hn_lt := hN n hn
  rw [norm_multilinear_eq_norm_apply_one,
    changeOrigin_ofScalars_apply_one hx (norm_tailCenter_lt_one q k) n] at hn_lt
  exact hn_lt.le

private lemma exists_analytic_of_mem_tailEvent {x : ℕ → ℂ} {q : ℚ} {k : ℕ}
    (hx : x ∈ tailEvent q k) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (tailCenter q k) (tailROne k)) ∧
      ∀ z ∈ Metric.ball (tailCenter q k) (tailROne k) ∩ Metric.ball (0 : ℂ) 1,
        G z = (PowerSeries.mk x).evalSeries z := by
  rcases hx with ⟨hxRad, N, hN⟩
  set w : ℂ := tailCenter q k
  let p : FormalMultilinearSeries ℂ ℂ ℂ := (FormalMultilinearSeries.ofScalars ℂ x).changeOrigin w
  let r₁NN : ℝ≥0 := ⟨tailROne k, (tailROne_pos k).le⟩
  have hw : ‖w‖ < 1 := norm_tailCenter_lt_one q k
  let C : ℝ := max 1 (Finset.sup (Finset.range N) fun n ↦ ‖taylorCoeff x w n‖₊ * r₁NN ^ n : ℝ≥0)
  have hbound : ∀ n : ℕ, ‖p n‖ * (r₁NN : ℝ) ^ n ≤ C := fun n ↦ by
    rw [norm_multilinear_eq_norm_apply_one, changeOrigin_ofScalars_apply_one hxRad hw n]
    by_cases hn : N ≤ n
    · exact (hN n hn).trans (le_max_left _ _)
    · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
      have hle : ‖taylorCoeff x w n‖₊ * r₁NN ^ n ≤
          Finset.sup (Finset.range N) (fun m ↦ ‖taylorCoeff x w m‖₊ * r₁NN ^ m) :=
        Finset.le_sup (f := fun m ↦ ‖taylorCoeff x w m‖₊ * r₁NN ^ m) hmem
      have hleR : ((‖taylorCoeff x w n‖₊ * r₁NN ^ n : ℝ≥0) : ℝ) ≤ C :=
        (NNReal.coe_le_coe.mpr hle).trans (le_max_right _ _)
      simpa [coe_nnNorm] using hleR
  have hrad : (r₁NN : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound C hbound
  have hp_pos : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr (tailROne_pos k)) hrad
  let G : ℂ → ℂ := fun z ↦ p.sum (z - w)
  have hfps_sum := p.hasFPowerSeriesOnBall hp_pos
  have hfps_G : HasFPowerSeriesOnBall G p w (r₁NN : ℝ≥0∞) :=
    { r_le := hrad
      r_pos := ENNReal.coe_pos.mpr (tailROne_pos k)
      hasSum := fun {y} hy ↦ by
        have hy' : y ∈ Metric.eball (0 : ℂ) p.radius :=
          Metric.eball_subset_eball hrad hy
        simpa [G, add_sub_cancel_left] using hfps_sum.hasSum hy' }
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball w (tailROne k)) := by
    have heq_ball : Metric.ball w (tailROne k) = Metric.eball w (r₁NN : ℝ≥0∞) := by
      ext z
      rw [Metric.mem_ball, Metric.mem_eball, edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (tailROne_pos k)).symm
    rw [heq_ball]
    exact hfps_G.analyticOnNhd
  have hS_an : AnalyticOnNhd ℂ (PowerSeries.mk x).evalSeries (Metric.ball (0 : ℂ) 1) :=
    hxRad.analyticOnNhd_ball
  have heq_small : ∀ z ∈ Metric.ball w (tailSRad k),
      G z = (PowerSeries.mk x).evalSeries z := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z - w‖₊ + ‖w‖₊ < (1 : ℝ≥0) := by
      have hw1 : ‖w‖ = 1 - tailSRad k := norm_tailCenter q k
      have hsum : ‖z - w‖ + ‖w‖ < 1 := by linarith
      exact_mod_cast hsum
    have hrad0 : ((‖w‖₊ + ‖z - w‖₊ : ℝ≥0∞)) <
        (FormalMultilinearSeries.ofScalars ℂ x).radius := by
      have heq := PowerSeries.radius_eq_radius_ofScalars ℂ (PowerSeries.mk x)
      have hcoeff : (fun m ↦ PowerSeries.coeff m (PowerSeries.mk x)) = x := funext fun m ↦ by simp
      rw [hcoeff] at heq
      rw [← heq, hxRad.radius_eq, ENNReal.ofReal_one]
      have hsum' : (‖w‖₊ + ‖z - w‖₊ : ℝ≥0) < 1 := by rw [add_comm]; exact hz_norm
      simpa [← ENNReal.coe_add, ENNReal.coe_lt_one_iff] using hsum'
    have hch := FormalMultilinearSeries.changeOrigin_eval
      (p := FormalMultilinearSeries.ofScalars ℂ x) hrad0
    have hsum_x : (FormalMultilinearSeries.ofScalars ℂ x).sum (w + (z - w)) =
        (PowerSeries.mk x).evalSeries z := by
      rw [add_sub_cancel]
      have hev := PowerSeries.evalSeries_eq_ofScalarsSum (PowerSeries.mk x) z
      simpa [PowerSeries.coeff_mk, FormalMultilinearSeries.ofScalarsSum] using hev.symm
    simpa [G, p] using hch.trans hsum_x
  have hconv : Convex ℝ (Metric.ball w (tailROne k) ∩ Metric.ball (0 : ℂ) 1) :=
    (convex_ball w (tailROne k)).inter (convex_ball (0 : ℂ) 1)
  have hw_in : w ∈ Metric.ball w (tailROne k) ∩ Metric.ball (0 : ℂ) 1 :=
    ⟨Metric.mem_ball_self (tailROne_pos k), mem_ball_zero_iff.mpr hw⟩
  have hsub_small : Metric.ball w (tailSRad k) ⊆
      Metric.ball w (tailROne k) ∩ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    refine ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.trans (tailSRad_lt_tailROne k)),
      mem_ball_zero_iff.mpr ?_⟩
    have hw_norm := norm_tailCenter q k
    calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ < tailSRad k + (1 - tailSRad k) := by linarith
      _ = 1 := by ring
  have hev_eq : G =ᶠ[𝓝 w] (PowerSeries.mk x).evalSeries :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds w (tailSRad_pos k)) heq_small
  refine ⟨G, hG_an, ?_⟩
  exact (hG_an.mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hS_an.mono Set.inter_subset_right) hconv.isPreconnected hw_in hev_eq

end TaylorSeriesAndTailEvents

section SwapAndRotationGluing

private noncomputable def swapCoords (S : Set ℕ) (p : (ℕ → ℂ) × (ℕ → ℂ)) :
    (ℕ → ℂ) × (ℕ → ℂ) := by
  classical
  exact (fun j ↦ if j ∈ S then p.1 j else p.2 j, fun j ↦ if j ∈ S then p.2 j else p.1 j)

private lemma measurable_swapCoords (S : Set ℕ) : Measurable (swapCoords S) := by
  classical
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]; exact (measurable_pi_apply j).comp measurable_fst
    · simp only [hj, ↓reduceIte]; exact (measurable_pi_apply j).comp measurable_snd
  · refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]; exact (measurable_pi_apply j).comp measurable_snd
    · simp only [hj, ↓reduceIte]; exact (measurable_pi_apply j).comp measurable_fst

private lemma measurePreserving_swapCoords {ν_j : ℕ → Measure ℂ}
    [∀ j, IsProbabilityMeasure (ν_j j)] (S : Set ℕ) :
    MeasurePreserving (swapCoords S)
      ((Measure.infinitePi ν_j).prod (Measure.infinitePi ν_j))
      ((Measure.infinitePi ν_j).prod (Measure.infinitePi ν_j)) := by
  classical
  let ν : Measure (ℕ → ℂ) := Measure.infinitePi ν_j
  let μ2 : Measure (Bool → ℕ → ℂ) := Measure.infinitePi fun _ : Bool ↦ ν
  let μp : Measure (Bool × ℕ → ℂ) := Measure.infinitePi fun p : Bool × ℕ ↦ ν_j p.2
  let e : (Bool → ℕ → ℂ) ≃ᵐ (ℕ → ℂ) × (ℕ → ℂ) :=
    { toFun := fun f ↦ (f false, f true)
      invFun := fun p b ↦ if b then p.2 else p.1
      left_inv := fun f ↦ by ext b j; cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      measurable_toFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
      measurable_invFun := measurable_pi_iff.mpr fun b ↦ by
        cases b
        · simpa using measurable_fst
        · simpa using measurable_snd }
  have he_map : μ2.map e = ν.prod ν := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply e.measurable (hA.prod hB)]
    have hpre : e ⁻¹' (A ×ˢ B) = Set.univ.pi fun b : Bool ↦ bif b then B else A := by
      ext f; simp [e, Set.mem_prod]
    have hm : MeasurableSet (Set.univ.pi fun b : Bool ↦ bif b then B else A) :=
      MeasurableSet.univ_pi fun b ↦ by cases b <;> assumption
    rw [hpre]
    dsimp [μ2]
    rw [Measure.infinitePi_eq_pi, Measure.pi_pi]
    simp [mul_comm]
  let cEquiv := MeasurableEquiv.curry Bool ℕ ℂ
  have hcurry : μp.map cEquiv = μ2 :=
    Measure.infinitePi_map_curry (μ := fun (_ : Bool) (j : ℕ) ↦ ν_j j)
  let τ : Equiv.Perm (Bool × ℕ) :=
    { toFun := fun p ↦ (if p.2 ∈ S then p.1 else !p.1, p.2)
      invFun := fun p ↦ (if p.2 ∈ S then p.1 else !p.1, p.2)
      left_inv := fun ⟨b, j⟩ ↦ by by_cases hj : j ∈ S <;> simp [hj]
      right_inv := fun ⟨b, j⟩ ↦ by by_cases hj : j ∈ S <;> simp [hj] }
  have hτ_map : μp.map (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) τ) = μp :=
    Measure.infinitePi_map_piCongrLeft (fun p : Bool × ℕ ↦ ν_j p.2) τ
  have hcomm : (swapCoords S ∘ ⇑e) ∘ ⇑cEquiv =
      (⇑e ∘ ⇑cEquiv) ∘ ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) τ) := by
    ext f j
    · simp only [Function.comp_apply, swapCoords, e, cEquiv, MeasurableEquiv.coe_curry,
        Function.curry_apply, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        MeasurableEquiv.coe_piCongrLeft]
      rw [Equiv.piCongrLeft_apply]
      by_cases hj : j ∈ S <;> simp [τ, hj]
    · simp only [Function.comp_apply, swapCoords, e, cEquiv, MeasurableEquiv.coe_curry,
        Function.curry_apply, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        MeasurableEquiv.coe_piCongrLeft]
      rw [Equiv.piCongrLeft_apply]
      by_cases hj : j ∈ S <;> simp [τ, hj]
  refine ⟨measurable_swapCoords S, ?_⟩
  rw [← he_map, ← hcurry]
  rw [Measure.map_map (measurable_swapCoords S) e.measurable,
    Measure.map_map ((measurable_swapCoords S).comp e.measurable) cEquiv.measurable,
    hcomm, ← Measure.map_map (e.measurable.comp cEquiv.measurable)
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) τ).measurable,
    hτ_map, Measure.map_map e.measurable cEquiv.measurable]

private lemma radius_gt_one_of_swap_tailEvents {x y : ℕ → ℂ} {q₀ : ℚ} {k₀ Q : ℕ}
    (hQ : 0 < Q) (hQ_pi : 2 * Real.pi / (Q : ℝ) < tailRho k₀ / 8)
    (hx : x ∈ tailEvent q₀ k₀) (hy : y ∈ tailEvent q₀ k₀)
    (hswap : ∀ m : Fin Q,
      (swapCoords {j : ℕ | j % Q = (m : ℕ)} (x, y)).1 ∈ tailEvent q₀ k₀) :
    (1 : ℝ≥0∞) < (PowerSeries.mk x - PowerSeries.mk y).radius := by
  classical
  obtain ⟨Gy, hGy_an, hGy_eq⟩ := exists_analytic_of_mem_tailEvent hy
  set w₀ : ℂ := tailCenter q₀ k₀
  set ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (q₀ : ℂ))
  set s₀ : ℝ := tailSRad k₀
  set r₁ : ℝ := tailROne k₀
  set δ₀ : ℝ := tailRho k₀ / 8
  have hδ₀_pos : 0 < δ₀ := div_pos (tailRho_pos k₀) (by norm_num)
  have hr₁_pos : 0 < r₁ := tailROne_pos k₀
  have hs₀_pos : 0 < s₀ := tailSRad_pos k₀
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I * (q₀ : ℂ)) =
        (((2 * Real.pi * (q₀ : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [show ζ₀ = Complex.exp (((2 * Real.pi * (q₀ : ℝ) : ℝ) : ℂ) * Complex.I) from
      congrArg Complex.exp harg]
    exact Complex.norm_exp_ofReal_mul_I _
  set ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  have hξ_norm : ‖ξ‖ = 1 := by
    have harg : (2 * Real.pi * Complex.I / (Q : ℂ)) =
        (((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [show ξ = Complex.exp (((2 * Real.pi / (Q : ℝ) : ℝ) : ℂ) * Complex.I) from
      congrArg Complex.exp harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hξ_pow_Q : ξ ^ Q = 1 := by
    have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    rw [← Complex.exp_natCast_mul]
    have harg : (Q : ℂ) * (2 * Real.pi * Complex.I / (Q : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hQ0]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hcov : ∀ z ∈ Metric.ball (0 : ℂ) (1 + δ₀),
      z ∈ Metric.ball (0 : ℂ) 1 ∨ ∃ l : Fin Q, z ∈ Metric.ball (ξ ^ (l : ℕ) * w₀) r₁ := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    by_cases hz1 : ‖z‖ < 1
    · exact Or.inl (mem_ball_zero_iff.mpr hz1)
    · right
      have hz_ge : 1 ≤ ‖z‖ := le_of_not_gt hz1
      have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_ge
      let u : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
          inv_mul_cancel₀ hz_pos.ne']
      obtain ⟨l, hl⟩ := exists_pow_exp_dist_lt hQ hζ₀_norm hu_norm
      have hξl : Complex.exp (2 * Real.pi * Complex.I * ((l : ℕ) : ℂ) / (Q : ℂ)) =
          ξ ^ (l : ℕ) := by
        rw [← Complex.exp_natCast_mul]
        congr 1; ring
      rw [hξl] at hl
      refine ⟨l, Metric.mem_ball.mpr ?_⟩
      rw [dist_eq_norm]
      have hdecomp : z - ξ ^ (l : ℕ) * w₀ =
          ((‖z‖ - (1 - s₀) : ℝ) : ℂ) * u +
            ((1 - s₀ : ℝ) : ℂ) * (u - ξ ^ (l : ℕ) * ζ₀) := by
        have hzu : ((‖z‖ : ℝ) : ℂ) * u = z := by
          dsimp [u]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hz_pos.ne',
            Complex.ofReal_one, one_mul]
        have hw₀ : w₀ = ((1 - s₀ : ℝ) : ℂ) * ζ₀ := rfl
        rw [hw₀]
        calc z - ξ ^ (l : ℕ) * (((1 - s₀ : ℝ) : ℂ) * ζ₀)
            = ((‖z‖ : ℝ) : ℂ) * u - ((1 - s₀ : ℝ) : ℂ) * (ξ ^ (l : ℕ) * ζ₀) := by
              rw [hzu]; ring
          _ = ((‖z‖ - (1 - s₀) : ℝ) : ℂ) * u +
                ((1 - s₀ : ℝ) : ℂ) * (u - ξ ^ (l : ℕ) * ζ₀) := by push_cast; ring
      have h1s_nn : 0 ≤ 1 - s₀ := by dsimp [s₀, tailSRad]; linarith [tailRho_le_fourth k₀]
      have h1s_le : 1 - s₀ ≤ 1 := by linarith
      have hu1 : ‖((‖z‖ - (1 - s₀) : ℝ) : ℂ) * u‖ = |‖z‖ - (1 - s₀)| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
      have hu2 : ‖((1 - s₀ : ℝ) : ℂ) * (u - ξ ^ (l : ℕ) * ζ₀)‖ =
          (1 - s₀) * ‖u - ξ ^ (l : ℕ) * ζ₀‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1s_nn]
      calc ‖z - ξ ^ (l : ℕ) * w₀‖
          ≤ ‖((‖z‖ - (1 - s₀) : ℝ) : ℂ) * u‖ +
              ‖((1 - s₀ : ℝ) : ℂ) * (u - ξ ^ (l : ℕ) * ζ₀)‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ = |‖z‖ - (1 - s₀)| + (1 - s₀) * ‖u - ξ ^ (l : ℕ) * ζ₀‖ := by rw [hu1, hu2]
        _ < (s₀ + δ₀) + 1 * (tailRho k₀ / 8) := by
            have hleft : |‖z‖ - (1 - s₀)| < s₀ + δ₀ := by
              rw [abs_of_nonneg (by linarith)]
              linarith
            have hright : (1 - s₀) * ‖u - ξ ^ (l : ℕ) * ζ₀‖ < 1 * (tailRho k₀ / 8) := by
              have hlt : ‖u - ξ ^ (l : ℕ) * ζ₀‖ < tailRho k₀ / 8 := hl.trans hQ_pi
              calc (1 - s₀) * ‖u - ξ ^ (l : ℕ) * ζ₀‖
                  ≤ 1 * ‖u - ξ ^ (l : ℕ) * ζ₀‖ :=
                    mul_le_mul_of_nonneg_right h1s_le (norm_nonneg _)
                _ < 1 * (tailRho k₀ / 8) := by linarith
            linarith
        _ = r₁ := by
            dsimp [s₀, δ₀, r₁, tailSRad, tailROne]
            ring
  have hxRad := hx.1
  have hyRad := hy.1
  have hpiece : ∀ m : Fin Q, ∃ H_m : ℂ → ℂ,
      AnalyticOnNhd ℂ H_m (Metric.ball (0 : ℂ) (1 + δ₀)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        H_m z =
          (PowerSeries.mk (fun j ↦ if j % Q = (m : ℕ) then x j - y j else 0)).evalSeries z := by
    intro m
    let u_m : ℕ → ℂ := (swapCoords {j : ℕ | j % Q = (m : ℕ)} (x, y)).1
    let f_m : ℂ⟦X⟧ := PowerSeries.mk fun j ↦ if j % Q = (m : ℕ) then x j - y j else 0
    have hum_mem := hswap m
    obtain ⟨Gu, hGu_an, hGu_eq⟩ := exists_analytic_of_mem_tailEvent hum_mem
    have humRad := hum_mem.1
    let G_m : ℂ → ℂ := fun z ↦ Gu z - Gy z
    have hGm_an : AnalyticOnNhd ℂ G_m (Metric.ball w₀ r₁) := hGu_an.sub hGy_an
    have hfm_eq_sub : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f_m.evalSeries z = (PowerSeries.mk u_m).evalSeries z - (PowerSeries.mk y).evalSeries z := by
      intro z hz
      have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hzu : Summable fun j ↦ PowerSeries.coeff j (PowerSeries.mk u_m) * z ^ j :=
        humRad.summable_of_norm_lt hz_norm
      have hzy : Summable fun j ↦ PowerSeries.coeff j (PowerSeries.mk y) * z ^ j :=
        hyRad.summable_of_norm_lt hz_norm
      rw [PowerSeries.evalSeries_def, PowerSeries.evalSeries_def, PowerSeries.evalSeries_def,
        ← hzu.tsum_sub hzy]
      refine tsum_congr fun j ↦ ?_
      simp only [f_m, u_m, swapCoords, PowerSeries.coeff_mk, Set.mem_ofPred_eq]
      by_cases hj : j % Q = (m : ℕ) <;> simp [hj, sub_mul]
    have hGm_eq : ∀ z ∈ Metric.ball w₀ r₁ ∩ Metric.ball (0 : ℂ) 1,
        G_m z = f_m.evalSeries z := fun z hz ↦ by
      rw [hfm_eq_sub z hz.2]
      exact congrArg₂ (· - ·) (hGu_eq z hz) (hGy_eq z hz)
    have hfm_rot : ∀ (l : Fin Q) (z : ℂ), z ∈ Metric.ball (0 : ℂ) 1 →
        f_m.evalSeries (ξ ^ (l : ℕ) * z) = ξ ^ ((l : ℕ) * (m : ℕ)) * f_m.evalSeries z := by
      intro l z hz
      have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hf_sum : Summable fun j ↦ PowerSeries.coeff j f_m * z ^ j := by
        have hzu := humRad.summable_of_norm_lt hz_norm
        have hzy := hyRad.summable_of_norm_lt hz_norm
        refine (hzu.sub hzy).congr fun j ↦ ?_
        simp only [f_m, swapCoords, PowerSeries.coeff_mk, Set.mem_ofPred_eq]
        by_cases hj : j % Q = (m : ℕ) <;> simp [hj, sub_mul]
      rw [PowerSeries.evalSeries_def, PowerSeries.evalSeries_def, ← hf_sum.tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      simp only [f_m, PowerSeries.coeff_mk]
      by_cases hj : j % Q = (m : ℕ)
      · simp only [hj, ↓reduceIte]
        have hj_decomp : j = Q * (j / Q) + (m : ℕ) := by
          have hdiv := Nat.div_add_mod j Q
          omega
        have hpow_eq : (ξ ^ (l : ℕ)) ^ j = ξ ^ ((l : ℕ) * (m : ℕ)) := by
          rw [hj_decomp, pow_add, ← pow_mul ξ (l : ℕ) (Q * (j / Q)),
            mul_left_comm (l : ℕ) Q (j / Q), pow_mul ξ Q ((l : ℕ) * (j / Q)),
            hξ_pow_Q, one_pow, one_mul, ← pow_mul]
        rw [mul_pow, hpow_eq]
        ring
      · simp [hj]
    have hfm_an : AnalyticOnNhd ℂ f_m.evalSeries (Metric.ball (0 : ℂ) 1) := by
      have heq_sub : Set.EqOn f_m.evalSeries
          (fun z ↦ (PowerSeries.mk u_m).evalSeries z - (PowerSeries.mk y).evalSeries z)
          (Metric.ball (0 : ℂ) 1) := fun z hz ↦ hfm_eq_sub z hz
      have hsub_an : AnalyticOnNhd ℂ
          (fun z ↦ (PowerSeries.mk u_m).evalSeries z - (PowerSeries.mk y).evalSeries z)
          (Metric.ball (0 : ℂ) 1) := humRad.analyticOnNhd_ball.sub hyRad.analyticOnNhd_ball
      exact fun z hz ↦ (hsub_an z hz).congr (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hz) fun w hw ↦ (heq_sub hw).symm)
    let g_rot : Fin Q → ℂ → ℂ := fun l z ↦
      ξ ^ ((l : ℕ) * (m : ℕ)) * G_m (ξ⁻¹ ^ (l : ℕ) * z)
    have hrot_map : ∀ (l : Fin Q) {z : ℂ}, z ∈ Metric.ball (ξ ^ (l : ℕ) * w₀) r₁ →
        ξ⁻¹ ^ (l : ℕ) * z ∈ Metric.ball w₀ r₁ := fun l z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hξ_ne : ξ ≠ 0 := by intro h; simp [h] at hξ_norm
      have hid : ξ⁻¹ ^ (l : ℕ) * z - w₀ = ξ⁻¹ ^ (l : ℕ) * (z - ξ ^ (l : ℕ) * w₀) := by
        rw [mul_sub, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hξ_ne, one_pow, one_mul]
      rw [hid, norm_mul, norm_pow, norm_inv, hξ_norm, inv_one, one_pow, one_mul]
      exact hz
    have hg_rot_an : ∀ l : Fin Q,
        AnalyticOnNhd ℂ (g_rot l) (Metric.ball (ξ ^ (l : ℕ) * w₀) r₁) := by
      intro l z hz
      have hcomp : AnalyticAt ℂ (fun z' ↦ G_m (ξ⁻¹ ^ (l : ℕ) * z')) z :=
        (hGm_an _ (hrot_map l hz)).comp
          ((analyticAt_const (v := ξ⁻¹ ^ (l : ℕ))).mul analyticAt_id)
      exact analyticAt_const.mul hcomp
    have hg_rot_eq : ∀ (l : Fin Q) {z : ℂ},
        z ∈ Metric.ball (ξ ^ (l : ℕ) * w₀) r₁ ∩ Metric.ball (0 : ℂ) 1 →
        g_rot l z = f_m.evalSeries z := fun l z ⟨hz_b, hz_u⟩ ↦ by
      have hξ_ne : ξ ≠ 0 := by intro h; simp [h] at hξ_norm
      have hback_u : ξ⁻¹ ^ (l : ℕ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_inv, hξ_norm, inv_one, one_pow, one_mul]
        exact mem_ball_zero_iff.mp hz_u
      have hGm_z := hGm_eq (ξ⁻¹ ^ (l : ℕ) * z) ⟨hrot_map l hz_b, hback_u⟩
      have hz_eq : z = ξ ^ (l : ℕ) * (ξ⁻¹ ^ (l : ℕ) * z) := by
        rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hξ_ne, one_pow, one_mul]
      calc g_rot l z
          = ξ ^ ((l : ℕ) * (m : ℕ)) * f_m.evalSeries (ξ⁻¹ ^ (l : ℕ) * z) := by
              dsimp [g_rot]; rw [hGm_z]
        _ = f_m.evalSeries (ξ ^ (l : ℕ) * (ξ⁻¹ ^ (l : ℕ) * z)) := (hfm_rot l _ hback_u).symm
        _ = f_m.evalSeries z := by rw [← hz_eq]
    let H_m : ℂ → ℂ := fun z ↦
      if z ∈ Metric.ball (0 : ℂ) 1 then f_m.evalSeries z
      else if h : ∃ l : Fin Q, z ∈ Metric.ball (ξ ^ (l : ℕ) * w₀) r₁ then g_rot h.choose z else 0
    have hHm_agree_rot : ∀ (l : Fin Q) {z : ℂ},
        z ∈ Metric.ball (ξ ^ (l : ℕ) * w₀) r₁ → H_m z = g_rot l z := fun l z hz ↦ by
      dsimp [H_m]
      split_ifs with h1 h2
      · exact (hg_rot_eq l ⟨hz, h1⟩).symm
      · set l' : Fin Q := h2.choose
        have hz' : z ∈ Metric.ball (ξ ^ (l' : ℕ) * w₀) r₁ := h2.choose_spec
        set c' : ℂ := ξ ^ (l' : ℕ) * w₀
        set c : ℂ := ξ ^ (l : ℕ) * w₀
        set mid : ℂ := (c' + c) / 2
        have hdist_cc : ‖c' - c‖ < 2 * r₁ := by
          rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hz'
          rw [Metric.mem_ball, dist_eq_norm] at hz
          calc ‖c' - c‖ = ‖(c' - z) + (z - c)‖ := by ring_nf
            _ ≤ ‖c' - z‖ + ‖z - c‖ := norm_add_le _ _
            _ < 2 * r₁ := by linarith
        have hmid_mem : mid ∈ Metric.ball c' r₁ ∩ Metric.ball c r₁ := by
          refine ⟨Metric.mem_ball.mpr ?_, Metric.mem_ball.mpr ?_⟩
          · rw [dist_eq_norm, show mid - c' = -(c' - c) / 2 by dsimp [mid]; ring,
              norm_div, norm_neg, Complex.norm_ofNat]
            linarith
          · rw [dist_eq_norm, show mid - c = (c' - c) / 2 by dsimp [mid]; ring,
              norm_div, Complex.norm_ofNat]
            linarith
        have hmid_unit : mid ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          have hc'_norm : ‖c'‖ = 1 - s₀ := by
            dsimp [c']; rw [norm_mul, norm_pow, hξ_norm, one_pow, one_mul]
            exact norm_tailCenter q₀ k₀
          have hc_norm : ‖c‖ = 1 - s₀ := by
            dsimp [c]; rw [norm_mul, norm_pow, hξ_norm, one_pow, one_mul]
            exact norm_tailCenter q₀ k₀
          calc ‖mid‖ = ‖c' + c‖ / 2 := by dsimp [mid]; rw [norm_div, Complex.norm_ofNat]
            _ ≤ (‖c'‖ + ‖c‖) / 2 := by gcongr; exact norm_add_le _ _
            _ = 1 - s₀ := by rw [hc'_norm, hc_norm]; ring
            _ < 1 := by linarith
        have hU_open_int : IsOpen (Metric.ball c' r₁ ∩ Metric.ball c r₁ ∩ Metric.ball (0 : ℂ) 1) :=
          (Metric.isOpen_ball.inter Metric.isOpen_ball).inter Metric.isOpen_ball
        have hev_rot : g_rot l' =ᶠ[𝓝 mid] g_rot l :=
          Filter.eventually_of_mem (hU_open_int.mem_nhds ⟨hmid_mem, hmid_unit⟩) fun w hw ↦ by
            rw [hg_rot_eq l' ⟨hw.1.1, hw.2⟩, hg_rot_eq l ⟨hw.1.2, hw.2⟩]
        have hconv_rot : Convex ℝ (Metric.ball c' r₁ ∩ Metric.ball c r₁) :=
          (convex_ball c' r₁).inter (convex_ball c r₁)
        exact ((hg_rot_an l').mono Set.inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
          ((hg_rot_an l).mono Set.inter_subset_right) hconv_rot.isPreconnected hmid_mem hev_rot
          ⟨hz', hz⟩
      · exact False.elim (h2 ⟨l, hz⟩)
    refine ⟨H_m, fun z hz ↦ ?_, fun z hz ↦ by dsimp [H_m]; exact ite_eq_left hz⟩
    rcases hcov z hz with hz1 | ⟨l, hzl⟩
    · exact (hfm_an z hz1).congr (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz1)
        fun w hw ↦ by dsimp [H_m]; exact (ite_eq_left hw).symm)
    · exact ((hg_rot_an l) z hzl).congr (Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hzl) fun w hw ↦ (hHm_agree_rot l hw).symm)
  choose H hH_an hH_eq using hpiece
  let Htot : ℂ → ℂ := fun z ↦ ∑ m : Fin Q, H m z
  have hHtot_an : AnalyticOnNhd ℂ Htot (Metric.ball (0 : ℂ) (1 + δ₀)) := fun z hz ↦
    (Finset.analyticAt_sum Finset.univ fun m _ ↦ hH_an m z hz).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [Htot])
  let R₂ : ℝ≥0 := ⟨1 + δ₀ / 2, by linarith⟩
  have hR₂_pos : 0 < R₂ := by change (0 : ℝ) < 1 + δ₀ / 2; linarith
  have hclosed_sub : Metric.closedBall (0 : ℂ) (R₂ : ℝ) ⊆ Metric.ball (0 : ℂ) (1 + δ₀) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hz' : ‖z‖ ≤ 1 + δ₀ / 2 := hz
    linarith
  have hHtot_diff : DifferentiableOn ℂ Htot (Metric.closedBall (0 : ℂ) (R₂ : ℝ)) :=
    (hHtot_an.differentiableOn).mono hclosed_sub
  have hfps_H : HasFPowerSeriesOnBall Htot (cauchyPowerSeries Htot 0 R₂) 0 (R₂ : ℝ≥0∞) :=
    hHtot_diff.hasFPowerSeriesOnBall hR₂_pos
  have hf_sub_fps : HasFPowerSeriesOnBall
      ((PowerSeries.mk x).evalSeries - (PowerSeries.mk y).evalSeries)
      (FormalMultilinearSeries.ofScalars ℂ (x - y)) 0 1 := by
    have hx_fps : HasFPowerSeriesOnBall (PowerSeries.mk x).evalSeries
        (FormalMultilinearSeries.ofScalars ℂ x) 0 1 := by
      have hcoeff : (fun m ↦ PowerSeries.coeff m (PowerSeries.mk x)) = x := funext fun m ↦ by simp
      simpa [hcoeff, ENNReal.ofReal_one] using hxRad.hasFPowerSeriesOnBall
    have hy_fps : HasFPowerSeriesOnBall (PowerSeries.mk y).evalSeries
        (FormalMultilinearSeries.ofScalars ℂ y) 0 1 := by
      have hcoeff : (fun m ↦ PowerSeries.coeff m (PowerSeries.mk y)) = y := funext fun m ↦ by simp
      simpa [hcoeff, ENNReal.ofReal_one] using hyRad.hasFPowerSeriesOnBall
    simpa [FormalMultilinearSeries.ofScalars_sub] using hx_fps.sub hy_fps
  have hev_0 :
      Htot =ᶠ[𝓝 (0 : ℂ)] ((PowerSeries.mk x).evalSeries - (PowerSeries.mk y).evalSeries) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun z hz ↦ ?_
    have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hzx : Summable fun j ↦ x j * z ^ j := by
      simpa [PowerSeries.coeff_mk] using hxRad.summable_of_norm_lt hz_norm
    have hzy : Summable fun j ↦ y j * z ^ j := by
      simpa [PowerSeries.coeff_mk] using hyRad.summable_of_norm_lt hz_norm
    have hsub_sum : Summable fun j ↦ (x j - y j) * z ^ j := by
      simpa [sub_mul] using hzx.sub hzy
    have hterm_sum : ∀ m : Fin Q,
        Summable fun j ↦ (if j % Q = (m : ℕ) then x j - y j else 0) * z ^ j := fun m ↦ by
      refine Summable.of_norm_bounded hsub_sum.norm fun j ↦ ?_
      simp only [norm_mul, norm_pow]
      by_cases hj : j % Q = (m : ℕ)
      · simp [hj]
      · simp only [hj, ↓reduceIte, norm_zero, zero_mul]
        positivity
    have hH_sum : Htot z =
        ∑ m : Fin Q, ∑' j : ℕ, (if j % Q = (m : ℕ) then x j - y j else 0) * z ^ j := by
      dsimp [Htot]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hH_eq m z hz, PowerSeries.evalSeries_def]
      refine tsum_congr fun j ↦ ?_
      simp [PowerSeries.coeff_mk]
    rw [hH_sum, ← Summable.tsum_finsetSum (fun m _ ↦ hterm_sum m)]
    have hpart : (∑' j : ℕ, ∑ m : Fin Q, (if j % Q = (m : ℕ) then x j - y j else 0) * z ^ j) =
        ∑' j : ℕ, (x j - y j) * z ^ j := by
      refine tsum_congr fun j ↦ ?_
      have hite : (∑ m : Fin Q, (if j % Q = (m : ℕ) then (x j - y j) * z ^ j else 0)) =
          (x j - y j) * z ^ j := by
        rw [Finset.sum_eq_single ⟨j % Q, Nat.mod_lt j hQ⟩]
        · simp
        · intro m _ hm
          have hne : j % Q ≠ (m : ℕ) := fun h ↦ hm (Fin.ext h.symm)
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      simpa [ite_mul, zero_mul] using hite
    rw [hpart]
    simp only [Pi.sub_apply, PowerSeries.evalSeries_def, PowerSeries.coeff_mk]
    simpa [sub_mul] using hzx.tsum_sub hzy
  have hseries_eq : cauchyPowerSeries Htot 0 R₂ = FormalMultilinearSeries.ofScalars ℂ (x - y) :=
    hfps_H.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      hf_sub_fps.hasFPowerSeriesAt hev_0
  have hrad_sub : (PowerSeries.mk x - PowerSeries.mk y).radius =
      (FormalMultilinearSeries.ofScalars ℂ (x - y)).radius := by
    have heq := PowerSeries.radius_eq_radius_ofScalars ℂ (PowerSeries.mk x - PowerSeries.mk y)
    have hcoeff : (fun m ↦ PowerSeries.coeff m (PowerSeries.mk x - PowerSeries.mk y)) = x - y :=
      funext fun m ↦ by simp
    rw [hcoeff] at heq
    exact heq
  rw [hrad_sub, ← hseries_eq]
  have h1_lt_R₂ : (1 : ℝ≥0∞) < (R₂ : ℝ≥0∞) := by
    have : (1 : ℝ≥0) < R₂ := by change (1 : ℝ) < 1 + δ₀ / 2; linarith
    exact ENNReal.coe_lt_coe.mpr this
  exact lt_of_lt_of_le h1_lt_R₂ hfps_H.r_le

end SwapAndRotationGluing

/-- **Ryll–Nardzewski natural boundary theorem**: for any probability space `(Ω, μ)` and
independent measurable sequence `a : ℕ → Ω → ℂ`, if `PowerSeries.mk (fun j ↦ a j ω)` has
convergence radius `1` almost surely yet fails to have a natural boundary almost surely, then
there exists a deterministic formal power series `g : ℂ⟦X⟧` such that
`(PowerSeries.mk (fun j ↦ a j ω) - g).radius > 1` almost surely. -/
theorem ryllNardzewski_naturalBoundary {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : ℕ → Ω → ℂ}
    (hIndep : iIndepFun a μ) (hMeas : ∀ j, Measurable (a j))
    (hRad : ∀ᵐ ω ∂μ, (PowerSeries.mk fun j ↦ a j ω).HasConvergenceRadius 1)
    (hNotNB : ¬ ∀ᵐ ω ∂μ, (PowerSeries.mk fun j ↦ a j ω).HasNaturalBoundary) :
    ∃ g : ℂ⟦X⟧, ∀ᵐ ω ∂μ, (1 : ℝ≥0∞) < (PowerSeries.mk (fun j ↦ a j ω) - g).radius := by
  let Φ : Ω → (ℕ → ℂ) := fun ω j ↦ a j ω
  have hΦ : Measurable Φ := measurable_pi_iff.mpr hMeas
  let ν_j : ℕ → Measure ℂ := fun j ↦ μ.map (a j)
  have hν_j : ∀ j, IsProbabilityMeasure (ν_j j) := fun j ↦
    (Measure.isProbabilityMeasure_map_iff (hMeas j).aemeasurable).mpr inferInstance
  let ν : Measure (ℕ → ℂ) := Measure.infinitePi ν_j
  have hmap : μ.map Φ = ν := hIndep.map_fun_eq_infinitePi_map hMeas
  have hcoord_le : ∀ j : ℕ, coordSigma j ≤ (inferInstance : MeasurableSpace (ℕ → ℂ)) :=
    fun j ↦ (measurable_pi_apply j).comap_le
  have htail_le : limsup coordSigma atTop ≤ (inferInstance : MeasurableSpace (ℕ → ℂ)) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact iInf_le_of_le 0 (iSup_le fun j ↦ iSup_le fun _ ↦ hcoord_le j)
  have hRad_meas : MeasurableSet {x : ℕ → ℂ | (PowerSeries.mk x).HasConvergenceRadius 1} :=
    (iSup_le fun j ↦ iSup_le fun _ ↦ hcoord_le j) _ (measurableSet_tail_hasConvergenceRadius_one 0)
  have hRad_ν : ∀ᵐ x ∂ν, (PowerSeries.mk x).HasConvergenceRadius 1 := by
    rw [← hmap]
    exact (ae_map_iff hΦ.aemeasurable hRad_meas).mpr hRad
  have hex : ∃ (q₀ : ℚ) (k₀ : ℕ), ν (tailEvent q₀ k₀) ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hunion : ν (⋃ (q : ℚ) (k : ℕ), tailEvent q k) = 0 :=
      measure_iUnion_null fun q ↦ measure_iUnion_null fun k ↦ hzero q k
    have hae_not : ∀ᵐ x ∂ν, ∀ (q : ℚ) (k : ℕ), x ∉ tailEvent q k := by
      have h0 : ∀ᵐ x ∂ν, x ∉ (⋃ (q : ℚ) (k : ℕ), tailEvent q k) :=
        compl_mem_ae_iff.mpr (by simp [hunion])
      filter_upwards [h0] with x hx q k hxk
      exact hx (Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨k, hxk⟩⟩)
    have hnb_ν : ∀ᵐ x ∂ν, (PowerSeries.mk x).HasNaturalBoundary := by
      filter_upwards [hRad_ν, hae_not] with x hxRad hx_not
      refine PowerSeries.hasNaturalBoundary_def.mpr ⟨1, hxRad, fun z₀ hz₀ hcont ↦ ?_⟩
      obtain ⟨q, k, hqk⟩ := mem_tailEvent_of_hasAnalyticContinuationAt hxRad hz₀ hcont
      exact hx_not q k hqk
    have hnb_μ : ∀ᵐ ω ∂μ, (PowerSeries.mk fun j ↦ a j ω).HasNaturalBoundary := by
      refine ae_of_ae_map (p := fun x : ℕ → ℂ ↦ (PowerSeries.mk x).HasNaturalBoundary)
        hΦ.aemeasurable ?_
      rw [hmap]
      exact hnb_ν
    exact hNotNB hnb_μ
  obtain ⟨q₀, k₀, hν_ne⟩ := hex
  have hindep_coord : iIndep coordSigma ν :=
    iIndepFun_infinitePi (X := fun _ (z : ℂ) ↦ z) fun _ ↦ measurable_id
  have h01 := measure_zero_or_one_of_measurableSet_limsup_atTop hcoord_le hindep_coord
    (measurableSet_limsup_tailEvent q₀ k₀)
  have hν_one : ν (tailEvent q₀ k₀) = 1 := h01.resolve_left hν_ne
  have hE_meas : MeasurableSet (tailEvent q₀ k₀) :=
    htail_le _ (measurableSet_limsup_tailEvent q₀ k₀)
  have h_ae_E : ∀ᵐ x ∂ν, x ∈ tailEvent q₀ k₀ := by
    rw [ae_iff]
    change ν (tailEvent q₀ k₀)ᶜ = 0
    exact (prob_compl_eq_zero_iff hE_meas).mpr hν_one
  obtain ⟨Q₀, hQ₀⟩ := exists_nat_one_div_lt (show 0 < (tailRho k₀ / 8) / (2 * Real.pi) by
    have := tailRho_pos k₀; positivity)
  let Q : ℕ := Q₀ + 1
  have hQ_pos : 0 < Q := Nat.succ_pos Q₀
  have hQ_pi : 2 * Real.pi / (Q : ℝ) < tailRho k₀ / 8 := by
    have h1 : (1 : ℝ) / (Q : ℝ) < (tailRho k₀ / 8) / (2 * Real.pi) := by
      simpa [Q, Nat.cast_add, Nat.cast_one] using hQ₀
    rw [one_div, lt_div_iff₀ (by positivity : 0 < 2 * Real.pi)] at h1
    have h2 := mul_lt_mul_of_pos_right h1 (Nat.cast_pos.mpr hQ_pos)
    rw [mul_comm (Q : ℝ)⁻¹ _, mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hQ_pos).ne',
      mul_one] at h2
    rwa [div_lt_iff₀ (Nat.cast_pos.mpr hQ_pos)]
  have hp1 : ∀ᵐ p : (ℕ → ℂ) × (ℕ → ℂ) ∂(ν.prod ν), p.1 ∈ tailEvent q₀ k₀ :=
    Measure.quasiMeasurePreserving_fst.ae h_ae_E
  have hp2 : ∀ᵐ p : (ℕ → ℂ) × (ℕ → ℂ) ∂(ν.prod ν), p.2 ∈ tailEvent q₀ k₀ :=
    Measure.quasiMeasurePreserving_snd.ae h_ae_E
  have hswap_ae : ∀ m : Fin Q, ∀ᵐ p : (ℕ → ℂ) × (ℕ → ℂ) ∂(ν.prod ν),
      (swapCoords {j : ℕ | j % Q = (m : ℕ)} p).1 ∈ tailEvent q₀ k₀ := fun m ↦
    (measurePreserving_swapCoords {j : ℕ | j % Q = (m : ℕ)}).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae h_ae_E)
  have hprod_ae : ∀ᵐ p : (ℕ → ℂ) × (ℕ → ℂ) ∂(ν.prod ν),
      (1 : ℝ≥0∞) < (PowerSeries.mk p.1 - PowerSeries.mk p.2).radius := by
    filter_upwards [hp1, hp2, ae_all_iff.mpr hswap_ae] with ⟨x, y⟩ hx hy hsw
    exact radius_gt_one_of_swap_tailEvents hQ_pos hQ_pi hx hy hsw
  have hprod_swap : ∀ᵐ p : (ℕ → ℂ) × (ℕ → ℂ) ∂(ν.prod ν),
      (1 : ℝ≥0∞) < (PowerSeries.mk p.2 - PowerSeries.mk p.1).radius :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae
  have hae_yx : ∀ᵐ y ∂ν, ∀ᵐ x ∂ν, (1 : ℝ≥0∞) < (PowerSeries.mk x - PowerSeries.mk y).radius :=
    Measure.ae_ae_of_ae_prod hprod_swap
  obtain ⟨y₀, hy₀⟩ := hae_yx.exists
  refine ⟨PowerSeries.mk y₀,
    ae_of_ae_map (p := fun x : ℕ → ℂ ↦ (1 : ℝ≥0∞) < (PowerSeries.mk x - PowerSeries.mk y₀).radius)
      hΦ.aemeasurable ?_⟩
  rw [hmap]
  exact hy₀

end ProbabilityTheory
