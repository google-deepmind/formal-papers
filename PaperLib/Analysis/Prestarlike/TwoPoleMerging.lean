module

public import PaperLib.Analysis.Prestarlike.HadamardFunctional

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Ruscheweyh's Two-Pole Merging Lemma

Proves Ruscheweyh's two-pole merging lemma on `Metric.ball (0 : ℂ) 1` via the
Euler–Poisson–Darboux PDE, maximum modulus, and Jack's boundary derivative lemma, together with
its finite-product induction for `Complex.IsPrestarlikeOfOrder`.

## Main declarations

- `Complex.hadamardEval_two_pole_ne_zero`: Ruscheweyh's two-pole merging lemma.
- `Complex.IsPrestarlikeOfOrder.hadamardEval_finprod_pole_ne_zero`: multi-pole nonvanishing for
  arbitrary finite pole products of total exponent `c + 1` (`c > 0`).
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### 1. Darboux boundary contradiction, Jack's derivative positivity, and interior step -/

section TwoPoleMerging

private lemma darboux_endgame_false {u z₂ η₂ : ℂ} {t : ℝ}
    (ht : 0 < t) (hu : ‖u‖ ≤ 1) (hu1 : u ≠ 1) (hz₂ : ‖z₂‖ < 1) (hη₂ : ‖η₂‖ ≤ 1)
    (heq : (t : ℂ) * (1 - u) * (1 - z₂ * η₂) = -(1 - u * z₂) * (1 - η₂)) : False := by
  have huz_ne : 1 - u * z₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have h1 := congrArg norm h; rw [norm_one, norm_mul] at h1
    have hle : ‖u‖ * ‖z₂‖ ≤ 1 * ‖z₂‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg z₂)
    linarith
  let S : ℂ := (t : ℂ) * (1 - u) / (1 - u * z₂)
  have hS_rel : (1 + S * z₂) * η₂ = 1 + S := by
    dsimp only [S]; field_simp [huz_ne]; linear_combination -heq
  have h1u_pos : 0 < normSq (1 - u) := normSq_pos.mpr (sub_ne_zero.mpr hu1.symm)
  have hns_z₂ : normSq z₂ < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z₂]
  have hns_u : normSq u ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
  have hre_num : 2 * ((1 - u) * (1 - z₂) * starRingEnd ℂ (1 - u * z₂)).re =
      normSq (1 - u) * (1 - normSq z₂) + normSq (1 - z₂) * (1 - normSq u) := by
    simp only [mul_re, mul_im, sub_re, sub_im, one_re, one_im, conj_re, conj_im, normSq_apply]; ring
  have hS_re : 0 < (S * (1 - z₂)).re := by
    have hrew : S * (1 - z₂) =
        (((t / normSq (1 - u * z₂)) : ℝ) : ℂ) *
          ((1 - u) * (1 - z₂) * starRingEnd ℂ (1 - u * z₂)) := by
      dsimp only [S]; rw [div_eq_mul_inv, inv_def]; push_cast; ring
    rw [hrew, re_ofReal_mul]
    have hnum_pos : 0 < ((1 - u) * (1 - z₂) * starRingEnd ℂ (1 - u * z₂)).re := by
      nlinarith [hre_num, normSq_nonneg (1 - z₂)]
    exact mul_pos (div_pos ht (normSq_pos.mpr huz_ne)) hnum_pos
  have hdiff : normSq (1 + S) - normSq (1 + S * z₂) =
      2 * (S * (1 - z₂)).re + normSq S * (1 - normSq z₂) := by
    simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im, sub_re, sub_im]; ring
  have hlt : normSq (1 + S * z₂) < normSq (1 + S) := by nlinarith [normSq_nonneg S]
  have hns_η₂ : normSq η₂ ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg η₂]
  have hle : normSq (1 + S) ≤ normSq (1 + S * z₂) := by
    rw [← hS_rel, map_mul]; nlinarith [normSq_nonneg (1 + S * z₂)]
  linarith

private lemma jacks_boundary_deriv_pos {h : ℂ → ℂ} {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R'))
    (hle : ∀ u ∈ Metric.closedBall (0 : ℂ) R, ‖h u‖ ≤ 1)
    {x₂ : ℂ} (hx₂ : ‖x₂‖ = R) (hhx₂ : h x₂ = 1) (hh0 : ‖h 0‖ < 1) :
    ∃ k' : ℝ, 0 < k' ∧ x₂ * deriv h x₂ = (k' : ℂ) := by
  let a₀ : ℂ := h 0
  have ha₀_ns : normSq a₀ < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a₀]
  have hden_ne : ∀ u ∈ Metric.closedBall (0 : ℂ) R, 1 - starRingEnd ℂ a₀ * h u ≠ 0 := fun u hu ↦
    sub_ne_zero.mpr fun heq ↦ by
      have h1 := congrArg norm heq; rw [norm_one, norm_mul, norm_conj] at h1
      have h2 := hle u hu; nlinarith [norm_nonneg a₀, norm_nonneg (h u)]
  let U : Set ℂ := {u ∈ Metric.ball (0 : ℂ) R' | 1 - starRingEnd ℂ a₀ * h u ≠ 0}
  have hU_open : IsOpen U := by
    refine Metric.isOpen_iff.mpr fun u ⟨hu_b, hu_ne⟩ ↦ ?_
    have hcont_at : ContinuousAt (fun v ↦ 1 - starRingEnd ℂ a₀ * h v) u :=
      (continuousOn_const.sub (continuousOn_const.mul hh.continuousOn)).continuousAt
        (isOpen_ball.mem_nhds hu_b)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_ball.mem_nhds hu_b)
        (hcont_at.preimage_mem_nhds (isOpen_ne.mem_nhds hu_ne)))
    exact ⟨δ, hδ, fun v hv ↦ hδsub hv⟩
  obtain ⟨R'', hRR'', hR''R', hsubU⟩ :
      ∃ R'' : ℝ, R < R'' ∧ R'' < R' ∧ Metric.ball (0 : ℂ) R'' ⊆ U := by
    have hcomp_sub : Metric.closedBall (0 : ℂ) R ⊆ U := fun u hu ↦
      ⟨Metric.closedBall_subset_ball hRR' hu, hden_ne u hu⟩
    obtain ⟨ε, hε, hthick⟩ :=
      (isCompact_closedBall (0 : ℂ) R).exists_thickening_subset_open hU_open hcomp_sub
    refine ⟨min (R + ε / 2) ((R + R') / 2), lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), fun u hu ↦ hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    by_cases huR : ‖u‖ ≤ R
    · exact ⟨u, mem_closedBall_zero_iff.mpr huR, by simp [hε]⟩
    · push Not at huR
      have hu_ne : u ≠ 0 := norm_pos_iff.mp (hR.trans huR)
      let v : ℂ := ((R / ‖u‖ : ℝ) : ℂ) * u
      refine ⟨v, by
        rw [mem_closedBall_zero_iff, norm_mul, norm_real,
          Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg u)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu_ne)], ?_⟩
      have hsub : u - v = ((1 - R / ‖u‖ : ℝ) : ℂ) * u := by dsimp [v]; push_cast; ring
      rw [dist_eq_norm, hsub, norm_mul, norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (hR.trans huR)).mpr huR.le))]
      have h1 : (1 - R / ‖u‖) * ‖u‖ = ‖u‖ - R := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu_ne)]
      have hu_lt : ‖u‖ < R + ε / 2 := (mem_ball_zero_iff.mp hu).trans_le (min_le_left _ _)
      linarith
  let ω : ℂ → ℂ := fun u ↦ (h u - a₀) / (1 - starRingEnd ℂ a₀ * h u)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 R'') :=
    ((hh.mono (Metric.ball_subset_ball hR''R'.le)).sub (differentiableOn_const a₀)).div
      ((differentiableOn_const 1).sub ((hh.mono (Metric.ball_subset_ball hR''R'.le)).const_mul _))
      fun u hu ↦ (hsubU hu).2
  have hω0 : ω 0 = 0 := by simp [ω, a₀]
  have hω_le : ∀ u ∈ Metric.closedBall (0 : ℂ) R, ‖ω u‖ ≤ 1 := fun u hu ↦ by
    have hns_h : normSq (h u) ≤ 1 := by
      rw [normSq_eq_norm_sq]; nlinarith [hle u hu, norm_nonneg (h u)]
    have hid : normSq (1 - starRingEnd ℂ a₀ * h u) - normSq (h u - a₀) =
        (1 - normSq a₀) * (1 - normSq (h u)) := by
      simp only [normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]
      ring
    have hns_le : normSq (ω u) ≤ 1 := by
      rw [map_div₀, div_le_one (normSq_pos.mpr (hden_ne u hu))]; nlinarith
    rw [normSq_eq_norm_sq] at hns_le; nlinarith [norm_nonneg (ω u)]
  have h1a₀_ne : 1 - a₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h; rw [norm_one] at this; linarith
  have h1ca₀_ne : 1 - starRingEnd ℂ a₀ ≠ 0 := by
    simpa [map_sub, map_one] using (starRingEnd ℂ).injective.ne h1a₀_ne
  have hωx₂_eq : ω x₂ = (1 - a₀) / (1 - starRingEnd ℂ a₀) := by simp [ω, hhx₂]
  have hωx₂_norm : ‖ω x₂‖ = 1 := by
    rw [hωx₂_eq, norm_div, show 1 - starRingEnd ℂ a₀ = starRingEnd ℂ (1 - a₀) by simp, norm_conj,
      div_self (norm_ne_zero_iff.mpr h1a₀_ne)]
  have hmax : IsMaxOn (fun u ↦ ‖ω u‖) (Metric.closedBall 0 R) x₂ := fun u hu ↦
    (hω_le u hu).trans_eq hωx₂_norm.symm
  obtain ⟨k, hk1, hk_eq⟩ := jacks_lemma hR hRR'' hω_diff hω0 hx₂ hmax
    (norm_pos_iff.mp (by linarith))
  have hx₂_b : x₂ ∈ Metric.ball (0 : ℂ) R' := by rw [mem_ball_zero_iff, hx₂]; exact hRR'
  have hh_at : HasDerivAt h (deriv h x₂) x₂ :=
    (hh.differentiableAt (isOpen_ball.mem_nhds hx₂_b)).hasDerivAt
  have hω_at : HasDerivAt ω
      (deriv h x₂ * (1 - (normSq a₀ : ℂ)) / (1 - starRingEnd ℂ a₀) ^ 2) x₂ := by
    have h1 := (hh_at.sub_const a₀).fun_div ((hh_at.const_mul (starRingEnd ℂ a₀)).const_sub 1)
      (by simpa [hhx₂] using h1ca₀_ne)
    refine h1.congr_deriv ?_
    have hca : starRingEnd ℂ a₀ * a₀ = (normSq a₀ : ℂ) := by rw [mul_comm, mul_conj]
    simp only [hhx₂, mul_one]; congr 1; linear_combination -(deriv h x₂ * hca)
  have hfrac : deriv ω x₂ / ω x₂ =
      deriv h x₂ * ((1 - normSq a₀ : ℝ) : ℂ) / ((normSq (1 - a₀) : ℝ) : ℂ) := by
    have hns_1a₀ : (normSq (1 - a₀) : ℂ) = (1 - a₀) * (1 - starRingEnd ℂ a₀) := by
      rw [show 1 - starRingEnd ℂ a₀ = starRingEnd ℂ (1 - a₀) by simp, mul_conj]
    rw [hω_at.deriv, hωx₂_eq, ofReal_sub, ofReal_one, hns_1a₀]
    field_simp [h1a₀_ne, h1ca₀_ne]
  have hpos_num : 0 < normSq (1 - a₀) := normSq_pos.mpr h1a₀_ne
  refine ⟨k * normSq (1 - a₀) / (1 - normSq a₀), by positivity, ?_⟩
  have h1 : x₂ * (deriv h x₂ * ((1 - normSq a₀ : ℝ) : ℂ) / ((normSq (1 - a₀) : ℝ) : ℂ)) =
      (k : ℂ) := by
    rw [← hfrac, ← mul_div_assoc]; exact hk_eq
  have hne1 : ((1 - normSq a₀ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hne2 : ((normSq (1 - a₀) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hpos_num.ne'
  rw [ofReal_div, ofReal_mul, eq_div_iff hne1]
  have h2 := congrArg (· * ((normSq (1 - a₀) : ℝ) : ℂ)) h1
  rw [← mul_div_assoc, div_mul_cancel₀ _ hne2] at h2
  linear_combination h2

private lemma two_pole_M1_eq {φ A : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hA : DifferentiableOn ℂ A (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {a b : ℝ} (ha : 0 < a) {u v w' : ℂ}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    hadamardEval φ z (fun w ↦ A w * (1 - w' * w) * (1 - u * w) ^ (-((a + 1 : ℝ) : ℂ)) *
        (1 - v * w) ^ (-(b : ℂ))) =
      hadamardEval φ z (fun w ↦ A w * (1 - u * w) ^ (-(a : ℂ)) * (1 - v * w) ^ (-(b : ℂ))) +
        ((u - w') / (a : ℂ)) * hadamardEval φ z (fun w ↦ (a : ℂ) * w * A w *
          (1 - u * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - v * w) ^ (-(b : ℂ))) := by
  let f1 (w : ℂ) : ℂ := A w * (1 - u * w) ^ (-(a : ℂ)) * (1 - v * w) ^ (-(b : ℂ))
  let f2 (w : ℂ) : ℂ := (a : ℂ) * w * A w * (1 - u * w) ^ (-((a + 1 : ℝ) : ℂ)) *
    (1 - v * w) ^ (-(b : ℂ))
  have hsplit : Set.EqOn
      (fun w ↦ A w * (1 - w' * w) * (1 - u * w) ^ (-((a + 1 : ℝ) : ℂ)) *
        (1 - v * w) ^ (-(b : ℂ)))
      (fun w ↦ f1 w + ((u - w') / (a : ℂ)) * f2 w) (Metric.ball 0 1) := fun w hw ↦ by
    dsimp only [f1, f2]
    have hne := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one
      (TauCeti.norm_mul_lt_one _ _ hu (mem_ball_zero_iff.mp hw).le))
    have hpow : (1 - u * w) ^ (-(a : ℂ)) = (1 - u * w) * (1 - u * w) ^ (-((a + 1 : ℝ) : ℂ)) := by
      rw [show -(a : ℂ) = 1 + (-((a + 1 : ℝ) : ℂ)) by push_cast; ring, cpow_add _ _ hne, cpow_one]
    rw [hpow]; field_simp [ofReal_ne_zero.mpr ha.ne']; ring
  have hf1 : DifferentiableOn ℂ f1 (Metric.ball 0 1) :=
    (hA.mul (differentiableOn_one_sub_mul_cpow a hu.le)).mul
      (differentiableOn_one_sub_mul_cpow b hv.le)
  have hf2 : DifferentiableOn ℂ f2 (Metric.ball 0 1) :=
    (((differentiableOn_id.const_mul (a : ℂ)).mul hA).mul
      (differentiableOn_one_sub_mul_cpow (a + 1) hu.le)).mul
        (differentiableOn_one_sub_mul_cpow b hv.le)
  rw [hadamardEval_congr hsplit, hadamardEval_add hφ hf1 (hf2.const_mul _) hz,
    hadamardEval_const_mul _ hφ hf2 hz]

private lemma two_pole_M2_eq {φ A : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hA : DifferentiableOn ℂ A (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {a b : ℝ} (hb : 0 < b) {u v w' : ℂ}
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    hadamardEval φ z (fun w ↦ A w * (1 - w' * w) * (1 - u * w) ^ (-(a : ℂ)) *
        (1 - v * w) ^ (-((b + 1 : ℝ) : ℂ))) =
      hadamardEval φ z (fun w ↦ A w * (1 - u * w) ^ (-(a : ℂ)) * (1 - v * w) ^ (-(b : ℂ))) +
        ((v - w') / (b : ℂ)) * hadamardEval φ z (fun w ↦ (b : ℂ) * w * A w *
          (1 - u * w) ^ (-(a : ℂ)) * (1 - v * w) ^ (-((b + 1 : ℝ) : ℂ))) := by
  have h := two_pole_M1_eq hφ hA hz hb hv hu (a := b) (b := a) (w' := w')
  refine (hadamardEval_congr fun w _ ↦ by ring).trans (h.trans ?_)
  congr 1
  · exact hadamardEval_congr fun w _ ↦ by ring
  · congr 1; exact hadamardEval_congr fun w _ ↦ by ring

private lemma two_pole_strict_ball_ne_zero {φ A : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR0 : 0 < R) (hR1 : R < 1)
    (hdiag0 : ∀ w₀ ∈ Metric.closedBall (0 : ℂ) 1,
      hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w)) ≠ 0)
    (hmin : ∀ x₁ ∈ Metric.ball (0 : ℂ) R, ∀ x₂ ∈ Metric.ball (0 : ℂ) R,
      ∀ w₀ ∈ Metric.closedBall (0 : ℂ) 1,
        hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) *
            (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - x₂ * w) ^ (-(b : ℂ))) ≠ 0 ∧
        hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) *
            (1 - x₁ * w) ^ (-(a : ℂ)) * (1 - x₂ * w) ^ (-((b + 1 : ℝ) : ℂ))) ≠ 0)
    {x₁ x₂ w₀ : ℂ} (hx₁ : x₁ ∈ Metric.closedBall (0 : ℂ) R)
    (hx₂ : x₂ ∈ Metric.closedBall (0 : ℂ) R) (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1) :
    hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) *
        (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - x₂ * w) ^ (-(b : ℂ))) ≠ 0 := by
  intro hM1_zero
  let r_sph : ℝ := (‖z‖ + 1) / 2
  have hr_sph1 : r_sph < 1 := by dsimp [r_sph]; linarith [mem_ball_zero_iff.mp hz]
  let Psi (u v : ℂ) : ℂ := hadamardEval φ z (fun w ↦ A w * (1 - u * w) ^ (-(a : ℂ)) *
    (1 - v * w) ^ (-(b : ℂ)))
  let D₁ (u v : ℂ) : ℂ := hadamardEval φ z (fun w ↦ (a : ℂ) * w * A w *
    (1 - u * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - v * w) ^ (-(b : ℂ)))
  let D₂ (u v : ℂ) : ℂ := hadamardEval φ z (fun w ↦ (b : ℂ) * w * A w *
    (1 - u * w) ^ (-(a : ℂ)) * (1 - v * w) ^ (-((b + 1 : ℝ) : ℂ)))
  let M₁ (u v w' : ℂ) : ℂ := hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
    (1 - u * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - v * w) ^ (-(b : ℂ)))
  let M₂ (u v w' : ℂ) : ℂ := hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
    (1 - u * w) ^ (-(a : ℂ)) * (1 - v * w) ^ (-((b + 1 : ℝ) : ℂ)))
  have hM1_eq (u v w' : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
      M₁ u v w' = Psi u v + ((u - w') / (a : ℂ)) * D₁ u v :=
    two_pole_M1_eq hφ hA hz ha hu hv
  have hM2_eq (u v w' : ℂ) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
      M₂ u v w' = Psi u v + ((v - w') / (b : ℂ)) * D₂ u v :=
    two_pole_M2_eq hφ hA hz hb hu hv
  have hx₁_le : ‖x₁‖ ≤ R := mem_closedBall_zero_iff.mp hx₁
  have hx₂_le : ‖x₂‖ ≤ R := mem_closedBall_zero_iff.mp hx₂
  have htx_lt (t : ℂ) (ht : ‖t‖ < R⁻¹) : ‖t * x₁‖ < 1 ∧ ‖t * x₂‖ < 1 := by
    have htR : ‖t‖ * R < 1 := by
      have := mul_lt_mul_of_pos_right ht hR0; rwa [inv_mul_cancel₀ hR0.ne'] at this
    exact ⟨by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hx₁_le (norm_nonneg t)).trans_lt htR,
      by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hx₂_le (norm_nonneg t)).trans_lt htR⟩
  let g (t : ℂ) : ℂ := Psi (t * x₁) (t * x₂)
  let g₁ (t : ℂ) : ℂ := D₁ (t * x₁) (t * x₂)
  let g₂ (t : ℂ) : ℂ := D₂ (t * x₁) (t * x₂)
  have h1_lt_inv : (1 : ℝ) < R⁻¹ := (one_lt_inv₀ hR0).mpr hR1
  have hcpow_cont (c' : ℝ) (x : ℂ) (s : ℝ) (hxR : ‖x‖ ≤ R) (hs : s < R⁻¹) :
      ContinuousOn (fun p : ℂ × ℂ ↦ (1 - (p.1 * x) * p.2) ^ (-(c' : ℂ)))
        (Metric.closedBall (0 : ℂ) s ×ˢ Metric.sphere (0 : ℂ) r_sph) := fun p hp ↦ by
    have hp1 : ‖p.1‖ ≤ s := mem_closedBall_zero_iff.mp hp.1
    have hp2 : ‖p.2‖ = r_sph := mem_sphere_zero_iff_norm.mp hp.2
    have hpx : ‖p.1 * x‖ < 1 := by
      rw [norm_mul]
      have h1 : s * R < 1 := by
        have := mul_lt_mul_of_pos_right hs hR0; rwa [inv_mul_cancel₀ hR0.ne'] at this
      exact (mul_le_mul hp1 hxR (norm_nonneg x) ((norm_nonneg p.1).trans hp1)).trans_lt h1
    have hprod : ‖(p.1 * x) * p.2‖ < 1 :=
      TauCeti.norm_mul_lt_one _ _ hpx (hp2.le.trans hr_sph1.le)
    have hdiff_base := (hasDerivAt_id' (1 - (p.1 * x) * p.2)).cpow_const (c := -(c' : ℂ))
      (one_sub_mem_slitPlane_of_norm_lt_one hprod)
    have hinner : Continuous (fun q : ℂ × ℂ ↦ (1 : ℂ) - (q.1 * x) * q.2) :=
      continuous_const.sub ((continuous_fst.mul continuous_const).mul continuous_snd)
    exact (ContinuousAt.comp (g := fun u : ℂ ↦ u ^ (-(c' : ℂ)))
      (f := fun q : ℂ × ℂ ↦ (1 : ℂ) - (q.1 * x) * q.2)
      hdiff_base.continuousAt hinner.continuousAt).continuousWithinAt
  have htwo_pole_diff (c₀ a' b' : ℝ) :
      DifferentiableOn ℂ (fun t ↦ hadamardEval φ z (fun w ↦
        (c₀ : ℂ) * w * A w * (1 - (t * x₁) * w) ^ (-(a' : ℂ)) * (1 - (t * x₂) * w) ^ (-(b' : ℂ))))
        (Metric.ball 0 R⁻¹) := fun t₀ ht₀ ↦ by
    let δ : ℝ := (R⁻¹ - ‖t₀‖) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith [mem_ball_zero_iff.mp ht₀]
    let s : ℝ := ‖t₀‖ + δ
    have hs_lt : s < R⁻¹ := by dsimp [s, δ]; linarith [mem_ball_zero_iff.mp ht₀]
    have hsub_s : Metric.closedBall t₀ δ ⊆ Metric.closedBall (0 : ℂ) s := fun t ht ↦ by
      rw [mem_closedBall_zero_iff]; linarith [norm_sub_norm_le t t₀, mem_closedBall_iff_norm.mp ht]
    have hA_sph : ContinuousOn (fun p : ℂ × ℂ ↦ A p.2)
        (Metric.closedBall t₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) :=
      hA.continuousOn.comp continuousOn_snd fun p hp ↦
        mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hp.2).trans_lt hr_sph1)
    let H (t w : ℂ) : ℂ := (c₀ : ℂ) * w * A w * (1 - (t * x₁) * w) ^ (-(a' : ℂ)) *
      (1 - (t * x₂) * w) ^ (-(b' : ℂ))
    let H' (t w : ℂ) : ℂ := ((c₀ : ℂ) * w * A w) *
      (((a' : ℂ) * x₁ * w * (1 - (t * x₁) * w) ^ (-((a' + 1 : ℝ) : ℂ))) *
        (1 - (t * x₂) * w) ^ (-(b' : ℂ)) +
      (1 - (t * x₁) * w) ^ (-(a' : ℂ)) *
        ((b' : ℂ) * x₂ * w * (1 - (t * x₂) * w) ^ (-((b' + 1 : ℝ) : ℂ))))
    have hH_diff (t : ℂ) (ht : t ∈ Metric.ball t₀ δ) :
        DifferentiableOn ℂ (H t) (Metric.ball 0 1) := by
      have ht' : ‖t‖ < R⁻¹ :=
        (mem_closedBall_zero_iff.mp (hsub_s (Metric.ball_subset_closedBall ht))).trans_lt hs_lt
      exact (((differentiableOn_id.const_mul (c₀ : ℂ)).mul hA).mul
        (differentiableOn_one_sub_mul_cpow a' (htx_lt t ht').1.le)).mul
          (differentiableOn_one_sub_mul_cpow b' (htx_lt t ht').2.le)
    have ht0 := htx_lt t₀ (mem_ball_zero_iff.mp ht₀)
    have hH'_diff : DifferentiableOn ℂ (H' t₀) (Metric.ball 0 1) := by
      have hd_base : DifferentiableOn ℂ (fun w ↦ (c₀ : ℂ) * w * A w) (Metric.ball 0 1) :=
        (differentiableOn_id.const_mul (c₀ : ℂ)).mul hA
      have hd_p1 : DifferentiableOn ℂ
          (fun w ↦ ((a' : ℂ) * x₁ * w * (1 - (t₀ * x₁) * w) ^ (-((a' + 1 : ℝ) : ℂ))) *
            (1 - (t₀ * x₂) * w) ^ (-(b' : ℂ))) (Metric.ball 0 1) :=
        ((differentiableOn_id.const_mul ((a' : ℂ) * x₁)).mul
          (differentiableOn_one_sub_mul_cpow (a' + 1) ht0.1.le)).mul
            (differentiableOn_one_sub_mul_cpow b' ht0.2.le)
      have hd_p2 : DifferentiableOn ℂ
          (fun w ↦ (1 - (t₀ * x₁) * w) ^ (-(a' : ℂ)) *
            ((b' : ℂ) * x₂ * w * (1 - (t₀ * x₂) * w) ^ (-((b' + 1 : ℝ) : ℂ)))) (Metric.ball 0 1) :=
        (differentiableOn_one_sub_mul_cpow a' ht0.1.le).mul
          ((differentiableOn_id.const_mul ((b' : ℂ) * x₂)).mul
            (differentiableOn_one_sub_mul_cpow (b' + 1) ht0.2.le))
      exact hd_base.mul (fun w hw ↦ (hd_p1 w hw).add (hd_p2 w hw))
    have hH'_cont : ContinuousOn (fun p : ℂ × ℂ ↦ H' p.1 p.2)
        (Metric.closedBall t₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) := by
      have hc1 := (hcpow_cont (a' + 1) x₁ s hx₁_le hs_lt).mono (Set.prod_mono hsub_s Subset.rfl)
      have hc2 := (hcpow_cont b' x₂ s hx₂_le hs_lt).mono (Set.prod_mono hsub_s Subset.rfl)
      have hc3 := (hcpow_cont a' x₁ s hx₁_le hs_lt).mono (Set.prod_mono hsub_s Subset.rfl)
      have hc4 := (hcpow_cont (b' + 1) x₂ s hx₂_le hs_lt).mono (Set.prod_mono hsub_s Subset.rfl)
      exact ((continuousOn_const.mul continuousOn_snd).mul hA_sph).mul <|
        (((((continuousOn_const.mul continuousOn_const).mul continuousOn_snd).mul hc1).mul hc2).add
          (hc3.mul (((continuousOn_const.mul continuousOn_const).mul continuousOn_snd).mul hc4)))
    have hd_pt (t : ℂ) (ht : t ∈ Metric.ball t₀ δ) (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) r_sph) :
        HasDerivAt (fun u ↦ H u w) (H' t w) t := by
      have ht' : ‖t‖ < R⁻¹ :=
        (mem_closedBall_zero_iff.mp (hsub_s (Metric.ball_subset_closedBall ht))).trans_lt hs_lt
      have hw1 : ‖w‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp hw).le.trans hr_sph1.le
      have hd1 : HasDerivAt (fun u ↦ (1 - (u * x₁) * w) ^ (-(a' : ℂ)))
          ((a' : ℂ) * x₁ * w * (1 - (t * x₁) * w) ^ (-((a' + 1 : ℝ) : ℂ))) t := by
        have hsub : HasDerivAt (fun u ↦ 1 - (u * x₁) * w) (-(x₁ * w)) t := by
          simpa using (((hasDerivAt_id' t).mul_const x₁).mul_const w).const_sub (1 : ℂ)
        exact (hsub.cpow_const (one_sub_mem_slitPlane_of_norm_lt_one
          (TauCeti.norm_mul_lt_one _ _ (htx_lt t ht').1 hw1))).congr_deriv
          (by rw [show -(a' : ℂ) - 1 = -((a' + 1 : ℝ) : ℂ) by push_cast; ring]; ring)
      have hd2 : HasDerivAt (fun u ↦ (1 - (u * x₂) * w) ^ (-(b' : ℂ)))
          ((b' : ℂ) * x₂ * w * (1 - (t * x₂) * w) ^ (-((b' + 1 : ℝ) : ℂ))) t := by
        have hsub : HasDerivAt (fun u ↦ 1 - (u * x₂) * w) (-(x₂ * w)) t := by
          simpa using (((hasDerivAt_id' t).mul_const x₂).mul_const w).const_sub (1 : ℂ)
        exact (hsub.cpow_const (one_sub_mem_slitPlane_of_norm_lt_one
          (TauCeti.norm_mul_lt_one _ _ (htx_lt t ht').2 hw1))).congr_deriv
          (by rw [show -(b' : ℂ) - 1 = -((b' + 1 : ℝ) : ℂ) by push_cast; ring]; ring)
      exact (((hd1.fun_mul hd2).const_mul ((c₀ : ℂ) * w * A w)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by dsimp [H]; ring)).congr_deriv (by dsimp [H'])
    exact (hasDerivAt_hadamardEval_param hφ hφ0 hz hδ hH_diff hH'_diff hH'_cont
      hd_pt).differentiableAt.differentiableWithinAt
  have hg₁_diff : DifferentiableOn ℂ g₁ (Metric.ball 0 R⁻¹) := htwo_pole_diff a (a + 1) b
  have hg₂_diff : DifferentiableOn ℂ g₂ (Metric.ball 0 R⁻¹) := htwo_pole_diff b a (b + 1)
  have hderiv_g : ∀ t ∈ Metric.ball (0 : ℂ) R⁻¹, HasDerivAt g (x₁ * g₁ t + x₂ * g₂ t) t :=
    fun t₀ ht₀ ↦ by
      let δ : ℝ := (R⁻¹ - ‖t₀‖) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith [mem_ball_zero_iff.mp ht₀]
      let s : ℝ := ‖t₀‖ + δ
      have hs_lt : s < R⁻¹ := by dsimp [s, δ]; linarith [mem_ball_zero_iff.mp ht₀]
      have hsub_s : Metric.closedBall t₀ δ ⊆ Metric.closedBall (0 : ℂ) s := fun t ht ↦ by
        rw [mem_closedBall_zero_iff]
        linarith [norm_sub_norm_le t t₀, mem_closedBall_iff_norm.mp ht]
      have hA_sph : ContinuousOn (fun p : ℂ × ℂ ↦ A p.2)
          (Metric.closedBall t₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) :=
        hA.continuousOn.comp continuousOn_snd fun p hp ↦
          mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hp.2).trans_lt hr_sph1)
      let f1 (t w : ℂ) : ℂ := (a : ℂ) * w * A w * (1 - (t * x₁) * w) ^ (-((a + 1 : ℝ) : ℂ)) *
        (1 - (t * x₂) * w) ^ (-(b : ℂ))
      let f2 (t w : ℂ) : ℂ := (b : ℂ) * w * A w * (1 - (t * x₁) * w) ^ (-(a : ℂ)) *
        (1 - (t * x₂) * w) ^ (-((b + 1 : ℝ) : ℂ))
      let H (t w : ℂ) : ℂ := A w * (1 - (t * x₁) * w) ^ (-(a : ℂ)) * (1 - (t * x₂) * w) ^ (-(b : ℂ))
      let H' (t w : ℂ) : ℂ := x₁ * f1 t w + x₂ * f2 t w
      have hH_diff (t : ℂ) (ht : t ∈ Metric.ball t₀ δ) :
          DifferentiableOn ℂ (H t) (Metric.ball 0 1) := by
        have ht' : ‖t‖ < R⁻¹ :=
          (mem_closedBall_zero_iff.mp (hsub_s (Metric.ball_subset_closedBall ht))).trans_lt hs_lt
        exact (hA.mul (differentiableOn_one_sub_mul_cpow a (htx_lt t ht').1.le)).mul
          (differentiableOn_one_sub_mul_cpow b (htx_lt t ht').2.le)
      have ht0 := htx_lt t₀ (mem_ball_zero_iff.mp ht₀)
      have hf1_0 : DifferentiableOn ℂ (f1 t₀) (Metric.ball 0 1) :=
        (((differentiableOn_id.const_mul (a : ℂ)).mul hA).mul
          (differentiableOn_one_sub_mul_cpow (a + 1) ht0.1.le)).mul
            (differentiableOn_one_sub_mul_cpow b ht0.2.le)
      have hf2_0 : DifferentiableOn ℂ (f2 t₀) (Metric.ball 0 1) :=
        (((differentiableOn_id.const_mul (b : ℂ)).mul hA).mul
          (differentiableOn_one_sub_mul_cpow a ht0.1.le)).mul
            (differentiableOn_one_sub_mul_cpow (b + 1) ht0.2.le)
      have hH'_diff : DifferentiableOn ℂ (H' t₀) (Metric.ball 0 1) :=
        fun w hw ↦ ((hf1_0 w hw).const_mul x₁).add ((hf2_0 w hw).const_mul x₂)
      have hH'_cont : ContinuousOn (fun p : ℂ × ℂ ↦ H' p.1 p.2)
          (Metric.closedBall t₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) := by
        have hc1 := (hcpow_cont (a + 1) x₁ s hx₁_le hs_lt).mono (Set.prod_mono hsub_s Subset.rfl)
        have hc2 := (hcpow_cont b x₂ s hx₂_le hs_lt).mono (Set.prod_mono hsub_s Subset.rfl)
        have hc3 := (hcpow_cont a x₁ s hx₁_le hs_lt).mono (Set.prod_mono hsub_s Subset.rfl)
        have hc4 := (hcpow_cont (b + 1) x₂ s hx₂_le hs_lt).mono (Set.prod_mono hsub_s Subset.rfl)
        exact (continuousOn_const.mul
            ((((continuousOn_const.mul continuousOn_snd).mul hA_sph).mul hc1).mul hc2)).add
          (continuousOn_const.mul
            ((((continuousOn_const.mul continuousOn_snd).mul hA_sph).mul hc3).mul hc4))
      have hd_pt (t : ℂ) (ht : t ∈ Metric.ball t₀ δ) (w : ℂ)
          (hw : w ∈ Metric.sphere (0 : ℂ) r_sph) : HasDerivAt (fun u ↦ H u w) (H' t w) t := by
        have ht' : ‖t‖ < R⁻¹ :=
          (mem_closedBall_zero_iff.mp (hsub_s (Metric.ball_subset_closedBall ht))).trans_lt hs_lt
        have hw1 : ‖w‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp hw).le.trans hr_sph1.le
        have hd1 : HasDerivAt (fun u ↦ (1 - (u * x₁) * w) ^ (-(a : ℂ)))
            ((a : ℂ) * x₁ * w * (1 - (t * x₁) * w) ^ (-((a + 1 : ℝ) : ℂ))) t := by
          have hsub : HasDerivAt (fun u ↦ 1 - (u * x₁) * w) (-(x₁ * w)) t := by
            simpa using (((hasDerivAt_id' t).mul_const x₁).mul_const w).const_sub (1 : ℂ)
          exact (hsub.cpow_const (one_sub_mem_slitPlane_of_norm_lt_one
            (TauCeti.norm_mul_lt_one _ _ (htx_lt t ht').1 hw1))).congr_deriv
            (by rw [show -(a : ℂ) - 1 = -((a + 1 : ℝ) : ℂ) by push_cast; ring]; ring)
        have hd2 : HasDerivAt (fun u ↦ (1 - (u * x₂) * w) ^ (-(b : ℂ)))
            ((b : ℂ) * x₂ * w * (1 - (t * x₂) * w) ^ (-((b + 1 : ℝ) : ℂ))) t := by
          have hsub : HasDerivAt (fun u ↦ 1 - (u * x₂) * w) (-(x₂ * w)) t := by
            simpa using (((hasDerivAt_id' t).mul_const x₂).mul_const w).const_sub (1 : ℂ)
          exact (hsub.cpow_const (one_sub_mem_slitPlane_of_norm_lt_one
            (TauCeti.norm_mul_lt_one _ _ (htx_lt t ht').2 hw1))).congr_deriv
            (by rw [show -(b : ℂ) - 1 = -((b + 1 : ℝ) : ℂ) by push_cast; ring]; ring)
        exact ((hd1.const_mul (A w)).fun_mul hd2).congr_deriv (by dsimp only [H', f1, f2]; ring)
      have hres := hasDerivAt_hadamardEval_param hφ hφ0 hz hδ hH_diff hH'_diff hH'_cont hd_pt
      have heval : hadamardEval φ z (H' t₀) = x₁ * g₁ t₀ + x₂ * g₂ t₀ := by
        dsimp only [H']
        rw [hadamardEval_add hφ (hf1_0.const_mul x₁) (hf2_0.const_mul x₂) hz,
          hadamardEval_const_mul x₁ hφ hf1_0 hz, hadamardEval_const_mul x₂ hφ hf2_0 hz]
      exact hres.congr_deriv heval
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 R⁻¹) := fun t ht ↦
    (hderiv_g t ht).differentiableAt.differentiableWithinAt
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R⁻¹ := by
    rw [mem_ball_zero_iff, norm_one]; exact h1_lt_inv
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R⁻¹ := mem_ball_self (inv_pos.mpr hR0)
  have hcontra_M1 {L : ℂ} (hL : ‖L‖ < 1)
      (hne_ev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), g₁ (t : ℂ) ≠ 0)
      (htend : Tendsto (fun t : ℝ ↦ (t : ℂ) * x₁ + (a : ℂ) * g (t : ℂ) / g₁ (t : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 L)) : False := by
    let wfun (t : ℝ) : ℂ := (t : ℂ) * x₁ + (a : ℂ) * g (t : ℂ) / g₁ (t : ℂ)
    have hmem : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
        t ∈ Set.Ioo (0 : ℝ) 1 ∧ g₁ (t : ℂ) ≠ 0 ∧ wfun t ∈ Metric.ball (0 : ℂ) 1 :=
      Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
        (Filter.inter_mem hne_ev
          (htend.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hL))))
    obtain ⟨t, ht_ioo, ht_ne, ht_ball⟩ := hmem.exists
    have htx1_R : (t : ℂ) * x₁ ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht_ioo.1.le]
      nlinarith [ht_ioo.1, ht_ioo.2, hx₁_le, hR0]
    have htx2_R : (t : ℂ) * x₂ ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht_ioo.1.le]
      nlinarith [ht_ioo.1, ht_ioo.2, hx₂_le, hR0]
    apply (hmin _ htx1_R _ htx2_R (wfun t) (Metric.ball_subset_closedBall ht_ball)).1
    change M₁ ((t : ℂ) * x₁) ((t : ℂ) * x₂) (wfun t) = 0
    rw [hM1_eq _ _ _ ((mem_ball_zero_iff.mp htx1_R).trans hR1)
      ((mem_ball_zero_iff.mp htx2_R).trans hR1)]
    dsimp only [wfun, g, g₁] at ht_ne ⊢
    field_simp [ofReal_ne_zero.mpr ha.ne', ht_ne]; ring
  have hcontra_M2 {L : ℂ} (hL : ‖L‖ < 1)
      (hne_ev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), g₂ (t : ℂ) ≠ 0)
      (htend : Tendsto (fun t : ℝ ↦ (t : ℂ) * x₂ + (b : ℂ) * g (t : ℂ) / g₂ (t : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 L)) : False := by
    let wfun (t : ℝ) : ℂ := (t : ℂ) * x₂ + (b : ℂ) * g (t : ℂ) / g₂ (t : ℂ)
    have hmem : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
        t ∈ Set.Ioo (0 : ℝ) 1 ∧ g₂ (t : ℂ) ≠ 0 ∧ wfun t ∈ Metric.ball (0 : ℂ) 1 :=
      Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
        (Filter.inter_mem hne_ev
          (htend.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hL))))
    obtain ⟨t, ht_ioo, ht_ne, ht_ball⟩ := hmem.exists
    have htx1_R : (t : ℂ) * x₁ ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht_ioo.1.le]
      nlinarith [ht_ioo.1, ht_ioo.2, hx₁_le, hR0]
    have htx2_R : (t : ℂ) * x₂ ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht_ioo.1.le]
      nlinarith [ht_ioo.1, ht_ioo.2, hx₂_le, hR0]
    apply (hmin _ htx1_R _ htx2_R (wfun t) (Metric.ball_subset_closedBall ht_ball)).2
    change M₂ ((t : ℂ) * x₁) ((t : ℂ) * x₂) (wfun t) = 0
    rw [hM2_eq _ _ _ ((mem_ball_zero_iff.mp htx1_R).trans hR1)
      ((mem_ball_zero_iff.mp htx2_R).trans hR1)]
    dsimp only [wfun, g, g₂] at ht_ne ⊢
    field_simp [ofReal_ne_zero.mpr hb.ne', ht_ne]; ring
  have ht_to_1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  by_cases hD1 : g₁ 1 ≠ 0
  · have hg₁_cont : ContinuousAt g₁ 1 :=
      (hg₁_diff.differentiableAt (isOpen_ball.mem_nhds h1_mem)).continuousAt
    have hg_cont : ContinuousAt g 1 :=
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds h1_mem)).continuousAt
    have hne_ev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), g₁ (t : ℂ) ≠ 0 :=
      (hg₁_cont.tendsto.comp ht_to_1).eventually (isOpen_ne.mem_nhds hD1)
    have hw₀_eq : (1 : ℂ) * x₁ + (a : ℂ) * g 1 / g₁ 1 = w₀ := by
      have h1 := hM1_eq x₁ x₂ w₀ (hx₁_le.trans_lt hR1) (hx₂_le.trans_lt hR1)
      have h2 : M₁ x₁ x₂ w₀ = 0 := hM1_zero
      rw [h2] at h1; dsimp only [g, g₁] at hD1 ⊢; simp only [one_mul] at hD1 ⊢
      rw [add_div' _ _ _ hD1, div_eq_iff hD1]
      field_simp [ofReal_ne_zero.mpr ha.ne'] at h1
      linear_combination -h1
    have htend : Tendsto (fun t : ℝ ↦ (t : ℂ) * x₁ + (a : ℂ) * g (t : ℂ) / g₁ (t : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 w₀) := by
      rw [← hw₀_eq]
      exact (ht_to_1.mul_const x₁).add (((hg_cont.tendsto.comp ht_to_1).const_mul (a : ℂ)).div
        (hg₁_cont.tendsto.comp ht_to_1) hD1)
    exact hcontra_M1 (mem_ball_zero_iff.mp hw₀) hne_ev htend
  · push Not at hD1
    have hg1_zero : g 1 = 0 := by
      have h1 := hM1_eq x₁ x₂ w₀ (hx₁_le.trans_lt hR1) (hx₂_le.trans_lt hR1)
      have h2 : M₁ x₁ x₂ w₀ = 0 := hM1_zero
      rw [h2] at h1; dsimp only [g, g₁] at hD1 ⊢; simp only [one_mul] at hD1 ⊢
      rw [hD1, mul_zero, add_zero] at h1; exact h1.symm
    have hg0_ne : g 0 ≠ 0 := by
      have h := hdiag0 0 (Metric.mem_closedBall_self zero_le_one)
      simpa [g, Psi] using h
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R⁻¹) := hg_diff.analyticOnNhd isOpen_ball
    have hg_not_ev0 : ¬ g =ᶠ[𝓝 (1 : ℂ)] 0 := fun h0 ↦ hg0_ne <|
      hg_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_ball (0 : ℂ) R⁻¹).isPreconnected h1_mem h0 h0_mem
    obtain ⟨m, u, hu_an, hu1, hgu⟩ :=
      (hg_an 1 h1_mem).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hg_not_ev0
    have hgu_eq : g =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z - 1) ^ m • u z := hgu
    have hm_pos : 1 ≤ m := by
      by_contra h0; have hm0 : m = 0 := by omega
      subst hm0; have := hgu_eq.self_of_nhds; simp [hg1_zero] at this; exact hu1 this.symm
    have hfactor (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 1) :
        (Tendsto (fun t : ℂ ↦ f t / (t - 1) ^ (m - 1)) (𝓝[≠] 1) (𝓝 0)) ∨
        (∃ k < m, ∃ v : ℂ → ℂ, AnalyticAt ℂ v 1 ∧ v 1 ≠ 0 ∧
          f =ᶠ[𝓝 (1 : ℂ)] fun t ↦ (t - 1) ^ k • v t) := by
      by_cases hf0 : f =ᶠ[𝓝 (1 : ℂ)] 0
      · left; exact tendsto_const_nhds.congr' (by
          filter_upwards [nhdsWithin_le_nhds hf0] with t ht; simp [ht])
      · obtain ⟨k, v, hv_an, hv1, hfv⟩ := hf.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hf0
        by_cases hkm : k < m
        · exact Or.inr ⟨k, hkm, v, hv_an, hv1, hfv⟩
        · left
          have htend0 : Tendsto (fun t : ℂ ↦ (t - 1) ^ (k - (m - 1)) * v t) (𝓝[≠] 1) (𝓝 0) := by
            have h1 : Tendsto (fun t : ℂ ↦ (t - 1) ^ (k - (m - 1)) * v t) (𝓝 1)
                (𝓝 (((1 : ℂ) - 1) ^ (k - (m - 1)) * v 1)) :=
              (((continuousAt_id.sub continuousAt_const).pow _).mul hv_an.continuousAt).tendsto
            rw [sub_self, zero_pow (by omega), zero_mul] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          refine htend0.congr' ?_
          filter_upwards [nhdsWithin_le_nhds hfv, self_mem_nhdsWithin] with t hft ht1
          have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
          have hpow_eq : (t - 1) ^ k = (t - 1) ^ (k - (m - 1)) * (t - 1) ^ (m - 1) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [eq_div_iff (pow_ne_zero (m - 1) ht1'), hft, smul_eq_mul, hpow_eq]; ring
    have hg'_tend : Tendsto (fun t : ℂ ↦ deriv g t / (t - 1) ^ (m - 1)) (𝓝[≠] 1)
        (𝓝 ((m : ℂ) * u 1)) := by
      have hderiv_ev : deriv g =ᶠ[𝓝 (1 : ℂ)] fun t ↦
          (m : ℂ) * (t - 1) ^ (m - 1) * u t + (t - 1) ^ m * deriv u t := by
        filter_upwards [hgu_eq.eventuallyEq_nhds, hu_an.eventually_analyticAt] with t hgt hut
        rw [hgt.deriv_eq]
        have hp : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ m) ((m : ℂ) * (t - 1) ^ (m - 1)) t :=
          (((hasDerivAt_id' t).sub_const 1).pow m).congr_deriv (by ring)
        exact ((hp.fun_mul hut.differentiableAt.hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ smul_eq_mul _ _)).deriv
      have hcont_rhs : Tendsto (fun t : ℂ ↦ (m : ℂ) * u t + (t - 1) * deriv u t) (𝓝 1)
          (𝓝 ((m : ℂ) * u 1)) := by
        have hcont : ContinuousAt (fun t : ℂ ↦ (m : ℂ) * u t + (t - 1) * deriv u t) 1 :=
          (hu_an.continuousAt.const_mul (m : ℂ)).add
            ((continuousAt_id.sub continuousAt_const).mul hu_an.deriv.continuousAt)
        simpa using hcont.tendsto
      refine (hcont_rhs.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds hderiv_ev, self_mem_nhdsWithin] with t hdt ht1
      have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
      rw [hdt, show (t - 1) ^ m = (t - 1) ^ (m - 1) * (t - 1) by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]]
      field_simp [pow_ne_zero (m - 1) ht1']
    have hnot_both : ¬ (Tendsto (fun t : ℂ ↦ g₁ t / (t - 1) ^ (m - 1)) (𝓝[≠] 1) (𝓝 0) ∧
        Tendsto (fun t : ℂ ↦ g₂ t / (t - 1) ^ (m - 1)) (𝓝[≠] 1) (𝓝 0)) := by
      rintro ⟨h1, h2⟩
      have hsum : Tendsto (fun t : ℂ ↦ x₁ * (g₁ t / (t - 1) ^ (m - 1)) +
          x₂ * (g₂ t / (t - 1) ^ (m - 1))) (𝓝[≠] 1) (𝓝 0) := by
        simpa using (h1.const_mul x₁).add (h2.const_mul x₂)
      have hsum_eq : Tendsto (fun t : ℂ ↦ deriv g t / (t - 1) ^ (m - 1)) (𝓝[≠] 1) (𝓝 0) :=
        hsum.congr' (by
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h1_mem)] with t ht
          rw [(hderiv_g t ht).deriv]; ring)
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hu1 (tendsto_nhds_unique hg'_tend hsum_eq)
    have hne_ratio (f : ℂ → ℂ) (k : ℕ) (v : ℂ → ℂ) (hkm : k < m) (hv_an : AnalyticAt ℂ v 1)
        (hv1 : v 1 ≠ 0) (hfv : f =ᶠ[𝓝 (1 : ℂ)] fun t ↦ (t - 1) ^ k • v t) :
        (∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), f (t : ℂ) ≠ 0) ∧
        Tendsto (fun t : ℝ ↦ g (t : ℂ) / f (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have ht_ne1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht_to_1, by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact fun h ↦ ht.ne (ofReal_injective (by simpa using h))⟩
      have hne_c : ∀ᶠ t : ℂ in 𝓝[≠] (1 : ℂ), f t ≠ 0 := by
        filter_upwards [nhdsWithin_le_nhds hfv,
          nhdsWithin_le_nhds (hv_an.continuousAt.eventually_ne hv1),
          self_mem_nhdsWithin] with t hft hvt ht1
        rw [hft, smul_eq_mul]; exact mul_ne_zero (pow_ne_zero k (sub_ne_zero.mpr ht1)) hvt
      have htend_c : Tendsto (fun t : ℂ ↦ g t / f t) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℂ ↦ (t - 1) ^ (m - k) * (u t / v t)) (𝓝 1)
            (𝓝 (((1 : ℂ) - 1) ^ (m - k) * (u 1 / v 1))) :=
          (((continuousAt_id.sub continuousAt_const).pow _).mul
            (hu_an.continuousAt.div hv_an.continuousAt hv1)).tendsto
        rw [sub_self, zero_pow (by omega), zero_mul] at h1
        refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [nhdsWithin_le_nhds hgu_eq, nhdsWithin_le_nhds hfv,
          nhdsWithin_le_nhds (hv_an.continuousAt.eventually_ne hv1), self_mem_nhdsWithin]
          with t hgt hft hvt ht1
        have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
        have hpow_eq : (t - 1) ^ m = (t - 1) ^ (m - k) * (t - 1) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkm.le]
        rw [hgt, hft, smul_eq_mul, smul_eq_mul, hpow_eq]
        field_simp [pow_ne_zero k ht1', hvt]
      exact ⟨ht_ne1.eventually hne_c, htend_c.comp ht_ne1⟩
    rcases hfactor g₁ (hg₁_diff.analyticOnNhd isOpen_ball 1 h1_mem) with
      h1_0 | ⟨k, hkm, v, hv_an, hv1, hfv⟩
    · rcases hfactor g₂ (hg₂_diff.analyticOnNhd isOpen_ball 1 h1_mem) with
        h2_0 | ⟨k, hkm, v, hv_an, hv1, hfv⟩
      · exact hnot_both ⟨h1_0, h2_0⟩
      · obtain ⟨hne_ev, hrat⟩ := hne_ratio g₂ k v hkm hv_an hv1 hfv
        have htend : Tendsto (fun t : ℝ ↦ (t : ℂ) * x₂ + (b : ℂ) * g (t : ℂ) / g₂ (t : ℂ))
            (𝓝[<] (1 : ℝ)) (𝓝 x₂) := by
          have h := (ht_to_1.mul_const x₂).add (hrat.const_mul (b : ℂ))
          simp only [one_mul, mul_zero, add_zero] at h
          exact h.congr fun t ↦ by ring
        exact hcontra_M2 (hx₂_le.trans_lt hR1) hne_ev htend
    · obtain ⟨hne_ev, hrat⟩ := hne_ratio g₁ k v hkm hv_an hv1 hfv
      have htend : Tendsto (fun t : ℝ ↦ (t : ℂ) * x₁ + (a : ℂ) * g (t : ℂ) / g₁ (t : ℂ))
          (𝓝[<] (1 : ℝ)) (𝓝 x₁) := by
        have h := (ht_to_1.mul_const x₁).add (hrat.const_mul (a : ℂ))
        simp only [one_mul, mul_zero, add_zero] at h
        exact h.congr fun t ↦ by ring
      exact hcontra_M1 (hx₁_le.trans_lt hR1) hne_ev htend

private lemma hasDerivAt_two_pole_right {φ A : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1)) {z x₁ v₀ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hx₁ : ‖x₁‖ < 1) (hv₀ : ‖v₀‖ < 1)
    (c₀ a' b' : ℝ) :
    HasDerivAt (fun v ↦ hadamardEval φ z (fun w ↦
        (c₀ : ℂ) * w ^ (1 : ℕ) * A w * (1 - x₁ * w) ^ (-(a' : ℂ)) * (1 - v * w) ^ (-(b' : ℂ))))
      (hadamardEval φ z (fun w ↦
        (c₀ : ℂ) * (b' : ℂ) * w ^ (2 : ℕ) * A w *
          (1 - x₁ * w) ^ (-(a' : ℂ)) * (1 - v₀ * w) ^ (-((b' + 1 : ℝ) : ℂ)))) v₀ := by
  let r_sph : ℝ := (‖z‖ + 1) / 2
  have hr_sph1 : r_sph < 1 := by dsimp [r_sph]; linarith [mem_ball_zero_iff.mp hz]
  let δ : ℝ := (1 - ‖v₀‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let s : ℝ := ‖v₀‖ + δ
  have hs_lt : s < 1 := by dsimp [s, δ]; linarith
  have hsub_s : Metric.closedBall v₀ δ ⊆ Metric.closedBall (0 : ℂ) s := fun v hv ↦ by
    rw [mem_closedBall_zero_iff]; linarith [norm_sub_norm_le v v₀, mem_closedBall_iff_norm.mp hv]
  let H (v w : ℂ) : ℂ :=
    (c₀ : ℂ) * w ^ (1 : ℕ) * A w * (1 - x₁ * w) ^ (-(a' : ℂ)) * (1 - v * w) ^ (-(b' : ℂ))
  let H' (v w : ℂ) : ℂ :=
    (c₀ : ℂ) * (b' : ℂ) * w ^ (2 : ℕ) * A w *
      (1 - x₁ * w) ^ (-(a' : ℂ)) * (1 - v * w) ^ (-((b' + 1 : ℝ) : ℂ))
  have hH_diff (v : ℂ) (hv : v ∈ Metric.ball v₀ δ) :
      DifferentiableOn ℂ (H v) (Metric.ball 0 1) := by
    have hv1 : ‖v‖ < 1 :=
      (mem_closedBall_zero_iff.mp (hsub_s (Metric.ball_subset_closedBall hv))).trans_lt hs_lt
    exact ((((differentiableOn_id.pow 1).const_mul (c₀ : ℂ)).mul hA).mul
      (differentiableOn_one_sub_mul_cpow a' hx₁.le)).mul
        (differentiableOn_one_sub_mul_cpow b' hv1.le)
  have hH'_diff : DifferentiableOn ℂ (H' v₀) (Metric.ball 0 1) :=
    ((((differentiableOn_id.pow 2).const_mul ((c₀ : ℂ) * (b' : ℂ))).mul hA).mul
      (differentiableOn_one_sub_mul_cpow a' hx₁.le)).mul
        (differentiableOn_one_sub_mul_cpow (b' + 1) hv₀.le)
  have hcpow_v : ContinuousOn (fun p : ℂ × ℂ ↦ (1 - p.1 * p.2) ^ (-((b' + 1 : ℝ) : ℂ)))
      (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) := by
    have hinner : ContinuousOn (fun q : ℂ × ℂ ↦ (1 : ℂ) - q.1 * q.2)
        (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) :=
      continuousOn_const.sub (continuousOn_fst.mul continuousOn_snd)
    refine ContinuousOn.cpow_const hinner fun p hp ↦ one_sub_mem_slitPlane_of_norm_lt_one ?_
    exact TauCeti.norm_mul_lt_one _ _ ((mem_closedBall_zero_iff.mp (hsub_s hp.1)).trans_lt hs_lt)
      ((mem_sphere_zero_iff_norm.mp hp.2).le.trans hr_sph1.le)
  have hbase_ball : DifferentiableOn ℂ
      (fun w : ℂ ↦ (c₀ : ℂ) * (b' : ℂ) * w ^ (2 : ℕ) * A w * (1 - x₁ * w) ^ (-(a' : ℂ)))
      (Metric.ball 0 1) :=
    ((((differentiableOn_id.pow 2).const_mul ((c₀ : ℂ) * (b' : ℂ))).mul hA).mul
      (differentiableOn_one_sub_mul_cpow a' hx₁.le))
  have hmaps_sph : Set.MapsTo (Prod.snd : ℂ × ℂ → ℂ)
      (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) (Metric.ball 0 1) :=
    fun _ hp ↦ mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hp.2).trans_lt hr_sph1)
  have hbase_sph : ContinuousOn
      (fun p : ℂ × ℂ ↦ (c₀ : ℂ) * (b' : ℂ) * p.2 ^ (2 : ℕ) * A p.2 *
        (1 - x₁ * p.2) ^ (-(a' : ℂ)))
      (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) :=
    hbase_ball.continuousOn.comp continuousOn_snd hmaps_sph
  have hH'_cont : ContinuousOn (fun p : ℂ × ℂ ↦ H' p.1 p.2)
      (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) :=
    hbase_sph.mul hcpow_v
  have hd_pt (v : ℂ) (hv : v ∈ Metric.ball v₀ δ) (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) r_sph) :
      HasDerivAt (fun u ↦ H u w) (H' v w) v := by
    have hv1 : ‖v‖ < 1 :=
      (mem_closedBall_zero_iff.mp (hsub_s (Metric.ball_subset_closedBall hv))).trans_lt hs_lt
    have hw1 : ‖w‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp hw).le.trans hr_sph1.le
    have hsub : HasDerivAt (fun u ↦ 1 - u * w) (-w) v := by
      simpa using ((hasDerivAt_id' v).mul_const w).const_sub (1 : ℂ)
    have hd : HasDerivAt (fun u ↦ (1 - u * w) ^ (-(b' : ℂ)))
        ((b' : ℂ) * w * (1 - v * w) ^ (-((b' + 1 : ℝ) : ℂ))) v :=
      (hsub.cpow_const (one_sub_mem_slitPlane_of_norm_lt_one
        (TauCeti.norm_mul_lt_one _ _ hv1 hw1))).congr_deriv
        (by rw [show -(b' : ℂ) - 1 = -((b' + 1 : ℝ) : ℂ) by push_cast; ring]; ring)
    exact (hd.const_mul ((c₀ : ℂ) * w ^ (1 : ℕ) * A w *
      (1 - x₁ * w) ^ (-(a' : ℂ)))).congr_deriv (by dsimp only [H']; ring)
  exact hasDerivAt_hadamardEval_param hφ hφ0 hz hδ (H := H) (H' := H') hH_diff hH'_diff hH'_cont
    hd_pt

private lemma hasDerivAt_two_pole_psi_right {φ A : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1)) {z x₁ v₀ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hx₁ : ‖x₁‖ < 1) (hv₀ : ‖v₀‖ < 1) (a' b' : ℝ) :
    HasDerivAt (fun v ↦ hadamardEval φ z (fun w ↦
        A w * (1 - x₁ * w) ^ (-(a' : ℂ)) * (1 - v * w) ^ (-(b' : ℂ))))
      (hadamardEval φ z (fun w ↦
        (b' : ℂ) * w * A w *
          (1 - x₁ * w) ^ (-(a' : ℂ)) * (1 - v₀ * w) ^ (-((b' + 1 : ℝ) : ℂ)))) v₀ := by
  let r_sph : ℝ := (‖z‖ + 1) / 2
  have hr_sph1 : r_sph < 1 := by dsimp [r_sph]; linarith [mem_ball_zero_iff.mp hz]
  let δ : ℝ := (1 - ‖v₀‖) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let s : ℝ := ‖v₀‖ + δ
  have hs_lt : s < 1 := by dsimp [s, δ]; linarith
  have hsub_s : Metric.closedBall v₀ δ ⊆ Metric.closedBall (0 : ℂ) s := fun v hv ↦ by
    rw [mem_closedBall_zero_iff]; linarith [norm_sub_norm_le v v₀, mem_closedBall_iff_norm.mp hv]
  let H (v w : ℂ) : ℂ := A w * (1 - x₁ * w) ^ (-(a' : ℂ)) * (1 - v * w) ^ (-(b' : ℂ))
  let H' (v w : ℂ) : ℂ :=
    (b' : ℂ) * w * A w * (1 - x₁ * w) ^ (-(a' : ℂ)) * (1 - v * w) ^ (-((b' + 1 : ℝ) : ℂ))
  have hH_diff (v : ℂ) (hv : v ∈ Metric.ball v₀ δ) :
      DifferentiableOn ℂ (H v) (Metric.ball 0 1) := by
    have hv1 : ‖v‖ < 1 :=
      (mem_closedBall_zero_iff.mp (hsub_s (Metric.ball_subset_closedBall hv))).trans_lt hs_lt
    exact (hA.mul (differentiableOn_one_sub_mul_cpow a' hx₁.le)).mul
      (differentiableOn_one_sub_mul_cpow b' hv1.le)
  have hH'_diff : DifferentiableOn ℂ (H' v₀) (Metric.ball 0 1) :=
    (((differentiableOn_id.const_mul (b' : ℂ)).mul hA).mul
      (differentiableOn_one_sub_mul_cpow a' hx₁.le)).mul
        (differentiableOn_one_sub_mul_cpow (b' + 1) hv₀.le)
  have hcpow_v : ContinuousOn (fun p : ℂ × ℂ ↦ (1 - p.1 * p.2) ^ (-((b' + 1 : ℝ) : ℂ)))
      (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) := by
    have hinner : ContinuousOn (fun q : ℂ × ℂ ↦ (1 : ℂ) - q.1 * q.2)
        (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) :=
      continuousOn_const.sub (continuousOn_fst.mul continuousOn_snd)
    refine ContinuousOn.cpow_const hinner fun p hp ↦ one_sub_mem_slitPlane_of_norm_lt_one ?_
    exact TauCeti.norm_mul_lt_one _ _ ((mem_closedBall_zero_iff.mp (hsub_s hp.1)).trans_lt hs_lt)
      ((mem_sphere_zero_iff_norm.mp hp.2).le.trans hr_sph1.le)
  have hbase_ball : DifferentiableOn ℂ
      (fun w : ℂ ↦ (b' : ℂ) * w * A w * (1 - x₁ * w) ^ (-(a' : ℂ))) (Metric.ball 0 1) :=
    (((differentiableOn_id.const_mul (b' : ℂ)).mul hA).mul
      (differentiableOn_one_sub_mul_cpow a' hx₁.le))
  have hmaps_sph : Set.MapsTo (Prod.snd : ℂ × ℂ → ℂ)
      (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) (Metric.ball 0 1) :=
    fun _ hp ↦ mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hp.2).trans_lt hr_sph1)
  have hbase_sph : ContinuousOn
      (fun p : ℂ × ℂ ↦ (b' : ℂ) * p.2 * A p.2 * (1 - x₁ * p.2) ^ (-(a' : ℂ)))
      (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) :=
    hbase_ball.continuousOn.comp continuousOn_snd hmaps_sph
  have hH'_cont : ContinuousOn (fun p : ℂ × ℂ ↦ H' p.1 p.2)
      (Metric.closedBall v₀ δ ×ˢ Metric.sphere (0 : ℂ) r_sph) := hbase_sph.mul hcpow_v
  have hd_pt (v : ℂ) (hv : v ∈ Metric.ball v₀ δ) (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) r_sph) :
      HasDerivAt (fun u ↦ H u w) (H' v w) v := by
    have hv1 : ‖v‖ < 1 :=
      (mem_closedBall_zero_iff.mp (hsub_s (Metric.ball_subset_closedBall hv))).trans_lt hs_lt
    have hw1 : ‖w‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp hw).le.trans hr_sph1.le
    have hsub : HasDerivAt (fun u ↦ 1 - u * w) (-w) v := by
      simpa using ((hasDerivAt_id' v).mul_const w).const_sub (1 : ℂ)
    have hd : HasDerivAt (fun u ↦ (1 - u * w) ^ (-(b' : ℂ)))
        ((b' : ℂ) * w * (1 - v * w) ^ (-((b' + 1 : ℝ) : ℂ))) v :=
      (hsub.cpow_const (one_sub_mem_slitPlane_of_norm_lt_one
        (TauCeti.norm_mul_lt_one _ _ hv1 hw1))).congr_deriv
        (by rw [show -(b' : ℂ) - 1 = -((b' + 1 : ℝ) : ℂ) by push_cast; ring]; ring)
    exact (hd.const_mul (A w * (1 - x₁ * w) ^ (-(a' : ℂ)))).congr_deriv (by dsimp only [H']; ring)
  exact hasDerivAt_hadamardEval_param hφ hφ0 hz hδ (H := H) (H' := H') hH_diff hH'_diff hH'_cont
    hd_pt

private lemma darboux_pde_identity {φ A : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hA : DifferentiableOn ℂ A (Metric.ball 0 1))
    {z x₁ x₂ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hx₁ : ‖x₁‖ < 1) (hx₂ : ‖x₂‖ < 1)
    (a b : ℝ) :
    (x₁ - x₂) * hadamardEval φ z (fun w ↦
        (a : ℂ) * (b : ℂ) * w ^ (2 : ℕ) * A w *
          (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - x₂ * w) ^ (-((b + 1 : ℝ) : ℂ))) =
      (b : ℂ) * hadamardEval φ z (fun w ↦
        (a : ℂ) * w * A w *
          (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - x₂ * w) ^ (-(b : ℂ))) -
      (a : ℂ) * hadamardEval φ z (fun w ↦
        (b : ℂ) * w * A w *
          (1 - x₁ * w) ^ (-(a : ℂ)) * (1 - x₂ * w) ^ (-((b + 1 : ℝ) : ℂ))) := by
  let f1 (w : ℂ) : ℂ :=
    (a : ℂ) * w * A w * (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - x₂ * w) ^ (-(b : ℂ))
  let f2 (w : ℂ) : ℂ :=
    (b : ℂ) * w * A w * (1 - x₁ * w) ^ (-(a : ℂ)) * (1 - x₂ * w) ^ (-((b + 1 : ℝ) : ℂ))
  let fab (w : ℂ) : ℂ :=
    (a : ℂ) * (b : ℂ) * w ^ (2 : ℕ) * A w *
      (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - x₂ * w) ^ (-((b + 1 : ℝ) : ℂ))
  have hf1 : DifferentiableOn ℂ f1 (Metric.ball 0 1) :=
    (((differentiableOn_id.const_mul (a : ℂ)).mul hA).mul
      (differentiableOn_one_sub_mul_cpow (a + 1) hx₁.le)).mul
        (differentiableOn_one_sub_mul_cpow b hx₂.le)
  have hf2 : DifferentiableOn ℂ f2 (Metric.ball 0 1) :=
    (((differentiableOn_id.const_mul (b : ℂ)).mul hA).mul
      (differentiableOn_one_sub_mul_cpow a hx₁.le)).mul
        (differentiableOn_one_sub_mul_cpow (b + 1) hx₂.le)
  have hfab : DifferentiableOn ℂ fab (Metric.ball 0 1) :=
    ((((differentiableOn_id.pow 2).const_mul ((a : ℂ) * (b : ℂ))).mul hA).mul
      (differentiableOn_one_sub_mul_cpow (a + 1) hx₁.le)).mul
        (differentiableOn_one_sub_mul_cpow (b + 1) hx₂.le)
  have hsplit : Set.EqOn (fun w ↦ (x₁ - x₂) * fab w)
      (fun w ↦ (b : ℂ) * f1 w + (-(a : ℂ)) * f2 w) (Metric.ball 0 1) := fun w hw ↦ by
    dsimp only [fab, f1, f2]
    have hne1 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one
      (TauCeti.norm_mul_lt_one _ _ hx₁ (mem_ball_zero_iff.mp hw).le))
    have hne2 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one
      (TauCeti.norm_mul_lt_one _ _ hx₂ (mem_ball_zero_iff.mp hw).le))
    have hp1 : (1 - x₁ * w) ^ (-(a : ℂ)) = (1 - x₁ * w) * (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) := by
      rw [show -(a : ℂ) = 1 + (-((a + 1 : ℝ) : ℂ)) by push_cast; ring, cpow_add _ _ hne1, cpow_one]
    have hp2 : (1 - x₂ * w) ^ (-(b : ℂ)) = (1 - x₂ * w) * (1 - x₂ * w) ^ (-((b + 1 : ℝ) : ℂ)) := by
      rw [show -(b : ℂ) = 1 + (-((b + 1 : ℝ) : ℂ)) by push_cast; ring, cpow_add _ _ hne2, cpow_one]
    rw [hp1, hp2]; ring
  rw [← hadamardEval_const_mul (x₁ - x₂) hφ hfab hz, hadamardEval_congr hsplit,
    hadamardEval_add hφ (hf1.const_mul (b : ℂ)) (hf2.const_mul (-(a : ℂ))) hz,
    hadamardEval_const_mul (b : ℂ) hφ hf1 hz, hadamardEval_const_mul (-(a : ℂ)) hφ hf2 hz]
  ring

private lemma two_pole_boundary_ne_zero {φ A : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR0 : 0 < R) (hR1 : R < 1)
    (hdiag : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ w₀ ∈ Metric.closedBall (0 : ℂ) 1,
      hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) * (1 - x * w) ^ (-((a + b + 1 : ℝ) : ℂ))) ≠ 0)
    (hmin : ∀ x₁ ∈ Metric.ball (0 : ℂ) R, ∀ x₂ ∈ Metric.ball (0 : ℂ) R,
      ∀ w₀ ∈ Metric.closedBall (0 : ℂ) 1,
        hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) *
            (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - x₂ * w) ^ (-(b : ℂ))) ≠ 0 ∧
        hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) *
            (1 - x₁ * w) ^ (-(a : ℂ)) * (1 - x₂ * w) ^ (-((b + 1 : ℝ) : ℂ))) ≠ 0)
    {x₁ x₂ w₀ : ℂ} (hx₁ : x₁ ∈ Metric.closedBall (0 : ℂ) R)
    (hx₂ : x₂ ∈ Metric.closedBall (0 : ℂ) R) (hw₀ : w₀ ∈ Metric.sphere (0 : ℂ) 1) :
    hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) *
        (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - x₂ * w) ^ (-(b : ℂ))) ≠ 0 := by
  intro hM1_zero
  have hdiag0 : ∀ w' ∈ Metric.closedBall (0 : ℂ) 1,
      hadamardEval φ z (fun w ↦ A w * (1 - w' * w)) ≠ 0 := fun w' hw' ↦ by
    simpa using hdiag 0 (mem_ball_self one_pos) w' hw'
  have hstrict1 : ∀ u ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ Metric.closedBall (0 : ℂ) R,
      ∀ w' ∈ Metric.ball (0 : ℂ) 1,
        hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
            (1 - u * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - v * w) ^ (-(b : ℂ))) ≠ 0 :=
    fun u hu v hv w' hw' ↦
      two_pole_strict_ball_ne_zero hφ hφ0 hA hz ha hb hR0 hR1 hdiag0 hmin hu hv hw'
  have hmin_swap : ∀ u ∈ Metric.ball (0 : ℂ) R, ∀ v ∈ Metric.ball (0 : ℂ) R,
      ∀ w' ∈ Metric.closedBall (0 : ℂ) 1,
        hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
            (1 - u * w) ^ (-((b + 1 : ℝ) : ℂ)) * (1 - v * w) ^ (-(a : ℂ))) ≠ 0 ∧
        hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
            (1 - u * w) ^ (-(b : ℂ)) * (1 - v * w) ^ (-((a + 1 : ℝ) : ℂ))) ≠ 0 :=
    fun u hu v hv w' hw' ↦
      ⟨by simpa [mul_assoc, mul_left_comm, mul_comm] using (hmin v hv u hu w' hw').2,
       by simpa [mul_assoc, mul_left_comm, mul_comm] using (hmin v hv u hu w' hw').1⟩
  have hstrict2 : ∀ u ∈ Metric.closedBall (0 : ℂ) R, ∀ v ∈ Metric.closedBall (0 : ℂ) R,
      ∀ w' ∈ Metric.ball (0 : ℂ) 1,
        hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
            (1 - u * w) ^ (-(a : ℂ)) * (1 - v * w) ^ (-((b + 1 : ℝ) : ℂ))) ≠ 0 :=
    fun u hu v hv w' hw' ↦ by
      have h := two_pole_strict_ball_ne_zero hφ hφ0 hA hz hb ha hR0 hR1 hdiag0 hmin_swap hv hu hw'
      exact fun h0 ↦ h ((hadamardEval_congr fun w _ ↦ by ring).trans h0)
  have hx₁_le : ‖x₁‖ ≤ R := mem_closedBall_zero_iff.mp hx₁
  have hx₂_le : ‖x₂‖ ≤ R := mem_closedBall_zero_iff.mp hx₂
  have hx₁_lt1 : ‖x₁‖ < 1 := hx₁_le.trans_lt hR1
  have hx₂_lt1 : ‖x₂‖ < 1 := hx₂_le.trans_lt hR1
  have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdiag_merge : ∀ u ∈ Metric.ball (0 : ℂ) 1, ∀ w' ∈ Metric.closedBall (0 : ℂ) 1,
      hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
        (1 - u * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - u * w) ^ (-(b : ℂ))) ≠ 0 := by
    intro u hu w' hw' h0
    apply hdiag u hu w' hw'
    refine (hadamardEval_congr fun w hw ↦ ?_).trans h0
    have hne := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one
      (TauCeti.norm_mul_lt_one _ _ (mem_ball_zero_iff.mp hu) (mem_ball_zero_iff.mp hw).le))
    rw [mul_assoc (A w * (1 - w' * w)), ← cpow_add _ _ hne]
    congr 2; push_cast; ring
  have hx₁_ne_x₂ : x₁ ≠ x₂ := by
    rintro rfl
    exact hdiag_merge x₁ (mem_ball_zero_iff.mpr hx₁_lt1) w₀
      (Metric.sphere_subset_closedBall hw₀) hM1_zero
  let Psi (v : ℂ) : ℂ := hadamardEval φ z (fun w ↦ A w * (1 - x₁ * w) ^ (-(a : ℂ)) *
    (1 - v * w) ^ (-(b : ℂ)))
  let D₁ (v : ℂ) : ℂ := hadamardEval φ z (fun w ↦ (a : ℂ) * w * A w *
    (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - v * w) ^ (-(b : ℂ)))
  let D₂ (v : ℂ) : ℂ := hadamardEval φ z (fun w ↦ (b : ℂ) * w * A w *
    (1 - x₁ * w) ^ (-(a : ℂ)) * (1 - v * w) ^ (-((b + 1 : ℝ) : ℂ)))
  let Dab (v : ℂ) : ℂ := hadamardEval φ z (fun w ↦
    (a : ℂ) * (b : ℂ) * w ^ (2 : ℕ) * A w *
      (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - v * w) ^ (-((b + 1 : ℝ) : ℂ)))
  have hPsi_deriv : ∀ v ∈ Metric.ball (0 : ℂ) 1, HasDerivAt Psi (D₂ v) v := fun v hv ↦
    hasDerivAt_two_pole_psi_right hφ hφ0 hA hz hx₁_lt1 (mem_ball_zero_iff.mp hv) a b
  have hD₁_deriv : ∀ v ∈ Metric.ball (0 : ℂ) 1, HasDerivAt D₁ (Dab v) v := fun v hv ↦ by
    simpa [D₁, Dab, pow_one] using
      hasDerivAt_two_pole_right hφ hφ0 hA hz hx₁_lt1 (mem_ball_zero_iff.mp hv) a (a + 1) b
  have hPsi_diff : DifferentiableOn ℂ Psi (Metric.ball 0 1) :=
    fun v hv ↦ (hPsi_deriv v hv).differentiableAt.differentiableWithinAt
  have hD₁_diff : DifferentiableOn ℂ D₁ (Metric.ball 0 1) :=
    fun v hv ↦ (hD₁_deriv v hv).differentiableAt.differentiableWithinAt
  let N₁ (v : ℂ) : ℂ := x₁ * D₁ v + (a : ℂ) * Psi v
  have hN₁_deriv : ∀ v ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt N₁ (x₁ * Dab v + (a : ℂ) * D₂ v) v := fun v hv ↦
    ((hD₁_deriv v hv).const_mul x₁).add ((hPsi_deriv v hv).const_mul (a : ℂ))
  have hN₁_diff : DifferentiableOn ℂ N₁ (Metric.ball 0 1) :=
    fun v hv ↦ (hN₁_deriv v hv).differentiableAt.differentiableWithinAt
  have hN₁_ne_cb : ∀ v ∈ Metric.closedBall (0 : ℂ) R, N₁ v ≠ 0 := fun v hv hN0 ↦ by
    have hv_lt1 : ‖v‖ < 1 := (mem_closedBall_zero_iff.mp hv).trans_lt hR1
    have h0 := hstrict1 x₁ hx₁ v hv 0 (mem_ball_self one_pos)
    rw [two_pole_M1_eq hφ hA hz (b := b) ha hx₁_lt1 hv_lt1] at h0
    apply h0; change Psi v + (x₁ - 0) / (a : ℂ) * D₁ v = 0
    have ha_ne : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
    dsimp only [N₁] at hN0; field_simp [ha_ne]; linear_combination hN0
  have hnorm_le_cb : ∀ v ∈ Metric.closedBall (0 : ℂ) R, ‖D₁ v‖ ≤ ‖N₁ v‖ := fun v hv ↦ by
    by_contra hlt; push Not at hlt
    have hv_lt1 : ‖v‖ < 1 := (mem_closedBall_zero_iff.mp hv).trans_lt hR1
    have hD₁_ne : D₁ v ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt hlt)
    let w' : ℂ := N₁ v / D₁ v
    have hw'_ball : w' ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr hD₁_ne)]; exact hlt
    apply hstrict1 x₁ hx₁ v hv w' hw'_ball
    rw [two_pole_M1_eq hφ hA hz (b := b) ha hx₁_lt1 hv_lt1]
    change Psi v + (x₁ - w') / (a : ℂ) * D₁ v = 0
    dsimp only [w', N₁]; field_simp [ofReal_ne_zero.mpr ha.ne', hD₁_ne]; ring
  let U : Set ℂ := {v ∈ Metric.ball (0 : ℂ) 1 | N₁ v ≠ 0}
  have hU_open : IsOpen U := by
    refine Metric.isOpen_iff.mpr fun v ⟨hv_b, hv_ne⟩ ↦ ?_
    have hcont_at := hN₁_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hv_b)
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (isOpen_ball.mem_nhds hv_b)
        (hcont_at.preimage_mem_nhds (isOpen_ne.mem_nhds hv_ne)))
    exact ⟨δ, hδ, fun u hu ↦ hδsub hu⟩
  obtain ⟨R', hRR', hR'1, hsubU⟩ :
      ∃ R' : ℝ, R < R' ∧ R' < 1 ∧ Metric.ball (0 : ℂ) R' ⊆ U := by
    have hcomp_sub : Metric.closedBall (0 : ℂ) R ⊆ U := fun v hv ↦
      ⟨Metric.closedBall_subset_ball hR1 hv, hN₁_ne_cb v hv⟩
    obtain ⟨ε, hε, hthick⟩ :=
      (isCompact_closedBall (0 : ℂ) R).exists_thickening_subset_open hU_open hcomp_sub
    refine ⟨min (R + ε / 2) ((R + 1) / 2), lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith), fun v hv ↦ hthick ?_⟩
    rw [Metric.mem_thickening_iff]
    by_cases hvR : ‖v‖ ≤ R
    · exact ⟨v, mem_closedBall_zero_iff.mpr hvR, by simp [hε]⟩
    · push Not at hvR
      have hv_ne : v ≠ 0 := norm_pos_iff.mp (hR0.trans hvR)
      let u : ℂ := ((R / ‖v‖ : ℝ) : ℂ) * v
      refine ⟨u, by
        rw [mem_closedBall_zero_iff, norm_mul, norm_real,
          Real.norm_of_nonneg (div_nonneg hR0.le (norm_nonneg v)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)], ?_⟩
      have hsub : v - u = ((1 - R / ‖v‖ : ℝ) : ℂ) * v := by dsimp [u]; push_cast; ring
      rw [dist_eq_norm, hsub, norm_mul, norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (hR0.trans hvR)).mpr hvR.le))]
      have h1 : (1 - R / ‖v‖) * ‖v‖ = ‖v‖ - R := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne)]
      have hv_lt : ‖v‖ < R + ε / 2 := (mem_ball_zero_iff.mp hv).trans_le (min_le_left _ _)
      linarith
  let h (v : ℂ) : ℂ := w₀ * D₁ v / N₁ v
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 R') :=
    ((hD₁_diff.mono (Metric.ball_subset_ball hR'1.le)).const_mul w₀).div
      (hN₁_diff.mono (Metric.ball_subset_ball hR'1.le)) fun v hv ↦ (hsubU hv).2
  have hh_le : ∀ v ∈ Metric.closedBall (0 : ℂ) R, ‖h v‖ ≤ 1 := fun v hv ↦ by
    dsimp only [h]; rw [norm_div, norm_mul, hw₀_norm, one_mul]
    exact (div_le_one (norm_pos_iff.mpr (hN₁_ne_cb v hv))).mpr (hnorm_le_cb v hv)
  have hN₁_eq_w₀ : N₁ x₂ = w₀ * D₁ x₂ := by
    have h1 := two_pole_M1_eq hφ hA hz (b := b) (w' := w₀) ha hx₁_lt1 hx₂_lt1
    rw [hM1_zero] at h1
    change 0 = Psi x₂ + (x₁ - w₀) / (a : ℂ) * D₁ x₂ at h1
    dsimp only [N₁]
    field_simp [ofReal_ne_zero.mpr ha.ne'] at h1
    linear_combination -h1
  have hh_x₂ : h x₂ = 1 := by
    dsimp only [h]; rw [hN₁_eq_w₀, div_self (hN₁_eq_w₀ ▸ hN₁_ne_cb x₂ hx₂)]
  have hh_x₁_ne : h x₁ ≠ 1 := fun hh1 ↦ by
    have hN1_eq : w₀ * D₁ x₁ = N₁ x₁ := (div_eq_one_iff_eq (hN₁_ne_cb x₁ hx₁)).mp hh1
    apply hdiag_merge x₁ (mem_ball_zero_iff.mpr hx₁_lt1) w₀
      (Metric.sphere_subset_closedBall hw₀)
    rw [two_pole_M1_eq hφ hA hz (b := b) (w' := w₀) ha hx₁_lt1 hx₁_lt1]
    change Psi x₁ + (x₁ - w₀) / (a : ℂ) * D₁ x₁ = 0
    dsimp only [N₁] at hN1_eq; field_simp [ofReal_ne_zero.mpr ha.ne']
    linear_combination -hN1_eq
  have hh_not_max : ∀ v₀ ∈ Metric.ball (0 : ℂ) R, ‖h v₀‖ < 1 := fun v₀ hv₀ ↦ by
    by_contra hge; push Not at hge
    have hv₀_norm : ‖h v₀‖ = 1 :=
      le_antisymm (hh_le v₀ (Metric.ball_subset_closedBall hv₀)) hge
    have hismax : IsMaxOn (norm ∘ h) (Metric.ball 0 R) v₀ := fun v hv ↦ by
      simp only [Function.comp_apply, hv₀_norm]
      exact hh_le v (Metric.ball_subset_closedBall hv)
    have hconst := Complex.eq_const_of_exists_max (hh_diff.mono (Metric.ball_subset_ball hRR'.le))
      hv₀ hismax
    have hev : h =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ h v₀ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR0)) fun v hv ↦ hconst hv
    have heq_R' := (hh_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (convex_ball (0 : ℂ) R').isPreconnected
      (mem_ball_self (hR0.trans hRR')) hev
    have hx₁_R' : x₁ ∈ Metric.ball (0 : ℂ) R' := mem_ball_zero_iff.mpr (hx₁_le.trans_lt hRR')
    have hx₂_R' : x₂ ∈ Metric.ball (0 : ℂ) R' := mem_ball_zero_iff.mpr (hx₂_le.trans_lt hRR')
    exact hh_x₁_ne ((heq_R' hx₁_R').trans ((heq_R' hx₂_R').symm.trans hh_x₂))
  have hh0_lt : ‖h 0‖ < 1 := hh_not_max 0 (mem_ball_self hR0)
  have hx₂_norm_R : ‖x₂‖ = R := by
    by_contra hne_R
    have hlt := hh_not_max x₂ (mem_ball_zero_iff.mpr (lt_of_le_of_ne hx₂_le hne_R))
    rw [hh_x₂, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hx₂_ne_zero : x₂ ≠ 0 := norm_pos_iff.mp (hx₂_norm_R.symm ▸ hR0)
  obtain ⟨k', hk'_pos, hk'_eq⟩ :=
    jacks_boundary_deriv_pos hR0 hRR' hh_diff hh_le hx₂_norm_R hh_x₂ hh0_lt
  have hx₂_mem_R' : x₂ ∈ Metric.ball (0 : ℂ) R' := by
    rw [mem_ball_zero_iff, hx₂_norm_R]; exact hRR'
  have hx₂_mem_1 : x₂ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hx₂_lt1
  have hD₁_x₂_ne : D₁ x₂ ≠ 0 :=
    fun h0 ↦ hN₁_ne_cb x₂ hx₂ (by rw [hN₁_eq_w₀, h0, mul_zero])
  have hh_deriv_x₂ : deriv h x₂ =
      ((a : ℂ) * (Psi x₂ * Dab x₂ - D₁ x₂ * D₂ x₂)) / (w₀ * D₁ x₂ ^ 2) := by
    have hd_num := (hD₁_deriv x₂ hx₂_mem_1).const_mul w₀
    have hd_den := hN₁_deriv x₂ hx₂_mem_1
    have hd_div := (hd_num.fun_div hd_den (hN₁_ne_cb x₂ hx₂)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₂_mem_R') fun v _ ↦ rfl)
    rw [hd_div.deriv, hN₁_eq_w₀]
    have hnum_alg : w₀ * Dab x₂ * (w₀ * D₁ x₂) - w₀ * D₁ x₂ * (x₁ * Dab x₂ + (a : ℂ) * D₂ x₂) =
        w₀ * ((a : ℂ) * (Psi x₂ * Dab x₂ - D₁ x₂ * D₂ x₂)) := by
      have hN_def : w₀ * D₁ x₂ = x₁ * D₁ x₂ + (a : ℂ) * Psi x₂ := hN₁_eq_w₀.symm
      linear_combination w₀ * Dab x₂ * hN_def
    rw [hnum_alg]; field_simp [hw₀_ne, hD₁_x₂_ne]
  have hpde := darboux_pde_identity hφ hA hz hx₁_lt1 hx₂_lt1 a b
  change (x₁ - x₂) * Dab x₂ = (b : ℂ) * D₁ x₂ - (a : ℂ) * D₂ x₂ at hpde
  have hPsi_eq : (a : ℂ) * Psi x₂ = (w₀ - x₁) * D₁ x₂ := by
    dsimp only [N₁] at hN₁_eq_w₀; linear_combination hN₁_eq_w₀
  let u_var : ℂ := x₁ / x₂
  let z₂_var : ℂ := x₂ / w₀
  have hu_le : ‖u_var‖ ≤ 1 := by
    rw [norm_div, hx₂_norm_R, div_le_one hR0]; exact hx₁_le
  have hu_ne1 : u_var ≠ 1 :=
    fun hu1 ↦ hx₁_ne_x₂ ((div_eq_one_iff_eq hx₂_ne_zero).mp hu1)
  have hz₂_lt1 : ‖z₂_var‖ < 1 := by rw [norm_div, hw₀_norm, div_one]; exact hx₂_lt1
  have hnum_id : (x₁ - x₂) * ((a : ℂ) * (Psi x₂ * Dab x₂ - D₁ x₂ * D₂ x₂)) =
      D₁ x₂ * ((b : ℂ) * (w₀ - x₁) * D₁ x₂ - (a : ℂ) * (w₀ - x₂) * D₂ x₂) := by
    linear_combination (a : ℂ) * Psi x₂ * hpde + ((b : ℂ) * D₁ x₂ - (a : ℂ) * D₂ x₂) * hPsi_eq
  have hmul_deriv : (x₁ - x₂) * (w₀ * D₁ x₂ ^ 2) * (x₂ * deriv h x₂) =
      x₂ * D₁ x₂ * ((b : ℂ) * (w₀ - x₁) * D₁ x₂ - (a : ℂ) * (w₀ - x₂) * D₂ x₂) := by
    rw [hh_deriv_x₂]
    have hcancel : (w₀ * D₁ x₂ ^ 2) * (((a : ℂ) * (Psi x₂ * Dab x₂ - D₁ x₂ * D₂ x₂)) /
        (w₀ * D₁ x₂ ^ 2)) = (a : ℂ) * (Psi x₂ * Dab x₂ - D₁ x₂ * D₂ x₂) :=
      mul_div_cancel₀ _ (mul_ne_zero hw₀_ne (pow_ne_zero 2 hD₁_x₂_ne))
    linear_combination x₂ * ((x₁ - x₂) * hcancel + hnum_id)
  rw [hk'_eq] at hmul_deriv
  have hstep1 : (x₁ - x₂) * w₀ * (k' : ℂ) * D₁ x₂ =
      x₂ * ((b : ℂ) * (w₀ - x₁) * D₁ x₂ - (a : ℂ) * (w₀ - x₂) * D₂ x₂) :=
    mul_right_cancel₀ hD₁_x₂_ne (by linear_combination hmul_deriv)
  have hb_ne : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  by_cases hD₂ : D₂ x₂ = 0
  · rw [hD₂, mul_zero, sub_zero] at hstep1
    have hcancel_D₁ : (x₁ - x₂) * w₀ * (k' : ℂ) = x₂ * (b : ℂ) * (w₀ - x₁) :=
      mul_right_cancel₀ hD₁_x₂_ne (by linear_combination hstep1)
    refine darboux_endgame_false (t := k' / b) (η₂ := 0) (div_pos hk'_pos hb) hu_le hu_ne1
      hz₂_lt1 (by simp) ?_
    dsimp only [u_var, z₂_var]; push_cast
    field_simp [hb_ne, hx₂_ne_zero, hw₀_ne]
    linear_combination -hcancel_D₁
  · let w₂ : ℂ := x₂ + (b : ℂ) * Psi x₂ / D₂ x₂
    have hw₂_ge1 : 1 ≤ ‖w₂‖ := by
      by_contra hlt; push Not at hlt
      apply hstrict2 x₁ hx₁ x₂ hx₂ w₂ (mem_ball_zero_iff.mpr hlt)
      rw [two_pole_M2_eq hφ hA hz (a := a) hb hx₁_lt1 hx₂_lt1]
      change Psi x₂ + (x₂ - w₂) / (b : ℂ) * D₂ x₂ = 0
      dsimp only [w₂]; field_simp [hb_ne, hD₂]; ring
    have hw₂_ne : w₂ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw₂_ge1)
    let η₂ : ℂ := w₀ / w₂
    have hη₂_le1 : ‖η₂‖ ≤ 1 := by
      rw [norm_div, hw₀_norm, div_le_one (zero_lt_one.trans_le hw₂_ge1)]; exact hw₂_ge1
    have hD₂_rel : (a : ℂ) * (w₂ - x₂) * D₂ x₂ = (b : ℂ) * (w₀ - x₁) * D₁ x₂ := by
      have h1 : (w₂ - x₂) * D₂ x₂ = (b : ℂ) * Psi x₂ := by
        dsimp only [w₂]; field_simp [hD₂]; ring
      linear_combination (a : ℂ) * h1 + (b : ℂ) * hPsi_eq
    have hcomb : (w₂ - x₂) * ((x₁ - x₂) * w₀ * (k' : ℂ) * D₁ x₂) =
        x₂ * (b : ℂ) * (w₀ - x₁) * (w₂ - w₀) * D₁ x₂ := by
      linear_combination (w₂ - x₂) * hstep1 - x₂ * (w₀ - x₂) * hD₂_rel
    have hcancel_D₁ : (w₂ - x₂) * (x₁ - x₂) * w₀ * (k' : ℂ) =
        x₂ * (b : ℂ) * (w₀ - x₁) * (w₂ - w₀) :=
      mul_right_cancel₀ hD₁_x₂_ne (by linear_combination hcomb)
    refine darboux_endgame_false (t := k' / b) (η₂ := η₂) (div_pos hk'_pos hb) hu_le hu_ne1
      hz₂_lt1 hη₂_le1 ?_
    dsimp only [u_var, z₂_var, η₂]; push_cast
    field_simp [hb_ne, hx₂_ne_zero, hw₀_ne, hw₂_ne]
    linear_combination -hcancel_D₁

/-- **Ruscheweyh's two-pole merging lemma**: if `A` is holomorphic on `Metric.ball (0 : ℂ) 1` and
the merged single-pole functional
`hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) * (1 - x * w) ^ (-(a + b + 1)))` is nowhere zero for
`x ∈ Metric.ball 0 1` and `w₀ ∈ Metric.closedBall 0 1`, then the split two-pole functional
`hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) * (1 - x₁ * w) ^ (-(a + 1)) * (1 - x₂ * w) ^ (-b))`
is also nowhere zero for all `x₁, x₂ ∈ Metric.ball 0 1` and `w₀ ∈ Metric.closedBall 0 1`. -/
theorem hadamardEval_two_pole_ne_zero {φ A : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    (hA : DifferentiableOn ℂ A (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdiag : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ w₀ ∈ Metric.closedBall (0 : ℂ) 1,
      hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) * (1 - x * w) ^ (-((a + b + 1 : ℝ) : ℂ))) ≠ 0)
    {x₁ x₂ w₀ : ℂ} (hx₁ : x₁ ∈ Metric.ball (0 : ℂ) 1) (hx₂ : x₂ ∈ Metric.ball (0 : ℂ) 1)
    (hw₀ : w₀ ∈ Metric.closedBall (0 : ℂ) 1) :
    hadamardEval φ z (fun w ↦ A w * (1 - w₀ * w) *
        (1 - x₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - x₂ * w) ^ (-(b : ℂ))) ≠ 0 := by
  intro hzero
  let M₁ (u₁ u₂ w' : ℂ) : ℂ := hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
    (1 - u₁ * w) ^ (-((a + 1 : ℝ) : ℂ)) * (1 - u₂ * w) ^ (-(b : ℂ)))
  let M₂ (u₁ u₂ w' : ℂ) : ℂ := hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
    (1 - u₁ * w) ^ (-(a : ℂ)) * (1 - u₂ * w) ^ (-((b + 1 : ℝ) : ℂ)))
  have hdiag0 : ∀ w' ∈ Metric.closedBall (0 : ℂ) 1,
      hadamardEval φ z (fun w ↦ A w * (1 - w' * w)) ≠ 0 := fun w' hw' ↦ by
    simpa using hdiag 0 (mem_ball_self one_pos) w' hw'
  let R₀ : ℝ := max ‖x₁‖ ‖x₂‖
  have hR₀_lt1 : R₀ < 1 := max_lt (mem_ball_zero_iff.mp hx₁) (mem_ball_zero_iff.mp hx₂)
  let K : Set ((ℂ × ℂ) × ℂ) :=
    (Metric.closedBall (0 : ℂ) R₀ ×ˢ Metric.closedBall (0 : ℂ) R₀) ×ˢ
      Metric.closedBall (0 : ℂ) 1
  have hK_comp : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R₀).prod (isCompact_closedBall (0 : ℂ) R₀)).prod
      (isCompact_closedBall (0 : ℂ) 1)
  have hcont_M (c₁ c₂ : ℝ) : ContinuousOn
      (fun p : (ℂ × ℂ) × ℂ ↦ hadamardEval φ z (fun w ↦ A w * (1 - p.2 * w) *
        (1 - p.1.1 * w) ^ (-(c₁ : ℂ)) * (1 - p.1.2 * w) ^ (-(c₂ : ℂ)))) K := by
    let r : ℝ := (‖z‖ + 1) / 2
    have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
    refine continuousOn_hadamardEval_compact hφ hφ0 hz hK_comp (fun p hp ↦ ?_) ?_
    · have hp1 : ‖p.1.1‖ ≤ 1 := (mem_closedBall_zero_iff.mp hp.1.1).trans hR₀_lt1.le
      have hp2 : ‖p.1.2‖ ≤ 1 := (mem_closedBall_zero_iff.mp hp.1.2).trans hR₀_lt1.le
      exact ((hA.mul ((differentiableOn_const 1).sub (differentiableOn_id.const_mul p.2))).mul
        (differentiableOn_one_sub_mul_cpow c₁ hp1)).mul
          (differentiableOn_one_sub_mul_cpow c₂ hp2)
    · have hA_sp : ContinuousOn (fun q : ((ℂ × ℂ) × ℂ) × ℂ ↦ A q.2)
          (K ×ˢ Metric.sphere (0 : ℂ) r) :=
        hA.continuousOn.comp continuousOn_snd fun q hq ↦ by
          rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hq.2]; exact hr1
      have hlin_sp : ContinuousOn (fun q : ((ℂ × ℂ) × ℂ) × ℂ ↦ 1 - q.1.2 * q.2)
          (K ×ˢ Metric.sphere (0 : ℂ) r) :=
        continuousOn_const.sub ((continuous_snd.comp continuous_fst).continuousOn.mul
          continuousOn_snd)
      have hcpow_sp (sel : ((ℂ × ℂ) × ℂ) → ℂ) (hsel : Continuous sel)
          (hsel_le : ∀ p ∈ K, ‖sel p‖ < 1) (γ : ℝ) :
          ContinuousOn (fun q : ((ℂ × ℂ) × ℂ) × ℂ ↦ (1 - sel q.1 * q.2) ^ (-(γ : ℂ)))
            (K ×ˢ Metric.sphere (0 : ℂ) r) := by
        have hbase : ContinuousOn (fun q : ((ℂ × ℂ) × ℂ) × ℂ ↦ 1 - sel q.1 * q.2)
            (K ×ˢ Metric.sphere (0 : ℂ) r) :=
          continuousOn_const.sub ((hsel.comp continuous_fst).continuousOn.mul continuousOn_snd)
        refine ContinuousOn.cpow_const hbase fun q hq ↦ one_sub_mem_slitPlane_of_norm_lt_one ?_
        exact TauCeti.norm_mul_lt_one _ _ (hsel_le q.1 hq.1)
          ((mem_sphere_zero_iff_norm.mp hq.2).trans_le hr1.le)
      exact ((hA_sp.mul hlin_sp).mul
        (hcpow_sp (fun p ↦ p.1.1) (continuous_fst.comp continuous_fst)
          (fun p hp ↦ (mem_closedBall_zero_iff.mp hp.1.1).trans_lt hR₀_lt1) c₁)).mul
        (hcpow_sp (fun p ↦ p.1.2) (continuous_snd.comp continuous_fst)
          (fun p hp ↦ (mem_closedBall_zero_iff.mp hp.1.2).trans_lt hR₀_lt1) c₂)
  have hM₁_cont : ContinuousOn (fun p : (ℂ × ℂ) × ℂ ↦ M₁ p.1.1 p.1.2 p.2) K :=
    hcont_M (a + 1) b
  have hM₂_cont : ContinuousOn (fun p : (ℂ × ℂ) × ℂ ↦ M₂ p.1.1 p.1.2 p.2) K :=
    hcont_M a (b + 1)
  let Z : Set ((ℂ × ℂ) × ℂ) := {p ∈ K | M₁ p.1.1 p.1.2 p.2 = 0 ∨ M₂ p.1.1 p.1.2 p.2 = 0}
  have hZ_comp : IsCompact Z := by
    let gZ : ((ℂ × ℂ) × ℂ) → ℝ := fun p ↦ ‖M₁ p.1.1 p.1.2 p.2‖ * ‖M₂ p.1.1 p.1.2 p.2‖
    have hgZ_cont : ContinuousOn gZ K :=
      (continuous_norm.comp_continuousOn hM₁_cont).mul
        (continuous_norm.comp_continuousOn hM₂_cont)
    have hZ_eq : Z = K ∩ gZ ⁻¹' {(0 : ℝ)} := by
      ext p; simp only [Z, gZ, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, mul_eq_zero, norm_eq_zero]
    rw [hZ_eq]
    exact hK_comp.of_isClosed_subset
      (hgZ_cont.preimage_isClosed_of_isClosed hK_comp.isClosed isClosed_singleton) inter_subset_left
  have hp₀_mem : ((x₁, x₂), w₀) ∈ Z :=
    ⟨⟨⟨mem_closedBall_zero_iff.mpr (le_max_left _ _),
       mem_closedBall_zero_iff.mpr (le_max_right _ _)⟩, hw₀⟩, Or.inl hzero⟩
  let rad (p : (ℂ × ℂ) × ℂ) : ℝ := max ‖p.1.1‖ ‖p.1.2‖
  have hrad_cont : Continuous rad :=
    (continuous_norm.comp (continuous_fst.comp continuous_fst)).max
      (continuous_norm.comp (continuous_snd.comp continuous_fst))
  obtain ⟨p, hpZ, hp_min⟩ := hZ_comp.exists_isMinOn ⟨((x₁, x₂), w₀), hp₀_mem⟩ hrad_cont.continuousOn
  let R : ℝ := rad p
  have hR_le_R₀ : R ≤ R₀ :=
    max_le (mem_closedBall_zero_iff.mp hpZ.1.1.1) (mem_closedBall_zero_iff.mp hpZ.1.1.2)
  have hR_lt1 : R < 1 := hR_le_R₀.trans_lt hR₀_lt1
  have hR_pos : 0 < R := by
    refine lt_of_le_of_ne (le_max_of_le_left (norm_nonneg p.1.1)) fun h0 ↦ ?_
    have hp1_0 : p.1.1 = 0 := norm_le_zero_iff.mp ((le_max_left _ _).trans h0.symm.le)
    have hp2_0 : p.1.2 = 0 := norm_le_zero_iff.mp ((le_max_right _ _).trans h0.symm.le)
    rcases hpZ.2 with h1 | h2
    · exact hdiag0 p.2 hpZ.1.2 (by simpa [M₁, hp1_0, hp2_0] using h1)
    · exact hdiag0 p.2 hpZ.1.2 (by simpa [M₂, hp1_0, hp2_0] using h2)
  have hmin : ∀ u₁ ∈ Metric.ball (0 : ℂ) R, ∀ u₂ ∈ Metric.ball (0 : ℂ) R,
      ∀ w' ∈ Metric.closedBall (0 : ℂ) 1, M₁ u₁ u₂ w' ≠ 0 ∧ M₂ u₁ u₂ w' ≠ 0 := by
    intro u₁ hu₁ u₂ hu₂ w' hw'
    have hlt_R : max ‖u₁‖ ‖u₂‖ < R := max_lt (mem_ball_zero_iff.mp hu₁) (mem_ball_zero_iff.mp hu₂)
    have hu_K : ((u₁, u₂), w') ∈ K :=
      ⟨⟨mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (hlt_R.le.trans hR_le_R₀)),
        mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans (hlt_R.le.trans hR_le_R₀))⟩, hw'⟩
    constructor
    · exact fun h0 ↦ hlt_R.not_ge (hp_min ⟨hu_K, Or.inl h0⟩)
    · exact fun h0 ↦ hlt_R.not_ge (hp_min ⟨hu_K, Or.inr h0⟩)
  have hu₁_cb : p.1.1 ∈ Metric.closedBall (0 : ℂ) R :=
    mem_closedBall_zero_iff.mpr (le_max_left _ _)
  have hu₂_cb : p.1.2 ∈ Metric.closedBall (0 : ℂ) R :=
    mem_closedBall_zero_iff.mpr (le_max_right _ _)
  have hw_le : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.mp hpZ.1.2
  rcases hpZ.2 with h1 | h2
  · by_cases hw_lt : ‖p.2‖ < 1
    · exact two_pole_strict_ball_ne_zero hφ hφ0 hA hz ha hb hR_pos hR_lt1 hdiag0 hmin
        hu₁_cb hu₂_cb (mem_ball_zero_iff.mpr hw_lt) h1
    · exact two_pole_boundary_ne_zero hφ hφ0 hA hz ha hb hR_pos hR_lt1 hdiag hmin
        hu₁_cb hu₂_cb (mem_sphere_zero_iff_norm.mpr (le_antisymm hw_le (not_lt.mp hw_lt))) h1
  · have hdiag_swap : ∀ x ∈ Metric.ball (0 : ℂ) 1, ∀ w' ∈ Metric.closedBall (0 : ℂ) 1,
        hadamardEval φ z (fun w ↦ A w * (1 - w' * w) * (1 - x * w) ^ (-((b + a + 1 : ℝ) : ℂ))) ≠
          0 := by
      intro x hx w' hw'
      rw [show b + a + 1 = a + b + 1 by ring]; exact hdiag x hx w' hw'
    have hmin_swap : ∀ u₁ ∈ Metric.ball (0 : ℂ) R, ∀ u₂ ∈ Metric.ball (0 : ℂ) R,
        ∀ w' ∈ Metric.closedBall (0 : ℂ) 1,
          hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
              (1 - u₁ * w) ^ (-((b + 1 : ℝ) : ℂ)) * (1 - u₂ * w) ^ (-(a : ℂ))) ≠ 0 ∧
          hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
              (1 - u₁ * w) ^ (-(b : ℂ)) * (1 - u₂ * w) ^ (-((a + 1 : ℝ) : ℂ))) ≠ 0 :=
      fun u₁ hu₁ u₂ hu₂ w' hw' ↦
        ⟨fun h0 ↦ (hmin u₂ hu₂ u₁ hu₁ w' hw').2 ((hadamardEval_congr fun w _ ↦ by ring).trans h0),
         fun h0 ↦ (hmin u₂ hu₂ u₁ hu₁ w' hw').1 ((hadamardEval_congr fun w _ ↦ by ring).trans h0)⟩
    have h2_swap : hadamardEval φ z (fun w ↦ A w * (1 - p.2 * w) *
        (1 - p.1.2 * w) ^ (-((b + 1 : ℝ) : ℂ)) * (1 - p.1.1 * w) ^ (-(a : ℂ))) = 0 :=
      (hadamardEval_congr fun w _ ↦ by ring).trans h2
    by_cases hw_lt : ‖p.2‖ < 1
    · exact two_pole_strict_ball_ne_zero hφ hφ0 hA hz hb ha hR_pos hR_lt1 hdiag0 hmin_swap
        hu₂_cb hu₁_cb (mem_ball_zero_iff.mpr hw_lt) h2_swap
    · exact two_pole_boundary_ne_zero hφ hφ0 hA hz hb ha hR_pos hR_lt1 hdiag_swap hmin_swap
        hu₂_cb hu₁_cb (mem_sphere_zero_iff_norm.mpr (le_antisymm hw_le (not_lt.mp hw_lt))) h2_swap

/-- Multi-pole induction for `Complex.IsPrestarlikeOfOrder`: for `c > 0`,
`φ ∈ Complex.IsPrestarlikeOfOrder (1 - c / 2)`, `z ∈ Metric.ball 0 1`, `w₀ ∈ Metric.closedBall 0 1`,
poles `x₀ ∈ Metric.ball 0 1` and `x : Fin m → ℂ` in `Metric.ball 0 1`, and positive weights
`a₀ > 0` and `a : Fin m → ℝ` (`∀ i, 0 < a i`) satisfying `a₀ + ∑ i, a i = c`, the Hadamard
functional on `(1 - w₀ * w) * (1 - x₀ * w) ^ (-(a₀ + 1)) * ∏ i, (1 - x i * w) ^ (-a i)` is
nonvanishing. -/
theorem IsPrestarlikeOfOrder.hadamardEval_finprod_pole_ne_zero {c : ℝ} {φ : ℂ → ℂ}
    (hφ : IsPrestarlikeOfOrder (1 - c / 2) φ) {m : ℕ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (hsum : a₀ + ∑ i, a i = c)
    {x₀ : ℂ} (hx₀ : x₀ ∈ Metric.ball (0 : ℂ) 1)
    {x : Fin m → ℂ} (hx : ∀ i, x i ∈ Metric.ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.closedBall (0 : ℂ) 1) :
    hadamardEval φ z (fun w ↦ (1 - w₀ * w) * (1 - x₀ * w) ^ (-((a₀ + 1 : ℝ) : ℂ)) *
      ∏ i : Fin m, (1 - x i * w) ^ (-(a i : ℂ))) ≠ 0 := by
  induction m generalizing a₀ x₀ w₀ with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum
    subst hsum
    simpa [Finset.prod_empty, mul_one] using
      hφ.hadamardEval_single_pole_ne_zero ha₀ hz hx₀ hw₀
  | succ m ih =>
    let A (w : ℂ) : ℂ := ∏ i : Fin m, (1 - x i.succ * w) ^ (-(a i.succ : ℂ))
    have hA_diff : DifferentiableOn ℂ A (Metric.ball 0 1) := by
      dsimp only [A]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction with
      | empty => simp [differentiableOn_const]
      | insert i s hi ihs =>
        have hmul : DifferentiableOn ℂ (fun w ↦ (1 - x i.succ * w) ^ (-(a i.succ : ℂ)) *
            ∏ j ∈ s, (1 - x j.succ * w) ^ (-(a j.succ : ℂ))) (Metric.ball 0 1) :=
          (differentiableOn_one_sub_mul_cpow (a i.succ)
            (mem_ball_zero_iff.mp (hx i.succ)).le).mul ihs
        exact hmul.congr fun w _ ↦ by rw [Finset.prod_insert hi]
    have hsum' : (a₀ + a 0) + ∑ i : Fin m, a i.succ = c := by
      rw [Fin.sum_univ_succ] at hsum; linarith
    have hdiag : ∀ u ∈ Metric.ball (0 : ℂ) 1, ∀ w' ∈ Metric.closedBall (0 : ℂ) 1,
        hadamardEval φ z (fun w ↦ A w * (1 - w' * w) *
          (1 - u * w) ^ (-((a₀ + a 0 + 1 : ℝ) : ℂ))) ≠ 0 := by
      intro u hu w' hw'
      have h1 := ih (add_pos ha₀ (ha 0)) (fun i ↦ ha i.succ) hsum' hu (fun i ↦ hx i.succ) hw'
      exact fun h0 ↦ h1 ((hadamardEval_congr fun w _ ↦ by dsimp only [A]; ring).trans h0)
    have h2 := hadamardEval_two_pole_ne_zero hφ.1.1 hφ.1.2.1 hA_diff hz ha₀ (ha 0) hdiag
      hx₀ (hx 0) hw₀
    refine fun h0 ↦ h2 ((hadamardEval_congr fun w _ ↦ ?_).trans h0)
    rw [Fin.prod_univ_succ]
    dsimp only [A]; ring

end TwoPoleMerging

end Complex

end
