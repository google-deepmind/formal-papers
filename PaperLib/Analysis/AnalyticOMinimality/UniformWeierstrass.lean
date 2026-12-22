/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import TauCeti.Analysis.Analytic.Germ

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Analytic.SingularDirection
import TauCeti.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod

/-!
# Uniform Sup-Norm Submodule Division for Holomorphic Germs

Proves the uniform sup-norm submodule division theorem (`Real.exists_uniform_submodule_division`)
for submodules of `(Fin d → TauCeti.analyticGerms ℂ (0 : Fin n → ℂ))`, by induction on the
dimension `n` and rank `d` using Cauchy-integral Weierstrass division with explicit sup-norm
bounds.

## Main declarations

* `Real.exists_uniform_submodule_division`: every submodule of `d`-tuples of holomorphic germs
  at `0 ∈ ℂⁿ` admits finitely many holomorphic generators with uniform sup-norm division bounds on
  a common polydisc neighborhood of `0`.
-/

public section

namespace Real

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators

section UniformWeierstrass

/-- Polynomial difference kernel coefficients for Weierstrass division by `monicOfCoeff c`. -/
private def divKernelCoeff {d : ℕ} (c : Fin d → ℂ) (k : Fin d) (ζ : ℂ) : ℂ :=
  ζ ^ (d - 1 - (k : ℕ)) +
    ∑ i : Fin d, if (k : ℕ) < (i : ℕ) then c i * ζ ^ ((i : ℕ) - 1 - (k : ℕ)) else 0

private theorem analyticAt_divKernelCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {c : Fin d → E → ℂ} {x₀ : E} (hc : ∀ i, AnalyticAt ℂ (c i) x₀) (k : Fin d) (ζ : ℂ) :
    AnalyticAt ℂ (fun q : E × ℂ ↦ divKernelCoeff (fun i ↦ c i q.1) k q.2) (x₀, ζ) := by
  simp only [divKernelCoeff]
  refine (analyticAt_snd.fun_pow _).fun_add (Finset.analyticAt_fun_sum _ fun i _ ↦ ?_)
  split_ifs
  · exact ((hc i).comp_of_eq analyticAt_fst rfl).fun_mul (analyticAt_snd.fun_pow _)
  · exact analyticAt_const

private theorem sub_mul_sum_divKernelCoeff {d : ℕ} (c : Fin d → ℂ) (ζ w : ℂ) :
    (ζ - w) * ∑ k : Fin d, divKernelCoeff c k ζ * w ^ (k : ℕ) =
      (TauCeti.Polynomial.monicOfCoeff c).eval ζ -
        (TauCeti.Polynomial.monicOfCoeff c).eval w := by
  have hpow {n : ℕ} (hn : n ≤ d) :
      (ζ - w) * ∑ k : Fin d,
        (if (k : ℕ) < n then ζ ^ (n - 1 - (k : ℕ)) else 0) * w ^ (k : ℕ) =
          ζ ^ n - w ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k < n then ζ ^ (n - 1 - k) else 0) * w ^ k) d,
      ← Finset.sum_subset (Finset.range_mono hn) fun k _ hkn ↦ by
        simp [Finset.mem_range.not.1 hkn],
      Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_left (Finset.mem_range.1 hk), mul_comm]]
    linear_combination -(geom_sum₂_mul w ζ n)
  have hlower : (ζ - w) * ∑ k : Fin d,
      (∑ i : Fin d, if (k : ℕ) < (i : ℕ) then c i * ζ ^ ((i : ℕ) - 1 - (k : ℕ)) else 0) *
        w ^ (k : ℕ) = ∑ i : Fin d, c i * (ζ ^ (i : ℕ) - w ^ (i : ℕ)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hpow i.isLt.le, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have htop : (ζ - w) * ∑ k : Fin d, ζ ^ (d - 1 - (k : ℕ)) * w ^ (k : ℕ) = ζ ^ d - w ^ d := by
    simpa only [Fin.is_lt, ↓reduceIte] using hpow le_rfl
  simp only [divKernelCoeff, add_mul, Finset.sum_add_distrib, mul_add, hlower, htop,
    TauCeti.Polynomial.eval_monicOfCoeff, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem eq_eval_monicOfCoeff_mul_circleIntegral_add_sum {d : ℕ} (c : Fin d → ℂ)
    {g : ℂ → ℂ} {R : ℝ} (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hP : ∀ ζ ∈ sphere 0 R, (TauCeti.Polynomial.monicOfCoeff c).eval ζ ≠ 0)
    {w : ℂ} (hw : w ∈ ball 0 R) :
    g w = (TauCeti.Polynomial.monicOfCoeff c).eval w *
        ((2 * π * I)⁻¹ * ∮ ζ in C(0, R),
          (ζ - w)⁻¹ * (g ζ / (TauCeti.Polynomial.monicOfCoeff c).eval ζ)) +
      ∑ k : Fin d,
        ((2 * π * I)⁻¹ * ∮ ζ in C(0, R),
          divKernelCoeff c k ζ * (g ζ / (TauCeti.Polynomial.monicOfCoeff c).eval ζ)) *
            w ^ (k : ℕ) := by
  have hR : 0 ≤ R := dist_nonneg.trans (mem_ball.1 hw).le
  let P_eval : ℂ → ℂ := (TauCeti.Polynomial.monicOfCoeff c).eval
  have hcauchy := hg.differentiableOn.circleIntegral_sub_inv_smul hw
  simp only [smul_eq_mul] at hcauchy
  have hP_cont : ContinuousOn P_eval (sphere 0 R) := by
    simp only [P_eval, TauCeti.Polynomial.eval_monicOfCoeff]; fun_prop
  have hquot_cont : ContinuousOn (fun ζ ↦ g ζ / P_eval ζ) (sphere 0 R) :=
    (hg.continuousOn.mono sphere_subset_closedBall).div hP_cont hP
  have hzw_ne : ∀ ζ ∈ sphere 0 R, ζ - w ≠ 0 := fun ζ hζ ↦
    sub_ne_zero.2 fun h ↦ (mem_ball.1 hw).ne (h ▸ mem_sphere.1 hζ)
  have hint1 : CircleIntegrable (fun ζ ↦ P_eval w * ((ζ - w)⁻¹ * (g ζ / P_eval ζ))) 0 R :=
    (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).inv₀ hzw_ne).mul hquot_cont)).circleIntegrable hR
  have hint_k (k : Fin d) :
      CircleIntegrable (fun ζ ↦ w ^ (k : ℕ) * (divKernelCoeff c k ζ * (g ζ / P_eval ζ))) 0 R := by
    have hker_cont : ContinuousOn (fun ζ ↦ divKernelCoeff c k ζ) (sphere 0 R) := by
      simp only [divKernelCoeff]
      refine (continuousOn_id.pow _).add (continuousOn_finsetSum _ fun i _ ↦ ?_)
      split_ifs
      · exact continuousOn_const.mul (continuousOn_id.pow _)
      · exact continuousOn_const
    exact (continuousOn_const.mul (hker_cont.mul hquot_cont)).circleIntegrable hR
  have hpointwise : ∀ ζ ∈ sphere 0 R, (ζ - w)⁻¹ * g ζ =
      P_eval w * ((ζ - w)⁻¹ * (g ζ / P_eval ζ)) +
        ∑ k : Fin d, w ^ (k : ℕ) * (divKernelCoeff c k ζ * (g ζ / P_eval ζ)) := by
    intro ζ hζ
    have hdiff := sub_mul_sum_divKernelCoeff c ζ w
    have hPζ : P_eval ζ ≠ 0 := hP ζ hζ
    have hζw : ζ - w ≠ 0 := hzw_ne ζ hζ
    have hsum_rw : ∑ k : Fin d, w ^ (k : ℕ) * (divKernelCoeff c k ζ * (g ζ / P_eval ζ)) =
        (g ζ / P_eval ζ) * ∑ k : Fin d, divKernelCoeff c k ζ * w ^ (k : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_rw]
    field_simp
    linear_combination -g ζ * hdiff
  have hint_eq := circleIntegral.integral_congr hR hpointwise
  rw [circleIntegral.integral_add hint1 (CircleIntegrable.fun_sum Finset.univ fun k _ ↦ hint_k k),
    circleIntegral.integral_const_mul,
    circleIntegral.integral_fun_sum fun k _ ↦ hint_k k] at hint_eq
  rw [← inv_mul_cancel_left₀ two_pi_I_ne_zero (g w), ← hcauchy, hint_eq, mul_add,
    ← mul_left_comm (P_eval w), Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ ↦ by
    simp only [circleIntegral.integral_const_mul]; ring)

private theorem norm_inv_two_pi_I_mul_circleIntegral_le {R K : ℝ} (hR : 0 ≤ R)
    {f : ℂ → ℂ} (hf : ∀ ζ ∈ sphere (0 : ℂ) R, ‖f ζ‖ ≤ K) :
    ‖(2 * π * I)⁻¹ * ∮ ζ in C(0, R), f ζ‖ ≤ R * K := by
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hI := circleIntegral.norm_integral_le_of_norm_le_const hR hf
  calc (2 * π)⁻¹ * ‖∮ ζ in C(0, R), f ζ‖
      ≤ (2 * π)⁻¹ * (2 * π * R * K) := by gcongr
    _ = R * K := by field_simp [Real.pi_ne_zero]

/-- Uniform Cauchy-integral Weierstrass division by a Weierstrass polynomial `monicOfCoeff (c · x)`
with explicit sup-norm bounds independent of the dividend `g`. -/
private theorem exists_uniform_weierstrassDivision {n p : ℕ}
    {c : Fin p → (Fin n → ℂ) → ℂ}
    (hc : ∀ k, AnalyticAt ℂ (c k) 0) (hc0 : ∀ k, c k 0 = 0)
    {R_max δ_max : ℝ} (hR_max : 0 < R_max) (hδ_max : 0 < δ_max) :
    ∃ (R_w δ_x C_Q C_R : ℝ), 0 < R_w ∧ R_w < R_max ∧ 0 < δ_x ∧ δ_x < δ_max ∧
      0 < C_Q ∧ 0 < C_R ∧
      (∀ k, AnalyticOnNhd ℂ (c k) (ball 0 δ_x)) ∧
      (∀ (g : (Fin n → ℂ) × ℂ → ℂ) (B : ℝ), 0 ≤ B →
        AnalyticOnNhd ℂ g (ball 0 δ_x ×ˢ closedBall 0 R_w) →
        (∀ x ∈ ball 0 δ_x, ∀ w ∈ closedBall (0 : ℂ) R_w, ‖g (x, w)‖ ≤ B) →
        ∃ (Q : (Fin n → ℂ) × ℂ → ℂ) (R : Fin p → (Fin n → ℂ) → ℂ),
          AnalyticOnNhd ℂ Q (ball 0 δ_x ×ˢ ball 0 (R_w / 2)) ∧
          (∀ k, AnalyticOnNhd ℂ (R k) (ball 0 δ_x)) ∧
          (∀ x ∈ ball 0 δ_x, ∀ w ∈ ball (0 : ℂ) (R_w / 2), ‖Q (x, w)‖ ≤ C_Q * B) ∧
          (∀ k, ∀ x ∈ ball 0 δ_x, ‖R k x‖ ≤ C_R * B) ∧
          (∀ x ∈ ball 0 δ_x, ∀ w ∈ ball (0 : ℂ) (R_w / 2),
            g (x, w) = (TauCeti.Polynomial.monicOfCoeff (fun k ↦ c k x)).eval w * Q (x, w) +
              ∑ k : Fin p, R k x * w ^ (k : ℕ))) := by
  let R_w : ℝ := min (R_max / 2) 1
  have hR_w : 0 < R_w := lt_min (half_pos hR_max) zero_lt_one
  have hR_w_lt : R_w < R_max := (min_le_left _ _).trans_lt (half_lt_self hR_max)
  have hR_w_le_one : R_w ≤ 1 := min_le_right _ _
  have hP_cont : ∀ k, ∀ᶠ x in 𝓝 (0 : Fin n → ℂ),
      AnalyticAt ℂ (c k) x ∧ ‖c k x‖ ≤ min 1 (R_w ^ p / (2 * (p + 1 : ℝ))) := fun k ↦ by
    refine (hc k).eventually_analyticAt.and ?_
    have hpos : 0 < min (1 : ℝ) (R_w ^ p / (2 * (p + 1 : ℝ))) :=
      lt_min zero_lt_one (div_pos (pow_pos hR_w p) (by positivity))
    have hlim : Tendsto (fun x ↦ ‖c k x‖) (𝓝 0) (𝓝 0) := by
      simpa [hc0 k] using (hc k).continuousAt.norm.tendsto
    exact (hlim.eventually (gt_mem_nhds hpos)).mono fun x hx ↦ hx.le
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Filter.eventually_all.2 hP_cont)
  let δ_x : ℝ := min (δ_max / 2) (δ₁ / 2)
  have hδ_x : 0 < δ_x := lt_min (half_pos hδ_max) (half_pos hδ₁)
  have hδ_x_lt : δ_x < δ_max := (min_le_left _ _).trans_lt (half_lt_self hδ_max)
  have hδ_x_sub : ball (0 : Fin n → ℂ) δ_x ⊆ ball 0 δ₁ :=
    ball_subset_ball ((min_le_right _ _).trans (half_le_self hδ₁.le))
  have hc_an : ∀ k, AnalyticOnNhd ℂ (c k) (ball 0 δ_x) := fun k x hx ↦
    (hball₁ (hδ_x_sub hx) k).1
  have hc_le_one : ∀ k, ∀ x ∈ ball (0 : Fin n → ℂ) δ_x, ‖c k x‖ ≤ 1 := fun k x hx ↦
    (hball₁ (hδ_x_sub hx) k).2.trans (min_le_left _ _)
  have hc_le_small : ∀ k, ∀ x ∈ ball (0 : Fin n → ℂ) δ_x,
      ‖c k x‖ ≤ R_w ^ p / (2 * (p + 1 : ℝ)) := fun k x hx ↦
    (hball₁ (hδ_x_sub hx) k).2.trans (min_le_right _ _)
  let P_eval : (Fin n → ℂ) → ℂ → ℂ :=
    fun x ζ ↦ (TauCeti.Polynomial.monicOfCoeff (fun k ↦ c k x)).eval ζ
  have hP_an : AnalyticOnNhd ℂ (fun q : (Fin n → ℂ) × ℂ ↦ P_eval q.1 q.2)
      (ball 0 δ_x ×ˢ univ) := fun ⟨x, ζ⟩ ⟨hx, _⟩ ↦ by
    have hpe : (fun q : (Fin n → ℂ) × ℂ ↦ P_eval q.1 q.2) =
        fun q ↦ q.2 ^ p + ∑ k : Fin p, c k q.1 * q.2 ^ (k : ℕ) := by
      funext q; simp [P_eval, TauCeti.Polynomial.eval_monicOfCoeff]
    rw [hpe]
    exact (analyticAt_snd.fun_pow p).fun_add <| Finset.analyticAt_fun_sum _ fun k _ ↦
      ((hc_an k x hx).comp_of_eq analyticAt_fst rfl).fun_mul (analyticAt_snd.fun_pow _)
  have hP_lb : ∀ x ∈ ball (0 : Fin n → ℂ) δ_x, ∀ ζ ∈ sphere (0 : ℂ) R_w,
      R_w ^ p / 2 ≤ ‖P_eval x ζ‖ := by
    intro x hx ζ hζ
    have hζn : ‖ζ‖ = R_w := by simpa [mem_sphere_zero_iff_norm] using hζ
    have hsum : ‖∑ k : Fin p, c k x * ζ ^ (k : ℕ)‖ ≤ R_w ^ p / 2 := by
      calc ‖∑ k : Fin p, c k x * ζ ^ (k : ℕ)‖
          ≤ ∑ k : Fin p, ‖c k x * ζ ^ (k : ℕ)‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin p, (R_w ^ p / (2 * (p + 1 : ℝ))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, norm_pow, hζn]
            have hpow_le : R_w ^ (k : ℕ) ≤ 1 := pow_le_one₀ hR_w.le hR_w_le_one
            calc ‖c k x‖ * R_w ^ (k : ℕ) ≤ ‖c k x‖ * 1 := by gcongr
              _ = ‖c k x‖ := mul_one _
              _ ≤ R_w ^ p / (2 * (p + 1 : ℝ)) := hc_le_small k x hx
        _ = (p : ℝ) * (R_w ^ p / (2 * (p + 1 : ℝ))) := by simp
        _ ≤ (p + 1 : ℝ) * (R_w ^ p / (2 * (p + 1 : ℝ))) := by gcongr; linarith
        _ = R_w ^ p / 2 := by
            have hp1 : (p + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hp1]
    have htri : ‖ζ ^ p‖ - ‖∑ k : Fin p, c k x * ζ ^ (k : ℕ)‖ ≤ ‖P_eval x ζ‖ := by
      have hpe : P_eval x ζ = ζ ^ p + ∑ k : Fin p, c k x * ζ ^ (k : ℕ) := by
        simp [P_eval, TauCeti.Polynomial.eval_monicOfCoeff]
      rw [hpe]
      have h1 := norm_sub_norm_le (ζ ^ p) (-(∑ k : Fin p, c k x * ζ ^ (k : ℕ)))
      simpa [sub_neg_eq_add, norm_neg] using h1
    rw [norm_pow, hζn] at htri
    linarith
  have hP_ne : ∀ x ∈ ball (0 : Fin n → ℂ) δ_x, ∀ ζ ∈ sphere (0 : ℂ) R_w, P_eval x ζ ≠ 0 :=
    fun x hx ζ hζ h0 ↦ by
      have := hP_lb x hx ζ hζ
      rw [h0, norm_zero] at this
      linarith [pow_pos hR_w p]
  let C_Q : ℝ := 4 / R_w ^ p
  let C_R : ℝ := 2 * (p + 1 : ℝ) / R_w ^ p
  have hC_Q : 0 < C_Q := by positivity
  have hC_R : 0 < C_R := by positivity
  refine ⟨R_w, δ_x, C_Q, C_R, hR_w, hR_w_lt, hδ_x, hδ_x_lt, hC_Q, hC_R, hc_an, ?_⟩
  intro g B hB hg_an hg_le
  let Q : (Fin n → ℂ) × ℂ → ℂ := fun q ↦
    (2 * π * I)⁻¹ * ∮ ζ in C(0, R_w), (ζ - q.2)⁻¹ * (g (q.1, ζ) / P_eval q.1 ζ)
  let R : Fin p → (Fin n → ℂ) → ℂ := fun k x ↦
    (2 * π * I)⁻¹ * ∮ ζ in C(0, R_w),
      divKernelCoeff (fun i ↦ c i x) k ζ * (g (x, ζ) / P_eval x ζ)
  have hQ_an : AnalyticOnNhd ℂ Q (ball 0 δ_x ×ˢ ball 0 (R_w / 2)) := by
    refine analyticOnNhd_const.mul <| TauCeti.analyticOnNhd_circleIntegral
      (f := fun q : ((Fin n → ℂ) × ℂ) × ℂ ↦
        (q.2 - q.1.2)⁻¹ * (g (q.1.1, q.2) / P_eval q.1.1 q.2)) ?_
    rintro ⟨⟨x, w⟩, ζ⟩ ⟨⟨hx, hw⟩, hζ⟩
    rw [abs_of_pos hR_w] at hζ
    have hζ_sub : ζ - w ≠ 0 := by
      intro h0
      have h1 : ‖w‖ = R_w := by
        have := sub_eq_zero.1 h0
        simpa [this, mem_sphere_zero_iff_norm] using hζ
      have h2 : ‖w‖ < R_w / 2 := mem_ball_zero_iff.1 hw
      linarith
    have hproj : AnalyticAt ℂ (fun q : ((Fin n → ℂ) × ℂ) × ℂ ↦ (q.1.1, q.2)) ((x, w), ζ) :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have h1 : AnalyticAt ℂ (fun q : ((Fin n → ℂ) × ℂ) × ℂ ↦ (q.2 - q.1.2)⁻¹) ((x, w), ζ) :=
      (analyticAt_snd.fun_sub (analyticAt_snd.comp analyticAt_fst)).inv hζ_sub
    have h2 : AnalyticAt ℂ (fun q : ((Fin n → ℂ) × ℂ) × ℂ ↦ g (q.1.1, q.2)) ((x, w), ζ) :=
      (hg_an (x, ζ) ⟨hx, sphere_subset_closedBall hζ⟩).comp_of_eq hproj rfl
    have h3 : AnalyticAt ℂ (fun q : ((Fin n → ℂ) × ℂ) × ℂ ↦ P_eval q.1.1 q.2) ((x, w), ζ) :=
      (hP_an (x, ζ) ⟨hx, trivial⟩).comp_of_eq hproj rfl
    exact h1.fun_mul (h2.fun_div h3 (hP_ne x hx ζ hζ))
  have hR_an : ∀ k, AnalyticOnNhd ℂ (R k) (ball 0 δ_x) := fun k ↦ by
    refine analyticOnNhd_const.mul <| TauCeti.analyticOnNhd_circleIntegral
      (f := fun q : (Fin n → ℂ) × ℂ ↦
        divKernelCoeff (fun i ↦ c i q.1) k q.2 * (g (q.1, q.2) / P_eval q.1 q.2)) ?_
    rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
    rw [abs_of_pos hR_w] at hζ
    exact (analyticAt_divKernelCoeff (fun i ↦ hc_an i x hx) k ζ).fun_mul
      ((hg_an (x, ζ) ⟨hx, sphere_subset_closedBall hζ⟩).fun_div
        (hP_an (x, ζ) ⟨hx, trivial⟩) (hP_ne x hx ζ hζ))
  have hQ_le : ∀ x ∈ ball (0 : Fin n → ℂ) δ_x, ∀ w ∈ ball (0 : ℂ) (R_w / 2),
      ‖Q (x, w)‖ ≤ C_Q * B := by
    intro x hx w hw
    have hbound : ∀ ζ ∈ sphere (0 : ℂ) R_w,
        ‖(ζ - w)⁻¹ * (g (x, ζ) / P_eval x ζ)‖ ≤ (2 / R_w) * (2 * B / R_w ^ p) := by
      intro ζ hζ
      have hζn : ‖ζ‖ = R_w := by simpa [mem_sphere_zero_iff_norm] using hζ
      have hwn : ‖w‖ < R_w / 2 := mem_ball_zero_iff.1 hw
      have hzw : R_w / 2 ≤ ‖ζ - w‖ := by
        have := norm_sub_norm_le ζ w
        linarith
      have hinv : ‖(ζ - w)⁻¹‖ ≤ 2 / R_w := by
        rw [norm_inv]
        calc ‖ζ - w‖⁻¹ ≤ (R_w / 2)⁻¹ := inv_anti₀ (half_pos hR_w) hzw
          _ = 2 / R_w := by field_simp [hR_w.ne']
      have hdiv : ‖g (x, ζ) / P_eval x ζ‖ ≤ 2 * B / R_w ^ p := by
        rw [norm_div]
        calc ‖g (x, ζ)‖ / ‖P_eval x ζ‖
            ≤ B / (R_w ^ p / 2) :=
              div_le_div₀ hB (hg_le x hx ζ (sphere_subset_closedBall hζ))
                (half_pos (pow_pos hR_w p)) (hP_lb x hx ζ hζ)
          _ = 2 * B / R_w ^ p := by field_simp [(pow_pos hR_w p).ne']
      rw [norm_mul]
      exact mul_le_mul hinv hdiv (norm_nonneg _) (by positivity)
    have hQ0 := norm_inv_two_pi_I_mul_circleIntegral_le hR_w.le hbound
    calc ‖Q (x, w)‖ ≤ R_w * ((2 / R_w) * (2 * B / R_w ^ p)) := hQ0
      _ = C_Q * B := by
          simp only [C_Q]
          field_simp [hR_w.ne', (pow_pos hR_w p).ne']
          ring
  have hR_le : ∀ k, ∀ x ∈ ball (0 : Fin n → ℂ) δ_x, ‖R k x‖ ≤ C_R * B := by
    intro k x hx
    have hbound : ∀ ζ ∈ sphere (0 : ℂ) R_w,
        ‖divKernelCoeff (fun i ↦ c i x) k ζ * (g (x, ζ) / P_eval x ζ)‖ ≤
          (p + 1 : ℝ) * (2 * B / R_w ^ p) := by
      intro ζ hζ
      have hζn : ‖ζ‖ = R_w := by simpa [mem_sphere_zero_iff_norm] using hζ
      have hker : ‖divKernelCoeff (fun i ↦ c i x) k ζ‖ ≤ (p + 1 : ℝ) := by
        simp only [divKernelCoeff]
        have h1 : ‖ζ ^ (p - 1 - (k : ℕ))‖ ≤ 1 := by
          rw [norm_pow, hζn]; exact pow_le_one₀ hR_w.le hR_w_le_one
        have h2 : ‖∑ i : Fin p,
            if (k : ℕ) < (i : ℕ) then c i x * ζ ^ ((i : ℕ) - 1 - (k : ℕ)) else 0‖ ≤ p := by
          calc _ ≤ ∑ i : Fin p,
                ‖if (k : ℕ) < (i : ℕ) then c i x * ζ ^ ((i : ℕ) - 1 - (k : ℕ)) else 0‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _i : Fin p, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                split_ifs
                · rw [norm_mul, norm_pow, hζn]
                  exact (mul_le_mul (hc_le_one i x hx) (pow_le_one₀ hR_w.le hR_w_le_one)
                    (pow_nonneg hR_w.le _) zero_le_one).trans_eq (one_mul 1)
                · simp
            _ = p := by simp
        calc _ ≤ ‖ζ ^ (p - 1 - (k : ℕ))‖ +
              ‖∑ i : Fin p,
                if (k : ℕ) < (i : ℕ) then c i x * ζ ^ ((i : ℕ) - 1 - (k : ℕ)) else 0‖ :=
              norm_add_le _ _
          _ ≤ 1 + p := by linarith
          _ = p + 1 := by ring
      have hdiv : ‖g (x, ζ) / P_eval x ζ‖ ≤ 2 * B / R_w ^ p := by
        rw [norm_div]
        calc ‖g (x, ζ)‖ / ‖P_eval x ζ‖
            ≤ B / (R_w ^ p / 2) :=
              div_le_div₀ hB (hg_le x hx ζ (sphere_subset_closedBall hζ))
                (half_pos (pow_pos hR_w p)) (hP_lb x hx ζ hζ)
          _ = 2 * B / R_w ^ p := by field_simp [(pow_pos hR_w p).ne']
      rw [norm_mul]
      exact mul_le_mul hker hdiv (norm_nonneg _) (by positivity)
    have hR0 := norm_inv_two_pi_I_mul_circleIntegral_le hR_w.le hbound
    calc ‖R k x‖ ≤ R_w * ((p + 1 : ℝ) * (2 * B / R_w ^ p)) := hR0
      _ ≤ 1 * ((p + 1 : ℝ) * (2 * B / R_w ^ p)) := by gcongr
      _ = C_R * B := by simp only [C_R]; ring
  refine ⟨Q, R, hQ_an, hR_an, hQ_le, hR_le, fun x hx w hw ↦ ?_⟩
  have hw' : w ∈ ball (0 : ℂ) R_w := ball_subset_ball (half_le_self hR_w.le) hw
  have hg_slice : AnalyticOnNhd ℂ (fun ζ ↦ g (x, ζ)) (closedBall 0 R_w) := fun ζ hζ ↦
    (hg_an (x, ζ) ⟨hx, hζ⟩).curry_right
  exact eq_eval_monicOfCoeff_mul_circleIntegral_add_sum (fun k ↦ c k x)
    hg_slice (hP_ne x hx) hw'

end UniformWeierstrass

section UniformSubmodule

/-- The ring of germs of complex analytic functions at `0 : Fin n → ℂ`. -/
private noncomputable abbrev GermRing (n : ℕ) := TauCeti.analyticGerms ℂ (0 : Fin n → ℂ)

/-- Uniform sup-norm submodule division property for submodules of `(Fin d → GermRing n)`. -/
private def HasUniformSubmoduleGen (n d : ℕ) : Prop :=
  ∀ M : Submodule (GermRing n) (Fin d → GermRing n),
    ∃ (m : ℕ) (g : Fin m → Fin d → (Fin n → ℂ) → ℂ) (r₀ : ℝ) (hr₀ : 0 < r₀)
      (hg : ∀ j i, AnalyticOnNhd ℂ (g j i) (ball 0 r₀)),
      (∀ j, (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (g j i)
        (hg j i 0 (mem_ball_self hr₀))) ∈ M) ∧
      (∀ (r : ℝ) (hr : 0 < r), ∃ (r' C : ℝ), 0 < r' ∧ r' ≤ r ∧ r' ≤ r₀ ∧ 0 < C ∧
        ∀ (f : Fin d → (Fin n → ℂ) → ℂ) (B : ℝ), 0 ≤ B →
          (hf : ∀ i, AnalyticOnNhd ℂ (f i) (ball 0 r)) →
          (∀ i, ∀ z ∈ ball (0 : Fin n → ℂ) r, ‖f i z‖ ≤ B) →
          (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (f i)
            (hf i 0 (mem_ball_self hr))) ∈ M →
          ∃ q : Fin m → (Fin n → ℂ) → ℂ,
            (∀ j, AnalyticOnNhd ℂ (q j) (ball 0 r')) ∧
            (∀ j, ∀ z ∈ ball (0 : Fin n → ℂ) r', ‖q j z‖ ≤ C * B) ∧
            (∀ i, ∀ z ∈ ball (0 : Fin n → ℂ) r',
              f i z = ∑ j : Fin m, q j z * g j i z))

private lemma ofAnalyticAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E} {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) a) :
    ∑ i ∈ s, TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i) =
      TauCeti.analyticGerms.ofAnalyticAt (fun z ↦ ∑ i ∈ s, f i z)
        (Finset.analyticAt_fun_sum s fun i _ ↦ hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← TauCeti.analyticGerms.ofAnalyticAt_zero]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← TauCeti.analyticGerms.ofAnalyticAt_add]
    exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun z ↦ by
      simp [Finset.sum_insert hi])

private theorem hasUniformSubmoduleGen_zero_one : HasUniformSubmoduleGen 0 1 := by
  intro M
  by_cases hM : M = ⊥
  · refine ⟨0, Fin.elim0, 1, zero_lt_one, fun j ↦ j.elim0, fun j ↦ j.elim0, fun r hr ↦ ?_⟩
    refine ⟨min r 1, 1, lt_min hr zero_lt_one, min_le_left _ _, min_le_right _ _, zero_lt_one,
      fun f B _ hf _ hfM ↦ ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun i z _ ↦ ?_⟩⟩
    rw [hM, Submodule.mem_bot] at hfM
    have h0eq : TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i 0 (mem_ball_self hr)) =
        TauCeti.analyticGerms.ofAnalyticAt 0 analyticAt_const := by
      simpa only [Pi.zero_apply, TauCeti.analyticGerms.ofAnalyticAt_zero] using congrFun hfM i
    have h0 : f i =ᶠ[𝓝 (0 : Fin 0 → ℂ)] 0 :=
      TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.1 h0eq
    have hfz : f i z = 0 := by
      have : z = 0 := Subsingleton.elim z 0
      simpa [this] using h0.self_of_nhds
    simp [hfz]
  · obtain ⟨v, hvM, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
    obtain ⟨f₀, hf₀, hf₀_eq⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt (v 0)
    have hf₀_ne : f₀ 0 ≠ 0 := by
      intro h0
      apply hv0
      funext i
      rw [Fin.eq_zero i, ← hf₀_eq, Pi.zero_apply, ← TauCeti.analyticGerms.ofAnalyticAt_zero]
      refine TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun z ↦ ?_)
      rw [Subsingleton.elim z 0, h0]; rfl
    have h1M : (fun _ : Fin 1 ↦ (1 : GermRing 0)) ∈ M := by
      let c : GermRing 0 := TauCeti.analyticGerms.ofAnalyticAt (fun _ ↦ (f₀ 0)⁻¹) analyticAt_const
      have hcv : c • v = fun _ : Fin 1 ↦ (1 : GermRing 0) := by
        funext i
        rw [Fin.eq_zero i, Pi.smul_apply, smul_eq_mul, ← hf₀_eq,
          ← TauCeti.analyticGerms.ofAnalyticAt_mul, ← TauCeti.analyticGerms.ofAnalyticAt_one]
        refine TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun z ↦ ?_)
        rw [Pi.mul_apply, Subsingleton.elim z 0, inv_mul_cancel₀ hf₀_ne]; rfl
      exact hcv ▸ M.smul_mem c hvM
    refine ⟨1, fun _ _ _ ↦ 1, 1, zero_lt_one, fun _ _ ↦ analyticOnNhd_const, fun _ ↦ ?_,
      fun r hr ↦ ?_⟩
    · convert h1M using 1
      funext i
      rw [← TauCeti.analyticGerms.ofAnalyticAt_one]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
    refine ⟨min r 1, 1, lt_min hr zero_lt_one, min_le_left _ _, min_le_right _ _, zero_lt_one,
      fun f B _ hf hfB _ ↦ ⟨fun _ ↦ f 0, fun _ ↦ (hf 0).mono (ball_subset_ball (min_le_left _ _)),
        fun _ z hz ↦ by simpa using hfB 0 z (ball_subset_ball (min_le_left _ _) hz),
        fun i z _ ↦ by simp [Fin.eq_zero i]⟩⟩

private theorem hasUniformSubmoduleGen_rank_succ {n d : ℕ}
    (h1 : HasUniformSubmoduleGen n 1) (hd : HasUniformSubmoduleGen n d) :
    HasUniformSubmoduleGen n (d + 1) := by
  intro M
  let π₀ : (Fin (d + 1) → GermRing n) →ₗ[GermRing n] (Fin 1 → GermRing n) :=
    { toFun := fun v _ ↦ v 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let I : Submodule (GermRing n) (Fin 1 → GermRing n) := M.map π₀
  let ι : (Fin d → GermRing n) →ₗ[GermRing n] (Fin (d + 1) → GermRing n) :=
    { toFun := fun w ↦ Fin.cons 0 w
      map_add' := fun u v ↦ by
        funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun c u ↦ by
        funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
  let K : Submodule (GermRing n) (Fin d → GermRing n) := M.comap ι
  obtain ⟨m₁, a, r₁, hr₁, ha_an, ha_mem, ha_div⟩ := h1 I
  obtain ⟨m₂, h, r₂, hr₂, hh_an, hh_mem, hh_div⟩ := hd K
  have hlift : ∀ j : Fin m₁, ∃ (g₁ : Fin (d + 1) → (Fin n → ℂ) → ℂ)
      (hg₁ : ∀ i, AnalyticAt ℂ (g₁ i) 0),
      (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (g₁ i) (hg₁ i)) ∈ M ∧
      g₁ 0 =ᶠ[𝓝 0] a j 0 := by
    intro j
    obtain ⟨v, hvM, hv_eq⟩ := ha_mem j
    choose f hf hfeq using fun i ↦ TauCeti.analyticGerms.exists_ofAnalyticAt (v i)
    refine ⟨f, hf, ?_, ?_⟩
    · have hveq : (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i)) = v := funext hfeq
      rwa [hveq]
    · have h0 : TauCeti.analyticGerms.ofAnalyticAt (f 0) (hf 0) =
          TauCeti.analyticGerms.ofAnalyticAt (a j 0) (ha_an j 0 0 (mem_ball_self hr₁)) := by
        rw [hfeq 0]; exact congrFun hv_eq 0
      exact TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.1 h0
  choose g₁ hg₁_at hg₁_mem hg₁_eq using hlift
  have hnhd_g₁ : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ),
      (∀ j i, AnalyticAt ℂ (g₁ j i) z) ∧ (∀ j, g₁ j 0 z = a j 0 z) := by
    refine (Filter.eventually_all.2 fun j ↦ Filter.eventually_all.2 fun i ↦
      (hg₁_at j i).eventually_analyticAt).and (Filter.eventually_all.2 fun j ↦ hg₁_eq j)
  obtain ⟨r₃, hr₃, hr₃_prop⟩ := Metric.mem_nhds_iff.1 hnhd_g₁
  let r₀ : ℝ := min (min r₁ r₂) (r₃ / 2)
  have hr₀ : 0 < r₀ := lt_min (lt_min hr₁ hr₂) (half_pos hr₃)
  have hr₀_r₁ : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_r₂ : r₀ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_r₃ : r₀ < r₃ := (min_le_right _ _).trans_lt (half_lt_self hr₃)
  have hg₁_an_cb : ∀ j i, AnalyticOnNhd ℂ (g₁ j i) (closedBall 0 r₀) := fun j i z hz ↦
    (hr₃_prop ((mem_closedBall.1 hz).trans_lt hr₀_r₃)).1 j i
  have hg₁_eq_b : ∀ j, ∀ z ∈ ball (0 : Fin n → ℂ) r₀, g₁ j 0 z = a j 0 z := fun j z hz ↦
    (hr₃_prop ((mem_ball.1 hz).trans hr₀_r₃)).2 j
  have hM₁_ex : ∃ M₁ : ℝ, 1 ≤ M₁ ∧
      ∀ j : Fin m₁, ∀ i : Fin (d + 1), ∀ z ∈ closedBall (0 : Fin n → ℂ) r₀, ‖g₁ j i z‖ ≤ M₁ := by
    have hcomp : IsCompact (closedBall (0 : Fin n → ℂ) r₀) := isCompact_closedBall 0 r₀
    choose B hB using fun (p : Fin m₁ × Fin (d + 1)) ↦
      hcomp.exists_bound_of_continuousOn (hg₁_an_cb p.1 p.2).continuousOn
    refine ⟨max 1 (Finset.univ.sum fun p : Fin m₁ × Fin (d + 1) ↦ max (B p) 0), le_max_left _ _,
      fun j i z hz ↦ ?_⟩
    calc ‖g₁ j i z‖ ≤ B (j, i) := hB (j, i) z hz
      _ ≤ max (B (j, i)) 0 := le_max_left _ _
      _ ≤ Finset.univ.sum (fun p : Fin m₁ × Fin (d + 1) ↦ max (B p) 0) :=
          Finset.single_le_sum (fun p _ ↦ le_max_right _ _) (Finset.mem_univ (j, i))
      _ ≤ _ := le_max_right _ _
  obtain ⟨M₁, hM₁_one, hM₁_le⟩ := hM₁_ex
  let g₂ : Fin m₂ → Fin (d + 1) → (Fin n → ℂ) → ℂ := fun j ↦ Fin.cons 0 (h j)
  let g : Fin (m₁ + m₂) → Fin (d + 1) → (Fin n → ℂ) → ℂ := Fin.addCases g₁ g₂
  have hg_an : ∀ j i, AnalyticOnNhd ℂ (g j i) (ball 0 r₀) := fun j i ↦ by
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simpa only [g, Fin.addCases_left] using (hg₁_an_cb j₁ i).mono ball_subset_closedBall
    · refine Fin.cases ?_ (fun i' ↦ ?_) i
      · intro z _
        simp only [g, g₂, Fin.addCases_right, Fin.cons_zero]
        exact (analyticAt_const : AnalyticAt ℂ (fun _ : Fin n → ℂ ↦ (0 : ℂ)) z)
      · simpa only [g, g₂, Fin.addCases_right, Fin.cons_succ] using
          (hh_an j₂ i').mono (ball_subset_ball hr₀_r₂)
  have hg_mem : ∀ j, (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (g j i)
      (hg_an j i 0 (mem_ball_self hr₀))) ∈ M := fun j ↦ by
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · convert hg₁_mem j₁ using 1
      funext i
      refine TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun z ↦ ?_)
      simp [g]
    · have hK := hh_mem j₂
      change ι (fun i' ↦ TauCeti.analyticGerms.ofAnalyticAt (h j₂ i') _) ∈ M at hK
      convert hK using 1
      funext i
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
          ← TauCeti.analyticGerms.ofAnalyticAt_zero]
        refine TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun z ↦ ?_)
        simp [g, g₂]
      · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
        refine TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun z ↦ ?_)
        simp [g, g₂]
  refine ⟨m₁ + m₂, g, r₀, hr₀, hg_an, hg_mem, fun r hr ↦ ?_⟩
  obtain ⟨r₁', C₁, hr₁', hr₁'_le, hr₁'_r₁, hC₁, hdiv₁⟩ := ha_div (min r r₀) (lt_min hr hr₀)
  obtain ⟨r₂', C₂, hr₂', hr₂'_le, hr₂'_r₂, hC₂, hdiv₂⟩ := hh_div r₁' hr₁'
  let C : ℝ := max C₁ (C₂ * (1 + (m₁ : ℝ) * C₁ * M₁))
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  have hr₁'_r : r₁' ≤ r := hr₁'_le.trans (min_le_left _ _)
  have hr₁'_r₀ : r₁' ≤ r₀ := hr₁'_le.trans (min_le_right _ _)
  have hr₂'_r : r₂' ≤ r := hr₂'_le.trans hr₁'_r
  have hr₂'_r₀ : r₂' ≤ r₀ := hr₂'_le.trans hr₁'_r₀
  refine ⟨r₂', C, hr₂', hr₂'_r, hr₂'_r₀, hC, fun f B hB hf hfB hfM ↦ ?_⟩
  have hf0_an : ∀ _ : Fin 1, AnalyticOnNhd ℂ (f 0) (ball 0 (min r r₀)) := fun _ ↦
    (hf 0).mono (ball_subset_ball (min_le_left _ _))
  have hf0_mem : (fun _ : Fin 1 ↦ TauCeti.analyticGerms.ofAnalyticAt (f 0)
      (hf0_an 0 0 (mem_ball_self (lt_min hr hr₀)))) ∈ I :=
    ⟨fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i 0 (mem_ball_self hr)), hfM, rfl⟩
  obtain ⟨q₁, hq₁_an, hq₁_le, hq₁_eq⟩ := hdiv₁ (fun _ ↦ f 0) B hB hf0_an
    (fun _ z hz ↦ hfB 0 z (ball_subset_ball (min_le_left _ _) hz)) hf0_mem
  let f' : Fin d → (Fin n → ℂ) → ℂ := fun i' z ↦
    f i'.succ z - ∑ j₁ : Fin m₁, q₁ j₁ z * g₁ j₁ i'.succ z
  have hf'_an : ∀ i', AnalyticOnNhd ℂ (f' i') (ball 0 r₁') := fun i' ↦
    ((hf i'.succ).mono (ball_subset_ball hr₁'_r)).sub <|
      Finset.analyticOnNhd_fun_sum _ fun j₁ _ ↦
        (hq₁_an j₁).mul ((hg₁_an_cb j₁ i'.succ).mono
          ((ball_subset_ball hr₁'_r₀).trans ball_subset_closedBall))
  have hf'_le : ∀ i', ∀ z ∈ ball (0 : Fin n → ℂ) r₁',
      ‖f' i' z‖ ≤ (1 + (m₁ : ℝ) * C₁ * M₁) * B := fun i' z hz ↦ by
    have hz_r : z ∈ ball (0 : Fin n → ℂ) r := ball_subset_ball hr₁'_r hz
    have hz_r₀ : z ∈ closedBall (0 : Fin n → ℂ) r₀ :=
      ball_subset_closedBall (ball_subset_ball hr₁'_r₀ hz)
    have hsum_le : ‖∑ j₁ : Fin m₁, q₁ j₁ z * g₁ j₁ i'.succ z‖ ≤ (m₁ : ℝ) * C₁ * M₁ * B := by
      calc ‖∑ j₁ : Fin m₁, q₁ j₁ z * g₁ j₁ i'.succ z‖
          ≤ ∑ j₁ : Fin m₁, ‖q₁ j₁ z * g₁ j₁ i'.succ z‖ := norm_sum_le _ _
        _ ≤ ∑ _j₁ : Fin m₁, (C₁ * B) * M₁ := by
            refine Finset.sum_le_sum fun j₁ _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul (hq₁_le j₁ z hz) (hM₁_le j₁ i'.succ z hz_r₀)
              (norm_nonneg _) (by positivity)
        _ = (m₁ : ℝ) * C₁ * M₁ * B := by simp; ring
    calc ‖f' i' z‖ ≤ ‖f i'.succ z‖ + ‖∑ j₁ : Fin m₁, q₁ j₁ z * g₁ j₁ i'.succ z‖ :=
          norm_sub_le _ _
      _ ≤ B + (m₁ : ℝ) * C₁ * M₁ * B := add_le_add (hfB i'.succ z hz_r) hsum_le
      _ = (1 + (m₁ : ℝ) * C₁ * M₁) * B := by ring
  have hf'_mem : (fun i' ↦ TauCeti.analyticGerms.ofAnalyticAt (f' i')
      (hf'_an i' 0 (mem_ball_self hr₁'))) ∈ K := by
    have hsubM : (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i 0 (mem_ball_self hr))) -
        ∑ j₁ : Fin m₁, (TauCeti.analyticGerms.ofAnalyticAt (q₁ j₁)
          (hq₁_an j₁ 0 (mem_ball_self hr₁'))) •
          (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (g₁ j₁ i) (hg₁_at j₁ i)) ∈ M :=
      M.sub_mem hfM (M.sum_mem fun j₁ _ ↦ M.smul_mem _ (hg₁_mem j₁))
    change ι _ ∈ M
    convert hsubM using 1
    funext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      symm
      rw [sub_eq_zero]
      have hev : f 0 =ᶠ[𝓝 (0 : Fin n → ℂ)] fun z ↦ ∑ j₁ : Fin m₁, q₁ j₁ z * g₁ j₁ 0 z := by
        filter_upwards [ball_mem_nhds (0 : Fin n → ℂ) hr₁'] with z hz
        rw [hq₁_eq 0 z hz]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [hg₁_eq_b j₁ z (ball_subset_ball hr₁'_r₀ hz)]
      have hrhs : ∑ j₁ : Fin m₁,
          TauCeti.analyticGerms.ofAnalyticAt (q₁ j₁) (hq₁_an j₁ 0 (mem_ball_self hr₁')) *
          TauCeti.analyticGerms.ofAnalyticAt (g₁ j₁ 0) (hg₁_at j₁ 0) =
          TauCeti.analyticGerms.ofAnalyticAt (fun z ↦ ∑ j₁ : Fin m₁, q₁ j₁ z * g₁ j₁ 0 z)
            (Finset.analyticAt_fun_sum _ fun j₁ _ ↦
              (hq₁_an j₁ 0 (mem_ball_self hr₁')).fun_mul (hg₁_at j₁ 0)) := by
        simp_rw [← TauCeti.analyticGerms.ofAnalyticAt_mul]
        rw [ofAnalyticAt_finset_sum]
        exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
      rw [hrhs]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr hev
    · simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [← TauCeti.analyticGerms.ofAnalyticAt_mul]
      rw [ofAnalyticAt_finset_sum, ← TauCeti.analyticGerms.ofAnalyticAt_sub]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨q₂, hq₂_an, hq₂_le, hq₂_eq⟩ := hdiv₂ f' ((1 + (m₁ : ℝ) * C₁ * M₁) * B)
    (by positivity) hf'_an hf'_le hf'_mem
  refine ⟨Fin.addCases q₁ q₂, fun j ↦ ?_, fun j z hz ↦ ?_, fun i z hz ↦ ?_⟩
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simpa only [Fin.addCases_left] using (hq₁_an j₁).mono (ball_subset_ball hr₂'_le)
    · simpa only [Fin.addCases_right] using hq₂_an j₂
  · refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · simp only [Fin.addCases_left]
      exact (hq₁_le j₁ z (ball_subset_ball hr₂'_le hz)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    · simp only [Fin.addCases_right]
      calc ‖q₂ j₂ z‖ ≤ C₂ * ((1 + (m₁ : ℝ) * C₁ * M₁) * B) := hq₂_le j₂ z hz
        _ = (C₂ * (1 + (m₁ : ℝ) * C₁ * M₁)) * B := by ring
        _ ≤ C * B := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  · rw [Fin.sum_univ_add]
    have hz₁ : z ∈ ball (0 : Fin n → ℂ) r₁' := ball_subset_ball hr₂'_le hz
    have hz₀ : z ∈ ball (0 : Fin n → ℂ) r₀ := ball_subset_ball hr₂'_r₀ hz
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp only [g, g₂, Fin.addCases_left, Fin.addCases_right, Fin.cons_zero, Pi.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero]
      rw [hq₁_eq 0 z hz₁]
      exact Finset.sum_congr rfl fun j₁ _ ↦ by rw [hg₁_eq_b j₁ z hz₀]
    · simp only [g, g₂, Fin.addCases_left, Fin.addCases_right, Fin.cons_succ]
      rw [← hq₂_eq i' z hz]
      simp [f']

private noncomputable def finSuccEquivProd (n : ℕ) :
    (Fin (n + 1) → ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
  { toFun := fun z ↦ (Fin.init z, z (Fin.last n))
    invFun := fun p ↦ Fin.snoc p.1 p.2
    left_inv := fun z ↦ Fin.snoc_init_self z
    right_inv := fun ⟨x, w⟩ ↦ Prod.ext (by funext i; simp [Fin.init]) (by simp)
    map_add' := fun u v ↦ Prod.ext (by funext i; simp [Fin.init]) rfl
    map_smul' := fun c u ↦ Prod.ext (by funext i; simp [Fin.init]) rfl
    continuous_toFun := (continuous_pi fun i ↦ continuous_apply i.castSucc).prodMk
      (continuous_apply (Fin.last n))
    continuous_invFun := continuous_pi fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using continuous_snd
      · simpa only [Fin.snoc_castSucc, Function.comp_def] using
          (continuous_apply j).comp continuous_fst }

private theorem hasUniformSubmoduleGen_dim_succ {n : ℕ}
    (ih : ∀ d, HasUniformSubmoduleGen n d) : HasUniformSubmoduleGen (n + 1) 1 := by
  intro M
  by_cases hM : M = ⊥
  · refine ⟨0, Fin.elim0, 1, zero_lt_one, fun j ↦ j.elim0, fun j ↦ j.elim0, fun r hr ↦ ?_⟩
    refine ⟨min r 1, 1, lt_min hr zero_lt_one, min_le_left _ _, min_le_right _ _, zero_lt_one,
      fun f B _ hf _ hfM ↦ ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun i z hz ↦ ?_⟩⟩
    rw [hM, Submodule.mem_bot] at hfM
    have h0eq : TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i 0 (mem_ball_self hr)) =
        TauCeti.analyticGerms.ofAnalyticAt 0 analyticAt_const := by
      simpa only [Pi.zero_apply, TauCeti.analyticGerms.ofAnalyticAt_zero] using congrFun hfM i
    have h0 : f i =ᶠ[𝓝 (0 : Fin (n + 1) → ℂ)] 0 :=
      TauCeti.analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff.1 h0eq
    have hfz : f i z = 0 := (hf i).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball 0 r).isPreconnected (mem_ball_self hr) h0
      (ball_subset_ball (min_le_left _ _) hz)
    simp [hfz]
  · obtain ⟨v, hvM, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
    obtain ⟨F₀, hF₀, hF₀_eq⟩ := TauCeti.analyticGerms.exists_ofAnalyticAt (v 0)
    have hF₀_ne0 : ¬ F₀ =ᶠ[𝓝 (0 : Fin (n + 1) → ℂ)] 0 := fun h0 ↦ by
      apply hv0
      funext i
      rw [Fin.eq_zero i, ← hF₀_eq, Pi.zero_apply, ← TauCeti.analyticGerms.ofAnalyticAt_zero]
      exact TauCeti.analyticGerms.ofAnalyticAt_congr h0
    let e := finSuccEquivProd n
    have hFe : AnalyticAt ℂ (F₀ ∘ e.symm) (0, 0) :=
      hF₀.comp_of_eq (e.symm.analyticAt _) (map_zero e.symm)
    have hFe_ne0 : ¬ (F₀ ∘ e.symm) =ᶠ[𝓝 ((0 : Fin n → ℂ), (0 : ℂ))] 0 := fun h0 ↦ by
      apply hF₀_ne0
      have htend : Tendsto e (𝓝 (0 : Fin (n + 1) → ℂ)) (𝓝 ((0 : Fin n → ℂ), (0 : ℂ))) := by
        rw [show ((0 : Fin n → ℂ), (0 : ℂ)) = 0 from rfl]
        simpa [map_zero] using (e.continuous.continuousAt (x := 0)).tendsto
      filter_upwards [htend.eventually h0] with z hz
      simpa using hz
    obtain ⟨L, q, hLq, hord_ne⟩ := hFe.exists_continuousLinearEquiv_analyticOrderAt_ne_top hFe_ne0
    have hq0 : q = (0, 0) := L.injective (hLq.trans (map_zero L).symm)
    subst hq0
    let T : ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) := L.trans e.symm
    let G₀ : (Fin n → ℂ) × ℂ → ℂ := F₀ ∘ T
    have hG₀ : AnalyticAt ℂ G₀ (0, 0) := hF₀.comp_of_eq (T.analyticAt _) (map_zero T)
    obtain ⟨p, hp⟩ : ∃ p : ℕ, analyticOrderAt (fun w ↦ G₀ (0, w)) 0 = p :=
      WithTop.ne_top_iff_exists.1 hord_ne |>.imp fun p hp ↦ hp.symm
    obtain ⟨c, u, hc_at, hc0, hu_at, hu0, hprep⟩ := hG₀.exists_weierstrassPreparation hp
    have hF₀_nhd : ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ), AnalyticAt ℂ F₀ z := hF₀.eventually_analyticAt
    obtain ⟨r_F, hr_F, hball_F⟩ := Metric.mem_nhds_iff.1 hF₀_nhd
    have hnorm_u : ∀ᶠ q in 𝓝 ((0 : Fin n → ℂ), (0 : ℂ)), ‖u (0, 0)‖ / 2 ≤ ‖u q‖ := by
      have hlt : ‖u (0, 0)‖ / 2 < ‖u (0, 0)‖ := half_lt_self (norm_pos_iff.2 hu0)
      exact (hu_at.continuousAt.norm.tendsto.eventually (lt_mem_nhds hlt)).mono fun _ h ↦ h.le
    have hprep_u : ∀ᶠ q in 𝓝 ((0 : Fin n → ℂ), (0 : ℂ)),
        AnalyticAt ℂ u q ∧ ‖u (0, 0)‖ / 2 ≤ ‖u q‖ ∧
        G₀ q = (TauCeti.Polynomial.monicOfCoeff (fun k ↦ c k q.1)).eval q.2 * u q :=
      hu_at.eventually_analyticAt.and
        (hnorm_u.and (hprep.mono fun q hq ↦ by simpa only [sub_zero] using hq))
    obtain ⟨r_u, hr_u, hball_u⟩ := Metric.mem_nhds_iff.1 hprep_u
    let c_u : ℝ := ‖u (0, 0)‖ / 2
    have hc_u : 0 < c_u := half_pos (norm_pos_iff.2 hu0)
    let pullFst : GermRing n →+* GermRing (n + 1) :=
      TauCeti.analyticGerms.pullback (fun z ↦ (T.symm z).1)
        (analyticAt_fst.comp (T.symm.analyticAt 0)) (by simp)
    let wPow (k : Fin p) : GermRing (n + 1) :=
      TauCeti.analyticGerms.ofAnalyticAt (fun z ↦ (T.symm z).2 ^ (k : ℕ))
        ((analyticAt_snd.comp (T.symm.analyticAt 0)).fun_pow _)
    let polyGerm (a : Fin p → GermRing n) : Fin 1 → GermRing (n + 1) :=
      fun _ ↦ ∑ k : Fin p, pullFst (a k) * wPow k
    let N : Submodule (GermRing n) (Fin p → GermRing n) :=
      { carrier := {a | polyGerm a ∈ M}
        zero_mem' := by
          have : polyGerm 0 = 0 := by funext _; simp [polyGerm]
          simp [this]
        add_mem' := fun {a b} ha hb ↦ by
          have : polyGerm (a + b) = polyGerm a + polyGerm b := by
            funext _; simp [polyGerm, map_add, add_mul, Finset.sum_add_distrib]
          simpa [this] using M.add_mem ha hb
        smul_mem' := fun r {a} ha ↦ by
          have : polyGerm (r • a) = pullFst r • polyGerm a := by
            funext _; simp [polyGerm, map_mul, mul_assoc, Finset.mul_sum]
          simpa [this] using M.smul_mem (pullFst r) ha }
    obtain ⟨m, h, r_N, hr_N, hh_an, hh_mem, hh_div⟩ := ih p N
    let H : Fin m → (Fin (n + 1) → ℂ) → ℂ := fun j z ↦
      ∑ k : Fin p, h j k (T.symm z).1 * (T.symm z).2 ^ (k : ℕ)
    let r₀ : ℝ := min r_F (r_N / (‖T.symm.toContinuousLinearMap‖ + 1))
    have hr₀ : 0 < r₀ := lt_min hr_F (div_pos hr_N (by positivity))
    have hT_symm_ball : ∀ z ∈ ball (0 : Fin (n + 1) → ℂ) r₀, (T.symm z).1 ∈ ball 0 r_N := by
      intro z hz
      have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.1 hz
      have h1 : ‖(T.symm z).1‖ ≤ ‖T.symm z‖ := norm_fst_le _
      have h2 : ‖T.symm z‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖z‖ :=
        T.symm.toContinuousLinearMap.le_opNorm z
      have hr₀_le : r₀ ≤ r_N / (‖T.symm.toContinuousLinearMap‖ + 1) := min_le_right _ _
      rw [mem_ball_zero_iff]
      calc ‖(T.symm z).1‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖z‖ := h1.trans h2
        _ < (‖T.symm.toContinuousLinearMap‖ + 1) * r₀ := by
            have hle : ‖T.symm.toContinuousLinearMap‖ * ‖z‖ ≤
                (‖T.symm.toContinuousLinearMap‖ + 1) * ‖z‖ := by gcongr; linarith
            exact hle.trans_lt (mul_lt_mul_of_pos_left hzn (by positivity))
        _ ≤ (‖T.symm.toContinuousLinearMap‖ + 1) *
              (r_N / (‖T.symm.toContinuousLinearMap‖ + 1)) := by gcongr
        _ = r_N := mul_div_cancel₀ r_N (by positivity)
    let g : Fin (m + 1) → Fin 1 → (Fin (n + 1) → ℂ) → ℂ :=
      Fin.cons (fun _ ↦ F₀) (fun j _ ↦ H j)
    have hg_an : ∀ j i, AnalyticOnNhd ℂ (g j i) (ball 0 r₀) := fun j i ↦ by
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro z hz; exact hball_F (ball_subset_ball (min_le_left _ _) hz)
      · intro z hz
        simp only [g, Fin.cons_succ, H]
        refine Finset.analyticAt_fun_sum _ fun k _ ↦ ?_
        have h1 : AnalyticAt ℂ (fun z ↦ h j' k (T.symm z).1) z :=
          (hh_an j' k _ (hT_symm_ball z hz)).comp_of_eq
            ((analyticAt_fst (𝕜 := ℂ) (p := T.symm z)).comp (T.symm.analyticAt z)) rfl
        have h2 : AnalyticAt ℂ (fun z ↦ (T.symm z).2 ^ (k : ℕ)) z :=
          ((analyticAt_snd (𝕜 := ℂ) (p := T.symm z)).comp (T.symm.analyticAt z)).fun_pow _
        exact h1.fun_mul h2
    have hg_mem : ∀ j, (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (g j i)
        (hg_an j i 0 (mem_ball_self hr₀))) ∈ M := fun j ↦ by
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · convert hvM using 1
        funext i; rw [Fin.eq_zero i, ← hF₀_eq]
        exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
      · have hNj' : polyGerm (fun k ↦ TauCeti.analyticGerms.ofAnalyticAt (h j' k)
            (hh_an j' k 0 (mem_ball_self hr_N))) ∈ M := hh_mem j'
        convert hNj' using 1
        funext i
        simp only [polyGerm, pullFst, wPow, TauCeti.analyticGerms.pullback_ofAnalyticAt]
        simp_rw [← TauCeti.analyticGerms.ofAnalyticAt_mul]
        rw [ofAnalyticAt_finset_sum]
        exact TauCeti.analyticGerms.ofAnalyticAt_congr (Eventually.of_forall fun _ ↦ rfl)
    refine ⟨m + 1, g, r₀, hr₀, hg_an, hg_mem, fun r hr ↦ ?_⟩
    let ρ_max : ℝ := min (min r r_u) (r / (‖T.toContinuousLinearMap‖ + 1))
    have hρ_max : 0 < ρ_max :=
      lt_min (lt_min hr hr_u) (div_pos hr (by positivity))
    obtain ⟨R_w, δ_x, C_Q, C_R, hR_w, hR_w_lt, hδ_x, hδ_x_lt, hC_Q, hC_R, _, hdivW⟩ :=
      exists_uniform_weierstrassDivision hc_at hc0 hρ_max (lt_min hρ_max hr_N)
    obtain ⟨δ_x', C_N, hδ_x', hδ_x'_le, hδ_x'_rN, hC_N, hdivN⟩ := hh_div δ_x hδ_x
    let r_prod : ℝ := min δ_x' (R_w / 2)
    have hr_prod : 0 < r_prod := lt_min hδ_x' (half_pos hR_w)
    let r' : ℝ := min (min r r₀) (r_prod / (‖T.symm.toContinuousLinearMap‖ + 1))
    have hr' : 0 < r' := lt_min (lt_min hr hr₀) (div_pos hr_prod (by positivity))
    let C : ℝ := max (C_Q / c_u) (C_N * C_R)
    have hC : 0 < C := lt_of_lt_of_le (div_pos hC_Q hc_u) (le_max_left _ _)
    refine ⟨r', C, hr', (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), hC, fun f B hB hf hfB hfM ↦ ?_⟩
    have hT_in_r : ∀ x ∈ ball (0 : Fin n → ℂ) δ_x, ∀ w ∈ closedBall (0 : ℂ) R_w,
        T (x, w) ∈ ball (0 : Fin (n + 1) → ℂ) r := by
      intro x hx w hw
      have hmax : max ‖x‖ ‖w‖ < ρ_max := max_lt
        ((mem_ball_zero_iff.1 hx).trans (hδ_x_lt.trans_le (min_le_left _ _)))
        ((mem_closedBall_zero_iff.1 hw).trans_lt hR_w_lt)
      rw [mem_ball_zero_iff]
      calc ‖T (x, w)‖ ≤ ‖T.toContinuousLinearMap‖ * ‖(x, w)‖ :=
            T.toContinuousLinearMap.le_opNorm (x, w)
        _ ≤ (‖T.toContinuousLinearMap‖ + 1) * max ‖x‖ ‖w‖ := by
            rw [Prod.norm_def]; gcongr; linarith
        _ < (‖T.toContinuousLinearMap‖ + 1) * ρ_max :=
            mul_lt_mul_of_pos_left hmax (by positivity)
        _ ≤ (‖T.toContinuousLinearMap‖ + 1) * (r / (‖T.toContinuousLinearMap‖ + 1)) := by
            gcongr; exact min_le_right _ _
        _ = r := mul_div_cancel₀ r (by positivity)
    have hT_in_ru : ∀ x ∈ ball (0 : Fin n → ℂ) δ_x, ∀ w ∈ ball (0 : ℂ) (R_w / 2),
        (x, w) ∈ ball ((0 : Fin n → ℂ), (0 : ℂ)) r_u := by
      intro x hx w hw
      rw [show ((0 : Fin n → ℂ), (0 : ℂ)) = 0 from rfl, mem_ball_zero_iff, Prod.norm_def]
      refine max_lt ?_ ?_
      · exact (mem_ball_zero_iff.1 hx).trans
          ((hδ_x_lt.trans_le (min_le_left _ _)).trans_le
            ((min_le_left _ _).trans (min_le_right _ _)))
      · exact ((mem_ball_zero_iff.1 hw).trans (half_lt_self hR_w)).trans
          (hR_w_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    have hTs_mem : ∀ z ∈ ball (0 : Fin (n + 1) → ℂ) r',
        (T.symm z).1 ∈ ball (0 : Fin n → ℂ) δ_x' ∧ (T.symm z).2 ∈ ball (0 : ℂ) (R_w / 2) := by
      intro z hz
      have hzn : ‖z‖ < r' := mem_ball_zero_iff.1 hz
      have hTs : ‖T.symm z‖ < r_prod := by
        calc ‖T.symm z‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖z‖ :=
              T.symm.toContinuousLinearMap.le_opNorm z
          _ ≤ (‖T.symm.toContinuousLinearMap‖ + 1) * ‖z‖ := by gcongr; linarith
          _ < (‖T.symm.toContinuousLinearMap‖ + 1) * r' :=
              mul_lt_mul_of_pos_left hzn (by positivity)
          _ ≤ (‖T.symm.toContinuousLinearMap‖ + 1) *
                (r_prod / (‖T.symm.toContinuousLinearMap‖ + 1)) := by
              gcongr; exact min_le_right _ _
          _ = r_prod := mul_div_cancel₀ r_prod (by positivity)
      rw [Prod.norm_def] at hTs
      exact ⟨mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt (hTs.trans_le (min_le_left _ _))),
        mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt (hTs.trans_le (min_le_right _ _)))⟩
    let g_div : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ f 0 (T p)
    have hg_div_an : AnalyticOnNhd ℂ g_div (ball 0 δ_x ×ˢ closedBall 0 R_w) := fun p hp ↦
      (hf 0 _ (hT_in_r p.1 hp.1 p.2 hp.2)).comp (T.analyticAt p)
    have hg_div_le : ∀ x ∈ ball (0 : Fin n → ℂ) δ_x, ∀ w ∈ closedBall (0 : ℂ) R_w,
        ‖g_div (x, w)‖ ≤ B := fun x hx w hw ↦ hfB 0 _ (hT_in_r x hx w hw)
    obtain ⟨Q, R, hQ_an, hR_an, hQ_le, hR_le, hdiv_eq⟩ := hdivW g_div B hB hg_div_an hg_div_le
    have hR_mem : (fun k ↦ TauCeti.analyticGerms.ofAnalyticAt (R k)
        (hR_an k 0 (mem_ball_self hδ_x))) ∈ N := by
      change polyGerm _ ∈ M
      let q₀ : (Fin (n + 1) → ℂ) → ℂ := fun z ↦ Q (T.symm z) / u (T.symm z)
      have hq₀_at : AnalyticAt ℂ q₀ 0 := by
        have hQ0 : AnalyticAt ℂ (fun z ↦ Q (T.symm z)) 0 :=
          (hQ_an (0, 0) ⟨mem_ball_self hδ_x, mem_ball_self (half_pos hR_w)⟩).comp_of_eq
            (T.symm.analyticAt 0) (map_zero T.symm)
        have hu0' : AnalyticAt ℂ (fun z ↦ u (T.symm z)) 0 :=
          hu_at.comp_of_eq (T.symm.analyticAt 0) (map_zero T.symm)
        exact hQ0.fun_div hu0' (by rw [map_zero]; exact hu0)
      have hsubM : (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (f i) (hf i 0 (mem_ball_self hr))) -
          (TauCeti.analyticGerms.ofAnalyticAt q₀ hq₀_at) • v ∈ M :=
        M.sub_mem hfM (M.smul_mem _ hvM)
      convert hsubM using 1
      funext i
      rw [Fin.eq_zero i]
      simp only [polyGerm, pullFst, wPow, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hF₀_eq,
        TauCeti.analyticGerms.pullback_ofAnalyticAt]
      simp_rw [← TauCeti.analyticGerms.ofAnalyticAt_mul]
      rw [ofAnalyticAt_finset_sum, ← TauCeti.analyticGerms.ofAnalyticAt_sub]
      refine TauCeti.analyticGerms.ofAnalyticAt_congr ?_
      filter_upwards [ball_mem_nhds (0 : Fin (n + 1) → ℂ) hr'] with z hz
      obtain ⟨hx', hw'⟩ := hTs_mem z hz
      have hx : (T.symm z).1 ∈ ball (0 : Fin n → ℂ) δ_x := ball_subset_ball hδ_x'_le hx'
      have hru := hball_u (hT_in_ru _ hx _ hw')
      have hu_nz : u (T.symm z) ≠ 0 := by
        intro h0; have := hru.2.1; rw [h0, norm_zero] at this; linarith [norm_pos_iff.2 hu0]
      have hdiv := hdiv_eq _ hx _ hw'
      have hFz : F₀ z = G₀ (T.symm z) := by simp [G₀]
      have hGz : g_div (T.symm z) = f 0 z := by simp [g_div]
      rw [hGz] at hdiv
      change ∑ k : Fin p, R k (T.symm z).1 * (T.symm z).2 ^ (k : ℕ) = f 0 z - q₀ z * F₀ z
      rw [hFz, hru.2.2, hdiv]
      simp only [q₀]
      field_simp [hu_nz]
      ring
    obtain ⟨a, ha_an, ha_le, ha_eq⟩ := hdivN R (C_R * B) (by positivity) hR_an hR_le hR_mem
    let q : Fin (m + 1) → (Fin (n + 1) → ℂ) → ℂ :=
      Fin.cons (fun z ↦ Q (T.symm z) / u (T.symm z)) (fun j z ↦ a j (T.symm z).1)
    refine ⟨q, fun j ↦ ?_, fun j z hz ↦ ?_, fun i z hz ↦ ?_⟩
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro z hz
        obtain ⟨hx', hw'⟩ := hTs_mem z hz
        have hx : (T.symm z).1 ∈ ball (0 : Fin n → ℂ) δ_x := ball_subset_ball hδ_x'_le hx'
        have hru := hball_u (hT_in_ru _ hx _ hw')
        have hu_nz : u (T.symm z) ≠ 0 := by
          intro h0; have := hru.2.1; rw [h0, norm_zero] at this; linarith [norm_pos_iff.2 hu0]
        exact ((hQ_an _ ⟨hx, hw'⟩).comp_of_eq (T.symm.analyticAt z) rfl).fun_div
          (hru.1.comp_of_eq (T.symm.analyticAt z) rfl) hu_nz
      · intro z hz
        exact (ha_an j' _ (hTs_mem z hz).1).comp_of_eq
          ((analyticAt_fst (𝕜 := ℂ) (p := T.symm z)).comp (T.symm.analyticAt z)) rfl
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · obtain ⟨hx', hw'⟩ := hTs_mem z hz
        have hx : (T.symm z).1 ∈ ball (0 : Fin n → ℂ) δ_x := ball_subset_ball hδ_x'_le hx'
        have hru := hball_u (hT_in_ru _ hx _ hw')
        simp only [q, Fin.cons_zero, norm_div]
        calc ‖Q (T.symm z)‖ / ‖u (T.symm z)‖
            ≤ (C_Q * B) / c_u := div_le_div₀ (by positivity) (hQ_le _ hx _ hw') hc_u hru.2.1
          _ = (C_Q / c_u) * B := by ring
          _ ≤ C * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
      · simp only [q, Fin.cons_succ]
        calc ‖a j' (T.symm z).1‖ ≤ C_N * (C_R * B) := ha_le j' _ (hTs_mem z hz).1
          _ = (C_N * C_R) * B := by ring
          _ ≤ C * B := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
    · rw [Fin.eq_zero i, Fin.sum_univ_succ]
      obtain ⟨hx', hw'⟩ := hTs_mem z hz
      have hx : (T.symm z).1 ∈ ball (0 : Fin n → ℂ) δ_x := ball_subset_ball hδ_x'_le hx'
      have hru := hball_u (hT_in_ru _ hx _ hw')
      have hu_nz : u (T.symm z) ≠ 0 := by
        intro h0; have := hru.2.1; rw [h0, norm_zero] at this; linarith [norm_pos_iff.2 hu0]
      have hdiv := hdiv_eq _ hx _ hw'
      have hGz : g_div (T.symm z) = f 0 z := by simp [g_div]
      have hFz : F₀ z = G₀ (T.symm z) := by simp [G₀]
      rw [hGz] at hdiv
      simp only [q, g, H, Fin.cons_zero, Fin.cons_succ]
      have hsum_R : ∑ j' : Fin m, a j' (T.symm z).1 *
          ∑ k : Fin p, h j' k (T.symm z).1 * (T.symm z).2 ^ (k : ℕ) =
          ∑ k : Fin p, R k (T.symm z).1 * (T.symm z).2 ^ (k : ℕ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ha_eq k _ hx', Finset.sum_mul]
        exact Finset.sum_congr rfl fun j' _ ↦ by ring
      rw [hsum_R, hFz, hru.2.2, hdiv]
      field_simp [hu_nz]

private theorem hasUniformSubmoduleGen_all : ∀ n d, HasUniformSubmoduleGen n d
  | 0, 0 => fun _ ↦ ⟨0, Fin.elim0, 1, zero_lt_one, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun r hr ↦ ⟨min r 1, 1, lt_min hr zero_lt_one, min_le_left _ _, min_le_right _ _,
        zero_lt_one, fun _ _ _ _ _ _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
          fun i ↦ i.elim0⟩⟩⟩
  | 0, 1 => hasUniformSubmoduleGen_zero_one
  | 0, d + 2 => hasUniformSubmoduleGen_rank_succ hasUniformSubmoduleGen_zero_one
      (hasUniformSubmoduleGen_all 0 (d + 1))
  | n + 1, 0 => fun _ ↦ ⟨0, Fin.elim0, 1, zero_lt_one, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun r hr ↦ ⟨min r 1, 1, lt_min hr zero_lt_one, min_le_left _ _, min_le_right _ _,
        zero_lt_one, fun _ _ _ _ _ _ ↦ ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
          fun i ↦ i.elim0⟩⟩⟩
  | n + 1, 1 => hasUniformSubmoduleGen_dim_succ (hasUniformSubmoduleGen_all n)
  | n + 1, d + 2 => hasUniformSubmoduleGen_rank_succ
      (hasUniformSubmoduleGen_dim_succ (hasUniformSubmoduleGen_all n))
      (hasUniformSubmoduleGen_all (n + 1) (d + 1))

/-- **Uniform sup-norm submodule division for holomorphic germs.** Every submodule of `d`-tuples
of holomorphic germs at `0 ∈ ℂⁿ` admits finitely many holomorphic generators on a common ball
around `0` together with uniform sup-norm division bounds on shrinking polydiscs. -/
theorem exists_uniform_submodule_division (n d : ℕ)
    (M : Submodule (TauCeti.analyticGerms ℂ (0 : Fin n → ℂ))
      (Fin d → TauCeti.analyticGerms ℂ (0 : Fin n → ℂ))) :
    ∃ (m : ℕ) (g : Fin m → Fin d → (Fin n → ℂ) → ℂ) (r₀ : ℝ) (hr₀ : 0 < r₀)
      (hg : ∀ j i, AnalyticOnNhd ℂ (g j i) (ball 0 r₀)),
      (∀ j, (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (g j i)
        (hg j i 0 (mem_ball_self hr₀))) ∈ M) ∧
      (∀ (r : ℝ) (hr : 0 < r), ∃ (r' C : ℝ), 0 < r' ∧ r' ≤ r ∧ r' ≤ r₀ ∧ 0 < C ∧
        ∀ (f : Fin d → (Fin n → ℂ) → ℂ) (B : ℝ), 0 ≤ B →
          (hf : ∀ i, AnalyticOnNhd ℂ (f i) (ball 0 r)) →
          (∀ i, ∀ z ∈ ball (0 : Fin n → ℂ) r, ‖f i z‖ ≤ B) →
          (fun i ↦ TauCeti.analyticGerms.ofAnalyticAt (f i)
            (hf i 0 (mem_ball_self hr))) ∈ M →
          ∃ q : Fin m → (Fin n → ℂ) → ℂ,
            (∀ j, AnalyticOnNhd ℂ (q j) (ball 0 r')) ∧
            (∀ j, ∀ z ∈ ball (0 : Fin n → ℂ) r', ‖q j z‖ ≤ C * B) ∧
            (∀ i, ∀ z ∈ ball (0 : Fin n → ℂ) r',
              f i z = ∑ j : Fin m, q j z * g j i z)) :=
  hasUniformSubmoduleGen_all n d M

end UniformSubmodule

end Real
