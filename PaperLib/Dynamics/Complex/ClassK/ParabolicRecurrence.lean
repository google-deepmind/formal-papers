/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Dynamics.Complex.ClassK.Properties

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import PaperLib.Analysis.Complex.HyperbolicDomain
import PaperLib.Analysis.Complex.InnerFunction.Conservativity
import PaperLib.Analysis.Complex.InnerFunction.Ergodic
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
import PaperLib.Dynamics.LocalHolomorphicDynamics.AbelFatou
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Parabolic Recurrence Ingredients for Class $\mathbb{K}$ Maps

Core complex-analytic ingredients for parabolic recurrence on simply connected planar domains:

## Main results

* `Dynamics.exists_pow_deriv_eq_one_of_parabolic_planar`: if $U' \subseteq \mathbb{C}$ is a simply
  connected open set avoiding $0$, $\varphi \colon \mathbb{D} \to U'$ is a holomorphic bijection,
  $g \colon \mathbb{D} \to \mathbb{D}$ is holomorphic, and $F$ is analytic at $0$ with $F(0) = 0$,
  $|F'(0)| = 1$, $\varphi \circ g = F \circ \varphi$, and $\varphi(g^{[n]}(w)) \to 0$ for all
  $w \in \mathbb{D}$, then $F'(0)^q = 1$ for some $q > 0$. The proof takes a holomorphic branch
  $L$ of $\log \circ \varphi$, derives the Bloch bound $(1 - |u|^2)|L'(u)| \le 8\pi$ from Koebe's
  one-quarter theorem, extracts a Montel limit $\Psi$ of $L(g^{[n]}(w)) - L(g^{[n]}(0))$ via
  Schwarz–Pick, and rules out non-roots of unity using density of powers on $S^1$, Rouché's
  theorem, and simple connectivity of $U'$.
* `Dynamics.exists_petal_germs_zero`: local cofactor expansion around $0$ for a
  tangent-to-identity analytic germ $F$ with parabolic petal number $\nu \ge 1$, giving
  $F(uw) = uw\,q(w)$ with $\|(w^\nu q(w)^\nu)^{-1} - (w^\nu)^{-1} - 1\| \le M \|w\|$ on a small
  punctured disk.
* `Dynamics.wideSector` and `Dynamics.sectorParam_mem_wideSector`: the wide $240^\circ$ sector
  $\{W \in \mathbb{C} \mid R_0 < \mathrm{Re}\,W + |\mathrm{Im}\,W| / \sqrt{3}\}$, its basic
  geometric estimates (`Dynamics.wideSector_subset_slitPlane`,
  `Dynamics.norm_ge_of_mem_wideSector`, `Dynamics.abs_arg_lt_two_pi_div_three_of_mem_wideSector`),
  and its holomorphic parametrization $\tau(Z) = R_0 + \exp((4/3)\log Z)$ from
  $\{0 < \mathrm{Re}\,Z\}$.
* `Dynamics.domainHyperbolicDist_rhp_zero_le` and
  `Dynamics.eventually_rhp_step_le_one_div_of_wideSector_orbit`: right half-plane hyperbolic
  distance upper bound and the asymptotic $(3/4)/n \le 1/n$ step bound in right half-plane
  coordinates $Z_n = \exp((3/4)\log(W_n - R_0))$ for any orbit $W_n$ in `wideSector R₀` with
  $W_{n+1} - W_n \to 1$ and $W_n / n \to 1$.
-/

@[expose] public section

namespace Dynamics

open Complex Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped ComplexConjugate ENNReal Manifold OnePoint Real

/-! ### Section 1: Bloch Bound, Circle Density, and Multiplier Root-of-Unity Theorem -/

section MultiplierRootOfUnity

/-- If `L : ℂ → ℂ` is holomorphic and injective on `ball 0 1` and its image omits `L u + c` for
every `u ∈ ball 0 1`, then `(1 - ‖u‖ ^ 2) * ‖deriv L u‖ ≤ 4 * ‖c‖` for all `u ∈ ball 0 1`. -/
private lemma one_sub_sq_mul_norm_deriv_le_of_injOn_omits_add {L : ℂ → ℂ} {c : ℂ}
    (hL_diff : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    (hL_inj : InjOn L (ball (0 : ℂ) 1))
    (homit : ∀ u ∈ ball (0 : ℂ) 1, L u + c ∉ L '' ball (0 : ℂ) 1)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) :
    (1 - ‖u‖ ^ 2) * ‖deriv L u‖ ≤ 4 * ‖c‖ := by
  have h1u : 0 < 1 - ‖u‖ ^ 2 := by
    have hlt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
    nlinarith [norm_nonneg u]
  have hd_ne : deriv L u ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hL_diff isOpen_ball hL_inj hu
  have hL0_ne : deriv L 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hL_diff isOpen_ball hL_inj (mem_ball_self one_pos)
  let L₀ : ℂ → ℂ := fun z ↦ (L z - L 0) / deriv L 0
  have hL₀_sch : IsSchlicht L₀ := by
    refine isSchlicht_iff.mpr ⟨(hL_diff.sub_const _).div_const _, ?_, by simp [L₀], ?_⟩
    · intro z₁ hz₁ z₂ hz₂ hEq
      have h1 : L z₁ - L 0 = L z₂ - L 0 := (div_left_inj₀ hL0_ne).mp hEq
      exact hL_inj hz₁ hz₂ (sub_left_inj.mp h1)
    · have hL0_at := hL_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      have hd : HasDerivAt L₀ (deriv L 0 / deriv L 0) 0 :=
        (hL0_at.hasDerivAt.sub_const (L 0)).div_const (deriv L 0)
      rw [hd.deriv, div_self hL0_ne]
  have hren_sch : IsSchlicht (moebiusRenorm L₀ u) := isSchlicht_moebiusRenorm hL₀_sch hu
  have hquarter : (1 / 4 : ℝ) ≤ koebeRadius (moebiusRenorm L₀ u '' ball (0 : ℂ) 1) :=
    quarter_le_koebeRadius_of_isSchlicht hren_sch
  have hdL₀ : deriv L₀ u = deriv L u / deriv L 0 :=
    (((hL_diff.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt.sub_const (L 0)).div_const
      (deriv L 0)).deriv
  have hden_ne : ((1 - (‖u‖ : ℂ) ^ 2) * deriv L u) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast h1u.ne') hd_ne
  let w_out : ℂ := c / ((1 - (‖u‖ : ℂ) ^ 2) * deriv L u)
  have hw_notMem : w_out ∉ moebiusRenorm L₀ u '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hz_eq⟩
    let φ : ℂ → ℂ := fun w ↦ (w + u) / (1 + starRingEnd ℂ u * w)
    have hφ_mem : φ z ∈ ball (0 : ℂ) 1 := by
      have hu' : ‖-u‖ < 1 := by simpa [mem_ball_zero_iff] using hu
      have hmaps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hu' hz
      simpa [φ, sub_neg_eq_add] using hmaps
    have hren_eq : moebiusRenorm L₀ u z = (L (φ z) - L u) / ((1 - (‖u‖ : ℂ) ^ 2) * deriv L u) := by
      rw [moebiusRenorm_apply, hdL₀]
      simp only [L₀, φ]
      field_simp [hL0_ne, hden_ne]
      ring
    rw [hren_eq] at hz_eq
    have hsub : L (φ z) - L u = c := (div_left_inj₀ hden_ne).mp hz_eq
    exact homit u hu ⟨φ z, hφ_mem, eq_add_of_sub_eq' hsub⟩
  have hle_norm : (1 / 4 : ℝ) ≤ ‖w_out‖ := by
    rw [koebeRadius_def] at hquarter
    have h1 := hquarter.trans (Metric.infDist_le_dist_of_mem (x := (0 : ℂ)) hw_notMem)
    simpa [dist_zero_left] using h1
  have hnorm_w : ‖w_out‖ = ‖c‖ / ((1 - ‖u‖ ^ 2) * ‖deriv L u‖) := by
    dsimp only [w_out]
    rw [norm_div, norm_mul,
      show ((1 : ℂ) - (‖u‖ : ℂ) ^ 2) = ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg h1u.le]
  rw [hnorm_w, le_div_iff₀ (mul_pos h1u (norm_pos_iff.mpr hd_ne))] at hle_norm
  linarith

/-- Integrating the Bloch bound `(1 - ‖u‖ ^ 2) * ‖deriv L u‖ ≤ B` along hyperbolic geodesics yields
`‖L u - L v‖ ≤ 2 * B * TauCeti.hyperbolicDist u v` for all `u, v ∈ ball 0 1`. -/
private lemma norm_sub_le_of_bloch_bound {L : ℂ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hL_diff : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    (hbloch : ∀ u ∈ ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) * ‖deriv L u‖ ≤ B)
    {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    ‖L u - L v‖ ≤ 2 * B * TauCeti.hyperbolicDist u v := by
  let m : ℂ → ℂ := fun w ↦ (w + v) / (1 + starRingEnd ℂ v * w)
  have hv' : ‖-v‖ < 1 := by simpa [mem_ball_zero_iff] using hv
  have hm_maps : MapsTo m (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    simpa [m, sub_neg_eq_add] using TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hv' hw
  have hm_diff : DifferentiableOn ℂ m (ball (0 : ℂ) 1) := fun w hw ↦ by
    simpa [m, sub_neg_eq_add] using
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hv' w hw)
  let w₀ : ℂ := (u - v) / (1 - starRingEnd ℂ v * u)
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hv) hu
  have hm_w₀ : m w₀ = u := by
    simpa [m, w₀, sub_neg_eq_add] using
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (mem_ball_zero_iff.mp hv) hu
  have hm_0 : m 0 = v := by simp [m]
  let H : ℂ → ℂ := L ∘ m
  have hH_diff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) := hL_diff.comp hm_diff hm_maps
  have hH_bloch : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv H z‖ ≤ B := fun z hz ↦ by
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hm_diff hm_maps hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have h1m : 0 < 1 - ‖m z‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp (hm_maps hz), norm_nonneg (m z)]
    have hderiv_H : deriv H z = deriv L (m z) * deriv m z :=
      deriv_comp z (hL_diff.differentiableAt (isOpen_ball.mem_nhds (hm_maps hz)))
        (hm_diff.differentiableAt (isOpen_ball.mem_nhds hz))
    rw [hderiv_H, norm_mul]
    have hmul : (1 - ‖z‖ ^ 2) * ‖deriv m z‖ ≤ 1 - ‖m z‖ ^ 2 := by
      have h1 := (div_le_div_iff₀ h1m h1z).mp hsp
      linarith
    calc (1 - ‖z‖ ^ 2) * (‖deriv L (m z)‖ * ‖deriv m z‖)
        = ‖deriv L (m z)‖ * ((1 - ‖z‖ ^ 2) * ‖deriv m z‖) := by ring
      _ ≤ ‖deriv L (m z)‖ * (1 - ‖m z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (norm_nonneg _)
      _ = (1 - ‖m z‖ ^ 2) * ‖deriv L (m z)‖ := mul_comm _ _
      _ ≤ B := hbloch (m z) (hm_maps hz)
  have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀_ball
  let γ : ℝ → ℂ := fun t ↦ H ((t : ℂ) * w₀) - H 0
  let g : ℝ → ℝ := fun t ↦ 2 * B * Real.artanh (t * ‖w₀‖)
  have hderiv_γ : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt γ (deriv H ((t : ℂ) * w₀) * w₀) (Ici t) t := fun t ht ↦ by
    have hmem : (t : ℂ) * w₀ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg w₀]
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w₀) w₀ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w₀
    have h2 := (hH_diff.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt
    exact ((h2.comp t h1).sub_const (H 0)).hasDerivWithinAt
  have hderiv_g : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt g (2 * B * (‖w₀‖ / (1 - (t * ‖w₀‖) ^ 2))) (Ici t) t :=
    fun t ht ↦ by
      have hlt1 : t * ‖w₀‖ < 1 := by nlinarith [ht.1, ht.2, norm_nonneg w₀]
      have hgt_neg1 : -1 < t * ‖w₀‖ := by nlinarith [ht.1, norm_nonneg w₀]
      have hpos1 : 0 < 1 + t * ‖w₀‖ := by linarith
      have hpos2 : 0 < 1 - t * ‖w₀‖ := by linarith
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s * ‖w₀‖) / (1 - s * ‖w₀‖)))
          (2 * ‖w₀‖ / (1 - (t * ‖w₀‖) ^ 2)) t := by
        have ha : HasDerivAt (fun s : ℝ ↦ 1 + s * ‖w₀‖) ‖w₀‖ t := by
          simpa using ((hasDerivAt_id t).mul_const ‖w₀‖).const_add 1
        have hb : HasDerivAt (fun s : ℝ ↦ 1 - s * ‖w₀‖) (-‖w₀‖) t := by
          simpa using ((hasDerivAt_id t).mul_const ‖w₀‖).const_sub 1
        have hdiv := ha.div hb hpos2.ne'
        have hlog := hdiv.log (div_pos hpos1 hpos2).ne'
        refine hlog.congr_deriv ?_
        simp only [Pi.div_apply]
        field_simp [hpos1.ne', hpos2.ne', show 1 - (t * ‖w₀‖) ^ 2 ≠ 0 by nlinarith]
        ring
      have heq_ev : g =ᶠ[𝓝 t]
          fun s : ℝ ↦ B * Real.log ((1 + s * ‖w₀‖) / (1 - s * ‖w₀‖)) := by
        have hopen : IsOpen {s : ℝ | -1 < s * ‖w₀‖ ∧ s * ‖w₀‖ < 1} :=
          (isOpen_lt continuous_const (continuous_id.mul continuous_const)).inter
            (isOpen_lt (continuous_id.mul continuous_const) continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hgt_neg1, hlt1⟩] with s hs
        dsimp only [g]
        rw [Real.artanh_eq_half_log ⟨hs.1.le, hs.2.le⟩]; ring
      have hfinal := (h1.const_mul B).congr_of_eventuallyEq heq_ev
      exact (hfinal.congr_deriv (by ring)).hasDerivWithinAt
  have hcont_γ : ContinuousOn γ (Icc 0 1) := by
    refine (hH_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ ?_).sub continuousOn_const
    rw [mem_ball_zero_iff, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg w₀]
  have hcont_g : ContinuousOn g (Icc 0 1) := fun t ht ↦ by
    have hlt1 : t * ‖w₀‖ < 1 := by nlinarith [ht.1, ht.2, norm_nonneg w₀]
    have hgt_neg1 : -1 < t * ‖w₀‖ := by nlinarith [ht.1, norm_nonneg w₀]
    have hpos1 : 0 < 1 + t * ‖w₀‖ := by linarith
    have hpos2 : 0 < 1 - t * ‖w₀‖ := by linarith
    have heq_ev : g =ᶠ[𝓝 t]
        fun s : ℝ ↦ B * Real.log ((1 + s * ‖w₀‖) / (1 - s * ‖w₀‖)) := by
      have hopen : IsOpen {s : ℝ | -1 < s * ‖w₀‖ ∧ s * ‖w₀‖ < 1} :=
        (isOpen_lt continuous_const (continuous_id.mul continuous_const)).inter
          (isOpen_lt (continuous_id.mul continuous_const) continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hgt_neg1, hlt1⟩] with s hs
      dsimp only [g]
      rw [Real.artanh_eq_half_log ⟨hs.1.le, hs.2.le⟩]; ring
    have hc : ContinuousAt (fun s : ℝ ↦ B * Real.log ((1 + s * ‖w₀‖) / (1 - s * ‖w₀‖))) t :=
      continuousAt_const.mul (((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hpos2.ne').log
        (div_pos hpos1 hpos2).ne')
    exact (hc.congr heq_ev.symm).continuousWithinAt
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hcont_γ hderiv_γ
    (by simp [γ, g]) hcont_g hderiv_g (fun s hs ↦ by
      have hmem : (s : ℂ) * w₀ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg w₀]
      have hsw_lt : s * ‖w₀‖ < 1 := by nlinarith [hs.1, hs.2, norm_nonneg w₀]
      have hsw_nn : 0 ≤ s * ‖w₀‖ := mul_nonneg hs.1 (norm_nonneg w₀)
      have h1s : 0 < 1 - (s * ‖w₀‖) ^ 2 := by nlinarith
      have hb := hH_bloch ((s : ℂ) * w₀) hmem
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1] at hb
      rw [norm_mul]
      have hle1 : ‖deriv H ((s : ℂ) * w₀)‖ ≤ B / (1 - (s * ‖w₀‖) ^ 2) :=
        (le_div_iff₀ h1s).mpr (by linarith)
      have hle2 := mul_le_mul_of_nonneg_right hle1 (norm_nonneg w₀)
      have hle3 : B / (1 - (s * ‖w₀‖) ^ 2) * ‖w₀‖ ≤ 2 * B * (‖w₀‖ / (1 - (s * ‖w₀‖) ^ 2)) := by
        have hnn : 0 ≤ B * (‖w₀‖ / (1 - (s * ‖w₀‖) ^ 2)) := by positivity
        linarith [show B / (1 - (s * ‖w₀‖) ^ 2) * ‖w₀‖ =
          B * (‖w₀‖ / (1 - (s * ‖w₀‖) ^ 2)) by ring]
      exact hle2.trans hle3) (right_mem_Icc.mpr zero_le_one)
  simp only [γ, g, Complex.ofReal_one, one_mul, H, Function.comp_apply, hm_w₀, hm_0] at h1
  have hhyp : TauCeti.hyperbolicDist u v = Real.artanh ‖w₀‖ := by
    rw [TauCeti.hyperbolicDist_def, TauCeti.pseudoHyperbolicExpr_def]
  rw [hhyp]
  exact h1

/-- Elementary pigeonhole density on the unit circle: if `‖lam‖ = 1` and `lam ^ q ≠ 1` for all
`q > 0`, then `{lam ^ m | m : ℕ}` is dense in `Metric.sphere (0 : ℂ) 1`. -/
private lemma dense_powers_sphere_of_not_rootOfUnity {lam : ℂ} (hnorm : ‖lam‖ = 1)
    (hnot : ∀ q : ℕ, 0 < q → lam ^ q ≠ 1) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ‖lam ^ m - ξ‖ < ε := by
  have hpow_norm : ∀ n : ℕ, ‖lam ^ n‖ = 1 := fun n ↦ by rw [norm_pow, hnorm, one_pow]
  -- Cover the compact circle `sphere 0 1` by finitely many balls of radius `ε / 4`:
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
    (fun c : {c : ℂ // c ∈ Metric.sphere (0 : ℂ) 1} ↦ ball c.val (ε / 4))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hε4⟩)
  -- By pigeonhole, two distinct powers `lam ^ a`, `lam ^ b` (`a < b`) lie in the same ball:
  have hpair : ∃ a b : ℕ, a < b ∧ ‖lam ^ b - lam ^ a‖ < ε / 2 := by
    have hmap : ∀ n : ℕ, ∃ c ∈ t, lam ^ n ∈ ball c.val (ε / 4) := fun n ↦ by
      have hmem := ht (mem_sphere_zero_iff_norm.mpr (hpow_norm n))
      simpa only [mem_iUnion, exists_prop] using hmem
    choose c hct hcb using hmap
    obtain ⟨a, b, hab, hceq⟩ := Finite.exists_ne_map_eq_of_infinite
      (f := fun n : ℕ ↦ (⟨c n, hct n⟩ : t))
    have hdist : ‖lam ^ b - lam ^ a‖ < ε / 2 := by
      have h1 : dist (lam ^ b) (c b).val < ε / 4 := mem_ball.mp (hcb b)
      have h2 : dist (lam ^ a) (c a).val < ε / 4 := mem_ball.mp (hcb a)
      have hce : (c a).val = (c b).val := congrArg (fun x : t ↦ x.val.val) hceq
      rw [← hce] at h1
      calc ‖lam ^ b - lam ^ a‖ = dist (lam ^ b) (lam ^ a) := (dist_eq_norm _ _).symm
        _ ≤ dist (lam ^ b) (c a).val + dist (c a).val (lam ^ a) := dist_triangle _ _ _
        _ < ε / 4 + ε / 4 := by rw [dist_comm (c a).val]; linarith
        _ = ε / 2 := by ring
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, hdist⟩
    · exact ⟨b, a, hgt, by rwa [norm_sub_rev]⟩
  obtain ⟨a, b, hab, hdiff⟩ := hpair
  set k : ℕ := b - a
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hab
  set μ : ℂ := lam ^ k
  have hμ_norm : ‖μ‖ = 1 := hpow_norm k
  have hμ_ne1 : μ ≠ 1 := hnot k hk_pos
  have hμ_close : ‖μ - 1‖ < ε / 2 := by
    have hmul : lam ^ b - lam ^ a = lam ^ a * (μ - 1) := by
      dsimp only [μ, k]; rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab.le]
    rw [hmul, norm_mul, hpow_norm a, one_mul] at hdiff
    exact hdiff
  -- Express `μ = exp (θ * I)` with `0 < |θ| ≤ π`:
  set θ : ℝ := Complex.arg μ
  have hμ_exp : μ = Complex.exp ((θ : ℂ) * I) := by
    simpa [θ, hμ_norm] using (Complex.norm_mul_exp_arg_mul_I μ).symm
  have hθ_ne0 : θ ≠ 0 := fun h0 ↦ hμ_ne1 (by simp [hμ_exp, h0])
  have hθ_le_pi : |θ| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg μ).le, Complex.arg_le_pi μ⟩
  set φ : ℝ := Complex.arg ξ
  have hξ_exp : ξ = Complex.exp ((φ : ℂ) * I) := by
    simpa [φ, hξ] using (Complex.norm_mul_exp_arg_mul_I ξ).symm
  -- Chord-to-arc bound `|θ| ≤ (π / 2) * ‖μ - 1‖`:
  have hstep_arc : |θ| ≤ (π / 2) * ‖μ - 1‖ := by
    have hsin : ‖μ - 1‖ = 2 * |Real.sin (θ / 2)| := by
      have hexp0 : Complex.exp ((θ : ℂ) * I) - 1 =
          Complex.exp (((θ / 2 : ℝ) : ℂ) * I) *
            (Complex.exp (((θ / 2 : ℝ) : ℂ) * I) - Complex.exp (-(((θ / 2 : ℝ) : ℂ) * I))) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
          show ((θ / 2 : ℝ) : ℂ) * I + ((θ / 2 : ℝ) : ℂ) * I = (θ : ℂ) * I by push_cast; ring,
          add_neg_cancel, Complex.exp_zero]
      rw [hμ_exp, hexp0, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hsub : Complex.exp (((θ / 2 : ℝ) : ℂ) * I) - Complex.exp (-(((θ / 2 : ℝ) : ℂ) * I)) =
          2 * I * (Real.sin (θ / 2) : ℂ) := by
        rw [Complex.exp_mul_I, show -(((θ / 2 : ℝ) : ℂ) * I) = ((-(θ / 2) : ℝ) : ℂ) * I by
          push_cast; ring, Complex.exp_mul_I]
        simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    have hle2 : |θ / 2| ≤ π / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
    have hjord : (2 / π) * |θ / 2| ≤ |Real.sin (θ / 2)| := Real.mul_abs_le_abs_sin hle2
    rw [hsin]
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hjord
    have hpi : 0 < π := Real.pi_pos
    have hmul := mul_le_mul_of_nonneg_left hjord hpi.le
    field_simp [hpi.ne'] at hmul ⊢
    linarith
  -- Choose `j : ℕ` so that `j * θ` is within `|θ|` of `φ + 2π * n` for some `n : ℤ`:
  have hex_j : ∃ j : ℕ, ∃ n : ℤ, |(j : ℝ) * θ - (φ + (n : ℝ) * (2 * π))| ≤ |θ| := by
    rcases lt_or_gt_of_ne hθ_ne0 with hneg | hpos
    · let n : ℤ := ⌊-φ / (2 * π)⌋ - 1
      have htarget_le : φ + (n : ℝ) * (2 * π) ≤ 0 := by
        have h1 : (n : ℝ) ≤ -φ / (2 * π) := by
          dsimp only [n]; push_cast; linarith [Int.floor_le (-φ / (2 * π))]
        have h2 := (le_div_iff₀ Real.two_pi_pos).mp h1
        linarith
      let j : ℕ := Nat.floor (-(φ + (n : ℝ) * (2 * π)) / (-θ))
      refine ⟨j, n, ?_⟩
      have hnn : 0 ≤ -(φ + (n : ℝ) * (2 * π)) / (-θ) := div_nonneg (by linarith) (by linarith)
      have hj1 : (j : ℝ) ≤ -(φ + (n : ℝ) * (2 * π)) / (-θ) := Nat.floor_le hnn
      have hj2 : -(φ + (n : ℝ) * (2 * π)) / (-θ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 := (le_div_iff₀ (neg_pos.mpr hneg)).mp hj1
      have h2 := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hj2
      rw [abs_of_neg hneg, abs_le]; constructor <;> linarith
    · let n : ℤ := ⌈-φ / (2 * π)⌉ + 1
      have htarget_ge : 0 ≤ φ + (n : ℝ) * (2 * π) := by
        have h1 : -φ / (2 * π) ≤ (n : ℝ) := by
          dsimp only [n]; push_cast; linarith [Int.le_ceil (-φ / (2 * π))]
        have h2 := (div_le_iff₀ Real.two_pi_pos).mp h1
        linarith
      let j : ℕ := Nat.floor ((φ + (n : ℝ) * (2 * π)) / θ)
      refine ⟨j, n, ?_⟩
      have hnn : 0 ≤ (φ + (n : ℝ) * (2 * π)) / θ := div_nonneg htarget_ge hpos.le
      have hj1 : (j : ℝ) ≤ (φ + (n : ℝ) * (2 * π)) / θ := Nat.floor_le hnn
      have hj2 : (φ + (n : ℝ) * (2 * π)) / θ < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 := (le_div_iff₀ hpos).mp hj1
      have h2 := (div_lt_iff₀ hpos).mp hj2
      rw [abs_of_pos hpos, abs_le]; constructor <;> linarith
  obtain ⟨j, n, hjn⟩ := hex_j
  refine ⟨k * j, ?_⟩
  rw [pow_mul]
  change ‖μ ^ j - ξ‖ < ε
  have hμj : μ ^ j = Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * I) := by
    rw [hμ_exp, ← exp_natCast_mul]; congr 1; push_cast; ring
  have hξn : ξ = Complex.exp (((φ + (n : ℝ) * (2 * π) : ℝ) : ℂ) * I) := by
    rw [hξ_exp, show (((φ + (n : ℝ) * (2 * π) : ℝ) : ℂ) * I) =
      (φ : ℂ) * I + (n : ℂ) * (2 * (π : ℂ) * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨n, rfl⟩, mul_one]
  rw [hμj, hξn]
  have hdist_exp : ∀ x y : ℝ,
      ‖Complex.exp ((x : ℂ) * I) - Complex.exp ((y : ℂ) * I)‖ ≤ |x - y| := by
    intro x y
    have hdiff : Complex.exp ((x : ℂ) * I) - Complex.exp ((y : ℂ) * I) =
        Complex.exp ((y : ℂ) * I) * (Complex.exp (((x - y : ℝ) : ℂ) * I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have h1 : Complex.exp (((x - y : ℝ) : ℂ) * I) - 1 =
        Complex.exp ((((x - y) / 2 : ℝ) : ℂ) * I) * (2 * I * (Real.sin ((x - y) / 2) : ℂ)) := by
      rw [show (2 : ℂ) * I * (Real.sin ((x - y) / 2) : ℂ) =
        Complex.exp ((((x - y) / 2 : ℝ) : ℂ) * I) - Complex.exp (-((((x - y) / 2 : ℝ) : ℂ) * I)) by
          rw [Complex.exp_mul_I, show -((((x - y) / 2 : ℝ) : ℂ) * I) =
            ((-((x - y) / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
          simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
          push_cast; ring]
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
        show (((x - y) / 2 : ℝ) : ℂ) * I + (((x - y) / 2 : ℝ) : ℂ) * I =
          ((x - y : ℝ) : ℂ) * I by push_cast; ring,
        add_neg_cancel, Complex.exp_zero]
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hsin_le : |Real.sin ((x - y) / 2)| ≤ |(x - y) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hsin_le
    linarith
  calc ‖Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * I) -
          Complex.exp (((φ + (n : ℝ) * (2 * π) : ℝ) : ℂ) * I)‖
      ≤ |(j : ℝ) * θ - (φ + (n : ℝ) * (2 * π))| := hdist_exp _ _
    _ ≤ |θ| := hjn
    _ ≤ (π / 2) * ‖μ - 1‖ := hstep_arc
    _ < (π / 2) * (ε / 2) := mul_lt_mul_of_pos_left hμ_close (by positivity)
    _ < ε := by nlinarith [Real.pi_lt_four]

/-- A planar simply connected open set `U' ⊆ ℂ` avoiding `0` cannot contain any circle
`Metric.sphere 0 r` (`0 < r`). -/
private lemma not_sphere_subset_of_isSimplyConnected {U' : Set ℂ} (hU'_open : IsOpen U')
    (hU'_sc : IsSimplyConnected U') (h0 : (0 : ℂ) ∉ U') {r : ℝ} (hr : 0 < r) :
    ¬ Metric.sphere (0 : ℂ) r ⊆ U' := by
  intro hsub
  have hfill : (0 : ℂ) ∈ TauCeti.filledHull U' := by
    rw [TauCeti.mem_filledHull_iff]
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := r)).subset ?_
    have hdisj : Disjoint (Metric.ball (0 : ℂ) r) (Metric.closedBall (0 : ℂ) r)ᶜ :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 (Metric.ball_subset_closedBall h1)
    have hcov : connectedComponentIn U'ᶜ 0 ⊆
        Metric.ball (0 : ℂ) r ∪ (Metric.closedBall (0 : ℂ) r)ᶜ := fun w hw ↦ by
      have hwc : w ∉ U' := connectedComponentIn_subset _ _ hw
      by_cases hlt : ‖w‖ < r
      · exact Or.inl (mem_ball_zero_iff.mpr hlt)
      · refine Or.inr fun hle ↦ hwc (hsub ?_)
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.mp hle) (not_lt.mp hlt)
    have hleft := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl hdisj hcov
      ⟨0, mem_connectedComponentIn h0, Metric.mem_ball_self hr⟩
    exact hleft.trans Metric.ball_subset_closedBall
  exact h0 (hU'_sc.filledHull_subset hU'_open hfill)

/-- **Planar Multiplier Root-of-Unity Lemma**: if `U' ⊆ ℂ` is a planar open simply connected domain
avoiding `0`, `φ : ball 0 1 → U'` is a holomorphic bijection, `g : ball 0 1 → ball 0 1` is
holomorphic, `F : ℂ → ℂ` is analytic at `0` with `F 0 = 0`, `φ (g w) = F (φ w)` on `ball 0 1`,
`F^[n] z → 0` for all `z ∈ U'`, and `‖deriv F 0‖ = 1`, then `deriv F 0` is a root of unity:
`∃ q : ℕ, 0 < q ∧ (deriv F 0) ^ q = 1`. -/
theorem exists_pow_deriv_eq_one_of_parabolic_planar
    {U' : Set ℂ} {φ g F : ℂ → ℂ}
    (hU'_open : IsOpen U') (hU'_sc : IsSimplyConnected U') (h0_notU' : (0 : ℂ) ∉ U')
    (hφ_bij : BijOn φ (ball (0 : ℂ) 1) U')
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hF_an : AnalyticAt ℂ F 0) (hF0 : F 0 = 0)
    (hconj : ∀ w ∈ ball (0 : ℂ) 1, φ (g w) = F (φ w))
    (hlim : ∀ w ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ φ (g^[n] w)) atTop (𝓝 0))
    (hnorm1 : ‖deriv F 0‖ = 1) :
    ∃ q : ℕ, 0 < q ∧ (deriv F 0) ^ q = 1 := by
  by_contra hnot_root
  push Not at hnot_root
  have hball_sc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self one_pos⟩
  have hφ_ne0 : ∀ w ∈ ball (0 : ℂ) 1, φ w ≠ 0 := fun w hw h0 ↦ h0_notU' (h0 ▸ hφ_bij.mapsTo hw)
  have hφ_not0 : (0 : ℂ) ∉ φ '' ball (0 : ℂ) 1 := by
    rintro ⟨w, hw, h0⟩; exact hφ_ne0 w hw h0
  obtain ⟨L, hL_diff, hL_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hball_sc isOpen_ball hφ_diff hφ_not0
  have hL_exp_apply : ∀ w ∈ ball (0 : ℂ) 1, Complex.exp (L w) = φ w := fun w hw ↦ hL_exp hw
  have hL_inj : InjOn L (ball (0 : ℂ) 1) := fun w₁ hw₁ w₂ hw₂ hEq ↦
    hφ_bij.injOn hw₁ hw₂ (by rw [← hL_exp_apply w₁ hw₁, ← hL_exp_apply w₂ hw₂, hEq])
  have hL_omit : ∀ u ∈ ball (0 : ℂ) 1, L u + 2 * (π : ℂ) * I ∉ L '' ball (0 : ℂ) 1 := by
    rintro u hu ⟨v, hv, hEq⟩
    have hφeq : φ v = φ u := by
      rw [← hL_exp_apply v hv, ← hL_exp_apply u hu, hEq, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    have hvu : v = u := hφ_bij.injOn hv hu hφeq
    rw [hvu] at hEq
    have h0 : (2 * (π : ℂ) * I) = 0 := by linear_combination -hEq
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero h0
  have hbloch : ∀ u ∈ ball (0 : ℂ) 1, (1 - ‖u‖ ^ 2) * ‖deriv L u‖ ≤ 8 * π := fun u hu ↦ by
    have h1 := one_sub_sq_mul_norm_deriv_le_of_injOn_omits_add hL_diff hL_inj hL_omit hu
    have hnormc : ‖2 * (π : ℂ) * I‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [hnormc] at h1; linarith
  have hgn_maps : ∀ n : ℕ, MapsTo (g^[n]) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun n ↦ hg_maps.iterate n
  have hgn_diff : ∀ n : ℕ, DifferentiableOn ℂ (g^[n]) (ball (0 : ℂ) 1) := fun n ↦ by
    induction n with
    | zero => exact differentiableOn_id
    | succ n ih => rw [Function.iterate_succ']; exact hg_diff.comp ih (hgn_maps n)
  let Ln : ℕ → ℂ → ℂ := fun n w ↦ L (g^[n] w) - L (g^[n] 0)
  have hLn_diff : ∀ n : ℕ, DifferentiableOn ℂ (Ln n) (ball (0 : ℂ) 1) := fun n ↦
    (hL_diff.comp (hgn_diff n) (hgn_maps n)).sub_const _
  have hLn_bdd : TauCeti.IsLocallyBoundedOn Ln (ball (0 : ℂ) 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hKB hKcpt
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ h ↦ False.elim h⟩
    · obtain ⟨w_max, hw_max, hmax⟩ := hKcpt.exists_isMaxOn hKne continuous_norm.continuousOn
      have hmax_lt : ‖w_max‖ < 1 := mem_ball_zero_iff.mp (hKB hw_max)
      refine ⟨16 * π * TauCeti.hyperbolicDist w_max 0, fun n w hw ↦ ?_⟩
      have hwB : w ∈ ball (0 : ℂ) 1 := hKB hw
      have hbl := norm_sub_le_of_bloch_bound (by positivity : 0 ≤ 8 * π) hL_diff hbloch
        (hgn_maps n hwB) (hgn_maps n (mem_ball_self one_pos))
      have hsp := TauCeti.hyperbolicDist_map_le (hgn_diff n) (hgn_maps n)
        hwB (mem_ball_self one_pos)
      have hmono : TauCeti.hyperbolicDist w 0 ≤ TauCeti.hyperbolicDist w_max 0 := by
        rw [TauCeti.hyperbolicDist_zero_right, TauCeti.hyperbolicDist_zero_right]
        exact Real.artanh_le_artanh (by linarith [norm_nonneg w]) hmax_lt (hmax hw)
      calc ‖Ln n w‖ ≤ 2 * (8 * π) * TauCeti.hyperbolicDist (g^[n] w) (g^[n] 0) := hbl
        _ ≤ 2 * (8 * π) * TauCeti.hyperbolicDist w 0 :=
            mul_le_mul_of_nonneg_left hsp (by positivity)
        _ ≤ 2 * (8 * π) * TauCeti.hyperbolicDist w_max 0 :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = 16 * π * TauCeti.hyperbolicDist w_max 0 := by ring
  obtain ⟨sub, Ψ, hsub, hΨ_diff, hΨ_conv⟩ := TauCeti.montel isOpen_ball hLn_diff hLn_bdd
  let h : ℂ → ℂ := fun w ↦ Complex.exp (Ψ w)
  let hn : ℕ → ℂ → ℂ := fun k w ↦ φ (g^[sub k] w) / φ (g^[sub k] 0)
  have hhn_eq : ∀ k : ℕ, ∀ w ∈ ball (0 : ℂ) 1, hn k w = Complex.exp (Ln (sub k) w) :=
    fun k w hw ↦ by
      dsimp only [hn, Ln]
      rw [Complex.exp_sub, hL_exp_apply _ (hgn_maps (sub k) hw),
        hL_exp_apply _ (hgn_maps (sub k) (mem_ball_self one_pos))]
  have hh0 : h 0 = 1 := by
    have h0_seq : Tendsto (fun k : ℕ ↦ Ln (sub k) 0) atTop (𝓝 (0 : ℂ)) :=
      tendsto_const_nhds.congr fun k ↦ by dsimp only [Ln]; rw [sub_self]
    have hΨ0 : Ψ 0 = 0 :=
      tendsto_nhds_unique (hΨ_conv.tendsto_at (mem_ball_self one_pos)) h0_seq
    simp [h, hΨ0]
  have hhn_conv : TendstoLocallyUniformlyOn hn h atTop (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKB hKcpt
    have hunif :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hΨ_conv K hKB hKcpt
    have hΨ_bd : ∃ M : ℝ, ∀ w ∈ K, ‖Ψ w‖ ≤ M := by
      obtain ⟨M, hM⟩ := hKcpt.exists_bound_of_continuousOn (hΨ_diff.continuousOn.mono hKB)
      exact ⟨max M 0, fun w hw ↦ (hM w hw).trans (le_max_left M 0)⟩
    obtain ⟨M, hM⟩ := hΨ_bd
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    set δ : ℝ := min 1 (ε / (2 * Real.exp (M + 1)))
    have hδ : 0 < δ := lt_min one_pos (by positivity)
    filter_upwards [hunif δ hδ] with k hk w hw
    rw [hhn_eq k w (hKB hw)]
    have hsub_lt : ‖Ln (sub k) w - Ψ w‖ < δ := by
      simpa [dist_eq_norm, norm_sub_rev] using hk w hw
    have hsub_le1 : ‖Ln (sub k) w - Ψ w‖ ≤ 1 := hsub_lt.le.trans (min_le_left _ _)
    have hexp_diff : Complex.exp (Ln (sub k) w) - Complex.exp (Ψ w) =
        Complex.exp (Ψ w) * (Complex.exp (Ln (sub k) w - Ψ w) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    have hnorm_e : ‖Complex.exp (Ln (sub k) w - Ψ w) - 1‖ ≤ 2 * ‖Ln (sub k) w - Ψ w‖ :=
      (Complex.norm_exp_sub_one_le (by linarith : ‖Ln (sub k) w - Ψ w‖ ≤ 1)).trans (by linarith)
    have hnorm_Ψ : ‖Complex.exp (Ψ w)‖ ≤ Real.exp (M + 1) := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm (Ψ w)).trans ((hM w hw).trans (by linarith)))
    rw [dist_comm, dist_eq_norm, hexp_diff, norm_mul]
    calc ‖Complex.exp (Ψ w)‖ * ‖Complex.exp (Ln (sub k) w - Ψ w) - 1‖
        ≤ Real.exp (M + 1) * (2 * ‖Ln (sub k) w - Ψ w‖) :=
          mul_le_mul hnorm_Ψ hnorm_e (norm_nonneg _) (Real.exp_pos _).le
      _ < Real.exp (M + 1) * (2 * δ) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsub_lt two_pos) (Real.exp_pos _)
      _ ≤ ε := by
          have h1 : δ ≤ ε / (2 * Real.exp (M + 1)) := min_le_right _ _
          have hpos : 0 < 2 * Real.exp (M + 1) := by positivity
          have h2 := (le_div_iff₀ hpos).mp h1
          linarith
  -- Show `h (g w) = deriv F 0 * h w` for all `w ∈ ball 0 1`:
  set lam : ℂ := deriv F 0
  have hh_conj : ∀ w ∈ ball (0 : ℂ) 1, h (g w) = lam * h w := by
    intro w hw
    have h1 : Tendsto (fun k : ℕ ↦ hn k (g w)) atTop (𝓝 (h (g w))) :=
      hhn_conv.tendsto_at (hg_maps hw)
    have h2 : Tendsto (fun k : ℕ ↦ hn k w) atTop (𝓝 (h w)) := hhn_conv.tendsto_at hw
    have hslope : Tendsto (fun z : ℂ ↦ F z / z) (𝓝[≠] 0) (𝓝 lam) := by
      have hd := hasDerivAt_iff_tendsto_slope.mp hF_an.differentiableAt.hasDerivAt
      exact hd.congr fun z ↦ by simp [slope_def_field, hF0]
    have hratio : Tendsto (fun k : ℕ ↦ F (φ (g^[sub k] w)) / φ (g^[sub k] w)) atTop (𝓝 lam) := by
      refine hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨(hlim w hw).comp hsub.tendsto_atTop, ?_⟩)
      exact Eventually.of_forall fun k ↦ hφ_ne0 _ (hgn_maps (sub k) hw)
    have hprod : Tendsto (fun k : ℕ ↦ hn k (g w)) atTop (𝓝 (lam * h w)) := by
      refine (hratio.mul h2).congr fun k ↦ ?_
      dsimp only [hn]
      rw [← Function.iterate_succ_apply g (sub k) w, Function.iterate_succ_apply' g (sub k) w,
        hconj _ (hgn_maps (sub k) hw)]
      have hne := hφ_ne0 _ (hgn_maps (sub k) hw)
      field_simp [hne]
    exact tendsto_nhds_unique h1 hprod
  -- If `h` were constant on `ball 0 1`, `h (g 0) = h 0 = 1` would force `lam = 1`, contradicting
  -- `hnot_root 1`:
  have hh_an : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := hΨ_diff.cexp.analyticOnNhd isOpen_ball
  have hh_open : IsOpen (h '' ball (0 : ℂ) 1) := by
    rcases hh_an.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | hopen
    · exfalso
      have h1 := hh_conj 0 (mem_ball_self one_pos)
      rw [hc (g 0) (hg_maps (mem_ball_self one_pos)), hc 0 (mem_ball_self one_pos),
        ← hc 0 (mem_ball_self one_pos), hh0, mul_one] at h1
      exact hnot_root 1 one_pos (by simpa [lam] using h1.symm)
    · exact hopen (ball (0 : ℂ) 1) Subset.rfl isOpen_ball
  -- By openness at `h 0 = 1`, `ball 1 r ⊆ h '' ball 0 1` for some `r > 0`:
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hh_open 1 ⟨0, mem_ball_self one_pos, hh0⟩
  -- Iterating `h (g^[m] w) = lam ^ m * h w` covers the entire unit circle `sphere 0 1`:
  have hh_iter : ∀ (m : ℕ), ∀ w ∈ ball (0 : ℂ) 1, h (g^[m] w) = lam ^ m * h w := fun m ↦ by
    induction m with
    | zero => intro w _; simp
    | succ m ih =>
      intro w hw
      rw [Function.iterate_succ_apply', hh_conj _ (hgn_maps m hw), ih w hw, pow_succ']
      ring
  have hsphere_sub : Metric.sphere (0 : ℂ) 1 ⊆ h '' ball (0 : ℂ) 1 := by
    intro ξ hξ
    have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    obtain ⟨m, hm⟩ := dense_powers_sphere_of_not_rootOfUnity hnorm1 hnot_root hξ1 hr
    have hinv_norm : ‖lam ^ m‖ = 1 := by rw [norm_pow, hnorm1, one_pow]
    have hinv_ne : lam ^ m ≠ 0 := norm_ne_zero_iff.mp (hinv_norm ▸ one_ne_zero)
    have hmem : ξ / lam ^ m ∈ ball (1 : ℂ) r := by
      rw [mem_ball, dist_eq_norm, show ξ / lam ^ m - 1 = (ξ - lam ^ m) / lam ^ m by
        field_simp [hinv_ne], norm_div, hinv_norm, div_one, norm_sub_rev]
      exact hm
    obtain ⟨w, hwB, hhw⟩ := hr_ball hmem
    refine ⟨g^[m] w, hgn_maps m hwB, ?_⟩
    rw [hh_iter m w hwB, hhw, mul_div_cancel₀ _ hinv_ne]
  -- By Rouché's theorem on a small circle around a preimage `w₀` of `ξ`, `hn k` covers a ball
  -- around each `ξ ∈ sphere 0 1` for all sufficiently large `k`:
  have hpoint_hurwitz : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1,
      ∃ δ > 0, ∀ᶠ k in atTop, ball ξ δ ⊆ hn k '' ball (0 : ℂ) 1 := by
    intro ξ hξ
    obtain ⟨w₀, hw₀B, hhw₀⟩ := hsphere_sub hξ
    have hne_const : ¬ (∀ w ∈ ball (0 : ℂ) 1, h w = ξ) := fun hall ↦ by
      have h1 := hh_conj 0 (mem_ball_self one_pos)
      rw [hall (g 0) (hg_maps (mem_ball_self one_pos)), hall 0 (mem_ball_self one_pos)] at h1
      have hξ0 : ξ ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hξ]; exact one_ne_zero)
      have hlam1 : lam = 1 := mul_right_cancel₀ hξ0 (h1.symm.trans (one_mul ξ).symm)
      exact hnot_root 1 one_pos (by simpa [lam] using hlam1)
    have hpunct : ∀ᶠ w in 𝓝[≠] w₀, h w ≠ ξ := not_frequently.mp fun hfreq ↦
      hne_const fun w hw ↦
        hh_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
          (convex_ball (0 : ℂ) 1).isPreconnected hw₀B hfreq hw
    obtain ⟨ρ, hρ, hzf⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
      ((isOpen_ball.eventually_mem hw₀B).and (eventually_nhdsWithin_iff.mp hpunct))
    have hcb_sub : closedBall w₀ ρ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ (hzf hw).1
    have hne_sph : ∀ w ∈ sphere w₀ ρ, h w - ξ ≠ 0 := fun w hw h0 ↦
      (hzf (sphere_subset_closedBall hw)).2 (ne_of_mem_sphere hw hρ.ne') (sub_eq_zero.mp h0)
    have hsub_an : AnalyticOnNhd ℂ (fun w ↦ h w - ξ) (closedBall w₀ ρ) :=
      (hh_an.sub analyticOnNhd_const).mono hcb_sub
    have hcount_ne : (∑ᶠ w ∈ ball w₀ ρ, analyticOrderNatAt (fun u ↦ h u - ξ) w) ≠ 0 := fun h0 ↦
      (hsub_an.finsum_analyticOrderNatAt_ball_eq_zero_iff
        (TauCeti.exists_mem_closedBall_ne_zero_of_forall_mem_sphere_ne_zero hρ.le hne_sph)).mp h0
        w₀ (mem_ball_self hρ) (sub_eq_zero.mpr hhw₀)
    obtain ⟨δ₀, hδ₀, hδ₀_le⟩ := TauCeti.exists_pos_le_norm_of_mem_sphere
      (hsub_an.continuousOn.mono sphere_subset_closedBall) hne_sph
    have hunif_sph : TendstoUniformlyOn hn h atTop (sphere w₀ ρ) :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hhn_conv
        (sphere w₀ ρ) (sphere_subset_closedBall.trans hcb_sub) (isCompact_sphere w₀ ρ)
    refine ⟨δ₀ / 2, half_pos hδ₀, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_sph (δ₀ / 2) (half_pos hδ₀)] with k hk
    intro ζ hζ
    have hhn_an : AnalyticOnNhd ℂ (hn k) (ball (0 : ℂ) 1) :=
      ((hφ_diff.comp (hgn_diff (sub k)) (hgn_maps (sub k))).div_const _).analyticOnNhd isOpen_ball
    have hrouche := TauCeti.rouche (f := fun w ↦ h w - ξ) (g := fun w ↦ hn k w - ζ) hsub_an
      ((hhn_an.sub analyticOnNhd_const).mono hcb_sub)
      (fun w hw ↦ by
        have h1 : ‖h w - hn k w‖ < δ₀ / 2 := by simpa [dist_eq_norm] using hk w hw
        have h2 : ‖ζ - ξ‖ < δ₀ / 2 := by simpa [mem_ball, dist_eq_norm] using hζ
        have htri : ‖(h w - ξ) - (hn k w - ζ)‖ ≤ ‖h w - hn k w‖ + ‖ζ - ξ‖ := by
          simpa [show (h w - ξ) - (hn k w - ζ) = (h w - hn k w) + (ζ - ξ) by ring] using
            norm_add_le (h w - hn k w) (ζ - ξ)
        linarith [hδ₀_le w hw])
    by_contra hno
    exact hcount_ne (hrouche ▸ TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero
      fun w hw h0 ↦ hno ⟨w, hcb_sub (ball_subset_closedBall hw), sub_eq_zero.mp h0⟩)
  -- Compactness of `sphere 0 1` yields a single large `k` with `sphere 0 1 ⊆ hn k '' ball 0 1`:
  choose δ hδ_pos hδ_ev using hpoint_hurwitz
  obtain ⟨S, hS_cov⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
    (fun ξ : {ξ : ℂ // ξ ∈ Metric.sphere (0 : ℂ) 1} ↦ ball ξ.val (δ ξ.val ξ.property))
    (fun _ ↦ isOpen_ball) (fun ξ hξ ↦ mem_iUnion.mpr ⟨⟨ξ, hξ⟩, mem_ball_self (hδ_pos ξ hξ)⟩)
  have hall_ev : ∀ᶠ k in atTop, ∀ ξ ∈ S, ball ξ.val (δ ξ.val ξ.property) ⊆ hn k '' ball (0 : ℂ) 1 :=
    (Filter.eventually_all_finset S).mpr fun ξ _ ↦ hδ_ev ξ.val ξ.property
  obtain ⟨k, hk⟩ := hall_ev.exists
  have hcov_k : Metric.sphere (0 : ℂ) 1 ⊆ hn k '' ball (0 : ℂ) 1 := fun ξ hξ ↦ by
    obtain ⟨x, hxS, hξb⟩ := mem_iUnion₂.mp (hS_cov hξ)
    exact hk x hxS hξb
  -- Scaling by `φ (g^[sub k] 0)` places the circle of radius `‖φ (g^[sub k] 0)‖ > 0` inside `U'`:
  let c_k : ℂ := φ (g^[sub k] 0)
  have hc_pos : 0 < ‖c_k‖ := norm_pos_iff.mpr (hφ_ne0 _ (hgn_maps (sub k) (mem_ball_self one_pos)))
  have hcircle_U' : Metric.sphere (0 : ℂ) ‖c_k‖ ⊆ U' := fun z hz ↦ by
    have hz_norm : ‖z‖ = ‖c_k‖ := mem_sphere_zero_iff_norm.mp hz
    have hdiv_mem : z / c_k ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_div, hz_norm, div_self hc_pos.ne']
    obtain ⟨w, hwB, hhw⟩ := hcov_k hdiv_mem
    have hz_eq : z = φ (g^[sub k] w) := by
      have h1 := congrArg (· * c_k) hhw
      have hc0 : c_k ≠ 0 := norm_pos_iff.mp hc_pos
      dsimp only [hn, c_k] at h1
      rw [div_mul_cancel₀ _ hc0, div_mul_cancel₀ _ hc0] at h1
      exact h1.symm
    exact hz_eq ▸ hφ_bij.mapsTo (hgn_maps (sub k) hwB)
  exact not_sphere_subset_of_isSimplyConnected hU'_open hU'_sc h0_notU' hc_pos hcircle_U'

end MultiplierRootOfUnity

/-! ### Section 2: Wide $240^\circ$ Parabolic Petal and Hyperbolic $1/n$ Step Bound -/

section WideParabolicPetal

open scoped Polynomial UpperHalfPlane

/-- Local cofactor expansion around `0` for a tangent-to-identity germ `F` with parabolic petal
number `ν ≥ 1`: for any `ν`-th root `u` of `(-ν a)⁻¹`, `F(u w) = u w q(w)` with `q(0) = 1` and
`‖(w^ν q(w)^ν)⁻¹ - (w^ν)⁻¹ - 1‖ ≤ M ‖w‖` on a small punctured disk around `0`. -/
theorem exists_petal_germs_zero {F g : ℂ → ℂ} {a u : ℂ} {ν : ℕ} (hν : 1 ≤ ν)
    (hF : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ g 0) (hga : g 0 = a)
    (hFg : (fun z ↦ F z - z) =ᶠ[𝓝 0] fun z ↦ z ^ (ν + 1) * g z)
    (hu_pow : (-(ν : ℂ) * a) * u ^ ν = 1) {V : Set ℂ} (hV : V ∈ 𝓝 (0 : ℂ)) :
    let q : ℂ → ℂ := fun w ↦ 1 + u ^ ν * w ^ ν * g (u * w)
    ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧
      ∀ w ∈ ball (0 : ℂ) r,
        u * w ∈ V ∧ AnalyticAt ℂ F (u * w) ∧
        q w ∈ slitPlane ∧ ‖log (q w)‖ < 1 / (2 * (ν : ℝ)) ∧
        F (u * w) = u * w * q w ∧
        (w ≠ 0 → ‖(w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1‖ ≤ M * ‖w‖) := by
  intro q
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzu : AnalyticAt ℂ (fun w ↦ u * w) 0 := by fun_prop
  have hq_an : AnalyticAt ℂ q 0 :=
    analyticAt_const.fun_add ((analyticAt_const.fun_mul (analyticAt_id.fun_pow ν)).fun_mul
      (hg.comp_of_eq hzu (by simp)))
  let P : ℂ[X] := (1 + Polynomial.X) ^ ν - 1 - Polynomial.C (ν : ℂ) * Polynomial.X
  obtain ⟨R₁, hR₁⟩ : Polynomial.X ∣ P := by
    simpa using Polynomial.dvd_iff_isRoot.mpr (by simp [P] : P.eval 0 = 0)
  have hR₁0 : R₁.eval 0 = 0 := by
    simpa [P, Polynomial.derivative_pow] using
      (congrArg (fun p : ℂ[X] ↦ p.derivative.eval 0) hR₁).symm
  obtain ⟨R₂, hR₂⟩ : Polynomial.X ∣ R₁ := by simpa using Polynomial.dvd_iff_isRoot.mpr hR₁0
  let c : ℂ → ℂ := fun w ↦ u ^ ν * g (u * w)
  have hc_an : AnalyticAt ℂ c 0 := analyticAt_const.fun_mul (hg.comp_of_eq hzu (by simp))
  have hc0 : c 0 = -(ν : ℂ)⁻¹ := by
    dsimp only [c]; rw [mul_zero, hga]
    calc u ^ ν * a
        = -(ν : ℂ)⁻¹ * ((-(ν : ℂ) * a) * u ^ ν) := by
            rw [← mul_assoc, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hν_ne, one_mul, mul_comm]
      _ = -(ν : ℂ)⁻¹ := by rw [hu_pow, mul_one]
  let B : ℂ → ℂ := dslope c 0
  let D : ℂ → ℂ := fun w ↦ (ν : ℂ) * B w + w ^ (ν - 1) * c w ^ 2 * R₂.eval (w ^ ν * c w)
  have hD_an : AnalyticAt ℂ D 0 :=
    (analyticAt_const.fun_mul (hc_an.dslope 0)).fun_add
      (((analyticAt_id.fun_pow (ν - 1)).fun_mul (hc_an.fun_pow 2)).fun_mul
        ((R₂.differentiable.analyticAt _).comp ((analyticAt_id.fun_pow ν).fun_mul hc_an)))
  have hq_pow_eq : ∀ w : ℂ, q w ^ ν = 1 - w ^ ν + w ^ (ν + 1) * D w := fun w ↦ by
    have hc_eq : c w = -(ν : ℂ)⁻¹ + w * B w := by
      have h := sub_smul_dslope c 0 w; rw [hc0, sub_zero, smul_eq_mul] at h; linear_combination -h
    have hP_eval : (1 + w ^ ν * c w) ^ ν - 1 - (ν : ℂ) * (w ^ ν * c w) =
        (w ^ ν * c w) ^ 2 * R₂.eval (w ^ ν * c w) := by
      have h := congrArg (Polynomial.eval (w ^ ν * c w))
        (hR₁.trans (congrArg (Polynomial.X * ·) hR₂))
      simpa only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, sq,
        mul_assoc] using h
    have h2ν : w ^ (2 * ν) = w ^ (ν + 1) * w ^ (ν - 1) := by rw [← pow_add]; congr 1; omega
    calc q w ^ ν
        = 1 + (ν : ℂ) * (w ^ ν * c w) + (w ^ ν * c w) ^ 2 * R₂.eval (w ^ ν * c w) := by
            rw [show q w = 1 + w ^ ν * c w by dsimp only [q, c]; ring]; linear_combination hP_eval
      _ = 1 + (ν : ℂ) * (w ^ ν * (-(ν : ℂ)⁻¹ + w * B w)) +
            w ^ (2 * ν) * c w ^ 2 * R₂.eval (w ^ ν * c w) := by
          rw [hc_eq, mul_pow, ← pow_mul, mul_comm ν 2]
      _ = 1 - w ^ ν + w ^ (ν + 1) * D w := by
          dsimp only [D]; rw [h2ν, pow_succ w ν]
          have hcancel : (ν : ℂ) * -(ν : ℂ)⁻¹ = -1 := by rw [mul_neg, mul_inv_cancel₀ hν_ne]
          linear_combination (w ^ ν) * hcancel
  have hq0 : q 0 = 1 := by simp [q, zero_pow (show ν ≠ 0 by omega)]
  let K : ℂ → ℂ := fun w ↦ (w ^ (ν - 1) * (1 - w * D w) - D w) * (q w ^ ν)⁻¹
  have hK_an : AnalyticAt ℂ K 0 :=
    (((analyticAt_id.fun_pow (ν - 1)).fun_mul
      (analyticAt_const.fun_sub (analyticAt_id.fun_mul hD_an))).fun_sub hD_an).fun_mul
      ((hq_an.fun_pow ν).inv (by simp [hq0]))
  have hlim_log : Tendsto (fun w : ℂ ↦ ‖log (q w)‖) (𝓝 0) (𝓝 0) := by
    have h := (continuousAt_clog (hq0 ▸ one_mem_slitPlane)).norm.tendsto.comp hq_an.continuousAt
    simpa only [Function.comp_def, hq0, log_one, norm_zero] using h
  have hzu_tend : Tendsto (fun w ↦ u * w) (𝓝 0) (𝓝 0) :=
    hzu.continuousAt.tendsto.mono_right (by simp)
  have hev_all :=
    (hzu_tend.eventually (Filter.Eventually.and hV (hF.eventually_analyticAt.and hFg))).and
      ((hq_an.continuousAt.eventually (isOpen_slitPlane.mem_nhds (hq0 ▸ one_mem_slitPlane))).and
        (((tendsto_order.mp hlim_log).2 (1 / (2 * (ν : ℝ))) (by positivity)).and
          (hK_an.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one ‖K 0‖)))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  refine ⟨r, ‖K 0‖ + 1, hr, by positivity, fun w hw ↦ ?_⟩
  obtain ⟨⟨hwV, hF_w, hFg_w⟩, hslit, hlog, hK_lt⟩ := hball w hw
  have hFg_w' : F (u * w) - u * w = (u * w) ^ (ν + 1) * g (u * w) := hFg_w
  have hq_ne : q w ≠ 0 := slitPlane_ne_zero hslit
  refine ⟨hwV, hF_w, hslit, hlog, ?_, fun hw_ne ↦ ?_⟩
  · calc F (u * w) = u * w + (F (u * w) - u * w) := by ring
      _ = u * w + (u * w) ^ (ν + 1) * g (u * w) := by rw [hFg_w']
      _ = u * w * q w := by dsimp only [q]; rw [pow_succ', mul_pow]; ring
  · have hden_ne : w ^ ν * q w ^ ν ≠ 0 := mul_ne_zero (pow_ne_zero ν hw_ne) (pow_ne_zero ν hq_ne)
    have hident : (w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1 = w * K w := by
      apply mul_left_cancel₀ hden_ne
      have h1 : (w ^ ν * q w ^ ν) * (w ^ ν)⁻¹ = q w ^ ν := by
        rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero ν hw_ne), one_mul]
      have h2 : (w ^ ν * q w ^ ν) * (w * K w) =
          w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) := by
        dsimp only [K]
        calc (w ^ ν * q w ^ ν) * (w * ((w ^ (ν - 1) * (1 - w * D w) - D w) * (q w ^ ν)⁻¹))
            = w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) *
                (q w ^ ν * (q w ^ ν)⁻¹) := by rw [pow_succ]; ring
          _ = w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) := by
                rw [mul_inv_cancel₀ (pow_ne_zero ν hq_ne), mul_one]
      have h3 : 1 - q w ^ ν - w ^ ν * q w ^ ν =
          w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) := by
        have h2ν : w ^ ν * w ^ ν = w ^ (ν + 1) * w ^ (ν - 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hq_pow_eq w]
        calc 1 - (1 - w ^ ν + w ^ (ν + 1) * D w) - w ^ ν * (1 - w ^ ν + w ^ (ν + 1) * D w)
            = (w ^ ν * w ^ ν) * (1 - w * D w) - w ^ (ν + 1) * D w := by rw [pow_succ w ν]; ring
          _ = w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) := by rw [h2ν]; ring
      calc (w ^ ν * q w ^ ν) * ((w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1)
          = (w ^ ν * q w ^ ν) * (w ^ ν * q w ^ ν)⁻¹ -
              (w ^ ν * q w ^ ν) * (w ^ ν)⁻¹ - w ^ ν * q w ^ ν := by ring
        _ = 1 - q w ^ ν - w ^ ν * q w ^ ν := by rw [mul_inv_cancel₀ hden_ne, h1]
        _ = (w ^ ν * q w ^ ν) * (w * K w) := by rw [h3, h2]
    rw [hident, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hK_lt.le (norm_nonneg w)

/-- The wide $240^\circ$ sector `{W : ℂ | R₀ < W.re + |W.im| / √3}` centered at `R₀ > 0`. -/
def wideSector (R₀ : ℝ) : Set ℂ :=
  {W : ℂ | R₀ < W.re + |W.im| / √3}

theorem wideSector_subset_slitPlane {R₀ : ℝ} (hR₀ : 0 < R₀) {W : ℂ}
    (hW : W ∈ wideSector R₀) : W ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : W.im = 0
  · left
    have h1 : R₀ < W.re + |W.im| / √3 := hW
    rw [him, abs_zero, zero_div, add_zero] at h1
    linarith
  · exact Or.inr him

theorem norm_ge_of_mem_wideSector {R₀ : ℝ} (_hR₀ : 0 < R₀) {W : ℂ}
    (hW : W ∈ wideSector R₀) : (√3 / 2) * R₀ < ‖W‖ := by
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : R₀ * √3 < W.re * √3 + |W.im| := by
    have h := mul_lt_mul_of_pos_right (show R₀ < W.re + |W.im| / √3 from hW) hpos3
    rw [add_mul, div_mul_cancel₀ _ hpos3.ne'] at h
    exact h
  have hcs : W.re * √3 + |W.im| ≤ 2 * ‖W‖ := by
    have hnorm_sq : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq_le : (W.re * √3 + |W.im|) ^ 2 ≤ (2 * ‖W‖) ^ 2 := by
      have hdiff : (2 * ‖W‖) ^ 2 - (W.re * √3 + |W.im|) ^ 2 = (W.re - √3 * |W.im|) ^ 2 := by
        nlinarith [hsq3, hnorm_sq, sq_abs W.im]
      nlinarith [sq_nonneg (W.re - √3 * |W.im|)]
    nlinarith [norm_nonneg W, sq_nonneg (2 * ‖W‖ - (W.re * √3 + |W.im|))]
  linarith

theorem abs_arg_lt_two_pi_div_three_of_mem_wideSector {R₀ : ℝ} (hR₀ : 0 < R₀) {W : ℂ}
    (hW : W ∈ wideSector R₀) : |W.arg| < 2 * π / 3 := by
  have hW_ne : W ≠ 0 := fun h0 ↦ by
    have h1 := norm_ge_of_mem_wideSector hR₀ hW
    rw [h0, norm_zero] at h1
    have : 0 < √3 / 2 * R₀ := by positivity
    linarith
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
  have hcos_eq : Real.cos W.arg = W.re / ‖W‖ := Complex.cos_arg hW_ne
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre_gt : -|W.im| / √3 < W.re := by
    have h1 : R₀ < W.re + |W.im| / √3 := hW
    rw [neg_div]; linarith
  have hcos_gt : -(1 / 2 : ℝ) < Real.cos W.arg := by
    rw [hcos_eq, lt_div_iff₀ hW_pos]
    by_contra hle; push Not at hle
    have hre_neg : W.re ≤ 0 := by linarith
    have hnorm_sq : ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre_sq : (W.re) ^ 2 < W.im ^ 2 / 3 := by
      have h1 : -W.re < |W.im| / √3 := by rw [neg_div] at hre_gt; linarith
      have h2 := sq_lt_sq' (by linarith : -(|W.im| / √3) < -W.re) h1
      rw [div_pow, sq_abs, hsq3] at h2
      nlinarith
    have h3 : (‖W‖ / 2) ^ 2 ≤ W.re ^ 2 := by nlinarith
    nlinarith
  have hcos_abs : -(1 / 2 : ℝ) < Real.cos |W.arg| := by rwa [Real.cos_abs]
  have harg_le_pi : |W.arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg W).le, Complex.arg_le_pi W⟩
  by_contra hge; push Not at hge
  have hcos_le : Real.cos |W.arg| ≤ Real.cos (2 * π / 3) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, harg_le_pi⟩ hge
  have hcos_2pi3 : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

/-- The conformal parametrization `τ(Z) = R₀ + exp ((4 / 3) * log Z)` maps `{0 < Z.re}`
holomorphically into `wideSector R₀`. -/
theorem sectorParam_mem_wideSector {R₀ : ℝ} {Z : ℂ} (hZ : 0 < Z.re) :
    R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z) ∈ wideSector R₀ := by
  change R₀ < (R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z)).re +
    |(R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z)).im| / √3
  set ζ : ℂ := Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log Z)
  have hre_add : (R₀ + ζ).re = R₀ + ζ.re := by simp
  have him_add : (R₀ + ζ).im = ζ.im := by simp
  rw [hre_add, him_add]
  have hargZ : |Z.arg| < π / 2 := abs_lt.mpr
    ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hZ),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hZ)⟩
  set α : ℝ := (4 / 3 : ℝ) * Z.arg
  have hα_lt : |α| < 2 * π / 3 := by
    dsimp only [α]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]; linarith
  have hζ_re : ζ.re = Real.exp ((4 / 3 : ℝ) * Real.log ‖Z‖) * Real.cos α := by
    dsimp only [ζ, α]
    rw [Complex.exp_re]
    simp [Complex.log_re, Complex.log_im]
  have hζ_im : ζ.im = Real.exp ((4 / 3 : ℝ) * Real.log ‖Z‖) * Real.sin α := by
    dsimp only [ζ, α]
    rw [Complex.exp_im]
    simp [Complex.log_re, Complex.log_im]
  rw [hζ_re, hζ_im, abs_mul, abs_of_pos (Real.exp_pos _), mul_div_assoc]
  have hexp_pos : 0 < Real.exp ((4 / 3 : ℝ) * Real.log ‖Z‖) := Real.exp_pos _
  suffices htrig : 0 < Real.cos α + |Real.sin α| / √3 by nlinarith
  have hpos3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcos_gt : -(1 / 2 : ℝ) < Real.cos |α| := by
    have hlt := Real.strictAntiOn_cos ⟨abs_nonneg α, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hα_lt
    rwa [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at hlt
  rw [Real.cos_abs] at hcos_gt
  by_cases hcos_pos : 0 < Real.cos α
  · have : 0 ≤ |Real.sin α| / √3 := by positivity
    linarith
  · push Not at hcos_pos
    have hsin_sq : 3 / 4 < Real.sin α ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq α
      nlinarith
    have hsin_gt : √3 / 2 < |Real.sin α| := by
      have h1 : (√3 / 2) ^ 2 < |Real.sin α| ^ 2 := by
        rw [div_pow, hsq3, sq_abs]; linarith
      nlinarith [abs_nonneg (Real.sin α), Real.sqrt_nonneg 3]
    have hdiv_gt : 1 / 2 < |Real.sin α| / √3 := by
      rw [lt_div_iff₀ hpos3]; nlinarith [hsq3]
    linarith

/-- Right half-plane hyperbolic distance upper bound via `UpperHalfPlane.dist_le_dist_coe_div_sqrt`:
for `0 < Z₁.re` and `0 < Z₂.re`,
`domainHyperbolicDist {Z | 0 < Z.re} Z₁ Z₂ ≤ ENNReal.ofReal (‖Z₁ - Z₂‖ / √(Z₁.re * Z₂.re))`. -/
theorem domainHyperbolicDist_rhp_zero_le {Z₁ Z₂ : ℂ} (h₁ : 0 < Z₁.re) (h₂ : 0 < Z₂.re) :
    domainHyperbolicDist {Z : ℂ | 0 < Z.re} Z₁ Z₂ ≤
      ENNReal.ofReal (‖Z₁ - Z₂‖ / √(Z₁.re * Z₂.re)) := by
  rw [domainHyperbolicDist_rightHalfPlane h₁ h₂]
  let zH : ℍ := ⟨I * Z₁, by simpa using h₁⟩
  let wH : ℍ := ⟨I * Z₂, by simpa using h₂⟩
  have hcay : ∀ (Z : ℂ), (I * Z - I) / (I * Z + I) = (Z - (0 : ℝ) - 1) / (Z - (0 : ℝ) + 1) :=
    fun Z ↦ by
      rw [show I * Z - I = I * (Z - 1) by ring, show I * Z + I = I * (Z + 1) by ring,
        mul_div_mul_left _ _ Complex.I_ne_zero]; simp
  have h1 : ((zH : ℂ) - I) / ((zH : ℂ) + I) = (Z₁ - (0 : ℝ) - 1) / (Z₁ - (0 : ℝ) + 1) := hcay Z₁
  have h2 : ((wH : ℂ) - I) / ((wH : ℂ) + I) = (Z₂ - (0 : ℝ) - 1) / (Z₂ - (0 : ℝ) + 1) := hcay Z₂
  rw [← h1, ← h2, ← Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley zH wH]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd_eq : dist (zH : ℂ) (wH : ℂ) = ‖Z₁ - Z₂‖ := by
    rw [dist_eq_norm, show (zH : ℂ) - (wH : ℂ) = I * (Z₁ - Z₂) by dsimp [zH, wH]; ring,
      norm_mul, Complex.norm_I, one_mul]
  have him_eq : zH.im * wH.im = Z₁.re * Z₂.re := by simp [zH, wH]
  simpa only [hd_eq, him_eq] using UpperHalfPlane.dist_le_dist_coe_div_sqrt zH wH

/-- **Asymptotic `(3/4)/n` step bound on the $240^\circ$ sector**: if `W : ℕ → ℂ` stays in
`wideSector R₀` (`R₀ > 0`) with `W (n + 1) - W n → 1` and `W n / n → 1`, then the right half-plane
coordinates `Z n = exp ((3 / 4) * log (W n - R₀))` satisfy
`‖Z (n + 1) - Z n‖ / √((Z (n + 1)).re * (Z n).re) ≤ 1 / n` eventually. -/
theorem eventually_rhp_step_le_one_div_of_wideSector_orbit {R₀ : ℝ} (hR₀ : 0 < R₀)
    {W : ℕ → ℂ} (_hW_sec : ∀ n : ℕ, W n ∈ wideSector R₀)
    (hstep : Tendsto (fun n : ℕ ↦ W (n + 1) - W n) atTop (𝓝 (1 : ℂ)))
    (hces : Tendsto (fun n : ℕ ↦ W n / (n : ℂ)) atTop (𝓝 (1 : ℂ))) :
    let Z : ℕ → ℂ := fun n ↦ Complex.exp (((3 / 4 : ℝ) : ℂ) * Complex.log (W n - R₀))
    (∀ᶠ n in atTop, 0 < (Z n).re ∧
      R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log (Z n)) = W n) ∧
    (∀ᶠ n : ℕ in atTop,
      ‖Z (n + 1) - Z n‖ / √((Z (n + 1)).re * (Z n).re) ≤ 1 / (n : ℝ)) := by
  intro Z
  have hW_re_div : Tendsto (fun n : ℕ ↦ (W n).re / (n : ℝ)) atTop (𝓝 1) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hces
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [div_natCast_re]
  have hWR_div : Tendsto (fun n : ℕ ↦ (W n - R₀) / (n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (R₀ : ℂ) / (n : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun n : ℕ ↦ R₀ / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact h1.congr fun n ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR₀.le, Complex.norm_natCast]
    simpa only [sub_zero] using (hces.sub h0).congr fun n ↦ by ring
  have hev_re_pos : ∀ᶠ n : ℕ in atTop, 0 < (W n - R₀).re := by
    filter_upwards [eventually_ge_atTop 1,
      hW_re_div.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_gt_atTop (Nat.floor (2 * R₀) + 1)] with n hn hre hbig
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1 : (n : ℝ) / 2 < (W n).re := by
      have := (lt_div_iff₀ hn_pos).mp hre; linarith
    have h2 : 2 * R₀ < (n : ℝ) := by
      have hfl : 2 * R₀ < ((Nat.floor (2 * R₀) + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one (2 * R₀)
      have hle : ((Nat.floor (2 * R₀) + 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hbig
      linarith
    simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  have hev_re_pos_succ : ∀ᶠ n : ℕ in atTop, 0 < (W (n + 1) - R₀).re :=
    (tendsto_add_atTop_nat 1).eventually hev_re_pos
  have hev_Z_basic : ∀ᶠ n : ℕ in atTop, 0 < (Z n).re ∧
      R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log (Z n)) = W n := by
    filter_upwards [hev_re_pos] with n hre
    have harg : |(W n - R₀).arg| < π / 2 := abs_lt.mpr
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre),
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
    have hZ_re : 0 < (Z n).re := by
      dsimp only [Z]
      rw [Complex.exp_re]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.log_re, Complex.log_im]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      have h34 : |(3 / 4 : ℝ) * (W n - R₀).arg| < π / 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
        linarith [Real.pi_pos]
      simpa only [mem_Ioo, add_zero] using abs_lt.mp h34
    have hlog_Z : Complex.log (Z n) = ((3 / 4 : ℝ) : ℂ) * Complex.log (W n - R₀) := by
      dsimp only [Z]
      refine Complex.log_exp ?_ ?_
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.log_im]
        linarith [(abs_lt.mp harg).1, Real.pi_pos]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.log_im]
        linarith [(abs_lt.mp harg).2, Real.pi_pos]
    have hne : W n - R₀ ≠ 0 := fun h0 ↦ by simp [h0] at hre
    refine ⟨hZ_re, ?_⟩
    rw [hlog_Z, ← mul_assoc, show (((4 / 3 : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ)) = 1 by push_cast; ring,
      one_mul, Complex.exp_log hne, add_sub_cancel]
  have hev_Z_basic_succ : ∀ᶠ n : ℕ in atTop, 0 < (Z (n + 1)).re ∧
      R₀ + Complex.exp (((4 / 3 : ℝ) : ℂ) * Complex.log (Z (n + 1))) = W (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually hev_Z_basic
  refine ⟨hev_Z_basic, ?_⟩
  have hu_tend : Tendsto (fun n : ℕ ↦ (W (n + 1) - W n) / (W n - R₀)) atTop (𝓝 (0 : ℂ)) := by
    have hinv_c : Tendsto (fun n : ℕ ↦ ((n : ℂ)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      exact ht.congr fun n ↦ by rw [norm_inv, Complex.norm_natCast]
    have h1 : Tendsto
        (fun n : ℕ ↦ ((W (n + 1) - W n) / ((W n - R₀) / (n : ℂ))) * ((n : ℂ)⁻¹))
        atTop (𝓝 ((1 / 1) * 0)) :=
      (hstep.div hWR_div one_ne_zero).mul hinv_c
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
  have hnu_tend : Tendsto (fun n : ℕ ↦ (n : ℂ) * ((W (n + 1) - W n) / (W n - R₀)))
      atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (W (n + 1) - W n) / ((W n - R₀) / (n : ℂ))) atTop (𝓝 (1 / 1)) :=
      hstep.div hWR_div one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
  have hratio_eq : ∀ᶠ n : ℕ in atTop,
      Z (n + 1) / Z n =
        Complex.exp (((3 / 4 : ℝ) : ℂ) * Complex.log (1 + (W (n + 1) - W n) / (W n - R₀))) := by
    filter_upwards [hev_re_pos, hev_re_pos_succ,
      hu_tend.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hre1 hre2 hu_small
    dsimp only [Z]
    rw [← Complex.exp_sub, ← mul_sub]
    congr 2
    have h1_ne : W n - R₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hre1; exact lt_irrefl 0 hre1
    have hadd_eq : 1 + (W (n + 1) - W n) / (W n - R₀) = (W (n + 1) - R₀) / (W n - R₀) := by
      field_simp [h1_ne]; ring
    rw [hadd_eq]
    have hre_add : 0 < ((W (n + 1) - R₀) / (W n - R₀)).re := by
      rw [← hadd_eq]
      have h1 : ‖(W (n + 1) - W n) / (W n - R₀)‖ < 1 / 2 := by
        simpa [mem_ball_zero_iff] using hu_small
      have h2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans h1.le)).1
      simp only [Complex.add_re, Complex.one_re]; linarith
    have harg1 : |(W n - R₀).arg| < π / 2 := abs_lt.mpr
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre1),
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre1)⟩
    have harg2 : |(W (n + 1) - R₀).arg| < π / 2 := abs_lt.mpr
      ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre2),
        Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre2)⟩
    have hexp_eq : Complex.exp (Complex.log (W (n + 1) - R₀) - Complex.log (W n - R₀)) =
        (W (n + 1) - R₀) / (W n - R₀) := by
      have h2_ne : W (n + 1) - R₀ ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hre2; exact lt_irrefl 0 hre2
      rw [Complex.exp_sub, Complex.exp_log h2_ne, Complex.exp_log h1_ne]
    rw [← hexp_eq, Complex.log_exp]
    · simp only [Complex.sub_im, Complex.log_im]
      linarith [(abs_lt.mp harg1).2, (abs_lt.mp harg2).1]
    · simp only [Complex.sub_im, Complex.log_im]
      linarith [(abs_lt.mp harg1).1, (abs_lt.mp harg2).2]
  let ψ : ℂ → ℂ := fun u ↦ Complex.exp (((3 / 4 : ℝ) : ℂ) * Complex.log (1 + u))
  have hψ_deriv : HasDerivAt ψ ((3 / 4 : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun u : ℂ ↦ 1 + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_add 1
    have hlog := Complex.hasDerivAt_log (show (1 : ℂ) + 0 ∈ slitPlane by simp)
    have h2 : HasDerivAt (fun u : ℂ ↦ Complex.log (1 + u)) 1 0 := by
      simpa [Function.comp_def] using (hlog.comp (0 : ℂ) h1)
    have h3 : HasDerivAt (fun u : ℂ ↦ ((3 / 4 : ℝ) : ℂ) * Complex.log (1 + u))
        ((3 / 4 : ℝ) : ℂ) 0 := by
      simpa using (h2.const_mul ((3 / 4 : ℝ) : ℂ))
    have h4 : HasDerivAt (fun u : ℂ ↦ Complex.exp (((3 / 4 : ℝ) : ℂ) * Complex.log (1 + u)))
        (Complex.exp (((3 / 4 : ℝ) : ℂ) * Complex.log (1 + 0)) * ((3 / 4 : ℝ) : ℂ)) 0 :=
      h3.cexp
    simpa [ψ] using h4
  have hZ_ratio_slope : Tendsto (fun n : ℕ ↦ (n : ℂ) * (Z (n + 1) / Z n - 1))
      atTop (𝓝 ((3 / 4 : ℝ) : ℂ)) := by
    have hslope : Tendsto (fun u : ℂ ↦ (ψ u - 1) / u) (𝓝[≠] 0) (𝓝 ((3 / 4 : ℝ) : ℂ)) := by
      have h := hasDerivAt_iff_tendsto_slope.mp hψ_deriv
      exact h.congr fun u ↦ by simp [slope_def_field, ψ]
    have hu_ne : ∀ᶠ n : ℕ in atTop, (W (n + 1) - W n) / (W n - R₀) ≠ 0 := by
      filter_upwards [hev_re_pos,
        hstep.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hre hst
      have h1 : W (n + 1) - W n ≠ 0 := fun h0 ↦ by
        have hlt : dist (0 : ℂ) 1 < 1 / 2 := h0 ▸ hst
        simp at hlt; norm_num at hlt
      exact div_ne_zero h1 (fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre)
    have hcomp := hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_tend, hu_ne⟩)
    have hmul := hcomp.mul hnu_tend
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hratio_eq, hu_ne] with n hreq hune
    rw [hreq]
    dsimp only [Function.comp_apply, ψ]
    set u : ℂ := (W (n + 1) - W n) / (W n - R₀)
    have h_eq : ((cexp (((3 / 4 : ℝ) : ℂ) * log (1 + u)) - 1) / u) * ((n : ℂ) * u) =
        (n : ℂ) * (cexp (((3 / 4 : ℝ) : ℂ) * log (1 + u)) - 1) := by
      field_simp [hune]
    exact h_eq
  have harg_zero : Tendsto (fun n : ℕ ↦ (W n - R₀).arg) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((W n - R₀) / (n : ℂ)).arg) atTop (𝓝 (1 : ℂ).arg) :=
      (Complex.continuousAt_arg (by simp : (1 : ℂ) ∈ slitPlane)).tendsto.comp hWR_div
    rw [Complex.arg_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [show (W n - R₀) / (n : ℂ) = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (W n - R₀) by
      rw [Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_inv_mul],
      Complex.arg_ofReal_mul (inv_pos.mpr hpos) _]
  have hcosZ_one : Tendsto (fun n : ℕ ↦ (Z n).re / ‖Z n‖) atTop (𝓝 (1 : ℝ)) := by
    have hmul34 : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) * (W n - R₀).arg) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using harg_zero.const_mul (3 / 4 : ℝ)
    have h1 : Tendsto (fun n : ℕ ↦ Real.cos ((3 / 4 : ℝ) * (W n - R₀).arg)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.cos_zero] using
        (Real.continuous_cos.tendsto 0).comp hmul34
    refine h1.congr fun n ↦ ?_
    dsimp only [Z]
    rw [Complex.exp_re, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.log_re, Complex.log_im, add_zero]
    rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  have hnorm_ratio : Tendsto (fun n : ℕ ↦ ‖Z (n + 1)‖ / ‖Z n‖) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ Z (n + 1) / Z n) atTop (𝓝 (1 : ℂ)) := by
      have hψc : Tendsto (fun n : ℕ ↦ ψ ((W (n + 1) - W n) / (W n - R₀))) atTop (𝓝 (ψ 0)) :=
        hψ_deriv.continuousAt.tendsto.comp hu_tend
      have hψ0 : ψ 0 = 1 := by simp [ψ]
      rw [hψ0] at hψc
      exact hψc.congr' (hratio_eq.mono fun _ h ↦ h.symm)
    simpa [norm_div] using h1.norm
  have hfinal_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (‖Z (n + 1) - Z n‖ / √((Z (n + 1)).re * (Z n).re))) atTop (𝓝 (3 / 4 : ℝ)) := by
    have hnum : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖Z (n + 1) / Z n - 1‖) atTop (𝓝 (3 / 4 : ℝ)) := by
      have h1 := hZ_ratio_slope.norm
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at h1
      exact h1.congr fun n ↦ by rw [norm_mul, Complex.norm_natCast]
    have hden_arg : Tendsto (fun n : ℕ ↦
        ((Z (n + 1)).re / ‖Z (n + 1)‖) * (‖Z (n + 1)‖ / ‖Z n‖) * ((Z n).re / ‖Z n‖))
        atTop (𝓝 1) := by
      simpa only [mul_one, Function.comp_def] using
        ((hcosZ_one.comp (tendsto_add_atTop_nat 1)).mul hnorm_ratio).mul hcosZ_one
    have hden : Tendsto (fun n : ℕ ↦
        √(((Z (n + 1)).re / ‖Z (n + 1)‖) * (‖Z (n + 1)‖ / ‖Z n‖) * ((Z n).re / ‖Z n‖)))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, mul_one, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp hden_arg
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [hev_Z_basic, hev_Z_basic_succ] with n hZ1 hZ2
    have hZn_pos : 0 < ‖Z n‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hZn1_pos : 0 < ‖Z (n + 1)‖ := norm_pos_iff.mpr (Complex.exp_ne_zero _)
    have hnum_eq : ‖Z (n + 1) - Z n‖ = ‖Z (n + 1) / Z n - 1‖ * ‖Z n‖ := by
      rw [← norm_mul, sub_mul, one_mul, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
    have hden_eq : √((Z (n + 1)).re * (Z n).re) =
        ‖Z n‖ *
          √(((Z (n + 1)).re / ‖Z (n + 1)‖) * (‖Z (n + 1)‖ / ‖Z n‖) * ((Z n).re / ‖Z n‖)) := by
      have harg_eq : (Z (n + 1)).re * (Z n).re =
          ‖Z n‖ ^ 2 *
            (((Z (n + 1)).re / ‖Z (n + 1)‖) * (‖Z (n + 1)‖ / ‖Z n‖) * ((Z n).re / ‖Z n‖)) := by
        field_simp [hZn_pos.ne', hZn1_pos.ne']
      rw [harg_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hZn_pos.le]
    rw [Pi.div_apply, hnum_eq, hden_eq]
    have hsq_pos : 0 <
        √(((Z (n + 1)).re / ‖Z (n + 1)‖) * (‖Z (n + 1)‖ / ‖Z n‖) * ((Z n).re / ‖Z n‖)) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (div_pos hZ2.1 hZn1_pos) (div_pos hZn1_pos hZn_pos))
        (div_pos hZ1.1 hZn_pos))
    field_simp [hZn_pos.ne', hsq_pos.ne']
  filter_upwards [eventually_ge_atTop 1,
    hfinal_lim.eventually (Iio_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))] with n hn hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (le_div_iff₀' hn_pos).mpr hlt.le

end WideParabolicPetal

end Dynamics
