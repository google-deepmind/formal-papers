/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Ergodic

import PaperLib.Analysis.Complex.Fuchsian.FunnelAnnulus
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Herglotz.Basic
import TauCeti.Analysis.Complex.Herglotz.WeakConvergence
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Conservativity Criteria and BFJK Recurrence for Inner Functions

Under standard Lean axioms, recurrence criteria for `Complex.innerRadialMap g` of an inner
function `g` on
`Metric.ball (0 : ℂ) 1` with respect to `Complex.unitCircleMeasure` (see also
`PaperLib.Analysis.Complex.InnerFunction.DoeringMane` for unconditional
recurrence-implies-ergodicity):

1. **Pommerenke–Doering–Mañé–Aaronson conservativity**: wandering-set/Harnack proof that
   `∑ (1 - ‖g^[n] z‖) = ∞` implies `Conservative (innerRadialMap g) unitCircleMeasure`, yielding
   the unconditional equivalence `Conservative ↔ ¬ Summable (1 - ‖g^[n] z‖)`.
2. **BFJK hyperbolic step-length recurrence criterion**: divergence of `∑ (1 - ‖g^[n] z‖)` and
   conservativity when `2 * hyperbolicDist (g^[n+1] z₀) (g^[n] z₀) ≤ 1 / n + C / n ^ r` (`r > 1`).
3. **BFJK–Doering–Mañé doubly parabolic recurrence criterion**: conservativity at a doubly
   parabolic Denjoy–Wolff point `p ∈ sphere 0 1` when `g` extends holomorphically across `p`.
-/
public section

open Filter Function MeasureTheory Metric Set TopologicalSpace Topology
open scoped ComplexConjugate ENNReal Real UpperHalfPlane

namespace Complex

/-! ### Section 1: Pommerenke–Doering–Mañé–Aaronson Conservativity and BFJK Criteria -/

section ConservativityAndBFJK

/-- **Pommerenke–Doering–Mañé–Aaronson Divergence Criterion for Recurrence (in Lean with standard
axioms)**:
if `g` is an inner function on `Metric.ball (0 : ℂ) 1` and `∑ (1 - ‖g^[n] z‖)` diverges for
some `z ∈ ball 0 1`, then `innerRadialMap g` is conservative with respect to
`Complex.unitCircleMeasure`. -/
theorem IsInnerFunction.conservative_innerRadialMap_of_not_summable {g : ℂ → ℂ}
    (hg : IsInnerFunction g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hdiv : ¬ Summable (fun n : ℕ ↦ 1 - ‖g^[n] z‖)) :
    Conservative (innerRadialMap g) unitCircleMeasure := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hdiv0 : ¬ Summable (fun n : ℕ ↦ 1 - ‖g^[n] 0‖) := fun hsum0 ↦ hdiv <|
    (summable_one_sub_norm_iterate_iff hg.differentiableOn hg.mapsTo
      (mem_ball_self one_pos) hz).mp hsum0
  by_contra hnotC
  have hqmp := hg.isNonsingular_innerRadialMap.quasiMeasurePreserving
  have hfail : ¬ (∀ ⦃s : Set ℂ⦄, MeasurableSet s → unitCircleMeasure s ≠ 0 →
      ∃ x ∈ s, ∃ m ≠ 0, (innerRadialMap g)^[m] x ∈ s) := fun h ↦ hnotC ⟨hqmp, h⟩
  push Not at hfail
  obtain ⟨W, hWm, hW0, hW_wand⟩ := hfail
  let S : ℕ → Set ℂ := fun n ↦ (innerRadialMap g)^[n] ⁻¹' W
  have hSm : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦ (hg.measurable_innerRadialMap.iterate n) hWm
  have hdisj : Pairwise (Disjoint on S) := fun m n hne ↦ by
    have hdisj_lt : ∀ a b : ℕ, a < b → Disjoint (S a) (S b) := fun a b hab ↦ by
      rw [Set.disjoint_left]
      intro x hxa hxb
      have hk : b - a ≠ 0 := Nat.sub_ne_zero_of_lt hab
      have hcomp : (innerRadialMap g)^[b - a] ((innerRadialMap g)^[a] x) =
          (innerRadialMap g)^[b] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
      exact hW_wand ((innerRadialMap g)^[a] x) hxa (b - a) hk (hcomp ▸ hxb)
    rcases lt_trichotomy m n with h | rfl | h
    · exact hdisj_lt m n h
    · exact absurd rfl hne
    · exact (hdisj_lt n m h).symm
  have hsum_le : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (1 - ‖g^[n] 0‖) / 2) * (unitCircleMeasure W).toReal ≤ 1 := fun N ↦ by
    have hnn_term : ∀ n : ℕ, 0 ≤ (1 - ‖g^[n] 0‖) / 2 := fun n ↦
      div_nonneg (sub_nonneg.mpr
        (mem_ball_zero_iff.mp (hg.mapsTo.iterate n (mem_ball_self one_pos))).le) two_pos.le
    have hle_meas : ∀ n : ℕ,
        ENNReal.ofReal ((1 - ‖g^[n] 0‖) / 2) * unitCircleMeasure W ≤ unitCircleMeasure (S n) := by
      intro n
      have hgn : g^[n] 0 ∈ ball (0 : ℂ) 1 := hg.mapsTo.iterate n (mem_ball_self one_pos)
      have hpre : S n =ᵐ[unitCircleMeasure] (innerRadialMap (g^[n])) ⁻¹' W :=
        (hg.ae_innerRadialMap_iterate n).symm.mono fun ξ hξ ↦ by simp [S, hξ]
      have hmap : unitCircleMeasure (S n) = diskHarmonicMeasure (g^[n] 0) W := by
        rw [measure_congr hpre, ← Measure.map_apply (hg.iterate n).measurable_innerRadialMap hWm,
          (hg.iterate n).map_innerRadialMap_unitCircleMeasure]
      rw [hmap]
      refine le_trans ?_ (mul_unitCircleMeasure_le_diskHarmonicMeasure hgn hWm)
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      refine div_le_div_of_nonneg_left (sub_nonneg.mpr (mem_ball_zero_iff.mp hgn).le)
        (by positivity) (by linarith [mem_ball_zero_iff.mp hgn])
    have hfin : ENNReal.ofReal ((∑ n ∈ Finset.range N, (1 - ‖g^[n] 0‖) / 2) *
        (unitCircleMeasure W).toReal) ≤ 1 := by
      rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun n _ ↦ hnn_term n),
        ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hnn_term n), Finset.sum_mul]
      calc ∑ n ∈ Finset.range N, ENNReal.ofReal ((1 - ‖g^[n] 0‖) / 2) * unitCircleMeasure W
          ≤ ∑ n ∈ Finset.range N, unitCircleMeasure (S n) :=
            Finset.sum_le_sum fun n _ ↦ hle_meas n
        _ = unitCircleMeasure (⋃ n ∈ Finset.range N, S n) := by
            rw [measure_biUnion_finset (fun m _ n _ hmn ↦ hdisj hmn) (fun n _ ↦ hSm n)]
        _ ≤ unitCircleMeasure univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    rw [← ENNReal.ofReal_one] at hfin
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hfin
  have hW_pos : 0 < (unitCircleMeasure W).toReal :=
    ENNReal.toReal_pos hW0 (measure_ne_top _ _)
  have hhalf_sum : Summable (fun n : ℕ ↦ (1 - ‖g^[n] 0‖) / 2) :=
    summable_of_sum_range_le
      (fun n ↦ div_nonneg (sub_nonneg.mpr
        (mem_ball_zero_iff.mp (hg.mapsTo.iterate n (mem_ball_self one_pos))).le) two_pos.le)
      fun N ↦ (le_div_iff₀ hW_pos).mpr (by simpa [one_div] using hsum_le N)
  exact hdiv0 ((hhalf_sum.mul_left 2).congr fun n ↦ by ring)

/-- **Pommerenke–Doering–Mañé–Aaronson Equivalence (under standard Lean axioms)**: for every inner
function `g`
and every `z ∈ ball 0 1`, `innerRadialMap g` is conservative with respect to
`Complex.unitCircleMeasure` if and only if `∑ (1 - ‖g^[n] z‖)` diverges. -/
theorem IsInnerFunction.conservative_innerRadialMap_iff_not_summable {g : ℂ → ℂ}
    (hg : IsInnerFunction g) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Conservative (innerRadialMap g) unitCircleMeasure ↔
      ¬ Summable (fun n : ℕ ↦ 1 - ‖g^[n] z‖) :=
  ⟨fun hC ↦ hg.not_summable_one_sub_norm_iterate_of_conservative hC hz,
    hg.conservative_innerRadialMap_of_not_summable hz⟩

/-- **BFJK Hyperbolic Step-Length Recurrence Criterion (under standard Lean axioms)**
(Barański–Fagella–Jarque–Karpińska 2019, *J. Anal. Math.* 137, Thm. E): if `g` is an inner
function and there exist `z₀ ∈ ball 0 1`, `C : ℝ`, and `r > 1` such that
`2 * TauCeti.hyperbolicDist (g^[n + 1] z₀) (g^[n] z₀) ≤ 1 / n + C / n ^ r` eventually, then
`innerRadialMap g` is conservative with respect to `Complex.unitCircleMeasure`. -/
theorem IsInnerFunction.conservative_innerRadialMap_of_step_bound {g : ℂ → ℂ}
    (hg : IsInnerFunction g) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) {C r : ℝ} (hr : 1 < r)
    (hstep : ∀ᶠ n : ℕ in atTop,
      2 * TauCeti.hyperbolicDist (g^[n + 1] z₀) (g^[n] z₀) ≤
        1 / (n : ℝ) + C / (n : ℝ) ^ r) :
    Conservative (innerRadialMap g) unitCircleMeasure :=
  hg.conservative_innerRadialMap_of_not_summable hz₀
    (not_summable_one_sub_norm_iterate_of_step_bound hg.differentiableOn hg.mapsTo hz₀ hr hstep hz₀)

private lemma cayley_sphere_im_eq_zero {p ζ : ℂ} (hp : ‖p‖ = 1) (hζ : ‖ζ‖ = 1)
    (hden : p + ζ ≠ 0) : ((p - ζ) / (I * (p + ζ))).im = 0 := by
  have hp_conj : starRingEnd ℂ p = p⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hp]; norm_num)
  have hζ_conj : starRingEnd ℂ ζ = ζ⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hζ]; norm_num)
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  have hden' : ζ + p ≠ 0 := by rwa [add_comm]
  have hconj : starRingEnd ℂ ((p - ζ) / (I * (p + ζ))) = (p - ζ) / (I * (p + ζ)) := by
    simp only [map_div₀, map_sub, map_mul, Complex.conj_I, map_add, hp_conj, hζ_conj]
    field_simp [hp0, hζ0, hden, hden', Complex.I_ne_zero]
    ring
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

private lemma one_sub_sq_norm_eq_of_uhp_cayley {p z : ℂ} (hp : ‖p‖ = 1) (hz : z ≠ p) :
    1 - ‖z‖ ^ 2 =
      4 * (I * (p + z) / (p - z)).im / ‖I * (p + z) / (p - z) + I‖ ^ 2 := by
  have hp2 : p.re * p.re + p.im * p.im = 1 := by
    have h := congrArg (· ^ 2) hp
    rwa [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
  have hsum : I * (p + z) / (p - z) + I = 2 * I * p / (p - z) := by
    field_simp [sub_ne_zero.mpr hz.symm]
    ring
  have him : (I * (p + z) / (p - z)).im = (1 - ‖z‖ ^ 2) / ‖p - z‖ ^ 2 := by
    have hre : (I * (p + z) / (p - z)).im = ((p + z) / (p - z)).re := by
      have : I * (p + z) / (p - z) = I * ((p + z) / (p - z)) := by ring
      rw [this, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    rw [hre, Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    nlinarith
  rw [hsum, him, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, hp,
    mul_one, mul_one, div_pow]
  have hnz : ‖p - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm)
  field_simp [hnz]
  ring

private lemma cayley_upper_im_pos {p y : ℂ} (hp : ‖p‖ = 1) (hy : y ∈ ball (0 : ℂ) 1) :
    0 < (I * (p + y) / (p - y)).im := by
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hp_conj : starRingEnd ℂ p = p⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hp]; norm_num)
  have hrot : starRingEnd ℂ p * y ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hp, one_mul]; exact mem_ball_zero_iff.mp hy
  have hpy_ne : p - y ≠ 0 := fun h ↦ by
    have := mem_ball_zero_iff.mp hy; rw [← sub_eq_zero.mp h, hp] at this; exact lt_irrefl 1 this
  have heq : I * (p + y) / (p - y) =
      I * (1 + starRingEnd ℂ p * y) / (1 - starRingEnd ℂ p * y) := by
    rw [hp_conj, show (1 : ℂ) + p⁻¹ * y = (p + y) / p by field_simp [hp0],
      show (1 : ℂ) - p⁻¹ * y = (p - y) / p by field_simp [hp0]]
    field_simp [hp0, hpy_ne]
  rw [heq]; exact TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hrot

private lemma holomorphic_extension_cayley_step_data {g G : ℂ → ℂ} {p : ℂ} {r : ℝ}
    (hg : IsInnerFunction g) (hp : p ∈ sphere (0 : ℂ) 1) (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (ball p r)) (hG_eq : EqOn G g (ball p r ∩ ball (0 : ℂ) 1))
    (hGp : G p = p) (hG_deriv : deriv G p = 1)
    (hG_norm : ∀ ξ ∈ sphere (0 : ℂ) 1 ∩ ball p r, ‖G ξ‖ = 1) :
    ∃ (ρ₂ M : ℝ) (H₁0 : ℂ) (G₀ : ℂ → ℂ),
      0 < ρ₂ ∧ 0 < M ∧ G₀ 0 = 0 ∧ H₁0.im = 0 ∧
      (∀ u ∈ closedBall (0 : ℂ) ρ₂, ∀ v ∈ closedBall (0 : ℂ) ρ₂,
        ‖G₀ u - G₀ v‖ ≤ M * ‖u - v‖) ∧
      (∀ x : ℝ, |x| ≤ ρ₂ → (G₀ (x : ℂ)).im = 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, 1 / ‖I * (p + z) / (p - z)‖ ≤ ρ₂ →
        I * (p + g z) / (p - g z) - I * (p + z) / (p - z) + H₁0 =
          G₀ (1 / (I * (p + z) / (p - z)))) := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp1
  have hG_cont : ContinuousOn G (ball p r) := hG.continuousOn
  let ψ₀ : ℂ → ℂ := fun u ↦ p * (1 - I * u) / (1 + I * u)
  let F : ℂ → ℂ := fun u ↦ (p - G (ψ₀ u)) / (I * (p + G (ψ₀ u)))
  have hψ₀0 : ψ₀ 0 = p := by simp [ψ₀]
  have hψ₀_cont : ContinuousAt ψ₀ 0 :=
    ((continuousAt_const.mul (continuousAt_const.sub
      (continuousAt_const.mul continuousAt_id))).div
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simp))
  have hGψ₀_cont : ContinuousAt (fun u ↦ G (ψ₀ u)) 0 := by
    have hc : ContinuousAt G (ψ₀ 0) := by
      rw [hψ₀0]; exact hG_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
    exact hc.comp hψ₀_cont
  have hball_u : ∃ ρ > 0, ρ < 1 / 2 ∧ ∀ u ∈ ball (0 : ℂ) ρ,
      ψ₀ u ∈ ball p r ∧ p + G (ψ₀ u) ≠ 0 := by
    have hev1 : ∀ᶠ u in 𝓝 (0 : ℂ), ψ₀ u ∈ ball p r :=
      hψ₀_cont.eventually (by rw [hψ₀0]; exact isOpen_ball.mem_nhds (mem_ball_self hr))
    have hev2 : ∀ᶠ u in 𝓝 (0 : ℂ), p + G (ψ₀ u) ≠ 0 :=
      (continuousAt_const.add hGψ₀_cont).eventually_ne
        (show p + G (ψ₀ 0) ≠ 0 by rw [hψ₀0, hGp]; simpa [two_mul])
    obtain ⟨ρ₀, hρ₀, hsub⟩ := Metric.eventually_nhds_iff_ball.mp (hev1.and hev2)
    exact ⟨min ρ₀ (1 / 4), lt_min hρ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
      fun u hu ↦ hsub u (mem_ball.mp hu |>.trans_le (min_le_left _ _))⟩
  obtain ⟨ρ, hρ_pos, hρ_half, hρ_prop⟩ := hball_u
  have hden_u : ∀ u ∈ ball (0 : ℂ) ρ, (1 : ℂ) + I * u ≠ 0 := fun u hu h0 ↦ by
    have hu1 : ‖u‖ < 1 / 2 := (mem_ball_zero_iff.mp hu).trans hρ_half
    have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + I * u‖ + ‖I * u‖ := by
      simpa using norm_sub_le ((1 : ℂ) + I * u) (I * u)
    rw [h0, norm_zero, zero_add, norm_mul, Complex.norm_I, one_mul] at h1
    linarith
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) ρ) := fun u hu ↦ by
    have hψ_at : DifferentiableAt ℂ ψ₀ u :=
      ((differentiableAt_const p).mul ((differentiableAt_const 1).sub
        ((differentiableAt_const I).mul differentiableAt_id))).div
        ((differentiableAt_const 1).add ((differentiableAt_const I).mul differentiableAt_id))
        (hden_u u hu)
    have hcomp : DifferentiableAt ℂ (fun v ↦ G (ψ₀ v)) u :=
      (hG.differentiableAt (isOpen_ball.mem_nhds (hρ_prop u hu).1)).comp u hψ_at
    exact (((differentiableAt_const p).sub hcomp).div
      ((differentiableAt_const I).mul ((differentiableAt_const p).add hcomp))
      (mul_ne_zero Complex.I_ne_zero (hρ_prop u hu).2)).differentiableWithinAt
  have hF0 : F 0 = 0 := by simp [F, hψ₀0, hGp]
  have hF_deriv0 : deriv F 0 = 1 := by
    have hψ_has : HasDerivAt ψ₀ (-2 * I * p) 0 := by
      have hnum : HasDerivAt (fun u : ℂ ↦ p * (1 - I * u)) (p * (-I)) 0 := by
        simpa using ((hasDerivAt_const 0 (1 : ℂ)).sub
          ((hasDerivAt_const 0 I).mul (hasDerivAt_id 0))).const_mul p
      have hden' : HasDerivAt (fun u : ℂ ↦ (1 : ℂ) + I * u) I 0 := by
        simpa using ((hasDerivAt_id 0).const_mul I).const_add 1
      convert hnum.div hden' (by simp) using 1; simp; ring
    have hG_has : HasDerivAt G 1 (ψ₀ 0) := by
      rw [hψ₀0]
      exact hG_deriv ▸ (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have hcomp : HasDerivAt (fun u ↦ G (ψ₀ u)) (-2 * I * p) 0 :=
      (hG_has.comp 0 hψ_has).congr_deriv (by simp)
    have hF_has := (hcomp.const_sub p).div ((hcomp.const_add p).const_mul I)
      (by rw [hψ₀0, hGp]; simp [hp0, Complex.I_ne_zero])
    have hderiv_F : deriv F 0 = _ := hF_has.deriv
    rw [hderiv_F, hψ₀0, hGp]; field_simp [hp0, Complex.I_ne_zero]; ring
  have hF_real : ∀ x : ℝ, |x| < ρ → (F (x : ℂ)).im = 0 := fun x hx ↦ by
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) ρ := by simpa [mem_ball_zero_iff] using hx
    have hψ_s : ψ₀ (x : ℂ) ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hc : starRingEnd ℂ ((1 : ℂ) + I * (x : ℂ)) = (1 : ℂ) - I * (x : ℂ) := by
        simp [sub_eq_add_neg]
      rw [show ψ₀ (x : ℂ) = p * (1 - I * (x : ℂ)) / (1 + I * (x : ℂ)) from rfl,
        norm_div, norm_mul, hp1, one_mul, ← hc, Complex.norm_conj,
        div_self (norm_ne_zero_iff.mpr (hden_u _ hx_ball))]
    exact cayley_sphere_im_eq_zero hp1
      (hG_norm (ψ₀ (x : ℂ)) ⟨hψ_s, (hρ_prop _ hx_ball).1⟩) (hρ_prop _ hx_ball).2
  let F₁ : ℂ → ℂ := dslope F 0
  let H₁ : ℂ → ℂ := dslope F₁ 0
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) ρ) := hF_diff.analyticOnNhd isOpen_ball
  have hF₁_diff : DifferentiableOn ℂ F₁ (ball (0 : ℂ) ρ) := fun u hu ↦ by
    rcases eq_or_ne u 0 with rfl | hu0
    · exact ((hF_an 0 (mem_ball_self hρ_pos)).dslope 0).differentiableAt.differentiableWithinAt
    · have hslope : F₁ =ᶠ[𝓝 u] fun v ↦ (F v - F 0) / v := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hu0] with v hv
        simp [F₁, dslope_of_ne _ hv, slope_def_field]
      exact (((hF_diff.differentiableAt (isOpen_ball.mem_nhds hu)).sub_const (F 0)).div
        differentiableAt_id hu0).congr_of_eventuallyEq hslope |>.differentiableWithinAt
  have hF₁_an : AnalyticOnNhd ℂ F₁ (ball (0 : ℂ) ρ) := hF₁_diff.analyticOnNhd isOpen_ball
  have hH₁_diff : DifferentiableOn ℂ H₁ (ball (0 : ℂ) ρ) := fun u hu ↦ by
    rcases eq_or_ne u 0 with rfl | hu0
    · exact ((hF₁_an 0 (mem_ball_self hρ_pos)).dslope 0).differentiableAt.differentiableWithinAt
    · have hslope : H₁ =ᶠ[𝓝 u] fun v ↦ (F₁ v - F₁ 0) / v := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hu0] with v hv
        simp [H₁, dslope_of_ne _ hv, slope_def_field]
      exact (((hF₁_diff.differentiableAt (isOpen_ball.mem_nhds hu)).sub_const (F₁ 0)).div
        differentiableAt_id hu0).congr_of_eventuallyEq hslope |>.differentiableWithinAt
  have hH₁_an : AnalyticOnNhd ℂ H₁ (ball (0 : ℂ) ρ) := hH₁_diff.analyticOnNhd isOpen_ball
  have hF_eq : ∀ u : ℂ, F u = u * (1 + u * H₁ u) := fun u ↦ by
    have h1 : u * F₁ u = F u := by simpa [F₁, smul_eq_mul] using sub_smul_dslope_of_zero hF0 u
    have hF₁0 : F₁ 0 = 1 := by dsimp only [F₁]; rw [dslope_same, hF_deriv0]
    have h2 : u * H₁ u = F₁ u - 1 := by
      simpa [H₁, smul_eq_mul, hF₁0] using sub_smul_dslope F₁ 0 u
    rw [← h1, h2]; ring
  have huH_tend : Tendsto (fun u : ℂ ↦ u * H₁ u) (𝓝 0) (𝓝 0) := by
    have hc := (hH₁_an.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ_pos)))
    simpa using tendsto_id.mul hc.tendsto
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_le, hρ₁_bd⟩ : ∃ ρ₁ > 0, ρ₁ < ρ ∧
      ∀ u ∈ ball (0 : ℂ) ρ₁, ‖u * H₁ u‖ ≤ 1 / 2 := by
    obtain ⟨δ₁, hδ₁, hsub⟩ :=
      Metric.eventually_nhds_iff_ball.mp (Metric.tendsto_nhds.mp huH_tend (1 / 2) (by norm_num))
    exact ⟨min δ₁ (ρ / 2), lt_min hδ₁ (half_pos hρ_pos),
      (min_le_right _ _).trans_lt (half_lt_self hρ_pos), fun u hu ↦ by
        simpa [dist_zero_right] using (hsub u ((mem_ball.mp hu).trans_le (min_le_left _ _))).le⟩
  set ρ₂ : ℝ := ρ₁ / 2
  have hρ₂_pos : 0 < ρ₂ := half_pos hρ₁_pos
  have hρ₂_sub : closedBall (0 : ℂ) ρ₂ ⊆ ball (0 : ℂ) ρ₁ :=
    closedBall_subset_ball (half_lt_self hρ₁_pos)
  let G₀ : ℂ → ℂ := fun u ↦ -H₁ u / (1 + u * H₁ u) + H₁ 0
  have hden_G₀ : ∀ u ∈ ball (0 : ℂ) ρ₁, (1 : ℂ) + u * H₁ u ≠ 0 := fun u hu h0 ↦ by
    have hb := hρ₁_bd u hu
    have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) + u * H₁ u‖ + ‖u * H₁ u‖ := by
      simpa using norm_sub_le ((1 : ℂ) + u * H₁ u) (u * H₁ u)
    rw [h0, norm_zero, zero_add] at h1
    linarith
  have hG₀_diff : DifferentiableOn ℂ G₀ (ball (0 : ℂ) ρ₁) := fun u hu ↦ by
    have hH_at : DifferentiableAt ℂ H₁ u :=
      (hH₁_an u (mem_ball.mp hu |>.trans hρ₁_le)).differentiableAt
    exact (((hH_at.neg.div ((differentiableAt_const 1).add (differentiableAt_id.mul hH_at))
      (hden_G₀ u hu)).add (differentiableAt_const _))).differentiableWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) ρ₂).exists_bound_of_continuousOn
    ((hG₀_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono hρ₂_sub)
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG₀_lip : ∀ u ∈ closedBall (0 : ℂ) ρ₂, ∀ v ∈ closedBall (0 : ℂ) ρ₂,
      ‖G₀ u - G₀ v‖ ≤ M * ‖u - v‖ := fun u hu v hv ↦
    (convex_closedBall (0 : ℂ) ρ₂).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ hG₀_diff.differentiableAt (isOpen_ball.mem_nhds (hρ₂_sub hw)))
      (fun w hw ↦ (hM₀ w hw).trans (le_max_left _ _)) hv hu
  have hG₀0 : G₀ 0 = 0 := by simp [G₀]
  have hH₁_real : ∀ x : ℝ, |x| < ρ → (H₁ (x : ℂ)).im = 0 := by
    have hne0 : ∀ x : ℝ, x ≠ 0 → |x| < ρ → (H₁ (x : ℂ)).im = 0 := fun x hx0 hxr ↦ by
      have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
      have hF₁x : (F₁ (x : ℂ)).im = 0 := by
        dsimp only [F₁]
        rw [dslope_of_ne _ hx_c, slope_def_field, sub_zero, hF0, sub_zero, div_eq_mul_inv,
          Complex.mul_im, Complex.inv_im, hF_real x hxr]
        simp
      have hF₁0 : F₁ 0 = 1 := by dsimp only [F₁]; rw [dslope_same, hF_deriv0]
      change (dslope F₁ 0 (x : ℂ)).im = 0
      rw [dslope_of_ne _ hx_c, slope_def_field, sub_zero, hF₁0, div_eq_mul_inv, Complex.mul_im,
        Complex.inv_im, Complex.sub_im, Complex.one_im, sub_zero, hF₁x]
      simp
    intro x hxr
    by_cases hx0 : x = 0
    · subst hx0
      have hdiv_t : Tendsto (fun n : ℕ ↦ min (ρ / 2) 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hseq : Tendsto (fun n : ℕ ↦ (H₁ (((min (ρ / 2) 1 / ((n : ℝ) + 2) : ℝ) : ℂ))).im)
          atTop (𝓝 (H₁ 0).im) := by
        have hc_real : Tendsto (fun n : ℕ ↦ ((min (ρ / 2) 1 / ((n : ℝ) + 2) : ℝ) : ℂ))
            atTop (𝓝 (0 : ℂ)) := by
          simpa only [Function.comp_def, Complex.ofReal_zero] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv_t
        exact Complex.continuous_im.continuousAt.tendsto.comp
          ((hH₁_an 0 (mem_ball_self hρ_pos)).continuousAt.tendsto.comp hc_real)
      have hzero : (fun n : ℕ ↦ (H₁ (((min (ρ / 2) 1 / ((n : ℝ) + 2) : ℝ) : ℂ))).im) =
          fun _ ↦ 0 := funext fun n ↦ hne0 _ (by positivity) (by
        rw [abs_of_pos (by positivity)]
        have : min (ρ / 2) 1 / ((n : ℝ) + 2) ≤ ρ / 2 / 2 :=
          div_le_div₀ (by positivity) (min_le_left _ _) two_pos (by linarith)
        linarith)
      have hlim0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (H₁ 0).im) := hzero ▸ hseq
      exact tendsto_nhds_unique hlim0 tendsto_const_nhds
    · exact hne0 x hx0 hxr
  have hG₀_real : ∀ x : ℝ, |x| ≤ ρ₂ → (G₀ (x : ℂ)).im = 0 := fun x hx ↦ by
    have h1 := hH₁_real x (hx.trans_lt ((half_lt_self hρ₁_pos).trans hρ₁_le))
    have h0 := hH₁_real 0 (by simpa [abs_zero] using hρ_pos)
    have hH1_eq : H₁ (x : ℂ) = ((H₁ (x : ℂ)).re : ℂ) := Complex.ext rfl (by simpa using h1)
    have hH0_eq : H₁ 0 = ((H₁ 0).re : ℂ) := Complex.ext rfl (by simpa using h0)
    dsimp only [G₀]; rw [hH1_eq, hH0_eq]
    have heq : -((H₁ (x : ℂ)).re : ℂ) / (1 + (x : ℂ) * ((H₁ (x : ℂ)).re : ℂ)) +
        ((H₁ 0).re : ℂ) =
        ((-(H₁ (x : ℂ)).re / (1 + x * (H₁ (x : ℂ)).re) + (H₁ 0).re : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.ofReal_im]
  refine ⟨ρ₂, M, H₁ 0, G₀, hρ₂_pos, hM_pos, hG₀0, hH₁_real 0 (by simpa [abs_zero] using hρ_pos),
    hG₀_lip, hG₀_real, fun z hz hinv_le ↦ ?_⟩
  let φ : ℂ → ℂ := fun y ↦ I * (p + y) / (p - y)
  have hφ_im : ∀ y ∈ ball (0 : ℂ) 1, 0 < (φ y).im := fun _ hy ↦ cayley_upper_im_pos hp1 hy
  set w : ℂ := φ z
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have h1 := hφ_im z hz
    change 0 < w.im at h1
    rw [h0] at h1
    simp at h1
  set u : ℂ := 1 / w
  have hu0 : u ≠ 0 := div_ne_zero one_ne_zero hw0
  have hu_cl : u ∈ closedBall (0 : ℂ) ρ₂ := by
    rw [mem_closedBall_zero_iff, norm_div, norm_one]
    exact hinv_le
  have hu_b1 : u ∈ ball (0 : ℂ) ρ₁ := hρ₂_sub hu_cl
  have hu_b : u ∈ ball (0 : ℂ) ρ :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hu_b1).trans hρ₁_le)
  have hpz_ne : p - z ≠ 0 := fun h0 ↦ by
    have := mem_ball_zero_iff.mp hz; rw [← sub_eq_zero.mp h0, hp1] at this; exact lt_irrefl 1 this
  have hψ_eq : ψ₀ u = z := by
    have hpz_add : p + z ≠ 0 := fun h0 ↦ by
      have := mem_ball_zero_iff.mp hz
      rw [show z = -p from eq_neg_of_add_eq_zero_right h0, norm_neg, hp1] at this
      exact lt_irrefl 1 this
    dsimp only [ψ₀, u, w, φ]
    have hw_eq : (1 : ℂ) / (I * (p + z) / (p - z)) = (p - z) / (I * (p + z)) := by
      field_simp [hpz_ne, hpz_add, Complex.I_ne_zero]
    rw [hw_eq]
    have hdiv : I * ((p - z) / (I * (p + z))) = (p - z) / (p + z) := by
      rw [← mul_div_assoc, mul_div_mul_left _ _ Complex.I_ne_zero]
    have h1_eq : 1 + I * ((p - z) / (I * (p + z))) = 2 * p / (p + z) := by
      rw [hdiv, ← div_self hpz_add, ← add_div]
      congr 1; ring
    have h1_sub : 1 - I * ((p - z) / (I * (p + z))) = 2 * z / (p + z) := by
      rw [hdiv, ← div_self hpz_add, ← sub_div]
      congr 1; ring
    rw [h1_eq, h1_sub]
    field_simp [hpz_add, hp0]
  have hgz_ne : p - g z ≠ 0 := fun h0 ↦ by
    have := mem_ball_zero_iff.mp (hg.mapsTo hz)
    rw [← sub_eq_zero.mp h0, hp1] at this; exact lt_irrefl 1 this
  have hpgz_ne : p + g z ≠ 0 := by
    rw [← hψ_eq, ← hG_eq ⟨(hρ_prop u hu_b).1, hψ_eq.symm ▸ hz⟩]
    exact (hρ_prop u hu_b).2
  have hF_inv : φ (g z) = 1 / F u := by
    dsimp only [F, φ]
    have hGψ : G (ψ₀ u) = g z := by rw [hψ_eq]; exact hG_eq ⟨hψ_eq.symm ▸ (hρ_prop u hu_b).1, hz⟩
    rw [hGψ]; field_simp [Complex.I_ne_zero, hgz_ne, hpgz_ne]
  have hden_u' : 1 + u * H₁ u ≠ 0 := hden_G₀ u hu_b1
  have hw_u : w = 1 / u := by simp [u]
  change φ (g z) - w + H₁ 0 = G₀ u
  rw [hF_inv, hF_eq u, hw_u]
  dsimp only [G₀]
  have hdiff1 : 1 / (u * (1 + u * H₁ u)) - 1 / u = -H₁ u / (1 + u * H₁ u) := by
    have hden_eq : (1 : ℂ) / u = (1 + u * H₁ u) / (u * (1 + u * H₁ u)) := by
      have h := mul_div_mul_right (1 : ℂ) u hden_u'
      simpa only [one_mul] using h.symm
    rw [hden_eq, ← sub_div, show (1 : ℂ) - (1 + u * H₁ u) = u * (-H₁ u) by ring,
      mul_div_mul_left _ _ hu0]
  rw [hdiff1]

private lemma cayley_orbit_tendsto_atTop {g : ℂ → ℂ} (hg : IsInnerFunction g)
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ g^[n] z) atTop (𝓝 p)) :
    (∀ z ∈ ball (0 : ℂ) 1, 0 < (I * (p + z) / (p - z)).im) ∧
      Tendsto (fun n : ℕ ↦ ‖I * (p + g^[n] 0) / (p - g^[n] 0)‖) atTop atTop := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  let φ : ℂ → ℂ := fun z ↦ I * (p + z) / (p - z)
  have hφ_im : ∀ z ∈ ball (0 : ℂ) 1, 0 < (φ z).im := fun _ hz ↦ cayley_upper_im_pos hp1 hz
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖φ (g^[n] 0)‖) atTop atTop := by
    have hsub_pos : ∀ n : ℕ, 0 < ‖p - g^[n] 0‖ := fun n ↦ norm_pos_iff.mpr fun h0 ↦ by
      have := mem_ball_zero_iff.mp (hg.mapsTo.iterate n (mem_ball_self one_pos))
      rw [← sub_eq_zero.mp h0, hp1] at this
      exact lt_irrefl 1 this
    have hsub_tend : Tendsto (fun n : ℕ ↦ ‖p - g^[n] 0‖) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa [sub_self] using ((tendsto_const_nhds (x := p)).sub
          (hconv 0 (mem_ball_self one_pos))).norm, Eventually.of_forall hsub_pos⟩
    have hadd_tend : Tendsto (fun n : ℕ ↦ ‖p + g^[n] 0‖) atTop (𝓝 2) := by
      have h1 := ((tendsto_const_nhds (x := p)).add (hconv 0 (mem_ball_self one_pos))).norm
      rwa [show p + p = 2 * p by ring, norm_mul, Complex.norm_ofNat, hp1, mul_one] at h1
    have hmul_tend := Tendsto.pos_mul_atTop two_pos hadd_tend hsub_tend.inv_tendsto_nhdsGT_zero
    refine hmul_tend.congr fun n ↦ ?_
    dsimp only [φ, Pi.inv_apply]
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, div_eq_mul_inv]
  exact ⟨hφ_im, hnorm_tend⟩

private lemma H10_eq_zero_of_cayley_step_data {g : ℂ → ℂ} (hg : IsInnerFunction g)
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ g^[n] z) atTop (𝓝 p))
    (hstep_zero : Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (g^[n + 1] 0) (g^[n] 0))
      atTop (𝓝 0))
    {ρ₂ M : ℝ} {H₁0 : ℂ} {G₀ : ℂ → ℂ}
    (hρ₂_pos : 0 < ρ₂) (hM_pos : 0 < M) (hG₀0 : G₀ 0 = 0) (hH0_im : H₁0.im = 0)
    (hG₀_lip : ∀ u ∈ closedBall (0 : ℂ) ρ₂, ∀ v ∈ closedBall (0 : ℂ) ρ₂,
      ‖G₀ u - G₀ v‖ ≤ M * ‖u - v‖)
    (hG₀_real : ∀ x : ℝ, |x| ≤ ρ₂ → (G₀ (x : ℂ)).im = 0)
    (hφ_step : ∀ z ∈ ball (0 : ℂ) 1, 1 / ‖I * (p + z) / (p - z)‖ ≤ ρ₂ →
      I * (p + g z) / (p - g z) - I * (p + z) / (p - z) + H₁0 =
        G₀ (1 / (I * (p + z) / (p - z)))) :
    H₁0 = 0 := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp1
  obtain ⟨hφ_im, hnorm_tend⟩ := cayley_orbit_tendsto_atTop hg hp hconv
  let φ : ℂ → ℂ := fun z ↦ I * (p + z) / (p - z)
  let w : ℕ → ℂ := fun n ↦ φ (g^[n] 0)
  have hgn_ball : ∀ n : ℕ, g^[n] 0 ∈ ball (0 : ℂ) 1 := fun n ↦
    hg.mapsTo.iterate n (mem_ball_self one_pos)
  have hw_im_pos : ∀ n : ℕ, 0 < (w n).im := fun n ↦ hφ_im _ (hgn_ball n)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hnorm_tend (max 1 (1 / ρ₂)))
  have hw_step_bd : ∀ n ≥ N₀, ‖w (n + 1) - w n + H₁0‖ ≤ M / ‖w n‖ ∧
      |(w (n + 1) - w n).im| ≤ M * (w n).im / ‖w n‖ ^ 2 := fun n hn ↦ by
    have hwn1 : 1 ≤ ‖w n‖ := (le_max_left _ _).trans (hN₀ n hn)
    have hinv_le : 1 / ‖w n‖ ≤ ρ₂ := by
      refine (div_le_iff₀ (zero_lt_one.trans_le hwn1)).mpr ?_
      rw [mul_comm]
      exact (div_le_iff₀ hρ₂_pos).mp ((le_max_right _ _).trans (hN₀ n hn))
    have heq := hφ_step (g^[n] 0) (hgn_ball n) hinv_le
    rw [← Function.iterate_succ_apply' g n 0] at heq
    change w (n + 1) - w n + H₁0 = G₀ (1 / w n) at heq
    have hu_cl : 1 / w n ∈ closedBall (0 : ℂ) ρ₂ := by
      simpa [mem_closedBall_zero_iff, norm_div] using hinv_le
    have hbd1 : ‖w (n + 1) - w n + H₁0‖ ≤ M / ‖w n‖ := by
      rw [heq]
      have hlip := hG₀_lip (1 / w n) hu_cl 0 (mem_closedBall_self hρ₂_pos.le)
      simpa [hG₀0, norm_div, ← div_eq_mul_inv] using hlip
    have hure_le : |(1 / w n).re| ≤ ρ₂ :=
      (Complex.abs_re_le_norm _).trans (by simpa [norm_div] using hinv_le)
    have hure_cl : ((1 / w n).re : ℂ) ∈ closedBall (0 : ℂ) ρ₂ := by
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact hure_le
    have hbd2 : |(w (n + 1) - w n).im| ≤ M * (w n).im / ‖w n‖ ^ 2 := by
      have him_eq : (w (n + 1) - w n).im = (G₀ (1 / w n) - G₀ ((1 / w n).re : ℂ)).im := by
        have h1 := congrArg Complex.im heq
        simp only [Complex.add_im, hH0_im, add_zero] at h1
        rw [h1, Complex.sub_im, hG₀_real (1 / w n).re hure_le, sub_zero]
      rw [him_eq]
      calc |(G₀ (1 / w n) - G₀ ((1 / w n).re : ℂ)).im|
          ≤ ‖G₀ (1 / w n) - G₀ ((1 / w n).re : ℂ)‖ := Complex.abs_im_le_norm _
        _ ≤ M * ‖1 / w n - ((1 / w n).re : ℂ)‖ := hG₀_lip _ hu_cl _ hure_cl
        _ = M * (w n).im / ‖w n‖ ^ 2 := by
            have hdiff : 1 / w n - ((1 / w n).re : ℂ) = ((1 / w n).im : ℂ) * I := by
              apply Complex.ext <;> simp
            rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              one_div, Complex.inv_im, Complex.normSq_eq_norm_sq, abs_div, abs_neg,
              abs_of_pos (hw_im_pos n), abs_of_pos (sq_pos_of_pos (zero_lt_one.trans_le hwn1))]
            ring
    exact ⟨hbd1, hbd2⟩
  by_contra hne0
  have ha_ne0 : H₁0.re ≠ 0 := fun hre ↦ hne0 (Complex.ext hre hH0_im)
  set a : ℝ := H₁0.re
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hnorm_tend (2 * M / |a|))
  set N : ℕ := max N₀ N₁
  have hstep_re : ∀ n ≥ N, |(w (n + 1)).re - (w n).re + a| ≤ |a| / 2 := fun n hn ↦ by
    have hbd := (hw_step_bd n ((le_max_left N₀ N₁).trans hn)).1
    have hwn_ge : 2 * M / |a| ≤ ‖w n‖ := hN₁ n ((le_max_right N₀ N₁).trans hn)
    have hwn_pos : 0 < ‖w n‖ := lt_of_lt_of_le (by positivity) hwn_ge
    calc |(w (n + 1)).re - (w n).re + a|
        = |(w (n + 1) - w n + H₁0).re| := by simp [a]
      _ ≤ ‖w (n + 1) - w n + H₁0‖ := Complex.abs_re_le_norm _
      _ ≤ M / ‖w n‖ := hbd
      _ ≤ |a| / 2 := (div_le_iff₀ hwn_pos).mpr (by
          have := mul_le_mul_of_nonneg_left hwn_ge (abs_nonneg a)
          rw [mul_div_cancel₀ _ (abs_ne_zero.mpr ha_ne0)] at this
          linarith)
  have hdiff_lb : ∀ n ≥ N, |a| / 2 ≤ ‖w (n + 1) - w n‖ := fun n hn ↦ by
    have h1 := hstep_re n hn
    have h2 := abs_sub_abs_le_abs_sub a ((w (n + 1)).re - (w n).re + a)
    rw [show a - ((w (n + 1)).re - (w n).re + a) = -((w (n + 1)).re - (w n).re) by ring,
      abs_neg] at h2
    have h3 : |a| / 2 ≤ |(w (n + 1) - w n).re| := by rw [Complex.sub_re]; linarith
    exact h3.trans (Complex.abs_re_le_norm _)
  have hre_growth : ∀ k : ℕ, (k : ℝ) * (|a| / 2) - |(w N).re| ≤ ‖w (N + k)‖ := fun k ↦ by
    have hsum : ∑ j ∈ Finset.range k, ((w (N + j + 1)).re - (w (N + j)).re + a) =
        (w (N + k)).re - (w N).re + (k : ℝ) * a := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring_nf
    have htri : |∑ j ∈ Finset.range k, ((w (N + j + 1)).re - (w (N + j)).re + a)| ≤
        (k : ℝ) * (|a| / 2) := by
      calc |∑ j ∈ Finset.range k, ((w (N + j + 1)).re - (w (N + j)).re + a)|
          ≤ ∑ j ∈ Finset.range k, |(w (N + j + 1)).re - (w (N + j)).re + a| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range k, (|a| / 2) :=
            Finset.sum_le_sum fun j _ ↦ hstep_re (N + j) (Nat.le_add_right N j)
        _ = (k : ℝ) * (|a| / 2) := by simp
    rw [hsum] at htri
    have h1 : (k : ℝ) * |a| ≤ |(w (N + k)).re - (w N).re| + (k : ℝ) * (|a| / 2) := by
      have hka : (k : ℝ) * |a| = |((k : ℝ) * a)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [hka]
      have hsub : ((w (N + k)).re - (w N).re + (k : ℝ) * a) -
          ((w (N + k)).re - (w N).re) = (k : ℝ) * a := by ring
      calc |(k : ℝ) * a| = |((w (N + k)).re - (w N).re + (k : ℝ) * a) -
            ((w (N + k)).re - (w N).re)| := by rw [hsub]
        _ ≤ |(w (N + k)).re - (w N).re + (k : ℝ) * a| +
            |(w (N + k)).re - (w N).re| := abs_sub _ _
        _ ≤ (k : ℝ) * (|a| / 2) + |(w (N + k)).re - (w N).re| := by linarith
        _ = _ := add_comm _ _
    have h2 := abs_sub ((w (N + k)).re) ((w N).re)
    have h3 := Complex.abs_re_le_norm (w (N + k))
    linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((4 * |(w N).re| + 4) / |a|)
  have hK₀_bd : ∀ k ≥ K₀, (k : ℝ) * (|a| / 4) ≤ ‖w (N + k)‖ := fun k hk ↦ by
    have hk_r : (4 * |(w N).re| + 4) / |a| < (k : ℝ) := hK₀.trans_le (Nat.cast_le.mpr hk)
    have h1 : |(w N).re| ≤ (k : ℝ) * (|a| / 4) := by
      have := (div_lt_iff₀ (abs_pos.mpr ha_ne0)).mp hk_r
      linarith
    linarith [hre_growth k]
  have hsum_inv_sq : Summable (fun k : ℕ ↦ M / ‖w (N + k)‖ ^ 2) := by
    have htail : Summable (fun k : ℕ ↦ M / (((k + K₀ : ℕ) : ℝ) * (|a| / 4)) ^ 2) := by
      have h1 : Summable (fun m : ℕ ↦ (M / (|a| / 4) ^ 2) * (1 / ((m : ℝ) ^ 2))) :=
        (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
      refine (h1.comp_injective (add_left_injective K₀)).congr fun k ↦ by
        dsimp only [Function.comp_def]; ring
    refine (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le
      (fun _ ↦ by positivity) (fun k ↦ ?_) htail)
    have hk_pos : 0 < ((K₀ + k : ℕ) : ℝ) * (|a| / 4) := by
      have : 0 < K₀ := by
        have : 0 < (4 * |(w N).re| + 4) / |a| := by positivity
        exact_mod_cast (by linarith [hK₀] : (0 : ℝ) < K₀)
      have : 0 < K₀ + k := Nat.add_pos_left this k
      positivity
    rw [add_comm k K₀]
    exact div_le_div_of_nonneg_left hM_pos.le (sq_pos_of_pos hk_pos)
      ((sq_le_sq₀ hk_pos.le (norm_nonneg _)).mpr (hK₀_bd (K₀ + k) (Nat.le_add_right K₀ k)))
  set S_im : ℝ := ∑' k : ℕ, M / ‖w (N + k)‖ ^ 2
  set L : ℝ := (w N).im * Real.exp S_im
  have hL_pos : 0 < L := mul_pos (hw_im_pos N) (Real.exp_pos _)
  have him_bd : ∀ k : ℕ, (w (N + k)).im ≤ L := fun k ↦ by
    have hstep_im : ∀ j : ℕ,
        (w (N + j + 1)).im ≤ (w (N + j)).im * Real.exp (M / ‖w (N + j)‖ ^ 2) := fun j ↦ by
      have h2 := (hw_step_bd (N + j) ((le_max_left N₀ N₁).trans (Nat.le_add_right N j))).2
      have hle := (abs_le.mp h2).2
      rw [Complex.sub_im] at hle
      have hdiv_eq : M * (w (N + j)).im / ‖w (N + j)‖ ^ 2 =
          (w (N + j)).im * (M / ‖w (N + j)‖ ^ 2) := by ring
      have hmul : (w (N + j + 1)).im ≤ (w (N + j)).im * (M / ‖w (N + j)‖ ^ 2 + 1) := by
        linarith
      exact hmul.trans (mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (M / ‖w (N + j)‖ ^ 2)) (hw_im_pos (N + j)).le)
    have hind : ∀ j : ℕ, (w (N + j)).im ≤
        (w N).im * Real.exp (∑ i ∈ Finset.range j, M / ‖w (N + i)‖ ^ 2) := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc]
        refine (hstep_im j).trans ?_
        rw [Finset.sum_range_succ, Real.exp_add]
        calc (w (N + j)).im * Real.exp (M / ‖w (N + j)‖ ^ 2)
            ≤ ((w N).im * Real.exp (∑ i ∈ Finset.range j, M / ‖w (N + i)‖ ^ 2)) *
                Real.exp (M / ‖w (N + j)‖ ^ 2) :=
              mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
          _ = _ := by ring
    refine (hind k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (hw_im_pos N).le)
    exact hsum_inv_sq.sum_le_tsum (Finset.range k) (fun _ _ ↦ by positivity)
  have hcosh_lb : ∀ k : ℕ, 1 + (|a| / 2) ^ 2 / (2 * L ^ 2) ≤
      Real.cosh (2 * TauCeti.hyperbolicDist (g^[N + k + 1] 0) (g^[N + k] 0)) := fun k ↦ by
    have hcay : ∀ z ∈ ball (0 : ℂ) 1, (φ z - I) / (φ z + I) = starRingEnd ℂ p * z := fun z hz ↦ by
      have hp_conj : starRingEnd ℂ p = p⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [Complex.mul_conj', hp1]; norm_num)
      have hz_ne : p - z ≠ 0 := fun h0 ↦ by
        have := mem_ball_zero_iff.mp hz; rw [← sub_eq_zero.mp h0, hp1] at this
        exact lt_irrefl 1 this
      have hsub_num : φ z - I = 2 * I * z / (p - z) := by
        dsimp only [φ]; field_simp [hz_ne]; ring
      have hadd_den : φ z + I = 2 * I * p / (p - z) := by
        dsimp only [φ]; field_simp [hz_ne]; ring
      have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      rw [hsub_num, hadd_den, div_div_div_cancel_right₀ hz_ne, mul_div_mul_left _ _ h2I, hp_conj,
        div_eq_mul_inv, mul_comm z p⁻¹]
    have hdist_le : dist (⟨w (N + k + 1), hw_im_pos _⟩ : ℍ) ⟨w (N + k), hw_im_pos _⟩ ≤
        2 * TauCeti.hyperbolicDist (g^[N + k + 1] 0) (g^[N + k] 0) := by
      rw [Fuchsian.dist_upperHalfPlane_eq_two_mul_hyperbolicDist_cayley]
      dsimp only [UpperHalfPlane.coe_mk, w]
      rw [hcay _ (hgn_ball _), hcay _ (hgn_ball _)]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      refine TauCeti.hyperbolicDist_map_le (by fun_prop) (fun z hz ↦ ?_)
        (hgn_ball (N + k + 1)) (hgn_ball (N + k))
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_conj, hp1, one_mul]
      exact mem_ball_zero_iff.mp hz
    have hcosh_mono :
        Real.cosh (dist (⟨w (N + k + 1), hw_im_pos _⟩ : ℍ) ⟨w (N + k), hw_im_pos _⟩) ≤
          Real.cosh (2 * TauCeti.hyperbolicDist (g^[N + k + 1] 0) (g^[N + k] 0)) :=
      Real.cosh_le_cosh.mpr (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (mul_nonneg zero_le_two
          (TauCeti.hyperbolicDist_nonneg (g^[N + k + 1] 0) (g^[N + k] 0)))]
        exact hdist_le)
    have hch := UpperHalfPlane.cosh_dist (⟨w (N + k + 1), hw_im_pos _⟩ : ℍ)
      ⟨w (N + k), hw_im_pos _⟩
    change Real.cosh (dist (⟨w (N + k + 1), hw_im_pos _⟩ : ℍ) ⟨w (N + k), hw_im_pos _⟩) =
      1 + dist (w (N + k + 1)) (w (N + k)) ^ 2 /
        (2 * (w (N + k + 1)).im * (w (N + k)).im) at hch
    have hnum : (|a| / 2) ^ 2 ≤ dist (w (N + k + 1)) (w (N + k)) ^ 2 := by
      rw [dist_eq_norm]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
        (hdiff_lb (N + k) (Nat.le_add_right N k))
    have hden_le : 2 * (w (N + k + 1)).im * (w (N + k)).im ≤ 2 * L ^ 2 := by
      have h1 : (w (N + k + 1)).im ≤ L := by simpa [add_assoc] using him_bd (k + 1)
      have h2 : (w (N + k)).im ≤ L := him_bd k
      nlinarith [hw_im_pos (N + k + 1), hw_im_pos (N + k)]
    have hden_pos : 0 < 2 * (w (N + k + 1)).im * (w (N + k)).im :=
      mul_pos (mul_pos two_pos (hw_im_pos _)) (hw_im_pos _)
    have hdiv : (|a| / 2) ^ 2 / (2 * L ^ 2) ≤
        dist (w (N + k + 1)) (w (N + k)) ^ 2 / (2 * (w (N + k + 1)).im * (w (N + k)).im) :=
      div_le_div₀ (sq_nonneg _) hnum hden_pos hden_le
    linarith
  have hcosh_tend : Tendsto (fun k : ℕ ↦
      Real.cosh (2 * TauCeti.hyperbolicDist (g^[N + k + 1] 0) (g^[N + k] 0)))
      atTop (𝓝 1) := by
    have ht : Tendsto (fun k : ℕ ↦
        2 * TauCeti.hyperbolicDist (g^[N + k + 1] 0) (g^[N + k] 0)) atTop (𝓝 0) := by
      have h0 := (hstep_zero.comp (tendsto_add_atTop_nat N)).const_mul 2
      simpa [Function.comp_def, add_comm N] using h0
    have hcosh := Real.continuous_cosh.continuousAt.tendsto.comp ht
    simpa [Function.comp_def] using hcosh
  have h1le := ge_of_tendsto hcosh_tend (Eventually.of_forall hcosh_lb)
  have hpos_eps : 0 < (|a| / 2) ^ 2 / (2 * L ^ 2) :=
    div_pos (sq_pos_of_pos (half_pos (abs_pos.mpr ha_ne0))) (by positivity)
  linarith

private lemma not_summable_of_cayley_step_data {g : ℂ → ℂ} (hg : IsInnerFunction g)
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ g^[n] z) atTop (𝓝 p))
    (hq_conv : TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ p) atTop (ball (0 : ℂ) 1))
    (hstep_zero : Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (g^[n + 1] 0) (g^[n] 0))
      atTop (𝓝 0))
    {ρ₂ M : ℝ} {H₁0 : ℂ} {G₀ : ℂ → ℂ}
    (hρ₂_pos : 0 < ρ₂) (hM_pos : 0 < M) (hG₀0 : G₀ 0 = 0) (hH0_im : H₁0.im = 0)
    (hG₀_lip : ∀ u ∈ closedBall (0 : ℂ) ρ₂, ∀ v ∈ closedBall (0 : ℂ) ρ₂,
      ‖G₀ u - G₀ v‖ ≤ M * ‖u - v‖)
    (hG₀_real : ∀ x : ℝ, |x| ≤ ρ₂ → (G₀ (x : ℂ)).im = 0)
    (hφ_step : ∀ z ∈ ball (0 : ℂ) 1, 1 / ‖I * (p + z) / (p - z)‖ ≤ ρ₂ →
      I * (p + g z) / (p - g z) - I * (p + z) / (p - z) + H₁0 =
        G₀ (1 / (I * (p + z) / (p - z)))) :
    ¬ Summable (fun n : ℕ ↦ 1 - ‖g^[n] 0‖) := by
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hH₁0_zero : H₁0 = 0 := H10_eq_zero_of_cayley_step_data hg hp hconv hstep_zero
    hρ₂_pos hM_pos hG₀0 hH0_im hG₀_lip hG₀_real hφ_step
  obtain ⟨hφ_im, hnorm_tend⟩ := cayley_orbit_tendsto_atTop hg hp hconv
  let φ : ℂ → ℂ := fun z ↦ I * (p + z) / (p - z)
  let w : ℕ → ℂ := fun n ↦ φ (g^[n] 0)
  have hgn_ball : ∀ n : ℕ, g^[n] 0 ∈ ball (0 : ℂ) 1 := fun n ↦
    hg.mapsTo.iterate n (mem_ball_self one_pos)
  have hw_im_pos : ∀ n : ℕ, 0 < (w n).im := fun n ↦ hφ_im _ (hgn_ball n)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hnorm_tend (max 1 (1 / ρ₂)))
  have hw_sq_step : ∀ n ≥ N₀,
      ‖w (n + 1)‖ ^ 2 ≤ ‖w n‖ ^ 2 + (2 * M + M ^ 2 * ρ₂ ^ 2) := fun n hn ↦ by
    have hwn1 : 1 ≤ ‖w n‖ := (le_max_left _ _).trans (hN₀ n hn)
    have hinv_le : 1 / ‖w n‖ ≤ ρ₂ := by
      refine (div_le_iff₀ (zero_lt_one.trans_le hwn1)).mpr ?_
      rw [mul_comm]
      exact (div_le_iff₀ hρ₂_pos).mp ((le_max_right _ _).trans (hN₀ n hn))
    have heq := hφ_step (g^[n] 0) (hgn_ball n) hinv_le
    rw [← Function.iterate_succ_apply' g n 0, hH₁0_zero, add_zero] at heq
    change w (n + 1) - w n = G₀ (1 / w n) at heq
    have hu_cl : 1 / w n ∈ closedBall (0 : ℂ) ρ₂ := by
      simpa [mem_closedBall_zero_iff, norm_div] using hinv_le
    have hbd : ‖w (n + 1) - w n‖ ≤ M / ‖w n‖ := by
      rw [heq]
      have hlip := hG₀_lip (1 / w n) hu_cl 0 (mem_closedBall_self hρ₂_pos.le)
      simpa [hG₀0, norm_div, ← div_eq_mul_inv] using hlip
    have htri : ‖w (n + 1)‖ ≤ ‖w n‖ + M / ‖w n‖ := by
      have h := norm_add_le (w n) (w (n + 1) - w n)
      rw [show w n + (w (n + 1) - w n) = w (n + 1) by ring] at h
      linarith
    have hsq : ‖w (n + 1)‖ ^ 2 ≤ (‖w n‖ + M / ‖w n‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
    have hexp : (‖w n‖ + M / ‖w n‖) ^ 2 = ‖w n‖ ^ 2 + 2 * M + M ^ 2 * (1 / ‖w n‖) ^ 2 := by
      field_simp [(zero_lt_one.trans_le hwn1).ne']; ring
    have hsq_inv : (1 / ‖w n‖) ^ 2 ≤ ρ₂ ^ 2 :=
      (sq_le_sq₀ (by positivity) hρ₂_pos.le).mpr hinv_le
    nlinarith [sq_nonneg M]
  set B : ℝ := 2 * M + M ^ 2 * ρ₂ ^ 2
  have hw_sq_growth : ∀ k : ℕ, ‖w (N₀ + k)‖ ^ 2 ≤ ‖w N₀‖ ^ 2 + B * (k : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc]
      have hstep := hw_sq_step (N₀ + k) (Nat.le_add_right N₀ k)
      push_cast; linarith
  have hw_im_ge : ∀ n : ℕ, (w 0).im ≤ (w n).im := fun n ↦ by
    have hmono : ∀ m : ℕ, (w m).im ≤ (w (m + 1)).im := fun m ↦ by
      have hwolf := (wolff_lemma hg.differentiableOn hg.mapsTo hp hq_conv).1
        (g^[m] 0) (hgn_ball m)
      have hm_eq : ∀ u ∈ ball (0 : ℂ) 1, (φ u).im = (1 - ‖u‖ ^ 2) / ‖p - u‖ ^ 2 := fun u _ ↦ by
        have hre : (φ u).im = ((p + u) / (p - u)).re := by
          have : φ u = I * ((p + u) / (p - u)) := by dsimp only [φ]; ring
          rw [this, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
        rw [hre, Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
        congr 1
        have hp2 : p.re * p.re + p.im * p.im = 1 := by
          have h := congrArg (· ^ 2) hp1
          rwa [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
        nlinarith
      dsimp only [w]
      rw [Function.iterate_succ_apply', hm_eq _ (hgn_ball m), hm_eq _ (hg.mapsTo (hgn_ball m))]
      have h1 : 0 < (1 - ‖g^[m] 0‖ ^ 2) / ‖p - g^[m] 0‖ ^ 2 := by
        have hgn_ne : p - g^[m] 0 ≠ 0 := fun h0 ↦ by
          have := mem_ball_zero_iff.mp (hgn_ball m); rw [← sub_eq_zero.mp h0, hp1] at this
          exact lt_irrefl 1 this
        exact div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
          (mem_ball_zero_iff.mp (hgn_ball m))) (sq_pos_of_pos (norm_pos_iff.mpr hgn_ne))
      rw [← inv_le_inv₀ (by
        have hgn_ne : p - g (g^[m] 0) ≠ 0 := fun h0 ↦ by
          have := mem_ball_zero_iff.mp (hg.mapsTo (hgn_ball m))
          rw [← sub_eq_zero.mp h0, hp1] at this; exact lt_irrefl 1 this
        exact div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
          (mem_ball_zero_iff.mp (hg.mapsTo (hgn_ball m))))
          (sq_pos_of_pos (norm_pos_iff.mpr hgn_ne))) h1, inv_div, inv_div]
      exact hwolf
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (hmono n)
  set D : ℝ := max (2 * ‖w N₀‖ ^ 2 + 2) (2 * B + 1)
  have hD_pos : 0 < D := by positivity
  set c : ℝ := 2 * (w 0).im / D
  have hc_pos : 0 < c := div_pos (mul_pos two_pos (hw_im_pos 0)) hD_pos
  have hlb_sum : ∀ k : ℕ, c / ((k : ℝ) + 1) ≤ 1 - ‖g^[N₀ + k] 0‖ := fun k ↦ by
    have hgn_ne : g^[N₀ + k] 0 ≠ p := fun h0 ↦ by
      have := mem_ball_zero_iff.mp (hgn_ball (N₀ + k)); rw [h0, hp1] at this
      exact lt_irrefl 1 this
    have hsq := one_sub_sq_norm_eq_of_uhp_cayley hp1 hgn_ne
    have hden_le : ‖w (N₀ + k) + I‖ ^ 2 ≤ D * ((k : ℝ) + 1) := by
      have htri : ‖w (N₀ + k) + I‖ ^ 2 ≤ (‖w (N₀ + k)‖ + 1) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
          ((norm_add_le _ _).trans (by simp))
      have h2sq : (‖w (N₀ + k)‖ + 1) ^ 2 ≤ 2 * ‖w (N₀ + k)‖ ^ 2 + 2 := by
        nlinarith [sq_nonneg (‖w (N₀ + k)‖ - 1)]
      have hgr := hw_sq_growth k
      have hD1 : 2 * ‖w N₀‖ ^ 2 + 2 ≤ D := le_max_left _ _
      have hD2 : 2 * B ≤ D := by linarith [le_max_right (2 * ‖w N₀‖ ^ 2 + 2) (2 * B + 1)]
      nlinarith
    have hden_pos : 0 < ‖w (N₀ + k) + I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
      linarith [hw_im_pos (N₀ + k)])
    have hsq_lb : 2 * c / ((k : ℝ) + 1) ≤ 1 - ‖g^[N₀ + k] 0‖ ^ 2 := by
      have hnum_le : 4 * (w 0).im ≤ 4 * (w (N₀ + k)).im :=
        mul_le_mul_of_nonneg_left (hw_im_ge (N₀ + k)) (by norm_num)
      have hdiv_le : 4 * (w 0).im / (D * ((k : ℝ) + 1)) ≤
          4 * (w (N₀ + k)).im / ‖w (N₀ + k) + I‖ ^ 2 :=
        div_le_div₀ (mul_nonneg (by norm_num) (hw_im_pos (N₀ + k)).le) hnum_le hden_pos hden_le
      have hc_eq : 2 * c / ((k : ℝ) + 1) = 4 * (w 0).im / (D * ((k : ℝ) + 1)) := by
        dsimp only [c]; field_simp [hD_pos.ne', show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [hsq, hc_eq]
      exact hdiv_le
    have hgn_lt : ‖g^[N₀ + k] 0‖ < 1 := mem_ball_zero_iff.mp (hgn_ball (N₀ + k))
    have h1sub : 1 - ‖g^[N₀ + k] 0‖ ^ 2 ≤ 2 * (1 - ‖g^[N₀ + k] 0‖) := by
      have h1 : 1 - ‖g^[N₀ + k] 0‖ ^ 2 = (1 + ‖g^[N₀ + k] 0‖) * (1 - ‖g^[N₀ + k] 0‖) := by ring
      rw [h1]
      nlinarith
    have h2 : 2 * (c / ((k : ℝ) + 1)) = 2 * c / ((k : ℝ) + 1) := by ring
    linarith
  intro hsum
  have hsum_shift : Summable (fun k : ℕ ↦ 1 - ‖g^[N₀ + k] 0‖) := by
    simpa [add_comm] using (summable_nat_add_iff N₀).mpr hsum
  have hharm : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    have h1 : Summable (fun k : ℕ ↦ c / ((k : ℝ) + 1)) :=
      Summable.of_nonneg_of_le (fun k ↦ by positivity) hlb_sum hsum_shift
    exact (h1.mul_left c⁻¹).congr fun k ↦ by field_simp [hc_pos.ne']
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
    simpa [add_comm] using hharm))

/-- **BFJK–Doering–Mañé Recurrence at a Non-Singular Doubly Parabolic Denjoy–Wolff Point
(under standard Lean axioms)** (Barański–Fagella–Jarque–Karpińska 2019, *J. Anal. Math.* 137, Thm.
B;
Doering–Mañé 1991, Cor. 1): if `g` is a doubly parabolic inner function with boundary
Denjoy–Wolff point `p ∈ sphere 0 1` and `g` extends holomorphically to an open ball
`Metric.ball p r` (`0 < r`), then `innerRadialMap g` is conservative with respect to
`Complex.unitCircleMeasure`. -/
theorem IsInnerFunction.conservative_innerRadialMap_of_doublyParabolic_of_holomorphic_extension
    {g : ℂ → ℂ} (hg : IsInnerFunction g) (hdp : HasCowenType g .doublyParabolic)
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ g^[n] z) atTop (𝓝 p))
    {r : ℝ} (hr : 0 < r) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball p r))
    (hG_eq : EqOn G g (ball p r ∩ ball (0 : ℂ) 1)) :
    Conservative (innerRadialMap g) unitCircleMeasure := by
  refine hg.conservative_innerRadialMap_of_not_summable (mem_ball_self one_pos) ?_
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hnot : ¬ IsEllipticAut g := fun hell ↦ by
    obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := isEllipticAut_iff.mp hell
    exact absurd (hdp.unique hg.mapsTo (hasCowenType_elliptic_iff.mpr
      ⟨hg.differentiableOn, hg.mapsTo, z₀, hz₀, hgz₀⟩)) (by decide)
  obtain ⟨q, _, hq_conv, _, δ, hδ0, hδ1, hang_q⟩ : ∃ q ∈ sphere (0 : ℂ) 1,
      TendstoLocallyUniformlyOn (fun n z ↦ g^[n] z) (fun _ ↦ q) atTop (ball 0 1) ∧
      HasNontangentialLimit g q q ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ HasAngularDerivAt g q q δ := by
    rcases exists_fixedPt_or_denjoy_wolff_sphere hg.differentiableOn hg.mapsTo hnot with
      ⟨z₀, hz₀, hgz₀, _, _⟩ | ⟨_, q, hq_spec, _⟩
    · exact absurd (hdp.unique hg.mapsTo (hasCowenType_elliptic_iff.mpr
        ⟨hg.differentiableOn, hg.mapsTo, z₀, hz₀, hgz₀⟩)) (by decide)
    · exact ⟨q, hq_spec⟩
  have hpq : p = q := tendsto_nhds_unique (hconv 0 (mem_ball_self one_pos))
    (hq_conv.tendsto_at (mem_ball_self one_pos))
  subst hpq
  have hstep_zero : Tendsto (fun n : ℕ ↦ TauCeti.hyperbolicDist (g^[n + 1] 0) (g^[n] 0))
      atTop (𝓝 0) :=
    hyperbolicDist_iterate_succ_tendsto_zero_of_doublyParabolic hg.differentiableOn hg.mapsTo hdp
      (mem_ball_self one_pos)
  have hδ_eq1 : δ = 1 := by
    refine le_antisymm hδ1 (not_lt.mp fun hlt ↦ ?_)
    obtain ⟨c, hc, hbd⟩ := (hasAngularDerivAt_lt_one_iff_exists_le_hyperbolicDist
      hg.differentiableOn hg.mapsTo hp1 hδ0 hδ1 hang_q).mp hlt
    have h0le : c ≤ 0 :=
      ge_of_tendsto (by simpa [Function.iterate_succ_apply'] using hstep_zero.const_mul 2)
        (Eventually.of_forall fun n ↦
          hbd (g^[n] 0) (hg.mapsTo.iterate n (mem_ball_self one_pos)))
    linarith
  subst hδ_eq1
  have hG_cont : ContinuousOn G (ball p r) := hG.continuousOn
  have hGp : G p = p := by
    have hconv0 := hconv 0 (mem_ball_self one_pos)
    have hconv1 : Tendsto (fun n : ℕ ↦ g^[n + 1] 0) atTop (𝓝 p) :=
      hconv0.comp (tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv0 r hr
    have hev : ∀ᶠ n : ℕ in atTop, G (g^[n] 0) = g^[n + 1] 0 :=
      eventually_atTop.mpr ⟨N, fun n hn ↦ by
        rw [Function.iterate_succ_apply']
        exact hG_eq ⟨hN n hn, hg.mapsTo.iterate n (mem_ball_self one_pos)⟩⟩
    have hG_lim : Tendsto (fun n : ℕ ↦ G (g^[n] 0)) atTop (𝓝 (G p)) :=
      (hG_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).tendsto.comp hconv0
    exact tendsto_nhds_unique hG_lim (hconv1.congr' (hev.mono fun _ hn ↦ hn.symm))
  have hG_deriv : deriv G p = 1 := by
    have hGa : HasDerivAt G (deriv G p) p :=
      (hG.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have hrad : Tendsto (fun t : ℝ ↦ (t : ℂ) * p) (𝓝[<] (1 : ℝ)) (𝓝[≠] p) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ ↦ (t : ℂ) * p := by fun_prop
        exact (hc.tendsto' 1 p (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsLT zero_lt_one] with t
          (ht : t < 1) ht01 heq
        have hn := congrArg norm heq
        rw [norm_mul, Complex.norm_real, hp1, mul_one, Real.norm_of_nonneg ht01.1.le] at hn
        linarith
    have h1 : Tendsto (fun t : ℝ ↦ (p - G ((t : ℂ) * p)) / (p - (t : ℂ) * p))
        (𝓝[<] (1 : ℝ)) (𝓝 (deriv G p)) := by
      refine ((hasDerivAt_iff_tendsto_slope.mp hGa).comp hrad).congr fun t ↦ ?_
      simp only [Function.comp_apply, slope_def_field, hGp]
      rw [← neg_sub p (G ((t : ℂ) * p)), ← neg_sub p ((t : ℂ) * p), neg_div_neg_eq]
    have h2 : Tendsto (fun t : ℝ ↦ (p - G ((t : ℂ) * p)) / (p - (t : ℂ) * p))
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      refine hang_q.tendsto_radial_div.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        Ioo_mem_nhdsLT (max_lt (sub_lt_self 1 hr) zero_lt_one)] with t (ht1 : t < 1) ht
      have hmax := lt_of_le_of_lt (le_max_left _ _) ht.1
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
      rw [hG_eq ⟨by
        rw [mem_ball, dist_eq_norm,
          show (t : ℂ) * p - p = ((t - 1 : ℝ) : ℂ) * p by push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonpos (sub_nonpos.mpr ht1.le), hp1, mul_one]
        linarith, by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht0.le, hp1, mul_one]; exact ht1⟩]
    exact tendsto_nhds_unique h1 h2
  have hG_norm : ∀ ξ ∈ sphere (0 : ℂ) 1 ∩ ball p r, ‖G ξ‖ = 1 := fun ξ ⟨hξs, hξr⟩ ↦ by
    by_contra hne
    have hcont : ContinuousAt (fun z ↦ ‖G z‖) ξ :=
      (hG_cont.continuousAt (isOpen_ball.mem_nhds hξr)).norm
    obtain ⟨δ', hδ', hsub⟩ := Metric.eventually_nhds_iff_ball.mp
      (Metric.tendsto_nhds.mp hcont.tendsto |‖G ξ‖ - 1| (abs_pos.mpr (sub_ne_zero.mpr hne)))
    set ε : ℝ := min δ' (r - dist ξ p)
    have hε : 0 < ε := lt_min hδ' (sub_pos.mpr (mem_ball.mp hξr))
    have hball_pos : 0 < unitCircleMeasure (ball ξ ε) :=
      unitCircleMeasure_ball_pos (mem_unitCircleSet_iff.mpr (mem_sphere_zero_iff_norm.mp hξs)) hε
    have hae : ∀ᵐ ζ ∂unitCircleMeasure, ζ ∈ unitCircleSet ∧ ‖innerRadialMap g ζ‖ = 1 :=
      ae_mem_unitCircleSet.and hg.ae_norm_innerRadialMap_eq_one
    have hinter : (ball ξ ε ∩ {ζ | ζ ∈ unitCircleSet ∧ ‖innerRadialMap g ζ‖ = 1}).Nonempty := by
      refine MeasureTheory.nonempty_of_measure_ne_zero (μ := unitCircleMeasure) fun h0 ↦ ?_
      have hdiff : unitCircleMeasure
          (ball ξ ε \ {ζ | ζ ∈ unitCircleSet ∧ ‖innerRadialMap g ζ‖ = 1}) = 0 :=
        measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp hae)
      have hle := measure_le_inter_add_sdiff unitCircleMeasure (ball ξ ε)
        {ζ | ζ ∈ unitCircleSet ∧ ‖innerRadialMap g ζ‖ = 1}
      rw [h0, hdiff, add_zero] at hle
      exact hball_pos.ne' (le_antisymm hle bot_le)
    obtain ⟨ζ, hζb, hζu, hζ1⟩ := hinter
    have hζr : ζ ∈ ball p r := by
      have := dist_triangle ζ ξ p
      have := mem_ball.mp hζb
      have := min_le_right δ' (r - dist ξ p)
      rw [mem_ball]; linarith
    have hrad : innerRadialMap g ζ = G ζ := by
      refine innerRadialMap_eq_of_tendsto hζu ?_
      have hpath : Tendsto (fun t : ℝ ↦ (t : ℂ) * ζ) (𝓝[<] (1 : ℝ)) (𝓝 ζ) := by
        have hc : Continuous fun t : ℝ ↦ (t : ℂ) * ζ := by fun_prop
        exact (hc.tendsto' 1 ζ (by simp)).mono_left nhdsWithin_le_nhds
      refine ((hG_cont.continuousAt (isOpen_ball.mem_nhds hζr)).tendsto.comp hpath).congr' ?_
      filter_upwards [(hpath.eventually (isOpen_ball.mem_nhds hζr)).and self_mem_nhdsWithin,
        Ioo_mem_nhdsLT zero_lt_one] with t ⟨htr, ht1⟩ ht01
      change G ((t : ℂ) * ζ) = g ((t : ℂ) * ζ)
      refine hG_eq ⟨htr, ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht01.1.le,
        mem_unitCircleSet_iff.mp hζu, mul_one]
      exact ht1
    have hd := hsub ζ (lt_of_lt_of_le (mem_ball.mp hζb) (min_le_left _ _))
    rw [← hrad, hζ1, Real.dist_eq, abs_sub_comm] at hd
    exact lt_irrefl _ hd
  obtain ⟨ρ₂, M, H₁0, G₀, hρ₂_pos, hM_pos, hG₀0, hH0_im, hG₀_lip, hG₀_real, hφ_step⟩ :=
    holomorphic_extension_cayley_step_data hg hp hr hG hG_eq hGp hG_deriv hG_norm
  exact not_summable_of_cayley_step_data hg hp hconv hq_conv hstep_zero
    hρ₂_pos hM_pos hG₀0 hH0_im hG₀_lip hG₀_real hφ_step

end ConservativityAndBFJK

end Complex
