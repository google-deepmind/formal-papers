/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.BarrierNecessity
public import PaperLib.Analysis.EllipticBoundaryContinuity.EquilibriumMeasure
public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerRegularity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.PDE.Perron.Regular

/-!
# Wiener Barrier Construction and Littman--Stampacchia--Weinberger Equivalence

This module proves the sufficiency direction of Wiener's capacity criterion on Euclidean spaces
$\mathbb{R}^\iota$ ($|\iota| \ge 3$) and combines all four (under standard Lean axioms) directions
to
establish the
Littman--Stampacchia--Weinberger boundary regularity invariance theorem.

## Proof outline

1. **Evans--Vasilesco continuity**: if a finite measure $\mu$ supported in a compact subset
   $F \subseteq \overline{B}_{1/4}$ has a finite Green potential $G_{B_1}\mu$ whose restriction to
   $F$ is continuous, then $G_{B_1}\mu$ is continuous on $B_{1/2}$.
2. **Continuous approximate equilibrium potentials**: combining Egorov's theorem on the smooth
   approximants of the equilibrium potential from
   `PaperLib.Analysis.EllipticBoundaryContinuity.exists_wiener_equilibriumMeasure` with inner
   regularity and Evans--Vasilesco continuity yields continuous compactly supported Green
   potentials arbitrarily close to $1$ at $0$ with explicit outer decay.
3. **Locally-finite-infimum barrier**: on a domain $\Omega \subseteq B_{1/4}$ with $0 \notin \Omega$
   satisfying Wiener's capacity condition at $0$, the pointwise infimum
   $W(x) = \inf_m 2^{m+1}(1 - p_m(x) + 4^{-(m+1)})$ coincides with a finite minimum on each annulus
   $B_{1/2} \setminus \overline{B}_{r_k}$ and defines a classical Perron barrier
   `TauCeti.IsBarrier Ω 0 W`.
4. **Transport and master equivalence**: locality, Haar scaling, and affine isometry transport
   extend the barrier construction to arbitrary bounded open sets in $\mathbb{R}^\iota$
   ($|\iota| \ge 3$), completing the pure-proof under standard Lean axioms of
   `TauCeti.PDE.littman_stampacchia_weinberger_iff`.

## Main declarations

* `TauCeti.PDE.hasWienerConditionAt_imp_exists_isBarrier`: Wiener capacity divergence implies the
  existence of a classical Laplacian Perron barrier in $\mathbb{R}^\iota$ ($|\iota| \ge 3$).
* `TauCeti.PDE.littman_stampacchia_weinberger_iff_proof`: complete proof in Lean with standard
  axioms of the
  Littman--Stampacchia--Weinberger boundary regularity invariance theorem.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace InnerProductSpace
open scoped Distributions NNReal ENNReal RealInnerProductSpace ContDiff

namespace TauCeti.PDE

/-! ### 1. Evans--Vasilesco Continuity and Continuous Approximate Equilibrium Potentials -/

section EvansVasilesco

private theorem ballGreenKernelExt_le_two_pow_mul {n : ℕ} (hn : 3 ≤ n)
    {x x' y : EuclideanSpace ℝ (Fin n)}
    (hx' : ‖x'‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1 / 4) (hdist_small : ‖y - x'‖ ≤ 1 / 4)
    (hdist_le : ‖y - x'‖ ≤ 2 * ‖y - x‖) :
    ballGreenKernelExt n x y ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n - 1)) * ballGreenKernelExt n x' y := by
  by_cases hxy' : x' = y
  · subst hxy'
    rw [ballGreenKernelExt_self, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · have hpos' : 0 < ‖y - x'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy'))
    have hpos : 0 < ‖y - x‖ := by linarith
    have hxy : x ≠ y := fun h ↦ by rw [h, sub_self, norm_zero] at hpos; exact hpos.false
    rw [ballGreenKernelExt_of_ne n hxy, ballGreenKernelExt_of_ne n hxy',
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hA_ge : 4 * ‖y - x'‖ ^ 2 ≤ ‖x'‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x', y⟫_ℝ + 1 := by
      have h1 := one_sub_norm_mul_norm_sq_le x' y
      have h2 : ‖x'‖ * ‖y‖ ≤ 1 / 16 := by nlinarith [norm_nonneg x', norm_nonneg y]
      have h3 : (15 / 16 : ℝ) ^ 2 ≤ (1 - ‖x'‖ * ‖y‖) ^ 2 := by nlinarith
      have h4 : 4 * ‖y - x'‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg (y - x')]
      linarith
    have hcorr_le : ballGreenCorrector n x' y ≤ (1 / 2) * newtonianKernel n (y - x') := by
      rw [ballGreenCorrector_def, newtonianKernel_def, ← newtonConst_eq]
      have hpow : (‖x'‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x', y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2) ≤
          (4 * ‖y - x'‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hA_ge (by linarith)
      have h4_eq : (4 * ‖y - x'‖ ^ 2) ^ ((2 - (n : ℝ)) / 2) =
          (2 : ℝ) ^ (2 - (n : ℝ)) * ‖y - x'‖ ^ (2 - (n : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _),
          show ((2 : ℕ) : ℝ) * ((2 - (n : ℝ)) / 2) = 2 - (n : ℝ) by push_cast; ring]
      have h2_le : (2 : ℝ) ^ (2 - (n : ℝ)) ≤ 1 / 2 := by
        calc (2 : ℝ) ^ (2 - (n : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
      calc newtonConst n * (‖x'‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x', y⟫_ℝ + 1) ^ ((2 - (n : ℝ)) / 2)
          ≤ newtonConst n * ((2 : ℝ) ^ (2 - (n : ℝ)) * ‖y - x'‖ ^ (2 - (n : ℝ))) := by
            rw [← h4_eq]; exact mul_le_mul_of_nonneg_left hpow (lsw_newtC_pos hn).le
        _ ≤ newtonConst n * ((1 / 2) * ‖y - x'‖ ^ (2 - (n : ℝ))) := by
            gcongr; exact (lsw_newtC_pos hn).le
        _ = (1 / 2) * (newtonConst n * ‖y - x'‖ ^ (2 - (n : ℝ))) := by ring
    have hker'_ge : (1 / 2) * newtonianKernel n (y - x') ≤ ballGreenKernel n x' y := by
      rw [ballGreenKernel_def]; linarith
    have hker_le : ballGreenKernel n x y ≤ (2 : ℝ) ^ (n - 2) * newtonianKernel n (y - x') := by
      refine (ballGreenKernel_le_newtonianKernel hn x y).trans ?_
      rw [newtonianKernel_def, newtonianKernel_def]
      have hhalf : ‖y - x'‖ / 2 ≤ ‖y - x‖ := by linarith
      have hpow := Real.rpow_le_rpow_of_nonpos (half_pos hpos') hhalf
        (by linarith : 2 - (n : ℝ) ≤ 0)
      have hdiv : (‖y - x'‖ / 2) ^ (2 - (n : ℝ)) =
          (2 : ℝ) ^ (n - 2) * ‖y - x'‖ ^ (2 - (n : ℝ)) := by
        rw [Real.div_rpow hpos'.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num), mul_comm]
        congr 1
        rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]
        congr 1; push_cast; ring
      calc newtonConst n * ‖y - x‖ ^ (2 - (n : ℝ))
          ≤ newtonConst n * (‖y - x'‖ / 2) ^ (2 - (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (lsw_newtC_pos hn).le
        _ = (2 : ℝ) ^ (n - 2) * (newtonConst n * ‖y - x'‖ ^ (2 - (n : ℝ))) := by
            rw [hdiv]; ring
    have h2pow : (2 : ℝ) ^ (n - 1) * (1 / 2 : ℝ) = (2 : ℝ) ^ (n - 2) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      rw [hn1, pow_succ]; ring
    calc ballGreenKernel n x y
        ≤ (2 : ℝ) ^ (n - 2) * newtonianKernel n (y - x') := hker_le
      _ = (2 : ℝ) ^ (n - 1) * ((1 / 2) * newtonianKernel n (y - x')) := by
          rw [← mul_assoc, h2pow]
      _ ≤ (2 : ℝ) ^ (n - 1) * ballGreenKernel n x' y :=
          mul_le_mul_of_nonneg_left hker'_ge (by positivity)

/-- **Evans--Vasilesco continuity principle**: if a finite measure `μ` supported on a compact set
`F ⊆ closedBall 0 (1 / 4)` has a finite Green potential whose restriction to `F` is continuous,
then `greenPot n μ` is continuous on `ball 0 (1 / 2)`. -/
private theorem continuousOn_greenPot_of_continuousOn_support {n : ℕ} (hn : 3 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsCompact F)
    (hF_sub : F ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμF : μ Fᶜ = 0)
    (hfin : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n μ x < ⊤)
    (hcontF : ContinuousOn (greenPot n μ) F) :
    ContinuousOn (greenPot n μ) (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) := by
  have hμ_ball : μ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hF_sub) hμF
  intro x₀ hx₀
  by_cases hx₀F : x₀ ∈ F
  · rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
    refine ⟨(lowerSemicontinuousOn_greenPot hn hμ_ball hfin).mono
      (ball_subset_ball (by norm_num)) x₀ hx₀, ?_⟩
    intro b hb
    set η : ℝ := b - greenPot n μ x₀
    have hη : 0 < η := sub_pos.mpr hb
    set C : ℝ := (2 : ℝ) ^ (n - 1)
    have hC : 0 < C := by positivity
    have hx₀_B1 : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ball_subset_ball (by norm_num) hx₀
    obtain ⟨hatom, hint, _⟩ := greenPot_eq_integral hn hμ_ball hx₀_B1 (hfin x₀ hx₀_B1)
    have hne_ae : ∀ᵐ y ∂μ, y ≠ x₀ := by rw [ae_iff]; simpa [not_not] using hatom
    have hsmall : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧
        ∫ y in ball x₀ (2 * r), ballGreenKernel n x₀ y ∂μ < η / (4 * C) := by
      let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦
        (ball x₀ (1 / ((k : ℝ) + 8))).indicator (ballGreenKernel n x₀) y
      have htend : Tendsto (fun k ↦ ∫ y, g k y ∂μ) atTop (𝓝 (∫ _y, (0 : ℝ) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖ballGreenKernel n x₀ y‖)
          (fun k ↦ hint.aestronglyMeasurable.indicator measurableSet_ball) hint.norm
          (fun k ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self _ _) ?_
        filter_upwards [hne_ae] with y hy
        have hpos : 0 < dist y x₀ := dist_pos.mpr hy
        have hev : ∀ᶠ k : ℕ in atTop, g k y = 0 := by
          obtain ⟨K, hK⟩ := exists_nat_gt (1 / dist y x₀)
          filter_upwards [eventually_ge_atTop K] with k hk
          have hk' : 1 / dist y x₀ < (k : ℝ) + 8 := by
            have : (K : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          have hnot : y ∉ ball x₀ (1 / ((k : ℝ) + 8)) := by
            rw [mem_ball, not_lt, div_le_iff₀ (by positivity)]
            have := (div_lt_iff₀ hpos).mp hk'
            linarith
          exact indicator_of_notMem hnot _
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
      rw [integral_zero] at htend
      obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds (by positivity : 0 < η / (4 * C)))).exists
      refine ⟨1 / (2 * ((k : ℝ) + 8)), by positivity, ?_, ?_⟩
      · have h1 : (16 : ℝ) ≤ 2 * ((k : ℝ) + 8) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact one_div_le_one_div_of_le (by norm_num) h1
      · have h2r : 2 * (1 / (2 * ((k : ℝ) + 8))) = 1 / ((k : ℝ) + 8) := by field_simp
        rw [h2r, ← integral_indicator measurableSet_ball]
        exact hk
    obtain ⟨r, hr_pos, hr_le, hnear_int⟩ := hsmall
    let μ_near : Measure (EuclideanSpace ℝ (Fin n)) := μ.restrict (ball x₀ (2 * r))
    let μ_far : Measure (EuclideanSpace ℝ (Fin n)) := μ.restrict (ball x₀ (2 * r))ᶜ
    have hμ_split : μ_near + μ_far = μ := Measure.restrict_add_restrict_compl measurableSet_ball
    have hfin_near : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n μ_near x < ⊤ :=
      fun x hx ↦ (greenPotExt_mono_measure (hμ_split ▸ Measure.le_add_right le_rfl) x).trans_lt
        (hfin x hx)
    have hfin_far : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n μ_far x < ⊤ :=
      fun x hx ↦ (greenPotExt_mono_measure (hμ_split ▸ Measure.le_add_left le_rfl) x).trans_lt
        (hfin x hx)
    have hgp_add : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        greenPot n μ x = greenPot n μ_near x + greenPot n μ_far x := fun x hx ↦ by
      rw [← hμ_split, greenPot_add_measure (hfin_near x hx).ne (hfin_far x hx).ne]
    have hμ_near_ball : μ_near (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0 := by
      rw [Measure.restrict_apply isClosed_closedBall.measurableSet.compl]
      exact measure_mono_null inter_subset_left hμ_ball
    have hnear_x₀ : greenPot n μ_near x₀ < η / (4 * C) := by
      have heq := (greenPot_eq_integral hn hμ_near_ball hx₀_B1 (hfin_near x₀ hx₀_B1)).2.2
      rw [heq]; exact hnear_int
    let F_far : Set (EuclideanSpace ℝ (Fin n)) := F \ ball x₀ (2 * r)
    have hF_far_closed : IsClosed F_far := hF.isClosed.sdiff isOpen_ball
    have hμ_far_supp : μ_far F_farᶜ = 0 := by
      rw [Measure.restrict_apply hF_far_closed.measurableSet.compl]
      have hsub : F_farᶜ ∩ (ball x₀ (2 * r))ᶜ ⊆ Fᶜ := fun y ⟨hy1, hy2⟩ hyF ↦ hy1 ⟨hyF, hy2⟩
      exact measure_mono_null hsub hμF
    have hfar_harm : HarmonicOnNhd (greenPot n μ_far)
        (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ F_far) :=
      harmonicOnNhd_greenPot_sdiff hn hF_far_closed (sdiff_subset.trans hF_sub) hμ_far_supp
    have hfar_cont : ContinuousAt (greenPot n μ_far) x₀ :=
      hfar_harm.continuousOn.continuousAt
        ((isOpen_ball.sdiff hF_far_closed).mem_nhds
          ⟨hx₀_B1, fun h ↦ h.2 (mem_ball_self (by linarith))⟩)
    have hnear_contF : ContinuousWithinAt (greenPot n μ_near) F x₀ := by
      have heq : EqOn (greenPot n μ_near) (fun x ↦ greenPot n μ x - greenPot n μ_far x) F := by
        intro x hxF
        have hxB1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
          closedBall_subset_ball (by norm_num) (hF_sub hxF)
        linarith [hgp_add x hxB1]
      exact ((hcontF x₀ hx₀F).sub hfar_cont.continuousWithinAt).congr heq (heq hx₀F)
    have hnear_lt2 : greenPot n μ_near x₀ < η / (2 * C) :=
      hnear_x₀.trans (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    obtain ⟨δ_near, hδ_near_pos, hδ_near⟩ := Metric.mem_nhdsWithin_iff.mp
      (hnear_contF.eventually (gt_mem_nhds hnear_lt2))
    obtain ⟨δ_far, hδ_far_pos, hδ_far⟩ := Metric.eventually_nhds_iff.mp
      (hfar_cont.eventually (gt_mem_nhds (by linarith :
        greenPot n μ_far x₀ < greenPot n μ_far x₀ + η / 2)))
    let δ : ℝ := min (min δ_near δ_far) (r / 2)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ_near_pos hδ_far_pos) (half_pos hr_pos)
    refine nhdsWithin_le_nhds
      (Metric.eventually_nhds_iff.mpr ⟨δ / 2, half_pos hδ_pos, fun x hx ↦ ?_⟩)
    have hx_B1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_ball_zero_iff]
      have hx₀_norm : ‖x₀‖ ≤ 1 / 4 := by simpa using hF_sub hx₀F
      have hδ_le : δ ≤ 1 / 32 := (min_le_right _ _).trans (by linarith)
      have hdist : ‖x - x₀‖ < δ / 2 := by simpa [dist_eq_norm] using hx
      have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
      linarith
    obtain ⟨x', hx'F, hx'_min⟩ := hF.exists_isMinOn ⟨x₀, hx₀F⟩
      (continuous_id.dist continuous_const).continuousOn
    have hxx' : dist x' x ≤ dist x₀ x := hx'_min hx₀F
    have hx'x₀ : dist x' x₀ < δ := by
      calc dist x' x₀ ≤ dist x' x + dist x x₀ := dist_triangle _ _ _
        _ ≤ dist x₀ x + dist x x₀ := add_le_add_left hxx' _
        _ = 2 * dist x x₀ := by rw [dist_comm x₀ x]; ring
        _ < δ := by linarith
    have hnear_x' : greenPot n μ_near x' < η / (2 * C) :=
      hδ_near ⟨mem_ball.mpr (hx'x₀.trans_le ((min_le_left _ _).trans (min_le_left _ _))), hx'F⟩
    have hnear_le : greenPot n μ_near x ≤ C * greenPot n μ_near x' := by
      have hlint : greenPotExt n μ_near x ≤ ENNReal.ofReal C * greenPotExt n μ_near x' := by
        rw [greenPotExt_def, greenPotExt_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hsupp : μ_near (F ∩ ball x₀ (2 * r))ᶜ = 0 := by
          rw [Measure.restrict_apply
            (hF.isClosed.measurableSet.inter isOpen_ball.measurableSet).compl]
          have hsub : (F ∩ ball x₀ (2 * r))ᶜ ∩ ball x₀ (2 * r) ⊆ Fᶜ :=
            fun y ⟨hy1, hy2⟩ hyF ↦ hy1 ⟨hyF, hy2⟩
          exact measure_mono_null hsub hμF
        refine lintegral_mono_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr hsupp] with y hy
        rw [compl_compl] at hy
        have hx'_norm : ‖x'‖ ≤ 1 / 4 := by simpa using hF_sub hx'F
        have hy_norm : ‖y‖ ≤ 1 / 4 := by simpa using hF_sub hy.1
        have hdist_small : ‖y - x'‖ ≤ 1 / 4 := by
          rw [← dist_eq_norm]
          have hyr : dist y x₀ < 2 * r := mem_ball.mp hy.2
          have hδr : δ ≤ r / 2 := min_le_right _ _
          have htri : dist y x' ≤ dist y x₀ + dist x' x₀ := by
            rw [dist_comm x' x₀]; exact dist_triangle y x₀ x'
          linarith
        have hdist_le : ‖y - x'‖ ≤ 2 * ‖y - x‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm]
          have hmin_y : dist x' x ≤ dist y x := hx'_min hy.1
          have htri : dist y x' ≤ dist y x + dist x' x := by
            rw [dist_comm x' x]; exact dist_triangle y x x'
          linarith
        exact ballGreenKernelExt_le_two_pow_mul hn hx'_norm hy_norm hdist_small hdist_le
      have hx'_B1 : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        closedBall_subset_ball (by norm_num) (hF_sub hx'F)
      have hne : ENNReal.ofReal C * greenPotExt n μ_near x' ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin_near x' hx'_B1).ne
      exact (ENNReal.toReal_mono hne hlint).trans_eq
        (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le]; rfl)
    have hnear_x : greenPot n μ_near x < η / 2 := by
      calc greenPot n μ_near x ≤ C * greenPot n μ_near x' := hnear_le
        _ < C * (η / (2 * C)) := mul_lt_mul_of_pos_left hnear_x' hC
        _ = η / 2 := by field_simp
    have hfar_x : greenPot n μ_far x < greenPot n μ_far x₀ + η / 2 := by
      have hδ_le_far : δ ≤ δ_far := (min_le_left _ _).trans (min_le_right _ _)
      exact hδ_far (hx.trans_le (by linarith))
    have hgp_x₀ : greenPot n μ x₀ = greenPot n μ_near x₀ + greenPot n μ_far x₀ := hgp_add x₀ hx₀_B1
    have hgp_x : greenPot n μ x = greenPot n μ_near x + greenPot n μ_far x := hgp_add x hx_B1
    linarith [greenPot_nonneg n μ_near x₀]
  · have hharm := harmonicOnNhd_greenPot_sdiff hn hF.isClosed hF_sub hμF
    exact (hharm.continuousOn.continuousAt
      ((isOpen_ball.sdiff hF.isClosed).mem_nhds
        ⟨ball_subset_ball (by norm_num) hx₀, hx₀F⟩)).continuousWithinAt

/-- Continuous compactly supported approximation to the Wiener equilibrium potential via Egorov's
theorem, inner regularity, and the Evans--Vasilesco continuity principle. -/
private theorem exists_continuous_approx_greenPot {n : ℕ} (hn : 3 ≤ n)
    {Omega : Set (EuclideanSpace ℝ (Fin n))} (hOmega : IsOpen Omega)
    (hW : HasWienerConditionAt volume Omega 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ4 : ρ ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n) → ℝ),
      IsCompact F ∧ F ⊆ Omegaᶜ ∩ closedBall 0 ρ ∧
      ContinuousOn p (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) ∧
      HarmonicOnNhd p (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ F) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ p x ∧ p x ≤ 1) ∧
      1 - ε ≤ p 0 ∧
      ∀ {r : ℝ}, 2 * ρ ≤ r → r < 1 →
        ∀ x : EuclideanSpace ℝ (Fin n), r ≤ ‖x‖ → ‖x‖ < 1 →
          p x ≤ equilibriumDecayConst n * (ρ / r) ^ (n - 2) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := Omegaᶜ ∩ closedBall 0 ρ
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).of_isClosed_subset
      (hOmega.isClosed_compl.inter isClosed_closedBall) inter_subset_right
  have hK_sub4 : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) :=
    inter_subset_right.trans (closedBall_subset_closedBall hρ4)
  obtain ⟨ν, hν_reg, hν_fin, hνK, hle_ext, hle_real, h0_eq, hdecay⟩ :=
    PaperLib.Analysis.EllipticBoundaryContinuity.exists_wiener_equilibriumMeasure
      hn hOmega hW hρ hρ4
  have hν_ball : ν (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hK_sub4) hνK
  have hfin_ν : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n ν x < ⊤ :=
    fun x hx ↦ (hle_ext x hx).trans_lt ENNReal.one_lt_top
  obtain ⟨_, hint0, _⟩ := greenPot_eq_integral hn hν_ball (mem_ball_self one_pos)
    (hfin_ν 0 (mem_ball_self one_pos))
  have htail_M : ∃ M : ℕ,
      ∫ y in {y | (M : ℝ) < ballGreenKernel n 0 y}, ballGreenKernel n 0 y ∂ν < ε / 2 := by
    let hM : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun M y ↦
      ({y | (M : ℝ) < ballGreenKernel n 0 y}).indicator (ballGreenKernel n 0) y
    have hmeas_set : ∀ M : ℕ, MeasurableSet {y | (M : ℝ) < ballGreenKernel n 0 y} := fun M ↦
      measurableSet_lt measurable_const
        ((measurable_ballGreenKernel n).comp (measurable_const.prodMk measurable_id))
    have htend : Tendsto (fun M ↦ ∫ y, hM M y ∂ν) atTop (𝓝 (∫ _y, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖ballGreenKernel n 0 y‖)
        (fun M ↦ hint0.aestronglyMeasurable.indicator (hmeas_set M)) hint0.norm
        (fun M ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self _ _)
        (Eventually.of_forall fun y ↦ ?_)
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (ballGreenKernel n 0 y)
      have hev : ∀ᶠ M : ℕ in atTop, hM M y = 0 := by
        filter_upwards [eventually_ge_atTop M₀] with M hMge
        have hMge' : (M₀ : ℝ) ≤ M := by exact_mod_cast hMge
        exact indicator_of_notMem (not_lt.mpr (hM₀.le.trans hMge')) _
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    rw [integral_zero] at htend
    obtain ⟨M, hM_lt⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists
    refine ⟨M, ?_⟩
    rw [← integral_indicator (hmeas_set M)]
    exact hM_lt
  obtain ⟨M, hM_tail⟩ := htail_M
  let δ : ℝ≥0∞ := ENNReal.ofReal (ε / (4 * ((M : ℝ) + 1)))
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
  let g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    ∫ y, smoothBallGreen n (1 / ((k : ℝ) + 1)) x y ∂ν
  have hg_cont : ∀ k : ℕ, ContinuousOn (g k) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun k ↦
    continuousOn_integral_smoothBallGreen hn hν_ball (by positivity)
  have hg_meas : ∀ k : ℕ, AEStronglyMeasurable (g k) ν := fun k ↦ by
    have hν_B1 : ν.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ν := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      have hnull : ν (ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ = 0 :=
        measure_mono_null (compl_subset_compl.mpr (closedBall_subset_ball (by norm_num))) hν_ball
      have hmem := compl_mem_ae_iff.mpr hnull
      rwa [compl_compl] at hmem
    rw [← hν_B1]
    exact (hg_cont k).aestronglyMeasurable isOpen_ball.measurableSet
  have hg_ae : ∀ᵐ x ∂ν, Tendsto (fun k ↦ g k x) atTop (𝓝 (greenPot n ν x)) := by
    filter_upwards [compl_mem_ae_iff.mpr hνK] with x hx
    have hxB1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      closedBall_subset_ball (by norm_num) (hK_sub4 (not_not.mp hx))
    exact tendsto_integral_smoothBallGreen hn hν_ball hxB1 (hfin_ν x hxB1)
  obtain ⟨t, ht_meas, hνt_le, hunif⟩ := tendstoUniformlyOn_of_ae_tendsto' hg_meas hg_ae hδ_pos
  have hKt_meas : MeasurableSet (K \ t) := hK_cpt.measurableSet.diff ht_meas
  obtain ⟨F, hF_sub_Kt, hF_cpt, hν_sdiff⟩ :=
    hKt_meas.exists_isCompact_sdiff_lt (measure_ne_top ν _) hδ_pos.ne'
  have hF_sub_K : F ⊆ K := hF_sub_Kt.trans sdiff_subset
  have hF_sub4 : F ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := hF_sub_K.trans hK_sub4
  have hcont_F : ContinuousOn (greenPot n ν) F := by
    have hunif_F : TendstoUniformlyOn g (greenPot n ν) atTop F :=
      hunif.mono (fun x hx ↦ (hF_sub_Kt hx).2)
    refine hunif_F.continuousOn ((Eventually.of_forall fun k ↦ (hg_cont k).mono ?_).frequently)
    exact hF_sub4.trans (closedBall_subset_ball (by norm_num))
  let νF : Measure (EuclideanSpace ℝ (Fin n)) := ν.restrict F
  let νR : Measure (EuclideanSpace ℝ (Fin n)) := ν.restrict Fᶜ
  have hν_split : νF + νR = ν := Measure.restrict_add_restrict_compl hF_cpt.measurableSet
  have hfin_νF : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n νF x < ⊤ :=
    fun x hx ↦ (greenPotExt_mono_measure (hν_split ▸ Measure.le_add_right le_rfl) x).trans_lt
      (hfin_ν x hx)
  have hfin_νR : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, greenPotExt n νR x < ⊤ :=
    fun x hx ↦ (greenPotExt_mono_measure (hν_split ▸ Measure.le_add_left le_rfl) x).trans_lt
      (hfin_ν x hx)
  have hgp_split : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      greenPot n ν x = greenPot n νF x + greenPot n νR x := fun x hx ↦ by
    rw [← hν_split, greenPot_add_measure (hfin_νF x hx).ne (hfin_νR x hx).ne]
  have hνF_ball : νF (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0 := by
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet.compl]
    exact measure_mono_null inter_subset_left hν_ball
  have hνR_ball : νR (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))ᶜ = 0 := by
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet.compl]
    exact measure_mono_null inter_subset_left hν_ball
  have hνF_contF : ContinuousOn (greenPot n νF) F := by
    have hlsc_F : LowerSemicontinuousOn (greenPot n νF) F :=
      (lowerSemicontinuousOn_greenPot hn hνF_ball hfin_νF).mono
        (hF_sub4.trans (closedBall_subset_ball (by norm_num)))
    have hlsc_R : LowerSemicontinuousOn (greenPot n νR) F :=
      (lowerSemicontinuousOn_greenPot hn hνR_ball hfin_νR).mono
        (hF_sub4.trans (closedBall_subset_ball (by norm_num)))
    intro x hxF
    rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
    refine ⟨hlsc_F x hxF, fun b hb ↦ ?_⟩
    set γ : ℝ := b - greenPot n νF x
    have hγ : 0 < γ := sub_pos.mpr hb
    have hxB1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      closedBall_subset_ball (by norm_num) (hF_sub4 hxF)
    have h1 : ∀ᶠ z in 𝓝[F] x, greenPot n ν z < greenPot n ν x + γ / 2 :=
      (hcont_F x hxF).eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ z in 𝓝[F] x, greenPot n νR x - γ / 2 < greenPot n νR z :=
      hlsc_R x hxF (greenPot n νR x - γ / 2) (by linarith)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with z hz1 hz2 hzF
    have hzB1 : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      closedBall_subset_ball (by norm_num) (hF_sub4 hzF)
    linarith [hgp_split x hxB1, hgp_split z hzB1]
  have hνF_supp : νF Fᶜ = 0 := by
    rw [Measure.restrict_apply hF_cpt.measurableSet.compl, compl_inter_self, measure_empty]
  have hνF_cont : ContinuousOn (greenPot n νF) (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) :=
    continuousOn_greenPot_of_continuousOn_support hn hF_cpt hF_sub4 hνF_supp hfin_νF hνF_contF
  have hνR_0_le : greenPot n νR 0 ≤ ε := by
    have hνKF : ν (K \ F) ≤ 2 * δ := by
      have hsub : K \ F ⊆ ((K \ t) \ F) ∪ t := fun y ⟨hyK, hyF⟩ ↦ by
        by_cases hyt : y ∈ t
        · exact Or.inr hyt
        · exact Or.inl ⟨⟨hyK, hyt⟩, hyF⟩
      calc ν (K \ F) ≤ ν (((K \ t) \ F) ∪ t) := measure_mono hsub
        _ ≤ ν ((K \ t) \ F) + ν t := measure_union_le _ _
        _ ≤ δ + δ := add_le_add hν_sdiff.le hνt_le
        _ = 2 * δ := (two_mul δ).symm
    have hνR_0_eq := (greenPot_eq_integral hn hνR_ball (mem_ball_self one_pos)
      (hfin_νR 0 (mem_ball_self one_pos))).2.2
    rw [hνR_0_eq]
    let S_big : Set (EuclideanSpace ℝ (Fin n)) := {y | (M : ℝ) < ballGreenKernel n 0 y}
    have hS_meas : MeasurableSet S_big :=
      measurableSet_lt measurable_const
        ((measurable_ballGreenKernel n).comp (measurable_const.prodMk measurable_id))
    have hint_νR : Integrable (ballGreenKernel n 0) νR :=
      (greenPot_eq_integral hn hνR_ball (mem_ball_self one_pos)
        (hfin_νR 0 (mem_ball_self one_pos))).2.1
    have hnn_ae : ∀ᵐ y ∂ν, 0 ≤ ballGreenKernel n 0 y := by
      have h0_atom := (greenPot_eq_integral hn hν_ball (mem_ball_self one_pos)
        (hfin_ν 0 (mem_ball_self one_pos))).1
      have hne0 : ∀ᵐ y ∂ν, (0 : EuclideanSpace ℝ (Fin n)) ≠ y := by
        rw [ae_iff]; simpa [not_not, eq_comm] using h0_atom
      filter_upwards [compl_mem_ae_iff.mpr hν_ball, hne0] with y hy h0y
      have hy1 : ‖y‖ < 1 := lt_of_le_of_lt (by simpa using hy : ‖y‖ ≤ 1 / 4) (by norm_num)
      exact ballGreenKernel_nonneg hn (by simp) hy1 h0y
    have hpart1 : ∫ y in S_big, ballGreenKernel n 0 y ∂νR ≤ ε / 2 := by
      have hle : ∫ y in S_big, ballGreenKernel n 0 y ∂νR ≤
          ∫ y in S_big, ballGreenKernel n 0 y ∂ν := by
        rw [Measure.restrict_restrict hS_meas]
        exact setIntegral_mono_set hint0.integrableOn
          (ae_restrict_of_ae hnn_ae) (Eventually.of_forall inter_subset_left)
      exact hle.trans hM_tail.le
    have hpart2 : ∫ y in S_bigᶜ, ballGreenKernel n 0 y ∂νR ≤ ε / 2 := by
      have hνR_le : νR S_bigᶜ ≤ ν (K \ F) := by
        rw [Measure.restrict_apply hS_meas.compl]
        have hsub : S_bigᶜ ∩ Fᶜ ⊆ (K \ F) ∪ Kᶜ := fun y ⟨_, hyF⟩ ↦ by
          by_cases hyK : y ∈ K
          · exact Or.inl ⟨hyK, hyF⟩
          · exact Or.inr hyK
        exact (measure_mono hsub).trans
          ((measure_union_le _ _).trans (by rw [show ν Kᶜ = 0 from hνK, add_zero]))
      have hle_const : ∫ y in S_bigᶜ, ballGreenKernel n 0 y ∂νR ≤
          ∫ _y in S_bigᶜ, (M : ℝ) ∂νR := by
        refine setIntegral_mono_on hint_νR.integrableOn (integrableOn_const (measure_ne_top _ _))
          hS_meas.compl fun y hy ↦ ?_
        exact not_lt.mp hy
      have hreal_le : νR.real S_bigᶜ ≤ ε / (2 * ((M : ℝ) + 1)) := by
        have h2δ : 2 * δ = ENNReal.ofReal (ε / (2 * ((M : ℝ) + 1))) := by
          dsimp only [δ]
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; field_simp; ring
        have hle_enn : νR S_bigᶜ ≤ ENNReal.ofReal (ε / (2 * ((M : ℝ) + 1))) :=
          h2δ ▸ hνR_le.trans hνKF
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      calc ∫ y in S_bigᶜ, ballGreenKernel n 0 y ∂νR
          ≤ ∫ _y in S_bigᶜ, (M : ℝ) ∂νR := hle_const
        _ = νR.real S_bigᶜ * (M : ℝ) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ (ε / (2 * ((M : ℝ) + 1))) * (M : ℝ) :=
            mul_le_mul_of_nonneg_right hreal_le (Nat.cast_nonneg M)
        _ ≤ ε / 2 := by
            have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [hε]
    have hadd_int : ∫ y, ballGreenKernel n 0 y ∂νR =
        (∫ y in S_big, ballGreenKernel n 0 y ∂νR) + ∫ y in S_bigᶜ, ballGreenKernel n 0 y ∂νR :=
      (integral_add_compl hS_meas hint_νR).symm
    linarith
  refine ⟨F, greenPot n νF, hF_cpt, hF_sub_K, hνF_cont,
    harmonicOnNhd_greenPot_sdiff hn hF_cpt.isClosed hF_sub4 hνF_supp,
    fun x hx ↦ ⟨greenPot_nonneg n νF x,
      (greenPot_mono_measure (hν_split ▸ Measure.le_add_right le_rfl) (hfin_ν x hx)).trans
        (hle_real x hx)⟩,
    by linarith [hgp_split 0 (mem_ball_self one_pos), h0_eq],
    fun h2ρ hr1 x hxr hx1 ↦
      (greenPot_mono_measure (hν_split ▸ Measure.le_add_right le_rfl)
        (hfin_ν x (mem_ball_zero_iff.mpr hx1))).trans (hdecay h2ρ hr1 x hxr hx1)⟩

end EvansVasilesco

/-! ### 2. Locally-Finite-Infimum Barrier Construction on Small Domains -/

section LocalBarrier

private def finMin {α : Type*} (g : ℕ → α → ℝ) : ℕ → α → ℝ
  | 0, x => g 0 x
  | k + 1, x => min (finMin g k x) (g (k + 1) x)

private def finMax {α : Type*} (g : ℕ → α → ℝ) : ℕ → α → ℝ
  | 0, x => g 0 x
  | k + 1, x => max (finMax g k x) (g (k + 1) x)

private lemma finMin_le {α : Type*} (g : ℕ → α → ℝ) (x : α) :
    ∀ {N m : ℕ}, m ≤ N → finMin g N x ≤ g m x
  | 0, _, hm => by rw [Nat.le_zero.mp hm]; exact le_rfl
  | k + 1, m, hm => by
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact (min_le_left _ _).trans (finMin_le g x (Nat.lt_succ_iff.mp hlt))
      · exact min_le_right _ _

private lemma le_finMin {α : Type*} (g : ℕ → α → ℝ) (x : α) (c : ℝ) :
    ∀ {N : ℕ}, (∀ m ≤ N, c ≤ g m x) → c ≤ finMin g N x
  | 0, h => h 0 le_rfl
  | k + 1, h =>
      le_min (le_finMin g x c fun m hm ↦ h m (hm.trans (Nat.le_succ k))) (h (k + 1) le_rfl)

private lemma lt_finMin {α : Type*} (g : ℕ → α → ℝ) (x : α) (c : ℝ) :
    ∀ {N : ℕ}, (∀ m ≤ N, c < g m x) → c < finMin g N x
  | 0, h => h 0 le_rfl
  | k + 1, h =>
      lt_min (lt_finMin g x c fun m hm ↦ h m (hm.trans (Nat.le_succ k))) (h (k + 1) le_rfl)

private lemma neg_finMin_eq_finMax_neg {α : Type*} (g : ℕ → α → ℝ) (x : α) :
    ∀ N : ℕ, -(finMin g N x) = finMax (fun m y ↦ -(g m y)) N x
  | 0 => rfl
  | k + 1 => by
      change -min (finMin g k x) (g (k + 1) x) =
        max (finMax (fun m y ↦ -(g m y)) k x) (-(g (k + 1) x))
      rw [← neg_finMin_eq_finMax_neg g x k]
      rcases le_total (finMin g k x) (g (k + 1) x) with h | h
      · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
      · rw [min_eq_right h, max_eq_right (neg_le_neg h)]

private lemma continuousOn_finMin {E : Type*} [TopologicalSpace E]
    (g : ℕ → E → ℝ) {s : Set E} (hg : ∀ m, ContinuousOn (g m) s) :
    ∀ N : ℕ, ContinuousOn (finMin g N) s
  | 0 => hg 0
  | k + 1 => (continuousOn_finMin g hg k).inf (hg (k + 1))

private lemma subharmonicOn_finMax {n : ℕ}
    (g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hg : ∀ m, SubharmonicOn (g m) U) :
    ∀ N : ℕ, SubharmonicOn (finMax g N) U
  | 0 => hg 0
  | k + 1 => (subharmonicOn_finMax g hU hg k).sup (hg (k + 1)) hU

private lemma iInf_eq_finMin_of_ge_zero {α : Type*} (g : ℕ → α → ℝ) (x : α) (N : ℕ)
    (hge : ∀ m, N < m → g 0 x ≤ g m x) :
    (⨅ m : ℕ, g m x) = finMin g N x := by
  have hbdd : BddBelow (range fun m : ℕ ↦ g m x) := by
    refine ⟨finMin g N x, ?_⟩
    rintro _ ⟨m, rfl⟩
    by_cases hm : m ≤ N
    · exact finMin_le g x hm
    · exact (finMin_le g x (Nat.zero_le N)).trans (hge m (Nat.lt_of_not_ge hm))
  refine le_antisymm ?_ ?_
  · exact le_finMin g x _ fun m _ ↦ ciInf_le hbdd m
  · refine le_ciInf fun m ↦ ?_
    by_cases hm : m ≤ N
    · exact finMin_le g x hm
    · exact (finMin_le g x (Nat.zero_le N)).trans (hge m (Nat.lt_of_not_ge hm))

/-- **Barrier construction on a small domain in $\mathbb{R}^n$ ($n \ge 3$)**: if $\Omega \subseteq
B_{1/4}$ is open with $0 \notin \Omega$ and satisfies Wiener's capacity condition at $0$, then
$0$ admits a classical Laplacian Perron barrier for $\Omega$. -/
private theorem exists_isBarrier_of_hasWienerConditionAt_small {n : ℕ} (hn : 3 ≤ n)
    {Omega : Set (EuclideanSpace ℝ (Fin n))} (hOmega : IsOpen Omega)
    (hOmega_sub : Omega ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4))
    (h0_not : (0 : EuclideanSpace ℝ (Fin n)) ∉ Omega)
    (hW : HasWienerConditionAt volume Omega 0) :
    ∃ W : EuclideanSpace ℝ (Fin n) → ℝ, TauCeti.IsBarrier Omega 0 W := by
  let r : ℕ → ℝ := fun m ↦ (4 : ℝ)⁻¹ ^ (m + 1)
  have hr_pos : ∀ m, 0 < r m := fun m ↦ by positivity
  have hr_le4 : ∀ m, r m ≤ 1 / 4 := fun m ↦ by
    have h1 : (4 : ℝ)⁻¹ ^ (m + 1) ≤ (4 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos m)
    simpa [r] using h1
  have hr_anti : Antitone r := fun a b hab ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hab 1)
  let C_dec : ℝ := max (equilibriumDecayConst n) 1
  have hC_dec_pos : 0 < C_dec := lt_of_lt_of_le one_pos (le_max_right _ _)
  let t : ℕ → ℝ := fun m ↦ min (1 / 2) (r m / C_dec)
  have ht_pos : ∀ m, 0 < t m := fun m ↦ lt_min (by norm_num) (div_pos (hr_pos m) hC_dec_pos)
  let ρ : ℕ → ℝ := fun m ↦ t m * r m
  have hρ_pos : ∀ m, 0 < ρ m := fun m ↦ mul_pos (ht_pos m) (hr_pos m)
  have h2ρ_le : ∀ m, 2 * ρ m ≤ r m := fun m ↦ by
    have ht_le : t m ≤ 1 / 2 := min_le_left _ _
    have := hr_pos m
    dsimp only [ρ]; nlinarith
  have hρ_le4 : ∀ m, ρ m ≤ 1 / 4 := fun m ↦ by linarith [h2ρ_le m, hr_le4 m, hρ_pos m]
  have hstep : ∀ m : ℕ,
      ∃ (F : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n) → ℝ),
        IsCompact F ∧ F ⊆ Omegaᶜ ∩ closedBall 0 (ρ m) ∧
        ContinuousOn p (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) ∧
        HarmonicOnNhd p (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ F) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ p x ∧ p x ≤ 1) ∧
        1 - (4 : ℝ)⁻¹ ^ (m + 2) ≤ p 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin n), r m ≤ ‖x‖ → ‖x‖ < 1 → p x ≤ r m := by
    intro m
    obtain ⟨F, p, hF, hFK, hp_cont, hp_harm, hp_rng, hp0, hp_dec⟩ :=
      exists_continuous_approx_greenPot hn hOmega hW (hρ_pos m) (hρ_le4 m)
        (ε := (4 : ℝ)⁻¹ ^ (m + 2)) (by positivity)
    refine ⟨F, p, hF, hFK, hp_cont, hp_harm, hp_rng, hp0, fun x hxr hx1 ↦ ?_⟩
    have h1 := hp_dec (h2ρ_le m) ((hr_le4 m).trans_lt (by norm_num)) x hxr hx1
    have hdiv : ρ m / r m = t m := mul_div_cancel_right₀ (t m) (hr_pos m).ne'
    rw [hdiv] at h1
    have ht_pow : (t m) ^ (n - 2) ≤ t m := by
      have := pow_le_pow_of_le_one (ht_pos m).le ((min_le_left _ _).trans (by norm_num))
        (by omega : 1 ≤ n - 2)
      simpa using this
    have hdec_nn : 0 ≤ equilibriumDecayConst n := by
      have : 0 ≤ p x := (hp_rng x (mem_ball_zero_iff.mpr hx1)).1
      have ht_p : 0 < (t m) ^ (n - 2) := pow_pos (ht_pos m) _
      nlinarith
    calc p x ≤ equilibriumDecayConst n * (t m) ^ (n - 2) := h1
      _ ≤ equilibriumDecayConst n * t m := mul_le_mul_of_nonneg_left ht_pow hdec_nn
      _ ≤ C_dec * t m := mul_le_mul_of_nonneg_right (le_max_left _ _) (ht_pos m).le
      _ ≤ C_dec * (r m / C_dec) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_dec_pos.le
      _ = r m := mul_div_cancel₀ _ hC_dec_pos.ne'
  choose F p hF_cpt hFK hp_cont hp_harm hp_rng hp0 hp_out using hstep
  let term : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦
    (2 : ℝ) ^ (m + 1) * (1 - p m x + r m)
  let W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⨅ m : ℕ, term m x
  have hterm_pos : ∀ m, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), 0 < term m x := by
    intro m x hx
    have hp1 : p m x ≤ 1 := (hp_rng m x (ball_subset_ball (by norm_num) hx)).2
    have hrm : 0 < r m := hr_pos m
    dsimp only [term]
    exact mul_pos (by positivity) (by linarith)
  have hterm_0_le : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), term 0 x ≤ 5 / 2 := by
    intro x hx
    have hp0_nn : 0 ≤ p 0 x := (hp_rng 0 x (ball_subset_ball (by norm_num) hx)).1
    dsimp only [term, r]
    norm_num; linarith
  have hterm_at_zero : ∀ m : ℕ, term m 0 ≤ (2 : ℝ)⁻¹ ^ m := by
    intro m
    have h1 : 1 - p m 0 ≤ r m := by
      have h4 : (4 : ℝ)⁻¹ ^ (m + 2) ≤ (4 : ℝ)⁻¹ ^ (m + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
      dsimp only [r]; linarith [hp0 m]
    calc term m 0 = (2 : ℝ) ^ (m + 1) * (1 - p m 0 + r m) := rfl
      _ ≤ (2 : ℝ) ^ (m + 1) * (2 * r m) := by gcongr; linarith
      _ = (2 : ℝ)⁻¹ ^ m := by
          dsimp only [r]
          rw [show (2 : ℝ) ^ (m + 1) * (2 * (4 : ℝ)⁻¹ ^ (m + 1)) =
              2 * ((2 : ℝ) * (4 : ℝ)⁻¹) ^ (m + 1) by rw [mul_pow]; ring,
            show (2 : ℝ) * (4 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num, pow_succ']
          ring
  have hterm_cont : ∀ m, ContinuousOn (term m) (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) :=
    fun m ↦ continuousOn_const.mul ((continuousOn_const.sub (hp_cont m)).add continuousOn_const)
  have hterm_neg_harm : ∀ m, HarmonicOnNhd (fun x ↦ -(term m x)) Omega := by
    intro m
    have hOm_sub : Omega ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ F m := fun x hx ↦
      ⟨hOmega_sub.trans (ball_subset_ball (by norm_num)) hx, fun hxF ↦ (hFK m hxF).1 hx⟩
    have heq : (fun x ↦ -(term m x)) = fun x ↦
        ((2 : ℝ) ^ (m + 1)) • p m x - ((2 : ℝ) ^ (m + 1) * (1 + r m)) := by
      funext x; dsimp only [term]; rw [smul_eq_mul]; ring
    rw [heq]
    exact ((hp_harm m).mono hOm_sub).const_smul.sub (harmonicOnNhd_const _)
  have hW_eq_finMin : ∀ k : ℕ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
      r k < ‖x‖ → W x = finMin term (max k 2) x := by
    intro k x hx hxk
    refine iInf_eq_finMin_of_ge_zero term x (max k 2) fun m hm ↦ ?_
    have hmk : k ≤ m := (le_max_left k 2).trans hm.le
    have hm2 : 2 ≤ m := (le_max_right k 2).trans hm.le
    have hrm_le : r m ≤ ‖x‖ := (hr_anti hmk).trans hxk.le
    have hx1 : ‖x‖ < 1 := by
      have : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx
      linarith
    have hpm : p m x ≤ r m := hp_out m x hrm_le hx1
    have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      have h3 : (3 : ℕ) ≤ m + 1 := by omega
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) h3
    have hterm_ge : 8 ≤ term m x := by
      dsimp only [term]
      have : 1 ≤ 1 - p m x + r m := by linarith
      nlinarith
    linarith [hterm_0_le x hx]
  have hW0 : W 0 = 0 := by
    have hnn : 0 ≤ W 0 := le_ciInf fun m ↦ (hterm_pos m 0 (mem_ball_self (by norm_num))).le
    have hle : W 0 ≤ 0 := by
      refine ge_of_tendsto
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1))
        (Eventually.of_forall fun m ↦ ?_)
      have hbdd : BddBelow (range fun j : ℕ ↦ term j 0) :=
        ⟨0, by rintro _ ⟨j, rfl⟩; exact (hterm_pos j 0 (mem_ball_self (by norm_num))).le⟩
      exact (ciInf_le hbdd m).trans (hterm_at_zero m)
    exact le_antisymm hle hnn
  have hcl_sub : closure Omega ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
    (closure_minimal (hOmega_sub.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (by norm_num))
  refine ⟨W, ?_, ?_, hW0, ?_⟩
  · refine subharmonicOn_of_locally_subharmonicOn fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h ↦ h0_not (h ▸ hx)
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hnorm_pos (by norm_num : (4 : ℝ)⁻¹ < 1)
    let V : Set (EuclideanSpace ℝ (Fin n)) :=
      ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ closedBall 0 (r k)
    have hV_open : IsOpen V := isOpen_ball.sdiff isClosed_closedBall
    have hxV : x ∈ V := by
      refine ⟨hOmega_sub.trans (ball_subset_ball (by norm_num)) hx, ?_⟩
      rw [mem_closedBall_zero_iff, not_le]
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt hk
    refine ⟨V, hV_open, hxV, ?_⟩
    have hsub_fin : SubharmonicOn (finMax (fun m y ↦ -(term m y)) (max k 2)) (Omega ∩ V) :=
      subharmonicOn_finMax (fun m y ↦ -(term m y)) (hOmega.inter hV_open)
        (fun m ↦ ((hterm_neg_harm m).mono inter_subset_left).subharmonicOn) (max k 2)
    refine hsub_fin.congr (hOmega.inter hV_open) fun z hz ↦ ?_
    have hzr : r k < ‖z‖ := by
      have := hz.2.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this
    change -(W z) = finMax (fun m y ↦ -(term m y)) (max k 2) z
    rw [hW_eq_finMin k z hz.2.1 hzr, neg_finMin_eq_finMax_neg]
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      refine ContinuousAt.continuousWithinAt ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
      have hm_cont : ContinuousAt (term m) 0 :=
        (hterm_cont m).continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
      obtain ⟨δ₁, hδ₁, hδ₁_near⟩ := Metric.continuousAt_iff.mp hm_cont (ε / 2) (half_pos hε)
      refine ⟨min δ₁ (1 / 2), lt_min hδ₁ (by norm_num), fun z hz ↦ ?_⟩
      have hz_B : z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) :=
        mem_ball.mpr (hz.trans_le (min_le_right _ _))
      have hW_nn : 0 ≤ W z := le_ciInf fun j ↦ (hterm_pos j z hz_B).le
      have hbdd : BddBelow (range fun j : ℕ ↦ term j z) :=
        ⟨0, by rintro _ ⟨j, rfl⟩; exact (hterm_pos j z hz_B).le⟩
      have hW_le : W z ≤ term m z := ciInf_le hbdd m
      have hnear := hδ₁_near (hz.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at hnear
      have htm_lt : term m z < ε := by linarith [(abs_lt.mp hnear).2, hterm_at_zero m]
      rw [hW0, Real.dist_eq, sub_zero, abs_of_nonneg hW_nn]
      exact hW_le.trans_lt htm_lt
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hnorm_pos (by norm_num : (4 : ℝ)⁻¹ < 1)
      let V : Set (EuclideanSpace ℝ (Fin n)) :=
        ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) \ closedBall 0 (r k)
      have hxV : x ∈ V := by
        refine ⟨hcl_sub hx, ?_⟩
        rw [mem_closedBall_zero_iff, not_le]
        exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt hk
      have hfin_cont : ContinuousAt (finMin term (max k 2)) x :=
        (continuousOn_finMin term hterm_cont (max k 2)).continuousAt
          (isOpen_ball.mem_nhds (hcl_sub hx))
      have hev : W =ᶠ[𝓝 x] finMin term (max k 2) := by
        filter_upwards [(isOpen_ball.sdiff isClosed_closedBall).mem_nhds hxV] with z hz
        have hzr : r k < ‖z‖ := by
          have := hz.2; rw [mem_closedBall_zero_iff, not_le] at this; exact this
        exact hW_eq_finMin k z hz.1 hzr
      exact (hfin_cont.congr hev.symm).continuousWithinAt
  · intro x hx hx0
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hnorm_pos (by norm_num : (4 : ℝ)⁻¹ < 1)
    have hxr : r k < ‖x‖ :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)).trans_lt hk
    rw [hW_eq_finMin k x (hcl_sub hx) hxr]
    exact lt_finMin term x 0 fun m _ ↦ hterm_pos m x (hcl_sub hx)

end LocalBarrier

/-! ### 3. Haar Scaling, Affine Isometry Transport, and Main Theorem -/

section TransportAndMain

private theorem dirichletCapacity_smul_measure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    (mu : Measure E) {c : ℝ≥0} (hc : c ≠ 0) (K : Set E) (U : Opens E) :
    dirichletCapacity (c • mu) K U = (c : ℝ≥0∞) * dirichletCapacity mu K U := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hmul_energy : ∀ φ : 𝓓(U, ℝ),
      ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂(c • mu) =
        (c : ℝ≥0∞) * ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu := fun φ ↦ by
    rw [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  refine le_antisymm ?_ ?_
  · have hle : (c : ℝ≥0∞)⁻¹ * dirichletCapacity (c • mu) K U ≤ dirichletCapacity mu K U := by
      rw [dirichletCapacity_def]
      refine le_sInf ?_
      rintro _ ⟨φ, hφK, rfl⟩
      calc (c : ℝ≥0∞)⁻¹ * dirichletCapacity (c • mu) K U
          ≤ (c : ℝ≥0∞)⁻¹ * ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂(c • mu) := by
              gcongr; exact dirichletCapacity_le_of_testFunction φ hφK
        _ = (c : ℝ≥0∞)⁻¹ * ((c : ℝ≥0∞) * ∫⁻ x in (U : Set E),
              ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu) := by rw [hmul_energy φ]
        _ = ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]
    calc dirichletCapacity (c • mu) K U
        = (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * dirichletCapacity (c • mu) K U) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
      _ ≤ (c : ℝ≥0∞) * dirichletCapacity mu K U := by gcongr
  · rw [dirichletCapacity_def]
    refine le_sInf ?_
    rintro _ ⟨φ, hφK, rfl⟩
    rw [hmul_energy φ]
    gcongr
    exact dirichletCapacity_le_of_testFunction φ hφK

private theorem hasWienerConditionAt_iff_volume
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (mu : Measure E) [mu.IsAddHaarMeasure] (Ω : Set E) (x₀ : E) :
    HasWienerConditionAt mu Ω x₀ ↔ HasWienerConditionAt volume Ω x₀ := by
  have hmu := Measure.isAddLeftInvariant_eq_smul mu (volume : Measure E)
  set c : ℝ≥0 := Measure.addHaarScalarFactor mu (volume : Measure E)
  have hc : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure mu volume).ne'
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  have hctop : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  rw [hasWienerConditionAt_def, hasWienerConditionAt_def, wienerSeries_def, wienerSeries_def, hmu]
  have hterm : ∀ k : ℕ,
      dirichletCapacity (c • (volume : Measure E)) (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
        dirichletCapacity (c • (volume : Measure E)) (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ =
      dirichletCapacity (volume : Measure E) (Ωᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
        dirichletCapacity (volume : Measure E) (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ := fun k ↦ by
    rw [dirichletCapacity_smul_measure volume hc, dirichletCapacity_smul_measure volume hc,
      ENNReal.mul_div_mul_left _ _ hc0 hctop]
  simp_rw [hterm]

private lemma measurePreserving_symm_of_linearIsometryEquiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasureSpace F] [BorelSpace F]
    (L : E ≃ₗᵢ[ℝ] F) (hL : MeasurePreserving L volume volume) :
    MeasurePreserving L.symm volume volume := by
  refine ⟨L.symm.continuous.measurable, ?_⟩
  have hmap : Measure.map L.symm (Measure.map L volume) = volume := by
    rw [Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
    have hid : (L.symm : F → E) ∘ (L : E → F) = id := funext L.symm_apply_apply
    rw [hid, Measure.map_id]
  rwa [hL.map_eq] at hmap

private theorem dirichletCapacity_le_affineIsometry
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddRightInvariant]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F]
    (L : E ≃ₗᵢ[ℝ] F) (a : E) (hL_mp : MeasurePreserving L volume volume)
    (K : Set E) (U : Opens E) (V : Opens F)
    (hV : (V : Set F) = (fun x ↦ L (x - a)) '' (U : Set E)) :
    dirichletCapacity volume ((fun x ↦ L (x - a)) '' K) V ≤ dirichletCapacity volume K U := by
  let f : E → F := fun x ↦ L (x - a)
  let g : F → E := fun y ↦ L.symm y + a
  have hfg : ∀ y, f (g y) = y := fun y ↦ by simp [f, g]
  have hgf : ∀ x, g (f x) = x := fun x ↦ by simp [f, g]
  have hf_iso : Isometry f :=
    Isometry.of_dist_eq fun x₁ x₂ ↦ by simp [f, dist_eq_norm, ← map_sub]
  have hg_iso : Isometry g :=
    Isometry.of_dist_eq fun y₁ y₂ ↦ by simp [g, dist_eq_norm, ← map_sub]
  have hV_pre : (V : Set F) = g ⁻¹' (U : Set E) := by
    rw [hV]; ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa [f, g] using hx,
      fun hy ↦ ⟨g y, hy, hfg y⟩⟩
  have hg_mp : MeasurePreserving g volume volume :=
    (measurePreserving_add_right volume a).comp
      (measurePreserving_symm_of_linearIsometryEquiv L hL_mp)
  have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g := L.symm.toContinuousLinearMap.contDiff.add contDiff_const
  have hg_fderiv : ∀ y : F, fderiv ℝ g y = L.symm.toContinuousLinearMap := fun y ↦ by
    change fderiv ℝ (fun z ↦ L.symm.toContinuousLinearMap z + a) y = L.symm.toContinuousLinearMap
    rw [fderiv_add_const, L.symm.toContinuousLinearMap.fderiv]
  rw [dirichletCapacity_def]
  refine le_sInf ?_
  rintro _ ⟨φ, hφK, rfl⟩
  let ψ_fun : F → ℝ := fun y ↦ (φ : E → ℝ) (g y)
  have hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ_fun := φ.contDiff.comp hg_cd
  have hψ_ts_sub : tsupport ψ_fun ⊆ g ⁻¹' tsupport (φ : E → ℝ) := by
    refine closure_minimal ?_ (isClosed_tsupport _ |>.preimage hg_iso.continuous)
    intro y hy
    exact subset_tsupport _ hy
  have hψ_cpt : HasCompactSupport ψ_fun := by
    refine HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.isCompact.image hf_iso.continuous) fun y hy ↦ ?_
    exact ⟨g y, subset_tsupport _ hy, hfg y⟩
  let ψ : 𝓓(V, ℝ) := ⟨ψ_fun, hψ_cd, hψ_cpt, hψ_ts_sub.trans (by
    rw [hV_pre]; exact preimage_mono φ.tsupport_subset)⟩
  have hψK : ∀ y ∈ f '' K, 1 ≤ ψ y := by
    rintro _ ⟨x, hxK, rfl⟩
    change 1 ≤ (φ : E → ℝ) (g (f x))
    rw [hgf]; exact hφK x hxK
  have henergy : ∫⁻ y in (V : Set F), ‖fderiv ℝ (ψ : F → ℝ) y‖ₑ ^ 2 ∂volume =
      ∫⁻ x in (U : Set E), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂volume := by
    have hfd : ∀ y : F, ‖fderiv ℝ (ψ : F → ℝ) y‖ₑ = ‖fderiv ℝ (φ : E → ℝ) (g y)‖ₑ := fun y ↦ by
      have hchain : fderiv ℝ (ψ : F → ℝ) y =
          (fderiv ℝ (φ : E → ℝ) (g y)).comp L.symm.toContinuousLinearMap := by
        change fderiv ℝ ((φ : E → ℝ) ∘ g) y = _
        rw [fderiv_comp y (φ.contDiff.differentiable (by simp) _)
          (hg_cd.differentiable (by simp) _), hg_fderiv]
      rw [hchain, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      refine congrArg ENNReal.ofNNReal (NNReal.eq ?_)
      refine (congrArg (fun T ↦ ‖(fderiv ℝ (φ : E → ℝ) (g y)).comp T‖) ?_).trans
        (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (fderiv ℝ (φ : E → ℝ) (g y)) L.symm)
      ext z; rfl
    have hrange_g : range g = univ := Function.Surjective.range_eq fun x ↦ ⟨f x, hgf x⟩
    simp_rw [hfd, hV_pre]
    exact hg_mp.setLIntegral_comp_preimage_emb
      (hg_iso.isEmbedding.measurableEmbedding (hrange_g ▸ MeasurableSet.univ))
      (fun x ↦ ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2) (U : Set E)
  exact (dirichletCapacity_le_of_testFunction ψ hψK).trans_eq henergy

private theorem dirichletCapacity_affineIsometry
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddRightInvariant]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddRightInvariant]
    (L : E ≃ₗᵢ[ℝ] F) (a : E) (hL_mp : MeasurePreserving L volume volume)
    (K : Set E) (U : Opens E) (V : Opens F)
    (hV : (V : Set F) = (fun x ↦ L (x - a)) '' (U : Set E)) :
    dirichletCapacity volume ((fun x ↦ L (x - a)) '' K) V = dirichletCapacity volume K U := by
  refine le_antisymm (dirichletCapacity_le_affineIsometry L a hL_mp K U V hV) ?_
  have hL_inv : MeasurePreserving L.symm volume volume :=
    measurePreserving_symm_of_linearIsometryEquiv L hL_mp
  have hback_K : (fun y ↦ L.symm (y - (-L a))) '' ((fun x ↦ L (x - a)) '' K) = K := by
    ext x; simp
  have hback_U : (U : Set E) = (fun y ↦ L.symm (y - (-L a))) '' (V : Set F) := by
    rw [hV]; ext x; simp
  have hle := dirichletCapacity_le_affineIsometry L.symm (-L a) hL_inv
    ((fun x ↦ L (x - a)) '' K) V U hback_U
  rwa [hback_K] at hle

/-- **Wiener capacity sufficiency on Euclidean space**: in dimension $|\iota| \ge 3$, if a boundary
point $x_0 \in \partial\Omega$ of an open set $\Omega \subseteq \mathbb{R}^\iota$ satisfies Wiener's
capacity divergence condition, then $x_0$ admits a classical Laplacian Perron barrier for
$\Omega$. -/
theorem hasWienerConditionAt_imp_exists_isBarrier
    {ι : Type*} [Fintype ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Set (EuclideanSpace ℝ ι)} (hOmega : IsOpen Omega)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ frontier Omega)
    (hW : HasWienerConditionAt mu Omega x₀) :
    ∃ w : EuclideanSpace ℝ ι → ℝ, TauCeti.IsBarrier Omega x₀ w := by
  have hW_vol : HasWienerConditionAt volume Omega x₀ :=
    (hasWienerConditionAt_iff_volume mu Omega x₀).mp hW
  let Ω₁ : Set (EuclideanSpace ℝ ι) := Omega ∩ ball x₀ (1 / 4)
  have hΩ₁_open : IsOpen Ω₁ := hOmega.inter isOpen_ball
  have hinter : Omega ∩ ball x₀ (1 / 4) = Ω₁ ∩ ball x₀ (1 / 4) := by
    ext x; simp [Ω₁]
  have hB_nhds : ball x₀ (1 / 4) ∈ 𝓝 x₀ := isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
  have hW₁ : HasWienerConditionAt volume Ω₁ x₀ :=
    (hasWienerConditionAt_iff_of_inter_eq volume hB_nhds hinter).mp hW_vol
  rw [TauCeti.exists_isBarrier_iff_of_inter_eq hOmega hΩ₁_open hB_nhds hinter]
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ ι)
  let n : ℕ := Module.finrank ℝ (EuclideanSpace ℝ ι)
  have hn : 3 ≤ n := by dsimp only [n]; rw [finrank_euclideanSpace]; exact hcard
  let L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin n) := fun x ↦ L (x - x₀)
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ ι := fun y ↦ L.symm y + x₀
  have hfg : ∀ y, f (g y) = y := fun y ↦ by simp [f, g]
  have hgf : ∀ x, g (f x) = x := fun x ↦ by simp [f, g]
  have hf_iso : Isometry f :=
    Isometry.of_dist_eq fun x₁ x₂ ↦ by simp [f, dist_eq_norm, ← map_sub]
  have hf_mp : MeasurePreserving f volume volume :=
    b.measurePreserving_repr.comp (measurePreserving_sub_right volume x₀)
  let hhomeo : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
      continuous_toFun := hf_iso.continuous,
      continuous_invFun := L.symm.continuous.add continuous_const }
  let Ω₂ : Set (EuclideanSpace ℝ (Fin n)) := f '' Ω₁
  have hΩ₂_open : IsOpen Ω₂ := hhomeo.isOpenMap Ω₁ hΩ₁_open
  have hΩ₂_sub : Ω₂ ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff]
    dsimp only [f]
    rw [L.norm_map, ← dist_eq_norm]
    exact mem_ball.mp hx.2
  have h0_not : (0 : EuclideanSpace ℝ (Fin n)) ∉ Ω₂ := by
    rintro ⟨x, hx, hfx⟩
    have hx_eq : x = x₀ := by
      have := congrArg g hfx; rw [hgf] at this; simpa [g] using this
    rw [hOmega.frontier_eq] at hx₀
    exact hx₀.2 (hx_eq ▸ hx.1)
  have hf_ball : ∀ r : ℝ, f '' ball x₀ r = ball (0 : EuclideanSpace ℝ (Fin n)) r := fun r ↦ by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ball_zero_iff]
      dsimp only [f]
      rw [L.norm_map, ← dist_eq_norm]
      exact mem_ball.mp hx
    · intro hy
      refine ⟨g y, ?_, hfg y⟩
      rw [mem_ball, dist_eq_norm]; simpa [g] using mem_ball_zero_iff.mp hy
  have hf_cball : ∀ r : ℝ, f '' closedBall x₀ r =
      closedBall (0 : EuclideanSpace ℝ (Fin n)) r := fun r ↦ by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff]
      dsimp only [f]
      rw [L.norm_map, ← dist_eq_norm]
      exact mem_closedBall.mp hx
    · intro hy
      refine ⟨g y, ?_, hfg y⟩
      rw [mem_closedBall, dist_eq_norm]; simpa [g] using mem_closedBall_zero_iff.mp hy
  have hf_compl : ∀ r : ℝ, f '' (Ω₁ᶜ ∩ closedBall x₀ r) =
      Ω₂ᶜ ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := fun r ↦ by
    ext y; constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      refine ⟨fun ⟨x', hx', hxx'⟩ ↦ hx1 (hf_iso.injective hxx' ▸ hx'), ?_⟩
      rw [← hf_cball r]; exact ⟨x, hx2, rfl⟩
    · rintro ⟨hy1, hy2⟩
      rw [← hf_cball r] at hy2
      obtain ⟨x, hx2, rfl⟩ := hy2
      exact ⟨x, ⟨fun hx1 ↦ hy1 ⟨x, hx1, rfl⟩, hx2⟩, rfl⟩
  have hW₂ : HasWienerConditionAt volume Ω₂ 0 := by
    rw [hasWienerConditionAt_def, wienerSeries_def] at hW₁ ⊢
    have hterm : ∀ k : ℕ,
        dirichletCapacity volume
            (Ω₂ᶜ ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ)⁻¹ ^ k))
            ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
          dirichletCapacity volume
            (closedBall (0 : EuclideanSpace ℝ (Fin n)) ((2 : ℝ)⁻¹ ^ k))
            ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ =
        dirichletCapacity volume (Ω₁ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
            ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ /
          dirichletCapacity volume (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
            ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩ := fun k ↦ by
      rw [← hf_compl, ← hf_cball,
        dirichletCapacity_affineIsometry L x₀ b.measurePreserving_repr
          (Ω₁ᶜ ∩ closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩
          ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩
          (hf_ball _).symm,
        dirichletCapacity_affineIsometry L x₀ b.measurePreserving_repr
          (closedBall x₀ ((2 : ℝ)⁻¹ ^ k))
          ⟨ball x₀ (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩
          ⟨ball (0 : EuclideanSpace ℝ (Fin n)) (2 * (2 : ℝ)⁻¹ ^ k), isOpen_ball⟩
          (hf_ball _).symm]
    simp_rw [hterm]
    exact hW₁
  obtain ⟨W, hW_bar⟩ :=
    exists_isBarrier_of_hasWienerConditionAt_small hn hΩ₂_open hΩ₂_sub h0_not hW₂
  have hcl_eq : f '' closure Ω₁ = closure Ω₂ := hhomeo.image_closure Ω₁
  have hrange_f : range f = univ := Function.Surjective.range_eq fun y ↦ ⟨g y, hfg y⟩
  refine ⟨W ∘ f, ?_, ?_, ?_, ?_⟩
  · refine ⟨(hW_bar.subharmonicOn_neg.continuousOn).comp hf_iso.continuous.continuousOn
      (mapsTo_image f Ω₁), fun x hx ↦ ?_⟩
    have hfreq := hW_bar.subharmonicOn_neg.frequently_le_setAverage (f x) ⟨x, hx, rfl⟩
    refine hfreq.mono fun r hr ↦ ?_
    have hpre : ball x r = f ⁻¹' ball (f x) r := by
      ext z; simp [mem_ball, hf_iso.dist_eq]
    have hmeas_eq : volume (ball x r) = volume (ball (f x) r) := by
      rw [hpre, hf_mp.measure_preimage measurableSet_ball.nullMeasurableSet]
    have hmeas_real : volume.real (ball x r) = volume.real (ball (f x) r) := by
      simp [measureReal_def, hmeas_eq]
    have hint_eq : ∫ z in ball x r, (-W) (f z) = ∫ y in ball (f x) r, (-W) y := by
      rw [hpre]
      exact hf_mp.setIntegral_preimage_emb
        (hf_iso.isEmbedding.measurableEmbedding (hrange_f ▸ MeasurableSet.univ))
        (-W) (ball (f x) r)
    change (-W) (f x) ≤ ⨍ z in ball x r, (-W) (f z)
    rw [setAverage_eq] at hr ⊢
    rw [hmeas_real, hint_eq]
    exact hr
  · exact hW_bar.continuousOn.comp hf_iso.continuous.continuousOn
      (fun x hx ↦ hcl_eq ▸ ⟨x, hx, rfl⟩)
  · change W (L (x₀ - x₀)) = 0
    rw [sub_self, map_zero, hW_bar.apply_self]
  · intro x hx hne
    have hfx_cl : f x ∈ closure Ω₂ := hcl_eq ▸ ⟨x, hx, rfl⟩
    have hfx_ne : f x ≠ 0 := fun h ↦ hne (hf_iso.injective (by simpa [f] using h))
    exact hW_bar.pos (f x) hfx_cl hfx_ne

/-- Complete proof under standard Lean axioms of the Littman--Stampacchia--Weinberger boundary
regularity invariance
theorem (`TauCeti.PDE.littman_stampacchia_weinberger_iff`), combining the four (Lean with standard
axioms)
implications through Wiener's capacity condition. -/
theorem littman_stampacchia_weinberger_iff_proof
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ ι))) :
    IsDivRegularBoundaryPoint mu Omega a x₀ ↔
      ∃ w : EuclideanSpace ℝ ι → ℝ, TauCeti.IsBarrier (Omega : Set (EuclideanSpace ℝ ι)) x₀ w :=
  ⟨fun hreg ↦
      hasWienerConditionAt_imp_exists_isBarrier mu hcard Omega.isOpen hx₀
        (isDivRegularBoundaryPoint_imp_hasWienerConditionAt mu hcard hb hell ha hsym hreg),
    fun hbar ↦
      hasWienerConditionAt_imp_isDivRegularBoundaryPoint mu hcard hb hell ha hsym
        (exists_isBarrier_imp_hasWienerConditionAt mu hcard hb hbar)⟩

end TransportAndMain

end TauCeti.PDE

end
