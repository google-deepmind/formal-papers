/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DomainHardy.DomainNorm
public import PaperLib.Analysis.Complex.DomainHardy.SpirallikeArc
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Complex.DomainHardy.SubharmonicPullback
import PaperLib.Analysis.Complex.PlanarHarmonicCritical
import PaperLib.Analysis.Complex.UnivalentDistortion.HardySpace
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.CircleAverage
import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.Harnack.Convergence
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Harmonic Majorants and Hansen's Theorem for Spiral-Like Domains

Characterizes conformal domain Hardy space membership `Complex.InDomainHardySpace p W` via
existence of a harmonic majorant of $w \mapsto |w|^p$ on $W$, and establishes L. J. Hansen's
theorem (*The Hardy class of a spiral-like function*, Michigan Math. J. 18(3) (1971), 279–282)
identifying the exact Hardy exponent threshold for spiral-like and star-like planar domains in
terms of the asymptotic angular arc measure `Complex.asymptoticArcMeasure`, all under standard
Lean axioms.

## Main declarations

* `Complex.inDomainHardySpace_iff_exists_harmonicMajorant`: harmonic majorant characterization
  of `Complex.InDomainHardySpace p W` for $p > 0$ and open simply connected proper domains
  $W \subsetneq \mathbb{C}$.
* `Complex.inDomainHardySpace_isSpirallike_iff`,
  `Complex.inDomainHardySpace_isSpirallike_iff_lt_div`,
  `Complex.inDomainHardySpace_isSpirallike_of_mem_iff`: Hansen's criterion
  $p \, \mathcal{A}_W \cos^2 \sigma < \pi$ (and the division form
  $p < \pi / (\mathcal{A}_W \cos^2 \sigma)$ when $\mathcal{A}_W > 0$) for spiral-like domains of
  order $|\sigma| < \pi / 2$.
* `Complex.inDomainHardySpace_isStarlike_iff`,
  `Complex.inDomainHardySpace_isStarlike_iff_lt_div`,
  `Complex.inDomainHardySpace_isStarlike_of_mem_iff`: the $\sigma = 0$ star-like specializations
  $p \, \mathcal{A}_W < \pi$ and $p < \pi / \mathcal{A}_W$.

## References

* Greg Markowsky, Clayton McDonald, *Complex analytic proofs of two probabilistic theorems*,
  arXiv:2511.03872 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### Section 1: Harmonic Majorant Characterization -/

section HarmonicMajorant

private lemma lintegral_circleMap_eq_ofReal_two_pi_mul_circleAverage {p r : ℝ} {φ : ℂ → ℂ}
    (hp : 0 < p) (hr : r ∈ Ioo (0 : ℝ) 1) (hφ : ContinuousOn φ (ball (0 : ℂ) 1)) :
    (∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖φ (circleMap 0 r θ)‖ₑ ^ p) =
      ENNReal.ofReal (2 * π * Real.circleAverage (fun z ↦ ‖φ z‖ ^ p) 0 r) := by
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have hcont : Continuous (fun θ : ℝ ↦ ‖φ (circleMap 0 r θ)‖ ^ p) :=
    (hφ.comp_continuous (continuous_circleMap 0 r) hmem).norm.rpow_const fun _ ↦ Or.inr hp.le
  have hint : IntegrableOn (fun θ : ℝ ↦ ‖φ (circleMap 0 r θ)‖ ^ p) (Ioc 0 (2 * π)) volume :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have havg : 2 * π * Real.circleAverage (fun z ↦ ‖φ z‖ ^ p) 0 r =
      ∫ θ in (0 : ℝ)..(2 * π), ‖φ (circleMap 0 r θ)‖ ^ p := by
    rw [Real.circleAverage_def, smul_eq_mul]
    field_simp [Real.two_pi_pos.ne']
  rw [havg, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private lemma inHardySpace_of_circleAverage_le {p M : ℝ} {φ : ℂ → ℂ}
    (hp : 0 < p) (hφ : ContinuousOn φ (ball (0 : ℂ) 1))
    (hM : ∀ r ∈ Ioo (0 : ℝ) 1, Real.circleAverage (fun z ↦ ‖φ z‖ ^ p) 0 r ≤ M) :
    InHardySpace p φ := by
  have hM0 : 0 ≤ M := by
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hnn : 0 ≤ Real.circleAverage (fun z ↦ ‖φ z‖ ^ p) 0 (1 / 2) := by
      rw [Real.circleAverage_def, smul_eq_mul]
      refine mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) p)
    exact hnn.trans (hM _ hhalf)
  rw [inHardySpace_iff_exists_bound hp]
  refine ⟨2 * π * M, mul_nonneg Real.two_pi_pos.le hM0, fun r hr ↦ ?_⟩
  rw [lintegral_circleMap_eq_ofReal_two_pi_mul_circleAverage hp hr hφ]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hM r hr) Real.two_pi_pos.le)

private lemma circleAverage_le_of_inHardySpace {p : ℝ} {φ : ℂ → ℂ}
    (hp : 0 < p) (hφ_cont : ContinuousOn φ (ball (0 : ℂ) 1)) (hφ : InHardySpace p φ)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Real.circleAverage (fun z ↦ ‖φ z‖ ^ p) 0 r ≤ (2 * π)⁻¹ * (hardyNormPow p φ).toReal := by
  have hle : ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖φ (circleMap 0 r θ)‖ₑ ^ p ≤ hardyNormPow p φ := by
    rw [hardyNormPow_def]
    exact le_iSup (fun t : Ioo (0 : ℝ) 1 ↦
      ∫⁻ θ in Ioc (0 : ℝ) (2 * π), ‖φ (circleMap 0 t.val θ)‖ₑ ^ p) ⟨r, hr⟩
  rw [lintegral_circleMap_eq_ofReal_two_pi_mul_circleAverage hp hr hφ_cont] at hle
  have hreal : 2 * π * Real.circleAverage (fun z ↦ ‖φ z‖ ^ p) 0 r ≤ (hardyNormPow p φ).toReal := by
    have h1 := ENNReal.toReal_mono hφ.hardyNormPow_lt_top.ne hle
    rwa [ENNReal.toReal_ofReal (mul_nonneg Real.two_pi_pos.le (by
      rw [Real.circleAverage_def, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
        (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) p)))] at h1
  rwa [inv_mul_eq_div, le_div_iff₀' Real.two_pi_pos]

private lemma inDomainHardySpace_of_exists_superharmonicMajorant {p : ℝ} {W : Set ℂ}
    (hp : 0 < p) (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    {S : ℂ → ℝ} (hS_super : TauCeti.SubharmonicOn (-S) W) (hS_le : ∀ w ∈ W, ‖w‖ ^ p ≤ S w) :
    InDomainHardySpace p W := by
  obtain ⟨f, hfbij, _, hinvd, hleft, hright⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hW_open hW_sc hW_ne_univ
  let φ : ℂ → ℂ := Function.invFunOn f W
  have hφ_bij : BijOn φ (ball 0 1) W := hfbij.symm ⟨hright, hleft⟩
  have hsub : TauCeti.SubharmonicOn ((-S) ∘ φ) (ball 0 1) :=
    subharmonicOn_comp_differentiableOn isOpen_ball hinvd hφ_bij.mapsTo hS_super
  have hS_cont : ContinuousOn S W := by
    have h := hS_super.continuousOn.neg
    simpa [neg_neg] using h
  have hφ_in : InHardySpace p φ := by
    refine inHardySpace_of_circleAverage_le hp hinvd.continuousOn (M := S (φ 0)) fun r hr ↦ ?_
    have hcb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
    have havg := subharmonicOn_circleAverage_le hsub hr.1.le hcb
    have hneg : Real.circleAverage ((-S) ∘ φ) 0 r = -Real.circleAverage (S ∘ φ) 0 r := by
      simp only [Real.circleAverage_def, Function.comp_apply, Pi.neg_apply,
        intervalIntegral.integral_neg, smul_neg]
    have hS_avg : Real.circleAverage (S ∘ φ) 0 r ≤ S (φ 0) := by
      simp only [Function.comp_apply, Pi.neg_apply] at havg
      linarith [hneg]
    have hci1 : CircleIntegrable (fun z ↦ ‖φ z‖ ^ p) 0 r :=
      ((((hinvd.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr hp.le).mono hcb).mono
        sphere_subset_closedBall).circleIntegrable hr.1.le
    have hci2 : CircleIntegrable (S ∘ φ) 0 r :=
      (((hS_cont.comp hinvd.continuousOn hφ_bij.mapsTo).mono hcb).mono
        sphere_subset_closedBall).circleIntegrable hr.1.le
    have hmono : Real.circleAverage (fun z ↦ ‖φ z‖ ^ p) 0 r ≤ Real.circleAverage (S ∘ φ) 0 r :=
      Real.circleAverage_mono hci1 hci2 fun z hz ↦
        hS_le (φ z) (hφ_bij.mapsTo (hcb (sphere_subset_closedBall
          (by simpa [abs_of_pos hr.1] using hz))))
    exact hmono.trans hS_avg
  have hle : domainHardyNormPow p W ≤ hardyNormPow p φ := by
    rw [domainHardyNormPow_def]
    exact iInf_le_of_le φ (iInf_le_of_le hinvd (iInf_le_of_le hφ_bij.injOn
      (iInf_le _ hφ_bij.image_eq)))
  exact ⟨hp, hle.trans_lt hφ_in.hardyNormPow_lt_top⟩

/-- **Harmonic majorant characterization of domain Hardy spaces**: for `p > 0` and an open simply
connected proper domain `W ⊂ ℂ`, `InDomainHardySpace p W` holds if and only if `w ↦ ‖w‖ ^ p` admits
a harmonic majorant on `W`. -/
theorem inDomainHardySpace_iff_exists_harmonicMajorant {p : ℝ} {W : Set ℂ} (hp : 0 < p)
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ) :
    InDomainHardySpace p W ↔
      ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd u W ∧ ∀ w ∈ W, ‖w‖ ^ p ≤ u w := by
  constructor
  · intro hWp
    obtain ⟨f, hfbij, hfd, hinvd, hleft, hright⟩ :=
      TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hW_open hW_sc hW_ne_univ
    let φ : ℂ → ℂ := Function.invFunOn f W
    have hφ_bij : BijOn φ (ball 0 1) W := hfbij.symm ⟨hright, hleft⟩
    have hφ_in : InHardySpace p φ :=
      (inDomainHardySpace_iff_forall_riemannMap hp hW_open hW_sc hW_ne_univ).mp
        hWp hinvd hφ_bij.injOn hφ_bij.image_eq
    let M : ℝ := (2 * π)⁻¹ * (hardyNormPow p φ).toReal
    let s : ℂ → ℝ := fun z ↦ ‖φ z‖ ^ p
    have hs_sub : TauCeti.SubharmonicOn s (ball 0 1) :=
      subharmonicOn_norm_rpow isOpen_ball hinvd hp
    let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
      have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2
      dsimp [r]; linarith
    have hr_lt : ∀ n : ℕ, r n < 1 := fun n ↦ by
      have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
      dsimp [r]; linarith
    have hr_mono : Monotone r := fun m n hmn ↦ by
      dsimp [r]
      have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      linarith [one_div_le_one_div_of_le hm hle]
    have h_ex : ∀ n : ℕ, ∃ g : ℂ → ℝ, HarmonicOnNhd g (ball 0 (r n)) ∧
        ContinuousOn g (closedBall 0 (r n)) ∧ EqOn g s (sphere 0 (r n)) := fun n ↦
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
        (hs_sub.continuousOn.mono
          (sphere_subset_closedBall.trans (closedBall_subset_ball (hr_lt n))))
    choose h hh_harm hh_cont hh_eq using h_ex
    have hs_le_h : ∀ n : ℕ, ∀ z ∈ closedBall (0 : ℂ) (r n), s z ≤ h n z := fun n ↦
      (hs_sub.mono (ball_subset_closedBall.trans
        (closedBall_subset_ball (hr_lt n)))).le_of_le_sphere
        (hs_sub.continuousOn.mono (closedBall_subset_ball (hr_lt n)))
        (hh_harm n) (hh_cont n) fun w hw ↦ (hh_eq n hw).ge
    have hh_mono : ∀ {m n : ℕ}, m ≤ n → ∀ z ∈ closedBall (0 : ℂ) (r m), h m z ≤ h n z :=
      fun {m n} hmn ↦ by
        have hrmn : r m ≤ r n := hr_mono hmn
        exact ((hh_harm m).subharmonicOn).le_of_le_sphere (hh_cont m)
          ((hh_harm n).mono (ball_subset_ball hrmn))
          ((hh_cont n).mono (closedBall_subset_closedBall hrmn))
          fun w hw ↦ by
            rw [hh_eq m hw]
            exact hs_le_h n w (closedBall_subset_closedBall hrmn (sphere_subset_closedBall hw))
    have hh_zero_le : ∀ n : ℕ, h n 0 ≤ M := fun n ↦ by
      have hhcl : HarmonicContOnCl (h n) (ball (0 : ℂ) |r n|) := by
        rw [abs_of_pos (hr_pos n)]; exact HarmonicContOnCl.mk_ball (hh_harm n) (hh_cont n)
      have heq1 : h n 0 = Real.circleAverage (h n) 0 (r n) := hhcl.circleAverage_eq.symm
      have heq2 : Real.circleAverage (h n) 0 (r n) = Real.circleAverage s 0 (r n) :=
        Real.circleAverage_congr_sphere fun w hw ↦
          hh_eq n (by simpa [abs_of_pos (hr_pos n)] using hw)
      rw [heq1, heq2]
      exact circleAverage_le_of_inHardySpace hp hinvd.continuousOn hφ_in ⟨hr_pos n, hr_lt n⟩
    let H : ℂ → ℝ := fun z ↦ ⨆ n : ℕ, if ‖z‖ < r n then h n z else 0
    have hH_loc : ∀ N : ℕ, HarmonicOnNhd (fun z ↦ ⨆ k : ℕ, h (N + k) z) (ball 0 (r N)) ∧
        EqOn H (fun z ↦ ⨆ k : ℕ, h (N + k) z) (ball 0 (r N)) ∧
        ∀ z ∈ ball (0 : ℂ) (r N), BddAbove (range fun k : ℕ ↦ h (N + k) z) := fun N ↦ by
      let F : ℕ → ℂ → ℝ := fun k z ↦ h (N + k) z
      have hF_harm : ∀ k, HarmonicOnNhd (F k) (ball 0 (r N)) := fun k ↦
        (hh_harm (N + k)).mono (ball_subset_ball (hr_mono (Nat.le_add_right N k)))
      have hF_mono : ∀ z ∈ ball (0 : ℂ) (r N), Monotone (fun k ↦ F k z) := fun z hz a b hab ↦
        hh_mono (Nat.add_le_add_left hab N) z
          (ball_subset_closedBall (ball_subset_ball (hr_mono (Nat.le_add_right N a)) hz))
      have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) (r N) := mem_ball_self (hr_pos N)
      have h0_bdd : BddAbove (range fun k ↦ F k 0) :=
        ⟨M, by rintro _ ⟨k, rfl⟩; exact hh_zero_le (N + k)⟩
      have hharm := TauCeti.harmonicOnNhd_iSup_of_monotone isOpen_ball
        (convex_ball (0 : ℂ) (r N)).isPreconnected hF_harm hF_mono h0_mem h0_bdd
      have htend := TauCeti.tendstoLocallyUniformlyOn_iSup_of_monotone isOpen_ball
        (convex_ball (0 : ℂ) (r N)).isPreconnected hF_harm hF_mono h0_mem h0_bdd
      have hbdd : ∀ z ∈ ball (0 : ℂ) (r N), BddAbove (range fun k ↦ F k z) := fun z hz ↦ by
        have hpt : Tendsto (fun k ↦ F k z) atTop (𝓝 (⨆ k, F k z)) := htend.tendsto_at hz
        exact hpt.bddAbove_range
      have heq : EqOn H (fun z ↦ ⨆ k, F k z) (ball 0 (r N)) := fun z hz ↦ by
        have hz_lt : ‖z‖ < r N := mem_ball_zero_iff.mp hz
        obtain ⟨B, hB⟩ := hbdd z hz
        have hterm_le : ∀ n : ℕ, (if ‖z‖ < r n then h n z else 0) ≤ ⨆ k, F k z := fun n ↦ by
          by_cases hNn : N ≤ n
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNn
            have hlt : ‖z‖ < r (N + k) := hz_lt.trans_le (hr_mono (Nat.le_add_right N k))
            simp only [hlt, ↓reduceIte]
            exact le_ciSup (hbdd z hz) k
          · have hnN : n ≤ N := le_of_not_ge hNn
            have h0le : 0 ≤ h N z :=
              (Real.rpow_nonneg (norm_nonneg _) p).trans (hs_le_h N z (ball_subset_closedBall hz))
            have hleN : (if ‖z‖ < r n then h n z else 0) ≤ h N z := by
              split_ifs with hlt
              · exact hh_mono hnN z (mem_closedBall_zero_iff.mpr hlt.le)
              · exact h0le
            exact hleN.trans (by simpa [F] using le_ciSup (hbdd z hz) 0)
        have hbddH : BddAbove (range fun n : ℕ ↦ if ‖z‖ < r n then h n z else 0) :=
          ⟨⨆ k, F k z, by rintro _ ⟨n, rfl⟩; exact hterm_le n⟩
        refine le_antisymm (ciSup_le hterm_le) (ciSup_le fun k ↦ ?_)
        have hlt : ‖z‖ < r (N + k) := hz_lt.trans_le (hr_mono (Nat.le_add_right N k))
        have h1 : F k z = (if ‖z‖ < r (N + k) then h (N + k) z else 0) := by
          simp only [F, hlt, ↓reduceIte]
        rw [h1]
        exact le_ciSup hbddH (N + k)
      exact ⟨hharm, heq, hbdd⟩
    have hH_harm : HarmonicOnNhd H (ball 0 1) := fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - ‖z‖))
      have hz_lt : ‖z‖ < r N := by
        have h1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
        have h2 : 1 / (1 - ‖z‖) < (N : ℝ) + 2 := hN.trans (by linarith)
        have h3 : 1 / ((N : ℝ) + 2) < 1 - ‖z‖ := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
          have h4 := (div_lt_iff₀ h1).mp h2
          linarith
        dsimp [r]; linarith
      obtain ⟨hharm, heq, _⟩ := hH_loc N
      have hzN : z ∈ ball (0 : ℂ) (r N) := mem_ball_zero_iff.mpr hz_lt
      exact (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzN) heq)).mpr
        (hharm z hzN)
    have hH_ge : ∀ z ∈ ball (0 : ℂ) 1, s z ≤ H z := fun z hz ↦ by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - ‖z‖))
      have hz_lt : ‖z‖ < r N := by
        have h1 : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
        have h2 : 1 / (1 - ‖z‖) < (N : ℝ) + 2 := hN.trans (by linarith)
        have h3 : 1 / ((N : ℝ) + 2) < 1 - ‖z‖ := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
          linarith [(div_lt_iff₀ h1).mp h2]
        dsimp [r]; linarith
      obtain ⟨_, heq, hbdd⟩ := hH_loc N
      have hzN : z ∈ ball (0 : ℂ) (r N) := mem_ball_zero_iff.mpr hz_lt
      rw [heq hzN]
      exact (hs_le_h N z (ball_subset_closedBall hzN)).trans
        (by simpa using le_ciSup (hbdd z hzN) 0)
    refine ⟨H ∘ f, harmonicOnNhd_comp_differentiableOn hW_open hfd hfbij.mapsTo hH_harm, ?_⟩
    intro w hw
    have hfw : f w ∈ ball (0 : ℂ) 1 := hfbij.mapsTo hw
    have h1 := hH_ge (f w) hfw
    simpa [s, φ, hleft hw] using h1
  · rintro ⟨u, hu_harm, hu_ge⟩
    exact inDomainHardySpace_of_exists_superharmonicMajorant hp hW_open hW_sc hW_ne_univ
      hu_harm.neg.subharmonicOn hu_ge

end HarmonicMajorant

/-! ### Section 2: Exterior Point and Spiral-Coordinate Helpers -/

section SpiralHelpers

private lemma cos_pos_of_abs_lt_pi_div_two {σ : ℝ} (hσ : |σ| < π / 2) : 0 < Real.cos σ :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp hσ)

private lemma exists_notMem_ne_zero {W : Set ℂ} (hW_open : IsOpen W)
    (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ) :
    ∃ z₀ : ℂ, z₀ ∉ W ∧ z₀ ≠ 0 := by
  by_contra h
  push Not at h
  have h0_not : (0 : ℂ) ∉ W := by
    by_contra h0
    apply hW_ne_univ
    ext z
    simp only [mem_univ, iff_true]
    by_contra hz
    exact hz (h z hz ▸ h0)
  have hW_eq : W = Set.univ \ {0} := by
    ext z
    simp only [Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and]
    exact ⟨fun hz h0 ↦ h0_not (h0 ▸ hz), fun hne ↦ by_contra fun hz ↦ hne (h z hz)⟩
  obtain ⟨f, hfbij, hfd, _, _, _⟩ :=
    TauCeti.exists_bijOn_ball_differentiableOn_invFunOn hW_open hW_sc hW_ne_univ
  rw [hW_eq] at hfbij hfd
  have hbdd : BddAbove (norm ∘ f '' (Set.univ \ {(0 : ℂ)})) :=
    ⟨1, by
      rintro _ ⟨z, hz, rfl⟩
      exact (mem_ball_zero_iff.mp (hfbij.mapsTo hz)).le⟩
  let g : ℂ → ℂ := Function.update f 0 (limUnder (𝓝[≠] 0) f)
  have hg_diff : Differentiable ℂ g :=
    differentiableOn_univ.mp
      (Complex.differentiableOn_update_limUnder_of_bddAbove univ_mem hfd hbdd)
  have hg_bdd : Bornology.IsBounded (range g) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 1 ‖g 0‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z = 0
    · subst hz; exact le_max_right _ _
    · have hgz : g z = f z := Function.update_of_ne hz _ f
      rw [hgz]
      exact ((mem_ball_zero_iff.mp (hfbij.mapsTo ⟨mem_univ _, hz⟩)).le).trans (le_max_left _ _)
  have heq : g 1 = g (-1) := hg_diff.apply_eq_apply_of_bounded hg_bdd 1 (-1)
  have h1 : (1 : ℂ) ∈ Set.univ \ {(0 : ℂ)} := ⟨mem_univ _, by norm_num⟩
  have hm1 : (-1 : ℂ) ∈ Set.univ \ {(0 : ℂ)} := ⟨mem_univ _, by norm_num⟩
  have hf_eq : f 1 = f (-1) := by
    simpa [g, Function.update_of_ne (show (1 : ℂ) ≠ 0 by norm_num),
      Function.update_of_ne (show (-1 : ℂ) ≠ 0 by norm_num)] using heq
  have hcontra : (1 : ℂ) = -1 := hfbij.injOn h1 hm1 hf_eq
  norm_num at hcontra

private lemma circleAngleSet_ne_univ_of_notMem {W : Set ℂ} {σ R : ℝ} {z₀ : ℂ}
    (hσ : |σ| < π / 2) (hW_spi : IsSpirallike W 0 σ) (hz₀_not : z₀ ∉ W) (hz₀_ne : z₀ ≠ 0)
    (hR : ‖z₀‖ ≤ R) : circleAngleSet R W ≠ Set.univ := by
  intro huniv
  have hr₁ : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  let θ : ℝ := z₀.arg + Real.log (‖z₀‖ / R) / Real.cos σ * Real.sin σ
  have hθ : θ ∈ circleAngleSet R W := by rw [huniv]; trivial
  have hmem := mem_circleAngleSet_of_isSpirallike hσ hW_spi hr₁ hR hθ
  have harg : θ - Real.log (‖z₀‖ / R) / Real.cos σ * Real.sin σ = z₀.arg := by
    dsimp [θ]; ring
  rw [harg, mem_circleAngleSet_iff] at hmem
  have hcm : circleMap 0 ‖z₀‖ z₀.arg = z₀ := by
    rw [circleMap, zero_add]
    exact Complex.norm_mul_exp_arg_mul_I z₀
  exact hz₀_not (hcm ▸ hmem)

private lemma arcComponentMidOffset_add_int_mul_two_pi {r : ℝ} {W : Set ℂ}
    (hne : circleAngleSet r W ≠ Set.univ) (θ : ℝ) (k : ℤ) :
    arcComponentMidOffset r W (θ + k * (2 * π)) = arcComponentMidOffset r W θ :=
  Function.Periodic.int_mul (arcComponentMidOffset_add_two_pi hne) k θ

private lemma psi_mem_circleAngleSet {W : Set ℂ} {σ R : ℝ} {z : ℂ}
    (hσ : |σ| < π / 2) (hW_spi : IsSpirallike W 0 σ) (hR : 0 < R)
    (hzW : z ∈ W) (hzR : R < ‖z‖) :
    z.arg + Real.log (‖z‖ / R) * Real.tan σ ∈ circleAngleSet R W := by
  have hz_pos : 0 < ‖z‖ := hR.trans hzR
  have hcm : circleMap 0 ‖z‖ z.arg = z := by
    rw [circleMap, zero_add]; exact Complex.norm_mul_exp_arg_mul_I z
  have harg : z.arg ∈ circleAngleSet ‖z‖ W := by
    rw [mem_circleAngleSet_iff, hcm]; exact hzW
  have hmem := mem_circleAngleSet_of_isSpirallike hσ hW_spi hR hzR.le harg
  have hlog : Real.log (R / ‖z‖) = -Real.log (‖z‖ / R) := by
    rw [Real.log_div hR.ne' hz_pos.ne', Real.log_div hz_pos.ne' hR.ne']; ring
  have heq : z.arg - Real.log (R / ‖z‖) / Real.cos σ * Real.sin σ =
      z.arg + Real.log (‖z‖ / R) * Real.tan σ := by
    rw [hlog, Real.tan_eq_sin_div_cos]; ring
  rwa [heq] at hmem

end SpiralHelpers

/-! ### Section 3: Sufficiency of Hansen's Condition -/

section Sufficiency

private lemma harmonicOnNhd_spiralMajorant {W : Set ℂ} {σ R p : ℝ}
    (hW_open : IsOpen W) (hσ : |σ| < π / 2) (hW_spi : IsSpirallike W 0 σ)
    (hR : 0 < R) (hne : circleAngleSet R W ≠ Set.univ) :
    let U : Set ℂ := W ∩ {z : ℂ | R < ‖z‖}
    let ψ : ℂ → ℝ := fun z ↦ z.arg + Real.log (‖z‖ / R) * Real.tan σ
    let Δ : ℂ → ℝ := fun z ↦ arcComponentMidOffset R W (ψ z)
    HarmonicOnNhd (fun z ↦
      (‖z‖ / R) ^ p * Real.exp (-p * Δ z * Real.sin σ * Real.cos σ) *
        Real.cos (p * Δ z * (Real.cos σ) ^ 2)) U := by
  intro U ψ Δ z₀ hz₀
  have hU_open : IsOpen U := hW_open.inter (isOpen_lt continuous_const continuous_norm)
  have hz₀_pos : 0 < ‖z₀‖ := hR.trans hz₀.2
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp hz₀_pos
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀
  let ρ : ℝ := min ρ₀ ‖z₀‖
  have hρ : 0 < ρ := lt_min hρ₀ hz₀_pos
  have hball_U : ball z₀ ρ ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hball₀
  let L : ℂ → ℂ := fun z ↦ Complex.log (z / z₀) + Complex.log (z₀ / (R : ℂ))
  have hre_pos : ∀ z ∈ ball z₀ ρ, 0 < (z / z₀).re := fun z hz ↦ by
    have hdist : ‖z / z₀ - 1‖ < 1 := by
      have heq : z / z₀ - 1 = (z - z₀) / z₀ := by field_simp [hz₀_ne]
      rw [heq, norm_div, div_lt_one hz₀_pos]
      simpa [dist_eq_norm] using (mem_ball.mp hz).trans_le (min_le_right _ _)
    have h1 : (z / z₀ - 1).re ≥ -‖z / z₀ - 1‖ := by
      linarith [neg_abs_le (z / z₀ - 1).re, Complex.abs_re_le_norm (z / z₀ - 1)]
    have h2 : (z / z₀).re = 1 + (z / z₀ - 1).re := by simp
    linarith
  have hL_diff : DifferentiableOn ℂ L (ball z₀ ρ) := fun z hz ↦ by
    have hslit : z / z₀ ∈ Complex.slitPlane := Or.inl (hre_pos z hz)
    exact (((Complex.differentiableAt_log hslit).comp z
      (differentiableAt_id.div_const z₀)).add (differentiableAt_const _)).differentiableWithinAt
  have hL_exp : ∀ z ∈ ball z₀ ρ, Complex.exp (L z) = z / (R : ℂ) := fun z hz ↦ by
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hR.trans (hball_U hz).2)
    have hdiv1 : z / z₀ ≠ 0 := div_ne_zero hz_ne hz₀_ne
    have hdiv2 : z₀ / (R : ℂ) ≠ 0 := div_ne_zero hz₀_ne (Complex.ofReal_ne_zero.mpr hR.ne')
    dsimp [L]
    rw [Complex.exp_add, Complex.exp_log hdiv1, Complex.exp_log hdiv2]
    field_simp [hz₀_ne]
  let φL : ℂ → ℝ := fun z ↦ (L z).im + (L z).re * Real.tan σ
  have hφL_diff_int : ∀ z ∈ ball z₀ ρ, ∃ k : ℤ, φL z = ψ z + k * (2 * π) := fun z hz ↦ by
    have hexp := hL_exp z hz
    have hz_pos : 0 < ‖z‖ := hR.trans (hball_U hz).2
    have hre : (L z).re = Real.log (‖z‖ / R) := by
      have hnorm : Real.exp (L z).re = ‖z‖ / R := by
        simpa [Complex.norm_exp, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le] using
          congrArg norm hexp
      rw [← hnorm, Real.log_exp]
    have hexp_eq : Complex.exp (((L z).im : ℂ) * I) = Complex.exp ((z.arg : ℂ) * I) := by
      have h1 : Complex.exp (L z) =
          (((‖z‖ / R : ℝ) : ℂ)) * Complex.exp (((L z).im : ℂ) * I) := by
        conv_lhs => rw [← Complex.re_add_im (L z)]
        rw [Complex.exp_add, ← Complex.ofReal_exp, hre, Real.exp_log (div_pos hz_pos hR)]
      have h2 : z / (R : ℂ) = (((‖z‖ / R : ℝ) : ℂ)) * Complex.exp ((z.arg : ℂ) * I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
        push_cast; ring
      have hne0 : (((‖z‖ / R : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_pos hz_pos hR).ne'
      exact mul_left_cancel₀ hne0 (h1.symm.trans (hexp.trans h2))
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him : (L z).im = z.arg + (k : ℝ) * (2 * π) := by
      have h := congrArg Complex.im hk
      simpa [mul_assoc] using h
    refine ⟨k, ?_⟩
    dsimp [φL, ψ]
    rw [hre, him]; ring
  have hΔ_eq : ∀ z ∈ ball z₀ ρ, Δ z = arcComponentMidOffset R W (φL z) := fun z hz ↦ by
    obtain ⟨k, hk⟩ := hφL_diff_int z hz
    dsimp [Δ]
    rw [hk, arcComponentMidOffset_add_int_mul_two_pi hne]
  have hφL₀_mem : φL z₀ ∈ circleAngleSet R W := by
    obtain ⟨k, hk⟩ := hφL_diff_int z₀ (mem_ball_self hρ)
    rw [hk, circleAngleSet_add_int_mul_two_pi]
    exact psi_mem_circleAngleSet hσ hW_spi hR hz₀.1 hz₀.2
  have hφL_cont : ContinuousAt φL z₀ := by
    have hL_cont : ContinuousAt L z₀ :=
      (hL_diff.continuousOn).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    exact (Complex.continuous_im.continuousAt.comp hL_cont).add
      ((Complex.continuous_re.continuousAt.comp hL_cont).mul continuousAt_const)
  have hIoo_mem : φL z₀ ∈ Ioo (arcCompLeft R W (φL z₀)) (arcCompRight R W (φL z₀)) :=
    ⟨arcCompLeft_lt hW_open hne hφL₀_mem, lt_arcCompRight hW_open hne hφL₀_mem⟩
  have hev_Ioo : ∀ᶠ z in 𝓝 z₀,
      φL z ∈ Ioo (arcCompLeft R W (φL z₀)) (arcCompRight R W (φL z₀)) :=
    hφL_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hIoo_mem)
  let θ₀ : ℝ := (arcCompLeft R W (φL z₀) + arcCompRight R W (φL z₀)) / 2
  have hmodel := harmonicAt_spiralSectorModel (R := R) (σ := σ) (β := p) (θ₀ := θ₀)
    hR hσ isOpen_ball (mem_ball_self hρ) hL_diff hL_exp
  refine (harmonicAt_congr_nhds ?_).mpr hmodel
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ), hev_Ioo] with z hz hIoo
  have hΔ_lin : Δ z = (L z).im + (L z).re * Real.tan σ - θ₀ := by
    rw [hΔ_eq z hz, arcComponentMidOffset_eq_of_mem_Ioo hW_open hne hφL₀_mem hIoo]
  rw [hΔ_lin]

private lemma exists_outer_harmonicMajorant {W : Set ℂ} {σ R p : ℝ}
    (hW_open : IsOpen W) (hσ : |σ| < π / 2) (hW_spi : IsSpirallike W 0 σ)
    (hp : 0 < p) (hR : 0 < R) (hne : circleAngleSet R W ≠ Set.univ)
    (hM_lt : p * maxAngularArcMeasure R W * (Real.cos σ) ^ 2 < π) :
    ∃ (u : ℂ → ℝ) (C₁ : ℝ), 0 < C₁ ∧
      HarmonicOnNhd u (W ∩ {z : ℂ | R < ‖z‖}) ∧
      ∀ z ∈ W ∩ {z : ℂ | R < ‖z‖}, ‖z‖ ^ p ≤ u z ∧ u z ≤ C₁ * ‖z‖ ^ p := by
  let U : Set ℂ := W ∩ {z : ℂ | R < ‖z‖}
  let ψ : ℂ → ℝ := fun z ↦ z.arg + Real.log (‖z‖ / R) * Real.tan σ
  let Δ : ℂ → ℝ := fun z ↦ arcComponentMidOffset R W (ψ z)
  let v : ℂ → ℝ := fun z ↦
    (‖z‖ / R) ^ p * Real.exp (-p * Δ z * Real.sin σ * Real.cos σ) *
      Real.cos (p * Δ z * (Real.cos σ) ^ 2)
  have hv_harm : HarmonicOnNhd v U := harmonicOnNhd_spiralMajorant hW_open hσ hW_spi hR hne
  let M : ℝ := maxAngularArcMeasure R W
  have hM_nn : 0 ≤ M := maxAngularArcMeasure_nonneg R W
  have hM_le : M ≤ 2 * π := maxAngularArcMeasure_le_two_pi R W
  let δ : ℝ := Real.cos (p * M * (Real.cos σ) ^ 2 / 2)
  have hδ_pos : 0 < δ := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, by linarith⟩
    have hnn : 0 ≤ p * M * (Real.cos σ) ^ 2 / 2 := by positivity
    linarith [Real.pi_pos]
  let c : ℝ := R ^ p * Real.exp (p * π) / δ
  have hc_pos : 0 < c := by positivity
  let C₁ : ℝ := Real.exp (2 * p * π) / δ
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨fun z ↦ c * v z, C₁, hC₁_pos, ?_, ?_⟩
  · simpa only [Pi.smul_def, smul_eq_mul] using hv_harm.const_smul (c := c)
  · intro z hz
    have hψ_mem : ψ z ∈ circleAngleSet R W := psi_mem_circleAngleSet hσ hW_spi hR hz.1 hz.2
    have hΔ_lt : |Δ z| < M / 2 := abs_arcComponentMidOffset_lt hW_open hne hψ_mem
    have hΔ_pi : |Δ z| ≤ π := (hΔ_lt.le).trans (by linarith)
    have hcos_ge : δ ≤ Real.cos (p * Δ z * (Real.cos σ) ^ 2) := by
      have habs_le : |p * Δ z * (Real.cos σ) ^ 2| ≤ p * M * (Real.cos σ) ^ 2 / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_nonneg (sq_nonneg (Real.cos σ))]
        have h1 := mul_le_mul_of_nonneg_left hΔ_lt.le hp.le
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.cos σ))
        linarith
      rw [← Real.cos_abs (p * Δ z * (Real.cos σ) ^ 2)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs_le.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ habs_le
    have hcos_le : Real.cos (p * Δ z * (Real.cos σ) ^ 2) ≤ 1 := Real.cos_le_one _
    have hexp_abs : |-p * Δ z * Real.sin σ * Real.cos σ| ≤ p * π := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hp]
      calc p * |Δ z| * |Real.sin σ| * |Real.cos σ|
        _ ≤ p * π * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΔ_pi hp.le)
            (Real.abs_sin_le_one σ) (abs_nonneg _) (by positivity))
            (Real.abs_cos_le_one σ) (abs_nonneg _) (by positivity)
        _ = p * π := by ring
    have hexp_lo : Real.exp (-p * π) ≤ Real.exp (-p * Δ z * Real.sin σ * Real.cos σ) :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hexp_abs).1])
    have hexp_hi : Real.exp (-p * Δ z * Real.sin σ * Real.cos σ) ≤ Real.exp (p * π) :=
      Real.exp_le_exp.mpr (abs_le.mp hexp_abs).2
    have hrpow_div : (‖z‖ / R) ^ p = ‖z‖ ^ p / R ^ p := Real.div_rpow (norm_nonneg z) hR.le p
    have hRp_pos : 0 < R ^ p := Real.rpow_pos_of_pos hR p
    constructor
    · have hv_lo : (‖z‖ ^ p / R ^ p) * Real.exp (-p * π) * δ ≤ v z := by
        dsimp [v]; rw [hrpow_div]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_lo (by positivity))
          hcos_ge hδ_pos.le (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hv_lo hc_pos.le
      have hsimp : c * ((‖z‖ ^ p / R ^ p) * Real.exp (-p * π) * δ) = ‖z‖ ^ p := by
        dsimp [c]
        have hexp_prod : Real.exp (p * π) * Real.exp (-p * π) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc R ^ p * Real.exp (p * π) / δ * (‖z‖ ^ p / R ^ p * Real.exp (-p * π) * δ)
          _ = (R ^ p / R ^ p) * (δ / δ) * (Real.exp (p * π) * Real.exp (-p * π)) * ‖z‖ ^ p := by
              ring
          _ = ‖z‖ ^ p := by rw [div_self hRp_pos.ne', div_self hδ_pos.ne', hexp_prod]; ring
      linarith [hmul, hsimp]
    · have hv_hi : v z ≤ (‖z‖ ^ p / R ^ p) * Real.exp (p * π) * 1 := by
        dsimp [v]; rw [hrpow_div]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_hi (by positivity))
          hcos_le (hδ_pos.le.trans hcos_ge) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hv_hi hc_pos.le
      have hsimp : c * ((‖z‖ ^ p / R ^ p) * Real.exp (p * π) * 1) = C₁ * ‖z‖ ^ p := by
        dsimp [c, C₁]
        have hexp_sq : Real.exp (p * π) * Real.exp (p * π) = Real.exp (2 * p * π) := by
          rw [← Real.exp_add]; ring_nf
        calc R ^ p * Real.exp (p * π) / δ * (‖z‖ ^ p / R ^ p * Real.exp (p * π) * 1)
          _ = (R ^ p / R ^ p) * (Real.exp (p * π) * Real.exp (p * π)) / δ * ‖z‖ ^ p := by ring
          _ = Real.exp (2 * p * π) / δ * ‖z‖ ^ p := by rw [div_self hRp_pos.ne', hexp_sq, one_mul]
      linarith [hmul, hsimp]

private lemma log_linear_le_rpow_add {A R p t : ℝ} (hA : 0 < A) (hR : 0 < R) (hp : 0 < p)
    (ht : 0 < t) :
    A * Real.log (t / (2 * R)) ≤
      t ^ p + max 0 (-(A / p) * Real.log (p * (2 * R) ^ p / A)) := by
  have h2R : 0 < 2 * R := by linarith
  have hc : 0 < p * (2 * R) ^ p / A := by positivity
  let y : ℝ := (p * (2 * R) ^ p / A) * (t / (2 * R)) ^ p
  have hy_pos : 0 < y := by positivity
  have hy_eq : y = p * t ^ p / A := by
    dsimp [y]
    rw [Real.div_rpow ht.le h2R.le]
    field_simp [hA.ne', (Real.rpow_pos_of_pos h2R p).ne']
  have hlog_y : Real.log y = Real.log (p * (2 * R) ^ p / A) + p * Real.log (t / (2 * R)) := by
    dsimp [y]
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos (div_pos ht h2R) p).ne',
      Real.log_rpow (div_pos ht h2R)]
  have hle1 : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  rw [hlog_y, hy_eq] at hle1
  have hmul := mul_le_mul_of_nonneg_left hle1 (div_pos hA hp).le
  have h1 : (A / p) * (Real.log (p * (2 * R) ^ p / A) + p * Real.log (t / (2 * R))) =
      (A / p) * Real.log (p * (2 * R) ^ p / A) + A * Real.log (t / (2 * R)) := by
    field_simp [hp.ne']
  have h2 : (A / p) * (p * t ^ p / A) = t ^ p := by field_simp [hA.ne', hp.ne']
  rw [h1, h2] at hmul
  linarith [le_max_right (0 : ℝ) (-(A / p) * Real.log (p * (2 * R) ^ p / A))]

private lemma inDomainHardySpace_of_isSpirallike_lt {W : Set ℂ} {σ p : ℝ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < π / 2) (hW_spi : IsSpirallike W 0 σ) (hp : 0 < p)
    (hlt : p * asymptoticArcMeasure W * (Real.cos σ) ^ 2 < π) :
    InDomainHardySpace p W := by
  obtain ⟨z₀, hz₀_not, hz₀_ne⟩ := exists_notMem_ne_zero hW_open hW_sc hW_ne_univ
  have htend : Tendsto (fun r ↦ p * maxAngularArcMeasure r W * (Real.cos σ) ^ 2) atTop
      (𝓝 (p * asymptoticArcMeasure W * (Real.cos σ) ^ 2)) :=
    ((tendsto_maxAngularArcMeasure_asymptoticArcMeasure hσ hW_spi).const_mul p).mul_const _
  have hev : ∀ᶠ r in atTop, p * maxAngularArcMeasure r W * (Real.cos σ) ^ 2 < π :=
    htend.eventually (gt_mem_nhds hlt)
  obtain ⟨R, hM_lt, hR_ge⟩ := (hev.and (eventually_ge_atTop ‖z₀‖)).exists
  have hR_pos : 0 < R := (norm_pos_iff.mpr hz₀_ne).trans_le hR_ge
  have hne : circleAngleSet R W ≠ Set.univ :=
    circleAngleSet_ne_univ_of_notMem hσ hW_spi hz₀_not hz₀_ne hR_ge
  obtain ⟨u, C₁, hC₁_pos, hu_harm, hu_bounds⟩ :=
    exists_outer_harmonicMajorant hW_open hσ hW_spi hp hR_pos hne hM_lt
  let U : Set ℂ := W ∩ {z : ℂ | R < ‖z‖}
  have hU_open : IsOpen U := hW_open.inter (isOpen_lt continuous_const continuous_norm)
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  let A : ℝ := (2 * C₁ * (2 * R) ^ p + (2 * R) ^ p + 1) / Real.log (4 / 3)
  have hA_pos : 0 < A := by positivity
  have hA_gt : 2 * C₁ * (2 * R) ^ p + (2 * R) ^ p < A * Real.log (4 / 3) := by
    dsimp [A]; rw [div_mul_cancel₀ _ hlog43.ne']; linarith
  let B : ℝ := max 0 (-(A / p) * Real.log (p * (2 * R) ^ p / A))
  have hB_nn : 0 ≤ B := le_max_left _ _
  let V : ℂ → ℝ := fun z ↦ 2 * u z - A * Real.log (‖z‖ / (2 * R)) + B
  have hV_harm : HarmonicOnNhd V U := by
    have hlog_harm : HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z - 0‖) U :=
      (TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex 0).mono
        fun z hz ↦ by
          simp only [mem_compl_iff, mem_singleton_iff]
          exact norm_pos_iff.mp (hR_pos.trans hz.2)
    let V₀ : ℂ → ℝ :=
      (2 : ℝ) • u - A • (fun z : ℂ ↦ Real.log ‖z - 0‖) + fun _ ↦ A * Real.log (2 * R) + B
    have hV₀_harm : HarmonicOnNhd V₀ U :=
      ((hu_harm.const_smul (c := (2 : ℝ))).sub (hlog_harm.const_smul (c := A))).add
        (harmonicOnNhd_const _)
    intro z hz
    refine (harmonicAt_congr_nhds ?_).mpr (hV₀_harm z hz)
    filter_upwards [hU_open.mem_nhds hz] with w hw
    have hw_pos : 0 < ‖w‖ := hR_pos.trans hw.2
    have h2R_pos : 0 < 2 * R := by linarith
    dsimp [V, V₀]
    rw [sub_zero, Real.log_div hw_pos.ne' h2R_pos.ne']
    ring
  have hV_ge : ∀ z ∈ U, ‖z‖ ^ p ≤ V z := fun z hz ↦ by
    have hlog := log_linear_le_rpow_add hA_pos hR_pos hp (hR_pos.trans hz.2)
    have hu := (hu_bounds z hz).1
    dsimp [V, B] at hlog ⊢
    linarith
  let K₁ : ℝ := 2 * C₁ * (2 * R) ^ p + (2 * R) ^ p + B
  let R₂ : ℝ := (2 * R) * (1 + 1 / (4 * C₁)) ^ (1 / p)
  have hR₂_gt : 2 * R < R₂ := by
    have hbase : 1 < 1 + 1 / (4 * C₁) := by
      have : 0 < 1 / (4 * C₁) := by positivity
      linarith
    have hpow : 1 < (1 + 1 / (4 * C₁)) ^ (1 / p) := Real.one_lt_rpow hbase (by positivity)
    dsimp [R₂]; nlinarith
  have hR₂_pow : 2 * C₁ * R₂ ^ p < 2 * C₁ * (2 * R) ^ p + (2 * R) ^ p := by
    have hbase_nn : 0 ≤ 1 + 1 / (4 * C₁) := by positivity
    have hrpow : R₂ ^ p = (2 * R) ^ p * (1 + 1 / (4 * C₁)) := by
      dsimp [R₂]
      rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hbase_nn _),
        ← Real.rpow_mul hbase_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [hrpow]
    have hpos2R : 0 < (2 * R) ^ p := by positivity
    have heq : 2 * C₁ * ((2 * R) ^ p * (1 + 1 / (4 * C₁))) =
        2 * C₁ * (2 * R) ^ p + (1 / 2) * (2 * R) ^ p := by
      field_simp [hC₁_pos.ne']; ring
    linarith
  have hV_gt_K₁ : ∀ z ∈ U, ‖z‖ < (3 / 2 : ℝ) * R → K₁ < V z := fun z hz hz_lt ↦ by
    have hz_pos : 0 < ‖z‖ := hR_pos.trans hz.2
    have hu_nn : 0 ≤ u z := (Real.rpow_nonneg (norm_nonneg z) p).trans (hu_bounds z hz).1
    have hratio : (4 / 3 : ℝ) < (2 * R) / ‖z‖ := by
      rw [div_lt_div_iff₀ (by norm_num) hz_pos]; linarith
    have hlog_neg : Real.log (4 / 3 : ℝ) < -Real.log (‖z‖ / (2 * R)) := by
      have h1 : -Real.log (‖z‖ / (2 * R)) = Real.log ((2 * R) / ‖z‖) := by
        rw [Real.log_div hz_pos.ne' (by positivity), Real.log_div (by positivity) hz_pos.ne']; ring
      rw [h1]
      exact Real.log_lt_log (by norm_num) hratio
    have hmul : A * Real.log (4 / 3 : ℝ) < -(A * Real.log (‖z‖ / (2 * R))) := by
      nlinarith [mul_lt_mul_of_pos_left hlog_neg hA_pos]
    dsimp [V, K₁]; linarith
  have hV_lt_K₁ : ∀ z ∈ U, 2 * R ≤ ‖z‖ → ‖z‖ < R₂ → V z < K₁ := fun z hz hz_ge hz_lt ↦ by
    have hlog_nn : 0 ≤ Real.log (‖z‖ / (2 * R)) :=
      Real.log_nonneg ((one_le_div (by positivity : (0 : ℝ) < 2 * R)).mpr hz_ge)
    have hu_le : u z ≤ C₁ * R₂ ^ p :=
      (hu_bounds z hz).2.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg z) hz_lt.le hp.le) hC₁_pos.le)
    have hA_log : 0 ≤ A * Real.log (‖z‖ / (2 * R)) := mul_nonneg hA_pos.le hlog_nn
    dsimp [V, K₁]; linarith
  let S : ℂ → ℝ := fun z ↦
    if ‖z‖ ≤ (5 / 4 : ℝ) * R then K₁ else if ‖z‖ < 2 * R then min (V z) K₁ else V z
  have hS_super : TauCeti.SubharmonicOn (-S) W := by
    refine TauCeti.subharmonicOn_of_locally_subharmonicOn fun z hz ↦ ?_
    by_cases h1 : ‖z‖ < (3 / 2 : ℝ) * R
    · refine ⟨{w : ℂ | ‖w‖ < (3 / 2 : ℝ) * R}, isOpen_lt continuous_norm continuous_const, h1, ?_⟩
      refine (harmonicOnNhd_const (-K₁)).subharmonicOn.congr
        (hW_open.inter (isOpen_lt continuous_norm continuous_const)) fun w hw ↦ ?_
      have hw_lt : ‖w‖ < (3 / 2 : ℝ) * R := hw.2
      simp only [Pi.neg_apply, S]
      split_ifs with h54 h2
      · rfl
      · have hwU : w ∈ U := ⟨hw.1, by change R < ‖w‖; linarith [not_le.mp h54, hR_pos]⟩
        rw [min_eq_right (hV_gt_K₁ w hwU hw_lt).le]
      · exfalso; linarith [hw_lt, not_lt.mp h2, hR_pos]
    · by_cases h2 : ‖z‖ < R₂
      · let O₂ : Set ℂ := {w : ℂ | R < ‖w‖ ∧ ‖w‖ < R₂}
        have hO₂_open : IsOpen O₂ :=
          (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
        have hWO₂_sub : W ∩ O₂ ⊆ U := fun w hw ↦ ⟨hw.1, hw.2.1⟩
        refine ⟨O₂, hO₂_open, ⟨by linarith [not_lt.mp h1, hR_pos], h2⟩, ?_⟩
        have hsup : TauCeti.SubharmonicOn ((-V) ⊔ fun _ ↦ -K₁) (W ∩ O₂) :=
          ((hV_harm.mono hWO₂_sub).neg.subharmonicOn).sup
            (harmonicOnNhd_const (-K₁)).subharmonicOn (hW_open.inter hO₂_open)
        refine hsup.congr (hW_open.inter hO₂_open) fun w hw ↦ ?_
        have hwU : w ∈ U := hWO₂_sub hw
        have hw_lt_R₂ : ‖w‖ < R₂ := hw.2.2
        simp only [Pi.neg_apply, Pi.sup_apply, S]
        change -(if ‖w‖ ≤ (5 / 4 : ℝ) * R then K₁ else if ‖w‖ < 2 * R then min (V w) K₁ else V w) =
          max (-V w) (-K₁)
        split_ifs with h54 h2R
        · rw [max_eq_right (neg_le_neg (hV_gt_K₁ w hwU (by linarith [hR_pos])).le)]
        · exact (max_neg_neg (a := V w) (b := K₁)).symm
        · rw [max_eq_left (neg_le_neg (hV_lt_K₁ w hwU (not_lt.mp h2R) hw_lt_R₂).le)]
      · let O₃ : Set ℂ := {w : ℂ | 2 * R < ‖w‖}
        have hO₃_open : IsOpen O₃ := isOpen_lt continuous_const continuous_norm
        have hWO₃_sub : W ∩ O₃ ⊆ U := fun w hw ↦ by
          have hw2 : 2 * R < ‖w‖ := hw.2
          exact ⟨hw.1, by change R < ‖w‖; linarith [hR_pos]⟩
        have hzO₃ : z ∈ O₃ := by change 2 * R < ‖z‖; linarith [not_lt.mp h2, hR₂_gt]
        refine ⟨O₃, hO₃_open, hzO₃, ?_⟩
        refine ((hV_harm.mono hWO₃_sub).neg.subharmonicOn).congr
          (hW_open.inter hO₃_open) fun w hw ↦ ?_
        have hw2 : 2 * R < ‖w‖ := hw.2
        have h54 : ¬ ‖w‖ ≤ (5 / 4 : ℝ) * R := by linarith [hR_pos]
        have h2R : ¬ ‖w‖ < 2 * R := by linarith
        simp only [Pi.neg_apply, S, h54, h2R, ↓reduceIte]
  have hS_ge : ∀ z ∈ W, ‖z‖ ^ p ≤ S z := fun z hz ↦ by
    have hK₁_ge : (2 * R) ^ p ≤ K₁ := by
      have h1 : 0 ≤ 2 * C₁ * (2 * R) ^ p := by positivity
      dsimp [K₁]; linarith
    dsimp [S]
    split_ifs with h54 h2R
    · exact (Real.rpow_le_rpow (norm_nonneg z) (by linarith [hR_pos]) hp.le).trans hK₁_ge
    · have hzU : z ∈ U := ⟨hz, by change R < ‖z‖; linarith [not_le.mp h54, hR_pos]⟩
      exact le_min (hV_ge z hzU)
        ((Real.rpow_le_rpow (norm_nonneg z) h2R.le hp.le).trans hK₁_ge)
    · have hzU : z ∈ U := ⟨hz, by change R < ‖z‖; linarith [not_lt.mp h2R, hR_pos]⟩
      exact hV_ge z hzU
  exact inDomainHardySpace_of_exists_superharmonicMajorant hp hW_open hW_sc hW_ne_univ
    hS_super hS_ge

end Sufficiency

/-! ### Section 4: Necessity of Hansen's Condition -/

section Necessity

private lemma isCompact_unitCircleArcCore {W : Set ℂ} {α : ℝ} (hα : 0 < α) :
    let K : Set ℂ := {z : ℂ | ‖z‖ = 1 ∧ ∃ φ : ℝ, z = circleMap 0 1 φ ∧
      Ioo (φ - α / 3) (φ + α / 3) ⊆ circleAngleSet 1 W}
    IsCompact K ∧ K ⊆ W := by
  intro K
  have hKW : K ⊆ W := fun z ⟨_, φ, hz, hsub⟩ ↦ by
    have hmem : φ ∈ circleAngleSet 1 W := hsub ⟨by linarith, by linarith⟩
    rw [mem_circleAngleSet_iff] at hmem
    rwa [hz]
  have hK_sub : K ⊆ sphere (0 : ℂ) 1 := fun z hz ↦ mem_sphere_zero_iff_norm.mpr hz.1
  have hK_closed : IsClosed K := by
    refine IsSeqClosed.isClosed fun seq z₀ hseq htend ↦ ?_
    have hz₀_norm : ‖z₀‖ = 1 :=
      tendsto_nhds_unique (htend.norm) (by
        have hconst : (fun n ↦ ‖seq n‖) = fun _ ↦ (1 : ℝ) := funext fun n ↦ (hseq n).1
        rw [hconst]; exact tendsto_const_nhds)
    have hz₀_ne : z₀ ≠ 0 := by intro h; simp [h] at hz₀_norm
    let φ : ℝ := z₀.arg
    have hz₀_cm : z₀ = circleMap 0 1 φ := by
      rw [circleMap, zero_add, Complex.ofReal_one, one_mul]
      have h := Complex.norm_mul_exp_arg_mul_I z₀
      rw [hz₀_norm, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hdiv_tend : Tendsto (fun n ↦ seq n / z₀) atTop (𝓝 (1 : ℂ)) := by
      simpa [div_self hz₀_ne] using htend.div_const z₀
    have hδ_tend : Tendsto (fun n ↦ (seq n / z₀).arg) atTop (𝓝 (0 : ℝ)) := by
      have h1 : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
      have hc : Tendsto (Complex.arg ∘ fun n ↦ seq n / z₀) atTop (𝓝 (0 : ℝ)) := by
        simpa [Complex.arg_one] using (Complex.continuousAt_arg h1).tendsto.comp hdiv_tend
      exact hc
    refine ⟨hz₀_norm, φ, hz₀_cm, fun θ hθ ↦ ?_⟩
    let ε : ℝ := min (θ - (φ - α / 3)) ((φ + α / 3) - θ)
    have hε : 0 < ε := lt_min (by linarith [hθ.1]) (by linarith [hθ.2])
    have hev : ∀ᶠ n in atTop, |(seq n / z₀).arg| < ε := by
      simpa [Metric.ball, Real.dist_eq] using hδ_tend.eventually (Metric.ball_mem_nhds 0 hε)
    obtain ⟨n, hn⟩ := hev.exists
    let φn : ℝ := φ + (seq n / z₀).arg
    have hseq_cm : seq n = circleMap 0 1 φn := by
      have hnorm_div : ‖seq n / z₀‖ = 1 := by rw [norm_div, (hseq n).1, hz₀_norm, div_one]
      have hdiv_exp : Complex.exp (((seq n / z₀).arg : ℂ) * I) = seq n / z₀ := by
        have h := Complex.norm_mul_exp_arg_mul_I (seq n / z₀)
        rwa [hnorm_div, Complex.ofReal_one, one_mul] at h
      rw [circleMap, zero_add, Complex.ofReal_one, one_mul]
      dsimp [φn]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, hdiv_exp]
      have hφ_exp : Complex.exp ((φ : ℂ) * I) = z₀ := by
        simpa [circleMap] using hz₀_cm.symm
      rw [hφ_exp, mul_div_cancel₀ _ hz₀_ne]
    obtain ⟨_, ψn, hψn_cm, hψn_sub⟩ := hseq n
    have hexp_eq : Complex.exp ((φn : ℂ) * I) = Complex.exp ((ψn : ℂ) * I) := by
      have h := hseq_cm.symm.trans hψn_cm
      simpa [circleMap] using h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hφn_eq : φn = ψn + (k : ℝ) * (2 * π) := by
      simpa [mul_assoc] using congrArg Complex.im hk
    have hθ_in : θ ∈ Ioo (φn - α / 3) (φn + α / 3) := by
      have hlo : -ε < (seq n / z₀).arg := (abs_lt.mp hn).1
      have hhi : (seq n / z₀).arg < ε := (abs_lt.mp hn).2
      have h1 : ε ≤ θ - (φ - α / 3) := min_le_left _ _
      have h2 : ε ≤ (φ + α / 3) - θ := min_le_right _ _
      dsimp [φn]; exact ⟨by linarith, by linarith⟩
    have hshift : θ - (k : ℝ) * (2 * π) ∈ Ioo (ψn - α / 3) (ψn + α / 3) := by
      rw [hφn_eq] at hθ_in; exact ⟨by linarith [hθ_in.1], by linarith [hθ_in.2]⟩
    have hmem := hψn_sub hshift
    have hper := (circleAngleSet_add_int_mul_two_pi 1 W (θ - (k : ℝ) * (2 * π)) k).mpr hmem
    rwa [sub_add_cancel] at hper
  exact ⟨(isCompact_sphere (0 : ℂ) 1).of_isClosed_subset hK_closed hK_sub, hKW⟩

private lemma hansenBarrier_eq {R σ p' b θ_R : ℝ} (hR : 0 < R) (hσ : |σ| < π / 2) (w : ℂ) :
    let lam : ℂ := ((p' * Real.cos σ : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * I)
    let θ' : ℝ := θ_R - b * Real.tan σ
    let ζ : ℂ := lam * (w - (b : ℂ) - (θ' : ℂ) * I)
    let Δ : ℝ := w.im + w.re * Real.tan σ - θ_R
    let φ : ℝ := p' * Δ * (Real.cos σ) ^ 2
    (-(((R * Real.exp b) ^ p' : ℝ) : ℂ) * Complex.exp ζ * ζ).re =
      (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
        (Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) + φ * Real.sin φ) := by
  intro lam θ' ζ Δ φ
  have hcos : 0 < Real.cos σ := cos_pos_of_abs_lt_pi_div_two hσ
  have hζ_re : ζ.re = p' * (w.re - b) - p' * Δ * Real.sin σ * Real.cos σ := by
    have h1 : ζ.re = p' * Real.cos σ *
        (Real.cos σ * (w.re - b) - Real.sin σ * (w.im - θ')) := by
      simp only [ζ, lam, Complex.exp_ofReal_mul_I, mul_re, mul_im, ofReal_re, ofReal_im,
        sub_re, sub_im, add_re, add_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero,
        add_zero]
      ring
    rw [h1]
    simp only [Δ, θ', Real.tan_eq_sin_div_cos σ]
    field_simp [hcos.ne']
    have htrig : p' * (w.re - b) * ((Real.sin σ) ^ 2 + (Real.cos σ) ^ 2) = p' * (w.re - b) := by
      rw [Real.sin_sq_add_cos_sq σ, mul_one]
    linarith [htrig]
  have hζ_im : ζ.im = φ := by
    have h1 : ζ.im = p' * Real.cos σ *
        (Real.cos σ * (w.im - θ') + Real.sin σ * (w.re - b)) := by
      simp only [ζ, lam, Complex.exp_ofReal_mul_I, mul_re, mul_im, ofReal_re, ofReal_im,
        sub_re, sub_im, add_re, add_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero,
        add_zero]
      ring
    rw [h1]
    simp only [φ, Δ, θ', Real.tan_eq_sin_div_cos σ]
    field_simp [hcos.ne']; ring
  have hexp_re : (Complex.exp ζ * ζ).re =
      Real.exp ζ.re * (Real.cos φ * ζ.re - Real.sin φ * φ) := by
    rw [mul_re, Complex.exp_re, Complex.exp_im, hζ_im]; ring
  have hpow : (R * Real.exp b) ^ p' * Real.exp ζ.re =
      (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) := by
    calc (R * Real.exp b) ^ p' * Real.exp ζ.re
      _ = R ^ p' * (Real.exp (b * p') * Real.exp ζ.re) := by
          rw [Real.mul_rpow hR.le (Real.exp_pos b).le, ← Real.exp_mul, mul_assoc]
      _ = R ^ p' * Real.exp (b * p' + ζ.re) := by rw [← Real.exp_add]
      _ = R ^ p' * Real.exp (w.re * p' + -p' * Δ * Real.sin σ * Real.cos σ) := by
          rw [hζ_re]; congr 2; ring
      _ = R ^ p' * (Real.exp (w.re * p') * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ)) := by
          rw [Real.exp_add]
      _ = (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) := by
          rw [Real.mul_rpow hR.le (Real.exp_pos w.re).le, ← Real.exp_mul]; ring
  have hLHS : (-(((R * Real.exp b) ^ p' : ℝ) : ℂ) * Complex.exp ζ * ζ).re =
      -((R * Real.exp b) ^ p' * (Complex.exp ζ * ζ).re) := by
    rw [mul_assoc, neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rw [hLHS, hexp_re]
  calc -((R * Real.exp b) ^ p' * (Real.exp ζ.re * (Real.cos φ * ζ.re - Real.sin φ * φ)))
    _ = ((R * Real.exp b) ^ p' * Real.exp ζ.re) * (Real.cos φ * (-ζ.re) + φ * Real.sin φ) := by
        ring
    _ = (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
          (Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) +
            φ * Real.sin φ) := by
        rw [hpow, hζ_re]; ring

private lemma hansenBarrier_le_on_parallelogram {W : Set ℂ} {σ α α' p₀ R θ_R M₁ a : ℝ}
    {u : ℂ → ℝ} (hσ : |σ| < π / 2) (hW_spi : IsSpirallike W 0 σ)
    (hα_pos : 0 < α) (hα_le : α ≤ 2 * π) (hα' : α' ∈ Ioo 0 α)
    (hp₀_eq : p₀ = π / (α * (Real.cos σ) ^ 2))
    (hR : 2 * Real.exp 1 < R) (ha : a < Real.log (1 / R))
    (hIoo_sub : Ioo (θ_R - α / 2) (θ_R + α / 2) ⊆ circleAngleSet R W)
    (hu_harm : HarmonicOnNhd u W) (hu_ge : ∀ w ∈ W, ‖w‖ ^ p₀ ≤ u w)
    (hM₁ : ∀ z : ℂ, ‖z‖ = 1 → (∃ φ : ℝ, z = circleMap 0 1 φ ∧
      Ioo (φ - α / 3) (φ + α / 3) ⊆ circleAngleSet 1 W) → u z ≤ M₁) :
    let p' : ℝ := π / (α' * (Real.cos σ) ^ 2)
    let C : ℝ := Real.exp (p' * π) * (p' * π + π / 2)
    let eps : ℝ := Real.exp (p' * π) * (R * Real.exp a) ^ p' *
      (p' * (-1 - a) + p' * π + π / 2)
    p' * (Real.log R - 1) ≤ eps + C * (R * Real.exp (-1)) ^ (p' - p₀) * M₁ := by
  intro p' C eps
  have hcos : 0 < Real.cos σ := cos_pos_of_abs_lt_pi_div_two hσ
  have hα'_pos : 0 < α' := hα'.1
  have hR_pos : 0 < R := by linarith [Real.exp_pos 1]
  have hR_gt_e : Real.exp 1 < R := by linarith [Real.exp_pos 1]
  have hlogR_gt : 1 < Real.log R := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hR_gt_e
  have hlog1R_lt : Real.log (1 / R) < -1 := by
    rw [one_div, Real.log_inv]; linarith
  have hp'_pos : 0 < p' := by dsimp [p']; positivity
  have hp₀_pos : 0 < p₀ := by rw [hp₀_eq]; positivity
  have hp'_gt_p₀ : p₀ < p' := by
    rw [hp₀_eq]; dsimp [p']
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity)
      (mul_lt_mul_of_pos_right hα'.2 (sq_pos_of_pos hcos))
  have hp'_id : p' * (α' / 2) * (Real.cos σ) ^ 2 = π / 2 := by
    dsimp [p']; field_simp [hα'_pos.ne', hcos.ne']
  let b : ℝ := -1
  let P : Set ℂ := {w : ℂ | a < w.re ∧ w.re < b ∧ |w.im + w.re * Real.tan σ - θ_R| < α' / 2}
  let P_cl : Set ℂ := {w : ℂ | a ≤ w.re ∧ w.re ≤ b ∧ |w.im + w.re * Real.tan σ - θ_R| ≤ α' / 2}
  let P_big : Set ℂ := {w : ℂ | w.re < 0 ∧ |w.im + w.re * Real.tan σ - θ_R| < α / 2}
  have hcont_lin : Continuous (fun w : ℂ ↦ |w.im + w.re * Real.tan σ - θ_R|) :=
    ((Complex.continuous_im.add (Complex.continuous_re.mul continuous_const)).sub
      continuous_const).abs
  have hP_open : IsOpen P :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt hcont_lin continuous_const))
  have hP_cl_closed : IsClosed P_cl :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le hcont_lin continuous_const))
  have hP_big_open : IsOpen P_big :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt hcont_lin continuous_const)
  have hcl_sub : closure P ⊆ P_cl :=
    closure_minimal (fun w ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3.le⟩) hP_cl_closed
  have hP_cl_big : P_cl ⊆ P_big := fun w ⟨_, h2, h3⟩ ↦
    ⟨by linarith, h3.trans_lt (by linarith [hα'.2])⟩
  have hP_bdd : Bornology.IsBounded P := by
    rw [isBounded_iff_forall_norm_le]
    let M_re : ℝ := max |a| |b|
    let M_im : ℝ := α' / 2 + M_re * |Real.tan σ| + |θ_R|
    refine ⟨M_re + M_im, fun w hw ↦ ?_⟩
    have hre : |w.re| ≤ M_re := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hw.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hw.2.1]⟩
    have him : |w.im| ≤ M_im := by
      have htri : |w.im| ≤ |w.im + w.re * Real.tan σ - θ_R| + |w.re * Real.tan σ| + |θ_R| := by
        have h1 : w.im = (w.im + w.re * Real.tan σ - θ_R) + (-w.re * Real.tan σ) + θ_R := by ring
        calc |w.im|
          _ = |(w.im + w.re * Real.tan σ - θ_R) + (-w.re * Real.tan σ) + θ_R| := congrArg abs h1
          _ ≤ |(w.im + w.re * Real.tan σ - θ_R) + (-w.re * Real.tan σ)| + |θ_R| := abs_add_le _ _
          _ ≤ |w.im + w.re * Real.tan σ - θ_R| + |-w.re * Real.tan σ| + |θ_R| := by
              linarith [abs_add_le (w.im + w.re * Real.tan σ - θ_R) (-w.re * Real.tan σ)]
          _ = |w.im + w.re * Real.tan σ - θ_R| + |w.re * Real.tan σ| + |θ_R| := by
              rw [neg_mul, abs_neg]
      have hmul : |w.re * Real.tan σ| ≤ M_re * |Real.tan σ| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hre (abs_nonneg _)
      dsimp [M_im]; linarith [hw.2.2]
    exact (Complex.norm_le_abs_re_add_abs_im w).trans (add_le_add hre him)
  let E : ℂ → ℂ := fun w ↦ (R : ℂ) * Complex.exp w
  have hE_maps : MapsTo E P_big W := fun w hw ↦ by
    let r₁ : ℝ := R * Real.exp w.re
    have hr₁_pos : 0 < r₁ := mul_pos hR_pos (Real.exp_pos w.re)
    have hr₁_le : r₁ ≤ R := by
      have hexp : Real.exp w.re ≤ 1 := Real.exp_le_one_iff.mpr hw.1.le
      dsimp [r₁]; nlinarith
    have hθ : w.im + w.re * Real.tan σ ∈ circleAngleSet R W :=
      hIoo_sub ⟨by linarith [(abs_lt.mp hw.2).1], by linarith [(abs_lt.mp hw.2).2]⟩
    have hmem := mem_circleAngleSet_of_isSpirallike hσ hW_spi hr₁_pos hr₁_le hθ
    have hlog : Real.log (r₁ / R) = w.re := by
      dsimp [r₁]; rw [mul_div_cancel_left₀ _ hR_pos.ne', Real.log_exp]
    have hangle : (w.im + w.re * Real.tan σ) -
        Real.log (r₁ / R) / Real.cos σ * Real.sin σ = w.im := by
      rw [hlog, Real.tan_eq_sin_div_cos σ]; ring
    rw [hangle, mem_circleAngleSet_iff] at hmem
    have hEw : E w = circleMap 0 r₁ w.im := by
      dsimp [E, r₁]; rw [circleMap, zero_add]
      conv_lhs => rw [← Complex.re_add_im w, Complex.exp_add, ← Complex.ofReal_exp]
      push_cast; ring
    rwa [hEw]
  have hE_diff : DifferentiableOn ℂ E P_big :=
    (differentiable_const (R : ℂ) |>.mul Complex.differentiable_exp).differentiableOn
  let U : ℂ → ℝ := u ∘ E
  have hU_harm_big : HarmonicOnNhd U P_big :=
    harmonicOnNhd_comp_differentiableOn hP_big_open hE_diff hE_maps hu_harm
  have hU_harm : HarmonicOnNhd U P :=
    hU_harm_big.mono (subset_closure.trans (hcl_sub.trans hP_cl_big))
  have hU_cont : ContinuousOn U (closure P) :=
    hU_harm_big.continuousOn.mono (hcl_sub.trans hP_cl_big)
  let lam : ℂ := ((p' * Real.cos σ : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * I)
  let θ' : ℝ := θ_R - b * Real.tan σ
  let g : ℂ → ℂ := fun w ↦
    -(((R * Real.exp b) ^ p' : ℝ) : ℂ) *
      Complex.exp (lam * (w - (b : ℂ) - (θ' : ℂ) * I)) *
      (lam * (w - (b : ℂ) - (θ' : ℂ) * I))
  let H : ℂ → ℝ := fun w ↦ (g w).re
  have hH_harm : HarmonicOnNhd H Set.univ := fun w _ ↦ by
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ lam * (z - (b : ℂ) - (θ' : ℂ) * I)) w :=
      analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).sub analyticAt_const)
    have hg_an : AnalyticAt ℂ g w :=
      (analyticAt_const.mul ((analyticAt_cexp (z := _)).comp hlin)).mul hlin
    exact hg_an.harmonicAt_re
  let Kcoeff : ℝ := C * (R * Real.exp b) ^ (p' - p₀)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have hKcoeff_nn : 0 ≤ Kcoeff := by dsimp [Kcoeff]; positivity
  have heps_nn : 0 ≤ eps := by
    have hba : 0 ≤ -1 - a := by linarith
    dsimp [eps]; positivity
  let Rhs : ℂ → ℝ := (fun _ ↦ eps) + Kcoeff • U
  have hRhs_harm : HarmonicOnNhd Rhs P := (harmonicOnNhd_const eps).add (hU_harm.const_smul)
  have hRhs_cont : ContinuousOn Rhs (closure P) :=
    continuousOn_const.add (continuousOn_const.mul hU_cont)
  have hfr_le : ∀ w ∈ frontier P, H w ≤ Rhs w := fun w hw ↦ by
    have hw_cl : w ∈ P_cl := hcl_sub hw.1
    have hw_notP : w ∉ P := by simpa [hP_open.interior_eq] using hw.2
    have hw_big : w ∈ P_big := hP_cl_big hw_cl
    have hUw_ge : (R * Real.exp w.re) ^ p₀ ≤ U w := by
      have hEn : ‖E w‖ = R * Real.exp w.re := by
        dsimp [E]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Complex.norm_exp]
      simpa [U, hEn] using hu_ge (E w) (hE_maps hw_big)
    have hUw_nn : 0 ≤ U w := (Real.rpow_nonneg (by positivity) p₀).trans hUw_ge
    let Δ : ℝ := w.im + w.re * Real.tan σ - θ_R
    let φ : ℝ := p' * Δ * (Real.cos σ) ^ 2
    have hHw_eq : H w = (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
        (Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) + φ * Real.sin φ) :=
      hansenBarrier_eq hR_pos hσ w
    have hΔ_le : |Δ| ≤ α' / 2 := hw_cl.2.2
    have hΔ_pi : |Δ| ≤ π := hΔ_le.trans (by linarith [hα'.2])
    have hφ_le : |φ| ≤ π / 2 := by
      dsimp [φ]
      rw [abs_mul, abs_mul, abs_of_pos hp'_pos, abs_of_nonneg (sq_nonneg (Real.cos σ))]
      have h1 := mul_le_mul_of_nonneg_left hΔ_le hp'_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.cos σ))
      linarith [hp'_id]
    have hcos_nn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hφ_le)
    have hcos_le : Real.cos φ ≤ 1 := Real.cos_le_one φ
    have hφsin_le : φ * Real.sin φ ≤ π / 2 := by
      calc φ * Real.sin φ ≤ |φ * Real.sin φ| := le_abs_self _
        _ = |φ| * |Real.sin φ| := abs_mul _ _
        _ ≤ (π / 2) * 1 := mul_le_mul hφ_le (Real.abs_sin_le_one φ) (abs_nonneg _) (by positivity)
        _ = π / 2 := mul_one _
    have hcross_abs : |p' * Δ * Real.sin σ * Real.cos σ| ≤ p' * π := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hp'_pos]
      calc p' * |Δ| * |Real.sin σ| * |Real.cos σ|
        _ ≤ p' * π * 1 * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΔ_pi hp'_pos.le)
            (Real.abs_sin_le_one σ) (abs_nonneg _) (by positivity))
            (Real.abs_cos_le_one σ) (abs_nonneg _) (by positivity)
        _ = p' * π := by ring
    have hexp_le : Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) ≤ Real.exp (p' * π) :=
      Real.exp_le_exp.mpr (by linarith [(abs_le.mp hcross_abs).1])
    have hcross_le : p' * Δ * Real.sin σ * Real.cos σ ≤ p' * π := (abs_le.mp hcross_abs).2
    have hcase : w.re = a ∨ w.re = b ∨ |Δ| = α' / 2 := by
      rcases hw_cl.1.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · rcases hw_cl.2.1.eq_or_lt with h2 | h2
        · exact Or.inr (Or.inl h2)
        · rcases hw_cl.2.2.eq_or_lt with h3 | h3
          · exact Or.inr (Or.inr h3)
          · exact (hw_notP ⟨h1, h2, h3⟩).elim
    have hRhs_eq : Rhs w = eps + Kcoeff * U w := by simp [Rhs]
    rw [hRhs_eq, hHw_eq]
    rcases hcase with hwa | hwb | hwΔ
    · have hbr : Real.cos φ * (p' * (b - a) + p' * Δ * Real.sin σ * Real.cos σ) +
          φ * Real.sin φ ≤ p' * (-1 - a) + p' * π + π / 2 := by
        have hY_nn : 0 ≤ p' * (-1 - a) + p' * π := by
          have : 0 ≤ -1 - a := by linarith
          positivity
        have h1 : Real.cos φ * (p' * (b - a) + p' * Δ * Real.sin σ * Real.cos σ) ≤
            p' * (-1 - a) + p' * π := by
          calc Real.cos φ * (p' * (b - a) + p' * Δ * Real.sin σ * Real.cos σ)
            _ ≤ Real.cos φ * (p' * (-1 - a) + p' * π) :=
              mul_le_mul_of_nonneg_left (by dsimp [b]; linarith) hcos_nn
            _ ≤ 1 * (p' * (-1 - a) + p' * π) := mul_le_mul_of_nonneg_right hcos_le hY_nn
            _ = p' * (-1 - a) + p' * π := one_mul _
        linarith
      have hterm_le : (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
          (Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) +
            φ * Real.sin φ) ≤ eps := by
        rw [hwa]
        have hpos_fac : 0 ≤ (R * Real.exp a) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) :=
          by positivity
        have hY2_nn : 0 ≤ p' * (-1 - a) + p' * π + π / 2 := by
          have : 0 ≤ -1 - a := by linarith
          positivity
        calc (R * Real.exp a) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
              (Real.cos φ * (p' * (b - a) + p' * Δ * Real.sin σ * Real.cos σ) + φ * Real.sin φ)
          _ ≤ (R * Real.exp a) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
              (p' * (-1 - a) + p' * π + π / 2) := mul_le_mul_of_nonneg_left hbr hpos_fac
          _ ≤ (R * Real.exp a) ^ p' * Real.exp (p' * π) *
              (p' * (-1 - a) + p' * π + π / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hY2_nn
          _ = eps := by dsimp [eps]; ring
      linarith [mul_nonneg hKcoeff_nn hUw_nn]
    · have hbr : Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) +
          φ * Real.sin φ ≤ p' * π + π / 2 := by
        have h1 : Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) ≤ p' * π := by
          rw [hwb, sub_self, mul_zero, zero_add]
          calc Real.cos φ * (p' * Δ * Real.sin σ * Real.cos σ)
            _ ≤ Real.cos φ * (p' * π) := mul_le_mul_of_nonneg_left hcross_le hcos_nn
            _ ≤ 1 * (p' * π) := mul_le_mul_of_nonneg_right hcos_le (by positivity)
            _ = p' * π := one_mul _
        linarith
      have hpow_split : (R * Real.exp b) ^ p' =
          (R * Real.exp b) ^ (p' - p₀) * (R * Real.exp b) ^ p₀ := by
        rw [← Real.rpow_add (mul_pos hR_pos (Real.exp_pos b)), sub_add_cancel]
      have hterm_le : (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
          (Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) +
            φ * Real.sin φ) ≤ Kcoeff * U w := by
        calc (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
              (Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) + φ * Real.sin φ)
          _ ≤ (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
              (p' * π + π / 2) := mul_le_mul_of_nonneg_left hbr (by positivity)
          _ ≤ (R * Real.exp w.re) ^ p' * Real.exp (p' * π) * (p' * π + π / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
          _ = C * (R * Real.exp b) ^ p' := by rw [hwb]; dsimp [C]; ring
          _ = Kcoeff * (R * Real.exp b) ^ p₀ := by rw [hpow_split]; dsimp [Kcoeff]; ring
          _ ≤ Kcoeff * U w := mul_le_mul_of_nonneg_left (hwb ▸ hUw_ge) hKcoeff_nn
      linarith
    · have hcos_zero : Real.cos φ = 0 := by
        have hφ_abs : |φ| = π / 2 := by
          dsimp [φ]
          rw [abs_mul, abs_mul, abs_of_pos hp'_pos, abs_of_nonneg (sq_nonneg (Real.cos σ)),
            hwΔ, hp'_id]
        rcases eq_or_eq_neg_of_abs_eq hφ_abs with h | h
        · rw [h, Real.cos_pi_div_two]
        · rw [h, Real.cos_neg, Real.cos_pi_div_two]
      have hbr : Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) +
          φ * Real.sin φ ≤ p' * π + π / 2 := by
        rw [hcos_zero, zero_mul, zero_add]
        linarith [hφsin_le, mul_pos hp'_pos Real.pi_pos]
      have hpow_split : (R * Real.exp w.re) ^ p' =
          (R * Real.exp w.re) ^ (p' - p₀) * (R * Real.exp w.re) ^ p₀ := by
        rw [← Real.rpow_add (mul_pos hR_pos (Real.exp_pos w.re)), sub_add_cancel]
      have hpow_le : (R * Real.exp w.re) ^ (p' - p₀) ≤ (R * Real.exp b) ^ (p' - p₀) :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw_cl.2.1) hR_pos.le) (by linarith)
      have hterm_le : (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
          (Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) +
            φ * Real.sin φ) ≤ Kcoeff * U w := by
        calc (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
              (Real.cos φ * (p' * (b - w.re) + p' * Δ * Real.sin σ * Real.cos σ) + φ * Real.sin φ)
          _ ≤ (R * Real.exp w.re) ^ p' * Real.exp (-p' * Δ * Real.sin σ * Real.cos σ) *
              (p' * π + π / 2) := mul_le_mul_of_nonneg_left hbr (by positivity)
          _ ≤ (R * Real.exp w.re) ^ p' * Real.exp (p' * π) * (p' * π + π / 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
          _ = C * ((R * Real.exp w.re) ^ (p' - p₀) * (R * Real.exp w.re) ^ p₀) := by
              rw [hpow_split]; dsimp [C]; ring
          _ ≤ C * ((R * Real.exp b) ^ (p' - p₀) * U w) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hpow_le hUw_ge (by positivity) (by positivity)) hC_nn
          _ = Kcoeff * U w := by dsimp [Kcoeff]; ring
      linarith
  have hmax := ((hH_harm.mono (subset_univ P)).subharmonicOn).le_of_le_frontier hP_open hP_bdd
    (hH_harm.continuousOn.mono (subset_univ _)) hRhs_harm hRhs_cont hfr_le
  let φ₁ : ℝ := θ_R - Real.log (1 / R) * Real.tan σ
  let w₁ : ℂ := (Real.log (1 / R) : ℂ) + (φ₁ : ℂ) * I
  have hw₁_re : w₁.re = Real.log (1 / R) := by simp [w₁]
  have hw₁_im : w₁.im = φ₁ := by simp [w₁]
  have hw₁_Δ : w₁.im + w₁.re * Real.tan σ - θ_R = 0 := by rw [hw₁_re, hw₁_im]; dsimp [φ₁]; ring
  have hw₁_mem : w₁ ∈ P := ⟨by rwa [hw₁_re], by rw [hw₁_re]; exact hlog1R_lt, by
    rw [hw₁_Δ, abs_zero]; linarith [hα'.1]⟩
  have hHw₁ : H w₁ = p' * (Real.log R - 1) := by
    have h1 := hansenBarrier_eq (R := R) (σ := σ) (p' := p') (b := b) (θ_R := θ_R) hR_pos hσ w₁
    change H w₁ = _ at h1
    rw [h1, hw₁_Δ, hw₁_re, Real.exp_log (one_div_pos.mpr hR_pos),
      mul_one_div_cancel hR_pos.ne', Real.one_rpow, one_mul]
    have hbm : b - Real.log (1 / R) = Real.log R - 1 := by
      dsimp [b]; rw [one_div, Real.log_inv]; ring
    rw [hbm]
    simp
  have hEw₁_norm : ‖E w₁‖ = 1 := by
    dsimp [E]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Complex.norm_exp,
      hw₁_re, Real.exp_log (one_div_pos.mpr hR_pos), mul_one_div_cancel hR_pos.ne']
  have hEw₁_cm : E w₁ = circleMap 0 1 φ₁ := by
    dsimp [E]; rw [circleMap, zero_add, Complex.ofReal_one, one_mul]
    conv_lhs => rw [← Complex.re_add_im w₁, hw₁_re, hw₁_im, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (one_div_pos.mpr hR_pos)]
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    push_cast; field_simp [hRne]
  have hEw₁_arc : Ioo (φ₁ - α / 3) (φ₁ + α / 3) ⊆ circleAngleSet 1 W := fun ψ hψ ↦ by
    let θ : ℝ := ψ + Real.log (1 / R) * Real.tan σ
    have hθ_mem : θ ∈ circleAngleSet R W := hIoo_sub ⟨by
      dsimp [θ, φ₁] at hψ ⊢; linarith [hψ.1], by dsimp [θ, φ₁] at hψ ⊢; linarith [hψ.2]⟩
    have hR1 : (1 : ℝ) ≤ R := by
      have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      linarith [hR_gt_e]
    have hmem := mem_circleAngleSet_of_isSpirallike hσ hW_spi zero_lt_one hR1 hθ_mem
    have hangle : θ - Real.log (1 / R) / Real.cos σ * Real.sin σ = ψ := by
      dsimp [θ]; rw [Real.tan_eq_sin_div_cos σ]; ring
    rwa [hangle] at hmem
  have hUw₁_le : U w₁ ≤ M₁ := hM₁ (E w₁) hEw₁_norm ⟨φ₁, hEw₁_cm, hEw₁_arc⟩
  have hpt := hmax w₁ (subset_closure hw₁_mem)
  have hRhs₁ : Rhs w₁ = eps + Kcoeff * U w₁ := by simp [Rhs]
  rw [hHw₁, hRhs₁] at hpt
  have hmul_le : Kcoeff * U w₁ ≤ Kcoeff * M₁ := mul_le_mul_of_nonneg_left hUw₁_le hKcoeff_nn
  dsimp [Kcoeff, b] at hpt hmul_le
  linarith

private lemma tendsto_hansenTail_zero {p' R : ℝ} (hp' : 0 < p') (hR : 0 < R) :
    Tendsto (fun t : ℝ ↦ Real.exp (p' * π) * (R * Real.exp (-t)) ^ p' *
      (p' * (-1 - (-t)) + p' * π + π / 2)) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun t : ℝ ↦ (p' * t) ^ 1 * Real.exp (-(p' * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Filter.Tendsto.const_mul_atTop hp' tendsto_id)
  have ht0 : Tendsto (fun t : ℝ ↦ Real.exp (-(p' * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hp' tendsto_id))
  let c₀ : ℝ := Real.exp (p' * π) * R ^ p'
  let d₀ : ℝ := p' * π + π / 2 - p'
  have hcomb : Tendsto (fun t : ℝ ↦
      c₀ * ((p' * t) ^ 1 * Real.exp (-(p' * t)) + d₀ * Real.exp (-(p' * t)))) atTop (𝓝 0) := by
    simpa using (ht1.add (ht0.const_mul d₀)).const_mul c₀
  refine hcomb.congr fun t ↦ ?_
  rw [Real.mul_rpow hR.le (Real.exp_pos (-t)).le, ← Real.exp_mul, pow_one]
  have hneg : -t * p' = -(p' * t) := by ring
  rw [hneg]; dsimp [c₀, d₀]; ring

private lemma mul_asymptoticArcMeasure_lt_pi_of_inDomainHardySpace {W : Set ℂ} {σ p : ℝ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < π / 2) (hW_spi : IsSpirallike W 0 σ) (hp : 0 < p)
    (hWp : InDomainHardySpace p W) :
    p * asymptoticArcMeasure W * (Real.cos σ) ^ 2 < π := by
  set α : ℝ := asymptoticArcMeasure W
  have hα_nn : 0 ≤ α := asymptoticArcMeasure_nonneg W
  have hα_le : α ≤ 2 * π := asymptoticArcMeasure_le_two_pi W
  rcases hα_nn.eq_or_lt with hα0 | hα_pos
  · rw [← hα0]; simp [Real.pi_pos]
  by_contra hnot
  push Not at hnot
  have hcos : 0 < Real.cos σ := cos_pos_of_abs_lt_pi_div_two hσ
  let p₀ : ℝ := π / (α * (Real.cos σ) ^ 2)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hp₀_le : p₀ ≤ p := by
    dsimp [p₀]; rw [div_le_iff₀ (by positivity)]; linarith
  have hWp₀ : InDomainHardySpace p₀ W := by
    rw [inDomainHardySpace_iff_forall_riemannMap hp₀_pos hW_open hW_sc hW_ne_univ]
    intro φ hφ hinj him
    exact ((inDomainHardySpace_iff_forall_riemannMap hp hW_open hW_sc hW_ne_univ).mp
      hWp hφ hinj him).anti hp₀_pos hp₀_le
  obtain ⟨u, hu_harm, hu_ge⟩ :=
    (inDomainHardySpace_iff_exists_harmonicMajorant hp₀_pos hW_open hW_sc hW_ne_univ).mp hWp₀
  let K : Set ℂ := {z : ℂ | ‖z‖ = 1 ∧ ∃ φ : ℝ, z = circleMap 0 1 φ ∧
    Ioo (φ - α / 3) (φ + α / 3) ⊆ circleAngleSet 1 W}
  obtain ⟨hK_comp, hK_sub⟩ := isCompact_unitCircleArcCore (W := W) hα_pos
  obtain ⟨M₁, hM₁_bdd⟩ :=
    (hK_comp.image_of_continuousOn (hu_harm.continuousOn.mono hK_sub)).bddAbove
  have hM₁ : ∀ z : ℂ, ‖z‖ = 1 → (∃ φ : ℝ, z = circleMap 0 1 φ ∧
      Ioo (φ - α / 3) (φ + α / 3) ⊆ circleAngleSet 1 W) → u z ≤ M₁ := fun z h1 h2 ↦
    hM₁_bdd ⟨z, ⟨h1, h2⟩, rfl⟩
  obtain ⟨z₀, hz₀_not, hz₀_ne⟩ := exists_notMem_ne_zero hW_open hW_sc hW_ne_univ
  let C₀ : ℝ := Real.exp (p₀ * π) * (p₀ * π + π / 2)
  let R : ℝ := max (max (2 * Real.exp 1) ‖z₀‖ + 1) (Real.exp (1 + (|C₀ * M₁| + 1) / p₀))
  have hR_gt_2e : 2 * Real.exp 1 < R := by
    have h1 : 2 * Real.exp 1 < max (2 * Real.exp 1) ‖z₀‖ + 1 := by
      linarith [le_max_left (2 * Real.exp 1) ‖z₀‖]
    exact h1.trans_le (le_max_left _ _)
  have hR_pos : 0 < R := by linarith [Real.exp_pos 1]
  have hR_ge_z₀ : ‖z₀‖ ≤ R := by
    have h1 : ‖z₀‖ ≤ max (2 * Real.exp 1) ‖z₀‖ + 1 := by
      linarith [le_max_right (2 * Real.exp 1) ‖z₀‖]
    exact h1.trans (le_max_left _ _)
  have hne : circleAngleSet R W ≠ Set.univ :=
    circleAngleSet_ne_univ_of_notMem hσ hW_spi hz₀_not hz₀_ne hR_ge_z₀
  have hα_le_MR : α ≤ maxAngularArcMeasure R W :=
    asymptoticArcMeasure_le_maxAngularArcMeasure hR_pos W
  obtain ⟨aR, bR, _, hlen, hsub⟩ :=
    exists_max_Ioo_subset_circleAngleSet hW_open hne (hα_pos.trans_le hα_le_MR)
  let θ_R : ℝ := (aR + bR) / 2
  have hIoo_sub : Ioo (θ_R - α / 2) (θ_R + α / 2) ⊆ circleAngleSet R W := fun x hx ↦
    hsub ⟨by dsimp [θ_R] at hx; linarith [hx.1], by dsimp [θ_R] at hx; linarith [hx.2]⟩
  have hstep_α' : ∀ α' ∈ Ioo 0 α,
      let p' : ℝ := π / (α' * (Real.cos σ) ^ 2)
      p' * (Real.log R - 1) ≤
        Real.exp (p' * π) * (p' * π + π / 2) * (R * Real.exp (-1)) ^ (p' - p₀) * M₁ := by
    intro α' hα' p'
    have hα'_pos : 0 < α' := hα'.1
    have hp'_pos : 0 < p' := by dsimp [p']; positivity
    have hbound : ∀ᶠ t : ℝ in atTop,
        p' * (Real.log R - 1) ≤
          Real.exp (p' * π) * (R * Real.exp (-t)) ^ p' * (p' * (-1 - (-t)) + p' * π + π / 2) +
            Real.exp (p' * π) * (p' * π + π / 2) * (R * Real.exp (-1)) ^ (p' - p₀) * M₁ := by
      filter_upwards [eventually_gt_atTop (-Real.log (1 / R))] with t ht
      exact hansenBarrier_le_on_parallelogram hσ hW_spi hα_pos hα_le hα' rfl hR_gt_2e
        (by linarith) hIoo_sub hu_harm hu_ge hM₁
    have htend : Tendsto (fun t : ℝ ↦
        Real.exp (p' * π) * (R * Real.exp (-t)) ^ p' * (p' * (-1 - (-t)) + p' * π + π / 2) +
          Real.exp (p' * π) * (p' * π + π / 2) * (R * Real.exp (-1)) ^ (p' - p₀) * M₁)
        atTop (𝓝 (0 + Real.exp (p' * π) * (p' * π + π / 2) *
          (R * Real.exp (-1)) ^ (p' - p₀) * M₁)) :=
      (tendsto_hansenTail_zero hp'_pos hR_pos).add tendsto_const_nhds
    simpa only [zero_add] using ge_of_tendsto htend hbound
  let αn : ℕ → ℝ := fun n ↦ α * (1 - 1 / ((n : ℝ) + 2))
  have hαn_mem : ∀ n : ℕ, αn n ∈ Ioo 0 α := fun n ↦ by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    have h0 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    dsimp [αn]; exact ⟨mul_pos hα_pos (by linarith), by nlinarith⟩
  have hαn_tend : Tendsto αn atTop (𝓝 α) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    simpa [αn] using hsub.const_mul α
  let pn : ℕ → ℝ := fun n ↦ π / (αn n * (Real.cos σ) ^ 2)
  have hpn_tend : Tendsto pn atTop (𝓝 p₀) :=
    tendsto_const_nhds.div (hαn_tend.mul_const _) (mul_pos hα_pos (sq_pos_of_pos hcos)).ne'
  have hLHS_tend : Tendsto (fun n ↦ pn n * (Real.log R - 1)) atTop
      (𝓝 (p₀ * (Real.log R - 1))) := hpn_tend.mul_const _
  have hRHS_tend : Tendsto (fun n ↦
      Real.exp (pn n * π) * (pn n * π + π / 2) * (R * Real.exp (-1)) ^ (pn n - p₀) * M₁)
      atTop (𝓝 (C₀ * M₁)) := by
    have hexp_t : Tendsto (fun n ↦ Real.exp (pn n * π)) atTop (𝓝 (Real.exp (p₀ * π))) :=
      (Real.continuous_exp.tendsto _).comp (hpn_tend.mul_const π)
    have hlin_t : Tendsto (fun n ↦ pn n * π + π / 2) atTop (𝓝 (p₀ * π + π / 2)) :=
      (hpn_tend.mul_const π).add tendsto_const_nhds
    have hpow_t : Tendsto (fun n ↦ (R * Real.exp (-1)) ^ (pn n - p₀)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun n ↦ pn n - p₀) atTop (𝓝 (p₀ - p₀)) :=
        hpn_tend.sub tendsto_const_nhds
      rw [sub_self] at hsub
      have hcont : ContinuousAt (fun x : ℝ ↦ (R * Real.exp (-1)) ^ x) 0 :=
        continuousAt_const.rpow continuousAt_id (Or.inl (mul_pos hR_pos (Real.exp_pos (-1))).ne')
      have hcomp : Tendsto ((fun x : ℝ ↦ (R * Real.exp (-1)) ^ x) ∘ fun n ↦ pn n - p₀)
          atTop (𝓝 ((R * Real.exp (-1)) ^ (0 : ℝ))) := hcont.tendsto.comp hsub
      simpa [Function.comp_def] using hcomp
    simpa [C₀] using (((hexp_t.mul hlin_t).mul hpow_t).mul_const M₁)
  have hfinal : p₀ * (Real.log R - 1) ≤ C₀ * M₁ :=
    le_of_tendsto_of_tendsto hLHS_tend hRHS_tend
      (Eventually.of_forall fun n ↦ hstep_α' _ (hαn_mem n))
  have hlogR_ge : 1 + (|C₀ * M₁| + 1) / p₀ ≤ Real.log R := by
    rw [← Real.log_exp (1 + (|C₀ * M₁| + 1) / p₀)]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hcontra : |C₀ * M₁| + 1 ≤ p₀ * (Real.log R - 1) := by
    have h1 : (|C₀ * M₁| + 1) / p₀ ≤ Real.log R - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hp₀_pos.le
    rwa [mul_div_cancel₀ _ hp₀_pos.ne'] at h2
  linarith [le_abs_self (C₀ * M₁)]

end Necessity

/-! ### Section 5: Hansen's Theorem for Spiral-Like and Star-Like Domains -/

section HansenTheorems

/-- **Hansen's theorem (1971) for spiral-like domains**: an open, simply connected, proper domain
`W ⊂ ℂ` that is spiral-like of order `|σ| < π / 2` around `0` (not necessarily containing `0`)
belongs to `InDomainHardySpace p W` for `p > 0` if and only if
`p * asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi`. -/
theorem inDomainHardySpace_isSpirallike_iff {W : Set ℂ} {σ p : ℝ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < Real.pi / 2) (hW_spi : IsSpirallike W 0 σ) (hp : 0 < p) :
    InDomainHardySpace p W ↔ p * asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi :=
  ⟨mul_asymptoticArcMeasure_lt_pi_of_inDomainHardySpace hW_open hW_sc hW_ne_univ hσ hW_spi hp,
   inDomainHardySpace_of_isSpirallike_lt hW_open hW_sc hW_ne_univ hσ hW_spi hp⟩

/-- **Hansen's theorem (division form)**: when `0 < asymptoticArcMeasure W`, an open, simply
connected, proper spiral-like domain `W ⊂ ℂ` of order `|σ| < π / 2` around `0` belongs to
`InDomainHardySpace p W` (`p > 0`) if and only if
`p < Real.pi / (asymptoticArcMeasure W * (Real.cos σ) ^ 2)`. -/
theorem inDomainHardySpace_isSpirallike_iff_lt_div {W : Set ℂ} {σ p : ℝ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < Real.pi / 2) (hW_spi : IsSpirallike W 0 σ)
    (hA : 0 < asymptoticArcMeasure W) (hp : 0 < p) :
    InDomainHardySpace p W ↔ p < Real.pi / (asymptoticArcMeasure W * (Real.cos σ) ^ 2) := by
  rw [inDomainHardySpace_isSpirallike_iff hW_open hW_sc hW_ne_univ hσ hW_spi hp,
    mul_assoc, lt_div_iff₀ (mul_pos hA (sq_pos_of_pos (cos_pos_of_abs_lt_pi_div_two hσ)))]

/-- **Hansen's theorem for spiral-like domains containing the origin**: if `W ⊂ ℂ` is open,
proper, contains `0`, and is spiral-like of order `|σ| < π / 2` around `0`, then `W` is
automatically simply connected and satisfies
`InDomainHardySpace p W ↔ p * asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi`. -/
theorem inDomainHardySpace_isSpirallike_of_mem_iff {W : Set ℂ} {σ p : ℝ}
    (hW_open : IsOpen W) (h0 : (0 : ℂ) ∈ W) (hW_ne_univ : W ≠ Set.univ)
    (hσ : |σ| < Real.pi / 2) (hW_spi : IsSpirallike W 0 σ) (hp : 0 < p) :
    InDomainHardySpace p W ↔ p * asymptoticArcMeasure W * (Real.cos σ) ^ 2 < Real.pi :=
  inDomainHardySpace_isSpirallike_iff hW_open
    (isSimplyConnected_of_isSpirallike_of_mem h0 hσ hW_spi) hW_ne_univ hσ hW_spi hp

/-- **Hansen's theorem for star-like domains**: an open, simply connected, proper domain `W ⊂ ℂ`
that is star-like around `0` belongs to `InDomainHardySpace p W` (`p > 0`) if and only if
`p * asymptoticArcMeasure W < Real.pi`. -/
theorem inDomainHardySpace_isStarlike_iff {W : Set ℂ} {p : ℝ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hW_star : IsStarlike W 0) (hp : 0 < p) :
    InDomainHardySpace p W ↔ p * asymptoticArcMeasure W < Real.pi := by
  have h0 : |(0 : ℝ)| < Real.pi / 2 := by simp [Real.pi_pos]
  simpa [Real.cos_zero] using
    inDomainHardySpace_isSpirallike_iff hW_open hW_sc hW_ne_univ h0
      ((isStarlike_def W 0).mp hW_star) hp

/-- **Hansen's theorem for star-like domains (division form)**: when `0 < asymptoticArcMeasure W`,
an open, simply connected, proper domain `W ⊂ ℂ` star-like around `0` belongs to
`InDomainHardySpace p W` (`p > 0`) if and only if `p < Real.pi / asymptoticArcMeasure W`. -/
theorem inDomainHardySpace_isStarlike_iff_lt_div {W : Set ℂ} {p : ℝ}
    (hW_open : IsOpen W) (hW_sc : IsSimplyConnected W) (hW_ne_univ : W ≠ Set.univ)
    (hW_star : IsStarlike W 0) (hA : 0 < asymptoticArcMeasure W) (hp : 0 < p) :
    InDomainHardySpace p W ↔ p < Real.pi / asymptoticArcMeasure W := by
  rw [inDomainHardySpace_isStarlike_iff hW_open hW_sc hW_ne_univ hW_star hp, lt_div_iff₀ hA]

/-- **Hansen's theorem for star-like domains containing the origin**: if `W ⊂ ℂ` is open, proper,
contains `0`, and is star-like around `0`, then `InDomainHardySpace p W` (`p > 0`) holds if and
only if `p * asymptoticArcMeasure W < Real.pi`. -/
theorem inDomainHardySpace_isStarlike_of_mem_iff {W : Set ℂ} {p : ℝ}
    (hW_open : IsOpen W) (h0 : (0 : ℂ) ∈ W) (hW_ne_univ : W ≠ Set.univ)
    (hW_star : IsStarlike W 0) (hp : 0 < p) :
    InDomainHardySpace p W ↔ p * asymptoticArcMeasure W < Real.pi := by
  have h0_lt : |(0 : ℝ)| < Real.pi / 2 := by simp [Real.pi_pos]
  simpa [Real.cos_zero] using
    inDomainHardySpace_isSpirallike_of_mem_iff hW_open h0 hW_ne_univ h0_lt
      ((isStarlike_def W 0).mp hW_star) hp

end HansenTheorems

end Complex
