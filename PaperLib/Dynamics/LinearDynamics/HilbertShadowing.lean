/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import PaperLib.Dynamics.LinearDynamics.Shadowing
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Laurent.Expansion

/-!
# Hilbert-Space Right-Spectrum Criterion for Linear Shadowing

This module establishes the complex Hilbert-space sufficiency criterion for the two-sided linear
shadowing property in terms of the right spectrum: if an invertible bounded linear operator $U$
on a complex Hilbert space has right spectrum disjoint from the unit circle, then $U$ possesses
the linear shadowing property (`Dynamics.HasLinearShadowing`).

The proof avoids explicit spectral theory for non-normal operators by forming $B(z) :=
(T - z I)(T^\dagger - z^{-1} I)$ on $\mathbb{C} \setminus \{0\}$, noting that
$B(z) = (T - z I)(T - z I)^\dagger$ is invertible whenever $|z| = 1$ and $T - z I$ is right
invertible, extracting a convergent operator-valued Laurent series for
$F(z) := (T^\dagger - z^{-1} I) B(z)^{-1}$ on an open annulus surrounding the unit circle, and
solving the two-sided defect equation by convolution with the Laurent coefficients.

## Main declarations

* `ContinuousLinearMap.IsRightInvertible.isUnit_comp_adjoint`: on a complex Hilbert space, any
  right-invertible bounded linear operator $A$ has invertible self-adjoint product $A A^\dagger$.
* `Dynamics.hasLinearShadowing_of_disjoint_rightSpectrum`: any invertible operator $U$ on a
  complex Hilbert space whose right spectrum is disjoint from the unit circle has the linear
  shadowing property.
* `Dynamics.hasLinearShadowing_smul_refl_complex`: scalar dilation witnesses on $\mathbb{C}$ with
  modulus $\neq 1$ satisfying the criterion.

## References

* Artur Blois, Ben-Hur Eidt, Paulo Lupatini, Osmar R. Severiano, *Shadowing phenomenon for
  composition operators on the Hardy space $H^2(\mathbb{D})$*, arXiv:2603.10575 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped InnerProduct InnerProductSpace Ring

namespace ContinuousLinearMap

/-- On a complex Hilbert space, if a bounded linear operator $A$ is right invertible, then the
positive semidefinite product $A A^\dagger$ is invertible in $\mathcal{B}(H)$. -/
theorem IsRightInvertible.isUnit_comp_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : A.IsRightInvertible) :
    IsUnit (A.comp (A†)) := by
  obtain ⟨R, hR⟩ := hA
  have hid : (ContinuousLinearMap.id ℂ H)† = ContinuousLinearMap.id ℂ H := by
    simpa only [one_def] using (adjoint_one (𝕜 := ℂ) (E := H))
  have hRadj : (R†).comp (A†) = ContinuousLinearMap.id ℂ H := by
    have h := congrArg (fun S : H →L[ℂ] H ↦ S†) hR
    simpa [adjoint_comp, hid] using h
  have hy_eq : ∀ y : H, (R†) ((A†) y) = y := fun y ↦ by
    simpa using DFunLike.congr_fun hRadj y
  let P : H →L[ℂ] H := A.comp (A†)
  let C : ℝ := ‖R†‖ ^ 2
  have hC : 0 ≤ C := sq_nonneg _
  have hbound : ∀ y : H, ‖y‖ ≤ C * ‖P y‖ := by
    intro y
    have hyR : ‖y‖ ≤ ‖R†‖ * ‖(A†) y‖ := by
      calc
        ‖y‖ = ‖(R†) ((A†) y)‖ := by rw [hy_eq y]
        _ ≤ ‖R†‖ * ‖(A†) y‖ := (R†).le_opNorm _
    have hinner : ((‖(A†) y‖ ^ 2 : ℝ) : ℂ) = ⟪y, P y⟫_ℂ := by
      calc
        ((‖(A†) y‖ ^ 2 : ℝ) : ℂ) = ⟪(A†) y, (A†) y⟫_ℂ := by
          simp [inner_self_eq_norm_sq_to_K]
        _ = ⟪y, P y⟫_ℂ := adjoint_inner_left A ((A†) y) y
    have hcs : ‖(A†) y‖ ^ 2 ≤ ‖y‖ * ‖P y‖ := by
      have hre : ‖(A†) y‖ ^ 2 = (⟪y, P y⟫_ℂ).re := by
        rw [← hinner, Complex.ofReal_re]
      rw [hre]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm y (P y))
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hsq : ‖y‖ ^ 2 ≤ (C * ‖P y‖) * ‖y‖ := by
        calc
          ‖y‖ ^ 2 ≤ (‖R†‖ * ‖(A†) y‖) ^ 2 := by gcongr
          _ = C * ‖(A†) y‖ ^ 2 := by dsimp [C]; ring
          _ ≤ C * (‖y‖ * ‖P y‖) := by gcongr
          _ = (C * ‖P y‖) * ‖y‖ := by ring
      nlinarith
  have hinj : Function.Injective P := by
    intro x y hxy
    have hdiff : ‖x - y‖ ≤ C * ‖P (x - y)‖ := hbound (x - y)
    rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at hdiff
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)
  have hclo : IsClosed (P.range : Set H) := by
    refine isSeqClosed_iff_isClosed.mp fun {u} {z} hu hz ↦ ?_
    choose x hx using fun n ↦ LinearMap.mem_range.mp (hu n)
    have hcauch : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hz_cauch : CauchySeq fun n ↦ u n := hz.cauchySeq
      rw [Metric.cauchySeq_iff] at hz_cauch
      obtain ⟨N, hN⟩ := hz_cauch (ε / (C + 1)) (div_pos hε (by positivity))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hxm : P (x m) = u m := hx m
      have hxn : P (x n) = u n := hx n
      calc
        ‖x m - x n‖ ≤ C * ‖P (x m - x n)‖ := hbound (x m - x n)
        _ = C * dist (u m) (u n) := by rw [map_sub, hxm, hxn, dist_eq_norm]
        _ ≤ (C + 1) * dist (u m) (u n) := by gcongr; linarith
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauch
    have hPy : Tendsto (fun n ↦ u n) atTop (𝓝 (P y)) := by
      have hcomp := P.continuous.tendsto y |>.comp hy
      refine hcomp.congr fun n ↦ hx n
    rw [tendsto_nhds_unique hz hPy]
    exact ⟨y, rfl⟩
  have horth : P.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hPz : ⟪z, P z⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ z).mp hz (P z) ⟨z, rfl⟩)
    have hinner : ((‖(A†) z‖ ^ 2 : ℝ) : ℂ) = ⟪z, P z⟫_ℂ := by
      calc
        ((‖(A†) z‖ ^ 2 : ℝ) : ℂ) = ⟪(A†) z, (A†) z⟫_ℂ := by
          simp [inner_self_eq_norm_sq_to_K]
        _ = ⟪z, P z⟫_ℂ := adjoint_inner_left A ((A†) z) z
    rw [hPz] at hinner
    have hnorm0 : ‖(A†) z‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hinner
      rw [Complex.ofReal_re, Complex.zero_re] at hre
      exact hre
    have hAz : (A†) z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    rw [← hy_eq z, hAz, map_zero]
  have htop : P.range = ⊤ := by
    have hclo_eq : P.range.topologicalClosure = P.range :=
      hclo.submodule_topologicalClosure_eq
    have htop_eq : P.range.topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr horth
    exact hclo_eq.symm.trans htop_eq
  have hsurj : Function.Surjective P := LinearMap.range_eq_top.mp htop
  let e : H ≃L[ℂ] H :=
    (LinearEquiv.ofBijective (P : H →ₗ[ℂ] H) ⟨hinj, hsurj⟩).toContinuousLinearEquivOfContinuous
      P.continuous
  refine ⟨⟨P, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · ext y
    change P (e.symm y) = y
    exact e.apply_symm_apply y
  · ext y
    change e.symm (P y) = y
    exact e.symm_apply_apply y

end ContinuousLinearMap

namespace Dynamics

private lemma zpow_one_add_sub_one_eq {w : ℂ} (hw : w ≠ 0) (n : ℤ) :
    w * w ^ (n - 1) = w ^ n := by
  calc
    w * w ^ (n - 1) = w ^ (1 : ℤ) * w ^ (n - 1) := by rw [zpow_one]
    _ = w ^ (1 + (n - 1)) := (zpow_add₀ hw 1 (n - 1)).symm
    _ = w ^ n := by ring_nf

/-- Right-spectrum sufficiency criterion for two-sided linear shadowing on a complex Hilbert
space: if $U$ is an invertible bounded linear operator whose right spectrum is disjoint from the
unit circle, then $U$ has the linear shadowing property. -/
theorem hasLinearShadowing_of_disjoint_rightSpectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃L[ℂ] H)
    (hdisj : Disjoint (ContinuousLinearMap.rightSpectrum ℂ U.toContinuousLinearMap)
      (Metric.sphere (0 : ℂ) 1)) :
    HasLinearShadowing U := by
  let T : H →L[ℂ] H := U.toContinuousLinearMap
  let B : ℂ → (H →L[ℂ] H) := fun z ↦
    (T - z • (1 : H →L[ℂ] H)) * ((T†) - z⁻¹ • (1 : H →L[ℂ] H))
  have hB_diff : DifferentiableOn ℂ B {(0 : ℂ)}ᶜ := by
    intro z hz
    have hz' : z ≠ 0 := by simpa using hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ T - w • (1 : H →L[ℂ] H)) z :=
      (differentiableAt_const T).sub (differentiableAt_id.smul_const (1 : H →L[ℂ] H))
    have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (T†) - w⁻¹ • (1 : H →L[ℂ] H)) z :=
      (differentiableAt_const (T†)).sub
        ((differentiableAt_inv hz').smul_const (1 : H →L[ℂ] H))
    exact (h1.mul h2).differentiableWithinAt
  have hB_unit : ∀ z ∈ Metric.sphere (0 : ℂ) 1, IsUnit (B z) := by
    intro z hz
    have hznorm : ‖z‖ = 1 := by simpa using hz
    have hinv : z⁻¹ = star z := by
      apply inv_eq_of_mul_eq_one_right
      simp [Complex.mul_conj', hznorm]
    have hadj : (T†) - z⁻¹ • (1 : H →L[ℂ] H) = (T - z • (1 : H →L[ℂ] H))† := by
      have hid : ((1 : H →L[ℂ] H))† = 1 := ContinuousLinearMap.adjoint_one
      have hsmul : (z • (1 : H →L[ℂ] H))† = (star z) • ((1 : H →L[ℂ] H)†) := by
        simpa [Complex.star_def] using
          ContinuousLinearMap.adjoint.map_smulₛₗ z (1 : H →L[ℂ] H)
      rw [hinv, map_sub, hsmul, hid]
    have hright : (T - z • (1 : H →L[ℂ] H)).IsRightInvertible := by
      have hnot : z ∉ ContinuousLinearMap.rightSpectrum ℂ T :=
        Set.disjoint_right.mp hdisj hz
      simpa only [ContinuousLinearMap.mem_rightSpectrum_iff, not_not] using hnot
    change IsUnit ((T - z • (1 : H →L[ℂ] H)) * ((T†) - z⁻¹ • (1 : H →L[ℂ] H)))
    rw [hadj]
    exact hright.isUnit_comp_adjoint
  let S : Set ℂ := {z : ℂ | z ≠ 0 ∧ IsUnit (B z)}
  have hS_open : IsOpen S := by
    have hpre : IsOpen ({(0 : ℂ)}ᶜ ∩ B ⁻¹' {A : H →L[ℂ] H | IsUnit A}) :=
      ContinuousOn.isOpen_inter_preimage hB_diff.continuousOn isOpen_compl_singleton Units.isOpen
    simpa [S, Set.inter_def] using hpre
  have hsub_S : Metric.sphere (0 : ℂ) 1 ⊆ S := fun z hz ↦
    ⟨by intro h0; simp [h0] at hz, hB_unit z hz⟩
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open hS_open hsub_S
  let η : ℝ := min δ (1 / 2) / 2
  have hη_pos : 0 < η := by positivity
  have hη_lt_half : η < 1 / 2 := by
    dsimp [η]
    linarith [min_le_right δ (1 / 2)]
  have hη_lt_δ : η < δ := by
    dsimp [η]
    linarith [min_le_left δ (1 / 2)]
  let r : ℝ := 1 - η
  let R : ℝ := 1 + η
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have hone_lt_R : 1 < R := by dsimp [R]; linarith
  let ann : Set ℂ := Metric.eball 0 (ENNReal.ofReal R) \ Metric.closedBall 0 r
  have hann_sub_S : ann ⊆ S := by
    intro w hw
    have hwR : ‖w‖ < R := by
      have hlt : ENNReal.ofReal ‖w‖ < ENNReal.ofReal R := by
        have h1 : edist w 0 < ENNReal.ofReal R := Metric.mem_eball.mp hw.1
        rwa [edist_dist, dist_zero_right] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    have hrw : r < ‖w‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw.2
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hrw
      linarith
    let ζ : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
    have hζ_mem : ζ ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    have hdist : dist w ζ < δ := by
      have hdiff : w - ζ = (((‖w‖ - 1 : ℝ) / ‖w‖ : ℝ) : ℂ) * w := by
        have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
        dsimp [ζ]
        push_cast
        field_simp [hwn]
      rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (norm_pos_iff.mpr hw0), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw0)]
      exact (abs_sub_lt_iff.mpr ⟨by linarith [show R = 1 + η from rfl],
        by linarith [show r = 1 - η from rfl]⟩).trans hη_lt_δ
    exact hthick (Metric.mem_thickening_iff.mpr ⟨ζ, hζ_mem, hdist⟩)
  let F : ℂ → (H →L[ℂ] H) := fun z ↦ ((T†) - z⁻¹ • (1 : H →L[ℂ] H)) * Ring.inverse (B z)
  have hF_diff : DifferentiableOn ℂ F ann := by
    intro w hw
    obtain ⟨hw0, hw_unit⟩ := hann_sub_S hw
    have hleft : DifferentiableAt ℂ (fun z : ℂ ↦ (T†) - z⁻¹ • (1 : H →L[ℂ] H)) w :=
      (differentiableAt_const (T†)).sub
        ((differentiableAt_inv hw0).smul_const (1 : H →L[ℂ] H))
    have hBw : DifferentiableAt ℂ B w :=
      hB_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hw0)
    have hinvB : DifferentiableAt ℂ (fun z : ℂ ↦ Ring.inverse (B z)) w :=
      (differentiableAt_inverse hw_unit).comp w hBw
    exact (hleft.mul hinvB).differentiableWithinAt
  have hr_lt_R : ENNReal.ofReal r < ENNReal.ofReal R :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)
  have hone_lt_R_en : ENNReal.ofReal 1 < ENNReal.ofReal R :=
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hone_lt_R
  let a : ℤ → (H →L[ℂ] H) := TauCeti.circleLaurentCoeff F 0 1
  have ha : TauCeti.HasLaurentSeriesOnAnnulus F a 0 r (ENNReal.ofReal R) :=
    hF_diff.hasLaurentSeriesOnAnnulus hr_pos.le hr_lt_one hone_lt_R_en
  have hsum_a : Summable fun m : ℤ ↦ ‖a m‖ := by
    simpa only [one_zpow, mul_one] using ha.summable_norm_mul_zpow hr_lt_one hone_lt_R_en
  have hT_series :
      TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ T * F w) (fun m ↦ T * a m) 0 r
        (ENNReal.ofReal R) := by
    refine ⟨hr_pos.le, hr_lt_R, fun {w} hw ↦ ?_⟩
    have hs := (ha.hasSum hw).mapL (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) T)
    refine hs.congr_fun fun m ↦ ?_
    simp only [ContinuousLinearMap.mul_apply', sub_zero, mul_smul_comm]
  have hsmul_series :
      TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ w • F w) (fun n ↦ a (n - 1)) 0 r
        (ENNReal.ofReal R) := by
    refine ⟨hr_pos.le, hr_lt_R, fun {w} hw ↦ ?_⟩
    obtain ⟨hw0, _⟩ := hann_sub_S hw
    have hs0 : HasSum (fun m : ℤ ↦ w • ((w - 0) ^ m • a m)) (w • F w) :=
      (ha.hasSum hw).const_smul w
    have hs1 : HasSum (fun n : ℤ ↦ w • ((w - 0) ^ (n - 1) • a (n - 1))) (w • F w) :=
      (Equiv.subRight (1 : ℤ)).hasSum_iff.mpr hs0
    refine hs1.congr_fun fun n ↦ ?_
    rw [sub_zero, smul_smul, zpow_one_add_sub_one_eq hw0 n]
  have hid_series :
      TauCeti.HasLaurentSeriesOnAnnulus (fun _ : ℂ ↦ (1 : H →L[ℂ] H))
        (fun n : ℤ ↦ if n = 0 then (1 : H →L[ℂ] H) else 0) 0 r (ENNReal.ofReal R) := by
    simpa only [zpow_zero, one_smul] using
      TauCeti.HasLaurentSeriesOnAnnulus.sub_zpow_smul (1 : H →L[ℂ] H) 0 0 hr_pos.le hr_lt_R
  have hdiff_series :
      TauCeti.HasLaurentSeriesOnAnnulus (fun w ↦ T * F w - w • F w)
        (fun n ↦ T * a n - a (n - 1)) 0 r (ENNReal.ofReal R) :=
    hT_series.sub hsmul_series
  have heq_one : Set.EqOn (fun w ↦ T * F w - w • F w) (fun _ : ℂ ↦ (1 : H →L[ℂ] H)) ann := by
    intro w hw
    obtain ⟨_, hw_unit⟩ := hann_sub_S hw
    calc
      T * F w - w • F w = (T - w • (1 : H →L[ℂ] H)) * F w := by
        rw [sub_mul, smul_mul_assoc, one_mul]
      _ = B w * Ring.inverse (B w) := by
        dsimp [F, B]
        rw [mul_assoc]
      _ = 1 := Ring.mul_inverse_cancel _ hw_unit
  have hrec : ∀ n : ℤ, T * a n - a (n - 1) = if n = 0 then (1 : H →L[ℂ] H) else 0 :=
    fun n ↦ congrFun ((hdiff_series.congr heq_one).coeff_unique hid_series) n
  let Q : ℤ → (H →L[ℂ] H) := fun m ↦ -a (-m)
  have hQ_sum : Summable fun m : ℤ ↦ ‖Q m‖ := by
    refine (hsum_a.comp_injective neg_injective).congr fun m ↦ ?_
    simp [Q]
  rw [hasLinearShadowing_iff]
  intro V hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.mp hV
  let M : ℝ := (∑' m : ℤ, ‖Q m‖) + 1
  have hM : 0 < M := by positivity
  let δ₀ : ℝ := (ε / 2) / M
  have hδ₀ : 0 < δ₀ := div_pos (half_pos hε) hM
  refine ⟨Metric.ball (0 : H) δ₀, Metric.ball_mem_nhds 0 hδ₀, fun x hx ↦ ?_⟩
  let d : ℤ → H := fun k ↦ x (k + 1) - U (x k)
  have hd : ∀ k : ℤ, ‖d k‖ < δ₀ := fun k ↦ by
    simpa [d, Metric.mem_ball, dist_zero_right] using hx k
  have he_norm_sum : ∀ n : ℤ, Summable fun k : ℤ ↦ ‖Q (n - k) (d k)‖ := fun n ↦ by
    refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((hQ_sum.comp_injective (fun j₁ j₂ (h : n - j₁ = n - j₂) ↦ by omega))).mul_right δ₀)
    calc
      ‖Q (n - k) (d k)‖ ≤ ‖Q (n - k)‖ * ‖d k‖ := (Q (n - k)).le_opNorm _
      _ ≤ ‖Q (n - k)‖ * δ₀ := by gcongr; exact (hd k).le
  have he_sum : ∀ n : ℤ, Summable fun k : ℤ ↦ Q (n - k) (d k) := fun n ↦
    (he_norm_sum n).of_norm
  let e : ℤ → H := fun n ↦ ∑' k : ℤ, Q (n - k) (d k)
  have he_bound : ∀ n : ℤ, ‖e n‖ < ε := fun n ↦ by
    have hnorm_sum_eq : (∑' k : ℤ, ‖Q (n - k)‖ * δ₀) = (∑' m : ℤ, ‖Q m‖) * δ₀ := by
      rw [tsum_mul_right]
      congr 1
      exact (Equiv.subLeft n).tsum_eq fun m ↦ ‖Q m‖
    calc
      ‖e n‖ ≤ ∑' k : ℤ, ‖Q (n - k) (d k)‖ := norm_tsum_le_tsum_norm (he_norm_sum n)
      _ ≤ ∑' k : ℤ, ‖Q (n - k)‖ * δ₀ :=
        (he_norm_sum n).tsum_le_tsum
          (fun k ↦ ((Q (n - k)).le_opNorm _).trans (by gcongr; exact (hd k).le))
          ((hQ_sum.comp_injective (fun j₁ j₂ (h : n - j₁ = n - j₂) ↦ by omega)).mul_right δ₀)
      _ = (∑' m : ℤ, ‖Q m‖) * δ₀ := hnorm_sum_eq
      _ ≤ M * δ₀ := by gcongr; dsimp [M]; linarith
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hM.ne'
      _ < ε := half_lt_self hε
  have he_step : ∀ n : ℤ, e (n + 1) - U (e n) = d n := by
    intro n
    have hT_map : U (e n) = ∑' k : ℤ, U (Q (n - k) (d k)) :=
      U.toContinuousLinearMap.map_tsum (he_sum n)
    have hdiff_sum : e (n + 1) - U (e n) =
        ∑' k : ℤ, (Q (n + 1 - k) (d k) - U (Q (n - k) (d k))) := by
      dsimp only [e]
      rw [hT_map]
      exact ((he_sum (n + 1)).tsum_sub ((he_sum n).mapL U.toContinuousLinearMap)).symm
    rw [hdiff_sum]
    have hterm : ∀ k : ℤ,
        Q (n + 1 - k) (d k) - U (Q (n - k) (d k)) = if k = n then d n else 0 := by
      intro k
      have hidx1 : -(n + 1 - k) = (k - n) - 1 := by ring
      have hidx2 : -(n - k) = k - n := by ring
      have hrec_k := hrec (k - n)
      have hop : Q (n + 1 - k) - T * Q (n - k) = if k = n then 1 else 0 := by
        calc
          Q (n + 1 - k) - T * Q (n - k) = -a (-(n + 1 - k)) - T * (-a (-(n - k))) := rfl
          _ = T * a (k - n) - a ((k - n) - 1) := by rw [hidx1, hidx2, mul_neg]; abel
          _ = if k - n = 0 then 1 else 0 := hrec_k
          _ = if k = n then 1 else 0 := by simp [sub_eq_zero]
      have happ := congrArg (fun S : H →L[ℂ] H ↦ S (d k)) hop
      change Q (n + 1 - k) (d k) - U (Q (n - k) (d k)) =
        (if k = n then (1 : H →L[ℂ] H) else 0) (d k) at happ
      rw [happ]
      split_ifs with hkn
      · subst hkn; simp
      · simp
    simp_rw [hterm]
    exact tsum_ite_eq n fun _ ↦ d n
  let x₀ : H := x 0 - e 0
  have horbit : ∀ n : ℤ, x n - (U ^ n) x₀ = e n := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      rw [zpow_zero]
      change x 0 - x₀ = e 0
      dsimp [x₀]
      abel
    | succ k ih =>
      have hk : x (k : ℤ) - e (k : ℤ) = (U ^ (k : ℤ)) x₀ := by
        rw [← ih]
        abel
      have hstep_k : e ((k : ℤ) + 1) - U (e (k : ℤ)) = x ((k : ℤ) + 1) - U (x (k : ℤ)) :=
        he_step (k : ℤ)
      have hzpow : (U ^ ((k : ℤ) + 1)) x₀ = U ((U ^ (k : ℤ)) x₀) := by
        rw [add_comm (k : ℤ) 1, zpow_one_add]
        rfl
      calc
        x ((k : ℤ) + 1) - (U ^ ((k : ℤ) + 1)) x₀
            = x ((k : ℤ) + 1) - U ((U ^ (k : ℤ)) x₀) := by rw [hzpow]
        _ = x ((k : ℤ) + 1) - U (x (k : ℤ) - e (k : ℤ)) := by rw [← hk]
        _ = (x ((k : ℤ) + 1) - U (x (k : ℤ))) + U (e (k : ℤ)) := by rw [map_sub]; abel
        _ = (e ((k : ℤ) + 1) - U (e (k : ℤ))) + U (e (k : ℤ)) := by rw [← hstep_k]
        _ = e ((k : ℤ) + 1) := by abel
    | pred k ih =>
      let m : ℤ := -(k : ℤ) - 1
      have hm1 : m + 1 = -(k : ℤ) := by dsimp [m]; ring
      have hU_eq : U (x m - (U ^ m) x₀) = U (e m) := by
        have hzpow : U ((U ^ m) x₀) = (U ^ (-(k : ℤ))) x₀ := by
          rw [← hm1, add_comm m 1, zpow_one_add]
          rfl
        rw [map_sub, hzpow]
        have hstep_m' : x (-(k : ℤ)) - U (x m) = e (-(k : ℤ)) - U (e m) := by
          have h := he_step m
          dsimp [d] at h
          rw [hm1] at h
          exact h.symm
        calc
          U (x m) - (U ^ (-(k : ℤ))) x₀
              = U (x m) - (x (-(k : ℤ)) - e (-(k : ℤ))) := by rw [← ih]; abel
          _ = U (x m) - ((x (-(k : ℤ)) - U (x m)) + U (x m) - e (-(k : ℤ))) := by abel
          _ = U (x m) - ((e (-(k : ℤ)) - U (e m)) + U (x m) - e (-(k : ℤ))) := by rw [hstep_m']
          _ = U (e m) := by abel
      exact U.injective hU_eq
  refine ⟨x₀, fun n ↦ hεV ?_⟩
  rw [Metric.mem_ball, dist_zero_right, horbit n]
  exact he_bound n

/-- Any complex scalar dilation $z \mapsto c z$ on $\mathbb{C}$ with $c \neq 0$ and $|c| \neq 1$
has the two-sided linear shadowing property. -/
theorem hasLinearShadowing_smul_refl_complex {c : ℂ} (hc0 : c ≠ 0) (hc1 : ‖c‖ ≠ 1) :
    HasLinearShadowing ((Units.mk0 c hc0 : ℂˣ) • ContinuousLinearEquiv.refl ℂ ℂ) := by
  let U : ℂ ≃L[ℂ] ℂ := (Units.mk0 c hc0 : ℂˣ) • ContinuousLinearEquiv.refl ℂ ℂ
  apply hasLinearShadowing_of_disjoint_rightSpectrum U
  rw [Set.disjoint_right]
  intro μ hμ hmem
  rw [ContinuousLinearMap.mem_rightSpectrum_iff, ContinuousLinearMap.isRightInvertible_iff]
    at hmem
  apply hmem
  have hne : c - μ ≠ 0 := by
    intro h0
    have hcm : c = μ := sub_eq_zero.mp h0
    have hμ1 : ‖μ‖ = 1 := by simpa using hμ
    exact hc1 (hcm ▸ hμ1)
  refine ⟨((c - μ)⁻¹ : ℂ) • ContinuousLinearMap.id ℂ ℂ, ?_⟩
  ext
  change c * ((c - μ)⁻¹ * (1 : ℂ)) - μ * ((c - μ)⁻¹ * 1) = 1
  field_simp [hne]

end Dynamics
