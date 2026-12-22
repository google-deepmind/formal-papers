module

public import PaperLib.Probability.GaussianDiscrepancy.BakryLedoux
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Distance Mollification and Subinterval Gaussian Isoperimetric Step

This module bridges the smooth functional Bakry–Ledoux inequality in
`PaperLib.Probability.GaussianDiscrepancy.BakryLedoux` to non-smooth closed metric thickenings
$K_\tau = \mathrm{cthickening}\,\tau\,K$ in $\mathbb{R}^n$ via $C^3$ log-sum-exp distance
mollification (`softMinDist`) composed with compact-transition $C^3$ monotone ramps
(`smoothRamp1D`), proving the subinterval difference inequality
`ProbabilityTheory.stdGaussian_cthickening_subinterval_le`.

## Main declarations

- `ProbabilityTheory.stdGaussian_cthickening_subinterval_le`: subinterval Gaussian isoperimetric
  difference inequality $(\beta - \alpha)\min(I(P(\alpha)), I(P(\beta))) \le
  (1 + (\beta - \alpha)(2\pi)^{-1/2})(P(\beta) - P(\alpha))$ for $P(\tau) = \gamma_n(K_\tau)$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section SubintervalStep


private lemma mem_cthickening_iff_infDist_le_of_nonempty {α : Type*} [PseudoMetricSpace α]
    {s : Set α} (hs : s.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) {x : α} :
    x ∈ cthickening δ s ↔ infDist x s ≤ δ := by
  rw [mem_cthickening_iff]
  unfold Metric.infDist
  have hfin : infEDist x s ≠ ⊤ := by
    obtain ⟨y, hy⟩ := hs
    exact ne_top_of_le_ne_top (edist_ne_top x y) (infEDist_le_edist_of_mem hy)
  exact ⟨fun h ↦ ENNReal.toReal_le_of_le_ofReal hδ h,
    fun h ↦ (ENNReal.le_ofReal_iff_toReal_le hfin hδ).mpr h⟩

private def smoothRampAntideriv (w : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..w, Real.smoothTransition v

private lemma hasDerivAt_smoothRampAntideriv (w : ℝ) :
    HasDerivAt smoothRampAntideriv (Real.smoothTransition w) w :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable 0 w)
    (Real.smoothTransition.continuous.stronglyMeasurableAtFilter volume (𝓝 w))
    Real.smoothTransition.continuousAt

private lemma contDiff_smoothRampAntideriv : ContDiff ℝ 3 smoothRampAntideriv := by
  have hd : deriv smoothRampAntideriv = Real.smoothTransition :=
    funext fun w ↦ (hasDerivAt_smoothRampAntideriv w).deriv
  have hc : ContDiff ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) smoothRampAntideriv :=
    (contDiff_succ_iff_deriv (n := 2)).mpr
      ⟨fun w ↦ (hasDerivAt_smoothRampAntideriv w).differentiableAt, by simp,
        by rw [hd]; exact Real.smoothTransition.contDiff⟩
  simpa using hc

private def smoothRamp1D (a b η t : ℝ) : ℝ :=
  (η / (b - a)) * (smoothRampAntideriv ((b - t) / η) - smoothRampAntideriv ((a - t) / η))

private lemma smoothRamp1D_eq_integral {a b η : ℝ} (t : ℝ) :
    smoothRamp1D a b η t =
      (η / (b - a)) * ∫ v in ((a - t) / η)..((b - t) / η), Real.smoothTransition v := by
  unfold smoothRamp1D smoothRampAntideriv
  congr 1
  have hi1 := Real.smoothTransition.continuous.intervalIntegrable (μ := volume) 0 ((a - t) / η)
  have hi2 := Real.smoothTransition.continuous.intervalIntegrable (μ := volume)
    ((a - t) / η) ((b - t) / η)
  linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]

private lemma contDiff_smoothRamp1D (a b η : ℝ) : ContDiff ℝ 3 (smoothRamp1D a b η) := by
  unfold smoothRamp1D
  exact contDiff_const.mul
    ((contDiff_smoothRampAntideriv.comp (by fun_prop)).sub
      (contDiff_smoothRampAntideriv.comp (by fun_prop)))

private lemma hasDerivAt_smoothRamp1D {a b η : ℝ} (hab : a < b) (hη : 0 < η) (t : ℝ) :
    HasDerivAt (smoothRamp1D a b η)
      (-(Real.smoothTransition ((b - t) / η) - Real.smoothTransition ((a - t) / η)) /
        (b - a)) t := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hb_d : HasDerivAt (fun s : ℝ ↦ (b - s) / η) (-η⁻¹) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).const_sub b).mul_const η⁻¹
  have ha_d : HasDerivAt (fun s : ℝ ↦ (a - s) / η) (-η⁻¹) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' t).const_sub a).mul_const η⁻¹
  have hd := (((hasDerivAt_smoothRampAntideriv ((b - t) / η)).comp t hb_d).fun_sub
    ((hasDerivAt_smoothRampAntideriv ((a - t) / η)).comp t ha_d)).const_mul (η / (b - a))
  refine hd.congr_deriv ?_
  field_simp [hba, hη.ne']; ring

private lemma smoothRamp1D_properties {a b η : ℝ} (hab : a < b) (hη : 0 < η) :
    (∀ t, 0 ≤ smoothRamp1D a b η t ∧ smoothRamp1D a b η t ≤ 1) ∧
    (∀ t, t ≤ a - η → smoothRamp1D a b η t = 1) ∧
    (∀ t, b ≤ t → smoothRamp1D a b η t = 0) ∧
    (∀ t, |deriv (smoothRamp1D a b η) t| ≤ (b - a)⁻¹) ∧
    (∀ t, t < a - η ∨ b < t → deriv (smoothRamp1D a b η) t = 0) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcoef : 0 < η / (b - a) := div_pos hη hba
  have hle_ab : ∀ t, (a - t) / η ≤ (b - t) / η := fun t ↦
    div_le_div_of_nonneg_right (by linarith) hη.le
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [smoothRamp1D_eq_integral]
    have hlo : 0 ≤ ∫ v in ((a - t) / η)..((b - t) / η), Real.smoothTransition v :=
      intervalIntegral.integral_nonneg (hle_ab t) fun v _ ↦ Real.smoothTransition.nonneg v
    have hhi : (∫ v in ((a - t) / η)..((b - t) / η), Real.smoothTransition v) ≤
        ((b - t) / η - (a - t) / η) := by
      calc (∫ v in ((a - t) / η)..((b - t) / η), Real.smoothTransition v)
          ≤ ∫ _v in ((a - t) / η)..((b - t) / η), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (hle_ab t)
              (Real.smoothTransition.continuous.intervalIntegrable _ _)
              intervalIntegrable_const fun v _ ↦ Real.smoothTransition.le_one v
        _ = (b - t) / η - (a - t) / η := by simp
    refine ⟨mul_nonneg hcoef.le hlo, ?_⟩
    calc (η / (b - a)) * ∫ v in ((a - t) / η)..((b - t) / η), Real.smoothTransition v
        ≤ (η / (b - a)) * ((b - t) / η - (a - t) / η) :=
          mul_le_mul_of_nonneg_left hhi hcoef.le
      _ = 1 := by field_simp [hba.ne', hη.ne']; ring
  · rw [smoothRamp1D_eq_integral]
    have h1 : 1 ≤ (a - t) / η := (one_le_div hη).mpr (by linarith)
    have hint : (∫ v in ((a - t) / η)..((b - t) / η), Real.smoothTransition v) =
        (b - t) / η - (a - t) / η := by
      rw [intervalIntegral.integral_of_le (hle_ab t)]
      have heq : EqOn Real.smoothTransition (fun _ ↦ (1 : ℝ))
          (Ioc ((a - t) / η) ((b - t) / η)) := fun v hv ↦
        Real.smoothTransition.one_of_one_le (h1.trans hv.1.le)
      rw [setIntegral_congr_fun measurableSet_Ioc heq]
      simp [sub_nonneg.mpr (hle_ab t)]
    rw [hint]; field_simp [hba.ne', hη.ne']; ring
  · rw [smoothRamp1D_eq_integral]
    have h0 : (b - t) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    have hint : (∫ v in ((a - t) / η)..((b - t) / η), Real.smoothTransition v) = 0 := by
      rw [intervalIntegral.integral_of_le (hle_ab t)]
      have heq : EqOn Real.smoothTransition (fun _ ↦ (0 : ℝ))
          (Ioc ((a - t) / η) ((b - t) / η)) := fun v hv ↦
        Real.smoothTransition.zero_of_nonpos (hv.2.trans h0)
      rw [setIntegral_congr_fun measurableSet_Ioc heq]; simp
    rw [hint, mul_zero]
  · rw [(hasDerivAt_smoothRamp1D hab hη t).deriv, abs_div, abs_neg, abs_of_pos hba]
    have hmono : Real.smoothTransition ((a - t) / η) ≤ Real.smoothTransition ((b - t) / η) :=
      Real.smoothTransition.monotone (hle_ab t)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), ← one_div]
    refine div_le_div_of_nonneg_right ?_ hba.le
    linarith [Real.smoothTransition.nonneg ((a - t) / η),
      Real.smoothTransition.le_one ((b - t) / η)]
  · rw [(hasDerivAt_smoothRamp1D hab hη t).deriv]
    rcases ht with hlt | hgt
    · have h1 : 1 ≤ (a - t) / η := (one_le_div hη).mpr (by linarith)
      rw [Real.smoothTransition.one_of_one_le h1,
        Real.smoothTransition.one_of_one_le (h1.trans (hle_ab t))]
      ring
    · have h0 : (b - t) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      rw [Real.smoothTransition.zero_of_nonpos h0,
        Real.smoothTransition.zero_of_nonpos ((hle_ab t).trans h0)]
      ring

private def softDistAtom {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(‖x - y‖ ^ 2 + σ ^ 2)

private lemma softDistAtom_properties {n : ℕ} (y : EuclideanSpace ℝ (Fin n))
    {σ : ℝ} (hσ : 0 < σ) :
    ContDiff ℝ 3 (softDistAtom y σ) ∧
    (∀ x, ‖x - y‖ ≤ softDistAtom y σ x ∧ softDistAtom y σ x ≤ ‖x - y‖ + σ) ∧
    (∀ x, ‖fderiv ℝ (softDistAtom y σ) x‖ ≤ 1) := by
  have hpos : ∀ x, 0 < ‖x - y‖ ^ 2 + σ ^ 2 := fun _ ↦ by positivity
  have hinner_cd : ContDiff ℝ 3 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ 2 + σ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hcd : ContDiff ℝ 3 (softDistAtom y σ) :=
    hinner_cd.sqrt fun x ↦ (hpos x).ne'
  refine ⟨hcd, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · dsimp [softDistAtom]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg σ]))
  · dsimp [softDistAtom]
    refine (Real.sqrt_le_sqrt (show ‖x - y‖ ^ 2 + σ ^ 2 ≤ (‖x - y‖ + σ) ^ 2 by
      nlinarith [norm_nonneg (x - y), hσ.le])).trans_eq
      (Real.sqrt_sq (add_nonneg (norm_nonneg _) hσ.le))
  · have hfd_nsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2 + σ ^ 2)
        ((2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - y))) x := by
      have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z - y)
          (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const y
      have hinner_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z - y‖ ^ 2)
          ((2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (x - y))) x := by
        simp_rw [← real_inner_self_eq_norm_sq]
        refine (hsub.inner ℝ hsub).congr_fderiv ?_
        ext v; simp [inner_sub_left, inner_sub_right, real_inner_comm]; ring
      simpa using hinner_fd.add_const (σ ^ 2)
    have hfd : HasFDerivAt (softDistAtom y σ) _ x :=
      (Real.hasDerivAt_sqrt (hpos x).ne').comp_hasFDerivAt x hfd_nsq
    rw [hfd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, one_mul,
      Real.norm_eq_abs]
    have hden : 0 < √(‖x - y‖ ^ 2 + σ ^ 2) := Real.sqrt_pos.mpr (hpos x)
    have hcs : |⟪x - y, v⟫| ≤ ‖x - y‖ * ‖v‖ := abs_real_inner_le_norm (x - y) v
    have hxy_le : ‖x - y‖ ≤ √(‖x - y‖ ^ 2 + σ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg σ]))
    have hinv_pos : 0 < (2 * √(‖x - y‖ ^ 2 + σ ^ 2))⁻¹ := by positivity
    rw [one_div, abs_mul, abs_mul, abs_of_pos hinv_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (2 * √(‖x - y‖ ^ 2 + σ ^ 2))⁻¹ * (2 * |⟪x - y, v⟫|)
        = |⟪x - y, v⟫| / √(‖x - y‖ ^ 2 + σ ^ 2) := by field_simp [hden.ne']
      _ ≤ (‖x - y‖ * ‖v‖) / √(‖x - y‖ ^ 2 + σ ^ 2) :=
          div_le_div_of_nonneg_right hcs hden.le
      _ ≤ (√(‖x - y‖ ^ 2 + σ ^ 2) * ‖v‖) / √(‖x - y‖ ^ 2 + σ ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy_le (norm_nonneg v)) hden.le
      _ = ‖v‖ := mul_div_cancel_left₀ ‖v‖ hden.ne'

private def finsetMinDist {n : ℕ} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (M : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Finset.range (M + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M))
    fun m ↦ ‖x - pts m‖

private def softMinDist {n : ℕ} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (M : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let β : ℝ := ((M : ℝ) + 1) ^ 2
  let σ : ℝ := ((M : ℝ) + 1)⁻¹
  (-(β⁻¹)) * Real.log (∑ m ∈ Finset.range (M + 1), Real.exp (-β * softDistAtom (pts m) σ x))

private lemma softMinDist_properties {n : ℕ} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (M : ℕ) :
    ContDiff ℝ 3 (softMinDist pts M) ∧
    (∀ x, finsetMinDist pts M x - Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2 ≤
        softMinDist pts M x ∧
      softMinDist pts M x ≤ finsetMinDist pts M x + ((M : ℝ) + 1)⁻¹) ∧
    (∀ x, ‖fderiv ℝ (softMinDist pts M) x‖ ≤ 1) := by
  set β : ℝ := ((M : ℝ) + 1) ^ 2
  set σ : ℝ := ((M : ℝ) + 1)⁻¹
  have hM_pos : 0 < (M : ℝ) + 1 := by positivity
  have hβ : 0 < β := by positivity
  have hσ : 0 < σ := by positivity
  let dM : EuclideanSpace ℝ (Fin n) → ℝ := finsetMinDist pts M
  let S : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ∑ m ∈ Finset.range (M + 1), Real.exp (-β * softDistAtom (pts m) σ x)
  have hS_pos : ∀ x, 0 < S x := fun _ ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have hatom := fun m ↦ softDistAtom_properties (pts m) hσ
  have hS_cd : ContDiff ℝ 3 S :=
    ContDiff.sum fun m _ ↦ Real.contDiff_exp.comp (contDiff_const.mul (hatom m).1)
  have hcd : ContDiff ℝ 3 (softMinDist pts M) := by
    unfold softMinDist
    exact contDiff_const.mul (hS_cd.log fun x ↦ (hS_pos x).ne')
  refine ⟨hcd, fun x ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · have hterm_le : ∀ m ∈ Finset.range (M + 1),
        Real.exp (-β * softDistAtom (pts m) σ x) ≤ Real.exp (-β * dM x) := fun m hm ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hd_le : dM x ≤ softDistAtom (pts m) σ x :=
        (Finset.inf'_le _ hm).trans ((hatom m).2.1 x).1
      nlinarith
    have hsum_le : S x ≤ ((M : ℝ) + 1) * Real.exp (-β * dM x) := by
      calc S x ≤ ∑ _m ∈ Finset.range (M + 1), Real.exp (-β * dM x) :=
            Finset.sum_le_sum hterm_le
        _ = ((M : ℝ) + 1) * Real.exp (-β * dM x) := by
            simp [Finset.card_range, Nat.cast_add, Nat.cast_one]
    have hlog_le : Real.log (S x) ≤ Real.log ((M : ℝ) + 1) + (-β * dM x) := by
      calc Real.log (S x) ≤ Real.log (((M : ℝ) + 1) * Real.exp (-β * dM x)) :=
            Real.log_le_log (hS_pos x) hsum_le
        _ = Real.log ((M : ℝ) + 1) + (-β * dM x) := by
            rw [Real.log_mul hM_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    unfold softMinDist
    change finsetMinDist pts M x - Real.log ((M : ℝ) + 1) / β ≤ -(β⁻¹) * Real.log (S x)
    rw [div_eq_mul_inv]
    have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hβ.le)
    have hcancel : β⁻¹ * (-β * dM x) = -dM x := by field_simp [hβ.ne']
    linarith
  · obtain ⟨m₀, hm₀, hm₀_eq⟩ :=
      Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M))
        (fun m ↦ ‖x - pts m‖)
    have hS_ge : Real.exp (-β * (dM x + σ)) ≤ S x := by
      calc Real.exp (-β * (dM x + σ))
          ≤ Real.exp (-β * softDistAtom (pts m₀) σ x) := by
            refine Real.exp_le_exp.mpr ?_
            have hhi : softDistAtom (pts m₀) σ x ≤ dM x + σ := by
              dsimp [dM, finsetMinDist]; rw [hm₀_eq]; exact ((hatom m₀).2.1 x).2
            nlinarith
        _ ≤ S x := Finset.single_le_sum (f := fun m ↦ Real.exp (-β * softDistAtom (pts m) σ x))
            (fun _ _ ↦ (Real.exp_pos _).le) hm₀
    have hlog_ge : -β * (dM x + σ) ≤ Real.log (S x) := by
      simpa using Real.log_le_log (Real.exp_pos _) hS_ge
    unfold softMinDist
    change -(β⁻¹) * Real.log (S x) ≤ finsetMinDist pts M x + σ
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hβ.le)
    have hcancel : β⁻¹ * (-β * (dM x + σ)) = -(dM x + σ) := by field_simp [hβ.ne']
    linarith
  · have hatom_fd : ∀ m, HasFDerivAt (softDistAtom (pts m) σ)
        (fderiv ℝ (softDistAtom (pts m) σ) x) x := fun m ↦
      (((hatom m).1.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
    have hexp_fd : ∀ m, HasFDerivAt (fun z ↦ Real.exp (-β * softDistAtom (pts m) σ z))
        (Real.exp (-β * softDistAtom (pts m) σ x) •
          ((-β) • fderiv ℝ (softDistAtom (pts m) σ) x)) x := fun m ↦
      (Real.hasDerivAt_exp _).comp_hasFDerivAt x ((hatom_fd m).const_smul (-β))
    have hS_fd : HasFDerivAt S
        (∑ m ∈ Finset.range (M + 1), Real.exp (-β * softDistAtom (pts m) σ x) •
          ((-β) • fderiv ℝ (softDistAtom (pts m) σ) x)) x := by
      have hfn : (∑ m ∈ Finset.range (M + 1),
          fun z ↦ Real.exp (-β * softDistAtom (pts m) σ z)) = S := by
        ext z; simp [S]
      rw [← hfn]
      exact HasFDerivAt.sum fun m _ ↦ hexp_fd m
    have hlog_fd :=
      ((Real.hasDerivAt_log (hS_pos x).ne').comp_hasFDerivAt x hS_fd).const_smul (-(β⁻¹))
    have hsm_eq : softMinDist pts M = -(β⁻¹) • (Real.log ∘ S) := by
      ext z; unfold softMinDist; simp [S, β, σ]
    rw [hsm_eq, hlog_fd.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    simp only [smul_apply, sum_apply, smul_eq_mul, Real.norm_eq_abs]
    have hsimp : -(β⁻¹) * ((S x)⁻¹ * ∑ m ∈ Finset.range (M + 1),
        Real.exp (-β * softDistAtom (pts m) σ x) *
          (-β * fderiv ℝ (softDistAtom (pts m) σ) x v)) =
        (∑ m ∈ Finset.range (M + 1),
          Real.exp (-β * softDistAtom (pts m) σ x) *
            fderiv ℝ (softDistAtom (pts m) σ) x v) / S x := by
      rw [← mul_assoc, mul_comm (-(β⁻¹)) (S x)⁻¹, mul_assoc, Finset.mul_sum]
      have h1 : ∀ m, -(β⁻¹) * (Real.exp (-β * softDistAtom (pts m) σ x) *
          (-β * fderiv ℝ (softDistAtom (pts m) σ) x v)) =
          Real.exp (-β * softDistAtom (pts m) σ x) *
            fderiv ℝ (softDistAtom (pts m) σ) x v := fun _ ↦ by field_simp [hβ.ne']
      simp_rw [h1]; rw [inv_mul_eq_div]
    rw [hsimp, abs_div, abs_of_pos (hS_pos x)]
    refine (div_le_iff₀ (hS_pos x)).mpr ?_
    calc |∑ m ∈ Finset.range (M + 1),
            Real.exp (-β * softDistAtom (pts m) σ x) *
              fderiv ℝ (softDistAtom (pts m) σ) x v|
        ≤ ∑ m ∈ Finset.range (M + 1),
            Real.exp (-β * softDistAtom (pts m) σ x) *
              |fderiv ℝ (softDistAtom (pts m) σ) x v| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ ∑ m ∈ Finset.range (M + 1),
            Real.exp (-β * softDistAtom (pts m) σ x) * ‖v‖ := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          calc |fderiv ℝ (softDistAtom (pts m) σ) x v|
              = ‖fderiv ℝ (softDistAtom (pts m) σ) x v‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ (softDistAtom (pts m) σ) x‖ * ‖v‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ((hatom m).2.2 x) (norm_nonneg v)
            _ = ‖v‖ := one_mul ‖v‖
      _ = ‖v‖ * S x := by rw [← Finset.sum_mul, mul_comm]

/-- Single-$M$, fixed-$\varepsilon$ Bakry–Ledoux ramp bound. -/
private lemma softMinDist_eps_ramp_bound {n : ℕ} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (M : ℕ)
    {a' b' η : ℝ} (hab' : a' < b') (hη : 0 < η) (j : ℕ) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let ε : ℝ := ((j : ℝ) + 3)⁻¹
    gaussianIsoperimetricProfile
      (∫ x, (ε + (1 - 2 * ε) * smoothRamp1D a' b' η (softMinDist pts M x)) ∂μ) ≤
      ((√(2 * π))⁻¹ + (b' - a')⁻¹) *
        μ.real {x | a' - η ≤ softMinDist pts M x ∧ softMinDist pts M x ≤ b'} +
        gaussianIsoperimetricProfile ε := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let rFun := smoothRamp1D a' b' η
  have hramp := smoothRamp1D_properties hab' hη
  have hsM := softMinDist_properties pts M
  have hshell_meas : MeasurableSet {x | a' - η ≤ softMinDist pts M x ∧ softMinDist pts M x ≤ b'} :=
    (isClosed_le continuous_const hsM.1.continuous).inter
      (isClosed_le hsM.1.continuous continuous_const) |>.measurableSet
  set ε : ℝ := ((j : ℝ) + 3)⁻¹
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 / 2 := by
    dsimp [ε]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ε + (1 - 2 * ε) * rFun (softMinDist pts M x)
  have hf_cd : ContDiff ℝ 3 f :=
    contDiff_const.add (contDiff_const.mul ((contDiff_smoothRamp1D a' b' η).comp hsM.1))
  have hf_bds : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε := fun x ↦ by
    have hr := hramp.1 (softMinDist pts M x)
    exact ⟨by nlinarith, by nlinarith⟩
  have hneM := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M)
  let Pmax : ℝ := (Finset.range (M + 1)).sup' hneM fun m ↦ ‖pts m‖
  let R₀ : ℝ := max (Pmax + max b' 0 + 1 + Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2) 0
  have hf_const : ∀ x, R₀ < ‖x‖ → f x = ε := fun x hx ↦ by
    have hx' : Pmax + max b' 0 + 1 + Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2 < ‖x‖ :=
      (le_max_left _ 0).trans_lt hx
    have h0_mem : 0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
    have hp0 : ‖pts 0‖ ≤ Pmax := Finset.le_sup' (fun m ↦ ‖pts m‖) h0_mem
    have htri : ‖x‖ - ‖pts 0‖ ≤ ‖x - pts 0‖ := norm_sub_norm_le x (pts 0)
    have hinf : finsetMinDist pts M x ≤ ‖x - pts 0‖ := Finset.inf'_le (fun m ↦ ‖x - pts m‖) h0_mem
    have hall_gt : ∀ m ∈ Finset.range (M + 1), max b' 0 + 1 +
        Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2 < ‖x - pts m‖ := fun m hm ↦ by
      have hpm : ‖pts m‖ ≤ Pmax := Finset.le_sup' (fun k ↦ ‖pts k‖) hm
      have ht : ‖x‖ - ‖pts m‖ ≤ ‖x - pts m‖ := norm_sub_norm_le x (pts m)
      linarith
    have hdM_gt : max b' 0 + 1 + Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2 <
        finsetMinDist pts M x := (Finset.lt_inf'_iff hneM).mpr hall_gt
    have hsM_gt : b' < softMinDist pts M x := by
      have hlo := (hsM.2.1 x).1
      have hb_le : b' ≤ max b' 0 := le_max_left b' 0
      linarith
    dsimp [f, rFun]
    rw [hramp.2.2.1 _ hsM_gt.le, mul_zero, add_zero]
  have hBL := gaussianIsoperimetricProfile_integral_stdGaussian_le hf_cd hε0 hε1
    hf_bds hf_const
  have hpt : ∀ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ≤
      Set.indicator {z | a' - η ≤ softMinDist pts M z ∧ softMinDist pts M z ≤ b'}
        (fun _ ↦ (√(2 * π))⁻¹ + (b' - a')⁻¹) x + gaussianIsoperimetricProfile ε := fun x ↦ by
    have hf_fd : HasFDerivAt f
        (((1 - 2 * ε) * deriv rFun (softMinDist pts M x)) • fderiv ℝ (softMinDist pts M) x) x := by
      have h1 : HasDerivAt (fun t ↦ ε + (1 - 2 * ε) * rFun t)
          ((1 - 2 * ε) * deriv rFun (softMinDist pts M x)) (softMinDist pts M x) := by
        simpa using (((contDiff_smoothRamp1D a' b' η).differentiable (by norm_num) _).hasDerivAt
          |>.const_mul (1 - 2 * ε)).const_add ε
      exact h1.comp_hasFDerivAt x (hsM.1.differentiable (by norm_num) x).hasFDerivAt
    by_cases hmem : x ∈ {z | a' - η ≤ softMinDist pts M z ∧ softMinDist pts M z ≤ b'}
    · rw [Set.indicator_of_mem hmem]
      have hn_le : ‖fderiv ℝ f x‖ ≤ (b' - a')⁻¹ := by
        rw [hf_fd.fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by linarith : 0 < 1 - 2 * ε)]
        have h12_le : 1 - 2 * ε ≤ 1 := by linarith
        have hdr_le := hramp.2.2.2.1 (softMinDist pts M x)
        have hds_le := hsM.2.2 x
        calc (1 - 2 * ε) * |deriv rFun (softMinDist pts M x)| * ‖fderiv ℝ (softMinDist pts M) x‖
            ≤ 1 * (b' - a')⁻¹ * 1 := by gcongr
          _ = (b' - a')⁻¹ := by ring
      have hI_le := gaussianIsoperimetricProfile_le_inv_sqrt_two_pi (f x)
      have hba_pos : 0 ≤ (b' - a')⁻¹ := inv_nonneg.mpr (sub_pos.mpr hab').le
      have hI2 : gaussianIsoperimetricProfile (f x) ^ 2 ≤ ((√(2 * π))⁻¹) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (gaussianIsoperimetricProfile_nonneg _),
          abs_of_nonneg (by positivity)]; exact hI_le)
      have hn2 : ‖fderiv ℝ f x‖ ^ 2 ≤ ((b' - a')⁻¹) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hba_pos]; exact hn_le)
      calc √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2)
          ≤ (√(2 * π))⁻¹ + (b' - a')⁻¹ :=
            (Real.sqrt_le_sqrt
              (by nlinarith [(by positivity : 0 ≤ (√(2 * π))⁻¹), hba_pos])).trans_eq
              (Real.sqrt_sq (by positivity))
        _ ≤ ((√(2 * π))⁻¹ + (b' - a')⁻¹) + gaussianIsoperimetricProfile ε :=
            le_add_of_nonneg_right (gaussianIsoperimetricProfile_nonneg ε)
    · rw [Set.indicator_of_notMem hmem, zero_add]
      have hout : softMinDist pts M x < a' - η ∨ b' < softMinDist pts M x := by
        simpa only [Set.mem_ofPred_eq, not_and_or, not_le] using hmem
      have hfd0 : fderiv ℝ f x = 0 := by
        rw [hf_fd.fderiv, hramp.2.2.2.2 _ hout, mul_zero, zero_smul]
      rw [hfd0, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (gaussianIsoperimetricProfile_nonneg _)]
      rcases hout with hlt | hgt
      · have hfx : f x = 1 - ε := by dsimp [f, rFun]; rw [hramp.2.1 _ hlt.le]; ring
        rw [hfx, gaussianIsoperimetricProfile_one_sub]
      · have hfx : f x = ε := by dsimp [f, rFun]; rw [hramp.2.2.1 _ hgt.le]; ring
        rw [hfx]
  have hint_lhs : Integrable (fun x ↦
      √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2)) μ := by
    have hfc : Continuous fun x ↦ √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) :=
      Real.continuous_sqrt.comp
        (((continuous_gaussianIsoperimetricProfile.comp hf_cd.continuous).pow 2).add
        ((continuous_norm.comp ((hf_cd.fderiv_right (m := 2) (by norm_num)).continuous)).pow 2))
    refine Integrable.of_bound hfc.aestronglyMeasurable
      ((√(2 * π))⁻¹ + (b' - a')⁻¹ + gaussianIsoperimetricProfile ε) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (hpt x).trans ?_
    by_cases hm : x ∈ {z | a' - η ≤ softMinDist pts M z ∧ softMinDist pts M z ≤ b'}
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      linarith [add_nonneg (by positivity : (0 : ℝ) ≤ (√(2 * π))⁻¹)
        (inv_nonneg.mpr (sub_pos.mpr hab').le)]
  have hint_ind : Integrable
      (Set.indicator {z | a' - η ≤ softMinDist pts M z ∧ softMinDist pts M z ≤ b'}
        (fun _ ↦ (√(2 * π))⁻¹ + (b' - a')⁻¹)) μ :=
    (integrable_const _).indicator hshell_meas
  calc gaussianIsoperimetricProfile (∫ x, f x ∂μ)
      ≤ ∫ x, √(gaussianIsoperimetricProfile (f x) ^ 2 + ‖fderiv ℝ f x‖ ^ 2) ∂μ := hBL
    _ ≤ ∫ x, (Set.indicator {z | a' - η ≤ softMinDist pts M z ∧ softMinDist pts M z ≤ b'}
          (fun _ ↦ (√(2 * π))⁻¹ + (b' - a')⁻¹) x + gaussianIsoperimetricProfile ε) ∂μ :=
        integral_mono hint_lhs (hint_ind.add (integrable_const _)) hpt
    _ = ((√(2 * π))⁻¹ + (b' - a')⁻¹) *
          μ.real {z | a' - η ≤ softMinDist pts M z ∧ softMinDist pts M z ≤ b'} +
          gaussianIsoperimetricProfile ε := by
        rw [integral_add hint_ind (integrable_const _), integral_indicator hshell_meas,
          setIntegral_const, integral_const]; simp [mul_comm]

/-- Single-$M$ Bakry–Ledoux ramp bound after sending $\varepsilon \to 0^+$. -/
private lemma softMinDist_ramp_bound {n : ℕ} (pts : ℕ → EuclideanSpace ℝ (Fin n)) (M : ℕ)
    {a' b' η : ℝ} (hab' : a' < b') (hη : 0 < η) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    gaussianIsoperimetricProfile (∫ x, smoothRamp1D a' b' η (softMinDist pts M x) ∂μ) ≤
      ((√(2 * π))⁻¹ + (b' - a')⁻¹) *
        μ.real {x | a' - η ≤ softMinDist pts M x ∧ softMinDist pts M x ≤ b'} := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let rFun := smoothRamp1D a' b' η
  have hramp := smoothRamp1D_properties hab' hη
  have hsM := softMinDist_properties pts M
  have hrFun_c : Continuous rFun := (contDiff_smoothRamp1D a' b' η).continuous
  have hint_r : Integrable (fun x ↦ rFun (softMinDist pts M x)) μ :=
    Integrable.of_bound (hrFun_c.comp hsM.1.continuous).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hramp.1 _).1]; exact (hramp.1 _).2)
  have hε0 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlhs : Tendsto (fun j : ℕ ↦ gaussianIsoperimetricProfile
      (∫ x, (((j : ℝ) + 3)⁻¹ + (1 - 2 * ((j : ℝ) + 3)⁻¹) * rFun (softMinDist pts M x)) ∂μ))
      atTop (𝓝 (gaussianIsoperimetricProfile (∫ x, rFun (softMinDist pts M x) ∂μ))) := by
    refine continuous_gaussianIsoperimetricProfile.continuousAt.tendsto.comp ?_
    have hrew : ∀ j : ℕ,
        (∫ x, (((j : ℝ) + 3)⁻¹ + (1 - 2 * ((j : ℝ) + 3)⁻¹) * rFun (softMinDist pts M x)) ∂μ) =
          ((j : ℝ) + 3)⁻¹ + (1 - 2 * ((j : ℝ) + 3)⁻¹) * ∫ x, rFun (softMinDist pts M x) ∂μ :=
      fun j ↦ by
        rw [integral_add (integrable_const _) (hint_r.const_mul _),
          integral_const_mul, integral_const]; simp
    simp_rw [hrew]
    have h12 : Tendsto (fun j : ℕ ↦ (1 : ℝ) - 2 * ((j : ℝ) + 3)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hε0.const_mul 2)
    simpa using hε0.add (h12.mul tendsto_const_nhds)
  have hrhs : Tendsto (fun j : ℕ ↦ ((√(2 * π))⁻¹ + (b' - a')⁻¹) *
        μ.real {x | a' - η ≤ softMinDist pts M x ∧ softMinDist pts M x ≤ b'} +
        gaussianIsoperimetricProfile (((j : ℝ) + 3)⁻¹))
      atTop (𝓝 (((√(2 * π))⁻¹ + (b' - a')⁻¹) *
        μ.real {x | a' - η ≤ softMinDist pts M x ∧ softMinDist pts M x ≤ b'})) := by
    have hI0 : Tendsto (fun j : ℕ ↦ gaussianIsoperimetricProfile (((j : ℝ) + 3)⁻¹))
        atTop (𝓝 0) := by
      have hcomp := (continuous_gaussianIsoperimetricProfile.tendsto 0).comp hε0
      rwa [gaussianIsoperimetricProfile_zero] at hcomp
    simpa using tendsto_const_nhds.add hI0
  exact le_of_tendsto_of_tendsto hlhs hrhs
    (.of_forall (softMinDist_eps_ramp_bound pts M hab' hη))

private lemma tendsto_softMinDist_infDist {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    {ptsK : ℕ → K} (hdense : DenseRange ptsK) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun M ↦ softMinDist (fun m ↦ (ptsK m).val) M x) atTop (𝓝 (infDist x K)) := by
  let pts : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ (ptsK m).val
  let dM : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := finsetMinDist pts
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hzK, hxz⟩ := (infDist_lt_iff hK_ne).mp
    (show infDist x K < infDist x K + ε / 3 by linarith)
  obtain ⟨m₀, hm₀⟩ :=
    (Metric.mem_closure_range_iff.mp (hdense ⟨z, hzK⟩)) (ε / 3) (by positivity)
  rw [Subtype.dist_eq, dist_eq_norm] at hm₀
  have hpts_m0 : ‖x - pts m₀‖ < infDist x K + 2 * ε / 3 := by
    have htri : ‖x - pts m₀‖ ≤ ‖x - z‖ + ‖z - pts m₀‖ := norm_sub_le_norm_sub_add_norm_sub x z _
    rw [dist_eq_norm] at hxz; linarith [norm_sub_rev (pts m₀) z]
  have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlog : Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun M ↦ div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M]))
        (sq_nonneg _)) fun M ↦ ?_
    have hp : 0 < (M : ℝ) + 1 := by positivity
    have hl : Real.log ((M : ℝ) + 1) ≤ (M : ℝ) + 1 :=
      (Real.log_le_sub_one_of_pos hp).trans (by linarith)
    exact (div_le_div_of_nonneg_right hl (sq_nonneg _)).trans_eq (by field_simp [hp.ne'])
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (by simpa using hlog.max hinv))
    (ε / 3) (by positivity)
  refine ⟨max m₀ N₁, fun M hM ↦ ?_⟩
  have hm_le : m₀ ∈ Finset.range (M + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_max_left m₀ N₁).trans hM))
  have hd_lo : infDist x K ≤ dM M x :=
    Finset.le_inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M)) (fun m ↦ ‖x - pts m‖)
      fun m _ ↦ by rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (ptsK m).property
  have hd_hi : dM M x < infDist x K + 2 * ε / 3 := (Finset.inf'_le _ hm_le).trans_lt hpts_m0
  have herr := hN₁ M ((le_max_right m₀ N₁).trans hM)
  have herr_nn : 0 ≤ max (Real.log ((M : ℝ) + 1) / ((M : ℝ) + 1) ^ 2) (((M : ℝ) + 1)⁻¹) :=
    le_max_of_le_right (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at herr
  have hs := (softMinDist_properties pts M).2.1 x
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hs.1, (le_max_left _ _).trans_lt herr],
    by linarith [hs.2, (le_max_right _ _).trans_lt herr]⟩

private lemma shell_indicator_tendsto_zero_outside {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    (hdM_tendsto : ∀ x, Tendsto (fun M ↦ softMinDist pts M x) atTop (𝓝 (infDist x K)))
    {α β δk : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hδk : 0 < δk)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ cthickening β K \ cthickening α K) :
    Tendsto (fun M ↦
      ({z | α + δk ≤ softMinDist pts M z ∧ softMinDist pts M z ≤ β - 2 * δk} : Set _).indicator
        (fun _ ↦ (1 : ℝ)) x) atTop (𝓝 0) := by
  have hout : infDist x K ≤ α ∨ β < infDist x K := by
    by_cases hb : x ∈ cthickening β K
    · left
      have hxa : x ∈ cthickening α K := by by_contra hna; exact hx ⟨hb, hna⟩
      exact (mem_cthickening_iff_infDist_le_of_nonempty hK_ne hα0).mp hxa
    · right
      exact lt_of_not_ge fun hle ↦
        hb ((mem_cthickening_iff_infDist_le_of_nonempty hK_ne (hα0.trans hαβ.le)).mpr hle)
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ?_)
  rcases hout with hle_α | hgt_β
  · obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hdM_tendsto x)) δk hδk
    refine ⟨N₀, fun M hM ↦ ?_⟩
    have hd := abs_lt.mp (by rw [← Real.dist_eq]; exact hN₀ M hM)
    have hlt : softMinDist pts M x < α + δk := by linarith
    exact (Set.indicator_of_notMem (s := {z | α + δk ≤ softMinDist pts M z ∧
      softMinDist pts M z ≤ β - 2 * δk}) (fun hm ↦ not_le_of_gt hlt hm.1) _).symm
  · have hgap : 0 < min ((infDist x K - β) / 2) δk := lt_min (by linarith) hδk
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (hdM_tendsto x)) _ hgap
    refine ⟨N₀, fun M hM ↦ ?_⟩
    have hd := abs_lt.mp (by rw [← Real.dist_eq]; exact (hN₀ M hM).trans_le (min_le_left _ _))
    have hgt : β - 2 * δk < softMinDist pts M x := by linarith
    exact (Set.indicator_of_notMem (s := {z | α + δk ≤ softMinDist pts M z ∧
      softMinDist pts M z ≤ β - 2 * δk}) (fun hm ↦ not_le_of_gt hgt hm.2) _).symm

private lemma cthickening_subinterval_seq_step {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    {pts : ℕ → EuclideanSpace ℝ (Fin n)}
    (hdM_tendsto : ∀ x, Tendsto (fun M ↦ softMinDist pts M x) atTop (𝓝 (infDist x K)))
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    let P : ℝ → ℝ := fun τ ↦ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening τ K)
    min (gaussianIsoperimetricProfile (P α)) (gaussianIsoperimetricProfile (P β)) ≤
      ((√(2 * π))⁻¹ + ((1 - 4 / ((k : ℝ) + 5)) * (β - α))⁻¹) * (P β - P α) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  let P : ℝ → ℝ := fun τ ↦ μ.real (cthickening τ K)
  have hba : 0 < β - α := sub_pos.mpr hαβ
  set δk : ℝ := (β - α) / ((k : ℝ) + 5)
  have hδk : 0 < δk := div_pos hba (by positivity)
  set a' : ℝ := α + 2 * δk
  set b' : ℝ := β - 2 * δk
  set η : ℝ := δk
  have hba'_eq : b' - a' = (1 - 4 / ((k : ℝ) + 5)) * (β - α) := by
    dsimp [a', b', δk]; have hk5 : (0 : ℝ) < (k : ℝ) + 5 := by positivity
    field_simp [hk5.ne']; ring
  have hab' : a' < b' := by
    have hk5 : (0 : ℝ) < (k : ℝ) + 5 := by positivity
    have hcoef_pos : 0 < 1 - 4 / ((k : ℝ) + 5) := by
      rw [sub_pos, div_lt_one hk5]; linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [mul_pos hcoef_pos hba, hba'_eq]
  let rFun := smoothRamp1D a' b' η
  have hramp := smoothRamp1D_properties hab' hδk
  have hrFun_c : Continuous rFun := (contDiff_smoothRamp1D a' b' η).continuous
  let shellM : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun M ↦
    {x | a' - η ≤ softMinDist pts M x ∧ softMinDist pts M x ≤ b'}
  let targetShell : Set (EuclideanSpace ℝ (Fin n)) := cthickening β K \ cthickening α K
  have htarg_meas : MeasurableSet targetShell :=
    isClosed_cthickening.measurableSet.diff isClosed_cthickening.measurableSet
  have hpt_shell : ∀ x ∉ targetShell,
      Tendsto (fun M ↦ (shellM M).indicator (fun _ ↦ (1 : ℝ)) x) atTop (𝓝 0) := fun x hx ↦ by
    have ha_sub : a' - η = α + δk := by dsimp [a', η]; ring
    simpa [shellM, ha_sub, b'] using
      shell_indicator_tendsto_zero_outside hK_ne hdM_tendsto hα0 hαβ hδk hx
  have hint_lim : Tendsto (fun M ↦ ∫ x, rFun (softMinDist pts M x) ∂μ) atTop
      (𝓝 (∫ x, rFun (infDist x K) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun M ↦ (hrFun_c.comp (softMinDist_properties pts M).1.continuous).aestronglyMeasurable)
      (integrable_const 1)
      (fun _ ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hramp.1 _).1]; exact (hramp.1 _).2)
      (.of_forall fun x ↦ (hrFun_c.tendsto _).comp (hdM_tendsto x))
  have hint_r_inf : Integrable (fun x ↦ rFun (infDist x K)) μ :=
    Integrable.of_bound (hrFun_c.comp (continuous_infDist_pt K)).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hramp.1 _).1]; exact (hramp.1 _).2)
  have hmean_mem : (∫ x, rFun (infDist x K) ∂μ) ∈ Icc (P α) (P β) := by
    refine ⟨?_, ?_⟩
    · have hle : ∀ x, (cthickening α K).indicator (fun _ ↦ (1 : ℝ)) x ≤ rFun (infDist x K) :=
        fun x ↦ by
          by_cases hx : x ∈ cthickening α K
          · rw [Set.indicator_of_mem hx]; dsimp [rFun]
            rw [hramp.2.1 _ (by
              dsimp [a', η]
              linarith [(mem_cthickening_iff_infDist_le_of_nonempty hK_ne hα0).mp hx])]
          · rw [Set.indicator_of_notMem hx]; exact (hramp.1 _).1
      calc P α = ∫ x, (cthickening α K).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
            rw [integral_indicator isClosed_cthickening.measurableSet, setIntegral_const]; simp [P]
        _ ≤ ∫ x, rFun (infDist x K) ∂μ :=
            integral_mono ((integrable_const 1).indicator isClosed_cthickening.measurableSet)
              hint_r_inf hle
    · have hle : ∀ x, rFun (infDist x K) ≤ (cthickening β K).indicator (fun _ ↦ (1 : ℝ)) x :=
        fun x ↦ by
          by_cases hx : x ∈ cthickening β K
          · rw [Set.indicator_of_mem hx]; exact (hramp.1 _).2
          · rw [Set.indicator_of_notMem hx]
            have hnle : β < infDist x K := lt_of_not_ge fun h ↦
              hx ((mem_cthickening_iff_infDist_le_of_nonempty hK_ne (hα0.trans hαβ.le)).mpr h)
            dsimp [rFun]; rw [hramp.2.2.1 _ (by dsimp [b']; linarith)]
      calc ∫ x, rFun (infDist x K) ∂μ
          ≤ ∫ x, (cthickening β K).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
            integral_mono hint_r_inf
              ((integrable_const 1).indicator isClosed_cthickening.measurableSet) hle
        _ = P β := by
            rw [integral_indicator isClosed_cthickening.measurableSet, setIntegral_const]; simp [P]
  let domM : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun M x ↦
    max ((shellM M).indicator (fun _ ↦ (1 : ℝ)) x) (targetShell.indicator (fun _ ↦ (1 : ℝ)) x)
  have hdom_tendsto : ∀ x, Tendsto (fun M ↦ domM M x) atTop
      (𝓝 (targetShell.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
    by_cases hx : x ∈ targetShell
    · refine tendsto_const_nhds.congr fun M ↦ ?_
      dsimp [domM]; rw [Set.indicator_of_mem hx]
      exact (max_eq_right (by by_cases hm : x ∈ shellM M <;> simp [hm])).symm
    · dsimp [domM]; rw [Set.indicator_of_notMem hx]
      simpa using (hpt_shell x hx).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hsm_meas : ∀ M, MeasurableSet (shellM M) := fun M ↦
    ((isClosed_le continuous_const (softMinDist_properties pts M).1.continuous).inter
      (isClosed_le (softMinDist_properties pts M).1.continuous continuous_const)).measurableSet
  have hdom_norm : ∀ M x, ‖domM M x‖ ≤ 1 := fun M x ↦ by
    rw [Real.norm_eq_abs]; dsimp [domM]
    rw [abs_of_nonneg (le_max_of_le_right (by by_cases h : x ∈ targetShell <;> simp [h]))]
    exact max_le (by by_cases h : x ∈ shellM M <;> simp [h])
      (by by_cases h : x ∈ targetShell <;> simp [h])
  have hdom_int_lim : Tendsto (fun M ↦ ∫ x, domM M x ∂μ) atTop
      (𝓝 (∫ x, targetShell.indicator (fun _ ↦ (1 : ℝ)) x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun M ↦ ((measurable_const.indicator (hsm_meas M)).max
        (measurable_const.indicator htarg_meas)).aestronglyMeasurable)
      (integrable_const 1) (fun M ↦ .of_forall (hdom_norm M)) (.of_forall hdom_tendsto)
  have hshell_le_dom : ∀ M, μ.real (shellM M) ≤ ∫ x, domM M x ∂μ := fun M ↦ by
    have hdom_i : Integrable (domM M) μ := Integrable.of_bound
      (((measurable_const.indicator (hsm_meas M)).max
        (measurable_const.indicator htarg_meas)).aestronglyMeasurable) 1 (.of_forall (hdom_norm M))
    calc μ.real (shellM M)
        = ∫ x, (shellM M).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
            rw [integral_indicator (hsm_meas M), setIntegral_const]; simp
      _ ≤ ∫ x, domM M x ∂μ :=
            integral_mono ((integrable_const 1).indicator (hsm_meas M)) hdom_i
              fun _ ↦ le_max_left _ _
  have htarg_eval : (∫ x, targetShell.indicator (fun _ ↦ (1 : ℝ)) x ∂μ) = P β - P α := by
    rw [integral_indicator htarg_meas, setIntegral_const, smul_eq_mul, mul_one]
    exact measureReal_sdiff (cthickening_mono hαβ.le K) isClosed_cthickening.measurableSet
  have hineq_lim : gaussianIsoperimetricProfile (∫ x, rFun (infDist x K) ∂μ) ≤
      ((√(2 * π))⁻¹ + (b' - a')⁻¹) * (P β - P α) := by
    have hlhs := continuous_gaussianIsoperimetricProfile.continuousAt.tendsto.comp hint_lim
    have hrhs : Tendsto (fun M ↦ ((√(2 * π))⁻¹ + (b' - a')⁻¹) * ∫ x, domM M x ∂μ)
        atTop (𝓝 (((√(2 * π))⁻¹ + (b' - a')⁻¹) * (P β - P α))) := by
      rw [← htarg_eval]; exact hdom_int_lim.const_mul _
    refine le_of_tendsto_of_tendsto hlhs hrhs (.of_forall fun M ↦ ?_)
    have hcoef_nn : 0 ≤ (√(2 * π))⁻¹ + (b' - a')⁻¹ :=
      add_nonneg (by positivity) (inv_nonneg.mpr (sub_pos.mpr hab').le)
    exact (softMinDist_ramp_bound pts M hab' hδk).trans
      (mul_le_mul_of_nonneg_left (hshell_le_dom M) hcoef_nn)
  have hP0 : 0 ≤ P α := measureReal_nonneg
  have hP1 : P β ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq (by simp [μ])
  rw [hba'_eq] at hineq_lim
  exact (min_le_gaussianIsoperimetricProfile_of_mem_Icc hP0 hP1 hmean_mem).trans hineq_lim

/-- **Subinterval Gaussian Isoperimetric Difference Inequality**: for every nonempty set
$K \subseteq \mathbb{R}^n$ and $0 \le \alpha < \beta$, the closed-thickening measure profile
$P(\tau) = \gamma_n(K_\tau)$ satisfies
$(\beta - \alpha) \min(I(P(\alpha)), I(P(\beta))) \le
(1 + (\beta - \alpha)(2\pi)^{-1/2})(P(\beta) - P(\alpha))$. -/
theorem stdGaussian_cthickening_subinterval_le {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_ne : K.Nonempty)
    {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) :
    let P : ℝ → ℝ := fun τ ↦ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening τ K)
    (β - α) * min (gaussianIsoperimetricProfile (P α)) (gaussianIsoperimetricProfile (P β)) ≤
      (1 + (β - α) * (√(2 * π))⁻¹) * (P β - P α) := by
  let P : ℝ → ℝ := fun τ ↦ (stdGaussian (EuclideanSpace ℝ (Fin n))).real (cthickening τ K)
  have hba : 0 < β - α := sub_pos.mpr hαβ
  have : Nonempty K := hK_ne.to_subtype
  obtain ⟨ptsK, hdense⟩ := TopologicalSpace.exists_dense_seq K
  have hseq :=
    cthickening_subinterval_seq_step hK_ne (tendsto_softMinDist_infDist hK_ne hdense) hα0 hαβ
  have hlim : Tendsto (fun k : ℕ ↦
      (β - α) * (((√(2 * π))⁻¹ + ((1 - 4 / ((k : ℝ) + 5)) * (β - α))⁻¹) * (P β - P α)))
      atTop (𝓝 ((1 + (β - α) * (√(2 * π))⁻¹) * (P β - P α))) := by
    have hk0 : Tendsto (fun k : ℕ ↦ 4 / ((k : ℝ) + 5)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ (1 - 4 / ((k : ℝ) + 5)) * (β - α))
        atTop (𝓝 ((1 - 0) * (β - α))) :=
      (tendsto_const_nhds.sub hk0).mul tendsto_const_nhds
    rw [sub_zero, one_mul] at h1
    have h2 :=
      (((tendsto_const_nhds (x := (√(2 * π))⁻¹)).add (h1.inv₀ hba.ne')).mul
        (tendsto_const_nhds (x := P β - P α))).const_mul (β - α)
    rw [show (β - α) * (((√(2 * π))⁻¹ + (β - α)⁻¹) * (P β - P α)) =
      (1 + (β - α) * (√(2 * π))⁻¹) * (P β - P α) by field_simp [hba.ne']; ring] at h2
    exact h2
  exact ge_of_tendsto hlim (.of_forall fun k ↦ mul_le_mul_of_nonneg_left (hseq k) hba.le)

end SubintervalStep

end ProbabilityTheory

end
