/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Spectral.TitchmarshWeyl.HalfLineAlternative
public import PaperLib.Analysis.Spectral.TitchmarshWeyl.HalfLineSchrodinger
public import PaperLib.Analysis.Spectral.TitchmarshWeyl.WeylDisks

import PaperLib.Analysis.Spectral.TitchmarshWeyl.LimitPointCriteria
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weyl's Essential Self-Adjointness Criterion on the Half-Line $(0, \infty)$

Proves vanishing of the boundary Wronskian terms $\mathrm{Im}(\overline{v(x)}\,v'(x))$ at $0^+$
and $+\infty$ under `IsLimitPointZero` and `IsLimitPointInfty` via nested Weyl disks, characterizes
the deficiency subspaces and essential self-adjointness of `posHalfLineSchrodingerOp` (and its
negative) by `IsLimitPointZero V ∧ IsLimitPointInfty V`, and supplies concrete limit-circle
($V = 0$) and limit-point ($V(x) = 3 / (4x^2)$) witnesses.

## Main declarations

* `TitchmarshWeyl.tendsto_im_conj_mul_deriv_atTop_of_isLimitPointInfty`,
  `TitchmarshWeyl.tendsto_im_conj_mul_deriv_nhdsGT_zero_of_isLimitPointZero`: vanishing of
  $\mathrm{Im}(\overline{v(x)}\,v'(x))$ at limit-point endpoints for $L^2$ solutions.
* `TitchmarshWeyl.deficiencyPlus_posHalfLineSchrodingerOp_eq_bot_iff`,
  `TitchmarshWeyl.deficiencyMinus_posHalfLineSchrodingerOp_eq_bot_iff`,
  `TitchmarshWeyl.isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_iff`,
  `TitchmarshWeyl.isEssentiallySelfAdjoint_neg_posHalfLineSchrodingerOp_iff`: Weyl's essential
  self-adjointness criterion for the minimal Schrödinger operator on $(0, \infty)$.
* `TitchmarshWeyl.not_isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_zero`,
  `TitchmarshWeyl.isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_three_fourths_inv_sq`:
  concrete witnesses for $V = 0$ and $V(x) = 3 / (4x^2)$.

## References

* Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin planes*, arXiv:2101.04412 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace LinearPMap Topology

namespace TitchmarshWeyl

/-! ### 1. Weyl-Disk Squeezing and Boundary-Term Vanishing -/

section BoundaryVanishing

private lemma abs_im_sub_im_mul_integral_weylDisk_le {W : ℝ → ℝ}
    (hW : LocallyIntegrable W volume) {lam m : ℂ} (hlam : lam.im ≠ 0)
    {x₀ b : ℝ} (hb : x₀ < b) (hm : m ∈ weylDisk W x₀ b lam) {η : ℝ} (hη : 0 < η) :
    |m.im - lam.im * ∫ t in x₀..b, ‖thetaSol W x₀ lam t + m * phiSol W x₀ lam t‖ ^ 2| ≤
      2 * weylRadius W x₀ b lam + η * (|m.im| + 2 * weylRadius W x₀ b lam) +
        2 * (η⁻¹ + 1) * weylRadius W x₀ b lam := by
  let θ := thetaSol W x₀ lam
  let φ := phiSol W x₀ lam
  let r := weylRadius W x₀ b lam
  let mD := dirichletM W x₀ b lam
  let ψm : ℝ → ℂ := fun t ↦ θ t + m * φ t
  let ψD : ℝ → ℂ := fun t ↦ θ t + mD * φ t
  have hm_ball : dist m (weylCenter W x₀ b lam) ≤ r := Metric.mem_closedBall.mp
    (weylDisk_eq_closedBall hW hlam hb ▸ hm)
  have hmD_ball : dist mD (weylCenter W x₀ b lam) ≤ r := Metric.mem_closedBall.mp
    (weylDisk_eq_closedBall hW hlam hb ▸ dirichletM_mem_weylDisk hW hlam hb)
  have hdist_le : ‖m - mD‖ ≤ 2 * r := by
    rw [← dist_eq_norm]; linarith [dist_triangle m (weylCenter W x₀ b lam) mD,
      dist_comm (weylCenter W x₀ b lam) mD]
  have him_diff : |m.im - mD.im| ≤ 2 * r := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm (m - mD)).trans hdist_le
  have hmD_im_le : |mD.im| ≤ |m.im| + 2 * r := by
    linarith [abs_sub_abs_le_abs_sub mD.im m.im, abs_sub_comm m.im mD.im]
  have hmD_eq : mD.im = lam.im * ∫ t in x₀..b, ‖ψD t‖ ^ 2 := im_dirichletM hW hlam hb
  let I_m := ∫ t in x₀..b, ‖ψm t‖ ^ 2
  let I_D := ∫ t in x₀..b, ‖ψD t‖ ^ 2
  let I_φ := ∫ t in x₀..b, ‖φ t‖ ^ 2
  have hI_D_nn : 0 ≤ I_D := intervalIntegral.integral_nonneg hb.le fun _ _ ↦ sq_nonneg _
  have hθ_cont := (isSchrodingerSolOn_thetaSol hW x₀ lam).continuous
  have hφ_cont := (isSchrodingerSolOn_phiSol hW x₀ lam).continuous
  have hi_c : ∀ c : ℂ, IntervalIntegrable (fun t ↦ ‖θ t + c * φ t‖ ^ 2) volume x₀ b := fun c ↦
    ((continuous_norm.pow 2).comp (hθ_cont.add (continuous_const.mul hφ_cont))).intervalIntegrable
      x₀ b
  have hi_φ : IntervalIntegrable (fun t ↦ ‖φ t‖ ^ 2) volume x₀ b :=
    ((continuous_norm.pow 2).comp hφ_cont).intervalIntegrable x₀ b
  have hpt : ∀ t : ℝ, |‖ψm t‖ ^ 2 - ‖ψD t‖ ^ 2| ≤
      η * ‖ψD t‖ ^ 2 + (η⁻¹ + 1) * (2 * r) ^ 2 * ‖φ t‖ ^ 2 := fun t ↦ by
    let Δ := m - mD
    have hexp : ‖ψm t‖ ^ 2 - ‖ψD t‖ ^ 2 =
        2 * (starRingEnd ℂ (ψD t) * (Δ * φ t)).re + ‖Δ * φ t‖ ^ 2 := by
      rw [show ψm t = ψD t + Δ * φ t by dsimp [ψm, ψD, Δ]; ring, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    have hre : |(starRingEnd ℂ (ψD t) * (Δ * φ t)).re| ≤ ‖ψD t‖ * (‖Δ‖ * ‖φ t‖) := by
      simpa [norm_mul, Complex.norm_conj] using
        Complex.abs_re_le_norm (starRingEnd ℂ (ψD t) * (Δ * φ t))
    have hyoung : 2 * (‖ψD t‖ * (‖Δ‖ * ‖φ t‖)) ≤
        η * ‖ψD t‖ ^ 2 + η⁻¹ * (‖Δ‖ ^ 2 * ‖φ t‖ ^ 2) := by
      have hmul : η * (2 * (‖ψD t‖ * (‖Δ‖ * ‖φ t‖))) ≤
          η * (η * ‖ψD t‖ ^ 2 + η⁻¹ * (‖Δ‖ ^ 2 * ‖φ t‖ ^ 2)) := by
        rw [show η * (η * ‖ψD t‖ ^ 2 + η⁻¹ * (‖Δ‖ ^ 2 * ‖φ t‖ ^ 2)) =
            η ^ 2 * ‖ψD t‖ ^ 2 + (‖Δ‖ * ‖φ t‖) ^ 2 by field_simp [hη.ne']]
        nlinarith [sq_nonneg (η * ‖ψD t‖ - ‖Δ‖ * ‖φ t‖)]
      exact le_of_mul_le_mul_left hmul hη
    have h1 : |‖ψm t‖ ^ 2 - ‖ψD t‖ ^ 2| ≤
        2 * |(starRingEnd ℂ (ψD t) * (Δ * φ t)).re| + ‖Δ‖ ^ 2 * ‖φ t‖ ^ 2 := by
      rw [hexp]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg (sq_nonneg ‖Δ * φ t‖), norm_mul, mul_pow]
    have hΔ_sq := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdist_le 2) (sq_nonneg ‖φ t‖))
      (by positivity : 0 ≤ η⁻¹ + 1)
    linarith
  have hint_diff : |I_m - I_D| ≤ η * I_D + (η⁻¹ + 1) * (2 * r) ^ 2 * I_φ := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (a := x₀) (b := b)
      (f := fun t ↦ ‖ψm t‖ ^ 2 - ‖ψD t‖ ^ 2) hb.le
    rw [intervalIntegral.integral_sub (hi_c m) (hi_c mD), Real.norm_eq_abs] at hnorm
    have himono := intervalIntegral.integral_mono_on hb.le ((hi_c m).sub (hi_c mD)).norm
      (((hi_c mD).const_mul η).add (hi_φ.const_mul ((η⁻¹ + 1) * (2 * r) ^ 2)))
      fun t _ ↦ by simpa only [Real.norm_eq_abs] using hpt t
    rw [intervalIntegral.integral_add ((hi_c mD).const_mul η)
        (hi_φ.const_mul ((η⁻¹ + 1) * (2 * r) ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at himono
    exact hnorm.trans (by simpa only [Real.norm_eq_abs] using himono)
  have hr_eq : |lam.im| * (2 * r) ^ 2 * I_φ = 2 * r := by
    have hIφ_pos : 0 < I_φ := integral_norm_sq_phiSol_pos hW lam hb
    have hlam_pos : 0 < |lam.im| := abs_pos.mpr hlam
    rw [show r = (2 * |lam.im| * I_φ)⁻¹ from weylRadius_def W x₀ b lam]
    field_simp [hIφ_pos.ne', hlam_pos.ne']
  have hlam_diff : |lam.im| * |I_m - I_D| ≤ η * (|m.im| + 2 * r) + 2 * (η⁻¹ + 1) * r := by
    have h1 := mul_le_mul_of_nonneg_left hint_diff (abs_nonneg lam.im)
    have hid1 : |lam.im| * I_D = |mD.im| := by rw [hmD_eq, abs_mul, abs_of_nonneg hI_D_nn]
    have hid2 : |lam.im| * (η * I_D + (η⁻¹ + 1) * (2 * r) ^ 2 * I_φ) =
        η * (|lam.im| * I_D) + (η⁻¹ + 1) * (|lam.im| * (2 * r) ^ 2 * I_φ) := by ring
    rw [hid2, hid1, hr_eq] at h1
    nlinarith [mul_le_mul_of_nonneg_left hmD_im_le hη.le]
  have hsplit : |m.im - lam.im * I_m| ≤ |m.im - mD.im| + |lam.im| * |I_m - I_D| := by
    rw [show m.im - lam.im * I_m = (m.im - mD.im) - lam.im * (I_m - I_D) by
      rw [hmD_eq]; dsimp [I_m, I_D]; ring, ← abs_mul]
    exact abs_sub _ _
  linarith

private lemma tendsto_zero_of_weylDisk_squeeze {α : Type*} {l : Filter α}
    {f r : α → ℝ} {m_im : ℝ} (hr_zero : Tendsto r l (𝓝 0))
    (hbound : ∀ η > 0, ∀ᶠ a in l,
      |f a| ≤ 2 * r a + η * (|m_im| + 2 * r a) + 2 * (η⁻¹ + 1) * r a) :
    Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min 1 (ε / (3 * (|m_im| + 1)))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη_bound : η * |m_im| ≤ ε / 3 := by
    have hpos : (0 : ℝ) < |m_im| + 1 := by positivity
    calc η * |m_im| ≤ (ε / (3 * (|m_im| + 1))) * |m_im| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ ≤ (ε / (3 * (|m_im| + 1))) * (|m_im| + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by positivity))
      _ = ε / 3 := by field_simp [hpos.ne']
  let C : ℝ := 2 + 2 * η + 2 * (η⁻¹ + 1)
  have hC_pos : 0 < C := by positivity
  filter_upwards [hbound η hη, (Metric.tendsto_nhds.mp hr_zero) (ε / (2 * C))
    (div_pos hε (by positivity))] with a ha hrad
  have hr_lt : r a < ε / (2 * C) :=
    (le_abs_self (r a)).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hrad)
  have hCr : C * r a < ε / 2 :=
    (mul_lt_mul_of_pos_left hr_lt hC_pos).trans_eq (by field_simp [hC_pos.ne'])
  rw [Real.dist_eq, sub_zero]
  linarith [show 2 * r a + η * (|m_im| + 2 * r a) + 2 * (η⁻¹ + 1) * r a = C * r a + η * |m_im| by
    dsimp [C]; ring]

private lemma im_conj_mul_deriv_scale (c : ℂ) (hc : c ≠ 0) (v v' w w' : ℝ → ℂ)
    (hv : ∀ t, w t = c⁻¹ * v t) (hv' : ∀ t, w' t = c⁻¹ * v' t) (t : ℝ) :
    (starRingEnd ℂ (v t) * v' t).im = ‖c‖ ^ 2 * (starRingEnd ℂ (w t) * w' t).im := by
  rw [show v t = c * w t by rw [hv t]; field_simp [hc],
    show v' t = c * w' t by rw [hv' t]; field_simp [hc], map_mul,
    show starRingEnd ℂ c * starRingEnd ℂ (w t) * (c * w' t) =
      (starRingEnd ℂ c * c) * (starRingEnd ℂ (w t) * w' t) by ring,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]

/-- Under `IsLimitPointInfty V`, for any `lam` with `lam.im ≠ 0` and any Carathéodory solution
`(v, v')` of `-v'' + V v = lam * v` on `(0, ∞)` with `v ∈ L²((1, ∞))`, the boundary Wronskian
term `(starRingEnd ℂ (v b) * v' b).im` tends to `0` as `b → +∞`. -/
theorem tendsto_im_conj_mul_deriv_atTop_of_isLimitPointInfty {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) (hlp : IsLimitPointInfty V)
    {lam : ℂ} (hlam : lam.im ≠ 0) {v v' : ℝ → ℂ}
    (hv : IsSchrodingerSolOn V lam v v' (Ioi (0 : ℝ)))
    (hLp : MemLp v 2 (volume.restrict (Ioi (1 : ℝ)))) :
    Tendsto (fun b ↦ (starRingEnd ℂ (v b) * v' b).im) atTop (𝓝 0) := by
  let W := halfLineCut V 1
  have hW_loc : LocallyIntegrable W volume := locallyIntegrable_halfLineCut hV one_pos
  have hlp_W : IsLimitPointPos W := (isLimitPointInfty_iff_isLimitPointPos_halfLineCut V).mp hlp
  have hLp_Ici : MemLp v 2 (volume.restrict (Ici (1 : ℝ))) :=
    Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := volume) (a := (1 : ℝ))) ▸ hLp
  have hv_W : IsSchrodingerSolOn W lam v v' (Ici 1) :=
    isSchrodingerSolOn_congr_pot ordConnected_Ici
      (fun t ht ↦ (halfLineCut_of_le V ht).symm)
      (hv.mono (Ici_subset_Ioi.mpr zero_lt_one))
  by_cases hv1 : v 1 = 0
  · have hv_phi : EqOn v (fun t ↦ v' 1 * phiSol W 1 lam t) (Ici 1) := fun t ht ↦ by
      have h := (eq_linear_comb_theta_phi hW_loc hv_W (uIcc_of_le ht ▸ Icc_subset_Ici_self)).1
      rwa [hv1, zero_mul, zero_add] at h
    have hv'1 : v' 1 = 0 := by
      by_contra hne
      exact not_memLp_phiSol_of_isLimitPointPos hW_loc hlp_W hlam 1
        ((hLp_Ici.const_smul (v' 1)⁻¹).ae_eq ((ae_restrict_iff' measurableSet_Ici).mpr
          (ae_of_all _ fun t ht ↦ by
            dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hv_phi ht, inv_mul_cancel_left₀ hne])))
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun b hb ↦ by simp [hv_phi hb, hv'1]⟩)
  · let w : ℝ → ℂ := fun t ↦ (v 1)⁻¹ * v t
    let w' : ℝ → ℂ := fun t ↦ (v 1)⁻¹ * v' t
    have hw_W : IsSchrodingerSolOn W lam w w' (Ici 1) := hv_W.const_mul (v 1)⁻¹
    have hw1 : w 1 = 1 := inv_mul_cancel₀ hv1
    obtain ⟨hw_eq, hmw⟩ := eqOn_weylSolPlus_of_memLp hW_loc hlp_W hlam hw_W hw1
      (hLp_Ici.const_smul (v 1)⁻¹)
    let m := weylMPlus W 1 lam
    have hw_tendsto : Tendsto (fun b ↦ (starRingEnd ℂ (w b) * w' b).im) atTop (𝓝 0) := by
      refine tendsto_zero_of_weylDisk_squeeze
        (tendsto_weylRadius_zero hW_loc hlp_W hlam 1) (m_im := m.im) fun η hη ↦ ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with b hb
      have hb1 : 1 < b := lt_of_lt_of_le one_lt_two hb
      have him_eq : (starRingEnd ℂ (w b) * w' b).im =
          m.im - lam.im * ∫ t in 1..b, ‖weylSolPlus W 1 lam t‖ ^ 2 := by
        have hgreen := im_conj_mul_deriv_sub hw_W hb1.le Icc_subset_Ici_self
        have hinit : (starRingEnd ℂ (w 1) * w' 1).im = m.im := by rw [hw1, hmw, map_one, one_mul]
        have hint : ∫ t in 1..b, ‖w t‖ ^ 2 = ∫ t in 1..b, ‖weylSolPlus W 1 lam t‖ ^ 2 :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hb1.le] at ht; rw [hw_eq ht.1]
        rw [hinit, hint] at hgreen; linear_combination hgreen
      have hdisk := abs_im_sub_im_mul_integral_weylDisk_le hW_loc hlam hb1
        (weylMPlus_mem_weylDisk hW_loc hlam hb1) hη
      simp_rw [← weylSolPlus_def W 1 lam] at hdisk
      rwa [← him_eq] at hdisk
    simpa only [im_conj_mul_deriv_scale (v 1) hv1 v v' w w' (fun _ ↦ rfl) (fun _ ↦ rfl),
      mul_zero] using hw_tendsto.const_mul (‖v 1‖ ^ 2)

private def cutoffReflect (V : ℝ → ℝ) (a y : ℝ) : ℝ :=
  if 1 ≤ y ∧ y ≤ 2 - a then V (2 - y) else 0

private lemma locallyIntegrable_cutoffReflect {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    LocallyIntegrable (cutoffReflect V a) volume := by
  have hV_Icc : IntegrableOn V (Icc a 1) volume :=
    hV.integrableOn_compact_subset (fun _ ht ↦ lt_of_lt_of_le ha.1 ht.1) isCompact_Icc
  have hV_ii : IntervalIntegrable V volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.2.le).mpr hV_Icc
  have hV_ref_ii : IntervalIntegrable (fun y : ℝ ↦ V (2 - y)) volume 1 (2 - a) := by
    have h := (hV_ii.comp_sub_left 2).symm
    norm_num at h
    exact h
  have hV_ref_Icc : IntegrableOn (fun y : ℝ ↦ V (2 - y)) (Icc 1 (2 - a)) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [ha.2])).mp hV_ref_ii
  refine (((integrable_indicator_iff measurableSet_Icc).mpr hV_ref_Icc).congr
    (ae_of_all _ fun y ↦ ?_)).locallyIntegrable
  by_cases hy : y ∈ Icc 1 (2 - a) <;> simp_all [cutoffReflect, mem_Icc]

private lemma theta_phi_cutoffReflect_eq {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (lam : ℂ) :
    EqOn (thetaSol (cutoffReflect V a) 1 lam)
        (fun y ↦ halfLineSol V 1 lam 1 0 (2 - y)) (Icc 1 (2 - a)) ∧
      EqOn (phiSol (cutoffReflect V a) 1 lam)
        (fun y ↦ -halfLineSol V 1 lam 0 1 (2 - y)) (Icc 1 (2 - a)) := by
  have ha_loc := locallyIntegrable_cutoffReflect hV ha
  have hpre_sub : Icc 1 (2 - a) ⊆ (fun y : ℝ ↦ 2 * 1 - y) ⁻¹' Ioi (0 : ℝ) := fun y hy ↦ by
    change 0 < 2 * 1 - y; linarith [hy.2, ha.1]
  have href_V : EqOn (fun y ↦ V (2 * 1 - y)) (cutoffReflect V a) (Icc 1 (2 - a)) := fun y hy ↦ by
    simp [cutoffReflect, hy.1, hy.2]
  have hθ_sol := isSchrodingerSolOn_congr_pot ordConnected_Icc href_V
    (((isSchrodingerSolOn_halfLineSol hV one_pos lam 1 0).reflect 1).mono hpre_sub)
  have hφ_sol := isSchrodingerSolOn_congr_pot ordConnected_Icc href_V
    ((((isSchrodingerSolOn_halfLineSol hV one_pos lam 0 1).reflect 1).mono hpre_sub).neg)
  have h1_mem : (1 : ℝ) ∈ Icc 1 (2 - a) := ⟨le_rfl, by linarith [ha.2]⟩
  have h21 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
  have hθ_eq := eqOn_of_isSchrodingerSolOn ha_loc ordConnected_Icc
    ((isSchrodingerSolOn_thetaSol ha_loc 1 lam).mono (subset_univ _)) hθ_sol h1_mem
    (by rw [thetaSol_self, h21, halfLineSol_self])
    (by rw [thetaDeriv_self, h21, halfLineSolDeriv_self, neg_zero])
  have hφ_eq := eqOn_of_isSchrodingerSolOn ha_loc ordConnected_Icc
    ((isSchrodingerSolOn_phiSol ha_loc 1 lam).mono (subset_univ _)) hφ_sol h1_mem
    (by rw [phiSol_self, h21, halfLineSol_self, neg_zero])
    (by rw [phiDeriv_self, h21, halfLineSolDeriv_self, neg_neg])
  exact ⟨fun y hy ↦ by simpa using hθ_eq.1 hy, fun y hy ↦ by simpa using hφ_eq.1 hy⟩

private lemma weylDisk_cutoffReflect_anti {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {a₁ a₂ : ℝ}
    (ha₁ : a₁ ∈ Ioo (0 : ℝ) 1) (ha₂ : a₂ ∈ Ioo (0 : ℝ) 1) (ha : a₂ ≤ a₁) (lam : ℂ) :
    weylDisk (cutoffReflect V a₂) 1 (2 - a₂) lam ⊆
      weylDisk (cutoffReflect V a₁) 1 (2 - a₁) lam := by
  intro m hm
  rw [mem_weylDisk_iff] at hm ⊢
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg lam.im)) hm
  have heq₁ := theta_phi_cutoffReflect_eq hV ha₁ lam
  have heq₂ := theta_phi_cutoffReflect_eq hV ha₂ lam
  have hb₁ : (1 : ℝ) ≤ 2 - a₁ := by linarith [ha₁.2]
  have hb₂ : 2 - a₁ ≤ 2 - a₂ := by linarith
  have hsub : Icc 1 (2 - a₁) ⊆ Icc 1 (2 - a₂) := Icc_subset_Icc_right hb₂
  have hcongr : (∫ t in 1..(2 - a₁),
        ‖thetaSol (cutoffReflect V a₁) 1 lam t + m * phiSol (cutoffReflect V a₁) 1 lam t‖ ^ 2) =
      ∫ t in 1..(2 - a₁),
        ‖thetaSol (cutoffReflect V a₂) 1 lam t + m * phiSol (cutoffReflect V a₂) 1 lam t‖ ^ 2 :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hb₁] at ht; rw [heq₁.1 ht, heq₁.2 ht, heq₂.1 (hsub ht), heq₂.2 (hsub ht)]
  rw [hcongr]
  have hcont : Continuous (fun t ↦ ‖thetaSol (cutoffReflect V a₂) 1 lam t +
      m * phiSol (cutoffReflect V a₂) 1 lam t‖ ^ 2) :=
    (continuous_norm.pow 2).comp
      ((isSchrodingerSolOn_thetaSol (locallyIntegrable_cutoffReflect hV ha₂) 1 lam).continuous.add
        (continuous_const.mul
          (isSchrodingerSolOn_phiSol (locallyIntegrable_cutoffReflect hV ha₂) 1 lam).continuous))
  exact intervalIntegral.integral_mono_interval le_rfl hb₁ hb₂
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (hcont.intervalIntegrable 1 (2 - a₂))

private lemma exists_mem_weylDisk_cutoffReflect {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {lam : ℂ} (hlam : lam.im ≠ 0) :
    ∃ m : ℂ, ∀ a ∈ Ioo (0 : ℝ) 1, m ∈ weylDisk (cutoffReflect V a) 1 (2 - a) lam := by
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hb_gt : ∀ n : ℕ, (1 : ℝ) < 2 - a n := fun n ↦ by linarith [(ha_mem n).2]
  let K : ℕ → Set ℂ := fun n ↦ weylDisk (cutoffReflect V (a n)) 1 (2 - a n) lam
  have hK_anti : Antitone K := antitone_nat_of_succ_le fun n ↦
    weylDisk_cutoffReflect_anti hV (ha_mem n) (ha_mem (n + 1))
      (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)) lam
  have hK_ball : ∀ n : ℕ, K n =
      Metric.closedBall (weylCenter (cutoffReflect V (a n)) 1 (2 - a n) lam)
        (weylRadius (cutoffReflect V (a n)) 1 (2 - a n) lam) := fun n ↦
    weylDisk_eq_closedBall (locallyIntegrable_cutoffReflect hV (ha_mem n)) hlam (hb_gt n)
  obtain ⟨m, hm⟩ : (⋂ n : ℕ, K n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun n ↦ hK_anti (Nat.le_succ n))
      (fun n ↦ ⟨dirichletM (cutoffReflect V (a n)) 1 (2 - a n) lam,
        dirichletM_mem_weylDisk (locallyIntegrable_cutoffReflect hV (ha_mem n)) hlam (hb_gt n)⟩)
      (hK_ball 0 ▸ isCompact_closedBall _ _) (fun n ↦ hK_ball n ▸ Metric.isClosed_closedBall)
  refine ⟨m, fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx.1
  exact weylDisk_cutoffReflect_anti hV hx (ha_mem n)
    ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hn.le) lam (mem_iInter.mp hm n)

private lemma integral_sq_halfLineSol_cutoffReflect {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {lam m : ℂ}
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∫ t in a..1, ‖halfLineSol V 1 lam 1 (-m) t‖ ^ 2 = ∫ y in 1..(2 - a),
      ‖thetaSol (cutoffReflect V a) 1 lam y + m * phiSol (cutoffReflect V a) 1 lam y‖ ^ 2 := by
  have heq := theta_phi_cutoffReflect_eq hV ha lam
  have h1 : ∫ y in 1..(2 - a),
        ‖thetaSol (cutoffReflect V a) 1 lam y + m * phiSol (cutoffReflect V a) 1 lam y‖ ^ 2 =
      ∫ y in 1..(2 - a), ‖halfLineSol V 1 lam 1 (-m) (2 - y)‖ ^ 2 :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by linarith [ha.2])] at hy
      rw [heq.1 hy, heq.2 hy,
        halfLineSol_linear_comb hV one_pos lam 1 (-m) (by linarith [hy.2, ha.1] : 0 < 2 - y)]
      ring_nf
  rw [h1, intervalIntegral.integral_comp_sub_left (fun t ↦ ‖halfLineSol V 1 lam 1 (-m) t‖ ^ 2) 2]
  norm_num

private lemma memLp_Ioo_of_mem_weylDisk_cutoffReflect {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) {lam m : ℂ} (hlam : lam.im ≠ 0)
    (hm : ∀ a ∈ Ioo (0 : ℝ) 1, m ∈ weylDisk (cutoffReflect V a) 1 (2 - a) lam) :
    MemLp (halfLineSol V 1 lam 1 (-m)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine memLp_two_Ioc_of_bddAbove_integral one_pos
    ((isSchrodingerSolOn_halfLineSol hV one_pos lam 1 (-m)).continuousOn.mono Ioc_subset_Ioi_self)
    (C := m.im / lam.im) fun a ha ↦ ?_
  rw [integral_sq_halfLineSol_cutoffReflect hV ha]
  have hsq : 0 < lam.im ^ 2 := sq_pos_of_ne_zero hlam
  have hdiv := div_le_div_of_nonneg_right (mem_weylDisk_iff.mp (hm a ha)) hsq.le
  rwa [mul_div_cancel_left₀ _ hsq.ne', show lam.im * m.im / lam.im ^ 2 = m.im / lam.im by
    field_simp [hlam]] at hdiv

/-- Under `IsLimitPointZero V`, for any `lam` with `lam.im ≠ 0` and any Carathéodory solution
`(v, v')` of `-v'' + V v = lam * v` on `(0, ∞)` with `v ∈ L²((0, 1))`, the boundary Wronskian
term `(starRingEnd ℂ (v a) * v' a).im` tends to `0` as `a → 0⁺`. -/
theorem tendsto_im_conj_mul_deriv_nhdsGT_zero_of_isLimitPointZero {V : ℝ → ℝ}
    (hV : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume) (hlp : IsLimitPointZero V)
    {lam : ℂ} (hlam : lam.im ≠ 0) {v v' : ℝ → ℂ}
    (hv : IsSchrodingerSolOn V lam v v' (Ioi (0 : ℝ)))
    (hLp : MemLp v 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    Tendsto (fun a ↦ (starRingEnd ℂ (v a) * v' a).im) (𝓝[>] 0) (𝓝 0) := by
  let θ := halfLineSol V 1 lam 1 0
  let φ := halfLineSol V 1 lam 0 1
  have hθ_sol := isSchrodingerSolOn_halfLineSol hV one_pos lam 1 0
  have hφ_sol := isSchrodingerSolOn_halfLineSol hV one_pos lam 0 1
  have hW_θφ : TauCeti.scalarWronskian θ (halfLineSolDeriv V 1 lam 1 0) φ
      (halfLineSolDeriv V 1 lam 0 1) 1 ≠ 0 := by
    rw [TauCeti.scalarWronskian_apply]; simp [θ, φ, halfLineSol_self, halfLineSolDeriv_self]
  have hnot_both := (isLimitPointZero_iff_not_both_memLp_Ioo hV hθ_sol hφ_sol hW_θφ).mp hlp
  obtain ⟨m, hm_disk⟩ := exists_mem_weylDisk_cutoffReflect hV hlam
  let ψ := halfLineSol V 1 lam 1 (-m)
  let ψ' := halfLineSolDeriv V 1 lam 1 (-m)
  have hψ_sol := isSchrodingerSolOn_halfLineSol hV one_pos lam 1 (-m)
  have hψ_Lp := memLp_Ioo_of_mem_weylDisk_cutoffReflect hV hlam hm_disk
  have hφ_not_Lp : ¬ MemLp φ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := fun hφ_Lp ↦
    hnot_both ⟨(hψ_Lp.add (hφ_Lp.const_smul m)).ae_eq
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ by
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ψ, θ, φ]
        rw [halfLineSol_linear_comb hV one_pos lam 1 (-m) ht.1]; ring)), hφ_Lp⟩
  by_cases hv1 : v 1 = 0
  · have hv_phi : EqOn v (fun t ↦ v' 1 * φ t) (Ioi (0 : ℝ)) := fun t ht ↦ by
      rw [(eq_halfLineSol_of_isSchrodingerSolOn hV ordConnected_Ioi Subset.rfl hv one_pos ht).1,
        halfLineSol_linear_comb hV one_pos lam (v 1) (v' 1) ht, hv1, zero_mul, zero_add]
    have hv'1 : v' 1 = 0 := by
      by_contra hne
      refine hφ_not_Lp ((hLp.const_smul (v' 1)⁻¹).ae_eq
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ by
          dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hv_phi ht.1, inv_mul_cancel_left₀ hne])))
    exact tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
      fun a ha ↦ by simp [hv_phi ha.1, hv'1])
  · let w : ℝ → ℂ := fun t ↦ (v 1)⁻¹ * v t
    let w' : ℝ → ℂ := fun t ↦ (v 1)⁻¹ * v' t
    have hw_sol : IsSchrodingerSolOn V lam w w' (Ioi (0 : ℝ)) := hv.const_mul (v 1)⁻¹
    have hw1 : w 1 = 1 := inv_mul_cancel₀ hv1
    have hw_comb : ∀ t ∈ Ioi (0 : ℝ), w t = ψ t + (w' 1 + m) * φ t := fun t ht ↦ by
      rw [(eq_halfLineSol_of_isSchrodingerSolOn hV ordConnected_Ioi Subset.rfl hw_sol one_pos ht).1,
        halfLineSol_linear_comb hV one_pos lam (w 1) (w' 1) ht]
      dsimp only [ψ, φ]
      rw [halfLineSol_linear_comb hV one_pos lam 1 (-m) ht, hw1]; ring
    have hm_eq : w' 1 = -m := by
      by_contra hne
      have hcoef : w' 1 + m ≠ 0 := fun h ↦ hne (eq_neg_of_add_eq_zero_left h)
      refine hφ_not_Lp ((((hLp.const_smul (v 1)⁻¹).sub hψ_Lp).const_smul (w' 1 + m)⁻¹).ae_eq
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ by
          change (w' 1 + m)⁻¹ * (w t - ψ t) = φ t
          rw [hw_comb t ht.1, add_sub_cancel_left, inv_mul_cancel_left₀ hcoef])))
    have hw_eq : ∀ t ∈ Ioi (0 : ℝ), w t = ψ t ∧ w' t = ψ' t := fun t ht ↦ by
      have h := eq_halfLineSol_of_isSchrodingerSolOn hV ordConnected_Ioi Subset.rfl
        hw_sol one_pos ht
      rwa [hw1, hm_eq] at h
    have hrad_zero : Tendsto (fun a ↦ weylRadius (cutoffReflect V a) 1 (2 - a) lam)
        (𝓝[>] 0) (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop
        (mul_pos two_pos (abs_pos.mpr hlam)) (tendsto_integral_norm_sq_Ioc_atTop_of_not_memLp
          one_pos (hφ_sol.continuousOn.mono Ioc_subset_Ioi_self) hφ_not_Lp))
      refine hinv.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun a ha ↦ ?_)
      have heq := theta_phi_cutoffReflect_eq hV ha lam
      have hcongr : ∫ y in 1..(2 - a), ‖phiSol (cutoffReflect V a) 1 lam y‖ ^ 2 =
          ∫ t in a..1, ‖φ t‖ ^ 2 := by
        have h1 : ∫ y in 1..(2 - a), ‖phiSol (cutoffReflect V a) 1 lam y‖ ^ 2 =
            ∫ y in 1..(2 - a), ‖φ (2 - y)‖ ^ 2 :=
          intervalIntegral.integral_congr fun y hy ↦ by
            rw [uIcc_of_le (by linarith [ha.2])] at hy; rw [heq.2 hy, norm_neg]
        rw [h1, intervalIntegral.integral_comp_sub_left (fun t ↦ ‖φ t‖ ^ 2) 2]; norm_num
      dsimp only [Function.comp_def]; rw [weylRadius_def, hcongr]
    have hψ_tendsto : Tendsto (fun a ↦ (starRingEnd ℂ (ψ a) * ψ' a).im) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_of_weylDisk_squeeze hrad_zero (m_im := m.im) fun η hη ↦ ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
      have him_eq : -(starRingEnd ℂ (ψ a) * ψ' a).im = m.im - lam.im * ∫ t in a..1, ‖ψ t‖ ^ 2 := by
        have hgreen := im_conj_mul_deriv_sub hψ_sol ha.2.le fun _ ht ↦ lt_of_lt_of_le ha.1 ht.1
        have hinit : (starRingEnd ℂ (ψ 1) * ψ' 1).im = (-m).im := by
          dsimp only [ψ, ψ']; rw [halfLineSol_self, halfLineSolDeriv_self, map_one, one_mul]
        rw [hinit, Complex.neg_im] at hgreen; linear_combination hgreen
      have hdisk := abs_im_sub_im_mul_integral_weylDisk_le (locallyIntegrable_cutoffReflect hV ha)
        hlam (by linarith [ha.2] : (1 : ℝ) < 2 - a) (hm_disk a ha) hη
      rwa [← integral_sq_halfLineSol_cutoffReflect hV ha, ← him_eq, abs_neg] at hdisk
    have hw_tendsto : Tendsto (fun a ↦ (starRingEnd ℂ (w a) * w' a).im) (𝓝[>] 0) (𝓝 0) :=
      hψ_tendsto.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun a ha ↦ by
        dsimp only; rw [(hw_eq a ha.1).1, (hw_eq a ha.1).2])
    simpa only [im_conj_mul_deriv_scale (v 1) hv1 v v' w w' (fun _ ↦ rfl) (fun _ ↦ rfl),
      mul_zero] using hw_tendsto.const_mul (‖v 1‖ ^ 2)

end BoundaryVanishing

/-! ### 2. Weyl's Essential Self-Adjointness Criterion on $(0, \infty)$ -/

section WeylCriterion

private lemma toLp_ne_zero_of_isSchrodingerSolOn {V : ℝ → ℝ} {lam : ℂ} {v v' : ℝ → ℂ}
    (hv : IsSchrodingerSolOn V lam v v' (Ioi (0 : ℝ)))
    (hv_Lp : MemLp v 2 (volume.restrict (Ioi (0 : ℝ)))) (hv1 : v 1 ≠ 0) :
    hv_Lp.toLp v ≠ 0 := fun hzero ↦ by
  have hae : v =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [hv_Lp.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ)))]
      with t ht h0
    rw [← ht, hzero, h0]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((isOpen_Ioi.eventually_mem one_pos).and
      ((hv.continuousOn.continuousAt (isOpen_Ioi.mem_nhds one_pos)).eventually_ne hv1))
  have hpos : 0 < volume (Ioi (0 : ℝ) ∩ {t : ℝ | v t ≠ 0}) :=
    (Metric.measure_ball_pos volume (1 : ℝ) hr_pos).trans_le (measure_mono fun _ ht ↦ hr_sub ht)
  exact hpos.ne'
    (by rw [inter_comm, ← Measure.restrict_apply' measurableSet_Ioi]; exact ae_iff.mp hae)

/-- **Positive deficiency index criterion on `(0, ∞)`**: `K_+(T₀) = ⊥` iff `V` is in the
limit-point case at both `0⁺` and `+∞`. -/
theorem deficiencyPlus_posHalfLineSchrodingerOp_eq_bot_iff (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    (posHalfLineSchrodingerOp V hVm hV).deficiencyPlus = ⊥ ↔
      IsLimitPointZero V ∧ IsLimitPointInfty V := by
  let T := posHalfLineSchrodingerOp V hVm hV
  have hV₁ : LocallyIntegrableOn V (Ioi (0 : ℝ)) volume := locallyIntegrableOn_of_sq hVm hV
  constructor
  · intro hbot
    constructor
    · by_contra hnot0
      let W := halfLineCut V 1
      let m := weylMPlus W 1 Complex.I
      let ψ := halfLineSol V 1 Complex.I 1 m
      have hψ_sol := isSchrodingerSolOn_halfLineSol hV₁ one_pos Complex.I 1 m
      have hψ_Ioo := memLp_Ioo_of_not_isLimitPointZero hV₁ hnot0 hψ_sol
      have hψ_Ioi : MemLp ψ 2 (volume.restrict (Ioi (1 : ℝ))) := by
        rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
        have heq := (halfLineSol_eqOn_Ici hV₁ one_pos le_rfl Complex.I 1 m).1
        refine (memLp_weylSolPlus (locallyIntegrable_halfLineCut hV₁ one_pos)
          (lam := Complex.I) (by simp) 1).ae_eq
          ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all _ fun t ht ↦ ?_))
        rw [weylSolPlus_def]; dsimp only [ψ]; rw [heq ht]; dsimp only [W, m]; ring
      have hψ_Lp := (memLp_two_Ioi_iff_Ioo_and_Ioi hψ_sol.continuousOn).mpr ⟨hψ_Ioo, hψ_Ioi⟩
      have hmem : hψ_Lp.toLp ψ ∈ T.deficiencyPlus :=
        mem_deficiencySubspace_of_isSchrodingerSolOn hVm hV hψ_sol hψ_Lp
      rw [hbot, Submodule.mem_bot] at hmem
      exact toLp_ne_zero_of_isSchrodingerSolOn hψ_sol hψ_Lp (by simp [halfLineSol_self]) hmem
    · by_contra hnotInf
      obtain ⟨m₀, hm₀⟩ := exists_mem_weylDisk_cutoffReflect hV₁ (by simp : Complex.I.im ≠ 0)
      let ψ := halfLineSol V 1 Complex.I 1 (-m₀)
      have hψ_sol := isSchrodingerSolOn_halfLineSol hV₁ one_pos Complex.I 1 (-m₀)
      have hθ_sol := isSchrodingerSolOn_halfLineSol hV₁ one_pos Complex.I 1 0
      have hφ_sol := isSchrodingerSolOn_halfLineSol hV₁ one_pos Complex.I 0 1
      have hW_θφ : TauCeti.scalarWronskian (halfLineSol V 1 Complex.I 1 0)
          (halfLineSolDeriv V 1 Complex.I 1 0) (halfLineSol V 1 Complex.I 0 1)
          (halfLineSolDeriv V 1 Complex.I 0 1) 1 ≠ 0 := by
        rw [TauCeti.scalarWronskian_apply]; simp [halfLineSol_self, halfLineSolDeriv_self]
      have hnot_Ioi := (isLimitPointInfty_iff_not_both_memLp_Ioi hV₁ hθ_sol hφ_sol hW_θφ).not.mp
        hnotInf
      push Not at hnot_Ioi
      have hψ_Ioi : MemLp ψ 2 (volume.restrict (Ioi (1 : ℝ))) :=
        (hnot_Ioi.1.sub (hnot_Ioi.2.const_smul m₀)).ae_eq
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht ↦ by
            dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ψ]
            rw [halfLineSol_linear_comb hV₁ one_pos Complex.I 1 (-m₀) (lt_trans zero_lt_one ht)]
            ring))
      have hψ_Lp := (memLp_two_Ioi_iff_Ioo_and_Ioi hψ_sol.continuousOn).mpr
        ⟨memLp_Ioo_of_mem_weylDisk_cutoffReflect hV₁ (by simp) hm₀, hψ_Ioi⟩
      have hmem : hψ_Lp.toLp ψ ∈ T.deficiencyPlus :=
        mem_deficiencySubspace_of_isSchrodingerSolOn hVm hV hψ_sol hψ_Lp
      rw [hbot, Submodule.mem_bot] at hmem
      exact toLp_ne_zero_of_isSchrodingerSolOn hψ_sol hψ_Lp (by simp [halfLineSol_self]) hmem
  · rintro ⟨hlp0, hlpInf⟩
    rw [Submodule.eq_bot_iff]
    intro u hu
    obtain ⟨v, v', hv, hae⟩ := isSchrodingerSolOn_of_mem_deficiencySubspace hVm hV hu
    obtain ⟨hv_Ioo, hv_Ioi⟩ := (memLp_two_Ioi_iff_Ioo_and_Ioi hv.continuousOn).mp
      ((Lp.memLp u).ae_eq hae)
    have htend0 := tendsto_im_conj_mul_deriv_nhdsGT_zero_of_isLimitPointZero hV₁ hlp0
      (by simp : Complex.I.im ≠ 0) hv hv_Ioo
    have htendInf := tendsto_im_conj_mul_deriv_atTop_of_isLimitPointInfty hV₁ hlpInf
      (by simp : Complex.I.im ≠ 0) hv hv_Ioi
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 2
    have ha_tend : Tendsto a atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n ↦ by simp only [a, mem_Ioi]; positivity⟩
    have hdiff_tend : Tendsto (fun n : ℕ ↦ (starRingEnd ℂ (v (a n)) * v' (a n)).im -
        (starRingEnd ℂ (v (b n)) * v' (b n)).im) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_zero] using (htend0.comp ha_tend).sub
        (htendInf.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hzero_int : ∀ {c d : ℝ}, 0 < c → c < d → ∫ t in c..d, ‖v t‖ ^ 2 = 0 := by
      intro c d hc hcd
      refine le_antisymm (ge_of_tendsto hdiff_tend ?_)
        (intervalIntegral.integral_nonneg hcd.le fun _ _ ↦ sq_nonneg _)
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hc
      obtain ⟨N₂, hN₂⟩ := exists_nat_ge d
      refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have hN₁' : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left N₁ N₂).trans hn)
      have hN₂' : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right N₁ N₂).trans hn)
      have hac : a n ≤ c :=
        (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hN₁.le
      have hdb : d ≤ b n := by linarith
      have ha_pos : 0 < a n := by dsimp [a]; positivity
      have hab : a n ≤ b n := hac.trans (hcd.le.trans hdb)
      have hsub : uIcc (a n) (b n) ⊆ Ioi (0 : ℝ) :=
        uIcc_of_le hab ▸ fun _ ht ↦ lt_of_lt_of_le ha_pos ht.1
      have hgreen := im_conj_mul_deriv_sub hv hab fun _ ht ↦ lt_of_lt_of_le ha_pos ht.1
      simp only [Complex.I_im, neg_one_mul] at hgreen
      have hmono : (∫ t in c..d, ‖v t‖ ^ 2) ≤ ∫ t in a n..b n, ‖v t‖ ^ 2 :=
        intervalIntegral.integral_mono_interval hac hcd.le hdb
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (((continuous_norm.pow 2).comp_continuousOn
            (hv.continuousOn.mono hsub)).intervalIntegrable)
      linarith
    have hv_zero : ∀ t ∈ Ioi (0 : ℝ), v t = 0 := fun t ht ↦ by
      have ht0 : 0 < t := ht
      have hcd : t / 2 < t + 1 := by linarith
      have hsub : Icc (t / 2) (t + 1) ⊆ Ioi (0 : ℝ) :=
        fun _ (hs : _ ∈ Icc (t / 2) (t + 1)) ↦ lt_of_lt_of_le (half_pos ht0) hs.1
      have hint : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) (Ioo (t / 2) (t + 1)) volume :=
        (((continuous_norm.pow 2).comp_continuousOn
          (hv.continuousOn.mono hsub)).integrableOn_compact isCompact_Icc).mono_set
            Ioo_subset_Icc_self
      have hset0 : ∫ s in Ioo (t / 2) (t + 1), ‖v s‖ ^ 2 = 0 := by
        rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le hcd.le]
        exact hzero_int (half_pos ht0) hcd
      have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mp hset0
      have heq0 := Measure.eqOn_of_ae_eq hae0
        ((continuous_norm.pow 2).comp_continuousOn (hv.continuousOn.mono (Ioo_subset_Icc_self.trans
          hsub))) continuousOn_const (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
      simpa using heq0 ⟨half_lt_self ht0, lt_add_one t⟩
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ))),
      (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hv_zero)] with t h1 h2 h3
    simp only [Pi.zero_apply] at h2; rw [h1, h3, h2]

private lemma conj_mem_deficiencySubspace_eq_bot {V : ℝ → ℝ}
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) {lam : ℂ}
    (hbot : (posHalfLineSchrodingerOp V hVm hV).deficiencySubspace (starRingEnd ℂ lam) = ⊥) :
    (posHalfLineSchrodingerOp V hVm hV).deficiencySubspace lam = ⊥ := by
  rw [Submodule.eq_bot_iff] at hbot ⊢
  intro u hu
  obtain ⟨v, v', hv, hae⟩ := isSchrodingerSolOn_of_mem_deficiencySubspace hVm hV hu
  have hv_Lp : MemLp v 2 (volume.restrict (Ioi (0 : ℝ))) := (Lp.memLp u).ae_eq hae
  let vc : ℝ → ℂ := fun t ↦ starRingEnd ℂ (v t)
  have hvc_Lp : MemLp vc 2 (volume.restrict (Ioi (0 : ℝ))) :=
    hv_Lp.mono (Complex.continuous_conj.comp_aestronglyMeasurable hv_Lp.aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by simp [vc])
  have hzero := hbot (hvc_Lp.toLp vc)
    (mem_deficiencySubspace_of_isSchrodingerSolOn hVm hV hv.conj hvc_Lp)
  have hae_vc : vc =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 := by
    filter_upwards [hvc_Lp.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ)))]
      with t ht h0
    rw [← ht, hzero, h0]
  apply Lp.ext
  filter_upwards [hae, hae_vc, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioi (0 : ℝ)))]
    with t h1 h2 h3
  simp only [Pi.zero_apply] at h2 h3
  have hvt : v t = 0 := by simpa [vc] using congrArg (starRingEnd ℂ) h2
  rw [h1, hvt, h3]

/-- **Negative deficiency index criterion on `(0, ∞)`**: `K_-(T₀) = ⊥` iff `V` is in the
limit-point case at both `0⁺` and `+∞`. -/
theorem deficiencyMinus_posHalfLineSchrodingerOp_eq_bot_iff (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    (posHalfLineSchrodingerOp V hVm hV).deficiencyMinus = ⊥ ↔
      IsLimitPointZero V ∧ IsLimitPointInfty V := by
  have heq : (posHalfLineSchrodingerOp V hVm hV).deficiencyMinus = ⊥ ↔
      (posHalfLineSchrodingerOp V hVm hV).deficiencyPlus = ⊥ :=
    ⟨fun h ↦ conj_mem_deficiencySubspace_eq_bot hVm hV (lam := Complex.I)
      (by simpa [LinearPMap.deficiencyMinus_def] using h),
     fun h ↦ conj_mem_deficiencySubspace_eq_bot hVm hV (lam := -Complex.I)
      (by simpa [LinearPMap.deficiencyPlus_def] using h)⟩
  exact heq.trans (deficiencyPlus_posHalfLineSchrodingerOp_eq_bot_iff V hVm hV)

/-- **Weyl's essential self-adjointness criterion on `(0, ∞)`**: the minimal Schrödinger operator
`posHalfLineSchrodingerOp V hVm hV` is essentially self-adjoint iff `V` is in the limit-point
case at both `0⁺` and `+∞`. -/
theorem isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_iff (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    (posHalfLineSchrodingerOp V hVm hV).IsEssentiallySelfAdjoint ↔
      IsLimitPointZero V ∧ IsLimitPointInfty V := by
  let T := posHalfLineSchrodingerOp V hVm hV
  have hd : Dense (T.domain : Set (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) :=
    dense_posHalfLineSchrodingerOp_domain V hVm hV
  have hsym : T.IsFormalAdjoint T := isFormalAdjoint_posHalfLineSchrodingerOp V hVm hV
  have hc : T.IsClosable := hsym.isClosable hd
  have hadj : T.closure† = T† := hc.adjoint_closure hd
  have hsub_eq : ∀ z : ℂ, T.closure.deficiencySubspace z = T.deficiencySubspace z := fun z ↦ by
    ext u
    rw [LinearPMap.mem_deficiencySubspace_iff_adjoint (LinearPMap.dense_closure_domain hd),
      LinearPMap.mem_deficiencySubspace_iff_adjoint hd, hadj]
  rw [LinearPMap.isEssentiallySelfAdjoint_def, and_iff_right hd, and_iff_right hc,
    LinearPMap.isSelfAdjoint_iff_deficiency_eq_bot (LinearPMap.dense_closure_domain hd)
      hsym.closure hc.closure_isClosed,
    LinearPMap.deficiencyPlus_def, LinearPMap.deficiencyMinus_def,
    hsub_eq Complex.I, hsub_eq (-Complex.I),
    ← LinearPMap.deficiencyPlus_def, ← LinearPMap.deficiencyMinus_def,
    deficiencyPlus_posHalfLineSchrodingerOp_eq_bot_iff,
    deficiencyMinus_posHalfLineSchrodingerOp_eq_bot_iff, and_self]

/-- **Weyl's criterion for the negated minimal Schrödinger operator**: `-(posHalfLineSchrodingerOp V
hVm hV)` is essentially self-adjoint iff `V` is in the limit-point case at both `0⁺` and `+∞`. -/
theorem isEssentiallySelfAdjoint_neg_posHalfLineSchrodingerOp_iff (V : ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ V x ^ 2) (Ioi (0 : ℝ)) volume) :
    (-posHalfLineSchrodingerOp V hVm hV).IsEssentiallySelfAdjoint ↔
      IsLimitPointZero V ∧ IsLimitPointInfty V := by
  let T := posHalfLineSchrodingerOp V hVm hV
  have hd : Dense (T.domain : Set (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) :=
    dense_posHalfLineSchrodingerOp_domain V hVm hV
  have hsym : T.IsFormalAdjoint T := isFormalAdjoint_posHalfLineSchrodingerOp V hVm hV
  have hd_neg : Dense ((-T).domain : Set (Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))))) := by
    rwa [LinearPMap.neg_domain]
  have hsym_neg : (-T).IsFormalAdjoint (-T) := fun x y ↦ by
    simp only [LinearPMap.neg_apply, inner_neg_left, inner_neg_right, hsym x y]
  have hneg_smul : ∀ A : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) →ₗ.[ℂ]
      Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))), -A = (-1 : ℂ) • A :=
    fun A ↦ LinearPMap.ext rfl fun _ _ _ ↦ by simp
  have hneg_adjoint : (-T)† = -(T†) := by
    rw [hneg_smul T, LinearPMap.adjoint_smul T (by norm_num : (-1 : ℂ) ≠ 0), map_neg, map_one,
      ← hneg_smul (T†)]
  have hneg_sa : IsSelfAdjoint (-T†) ↔ IsSelfAdjoint T† := by
    rw [LinearPMap.isSelfAdjoint_def, LinearPMap.isSelfAdjoint_def, hneg_smul (T†),
      LinearPMap.adjoint_smul T† (by norm_num : (-1 : ℂ) ≠ 0), map_neg, map_one,
      ← hneg_smul (T††), ← hneg_smul (T†), neg_inj]
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hd_neg hsym_neg,
    hneg_adjoint, hneg_sa, ← LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hd hsym]
  exact isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_iff V hVm hV

end WeylCriterion

/-! ### 3. Concrete Witnesses ($V = 0$ and $V(x) = 3 / (4x^2)$) -/

section ConcreteWitnesses

/-- The free minimal Schrödinger operator `-d²/dx²` on `C_c^∞((0, ∞))` is NOT essentially
self-adjoint because `V = 0` is in the limit-circle case at `0⁺`. -/
theorem not_isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_zero
    (hVm : AEStronglyMeasurable (0 : ℝ → ℝ) (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x ↦ (0 : ℝ → ℝ) x ^ 2) (Ioi (0 : ℝ)) volume) :
    ¬ (posHalfLineSchrodingerOp (0 : ℝ → ℝ) hVm hV).IsEssentiallySelfAdjoint := by
  rw [isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_iff]
  rintro ⟨hlp0, -⟩
  let u₁ : ℝ → ℂ := fun _ ↦ 1
  let u₁' : ℝ → ℂ := fun _ ↦ 0
  let u₂ : ℝ → ℂ := fun x ↦ (x : ℂ)
  let u₂' : ℝ → ℂ := fun _ ↦ 1
  have hu₁ : IsSchrodingerSolOn (0 : ℝ → ℝ) 0 u₁ u₁' (Ioi (0 : ℝ)) :=
    (IsSchrodingerSolOn.of_hasDerivAt continuous_const (fun x ↦ hasDerivAt_const x (1 : ℂ))
      (fun x ↦ (hasDerivAt_const x (0 : ℂ)).congr_deriv (by
        change (0 : ℂ) = (((0 : ℝ → ℝ) x : ℂ) - 0) * u₁ x
        rw [Pi.zero_apply, Complex.ofReal_zero, sub_zero, zero_mul]))).mono (subset_univ _)
  have hu₂ : IsSchrodingerSolOn (0 : ℝ → ℝ) 0 u₂ u₂' (Ioi (0 : ℝ)) :=
    (IsSchrodingerSolOn.of_hasDerivAt continuous_const
      (fun x ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id x)).congr_deriv
        (by rw [Complex.ofRealCLM_apply, Complex.ofReal_one]))
      (fun x ↦ (hasDerivAt_const x (1 : ℂ)).congr_deriv (by
        change (0 : ℂ) = (((0 : ℝ → ℝ) x : ℂ) - 0) * u₂ x
        rw [Pi.zero_apply, Complex.ofReal_zero, sub_zero, zero_mul]))).mono (subset_univ _)
  have hW : TauCeti.scalarWronskian u₁ u₁' u₂ u₂' 1 ≠ 0 := by
    rw [TauCeti.scalarWronskian_apply]; norm_num [u₁, u₁', u₂, u₂']
  have hu₁_Lp : MemLp u₁ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [memLp_two_iff_integrable_sq_norm (continuous_const.aestronglyMeasurable)]
    exact (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hu₂_Lp : MemLp u₂ 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [memLp_two_iff_integrable_sq_norm (Complex.continuous_ofReal.aestronglyMeasurable)]
    exact (((continuous_norm.pow 2).comp
      Complex.continuous_ofReal).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  exact (isLimitPointZero_iff_not_both_memLp_Ioo (locallyIntegrableOn_of_sq hVm hV)
    hu₁ hu₂ hW).mp hlp0 ⟨hu₁_Lp, hu₂_Lp⟩

/-- The inverse-square potential `V(x) = 3 / (4x^2)` is in the limit-point case at both `0⁺`
and `+∞`, so `-d²/dx² + 3 / (4x^2)` on `C_c^∞((0, ∞))` is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_three_fourths_inv_sq
    (hVm : AEStronglyMeasurable (fun x : ℝ ↦ 3 / (4 * x ^ 2))
      (volume.restrict (Ioi (0 : ℝ))))
    (hV : LocallyIntegrableOn (fun x : ℝ ↦ (3 / (4 * x ^ 2)) ^ 2) (Ioi (0 : ℝ)) volume) :
    (posHalfLineSchrodingerOp (fun x : ℝ ↦ 3 / (4 * x ^ 2)) hVm hV).IsEssentiallySelfAdjoint := by
  let V : ℝ → ℝ := fun x ↦ 3 / (4 * x ^ 2)
  rw [isEssentiallySelfAdjoint_posHalfLineSchrodingerOp_iff]
  refine ⟨?_, ?_⟩
  · have hV_cont : ContinuousOn V (Ioi (0 : ℝ)) :=
      continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
        fun x hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 hx.ne')
    have hrpow_sol : ∀ p : ℝ, p * (p - 1) = 3 / 4 →
        IsSchrodingerSolOn V 0 (fun x ↦ ((x ^ p : ℝ) : ℂ))
          (fun x ↦ ((p * x ^ (p - 1) : ℝ) : ℂ)) (Ioi (0 : ℝ)) := fun p hp ↦ by
      refine IsSchrodingerSolOn.of_hasDerivWithinAt ordConnected_Ioi hV_cont
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
          (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))).congr_deriv rfl).hasDerivWithinAt
      · have hd := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hx.ne')).const_mul p
        have halg : p * ((p - 1) * x ^ (p - 1 - 1)) = V x * x ^ p := by
          rw [show x ^ p = x ^ (2 : ℝ) * x ^ (p - 1 - 1) by
            rw [← Real.rpow_add hx]; congr 1; ring, Real.rpow_two]
          dsimp [V]
          calc p * ((p - 1) * x ^ (p - 1 - 1)) = (p * (p - 1)) * x ^ (p - 1 - 1) := by ring
            _ = (3 / 4) * x ^ (p - 1 - 1) := by rw [hp]
            _ = 3 / (4 * x ^ 2) * (x ^ 2 * x ^ (p - 1 - 1)) := by field_simp [hx.ne']
        exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd).congr_deriv
          (by rw [Complex.ofRealCLM_apply, halg, sub_zero, Complex.ofReal_mul])).hasDerivWithinAt
    have hu₁ := hrpow_sol (3 / 2 : ℝ) (by norm_num)
    have hu₂ := hrpow_sol (-1 / 2 : ℝ) (by norm_num)
    have hW : TauCeti.scalarWronskian (fun x ↦ ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ))
        (fun x ↦ (((3 / 2 : ℝ) * x ^ ((3 / 2 : ℝ) - 1) : ℝ) : ℂ))
        (fun x ↦ ((x ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
        (fun x ↦ (((-1 / 2 : ℝ) * x ^ ((-1 / 2 : ℝ) - 1) : ℝ) : ℂ)) 1 ≠ 0 := by
      rw [TauCeti.scalarWronskian_apply]; norm_num
    refine (isLimitPointZero_iff_not_both_memLp_Ioo (locallyIntegrableOn_of_sq hVm hV)
      hu₁ hu₂ hW).mpr fun ⟨_, hu₂_Lp⟩ ↦ ?_
    have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc (0 : ℝ) 1) volume := by
      have hm : AEStronglyMeasurable (fun x : ℝ ↦ ((x ^ (-1 / 2 : ℝ) : ℝ) : ℂ))
          (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (hu₂.continuousOn.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo
      rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
      have hint_sq : IntegrableOn (fun x : ℝ ↦ ‖((x ^ (-1 / 2 : ℝ) : ℝ) : ℂ)‖ ^ 2)
          (Ioo (0 : ℝ) 1) volume := (memLp_two_iff_integrable_sq_norm hm).mp hu₂_Lp
      refine hint_sq.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      dsimp only
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Real.rpow_natCast,
        ← Real.rpow_mul hx.1.le]
      norm_num [Real.rpow_neg_one]
    let M : ℝ := ∫ x in Ioc (0 : ℝ) 1, x⁻¹
    let a : ℝ := min (1 / 2 : ℝ) (Real.exp (-(|M| + 1)))
    have ha_pos : 0 < a := lt_min (by norm_num) (Real.exp_pos _)
    have ha_lt : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hlog : -Real.log a ≥ |M| + 1 := by
      have h1 := Real.log_le_log ha_pos (min_le_right (1 / 2 : ℝ) (Real.exp (-(|M| + 1))))
      rw [Real.log_exp] at h1; linarith
    have hint_a : ∫ x in a..1, x⁻¹ = -Real.log a := by
      rw [integral_inv_of_pos ha_pos one_pos, one_div, Real.log_inv]
    have hmono : ∫ x in a..1, x⁻¹ ≤ M := by
      rw [intervalIntegral.integral_of_le ha_lt.le]
      refine setIntegral_mono_set hint_inv ?_ (Ioc_subset_Ioc_left ha_pos.le).eventuallySubset
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun x hx ↦ inv_nonneg.mpr hx.1.le
    linarith [le_abs_self M]
  · rw [isLimitPointInfty_iff_isLimitPointPos_cutoff]
    let W : ℝ → ℝ := fun x ↦ if 1 ≤ x then V x else 0
    have hV_cont : ContinuousOn V (Ioi (1 : ℝ)) :=
      continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
        fun x hx ↦ mul_ne_zero (by norm_num) (pow_ne_zero 2 (lt_trans zero_lt_one hx).ne')
    have hW_cont : ContinuousOn W (Ioi (1 : ℝ)) := hV_cont.congr fun x hx ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hx) h
    have hW_bdd : BddBelow (W '' Ioi (1 : ℝ)) := ⟨0, fun y ⟨x, _, hx⟩ ↦ by
      rw [← hx]; dsimp [W, V]; split_ifs <;> positivity⟩
    exact isLimitPointPos_of_bddBelow_on hW_cont hW_bdd

end ConcreteWitnesses

end TitchmarshWeyl

end
