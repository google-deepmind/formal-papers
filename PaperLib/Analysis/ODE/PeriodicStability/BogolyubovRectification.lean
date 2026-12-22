module

public import PaperLib.Analysis.ODE.PeriodicStability.FastAveraging

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bogolyubov Near-Identity Rectification Field and Quantitative Bounds

This module constructs the Bogolyubov near-identity rectification vector field `g_k` via
`z = y + u_k(t, y)` for commensurable-period fast-oscillating planar systems
(`omega₀ * T = 2 * π`), together with uniform `O(1 / k)` bounds on `g_k - f₀`, `D_y g_k - D_y f₀`,
and the exact rectification ODE identity, proved under standard Lean axioms:

* `ODE.exists_bogolyubov_rectification_field`: existence of the rectified `T`-periodic `C¹`
  planar field `g_k` on a tubular neighborhood of `xBar`, together with uniform `O(1 / k)`
  bounds and the rectification derivative identity.

## Main declarations

* `ODE.exists_bogolyubov_rectification_field`

## References

* Ivan Polekhin, *Asymptotically Stable Non-Falling Solutions of the Kapitza-Whitney Pendulum*,
  arXiv:2205.12057 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace ODE

section RectificationInverse

private lemma periodic_shift_mem_Icc_rect {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ k : ℤ, t - (k : ℝ) * T ∈ Icc (0 : ℝ) T := by
  refine ⟨⌊t / T⌋, ?_, ?_⟩
  · have hfl := Int.floor_le (t / T); rw [le_div_iff₀ hT] at hfl; linarith
  · have hlt := Int.lt_floor_add_one (t / T); rw [div_lt_iff₀ hT] at hlt; linarith

private noncomputable def clmDet1 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℝ :=
  (1 + (L (1, 0)).1) * (1 + (L (0, 1)).2) - (L (0, 1)).1 * (L (1, 0)).2

private noncomputable def clmAddIdInv (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (clmDet1 L)⁻¹ •
    (((1 + (L (0, 1)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (L (0, 1)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((-(L (1, 0)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 + (L (1, 0)).1) • ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma clmAddIdInv_apply (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (w : ℝ × ℝ) :
    clmAddIdInv L w =
      ((clmDet1 L)⁻¹ * ((1 + (L (0, 1)).2) * w.1 - (L (0, 1)).1 * w.2),
        (clmDet1 L)⁻¹ * (-(L (1, 0)).2 * w.1 + (1 + (L (1, 0)).1) * w.2)) := by
  simp [clmAddIdInv, smul_eq_mul]

private lemma clmDet1_ge_half {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hL : ‖L‖ ≤ 1 / 4) :
    1 / 2 ≤ clmDet1 L := by
  have h10 : ‖L (1, 0)‖ ≤ 1 / 4 := (L.le_opNorm (1, 0)).trans (by simpa [Prod.norm_def] using hL)
  have h01 : ‖L (0, 1)‖ ≤ 1 / 4 := (L.le_opNorm (0, 1)).trans (by simpa [Prod.norm_def] using hL)
  have ha : |(L (1, 0)).1| ≤ 1 / 4 := (le_max_left _ _).trans h10
  have hc : |(L (1, 0)).2| ≤ 1 / 4 := (le_max_right _ _).trans h10
  have hb : |(L (0, 1)).1| ≤ 1 / 4 := (le_max_left _ _).trans h01
  have hd : |(L (0, 1)).2| ≤ 1 / 4 := (le_max_right _ _).trans h01
  have ha1 : 3 / 4 ≤ 1 + (L (1, 0)).1 := by linarith [(abs_le.mp ha).1]
  have hd1 : 3 / 4 ≤ 1 + (L (0, 1)).2 := by linarith [(abs_le.mp hd).1]
  have hbc : (L (0, 1)).1 * (L (1, 0)).2 ≤ 1 / 16 := by
    nlinarith [(abs_le.mp hb).1, (abs_le.mp hb).2, (abs_le.mp hc).1, (abs_le.mp hc).2]
  dsimp [clmDet1]; nlinarith

private lemma id_add_comp_clmAddIdInv {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hdet : clmDet1 L ≠ 0) :
    (ContinuousLinearMap.id ℝ (ℝ × ℝ) + L).comp (clmAddIdInv L) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  let v := clmAddIdInv L w
  have hv : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
    have hvp : v = v.1 • (1, (0 : ℝ)) + v.2 • (0, (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hvp, map_add, map_smul, map_smul]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply]
  change v + L v = w
  rw [hv]
  have h1 : v.1 = (clmDet1 L)⁻¹ * ((1 + (L (0, 1)).2) * w.1 - (L (0, 1)).1 * w.2) := by
    simp [v, clmAddIdInv_apply]
  have h2 : v.2 = (clmDet1 L)⁻¹ * (-(L (1, 0)).2 * w.1 + (1 + (L (1, 0)).1) * w.2) := by
    simp [v, clmAddIdInv_apply]
  dsimp [clmDet1] at hdet h1 h2
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    h1, h2]
  · field_simp [hdet]; ring
  · field_simp [hdet]; ring

private lemma clmAddIdInv_comp_id_add {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hdet : clmDet1 L ≠ 0) :
    (clmAddIdInv L).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ) + L) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw : L w = w.1 • L (1, 0) + w.2 • L (0, 1) := by
    have hwp : w = w.1 • (1, (0 : ℝ)) + w.2 • (0, (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hwp, map_add, map_smul, map_smul]
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply, hw]
  ext <;> simp only [clmAddIdInv_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  · dsimp [clmDet1] at hdet ⊢; field_simp [hdet]; ring
  · dsimp [clmDet1] at hdet ⊢; field_simp [hdet]; ring

private lemma norm_clmAddIdInv_le {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hL : ‖L‖ ≤ 1 / 4) :
    ‖clmAddIdInv L‖ ≤ 3 := by
  have hdet : 1 / 2 ≤ clmDet1 L := clmDet1_ge_half hL
  have h10 : ‖L (1, 0)‖ ≤ 1 / 4 := (L.le_opNorm (1, 0)).trans (by simpa [Prod.norm_def] using hL)
  have h01 : ‖L (0, 1)‖ ≤ 1 / 4 := (L.le_opNorm (0, 1)).trans (by simpa [Prod.norm_def] using hL)
  have ha : |(L (1, 0)).1| ≤ 1 / 4 := (le_max_left _ _).trans h10
  have hc : |(L (1, 0)).2| ≤ 1 / 4 := (le_max_right _ _).trans h10
  have hb : |(L (0, 1)).1| ≤ 1 / 4 := (le_max_left _ _).trans h01
  have hd : |(L (0, 1)).2| ≤ 1 / 4 := (le_max_right _ _).trans h01
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
  rw [clmAddIdInv_apply, Prod.norm_def]
  have hw1 : |w.1| ≤ ‖w‖ := le_max_left _ _
  have hw2 : |w.2| ≤ ‖w‖ := le_max_right _ _
  have hinv : |(clmDet1 L)⁻¹| ≤ 2 := by
    rw [abs_inv, abs_of_pos (by linarith), inv_le_comm₀ (by linarith) zero_lt_two]; linarith
  have hc1 : |(clmDet1 L)⁻¹ * ((1 + (L (0, 1)).2) * w.1 - (L (0, 1)).1 * w.2)| ≤ 3 * ‖w‖ := by
    rw [abs_mul]
    have hnum : |(1 + (L (0, 1)).2) * w.1 - (L (0, 1)).1 * w.2| ≤ (3 / 2) * ‖w‖ :=
      calc |(1 + (L (0, 1)).2) * w.1 - (L (0, 1)).1 * w.2|
          ≤ |1 + (L (0, 1)).2| * |w.1| + |(L (0, 1)).1| * |w.2| := by
            simpa only [abs_mul] using abs_sub ((1 + (L (0, 1)).2) * w.1) ((L (0, 1)).1 * w.2)
        _ ≤ (5 / 4) * ‖w‖ + (1 / 4) * ‖w‖ := add_le_add
            (mul_le_mul ((abs_add_le _ _).trans (by norm_num; linarith)) hw1 (abs_nonneg _)
              (by norm_num))
            (mul_le_mul hb hw2 (abs_nonneg _) (by norm_num))
        _ = (3 / 2) * ‖w‖ := by ring
    exact (mul_le_mul hinv hnum (abs_nonneg _) zero_le_two).trans (by linarith)
  have hc2 : |(clmDet1 L)⁻¹ * (-(L (1, 0)).2 * w.1 + (1 + (L (1, 0)).1) * w.2)| ≤ 3 * ‖w‖ := by
    rw [abs_mul]
    have hnum : |-(L (1, 0)).2 * w.1 + (1 + (L (1, 0)).1) * w.2| ≤ (3 / 2) * ‖w‖ :=
      calc |-(L (1, 0)).2 * w.1 + (1 + (L (1, 0)).1) * w.2|
          ≤ |(L (1, 0)).2| * |w.1| + |1 + (L (1, 0)).1| * |w.2| := by
            simpa only [abs_mul, abs_neg] using
              abs_add_le (-(L (1, 0)).2 * w.1) ((1 + (L (1, 0)).1) * w.2)
        _ ≤ (1 / 4) * ‖w‖ + (5 / 4) * ‖w‖ := add_le_add
            (mul_le_mul hc hw1 (abs_nonneg _) (by norm_num))
            (mul_le_mul ((abs_add_le _ _).trans (by norm_num; linarith)) hw2 (abs_nonneg _)
              (by norm_num))
        _ = (3 / 2) * ‖w‖ := by ring
    exact (mul_le_mul hinv hnum (abs_nonneg _) zero_le_two).trans (by linarith)
  simpa only [Real.norm_eq_abs] using max_le hc1 hc2

private lemma norm_clmAddIdInv_sub_id_le {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (hL : ‖L‖ ≤ 1 / 4) :
    ‖clmAddIdInv L - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 3 * ‖L‖ := by
  have hdet : clmDet1 L ≠ 0 := by linarith [clmDet1_ge_half hL]
  have hid : clmAddIdInv L - ContinuousLinearMap.id ℝ (ℝ × ℝ) = -((clmAddIdInv L).comp L) := by
    have hc := clmAddIdInv_comp_id_add hdet
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id] at hc
    rw [← hc]; abel
  rw [hid, norm_neg]
  exact ((clmAddIdInv L).opNorm_comp_le L).trans
    (mul_le_mul_of_nonneg_right (norm_clmAddIdInv_le hL) (norm_nonneg L))

private lemma contDiffOn_clmAddIdInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {S : Set E} (hL : ContDiffOn ℝ 1 L S)
    (hdet : ∀ q ∈ S, clmDet1 (L q) ≠ 0) : ContDiffOn ℝ 1 (fun q ↦ clmAddIdInv (L q)) S := by
  let ev10 : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))
  let ev01 : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1))
  let ev10' : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))
  let ev01' : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (0, 1))
  have ha : ContDiffOn ℝ 1 (fun q ↦ (L q (1, 0)).1) S := ev10.contDiff.comp_contDiffOn hL
  have hb : ContDiffOn ℝ 1 (fun q ↦ (L q (0, 1)).1) S := ev01.contDiff.comp_contDiffOn hL
  have hc : ContDiffOn ℝ 1 (fun q ↦ (L q (1, 0)).2) S := ev10'.contDiff.comp_contDiffOn hL
  have hd : ContDiffOn ℝ 1 (fun q ↦ (L q (0, 1)).2) S := ev01'.contDiff.comp_contDiffOn hL
  let inlC : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let inrC : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    ContinuousLinearMap.compL ℝ (ℝ × ℝ) ℝ (ℝ × ℝ) (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have htop : ContDiffOn ℝ 1 (fun q ↦
      (1 + (L q (0, 1)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
        (L q (0, 1)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ) S :=
    ((contDiffOn_const.add hd).smul contDiffOn_const).sub (hb.smul contDiffOn_const)
  have hbot : ContDiffOn ℝ 1 (fun q ↦
      (-(L q (1, 0)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 + (L q (1, 0)).1) • ContinuousLinearMap.snd ℝ ℝ ℝ) S :=
    (hc.neg.smul contDiffOn_const).add ((contDiffOn_const.add ha).smul contDiffOn_const)
  have hmat : ContDiffOn ℝ 1 (fun q ↦
      ((1 + (L q (0, 1)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
          (L q (0, 1)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-(L q (1, 0)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 + (L q (1, 0)).1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) S := by
    have heq : (fun q ↦
        ((1 + (L q (0, 1)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            (L q (0, 1)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((-(L q (1, 0)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (1 + (L q (1, 0)).1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
        fun q ↦
          inlC ((1 + (L q (0, 1)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ -
            (L q (0, 1)).1 • ContinuousLinearMap.snd ℝ ℝ ℝ) +
          inrC ((-(L q (1, 0)).2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (1 + (L q (1, 0)).1) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      funext q; refine ContinuousLinearMap.ext fun p ↦ ?_; ext <;> simp [inlC, inrC]
    rw [heq]; exact (inlC.contDiff.comp_contDiffOn htop).add (inrC.contDiff.comp_contDiffOn hbot)
  exact (((((contDiffOn_const.add ha).mul (contDiffOn_const.add hd)).sub (hb.mul hc))).inv
    hdet).smul hmat

private lemma norm_fderiv_clmAddIdInv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {V : Set E} (hV : IsOpen V) (hL_diff : ContDiffOn ℝ 1 L V)
    (hL_bd : ∀ w ∈ V, ‖L w‖ ≤ 1 / 4) {y : E} (hy : y ∈ V) :
    HasFDerivAt (fun w ↦ clmAddIdInv (L w)) (fderiv ℝ (fun w ↦ clmAddIdInv (L w)) y) y ∧
    ‖fderiv ℝ (fun w ↦ clmAddIdInv (L w)) y‖ ≤ 9 * ‖fderiv ℝ L y‖ := by
  have hT_cd : ContDiffOn ℝ 1 (fun w ↦ clmAddIdInv (L w)) V :=
    contDiffOn_clmAddIdInv hL_diff fun w hw ↦
      ne_of_gt (lt_of_lt_of_le (by norm_num) (clmDet1_ge_half (hL_bd w hw)))
  have hT_da := (hT_cd.contDiffAt (hV.mem_nhds hy)).differentiableAt one_ne_zero
  have hL_da := (hL_diff.contDiffAt (hV.mem_nhds hy)).differentiableAt one_ne_zero
  refine ⟨hT_da.hasFDerivAt, ContinuousLinearMap.opNorm_le_bound _
    (show (0 : ℝ) ≤ 9 * ‖fderiv ℝ L y‖ by positivity) fun v ↦ ?_⟩
  have hray_v : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    have hc2 := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
    exact hc2.congr_deriv (by simp only [one_smul])
  have hray_T : HasDerivAt (fun t : ℝ ↦ clmAddIdInv (L (y + t • v)))
      (fderiv ℝ (fun w ↦ clmAddIdInv (L w)) y v) 0 := by
    have hT_y0 : HasFDerivAt (fun w ↦ clmAddIdInv (L w))
        (fderiv ℝ (fun w ↦ clmAddIdInv (L w)) y) (y + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hT_da.hasFDerivAt
    simpa only [Function.comp_def, zero_smul, add_zero] using hT_y0.comp_hasDerivAt 0 hray_v
  have hray_L : HasDerivAt (fun t : ℝ ↦ L (y + t • v)) (fderiv ℝ L y v) 0 := by
    have hL_y0 : HasFDerivAt L (fderiv ℝ L y) (y + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hL_da.hasFDerivAt
    simpa only [Function.comp_def, zero_smul, add_zero] using hL_y0.comp_hasDerivAt 0 hray_v
  have hmono_gt : (𝓝[>] (0 : ℝ)) ≤ 𝓝[univ \ {0}] (0 : ℝ) :=
    nhdsWithin_mono 0 fun _ ht ↦ ⟨trivial, ne_of_gt ht⟩
  have hslope_T : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (clmAddIdInv (L (y + t • v)) -
      clmAddIdInv (L y))‖) (𝓝[>] 0) (𝓝 ‖fderiv ℝ (fun w ↦ clmAddIdInv (L w)) y v‖) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hray_T.hasDerivWithinAt).mono_left
      hmono_gt).norm.congr fun t ↦ by simp [slope_def_module]
  have hslope_L : Tendsto (fun t : ℝ ↦ (9 : ℝ) * ‖t⁻¹ • (L (y + t • v) - L y)‖) (𝓝[>] 0)
      (𝓝 (9 * ‖fderiv ℝ L y v‖)) :=
    ((hasDerivWithinAt_iff_tendsto_slope.mp hray_L.hasDerivWithinAt).mono_left
      hmono_gt).norm.const_mul 9 |>.congr fun t ↦ by simp [slope_def_module]
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, y + t • v ∈ V := by
    have hcont : ContinuousAt (fun t : ℝ ↦ y + t • v) 0 := by fun_prop
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds) (by simpa using hV.mem_nhds hy)
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖t⁻¹ • (clmAddIdInv (L (y + t • v)) - clmAddIdInv (L y))‖ ≤
        9 * ‖t⁻¹ • (L (y + t • v) - L y)‖ := by
    filter_upwards [hev_mem, self_mem_nhdsWithin] with t htV (ht_pos : 0 < t)
    have hdet1 : clmDet1 (L (y + t • v)) ≠ 0 := by linarith [clmDet1_ge_half (hL_bd _ htV)]
    have hdet2 : clmDet1 (L y) ≠ 0 := by linarith [clmDet1_ge_half (hL_bd _ hy)]
    have hid_res : clmAddIdInv (L (y + t • v)) - clmAddIdInv (L y) =
        (clmAddIdInv (L (y + t • v))).comp ((L y - L (y + t • v)).comp (clmAddIdInv (L y))) := by
      have h1 := clmAddIdInv_comp_id_add hdet1
      have h2 := id_add_comp_clmAddIdInv hdet2
      calc clmAddIdInv (L (y + t • v)) - clmAddIdInv (L y)
          = (clmAddIdInv (L (y + t • v))).comp
              ((ContinuousLinearMap.id ℝ (ℝ × ℝ) + L y).comp (clmAddIdInv (L y))) -
            ((clmAddIdInv (L (y + t • v))).comp
              (ContinuousLinearMap.id ℝ (ℝ × ℝ) + L (y + t • v))).comp (clmAddIdInv (L y)) := by
            rw [h2, ContinuousLinearMap.comp_id, h1, ContinuousLinearMap.id_comp]
        _ = (clmAddIdInv (L (y + t • v))).comp
              ((L y - L (y + t • v)).comp (clmAddIdInv (L y))) := by
            refine ContinuousLinearMap.ext fun p ↦ ?_
            ext <;> simp [ContinuousLinearMap.comp_apply]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
    have hres_bd : ‖clmAddIdInv (L (y + t • v)) - clmAddIdInv (L y)‖ ≤
        9 * ‖L (y + t • v) - L y‖ := by
      rw [hid_res]
      calc ‖(clmAddIdInv (L (y + t • v))).comp
              ((L y - L (y + t • v)).comp (clmAddIdInv (L y)))‖
          ≤ ‖clmAddIdInv (L (y + t • v))‖ *
              ‖(L y - L (y + t • v)).comp (clmAddIdInv (L y))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 3 * (‖L y - L (y + t • v)‖ * ‖clmAddIdInv (L y)‖) :=
            mul_le_mul (norm_clmAddIdInv_le (hL_bd _ htV))
              (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by norm_num)
        _ ≤ 3 * (‖L y - L (y + t • v)‖ * 3) := by gcongr; exact norm_clmAddIdInv_le (hL_bd _ hy)
        _ = 9 * ‖L (y + t • v) - L y‖ := by rw [norm_sub_rev]; ring
    calc t⁻¹ * ‖clmAddIdInv (L (y + t • v)) - clmAddIdInv (L y)‖
        ≤ t⁻¹ * (9 * ‖L (y + t • v) - L y‖) := mul_le_mul_of_nonneg_left hres_bd (by positivity)
      _ = 9 * (t⁻¹ * ‖L (y + t • v) - L y‖) := by ring
  exact ((le_of_tendsto_of_tendsto hslope_T hslope_L hle_ev).trans
    (mul_le_mul_of_nonneg_left ((fderiv ℝ L y).le_opNorm v) (by norm_num : (0 : ℝ) ≤ 9))).trans_eq
    (mul_assoc 9 ‖fderiv ℝ L y‖ ‖v‖).symm

end RectificationInverse

section RectificationField

private lemma exists_tube_radius_and_bounds_rect {T : ℝ} (hT : 0 < T)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ} (hxBar_per : IsNonautPeriodicODESol T f₀ xBar)
    (hxBar_U : ∀ t ∈ Icc (0 : ℝ) T, xBar t ∈ U) :
    ∃ (r_tub : ℝ) (K_tub : Set (ℝ × ℝ)),
      0 < r_tub ∧ IsCompact K_tub ∧ K_tub ⊆ U ∧
      (∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub) ∧
      ∃ Mf ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ K_tub,
        ‖f₀ t y‖ ≤ Mf ∧ ‖fderiv ℝ (f₀ t) y‖ ≤ Mf ∧
        ‖fderiv ℝ (fun w ↦ fderiv ℝ (f₀ t) w) y‖ ≤ Mf := by
  classical
  let K₀ : Set (ℝ × ℝ) := xBar '' Icc 0 T
  have hK₀_cpt : IsCompact K₀ := isCompact_Icc.image hxBar_per.continuous
  have hex_rad : ∀ z ∈ K₀, ∃ rad > 0, Metric.closedBall z rad ⊆ U := by
    rintro z ⟨t, ht, rfl⟩
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.mp hU (xBar t) (hxBar_U t ht)
    exact ⟨ρ / 2, half_pos hρ, (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hρ_sub⟩
  obtain ⟨S, hS⟩ := hK₀_cpt.elim_finite_subcover
    (fun z : ℝ × ℝ ↦ if hz : z ∈ K₀ then Metric.ball z (Classical.choose (hex_rad z hz) / 2) else ∅)
    (fun z ↦ by split_ifs; exacts [isOpen_ball, isOpen_empty])
    (fun z hz ↦ mem_iUnion.mpr ⟨z, by
      simp only [hz, ↓reduceDIte]
      exact Metric.mem_ball_self (half_pos (Classical.choose_spec (hex_rad z hz)).1)⟩)
  have hSne : (S.filter (· ∈ K₀)).Nonempty := by
    by_contra hemp
    obtain ⟨z, hzS, hz_ball⟩ := mem_iUnion₂.mp (hS ⟨0, left_mem_Icc.mpr hT.le, rfl⟩)
    split_ifs at hz_ball with hzK
    · exact hemp ⟨z, Finset.mem_filter.mpr ⟨hzS, hzK⟩⟩
    · exact False.elim hz_ball
  let Sf := S.filter (· ∈ K₀)
  let r_tub : ℝ := Sf.attach.inf' (Finset.Nonempty.attach hSne)
    fun z ↦ Classical.choose (hex_rad z.val (Finset.mem_filter.mp z.property).2) / 2
  have hr_tub : 0 < r_tub := (Finset.lt_inf'_iff _).mpr fun z _ ↦
    half_pos (Classical.choose_spec (hex_rad z.val (Finset.mem_filter.mp z.property).2)).1
  let K_tub : Set (ℝ × ℝ) := (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ p.1 + p.2) ''
    (K₀ ×ˢ Metric.closedBall (0 : ℝ × ℝ) r_tub)
  have hK_cpt : IsCompact K_tub :=
    (hK₀_cpt.prod (isCompact_closedBall 0 r_tub)).image (continuous_fst.add continuous_snd)
  have hK_sub : K_tub ⊆ U := by
    rintro _ ⟨⟨z₀, w⟩, ⟨hz₀, hw⟩, rfl⟩
    obtain ⟨z, hzS, hz_ball⟩ := mem_iUnion₂.mp (hS hz₀)
    split_ifs at hz_ball with hzK
    · let ρz : ℝ := Classical.choose (hex_rad z hzK)
      have hρz := Classical.choose_spec (hex_rad z hzK)
      have h1 : dist z₀ z < ρz / 2 := hz_ball
      have h2 : dist (z₀ + w) z₀ ≤ r_tub := by simpa [dist_eq_norm] using hw
      have h3 : r_tub ≤ ρz / 2 := Finset.inf'_le (f := fun u : Sf ↦
        Classical.choose (hex_rad u.val (Finset.mem_filter.mp u.property).2) / 2)
        (Finset.mem_attach Sf ⟨z, Finset.mem_filter.mpr ⟨hzS, hzK⟩⟩)
      exact hρz.2 ((dist_triangle (z₀ + w) z₀ z).trans (by linarith))
    · exact False.elim hz_ball
  have hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub := fun t y hy ↦ by
    obtain ⟨k, hk⟩ := periodic_shift_mem_Icc_rect hT t
    let t₀ : ℝ := t - (k : ℝ) * T
    have hxt : xBar t = xBar t₀ := (hxBar_per.1.sub_int_mul_eq k).symm
    exact ⟨(xBar t₀, y - xBar t), ⟨⟨t₀, hk, rfl⟩,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hy⟩, by rw [← hxt]; simp⟩
  obtain ⟨Mf, hMf0, hMf⟩ := (analyticOnNhd_time_space_deriv_bounds (T := T) hU hK_cpt hK_sub
    hf₀_an).2.2.2.2
  exact ⟨r_tub, K_tub, hr_tub, hK_cpt, hK_sub, hK_cov, Mf, hMf0, fun t ht y hy ↦
    ⟨(hMf t ht y hy).1, (hMf t ht y hy).2.2.1, (hMf t ht y hy).2.2.2.2⟩⟩

private lemma time_fderiv_periodic_eq {T : ℝ} {E F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → E → F)
    (hf_per : ∀ t y, f (t + T) y = f t y) (t : ℝ) (y : E) :
    fderiv ℝ (fun s ↦ f s y) (t + T) 1 = fderiv ℝ (fun s ↦ f s y) t 1 := by
  have hfun : (fun s : ℝ ↦ f (s + T) y) = fun s ↦ f s y := funext fun s ↦ hf_per s y
  have h1 : fderiv ℝ (fun s ↦ f s y) (t + T) 1 = fderiv ℝ (fun s ↦ f (s + T) y) t 1 := by
    by_cases hd : DifferentiableAt ℝ (fun s ↦ f s y) (t + T)
    · exact (hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).add_const T)).deriv.symm
    · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ f (s + T) y) t := fun hd' ↦ by
        have hda' : HasFDerivAt (fun s ↦ f (s + T) y) (fderiv ℝ (fun s ↦ f (s + T) y) t)
            ((t + T) - T) := by
          simpa only [add_sub_cancel_right] using hd'.hasFDerivAt
        have hc := hda'.comp_hasDerivAt (t + T) ((hasDerivAt_id' (t + T)).sub_const T)
        have hcomp : ((fun s ↦ f (s + T) y) ∘ fun s ↦ s - T) = fun s ↦ f s y :=
          funext fun s ↦ by simp [sub_add_cancel]
        rw [hcomp] at hc
        exact hd hc.differentiableAt
      rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
  rw [h1, hfun]

private lemma bogolyubov_terms_periodic {T omega₀ : ℝ} (hωT : omega₀ * T = 2 * Real.pi) (m k : ℕ)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_per : ∀ j < m, ∀ t z, A j (t + T) z = A j t z)
    (hB_per : ∀ j < m, ∀ t z, B j (t + T) z = B j t z) (t : ℝ) :
    (bogolyubovTimeRem omega₀ m k A B (t + T) = bogolyubovTimeRem omega₀ m k A B t) ∧
    (bogolyubovSpaceFDeriv omega₀ m k A B (t + T) = bogolyubovSpaceFDeriv omega₀ m k A B t) ∧
    (fastOscHarmonicTerm omega₀ m k A B (t + T) = fastOscHarmonicTerm omega₀ m k A B t) ∧
    (fastOscSpaceFDeriv omega₀ m k A B (t + T) = fastOscSpaceFDeriv omega₀ m k A B t) := by
  have htrig : ∀ j : ℕ,
      ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * (t + T) =
        ((j + 1 : ℕ) : ℝ) * (k : ℝ) * omega₀ * t + (((j + 1) * k : ℕ) : ℝ) * (2 * Real.pi) :=
    fun j ↦ by push_cast; rw [← hωT]; ring
  refine ⟨funext fun y ↦ ?_, funext fun y ↦ ?_, funext fun y ↦ ?_, funext fun y ↦ ?_⟩
  · simp only [bogolyubovTimeRem_apply]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [htrig j, Real.sin_periodic.nat_mul ((j + 1) * k), Real.cos_periodic.nat_mul ((j + 1) * k),
      time_fderiv_periodic_eq (A j) (hA_per j hjm) t y,
      time_fderiv_periodic_eq (B j) (hB_per j hjm) t y]
  · simp only [bogolyubovSpaceFDeriv_apply]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [htrig j, Real.sin_periodic.nat_mul ((j + 1) * k), Real.cos_periodic.nat_mul ((j + 1) * k),
      show A j (t + T) = A j t from funext (hA_per j hjm t),
      show B j (t + T) = B j t from funext (hB_per j hjm t)]
  · simp only [fastOscHarmonicTerm_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [htrig j, Real.cos_periodic.nat_mul ((j + 1) * k), Real.sin_periodic.nat_mul ((j + 1) * k),
      hA_per j hjm t y, hB_per j hjm t y]
  · simp only [fastOscSpaceFDeriv_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    rw [htrig j, Real.cos_periodic.nat_mul ((j + 1) * k), Real.sin_periodic.nat_mul ((j + 1) * k),
      show A j (t + T) = A j t from funext (hA_per j hjm t),
      show B j (t + T) = B j t from funext (hB_per j hjm t)]

private noncomputable def bogolyubovRHS (omega₀ : ℝ) (m k : ℕ)
    (f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ))
    (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  f₀ t (y + bogolyubovCorrector omega₀ m k A B t y) +
    fastOscHarmonicTerm omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y) -
    fastOscHarmonicTerm omega₀ m k A B t y - bogolyubovTimeRem omega₀ m k A B t y

private noncomputable def bogolyubovRectField (omega₀ : ℝ) (m k : ℕ)
    (f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ))
    (t : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t y) (bogolyubovRHS omega₀ m k f₀ A B t y)

private lemma periodic_fn_shift_eval {T : ℝ} {G : Type*} (fn : ℝ → (ℝ × ℝ) → G)
    (hper : ∀ s : ℝ, fn (s + T) = fn s) (j : ℤ) (t : ℝ) :
    fn t = fn (t - (j : ℝ) * T) :=
  ((show Function.Periodic fn T from hper).sub_int_mul_eq j).symm

private lemma bogolyubov_all_periodic {T omega₀ : ℝ} (hωT : omega₀ * T = 2 * Real.pi)
    (m k : ℕ) {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_per : ∀ j < m, ∀ t z, A j (t + T) z = A j t z)
    (hB_per : ∀ j < m, ∀ t z, B j (t + T) z = B j t z) (t : ℝ) :
    bogolyubovCorrector omega₀ m k A B (t + T) = bogolyubovCorrector omega₀ m k A B t ∧
    bogolyubovTimeRem omega₀ m k A B (t + T) = bogolyubovTimeRem omega₀ m k A B t ∧
    bogolyubovSpaceFDeriv omega₀ m k A B (t + T) = bogolyubovSpaceFDeriv omega₀ m k A B t ∧
    fastOscHarmonicTerm omega₀ m k A B (t + T) = fastOscHarmonicTerm omega₀ m k A B t ∧
    fastOscSpaceFDeriv omega₀ m k A B (t + T) = fastOscSpaceFDeriv omega₀ m k A B t :=
  ⟨funext fun y ↦ bogolyubovCorrector_periodic hωT m k hA_per hB_per t y,
    bogolyubov_terms_periodic hωT m k hA_per hB_per t⟩

private lemma bogolyubov_terms_all_bounds {T omega₀ C_u : ℝ} (hT : 0 < T)
    (hωT : omega₀ * T = 2 * Real.pi) (m k : ℕ) (hk1 : 1 ≤ k) {K_tub : Set (ℝ × ℝ)}
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_per : ∀ j < m, ∀ t z, A j (t + T) z = A j t z)
    (hB_per : ∀ j < m, ∀ t z, B j (t + T) z = B j t z)
    (hCu_bd : ∀ k ≥ 1, ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / (k : ℝ) ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / (k : ℝ) ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / (k : ℝ) ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / (k : ℝ) ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / (k : ℝ) ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u)
    (t : ℝ) {y : ℝ × ℝ} (hy : y ∈ K_tub) :
    ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
    ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
    ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
    ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
    ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
    ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
    ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
    ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u := by
  obtain ⟨j, hj⟩ := periodic_shift_mem_Icc_rect hT t
  have hp : ∀ s, bogolyubovCorrector omega₀ m k A B (s + T) = bogolyubovCorrector omega₀ m k A B s ∧
      bogolyubovTimeRem omega₀ m k A B (s + T) = bogolyubovTimeRem omega₀ m k A B s ∧
      bogolyubovSpaceFDeriv omega₀ m k A B (s + T) = bogolyubovSpaceFDeriv omega₀ m k A B s ∧
      fastOscHarmonicTerm omega₀ m k A B (s + T) = fastOscHarmonicTerm omega₀ m k A B s ∧
      fastOscSpaceFDeriv omega₀ m k A B (s + T) = fastOscSpaceFDeriv omega₀ m k A B s := fun s ↦
    bogolyubov_all_periodic hωT m k hA_per hB_per s
  rw [periodic_fn_shift_eval (bogolyubovCorrector omega₀ m k A B) (fun s ↦ (hp s).1) j t,
    periodic_fn_shift_eval (bogolyubovSpaceFDeriv omega₀ m k A B) (fun s ↦ (hp s).2.2.1) j t,
    periodic_fn_shift_eval (bogolyubovTimeRem omega₀ m k A B) (fun s ↦ (hp s).2.1) j t,
    periodic_fn_shift_eval (fastOscHarmonicTerm omega₀ m k A B) (fun s ↦ (hp s).2.2.2.1) j t,
    periodic_fn_shift_eval (fastOscSpaceFDeriv omega₀ m k A B) (fun s ↦ (hp s).2.2.2.2) j t]
  exact hCu_bd k hk1 (t - (j : ℝ) * T) hj y hy

private lemma f0_all_bounds {T Mf : ℝ} (hT : 0 < T) {K_tub : Set (ℝ × ℝ)}
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} (hf₀_per : ∀ t z, f₀ (t + T) z = f₀ t z)
    (hMf : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ K_tub,
      ‖f₀ t y‖ ≤ Mf ∧ ‖fderiv ℝ (f₀ t) y‖ ≤ Mf ∧ ‖fderiv ℝ (fun w ↦ fderiv ℝ (f₀ t) w) y‖ ≤ Mf)
    (t : ℝ) {y : ℝ × ℝ} (hy : y ∈ K_tub) :
    ‖f₀ t y‖ ≤ Mf ∧ ‖fderiv ℝ (f₀ t) y‖ ≤ Mf ∧
    ‖fderiv ℝ (fun w ↦ fderiv ℝ (f₀ t) w) y‖ ≤ Mf := by
  obtain ⟨j, hj⟩ := periodic_shift_mem_Icc_rect hT t
  rw [periodic_fn_shift_eval f₀ (fun s ↦ funext (hf₀_per s)) j t]
  exact hMf _ hj y hy

private lemma bogolyubov_quarter_tube_props {r_tub C_u : ℝ} {k : ℕ}
    (hCu_q : C_u / (k : ℝ) ≤ r_tub / 4) (hCu_d : C_u / (k : ℝ) ≤ 1 / 4)
    {U K_tub : Set (ℝ × ℝ)} (hK_sub : K_tub ⊆ U)
    {omega₀ : ℝ} {m : ℕ} {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {xBar : ℝ → ℝ × ℝ}
    (hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub)
    (hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u)
    (t : ℝ) (y : ℝ × ℝ) (hy : ‖y - xBar t‖ ≤ r_tub / 2) :
    y ∈ K_tub ∧ ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / (k : ℝ) ∧
    ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ r_tub / 4 ∧
    ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ 1 / 4 ∧
    y + bogolyubovCorrector omega₀ m k A B t y ∈ K_tub ∧
    y + bogolyubovCorrector omega₀ m k A B t y ∈ U := by
  have hyK := hK_cov t y (by linarith [norm_nonneg (y - xBar t)])
  have hbd := hcu_all t y hyK
  have hu_le : ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ r_tub / 4 := hbd.1.trans hCu_q
  have hyplusK := hK_cov t (y + bogolyubovCorrector omega₀ m k A B t y) (by
    rw [show y + bogolyubovCorrector omega₀ m k A B t y - xBar t =
      (y - xBar t) + bogolyubovCorrector omega₀ m k A B t y by abel]
    exact (norm_add_le _ _).trans (by linarith [norm_nonneg (y - xBar t)]))
  exact ⟨hyK, hbd.1, hu_le, hbd.2.1.trans hCu_d, hyplusK, hK_sub hyplusK⟩

private lemma bogolyubovRectField_periodic {T omega₀ : ℝ} (hωT : omega₀ * T = 2 * Real.pi)
    (m k : ℕ) {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} (hf₀_per : ∀ t z, f₀ (t + T) z = f₀ t z)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_per : ∀ j < m, ∀ t z, A j (t + T) z = A j t z)
    (hB_per : ∀ j < m, ∀ t z, B j (t + T) z = B j t z) (t : ℝ) (y : ℝ × ℝ) :
    bogolyubovRectField omega₀ m k f₀ A B (t + T) y =
      bogolyubovRectField omega₀ m k f₀ A B t y := by
  have hp := bogolyubov_all_periodic hωT m k hA_per hB_per t
  dsimp only [bogolyubovRectField, bogolyubovRHS]
  rw [hp.2.2.1, hp.1, hp.2.2.2.1, hp.2.1, hf₀_per t]

private lemma bogolyubovRectField_contDiffOn {omega₀ r_tub C_u : ℝ} (m k : ℕ)
    (hCu_d : C_u / (k : ℝ) ≤ 1 / 4) {U K_tub : Set (ℝ × ℝ)} (hU : IsOpen U) (hK_sub : K_tub ⊆ U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    (hω_pos : 0 < omega₀) (hk1 : 1 ≤ k) {xBar : ℝ → ℝ × ℝ}
    (hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub)
    (hr_tub : 0 < r_tub) (hCu_q : C_u / (k : ℝ) ≤ r_tub / 4)
    (hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u) :
    ContDiffOn ℝ 1 (Function.uncurry (bogolyubovRectField omega₀ m k f₀ A B))
      {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < r_tub / 2} := by
  have _ := hr_tub
  let W_half : Set (ℝ × (ℝ × ℝ)) := {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < r_tub / 2}
  have hreg := bogolyubovCorrector_contDiff_and_derivs hω_pos m hU hA_an hB_an k hk1
  have hqtr : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub / 2 →
      y ∈ K_tub ∧ ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / (k : ℝ) ∧
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ r_tub / 4 ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ 1 / 4 ∧
      y + bogolyubovCorrector omega₀ m k A B t y ∈ K_tub ∧
      y + bogolyubovCorrector omega₀ m k A B t y ∈ U := fun t y hy ↦
    bogolyubov_quarter_tube_props hCu_q hCu_d hK_sub hK_cov hcu_all t y hy
  have hDu_cd : ContDiffOn ℝ 1
      (fun q : ℝ × (ℝ × ℝ) ↦ bogolyubovSpaceFDeriv omega₀ m k A B q.1 q.2) W_half :=
    hreg.2.2.1.mono fun q (hq : ‖q.2 - xBar q.1‖ < r_tub / 2) ↦
      ⟨trivial, hK_sub (hqtr q.1 q.2 hq.le).1⟩
  have hTinv_cd := contDiffOn_clmAddIdInv hDu_cd fun q (hq : ‖q.2 - xBar q.1‖ < r_tub / 2) ↦ by
    linarith [clmDet1_ge_half (hqtr q.1 q.2 hq.le).2.2.2.1]
  have hmap_cd : ContDiffOn ℝ 1
      (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, q.2 + bogolyubovCorrector omega₀ m k A B q.1 q.2))
      W_half :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add (hreg.1.mono
      fun q (hq : ‖q.2 - xBar q.1‖ < r_tub / 2) ↦ ⟨trivial, hK_sub (hqtr q.1 q.2 hq.le).1⟩))
  have hmap_in : MapsTo
      (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, q.2 + bogolyubovCorrector omega₀ m k A B q.1 q.2))
      W_half (univ ×ˢ U) :=
    fun q (hq : ‖q.2 - xBar q.1‖ < r_tub / 2) ↦ ⟨trivial, (hqtr q.1 q.2 hq.le).2.2.2.2.2⟩
  have hf₀_cd : ContDiffOn ℝ 1 (Function.uncurry f₀) (univ ×ˢ U) :=
    (hf₀_an.contDiffOn (isOpen_univ.prod hU).uniqueDiffOn).of_le le_top
  have hF_cd := hreg.2.2.2.1
  have hF_sub : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
      fastOscHarmonicTerm omega₀ m k A B q.1 q.2) W_half :=
    hF_cd.mono fun q (hq : ‖q.2 - xBar q.1‖ < r_tub / 2) ↦
      ⟨trivial, hK_sub (hqtr q.1 q.2 hq.le).1⟩
  have hEt_sub : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦
      bogolyubovTimeRem omega₀ m k A B q.1 q.2) W_half :=
    hreg.2.1.mono fun q (hq : ‖q.2 - xBar q.1‖ < r_tub / 2) ↦
      ⟨trivial, hK_sub (hqtr q.1 q.2 hq.le).1⟩
  exact hTinv_cd.clm_apply
    ((((hf₀_cd.comp hmap_cd hmap_in).add (hF_cd.comp hmap_cd hmap_in)).sub hF_sub).sub hEt_sub)

private lemma bogolyubovRectField_val_bounds {omega₀ r_tub C_u Mf : ℝ}
    (hω_pos : 0 < omega₀) (m k : ℕ) (hk1 : 1 ≤ k) (hCu0 : 0 ≤ C_u) (hMf0 : 0 ≤ Mf)
    (hCu_q : C_u / (k : ℝ) ≤ r_tub / 4) (hCu_d : C_u / (k : ℝ) ≤ 1 / 4)
    {U K_tub : Set (ℝ × ℝ)} (hU : IsOpen U) (hK_sub : K_tub ⊆ U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ} (hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub)
    (hf_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖f₀ t y‖ ≤ Mf ∧ ‖fderiv ℝ (f₀ t) y‖ ≤ Mf ∧ ‖fderiv ℝ (fun w ↦ fderiv ℝ (f₀ t) w) y‖ ≤ Mf)
    (hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u)
    (t : ℝ) (y : ℝ × ℝ) (hy : ‖y - xBar t‖ ≤ r_tub / 4) :
    let g_k := bogolyubovRectField omega₀ m k f₀ A B
    let C_g : ℝ := 3 * (Mf + 3 * C_u) * C_u + Mf * C_u + C_u * C_u + C_u
    ‖bogolyubovRHS omega₀ m k f₀ A B t y‖ ≤ Mf + 3 * C_u ∧
    ‖g_k t y‖ ≤ 3 * (Mf + 3 * C_u) ∧
    ‖g_k t y - f₀ t y‖ ≤ C_g / (k : ℝ) := by
  intro g_k C_g
  have hreg := bogolyubovCorrector_contDiff_and_derivs hω_pos m hU hA_an hB_an k hk1
  have hy2 : ‖y - xBar t‖ ≤ r_tub / 2 := by
    linarith [hy, hCu_q, div_nonneg hCu0 (by positivity : (0 : ℝ) ≤ (k : ℝ))]
  obtain ⟨hyK, hu_bd, hu_quar, hDu_bd, hyplusK, hyplusU⟩ :=
    bogolyubov_quarter_tube_props hCu_q hCu_d hK_sub hK_cov hcu_all t y hy2
  have hcu := hcu_all t y hyK
  have hcu_plus := hcu_all t (y + bogolyubovCorrector omega₀ m k A B t y) hyplusK
  have hf_plus := hf_all t (y + bogolyubovCorrector omega₀ m k A B t y) hyplusK
  have hrhs_bd : ‖bogolyubovRHS omega₀ m k f₀ A B t y‖ ≤ Mf + 3 * C_u := by
    dsimp only [bogolyubovRHS]
    have hu_rem_le : ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u :=
      hcu.2.2.1.trans (div_le_self hCu0 (by exact_mod_cast hk1))
    calc ‖_‖
        ≤ ‖f₀ t (y + bogolyubovCorrector omega₀ m k A B t y)‖ +
            ‖fastOscHarmonicTerm omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y)‖ +
            ‖fastOscHarmonicTerm omega₀ m k A B t y‖ + ‖bogolyubovTimeRem omega₀ m k A B t y‖ :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ Mf + C_u + C_u + C_u := by
          linarith [hf_plus.1, hcu_plus.2.2.2.2.2.1, hcu.2.2.2.2.2.1]
      _ = Mf + 3 * C_u := by ring
  have hseg_sub : Metric.closedBall (xBar t) r_tub ⊆ U := fun w hw ↦
    hK_sub (hK_cov t w (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))
  have hy_cb : y ∈ Metric.closedBall (xBar t) r_tub := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith [norm_nonneg (y - xBar t)]
  have hyplus_cb :
      y + bogolyubovCorrector omega₀ m k A B t y ∈ Metric.closedBall (xBar t) r_tub := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [show y + bogolyubovCorrector omega₀ m k A B t y - xBar t =
      (y - xBar t) + bogolyubovCorrector omega₀ m k A B t y by abel]
    exact (norm_add_le _ _).trans (by linarith [norm_nonneg (y - xBar t)])
  have hf_lip :
      ‖f₀ t (y + bogolyubovCorrector omega₀ m k A B t y) - f₀ t y‖ ≤ Mf * (C_u / k) := by
    have hmvt := (convex_closedBall (xBar t) r_tub).norm_image_sub_le_of_norm_fderiv_le
      (f := f₀ t) (C := Mf)
      (fun w hw ↦ ((hf₀_an (t, w) ⟨trivial, hseg_sub hw⟩).differentiableAt.comp w
        (differentiableAt_const t |>.prodMk differentiableAt_id)))
      (fun w hw ↦ (hf_all t w (hK_cov t w (by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw))).2.1)
      hy_cb hyplus_cb
    rw [add_sub_cancel_left] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hu_bd hMf0)
  have hF_lip :
      ‖fastOscHarmonicTerm omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y) -
        fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u * (C_u / k) := by
    have hmvt := (convex_closedBall (xBar t) r_tub).norm_image_sub_le_of_norm_fderiv_le
      (f := fastOscHarmonicTerm omega₀ m k A B t) (C := C_u)
      (fun w hw ↦ (hreg.2.2.2.2 t w (hseg_sub hw)).2.2.1.differentiableAt)
      (fun w hw ↦ by
        rw [(hreg.2.2.2.2 t w (hseg_sub hw)).2.2.1.fderiv]
        exact (hcu_all t w (hK_cov t w (by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hw))).2.2.2.2.2.2.1)
      hy_cb hyplus_cb
    rw [add_sub_cancel_left] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hu_bd hCu0)
  have hrhs_diff : ‖bogolyubovRHS omega₀ m k f₀ A B t y - f₀ t y‖ ≤
      (Mf * C_u + C_u * C_u + C_u) / (k : ℝ) := by
    have hid : bogolyubovRHS omega₀ m k f₀ A B t y - f₀ t y =
        (f₀ t (y + bogolyubovCorrector omega₀ m k A B t y) - f₀ t y) +
        (fastOscHarmonicTerm omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y) -
          fastOscHarmonicTerm omega₀ m k A B t y) -
        bogolyubovTimeRem omega₀ m k A B t y := by
      dsimp only [bogolyubovRHS]; abel
    rw [hid]
    calc ‖_‖
        ≤ ‖f₀ t (y + bogolyubovCorrector omega₀ m k A B t y) - f₀ t y‖ +
            ‖fastOscHarmonicTerm omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y) -
              fastOscHarmonicTerm omega₀ m k A B t y‖ +
            ‖bogolyubovTimeRem omega₀ m k A B t y‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ Mf * (C_u / k) + C_u * (C_u / k) + C_u / k :=
          add_le_add (add_le_add hf_lip hF_lip) hcu.2.2.1
      _ = (Mf * C_u + C_u * C_u + C_u) / (k : ℝ) := by ring
  have hg_bd : ‖g_k t y‖ ≤ 3 * (Mf + 3 * C_u) :=
    ((clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t y)).le_opNorm _).trans
      (mul_le_mul (norm_clmAddIdInv_le hDu_bd) hrhs_bd (norm_nonneg _) zero_le_three)
  have hg_diff : ‖g_k t y - f₀ t y‖ ≤ C_g / (k : ℝ) := by
    have hid : g_k t y - f₀ t y =
        (clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t y) -
          ContinuousLinearMap.id ℝ (ℝ × ℝ)) (bogolyubovRHS omega₀ m k f₀ A B t y) +
          (bogolyubovRHS omega₀ m k f₀ A B t y - f₀ t y) := by
      dsimp only [g_k, bogolyubovRectField]; simp
    rw [hid]
    have h1 :
        ‖(clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t y) -
            ContinuousLinearMap.id ℝ (ℝ × ℝ)) (bogolyubovRHS omega₀ m k f₀ A B t y)‖ ≤
          3 * (C_u / k) * (Mf + 3 * C_u) :=
      ((clmAddIdInv _ - ContinuousLinearMap.id ℝ (ℝ × ℝ)).le_opNorm _).trans
        (mul_le_mul ((norm_clmAddIdInv_sub_id_le hDu_bd).trans
          (mul_le_mul_of_nonneg_left hcu.2.1 zero_le_three)) hrhs_bd (norm_nonneg _)
          (by positivity))
    exact (norm_add_le _ _).trans (by
      calc ‖_‖ + ‖bogolyubovRHS omega₀ m k f₀ A B t y - f₀ t y‖
          ≤ 3 * (C_u / k) * (Mf + 3 * C_u) + (Mf * C_u + C_u * C_u + C_u) / k :=
            add_le_add h1 hrhs_diff
        _ = C_g / (k : ℝ) := by dsimp only [C_g]; ring)
  exact ⟨hrhs_bd, hg_bd, hg_diff⟩

private lemma bogolyubovRHS_fderiv_diff_le {omega₀ r_tub C_u Mf : ℝ}
    (hω_pos : 0 < omega₀) (m k : ℕ) (hk1 : 1 ≤ k) (hr_tub : 0 < r_tub)
    (hCu0 : 0 ≤ C_u) (hMf0 : 0 ≤ Mf)
    (hCu_q : C_u / (k : ℝ) ≤ r_tub / 4) (hCu_d : C_u / (k : ℝ) ≤ 1 / 4)
    {U K_tub : Set (ℝ × ℝ)} (hU : IsOpen U) (hK_sub : K_tub ⊆ U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ} (hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub)
    (hf_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖f₀ t y‖ ≤ Mf ∧ ‖fderiv ℝ (f₀ t) y‖ ≤ Mf ∧ ‖fderiv ℝ (fun w ↦ fderiv ℝ (f₀ t) w) y‖ ≤ Mf)
    (hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u)
    (t : ℝ) (y : ℝ × ℝ) (hy : ‖y - xBar t‖ ≤ r_tub / 4) :
    DifferentiableAt ℝ (bogolyubovRHS omega₀ m k f₀ A B t) y ∧
    ‖fderiv ℝ (bogolyubovRHS omega₀ m k f₀ A B t) y - fderiv ℝ (f₀ t) y‖ ≤
      (2 * Mf * C_u + 2 * C_u * C_u + C_u) / (k : ℝ) := by
  have hreg := bogolyubovCorrector_contDiff_and_derivs hω_pos m hU hA_an hB_an k hk1
  have hy2 : ‖y - xBar t‖ ≤ r_tub / 2 := by linarith
  obtain ⟨hyK, hu_bd, _, _, hyplusK, hyplusU⟩ :=
    bogolyubov_quarter_tube_props hCu_q hCu_d hK_sub hK_cov hcu_all t y hy2
  have hcu := hcu_all t y hyK
  have hcu_plus := hcu_all t (y + bogolyubovCorrector omega₀ m k A B t y) hyplusK
  have hf_plus := hf_all t (y + bogolyubovCorrector omega₀ m k A B t y) hyplusK
  have hrhs_da : HasFDerivAt (bogolyubovRHS omega₀ m k f₀ A B t)
      ((fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y)).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) + bogolyubovSpaceFDeriv omega₀ m k A B t y) +
        (fastOscSpaceFDeriv omega₀ m k A B t
            (y + bogolyubovCorrector omega₀ m k A B t y)).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) + bogolyubovSpaceFDeriv omega₀ m k A B t y) -
        fastOscSpaceFDeriv omega₀ m k A B t y -
        fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y) y := by
    have hφ_da : HasFDerivAt (fun w ↦ w + bogolyubovCorrector omega₀ m k A B t w)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ) + bogolyubovSpaceFDeriv omega₀ m k A B t y) y :=
      (hasFDerivAt_id y).add (hreg.2.2.2.2 t y (hK_sub hyK)).2.1
    have hf0_plus_da : HasFDerivAt (f₀ t)
        (fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y))
        (y + bogolyubovCorrector omega₀ m k A B t y) :=
      ((hf₀_an (t, y + bogolyubovCorrector omega₀ m k A B t y)
        ⟨trivial, hyplusU⟩).differentiableAt.comp
          (y + bogolyubovCorrector omega₀ m k A B t y)
          (differentiableAt_const t |>.prodMk differentiableAt_id)).hasFDerivAt
    have hFk_plus_da :=
      (hreg.2.2.2.2 t (y + bogolyubovCorrector omega₀ m k A B t y) hyplusU).2.2.1
    have hFk_y_da := (hreg.2.2.2.2 t y (hK_sub hyK)).2.2.1
    have hurem_da := (hreg.2.2.2.2 t y (hK_sub hyK)).2.2.2.1
    exact (((hf0_plus_da.comp y hφ_da).add (hFk_plus_da.comp y hφ_da)).sub hFk_y_da).sub hurem_da
  have hseg_sub : Metric.closedBall (xBar t) r_tub ⊆ U := fun w hw ↦
    hK_sub (hK_cov t w (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw))
  have hy_cb : y ∈ Metric.closedBall (xBar t) r_tub := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hyplus_cb :
      y + bogolyubovCorrector omega₀ m k A B t y ∈ Metric.closedBall (xBar t) r_tub := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [show y + bogolyubovCorrector omega₀ m k A B t y - xBar t =
      (y - xBar t) + bogolyubovCorrector omega₀ m k A B t y by abel]
    exact (norm_add_le _ _).trans (by linarith [hu_bd, hCu_q])
  refine ⟨hrhs_da.differentiableAt, ?_⟩
  rw [hrhs_da.fderiv]
  have hsplit :
      (fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y)).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) + bogolyubovSpaceFDeriv omega₀ m k A B t y) +
        (fastOscSpaceFDeriv omega₀ m k A B t
            (y + bogolyubovCorrector omega₀ m k A B t y)).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) + bogolyubovSpaceFDeriv omega₀ m k A B t y) -
        fastOscSpaceFDeriv omega₀ m k A B t y -
        fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y - fderiv ℝ (f₀ t) y =
        ((fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y) - fderiv ℝ (f₀ t) y) +
          (fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y)).comp
            (bogolyubovSpaceFDeriv omega₀ m k A B t y)) +
        ((fastOscSpaceFDeriv omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y) -
            fastOscSpaceFDeriv omega₀ m k A B t y) +
          (fastOscSpaceFDeriv omega₀ m k A B t
              (y + bogolyubovCorrector omega₀ m k A B t y)).comp
            (bogolyubovSpaceFDeriv omega₀ m k A B t y)) -
        fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y := by
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_id]; abel
  rw [hsplit]
  have hdf_lip :
      ‖fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y) - fderiv ℝ (f₀ t) y‖ ≤
        Mf * (C_u / k) := by
    have hslice : ContDiffOn ℝ 2 (f₀ t) U :=
      (hf₀_an.contDiffOn (n := 2) (isOpen_univ.prod hU).uniqueDiffOn).comp
        ((contDiff_const.prodMk contDiff_id).contDiffOn (s := U))
        fun x hx ↦ ⟨trivial, hx⟩
    have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ (f₀ t)) U := hslice.fderiv_of_isOpen hU (by norm_num)
    have hmvt := (convex_closedBall (xBar t) r_tub).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ (f₀ t)) (C := Mf)
      (fun w hw ↦ (hfd_cd.contDiffAt (hU.mem_nhds (hseg_sub hw))).differentiableAt one_ne_zero)
      (fun w hw ↦ (hf_all t w (hK_cov t w (by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw))).2.2)
      hy_cb hyplus_cb
    rw [add_sub_cancel_left] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hu_bd hMf0)
  have hDF_lip :
      ‖fastOscSpaceFDeriv omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y) -
        fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u * (C_u / k) := by
    have hmvt := (convex_closedBall (xBar t) r_tub).norm_image_sub_le_of_norm_fderiv_le
      (f := fastOscSpaceFDeriv omega₀ m k A B t) (C := C_u)
      (fun w hw ↦ (hreg.2.2.2.2 t w (hseg_sub hw)).2.2.2.2.2.1.differentiableAt)
      (fun w hw ↦ (hcu_all t w (hK_cov t w (by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hw))).2.2.2.2.2.2.2)
      hy_cb hyplus_cb
    rw [add_sub_cancel_left] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left hu_bd hCu0)
  have hc1 :
      ‖(fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y)).comp
          (bogolyubovSpaceFDeriv omega₀ m k A B t y)‖ ≤ Mf * (C_u / k) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hf_plus.2.1 hcu.2.1 (norm_nonneg _) hMf0)
  have hc2 :
      ‖(fastOscSpaceFDeriv omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y)).comp
          (bogolyubovSpaceFDeriv omega₀ m k A B t y)‖ ≤ C_u * (C_u / k) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hcu_plus.2.2.2.2.2.2.1 hcu.2.1 (norm_nonneg _) hCu0)
  have htri :
      ‖((fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y) - fderiv ℝ (f₀ t) y) +
          (fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y)).comp
            (bogolyubovSpaceFDeriv omega₀ m k A B t y)) +
        ((fastOscSpaceFDeriv omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y) -
            fastOscSpaceFDeriv omega₀ m k A B t y) +
          (fastOscSpaceFDeriv omega₀ m k A B t
              (y + bogolyubovCorrector omega₀ m k A B t y)).comp
            (bogolyubovSpaceFDeriv omega₀ m k A B t y)) -
        fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤
      (‖fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y) - fderiv ℝ (f₀ t) y‖ +
          ‖(fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y)).comp
            (bogolyubovSpaceFDeriv omega₀ m k A B t y)‖) +
        (‖fastOscSpaceFDeriv omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y) -
            fastOscSpaceFDeriv omega₀ m k A B t y‖ +
          ‖(fastOscSpaceFDeriv omega₀ m k A B t
              (y + bogolyubovCorrector omega₀ m k A B t y)).comp
            (bogolyubovSpaceFDeriv omega₀ m k A B t y)‖) +
        ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ :=
    (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) (norm_add_le _ _))) le_rfl)
  calc _ ≤ (‖fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y) - fderiv ℝ (f₀ t) y‖ +
          ‖(fderiv ℝ (f₀ t) (y + bogolyubovCorrector omega₀ m k A B t y)).comp
            (bogolyubovSpaceFDeriv omega₀ m k A B t y)‖) +
        (‖fastOscSpaceFDeriv omega₀ m k A B t (y + bogolyubovCorrector omega₀ m k A B t y) -
            fastOscSpaceFDeriv omega₀ m k A B t y‖ +
          ‖(fastOscSpaceFDeriv omega₀ m k A B t
              (y + bogolyubovCorrector omega₀ m k A B t y)).comp
            (bogolyubovSpaceFDeriv omega₀ m k A B t y)‖) +
        ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ := htri
    _ ≤ (Mf * (C_u / k) + Mf * (C_u / k)) + (C_u * (C_u / k) + C_u * (C_u / k)) + C_u / k := by
        linarith [hcu.2.2.2.1]
    _ = (2 * Mf * C_u + 2 * C_u * C_u + C_u) / (k : ℝ) := by ring

private lemma clm_apply_fderiv_sub_le
    (T : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (R F₀ : (ℝ × ℝ) → (ℝ × ℝ)) (y : ℝ × ℝ)
    {T' : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))}
    {dT dR dTid mR mF : ℝ}
    (hT_da : HasFDerivAt T T' y) (hR_da : DifferentiableAt ℝ R y)
    (hT_norm : ‖T y‖ ≤ 3) (hT_sub : ‖T y - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ dTid)
    (hT'_bd : ‖T'‖ ≤ dT)
    (hR_fd : ‖fderiv ℝ R y - fderiv ℝ F₀ y‖ ≤ dR)
    (hR_bd : ‖R y‖ ≤ mR) (hF_bd : ‖fderiv ℝ F₀ y‖ ≤ mF)
    (hdT0 : 0 ≤ dT) (hdTid0 : 0 ≤ dTid) (hmR0 : 0 ≤ mR) :
    ‖fderiv ℝ (fun w ↦ T w (R w)) y - fderiv ℝ F₀ y‖ ≤ 3 * dR + dTid * mF + dT * mR := by
  have hcomp_da : HasFDerivAt (fun w ↦ T w (R w))
      ((T y).comp (fderiv ℝ R y) + T'.flip (R y)) y :=
    hT_da.clm_apply hR_da.hasFDerivAt
  have hid : fderiv ℝ (fun w ↦ T w (R w)) y - fderiv ℝ F₀ y =
      (T y).comp (fderiv ℝ R y - fderiv ℝ F₀ y) +
        (T y - ContinuousLinearMap.id ℝ (ℝ × ℝ)).comp (fderiv ℝ F₀ y) +
        T'.flip (R y) := by
    rw [hcomp_da.fderiv]
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.id_comp]; abel
  rw [hid]
  have h1 : ‖(T y).comp (fderiv ℝ R y - fderiv ℝ F₀ y)‖ ≤ 3 * dR :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hT_norm hR_fd (norm_nonneg _)
      zero_le_three)
  have h2 : ‖(T y - ContinuousLinearMap.id ℝ (ℝ × ℝ)).comp (fderiv ℝ F₀ y)‖ ≤ dTid * mF :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hT_sub hF_bd (norm_nonneg _) hdTid0)
  have h3 : ‖T'.flip (R y)‖ ≤ dT * mR := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hdT0 hmR0) fun w ↦ ?_
    simp only [ContinuousLinearMap.flip_apply]
    calc ‖(T' w) (R y)‖
        ≤ ‖T' w‖ * ‖R y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖T'‖ * ‖w‖) * ‖R y‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ (dT * ‖w‖) * mR :=
          mul_le_mul (mul_le_mul_of_nonneg_right hT'_bd (norm_nonneg _)) hR_bd (norm_nonneg _)
            (mul_nonneg hdT0 (norm_nonneg _))
      _ = dT * mR * ‖w‖ := by ring
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add h1 h2) h3)

private lemma bogolyubov_ball_mem_U_and_Du {omega₀ r_tub C_u : ℝ} (m k : ℕ)
    (hCu_q : C_u / (k : ℝ) ≤ r_tub / 4) (hCu_d : C_u / (k : ℝ) ≤ 1 / 4)
    {U K_tub : Set (ℝ × ℝ)} (hK_sub : K_tub ⊆ U)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    {xBar : ℝ → ℝ × ℝ} (hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub)
    (hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u)
    (t : ℝ) (w : ℝ × ℝ) (hw : w ∈ Metric.ball (xBar t) (r_tub / 2)) :
    w ∈ U ∧ ‖bogolyubovSpaceFDeriv omega₀ m k A B t w‖ ≤ 1 / 4 := by
  have hw2 : ‖w - xBar t‖ ≤ r_tub / 2 := (dist_eq_norm w (xBar t) ▸ Metric.mem_ball.mp hw).le
  obtain ⟨hwK, _, _, hwDu, _, _⟩ :=
    bogolyubov_quarter_tube_props hCu_q hCu_d hK_sub hK_cov hcu_all t w hw2
  exact ⟨hK_sub hwK, hwDu⟩

private lemma bogolyubovSpaceFDeriv_ball_contDiffOn {omega₀ r_tub C_u : ℝ}
    (hω_pos : 0 < omega₀) (m k : ℕ) (hk1 : 1 ≤ k)
    (hCu_q : C_u / (k : ℝ) ≤ r_tub / 4) (hCu_d : C_u / (k : ℝ) ≤ 1 / 4)
    {U K_tub : Set (ℝ × ℝ)} (hU : IsOpen U) (hK_sub : K_tub ⊆ U)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ} (hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub)
    (hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u)
    (t : ℝ) :
    ContDiffOn ℝ 1 (bogolyubovSpaceFDeriv omega₀ m k A B t)
      (Metric.ball (xBar t) (r_tub / 2)) ∧
    ∀ w ∈ Metric.ball (xBar t) (r_tub / 2), ‖bogolyubovSpaceFDeriv omega₀ m k A B t w‖ ≤ 1 / 4 := by
  have hreg := bogolyubovCorrector_contDiff_and_derivs hω_pos m hU hA_an hB_an k hk1
  have hmap : ContDiffOn ℝ 1 (fun w : ℝ × ℝ ↦ (t, w)) (Metric.ball (xBar t) (r_tub / 2)) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hcd_raw := hreg.2.2.1.comp hmap fun w hw ↦
    ⟨trivial, (bogolyubov_ball_mem_U_and_Du m k hCu_q hCu_d hK_sub hK_cov hcu_all t w hw).1⟩
  have hcd : ContDiffOn ℝ 1 (bogolyubovSpaceFDeriv omega₀ m k A B t)
      (Metric.ball (xBar t) (r_tub / 2)) := by
    simpa only [Function.comp_def] using hcd_raw
  exact ⟨hcd, fun w hw ↦
    (bogolyubov_ball_mem_U_and_Du m k hCu_q hCu_d hK_sub hK_cov hcu_all t w hw).2⟩

private lemma bogolyubovInvDF_props {omega₀ r_tub C_u : ℝ}
    (hω_pos : 0 < omega₀) (m k : ℕ) (hk1 : 1 ≤ k) (hr_tub : 0 < r_tub)
    (hCu_q : C_u / (k : ℝ) ≤ r_tub / 4) (hCu_d : C_u / (k : ℝ) ≤ 1 / 4)
    {U K_tub : Set (ℝ × ℝ)} (hU : IsOpen U) (hK_sub : K_tub ⊆ U)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ} (hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub)
    (hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u)
    (t : ℝ) (y : ℝ × ℝ) (hy : ‖y - xBar t‖ ≤ r_tub / 4) :
    HasFDerivAt (fun w ↦ clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t w))
      (fderiv ℝ (fun w ↦ clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t w)) y) y ∧
    ‖clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t y)‖ ≤ 3 ∧
    ‖clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t y) -
      ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 3 * (C_u / k) ∧
    ‖fderiv ℝ (fun w ↦ clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t w)) y‖ ≤
      9 * (C_u / k) := by
  have hy2 : ‖y - xBar t‖ ≤ r_tub / 2 := hy.trans (by linarith [hr_tub])
  obtain ⟨hyK, _, _, hDu_bd, _, _⟩ :=
    bogolyubov_quarter_tube_props hCu_q hCu_d hK_sub hK_cov hcu_all t y hy2
  have hcu := hcu_all t y hyK
  have hy_ball : y ∈ Metric.ball (xBar t) (r_tub / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hV_open : IsOpen (Metric.ball (xBar t) (r_tub / 2)) := isOpen_ball
  obtain ⟨hDu_slice_cd, hDu_ball_bd⟩ := bogolyubovSpaceFDeriv_ball_contDiffOn hω_pos m k hk1
    hCu_q hCu_d hU hK_sub hA_an hB_an hK_cov hcu_all t
  obtain ⟨hT_da, hT_fd_raw⟩ :=
    norm_fderiv_clmAddIdInv_le hV_open hDu_slice_cd hDu_ball_bd hy_ball
  have hT_fd_bd :
      ‖fderiv ℝ (fun w ↦ clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t w)) y‖ ≤
        9 * (C_u / k) :=
    hT_fd_raw.trans (mul_le_mul_of_nonneg_left hcu.2.2.2.2.1 (by norm_num : (0 : ℝ) ≤ 9))
  have hT_sub :
      ‖clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t y) -
        ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 3 * (C_u / k) :=
    (norm_clmAddIdInv_sub_id_le hDu_bd).trans (mul_le_mul_of_nonneg_left hcu.2.1 zero_le_three)
  exact ⟨hT_da, norm_clmAddIdInv_le hDu_bd, hT_sub, hT_fd_bd⟩

private lemma bogolyubovRectField_fderiv_bounds {omega₀ r_tub C_u Mf : ℝ}
    (hω_pos : 0 < omega₀) (m k : ℕ) (hk1 : 1 ≤ k) (hr_tub : 0 < r_tub)
    (hCu0 : 0 ≤ C_u) (hMf0 : 0 ≤ Mf)
    (hCu_q : C_u / (k : ℝ) ≤ r_tub / 4) (hCu_d : C_u / (k : ℝ) ≤ 1 / 4)
    {U K_tub : Set (ℝ × ℝ)} (hU : IsOpen U) (hK_sub : K_tub ⊆ U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ} (hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub)
    (hf_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖f₀ t y‖ ≤ Mf ∧ ‖fderiv ℝ (f₀ t) y‖ ≤ Mf ∧ ‖fderiv ℝ (fun w ↦ fderiv ℝ (f₀ t) w) y‖ ≤ Mf)
    (hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u)
    (t : ℝ) (y : ℝ × ℝ) (hy : ‖y - xBar t‖ ≤ r_tub / 4)
    (hrhs_bd : ‖bogolyubovRHS omega₀ m k f₀ A B t y‖ ≤ Mf + 3 * C_u) :
    let g_k := bogolyubovRectField omega₀ m k f₀ A B
    let C_dg : ℝ := 27 * C_u * (Mf + 3 * C_u) +
      3 * (2 * Mf * C_u + 2 * C_u * C_u + C_u) + 3 * Mf * C_u
    ‖fderiv ℝ (g_k t) y - fderiv ℝ (f₀ t) y‖ ≤ C_dg / (k : ℝ) ∧
    ‖fderiv ℝ (g_k t) y‖ ≤ C_dg + Mf := by
  intro g_k C_dg
  have hyK : y ∈ K_tub := hK_cov t y (by linarith [norm_nonneg (y - xBar t)])
  have hf := hf_all t y hyK
  obtain ⟨hT_da, hT_norm, hT_sub, hT_fd_bd⟩ := bogolyubovInvDF_props hω_pos m k hk1 hr_tub
    hCu_q hCu_d hU hK_sub hA_an hB_an hK_cov hcu_all t y hy
  obtain ⟨hrhs_da, hrhs_fd_diff⟩ := bogolyubovRHS_fderiv_diff_le hω_pos m k hk1 hr_tub hCu0 hMf0
    hCu_q hCu_d hU hK_sub hf₀_an hA_an hB_an hK_cov hf_all hcu_all t y hy
  have hdiff_raw := clm_apply_fderiv_sub_le
    (fun w ↦ clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t w))
    (bogolyubovRHS omega₀ m k f₀ A B t) (f₀ t) y
    hT_da hrhs_da hT_norm hT_sub hT_fd_bd hrhs_fd_diff hrhs_bd hf.2.1
    (by positivity) (by positivity) (by positivity)
  have hg_fn_eq : (fun w ↦ clmAddIdInv (bogolyubovSpaceFDeriv omega₀ m k A B t w)
      (bogolyubovRHS omega₀ m k f₀ A B t w)) = g_k t := rfl
  rw [hg_fn_eq] at hdiff_raw
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hg_fd_diff : ‖fderiv ℝ (g_k t) y - fderiv ℝ (f₀ t) y‖ ≤ C_dg / (k : ℝ) := by
    refine hdiff_raw.trans ?_
    calc 3 * ((2 * Mf * C_u + 2 * C_u * C_u + C_u) / (k : ℝ)) +
            3 * (C_u / k) * Mf + 9 * (C_u / k) * (Mf + 3 * C_u)
        = (18 * Mf * C_u + 33 * C_u ^ 2 + 3 * C_u) / (k : ℝ) := by ring
      _ ≤ (36 * Mf * C_u + 87 * C_u ^ 2 + 3 * C_u) / (k : ℝ) := by
          gcongr <;> nlinarith [mul_nonneg hMf0 hCu0, sq_nonneg C_u]
      _ = C_dg / (k : ℝ) := by dsimp only [C_dg]; ring
  have hg_fd_bd : ‖fderiv ℝ (g_k t) y‖ ≤ C_dg + Mf := by
    have hCdg0 : 0 ≤ C_dg := by dsimp only [C_dg]; positivity
    have h1 : C_dg / (k : ℝ) ≤ C_dg := div_le_self hCdg0 (by exact_mod_cast hk1)
    have h2 : ‖fderiv ℝ (g_k t) y‖ ≤
        ‖fderiv ℝ (g_k t) y - fderiv ℝ (f₀ t) y‖ + ‖fderiv ℝ (f₀ t) y‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (fderiv ℝ (g_k t) y - fderiv ℝ (f₀ t) y) (fderiv ℝ (f₀ t) y)
    exact h2.trans (add_le_add (hg_fd_diff.trans h1) hf.2.1)
  exact ⟨hg_fd_diff, hg_fd_bd⟩

private lemma bogolyubovRectField_rectify_hasDerivAt {omega₀ r_tub C_u : ℝ} (hω_pos : 0 < omega₀)
    (m k : ℕ) (hk1 : 1 ≤ k) (hCu_q : C_u / (k : ℝ) ≤ r_tub / 4) (hCu_d : C_u / (k : ℝ) ≤ 1 / 4)
    {U K_tub : Set (ℝ × ℝ)} (hU : IsOpen U) (hK_sub : K_tub ⊆ U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)} {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    {xBar : ℝ → ℝ × ℝ} (hK_cov : ∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub → y ∈ K_tub)
    (hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u)
    (y : ℝ → ℝ × ℝ) (t : ℝ) (hy : ‖y t - xBar t‖ ≤ r_tub / 4)
    (hdy : HasDerivAt y (bogolyubovRectField omega₀ m k f₀ A B t (y t)) t) :
    HasDerivAt (fun s ↦ y s + bogolyubovCorrector omega₀ m k A B s (y s))
      (f₀ t (y t + bogolyubovCorrector omega₀ m k A B t (y t)) +
        fastOscHarmonicTerm omega₀ m k A B t
          (y t + bogolyubovCorrector omega₀ m k A B t (y t))) t := by
  let g_k := bogolyubovRectField omega₀ m k f₀ A B
  have hreg := bogolyubovCorrector_contDiff_and_derivs hω_pos m hU hA_an hB_an k hk1
  have hy2 : ‖y t - xBar t‖ ≤ r_tub / 2 := by linarith [norm_nonneg (y t - xBar t)]
  obtain ⟨hyK, _, _, hDu_bd, _, _⟩ :=
    bogolyubov_quarter_tube_props hCu_q hCu_d hK_sub hK_cov hcu_all t (y t) hy2
  have hreg_pt := hreg.2.2.2.2 t (y t) (hK_sub hyK)
  have hcomp : HasDerivAt (fun s ↦ bogolyubovCorrector omega₀ m k A B s (y s))
      ((fastOscHarmonicTerm omega₀ m k A B t (y t) +
          bogolyubovTimeRem omega₀ m k A B t (y t)) +
        bogolyubovSpaceFDeriv omega₀ m k A B t (y t) (g_k t (y t))) t := by
    have hpair : HasDerivAt (fun s ↦ (s, y s))
        ((1 : ℝ), bogolyubovRectField omega₀ m k f₀ A B t (y t)) t :=
      (hasDerivAt_id' t).prodMk hdy
    have hc := hreg_pt.2.2.2.2.2.2.comp_hasDerivAt t hpair
    simpa only [Function.comp_def, id_eq, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', one_smul] using hc
  have hchain : HasDerivAt (fun s ↦ y s + bogolyubovCorrector omega₀ m k A B s (y s))
      (g_k t (y t) +
        ((fastOscHarmonicTerm omega₀ m k A B t (y t) +
            bogolyubovTimeRem omega₀ m k A B t (y t)) +
          bogolyubovSpaceFDeriv omega₀ m k A B t (y t) (g_k t (y t)))) t :=
    hdy.add hcomp
  have hdet : clmDet1 (bogolyubovSpaceFDeriv omega₀ m k A B t (y t)) ≠ 0 := by
    linarith [clmDet1_ge_half hDu_bd]
  have hinv_id : g_k t (y t) + bogolyubovSpaceFDeriv omega₀ m k A B t (y t) (g_k t (y t)) =
      bogolyubovRHS omega₀ m k f₀ A B t (y t) := by
    have hid := id_add_comp_clmAddIdInv hdet
    have h_app := congrArg (fun L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦
      L (bogolyubovRHS omega₀ m k f₀ A B t (y t))) hid
    simpa only [g_k, bogolyubovRectField, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply] using h_app
  refine hchain.congr_deriv ?_
  calc g_k t (y t) + ((fastOscHarmonicTerm omega₀ m k A B t (y t) +
          bogolyubovTimeRem omega₀ m k A B t (y t)) +
          bogolyubovSpaceFDeriv omega₀ m k A B t (y t) (g_k t (y t)))
      = (g_k t (y t) + bogolyubovSpaceFDeriv omega₀ m k A B t (y t) (g_k t (y t))) +
          fastOscHarmonicTerm omega₀ m k A B t (y t) +
          bogolyubovTimeRem omega₀ m k A B t (y t) := by abel
    _ = bogolyubovRHS omega₀ m k f₀ A B t (y t) + fastOscHarmonicTerm omega₀ m k A B t (y t) +
          bogolyubovTimeRem omega₀ m k A B t (y t) := by rw [hinv_id]
    _ = f₀ t (y t + bogolyubovCorrector omega₀ m k A B t (y t)) +
          fastOscHarmonicTerm omega₀ m k A B t
            (y t + bogolyubovCorrector omega₀ m k A B t (y t)) := by
        dsimp only [bogolyubovRHS]; abel

/-- **Bogolyubov near-identity rectification field and quantitative `O(1 / k)` bounds**:
produces a tubular neighborhood around `xBar`, uniform constants `C_u, C_g, C_dg, M_f, L₀ ≥ 0`,
and a threshold `K₁ ≥ 1` such that for every `k ≥ K₁`, there exists a `T`-periodic `C¹` field
`g_k` on `{q | ‖q.2 - xBar q.1‖ < r_tub / 2}` obeying `O(1 / k)` `C¹` approximation to `f₀` on
`{‖y - xBar t‖ ≤ r_tub / 4}` and rectifying `y' = g_k(t, y)` into `z' = f_k(t, z)` via
`z(t) = y(t) + u_k(t, y(t))`. -/
theorem exists_bogolyubov_rectification_field {T omega₀ : ℝ} (hT : 0 < T) (hω_pos : 0 < omega₀)
    (hωT : omega₀ * T = 2 * Real.pi) (m : ℕ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f₀ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hf₀_an : AnalyticOnNhd ℝ (Function.uncurry f₀) (univ ×ˢ U))
    (hf₀_per : ∀ t z, f₀ (t + T) z = f₀ t z)
    {A B : ℕ → ℝ → (ℝ × ℝ) → (ℝ × ℝ)}
    (hA_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (A j)) (univ ×ˢ U))
    (hB_an : ∀ j < m, AnalyticOnNhd ℝ (Function.uncurry (B j)) (univ ×ˢ U))
    (hA_per : ∀ j < m, ∀ t z, A j (t + T) z = A j t z)
    (hB_per : ∀ j < m, ∀ t z, B j (t + T) z = B j t z)
    {xBar : ℝ → ℝ × ℝ} (hxBar_per : IsNonautPeriodicODESol T f₀ xBar)
    (hxBar_U : ∀ t ∈ Icc (0 : ℝ) T, xBar t ∈ U) :
    ∃ (r_tub C_u C_g C_dg M_f L₀ : ℝ) (K₁ : ℕ),
      0 < r_tub ∧ 0 ≤ C_u ∧ 0 ≤ C_g ∧ 0 ≤ C_dg ∧ 0 ≤ M_f ∧ 0 ≤ L₀ ∧ 1 ≤ K₁ ∧
      (∀ k ≥ K₁, ∃ g_k : ℝ → (ℝ × ℝ) → (ℝ × ℝ),
        (∀ t y, g_k (t + T) y = g_k t y) ∧
        ContDiffOn ℝ 1 (Function.uncurry g_k)
          {q : ℝ × (ℝ × ℝ) | ‖q.2 - xBar q.1‖ < r_tub / 2} ∧
        (∀ t : ℝ, ∀ y : ℝ × ℝ, ‖y - xBar t‖ ≤ r_tub / 4 →
          ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / (k : ℝ) ∧
          ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ r_tub / 4 ∧
          y + bogolyubovCorrector omega₀ m k A B t y ∈ U ∧
          ‖g_k t y‖ ≤ M_f ∧
          ‖g_k t y - f₀ t y‖ ≤ C_g / (k : ℝ) ∧
          ‖fderiv ℝ (g_k t) y - fderiv ℝ (f₀ t) y‖ ≤ C_dg / (k : ℝ) ∧
          ‖fderiv ℝ (g_k t) y‖ ≤ L₀) ∧
        (∀ (y : ℝ → ℝ × ℝ) (t : ℝ), ‖y t - xBar t‖ ≤ r_tub / 4 →
          HasDerivAt y (g_k t (y t)) t →
          HasDerivAt (fun s ↦ y s + bogolyubovCorrector omega₀ m k A B s (y s))
            (f₀ t (y t + bogolyubovCorrector omega₀ m k A B t (y t)) +
              fastOscHarmonicTerm omega₀ m k A B t
                (y t + bogolyubovCorrector omega₀ m k A B t (y t))) t)) := by
  obtain ⟨r_tub, K_tub, hr_tub, hK_cpt, hK_sub, hK_cov, Mf, hMf0, hMf⟩ :=
    exists_tube_radius_and_bounds_rect hT hU hf₀_an hxBar_per hxBar_U
  obtain ⟨C_u, hCu0, hCu_bd⟩ := bogolyubovCorrector_bounds (T := T) hω_pos m hU hK_cpt hK_sub
    hA_an hB_an
  let C_g : ℝ := 3 * (Mf + 3 * C_u) * C_u + Mf * C_u + C_u * C_u + C_u
  let C_dg : ℝ := 27 * C_u * (Mf + 3 * C_u) +
    3 * (2 * Mf * C_u + 2 * C_u * C_u + C_u) + 3 * Mf * C_u
  let M_f : ℝ := 3 * (Mf + 3 * C_u)
  let L₀ : ℝ := C_dg + Mf
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (max (4 * C_u / r_tub) (4 * C_u) + 1)
  have hK₁_ge : 1 ≤ K₁ := by
    have : (1 : ℝ) < (K₁ : ℝ) := lt_of_le_of_lt
      (by linarith [show 0 ≤ max (4 * C_u / r_tub) (4 * C_u) by positivity]) hK₁
    exact_mod_cast this.le
  refine ⟨r_tub, C_u, C_g, C_dg, M_f, L₀, K₁, hr_tub, hCu0, by positivity, by positivity,
    by positivity, by positivity, hK₁_ge, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := hK₁_ge.trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hCu_q : C_u / (k : ℝ) ≤ r_tub / 4 := by
    have hK_lt : 4 * C_u / r_tub < (k : ℝ) := lt_of_le_of_lt
      (by linarith [le_max_left (4 * C_u / r_tub) (4 * C_u)]) (hK₁.trans_le (by exact_mod_cast hk))
    rw [div_le_div_iff₀ hk_pos (by norm_num)]; rw [div_lt_iff₀ hr_tub] at hK_lt; linarith
  have hCu_d : C_u / (k : ℝ) ≤ 1 / 4 := by
    have hK_lt : 4 * C_u < (k : ℝ) := lt_of_le_of_lt
      (by linarith [le_max_right (4 * C_u / r_tub) (4 * C_u)]) (hK₁.trans_le (by exact_mod_cast hk))
    rw [div_le_iff₀ hk_pos]; linarith
  have hcu_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖bogolyubovCorrector omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖bogolyubovTimeRem omega₀ m k A B t y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovTimeRem omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fderiv ℝ (fun w ↦ bogolyubovSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u / k ∧
      ‖fastOscHarmonicTerm omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fastOscSpaceFDeriv omega₀ m k A B t y‖ ≤ C_u ∧
      ‖fderiv ℝ (fun w ↦ fastOscSpaceFDeriv omega₀ m k A B t w) y‖ ≤ C_u := fun t y hy ↦
    bogolyubov_terms_all_bounds hT hωT m k hk1 hA_per hB_per hCu_bd t hy
  have hf_all : ∀ t : ℝ, ∀ y ∈ K_tub,
      ‖f₀ t y‖ ≤ Mf ∧ ‖fderiv ℝ (f₀ t) y‖ ≤ Mf ∧
      ‖fderiv ℝ (fun w ↦ fderiv ℝ (f₀ t) w) y‖ ≤ Mf := fun t y hy ↦
    f0_all_bounds hT hf₀_per hMf t hy
  refine ⟨bogolyubovRectField omega₀ m k f₀ A B,
    bogolyubovRectField_periodic hωT m k hf₀_per hA_per hB_per,
    bogolyubovRectField_contDiffOn m k hCu_d hU hK_sub hf₀_an hA_an hB_an hω_pos hk1
      hK_cov hr_tub hCu_q hcu_all,
    fun t y hy ↦ ?_,
    fun y t hy hdy ↦ bogolyubovRectField_rectify_hasDerivAt hω_pos m k hk1 hCu_q hCu_d hU hK_sub
      hA_an hB_an hK_cov hcu_all y t hy hdy⟩
  have hqtr := bogolyubov_quarter_tube_props hCu_q hCu_d hK_sub hK_cov hcu_all t y (by linarith)
  have hvb := bogolyubovRectField_val_bounds hω_pos m k hk1 hCu0 hMf0 hCu_q hCu_d hU hK_sub
    hf₀_an hA_an hB_an hK_cov hf_all hcu_all t y hy
  have hfb := bogolyubovRectField_fderiv_bounds hω_pos m k hk1 hr_tub hCu0 hMf0 hCu_q hCu_d
    hU hK_sub hf₀_an hA_an hB_an hK_cov hf_all hcu_all t y hy hvb.1
  exact ⟨hqtr.2.1, hqtr.2.2.1, hqtr.2.2.2.2.2, hvb.2.1, hvb.2.2, hfb.1, hfb.2⟩

end RectificationField

end ODE
