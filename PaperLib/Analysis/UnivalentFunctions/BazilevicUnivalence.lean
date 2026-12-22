module

public import PaperLib.Analysis.UnivalentFunctions.Bazilevic

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Bazilevič's Univalence Theorem and Classical Function-Class Inclusions

Proves Bazilevič's univalence theorem ($\mathcal{B} \subseteq \mathcal{S}$) and the inclusion
chain $\mathcal{K} \subseteq \mathcal{S}^*(\alpha) \subseteq \mathcal{C} \subseteq \mathcal{B}
\subseteq \mathcal{S}$ on `Metric.ball (0 : ℂ) 1`, all under standard Lean axioms.

## References

* Om Ahuja, Asena Çetinkaya, Naveen Kumar Jain, *Mittag-Leffler Operator Connected with Certain
  Subclasses of Bazilevič functions*, arXiv:2109.13509 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Complex

/-! ### 1. Radial retraction and Bazilevič ODE flow -/

private noncomputable def bazilevicD (p' q : ℂ → ℂ) (ϑ τ t : ℝ) (z : ℂ) : ℂ :=
  p' z + (t : ℂ) * ((ϑ : ℂ) * q z + (τ : ℂ) * I)

private noncomputable def bazilevicH (Q G : ℂ → ℂ) (a : ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  Q z + a * (t : ℂ) * G z

private noncomputable def bazilevicM (Q G : ℂ → ℂ) (a : ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  holomorphicLogBall (fun u ↦ bazilevicH Q G a t u / (1 + a * (t : ℂ))) z

private lemma bazilevicParam_ne_zero {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) :
    ((ϑ : ℂ) + (τ : ℂ) * I) ≠ 0 := fun h0 ↦ hϑ.ne' <| by simpa using congrArg Complex.re h0

private lemma bazilevicD_ne_of_re_pos {ϑ δ t : ℝ} (hϑ : 0 < ϑ) (hδ : 0 < δ) (ht : 0 ≤ t)
    (τ : ℝ) {p' q : ℂ → ℂ} {z : ℂ} (hp : δ ≤ (p' z).re) (hq : δ ≤ (q z).re) :
    bazilevicD p' q ϑ τ t z ≠ 0 := fun h0 ↦ by
  have hpos : 0 < (bazilevicD p' q ϑ τ t z).re := by
    simp only [bazilevicD, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      sub_zero, zero_mul, mul_one, add_zero]; nlinarith [mul_nonneg ht hϑ.le]
  rw [h0, zero_re] at hpos; exact lt_irrefl 0 hpos

private lemma bazilevicParam_one_add_slit {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    1 + ((ϑ : ℂ) + (τ : ℂ) * I) * (t : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
    simp [add_re, mul_re, ofReal_re, ofReal_im]; nlinarith [hϑ.le]

private lemma norm_bazilevicDir_le {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) (w : ℂ) :
    ‖(ϑ : ℂ) * w + (τ : ℂ) * I‖ ≤ ϑ * ‖w‖ + |τ| :=
  (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, Real.norm_of_nonneg hϑ.le])

private noncomputable def ballRetract (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else (‖z‖⁻¹ : ℂ) * z

private lemma ballRetract_mem_closedBall (z : ℂ) :
    ballRetract z ∈ Metric.closedBall (0 : ℂ) 1 := by
  dsimp only [ballRetract]; split_ifs with h
  · exact mem_closedBall_zero_iff.mpr h
  · have hpos : 0 < ‖z‖ := by linarith [not_le.mp h]
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

private lemma ballRetract_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ballRetract z = z :=
  ite_eq_left_iff.mpr fun h ↦ (h hz).elim

private lemma ballRetract_of_one_lt_norm {z : ℂ} (hz : 1 < ‖z‖) :
    ballRetract z = (‖z‖⁻¹ : ℂ) * z := ite_eq_right_iff.mpr fun h ↦ (hz.not_ge h).elim

private lemma norm_sub_inv_norm_mul_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : 1 < ‖w‖) :
    ‖z - (‖w‖⁻¹ : ℂ) * w‖ ≤ 2 * ‖z - w‖ := by
  have hw_pos := zero_lt_one.trans hw
  rw [show z - (‖w‖⁻¹ : ℂ) * w = (z - w) + (1 - ‖w‖⁻¹ : ℝ) • w by
    rw [Complex.real_smul]; push_cast; ring]
  have h1 : ‖(1 - ‖w‖⁻¹ : ℝ) • w‖ = ‖w‖ - 1 := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hw.le)),
      sub_mul, one_mul, inv_mul_cancel₀ hw_pos.ne']
  have h2 := norm_sub_norm_le w z; rw [norm_sub_rev] at h2
  linarith [norm_add_le (z - w) ((1 - ‖w‖⁻¹ : ℝ) • w)]

private lemma lipschitzWith_ballRetract : LipschitzWith 2 ballRetract := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_; rw [dist_eq_norm, dist_eq_norm]; norm_cast
  by_cases hz : ‖z‖ ≤ 1 <;> by_cases hw : ‖w‖ ≤ 1
  · rw [ballRetract_of_norm_le_one hz, ballRetract_of_norm_le_one hw]
    linarith [norm_nonneg (z - w)]
  · rw [ballRetract_of_norm_le_one hz, ballRetract_of_one_lt_norm (not_le.mp hw)]
    exact norm_sub_inv_norm_mul_le hz (not_le.mp hw)
  · rw [ballRetract_of_one_lt_norm (not_le.mp hz), ballRetract_of_norm_le_one hw, norm_sub_rev]
    exact (norm_sub_inv_norm_mul_le hw (not_le.mp hz)).trans_eq (by rw [norm_sub_rev])
  · have hz1 := not_le.mp hz; have hw1 := not_le.mp hw
    have hzp := zero_lt_one.trans hz1; have hwp := zero_lt_one.trans hw1
    rw [ballRetract_of_one_lt_norm hz1, ballRetract_of_one_lt_norm hw1,
      show (‖z‖⁻¹ : ℂ) * z - (‖w‖⁻¹ : ℂ) * w = (‖z‖⁻¹ : ℝ) • (z - w) +
        (‖z‖⁻¹ - ‖w‖⁻¹ : ℝ) • w by rw [Complex.real_smul, Complex.real_smul]; push_cast; ring]
    have h1 : ‖(‖z‖⁻¹ : ℝ) • (z - w)‖ ≤ ‖z - w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzp.le), mul_comm]
      exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hz1.le)
    have h2 : ‖(‖z‖⁻¹ - ‖w‖⁻¹ : ℝ) • w‖ ≤ ‖z - w‖ := by
      rw [norm_smul, Real.norm_eq_abs, inv_sub_inv hzp.ne' hwp.ne', abs_div,
        abs_of_pos (mul_pos hzp hwp), show |‖w‖ - ‖z‖| / (‖z‖ * ‖w‖) * ‖w‖ =
          |‖w‖ - ‖z‖| / ‖z‖ by field_simp [hzp.ne', hwp.ne'], div_le_iff₀ hzp]
      exact (abs_norm_sub_norm_le w z).trans
        ((norm_sub_rev w z).le.trans (le_mul_of_one_le_right (norm_nonneg _) hz1.le))
    linarith [norm_add_le ((‖z‖⁻¹ : ℝ) • (z - w)) ((‖z‖⁻¹ - ‖w‖⁻¹ : ℝ) • w)]

private lemma conj_mul_ballRetract (z : ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ starRingEnd ℂ z * ballRetract z = (r : ℂ) := by
  by_cases hz : ‖z‖ ≤ 1
  · exact ⟨‖z‖ ^ 2, sq_nonneg _, by rw [ballRetract_of_norm_le_one hz, conj_mul', ofReal_pow]⟩
  · have hz_pos : 0 < ‖z‖ := by linarith [not_le.mp hz]
    exact ⟨‖z‖, hz_pos.le, by rw [ballRetract_of_one_lt_norm (not_le.mp hz), ← mul_assoc,
      mul_comm _ (‖z‖⁻¹ : ℂ), mul_assoc, conj_mul']; field_simp [hz_pos.ne']⟩

private lemma hasDerivWithinAt_normSq_real {φ : ℝ → ℂ} {φ' : ℂ} {s : Set ℝ} {t : ℝ}
    (hφ : HasDerivWithinAt φ φ' s t) :
    HasDerivWithinAt (fun u : ℝ ↦ normSq (φ u)) (2 * (starRingEnd ℂ (φ t) * φ').re) s t :=
  ((((reCLM.hasFDerivAt.comp_hasDerivWithinAt t hφ).fun_mul
    (reCLM.hasFDerivAt.comp_hasDerivWithinAt t hφ)).fun_add
    ((imCLM.hasFDerivAt.comp_hasDerivWithinAt t hφ).fun_mul
      (imCLM.hasFDerivAt.comp_hasDerivWithinAt t hφ))).congr (fun _ _ ↦ by simp [normSq_apply])
      (by simp [normSq_apply])).congr_deriv (by simp [mul_re]; ring)

private lemma exists_bazilevicFlow_on_Icc {R₀ δ ϑ : ℝ} (hR₀ : 1 < R₀) (hδ : 0 < δ) (hϑ : 0 < ϑ)
    (τ : ℝ) {p' q : ℂ → ℂ} (hp : DifferentiableOn ℂ p' (Metric.ball 0 R₀))
    (hq : DifferentiableOn ℂ q (Metric.ball 0 R₀))
    (hre : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, δ ≤ (p' z).re ∧ δ ≤ (q z).re) :
    ∃ c : ℝ, 0 < c ∧
      (∀ {t₀ T : ℝ} (_ : 0 ≤ t₀) (_ : t₀ ≤ T) {z₀ : ℂ} (_ : z₀ ∈ Metric.ball (0 : ℂ) 1),
        ∃ φ : ℝ → ℂ, φ t₀ = z₀ ∧
          (∀ t ∈ Set.Icc t₀ T, ‖φ t‖ ≤ ‖z₀‖ ∧ φ t ∈ Metric.ball (0 : ℂ) 1 ∧
            (1 + t) ^ (2 * c) * normSq (φ t) ≤ (1 + t₀) ^ (2 * c) * normSq z₀) ∧
          (∀ t ∈ Set.Icc t₀ T,
            HasDerivWithinAt φ (-φ t / bazilevicD p' q ϑ τ t (φ t)) (Set.Icc t₀ T) t)) ∧
      (∀ {T : ℝ} (_ : 0 ≤ T) {φ₁ φ₂ : ℝ → ℂ},
        ContinuousOn φ₁ (Set.Icc 0 T) → ContinuousOn φ₂ (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, φ₁ t ∈ Metric.closedBall (0 : ℂ) 1) →
        (∀ t ∈ Set.Icc 0 T, φ₂ t ∈ Metric.closedBall (0 : ℂ) 1) →
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt φ₁ (-φ₁ t / bazilevicD p' q ϑ τ t (φ₁ t)) (Set.Icc 0 T) t) →
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt φ₂ (-φ₂ t / bazilevicD p' q ϑ τ t (φ₂ t)) (Set.Icc 0 T) t) →
        φ₁ T = φ₂ T → φ₁ 0 = φ₂ 0) := by
  have hsub := closedBall_subset_ball (x := (0 : ℂ)) hR₀
  have hc := isCompact_closedBall (0 : ℂ) 1
  have hne : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨z₁, _, hz₁⟩ := hc.exists_isMaxOn hne ((hp.mono hsub).continuousOn.norm)
  obtain ⟨z₂, _, hz₂⟩ :=
    hc.exists_isMaxOn hne (((hp.deriv isOpen_ball).mono hsub).continuousOn.norm)
  obtain ⟨z₃, _, hz₃⟩ := hc.exists_isMaxOn hne ((hq.mono hsub).continuousOn.norm)
  obtain ⟨z₄, _, hz₄⟩ :=
    hc.exists_isMaxOn hne (((hq.deriv isOpen_ball).mono hsub).continuousOn.norm)
  let M₁ := ‖p' z₁‖; let M₂ := ‖deriv p' z₂‖; let M₃ := ‖q z₃‖; let M₄ := ‖deriv q z₄‖
  let C₀ := max (1 : ℝ) (max M₁ (ϑ * M₃ + |τ|)); let c := δ * min 1 ϑ / C₀ ^ 2
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_pos : 0 < c := div_pos (mul_pos hδ (lt_min zero_lt_one hϑ)) (sq_pos_of_pos hC₀_pos)
  have hD_ne : ∀ {t : ℝ}, 0 ≤ t → ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      bazilevicD p' q ϑ τ t z ≠ 0 :=
    fun ht z hz ↦ bazilevicD_ne_of_re_pos hϑ hδ ht τ (hre z hz).1 (hre z hz).2
  have hD_re : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      δ ≤ (bazilevicD p' q ϑ τ t z).re ∧ c / (1 + t) ≤ ((bazilevicD p' q ϑ τ t z)⁻¹).re := by
    intro t ht z hz
    have hDre : δ * (1 + ϑ * t) ≤ (bazilevicD p' q ϑ τ t z).re := by
      have ⟨h1_re, h2_re⟩ := hre z hz
      rw [show (bazilevicD p' q ϑ τ t z).re = (p' z).re + t * (ϑ * (q z).re) by
        simp [bazilevicD, add_re, mul_re, ofReal_re, ofReal_im]]; nlinarith [mul_nonneg ht hϑ.le]
    have hD_norm : ‖bazilevicD p' q ϑ τ t z‖ ≤ C₀ * (1 + t) :=
      ((norm_add_le (p' z) _).trans_eq (by rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht])).trans ((add_le_add ((hz₁ hz).trans
          ((le_max_left _ _).trans (le_max_right _ _))) (mul_le_mul_of_nonneg_left
            ((norm_bazilevicDir_le hϑ τ (q z)).trans ((by gcongr; exact hz₃ hz :
              ϑ * ‖q z‖ + |τ| ≤ ϑ * M₃ + |τ|).trans
                ((le_max_right _ _).trans (le_max_right _ _)))) ht)).trans_eq (by ring))
    have h1t : 0 < 1 + t := by linarith
    refine ⟨(le_mul_of_one_le_right hδ.le (by nlinarith [mul_nonneg ht hϑ.le])).trans hDre, ?_⟩
    rw [Complex.inv_re, le_div_iff₀ (normSq_pos.mpr (hD_ne ht z hz))]
    calc c / (1 + t) * normSq (bazilevicD p' q ϑ τ t z)
        ≤ c / (1 + t) * (C₀ * (1 + t)) ^ 2 := mul_le_mul_of_nonneg_left (by
          rw [normSq_eq_norm_sq]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hD_norm)
          (by positivity)
      _ = δ * (min 1 ϑ * (1 + t)) := by dsimp only [c]; field_simp [hC₀_pos.ne', h1t.ne']
      _ ≤ (bazilevicD p' q ϑ τ t z).re := (mul_le_mul_of_nonneg_left
          (by nlinarith [min_le_left (1 : ℝ) ϑ, min_le_right 1 ϑ]) hδ.le).trans hDre
  let v : ℝ → ℂ → ℂ := fun t z ↦ -z / bazilevicD p' q ϑ τ t z
  have hv_lip : ∀ {T : ℝ}, 0 ≤ T → ∃ K : ℝ≥0, ∀ t ∈ Set.Icc 0 T,
      LipschitzOnWith K (v t) (Metric.closedBall (0 : ℂ) 1) := fun {T} hT ↦ by
    let Kreal := ((M₁ + T * (ϑ * M₃ + |τ|)) + (M₂ + T * (ϑ * M₄))) / δ ^ 2
    let dAt (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 R₀)) z
        (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :=
      hf.differentiableAt (isOpen_ball.mem_nhds (hsub hz))
    refine ⟨Kreal.toNNReal, fun t ht ↦
      (convex_closedBall (0 : ℂ) 1).lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℂ) (fun z hz ↦
        differentiableAt_id.neg.div ((dAt p' hp z hz).add
          ((((dAt q hq z hz).const_mul (ϑ : ℂ)).add_const _).const_mul (t : ℂ)))
          (hD_ne ht.1 z hz)) (fun z hz ↦ ?_)⟩
    have hvz : HasDerivAt (v t) ((-1 * bazilevicD p' q ϑ τ t z - (-z) * (deriv p' z + (t : ℂ) *
        ((ϑ : ℂ) * deriv q z))) / bazilevicD p' q ϑ τ t z ^ 2) z := (hasDerivAt_id' z).neg.div
      ((dAt p' hp z hz).hasDerivAt.fun_add
        ((((dAt q hq z hz).hasDerivAt.const_mul (ϑ : ℂ)).add_const _).const_mul (t : ℂ)))
      (hD_ne ht.1 z hz)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal Kreal (by positivity), hvz.deriv,
      norm_div, norm_pow]
    have h1 : ‖p' z‖ ≤ M₁ := hz₁ hz; have h2 : ‖deriv p' z‖ ≤ M₂ := hz₂ hz
    have h3 : ‖q z‖ ≤ M₃ := hz₃ hz; have h4 : ‖deriv q z‖ ≤ M₄ := hz₄ hz
    have hDz_norm : ‖bazilevicD p' q ϑ τ t z‖ ≤ M₁ + T * (ϑ * M₃ + |τ|) := ((norm_add_le
      (p' z) _).trans_eq (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1])).trans
      (add_le_add h1 (mul_le_mul ht.2 ((norm_bazilevicDir_le hϑ τ (q z)).trans (by gcongr))
        (norm_nonneg _) hT))
    have hDz'_norm : ‖deriv p' z + (t : ℂ) * ((ϑ : ℂ) * deriv q z)‖ ≤ M₂ + T * (ϑ * M₄) :=
      ((norm_add_le (deriv p' z) _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg hϑ.le])).trans
        (add_le_add h2 (mul_le_mul ht.2 (mul_le_mul_of_nonneg_left h4 hϑ.le)
          (mul_nonneg hϑ.le (norm_nonneg _)) hT))
    have hnum : ‖-1 * bazilevicD p' q ϑ τ t z - -z * (deriv p' z + (t : ℂ) *
        ((ϑ : ℂ) * deriv q z))‖ ≤ (M₁ + T * (ϑ * M₃ + |τ|)) + (M₂ + T * (ϑ * M₄)) :=
      ((norm_sub_le _ _).trans_eq (by rw [neg_mul, one_mul, norm_neg, norm_mul, norm_neg])).trans
        (add_le_add hDz_norm ((mul_le_mul (mem_closedBall_zero_iff.mp hz) hDz'_norm
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))
    have hden := (hD_re t ht.1 z hz).1.trans (Complex.re_le_norm _)
    exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos hδ) (by nlinarith)
  refine ⟨c, hc_pos, ?_, ?_⟩
  · intro t₀ T ht₀ ht₀T z₀ hz₀; obtain ⟨K, hK⟩ := hv_lip (ht₀.trans ht₀T)
    let vtilde : ℝ → ℂ → ℂ := fun t z ↦ v t (ballRetract z)
    let L : ℝ≥0 := (1 / δ).toNNReal; let a : ℝ≥0 := L * (T - t₀).toNNReal + 1
    have hPL : IsPicardLindelof vtilde ⟨t₀, ⟨le_rfl, ht₀T⟩⟩ z₀ a 0 L (K * 2) :=
      { lipschitzOnWith := fun t ht ↦ (hK t ⟨ht₀.trans ht.1, ht.2⟩).comp
          lipschitzWith_ballRetract.lipschitzOnWith fun z _ ↦ ballRetract_mem_closedBall z
        continuousOn := fun z _ ↦ continuousOn_const.div (continuousOn_const.add
          (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) fun t ht ↦
            hD_ne (ht₀.trans ht.1) _ (ballRetract_mem_closedBall z)
        norm_le := fun t ht z _ ↦ by
          have hw := ballRetract_mem_closedBall z; rw [Real.coe_toNNReal _ (by positivity)]
          dsimp only [vtilde, v]; rw [norm_div, norm_neg]
          exact div_le_div₀ zero_le_one (mem_closedBall_zero_iff.mp hw) hδ
            ((hD_re t (ht₀.trans ht.1) _ hw).1.trans (Complex.re_le_norm _))
        mul_max_le := by
          have hsub := sub_nonneg.mpr ht₀T
          change (L : ℝ) * max (T - t₀) (t₀ - t₀) ≤ (a : ℝ) - ((0 : ℝ≥0) : ℝ)
          simp [a, max_eq_left hsub, Real.coe_toNNReal _ hsub] }
    obtain ⟨φ, hφ0, hφd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    change φ t₀ = z₀ at hφ0
    have hφ_cont : ContinuousOn φ (Set.Icc t₀ T) := fun t ht ↦ (hφd t ht).continuousWithinAt
    have hnormSq_deriv : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt (fun u : ℝ ↦ normSq (φ u))
        (2 * (starRingEnd ℂ (φ t) * vtilde t (φ t)).re) (Set.Icc t₀ T) t :=
      fun t ht ↦ hasDerivWithinAt_normSq_real (hφd t ht)
    have hnormSq_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ T)
      (continuous_normSq.comp_continuousOn hφ_cont)
      (fun t ht ↦ (hnormSq_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
        have ht_nn := ht₀.trans (interior_subset ht).1
        have hinv_pos : 0 < (bazilevicD p' q ϑ τ t (ballRetract (φ t)))⁻¹.re :=
          lt_of_lt_of_le (by positivity) (hD_re t ht_nn _ (ballRetract_mem_closedBall (φ t))).2
        obtain ⟨r, hr_nn, hr_eq⟩ := conj_mul_ballRetract (φ t); dsimp only [vtilde, v]
        rw [div_eq_mul_inv, neg_mul, mul_neg, neg_re, ← mul_assoc, hr_eq, re_ofReal_mul]
        nlinarith [mul_nonneg hr_nn hinv_pos.le]
    have hnorm_le : ∀ t ∈ Set.Icc t₀ T, ‖φ t‖ ≤ ‖z₀‖ := fun t ht ↦ by
      have hns := hnormSq_anti ⟨le_rfl, ht₀T⟩ ht ht.1
      simp only [Function.comp_apply, hφ0, normSq_eq_norm_sq] at hns
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hns
    have hmem_ball : ∀ t ∈ Set.Icc t₀ T, φ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht ↦
      mem_ball_zero_iff.mpr ((hnorm_le t ht).trans_lt (mem_ball_zero_iff.mp hz₀))
    have hdecay : ∀ t ∈ Set.Icc t₀ T,
        (1 + t) ^ (2 * c) * normSq (φ t) ≤ (1 + t₀) ^ (2 * c) * normSq z₀ := by
      let ψ : ℝ → ℝ := fun u ↦ (1 + u) ^ (2 * c) * normSq (φ u)
      have hψ_cont : ContinuousOn ψ (Set.Icc t₀ T) :=
        ((continuousOn_const.add continuousOn_id).rpow_const fun t (ht : t ∈ Set.Icc t₀ T) ↦
          Or.inl (by change 1 + t ≠ 0; linarith [ht₀.trans ht.1])).mul
          (continuous_normSq.comp_continuousOn hφ_cont)
      have hψ_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ T) hψ_cont
        (fun t ht ↦ by
          have ht' := interior_subset ht
          have hrpow : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (2 * c))
              ((2 * c) * (1 + t) ^ (2 * c - 1)) t := (((hasDerivAt_id' t).const_add 1).rpow_const
              (p := 2 * c) (Or.inl (by linarith [ht₀.trans ht'.1]))).congr_deriv (by ring)
          exact (hrpow.hasDerivWithinAt.fun_mul (hnormSq_deriv t ht')).mono interior_subset)
        (fun t ht ↦ by
          have ht' := interior_subset ht; have h1t : 0 < 1 + t := by linarith [ht₀.trans ht'.1]
          have hφ_cb := ball_subset_closedBall (hmem_ball t ht')
          have hprod : (starRingEnd ℂ (φ t) * vtilde t (φ t)).re =
              -normSq (φ t) * (bazilevicD p' q ϑ τ t (φ t))⁻¹.re := by
            dsimp only [vtilde, v]
            rw [ballRetract_of_norm_le_one (mem_closedBall_zero_iff.mp hφ_cb), div_eq_mul_inv,
              neg_mul, mul_neg, neg_re, ← mul_assoc, conj_mul', ← Complex.ofReal_pow,
              re_ofReal_mul, ← normSq_eq_norm_sq]; ring
          rw [hprod, Real.rpow_sub h1t, Real.rpow_one]
          have hfac := mul_nonneg (mul_nonneg (Real.rpow_nonneg h1t.le (2 * c))
            (normSq_nonneg (φ t))) (sub_nonneg.mpr (hD_re t (ht₀.trans ht'.1) (φ t) hφ_cb).2)
          linarith [(show (2 * c) * ((1 + t) ^ (2 * c) / (1 + t)) * normSq (φ t) +
            (1 + t) ^ (2 * c) * (2 * (-normSq (φ t) * (bazilevicD p' q ϑ τ t (φ t))⁻¹.re)) =
            -2 * ((1 + t) ^ (2 * c) * normSq (φ t) * ((bazilevicD p' q ϑ τ t (φ t))⁻¹.re -
              c / (1 + t))) by field_simp [h1t.ne']; ring)])
      intro t ht; simpa only [ψ, hφ0] using hψ_anti ⟨le_rfl, ht₀T⟩ ht ht.1
    refine ⟨φ, hφ0, fun t ht ↦ ⟨hnorm_le t ht, hmem_ball t ht, hdecay t ht⟩, fun t ht ↦
      (hφd t ht).congr_deriv (by dsimp only [vtilde, v]; rw [ballRetract_of_norm_le_one
        (mem_closedBall_zero_iff.mp (ball_subset_closedBall (hmem_ball t ht)))])⟩
  · intro T hT φ₁ φ₂ hc₁ hc₂ hm₁ hm₂ hd₁ hd₂ hT_eq; obtain ⟨K, hK⟩ := hv_lip hT
    have hnhds {t : ℝ} (ht : t ∈ Set.Ioc 0 T) : Set.Icc 0 T ∈ 𝓝[Set.Iic t] t :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, ht.1, fun u hu ↦ ⟨hu.1.le, hu.2.trans ht.2⟩⟩
    exact (ODE_solution_unique_of_mem_Icc_left (s := fun _ ↦ Metric.closedBall (0 : ℂ) 1)
      (fun t ht ↦ hK t ⟨ht.1.le, ht.2⟩) hc₁
      (fun t ht ↦ (hd₁ t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin (hnhds ht))
      (fun t ht ↦ hm₁ t ⟨ht.1.le, ht.2⟩) hc₂
      (fun t ht ↦ (hd₂ t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin (hnhds ht))
      (fun t ht ↦ hm₂ t ⟨ht.1.le, ht.2⟩) hT_eq) ⟨le_rfl, hT⟩

private lemma hasDerivWithinAt_integral_of_continuousOn {a b t₀ : ℝ} (hab : a ≤ b)
    (ht₀ : t₀ ∈ Set.Icc a b) {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc a b)) :
    ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt (fun u : ℝ ↦ ∫ s in t₀..u, g s) (g t) (Set.Icc a b) t := fun t ht ↦ by
  let gt (s : ℝ) := g (Set.projIcc a b hab s : ℝ)
  have hgt_c : Continuous gt := hg.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun s ↦ (Set.projIcc a b hab s).property
  have hgt_eq : ∀ s ∈ Set.Icc a b, gt s = g s :=
    fun s hs ↦ by simp [gt, Set.projIcc_of_mem hab hs]
  exact ((intervalIntegral.integral_hasDerivAt_right (hgt_c.intervalIntegrable t₀ t)
      (hgt_c.stronglyMeasurableAtFilter volume (𝓝 t)) hgt_c.continuousAt).congr_deriv
      (hgt_eq t ht)).hasDerivWithinAt.congr_of_mem (fun u hu ↦ intervalIntegral.integral_congr
    fun s hs ↦ (hgt_eq s (Set.uIcc_subset_Icc ht₀ hu hs)).symm) ht

private lemma continuousOn_Icc_eq_zero_of_exp_eq_one {T : ℝ} {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Set.Icc 0 T)) (hg0 : g 0 = 0)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) T, Complex.exp (g s) = 1) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, g s = 0 := fun s hs ↦ by
  let c₂ : ℂ := 2 * (Real.pi : ℂ) * I; have hc₂ : c₂ ≠ 0 := by simp [c₂, Real.pi_ne_zero]
  let k : ℝ → ℝ := fun s ↦ |(g s / c₂).re|
  have hk_int (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) T) :
      ∃ n : ℤ, g u = (n : ℂ) * c₂ ∧ k u = |(n : ℝ)| := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexp u hu)
    exact ⟨n, hn, by dsimp only [k]; rw [hn, mul_div_cancel_right₀ _ hc₂]; simp⟩
  obtain ⟨n, hn_eq, hn_re⟩ := hk_int s hs
  suffices hn0 : n = 0 by rw [hn_eq, hn0, Int.cast_zero, zero_mul]
  by_contra hne
  have h1le : 1 ≤ k s := by rw [hn_re]; exact_mod_cast Int.one_le_abs hne
  obtain ⟨u, hu, hku⟩ := intermediate_value_Icc hs.1
    (((Complex.continuous_re.comp_continuousOn (hg_cont.div_const c₂)).abs).mono
      (Set.Icc_subset_Icc_right hs.2))
    (show (1 / 2 : ℝ) ∈ Set.Icc (k 0) (k s) from ⟨by simp [k, hg0], by linarith⟩)
  change k u = 1 / 2 at hku; obtain ⟨m, -, hm⟩ := hk_int u ⟨hu.1, hu.2.trans hs.2⟩
  have h2mz : (2 * |m| : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * |(m : ℝ)| = 1)
  omega

private lemma norm_lt_of_rpow_mul_normSq_le {t₀ T c ρ : ℝ} {z₀ w : ℂ}
    (ht₀ : 0 ≤ t₀) (hT : 0 ≤ T) (hρ : 0 < ρ) (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1)
    (hdec : (1 + T) ^ (2 * c) * normSq w ≤ (1 + t₀) ^ (2 * c) * normSq z₀)
    (hbd : (1 + T) ^ (-(2 * c)) < ρ ^ 2 / (1 + t₀) ^ (2 * c)) : ‖w‖ < ρ := by
  have h1T : 0 < 1 + T := by linarith
  have h1t₀ : 0 < 1 + t₀ := by linarith
  have hz₀_ns : normSq z₀ ≤ 1 := by
    rw [normSq_eq_norm_sq]; have := mem_ball_zero_iff.mp hz₀; nlinarith [norm_nonneg z₀]
  have hns_le : normSq w ≤ (1 + t₀) ^ (2 * c) * (1 + T) ^ (-(2 * c)) := by
    rw [Real.rpow_neg h1T.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1T _),
      mul_comm]
    exact hdec.trans ((mul_le_mul_of_nonneg_left hz₀_ns (Real.rpow_nonneg h1t₀.le _)).trans_eq
      (mul_one _))
  rw [← sq_lt_sq₀ (norm_nonneg _) hρ.le, ← normSq_eq_norm_sq]
  exact hns_le.trans_lt ((mul_lt_mul_of_pos_left hbd (Real.rpow_pos_of_pos h1t₀ _)).trans_eq
    (mul_div_cancel₀ _ (Real.rpow_pos_of_pos h1t₀ _).ne'))

/-! ### 2. Bazilevič's univalence theorem ($\mathcal{B} \subseteq \mathcal{S}$) -/

private lemma bazilevicH_div_deriv {R₀ : ℝ} (hR₀ : 1 < R₀) (a : ℂ) {Q G : ℂ → ℂ}
    (hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R₀))
    (hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R₀)) (t : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun v ↦ bazilevicH Q G a t v / (1 + a * (t : ℂ))) z =
      (deriv Q z + a * (t : ℂ) * deriv G z) / (1 + a * (t : ℂ)) :=
  let hm := isOpen_ball.mem_nhds (ball_subset_ball (x := (0 : ℂ)) hR₀.le hz)
  (((hQ_diff.differentiableAt hm).hasDerivAt.fun_add
    ((hG_diff.differentiableAt hm).hasDerivAt.const_mul (a * (t : ℂ)))).div_const _).deriv

private lemma bazilevicM_eq_int {R₀ ϑ : ℝ} (hR₀ : 1 < R₀) (hϑ : 0 < ϑ) (τ : ℝ) {Q G : ℂ → ℂ}
    (hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R₀))
    (hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R₀)) {t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bazilevicM Q G ((ϑ : ℂ) + (τ : ℂ) * I) z t = ∫ u in (0 : ℝ)..1,
      z * (deriv Q ((u : ℂ) * z) + ((ϑ : ℂ) + (τ : ℂ) * I) * (t : ℂ) * deriv G ((u : ℂ) * z)) /
        bazilevicH Q G ((ϑ : ℂ) + (τ : ℂ) * I) t ((u : ℂ) * z) := by
  dsimp only [bazilevicM]; rw [holomorphicLogBall_apply]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have huz_b : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans_lt (mem_ball_zero_iff.mp hz)
  have h1ne := Complex.slitPlane_ne_zero (bazilevicParam_one_add_slit hϑ τ ht)
  rw [bazilevicH_div_deriv hR₀ _ hQ_diff hG_diff t huz_b, mul_div_assoc,
    div_div_div_cancel_right₀ h1ne, mul_div_assoc]

private lemma bazilevic_step4 {R₀ δ ϑ c : ℝ} (hR₀ : 1 < R₀) (hδ : 0 < δ) (hϑ : 0 < ϑ)
    (hc : 0 < c) (τ : ℝ) {a : ℂ} (ha : a = (ϑ : ℂ) + (τ : ℂ) * I) {Q G p' q : ℂ → ℂ}
    (hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R₀))
    (hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R₀))
    (hp'_diff : DifferentiableOn ℂ p' (Metric.ball 0 R₀))
    (hq_diff : DifferentiableOn ℂ q (Metric.ball 0 R₀)) (hQ0 : Q 0 = 1) (hG0 : G 0 = 1)
    (hre : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, δ ≤ (p' z).re ∧ δ ≤ (q z).re)
    (hQ_ode : ∀ z ∈ Metric.ball (0 : ℂ) R₀, z * deriv Q z + a * Q z = a * p' z * G z)
    (hG_ode : ∀ z ∈ Metric.ball (0 : ℂ) R₀,
      z * deriv G z + a * G z = G z * ((ϑ : ℂ) * q z + (τ : ℂ) * I))
    (hflow : ∀ {t₀ T : ℝ} (_ : 0 ≤ t₀) (_ : t₀ ≤ T) {z₀ : ℂ} (_ : z₀ ∈ Metric.ball (0 : ℂ) 1),
      ∃ φ : ℝ → ℂ, φ t₀ = z₀ ∧
        (∀ t ∈ Set.Icc t₀ T, ‖φ t‖ ≤ ‖z₀‖ ∧ φ t ∈ Metric.ball (0 : ℂ) 1 ∧
          (1 + t) ^ (2 * c) * normSq (φ t) ≤ (1 + t₀) ^ (2 * c) * normSq z₀) ∧
        (∀ t ∈ Set.Icc t₀ T,
          HasDerivWithinAt φ (-φ t / bazilevicD p' q ϑ τ t (φ t)) (Set.Icc t₀ T) t)) :
    (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ z ∈ Metric.ball (0 : ℂ) 1, bazilevicH Q G a t₀ z ≠ 0) ∧
    (∀ {T : ℝ}, 0 ≤ T → ∀ {φ : ℝ → ℂ}, (∀ s ∈ Set.Icc 0 T, φ s ∈ Metric.ball (0 : ℂ) 1) →
      (∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt φ (-φ s / bazilevicD p' q ϑ τ s (φ s)) (Set.Icc 0 T) s) →
      Complex.exp (a⁻¹ * Complex.log (1 + a * (T : ℂ))) *
          (φ T * Complex.exp (a⁻¹ * bazilevicM Q G a (φ T) T)) =
        φ 0 * Complex.exp (a⁻¹ * bazilevicM Q G a (φ 0) 0)) := by
  have ha0 : a ≠ 0 := ha.symm ▸ bazilevicParam_ne_zero hϑ τ
  have hsub_cb := closedBall_subset_ball (x := (0 : ℂ)) hR₀
  have hsub_b := ball_subset_ball (x := (0 : ℂ)) hR₀.le
  have hD_ne_on : ∀ {t : ℝ}, 0 ≤ t → ∀ z ∈ Metric.ball (0 : ℂ) 1, bazilevicD p' q ϑ τ t z ≠ 0 :=
    fun ht _ hz ↦ bazilevicD_ne_of_re_pos hϑ hδ ht τ (hre _ (ball_subset_closedBall hz)).1
      (hre _ (ball_subset_closedBall hz)).2
  have hD_contOn {t₀ T : ℝ} {φ : ℝ → ℂ} (ht₀ : 0 ≤ t₀)
      (hφ_b : ∀ s ∈ Set.Icc t₀ T, φ s ∈ Metric.ball (0 : ℂ) 1)
      (hφ_c : ContinuousOn φ (Set.Icc t₀ T)) :
      ContinuousOn (fun s : ℝ ↦ a / bazilevicD p' q ϑ τ s (φ s)) (Set.Icc t₀ T) :=
    continuousOn_const.div (((hp'_diff.mono hsub_cb).continuousOn.comp hφ_c
      fun s hs ↦ ball_subset_closedBall (hφ_b s hs)).add
      (Complex.continuous_ofReal.continuousOn.mul ((((hq_diff.mono hsub_cb).continuousOn.comp hφ_c
        fun s hs ↦ ball_subset_closedBall (hφ_b s hs)).const_mul (ϑ : ℂ)).add
        continuousOn_const))) fun s hs ↦ hD_ne_on (ht₀.trans hs.1) (φ s) (hφ_b s hs)
  have hH_flow : ∀ {t₀ T : ℝ} {φ : ℝ → ℂ}, 0 ≤ t₀ → t₀ ≤ T →
      (∀ t ∈ Set.Icc t₀ T, φ t ∈ Metric.ball (0 : ℂ) 1) →
      (∀ t ∈ Set.Icc t₀ T,
        HasDerivWithinAt φ (-φ t / bazilevicD p' q ϑ τ t (φ t)) (Set.Icc t₀ T) t) →
      ∀ u ∈ Set.Icc t₀ T, bazilevicH Q G a u (φ u) = bazilevicH Q G a t₀ (φ t₀) *
        Complex.exp (∫ s in t₀..u, a / bazilevicD p' q ϑ τ s (φ s)) :=
    fun {t₀ T φ} ht₀ ht₀T hφ_b hφ_d u hu ↦ by
      have hInt_d := hasDerivWithinAt_integral_of_continuousOn ht₀T ⟨le_rfl, ht₀T⟩
        (hD_contOn ht₀ hφ_b fun s hs ↦ (hφ_d s hs).continuousWithinAt)
      have hH_d : ∀ t ∈ Set.Icc t₀ T, HasDerivWithinAt (fun s : ℝ ↦ bazilevicH Q G a s (φ s))
          ((a / bazilevicD p' q ϑ τ t (φ t)) * bazilevicH Q G a t (φ t)) (Set.Icc t₀ T) t :=
        fun t ht ↦ by
          have hφ_R := hsub_b (hφ_b t ht)
          let dφ (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (Metric.ball 0 R₀)) :=
            (hF.differentiableAt (isOpen_ball.mem_nhds hφ_R)).hasDerivAt.comp_hasDerivWithinAt t
              (hφ_d t ht)
          refine ((dφ Q hQ_diff).add (((hasDerivWithinAt_id t _).ofReal_comp.const_mul a).mul
            (dφ G hG_diff))).congr_deriv ?_
          dsimp only [bazilevicH, bazilevicD] at *; simp only [Function.comp_apply, ofReal_one,
            mul_one, id_eq]; field_simp [hD_ne_on (ht₀.trans ht.1) (φ t) (hφ_b t ht)]
          linear_combination -hQ_ode (φ t) hφ_R - a * (t : ℂ) * hG_ode (φ t) hφ_R
      let Y : ℝ → ℂ := fun s ↦ bazilevicH Q G a s (φ s) *
        Complex.exp (-∫ v in t₀..s, a / bazilevicD p' q ϑ τ v (φ v))
      simpa [Y, mul_assoc, ← Complex.exp_add] using congrArg
        (· * Complex.exp (∫ v in t₀..u, a / bazilevicD p' q ϑ τ v (φ v)))
        ((convex_Icc t₀ T).isPreconnected.eq_of_hasDerivWithinAt_zero
          (fun t ht ↦ ((hH_d t ht).mul (hInt_d t ht).neg.cexp).congr_deriv (by ring))
          hu ⟨le_rfl, ht₀T⟩)
  obtain ⟨zQ, _, hzQ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ ((hQ_diff.mono hsub_cb).continuousOn.norm)
  have hG_cont0 : ContinuousAt G 0 := (hG_diff.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (zero_lt_one.trans hR₀)))).continuousAt
  have hT_tend : Tendsto (fun T : ℝ ↦ (1 + T) ^ (-(2 * c))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hH_ne : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ z ∈ Metric.ball (0 : ℂ) 1, bazilevicH Q G a t₀ z ≠ 0 := by
    intro t₀ ht₀ z₀ hz₀ hH0
    obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ :=
      Metric.tendsto_nhds_nhds.mp hG_cont0.tendsto (1 / 2 : ℝ) (by norm_num)
    obtain ⟨T, hT_ge, hT_decay, hT_Q⟩ := ((eventually_ge_atTop (max t₀ 1)).and
      ((hT_tend.eventually (gt_mem_nhds (div_pos (sq_pos_of_pos hρ₀_pos)
        (Real.rpow_pos_of_pos (by linarith : 0 < 1 + t₀) (2 * c))))).and
        (eventually_gt_atTop (4 * ‖Q zQ‖ / ‖a‖)))).exists
    have ht₀T : t₀ ≤ T := (le_max_left t₀ 1).trans hT_ge
    have hT_pos : 0 < T := by linarith [(le_max_right t₀ 1).trans hT_ge]
    obtain ⟨φ, hφ0, hφ_prop, hφ_d⟩ := hflow ht₀ ht₀T hz₀
    have hHT := hH_flow ht₀ ht₀T (fun s hs ↦ (hφ_prop s hs).2.1) hφ_d T ⟨ht₀T, le_rfl⟩
    rw [hφ0, hH0, zero_mul] at hHT
    have hG_low : 1 / 2 < ‖G (φ T)‖ := by
      have hφT_norm := norm_lt_of_rpow_mul_normSq_le ht₀ hT_pos.le hρ₀_pos hz₀
        (hφ_prop T ⟨ht₀T, le_rfl⟩).2.2 hT_decay
      have h1 : ‖G (φ T) - 1‖ < 1 / 2 := by
        simpa [dist_eq_norm, hG0] using hρ₀ (by simpa [dist_eq_norm] using hφT_norm)
      have := norm_sub_norm_le (1 : ℂ) (G (φ T)); rw [norm_one, norm_sub_rev] at this; linarith
    have ha_pos := norm_pos_iff.mpr ha0
    have hQ_le : ‖Q (φ T)‖ ≤ ‖Q zQ‖ := hzQ (ball_subset_closedBall (hφ_prop T ⟨ht₀T, le_rfl⟩).2.1)
    have h1 := mul_lt_mul_of_pos_left hT_Q ha_pos; rw [mul_div_cancel₀ _ ha_pos.ne'] at h1
    have h3 : (1 / 2) * (‖a‖ * T) < ‖Q (φ T)‖ := by
      dsimp only [bazilevicH] at hHT
      rw [← norm_neg (Q (φ T)), show -Q (φ T) = a * (T : ℂ) * G (φ T) by linear_combination -hHT,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le]
      nlinarith [mul_pos ha_pos hT_pos]
    linarith [norm_nonneg (Q zQ)]
  refine ⟨hH_ne, fun {T} hT {φ} hφ_b hφ_d ↦ ?_⟩
  have hM_exp : ∀ {t : ℝ}, 0 ≤ t → ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      Complex.exp (Complex.log (1 + a * (t : ℂ)) + bazilevicM Q G a z t) =
        bazilevicH Q G a t z := fun {t} ht {z} hz ↦ by
    have h1ne := Complex.slitPlane_ne_zero (ha.symm ▸ bazilevicParam_one_add_slit hϑ τ ht)
    have hHt_diff : DifferentiableOn ℂ (fun u ↦ bazilevicH Q G a t u / (1 + a * (t : ℂ)))
        (Metric.ball 0 1) :=
      ((hQ_diff.mono hsub_b).add ((hG_diff.mono hsub_b).const_mul _)).div_const _
    dsimp only [bazilevicM]
    rw [Complex.exp_add, Complex.exp_log h1ne, exp_holomorphicLogBall hHt_diff
      (by dsimp only [bazilevicH]; rw [hQ0, hG0, mul_one]; exact div_self h1ne)
      (fun u hu ↦ div_ne_zero (hH_ne t ht u hu) h1ne) hz, mul_div_cancel₀ _ h1ne]
  have hφ_c : ContinuousOn φ (Set.Icc 0 T) := fun s hs ↦ (hφ_d s hs).continuousWithinAt
  let v : ℝ → ℂ := fun s ↦ Complex.log (1 + a * (s : ℂ)) + bazilevicM Q G a (φ s) s
  have hv_cont : ContinuousOn v (Set.Icc 0 T) := by
    let st (s : ℝ) := (Set.projIcc 0 T hT s : ℝ)
    let ut (u : ℝ) := (Set.projIcc 0 1 zero_le_one u : ℝ)
    let arg (p : ℝ × ℝ) : ℂ := (ut p.2 : ℂ) * (φ ∘ st) p.1
    have hst_c : Continuous st := continuous_subtypeVal.comp continuous_projIcc
    have hφt_c := hφ_c.comp_continuous hst_c fun s ↦ (Set.projIcc 0 T hT s).property
    have harg_b (p : ℝ × ℝ) : arg p ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr <| by
      have huI := (Set.projIcc 0 1 zero_le_one p.2).property
      rw [show arg p = (ut p.2 : ℂ) * (φ ∘ st) p.1 from rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg huI.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) huI.2).trans_lt
        (mem_ball_zero_iff.mp (hφ_b _ (Set.projIcc 0 T hT p.1).property))
    have hcmp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R₀)) :
        Continuous (fun p ↦ f (arg p)) :=
      (hf.mono hsub_b).continuousOn.comp_continuous ((Complex.continuous_ofReal.comp
        ((continuous_subtypeVal.comp continuous_projIcc).comp continuous_snd)).mul
        (hφt_c.comp continuous_fst)) harg_b
    have hst_c' : Continuous (fun p : ℝ × ℝ ↦ a * (st p.1 : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (hst_c.comp continuous_fst))
    let F : ℝ × ℝ → ℂ := fun p ↦ (φ ∘ st) p.1 * (deriv Q (arg p) +
      a * (st p.1 : ℂ) * deriv G (arg p)) / bazilevicH Q G a (st p.1) (arg p)
    have hF_c : Continuous F := ((hφt_c.comp continuous_fst).mul ((hcmp
      (hQ_diff.deriv isOpen_ball)).add (hst_c'.mul (hcmp (hG_diff.deriv isOpen_ball))))).div
      ((hcmp hQ_diff).add (hst_c'.mul (hcmp hG_diff)))
      fun p ↦ hH_ne _ (Set.projIcc 0 T hT p.1).property.1 _ (harg_b p)
    refine ContinuousOn.add (fun s hs ↦ (ContinuousAt.comp (g := Complex.log)
      (f := fun u : ℝ ↦ 1 + a * (u : ℂ))
      (continuousAt_clog (ha.symm ▸ bazilevicParam_one_add_slit hϑ τ hs.1))
      (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      ).continuousWithinAt) ?_
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := Function.curry F) hF_c 0 1).continuousOn.congr fun s hs ↦ ?_
    have hm := bazilevicM_eq_int hR₀ hϑ τ hQ_diff hG_diff hs.1 (hφ_b s hs); rw [← ha] at hm
    rw [hm]; exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hu
      simp [F, arg, st, ut, Set.projIcc_of_mem hT hs, Set.projIcc_of_mem zero_le_one hu]
  let vInt : ℝ → ℂ := fun s ↦ v 0 + ∫ u in (0 : ℝ)..s, a / bazilevicD p' q ϑ τ u (φ u)
  have hvInt_d : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt vInt (a / bazilevicD p' q ϑ τ s (φ s)) (Set.Icc 0 T) s := fun s hs ↦
    ((hasDerivWithinAt_integral_of_continuousOn hT ⟨le_rfl, hT⟩
      (hD_contOn le_rfl hφ_b hφ_c)) s hs).const_add (v 0)
  have hv_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, v s = vInt s := fun s hs ↦ sub_eq_zero.mp
    (continuousOn_Icc_eq_zero_of_exp_eq_one
      (hv_cont.sub fun t ht ↦ (hvInt_d t ht).continuousWithinAt) (by simp [vInt]) (fun u hu ↦ by
        rw [Pi.sub_apply, Complex.exp_sub, hM_exp hu.1 (hφ_b u hu),
          hH_flow le_rfl hT hφ_b hφ_d u hu]; dsimp only [vInt]
        rw [Complex.exp_add, hM_exp le_rfl (hφ_b 0 ⟨le_rfl, hT⟩), div_self (mul_ne_zero
          (hH_ne 0 le_rfl _ (hφ_b 0 ⟨le_rfl, hT⟩)) (Complex.exp_ne_zero _))]) s hs)
  let W : ℝ → ℂ := fun s ↦ φ s * Complex.exp (a⁻¹ * v s)
  have hWT0 : W T = W 0 := (convex_Icc 0 T).isPreconnected.eq_of_hasDerivWithinAt_zero
    (fun s hs ↦ ((hφ_d s hs).mul ((((hvInt_d s hs).congr_of_mem hv_eq hs).const_mul a⁻¹).cexp)
      ).congr_deriv (by rw [← mul_div_assoc, inv_mul_cancel₀ ha0, one_div]; ring))
    ⟨hT, le_rfl⟩ ⟨le_rfl, hT⟩
  have hWT : Complex.exp (a⁻¹ * Complex.log (1 + a * (T : ℂ))) *
      (φ T * Complex.exp (a⁻¹ * bazilevicM Q G a (φ T) T)) = W T := by
    dsimp only [W, v]; rw [mul_add, Complex.exp_add]; ring
  simpa [W, v] using hWT.trans hWT0

private lemma bazilevic_unif_re_pos {R₀ ϑ c : ℝ} (hR₀ : 1 < R₀) (hϑ : 0 < ϑ) (hc : 0 < c)
    (τ : ℝ) {a : ℂ} (ha : a = (ϑ : ℂ) + (τ : ℂ) * I) {Q G : ℂ → ℂ}
    (hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R₀))
    (hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R₀)) (hG0 : G 0 = 1)
    (hH_ne : ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ z ∈ Metric.ball (0 : ℂ) 1, bazilevicH Q G a t₀ z ≠ 0) :
    ∃ (T ρ₂ : ℝ), 1 ≤ T ∧ 0 < ρ₂ ∧ ρ₂ ≤ 1 / 2 ∧ (1 + T) ^ (-(2 * c)) < ρ₂ ^ 2 ∧
      ∀ u ∈ Metric.ball (0 : ℂ) ρ₂,
        0 < (deriv (fun v ↦ v * Complex.exp (a⁻¹ * bazilevicM Q G a v T)) u).re := by
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (ha.symm ▸ bazilevicParam_ne_zero hϑ τ)
  have hsub_cb := closedBall_subset_ball (x := (0 : ℂ)) hR₀
  have hsub_b := ball_subset_ball (x := (0 : ℂ)) hR₀.le
  have hne_cb : (Metric.closedBall (0 : ℂ) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hcomp := isCompact_closedBall (0 : ℂ) 1
  obtain ⟨zQ, _, hzQ⟩ := hcomp.exists_isMaxOn hne_cb ((hQ_diff.mono hsub_cb).continuousOn.norm)
  obtain ⟨zQ', _, hzQ'⟩ :=
    hcomp.exists_isMaxOn hne_cb (((hQ_diff.deriv isOpen_ball).mono hsub_cb).continuousOn.norm)
  obtain ⟨zG', _, hzG'⟩ :=
    hcomp.exists_isMaxOn hne_cb (((hG_diff.deriv isOpen_ball).mono hsub_cb).continuousOn.norm)
  let C_Q := ‖Q zQ‖; let C_Q' := ‖deriv Q zQ'‖; let C_G' := ‖deriv G zG'‖
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := Metric.tendsto_nhds_nhds.mp ((hG_diff.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (zero_lt_one.trans hR₀)))).continuousAt).tendsto
    (1 / 4 : ℝ) (by norm_num)
  let ρ₁ := min (ρ₀ / 2) (1 / 2); have hρ₁_half : ρ₁ ≤ 1 / 2 := min_le_right _ _
  let K := 2 * (C_Q' / ‖a‖ + C_G'); let ρ₂ := min ρ₁ (1 / (8 * (‖a⁻¹‖ * K + 1)))
  have hρ₂_pos : 0 < ρ₂ := lt_min (lt_min (half_pos hρ₀_pos) (by norm_num)) (by positivity)
  have hρ₂_le₁ : ρ₂ ≤ ρ₁ := min_le_left _ _
  have hρ₂_K : ‖a⁻¹‖ * ρ₂ * K ≤ 1 / 8 := by
    rw [show ‖a⁻¹‖ * ρ₂ * K = ρ₂ * (‖a⁻¹‖ * K) by ring]
    exact (mul_le_mul (min_le_right _ _) (by linarith : ‖a⁻¹‖ * K ≤ ‖a⁻¹‖ * K + 1) (by positivity)
      (by positivity)).trans_eq (by
        rw [one_div, mul_comm 8 _, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by positivity)]; simp)
  have hT_tend : Tendsto (fun T : ℝ ↦ (1 + T) ^ (-(2 * c))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  obtain ⟨T, hT_ge, hT_decay, hT_Q⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((hT_tend.eventually (gt_mem_nhds (sq_pos_of_pos hρ₂_pos))).and
      (eventually_ge_atTop (4 * C_Q / ‖a‖)))).exists
  have hT_pos : 0 < T := by linarith
  have h1ne := Complex.slitPlane_ne_zero (ha.symm ▸ bazilevicParam_one_add_slit hϑ τ hT_pos.le)
  have hquo_le : ∀ v ∈ Metric.closedBall (0 : ℂ) ρ₁,
      ‖(deriv Q v + a * (T : ℂ) * deriv G v) / bazilevicH Q G a T v‖ ≤ K := fun v hv ↦ by
    have hv_norm := mem_closedBall_zero_iff.mp hv
    have hv_cb1 : v ∈ Metric.closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.mpr (hv_norm.trans (hρ₁_half.trans (by norm_num)))
    have hGv_low : 3 / 4 < ‖G v‖ := by
      have hv_ρ₀ := hv_norm.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ₀_pos))
      have h1 : ‖G v - 1‖ < 1 / 4 := by
        simpa [dist_eq_norm, hG0] using hρ₀ (by simpa [dist_eq_norm] using hv_ρ₀)
      have := norm_sub_norm_le (1 : ℂ) (G v); rw [norm_one, norm_sub_rev] at this; linarith
    have hQv_le : ‖Q v‖ ≤ C_Q := hzQ hv_cb1
    have hQ'v_le : ‖deriv Q v‖ ≤ C_Q' := hzQ' hv_cb1
    have hG'v_le : ‖deriv G v‖ ≤ C_G' := hzG' hv_cb1
    have hCQ_le : C_Q ≤ (1 / 4) * (‖a‖ * T) := by
      have := mul_le_mul_of_nonneg_left hT_Q ha_pos.le
      rw [mul_div_cancel₀ _ ha_pos.ne'] at this; linarith
    have hH_low : (1 / 2) * (‖a‖ * T) ≤ ‖bazilevicH Q G a T v‖ := by
      have htri : ‖a * (T : ℂ) * G v‖ ≤ ‖bazilevicH Q G a T v‖ + ‖Q v‖ := by
        simpa [bazilevicH, norm_neg] using norm_add_le (bazilevicH Q G a T v) (-Q v)
      have hmain : (3 / 4) * (‖a‖ * T) ≤ ‖a * (T : ℂ) * G v‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le,
          mul_comm (‖a‖ * T)]
        exact mul_le_mul_of_nonneg_right hGv_low.le (mul_nonneg ha_pos.le hT_pos.le)
      linarith
    have hnum_le : ‖deriv Q v + a * (T : ℂ) * deriv G v‖ ≤ C_Q' + ‖a‖ * T * C_G' :=
      (norm_add_le _ _).trans
        (by rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT_pos.le]; gcongr)
    have hdiv : (C_Q' + ‖a‖ * T * C_G') / ((1 / 2) * (‖a‖ * T)) ≤ K := by
      rw [show (C_Q' + ‖a‖ * T * C_G') / ((1 / 2) * (‖a‖ * T)) = 2 * (C_Q' / (‖a‖ * T) + C_G') by
        field_simp [ha_pos.ne', hT_pos.ne']]
      linarith [div_le_div_of_nonneg_left (norm_nonneg (deriv Q zQ')) ha_pos
        (le_mul_of_one_le_right ha_pos.le hT_ge)]
    rw [norm_div]; exact (div_le_div₀ (by positivity) hnum_le (by positivity) hH_low).trans hdiv
  refine ⟨T, ρ₂, hT_ge, hρ₂_pos, hρ₂_le₁.trans hρ₁_half, hT_decay, fun u hu ↦ ?_⟩
  have hu_norm := mem_ball_zero_iff.mp hu
  have hu_b1 : u ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (hu_norm.trans ((hρ₂_le₁.trans hρ₁_half).trans_lt (by norm_num)))
  have hM_norm : ‖bazilevicM Q G a u T‖ ≤ ρ₂ * K := by
    have hm := bazilevicM_eq_int hR₀ hϑ τ hQ_diff hG_diff hT_pos.le hu_b1
    rw [← ha] at hm; rw [hm]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ρ₂ * K) fun t ht ↦ ?_).trans
      (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht; rw [mul_div_assoc, norm_mul]
    exact mul_le_mul hu_norm.le (hquo_le _ (mem_closedBall_zero_iff.mpr <| by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg u) ht.2).trans (hu_norm.le.trans hρ₂_le₁)))
      (norm_nonneg _) hρ₂_pos.le
  have hMu_d : HasDerivAt (fun v ↦ bazilevicM Q G a v T)
      ((deriv Q u + a * (T : ℂ) * deriv G u) / bazilevicH Q G a T u) u := by
    have h1 : HasDerivAt (fun v ↦ bazilevicM Q G a v T)
        (deriv (fun v ↦ bazilevicH Q G a T v / (1 + a * (T : ℂ))) u /
          (bazilevicH Q G a T u / (1 + a * (T : ℂ)))) u := hasDerivAt_holomorphicLogBall
      (((hQ_diff.mono hsub_b).add ((hG_diff.mono hsub_b).const_mul _)).div_const _)
      (fun v hv ↦ div_ne_zero (hH_ne T hT_pos.le v hv) h1ne) hu_b1
    rwa [bazilevicH_div_deriv hR₀ a hQ_diff hG_diff T hu_b1, div_div_div_cancel_right₀ h1ne] at h1
  have hΨ_d : HasDerivAt (fun v ↦ v * Complex.exp (a⁻¹ * bazilevicM Q G a v T))
      (Complex.exp (a⁻¹ * bazilevicM Q G a u T) * (1 + a⁻¹ * u * ((deriv Q u + a * (T : ℂ) *
        deriv G u) / bazilevicH Q G a T u))) u :=
    ((hasDerivAt_id' u).mul (hMu_d.const_mul a⁻¹).cexp).congr_deriv (by ring)
  rw [hΨ_d.deriv]; refine re_pos_of_norm_sub_one_lt_one ?_
  let z := a⁻¹ * bazilevicM Q G a u T
  let w := a⁻¹ * u * ((deriv Q u + a * (T : ℂ) * deriv G u) / bazilevicH Q G a T u)
  have hz : ‖z‖ ≤ 1 / 8 := (norm_mul _ _).trans_le <|
    (mul_le_mul_of_nonneg_left hM_norm (norm_nonneg _)).trans (by rw [← mul_assoc]; exact hρ₂_K)
  have hexp_sub : ‖Complex.exp z - 1‖ ≤ 1 / 4 :=
    (Complex.norm_exp_sub_one_le (hz.trans (by norm_num))).trans (by linarith)
  have hexp_le : ‖Complex.exp z‖ ≤ 5 / 4 := by
    have := norm_add_le (Complex.exp z - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  have hw : ‖w‖ ≤ 1 / 8 := (norm_mul _ _).trans_le <| (mul_le_mul
    ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left hu_norm.le (norm_nonneg _)))
    (hquo_le u (mem_closedBall_zero_iff.mpr (hu_norm.le.trans hρ₂_le₁)))
    (norm_nonneg _) (by positivity)).trans hρ₂_K
  rw [show Complex.exp z * (1 + w) - 1 = (Complex.exp z - 1) + Complex.exp z * w by ring]
  exact ((norm_add_le _ _).trans (add_le_add hexp_sub ((norm_mul _ _).trans_le
    (mul_le_mul hexp_le hw (norm_nonneg _) (by norm_num))))).trans_lt (by norm_num)

/-- **Bazilevič's univalence theorem (parameterized form).** Every function in
`Complex.IsBazilevicWith ϑ τ g p` is univalent on `Metric.ball 0 1` (`Complex.IsSchlicht`). -/
theorem IsBazilevicWith.isSchlicht {ϑ τ : ℝ} {g p f : ℂ → ℂ}
    (hf : IsBazilevicWith ϑ τ g p f) : IsSchlicht f := by
  rw [isSchlicht_iff_isNormalizedAnalytic_and_injOn]
  refine ⟨hf.isNormalizedAnalytic, fun z₁ hz₁ z₂ hz₂ hfeq ↦ ?_⟩
  have hfA := hf.isNormalizedAnalytic
  by_cases hz₁0 : z₁ = 0
  · subst hz₁0; exact ((mul_eq_zero.mp (hfA.map_zero.symm.trans (hfeq.trans
      (hfA.eq_mul_dslope z₂))).symm).resolve_right (hf.dslope_ne_zero hz₂)).symm
  by_cases hz₂0 : z₂ = 0
  · subst hz₂0; exact (mul_eq_zero.mp ((hfA.eq_mul_dslope z₁).symm.trans
      (hfeq.trans hfA.map_zero))).resolve_right (hf.dslope_ne_zero hz₁)
  let r : ℝ := (1 + max ‖z₁‖ ‖z₂‖) / 2
  have hmax_lt := max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)
  have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg z₁, le_max_left ‖z₁‖ ‖z₂‖]
  have hrc0 := Complex.ofReal_ne_zero.mpr hr0.ne'; have hr1 : r < 1 := by dsimp only [r]; linarith
  let w₁ : ℂ := z₁ / (r : ℂ); let w₂ : ℂ := z₂ / (r : ℂ)
  have hw_ball : ∀ {z : ℂ}, ‖z‖ ≤ max ‖z₁‖ ‖z₂‖ → z / (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 :=
    fun {z} hz ↦ mem_ball_zero_iff.mpr <| by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
      dsimp only [r]; linarith
  have hw₁ := hw_ball (le_max_left ‖z₁‖ ‖z₂‖); have hw₂ := hw_ball (le_max_right ‖z₁‖ ‖z₂‖)
  suffices hw_eq : w₁ = w₂ by dsimp only [w₁, w₂] at hw_eq; exact (div_left_inj₀ hrc0).mp hw_eq
  have hfrw_eq : f ((r : ℂ) * w₁) = f ((r : ℂ) * w₂) := by
    simpa only [w₁, w₂, mul_div_cancel₀ _ hrc0] using hfeq
  let R₀ : ℝ := r⁻¹; have hR₀ : 1 < R₀ := (one_lt_inv₀ hr0).mpr hr1
  have hϑ := hf.pos; have hg := hf.isStarlikeOfOrder_zero; have hp := hf.isNormalizedCaratheodory
  have hgA := isNormalizedHolomorphicOn_ball_iff.mp hg.1
  let a : ℂ := (ϑ : ℂ) + (τ : ℂ) * I; have ha0 := bazilevicParam_ne_zero hϑ τ
  have hrz : ∀ z ∈ Metric.ball (0 : ℂ) R₀, (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr0).trans_eq
      (mul_inv_cancel₀ hr0.ne')
  let L_f : ℂ → ℂ := fun z ↦ holomorphicLogBall (dslope f 0) ((r : ℂ) * z)
  let L_g : ℂ → ℂ := fun z ↦ holomorphicLogBall (dslope g 0) ((r : ℂ) * z)
  let Q : ℂ → ℂ := fun z ↦ Complex.exp (a * L_f z)
  let G : ℂ → ℂ := fun z ↦ Complex.exp ((ϑ : ℂ) * L_g z)
  let p' : ℂ → ℂ := fun z ↦ p ((r : ℂ) * z)
  let q : ℂ → ℂ := fun z ↦ logDerivNormalized g ((r : ℂ) * z)
  have hlin_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 R₀) :=
    (differentiable_id.const_mul (r : ℂ)).differentiableOn
  have hp'_diff : DifferentiableOn ℂ p' (Metric.ball 0 R₀) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1.comp hlin_diff hrz
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 R₀) :=
    (differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hgA.differentiableOn hg.2.1).comp hlin_diff hrz
  have hLf_diff : DifferentiableOn ℂ L_f (Metric.ball 0 R₀) :=
    (differentiableOn_holomorphicLogBall hfA.differentiableOn_dslope
      (fun _ hz ↦ hf.dslope_ne_zero hz)).comp hlin_diff hrz
  have hLg_diff : DifferentiableOn ℂ L_g (Metric.ball 0 R₀) :=
    (differentiableOn_holomorphicLogBall hgA.differentiableOn_dslope hg.2.1).comp hlin_diff hrz
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 R₀) := (hLf_diff.const_mul a).cexp
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R₀) := (hLg_diff.const_mul (ϑ : ℂ)).cexp
  have hQ_ode : ∀ z ∈ Metric.ball (0 : ℂ) R₀, z * deriv Q z + a * Q z = a * p' z * G z := by
    intro z hz; have hrz_mem := hrz z hz
    have hL_d := (hasDerivAt_holomorphicLogBall hfA.differentiableOn_dslope
      (fun _ hw ↦ hf.dslope_ne_zero hw) hrz_mem).comp z
      (by simpa using (hasDerivAt_id z).const_mul (r : ℂ))
    have hQ_deriv : deriv Q z = Q z * (a * (deriv (dslope f 0) ((r : ℂ) * z) /
        dslope f 0 ((r : ℂ) * z) * (r : ℂ))) := ((hL_d.const_mul a).cexp).deriv
    have hG_eq : G z = dslope g 0 ((r : ℂ) * z) ^ (ϑ : ℂ) := by
      dsimp only [G, L_g]; rw [hg.holomorphicLogBall_dslope_eq_log le_rfl hrz_mem,
        Complex.cpow_def_of_ne_zero (hg.2.1 _ hrz_mem), mul_comm]
    have hdiff' := (isBazilevicWith_iff_differential.mp hf).2.2.2.2.2 ((r : ℂ) * z) hrz_mem
    simp only [logDerivNormalized_def] at hdiff'
    rw [hQ_deriv]; dsimp only [Q, L_f, p', a]
    linear_combination a * hdiff' - a * p ((r : ℂ) * z) * hG_eq
  have hG_ode : ∀ z ∈ Metric.ball (0 : ℂ) R₀,
      z * deriv G z + a * G z = G z * ((ϑ : ℂ) * q z + (τ : ℂ) * I) := fun z hz ↦ by
    have hL_d := (hasDerivAt_holomorphicLogBall hgA.differentiableOn_dslope
      hg.2.1 (hrz z hz)).comp z (by simpa using (hasDerivAt_id z).const_mul (r : ℂ))
    have hG_deriv : deriv G z = G z * ((ϑ : ℂ) * (deriv (dslope g 0) ((r : ℂ) * z) /
        dslope g 0 ((r : ℂ) * z) * (r : ℂ))) := ((hL_d.const_mul (ϑ : ℂ)).cexp).deriv
    rw [hG_deriv]; dsimp only [q, logDerivNormalized_def, a]; ring
  have hsub_cb := closedBall_subset_ball (x := (0 : ℂ)) hR₀
  have hsub_b := ball_subset_ball (x := (0 : ℂ)) hR₀.le
  obtain ⟨zp, hzp_mem, hzp_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩
    (Complex.continuous_re.comp_continuousOn (hp'_diff.mono hsub_cb).continuousOn)
  obtain ⟨zq, hzq_mem, hzq_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
    ⟨0, mem_closedBall_self zero_le_one⟩
    (Complex.continuous_re.comp_continuousOn (hq_diff.mono hsub_cb).continuousOn)
  let δ := min (p' zp).re (q zq).re
  have hδ : 0 < δ :=
    lt_min (hp.re_pos (hrz zp (hsub_cb hzp_mem))) (hg.2.2 _ (hrz zq (hsub_cb hzq_mem)))
  have hre : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, δ ≤ (p' z).re ∧ δ ≤ (q z).re := fun z hz ↦
    ⟨(min_le_left _ _).trans (hzp_min hz), (min_le_right _ _).trans (hzq_min hz)⟩
  obtain ⟨c, hc_pos, hflow, hunique⟩ :=
    exists_bazilevicFlow_on_Icc hR₀ hδ hϑ τ hp'_diff hq_diff hre
  have hG0 : G 0 = 1 := by simp [G, L_g]
  obtain ⟨hH_ne, htrans⟩ := bazilevic_step4 hR₀ hδ hϑ hc_pos τ rfl hQ_diff hG_diff hp'_diff
    hq_diff (by simp [Q, L_f]) hG0 hre hQ_ode hG_ode hflow
  obtain ⟨T, ρ₂, hT_ge, hρ₂_pos, _, hT_decay, hΨ_re_pos⟩ :=
    bazilevic_unif_re_pos hR₀ hϑ hc_pos τ rfl hQ_diff hG_diff hG0 hH_ne
  have hT_nonneg : 0 ≤ T := by linarith
  obtain ⟨φ₁, hφ₁0, hφ₁_prop, hφ₁_d⟩ := hflow le_rfl hT_nonneg hw₁
  obtain ⟨φ₂, hφ₂0, hφ₂_prop, hφ₂_d⟩ := hflow le_rfl hT_nonneg hw₂
  have hW0_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      w * Complex.exp (a⁻¹ * bazilevicM Q G a w 0) = (r : ℂ)⁻¹ * f ((r : ℂ) * w) := fun w hw ↦ by
    have hM0 : bazilevicM Q G a w 0 = a * L_f w :=
      (by simp only [bazilevicM, show (fun u ↦ bazilevicH Q G a 0 u /
        (1 + a * ((0 : ℝ) : ℂ))) = Q from funext fun u ↦ by simp [bazilevicH]] :
        bazilevicM Q G a w 0 = holomorphicLogBall Q w).trans
        (eqOn_holomorphicLogBall (hQ_diff.mono hsub_b) ((hLf_diff.mono hsub_b).const_mul a)
          (by simp [L_f]) (fun _ _ ↦ rfl) hw).symm
    rw [hM0, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul,
      exp_holomorphicLogBall hfA.differentiableOn_dslope hfA.dslope_zero
        (fun _ hz ↦ hf.dslope_ne_zero hz) (hrz w (hsub_b hw)), hfA.eq_mul_dslope ((r : ℂ) * w)]
    field_simp [hrc0]
  have ht₁ := htrans hT_nonneg (fun s hs ↦ (hφ₁_prop s hs).2.1) hφ₁_d
  have ht₂ := htrans hT_nonneg (fun s hs ↦ (hφ₂_prop s hs).2.1) hφ₂_d
  rw [hφ₁0, hW0_eq w₁ hw₁] at ht₁; rw [hφ₂0, hW0_eq w₂ hw₂, ← hfrw_eq, ← ht₁] at ht₂
  have hΨ_eq := (mul_left_cancel₀ (Complex.exp_ne_zero _) ht₂).symm
  have hφ_ρ₂ {w : ℂ} {φ : ℝ → ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
      (hdec : (1 + T) ^ (2 * c) * normSq (φ T) ≤ (1 + 0) ^ (2 * c) * normSq w) :
      φ T ∈ Metric.ball (0 : ℂ) ρ₂ := mem_ball_zero_iff.mpr
    (norm_lt_of_rpow_mul_normSq_le le_rfl hT_nonneg hρ₂_pos hw hdec (by simpa using hT_decay))
  have hφT_eq : φ₁ T = φ₂ T := by_contra fun hne ↦ by
    have hpos := re_div_sub_pos_of_convex_of_deriv_re_pos (convex_ball (0 : ℂ) ρ₂) hΨ_re_pos
      (hφ_ρ₂ hw₁ (hφ₁_prop T ⟨hT_nonneg, le_rfl⟩).2.2)
      (hφ_ρ₂ hw₂ (hφ₂_prop T ⟨hT_nonneg, le_rfl⟩).2.2) hne
    rw [hΨ_eq, sub_self, zero_div, zero_re] at hpos; exact lt_irrefl 0 hpos
  simpa [hφ₁0, hφ₂0] using hunique hT_nonneg (fun s hs ↦ (hφ₁_d s hs).continuousWithinAt)
    (fun s hs ↦ (hφ₂_d s hs).continuousWithinAt)
    (fun s hs ↦ ball_subset_closedBall (hφ₁_prop s hs).2.1)
    (fun s hs ↦ ball_subset_closedBall (hφ₂_prop s hs).2.1) hφ₁_d hφ₂_d hφT_eq

/-- **Bazilevič's univalence theorem.** Every Bazilevič function (`Complex.IsBazilevic f`) is
univalent on `Metric.ball 0 1` (`Complex.IsSchlicht`). -/
theorem IsBazilevic.isSchlicht {f : ℂ → ℂ} (hf : IsBazilevic f) : IsSchlicht f :=
  let ⟨_, _, _, _, hf'⟩ := isBazilevic_iff.mp hf; hf'.isSchlicht

/-! ### 3. Classical inclusions and non-vacuity witnesses -/

/-- Every close-to-convex function belongs to the Bazilevič class `Complex.IsBazilevic`. -/
theorem IsCloseToConvex.isBazilevic {f : ℂ → ℂ} (hf : IsCloseToConvex f) : IsBazilevic f := by
  obtain ⟨hfA, g, hg_conv, hre⟩ := isCloseToConvex_iff.mp hf
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 :=
    fun _ hz ↦ hf.isSchlicht.dslope_ne_zero hz
  have hgA := hg_conv.isNormalizedAnalytic
  let g' : ℂ → ℂ := fun z ↦ z * deriv g z; let p : ℂ → ℂ := fun z ↦ deriv f z / deriv g z
  have hp_car : IsNormalizedCaratheodory p := isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨(hfA.differentiableOn.deriv isOpen_ball).div
      (hgA.differentiableOn.deriv isOpen_ball) (fun _ hz ↦ hg_conv.deriv_ne_zero hz),
      fun z hz ↦ (hre z hz).le⟩, by simp [p, hfA.deriv_zero, hgA.deriv_zero]⟩
  have hdslope_g' : ∀ z : ℂ, dslope g' 0 z = deriv g z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; have hd0 := ((hgA.differentiableOn.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      rw [dslope_same, (by simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hd0 :
        HasDerivAt g' (deriv g 0) 0).deriv]
    · rw [dslope_of_ne _ hz0, slope_def_field]; simp [g', mul_div_cancel_left₀ _ hz0]
  refine isBazilevic_iff.mpr ⟨1, 0, g', p, isBazilevicWith_iff_differential.mpr ⟨zero_lt_one, hfA,
    (isConvexAnalytic_iff_isStarlikeOfOrder_zero.mp hg_conv).2, hp_car, hne, fun z hz ↦ ?_⟩⟩
  simp only [ofReal_one, ofReal_zero, zero_mul, add_zero, one_mul]
  rw [exp_holomorphicLogBall hfA.differentiableOn_dslope hfA.dslope_zero hne hz,
    hfA.logDerivNormalized_eq_deriv_div_dslope hz (hne z hz), div_mul_cancel₀ _ (hne z hz),
    hdslope_g', Complex.cpow_one]
  exact (div_mul_cancel₀ (deriv f z) (hg_conv.deriv_ne_zero hz)).symm

/-- Every starlike function of nonnegative order (`0 ≤ α`) is Bazilevič. -/
theorem IsStarlikeOfOrder.isBazilevic {α : ℝ} (hα : 0 ≤ α) {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) : IsBazilevic f := (hf.isCloseToConvex hα).isBazilevic

/-- Every convex analytic function belongs to `Complex.IsBazilevic`. -/
theorem IsConvexAnalytic.isBazilevic {f : ℂ → ℂ} (hf : IsConvexAnalytic f) : IsBazilevic f :=
  hf.isCloseToConvex.isBazilevic

/-- The identity map belongs to `Complex.IsBazilevicWith ϑ τ id (fun _ ↦ 1)` for every `0 < ϑ`
and `τ : ℝ`. -/
theorem isBazilevicWith_id {ϑ : ℝ} (hϑ : 0 < ϑ) (τ : ℝ) :
    IsBazilevicWith ϑ τ id (fun _ ↦ 1) id := by
  have hds : ∀ z : ℂ, dslope (id : ℂ → ℂ) 0 z = 1 := fun z ↦ by
    by_cases hz : z = 0; · subst hz; simp [dslope_same]
    · rw [dslope_of_ne _ hz, slope_def_field]; simp [div_self hz]
  refine isBazilevicWith_iff.mpr ⟨hϑ, isNormalizedAnalytic_id, isStarlikeOfOrder_id zero_lt_one,
    isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr ⟨differentiableOn_const 1,
      fun _ _ ↦ by simp⟩, rfl⟩, fun z _ ↦ by rw [hds z]; exact one_ne_zero, fun z _ ↦ ?_⟩
  rw [bazilevicIntegralKernel_id hϑ τ z, show holomorphicLogBall (dslope (id : ℂ → ℂ) 0) z = 0 by
    rw [holomorphicLogBall_apply, funext hds]; simp, mul_zero, Complex.exp_zero]

/-- The identity map belongs to `Complex.IsBazilevic`. -/
theorem isBazilevic_id : IsBazilevic id :=
  isBazilevic_iff.mpr ⟨1, 0, id, fun _ ↦ 1, isBazilevicWith_id zero_lt_one 0⟩

/-- The Koebe function `Complex.koebeFun` belongs to `Complex.IsBazilevic`. -/
theorem isBazilevic_koebeFun : IsBazilevic koebeFun :=
  isStarlikeOfOrder_zero_koebeFun.isBazilevic le_rfl

/-- Negative witness: `z ↦ z ^ 2` does not belong to `Complex.IsBazilevic`. -/
theorem not_isBazilevic_sq : ¬ IsBazilevic (fun z : ℂ ↦ z ^ 2) := fun hf ↦
  one_ne_zero (hf.isNormalizedAnalytic.deriv_zero.symm.trans (by simp))

/-- Positive non-vacuity witness for `Complex.IsBazilevicWith` (via `id`). -/
theorem exists_isBazilevicWith : ∃ (ϑ τ : ℝ) (g p f : ℂ → ℂ), IsBazilevicWith ϑ τ g p f :=
  ⟨1, 0, id, fun _ ↦ 1, id, isBazilevicWith_id zero_lt_one 0⟩

/-- Negative non-tautology witness for `Complex.IsBazilevic`. -/
theorem exists_not_isBazilevic : ∃ f : ℂ → ℂ, ¬ IsBazilevic f :=
  ⟨fun z ↦ z ^ 2, not_isBazilevic_sq⟩

end Complex
