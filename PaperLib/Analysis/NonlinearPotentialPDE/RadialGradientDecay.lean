module

public import PaperLib.Analysis.NonlinearPotentialPDE.RadialExcessEstimate
public import PaperLib.Analysis.NonlinearPotentialPDE.RadialSecantBounds
import TauCeti.Analysis.PDE.Regularity.ConstantCoefficientDecay
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.InnerProduct
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Gradient Excess Decay for Radial Elliptic Equations

This module proves scale-invariant Campanato `L²` gradient excess decay for `C²` solutions of
`div(w.flux (∇ hcl)) = 0` under uniform structural bounds `(θLo, θHi, C₂)` on the radial weight `w`:

1. `exists_caseB_one_step_decay`: when `c₀ M ≤ ‖ξ₀‖ ≤ M` and the `L²` excess around `ξ₀` on
   `ball y r` is at most `ηB M²`, freezing `A = (w.μ (M²))⁻¹ • w.diffMatrix ξ₀` and bounding the
   linearization error via `norm_flux_sub_linear_le` + `exists_meyers_grad_sub_const` yields
   one-step decay `Φ(y, τ r) ≤ (1 / 4) E(y, r, ξ₀)`.
2. `exists_caseB_excess_decay`: geometric iteration of the one-step decay with summable average
   drift yields `Φ(y, ρ) ≤ C_B (ρ / r₀)^β_B M²` for all `0 < ρ ≤ r₀`.
3. `exists_grad_excess_decay_of_sup_bound`: combining Case A (`exists_sup_decay_of_energy_levelSet`)
   and Not-Case-A (`exists_grad_excess_le_of_small_levelSet`) + Case B by induction on dyadic scales
   yields `Φ(y, ρ) ≤ C (ρ / r)^β M²` for all `0 < ρ ≤ r`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace Topology TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

/-! ### 1. Elementary `L²` Projection and Frozen-Matrix Ellipticity Helpers -/

section Helpers

variable {n : ℕ}

private lemma μ_le_ratio_rpow' {θLo : ℝ} (w : RadialEllipticWeight) (hwLo : w.θLo ≤ θLo)
    {s M : ℝ} (hs : 0 < s) (hsM : s ≤ M) :
    w.μ (s ^ 2) ≤ (M / s) ^ θLo * w.μ (M ^ 2) := by
  have hM : 0 < M := hs.trans_le hsM
  have hsq : s ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hs.le hsM 2
  have hrat := (w.μ_ratio_bounds (sq_pos_of_pos hs) hsq).1
  have hpow_eq : (s ^ 2 / M ^ 2) ^ (w.θLo / 2) = ((M / s) ^ w.θLo)⁻¹ := by
    rw [← div_pow, ← Real.rpow_natCast (s / M) 2, ← Real.rpow_mul (div_nonneg hs.le hM.le),
      Nat.cast_ofNat, show (2 : ℝ) * (w.θLo / 2) = w.θLo by ring, ← inv_div M s,
      Real.inv_rpow (div_nonneg hM.le hs.le)]
  rw [hpow_eq] at hrat
  have hpos : 0 < (M / s) ^ w.θLo := Real.rpow_pos_of_pos (div_pos hM hs) _
  have h1 : w.μ (s ^ 2) ≤ (M / s) ^ w.θLo * w.μ (M ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hrat hpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
  have hge1 : 1 ≤ M / s := (one_le_div hs).mpr hsM
  exact h1.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 hwLo)
    (w.μ_nonneg (sq_nonneg M)))

private lemma μ_ge_ratio_rpow' {θHi : ℝ} (w : RadialEllipticWeight) (hwHi : w.θHi ≤ θHi)
    {s M : ℝ} (hs : 0 < s) (hsM : s ≤ M) :
    (s / M) ^ θHi * w.μ (M ^ 2) ≤ w.μ (s ^ 2) := by
  have hM : 0 < M := hs.trans_le hsM
  have hsq : s ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hs.le hsM 2
  have hrat := (w.μ_ratio_bounds (sq_pos_of_pos hs) hsq).2
  have hpow_eq : (M ^ 2 / s ^ 2) ^ (w.θHi / 2) = (M / s) ^ w.θHi := by
    rw [← div_pow, ← Real.rpow_natCast (M / s) 2, ← Real.rpow_mul (div_nonneg hM.le hs.le),
      Nat.cast_ofNat, show (2 : ℝ) * (w.θHi / 2) = w.θHi by ring]
  rw [hpow_eq] at hrat
  have hge1 : 1 ≤ M / s := (one_le_div hs).mpr hsM
  have h1 : w.μ (M ^ 2) ≤ (M / s) ^ θHi * w.μ (s ^ 2) :=
    hrat.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hge1 hwHi)
      (w.μ_nonneg (sq_nonneg s)))
  have hpos : 0 < (s / M) ^ θHi := Real.rpow_pos_of_pos (div_pos hs hM) _
  have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
  have hinv : (s / M) ^ θHi * (M / s) ^ θHi = 1 := by
    rw [← Real.mul_rpow (div_nonneg hs.le hM.le) (div_nonneg hM.le hs.le)]
    have hprod : (s / M) * (M / s) = 1 := by field_simp [hs.ne', hM.ne']
    rw [hprod, Real.one_rpow]
  rwa [← mul_assoc, hinv, one_mul] at hmul

private lemma uniformlyEllipticOn_frozen_diffMatrix {θLo θHi c₀ : ℝ}
    (hθLo0 : 0 ≤ θLo) (hθLo : θLo < 1) (hθHi : 0 ≤ θHi)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (w : RadialEllipticWeight) (hwLo : w.θLo ≤ θLo) (hwHi : w.θHi ≤ θHi)
    {M : ℝ} (hM : 0 < M) {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ₀_ge : c₀ * M ≤ ‖ξ₀‖) (hξ₀_le : ‖ξ₀‖ ≤ M)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    UniformlyEllipticOn S (fun _ ↦ (w.μ (M ^ 2))⁻¹ • w.diffMatrix ξ₀)
      ((1 - θLo) * c₀ ^ θHi) ((1 + θHi) * (1 / c₀) ^ θLo) := by
  have hlam : 0 < 1 - θLo := sub_pos.mpr hθLo
  have hμM : 0 < w.μ (M ^ 2) := w.μ_pos (sq_nonneg M)
  have hξ₀_pos : 0 < ‖ξ₀‖ := lt_of_lt_of_le (mul_pos hc₀ hM) hξ₀_ge
  have hlo_pos : 0 < (1 - θLo) * c₀ ^ θHi := by positivity
  have hle_hi : (1 - θLo) * c₀ ^ θHi ≤ (1 + θHi) * (1 / c₀) ^ θLo := by
    have h1 : 1 - θLo ≤ 1 + θHi := by linarith only [hθLo0, hθHi]
    have h2 : c₀ ^ θHi ≤ 1 := Real.rpow_le_one hc₀.le hc₀_le hθHi
    have h3 : 1 ≤ (1 / c₀) ^ θLo := Real.one_le_rpow ((one_le_div hc₀).mpr hc₀_le) hθLo0
    calc (1 - θLo) * c₀ ^ θHi ≤ (1 + θHi) * 1 := by gcongr
      _ ≤ (1 + θHi) * (1 / c₀) ^ θLo := by gcongr
  refine uniformlyEllipticOn_iff.mpr ⟨hlo_pos, hle_hi, fun _ _ ↦ ⟨fun η ↦ ?_, fun η ζ ↦ ?_⟩⟩
  · rw [← matrixBilinearForm_self, matrixBilinearForm_smul_apply, w.matrixBilinearForm_diffMatrix]
    have hμ_ge1 := μ_ge_ratio_rpow' w hwHi hξ₀_pos hξ₀_le
    have hdiv : c₀ ≤ ‖ξ₀‖ / M := (le_div_iff₀ hM).mpr hξ₀_ge
    have hpow : c₀ ^ θHi ≤ (‖ξ₀‖ / M) ^ θHi := Real.rpow_le_rpow hc₀.le hdiv hθHi
    have hμ_ge : c₀ ^ θHi * w.μ (M ^ 2) ≤ w.μ (‖ξ₀‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right hpow hμM.le).trans hμ_ge1
    calc (1 - θLo) * c₀ ^ θHi * ‖η‖ ^ 2
        = (w.μ (M ^ 2))⁻¹ * ((1 - θLo) * (c₀ ^ θHi * w.μ (M ^ 2)) * ‖η‖ ^ 2) := by
            field_simp [hμM.ne']
      _ ≤ (w.μ (M ^ 2))⁻¹ * ((1 - w.θLo) * w.μ (‖ξ₀‖ ^ 2) * ‖η‖ ^ 2) := by
            gcongr
            exact w.one_sub_θ_lo_pos.le
      _ ≤ (w.μ (M ^ 2))⁻¹ * ⟪η, w.fluxDeriv ξ₀ η⟫_ℝ :=
            mul_le_mul_of_nonneg_left (w.inner_fluxDeriv_bounds ξ₀ η).1 (by positivity)
  · rw [← matrixBilinearForm_apply, matrixBilinearForm_smul_apply, w.matrixBilinearForm_diffMatrix,
      abs_mul, abs_of_pos (inv_pos.mpr hμM)]
    have hμ_le1 := μ_le_ratio_rpow' w hwLo hξ₀_pos hξ₀_le
    have hdiv : M / ‖ξ₀‖ ≤ 1 / c₀ := by
      rw [div_le_div_iff₀ hξ₀_pos hc₀, one_mul]; nlinarith only [hξ₀_ge]
    have hpow : (M / ‖ξ₀‖) ^ θLo ≤ (1 / c₀) ^ θLo :=
      Real.rpow_le_rpow (div_nonneg hM.le hξ₀_pos.le) hdiv hθLo0
    have hμ_le : w.μ (‖ξ₀‖ ^ 2) ≤ (1 / c₀) ^ θLo * w.μ (M ^ 2) :=
      hμ_le1.trans (mul_le_mul_of_nonneg_right hpow hμM.le)
    calc (w.μ (M ^ 2))⁻¹ * |⟪η, w.fluxDeriv ξ₀ ζ⟫_ℝ|
        ≤ (w.μ (M ^ 2))⁻¹ * ((1 + w.θHi) * w.μ (‖ξ₀‖ ^ 2) * ‖η‖ * ‖ζ‖) :=
            mul_le_mul_of_nonneg_left (w.abs_inner_fluxDeriv_le ξ₀ η ζ) (by positivity)
      _ ≤ (w.μ (M ^ 2))⁻¹ * ((1 + θHi) * ((1 / c₀) ^ θLo * w.μ (M ^ 2)) * ‖η‖ * ‖ζ‖) := by
            gcongr; exact w.μ_nonneg (sq_nonneg _)
      _ = (1 + θHi) * (1 / c₀) ^ θLo * ‖η‖ * ‖ζ‖ := by field_simp [hμM.ne']

private lemma volume_real_ball_ratio (y : EuclideanSpace ℝ (Fin (n + 1))) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    volume.real (ball y r₁) / volume.real (ball y r₂) = (r₁ / r₂) ^ (n + 1) := by
  have hω : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    measureReal_ball_pos volume 0 one_pos
  rw [Measure.addHaar_real_ball_of_pos volume y hr₁,
    Measure.addHaar_real_ball_of_pos volume y hr₂, finrank_euclideanSpace_fin, div_pow]
  field_simp [hω.ne', hr₂.ne']

private lemma setAverage_norm_sub_sq_eq_add {y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContinuousOn f (closedBall y r)) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    ⨍ x in ball y r, ‖f x - ξ‖ ^ 2 =
      (⨍ x in ball y r, ‖f x - ⨍ z in ball y r, f z‖ ^ 2) +
        ‖(⨍ z in ball y r, f z) - ξ‖ ^ 2 := by
  have hvol_pos : 0 < volume.real (ball y r) := measureReal_ball_pos volume y hr
  have hf_int : IntegrableOn f (ball y r) volume :=
    (hf.integrableOn_compact (μ := volume) (isCompact_closedBall y r)).mono_set
      ball_subset_closedBall
  have hsq_int : IntegrableOn (fun x ↦ ‖f x - ξ‖ ^ 2) (ball y r) volume :=
    (((hf.sub continuousOn_const).norm.pow 2).integrableOn_compact (μ := volume)
      (isCompact_closedBall y r)).mono_set ball_subset_closedBall
  have hpy := setIntegral_norm_sub_sq_eq_setIntegral_norm_sub_setAverage_sq_add
    measure_ball_lt_top.ne hf_int hsq_int
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hpy, mul_add]
  congr 1
  field_simp [hvol_pos.ne']

private lemma setAverage_norm_sub_setAverage_sq_le {y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContinuousOn f (closedBall y r)) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    ⨍ x in ball y r, ‖f x - ⨍ z in ball y r, f z‖ ^ 2 ≤ ⨍ x in ball y r, ‖f x - ξ‖ ^ 2 := by
  rw [setAverage_norm_sub_sq_eq_add hr hf ξ]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma setAverage_nonneg' {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ⨍ x in s, f x := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hf)

private lemma norm_setAverage_sub_sq_le {y : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContinuousOn f (closedBall y r)) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(⨍ z in ball y r, f z) - ξ‖ ^ 2 ≤ ⨍ x in ball y r, ‖f x - ξ‖ ^ 2 := by
  rw [setAverage_norm_sub_sq_eq_add hr hf ξ]
  exact le_add_of_nonneg_left (setAverage_nonneg' fun _ ↦ sq_nonneg _)

private lemma setAverage_norm_sub_sq_le_sq {y : EuclideanSpace ℝ (Fin (n + 1))} {r M : ℝ}
    (hr : 0 < r) (_hM : 0 ≤ M)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hf : ContinuousOn f (closedBall y r)) (hfM : ∀ x ∈ ball y r, ‖f x‖ ≤ M) :
    ⨍ x in ball y r, ‖f x - ⨍ z in ball y r, f z‖ ^ 2 ≤ M ^ 2 := by
  have h1 := setAverage_norm_sub_setAverage_sq_le hr hf 0
  simp only [sub_zero] at h1
  have hvol_pos : 0 < volume.real (ball y r) := measureReal_ball_pos volume y hr
  have hint : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) (ball y r) volume :=
    ((hf.norm.pow 2).integrableOn_compact (μ := volume) (isCompact_closedBall y r)).mono_set
      ball_subset_closedBall
  have hle : ∫ x in ball y r, ‖f x‖ ^ 2 ≤ M ^ 2 * volume.real (ball y r) := by
    calc ∫ x in ball y r, ‖f x‖ ^ 2
        ≤ ∫ _ in ball y r, M ^ 2 :=
          setIntegral_mono_on hint (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hfM x hx) 2
      _ = M ^ 2 * volume.real (ball y r) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  refine h1.trans ?_
  rw [setAverage_eq, smul_eq_mul]
  calc (volume.real (ball y r))⁻¹ * ∫ x in ball y r, ‖f x‖ ^ 2
      ≤ (volume.real (ball y r))⁻¹ * (M ^ 2 * volume.real (ball y r)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = M ^ 2 := by field_simp [hvol_pos.ne']

private lemma setAverage_ball_le_ratio_mul {y : EuclideanSpace ℝ (Fin (n + 1))} {ρ r : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg_cont : ContinuousOn g (closedBall y r)) (hg_nn : ∀ x ∈ ball y r, 0 ≤ g x) :
    ⨍ x in ball y ρ, g x ≤ (r / ρ) ^ (n + 1) * ⨍ x in ball y r, g x := by
  have hr : 0 < r := hρ.trans_le hρr
  have hvρ : 0 < volume.real (ball y ρ) := measureReal_ball_pos volume y hρ
  have hvr : 0 < volume.real (ball y r) := measureReal_ball_pos volume y hr
  have hint : IntegrableOn g (ball y r) volume :=
    (hg_cont.integrableOn_compact (μ := volume) (isCompact_closedBall y r)).mono_set
      ball_subset_closedBall
  have hmono : ∫ x in ball y ρ, g x ≤ ∫ x in ball y r, g x :=
    setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_ball hg_nn)
      (Eventually.of_forall (ball_subset_ball hρr))
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, ← volume_real_ball_ratio y hr hρ]
  calc (volume.real (ball y ρ))⁻¹ * ∫ x in ball y ρ, g x
      ≤ (volume.real (ball y ρ))⁻¹ * ∫ x in ball y r, g x :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = volume.real (ball y r) / volume.real (ball y ρ) *
          ((volume.real (ball y r))⁻¹ * ∫ x in ball y r, g x) := by
        field_simp [hvρ.ne', hvr.ne']

private lemma contDiffOn_gradient_of_contDiffOn_two
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) :
    ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.contDiff
    (n := (1 : ℕ∞ω))).comp_contDiffOn (hhcl.fderiv_of_isOpen Ω.isOpen (by norm_num))

private lemma gradient_sub_inner_const' {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) (ξ₀ : EuclideanSpace ℝ (Fin (n + 1)))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (Ω : Set _)) :
    ∇ (fun z ↦ hcl z - ⟪ξ₀, z⟫_ℝ) x = ∇ hcl x - ξ₀ := by
  have hd1 : HasFDerivAt hcl (InnerProductSpace.toDual ℝ _ (∇ hcl x)) x := by
    have hd := (hhcl.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
    simpa only [_root_.gradient, LinearIsometryEquiv.apply_symm_apply] using hd.hasFDerivAt
  have hd2 : HasFDerivAt (fun z ↦ ⟪ξ₀, z⟫_ℝ) (InnerProductSpace.toDual ℝ _ ξ₀) x :=
    (innerSL ℝ ξ₀).hasFDerivAt
  have hsub : HasFDerivAt (fun z ↦ hcl z - ⟪ξ₀, z⟫_ℝ)
      (InnerProductSpace.toDual ℝ _ (∇ hcl x - ξ₀)) x := by
    rw [map_sub]; exact hd1.sub hd2
  rw [_root_.gradient, hsub.fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma exists_nat_scale_bracket {q r ρ : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    ∃ k : ℕ, q ^ (k + 1) * r < ρ ∧ ρ ≤ q ^ k * r := by
  have hinv_gt : 1 < 1 / q := (one_lt_div hq).mpr hq1
  have hlog_pos : 0 < Real.log (1 / q) := Real.log_pos hinv_gt
  have hrat_ge : 1 ≤ r / ρ := (one_le_div hρ).mpr hρr
  have hlog_nn : 0 ≤ Real.log (r / ρ) := Real.log_nonneg hrat_ge
  let t : ℝ := Real.log (r / ρ) / Real.log (1 / q)
  have ht_nn : 0 ≤ t := div_nonneg hlog_nn hlog_pos.le
  let k : ℕ := Nat.floor t
  refine ⟨k, ?_, ?_⟩
  · have hlt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    have hmul : Real.log (r / ρ) < ((k + 1 : ℕ) : ℝ) * Real.log (1 / q) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact (div_lt_iff₀ hlog_pos).mp hlt
    rw [← Real.log_pow] at hmul
    have hexp : r / ρ < (1 / q) ^ (k + 1) :=
      (Real.log_lt_log_iff (div_pos hr hρ) (by positivity)).mp hmul
    rw [one_div, inv_pow, div_lt_iff₀ hρ] at hexp
    have hq_pos : 0 < q ^ (k + 1) := pow_pos hq (k + 1)
    have hmul2 := mul_lt_mul_of_pos_left hexp hq_pos
    rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hmul2
    exact hmul2
  · have hle : (k : ℝ) ≤ t := Nat.floor_le ht_nn
    have hmul : (k : ℝ) * Real.log (1 / q) ≤ Real.log (r / ρ) := (le_div_iff₀ hlog_pos).mp hle
    rw [← Real.log_pow] at hmul
    have hexp : (1 / q) ^ k ≤ r / ρ :=
      (Real.log_le_log_iff (by positivity) (div_pos hr hρ)).mp hmul
    rw [one_div, inv_pow, le_div_iff₀ hρ] at hexp
    have hq_pos : 0 < q ^ k := pow_pos hq k
    have hmul2 := mul_le_mul_of_nonneg_left hexp hq_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul] at hmul2
    exact hmul2

end Helpers

/-! ### 2. Case B One-Step Excess Decay -/

section CaseBOneStep

variable {n : ℕ}

/-- **Case B one-step gradient excess decay.**
Under the structural bounds `(θLo, θHi, C₂)`, there exist `τ ∈ (0, 1 / 4]` and `ηB > 0` depending
only on `(n, θLo, θHi, c₀, C₂)` such that whenever `c₀ M ≤ ‖ξ₀‖ ≤ M`, `‖∇ hcl‖ ≤ M` on `ball y r`,
and `⨍_{B_r} ‖∇ hcl - ξ₀‖² ≤ ηB M²`, we obtain
`⨍_{B_{τ r}} ‖∇ hcl - (∇ hcl)_{B_{τ r}}‖² ≤ (1 / 4) ⨍_{B_r} ‖∇ hcl - ξ₀‖²`. -/
theorem exists_caseB_one_step_decay {θLo θHi c₀ C₂ : ℝ}
    (hθLo0 : 0 ≤ θLo) (hθLo : θLo < 1) (hθHi : 0 ≤ θHi)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC₂ : 0 ≤ C₂) :
    ∃ (τ ηB : ℝ), 0 < τ ∧ τ ≤ 1 / 4 ∧ 0 < ηB ∧
      ∀ (w : RadialEllipticWeight), w.θLo ≤ θLo → w.θHi ≤ θHi →
        (∀ s : ℝ, 0 ≤ s → s ^ 2 * |deriv (deriv w.μ) s| ≤ C₂ * w.μ s) →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
          {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
          {y : EuclideanSpace ℝ (Fin (n + 1))} {r M : ℝ}
          {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))},
          ContDiffOn ℝ 2 hcl (Ω : Set _) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
          0 < r → closedBall y r ⊆ (Ω : Set _) →
          0 < M → (∀ x ∈ ball y r, ‖∇ hcl x‖ ≤ M) →
          c₀ * M ≤ ‖ξ₀‖ → ‖ξ₀‖ ≤ M →
          ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 ≤ ηB * M ^ 2 →
          ⨍ x in ball y (τ * r), ‖∇ hcl x - ⨍ z in ball y (τ * r), ∇ hcl z‖ ^ 2 ≤
            (1 / 4) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := by
  have hlam : 0 < 1 - θLo := sub_pos.mpr hθLo
  let lamA : ℝ := (1 - θLo) * c₀ ^ θHi
  let LamA : ℝ := (1 + θHi) * (1 / c₀) ^ θLo
  have hlamA_pos : 0 < lamA := by positivity
  have hLamA_pos : 0 < LamA := by positivity
  let D : ℝ := 2 ^ (3 * n + 13) * ((n : ℝ) + 2) ^ 2 * Real.sqrt (LamA / lamA) ^ (n + 3)
  have hD_pos : 0 < D := by positivity
  let τ : ℝ := min (1 / 4) (1 / Real.sqrt (128 * D * (2 : ℝ) ^ (n + 1)))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le : τ ≤ 1 / 4 := min_le_left _ _
  have hτ_sq : 16 * D * (2 : ℝ) ^ (n + 1) * τ ^ 2 ≤ 1 / 8 := by
    have hτ1 : τ ≤ 1 / Real.sqrt (128 * D * (2 : ℝ) ^ (n + 1)) := min_le_right _ _
    have hsq : τ ^ 2 ≤ (1 / Real.sqrt (128 * D * (2 : ℝ) ^ (n + 1))) ^ 2 :=
      pow_le_pow_left₀ hτ_pos.le hτ1 2
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
    calc 16 * D * (2 : ℝ) ^ (n + 1) * τ ^ 2
        ≤ 16 * D * (2 : ℝ) ^ (n + 1) * (1 / (128 * D * (2 : ℝ) ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / 8 := by field_simp [hD_pos.ne']; norm_num
  refine Exists.elim (exists_meyers_grad_sub_const (n := n) hθLo0 hθLo hθHi hc₀ hc₀_le)
    fun ε₀ hε₀ ↦ ?_
  let ε : ℝ := min ε₀ 1
  have hε_pos : 0 < ε := lt_min hε₀.1 one_pos
  have hε_le₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le₁ : ε ≤ 1 := min_le_right _ _
  refine Exists.elim (hε₀.2 ε hε_pos hε_le₀) fun C_M hCM ↦ ?_
  have hCM_pos : 0 < C_M := hCM.1
  let C_lin : ℝ := (2 / c₀) * (2 / c₀) ^ θLo * ((1 + θHi) * (2 / (1 - θLo) + 4) + 4 * C₂)
  have hClin_pos : 0 < C_lin := by positivity
  let K_rem : ℝ := ((4 * D + 2) / lamA ^ 2) * (1 / (2 * τ)) ^ (n + 1) *
    C_lin ^ 2 * (2 : ℝ) ^ (2 - ε) * C_M
  have hKrem_pos : 0 < K_rem := by positivity
  let ηB : ℝ := (1 / (8 * K_rem)) ^ (2 / ε)
  have hηB_pos : 0 < ηB := Real.rpow_pos_of_pos (by positivity) _
  have hηB_pow : K_rem * ηB ^ (ε / 2) = 1 / 8 := by
    dsimp only [ηB]
    rw [← Real.rpow_mul (by positivity),
      show (2 / ε) * (ε / 2) = 1 by field_simp [hε_pos.ne'], Real.rpow_one]
    field_simp [hKrem_pos.ne']
  refine ⟨τ, ηB, hτ_pos, hτ_le, hηB_pos,
    fun w hwLo hwHi hμ₂ {Ω hcl y r M ξ₀} hhcl hh hr hrΩ hM hMbound hξ₀_ge hξ₀_le hE_le ↦ ?_⟩
  have hμM : 0 < w.μ (M ^ 2) := w.μ_pos (sq_nonneg M)
  have hr2 : 0 < r / 2 := half_pos hr
  have hτr : 0 < τ * r := mul_pos hτ_pos hr
  have hτr_le : τ * r ≤ r / 2 := by nlinarith only [hτ_le, hr]
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) := contDiffOn_gradient_of_contDiffOn_two hhcl
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball y (r / 2), isOpen_ball⟩
  have hclV_sub : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closedBall y (r / 2) :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hclV_r : closedBall y (r / 2) ⊆ ball y r := closedBall_subset_ball (by linarith only [hr])
  have hclV_Ω : closedBall y (r / 2) ⊆ (Ω : Set _) :=
    hclV_r.trans (ball_subset_closedBall.trans hrΩ)
  have hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ (Ω : Set _) :=
    hclV_sub.trans hclV_Ω
  have hV_sub_Ω : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ (Ω : Set _) :=
    subset_closure.trans hVΩ
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (isCompact_closedBall y (r / 2)).of_isClosed_subset isClosed_closure hclV_sub
  have hu_c1 : ContDiffOn ℝ 1 (fun z ↦ hcl z - ⟪ξ₀, z⟫_ℝ) (Ω : Set _) :=
    (hhcl.of_le (by norm_num)).sub ((innerSL ℝ ξ₀).contDiff.contDiffOn)
  refine Exists.elim (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := V) (p := 2) Ω.isOpen hu_c1 hVc subset_closure hVΩ) fun u hu ↦ ?_
  have hu_grad0 := hu.2
  have hu_grad :
      (W1p.gradient u : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (V : Set _)]
        (fun x ↦ ∇ hcl x - ξ₀) := by
    filter_upwards [hu_grad0, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    rw [hx, gradient_sub_inner_const' hhcl ξ₀ (hV_sub_Ω hxV)]
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (w.μ (M ^ 2))⁻¹ • w.diffMatrix ξ₀
  let G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦
    (w.μ (M ^ 2))⁻¹ • (w.fluxDeriv ξ₀ (∇ hcl x - ξ₀) - (w.flux (∇ hcl x) - w.flux ξ₀))
  have hA : UniformlyEllipticOn (ball y (r / 2)) (fun _ ↦ A) lamA LamA :=
    uniformlyEllipticOn_frozen_diffMatrix hθLo0 hθLo hθHi hc₀ hc₀_le w hwLo hwHi hM
      hξ₀_ge hξ₀_le (ball y (r / 2))
  have hG_cont : ContinuousOn G (closedBall y (r / 2)) := by
    have hgc : ContinuousOn (∇ hcl) (closedBall y (r / 2)) := hgrad_c1.continuousOn.mono hclV_Ω
    have h1 : ContinuousOn (fun x ↦ w.fluxDeriv ξ₀ (∇ hcl x - ξ₀)) (closedBall y (r / 2)) :=
      (w.fluxDeriv ξ₀).continuous.comp_continuousOn (hgc.sub continuousOn_const)
    have h2 : ContinuousOn (fun x ↦ w.flux (∇ hcl x) - w.flux ξ₀) (closedBall y (r / 2)) :=
      (w.contDiff_flux.continuous.comp_continuousOn hgc).sub continuousOn_const
    exact (continuousOn_const : ContinuousOn (fun _ ↦ (w.μ (M ^ 2))⁻¹) _).smul (h1.sub h2)
  have hG_memLp : MemLp (fun x ↦ G x - (0 : EuclideanSpace ℝ (Fin (n + 1)))) 2
      (volume.restrict (ball y (r / 2))) := by
    simp only [sub_zero]
    have hmeas : AEStronglyMeasurable G (volume.restrict (ball y (r / 2))) :=
      (hG_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
    have hintG : IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball y (r / 2)) volume :=
      ((hG_cont.norm.pow 2).integrableOn_compact (μ := volume)
        (isCompact_closedBall y (r / 2))).mono_set ball_subset_closedBall
    exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hintG
  have hu_weak : ∀ φ : 𝓓(V, ℝ),
      energyFormH1 (fun _ ↦ A) 0 0 u (W1p.ofTestFunctionₗ volume V 2 φ) =
        ∫ x in (V : Set _), ⟪G x, ∇ (φ : _ → ℝ) x⟫_ℝ := by
    intro φ
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have hL : ∫ x in (V : Set _),
          matrixBilinearForm A (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x)
            (W1p.gradient u x) =
        ∫ x in (V : Set _),
          ⟪(w.μ (M ^ 2))⁻¹ • w.fluxDeriv ξ₀ (∇ hcl x - ξ₀), ∇ (φ : _ → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      rw [W1p.gradient_ofTestFunctionₗ]
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := V) 2 φ,
        hu_grad] with x hφx hux
      rw [hφx, hux, matrixBilinearForm_smul_apply, w.matrixBilinearForm_diffMatrix,
        real_inner_smul_left, real_inner_comm]
    rw [hL]
    have hgrad_φ_cont : Continuous (∇ (φ : _ → ℝ)) :=
      (φ.contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).continuous_gradient
        (by simp : (1 : WithTop ℕ∞) ≠ 0)
    have hgc : ContinuousOn (∇ hcl) (closedBall y (r / 2)) := hgrad_c1.continuousOn.mono hclV_Ω
    have hflux_cont : ContinuousOn (fun x ↦ w.flux (∇ hcl x)) (closedBall y (r / 2)) :=
      w.contDiff_flux.continuous.comp_continuousOn hgc
    have hint1 : IntegrableOn (fun x ↦ ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x)⟫_ℝ) (V : Set _) volume :=
      ((hgrad_φ_cont.continuousOn.inner hflux_cont).integrableOn_compact (μ := volume)
        (isCompact_closedBall y (r / 2))).mono_set ball_subset_closedBall
    have hint2 : IntegrableOn (fun x ↦ ⟪∇ (φ : _ → ℝ) x, w.flux ξ₀⟫_ℝ) (V : Set _) volume :=
      ((hgrad_φ_cont.continuousOn.inner continuousOn_const).integrableOn_compact (μ := volume)
        (isCompact_closedBall y (r / 2))).mono_set ball_subset_closedBall
    have hI1 : ∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x)⟫_ℝ = 0 := by
      let φΩ : 𝓓(Ω, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hV_sub_Ω⟩
      have hφΩ_coe : (φΩ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) = (φ : _ → ℝ) := rfl
      have hzero := hh φΩ
      rw [hφΩ_coe] at hzero
      have hsupp : ∀ x ∈ (Ω : Set _) \ (V : Set _),
          ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0 := fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : _ → ℝ) := fun hmem ↦ hx.2 (φ.tsupport_subset hmem)
        have h0 : (φ : _ → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hfd : fderiv ℝ (φ : _ → ℝ) x = 0 := by
          rw [h0.fderiv_eq]; exact fderiv_const_apply 0
        have hgr : ∇ (φ : _ → ℝ) x = 0 := by rw [_root_.gradient, hfd, map_zero]
        rw [hgr, inner_zero_right]
      have heq := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
        Ω.isOpen.nullMeasurableSet hV_sub_Ω (Eventually.of_forall hsupp)
      rw [show (fun x ↦ ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x)⟫_ℝ) =
          fun x ↦ ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ from
          funext fun x ↦ real_inner_comm _ _, ← heq, hzero]
    have hI2 : ∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux ξ₀⟫_ℝ = 0 := by
      let vφ : W1p0 volume V 2 :=
        ⟨W1p.ofTestFunctionₗ volume V 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
      have hz := W1p0.setIntegral_inner_gradient_eq_zero (mu := volume) (Omega := V) (p := 2)
        isBounded_ball vφ (w.flux ξ₀)
      have hcongr : ∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux ξ₀⟫_ℝ =
          ∫ x in (V : Set _), ⟪W1p.gradient (vφ : W1p volume V 2) x, w.flux ξ₀⟫_ℝ := by
        refine integral_congr_ae ?_
        simp only [vφ, W1p.gradient_ofTestFunctionₗ]
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := V) 2 φ]
          with x hφx
        rw [hφx]
      rw [hcongr, hz]
    have hflux_zero :
        ∫ x in (V : Set _),
          ⟪(w.μ (M ^ 2))⁻¹ • (w.flux (∇ hcl x) - w.flux ξ₀), ∇ (φ : _ → ℝ) x⟫_ℝ = 0 := by
      have heq : ∫ x in (V : Set _),
            ⟪(w.μ (M ^ 2))⁻¹ • (w.flux (∇ hcl x) - w.flux ξ₀), ∇ (φ : _ → ℝ) x⟫_ℝ =
          (w.μ (M ^ 2))⁻¹ * ((∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x)⟫_ℝ) -
            ∫ x in (V : Set _), ⟪∇ (φ : _ → ℝ) x, w.flux ξ₀⟫_ℝ) := by
        rw [show (fun x ↦ ⟪(w.μ (M ^ 2))⁻¹ • (w.flux (∇ hcl x) - w.flux ξ₀),
            ∇ (φ : _ → ℝ) x⟫_ℝ) =
            fun x ↦ (w.μ (M ^ 2))⁻¹ * (⟪∇ (φ : _ → ℝ) x, w.flux (∇ hcl x)⟫_ℝ -
              ⟪∇ (φ : _ → ℝ) x, w.flux ξ₀⟫_ℝ) from funext fun x ↦ by
            rw [real_inner_smul_left, inner_sub_left, real_inner_comm (w.flux (∇ hcl x)),
              real_inner_comm (w.flux ξ₀)]]
        rw [integral_const_mul, integral_sub hint1 hint2]
      rw [heq, hI1, hI2, sub_self, mul_zero]
    have hintA : IntegrableOn (fun x ↦
          ⟪(w.μ (M ^ 2))⁻¹ • w.fluxDeriv ξ₀ (∇ hcl x - ξ₀), ∇ (φ : _ → ℝ) x⟫_ℝ)
        (V : Set _) volume := by
      have hc : ContinuousOn (fun x ↦
            ⟪(w.μ (M ^ 2))⁻¹ • w.fluxDeriv ξ₀ (∇ hcl x - ξ₀), ∇ (φ : _ → ℝ) x⟫_ℝ)
          (closedBall y (r / 2)) :=
        ((continuousOn_const : ContinuousOn (fun _ ↦ (w.μ (M ^ 2))⁻¹) _).smul
          ((w.fluxDeriv ξ₀).continuous.comp_continuousOn (hgc.sub continuousOn_const))).inner
          hgrad_φ_cont.continuousOn
      exact (hc.integrableOn_compact (μ := volume) (isCompact_closedBall y (r / 2))).mono_set
        ball_subset_closedBall
    have hintF : IntegrableOn (fun x ↦
          ⟪(w.μ (M ^ 2))⁻¹ • (w.flux (∇ hcl x) - w.flux ξ₀), ∇ (φ : _ → ℝ) x⟫_ℝ)
        (V : Set _) volume := by
      have hc : ContinuousOn (fun x ↦
            ⟪(w.μ (M ^ 2))⁻¹ • (w.flux (∇ hcl x) - w.flux ξ₀), ∇ (φ : _ → ℝ) x⟫_ℝ)
          (closedBall y (r / 2)) :=
        ((continuousOn_const : ContinuousOn (fun _ ↦ (w.μ (M ^ 2))⁻¹) _).smul
          (hflux_cont.sub continuousOn_const)).inner hgrad_φ_cont.continuousOn
      exact (hc.integrableOn_compact (μ := volume) (isCompact_closedBall y (r / 2))).mono_set
        ball_subset_closedBall
    have hdiff : ∫ x in (V : Set _), ⟪G x, ∇ (φ : _ → ℝ) x⟫_ℝ =
        (∫ x in (V : Set _),
          ⟪(w.μ (M ^ 2))⁻¹ • w.fluxDeriv ξ₀ (∇ hcl x - ξ₀), ∇ (φ : _ → ℝ) x⟫_ℝ) -
        ∫ x in (V : Set _),
          ⟪(w.μ (M ^ 2))⁻¹ • (w.flux (∇ hcl x) - w.flux ξ₀), ∇ (φ : _ → ℝ) x⟫_ℝ := by
      rw [← integral_sub hintA hintF]
      refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      dsimp only [G]
      rw [smul_sub, inner_sub_left]
    rw [hdiff, hflux_zero, sub_zero]
  have hcc := setIntegral_ball_norm_gradient_sub_setAverage_sq_le_add_of_forall_energyFormH1_eq
    hA hu_weak subset_rfl hG_memLp hτr hτr_le
  simp only [sub_zero] at hcc
  have hsub_τ : ball y (τ * r) ⊆ (V : Set _) := ball_subset_ball hτr_le
  have havg_τ :
      ⨍ z in ball y (τ * r), W1p.gradient u z = (⨍ z in ball y (τ * r), ∇ hcl z) - ξ₀ := by
    have h1 : ⨍ z in ball y (τ * r), W1p.gradient u z = ⨍ z in ball y (τ * r), (∇ hcl z - ξ₀) :=
      average_congr (ae_restrict_of_ae_restrict_of_subset hsub_τ hu_grad)
    rw [h1]
    have hint_g : IntegrableOn (∇ hcl) (ball y (τ * r)) volume :=
      ((hgrad_c1.continuousOn.mono (hclV_Ω)).integrableOn_compact (μ := volume)
        (isCompact_closedBall y (r / 2))).mono_set (hsub_τ.trans ball_subset_closedBall)
    have hint_c : IntegrableOn (fun _ ↦ ξ₀) (ball y (τ * r)) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    rw [setAverage_eq, setAverage_eq, integral_sub hint_g hint_c, setIntegral_const, smul_sub,
      smul_smul, inv_mul_cancel₀ (measureReal_ball_pos volume y hτr).ne', one_smul]
  have havg_half : ⨍ z in ball y (r / 2), W1p.gradient u z =
      (⨍ z in ball y (r / 2), ∇ hcl z) - ξ₀ := by
    have h1 : ⨍ z in ball y (r / 2), W1p.gradient u z = ⨍ z in ball y (r / 2), (∇ hcl z - ξ₀) :=
      average_congr hu_grad
    rw [h1]
    have hint_g : IntegrableOn (∇ hcl) (ball y (r / 2)) volume :=
      ((hgrad_c1.continuousOn.mono hclV_Ω).integrableOn_compact (μ := volume)
        (isCompact_closedBall y (r / 2))).mono_set ball_subset_closedBall
    have hint_c : IntegrableOn (fun _ ↦ ξ₀) (ball y (r / 2)) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    rw [setAverage_eq, setAverage_eq, integral_sub hint_g hint_c, setIntegral_const, smul_sub,
      smul_smul, inv_mul_cancel₀ (measureReal_ball_pos volume y hr2).ne', one_smul]
  have hL_eq : ∫ x in ball y (τ * r),
        ‖W1p.gradient u x - ⨍ z in ball y (τ * r), W1p.gradient u z‖ ^ 2 =
      ∫ x in ball y (τ * r), ‖∇ hcl x - ⨍ z in ball y (τ * r), ∇ hcl z‖ ^ 2 :=
    integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub_τ hu_grad).mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, havg_τ, sub_sub_sub_cancel_right])
  have hR_eq : ∫ x in ball y (r / 2),
        ‖W1p.gradient u x - ⨍ z in ball y (r / 2), W1p.gradient u z‖ ^ 2 =
      ∫ x in ball y (r / 2), ‖∇ hcl x - ⨍ z in ball y (r / 2), ∇ hcl z‖ ^ 2 :=
    integral_congr_ae (hu_grad.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, havg_half, sub_sub_sub_cancel_right])
  rw [hL_eq, hR_eq] at hcc
  have hvτ : 0 < volume.real (ball y (τ * r)) := measureReal_ball_pos volume y hτr
  have hv2 : 0 < volume.real (ball y (r / 2)) := measureReal_ball_pos volume y hr2
  have hdiv_cc :
      ⨍ x in ball y (τ * r), ‖∇ hcl x - ⨍ z in ball y (τ * r), ∇ hcl z‖ ^ 2 ≤
        16 * D * τ ^ 2 *
            (⨍ x in ball y (r / 2), ‖∇ hcl x - ⨍ z in ball y (r / 2), ∇ hcl z‖ ^ 2) +
          ((4 * D + 2) / lamA ^ 2) * (1 / (2 * τ)) ^ (n + 1) *
            (⨍ x in ball y (r / 2), ‖G x‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hcc (inv_nonneg.mpr hvτ.le)
    rw [← smul_eq_mul, ← setAverage_eq, mul_add] at hmul
    have hrat1 : τ * r / (r / 2) = 2 * τ := by field_simp [hr.ne']
    have hrat2 : volume.real (ball y (r / 2)) / volume.real (ball y (τ * r)) =
        (1 / (2 * τ)) ^ (n + 1) := by
      rw [volume_real_ball_ratio y hr2 hτr]
      congr 1; field_simp [hr.ne', hτ_pos.ne']
    have ht1 : (volume.real (ball y (τ * r)))⁻¹ *
          (4 * D * (τ * r / (r / 2)) ^ (n + 3) *
            ∫ x in ball y (r / 2), ‖∇ hcl x - ⨍ z in ball y (r / 2), ∇ hcl z‖ ^ 2) =
        16 * D * τ ^ 2 *
          ⨍ x in ball y (r / 2), ‖∇ hcl x - ⨍ z in ball y (r / 2), ∇ hcl z‖ ^ 2 := by
      set ξ_avg := ⨍ z in ball y (r / 2), ∇ hcl z
      rw [hrat1, setAverage_eq, smul_eq_mul]
      have hv : (volume.real (ball y (τ * r)))⁻¹ * volume.real (ball y (r / 2)) =
          (1 / (2 * τ)) ^ (n + 1) := by
        rw [← hrat2]; ring
      have hpow : (2 * τ) ^ (n + 3) * (1 / (2 * τ)) ^ (n + 1) = 4 * τ ^ 2 := by
        rw [show n + 3 = (n + 1) + 2 by omega, pow_add, mul_assoc, mul_comm ((2 * τ) ^ 2),
          ← mul_assoc, ← mul_pow, mul_one_div_cancel (by positivity), one_pow, one_mul]
        ring
      calc (volume.real (ball y (τ * r)))⁻¹ *
            (4 * D * (2 * τ) ^ (n + 3) *
              ∫ x in ball y (r / 2), ‖∇ hcl x - ξ_avg‖ ^ 2)
          = 4 * D * ((2 * τ) ^ (n + 3) *
              ((volume.real (ball y (τ * r)))⁻¹ * volume.real (ball y (r / 2)))) *
              ((volume.real (ball y (r / 2)))⁻¹ *
                ∫ x in ball y (r / 2), ‖∇ hcl x - ξ_avg‖ ^ 2) := by
              field_simp [hvτ.ne', hv2.ne']
        _ = 4 * D * (4 * τ ^ 2) *
              ((volume.real (ball y (r / 2)))⁻¹ *
                ∫ x in ball y (r / 2), ‖∇ hcl x - ξ_avg‖ ^ 2) := by
              rw [hv, hpow]
        _ = _ := by ring
    have ht2 : (volume.real (ball y (τ * r)))⁻¹ *
          ((4 * D + 2) / lamA ^ 2 * ∫ x in ball y (r / 2), ‖G x‖ ^ 2) =
        ((4 * D + 2) / lamA ^ 2) * (1 / (2 * τ)) ^ (n + 1) *
          ⨍ x in ball y (r / 2), ‖G x‖ ^ 2 := by
      rw [setAverage_eq, smul_eq_mul, ← hrat2]
      field_simp [hvτ.ne', hv2.ne']
    exact hmul.trans_eq (by dsimp only [D]; rw [ht1, ht2])
  have hterm1 : 16 * D * τ ^ 2 *
        (⨍ x in ball y (r / 2), ‖∇ hcl x - ⨍ z in ball y (r / 2), ∇ hcl z‖ ^ 2) ≤
      (1 / 8) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := by
    have h1 : ⨍ x in ball y (r / 2), ‖∇ hcl x - ⨍ z in ball y (r / 2), ∇ hcl z‖ ^ 2 ≤
        ⨍ x in ball y (r / 2), ‖∇ hcl x - ξ₀‖ ^ 2 :=
      setAverage_norm_sub_setAverage_sq_le hr2 (hgrad_c1.continuousOn.mono hclV_Ω) ξ₀
    have h2 : ⨍ x in ball y (r / 2), ‖∇ hcl x - ξ₀‖ ^ 2 ≤
        (2 : ℝ) ^ (n + 1) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := by
      have hcont : ContinuousOn (fun x ↦ ‖∇ hcl x - ξ₀‖ ^ 2) (closedBall y r) :=
        ((hgrad_c1.continuousOn.mono hrΩ).sub continuousOn_const).norm.pow 2
      have hrat := setAverage_ball_le_ratio_mul hr2 (by linarith only [hr]) hcont
        fun _ _ ↦ sq_nonneg _
      rwa [show r / (r / 2) = 2 by field_simp [hr.ne']] at hrat
    calc 16 * D * τ ^ 2 *
          (⨍ x in ball y (r / 2), ‖∇ hcl x - ⨍ z in ball y (r / 2), ∇ hcl z‖ ^ 2)
        ≤ 16 * D * τ ^ 2 * ((2 : ℝ) ^ (n + 1) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = (16 * D * (2 : ℝ) ^ (n + 1) * τ ^ 2) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := by ring
      _ ≤ (1 / 8) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hτ_sq (setAverage_nonneg' fun _ ↦ sq_nonneg _)
  have hG_avg : ⨍ x in ball y (r / 2), ‖G x‖ ^ 2 ≤
      C_lin ^ 2 * (2 : ℝ) ^ (2 - ε) * M ^ (-ε) *
        ⨍ x in ball y (r / 2), ‖∇ hcl x - ξ₀‖ ^ (2 + ε) := by
    have hpt : ∀ x ∈ ball y (r / 2),
        ‖G x‖ ^ 2 ≤ C_lin ^ 2 * (2 : ℝ) ^ (2 - ε) * M ^ (-ε) * ‖∇ hcl x - ξ₀‖ ^ (2 + ε) := by
      intro x hx
      have hxr : x ∈ ball y r := hclV_r (ball_subset_closedBall hx)
      have hlin := w.norm_flux_sub_linear_le hθLo0 hθLo hθHi hc₀ hc₀_le hC₂ hwLo hwHi hμ₂ hM
        hξ₀_ge hξ₀_le (hMbound x hxr)
      have hGx_norm : ‖G x‖ ≤ (C_lin / M) * ‖∇ hcl x - ξ₀‖ ^ 2 := by
        have hneg : w.fluxDeriv ξ₀ (∇ hcl x - ξ₀) - (w.flux (∇ hcl x) - w.flux ξ₀) =
            -(w.flux (∇ hcl x) - w.flux ξ₀ - w.fluxDeriv ξ₀ (∇ hcl x - ξ₀)) := by abel
        dsimp only [G]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμM.le), hneg, norm_neg]
        calc (w.μ (M ^ 2))⁻¹ * ‖w.flux (∇ hcl x) - w.flux ξ₀ - w.fluxDeriv ξ₀ (∇ hcl x - ξ₀)‖
            ≤ (w.μ (M ^ 2))⁻¹ * (C_lin * (w.μ (M ^ 2) / M) * ‖∇ hcl x - ξ₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hlin (by positivity)
          _ = (C_lin / M) * ‖∇ hcl x - ξ₀‖ ^ 2 := by field_simp [hμM.ne']
      have hd_le : ‖∇ hcl x - ξ₀‖ ≤ 2 * M := by
        calc ‖∇ hcl x - ξ₀‖ ≤ ‖∇ hcl x‖ + ‖ξ₀‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hMbound x hxr) hξ₀_le
          _ = 2 * M := by ring
      have h4_le : ‖∇ hcl x - ξ₀‖ ^ 4 ≤
          (2 : ℝ) ^ (2 - ε) * M ^ (2 - ε) * ‖∇ hcl x - ξ₀‖ ^ (2 + ε) := by
        have hpow_split : ‖∇ hcl x - ξ₀‖ ^ 4 =
            ‖∇ hcl x - ξ₀‖ ^ (2 - ε) * ‖∇ hcl x - ξ₀‖ ^ (2 + ε) := by
          by_cases hd0 : ‖∇ hcl x - ξ₀‖ = 0
          · rw [hd0, zero_pow (by norm_num), Real.zero_rpow (by linarith only [hε_le₁]), zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)),
              show (2 - ε) + (2 + ε) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        rw [hpow_split, ← Real.mul_rpow (by positivity) hM.le]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) hd_le (by linarith only [hε_le₁]))
          (Real.rpow_nonneg (norm_nonneg _) _)
      have hM_exp : M ^ (2 - ε) / M ^ 2 = M ^ (-ε) := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_sub hM, Nat.cast_ofNat,
          show 2 - ε - 2 = -ε by ring]
      calc ‖G x‖ ^ 2
          ≤ ((C_lin / M) * ‖∇ hcl x - ξ₀‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGx_norm 2
        _ = (C_lin ^ 2 / M ^ 2) * ‖∇ hcl x - ξ₀‖ ^ 4 := by ring
        _ ≤ (C_lin ^ 2 / M ^ 2) *
              ((2 : ℝ) ^ (2 - ε) * M ^ (2 - ε) * ‖∇ hcl x - ξ₀‖ ^ (2 + ε)) :=
            mul_le_mul_of_nonneg_left h4_le (by positivity)
        _ = C_lin ^ 2 * (2 : ℝ) ^ (2 - ε) * (M ^ (2 - ε) / M ^ 2) *
              ‖∇ hcl x - ξ₀‖ ^ (2 + ε) := by ring
        _ = C_lin ^ 2 * (2 : ℝ) ^ (2 - ε) * M ^ (-ε) * ‖∇ hcl x - ξ₀‖ ^ (2 + ε) := by rw [hM_exp]
    have hintG : IntegrableOn (fun x ↦ ‖G x‖ ^ 2) (ball y (r / 2)) volume :=
      ((hG_cont.norm.pow 2).integrableOn_compact (μ := volume)
        (isCompact_closedBall y (r / 2))).mono_set ball_subset_closedBall
    have hintD : IntegrableOn (fun x ↦ ‖∇ hcl x - ξ₀‖ ^ (2 + ε)) (ball y (r / 2)) volume :=
      ((((hgrad_c1.continuousOn.mono hclV_Ω).sub continuousOn_const).norm.rpow_const
        fun _ _ ↦ Or.inr (by linarith only [hε_pos])).integrableOn_compact (μ := volume)
        (isCompact_closedBall y (r / 2))).mono_set ball_subset_closedBall
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    calc (volume.real (ball y (r / 2)))⁻¹ * ∫ x in ball y (r / 2), ‖G x‖ ^ 2
        ≤ (volume.real (ball y (r / 2)))⁻¹ *
            ∫ x in ball y (r / 2),
              C_lin ^ 2 * (2 : ℝ) ^ (2 - ε) * M ^ (-ε) * ‖∇ hcl x - ξ₀‖ ^ (2 + ε) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on hintG (hintD.const_mul _)
            measurableSet_ball hpt) (by positivity)
      _ = C_lin ^ 2 * (2 : ℝ) ^ (2 - ε) * M ^ (-ε) *
            ((volume.real (ball y (r / 2)))⁻¹ *
              ∫ x in ball y (r / 2), ‖∇ hcl x - ξ₀‖ ^ (2 + ε)) := by
          rw [integral_const_mul]; ring
  have hmeyers := hCM.2 w hwLo hwHi hhcl hh hr hrΩ hM hMbound hξ₀_ge hξ₀_le
  have hE_nn : 0 ≤ ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := setAverage_nonneg' fun _ ↦ sq_nonneg _
  have hE_split : M ^ (-ε) * (⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) ^ ((2 + ε) / 2) ≤
      ηB ^ (ε / 2) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := by
    by_cases hE0 : ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 = 0
    · rw [hE0, Real.zero_rpow (by linarith only [hε_pos]), mul_zero, mul_zero]
    · have hE_pos : 0 < ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 :=
        lt_of_le_of_ne hE_nn (Ne.symm hE0)
      have hpow1 : (⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) ^ ((2 + ε) / 2) =
          (⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) ^ (ε / 2) *
            ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := by
        rw [show (2 + ε) / 2 = ε / 2 + 1 by ring, Real.rpow_add hE_pos, Real.rpow_one]
      have hM_inv : M ^ (-ε) = ((M ^ 2) ^ (ε / 2))⁻¹ := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le, Nat.cast_ofNat,
          show (2 : ℝ) * (ε / 2) = ε by ring, Real.rpow_neg hM.le]
      have hdiv_le : (⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) / M ^ 2 ≤ ηB :=
        (div_le_iff₀ (sq_pos_of_pos hM)).mpr hE_le
      rw [hpow1, ← mul_assoc, hM_inv, inv_mul_eq_div,
        ← Real.div_rpow hE_nn (sq_nonneg M)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (div_nonneg hE_nn (sq_nonneg M)) hdiv_le (by positivity)) hE_nn
  have hterm2 : ((4 * D + 2) / lamA ^ 2) * (1 / (2 * τ)) ^ (n + 1) *
        (⨍ x in ball y (r / 2), ‖G x‖ ^ 2) ≤
      (1 / 8) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := by
    calc ((4 * D + 2) / lamA ^ 2) * (1 / (2 * τ)) ^ (n + 1) *
          (⨍ x in ball y (r / 2), ‖G x‖ ^ 2)
        ≤ ((4 * D + 2) / lamA ^ 2) * (1 / (2 * τ)) ^ (n + 1) *
            (C_lin ^ 2 * (2 : ℝ) ^ (2 - ε) * M ^ (-ε) *
              (C_M * (⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) ^ ((2 + ε) / 2))) :=
          mul_le_mul_of_nonneg_left (hG_avg.trans (mul_le_mul_of_nonneg_left hmeyers
            (by positivity))) (by positivity)
      _ = K_rem * (M ^ (-ε) * (⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) ^ ((2 + ε) / 2)) := by
          dsimp only [K_rem]; ring
      _ ≤ K_rem * (ηB ^ (ε / 2) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hE_split hKrem_pos.le
      _ = (K_rem * ηB ^ (ε / 2)) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := by ring
      _ = (1 / 8) * ⨍ x in ball y r, ‖∇ hcl x - ξ₀‖ ^ 2 := by rw [hηB_pow]
  linarith only [hdiv_cc, hterm1, hterm2]

end CaseBOneStep

/-! ### 3. Case B Geometric Iteration -/

section CaseBIteration

variable {n : ℕ}

/-- **Case B excess decay at all smaller scales.**
When `c₀ M ≤ ‖ξ₀‖ ≤ M`, `‖∇ hcl‖ ≤ M` on `ball y r₀`, and the `L²` excess around `ξ₀` on
`ball y r₀` is at most `ηB M²`, geometric iteration of `exists_caseB_one_step_decay` yields
`⨍_{B_ρ} ‖∇ hcl - (∇ hcl)_{B_ρ}‖² ≤ C_B (ρ / r₀)^β_B M²` for all `0 < ρ ≤ r₀`. -/
theorem exists_caseB_excess_decay {θLo θHi c₀ C₂ : ℝ}
    (hθLo0 : 0 ≤ θLo) (hθLo : θLo < 1) (hθHi : 0 ≤ θHi)
    (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hC₂ : 0 ≤ C₂) :
    ∃ (ηB βB CB : ℝ), 0 < ηB ∧ 0 < βB ∧ 0 < CB ∧
      ∀ (w : RadialEllipticWeight), w.θLo ≤ θLo → w.θHi ≤ θHi →
        (∀ s : ℝ, 0 ≤ s → s ^ 2 * |deriv (deriv w.μ) s| ≤ C₂ * w.μ s) →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
          {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
          {y : EuclideanSpace ℝ (Fin (n + 1))} {r₀ M : ℝ}
          {ξ₀ : EuclideanSpace ℝ (Fin (n + 1))},
          ContDiffOn ℝ 2 hcl (Ω : Set _) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
          0 < r₀ → closedBall y r₀ ⊆ (Ω : Set _) →
          0 < M → (∀ x ∈ ball y r₀, ‖∇ hcl x‖ ≤ M) →
          c₀ * M ≤ ‖ξ₀‖ → ‖ξ₀‖ ≤ M →
          ⨍ x in ball y r₀, ‖∇ hcl x - ξ₀‖ ^ 2 ≤ ηB * M ^ 2 →
          ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ r₀ →
            ⨍ x in ball y ρ, ‖∇ hcl x - ⨍ z in ball y ρ, ∇ hcl z‖ ^ 2 ≤
              CB * (ρ / r₀) ^ βB * M ^ 2 := by
  refine Exists.elim (exists_caseB_one_step_decay (n := n) hθLo0 hθLo hθHi
    (half_pos hc₀) (by linarith only [hc₀_le]) hC₂) fun τ hτ ↦ ?_
  refine Exists.elim hτ fun η₁ h1 ↦ ?_
  have hτ_pos : 0 < τ := h1.1
  have hτ_le : τ ≤ 1 / 4 := h1.2.1
  have hτ_lt1 : τ < 1 := by linarith only [hτ_le]
  have hη₁_pos : 0 < η₁ := h1.2.2.1
  have hstep := h1.2.2.2
  let ηB : ℝ := min η₁ ((c₀ / 4) ^ 2 * τ ^ (n + 1))
  have hηB_pos : 0 < ηB := lt_min hη₁_pos (by positivity)
  have hηB_le₁ : ηB ≤ η₁ := min_le_left _ _
  have hηB_le₂ : ηB ≤ (c₀ / 4) ^ 2 * τ ^ (n + 1) := min_le_right _ _
  have hinv_gt : 1 < 1 / τ := (one_lt_div hτ_pos).mpr hτ_lt1
  have hlog_pos : 0 < Real.log (1 / τ) := Real.log_pos hinv_gt
  let βB : ℝ := Real.log 4 / Real.log (1 / τ)
  have hβB_pos : 0 < βB := div_pos (Real.log_pos (by norm_num)) hlog_pos
  have hτ_pow_βB : τ ^ βB = 1 / 4 := by
    rw [Real.rpow_def_of_pos hτ_pos]
    have hlog_inv : Real.log τ = -Real.log (1 / τ) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlog_inv, show -Real.log (1 / τ) * βB = -Real.log 4 by
      dsimp only [βB]; field_simp [hlog_pos.ne']]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  let CB : ℝ := 4 * (1 / τ) ^ (n + 1) * ηB
  refine ⟨ηB, βB, CB, hηB_pos, hβB_pos, by positivity, ?_⟩
  intro w hwLo hwHi hμ₂ Ω hcl y r₀ M ξ₀ hhcl hh hr₀ hr₀Ω hM hMbound hξ₀_ge hξ₀_le hE₀ ρ hρ hρr₀
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) := contDiffOn_gradient_of_contDiffOn_two hhcl
  let rseq : ℕ → ℝ := fun k ↦ τ ^ k * r₀
  let ξseq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦
    if k = 0 then ξ₀ else ⨍ z in ball y (rseq k), ∇ hcl z
  have hrseq_pos : ∀ k : ℕ, 0 < rseq k := fun k ↦ mul_pos (pow_pos hτ_pos k) hr₀
  have hrseq_le : ∀ k : ℕ, rseq k ≤ r₀ := fun k ↦ by
    dsimp only [rseq]
    calc τ ^ k * r₀ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right (pow_le_one₀ hτ_pos.le hτ_lt1.le) hr₀.le
      _ = r₀ := one_mul r₀
  have hcl_sub : ∀ k : ℕ, closedBall y (rseq k) ⊆ (Ω : Set _) := fun k ↦
    (closedBall_subset_closedBall (hrseq_le k)).trans hr₀Ω
  have hball_sub : ∀ k : ℕ, ball y (rseq k) ⊆ ball y r₀ := fun k ↦ ball_subset_ball (hrseq_le k)
  have hiter : ∀ k : ℕ,
      (⨍ x in ball y (rseq k), ‖∇ hcl x - ξseq k‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k * ηB * M ^ 2) ∧
      ‖ξseq k - ξ₀‖ ≤ (c₀ / 2) * (1 - (1 / 2 : ℝ) ^ k) * M := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa only [rseq, ξseq, pow_zero, one_mul, ↓reduceIte] using hE₀
      · simp only [ξseq, ↓reduceIte, sub_self, norm_zero, pow_zero, mul_zero, zero_mul, le_refl]
    | succ k ih =>
      have hEk : ⨍ x in ball y (rseq k), ‖∇ hcl x - ξseq k‖ ^ 2 ≤ (1 / 4 : ℝ) ^ k * ηB * M ^ 2 :=
        ih.1
      have hdrift_k : ‖ξseq k - ξ₀‖ ≤ (c₀ / 2) * (1 - (1 / 2 : ℝ) ^ k) * M := ih.2
      have hξk_ge : (c₀ / 2) * M ≤ ‖ξseq k‖ := by
        have htri := norm_sub_norm_le ξ₀ (-(ξseq k - ξ₀))
        rw [sub_neg_eq_add, add_sub_cancel, norm_neg] at htri
        have h12_nn : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        have hd_le : ‖ξseq k - ξ₀‖ ≤ (c₀ / 2) * M :=
          hdrift_k.trans (by nlinarith [mul_pos hc₀ hM, h12_nn])
        linarith only [htri, hξ₀_ge, hd_le]
      have hξk_le : ‖ξseq k‖ ≤ M := by
        by_cases hk0 : k = 0
        · simp only [ξseq, hk0, ↓reduceIte]; exact hξ₀_le
        · simp only [ξseq, hk0, ↓reduceIte]
          exact norm_setAverage_le_of_norm_le_const hM.le fun x hx ↦ hMbound x (hball_sub k hx)
      have hEk_le_η₁ : ⨍ x in ball y (rseq k), ‖∇ hcl x - ξseq k‖ ^ 2 ≤ η₁ * M ^ 2 := by
        calc ⨍ x in ball y (rseq k), ‖∇ hcl x - ξseq k‖ ^ 2
            ≤ (1 / 4 : ℝ) ^ k * ηB * M ^ 2 := hEk
          _ ≤ 1 * η₁ * M ^ 2 := by
              have hq1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
              gcongr
          _ = η₁ * M ^ 2 := by ring
      have hrsucc : rseq (k + 1) = τ * rseq k := by dsimp only [rseq]; rw [pow_succ']; ring
      have hξsucc : ξseq (k + 1) = ⨍ z in ball y (τ * rseq k), ∇ hcl z := by
        simp only [ξseq, Nat.succ_ne_zero, ↓reduceIte, hrsucc]
      have hstep_k := hstep w hwLo hwHi hμ₂ hhcl hh (hrseq_pos k) (hcl_sub k) hM
        (fun x hx ↦ hMbound x (hball_sub k hx)) hξk_ge hξk_le hEk_le_η₁
      refine ⟨?_, ?_⟩
      · rw [hrsucc, hξsucc]
        calc ⨍ x in ball y (τ * rseq k), ‖∇ hcl x - ⨍ z in ball y (τ * rseq k), ∇ hcl z‖ ^ 2
            ≤ (1 / 4) * ⨍ x in ball y (rseq k), ‖∇ hcl x - ξseq k‖ ^ 2 := hstep_k
          _ ≤ (1 / 4) * ((1 / 4 : ℝ) ^ k * ηB * M ^ 2) :=
              mul_le_mul_of_nonneg_left hEk (by positivity)
          _ = (1 / 4 : ℝ) ^ (k + 1) * ηB * M ^ 2 := by rw [pow_succ']; ring
      · have hstep_drift_sq :
            ‖ξseq (k + 1) - ξseq k‖ ^ 2 ≤ ((c₀ / 4) * (1 / 2 : ℝ) ^ k * M) ^ 2 := by
          rw [hξsucc]
          have hproj := norm_setAverage_sub_sq_le (mul_pos hτ_pos (hrseq_pos k))
            (hgrad_c1.continuousOn.mono (by rw [← hrsucc]; exact hcl_sub (k + 1))) (ξseq k)
          have hcont_sq : ContinuousOn (fun x ↦ ‖∇ hcl x - ξseq k‖ ^ 2) (closedBall y (rseq k)) :=
            ((hgrad_c1.continuousOn.mono (hcl_sub k)).sub continuousOn_const).norm.pow 2
          have hrat := setAverage_ball_le_ratio_mul (mul_pos hτ_pos (hrseq_pos k))
            (by nlinarith only [hτ_lt1, hrseq_pos k]) hcont_sq fun _ _ ↦ sq_nonneg _
          rw [show rseq k / (τ * rseq k) = 1 / τ by field_simp [(hrseq_pos k).ne', hτ_pos.ne']]
            at hrat
          calc ‖(⨍ z in ball y (τ * rseq k), ∇ hcl z) - ξseq k‖ ^ 2
              ≤ ⨍ x in ball y (τ * rseq k), ‖∇ hcl x - ξseq k‖ ^ 2 := hproj
            _ ≤ (1 / τ) ^ (n + 1) * ⨍ x in ball y (rseq k), ‖∇ hcl x - ξseq k‖ ^ 2 := hrat
            _ ≤ (1 / τ) ^ (n + 1) * ((1 / 4 : ℝ) ^ k * ηB * M ^ 2) :=
                mul_le_mul_of_nonneg_left hEk (by positivity)
            _ ≤ (1 / τ) ^ (n + 1) * ((1 / 4 : ℝ) ^ k * ((c₀ / 4) ^ 2 * τ ^ (n + 1)) * M ^ 2) := by
                gcongr
            _ = ((1 / τ) ^ (n + 1) * τ ^ (n + 1)) * ((1 / 4 : ℝ) ^ k * (c₀ / 4) ^ 2 * M ^ 2) := by
                ring
            _ = ((c₀ / 4) * (1 / 2 : ℝ) ^ k * M) ^ 2 := by
                rw [← mul_pow, one_div_mul_cancel hτ_pos.ne', one_pow, one_mul, mul_pow, mul_pow,
                  ← pow_mul, mul_comm k 2, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
                ring
        have hstep_drift : ‖ξseq (k + 1) - ξseq k‖ ≤ (c₀ / 4) * (1 / 2 : ℝ) ^ k * M := by
          have hrhs_nn : 0 ≤ (c₀ / 4) * (1 / 2 : ℝ) ^ k * M := by positivity
          nlinarith [norm_nonneg (ξseq (k + 1) - ξseq k)]
        calc ‖ξseq (k + 1) - ξ₀‖
            = ‖(ξseq (k + 1) - ξseq k) + (ξseq k - ξ₀)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖ξseq (k + 1) - ξseq k‖ + ‖ξseq k - ξ₀‖ := norm_add_le _ _
          _ ≤ (c₀ / 4) * (1 / 2 : ℝ) ^ k * M + (c₀ / 2) * (1 - (1 / 2 : ℝ) ^ k) * M :=
              add_le_add hstep_drift hdrift_k
          _ = (c₀ / 2) * (1 - (1 / 2 : ℝ) ^ (k + 1)) * M := by rw [pow_succ']; ring
  refine Exists.elim (exists_nat_scale_bracket hτ_pos hτ_lt1 hr₀ hρ hρr₀) fun k hk ↦ ?_
  have hEk := (hiter k).1
  have hρ_le_rk : ρ ≤ rseq k := hk.2
  have hrk_lt : rseq k / ρ ≤ 1 / τ := by
    rw [div_le_div_iff₀ hρ hτ_pos, one_mul]
    have h1 : τ * rseq k < ρ := by dsimp only [rseq]; rw [← mul_assoc, ← pow_succ']; exact hk.1
    linarith only [h1]
  have hproj_ρ := setAverage_norm_sub_setAverage_sq_le hρ
    (hgrad_c1.continuousOn.mono ((closedBall_subset_closedBall hρr₀).trans hr₀Ω)) (ξseq k)
  have hcont_k : ContinuousOn (fun x ↦ ‖∇ hcl x - ξseq k‖ ^ 2) (closedBall y (rseq k)) :=
    ((hgrad_c1.continuousOn.mono (hcl_sub k)).sub continuousOn_const).norm.pow 2
  have hratio_k := setAverage_ball_le_ratio_mul hρ hρ_le_rk hcont_k fun _ _ ↦ sq_nonneg _
  have hpow_decay : (1 / 4 : ℝ) ^ k ≤ 4 * (ρ / r₀) ^ βB := by
    have h1 : (1 / 4 : ℝ) ^ k = (τ ^ k) ^ βB := by
      rw [← hτ_pow_βB, ← Real.rpow_natCast (τ ^ βB) k, ← Real.rpow_mul hτ_pos.le,
        mul_comm βB (k : ℝ), Real.rpow_mul hτ_pos.le, Real.rpow_natCast]
    have h2 : τ ^ k ≤ (1 / τ) * (ρ / r₀) := by
      have hlt : τ * (τ ^ k * r₀) < ρ := by rw [← mul_assoc, ← pow_succ']; exact hk.1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hτ_pos, le_div_iff₀ hr₀]
      nlinarith only [hlt]
    have hinv_pow : (1 / τ) ^ βB = 4 := by
      rw [one_div, Real.inv_rpow hτ_pos.le, hτ_pow_βB]; norm_num
    rw [h1]
    calc (τ ^ k) ^ βB ≤ ((1 / τ) * (ρ / r₀)) ^ βB :=
          Real.rpow_le_rpow (by positivity) h2 hβB_pos.le
      _ = (1 / τ) ^ βB * (ρ / r₀) ^ βB := Real.mul_rpow (by positivity) (by positivity)
      _ = 4 * (ρ / r₀) ^ βB := by rw [hinv_pow]
  calc ⨍ x in ball y ρ, ‖∇ hcl x - ⨍ z in ball y ρ, ∇ hcl z‖ ^ 2
      ≤ ⨍ x in ball y ρ, ‖∇ hcl x - ξseq k‖ ^ 2 := hproj_ρ
    _ ≤ (rseq k / ρ) ^ (n + 1) * ⨍ x in ball y (rseq k), ‖∇ hcl x - ξseq k‖ ^ 2 := hratio_k
    _ ≤ (1 / τ) ^ (n + 1) * ((1 / 4 : ℝ) ^ k * ηB * M ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hrk_lt (n + 1)) hEk
          (setAverage_nonneg' fun _ ↦ sq_nonneg _) (by positivity)
    _ ≤ (1 / τ) ^ (n + 1) * ((4 * (ρ / r₀) ^ βB) * ηB * M ^ 2) := by gcongr
    _ = CB * (ρ / r₀) ^ βB * M ^ 2 := by dsimp only [CB]; ring

end CaseBIteration

/-! ### 4. Combined Case A + Case B Gradient Excess Decay -/

section CombinedDecay

variable {n : ℕ}

/-- **Universal Campanato `L²` gradient excess decay for regularized radial elliptic equations.**
Given uniform structural bounds `0 ≤ θLo < 1`, `0 ≤ θHi`, `0 ≤ C₂`, there exist `β ∈ (0, 1)` and
`C > 0` depending only on `(n, θLo, θHi, C₂)` such that for any `w : RadialEllipticWeight` with
`w.θLo ≤ θLo`, `w.θHi ≤ θHi`, and `s² |w.μ''(s)| ≤ C₂ w.μ(s)`, any `C²` solution `hcl` of
`div(w.flux (∇ hcl)) = 0` on `Ω` with `closedBall y r ⊆ Ω` and `‖∇ hcl‖ ≤ M` on `ball y r`
satisfies `⨍_{B_ρ} ‖∇ hcl - (∇ hcl)_{B_ρ}‖² ≤ C (ρ / r)^β M²` for every `0 < ρ ≤ r`. -/
theorem exists_grad_excess_decay_of_sup_bound {θLo θHi C₂ : ℝ}
    (hθLo0 : 0 ≤ θLo) (hθLo : θLo < 1) (hθHi : 0 ≤ θHi) (hC₂ : 0 ≤ C₂) :
    ∃ (β C : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ (w : RadialEllipticWeight), w.θLo ≤ θLo → w.θHi ≤ θHi →
        (∀ s : ℝ, 0 ≤ s → s ^ 2 * |deriv (deriv w.μ) s| ≤ C₂ * w.μ s) →
        ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
          {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
          {y : EuclideanSpace ℝ (Fin (n + 1))} {r M : ℝ},
          ContDiffOn ℝ 2 hcl (Ω : Set _) →
          (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
          0 < r → closedBall y r ⊆ (Ω : Set _) →
          0 < M → (∀ x ∈ ball y r, ‖∇ hcl x‖ ≤ M) →
          ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ r →
            ⨍ x in ball y ρ, ‖∇ hcl x - ⨍ z in ball y ρ, ∇ hcl z‖ ^ 2 ≤
              C * (ρ / r) ^ β * M ^ 2 := by
  refine Exists.elim (exists_grad_excess_le_of_small_levelSet (n := n) hθLo hθHi) fun c₀ hc₀' ↦ ?_
  refine Exists.elim hc₀' fun C_ex hCex ↦ ?_
  have hc₀_pos : 0 < c₀ := hCex.1
  have hc₀_le : c₀ ≤ 1 / 2 := hCex.2.1
  have hCex_pos : 0 < C_ex := hCex.2.2.1
  have hnotA := hCex.2.2.2
  refine Exists.elim (exists_caseB_excess_decay (n := n) hθLo0 hθLo hθHi hc₀_pos
    (by linarith only [hc₀_le]) hC₂) fun ηB hηB' ↦ ?_
  refine Exists.elim hηB' fun βB hβB' ↦ ?_
  refine Exists.elim hβB' fun CB hCB' ↦ ?_
  have hηB_pos : 0 < ηB := hCB'.1
  have hβB_pos : 0 < βB := hCB'.2.1
  have hCB_pos : 0 < CB := hCB'.2.2.1
  have hcaseB := hCB'.2.2.2
  let δ : ℝ := min (1 / 2) ((ηB / (2 * C_ex)) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_ex : C_ex * (Real.sqrt δ + Real.sqrt δ) ≤ ηB := by
    have hsq : Real.sqrt δ ≤ ηB / (2 * C_ex) := by
      calc Real.sqrt δ ≤ Real.sqrt ((ηB / (2 * C_ex)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = ηB / (2 * C_ex) := Real.sqrt_sq (by positivity)
    calc C_ex * (Real.sqrt δ + Real.sqrt δ)
        ≤ C_ex * (ηB / (2 * C_ex) + ηB / (2 * C_ex)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsq hsq) hCex_pos.le
      _ = ηB := by field_simp [hCex_pos.ne']; ring
  refine Exists.elim (exists_sup_decay_of_energy_levelSet (n := n) (θHi := θHi) hθLo hδ_pos hδ_pos)
    fun γ hγ ↦ ?_
  have hγ_pos : 0 < γ := hγ.1
  have hγ_le : γ ≤ 1 / 2 := hγ.2.1
  have hcaseA := hγ.2.2
  have h1γ_pos : 0 < 1 - γ := by linarith only [hγ_le]
  have h1γ_lt1 : 1 - γ < 1 := by linarith only [hγ_pos]
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let αA : ℝ := Real.log (1 / (1 - γ)) / Real.log 4
  have hαA_pos : 0 < αA := div_pos (Real.log_pos ((one_lt_div h1γ_pos).mpr h1γ_lt1)) hlog4
  let β : ℝ := min (1 / 2) (min (2 * αA) βB)
  have hβ_pos : 0 < β := lt_min (by norm_num) (lt_min (by positivity) hβB_pos)
  have hβ_lt1 : β < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hβ_le_A : β ≤ 2 * αA := (min_le_right _ _).trans (min_le_left _ _)
  have hβ_le_B : β ≤ βB := (min_le_right _ _).trans (min_le_right _ _)
  have h4β_decay : (4 : ℝ) ^ β * (1 - γ) ^ 2 ≤ 1 := by
    have h1 : (4 : ℝ) ^ (2 * αA) * (1 - γ) ^ 2 = 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hexp : Real.log 4 * (2 * αA) = Real.log ((1 / (1 - γ)) ^ 2) := by
        rw [Real.log_pow]; dsimp only [αA]; field_simp [hlog4.ne']; ring
      rw [hexp, Real.exp_log (by positivity), one_div, inv_pow, inv_mul_cancel₀ (by positivity)]
    have h2 : (4 : ℝ) ^ β ≤ (4 : ℝ) ^ (2 * αA) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ_le_A
    calc (4 : ℝ) ^ β * (1 - γ) ^ 2 ≤ (4 : ℝ) ^ (2 * αA) * (1 - γ) ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = 1 := h1
  let C : ℝ := max ((4 : ℝ) ^ β) (CB * (2 : ℝ) ^ βB)
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) β) (le_max_left _ _)
  refine ⟨β, C, hβ_pos, hβ_lt1, hC_pos, ?_⟩
  intro w hwLo hwHi hμ₂ Ω hcl y r M hhcl hh hr hrΩ hM hMbound ρ hρ hρr
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) := contDiffOn_gradient_of_contDiffOn_two hhcl
  have hind : ∀ N : ℕ, ∀ {r' M' ρ' : ℝ},
      0 < r' → closedBall y r' ⊆ (Ω : Set _) → 0 < M' → (∀ x ∈ ball y r', ‖∇ hcl x‖ ≤ M') →
      0 < ρ' → (1 / 4 : ℝ) ^ (N + 1) * r' < ρ' → ρ' ≤ (1 / 4 : ℝ) ^ N * r' →
      ⨍ x in ball y ρ', ‖∇ hcl x - ⨍ z in ball y ρ', ∇ hcl z‖ ^ 2 ≤
        C * (ρ' / r') ^ β * M' ^ 2 := by
    intro N
    induction N with
    | zero =>
      intro r' M' ρ' hr' hr'Ω hM' hM'b hρ' hρ'_lo hρ'_hi
      simp only [zero_add, pow_zero, one_mul, pow_one] at hρ'_lo hρ'_hi
      have h1 : ⨍ x in ball y ρ', ‖∇ hcl x - ⨍ z in ball y ρ', ∇ hcl z‖ ^ 2 ≤ M' ^ 2 :=
        setAverage_norm_sub_sq_le_sq hρ' hM'.le
          (hgrad_c1.continuousOn.mono ((closedBall_subset_closedBall hρ'_hi).trans hr'Ω))
          fun x hx ↦ hM'b x (ball_subset_ball hρ'_hi hx)
      have hrat_ge : (1 / 4 : ℝ) ≤ ρ' / r' := (le_div_iff₀ hr').mpr hρ'_lo.le
      have hC1 : 1 ≤ C * (ρ' / r') ^ β := by
        calc (1 : ℝ) = (4 : ℝ) ^ β * (1 / 4 : ℝ) ^ β := by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.one_rpow]
          _ ≤ C * (ρ' / r') ^ β :=
              mul_le_mul (le_max_left _ _)
                (Real.rpow_le_rpow (by positivity) hrat_ge hβ_pos.le)
                (by positivity) hC_pos.le
      calc ⨍ x in ball y ρ', ‖∇ hcl x - ⨍ z in ball y ρ', ∇ hcl z‖ ^ 2
          ≤ 1 * M' ^ 2 := by simpa only [one_mul] using h1
        _ ≤ (C * (ρ' / r') ^ β) * M' ^ 2 := mul_le_mul_of_nonneg_right hC1 (sq_nonneg M')
    | succ N ih =>
      intro r' M' ρ' hr' hr'Ω hM' hM'b hρ' hρ'_lo hρ'_hi
      rcases le_or_gt (δ * volume.real (ball y (r' / 2)))
          ((volume.restrict (ball y (r' / 2))).real
            {x | 2 * w.energy (∇ hcl x) ≤ (1 - δ) * (2 * w.energy M')}) with hA | hNA
      · have hsup := hcaseA w hwLo hwHi hhcl hh hr' hr'Ω hM' hM'b hA
        have hlo' : (1 / 4 : ℝ) ^ (N + 1) * (r' / 4) < ρ' := by
          have : (1 / 4 : ℝ) ^ (N + 1) * (r' / 4) = (1 / 4 : ℝ) ^ (N + 2) * r' := by
            rw [pow_succ]; ring
          rwa [this]
        have hhi' : ρ' ≤ (1 / 4 : ℝ) ^ N * (r' / 4) := by
          have : (1 / 4 : ℝ) ^ N * (r' / 4) = (1 / 4 : ℝ) ^ (N + 1) * r' := by
            rw [pow_succ]; ring
          rwa [this]
        have hstep := ih (div_pos hr' (by norm_num))
          ((closedBall_subset_closedBall (by linarith only [hr'])).trans hr'Ω)
          (mul_pos h1γ_pos hM') hsup hρ' hlo' hhi'
        have hrat_eq : (ρ' / (r' / 4)) ^ β = (4 : ℝ) ^ β * (ρ' / r') ^ β := by
          rw [show ρ' / (r' / 4) = 4 * (ρ' / r') by field_simp [hr'.ne'],
            Real.mul_rpow (by positivity) (by positivity)]
        rw [hrat_eq, mul_pow] at hstep
        calc ⨍ x in ball y ρ', ‖∇ hcl x - ⨍ z in ball y ρ', ∇ hcl z‖ ^ 2
            ≤ C * ((4 : ℝ) ^ β * (ρ' / r') ^ β) * ((1 - γ) ^ 2 * M' ^ 2) := hstep
          _ = C * (ρ' / r') ^ β * ((4 : ℝ) ^ β * (1 - γ) ^ 2) * M' ^ 2 := by ring
          _ ≤ C * (ρ' / r') ^ β * 1 * M' ^ 2 := by gcongr
          _ = C * (ρ' / r') ^ β * M' ^ 2 := by ring
      · refine Exists.elim (hnotA w hwLo hwHi hhcl hh hr' hr'Ω hM' hM'b
            hδ_pos hδ_le hδ_pos hδ_le hNA.le) fun ξ₀ hξ₀ ↦ ?_
        have hvol2 : 0 < volume.real (ball y (r' / 2)) :=
          measureReal_ball_pos volume y (half_pos hr')
        have hE_half : ⨍ x in ball y (r' / 2), ‖∇ hcl x - ξ₀‖ ^ 2 ≤ ηB * M' ^ 2 := by
          rw [setAverage_eq, smul_eq_mul]
          calc (volume.real (ball y (r' / 2)))⁻¹ * ∫ x in ball y (r' / 2), ‖∇ hcl x - ξ₀‖ ^ 2
              ≤ (volume.real (ball y (r' / 2)))⁻¹ *
                  (C_ex * (Real.sqrt δ + Real.sqrt δ) * M' ^ 2 *
                    volume.real (ball y (r' / 2))) :=
                mul_le_mul_of_nonneg_left hξ₀.2.2 (by positivity)
            _ = C_ex * (Real.sqrt δ + Real.sqrt δ) * M' ^ 2 := by field_simp [hvol2.ne']
            _ ≤ ηB * M' ^ 2 := mul_le_mul_of_nonneg_right hδ_ex (sq_nonneg M')
        have hρ'_le_half : ρ' ≤ r' / 2 := by
          have hq : (1 / 4 : ℝ) ^ (N + 1) ≤ 1 / 4 := by
            rw [pow_succ']
            calc (1 / 4 : ℝ) * (1 / 4) ^ N ≤ (1 / 4) * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num))
                    (by positivity)
              _ = 1 / 4 := mul_one _
          nlinarith only [hρ'_hi, hq, hr']
        have hB := hcaseB w hwLo hwHi hμ₂ hhcl hh (half_pos hr')
          ((closedBall_subset_closedBall (by linarith only [hr'])).trans hr'Ω) hM'
          (fun x hx ↦ hM'b x (ball_subset_ball (by linarith only [hr']) hx))
          hξ₀.1 hξ₀.2.1 hE_half hρ' hρ'_le_half
        have hrat2 : (ρ' / (r' / 2)) ^ βB = (2 : ℝ) ^ βB * (ρ' / r') ^ βB := by
          rw [show ρ' / (r' / 2) = 2 * (ρ' / r') by field_simp [hr'.ne'],
            Real.mul_rpow (by positivity) (by positivity)]
        have hrat_le1 : ρ' / r' ≤ 1 := (div_le_one hr').mpr (by linarith only [hρ'_le_half, hr'])
        have hpow_mono : (ρ' / r') ^ βB ≤ (ρ' / r') ^ β :=
          Real.rpow_le_rpow_of_exponent_ge (div_pos hρ' hr') hrat_le1 hβ_le_B
        rw [hrat2] at hB
        calc ⨍ x in ball y ρ', ‖∇ hcl x - ⨍ z in ball y ρ', ∇ hcl z‖ ^ 2
            ≤ (CB * (2 : ℝ) ^ βB) * (ρ' / r') ^ βB * M' ^ 2 := by linarith only [hB]
          _ ≤ C * (ρ' / r') ^ β * M' ^ 2 := by gcongr; exact le_max_right _ _
  refine Exists.elim (exists_nat_scale_bracket (q := 1 / 4) (by norm_num) (by norm_num)
    hr hρ hρr) fun N hN ↦ ?_
  exact hind N hr hrΩ hM hMbound hρ hN.1 hN.2

end CombinedDecay

end TauCeti.PDE

end
