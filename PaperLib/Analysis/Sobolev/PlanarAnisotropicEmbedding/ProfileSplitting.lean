module

public import PaperLib.Analysis.Sobolev.CompactBesselPotential.Norm
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.BubbleSplitting
public import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.CombinedFunctional
public import PaperLib.Analysis.Variational.SphereMinimax

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.FractionalCompactness
import PaperLib.Analysis.Sobolev.PlanarAnisotropicEmbedding.FractionalLions

/-!
# Palais--Smale Profile Decomposition Modulo Translations for KP-II

Concentration--compactness profile splitting modulo spatial translations for bounded Palais--Smale
sequences on `L²`-spheres of `PlanarKPEnergy` (cf. Willem, *Minimax Theorems*, Chapter 7),
building on `CombinedFunctional`, `BubbleSplitting`, and `FractionalLions`, together with
`PlanarKPEnergy` Lions vanishing specializations, a positive scaling witness, and a
negative-multiplier sharpness counterexample.

## Main declarations

* `PaperLib.PlanarKP.tendsto_eLpNorm_val_zero_of_vanishing`,
  `PaperLib.PlanarKP.tendsto_eLpNorm_val_zero_of_vanishing_iSup`: specialization of the
  fractional Lions vanishing lemma to `PlanarKPEnergy`.
* `PaperLib.PlanarKP.exists_profile_decomposition_of_ps`,
  `PaperLib.PlanarKP.exists_profile_decomposition_of_tangent_ps`: Palais--Smale profile
  decomposition modulo spatial translations on `L²`-spheres under negative multiplier separation
  `lam n ≤ -η < 0`.
* `PaperLib.PlanarKP.exists_pos_besselPotentialNorm_half`,
  `PaperLib.PlanarKP.exists_bounded_translate_not_tendsto_eLpNorm_three`,
  `PaperLib.PlanarKP.exists_kpCombinedFunctional_neg_scaling_deriv`: non-vacuity and sharpness
  witnesses for Lions vanishing and `kpCombinedFunctional`.
* `PaperLib.PlanarKP.exists_bounded_ps_without_neg_multiplier_failing_profile`: sharpness witness
  showing that without negative multiplier separation, scaling to zero frequency produces a bounded
  `L²`-sphere Palais--Smale sequence at zero energy with no finite profile decomposition.

## References

* Claudianor O. Alves, Rui Ding, Chao Ji, *Existence and multiplicity of normalized solutions
  for the generalized Kadomtsev-Petviashvili equation in $\mathbb{R}^2$*, arXiv:2506.04967
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set PlanarKP TauCeti TauCeti.PlanarKPEnergy Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

namespace PaperLib.PlanarKP

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
attribute [local simp] translate_neg_translate translate_translate_neg

/-! ### Section 0: Lions Vanishing Specialization in `PlanarKPEnergy` -/

section PlanarKPLions

/-- **Lions vanishing in `PlanarKPEnergy`**: if `(u n)` is bounded in `PlanarKPEnergy` and
`L⁶(ℝ²)` and vanishes in local `L²` mass on balls of radius `r > 0`, then `u n → 0` strongly
in `L^q(ℝ²)` for every `2 < q < 6`. -/
theorem tendsto_eLpNorm_val_zero_of_vanishing
    {u : ℕ → PlanarKPEnergy} {M : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ M)
    (hu6 : ∀ n, eLpNorm (u n : E₂ → ℝ) 6 volume ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 0 < r)
    (hvan : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : E₂,
      ∫ x in ball z r, (u n x) ^ 2 ≤ ε)
    {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6) :
    Tendsto (fun n ↦ eLpNorm (u n : E₂ → ℝ) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
  have hM2 (n : ℕ) : eLpNorm (u n : E₂ → ℝ) 2 volume ≤ ENNReal.ofReal M := by
    calc eLpNorm (u n : E₂ → ℝ) 2 volume = ‖(u n).val‖ₑ := (Lp.eNorm_def (u n).val).symm
      _ = ENNReal.ofReal ‖(u n).val‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal ‖u n‖ := ENNReal.ofReal_le_ofReal (norm_val_le (u n))
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hu n)
  have hH (n : ℕ) : TemperedDistribution.besselPotentialNorm 2 (1 / 2)
      (fun z : E₂ ↦ ((u n).val z : ℂ)) ≤ ENNReal.ofReal (Real.sqrt 2 * M) := by
    calc TemperedDistribution.besselPotentialNorm 2 (1 / 2)
          (fun z : E₂ ↦ ((u n).val z : ℂ))
        ≤ ENNReal.ofReal (Real.sqrt 2 * ‖u n‖) := besselPotentialNorm_half_val_le (u n)
      _ ≤ ENNReal.ofReal (Real.sqrt 2 * M) := ENNReal.ofReal_le_ofReal (by gcongr; exact hu n)
  exact PaperLib.Analysis.Sobolev.tendsto_eLpNorm_zero_of_bessel_vanishing
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (2 : ℝ) < 6)
    (fun n ↦ Lp.memLp (u n).val) hM2 (by simpa [ENNReal.ofReal_ofNat] using hu6) hH
    hr hvan hq2 hq6

/-- `iSup`-phrased Lions vanishing in `PlanarKPEnergy`. -/
theorem tendsto_eLpNorm_val_zero_of_vanishing_iSup
    {u : ℕ → PlanarKPEnergy} {M : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ M)
    (hu6 : ∀ n, eLpNorm (u n : E₂ → ℝ) 6 volume ≤ ENNReal.ofReal M)
    {r : ℝ} (hr : 0 < r)
    (hvan : Tendsto (fun n ↦ ⨆ z : E₂, ∫ x in ball z r, (u n x) ^ 2) atTop (𝓝 0))
    {q : ℝ} (hq2 : 2 < q) (hq6 : q < 6) :
    Tendsto (fun n ↦ eLpNorm (u n : E₂ → ℝ) (ENNReal.ofReal q) volume) atTop (𝓝 0) :=
  tendsto_eLpNorm_val_zero_of_vanishing hu hu6 hr
    ((PaperLib.Analysis.Sobolev.tendsto_iSup_setIntegral_sq_ball_zero_iff
      (fun n ↦ Lp.memLp (u n).val) r).mp hvan)
    hq2 hq6

end PlanarKPLions

/-! ### Section 1: Profile Decomposition on `L²`-Spheres -/

section ProfileDecomposition

private lemma strong_zero_of_vanishing_ps (c₁ c₂ : ℝ) {q p η : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (hη : 0 < η) {M : ℝ} {r : ℕ → PlanarKPEnergy} (hr_bdd : ∀ n, ‖r n‖ ≤ M)
    (hvan : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : E₂, ∫ x in ball z 1, ((r n).val x) ^ 2 ≤ ε)
    {lam : ℕ → ℝ} (hlam_neg : ∀ n, lam n ≤ -η)
    (hPS : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (r n) -
      lam n • kpValDual (r n)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖r n‖) atTop (𝓝 0) := by
  obtain ⟨C₆, hC₆0, hC₆⟩ := exists_norm_lpSix_le
  let M' : ℝ := max M (C₆ * max M 0)
  have hr6 : ∀ n, eLpNorm ((r n : E₂ → ℝ)) 6 volume ≤ ENNReal.ofReal M' := fun n ↦
    (hC₆ (r n)).trans (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      ((hr_bdd n).trans (le_max_left _ _)) hC₆0.le).trans (le_max_right _ _)))
  have hr_bdd' : ∀ n, ‖r n‖ ≤ M' := fun n ↦ (hr_bdd n).trans (le_max_left _ _)
  have hL_lim : ∀ {s : ℝ} (hs2 : 2 < s) (hs6 : s < 6),
      Tendsto (fun n ↦ ∫ z : E₂, |(r n).val z| ^ s) atTop (𝓝 0) := by
    intro s hs2 hs6; have hs0 : 0 < s := by linarith
    have he := tendsto_eLpNorm_val_zero_of_vanishing hr_bdd' hr6 one_pos hvan hs2 hs6
    simp_rw [show ∀ n, ∫ z : E₂, |(r n).val z| ^ s =
        ((eLpNorm (r n : E₂ → ℝ) (ENNReal.ofReal s) volume).toReal) ^ s from fun n ↦ by
      have hm := memLp_val_of_two_le_le_six hs2.le hs6.le (r n)
      rw [hm.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.2 hs0) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hs0.le, ← one_div]
      have hcon : (∫ z : E₂, ‖(r n : E₂ → ℝ) z‖ ^ s) = ∫ z : E₂, |(r n).val z| ^ s := by
        simp_rw [Real.norm_eq_abs]
      rw [hcon, ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) _),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hs0.ne', Real.rpow_one]]
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
    rw [ENNReal.toReal_zero] at h0
    have h1 := (Real.continuousAt_rpow_const 0 s (Or.inr hs0.le)).tendsto.comp h0
    rw [Real.zero_rpow hs0.ne'] at h1; exact h1
  have hquad_lim : Tendsto (fun n ↦ homoNormSq (r n) - lam n * ‖(r n).val‖ ^ 2) atTop (𝓝 0) := by
    have heval : ∀ n : ℕ, homoNormSq (r n) - lam n * ‖(r n).val‖ ^ 2 =
        ((fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (r n) - lam n • kpValDual (r n)) (r n) +
          c₁ * ∫ z : E₂, |(r n).val z| ^ q) + c₂ * ∫ z : E₂, |(r n).val z| ^ p := fun n ↦ by
      simp only [sub_apply, smul_apply, smul_eq_mul,
        fderiv_kpCombinedFunctional_apply c₁ c₂ hq hqp hp, kpValDual_apply, homoInner_self,
        real_inner_self_eq_norm_sq, kpCombinedNonlin_self_integral_eq c₁ c₂ hq hqp hp]; ring
    have hps_eval : Tendsto (fun n ↦
        (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (r n) - lam n • kpValDual (r n)) (r n))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hPS.mul_const M') (fun _ ↦ norm_nonneg _)
        (fun n ↦ (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
          (hr_bdd' n) (norm_nonneg _)))
    have hsum := (hps_eval.add ((hL_lim hq (hqp.trans_lt hp)).const_mul c₁)).add
      ((hL_lim (hq.trans_le hqp) hp).const_mul c₂)
    have h0 : 0 + c₁ * 0 + c₂ * 0 = 0 := by ring
    rw [h0] at hsum; exact hsum.congr fun n ↦ (heval n).symm
  let m0 : ℝ := min 1 η
  have hm0 : 0 < m0 := lt_min one_pos hη
  have hsq_lim : Tendsto (fun n ↦ ‖r n‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hquad_lim.div_const m0) (fun _ ↦ sq_nonneg _) fun n ↦ by
        rw [le_div_iff₀ hm0, norm_sq_eq_val_add_homoNormSq, add_mul]
        have h1 : ‖(r n).val‖ ^ 2 * m0 ≤ -(lam n * ‖(r n).val‖ ^ 2) := by
          nlinarith [sq_nonneg ‖(r n).val‖, min_le_right 1 η, hlam_neg n]
        have h2 : homoNormSq (r n) * m0 ≤ homoNormSq (r n) := by
          nlinarith [homoNormSq_nonneg (r n), min_le_left 1 η]
        linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

private lemma shift_diverge_of_weak_zero {M : ℝ} {r : ℕ → PlanarKPEnergy} (hr : ∀ n, ‖r n‖ ≤ M)
    {y z : ℕ → E₂} {w : PlanarKPEnergy} (hw0 : w ≠ 0)
    (hy : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (translate (-y n) (r n))) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy w)))
    (hz : Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy (translate (-z n) (r n))) atTop
      (𝓝 (toWeakSpace ℝ PlanarKPEnergy 0))) :
    Tendsto (fun n ↦ ‖y n - z n‖) atTop atTop := by
  by_contra hnot
  have hex : ∃ R : ℝ, ∃ᶠ n in atTop, ‖y n - z n‖ ≤ R := by
    by_contra h; push Not at h
    exact hnot (tendsto_atTop.mpr fun B ↦ (h B).mono fun _ hlt ↦ hlt.le)
  obtain ⟨R, hfreq⟩ := hex
  obtain ⟨φ, hφ, hbd⟩ := extraction_of_frequently_atTop hfreq
  have hR0 : 0 ≤ R := (norm_nonneg (y (φ 0) - z (φ 0))).trans (hbd 0)
  obtain ⟨ξ, _, θ, hθ, hξ⟩ := (isCompact_closedBall (0 : E₂) R).tendsto_subseq
    (fun n ↦ mem_closedBall_zero_iff.mpr (hbd n))
  have h_str : Tendsto (fun n ↦ translate (y (φ (θ n)) - z (φ (θ n))) w) atTop
      (𝓝 (translate ξ w)) := (continuous_translate_left w).tendsto ξ |>.comp hξ
  have h_inn0 : Tendsto (fun n ↦
      ⟪translate (-z (φ (θ n))) (r (φ (θ n))), translate (y (φ (θ n)) - z (φ (θ n))) w⟫_ℝ)
      atTop (𝓝 0) := by
    simp_rw [show ∀ n : ℕ, ⟪translate (-z (φ (θ n))) (r (φ (θ n))),
          translate (y (φ (θ n)) - z (φ (θ n))) w⟫_ℝ =
        ⟪translate (-z (φ (θ n))) (r (φ (θ n))),
          translate (y (φ (θ n)) - z (φ (θ n))) w - translate ξ w⟫_ℝ +
        ⟪translate (-z (φ (θ n))) (r (φ (θ n))), translate ξ w⟫_ℝ from
      fun n ↦ by rw [inner_sub_right]; ring]
    have ht1 : Tendsto (fun n ↦ ⟪translate (-z (φ (θ n))) (r (φ (θ n))),
        translate (y (φ (θ n)) - z (φ (θ n))) w - translate ξ w⟫_ℝ) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h_str).const_mul (max M 0))
        (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            (by rw [norm_translate]; exact (hr _).trans (le_max_left _ _)) (norm_nonneg _))
    have ht2 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      (hz.comp (hφ.comp hθ).tendsto_atTop))
      (InnerProductSpace.toDual ℝ PlanarKPEnergy (translate ξ w))
    simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply, map_zero] at ht2
    simpa only [real_inner_comm, add_zero] using ht1.add (ht2.congr fun n ↦ real_inner_comm _ _)
  have h_inn_pos : Tendsto (fun n ↦
      ⟪translate (-z (φ (θ n))) (r (φ (θ n))), translate (y (φ (θ n)) - z (φ (θ n))) w⟫_ℝ)
      atTop (𝓝 (‖w‖ ^ 2)) := by
    simp_rw [show ∀ n : ℕ, ⟪translate (-z (φ (θ n))) (r (φ (θ n))),
          translate (y (φ (θ n)) - z (φ (θ n))) w⟫_ℝ =
        ⟪translate (-y (φ (θ n))) (r (φ (θ n))), w⟫_ℝ from fun n ↦ by
      rw [inner_translate_left, neg_neg, ← translate_add, add_sub_cancel,
        ← inner_translate_translate (-y (φ (θ n))) (r (φ (θ n))) (translate (y (φ (θ n))) w),
        translate_neg_translate]]
    have ht := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      (hy.comp (hφ.comp hθ).tendsto_atTop)) (InnerProductSpace.toDual ℝ PlanarKPEnergy w)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
      real_inner_self_eq_norm_sq, real_inner_comm w] using ht
  exact (sq_pos_of_pos (norm_pos_iff.mpr hw0)).ne' (tendsto_nhds_unique h_inn_pos h_inn0)

private lemma exists_subseq_kp_compact {M : ℝ} (r : ℕ → PlanarKPEnergy) (hr : ∀ n, ‖r n‖ ≤ M) :
    ∃ (w : PlanarKPEnergy) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ PlanarKPEnergy (r (φ k))) atTop
        (𝓝 (toWeakSpace ℝ PlanarKPEnergy w)) ∧
      (∀ K : Set E₂, MeasurableSet K → Bornology.IsBounded K →
        ∀ s : ℝ≥0∞, 1 ≤ s → s < 6 →
          Tendsto (fun k ↦ eLpNorm ((r (φ k) : E₂ → ℝ) - (w : E₂ → ℝ)) s
            (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ᵐ z ∂(volume : Measure E₂), Tendsto (fun k ↦ r (φ k) z) atTop (𝓝 (w z))) := by
  obtain ⟨C₆, hC₆0, hC₆⟩ := exists_norm_lpSix_le
  have hM0 : 0 ≤ M := (norm_nonneg (r 0)).trans (hr 0)
  obtain ⟨w, φ, hφ, hw, hloc, hae, -⟩ := exists_subseq_tendsto_lp_restrict_of_mem_bounded
    ENNReal.ofReal_ne_top r hr fun n ↦
      (hC₆ (r n)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hr n) hC₆0.le))
  exact ⟨w, φ, hφ, hw, hloc, hae⟩

private lemma remainder_bdd_of_norm_split {m : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (w : Fin m → PlanarKPEnergy) {u r : PlanarKPEnergy} (hu : ‖u‖ ≤ M)
    (hsplit : |‖r‖ ^ 2 + ∑ j : Fin m, ‖w j‖ ^ 2 - ‖u‖ ^ 2| < 1) : ‖r‖ ≤ M + 1 := by
  have hle := (le_abs_self _).trans hsplit.le
  have hsum_nn : 0 ≤ ∑ j : Fin m, ‖w j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hu2 : ‖u‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg u]
  have hsq : ‖r‖ ^ 2 ≤ (M + 1) ^ 2 := by nlinarith
  nlinarith [norm_nonneg r]

private lemma exists_profile_from_stage (c₁ c₂ : ℝ) {q p η M δ : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) (hη : 0 < η) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hδ_lb : ∀ {w : PlanarKPEnergy} {lam₀ : ℝ}, lam₀ ≤ -η → w ≠ 0 →
      (∀ ψ : PlanarKPEnergy, homoInner w ψ - lam₀ * ⟪w.val, ψ.val⟫_ℝ -
        ∫ z : E₂, kpCombinedNonlin c₁ c₂ q p (w.val z) * ψ.val z = 0) → δ ≤ ‖w‖)
    {u : ℕ → PlanarKPEnergy} (hu_bdd : ∀ n, ‖u n‖ ≤ M) {lam : ℕ → ℝ} {lam₀ : ℝ}
    (hlam₀ : lam₀ ≤ -η) {a c : ℝ} (hu_sphere : ∀ n, ‖(u n).val‖ = a)
    (hJ_lim : Tendsto (fun n ↦ kpCombinedFunctional c₁ c₂ q p (u n)) atTop (𝓝 c))
    (K : ℕ) (hK : M ^ 2 < (K : ℝ) * δ ^ 2) :
    ∀ (k m : ℕ), m + k = K →
      ∀ (w : Fin m → PlanarKPEnergy) (z : Fin m → ℕ → E₂) (φ : ℕ → ℕ),
        StrictMono φ → Tendsto (fun n ↦ lam (φ n)) atTop (𝓝 lam₀) →
        (∀ n, lam (φ n) ≤ -η) →
        (∀ j : Fin m, w j ≠ 0 ∧ δ ≤ ‖w j‖ ∧ ∀ ψ : PlanarKPEnergy,
          homoInner (w j) ψ - lam₀ * ⟪(w j).val, ψ.val⟫_ℝ -
            ∫ y : E₂, kpCombinedNonlin c₁ c₂ q p ((w j).val y) * ψ.val y = 0) →
        (∀ i j : Fin m, i ≠ j → Tendsto (fun n ↦ ‖z i n - z j n‖) atTop atTop) →
        ((∀ j : Fin m, Tendsto (fun n ↦ toWeakSpace ℝ PlanarKPEnergy
            (translate (-z j n) (u (φ n) - ∑ l : Fin m, translate (z l n) (w l))))
            atTop (𝓝 (toWeakSpace ℝ PlanarKPEnergy 0))) ∧
         Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p)
             (u (φ n) - ∑ l : Fin m, translate (z l n) (w l)) -
           lam (φ n) • kpValDual (u (φ n) - ∑ l : Fin m, translate (z l n) (w l))‖) atTop (𝓝 0) ∧
         Tendsto (fun n ↦ ‖u (φ n) - ∑ l : Fin m, translate (z l n) (w l)‖ ^ 2 +
           ∑ j : Fin m, ‖w j‖ ^ 2 - ‖u (φ n)‖ ^ 2) atTop (𝓝 0) ∧
         Tendsto (fun n ↦ ‖(u (φ n) - ∑ l : Fin m, translate (z l n) (w l)).val‖ ^ 2 +
           ∑ j : Fin m, ‖(w j).val‖ ^ 2 - ‖(u (φ n)).val‖ ^ 2) atTop (𝓝 0) ∧
         Tendsto (fun n ↦ kpCombinedFunctional c₁ c₂ q p
             (u (φ n) - ∑ l : Fin m, translate (z l n) (w l)) +
           ∑ j : Fin m, kpCombinedFunctional c₁ c₂ q p (w j) -
           kpCombinedFunctional c₁ c₂ q p (u (φ n))) atTop (𝓝 0)) →
      ∃ (N : ℕ) (w' : Fin N → PlanarKPEnergy) (z' : Fin N → ℕ → E₂) (φ' : ℕ → ℕ),
        StrictMono φ' ∧ Tendsto (fun n ↦ lam (φ' n)) atTop (𝓝 lam₀) ∧
        (∀ j : Fin N, w' j ≠ 0) ∧
        (∀ j : Fin N, ∀ v : PlanarKPEnergy, homoInner (w' j) v - lam₀ * ⟪(w' j).val, v.val⟫_ℝ -
          ∫ y : E₂, kpCombinedNonlin c₁ c₂ q p ((w' j).val y) * v.val y = 0) ∧
        (∀ i j : Fin N, i ≠ j → Tendsto (fun n ↦ ‖z' i n - z' j n‖) atTop atTop) ∧
        Tendsto (fun n ↦ ‖u (φ' n) - ∑ j : Fin N, translate (z' j n) (w' j)‖) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ‖u (φ' n)‖ ^ 2 - ∑ j : Fin N, ‖w' j‖ ^ 2) atTop (𝓝 0) ∧
        (∑ j : Fin N, ‖(w' j).val‖ ^ 2 = a ^ 2) ∧
        (∑ j : Fin N, kpCombinedFunctional c₁ c₂ q p (w' j) = c) := by
  intro k; induction k with
  | zero =>
    rintro m hm w z φ hφ hlam hlam_n hw hsep ⟨-, -, hnorm_sp, -, -⟩
    have hK_eq : m = K := by omega
    have hsum_le : ∑ j : Fin m, ‖w j‖ ^ 2 ≤ M ^ 2 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := eventually_atTop.mp (hnorm_sp.eventually (Metric.ball_mem_nhds 0 hε))
      have h1 : ‖u (φ n)‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (u (φ n)), hu_bdd (φ n)]
      have h2 := (le_abs_self _).trans (by
        have h := hn n le_rfl; rw [Real.dist_eq, sub_zero] at h; exact h.le)
      linarith [sq_nonneg ‖u (φ n) - ∑ j : Fin m, translate (z j n) (w j)‖]
    have hδ_sum : (K : ℝ) * δ ^ 2 ≤ ∑ j : Fin m, ‖w j‖ ^ 2 := by
      calc (K : ℝ) * δ ^ 2 = ∑ _j : Fin m, δ ^ 2 := by
            simp [hK_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∑ j : Fin m, ‖w j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by nlinarith [hδ.le, (hw j).2.1]
    linarith
  | succ k ih =>
    rintro m hm w z φ hφ hlam hlam_n hw hsep ⟨hweak_j, hPS_r, hnorm_sp, hval_sp, hJ_sp⟩
    let r : ℕ → PlanarKPEnergy := fun n ↦ u (φ n) - ∑ j : Fin m, translate (z j n) (w j)
    by_cases hvan : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y : E₂, ∫ x in ball y 1, ((r n).val x) ^ 2 ≤ ε
    · obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hnorm_sp.eventually (Metric.ball_mem_nhds 0 one_pos))
      let r_sh : ℕ → PlanarKPEnergy := fun n ↦ r (n + k₀)
      have hr_sh_bdd : ∀ n, ‖r_sh n‖ ≤ M + 1 := fun n ↦ by
        have h1 := hk₀ (n + k₀) (Nat.le_add_left _ _)
        rw [Real.dist_eq, sub_zero] at h1
        exact remainder_bdd_of_norm_split hM w (hu_bdd (φ (n + k₀))) h1
      have hvan_sh : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y : E₂,
          ∫ x in ball y 1, ((r_sh n).val x) ^ 2 ≤ ε := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hvan ε hε
        exact ⟨N, fun n hn y ↦ hN (n + k₀) (hn.trans (Nat.le_add_right _ _)) y⟩
      have hr0 : Tendsto (fun n ↦ ‖r n‖) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat k₀).1 (strong_zero_of_vanishing_ps c₁ c₂ hq hqp hp hη hr_sh_bdd
          hvan_sh (fun n ↦ hlam_n (n + k₀)) (hPS_r.comp (tendsto_add_atTop_nat k₀)))
      have hr_sq0 : Tendsto (fun n ↦ ‖r n‖ ^ 2) atTop (𝓝 0) := by simpa using hr0.pow 2
      have hr_val0 : Tendsto (fun n ↦ ‖(r n).val‖ ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_sq0 (fun _ ↦ sq_nonneg _)
          fun n ↦ by
            have hv := norm_val_le (r n)
            nlinarith [norm_nonneg (r n).val, norm_nonneg (r n)]
      have hJ_r0 : Tendsto (fun n ↦ kpCombinedFunctional c₁ c₂ q p (r n)) atTop (𝓝 0) := by
        have hc0 := (contDiff_kpCombinedFunctional c₁ c₂ hq hqp hp).continuous.tendsto 0
        rw [kpCombinedFunctional_zero] at hc0
        exact hc0.comp (tendsto_zero_iff_norm_tendsto_zero.mpr hr0)
      have hns := (hnorm_sp.sub hr_sq0).neg
      rw [sub_self, neg_zero] at hns
      refine ⟨m, w, z, φ, hφ, hlam, fun j ↦ (hw j).1, fun j ↦ (hw j).2.2, hsep, hr0,
        hns.congr fun n ↦ by dsimp only [r]; ring, ?_, ?_⟩
      · have hconst := (hval_sp.sub hr_val0).add (tendsto_const_nhds (x := a ^ 2))
        rw [sub_self, zero_add] at hconst
        exact tendsto_nhds_unique tendsto_const_nhds (hconst.congr fun n ↦ by
          dsimp only [r]; rw [hu_sphere]; ring)
      · have hconst := (hJ_sp.sub hJ_r0).add (hJ_lim.comp hφ.tendsto_atTop)
        rw [sub_self, zero_add] at hconst
        exact tendsto_nhds_unique tendsto_const_nhds (hconst.congr fun n ↦ by
          dsimp only [r, Function.comp_def]; ring)
    · push Not at hvan
      obtain ⟨ε₀, hε₀, hfreq_nv⟩ := hvan
      choose next_n hnext_ge next_y hnext_int using hfreq_nv
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hnorm_sp.eventually (Metric.ball_mem_nhds 0 one_pos))
      let ψ₀ : ℕ → ℕ := Nat.rec (next_n k₀) (fun _ prev ↦ next_n (prev + 1))
      have hψ₀_mono : StrictMono ψ₀ := strictMono_nat_of_lt_succ fun n ↦
        Nat.lt_of_succ_le (hnext_ge (ψ₀ n + 1))
      have hψ₀_ge : ∀ n, k₀ ≤ ψ₀ n := fun n ↦ by
        induction n with
        | zero => exact hnext_ge k₀
        | succ n ih => exact ih.trans (Nat.le_of_lt (hψ₀_mono (Nat.lt_succ_self n)))
      let y₀ : ℕ → E₂ := fun n ↦ next_y (if n = 0 then k₀ else ψ₀ (n - 1) + 1)
      have hy₀_int : ∀ n, ε₀ < ∫ x in ball (y₀ n) 1, ((r (ψ₀ n)).val x) ^ 2 := fun n ↦ by
        cases n with | zero => exact hnext_int k₀ | succ n => exact hnext_int (ψ₀ n + 1)
      let v₀ : ℕ → PlanarKPEnergy := fun n ↦ translate (-y₀ n) (r (ψ₀ n))
      have hv₀_bdd : ∀ n, ‖v₀ n‖ ≤ M + 1 := fun n ↦ by
        rw [norm_translate]
        have h1 := hk₀ (ψ₀ n) (hψ₀_ge n); rw [Real.dist_eq, sub_zero] at h1
        exact remainder_bdd_of_norm_split hM w (hu_bdd (φ (ψ₀ n))) h1
      obtain ⟨w_new, θ, hθ, hw_weak, hw_loc, hw_ae⟩ := exists_subseq_kp_compact v₀ hv₀_bdd
      let ψ : ℕ → ℕ := fun n ↦ ψ₀ (θ n)
      have hψ_mono : StrictMono ψ := hψ₀_mono.comp hθ
      let z_new : ℕ → E₂ := fun n ↦ y₀ (θ n)
      let v : ℕ → PlanarKPEnergy := fun n ↦ v₀ (θ n)
      have hv_PS : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) -
          lam (φ (ψ n)) • kpValDual (v n)‖) atTop (𝓝 0) := by
        simp_rw [show ∀ n, ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (v n) -
              lam (φ (ψ n)) • kpValDual (v n)‖ =
            ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (r (ψ n)) -
              lam (φ (ψ n)) • kpValDual (r (ψ n))‖ from fun n ↦
          norm_fderiv_sub_kpValDual_translate c₁ c₂ hq hqp hp (-z_new n) (r (ψ n)) _]
        exact hPS_r.comp hψ_mono.tendsto_atTop
      have hlam_sub := hlam.comp hψ_mono.tendsto_atTop
      have hv_loc2 : ∀ K' : Set E₂, MeasurableSet K' → Bornology.IsBounded K' →
          Tendsto (fun n ↦ eLpNorm ((v n : E₂ → ℝ) - (w_new : E₂ → ℝ)) (ENNReal.ofReal q)
            (volume.restrict K')) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ eLpNorm ((v n : E₂ → ℝ) - (w_new : E₂ → ℝ)) (ENNReal.ofReal p)
            (volume.restrict K')) atTop (𝓝 0) := fun K' hKm hKb ↦
        ⟨hw_loc K' hKm hKb (ENNReal.ofReal q) (ENNReal.one_le_ofReal.mpr (by linarith))
            (by rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 from by norm_num]
                exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (hqp.trans_lt hp)),
         hw_loc K' hKm hKb (ENNReal.ofReal p) (ENNReal.one_le_ofReal.mpr (by linarith))
            (by rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 from by norm_num]
                exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hp)⟩
      have hpde_new := weak_limit_pde c₁ c₂ hq hqp hp (fun n ↦ hv₀_bdd (θ n)) hw_weak hv_loc2
        hlam_sub hv_PS
      have hw_new_ne0 : w_new ≠ 0 := by
        intro hw0
        have heq_ball : ∀ n : ℕ, ∫ x in ball (0 : E₂) 1, ((v n).val x) ^ 2 =
            ∫ x in ball (z_new n) 1, ((r (ψ n)).val x) ^ 2 := fun n ↦ by
          have hae : (fun x : E₂ ↦ ((v n).val x) ^ 2) =ᵐ[volume]
              fun x ↦ ((r (ψ n)).val (x + z_new n)) ^ 2 :=
            (translate_val_ae (-z_new n) (r (ψ n))).mono fun x hx ↦ by
              change ((translate (-z_new n) (r (ψ n))).val x) ^ 2 = _
              dsimp only at hx; rw [hx, sub_neg_eq_add]
          rw [setIntegral_congr_ae measurableSet_ball (hae.mono fun x hx _ ↦ hx)]
          have hpre : (fun x : E₂ ↦ x + z_new n) '' ball (0 : E₂) 1 =
              ball (z_new n) 1 := by ext x; simp [mem_ball, dist_eq_norm, add_comm]
          have hmp := (measurePreserving_add_right (volume : Measure E₂)
            (z_new n)).setIntegral_image_emb
            (MeasurableEquiv.addRight (z_new n)).measurableEmbedding
            (fun x : E₂ ↦ ((r (ψ n)).val x) ^ 2) (ball (0 : E₂) 1)
          rw [hpre] at hmp; exact hmp.symm
        have hl2_ball := tendsto_integral_rpow_restrict_of_tendsto_eLpNorm (r := 2) le_rfl
          (by norm_num) (hw_loc (ball 0 1) measurableSet_ball isBounded_ball (ENNReal.ofReal 2)
            (ENNReal.one_le_ofReal.mpr (by norm_num)) (by
              rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 from by norm_num]
              exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)))
        have hl2_ball' : Tendsto (fun n ↦ (∫ x in ball (0 : E₂) 1,
            |(v n).val x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) atTop (𝓝 0) :=
          hl2_ball.congr fun n ↦ by
            congr 1; refine setIntegral_congr_ae measurableSet_ball ?_
            exact (Lp.coeFn_zero ℝ 2 (volume : Measure E₂)).mono fun x hx _ ↦ by
              change |(v n).val x - w_new.val x| ^ (2 : ℝ) = _
              rw [hw0, val_zero, hx, Pi.zero_apply, sub_zero]
        have hl2_sq : Tendsto (fun n ↦ ∫ x in ball (0 : E₂) 1, ((v n).val x) ^ 2) atTop (𝓝 0) :=
          (by simpa using hl2_ball'.pow 2 : Tendsto (fun n ↦
              ((∫ x in ball (0 : E₂) 1, |(v n).val x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2)
              atTop (𝓝 0)).congr fun n ↦ by
            have hnn : 0 ≤ ∫ x in ball (0 : E₂) 1, ((v n).val x) ^ 2 :=
              setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by simpa [sq_abs] using hnn)]
            norm_num
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hl2_sq.eventually (gt_mem_nhds hε₀))
        have h2 := hN N le_rfl; rw [heq_ball N] at h2; linarith [hy₀_int (θ N)]
      have hδ_new := hδ_lb hlam₀ hw_new_ne0 hpde_new
      obtain ⟨hrn_weak, hrn_sq, hrn_val, -, hrn_J, hrn_PS⟩ :=
        brezisLieb_single_bubble_split c₁ c₂ hq hqp hp (fun n ↦ hv₀_bdd (θ n)) hw_weak hv_loc2
          hw_ae hlam_sub hv_PS hpde_new
      have hsep_new_j : ∀ j : Fin m, Tendsto (fun n ↦ ‖z_new n - z j (ψ n)‖) atTop atTop :=
        fun j ↦ shift_diverge_of_weak_zero
          (fun n ↦ by rw [← norm_translate (-z_new n)]; exact hv₀_bdd (θ n))
          hw_new_ne0 hw_weak ((hweak_j j).comp hψ_mono.tendsto_atTop)
      let w' : Fin (m + 1) → PlanarKPEnergy := Fin.snoc w w_new
      let z' : Fin (m + 1) → ℕ → E₂ := Fin.snoc (fun j n ↦ z j (ψ n)) z_new
      let φ' : ℕ → ℕ := fun n ↦ φ (ψ n)
      have hsep' :
          ∀ i j : Fin (m + 1), i ≠ j → Tendsto (fun n ↦ ‖z' i n - z' j n‖) atTop atTop := by
        refine Fin.lastCases ?_ ?_
        · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j0 _ ↦ ?_)
          simp only [z', Fin.snoc_last, Fin.snoc_castSucc]; exact hsep_new_j j0
        · intro i0
          refine Fin.lastCases (fun _ ↦ ?_) (fun j0 hij ↦ ?_)
          · simp only [z', Fin.snoc_castSucc, Fin.snoc_last]
            simpa only [norm_sub_rev] using hsep_new_j i0
          · simp only [z', Fin.snoc_castSucc]
            exact (hsep i0 j0 fun h ↦ hij (congrArg Fin.castSucc h)).comp hψ_mono.tendsto_atTop
      have hr'_eq2 : ∀ n, u (φ' n) - ∑ j : Fin (m + 1), translate (z' j n) (w' j) =
          r (ψ n) - translate (z_new n) w_new := fun n ↦ by
        rw [Fin.sum_univ_castSucc]; simp only [w', z', Fin.snoc_castSucc, Fin.snoc_last, φ']
        dsimp only [r]; abel
      have hr'_eq : ∀ n, u (φ' n) - ∑ j : Fin (m + 1), translate (z' j n) (w' j) =
          translate (z_new n) (v n - w_new) := fun n ↦ by
        rw [hr'_eq2, map_sub, translate_translate_neg]
      refine ih (m + 1) (by omega) w' z' φ' (hφ.comp hψ_mono) hlam_sub
        (fun n ↦ hlam_n (ψ n))
        (Fin.lastCases (by simpa [w'] using And.intro hw_new_ne0 ⟨hδ_new, hpde_new⟩)
          fun j ↦ by simpa [w'] using hw j)
        hsep' ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine Fin.lastCases ?_ fun j ↦ ?_
        · simp_rw [hr'_eq]; simpa [z', translate_neg_translate] using hrn_weak
        · simp_rw [show ∀ n, translate (-z' j.castSucc n)
              (u (φ' n) - ∑ l : Fin (m + 1), translate (z' l n) (w' l)) =
              translate (-z j (ψ n)) (r (ψ n)) - translate (z_new n - z j (ψ n)) w_new from
            fun n ↦ by
              rw [hr'_eq2, map_sub, ← translate_add]
              simp only [z', Fin.snoc_castSucc, sub_eq_add_neg, add_comm]]
          have hw1 := (hweak_j j).comp hψ_mono.tendsto_atTop
          have hw2 := tendsto_toWeakSpace_translate_zero (hsep_new_j j) w_new
          refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ ?_
          have hsub := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw1) f).sub
            ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw2) f)
          rw [map_zero, sub_self] at hsub; rw [map_zero]
          exact hsub.congr fun n ↦ by simp only [r, map_sub]
      · simp_rw [hr'_eq, norm_fderiv_sub_kpValDual_translate c₁ c₂ hq hqp hp]; exact hrn_PS
      · have hcomb := hrn_sq.add (hnorm_sp.comp hψ_mono.tendsto_atTop)
        rw [add_zero] at hcomb
        refine hcomb.congr fun n ↦ ?_
        rw [hr'_eq, norm_translate (z_new n), Fin.sum_univ_castSucc]
        simp only [w', Fin.snoc_castSucc, Fin.snoc_last, φ']
        have hvn : ‖v₀ (θ n)‖ = ‖r (ψ n)‖ := norm_translate (-z_new n) (r (ψ n))
        rw [hvn]; dsimp only [r, v, z_new, ψ, Function.comp_apply]; ring
      · have hcomb := hrn_val.add (hval_sp.comp hψ_mono.tendsto_atTop)
        rw [add_zero] at hcomb
        refine hcomb.congr fun n ↦ ?_
        rw [hr'_eq, norm_val_translate (z_new n), Fin.sum_univ_castSucc]
        simp only [w', Fin.snoc_castSucc, Fin.snoc_last, φ']
        have hvn : ‖(v₀ (θ n)).val‖ = ‖(r (ψ n)).val‖ :=
          norm_val_translate (-z_new n) (r (ψ n))
        rw [hvn]; dsimp only [r, v, z_new, ψ, Function.comp_apply]; ring
      · have hcomb := hrn_J.add (hJ_sp.comp hψ_mono.tendsto_atTop)
        rw [add_zero] at hcomb
        refine hcomb.congr fun n ↦ ?_
        rw [hr'_eq, kpCombinedFunctional_translate c₁ c₂ q p (z_new n), Fin.sum_univ_castSucc]
        simp only [w', Fin.snoc_castSucc, Fin.snoc_last, φ']
        have hvn : kpCombinedFunctional c₁ c₂ q p (v₀ (θ n)) =
            kpCombinedFunctional c₁ c₂ q p (r (ψ n)) :=
          kpCombinedFunctional_translate c₁ c₂ q p (-z_new n) (r (ψ n))
        rw [hvn]; dsimp only [r, v, z_new, ψ, Function.comp_apply]; ring

/-- **Palais--Smale profile decomposition modulo translations on `L²`-spheres**: for
`2 < q ≤ p < 6`, `a > 0`, and `η > 0`, every bounded Palais--Smale sequence `(u n)` on the `L²`
sphere `‖(u n).val‖ = a` with `kpCombinedFunctional c₁ c₂ q p (u n) → c` and Lagrange
multipliers eventually bounded above by `-η < 0` admits a subsequence decomposing into finitely many
(`1 ≤ N`) nonzero critical profiles `w j` with diverging translation centers `‖z i n - z j n‖ → ∞`
(`i ≠ j`), strong remainder vanishing, and norm/`L²`-mass/energy additivity. -/
theorem exists_profile_decomposition_of_ps (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q) (hqp : q ≤ p)
    (hp : p < 6) {a c η : ℝ} (ha : 0 < a) (hη : 0 < η) {u : ℕ → PlanarKPEnergy}
    (hu_sphere : ∀ n, ‖(u n).val‖ = a) (hu_bdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hJ_lim : Tendsto (fun n ↦ kpCombinedFunctional c₁ c₂ q p (u n)) atTop (𝓝 c))
    {lam : ℕ → ℝ} (hlam_neg : ∀ᶠ n in atTop, lam n ≤ -η)
    (hPS : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) -
      lam n • ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
        (u n).val : _ →L[ℝ] ℝ).comp valCLM)‖) atTop (𝓝 0)) :
    ∃ (N : ℕ) (w : Fin N → PlanarKPEnergy) (z : Fin N → ℕ → E₂) (φ : ℕ → ℕ) (lam₀ : ℝ),
      StrictMono φ ∧ 0 < N ∧ lam₀ ≤ -η ∧
      Tendsto (fun n ↦ lam (φ n)) atTop (𝓝 lam₀) ∧
      (∀ j : Fin N, w j ≠ 0) ∧
      (∀ j : Fin N, ∀ v : PlanarKPEnergy,
        homoInner (w j) v - lam₀ * ⟪(w j).val, v.val⟫_ℝ -
          ∫ y : E₂, kpCombinedNonlin c₁ c₂ q p ((w j).val y) * v.val y = 0) ∧
      (∀ i j : Fin N, i ≠ j → Tendsto (fun n ↦ ‖z i n - z j n‖) atTop atTop) ∧
      Tendsto (fun n ↦ ‖u (φ n) - ∑ j : Fin N, translate (z j n) (w j)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖u (φ n)‖ ^ 2 - ∑ j : Fin N, ‖w j‖ ^ 2) atTop (𝓝 0) ∧
      (∑ j : Fin N, ‖(w j).val‖ ^ 2 = a ^ 2) ∧
      (∑ j : Fin N, kpCombinedFunctional c₁ c₂ q p (w j) = c) := by
  obtain ⟨M, hu_M⟩ := hu_bdd
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hu_M 0)
  have hPS' : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) -
      lam n • kpValDual (u n)‖) atTop (𝓝 0) := by
    simpa only [kpValDual_def] using hPS
  obtain ⟨B, -, hlam_bdd⟩ := ps_multiplier_bdd c₁ c₂ hq hqp hp ha hu_sphere hu_M hPS'
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlam_neg.and hlam_bdd)
  have hmem : ∀ n : ℕ, lam (n + n₀) ∈ Icc (-B) (-η) := fun n ↦
    ⟨(abs_le.mp (hn₀ (n + n₀) (Nat.le_add_left _ _)).2).1,
      (hn₀ (n + n₀) (Nat.le_add_left _ _)).1⟩
  obtain ⟨lam₀, hlam₀_mem, θ₀, hθ₀, hlam₀_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  let φ₀ : ℕ → ℕ := fun n ↦ θ₀ n + n₀
  have hφ₀ : StrictMono φ₀ := fun _ _ h ↦ Nat.add_lt_add_right (hθ₀ h) n₀
  obtain ⟨δ, hδ0, hδ_lb⟩ := exists_nonzero_pde_norm_lb c₁ c₂ hq hqp hp hη
  let K : ℕ := Nat.floor (M ^ 2 / δ ^ 2) + 1
  have hK : M ^ 2 < (K : ℝ) * δ ^ 2 := by
    have hlt : M ^ 2 / δ ^ 2 < (K : ℝ) := by push_cast [K]; exact Nat.lt_floor_add_one _
    exact (div_lt_iff₀ (sq_pos_of_pos hδ0)).mp hlt
  have hPS1 : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u (φ₀ n)) -
      lam (φ₀ n) • kpValDual (u (φ₀ n))‖) atTop (𝓝 0) := hPS'.comp hφ₀.tendsto_atTop
  obtain ⟨N, w, z, φ', hφ', hlam', hw_ne, hw_pde, hsep, hrem, hnorm_sp, ha_sp, hc_sp⟩ :=
    exists_profile_from_stage c₁ c₂ hq hqp hp hη hM0 hδ0 hδ_lb hu_M hlam₀_mem.2 hu_sphere
      hJ_lim K hK K 0 (zero_add K) Fin.elim0 Fin.elim0 φ₀ hφ₀ hlam₀_lim
      (fun n ↦ (hn₀ (φ₀ n) (Nat.le_add_left _ _)).1) (fun j ↦ Fin.elim0 j)
      (fun i ↦ Fin.elim0 i)
      ⟨fun j ↦ Fin.elim0 j, by simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
        hPS1], by simp, by simp, by simp⟩
  have hN_pos : 0 < N := by
    by_contra! hN0
    have hN_eq : N = 0 := Nat.le_zero.mp hN0; subst hN_eq
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at ha_sp
    exact (sq_pos_of_pos ha).ne' ha_sp.symm
  exact ⟨N, w, z, φ', lam₀, hφ', hN_pos, hlam₀_mem.2, hlam', hw_ne, hw_pde, hsep, hrem,
    hnorm_sp, ha_sp, hc_sp⟩

/-- Tangent-derivative formulation of `exists_profile_decomposition_of_ps` using
`Variational.lagrangeMultiplier` and `Variational.norm_sub_lagrangeMultiplier_smul_eq`. -/
theorem exists_profile_decomposition_of_tangent_ps (c₁ c₂ : ℝ) {q p : ℝ} (hq : 2 < q)
    (hqp : q ≤ p) (hp : p < 6) {a c η : ℝ} (ha : 0 < a) (hη : 0 < η) {u : ℕ → PlanarKPEnergy}
    (hu_sphere : ∀ n, ‖(u n).val‖ = a) (hu_bdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hJ_lim : Tendsto (fun n ↦ kpCombinedFunctional c₁ c₂ q p (u n)) atTop (𝓝 c))
    (hlam_neg : ∀ᶠ n in atTop, Variational.lagrangeMultiplier
      (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n))
      ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
        (u n).val : _ →L[ℝ] ℝ).comp valCLM) ≤ -η)
    (hPS_tan : Tendsto (fun n ↦ ‖(fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)).comp
      (LinearMap.ker (((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
        (u n).val : _ →L[ℝ] ℝ).comp valCLM) : PlanarKPEnergy →ₗ[ℝ] ℝ)).subtypeL‖)
      atTop (𝓝 0)) :
    ∃ (N : ℕ) (w : Fin N → PlanarKPEnergy) (z : Fin N → ℕ → E₂) (φ : ℕ → ℕ) (lam₀ : ℝ),
      StrictMono φ ∧ 0 < N ∧ lam₀ ≤ -η ∧
      Tendsto (fun n ↦ Variational.lagrangeMultiplier
        (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u (φ n)))
        ((InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂))
          (u (φ n)).val : _ →L[ℝ] ℝ).comp valCLM)) atTop (𝓝 lam₀) ∧
      (∀ j : Fin N, w j ≠ 0) ∧
      (∀ j : Fin N, ∀ v : PlanarKPEnergy,
        homoInner (w j) v - lam₀ * ⟪(w j).val, v.val⟫_ℝ -
          ∫ y : E₂, kpCombinedNonlin c₁ c₂ q p ((w j).val y) * v.val y = 0) ∧
      (∀ i j : Fin N, i ≠ j → Tendsto (fun n ↦ ‖z i n - z j n‖) atTop atTop) ∧
      Tendsto (fun n ↦ ‖u (φ n) - ∑ j : Fin N, translate (z j n) (w j)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖u (φ n)‖ ^ 2 - ∑ j : Fin N, ‖w j‖ ^ 2) atTop (𝓝 0) ∧
      (∑ j : Fin N, ‖(w j).val‖ ^ 2 = a ^ 2) ∧
      (∑ j : Fin N, kpCombinedFunctional c₁ c₂ q p (w j) = c) := by
  let D : ℕ → PlanarKPEnergy →L[ℝ] ℝ := fun n ↦
    (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure E₂)) (u n).val : _ →L[ℝ] ℝ).comp valCLM
  have heq : ∀ n, ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n) -
      Variational.lagrangeMultiplier (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n))
        (D n) • D n‖ =
      ‖(fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)).comp
        (LinearMap.ker (D n : PlanarKPEnergy →ₗ[ℝ] ℝ)).subtypeL‖ := fun n ↦ by
    refine Variational.norm_sub_lagrangeMultiplier_smul_eq fun h0 ↦ ?_
    have hev := DFunLike.congr_fun h0 (u n)
    simp only [D, zero_apply, ContinuousLinearMap.comp_apply, valCLM_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq, hu_sphere n] at hev
    exact (sq_pos_of_pos ha).ne' hev
  exact exists_profile_decomposition_of_ps c₁ c₂ hq hqp hp ha hη hu_sphere hu_bdd hJ_lim
    hlam_neg (hPS_tan.congr fun n ↦ (heq n).symm)

end ProfileDecomposition

/-! ### Section 2: Positive Scaling Witness and Negative-Multiplier Sharpness -/

section Witnesses

/-- Positive non-vacuity witness for `kpCombinedFunctional`: for `0 < c₁`, `0 < c₂`,
`2 < q ≤ p < 6`, there exists a nonzero element `u : PlanarKPEnergy` with strictly negative
scaling derivative `deriv (fun s ↦ kpCombinedFunctional c₁ c₂ q p (kpScale u s)) 0 < 0` and
`ContDiff ℝ 1 (kpCombinedFunctional c₁ c₂ q p)`. -/
theorem exists_kpCombinedFunctional_neg_scaling_deriv {c₁ c₂ q p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) :
    ∃ (u : PlanarKPEnergy) (t : ℝ), u ≠ 0 ∧ 0 < ‖u.val‖ ∧
      ContDiff ℝ 1 (kpCombinedFunctional c₁ c₂ q p) ∧
      deriv (fun s : ℝ ↦ kpCombinedFunctional c₁ c₂ q p (kpScale u s)) t < 0 := by
  obtain ⟨u₀, hu₀, hu₀_val, -⟩ := exists_nonzero_ofCompactSupport
  have hIq : 0 < ∫ z : E₂, |u₀.val z| ^ q := integral_abs_rpow_val_pos hu₀ hq.le (hqp.trans hp.le)
  have hIp : 0 < ∫ z : E₂, |u₀.val z| ^ p :=
    integral_abs_rpow_val_pos hu₀ (hq.trans_le hqp).le hp.le
  let cq : ℝ := c₁ * ((q - 2) / q) * ∫ z : E₂, |u₀.val z| ^ q
  have hcq : 0 < cq := mul_pos (mul_pos hc₁ (div_pos (by linarith) (by linarith))) hIq
  let R : ℝ := max 1 (((2 / 3 : ℝ) * homoNormSq u₀ + 1) / cq) ^ (1 / (q - 2)) + 1
  have hR0 : 0 < R := by positivity
  let u : PlanarKPEnergy := R • u₀
  have hu_ne : u ≠ 0 := smul_ne_zero hR0.ne' hu₀
  have hu_val : 0 < ‖u.val‖ := by
    rw [val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]; exact mul_pos hR0 hu₀_val
  refine ⟨u, 0, hu_ne, hu_val, contDiff_kpCombinedFunctional c₁ c₂ hq hqp hp, ?_⟩
  rw [deriv_kpCombinedFunctional_kpScale c₁ c₂ hq hqp hp, kpScale_zero]
  have hRq : (((2 / 3 : ℝ) * homoNormSq u₀ + 1) / cq) ≤ R ^ (q - 2) := by
    have hpow := Real.rpow_le_rpow (by positivity) (show
      (max 1 (((2 / 3 : ℝ) * homoNormSq u₀ + 1) / cq) ^ (1 / (q - 2))) ≤ R by linarith)
      (by linarith : 0 ≤ q - 2)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : q - 2 ≠ 0),
      Real.rpow_one] at hpow
    exact (le_max_right _ _).trans hpow
  have hIq_smul : ∫ z : E₂, |u.val z| ^ q = R ^ q * ∫ z : E₂, |u₀.val z| ^ q := by
    have hae : (fun z : E₂ ↦ |u.val z| ^ q) =ᵐ[volume] fun z ↦ R ^ q * |u₀.val z| ^ q :=
      (Lp.coeFn_smul R u₀.val).mono fun z hz ↦ by
        dsimp only; rw [show u = R • u₀ from rfl, val_smul, hz, Pi.smul_apply, smul_eq_mul,
          abs_mul, abs_of_pos hR0, Real.mul_rpow hR0.le (abs_nonneg _)]
    rw [integral_congr_ae hae, integral_const_mul]
  have hIp_nn : 0 ≤ c₂ * ((p - 2) / p) * ∫ z : E₂, |u.val z| ^ p :=
    mul_nonneg (mul_nonneg hc₂.le (div_nonneg (by linarith) (by linarith)))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hRq_split : R ^ q = R ^ 2 * R ^ (q - 2) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR0]; congr 1; push_cast; ring
  have hcq_le : (2 / 3 : ℝ) * homoNormSq u₀ + 1 ≤ cq * R ^ (q - 2) :=
    ((div_le_iff₀ hcq).1 hRq).trans_eq (mul_comm _ _)
  rw [homoNormSq_smul, hIq_smul]
  calc (2 / 3 : ℝ) * (R ^ 2 * homoNormSq u₀) - c₁ * ((q - 2) / q) *
        (R ^ q * ∫ z : E₂, |u₀.val z| ^ q) - c₂ * ((p - 2) / p) * ∫ z : E₂, |u.val z| ^ p
      ≤ (2 / 3 : ℝ) * R ^ 2 * homoNormSq u₀ - R ^ 2 * (cq * R ^ (q - 2)) := by
        rw [hRq_split]; dsimp only [cq]; linarith
    _ ≤ (2 / 3 : ℝ) * R ^ 2 * homoNormSq u₀ - R ^ 2 * ((2 / 3 : ℝ) * homoNormSq u₀ + 1) := by
        nlinarith [sq_nonneg R]
    _ = -(R ^ 2) := by ring
    _ < 0 := neg_lt_zero.mpr (sq_pos_of_pos hR0)

/-- Sharpness witness for the negative-multiplier hypothesis: for every `c₁, c₂ : ℝ`,
`2 < q ≤ p < 6`, and `a > 0`, there exists a bounded sequence `(u n)` on the `L²`-sphere
`‖(u n).val‖ = a` with `kpCombinedFunctional c₁ c₂ q p (u n) → 0`, unconstrained derivative
`‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)‖ → 0`, tangent derivative norm `→ 0`, and
Lagrange multiplier `→ 0`, such that no subsequence admits a finite decomposition into nonzero
profiles with diverging centers. -/
theorem exists_bounded_ps_without_neg_multiplier_failing_profile (c₁ c₂ : ℝ) {q p : ℝ}
    (hq : 2 < q) (hqp : q ≤ p) (hp : p < 6) {a : ℝ} (ha : 0 < a) :
    ∃ u : ℕ → PlanarKPEnergy,
      (∀ n, ‖(u n).val‖ = a) ∧
      (∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) ∧
      Tendsto (fun n ↦ kpCombinedFunctional c₁ c₂ q p (u n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)).comp
        (LinearMap.ker (kpValDual (u n) : PlanarKPEnergy →ₗ[ℝ] ℝ)).subtypeL‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Variational.lagrangeMultiplier
        (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)) (kpValDual (u n)))
        atTop (𝓝 0) ∧
      ¬ ∃ (N : ℕ) (w : Fin N → PlanarKPEnergy) (z : Fin N → ℕ → E₂) (φ : ℕ → ℕ),
        StrictMono φ ∧ (∀ j : Fin N, w j ≠ 0) ∧
        (∀ i j : Fin N, i ≠ j → Tendsto (fun n ↦ ‖z i n - z j n‖) atTop atTop) ∧
        Tendsto (fun n ↦ ‖u (φ n) - ∑ j : Fin N, translate (z j n) (w j)‖) atTop (𝓝 0) := by
  obtain ⟨u_raw, -, ha_raw, -⟩ := exists_nonzero_ofCompactSupport
  let u₀ : PlanarKPEnergy := (a / ‖u_raw.val‖) • u_raw
  have hu₀_norm : ‖u₀.val‖ = a := by
    rw [val_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha ha_raw),
      div_mul_cancel₀ _ ha_raw.ne']
  let u : ℕ → PlanarKPEnergy := fun n ↦ kpScale u₀ (-(n : ℝ))
  let M₀ : ℝ := Real.sqrt (a ^ 2 + homoNormSq u₀)
  have hu_sphere : ∀ n, ‖(u n).val‖ = a := fun n ↦ (norm_kpScale_val u₀ _).trans hu₀_norm
  have hu_bdd : ∀ n, ‖u n‖ ≤ M₀ := fun n ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sq_eq_val_add_homoNormSq, hu_sphere n, homoNormSq_kpScale]
    have hexp : Real.exp (4 / 3 * -(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg _)))
    linarith [mul_le_of_le_one_left (homoNormSq_nonneg u₀) hexp]
  have hhomo_lim : Tendsto (fun n ↦ homoNormSq (u n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ Real.exp (4 / 3 * -(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop).const_mul_atBot (by norm_num : (0 : ℝ) < 4 / 3))
    have hm := ht.mul_const (homoNormSq u₀); rw [zero_mul] at hm
    exact hm.congr fun n ↦ (homoNormSq_kpScale u₀ _).symm
  have hrpow_lim : ∀ {r : ℝ}, 2 < r → r < 6 →
      Tendsto (fun n ↦ ∫ z : E₂, |(u n).val z| ^ r) atTop (𝓝 0) := fun {r} hr2 hr6 ↦ by
    have ht : Tendsto (fun n : ℕ ↦ Real.exp ((r - 2) * -(n : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop).const_mul_atBot (by linarith : 0 < r - 2))
    have hm := ht.mul_const (∫ z : E₂, |u₀.val z| ^ r); rw [zero_mul] at hm
    exact hm.congr fun n ↦ by rw [← integral_abs_rpow_kpScale hr2.le hr6.le]
  have hJ_lim : Tendsto (fun n ↦ kpCombinedFunctional c₁ c₂ q p (u n)) atTop (𝓝 0) := by
    have h1 := (hhomo_lim.const_mul (1 / 2 : ℝ)).sub
      (((hrpow_lim hq (hqp.trans_lt hp)).const_mul (c₁ / q)).add
        ((hrpow_lim (hq.trans_le hqp) hp).const_mul (c₂ / p)))
    have h0 : (1 / 2 : ℝ) * 0 - ((c₁ / q) * 0 + (c₂ / p) * 0) = 0 := by ring
    rw [h0] at h1
    exact h1.congr fun n ↦ by
      rw [kpCombinedFunctional_def, (integrable_kpCombinedPotential hq hqp hp (u n)).2]
  have hf_lim : Tendsto (fun n ↦ ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)‖)
      atTop (𝓝 0) := by
    obtain ⟨Kq, hKq0, hKq⟩ := rpow_int_bound_of_norm hq (hqp.trans_lt hp)
    obtain ⟨Kp, hKp0, hKp⟩ := rpow_int_bound_of_norm (hq.trans_le hqp) hp
    let g : ℕ → ℝ := fun n ↦ Real.sqrt (homoNormSq (u n)) +
      |c₁| * (∫ z : E₂, |(u n).val z| ^ q) ^ ((q - 1) / q) * Kq +
      |c₂| * (∫ z : E₂, |(u n).val z| ^ p) ^ ((p - 1) / p) * Kp
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      have ht_sqrt : Tendsto (fun n ↦ Real.sqrt (homoNormSq (u n))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hhomo_lim
      have ht_r : ∀ {r : ℝ}, 2 < r → r < 6 →
          Tendsto (fun n ↦ (∫ z : E₂, |(u n).val z| ^ r) ^ ((r - 1) / r)) atTop (𝓝 0) :=
        fun {r} hr2 hr6 ↦ by
          have hc := (Real.continuousAt_rpow_const 0 ((r - 1) / r)
            (Or.inr (div_nonneg (by linarith) (by linarith)))).tendsto.comp (hrpow_lim hr2 hr6)
          rw [Real.zero_rpow (div_ne_zero (by linarith) (by linarith))] at hc; exact hc
      simpa only [g, mul_zero, zero_mul, add_zero] using
        (ht_sqrt.add (((ht_r hq (hqp.trans_lt hp)).const_mul |c₁|).mul_const Kq)).add
          (((ht_r (hq.trans_le hqp) hp).const_mul |c₂|).mul_const Kp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_lim
      (fun n ↦ norm_nonneg (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n))) fun n ↦
        ContinuousLinearMap.opNorm_le_bound _ (by dsimp only [g]; positivity) fun v ↦ ?_
    rw [fderiv_kpCombinedFunctional_apply c₁ c₂ hq hqp hp,
      kpCombinedNonlin_integral_eq c₁ c₂ hq hqp hp]
    have hhi : |homoInner (u n) v| ≤ Real.sqrt (homoNormSq (u n)) * ‖v‖ :=
      (abs_homoInner_le (u n) v).trans (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_left (norm_nonneg v)).mpr (homoNormSq_le_norm_sq v)) (Real.sqrt_nonneg _))
    have hq_pair := (integrable_signed_rpow_mul hq (memLp_val_of_two_le_le_six hq.le
      (hqp.trans hp.le) (u n)) (memLp_val_of_two_le_le_six hq.le (hqp.trans hp.le) v)).2
    have hp_pair := (integrable_signed_rpow_mul (hq.trans_le hqp) (memLp_val_of_two_le_le_six
      (hq.trans_le hqp).le hp.le (u n)) (memLp_val_of_two_le_le_six (hq.trans_le hqp).le
      hp.le v)).2
    have hq_b : |c₁ * ∫ z, |(u n).val z| ^ (q - 2) * (u n).val z * v.val z| ≤
        |c₁| * (∫ z, |(u n).val z| ^ q) ^ ((q - 1) / q) * Kq * ‖v‖ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hq_pair.trans (mul_le_mul_of_nonneg_left (hKq v)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)))
        (abs_nonneg _)).trans_eq (by ring)
    have hp_b : |c₂ * ∫ z, |(u n).val z| ^ (p - 2) * (u n).val z * v.val z| ≤
        |c₂| * (∫ z, |(u n).val z| ^ p) ^ ((p - 1) / p) * Kp * ‖v‖ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hp_pair.trans (mul_le_mul_of_nonneg_left (hKp v)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)))
        (abs_nonneg _)).trans_eq (by ring)
    have h1 := abs_sub (homoInner (u n) v)
      (c₁ * (∫ z, |(u n).val z| ^ (q - 2) * (u n).val z * v.val z) +
        c₂ * (∫ z, |(u n).val z| ^ (p - 2) * (u n).val z * v.val z))
    have h2 := abs_add_le (c₁ * ∫ z, |(u n).val z| ^ (q - 2) * (u n).val z * v.val z)
      (c₂ * ∫ z, |(u n).val z| ^ (p - 2) * (u n).val z * v.val z)
    rw [Real.norm_eq_abs]; dsimp only [g]; linarith
  have htan_le : ∀ n : ℕ, ‖(fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)).comp
      (LinearMap.ker (kpValDual (u n) : PlanarKPEnergy →ₗ[ℝ] ℝ)).subtypeL‖ ≤
      ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)‖ := fun n ↦ by
    simpa only [zero_smul, sub_zero] using
      Variational.norm_ker_subtypeL_le_norm_sub_smul
        (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)) (kpValDual (u n)) 0
  have htan_lim : Tendsto (fun n ↦ ‖(fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)).comp
      (LinearMap.ker (kpValDual (u n) : PlanarKPEnergy →ₗ[ℝ] ℝ)).subtypeL‖)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf_lim (fun _ ↦ norm_nonneg _)
      htan_le
  have hmult_lim : Tendsto (fun n ↦ Variational.lagrangeMultiplier
      (fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)) (kpValDual (u n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hM₀_nn : 0 ≤ M₀ := Real.sqrt_nonneg _
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hup : Tendsto (fun n ↦ (2 * M₀ / a ^ 2) *
        ‖fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)‖) atTop (𝓝 0) := by
      simpa using hf_lim.const_mul (2 * M₀ / a ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    let df := fderiv ℝ (kpCombinedFunctional c₁ c₂ q p) (u n)
    let l := Variational.lagrangeMultiplier df (kpValDual (u n))
    have hres_eq : ‖df - l • kpValDual (u n)‖ =
        ‖df.comp (LinearMap.ker (kpValDual (u n) : PlanarKPEnergy →ₗ[ℝ] ℝ)).subtypeL‖ := by
      refine Variational.norm_sub_lagrangeMultiplier_smul_eq fun h0 ↦ ?_
      have hev := DFunLike.congr_fun h0 (u n)
      simp only [zero_apply, kpValDual_apply, real_inner_self_eq_norm_sq, hu_sphere n] at hev
      exact ha2.ne' hev
    have hsq_id : l * a ^ 2 = df (u n) - (df - l • kpValDual (u n)) (u n) := by
      simp only [sub_apply, smul_apply, smul_eq_mul, kpValDual_apply, real_inner_self_eq_norm_sq,
        hu_sphere n]
      ring
    have hb1 : |df (u n)| ≤ ‖df‖ * M₀ := by
      simpa only [Real.norm_eq_abs] using
        (df.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left (hu_bdd n) (norm_nonneg _))
    have hb2 : |(df - l • kpValDual (u n)) (u n)| ≤ ‖df‖ * M₀ := by
      have hop : |(df - l • kpValDual (u n)) (u n)| ≤ ‖df - l • kpValDual (u n)‖ * M₀ := by
        simpa only [Real.norm_eq_abs] using
          ((df - l • kpValDual (u n)).le_opNorm (u n)).trans
            (mul_le_mul_of_nonneg_left (hu_bdd n) (norm_nonneg _))
      exact hop.trans (mul_le_mul_of_nonneg_right (hres_eq ▸ htan_le n) hM₀_nn)
    rw [Real.norm_eq_abs]
    refine (show |l| ≤ 2 * (‖df‖ * M₀) / a ^ 2 from (le_div_iff₀ ha2).mpr ?_).trans_eq (by ring)
    calc |l| * a ^ 2 = |l * a ^ 2| := by rw [abs_mul, abs_of_pos ha2]
      _ = |df (u n) - (df - l • kpValDual (u n)) (u n)| := by rw [hsq_id]
      _ ≤ |df (u n)| + |(df - l • kpValDual (u n)) (u n)| := abs_sub _ _
      _ ≤ 2 * (‖df‖ * M₀) := by linarith
  refine ⟨u, hu_sphere, ⟨M₀, hu_bdd⟩, hJ_lim, hf_lim, htan_lim, hmult_lim, ?_⟩
  rintro ⟨N, w, z, φ, hφ, hw_ne, hsep, hrem⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hrem
    have hval0 : Tendsto (fun n ↦ ‖(u (φ n)).val‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrem (fun _ ↦ norm_nonneg _)
        fun n ↦ norm_val_le _
    exact ha.ne' (tendsto_nhds_unique (by simp only [hu_sphere]; exact tendsto_const_nhds)
      hval0)
  · let j₀ : Fin N := ⟨0, hN⟩
    have h_rem_hi : Tendsto (fun n ↦ homoInner (u (φ n) - ∑ j : Fin N, translate (z j n) (w j))
        (translate (z j₀ n) (w j₀))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hrem.mul_const ‖w j₀‖) (fun _ ↦ norm_nonneg _) fun n ↦ by
          rw [Real.norm_eq_abs]; exact (abs_homoInner_le_norm _ _).trans_eq (by rw [norm_translate])
    have hu_hi : Tendsto (fun n ↦ homoInner (u (φ n)) (translate (z j₀ n) (w j₀)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsq : Tendsto (fun n ↦ Real.sqrt (homoNormSq (u (φ n)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp (hhomo_lim.comp hφ.tendsto_atTop)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hsq.mul_const (Real.sqrt (homoNormSq (w j₀)))) (fun _ ↦ norm_nonneg _)
        fun n ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_homoInner_le _ _).trans_eq (by rw [homoNormSq_translate])
    have hsum_hi : Tendsto (fun n ↦ ∑ j : Fin N, homoInner (translate (z j n) (w j))
        (translate (z j₀ n) (w j₀))) atTop (𝓝 (homoNormSq (w j₀))) := by
      have hterm : ∀ j : Fin N, Tendsto (fun n ↦ homoInner (translate (z j n) (w j))
          (translate (z j₀ n) (w j₀))) atTop (𝓝 (if j = j₀ then homoNormSq (w j₀) else 0)) := by
        intro j; by_cases hj : j = j₀
        · subst hj; simp_rw [homoInner_translate, homoInner_self]; exact tendsto_const_nhds
        · simp only [hj, ↓reduceIte]
          simp_rw [show ∀ n, homoInner (translate (z j n) (w j)) (translate (z j₀ n) (w j₀)) =
              homoInner (translate (z j n - z j₀ n) (w j)) (w j₀) from fun n ↦ by
            rw [← homoInner_translate (-z j₀ n) (translate (z j n) (w j)),
              translate_neg_translate, ← translate_add, add_comm (-z j₀ n), ← sub_eq_add_neg]]
          have hw_tr := tendsto_toWeakSpace_translate_zero (hsep j j₀ hj) (w j)
          have hdx := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_tr)
            ((InnerProductSpace.toDual ℝ _ (w j₀).dx).comp dxCLM)).congr fun n ↦ by
              simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
                InnerProductSpace.toDual_apply_apply, dxCLM_apply]
              exact real_inner_comm _ _
          have hdy := ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_tr)
            ((InnerProductSpace.toDual ℝ _ (w j₀).antiderivDy).comp antiderivDyCLM)).congr
            fun n ↦ by
              simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
                InnerProductSpace.toDual_apply_apply, antiderivDyCLM_apply]
              exact real_inner_comm _ _
          simp only [map_zero] at hdx hdy
          simpa only [homoInner_def, add_zero] using hdx.add hdy
      have hfin : ∀ s : Finset (Fin N), Tendsto (fun n ↦ ∑ j ∈ s,
          homoInner (translate (z j n) (w j)) (translate (z j₀ n) (w j₀))) atTop
          (𝓝 (∑ j ∈ s, if j = j₀ then homoNormSq (w j₀) else 0)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hterm a).add ih
      simpa using hfin Finset.univ
    have heq_sub : Tendsto (fun n ↦ homoInner (u (φ n) - ∑ j : Fin N, translate (z j n) (w j))
        (translate (z j₀ n) (w j₀))) atTop (𝓝 (-homoNormSq (w j₀))) := by
      have h_id : ∀ n, homoInner (u (φ n) - ∑ j : Fin N, translate (z j n) (w j))
            (translate (z j₀ n) (w j₀)) =
          homoInner (u (φ n)) (translate (z j₀ n) (w j₀)) -
            ∑ j : Fin N, homoInner (translate (z j n) (w j)) (translate (z j₀ n) (w j₀)) :=
        fun n ↦ by
          rw [homoInner_sub_left]; congr 1
          exact Finset.induction_on Finset.univ (by simp) fun j s hjs ih ↦ by
            simp only [Finset.sum_insert hjs, homoInner_add_left, ih]
      simp_rw [h_id]; simpa using hu_hi.sub hsum_hi
    exact (homoNormSq_pos_of_ne_zero (hw_ne j₀)).ne'
      (neg_eq_zero.mp (tendsto_nhds_unique heq_sub h_rem_hi))

/-- Positive non-vacuity witness: there exists `u : PlanarKPEnergy` with strictly positive
`H^{1/2}(ℝ²)` Bessel-potential norm. -/
theorem exists_pos_besselPotentialNorm_half :
    ∃ u : PlanarKPEnergy, 0 < TemperedDistribution.besselPotentialNorm 2 (1 / 2)
      (fun z : E₂ ↦ (u.val z : ℂ)) := by
  obtain ⟨u, -, hval_pos, -⟩ := exists_nonzero_ofCompactSupport
  refine ⟨u, ?_⟩
  have h0 : (0 : ℝ≥0∞) < eLpNorm (u.val : E₂ → ℝ) 2 volume := by
    rw [← Lp.eNorm_def, ← ofReal_norm, ENNReal.ofReal_pos]
    exact hval_pos
  have heq : eLpNorm (u.val : E₂ → ℝ) 2 volume =
      eLpNorm (fun z : E₂ ↦ (u.val z : ℂ)) 2 volume :=
    eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable u.val)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u.val))
      (.of_forall fun z ↦ by simp)
  rw [heq, ← TemperedDistribution.besselPotentialNorm_order_zero one_le_two] at h0
  exact h0.trans_le (TemperedDistribution.besselPotentialNorm_two_mono (by norm_num) _)

/-- Sharpness witness: the vanishing hypothesis in Lions' lemma cannot be dropped; translating
a nonzero compactly supported `PlanarKPEnergy` element gives a bounded sequence in
`PlanarKPEnergy ∩ L⁶(ℝ²)` whose `L³(ℝ²)` norm stays strictly positive. -/
theorem exists_bounded_translate_not_tendsto_eLpNorm_three :
    ∃ (u : ℕ → PlanarKPEnergy) (M : ℝ), (∀ n, ‖u n‖ ≤ M) ∧
      (∀ n, eLpNorm (u n : E₂ → ℝ) 6 volume ≤ ENNReal.ofReal M) ∧
      ¬ Tendsto (fun n ↦ eLpNorm (u n : E₂ → ℝ) 3 volume) atTop (𝓝 0) := by
  let b : ContDiffBump (0 : E₂) := ⟨1, 2, one_pos, one_lt_two⟩
  let u₀ : PlanarKPEnergy := ofCompactSupport b.contDiff b.hasCompactSupport
  let g : E₂ → ℝ := fun z ↦ fderiv ℝ b z e₀
  have hg_cont : Continuous g :=
    ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg_mem6 : MemLp g 6 (volume : Measure E₂) :=
    hg_cont.memLp_of_hasCompactSupport (b.hasCompactSupport.fderiv_apply (𝕜 := ℝ) e₀)
  have hu₀_ae : (u₀.val : E₂ → ℝ) =ᵐ[volume] g :=
    ofCompactSupport_val_ae b.contDiff b.hasCompactSupport
  have hu₀_3_pos : 0 < eLpNorm (u₀.val : E₂ → ℝ) 3 volume := by
    by_contra hle
    have hg_ae0 : g =ᵐ[volume] 0 := hu₀_ae.symm.trans
      ((eLpNorm_eq_zero_iff (by norm_num : (3 : ℝ≥0∞) ≠ 0)).mp
        (le_antisymm (not_lt.mp hle) zero_le))
    have hg0 : ∀ z : E₂, g z = 0 := fun z ↦ by
      by_contra hne
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (|g z| / 2)
        (half_pos (abs_pos.mpr hne))
      exact (measure_ball_pos volume z hr).ne' (measure_mono_null (fun w hw ↦ by
        have hd := hball (by simpa [dist_eq_norm] using hw)
        rw [Real.dist_eq] at hd
        intro hw0; simp only [Pi.zero_apply] at hw0
        rw [hw0, zero_sub, abs_neg] at hd; linarith [abs_pos.mpr hne]) (ae_iff.mp hg_ae0))
    let f : ℝ → ℝ := fun t ↦ b (t • e₀)
    have hderiv (t : ℝ) : HasDerivAt f (g (t • e₀)) t := by
      have hfd : HasFDerivAt b (fderiv ℝ b (t • e₀)) (t • e₀) :=
        ((b.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
      simpa [f, g, Function.comp_def] using
        hfd.comp_hasDerivAt t ((hasDerivAt_id t).smul_const e₀)
    have hconst : f 2 = f 0 :=
      is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
        (fun t ↦ by rw [(hderiv t).deriv, hg0 _]) 2 0
    have hf0 : f 0 = 1 := by
      simpa [f] using b.one_of_mem_closedBall (by dsimp only [b]; simp)
    have hf2 : f 2 = 0 := Function.notMem_support.mp (by
      change (2 : ℝ) • e₀ ∉ Function.support b
      rw [b.support_eq, mem_ball_zero_iff, norm_smul]; dsimp only [b]; simp)
    linarith [hconst, hf0, hf2]
  let u : ℕ → PlanarKPEnergy := fun n ↦ translate ((n : ℝ) • e₀) u₀
  let M : ℝ := max ‖u₀‖ (eLpNorm g 6 volume).toReal
  have htrans (p : ℝ≥0∞) (n : ℕ) :
      eLpNorm (u n : E₂ → ℝ) p volume = eLpNorm (u₀.val : E₂ → ℝ) p volume := by
    rw [eLpNorm_congr_ae (translate_val_ae ((n : ℝ) • e₀) u₀)]
    exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u₀.val)
      (measurePreserving_sub_right (volume : Measure E₂) ((n : ℝ) • e₀))
  refine ⟨u, M, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · change ‖translate ((n : ℝ) • e₀) u₀‖ ≤ M
    rw [norm_translate]; exact le_max_left _ _
  · rw [htrans 6 n, eLpNorm_congr_ae hu₀_ae, ← ENNReal.ofReal_toReal hg_mem6.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · simp only [htrans 3]
    intro htend
    exact hu₀_3_pos.ne' (tendsto_nhds_unique tendsto_const_nhds htend)

end Witnesses

end PaperLib.PlanarKP
