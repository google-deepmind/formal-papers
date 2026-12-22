module

public import PaperLib.Geometry.MeanCurvatureBernstein.MinimizerVarifold

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Monotonicity Rigidity, Diagonal Compactness, and Tangent / Blow-Down Cones

This module develops the geometric blow-up and blow-down machinery for local and global perimeter
minimizers (`TauCeti.IsPerimeterMinimizerOn`) on a finite-dimensional real inner product space `E`:

1. **Monotonicity rigidity (`ae_eq_preimage_smul_of_const_varifoldVolumeRatio`)**: if a global
   perimeter minimizer `s` has constant perimeter volume ratio `Θ_s(0, r) = c` on `Ioi 0`, then
   the radial monotonicity integrand vanishes a.e., forcing `⟪x, ν_s x⟫ = 0` a.e. on `∂*s`, and
   hence `(t • ·)⁻¹' s =ᵐ[volume] s` for all `t > 0`.
2. **Exhaustion compactness (`exists_global_subseq_isPerimeterMinimizerOn`)**: Cantor diagonal
   extraction of a globally `L¹_loc`-convergent subsequence of perimeter minimizers on exhausting
   balls `ball 0 (R k)` (`R k → ∞`) to a measurable global perimeter minimizer.
3. **Tangent cones (`exists_tangentCone_of_mem_perimeterSupport`)** and **blow-down cones
   (`exists_blowdownCone_of_mem_perimeterSupport`)**: every blow-up sequence at a support point
   `x₀ ∈ perimeterSupport Ω s` and every blow-down sequence of a global minimizer with
   `0 ∈ perimeterSupport ⊤ s` admits a subsequence converging locally in measure to a nontrivial
   global perimeter-minimizing cone whose volume ratio equals the limiting density.
-/

@[expose] public section

open MeasureTheory Metric Filter Function Set TopologicalSpace Module
open scoped ENNReal NNReal Topology ContDiff Distributions symmDiff Pointwise RealInnerProductSpace

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### Part 1: Monotonicity Rigidity Implies Cones -/

section MonotonicityRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Smoothness and derivative of the `C¹` quadratic cutoff `η(s) = (max (1/2 - s) 0)^2`. -/
private lemma contDiff_quadCutoff :
    let η : ℝ → ℝ := fun s ↦ (max (1 / 2 - s) 0) ^ 2
    ContDiff ℝ 1 η ∧ (∀ s, deriv η s = -2 * max (1 / 2 - s) 0) ∧
      (∀ s, 3 / 4 ≤ s → η s = 0) ∧ (∀ s, 0 ≤ η s) := by
  intro η
  have hsq_pos : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ (max x 0) ^ 2) (2 * max u 0) u := by
    intro u
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · have hev : (fun x : ℝ ↦ (max x 0) ^ 2) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hu] with x hx
        simp [max_eq_right hx.le]
      rw [max_eq_right hu.le, mul_zero]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ |t|) ?_ (by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [zero_add, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_of_nonneg (sq_nonneg (max t 0))]
      have hle : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
      have hsq : (max t 0) ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (le_max_right t 0) hle 2
      calc |t|⁻¹ * (max t 0) ^ 2 ≤ |t|⁻¹ * |t| ^ 2 := by gcongr
        _ = |t| := by field_simp [abs_ne_zero.mpr ht]
    · have hev : (fun x : ℝ ↦ (max x 0) ^ 2) =ᶠ[𝓝 u] fun x ↦ x ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
        simp [max_eq_left hx.le]
      rw [max_eq_left hu.le]
      simpa [pow_one] using (hasDerivAt_pow 2 u).congr_of_eventuallyEq hev
  have hη_deriv (s : ℝ) : HasDerivAt η (-2 * max (1 / 2 - s) 0) s := by
    have h1 :=
      (hsq_pos (1 / 2 - s)).comp s ((hasDerivAt_const s (1 / 2 : ℝ)).fun_sub (hasDerivAt_id s))
    simpa [η, Function.comp_def] using h1.congr_deriv (by ring)
  have hη_cd : ContDiff ℝ 1 η :=
    contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hη_deriv s).differentiableAt, by
      have heq : deriv η = fun s ↦ -2 * max (1 / 2 - s) 0 := funext fun s ↦ (hη_deriv s).deriv
      rw [heq]; fun_prop⟩
  refine ⟨hη_cd, fun s ↦ (hη_deriv s).deriv, fun s hs ↦ ?_, fun s ↦ sq_nonneg _⟩
  have hle : 1 / 2 - s ≤ 0 := by linarith
  change (max (1 / 2 - s) 0) ^ 2 = 0
  rw [max_eq_right hle, zero_pow two_ne_zero]

/-- Layer-cake identity for `(max (1/2 - a) 0)^2` on `[0, ∞)`. -/
private lemma quadCutoff_eq_integral {a : ℝ} (ha : 0 ≤ a) :
    (max (1 / 2 - a) 0) ^ 2 =
      ∫ t in Ioo (0 : ℝ) (1 / 2), (2 * (1 / 2 - t)) * (if a < t then (1 : ℝ) else 0) := by
  by_cases ha_ge : 1 / 2 ≤ a
  · have h0 : max (1 / 2 - a) 0 = 0 := max_eq_right (by linarith)
    rw [h0, zero_pow two_ne_zero]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hnot : ¬ a < t := not_lt.mpr (ht.2.le.trans ha_ge)
    simp [hnot]
  · push Not at ha_ge
    rw [max_eq_left (by linarith)]
    have hcongr :
        ∫ t in Ioo (0 : ℝ) (1 / 2), (2 * (1 / 2 - t)) * (if a < t then (1 : ℝ) else 0) =
          ∫ t in Ioo a (1 / 2), (2 * (1 / 2 - t)) := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases h1 : t ∈ Ioo a (1 / 2)
      · have h2 : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ha.trans_lt h1.1, h1.2⟩
        rw [indicator_of_mem h1, indicator_of_mem h2]
        simp [h1.1]
      · by_cases h2 : t ∈ Ioo (0 : ℝ) (1 / 2)
        · have hnot : ¬ a < t := fun hat ↦ h1 ⟨hat, h2.2⟩
          rw [indicator_of_notMem h1, indicator_of_mem h2]
          simp [hnot]
        · rw [indicator_of_notMem h1, indicator_of_notMem h2]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_ge.le]
    have hderiv : ∀ t ∈ uIcc a (1 / 2),
        HasDerivAt (fun x : ℝ ↦ -(1 / 2 - x) ^ 2) (2 * (1 / 2 - t)) t := fun t _ ↦ by
      have h1 := ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).pow 2
      exact h1.neg.congr_deriv (by dsimp; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    rw [hftc]; ring

/-- **Monotonicity rigidity (radial orthogonality)**: if a global perimeter minimizer `s` in `E`
(`1 ≤ finrank ℝ E`) has constant perimeter volume ratio about `0` on `Ioi 0`, then
`⟪x, outerNormal volume ⊤ s x⟫ = 0` for `μHE[m-1]`-a.e. `x ∈ reducedBoundary volume ⊤ s`. -/
theorem IsPerimeterMinimizerOn.ae_inner_outerNormal_eq_zero_of_const_varifoldVolumeRatio
    (hdim : 1 ≤ finrank ℝ E) {s : Set E} (hs : IsPerimeterMinimizerOn (⊤ : Opens E) s) {c : ℝ≥0∞}
    (hconst : ∀ r > 0, varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ s) 0 r = c) :
    ∀ᵐ x ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s)),
      ⟪x, outerNormal volume ⊤ s x⟫ = 0 := by
  let k := finrank ℝ E - 1
  let V := perimeterVarifold (⊤ : Opens E) s
  have hstat : IsStationaryVarifoldOn k (univ : Set E) V :=
    hs.isStationaryVarifoldOn_perimeterVarifold hdim
  have hvar : IsVarifoldOn k (univ : Set E) V := hstat.1
  let η : ℝ → ℝ := fun u ↦ (max (1 / 2 - u) 0) ^ 2
  obtain ⟨hη_cd, hη_deriv, hη_zero, hη_nn⟩ := contDiff_quadCutoff
  have hη_supp : ∃ θ ∈ Ioo (0 : ℝ) 1, ∀ u, θ ≤ u → η u = 0 :=
    ⟨3 / 4, ⟨by norm_num, by norm_num⟩, hη_zero⟩
  -- Compute `smoothedVarifoldMassRatio η V k 0 r` via Tonelli: it is independent of `r > 0`.
  have hsm_const : ∀ r₁ > 0, ∀ r₂ > 0,
      smoothedVarifoldMassRatio η V k 0 r₁ = smoothedVarifoldMassRatio η V k 0 r₂ := by
    have hofReal (r : ℝ) (hr : 0 < r) :
        ENNReal.ofReal (smoothedVarifoldMassRatio η V k 0 r) =
          (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * c) *
            ∫⁻ t in Ioo (0 : ℝ) (1 / 2),
              ENNReal.ofReal (2 * (1 / 2 - t)) * ENNReal.ofReal (√t ^ k) := by
      let B : Set (E × (E →L[ℝ] E)) := closedBall (0 : E) r ×ˢ univ
      have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet.prod MeasurableSet.univ
      have hB_fin : V B < (∞ : ℝ≥0∞) :=
        hvar.measure_prod_univ_lt_top (isCompact_closedBall 0 r) (subset_univ _)
      have hVB_fin : IsFiniteMeasure (V.restrict B) := ⟨by simp [hB_fin]⟩
      have hη_off : ∀ p ∉ B, η (‖p.1 - 0‖ ^ 2 / r ^ 2) = 0 := fun p hp ↦ by
        have hgt : r < ‖p.1‖ := by
          by_contra hle; push Not at hle
          exact hp ⟨by simpa [mem_closedBall, dist_zero_right] using hle, trivial⟩
        have hge : 1 ≤ ‖p.1‖ ^ 2 / r ^ 2 := by
          rw [one_le_div (pow_pos hr 2)]
          exact pow_le_pow_left₀ hr.le hgt.le 2
        rw [sub_zero]
        exact hη_zero _ (by linarith)
      have hint_η : Integrable (fun p : E × (E →L[ℝ] E) ↦ η (‖p.1 - 0‖ ^ 2 / r ^ 2)) V := by
        have hcont : Continuous (fun p : E × (E →L[ℝ] E) ↦ η (‖p.1 - 0‖ ^ 2 / r ^ 2)) :=
          hη_cd.continuous.comp (((continuous_fst.sub continuous_const).norm.pow 2).div_const _)
        have hbdd (p : E × (E →L[ℝ] E)) : ‖η (‖p.1 - 0‖ ^ 2 / r ^ 2)‖ ≤ 1 := by
          rw [Real.norm_of_nonneg (hη_nn _)]
          have hnn : 0 ≤ ‖p.1 - 0‖ ^ 2 / r ^ 2 := by positivity
          have h1 : max (1 / 2 - ‖p.1 - 0‖ ^ 2 / r ^ 2) 0 ≤ 1 / 2 :=
            max_le (by linarith) (by norm_num)
          have h2 : (max (1 / 2 - ‖p.1 - 0‖ ^ 2 / r ^ 2) 0) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (le_max_right _ _) h1 2
          change (max (1 / 2 - ‖p.1 - 0‖ ^ 2 / r ^ 2) 0) ^ 2 ≤ 1
          linarith
        refine (integrableOn_const (C := (1 : ℝ)) hB_fin.ne).integrable_indicator hB_meas
          |>.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p ∈ B
        · rw [indicator_of_mem hp]; exact hbdd p
        · rw [indicator_of_notMem hp, hη_off p hp, norm_zero]
      rw [smoothedVarifoldMassRatio_def, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le k)),
        ENNReal.ofReal_inv_of_pos (pow_pos hr k),
        ofReal_integral_eq_lintegral_ofReal hint_η (Eventually.of_forall fun _ ↦ hη_nn _)]
      have hlin_B : ∫⁻ p, ENNReal.ofReal (η (‖p.1 - 0‖ ^ 2 / r ^ 2)) ∂V =
          ∫⁻ p, ENNReal.ofReal (η (‖p.1 - 0‖ ^ 2 / r ^ 2)) ∂(V.restrict B) := by
        rw [← lintegral_indicator hB_meas]
        refine lintegral_congr fun p ↦ ?_
        by_cases hp : p ∈ B
        · rw [indicator_of_mem hp]
        · rw [indicator_of_notMem hp, hη_off p hp, ENNReal.ofReal_zero]
      rw [hlin_B]
      let G : (E × (E →L[ℝ] E)) → ℝ → ℝ≥0∞ := fun p t ↦
        ENNReal.ofReal (2 * (1 / 2 - t)) * if ‖p.1‖ ^ 2 / r ^ 2 < t then 1 else 0
      have hG_meas : Measurable (Function.uncurry G) := by
        have hlt : MeasurableSet {q : (E × (E →L[ℝ] E)) × ℝ | ‖q.1.1‖ ^ 2 / r ^ 2 < q.2} :=
          measurableSet_lt
            (((continuous_fst.comp continuous_fst).norm.pow 2).div_const _).measurable
            continuous_snd.measurable
        exact (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (measurable_const.sub measurable_snd))).mul
            (measurable_const.ite hlt measurable_const)
      have hpt_G (p : E × (E →L[ℝ] E)) :
          ENNReal.ofReal (η (‖p.1 - 0‖ ^ 2 / r ^ 2)) =
            ∫⁻ t in Ioo (0 : ℝ) (1 / 2), G p t := by
        have ha : 0 ≤ ‖p.1 - 0‖ ^ 2 / r ^ 2 := by positivity
        rw [show η (‖p.1 - 0‖ ^ 2 / r ^ 2) = (max (1 / 2 - ‖p.1 - 0‖ ^ 2 / r ^ 2) 0) ^ 2 from rfl,
          quadCutoff_eq_integral ha]
        have hint_t : IntegrableOn
            (fun t : ℝ ↦
              (2 * (1 / 2 - t)) * (if ‖p.1 - 0‖ ^ 2 / r ^ 2 < t then (1 : ℝ) else 0))
            (Ioo (0 : ℝ) (1 / 2)) volume := by
          have hm : Measurable (fun t : ℝ ↦
              (2 * (1 / 2 - t)) * (if ‖p.1 - 0‖ ^ 2 / r ^ 2 < t then (1 : ℝ) else 0)) :=
            (continuous_const.mul (continuous_const.sub continuous_id)).measurable.mul
              (measurable_const.ite (measurableSet_lt measurable_const measurable_id)
                measurable_const)
          refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (by simp))
            hm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          rw [Real.norm_eq_abs, abs_mul]
          split_ifs
          · rw [abs_one, mul_one, abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
          · simp
        rw [ofReal_integral_eq_lintegral_ofReal hint_t ?_]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          dsimp only [G]
          rw [sub_zero, ENNReal.ofReal_mul (by linarith [ht.2])]
          split_ifs <;> simp
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact mul_nonneg (by linarith [ht.2]) (by split_ifs <;> norm_num)
      simp_rw [hpt_G]
      rw [lintegral_lintegral_swap hG_meas.aemeasurable, ← lintegral_const_mul' _ _
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (pow_pos hr k)).ne')]
      have hinner (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
          (ENNReal.ofReal (r ^ k))⁻¹ * ∫⁻ p, G p t ∂(V.restrict B) =
            (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * c) *
              (ENNReal.ofReal (2 * (1 / 2 - t)) * ENNReal.ofReal (√t ^ k)) := by
        have hlt_iff (p : E × (E →L[ℝ] E)) :
            ‖p.1‖ ^ 2 / r ^ 2 < t ↔ p ∈ ball (0 : E) (√t * r) ×ˢ (univ : Set (E →L[ℝ] E)) := by
          rw [div_lt_iff₀ (pow_pos hr 2)]
          simp only [mem_prod, mem_univ, and_true, mem_ball, dist_zero_right]
          have hsq : t * r ^ 2 = (√t * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.1.le]
          rw [hsq]
          exact ⟨lt_of_pow_lt_pow_left₀ 2 (by positivity),
            fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) (by omega)⟩
        have hset :
            ∫⁻ p, (if ‖p.1‖ ^ 2 / r ^ 2 < t then (1 : ℝ≥0∞) else 0) ∂(V.restrict B) =
              varifoldWeight k V (ball (0 : E) (√t * r)) := by
          have hind : (fun p : E × (E →L[ℝ] E) ↦
                if ‖p.1‖ ^ 2 / r ^ 2 < t then (1 : ℝ≥0∞) else 0) =
              (ball (0 : E) (√t * r) ×ˢ (univ : Set (E →L[ℝ] E))).indicator 1 := by
            ext p; by_cases hp : ‖p.1‖ ^ 2 / r ^ 2 < t
            · simp [hp, indicator_of_mem ((hlt_iff p).mp hp)]
            · simp [hp, indicator_of_notMem (mt (hlt_iff p).mpr hp)]
          rw [hind, lintegral_indicator_one (isOpen_ball.measurableSet.prod MeasurableSet.univ),
            Measure.restrict_apply (isOpen_ball.measurableSet.prod MeasurableSet.univ)]
          have hsubB : ball (0 : E) (√t * r) ×ˢ (univ : Set (E →L[ℝ] E)) ⊆ B := by
            refine prod_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall ?_))
              Subset.rfl
            have hst : √t ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.2])
            nlinarith
          rw [inter_eq_left.mpr hsubB, varifoldWeight_apply V isOpen_ball.measurableSet,
            ← show (ball (0 : E) (√t * r) ×ˢ (univ : Set (E →L[ℝ] E))) ∩
                (univ ×ˢ projectionGrassmannian E k) =
                ball (0 : E) (√t * r) ×ˢ projectionGrassmannian E k by ext ⟨_, _⟩; simp,
            ← Measure.restrict_apply (isOpen_ball.measurableSet.prod MeasurableSet.univ),
            hvar.restrict_univ_prod_eq_self]
        have htr_pos : 0 < √t * r := mul_pos (Real.sqrt_pos.mpr ht.1) hr
        have hratio := hconst (√t * r) htr_pos
        rw [varifoldVolumeRatio_def] at hratio
        have hdenom_ne0 : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) *
            ENNReal.ofReal ((√t * r) ^ k) ≠ 0 :=
          mul_ne_zero (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin k)) one_pos).ne'
            (ENNReal.ofReal_pos.mpr (pow_pos htr_pos k)).ne'
        have hdenom_top : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) *
            ENNReal.ofReal ((√t * r) ^ k) ≠ (∞ : ℝ≥0∞) :=
          ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
        have hW_eq : varifoldWeight k V (ball (0 : E) (√t * r)) =
            c * (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) *
              ENNReal.ofReal ((√t * r) ^ k)) := by
          rw [← hratio, ENNReal.div_mul_cancel hdenom_ne0 hdenom_top]
        have hpow_split : ENNReal.ofReal ((√t * r) ^ k) =
            ENNReal.ofReal (√t ^ k) * ENNReal.ofReal (r ^ k) := by
          rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg t) k)]
        calc (ENNReal.ofReal (r ^ k))⁻¹ * ∫⁻ p, G p t ∂(V.restrict B)
            = (ENNReal.ofReal (r ^ k))⁻¹ * (ENNReal.ofReal (2 * (1 / 2 - t)) *
                varifoldWeight k V (ball (0 : E) (√t * r))) := by
              rw [← hset, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          _ = (ENNReal.ofReal (r ^ k))⁻¹ * (ENNReal.ofReal (2 * (1 / 2 - t)) *
                (c * (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) *
                  (ENNReal.ofReal (√t ^ k) * ENNReal.ofReal (r ^ k))))) := by
              rw [hW_eq, hpow_split]
          _ = (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * c) *
                (ENNReal.ofReal (2 * (1 / 2 - t)) * ENNReal.ofReal (√t ^ k)) *
                ((ENNReal.ofReal (r ^ k))⁻¹ * ENNReal.ofReal (r ^ k)) := by ac_rfl
          _ = (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * c) *
                (ENNReal.ofReal (2 * (1 / 2 - t)) * ENNReal.ofReal (√t ^ k)) := by
              rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (pow_pos hr k)).ne'
                ENNReal.ofReal_ne_top, mul_one]
      rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
      have hωc_top : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) * c ≠ (∞ : ℝ≥0∞) := by
        have h1lt := (hvar.varifoldVolumeRatio_lt_top (x₀ := 0) (r := 1) one_pos (subset_univ _)).1
        rw [hconst 1 one_pos] at h1lt
        exact ENNReal.mul_ne_top measure_ball_lt_top.ne h1lt.ne
      rw [lintegral_const_mul' _ _ hωc_top]
    intro r₁ hr₁ r₂ hr₂
    have heq := (hofReal r₁ hr₁).trans (hofReal r₂ hr₂).symm
    exact (ENNReal.ofReal_eq_ofReal_iff (smoothedVarifoldMassRatio_nonneg hη_nn _ _ _ hr₁.le)
      (smoothedVarifoldMassRatio_nonneg hη_nn _ _ _ hr₂.le)).mp heq
  -- Hence the radial derivative vanishes at every `r > 0`, forcing `⟪x, ν_s x⟫ = 0` a.e.
  have hae_r (r : ℝ) (hr : 0 < r) :
      ∀ᵐ x ∂(μHE[k].restrict (reducedBoundary volume ⊤ s)),
        x ∈ ball (0 : E) (r / 2) → ⟪x, outerNormal volume ⊤ s x⟫ = 0 := by
    have hd := hstat.hasDerivAt_smoothedVarifoldMassRatio (x₀ := 0) (R := r) (subset_univ _)
      hη_cd hη_supp ⟨hr, le_rfl⟩
    have hconst_nhds : smoothedVarifoldMassRatio η V k 0 =ᶠ[𝓝 r]
        fun _ ↦ smoothedVarifoldMassRatio η V k 0 r := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with ρ hρ
      exact hsm_const ρ hρ r hr
    have hd0 : HasDerivAt (smoothedVarifoldMassRatio η V k 0) 0 r :=
      (hasDerivAt_const r (smoothedVarifoldMassRatio η V k 0 r)).congr_of_eventuallyEq hconst_nhds
    have hzero := hd.unique hd0
    have hcoeff_ne : -2 * (r ^ (k + 3))⁻¹ ≠ 0 := by positivity
    have hint0 :
        ∫ p, deriv η (‖p.1 - 0‖ ^ 2 / r ^ 2) * ‖p.2.orthCompl (p.1 - 0)‖ ^ 2 ∂V = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hcoeff_ne
    have hnonpos (p : E × (E →L[ℝ] E)) :
        deriv η (‖p.1 - 0‖ ^ 2 / r ^ 2) * ‖p.2.orthCompl (p.1 - 0)‖ ^ 2 ≤ 0 := by
      rw [hη_deriv]
      exact mul_nonpos_of_nonpos_of_nonneg
        (by linarith [le_max_right (1 / 2 - ‖p.1 - 0‖ ^ 2 / r ^ 2) 0]) (sq_nonneg _)
    have hint_neg_int : Integrable
        (fun p : E × (E →L[ℝ] E) ↦ -(deriv η (‖p.1 - 0‖ ^ 2 / r ^ 2) *
          ‖p.2.orthCompl (p.1 - 0)‖ ^ 2)) V := by
      let B : Set (E × (E →L[ℝ] E)) := closedBall (0 : E) r ×ˢ univ
      have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet.prod MeasurableSet.univ
      have hB_fin : V B < (∞ : ℝ≥0∞) :=
        hvar.measure_prod_univ_lt_top (isCompact_closedBall 0 r) (subset_univ _)
      have hcont : Continuous (fun p : E × (E →L[ℝ] E) ↦
          -(deriv η (‖p.1 - 0‖ ^ 2 / r ^ 2) * ‖p.2.orthCompl (p.1 - 0)‖ ^ 2)) := by
        have hderiv_cont : Continuous (deriv η) := by
          rw [show deriv η = fun u ↦ -2 * max (1 / 2 - u) 0 from funext hη_deriv]
          fun_prop
        have horth : Continuous (fun p : E × (E →L[ℝ] E) ↦ p.2.orthCompl (p.1 - 0)) := by
          simp_rw [ContinuousLinearMap.orthCompl_apply]
          exact (continuous_fst.sub continuous_const).sub
            (continuous_snd.clm_apply (continuous_fst.sub continuous_const))
        fun_prop
      have hoff : ∀ p ∉ B, -(deriv η (‖p.1 - 0‖ ^ 2 / r ^ 2) *
          ‖p.2.orthCompl (p.1 - 0)‖ ^ 2) = 0 := fun p hp ↦ by
        have hgt : r < ‖p.1‖ := by
          by_contra hle; push Not at hle
          exact hp ⟨by simpa [mem_closedBall, dist_zero_right] using hle, trivial⟩
        have hge : 1 ≤ ‖p.1‖ ^ 2 / r ^ 2 :=
          (one_le_div (pow_pos hr 2)).mpr (pow_le_pow_left₀ hr.le hgt.le 2)
        rw [hη_deriv, sub_zero, max_eq_right (by linarith)]; ring
      have hS_cpt : IsCompact (closedBall (0 : E) r ×ˢ projectionGrassmannian E k) :=
        (isCompact_closedBall 0 r).prod isCompact_projectionGrassmannian
      obtain ⟨M, hM⟩ := hS_cpt.exists_bound_of_continuousOn hcont.continuousOn
      rw [← hvar.restrict_univ_prod_eq_self]
      refine ((integrableOn_const (C := max M 0) (lt_of_le_of_lt (Measure.restrict_apply_le _ _)
        hB_fin).ne).integrable_indicator hB_meas).mono' hcont.aestronglyMeasurable ?_
      filter_upwards
        [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_projectionGrassmannian)]
        with p hp
      by_cases hpB : p ∈ B
      · rw [indicator_of_mem hpB]
        exact (hM p ⟨hpB.1, hp.2⟩).trans (le_max_left _ _)
      · rw [indicator_of_notMem hpB, hoff p hpB, norm_zero]
    have hae_V : ∀ᵐ p ∂V,
        -(deriv η (‖p.1 - 0‖ ^ 2 / r ^ 2) * ‖p.2.orthCompl (p.1 - 0)‖ ^ 2) = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun p ↦ neg_nonneg.mpr (hnonpos p)) hint_neg_int).mp
        (by rw [integral_neg, hint0, neg_zero])
    have hg : Measurable (fun x : E ↦ (x, tangentProj (outerNormalBorel volume ⊤ s x))) :=
      measurable_id.prodMk (continuous_tangentProj.measurable.comp measurable_outerNormalBorel)
    have hae_x := ae_of_ae_map hg.aemeasurable hae_V
    filter_upwards [hae_x, ae_restrict_mem measurableSet_reducedBoundary_measurability]
      with x hx hxR hxb
    rw [mem_ball, dist_zero_right] at hxb
    have hsq_lt : ‖x - 0‖ ^ 2 / r ^ 2 < 1 / 4 := by
      rw [sub_zero, div_lt_iff₀ (pow_pos hr 2)]
      have h1 : ‖x‖ ^ 2 < (r / 2) ^ 2 := pow_lt_pow_left₀ hxb (norm_nonneg _) two_ne_zero
      nlinarith
    have hderiv_neg : deriv η (‖x - 0‖ ^ 2 / r ^ 2) < 0 := by
      rw [hη_deriv]; linarith [le_max_left (1 / 2 - ‖x - 0‖ ^ 2 / r ^ 2) 0]
    have hmul0 : deriv η (‖x - 0‖ ^ 2 / r ^ 2) *
        ‖(tangentProj (outerNormalBorel volume ⊤ s x)).orthCompl (x - 0)‖ ^ 2 = 0 :=
      neg_eq_zero.mp hx
    have horth0 : ‖(tangentProj (outerNormalBorel volume ⊤ s x)).orthCompl (x - 0)‖ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_left hderiv_neg.ne)
    rw [sub_zero, outerNormalBorel_of_mem hxR, norm_tangentProj_orthCompl (norm_outerNormal hxR),
      abs_eq_zero, real_inner_comm] at horth0
    exact horth0
  have hae_all : ∀ᵐ x ∂(μHE[k].restrict (reducedBoundary volume ⊤ s)),
      ∀ n : ℕ, x ∈ ball (0 : E) (((n + 1 : ℝ) * 2) / 2) → ⟪x, outerNormal volume ⊤ s x⟫ = 0 :=
    ae_all_iff.mpr fun n ↦ hae_r ((n + 1 : ℝ) * 2) (by positivity)
  filter_upwards [hae_all] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  refine hx n ?_
  rw [mem_ball, dist_zero_right]; linarith

end MonotonicityRigidity

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Radial orthogonality implies cone invariance**: if `s` has locally finite perimeter on `⊤`
and `⟪x, ν_s x⟫ = 0` for `μHE[m-1]`-a.e. `x ∈ ∂*s`, then `(t • ·)⁻¹' s =ᵐ[volume] s` for all
`t > 0`. -/
theorem HasLocallyFinitePerimeterOn.ae_eq_preimage_smul_of_ae_inner_outerNormal_eq_zero
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s)
    (horth : ∀ᵐ x ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s)),
      ⟪x, outerNormal volume ⊤ s x⟫ = 0) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ((t₀ • ·) ⁻¹' s : Set E) =ᵐ[volume] s := by
  let m := finrank ℝ E
  have hmeas_s : NullMeasurableSet s volume := by
    simpa [Opens.coe_top] using hs.nullMeasurableSet_inter
  have hmeas_ts : NullMeasurableSet ((t₀ • ·) ⁻¹' s : Set E) volume := by
    have heq : ((t₀ • ·) ⁻¹' s : Set E) = (t₀⁻¹ • ·) '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨t₀ • x, hx, inv_smul_smul₀ ht₀.ne' x⟩,
        by rintro ⟨y, hy, rfl⟩; simpa [smul_inv_smul₀ ht₀.ne'] using hy⟩
    rw [heq]
    exact nullMeasurableSet_image_of_diffeo
      (Ψ := fun x : E ↦ t₀ • x) (fun x ↦ smul_inv_smul₀ ht₀.ne' x)
      (fun x ↦ inv_smul_smul₀ ht₀.ne' x)
      (contDiff_const.smul contDiff_id) (continuous_const.smul continuous_id) hmeas_s
  have hdiff_loc : LocallyIntegrable
      (fun x : E ↦ ((t₀ • ·) ⁻¹' s : Set E).indicator (1 : E → ℝ) x - s.indicator 1 x) volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator₀ hmeas_ts).sub
      ((locallyIntegrable_const (1 : ℝ)).indicator₀ hmeas_s)
  have hae_ind : ∀ᵐ x ∂volume,
      ((t₀ • ·) ⁻¹' s : Set E).indicator (1 : E → ℝ) x - s.indicator 1 x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun φ hφ hφc ↦ ?_
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    let f : ℝ → E → ℝ := fun t y ↦ (t ^ m)⁻¹ * φ (t⁻¹ • y)
    let g : ℝ → ℝ := fun t ↦ ∫ y in s, f t y
    have hg_eq (t : ℝ) (ht : 0 < t) :
        g t = ∫ x, φ x * ((t • ·) ⁻¹' s : Set E).indicator 1 x := by
      obtain ⟨s₀, hs₀_meas, hs₀_ae⟩ := hmeas_s
      have hts_ae : ((t • ·) ⁻¹' s : Set E) =ᵐ[volume] ((t • ·) ⁻¹' s₀ : Set E) := by
        have h1 : ((t • ·) ⁻¹' s : Set E) = (t⁻¹ • ·) '' s := by
          ext x
          exact ⟨fun hx ↦ ⟨t • x, hx, inv_smul_smul₀ ht.ne' x⟩,
            by rintro ⟨y, hy, rfl⟩; simpa [smul_inv_smul₀ ht.ne'] using hy⟩
        have h2 : ((t • ·) ⁻¹' s₀ : Set E) = (t⁻¹ • ·) '' s₀ := by
          ext x
          exact ⟨fun hx ↦ ⟨t • x, hx, inv_smul_smul₀ ht.ne' x⟩,
            by rintro ⟨y, hy, rfl⟩; simpa [smul_inv_smul₀ ht.ne'] using hy⟩
        rw [h1, h2]
        have hdiff : ((t⁻¹ • ·) '' s) ∆ ((t⁻¹ • ·) '' s₀) = (t⁻¹ • ·) '' (s ∆ s₀) := by
          ext y
          constructor
          · rintro (⟨⟨x, hx, rfl⟩, hnt⟩ | ⟨⟨x, hx, rfl⟩, hns⟩)
            · exact ⟨x, Or.inl ⟨hx, fun h ↦ hnt ⟨x, h, rfl⟩⟩, rfl⟩
            · exact ⟨x, Or.inr ⟨hx, fun h ↦ hns ⟨x, h, rfl⟩⟩, rfl⟩
          · rintro ⟨x, (⟨hx, hnt⟩ | ⟨hx, hns⟩), rfl⟩
            · exact Or.inl ⟨⟨x, hx, rfl⟩, fun ⟨x', hx', heq⟩ ↦
                hnt ((smul_right_injective E (inv_ne_zero ht.ne') heq) ▸ hx')⟩
            · exact Or.inr ⟨⟨x, hx, rfl⟩, fun ⟨x', hx', heq⟩ ↦
                hns ((smul_right_injective E (inv_ne_zero ht.ne') heq) ▸ hx')⟩
        have h0 : volume (s ∆ s₀) = 0 := measure_symmDiff_eq_zero_iff.mpr hs₀_ae
        exact measure_symmDiff_eq_zero_iff.mp (hdiff ▸
          volume_image_eq_zero_of_volume_eq_zero (contDiff_const.smul contDiff_id)
            (smul_right_injective E (inv_ne_zero ht.ne')) h0)
      have himg : (fun x : E ↦ t • x) '' ((t • ·) ⁻¹' s₀) = s₀ := by
        ext y; exact ⟨fun ⟨x, hx, hy⟩ ↦ hy ▸ hx, fun hy ↦ ⟨t⁻¹ • y, by simp [smul_smul,
          mul_inv_cancel₀ ht.ne', hy], by simp [smul_smul, mul_inv_cancel₀ ht.ne']⟩⟩
      have hcov := integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
        (hs₀_meas.preimage (continuous_const_smul t).measurable)
        (f := fun x : E ↦ t • x) (f' := fun _ ↦ t • ContinuousLinearMap.id ℝ E)
        (fun x _ ↦ ((hasFDerivAt_id x).const_smul t).hasFDerivWithinAt)
        (smul_right_injective E ht.ne').injOn (f t)
      rw [himg] at hcov
      have hdet_t : |(t • ContinuousLinearMap.id ℝ E).det| = t ^ m := by
        rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.coe_id, LinearMap.det_smul, LinearMap.det_id, mul_one,
          abs_of_pos (pow_pos ht m)]
      calc g t = ∫ y in s₀, f t y := setIntegral_congr_set hs₀_ae
        _ = ∫ x in (t • ·) ⁻¹' s₀, φ x := by
            rw [hcov]
            refine setIntegral_congr_fun
              (hs₀_meas.preimage (continuous_const_smul t).measurable) fun x _ ↦ ?_
            simp only [f, smul_eq_mul, hdet_t, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
            field_simp [pow_ne_zero m ht.ne']
        _ = ∫ x, φ x * ((t • ·) ⁻¹' s₀ : Set E).indicator 1 x := by
            rw [← integral_indicator
              (hs₀_meas.preimage (continuous_const_smul t).measurable)]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            by_cases hx : x ∈ (t • ·) ⁻¹' s₀ <;> simp [hx]
        _ = ∫ x, φ x * ((t • ·) ⁻¹' s : Set E).indicator 1 x := by
            refine integral_congr_ae ?_
            filter_upwards [hts_ae] with x hx
            by_cases h1 : x ∈ (t • ·) ⁻¹' s
            · have h2 : x ∈ (t • ·) ⁻¹' s₀ := hx.mp h1; simp [h1, h2]
            · have h2 : x ∉ (t • ·) ⁻¹' s₀ := fun h ↦ h1 (hx.mpr h); simp [h1, h2]
    have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g 0 t := by
      intro t ht
      rw [mem_Ioi] at ht
      let a : ℝ := t / 2
      let b : ℝ := 2 * t
      have ha : 0 < a := half_pos ht
      have hab : a < t ∧ t < b := ⟨half_lt_self ht, lt_two_mul_self ht⟩
      obtain ⟨R₀, hR₀_pos, hR₀⟩ : ∃ R₀ > 0, tsupport φ ⊆ closedBall (0 : E) R₀ := by
        obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : E)
        exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
      let R : ℝ := b * R₀
      let K_R : Set E := closedBall (0 : E) R
      let fp : ℝ → E → ℝ := fun r y ↦
        -(r ^ (m + 1))⁻¹ * ((m : ℝ) * φ (r⁻¹ • y) + r⁻¹ * fderiv ℝ φ (r⁻¹ • y) y)
      have hfp_deriv : ∀ r ∈ Ioo a b, ∀ y : E, HasDerivAt (fun u ↦ f u y) (fp r y) r := by
        intro r hr y
        have hr0 : 0 < r := ha.trans hr.1
        have hd1 : HasDerivAt (fun u : ℝ ↦ (u ^ m)⁻¹) (-(m : ℝ) * (r ^ (m + 1))⁻¹) r := by
          refine ((hasDerivAt_pow m r).inv (pow_ne_zero m hr0.ne')).congr_deriv ?_
          cases m with
          | zero => simp
          | succ k => simp only [Nat.add_sub_cancel]; field_simp [hr0.ne']; ring
        have hd2 : HasDerivAt (fun u : ℝ ↦ φ (u⁻¹ • y))
            (-(r ^ 2)⁻¹ * fderiv ℝ φ (r⁻¹ • y) y) r := by
          have hsm : HasDerivAt (fun u : ℝ ↦ u⁻¹ • y) (-(r ^ 2)⁻¹ • y) r :=
            (hasDerivAt_inv hr0.ne').smul_const y
          have hc := (hφ1.differentiable one_ne_zero (r⁻¹ • y)).hasFDerivAt.comp_hasDerivAt r hsm
          simpa [Function.comp_def, map_smul, smul_eq_mul] using hc
        refine (hd1.mul hd2).congr_deriv ?_
        simp only [fp]; field_simp [hr0.ne']; ring
      have hfp_off : ∀ r ∈ Icc a b, ∀ y ∉ K_R, fp r y = 0 := fun r hr y hy ↦ by
        have hr0 : 0 < r := ha.trans_le hr.1
        have hnot : r⁻¹ • y ∉ tsupport φ := fun hmem ↦ hy <| by
          have h1 : ‖r⁻¹ • y‖ ≤ R₀ := by
            simpa [mem_closedBall, dist_zero_right] using hR₀ hmem
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0)] at h1
          have h2 : ‖y‖ ≤ r * R₀ := by rwa [inv_mul_le_iff₀ hr0] at h1
          rw [mem_closedBall, dist_zero_right]
          exact h2.trans (mul_le_mul_of_nonneg_right hr.2 hR₀_pos.le)
        have hφ0 : φ =ᶠ[𝓝 (r⁻¹ • y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
        simp [fp, hφ0.eq_of_nhds, hφ0.fderiv_eq]
      have hfp_cont : ContinuousOn (fun q : ℝ × E ↦ fp q.1 q.2) (Icc a b ×ˢ K_R) := by
        have hinv : ContinuousOn (fun q : ℝ × E ↦ q.1⁻¹) (Icc a b ×ˢ K_R) :=
          continuousOn_fst.inv₀ fun q hq ↦ (ha.trans_le hq.1.1).ne'
        have h1 : ContinuousOn (fun q : ℝ × E ↦ q.1⁻¹ • q.2) (Icc a b ×ˢ K_R) :=
          hinv.smul continuousOn_snd
        have h2 : ContinuousOn (fun q : ℝ × E ↦ -(q.1 ^ (m + 1))⁻¹) (Icc a b ×ˢ K_R) :=
          ((continuousOn_fst.pow (m + 1)).inv₀ (s := Icc a b ×ˢ K_R) fun q hq ↦
            pow_ne_zero _ (ha.trans_le hq.1.1).ne').neg
        refine h2.mul ((continuousOn_const.mul (hφ1.continuous.comp_continuousOn h1)).add ?_)
        exact hinv.mul
          (((hφ1.continuous_fderiv one_ne_zero).comp_continuousOn h1).clm_apply continuousOn_snd)
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc.prod (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn hfp_cont
      have hdom : Integrable (K_R.indicator fun _ ↦ max C 0) (volume.restrict s) :=
        ((integrableOn_const (lt_of_le_of_lt (Measure.restrict_apply_le _ _)
          measure_closedBall_lt_top).ne).integrable_indicator isClosed_closedBall.measurableSet)
      have hf_meas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (f r) (volume.restrict s) := by
        filter_upwards [isOpen_Ioo.mem_nhds hab] with r hr
        exact (continuous_const.mul (hφ1.continuous.comp
          (continuous_const.smul continuous_id))).aestronglyMeasurable
      have hft_int : Integrable (f t) (volume.restrict s) := by
        have hcont : Continuous (f t) :=
          continuous_const.mul (hφ1.continuous.comp (continuous_const.smul continuous_id))
        have hcs : HasCompactSupport (f t) :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦ by
            by_contra hyK
            have hnot : t⁻¹ • y ∉ tsupport φ := fun hmem ↦ hyK <| by
              have h1 : ‖t⁻¹ • y‖ ≤ R₀ := by
                simpa [mem_closedBall, dist_zero_right] using hR₀ hmem
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at h1
              have h2 : ‖y‖ ≤ t * R₀ := by rwa [inv_mul_le_iff₀ ht] at h1
              rw [mem_closedBall, dist_zero_right]
              exact h2.trans (mul_le_mul_of_nonneg_right hab.2.le hR₀_pos.le)
            exact hy (by simp [f, image_eq_zero_of_notMem_tsupport hnot])
        exact (hcont.integrable_of_hasCompactSupport hcs).restrict
      have hfp_meas : AEStronglyMeasurable (fp t) (volume.restrict s) := by
        have h1 : Continuous (fun y : E ↦ t⁻¹ • y) := continuous_const.smul continuous_id
        exact (continuous_const.mul ((continuous_const.mul (hφ1.continuous.comp h1)).add
          (continuous_const.mul (((hφ1.continuous_fderiv one_ne_zero).comp h1).clm_apply
            continuous_id)))).aestronglyMeasurable
      let ε_t : ℝ := min (t - a) (b - t)
      have hε_t : 0 < ε_t := lt_min (sub_pos.mpr hab.1) (sub_pos.mpr hab.2)
      have hball_sub : ball t ε_t ⊆ Ioo a b := fun r hr ↦ by
        rw [mem_ball, Real.dist_eq, abs_lt] at hr
        exact ⟨by linarith [min_le_left (t - a) (b - t)],
          by linarith [min_le_right (t - a) (b - t)]⟩
      have hdg := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := fp)
        (ball_mem_nhds t hε_t) hf_meas hft_int hfp_meas
        (Eventually.of_forall fun y r hr ↦ by
          have hrI : r ∈ Icc a b := Ioo_subset_Icc_self (hball_sub hr)
          by_cases hyK : y ∈ K_R
          · rw [indicator_of_mem hyK]
            exact (hC (r, y) ⟨hrI, hyK⟩).trans (le_max_left _ _)
          · rw [indicator_of_notMem hyK, hfp_off r hrI y hyK, norm_zero])
        hdom (Eventually.of_forall fun y r hr ↦ hfp_deriv r (hball_sub hr) y)
      let W : E → E := fun y ↦ φ (t⁻¹ • y) • y
      have hW_cd : ContDiff ℝ 1 W :=
        (hφ1.comp (contDiff_const.smul contDiff_id)).smul contDiff_id
      have hW_hc : HasCompactSupport W :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun y hy ↦ by
          by_contra hyK
          have hnot : t⁻¹ • y ∉ tsupport φ := fun hmem ↦ hyK <| by
            have h1 : ‖t⁻¹ • y‖ ≤ R₀ := by
              simpa [mem_closedBall, dist_zero_right] using hR₀ hmem
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at h1
            have h2 : ‖y‖ ≤ t * R₀ := by rwa [inv_mul_le_iff₀ ht] at h1
            rw [mem_closedBall, dist_zero_right]
            exact h2.trans (mul_le_mul_of_nonneg_right hab.2.le hR₀_pos.le)
          exact hy (by simp [W, image_eq_zero_of_notMem_tsupport hnot])
      have hdiv_W (y : E) :
          LinearMap.trace ℝ E (fderiv ℝ W y : E →ₗ[ℝ] E) =
            (m : ℝ) * φ (t⁻¹ • y) + t⁻¹ * fderiv ℝ φ (t⁻¹ • y) y := by
        have hcomp : fderiv ℝ (fun z ↦ φ (t⁻¹ • z)) y = t⁻¹ • fderiv ℝ φ (t⁻¹ • y) := by
          have h1 := (hφ1.differentiable one_ne_zero (t⁻¹ • y)).hasFDerivAt.comp y
            ((hasFDerivAt_id y).const_smul t⁻¹)
          rw [show (fun z ↦ φ (t⁻¹ • z)) = φ ∘ fun z ↦ t⁻¹ • z from rfl, h1.fderiv]
          ext v; simp
        have htr := trace_fderiv_smul (χ := fun z ↦ φ (t⁻¹ • z)) (φ := id)
          ((hφ1.comp (contDiff_const.smul contDiff_id)).differentiable one_ne_zero y)
          differentiableAt_id
        change LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ φ (t⁻¹ • z) • id z) y : E →ₗ[ℝ] E) = _
        rw [htr, fderiv_id, ContinuousLinearMap.coe_id, LinearMap.trace_id, hcomp, smul_apply,
          smul_eq_mul, id_eq, mul_comm (φ _)]
      have hgg_W :=
        hs.integral_trace_fderiv_eq_integral_inner_outerNormal hW_cd hW_hc (subset_univ _)
      have hW_zero : ∫ y in s, fp t y = 0 := by
        have heq : (fun y ↦ fp t y) = fun y ↦
            -(t ^ (m + 1))⁻¹ * LinearMap.trace ℝ E (fderiv ℝ W y : E →ₗ[ℝ] E) := by
          ext y; rw [hdiv_W]
        rw [heq, integral_const_mul, hgg_W]
        have hinner0 : ∫ y in reducedBoundary volume ⊤ s, ⟪W y, outerNormal volume ⊤ s y⟫
            ∂μHE[finrank ℝ E - 1] = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [horth] with y hy
          simp [W, real_inner_smul_left, hy]
        rw [hinner0, mul_zero]
      exact hW_zero ▸ hdg.2
    have hgt₀_eq_g1 : g t₀ = g 1 :=
      (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [fderivWithin_of_isOpen isOpen_Ioi ht, (hg_deriv t ht).hasFDerivAt.fderiv]; simp)
        ht₀ one_pos
    have hint1 : Integrable (fun x ↦ φ x * ((t₀ • ·) ⁻¹' s : Set E).indicator 1 x) volume :=
      (hφ1.continuous.integrable_of_hasCompactSupport hφc).norm.mono'
        (hφ1.continuous.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator₀ hmeas_ts))
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ (t₀ • ·) ⁻¹' s <;> simp [hx])
    have hint2 : Integrable (fun x ↦ φ x * s.indicator 1 x) volume :=
      (hφ1.continuous.integrable_of_hasCompactSupport hφc).norm.mono'
        (hφ1.continuous.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator₀ hmeas_s))
        (Eventually.of_forall fun x ↦ by
          by_cases hx : x ∈ s <;> simp [hx])
    have hg1 : g 1 = ∫ x, φ x * s.indicator 1 x := by simpa using hg_eq 1 one_pos
    calc ∫ x, φ x • (((t₀ • ·) ⁻¹' s : Set E).indicator (1 : E → ℝ) x - s.indicator 1 x)
        = ∫ x, (φ x * ((t₀ • ·) ⁻¹' s : Set E).indicator 1 x - φ x * s.indicator 1 x) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_); simp [mul_sub]
      _ = g t₀ - g 1 := by rw [integral_sub hint1 hint2, hg_eq t₀ ht₀, hg1]
      _ = 0 := sub_eq_zero.mpr hgt₀_eq_g1
  refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null ?_ (ae_iff.mp hae_ind))
  intro x hx
  simp only [mem_symmDiff] at hx
  simp only [mem_ofPred_eq]
  rcases hx with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2]

end

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

section MonotonicityRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Monotonicity rigidity theorem**: a global perimeter minimizer in `E` (`1 ≤ finrank ℝ E`)
whose perimeter volume ratio at `0` is constant on `Ioi 0` is a cone (`(t • ·)⁻¹' s =ᵐ s` for all
`t > 0`). -/
theorem IsPerimeterMinimizerOn.ae_eq_preimage_smul_of_const_varifoldVolumeRatio
    (hdim : 1 ≤ finrank ℝ E) {s : Set E} (hs : IsPerimeterMinimizerOn (⊤ : Opens E) s) {c : ℝ≥0∞}
    (hconst : ∀ r > 0, varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ s) 0 r = c)
    {t : ℝ} (ht : 0 < t) :
    ((t • ·) ⁻¹' s : Set E) =ᵐ[volume] s :=
  hs.1.ae_eq_preimage_smul_of_ae_inner_outerNormal_eq_zero
    (hs.ae_inner_outerNormal_eq_zero_of_const_varifoldVolumeRatio hdim hconst) ht

end MonotonicityRigidity

/-! ### Part 2: Diagonal Compactness, Tangent Cones, and Blow-Down Cones -/

section TangentAndBlowdownCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `s` is a perimeter minimizer on every ball `ball 0 (N + 1)` (`N : ℕ`), then `s` is a global
perimeter minimizer on `⊤`. -/
theorem isPerimeterMinimizerOn_top_of_forall_ball {s : Set E}
    (hB : ∀ N : ℕ, IsPerimeterMinimizerOn ⟨ball (0 : E) (N + 1 : ℝ), isOpen_ball⟩ s) :
    IsPerimeterMinimizerOn (⊤ : Opens E) s := by
  have hloc : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) s := by
    refine ⟨?_, fun K hK _ ↦ ?_⟩
    · intro x _
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      have hxN : x ∈ ball (0 : E) (N + 1 : ℝ) := by rw [mem_ball, dist_zero_right]; linarith
      obtain ⟨t, ht, hint⟩ := (hB N).1.locallyIntegrableOn x hxN
      exact ⟨t, mem_nhdsWithin_of_mem_nhds
        (isOpen_ball.mem_nhds hxN |> fun h ↦ mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
          |>.elim fun U ⟨hU, hUt⟩ ↦ mem_of_superset (Filter.inter_mem hU h) hUt), hint⟩
    · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
      obtain ⟨N, hN⟩ := exists_nat_gt R
      have hKN : K ⊆ ball (0 : E) (N + 1 : ℝ) :=
        hR.trans (closedBall_subset_ball (by linarith))
      exact (hB N).1.exists_opens_totalVariationOn_ne_top hK hKN
  refine ⟨hloc, fun t K ht hK _ hdiff V hKV _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt R
  have hKN (M : ℕ) (hM : N₀ ≤ M) : K ⊆ ball (0 : E) (M + 1 : ℝ) :=
    hR.trans (closedBall_subset_ball (by
      have : (N₀ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
      linarith))
  let W : ℕ → Opens E := fun k ↦ V ⊓ ⟨ball (0 : E) ((N₀ + k : ℕ) + 1 : ℝ), isOpen_ball⟩
  have hdir : Directed (· ≤ ·) W := fun k₁ k₂ ↦ by
    refine ⟨max k₁ k₂, ?_, ?_⟩
    · exact inf_le_inf_left V (ball_subset_ball (by
        have hle : N₀ + k₁ + 1 ≤ N₀ + max k₁ k₂ + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_left (le_max_left k₁ k₂) N₀) 1
        exact_mod_cast hle))
    · exact inf_le_inf_left V (ball_subset_ball (by
        have hle : N₀ + k₂ + 1 ≤ N₀ + max k₁ k₂ + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_left (le_max_right k₁ k₂) N₀) 1
        exact_mod_cast hle))
  have hsup : (⨆ k : ℕ, W k) = V := by
    apply le_antisymm
    · exact iSup_le fun k ↦ inf_le_left
    · intro x hxV
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      refine Opens.mem_iSup.mpr ⟨k, hxV, ?_⟩
      change x ∈ ball (0 : E) ((N₀ + k : ℕ) + 1 : ℝ)
      rw [mem_ball, dist_zero_right]
      have : (k : ℝ) ≤ ((N₀ + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left k N₀
      linarith
  rw [← hsup, perimeter_iSup hdir]
  refine iSup_le fun k ↦ ?_
  have hdiff_k : volume ((s ∆ t) ∩ (ball (0 : E) ((N₀ + k : ℕ) + 1 : ℝ) \ K)) = 0 :=
    measure_mono_null (inter_subset_inter_right _ (sdiff_subset_sdiff_left (subset_univ _))) hdiff
  have hmin_k := (hB (N₀ + k)).2 t K ht hK (hKN (N₀ + k) (Nat.le_add_right N₀ k)) hdiff_k (W k)
    (subset_inter hKV (hKN (N₀ + k) (Nat.le_add_right N₀ k))) inf_le_right
  exact hmin_k.trans (perimeter_mono (le_iSup W k))

/-- **Cantor diagonal compactness on exhausting balls**: if `Eseq k` is a perimeter minimizer on
`ball 0 (R k)` with `R k → ∞`, then a subsequence converges locally in measure on all of `E` to a
measurable global perimeter minimizer `C`. -/
theorem exists_global_subseq_isPerimeterMinimizerOn {Eseq : ℕ → Set E} {R : ℕ → ℝ}
    (hR_top : Tendsto R atTop atTop)
    (hmin : ∀ k, IsPerimeterMinimizerOn ⟨ball (0 : E) (R k), isOpen_ball⟩ (Eseq k)) :
    ∃ (C : Set E), MeasurableSet C ∧ IsPerimeterMinimizerOn (⊤ : Opens E) C ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ K, IsCompact K → Tendsto (fun j ↦ volume ((Eseq (φ j) ∆ C) ∩ K)) atTop (𝓝 0) := by
  let B : ℕ → Opens E := fun N ↦ ⟨ball (0 : E) (N + 1 : ℝ), isOpen_ball⟩
  have hstep : ∀ (N : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ (τ : ℕ → ℕ) (F : Set E), StrictMono τ ∧ (∀ j, (N + 1 : ℝ) ≤ R (σ (τ j))) ∧
        MeasurableSet F ∧
        ∀ K, IsCompact K → K ⊆ B N →
          Tendsto (fun j ↦ volume ((Eseq (σ (τ j)) ∆ F) ∩ K)) atTop (𝓝 0) := by
    intro N σ hσ
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((hR_top.comp hσ.tendsto_atTop)
      (Ici_mem_atTop (N + 1 : ℝ)))
    have hmin_shift (j : ℕ) : IsPerimeterMinimizerOn (B N) (Eseq (σ (j + j₀))) :=
      (hmin (σ (j + j₀))).mono_opens (ball_subset_ball (hj₀ (j + j₀) (Nat.le_add_left j₀ j)))
    obtain ⟨F, hF_meas, _, ψ, hψ_mono, hψ_lim⟩ :=
      exists_subseq_isPerimeterMinimizerOn_of_isPerimeterMinimizerOn hmin_shift
    refine ⟨fun j ↦ ψ j + j₀, F, fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) j₀,
      fun j ↦ hj₀ _ (Nat.le_add_left j₀ (ψ j)), hF_meas, hψ_lim⟩
  let StepData (N : ℕ) :=
    { d : (ℕ → ℕ) × Set E // StrictMono d.1 ∧ (∀ j, (N + 1 : ℝ) ≤ R (d.1 j)) ∧
      MeasurableSet d.2 ∧
      ∀ K, IsCompact K → K ⊆ B N →
        Tendsto (fun j ↦ volume ((Eseq (d.1 j) ∆ d.2) ∩ K)) atTop (𝓝 0) }
  let build : (N : ℕ) → StepData N := Nat.rec (motive := StepData)
    (let h := hstep 0 id strictMono_id;
      ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
        (Classical.choose_spec (Classical.choose_spec h)).1,
        (Classical.choose_spec (Classical.choose_spec h)).2.1,
        (Classical.choose_spec (Classical.choose_spec h)).2.2.1,
        (Classical.choose_spec (Classical.choose_spec h)).2.2.2⟩)
    (fun N prev ↦
      let h := hstep (N + 1) prev.val.1 prev.property.1;
      ⟨(prev.val.1 ∘ Classical.choose h, Classical.choose (Classical.choose_spec h)),
        prev.property.1.comp (Classical.choose_spec (Classical.choose_spec h)).1,
        (Classical.choose_spec (Classical.choose_spec h)).2.1,
        (Classical.choose_spec (Classical.choose_spec h)).2.2.1,
        (Classical.choose_spec (Classical.choose_spec h)).2.2.2⟩)
  let σ : ℕ → ℕ → ℕ := fun N ↦ (build N).val.1
  let F : ℕ → Set E := fun N ↦ (build N).val.2
  have hσ_mono (N : ℕ) : StrictMono (σ N) := (build N).property.1
  have hσ_R (N j : ℕ) : (N + 1 : ℝ) ≤ R (σ N j) := (build N).property.2.1 j
  have hF_meas (N : ℕ) : MeasurableSet (F N) := (build N).property.2.2.1
  have hF_lim (N : ℕ) : ∀ K, IsCompact K → K ⊆ B N →
      Tendsto (fun j ↦ volume ((Eseq (σ N j) ∆ F N) ∩ K)) atTop (𝓝 0) := (build N).property.2.2.2
  have hσ_step (N : ℕ) : ∃ τ : ℕ → ℕ, StrictMono τ ∧ σ (N + 1) = σ N ∘ τ := by
    let h := hstep (N + 1) (build N).val.1 (build N).property.1
    exact ⟨Classical.choose h, (Classical.choose_spec (Classical.choose_spec h)).1, rfl⟩
  have hσ_sub : ∀ N M, N ≤ M → ∃ τ : ℕ → ℕ, StrictMono τ ∧ σ M = σ N ∘ τ := by
    intro N M hNM
    induction hNM with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step M hNM ih =>
      obtain ⟨τ₁, hτ₁, h1⟩ := ih
      obtain ⟨τ₂, hτ₂, h2⟩ := hσ_step M
      exact ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, by rw [h2, h1]; rfl⟩
  have hF_compat : ∀ N M, N ≤ M → ∀ K, IsCompact K → K ⊆ B N →
      volume ((F M ∆ F N) ∩ K) = 0 := by
    intro N M hNM K hK hKN
    obtain ⟨τ, hτ, hσM⟩ := hσ_sub N M hNM
    have hKM : K ⊆ B M := hKN.trans (ball_subset_ball (by
      have : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM; linarith))
    have h1 := hF_lim M K hK hKM
    have h2 : Tendsto (fun j ↦ volume ((Eseq (σ M j) ∆ F N) ∩ K)) atTop (𝓝 0) := by
      rw [hσM]; exact (hF_lim N K hK hKN).comp hτ.tendsto_atTop
    have hle (j : ℕ) : volume ((F M ∆ F N) ∩ K) ≤
        volume ((Eseq (σ M j) ∆ F M) ∩ K) + volume ((Eseq (σ M j) ∆ F N) ∩ K) := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x ⟨hFMN, hxK⟩
      by_cases hx : x ∈ Eseq (σ M j)
      · simp only [mem_symmDiff] at hFMN
        rcases hFMN with ⟨hM, hnN⟩ | ⟨hN, hnM⟩
        · exact Or.inr ⟨Or.inl ⟨hx, hnN⟩, hxK⟩
        · exact Or.inl ⟨Or.inl ⟨hx, hnM⟩, hxK⟩
      · simp only [mem_symmDiff] at hFMN
        rcases hFMN with ⟨hM, hnN⟩ | ⟨hN, hnM⟩
        · exact Or.inl ⟨Or.inr ⟨hM, hx⟩, hxK⟩
        · exact Or.inr ⟨Or.inr ⟨hN, hx⟩, hxK⟩
    have hsum : Tendsto (fun j ↦ volume ((Eseq (σ M j) ∆ F M) ∩ K) +
        volume ((Eseq (σ M j) ∆ F N) ∩ K)) atTop (𝓝 0) := by
      simpa using h1.add h2
    exact le_antisymm (ge_of_tendsto hsum (Eventually.of_forall hle)) zero_le
  let shell : ℕ → Set E := fun N ↦ ball (0 : E) (N + 1 : ℝ) \ ball (0 : E) (N : ℝ)
  let C : Set E := ⋃ N : ℕ, F N ∩ shell N
  have hC_meas : MeasurableSet C := MeasurableSet.iUnion fun N ↦
    (hF_meas N).inter (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
  have hC_eq_F (N : ℕ) (K : Set E) (hK : IsCompact K) (hKN : K ⊆ B N) :
      volume ((C ∆ F N) ∩ K) = 0 := by
    have hsub : (C ∆ F N) ∩ K ⊆
        ⋃ M ∈ ((Finset.range (N + 1) : Finset ℕ) : Set ℕ), (F M ∆ F N) ∩ (K ∩ shell M) := by
      intro x ⟨hCF, hxK⟩
      have hxN : ‖x‖ < (N.succ : ℝ) := by
        simpa [B, mem_ball, dist_zero_right, Nat.cast_succ] using hKN hxK
      let M : ℕ := ⌊‖x‖⌋₊
      have hMN : M ≤ N := Nat.lt_succ_iff.mp ((Nat.floor_lt (norm_nonneg x)).mpr hxN)
      have hx_shell : x ∈ shell M := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_zero_right]; exact Nat.lt_floor_add_one ‖x‖
        · rw [mem_ball, dist_zero_right, not_lt]; exact Nat.floor_le (norm_nonneg x)
      have hx_other (M' : ℕ) (hM' : M' ≠ M) : x ∉ shell M' := fun h ↦ by
        rcases lt_or_gt_of_ne hM' with hlt | hgt
        · have h1 : (M' + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt
          have h2 : ‖x‖ < M' + 1 := by simpa [mem_ball, dist_zero_right] using h.1
          have h3 : (M : ℝ) ≤ ‖x‖ := Nat.floor_le (norm_nonneg x)
          linarith
        · have h1 : (M + 1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hgt
          have h2 : (M' : ℝ) ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right, not_lt] using h.2
          have h3 : ‖x‖ < M + 1 := Nat.lt_floor_add_one ‖x‖
          linarith
      have hxC_iff : x ∈ C ↔ x ∈ F M := by
        simp only [C, mem_iUnion, mem_inter_iff]
        exact ⟨fun ⟨M', hFM', hsM'⟩ ↦ by
            by_cases hEq : M' = M
            · exact hEq ▸ hFM'
            · exact absurd hsM' (hx_other M' hEq),
          fun hFM ↦ ⟨M, hFM, hx_shell⟩⟩
      refine mem_iUnion₂.mpr ⟨M, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hMN)),
        ?_, hxK, hx_shell⟩
      simp only [mem_symmDiff] at hCF ⊢
      tauto
    refine measure_mono_null hsub ?_
    rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
    intro M hM
    have hMN : M ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hM))
    have hshell_sub : (F M ∆ F N) ∩ (K ∩ shell M) ⊆
        ⋃ k : ℕ, (F M ∆ F N) ∩ (K ∩ closedBall (0 : E) ((M + 1 : ℝ) - (k + 2 : ℝ)⁻¹)) := by
      intro y ⟨hFMN, hyK, hyS⟩
      have hyn : ‖y‖ < M + 1 := by simpa [mem_ball, dist_zero_right] using hyS.1
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hyn)
      refine mem_iUnion.mpr ⟨k, hFMN, hyK, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      have hle : ((k + 2 : ℝ)⁻¹) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
        rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
      linarith
    refine measure_mono_null hshell_sub (measure_iUnion_null fun k ↦ ?_)
    have hL_cpt : IsCompact (K ∩ closedBall (0 : E) ((M + 1 : ℝ) - (k + 2 : ℝ)⁻¹)) :=
      hK.inter_right isClosed_closedBall
    have hL_sub : K ∩ closedBall (0 : E) ((M + 1 : ℝ) - (k + 2 : ℝ)⁻¹) ⊆ B M := fun y hy ↦ by
      have hyn : ‖y‖ ≤ (M + 1 : ℝ) - (k + 2 : ℝ)⁻¹ := by
        simpa [mem_closedBall, dist_zero_right] using hy.2
      have hinv : (0 : ℝ) < (k + 2 : ℝ)⁻¹ := by positivity
      change y ∈ ball (0 : E) (M + 1 : ℝ)
      rw [mem_ball, dist_zero_right]; linarith
    simpa only [symmDiff_comm (F M) (F N)] using hF_compat M N hMN _ hL_cpt hL_sub
  let φ : ℕ → ℕ := fun j ↦ σ j j
  have hφ_mono : StrictMono φ := by
    intro a b hab
    obtain ⟨τ, hτ, hσb⟩ := hσ_sub a b hab.le
    have hlt : a < τ b := hab.trans_le (hτ.id_le b)
    change σ a a < σ b b
    rw [hσb, Function.comp_apply]
    exact hσ_mono a hlt
  have hφ_lim : ∀ K, IsCompact K →
      Tendsto (fun j ↦ volume ((Eseq (φ j) ∆ C) ∩ K)) atTop (𝓝 0) := by
    intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
    obtain ⟨N, hN⟩ := exists_nat_gt R₀
    have hKN : K ⊆ B N := hR₀.trans (closedBall_subset_ball (by linarith))
    have hlim_FN : Tendsto (fun j ↦ volume ((Eseq (φ j) ∆ F N) ∩ K)) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_atTop_zero]
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := (ENNReal.tendsto_atTop_zero.mp (hF_lim N K hK hKN)) ε hε
      refine ⟨max N M₀, fun j hj ↦ ?_⟩
      obtain ⟨τ, hτ, hσj⟩ := hσ_sub N j (le_trans (le_max_left _ _) hj)
      have hτj : M₀ ≤ τ j := le_trans (le_max_right _ _) (hj.trans (hτ.id_le j))
      have hφj : φ j = σ N (τ j) := by change σ j j = _; rw [hσj]; rfl
      rw [hφj]
      exact hM₀ (τ j) hτj
    have htri (j : ℕ) :
        volume ((Eseq (φ j) ∆ C) ∩ K) ≤ volume ((Eseq (φ j) ∆ F N) ∩ K) := by
      calc volume ((Eseq (φ j) ∆ C) ∩ K)
          ≤ volume (((Eseq (φ j) ∆ F N) ∩ K) ∪ ((C ∆ F N) ∩ K)) := by
            refine measure_mono fun x ⟨hxEC, hxK⟩ ↦ ?_
            by_cases hxF : x ∈ F N
            · simp only [mem_symmDiff] at hxEC
              rcases hxEC with ⟨hE, hnC⟩ | ⟨hC, hnE⟩
              · exact Or.inr ⟨Or.inr ⟨hxF, hnC⟩, hxK⟩
              · exact Or.inl ⟨Or.inr ⟨hxF, hnE⟩, hxK⟩
            · simp only [mem_symmDiff] at hxEC
              rcases hxEC with ⟨hE, hnC⟩ | ⟨hC, hnE⟩
              · exact Or.inl ⟨Or.inl ⟨hE, hxF⟩, hxK⟩
              · exact Or.inr ⟨Or.inl ⟨hC, hxF⟩, hxK⟩
        _ ≤ volume ((Eseq (φ j) ∆ F N) ∩ K) + volume ((C ∆ F N) ∩ K) := measure_union_le _ _
        _ = volume ((Eseq (φ j) ∆ F N) ∩ K) := by rw [hC_eq_F N K hK hKN, add_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_FN (fun _ ↦ bot_le) htri
  have hC_min : IsPerimeterMinimizerOn (⊤ : Opens E) C := by
    refine isPerimeterMinimizerOn_top_of_forall_ball fun N ↦ ?_
    have hmin_shift (j : ℕ) : IsPerimeterMinimizerOn (B N) (Eseq (φ (j + N))) := by
      have hRN : (N + 1 : ℝ) ≤ R (φ (j + N)) := by
        have h1 := hσ_R (j + N) (j + N)
        have h2 : (N + 1 : ℝ) ≤ ((j + N : ℕ) + 1 : ℝ) := by
          exact_mod_cast Nat.le_add_left (N + 1) j
        exact h2.trans h1
      exact (hmin (φ (j + N))).mono_opens (ball_subset_ball hRN)
    exact isPerimeterMinimizerOn_of_tendsto_measure_symmDiff hC_meas.nullMeasurableSet hmin_shift
      fun K hK _ ↦ (hφ_lim K hK).comp (tendsto_add_atTop_nat N)
  exact ⟨C, hC_meas, hC_min, φ, hφ_mono, hφ_lim⟩

/-- Exact scaling and translation law for ball perimeters:
`P((r • ·)⁻¹' ((· + x₀)⁻¹' s); ball 0 ρ) = (r / r^m) * P(s; ball x₀ (r * ρ))`. -/
theorem perimeter_ball_preimage_smul_addRight {s : Set E} {x₀ : E} {r ρ : ℝ}
    (hr : 0 < r) :
    perimeter volume ⟨ball (0 : E) ρ, isOpen_ball⟩ ((r • ·) ⁻¹' ((· + x₀) ⁻¹' s)) =
      ENNReal.ofReal (r / r ^ finrank ℝ E) *
        perimeter volume ⟨ball x₀ (r * ρ), isOpen_ball⟩ s := by
  let V₁ : Opens E := ⟨ball (0 : E) ρ, isOpen_ball⟩
  let V₂ : Opens E := ⟨ball (0 : E) (r * ρ), isOpen_ball⟩
  let V₃ : Opens E := ⟨ball x₀ (r * ρ), isOpen_ball⟩
  have hmap_smul : MapsTo (fun x : E ↦ r • x) (V₁ : Set E) (V₂ : Set E) := fun x hx ↦ by
    change x ∈ ball (0 : E) ρ at hx
    change r • x ∈ ball (0 : E) (r * ρ)
    rw [mem_ball, dist_zero_right] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_mul_of_pos_left hx hr
  have hmap_inv : MapsTo (fun y : E ↦ r⁻¹ • y) (V₂ : Set E) (V₁ : Set E) := fun y hy ↦ by
    change y ∈ ball (0 : E) (r * ρ) at hy
    change r⁻¹ • y ∈ ball (0 : E) ρ
    rw [mem_ball, dist_zero_right] at hy ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact (inv_mul_lt_iff₀ hr).mpr hy
  have h1 := perimeter_preimage_smul (μ := volume) (V := V₁) (Ω := V₂)
    (s := (· + x₀) ⁻¹' s) hmap_smul hmap_inv
  rw [abs_of_pos hr] at h1
  have hmap_add : MapsTo (· + x₀) (V₂ : Set E) (V₃ : Set E) := fun x hx ↦ by
    simpa [V₂, V₃, mem_ball, dist_eq_norm] using hx
  have hmap_sub : MapsTo (· + (-x₀)) (V₃ : Set E) (V₂ : Set E) := fun y hy ↦ by
    simpa [V₂, V₃, mem_ball, dist_eq_norm, sub_eq_add_neg] using hy
  have h2 := perimeter_preimage_add_right (μ := volume) (V := V₂) (Ω := V₃) (h := x₀) (s := s)
    hmap_add (fun y hy ↦ by simpa [sub_eq_add_neg] using hmap_sub hy)
  exact h1.trans (by rw [h2])

/-- Volume-ratio scaling identity for rescaled and translated sets: for `r > 0`, `ρ > 0`,
`ball x₀ (r * ρ) ⊆ Ω`, the `(m-1)`-volume ratio of `(r • ·)⁻¹' ((· + x₀)⁻¹' s)` at `0` and
radius `ρ` equals the volume ratio of `s` at `x₀` and radius `r * ρ`. -/
theorem perimeter_ball_div_eq_varifoldVolumeRatio (hdim : 1 ≤ finrank ℝ E) {Ω : Opens E}
    {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) {x₀ : E} {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hBΩ : ball x₀ (r * ρ) ⊆ Ω) :
    perimeter volume ⟨ball (0 : E) ρ, isOpen_ball⟩ ((r • ·) ⁻¹' ((· + x₀) ⁻¹' s)) /
        (volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) *
          ENNReal.ofReal (ρ ^ (finrank ℝ E - 1))) =
      varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold Ω s) x₀ (r * ρ) := by
  let k := finrank ℝ E - 1
  have hm : finrank ℝ E = k + 1 := (Nat.sub_add_cancel hdim).symm
  rw [perimeter_ball_preimage_smul_addRight hr,
    varifoldVolumeRatio_perimeterVarifold hdim hs hBΩ]
  have hpow : r / r ^ finrank ℝ E = (r ^ k)⁻¹ := by
    rw [hm, pow_succ]; field_simp [hr.ne']
  have hmul_pow : (r * ρ) ^ k = r ^ k * ρ ^ k := mul_pow r ρ k
  rw [hpow, hmul_pow, ENNReal.ofReal_inv_of_pos (pow_pos hr k),
    ENNReal.ofReal_mul (pow_nonneg hr.le k), div_eq_mul_inv, div_eq_mul_inv]
  have hrk0 : ENNReal.ofReal (r ^ k) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr k)).ne'
  have hrk_top : ENNReal.ofReal (r ^ k) ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hρk0 : ENNReal.ofReal (ρ ^ k) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ k)).ne'
  have hρk_top : ENNReal.ofReal (ρ ^ k) ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hω0 : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ 0 :=
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin k)) one_pos).ne'
  have hω_top : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ (∞ : ℝ≥0∞) :=
    measure_ball_lt_top.ne
  rw [ENNReal.mul_inv (Or.inl hω0) (Or.inl hω_top),
    ENNReal.mul_inv (Or.inl hω0) (Or.inl hω_top),
    ENNReal.mul_inv (Or.inl hrk0) (Or.inl hrk_top)]
  ring

/-- A nonempty open interval `(a, b)` in `ℝ` contains a point outside any countable set `D`. -/
private lemma exists_mem_Ioo_notMem_of_countable {a b : ℝ} (hab : a < b) {D : Set ℝ}
    (hD : D.Countable) : ∃ x ∈ Ioo a b, x ∉ D := by
  by_contra h
  push Not at h
  have h0 : volume (Ioo a b) = 0 := measure_mono_null h (hD.measure_zero volume)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
  linarith

/-- If a monotone function `g : ℝ → ℝ≥0∞` on `Ioi 0` equals a constant `c` on the complement of
a countable set `D ⊆ ℝ`, then `g ρ = c` for all `ρ > 0`. -/
private lemma eq_const_of_monotoneOn_of_eq_compl_countable {g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} {D : Set ℝ}
    (hg : MonotoneOn g (Ioi 0)) (hD : D.Countable)
    (heq : ∀ ρ > 0, ρ ∉ D → g ρ = c) {ρ : ℝ} (hρ : 0 < ρ) :
    g ρ = c := by
  obtain ⟨ρ₁, hρ₁, hρ₁D⟩ := exists_mem_Ioo_notMem_of_countable (half_lt_self hρ) hD
  obtain ⟨ρ₂, hρ₂, hρ₂D⟩ := exists_mem_Ioo_notMem_of_countable (lt_two_mul_self hρ) hD
  have hρ₁_pos : 0 < ρ₁ := (half_pos hρ).trans hρ₁.1
  have hρ₂_pos : 0 < ρ₂ := hρ.trans hρ₂.1
  have hle₁ : c ≤ g ρ := by
    rw [← heq ρ₁ hρ₁_pos hρ₁D]
    exact hg hρ₁_pos hρ hρ₁.2.le
  have hle₂ : g ρ ≤ c := by
    rw [← heq ρ₂ hρ₂_pos hρ₂D]
    exact hg hρ hρ₂_pos hρ₂.1.le
  exact le_antisymm hle₂ hle₁

/-- A monotone function `g : ℝ → ℝ≥0∞` on `Ioi 0` tends at `atTop` to `⨆ r > 0, g r`. -/
private lemma tendsto_atTop_iSup_of_monotoneOn {g : ℝ → ℝ≥0∞} (hg : MonotoneOn g (Ioi 0)) :
    Tendsto g atTop (𝓝 (⨆ r > 0, g r)) := by
  let L : ℝ≥0∞ := ⨆ r > 0, g r
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hlt : a < ⨆ r : Ioi (0 : ℝ), g r := by
      simpa [iSup_subtype] using ha
    obtain ⟨⟨r₀, hr₀⟩, hgr₀⟩ := lt_iSup_iff.mp hlt
    filter_upwards [Ici_mem_atTop r₀] with r hr
    exact hgr₀.trans_le (hg hr₀ (lt_of_lt_of_le hr₀ hr) hr)
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    exact (le_iSup₂_of_le r hr le_rfl).trans_lt hb

/-- Support preservation under rescaling and translation: if `x₀ ∈ perimeterSupport Ω s`,
`r > 0`, and `0 ∈ (r • ·)⁻¹' ((· + x₀)⁻¹' Ω)` (i.e. `x₀ ∈ Ω`), then `0` lies in the perimeter
support of the rescaled set on any open set `U` containing `0`. -/
private lemma zero_mem_perimeterSupport_preimage_smul_addRight {Ω U : Opens E} {s : Set E}
    {x₀ : E} (hx₀ : x₀ ∈ perimeterSupport Ω s) {r : ℝ} (hr : 0 < r) (h0U : (0 : E) ∈ (U : Set E)) :
    (0 : E) ∈ perimeterSupport U ((r • ·) ⁻¹' ((· + x₀) ⁻¹' s)) := by
  refine ⟨h0U, fun t ht ↦ ?_⟩
  have hrt : 0 < r * t := mul_pos hr ht
  obtain ⟨hpos1, hpos2⟩ := hx₀.2 (r * t) hrt
  have hscale (A : Set E) :
      volume ((r • ·) ⁻¹' ((· + x₀) ⁻¹' A) ∩ ball (0 : E) t) =
        ENNReal.ofReal ((r⁻¹) ^ finrank ℝ E) * volume (A ∩ ball x₀ (r * t)) := by
    have heq : (r • ·) ⁻¹' ((· + x₀) ⁻¹' A) ∩ ball (0 : E) t =
        r⁻¹ • ((· + x₀) ⁻¹' (A ∩ ball x₀ (r * t))) := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_ball,
        mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv, dist_eq_norm, sub_zero,
        add_sub_cancel_right]
      constructor
      · rintro ⟨hyA, hyt⟩
        refine ⟨hyA, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_lt_mul_of_pos_left hyt hr
      · rintro ⟨hyA, hyrt⟩
        refine ⟨hyA, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hyrt
        exact lt_of_mul_lt_mul_left hyrt hr.le
    rw [heq, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr.le),
      measure_preimage_add_right volume x₀]
  have hpos_c : (0 : ℝ≥0∞) < ENNReal.ofReal ((r⁻¹) ^ finrank ℝ E) :=
    ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr hr) _)
  constructor
  · rw [hscale s]; exact ENNReal.mul_pos hpos_c.ne' hpos1.ne'
  · have hdiff : ball (0 : E) t \ (r • ·) ⁻¹' ((· + x₀) ⁻¹' s) =
        (r • ·) ⁻¹' ((· + x₀) ⁻¹' sᶜ) ∩ ball (0 : E) t := by ext y; simp [and_comm]
    have hdiff' : sᶜ ∩ ball x₀ (r * t) = ball x₀ (r * t) \ s := by ext y; simp [and_comm]
    rw [hdiff, hscale sᶜ, hdiff']
    exact ENNReal.mul_pos hpos_c.ne' hpos2.ne'

/-- **Existence of tangent cones at every support point**: for a perimeter minimizer `s` on `Ω`
in `E` (`2 ≤ finrank ℝ E`), any `x₀ ∈ perimeterSupport Ω s`, and any sequence of scales
`rseq k > 0` with `rseq k → 0`, there is a subsequence `φ` along which the blow-ups
`(rseq (φ j) • ·)⁻¹' ((· + x₀)⁻¹' s)` converge locally in measure on `E` to a measurable global
perimeter minimizer `C` such that `0 ∈ perimeterSupport ⊤ C`, `C` has constant volume ratio equal
to `varifoldLowerDensity (m - 1) (perimeterVarifold Ω s) x₀`, and `(t • ·)⁻¹' C =ᵐ[volume] C`
for all `t > 0`. -/
theorem exists_tangentCone_of_mem_perimeterSupport (hdim : 2 ≤ finrank ℝ E) {Ω : Opens E}
    {s : Set E} (hs : IsPerimeterMinimizerOn Ω s) {x₀ : E} (hx₀ : x₀ ∈ perimeterSupport Ω s)
    {rseq : ℕ → ℝ} (hr_pos : ∀ k, 0 < rseq k) (hr_lim : Tendsto rseq atTop (𝓝 0)) :
    ∃ (C : Set E), MeasurableSet C ∧ IsPerimeterMinimizerOn (⊤ : Opens E) C ∧
      (0 : E) ∈ perimeterSupport (⊤ : Opens E) C ∧
      (∀ ρ > 0, varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ C) 0 ρ =
        varifoldLowerDensity (finrank ℝ E - 1) (perimeterVarifold Ω s) x₀) ∧
      (∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set E) =ᵐ[volume] C) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ K, IsCompact K →
          Tendsto (fun j ↦
            volume ((((rseq (φ j) • ·) ⁻¹' ((· + x₀) ⁻¹' s)) ∆ C) ∩ K)) atTop (𝓝 0) := by
  have hdim1 : 1 ≤ finrank ℝ E := le_trans (by omega) hdim
  obtain ⟨R₀, hR₀, hR₀Ω⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ (perimeterSupport_subset Ω s hx₀)
  let Eseq : ℕ → Set E := fun k ↦ (rseq k • ·) ⁻¹' ((· + x₀) ⁻¹' s)
  let R : ℕ → ℝ := fun k ↦ R₀ / rseq k
  have hR_top : Tendsto R atTop atTop := by
    have hinv : Tendsto (fun k ↦ (rseq k)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hr_lim, .of_forall hr_pos⟩)
    simpa [R, div_eq_mul_inv] using hinv.const_mul_atTop hR₀
  have hmin_k (k : ℕ) : IsPerimeterMinimizerOn ⟨ball (0 : E) (R k), isOpen_ball⟩ (Eseq k) := by
    have hs1 := (hs.preimage_addRight x₀).preimage_smul (hr_pos k)
    refine hs1.mono_opens fun y hy ↦ ?_
    change rseq k • y + x₀ ∈ (Ω : Set E)
    refine hR₀Ω ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hr_pos k)]
    have hy' : ‖y‖ < R₀ / rseq k := by simpa [R, mem_ball, dist_zero_right] using hy
    exact (lt_div_iff₀' (hr_pos k)).mp hy'
  obtain ⟨C, hC_meas, hC_min, φ, hφ_mono, hφ_lim⟩ :=
    exists_global_subseq_isPerimeterMinimizerOn hR_top hmin_k
  have h0C : (0 : E) ∈ perimeterSupport (⊤ : Opens E) C := by
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((hR_top.comp hφ_mono.tendsto_atTop)
      (Ici_mem_atTop (1 : ℝ)))
    have h0B : (0 : E) ∈ perimeterSupport ⟨ball (0 : E) 1, isOpen_ball⟩ C :=
      mem_perimeterSupport_of_tendsto_measure_symmDiff hdim
        (fun j ↦ (hmin_k (φ (j + j₀))).mono_opens
          (ball_subset_ball (hj₀ (j + j₀) (Nat.le_add_left j₀ j))))
        (fun K hK _ ↦ (hφ_lim K hK).comp (tendsto_add_atTop_nat j₀))
        (fun j ↦ zero_mem_perimeterSupport_preimage_smul_addRight hx₀ (hr_pos _)
          (mem_ball_self one_pos))
        tendsto_const_nhds (mem_ball_self one_pos)
    exact ⟨trivial, h0B.2⟩
  let Θ : ℝ≥0∞ := varifoldLowerDensity (finrank ℝ E - 1) (perimeterVarifold Ω s) x₀
  have hratio_const : ∀ ρ > 0,
      varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ C) 0 ρ = Θ := by
    have hmono_C : MonotoneOn (varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ C) 0)
        (Ioi 0) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦
      hC_min.monotoneOn_varifoldVolumeRatio_perimeterVarifold hdim1 (R := r₂ + 1) (subset_univ _)
        ⟨hr₁, by linarith⟩ ⟨hr₂, by linarith⟩ hr₁₂
    have hmono_per : Monotone (fun ρ : ℝ ↦ perimeter volume ⟨ball (0 : E) ρ, isOpen_ball⟩ C) :=
      fun _ _ h ↦ perimeter_mono (ball_subset_ball h)
    have hD_cnt : {ρ : ℝ | ¬ ContinuousAt
        (fun t : ℝ ↦ perimeter volume ⟨ball (0 : E) t, isOpen_ball⟩ C) ρ}.Countable :=
      hmono_per.countable_not_continuousAt
    intro ρ hρ
    refine eq_const_of_monotoneOn_of_eq_compl_countable hmono_C hD_cnt (fun r hr hr_cont ↦ ?_) hρ
    rw [mem_ofPred_eq, not_not] at hr_cont
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp ((hR_top.comp hφ_mono.tendsto_atTop)
      (Ioi_mem_atTop (r + 1)))
    have hper_lim := tendsto_perimeter_ball_of_continuousAt hC_meas.nullMeasurableSet
      (Ω := ⟨ball (0 : E) (r + 1), isOpen_ball⟩)
      (fun j ↦ (hmin_k (φ (j + j₀))).mono_opens
        (ball_subset_ball (hj₀ (j + j₀) (Nat.le_add_left j₀ j)).le))
      (fun K hK _ ↦ (hφ_lim K hK).comp (tendsto_add_atTop_nat j₀))
      hr (closedBall_subset_ball (by linarith)) hr_cont
    let denom : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) *
      ENNReal.ofReal (r ^ (finrank ℝ E - 1))
    have hdenom_ne0 : denom ≠ 0 := mul_ne_zero
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) one_pos).ne'
      (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
    have hlim1 : Tendsto (fun j ↦
        perimeter volume ⟨ball (0 : E) r, isOpen_ball⟩ (Eseq (φ (j + j₀))) / denom) atTop
        (𝓝 (varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ C) 0 r)) := by
      rw [varifoldVolumeRatio_perimeterVarifold hdim1 hC_min.1 (subset_univ _)]
      exact ENNReal.Tendsto.div_const hper_lim (Or.inr hdenom_ne0)
    have hlim2 : Tendsto (fun j ↦
        perimeter volume ⟨ball (0 : E) r, isOpen_ball⟩ (Eseq (φ (j + j₀))) / denom) atTop
        (𝓝 Θ) := by
      have hstat := hs.isStationaryVarifoldOn_perimeterVarifold hdim1
      have hdens := hstat.tendsto_varifoldVolumeRatio (perimeterSupport_subset Ω s hx₀)
      have hscale_tend : Tendsto (fun j ↦ rseq (φ (j + j₀)) * r) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, .of_forall fun j ↦ mul_pos (hr_pos _) hr⟩
        simpa using (hr_lim.comp (hφ_mono.tendsto_atTop.comp
          (tendsto_add_atTop_nat j₀))).mul_const r
      have hlim_ratio := hdens.comp hscale_tend
      refine hlim_ratio.congr fun j ↦ ?_
      have hBΩ : ball x₀ (rseq (φ (j + j₀)) * r) ⊆ Ω := by
        have hlt : rseq (φ (j + j₀)) * r < R₀ := by
          have hj1 : r + 1 < R₀ / rseq (φ (j + j₀)) := hj₀ (j + j₀) (Nat.le_add_left j₀ j)
          have hj2 : r < R₀ / rseq (φ (j + j₀)) := by linarith
          exact (lt_div_iff₀' (hr_pos _)).mp hj2
        exact (ball_subset_ball hlt.le).trans hR₀Ω
      exact (perimeter_ball_div_eq_varifoldVolumeRatio hdim1 hs.1 (hr_pos _) hr hBΩ).symm
    exact tendsto_nhds_unique hlim1 hlim2
  exact ⟨C, hC_meas, hC_min, h0C, hratio_const,
    fun t ht ↦
      hC_min.ae_eq_preimage_smul_of_const_varifoldVolumeRatio hdim1 hratio_const (t := t) ht,
    φ, hφ_mono, hφ_lim⟩

/-- **Existence of blow-down cones for global perimeter minimizers**: for a global perimeter
minimizer `s` on `⊤` in `E` (`2 ≤ finrank ℝ E`) with `0 ∈ perimeterSupport ⊤ s`, there is a
subsequence `φ` along which the blow-downs `(((φ j : ℝ) + 1) • ·)⁻¹' s` converge locally in
measure on `E` to a measurable global perimeter minimizer `C` such that `0 ∈ perimeterSupport ⊤ C`,
`C` has constant volume ratio equal to `⨆ r > 0, Θ_s(0, r)`, and `(t • ·)⁻¹' C =ᵐ[volume] C` for
all `t > 0`. -/
theorem exists_blowdownCone_of_mem_perimeterSupport (hdim : 2 ≤ finrank ℝ E)
    {s : Set E} (hs : IsPerimeterMinimizerOn (⊤ : Opens E) s)
    (h0 : (0 : E) ∈ perimeterSupport (⊤ : Opens E) s) :
    ∃ (C : Set E), MeasurableSet C ∧ IsPerimeterMinimizerOn (⊤ : Opens E) C ∧
      (0 : E) ∈ perimeterSupport (⊤ : Opens E) C ∧
      (∀ ρ > 0, varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ C) 0 ρ =
        ⨆ r > 0, varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ s) 0 r) ∧
      (∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set E) =ᵐ[volume] C) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ K, IsCompact K →
          Tendsto (fun j ↦
            volume ((((((φ j : ℝ) + 1) • ·) ⁻¹' s) ∆ C) ∩ K)) atTop (𝓝 0) := by
  have hdim1 : 1 ≤ finrank ℝ E := le_trans (by omega) hdim
  let rseq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hr_pos (k : ℕ) : 0 < rseq k := by positivity
  have hr_top : Tendsto rseq atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  let Eseq : ℕ → Set E := fun k ↦ (rseq k • ·) ⁻¹' s
  have hmin_top (k : ℕ) : IsPerimeterMinimizerOn (⊤ : Opens E) (Eseq k) := by
    simpa [Eseq] using hs.preimage_smul (hr_pos k)
  obtain ⟨C, hC_meas, hC_min, φ, hφ_mono, hφ_lim⟩ :=
    exists_global_subseq_isPerimeterMinimizerOn hr_top
      (fun k ↦ (hmin_top k).mono_opens (subset_univ _))
  have h0C : (0 : E) ∈ perimeterSupport (⊤ : Opens E) C :=
    mem_perimeterSupport_of_tendsto_measure_symmDiff hdim (fun j ↦ hmin_top (φ j))
      (fun K hK _ ↦ hφ_lim K hK)
      (fun j ↦ by
        have h := zero_mem_perimeterSupport_preimage_smul_addRight h0 (hr_pos (φ j))
          (U := (⊤ : Opens E)) trivial
        simpa [Eseq] using h)
      tendsto_const_nhds trivial
  let Θ_inf : ℝ≥0∞ := ⨆ r > 0, varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ s) 0 r
  have hratio_const : ∀ ρ > 0,
      varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ C) 0 ρ = Θ_inf := by
    have hmono_C : MonotoneOn (varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ C) 0)
        (Ioi 0) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦
      hC_min.monotoneOn_varifoldVolumeRatio_perimeterVarifold hdim1 (R := r₂ + 1) (subset_univ _)
        ⟨hr₁, by linarith⟩ ⟨hr₂, by linarith⟩ hr₁₂
    have hmono_s : MonotoneOn (varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ s) 0)
        (Ioi 0) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦
      hs.monotoneOn_varifoldVolumeRatio_perimeterVarifold hdim1 (R := r₂ + 1) (subset_univ _)
        ⟨hr₁, by linarith⟩ ⟨hr₂, by linarith⟩ hr₁₂
    have hmono_per : Monotone (fun ρ : ℝ ↦ perimeter volume ⟨ball (0 : E) ρ, isOpen_ball⟩ C) :=
      fun _ _ h ↦ perimeter_mono (ball_subset_ball h)
    have hD_cnt : {ρ : ℝ | ¬ ContinuousAt
        (fun t : ℝ ↦ perimeter volume ⟨ball (0 : E) t, isOpen_ball⟩ C) ρ}.Countable :=
      hmono_per.countable_not_continuousAt
    intro ρ hρ
    refine eq_const_of_monotoneOn_of_eq_compl_countable hmono_C hD_cnt (fun r hr hr_cont ↦ ?_) hρ
    rw [mem_ofPred_eq, not_not] at hr_cont
    have hper_lim := tendsto_perimeter_ball_of_continuousAt hC_meas.nullMeasurableSet
      (Ω := (⊤ : Opens E)) (fun j ↦ hmin_top (φ j))
      (fun K hK _ ↦ hφ_lim K hK) hr (subset_univ _) hr_cont
    let denom : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) *
      ENNReal.ofReal (r ^ (finrank ℝ E - 1))
    have hdenom_ne0 : denom ≠ 0 := mul_ne_zero
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) one_pos).ne'
      (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
    have hlim1 : Tendsto (fun j ↦
        perimeter volume ⟨ball (0 : E) r, isOpen_ball⟩ (Eseq (φ j)) / denom) atTop
        (𝓝 (varifoldVolumeRatio (finrank ℝ E - 1) (perimeterVarifold ⊤ C) 0 r)) := by
      rw [varifoldVolumeRatio_perimeterVarifold hdim1 hC_min.1 (subset_univ _)]
      exact ENNReal.Tendsto.div_const hper_lim (Or.inr hdenom_ne0)
    have hlim2 : Tendsto (fun j ↦
        perimeter volume ⟨ball (0 : E) r, isOpen_ball⟩ (Eseq (φ j)) / denom) atTop
        (𝓝 Θ_inf) := by
      have hscale_top : Tendsto (fun j ↦ rseq (φ j) * r) atTop atTop :=
        (hr_top.comp hφ_mono.tendsto_atTop).atTop_mul_const hr
      have hlim_ratio := (tendsto_atTop_iSup_of_monotoneOn hmono_s).comp hscale_top
      refine hlim_ratio.congr fun j ↦ ?_
      have heq := perimeter_ball_div_eq_varifoldVolumeRatio hdim1 hs.1 (x₀ := 0)
        (hr_pos (φ j)) hr (subset_univ _)
      simpa [Eseq] using heq.symm
    exact tendsto_nhds_unique hlim1 hlim2
  exact ⟨C, hC_meas, hC_min, h0C, hratio_const,
    fun t ht ↦
      hC_min.ae_eq_preimage_smul_of_const_varifoldVolumeRatio hdim1 hratio_const (t := t) ht,
    φ, hφ_mono, hφ_lim⟩

end TangentAndBlowdownCones

end TauCeti
