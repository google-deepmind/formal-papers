module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral.Basic
public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyBPLG
public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyBalayage
import TauCeti.MeasureTheory.Covering.Vitali
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Proof of the Calderón–Coifman–McIntosh–Meyer–David $L^p$ Cauchy Integral Theorem

This module completes the pure-proof under standard Lean axioms of
`Complex.david_cauchyIntegral_Lp_bounded` via:

1. **Good-$\lambda$ inequality** (`good_lambda_smoothCauchyMaxOp`) for `Complex.smoothCauchyMaxOp`
   on any connected $(1, D)$-Ahlfors–David regular planar set $\Gamma \subseteq \mathbb{C}$,
   combining Big Pieces of Lipschitz Graphs (`exists_bigPiece_lipschitzGraph`), horizontal
   smearing balayage (`mul_curveArcLengthMeasure_inter_graph_lt_smoothCauchyMaxOp_le`), and Vitali
   summation (`TauCeti.exists_superset_setLIntegral_le`).
2. **Layer-cake integration** (`lintegral_rpow_smoothCauchyMaxOp_le`) via
   `TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul` and the strong-$(p, p)$ maximal
   inequality (`lintegral_rpow_maximalFunction_curve_le`).
3. **Sharp comparison & $L^p$ density extension** (`david_cauchyIntegral_Lp_bounded_proof`),
   passing from bounded compactly supported densities to all $f \in L^p(\sigma_\Gamma)$ via
   Hölder-dominated convergence and Fatou's lemma.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-- Explicit maximal-function threshold parameter $\gamma(D, \delta) > 0$ used in the
good-$\lambda$ inequality `Complex.good_lambda_smoothCauchyMaxOp`. -/
noncomputable def goodLambdaGamma (D δ : ℝ) : ℝ :=
  min (δ / (4360 * D))
    (δ / (135168 * D * (cauchyBalayageConst (Real.toNNReal (3200 * D)) + 1)))

theorem goodLambdaGamma_def (D δ : ℝ) :
    goodLambdaGamma D δ =
      min (δ / (4360 * D))
        (δ / (135168 * D * (cauchyBalayageConst (Real.toNNReal (3200 * D)) + 1))) :=
  rfl

private lemma goodLambdaGamma_pos {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ) :
    0 < goodLambdaGamma D δ := by
  have hD_pos : 0 < D := by linarith
  have hbal := cauchyBalayageConst_nonneg (Real.toNNReal (3200 * D))
  exact lt_min (by positivity) (by positivity)

/-- **Good-$\lambda$ inequality** for `Complex.smoothCauchyMaxOp` on any connected
$(1, D)$-Ahlfors–David regular planar set $\Gamma \subseteq \mathbb{C}$. -/
theorem good_lambda_smoothCauchyMaxOp {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) (hconn : IsConnected Γ)
    {ε₀ δ t : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ) (ht : 0 < t)
    {f : ℂ → ℂ} (hf_int : Integrable f (curveArcLengthMeasure Γ))
    (hf_bdd : ∃ M : ℝ, ∀ z : ℂ, ‖f z‖ ≤ M)
    (hf_supp : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ < ‖z‖ → f z = 0) :
    curveArcLengthMeasure Γ
        {ζ : ℂ | ENNReal.ofReal ((1 + δ) * t) < smoothCauchyMaxOp Γ ε₀ f ζ} ≤
      ENNReal.ofReal (4096 * D / (4096 * D + 1)) *
        curveArcLengthMeasure Γ {ζ : ℂ | ENNReal.ofReal t < smoothCauchyMaxOp Γ ε₀ f ζ} +
      curveArcLengthMeasure Γ
        {ζ : ℂ | ENNReal.ofReal (goodLambdaGamma D δ * t) <
          TauCeti.maximalFunction (curveArcLengthMeasure Γ) f ζ} := by
  let μ := curveArcLengthMeasure Γ
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_ge : 1 ≤ D := hΓ.one_le
  have hD_pos : 0 < D := by linarith
  set γ : ℝ := goodLambdaGamma D δ
  have hγ_pos : 0 < γ := goodLambdaGamma_pos hD_ge hδ
  set L₀ : ℝ≥0 := Real.toNNReal (3200 * D)
  have hbal_nn : 0 ≤ cauchyBalayageConst L₀ := cauchyBalayageConst_nonneg L₀
  have hγ_far : 2180 * D * γ ≤ δ / 2 := by
    have h1 : γ ≤ δ / (4360 * D) := min_le_left _ _
    have h2 : 2180 * D * γ ≤ 2180 * D * (δ / (4360 * D)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine h2.trans_eq ?_
    field_simp [hD_pos.ne']; ring
  have hγ_near : 8448 * D * cauchyBalayageConst L₀ * γ / δ ≤ 1 / 16 := by
    have h1 : γ ≤ δ / (135168 * D * (cauchyBalayageConst L₀ + 1)) := min_le_right _ _
    have hden_pos : 0 < 135168 * D * (cauchyBalayageConst L₀ + 1) := by positivity
    calc 8448 * D * cauchyBalayageConst L₀ * γ / δ
        ≤ 8448 * D * cauchyBalayageConst L₀ *
            (δ / (135168 * D * (cauchyBalayageConst L₀ + 1))) / δ := by
          gcongr
      _ = cauchyBalayageConst L₀ / (16 * (cauchyBalayageConst L₀ + 1)) := by
          field_simp [hδ.ne', hD_pos.ne']
          ring
      _ ≤ (cauchyBalayageConst L₀ + 1) / (16 * (cauchyBalayageConst L₀ + 1)) := by
          gcongr; linarith
      _ = 1 / 16 := by
          have hne : cauchyBalayageConst L₀ + 1 ≠ 0 := by linarith
          field_simp [hne]
  set Ω : Set ℂ := {ζ : ℂ | ENNReal.ofReal t < smoothCauchyMaxOp Γ ε₀ f ζ}
  set A : Set ℂ := {ζ : ℂ | ENNReal.ofReal ((1 + δ) * t) < smoothCauchyMaxOp Γ ε₀ f ζ}
  set Mset : Set ℂ := {ζ : ℂ | ENNReal.ofReal (γ * t) < TauCeti.maximalFunction μ f ζ}
  set X : Set ℂ := (A \ Mset) ∩ Γ
  have hΩ_open : IsOpen Ω :=
    (lowerSemicontinuous_smoothCauchyMaxOp hε₀ hf_int).isOpen_preimage (ENNReal.ofReal t)
  have hA_open : IsOpen A :=
    (lowerSemicontinuous_smoothCauchyMaxOp hε₀ hf_int).isOpen_preimage
      (ENNReal.ofReal ((1 + δ) * t))
  have hM_meas : MeasurableSet Mset :=
    measurableSet_lt measurable_const (measurable_maximalFunction_curve μ f)
  have hX_meas : MeasurableSet X :=
    (hA_open.measurableSet.diff hM_meas).inter hΓ'.isClosed.measurableSet
  have hA_sub_Ω : A ⊆ Ω := fun ζ hζ ↦ by
    simp only [A, Ω, Set.mem_ofPred_eq] at hζ ⊢
    exact (ENNReal.ofReal_le_ofReal (by nlinarith)).trans_lt hζ
  have hX_sub_Ω : X ⊆ Ω := fun ζ hζ ↦ hA_sub_Ω hζ.1.1
  -- `Ω` is bounded (hence `μ Ω < ⊤` and `Ωᶜ` is nonempty).
  obtain ⟨R₀', hR₀'⟩ := hf_supp
  set R₀ : ℝ := max R₀' 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_R₀ : ∀ z : ℂ, R₀ < ‖z‖ → f z = 0 := fun z hz ↦
    hR₀' z ((le_max_left _ _).trans_lt hz)
  set I₁ : ℝ := (∫⁻ η, ‖f η‖ₑ ∂μ).toReal
  have hI₁_nn : 0 ≤ I₁ := ENNReal.toReal_nonneg
  have hI₁_eq : ENNReal.ofReal I₁ = ∫⁻ η, ‖f η‖ₑ ∂μ :=
    ENNReal.ofReal_toReal hf_int.2.ne
  set R_Ω : ℝ := R₀ + I₁ / t + 1
  have hR_Ω_pos : 0 < R_Ω := by positivity
  have hΩ_sub_ball : Ω ⊆ Metric.closedBall (0 : ℂ) R_Ω := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hnot
    push Not at hnot
    have hgt : R₀ < ‖ζ‖ := by linarith [show 0 ≤ I₁ / t by positivity]
    have hle := smoothCauchyMaxOp_le_of_supp (Γ := Γ) (ε₀ := ε₀) hf_R₀ hgt
    rw [← hI₁_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hgt).le)] at hle
    have hreal : (‖ζ‖ - R₀)⁻¹ * I₁ ≤ t := by
      have hden : I₁ / t < ‖ζ‖ - R₀ := by linarith
      rw [inv_mul_le_iff₀ (sub_pos.mpr hgt)]
      have := (div_lt_iff₀ ht).mp hden
      linarith
    exact not_lt_of_ge (hle.trans (ENNReal.ofReal_le_ofReal hreal)) hζ
  have hΩ_fin : μ Ω < ⊤ :=
    (measure_mono hΩ_sub_ball).trans_lt
      ((curveArcLengthMeasure_closedBall_le hΓ 0 hR_Ω_pos.le).trans_lt ENNReal.ofReal_lt_top)
  have hΩc_ne : Ωᶜ.Nonempty := by
    refine ⟨((R_Ω + 1 : ℝ) : ℂ), fun hmem ↦ ?_⟩
    have hle : ‖((R_Ω + 1 : ℝ) : ℂ)‖ ≤ R_Ω := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_sub_ball hmem
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith
  -- Choose Vitali radius `r x` for each `x ∈ X`.
  let r : ℂ → ℝ := fun x ↦
    if Metric.ediam Γ = ⊤ then (1 / 20) * Metric.infDist x Ωᶜ
    else min ((1 / 20) * Metric.infDist x Ωᶜ) ((Metric.ediam Γ).toReal / 2)
  set rm : ℝ := (2 * R_Ω + 1) / 20
  have hrm_pos : 0 < rm := by positivity
  have hr_bounds : ∀ x ∈ X, 0 < r x ∧ r x ≤ rm := by
    intro x hx
    have hxΩ : x ∈ Ω := hX_sub_Ω hx
    have hinf_pos : 0 < Metric.infDist x Ωᶜ := by
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
      refine lt_of_lt_of_le hρ ((Metric.le_infDist hΩc_ne).mpr fun z hz ↦ ?_)
      by_contra hlt
      exact hz (hball (Metric.mem_ball.mpr (by rw [dist_comm]; linarith)))
    have hinf_le : Metric.infDist x Ωᶜ ≤ 2 * R_Ω + 1 := by
      have hz : ((R_Ω + 1 : ℝ) : ℂ) ∈ Ωᶜ := fun hmem ↦ by
        have hle : ‖((R_Ω + 1 : ℝ) : ℂ)‖ ≤ R_Ω := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_sub_ball hmem
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle; linarith
      calc Metric.infDist x Ωᶜ
          ≤ dist x ((R_Ω + 1 : ℝ) : ℂ) := Metric.infDist_le_dist_of_mem hz
        _ ≤ dist x 0 + dist (0 : ℂ) ((R_Ω + 1 : ℝ) : ℂ) := dist_triangle _ _ _
        _ ≤ R_Ω + (R_Ω + 1) := by
            have hx0 : dist x 0 ≤ R_Ω := Metric.mem_closedBall.mp (hΩ_sub_ball hxΩ)
            have hz0 : dist (0 : ℂ) ((R_Ω + 1 : ℝ) : ℂ) = R_Ω + 1 := by
              rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            linarith
        _ = 2 * R_Ω + 1 := by ring
    by_cases htop : Metric.ediam Γ = ⊤
    · simp only [r, htop, ↓reduceIte]
      exact ⟨by positivity, by dsimp only [rm]; linarith⟩
    · simp only [r, htop, ↓reduceIte]
      have hd_pos : 0 < (Metric.ediam Γ).toReal :=
        ENNReal.toReal_pos (hΓ'.ediam_pos le_rfl).ne' htop
      exact ⟨lt_min (by positivity) (by positivity),
        (min_le_left _ _).trans (by dsimp only [rm]; linarith)⟩
  have hr_sub_Ω : ∀ x ∈ X, Metric.ball x (r x) ⊆ Ω := by
    intro x hx z hz
    have hr_le : r x ≤ (1 / 20) * Metric.infDist x Ωᶜ := by
      by_cases htop : Metric.ediam Γ = ⊤
      · simp [r, htop]
      · simp only [r, htop, ↓reduceIte]; exact min_le_left _ _
    have hpos := (hr_bounds x hx).1
    have hlt : dist z x < Metric.infDist x Ωᶜ := by
      have := Metric.mem_ball.mp hz
      linarith
    by_contra hzΩ
    have hle := Metric.infDist_le_dist_of_mem (x := x) (s := Ωᶜ) (show z ∈ Ωᶜ from hzΩ)
    rw [dist_comm] at hle
    linarith
  have hr_diam : ∀ x ∈ X, ENNReal.ofReal (r x) ≤ Metric.ediam Γ := by
    intro x _
    by_cases htop : Metric.ediam Γ = ⊤
    · rw [htop]; exact le_top
    · simp only [r, htop, ↓reduceIte]
      calc ENNReal.ofReal (min ((1 / 20) * Metric.infDist x Ωᶜ) ((Metric.ediam Γ).toReal / 2))
          ≤ ENNReal.ofReal ((Metric.ediam Γ).toReal / 2) :=
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
        _ ≤ ENNReal.ofReal (Metric.ediam Γ).toReal :=
            ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)
        _ = Metric.ediam Γ := ENNReal.ofReal_toReal htop
  -- Key ball-wise density estimate:
  -- `μ (ball x (4 * r x)) ≤ 4096 * D * μ (ball x (r x) ∩ (Ω \ X))`.
  have hball_est : ∀ x ∈ X,
      ∫⁻ _ in Metric.ball x (4 * r x), (1 : ℝ≥0∞) ∂μ ≤
        ∫⁻ y in Metric.ball x (r x),
          (Ω \ X).indicator (fun _ ↦ ENNReal.ofReal (4096 * D)) y ∂μ := by
    intro x hx
    have hxΓ : x ∈ Γ := hx.2
    have hxM : TauCeti.maximalFunction μ f x ≤ ENNReal.ofReal (γ * t) := by
      have hnot : x ∉ Mset := hx.1.2
      simpa [Mset, Set.mem_ofPred_eq, not_lt] using hnot
    have hr_pos : 0 < r x := (hr_bounds x hx).1
    set B_big : Set ℂ := Metric.ball x (66 * r x)
    have hB_big_meas : MeasurableSet B_big := isOpen_ball.measurableSet
    let f_near : ℂ → ℂ := B_big.indicator f
    let f_far : ℂ → ℂ := B_bigᶜ.indicator f
    have hf_near_int : Integrable f_near μ := hf_int.indicator hB_big_meas
    have hf_far_int : Integrable f_far μ := hf_int.indicator hB_big_meas.compl
    have hf_split : f = fun η ↦ f_near η + f_far η := by
      ext η; exact (congrFun (Set.indicator_self_add_compl B_big f) η).symm
    -- Step A: Far-part bound on `ball x (r x)`.
    have hfar_bd : ∀ ζ ∈ Metric.ball x (r x),
        smoothCauchyMaxOp Γ ε₀ f_far ζ ≤ ENNReal.ofReal ((1 + δ / 2) * t) := by
      intro ζ hζ
      by_cases hcase : r x = (1 / 20) * Metric.infDist x Ωᶜ
      · have hinf_lt : Metric.infDist x Ωᶜ < 21 * r x := by linarith
        obtain ⟨zx, hzxΩ, hzx_lt⟩ := (Metric.infDist_lt_iff hΩc_ne).mp hinf_lt
        have hzx_max : smoothCauchyMaxOp Γ ε₀ f zx ≤ ENNReal.ofReal t := by
          simpa [Ω, Set.mem_ofPred_eq, not_lt] using hzxΩ
        have hζx : dist ζ x < r x := Metric.mem_ball.mp hζ
        have hζzx : dist ζ zx < 22 * r x := by
          calc dist ζ zx ≤ dist ζ x + dist x zx := dist_triangle _ _ _
            _ < r x + 21 * r x := add_lt_add hζx hzx_lt
            _ = 22 * r x := by ring
        rw [smoothCauchyMaxOp_def]
        refine iSup₂_le fun ε hε₀ε ↦ ?_
        set ε' : ℝ := max ε (32 * r x)
        have hε' : 0 < ε' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
        have hε₀ε' : ε₀ ≤ ε' := hε₀ε.trans (le_max_left _ _)
        have hfar_eq : smoothCauchyOp Γ ε f_far ζ = smoothCauchyOp Γ ε' f_far ζ := by
          by_cases hle : 32 * r x ≤ ε
          · simp [ε', max_eq_left hle]
          · push Not at hle
            have hε'_eq : ε' = 32 * r x := max_eq_right hle.le
            rw [smoothCauchyOp_def, smoothCauchyOp_def]
            refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
            by_cases hη : η ∈ B_bigᶜ
            · have hηx : 66 * r x ≤ ‖η - x‖ := by
                simpa [B_big, Metric.mem_ball, dist_eq_norm] using hη
              have hηζ : 65 * r x ≤ ‖η - ζ‖ := by
                have h1 : ‖η - x‖ ≤ ‖η - ζ‖ + ‖ζ - x‖ := by
                  have htri := dist_triangle η ζ x
                  simpa [dist_eq_norm] using htri
                rw [dist_eq_norm] at hζx
                linarith
              dsimp only
              rw [smoothCauchyKernel_of_two_mul_le (hε₀.trans_le hε₀ε) (by linarith),
                smoothCauchyKernel_of_two_mul_le hε' (by rw [hε'_eq]; linarith)]
            · simp [f_far, hη]
        have hdecomp : smoothCauchyOp Γ ε' f_far ζ =
            smoothCauchyOp Γ ε' f zx - smoothCauchyOp Γ ε' f_near zx +
              (smoothCauchyOp Γ ε' f_far ζ - smoothCauchyOp Γ ε' f_far zx) := by
          have hadd : smoothCauchyOp Γ ε' f zx =
              smoothCauchyOp Γ ε' f_near zx + smoothCauchyOp Γ ε' f_far zx := by
            conv_lhs => rw [hf_split]
            exact smoothCauchyOp_add_of_integrable hε' hf_near_int hf_far_int zx
          rw [hadd]; ring
        have hT1 : ‖smoothCauchyOp Γ ε' f zx‖ₑ ≤ ENNReal.ofReal t :=
          (enorm_smoothCauchyOp_le_smoothCauchyMaxOp Γ hε₀ε' f zx).trans hzx_max
        have hT2 : ‖smoothCauchyOp Γ ε' f_near zx‖ₑ ≤
            ENNReal.ofReal (132 * D) * TauCeti.maximalFunction μ f x := by
          have hB_fin : μ B_big ≠ ∞ :=
            ((curveArcLengthMeasure_ball_le hΓ x (by positivity)).trans_lt
              ENNReal.ofReal_lt_top).ne
          calc ‖smoothCauchyOp Γ ε' f_near zx‖ₑ
              ≤ ∫⁻ η, ‖smoothCauchyKernel ε' (η - zx) * f_near η‖ₑ ∂μ :=
                eNorm_integral_le_lintegral_eNorm _
            _ ≤ ∫⁻ η, ENNReal.ofReal (32 * r x)⁻¹ * ‖f_near η‖ₑ ∂μ := by
                refine lintegral_mono fun η ↦ ?_
                rw [eNorm_mul]
                refine mul_le_mul_left ?_ _
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal
                  ((norm_smoothCauchyKernel_le_inv_eps hε' _).trans
                    (inv_anti₀ (by positivity) (le_max_right _ _)))
            _ = ENNReal.ofReal (32 * r x)⁻¹ * ∫⁻ η in B_big, ‖f η‖ₑ ∂μ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                congr 1
                rw [← lintegral_indicator hB_big_meas]
                refine lintegral_congr fun η ↦ ?_
                by_cases h : η ∈ B_big <;> simp [f_near, h]
            _ ≤ ENNReal.ofReal (32 * r x)⁻¹ * (μ B_big * TauCeti.maximalFunction μ f x) :=
                mul_le_mul_right
                  (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hB_fin) _
            _ ≤ ENNReal.ofReal (32 * r x)⁻¹ *
                  (ENNReal.ofReal (64 * D * (66 * r x)) * TauCeti.maximalFunction μ f x) :=
                mul_le_mul_right (mul_le_mul_left
                  (curveArcLengthMeasure_ball_le hΓ x (by positivity)) _) _
            _ ≤ ENNReal.ofReal (132 * D) * TauCeti.maximalFunction μ f x := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
                have hne : r x ≠ 0 := hr_pos.ne'
                field_simp [hne]; nlinarith
        have hT3 : ‖smoothCauchyOp Γ ε' f_far ζ - smoothCauchyOp Γ ε' f_far zx‖ₑ ≤
            ENNReal.ofReal (2048 * D) * TauCeti.maximalFunction μ f x := by
          have hsub_eq : smoothCauchyOp Γ ε' f_far ζ - smoothCauchyOp Γ ε' f_far zx =
              ∫ η, (smoothCauchyKernel ε' (η - ζ) - smoothCauchyKernel ε' (η - zx)) *
                f_far η ∂μ := by
            rw [smoothCauchyOp_def, smoothCauchyOp_def,
              ← integral_sub (integrable_smoothCauchyKernel_mul_of_integrable hε' hf_far_int ζ)
                (integrable_smoothCauchyKernel_mul_of_integrable hε' hf_far_int zx)]
            refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ by ring)
          rw [hsub_eq]
          set r0 : ℝ := 33 * r x
          have hr0 : 0 < r0 := by positivity
          have hsum_ann : ∫⁻ η, (∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r0)).indicator
                (fun _ ↦ ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ))) η) *
                  ‖f η‖ₑ ∂μ ≤
              ENNReal.ofReal (128 * D / r0) * TauCeti.maximalFunction μ f x := by
            have hpull : ∀ η : ℂ,
                (∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r0)).indicator
                  (fun _ ↦ ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ))) η) * ‖f η‖ₑ =
                ∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r0)).indicator
                  (fun η ↦
                    ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ)) * ‖f η‖ₑ) η := by
              intro η
              rw [← ENNReal.tsum_mul_right]
              refine tsum_congr fun k ↦ ?_
              by_cases h : η ∈ Metric.ball x (2 ^ (k + 2) * r0) <;> simp [h]
            simp_rw [hpull]
            rw [lintegral_tsum fun k ↦
              ((hf_int.aestronglyMeasurable.eNorm.const_mul _).indicator measurableSet_ball)]
            have hterm : ∀ k : ℕ,
                ∫⁻ η, (Metric.ball x (2 ^ (k + 2) * r0)).indicator
                  (fun η ↦
                    ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ)) * ‖f η‖ₑ) η ∂μ ≤
                ENNReal.ofReal ((64 * D / r0) * (2⁻¹ : ℝ) ^ k) *
                  TauCeti.maximalFunction μ f x := by
              intro k
              have hfin : μ (Metric.ball x (2 ^ (k + 2) * r0)) ≠ ∞ :=
                ((curveArcLengthMeasure_ball_le hΓ x (by positivity)).trans_lt
                  ENNReal.ofReal_lt_top).ne
              calc ∫⁻ η, (Metric.ball x (2 ^ (k + 2) * r0)).indicator
                      (fun η ↦
                        ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ)) * ‖f η‖ₑ) η ∂μ
                  = ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ)) *
                      ∫⁻ η in Metric.ball x (2 ^ (k + 2) * r0), ‖f η‖ₑ ∂μ := by
                    rw [lintegral_indicator measurableSet_ball,
                      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                _ ≤ ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ)) *
                      (μ (Metric.ball x (2 ^ (k + 2) * r0)) * TauCeti.maximalFunction μ f x) :=
                    mul_le_mul_right
                      (TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hfin) _
                _ ≤ ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ)) *
                      (ENNReal.ofReal (64 * D * (2 ^ (k + 2) * r0)) *
                        TauCeti.maximalFunction μ f x) :=
                    mul_le_mul_right (mul_le_mul_left
                      (curveArcLengthMeasure_ball_le hΓ x (by positivity)) _) _
                _ = ENNReal.ofReal ((64 * D / r0) * (2⁻¹ : ℝ) ^ k) *
                      TauCeti.maximalFunction μ f x := by
                    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                    congr 2
                    rw [Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
                    field_simp [hr0.ne']
                    ring
            calc ∑' k : ℕ, ∫⁻ η, (Metric.ball x (2 ^ (k + 2) * r0)).indicator
                    (fun η ↦
                      ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ)) * ‖f η‖ₑ) η ∂μ
                ≤ ∑' k : ℕ, ENNReal.ofReal ((64 * D / r0) * (2⁻¹ : ℝ) ^ k) *
                    TauCeti.maximalFunction μ f x := tsum_le_tsum hterm
              _ = (∑' k : ℕ, ENNReal.ofReal ((64 * D / r0) * (2⁻¹ : ℝ) ^ k)) *
                    TauCeti.maximalFunction μ f x := ENNReal.tsum_mul_right
              _ = ENNReal.ofReal (128 * D / r0) * TauCeti.maximalFunction μ f x := by
                  congr 1
                  have hsumm : Summable (fun k : ℕ ↦ (64 * D / r0) * (2⁻¹ : ℝ) ^ k) :=
                    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
                  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm,
                    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                  congr 1; ring
          calc ‖∫ η, (smoothCauchyKernel ε' (η - ζ) - smoothCauchyKernel ε' (η - zx)) *
                  f_far η ∂μ‖ₑ
              ≤ ∫⁻ η, ‖(smoothCauchyKernel ε' (η - ζ) -
                  smoothCauchyKernel ε' (η - zx)) * f_far η‖ₑ ∂μ :=
                eNorm_integral_le_lintegral_eNorm _
            _ ≤ ∫⁻ η, ENNReal.ofReal (528 * r x) *
                  ((∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r0)).indicator
                    (fun _ ↦ ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ))) η) *
                    ‖f η‖ₑ) ∂μ := by
                refine lintegral_mono fun η ↦ ?_
                by_cases hη : η ∈ B_bigᶜ
                · have hηx : 66 * r x ≤ dist η x := by
                    simpa [B_big, Metric.mem_ball] using hη
                  have hηzx : 45 * r x ≤ ‖η - zx‖ := by
                    have htri := dist_triangle η zx x
                    rw [dist_comm zx x] at htri
                    rw [← dist_eq_norm]; linarith
                  have h2le : 2 * ‖(η - zx) - (η - ζ)‖ ≤ ‖η - zx‖ := by
                    have heq : (η - zx) - (η - ζ) = ζ - zx := by ring
                    rw [heq, ← dist_eq_norm]
                    linarith
                  have hker := norm_smoothCauchyKernel_sub_le hε' h2le
                  rw [norm_sub_rev (smoothCauchyKernel ε' (η - zx))] at hker
                  have hhalf : dist η x / 2 ≤ ‖η - zx‖ := by
                    have htri := dist_triangle η zx x
                    rw [dist_comm zx x] at htri
                    rw [← dist_eq_norm]; linarith
                  have hpt_ker : ‖smoothCauchyKernel ε' (η - ζ) -
                        smoothCauchyKernel ε' (η - zx)‖ ≤
                      528 * r x * dist η x ^ (-2 : ℝ) := by
                    have heq : (η - zx) - (η - ζ) = ζ - zx := by ring
                    rw [heq] at hker
                    have hdist_pos : 0 < dist η x := by linarith
                    have hzx_pos : 0 < ‖η - zx‖ := by linarith
                    have hsq_le : (dist η x / 2) ^ 2 ≤ ‖η - zx‖ ^ 2 :=
                      pow_le_pow_left₀ (by positivity) hhalf 2
                    have h1 : 6 * ‖ζ - zx‖ ≤ 6 * (22 * r x) := by
                      rw [← dist_eq_norm]; linarith
                    calc ‖smoothCauchyKernel ε' (η - ζ) - smoothCauchyKernel ε' (η - zx)‖
                        ≤ 6 * ‖ζ - zx‖ / ‖η - zx‖ ^ 2 := hker
                      _ ≤ 6 * (22 * r x) / (dist η x / 2) ^ 2 :=
                          div_le_div₀ (by positivity) h1 (by positivity) hsq_le
                      _ = 528 * r x * dist η x ^ (-2 : ℝ) := by
                          rw [Real.rpow_neg hdist_pos.le, Real.rpow_two]
                          field_simp [hdist_pos.ne']
                          ring
                  dsimp only [f_far]
                  rw [Set.indicator_of_mem hη, eNorm_mul, ← mul_assoc]
                  refine mul_le_mul_left ?_ _
                  rw [← ofReal_norm]
                  calc ENNReal.ofReal ‖smoothCauchyKernel ε' (η - ζ) -
                          smoothCauchyKernel ε' (η - zx)‖
                      ≤ ENNReal.ofReal (528 * r x * dist η x ^ (-2 : ℝ)) :=
                        ENNReal.ofReal_le_ofReal hpt_ker
                    _ = ENNReal.ofReal (528 * r x) * ENNReal.ofReal (dist η x ^ (-2 : ℝ)) :=
                        ENNReal.ofReal_mul (by positivity)
                    _ ≤ ENNReal.ofReal (528 * r x) * _ :=
                        mul_le_mul_right (TauCeti.ofReal_dist_rpow_neg_le_tsum hr0 (by norm_num)
                          (by dsimp [r0]; linarith)) _
                · simp [f_far, hη]
            _ = ENNReal.ofReal (528 * r x) *
                  ∫⁻ η, (∑' k : ℕ, (Metric.ball x (2 ^ (k + 2) * r0)).indicator
                    (fun _ ↦ ENNReal.ofReal ((2 ^ (k + 1) * r0) ^ (-2 : ℝ))) η) *
                    ‖f η‖ₑ ∂μ :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (528 * r x) *
                  (ENNReal.ofReal (128 * D / r0) * TauCeti.maximalFunction μ f x) :=
                mul_le_mul_right hsum_ann _
            _ = ENNReal.ofReal (2048 * D) * TauCeti.maximalFunction μ f x := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
                congr 2; simp only [r0]; field_simp [hr_pos.ne']; ring
        rw [hfar_eq, hdecomp]
        calc ‖smoothCauchyOp Γ ε' f zx - smoothCauchyOp Γ ε' f_near zx +
                (smoothCauchyOp Γ ε' f_far ζ - smoothCauchyOp Γ ε' f_far zx)‖ₑ
            ≤ ‖smoothCauchyOp Γ ε' f zx‖ₑ + ‖smoothCauchyOp Γ ε' f_near zx‖ₑ +
                ‖smoothCauchyOp Γ ε' f_far ζ - smoothCauchyOp Γ ε' f_far zx‖ₑ :=
              (eNorm_add_le _ _).trans (add_le_add eNorm_sub_le le_rfl)
          _ ≤ ENNReal.ofReal t + ENNReal.ofReal (132 * D) * TauCeti.maximalFunction μ f x +
                ENNReal.ofReal (2048 * D) * TauCeti.maximalFunction μ f x :=
              add_le_add (add_le_add hT1 hT2) hT3
          _ = ENNReal.ofReal t + ENNReal.ofReal (2180 * D) * TauCeti.maximalFunction μ f x := by
              rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
                show 132 * D + 2048 * D = 2180 * D by ring]
          _ ≤ ENNReal.ofReal t + ENNReal.ofReal (2180 * D) * ENNReal.ofReal (γ * t) :=
              add_le_add le_rfl (mul_le_mul_right hxM _)
          _ ≤ ENNReal.ofReal ((1 + δ / 2) * t) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add ht.le (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have : 2180 * D * (γ * t) = (2180 * D * γ) * t := by ring
              nlinarith
      · -- Bounded `Γ` with `r x = (ediam Γ).toReal / 2`: `Γ ⊆ B_big`, so `f_far = 0` on `Γ`.
        have htop : Metric.ediam Γ ≠ ⊤ := by
          intro h; exact hcase (by simp [r, h])
        have hr_eq : r x = (Metric.ediam Γ).toReal / 2 := by
          simp only [r, htop, ↓reduceIte] at hcase ⊢
          rcases min_choice ((1 / 20) * Metric.infDist x Ωᶜ) ((Metric.ediam Γ).toReal / 2)
            with h | h
          · exact absurd h hcase
          · exact h
        have hzero : smoothCauchyMaxOp Γ ε₀ f_far ζ = 0 := by
          rw [smoothCauchyMaxOp_def]
          refine le_antisymm (iSup₂_le fun ε _ ↦ ?_) zero_le
          have hf_ae : ∀ᵐ η ∂μ, f_far η = 0 := by
            have hΓ_ae : ∀ᵐ η ∂μ, η ∈ Γ := by
              rw [ae_iff]
              dsimp only [μ]
              rw [curveArcLengthMeasure_def]
              change (MeasureTheory.Measure.hausdorffMeasure 1).restrict Γ Γᶜ = 0
              rw [Measure.restrict_apply hΓ'.isClosed.measurableSet.compl,
                Set.compl_inter_self, measure_empty]
            filter_upwards [hΓ_ae] with η hη
            have hdist : dist η x ≤ (Metric.ediam Γ).toReal := by
              have hle : edist η x ≤ ENNReal.ofReal (Metric.ediam Γ).toReal := by
                rw [ENNReal.ofReal_toReal htop]
                exact Metric.edist_le_ediam_of_mem hη hxΓ
              rw [edist_dist] at hle
              exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
            have hmem : η ∈ B_big := Metric.mem_ball.mpr (by linarith)
            simp [f_far, hmem]
          have hint0 : smoothCauchyOp Γ ε f_far ζ = 0 := by
            rw [smoothCauchyOp_def]
            refine integral_eq_zero_of_ae ?_
            filter_upwards [hf_ae] with η hη; simp [hη]
          simp [hint0]
        rw [hzero]; exact zero_le
    -- Step B: Big piece of a rotated Lipschitz graph inside `ball x (r x)`.
    obtain ⟨u, φ, hu_norm, hφ_lip, hbig⟩ :=
      exists_bigPiece_lipschitzGraph hΓ hconn hxΓ hr_pos (hr_diam x hx)
    let Gx : Set ℂ := (fun w : ℂ ↦ x + u * w) '' Set.range (lipschitzGraphPt φ)
    have hGx_eq : ((fun w : ℂ ↦ x + u * w) ''
        Set.range (fun t : ℝ ↦ (t : ℂ) + Complex.I * (φ t : ℂ))) = Gx := rfl
    rw [hGx_eq] at hbig
    -- Step C: Apply balayage weak-(1,1) to `f_near` on `Gx`.
    have hf_near_bdd : ∃ M : ℝ, ∀ z : ℂ, ‖f_near z‖ ≤ M := by
      obtain ⟨M, hM⟩ := hf_bdd
      refine ⟨max M 0, fun z ↦ ?_⟩
      dsimp only [f_near]
      by_cases h : z ∈ B_big
      · rw [Set.indicator_of_mem h]; exact (hM z).trans (le_max_left _ _)
      · rw [Set.indicator_of_notMem h, norm_zero]; exact le_max_right _ _
    have hf_near_supp : ∃ R1 : ℝ, ∀ z : ℂ, R1 < ‖z‖ → f_near z = 0 :=
      ⟨R₀, fun z hz ↦ by by_cases h : z ∈ B_big <;> simp [f_near, h, hf_R₀ z hz]⟩
    set S_bad : Set ℂ :=
      {ζ : ℂ | ENNReal.ofReal (δ / 2 * t) < smoothCauchyMaxOp Γ ε₀ f_near ζ} ∩ Gx
    have hS_bad_le : μ S_bad ≤ ENNReal.ofReal (r x / 16) := by
      have hα_pos : ENNReal.ofReal (δ / 2 * t) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hα_top : ENNReal.ofReal (δ / 2 * t) ≠ ∞ := ENNReal.ofReal_ne_top
      have hB_fin : μ B_big ≠ ∞ :=
        ((curveArcLengthMeasure_ball_le hΓ x (by positivity)).trans_lt ENNReal.ofReal_lt_top).ne
      have hf_near_L1 :
          ∫⁻ η, ‖f_near η‖ₑ ∂μ ≤ ENNReal.ofReal (4224 * D * γ * r x * t) := by
        calc ∫⁻ η, ‖f_near η‖ₑ ∂μ
            = ∫⁻ η in B_big, ‖f η‖ₑ ∂μ := by
              rw [← lintegral_indicator hB_big_meas]
              refine lintegral_congr fun η ↦ ?_
              by_cases h : η ∈ B_big <;> simp [f_near, h]
          _ ≤ μ B_big * TauCeti.maximalFunction μ f x :=
              TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hB_fin
          _ ≤ ENNReal.ofReal (64 * D * (66 * r x)) * ENNReal.ofReal (γ * t) :=
              mul_le_mul' (curveArcLengthMeasure_ball_le hΓ x (by positivity)) hxM
          _ = ENNReal.ofReal (4224 * D * γ * r x * t) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      have hmul := mul_curveArcLengthMeasure_inter_graph_lt_smoothCauchyMaxOp_le hΓ (x₀ := x)
        hu_norm hφ_lip hε₀ hf_near_int hf_near_bdd hf_near_supp (ENNReal.ofReal (δ / 2 * t))
      have hmul_le : ENNReal.ofReal (δ / 2 * t) * μ S_bad ≤
          ENNReal.ofReal (δ / 2 * t) * ENNReal.ofReal (r x / 16) := by
        calc ENNReal.ofReal (δ / 2 * t) * μ S_bad
            ≤ ENNReal.ofReal (cauchyBalayageConst L₀) *
                ∫⁻ η, ‖f_near η‖ₑ ∂μ := hmul
          _ ≤ ENNReal.ofReal (cauchyBalayageConst L₀) *
                ENNReal.ofReal (4224 * D * γ * r x * t) := mul_le_mul_right hf_near_L1 _
          _ = ENNReal.ofReal (cauchyBalayageConst L₀ * (4224 * D * γ * r x * t)) :=
              (ENNReal.ofReal_mul hbal_nn).symm
          _ ≤ ENNReal.ofReal ((δ / 2 * t) * (r x / 16)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 : cauchyBalayageConst L₀ * (4224 * D * γ * r x * t) =
                  (8448 * D * cauchyBalayageConst L₀ * γ / δ) * (δ / 2 * t * r x) := by
                field_simp [hδ.ne']; ring
              rw [h1]
              nlinarith [show 0 < δ / 2 * t * r x by positivity]
          _ = ENNReal.ofReal (δ / 2 * t) * ENNReal.ofReal (r x / 16) :=
              ENNReal.ofReal_mul (by positivity)
      exact (ENNReal.mul_le_mul_iff_right hα_pos hα_top).mp hmul_le
    -- Step D: Good subset `H = (ball x (r x) ∩ Gx) \ S_bad ⊆ ball x (r x) ∩ (Ω \ X)`.
    set H : Set ℂ := (Metric.ball x (r x) ∩ Gx) \ S_bad
    have hH_sub : H ⊆ Metric.ball x (r x) ∩ (Ω \ X) := by
      intro ζ ⟨⟨hζB, hζG⟩, hζnot⟩
      refine ⟨hζB, hr_sub_Ω x hx hζB, ?_⟩
      intro hζX
      have hζA : ENNReal.ofReal ((1 + δ) * t) < smoothCauchyMaxOp Γ ε₀ f ζ := hζX.1.1
      have hnear_le : smoothCauchyMaxOp Γ ε₀ f_near ζ ≤ ENNReal.ofReal (δ / 2 * t) := by
        by_contra hgt
        push Not at hgt
        exact hζnot ⟨hgt, hζG⟩
      have htot : smoothCauchyMaxOp Γ ε₀ f ζ ≤ ENNReal.ofReal ((1 + δ) * t) := by
        calc smoothCauchyMaxOp Γ ε₀ f ζ
            ≤ smoothCauchyMaxOp Γ ε₀ f_near ζ + smoothCauchyMaxOp Γ ε₀ f_far ζ := by
              rw [hf_split]
              exact smoothCauchyMaxOp_add_le hε₀ hf_near_int hf_far_int ζ
          _ ≤ ENNReal.ofReal (δ / 2 * t) + ENNReal.ofReal ((1 + δ / 2) * t) :=
              add_le_add hnear_le (hfar_bd ζ hζB)
          _ = ENNReal.ofReal ((1 + δ) * t) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; ring
      exact not_lt_of_ge htot hζA
    have hH_meas_ge : ENNReal.ofReal (r x / 16) ≤ μ H := by
      have hcov : Metric.ball x (r x) ∩ Gx ⊆ H ∪ S_bad := fun ζ hζ ↦ by
        by_cases h : ζ ∈ S_bad
        · exact Or.inr h
        · exact Or.inl ⟨hζ, h⟩
      have hadd : ENNReal.ofReal (r x / 8) ≤ μ H + ENNReal.ofReal (r x / 16) := by
        calc ENNReal.ofReal (r x / 8)
            ≤ μ (Metric.ball x (r x) ∩ Gx) := hbig
          _ ≤ μ H + μ S_bad := (measure_mono hcov).trans (measure_union_le H S_bad)
          _ ≤ μ H + ENNReal.ofReal (r x / 16) := add_le_add le_rfl hS_bad_le
      have h8 : ENNReal.ofReal (r x / 8) =
          ENNReal.ofReal (r x / 16) + ENNReal.ofReal (r x / 16) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      rw [h8] at hadd
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hadd
    rw [setLIntegral_one, lintegral_indicator (hΩ_open.measurableSet.diff hX_meas),
      Measure.restrict_restrict (hΩ_open.measurableSet.diff hX_meas), setLIntegral_const,
      Set.inter_comm]
    calc μ (Metric.ball x (4 * r x))
        ≤ ENNReal.ofReal (64 * D * (4 * r x)) :=
          curveArcLengthMeasure_ball_le hΓ x (by positivity)
      _ = ENNReal.ofReal (4096 * D) * ENNReal.ofReal (r x / 16) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (4096 * D) * μ H := mul_le_mul_right hH_meas_ge _
      _ ≤ ENNReal.ofReal (4096 * D) * μ (Metric.ball x (r x) ∩ (Ω \ X)) :=
          mul_le_mul_right (measure_mono hH_sub) _
  -- Step E: Sum via `TauCeti.exists_superset_setLIntegral_le`.
  obtain ⟨U, _, hXU, hU⟩ := TauCeti.exists_superset_setLIntegral_le (μ := μ)
    (X := X) (S := Ω) hr_bounds hr_sub_Ω hball_est
  rw [setLIntegral_one, lintegral_indicator (hΩ_open.measurableSet.diff hX_meas),
    Measure.restrict_restrict (hΩ_open.measurableSet.diff hX_meas), setLIntegral_const,
    Set.inter_eq_left.mpr Set.sdiff_subset] at hU
  have hX_le_diff : μ X ≤ ENNReal.ofReal (4096 * D) * μ (Ω \ X) :=
    (measure_mono hXU).trans hU
  have hΩ_split : μ X + μ (Ω \ X) = μ Ω := by
    rw [← measure_union disjoint_sdiff_self_right (hΩ_open.measurableSet.diff hX_meas),
      Set.union_sdiff_cancel hX_sub_Ω]
  have hX_le_Ω : μ X ≤ ENNReal.ofReal (4096 * D / (4096 * D + 1)) * μ Ω := by
    have hmul : ENNReal.ofReal (4096 * D + 1) * μ X ≤ ENNReal.ofReal (4096 * D) * μ Ω := by
      calc ENNReal.ofReal (4096 * D + 1) * μ X
          = ENNReal.ofReal (4096 * D) * μ X + μ X := by
            rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one, add_mul,
              one_mul]
        _ ≤ ENNReal.ofReal (4096 * D) * μ X + ENNReal.ofReal (4096 * D) * μ (Ω \ X) :=
            add_le_add le_rfl hX_le_diff
        _ = ENNReal.ofReal (4096 * D) * (μ X + μ (Ω \ X)) := (mul_add _ _ _).symm
        _ = ENNReal.ofReal (4096 * D) * μ Ω := by rw [hΩ_split]
    have hden_pos : ENNReal.ofReal (4096 * D + 1) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hden_top : ENNReal.ofReal (4096 * D + 1) ≠ ∞ := ENNReal.ofReal_ne_top
    refine (ENNReal.mul_le_mul_iff_right hden_pos hden_top).mp ?_
    calc ENNReal.ofReal (4096 * D + 1) * μ X
        ≤ ENNReal.ofReal (4096 * D) * μ Ω := hmul
      _ = ENNReal.ofReal (4096 * D + 1) *
            (ENNReal.ofReal (4096 * D / (4096 * D + 1)) * μ Ω) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp [show (4096 * D + 1 : ℝ) ≠ 0 by positivity]
  have hA_eq : μ A = μ (A ∩ Γ) := by
    dsimp only [μ]
    rw [curveArcLengthMeasure_def, Measure.restrict_apply' hΓ'.isClosed.measurableSet,
      Measure.restrict_apply' hΓ'.isClosed.measurableSet, Set.inter_assoc, Set.inter_self]
  have hA_cov : A ∩ Γ ⊆ X ∪ Mset := fun ζ ⟨hζA, hζΓ⟩ ↦ by
    by_cases hM : ζ ∈ Mset
    · exact Or.inr hM
    · exact Or.inl ⟨⟨hζA, hM⟩, hζΓ⟩
  calc μ A = μ (A ∩ Γ) := hA_eq
    _ ≤ μ X + μ Mset := (measure_mono hA_cov).trans (measure_union_le X Mset)
    _ ≤ ENNReal.ofReal (4096 * D / (4096 * D + 1)) * μ Ω + μ Mset := add_le_add hX_le_Ω le_rfl

/-- Explicit constant for the $L^p$ bound of `smoothCauchyMaxOp` obtained by layer-cake
integration of `good_lambda_smoothCauchyMaxOp`. -/
noncomputable def smoothCauchyMaxLpConst (D p : ℝ) : ℝ :=
  let θ : ℝ := 4096 * D / (4096 * D + 1)
  let δ : ℝ := ((1 + θ) / (2 * θ)) ^ (1 / p) - 1
  let γ : ℝ := goodLambdaGamma D δ
  ((2 / (1 - θ)) * (((1 + δ) / γ) ^ p * (p * 2 ^ p / (p - 1) * (512 * D ^ 2)))) ^ (1 / p)

theorem smoothCauchyMaxLpConst_def (D p : ℝ) :
    smoothCauchyMaxLpConst D p =
      let θ : ℝ := 4096 * D / (4096 * D + 1)
      let δ : ℝ := ((1 + θ) / (2 * θ)) ^ (1 / p) - 1
      let γ : ℝ := goodLambdaGamma D δ
      ((2 / (1 - θ)) * (((1 + δ) / γ) ^ p * (p * 2 ^ p / (p - 1) * (512 * D ^ 2)))) ^ (1 / p) :=
  rfl

theorem smoothCauchyMaxLpConst_nonneg {D p : ℝ} (hD : 1 ≤ D) (hp : 1 < p) :
    0 ≤ smoothCauchyMaxLpConst D p := by
  rw [smoothCauchyMaxLpConst_def]
  have hD_pos : 0 < D := by linarith
  have hp_pos : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set θ : ℝ := 4096 * D / (4096 * D + 1)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hratio_gt1 : 1 < (1 + θ) / (2 * θ) := by rw [one_lt_div (by positivity)]; linarith
  set δ : ℝ := ((1 + θ) / (2 * θ)) ^ (1 / p) - 1
  have hδ_pos : 0 < δ := by
    have : 1 < ((1 + θ) / (2 * θ)) ^ (1 / p) := Real.one_lt_rpow hratio_gt1 (by positivity)
    linarith
  have hγ_pos : 0 < goodLambdaGamma D δ := goodLambdaGamma_pos hD hδ_pos
  exact Real.rpow_nonneg (by positivity) _

/-- Uniform $L^p(\sigma_\Gamma)$ bound for `Complex.smoothCauchyMaxOp` on bounded compactly
supported densities, obtained by layer-cake integration of the good-$\lambda$ inequality. -/
theorem lintegral_rpow_smoothCauchyMaxOp_le {D : ℝ} {Γ : Set ℂ}
    (hΓ : IsAhlforsDavidOneRegularSet D Γ) (hconn : IsConnected Γ)
    {ε₀ p : ℝ} (hε₀ : 0 < ε₀) (hp : 1 < p)
    {f : ℂ → ℂ} (hf_int : Integrable f (curveArcLengthMeasure Γ))
    (hf_bdd : ∃ M : ℝ, ∀ z : ℂ, ‖f z‖ ≤ M)
    (hf_supp : ∃ R₀ : ℝ, ∀ z : ℂ, R₀ < ‖z‖ → f z = 0) :
    ∫⁻ ζ, smoothCauchyMaxOp Γ ε₀ f ζ ^ p ∂curveArcLengthMeasure Γ ≤
      ENNReal.ofReal (smoothCauchyMaxLpConst D p ^ p) *
        ∫⁻ ζ, ‖f ζ‖ₑ ^ p ∂curveArcLengthMeasure Γ := by
  let μ := curveArcLengthMeasure Γ
  have hD_ge : 1 ≤ D := hΓ.one_le
  have hD_pos : 0 < D := by linarith
  have hp_pos : 0 < p := by linarith
  set θ : ℝ := 4096 * D / (4096 * D + 1)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hratio_gt1 : 1 < (1 + θ) / (2 * θ) := by
    rw [one_lt_div (by positivity)]; linarith
  set δ : ℝ := ((1 + θ) / (2 * θ)) ^ (1 / p) - 1
  have h1d_eq : 1 + δ = ((1 + θ) / (2 * θ)) ^ (1 / p) := by ring
  have hδ_pos : 0 < δ := by
    have : 1 < ((1 + θ) / (2 * θ)) ^ (1 / p) := Real.one_lt_rpow hratio_gt1 (by positivity)
    linarith
  have h1d_pos : 0 < 1 + δ := by linarith
  have h1d_pow : (1 + δ) ^ p = (1 + θ) / (2 * θ) := by
    rw [h1d_eq, ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have h1d_mul_θ : (1 + δ) ^ p * θ = (1 + θ) / 2 := by
    rw [h1d_pow]; field_simp [hθ_pos.ne']
  set γ : ℝ := goodLambdaGamma D δ
  have hγ_pos : 0 < γ := goodLambdaGamma_pos hD_ge hδ_pos
  set I : ℝ≥0∞ := ∫⁻ ζ, smoothCauchyMaxOp Γ ε₀ f ζ ^ p ∂μ
  obtain ⟨R₀, hR₀⟩ := hf_supp
  have hI_lt_top : I < ⊤ := lintegral_rpow_smoothCauchyMaxOp_lt_top hΓ hε₀ hp hf_int hR₀
  have hmeas_T : Measurable (smoothCauchyMaxOp Γ ε₀ f) :=
    measurable_smoothCauchyMaxOp hε₀ hf_int
  have hmeas_M : Measurable (TauCeti.maximalFunction μ f) := measurable_maximalFunction_curve μ f
  -- Layer-cake on `ENNReal.ofReal (1 + δ)⁻¹ * smoothCauchyMaxOp Γ ε₀ f`.
  have hstep1 : ENNReal.ofReal ((1 + δ)⁻¹ ^ p) * I ≤
      ENNReal.ofReal θ * I +
        ENNReal.ofReal (γ⁻¹ ^ p) * ∫⁻ ζ, TauCeti.maximalFunction μ f ζ ^ p ∂μ := by
    have hlhs : ENNReal.ofReal ((1 + δ)⁻¹ ^ p) * I =
        ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
          μ {ζ : ℂ | ENNReal.ofReal ((1 + δ) * t) < smoothCauchyMaxOp Γ ε₀ f ζ} *
            ENNReal.ofReal (t ^ (p - 1)) := by
      have h1 := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
        (u := fun ζ ↦ ENNReal.ofReal (1 + δ)⁻¹ * smoothCauchyMaxOp Γ ε₀ f ζ)
        (measurable_const.mul hmeas_T).aemeasurable hp_pos
      have hleft :
          ∫⁻ ζ, (ENNReal.ofReal (1 + δ)⁻¹ * smoothCauchyMaxOp Γ ε₀ f ζ) ^ p ∂μ =
            ENNReal.ofReal ((1 + δ)⁻¹ ^ p) * I := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr h1d_pos.le) hp_pos.le]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [← hleft, h1]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      congr 2
      ext ζ
      simp only [Set.mem_ofPred_eq]
      rw [ENNReal.ofReal_mul h1d_pos.le]
      have hpos : ENNReal.ofReal (1 + δ) ≠ 0 := (ENNReal.ofReal_pos.mpr h1d_pos).ne'
      have htop : ENNReal.ofReal (1 + δ) ≠ ∞ := ENNReal.ofReal_ne_top
      constructor
      · intro hlt
        refine ((ENNReal.mul_lt_mul_iff_right hpos htop).mpr hlt).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul h1d_pos.le, mul_inv_cancel₀ h1d_pos.ne',
          ENNReal.ofReal_one, one_mul]
      · intro hlt
        refine (ENNReal.mul_lt_mul_iff_right hpos htop).mp ?_
        conv_rhs =>
          rw [← mul_assoc, ← ENNReal.ofReal_mul h1d_pos.le, mul_inv_cancel₀ h1d_pos.ne',
            ENNReal.ofReal_one, one_mul]
        exact hlt
    have hrhs1 : ENNReal.ofReal θ * I =
        ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal θ * μ {ζ : ℂ | ENNReal.ofReal t < smoothCauchyMaxOp Γ ε₀ f ζ} *
            ENNReal.ofReal (t ^ (p - 1)) := by
      dsimp only [I]
      rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hmeas_T.aemeasurable hp_pos,
        ← mul_assoc, mul_comm (ENNReal.ofReal θ), mul_assoc,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hrhs2 :
        ENNReal.ofReal (γ⁻¹ ^ p) * ∫⁻ ζ, TauCeti.maximalFunction μ f ζ ^ p ∂μ =
          ENNReal.ofReal p * ∫⁻ t in Set.Ioi (0 : ℝ),
            μ {ζ : ℂ | ENNReal.ofReal (γ * t) < TauCeti.maximalFunction μ f ζ} *
              ENNReal.ofReal (t ^ (p - 1)) := by
      have h1 := TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
        (u := fun ζ ↦ ENNReal.ofReal γ⁻¹ * TauCeti.maximalFunction μ f ζ)
        (measurable_const.mul hmeas_M).aemeasurable hp_pos
      have hleft : ∫⁻ ζ, (ENNReal.ofReal γ⁻¹ * TauCeti.maximalFunction μ f ζ) ^ p ∂μ =
          ENNReal.ofReal (γ⁻¹ ^ p) * ∫⁻ ζ, TauCeti.maximalFunction μ f ζ ^ p ∂μ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr hγ_pos.le) hp_pos.le]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      rw [← hleft, h1]
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      congr 2
      ext ζ
      simp only [Set.mem_ofPred_eq]
      rw [ENNReal.ofReal_mul hγ_pos.le]
      have hpos : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ_pos).ne'
      have htop : ENNReal.ofReal γ ≠ ∞ := ENNReal.ofReal_ne_top
      constructor
      · intro hlt
        refine ((ENNReal.mul_lt_mul_iff_right hpos htop).mpr hlt).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul hγ_pos.le, mul_inv_cancel₀ hγ_pos.ne',
          ENNReal.ofReal_one, one_mul]
      · intro hlt
        refine (ENNReal.mul_lt_mul_iff_right hpos htop).mp ?_
        conv_rhs =>
          rw [← mul_assoc, ← ENNReal.ofReal_mul hγ_pos.le, mul_inv_cancel₀ hγ_pos.ne',
            ENNReal.ofReal_one, one_mul]
        exact hlt
    rw [hlhs, hrhs1, hrhs2, ← mul_add]
    refine mul_le_mul_right ?_ _
    have hmeas_w1 : Measurable (fun t : ℝ ↦
        ENNReal.ofReal θ * μ {ζ : ℂ | ENNReal.ofReal t < smoothCauchyMaxOp Γ ε₀ f ζ} *
          ENNReal.ofReal (t ^ (p - 1))) := by
      have hanti : Antitone (fun t : ℝ ↦
          μ {ζ : ℂ | ENNReal.ofReal t < smoothCauchyMaxOp Γ ε₀ f ζ}) := fun s t hst ↦
        measure_mono fun _ h ↦ (ENNReal.ofReal_le_ofReal hst).trans_lt h
      exact (measurable_const.mul hanti.measurable).mul
        (measurable_id.pow_const (p - 1)).ennreal_ofReal
    rw [← lintegral_add_left hmeas_w1]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    rw [← add_mul]
    exact mul_le_mul_left
      (good_lambda_smoothCauchyMaxOp hΓ hconn hε₀ hδ_pos ht hf_int hf_bdd ⟨R₀, hR₀⟩) _
  -- Multiply by `(1 + δ) ^ p` and absorb `((1 + θ) / 2) * I` into LHS (using `I < ⊤`).
  have hstep2 : ENNReal.ofReal ((1 - θ) / 2) * I ≤
      ENNReal.ofReal (((1 + δ) / γ) ^ p) *
        ∫⁻ ζ, TauCeti.maximalFunction μ f ζ ^ p ∂μ := by
    have hmul := mul_le_mul_right hstep1 (ENNReal.ofReal ((1 + δ) ^ p))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow h1d_pos.le
      (inv_nonneg.mpr h1d_pos.le), mul_inv_cancel₀ h1d_pos.ne', Real.one_rpow,
      ENNReal.ofReal_one, one_mul, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      h1d_mul_θ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← Real.mul_rpow h1d_pos.le (inv_nonneg.mpr hγ_pos.le), ← div_eq_mul_inv] at hmul
    have hsplit : I = ENNReal.ofReal ((1 + θ) / 2) * I + ENNReal.ofReal ((1 - θ) / 2) * I := by
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have : (1 + θ) / 2 + (1 - θ) / 2 = 1 := by ring
      rw [this, ENNReal.ofReal_one, one_mul]
    conv_lhs at hmul => rw [hsplit]
    exact (ENNReal.add_le_add_iff_left
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_lt_top).ne).mp hmul
  have hmax := lintegral_rpow_maximalFunction_curve_le hΓ hf_int.aestronglyMeasurable.eNorm hp
  have hstep3 : I ≤ ENNReal.ofReal (2 / (1 - θ)) *
      (ENNReal.ofReal (((1 + δ) / γ) ^ p) *
        (ENNReal.ofReal (p * 2 ^ p / (p - 1) * (512 * D ^ 2)) *
          ∫⁻ ζ, ‖f ζ‖ₑ ^ p ∂μ)) := by
    have hmul := mul_le_mul_right (hstep2.trans (mul_le_mul_right hmax _))
      (ENNReal.ofReal (2 / (1 - θ)))
    refine (le_of_eq ?_).trans hmul
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h1 : 2 / (1 - θ) * ((1 - θ) / 2) = 1 := by field_simp [h1mθ_pos.ne']
    rw [h1, ENNReal.ofReal_one, one_mul]
  refine hstep3.trans_eq ?_
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [smoothCauchyMaxLpConst_def]
  have hbase_nn :
      0 ≤ (2 / (1 - θ)) * (((1 + δ) / γ) ^ p * (p * 2 ^ p / (p - 1) * (512 * D ^ 2))) := by
    positivity
  change (2 / (1 - θ)) * ((1 + δ) / γ) ^ p * (p * 2 ^ p / (p - 1) * (512 * D ^ 2)) =
    (((2 / (1 - θ)) * (((1 + δ) / γ) ^ p * (p * 2 ^ p / (p - 1) * (512 * D ^ 2)))) ^ (1 / p)) ^ p
  rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  ring

/-- Complete proof under standard Lean axioms of the Calderón–Coifman–McIntosh–Meyer–David $L^p$
Cauchy
singular integral theorem on connected Ahlfors–David $1$-regular planar sets
$\Gamma \subseteq \mathbb{C}$. -/
theorem david_cauchyIntegral_Lp_bounded_proof {D : ℝ} (hD : 1 ≤ D) {p : ℝ} (hp : 1 < p) :
    ∃ B : ℝ≥0, ∀ Γ : Set ℂ, IsAhlforsDavidOneRegularSet D Γ → IsConnected Γ →
      ∀ f : ℂ → ℂ, MemLp f (ENNReal.ofReal p) (curveArcLengthMeasure Γ) →
        ∀ ε : ℝ, 0 < ε →
          MemLp (fun ζ ↦ ∫ η in (Metric.closedBall ζ ε)ᶜ,
              f η / (η - ζ) ∂curveArcLengthMeasure Γ)
            (ENNReal.ofReal p) (curveArcLengthMeasure Γ) ∧
          eLpNorm (fun ζ ↦ ∫ η in (Metric.closedBall ζ ε)ᶜ,
              f η / (η - ζ) ∂curveArcLengthMeasure Γ)
            (ENNReal.ofReal p) (curveArcLengthMeasure Γ) ≤
            (B : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) (curveArcLengthMeasure Γ) := by
  have hD_pos : 0 < D := by linarith
  have hp_pos : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set C_max : ℝ := (p * 2 ^ p / (p - 1) * (512 * D ^ 2)) ^ (1 / p)
  set B_real : ℝ := smoothCauchyMaxLpConst D p + 256 * D * C_max
  have hB_nn : 0 ≤ B_real := by
    have h1 : 0 ≤ smoothCauchyMaxLpConst D p := smoothCauchyMaxLpConst_nonneg hD hp
    have h2 : 0 ≤ C_max := Real.rpow_nonneg (by positivity) _
    positivity
  refine ⟨Real.toNNReal B_real, fun Γ hΓ hconn f hf ε hε ↦ ?_⟩
  let μ := curveArcLengthMeasure Γ
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have : SigmaFinite μ := by
    have : IsLocallyFiniteMeasure μ := by
      simpa [μ, curveArcLengthMeasure_def, Nat.cast_one] using hΓ'.isLocallyFiniteMeasure_restrict
    infer_instance
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  -- Step 1: Uniform `L^p` bound for any bounded compactly supported integrable `h`.
  have hbd_compact : ∀ (h : ℂ → ℂ), Integrable h μ →
      (∃ M : ℝ, ∀ z : ℂ, ‖h z‖ ≤ M) →
      (∃ R₀ : ℝ, ∀ z : ℂ, R₀ < ‖z‖ → h z = 0) →
      eLpNorm (fun ζ ↦ ∫ η in (Metric.closedBall ζ ε)ᶜ, h η / (η - ζ) ∂μ)
          (ENNReal.ofReal p) μ ≤
        (Real.toNNReal B_real : ℝ≥0∞) * eLpNorm h (ENNReal.ofReal p) μ := by
    intro h hh_int hh_bdd hh_supp
    let Th : ℂ → ℂ :=
      fun ζ ↦ ∫ η in (Metric.closedBall ζ ε)ᶜ, h η / (η - ζ) ∂μ
    have hTh_sm : StronglyMeasurable Th := by
      let h_mk := hh_int.aestronglyMeasurable.mk h
      have h_mk_sm : StronglyMeasurable h_mk := hh_int.aestronglyMeasurable.stronglyMeasurable_mk
      have h_ae : h =ᵐ[μ] h_mk := hh_int.aestronglyMeasurable.ae_eq_mk
      let S : Set (ℂ × ℂ) := {q : ℂ × ℂ | ε < dist q.2 q.1}
      have hS_meas : MeasurableSet S :=
        (isOpen_lt continuous_const (continuous_snd.dist continuous_fst)).measurableSet
      let K : ℂ × ℂ → ℂ := S.indicator (fun q ↦ h_mk q.2 / (q.2 - q.1))
      have hK_sm : StronglyMeasurable K := by
        have heq_k : (fun q : ℂ × ℂ ↦ h_mk q.2 / (q.2 - q.1)) =
            fun q : ℂ × ℂ ↦ h_mk q.2 * (q.2 - q.1)⁻¹ := by
          ext q; exact div_eq_mul_inv _ _
        dsimp only [K]
        rw [heq_k]
        exact ((h_mk_sm.comp_measurable measurable_snd).mul
          (measurable_snd.sub measurable_fst).inv.stronglyMeasurable).indicator hS_meas
      have heq : Th = fun ζ ↦ ∫ η, K (ζ, η) ∂μ := by
        ext ζ
        have hcongr : ∫ η in (Metric.closedBall ζ ε)ᶜ, h η / (η - ζ) ∂μ =
            ∫ η in (Metric.closedBall ζ ε)ᶜ, h_mk η / (η - ζ) ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae h_ae] with η hη; rw [hη]
        rw [show Th ζ = ∫ η in (Metric.closedBall ζ ε)ᶜ, h η / (η - ζ) ∂μ from rfl,
          hcongr, ← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet]
        congr 1; ext η
        by_cases hη : η ∈ (Metric.closedBall ζ ε)ᶜ
        · have hm : (ζ, η) ∈ S := by simpa [S, Metric.mem_closedBall] using hη
          simp [K, hη, hm]
        · have hm : (ζ, η) ∉ S := by simpa [S, Metric.mem_closedBall] using hη
          simp [K, hη, hm]
      rw [heq]
      exact hK_sm.integral_prod_right'
    have hpt : ∀ ζ : ℂ, ‖Th ζ‖ₑ ≤
        ‖smoothCauchyMaxOp Γ ε h ζ +
          ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ h ζ‖ₑ := by
      intro ζ
      rw [eNorm_eq_self]
      have h1 := enorm_sharpCauchy_sub_smoothCauchyOp_le hΓ hε hh_int ζ
      have h2 := enorm_smoothCauchyOp_le_smoothCauchyMaxOp Γ (ε := ε) (ε₀ := ε) le_rfl h ζ
      calc ‖Th ζ‖ₑ
          = ‖smoothCauchyOp Γ ε h ζ + (Th ζ - smoothCauchyOp Γ ε h ζ)‖ₑ := by
            congr 1; ring
        _ ≤ ‖smoothCauchyOp Γ ε h ζ‖ₑ +
              ‖Th ζ - smoothCauchyOp Γ ε h ζ‖ₑ := eNorm_add_le _ _
        _ ≤ smoothCauchyMaxOp Γ ε h ζ +
              ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ h ζ := add_le_add h2 h1
    have h1_Lp : eLpNorm (smoothCauchyMaxOp Γ ε h) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (smoothCauchyMaxLpConst D p) * eLpNorm h (ENNReal.ofReal p) μ := by
      have hmeas_T := measurable_smoothCauchyMaxOp hε hh_int
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hmeas_T.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hh_int.aestronglyMeasurable,
        hp_toReal]
      simp_rw [eNorm_eq_self]
      have hle := lintegral_rpow_smoothCauchyMaxOp_le hΓ hconn hε hp hh_int hh_bdd hh_supp
      calc (∫⁻ ζ, smoothCauchyMaxOp Γ ε h ζ ^ p ∂μ) ^ (1 / p)
          ≤ (ENNReal.ofReal (smoothCauchyMaxLpConst D p ^ p) *
              ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ) ^ (1 / p) :=
            ENNReal.rpow_le_rpow hle (by positivity)
        _ = ENNReal.ofReal (smoothCauchyMaxLpConst D p) *
              (∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ) ^ (1 / p) := by
            have hnn : 0 ≤ smoothCauchyMaxLpConst D p := smoothCauchyMaxLpConst_nonneg hD hp
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn p) (by positivity),
              ← Real.rpow_mul hnn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have h2_Lp : eLpNorm (fun ζ ↦ ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ h ζ)
          (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (256 * D * C_max) * eLpNorm h (ENNReal.ofReal p) μ := by
      have hmeas_M := measurable_maximalFunction_curve μ h
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top
          (hmeas_M.const_mul _).aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hh_int.aestronglyMeasurable,
        hp_toReal]
      simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
      rw [lintegral_const_mul' _ _
          (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top).ne,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      have hmax := lintegral_rpow_maximalFunction_curve_le hΓ hh_int.aestronglyMeasurable.eNorm hp
      calc ENNReal.ofReal (256 * D) *
              (∫⁻ ζ, TauCeti.maximalFunction μ h ζ ^ p ∂μ) ^ (1 / p)
          ≤ ENNReal.ofReal (256 * D) *
              (ENNReal.ofReal (p * 2 ^ p / (p - 1) * (512 * D ^ 2)) *
                ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ) ^ (1 / p) :=
            mul_le_mul_right (ENNReal.rpow_le_rpow hmax (by positivity)) _
        _ = ENNReal.ofReal (256 * D * C_max) * (∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ) ^ (1 / p) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h1le : 1 ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
    calc eLpNorm Th (ENNReal.ofReal p) μ
        ≤ eLpNorm (fun ζ ↦ smoothCauchyMaxOp Γ ε h ζ +
            ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ h ζ) (ENNReal.ofReal p) μ :=
          eLpNorm_mono_eNorm hTh_sm.aestronglyMeasurable hpt
      _ ≤ eLpNorm (smoothCauchyMaxOp Γ ε h) (ENNReal.ofReal p) μ +
            eLpNorm (fun ζ ↦ ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ h ζ)
              (ENNReal.ofReal p) μ := eLpNorm_add_le h1le
      _ ≤ ENNReal.ofReal (smoothCauchyMaxLpConst D p) * eLpNorm h (ENNReal.ofReal p) μ +
            ENNReal.ofReal (256 * D * C_max) * eLpNorm h (ENNReal.ofReal p) μ :=
          add_le_add h1_Lp h2_Lp
      _ = (Real.toNNReal B_real : ℝ≥0∞) * eLpNorm h (ENNReal.ofReal p) μ := by
          have h1_nn : 0 ≤ smoothCauchyMaxLpConst D p := smoothCauchyMaxLpConst_nonneg hD hp
          have h2_nn : 0 ≤ 256 * D * C_max := by
            have : 0 ≤ C_max := Real.rpow_nonneg (by positivity) _; positivity
          rw [← add_mul, ← ENNReal.ofReal_add h1_nn h2_nn]; rfl
  -- Step 2: Truncate general `f ∈ L^p(μ)` by compactly supported bounded `f_n`.
  let g : ℂ → ℂ := hf.aestronglyMeasurable.mk f
  have hg_sm : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_memLp : MemLp g (ENNReal.ofReal p) μ := hf.ae_eq hfg
  let fn : ℕ → ℂ → ℂ := fun n ↦
    (Metric.closedBall (0 : ℂ) (n : ℝ) ∩ {z : ℂ | ‖g z‖ ≤ (n : ℝ)}).indicator g
  have hfn_sm : ∀ n : ℕ, StronglyMeasurable (fn n) := fun n ↦
    hg_sm.indicator (isClosed_closedBall.measurableSet.inter
      (measurableSet_le hg_sm.norm.measurable measurable_const))
  have hfn_bdd : ∀ n : ℕ, ∃ M : ℝ, ∀ z : ℂ, ‖fn n z‖ ≤ M := fun n ↦ by
    refine ⟨n, fun z ↦ ?_⟩
    dsimp only [fn]
    by_cases h : z ∈ Metric.closedBall (0 : ℂ) (n : ℝ) ∩ {z : ℂ | ‖g z‖ ≤ (n : ℝ)}
    · rw [Set.indicator_of_mem h]; exact h.2
    · rw [Set.indicator_of_notMem h, norm_zero]; exact Nat.cast_nonneg n
  have hfn_supp : ∀ n : ℕ, ∃ R₀ : ℝ, ∀ z : ℂ, R₀ < ‖z‖ → fn n z = 0 := fun n ↦ by
    refine ⟨n, fun z hz ↦ ?_⟩
    have hnot :
        z ∉ Metric.closedBall (0 : ℂ) (n : ℝ) ∩ {z : ℂ | ‖g z‖ ≤ (n : ℝ)} := fun h ↦ by
      have : ‖z‖ ≤ n := by simpa [Metric.mem_closedBall, dist_zero_right] using h.1
      linarith
    exact Set.indicator_of_notMem hnot g
  have hfn_int : ∀ n : ℕ, Integrable (fn n) μ := fun n ↦ by
    have hball_fin : μ (Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)) < ⊤ :=
      (curveArcLengthMeasure_closedBall_le hΓ 0 (by positivity)).trans_lt ENNReal.ofReal_lt_top
    have hdom : Integrable ((Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)).indicator
        (fun _ : ℂ ↦ (n : ℝ))) μ :=
      (integrableOn_const hball_fin.ne).integrable_indicator isClosed_closedBall.measurableSet
    refine hdom.mono' (hfn_sm n).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [fn]
    by_cases h : z ∈ Metric.closedBall (0 : ℂ) (n : ℝ) ∩ {z : ℂ | ‖g z‖ ≤ (n : ℝ)}
    · have hmem : z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1) :=
        Metric.closedBall_subset_closedBall (by linarith) h.1
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hmem]
      exact h.2
    · rw [Set.indicator_of_notMem h, norm_zero]
      by_cases hmem : z ∈ Metric.closedBall (0 : ℂ) ((n : ℝ) + 1)
      · rw [Set.indicator_of_mem hmem]; exact Nat.cast_nonneg n
      · rw [Set.indicator_of_notMem hmem]
  have hfn_le : ∀ n z, ‖fn n z‖ ≤ ‖g z‖ := fun n z ↦ by
    dsimp only [fn]
    by_cases h : z ∈ Metric.closedBall (0 : ℂ) (n : ℝ) ∩ {z : ℂ | ‖g z‖ ≤ (n : ℝ)}
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _
  have hfn_tendsto : ∀ z : ℂ, Tendsto (fun n : ℕ ↦ fn n z) atTop (nhds (g z)) := by
    intro z
    obtain ⟨N, hN⟩ := exists_nat_ge (max ‖z‖ ‖g z‖)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hmem :
        z ∈ Metric.closedBall (0 : ℂ) (n : ℝ) ∩ {z : ℂ | ‖g z‖ ≤ (n : ℝ)} := by
      refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
      · rw [dist_zero_right]
        exact (le_max_left _ _).trans (hN.trans (by exact_mod_cast hn))
      · exact (le_max_right _ _).trans (hN.trans (by exact_mod_cast hn))
    exact Set.indicator_of_mem hmem g
  -- Step 3: Pointwise convergence `T_ε (fn n) ζ → T_ε f ζ` via Hölder + DCT.
  let Tf : ℂ → ℂ := fun ζ ↦ ∫ η in (Metric.closedBall ζ ε)ᶜ, f η / (η - ζ) ∂μ
  let Tfn : ℕ → ℂ → ℂ :=
    fun n ζ ↦ ∫ η in (Metric.closedBall ζ ε)ᶜ, fn n η / (η - ζ) ∂μ
  have hTfn_tendsto : ∀ ζ : ℂ, Tendsto (fun n : ℕ ↦ Tfn n ζ) atTop (nhds (Tf ζ)) := by
    intro ζ
    have hcongr_Tf : Tf ζ = ∫ η in (Metric.closedBall ζ ε)ᶜ, g η / (η - ζ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hfg] with η hη; rw [hη]
    rw [hcongr_Tf]
    set q : ℝ := p / (p - 1)
    have hq_gt1 : 1 < q := by rw [one_lt_div hp1]; linarith
    have hq_pos : 0 < q := by linarith
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
      simp only [q]; field_simp [hp_pos.ne', hp1.ne']; ring⟩
    have hker_memLp : MemLp
        ((Metric.closedBall ζ ε)ᶜ.indicator (fun η : ℂ ↦ ‖η - ζ‖⁻¹))
        (ENNReal.ofReal q) μ := by
      have hmeas_k : Measurable
          ((Metric.closedBall ζ ε)ᶜ.indicator (fun η : ℂ ↦ ‖η - ζ‖⁻¹)) :=
        ((continuous_id.sub continuous_const).norm.measurable.inv).indicator
          isClosed_closedBall.isOpen_compl.measurableSet
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top hmeas_k.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le]
      have hset : (Metric.closedBall ζ ε)ᶜ = {η : ℂ | ε < dist η ζ} := by
        ext η; simp [Metric.mem_closedBall]
      have hle_tail :
          ∫⁻ η, ‖(Metric.closedBall ζ ε)ᶜ.indicator (fun η : ℂ ↦ ‖η - ζ‖⁻¹) η‖ₑ ^ q ∂μ ≤
            ∫⁻ η in {η : ℂ | ε < dist η ζ}, ENNReal.ofReal (dist η ζ ^ (-q)) ∂μ := by
        rw [← lintegral_indicator (hset ▸ isClosed_closedBall.isOpen_compl.measurableSet)]
        refine lintegral_mono fun η ↦ ?_
        rw [← hset]
        by_cases hη : η ∈ (Metric.closedBall ζ ε)ᶜ
        · rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη,
            Real.eNorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg _)),
            ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (norm_nonneg _)) hq_pos.le,
            Real.inv_rpow (norm_nonneg _), ← Real.rpow_neg (norm_nonneg _), dist_eq_norm]
        · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem hη, eNorm_zero,
            ENNReal.zero_rpow_of_pos hq_pos]
      have htail :
          ∫⁻ η in {η : ℂ | ε < dist η ζ}, ENNReal.ofReal (dist η ζ ^ (-q)) ∂μ ≤
            ENNReal.ofReal (64 * D) *
              ENNReal.ofReal (2 ^ (1 : ℝ) / (1 - 2 ^ (1 - q)) * ε ^ (1 - q)) := by
        refine TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (A := ENNReal.ofReal (64 * D))
          (n := 1) (s := q) (R := ε) (fun r hr ↦ ?_) hq_gt1 hε
        rw [Real.rpow_one, ← ENNReal.ofReal_mul (by positivity)]
        exact curveArcLengthMeasure_ball_le hΓ ζ (hε.trans hr).le
      exact hle_tail.trans_lt (htail.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
    have hdom_int :
        IntegrableOn (fun η : ℂ ↦ ‖g η‖ * ‖η - ζ‖⁻¹) (Metric.closedBall ζ ε)ᶜ μ := by
      let k : ℂ → ℝ :=
        (Metric.closedBall ζ ε)ᶜ.indicator (fun η : ℂ ↦ ‖η - ζ‖⁻¹)
      have hk_sm : StronglyMeasurable k :=
        (((continuous_id.sub continuous_const).norm.measurable.inv).indicator
          isClosed_closedBall.isOpen_compl.measurableSet).stronglyMeasurable
      have hfin : HasFiniteIntegral (fun η : ℂ ↦ ‖g η‖ * k η) μ := by
        rw [HasFiniteIntegral]
        have heq :
            (∫⁻ η, ‖‖g η‖ * k η‖ₑ ∂μ) = ∫⁻ η, ‖g η‖ₑ * ‖k η‖ₑ ∂μ :=
          lintegral_congr fun η ↦ by rw [eNorm_mul, eNorm_norm]
        rw [heq]
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
          hg_sm.eNorm.aemeasurable hk_sm.eNorm.aemeasurable
        refine hhold.trans_lt (ENNReal.mul_lt_top ?_ ?_)
        · simpa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top
            hg_sm.aestronglyMeasurable, hp_toReal, one_div] using hg_memLp.eLpNorm_lt_top
        · simpa [k, eLpNorm_eq_lintegral_rpow_eNorm_toReal
            (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
            hker_memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le, one_div] using
            hker_memLp.eLpNorm_lt_top
      have hprod : Integrable (fun η : ℂ ↦ ‖g η‖ * k η) μ :=
        ⟨(hg_sm.norm.mul hk_sm).aestronglyMeasurable, hfin⟩
      refine (hprod.integrableOn (s := (Metric.closedBall ζ ε)ᶜ)).congr_fun (fun η hη ↦ ?_)
        isClosed_closedBall.isOpen_compl.measurableSet
      simp [k, Set.indicator_of_mem hη]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun η ↦ ‖g η‖ * ‖η - ζ‖⁻¹) ?_ hdom_int ?_ ?_
    · intro n
      have heq_fn :
          (fun η : ℂ ↦ fn n η / (η - ζ)) = fun η ↦ fn n η * (η - ζ)⁻¹ := by
        ext η; exact div_eq_mul_inv _ _
      rw [heq_fn]
      exact ((hfn_sm n).mul
        (continuous_id.sub continuous_const).measurable.inv.stronglyMeasurable).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun η ↦ ?_
      rw [norm_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hfn_le n η) (inv_nonneg.mpr (norm_nonneg _))
    · refine Filter.Eventually.of_forall fun η ↦ ?_
      exact (hfn_tendsto η).div_const (η - ζ)
  -- Step 4: `StronglyMeasurable Tf` and Fatou's lemma finish `MemLp` and the `eLpNorm` bound.
  have hTfn_sm : ∀ n : ℕ, StronglyMeasurable (Tfn n) := fun n ↦ by
    let S : Set (ℂ × ℂ) := {q : ℂ × ℂ | ε < dist q.2 q.1}
    have hS_meas : MeasurableSet S :=
      (isOpen_lt continuous_const (continuous_snd.dist continuous_fst)).measurableSet
    let K : ℂ × ℂ → ℂ := S.indicator (fun q ↦ fn n q.2 / (q.2 - q.1))
    have hK_sm : StronglyMeasurable K := by
      have heq_k : (fun q : ℂ × ℂ ↦ fn n q.2 / (q.2 - q.1)) =
          fun q : ℂ × ℂ ↦ fn n q.2 * (q.2 - q.1)⁻¹ := by
        ext q; exact div_eq_mul_inv _ _
      dsimp only [K]
      rw [heq_k]
      exact (((hfn_sm n).comp_measurable measurable_snd).mul
        (measurable_snd.sub measurable_fst).inv.stronglyMeasurable).indicator hS_meas
    have heq : Tfn n = fun ζ ↦ ∫ η, K (ζ, η) ∂μ := by
      ext ζ
      rw [show Tfn n ζ = ∫ η in (Metric.closedBall ζ ε)ᶜ, fn n η / (η - ζ) ∂μ from rfl,
        ← integral_indicator isClosed_closedBall.isOpen_compl.measurableSet]
      congr 1; ext η
      by_cases hη : η ∈ (Metric.closedBall ζ ε)ᶜ
      · have hm : (ζ, η) ∈ S := by simpa [S, Metric.mem_closedBall] using hη
        simp [K, hη, hm]
      · have hm : (ζ, η) ∉ S := by simpa [S, Metric.mem_closedBall] using hη
        simp [K, hη, hm]
    rw [heq]
    exact hK_sm.integral_prod_right'
  have hTf_sm : StronglyMeasurable Tf :=
    stronglyMeasurable_of_tendsto atTop hTfn_sm (tendsto_pi_nhds.mpr hTfn_tendsto)
  have heLp_le : eLpNorm Tf (ENNReal.ofReal p) μ ≤
      (Real.toNNReal B_real : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hTf_sm.aestronglyMeasurable,
      hp_toReal]
    have hfn_eLp_le : ∀ n : ℕ,
        eLpNorm (Tfn n) (ENNReal.ofReal p) μ ≤
          (Real.toNNReal B_real : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) μ := fun n ↦ by
      refine (hbd_compact (fn n) (hfn_int n) (hfn_bdd n) (hfn_supp n)).trans
        (mul_le_mul_right ?_ _)
      rw [eLpNorm_congr_ae hfg]
      exact eLpNorm_mono (hfn_sm n).aestronglyMeasurable (hfn_le n)
    have hliminf_le : ∫⁻ ζ, ‖Tf ζ‖ₑ ^ p ∂μ ≤
        ((Real.toNNReal B_real : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) μ) ^ p := by
      have hpt_lim :
          ∀ ζ : ℂ, ‖Tf ζ‖ₑ ^ p = liminf (fun n : ℕ ↦ ‖Tfn n ζ‖ₑ ^ p) atTop := fun ζ ↦ by
        have h1 :
            Tendsto (fun n : ℕ ↦ ‖Tfn n ζ‖ₑ ^ p) atTop (nhds (‖Tf ζ‖ₑ ^ p)) :=
          ((ENNReal.continuous_rpow_const.tendsto _).comp
            ((continuous_eNorm.tendsto _).comp (hTfn_tendsto ζ)))
        exact h1.liminf_eq.symm
      calc ∫⁻ ζ, ‖Tf ζ‖ₑ ^ p ∂μ
          = ∫⁻ ζ, liminf (fun n : ℕ ↦ ‖Tfn n ζ‖ₑ ^ p) atTop ∂μ :=
            lintegral_congr hpt_lim
        _ ≤ liminf (fun n : ℕ ↦ ∫⁻ ζ, ‖Tfn n ζ‖ₑ ^ p ∂μ) atTop :=
            lintegral_liminf_le fun n ↦ (hTfn_sm n).measurable.eNorm.pow_const p
        _ ≤ ((Real.toNNReal B_real : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) μ) ^ p := by
            refine liminf_le_of_frequently_le' (Filter.Eventually.of_forall fun n ↦ ?_).frequently
            have hn := hfn_eLp_le n
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top
              (hTfn_sm n).aestronglyMeasurable, hp_toReal] at hn
            have hpow := ENNReal.rpow_le_rpow hn hp_pos.le
            rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hpow
    calc (∫⁻ ζ, ‖Tf ζ‖ₑ ^ p ∂μ) ^ (1 / p)
        ≤ (((Real.toNNReal B_real : ℝ≥0∞) *
            eLpNorm f (ENNReal.ofReal p) μ) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hliminf_le (by positivity)
      _ = (Real.toNNReal B_real : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) μ := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp_ne0).mpr
    (heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)), heLp_le⟩

end Complex
