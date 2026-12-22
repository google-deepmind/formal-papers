module

public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Killed Brownian Transition Density and Survival Distribution

This module defines and develops the killed Brownian transition density relative to a continuous
moving boundary `F : ℝ → ℝ` starting from `x₀ < F 0` (see
`PaperLib.Probability.BrownianMotion.MovingBoundary.HeatPDE` and `Uniqueness` for
regularity, the 1D heat PDE, boundary vanishing, uniqueness identification, and boundary flux):

1. **Definition and pointwise bounds**:
   `ProbabilityTheory.movingBoundaryKilledDensity x₀ F W P t x` via the Fortet compensation
   integral against `movingBoundaryPassageLaw x₀ F W P`, with
   `movingBoundaryKilledDensity_le_brownianHeatKernel` and exterior vanishing
   `movingBoundaryKilledDensity_eq_zero_of_gt` for `x > F t`.
2. **Positivity, integrability, and killed survival law**:
   `L¹` integrability `integrable_movingBoundaryKilledDensity`, strong Markov survival
   disintegration `setIntegral_movingBoundaryPassageTime_ge`, nonnegativity
   `movingBoundaryKilledDensity_nonneg`, exact killed spatial distribution
   `map_eval_restrict_movingBoundaryPassageTime_gt`, and exact survival probabilities
   `probReal_movingBoundary_survive_mem` and `probReal_movingBoundary_survive`.

## Main declarations

* `ProbabilityTheory.movingBoundaryKilledDensity`,
  `ProbabilityTheory.movingBoundaryKilledDensity_def`,
  `ProbabilityTheory.movingBoundaryKilledDensity_le_brownianHeatKernel`.
* `ProbabilityTheory.movingBoundaryKilledDensity_eq_zero_of_gt`,
  `ProbabilityTheory.integrable_movingBoundaryKilledDensity`,
  `ProbabilityTheory.setIntegral_movingBoundaryPassageTime_ge`,
  `ProbabilityTheory.movingBoundaryKilledDensity_nonneg`,
  `ProbabilityTheory.map_eval_restrict_movingBoundaryPassageTime_gt`,
  `ProbabilityTheory.probReal_movingBoundary_survive_mem`,
  `ProbabilityTheory.probReal_movingBoundary_survive`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Killed Transition Density Definition and Pointwise Bound -/

section KilledDensityDef

variable {Ω : Type*}

/-- **Killed Brownian transition density** relative to a moving boundary `F` and initial point `x₀`,
defined via the Fortet compensation integral against `movingBoundaryPassageLaw x₀ F W P`. -/
def movingBoundaryKilledDensity [MeasurableSpace Ω] (x₀ : ℝ) (F : ℝ → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t x : ℝ) : ℝ :=
  brownianHeatKernel t (x - x₀) -
    ∫ s in Set.Ioo (0 : ℝ) t, brownianHeatKernel (t - s) (x - F s)
      ∂(movingBoundaryPassageLaw x₀ F W P)

/-- Definitional expansion of `movingBoundaryKilledDensity`. -/
theorem movingBoundaryKilledDensity_def [MeasurableSpace Ω] (x₀ : ℝ) (F : ℝ → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t x : ℝ) :
    movingBoundaryKilledDensity x₀ F W P t x =
      brownianHeatKernel t (x - x₀) -
        ∫ s in Set.Ioo (0 : ℝ) t, brownianHeatKernel (t - s) (x - F s)
          ∂(movingBoundaryPassageLaw x₀ F W P) := rfl

/-- Pointwise upper bound `movingBoundaryKilledDensity x₀ F W P t x ≤ brownianHeatKernel t (x - x₀)`
for all `t, x : ℝ`. -/
theorem movingBoundaryKilledDensity_le_brownianHeatKernel [MeasurableSpace Ω]
    (x₀ : ℝ) (F : ℝ → ℝ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t x : ℝ) :
    movingBoundaryKilledDensity x₀ F W P t x ≤ brownianHeatKernel t (x - x₀) := by
  rw [movingBoundaryKilledDensity_def]
  exact sub_le_self _ (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ brownianHeatKernel_nonneg _ _)

end KilledDensityDef

/-! ### 2. Positivity, Integrability, and Killed Survival Distribution -/

section KilledSurvival

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Above the boundary (`F t < x`), `movingBoundaryKilledDensity` vanishes identically by the
exterior Fortet identity. -/
theorem movingBoundaryKilledDensity_eq_zero_of_gt
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : F (t : ℝ) < x) :
    movingBoundaryKilledDensity x₀ F W P (t : ℝ) x = 0 := by
  rw [movingBoundaryKilledDensity_def,
    hW.brownianHeatKernel_eq_integral_movingBoundaryPassageLaw hcont h0 hF hx₀ ht hx, sub_self]

private lemma integrable_fortetCompensation
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (t : ℝ≥0) :
    Integrable
      (fun x : ℝ ↦ ∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
        brownianHeatKernel ((t : ℝ) - s) (x - F s) ∂(movingBoundaryPassageLaw x₀ F W P))
      volume ∧
    ∫ x : ℝ, (∫ s in Set.Ioo (0 : ℝ) (t : ℝ),
        brownianHeatKernel ((t : ℝ) - s) (x - F s) ∂(movingBoundaryPassageLaw x₀ F W P)) =
      (movingBoundaryPassageLaw x₀ F W P).real (Set.Ioo (0 : ℝ) (t : ℝ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σ := movingBoundaryPassageLaw x₀ F W P
  let σ₀ := σ.restrict (Set.Ioo (0 : ℝ) (t : ℝ))
  let K : ℝ × ℝ → ℝ := fun p ↦ brownianHeatKernel ((t : ℝ) - p.1) (p.2 - F p.1)
  have hK_meas : Measurable K :=
    measurable_uncurry_brownianHeatKernel.comp
      ((measurable_const.sub measurable_fst).prodMk
        (measurable_snd.sub (hF.measurable.comp measurable_fst)))
  have hK_nonneg : ∀ p, 0 ≤ K p := fun _ ↦ brownianHeatKernel_nonneg _ _
  have hlint_K : ∀ s ∈ Set.Ioo (0 : ℝ) (t : ℝ),
      ∫⁻ x : ℝ, ENNReal.ofReal (K (s, x)) = 1 := fun s hs ↦ by
    have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
    have hint : Integrable (fun x : ℝ ↦ K (s, x)) := by
      simpa [K, sub_eq_add_neg] using
        (integrable_brownianHeatKernel hpos).comp_sub_right (F s)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ hK_nonneg (s, x))]
    have heq : ∫ x : ℝ, K (s, x) = 1 := by
      simpa [K] using (integral_sub_right_eq_self (brownianHeatKernel ((t : ℝ) - s)) (F s)).trans
        (integral_brownianHeatKernel hpos)
    rw [heq, ENNReal.ofReal_one]
  have htonelli : ∫⁻ x : ℝ, (∫⁻ s, ENNReal.ofReal (K (s, x)) ∂σ₀) = σ₀ Set.univ := by
    rw [lintegral_lintegral_swap (by fun_prop)]
    calc ∫⁻ s, (∫⁻ x : ℝ, ENNReal.ofReal (K (s, x))) ∂σ₀
        = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂σ₀ :=
          lintegral_congr_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hlint_K s hs)
      _ = σ₀ Set.univ := by simp
  have hae_ne_top : ∀ᵐ x : ℝ, ∫⁻ s, ENNReal.ofReal (K (s, x)) ∂σ₀ < ⊤ :=
    ae_lt_top (hK_meas.ennreal_ofReal.lintegral_prod_left')
      (by rw [htonelli]; exact measure_ne_top σ₀ _)
  have hg_meas : Measurable (fun x : ℝ ↦ ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), K (s, x) ∂σ) :=
    (hK_meas.stronglyMeasurable.integral_prod_left).measurable
  have hg_lint : ∫⁻ x : ℝ, ENNReal.ofReal (∫ s in Set.Ioo (0 : ℝ) (t : ℝ), K (s, x) ∂σ) =
      σ₀ Set.univ := by
    rw [← htonelli]
    refine lintegral_congr_ae (hae_ne_top.mono fun x hx ↦ ?_)
    have hint_x : Integrable (fun s ↦ K (s, x)) σ₀ :=
      ⟨(hK_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ hK_nonneg _)).mpr hx⟩
    have hint_eq : ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), K (s, x) ∂σ = ∫ s, K (s, x) ∂σ₀ := rfl
    dsimp only
    rw [hint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_x
      (Eventually.of_forall fun _ ↦ hK_nonneg _)]
  have hg_int : Integrable (fun x : ℝ ↦ ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), K (s, x) ∂σ) :=
    ⟨hg_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ hK_nonneg _)).mpr
        (by rw [hg_lint]; exact measure_lt_top σ₀ Set.univ)⟩
  refine ⟨hg_int, ?_⟩
  have hreal : ENNReal.ofReal (∫ x : ℝ, ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), K (s, x) ∂σ) =
      σ₀ Set.univ := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ hK_nonneg _)]
    exact hg_lint
  have htoReal := congrArg ENNReal.toReal hreal
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ hK_nonneg _)]
    at htoReal
  rw [htoReal, Measure.real_def, Measure.restrict_apply_univ]

/-- `Integrable` and exact integral of `movingBoundaryKilledDensity` over `ℝ`. -/
theorem integrable_movingBoundaryKilledDensity
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    {t : ℝ≥0} (ht : 0 < t) :
    Integrable (movingBoundaryKilledDensity x₀ F W P (t : ℝ)) volume ∧
      ∫ x : ℝ, movingBoundaryKilledDensity x₀ F W P (t : ℝ) x =
        1 - (movingBoundaryPassageLaw x₀ F W P).real (Set.Ioo (0 : ℝ) (t : ℝ)) := by
  have h1 : Integrable (fun x : ℝ ↦ brownianHeatKernel (t : ℝ) (x - x₀)) :=
    (integrable_brownianHeatKernel (NNReal.coe_pos.mpr ht)).comp_sub_right x₀
  have h1_int : ∫ x : ℝ, brownianHeatKernel (t : ℝ) (x - x₀) = 1 :=
    (integral_sub_right_eq_self (brownianHeatKernel (t : ℝ)) x₀).trans
      (integral_brownianHeatKernel (NNReal.coe_pos.mpr ht))
  obtain ⟨h2, h2_int⟩ := integrable_fortetCompensation (x₀ := x₀) (W := W) hW hF t
  refine ⟨h1.sub h2, ?_⟩
  simp_rw [movingBoundaryKilledDensity_def]
  rw [integral_sub h1 h2, h1_int, h2_int]

/-- **Strong Markov survival disintegration**: for any bounded continuous test function `ψ`
vanishing at `F t`, the integral of `ψ (x₀ + W t)` on `{t ≤ τ_F}` equals the spatial integral of
`ψ` against `movingBoundaryKilledDensity x₀ F W P t`. -/
theorem setIntegral_movingBoundaryPassageTime_ge
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (ht : 0 < t) {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_bdd : ∃ C, ∀ x, |ψ x| ≤ C) (hψ_Ft : ψ (F (t : ℝ)) = 0) :
    ∫ ω in {ω | (t : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω},
        ψ (x₀ + W t ω) ∂P =
      ∫ x : ℝ, ψ x * movingBoundaryKilledDensity x₀ F W P (t : ℝ) x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C, hC⟩ := hψ_bdd
  let τ := movingBoundaryPassageTime x₀ F W
  let σ := movingBoundaryPassageLaw x₀ F W P
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hτ_meas : Measurable τ := measurable_movingBoundaryPassageTime hW_meas hcont hF
  have hS_meas : MeasurableSet {ω | τ ω < (t : WithTop ℝ≥0)} :=
    measurableSet_lt hτ_meas measurable_const
  have hSc_eq : {ω | τ ω < (t : WithTop ℝ≥0)}ᶜ = {ω | (t : WithTop ℝ≥0) ≤ τ ω} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hψW_int : Integrable (fun ω ↦ ψ (x₀ + W t ω)) P :=
    Integrable.of_bound (hψ_cont.measurable.comp ((hW_meas t).const_add x₀)).aestronglyMeasurable
      C (Eventually.of_forall fun ω ↦ hC _)
  have hsplit : ∫ ω in {ω | τ ω < (t : WithTop ℝ≥0)}, ψ (x₀ + W t ω) ∂P +
      ∫ ω in {ω | (t : WithTop ℝ≥0) ≤ τ ω}, ψ (x₀ + W t ω) ∂P =
      ∫ ω, ψ (x₀ + W t ω) ∂P := by
    rw [← hSc_eq]; exact integral_add_compl hS_meas hψW_int
  have htot : ∫ ω, ψ (x₀ + W t ω) ∂P =
      ∫ x : ℝ, ψ x * brownianHeatKernel (t : ℝ) (x - x₀) := by
    have hlaw : HasLaw (fun ω ↦ x₀ + W t ω) (gaussianReal x₀ t) P := by
      simpa [add_comm] using gaussianReal_add_const (hW.hasLaw_eval t) x₀
    rw [← integral_map ((hW_meas t).const_add x₀).aemeasurable hψ_cont.aestronglyMeasurable,
      hlaw.map_eq, integral_gaussianReal_eq_integral_smul ht.ne']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm, gaussianPDFReal_def,
      brownianHeatKernel_eq_of_pos (NNReal.coe_pos.mpr ht) (x - x₀)]
  have hdis :=
    hW.setIntegral_movingBoundaryPassageTime_lt hcont h0 hF hx₀ ht hψ_cont ⟨C, hC⟩ hψ_Ft
  let K : ℝ × ℝ → ℝ := fun p ↦ brownianHeatKernel ((t : ℝ) - p.1) (p.2 - F p.1)
  have hK_meas : Measurable K :=
    measurable_uncurry_brownianHeatKernel.comp
      ((measurable_const.sub measurable_fst).prodMk
        (measurable_snd.sub (hF.measurable.comp measurable_fst)))
  have hprod_meas : Measurable (fun p : ℝ × ℝ ↦ ψ p.2 * K p) :=
    (hψ_cont.measurable.comp measurable_snd).mul hK_meas
  have hprod_aesm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ψ p.2 * K p)
      ((σ.restrict (Set.Ioo (0 : ℝ) (t : ℝ))).prod volume) :=
    hprod_meas.aestronglyMeasurable
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ψ p.2 * K p)
      ((σ.restrict (Set.Ioo (0 : ℝ) (t : ℝ))).prod volume) := by
    refine (integrable_prod_iff hprod_aesm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hint : Integrable (fun x : ℝ ↦ K (s, x)) := by
        simpa [K, sub_eq_add_neg] using
          (integrable_brownianHeatKernel (sub_pos.mpr hs.2)).comp_sub_right (F s)
      exact (hint.const_mul C).mono'
        ((hψ_cont.aestronglyMeasurable).mul hint.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
          exact mul_le_mul_of_nonneg_right (hC x) (brownianHeatKernel_nonneg _ _))
    · refine (integrable_const C).mono'
        ((hprod_meas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hs.2
      have hint : Integrable (fun x : ℝ ↦ K (s, x)) := by
        simpa [K, sub_eq_add_neg] using
          (integrable_brownianHeatKernel hpos).comp_sub_right (F s)
      have heq1 : ∫ x : ℝ, K (s, x) = 1 :=
        (integral_sub_right_eq_self (brownianHeatKernel ((t : ℝ) - s)) (F s)).trans
          (integral_brownianHeatKernel hpos)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ x : ℝ, ‖ψ x * K (s, x)‖
          ≤ ∫ x : ℝ, C * K (s, x) := by
            refine integral_mono ?_ (hint.const_mul C) fun x ↦ ?_
            · exact ((hint.const_mul C).mono'
                ((hψ_cont.aestronglyMeasurable).mul hint.aestronglyMeasurable)
                (Eventually.of_forall fun y ↦ by
                  dsimp only [Pi.mul_apply]
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
                  exact mul_le_mul_of_nonneg_right (hC y)
                    (brownianHeatKernel_nonneg _ _))).norm
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
              exact mul_le_mul_of_nonneg_right (hC x) (brownianHeatKernel_nonneg _ _)
        _ = C := by rw [integral_const_mul, heq1, mul_one]
  have hfub : ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), (∫ x : ℝ, ψ x * K (s, x)) ∂σ =
      ∫ x : ℝ, ψ x * (∫ s in Set.Ioo (0 : ℝ) (t : ℝ), K (s, x) ∂σ) := by
    rw [integral_integral_swap hprod_int]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ integral_const_mul (ψ x) _)
  have h1 : Integrable (fun x : ℝ ↦ ψ x * brownianHeatKernel (t : ℝ) (x - x₀)) :=
    ((integrable_brownianHeatKernel (NNReal.coe_pos.mpr ht)).comp_sub_right x₀).const_mul C |>.mono'
      (hψ_cont.aestronglyMeasurable.mul
        ((contDiff_brownianHeatKernel (k := 0) (t : ℝ)).continuous.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
        exact mul_le_mul_of_nonneg_right (hC x) (brownianHeatKernel_nonneg _ _))
  have h2 : Integrable (fun x : ℝ ↦ ψ x * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), K (s, x) ∂σ) := by
    simpa only [integral_const_mul] using hprod_int.integral_prod_right
  have hsub : ∫ ω in {ω | (t : WithTop ℝ≥0) ≤ τ ω}, ψ (x₀ + W t ω) ∂P =
      (∫ x : ℝ, ψ x * brownianHeatKernel (t : ℝ) (x - x₀)) -
        (∫ x : ℝ, ψ x * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), K (s, x) ∂σ) := by
    have h1' : ∫ ω in {ω | τ ω < (t : WithTop ℝ≥0)}, ψ (x₀ + W t ω) ∂P =
        ∫ x : ℝ, ψ x * ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), K (s, x) ∂σ := hdis.trans hfub
    linarith [hsplit, htot, h1']
  change ∫ ω in {ω | (t : WithTop ℝ≥0) ≤ τ ω}, ψ (x₀ + W t ω) ∂P = _
  rw [hsub, ← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [K, movingBoundaryKilledDensity, σ]
  ring

private lemma bound_brownianHeatKernel_near_boundary {F : ℝ → ℝ} (hF : Continuous F)
    {t : ℝ} (ht : 0 < t) {x₀' : ℝ} (hx₀' : x₀' ≠ F t) :
    ∃ δ > 0, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Ioo (x₀' - δ) (x₀' + δ),
      ∀ s ∈ Set.Ioo (0 : ℝ) t, brownianHeatKernel (t - s) (y - F s) ≤ M := by
  let δ : ℝ := |x₀' - F t| / 3
  have hδ : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hx₀')) (by norm_num)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hF.continuousAt δ hδ
  let η' : ℝ := min η (t / 2)
  have hη' : 0 < η' := lt_min hη_pos (half_pos ht)
  let M : ℝ := max (max ((Real.sqrt (2 * Real.pi * δ ^ 2))⁻¹) (2 / δ))
    ((Real.sqrt (2 * Real.pi * η'))⁻¹)
  refine ⟨δ, hδ, M, le_trans (by positivity) (le_max_right _ _), fun y hy s hs ↦ ?_⟩
  by_cases hs_near : t - s < η'
  · have hs_dist : dist s t < η := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]
      exact lt_of_lt_of_le hs_near (min_le_left _ _)
    have hFs : |F s - F t| < δ := by simpa [Real.dist_eq] using hη hs_dist
    have h1 : 3 * δ = |x₀' - F t| := by dsimp [δ]; ring
    have hyx : |y - x₀'| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have htri : |x₀' - F t| ≤ |y - x₀'| + |y - F s| + |F s - F t| := by
      calc |x₀' - F t|
          = |(x₀' - y) + (y - F s) + (F s - F t)| := by ring_nf
        _ ≤ |(x₀' - y) + (y - F s)| + |F s - F t| := abs_add_le _ _
        _ ≤ |x₀' - y| + |y - F s| + |F s - F t| := add_le_add (abs_add_le _ _) le_rfl
        _ = |y - x₀'| + |y - F s| + |F s - F t| := by rw [abs_sub_comm]
    have hyF : δ ≤ |y - F s| := by linarith
    exact (brownianHeatKernel_bound_of_ge (sub_pos.mpr hs.2) hδ hyF).trans (le_max_left _ _)
  · have hge : η' ≤ t - s := not_lt.mp hs_near
    refine (brownianHeatKernel_le_of_pos (sub_pos.mpr hs.2) _).trans
      (le_trans ?_ (le_max_right _ _))
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))

private lemma continuousAt_movingBoundaryKilledDensity_space
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    {t : ℝ≥0} (ht : 0 < t) {x : ℝ} (hx : x < F (t : ℝ)) :
    ContinuousAt (movingBoundaryKilledDensity x₀ F W P (t : ℝ)) x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨δ, hδ, M, _, hM⟩ :=
    bound_brownianHeatKernel_near_boundary hF (NNReal.coe_pos.mpr ht) hx.ne
  have hcont1 : ContinuousAt (fun y : ℝ ↦ brownianHeatKernel (t : ℝ) (y - x₀)) x :=
    ((contDiff_brownianHeatKernel (k := 0) (t : ℝ)).continuous.comp
      (continuous_id.sub continuous_const)).continuousAt
  have hcont2 : ContinuousAt (fun y : ℝ ↦
      ∫ s in Set.Ioo (0 : ℝ) (t : ℝ), brownianHeatKernel ((t : ℝ) - s) (y - F s)
        ∂(movingBoundaryPassageLaw x₀ F W P)) x := by
    refine continuousAt_of_dominated
      (F := fun y s ↦ brownianHeatKernel ((t : ℝ) - s) (y - F s))
      (bound := fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
    · refine Eventually.of_forall fun y ↦ ?_
      refine AEStronglyMeasurable.mono_measure ?_ Measure.restrict_le_self
      exact (measurable_uncurry_brownianHeatKernel.comp
        ((measurable_const.sub measurable_id).prodMk
          (measurable_const.sub hF.measurable))).aestronglyMeasurable
    · refine eventually_nhds_iff.mpr ⟨Set.Ioo (x - δ) (x + δ), fun y hy ↦ ?_, isOpen_Ioo,
        ⟨by linarith, by linarith⟩⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
      exact hM y hy s hs
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      exact ((contDiff_brownianHeatKernel (k := 0) ((t : ℝ) - s)).continuous.comp
        (continuous_id.sub continuous_const)).continuousAt
  exact hcont1.sub hcont2

/-- **Nonnegativity of the killed transition density**: for all `t : ℝ≥0` (`0 < t`) and `x : ℝ`,
`0 ≤ movingBoundaryKilledDensity x₀ F W P t x`. -/
theorem movingBoundaryKilledDensity_nonneg (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    0 ≤ movingBoundaryKilledDensity x₀ F W P (t : ℝ) x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rcases lt_trichotomy x (F (t : ℝ)) with hx_lt | rfl | hx_gt
  · by_contra hneg
    push Not at hneg
    have hcont_at := continuousAt_movingBoundaryKilledDensity_space (x₀ := x₀) hW hF ht hx_lt
    let d : ℝ := -movingBoundaryKilledDensity x₀ F W P (t : ℝ) x / 2
    have hd : 0 < d := by dsimp [d]; linarith
    obtain ⟨ε₀, hε₀, hε₀_ball⟩ := Metric.continuousAt_iff.mp hcont_at d hd
    let ε : ℝ := min (ε₀ / 2) ((F (t : ℝ) - x) / 2)
    have hε : 0 < ε := lt_min (half_pos hε₀) (half_pos (sub_pos.mpr hx_lt))
    let ψ : ℝ → ℝ := fun y ↦ max (1 - |y - x| / ε) 0
    have hψ_cont : Continuous ψ :=
      (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const ε)).max
        continuous_const
    have hψ_nn : ∀ y, 0 ≤ ψ y := fun y ↦ le_max_right _ _
    have hψ_le : ∀ y, ψ y ≤ 1 := fun y ↦
      max_le (by linarith [div_nonneg (abs_nonneg (y - x)) hε.le]) zero_le_one
    have hψ_supp : ∀ y, ψ y ≠ 0 → |y - x| < ε := fun y hy ↦ by
      by_contra hge
      exact hy (max_eq_right (by rw [sub_nonpos, one_le_div hε]; exact not_lt.mp hge))
    have hψ_Ft : ψ (F (t : ℝ)) = 0 := by
      by_contra hnz
      have hlt := hψ_supp (F (t : ℝ)) hnz
      have hε_le : ε ≤ (F (t : ℝ) - x) / 2 := min_le_right _ _
      rw [abs_of_pos (sub_pos.mpr hx_lt)] at hlt
      linarith
    have hint_eq := setIntegral_movingBoundaryPassageTime_ge hW hcont h0 hF hx₀ ht hψ_cont
      ⟨1, fun y ↦ by rw [abs_of_nonneg (hψ_nn y)]; exact hψ_le y⟩ hψ_Ft
    have hlhs_nn : 0 ≤ ∫ ω in {ω | (t : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω},
        ψ (x₀ + W t ω) ∂P :=
      setIntegral_nonneg
        (measurableSet_le measurable_const
          (measurable_movingBoundaryPassageTime
            (fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl) hcont hF))
        fun ω _ ↦ hψ_nn _
    have hp_int := (integrable_movingBoundaryKilledDensity hW (x₀ := x₀) hF ht).1
    have hψp_int : Integrable (fun y : ℝ ↦ ψ y * movingBoundaryKilledDensity x₀ F W P (t : ℝ) y) :=
      hp_int.norm.mono'
        (hψ_cont.aestronglyMeasurable.mul hp_int.aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn y)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ_le y))
    have hle_ind : ∀ y : ℝ, ψ y * movingBoundaryKilledDensity x₀ F W P (t : ℝ) y ≤
        (Set.Icc (x - ε / 2) (x + ε / 2)).indicator (fun _ ↦ -(1 / 2 * d)) y := fun y ↦ by
      by_cases hy2 : y ∈ Set.Icc (x - ε / 2) (x + ε / 2)
      · rw [indicator_of_mem hy2]
        have hdist : dist y x < ε₀ := by
          rw [Real.dist_eq, abs_lt]
          have hε_ε₀ : ε ≤ ε₀ / 2 := min_le_left _ _
          exact ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
        have hdiff := (abs_lt.mp (by simpa [Real.dist_eq] using hε₀_ball hdist)).2
        have hpk : movingBoundaryKilledDensity x₀ F W P (t : ℝ) y ≤ -d := by
          dsimp [d] at hdiff ⊢; linarith
        have hhalf : 1 / 2 ≤ ψ y := by
          have habs : |y - x| ≤ ε / 2 := abs_le.mpr ⟨by linarith [hy2.1], by linarith [hy2.2]⟩
          have hdiv : |y - x| / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
          exact le_max_of_le_left (by linarith)
        nlinarith [hψ_nn y]
      · rw [indicator_of_notMem hy2]
        by_cases hy1 : y ∈ Set.Ioo (x - ε) (x + ε)
        · have hdist : dist y x < ε₀ := by
            rw [Real.dist_eq, abs_lt]
            have hε_ε₀ : ε ≤ ε₀ / 2 := min_le_left _ _
            exact ⟨by linarith [hy1.1], by linarith [hy1.2]⟩
          have hdiff := (abs_lt.mp (by simpa [Real.dist_eq] using hε₀_ball hdist)).2
          have hpk : movingBoundaryKilledDensity x₀ F W P (t : ℝ) y ≤ 0 := by
            dsimp [d] at hdiff; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (hψ_nn y) hpk
        · have hψ0 : ψ y = 0 := by
            by_contra hnz
            have hlt := hψ_supp y hnz
            exact hy1 ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
          rw [hψ0, zero_mul]
    have hind_int : Integrable
        ((Set.Icc (x - ε / 2) (x + ε / 2)).indicator (fun _ ↦ -(1 / 2 * d))) :=
      (integrableOn_const (C := -(1 / 2 * d)) (by simp)).integrable_indicator measurableSet_Icc
    have hrhs_neg : ∫ y : ℝ, ψ y * movingBoundaryKilledDensity x₀ F W P (t : ℝ) y < 0 := by
      refine lt_of_le_of_lt (integral_mono hψp_int hind_int hle_ind) ?_
      rw [integral_indicator measurableSet_Icc, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
        show x + ε / 2 - (x - ε / 2) = ε by ring]
      nlinarith
    linarith [hint_eq, hlhs_nn, hrhs_neg]
  · let σ := movingBoundaryPassageLaw x₀ F W P
    let f : ℕ → ℝ → ℝ≥0∞ := fun n s ↦
      ENNReal.ofReal (brownianHeatKernel ((t : ℝ) - s) (F (t : ℝ) + 1 / ((n : ℝ) + 1) - F s))
    let f₀ : ℝ → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal (brownianHeatKernel ((t : ℝ) - s) (F (t : ℝ) - F s))
    have hfatou := lintegral_liminf_le (u := atTop)
      (μ := σ.restrict (Set.Ioo (0 : ℝ) (t : ℝ))) (f := f) fun n ↦
        ENNReal.continuous_ofReal.measurable.comp
          (measurable_uncurry_brownianHeatKernel.comp
            ((measurable_const.sub measurable_id).prodMk
              (measurable_const.sub hF.measurable)))
    have hlim : ∀ s ∈ Set.Ioo (0 : ℝ) (t : ℝ), f₀ s ≤ liminf (fun n ↦ f n s) atTop :=
      fun s _ ↦ by
        have hcont_s : Continuous (fun y : ℝ ↦
            ENNReal.ofReal (brownianHeatKernel ((t : ℝ) - s) (y - F s))) :=
          ENNReal.continuous_ofReal.comp
            ((contDiff_brownianHeatKernel (k := 0) ((t : ℝ) - s)).continuous.comp
              (continuous_id.sub continuous_const))
        have htend_x : Tendsto (fun n : ℕ ↦ F (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop
            (𝓝 (F (t : ℝ))) := by
          simpa using (tendsto_const_nhds (x := F (t : ℝ))).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact ((hcont_s.tendsto (F (t : ℝ))).comp htend_x).liminf_eq.ge
    have h_step : ∀ n : ℕ, ∫⁻ s in Set.Ioo (0 : ℝ) (t : ℝ), f n s ∂σ =
        ENNReal.ofReal (brownianHeatKernel (t : ℝ) (F (t : ℝ) + 1 / ((n : ℝ) + 1) - x₀)) := by
      intro n
      have hx_gt : F (t : ℝ) < F (t : ℝ) + 1 / ((n : ℝ) + 1) :=
        lt_add_of_pos_right _ (by positivity)
      have hint := hW.brownianHeatKernel_eq_integral_movingBoundaryPassageLaw
        hcont h0 hF hx₀ ht hx_gt
      obtain ⟨_, _, M, _, hM⟩ := bound_brownianHeatKernel_near_boundary hF
        (NNReal.coe_pos.mpr ht) hx_gt.ne'
      have hint_on : IntegrableOn (fun s ↦
          brownianHeatKernel ((t : ℝ) - s) (F (t : ℝ) + 1 / ((n : ℝ) + 1) - F s))
          (Set.Ioo (0 : ℝ) (t : ℝ)) σ := by
        refine (integrableOn_const (C := M) (by simp)).mono' ?_ ?_
        · refine AEStronglyMeasurable.mono_measure ?_ Measure.restrict_le_self
          exact (measurable_uncurry_brownianHeatKernel.comp
            ((measurable_const.sub measurable_id).prodMk
              (measurable_const.sub hF.measurable))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (brownianHeatKernel_nonneg _ _)]
          exact hM _ ⟨by linarith, by linarith⟩ s hs
      rw [hint, ofReal_integral_eq_lintegral_ofReal hint_on
        (Eventually.of_forall fun _ ↦ brownianHeatKernel_nonneg _ _)]
    have h_comp : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        (brownianHeatKernel (t : ℝ) (F (t : ℝ) + 1 / ((n : ℝ) + 1) - x₀))) atTop
        (𝓝 (ENNReal.ofReal (brownianHeatKernel (t : ℝ) (F (t : ℝ) - x₀)))) := by
      have hcont_0 : Continuous (fun y : ℝ ↦
          ENNReal.ofReal (brownianHeatKernel (t : ℝ) (y - x₀))) :=
        ENNReal.continuous_ofReal.comp
          ((contDiff_brownianHeatKernel (k := 0) (t : ℝ)).continuous.comp
            (continuous_id.sub continuous_const))
      have htend_x : Tendsto (fun n : ℕ ↦ F (t : ℝ) + 1 / ((n : ℝ) + 1)) atTop
          (𝓝 (F (t : ℝ))) := by
        simpa using (tendsto_const_nhds (x := F (t : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact (hcont_0.tendsto (F (t : ℝ))).comp htend_x
    have hle_lint : ∫⁻ s in Set.Ioo (0 : ℝ) (t : ℝ), f₀ s ∂σ ≤
        ENNReal.ofReal (brownianHeatKernel (t : ℝ) (F (t : ℝ) - x₀)) := by
      calc ∫⁻ s in Set.Ioo (0 : ℝ) (t : ℝ), f₀ s ∂σ
          ≤ ∫⁻ s in Set.Ioo (0 : ℝ) (t : ℝ), liminf (fun n ↦ f n s) atTop ∂σ :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hlim s hs)
        _ ≤ liminf (fun n ↦ ∫⁻ s in Set.Ioo (0 : ℝ) (t : ℝ), f n s ∂σ) atTop := hfatou
        _ = liminf (fun n : ℕ ↦ ENNReal.ofReal
              (brownianHeatKernel (t : ℝ) (F (t : ℝ) + 1 / ((n : ℝ) + 1) - x₀))) atTop := by
            simp_rw [h_step]
        _ = ENNReal.ofReal (brownianHeatKernel (t : ℝ) (F (t : ℝ) - x₀)) := h_comp.liminf_eq
    by_cases hint0 : IntegrableOn
        (fun s ↦ brownianHeatKernel ((t : ℝ) - s) (F (t : ℝ) - F s))
        (Set.Ioo (0 : ℝ) (t : ℝ)) σ
    · rw [movingBoundaryKilledDensity_def, sub_nonneg,
        ← ENNReal.ofReal_le_ofReal_iff (brownianHeatKernel_nonneg _ _),
        ofReal_integral_eq_lintegral_ofReal hint0
          (Eventually.of_forall fun _ ↦ brownianHeatKernel_nonneg _ _)]
      exact hle_lint
    · rw [movingBoundaryKilledDensity_def, integral_undef hint0, sub_zero]
      exact brownianHeatKernel_nonneg _ _
  · rw [movingBoundaryKilledDensity_eq_zero_of_gt hW hcont h0 hF hx₀ ht hx_gt]

/-- **Killed spatial distribution**: the law of `x₀ + W t` restricted to the strict survival event
`{t < τ_F}` has Lebesgue density `movingBoundaryKilledDensity x₀ F W P t`. -/
theorem map_eval_restrict_movingBoundaryPassageTime_gt
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (ht : 0 < t) :
    (P.restrict {ω | (t : WithTop ℝ≥0) < movingBoundaryPassageTime x₀ F W ω}).map
        (fun ω ↦ x₀ + W t ω) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (movingBoundaryKilledDensity x₀ F W P (t : ℝ) x)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := movingBoundaryPassageTime x₀ F W
  let p : ℝ → ℝ := movingBoundaryKilledDensity x₀ F W P (t : ℝ)
  let μ₁ : Measure ℝ := (P.restrict {ω | (t : WithTop ℝ≥0) < τ ω}).map (fun ω ↦ x₀ + W t ω)
  let μ₂ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hX_meas : Measurable (fun ω ↦ x₀ + W t ω) := (hW_meas t).const_add x₀
  have hτ_meas : Measurable τ := measurable_movingBoundaryPassageTime hW_meas hcont hF
  have hp_int : Integrable p := (integrable_movingBoundaryKilledDensity hW (x₀ := x₀) hF ht).1
  have hp_nn : ∀ x, 0 ≤ p x := movingBoundaryKilledDensity_nonneg hW hcont h0 hF hx₀ ht
  have hμ₁_fin : IsFiniteMeasure μ₁ := by
    change IsFiniteMeasure ((P.restrict _).map _)
    infer_instance
  have hμ₂_fin : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp_nn)).mp hp_int.hasFiniteIntegral
  have hμ₁_compl : μ₁ (Set.Iio (F (t : ℝ)))ᶜ = 0 := by
    rw [Measure.map_apply hX_meas measurableSet_Iio.compl,
      Measure.restrict_apply (hX_meas measurableSet_Iio.compl)]
    have hempty : (fun ω ↦ x₀ + W t ω) ⁻¹' (Set.Iio (F (t : ℝ)))ᶜ ∩
        {ω | (t : WithTop ℝ≥0) < τ ω} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_Iio, not_lt,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hge
      exact Function.hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ t)
        (Set.mem_Ici.mpr (sub_nonneg.mpr hge))
    rw [hempty, measure_empty]
  have hμ₂_compl : μ₂ (Set.Iio (F (t : ℝ)))ᶜ = 0 := by
    rw [withDensity_apply _ measurableSet_Iio.compl]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ F (t : ℝ) :=
      ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, volume_singleton])
    have hzero : (fun x : ℝ ↦ ENNReal.ofReal (p x)) =ᵐ[volume.restrict (Set.Iio (F (t : ℝ)))ᶜ]
        0 := by
      filter_upwards [ae_restrict_mem measurableSet_Iio.compl, ae_restrict_of_ae hne]
        with x hx_compl hx_ne
      have hgt : F (t : ℝ) < x := lt_of_le_of_ne (not_lt.mp hx_compl) hx_ne.symm
      change ENNReal.ofReal (p x) = 0
      rw [show p x = 0 from movingBoundaryKilledDensity_eq_zero_of_gt hW hcont h0 hF hx₀ ht hgt,
        ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hzero]
    simp
  have hIoo_lt : ∀ a b : ℝ, a < b → b < F (t : ℝ) → μ₁ (Set.Ioo a b) = μ₂ (Set.Ioo a b) := by
    intro a b hab hb
    let ψ : ℕ → ℝ → ℝ := fun n y ↦ min (max (((n : ℝ) + 1) * min (y - a) (b - y)) 0) 1
    have hψ_cont : ∀ n, Continuous (ψ n) := fun n ↦
      ((continuous_const.mul ((continuous_id.sub continuous_const).min
        (continuous_const.sub continuous_id))).max continuous_const).min continuous_const
    have hψ_nn : ∀ n y, 0 ≤ ψ n y := fun n y ↦ le_min (le_max_right _ _) zero_le_one
    have hψ_le : ∀ n y, ψ n y ≤ 1 := fun n y ↦ min_le_right _ _
    have hψ_out : ∀ n y, y ∉ Set.Ioo a b → ψ n y = 0 := fun n y hy ↦ by
      have hmin : min (y - a) (b - y) ≤ 0 := by
        rcases le_or_gt y a with h | h
        · exact min_le_of_left_le (by linarith)
        · exact min_le_of_right_le (by
            have : b ≤ y := by by_contra hlt; exact hy ⟨h, not_le.mp hlt⟩
            linarith)
      have hmul : ((n : ℝ) + 1) * min (y - a) (b - y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin
      simp [ψ, max_eq_right hmul]
    have hψ_Ft : ∀ n, ψ n (F (t : ℝ)) = 0 := fun n ↦ hψ_out n _ fun h ↦ not_lt.mpr hb.le h.2
    have hψ_lim : ∀ y, Tendsto (fun n ↦ ψ n y) atTop
        (𝓝 ((Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) y)) := fun y ↦ by
      by_cases hy : y ∈ Set.Ioo a b
      · rw [indicator_of_mem hy]
        have hm : 0 < min (y - a) (b - y) := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
        have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * min (y - a) (b - y)) atTop atTop :=
          Tendsto.atTop_mul_const hm
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine tendsto_const_nhds.congr'
          ((htend.eventually (eventually_ge_atTop 1)).mono fun n hn ↦ ?_)
        dsimp only [ψ]; rw [max_eq_left (zero_le_one.trans hn), min_eq_right hn]
      · rw [indicator_of_notMem hy]
        exact tendsto_const_nhds.congr fun n ↦ (hψ_out n y hy).symm
    have heq_n : ∀ n : ℕ, ∫ y : ℝ, ψ n y ∂μ₁ = ∫ y : ℝ, ψ n y * p y := fun n ↦ by
      have hstep := setIntegral_movingBoundaryPassageTime_ge hW hcont h0 hF hx₀ ht (hψ_cont n)
        ⟨1, fun y ↦ by rw [abs_of_nonneg (hψ_nn n y)]; exact hψ_le n y⟩ (hψ_Ft n)
      have hlhs : ∫ y : ℝ, ψ n y ∂μ₁ =
          ∫ ω in {ω | (t : WithTop ℝ≥0) ≤ τ ω}, ψ n (x₀ + W t ω) ∂P := by
        rw [integral_map hX_meas.aemeasurable (hψ_cont n).aestronglyMeasurable,
          ← integral_indicator (measurableSet_lt measurable_const hτ_meas),
          ← integral_indicator (measurableSet_le measurable_const hτ_meas)]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        rcases lt_trichotomy (t : WithTop ℝ≥0) (τ ω) with hlt | heq | hgt
        · rw [indicator_of_mem hlt, indicator_of_mem hlt.le]
        · have hfin : τ ω < ⊤ := by rw [← heq]; exact WithTop.coe_lt_top t
          have hspec := (movingBoundaryPassageTime_spec_of_lt_top (hcont ω) hF (h0 ω) hx₀.le
            hfin).1
          have huntop : (τ ω).untopD 0 = t := by rw [← heq]; rfl
          rw [huntop] at hspec
          rw [indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < τ ω} from not_lt.mpr heq.ge),
            indicator_of_mem heq.le, hspec, hψ_Ft n]
        · rw [indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < τ ω} from not_lt.mpr hgt.le),
            indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) ≤ τ ω} from not_le.mpr hgt)]
      rw [hlhs, hstep]
    have hlim₁ : Tendsto (fun n ↦ ∫ y : ℝ, ψ n y ∂μ₁) atTop
        (𝓝 (∫ y : ℝ, (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) y ∂μ₁)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hψ_cont n).aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn n y)]; exact hψ_le n y)
        (Eventually.of_forall hψ_lim)
    have hlim₂ : Tendsto (fun n ↦ ∫ y : ℝ, ψ n y * p y) atTop
        (𝓝 (∫ y : ℝ, (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) y * p y)) :=
      tendsto_integral_of_dominated_convergence (fun y ↦ |p y|)
        (fun n ↦ ((hψ_cont n).aestronglyMeasurable).mul hp_int.aestronglyMeasurable) hp_int.abs
        (fun n ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ_nn n y)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hψ_le n y))
        (Eventually.of_forall fun y ↦ (hψ_lim y).mul_const (p y))
    simp_rw [heq_n] at hlim₁
    have hreal_eq := tendsto_nhds_unique hlim₁ hlim₂
    rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one] at hreal_eq
    have hrhs_eq : ∫ y : ℝ, (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) y * p y =
        μ₂.real (Set.Ioo a b) := by
      have hfun : (fun y : ℝ ↦ (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) y * p y) =
          (Set.Ioo a b).indicator p := by
        ext y; by_cases hy : y ∈ Set.Ioo a b <;> simp [hy]
      rw [hfun, integral_indicator measurableSet_Ioo, Measure.real_def,
        withDensity_apply _ measurableSet_Ioo,
        ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
          (Eventually.of_forall fun _ ↦ hp_nn _),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ hp_nn _)]
    rw [hrhs_eq] at hreal_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp hreal_eq
  have hIoo_le : ∀ a : ℝ, a < F (t : ℝ) →
      μ₁ (Set.Ioo a (F (t : ℝ))) = μ₂ (Set.Ioo a (F (t : ℝ))) := fun a ha ↦ by
    let b : ℕ → ℝ := fun n ↦ F (t : ℝ) - (F (t : ℝ) - a) / ((n : ℝ) + 2)
    have hb_gt : ∀ n, a < b n := fun n ↦ by
      have : (F (t : ℝ) - a) / ((n : ℝ) + 2) < F (t : ℝ) - a :=
        div_lt_self (sub_pos.mpr ha) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp only [b]; linarith
    have hb_lt : ∀ n, b n < F (t : ℝ) := fun n ↦ by
      have : 0 < (F (t : ℝ) - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ha) (by positivity)
      dsimp only [b]; linarith
    have hb_sub : Monotone (fun n : ℕ ↦ Set.Ioo a (b n)) := fun m n hmn ↦
      Set.Ioo_subset_Ioo_right (by
        have hdiv : (F (t : ℝ) - a) / ((n : ℝ) + 2) ≤ (F (t : ℝ) - a) / ((m : ℝ) + 2) :=
          div_le_div_of_nonneg_left (sub_pos.mpr ha).le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 2)
        dsimp only [b]; linarith)
    have hunion : Set.Ioo a (F (t : ℝ)) = ⋃ n : ℕ, Set.Ioo a (b n) := by
      ext y; simp only [Set.mem_Ioo, Set.mem_iUnion]
      constructor
      · rintro ⟨hay, hyF⟩
        obtain ⟨n, hn⟩ := exists_nat_gt ((F (t : ℝ) - a) / (F (t : ℝ) - y))
        refine ⟨n, hay, ?_⟩
        have hdiv : (F (t : ℝ) - a) / ((n : ℝ) + 2) < F (t : ℝ) - y := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : F (t : ℝ) - a < (n : ℝ) * (F (t : ℝ) - y) :=
            (div_lt_iff₀ (sub_pos.mpr hyF)).mp hn
          nlinarith [sub_pos.mpr hyF]
        dsimp only [b]; linarith
      · rintro ⟨n, hay, hyb⟩; exact ⟨hay, hyb.trans (hb_lt n)⟩
    rw [hunion, hb_sub.directed_le.measure_iUnion, hb_sub.directed_le.measure_iUnion]
    exact iSup_congr fun n ↦ hIoo_lt a (b n) (hb_gt n) (hb_lt n)
  have hIoo : ∀ a b : ℝ, μ₁ (Set.Ioo a b) = μ₂ (Set.Ioo a b) := fun a b ↦ by
    have hinter : ∀ μ : Measure ℝ, μ (Set.Iio (F (t : ℝ)))ᶜ = 0 →
        μ (Set.Ioo a b) = μ (Set.Ioo a (min b (F (t : ℝ)))) := fun μ hcompl ↦ by
      have heq : Set.Ioo a b ∩ Set.Iio (F (t : ℝ)) = Set.Ioo a (min b (F (t : ℝ))) := by
        ext y; simp [and_assoc]
      rw [← heq]
      have hsplit_m := measure_inter_add_sdiff (μ := μ) (Set.Ioo a b)
        (measurableSet_Iio (a := F (t : ℝ)))
      have hsub_null : μ (Set.Ioo a b \ Set.Iio (F (t : ℝ))) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hcompl
      rw [hsub_null, add_zero] at hsplit_m
      exact hsplit_m.symm
    rw [hinter μ₁ hμ₁_compl, hinter μ₂ hμ₂_compl]
    by_cases ha : a < min b (F (t : ℝ))
    · rcases le_or_gt b (F (t : ℝ)) with hle | hgt
      · rw [min_eq_left hle] at ha ⊢
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hIoo_le a ha
        · exact hIoo_lt a b ha hlt
      · rw [min_eq_right hgt.le] at ha ⊢
        exact hIoo_le a ha
    · rw [Set.Ioo_eq_empty ha, measure_empty, measure_empty]
  have hIco : ∀ a b : ℝ, a < b → μ₁ (Set.Ico a b) = μ₂ (Set.Ico a b) := fun a b _ ↦ by
    have hinter : Set.Ico a b = ⋂ n : ℕ, Set.Ioo (a - 1 / ((n : ℝ) + 1)) b := by
      ext y; simp only [Set.mem_Ico, Set.mem_iInter, Set.mem_Ioo]
      constructor
      · rintro ⟨hay, hyb⟩ n; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨by linarith, hyb⟩
      · intro h
        refine ⟨le_of_forall_pos_lt_add fun ε hε ↦ ?_, (h 0).2⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        linarith [(h n).1]
    have hanti : Antitone (fun n : ℕ ↦ Set.Ioo (a - 1 / ((n : ℝ) + 1)) b) := fun m n hmn ↦
      Set.Ioo_subset_Ioo_left (by
        have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
        linarith)
    rw [hinter,
      hanti.directed_ge.measure_iInter (fun _ ↦ measurableSet_Ioo.nullMeasurableSet)
        ⟨0, measure_ne_top μ₁ _⟩,
      hanti.directed_ge.measure_iInter (fun _ ↦ measurableSet_Ioo.nullMeasurableSet)
        ⟨0, measure_ne_top μ₂ _⟩]
    exact iInf_congr fun n ↦ hIoo _ _
  have huniv : μ₁ Set.univ = μ₂ Set.univ := by
    have hunion :
        Set.Iio (F (t : ℝ)) = ⋃ n : ℕ, Set.Ioo (F (t : ℝ) - ((n : ℝ) + 1)) (F (t : ℝ)) := by
      ext y; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Ioo]
      constructor
      · intro hy; obtain ⟨n, hn⟩ := exists_nat_gt (F (t : ℝ) - y); exact ⟨n, by linarith, hy⟩
      · rintro ⟨_, _, hy⟩; exact hy
    have hmono : Monotone (fun n : ℕ ↦ Set.Ioo (F (t : ℝ) - ((n : ℝ) + 1)) (F (t : ℝ))) :=
      fun m n hmn ↦ Set.Ioo_subset_Ioo_left (by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith)
    have hIio_eq : μ₁ (Set.Iio (F (t : ℝ))) = μ₂ (Set.Iio (F (t : ℝ))) := by
      rw [hunion, hmono.directed_le.measure_iUnion, hmono.directed_le.measure_iUnion]
      exact iSup_congr fun n ↦ hIoo _ _
    rw [← measure_add_measure_compl measurableSet_Iio (μ := μ₁),
      ← measure_add_measure_compl measurableSet_Iio (μ := μ₂),
      hIio_eq, hμ₁_compl, hμ₂_compl]
  exact Measure.ext_of_Ico_finite μ₁ μ₂ huniv hIco

/-- **Killed survival law on measurable sets**: for any measurable set `B ⊆ Set.Iio (F t)`, the
probability of surviving until `t` while landing in `B` equals the integral of
`movingBoundaryKilledDensity` over `B`. -/
theorem probReal_movingBoundary_survive_mem
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (ht : 0 < t) {B : Set ℝ} (hB_meas : MeasurableSet B) (hB : B ⊆ Set.Iio (F (t : ℝ))) :
    P.real {ω | (t : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω ∧ x₀ + W t ω ∈ B} =
      ∫ x in B, movingBoundaryKilledDensity x₀ F W P (t : ℝ) x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := movingBoundaryPassageTime x₀ F W
  let p : ℝ → ℝ := movingBoundaryKilledDensity x₀ F W P (t : ℝ)
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hX_meas : Measurable (fun ω ↦ x₀ + W t ω) := (hW_meas t).const_add x₀
  have hset_eq : {ω | (t : WithTop ℝ≥0) ≤ τ ω ∧ x₀ + W t ω ∈ B} =
      (fun ω ↦ x₀ + W t ω) ⁻¹' B ∩ {ω | (t : WithTop ℝ≥0) < τ ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hle, hmem⟩
      refine ⟨hmem, lt_of_le_of_ne hle ?_⟩
      intro heq
      have hfin : τ ω < ⊤ := by rw [← heq]; exact WithTop.coe_lt_top t
      have hspec := (movingBoundaryPassageTime_spec_of_lt_top (hcont ω) hF (h0 ω) hx₀.le hfin).1
      have huntop : (τ ω).untopD 0 = t := by rw [← heq]; rfl
      rw [huntop] at hspec
      have hlt := hB hmem; rw [hspec] at hlt; exact lt_irrefl _ hlt
    · rintro ⟨hmem, hlt⟩; exact ⟨hlt.le, hmem⟩
  have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real B)
    (map_eval_restrict_movingBoundaryPassageTime_gt hW hcont h0 hF hx₀ ht)
  rw [Measure.real_def, Measure.map_apply hX_meas hB_meas,
    Measure.restrict_apply (hX_meas hB_meas), ← hset_eq, ← Measure.real_def] at hmap
  rw [hmap]
  have hp_int := (integrable_movingBoundaryKilledDensity hW (x₀ := x₀) hF ht).1
  have hp_nn : ∀ x, 0 ≤ p x := movingBoundaryKilledDensity_nonneg hW hcont h0 hF hx₀ ht
  rw [Measure.real_def, withDensity_apply _ hB_meas,
    ← ENNReal.toReal_ofReal (setIntegral_nonneg hB_meas fun x _ ↦ hp_nn x),
    ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn (Eventually.of_forall hp_nn)]

/-- **Total survival probability**: `P.real {t ≤ τ_F} = ∫ x in Set.Iio (F t), p_kill(t, x)`. -/
theorem probReal_movingBoundary_survive
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x₀ : ℝ} {F : ℝ → ℝ} (hF : Continuous F) (hx₀ : x₀ < F 0)
    {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | (t : WithTop ℝ≥0) ≤ movingBoundaryPassageTime x₀ F W ω} =
      ∫ x in Set.Iio (F (t : ℝ)), movingBoundaryKilledDensity x₀ F W P (t : ℝ) x := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := movingBoundaryPassageTime x₀ F W
  let σ := movingBoundaryPassageLaw x₀ F W P
  have hW_meas : ∀ s, Measurable (W s) := fun s ↦ (hW.adapted s).mono (ℱ.le s) le_rfl
  have hτ_meas : Measurable τ := measurable_movingBoundaryPassageTime hW_meas hcont hF
  have hlt_eq : {ω | τ ω < (t : WithTop ℝ≥0)} =
      {ω | τ ω < ⊤} ∩ (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) ⁻¹' Set.Ioo (0 : ℝ) (t : ℝ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · intro hlt
      have hfin : τ ω < ⊤ := lt_trans hlt (WithTop.coe_lt_top t)
      have hpos : 0 < τ ω := movingBoundaryPassageTime_pos_of_lt (hcont ω) hF (h0 ω) hx₀
      cases hval : τ ω with
      | top => exact False.elim ((hval ▸ hfin).false)
      | coe u =>
        simp only [WithTop.untopD_coe]
        exact ⟨WithTop.coe_lt_top u,
          NNReal.coe_pos.mpr (WithTop.coe_lt_coe.mp (by rw [← hval]; exact hpos)),
          NNReal.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp (by rw [← hval]; exact hlt))⟩
    · rintro ⟨hfin, _, hut⟩
      cases hval : τ ω with
      | top => exact False.elim ((hval ▸ hfin).false)
      | coe u =>
        rw [hval, WithTop.untopD_coe] at hut
        exact WithTop.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hut)
  have hφ_meas : Measurable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
  have hσ_eq : σ.real (Set.Ioo (0 : ℝ) (t : ℝ)) = P.real {ω | τ ω < (t : WithTop ℝ≥0)} := by
    dsimp only [σ]
    rw [Measure.real_def, Measure.real_def, movingBoundaryPassageLaw_def,
      Measure.map_apply hφ_meas measurableSet_Ioo,
      Measure.restrict_apply (hφ_meas measurableSet_Ioo), Set.inter_comm, ← hlt_eq]
  have hcompl : {ω | τ ω < (t : WithTop ℝ≥0)}ᶜ = {ω | (t : WithTop ℝ≥0) ≤ τ ω} := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  have hprob : P.real {ω | (t : WithTop ℝ≥0) ≤ τ ω} = 1 - P.real {ω | τ ω < (t : WithTop ℝ≥0)} := by
    rw [← hcompl, probReal_compl_eq_one_sub (measurableSet_lt hτ_meas measurable_const)]
  have hint_full := (integrable_movingBoundaryKilledDensity hW (x₀ := x₀) hF ht).2
  have hcongr : movingBoundaryKilledDensity x₀ F W P (t : ℝ) =ᵐ[volume]
      (Set.Iio (F (t : ℝ))).indicator (movingBoundaryKilledDensity x₀ F W P (t : ℝ)) := by
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ F (t : ℝ) :=
      ae_iff.mpr (by simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, volume_singleton])
    filter_upwards [hne] with x hx_ne
    by_cases hx : x < F (t : ℝ)
    · rw [Set.indicator_of_mem hx]
    · have hgt : F (t : ℝ) < x := lt_of_le_of_ne (not_lt.mp hx) hx_ne.symm
      rw [Set.indicator_of_notMem hx,
        movingBoundaryKilledDensity_eq_zero_of_gt hW hcont h0 hF hx₀ ht hgt]
  rw [hprob, ← hσ_eq, ← hint_full, integral_congr_ae hcongr, integral_indicator measurableSet_Iio]

end KilledSurvival

end ProbabilityTheory

namespace TauCeti.Probability.IsFilteredPreBrownianReal

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.movingBoundaryKilledDensity_eq_zero_of_gt`. -/
alias movingBoundaryKilledDensity_eq_zero_of_gt :=
  ProbabilityTheory.movingBoundaryKilledDensity_eq_zero_of_gt

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.integrable_movingBoundaryKilledDensity`. -/
alias integrable_movingBoundaryKilledDensity :=
  ProbabilityTheory.integrable_movingBoundaryKilledDensity

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.setIntegral_movingBoundaryPassageTime_ge`. -/
alias setIntegral_movingBoundaryPassageTime_ge :=
  ProbabilityTheory.setIntegral_movingBoundaryPassageTime_ge

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.movingBoundaryKilledDensity_nonneg`. -/
alias movingBoundaryKilledDensity_nonneg :=
  ProbabilityTheory.movingBoundaryKilledDensity_nonneg

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.map_eval_restrict_movingBoundaryPassageTime_gt`. -/
alias map_eval_restrict_movingBoundaryPassageTime_gt :=
  ProbabilityTheory.map_eval_restrict_movingBoundaryPassageTime_gt

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.probReal_movingBoundary_survive_mem`. -/
alias probReal_movingBoundary_survive_mem :=
  ProbabilityTheory.probReal_movingBoundary_survive_mem

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`ProbabilityTheory.probReal_movingBoundary_survive`. -/
alias probReal_movingBoundary_survive :=
  ProbabilityTheory.probReal_movingBoundary_survive

end TauCeti.Probability.IsFilteredPreBrownianReal

end
