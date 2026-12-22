module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.SkorokhodReflection

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration

/-!
# Spectrally One-Sided Lévy Processes: Laplace Exponents and First-Passage Theory

Fluctuation theory for spectrally one-sided real càdlàg Lévy processes: Laplace exponents
(`HasLaplaceExponent`, `HasNegLaplaceExponent`), zero-drift subordinator asymptotics, convexity,
continuity, and divergence of the Laplace exponent, measurability of `firstUpCrossing`, Wald's
exponential stopping identity for first upward passage times, exponential-horizon running-supremum
tail and moment formulas, and a linear-drift non-vacuity witness.

## Main declarations

- `ProbabilityTheory.HasLaplaceExponent`, `ProbabilityTheory.HasNegLaplaceExponent`,
  `ProbabilityTheory.hasNegLaplaceExponent_iff_hasLaplaceExponent_neg`,
  `ProbabilityTheory.hasLaplaceExponent_id_sub_of_hasZeroDriftSubordinatorLaw`,
  `ProbabilityTheory.hasNegLaplaceExponent_sub_id_of_hasZeroDriftSubordinatorLaw`,
  `ProbabilityTheory.tendsto_subordinator_laplaceExponent_div_atTop`.
- `ProbabilityTheory.HasLaplaceExponent.psi_zero`,
  `ProbabilityTheory.HasLaplaceExponent.convexOn_psi`,
  `ProbabilityTheory.HasLaplaceExponent.continuousOn_psi`,
  `ProbabilityTheory.HasLaplaceExponent.psi_lt_of_lt`,
  `ProbabilityTheory.HasLaplaceExponent.psi_gt_of_gt`,
  `ProbabilityTheory.HasLaplaceExponent.tendsto_psi_atTop`,
  `ProbabilityTheory.HasLaplaceExponent.existsUnique_psi_eq_of_tendsto`,
  `ProbabilityTheory.HasLaplaceExponent.existsUnique_psi_eq`.
- `ProbabilityTheory.IsLevyProcess.measurable_firstUpCrossing`,
  `ProbabilityTheory.HasLaplaceExponent.integral_exp_neg_firstUpCrossing_eq`,
  `ProbabilityTheory.HasLaplaceExponent.integral_exp_neg_prob_sSup_gt_eq`,
  `ProbabilityTheory.HasLaplaceExponent.integrable_sSup_Icc`,
  `ProbabilityTheory.HasLaplaceExponent.integral_exp_neg_sSup_eq`,
  `ProbabilityTheory.HasLaplaceExponent.lintegral_exp_neg_exp_mul_sSup_eq`.
- `ProbabilityTheory.hasLaplaceExponent_linearDrift_witness`,
  `ProbabilityTheory.not_hasLaplaceExponent_witness`,
  `ProbabilityTheory.not_hasNegLaplaceExponent_witness`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Laplace Exponents of Spectrally One-Sided Lévy Processes -/

section LaplaceExponent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L Y : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-- A spectrally negative Lévy process `L` has **Laplace exponent** `ψ` under `P` if for all
`t ≥ 0` and `w ≥ 0`, `exp (w * L t)` is integrable with expectation `exp (t * ψ w)`. -/
def HasLaplaceExponent (P : Measure Ω) (L : ℝ → Ω → ℝ) (ψ : ℝ → ℝ) : Prop :=
  IsSpectrallyNegativeLevyProcess P L ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃w : ℝ⦄, 0 ≤ w →
      Integrable (fun ω ↦ Real.exp (w * L t ω)) P ∧
        ∫ ω, Real.exp (w * L t ω) ∂P = Real.exp (t * ψ w)

@[simp, grind =] theorem hasLaplaceExponent_iff :
    HasLaplaceExponent P L ψ ↔
      IsSpectrallyNegativeLevyProcess P L ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃w : ℝ⦄, 0 ≤ w →
          Integrable (fun ω ↦ Real.exp (w * L t ω)) P ∧
            ∫ ω, Real.exp (w * L t ω) ∂P = Real.exp (t * ψ w) := Iff.rfl

theorem HasLaplaceExponent.isSpectrallyNegativeLevyProcess (h : HasLaplaceExponent P L ψ) :
    IsSpectrallyNegativeLevyProcess P L := h.1

theorem HasLaplaceExponent.isLevyProcess (h : HasLaplaceExponent P L ψ) :
    IsLevyProcess P L := h.1.1

theorem HasLaplaceExponent.isProbabilityMeasure (h : HasLaplaceExponent P L ψ) :
    IsProbabilityMeasure P := h.1.1.isProbabilityMeasure

theorem HasLaplaceExponent.integrable_exp (h : HasLaplaceExponent P L ψ) {t w : ℝ} (ht : 0 ≤ t)
    (hw : 0 ≤ w) : Integrable (fun ω ↦ Real.exp (w * L t ω)) P := (h.2 ht hw).1

theorem HasLaplaceExponent.integral_exp_eq (h : HasLaplaceExponent P L ψ) {t w : ℝ} (ht : 0 ≤ t)
    (hw : 0 ≤ w) : ∫ ω, Real.exp (w * L t ω) ∂P = Real.exp (t * ψ w) := (h.2 ht hw).2

/-- The positive part `max 0 (L t)` of a spectrally negative Lévy process with Laplace exponent is
integrable for every `t ≥ 0`. -/
theorem HasLaplaceExponent.integrable_posPart (h : HasLaplaceExponent P L ψ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ max 0 (L t ω)) P := by
  refine (h.integrable_exp ht zero_le_one).mono'
    ((measurable_const.sup (h.isLevyProcess.measurable_eval ht)).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_left _ _), one_mul]
  exact max_le (Real.exp_nonneg _) (by linarith [Real.add_one_le_exp (L t ω)])

/-- A spectrally positive Lévy process `Y` has **negative Laplace exponent** `ψ` under `P` if for
all `t ≥ 0` and `w ≥ 0`, `exp (-w * Y t)` is integrable with expectation `exp (t * ψ w)`. -/
def HasNegLaplaceExponent (P : Measure Ω) (Y : ℝ → Ω → ℝ) (ψ : ℝ → ℝ) : Prop :=
  IsSpectrallyPositiveLevyProcess P Y ∧
    ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃w : ℝ⦄, 0 ≤ w →
      Integrable (fun ω ↦ Real.exp (-w * Y t ω)) P ∧
        ∫ ω, Real.exp (-w * Y t ω) ∂P = Real.exp (t * ψ w)

@[simp, grind =] theorem hasNegLaplaceExponent_iff :
    HasNegLaplaceExponent P Y ψ ↔
      IsSpectrallyPositiveLevyProcess P Y ∧
        ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃w : ℝ⦄, 0 ≤ w →
          Integrable (fun ω ↦ Real.exp (-w * Y t ω)) P ∧
            ∫ ω, Real.exp (-w * Y t ω) ∂P = Real.exp (t * ψ w) := Iff.rfl

theorem HasNegLaplaceExponent.isSpectrallyPositiveLevyProcess (h : HasNegLaplaceExponent P Y ψ) :
    IsSpectrallyPositiveLevyProcess P Y := h.1

theorem HasNegLaplaceExponent.isLevyProcess (h : HasNegLaplaceExponent P Y ψ) :
    IsLevyProcess P Y := h.1.1

theorem HasNegLaplaceExponent.integrable_exp (h : HasNegLaplaceExponent P Y ψ) {t w : ℝ}
    (ht : 0 ≤ t) (hw : 0 ≤ w) : Integrable (fun ω ↦ Real.exp (-w * Y t ω)) P := (h.2 ht hw).1

theorem HasNegLaplaceExponent.integral_exp_eq (h : HasNegLaplaceExponent P Y ψ) {t w : ℝ}
    (ht : 0 ≤ t) (hw : 0 ≤ w) : ∫ ω, Real.exp (-w * Y t ω) ∂P = Real.exp (t * ψ w) := (h.2 ht hw).2

/-- Negation identifies `HasNegLaplaceExponent` for `Y` with `HasLaplaceExponent` for `-Y`. -/
theorem hasNegLaplaceExponent_iff_hasLaplaceExponent_neg :
    HasNegLaplaceExponent P Y ψ ↔ HasLaplaceExponent P (fun t ω ↦ -Y t ω) ψ := by
  simp only [hasNegLaplaceExponent_iff, hasLaplaceExponent_iff,
    isSpectrallyNegativeLevyProcess_neg_iff, mul_neg, neg_mul]

theorem HasNegLaplaceExponent.hasLaplaceExponent_neg (h : HasNegLaplaceExponent P Y ψ) :
    HasLaplaceExponent P (fun t ω ↦ -Y t ω) ψ :=
  hasNegLaplaceExponent_iff_hasLaplaceExponent_neg.mp h

/-- Reflecting a driftless subordinator `X` with Lévy measure `Q` across linear time yields a
spectrally negative Lévy process `t - X t` with Laplace exponent
`w ↦ w - ∫ x in Ioi 0, (1 - exp (-w * x)) ∂Q`. -/
theorem hasLaplaceExponent_id_sub_of_hasZeroDriftSubordinatorLaw {X : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P X Q) :
    HasLaplaceExponent P (fun t ω ↦ t - X t ω)
      (fun w ↦ w - ∫ x in Ioi 0, (1 - Real.exp (-w * x)) ∂Q) := by
  have hP := h.1.isLevyProcess.isProbabilityMeasure
  refine ⟨isSpectrallyNegativeLevyProcess_id_sub h.1.isSpectrallyPositiveLevyProcess,
    fun t ht w hw ↦ ?_⟩
  have heq : (fun ω ↦ Real.exp (w * (t - X t ω))) =
      fun ω ↦ Real.exp (w * t) * Real.exp (-w * X t ω) := by
    ext ω; rw [← Real.exp_add]; congr 1; ring
  have hint_neg : Integrable (fun ω ↦ Real.exp (-w * X t ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (h.1.isLevyProcess.measurable_eval ht))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
        nlinarith [h.1.nonneg ω ht])
  rw [heq]
  refine ⟨hint_neg.const_mul _, ?_⟩
  rw [integral_const_mul, h.2.2 ht hw, ← Real.exp_add]
  congr 1; ring

/-- Subtracting linear time from a driftless subordinator `X` with Lévy measure `Q` yields a
spectrally positive Lévy process `X t - t` with negative Laplace exponent
`w ↦ w - ∫ x in Ioi 0, (1 - exp (-w * x)) ∂Q`. -/
theorem hasNegLaplaceExponent_sub_id_of_hasZeroDriftSubordinatorLaw {X : ℝ → Ω → ℝ} {Q : Measure ℝ}
    (h : HasZeroDriftSubordinatorLaw P X Q) :
    HasNegLaplaceExponent P (fun t ω ↦ X t ω - t)
      (fun w ↦ w - ∫ x in Ioi 0, (1 - Real.exp (-w * x)) ∂Q) := by
  rw [hasNegLaplaceExponent_iff_hasLaplaceExponent_neg]
  simpa [neg_sub] using hasLaplaceExponent_id_sub_of_hasZeroDriftSubordinatorLaw h

private theorem integrable_min_one_of_subordinator {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) :
    Integrable (fun x : ℝ ↦ min x 1) (Q.restrict (Ioi 0)) := by
  refine ⟨(continuous_id.min continuous_const).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hfv : ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂Q < ∞ :=
    (isSubordinatorLevyMeasure_iff_finiteVariation.mp hQ).2.2
  exact (setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal (le_min hx.le zero_le_one), Real.norm_eq_abs, abs_of_pos hx])
    |>.trans_lt ((setLIntegral_le_lintegral _ _).trans_lt hfv)

/-- For any subordinator Lévy measure `Q`, the Laplace exponent of `t - X t` grows asymptotically
like `w` at `+∞`: `(w - ∫_{x > 0} (1 - exp (-w * x)) dQ) / w → 1`. -/
theorem tendsto_subordinator_laplaceExponent_div_atTop {Q : Measure ℝ}
    (hQ : IsSubordinatorLevyMeasure Q) :
    Tendsto (fun w : ℝ ↦ (w - ∫ x in Ioi 0, (1 - Real.exp (-w * x)) ∂Q) / w) atTop (𝓝 1) := by
  have hlim : Tendsto (fun w : ℝ ↦ ∫ x in Ioi 0, (1 - Real.exp (-w * x)) / w ∂Q)
      atTop (𝓝 (∫ _ in Ioi 0, (0 : ℝ) ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ min x 1)
      (.of_forall fun _ ↦ by fun_prop) (eventually_atTop.mpr ⟨1, fun w hw ↦ ?_⟩)
      (integrable_min_one_of_subordinator hQ) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [hx.le]))) (by linarith)), div_le_iff₀ (by linarith : 0 < w)]
      have h1 : 1 - Real.exp (-w * x) ≤ min (w * x) 1 :=
        le_min (by linarith [Real.add_one_le_exp (-w * x)]) (by linarith [Real.exp_pos (-w * x)])
      refine h1.trans ?_
      rcases le_total x 1 with hx1 | hx1
      · rw [min_eq_left hx1]; exact (min_le_left _ _).trans_eq (mul_comm w x)
      · rw [min_eq_right hx1, one_mul]; exact (min_le_right _ _).trans hw
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun w hw ↦ ?_⟩) tendsto_inv_atTop_zero
      rw [Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [hx.le]))) (by linarith)), ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-w * x)]) (by linarith)
  have hdiv : Tendsto (fun w : ℝ ↦ (∫ x in Ioi 0, (1 - Real.exp (-w * x)) ∂Q) / w) atTop (𝓝 0) := by
    simpa [integral_div] using hlim
  have hsub : Tendsto (fun w : ℝ ↦ 1 - (∫ x in Ioi 0, (1 - Real.exp (-w * x)) ∂Q) / w)
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub hdiv
  refine hsub.congr' (eventually_atTop.mpr ⟨1, fun w hw ↦ ?_⟩)
  dsimp only; rw [sub_div, div_self (by linarith)]

/-- The Laplace exponent of a spectrally negative Lévy process vanishes at `0`. -/
theorem HasLaplaceExponent.psi_zero (h : HasLaplaceExponent P L ψ) : ψ 0 = 0 := by
  have hP := h.isProbabilityMeasure
  have h1 := h.integral_exp_eq zero_le_one le_rfl
  simp only [zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    one_mul] at h1
  exact Real.exp_injective (h1.symm.trans Real.exp_zero.symm)

/-- The Laplace exponent of a spectrally negative Lévy process is convex on `[0, ∞)`. -/
theorem HasLaplaceExponent.convexOn_psi (h : HasLaplaceExponent P L ψ) : ConvexOn ℝ (Ici 0) ψ := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | hap
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hbp
  · simp [show a = 1 by linarith]
  have hu_int : Integrable (fun ω ↦ Real.exp (u * L 1 ω - ψ u)) P := by
    simpa [Real.exp_sub, div_eq_mul_inv] using (h.integrable_exp zero_le_one hu).mul_const _
  have hv_int : Integrable (fun ω ↦ Real.exp (v * L 1 ω - ψ v)) P := by
    simpa [Real.exp_sub, div_eq_mul_inv] using (h.integrable_exp zero_le_one hv).mul_const _
  have huv_nn : 0 ≤ a * u + b * v := add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  have huv_int :
      Integrable (fun ω ↦ Real.exp ((a * u + b * v) * L 1 ω - (a * ψ u + b * ψ v))) P := by
    simpa [Real.exp_sub, div_eq_mul_inv] using (h.integrable_exp zero_le_one huv_nn).mul_const _
  have hpt : ∀ ω, Real.exp ((a * u + b * v) * L 1 ω - (a * ψ u + b * ψ v)) ≤
      a * Real.exp (u * L 1 ω - ψ u) + b * Real.exp (v * L 1 ω - ψ v) := fun ω ↦ by
    have hy := Real.geom_mean_le_arith_mean2_weighted ha hb
      (Real.exp_nonneg (u * L 1 ω - ψ u)) (Real.exp_nonneg (v * L 1 ω - ψ v)) hab
    refine le_trans (le_of_eq ?_) hy
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hsum_int : Integrable (fun ω ↦ a * Real.exp (u * L 1 ω - ψ u) +
      b * Real.exp (v * L 1 ω - ψ v)) P := (hu_int.const_mul a).add (hv_int.const_mul b)
  have hint := integral_mono huv_int hsum_int hpt
  have h1 (w : ℝ) (hw : 0 ≤ w) : ∫ ω, Real.exp (w * L 1 ω - ψ w) ∂P = 1 := by
    simp_rw [Real.exp_sub, div_eq_mul_inv]
    rw [integral_mul_const, h.integral_exp_eq zero_le_one hw, one_mul,
      mul_inv_cancel₀ (Real.exp_pos _).ne']
  have hlhs : ∫ ω, Real.exp ((a * u + b * v) * L 1 ω - (a * ψ u + b * ψ v)) ∂P =
      Real.exp (ψ (a * u + b * v) - (a * ψ u + b * ψ v)) := by
    simp_rw [Real.exp_sub, div_eq_mul_inv]
    rw [integral_mul_const, h.integral_exp_eq zero_le_one huv_nn, one_mul, ← div_eq_mul_inv,
      ← Real.exp_sub]
  rw [hlhs, integral_add (hu_int.const_mul a) (hv_int.const_mul b), integral_const_mul,
    integral_const_mul, h1 u hu, h1 v hv, mul_one, mul_one, hab] at hint
  have hle : ψ (a * u + b * v) - (a * ψ u + b * ψ v) ≤ 0 := Real.exp_le_one_iff.mp hint
  simpa [smul_eq_mul] using sub_nonpos.mp hle

/-- The Laplace exponent of a spectrally negative Lévy process is continuous on `[0, ∞)`. -/
theorem HasLaplaceExponent.continuousOn_psi (h : HasLaplaceExponent P L ψ) :
    ContinuousOn ψ (Ici 0) := by
  have hP := h.isProbabilityMeasure
  intro w₀ hw₀
  have hcont_exp : ContinuousWithinAt (fun w : ℝ ↦ ∫ ω, Real.exp (w * L 1 ω) ∂P) (Ici 0) w₀ := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω ↦ 1 + Real.exp ((w₀ + 1) * L 1 ω))
      (eventually_nhdsWithin_of_forall fun w _ ↦
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (h.isLevyProcess.measurable_eval zero_le_one))).aestronglyMeasurable)
      (by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one w₀))] with w hw hwlt
        refine ae_of_all _ fun ω ↦ ?_
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        rcases le_total (L 1 ω) 0 with hx | hx
        · linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hw hx),
            Real.exp_pos ((w₀ + 1) * L 1 ω)]
        · have hle : Real.exp (w * L 1 ω) ≤ Real.exp ((w₀ + 1) * L 1 ω) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwlt.le hx)
          linarith)
      ((integrable_const 1).add (h.integrable_exp zero_le_one (by linarith [mem_Ici.mp hw₀])))
      (ae_of_all _ fun ω ↦ ((Real.continuous_exp.comp
        (continuous_id.mul continuous_const)).tendsto w₀).mono_left nhdsWithin_le_nhds)
  have hcont_t : Tendsto (fun w : ℝ ↦ ∫ ω, Real.exp (w * L 1 ω) ∂P) (𝓝[Ici 0] w₀)
      (𝓝 (Real.exp (ψ w₀))) := by
    simpa [h.integral_exp_eq zero_le_one hw₀, one_mul] using hcont_exp.tendsto
  have hlog := (Real.continuousAt_log (Real.exp_pos (ψ w₀)).ne').tendsto.comp hcont_t
  rw [Real.log_exp] at hlog
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp [h.integral_exp_eq zero_le_one hw]

/-- If `ψ θ = q > 0` with `θ > 0`, then `ψ w < q` for all `w ∈ [0, θ)`. -/
theorem HasLaplaceExponent.psi_lt_of_lt (h : HasLaplaceExponent P L ψ) {q θ w : ℝ} (hq : 0 < q)
    (hθ : 0 < θ) (hψθ : ψ θ = q) (hw0 : 0 ≤ w) (hwθ : w < θ) : ψ w < q := by
  have hconv := h.convexOn_psi.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl) hθ.le
    (show 0 ≤ 1 - w / θ by rw [sub_nonneg, div_le_one hθ]; exact hwθ.le)
    (div_nonneg hw0 hθ.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hθ.ne', h.psi_zero, hψθ] at hconv
  exact hconv.trans_lt (by nlinarith [(div_lt_one hθ).mpr hwθ])

/-- If `ψ θ = q > 0` with `θ > 0`, then `q < ψ w` for all `w > θ`. -/
theorem HasLaplaceExponent.psi_gt_of_gt (h : HasLaplaceExponent P L ψ) {q θ w : ℝ} (hq : 0 < q)
    (hθ : 0 < θ) (hψθ : ψ θ = q) (hθw : θ < w) : q < ψ w := by
  have hw0 : 0 < w := hθ.trans hθw
  have hconv := h.convexOn_psi.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl) hw0.le
    (show 0 ≤ 1 - θ / w by rw [sub_nonneg, div_le_one hw0]; exact hθw.le)
    (div_nonneg hθ.le hw0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hw0.ne', h.psi_zero, hψθ] at hconv
  have hlt : θ / w < 1 := (div_lt_one hw0).mpr hθw
  have hpos : 0 < θ / w := div_pos hθ hw0
  nlinarith

/-- If `L 1` takes positive values with positive probability, then `ψ w → +∞` as `w → +∞`. -/
theorem HasLaplaceExponent.tendsto_psi_atTop (h : HasLaplaceExponent P L ψ)
    (hpos : 0 < P {ω | 0 < L 1 ω}) : Tendsto ψ atTop atTop := by
  have hP := h.isProbabilityMeasure
  have hex : ∃ n : ℕ, 0 < P {ω | ((n : ℝ) + 1)⁻¹ ≤ L 1 ω} := by
    by_contra hall; push Not at hall
    have hsub : {ω | 0 < L 1 ω} ⊆ ⋃ n : ℕ, {ω | ((n : ℝ) + 1)⁻¹ ≤ L 1 ω} :=
      fun ω (hω : 0 < L 1 ω) ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hω
        exact mem_iUnion.mpr ⟨n, by simpa [one_div] using hn.le⟩
    exact hpos.ne'
      (measure_mono_null hsub (measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n)))
  obtain ⟨n, hn⟩ := hex
  set ε : ℝ := ((n : ℝ) + 1)⁻¹
  have hε : 0 < ε := by positivity
  set A : Set Ω := {ω | ε ≤ L 1 ω}
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const (h.isLevyProcess.measurable_eval zero_le_one)
  have hAp : 0 < P.real A := ENNReal.toReal_pos hn.ne' (measure_ne_top P A)
  have hlow : ∀ w : ℝ, 0 ≤ w → w * ε + Real.log (P.real A) ≤ ψ w := fun w hw ↦ by
    have hle : Real.exp (w * ε) * P.real A ≤ Real.exp (ψ w) := by
      have hind : Integrable (A.indicator (fun _ : Ω ↦ Real.exp (w * ε))) P :=
        (integrable_const _).indicator hAm
      calc Real.exp (w * ε) * P.real A
          = ∫ ω, A.indicator (fun _ ↦ Real.exp (w * ε)) ω ∂P := by
            rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, Real.exp (w * L 1 ω) ∂P := integral_mono hind (h.integrable_exp zero_le_one hw)
            fun ω ↦ by
              by_cases hω : ω ∈ A
              · rw [indicator_of_mem hω]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hw)
              · rw [indicator_of_notMem hω]; exact Real.exp_nonneg _
        _ = Real.exp (ψ w) := by simpa using h.integral_exp_eq zero_le_one hw
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hAp) hle
    rwa [Real.log_mul (Real.exp_pos _).ne' hAp.ne', Real.log_exp, Real.log_exp] at hlog
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨0, hlow⟩) ?_
  exact (tendsto_id.atTop_mul_const hε).atTop_add tendsto_const_nhds

/-- Whenever `ψ w → +∞`, for every `q > 0` there is a unique `θ > 0` with `ψ θ = q`. -/
theorem HasLaplaceExponent.existsUnique_psi_eq_of_tendsto (h : HasLaplaceExponent P L ψ)
    (hlim : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q) : ∃! θ : ℝ, 0 < θ ∧ ψ θ = q := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop q)
  let b : ℝ := max R 1
  have hb0 : 0 ≤ b := le_trans zero_le_one (le_max_right R 1)
  have hqb : q < ψ b := hR b (le_max_left R 1)
  have hmem : q ∈ Icc (ψ 0) (ψ b) := ⟨by rw [h.psi_zero]; exact hq.le, hqb.le⟩
  obtain ⟨θ, hθI, hψθ⟩ := intermediate_value_Icc hb0
    (h.continuousOn_psi.mono fun _ hx ↦ hx.1) hmem
  have hθp : 0 < θ := lt_of_le_of_ne hθI.1 fun h0 ↦ by
    rw [← h0, h.psi_zero] at hψθ; linarith
  refine ⟨θ, ⟨hθp, hψθ⟩, fun w ⟨hw0, hψw⟩ ↦ ?_⟩
  rcases lt_trichotomy w θ with hlt | rfl | hgt
  · exact absurd hψw (h.psi_lt_of_lt hq hθp hψθ hw0.le hlt).ne
  · rfl
  · exact absurd hψw (h.psi_gt_of_gt hq hθp hψθ hgt).ne'

/-- If `L 1` takes positive values with positive probability, then for every `q > 0` there exists
a unique `θ > 0` with `ψ θ = q`. -/
theorem HasLaplaceExponent.existsUnique_psi_eq (h : HasLaplaceExponent P L ψ)
    (hpos : 0 < P {ω | 0 < L 1 ω}) {q : ℝ} (hq : 0 < q) : ∃! θ : ℝ, 0 < θ ∧ ψ θ = q :=
  h.existsUnique_psi_eq_of_tendsto (h.tendsto_psi_atTop hpos) hq

end LaplaceExponent

/-! ### First Upward Passage Laplace Transform and Exponential-Horizon Supremum -/

section FirstPassage

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

private theorem continuousWithinAt_Ici_of_cadlag {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt f (Ici t) t := by
  let t₀ : ℝ≥0 := Real.toNNReal t
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ f s) (Ici t₀) t₀ := by
    rw [← Ioi_union_left, continuousWithinAt_union]
    exact ⟨hf.isRightContinuous t₀, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, t₀, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

private theorem tendsto_integral_of_L2_bound [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    {C : ℝ} (hf_int : ∀ n, Integrable (f n) P)
    (hf_sq : ∀ n, Integrable (fun ω ↦ (f n ω) ^ 2) P) (hf_nn : ∀ n ω, 0 ≤ f n ω)
    (hf_bd : ∀ n, ∫ ω, (f n ω) ^ 2 ∂P ≤ C) (hg_int : Integrable g P)
    (hg_sq : Integrable (fun ω ↦ (g ω) ^ 2) P) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hg_bd : ∫ ω, (g ω) ^ 2 ∂P ≤ C) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Tendsto (fun n ↦ ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
  have htail : ∀ {u : Ω → ℝ} {M : ℝ}, 0 < M → (∀ ω, 0 ≤ u ω) → Integrable u P →
      Integrable (fun ω ↦ (u ω) ^ 2) P → (∫ ω, (u ω) ^ 2 ∂P ≤ C) →
      |∫ ω, u ω ∂P - ∫ ω, min (u ω) M ∂P| ≤ C / M := fun {u M} hM hunn hu husq hubd ↦ by
    have hmin : Integrable (fun ω ↦ min (u ω) M) P :=
      Integrable.of_bound (hu.aestronglyMeasurable.inf aestronglyMeasurable_const) M
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (le_min (hunn ω) hM.le)]; exact min_le_right _ _)
    rw [← integral_sub hu hmin,
      abs_of_nonneg (integral_nonneg fun ω ↦ sub_nonneg.mpr (min_le_left _ _))]
    calc ∫ ω, (u ω - min (u ω) M) ∂P
        ≤ ∫ ω, (u ω) ^ 2 / M ∂P := integral_mono (hu.sub hmin) (husq.div_const M) fun ω ↦ by
          rcases le_total (u ω) M with hle | hge
          · rw [min_eq_left hle, sub_self]; positivity
          · rw [min_eq_right hge, le_div_iff₀ hM]; nlinarith [hunn ω]
      _ = (∫ ω, (u ω) ^ 2 ∂P) / M := integral_div M _
      _ ≤ C / M := div_le_div_of_nonneg_right hubd hM.le
  rw [Metric.tendsto_atTop]; intro ε hε
  let M : ℝ := max 1 (3 * (C + 1) / ε)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCM : C / M < ε / 3 := by
    have hM2 : 3 * (C + 1) / ε ≤ M := le_max_right _ _
    rw [div_lt_iff₀ hM]
    have h1 : 3 * (C + 1) ≤ M * ε := (div_le_iff₀ hε).mp hM2
    linarith
  have hdom : Tendsto (fun n ↦ ∫ ω, min (f n ω) M ∂P) atTop (𝓝 (∫ ω, min (g ω) M ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ ((hf_int n).aestronglyMeasurable.inf aestronglyMeasurable_const))
      (integrable_const M)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (le_min (hf_nn n ω) hM.le)]; exact min_le_right _ _)
      (hlim.mono fun ω hω ↦ hω.min tendsto_const_nhds)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdom (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := htail hM (hf_nn n) (hf_int n) (hf_sq n) (hf_bd n)
  have h2 := htail hM hg_nn hg_int hg_sq hg_bd
  have h3 := hN n hn
  rw [Real.dist_eq] at h3 ⊢
  set a := ∫ ω, f n ω ∂P - ∫ ω, min (f n ω) M ∂P
  set b := ∫ ω, min (f n ω) M ∂P - ∫ ω, min (g ω) M ∂P
  set c := ∫ ω, g ω ∂P - ∫ ω, min (g ω) M ∂P
  have heq : ∫ ω, f n ω ∂P - ∫ ω, g ω ∂P = (a + b) - c := by dsimp [a, b, c]; ring
  rw [heq]; linarith [abs_sub (a + b) c, abs_add_le a b]

/-- The first strict upcrossing time `ω ↦ firstUpCrossing (L · ω) a` is measurable for every real
càdlàg Lévy process `L` and level `a : ℝ`. -/
theorem IsLevyProcess.measurable_firstUpCrossing (h : IsLevyProcess P L) (a : ℝ) :
    Measurable (fun ω ↦ firstUpCrossing (L · ω) a) := by
  have hofReal (t : ℝ) (ht : 0 < t) :
      MeasurableSet {ω | firstUpCrossing (L · ω) a < ENNReal.ofReal t} := by
    let Q := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) < t}
    have hset : {ω | firstUpCrossing (L · ω) a < ENNReal.ofReal t} =
        ⋃ q : Q, {ω | a < L (q.val : ℝ) ω} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      rw [firstUpCrossing_lt_ofReal_iff (L · ω) a ht.le]
      refine ⟨fun ⟨s, hs, hLs⟩ ↦ ?_, fun ⟨q, hLq⟩ ↦ ⟨(q.val : ℝ), q.property, hLq⟩⟩
      obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
        (continuousWithinAt_Ici_of_cadlag (f := fun r ↦ L r ω) (h.isCadlag ω) hs.1)
        (L s ω - a) (sub_pos.mpr hLs)
      obtain ⟨q, hsq, hqlt⟩ := exists_rat_btwn (lt_min hs.2 (lt_add_of_pos_right s hδ))
      refine ⟨⟨q, hs.1.trans hsq.le, lt_of_lt_of_le hqlt (min_le_left _ _)⟩, ?_⟩
      have hd := hc hsq.le (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsq.le)]
        linarith [lt_of_lt_of_le hqlt (min_le_right _ _)])
      rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    rw [hset]
    exact MeasurableSet.iUnion fun q ↦ measurableSet_lt measurable_const
        (h.measurable_eval q.property.1)
  refine measurable_of_Iio fun c ↦ ?_
  change MeasurableSet {ω | firstUpCrossing (L · ω) a < c}
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rcases eq_or_ne c ⊤ with rfl | hctop
  · have htop : {ω | firstUpCrossing (L · ω) a < ⊤} =
        ⋃ n : ℕ, {ω | firstUpCrossing (L · ω) a < ENNReal.ofReal ((n : ℝ) + 1)} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hlt ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans ENNReal.ofReal_lt_top⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (firstUpCrossing (L · ω) a).toReal
      refine ⟨n, ?_⟩
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    rw [htop]; exact MeasurableSet.iUnion fun n ↦ hofReal _ (by positivity)
  · rw [← ENNReal.ofReal_toReal hctop]
    exact hofReal c.toReal (ENNReal.toReal_pos hc0 hctop)

private def dyadicStop (L : ℝ → Ω → ℝ) (T a : ℝ) (n : ℕ) (ω : Ω) : ℕ := by
  classical exact
    if h : ∃ k : ℕ, k ≤ 2 ^ n ∧ a < L ((k : ℝ) * (T / (2 : ℝ) ^ n)) ω then Nat.find h else 2 ^ n

omit [MeasurableSpace Ω] in
private lemma dyadicStop_le (L : ℝ → Ω → ℝ) (T a : ℝ) (n : ℕ) (ω : Ω) :
    dyadicStop L T a n ω ≤ 2 ^ n := by
  classical rw [dyadicStop]; split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

omit [MeasurableSpace Ω] in
private lemma lt_dyadicStop_iff {L : ℝ → Ω → ℝ} {T a : ℝ} {n m : ℕ} (hm : m < 2 ^ n) (ω : Ω) :
    m < dyadicStop L T a n ω ↔ ∀ k ≤ m, L ((k : ℝ) * (T / (2 : ℝ) ^ n)) ω ≤ a := by
  classical
  rw [dyadicStop]; split_ifs with h
  · constructor
    · intro hlt k hkm; by_contra hgt; push Not at hgt
      exact not_le_of_gt (lt_of_le_of_lt hkm hlt) (Nat.find_min' h ⟨hkm.trans hm.le, hgt⟩)
    · intro hle; by_contra hnot; push Not at hnot
      exact not_le_of_gt (Nat.find_spec h).2 (hle _ hnot)
  · push Not at h
    exact ⟨fun _ k hkm ↦ h k (hkm.trans hm.le), fun _ ↦ hm⟩

omit [MeasurableSpace Ω] in
private lemma gt_of_dyadicStop_lt {L : ℝ → Ω → ℝ} {T a : ℝ} {n : ℕ} {ω : Ω}
    (hlt : dyadicStop L T a n ω < 2 ^ n) :
    a < L ((dyadicStop L T a n ω : ℝ) * (T / (2 : ℝ) ^ n)) ω := by
  classical
  rw [dyadicStop] at hlt ⊢; split_ifs at hlt ⊢ with h
  · exact (Nat.find_spec h).2
  · exact absurd hlt (lt_irrefl _)

omit [MeasurableSpace Ω] in
private lemma dyadicStop_le_of_gt {L : ℝ → Ω → ℝ} {T a : ℝ} {n k : ℕ} {ω : Ω}
    (hk : k ≤ 2 ^ n) (hgt : a < L ((k : ℝ) * (T / (2 : ℝ) ^ n)) ω) :
    dyadicStop L T a n ω ≤ k := by
  classical
  rw [dyadicStop]; split_ifs with h
  · exact Nat.find_min' h ⟨hk, hgt⟩
  · exact absurd ⟨k, hk, hgt⟩ h

private theorem integral_exp_dyadicStop_eq_one (h : HasLaplaceExponent P L ψ) {T a w : ℝ}
    (hT : 0 < T) (hw : 0 ≤ w) (n : ℕ) :
    let dt : ℝ := T / (2 : ℝ) ^ n
    let σ := dyadicStop L T a n
    Integrable (fun ω ↦ Real.exp (w * L ((σ ω : ℝ) * dt) ω - ψ w * ((σ ω : ℝ) * dt))) P ∧
      ∫ ω, Real.exp (w * L ((σ ω : ℝ) * dt) ω - ψ w * ((σ ω : ℝ) * dt)) ∂P = 1 := by
  have hP := h.isProbabilityMeasure
  let N : ℕ := 2 ^ n
  let dt : ℝ := T / (2 : ℝ) ^ n
  have hdt : 0 < dt := div_pos hT (by positivity)
  let σ := dyadicStop L T a n
  let S (k : ℕ) (ω : Ω) : ℝ := L ((k : ℝ) * dt) ω
  let E (m : ℕ) (ω : Ω) : ℝ :=
    Real.exp (w * S (min m (σ ω)) ω - ψ w * (((min m (σ ω) : ℕ) : ℝ) * dt))
  suffices hind : ∀ m ≤ N, Integrable (E m) P ∧ ∫ ω, E m ω ∂P = 1 by
    have hN := hind N le_rfl
    have heq : E N = fun ω ↦ Real.exp (w * L ((σ ω : ℝ) * dt) ω - ψ w * ((σ ω : ℝ) * dt)) := by
      ext ω; dsimp only [E, S]; rw [min_eq_right (dyadicStop_le L T a n ω)]
    rwa [heq] at hN
  intro m; induction m with
  | zero =>
    intro _
    have h0 : E 0 = fun _ ↦ (1 : ℝ) := by
      ext ω; simp [E, S, h.isLevyProcess.zero_apply ω]
    rw [h0]; exact ⟨integrable_const 1, by simp⟩
  | succ m ih =>
    intro hmN
    obtain ⟨hEm_int, hEm_eq⟩ := ih (Nat.le_of_succ_le hmN)
    have hm_lt : m < N := Nat.lt_of_succ_le hmN
    let τ : Fin (m + 2) → ℝ≥0 := fun j ↦ ⟨(j.val : ℝ) * dt, by positivity⟩
    have hτ : Monotone τ := fun i j hij ↦ by
      change (i.val : ℝ) * dt ≤ (j.val : ℝ) * dt
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hdt.le
    let Δ (i : Fin (m + 1)) (ω : Ω) : ℝ := S (i.val + 1) ω - S i.val ω
    have hΔ_ind : iIndepFun Δ P := by
      convert h.isLevyProcess.hasIndepIncrements (m + 1) τ hτ using 2 with i
      ext ω; simp only [Δ, S, τ, Fin.val_succ, Nat.cast_add, Nat.cast_one]; rfl
    have hΔ_meas (i : Fin (m + 1)) : Measurable (Δ i) :=
      (h.isLevyProcess.measurable_eval (by positivity)).sub
        (h.isLevyProcess.measurable_eval (by positivity))
    let B₁ : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ i.val < m
    let B₂ : Finset (Fin (m + 1)) := {Fin.last m}
    have hdisj : Disjoint B₁ B₂ := Finset.disjoint_singleton_right.mpr (by simp [B₁])
    have hind_B := hΔ_ind.indepFun_finset B₁ B₂ hdisj hΔ_meas
    let pref (v : B₁ → ℝ) (k : ℕ) : ℝ :=
      ∑ i : B₁ with i.val.val < k, v i
    have hpref_meas (k : ℕ) : Measurable (fun v : B₁ → ℝ ↦ pref v k) :=
      Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
    have hpref_eq (ω : Ω) (k : ℕ) (hk : k ≤ m) :
        pref (fun i : B₁ ↦ Δ i.val ω) k = S k ω := by
      have hsum : pref (fun i : B₁ ↦ Δ i.val ω) k =
          ∑ r ∈ Finset.range k, (S (r + 1) ω - S r ω) := by
        refine Finset.sum_nbij (fun i ↦ i.val.val)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun i₁ _ i₂ _ h12 ↦ Subtype.ext (Fin.ext h12))
          (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
        have hrk : r < k := Finset.mem_range.mp hr
        have hrm : r < m := lt_of_lt_of_le hrk hk
        exact ⟨⟨⟨r, Nat.lt_succ_of_lt hrm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrm⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
      rw [hsum, Finset.sum_range_sub (fun r ↦ S r ω) k]
      simp [S, h.isLevyProcess.zero_apply ω]
    let φ₁ (v : B₁ → ℝ) : ℝ :=
      ({v : B₁ → ℝ | ∀ k ≤ m, pref v k ≤ a}).indicator
        (fun v ↦ Real.exp (w * pref v m - ψ w * ((m : ℝ) * dt))) v
    have hφ₁_meas : Measurable φ₁ := by
      refine (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (hpref_meas m)).sub measurable_const)).indicator ?_
      rw [show {v : B₁ → ℝ | ∀ k ≤ m, pref v k ≤ a} =
          ⋂ k ∈ Finset.range (m + 1), {v : B₁ → ℝ | pref v k ≤ a} by
        ext v; simp]
      exact Finset.measurableSet_biInter _ fun k _ ↦
        measurableSet_le (hpref_meas k) measurable_const
    let φ₂ (v : B₂ → ℝ) : ℝ :=
      Real.exp (w * v ⟨Fin.last m, Finset.mem_singleton_self _⟩ - ψ w * dt) - 1
    have hφ₂_meas : Measurable φ₂ :=
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_pi_apply _)).sub measurable_const)).sub measurable_const
    let U (ω : Ω) : ℝ := φ₁ (fun i : B₁ ↦ Δ i.val ω)
    let V (ω : Ω) : ℝ := φ₂ (fun i : B₂ ↦ Δ i.val ω)
    have hUV_ind : IndepFun U V P := hind_B.comp hφ₁_meas hφ₂_meas
    have hU_meas : Measurable U := hφ₁_meas.comp (Measurable.of_eval fun i ↦ hΔ_meas i.val)
    have hV_meas : Measurable V := hφ₂_meas.comp (Measurable.of_eval fun i ↦ hΔ_meas i.val)
    have hU_eq (ω : Ω) : U ω = ({ω | m < σ ω}).indicator
        (fun ω ↦ Real.exp (w * S m ω - ψ w * ((m : ℝ) * dt))) ω := by
      dsimp only [U, φ₁]
      by_cases hω : m < σ ω
      · have hmem : (fun i : B₁ ↦ Δ i.val ω) ∈ {v : B₁ → ℝ | ∀ k ≤ m, pref v k ≤ a} := fun k hk ↦ by
          rw [hpref_eq ω k hk]; exact (lt_dyadicStop_iff hm_lt ω).mp hω k hk
        rw [indicator_of_mem hmem, indicator_of_mem hω, hpref_eq ω m le_rfl]
      · have hnot : (fun i : B₁ ↦ Δ i.val ω) ∉ {v : B₁ → ℝ | ∀ k ≤ m, pref v k ≤ a} := fun hmem ↦
          hω ((lt_dyadicStop_iff hm_lt ω).mpr fun k hk ↦ by
            have hk' := hmem k hk; rwa [hpref_eq ω k hk] at hk')
        rw [indicator_of_notMem hnot, indicator_of_notMem hω]
    have hU_bd : ∀ ω, ‖U ω‖ ≤ Real.exp (w * a - ψ w * ((m : ℝ) * dt)) := fun ω ↦ by
      rw [hU_eq ω]
      by_cases hω : m < σ ω
      · rw [indicator_of_mem hω, Real.norm_of_nonneg (Real.exp_nonneg _)]
        have hSm : S m ω ≤ a := (lt_dyadicStop_iff hm_lt ω).mp hω m le_rfl
        exact Real.exp_le_exp.mpr (by nlinarith)
      · rw [indicator_of_notMem hω, norm_zero]; exact Real.exp_nonneg _
    have hΔlast_id : IdentDistrib (Δ (Fin.last m)) (L dt) P P := by
      have hid := h.isLevyProcess.identDistrib_sub (s := (m : ℝ) * dt) (t := ((m + 1 : ℕ) : ℝ) * dt)
        (by positivity) (by push_cast; linarith)
      rwa [show ((m + 1 : ℕ) : ℝ) * dt - (m : ℝ) * dt = dt by push_cast; ring] at hid
    have hV_id : IdentDistrib V (fun ω ↦ Real.exp (w * L dt ω - ψ w * dt) - 1) P P :=
      hΔlast_id.comp (u := fun x ↦ Real.exp (w * x - ψ w * dt) - 1) (by fun_prop)
    have hV1 : Integrable (fun ω ↦ Real.exp (w * L dt ω - ψ w * dt)) P := by
      simpa [Real.exp_sub, div_eq_mul_inv] using (h.integrable_exp hdt.le hw).mul_const _
    have hV_int : Integrable V P := hV_id.integrable_iff.mpr (hV1.sub (integrable_const 1))
    have hV_zero : ∫ ω, V ω ∂P = 0 := by
      rw [hV_id.integral_eq, integral_sub hV1 (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
      simp_rw [Real.exp_sub, div_eq_mul_inv]
      rw [integral_mul_const, h.integral_exp_eq hdt.le hw, mul_comm dt (ψ w),
        mul_inv_cancel₀ (Real.exp_pos _).ne', sub_self]
    have hUV_int : Integrable (fun ω ↦ U ω * V ω) P :=
      (hV_int.norm.const_mul (Real.exp (w * a - ψ w * ((m : ℝ) * dt)))).mono'
        (hU_meas.mul hV_meas).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hU_bd ω) (norm_nonneg _))
    have hE_succ : E (m + 1) = fun ω ↦ E m ω + U ω * V ω := by
      ext ω; rw [hU_eq ω]
      by_cases hω : m < σ ω
      · rw [indicator_of_mem hω]; dsimp only [E, V, φ₂, Δ]
        rw [min_eq_left hω.le, min_eq_left hω, Fin.val_last]
        rw [show ∀ x y : ℝ, x + x * (y - 1) = x * y from fun _ _ ↦ by ring, ← Real.exp_add]
        congr 1; push_cast; ring
      · push Not at hω
        rw [indicator_of_notMem (not_lt.mpr hω), zero_mul, add_zero]
        dsimp only [E]; rw [min_eq_right hω, min_eq_right (hω.trans (Nat.le_succ m))]
    rw [hE_succ]
    refine ⟨hEm_int.add hUV_int, ?_⟩
    rw [integral_add hEm_int hUV_int, hEm_eq,
      hUV_ind.integral_fun_mul_eq_mul_integral hU_meas.aestronglyMeasurable
        hV_meas.aestronglyMeasurable, hV_zero, mul_zero, add_zero]

private lemma tendsto_dyadicStop_exp_path {f : ℝ → ℝ} (hf : IsSpectrallyNegativePath f)
    (hf0 : f 0 = 0) {T a θ q : ℝ} (hT : 0 < T) (ha : 0 < a) :
    let τ := firstUpCrossing f a
    let F := if τ < ENNReal.ofReal T then Real.exp (θ * a - q * τ.toReal)
      else Real.exp (θ * f T - q * T)
    (∀ t, 0 ≤ t → ENNReal.ofReal t ≤ τ → f t ≤ a) ∧
      Tendsto (fun n : ℕ ↦
        let k := dyadicStop (fun s (_ : Unit) ↦ f s) T a n ()
        let t := (k : ℝ) * (T / (2 : ℝ) ^ n)
        Real.exp (θ * f t - q * t)) atTop (𝓝 F) := by
  let τ := firstUpCrossing f a
  have hle_on : ∀ t, 0 ≤ t → ENNReal.ofReal t ≤ τ → f t ≤ a := by
    intro t ht htτ
    rcases eq_or_lt_of_le ht with rfl | htp
    · rw [hf0]; exact ha.le
    · have hlt : ∀ s ∈ Ico 0 t, f s ≤ a := fun s hs ↦ by
        by_contra hgt; push Not at hgt
        exact not_le_of_gt ((firstUpCrossing_lt_ofReal_iff f a ht).mpr ⟨s, hs, hgt⟩) htτ
      have hll : pathLeftLim f t ≤ a := le_of_tendsto (tendsto_pathLeftLim hf.1 htp) (by
        filter_upwards [Ioo_mem_nhdsLT htp] with s hs using hlt s ⟨hs.1.le, hs.2⟩)
      exact (hf.2 htp).trans hll
  refine ⟨hle_on, ?_⟩
  by_cases hτT : firstUpCrossing f a < ENNReal.ofReal T
  · simp only [hτT, ↓reduceIte]
    set r : ℝ := τ.toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have hτr : ENNReal.ofReal r = τ := ENNReal.ofReal_toReal (hτT.trans ENNReal.ofReal_lt_top).ne
    have hrT : r < T := by
      have h1 : ENNReal.ofReal r < ENNReal.ofReal T := hτr.symm ▸ hτT
      exact (ENNReal.ofReal_lt_ofReal_iff hT).mp h1
    let tn (n : ℕ) : ℝ := (dyadicStop (fun s (_ : Unit) ↦ f s) T a n () : ℝ) * (T / (2 : ℝ) ^ n)
    have htn_ge (n : ℕ) : r ≤ tn n := by
      by_contra hlt; push Not at hlt
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hk_lt : dyadicStop (fun s (_ : Unit) ↦ f s) T a n () < 2 ^ n := by
        have h1 : tn n < T := hlt.trans hrT
        have h2 : (dyadicStop (fun s (_ : Unit) ↦ f s) T a n () : ℝ) < (2 : ℝ) ^ n := by
          dsimp only [tn] at h1; rw [mul_div_assoc', div_lt_iff₀ h2n] at h1; nlinarith
        exact_mod_cast h2
      have hgt := gt_of_dyadicStop_lt hk_lt
      have hle := hle_on (tn n) (by positivity)
        (hτr ▸ ENNReal.ofReal_le_ofReal hlt.le)
      exact not_lt_of_ge hle hgt
    have htn_lim : Tendsto tn atTop (𝓝[Ici r] r) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall htn_ge⟩
      rw [Metric.tendsto_atTop]; intro ε hε
      let ε' := min ε (T - r)
      have hε' : 0 < ε' := lt_min hε (sub_pos.mpr hrT)
      have hrε : τ < ENNReal.ofReal (r + ε') := by
        rw [← hτr]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨s₀, hs₀, hfs₀⟩ := (firstUpCrossing_lt_ofReal_iff f a (by linarith)).mp hrε
      obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
        (continuousWithinAt_Ici_of_cadlag hf.1 hs₀.1) (f s₀ - a) (sub_pos.mpr hfs₀)
      let η := min δ (r + ε' - s₀)
      have hη : 0 < η := lt_min hδ (sub_pos.mpr hs₀.2)
      obtain ⟨N, hN⟩ := exists_nat_gt (T / η)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hdt_lt : T / (2 : ℝ) ^ n < η := by
        rw [div_lt_iff₀ h2n]
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
        have h3 := (div_lt_iff₀ hη).mp hN
        nlinarith
      let k : ℕ := ⌊s₀ / (T / (2 : ℝ) ^ n)⌋₊ + 1
      have hdt : 0 < T / (2 : ℝ) ^ n := div_pos hT h2n
      have hk_gt : s₀ < (k : ℝ) * (T / (2 : ℝ) ^ n) := by
        have h1 := Nat.lt_floor_add_one (s₀ / (T / (2 : ℝ) ^ n))
        exact (div_lt_iff₀ hdt).mp (by simpa [k] using h1)
      have hk_lt : (k : ℝ) * (T / (2 : ℝ) ^ n) < s₀ + η := by
        have h1 : (⌊s₀ / (T / (2 : ℝ) ^ n)⌋₊ : ℝ) * (T / (2 : ℝ) ^ n) ≤ s₀ :=
          (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg hs₀.1 hdt.le))
        have h2 : (k : ℝ) * (T / (2 : ℝ) ^ n) =
            (⌊s₀ / (T / (2 : ℝ) ^ n)⌋₊ : ℝ) * (T / (2 : ℝ) ^ n) + T / (2 : ℝ) ^ n := by
          simp only [k, Nat.cast_add, Nat.cast_one]; ring
        linarith
      have hk_lt_T : (k : ℝ) * (T / (2 : ℝ) ^ n) < r + ε' :=
        hk_lt.trans_le (by linarith [min_le_right δ (r + ε' - s₀)])
      have hk_le : k ≤ 2 ^ n := by
        have h1 : (k : ℝ) * (T / (2 : ℝ) ^ n) ≤ T :=
          hk_lt_T.le.trans (by linarith [min_le_right ε (T - r)])
        have h2 : (k : ℝ) ≤ (2 : ℝ) ^ n := by
          rw [mul_div_assoc', div_le_iff₀ h2n] at h1; nlinarith
        exact_mod_cast h2
      have hfk : a < f ((k : ℝ) * (T / (2 : ℝ) ^ n)) := by
        have hd := hc hk_gt.le (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk_gt.le)]
          linarith [min_le_left δ (r + ε' - s₀)])
        rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
      have hstop := dyadicStop_le_of_gt (L := fun s (_ : Unit) ↦ f s) (ω := ()) hk_le hfk
      have htn_le : tn n ≤ (k : ℝ) * (T / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hstop) hdt.le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (htn_ge n))]
      linarith [min_le_left ε (T - r)]
    have hftn_lim : Tendsto (fun n ↦ f (tn n)) atTop (𝓝 (f r)) :=
      (continuousWithinAt_Ici_of_cadlag hf.1 hr0).tendsto.comp htn_lim
    have hfr_ge : a ≤ f r := by
      refine ge_of_tendsto hftn_lim ?_
      filter_upwards [(tendsto_nhdsWithin_iff.mp htn_lim).1.eventually (Iio_mem_nhds hrT)] with n hn
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hk_lt : dyadicStop (fun s (_ : Unit) ↦ f s) T a n () < 2 ^ n := by
        have h2 : (dyadicStop (fun s (_ : Unit) ↦ f s) T a n () : ℝ) < (2 : ℝ) ^ n := by
          dsimp only [tn] at hn; rw [mul_div_assoc', div_lt_iff₀ h2n] at hn; nlinarith
        exact_mod_cast h2
      exact (gt_of_dyadicStop_lt hk_lt).le
    have hfr_eq : f r = a := le_antisymm (hle_on r hr0 hτr.le) hfr_ge
    have hexp_lim : Tendsto (fun n ↦ Real.exp (θ * f (tn n) - q * tn n)) atTop
        (𝓝 (Real.exp (θ * a - q * r))) := by
      rw [← hfr_eq]
      exact (Real.continuous_exp.tendsto _).comp
        ((hftn_lim.const_mul θ).sub ((tendsto_nhdsWithin_iff.mp htn_lim).1.const_mul q))
    simpa [tn, r, τ] using hexp_lim
  · simp only [hτT, ↓reduceIte]
    have hge : ENNReal.ofReal T ≤ τ := le_of_not_gt hτT
    have hconst : ∀ n : ℕ,
        (dyadicStop (fun s (_ : Unit) ↦ f s) T a n () : ℝ) * (T / (2 : ℝ) ^ n) = T := fun n ↦ by
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hstop : dyadicStop (fun s (_ : Unit) ↦ f s) T a n () = 2 ^ n := by
        refine le_antisymm (dyadicStop_le _ _ _ _ _) ?_
        by_contra hlt; push Not at hlt
        have hgt := gt_of_dyadicStop_lt hlt
        have ht_lt : (dyadicStop (fun s (_ : Unit) ↦ f s) T a n () : ℝ) *
            (T / (2 : ℝ) ^ n) < T := by
          rw [mul_div_assoc', div_lt_iff₀ h2n]
          have h1 : (dyadicStop (fun s (_ : Unit) ↦ f s) T a n () : ℝ) < (2 : ℝ) ^ n := by
            exact_mod_cast hlt
          nlinarith
        exact not_le_of_gt hgt (hle_on _ (by positivity)
          ((ENNReal.ofReal_le_ofReal ht_lt.le).trans hge))
      rw [hstop, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ h2n.ne']
    simp_rw [hconst]
    exact tendsto_const_nhds

/-- **First upward passage Laplace transform** for a spectrally negative Lévy process: if `L` has
Laplace exponent `ψ`, `q > 0`, `θ > 0`, `ψ θ = q`, and `a > 0`, then
`𝔼[exp (-q * τ_a^+)] = exp (-θ * a)`. -/
theorem HasLaplaceExponent.integral_exp_neg_firstUpCrossing_eq (h : HasLaplaceExponent P L ψ)
    {q θ a : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (ha : 0 < a) :
    ∫ ω, (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) a) : ℝ) ∂P =
      Real.exp (-θ * a) := by
  have hP := h.isProbabilityMeasure
  have hτ_meas : Measurable (fun ω ↦ firstUpCrossing (L · ω) a) :=
    h.isLevyProcess.measurable_firstUpCrossing a
  have hfixedT : ∀ T : ℝ, 0 < T →
      ∫ ω, (if firstUpCrossing (L · ω) a < ENNReal.ofReal T then
        Real.exp (θ * a - q * (firstUpCrossing (L · ω) a).toReal)
      else Real.exp (θ * L T ω - q * T)) ∂P = 1 := fun T hT ↦ by
    let dt (n : ℕ) : ℝ := T / (2 : ℝ) ^ n
    let fn (n : ℕ) (ω : Ω) : ℝ :=
      Real.exp (θ * L ((dyadicStop L T a n ω : ℝ) * dt n) ω -
        q * ((dyadicStop L T a n ω : ℝ) * dt n))
    let g (ω : Ω) : ℝ :=
      if firstUpCrossing (L · ω) a < ENNReal.ofReal T then
        Real.exp (θ * a - q * (firstUpCrossing (L · ω) a).toReal)
      else Real.exp (θ * L T ω - q * T)
    let C : ℝ := max (Real.exp (|ψ (2 * θ) - 2 * q| * T)) (Real.exp (2 * θ * a))
    have hfn_int (n : ℕ) : Integrable (fn n) P := by
      have h1 := (integral_exp_dyadicStop_eq_one h (a := a) hT hθ.le n).1
      rwa [hψθ] at h1
    have hfn_eq (n : ℕ) : ∫ ω, fn n ω ∂P = 1 := by
      have h1 := (integral_exp_dyadicStop_eq_one h (a := a) hT hθ.le n).2
      rwa [hψθ] at h1
    have hfn_sq (n : ℕ) : Integrable (fun ω ↦ (fn n ω) ^ 2) P ∧
        ∫ ω, (fn n ω) ^ 2 ∂P ≤ C := by
      have h2 := integral_exp_dyadicStop_eq_one h (a := a) hT (by positivity : 0 ≤ 2 * θ) n
      have hle : ∀ ω, (fn n ω) ^ 2 ≤ Real.exp (|ψ (2 * θ) - 2 * q| * T) *
          Real.exp (2 * θ * L ((dyadicStop L T a n ω : ℝ) * dt n) ω -
            ψ (2 * θ) * ((dyadicStop L T a n ω : ℝ) * dt n)) := fun ω ↦ by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have ht_nn : 0 ≤ (dyadicStop L T a n ω : ℝ) * dt n := by positivity
        have ht_le : (dyadicStop L T a n ω : ℝ) * dt n ≤ T := by
          have hk : (dyadicStop L T a n ω : ℝ) ≤ (2 : ℝ) ^ n := by
            exact_mod_cast dyadicStop_le L T a n ω
          have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          dsimp only [dt]; rw [mul_div_assoc', div_le_iff₀ h2n]; nlinarith
        have habs : (ψ (2 * θ) - 2 * q) * ((dyadicStop L T a n ω : ℝ) * dt n) ≤
            |ψ (2 * θ) - 2 * q| * T :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) ht_nn).trans
            (mul_le_mul_of_nonneg_left ht_le (abs_nonneg _))
        linarith
      have hsq_int : Integrable (fun ω ↦ (fn n ω) ^ 2) P :=
        (h2.1.const_mul _).mono' ((hfn_int n).aestronglyMeasurable.pow 2)
          (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
      refine ⟨hsq_int, ?_⟩
      calc ∫ ω, (fn n ω) ^ 2 ∂P
          ≤ ∫ ω, Real.exp (|ψ (2 * θ) - 2 * q| * T) *
              Real.exp (2 * θ * L ((dyadicStop L T a n ω : ℝ) * dt n) ω -
                ψ (2 * θ) * ((dyadicStop L T a n ω : ℝ) * dt n)) ∂P :=
            integral_mono hsq_int (h2.1.const_mul _) hle
        _ = Real.exp (|ψ (2 * θ) - 2 * q| * T) := by rw [integral_const_mul, h2.2, mul_one]
        _ ≤ C := le_max_left _ _
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_lt hτ_meas measurable_const)
        (Real.continuous_exp.measurable.comp
          (measurable_const.sub (measurable_const.mul hτ_meas.ennreal_toReal)))
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (h.isLevyProcess.measurable_eval hT.le)).sub measurable_const))
    have hg_bd (ω : Ω) : 0 ≤ g ω ∧ g ω ≤ Real.exp (θ * a) := by
      have hpath := tendsto_dyadicStop_exp_path (h.isSpectrallyNegativeLevyProcess.2 ω)
        (h.isLevyProcess.zero_apply ω) (θ := θ) (q := q) hT ha
      dsimp only [g]; split_ifs with hlt
      · exact ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr
          (by nlinarith [ENNReal.toReal_nonneg (a := firstUpCrossing (L · ω) a)])⟩
      · have hLT := hpath.1 T hT.le (le_of_not_gt hlt)
        exact ⟨Real.exp_nonneg _, Real.exp_le_exp.mpr (by nlinarith)⟩
    have hg_int : Integrable g P := Integrable.of_bound hg_meas.aestronglyMeasurable
      (Real.exp (θ * a)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hg_bd ω).1]; exact (hg_bd ω).2)
    have hg_sq : Integrable (fun ω ↦ (g ω) ^ 2) P :=
      Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (Real.exp (2 * θ * a))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), show Real.exp (2 * θ * a) = (Real.exp (θ * a)) ^ 2
            by rw [sq, ← Real.exp_add]; congr 1; ring]
          exact pow_le_pow_left₀ (hg_bd ω).1 (hg_bd ω).2 2)
    have hg_sq_bd : ∫ ω, (g ω) ^ 2 ∂P ≤ C := by
      calc ∫ ω, (g ω) ^ 2 ∂P
          ≤ ∫ _ω, Real.exp (2 * θ * a) ∂P := integral_mono hg_sq (integrable_const _) fun ω ↦ by
            rw [show Real.exp (2 * θ * a) = (Real.exp (θ * a)) ^ 2 by
              rw [sq, ← Real.exp_add]; congr 1; ring]
            exact pow_le_pow_left₀ (hg_bd ω).1 (hg_bd ω).2 2
        _ = Real.exp (2 * θ * a) := by simp
        _ ≤ C := le_max_right _ _
    have hpt : ∀ ω, Tendsto (fun n ↦ fn n ω) atTop (𝓝 (g ω)) := fun ω ↦ by
      have hpath := (tendsto_dyadicStop_exp_path (h.isSpectrallyNegativeLevyProcess.2 ω)
        (h.isLevyProcess.zero_apply ω) (θ := θ) (q := q) hT ha).2
      exact hpath.congr fun n ↦ by
        have hstop : dyadicStop (fun s (_ : Unit) ↦ L s ω) T a n () = dyadicStop L T a n ω := rfl
        simp [fn, dt, hstop]
    have hlim := tendsto_integral_of_L2_bound hfn_int (fun n ↦ (hfn_sq n).1)
      (fun _ _ ↦ Real.exp_nonneg _) (fun n ↦ (hfn_sq n).2) hg_int hg_sq
      (fun ω ↦ (hg_bd ω).1) hg_sq_bd (ae_of_all _ hpt)
    simp_rw [hfn_eq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  let F (m : ℕ) (ω : Ω) : ℝ :=
    if firstUpCrossing (L · ω) a < ENNReal.ofReal ((m : ℝ) + 1) then
      Real.exp (θ * a - q * (firstUpCrossing (L · ω) a).toReal)
    else Real.exp (θ * L ((m : ℝ) + 1) ω - q * ((m : ℝ) + 1))
  have hF_lim : Tendsto (fun m : ℕ ↦ ∫ ω, F m ω ∂P) atTop
      (𝓝 (∫ ω, Real.exp (θ * a) *
        (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) a) : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (θ * a))
      (fun m ↦ (Measurable.ite (measurableSet_lt hτ_meas measurable_const)
        (Real.continuous_exp.measurable.comp
          (measurable_const.sub (measurable_const.mul hτ_meas.ennreal_toReal)))
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul (h.isLevyProcess.measurable_eval (by positivity))).sub
            measurable_const))).aestronglyMeasurable)
      (integrable_const _)
      (fun m ↦ ae_of_all _ fun ω ↦ by
        have hpath := tendsto_dyadicStop_exp_path (h.isSpectrallyNegativeLevyProcess.2 ω)
          (h.isLevyProcess.zero_apply ω) (T := (m : ℝ) + 1) (θ := θ) (q := q) (by positivity) ha
        dsimp only [F]; split_ifs with hlt
        · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_exp.mpr
            (by nlinarith [ENNReal.toReal_nonneg (a := firstUpCrossing (L · ω) a)])
        · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          have hLT := hpath.1 ((m : ℝ) + 1) (by positivity) (le_of_not_gt hlt)
          exact Real.exp_le_exp.mpr (by nlinarith))
      (ae_of_all _ fun ω ↦ ?_)
    rcases eq_or_ne (firstUpCrossing (L · ω) a) ⊤ with htop | hfin
    · simp only [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq).ne', ENNReal.expNeg_top,
        NNReal.coe_zero, mul_zero]
      have hlim_zero : Tendsto (fun m : ℕ ↦ Real.exp (θ * a - q * ((m : ℝ) + 1))) atTop (𝓝 0) := by
        have hbot : Tendsto (fun m : ℕ ↦ θ * a - q * ((m : ℝ) + 1)) atTop atBot := by
          simpa [sub_eq_add_neg, neg_mul] using tendsto_atBot_add_const_left atTop (θ * a)
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
              (neg_lt_zero.mpr hq))
        exact Real.tendsto_exp_atBot.comp hbot
      refine squeeze_zero (fun m ↦ by dsimp only [F]; split_ifs <;> exact Real.exp_nonneg _)
        (fun m ↦ ?_) hlim_zero
      have hnot : ¬ firstUpCrossing (L · ω) a < ENNReal.ofReal ((m : ℝ) + 1) := by
        rw [htop]; exact not_lt_of_ge le_top
      have hpath := tendsto_dyadicStop_exp_path (h.isSpectrallyNegativeLevyProcess.2 ω)
        (h.isLevyProcess.zero_apply ω) (T := (m : ℝ) + 1) (θ := θ) (q := q) (by positivity) ha
      have hLT := hpath.1 ((m : ℝ) + 1) (by positivity) (by rw [htop]; exact le_top)
      dsimp only [F]; simp only [hnot, ↓reduceIte]
      exact Real.exp_le_exp.mpr (by nlinarith)
    · obtain ⟨M, hM⟩ := exists_nat_gt (firstUpCrossing (L · ω) a).toReal
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩)
      have hlt : firstUpCrossing (L · ω) a < ENNReal.ofReal ((m : ℝ) + 1) := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by linarith [show (M : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hm])
      dsimp only [F]; simp only [hlt, ↓reduceIte]
      set r := (firstUpCrossing (L · ω) a).toReal
      have hexp : (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) a) : ℝ) =
          Real.exp (-(q * r)) := by
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hq.le,
          ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hq.le ENNReal.toReal_nonneg),
          ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _), NNReal.coe_mk]
      rw [hexp, ← Real.exp_add, sub_eq_add_neg]
  have hF_one (m : ℕ) : ∫ ω, F m ω ∂P = 1 := hfixedT ((m : ℝ) + 1) (by positivity)
  simp_rw [hF_one] at hF_lim
  have heq := tendsto_nhds_unique hF_lim tendsto_const_nhds
  rw [integral_const_mul] at heq
  have hmul := congrArg (fun x ↦ Real.exp (-θ * a) * x) heq
  rw [mul_one, ← mul_assoc, ← Real.exp_add, show -θ * a + θ * a = 0 by ring, Real.exp_zero,
    one_mul] at hmul
  exact hmul

/-- **Exponential-horizon running-supremum tail**: for a spectrally negative Lévy process with
Laplace exponent `ψ`, `q > 0`, `θ > 0` with `ψ θ = q`, and `a > 0`, the running supremum at an
independent `Exp(q)` time has tail `exp (-θ * a)`. -/
theorem HasLaplaceExponent.integral_exp_neg_prob_sSup_gt_eq (h : HasLaplaceExponent P L ψ)
    {q θ a : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        P.real {ω | a < sSup ((L · ω) '' Icc 0 t)} =
      Real.exp (-θ * a) := by
  have hP := h.isProbabilityMeasure
  have hτ_meas : Measurable (fun ω ↦ firstUpCrossing (L · ω) a) :=
    h.isLevyProcess.measurable_firstUpCrossing a
  have hprob_eq (t : ℝ) (ht : 0 < t) :
      P.real {ω | a < sSup ((L · ω) '' Icc 0 t)} =
        P.real {ω | firstUpCrossing (L · ω) a < ENNReal.ofReal t} := by
    rw [measureReal_def, measureReal_def]; congr 1; refine measure_congr ?_
    filter_upwards [h.isLevyProcess.ae_continuousAt ht] with ω hω
    exact sSup_gt_iff_firstUpCrossing_lt (h.isLevyProcess.isCadlag ω) ht hω a
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hprob_eq t ht]]
  have hS : MeasurableSet {p : Ω × ℝ | firstUpCrossing (L · p.1) a < ENNReal.ofReal p.2} :=
    measurableSet_lt (hτ_meas.comp measurable_fst) (ENNReal.measurable_ofReal.comp measurable_snd)
  let Φ (p : Ω × ℝ) : ℝ≥0∞ :=
    {p : Ω × ℝ | firstUpCrossing (L · p.1) a < ENNReal.ofReal p.2}.indicator
      (fun p ↦ ENNReal.ofReal (q * Real.exp (-q * p.2))) p
  have hΦ_meas : Measurable Φ := (ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_snd)))).indicator hS
  have hinner_t (t : ℝ) : ∫⁻ ω, Φ (ω, t) ∂P =
      ENNReal.ofReal (q * Real.exp (-q * t) *
        P.real {ω | firstUpCrossing (L · ω) a < ENNReal.ofReal t}) := by
    have hA : MeasurableSet {ω | firstUpCrossing (L · ω) a < ENNReal.ofReal t} :=
      measurableSet_lt hτ_meas measurable_const
    rw [show (fun ω ↦ Φ (ω, t)) = {ω | firstUpCrossing (L · ω) a < ENNReal.ofReal t}.indicator
        (fun _ ↦ ENNReal.ofReal (q * Real.exp (-q * t))) by
          ext ω; dsimp only [Φ]
          by_cases hω : firstUpCrossing (L · ω) a < ENNReal.ofReal t
          · rw [indicator_of_mem hω, indicator_of_mem hω]
          · rw [indicator_of_notMem hω, indicator_of_notMem hω],
      lintegral_indicator hA, setLIntegral_const,
      ENNReal.ofReal_mul (mul_nonneg hq.le (Real.exp_nonneg _)), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hinner_ω (ω : Ω) : ∫⁻ t in Ioi (0 : ℝ), Φ (ω, t) =
      (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) a) : ℝ≥0∞) := by
    rcases eq_or_ne (firstUpCrossing (L · ω) a) ⊤ with htop | hfin
    · simp only [Φ, htop, not_top_lt, mem_ofPred_eq, indicator_of_notMem, not_false_eq_true,
        lintegral_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq).ne', ENNReal.expNeg_top,
        ENNReal.coe_zero]
    · set r := (firstUpCrossing (L · ω) a).toReal
      have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
      have hτr : ENNReal.ofReal r = firstUpCrossing (L · ω) a := ENNReal.ofReal_toReal hfin
      have hset : {t : ℝ | firstUpCrossing (L · ω) a < ENNReal.ofReal t} ∩ Ioi 0 = Ioi r := by
        ext t; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, ← hτr]
        exact ⟨fun ⟨hlt, ht⟩ ↦ (ENNReal.ofReal_lt_ofReal_iff ht).mp hlt,
          fun hrt ↦ ⟨(ENNReal.ofReal_lt_ofReal_iff (hr0.trans_lt hrt)).mpr hrt, hr0.trans_lt hrt⟩⟩
      have heq_fn : ∫⁻ t in Ioi (0 : ℝ), Φ (ω, t) =
          ∫⁻ t in Ioi r, ENNReal.ofReal (q * Real.exp (-q * t)) := by
        have hI : MeasurableSet {t : ℝ | firstUpCrossing (L · ω) a < ENNReal.ofReal t} :=
          measurableSet_lt measurable_const ENNReal.measurable_ofReal
        rw [show (fun t ↦ Φ (ω, t)) =
            {t : ℝ | firstUpCrossing (L · ω) a < ENNReal.ofReal t}.indicator
              (fun t ↦ ENNReal.ofReal (q * Real.exp (-q * t))) by
              ext t; dsimp only [Φ]
              by_cases ht : firstUpCrossing (L · ω) a < ENNReal.ofReal t
              · rw [indicator_of_mem ht, indicator_of_mem ht]
              · rw [indicator_of_notMem ht, indicator_of_notMem ht],
          lintegral_indicator hI, Measure.restrict_restrict hI, hset]
      rw [heq_fn]
      have hint : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi r) volume :=
        (integrableOn_exp_mul_Ioi (a := -q) (neg_lt_zero.mpr hq) r).const_mul q
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
      have hval : ∫ t in Ioi r, q * Real.exp (-q * t) = Real.exp (-q * r) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) r]
        field_simp [hq.ne']
      rw [hval, ← hτr, ← ENNReal.ofReal_mul hq.le,
        ENNReal.ofReal_eq_coe_nnreal (mul_nonneg hq.le hr0), ENNReal.expNeg_coe,
        ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _), ENNReal.coe_inj]
      ext; simp [Real.coe_toNNReal _ (Real.exp_nonneg _), neg_mul]
  have hswap := lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun ω t ↦ Φ (ω, t)) hΦ_meas.aemeasurable
  simp_rw [hinner_ω, hinner_t] at hswap
  have hlhs_int : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) *
      P.real {ω | firstUpCrossing (L · ω) a < ENNReal.ofReal t}) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (a := -q) (neg_lt_zero.mpr hq) 0).const_mul q
    have hmeas_t : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t) *
        P.real {ω | firstUpCrossing (L · ω) a < ENNReal.ofReal t}) := by
      have hm : Measurable (fun t : ℝ ↦ ∫⁻ ω, Φ (ω, t) ∂P) := hΦ_meas.lintegral_prod_left'
      convert hm.ennreal_toReal using 1; ext t
      rw [hinner_t, ENNReal.toReal_ofReal (by positivity)]
    refine hdom.mono' hmeas_t.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using prob_le_one))
  have hrhs_int : Integrable (fun ω ↦
      (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) a) : ℝ)) P :=
    Integrable.of_bound
      (NNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul hτ_meas))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast ENNReal.expNeg_le_one _)
  rw [← ofReal_integral_eq_lintegral_ofReal hlhs_int (ae_of_all _ fun _ ↦ by positivity)] at hswap
  have hrhs_eq : ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal q * firstUpCrossing (L · ω) a) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (Real.exp (-θ * a)) := by
    rw [← h.integral_exp_neg_firstUpCrossing_eq hq hθ hψθ ha,
      ofReal_integral_eq_lintegral_ofReal hrhs_int (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)]
    exact lintegral_congr fun ω ↦ by simp [ENNReal.ofReal_coe_nnreal]
  rw [hrhs_eq] at hswap
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
    (Real.exp_nonneg _)).mp hswap.symm

private lemma bddAbove_image_Icc_of_cadlag (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    BddAbove ((L · ω) '' Icc 0 t) := by
  have hbdd := (isBounded_image_of_isCadlag_of_isCompact (h.isCadlag ω)
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))).bddAbove
  rwa [show (fun s : ℝ≥0 ↦ L (s : ℝ) ω) '' Icc 0 ⟨t, ht⟩ = (L · ω) '' Icc 0 t from by
    ext y; exact ⟨fun ⟨s, ⟨_, hst⟩, hy⟩ ↦ ⟨s, ⟨s.val_nonneg, hst⟩, hy⟩,
      fun ⟨s, ⟨hs0, hst⟩, hy⟩ ↦ ⟨⟨s, hs0⟩, ⟨bot_le, hst⟩, hy⟩⟩] at hbdd

private theorem isCadlag_sSup_nonneg (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    0 ≤ sSup ((L · ω) '' Icc 0 t) :=
  (h.zero_apply ω).symm.trans_le
    (le_csSup (bddAbove_image_Icc_of_cadlag h ht ω) ⟨0, ⟨le_rfl, ht⟩, rfl⟩)

private theorem isCadlag_sSup_mono (h : IsLevyProcess P L) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ω : Ω) : sSup ((L · ω) '' Icc 0 s) ≤ sSup ((L · ω) '' Icc 0 t) :=
  csSup_le_csSup (bddAbove_image_Icc_of_cadlag h (hs.trans hst) ω)
    ⟨L 0 ω, ⟨0, ⟨le_rfl, hs⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right hst))

private theorem measurable_sSup_uncurry (h : IsLevyProcess P L) :
    Measurable (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (max p.2 0))) := by
  let d (k : ℕ) (s : ℝ) : ℝ := ((⌊(2 : ℝ) ^ k * max s 0⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k
  have hstep (k : ℕ) : Measurable (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (d k p.2))) := by
    intro U hU
    let idx (s : ℝ) : ℕ := ⌊(2 : ℝ) ^ k * max s 0⌋₊
    have hidx : Measurable idx :=
      Nat.measurable_floor.comp (measurable_const.mul (measurable_id.max measurable_const))
    have hpre : (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (d k p.2))) ⁻¹' U =
        ⋃ m : ℕ, ((fun ω ↦ sSup ((L · ω) '' Icc 0 (((m : ℝ) + 1) / (2 : ℝ) ^ k))) ⁻¹' U) ×ˢ
          (idx ⁻¹' {m}) := by
      ext ⟨ω, s⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun hmem ↦ ⟨idx s, hmem, rfl⟩, fun ⟨m, hmem, hm⟩ ↦ by simpa [d, ← hm] using hmem⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      (h.measurable_sSup_Icc (by positivity) hU).prod (hidx (measurableSet_singleton m))
  refine measurable_of_tendsto_metrizable hstep (tendsto_pi_nhds.mpr fun ⟨ω, s⟩ ↦ ?_)
  set t := max s 0
  have ht : 0 ≤ t := le_max_right s 0
  have hd_gt (k : ℕ) : t < d k s := by
    rw [lt_div_iff₀ (by positivity), mul_comm]; exact Nat.lt_floor_add_one _
  have hd_le (k : ℕ) : d k s ≤ t + ((2 : ℝ) ^ k)⁻¹ := by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    calc d k s = (⌊(2 : ℝ) ^ k * t⌋₊ : ℝ) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          simp [d, t, add_div, one_div]
      _ ≤ ((2 : ℝ) ^ k * t) / (2 : ℝ) ^ k + ((2 : ℝ) ^ k)⁻¹ := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = t + ((2 : ℝ) ^ k)⁻¹ := by rw [mul_div_cancel_left₀ _ h2.ne']
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_Ici_of_cadlag (f := fun r ↦ L r ω) (h.isCadlag ω) ht) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hge := isCadlag_sSup_mono h ht (hd_gt k).le ω
  have hstep' : ((2 : ℝ) ^ k)⁻¹ < δ := by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [inv_lt_comm₀ h2k hδ, ← one_div]
    have h1 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have h2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hbdd_t := bddAbove_image_Icc_of_cadlag h ht ω
  have hle_eps : sSup ((L · ω) '' Icc 0 (d k s)) ≤ sSup ((L · ω) '' Icc 0 t) + ε / 2 := by
    refine csSup_le ⟨L 0 ω, ⟨0, ⟨le_rfl, ht.trans (hd_gt k).le⟩, rfl⟩⟩ ?_
    rintro _ ⟨u, ⟨hu0, hud⟩, rfl⟩
    rcases le_total u t with hut | htu
    · exact (le_csSup hbdd_t ⟨u, ⟨hu0, hut⟩, rfl⟩).trans (by linarith)
    · have hd := hc htu (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)]
        linarith [hd_le k])
      rw [Real.dist_eq] at hd
      have hLt := le_csSup hbdd_t ⟨t, ⟨ht, le_rfl⟩, rfl⟩
      linarith [(abs_lt.mp hd).2]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

private theorem integrableOn_exp_neg_prob_sSup_gt (h : IsLevyProcess P L) {q : ℝ} (hq : 0 < q)
    (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) *
      P.real {ω | a < sSup ((L · ω) '' Icc 0 t)}) (Ioi 0) volume := by
  have hP := h.isProbabilityMeasure
  have hdom : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -q) (neg_lt_zero.mpr hq) 0).const_mul q
  have hS : MeasurableSet {p : Ω × ℝ | a < sSup ((L · p.1) '' Icc 0 (max p.2 0))} :=
    measurableSet_lt measurable_const (measurable_sSup_uncurry h)
  let G (p : Ω × ℝ) : ℝ≥0∞ := {p : Ω × ℝ | a < sSup ((L · p.1) '' Icc 0 (max p.2 0))}.indicator
    (fun p ↦ ENNReal.ofReal (q * Real.exp (-q * p.2))) p
  have hGm : Measurable G :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_snd)))).indicator hS
  have hmeas_t : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t) *
      P.real {ω | a < sSup ((L · ω) '' Icc 0 (max t 0))}) := by
    convert (hGm.lintegral_prod_left' (μ := P)).ennreal_toReal using 1; ext t
    have hA : MeasurableSet {ω | a < sSup ((L · ω) '' Icc 0 (max t 0))} :=
      measurableSet_lt measurable_const (h.measurable_sSup_Icc (le_max_right t 0))
    rw [show (fun ω ↦ G (ω, t)) = {ω | a < sSup ((L · ω) '' Icc 0 (max t 0))}.indicator
        (fun _ ↦ ENNReal.ofReal (q * Real.exp (-q * t))) by
          ext ω; by_cases hω : a < sSup ((L · ω) '' Icc 0 (max t 0)) <;> simp [G, hω],
      lintegral_indicator hA, setLIntegral_const,
      ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
      ← ENNReal.ofReal_mul (mul_nonneg hq.le (Real.exp_nonneg _)),
      ENNReal.toReal_ofReal (by positivity)]
  refine hdom.mono' (hmeas_t.aestronglyMeasurable.congr ?_) (ae_of_all _ fun t ↦ ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; simp [max_eq_left ht.le]
  · rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using prob_le_one))

private theorem lintegral_exp_neg_sSup_eq (h : HasLaplaceExponent P L ψ) {q θ : ℝ}
    (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * t)) *
        (∫⁻ ω, ENNReal.ofReal (sSup ((L · ω) '' Icc 0 t)) ∂P) =
      ENNReal.ofReal (1 / θ) := by
  have hP := h.isProbabilityMeasure
  let M (t : ℝ) (ω : Ω) : ℝ := sSup ((L · ω) '' Icc 0 t)
  let F (t : ℝ) (ω : Ω) (a : ℝ) : ℝ≥0∞ :=
    ({p : (Ω × ℝ) × ℝ | p.2 < M (max p.1.2 0) p.1.1}).indicator
      (fun p ↦ ENNReal.ofReal (q * Real.exp (-q * p.1.2))) ((ω, t), a)
  have hF_meas : Measurable (fun p : (Ω × ℝ) × ℝ ↦ F p.1.2 p.1.1 p.2) :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_snd.comp measurable_fst))))).indicator
      (measurableSet_lt measurable_snd ((measurable_sSup_uncurry h.isLevyProcess).comp
        measurable_fst))
  have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * t)) *
      (∫⁻ ω, ENNReal.ofReal (M t ω) ∂P) =
      ∫⁻ ω, (∫⁻ a in Ioi (0 : ℝ), F t ω a) ∂P := fun t ht ↦ by
    have hm : Measurable (fun ω ↦ ENNReal.ofReal (M t ω)) :=
      ENNReal.measurable_ofReal.comp (h.isLevyProcess.measurable_sSup_Icc ht.le)
    rw [← lintegral_const_mul _ hm]
    refine lintegral_congr fun ω ↦ ?_
    have hset : {a : ℝ | a < M (max t 0) ω} ∩ Ioi 0 = Ioo 0 (M t ω) := by
      ext a; simp [max_eq_left ht.le, and_comm]
    have hI : MeasurableSet {a : ℝ | a < M (max t 0) ω} :=
      measurableSet_lt measurable_id measurable_const
    rw [show (fun a ↦ F t ω a) = {a : ℝ | a < M (max t 0) ω}.indicator
        (fun _ ↦ ENNReal.ofReal (q * Real.exp (-q * t))) by
          ext a; by_cases ha : a < M (max t 0) ω <;> simp [F, ha],
      lintegral_indicator hI, Measure.restrict_restrict hI, hset, setLIntegral_const,
      Real.volume_Ioo, sub_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1]
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hm1 : Measurable (fun p : Ω × ℝ ↦ ∫⁻ a in Ioi (0 : ℝ), F p.2 p.1 a) :=
    hF_meas.lintegral_prod_right'
  have hstep1 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, (∫⁻ a in Ioi (0 : ℝ), F t ω a) ∂P =
      ∫⁻ p : Ω × ℝ, (∫⁻ a in Ioi (0 : ℝ), F p.2 p.1 a) ∂(P.prod μ) := by
    rw [lintegral_prod _ hm1.aemeasurable,
      lintegral_lintegral_swap (μ := P) (ν := μ)
        (f := fun ω t ↦ ∫⁻ a in Ioi (0 : ℝ), F t ω a) hm1.aemeasurable]
  rw [hstep1,
    lintegral_lintegral_swap (μ := P.prod μ) (ν := μ)
      (f := fun p a ↦ F p.2 p.1 a) hF_meas.aemeasurable]
  have hinner_a : ∀ a ∈ Ioi (0 : ℝ),
      ∫⁻ p : Ω × ℝ, F p.2 p.1 a ∂(P.prod μ) = ENNReal.ofReal (Real.exp (-θ * a)) := fun a ha ↦ by
    have hFa : Measurable (fun p : Ω × ℝ ↦ F p.2 p.1 a) :=
      hF_meas.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hFa.aemeasurable,
      lintegral_lintegral_swap (μ := P) (ν := μ) (f := fun ω t ↦ F t ω a) hFa.aemeasurable]
    have hinner_t : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ ω, F t ω a ∂P =
        ENNReal.ofReal (q * Real.exp (-q * t) * P.real {ω | a < M t ω}) := fun t ht ↦ by
      have hA : MeasurableSet {ω | a < M t ω} :=
        measurableSet_lt measurable_const (h.isLevyProcess.measurable_sSup_Icc ht.le)
      rw [show (fun ω ↦ F t ω a) = {ω | a < M t ω}.indicator
          (fun _ ↦ ENNReal.ofReal (q * Real.exp (-q * t))) by
            ext ω; by_cases hω : a < M t ω <;> simp [F, max_eq_left ht.le, hω],
        lintegral_indicator hA, setLIntegral_const,
        ENNReal.ofReal_mul (mul_nonneg hq.le (Real.exp_nonneg _)), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_prob_sSup_gt h.isLevyProcess hq a)
        (ae_of_all _ fun _ ↦ by positivity),
      h.integral_exp_neg_prob_sSup_gt_eq hq hθ hψθ ha]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_a,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0]
  congr 1; simp [mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- If `L` has Laplace exponent `ψ` and `ψ θ = q > 0` for some `θ > 0`, then the running supremum
`sSup ((L · ω) '' [0, t])` is integrable for every `t ≥ 0`. -/
theorem HasLaplaceExponent.integrable_sSup_Icc (h : HasLaplaceExponent P L ψ)
    {q θ : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ sSup ((L · ω) '' Icc 0 t)) P := by
  refine ⟨(h.isLevyProcess.measurable_sSup_Icc ht).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hfin : ∫⁻ ω, ENNReal.ofReal (sSup ((L · ω) '' Icc 0 t)) ∂P < ⊤ := by
    by_contra htop; push Not at htop
    have heq : ∫⁻ ω, ENNReal.ofReal (sSup ((L · ω) '' Icc 0 t)) ∂P = ⊤ := top_unique htop
    have hge : ∀ s ∈ Ioi t, ENNReal.ofReal (q * Real.exp (-q * s)) *
        (∫⁻ ω, ENNReal.ofReal (sSup ((L · ω) '' Icc 0 s)) ∂P) = ⊤ := fun s hs ↦ by
      have hmono : ∫⁻ ω, ENNReal.ofReal (sSup ((L · ω) '' Icc 0 s)) ∂P = ⊤ :=
        top_unique (heq ▸ lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal
          (isCadlag_sSup_mono h.isLevyProcess ht hs.le ω))
      rw [hmono, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    have hI : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * s)) *
        (∫⁻ ω, ENNReal.ofReal (sSup ((L · ω) '' Icc 0 s)) ∂P) = ⊤ := by
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ _s in Ioi t, (⊤ : ℝ≥0∞) := by
            rw [setLIntegral_const, Real.volume_Ioi, ENNReal.top_mul_top]
        _ = ∫⁻ s in Ioi t, ENNReal.ofReal (q * Real.exp (-q * s)) *
              (∫⁻ ω, ENNReal.ofReal (sSup ((L · ω) '' Icc 0 s)) ∂P) :=
            (setLIntegral_congr_fun measurableSet_Ioi hge).symm
        _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi ht)
    rw [lintegral_exp_neg_sSup_eq h hq hθ hψθ] at hI
    exact ENNReal.ofReal_ne_top hI
  exact (lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal
    (isCadlag_sSup_nonneg h.isLevyProcess ht ω)).trans_lt hfin

/-- The expectation of the running supremum of a spectrally negative Lévy process at an independent
`Exp(q)` horizon equals `1 / θ`, where `ψ θ = q`. -/
theorem HasLaplaceExponent.integral_exp_neg_sSup_eq (h : HasLaplaceExponent P L ψ)
    {q θ : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) :
    ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P = 1 / θ := by
  have hP := h.isProbabilityMeasure
  have hlin := lintegral_exp_neg_sSup_eq h hq hθ hψθ
  have hmeas_t : Measurable (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, sSup ((L · ω) '' Icc 0 (max t 0)) ∂P) := by
    have hm := (ENNReal.measurable_ofReal.comp
      (measurable_sSup_uncurry h.isLevyProcess)).lintegral_prod_left' (μ := P)
    refine (by fun_prop : Measurable fun t : ℝ ↦ q * Real.exp (-q * t)).mul ?_
    convert hm.ennreal_toReal using 1; ext t; dsimp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (h.integrable_sSup_Icc hq hθ hψθ (le_max_right t 0))
      (ae_of_all _ fun ω ↦ isCadlag_sSup_nonneg h.isLevyProcess (le_max_right t 0) ω),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦
        isCadlag_sSup_nonneg h.isLevyProcess (le_max_right t 0) ω)]
  have hrew : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * t)) *
      (∫⁻ ω, ENNReal.ofReal (sSup ((L · ω) '' Icc 0 t)) ∂P) =
      ENNReal.ofReal (q * Real.exp (-q * t) * ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P) := fun t ht ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_sSup_Icc hq hθ hψθ ht.le)
      (ae_of_all _ fun ω ↦ isCadlag_sSup_nonneg h.isLevyProcess ht.le ω),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hrew] at hlin
  have hint : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, sSup ((L · ω) '' Icc 0 t) ∂P) (Ioi 0) volume := by
    refine ⟨hmeas_t.aestronglyMeasurable.congr ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; simp [max_eq_left ht.le]
    · rw [HasFiniteIntegral]
      exact (setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ Real.eNorm_eq_ofReal
        (mul_nonneg (by positivity) (integral_nonneg fun ω ↦
          isCadlag_sSup_nonneg h.isLevyProcess ht.le ω))).trans_lt (hlin ▸ ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (by positivity) (integral_nonneg fun ω ↦
      isCadlag_sSup_nonneg h.isLevyProcess ht.le ω))] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦
      isCadlag_sSup_nonneg h.isLevyProcess ht.le ω)) (by positivity)).mp hlin

/-- Exponential moment (`lintegral`) of the running supremum of a spectrally negative Lévy process
at an independent `Exp(q)` horizon: for `ψ θ = q > 0` and `0 ≤ w < θ`, the value is `θ / (θ - w)`.
-/
theorem HasLaplaceExponent.lintegral_exp_neg_exp_mul_sSup_eq (h : HasLaplaceExponent P L ψ)
    {q θ w : ℝ} (hq : 0 < q) (hθ : 0 < θ) (hψθ : ψ θ = q) (hw0 : 0 ≤ w) (hwθ : w < θ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * t)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (w * sSup ((L · ω) '' Icc 0 t))) ∂P) =
      ENNReal.ofReal (θ / (θ - w)) := by
  have hP := h.isProbabilityMeasure
  let M (t : ℝ) (ω : Ω) : ℝ := sSup ((L · ω) '' Icc 0 t)
  let F (t : ℝ) (ω : Ω) (a : ℝ) : ℝ≥0∞ :=
    ({p : (Ω × ℝ) × ℝ | p.2 < M (max p.1.2 0) p.1.1}).indicator
      (fun p ↦ ENNReal.ofReal (q * Real.exp (-q * p.1.2) * (w * Real.exp (w * p.2)))) ((ω, t), a)
  have hF_meas : Measurable (fun p : (Ω × ℝ) × ℝ ↦ F p.1.2 p.1.1 p.2) :=
    (ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_snd.comp measurable_fst)))).mul
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_snd))))).indicator
      (measurableSet_lt measurable_snd ((measurable_sSup_uncurry h.isLevyProcess).comp
        measurable_fst))
  have hexp_rep (x : ℝ) (hx : 0 ≤ x) :
      ENNReal.ofReal (Real.exp (w * x)) =
        1 + ∫⁻ a in Ioo 0 x, ENNReal.ofReal (w * Real.exp (w * a)) := by
    have hint : IntegrableOn (fun a : ℝ ↦ w * Real.exp (w * a)) (Ioo 0 x) volume :=
      (by fun_prop : ContinuousOn (fun a : ℝ ↦ w * Real.exp (w * a)) (Icc 0 x)).integrableOn_Icc
        |>.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx]
    have hftc : ∫ a in (0 : ℝ)..x, w * Real.exp (w * a) = Real.exp (w * x) - 1 := by
      have hd : ∀ a ∈ uIcc 0 x,
          HasDerivAt (fun s : ℝ ↦ Real.exp (w * s)) (w * Real.exp (w * a)) a := fun a _ ↦ by
        simpa [mul_comm] using ((hasDerivAt_id a).const_mul w).exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun a : ℝ ↦ w * Real.exp (w * a)).intervalIntegrable 0 x)]; simp
    rw [hftc, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hw0 hx))), add_sub_cancel]
  have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * t)) *
      (∫⁻ ω, ENNReal.ofReal (Real.exp (w * M t ω)) ∂P) =
      ENNReal.ofReal (q * Real.exp (-q * t)) + ∫⁻ ω, (∫⁻ a in Ioi (0 : ℝ), F t ω a) ∂P :=
    fun t ht ↦ by
    have hm : Measurable (fun ω ↦ ENNReal.ofReal (Real.exp (w * M t ω))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (h.isLevyProcess.measurable_sSup_Icc ht.le)))
    rw [← lintegral_const_mul _ hm]
    have hpt (ω : Ω) :
        ENNReal.ofReal (q * Real.exp (-q * t)) * ENNReal.ofReal (Real.exp (w * M t ω)) =
        ENNReal.ofReal (q * Real.exp (-q * t)) + ∫⁻ a in Ioi (0 : ℝ), F t ω a := by
      rw [hexp_rep (M t ω) (isCadlag_sSup_nonneg h.isLevyProcess ht.le ω), mul_add, mul_one]
      congr 1
      have hset : {a : ℝ | a < M (max t 0) ω} ∩ Ioi 0 = Ioo 0 (M t ω) := by
        ext a; simp [max_eq_left ht.le, and_comm]
      have hI : MeasurableSet {a : ℝ | a < M (max t 0) ω} :=
        measurableSet_lt measurable_id measurable_const
      rw [show (fun a ↦ F t ω a) = {a : ℝ | a < M (max t 0) ω}.indicator
          (fun a ↦ ENNReal.ofReal (q * Real.exp (-q * t) * (w * Real.exp (w * a)))) by
            ext a; by_cases ha : a < M (max t 0) ω <;> simp [F, ha],
        lintegral_indicator hI, Measure.restrict_restrict hI, hset,
        ← lintegral_const_mul _ (by fun_prop)]
      exact setLIntegral_congr_fun measurableSet_Ioo fun a _ ↦
        (ENNReal.ofReal_mul (by positivity)).symm
    simp_rw [hpt]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_add_left (by fun_prop)]
  have hpart1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * t)) = 1 := by
    have hint := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
      integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) 0]
    simp [mul_inv_cancel₀ hq.ne']
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hm2 : Measurable (fun p : Ω × ℝ ↦ ∫⁻ a in Ioi (0 : ℝ), F p.2 p.1 a) :=
    hF_meas.lintegral_prod_right'
  have hstep2 : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω, (∫⁻ a in Ioi (0 : ℝ), F t ω a) ∂P =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ p : Ω × ℝ, F p.2 p.1 a ∂(P.prod μ) := by
    rw [← lintegral_lintegral_swap (μ := P.prod μ) (ν := μ)
        (f := fun p a ↦ F p.2 p.1 a) hF_meas.aemeasurable,
      lintegral_prod _ hm2.aemeasurable,
      lintegral_lintegral_swap (μ := P) (ν := μ)
        (f := fun ω t ↦ ∫⁻ a in Ioi (0 : ℝ), F t ω a) hm2.aemeasurable]
  have hinner_a : ∀ a ∈ Ioi (0 : ℝ), ∫⁻ p : Ω × ℝ, F p.2 p.1 a ∂(P.prod μ) =
      ENNReal.ofReal (w * Real.exp (-(θ - w) * a)) := fun a ha ↦ by
    have hFa : Measurable (fun p : Ω × ℝ ↦ F p.2 p.1 a) :=
      hF_meas.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hFa.aemeasurable,
      lintegral_lintegral_swap (μ := P) (ν := μ) (f := fun ω t ↦ F t ω a) hFa.aemeasurable]
    have hinner_t : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ ω, F t ω a ∂P = ENNReal.ofReal (w * Real.exp (w * a)) *
        ENNReal.ofReal (q * Real.exp (-q * t) * P.real {ω | a < M t ω}) := fun t ht ↦ by
      have hA : MeasurableSet {ω | a < M t ω} :=
        measurableSet_lt measurable_const (h.isLevyProcess.measurable_sSup_Icc ht.le)
      rw [show (fun ω ↦ F t ω a) = {ω | a < M t ω}.indicator
          (fun _ ↦ ENNReal.ofReal (q * Real.exp (-q * t) * (w * Real.exp (w * a)))) by
            ext ω; by_cases hω : a < M t ω <;> simp [F, max_eq_left ht.le, hω],
        lintegral_indicator hA, setLIntegral_const,
        ENNReal.ofReal_mul (mul_nonneg hq.le (Real.exp_nonneg _)),
        ENNReal.ofReal_mul (mul_nonneg hq.le (Real.exp_nonneg _)),
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]; ring
    have hae_m : AEMeasurable (fun t : ℝ ↦
        ENNReal.ofReal (q * Real.exp (-q * t) * P.real {ω | a < M t ω})) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (integrableOn_exp_neg_prob_sSup_gt h.isLevyProcess hq a).aestronglyMeasurable.aemeasurable
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t, lintegral_const_mul'' _ hae_m,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_prob_sSup_gt h.isLevyProcess hq a)
        (ae_of_all _ fun _ ↦ by positivity),
      h.integral_exp_neg_prob_sSup_gt_eq hq hθ hψθ ha, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hθw : 0 < θ - w := sub_pos.mpr hwθ
  rw [hpart1, hstep2, setLIntegral_congr_fun measurableSet_Ioi hinner_a,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_mul_Ioi (show -(θ - w) < 0 by linarith) 0).const_mul w)
      (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, integral_exp_mul_Ioi (show -(θ - w) < 0 by linarith) 0,
    mul_zero, Real.exp_zero, neg_div_neg_eq, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (by positivity)]
  congr 1; field_simp [hθw.ne']; ring

end FirstPassage

/-! ### Non-Vacuity Witnesses -/

section Witness

/-- Concrete nontrivial witness: deterministic positive linear drift `L(t) = c * t` (`c > 0`) on
`(Bool, Measure.dirac true)` is a spectrally negative Lévy process with Laplace exponent
`ψ(w) = c * w`. -/
theorem hasLaplaceExponent_linearDrift_witness {c : ℝ} :
    HasLaplaceExponent (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c) (fun w ↦ w * c) := by
  have hL : IsLevyProcess (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t * c) := by
    simpa [smul_eq_mul] using isLevyProcess_mul_const (P := Measure.dirac true) c
  refine ⟨⟨hL, fun ω ↦ ⟨hL.isCadlag ω, fun t ht ↦ ?_⟩⟩, fun t _ w _ ↦ ?_⟩
  · exact (pathLeftLim_eq_of_continuousAt ht
      (continuous_id.mul continuous_const).continuousAt).ge
  · exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]; congr 1; ring⟩

/-- Negative non-tautology witness on `(Bool, Measure.dirac true)`: unit linear drift does not have
zero Laplace exponent. -/
theorem not_hasLaplaceExponent_witness :
    ¬ HasLaplaceExponent (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ t) (fun _ ↦ 0) := by
  intro h
  have h1 := h.integral_exp_eq zero_le_one zero_le_one
  simp only [one_mul, integral_const, probReal_univ, one_smul, mul_zero, Real.exp_zero] at h1
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne' h1

/-- Negative non-tautology witness on `(Bool, Measure.dirac true)`: negated unit linear drift does
not have zero negative Laplace exponent. -/
theorem not_hasNegLaplaceExponent_witness :
    ¬ HasNegLaplaceExponent (Measure.dirac true) (fun (t : ℝ) (_ : Bool) ↦ -t) (fun _ ↦ 0) := by
  rw [hasNegLaplaceExponent_iff_hasLaplaceExponent_neg]
  simpa only [neg_neg] using not_hasLaplaceExponent_witness

end Witness

end ProbabilityTheory
