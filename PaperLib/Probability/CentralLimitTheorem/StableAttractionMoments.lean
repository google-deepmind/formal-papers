module

public import PaperLib.Probability.CentralLimitTheorem.StablePolarBridge

import PaperLib.Probability.CentralLimitTheorem.TruncatedExpansion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Distributions.Stable.LevyKhintchine
import TauCeti.Probability.Distributions.Stable.SmallJump.Basic

/-!
# One-Sided Stable Lévy Scaling and Unshifted Truncated Drift Limits

Develops the one-sided stable Lévy scaling identity, small-jump ($\alpha < 1$) and large-jump
($\alpha > 1$) evaluations of the indicator-truncation drift coefficient
$\kappa_\alpha^{\mathrm{ind}}$, and unshifted truncated drift convergence for the multivariate
$\alpha$-stable domain of attraction ($\alpha \in (0, 2)$) on a finite-dimensional real inner
product space $E$:

1. **One-sided stable Lévy scaling and drift identities**
   (`ProbabilityTheory.integral_comp_mul_stableLevyMeasure`,
   `ProbabilityTheory.stableIndDriftCoeff_eq_setIntegral_le`,
   `ProbabilityTheory.stableIndDriftCoeff_eq_neg_setIntegral_gt`): explicit small-jump
   ($\alpha < 1$) and large-jump ($\alpha > 1$) evaluations of $\kappa_\alpha^{\mathrm{ind}}$.
2. **Unshifted truncated drift limits**
   (`ProbabilityTheory.tendsto_truncatedDrift_unshifted_lt_one`,
   `ProbabilityTheory.tendsto_truncatedDrift_unshifted_one_lt`): convergence of unshifted truncated
   drifts under `HasMultivariateStableTail μ α Γ` for $\alpha \in (0, 1)$ and for integrable
   mean-zero laws when $\alpha \in (1, 2)$.

## Main declarations

* `ProbabilityTheory.integral_comp_mul_stableLevyMeasure`,
  `ProbabilityTheory.stableIndDriftCoeff_eq_setIntegral_le`,
  `ProbabilityTheory.stableIndDriftCoeff_eq_neg_setIntegral_gt`.
* `ProbabilityTheory.tendsto_truncatedDrift_unshifted_lt_one`,
  `ProbabilityTheory.tendsto_truncatedDrift_unshifted_one_lt`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev scaledIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (α : ℝ) (n : ℕ) : E → Euc (Module.finrank ℝ E) :=
  (stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·)

private lemma measurable_scaledIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (α : ℝ) (n : ℕ) :
    Measurable (scaledIsoMap (E := E) α n) :=
  (stdOrthonormalBasis ℝ E).repr.continuous.measurable.comp
    (continuous_const.smul continuous_id).measurable

private abbrev scaledIsoMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (μ : Measure E) (α : ℝ) (n : ℕ) :
    Measure (Euc (Module.finrank ℝ E)) :=
  μ.map (scaledIsoMap (E := E) α n)

private lemma isProbabilityMeasure_scaledIsoMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (α : ℝ) (n : ℕ) :
    IsProbabilityMeasure (scaledIsoMeasure μ α n) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr inferInstance

private lemma abs_apply_le_norm {d : ℕ} (z : Euc d) (i : Fin d) : |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma frontier_norm_annulus_subset {d : ℕ} (a b : ℝ) :
    frontier {z : Euc d | a ≤ ‖z‖ ∧ ‖z‖ < b} ⊆
      {z : Euc d | ‖z‖ = a} ∪ {z : Euc d | ‖z‖ = b} := by
  intro z hz
  have hsub_cl : {w : Euc d | a ≤ ‖w‖ ∧ ‖w‖ < b} ⊆ {w : Euc d | a ≤ ‖w‖ ∧ ‖w‖ ≤ b} :=
    fun _ hw ↦ ⟨hw.1, hw.2.le⟩
  have hcl : a ≤ ‖z‖ ∧ ‖z‖ ≤ b :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).closure_subset_iff.mpr hsub_cl hz.1
  have hsub_int : {w : Euc d | a < ‖w‖ ∧ ‖w‖ < b} ⊆ {w : Euc d | a ≤ ‖w‖ ∧ ‖w‖ < b} :=
    fun _ hw ↦ ⟨hw.1.le, hw.2⟩
  have hint : ¬ (a < ‖z‖ ∧ ‖z‖ < b) := fun h ↦ hz.2 (interior_mono hsub_int
    (((isOpen_lt (continuous_const : Continuous fun _ : Euc d ↦ a) continuous_norm).inter
      (isOpen_lt continuous_norm
        (continuous_const : Continuous fun _ : Euc d ↦ b))).interior_eq.symm ▸ h))
  rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  rcases hcl.1.eq_or_lt with hza | hza
  · exact Or.inl hza.symm
  · exact Or.inr (le_antisymm hcl.2 (not_lt.mp fun hzb ↦ hint ⟨hza, hzb⟩))

private def clampCoord (d : ℕ) (i : Fin d) (R : ℝ) (hR : 0 ≤ R) :
    BoundedContinuousFunction (Euc d) ℝ where
  toFun z := max (-R) (min R (z i))
  continuous_toFun := continuous_const.max
    (continuous_const.min (EuclideanSpace.proj i : Euc d →L[ℝ] ℝ).continuous)
  map_bounded' := ⟨2 * R, fun x y ↦ by
    rw [Real.dist_eq]
    have hx : |max (-R) (min R (x i))| ≤ R :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hy : |max (-R) (min R (y i))| ≤ R :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    linarith [abs_sub (max (-R) (min R (x i))) (max (-R) (min R (y i)))]⟩

private lemma clampCoord_apply_of_norm_le {d : ℕ} (i : Fin d) {R : ℝ} (hR : 0 ≤ R)
    {z : Euc d} (hz : ‖z‖ ≤ R) : clampCoord d i R hR z = z i := by
  have hzi : |z i| ≤ R := (abs_apply_le_norm z i).trans hz
  obtain ⟨hlo, hhi⟩ := abs_le.mp hzi
  change max (-R) (min R (z i)) = z i
  rw [min_eq_right hhi, max_eq_right hlo]

/-! ### Stable Lévy scaling, drift identities, and unshifted drift limits -/

section UncenteredDrift

private lemma stableLevyDensity_mul_pos {α β c : ℝ} (hα : α ∈ Set.Ioo 0 2) (hβ : |β| ≤ 1)
    (hc : 0 < c) (r : ℝ) :
    TauCeti.Probability.stableLevyDensity α β r =
      c ^ (α + 1) * TauCeti.Probability.stableLevyDensity α β (c * r) := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hcr : c * r ≠ 0 := mul_ne_zero hc.ne' hr
    have hpos_iff : (0 < c * r) ↔ (0 < r) := by
      constructor <;> intro h
      · exact pos_of_mul_pos_right h hc.le
      · exact mul_pos hc h
    rw [TauCeti.Probability.stableLevyDensity_of_ne_zero hα hβ hr,
      TauCeti.Probability.stableLevyDensity_of_ne_zero hα hβ hcr,
      abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg r),
      Real.rpow_neg hc.le, if_congr hpos_iff rfl rfl]
    have hpow : c ^ (α + 1) * (c ^ (α + 1))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne'
    calc Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi *
          (if 0 < r then 1 + β else 1 - β) * |r| ^ (-(α + 1))
        = (c ^ (α + 1) * (c ^ (α + 1))⁻¹) *
            (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi *
              (if 0 < r then 1 + β else 1 - β) * |r| ^ (-(α + 1))) := by rw [hpow, one_mul]
      _ = c ^ (α + 1) * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi *
            (if 0 < r then 1 + β else 1 - β) * ((c ^ (α + 1))⁻¹ * |r| ^ (-(α + 1)))) := by ring

/-- Scaling identity for integrals against `TauCeti.Probability.stableLevyMeasure α β`: for
`c > 0` and any `stableLevyMeasure α β`-integrable function `g`,
`∫ r, g (c * r) ∂(stableLevyMeasure α β) = (c ^ α) • ∫ r, g r ∂(stableLevyMeasure α β)`. -/
theorem integral_comp_mul_stableLevyMeasure {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α β c : ℝ} (hα : α ∈ Set.Ioo 0 2) (hβ : |β| ≤ 1) (hc : 0 < c)
    {g : ℝ → F} (hg : Integrable g (TauCeti.Probability.stableLevyMeasure α β)) :
    ∫ r : ℝ, g (c * r) ∂(TauCeti.Probability.stableLevyMeasure α β) =
      (c ^ α) • ∫ r : ℝ, g r ∂(TauCeti.Probability.stableLevyMeasure α β) := by
  let h : ℝ → F := fun r ↦ TauCeti.Probability.stableLevyDensity α β r • g r
  have hh_int : Integrable h :=
    (TauCeti.Probability.integrable_stableLevyDensity_smul_iff α β).mp hg
  have hcomp_eq : (fun r : ℝ ↦ TauCeti.Probability.stableLevyDensity α β r • g (c * r)) =
      fun r : ℝ ↦ c ^ (α + 1) • h (c * r) := by
    ext r
    dsimp only [h]
    rw [stableLevyDensity_mul_pos hα hβ hc r, smul_smul]
  have hd := TauCeti.Probability.measurable_stableLevyDensity_apply α β
  rw [TauCeti.Probability.stableLevyMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (TauCeti.Probability.stableLevyDensity_nonneg _ _ _)]
  rw [hcomp_eq, integral_smul, Measure.integral_comp_mul_left h c, abs_inv, abs_of_pos hc,
    smul_smul]
  congr 1
  rw [← Real.rpow_neg_one c, ← Real.rpow_add hc, show α + 1 + -1 = α by ring]

private lemma integrableOn_abs_ge_one_stableLevyMeasure {α : ℝ} (hα : α ∈ Set.Ioo 1 2) :
    IntegrableOn (fun r : ℝ ↦ |r|) {r : ℝ | 1 < |r|}
      (TauCeti.Probability.stableLevyMeasure α 1) := by
  rw [← integrable_indicator_iff (isOpen_lt continuous_const continuous_abs).measurableSet,
    TauCeti.Probability.integrable_stableLevyDensity_smul_iff]
  have hm : AEStronglyMeasurable (fun r : ℝ ↦ TauCeti.Probability.stableLevyDensity α 1 r •
      {r : ℝ | 1 < |r|}.indicator (fun r ↦ |r|) r) volume :=
    ((TauCeti.Probability.measurable_stableLevyDensity_apply α 1).aestronglyMeasurable.smul
      (continuous_abs.measurable.indicator
        (isOpen_lt continuous_const continuous_abs).measurableSet).aestronglyMeasurable)
  let C : ℝ := 2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi)
  have hIoi : Integrable ((Set.Ioi (1 : ℝ)).indicator fun r : ℝ ↦ C * r ^ (-α)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_rpow_of_lt (by linarith [hα.1] : -α < -1) zero_lt_one).const_mul C)
  refine hIoi.mono' hm (ae_of_all _ fun r ↦ ?_)
  by_cases hr1 : 1 < r
  · have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hrmem : r ∈ {r : ℝ | 1 < |r|} := by
      change 1 < |r|; rwa [abs_of_pos hr_pos]
    have hpow : r ^ (-(α + 1)) * r = r ^ (-α) := by
      calc r ^ (-(α + 1)) * r = r ^ (-(α + 1)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (-(α + 1) + 1) := (Real.rpow_add hr_pos _ _).symm
        _ = r ^ (-α) := by ring_nf
    have hsin : 0 ≤ Real.sin (Real.pi * α / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi
        (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hα.1])) zero_le_two)
        (by nlinarith [hα.2, Real.pi_pos])
    have hgam : 0 ≤ Real.Gamma (1 + α) := Real.Gamma_nonneg_of_nonneg (by linarith [hα.1])
    have hCnn : 0 ≤ C := by dsimp [C]; positivity
    rw [Set.indicator_of_mem hrmem, Set.indicator_of_mem (Set.mem_Ioi.mpr hr1), smul_eq_mul,
      TauCeti.Probability.stableLevyDensity_of_ne_zero ⟨by linarith [hα.1], hα.2⟩
        (by norm_num) hr_pos.ne',
      ite_eq_left_iff.mpr (fun h ↦ (h hr_pos).elim), abs_of_pos hr_pos,
      Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by
      calc Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi * (1 + 1) * r ^ (-(α + 1)) * r
          = C * (r ^ (-(α + 1)) * r) := by dsimp [C]; ring
        _ = C * r ^ (-α) := by rw [hpow])
  · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hr1)]
    rcases le_or_gt r 0 with hr0 | hr_pos
    · by_cases hr_zero : r = 0
      · subst hr_zero; simp
      · rw [TauCeti.Probability.stableLevyDensity_of_ne_zero ⟨by linarith [hα.1], hα.2⟩
            (by norm_num) hr_zero,
          ite_eq_right_iff.mpr (fun h ↦ (h.not_ge hr0).elim), sub_self, mul_zero, zero_mul,
          zero_smul, norm_zero]
    · have hrnot : r ∉ {r : ℝ | 1 < |r|} := fun h ↦ by
        change 1 < |r| at h; rw [abs_of_pos hr_pos] at h; linarith
      simp [Set.indicator_of_notMem hrnot]

private lemma integrable_cexp_sub_one_lt_one {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (t : ℝ) :
    Integrable (fun r : ℝ ↦ Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1)
      (TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  have hm : Measurable (fun r : ℝ ↦ Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).sub
      continuous_const |>.measurable
  have hb : IntegrableOn (fun r : ℝ ↦ Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1)
      (Metric.ball 0 1) ν₁ := by
    refine ((TauCeti.Probability.integrableOn_abs_rpow_stableLevyMeasure (β := 1) (q := 1)
      hα.2 1).const_mul |t|).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with r _
    have hbd := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * r)
    simpa [Real.rpow_one, Real.norm_eq_abs, abs_mul] using hbd
  have hsub : (Metric.ball (0 : ℝ) 1)ᶜ ⊆ {r : ℝ | (1 / 2 : ℝ) < |r|} := fun r hr ↦ by
    have h1 : 1 ≤ |r| := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hr)
    change (1 / 2 : ℝ) < |r|; linarith
  have _ : IsFiniteMeasure (ν₁.restrict (Metric.ball (0 : ℝ) 1)ᶜ) :=
    ⟨lt_of_le_of_lt (by simpa [Measure.restrict_apply_univ] using measure_mono hsub)
      (TauCeti.Probability.isFiniteMeasure_stableLevyMeasure_restrict_abs_gt
        (α := α) (β := 1) (by norm_num)).measure_univ_lt_top⟩
  have hc : IntegrableOn (fun r : ℝ ↦ Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1)
      (Metric.ball 0 1)ᶜ ν₁ :=
    (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun r ↦ by
      calc ‖Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1‖
            ≤ ‖Complex.exp (Complex.I * ((t * r : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
            rw [Complex.ofReal_mul,
              show Complex.I * ((t : ℂ) * (r : ℂ)) = ((t * r : ℝ) : ℂ) * Complex.I
                by push_cast; ring, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
  exact hb.union hc

private lemma integrable_cexp_sub_one_sub_linear_one_lt {α : ℝ} (hα : α ∈ Set.Ioo 1 2) (t : ℝ) :
    Integrable (fun r : ℝ ↦
        Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1 - Complex.I * ((t * r : ℝ) : ℂ))
      (TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  let f : ℝ → ℂ := fun r ↦
    Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1 - Complex.I * ((t * r : ℝ) : ℂ)
  have hm : Measurable f :=
    ((Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).sub
      continuous_const |>.sub (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).measurable
  have hb : IntegrableOn f (Metric.ball 0 1) ν₁ := by
    refine ((TauCeti.Probability.integrableOn_sq_stableLevyMeasure α 1 1).const_mul
        (t ^ 2 / 2)).mono' hm.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    have hbd := norm_cexp_I_mul_sub_one_sub_linear_le (t * r)
    simpa [f, mul_pow, mul_div_assoc] using hbd.trans_eq (by ring)
  have hcomp_eq : (Metric.ball (0 : ℝ) 1)ᶜ = {r : ℝ | 1 ≤ |r|} := by
    ext r; simp [Metric.mem_ball, dist_zero_right]
  have hnull_eq : ν₁ {r : ℝ | |r| = 1} = 0 := by
    have hsub : {r : ℝ | |r| = 1} ⊆ ({-1, 1} : Set ℝ) := fun r hr ↦ by
      rcases abs_eq zero_le_one |>.mp hr with rfl | rfl <;> simp
    have hvol : (volume : Measure ℝ) {-1, 1} = 0 := by
      rw [show ({-1, 1} : Set ℝ) = {-1} ∪ {1} from rfl,
        measure_union_null (measure_singleton _) (measure_singleton _)]
    dsimp only [ν₁]
    rw [TauCeti.Probability.stableLevyMeasure_def]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _ (measure_mono_null hsub hvol)
  have hgt_int : IntegrableOn (fun r : ℝ ↦ 2 + |t| * |r|) {r : ℝ | 1 < |r|} ν₁ := by
    have hfin := TauCeti.Probability.isFiniteMeasure_stableLevyMeasure_restrict_abs_gt
      (α := α) (β := 1) zero_lt_one
    have hs : ν₁ {r : ℝ | 1 < |r|} < ⊤ := by
      simpa [ν₁, Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
    exact IntegrableOn.add (integrableOn_const (C := (2 : ℝ)) (hs := hs.ne))
      ((integrableOn_abs_ge_one_stableLevyMeasure hα).const_mul |t|)
  have hc_gt : IntegrableOn f {r : ℝ | 1 < |r|} ν₁ := by
    refine hgt_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    dsimp only [f]
    calc ‖Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1 - Complex.I * ((t * r : ℝ) : ℂ)‖
          ≤ ‖Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1‖ +
              ‖Complex.I * ((t * r : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp (Complex.I * ((t * r : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖) +
            ‖Complex.I * ((t * r : ℝ) : ℂ)‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ = 2 + |t| * |r| := by
            rw [show Complex.I * ((t * r : ℝ) : ℂ) = ((t * r : ℝ) : ℂ) * Complex.I by ring,
              Complex.norm_exp_ofReal_mul_I, norm_one, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_mul]
            norm_num
  have hc : IntegrableOn f (Metric.ball 0 1)ᶜ ν₁ := by
    have hae : ({r : ℝ | 1 < |r|} : Set ℝ) =ᵐ[ν₁] (Metric.ball (0 : ℝ) 1)ᶜ := by
      rw [hcomp_eq]
      refine ae_iff.mpr (measure_mono_null (fun r hr ↦ ?_) hnull_eq)
      simp only [Set.mem_ofPred_eq] at hr ⊢
      by_contra hne
      rcases lt_trichotomy 1 |r| with h1 | h1 | h1
      · exact hr ⟨fun _ ↦ h1.le, fun _ ↦ h1⟩
      · exact hne h1.symm
      · exact hr ⟨fun h ↦ (h1.not_gt h).elim, fun h ↦ (h1.not_ge h).elim⟩
    exact hc_gt.congr_set_ae hae.symm
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
  exact hb.union hc

private lemma infDivExponent_real_dirac_eq {α : ℝ} (hα1 : α ≠ 1) (t : ℝ) :
    let hΓ : IsAmbientSpectralMeasure (Measure.dirac (1 : ℝ)) :=
      isAmbientSpectralMeasure_dirac (by simp)
    let iso := (stdOrthonormalBasis ℝ ℝ).repr
    let κ : ℝ := Real.tan (Real.pi * α / 2) +
      ∫ r : ℝ, ((if |r| ≤ 1 then r else 0) - Real.sin r)
        ∂(TauCeti.Probability.stableLevyMeasure α 1)
    infDivExponent (stableInfDivChar α (Measure.dirac 1) hΓ) (iso t) =
      Complex.I * ((t * κ : ℝ) : ℂ) +
        ∫ r : ℝ, (Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1 -
            Complex.I * ((t * r : ℝ) : ℂ) * (if |r| ≤ 1 then (1 : ℂ) else 0))
          ∂(TauCeti.Probability.stableLevyMeasure α 1) := by
  intro hΓ iso κ
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  let c := stableInfDivChar α (Measure.dirac (1 : ℝ)) hΓ
  let g : ℝ → Euc (Module.finrank ℝ ℝ) := fun r ↦ iso (r • (1 : ℝ))
  have hg : Continuous g := iso.continuous.comp (continuous_id.smul continuous_const)
  have hradial : radialLevyMeasure α (Measure.dirac (1 : ℝ)) = ν₁.map g := by
    have hdir : ∀ᵐ p : ℝ × ℝ ∂(ν₁.prod (Measure.dirac (1 : ℝ))), p.2 = 1 := by
      rw [ae_iff, show {p : ℝ × ℝ | ¬ p.2 = 1} = Set.univ ×ˢ ({1}ᶜ : Set ℝ) from by ext p; simp]
      rw [Measure.prod_prod, show (Measure.dirac (1 : ℝ)) ({1}ᶜ) = 0 by simp, mul_zero]
    have hae : (fun p : ℝ × ℝ ↦ iso (p.1 • p.2)) =ᵐ[ν₁.prod (Measure.dirac (1 : ℝ))]
        fun p ↦ g p.1 := by
      filter_upwards [hdir] with p hp
      simp [g, hp]
    have hmap_fst : ((ν₁.prod (Measure.dirac (1 : ℝ))).map Prod.fst) = ν₁ := by
      simp [Measure.map_fst_prod]
    rw [radialLevyMeasure_def, Measure.map_congr hae,
      show (fun p : ℝ × ℝ ↦ g p.1) = g ∘ Prod.fst from rfl,
      ← Measure.map_map hg.measurable measurable_fst, hmap_fst]
  have hker_int : Integrable (fun z : Euc (Module.finrank ℝ ℝ) ↦
      Complex.exp (Complex.I * (⟪iso t, z⟫ : ℂ)) - 1 -
        Complex.I * (⟪iso t, z⟫ : ℂ) * (if ‖z‖ ≤ 1 then (1 : ℂ) else 0)) c.levyMeasure := by
    have htrunc : Integrable (fun z : Euc (Module.finrank ℝ ℝ) ↦
        ((if ‖z‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖z‖ ^ 2)) • z) c.levyMeasure := by
      have hm1 : Measurable fun z : Euc (Module.finrank ℝ ℝ) ↦ if ‖z‖ ≤ 1 then (1 : ℝ) else 0 :=
        Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
          measurable_const measurable_const
      have hm2 : Measurable fun z : Euc (Module.finrank ℝ ℝ) ↦ 1 / (1 + ‖z‖ ^ 2) :=
        (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
          fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne').measurable
      refine c.isLevyMeasure.integrable_min_one_norm_sq.mono'
        ((hm1.sub hm2).smul measurable_id).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
      rw [norm_smul, Real.norm_eq_abs]; by_cases hz : ‖z‖ ≤ 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hz).elim), min_eq_right (by nlinarith [norm_nonneg z]),
          show 1 - 1 / (1 + ‖z‖ ^ 2) = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) by field_simp [hden.ne']; ring,
          abs_of_nonneg (by positivity)]
        exact (mul_le_mul (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖z‖]))
          hz (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
      · have hlt : 1 < ‖z‖ := not_le.mp hz
        rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), zero_sub, abs_neg,
          abs_of_pos (by positivity), min_eq_left (by nlinarith), one_div, inv_mul_eq_div,
          div_le_one hden]; nlinarith [sq_nonneg (‖z‖ - 1)]
    have h2 : Integrable (fun z : Euc (Module.finrank ℝ ℝ) ↦
        Complex.I * (((((if ‖z‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖z‖ ^ 2)) *
          ⟪iso t, z⟫ : ℝ) : ℂ))) c.levyMeasure := by
      have hinner : Integrable (fun z : Euc (Module.finrank ℝ ℝ) ↦
          ((if ‖z‖ ≤ 1 then (1 : ℝ) else 0) - 1 / (1 + ‖z‖ ^ 2)) * ⟪iso t, z⟫) c.levyMeasure := by
        simpa [innerSL_apply_apply, real_inner_smul_right] using
          (innerSL ℝ (E := Euc (Module.finrank ℝ ℝ)) (iso t)).integrable_comp htrunc
      exact hinner.ofReal.const_mul Complex.I
    convert (integrable_levyKhintchineKernel c.isLevyMeasure (iso t)).sub h2 using 1
    ext z; dsimp only [Pi.sub_apply]
    rw [levyKhintchineKernel_def, real_inner_comm z (iso t), mul_comm Complex.I (⟪z, iso t⟫ : ℂ)]
    split_ifs <;> simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_zero] <;> ring
  rw [infDivExponent_def]
  have hcov0 : ((iso t).ofLp ⬝ᵥ c.cov.mulVec (iso t).ofLp) = 0 := by
    rw [stableInfDivChar_cov, Matrix.zero_mulVec, dotProduct_zero]
  have hdrift0 : ⟪iso t, c.drift⟫_ℝ = t * κ := by
    rw [stableInfDivChar_drift, integral_dirac, iso.inner_map_map, real_inner_smul_right,
      RCLike.inner_apply, conj_trivial, one_mul, mul_comm]
    simp [κ, hα1]
  have hlevy_eq : c.levyMeasure = ν₁.map g := by
    rw [stableInfDivChar_levyMeasure, hradial]
  rw [hcov0, Complex.ofReal_zero, mul_zero, sub_zero, hdrift0, hlevy_eq,
    integral_map hg.aemeasurable (hlevy_eq ▸ hker_int.aestronglyMeasurable)]
  refine congrArg (Complex.I * ((t * κ : ℝ) : ℂ) + ·) (integral_congr_ae (ae_of_all _ fun r ↦ ?_))
  have hir : ⟪iso t, g r⟫_ℝ = t * r := by
    change ⟪iso t, iso (r • (1 : ℝ))⟫_ℝ = t * r
    rw [iso.inner_map_map, smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnr : ‖g r‖ = |r| := by
    change ‖iso (r • (1 : ℝ))‖ = |r|
    rw [iso.norm_map, smul_eq_mul, mul_one, Real.norm_eq_abs]
  dsimp only
  rw [hir, hnr]

/-- For `α ∈ (0, 1)`, the indicator-truncation stable drift coefficient equals the small-jump
mean `∫_{|r| ≤ 1} r dν₁`. -/
theorem stableIndDriftCoeff_eq_setIntegral_le {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Real.tan (Real.pi * α / 2) +
        ∫ r : ℝ, ((if |r| ≤ 1 then r else 0) - Real.sin r)
          ∂(TauCeti.Probability.stableLevyMeasure α 1) =
      ∫ r in {r : ℝ | |r| ≤ 1}, r ∂(TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  have hα02 : α ∈ Set.Ioo 0 2 := ⟨hα.1, hα.2.trans one_lt_two⟩
  have hα1 : α ≠ 1 := hα.2.ne
  let Γ : Measure ℝ := Measure.dirac 1
  have hΓ : IsAmbientSpectralMeasure Γ := isAmbientSpectralMeasure_dirac (by simp)
  let iso := (stdOrthonormalBasis ℝ ℝ).repr
  let κ : ℝ := Real.tan (Real.pi * α / 2) +
    ∫ r : ℝ, ((if |r| ≤ 1 then r else 0) - Real.sin r) ∂ν₁
  have htrunc_int : Integrable (fun r : ℝ ↦ if |r| ≤ 1 then r else 0) ν₁ := by
    have hball : IntegrableOn (fun r : ℝ ↦ |r|) (Metric.ball 0 2) ν₁ := by
      simpa [Real.rpow_one] using
        TauCeti.Probability.integrableOn_abs_rpow_stableLevyMeasure (α := α) (β := 1) (q := 1)
          hα.2 2
    refine (hball.integrable_indicator measurableSet_ball).mono'
      (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    split_ifs with hr
    · have hb : r ∈ Metric.ball (0 : ℝ) 2 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
      rw [Set.indicator_of_mem hb, Real.norm_eq_abs]
    · rw [norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  let κ₁ : ℝ := ∫ r in {r : ℝ | |r| ≤ 1}, r ∂ν₁
  let D : ℝ := κ - κ₁
  have hψ : ∀ t : ℝ, infDivExponent (stableInfDivChar α Γ hΓ) (iso t) =
      Complex.I * ((t * D : ℝ) : ℂ) +
        ∫ r : ℝ, (Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1) ∂ν₁ := fun t ↦ by
    rw [infDivExponent_real_dirac_eq hα1 t]
    have hlin_int : Integrable (fun r : ℝ ↦
        Complex.I * ((t * r : ℝ) : ℂ) * (if |r| ≤ 1 then (1 : ℂ) else 0)) ν₁ := by
      have hre : Integrable (fun r : ℝ ↦ t * (if |r| ≤ 1 then r else 0)) ν₁ :=
        htrunc_int.const_mul t
      refine (Complex.ofRealCLM.integrable_comp hre |>.const_mul Complex.I).congr
        (ae_of_all _ fun r ↦ ?_)
      dsimp only [Function.comp_def, Complex.ofRealCLM_apply]
      split_ifs <;> simp [Complex.ofReal_mul]
    rw [integral_sub (integrable_cexp_sub_one_lt_one hα t) hlin_int]
    have hlin_val : ∫ r : ℝ, Complex.I * ((t * r : ℝ) : ℂ) * (if |r| ≤ 1 then (1 : ℂ) else 0) ∂ν₁ =
        Complex.I * ((t * κ₁ : ℝ) : ℂ) := by
      have heq : (fun r : ℝ ↦ Complex.I * ((t * r : ℝ) : ℂ) * (if |r| ≤ 1 then (1 : ℂ) else 0)) =
          fun r : ℝ ↦ Complex.I * ((t * (if |r| ≤ 1 then r else 0) : ℝ) : ℂ) := by
        ext r; split_ifs <;> simp [Complex.ofReal_mul]
      have hκ₁ : ∫ r : ℝ, (if |r| ≤ 1 then r else 0) ∂ν₁ = κ₁ := by
        rw [show (fun r : ℝ ↦ if |r| ≤ 1 then r else 0) =
            {r : ℝ | |r| ≤ 1}.indicator (fun r ↦ r) from by
          ext r; simp [Set.indicator_apply]]
        exact integral_indicator (measurableSet_le continuous_abs.measurable measurable_const)
      have hco : ∫ r : ℝ, ((t * (if |r| ≤ 1 then r else 0) : ℝ) : ℂ) ∂ν₁ =
          ((t * κ₁ : ℝ) : ℂ) := by
        have h1 := Complex.ofRealCLM.integral_comp_comm (htrunc_int.const_mul t)
        simp only [Complex.ofRealCLM_apply, integral_const_mul, hκ₁] at h1
        exact h1
      rw [heq, integral_const_mul, hco]
    rw [hlin_val]
    have hD : ((t * D : ℝ) : ℂ) = ((t * κ : ℝ) : ℂ) - ((t * κ₁ : ℝ) : ℂ) := by
      push_cast [D]; ring
    rw [hD]; ring
  have hscale_exp : infDivExponent (stableInfDivChar α Γ hΓ) (iso 2) =
      (((2 : ℝ) ^ α : ℝ) : ℂ) * infDivExponent (stableInfDivChar α Γ hΓ) (iso 1) := by
    have hpow2 : (((2 : ℝ) ^ α : ℝ) : ℂ) * infDivExponent (stableInfDivChar α Γ hΓ) (iso 1) =
        multivariateStableExponent α Γ ((2 : ℝ) • (1 : ℝ)) := by
      rw [infDivExponent_stableInfDivChar hα02 hΓ 1,
        ← multivariateStableExponent_smul_arg hα02.1 hΓ (Or.inl hα1) (by positivity) 1]
    rw [infDivExponent_stableInfDivChar hα02 hΓ 2]
    conv_lhs => rw [show (2 : ℝ) = (2 : ℝ) • (1 : ℝ) by simp]
    exact hpow2.symm
  have hscale_int : ∫ r : ℝ, (Complex.exp (Complex.I * (((2 : ℝ) * r : ℝ) : ℂ)) - 1) ∂ν₁ =
      (((2 : ℝ) ^ α : ℝ) : ℂ) *
        ∫ r : ℝ, (Complex.exp (Complex.I * (((1 : ℝ) * r : ℝ) : ℂ)) - 1) ∂ν₁ := by
    have hs := integral_comp_mul_stableLevyMeasure (β := 1) (c := 2) hα02 (by norm_num) zero_lt_two
      (integrable_cexp_sub_one_lt_one hα 1)
    simpa [one_mul, Complex.real_smul] using hs
  rw [hψ 2, hψ 1, hscale_int, mul_add] at hscale_exp
  have hzero : Complex.I * (((2 - (2 : ℝ) ^ α) * D : ℝ) : ℂ) = 0 := by
    have hdiff : Complex.I * (((2 : ℝ) * D : ℝ) : ℂ) =
        (((2 : ℝ) ^ α : ℝ) : ℂ) * (Complex.I * (((1 : ℝ) * D : ℝ) : ℂ)) := by
      have hc := add_right_cancel hscale_exp
      dsimp only [D] at hc ⊢
      exact hc
    have heq : Complex.I * (((2 - (2 : ℝ) ^ α) * D : ℝ) : ℂ) =
        Complex.I * (((2 : ℝ) * D : ℝ) : ℂ) -
          (((2 : ℝ) ^ α : ℝ) : ℂ) * (Complex.I * (((1 : ℝ) * D : ℝ) : ℂ)) := by
      push_cast; ring
    rw [heq, hdiff, sub_self]
  have hmul : (((2 - (2 : ℝ) ^ α) * D : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  have hmul_r : (2 - (2 : ℝ) ^ α) * D = 0 := Complex.ofReal_eq_zero.mp hmul
  have hpow_lt : (2 : ℝ) ^ α < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα.2
  have hD0 : D = 0 := (mul_eq_zero.mp hmul_r).resolve_left (sub_ne_zero.mpr hpow_lt.ne')
  exact sub_eq_zero.mp hD0

/-- For `α ∈ (1, 2)`, the indicator-truncation stable drift coefficient equals minus the
large-jump mean `- ∫_{1 < |r|} r dν₁`. -/
theorem stableIndDriftCoeff_eq_neg_setIntegral_gt {α : ℝ} (hα : α ∈ Set.Ioo 1 2) :
    Real.tan (Real.pi * α / 2) +
        ∫ r : ℝ, ((if |r| ≤ 1 then r else 0) - Real.sin r)
          ∂(TauCeti.Probability.stableLevyMeasure α 1) =
      -∫ r in {r : ℝ | 1 < |r|}, r ∂(TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  have hα02 : α ∈ Set.Ioo 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  have hα1 : α ≠ 1 := hα.1.ne'
  let Γ : Measure ℝ := Measure.dirac 1
  have hΓ : IsAmbientSpectralMeasure Γ := isAmbientSpectralMeasure_dirac (by simp)
  let iso := (stdOrthonormalBasis ℝ ℝ).repr
  let κ : ℝ := Real.tan (Real.pi * α / 2) +
    ∫ r : ℝ, ((if |r| ≤ 1 then r else 0) - Real.sin r) ∂ν₁
  have hgt_int : Integrable (fun r : ℝ ↦ if 1 < |r| then r else 0) ν₁ := by
    have hgt := integrableOn_abs_ge_one_stableLevyMeasure hα
    refine (hgt.integrable_indicator
      (isOpen_lt continuous_const continuous_abs).measurableSet).mono'
      (Measurable.ite (isOpen_lt continuous_const continuous_abs).measurableSet
        measurable_id measurable_const).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    split_ifs with hr
    · rw [Set.indicator_of_mem hr, Real.norm_eq_abs]
    · rw [norm_zero]; exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
  let κ₂ : ℝ := ∫ r in {r : ℝ | 1 < |r|}, r ∂ν₁
  let D : ℝ := κ + κ₂
  have hψ : ∀ t : ℝ, infDivExponent (stableInfDivChar α Γ hΓ) (iso t) =
      Complex.I * ((t * D : ℝ) : ℂ) +
        ∫ r : ℝ, (Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1 -
          Complex.I * ((t * r : ℝ) : ℂ)) ∂ν₁ := fun t ↦ by
    rw [infDivExponent_real_dirac_eq hα1 t]
    have hgtC_int : Integrable (fun r : ℝ ↦
        Complex.I * ((t * (if 1 < |r| then r else 0) : ℝ) : ℂ)) ν₁ :=
      (Complex.ofRealCLM.integrable_comp (hgt_int.const_mul t)).const_mul Complex.I
    have hsub_eq : (fun r : ℝ ↦ Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1 -
          Complex.I * ((t * r : ℝ) : ℂ) * (if |r| ≤ 1 then (1 : ℂ) else 0)) =
        fun r : ℝ ↦ (Complex.exp (Complex.I * ((t * r : ℝ) : ℂ)) - 1 -
          Complex.I * ((t * r : ℝ) : ℂ)) +
          Complex.I * ((t * (if 1 < |r| then r else 0) : ℝ) : ℂ) := by
      ext r
      by_cases hr : |r| ≤ 1
      · have hnot : ¬ (1 < |r|) := not_lt.mpr hr
        simp [hr, hnot]
      · have hlt : 1 < |r| := not_le.mp hr
        simp only [hr, ↓reduceIte, hlt, mul_zero, sub_zero, Complex.ofReal_mul]
        ring
    rw [hsub_eq, integral_add (integrable_cexp_sub_one_sub_linear_one_lt hα t) hgtC_int]
    have hlin_val : ∫ r : ℝ, Complex.I * ((t * (if 1 < |r| then r else 0) : ℝ) : ℂ) ∂ν₁ =
        Complex.I * ((t * κ₂ : ℝ) : ℂ) := by
      have hκ₂ : ∫ r : ℝ, (if 1 < |r| then r else 0) ∂ν₁ = κ₂ := by
        rw [show (fun r : ℝ ↦ if 1 < |r| then r else 0) =
            {r : ℝ | 1 < |r|}.indicator (fun r ↦ r) from by
          ext r; simp [Set.indicator_apply]]
        exact integral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet
      have hco : ∫ r : ℝ, ((t * (if 1 < |r| then r else 0) : ℝ) : ℂ) ∂ν₁ =
          ((t * κ₂ : ℝ) : ℂ) := by
        have h1 := Complex.ofRealCLM.integral_comp_comm (hgt_int.const_mul t)
        simp only [Complex.ofRealCLM_apply, integral_const_mul, hκ₂] at h1
        exact h1
      rw [integral_const_mul, hco]
    rw [hlin_val]
    have hD : ((t * D : ℝ) : ℂ) = ((t * κ : ℝ) : ℂ) + ((t * κ₂ : ℝ) : ℂ) := by
      push_cast [D]; ring
    rw [hD]; ring
  have hscale_exp : infDivExponent (stableInfDivChar α Γ hΓ) (iso 2) =
      (((2 : ℝ) ^ α : ℝ) : ℂ) * infDivExponent (stableInfDivChar α Γ hΓ) (iso 1) := by
    have hpow2 : (((2 : ℝ) ^ α : ℝ) : ℂ) * infDivExponent (stableInfDivChar α Γ hΓ) (iso 1) =
        multivariateStableExponent α Γ ((2 : ℝ) • (1 : ℝ)) := by
      rw [infDivExponent_stableInfDivChar hα02 hΓ 1,
        ← multivariateStableExponent_smul_arg hα02.1 hΓ (Or.inl hα1) (by positivity) 1]
    rw [infDivExponent_stableInfDivChar hα02 hΓ 2]
    conv_lhs => rw [show (2 : ℝ) = (2 : ℝ) • (1 : ℝ) by simp]
    exact hpow2.symm
  have hscale_int : ∫ r : ℝ, (Complex.exp (Complex.I * (((2 : ℝ) * r : ℝ) : ℂ)) - 1 -
          Complex.I * (((2 : ℝ) * r : ℝ) : ℂ)) ∂ν₁ =
      (((2 : ℝ) ^ α : ℝ) : ℂ) * ∫ r : ℝ, (Complex.exp (Complex.I * (((1 : ℝ) * r : ℝ) : ℂ)) - 1 -
          Complex.I * (((1 : ℝ) * r : ℝ) : ℂ)) ∂ν₁ := by
    have hs := integral_comp_mul_stableLevyMeasure (β := 1) (c := 2) hα02 (by norm_num) zero_lt_two
      (integrable_cexp_sub_one_sub_linear_one_lt hα 1)
    simpa [one_mul, Complex.real_smul] using hs
  rw [hψ 2, hψ 1, hscale_int] at hscale_exp
  have hzero : Complex.I * (((2 - (2 : ℝ) ^ α) * D : ℝ) : ℂ) = 0 := by
    have hdiff : Complex.I * (((2 : ℝ) * D : ℝ) : ℂ) =
        (((2 : ℝ) ^ α : ℝ) : ℂ) * (Complex.I * (((1 : ℝ) * D : ℝ) : ℂ)) := by
      have hc := add_right_cancel (hscale_exp.trans (mul_add _ _ _))
      dsimp only [D] at hc ⊢
      exact hc
    have heq : Complex.I * (((2 - (2 : ℝ) ^ α) * D : ℝ) : ℂ) =
        Complex.I * (((2 : ℝ) * D : ℝ) : ℂ) -
          (((2 : ℝ) ^ α : ℝ) : ℂ) * (Complex.I * (((1 : ℝ) * D : ℝ) : ℂ)) := by
      push_cast; ring
    rw [heq, hdiff, sub_self]
  have hmul : (((2 - (2 : ℝ) ^ α) * D : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  have hmul_r : (2 - (2 : ℝ) ^ α) * D = 0 := Complex.ofReal_eq_zero.mp hmul
  have hlt_pow : (2 : ℝ) < 2 ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hα.1
  have hD0 : D = 0 := (mul_eq_zero.mp hmul_r).resolve_left (sub_ne_zero.mpr hlt_pow.ne)
  exact eq_neg_of_add_eq_zero_left hD0

private abbrev radialIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ × E) : Euc (Module.finrank ℝ E) :=
  (stdOrthonormalBasis ℝ E).repr (p.1 • p.2)

private lemma continuous_radialIsoMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : Continuous (radialIsoMap (E := E)) :=
  (stdOrthonormalBasis ℝ E).repr.continuous.comp (continuous_fst.smul continuous_snd)

private lemma ae_mem_sphere_prod_spectral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (α : ℝ) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    ∀ᵐ p : ℝ × E ∂((TauCeti.Probability.stableLevyMeasure α 1).prod Γ),
      p.2 ∈ Metric.sphere (0 : E) 1 := by
  have := hΓ.isFiniteMeasure
  rw [ae_iff, show {p : ℝ × E | ¬ p.2 ∈ Metric.sphere (0 : E) 1} =
      Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ from by ext p; simp]
  rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]

private lemma ae_abs_ne_one_prod_spectral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (α : ℝ) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    ∀ᵐ p : ℝ × E ∂((TauCeti.Probability.stableLevyMeasure α 1).prod Γ), |p.1| ≠ 1 := by
  have := hΓ.isFiniteMeasure
  rw [ae_iff, show {p : ℝ × E | ¬ |p.1| ≠ 1} = {r : ℝ | |r| = 1} ×ˢ Set.univ from by ext p; simp]
  have hsub : {r : ℝ | |r| = 1} ⊆ ({-1, 1} : Set ℝ) := fun r hr ↦ by
    rcases abs_eq zero_le_one |>.mp hr with rfl | rfl <;> simp
  have hvol : (volume : Measure ℝ) {-1, 1} = 0 := by
    rw [show ({-1, 1} : Set ℝ) = {-1} ∪ {1} from rfl,
      measure_union_null (measure_singleton _) (measure_singleton _)]
  have hnull : TauCeti.Probability.stableLevyMeasure α 1 {r : ℝ | |r| = 1} = 0 := by
    rw [TauCeti.Probability.stableLevyMeasure_def]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _ (measure_mono_null hsub hvol)
  rw [Measure.prod_prod, hnull, zero_mul]

private lemma ae_norm_radialIsoMap_and_abs_ne_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (α : ℝ) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    ∀ᵐ p : ℝ × E ∂((TauCeti.Probability.stableLevyMeasure α 1).prod Γ),
      ‖radialIsoMap p‖ = |p.1| ∧ |p.1| ≠ 1 := by
  have := hΓ.isFiniteMeasure
  filter_upwards [ae_mem_sphere_prod_spectral α hΓ, ae_abs_ne_one_prod_spectral α hΓ]
    with p hp hpr
  have hp1 : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  exact ⟨by simp [radialIsoMap, norm_smul, hp1], hpr⟩

private lemma integrableOn_norm_radialLevy_ball_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    IntegrableOn (fun z : Euc (Module.finrank ℝ E) ↦ ‖z‖) {z | ‖z‖ < 1}
      (radialLevyMeasure α Γ) := by
  have := hΓ.isFiniteMeasure
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  have hmB : MeasurableSet {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  rw [← integrable_indicator_iff hmB, radialLevyMeasure_def,
    integrable_map_measure (continuous_norm.measurable.indicator hmB).aestronglyMeasurable
      (continuous_radialIsoMap (E := E)).aemeasurable]
  have hball : Integrable (fun r : ℝ ↦ (Metric.ball (0 : ℝ) 1).indicator abs r) ν₁ := by
    simpa [Real.rpow_one] using (integrable_indicator_iff measurableSet_ball).mpr
      (TauCeti.Probability.integrableOn_abs_rpow_stableLevyMeasure (α := α) (β := 1) (q := 1)
        hα.2 1)
  refine (hball.mul_prod (integrable_const (1 : ℝ))).mono'
    ((continuous_norm.measurable.indicator hmB).comp
      (continuous_radialIsoMap (E := E)).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_mem_sphere_prod_spectral α hΓ] with p hp
  have hp1 : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  have hnp : ‖radialIsoMap p‖ = |p.1| := by
    simp [radialIsoMap, norm_smul, hp1]
  by_cases hz : ‖radialIsoMap p‖ < 1
  · have hp_mem : p.1 ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, ← hnp]; exact hz
    simp only [Function.comp_apply,
      Set.indicator_of_mem (show radialIsoMap p ∈ {z | ‖z‖ < 1} from hz),
      Set.indicator_of_mem hp_mem, hnp, Real.norm_eq_abs, abs_abs, mul_one, le_rfl]
  · simp only [Function.comp_apply,
      Set.indicator_of_notMem (show radialIsoMap p ∉ {z | ‖z‖ < 1} from hz), norm_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _) zero_le_one

private lemma setIntegral_radialLevy_ball_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    ∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}, z ∂(radialLevyMeasure α Γ) =
      (stableInfDivChar α Γ hΓ).drift := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  have hmB : MeasurableSet {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have hmap : ∫ z in {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}, z ∂(radialLevyMeasure α Γ) =
      ∫ p : ℝ × E, iso (({r : ℝ | |r| ≤ 1}.indicator id p.1) • p.2) ∂(ν₁.prod Γ) := by
    rw [← integral_indicator hmB, radialLevyMeasure_def]
    change ∫ z, {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1}.indicator id z
        ∂((ν₁.prod Γ).map (radialIsoMap (E := E))) = _
    rw [integral_map (continuous_radialIsoMap (E := E)).aemeasurable
      (measurable_id.indicator hmB).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_radialIsoMap_and_abs_ne_one α hΓ] with p ⟨hnp, hpr⟩
    by_cases hp_lt : |p.1| < 1
    · have hp_le : |p.1| ≤ 1 := hp_lt.le
      have hmem : radialIsoMap p ∈ {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} := by
        change ‖radialIsoMap p‖ < 1; rw [hnp]; exact hp_lt
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp_le]; rfl
    · have hnmem : radialIsoMap p ∉ {z : Euc (Module.finrank ℝ E) | ‖z‖ < 1} := by
        change ¬ ‖radialIsoMap p‖ < 1; rw [hnp]; exact hp_lt
      have hnp_le : p.1 ∉ {r : ℝ | |r| ≤ 1} := fun (h : |p.1| ≤ 1) ↦
        hp_lt (lt_of_le_of_ne h hpr)
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnp_le]; simp
  have hprod_int : Integrable (fun p : ℝ × E ↦ ({r : ℝ | |r| ≤ 1}.indicator id p.1) • p.2)
      (ν₁.prod Γ) := by
    have hball : Integrable (fun r : ℝ ↦ {r : ℝ | |r| ≤ 1}.indicator abs r) ν₁ := by
      have h2 : IntegrableOn (fun r : ℝ ↦ |r|) (Metric.ball 0 2) ν₁ := by
        simpa [Real.rpow_one] using
          TauCeti.Probability.integrableOn_abs_rpow_stableLevyMeasure (α := α) (β := 1) (q := 1)
            hα.2 2
      refine (h2.integrable_indicator measurableSet_ball).mono'
        (continuous_abs.measurable.indicator
          (measurableSet_le continuous_abs.measurable measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun r ↦ ?_)
      by_cases hr : |r| ≤ 1
      · have hb : r ∈ Metric.ball (0 : ℝ) 2 := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
        rw [Set.indicator_of_mem hb, Set.indicator_of_mem hr, Real.norm_eq_abs, abs_abs]
      · rw [Set.indicator_of_notMem hr, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _
    refine (hball.mul_prod (integrable_const (1 : ℝ))).mono'
      (((measurable_id.indicator
        (measurableSet_le continuous_abs.measurable measurable_const)).comp measurable_fst).smul
        measurable_snd).aestronglyMeasurable ?_
    filter_upwards [ae_mem_sphere_prod_spectral α hΓ] with p hp
    have hp1 : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    rw [norm_smul, hp1, mul_one, Real.norm_eq_abs]
    by_cases hr : |p.1| ≤ 1 <;> simp [hr]
  have hcomm : ∫ p : ℝ × E, iso (({r : ℝ | |r| ≤ 1}.indicator id p.1) • p.2) ∂(ν₁.prod Γ) =
      iso (∫ p : ℝ × E, ({r : ℝ | |r| ≤ 1}.indicator id p.1) • p.2 ∂(ν₁.prod Γ)) :=
    iso.toContinuousLinearMap.integral_comp_comm hprod_int
  rw [hmap, hcomm, integral_prod _ hprod_int]
  have hinner : ∀ r : ℝ, ∫ s : E, ({r : ℝ | |r| ≤ 1}.indicator id r) • s ∂Γ =
      ({r : ℝ | |r| ≤ 1}.indicator id r) • ∫ s, s ∂Γ := fun r ↦ integral_smul _ _
  simp_rw [hinner]
  rw [integral_smul_const,
    integral_indicator (measurableSet_le continuous_abs.measurable measurable_const)]
  simp only [id_eq]
  rw [← stableIndDriftCoeff_eq_setIntegral_le hα, stableInfDivChar_drift, ite_eq_right]
  intro h; exact absurd h hα.2.ne

private lemma integrableOn_norm_radialLevy_ge_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 1 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    IntegrableOn (fun z : Euc (Module.finrank ℝ E) ↦ ‖z‖) {z | 1 ≤ ‖z‖}
      (radialLevyMeasure α Γ) := by
  have := hΓ.isFiniteMeasure
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  have hmG : MeasurableSet {z : Euc (Module.finrank ℝ E) | 1 ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  rw [← integrable_indicator_iff hmG, radialLevyMeasure_def,
    integrable_map_measure (continuous_norm.measurable.indicator hmG).aestronglyMeasurable
      (continuous_radialIsoMap (E := E)).aemeasurable]
  have hgt : Integrable (fun r : ℝ ↦ {r : ℝ | 1 < |r|}.indicator abs r) ν₁ :=
    (integrable_indicator_iff (isOpen_lt continuous_const continuous_abs).measurableSet).mpr
      (integrableOn_abs_ge_one_stableLevyMeasure hα)
  refine (hgt.mul_prod (integrable_const (1 : ℝ))).mono'
    ((continuous_norm.measurable.indicator hmG).comp
      (continuous_radialIsoMap (E := E)).measurable).aestronglyMeasurable ?_
  filter_upwards [ae_norm_radialIsoMap_and_abs_ne_one α hΓ] with p ⟨hnp, hpr⟩
  by_cases hz : 1 ≤ ‖radialIsoMap p‖
  · have hgt1 : 1 < |p.1| := lt_of_le_of_ne (hnp ▸ hz) hpr.symm
    simp only [Function.comp_apply,
      Set.indicator_of_mem (show radialIsoMap p ∈ {z | 1 ≤ ‖z‖} from hz),
      Set.indicator_of_mem (show p.1 ∈ {r : ℝ | 1 < |r|} from hgt1), hnp,
      Real.norm_eq_abs, abs_abs, mul_one, le_rfl]
  · simp only [Function.comp_apply,
      Set.indicator_of_notMem (show radialIsoMap p ∉ {z | 1 ≤ ‖z‖} from hz), norm_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _) zero_le_one

private lemma setIntegral_radialLevy_ge_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα : α ∈ Set.Ioo 1 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    ∫ z in {z : Euc (Module.finrank ℝ E) | 1 ≤ ‖z‖}, z ∂(radialLevyMeasure α Γ) =
      -(stableInfDivChar α Γ hΓ).drift := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let ν₁ := TauCeti.Probability.stableLevyMeasure α 1
  have hmG : MeasurableSet {z : Euc (Module.finrank ℝ E) | 1 ≤ ‖z‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have hmap : ∫ z in {z : Euc (Module.finrank ℝ E) | 1 ≤ ‖z‖}, z ∂(radialLevyMeasure α Γ) =
      ∫ p : ℝ × E, iso (({r : ℝ | 1 < |r|}.indicator id p.1) • p.2) ∂(ν₁.prod Γ) := by
    rw [← integral_indicator hmG, radialLevyMeasure_def]
    change ∫ z, {z : Euc (Module.finrank ℝ E) | 1 ≤ ‖z‖}.indicator id z
        ∂((ν₁.prod Γ).map (radialIsoMap (E := E))) = _
    rw [integral_map (continuous_radialIsoMap (E := E)).aemeasurable
      (measurable_id.indicator hmG).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [ae_norm_radialIsoMap_and_abs_ne_one α hΓ] with p ⟨hnp, hpr⟩
    by_cases hp_gt : 1 < |p.1|
    · have hmem : radialIsoMap p ∈ {z : Euc (Module.finrank ℝ E) | 1 ≤ ‖z‖} := by
        change 1 ≤ ‖radialIsoMap p‖; rw [hnp]; exact hp_gt.le
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hp_gt]; rfl
    · have hnmem : radialIsoMap p ∉ {z : Euc (Module.finrank ℝ E) | 1 ≤ ‖z‖} := by
        change ¬ 1 ≤ ‖radialIsoMap p‖; rw [hnp]
        intro h; exact hp_gt (lt_of_le_of_ne h hpr.symm)
      have hnp_gt : p.1 ∉ {r : ℝ | 1 < |r|} := hp_gt
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hnp_gt]; simp
  have hprod_int : Integrable (fun p : ℝ × E ↦ ({r : ℝ | 1 < |r|}.indicator id p.1) • p.2)
      (ν₁.prod Γ) := by
    have hgt : Integrable (fun r : ℝ ↦ {r : ℝ | 1 < |r|}.indicator abs r) ν₁ :=
      (integrable_indicator_iff (isOpen_lt continuous_const continuous_abs).measurableSet).mpr
        (integrableOn_abs_ge_one_stableLevyMeasure hα)
    refine (hgt.mul_prod (integrable_const (1 : ℝ))).mono'
      (((measurable_id.indicator
        (isOpen_lt continuous_const continuous_abs).measurableSet).comp measurable_fst).smul
        measurable_snd).aestronglyMeasurable ?_
    filter_upwards [ae_mem_sphere_prod_spectral α hΓ] with p hp
    have hp1 : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    rw [norm_smul, hp1, mul_one, Real.norm_eq_abs]
    by_cases hr : 1 < |p.1| <;> simp [hr]
  have hcomm : ∫ p : ℝ × E, iso (({r : ℝ | 1 < |r|}.indicator id p.1) • p.2) ∂(ν₁.prod Γ) =
      iso (∫ p : ℝ × E, ({r : ℝ | 1 < |r|}.indicator id p.1) • p.2 ∂(ν₁.prod Γ)) :=
    iso.toContinuousLinearMap.integral_comp_comm hprod_int
  rw [hmap, hcomm, integral_prod _ hprod_int]
  have hinner : ∀ r : ℝ, ∫ s : E, ({r : ℝ | 1 < |r|}.indicator id r) • s ∂Γ =
      ({r : ℝ | 1 < |r|}.indicator id r) • ∫ s, s ∂Γ := fun r ↦ integral_smul _ _
  simp_rw [hinner]
  rw [integral_smul_const,
    integral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet]
  simp only [id_eq]
  rw [← neg_neg (∫ r in {r : ℝ | 1 < |r|}, r ∂ν₁),
    ← stableIndDriftCoeff_eq_neg_setIntegral_gt hα, neg_smul, map_neg,
    stableInfDivChar_drift, ite_eq_right]
  intro h; exact absurd h hα.1.ne'

/-- Unshifted truncated drift convergence for `α ∈ (0, 1)` under
`HasMultivariateStableTail μ α Γ`. -/
theorem tendsto_truncatedDrift_unshifted_lt_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (htail : HasMultivariateStableTail μ α Γ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) • ∫ z in {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖z‖ < 1},
        z ∂(μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))))
      atTop (𝓝 (modifiedDrift (stableInfDivChar α Γ hΓ) 1)) := by
  let d := Module.finrank ℝ E
  let μs := scaledIsoMeasure μ α
  let c := stableInfDivChar α Γ hΓ
  let ν := radialLevyMeasure α Γ
  have hα02 : α ∈ Set.Ioo 0 2 := ⟨hα.1, hα.2.trans one_lt_two⟩
  have hν_levy : IsLevyMeasure ν := radialLevyMeasure_isLevyMeasure hΓ
  have _ : ∀ n : ℕ, IsProbabilityMeasure (μs n) := isProbabilityMeasure_scaledIsoMeasure μ α
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  have hvague : TendstoVagueAwayFromZero (fun n ↦ (n : ℝ≥0∞) • μs n) ν :=
    tendstoVagueAwayFromZero_of_hasMultivariateStableTail hα02 hΓ htail
  obtain ⟨M, hM, hbd⟩ := tail_rpow_le_of_hasMultivariateStableTail hα.1 hΓ htail
  rw [modifiedDrift_eq_self_of_one c
      (by rw [stableInfDivChar_levyMeasure]; exact radialLevyMeasure_sphere_eq_zero hΓ 1),
    ← setIntegral_radialLevy_ball_one hα hΓ]
  change Tendsto (fun n : ℕ ↦ (n : ℝ) • ∫ z in {z : Euc d | ‖z‖ < 1}, z ∂(μs n))
    atTop (𝓝 (∫ z in {z : Euc d | ‖z‖ < 1}, z ∂ν))
  let isoE := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  suffices hcoord : ∀ i : Fin d, Tendsto
      (fun n : ℕ ↦ ((n : ℝ) • ∫ z in {z : Euc d | ‖z‖ < 1}, z ∂(μs n)) i)
      atTop (𝓝 ((∫ z in {z : Euc d | ‖z‖ < 1}, z ∂ν) i)) by
    exact (isoE.symm.continuous.tendsto _).comp (tendsto_pi_nhds.mpr hcoord)
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hν_ball : Tendsto (fun k : ℕ ↦
      ∫ z in {z : Euc d | ‖z‖ < (1 / (k + 3 : ℝ))}, ‖z‖ ∂ν) atTop (𝓝 0) := by
    let g : ℕ → Euc d → ℝ := fun k z ↦ if ‖z‖ < (1 / (k + 3 : ℝ)) then ‖z‖ else 0
    have hdom_int : Integrable (fun z : Euc d ↦ {z : Euc d | ‖z‖ < 1}.indicator norm z) ν :=
      (integrable_indicator_iff (isOpen_lt continuous_norm continuous_const).measurableSet).mpr
        (integrableOn_norm_radialLevy_ball_one hα hΓ)
    have hg_meas : ∀ k, AEStronglyMeasurable (g k) ν := fun k ↦
      (Measurable.ite (isOpen_lt continuous_norm continuous_const).measurableSet
        continuous_norm.measurable measurable_const).aestronglyMeasurable
    have hg_bd : ∀ k, ∀ᵐ z ∂ν, ‖g k z‖ ≤ {z : Euc d | ‖z‖ < 1}.indicator norm z :=
      fun k ↦ ae_of_all _ fun z ↦ by
        dsimp only [g]
        have hk1 : (1 / (k + 3 : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        split_ifs with hz
        · rw [Set.indicator_of_mem (show z ∈ {z | ‖z‖ < 1} from hz.trans hk1),
            Real.norm_of_nonneg (norm_nonneg _)]
        · rw [norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    have hg_lim : ∀ᵐ z ∂ν, Tendsto (fun k ↦ g k z) atTop (𝓝 0) := by
      filter_upwards [(by rw [ae_iff]; simpa using hν_levy.1 : ∀ᵐ z ∂ν, z ≠ 0)] with z hz0
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hinv : Tendsto (fun k : ℕ ↦ (1 / (k + 3 : ℝ))) atTop (𝓝 0) := by
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hinv.eventually (gt_mem_nhds hzn)] with k hk
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ (h.not_ge hk.le).elim)]
    have hlim : Tendsto (fun k : ℕ ↦ ∫ z : Euc d, g k z ∂ν) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence _ hg_meas hdom_int hg_bd hg_lim
    refine hlim.congr fun k ↦ ?_
    rw [← integral_indicator (isOpen_lt continuous_norm continuous_const).measurableSet]; rfl
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmom_lim : Tendsto (fun k : ℕ ↦
      (M / (1 - α)) * (1 / (k + 3 : ℝ)) ^ (1 - α)) atTop (𝓝 0) := by
    have ht : Tendsto (fun k : ℕ ↦ (1 / (k + 3 : ℝ))) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
    have hpow := (Real.continuous_rpow_const h1α.le).tendsto 0 |>.comp ht
    simpa [Real.zero_rpow h1α.ne', Function.comp_def] using hpow.const_mul (M / (1 - α))
  obtain ⟨K, hK1, hK2⟩ :=
    ((hν_ball.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and
      (hmom_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))).exists
  let r₀ : ℝ := 1 / (K + 3 : ℝ)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < 1 := by dsimp only [r₀]; rw [div_lt_one (by positivity)]; linarith
  let A : Set (Euc d) := {z | r₀ ≤ ‖z‖ ∧ ‖z‖ < 1}
  let B₀ : Set (Euc d) := {z | ‖z‖ < r₀}
  let B₁ : Set (Euc d) := {z | ‖z‖ < 1}
  have hmA : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hmB₀ : MeasurableSet B₀ := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hmB₁ : MeasurableSet B₁ := (isOpen_lt continuous_norm continuous_const).measurableSet
  have hsplit_set : B₁ = B₀ ∪ A := by
    ext z; simp only [B₁, B₀, A, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h1 ↦ (lt_or_ge ‖z‖ r₀).imp id (fun h ↦ ⟨h, h1⟩),
      fun h ↦ h.elim (fun h ↦ h.trans hr₀_lt) And.right⟩
  have hdisj_set : Disjoint B₀ A := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.not_ge h2.1
  let f : BoundedContinuousFunction (Euc d) ℂ :=
    { toFun := fun z ↦ (clampCoord d i 1 zero_le_one z : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp (clampCoord d i 1 zero_le_one).continuous
      map_bounded' := ⟨2, fun x y ↦ by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
        have hx : |clampCoord d i 1 zero_le_one x| ≤ 1 := by
          change |max (-1) (min 1 (x i))| ≤ 1
          exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        have hy : |clampCoord d i 1 zero_le_one y| ≤ 1 := by
          change |max (-1) (min 1 (y i))| ≤ 1
          exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        calc |_ - _| ≤ |_| + |_| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add hx hy
          _ = 2 := by norm_num⟩ }
  have hA_front : ν (frontier A) = 0 :=
    measure_mono_null (frontier_norm_annulus_subset r₀ 1)
      (measure_union_null (radialLevyMeasure_sphere_eq_zero hΓ r₀)
        (radialLevyMeasure_sphere_eq_zero hΓ 1))
  have hann_c : Tendsto (fun n : ℕ ↦ ∫ x in A, f x ∂((n : ℝ≥0∞) • μs n)) atTop
      (𝓝 (∫ x in A, f x ∂ν)) :=
    hvague.tendsto_setIntegral_complex hν_levy hr₀_pos hmA (fun _ hz ↦ hz.1) hA_front f
  have hann_r : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ x in A, x i ∂(μs n)) atTop
      (𝓝 (∫ x in A, x i ∂ν)) := by
    have hre := (Complex.continuous_re.tendsto _).comp hann_c
    have h_lhs : ∀ n : ℕ, (∫ x in A, f x ∂((n : ℝ≥0∞) • μs n)).re =
        (n : ℝ) * ∫ x in A, x i ∂(μs n) := fun n ↦ by
      have hf_eq : Set.EqOn (fun x : Euc d ↦ (f x).re) (fun x : Euc d ↦ x i) A :=
        fun x hx ↦ by
          change ((clampCoord d i 1 zero_le_one x : ℝ) : ℂ).re = _
          rw [Complex.ofReal_re, clampCoord_apply_of_norm_le i zero_le_one hx.2.le]
      have hre_int : (∫ x in A, f x ∂((n : ℝ≥0∞) • μs n)).re =
          ∫ x in A, (f x).re ∂((n : ℝ≥0∞) • μs n) := by
        simpa using (Complex.reCLM.integral_comp_comm
          (f.integrable (((n : ℝ≥0∞) • μs n).restrict A))).symm
      rw [hre_int, setIntegral_congr_fun hmA hf_eq, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_natCast, smul_eq_mul]
    have h_rhs : (∫ x in A, f x ∂ν).re = ∫ x in A, x i ∂ν := by
      have hν_fin : IsFiniteMeasure (ν.restrict A) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (fun (z : Euc d) (hz : z ∈ A) ↦ hz.1)).trans_lt
          (hν_levy.measure_norm_ge_lt_top hr₀_pos)⟩
      have hf_eq : Set.EqOn (fun x : Euc d ↦ (f x).re) (fun x : Euc d ↦ x i) A :=
        fun x hx ↦ by
          change ((clampCoord d i 1 zero_le_one x : ℝ) : ℂ).re = _
          rw [Complex.ofReal_re, clampCoord_apply_of_norm_le i zero_le_one hx.2.le]
      have hre_int : (∫ x in A, f x ∂ν).re = ∫ x in A, (f x).re ∂ν := by
        simpa using (Complex.reCLM.integral_comp_comm (f.integrable (ν.restrict A))).symm
      rw [hre_int, setIntegral_congr_fun hmA hf_eq]
    rw [h_rhs] at hre
    exact hre.congr (fun n ↦ h_lhs n)
  have hν_intB₁ : IntegrableOn (fun z : Euc d ↦ z) B₁ ν :=
    (integrableOn_norm_radialLevy_ball_one hα hΓ).mono' aestronglyMeasurable_id
      (ae_of_all _ fun _ ↦ le_rfl)
  have hν_intB₀ : IntegrableOn (fun z : Euc d ↦ z) B₀ ν :=
    hν_intB₁.mono_set (fun z hz ↦ (Set.mem_ofPred_eq.mp hz).trans hr₀_lt)
  have hν_intA : IntegrableOn (fun z : Euc d ↦ z) A ν :=
    hν_intB₁.mono_set (fun z hz ↦ hz.2)
  let proj_i : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hν_B₀_bd : |∫ z in B₀, z i ∂ν| < ε / 3 := by
    have h1 : |∫ z in B₀, z i ∂ν| ≤ ∫ z in B₀, ‖z‖ ∂ν := by
      calc |∫ z in B₀, z i ∂ν| = ‖∫ z in B₀, z i ∂ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in B₀, ‖z i‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ z in B₀, ‖z‖ ∂ν :=
            setIntegral_mono_on (proj_i.integrable_comp hν_intB₀).norm
              ((integrableOn_norm_radialLevy_ball_one hα hΓ).mono_set
                (fun z hz ↦ (Set.mem_ofPred_eq.mp hz).trans hr₀_lt)) hmB₀
              fun z _ ↦ by rw [Real.norm_eq_abs]; exact abs_apply_le_norm z i
    exact h1.trans_lt hK1
  filter_upwards [hann_r.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))]
    with n hann_n
  have hμs_intB₁ : IntegrableOn (fun z : Euc d ↦ z) B₁ (μs n) :=
    (integrableOn_const (C := (1 : ℝ))).mono' aestronglyMeasurable_id
      ((ae_restrict_mem hmB₁).mono fun z hz ↦ (Set.mem_ofPred_eq.mp hz).le)
  have hμs_intB₀ : IntegrableOn (fun z : Euc d ↦ z) B₀ (μs n) :=
    hμs_intB₁.mono_set (fun z hz ↦ (Set.mem_ofPred_eq.mp hz).trans hr₀_lt)
  have hμs_intA : IntegrableOn (fun z : Euc d ↦ z) A (μs n) :=
    hμs_intB₁.mono_set (fun z hz ↦ hz.2)
  have hμs_B₀_bd : |(n : ℝ) * ∫ z in B₀, z i ∂(μs n)| < ε / 3 := by
    have hmom := nat_mul_setIntegral_norm_ball_le hα hM hbd n hr₀_pos
    change (n : ℝ) * ∫ z in B₀, ‖z‖ ∂(μs n) ≤ (M / (1 - α)) * r₀ ^ (1 - α) at hmom
    have h1 : |∫ z in B₀, z i ∂(μs n)| ≤ ∫ z in B₀, ‖z‖ ∂(μs n) := by
      calc |∫ z in B₀, z i ∂(μs n)| = ‖∫ z in B₀, z i ∂(μs n)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in B₀, ‖z i‖ ∂(μs n) := norm_integral_le_integral_norm _
        _ ≤ ∫ z in B₀, ‖z‖ ∂(μs n) :=
            setIntegral_mono_on (proj_i.integrable_comp hμs_intB₀).norm
              (hμs_intB₀.norm) hmB₀ fun z _ ↦ by
                rw [Real.norm_eq_abs]; exact abs_apply_le_norm z i
    calc |(n : ℝ) * ∫ z in B₀, z i ∂(μs n)|
          = (n : ℝ) * |∫ z in B₀, z i ∂(μs n)| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) * ∫ z in B₀, ‖z‖ ∂(μs n) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ ≤ (M / (1 - α)) * r₀ ^ (1 - α) := hmom
      _ < ε / 3 := hK2
  have hsplit_μs : (∫ z in B₁, z ∂(μs n)) i =
      (∫ z in B₀, z i ∂(μs n)) + (∫ z in A, z i ∂(μs n)) := by
    rw [hsplit_set, setIntegral_union hdisj_set hmA hμs_intB₀ hμs_intA, PiLp.add_apply]
    have hi1 : (∫ z in B₀, z ∂(μs n)) i = ∫ z in B₀, z i ∂(μs n) := by
      simpa [proj_i] using (proj_i.integral_comp_comm hμs_intB₀).symm
    have hi2 : (∫ z in A, z ∂(μs n)) i = ∫ z in A, z i ∂(μs n) := by
      simpa [proj_i] using (proj_i.integral_comp_comm hμs_intA).symm
    rw [hi1, hi2]
  have hsplit_ν : (∫ z in B₁, z ∂ν) i = (∫ z in B₀, z i ∂ν) + (∫ z in A, z i ∂ν) := by
    rw [hsplit_set, setIntegral_union hdisj_set hmA hν_intB₀ hν_intA, PiLp.add_apply]
    have hi1 : (∫ z in B₀, z ∂ν) i = ∫ z in B₀, z i ∂ν := by
      simpa [proj_i] using (proj_i.integral_comp_comm hν_intB₀).symm
    have hi2 : (∫ z in A, z ∂ν) i = ∫ z in A, z i ∂ν := by
      simpa [proj_i] using (proj_i.integral_comp_comm hν_intA).symm
    rw [hi1, hi2]
  change dist (((n : ℝ) • ∫ z in B₁, z ∂(μs n)) i) ((∫ z in B₁, z ∂ν) i) < ε
  rw [Real.dist_eq, PiLp.smul_apply, smul_eq_mul, hsplit_μs, hsplit_ν, mul_add]
  have hann_dist : |(n : ℝ) * ∫ z in A, z i ∂(μs n) - ∫ z in A, z i ∂ν| < ε / 3 := by
    simpa [Real.dist_eq] using hann_n
  calc |((n : ℝ) * ∫ z in B₀, z i ∂(μs n) + (n : ℝ) * ∫ z in A, z i ∂(μs n)) -
          (∫ z in B₀, z i ∂ν + ∫ z in A, z i ∂ν)|
        = |((n : ℝ) * ∫ z in B₀, z i ∂(μs n)) - (∫ z in B₀, z i ∂ν) +
            ((n : ℝ) * ∫ z in A, z i ∂(μs n) - ∫ z in A, z i ∂ν)| := by congr 1; ring
    _ ≤ |(n : ℝ) * ∫ z in B₀, z i ∂(μs n) - ∫ z in B₀, z i ∂ν| +
          |(n : ℝ) * ∫ z in A, z i ∂(μs n) - ∫ z in A, z i ∂ν| := abs_add_le _ _
    _ ≤ (|(n : ℝ) * ∫ z in B₀, z i ∂(μs n)| + |∫ z in B₀, z i ∂ν|) +
          |(n : ℝ) * ∫ z in A, z i ∂(μs n) - ∫ z in A, z i ∂ν| :=
          add_le_add (abs_sub _ _) le_rfl
    _ < (ε / 3 + ε / 3) + ε / 3 := add_lt_add (add_lt_add hμs_B₀_bd hν_B₀_bd) hann_dist
    _ = ε := by ring

/-- Unshifted truncated drift convergence for `α ∈ (1, 2)` when `μ` is integrable with mean zero
and satisfies `HasMultivariateStableTail μ α Γ`. -/
theorem tendsto_truncatedDrift_unshifted_one_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (hmean : ∫ y : E, y ∂μ = 0) {α : ℝ} (hα : α ∈ Set.Ioo 1 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (htail : HasMultivariateStableTail μ α Γ) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) • ∫ z in {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) | ‖z‖ < 1},
        z ∂(μ.map ((stdOrthonormalBasis ℝ E).repr ∘ ((n : ℝ) ^ (-(1 / α)) • ·))))
      atTop (𝓝 (modifiedDrift (stableInfDivChar α Γ hΓ) 1)) := by
  let d := Module.finrank ℝ E
  let iso := (stdOrthonormalBasis ℝ E).repr
  let μs := scaledIsoMeasure μ α
  let c := stableInfDivChar α Γ hΓ
  let ν := radialLevyMeasure α Γ
  have hα02 : α ∈ Set.Ioo 0 2 := ⟨zero_lt_one.trans hα.1, hα.2⟩
  have hν_levy : IsLevyMeasure ν := radialLevyMeasure_isLevyMeasure hΓ
  have _ : ∀ n : ℕ, IsProbabilityMeasure (μs n) := isProbabilityMeasure_scaledIsoMeasure μ α
  have _ : ∀ n : ℕ, IsFiniteMeasure ((n : ℝ≥0∞) • μs n) := fun n ↦ ⟨by simp⟩
  have hvague : TendstoVagueAwayFromZero (fun n ↦ (n : ℝ≥0∞) • μs n) ν :=
    tendstoVagueAwayFromZero_of_hasMultivariateStableTail hα02 hΓ htail
  obtain ⟨M, hM, hbd⟩ := tail_rpow_le_of_hasMultivariateStableTail hα02.1 hΓ htail
  have hμs_int_id : ∀ n : ℕ, Integrable (id : Euc d → Euc d) (μs n) := fun n ↦ by
    let L : E →L[ℝ] Euc d := iso.toContinuousLinearMap.comp
      ((n : ℝ) ^ (-(1 / α)) • ContinuousLinearMap.id ℝ E)
    refine (integrable_map_measure aestronglyMeasurable_id
      (measurable_scaledIsoMap (E := E) α n).aemeasurable).mpr ?_
    exact L.integrable_comp hint
  have hμs_mean0 : ∀ n : ℕ, ∫ z : Euc d, z ∂(μs n) = 0 := fun n ↦ by
    let L : E →L[ℝ] Euc d := iso.toContinuousLinearMap.comp
      ((n : ℝ) ^ (-(1 / α)) • ContinuousLinearMap.id ℝ E)
    change ∫ z : Euc d, id z ∂(μ.map (scaledIsoMap (E := E) α n)) = 0
    rw [integral_map (measurable_scaledIsoMap (E := E) α n).aemeasurable aestronglyMeasurable_id]
    change ∫ y : E, L (id y) ∂μ = 0
    rw [L.integral_comp_comm hint]
    change L (∫ y : E, y ∂μ) = 0
    rw [hmean, map_zero]
  have hflip_μs : ∀ n : ℕ,
      (n : ℝ) • ∫ z in {z : Euc d | ‖z‖ < 1}, z ∂(μs n) =
        -((n : ℝ) • ∫ z in {z : Euc d | 1 ≤ ‖z‖}, z ∂(μs n)) := fun n ↦ by
    have hmG₁ : MeasurableSet {z : Euc d | 1 ≤ ‖z‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    have huniv : (Set.univ : Set (Euc d)) = {z | ‖z‖ < 1} ∪ {z | 1 ≤ ‖z‖} := by
      ext z; simp [lt_or_ge]
    have hdisj : Disjoint {z : Euc d | ‖z‖ < 1} {z | 1 ≤ ‖z‖} :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_ofPred_eq.mp h1).not_ge h2
    have hsum := setIntegral_union hdisj hmG₁ (hμs_int_id n).integrableOn
      (hμs_int_id n).integrableOn
    rw [← huniv, setIntegral_univ] at hsum
    have hmean_id : ∫ z : Euc d, id z ∂(μs n) = 0 := hμs_mean0 n
    rw [hmean_id] at hsum
    have heq : ∫ z in {z : Euc d | ‖z‖ < 1}, z ∂(μs n) =
        -∫ z in {z : Euc d | 1 ≤ ‖z‖}, z ∂(μs n) := eq_neg_of_add_eq_zero_left hsum.symm
    rw [heq, smul_neg]
  change Tendsto (fun n : ℕ ↦ (n : ℝ) • ∫ z in {z : Euc d | ‖z‖ < 1}, z ∂(μs n))
    atTop (𝓝 (modifiedDrift c 1))
  rw [modifiedDrift_eq_self_of_one c
      (by rw [stableInfDivChar_levyMeasure]; exact radialLevyMeasure_sphere_eq_zero hΓ 1),
    ← neg_neg c.drift, ← setIntegral_radialLevy_ge_one hα hΓ]
  simp_rw [hflip_μs]
  refine Tendsto.neg ?_
  let isoE := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  suffices hcoord : ∀ i : Fin d, Tendsto
      (fun n : ℕ ↦ ((n : ℝ) • ∫ z in {z : Euc d | 1 ≤ ‖z‖}, z ∂(μs n)) i)
      atTop (𝓝 ((∫ z in {z : Euc d | 1 ≤ ‖z‖}, z ∂ν) i)) by
    exact (isoE.symm.continuous.tendsto _).comp (tendsto_pi_nhds.mpr hcoord)
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hν_tail : Tendsto (fun k : ℕ ↦
      ∫ z in {z : Euc d | (k + 2 : ℝ) ≤ ‖z‖}, ‖z‖ ∂ν) atTop (𝓝 0) := by
    let g : ℕ → Euc d → ℝ := fun k z ↦ if (k + 2 : ℝ) ≤ ‖z‖ then ‖z‖ else 0
    have hdom_int : Integrable (fun z : Euc d ↦ {z : Euc d | 1 ≤ ‖z‖}.indicator norm z) ν :=
      (integrable_indicator_iff (isClosed_le continuous_const continuous_norm).measurableSet).mpr
        (integrableOn_norm_radialLevy_ge_one hα hΓ)
    have hg_meas : ∀ k, AEStronglyMeasurable (g k) ν := fun k ↦
      (Measurable.ite (isClosed_le continuous_const continuous_norm).measurableSet
        continuous_norm.measurable measurable_const).aestronglyMeasurable
    have hg_bd : ∀ k, ∀ᵐ z ∂ν, ‖g k z‖ ≤ {z : Euc d | 1 ≤ ‖z‖}.indicator norm z :=
      fun k ↦ ae_of_all _ fun z ↦ by
        dsimp only [g]
        split_ifs with hz
        · rw [Set.indicator_of_mem (show z ∈ {z | 1 ≤ ‖z‖} by change 1 ≤ ‖z‖; linarith),
            Real.norm_of_nonneg (norm_nonneg _)]
        · rw [norm_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    have hg_lim : ∀ᵐ z ∂ν, Tendsto (fun k ↦ g k z) atTop (𝓝 0) :=
      ae_of_all _ fun z ↦ by
        have hbase : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
        have hgt := hbase.eventually_gt_atTop ‖z‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hgt] with k hk
        dsimp only [g, Function.comp_def] at hk ⊢
        rw [ite_eq_right_iff.mpr (fun h ↦ (h.not_gt hk).elim)]
    have hlim : Tendsto (fun k : ℕ ↦ ∫ z : Euc d, g k z ∂ν) atTop (𝓝 0) := by
      simpa using tendsto_integral_of_dominated_convergence _ hg_meas hdom_int hg_bd hg_lim
    refine hlim.congr fun k ↦ ?_
    rw [← integral_indicator (isClosed_le continuous_const continuous_norm).measurableSet]; rfl
  have h1α : α - 1 > 0 := sub_pos.mpr hα.1
  have hmom_lim : Tendsto (fun k : ℕ ↦
      M * (2 ^ α + (α - 1)⁻¹) * (k + 2 : ℝ) ^ (1 - α)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (k + 2 : ℝ) ^ (-(α - 1))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h1α).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
    simpa [Function.comp_def, neg_sub] using hpow.const_mul (M * (2 ^ α + (α - 1)⁻¹))
  obtain ⟨K, hK1, hK2⟩ :=
    ((hν_tail.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and
      (hmom_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 3)))).exists
  let R : ℝ := K + 2
  have hR_ge : 1 ≤ R := by dsimp [R]; linarith
  let A : Set (Euc d) := {z | 1 ≤ ‖z‖ ∧ ‖z‖ < R}
  let T : Set (Euc d) := {z | R ≤ ‖z‖}
  let G : Set (Euc d) := {z | 1 ≤ ‖z‖}
  have hmA : MeasurableSet A :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hmT : MeasurableSet T := (isClosed_le continuous_const continuous_norm).measurableSet
  have hsplit_set : G = A ∪ T := by
    ext z; simp only [G, A, T, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨fun h1 ↦ (lt_or_ge ‖z‖ R).imp (fun h ↦ ⟨h1, h⟩) id,
      fun h ↦ h.elim And.left (fun h ↦ hR_ge.trans h)⟩
  have hdisj_set : Disjoint A T := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2
  let f : BoundedContinuousFunction (Euc d) ℂ :=
    { toFun := fun z ↦ (clampCoord d i R (by positivity) z : ℂ)
      continuous_toFun :=
        Complex.continuous_ofReal.comp (clampCoord d i R (by positivity)).continuous
      map_bounded' := ⟨2 * R, fun x y ↦ by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
        have hx : |clampCoord d i R (by positivity) x| ≤ R := by
          change |max (-R) (min R (x i))| ≤ R
          exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        have hy : |clampCoord d i R (by positivity) y| ≤ R := by
          change |max (-R) (min R (y i))| ≤ R
          exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        calc |_ - _| ≤ |_| + |_| := abs_sub _ _
          _ ≤ R + R := add_le_add hx hy
          _ = 2 * R := by ring⟩ }
  have hA_front : ν (frontier A) = 0 :=
    measure_mono_null (frontier_norm_annulus_subset 1 R)
      (measure_union_null (radialLevyMeasure_sphere_eq_zero hΓ 1)
        (radialLevyMeasure_sphere_eq_zero hΓ R))
  have hann_c : Tendsto (fun n : ℕ ↦ ∫ x in A, f x ∂((n : ℝ≥0∞) • μs n)) atTop
      (𝓝 (∫ x in A, f x ∂ν)) :=
    hvague.tendsto_setIntegral_complex hν_levy zero_lt_one hmA (fun _ hz ↦ hz.1) hA_front f
  have hann_r : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ x in A, x i ∂(μs n)) atTop
      (𝓝 (∫ x in A, x i ∂ν)) := by
    have hre := (Complex.continuous_re.tendsto _).comp hann_c
    have h_lhs : ∀ n : ℕ, (∫ x in A, f x ∂((n : ℝ≥0∞) • μs n)).re =
        (n : ℝ) * ∫ x in A, x i ∂(μs n) := fun n ↦ by
      have hf_eq : Set.EqOn (fun x : Euc d ↦ (f x).re) (fun x : Euc d ↦ x i) A :=
        fun x hx ↦ by
          change ((clampCoord d i R (by positivity) x : ℝ) : ℂ).re = _
          rw [Complex.ofReal_re, clampCoord_apply_of_norm_le i (by positivity) hx.2.le]
      have hre_int : (∫ x in A, f x ∂((n : ℝ≥0∞) • μs n)).re =
          ∫ x in A, (f x).re ∂((n : ℝ≥0∞) • μs n) := by
        simpa using (Complex.reCLM.integral_comp_comm
          (f.integrable (((n : ℝ≥0∞) • μs n).restrict A))).symm
      rw [hre_int, setIntegral_congr_fun hmA hf_eq, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_natCast, smul_eq_mul]
    have h_rhs : (∫ x in A, f x ∂ν).re = ∫ x in A, x i ∂ν := by
      have hν_fin : IsFiniteMeasure (ν.restrict A) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (fun (z : Euc d) (hz : z ∈ A) ↦ hz.1)).trans_lt
          (hν_levy.measure_norm_ge_lt_top zero_lt_one)⟩
      have hf_eq : Set.EqOn (fun x : Euc d ↦ (f x).re) (fun x : Euc d ↦ x i) A :=
        fun x hx ↦ by
          change ((clampCoord d i R (by positivity) x : ℝ) : ℂ).re = _
          rw [Complex.ofReal_re, clampCoord_apply_of_norm_le i (by positivity) hx.2.le]
      have hre_int : (∫ x in A, f x ∂ν).re = ∫ x in A, (f x).re ∂ν := by
        simpa using (Complex.reCLM.integral_comp_comm (f.integrable (ν.restrict A))).symm
      rw [hre_int, setIntegral_congr_fun hmA hf_eq]
    rw [h_rhs] at hre
    exact hre.congr (fun n ↦ h_lhs n)
  have hν_intG : IntegrableOn (fun z : Euc d ↦ z) G ν :=
    (integrableOn_norm_radialLevy_ge_one hα hΓ).mono' aestronglyMeasurable_id
      (ae_of_all _ fun _ ↦ le_rfl)
  have hν_intA : IntegrableOn (fun z : Euc d ↦ z) A ν := hν_intG.mono_set (fun _ hz ↦ hz.1)
  have hν_intT : IntegrableOn (fun z : Euc d ↦ z) T ν :=
    hν_intG.mono_set (fun _ hz ↦ hR_ge.trans hz)
  let proj_i : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hν_T_bd : |∫ z in T, z i ∂ν| < ε / 3 := by
    have h1 : |∫ z in T, z i ∂ν| ≤ ∫ z in T, ‖z‖ ∂ν := by
      calc |∫ z in T, z i ∂ν| = ‖∫ z in T, z i ∂ν‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in T, ‖z i‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ z in T, ‖z‖ ∂ν :=
            setIntegral_mono_on (proj_i.integrable_comp hν_intT).norm
              ((integrableOn_norm_radialLevy_ge_one hα hΓ).mono_set
                (fun _ hz ↦ hR_ge.trans hz)) hmT fun z _ ↦ by
                  rw [Real.norm_eq_abs]; exact abs_apply_le_norm z i
    exact h1.trans_lt hK1
  filter_upwards [hann_r.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))]
    with n hann_n
  have hμs_intG : IntegrableOn (fun z : Euc d ↦ z) G (μs n) := (hμs_int_id n).integrableOn
  have hμs_intA : IntegrableOn (fun z : Euc d ↦ z) A (μs n) :=
    hμs_intG.mono_set (fun _ hz ↦ hz.1)
  have hμs_intT : IntegrableOn (fun z : Euc d ↦ z) T (μs n) :=
    hμs_intG.mono_set (fun _ hz ↦ hR_ge.trans hz)
  have hμs_T_bd : |(n : ℝ) * ∫ z in T, z i ∂(μs n)| < ε / 3 := by
    have hmom := nat_mul_setIntegral_norm_ge_le hint hα hM hbd n hR_ge
    change (n : ℝ) * ∫ z in T, ‖z‖ ∂(μs n) ≤ M * (2 ^ α + (α - 1)⁻¹) * R ^ (1 - α) at hmom
    have h1 : |∫ z in T, z i ∂(μs n)| ≤ ∫ z in T, ‖z‖ ∂(μs n) := by
      calc |∫ z in T, z i ∂(μs n)| = ‖∫ z in T, z i ∂(μs n)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ z in T, ‖z i‖ ∂(μs n) := norm_integral_le_integral_norm _
        _ ≤ ∫ z in T, ‖z‖ ∂(μs n) :=
            setIntegral_mono_on (proj_i.integrable_comp hμs_intT).norm
              (hμs_intT.norm) hmT fun z _ ↦ by
                rw [Real.norm_eq_abs]; exact abs_apply_le_norm z i
    calc |(n : ℝ) * ∫ z in T, z i ∂(μs n)|
          = (n : ℝ) * |∫ z in T, z i ∂(μs n)| := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) * ∫ z in T, ‖z‖ ∂(μs n) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)
      _ ≤ M * (2 ^ α + (α - 1)⁻¹) * R ^ (1 - α) := hmom
      _ < ε / 3 := hK2
  have hsplit_μs : (∫ z in G, z ∂(μs n)) i =
      (∫ z in A, z i ∂(μs n)) + (∫ z in T, z i ∂(μs n)) := by
    rw [hsplit_set, setIntegral_union hdisj_set hmT hμs_intA hμs_intT, PiLp.add_apply]
    have hi1 : (∫ z in A, z ∂(μs n)) i = ∫ z in A, z i ∂(μs n) := by
      simpa [proj_i] using (proj_i.integral_comp_comm hμs_intA).symm
    have hi2 : (∫ z in T, z ∂(μs n)) i = ∫ z in T, z i ∂(μs n) := by
      simpa [proj_i] using (proj_i.integral_comp_comm hμs_intT).symm
    rw [hi1, hi2]
  have hsplit_ν : (∫ z in G, z ∂ν) i = (∫ z in A, z i ∂ν) + (∫ z in T, z i ∂ν) := by
    rw [hsplit_set, setIntegral_union hdisj_set hmT hν_intA hν_intT, PiLp.add_apply]
    have hi1 : (∫ z in A, z ∂ν) i = ∫ z in A, z i ∂ν := by
      simpa [proj_i] using (proj_i.integral_comp_comm hν_intA).symm
    have hi2 : (∫ z in T, z ∂ν) i = ∫ z in T, z i ∂ν := by
      simpa [proj_i] using (proj_i.integral_comp_comm hν_intT).symm
    rw [hi1, hi2]
  change dist (((n : ℝ) • ∫ z in G, z ∂(μs n)) i) ((∫ z in G, z ∂ν) i) < ε
  rw [Real.dist_eq, PiLp.smul_apply, smul_eq_mul, hsplit_μs, hsplit_ν, mul_add]
  have hann_dist : |(n : ℝ) * ∫ z in A, z i ∂(μs n) - ∫ z in A, z i ∂ν| < ε / 3 := by
    simpa [Real.dist_eq] using hann_n
  calc |((n : ℝ) * ∫ z in A, z i ∂(μs n) + (n : ℝ) * ∫ z in T, z i ∂(μs n)) -
          (∫ z in A, z i ∂ν + ∫ z in T, z i ∂ν)|
        = |((n : ℝ) * ∫ z in A, z i ∂(μs n) - ∫ z in A, z i ∂ν) +
            ((n : ℝ) * ∫ z in T, z i ∂(μs n) - ∫ z in T, z i ∂ν)| := by congr 1; ring
    _ ≤ |(n : ℝ) * ∫ z in A, z i ∂(μs n) - ∫ z in A, z i ∂ν| +
          |(n : ℝ) * ∫ z in T, z i ∂(μs n) - ∫ z in T, z i ∂ν| := abs_add_le _ _
    _ ≤ |(n : ℝ) * ∫ z in A, z i ∂(μs n) - ∫ z in A, z i ∂ν| +
          (|(n : ℝ) * ∫ z in T, z i ∂(μs n)| + |∫ z in T, z i ∂ν|) :=
          add_le_add le_rfl (abs_sub _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add hann_dist (add_lt_add hμs_T_bd hν_T_bd)
    _ = ε := by ring

end UncenteredDrift

end ProbabilityTheory

end
