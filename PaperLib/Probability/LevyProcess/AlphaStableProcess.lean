module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ParametricStable
public import PaperLib.Probability.SkorokhodSpace.Cylindrical
public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Exponent
public import TauCeti.Probability.Distributions.Stable.LevyMeasure

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral
import TauCeti.Probability.Distributions.Stable.LevyKhintchine
import TauCeti.Probability.Distributions.Stable.SmallJump.Basic
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Canonical Strictly `α`-Stable Spectrally One-Sided Lévy Processes

Construction of canonical càdlàg strictly `α`-stable spectrally positive and spectrally negative
Lévy processes for `1 < α < 2` and scale `c₀ > 0` on the Poisson random measure space
`Measure (ℝ × ℝ)` via the Lévy–Itô decomposition, together with exact characteristic functions,
marginal `TauCeti.Probability.stableMeasure` laws, and measurable Skorokhod $\mathcal{D}[0, 1]$
restrictions.

## Main declarations

- `strictlyAlphaStableLevyMeasure`, `strictlyAlphaStableIntensity`, `strictlyAlphaStableLaw`
- `strictlyAlphaStablePosProcess`, `strictlyAlphaStableNegProcess`
- `isSpectrallyPositiveLevyProcess_strictlyAlphaStablePosProcess`,
  `isSpectrallyNegativeLevyProcess_strictlyAlphaStableNegProcess`
- `charFun_map_strictlyAlphaStablePosProcess`, `charFun_map_strictlyAlphaStableNegProcess`
- `hasLaw_strictlyAlphaStablePosProcess`, `hasLaw_strictlyAlphaStableNegProcess`
- `strictlyAlphaStablePosD01`, `strictlyAlphaStableNegD01`,
  `measurable_strictlyAlphaStablePosD01`, `measurable_strictlyAlphaStableNegD01`
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability (stableLevyMeasure stableLevyDensity stableMeasure
  stableCharacteristicExponent stableS1Location IsPoissonRandomMeasure compoundPoissonMeasure
  finitePoissonLaw)
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

namespace ProbabilityTheory

section StableIntensity
/-- The scaled spectrally positive `α`-stable Lévy measure
`ENNReal.ofReal c₀ • TauCeti.Probability.stableLevyMeasure α 1`. -/
def strictlyAlphaStableLevyMeasure (α c₀ : ℝ) : Measure ℝ :=
  ENNReal.ofReal c₀ • stableLevyMeasure α 1
theorem strictlyAlphaStableLevyMeasure_def (α c₀ : ℝ) :
    strictlyAlphaStableLevyMeasure α c₀ = ENNReal.ofReal c₀ • stableLevyMeasure α 1 := rfl

/-- Every `strictlyAlphaStableLevyMeasure α c₀` is `σ`-finite. -/
instance instSigmaFiniteStrictlyAlphaStableLevyMeasure (α c₀ : ℝ) :
    SigmaFinite (strictlyAlphaStableLevyMeasure α c₀) := by
  change SigmaFinite ((Real.toNNReal c₀ : ℝ≥0) • stableLevyMeasure α 1); infer_instance

/-- Space-time intensity `(volume.restrict (Ioi 0)).prod (strictlyAlphaStableLevyMeasure α c₀)`
for the canonical strictly `α`-stable Poisson random measure. -/
def strictlyAlphaStableIntensity (α c₀ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (strictlyAlphaStableLevyMeasure α c₀)
theorem strictlyAlphaStableIntensity_def (α c₀ : ℝ) : strictlyAlphaStableIntensity α c₀ =
    (volume.restrict (Ioi (0 : ℝ))).prod (strictlyAlphaStableLevyMeasure α c₀) := rfl

/-- Every `strictlyAlphaStableIntensity α c₀` is `σ`-finite. -/
instance instSigmaFiniteStrictlyAlphaStableIntensity (α c₀ : ℝ) :
    SigmaFinite (strictlyAlphaStableIntensity α c₀) := by
  rw [strictlyAlphaStableIntensity_def]; infer_instance

/-- Canonical Poisson random measure law on `Measure (ℝ × ℝ)` driving the strictly `α`-stable
spectrally one-sided Lévy processes. -/
def strictlyAlphaStableLaw (α c₀ : ℝ) : Measure (Measure (ℝ × ℝ)) :=
  (strictlyAlphaStableIntensity α c₀).poissonLaw
theorem strictlyAlphaStableLaw_def (α c₀ : ℝ) :
    strictlyAlphaStableLaw α c₀ = (strictlyAlphaStableIntensity α c₀).poissonLaw := rfl

/-- `strictlyAlphaStableLaw α c₀` is always a probability measure. -/
instance instIsProbabilityMeasureStrictlyAlphaStableLaw (α c₀ : ℝ) :
    IsProbabilityMeasure (strictlyAlphaStableLaw α c₀) := by
  rw [strictlyAlphaStableLaw_def]; infer_instance
private theorem stableLevyMeasure_one_Iic_zero (α : ℝ) : stableLevyMeasure α 1 (Iic 0) = 0 := by
  rw [TauCeti.Probability.stableLevyMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ ?_
  by_cases h0 : x = 0; · simp [h0]
  by_cases hα : 0 < α ∧ α < 2
  · rw [TauCeti.Probability.stableLevyDensity_of_ne_zero hα (by norm_num) h0,
      ite_eq_right (not_lt.mpr hx)]; simp
  · simp [TauCeti.Probability.stableLevyDensity_eq_zero_of_not fun h ↦ hα ⟨h.1, h.2.1⟩]
theorem strictlyAlphaStableLevyMeasure_Iic_zero (α c₀ : ℝ) :
    strictlyAlphaStableLevyMeasure α c₀ (Iic 0) = 0 := by
  simp [strictlyAlphaStableLevyMeasure_def, stableLevyMeasure_one_Iic_zero]
theorem strictlyAlphaStableLevyMeasure_Ioi_lt_top {α c₀ ε : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hε : 0 < ε) : strictlyAlphaStableLevyMeasure α c₀ (Ioi ε) < ∞ := by
  rw [strictlyAlphaStableLevyMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    TauCeti.Probability.stableLevyMeasure_Ioi ⟨by linarith, hα2⟩ (by norm_num) hε]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
theorem strictlyAlphaStableLevyMeasure_Ioc_lt_top {α c₀ a b : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (ha : 0 < a) : strictlyAlphaStableLevyMeasure α c₀ (Ioc a b) < ∞ :=
  (measure_mono Ioc_subset_Ioi_self).trans_lt (strictlyAlphaStableLevyMeasure_Ioi_lt_top hα1 hα2 ha)
private theorem integrableOn_sq_stableLevyMeasure_Ioc {α r : ℝ} (hα2 : α < 2) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc 0 r) (stableLevyMeasure α 1) := by
  refine ((TauCeti.Probability.integrableOn_abs_rpow_stableLevyMeasure (α := α) (β := 1) (q := 2)
      hα2 (max r 0 + 1)).mono_set fun x hx ↦ ?_).congr_fun
    (fun x hx ↦ by dsimp only; rw [abs_of_pos hx.1, Real.rpow_two]) measurableSet_Ioc
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2, le_max_left r 0]
private theorem integral_sq_stableLevyMeasure_Ioc {α r : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hr : 0 ≤ r) : ∫ x in Ioc (0 : ℝ) r, x ^ 2 ∂stableLevyMeasure α 1 =
      2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi) * r ^ (2 - α) / (2 - α) := by
  have hsymm : (Ioc (0 : ℝ) r : Set ℝ) =ᵐ[stableLevyMeasure α 1] Metric.ball (0 : ℝ) r :=
    ae_eq_set.mpr ⟨measure_mono_null (t := {r}) (fun x hx ↦ le_antisymm hx.1.2 (le_of_not_gt
        fun hxr ↦ hx.2 (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1.1] using hxr)))
        (measure_singleton r), measure_mono_null (t := Iic (0 : ℝ)) (fun x hx ↦ by
        by_contra hpos; have hx0 : 0 < x := lt_of_not_ge hpos
        exact hx.2 ⟨hx0, (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx0] using hx.1 :
          x < r).le⟩) (stableLevyMeasure_one_Iic_zero α)⟩
  rw [setIntegral_congr_set hsymm, ← TauCeti.Probability.integral_abs_rpow_stableLevyMeasure_ball
    (α := α) (β := 1) (q := 2) ⟨by linarith, hα2⟩ (by norm_num) hα2 hr]
  exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by rw [Real.rpow_two, sq_abs]
theorem integrableOn_sq_strictlyAlphaStableLevyMeasure_Ioc {α c₀ r : ℝ} (hα2 : α < 2) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2) (Ioc 0 r) (strictlyAlphaStableLevyMeasure α c₀) := by
  rw [strictlyAlphaStableLevyMeasure_def, IntegrableOn, Measure.restrict_smul]
  exact (integrableOn_sq_stableLevyMeasure_Ioc hα2).smul_measure ENNReal.ofReal_ne_top
theorem integral_sq_strictlyAlphaStableLevyMeasure_Ioc {α c₀ r : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (hc₀ : 0 ≤ c₀) (hr : 0 ≤ r) : ∫ x in Ioc (0 : ℝ) r, x ^ 2 ∂strictlyAlphaStableLevyMeasure α c₀ =
      c₀ * (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi) *
        r ^ (2 - α) / (2 - α)) := by
  rw [strictlyAlphaStableLevyMeasure_def, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal hc₀, smul_eq_mul, integral_sq_stableLevyMeasure_Ioc hα1 hα2 hr]
theorem integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi {α c₀ ε : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ ↦ x) (Ioi ε) (strictlyAlphaStableLevyMeasure α c₀) := by
  rw [strictlyAlphaStableLevyMeasure_def, IntegrableOn, Measure.restrict_smul]
  refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
  rw [TauCeti.Probability.stableLevyMeasure_def, restrict_withDensity measurableSet_Ioi,
    integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_stableLevyDensity_apply α 1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine IntegrableOn.congr_fun (((integrableOn_Ioi_rpow_iff (s := -α) hε).mpr
      (by linarith)).const_mul (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi)))
    (fun x (hx : ε < x) ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hε.trans hx
  simp only [ENNReal.toReal_ofReal (TauCeti.Probability.stableLevyDensity_nonneg α 1 x),
    smul_eq_mul]
  rw [TauCeti.Probability.stableLevyDensity_of_ne_zero ⟨by linarith, hα2⟩ (by norm_num) hxpos.ne',
    ite_eq_left hxpos, abs_of_pos hxpos, show x ^ (-(α + 1)) = x ^ (-α) * x⁻¹ by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hxpos]; congr 1; ring]
  field_simp [hxpos.ne']; ring
end StableIntensity

section PrmBandCompoundPoisson
/-- Raw jump-sum process on `(0, t] × B` for a Poisson random measure configuration `ω`. -/
def prmBandJumpSum (B : Set ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  if 0 ≤ t then (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal else 0

/-- Compensated jump-sum process on `(0, t] × B` with drift `t * ∫ x in B, x ∂ν`. -/
def prmCompBand (ν : Measure ℝ) (B : Set ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  if 0 ≤ t then (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal - t * ∫ x in B, x ∂ν else 0
theorem prmBandJumpSum_def (B : Set ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : prmBandJumpSum B t ω =
    if 0 ≤ t then (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal else 0 := rfl
theorem prmCompBand_def (ν : Measure ℝ) (B : Set ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    prmCompBand ν B t ω = if 0 ≤ t then
      (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal - t * ∫ x in B, x ∂ν else 0 := rfl
@[simp, grind =] theorem prmBandJumpSum_zero (B : Set ℝ) (ω : Measure (ℝ × ℝ)) :
    prmBandJumpSum B 0 ω = 0 := by simp [prmBandJumpSum_def]
@[simp, grind =] theorem prmCompBand_zero (ν : Measure ℝ) (B : Set ℝ) (ω : Measure (ℝ × ℝ)) :
    prmCompBand ν B 0 ω = 0 := by simp [prmCompBand_def]
private theorem isPRM_poissonLaw {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ] :
    IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ ↦ Measure.laplaceFunctional_poissonLaw Λ
private theorem measurable_prmLinteg {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω : Measure (ℝ × ℝ) ↦ ∫⁻ p in A, ENNReal.ofReal p.2 ∂ω) := by
  simpa only [lintegral_indicator hA, comp_apply] using Measure.measurable_lintegral
    ((ENNReal.measurable_ofReal.comp measurable_snd).indicator hA)
private theorem prmLinteg_ne_top_of_le {B : Set ℝ} {t u : ℝ} (htu : t ≤ u)
    {ω : Measure (ℝ × ℝ)} (h : ∫⁻ p in Ioc (0 : ℝ) u ×ˢ B, ENNReal.ofReal p.2 ∂ω < ∞) :
    ∫⁻ p in Ioc (0 : ℝ) t ×ˢ B, ENNReal.ofReal p.2 ∂ω ≠ ∞ :=
  ((lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right htu) Subset.rfl)).trans_lt h).ne
private theorem lintegral_restrict_Ioc_prod {B : Set ℝ} (hB : MeasurableSet B) (s t : ℝ)
    (ω : Measure (ℝ × ℝ)) : ∫⁻ p in univ ×ˢ B, ENNReal.ofReal p.2 ∂(ω.restrict (Ioc s t ×ˢ univ)) =
      ∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hB), Set.prod_inter_prod, univ_inter,
    inter_univ]

/-- Pointwise measurability of the compensated PRM jump sum on a measurable jump band. -/
theorem measurable_prmCompBand {ν : Measure ℝ} {B : Set ℝ} (hB : MeasurableSet B) (t : ℝ) :
    Measurable (prmCompBand ν B t) := by
  by_cases ht : 0 ≤ t
  · rw [show prmCompBand ν B t = fun ω ↦ (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal -
        t * ∫ x in B, x ∂ν from funext fun ω ↦ by rw [prmCompBand_def, ite_eq_left ht]]
    exact (measurable_prmLinteg (measurableSet_Ioc.prod hB)).ennreal_toReal.sub measurable_const
  · rw [show prmCompBand ν B t = fun _ ↦ 0 from funext fun ω ↦ by simp [prmCompBand_def, ht]]
    exact measurable_const
private theorem hasLaw_lintegral_toReal_finitePoissonLaw {r : ℝ≥0} {Q : Measure ℝ}
    [IsProbabilityMeasure Q] (hQ0 : Q (Iio 0) = 0) :
    HasLaw (fun ξ : Measure ℝ ↦ (∫⁻ x, ENNReal.ofReal x ∂ξ).toReal)
      (compoundPoissonMeasure r Q) (finitePoissonLaw r Q) := by
  have hm_eval : Measurable (fun ξ : Measure ℝ ↦ (∫⁻ x, ENNReal.ofReal x ∂ξ).toReal) :=
    (Measure.measurable_lintegral ENNReal.measurable_ofReal).ennreal_toReal
  have hm_sum : Measurable (fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, Measure.dirac (p.2 i)) :=
    measurable_from_prod_countable_right fun n ↦ Finset.measurable_sum (Finset.range n) fun i _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply i)
  refine ⟨hm_eval.aemeasurable, ?_⟩
  rw [TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi, Measure.map_map hm_eval hm_sum,
    Measure.map_congr (g := fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, p.2 i) ?_,
    TauCeti.Probability.map_sum_range_prod_poissonMeasure]
  have hnn_pi : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q), ∀ i : ℕ, 0 ≤ x i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval_infinitePi _ i).quasiMeasurePreserving.ae
      (by rw [ae_iff]; exact measure_mono_null (fun y hy ↦ not_le.mp hy) hQ0)
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hnn_pi] with
    ⟨n, x⟩ hx
  have hsum : ∫⁻ y, ENNReal.ofReal y ∂(∑ i ∈ Finset.range n, Measure.dirac (x i)) =
      ∑ i ∈ Finset.range n, ENNReal.ofReal (x i) := by
    classical induction Finset.range n using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure,
        lintegral_dirac' _ ENNReal.measurable_ofReal, ih]
  simp only [comp_apply, hsum, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (hx i)
private theorem prmLinteg_Ioc_toReal_sub {B : Set ℝ} (hB : MeasurableSet B) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) {ω : Measure (ℝ × ℝ)}
    (ht_fin : ∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω ≠ ∞) :
    (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal -
        (∫⁻ p in Ioc 0 s ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal =
      (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal := by
  have hadd : ∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω =
      (∫⁻ p in Ioc 0 s ×ˢ B, ENNReal.ofReal p.2 ∂ω) +
        ∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω := by
    rw [show Ioc 0 t ×ˢ B = (Ioc 0 s ×ˢ B) ∪ (Ioc s t ×ˢ B) by
          rw [← union_prod, Ioc_union_Ioc_eq_Ioc hs hst],
      lintegral_union (measurableSet_Ioc.prod hB) (Set.disjoint_prod.mpr (Or.inl
        (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc _ _) (h2 : _ ∈ Ioc _ _) ↦ not_lt_of_ge h1.2 h2.1)))]
  rw [hadd, ENNReal.toReal_add (fun h ↦ ht_fin (by rw [hadd, h, top_add]))
    (fun h ↦ ht_fin (by rw [hadd, h, add_top])), add_sub_cancel_left]
private theorem hasLaw_prmJumpSum_Ioc {ν : Measure ℝ} [SigmaFinite ν] {B : Set ℝ}
    (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBfin : ν B < ∞) {s t : ℝ} (hs : 0 ≤ s) :
    HasLaw (fun ω : Measure (ℝ × ℝ) ↦ (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal)
      (compoundPoissonMeasure (((ENNReal.ofReal (t - s) • ν.restrict B) univ).toNNReal)
        (ProbabilityTheory.cond (ENNReal.ofReal (t - s) • ν.restrict B) univ))
      (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod ν
  let A : Set (ℝ × ℝ) := Ioc s t ×ˢ B; let μ : Measure ℝ := ENNReal.ofReal (t - s) • ν.restrict B
  have hmap_int : (Λ.restrict A).map Prod.snd = μ := by
    ext U hU; rw [Measure.map_apply measurable_snd hU, Measure.restrict_apply (measurable_snd hU),
      show Prod.snd ⁻¹' U ∩ A = Ioc s t ×ˢ (U ∩ B) by ext ⟨a, b⟩; simp [A]; tauto,
      Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)),
      Real.volume_Ioc, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hU]
  have hμfin : μ univ < ∞ := by
    simpa [μ, FunLike.coe_smul] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
  have hPRM_snd : IsPoissonRandomMeasure Λ.poissonLaw (fun ω ↦ (ω.restrict A).map Prod.snd) μ :=
    hmap_int ▸ ((isPRM_poissonLaw Λ).restrict (measurableSet_Ioc.prod hB)).map measurable_snd
  rw [show (fun ω : Measure (ℝ × ℝ) ↦ (∫⁻ p in A, ENNReal.ofReal p.2 ∂ω).toReal) =
      (fun ξ ↦ (∫⁻ x, ENNReal.ofReal x ∂ξ).toReal) ∘ (fun ω ↦ (ω.restrict A).map Prod.snd) from
    funext fun ω ↦ by simp [A, lintegral_map ENNReal.measurable_ofReal measurable_snd]]
  by_cases hμ0 : μ univ = 0
  · rw [hμ0, ENNReal.toNNReal_zero, TauCeti.Probability.compoundPoissonMeasure_zero]
    have h0 := hPRM_snd.hasLaw MeasurableSet.univ (by simp [hμ0])
    rw [hμ0, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
      Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero] at h0
    exact hasLaw_dirac_of_ae_eq (((ae_map_iff h0.aemeasurable (measurableSet_singleton 0)).mp
      (by rw [h0.map_eq]; simp)).mono fun ω hω ↦ by simp [Measure.measure_univ_eq_zero.mp hω])
  · have : IsFiniteMeasure μ := ⟨hμfin⟩
    have : IsProbabilityMeasure (ProbabilityTheory.cond μ univ) := cond_isProbabilityMeasure hμ0
    have hPRM_fin : IsPoissonRandomMeasure
        (finitePoissonLaw (μ univ).toNNReal (ProbabilityTheory.cond μ univ)) id μ := by
      have hsmul : ((μ univ).toNNReal : ℝ≥0∞) • ProbabilityTheory.cond μ univ = μ := by
        rw [ProbabilityTheory.cond, Measure.restrict_univ, smul_smul, ENNReal.coe_toNNReal hμfin.ne,
          ENNReal.mul_inv_cancel hμ0 hμfin.ne, one_smul]
      simpa only [hsmul] using TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw
        (μ univ).toNNReal (ProbabilityTheory.cond μ univ)
    have hcond0 : ProbabilityTheory.cond μ univ (Iio 0) = 0 := by
      rw [ProbabilityTheory.cond_apply MeasurableSet.univ, univ_inter]
      have hemp : Iio (0 : ℝ) ∩ B = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x ⟨h1, h2⟩ ↦ not_lt_of_ge h1.le (hBpos h2)
      simp [μ, Measure.restrict_apply measurableSet_Iio, hemp]
    exact ((hPRM_snd.identDistrib hPRM_fin).symm.comp
      (Measure.measurable_lintegral ENNReal.measurable_ofReal).ennreal_toReal).hasLaw
      (hasLaw_lintegral_toReal_finitePoissonLaw hcond0)
private theorem charFun_map_prmJumpSum_Ioc {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBfin : ν B < ∞)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (u : ℝ) :
    charFun ((((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw).map
        (fun ω : Measure (ℝ × ℝ) ↦ (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal)) u =
      Complex.exp ((t - s : ℝ) * ∫ x in B, (Complex.exp ((u * x : ℝ) * Complex.I) - 1) ∂ν) := by
  let μ : Measure ℝ := ENNReal.ofReal (t - s) • ν.restrict B
  have : IsFiniteMeasure μ :=
    ⟨by simpa [μ, FunLike.coe_smul] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin⟩
  rw [(hasLaw_prmJumpSum_Ioc hB hBpos hBfin hs).map_eq,
    TauCeti.Probability.charFun_compoundPoissonMeasure_cond μ u]
  congr 1; simp only [μ, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hst),
    Complex.real_smul, Real.inner_apply]
  congr 1; exact setIntegral_congr_fun hB fun x _ ↦ by rw [mul_comm x u]
private theorem prmJumpSum_Ioc_moments {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBfin : ν B < ∞)
    (hBint : IntegrableOn id B ν) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (Integrable (fun ω ↦ (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal)
        (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) ∧
      ∫ ω, (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal
          ∂(((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) = (t - s) * ∫ x in B, x ∂ν) ∧
      (IntegrableOn (fun x : ℝ ↦ x ^ 2) B ν →
        MemLp (fun ω ↦ (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal) 2
            (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) ∧
          variance (fun ω ↦ (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal)
              (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) =
            (t - s) * ∫ x in B, x ^ 2 ∂ν) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw
  let J : Measure (ℝ × ℝ) → ℝ := fun ω ↦ (∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal
  let μ : Measure ℝ := ENNReal.ofReal (t - s) • ν.restrict B
  have hμfin : μ univ < ∞ := by
    simpa [μ, FunLike.coe_smul] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
  have : IsFiniteMeasure μ := ⟨hμfin⟩; have hlaw := hasLaw_prmJumpSum_Ioc hB hBpos hBfin hs (t := t)
  have hμ_int (g : ℝ → ℝ) : ∫ x, g x ∂μ = (t - s) * ∫ x in B, g x ∂ν := by
    simp [μ, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hst), smul_eq_mul]
  by_cases hμ0 : μ univ = 0
  · have hlaw0 : HasLaw J (Measure.dirac 0) P := by simpa [J, P, μ, hμ0] using hlaw
    have hd1 : Integrable id (P.map J) := hlaw0.map_eq ▸ integrable_dirac (by simp)
    have hd2 : MemLp id 2 (P.map J) := by
      rw [hlaw0.map_eq, memLp_two_iff_integrable_sq aestronglyMeasurable_id]
      exact integrable_dirac (by simp)
    exact ⟨⟨(integrable_map_measure hd1.aestronglyMeasurable hlaw0.aemeasurable).mp hd1, by
        rw [hlaw0.integral_eq, integral_dirac, ← hμ_int (fun x ↦ x)]
        simp [Measure.measure_univ_eq_zero.mp hμ0]⟩,
      fun _ ↦ ⟨(memLp_map_measure_iff hd2.aestronglyMeasurable hlaw0.aemeasurable).mp hd2, by
        rw [hlaw0.variance_eq, variance_dirac, ← hμ_int (fun x ↦ x ^ 2)]
        simp [Measure.measure_univ_eq_zero.mp hμ0]⟩⟩
  · have : IsProbabilityMeasure (ProbabilityTheory.cond μ univ) := cond_isProbabilityMeasure hμ0
    have hcond_sc (g : ℝ → ℝ) : ((μ univ).toNNReal : ℝ) * ∫ x, g x ∂ProbabilityTheory.cond μ univ =
        (t - s) * ∫ x in B, g x ∂ν := by
      rw [ENNReal.coe_toNNReal_eq_toReal, ProbabilityTheory.cond, Measure.restrict_univ,
        integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hμ0, hμfin.ne⟩), one_mul, hμ_int]
    have hcond1 : Integrable id (ProbabilityTheory.cond μ univ) := by
      rw [ProbabilityTheory.cond, Measure.restrict_univ]
      exact (hBint.smul_measure ENNReal.ofReal_ne_top).smul_measure (ENNReal.inv_ne_top.mpr hμ0)
    have hm1 := hlaw.map_eq ▸ TauCeti.Probability.integrable_id_compoundPoissonMeasure hcond1
      (μ univ).toNNReal
    refine ⟨⟨(integrable_map_measure hm1.aestronglyMeasurable hlaw.aemeasurable).mp hm1, by
        rw [TauCeti.Probability.integral_of_hasLaw_compoundPoissonMeasure hcond1 hlaw, smul_eq_mul]
        exact hcond_sc (fun x ↦ x)⟩, fun hBsq ↦ ?_⟩
    have hcond2 : MemLp id 2 (ProbabilityTheory.cond μ univ) := by
      rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, ProbabilityTheory.cond,
        Measure.restrict_univ]
      exact (hBsq.smul_measure ENNReal.ofReal_ne_top).smul_measure (ENNReal.inv_ne_top.mpr hμ0)
    have hm2 := hlaw.map_eq ▸ TauCeti.Probability.memLp_two_id_compoundPoissonMeasure hcond2
      (μ univ).toNNReal
    exact ⟨(memLp_map_measure_iff hm2.aestronglyMeasurable hlaw.aemeasurable).mp hm2, by
      rw [TauCeti.Probability.variance_of_hasLaw_compoundPoissonMeasure hlaw]
      exact hcond_sc (fun x ↦ x ^ 2)⟩
private theorem prmCompBand_moments {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBfin : ν B < ∞)
    (hBint : IntegrableOn id B ν) {t : ℝ} (ht : 0 ≤ t) :
    (Integrable (prmCompBand ν B t) (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) ∧
      ∫ ω, prmCompBand ν B t ω ∂(((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) = 0) ∧
      (IntegrableOn (fun x : ℝ ↦ x ^ 2) B ν →
        MemLp (prmCompBand ν B t) 2 (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) ∧
          ∫ ω, (prmCompBand ν B t ω) ^ 2 ∂(((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) =
            t * ∫ x in B, x ^ 2 ∂ν) := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw
  have hm := prmJumpSum_Ioc_moments hB hBpos hBfin hBint le_rfl ht; have hi := hm.1
  rw [sub_zero] at hi
  have hcb : prmCompBand ν B t = (fun ω ↦ (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal) -
      fun _ ↦ t * ∫ x in B, x ∂ν := funext fun ω ↦ by simp [prmCompBand_def, ht]
  refine ⟨⟨hcb ▸ hi.1.sub (integrable_const _), by
    rw [hcb]; simpa [hi.2, integral_const, probReal_univ] using
      integral_sub hi.1 (integrable_const (t * ∫ x in B, x ∂ν))⟩, fun hBsq ↦ ?_⟩
  have hv := hm.2 hBsq; rw [sub_zero] at hv; refine ⟨hcb ▸ hv.1.sub (memLp_const _), ?_⟩
  rw [show (fun ω ↦ (prmCompBand ν B t ω) ^ 2) = fun ω ↦
      ((∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal -
        ∫ x, (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂x).toReal ∂P) ^ 2 from
    funext fun ω ↦ by simp [prmCompBand_def, ht, P, hi.2],
    ← variance_eq_integral hv.1.aemeasurable]; exact hv.2
private theorem measurable_restrict_Ioc_univ (t : ℝ) :
    Measurable (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc 0 t ×ˢ univ)) :=
  Measure.measurable_measure.mpr fun U hU ↦ by
    simpa [Measure.restrict_apply hU] using
      Measure.measurable_coe (hU.inter (measurableSet_Ioc.prod .univ))
private def prmFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Measure (ℝ × ℝ))) where
  seq t := .comap (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc 0 (t : ℝ) ×ˢ univ)) inferInstance
  mono' s t hst := by
    have hcomp : (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc 0 (s : ℝ) ×ˢ univ)) =
        (fun μ ↦ μ.restrict (Ioc 0 (s : ℝ) ×ˢ univ)) ∘
          (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc 0 (t : ℝ) ×ˢ univ)) := by
      ext ω; simp only [comp_apply, Measure.restrict_restrict (measurableSet_Ioc.prod .univ)]
      congr 2; ext ⟨a, b⟩; simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_univ, and_true]
      exact ⟨fun h ↦ ⟨h, ⟨h.1, h.2.trans hst⟩⟩, fun h ↦ h.1⟩
    dsimp only; rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_restrict_Ioc_univ s).comap_le
  le' t := (measurable_restrict_Ioc_univ t).comap_le

/-- Any locally finite PRM band produces a spectrally positive càdlàg compensated path. -/
theorem prmCompBand_isSpectrallyPositivePath_of_finite {ν : Measure ℝ} {B : Set ℝ}
    (hB : MeasurableSet B) {ω : Measure (ℝ × ℝ)}
    (hfin : ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ B, ENNReal.ofReal p.2 ∂ω < ∞) :
    IsSpectrallyPositivePath (prmCompBand ν B · ω) := by
  let f (t : ℝ) : ℝ := prmBandJumpSum B t ω
  have hf_mono : MonotoneOn f (Ici 0) := fun s hs t ht hst ↦ by
    simp only [f, prmBandJumpSum_def, mem_Ici.mp hs, mem_Ici.mp ht, ↓reduceIte]
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ENNReal.toReal_mono (prmLinteg_ne_top_of_le hn (hfin n))
      (lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right hst) Subset.rfl))
  have hf_cad : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ)) := by
    have hmono' : Monotone (fun t : ℝ≥0 ↦ f (t : ℝ)) :=
        fun s t hst ↦ hf_mono s.val_nonneg t.val_nonneg hst
    refine ⟨fun t ↦ ?_, fun t ↦ ⟨_, hmono'.tendsto_nhdsLT t⟩⟩
    let μ := ω.withDensity (fun p ↦ ENNReal.ofReal p.2)
    have hμ (u : ℝ) : μ (Ioc 0 u ×ˢ B) = ∫⁻ p in Ioc 0 u ×ˢ B, ENNReal.ofReal p.2 ∂ω :=
      withDensity_apply _ (measurableSet_Ioc.prod hB)
    let A (k : ℕ) : Set (ℝ × ℝ) := Ioc 0 ((t : ℝ) + ((k : ℝ) + 1)⁻¹) ×ˢ B
    obtain ⟨n, hn⟩ := exists_nat_ge ((t : ℝ) + 1)
    have hfin0 : μ (A 0) ≠ ∞ := by
      rw [show A 0 = Ioc 0 ((t : ℝ) + ((0 : ℕ) + 1 : ℝ)⁻¹) ×ˢ B from rfl, hμ]
      exact prmLinteg_ne_top_of_le (by linarith) (hfin n)
    have hinter : ⋂ k : ℕ, A k = Ioc 0 (t : ℝ) ×ˢ B := by
      ext ⟨a, b⟩; simp only [A, mem_iInter, mem_prod, mem_Ioc]
      refine ⟨fun h ↦ ⟨⟨(h 0).1.1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩, (h 0).2⟩, fun h k ↦
        ⟨⟨h.1.1, h.1.2.trans (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])⟩, h.2⟩⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [(h k).1.2, show ((k : ℝ) + 1)⁻¹ < ε by simpa [one_div] using hk]
    have hlim_μ := tendsto_measure_iInter_atTop (μ := μ) (s := A)
      (fun _ ↦ (measurableSet_Ioc.prod hB).nullMeasurableSet)
      (fun _ _ hkl ↦ Set.prod_mono (Ioc_subset_Ioc_right (by gcongr)) Subset.rfl) ⟨0, hfin0⟩
    rw [hinter] at hlim_μ
    have hseq : Tendsto (fun k : ℕ ↦ f ((t : ℝ) + ((k : ℝ) + 1)⁻¹)) atTop (𝓝 (f (t : ℝ))) := by
      have h1 := (ENNReal.continuousAt_toReal (ne_top_of_le_ne_top hfin0 (measure_mono
        (Set.prod_mono (Ioc_subset_Ioc_right (by norm_num)) Subset.rfl)))).tendsto.comp hlim_μ
      rw [show (μ (Ioc 0 (t : ℝ) ×ˢ B)).toReal = f (t : ℝ) by simp [f, prmBandJumpSum_def, hμ]]
        at h1
      exact h1.congr fun k ↦ by
        simp [f, prmBandJumpSum_def, A, hμ, show (0 : ℝ) ≤ (t : ℝ) + ((k : ℝ) + 1)⁻¹ by positivity]
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hseq.eventually (Metric.ball_mem_nhds _ hε))
    refine ⟨((k : ℝ) + 1)⁻¹, by positivity, fun s (hs : t < s) hdist ↦ ?_⟩
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs))] at hdist
    have htk : 0 ≤ (t : ℝ) + ((k : ℝ) + 1)⁻¹ := by positivity
    have h1 := hf_mono (NNReal.coe_nonneg t) htk
      (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
    have hb := hk k le_rfl; rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1)] at hb
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono' hs.le))]
    linarith [hf_mono (NNReal.coe_nonneg s) htk (by linarith : (s : ℝ) ≤ _)]
  have hcad : IsCadlag (fun t : ℝ≥0 ↦ prmCompBand ν B (t : ℝ) ω) := by
    rw [show (fun t : ℝ≥0 ↦ prmCompBand ν B (t : ℝ) ω) =
        fun t : ℝ≥0 ↦ f (t : ℝ) - (t : ℝ) * ∫ x in B, x ∂ν from
      funext fun t ↦ by simp [f, prmBandJumpSum_def, prmCompBand_def]]
    exact hf_cad.sub (NNReal.continuous_coe.mul continuous_const).isCadlag
  refine ⟨hcad, fun t ht ↦ ?_⟩
  have hf_left : pathLeftLim f t ≤ f t := le_of_tendsto (tendsto_pathLeftLim hf_cad ht)
    (by filter_upwards [Ioo_mem_nhdsLT ht] with s hs using hf_mono hs.1.le ht.le hs.2.le)
  have hlim : Tendsto (prmCompBand ν B · ω) (𝓝[<] t) (𝓝 (pathLeftLim f t - t * ∫ x in B, x ∂ν)) :=
    ((tendsto_pathLeftLim hf_cad ht).sub ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (s := Iio t))).mul_const _)).congr' <| by
        filter_upwards [Ioo_mem_nhdsLT ht] with s hs
        simp [f, prmBandJumpSum_def, prmCompBand_def, hs.1.le]
  change pathLeftLim (prmCompBand ν B · ω) t ≤ prmCompBand ν B t ω
  rw [pathLeftLim_eq_of_tendsto ht hlim, prmCompBand_def, ite_eq_left ht.le]
  linarith [show f t = (∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal by
    simp [f, prmBandJumpSum_def, ht.le]]
private theorem ae_finite_prmBand {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBint : IntegrableOn id B ν) :
    ∀ᵐ ω ∂((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw,
      ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ B, ENNReal.ofReal p.2 ∂ω < ∞ := by
  rw [ae_all_iff]; intro n
  refine ae_lt_top (measurable_prmLinteg (measurableSet_Ioc.prod hB)) (ne_of_lt ?_)
  let g : ℝ × ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) n ×ˢ B).indicator (fun p ↦ ENNReal.ofReal p.2)
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp measurable_snd).indicator (measurableSet_Ioc.prod hB)
  rw [show (fun ω : Measure (ℝ × ℝ) ↦ ∫⁻ p in Ioc (0 : ℝ) n ×ˢ B, ENNReal.ofReal p.2 ∂ω) =
      fun ω ↦ ∫⁻ p, g p ∂ω from funext fun ω ↦ (lintegral_indicator (measurableSet_Ioc.prod hB)
        _).symm, ← Measure.lintegral_join hg.aemeasurable, Measure.join_poissonLaw,
    lintegral_indicator (measurableSet_Ioc.prod hB), ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2) (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
  rw [mul_comm, ← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ ↦ x) hBint
    (by filter_upwards [ae_restrict_mem hB] with x hx using (hBpos hx).le)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
private theorem submartingale_sq_prmCompBand {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBfin : ν B < ∞)
    (hBint : IntegrableOn id B ν) (hBsq : IntegrableOn (fun x : ℝ ↦ x ^ 2) B ν) :
    Submartingale (fun (t : ℝ≥0) ω ↦ (prmCompBand ν B (t : ℝ) ω) ^ 2) prmFiltration
      (((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw) := by
  let Λ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod ν
  let P := Λ.poissonLaw; let Z (t : ℝ≥0) := prmCompBand ν B (t : ℝ)
  have hZ_F (t : ℝ≥0) : StronglyMeasurable[prmFiltration t] (Z t) := by
    rw [show Z t = (fun μ : Measure (ℝ × ℝ) ↦
        (∫⁻ p in univ ×ˢ B, ENNReal.ofReal p.2 ∂μ).toReal - (t : ℝ) * ∫ x in B, x ∂ν) ∘
        (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc 0 (t : ℝ) ×ˢ univ)) from funext fun ω ↦ by
      simp [Z, prmCompBand_def, lintegral_restrict_Ioc_prod hB]]
    exact (((measurable_prmLinteg (MeasurableSet.univ.prod hB)).ennreal_toReal.sub
      measurable_const).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hZ_L2 (t : ℝ≥0) : MemLp (Z t) 2 P :=
    ((prmCompBand_moments hB hBpos hBfin hBint (NNReal.coe_nonneg t)).2 hBsq).1
  refine submartingale_of_setIntegral_le (fun t ↦ (hZ_F t).pow 2)
    (fun t ↦ (hZ_L2 t).integrable_sq) fun s t hst U hU ↦ ?_
  let Δ (ω : Measure (ℝ × ℝ)) : ℝ :=
    (∫⁻ p in Ioc (s : ℝ) (t : ℝ) ×ˢ B, ENNReal.ofReal p.2 ∂ω).toReal -
      ((t : ℝ) - (s : ℝ)) * ∫ x in B, x ∂ν
  have hΔ_ae : (fun ω ↦ Z t ω - Z s ω) =ᵐ[P] Δ := by
    filter_upwards [ae_finite_prmBand hB hBpos hBint] with ω hω
    obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
    have hsub := prmLinteg_Ioc_toReal_sub hB (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hst)
      (prmLinteg_ne_top_of_le hn (hω n))
    simp only [Z, Δ, prmCompBand_def, NNReal.coe_nonneg, ↓reduceIte]; linarith
  have hm_st := prmJumpSum_Ioc_moments hB hBpos hBfin hBint
    (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hst)
  have hΔ_L2 : MemLp Δ 2 P := (hm_st.2 hBsq).1.sub (memLp_const _)
  have hΔ_mean : ∫ ω, Δ ω ∂P = 0 := by
    simpa [Δ, P, Λ, hm_st.1.2, integral_const, probReal_univ] using
      integral_sub hm_st.1.1 (integrable_const (((t : ℝ) - (s : ℝ)) * ∫ x in B, x ∂ν))
  have hΔ_ind : IndepFun (U.indicator (Z s)) Δ P := by
    have hdisj : Disjoint (Ioc (0 : ℝ) (s : ℝ)) (Ioc (s : ℝ) (t : ℝ)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hInd2 : IndepFun (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc 0 (s : ℝ) ×ˢ univ)) Δ P := by
      rw [show Δ = (fun μ : Measure (ℝ × ℝ) ↦ (∫⁻ p in univ ×ˢ B, ENNReal.ofReal p.2 ∂μ).toReal -
          ((t : ℝ) - (s : ℝ)) * ∫ x in B, x ∂ν) ∘
          (fun ω : Measure (ℝ × ℝ) ↦ ω.restrict (Ioc (s : ℝ) (t : ℝ) ×ˢ univ)) from
        funext fun ω ↦ by simp only [Δ, comp_apply, lintegral_restrict_Ioc_prod hB]]
      exact ((isPRM_poissonLaw Λ).indepFun_restrict (measurableSet_Ioc.prod .univ)
        (measurableSet_Ioc.prod .univ) (Set.disjoint_prod.mpr (Or.inl hdisj))).comp measurable_id
        ((measurable_prmLinteg (MeasurableSet.univ.prod hB)).ennreal_toReal.sub measurable_const)
    exact indep_of_indep_of_le_left hInd2 ((hZ_F s).indicator hU).measurable.comap_le
  have hcross : ∫ ω in U, Z s ω * Δ ω ∂P = 0 := by
    rw [← integral_indicator (prmFiltration.le s U hU), show U.indicator (fun ω ↦ Z s ω * Δ ω) =
        U.indicator (Z s) * Δ from funext fun ω ↦ by by_cases h : ω ∈ U <;> simp [h],
      hΔ_ind.integral_mul_eq_mul_integral
        (((hZ_L2 s).integrable one_le_two).indicator (prmFiltration.le s U hU)).aestronglyMeasurable
        (hΔ_L2.integrable one_le_two).aestronglyMeasurable, hΔ_mean, mul_zero]
  have h1i : IntegrableOn (fun ω ↦ (Z s ω) ^ 2) U P := (hZ_L2 s).integrable_sq.integrableOn
  have h2i : IntegrableOn (fun ω ↦ 2 * (Z s ω * Δ ω)) U P :=
    (((hZ_L2 s).integrable_mul hΔ_L2).const_mul 2).integrableOn
  have hle : ∫ ω in U, (Z s ω) ^ 2 ∂P ≤ ∫ ω in U, (Z s ω + Δ ω) ^ 2 ∂P := by
    rw [show (fun ω ↦ (Z s ω + Δ ω) ^ 2) = fun ω ↦ (Z s ω ^ 2 + 2 * (Z s ω * Δ ω)) + Δ ω ^ 2 from
        funext fun ω ↦ by ring, integral_add (μ := P.restrict U)
        (f := fun ω ↦ Z s ω ^ 2 + 2 * (Z s ω * Δ ω)) (g := fun ω ↦ Δ ω ^ 2)
        (Integrable.add h1i h2i) hΔ_L2.integrable_sq.integrableOn,
      integral_add h1i h2i, integral_const_mul, hcross, mul_zero, add_zero]
    linarith [setIntegral_nonneg (μ := P) (prmFiltration.le s U hU) (fun ω _ ↦ sq_nonneg (Δ ω))]
  exact hle.trans_eq (integral_congr_ae (ae_restrict_of_ae hΔ_ae |>.mono fun ω hω ↦ by
    dsimp only [Z] at hω ⊢
    rw [show prmCompBand ν B (t : ℝ) ω = prmCompBand ν B (s : ℝ) ω + Δ ω by linarith]))

/-- **Doob's weak $L^2$ maximal inequality** for a compensated finite-band PRM jump process. -/
theorem doob_prmCompBand {ν : Measure ℝ} [SigmaFinite ν]
    {B : Set ℝ} (hB : MeasurableSet B) (hBpos : B ⊆ Ioi 0) (hBfin : ν B < ∞)
    (hBint : IntegrableOn id B ν) (hBsq : IntegrableOn (fun x : ℝ ↦ x ^ 2) B ν)
    (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw
        {ω | ∃ t : ℝ≥0, t ≤ T ∧ η < |prmCompBand ν B (t : ℝ) ω|} ≤
      ENNReal.ofReal (((T : ℝ) * ∫ x in B, x ^ 2 ∂ν) / η ^ 2) := by
  have hcont : ∀ᵐ ω ∂((volume.restrict (Ioi (0 : ℝ))).prod ν).poissonLaw, ∀ t < T,
      ContinuousWithinAt (fun u : ℝ≥0 ↦ (prmCompBand ν B (u : ℝ) ω) ^ 2) (Ioi t) t := by
    filter_upwards [ae_finite_prmBand hB hBpos hBint] with ω hω t _
    exact ((prmCompBand_isSpectrallyPositivePath_of_finite hB hω).1.isRightContinuous t).pow 2
  let ε : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  have hmax := (submartingale_sq_prmCompBand hB hBpos hBfin hBint hBsq).mul_measure_exists_le_lt_le
    (fun _ _ ↦ sq_nonneg _) hcont ε
  have hset : {ω | ∃ t : ℝ≥0, t ≤ T ∧ η < |prmCompBand ν B (t : ℝ) ω|} =
      {ω | ∃ t ≤ T, (ε : ℝ) < (prmCompBand ν B (t : ℝ) ω) ^ 2} := by
    ext ω; simp only [mem_ofPred_eq, show (ε : ℝ) = η ^ 2 from rfl]
    constructor <;> rintro ⟨t, ht, h⟩ <;> exact ⟨t, ht, by
      nlinarith [sq_abs (prmCompBand ν B t ω), abs_nonneg (prmCompBand ν B t ω)]⟩
  rw [((prmCompBand_moments hB hBpos hBfin hBint (NNReal.coe_nonneg T)).2 hBsq).2] at hmax
  rw [hset, ENNReal.ofReal_div_of_pos (sq_pos_of_pos hη),
    show ENNReal.ofReal (η ^ 2) = (ε : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := ε)]
  have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast (sq_pos_of_pos hη)
  exact (ENNReal.le_div_iff_mul_le (Or.inl hε_pos.ne')
    (Or.inl ENNReal.coe_ne_top)).mpr (by rwa [mul_comm])
end PrmBandCompoundPoisson

section UniformLimitCadlag
private theorem tendstoUniformlyOn_isSpectrallyPositivePath {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ n, IsSpectrallyPositivePath (f n))
    (hunif : ∀ N : ℕ, TendstoUniformlyOn f g atTop (Icc (0 : ℝ) N)) :
    IsSpectrallyPositivePath g := by
  have hrc : ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 ↦ g (s : ℝ)) (Ioi t) t := by
    intro t; obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (hunif N) (ε / 3) (by linarith)).exists
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((hf n).1.isRightContinuous t) (ε / 3) (by linarith)
    refine ⟨min δ ((N : ℝ) - t), lt_min hδ (sub_pos.mpr hN), fun s (hs : t < s) hdist ↦ ?_⟩
    have hsN : (s : ℝ) ≤ N := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs))] at hdist
      linarith [lt_of_lt_of_le hdist (min_le_right _ _)]
    linarith [hn s ⟨s.val_nonneg, hsN⟩, hn t ⟨t.val_nonneg, hN.le⟩, hδ_lt hs (hdist.trans_le
        (min_le_left _ _)),
      dist_triangle (g s) (f n s) (g t), dist_triangle (f n s) (f n t) (g t),
      dist_comm (f n t) (g t)]
  have hll : ∀ t : ℝ, 0 < t → ∃ L : ℝ, Tendsto g (𝓝[<] t) (𝓝 L) ∧ L ≤ g t := by
    intro t ht; obtain ⟨N, hN⟩ := exists_nat_ge t
    have hcauchy : CauchySeq (fun n ↦ pathLeftLim (f n) t) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif N) (ε / 4) (by linarith))
      refine ⟨M, fun m hm n hn ↦ ?_⟩
      have hIoo : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo (0 : ℝ) t := Ioo_mem_nhdsLT ht
      obtain ⟨s, hsIoo, hsm, hsn⟩ := (hIoo.and (((tendsto_pathLeftLim (hf m).1 ht).eventually
        (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))).and ((tendsto_pathLeftLim (hf n).1
        ht).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4))))).exists
      linarith [hM m hm s ⟨hsIoo.1.le, hsIoo.2.le.trans hN⟩,
        hM n hn s ⟨hsIoo.1.le, hsIoo.2.le.trans hN⟩,
        dist_triangle (pathLeftLim (f m) t) (f m s) (pathLeftLim (f n) t),
        dist_triangle (f m s) (g s) (pathLeftLim (f n) t),
        dist_triangle (g s) (f n s) (pathLeftLim (f n) t),
        dist_comm (pathLeftLim (f m) t) (f m s), dist_comm (f m s) (g s)]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨L, ?_, le_of_tendsto_of_tendsto hL ((hunif N).tendsto_at ⟨ht.le, hN⟩)
      (.of_forall fun n ↦ (hf n).2 ht)⟩
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformlyOn_iff.mp (hunif N) (ε / 3) (by linarith)).and
      (hL.eventually (Metric.ball_mem_nhds L (by linarith : 0 < ε / 3)))).exists
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_pathLeftLim (hf n).1 ht) (ε / 3) (by linarith)
    refine ⟨min δ t, lt_min hδ ht, fun s (hs : s < t) hdist ↦ ?_⟩
    have hs0 : 0 ≤ s := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs)] at hdist
      linarith [lt_of_lt_of_le hdist (min_le_right _ _)]
    linarith [hn1 s ⟨hs0, hs.le.trans hN⟩, hδ_lt hs (hdist.trans_le (min_le_left _ _)),
      dist_triangle (g s) (f n s) L, dist_triangle (f n s) (pathLeftLim (f n) t) L]
  refine ⟨⟨hrc, fun t ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
    · exact ⟨g 0, by rw [nhdsWithin, show Iio (0 : ℝ≥0) = ∅ by ext s; simp]; simp⟩
    · obtain ⟨L, hL, -⟩ := hll (t : ℝ) ht
      exact ⟨L, hL.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (NNReal.continuous_coe.tendsto t |>.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hs ↦ NNReal.coe_lt_coe.mpr hs))⟩
  · obtain ⟨L, hL, hLle⟩ := hll t ht; rwa [pathLeftLim_eq_of_tendsto ht hL]
end UniformLimitCadlag

section StrictlyAlphaStableConstruction
/-- The `k`-th dyadic jump-size shell `(2^{-(k+1)}, 2^{-k}]`. -/
def alphaStableDyadicBand (k : ℕ) : Set ℝ := Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k)
theorem alphaStableDyadicBand_def (k : ℕ) :
    alphaStableDyadicBand k = Ioc ((2 : ℝ)⁻¹ ^ (k + 1)) ((2 : ℝ)⁻¹ ^ k) := rfl
private theorem alphaStableDyadicBand_subset_Ioi (k : ℕ) :
    alphaStableDyadicBand k ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_trans (by positivity) hx.1
private theorem Ioi_half_pow_succ_eq (n : ℕ) :
    Ioi ((2 : ℝ)⁻¹ ^ (n + 1)) = alphaStableDyadicBand n ∪ Ioi ((2 : ℝ)⁻¹ ^ n) := by
  rw [alphaStableDyadicBand_def,
    Ioc_union_Ioi_eq_Ioi (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n))]
private theorem disjoint_dyadicBand_Ioi (n : ℕ) :
    Disjoint (alphaStableDyadicBand n) (Ioi ((2 : ℝ)⁻¹ ^ n)) :=
  disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
private theorem half_pow_rpow (k : ℕ) (r : ℝ) : ((2 : ℝ)⁻¹ ^ k) ^ r = ((2 : ℝ)⁻¹ ^ r) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
private theorem integral_sq_dyadicBand_le {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 ≤ c₀) (k : ℕ) :
    ∫ x in alphaStableDyadicBand k, x ^ 2 ∂strictlyAlphaStableLevyMeasure α c₀ ≤
      c₀ * (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi) / (2 - α)) *
        ((2 : ℝ)⁻¹ ^ k) ^ (2 - α) := by
  refine (setIntegral_mono_set
    (integrableOn_sq_strictlyAlphaStableLevyMeasure_Ioc (r := (2 : ℝ)⁻¹ ^ k) hα2)
    (ae_of_all _ fun x ↦ sq_nonneg x) (Eventually.of_forall fun _ (hx : _ ∈ alphaStableDyadicBand k)
      ↦ ⟨lt_trans (by positivity) hx.1, hx.2⟩)).trans_eq ?_
  rw [integral_sq_strictlyAlphaStableLevyMeasure_Ioc hα1 hα2 hc₀ (by positivity)]; ring
private def shellThreshold (α : ℝ) (k : ℕ) : ℝ := ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 4)
private theorem shellThreshold_pos (α : ℝ) (k : ℕ) : 0 < shellThreshold α k := by
  unfold shellThreshold; positivity
private theorem summable_shellThreshold {α : ℝ} (hα2 : α < 2) : Summable (shellThreshold α) := by
  rw [show shellThreshold α = fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ ((2 - α) / 4)) ^ k from
    funext fun k ↦ half_pow_rpow k _]
  exact summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith))

/-- The full-measure Borel event on which all dyadic shells and large jumps are locally finite
and the compensated dyadic shells obey the uniform geometric Borel–Cantelli envelope on every
compact time interval `[0, N]`. -/
def alphaStableGoodSet (α c₀ : ℝ) : Set (Measure (ℝ × ℝ)) :=
  {ω | (∀ k N : ℕ, ∫⁻ p in Ioc (0 : ℝ) N ×ˢ alphaStableDyadicBand k, ENNReal.ofReal p.2 ∂ω < ∞) ∧
    (∀ N : ℕ, ∫⁻ p in Ioc (0 : ℝ) N ×ˢ Ioi (1 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞) ∧
    (∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
      |prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (alphaStableDyadicBand k) q ω| ≤
        ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 4))}
theorem alphaStableGoodSet_def (α c₀ : ℝ) :
    alphaStableGoodSet α c₀ = {ω | (∀ k N : ℕ,
        ∫⁻ p in Ioc (0 : ℝ) N ×ˢ alphaStableDyadicBand k, ENNReal.ofReal p.2 ∂ω < ∞) ∧
      (∀ N : ℕ, ∫⁻ p in Ioc (0 : ℝ) N ×ˢ Ioi (1 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞) ∧
      (∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N →
        |prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (alphaStableDyadicBand k) q ω| ≤
          ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 4))} := rfl
theorem measurableSet_alphaStableGoodSet (α c₀ : ℝ) :
    MeasurableSet (alphaStableGoodSet α c₀) := by
  have h1 : MeasurableSet {ω : Measure (ℝ × ℝ) | ∀ k N : ℕ,
      ∫⁻ p in Ioc (0 : ℝ) N ×ˢ alphaStableDyadicBand k, ENNReal.ofReal p.2 ∂ω < ∞} := by
    simp only [ofPred_forall]; exact .iInter fun k ↦ .iInter fun N ↦ measurableSet_lt
      (measurable_prmLinteg (measurableSet_Ioc.prod measurableSet_Ioc)) measurable_const
  have h2 : MeasurableSet {ω : Measure (ℝ × ℝ) | ∀ N : ℕ,
      ∫⁻ p in Ioc (0 : ℝ) N ×ˢ Ioi (1 : ℝ), ENNReal.ofReal p.2 ∂ω < ∞} := by
    simp only [ofPred_forall]; exact .iInter fun N ↦ measurableSet_lt
      (measurable_prmLinteg (measurableSet_Ioc.prod measurableSet_Ioi)) measurable_const
  have h3 : MeasurableSet {ω : Measure (ℝ × ℝ) | ∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ,
      (q : ℝ) ∈ Icc (0 : ℝ) N →
        |prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (alphaStableDyadicBand k) q ω| ≤
          ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 4)} := by
    simp only [ofPred_forall, ofPred_exists]
    exact .iInter fun N ↦ .iUnion fun K ↦ .iInter fun k ↦ .iInter fun _ ↦ .iInter fun q ↦
      .iInter fun _ ↦ measurableSet_le (continuous_abs.measurable.comp
        (measurable_prmCompBand measurableSet_Ioc q)) measurable_const
  exact h1.inter (h2.inter h3)
private theorem integrableOn_id_alphaStableDyadicBand {α c₀ : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (k : ℕ) : IntegrableOn id (alphaStableDyadicBand k) (strictlyAlphaStableLevyMeasure α c₀) :=
  (integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi (c₀ := c₀) hα1 hα2
    (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1))).mono_set fun _ hx ↦ hx.1
private theorem integrableOn_sq_alphaStableDyadicBand {α c₀ : ℝ} (hα2 : α < 2) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2) (alphaStableDyadicBand k)
      (strictlyAlphaStableLevyMeasure α c₀) :=
  (integrableOn_sq_strictlyAlphaStableLevyMeasure_Ioc (c₀ := c₀) hα2).mono_set
    fun _ hx ↦ ⟨lt_trans (by positivity) hx.1, hx.2⟩
private theorem sin_pi_mul_div_two_pos {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    0 < Real.sin (Real.pi * α / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [mul_lt_mul_of_pos_left hα2 Real.pi_pos])
theorem ae_alphaStableGoodSet {α c₀ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    ∀ᵐ ω ∂strictlyAlphaStableLaw α c₀, ω ∈ alphaStableGoodSet α c₀ := by
  let ν := strictlyAlphaStableLevyMeasure α c₀
  have h1 := ae_all_iff.mpr fun k ↦ ae_finite_prmBand (ν := ν) measurableSet_Ioc
    (alphaStableDyadicBand_subset_Ioi k) (integrableOn_id_alphaStableDyadicBand hα1 hα2 k)
  have h2 := ae_finite_prmBand (ν := ν) measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
    (integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi (c₀ := c₀) hα1 hα2 one_pos)
  have h3 : ∀ᵐ ω ∂strictlyAlphaStableLaw α c₀, ∀ N : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℚ,
      (q : ℝ) ∈ Icc (0 : ℝ) N → |prmCompBand ν (alphaStableDyadicBand k) q ω| ≤
        shellThreshold α k := by
    rw [ae_all_iff]; intro N
    let E (k : ℕ) : Set (Measure (ℝ × ℝ)) := {ω | ∃ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) N ∧
      shellThreshold α k < |prmCompBand ν (alphaStableDyadicBand k) q ω|}
    let C : ℝ := (N : ℝ) * (c₀ * (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) /
      Real.pi) / (2 - α)))
    have hterm (k : ℕ) : strictlyAlphaStableLaw α c₀ (E k) ≤
        ENNReal.ofReal (C * ((2 : ℝ)⁻¹ ^ ((2 - α) / 2)) ^ k) := by
      have hdoob := doob_prmCompBand (ν := ν) (B := alphaStableDyadicBand k) measurableSet_Ioc
        (alphaStableDyadicBand_subset_Ioi k)
        (strictlyAlphaStableLevyMeasure_Ioc_lt_top hα1 hα2 (by positivity))
        (integrableOn_id_alphaStableDyadicBand hα1 hα2 k)
        (integrableOn_sq_alphaStableDyadicBand hα2 k) (N : ℝ≥0) (shellThreshold_pos α k)
      have hsub : E k ⊆ {ω | ∃ t : ℝ≥0, t ≤ (N : ℝ≥0) ∧
          shellThreshold α k < |prmCompBand ν (alphaStableDyadicBand k) (t : ℝ) ω|} :=
        fun ω ⟨q, hq, hgt⟩ ↦ ⟨⟨(q : ℝ), hq.1⟩, hq.2, hgt⟩
      refine (measure_mono hsub).trans (hdoob.trans (ENNReal.ofReal_le_ofReal ?_))
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (integral_sq_dyadicBand_le hα1 hα2 hc₀.le k) (Nat.cast_nonneg N)) (sq_nonneg _)).trans_eq ?_
      have hden : (shellThreshold α k) ^ 2 = ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 2) := by
        rw [shellThreshold, ← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hnum : ((2 : ℝ)⁻¹ ^ k) ^ (2 - α) / ((2 : ℝ)⁻¹ ^ k) ^ ((2 - α) / 2) =
          ((2 : ℝ)⁻¹ ^ ((2 - α) / 2)) ^ k := by
        rw [← Real.rpow_sub (by positivity), show (2 - α) - (2 - α) / 2 = (2 - α) / 2 by ring,
          half_pow_rpow]
      rw [hden, ← hnum]; dsimp [C]; ring
    have hsum_ne : ∑' k, strictlyAlphaStableLaw α c₀ (E k) ≠ ∞ := by
      have hgeom : Summable (fun k : ℕ ↦ C * ((2 : ℝ)⁻¹ ^ ((2 - α) / 2)) ^ k) :=
        (summable_geometric_of_lt_one (by positivity)
          (Real.rpow_lt_one (by positivity) (by norm_num) (by linarith))).mul_left C
      have := Real.Gamma_pos_of_pos (by linarith : 0 < 1 + α)
      have := sin_pi_mul_div_two_pos hα1 hα2
      refine ne_of_lt ((tsum_le_tsum hterm).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [C]; positivity) hgeom]
      exact ENNReal.ofReal_lt_top
    filter_upwards [show ∀ᵐ ω ∂strictlyAlphaStableLaw α c₀, ω ∉ limsup E atTop by
      rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using
        measure_limsup_atTop_eq_zero hsum_ne] with ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.not_frequently, Filter.eventually_atTop] at hω
    obtain ⟨K, hK⟩ := hω; exact ⟨K, fun k hk q hq ↦ not_lt.mp fun hgt ↦ hK k hk ⟨q, hq, hgt⟩⟩
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3; exact ⟨hω1, hω2, hω3⟩
private theorem abs_prmCompBand_le_shellThreshold_of_good {α c₀ : ℝ}
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ alphaStableGoodSet α c₀) (N : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ t ∈ Icc (0 : ℝ) N,
      |prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (alphaStableDyadicBand k) t ω| ≤
        shellThreshold α k := by
  let ν := strictlyAlphaStableLevyMeasure α c₀; obtain ⟨K, hK⟩ := hω.2.2 N
  refine ⟨K, fun k hk t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | htlt
  · simpa [shellThreshold] using hK k hk (N : ℚ) ⟨by positivity, by simp⟩
  · by_contra hgt; push Not at hgt; let tt : ℝ≥0 := ⟨t, ht.1⟩
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((prmCompBand_isSpectrallyPositivePath_of_finite (ν := ν)
        measurableSet_Ioc (hω.1 k)).1.isRightContinuous tt)
      (|prmCompBand ν (alphaStableDyadicBand k) t ω| - shellThreshold α k) (sub_pos.mpr hgt)
    obtain ⟨q, hqt, hqlt⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hδ) htlt)
    have hqN : (q : ℝ) ∈ Icc (0 : ℝ) N := ⟨ht.1.trans hqt.le, (hqlt.trans_le (min_le_right _ _)).le⟩
    let qt : ℝ≥0 := ⟨(q : ℝ), hqN.1⟩
    have hqle : |prmCompBand ν (alphaStableDyadicBand k) (q : ℝ) ω| ≤ shellThreshold α k :=
      hK k hk q hqN
    have hval := hδ_lt (NNReal.coe_lt_coe.mp (show (tt : ℝ) < (qt : ℝ) from hqt))
      (by rw [NNReal.dist_eq, show (qt : ℝ) = (q : ℝ) from rfl, show (tt : ℝ) = t from rfl,
            abs_of_pos (sub_pos.mpr hqt)]; linarith [hqlt.trans_le (min_le_left _ _)])
    simp only [Real.dist_eq, show (qt : ℝ) = (q : ℝ) from rfl, show (tt : ℝ) = t from rfl] at hval
    rw [← alphaStableDyadicBand_def, abs_sub_comm] at hval
    linarith [hqle, abs_sub_abs_le_abs_sub (prmCompBand ν (alphaStableDyadicBand k) t ω)
      (prmCompBand ν (alphaStableDyadicBand k) q ω)]
private theorem lintegral_Ioi_pow_lt_top_of_good {α c₀ : ℝ}
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ alphaStableGoodSet α c₀) (n N : ℕ) :
    ∫⁻ p in Ioc (0 : ℝ) N ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω < ∞ := by
  induction n with
  | zero => simpa using hω.2.1 N
  | succ n ih =>
    rw [Ioi_half_pow_succ_eq, prod_union, lintegral_union (measurableSet_Ioc.prod measurableSet_Ioi)
      (Set.disjoint_prod.mpr (Or.inr (disjoint_dyadicBand_Ioi n)))]
    exact ENNReal.add_lt_top.mpr ⟨hω.1 n N, ih⟩

/-- Decomposition of the compensated jump sum on `(2^{-n}, ∞)` into `n` dyadic shells plus
`(1, ∞)` on `alphaStableGoodSet`. -/
theorem prmCompBand_Ioi_pow_eq_sum {α c₀ : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ alphaStableGoodSet α c₀) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioi ((2 : ℝ)⁻¹ ^ n)) t ω =
      (∑ k ∈ Finset.range n,
        prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (alphaStableDyadicBand k) t ω) +
      prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioi (1 : ℝ)) t ω := by
  let ν := strictlyAlphaStableLevyMeasure α c₀; obtain ⟨N, hN⟩ := exists_nat_ge t
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_right_comm, ← ih]
    have hlin : ∫⁻ p in Ioc (0 : ℝ) t ×ˢ Ioi ((2 : ℝ)⁻¹ ^ (n + 1)), ENNReal.ofReal p.2 ∂ω =
        (∫⁻ p in Ioc 0 t ×ˢ alphaStableDyadicBand n, ENNReal.ofReal p.2 ∂ω) +
          ∫⁻ p in Ioc 0 t ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω := by
      rw [Ioi_half_pow_succ_eq, prod_union, lintegral_union
        (measurableSet_Ioc.prod measurableSet_Ioi)
        (Set.disjoint_prod.mpr (Or.inr (disjoint_dyadicBand_Ioi n)))]
    have hint : ∫ x in Ioi ((2 : ℝ)⁻¹ ^ (n + 1)), x ∂ν =
        (∫ x in alphaStableDyadicBand n, x ∂ν) + ∫ x in Ioi ((2 : ℝ)⁻¹ ^ n), x ∂ν := by
      rw [Ioi_half_pow_succ_eq]; exact setIntegral_union (disjoint_dyadicBand_Ioi n)
        measurableSet_Ioi (integrableOn_id_alphaStableDyadicBand hα1 hα2 n)
        (integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi (c₀ := c₀) hα1 hα2 (by positivity))
    simp only [prmCompBand_def, ht, ↓reduceIte, hlin,
      ENNReal.toReal_add (prmLinteg_ne_top_of_le hN (hω.1 n N))
        (prmLinteg_ne_top_of_le hN (lintegral_Ioi_pow_lt_top_of_good hω n N)), hint, ν]; ring

/-- The compensated small-jump tail `∑_{k ≥ m} Z_k(t)` on jump sizes `(0, 2^{-m}]`. -/
def strictlyAlphaStableSmallJump (α c₀ : ℝ) (m : ℕ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  ∑' k : ℕ, prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (alphaStableDyadicBand (m + k)) t ω
theorem strictlyAlphaStableSmallJump_def (α c₀ : ℝ) (m : ℕ) (t : ℝ) (ω : Measure (ℝ × ℝ)) :
    strictlyAlphaStableSmallJump α c₀ m t ω = ∑' k : ℕ,
      prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (alphaStableDyadicBand (m + k)) t ω := rfl
@[simp] theorem strictlyAlphaStableSmallJump_zero (α c₀ : ℝ) (m : ℕ) (ω : Measure (ℝ × ℝ)) :
    strictlyAlphaStableSmallJump α c₀ m 0 ω = 0 := by simp [strictlyAlphaStableSmallJump_def]

/-- The canonical càdlàg strictly `α`-stable spectrally positive Lévy process for `1 < α < 2`
and scale `c₀ > 0`, constructed pathwise via Lévy–Itô summation of compensated dyadic jump shells
plus compensated large jumps on `(1, ∞)`, set to `0` off `alphaStableGoodSet α c₀`. -/
def strictlyAlphaStablePosProcess (α c₀ : ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  if 1 < α ∧ α < 2 ∧ 0 < c₀ ∧ 0 ≤ t then (alphaStableGoodSet α c₀).indicator
    (fun ω ↦ strictlyAlphaStableSmallJump α c₀ 0 t ω +
      prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioi (1 : ℝ)) t ω) ω else 0
theorem strictlyAlphaStablePosProcess_def (α c₀ t : ℝ) (ω : Measure (ℝ × ℝ)) :
    strictlyAlphaStablePosProcess α c₀ t ω = if 1 < α ∧ α < 2 ∧ 0 < c₀ ∧ 0 ≤ t then
      (alphaStableGoodSet α c₀).indicator (fun ω ↦ strictlyAlphaStableSmallJump α c₀ 0 t ω +
        prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioi (1 : ℝ)) t ω) ω else 0 := rfl

/-- The canonical càdlàg strictly `α`-stable spectrally negative Lévy process, defined as the
negation of `strictlyAlphaStablePosProcess`. -/
def strictlyAlphaStableNegProcess (α c₀ : ℝ) (t : ℝ) (ω : Measure (ℝ × ℝ)) : ℝ :=
  -strictlyAlphaStablePosProcess α c₀ t ω
theorem strictlyAlphaStableNegProcess_def (α c₀ t : ℝ) (ω : Measure (ℝ × ℝ)) :
    strictlyAlphaStableNegProcess α c₀ t ω = -strictlyAlphaStablePosProcess α c₀ t ω := rfl
@[simp] theorem strictlyAlphaStablePosProcess_zero (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) :
    strictlyAlphaStablePosProcess α c₀ 0 ω = 0 := by
  by_cases h : ω ∈ alphaStableGoodSet α c₀ <;> simp [strictlyAlphaStablePosProcess_def, h]
@[simp] theorem strictlyAlphaStableNegProcess_zero (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) :
    strictlyAlphaStableNegProcess α c₀ 0 ω = 0 := by simp [strictlyAlphaStableNegProcess_def]
theorem summable_prmCompBand_of_good {α c₀ : ℝ} (hα2 : α < 2)
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ alphaStableGoodSet α c₀) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : ℕ ↦
      prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (alphaStableDyadicBand k) t ω) := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨K, hK⟩ := abs_prmCompBand_le_shellThreshold_of_good hω N
  refine Summable.of_norm_bounded_eventually (summable_shellThreshold hα2) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop K] with k hk using hK k hk t ⟨ht, hN⟩

/-- Uniform convergence on `[0, N]` of the truncated compensated jump process on `(2^{-n}, ∞)` to
`strictlyAlphaStablePosProcess` on `alphaStableGoodSet`. -/
theorem tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀)
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ alphaStableGoodSet α c₀) (N : ℕ) :
    TendstoUniformlyOn (fun n t ↦ prmCompBand (strictlyAlphaStableLevyMeasure α c₀)
      (Ioi ((2 : ℝ)⁻¹ ^ n)) t ω) (strictlyAlphaStablePosProcess α c₀ · ω)
      atTop (Icc (0 : ℝ) N) := by
  let ν := strictlyAlphaStableLevyMeasure α c₀; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨K, hK⟩ := abs_prmCompBand_le_shellThreshold_of_good hω N
  have htail : Tendsto (fun n : ℕ ↦ ∑' k, shellThreshold α (n + k)) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∑' k, shellThreshold α (n + k)) =
        (∑' k, shellThreshold α k) - ∑ k ∈ Finset.range n, shellThreshold α k := by
      have := (summable_shellThreshold hα2).sum_add_tsum_nat_add n
      have hc : (∑' k, shellThreshold α (n + k)) = ∑' k, shellThreshold α (k + n) :=
        tsum_congr fun k ↦ by rw [add_comm]
      linarith
    simpa [heq, sub_self] using (tendsto_const_nhds (x := ∑' k, shellThreshold α k)).sub
      (summable_shellThreshold hα2).hasSum.tendsto_sum_nat
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htail.eventually (Iio_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (max K M)] with n hn t ht
  rw [prmCompBand_Ioi_pow_eq_sum hα1 hα2 hω ht.1 n, strictlyAlphaStablePosProcess_def,
    ite_eq_left ⟨hα1, hα2, hc₀, ht.1⟩, indicator_of_mem hω, strictlyAlphaStableSmallJump_def]
  simp only [zero_add]; let z (k : ℕ) := prmCompBand ν (alphaStableDyadicBand k) t ω
  have hs : Summable z := summable_prmCompBand_of_good hα2 hω ht.1
  have hsplit := hs.sum_add_tsum_nat_add n
  have hcomm : (∑' k, z (n + k)) = ∑' k, z (k + n) := tsum_congr fun k ↦ by rw [add_comm]
  rw [Real.dist_eq, show (∑' k, z k) + prmCompBand ν (Ioi 1) t ω -
      ((∑ k ∈ Finset.range n, z k) + prmCompBand ν (Ioi 1) t ω) = ∑' k, z (n + k) by linarith]
  have hsn := hs.comp_injective (add_right_injective n)
  exact ((norm_tsum_le_tsum_norm hsn.norm).trans (hsn.norm.tsum_le_tsum (fun k ↦
    hK (n + k) ((le_max_left K M).trans hn |>.trans (Nat.le_add_right n k)) t ht)
    ((summable_shellThreshold hα2).comp_injective (add_right_injective n)))).trans_lt
    (hM n ((le_max_right K M).trans hn))
end StrictlyAlphaStableConstruction

section LevyAndCharFun
/-- Every sample path of `strictlyAlphaStablePosProcess` is càdlàg and spectrally positive. -/
theorem isSpectrallyPositivePath_strictlyAlphaStablePosProcess (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) :
    IsSpectrallyPositivePath (strictlyAlphaStablePosProcess α c₀ · ω) := by
  by_cases h : 1 < α ∧ α < 2 ∧ 0 < c₀ ∧ ω ∈ alphaStableGoodSet α c₀
  · exact tendstoUniformlyOn_isSpectrallyPositivePath (fun n ↦
      prmCompBand_isSpectrallyPositivePath_of_finite measurableSet_Ioi
        (lintegral_Ioi_pow_lt_top_of_good h.2.2.2 n))
      (tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess h.1 h.2.1 h.2.2.1 h.2.2.2)
  · rw [show (strictlyAlphaStablePosProcess α c₀ · ω) = fun _ ↦ 0 from funext fun t ↦ by
      simp only [strictlyAlphaStablePosProcess_def]; split_ifs with ht
      · exact indicator_of_notMem (fun hω ↦ h ⟨ht.1, ht.2.1, ht.2.2.1, hω⟩) _
      · rfl]
    exact ⟨IsCadlag.const, fun t ht ↦ by rw [pathLeftLim_eq_of_tendsto ht tendsto_const_nhds]⟩

/-- Pointwise measurability of `strictlyAlphaStablePosProcess α c₀ t`. -/
theorem measurable_strictlyAlphaStablePosProcess (α c₀ t : ℝ) :
    Measurable (strictlyAlphaStablePosProcess α c₀ t) := by
  by_cases h : 1 < α ∧ α < 2 ∧ 0 < c₀ ∧ 0 ≤ t
  · rw [show strictlyAlphaStablePosProcess α c₀ t = (alphaStableGoodSet α c₀).indicator
        (fun ω ↦ limUnder atTop fun n ↦ prmCompBand (strictlyAlphaStableLevyMeasure α c₀)
          (Ioi ((2 : ℝ)⁻¹ ^ n)) t ω) from funext fun ω ↦ by
        by_cases hω : ω ∈ alphaStableGoodSet α c₀
        · rw [indicator_of_mem hω]; obtain ⟨N, hN⟩ := exists_nat_ge t
          exact ((tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess
            h.1 h.2.1 h.2.2.1 hω N).tendsto_at ⟨h.2.2.2, hN⟩).limUnder_eq.symm
        · simp [strictlyAlphaStablePosProcess_def, h, hω]]
    exact (StronglyMeasurable.limUnder fun n ↦ (measurable_prmCompBand measurableSet_Ioi
      t).stronglyMeasurable).measurable.indicator (measurableSet_alphaStableGoodSet α c₀)
  · rw [show strictlyAlphaStablePosProcess α c₀ t = fun _ ↦ 0 from
      funext fun ω ↦ by simp [strictlyAlphaStablePosProcess_def, h]]
    exact measurable_const
private theorem prmCompBand_Ioi_pow_sub_of_good {α c₀ s t : ℝ}
    {ω : Measure (ℝ × ℝ)} (hω : ω ∈ alphaStableGoodSet α c₀) (hs : 0 ≤ s) (hst : s ≤ t) (n : ℕ) :
    prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioi ((2 : ℝ)⁻¹ ^ n)) t ω -
        prmCompBand (strictlyAlphaStableLevyMeasure α c₀) (Ioi ((2 : ℝ)⁻¹ ^ n)) s ω =
      (∫⁻ p in Ioc s t ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω).toReal -
        (t - s) * ∫ x in Ioi ((2 : ℝ)⁻¹ ^ n), x ∂strictlyAlphaStableLevyMeasure α c₀ := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hsub := prmLinteg_Ioc_toReal_sub (B := Ioi ((2 : ℝ)⁻¹ ^ n)) measurableSet_Ioi hs hst
    (prmLinteg_ne_top_of_le hN (lintegral_Ioi_pow_lt_top_of_good hω n N))
  simp only [prmCompBand_def, hs, hs.trans hst, ↓reduceIte]; linarith
private theorem integrable_sub_sin_stableLevyMeasure {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Integrable (fun x : ℝ ↦ x - Real.sin x) (stableLevyMeasure α 1) := by
  let μ := stableLevyMeasure α 1
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ x - Real.sin x) μ :=
    (continuous_id.sub Real.continuous_sin).aestronglyMeasurable
  have h1 : IntegrableOn (fun x : ℝ ↦ x - Real.sin x) (Ioc 0 1) μ :=
    (integrableOn_sq_stableLevyMeasure_Ioc hα2 (r := 1)).mono' hm.restrict <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hle := Real.abs_sub_sin_le x; rw [abs_of_pos hx.1] at hle
      rw [Real.norm_eq_abs]; nlinarith [hx.1, hx.2, sq_nonneg x]
  have h2 : IntegrableOn (fun x : ℝ ↦ x - Real.sin x) (Ioi 1) μ :=
    (by simpa [IntegrableOn, strictlyAlphaStableLevyMeasure_def] using
      (integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi (c₀ := 1) hα1 hα2 one_pos).const_mul 2
      : IntegrableOn (fun x : ℝ ↦ 2 * x) (Ioi 1) μ).mono' hm.restrict <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
      rw [Real.norm_eq_abs]; linarith [abs_sub_le x 0 (Real.sin x), Real.abs_sin_le_one x,
        abs_of_pos (zero_lt_one.trans hx), show |0 - Real.sin x| = |Real.sin x| by simp,
        show |x - 0| = |x| by simp]
  have hpos : IntegrableOn (fun x : ℝ ↦ x - Real.sin x) (Ioi 0) μ := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2
  have huniv : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[μ] univ := ae_eq_set.mpr
    ⟨by simp, measure_mono_null (fun x hx ↦ not_lt.mp hx.2) (stableLevyMeasure_one_Iic_zero α)⟩
  rwa [← integrableOn_univ, ← integrableOn_congr_set_ae huniv]
private theorem integral_exp_sub_one_sub_id_stableLevyMeasure {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (u : ℝ) : ∫ x, (Complex.exp ((u * x : ℝ) * Complex.I) - 1 - (u * x : ℝ) * Complex.I)
        ∂stableLevyMeasure α 1 = stableCharacteristicExponent α 1 u -
      ((u * ∫ x, (x - Real.sin x) ∂stableLevyMeasure α 1 : ℝ) : ℂ) * Complex.I := by
  have h1 := TauCeti.Probability.integrable_exp_sub_one_sub_sin_stableLevyMeasure α 1 u
  have h2 := ((integrable_sub_sin_stableLevyMeasure hα1 hα2).const_mul u).ofReal.mul_const Complex.I
  rw [show (fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I) - 1 - (u * x : ℝ) * Complex.I) =
      fun x ↦ (Complex.exp ((u * x : ℝ) * Complex.I) - 1 - (u * Real.sin x : ℝ) * Complex.I) -
        ((u * (x - Real.sin x) : ℝ) : ℂ) * Complex.I from funext fun x ↦ by push_cast; ring,
    integral_sub h1 (g := fun x : ℝ ↦ ((u * (x - Real.sin x) : ℝ) : ℂ) * Complex.I) h2,
    integral_mul_const,
    TauCeti.Probability.integral_exp_sub_one_sub_sin_stableLevyMeasure ⟨by linarith, hα2⟩
      (by norm_num) u]; congr 2
  have hcr := Complex.ofRealCLM.integral_comp_comm
    ((integrable_sub_sin_stableLevyMeasure hα1 hα2).const_mul u)
  dsimp [Complex.ofRealCLM] at hcr; rw [hcr, integral_const_mul, Complex.ofReal_mul]
private theorem charFun_map_strictlyAlphaStablePosProcess_sub_aux {α c₀ s t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (hs : 0 ≤ s) (hst : s ≤ t) (u : ℝ) :
    charFun ((strictlyAlphaStableLaw α c₀).map (fun ω ↦
        strictlyAlphaStablePosProcess α c₀ t ω - strictlyAlphaStablePosProcess α c₀ s ω)) u =
      Complex.exp (((t - s) * c₀ : ℝ) * ∫ x, (Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
        (u * x : ℝ) * Complex.I) ∂stableLevyMeasure α 1) := by
  let ν := strictlyAlphaStableLevyMeasure α c₀; let P := strictlyAlphaStableLaw α c₀
  let Δ (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ :=
    (∫⁻ p in Ioc s t ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω).toReal -
      (t - s) * ∫ x in Ioi ((2 : ℝ)⁻¹ ^ n), x ∂ν
  have hΔ_meas (n : ℕ) : Measurable (Δ n) :=
    (measurable_prmLinteg (measurableSet_Ioc.prod measurableSet_Ioi)).ennreal_toReal.sub
      measurable_const
  have hΔ_cf (n : ℕ) : charFun (P.map (Δ n)) u = Complex.exp ((t - s : ℝ) * ∫ x in
      Ioi ((2 : ℝ)⁻¹ ^ n), (Complex.exp ((u * x : ℝ) * Complex.I) - 1 -
        (u * x : ℝ) * Complex.I) ∂ν) := by
    let J (ω : Measure (ℝ × ℝ)) : ℝ :=
      (∫⁻ p in Ioc s t ×ˢ Ioi ((2 : ℝ)⁻¹ ^ n), ENNReal.ofReal p.2 ∂ω).toReal
    let c : ℝ := (t - s) * ∫ x in Ioi ((2 : ℝ)⁻¹ ^ n), x ∂ν
    have hJm : Measurable J :=
      (measurable_prmLinteg (measurableSet_Ioc.prod measurableSet_Ioi)).ennreal_toReal
    have h1 : charFun (P.map (Δ n)) u = Complex.exp (-(u * c : ℝ) * Complex.I) *
        charFun (P.map J) u := by
      rw [charFun_apply_real, integral_map (hΔ_meas n).aemeasurable (by fun_prop),
        charFun_apply_real, integral_map hJm.aemeasurable (by fun_prop), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        dsimp only; rw [← Complex.exp_add]; congr 1; simp [Δ, J, c]; ring)
    have hJcf := charFun_map_prmJumpSum_Ioc (ν := ν) (B := Ioi ((2 : ℝ)⁻¹ ^ n)) measurableSet_Ioi
      (Ioi_subset_Ioi (by positivity))
      (strictlyAlphaStableLevyMeasure_Ioi_lt_top hα1 hα2 (by positivity)) hs hst u
    rw [h1]; dsimp only [P, J, strictlyAlphaStableLaw, strictlyAlphaStableIntensity]
    rw [hJcf, ← Complex.exp_add]; congr 1
    have : IsFiniteMeasure (ν.restrict (Ioi ((2 : ℝ)⁻¹ ^ n))) := ⟨by
      simpa using strictlyAlphaStableLevyMeasure_Ioi_lt_top (c₀ := c₀) hα1 hα2 (by positivity)⟩
    have hi1 : IntegrableOn (fun x : ℝ ↦ Complex.exp ((u * x : ℝ) * Complex.I) - 1)
        (Ioi ((2 : ℝ)⁻¹ ^ n)) ν :=
      Integrable.mono' (integrable_const (2 : ℝ)) (by fun_prop) (ae_of_all _ fun x ↦
        (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
    have hid_u := (integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi (c₀ := c₀) hα1 hα2
      (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n)).const_mul u
    have hi2 : IntegrableOn (fun x : ℝ ↦ ((u * x : ℝ) : ℂ) * Complex.I)
        (Ioi ((2 : ℝ)⁻¹ ^ n)) ν := hid_u.ofReal.mul_const Complex.I
    rw [integral_sub hi1 hi2, integral_mul_const]
    have hcr := Complex.ofRealCLM.integral_comp_comm
      (hid_u : Integrable (fun x ↦ u * x) (ν.restrict (Ioi ((2 : ℝ)⁻¹ ^ n))))
    dsimp [Complex.ofRealCLM] at hcr; rw [hcr, integral_const_mul, Complex.ofReal_mul]
    simp only [c, Complex.ofReal_mul, Complex.ofReal_sub]; ring
  have hcf_tend : Tendsto (fun n ↦ charFun (P.map (Δ n)) u) atTop
      (𝓝 (charFun (P.map (fun ω ↦ strictlyAlphaStablePosProcess α c₀ t ω -
        strictlyAlphaStablePosProcess α c₀ s ω)) u)) := by
    simp_rw [charFun_apply_real]
    rw [integral_map (φ := fun ω ↦ strictlyAlphaStablePosProcess α c₀ t ω -
        strictlyAlphaStablePosProcess α c₀ s ω) ((measurable_strictlyAlphaStablePosProcess α c₀
        t).sub (measurable_strictlyAlphaStablePosProcess α c₀ s)).aemeasurable (by fun_prop)]
    simp_rw [show ∀ n, ∫ x, Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) ∂P.map (Δ n) =
        ∫ ω, Complex.exp ((u : ℂ) * (Δ n ω : ℂ) * Complex.I) ∂P from
      fun n ↦ integral_map (hΔ_meas n).aemeasurable (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦ by fun_prop)
      (integrable_const 1) (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge t
    have hlim := tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀ hω N
    exact ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)).tendsto _).comp (((hlim.tendsto_at ⟨hs.trans hst, hN⟩).sub
      (hlim.tendsto_at ⟨hs, hst.trans hN⟩)).congr
      (fun n ↦ prmCompBand_Ioi_pow_sub_of_good hω hs hst n))
  let g (x : ℝ) : ℂ := Complex.exp ((u * x : ℝ) * Complex.I) - 1 - (u * x : ℝ) * Complex.I
  have hg_int : Integrable g (stableLevyMeasure α 1) :=
    ((TauCeti.Probability.integrable_exp_sub_one_sub_sin_stableLevyMeasure α 1 u).sub
      (((integrable_sub_sin_stableLevyMeasure hα1 hα2).const_mul u).ofReal.mul_const
        Complex.I)).congr (ae_of_all _ fun x ↦ by dsimp [g]; push_cast; ring)
  have hdom : Tendsto (fun n ↦ ∫ x, (Ioi ((2 : ℝ)⁻¹ ^ n)).indicator g x ∂stableLevyMeasure α 1)
      atTop (𝓝 (∫ x, g x ∂stableLevyMeasure α 1)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖)
      (fun n ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi) hg_int.norm
      (fun n ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self g x) ?_
    filter_upwards [show ∀ᵐ x ∂stableLevyMeasure α 1, 0 < x by
      rw [ae_iff]; exact measure_mono_null (fun x hx ↦ not_lt.mp hx)
        (stableLevyMeasure_one_Iic_zero α)] with x hx
    exact tendsto_const_nhds.congr' (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
      (by positivity) (by norm_num)).eventually (Iio_mem_nhds hx)).mono
      fun n hn ↦ (indicator_of_mem hn g).symm)
  have hrhs := Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := (((t - s) * c₀ : ℝ) : ℂ))).mul hdom)
  refine tendsto_nhds_unique hcf_tend (hrhs.congr fun n ↦ ?_); rw [comp_apply, hΔ_cf n]; congr 1
  rw [integral_indicator measurableSet_Ioi, show ν = ENNReal.ofReal c₀ • stableLevyMeasure α 1 from
    rfl, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc₀.le,
    Complex.real_smul, Complex.ofReal_mul]; dsimp only [g]; ring
private theorem integral_sub_sin_stableLevyMeasure {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∫ x, (x - Real.sin x) ∂stableLevyMeasure α 1 = -Real.tan (Real.pi * α / 2) := by
  let μ := stableLevyMeasure α 1
  let u (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hu_pos (n : ℕ) : 0 < u n := by positivity
  have hu_le (n : ℕ) : u n ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hu_tend : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let f (n : ℕ) (x : ℝ) : ℝ := (Real.exp (-(u n) * x) - 1 + u n * x) / u n
  have hf_nonneg (n : ℕ) (x : ℝ) : 0 ≤ f n x :=
    div_nonneg (by linarith [Real.add_one_le_exp (-(u n) * x)]) (hu_pos n).le
  have hf_le_mul_sq (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : f n x ≤ u n * x ^ 2 := by
    have hy : 0 ≤ u n * x := mul_nonneg (hu_pos n).le hx
    have hpoly : 0 ≤ 1 - u n * x + (u n * x) ^ 2 := by nlinarith [sq_nonneg (u n * x - 1 / 2)]
    have hexp_ge : 1 ≤ (1 - u n * x + (u n * x) ^ 2) * Real.exp (u n * x) := by
      have h1 : 1 + u n * x ≤ Real.exp (u n * x) := by linarith [Real.add_one_le_exp (u n * x)]
      nlinarith [mul_nonneg hpoly (sub_nonneg.mpr h1), mul_nonneg (sq_nonneg (u n * x)) hy]
    have hexp_le : Real.exp (-(u n) * x) ≤ 1 - u n * x + (u n * x) ^ 2 := by
      rw [neg_mul, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)
    rw [show f n x = (Real.exp (-(u n) * x) - 1 + u n * x) / u n from rfl,
      div_le_iff₀ (hu_pos n)]
    nlinarith
  have hf_le_id (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : f n x ≤ x := by
    have hexp_le : Real.exp (-(u n) * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hu_pos n])
    rw [show f n x = (Real.exp (-(u n) * x) - 1 + u n * x) / u n from rfl,
      div_le_iff₀ (hu_pos n)]
    nlinarith
  let bound (x : ℝ) : ℝ := if x ≤ 1 then x ^ 2 else x
  have hbound_int : Integrable bound μ := by
    have h1 : IntegrableOn bound (Ioc 0 1) μ :=
      (integrableOn_sq_stableLevyMeasure_Ioc hα2 (r := 1)).congr_fun
        (fun x hx ↦ by simp [bound, hx.2]) measurableSet_Ioc
    have h2 : IntegrableOn bound (Ioi 1) μ :=
      (by simpa [IntegrableOn, strictlyAlphaStableLevyMeasure_def] using
        integrableOn_id_strictlyAlphaStableLevyMeasure_Ioi (c₀ := 1) hα1 hα2 one_pos
        : IntegrableOn (fun x : ℝ ↦ x) (Ioi 1) μ).congr_fun
        (fun x (hx : 1 < x) ↦ by simp [bound, not_le.mpr hx]) measurableSet_Ioi
    have hpos : IntegrableOn bound (Ioi 0) μ := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h1.union h2
    have huniv : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[μ] univ := ae_eq_set.mpr
      ⟨by simp, measure_mono_null (fun x hx ↦ not_lt.mp hx.2) (stableLevyMeasure_one_Iic_zero α)⟩
    rwa [← integrableOn_univ, ← integrableOn_congr_set_ae huniv]
  have hμ_pos : ∀ᵐ x ∂μ, 0 < x := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ not_lt.mp hx) (stableLevyMeasure_one_Iic_zero α)
  have hf_bound (n : ℕ) : ∀ᵐ x ∂μ, ‖f n x‖ ≤ bound x := by
    filter_upwards [hμ_pos] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg n x)]
    by_cases hx1 : x ≤ 1
    · simp only [bound, hx1, ↓reduceIte]
      exact (hf_le_mul_sq n hx.le).trans (by nlinarith [hu_le n, sq_nonneg x])
    · simp only [bound, hx1, ↓reduceIte]
      exact hf_le_id n hx.le
  have hf_meas (n : ℕ) : AEStronglyMeasurable (f n) μ := by fun_prop
  have hf_int (n : ℕ) : Integrable (f n) μ := hbound_int.mono' (hf_meas n) (hf_bound n)
  have hf_tend : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ))
      bound hf_meas hbound_int hf_bound <| by
        filter_upwards [hμ_pos] with x hx
        exact squeeze_zero (fun n ↦ hf_nonneg n x) (fun n ↦ hf_le_mul_sq n hx.le)
          (by simpa using hu_tend.mul_const (x ^ 2))
    simpa only [integral_zero] using h0
  have hsub_eq (n : ℕ) : ∫ x, f n x ∂μ - ∫ x, (x - Real.sin x) ∂μ =
      Real.tan (Real.pi * α / 2) - (u n) ^ (α - 1) / Real.cos (Real.pi * α / 2) := by
    rw [← integral_sub (hf_int n) (integrable_sub_sin_stableLevyMeasure hα1 hα2)]
    have hfun : (fun x : ℝ ↦ f n x - (x - Real.sin x)) =
        fun x ↦ (Real.exp (-(u n) * x) - 1 - (-(u n)) * Real.sin x) / u n := by
      ext x; dsimp [f]; field_simp [(hu_pos n).ne']; ring
    rw [hfun, integral_div,
      TauCeti.Probability.integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one
        ⟨by linarith, hα2⟩ hα1.ne' (by norm_num) (by linarith [hu_pos n]),
      abs_neg, abs_of_pos (hu_pos n), Real.rpow_sub (hu_pos n), Real.rpow_one,
      sub_div, div_right_comm]
    congr 1
    have hu0 : u n ≠ 0 := (hu_pos n).ne'
    field_simp [hu0]
  have hrhs_tend : Tendsto
      (fun n ↦ Real.tan (Real.pi * α / 2) - (u n) ^ (α - 1) / Real.cos (Real.pi * α / 2))
      atTop (𝓝 (Real.tan (Real.pi * α / 2))) := by
    have hpow : Tendsto (fun n ↦ (u n) ^ (α - 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by linarith : α - 1 ≠ 0)] using
        (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α - 1)).continuousAt.tendsto.comp
          hu_tend
    simpa using tendsto_const_nhds.sub (hpow.div_const (Real.cos (Real.pi * α / 2)))
  have hlhs_tend : Tendsto (fun n ↦ ∫ x, f n x ∂μ - ∫ x, (x - Real.sin x) ∂μ) atTop
      (𝓝 (0 - ∫ x, (x - Real.sin x) ∂μ)) := hf_tend.sub tendsto_const_nhds
  have heq := tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun n ↦ (hsub_eq n).symm)
  linarith

/-- Exact characteristic function of the marginal `strictlyAlphaStablePosProcess α c₀ t`. -/
theorem charFun_map_strictlyAlphaStablePosProcess {α c₀ t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (ht : 0 ≤ t) (u : ℝ) :
    charFun ((strictlyAlphaStableLaw α c₀).map (strictlyAlphaStablePosProcess α c₀ t)) u =
      Complex.exp (-(t * c₀ : ℝ) * (|u| ^ α : ℝ) *
        (1 - Complex.I * Real.sign u * Real.tan (Real.pi * α / 2))) := by
  have hcf := charFun_map_strictlyAlphaStablePosProcess_sub_aux hα1 hα2 hc₀ le_rfl ht u
  simp only [strictlyAlphaStablePosProcess_zero, sub_zero] at hcf
  rw [hcf, integral_exp_sub_one_sub_id_stableLevyMeasure hα1 hα2 u,
    integral_sub_sin_stableLevyMeasure hα1 hα2]
  congr 1; by_cases hu : u = 0
  · simp [hu, Real.zero_rpow (by linarith : α ≠ 0)]
  · rw [TauCeti.Probability.stableCharacteristicExponent_of_ne_one_of_ne_zero hα1.ne' 1 hu]
    push_cast; ring

/-- Exact characteristic function of the marginal `strictlyAlphaStableNegProcess α c₀ t`. -/
theorem charFun_map_strictlyAlphaStableNegProcess {α c₀ t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (ht : 0 ≤ t) (u : ℝ) :
    charFun ((strictlyAlphaStableLaw α c₀).map (strictlyAlphaStableNegProcess α c₀ t)) u =
      Complex.exp (-(t * c₀ : ℝ) * (|u| ^ α : ℝ) *
        (1 + Complex.I * Real.sign u * Real.tan (Real.pi * α / 2))) := by
  have hneg : charFun ((strictlyAlphaStableLaw α c₀).map (strictlyAlphaStableNegProcess α c₀ t)) u =
      charFun ((strictlyAlphaStableLaw α c₀).map (strictlyAlphaStablePosProcess α c₀ t)) (-u) := by
    rw [show (strictlyAlphaStableLaw α c₀).map (strictlyAlphaStableNegProcess α c₀ t) =
        ((strictlyAlphaStableLaw α c₀).map (strictlyAlphaStablePosProcess α c₀ t)).map Neg.neg by
          rw [Measure.map_map measurable_neg (measurable_strictlyAlphaStablePosProcess α c₀ t)]
          rfl, charFun_apply_real, integral_map measurable_neg.aemeasurable (by fun_prop),
        charFun_apply_real]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [Complex.ofReal_neg]; ring_nf)
  rw [hneg, charFun_map_strictlyAlphaStablePosProcess hα1 hα2 hc₀ ht (-u)]
  congr 1; simp only [abs_neg, Real.sign_neg, Complex.ofReal_neg]; ring
private theorem hasLaw_strictlyAlphaStable_aux {α c₀ t β : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (ht : 0 ≤ t) (hβ : |β| ≤ 1)
    {X : Measure (ℝ × ℝ) → ℝ} (hXm : Measurable X)
    (hcf : ∀ u : ℝ, charFun ((strictlyAlphaStableLaw α c₀).map X) u =
      Complex.exp (-(t * c₀ : ℝ) * (|u| ^ α : ℝ) *
        (1 - Complex.I * β * Real.sign u * Real.tan (Real.pi * α / 2)))) :
    HasLaw X (stableMeasure α β ((Real.toNNReal (t * c₀)) ^ α⁻¹)
      (β * (((Real.toNNReal (t * c₀)) ^ α⁻¹ : ℝ≥0) : ℝ) * Real.tan (Real.pi * α / 2)))
      (strictlyAlphaStableLaw α c₀) := by
  let s : ℝ≥0 := (Real.toNNReal (t * c₀)) ^ α⁻¹
  refine ⟨hXm.aemeasurable, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  rw [hcf u, TauCeti.Probability.charFun_stableMeasure ⟨by linarith, hα2.le⟩ hβ,
    TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1.ne'
      (by linarith) β s, TauCeti.Probability.stableS1Location_of_ne_one hα1.ne' β]
  have hsα : ((s : ℝ) ^ α) = t * c₀ := by
    rw [show (s : ℝ) = (t * c₀) ^ α⁻¹ by simp [s, NNReal.coe_rpow,
      Real.coe_toNNReal _ (mul_nonneg ht hc₀.le)], ← Real.rpow_mul (mul_nonneg ht hc₀.le),
      inv_mul_cancel₀ (by linarith), Real.rpow_one]
  congr 1; rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg s),
    Real.mul_rpow (NNReal.coe_nonneg s) (abs_nonneg u), hsα,
    show β * (((Real.toNNReal (t * c₀)) ^ α⁻¹ : ℝ≥0) : ℝ) * Real.tan (Real.pi * α / 2) -
      β * (s : ℝ) * Real.tan (Real.pi * α / 2) = 0 from sub_self _]; push_cast; ring

/-- Exact marginal stable law of `strictlyAlphaStablePosProcess α c₀ t` in Nolan's `S₀`
parameterization (with `S₁` location equal to `0`). -/
theorem hasLaw_strictlyAlphaStablePosProcess {α c₀ t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (ht : 0 ≤ t) :
    HasLaw (strictlyAlphaStablePosProcess α c₀ t)
      (stableMeasure α 1 ((Real.toNNReal (t * c₀)) ^ α⁻¹)
        ((((Real.toNNReal (t * c₀)) ^ α⁻¹ : ℝ≥0) : ℝ) * Real.tan (Real.pi * α / 2)))
      (strictlyAlphaStableLaw α c₀) := by
  simpa only [one_mul] using hasLaw_strictlyAlphaStable_aux (β := 1) hα1 hα2 hc₀ ht (by norm_num)
    (measurable_strictlyAlphaStablePosProcess α c₀ t) fun u ↦ by
      simpa only [Complex.ofReal_one, mul_one] using
        charFun_map_strictlyAlphaStablePosProcess hα1 hα2 hc₀ ht u

/-- Exact marginal stable law of `strictlyAlphaStableNegProcess α c₀ t` in Nolan's `S₀`
parameterization (with `S₁` location equal to `0`). -/
theorem hasLaw_strictlyAlphaStableNegProcess {α c₀ t : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (ht : 0 ≤ t) :
    HasLaw (strictlyAlphaStableNegProcess α c₀ t)
      (stableMeasure α (-1) ((Real.toNNReal (t * c₀)) ^ α⁻¹)
        (-((((Real.toNNReal (t * c₀)) ^ α⁻¹ : ℝ≥0) : ℝ) * Real.tan (Real.pi * α / 2))))
      (strictlyAlphaStableLaw α c₀) := by
  have hm : Measurable (strictlyAlphaStableNegProcess α c₀ t) :=
    (measurable_strictlyAlphaStablePosProcess α c₀ t).neg
  simpa only [neg_mul, one_mul] using hasLaw_strictlyAlphaStable_aux (β := -1) hα1 hα2 hc₀ ht
    (by norm_num) hm fun u ↦ by
      rw [charFun_map_strictlyAlphaStableNegProcess hα1 hα2 hc₀ ht u]; congr 1; push_cast; ring

/-- `strictlyAlphaStablePosProcess α c₀` is a canonical càdlàg spectrally positive Lévy process. -/
theorem isSpectrallyPositiveLevyProcess_strictlyAlphaStablePosProcess {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) :
    IsSpectrallyPositiveLevyProcess (strictlyAlphaStableLaw α c₀)
      (strictlyAlphaStablePosProcess α c₀) := by
  let P := strictlyAlphaStableLaw α c₀; let Y := strictlyAlphaStablePosProcess α c₀
  have hstat : ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t →
      P.map (fun ω ↦ Y t ω - Y s ω) = P.map (Y (t - s)) := fun s t hs hst ↦
    Measure.ext_of_charFun <| funext fun u ↦ by
      rw [charFun_map_strictlyAlphaStablePosProcess_sub_aux hα1 hα2 hc₀ hs hst u]
      simpa [Y, strictlyAlphaStablePosProcess_zero] using
        (charFun_map_strictlyAlphaStablePosProcess_sub_aux hα1 hα2 hc₀ le_rfl (sub_nonneg.mpr hst)
          u).symm
  have hindep : HasIndepIncrements (fun t : ℝ≥0 ↦ Y t) P := by
    intro n t ht
    have hdisj : Pairwise (Disjoint on fun i : Fin n ↦
        Ioc (t i.castSucc : ℝ) (t i.succ : ℝ) ×ˢ (univ : Set ℝ)) := fun i j hij ↦ by
      wlog hlt : i < j generalizing i j
      · exact (this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      exact Set.disjoint_prod.mpr (Or.inl (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge
        (h1.2.trans (NNReal.coe_le_coe.mpr (ht (Fin.succ_le_castSucc_iff.mpr hlt)))) h2.1))
    have hres := (isPRM_poissonLaw (strictlyAlphaStableIntensity α c₀)).iIndepFun_restrict
      (fun _ ↦ measurableSet_Ioc.prod .univ) hdisj
    let φ (i : Fin n) (μ : Measure (ℝ × ℝ)) : ℝ := limUnder atTop fun k ↦
      (∫⁻ p in univ ×ˢ Ioi ((2 : ℝ)⁻¹ ^ k), ENNReal.ofReal p.2 ∂μ).toReal - ((t i.succ : ℝ) -
        (t i.castSucc : ℝ)) * ∫ x in Ioi ((2 : ℝ)⁻¹ ^ k), x ∂strictlyAlphaStableLevyMeasure α c₀
    have hφm (i : Fin n) : Measurable (φ i) := (StronglyMeasurable.limUnder fun k ↦
      ((measurable_prmLinteg (MeasurableSet.univ.prod measurableSet_Ioi)).ennreal_toReal.sub
        measurable_const).stronglyMeasurable).measurable
    refine (hres.comp φ hφm).congr fun i ↦ ?_
    filter_upwards [ae_alphaStableGoodSet hα1 hα2 hc₀] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_ge (t i.succ : ℝ)
    have hst : (t i.castSucc : ℝ) ≤ (t i.succ : ℝ) :=
      NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i))
    have hlim := tendstoUniformlyOn_prmCompBand_Ioi_strictlyAlphaStablePosProcess hα1 hα2 hc₀ hω N
    refine (((hlim.tendsto_at ⟨NNReal.coe_nonneg _, hN⟩).sub
        (hlim.tendsto_at ⟨NNReal.coe_nonneg _, hst.trans hN⟩)).congr fun k ↦ ?_).limUnder_eq
    rw [prmCompBand_Ioi_pow_sub_of_good hω (NNReal.coe_nonneg _) hst k]
    simp only [id_eq, lintegral_restrict_Ioc_prod measurableSet_Ioi]
  have hcont : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun s ↦ P {ω | ε < ‖Y s ω - Y t ω‖}) (𝓝[Ici 0] t) (𝓝 0) := by
    intro t ht ε hε; have hmY (a : ℝ) := measurable_strictlyAlphaStablePosProcess α c₀ a
    have hzero_lim : Tendsto (fun h : ℝ ↦ P {ω | ε < |Y h ω|}) (𝓝[≥] 0) (𝓝 0) := by
      refine tendsto_of_seq_tendsto fun u hu ↦ ?_
      have hunn : ∀ᶠ n in atTop, 0 ≤ u n := (tendsto_nhdsWithin_iff.mp hu).2
      let f (n : ℕ) (ω : Measure (ℝ × ℝ)) : ℝ≥0∞ := ({ω | ε < |Y (u n) ω|}).indicator 1 ω
      have hEm (n : ℕ) : MeasurableSet {ω | ε < |Y (u n) ω|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmY (u n)))
      have hf_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 0) := ae_of_all _ fun ω ↦ by
        have hrc' : Tendsto (fun r : ℝ≥0 ↦ Y (r : ℝ) ω) (𝓝[≥] 0) (𝓝 0) := by
          simpa [Y, strictlyAlphaStablePosProcess_zero] using (continuousWithinAt_Ioi_iff_Ici.mp
            ((isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1.isRightContinuous
              0)).tendsto
        have hmax : Tendsto (fun n ↦ max (u n) 0) atTop (𝓝 (0 : ℝ)) := by
          simpa using (hu.mono_right nhdsWithin_le_nhds).max (tendsto_const_nhds (x := (0 : ℝ)))
        have h1 : Tendsto (fun n ↦ (⟨max (u n) 0, le_max_right _ _⟩ : ℝ≥0)) atTop (𝓝[≥] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (NNReal.tendsto_coe.mp hmax)
            (.of_forall fun _ ↦ NNReal.coe_nonneg _)
        have htend : Tendsto (fun n ↦ Y (u n) ω) atTop (𝓝 0) := (hrc'.comp h1).congr'
          (hunn.mono fun n hn ↦ by change Y (max (u n) 0) ω = _; rw [max_eq_left hn])
        have hev : ∀ᶠ n in atTop, |Y (u n) ω| < ε :=
          ((continuous_abs.tendsto 0).comp htend).eventually
            (by simpa [abs_zero] using (show ∀ᶠ y in 𝓝 (0 : ℝ), y < ε from Iio_mem_nhds hε))
        exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by simp [f, not_lt_of_ge hn.le])
      have hdom := tendsto_lintegral_of_dominated_convergence (μ := P) (F := f) (f := fun _ ↦ 0)
        (bound := fun _ ↦ 1) (fun n ↦ measurable_const.indicator (hEm n))
        (fun n ↦ ae_of_all _ fun ω ↦ by by_cases h : ε < |Y (u n) ω| <;> simp [f, h])
        (by simp) hf_lim
      rw [lintegral_zero] at hdom; exact hdom.congr fun n ↦ lintegral_indicator_one (hEm n)
    have habs_tend : Tendsto (fun s : ℝ ↦ |s - t|) (𝓝[Ici 0] t) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [sub_self, abs_zero] using
          ((continuous_sub_right t).abs.tendsto t).mono_left nhdsWithin_le_nhds)
        (.of_forall fun _ ↦ abs_nonneg _)
    have hstep {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
        P {ω | ε < |Y (b - a) ω|} = P {ω | ε < |Y b ω - Y a ω|} := by
      have hU : MeasurableSet {x : ℝ | ε < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hmsub : Measurable (fun ω ↦ Y b ω - Y a ω) := (hmY b).sub (hmY a)
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ {x | ε < |x|}) (hstat ha hab)
      rw [Measure.map_apply hmsub hU, Measure.map_apply (hmY (b - a)) hU] at h1; exact h1.symm
    refine (hzero_lim.comp habs_tend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
    change P {ω | ε < |Y |s - t| ω|} = P {ω | ε < |Y s ω - Y t ω|}
    rcases le_total t s with hts | hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hstep ht hts
    · rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; simpa only [abs_sub_comm] using hstep hs hst
  exact ⟨⟨⟨inferInstance, fun t _ ↦ measurable_strictlyAlphaStablePosProcess α c₀ t,
      ae_of_all _ (strictlyAlphaStablePosProcess_zero α c₀), hindep, hstat, hcont⟩,
    fun ω ↦ (isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1,
    strictlyAlphaStablePosProcess_zero α c₀⟩,
    isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀⟩

/-- `strictlyAlphaStableNegProcess α c₀` is a canonical càdlàg spectrally negative Lévy process. -/
theorem isSpectrallyNegativeLevyProcess_strictlyAlphaStableNegProcess {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) : IsSpectrallyNegativeLevyProcess
      (strictlyAlphaStableLaw α c₀) (strictlyAlphaStableNegProcess α c₀) :=
  isSpectrallyNegativeLevyProcess_neg_iff.mpr
    (isSpectrallyPositiveLevyProcess_strictlyAlphaStablePosProcess hα1 hα2 hc₀)
end LevyAndCharFun

section SkorokhodAndWitness
/-- A càdlàg path on `ℝ≥0` restricts to a càdlàg path on the unit interval `I`. -/
theorem isCadlagOnIcc_of_isCadlag_nnreal {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) : IsCadlagOnIcc (fun t : I ↦ f (t : ℝ)) := by
  let ι : I → ℝ≥0 := fun t ↦ ⟨(t : ℝ), t.property.1⟩
  have hι : Continuous ι := continuous_induced_rng.mpr continuous_subtypeVal
  refine ⟨fun t _ ↦ (hf.isRightContinuous (ι t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
        ((hι.tendsto t).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ h ↦ h)),
    fun t _ ↦ let ⟨L, hL⟩ := hf.tendsto_nhdsLT (ι t); ⟨L, hL.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ι
        ((hι.tendsto t).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ h ↦ h))⟩⟩

/-- Restriction of `strictlyAlphaStablePosProcess α c₀` to `[0, 1]` as a `SkorokhodD01`. -/
def strictlyAlphaStablePosD01 (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) : SkorokhodD01 :=
  ⟨fun t : I ↦ strictlyAlphaStablePosProcess α c₀ (t : ℝ) ω,
    isCadlagOnIcc_of_isCadlag_nnreal (f := fun x ↦ strictlyAlphaStablePosProcess α c₀ x ω)
      (isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1⟩

/-- Restriction of `strictlyAlphaStableNegProcess α c₀` to `[0, 1]` as a `SkorokhodD01`. -/
def strictlyAlphaStableNegD01 (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) : SkorokhodD01 :=
  ⟨fun t : I ↦ strictlyAlphaStableNegProcess α c₀ (t : ℝ) ω,
    isCadlagOnIcc_of_isCadlag_nnreal (f := fun x ↦ strictlyAlphaStableNegProcess α c₀ x ω)
      ((isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1.continuous_comp
        continuous_neg)⟩
theorem strictlyAlphaStablePosD01_def (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) :
    strictlyAlphaStablePosD01 α c₀ ω = ⟨fun t : I ↦ strictlyAlphaStablePosProcess α c₀ (t : ℝ) ω,
      isCadlagOnIcc_of_isCadlag_nnreal (f := fun x ↦ strictlyAlphaStablePosProcess α c₀ x ω)
        (isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1⟩ := rfl
theorem strictlyAlphaStableNegD01_def (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) :
    strictlyAlphaStableNegD01 α c₀ ω = ⟨fun t : I ↦ strictlyAlphaStableNegProcess α c₀ (t : ℝ) ω,
      isCadlagOnIcc_of_isCadlag_nnreal (f := fun x ↦ strictlyAlphaStableNegProcess α c₀ x ω)
        ((isSpectrallyPositivePath_strictlyAlphaStablePosProcess α c₀ ω).1.continuous_comp
          continuous_neg)⟩ := rfl
@[simp] theorem strictlyAlphaStablePosD01_apply (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) (t : I) :
    strictlyAlphaStablePosD01 α c₀ ω t = strictlyAlphaStablePosProcess α c₀ (t : ℝ) ω := rfl
@[simp] theorem strictlyAlphaStableNegD01_apply (α c₀ : ℝ) (ω : Measure (ℝ × ℝ)) (t : I) :
    strictlyAlphaStableNegD01 α c₀ ω t = strictlyAlphaStableNegProcess α c₀ (t : ℝ) ω := rfl
private theorem measurable_skorokhodD01_of_eval {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → SkorokhodD01} (h : ∀ t : I, Measurable (fun ω ↦ X ω t)) : Measurable X := by
  change Measurable[inferInstance, inferInstance] X
  rw [measurable_iff_comap_le, SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodD01.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  exact iSup_le fun t ↦ by rw [MeasurableSpace.comap_comp]; exact (h t).comap_le

/-- Borel measurability of `strictlyAlphaStablePosD01 α c₀` into `SkorokhodD01`. -/
theorem measurable_strictlyAlphaStablePosD01 (α c₀ : ℝ) :
    Measurable (strictlyAlphaStablePosD01 α c₀) :=
  measurable_skorokhodD01_of_eval fun t ↦ measurable_strictlyAlphaStablePosProcess α c₀ (t : ℝ)

/-- Borel measurability of `strictlyAlphaStableNegD01 α c₀` into `SkorokhodD01`. -/
theorem measurable_strictlyAlphaStableNegD01 (α c₀ : ℝ) :
    Measurable (strictlyAlphaStableNegD01 α c₀) :=
  measurable_skorokhodD01_of_eval fun t ↦
    (measurable_strictlyAlphaStablePosProcess α c₀ (t : ℝ)).neg

/-- Almost sure continuity of `strictlyAlphaStablePosD01 α c₀` at every fixed `t ∈ [0, 1]`. -/
theorem ae_continuousAt_strictlyAlphaStablePosD01 {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (t : I) : ∀ᵐ ω ∂strictlyAlphaStableLaw α c₀,
      ContinuousAt (fun s : I ↦ strictlyAlphaStablePosD01 α c₀ ω s) t := by
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht | ht
  · refine ae_of_all _ fun ω ↦ ?_; rw [← ht, continuousAt_iff_continuous_left'_right']
    exact ⟨by rw [ContinuousWithinAt, nhdsWithin, show Iio (0 : I) = ∅ by ext s; simp]; simp,
      (strictlyAlphaStablePosD01 α c₀ ω).cadlag.tendsto_nhdsGT zero_lt_one⟩
  · filter_upwards [(isSpectrallyPositiveLevyProcess_strictlyAlphaStablePosProcess
      hα1 hα2 hc₀).1.ae_continuousAt (show (0 : ℝ) < (t : ℝ) from ht)] with ω hω
    exact hω.comp continuous_subtypeVal.continuousAt

/-- Almost sure continuity of `strictlyAlphaStableNegD01 α c₀` at every fixed `t ∈ [0, 1]`. -/
theorem ae_continuousAt_strictlyAlphaStableNegD01 {α c₀ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hc₀ : 0 < c₀) (t : I) : ∀ᵐ ω ∂strictlyAlphaStableLaw α c₀,
      ContinuousAt (fun s : I ↦ strictlyAlphaStableNegD01 α c₀ ω s) t :=
  (ae_continuousAt_strictlyAlphaStablePosD01 hα1 hα2 hc₀ t).mono fun _ h ↦ h.neg

/-- Non-vacuity witness at `α = 3 / 2, c₀ = 1`: both spectrally positive and spectrally negative
strictly `(3 / 2)`-stable Lévy processes exist canonically with measurable `SkorokhodD01`
restrictions. -/
theorem exists_strictlyAlphaStable_three_halves :
    IsSpectrallyPositiveLevyProcess (strictlyAlphaStableLaw (3 / 2) 1)
        (strictlyAlphaStablePosProcess (3 / 2) 1) ∧
      IsSpectrallyNegativeLevyProcess (strictlyAlphaStableLaw (3 / 2) 1)
        (strictlyAlphaStableNegProcess (3 / 2) 1) ∧
      Measurable (strictlyAlphaStablePosD01 (3 / 2) 1) ∧
      Measurable (strictlyAlphaStableNegD01 (3 / 2) 1) :=
  ⟨isSpectrallyPositiveLevyProcess_strictlyAlphaStablePosProcess (by norm_num) (by norm_num)
      one_pos, isSpectrallyNegativeLevyProcess_strictlyAlphaStableNegProcess (by norm_num)
      (by norm_num) one_pos, measurable_strictlyAlphaStablePosD01 (3 / 2) 1,
    measurable_strictlyAlphaStableNegD01 (3 / 2) 1⟩
end SkorokhodAndWitness
end ProbabilityTheory
