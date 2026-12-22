module

public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.Probability.Distributions.Exponential.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Meyer–Zheng Pseudopath Topology and Weak Convergence

Reusable Meyer–Zheng pseudopath representation of measurable paths `w : ℝ≥0 → E` as probability
measures on `ℝ≥0 × E` with unit-rate exponential time marginal `λ(dt) = e⁻ᵗ dt`
(`TauCeti.Probability.nnrealExpMeasure 1`), together with Lévy–Prokhorov perturbation bounds,
Meyer–Zheng Slutsky transfer, Prokhorov compactness of the fixed-time-marginal space on compact
metric targets, finite-dimensional convergence to weak convergence of pseudopaths, $L^2(\lambda)$
convergence from weak pseudopath convergence, a Borel left-inverse for right-continuous
`[0, 1]`-valued paths, and examples and counterexamples.

## Main declarations

- **Exponential time measure supplements** (over `TauCeti.Probability.nnrealExpMeasure`):
  `ProbabilityTheory.instNullSingletonClassNNRealExpMeasure`,
  `ProbabilityTheory.ae_pos_nnrealExpMeasure`, `ProbabilityTheory.integral_nnrealExpMeasure`,
  `ProbabilityTheory.nnrealExpMeasure_Ioi`, `ProbabilityTheory.nnrealExpMeasure_Ici`,
  `ProbabilityTheory.nnrealExpMeasure_Ico`, `ProbabilityTheory.nnrealExpMeasure_real_Ico`.
- **Pseudopath map & measurability**: `ProbabilityTheory.pseudopathMeasure`,
  `ProbabilityTheory.pseudopathMeasure_def`, `ProbabilityTheory.pseudopathMeasure_apply`,
  `ProbabilityTheory.integral_pseudopathMeasure`, `ProbabilityTheory.pseudopathMeasure_map_fst`,
  `ProbabilityTheory.pseudopathMeasure_comp`, `ProbabilityTheory.pseudopath`,
  `ProbabilityTheory.pseudopath_def`, `ProbabilityTheory.pseudopath_toMeasure`,
  `ProbabilityTheory.pseudopath_congr_ae`, `ProbabilityTheory.pseudopathOfMeasurable`,
  `ProbabilityTheory.pseudopathOfMeasurable_eq`, `ProbabilityTheory.integral_pseudopath`,
  `ProbabilityTheory.pseudopath_map_fst`, `ProbabilityTheory.pseudopath_comp`,
  `ProbabilityTheory.continuous_map_prodMap_id`,
  `ProbabilityTheory.tendstoInDistribution_pseudopath_comp`,
  `ProbabilityTheory.measurable_pseudopathMeasure_of_uncurry`,
  `ProbabilityTheory.measurable_pseudopath_of_uncurry`.
- **Lévy–Prokhorov bounds & Slutsky transfer**:
  `ProbabilityTheory.levyProkhorovEDist_pseudopathMeasure_le`,
  `ProbabilityTheory.levyProkhorovEDist_pseudopathMeasure_le_sqrt_integral`,
  `ProbabilityTheory.levyProkhorovDist_pseudopathMeasure_le_sqrt_integral`,
  `ProbabilityTheory.tendstoInDistribution_pseudopath_of_integral_dist_tendsto_zero`,
  `ProbabilityTheory.tendsto_integral_nnrealExpMeasure_of_ae_tendsto`,
  `ProbabilityTheory.tendsto_integral_nnrealExpMeasure_of_tendstoUniformlyOn_Icc`.
- **Compactness & fidi convergence**: `ProbabilityTheory.timeMarginalSet`,
  `ProbabilityTheory.timeMarginalSet_def`, `ProbabilityTheory.mem_timeMarginalSet_iff`,
  `ProbabilityTheory.pseudopath_mem_timeMarginalSet`,
  `ProbabilityTheory.isClosed_timeMarginalSet`,
  `ProbabilityTheory.isTightMeasureSet_timeMarginalSet`,
  `ProbabilityTheory.isCompact_timeMarginalSet`,
  `ProbabilityTheory.tendstoInDistribution_pseudopath_of_fidi`.
- **$L^2(\lambda)$ convergence & Borel left-inverse**:
  `ProbabilityTheory.tendsto_integral_sq_sub_of_tendsto_pseudopath`,
  `ProbabilityTheory.evalFromPseudopathApprox`, `ProbabilityTheory.evalFromPseudopathApprox_def`,
  `ProbabilityTheory.evalFromPseudopath`, `ProbabilityTheory.evalFromPseudopath_def`,
  `ProbabilityTheory.evalFromPseudopath_mem_Icc`, `ProbabilityTheory.evalFromPseudopathIcc`,
  `ProbabilityTheory.evalFromPseudopathIcc_def`, `ProbabilityTheory.coe_evalFromPseudopathIcc`,
  `ProbabilityTheory.measurable_evalFromPseudopath`,
  `ProbabilityTheory.measurable_evalFromPseudopathIcc`,
  `ProbabilityTheory.evalFromPseudopath_pseudopath`,
  `ProbabilityTheory.evalFromPseudopathIcc_pseudopath`,
  `ProbabilityTheory.evalFromPseudopathIcc_eq_of_eq_pseudopath`,
  `ProbabilityTheory.pseudopath_evalFromPseudopathIcc`.
- **Examples & counterexamples**: `ProbabilityTheory.pseudopathMeasure_const`,
  `ProbabilityTheory.pseudopath_const_mem_timeMarginalSet`,
  `ProbabilityTheory.evalFromPseudopathIcc_pseudopath_const`, `ProbabilityTheory.spikePathReal`,
  `ProbabilityTheory.spikePathReal_def`, `ProbabilityTheory.spikePathReal_zero`,
  `ProbabilityTheory.measurable_spikePathReal`,
  `ProbabilityTheory.tendsto_pseudopath_spikePathReal`,
  `ProbabilityTheory.not_tendsto_spikePathReal_zero`, `ProbabilityTheory.spikePathIcc`,
  `ProbabilityTheory.spikePathIcc_def`, `ProbabilityTheory.coe_spikePathIcc`,
  `ProbabilityTheory.measurable_spikePathIcc`, `ProbabilityTheory.isRightContinuous_spikePathIcc`,
  `ProbabilityTheory.tendsto_pseudopath_spikePathIcc`,
  `ProbabilityTheory.evalFromPseudopathIcc_spikePathIcc_zero`,
  `ProbabilityTheory.not_continuous_evalFromPseudopathIcc_zero`.

## References

* Siva Athreya, Frank den Hollander, Adrian Röllin, *The Moran model with random resampling
  rates*, arXiv:2402.01333 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace BoundedContinuousFunction
open TauCeti.Probability (nnrealExpMeasure)
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exponential Time Measure Supplements on `ℝ≥0` -/

section NNRealExpMeasure

/-- Every singleton in `ℝ≥0` has zero `nnrealExpMeasure r`-measure. -/
instance instNullSingletonClassNNRealExpMeasure (r : ℝ) :
    NullSingletonClass (nnrealExpMeasure r) where
  measure_singleton t := by
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' {(t : ℝ)} = {t} := by ext s; simp
    have h := Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton (t : ℝ))
      (μ := nnrealExpMeasure r)
    rw [TauCeti.Probability.nnrealExpMeasure_map_coe, hpre] at h
    rw [← h]
    exact measure_singleton (t : ℝ)

/-- Under `nnrealExpMeasure r`, almost every time `t : ℝ≥0` is strictly positive. -/
theorem ae_pos_nnrealExpMeasure (r : ℝ) : ∀ᵐ t ∂nnrealExpMeasure r, (0 : ℝ≥0) < t := by
  rw [TauCeti.Probability.nnrealExpMeasure_def,
    ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi]
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
  exact Real.toNNReal_pos.mpr hx

/-- Exact integral formula against `nnrealExpMeasure r` (`r > 0`) as a density-weighted Lebesgue
integral over `(0, ∞)`. -/
theorem integral_nnrealExpMeasure {r : ℝ} (hr : 0 < r) (f : ℝ≥0 → ℝ) :
    ∫ t, f t ∂nnrealExpMeasure r =
      ∫ x in Set.Ioi (0 : ℝ), f x.toNNReal * (r * Real.exp (-(r * x))) := by
  by_cases hf : AEStronglyMeasurable f (nnrealExpMeasure r)
  · rw [TauCeti.Probability.nnrealExpMeasure_def] at hf ⊢
    rw [integral_map measurable_real_toNNReal.aemeasurable hf,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
    congr 1; ext x; simp [mul_comm]
  · have h_not : ¬ AEStronglyMeasurable (fun x : ℝ ↦ f x.toNNReal * (r * Real.exp (-(r * x))))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      intro hmeas
      apply hf
      have hinv_meas : AEStronglyMeasurable (fun x : ℝ ↦ r⁻¹ * Real.exp (r * x))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
      have h1 : AEStronglyMeasurable (fun x : ℝ ↦ f x.toNNReal)
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (hmeas.mul hinv_meas).congr (ae_of_all _ fun x ↦ by
          dsimp only [Pi.mul_apply]
          have hinv : r * Real.exp (-(r * x)) * (r⁻¹ * Real.exp (r * x)) = 1 := by
            calc r * Real.exp (-(r * x)) * (r⁻¹ * Real.exp (r * x))
                = (r * r⁻¹) * (Real.exp (-(r * x)) * Real.exp (r * x)) := by ring
              _ = 1 * Real.exp (-(r * x) + r * x) := by
                  rw [mul_inv_cancel₀ hr.ne', Real.exp_add]
              _ = 1 := by simp
          rw [mul_assoc, hinv, mul_one])
      have h2 : AEStronglyMeasurable (fun x : ℝ ↦ f x.toNNReal) (expMeasure r) := by
        rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi r]
        exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
      have h3 : AEStronglyMeasurable (fun t : ℝ≥0 ↦ f ((t : ℝ).toNNReal))
          (nnrealExpMeasure r) := by
        rw [← TauCeti.Probability.nnrealExpMeasure_map_coe r] at h2
        exact h2.comp_measurable measurable_coe_nnreal_real
      exact h3.congr (ae_of_all _ fun t ↦ by simp)
    rw [integral_undef (fun hi ↦ hf hi.aestronglyMeasurable),
      integral_undef (fun hi ↦ h_not hi.aestronglyMeasurable)]

/-- Tail measure of `(a, ∞)` under `nnrealExpMeasure r` (`r > 0`). -/
@[simp, grind =]
theorem nnrealExpMeasure_Ioi {r : ℝ} (hr : 0 < r) (a : ℝ≥0) :
    nnrealExpMeasure r (Set.Ioi a) = ENNReal.ofReal (Real.exp (-(r * (a : ℝ)))) := by
  have hset : Set.Ioi a = {u : ℝ≥0 | (a : ℝ) < (u : ℝ)} := by ext u; simp
  rw [hset, TauCeti.Probability.nnrealExpMeasure_setOf_lt hr (a : ℝ), ite_eq_left a.coe_nonneg]

/-- Tail measure of `[a, ∞)` under `nnrealExpMeasure r` (`r > 0`). -/
@[simp, grind =]
theorem nnrealExpMeasure_Ici {r : ℝ} (hr : 0 < r) (a : ℝ≥0) :
    nnrealExpMeasure r (Set.Ici a) = ENNReal.ofReal (Real.exp (-(r * (a : ℝ)))) := by
  have hsplit : Set.Ici a = Set.Ioi a ∪ {a} := by ext t; simp [le_iff_lt_or_eq, or_comm]
  rw [hsplit, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl a))
    (measurableSet_singleton a), measure_singleton, add_zero, nnrealExpMeasure_Ioi hr]

/-- Exact `nnrealExpMeasure r`-measure (`r > 0`) of a half-open interval `[a, b)` for `a ≤ b`. -/
theorem nnrealExpMeasure_Ico {r : ℝ} (hr : 0 < r) {a b : ℝ≥0} (hab : a ≤ b) :
    nnrealExpMeasure r (Set.Ico a b) =
      ENNReal.ofReal (Real.exp (-(r * (a : ℝ))) - Real.exp (-(r * (b : ℝ)))) := by
  have hdiff : Set.Ico a b = Set.Ici a \ Set.Ici b := by ext t; simp
  rw [hdiff, measure_sdiff (Set.Ici_subset_Ici.mpr hab) measurableSet_Ici.nullMeasurableSet
    (measure_ne_top _ _), nnrealExpMeasure_Ici hr, nnrealExpMeasure_Ici hr,
    ENNReal.ofReal_sub _ (Real.exp_nonneg _)]

/-- Real-valued `nnrealExpMeasure r`-measure (`r > 0`) of `[a, b)` for `a ≤ b`. -/
theorem nnrealExpMeasure_real_Ico {r : ℝ} (hr : 0 < r) {a b : ℝ≥0} (hab : a ≤ b) :
    (nnrealExpMeasure r).real (Set.Ico a b) =
      Real.exp (-(r * (a : ℝ))) - Real.exp (-(r * (b : ℝ))) := by
  rw [Measure.real, nnrealExpMeasure_Ico hr hab, ENNReal.toReal_ofReal]
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hab) hr.le)))

end NNRealExpMeasure

/-! ### 2. Pseudopath Map, Functoriality, and Giry Measurability -/

section Pseudopath

/-- The Meyer–Zheng pseudopath measure of a path `w : ℝ≥0 → E`, defined as the pushforward of
`nnrealExpMeasure 1` onto the graph `t ↦ (t, w t)` in `ℝ≥0 × E`. -/
noncomputable def pseudopathMeasure {E : Type*} [MeasurableSpace E] (w : ℝ≥0 → E) :
    Measure (ℝ≥0 × E) :=
  (nnrealExpMeasure 1).map (fun t ↦ (t, w t))

/-- Definitional unfolding of `pseudopathMeasure`. -/
theorem pseudopathMeasure_def {E : Type*} [MeasurableSpace E] (w : ℝ≥0 → E) :
    pseudopathMeasure w = (nnrealExpMeasure 1).map (fun t ↦ (t, w t)) := by rfl

/-- Every pseudopath measure is a probability measure. -/
instance instIsProbabilityMeasurePseudopathMeasure {E : Type*} [MeasurableSpace E]
    (w : ℝ≥0 → E) : IsProbabilityMeasure (pseudopathMeasure w) := by
  have : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  rw [pseudopathMeasure_def]; infer_instance

/-- Evaluation of `pseudopathMeasure w` on a measurable subset of `ℝ≥0 × E`. -/
theorem pseudopathMeasure_apply {E : Type*} [MeasurableSpace E] {w : ℝ≥0 → E}
    (hw : AEMeasurable w (nnrealExpMeasure 1)) {s : Set (ℝ≥0 × E)} (hs : MeasurableSet s) :
    pseudopathMeasure w s = nnrealExpMeasure 1 {t | (t, w t) ∈ s} :=
  Measure.map_apply_of_aemeasurable (aemeasurable_id.prodMk hw) hs

/-- Bochner integration against `pseudopathMeasure w`. -/
theorem integral_pseudopathMeasure {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {w : ℝ≥0 → E}
    (hw : AEMeasurable w (nnrealExpMeasure 1)) {g : ℝ≥0 × E → F}
    (hg : AEStronglyMeasurable g (pseudopathMeasure w)) :
    ∫ p, g p ∂pseudopathMeasure w = ∫ t, g (t, w t) ∂nnrealExpMeasure 1 :=
  integral_map (aemeasurable_id.prodMk hw) hg

/-- The first (time) marginal of `pseudopathMeasure w` is `nnrealExpMeasure 1`. -/
@[simp, grind =]
theorem pseudopathMeasure_map_fst {E : Type*} [MeasurableSpace E] {w : ℝ≥0 → E}
    (hw : AEMeasurable w (nnrealExpMeasure 1)) :
    (pseudopathMeasure w).map Prod.fst = nnrealExpMeasure 1 := by
  have hmap : AEMeasurable (fun t : ℝ≥0 ↦ (t, w t)) (nnrealExpMeasure 1) :=
    aemeasurable_id.prodMk hw
  rw [pseudopathMeasure_def,
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hmap]
  exact Measure.map_id

/-- Pushforward functoriality of `pseudopathMeasure` along a measurable map `φ : E → F`. -/
theorem pseudopathMeasure_comp {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {w : ℝ≥0 → E} (hw : AEMeasurable w (nnrealExpMeasure 1)) {φ : E → F} (hφ : Measurable φ) :
    (pseudopathMeasure w).map (Prod.map id φ) = pseudopathMeasure (φ ∘ w) := by
  have hmap : AEMeasurable (fun t : ℝ≥0 ↦ (t, w t)) (nnrealExpMeasure 1) :=
    aemeasurable_id.prodMk hw
  rw [pseudopathMeasure_def, pseudopathMeasure_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hφ).aemeasurable hmap]
  rfl

/-- The Meyer–Zheng pseudopath of an a.e. measurable path `w : ℝ≥0 → E`, bundled as an element of
`ProbabilityMeasure (ℝ≥0 × E)`. -/
noncomputable def pseudopath {E : Type*} [MeasurableSpace E] (w : ℝ≥0 → E)
    (_hw : AEMeasurable w (nnrealExpMeasure 1)) : ProbabilityMeasure (ℝ≥0 × E) :=
  ⟨pseudopathMeasure w, inferInstance⟩

/-- Definitional unfolding of `pseudopath`. -/
theorem pseudopath_def {E : Type*} [MeasurableSpace E] (w : ℝ≥0 → E)
    (hw : AEMeasurable w (nnrealExpMeasure 1)) :
    pseudopath w hw = ⟨pseudopathMeasure w, inferInstance⟩ := by rfl

/-- The underlying measure of `pseudopath w hw` is `pseudopathMeasure w`. -/
theorem pseudopath_toMeasure {E : Type*} [MeasurableSpace E] (w : ℝ≥0 → E)
    (hw : AEMeasurable w (nnrealExpMeasure 1)) :
    (pseudopath w hw : Measure (ℝ≥0 × E)) = pseudopathMeasure w := by rfl

/-- Two paths agreeing `nnrealExpMeasure 1`-almost everywhere define the same pseudopath. -/
theorem pseudopath_congr_ae {E : Type*} [MeasurableSpace E] {v w : ℝ≥0 → E}
    (hv : AEMeasurable v (nnrealExpMeasure 1)) (hw : AEMeasurable w (nnrealExpMeasure 1))
    (h : v =ᵐ[nnrealExpMeasure 1] w) : pseudopath v hv = pseudopath w hw := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [pseudopath_toMeasure, pseudopath_toMeasure, pseudopathMeasure_def, pseudopathMeasure_def]
  exact Measure.map_congr (h.mono fun t ht ↦ by simp [ht])

/-- Convenience constructor for the pseudopath of a measurable path `w : ℝ≥0 → E`. -/
noncomputable def pseudopathOfMeasurable {E : Type*} [MeasurableSpace E] (w : ℝ≥0 → E)
    (hw : Measurable w) : ProbabilityMeasure (ℝ≥0 × E) :=
  pseudopath w hw.aemeasurable

/-- `pseudopathOfMeasurable` coincides with `pseudopath` applied to `hw.aemeasurable`. -/
@[simp, grind =]
theorem pseudopathOfMeasurable_eq {E : Type*} [MeasurableSpace E] (w : ℝ≥0 → E)
    (hw : Measurable w) :
    pseudopathOfMeasurable w hw = pseudopath w hw.aemeasurable := by rfl

/-- Integration of a bounded continuous function on `ℝ≥0 × E` against `pseudopath w hw`. -/
@[simp, grind =]
theorem integral_pseudopath {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (w : ℝ≥0 → E) (hw : AEMeasurable w (nnrealExpMeasure 1))
    (g : BoundedContinuousFunction (ℝ≥0 × E) ℝ) :
    ∫ p, g p ∂(pseudopath w hw : Measure (ℝ≥0 × E)) = ∫ t, g (t, w t) ∂nnrealExpMeasure 1 :=
  integral_pseudopathMeasure hw g.continuous.aestronglyMeasurable

/-- The time marginal of `pseudopath w hw` is `nnrealExpMeasure 1`. -/
@[simp, grind =]
theorem pseudopath_map_fst {E : Type*} [MeasurableSpace E] (w : ℝ≥0 → E)
    (hw : AEMeasurable w (nnrealExpMeasure 1)) :
    (pseudopath w hw : Measure (ℝ≥0 × E)).map Prod.fst = nnrealExpMeasure 1 :=
  pseudopathMeasure_map_fst hw

/-- Pushforward functoriality of `pseudopath` along a measurable map `φ : E → F`. -/
@[simp, grind =]
theorem pseudopath_comp {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (w : ℝ≥0 → E) (hw : AEMeasurable w (nnrealExpMeasure 1)) {φ : E → F} (hφ : Measurable φ) :
    (pseudopath w hw).map (Prod.map id φ) = pseudopath (φ ∘ w) (hφ.comp_aemeasurable hw) := by
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map, pseudopath_toMeasure] using
    pseudopathMeasure_comp hw hφ

/-- Pushing a probability measure on `ℝ≥0 × E` forward along `Prod.map id φ` is continuous in the
weak topology whenever `φ : E → F` is continuous into a Borel space `F`. -/
theorem continuous_map_prodMap_id {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {φ : E → F} (hφ : Continuous φ) :
    Continuous (fun ψ : ProbabilityMeasure (ℝ≥0 × E) ↦ ψ.map (Prod.map id φ)) :=
  ProbabilityMeasure.continuous_map (continuous_id.prodMap hφ)

/-- Continuous pushforward preserves convergence in distribution of pseudopaths on
second-countable pseudometrizable Borel spaces. -/
theorem tendstoInDistribution_pseudopath_comp {ι E F Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ']
    [TopologicalSpace E] [PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PseudoMetrizableSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {l : Filter ι} {X : (i : ι) → ℝ≥0 → Ω i → E} {Z : ℝ≥0 → Ω' → E}
    (hX : ∀ i ω, AEMeasurable (X i · ω) (nnrealExpMeasure 1))
    (hZ : ∀ ω, AEMeasurable (Z · ω) (nnrealExpMeasure 1))
    {φ : E → F} (hφ : Continuous φ)
    (h : TendstoInDistribution (fun i ω ↦ pseudopath (X i · ω) (hX i ω)) l
      (fun ω ↦ pseudopath (Z · ω) (hZ ω)) μ μ') :
    TendstoInDistribution
      (fun i ω ↦ pseudopath (φ ∘ (X i · ω)) (hφ.measurable.comp_aemeasurable (hX i ω))) l
      (fun ω ↦ pseudopath (φ ∘ (Z · ω)) (hφ.measurable.comp_aemeasurable (hZ ω))) μ μ' := by
  have hcomp := h.continuous_comp (continuous_map_prodMap_id hφ)
  have hX_eq : (fun i ω ↦ (pseudopath (X i · ω) (hX i ω)).map (Prod.map id φ)) =
      fun i ω ↦ pseudopath (φ ∘ (X i · ω)) (hφ.measurable.comp_aemeasurable (hX i ω)) := by
    funext i ω; exact pseudopath_comp (X i · ω) (hX i ω) hφ.measurable
  have hZ_eq : (fun ω ↦ (pseudopath (Z · ω) (hZ ω)).map (Prod.map id φ)) =
      fun ω ↦ pseudopath (φ ∘ (Z · ω)) (hφ.measurable.comp_aemeasurable (hZ ω)) := by
    funext ω; exact pseudopath_comp (Z · ω) (hZ ω) hφ.measurable
  simpa only [Function.comp_def, hX_eq, hZ_eq] using hcomp

/-- For any jointly measurable process `X : ℝ≥0 → Ω → E`, the pseudopath-measure map
`ω ↦ pseudopathMeasure (X · ω)` is measurable for the Giry σ-algebra on `Measure (ℝ≥0 × E)`. -/
theorem measurable_pseudopathMeasure_of_uncurry {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℝ≥0 → Ω → E} (hX : Measurable (Function.uncurry X)) :
    Measurable (fun ω ↦ pseudopathMeasure (X · ω)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hpath (ω : Ω) : Measurable (X · ω) := hX.comp (measurable_id.prodMk measurable_const)
  have heq : (fun ω ↦ pseudopathMeasure (X · ω) s) =
      fun ω ↦ ∫⁻ t, s.indicator 1 (t, X t ω) ∂nnrealExpMeasure 1 := by
    funext ω
    rw [pseudopathMeasure_apply (hpath ω).aemeasurable hs]
    have hm : Measurable (fun t : ℝ≥0 ↦ (t, X t ω)) := measurable_id.prodMk (hpath ω)
    exact (lintegral_indicator_one (hm hs)).symm
  rw [heq]
  have hind : Measurable (fun p : Ω × ℝ≥0 ↦ s.indicator (1 : ℝ≥0 × E → ℝ≥0∞) (p.2, X p.2 p.1)) :=
    (measurable_const.indicator hs).comp
      (measurable_snd.prodMk (hX.comp (measurable_snd.prodMk measurable_fst)))
  exact hind.lintegral_prod_right'

/-- For any jointly measurable process `X : ℝ≥0 → Ω → E`, the pseudopath map
`ω ↦ pseudopath (X · ω) _` is measurable for the Giry σ-algebra on `ProbabilityMeasure (ℝ≥0 × E)`
(which agrees with the weak Borel σ-algebra whenever `E` is a second-countable pseudometrizable
Borel space). -/
theorem measurable_pseudopath_of_uncurry {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℝ≥0 → Ω → E} (hX : Measurable (Function.uncurry X)) :
    Measurable (fun ω ↦ pseudopath (X · ω)
      (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable) :=
  (measurable_pseudopathMeasure_of_uncurry hX).subtype_mk

end Pseudopath

/-! ### 3. Lévy–Prokhorov Bounds, Slutsky Transfer, and Fubini–DCT Bridge -/

section LevyProkhorovAndSlutsky

/-- **Lévy–Prokhorov distance bound for pseudopaths**: for any two `nnrealExpMeasure 1`-a.e.
measurable paths `v, w : ℝ≥0 → E` into a pseudometric space with measurable opens and any `δ > 0`,
`d_LP(ψ(v), ψ(w)) ≤ max(δ, λ({t | δ ≤ dist (v t) (w t)}))`. -/
theorem levyProkhorovEDist_pseudopathMeasure_le {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {v w : ℝ≥0 → E}
    (hv : AEMeasurable v (nnrealExpMeasure 1)) (hw : AEMeasurable w (nnrealExpMeasure 1))
    {δ : ℝ} (hδ : 0 < δ) :
    levyProkhorovEDist (pseudopathMeasure v) (pseudopathMeasure w) ≤
      max (ENNReal.ofReal δ) (nnrealExpMeasure 1 {t | δ ≤ dist (v t) (w t)}) := by
  refine levyProkhorovEDist_le_of_forall_le _ _ _ fun ε B hε hε_top hB ↦ ?_
  have hδ_lt : δ < ε.toReal := by
    have h1 : ENNReal.ofReal δ < ENNReal.ofReal ε.toReal := by
      rw [ENNReal.ofReal_toReal hε_top.ne]
      exact (le_max_left _ _).trans_lt hε
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
      ((ENNReal.ofReal_pos.mpr hδ).trans_le (le_max_left _ _) |>.trans hε).ne' hε_top.ne)).mp h1
  have hmeas_le : nnrealExpMeasure 1 {t | δ ≤ dist (v t) (w t)} ≤ ε :=
    (le_max_right _ _).trans hε.le
  rw [pseudopathMeasure_apply hv hB,
    pseudopathMeasure_apply hw Metric.isOpen_thickening.measurableSet]
  have hsub : {t | (t, v t) ∈ B} ⊆
      {t | (t, w t) ∈ Metric.thickening ε.toReal B} ∪ {t | δ ≤ dist (v t) (w t)} := by
    intro t ht
    by_cases hdist : dist (v t) (w t) < δ
    · left
      rw [mem_ofPred_eq, Metric.mem_thickening_iff]
      refine ⟨(t, v t), ht, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact hdist.trans hδ_lt
    · right; exact not_lt.mp hdist
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl hmeas_le))

/-- Square-root truncated-distance bound for the Lévy–Prokhorov edistance between pseudopaths. -/
theorem levyProkhorovEDist_pseudopathMeasure_le_sqrt_integral {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {v w : ℝ≥0 → E} (hv : AEMeasurable v (nnrealExpMeasure 1))
    (hw : AEMeasurable w (nnrealExpMeasure 1)) :
    levyProkhorovEDist (pseudopathMeasure v) (pseudopathMeasure w) ≤
      ENNReal.ofReal (Real.sqrt (∫ t, min (dist (v t) (w t)) 1 ∂nnrealExpMeasure 1)) := by
  have : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let f : ℝ≥0 → ℝ := fun t ↦ min (dist (v t) (w t)) 1
  have hf_meas : AEStronglyMeasurable f (nnrealExpMeasure 1) :=
    ((continuous_dist.measurable.comp_aemeasurable (hv.prodMk hw)).min aemeasurable_const)
      |>.aestronglyMeasurable
  have hf_nonneg : ∀ t, 0 ≤ f t := fun t ↦ le_min dist_nonneg zero_le_one
  have hf_le_one : ∀ t, f t ≤ 1 := fun t ↦ min_le_right _ _
  have hf_int : Integrable f (nnrealExpMeasure 1) :=
    Integrable.of_bound hf_meas 1 (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg t)]; exact hf_le_one t)
  set I : ℝ := ∫ t, f t ∂nnrealExpMeasure 1
  have hI_nonneg : 0 ≤ I := integral_nonneg hf_nonneg
  have hI_le_one : I ≤ 1 :=
    (integral_mono hf_int (integrable_const 1) hf_le_one).trans_eq (by simp)
  have hmarkov (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
      nnrealExpMeasure 1 {t | δ ≤ dist (v t) (w t)} ≤ ENNReal.ofReal (I / δ) := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf_nonneg) hf_int δ
    have hreal : (nnrealExpMeasure 1).real {t | δ ≤ f t} ≤ I / δ := by
      rw [le_div_iff₀ hδ0, mul_comm]; exact hmk
    calc nnrealExpMeasure 1 {t | δ ≤ dist (v t) (w t)}
        ≤ nnrealExpMeasure 1 {t | δ ≤ f t} := measure_mono fun t ht ↦ le_min ht hδ1
      _ = ENNReal.ofReal ((nnrealExpMeasure 1).real {t | δ ≤ f t}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (I / δ) := ENNReal.ofReal_le_ofReal hreal
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hI_pos
  · rw [← hI0, Real.sqrt_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    let δ : ℝ := min (ε : ℝ) 1
    have hδ0 : 0 < δ := lt_min (NNReal.coe_pos.mpr hε) zero_lt_one
    have hbound := levyProkhorovEDist_pseudopathMeasure_le hv hw hδ0
    have hmk0 : nnrealExpMeasure 1 {t | δ ≤ dist (v t) (w t)} = 0 := by
      have h := hmarkov δ hδ0 (min_le_right _ _)
      rw [← hI0, zero_div, ENNReal.ofReal_zero] at h
      exact le_antisymm h bot_le
    rw [hmk0, max_eq_left zero_le] at hbound
    exact hbound.trans (by
      simpa only [ENNReal.ofReal_coe_nnreal] using
        ENNReal.ofReal_le_ofReal (min_le_left (ε : ℝ) 1))
  · let δ : ℝ := Real.sqrt I
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr hI_pos
    have hI_div : I / δ = δ := by
      dsimp only [δ]; rw [div_eq_iff hδ0.ne', Real.mul_self_sqrt hI_nonneg]
    calc levyProkhorovEDist (pseudopathMeasure v) (pseudopathMeasure w)
        ≤ max (ENNReal.ofReal δ) (nnrealExpMeasure 1 {t | δ ≤ dist (v t) (w t)}) :=
          levyProkhorovEDist_pseudopathMeasure_le hv hw hδ0
      _ ≤ max (ENNReal.ofReal δ) (ENNReal.ofReal (I / δ)) :=
          max_le_max le_rfl (hmarkov δ hδ0 (Real.sqrt_le_one.mpr hI_le_one))
      _ = ENNReal.ofReal δ := by rw [hI_div, max_self]

/-- Square-root truncated-distance bound for the real-valued Lévy–Prokhorov distance between
pseudopaths. -/
theorem levyProkhorovDist_pseudopathMeasure_le_sqrt_integral {E : Type*} [PseudoMetricSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {v w : ℝ≥0 → E} (hv : AEMeasurable v (nnrealExpMeasure 1))
    (hw : AEMeasurable w (nnrealExpMeasure 1)) :
    levyProkhorovDist (pseudopathMeasure v) (pseudopathMeasure w) ≤
      Real.sqrt (∫ t, min (dist (v t) (w t)) 1 ∂nnrealExpMeasure 1) :=
  ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _)
    (levyProkhorovEDist_pseudopathMeasure_le_sqrt_integral hv hw)

/-- **Meyer–Zheng Slutsky transfer**: on a second-countable pseudometric Borel space `E`, if the
expected exponential-time truncated distance between `X n` and `Y n` tends to `0` and the
pseudopaths of `Y n` converge in distribution to the pseudopath of `Z`, then the pseudopaths of
`X n` converge in distribution to the pseudopath of `Z`. -/
theorem tendstoInDistribution_pseudopath_of_integral_dist_tendsto_zero
    {E Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {X Y : (n : ℕ) → ℝ≥0 → Ω n → E} {Z : ℝ≥0 → Ω' → E}
    (hX : ∀ n, Measurable (Function.uncurry (X n)))
    (hY : ∀ n, Measurable (Function.uncurry (Y n)))
    (hZ : Measurable (Function.uncurry Z))
    (hdist : Tendsto (fun n ↦ ∫ ω, (∫ t, min (dist (X n t ω) (Y n t ω)) 1 ∂nnrealExpMeasure 1)
      ∂(μ n)) atTop (𝓝 0))
    (hYZ : TendstoInDistribution
      (fun n ω ↦ pseudopath (Y n · ω)
        ((hY n).comp (measurable_id.prodMk measurable_const)).aemeasurable)
      atTop
      (fun ω ↦ pseudopath (Z · ω)
        (hZ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
      μ μ') :
    TendstoInDistribution
      (fun n ω ↦ pseudopath (X n · ω)
        ((hX n).comp (measurable_id.prodMk measurable_const)).aemeasurable)
      atTop
      (fun ω ↦ pseudopath (Z · ω)
        (hZ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
      μ μ' := by
  have : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let e : ProbabilityMeasure (ℝ≥0 × E) ≃ₜ LevyProkhorov (ProbabilityMeasure (ℝ≥0 × E)) :=
    LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ≥0 × E)
  let mLP : MeasurableSpace (LevyProkhorov (ProbabilityMeasure (ℝ≥0 × E))) := borel _
  have hBorel : BorelSpace (LevyProkhorov (ProbabilityMeasure (ℝ≥0 × E))) := ⟨rfl⟩
  have hSecond : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure (ℝ≥0 × E))) :=
    e.symm.isInducing.secondCountableTopology
  let ΨX (n : ℕ) (ω : Ω n) :=
    pseudopath (X n · ω) ((hX n).comp (measurable_id.prodMk measurable_const)).aemeasurable
  let ΨY (n : ℕ) (ω : Ω n) :=
    pseudopath (Y n · ω) ((hY n).comp (measurable_id.prodMk measurable_const)).aemeasurable
  let ΨZ (ω : Ω') :=
    pseudopath (Z · ω) (hZ.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have heYZ : TendstoInDistribution (fun n ω ↦ e (ΨY n ω)) atTop (fun ω ↦ e (ΨZ ω)) μ μ' :=
    hYZ.continuous_comp e.continuous
  have heX_aem (n : ℕ) : AEMeasurable (fun ω ↦ e (ΨX n ω)) (μ n) :=
    (e.continuous.measurable.comp (measurable_pseudopath_of_uncurry (hX n))).aemeasurable
  have heXZ : TendstoInDistribution (fun n ω ↦ e (ΨX n ω)) atTop (fun ω ↦ e (ΨZ ω)) μ μ' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge heYZ heX_aem fun ε hε ↦ ?_
    let g (n : ℕ) (ω : Ω n) : ℝ := ∫ t, min (dist (X n t ω) (Y n t ω)) 1 ∂nnrealExpMeasure 1
    have hg_nonneg (n : ℕ) (ω : Ω n) : 0 ≤ g n ω :=
      integral_nonneg fun t ↦ le_min dist_nonneg zero_le_one
    have hg_le_one (n : ℕ) (ω : Ω n) : g n ω ≤ 1 := by
      have hm : Measurable (fun t : ℝ≥0 ↦ min (dist (X n t ω) (Y n t ω)) 1) :=
        (continuous_dist.measurable.comp
          (((hX n).comp (measurable_id.prodMk measurable_const)).prodMk
            ((hY n).comp (measurable_id.prodMk measurable_const)))).min measurable_const
      refine (integral_mono (Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
          exact min_le_right _ _))
        (integrable_const 1) fun t ↦ min_le_right _ _).trans_eq (by simp)
    have hg_int (n : ℕ) : Integrable (g n) (μ n) := by
      have hjoint : Measurable (fun p : Ω n × ℝ≥0 ↦
          min (dist (X n p.2 p.1) (Y n p.2 p.1)) 1) :=
        (continuous_dist.measurable.comp
          (((hX n).comp (measurable_snd.prodMk measurable_fst)).prodMk
            ((hY n).comp (measurable_snd.prodMk measurable_fst)))).min measurable_const
      exact Integrable.of_bound hjoint.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg n ω)]; exact hg_le_one n ω)
    have hbound (n : ℕ) :
        (μ n).real {ω | ε ≤ dist (e (ΨX n ω)) (e (ΨY n ω))} ≤ (ε ^ 2)⁻¹ * ∫ ω, g n ω ∂(μ n) := by
      have hsub : {ω | ε ≤ dist (e (ΨX n ω)) (e (ΨY n ω))} ⊆ {ω | ε ^ 2 ≤ g n ω} := by
        intro ω hω
        have hlp : dist (e (ΨX n ω)) (e (ΨY n ω)) ≤ Real.sqrt (g n ω) :=
          levyProkhorovDist_pseudopathMeasure_le_sqrt_integral
            ((hX n).comp (measurable_id.prodMk measurable_const)).aemeasurable
            ((hY n).comp (measurable_id.prodMk measurable_const)).aemeasurable
        have hsq : ε ≤ Real.sqrt (g n ω) := hω.trans hlp
        calc ε ^ 2 ≤ (Real.sqrt (g n ω)) ^ 2 := by nlinarith
          _ = g n ω := Real.sq_sqrt (hg_nonneg n ω)
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hg_nonneg n)) (hg_int n) (ε ^ 2)
      calc (μ n).real {ω | ε ≤ dist (e (ΨX n ω)) (e (ΨY n ω))}
          ≤ (μ n).real {ω | ε ^ 2 ≤ g n ω} := measureReal_mono hsub
        _ ≤ (ε ^ 2)⁻¹ * ∫ ω, g n ω ∂(μ n) := by
          rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hε), mul_comm]; exact hmk
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) hbound ?_
    simpa only [mul_zero] using hdist.const_mul (ε ^ 2)⁻¹
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
    heXZ.continuous_comp e.symm.continuous

/-- **Fubini + Dominated Convergence bridge (a.e. form)**: if `0 ≤ d n t ω ≤ C` uniformly and
`∫ ω, d n t ω ∂(μ n) → 0` for `nnrealExpMeasure r`-almost every `t`, then the double integral
`∫ ω, (∫ t, d n t ω ∂nnrealExpMeasure r) ∂(μ n)` tends to `0`. -/
theorem tendsto_integral_nnrealExpMeasure_of_ae_tendsto {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℝ} {d : (n : ℕ) → ℝ≥0 → Ω n → ℝ}
    (hd_meas : ∀ n, Measurable (Function.uncurry (d n))) {C : ℝ}
    (hd_bound : ∀ n t ω, 0 ≤ d n t ω ∧ d n t ω ≤ C)
    (hae : ∀ᵐ t ∂nnrealExpMeasure r, Tendsto (fun n ↦ ∫ ω, d n t ω ∂(μ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, (∫ t, d n t ω ∂nnrealExpMeasure r) ∂(μ n)) atTop (𝓝 0) := by
  have hswap (n : ℕ) :
      (∫ ω, (∫ t, d n t ω ∂nnrealExpMeasure r) ∂(μ n)) =
        ∫ t, (∫ ω, d n t ω ∂(μ n)) ∂nnrealExpMeasure r := by
    have hprod_meas : Measurable (fun p : Ω n × ℝ≥0 ↦ d n p.2 p.1) :=
      (hd_meas n).comp (measurable_snd.prodMk measurable_fst)
    exact integral_integral_swap (Integrable.of_bound hprod_meas.aestronglyMeasurable |C|
      (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (hd_bound n p.2 p.1).1]
        exact (hd_bound n p.2 p.1).2.trans (le_abs_self C)))
  simp_rw [hswap]
  have h0 : (0 : ℝ) = ∫ _ : ℝ≥0, (0 : ℝ) ∂nnrealExpMeasure r := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ |C|)
    (fun n ↦ (hd_meas n).stronglyMeasurable.integral_prod_right.aestronglyMeasurable)
    (integrable_const |C|) (fun n ↦ ae_of_all _ fun t ↦ ?_) hae
  have hint : Integrable (fun ω ↦ d n t ω) (μ n) :=
    Integrable.of_bound
      ((hd_meas n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable |C|
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hd_bound n t ω).1]
        exact (hd_bound n t ω).2.trans (le_abs_self C))
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦ (hd_bound n t ω).1)]
  exact (integral_mono hint (integrable_const |C|)
    fun ω ↦ (hd_bound n t ω).2.trans (le_abs_self C)).trans_eq (by simp)

/-- **Fubini + Dominated Convergence bridge on compact positive intervals**: if `0 ≤ d n t ω ≤ C`
uniformly and `∫ ω, d n t ω ∂(μ n)` converges uniformly to `0` on every `[a, b]` with `0 < a ≤ b`,
then `∫ ω, (∫ t, d n t ω ∂nnrealExpMeasure r) ∂(μ n) → 0`. -/
theorem tendsto_integral_nnrealExpMeasure_of_tendstoUniformlyOn_Icc {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {μ : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {r : ℝ} {d : (n : ℕ) → ℝ≥0 → Ω n → ℝ}
    (hd_meas : ∀ n, Measurable (Function.uncurry (d n))) {C : ℝ}
    (hd_bound : ∀ n t ω, 0 ≤ d n t ω ∧ d n t ω ≤ C)
    (hIcc : ∀ a b : ℝ≥0, 0 < a → a ≤ b → ∀ ε > 0, ∀ᶠ n in atTop,
      ∀ t ∈ Set.Icc a b, ∫ ω, d n t ω ∂(μ n) < ε) :
    Tendsto (fun n ↦ ∫ ω, (∫ t, d n t ω ∂nnrealExpMeasure r) ∂(μ n)) atTop (𝓝 0) := by
  refine tendsto_integral_nnrealExpMeasure_of_ae_tendsto hd_meas hd_bound ?_
  filter_upwards [ae_pos_nnrealExpMeasure r] with t ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hIcc t t ht le_rfl ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω ↦ (hd_bound n t ω).1)]
  exact hn t (Set.left_mem_Icc.mpr le_rfl)

end LevyProkhorovAndSlutsky

/-! ### 4. Compactness and Fidi-to-Meyer–Zheng Convergence on Compact Metric Spaces -/

section CompactAndFidi

/-- The set of probability measures on `ℝ≥0 × K` whose time marginal equals
`nnrealExpMeasure 1`. -/
def timeMarginalSet (K : Type*) [MeasurableSpace K] : Set (ProbabilityMeasure (ℝ≥0 × K)) :=
  {ψ | (ψ : Measure (ℝ≥0 × K)).map Prod.fst = nnrealExpMeasure 1}

/-- Definitional unfolding of `timeMarginalSet`. -/
theorem timeMarginalSet_def (K : Type*) [MeasurableSpace K] :
    timeMarginalSet K =
      {ψ : ProbabilityMeasure (ℝ≥0 × K) |
        (ψ : Measure (ℝ≥0 × K)).map Prod.fst = nnrealExpMeasure 1} := by
  rfl

/-- Membership characterization for `timeMarginalSet`. -/
@[simp, grind =]
theorem mem_timeMarginalSet_iff {K : Type*} [MeasurableSpace K]
    {ψ : ProbabilityMeasure (ℝ≥0 × K)} :
    ψ ∈ timeMarginalSet K ↔ (ψ : Measure (ℝ≥0 × K)).map Prod.fst = nnrealExpMeasure 1 := by rfl

/-- Every pseudopath belongs to `timeMarginalSet`. -/
theorem pseudopath_mem_timeMarginalSet {K : Type*} [MeasurableSpace K]
    (w : ℝ≥0 → K) (hw : AEMeasurable w (nnrealExpMeasure 1)) :
    pseudopath w hw ∈ timeMarginalSet K :=
  pseudopath_map_fst w hw

/-- `timeMarginalSet K` is closed in the weak topology on `ProbabilityMeasure (ℝ≥0 × K)`. -/
theorem isClosed_timeMarginalSet (K : Type*) [TopologicalSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] : IsClosed (timeMarginalSet K) := by
  have : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let P_exp : ProbabilityMeasure ℝ≥0 := ⟨nnrealExpMeasure 1, inferInstance⟩
  have heq : timeMarginalSet K =
      (fun ψ : ProbabilityMeasure (ℝ≥0 × K) ↦ ψ.map Prod.fst) ⁻¹' {P_exp} := by
    ext ψ
    simp only [mem_timeMarginalSet_iff, mem_preimage, mem_singleton_iff,
      ← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map]
    rfl
  rw [heq]
  exact isClosed_singleton.preimage (ProbabilityMeasure.continuous_map continuous_fst)

/-- The underlying family of measures in `timeMarginalSet K` is tight whenever `K` is compact. -/
theorem isTightMeasureSet_timeMarginalSet (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] :
    IsTightMeasureSet {((ψ : ProbabilityMeasure (ℝ≥0 × K)) : Measure (ℝ≥0 × K)) |
      ψ ∈ timeMarginalSet K} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b.toNNReal, fun x hx ↦
      (Real.le_coe_toNNReal b).trans (NNReal.coe_le_coe.mpr hx)⟩
  have hlim : Tendsto (fun M : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(M : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ≥0 ↦ Real.exp (-(M : ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hcoe)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨Set.Icc (0 : ℝ≥0) M ×ˢ (Set.univ : Set K), isCompact_Icc.prod isCompact_univ, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have hcompl : (Set.Icc (0 : ℝ≥0) M ×ˢ (Set.univ : Set K))ᶜ = Prod.fst ⁻¹' Set.Ioi M := by
    ext ⟨t, x⟩; simp
  rw [hcompl, ← Measure.map_apply measurable_fst measurableSet_Ioi,
    mem_timeMarginalSet_iff.mp hψ, nnrealExpMeasure_Ioi one_pos, one_mul]
  exact hM.le

/-- **Prokhorov compactness of `timeMarginalSet K`**: for any compact metric Borel space `K`, the
set of probability measures on `ℝ≥0 × K` with time marginal `nnrealExpMeasure 1` is compact in the
weak topology. -/
theorem isCompact_timeMarginalSet (K : Type*) [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] : IsCompact (timeMarginalSet K) := by
  have hcl : IsCompact (closure (timeMarginalSet K)) :=
    isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_timeMarginalSet K)
  rwa [(isClosed_timeMarginalSet K).closure_eq] at hcl

private noncomputable def timeMarginalEval {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    [OpensMeasurableSpace K] (g : BoundedContinuousFunction (ℝ≥0 × K) ℝ) :
    C(timeMarginalSet K, ℝ) :=
  ⟨fun ψ ↦ ∫ p, g p ∂(ψ.val : Measure (ℝ≥0 × K)),
    (ProbabilityMeasure.continuous_integral g).comp
      continuous_subtypeVal⟩

private lemma integral_finset_prod_timeMarginalEval {K Ω : Type*} [TopologicalSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → K} (hX : Measurable (Function.uncurry X))
    (m : ℕ) (g : Fin m → BoundedContinuousFunction (ℝ≥0 × K) ℝ) :
    (∫ ω, (∏ j : Fin m, timeMarginalEval (g j))
        ⟨pseudopath (X · ω) (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable,
          pseudopath_mem_timeMarginalSet _ _⟩ ∂μ) =
      ∫ t : Fin m → ℝ≥0, (∫ ω, ∏ j : Fin m, g j (t j, X (t j) ω) ∂μ)
        ∂(Measure.pi fun _ : Fin m ↦ nnrealExpMeasure 1) := by
  let π : Measure (Fin m → ℝ≥0) := Measure.pi (fun _ : Fin m ↦ nnrealExpMeasure 1)
  have hinner (ω : Ω) :
      (∏ j : Fin m, timeMarginalEval (g j))
        ⟨pseudopath (X · ω) (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable,
          pseudopath_mem_timeMarginalSet _ _⟩ =
        ∫ t : Fin m → ℝ≥0, (∏ j : Fin m, g j (t j, X (t j) ω)) ∂π := by
    rw [FunLike.coe_prod, Finset.prod_apply]
    have heval (j : Fin m) :
        timeMarginalEval (g j)
          ⟨pseudopath (X · ω) (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable,
            pseudopath_mem_timeMarginalSet _ _⟩ =
          ∫ t, g j (t, X t ω) ∂nnrealExpMeasure 1 :=
      integral_pseudopath (X · ω)
        (hX.comp (measurable_id.prodMk measurable_const)).aemeasurable (g j)
    simp_rw [heval]
    exact (integral_fintype_prod_eq_prod (μ := fun _ : Fin m ↦ nnrealExpMeasure 1)
      (fun j t ↦ g j (t, X t ω))).symm
  simp_rw [hinner]
  have hjoint : Measurable (fun p : Ω × (Fin m → ℝ≥0) ↦
      ∏ j : Fin m, g j (p.2 j, X (p.2 j) p.1)) :=
    Finset.measurable_prod _ fun j _ ↦ by
      have hpi_j : Measurable (fun f : Fin m → ℝ≥0 ↦ f j) := measurable_pi_apply j
      have hX_j : Measurable (fun p : Ω × (Fin m → ℝ≥0) ↦ X (p.2 j) p.1) :=
        hX.comp ((hpi_j.comp measurable_snd).prodMk measurable_fst)
      exact (g j).continuous.measurable.comp ((hpi_j.comp measurable_snd).prodMk hX_j)
  exact integral_integral_swap (Integrable.of_bound hjoint.aestronglyMeasurable
    (∏ j : Fin m, ‖g j‖) (ae_of_all _ fun p ↦ by
      dsimp only [Function.uncurry]
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ (g j).norm_coe_le_norm _))

private lemma mem_closure_span_prod_timeMarginalEval {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (h : C(timeMarginalSet K, ℝ)) :
    h ∈ closure (Submodule.span ℝ {f : C(timeMarginalSet K, ℝ) |
      ∃ (m : ℕ) (g : Fin m → BoundedContinuousFunction (ℝ≥0 × K) ℝ),
        f = ∏ j, timeMarginalEval (g j)} : Set C(timeMarginalSet K, ℝ)) := by
  have hCompact : CompactSpace (timeMarginalSet K) :=
    isCompact_iff_compactSpace.mp (isCompact_timeMarginalSet K)
  let P : Set C(timeMarginalSet K, ℝ) :=
    {f | ∃ (m : ℕ) (g : Fin m → BoundedContinuousFunction (ℝ≥0 × K) ℝ),
      f = ∏ j, timeMarginalEval (g j)}
  have hP_one : (1 : C(timeMarginalSet K, ℝ)) ∈ P := ⟨0, Fin.elim0, by simp⟩
  have hP_mul : ∀ {f₁ f₂}, f₁ ∈ P → f₂ ∈ P → f₁ * f₂ ∈ P := by
    rintro f₁ f₂ ⟨m₁, g₁, rfl⟩ ⟨m₂, g₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.append g₁ g₂, ?_⟩
    rw [Fin.prod_univ_add]
    congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ by simp [Fin.append_left, Fin.append_right]
  let A_mod : Submodule ℝ C(timeMarginalSet K, ℝ) := Submodule.span ℝ P
  have hA_mul : ∀ {x y}, x ∈ A_mod → y ∈ A_mod → x * y ∈ A_mod := by
    intro x y hx hy
    refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ A_mod) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact A_mod.add_mem h1 h2)
      (fun c _ _ h1 ↦ by rw [smul_mul_assoc]; exact A_mod.smul_mem c h1) hx
    intro u hu
    refine Submodule.span_induction (p := fun v _ ↦ u * v ∈ A_mod)
      (fun v hv ↦ Submodule.subset_span (hP_mul hu hv)) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact A_mod.add_mem h1 h2)
      (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact A_mod.smul_mem c h1) hy
  let A : Subalgebra ℝ C(timeMarginalSet K, ℝ) :=
    { carrier := A_mod
      mul_mem' := hA_mul
      one_mem' := Submodule.subset_span hP_one
      add_mem' := A_mod.add_mem
      zero_mem' := A_mod.zero_mem
      algebraMap_mem' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact A_mod.smul_mem r (Submodule.subset_span hP_one) }
  have hA_sep : A.SeparatesPoints := by
    intro ψ₁ ψ₂ hne
    have hneq : (ψ₁.val : Measure (ℝ≥0 × K)) ≠ (ψ₂.val : Measure (ℝ≥0 × K)) := fun heq ↦
      hne (Subtype.ext (ProbabilityMeasure.toMeasure_injective heq))
    have hex : ∃ g : BoundedContinuousFunction (ℝ≥0 × K) ℝ,
        ∫ p, g p ∂(ψ₁.val : Measure (ℝ≥0 × K)) ≠ ∫ p, g p ∂(ψ₂.val : Measure (ℝ≥0 × K)) := by
      by_contra hall
      push Not at hall
      exact hneq (ext_of_forall_integral_eq_of_IsFiniteMeasure hall)
    obtain ⟨g, hg⟩ := hex
    exact ⟨timeMarginalEval g, ⟨timeMarginalEval g,
      Submodule.subset_span ⟨1, fun _ ↦ g, by simp⟩, rfl⟩, hg⟩
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hm : h ∈ A.topologicalClosure := by rw [htop]; trivial
  exact hm

/-- **Finite-dimensional convergence implies Meyer–Zheng convergence on compact metric spaces**:
if jointly measurable processes `X n` and `Z` valued in a compact metric Borel space `K` satisfy
`∫ ω, ∏ j, f j (X n (t j) ω) ∂(μ n) → ∫ ω, ∏ j, f j (Z (t j) ω) ∂μ'` for all finite tuples of
times `t : Fin m → ℝ≥0` and continuous functions `f : Fin m → C(K, ℝ)`, then the pseudopaths of
`X n` converge in distribution to the pseudopath of `Z`. -/
theorem tendstoInDistribution_pseudopath_of_fidi
    {K Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {X : (n : ℕ) → ℝ≥0 → Ω n → K} {Z : ℝ≥0 → Ω' → K}
    (hX : ∀ n, Measurable (Function.uncurry (X n)))
    (hZ : Measurable (Function.uncurry Z))
    (hfidi : ∀ (m : ℕ) (t : Fin m → ℝ≥0) (f : Fin m → C(K, ℝ)),
      Tendsto (fun n ↦ ∫ ω, ∏ j, f j (X n (t j) ω) ∂(μ n)) atTop
        (𝓝 (∫ ω, ∏ j, f j (Z (t j) ω) ∂μ'))) :
    TendstoInDistribution
      (fun n ω ↦ pseudopath (X n · ω)
        ((hX n).comp (measurable_id.prodMk measurable_const)).aemeasurable)
      atTop
      (fun ω ↦ pseudopath (Z · ω)
        (hZ.comp (measurable_id.prodMk measurable_const)).aemeasurable)
      μ μ' := by
  let S := timeMarginalSet K
  have hCompact : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_timeMarginalSet K)
  let ΨX (n : ℕ) (ω : Ω n) : S :=
    ⟨pseudopath (X n · ω) ((hX n).comp (measurable_id.prodMk measurable_const)).aemeasurable,
      pseudopath_mem_timeMarginalSet _ _⟩
  let ΨZ (ω : Ω') : S :=
    ⟨pseudopath (Z · ω) (hZ.comp (measurable_id.prodMk measurable_const)).aemeasurable,
      pseudopath_mem_timeMarginalSet _ _⟩
  have hint_X (n : ℕ) (h : C(S, ℝ)) : Integrable (fun ω ↦ h (ΨX n ω)) (μ n) := by
    let hb := ContinuousMap.equivBoundedOfCompact S ℝ h
    exact Integrable.of_bound
      ((h.continuous.measurable.comp
        (measurable_pseudopath_of_uncurry (hX n)).subtype_mk).aestronglyMeasurable)
      ‖hb‖ (ae_of_all _ fun ω ↦ hb.norm_coe_le_norm (ΨX n ω))
  have hint_Z (h : C(S, ℝ)) : Integrable (fun ω ↦ h (ΨZ ω)) μ' := by
    let hb := ContinuousMap.equivBoundedOfCompact S ℝ h
    exact Integrable.of_bound
      ((h.continuous.measurable.comp
        (measurable_pseudopath_of_uncurry hZ).subtype_mk).aestronglyMeasurable)
      ‖hb‖ (ae_of_all _ fun ω ↦ hb.norm_coe_le_norm (ΨZ ω))
  let G : Set C(S, ℝ) :=
    {h | Tendsto (fun n ↦ ∫ ω, h (ΨX n ω) ∂(μ n)) atTop (𝓝 (∫ ω, h (ΨZ ω) ∂μ'))}
  have hG_closed : IsClosed G := by
    rw [← closure_subset_iff_isClosed]
    intro h hh
    rw [mem_ofPred_eq, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨h₀, hh₀_mem, hh₀_dist⟩ := Metric.mem_closure_iff.mp hh (ε / 3) (by positivity)
    have hpt (ψ : S) : |h ψ - h₀ ψ| < ε / 3 :=
      (Real.dist_eq (h ψ) (h₀ ψ) ▸ ContinuousMap.dist_apply_le_dist ψ).trans_lt hh₀_dist
    have hX_diff (n : ℕ) : |∫ ω, h (ΨX n ω) ∂(μ n) - ∫ ω, h₀ (ΨX n ω) ∂(μ n)| ≤ ε / 3 := by
      rw [← integral_sub (hint_X n h) (hint_X n h₀), ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans <|
        (integral_mono ((hint_X n h).sub (hint_X n h₀)).norm (integrable_const _)
          fun ω ↦ by rw [Real.norm_eq_abs]; exact (hpt (ΨX n ω)).le).trans_eq (by simp)
    have hZ_diff : |∫ ω, h (ΨZ ω) ∂μ' - ∫ ω, h₀ (ΨZ ω) ∂μ'| ≤ ε / 3 := by
      rw [← integral_sub (hint_Z h) (hint_Z h₀), ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans <|
        (integral_mono ((hint_Z h).sub (hint_Z h₀)).norm (integrable_const _)
          fun ω ↦ by rw [Real.norm_eq_abs]; exact (hpt (ΨZ ω)).le).trans_eq (by simp)
    filter_upwards [Metric.tendsto_nhds.mp hh₀_mem (ε / 3) (by positivity)] with n hn
    rw [Real.dist_eq] at hn ⊢
    linarith [abs_sub_le (∫ ω, h (ΨX n ω) ∂(μ n)) (∫ ω, h₀ (ΨX n ω) ∂(μ n)) (∫ ω, h (ΨZ ω) ∂μ'),
      abs_sub_le (∫ ω, h₀ (ΨX n ω) ∂(μ n)) (∫ ω, h₀ (ΨZ ω) ∂μ') (∫ ω, h (ΨZ ω) ∂μ'),
      abs_sub_comm (∫ ω, h (ΨZ ω) ∂μ') (∫ ω, h₀ (ΨZ ω) ∂μ'), hX_diff n, hZ_diff]
  have hprod_mem (m : ℕ) (g : Fin m → BoundedContinuousFunction (ℝ≥0 × K) ℝ) :
      (∏ j : Fin m, timeMarginalEval (g j)) ∈ G := by
    change Tendsto (fun n ↦ ∫ ω, (∏ j : Fin m, timeMarginalEval (g j)) (ΨX n ω) ∂(μ n)) atTop
      (𝓝 (∫ ω, (∏ j : Fin m, timeMarginalEval (g j)) (ΨZ ω) ∂μ'))
    dsimp only [ΨX, ΨZ]
    simp_rw [integral_finset_prod_timeMarginalEval (hX _) m g]
    rw [integral_finset_prod_timeMarginalEval hZ m g]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ∏ j : Fin m, ‖g j‖) ?_
      (integrable_const _) ?_ (ae_of_all _ fun t ↦ hfidi m t fun j ↦
        ⟨fun x ↦ g j (t j, x), (g j).continuous.comp (continuous_const.prodMk continuous_id)⟩)
    · intro n
      have hjoint : Measurable (fun p : (Fin m → ℝ≥0) × Ω n ↦
          ∏ j : Fin m, g j (p.1 j, X n (p.1 j) p.2)) :=
        Finset.measurable_prod _ fun j _ ↦ by
          have hpi_j : Measurable (fun f : Fin m → ℝ≥0 ↦ f j) := measurable_pi_apply j
          have hX_j : Measurable (fun p : (Fin m → ℝ≥0) × Ω n ↦ X n (p.1 j) p.2) :=
            (hX n).comp ((hpi_j.comp measurable_fst).prodMk measurable_snd)
          exact (g j).continuous.measurable.comp ((hpi_j.comp measurable_fst).prodMk hX_j)
      exact hjoint.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun t ↦ ?_
      have hint : Integrable (fun ω ↦ ∏ j : Fin m, g j (t j, X n (t j) ω)) (μ n) :=
        Integrable.of_bound
          (Finset.measurable_prod _ fun j _ ↦
            (g j).continuous.measurable.comp (measurable_const.prodMk
              ((hX n).comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
          (∏ j : Fin m, ‖g j‖) (ae_of_all _ fun ω ↦ by
            rw [norm_prod]
            exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
              fun j _ ↦ (g j).norm_coe_le_norm _)
      exact (norm_integral_le_integral_norm _).trans <|
        (integral_mono hint.norm (integrable_const _) fun ω ↦ by
          rw [norm_prod]
          exact Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
            fun j _ ↦ (g j).norm_coe_le_norm _).trans_eq (by simp)
  have hspan_sub : (Submodule.span ℝ {f : C(S, ℝ) |
      ∃ (m : ℕ) (g : Fin m → BoundedContinuousFunction (ℝ≥0 × K) ℝ),
        f = ∏ j, timeMarginalEval (g j)} : Set C(S, ℝ)) ⊆ G := by
    intro h hh
    refine Submodule.span_induction (p := fun u _ ↦ u ∈ G)
      (by rintro _ ⟨m, g, rfl⟩; exact hprod_mem m g)
      (by change Tendsto (fun n ↦ ∫ _ : Ω n, (0 : ℝ) ∂(μ n)) atTop (𝓝 _); simp)
      (fun h₁ h₂ _ _ h1 h2 ↦ by
        change Tendsto (fun n ↦ ∫ ω, (h₁ (ΨX n ω) + h₂ (ΨX n ω)) ∂(μ n)) atTop
          (𝓝 (∫ ω, (h₁ (ΨZ ω) + h₂ (ΨZ ω)) ∂μ'))
        simp_rw [integral_add (hint_X _ h₁) (hint_X _ h₂), integral_add (hint_Z h₁) (hint_Z h₂)]
        exact h1.add h2)
      (fun c h₁ _ h1 ↦ by
        change Tendsto (fun n ↦ ∫ ω, (c • h₁ (ΨX n ω)) ∂(μ n)) atTop
          (𝓝 (∫ ω, (c • h₁ (ΨZ ω)) ∂μ'))
        simp_rw [integral_smul]
        exact h1.const_smul c) hh
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (measurable_pseudopath_of_uncurry (hX n)).aemeasurable)
    (measurable_pseudopath_of_uncurry hZ).aemeasurable]
  intro F
  let h : C(S, ℝ) := ⟨fun ψ ↦ F ψ.val, F.continuous.comp continuous_subtypeVal⟩
  exact closure_minimal hspan_sub hG_closed (mem_closure_span_prod_timeMarginalEval h)

end CompactAndFidi

/-! ### 5. $L^2(\lambda)$ Convergence and Borel Left-Inverse for Right-Continuous Paths -/

section L2AndBorelLeftInverse

/-- **$L^2(\lambda)$ convergence from weak pseudopath convergence**: if a.e. measurable
`[0, 1]`-valued paths `w_n` have pseudopaths converging weakly to the pseudopath of a continuous
`[0, 1]`-valued path `w`, then `∫ t, ((w_n i t : ℝ) - (w t : ℝ)) ^ 2 ∂nnrealExpMeasure 1 → 0`. -/
theorem tendsto_integral_sq_sub_of_tendsto_pseudopath {ι : Type*} {l : Filter ι}
    {w_n : ι → ℝ≥0 → Set.Icc (0 : ℝ) 1} {w : ℝ≥0 → Set.Icc (0 : ℝ) 1}
    (hw_n : ∀ i, AEMeasurable (w_n i) (nnrealExpMeasure 1)) (hw : Continuous w)
    (h : Tendsto (fun i ↦ pseudopath (w_n i) (hw_n i)) l
      (𝓝 (pseudopath w hw.measurable.aemeasurable))) :
    Tendsto (fun i ↦ ∫ t, ((w_n i t : ℝ) - (w t : ℝ)) ^ 2 ∂nnrealExpMeasure 1) l (𝓝 0) := by
  let g : BoundedContinuousFunction (ℝ≥0 × Set.Icc (0 : ℝ) 1) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p ↦ ((p.2 : ℝ) - (w p.1 : ℝ)) ^ 2)
      (((continuous_subtypeVal.comp continuous_snd).sub
        (continuous_subtypeVal.comp (hw.comp continuous_fst))).pow 2)
      1
      fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [p.2.property.1, p.2.property.2, (w p.1).property.1, (w p.1).property.2]
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) g
  simp only [integral_pseudopath] at hlim
  simpa only [g, BoundedContinuousFunction.coe_ofNormedAddCommGroup, sub_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero] using hlim

/-- The `m`-th right-interval exponential average used to reconstruct a right-continuous
`[0, 1]`-valued path from a probability measure on `ℝ≥0 × [0, 1]`. -/
noncomputable def evalFromPseudopathApprox
    (ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1)) (t : ℝ≥0) (m : ℕ) : ℝ :=
  (Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
    ∫ p, (Set.Ico t (t + ⟨((m : ℝ) + 1)⁻¹, by positivity⟩) ×ˢ
      (Set.univ : Set (Set.Icc (0 : ℝ) 1))).indicator
        (fun p : ℝ≥0 × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) p ∂(ψ : Measure _)

/-- Definitional unfolding of `evalFromPseudopathApprox`. -/
theorem evalFromPseudopathApprox_def (ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1))
    (t : ℝ≥0) (m : ℕ) :
    evalFromPseudopathApprox ψ t m =
      (Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
        ∫ p, (Set.Ico t (t + ⟨((m : ℝ) + 1)⁻¹, by positivity⟩) ×ˢ
          (Set.univ : Set (Set.Icc (0 : ℝ) 1))).indicator
            (fun p : ℝ≥0 × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) p ∂(ψ : Measure _) := by rfl

private lemma exp_sub_exp_add_inv_pos (t : ℝ≥0) (m : ℕ) :
    0 < Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)) := by
  have hinv : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

private lemma evalFromPseudopathApprox_nonneg
    (ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1)) (t : ℝ≥0) (m : ℕ) :
    0 ≤ evalFromPseudopathApprox ψ t m := by
  rw [evalFromPseudopathApprox_def]
  exact mul_nonneg (inv_nonneg.mpr (exp_sub_exp_add_inv_pos t m).le)
    (integral_nonneg fun p ↦ Set.indicator_nonneg (fun q _ ↦ q.2.property.1) p)

private lemma measurable_evalFromPseudopathApprox (t : ℝ≥0) (m : ℕ) :
    Measurable (fun ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1) ↦
      evalFromPseudopathApprox ψ t m) := by
  let S : Set (ℝ≥0 × Set.Icc (0 : ℝ) 1) :=
    Set.Ico t (t + ⟨((m : ℝ) + 1)⁻¹, by positivity⟩) ×ˢ Set.univ
  let f : ℝ≥0 × Set.Icc (0 : ℝ) 1 → ℝ := S.indicator fun p ↦ (p.2 : ℝ)
  have hf_meas : Measurable f :=
    (continuous_subtypeVal.measurable.comp measurable_snd).indicator
      (measurableSet_Ico.prod MeasurableSet.univ)
  have hf_nonneg : ∀ p, 0 ≤ f p := fun p ↦ Set.indicator_nonneg (fun q _ ↦ q.2.property.1) p
  have heq : (fun ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1) ↦
      evalFromPseudopathApprox ψ t m) =
      fun ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1) ↦
        (Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
          (∫⁻ p, ENNReal.ofReal (f p) ∂(ψ : Measure _)).toReal := by
    funext ψ
    rw [evalFromPseudopathApprox_def]
    congr 1
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg) hf_meas.aestronglyMeasurable
  rw [heq]
  exact measurable_const.mul
    (((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf_meas)).comp
      measurable_subtypeVal).ennreal_toReal)

/-- Real-valued Borel left-inverse functional recovering the value at time `t : ℝ≥0` of a
right-continuous `[0, 1]`-valued path from its pseudopath, defined as the `limsup` of clamped
right-interval exponential averages. -/
noncomputable def evalFromPseudopath (ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1))
    (t : ℝ≥0) : ℝ :=
  Filter.limsup (fun m ↦ min (evalFromPseudopathApprox ψ t m) 1) atTop

/-- Definitional unfolding of `evalFromPseudopath`. -/
theorem evalFromPseudopath_def (ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1)) (t : ℝ≥0) :
    evalFromPseudopath ψ t =
      Filter.limsup (fun m ↦ min (evalFromPseudopathApprox ψ t m) 1) atTop := by rfl

/-- `evalFromPseudopath ψ t` always lies in `[0, 1]`. -/
theorem evalFromPseudopath_mem_Icc (ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1)) (t : ℝ≥0) :
    evalFromPseudopath ψ t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [evalFromPseudopath_def]
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop
      (fun m ↦ min (evalFromPseudopathApprox ψ t m) 1) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦ min_le_right _ _)⟩
  have hbdd_below : IsCoboundedUnder (· ≤ ·) atTop
      (fun m ↦ min (evalFromPseudopathApprox ψ t m) 1) :=
    isCoboundedUnder_le_of_le atTop (fun m ↦ le_min (evalFromPseudopathApprox_nonneg ψ t m)
      zero_le_one)
  refine ⟨le_limsup_of_le hbdd_above fun b hb ↦ ?_,
    limsup_le_of_le hbdd_below (Eventually.of_forall fun _ ↦ min_le_right _ _)⟩
  obtain ⟨m, hm⟩ := hb.exists
  exact (le_min (evalFromPseudopathApprox_nonneg ψ t m) zero_le_one).trans hm

/-- Bundled `[0, 1]`-valued Borel left-inverse recovering a right-continuous path from its
pseudopath. -/
noncomputable def evalFromPseudopathIcc (ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1))
    (t : ℝ≥0) : Set.Icc (0 : ℝ) 1 :=
  ⟨evalFromPseudopath ψ t, evalFromPseudopath_mem_Icc ψ t⟩

/-- Definitional unfolding of `evalFromPseudopathIcc`. -/
theorem evalFromPseudopathIcc_def (ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1)) (t : ℝ≥0) :
    evalFromPseudopathIcc ψ t = ⟨evalFromPseudopath ψ t, evalFromPseudopath_mem_Icc ψ t⟩ := by rfl

/-- The real coercion of `evalFromPseudopathIcc ψ t` is `evalFromPseudopath ψ t`. -/
@[simp, grind =]
theorem coe_evalFromPseudopathIcc (ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1)) (t : ℝ≥0) :
    (evalFromPseudopathIcc ψ t : ℝ) = evalFromPseudopath ψ t := by rfl

/-- For every `t : ℝ≥0`, `ψ ↦ evalFromPseudopath ψ t` is measurable. -/
theorem measurable_evalFromPseudopath (t : ℝ≥0) :
    Measurable (fun ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1) ↦
      evalFromPseudopath ψ t) :=
  Measurable.limsup fun m ↦ (measurable_evalFromPseudopathApprox t m).min measurable_const

/-- For every `t : ℝ≥0`, `ψ ↦ evalFromPseudopathIcc ψ t` is measurable. -/
theorem measurable_evalFromPseudopathIcc (t : ℝ≥0) :
    Measurable (fun ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1) ↦
      evalFromPseudopathIcc ψ t) :=
  (measurable_evalFromPseudopath t).subtype_mk

/-- For every right-continuous path `w : ℝ≥0 → [0, 1]` and every `t : ℝ≥0`,
`evalFromPseudopath (pseudopath w hw) t = (w t : ℝ)`. -/
theorem evalFromPseudopath_pseudopath {w : ℝ≥0 → Set.Icc (0 : ℝ) 1}
    (hw : AEMeasurable w (nnrealExpMeasure 1)) (hrc : IsRightContinuous w) (t : ℝ≥0) :
    evalFromPseudopath (pseudopath w hw) t = (w t : ℝ) := by
  rw [evalFromPseudopath_def]
  have happrox : Tendsto (fun m ↦ evalFromPseudopathApprox (pseudopath w hw) t m)
      atTop (𝓝 (w t : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcw : ContinuousWithinAt (fun s : ℝ≥0 ↦ (w s : ℝ)) (Set.Ioi t) t :=
      continuous_subtypeVal.continuousAt.comp_continuousWithinAt (hrc t)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hcw (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    let hm_nn : ℝ≥0 := ⟨((m : ℝ) + 1)⁻¹, by positivity⟩
    let Im : Set ℝ≥0 := Set.Ico t (t + hm_nn)
    have hdenom_pos := exp_sub_exp_add_inv_pos t m
    have hmeas_Im : (nnrealExpMeasure 1).real Im =
        Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)) := by
      change (nnrealExpMeasure 1).real (Set.Ico t (t + hm_nn)) = _
      rw [nnrealExpMeasure_real_Ico one_pos le_self_add, one_mul, one_mul, NNReal.coe_add]
      rfl
    have hint_eq :
        (∫ p, (Im ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1))).indicator
          (fun p : ℝ≥0 × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) p
          ∂(pseudopath w hw : Measure _)) =
        ∫ s in Im, (w s : ℝ) ∂nnrealExpMeasure 1 := by
      have hind_meas : Measurable
          ((Im ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1))).indicator
            fun p : ℝ≥0 × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
        (continuous_subtypeVal.measurable.comp measurable_snd).indicator
          (measurableSet_Ico.prod MeasurableSet.univ)
      rw [pseudopath_toMeasure, integral_pseudopathMeasure hw hind_meas.aestronglyMeasurable,
        ← integral_indicator measurableSet_Ico]
      congr 1; ext s
      by_cases hs : s ∈ Im <;> simp [Im, hs]
    have hw_aem : AEStronglyMeasurable (fun s ↦ (w s : ℝ)) (nnrealExpMeasure 1) :=
      (continuous_subtypeVal.measurable.comp_aemeasurable hw).aestronglyMeasurable
    have hw_int : IntegrableOn (fun s ↦ (w s : ℝ)) Im (nnrealExpMeasure 1) :=
      (Integrable.of_bound hw_aem 1 (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (w s).property.1]; exact (w s).property.2)).integrableOn
    have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ (w t : ℝ)) Im (nnrealExpMeasure 1) :=
      integrableOn_const (measure_ne_top _ _)
    have hpt : ∀ s ∈ Im, |(w s : ℝ) - (w t : ℝ)| ≤ ε / 2 := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hst
      · rw [sub_self, abs_zero]; positivity
      · have hs_lt : (s : ℝ) < (t : ℝ) + ((m : ℝ) + 1)⁻¹ := by
          have hlt : (s : ℝ) < ((t + hm_nn : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hs.2
          rwa [NNReal.coe_add] at hlt
        have hm_le : ((m : ℝ) + 1)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
          rw [one_div]; exact inv_anti₀ (by positivity) (by gcongr)
        have hdist_lt : dist s t < δ := by
          rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hst))]
          linarith
        exact (Real.dist_eq (w s : ℝ) (w t : ℝ) ▸ hδ hst hdist_lt).le
    have hwt_eq : (w t : ℝ) =
        (Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
          ∫ _ in Im, (w t : ℝ) ∂nnrealExpMeasure 1 := by
      rw [setIntegral_const, smul_eq_mul, hmeas_Im, ← mul_assoc,
        inv_mul_cancel₀ hdenom_pos.ne', one_mul]
    rw [Real.dist_eq, evalFromPseudopathApprox_def]
    change |(Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
        (∫ p, (Im ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1))).indicator
          (fun p : ℝ≥0 × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) p
          ∂(pseudopath w hw : Measure _)) - (w t : ℝ)| < ε
    rw [hint_eq]
    have hsub_eq :
        (Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
            (∫ s in Im, (w s : ℝ) ∂nnrealExpMeasure 1) - (w t : ℝ) =
          (Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
            ∫ s in Im, ((w s : ℝ) - (w t : ℝ)) ∂nnrealExpMeasure 1 := by
      rw [integral_sub hw_int hconst_int, mul_sub, ← hwt_eq]
    rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hdenom_pos), ← Real.norm_eq_abs]
    calc (Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
            ‖∫ s in Im, ((w s : ℝ) - (w t : ℝ)) ∂nnrealExpMeasure 1‖
        ≤ (Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
            ∫ s in Im, ‖(w s : ℝ) - (w t : ℝ)‖ ∂nnrealExpMeasure 1 := by
          gcongr; exact norm_integral_le_integral_norm _
      _ ≤ (Real.exp (-(t : ℝ)) - Real.exp (-((t : ℝ) + ((m : ℝ) + 1)⁻¹)))⁻¹ *
            ∫ _ in Im, (ε / 2) ∂nnrealExpMeasure 1 := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (hw_int.sub hconst_int).norm
              (integrableOn_const (measure_ne_top _ _)) measurableSet_Ico fun s hs ↦ ?_)
            (inv_nonneg.mpr hdenom_pos.le)
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using hpt s hs
      _ = ε / 2 := by
          rw [setIntegral_const, smul_eq_mul, hmeas_Im, ← mul_assoc,
            inv_mul_cancel₀ hdenom_pos.ne', one_mul]
      _ < ε := half_lt_self hε
  have hlim : Tendsto (fun m ↦ min (evalFromPseudopathApprox (pseudopath w hw) t m) 1)
      atTop (𝓝 (w t : ℝ)) := by
    simpa only [min_eq_left (w t).property.2] using happrox.min (tendsto_const_nhds (x := (1 : ℝ)))
  exact hlim.limsup_eq

/-- For every right-continuous path `w : ℝ≥0 → [0, 1]` and every `t : ℝ≥0`,
`evalFromPseudopathIcc (pseudopath w hw) t = w t`. -/
theorem evalFromPseudopathIcc_pseudopath {w : ℝ≥0 → Set.Icc (0 : ℝ) 1}
    (hw : AEMeasurable w (nnrealExpMeasure 1)) (hrc : IsRightContinuous w) (t : ℝ≥0) :
    evalFromPseudopathIcc (pseudopath w hw) t = w t :=
  Subtype.ext (evalFromPseudopath_pseudopath hw hrc t)

/-- If `ψ = pseudopath w hw` for a right-continuous path `w : ℝ≥0 → [0, 1]`, then
`evalFromPseudopathIcc ψ = w`. -/
theorem evalFromPseudopathIcc_eq_of_eq_pseudopath
    {ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1)}
    {w : ℝ≥0 → Set.Icc (0 : ℝ) 1} (hw : AEMeasurable w (nnrealExpMeasure 1))
    (hrc : IsRightContinuous w) (hψ : ψ = pseudopath w hw) :
    evalFromPseudopathIcc ψ = w := by
  funext t; rw [hψ]; exact evalFromPseudopathIcc_pseudopath hw hrc t

/-- Reconstructing a right-continuous path via `evalFromPseudopathIcc` and taking its pseudopath
recovers `ψ`. -/
theorem pseudopath_evalFromPseudopathIcc
    {ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1)}
    {w : ℝ≥0 → Set.Icc (0 : ℝ) 1} (hw : AEMeasurable w (nnrealExpMeasure 1))
    (hrc : IsRightContinuous w) (hψ : ψ = pseudopath w hw) :
    pseudopath (evalFromPseudopathIcc ψ)
      ((evalFromPseudopathIcc_eq_of_eq_pseudopath hw hrc hψ).symm ▸ hw) = ψ :=
  (pseudopath_congr_ae _ hw (ae_of_all _ fun t ↦
    congrFun (evalFromPseudopathIcc_eq_of_eq_pseudopath hw hrc hψ) t)).trans hψ.symm

end L2AndBorelLeftInverse

/-! ### 6. Positive and Sharpness Witnesses -/

section Witnesses

/-- The pseudopath measure of a constant path `t ↦ c` is the product measure
`(nnrealExpMeasure 1).prod (Measure.dirac c)`. -/
theorem pseudopathMeasure_const {E : Type*} [MeasurableSpace E] (c : E) :
    pseudopathMeasure (fun _ : ℝ≥0 ↦ c) = (nnrealExpMeasure 1).prod (Measure.dirac c) := by
  ext s hs
  rw [pseudopathMeasure_apply aemeasurable_const hs, Measure.prod_apply hs]
  have heq : (fun t : ℝ≥0 ↦ Measure.dirac c (Prod.mk t ⁻¹' s)) =
      {t : ℝ≥0 | (t, c) ∈ s}.indicator 1 := by
    funext t
    by_cases ht : (t, c) ∈ s
    · simp [Measure.dirac_apply' _ (measurable_prodMk_left hs), ht]
    · simp [Measure.dirac_apply' _ (measurable_prodMk_left hs), ht]
  rw [heq]
  have hm : Measurable (fun t : ℝ≥0 ↦ (t, c)) := measurable_id.prodMk measurable_const
  exact (lintegral_indicator_one (hm hs)).symm

/-- The pseudopath of any constant path belongs to `timeMarginalSet`. -/
theorem pseudopath_const_mem_timeMarginalSet {E : Type*} [MeasurableSpace E] (c : E) :
    pseudopath (fun _ : ℝ≥0 ↦ c) aemeasurable_const ∈ timeMarginalSet E :=
  pseudopath_mem_timeMarginalSet _ aemeasurable_const

/-- Positive witness for the Borel left-inverse: constant `[0, 1]`-valued paths are recovered at
every time `t : ℝ≥0`. -/
theorem evalFromPseudopathIcc_pseudopath_const (c : Set.Icc (0 : ℝ) 1) (t : ℝ≥0) :
    evalFromPseudopathIcc (pseudopath (fun _ : ℝ≥0 ↦ c) aemeasurable_const) t = c :=
  evalFromPseudopathIcc_pseudopath aemeasurable_const IsRightContinuous.const t

/-- The `n`-th real-valued spike path `w_n(t) = 1_{[0, 1/(n+1))}(t)`. -/
noncomputable def spikePathReal (n : ℕ) (t : ℝ≥0) : ℝ :=
  if (t : ℝ) < ((n : ℝ) + 1)⁻¹ then 1 else 0

/-- Definitional unfolding of `spikePathReal`. -/
theorem spikePathReal_def (n : ℕ) (t : ℝ≥0) :
    spikePathReal n t = if (t : ℝ) < ((n : ℝ) + 1)⁻¹ then 1 else 0 := by rfl

/-- Every spike path equals `1` at time `t = 0`. -/
@[simp, grind =]
theorem spikePathReal_zero (n : ℕ) : spikePathReal n 0 = 1 := by
  rw [spikePathReal_def, NNReal.coe_zero, ite_eq_left (by positivity)]

/-- Every spike path `spikePathReal n` is measurable. -/
theorem measurable_spikePathReal (n : ℕ) : Measurable (spikePathReal n) :=
  Measurable.ite (measurableSet_lt measurable_coe_nnreal_real measurable_const)
    measurable_const measurable_const

private lemma tendsto_sqrt_one_sub_exp_inv :
    Tendsto (fun n : ℕ ↦ Real.sqrt (1 - Real.exp (-((n : ℝ) + 1)⁻¹))) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using hinv.neg
  have hexp : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((Real.continuous_exp.tendsto 0).comp hneg)
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hexp

private lemma integral_min_dist_spikePathReal (n : ℕ) :
    ∫ t, min (dist (spikePathReal n t) 0) 1 ∂nnrealExpMeasure 1 =
      1 - Real.exp (-((n : ℝ) + 1)⁻¹) := by
  let b : ℝ≥0 := ⟨((n : ℝ) + 1)⁻¹, by positivity⟩
  have hfun : (fun t : ℝ≥0 ↦ min (dist (spikePathReal n t) 0) 1) =
      (Set.Ico (0 : ℝ≥0) b).indicator (fun _ ↦ (1 : ℝ)) := by
    funext t
    rw [spikePathReal_def]
    by_cases ht : (t : ℝ) < ((n : ℝ) + 1)⁻¹
    · have hmem : t ∈ Set.Ico (0 : ℝ≥0) b := ⟨zero_le, NNReal.coe_lt_coe.mp ht⟩
      rw [ite_eq_left ht, Set.indicator_of_mem hmem]; simp
    · have hnot : t ∉ Set.Ico (0 : ℝ≥0) b := fun h ↦ ht (NNReal.coe_lt_coe.mpr h.2)
      rw [ite_eq_right ht, Set.indicator_of_notMem hnot]; simp
  rw [hfun, integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one,
    nnrealExpMeasure_real_Ico one_pos zero_le, one_mul, one_mul, NNReal.coe_zero, neg_zero,
    Real.exp_zero]
  rfl

/-- **Sharpness witness**: the pseudopaths of `spikePathReal n` converge weakly in the Meyer–Zheng
topology to the pseudopath of the identically zero path. -/
theorem tendsto_pseudopath_spikePathReal :
    Tendsto (fun n ↦ pseudopath (spikePathReal n) (measurable_spikePathReal n).aemeasurable)
      atTop (𝓝 (pseudopath (fun _ : ℝ≥0 ↦ (0 : ℝ)) aemeasurable_const)) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ≥0 × ℝ)
  rw [e.isInducing.tendsto_nhds_iff, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_sqrt_one_sub_exp_inv.eventually (gt_mem_nhds hε)] with n hn
  have hlp : dist (e (pseudopath (spikePathReal n) (measurable_spikePathReal n).aemeasurable))
      (e (pseudopath (fun _ : ℝ≥0 ↦ (0 : ℝ)) aemeasurable_const)) ≤
      Real.sqrt (∫ t, min (dist (spikePathReal n t) 0) 1 ∂nnrealExpMeasure 1) :=
    levyProkhorovDist_pseudopathMeasure_le_sqrt_integral
      (measurable_spikePathReal n).aemeasurable aemeasurable_const
  rw [integral_min_dist_spikePathReal] at hlp
  exact hlp.trans_lt hn

/-- Pointwise evaluation at `t = 0` of `spikePathReal n` does not converge to `0`. -/
theorem not_tendsto_spikePathReal_zero :
    ¬ Tendsto (fun n ↦ spikePathReal n 0) atTop (𝓝 (0 : ℝ)) := by
  simp only [spikePathReal_zero]
  intro h
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h10

/-- The `[0, 1]`-valued spike path `w_n(t) = 1_{[0, 1/(n+1))}(t)`. -/
noncomputable def spikePathIcc (n : ℕ) (t : ℝ≥0) : Set.Icc (0 : ℝ) 1 :=
  ⟨spikePathReal n t, by rw [spikePathReal_def]; split_ifs <;> norm_num⟩

/-- Definitional unfolding of `spikePathIcc`. -/
theorem spikePathIcc_def (n : ℕ) (t : ℝ≥0) :
    spikePathIcc n t =
      ⟨spikePathReal n t, by rw [spikePathReal_def]; split_ifs <;> norm_num⟩ := by rfl

/-- The real coercion of `spikePathIcc n t` is `spikePathReal n t`. -/
@[simp, grind =]
theorem coe_spikePathIcc (n : ℕ) (t : ℝ≥0) : (spikePathIcc n t : ℝ) = spikePathReal n t := by rfl

/-- Every `[0, 1]`-valued spike path is measurable. -/
theorem measurable_spikePathIcc (n : ℕ) : Measurable (spikePathIcc n) :=
  (measurable_spikePathReal n).subtype_mk

/-- Every `[0, 1]`-valued spike path is right-continuous on `ℝ≥0`. -/
theorem isRightContinuous_spikePathIcc (n : ℕ) : IsRightContinuous (spikePathIcc n) := by
  intro t
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_cases htb : (t : ℝ) < ((n : ℝ) + 1)⁻¹
  · refine ⟨((n : ℝ) + 1)⁻¹ - (t : ℝ), sub_pos.mpr htb, fun s hs hdist ↦ ?_⟩
    have hsb : (s : ℝ) < ((n : ℝ) + 1)⁻¹ := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs))] at hdist
      linarith
    rw [Subtype.dist_eq, coe_spikePathIcc, coe_spikePathIcc, spikePathReal_def, spikePathReal_def,
      ite_eq_left hsb, ite_eq_left htb, dist_self]
    exact hε
  · refine ⟨1, zero_lt_one, fun s hs _ ↦ ?_⟩
    have hsb : ¬ (s : ℝ) < ((n : ℝ) + 1)⁻¹ := by
      push Not at htb ⊢; exact htb.trans (NNReal.coe_le_coe.mpr (le_of_lt hs))
    rw [Subtype.dist_eq, coe_spikePathIcc, coe_spikePathIcc, spikePathReal_def, spikePathReal_def,
      ite_eq_right hsb, ite_eq_right htb, dist_self]
    exact hε

/-- The pseudopaths of `spikePathIcc n` converge weakly in `ProbabilityMeasure (ℝ≥0 × [0, 1])` to
the pseudopath of the identically zero `[0, 1]`-valued path. -/
theorem tendsto_pseudopath_spikePathIcc :
    Tendsto (fun n ↦ pseudopath (spikePathIcc n) (measurable_spikePathIcc n).aemeasurable)
      atTop (𝓝 (pseudopath (fun _ : ℝ≥0 ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        aemeasurable_const)) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ≥0 × Set.Icc (0 : ℝ) 1)
  rw [e.isInducing.tendsto_nhds_iff, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [tendsto_sqrt_one_sub_exp_inv.eventually (gt_mem_nhds hε)] with n hn
  have hlp : dist (e (pseudopath (spikePathIcc n) (measurable_spikePathIcc n).aemeasurable))
      (e (pseudopath (fun _ : ℝ≥0 ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) aemeasurable_const)) ≤
      Real.sqrt (∫ t, min (dist (spikePathIcc n t) ⟨0, by norm_num⟩) 1 ∂nnrealExpMeasure 1) :=
    levyProkhorovDist_pseudopathMeasure_le_sqrt_integral
      (measurable_spikePathIcc n).aemeasurable aemeasurable_const
  have hdist_eq : (fun t : ℝ≥0 ↦ min (dist (spikePathIcc n t) ⟨0, by norm_num⟩) 1) =
      fun t : ℝ≥0 ↦ min (dist (spikePathReal n t) 0) 1 := by
    funext t; rw [Subtype.dist_eq, coe_spikePathIcc]
  rw [hdist_eq, integral_min_dist_spikePathReal] at hlp
  exact hlp.trans_lt hn

/-- The Borel left-inverse evaluates the pseudopath of `spikePathIcc n` at time `0` to `1`. -/
theorem evalFromPseudopathIcc_spikePathIcc_zero (n : ℕ) :
    (evalFromPseudopathIcc
      (pseudopath (spikePathIcc n) (measurable_spikePathIcc n).aemeasurable) 0 : ℝ) = 1 := by
  rw [coe_evalFromPseudopathIcc,
    evalFromPseudopath_pseudopath (measurable_spikePathIcc n).aemeasurable
      (isRightContinuous_spikePathIcc n) 0,
    coe_spikePathIcc, spikePathReal_zero]

/-- **Sharpness of Borel measurability**: evaluation at time `0` via `evalFromPseudopathIcc` is
Borel measurable (`measurable_evalFromPseudopathIcc 0`), yet not continuous in the Meyer–Zheng
weak topology. -/
theorem not_continuous_evalFromPseudopathIcc_zero :
    ¬ Continuous (fun ψ : ProbabilityMeasure (ℝ≥0 × Set.Icc (0 : ℝ) 1) ↦
      evalFromPseudopathIcc ψ 0) := by
  intro hcont
  have hlim :=
    ((continuous_subtypeVal.comp hcont).tendsto _).comp tendsto_pseudopath_spikePathIcc
  have h0 : (evalFromPseudopathIcc
      (pseudopath (fun _ : ℝ≥0 ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) aemeasurable_const)
      0 : ℝ) = 0 := by
    rw [evalFromPseudopathIcc_pseudopath_const]
  simp only [Function.comp_def, evalFromPseudopathIcc_spikePathIcc_zero, h0] at hlim
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  norm_num at h10

end Witnesses

end ProbabilityTheory
