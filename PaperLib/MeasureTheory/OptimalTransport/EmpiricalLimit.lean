module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLawExists
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Product

/-!
# Deterministic Empirical Wasserstein Limits, Product Tensorization, and Uniform Midpoint Grids

This module builds on `TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae`,
`TauCeti.wassersteinEDist_map_toLp_prod`, `TauCeti.hasFiniteMoment_map_toLp_prod_iff`,
`TauCeti.Probability.empiricalMeasure`, `TauCeti.Probability.empiricalMeasureOfFintype`,
`MeasureTheory.uniformProbMeasure`, and
`MeasureTheory.tendsto_integral_of_tendsto_wassersteinSpace`:

1. **Deterministic empirical $W_p$ approximation**: existence of a deterministic sequence
   `y : ℕ → X` whose empirical measures `TauCeti.Probability.empiricalMeasure y n` converge in
   `TauCeti.wassersteinEDist p` and in `TauCeti.WassersteinSpace p X` to any finite-$p$-moment
   probability measure `μ` (`0 < p < ∞`) on a separable pseudometric space, together with the exact
   bridge `MeasureTheory.uniformProbMeasure (fun i : Fin (n + 1) ↦ y i) =
   (TauCeti.Probability.empiricalMeasure y n : Measure X)`.
2. **Product Wasserstein convergence and $(p, p)$-growth double-integral convergence**:
   `TauCeti.WassersteinSpace` convergence of $\ell^p$-product laws
   `((μs i).prod (νs i)).map (WithLp.toLp p)` via tensorization, and convergence of double
   integrals `∫ z, f z ∂((μs i : Measure X).prod (νs i : Measure Y))` for continuous functions `f`
   satisfying `|f (x, y)| ≤ C * (1 + dist x x₀ ^ p.toReal + dist y y₀ ^ p.toReal)`.
3. **One-dimensional uniform-grid midpoint empirical approximation**: definition and API of
   `MeasureTheory.uniformGridMidpoint a b n k` and `MeasureTheory.condVolumeIccProba hab`,
   quantitative `W_p` bound `(b - a) / (2 * (n + 1))` against normalized Lebesgue measure
   `ProbabilityTheory.cond volume (Set.Icc a b)` (`1 ≤ p ≤ ∞`), convergence in
   `TauCeti.WassersteinSpace p ℝ`, and weak convergence in `ProbabilityMeasure ℝ`.
4. **Non-vacuity and sharpness witnesses on $\mathbb{R}$**: active quantitative witness for
   `uniformGridMidpoint (-1) 1` and double-integral convergence of `x² + y²` to `2 / 3` on
   `[-1, 1] × [-1, 1]`, failure of deterministic `W_∞` empirical-sequence approximation for
   `halfZeroOneProba = (1/2) δ₀ + (1/2) δ₁`, fixed-support `W_∞` lower bound `(2 * s.card)⁻¹`
   against normalized Lebesgue measure on `[0, 1]`, and `W_p` (`p < ∞`) vs. `W_∞` separation on
   `[0, 1]`.

## Main declarations

- `MeasureTheory.uniformProbMeasure_eq_empiricalFiniteMeasure`,
  `MeasureTheory.uniformProbMeasure_eq_empiricalMeasureOfFintype`,
  `MeasureTheory.uniformProbMeasure_fin_succ_eq_empiricalMeasure`,
  `MeasureTheory.hasFiniteMoment_empiricalMeasureOfFintype`,
  `MeasureTheory.hasFiniteMoment_empiricalMeasure`,
  `MeasureTheory.exists_seq_tendsto_wassersteinEDist_empiricalMeasure`,
  `MeasureTheory.exists_empiricalMeasure_tendsto_wassersteinSpace`.
- `MeasureTheory.instStandardBorelSpaceWithLp`, `MeasureTheory.hasFiniteMoment_map_toLp_prod`,
  `MeasureTheory.tendsto_map_toLp_prod_wassersteinSpace`,
  `MeasureTheory.tendsto_integral_prod_of_tendsto_wassersteinSpace`.
- `MeasureTheory.uniformGridMidpoint`, `MeasureTheory.uniformGridMidpoint_def`,
  `MeasureTheory.uniformGridMidpoint_same`, `MeasureTheory.uniformGridMidpoint_zero`,
  `MeasureTheory.uniformGridMidpoint_mem_Icc`, `MeasureTheory.uniformGridMidpoint_mem_Ioo`,
  `MeasureTheory.uniformGridMidpoint_strictMono`,
  `MeasureTheory.isProbabilityMeasure_cond_volume_Icc`,
  `MeasureTheory.condVolumeIccProba`, `MeasureTheory.condVolumeIccProba_def`,
  `MeasureTheory.condVolumeIccProba_toMeasure`, `MeasureTheory.hasFiniteMoment_cond_volume_Icc`,
  `MeasureTheory.wassersteinEDist_cond_volume_Icc_uniformGridMidpoint_le`,
  `MeasureTheory.dist_empiricalMeasure_uniformGridMidpoint_le`,
  `MeasureTheory.tendsto_empiricalMeasure_uniformGridMidpoint_wassersteinSpace`,
  `MeasureTheory.tendsto_empiricalMeasure_uniformGridMidpoint_probabilityMeasure`.
- `MeasureTheory.exists_uniformGridMidpoint_negOne_one_witness`, `MeasureTheory.halfZeroOneProba`,
  `MeasureTheory.halfZeroOneProba_def`, `MeasureTheory.halfZeroOneProba_toMeasure`,
  `MeasureTheory.hasFiniteMoment_top_halfZeroOneProba`,
  `MeasureTheory.half_le_wassersteinEDist_top_empiricalMeasure_even`,
  `MeasureTheory.not_tendsto_wassersteinEDist_top_empiricalMeasure_halfZeroOne`,
  `MeasureTheory.not_tendsto_wassersteinSpace_top_empiricalMeasure_halfZeroOne`,
  `MeasureTheory.one_div_two_mul_card_le_wassersteinEDist_top_cond_volume_Icc_zero_one`,
  `MeasureTheory.exists_tendsto_wassersteinSpace_lt_top_not_tendsto_top_unitInterval`.

## References

* José Antonio Carrillo, Michel Chipot, Yanghong Huang, *On global minimizers of
  repulsive-attractive power-law interaction energies*, arXiv:1403.7420 (2014) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Deterministic empirical $W_p$ approximation and finite-sample bridges -/

section DeterministicEmpirical

/-- `MeasureTheory.uniformProbMeasure` coincides with the underlying measure of
`TauCeti.Probability.empiricalFiniteMeasure` for every finite family. -/
theorem uniformProbMeasure_eq_empiricalFiniteMeasure {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] (x : ι → X) :
    uniformProbMeasure x = (TauCeti.Probability.empiricalFiniteMeasure x : Measure X) := by
  rw [uniformProbMeasure_def, finiteProbMeasure_def,
    TauCeti.Probability.empiricalFiniteMeasure_toMeasure]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]

/-- `MeasureTheory.uniformProbMeasure` coincides with the underlying measure of
`TauCeti.Probability.empiricalMeasureOfFintype` on any nonempty finite index type. -/
theorem uniformProbMeasure_eq_empiricalMeasureOfFintype {ι X : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace X] (x : ι → X) :
    uniformProbMeasure x = (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) := by
  rw [uniformProbMeasure_def, finiteProbMeasure_def,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]

/-- `MeasureTheory.uniformProbMeasure` on `Fin (n + 1)` coincides with
`TauCeti.Probability.empiricalMeasure y n`. -/
theorem uniformProbMeasure_fin_succ_eq_empiricalMeasure {X : Type*} [MeasurableSpace X]
    (y : ℕ → X) (n : ℕ) :
    uniformProbMeasure (fun i : Fin (n + 1) ↦ y i) =
      (TauCeti.Probability.empiricalMeasure y n : Measure X) := by
  rw [uniformProbMeasure_def, finiteProbMeasure_def,
    TauCeti.Probability.empiricalMeasure_toMeasure, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i ↦ ENNReal.ofReal ((↑(n + 1) : ℝ)⁻¹) • Measure.dirac (y i))
      (n + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

/-- Every `TauCeti.Probability.empiricalMeasureOfFintype` on a pseudometric space with open sets
measurable has finite `p`-moment for every exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_empiricalMeasureOfFintype {ι X : Type*} [Fintype ι] [Nonempty ι]
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (p : ℝ≥0∞) (x : ι → X) :
    TauCeti.HasFiniteMoment p (TauCeti.Probability.empiricalMeasureOfFintype x : Measure X) := by
  rw [← uniformProbMeasure_eq_empiricalMeasureOfFintype, uniformProbMeasure_def]
  exact isWeightVec_uniform.hasFiniteMoment_finiteProbMeasure x p

/-- Every `TauCeti.Probability.empiricalMeasure y n` on a pseudometric space with open sets
measurable has finite `p`-moment for every exponent `p : ℝ≥0∞`. -/
theorem hasFiniteMoment_empiricalMeasure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p : ℝ≥0∞) (y : ℕ → X) (n : ℕ) :
    TauCeti.HasFiniteMoment p (TauCeti.Probability.empiricalMeasure y n : Measure X) := by
  rw [← uniformProbMeasure_fin_succ_eq_empiricalMeasure, uniformProbMeasure_def]
  exact isWeightVec_uniform.hasFiniteMoment_finiteProbMeasure _ p

/-- **Deterministic empirical $W_p$ approximation (`wassersteinEDist`).** On any separable
pseudometric space with open sets measurable, every probability measure `μ` with finite `p`-moment
(`0 < p < ∞`) is approximated in `TauCeti.wassersteinEDist p` by the empirical measures of some
deterministic sequence `y : ℕ → X`. -/
theorem exists_seq_tendsto_wassersteinEDist_empiricalMeasure {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace X]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (μ : ProbabilityMeasure X)
    (hμ : TauCeti.HasFiniteMoment p (μ : Measure X)) :
    ∃ y : ℕ → X, Tendsto
      (fun n ↦ TauCeti.wassersteinEDist p
        (TauCeti.Probability.empiricalMeasure y n : Measure X) (μ : Measure X))
      atTop (𝓝 0) := by
  obtain ⟨Ω, _, P, Y, _, hY_law, hY_indep, hP⟩ := ProbabilityTheory.exists_iid ℕ (μ : Measure X)
  obtain ⟨ω, hω⟩ := (TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae (P := P) (Y := Y)
    hp0 hp hμ hY_indep hY_law).exists
  exact ⟨fun i ↦ Y i ω, hω⟩

/-- **Deterministic empirical approximation in `TauCeti.WassersteinSpace`.** On any
second-countable standard Borel pseudometric space with `[Fact (1 ≤ p)]` and `p ≠ ∞`, every
`μ : TauCeti.WassersteinSpace p X` is the `W_p`-limit of empirical measures of some deterministic
sequence `y : ℕ → X`. -/
theorem exists_empiricalMeasure_tendsto_wassersteinSpace {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (μ : TauCeti.WassersteinSpace p X) :
    ∃ y : ℕ → X, Tendsto
      (fun n ↦ TauCeti.WassersteinSpace.mk (TauCeti.Probability.empiricalMeasure y n)
        (hasFiniteMoment_empiricalMeasure p y n))
      atTop (𝓝 μ) := by
  obtain ⟨y, hy⟩ := exists_seq_tendsto_wassersteinEDist_empiricalMeasure
    (zero_lt_one.trans_le Fact.out).ne' hp (μ : ProbabilityMeasure X) μ.hasFiniteMoment
  refine ⟨y, ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  simpa only [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.coe_mk] using hy

end DeterministicEmpirical

/-! ### 2. Product Wasserstein convergence and $(p, p)$-growth double-integral convergence -/

section ProductWasserstein

/-- `WithLp p V` inherits `StandardBorelSpace` from `V`, because `WithLp.ofLp` induces a
compatible Polish topology on the pulled-back measurable space. -/
instance (priority := 100) instStandardBorelSpaceWithLp {p : ℝ≥0∞} {V : Type*}
    [MeasurableSpace V] [StandardBorelSpace V] : StandardBorelSpace (WithLp p V) := by
  let _ := upgradeStandardBorel V
  let τ : TopologicalSpace (WithLp p V) :=
    TopologicalSpace.induced (WithLp.ofLp : WithLp p V → V) inferInstance
  let _ : TopologicalSpace (WithLp p V) := τ
  have hhomeo : Homeomorph (WithLp p V) V :=
    { toEquiv := WithLp.equiv p V, continuous_toFun := continuous_induced_dom,
      continuous_invFun := continuous_induced_rng.2 continuous_id }
  refine ⟨τ, ⟨by
    change MeasurableSpace.comap (WithLp.ofLp : WithLp p V → V) _ = borel _
    rw [eq_borel_upgradeStandardBorel (α := V), borel_comap]⟩, hhomeo.isClosedEmbedding.polishSpace⟩

/-- The pushforward of a product of two finite-`p`-moment laws along `WithLp.toLp p` has finite
`p`-moment in `WithLp p (X × Y)` whenever `1 ≤ p < ∞`. -/
theorem hasFiniteMoment_map_toLp_prod {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (μ : TauCeti.WassersteinSpace p X) (ν : TauCeti.WassersteinSpace p Y) :
    TauCeti.HasFiniteMoment p
      (((((μ : ProbabilityMeasure X).prod (ν : ProbabilityMeasure Y)).map
        (WithLp.toLp p) : ProbabilityMeasure (WithLp p (X × Y))) :
        Measure (WithLp p (X × Y)))) := by
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  exact (TauCeti.hasFiniteMoment_map_toLp_prod_iff hp measurable_edist measurable_edist).2
    ⟨μ.hasFiniteMoment, ν.hasFiniteMoment⟩

/-- **Product Wasserstein convergence.** On second-countable standard Borel pseudometric spaces
`X` and `Y` with `[Fact (1 ≤ p)]` and `p ≠ ∞`, if `μs → μ` in `TauCeti.WassersteinSpace p X`
and `νs → ν` in `TauCeti.WassersteinSpace p Y`, then `((μs i).prod (νs i)).map (WithLp.toLp p)`
converges to `(μ.prod ν).map (WithLp.toLp p)` in `TauCeti.WassersteinSpace p (WithLp p (X × Y))`.
-/
theorem tendsto_map_toLp_prod_wassersteinSpace {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {γ : Type*} {L : Filter γ}
    {μs : γ → TauCeti.WassersteinSpace p X} {μ : TauCeti.WassersteinSpace p X}
    {νs : γ → TauCeti.WassersteinSpace p Y} {ν : TauCeti.WassersteinSpace p Y}
    (hμ : Tendsto μs L (𝓝 μ)) (hν : Tendsto νs L (𝓝 ν)) :
    Tendsto
      (fun i ↦ TauCeti.WassersteinSpace.mk
        (((μs i : ProbabilityMeasure X).prod (νs i : ProbabilityMeasure Y)).map (WithLp.toLp p))
        (hasFiniteMoment_map_toLp_prod hp (μs i) (νs i)))
      L
      (𝓝 (TauCeti.WassersteinSpace.mk
        (((μ : ProbabilityMeasure X).prod (ν : ProbabilityMeasure Y)).map (WithLp.toLp p))
        (hasFiniteMoment_map_toLp_prod hp μ ν))) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have h1 : Tendsto (fun i ↦ edist (μs i) μ ^ p.toReal) L (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hpos] using
      (ENNReal.continuous_rpow_const (y := p.toReal).tendsto 0).comp
        (tendsto_iff_edist_tendsto_0.1 hμ)
  have h2 : Tendsto (fun i ↦ edist (νs i) ν ^ p.toReal) L (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hpos] using
      (ENNReal.continuous_rpow_const (y := p.toReal).tendsto 0).comp
        (tendsto_iff_edist_tendsto_0.1 hν)
  have hadd := h1.add h2
  rw [zero_add] at hadd
  have hsum : Tendsto
      (fun i ↦ (edist (μs i) μ ^ p.toReal + edist (νs i) ν ^ p.toReal) ^ (1 / p.toReal))
      L (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.2 hpos)] using
      (ENNReal.continuous_rpow_const (y := 1 / p.toReal).tendsto 0).comp hadd
  rw [tendsto_iff_edist_tendsto_0]
  refine hsum.congr fun i ↦ ?_
  simp only [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.coe_mk,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  exact (TauCeti.wassersteinEDist_map_toLp_prod hp measurable_edist measurable_edist).symm

/-- **Double-integral convergence under $(p, p)$-growth.** Under product `W_p` convergence
(`1 ≤ p < ∞`), every continuous function `f : X × Y → ℝ` satisfying
`|f (x, y)| ≤ C * (1 + dist x x₀ ^ p.toReal + dist y y₀ ^ p.toReal)` satisfies
`∫ z, f z ∂((μs i).prod (νs i)) → ∫ z, f z ∂(μ.prod ν)`. -/
theorem tendsto_integral_prod_of_tendsto_wassersteinSpace {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {γ : Type*} {L : Filter γ}
    {μs : γ → TauCeti.WassersteinSpace p X} {μ : TauCeti.WassersteinSpace p X}
    {νs : γ → TauCeti.WassersteinSpace p Y} {ν : TauCeti.WassersteinSpace p Y}
    (hμ : Tendsto μs L (𝓝 μ)) (hν : Tendsto νs L (𝓝 ν))
    (x₀ : X) (y₀ : Y) {C : ℝ} {f : X × Y → ℝ} (hfc : Continuous f)
    (hbound : ∀ x y, |f (x, y)| ≤ C * (1 + dist x x₀ ^ p.toReal + dist y y₀ ^ p.toReal)) :
    Tendsto
      (fun i ↦ ∫ z, f z ∂(((μs i : ProbabilityMeasure X) : Measure X).prod
        ((νs i : ProbabilityMeasure Y) : Measure Y)))
      L
      (𝓝 (∫ z, f z ∂(((μ : ProbabilityMeasure X) : Measure X).prod
        ((ν : ProbabilityMeasure Y) : Measure Y)))) := by
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let g : WithLp p (X × Y) → ℝ := fun w ↦ f (WithLp.ofLp w)
  have hgc : Continuous g := hfc.comp (WithLp.prod_continuous_ofLp p X Y)
  let z₀ : WithLp p (X × Y) := WithLp.toLp p (x₀, y₀)
  have hdist_rpow (w : WithLp p (X × Y)) :
      dist w z₀ ^ p.toReal = dist w.fst x₀ ^ p.toReal + dist w.snd y₀ ^ p.toReal := by
    dsimp only [z₀]
    rw [WithLp.prod_dist_eq_add hpos w (WithLp.toLp p (x₀, y₀)),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hpos.ne', Real.rpow_one]; rfl
  have hgbound (w : WithLp p (X × Y)) : ‖g w‖ ≤ C * (1 + dist w z₀ ^ p.toReal) := by
    rw [Real.norm_eq_abs, hdist_rpow, ← add_assoc]
    exact hbound w.fst w.snd
  have hmap_int (ρ : TauCeti.WassersteinSpace p X) (η : TauCeti.WassersteinSpace p Y) :
      ∫ w, g w ∂((TauCeti.WassersteinSpace.mk
        (((ρ : ProbabilityMeasure X).prod (η : ProbabilityMeasure Y)).map (WithLp.toLp p))
        (hasFiniteMoment_map_toLp_prod hp ρ η) : ProbabilityMeasure (WithLp p (X × Y))) :
        Measure (WithLp p (X × Y))) =
      ∫ z, f z ∂(((ρ : ProbabilityMeasure X) : Measure X).prod
        ((η : ProbabilityMeasure Y) : Measure Y)) := by
    rw [TauCeti.WassersteinSpace.coe_mk, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod,
      integral_map (WithLp.measurable_toLp p (X × Y)).aemeasurable hgc.aestronglyMeasurable]
  have hmain := tendsto_integral_of_tendsto_wassersteinSpace hp
    (tendsto_map_toLp_prod_wassersteinSpace hp hμ hν) z₀ ENNReal.toReal_nonneg le_rfl hgc hgbound
  rw [hmap_int μ ν] at hmain
  exact hmain.congr fun i ↦ hmap_int (μs i) (νs i)

end ProductWasserstein

/-! ### 3. One-dimensional uniform-grid midpoint empirical approximation -/

section UniformGridMidpoint

/-- The `k`-th midpoint on the uniform `(n + 1)`-cell partition of `[a, b]`, given by
`a + (2 * k + 1) / (2 * (n + 1)) * (b - a)`. -/
def uniformGridMidpoint (a b : ℝ) (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  a + (2 * (k : ℝ) + 1) / (2 * (n + 1)) * (b - a)

/-- Definitional equation for `MeasureTheory.uniformGridMidpoint`. -/
theorem uniformGridMidpoint_def (a b : ℝ) (n : ℕ) (k : Fin (n + 1)) :
    uniformGridMidpoint a b n k = a + (2 * (k : ℝ) + 1) / (2 * (n + 1)) * (b - a) :=
  rfl

/-- On a degenerate interval `[a, a]`, every uniform-grid midpoint equals `a`. -/
@[simp, grind =]
theorem uniformGridMidpoint_same (a : ℝ) (n : ℕ) (k : Fin (n + 1)) :
    uniformGridMidpoint a a n k = a := by
  simp [uniformGridMidpoint_def]

/-- For a single-cell partition (`n = 0`), the midpoint is `(a + b) / 2`. -/
@[simp, grind =]
theorem uniformGridMidpoint_zero (a b : ℝ) :
    uniformGridMidpoint a b 0 0 = (a + b) / 2 := by
  rw [uniformGridMidpoint_def]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, mul_zero, zero_add, mul_one]
  ring

/-- For `a ≤ b`, every `uniformGridMidpoint a b n k` lies in `[a, b]`. -/
theorem uniformGridMidpoint_mem_Icc {a b : ℝ} (hab : a ≤ b) (n : ℕ) (k : Fin (n + 1)) :
    uniformGridMidpoint a b n k ∈ Set.Icc a b := by
  rw [uniformGridMidpoint_def, Set.mem_Icc]
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hnum_nonneg : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
  have hnum_le : 2 * (k : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    have hk : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    linarith
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  exact ⟨by linarith [mul_nonneg (div_nonneg hnum_nonneg hden.le) hba],
    by linarith [mul_le_of_le_one_left hba ((div_le_one hden).2 hnum_le)]⟩

/-- For `a < b`, every `uniformGridMidpoint a b n k` lies in `(a, b)`. -/
theorem uniformGridMidpoint_mem_Ioo {a b : ℝ} (hab : a < b) (n : ℕ) (k : Fin (n + 1)) :
    uniformGridMidpoint a b n k ∈ Set.Ioo a b := by
  rw [uniformGridMidpoint_def, Set.mem_Ioo]
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hnum_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hnum_lt : 2 * (k : ℝ) + 1 < 2 * ((n : ℝ) + 1) := by
    have hk : (k : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    linarith
  have hba : 0 < b - a := sub_pos.2 hab
  exact ⟨by linarith [mul_pos (div_pos hnum_pos hden) hba],
    by linarith [mul_lt_of_lt_one_left hba ((div_lt_one hden).2 hnum_lt)]⟩

/-- For `a < b`, `uniformGridMidpoint a b n` is strictly increasing in `k`. -/
theorem uniformGridMidpoint_strictMono {a b : ℝ} (hab : a < b) (n : ℕ) :
    StrictMono (uniformGridMidpoint a b n) := by
  intro j k hjk
  rw [uniformGridMidpoint_def, uniformGridMidpoint_def]
  have hba : 0 < b - a := sub_pos.2 hab
  have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hjk' : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
  gcongr

/-- For `a < b`, normalized Lebesgue measure `ProbabilityTheory.cond volume (Set.Icc a b)` is a
probability measure. -/
theorem isProbabilityMeasure_cond_volume_Icc {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Icc a b)) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne')
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)

/-- For `a < b`, normalized Lebesgue measure on `[a, b]` bundled as a `ProbabilityMeasure ℝ`. -/
def condVolumeIccProba {a b : ℝ} (hab : a < b) : ProbabilityMeasure ℝ :=
  ⟨ProbabilityTheory.cond volume (Set.Icc a b), isProbabilityMeasure_cond_volume_Icc hab⟩

/-- Definitional equation for `MeasureTheory.condVolumeIccProba`. -/
theorem condVolumeIccProba_def {a b : ℝ} (hab : a < b) : condVolumeIccProba hab =
    ⟨ProbabilityTheory.cond volume (Set.Icc a b), isProbabilityMeasure_cond_volume_Icc hab⟩ := rfl

/-- Underlying measure of `MeasureTheory.condVolumeIccProba`. -/
@[simp, grind =]
theorem condVolumeIccProba_toMeasure {a b : ℝ} (hab : a < b) :
    (condVolumeIccProba hab : Measure ℝ) = ProbabilityTheory.cond volume (Set.Icc a b) := rfl

/-- For `a < b`, normalized Lebesgue measure `ProbabilityTheory.cond volume (Set.Icc a b)` has
finite `p`-moment for every `p : ℝ≥0∞` (including `p = ∞`). -/
theorem hasFiniteMoment_cond_volume_Icc {a b : ℝ} (hab : a < b) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p (ProbabilityTheory.cond volume (Set.Icc a b)) :=
  let _ := isProbabilityMeasure_cond_volume_Icc hab
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (Metric.isBounded_Icc a b)
    (ProbabilityTheory.ae_cond_mem measurableSet_Icc)

private def uniformGridCellIdx (a b : ℝ) (n : ℕ) (t : ℝ) : Fin (n + 1) :=
  ⟨min n ⌊(n + 1 : ℝ) * (t - a) / (b - a)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

private def uniformGridQuantize (a b : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  uniformGridMidpoint a b n (uniformGridCellIdx a b n t)

private def uniformGridLeft (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (k : ℝ) / ((n : ℝ) + 1) * (b - a)

private theorem measurable_uniformGridCellIdx (a b : ℝ) (n : ℕ) :
    Measurable (uniformGridCellIdx a b n) := by
  have hfloor : Measurable (fun t : ℝ ↦ ⌊(n + 1 : ℝ) * (t - a) / (b - a)⌋₊) :=
    Nat.measurable_floor.comp
      (((continuous_id.sub continuous_const).const_mul _).div_const _).measurable
  let toFin : ℕ → Fin (n + 1) :=
    fun m ↦ ⟨min n m, Nat.lt_succ_of_le (min_le_left _ _)⟩
  exact (measurable_from_top (f := toFin)).comp hfloor

private theorem measurable_uniformGridQuantize (a b : ℝ) (n : ℕ) :
    Measurable (uniformGridQuantize a b n) :=
  measurable_from_top.comp (measurable_uniformGridCellIdx a b n)

private theorem uniformGridCellIdx_preimage_inter_Icc_lt {a b : ℝ} (hab : a < b) (n : ℕ)
    {k : Fin (n + 1)} (hk : (k : ℕ) < n) :
    Set.Icc a b ∩ uniformGridCellIdx a b n ⁻¹' {k} =
      Set.Ico (uniformGridLeft a b n k) (uniformGridLeft a b n (k + 1)) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  ext t
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_Ico, uniformGridCellIdx, Fin.ext_iff, uniformGridLeft]
  constructor
  · rintro ⟨⟨hat, _⟩, hmin⟩
    have hfl : ⌊((n : ℝ) + 1) * (t - a) / (b - a)⌋₊ = (k : ℕ) := by
      rcases le_or_gt n ⌊((n : ℝ) + 1) * (t - a) / (b - a)⌋₊ with hge | hlt
      · rw [min_eq_left hge] at hmin; omega
      · rwa [min_eq_right hlt.le] at hmin
    have hta : 0 ≤ t - a := sub_nonneg.2 hat
    have hbounds := (Nat.floor_eq_iff (by positivity)).1 hfl
    have hsc : ((n : ℝ) + 1) * (t - a) / (b - a) / ((n : ℝ) + 1) * (b - a) = t - a := by
      field_simp [hba.ne', hn1.ne']
    have hmul1 : (k : ℝ) / ((n : ℝ) + 1) * (b - a) ≤ t - a :=
      (by gcongr; exact hbounds.1 : (k : ℝ) / ((n : ℝ) + 1) * (b - a) ≤ _).trans_eq hsc
    have hmul2 : t - a < ((k : ℝ) + 1) / ((n : ℝ) + 1) * (b - a) :=
      hsc.symm.trans_lt (by gcongr; exact hbounds.2)
    push_cast; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hleft, hright⟩
    have hk_le_n : ((k : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      linarith
    have h1 : a ≤ a + (k : ℝ) / ((n : ℝ) + 1) * (b - a) := le_add_of_nonneg_right (by positivity)
    have h2 : a + ((k : ℕ) + 1 : ℕ) / ((n : ℝ) + 1) * (b - a) ≤ b := by
      have hk1 : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by push_cast; exact hk_le_n
      linarith [mul_le_of_le_one_left hba.le ((div_le_one hn1).2 hk1)]
    have ht_Icc : a ≤ t ∧ t ≤ b := ⟨h1.trans hleft, (hright.le).trans h2⟩
    have hta : 0 ≤ t - a := sub_nonneg.2 ht_Icc.1
    have hfl_low : (k : ℝ) ≤ ((n : ℝ) + 1) * (t - a) / (b - a) :=
      (show (k : ℝ) = ((n : ℝ) + 1) * ((k : ℝ) / ((n : ℝ) + 1) * (b - a)) / (b - a) by
        field_simp [hba.ne', hn1.ne']).trans_le (by gcongr; linarith)
    have hfl_high : ((n : ℝ) + 1) * (t - a) / (b - a) < (k : ℝ) + 1 :=
      (by gcongr; push_cast at hright; linarith :
          ((n : ℝ) + 1) * (t - a) / (b - a) <
            ((n : ℝ) + 1) * (((k : ℝ) + 1) / ((n : ℝ) + 1) * (b - a)) / (b - a)).trans_eq
        (by field_simp [hba.ne', hn1.ne'])
    exact ⟨ht_Icc, by
      rw [(Nat.floor_eq_iff (by positivity)).2 ⟨hfl_low, hfl_high⟩, min_eq_right hk.le]⟩

private theorem uniformGridCellIdx_preimage_inter_Icc_eq {a b : ℝ} (hab : a < b) (n : ℕ)
    {k : Fin (n + 1)} (hk : (k : ℕ) = n) :
    Set.Icc a b ∩ uniformGridCellIdx a b n ⁻¹' {k} =
      Set.Icc (uniformGridLeft a b n n) b := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  ext t
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage, Set.mem_singleton_iff,
    uniformGridCellIdx, Fin.ext_iff, uniformGridLeft, hk]
  constructor
  · rintro ⟨⟨hat, htb⟩, hmin⟩
    have hn_le : n ≤ ⌊((n : ℝ) + 1) * (t - a) / (b - a)⌋₊ := by
      rcases le_or_gt n ⌊((n : ℝ) + 1) * (t - a) / (b - a)⌋₊ with hge | hlt
      · exact hge
      · rw [min_eq_right hlt.le] at hmin; omega
    have hta : 0 ≤ t - a := sub_nonneg.2 hat
    have hle : (n : ℝ) ≤ ((n : ℝ) + 1) * (t - a) / (b - a) :=
      (Nat.le_floor_iff (by positivity)).1 hn_le
    have hsc : ((n : ℝ) + 1) * (t - a) / (b - a) / ((n : ℝ) + 1) * (b - a) = t - a := by
      field_simp [hba.ne', hn1.ne']
    have hmul : (n : ℝ) / ((n : ℝ) + 1) * (b - a) ≤ t - a :=
      (by gcongr : (n : ℝ) / ((n : ℝ) + 1) * (b - a) ≤ _).trans_eq hsc
    exact ⟨by linarith, htb⟩
  · rintro ⟨hleft, htb⟩
    have h1 : a ≤ a + (n : ℝ) / ((n : ℝ) + 1) * (b - a) := le_add_of_nonneg_right (by positivity)
    have hfl_low : (n : ℝ) ≤ ((n : ℝ) + 1) * (t - a) / (b - a) :=
      (show (n : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) / ((n : ℝ) + 1) * (b - a)) / (b - a) by
        field_simp [hba.ne', hn1.ne']).trans_le (by gcongr; linarith)
    exact ⟨⟨h1.trans hleft, htb⟩, min_eq_left (Nat.le_floor hfl_low)⟩

private theorem map_uniformGridCellIdx_cond_volume_Icc {a b : ℝ} (hab : a < b) (n : ℕ) :
    (ProbabilityTheory.cond volume (Set.Icc a b)).map (uniformGridCellIdx a b n) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin (n + 1))) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply (measurable_uniformGridCellIdx a b n) .of_discrete,
    ProbabilityTheory.cond_apply measurableSet_Icc, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton' MeasurableSet.of_discrete, ENNReal.div_eq_inv_mul, mul_one,
    Fintype.card_fin]
  have hvol_piece : volume (Set.Icc a b ∩ uniformGridCellIdx a b n ⁻¹' {k}) =
      ENNReal.ofReal ((b - a) / ((n : ℝ) + 1)) := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk_lt | hk_eq
    · rw [uniformGridCellIdx_preimage_inter_Icc_lt hab n hk_lt, Real.volume_Ico]
      congr 1; simp only [uniformGridLeft, Nat.cast_add, Nat.cast_one]
      field_simp [hn1.ne']; ring
    · rw [uniformGridCellIdx_preimage_inter_Icc_eq hab n hk_eq, Real.volume_Icc]
      congr 1; simp only [uniformGridLeft]; field_simp [hn1.ne']; ring
  rw [hvol_piece, Real.volume_Icc, ENNReal.ofReal_div_of_pos hn1, ENNReal.div_eq_inv_mul,
    mul_left_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hba).ne' ENNReal.ofReal_ne_top,
    mul_one, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
    ENNReal.ofReal_one, ← Nat.cast_add_one]

private theorem map_uniformGridQuantize_cond_volume_Icc {a b : ℝ} (hab : a < b) (n : ℕ) :
    (ProbabilityTheory.cond volume (Set.Icc a b)).map (uniformGridQuantize a b n) =
      (TauCeti.Probability.empiricalMeasureOfFintype (uniformGridMidpoint a b n) : Measure ℝ) := by
  change (ProbabilityTheory.cond volume (Set.Icc a b)).map
      (uniformGridMidpoint a b n ∘ uniformGridCellIdx a b n) = _
  rw [← Measure.map_map measurable_from_top (measurable_uniformGridCellIdx a b n),
    map_uniformGridCellIdx_cond_volume_Icc hab n,
    TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]

private theorem abs_sub_uniformGridQuantize_le {a b : ℝ} (hab : a < b) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    |t - uniformGridQuantize a b n t| ≤ (b - a) / (2 * ((n : ℝ) + 1)) := by
  set k : Fin (n + 1) := uniformGridCellIdx a b n t
  have hk_mem : t ∈ Set.Icc a b ∩ uniformGridCellIdx a b n ⁻¹' {k} := ⟨ht, rfl⟩
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcell : uniformGridLeft a b n k ≤ t ∧ t ≤ uniformGridLeft a b n ((k : ℕ) + 1) := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk_lt | hk_eq
    · rw [uniformGridCellIdx_preimage_inter_Icc_lt hab n hk_lt] at hk_mem
      exact ⟨hk_mem.1, hk_mem.2.le⟩
    · rw [uniformGridCellIdx_preimage_inter_Icc_eq hab n hk_eq] at hk_mem
      have hleft : uniformGridLeft a b n k = uniformGridLeft a b n n := by rw [hk_eq]
      have hright : uniformGridLeft a b n ((k : ℕ) + 1) = b := by
        simp only [uniformGridLeft, hk_eq, Nat.cast_add, Nat.cast_one]; field_simp [hn1]; ring
      exact ⟨hleft.symm ▸ hk_mem.1, hright.symm ▸ hk_mem.2⟩
  have hmid : uniformGridQuantize a b n t =
      (uniformGridLeft a b n k + uniformGridLeft a b n ((k : ℕ) + 1)) / 2 := by
    change uniformGridMidpoint a b n k = _
    rw [uniformGridMidpoint_def, uniformGridLeft, uniformGridLeft]; push_cast
    field_simp [hn1]; ring
  have hwidth : uniformGridLeft a b n ((k : ℕ) + 1) - uniformGridLeft a b n k =
      (b - a) / ((n : ℝ) + 1) := by
    simp only [uniformGridLeft, Nat.cast_add, Nat.cast_one]; field_simp [hn1]; ring
  have hhalf : (b - a) / (2 * ((n : ℝ) + 1)) = ((b - a) / ((n : ℝ) + 1)) / 2 := by
    field_simp [hn1]
  rw [hmid, abs_le]
  exact ⟨by linarith [hcell.1, hwidth, hhalf], by linarith [hcell.2, hwidth, hhalf]⟩

/-- **Quantitative $W_p$ midpoint-grid rate on `[a, b]`.** For `a < b` and every exponent
`p : ℝ≥0∞` (including `p = ∞`), the `p`-Wasserstein distance between normalized Lebesgue measure
on `[a, b]` and the `(n + 1)`-point uniform-grid midpoint empirical measure is at most
`(b - a) / (2 * (n + 1))`. -/
theorem wassersteinEDist_cond_volume_Icc_uniformGridMidpoint_le {a b : ℝ} (hab : a < b)
    (p : ℝ≥0∞) (n : ℕ) :
    TauCeti.wassersteinEDist p (ProbabilityTheory.cond volume (Set.Icc a b))
      (TauCeti.Probability.empiricalMeasureOfFintype (uniformGridMidpoint a b n) : Measure ℝ) ≤
      ENNReal.ofReal ((b - a) / (2 * ((n : ℝ) + 1))) := by
  let μ : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc a b)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_cond_volume_Icc hab
  have hT := measurable_uniformGridQuantize a b n
  rw [← map_uniformGridQuantize_cond_volume_Icc hab n]
  refine (TauCeti.wassersteinEDist_map_le measurable_edist hT.aemeasurable p).trans ?_
  have hdisp : AEStronglyMeasurable (fun t : ℝ ↦ edist t (uniformGridQuantize a b n t)) μ :=
    (measurable_edist.comp (measurable_id.prodMk hT)).aestronglyMeasurable
  have hae : ∀ᵐ t ∂μ, ‖edist t (uniformGridQuantize a b n t)‖ₑ ≤
      ‖ENNReal.ofReal ((b - a) / (2 * ((n : ℝ) + 1)))‖ₑ :=
    (ProbabilityTheory.ae_cond_mem measurableSet_Icc).mono fun t ht ↦ by
      rw [eNorm_eq_self, eNorm_eq_self, edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (abs_sub_uniformGridQuantize_le hab n ht)
  refine (eLpNorm_mono_eNorm_ae hdisp hae).trans ?_
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero aestronglyMeasurable_const]; exact bot_le
  · rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
      mul_one, eNorm_eq_self]

/-- Quantitative distance bound in `TauCeti.WassersteinSpace p ℝ` (`[Fact (1 ≤ p)]`, including
`p = ∞`) between the uniform-grid midpoint empirical measure and normalized Lebesgue measure on
`[a, b]`. -/
theorem dist_empiricalMeasure_uniformGridMidpoint_le {a b : ℝ} (hab : a < b)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    dist
      (TauCeti.WassersteinSpace.mk
        (TauCeti.Probability.empiricalMeasureOfFintype (uniformGridMidpoint a b n))
        (hasFiniteMoment_empiricalMeasureOfFintype p (uniformGridMidpoint a b n)))
      (TauCeti.WassersteinSpace.mk (condVolumeIccProba hab)
        (hasFiniteMoment_cond_volume_Icc hab p)) ≤
      (b - a) / (2 * ((n : ℝ) + 1)) := by
  have hcoe₁ : ((TauCeti.WassersteinSpace.mk (condVolumeIccProba hab)
        (hasFiniteMoment_cond_volume_Icc hab p) : ProbabilityMeasure ℝ) : Measure ℝ) =
      ProbabilityTheory.cond volume (Set.Icc a b) :=
    (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
      (condVolumeIccProba_toMeasure hab)
  have hcoe₂ : ((TauCeti.WassersteinSpace.mk (TauCeti.Probability.empiricalMeasureOfFintype
        (uniformGridMidpoint a b n)) (hasFiniteMoment_empiricalMeasureOfFintype p
        (uniformGridMidpoint a b n)) : ProbabilityMeasure ℝ) : Measure ℝ) =
      (TauCeti.Probability.empiricalMeasureOfFintype (uniformGridMidpoint a b n) : Measure ℝ) :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  rw [dist_comm, TauCeti.WassersteinSpace.dist_def, hcoe₁, hcoe₂]
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (sub_pos.2 hab).le (by positivity))
    (wassersteinEDist_cond_volume_Icc_uniformGridMidpoint_le hab p n)

/-- **Uniform-grid midpoint convergence in `TauCeti.WassersteinSpace p ℝ`.** For `a < b` and any
`[Fact (1 ≤ p)]` (including `p = ∞`), `empiricalMeasureOfFintype (uniformGridMidpoint a b n)`
converges in `TauCeti.WassersteinSpace p ℝ` to normalized Lebesgue measure
`condVolumeIccProba hab`. -/
theorem tendsto_empiricalMeasure_uniformGridMidpoint_wassersteinSpace {a b : ℝ} (hab : a < b)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Tendsto
      (fun n ↦ TauCeti.WassersteinSpace.mk
        (TauCeti.Probability.empiricalMeasureOfFintype (uniformGridMidpoint a b n))
        (hasFiniteMoment_empiricalMeasureOfFintype p (uniformGridMidpoint a b n)))
      atTop
      (𝓝 (TauCeti.WassersteinSpace.mk (condVolumeIccProba hab)
        (hasFiniteMoment_cond_volume_Icc hab p))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop two_pos
  exact squeeze_zero (fun _ ↦ dist_nonneg) (dist_empiricalMeasure_uniformGridMidpoint_le hab p)
    (by simpa using tendsto_const_nhds.div_atTop hden)

/-- **Weak convergence of uniform-grid midpoint empirical measures.** For `a < b`,
`empiricalMeasureOfFintype (uniformGridMidpoint a b n)` converges weakly in `ProbabilityMeasure ℝ`
to normalized Lebesgue measure `condVolumeIccProba hab`. -/
theorem tendsto_empiricalMeasure_uniformGridMidpoint_probabilityMeasure {a b : ℝ} (hab : a < b) :
    Tendsto (fun n ↦ TauCeti.Probability.empiricalMeasureOfFintype (uniformGridMidpoint a b n))
      atTop (𝓝 (condVolumeIccProba hab)) := by
  have hcont :=
    (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure (X := ℝ) (p := 1)).tendsto
      (TauCeti.WassersteinSpace.mk (condVolumeIccProba hab)
        (hasFiniteMoment_cond_volume_Icc hab 1))
  have hcomp := hcont.comp (tendsto_empiricalMeasure_uniformGridMidpoint_wassersteinSpace hab 1)
  have hcoe : (TauCeti.WassersteinSpace.mk (condVolumeIccProba hab)
      (hasFiniteMoment_cond_volume_Icc hab 1) : ProbabilityMeasure ℝ) = condVolumeIccProba hab :=
    TauCeti.WassersteinSpace.coe_mk _ _
  rw [hcoe] at hcomp
  exact hcomp.congr fun n ↦ TauCeti.WassersteinSpace.coe_mk _ _

end UniformGridMidpoint

/-! ### 4. Non-vacuity and sharpness witnesses on $\mathbb{R}$ -/

section Witnesses

private theorem integral_sq_cond_volume_Icc_negOne_one :
    ∫ x : ℝ, x ^ 2 ∂ProbabilityTheory.cond volume (Set.Icc (-1 : ℝ) 1) = 1 / 3 := by
  rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc,
    show (ENNReal.ofReal (1 - (-1 : ℝ)))⁻¹.toReal = 1 / 2 by norm_num, smul_eq_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_pow]
  norm_num

private theorem integral_prod_sq_add_sq_cond_volume_Icc_negOne_one :
    ∫ z : ℝ × ℝ, (z.1 ^ 2 + z.2 ^ 2)
      ∂((ProbabilityTheory.cond volume (Set.Icc (-1 : ℝ) 1)).prod
        (ProbabilityTheory.cond volume (Set.Icc (-1 : ℝ) 1))) = 2 / 3 := by
  let μ : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (-1 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_cond_volume_Icc (by norm_num)
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa only [dist_zero_right, Real.norm_eq_abs, Real.rpow_two, sq_abs] using
      integrable_dist_rpow_of_hasFiniteMoment (hasFiniteMoment_cond_volume_Icc (by norm_num) 2)
        zero_le_two (by simp) (0 : ℝ)
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) (μ.prod μ) :=
    (hint_sq.comp_fst μ).add (hint_sq.comp_snd μ)
  rw [integral_prod _ hint_prod]
  have hinner (x : ℝ) : ∫ y : ℝ, (x ^ 2 + y ^ 2) ∂μ = x ^ 2 + 1 / 3 := by
    rw [integral_add (integrable_const _) hint_sq, integral_const, probReal_univ, smul_eq_mul,
      one_mul, integral_sq_cond_volume_Icc_negOne_one]
  simp_rw [hinner]
  rw [integral_add hint_sq (integrable_const _), integral_sq_cond_volume_Icc_negOne_one,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  norm_num

/-- **Active positive witness on `ℝ` and `ℝ × ℝ`.** On `[-1, 1]`, the uniform-grid midpoint
measures `empiricalMeasureOfFintype (uniformGridMidpoint (-1) 1 n)` satisfy the explicit rate
`dist ≤ (n + 1)⁻¹` in `TauCeti.WassersteinSpace 2 ℝ`, converge in `W₂` and weakly to normalized
Lebesgue measure on `[-1, 1]`, and the product integrals of `(x, y) ↦ x² + y²` converge to
`2 / 3`. -/
theorem exists_uniformGridMidpoint_negOne_one_witness :
    let hab : (-1 : ℝ) < 1 := by norm_num
    let μ : TauCeti.WassersteinSpace 2 ℝ :=
      TauCeti.WassersteinSpace.mk (condVolumeIccProba hab) (hasFiniteMoment_cond_volume_Icc hab 2)
    let μs : ℕ → TauCeti.WassersteinSpace 2 ℝ := fun n ↦ TauCeti.WassersteinSpace.mk
      (TauCeti.Probability.empiricalMeasureOfFintype (uniformGridMidpoint (-1) 1 n))
      (hasFiniteMoment_empiricalMeasureOfFintype 2 (uniformGridMidpoint (-1) 1 n))
    (∀ n, dist (μs n) μ ≤ ((n : ℝ) + 1)⁻¹) ∧
    Tendsto μs atTop (𝓝 μ) ∧
    Tendsto (fun n ↦ (μs n : ProbabilityMeasure ℝ)) atTop (𝓝 (μ : ProbabilityMeasure ℝ)) ∧
    Tendsto (fun n ↦ ∫ z : ℝ × ℝ, (z.1 ^ 2 + z.2 ^ 2)
        ∂(((μs n : ProbabilityMeasure ℝ) : Measure ℝ).prod
          ((μs n : ProbabilityMeasure ℝ) : Measure ℝ)))
      atTop (𝓝 (2 / 3)) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  let μ : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk (condVolumeIccProba hab) (hasFiniteMoment_cond_volume_Icc hab 2)
  let μs : ℕ → TauCeti.WassersteinSpace 2 ℝ := fun n ↦ TauCeti.WassersteinSpace.mk
    (TauCeti.Probability.empiricalMeasureOfFintype (uniformGridMidpoint (-1) 1 n))
    (hasFiniteMoment_empiricalMeasureOfFintype 2 (uniformGridMidpoint (-1) 1 n))
  have hrate (n : ℕ) : dist (μs n) μ ≤ ((n : ℝ) + 1)⁻¹ :=
    (dist_empiricalMeasure_uniformGridMidpoint_le hab 2 n).trans_eq (by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]; ring)
  have hW2 : Tendsto μs atTop (𝓝 μ) :=
    tendsto_empiricalMeasure_uniformGridMidpoint_wassersteinSpace hab 2
  have hweak : Tendsto (fun n ↦ (μs n : ProbabilityMeasure ℝ)) atTop
      (𝓝 (μ : ProbabilityMeasure ℝ)) := by
    have h := tendsto_empiricalMeasure_uniformGridMidpoint_probabilityMeasure hab
    have h2 : (μ : ProbabilityMeasure ℝ) = condVolumeIccProba hab :=
      TauCeti.WassersteinSpace.coe_mk _ _
    rw [h2]
    exact h.congr fun n ↦ (TauCeti.WassersteinSpace.coe_mk _ _).symm
  have hprod : Tendsto (fun n ↦ ∫ z : ℝ × ℝ, (z.1 ^ 2 + z.2 ^ 2)
        ∂(((μs n : ProbabilityMeasure ℝ) : Measure ℝ).prod
          ((μs n : ProbabilityMeasure ℝ) : Measure ℝ))) atTop (𝓝 (2 / 3)) := by
    have hlim := tendsto_integral_prod_of_tendsto_wassersteinSpace ENNReal.ofNat_ne_top hW2 hW2
      (0 : ℝ) (0 : ℝ) (C := 1) (f := fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) (by fun_prop)
      fun x y ↦ by
        simp only [dist_zero_right, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two,
          sq_abs, one_mul]
        rw [abs_of_nonneg (by positivity)]; linarith
    have hcoe_μ : ((μ : ProbabilityMeasure ℝ) : Measure ℝ) =
        ProbabilityTheory.cond volume (Set.Icc (-1 : ℝ) 1) :=
      (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
        (condVolumeIccProba_toMeasure hab)
    rwa [hcoe_μ, integral_prod_sq_add_sq_cond_volume_Icc_negOne_one] at hlim
  exact ⟨hrate, hW2, hweak, hprod⟩

private theorem two_inv_add_two_inv : ((2 : ℝ≥0∞)⁻¹) + ((2 : ℝ≥0∞)⁻¹) = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

/-- The symmetric two-point Bernoulli measure `(1/2) δ₀ + (1/2) δ₁` on `ℝ`. -/
def halfZeroOneProba : ProbabilityMeasure ℝ :=
  ⟨(2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ),
    ⟨by simp [two_inv_add_two_inv]⟩⟩

/-- Definitional equation for `MeasureTheory.halfZeroOneProba`. -/
theorem halfZeroOneProba_def : halfZeroOneProba =
    ⟨(2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ),
      ⟨by simp [two_inv_add_two_inv]⟩⟩ := rfl

/-- Underlying measure of `MeasureTheory.halfZeroOneProba`. -/
@[simp, grind =]
theorem halfZeroOneProba_toMeasure : (halfZeroOneProba : Measure ℝ) =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : ℝ) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ) := rfl

/-- `MeasureTheory.halfZeroOneProba` has finite `∞`-moment. -/
theorem hasFiniteMoment_top_halfZeroOneProba :
    TauCeti.HasFiniteMoment ∞ (halfZeroOneProba : Measure ℝ) := by
  rw [halfZeroOneProba_toMeasure]
  let _ : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : ℝ)) := Measure.smul_finite _ (by simp)
  exact ((TauCeti.hasFiniteMoment_dirac ∞ (0 : ℝ)).smul_measure (by simp)).add_measure
    ((TauCeti.hasFiniteMoment_dirac ∞ (1 : ℝ)).smul_measure (by simp))

private theorem halfZeroOne_half_le_empirical_set {y : ℕ → ℝ} {m : ℕ} {π : Measure (ℝ × ℝ)}
    (hπ : TauCeti.IsCoupling π (TauCeti.Probability.empiricalMeasure y (2 * m) : Measure ℝ)
      (halfZeroOneProba : Measure ℝ))
    (hae : ∀ᵐ z ∂π, edist z.1 z.2 < (2 : ℝ≥0∞)⁻¹) (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (ha_mem : (halfZeroOneProba : Measure ℝ) {a} = (2 : ℝ≥0∞)⁻¹)
    (hmap : ∀ x : ℝ, dist x a < (2 : ℝ)⁻¹ → x ∈ S) :
    (2 : ℝ≥0∞)⁻¹ ≤ (TauCeti.Probability.empiricalMeasure y (2 * m) : Measure ℝ) S := by
  have hhalf_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hmono : π (Set.univ ×ˢ ({a} : Set ℝ)) ≤ π (S ×ˢ Set.univ) := by
    refine measure_mono_ae (hae.mono fun z hz ↦ ?_)
    rintro ⟨_, hza⟩; rw [Set.mem_singleton_iff] at hza
    rw [hza, edist_dist, hhalf_eq, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hz
    exact ⟨hmap z.1 hz, trivial⟩
  rwa [hπ.measure_univ_prod (measurableSet_singleton a), ha_mem, hπ.measure_prod_univ hS] at hmono

/-- **Even-index $W_\infty$ lower bound for `halfZeroOneProba`.** For any sequence `y : ℕ → ℝ`
and every `m : ℕ`, `empiricalMeasure y (2 * m)` has weights in multiples of `(2 * m + 1)⁻¹`,
so its `W_∞`-distance to `(1/2) δ₀ + (1/2) δ₁` is at least `1 / 2`. -/
theorem half_le_wassersteinEDist_top_empiricalMeasure_even (y : ℕ → ℝ) (m : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ≤ TauCeti.wassersteinEDist ∞
      (TauCeti.Probability.empiricalMeasure y (2 * m) : Measure ℝ)
      (halfZeroOneProba : Measure ℝ) := by
  by_contra hlt
  obtain ⟨π, hπ, hπnorm⟩ := TauCeti.wassersteinEDist_lt_iff.1 (not_le.1 hlt)
  have hprob_π : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hae : ∀ᵐ z ∂π, edist z.1 z.2 < (2 : ℝ≥0∞)⁻¹ :=
    (ae_le_eLpNormEssSup (f := fun z : ℝ × ℝ ↦ edist z.1 z.2) (μ := π)).mono fun _ hz ↦
      hz.trans_lt (eLpNorm_exponent_top (measurable_edist (α := ℝ)).aestronglyMeasurable ▸ hπnorm)
  have h0_le : (2 : ℝ≥0∞)⁻¹ ≤
      (TauCeti.Probability.empiricalMeasure y (2 * m) : Measure ℝ) (Set.Iio (2⁻¹ : ℝ)) :=
    halfZeroOne_half_le_empirical_set hπ hae 0 measurableSet_Iio
      (by simp [halfZeroOneProba_toMeasure]) fun x hx ↦ by
        rw [Real.dist_eq, sub_zero] at hx; exact (abs_lt.1 hx).2
  have h1_le : (2 : ℝ≥0∞)⁻¹ ≤
      (TauCeti.Probability.empiricalMeasure y (2 * m) : Measure ℝ) (Set.Ioi (2⁻¹ : ℝ)) :=
    halfZeroOne_half_le_empirical_set hπ hae 1 measurableSet_Ioi
      (by simp [halfZeroOneProba_toMeasure]) fun x hx ↦ by
        rw [Real.dist_eq] at hx; simp only [Set.mem_Ioi]; linarith [(abs_lt.1 hx).1]
  have hdisj : Disjoint (Set.Iio (2⁻¹ : ℝ)) (Set.Ioi (2⁻¹ : ℝ)) :=
    Set.disjoint_iff.2 fun _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2
  have hsum_le : (TauCeti.Probability.empiricalMeasure y (2 * m) : Measure ℝ) (Set.Iio (2⁻¹ : ℝ)) +
      (TauCeti.Probability.empiricalMeasure y (2 * m) : Measure ℝ) (Set.Ioi (2⁻¹ : ℝ)) ≤
      (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
    rw [← measure_union hdisj measurableSet_Ioi, two_inv_add_two_inv]
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  have h0_eq : (TauCeti.Probability.empiricalMeasure y (2 * m) : Measure ℝ) (Set.Iio (2⁻¹ : ℝ)) =
      (2 : ℝ≥0∞)⁻¹ := by
    refine le_antisymm ?_ h0_le
    by_contra hgt
    exact (ENNReal.add_lt_add_of_lt_of_le (by simp) (not_le.1 hgt) h1_le).not_ge hsum_le
  rw [TauCeti.Probability.empiricalMeasure_apply measurableSet_Iio] at h0_eq
  let k : ℕ := ∑ i ∈ Finset.range (2 * m + 1), if y i < (2⁻¹ : ℝ) then 1 else 0
  have hsum_k : ∑ i ∈ Finset.range (2 * m + 1),
      (Set.Iio (2⁻¹ : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (y i) = (k : ℝ≥0∞) := by
    simp only [k, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : y i < (2⁻¹ : ℝ)
    · rw [Set.indicator_of_mem hi, Pi.one_apply]; simp [hi]
    · rw [Set.indicator_of_notMem hi]; simp [hi]
  rw [hsum_k] at h0_eq
  have hmul := congrArg (fun z : ℝ≥0∞ ↦ (2 : ℝ≥0∞) * (((2 * m + 1 : ℕ) : ℝ≥0∞) * z)) h0_eq
  have hleft : (2 : ℝ≥0∞) * (((2 * m + 1 : ℕ) : ℝ≥0∞) *
      (((2 * m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞))) = ((2 * k : ℕ) : ℝ≥0∞) := by
    rw [← mul_assoc _ _ (k : ℝ≥0∞),
      ENNReal.mul_inv_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul, Nat.cast_mul,
      Nat.cast_ofNat]
  have hright :
      (2 : ℝ≥0∞) * (((2 * m + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) = ((2 * m + 1 : ℕ) : ℝ≥0∞) := by
    rw [mul_left_comm, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  rw [hleft, hright] at hmul
  have hnat : 2 * k = 2 * m + 1 := Nat.cast_injective hmul
  omega

/-- **Sharpness of `p ≠ ∞` in `exists_seq_tendsto_wassersteinEDist_empiricalMeasure`.** For
`halfZeroOneProba = (1/2) δ₀ + (1/2) δ₁`, no deterministic sequence `y : ℕ → ℝ` satisfies
`W_∞(empiricalMeasure y n, halfZeroOneProba) → 0`. -/
theorem not_tendsto_wassersteinEDist_top_empiricalMeasure_halfZeroOne (y : ℕ → ℝ) :
    ¬ Tendsto (fun n ↦ TauCeti.wassersteinEDist ∞
        (TauCeti.Probability.empiricalMeasure y n : Measure ℝ) (halfZeroOneProba : Measure ℝ))
      atTop (𝓝 0) := by
  intro hlim
  have hhalf : (2 : ℝ≥0∞)⁻¹ ≤ (0 : ℝ≥0∞) :=
    ge_of_tendsto (hlim.comp (tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ by omega⟩))
      (Eventually.of_forall fun m ↦ half_le_wassersteinEDist_top_empiricalMeasure_even y m)
  simp at hhalf

/-- **Sharpness of `p ≠ ∞` in `exists_empiricalMeasure_tendsto_wassersteinSpace`.** On `ℝ`,
`halfZeroOneProba` lies in `TauCeti.WassersteinSpace ∞ ℝ`, yet no sequence `y : ℕ → ℝ` has
`empiricalMeasure y n → halfZeroOneProba` in `TauCeti.WassersteinSpace ∞ ℝ`. -/
theorem not_tendsto_wassersteinSpace_top_empiricalMeasure_halfZeroOne (y : ℕ → ℝ) :
    ¬ Tendsto (fun n ↦ TauCeti.WassersteinSpace.mk (TauCeti.Probability.empiricalMeasure y n)
        (hasFiniteMoment_empiricalMeasure ∞ y n))
      atTop
      (𝓝 (TauCeti.WassersteinSpace.mk halfZeroOneProba hasFiniteMoment_top_halfZeroOneProba)) := by
  intro hlim
  rw [tendsto_iff_edist_tendsto_0] at hlim
  simp only [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.coe_mk] at hlim
  exact not_tendsto_wassersteinEDist_top_empiricalMeasure_halfZeroOne y hlim

/-- **Fixed-support $W_\infty$ lower bound against normalized Lebesgue measure on `[0, 1]`.**
Every measure `ν` supported on a nonempty finite set `s : Finset ℝ` lies at
`W_∞`-distance at least `(2 * s.card)⁻¹` from `ProbabilityTheory.cond volume (Set.Icc 0 1)`. -/
theorem one_div_two_mul_card_le_wassersteinEDist_top_cond_volume_Icc_zero_one
    {s : Finset ℝ} (hs : s.Nonempty) {ν : Measure ℝ}
    (hν : ν ((s : Set ℝ)ᶜ) = 0) :
    (2 * (s.card : ℝ≥0∞))⁻¹ ≤
      TauCeti.wassersteinEDist ∞ (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)) ν := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_cond_volume_Icc zero_lt_one
  by_contra hlt
  obtain ⟨π, hπ, hπnorm⟩ := TauCeti.wassersteinEDist_lt_iff.1 (not_le.1 hlt)
  have hprob_π : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨ε, _, hπ_lt, hε_lt⟩ := ENNReal.lt_iff_exists_real_btwn.1 hπnorm
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.1 (lt_of_le_of_lt bot_le hπ_lt)
  have hsc_pos : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hε_real_lt : ε < (2 * (s.card : ℝ))⁻¹ := by
    rw [show (2 * (s.card : ℝ≥0∞))⁻¹ = ENNReal.ofReal ((2 * (s.card : ℝ))⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]] at hε_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hε_lt
  have hae_dist : ∀ᵐ z ∂π, edist z.1 z.2 < ENNReal.ofReal ε :=
    (ae_le_eLpNormEssSup (f := fun z : ℝ × ℝ ↦ edist z.1 z.2) (μ := π)).mono fun _ hz ↦
      hz.trans_lt (eLpNorm_exponent_top (measurable_edist (α := ℝ)).aestronglyMeasurable ▸ hπ_lt)
  let U : Set ℝ := ⋃ x ∈ s, Metric.ball x ε
  have hU_meas : MeasurableSet U := Finset.measurableSet_biUnion s fun _ _ ↦ measurableSet_ball
  have hae_fst : ∀ᵐ z ∂π, z.1 ∈ U := by
    filter_upwards [hae_dist, hπ.measurePreserving_snd.quasiMeasurePreserving.ae (mem_ae_iff.2 hν)]
      with z hzd hzs
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε_pos] at hzd
    exact Set.mem_biUnion hzs (Metric.mem_ball.2 hzd)
  have hμU : ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) U = 1 := by
    rw [← hπ.measure_prod_univ hU_meas, ← prob_compl_eq_zero_iff (hU_meas.prod MeasurableSet.univ),
      ← mem_ae_iff]
    exact hae_fst.mono fun z hz ↦ by simp [hz]
  have hvol_U_le : ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) U ≤ volume U := by
    rw [ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, inv_one, one_mul]
    exact measure_mono Set.inter_subset_right
  have hvol_U_lt : volume U < 1 := by
    calc volume U ≤ ∑ x ∈ s, volume (Metric.ball x ε) := measure_biUnion_finset_le s _
      _ = ENNReal.ofReal ((s.card : ℝ) * (2 * ε)) := by
          simp_rw [Real.volume_ball]; rw [Finset.sum_const, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ < 1 := by
          rw [← ENNReal.ofReal_one]; refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 ?_
          calc (s.card : ℝ) * (2 * ε) < (s.card : ℝ) * (2 * (2 * (s.card : ℝ))⁻¹) := by gcongr
            _ = 1 := by field_simp [hsc_pos.ne']
  exact (hμU.symm.trans_le hvol_U_le).not_gt hvol_U_lt

/-- **Separation between finite-$p$ and $W_\infty$ empirical convergence on `[0, 1]`.** The
empirical measures `μs n = empiricalMeasureOfFintype (fun k : Fin (n + 1) ↦ if k = 0 then 1 else 0)`
are supported on `[0, 1]` and converge to `δ₀` in `TauCeti.WassersteinSpace p ℝ` for every
`1 ≤ p < ∞`, whereas their `W_∞`-distance to `δ₀` equals `1` for every `n`. -/
theorem exists_tendsto_wassersteinSpace_lt_top_not_tendsto_top_unitInterval :
    ∃ μs : ℕ → ProbabilityMeasure ℝ,
      (∀ n, (μs n : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
        ∃ hmom : ∀ n, TauCeti.HasFiniteMoment p (μs n : Measure ℝ),
          Tendsto (fun n ↦ TauCeti.WassersteinSpace.mk (μs n) (hmom n)) atTop
            (𝓝 (TauCeti.WassersteinSpace.mk (diracProba (0 : ℝ))
              (by simpa only [diracProba, ProbabilityMeasure.coe_mk] using
                TauCeti.hasFiniteMoment_dirac p (0 : ℝ))))) ∧
      (∀ n, TauCeti.wassersteinEDist ∞ (μs n : Measure ℝ) (Measure.dirac (0 : ℝ)) = 1) := by
  let x : ∀ n : ℕ, Fin (n + 1) → ℝ := fun _ k ↦ if k = 0 then (1 : ℝ) else 0
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ TauCeti.Probability.empiricalMeasureOfFintype (x n)
  have hsupp (n : ℕ) : (μs n : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    change (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure ℝ)
        (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Icc.compl,
      Finset.sum_eq_zero fun i _ ↦ Set.indicator_of_notMem (by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, x]
        split_ifs <;> norm_num) _, mul_zero]
  refine ⟨μs, hsupp, fun p _ hp ↦ ⟨fun n ↦ hasFiniteMoment_empiricalMeasureOfFintype p (x n), ?_⟩,
    fun n ↦ ?_⟩
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hpos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    rw [tendsto_iff_edist_tendsto_0]
    have hdist (n : ℕ) : edist (TauCeti.WassersteinSpace.mk (μs n)
          (hasFiniteMoment_empiricalMeasureOfFintype p (x n)))
        (TauCeti.WassersteinSpace.mk (diracProba (0 : ℝ)) (by
          simpa only [diracProba, ProbabilityMeasure.coe_mk] using
            TauCeti.hasFiniteMoment_dirac p (0 : ℝ))) =
          (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ (1 / p.toReal) := by
      have hdir : ((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac 0 := rfl
      rw [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.coe_mk,
        TauCeti.WassersteinSpace.coe_mk, hdir,
        TauCeti.wassersteinEDist_dirac_right measurable_edist]
      have hpow : eLpNorm (fun y : ℝ ↦ edist y 0) p (μs n : Measure ℝ) ^ p.toReal =
          ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        change (eLpNorm (fun y : ℝ ↦ edist y 0) p
          (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure ℝ)) ^ p.toReal = _
        rw [TauCeti.eLpNorm_rpow_eq_lintegral hp0 hp measurable_edist_left.aemeasurable,
          TauCeti.Probability.lintegral_empiricalMeasureOfFintype
            (measurable_edist_left.pow_const _), Fintype.card_fin,
          Finset.sum_eq_single (0 : Fin (n + 1))
            (fun b _ hb ↦ by simp [x, hb, ENNReal.zero_rpow_of_pos hpos])
            (fun h0 ↦ False.elim (h0 (Finset.mem_univ 0)))]
        simp [x]
      rw [← hpow, ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one]
    simp_rw [hdist]
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have heq (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _)
          zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]
      simp_rw [heq]
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.2 hpos)] using
      (ENNReal.continuous_rpow_const (y := 1 / p.toReal).tendsto 0).comp hinv
  · rw [TauCeti.wassersteinEDist_dirac_right measurable_edist,
      eLpNorm_exponent_top measurable_edist_left.aestronglyMeasurable]
    refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound ((ae_iff.2 (hsupp n)).mono fun y hy ↦ by
      rw [eNorm_eq_self, edist_dist, Real.dist_eq, sub_zero]
      exact ENNReal.ofReal_le_one.2 (abs_le.2 ⟨by linarith [hy.1], hy.2⟩))) ?_
    by_contra hlt
    have hae : ∀ᵐ y ∂(μs n : Measure ℝ), edist y 0 < 1 :=
      (ae_le_eLpNormEssSup (f := fun y : ℝ ↦ edist y 0) (μ := (μs n : Measure ℝ))).mono
        fun _ hy ↦ hy.trans_lt (not_le.1 hlt)
    have hzero : (TauCeti.Probability.empiricalMeasureOfFintype (x n) : Measure ℝ) {1} = 0 :=
      measure_mono_null (fun y hy ↦ by rw [Set.mem_singleton_iff] at hy; simp [hy]) (ae_iff.1 hae)
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton 1),
      Fintype.card_fin] at hzero
    have hpos_sum : (0 : ℝ≥0∞) < ∑ i : Fin (n + 1),
        ({1} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (x n i) :=
      lt_of_lt_of_le zero_lt_one ((Finset.single_le_sum (fun _ _ ↦ zero_le)
        (Finset.mem_univ (0 : Fin (n + 1)))).trans_eq' (by
          rw [Set.indicator_of_mem (by simp [x]), Pi.one_apply]))
    exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      hpos_sum.ne').ne' hzero

end Witnesses

end MeasureTheory
