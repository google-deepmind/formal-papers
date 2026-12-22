module

public import PaperLib.Probability.Permuton.Basic
public import PaperLib.Probability.Permuton.BrownianSeparable
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Wasserstein-1 Geometry of Permutons and Block-Gluing Contraction

This module equips the space of permutons `ProbabilityTheory.Permuton` with the `1`-Wasserstein
metric `Permuton.wassersteinDist` via `TauCeti.WassersteinSpace 1 (ℝ × ℝ)`, identifies it with
the closed compact Polish subspace `Permuton.w1Subspace` of `TauCeti.WassersteinSpace 1 (ℝ × ℝ)`
via `Permuton.homeomorphW1Subspace`, and constructs the block-gluing operator `Permuton.blockGlue`
($\mu \otimes_{(u, s)} \nu$) together with its randomized distributional operator
`Permuton.blockGlueLaw p`, proving that `blockGlueLaw p` is a `(2 / 3)`-contraction in `W₁` with
a unique fixed point.

## Main declarations

* `ProbabilityTheory.Permuton.hasFiniteMoment`,
  `ProbabilityTheory.Permuton.toWassersteinSpace`, `ProbabilityTheory.Permuton.w1Subspace`,
  `ProbabilityTheory.Permuton.wassersteinDist`,
  `ProbabilityTheory.Permuton.homeomorphW1Subspace`,
  `ProbabilityTheory.Permuton.tendsto_iff_tendsto_wassersteinDist`,
  `ProbabilityTheory.Permuton.instPolishSpace`, `ProbabilityTheory.Permuton.instBorelSpace`:
  Wasserstein-1 metrization of `Permuton`, equivalence with weak convergence, Polishness, and
  Borel σ-algebra.
* `ProbabilityTheory.smul_map_unitUniformMeasure_affine`: scaled affine pushforward identity for
  `unitUniformMeasure`.
* `ProbabilityTheory.Permuton.blockGlue`, `ProbabilityTheory.Permuton.wassersteinDist_blockGlue_le`,
  `ProbabilityTheory.Permuton.wassersteinDist_blockGlue_left_le`,
  `ProbabilityTheory.Permuton.continuous_blockGlue`, `ProbabilityTheory.Permuton.blockGlueLaw`,
  `ProbabilityTheory.Permuton.contractingWith_blockGlueLaw`,
  `ProbabilityTheory.Permuton.existsUnique_fixedPoint_blockGlueLaw`:
  block gluing of permutons, joint continuity, coupling bound, and `(2 / 3)`-contraction of the
  recursive separable permuton distributional operator.

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal unitInterval

namespace ProbabilityTheory

private lemma wassersteinEDist_le_one_of_ae_mem_Icc (μ ν : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ p ∂μ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist 1 μ ν ≤ 1 := by
  have hprod := TauCeti.isCoupling_prod μ ν
  refine (TauCeti.wassersteinEDist_le hprod 1).trans ?_
  have hae : ∀ᵐ z ∂(μ.prod ν), ‖edist z.1 z.2‖ₑ ≤ ‖(1 : ℝ≥0∞)‖ₑ := by
    filter_upwards [hprod.measurePreserving_fst.quasiMeasurePreserving.ae hμ,
      hprod.measurePreserving_snd.quasiMeasurePreserving.ae hν] with z hz1 hz2
    simp only [eNorm_eq_self, edist_dist]
    refine ENNReal.ofReal_le_one.mpr ?_
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    exact ⟨⟨by linarith [hz1.1.1, hz2.1.2], by linarith [hz1.1.2, hz2.1.1]⟩,
      ⟨by linarith [hz1.2.1, hz2.2.2], by linarith [hz1.2.2, hz2.2.1]⟩⟩
  calc eLpNorm (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist z.1 z.2) 1 (μ.prod ν)
      ≤ eLpNorm (fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ (1 : ℝ≥0∞)) 1 (μ.prod ν) :=
        eLpNorm_mono_eNorm_ae measurable_edist.aestronglyMeasurable hae
    _ = 1 := by
        rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero _)]; simp

private lemma ae_fst_eq_snd_diagonalCoupling (μ : Measure (ℝ × ℝ)) :
    (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1) =ᵐ[μ.diagonalCoupling] fun z ↦ z.2 := by
  rw [← μ.measurePreserving_diagonal.map_eq]
  exact (ae_map_iff (measurable_id.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_snd)).mpr (.of_forall fun _ ↦ rfl)

/-! ### 1. Wasserstein-1 Metric, Polish Space, and Borel Structure on `Permuton` -/

namespace Permuton

/-- Every permuton has finite `p`-th moment on `ℝ × ℝ` for every exponent `p : ℝ≥0∞`, since it is
almost surely supported on the compact unit square `[0, 1] × [0, 1]`. -/
theorem hasFiniteMoment (μ : Permuton) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p μ.toMeasure :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0, 0)
    (isCompact_Icc.prod isCompact_Icc).isBounded μ.ae_mem_Icc

/-- Embed a `Permuton` into the finite-first-moment Wasserstein space
`TauCeti.WassersteinSpace 1 (ℝ × ℝ)`. -/
def toWassersteinSpace (μ : Permuton) : TauCeti.WassersteinSpace 1 (ℝ × ℝ) :=
  TauCeti.WassersteinSpace.mk μ.toProbMeasure
    (by rw [toMeasure_toProbMeasure]; exact μ.hasFiniteMoment 1)

/-- Definitional unfolding of `Permuton.toWassersteinSpace`. -/
theorem toWassersteinSpace_def (μ : Permuton) :
    μ.toWassersteinSpace =
      TauCeti.WassersteinSpace.mk μ.toProbMeasure
        (by rw [toMeasure_toProbMeasure]; exact μ.hasFiniteMoment 1) := by
  rfl

@[simp]
theorem coe_toWassersteinSpace (μ : Permuton) :
    (μ.toWassersteinSpace : ProbabilityMeasure (ℝ × ℝ)) = μ.toProbMeasure := by
  rw [toWassersteinSpace_def, TauCeti.WassersteinSpace.coe_mk]

/-- `Permuton.toWassersteinSpace` is injective. -/
theorem toWassersteinSpace_injective : Function.Injective toWassersteinSpace := fun _ _ h ↦
  toProbMeasure_injective <| by
    have hcoe := congrArg TauCeti.WassersteinSpace.toProbabilityMeasure h
    simpa only [coe_toWassersteinSpace] using hcoe

/-- The closed subspace of `TauCeti.WassersteinSpace 1 (ℝ × ℝ)` consisting of permutons. -/
abbrev w1Subspace : Type :=
  {μ : TauCeti.WassersteinSpace 1 (ℝ × ℝ) //
    IsPermuton ((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ))}

/-- The permuton locus is closed in `TauCeti.WassersteinSpace 1 (ℝ × ℝ)`. -/
theorem isClosed_w1Subspace :
    IsClosed {μ : TauCeti.WassersteinSpace 1 (ℝ × ℝ) |
      IsPermuton ((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ))} := by
  have hclosed : IsClosed {π : ProbabilityMeasure (ℝ × ℝ) |
      TauCeti.IsCoupling π.toMeasure unitUniformProbMeasure.toMeasure
        unitUniformProbMeasure.toMeasure} :=
    TauCeti.isClosed_setOfPred_isCoupling unitUniformProbMeasure unitUniformProbMeasure
  have hpre : {μ : TauCeti.WassersteinSpace 1 (ℝ × ℝ) |
        IsPermuton ((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ))} =
      TauCeti.WassersteinSpace.toProbabilityMeasure ⁻¹'
        {π : ProbabilityMeasure (ℝ × ℝ) |
          TauCeti.IsCoupling π.toMeasure unitUniformProbMeasure.toMeasure
            unitUniformProbMeasure.toMeasure} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, isPermuton_def,
      toMeasure_unitUniformProbMeasure]
  rw [hpre]
  exact hclosed.preimage TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

/-- `Permuton.w1Subspace` is a complete metric space. -/
instance instCompleteSpaceW1Subspace : CompleteSpace w1Subspace :=
  isClosed_w1Subspace.completeSpace_coe

/-- `Permuton.w1Subspace` is separable. -/
instance instSeparableSpaceW1Subspace : TopologicalSpace.SeparableSpace w1Subspace := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  infer_instance

/-- `Permuton.w1Subspace` is a Polish space. -/
instance instPolishSpaceW1Subspace : PolishSpace w1Subspace := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  exact isClosed_w1Subspace.polishSpace

/-- `Permuton.w1Subspace` is a Borel space. -/
instance instBorelSpaceW1Subspace : BorelSpace w1Subspace := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  infer_instance

/-- `Permuton.w1Subspace` is nonempty, witnessed by `Permuton.id`. -/
instance instNonemptyW1Subspace : Nonempty w1Subspace :=
  ⟨⟨Permuton.id.toWassersteinSpace, by simp⟩⟩

/-- The `1`-Wasserstein distance between two permutons, induced by the supremum metric on
`ℝ × ℝ` via `TauCeti.WassersteinSpace 1 (ℝ × ℝ)`. -/
def wassersteinDist (μ ν : Permuton) : ℝ :=
  dist μ.toWassersteinSpace ν.toWassersteinSpace

/-- Definitional unfolding of `Permuton.wassersteinDist`. -/
theorem wassersteinDist_def (μ ν : Permuton) :
    μ.wassersteinDist ν = dist μ.toWassersteinSpace ν.toWassersteinSpace := by
  rfl

/-- Real-valued expression of `Permuton.wassersteinDist` via `TauCeti.wassersteinEDist 1`. -/
theorem wassersteinDist_eq_toReal_wassersteinEDist (μ ν : Permuton) :
    μ.wassersteinDist ν = (TauCeti.wassersteinEDist 1 μ.toMeasure ν.toMeasure).toReal := by
  rw [wassersteinDist_def, TauCeti.WassersteinSpace.dist_def, coe_toWassersteinSpace,
    coe_toWassersteinSpace, toMeasure_toProbMeasure, toMeasure_toProbMeasure]

/-- Extended `1`-Wasserstein distance between any two permutons is at most `1`. -/
theorem wassersteinEDist_le_one (μ ν : Permuton) :
    TauCeti.wassersteinEDist 1 μ.toMeasure ν.toMeasure ≤ 1 :=
  wassersteinEDist_le_one_of_ae_mem_Icc μ.toMeasure ν.toMeasure μ.ae_mem_Icc ν.ae_mem_Icc

/-- `Permuton.wassersteinDist` matches `TauCeti.wassersteinEDist 1` under `ENNReal.ofReal`. -/
theorem ofReal_wassersteinDist (μ ν : Permuton) :
    ENNReal.ofReal (μ.wassersteinDist ν) = TauCeti.wassersteinEDist 1 μ.toMeasure ν.toMeasure := by
  rw [wassersteinDist_eq_toReal_wassersteinEDist]
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (wassersteinEDist_le_one μ ν))

/-- `Permuton.wassersteinDist` is nonnegative. -/
theorem wassersteinDist_nonneg (μ ν : Permuton) : 0 ≤ μ.wassersteinDist ν :=
  dist_nonneg

/-- `Permuton.wassersteinDist` is bounded above by `1`. -/
theorem wassersteinDist_le_one (μ ν : Permuton) : μ.wassersteinDist ν ≤ 1 := by
  rw [wassersteinDist_eq_toReal_wassersteinEDist, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (wassersteinEDist_le_one μ ν)

/-- `Permuton.wassersteinDist` vanishes on the diagonal. -/
@[simp]
theorem wassersteinDist_self (μ : Permuton) : μ.wassersteinDist μ = 0 :=
  dist_self _

/-- `Permuton.wassersteinDist` is symmetric. -/
theorem wassersteinDist_comm (μ ν : Permuton) : μ.wassersteinDist ν = ν.wassersteinDist μ :=
  dist_comm _ _

/-- Triangle inequality for `Permuton.wassersteinDist`. -/
theorem wassersteinDist_triangle (μ ν ρ : Permuton) :
    μ.wassersteinDist ρ ≤ μ.wassersteinDist ν + ν.wassersteinDist ρ :=
  dist_triangle _ _ _

/-- `Permuton.wassersteinDist` separates permutons. -/
theorem wassersteinDist_eq_zero_iff (μ ν : Permuton) : μ.wassersteinDist ν = 0 ↔ μ = ν := by
  rw [wassersteinDist_def, dist_eq_zero, toWassersteinSpace_injective.eq_iff]

private def clampNormBounded : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ min (dist ((0 : ℝ), (0 : ℝ)) z) 1)
    ((continuous_const.dist continuous_id).min continuous_const)
    1 fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg zero_le_one)]
      exact min_le_right _ _

private lemma lintegral_edist_zero_eq_ofReal_integral_clamp (μ : Permuton) :
    ∫⁻ z : ℝ × ℝ, edist ((0 : ℝ), (0 : ℝ)) z ^ (1 : ℝ≥0∞).toReal ∂μ.toMeasure =
      ENNReal.ofReal (∫ z : ℝ × ℝ, clampNormBounded z ∂μ.toMeasure) := by
  have hae : (fun z : ℝ × ℝ ↦ dist ((0 : ℝ), (0 : ℝ)) z) =ᵐ[μ.toMeasure]
      fun z ↦ clampNormBounded z := by
    filter_upwards [μ.ae_mem_Icc] with z hz
    have hle : dist ((0 : ℝ), (0 : ℝ)) z ≤ 1 := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, zero_sub, zero_sub, abs_neg,
        abs_neg, abs_of_nonneg hz.1.1, abs_of_nonneg hz.2.1]
      exact ⟨hz.1.2, hz.2.2⟩
    exact (min_eq_left hle).symm
  have hint : Integrable (fun z : ℝ × ℝ ↦ clampNormBounded z) μ.toMeasure :=
    clampNormBounded.integrable _
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ le_min dist_nonneg zero_le_one)]
  refine lintegral_congr_ae (hae.mono fun z hz ↦ ?_)
  dsimp only at hz ⊢
  rw [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist, hz]

/-- Convergence of permutons in the weak topology is equivalent to convergence in
`TauCeti.WassersteinSpace 1 (ℝ × ℝ)`. -/
theorem tendsto_iff_tendsto_toWassersteinSpace {ι : Type*} {F : Filter ι}
    {μs : ι → Permuton} {μ : Permuton} :
    Tendsto μs F (𝓝 μ) ↔
      Tendsto (fun i ↦ (μs i).toWassersteinSpace) F (𝓝 μ.toWassersteinSpace) := by
  rw [TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
      ENNReal.one_ne_top ((0 : ℝ), (0 : ℝ)),
    isClosedEmbedding_toProbMeasure.isInducing.tendsto_nhds_iff]
  simp_rw [coe_toWassersteinSpace]
  constructor
  · intro hw
    refine ⟨hw, ?_⟩
    simp_rw [toMeasure_toProbMeasure, lintegral_edist_zero_eq_ofReal_integral_clamp]
    have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw) clampNormBounded
    simp only [Function.comp_apply, toMeasure_toProbMeasure] at hweak
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hweak
  · exact And.left

/-- Convergence of permutons in the weak topology is equivalent to convergence to `0` in
`Permuton.wassersteinDist`. -/
theorem tendsto_iff_tendsto_wassersteinDist {ι : Type*} {F : Filter ι}
    {μs : ι → Permuton} {μ : Permuton} :
    Tendsto μs F (𝓝 μ) ↔ Tendsto (fun i ↦ (μs i).wassersteinDist μ) F (𝓝 0) := by
  rw [tendsto_iff_tendsto_toWassersteinSpace, tendsto_iff_dist_tendsto_zero]
  simp only [wassersteinDist_def]

/-- Canonical homeomorphism between `Permuton` (weak topology) and `Permuton.w1Subspace`
(`1`-Wasserstein metric topology). -/
def homeomorphW1Subspace : Permuton ≃ₜ w1Subspace where
  toFun μ := ⟨μ.toWassersteinSpace, by simp⟩
  invFun w := ⟨((w.val : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)), w.property⟩
  left_inv μ := Permuton.ext (by simp)
  right_inv w := Subtype.ext (TauCeti.WassersteinSpace.ext
    (ProbabilityMeasure.toMeasure_injective (by simp [toMeasure_toProbMeasure])))
  continuous_toFun := by
    have hc : Continuous toWassersteinSpace :=
      continuous_iff_continuousAt.mpr fun _ ↦ tendsto_iff_tendsto_toWassersteinSpace.mp tendsto_id
    exact hc.subtype_mk _
  continuous_invFun := by
    rw [isClosedEmbedding_toProbMeasure.isInducing.continuous_iff]
    have hcomp : (toProbMeasure ∘ fun w : w1Subspace ↦
        (⟨((w.val : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)), w.property⟩ : Permuton)) =
        fun w : w1Subspace ↦ (w.val : ProbabilityMeasure (ℝ × ℝ)) := by
      ext1 w
      simp [toProbMeasure_def]
    rw [hcomp]
    exact TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp continuous_subtypeVal

@[simp]
theorem coe_homeomorphW1Subspace_apply (μ : Permuton) :
    (homeomorphW1Subspace μ : TauCeti.WassersteinSpace 1 (ℝ × ℝ)) = μ.toWassersteinSpace := by
  rfl

@[simp]
theorem toMeasure_homeomorphW1Subspace_symm (w : w1Subspace) :
    (homeomorphW1Subspace.symm w).toMeasure =
      ((w.val : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) := by
  rfl

/-- `Permuton.w1Subspace` is compact under the `1`-Wasserstein metric. -/
instance instCompactSpaceW1Subspace : CompactSpace w1Subspace :=
  homeomorphW1Subspace.compactSpace

/-- `Permuton` has a second-countable weak topology. -/
instance instSecondCountableTopology : SecondCountableTopology Permuton :=
  isClosedEmbedding_toProbMeasure.isInducing.secondCountableTopology

/-- `Permuton` is a Polish topological space. -/
instance instPolishSpace : PolishSpace Permuton :=
  homeomorphW1Subspace.isClosedEmbedding.polishSpace

/-- `Permuton` is a Borel space under the Giry measurable structure inherited from
`BrownianSeparable`. -/
instance instBorelSpace : BorelSpace Permuton where
  measurable_eq := by
    have hprob : (inferInstance : MeasurableSpace (ProbabilityMeasure (ℝ × ℝ))) =
        borel (ProbabilityMeasure (ℝ × ℝ)) := BorelSpace.measurable_eq
    have hfn : Permuton.toMeasure =
        (fun ν : ProbabilityMeasure (ℝ × ℝ) ↦ (ν : Measure (ℝ × ℝ))) ∘ toProbMeasure :=
      funext fun μ ↦ (toMeasure_toProbMeasure μ).symm
    have htoProb : (inferInstance : MeasurableSpace Permuton) =
        MeasurableSpace.comap toProbMeasure
          (inferInstance : MeasurableSpace (ProbabilityMeasure (ℝ × ℝ))) := by
      change MeasurableSpace.comap Permuton.toMeasure inferInstance =
        MeasurableSpace.comap toProbMeasure
          (MeasurableSpace.comap (fun ν : ProbabilityMeasure (ℝ × ℝ) ↦ (ν : Measure (ℝ × ℝ)))
            inferInstance)
      rw [MeasurableSpace.comap_comp, hfn]
    change (inferInstance : MeasurableSpace Permuton) = borel Permuton
    rw [htoProb, hprob]
    have hind := isClosedEmbedding_toProbMeasure.isInducing.eq_induced
    have hb := @borel_comap Permuton (ProbabilityMeasure (ℝ × ℝ)) toProbMeasure inferInstance
    rw [← hind] at hb
    exact hb.symm

/-- `Permuton.toProbMeasure` is Borel measurable. -/
theorem measurable_toProbMeasure : Measurable toProbMeasure :=
  isClosedEmbedding_toProbMeasure.continuous.measurable

/-- `Permuton.homeomorphW1Subspace` is Borel measurable. -/
theorem measurable_homeomorphW1Subspace : Measurable homeomorphW1Subspace :=
  homeomorphW1Subspace.continuous.measurable

end Permuton

/-! ### 2. Block Gluing (`Permuton.blockGlue`) and the `Φ_p` Contraction -/

/-- Scaled affine pushforward of `unitUniformMeasure`: for any `c ≥ 0` and `d : ℝ`,
`ENNReal.ofReal c • unitUniformMeasure.map (fun x ↦ c * x + d)` equals
`volume.restrict (Icc d (d + c))`. -/
theorem smul_map_unitUniformMeasure_affine {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    ENNReal.ofReal c • unitUniformMeasure.map (fun x : ℝ ↦ c * x + d) =
      volume.restrict (Set.Icc d (d + c)) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp [Measure.restrict_singleton]
  · have hf : Measurable (fun x : ℝ ↦ c * x + d) := by fun_prop
    ext s hs
    rw [smul_apply, smul_eq_mul, Measure.map_apply hf hs, unitUniformMeasure_def,
      Measure.restrict_apply (hs.preimage hf), Measure.restrict_apply hs]
    have hpre : (fun x : ℝ ↦ c * x + d) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
        (fun x : ℝ ↦ c * x + d) ⁻¹' (s ∩ Set.Icc d (d + c)) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Icc, and_congr_right_iff]
      intro _
      constructor <;> intro ⟨h1, h2⟩
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
    rw [hpre, ← Measure.map_apply hf (hs.inter measurableSet_Icc),
      TauCeti.map_volume_mul_add hcpos.ne' d, smul_apply, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hcpos), ← mul_assoc, ← ENNReal.ofReal_mul hc,
      mul_inv_cancel₀ hcpos.ne', ENNReal.ofReal_one, one_mul]

private lemma restrict_Icc_add_restrict_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume.restrict (Set.Icc a b) + volume.restrict (Set.Icc b c) =
      volume.restrict (Set.Icc a c) := by
  have hdisj : Disjoint (Set.Ico a b) (Set.Icc b c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
  have hunion : Set.Ico a b ∪ Set.Icc b c = Set.Icc a c := by
    ext x
    simp only [mem_union, mem_Ico, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.le.trans hbc⟩
      · exact ⟨hab.trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge x b with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm,
    ← Measure.restrict_union hdisj measurableSet_Icc, hunion]

namespace Permuton

private def blockFstMap (u : unitInterval) (s : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if s then ((u : ℝ) * p.1, (u : ℝ) * p.2)
  else ((u : ℝ) * p.1, (1 - (u : ℝ)) + (u : ℝ) * p.2)

private def blockSndMap (u : unitInterval) (s : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if s then ((u : ℝ) + (1 - (u : ℝ)) * p.1, (u : ℝ) + (1 - (u : ℝ)) * p.2)
  else ((u : ℝ) + (1 - (u : ℝ)) * p.1, (1 - (u : ℝ)) * p.2)

private lemma measurable_blockFstMap (u : unitInterval) (s : Bool) :
    Measurable (blockFstMap u s) := by
  unfold blockFstMap; split_ifs <;> fun_prop

private lemma measurable_blockSndMap (u : unitInterval) (s : Bool) :
    Measurable (blockSndMap u s) := by
  unfold blockSndMap; split_ifs <;> fun_prop

private lemma lipschitzWith_blockFstMap (u : unitInterval) (s : Bool) :
    LipschitzWith (Real.toNNReal (u : ℝ)) (blockFstMap u s) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.coe_toNNReal _ u.property.1]
  cases s <;> simp only [blockFstMap, Bool.false_eq_true, ↓reduceIte, Prod.dist_eq, Real.dist_eq,
    max_le_iff]
  · refine ⟨?_, ?_⟩
    · rw [← mul_sub, abs_mul, abs_of_nonneg u.property.1]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) u.property.1
    · rw [show (1 - (u : ℝ) + (u : ℝ) * p.2) - (1 - (u : ℝ) + (u : ℝ) * q.2) =
        (u : ℝ) * (p.2 - q.2) by ring, abs_mul, abs_of_nonneg u.property.1]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) u.property.1
  · refine ⟨?_, ?_⟩
    · rw [← mul_sub, abs_mul, abs_of_nonneg u.property.1]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) u.property.1
    · rw [← mul_sub, abs_mul, abs_of_nonneg u.property.1]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) u.property.1

private lemma lipschitzWith_blockSndMap (u : unitInterval) (s : Bool) :
    LipschitzWith (Real.toNNReal (1 - (u : ℝ))) (blockSndMap u s) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  have h1u : 0 ≤ 1 - (u : ℝ) := unitInterval.one_sub_nonneg u
  rw [Real.coe_toNNReal _ h1u]
  cases s <;> simp only [blockSndMap, Bool.false_eq_true, ↓reduceIte, Prod.dist_eq, Real.dist_eq,
    max_le_iff]
  · refine ⟨?_, ?_⟩
    · rw [show ((u : ℝ) + (1 - (u : ℝ)) * p.1) - ((u : ℝ) + (1 - (u : ℝ)) * q.1) =
        (1 - (u : ℝ)) * (p.1 - q.1) by ring, abs_mul, abs_of_nonneg h1u]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) h1u
    · rw [← mul_sub, abs_mul, abs_of_nonneg h1u]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) h1u
  · refine ⟨?_, ?_⟩
    · rw [show ((u : ℝ) + (1 - (u : ℝ)) * p.1) - ((u : ℝ) + (1 - (u : ℝ)) * q.1) =
        (1 - (u : ℝ)) * (p.1 - q.1) by ring, abs_mul, abs_of_nonneg h1u]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) h1u
    · rw [show ((u : ℝ) + (1 - (u : ℝ)) * p.2) - ((u : ℝ) + (1 - (u : ℝ)) * q.2) =
        (1 - (u : ℝ)) * (p.2 - q.2) by ring, abs_mul, abs_of_nonneg h1u]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) h1u

private lemma isPermuton_blockGlue (u : unitInterval) (s : Bool) (μ ν : Permuton) :
    IsPermuton (ENNReal.ofReal (u : ℝ) • μ.toMeasure.map (blockFstMap u s) +
      ENNReal.ofReal (1 - (u : ℝ)) • ν.toMeasure.map (blockSndMap u s)) := by
  have hu0 : 0 ≤ (u : ℝ) := u.property.1
  have hu1 : (u : ℝ) ≤ 1 := u.property.2
  have h1u : 0 ≤ 1 - (u : ℝ) := unitInterval.one_sub_nonneg u
  have h1u_le : 1 - (u : ℝ) ≤ 1 := by linarith
  rw [isPermuton_iff]
  constructor
  · rw [Measure.fst_add, Measure.fst, Measure.fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_map measurable_fst (measurable_blockFstMap u s),
      Measure.map_map measurable_fst (measurable_blockSndMap u s)]
    have hc1 : (Prod.fst ∘ blockFstMap u s) = (fun x : ℝ ↦ (u : ℝ) * x + 0) ∘ Prod.fst := by
      ext p; cases s <;> simp [blockFstMap]
    have hc2 : (Prod.fst ∘ blockSndMap u s) =
        (fun x : ℝ ↦ (1 - (u : ℝ)) * x + (u : ℝ)) ∘ Prod.fst := by
      ext p; cases s <;> simp [blockSndMap, add_comm]
    rw [hc1, hc2, ← Measure.map_map (by fun_prop) measurable_fst,
      ← Measure.map_map (by fun_prop) measurable_fst,
      show μ.toMeasure.map Prod.fst = μ.toMeasure.fst from rfl,
      show ν.toMeasure.map Prod.fst = ν.toMeasure.fst from rfl,
      μ.fst_toMeasure, ν.fst_toMeasure, smul_map_unitUniformMeasure_affine hu0 0,
      smul_map_unitUniformMeasure_affine h1u (u : ℝ), zero_add, add_sub_cancel,
      restrict_Icc_add_restrict_Icc hu0 hu1, unitUniformMeasure_def]
  · rw [Measure.snd_add, Measure.snd, Measure.snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_map measurable_snd (measurable_blockFstMap u s),
      Measure.map_map measurable_snd (measurable_blockSndMap u s)]
    cases s
    · have hc1 : (Prod.snd ∘ blockFstMap u false) =
          (fun y : ℝ ↦ (u : ℝ) * y + (1 - (u : ℝ))) ∘ Prod.snd := by
        ext p; simp [blockFstMap, add_comm]
      have hc2 : (Prod.snd ∘ blockSndMap u false) =
          (fun y : ℝ ↦ (1 - (u : ℝ)) * y + 0) ∘ Prod.snd := by
        ext p; simp [blockSndMap]
      rw [hc1, hc2, ← Measure.map_map (by fun_prop) measurable_snd,
        ← Measure.map_map (by fun_prop) measurable_snd,
        show μ.toMeasure.map Prod.snd = μ.toMeasure.snd from rfl,
        show ν.toMeasure.map Prod.snd = ν.toMeasure.snd from rfl,
        μ.snd_toMeasure, ν.snd_toMeasure, smul_map_unitUniformMeasure_affine hu0 (1 - (u : ℝ)),
        smul_map_unitUniformMeasure_affine h1u 0, zero_add, sub_add_cancel, add_comm,
        restrict_Icc_add_restrict_Icc h1u h1u_le, unitUniformMeasure_def]
    · have hc1 : (Prod.snd ∘ blockFstMap u true) = (fun y : ℝ ↦ (u : ℝ) * y + 0) ∘ Prod.snd := by
        ext p; simp [blockFstMap]
      have hc2 : (Prod.snd ∘ blockSndMap u true) =
          (fun y : ℝ ↦ (1 - (u : ℝ)) * y + (u : ℝ)) ∘ Prod.snd := by
        ext p; simp [blockSndMap, add_comm]
      rw [hc1, hc2, ← Measure.map_map (by fun_prop) measurable_snd,
        ← Measure.map_map (by fun_prop) measurable_snd,
        show μ.toMeasure.map Prod.snd = μ.toMeasure.snd from rfl,
        show ν.toMeasure.map Prod.snd = ν.toMeasure.snd from rfl,
        μ.snd_toMeasure, ν.snd_toMeasure, smul_map_unitUniformMeasure_affine hu0 0,
        smul_map_unitUniformMeasure_affine h1u (u : ℝ), zero_add, add_sub_cancel,
        restrict_Icc_add_restrict_Icc hu0 hu1, unitUniformMeasure_def]

/-- **Block gluing** `blockGlue u s μ ν` ($\mu \otimes_{(u, s)} \nu$) of two permutons `μ, ν` at
split parameter `u : unitInterval` and orientation `s : Bool` (`true` for $\oplus$, `false` for
$\ominus$). -/
def blockGlue (u : unitInterval) (s : Bool) (μ ν : Permuton) : Permuton where
  toMeasure :=
    ENNReal.ofReal (u : ℝ) • μ.toMeasure.map (blockFstMap u s) +
      ENNReal.ofReal (1 - (u : ℝ)) • ν.toMeasure.map (blockSndMap u s)
  isPermuton' := isPermuton_blockGlue u s μ ν

/-- Underlying measure of `Permuton.blockGlue`. -/
theorem toMeasure_blockGlue (u : unitInterval) (s : Bool) (μ ν : Permuton) :
    (blockGlue u s μ ν).toMeasure =
      if s then
        ENNReal.ofReal (u : ℝ) • μ.toMeasure.map (fun p ↦ ((u : ℝ) * p.1, (u : ℝ) * p.2)) +
          ENNReal.ofReal (1 - (u : ℝ)) •
            ν.toMeasure.map (fun p ↦ ((u : ℝ) + (1 - (u : ℝ)) * p.1,
              (u : ℝ) + (1 - (u : ℝ)) * p.2))
      else
        ENNReal.ofReal (u : ℝ) •
            μ.toMeasure.map (fun p ↦ ((u : ℝ) * p.1, (1 - (u : ℝ)) + (u : ℝ) * p.2)) +
          ENNReal.ofReal (1 - (u : ℝ)) •
            ν.toMeasure.map (fun p ↦ ((u : ℝ) + (1 - (u : ℝ)) * p.1, (1 - (u : ℝ)) * p.2)) := by
  cases s <;> rfl

@[simp, grind =]
theorem toMeasure_blockGlue_true (u : unitInterval) (μ ν : Permuton) :
    (blockGlue u true μ ν).toMeasure =
      ENNReal.ofReal (u : ℝ) • μ.toMeasure.map (fun p ↦ ((u : ℝ) * p.1, (u : ℝ) * p.2)) +
        ENNReal.ofReal (1 - (u : ℝ)) •
          ν.toMeasure.map (fun p ↦ ((u : ℝ) + (1 - (u : ℝ)) * p.1,
            (u : ℝ) + (1 - (u : ℝ)) * p.2)) := by
  rfl

@[simp, grind =]
theorem toMeasure_blockGlue_false (u : unitInterval) (μ ν : Permuton) :
    (blockGlue u false μ ν).toMeasure =
      ENNReal.ofReal (u : ℝ) •
          μ.toMeasure.map (fun p ↦ ((u : ℝ) * p.1, (1 - (u : ℝ)) + (u : ℝ) * p.2)) +
        ENNReal.ofReal (1 - (u : ℝ)) •
          ν.toMeasure.map (fun p ↦ ((u : ℝ) + (1 - (u : ℝ)) * p.1, (1 - (u : ℝ)) * p.2)) := by
  rfl

@[simp]
theorem blockGlue_zero (s : Bool) (μ ν : Permuton) : blockGlue 0 s μ ν = ν := Permuton.ext <| by
  rw [toMeasure_blockGlue]
  cases s <;> simp [Measure.map_id']

@[simp]
theorem blockGlue_one (s : Bool) (μ ν : Permuton) : blockGlue 1 s μ ν = μ := Permuton.ext <| by
  rw [toMeasure_blockGlue]
  cases s <;> simp [Measure.map_id']

/-- Gluing `Permuton.id` with itself under `s = true` ($\oplus$) yields `Permuton.id`. -/
@[simp]
theorem blockGlue_id_true (u : unitInterval) :
    blockGlue u true Permuton.id Permuton.id = Permuton.id := Permuton.ext <| by
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := by fun_prop
  have hm1 : Measurable (fun x : ℝ ↦ (u : ℝ) * x + 0) := by fun_prop
  have hm2 : Measurable (fun x : ℝ ↦ (1 - (u : ℝ)) * x + (u : ℝ)) := by fun_prop
  rw [toMeasure_blockGlue_true, Permuton.id_def,
    Measure.map_map (by fun_prop) hm, Measure.map_map (by fun_prop) hm]
  have h1 : ((fun p : ℝ × ℝ ↦ ((u : ℝ) * p.1, (u : ℝ) * p.2)) ∘ fun x : ℝ ↦ (x, x)) =
      (fun x : ℝ ↦ (x, x)) ∘ fun x : ℝ ↦ (u : ℝ) * x + 0 := by ext x <;> simp
  have h2 : ((fun p : ℝ × ℝ ↦ ((u : ℝ) + (1 - (u : ℝ)) * p.1,
        (u : ℝ) + (1 - (u : ℝ)) * p.2)) ∘ fun x : ℝ ↦ (x, x)) =
      (fun x : ℝ ↦ (x, x)) ∘ fun x : ℝ ↦ (1 - (u : ℝ)) * x + (u : ℝ) := by
    ext x <;> simp [add_comm]
  rw [h1, h2, ← Measure.map_map hm hm1, ← Measure.map_map hm hm2,
    ← Measure.map_smul (ENNReal.ofReal (u : ℝ)) hm.aemeasurable,
    ← Measure.map_smul (ENNReal.ofReal (1 - (u : ℝ))) hm.aemeasurable, ← Measure.map_add _ _ hm,
    smul_map_unitUniformMeasure_affine u.property.1 0,
    smul_map_unitUniformMeasure_affine (unitInterval.one_sub_nonneg u) (u : ℝ),
    zero_add, add_sub_cancel, restrict_Icc_add_restrict_Icc u.property.1 u.property.2, ←
        unitUniformMeasure_def]

/-- Gluing `Permuton.antiId` with itself under `s = false` ($\ominus$) yields `Permuton.antiId`. -/
@[simp]
theorem blockGlue_antiId_false (u : unitInterval) :
    blockGlue u false Permuton.antiId Permuton.antiId = Permuton.antiId := Permuton.ext <| by
  have hm : Measurable (fun x : ℝ ↦ (x, 1 - x)) := by fun_prop
  have hm1 : Measurable (fun x : ℝ ↦ (u : ℝ) * x + 0) := by fun_prop
  have hm2 : Measurable (fun x : ℝ ↦ (1 - (u : ℝ)) * x + (u : ℝ)) := by fun_prop
  rw [toMeasure_blockGlue_false, Permuton.antiId_def,
    Measure.map_map (by fun_prop) hm, Measure.map_map (by fun_prop) hm]
  have h1 : ((fun p : ℝ × ℝ ↦ ((u : ℝ) * p.1, (1 - (u : ℝ)) + (u : ℝ) * p.2)) ∘
        fun x : ℝ ↦ (x, 1 - x)) =
      (fun x : ℝ ↦ (x, 1 - x)) ∘ fun x : ℝ ↦ (u : ℝ) * x + 0 := by
    ext x <;> [simp; (dsimp; ring)]
  have h2 : ((fun p : ℝ × ℝ ↦ ((u : ℝ) + (1 - (u : ℝ)) * p.1, (1 - (u : ℝ)) * p.2)) ∘
        fun x : ℝ ↦ (x, 1 - x)) =
      (fun x : ℝ ↦ (x, 1 - x)) ∘ fun x : ℝ ↦ (1 - (u : ℝ)) * x + (u : ℝ) := by
    ext x <;> [simp [add_comm]; (dsimp; ring)]
  rw [h1, h2, ← Measure.map_map hm hm1, ← Measure.map_map hm hm2,
    ← Measure.map_smul (ENNReal.ofReal (u : ℝ)) hm.aemeasurable,
    ← Measure.map_smul (ENNReal.ofReal (1 - (u : ℝ))) hm.aemeasurable, ← Measure.map_add _ _ hm,
    smul_map_unitUniformMeasure_affine u.property.1 0,
    smul_map_unitUniformMeasure_affine (unitInterval.one_sub_nonneg u) (u : ℝ),
    zero_add, add_sub_cancel, restrict_Icc_add_restrict_Icc u.property.1 u.property.2, ←
        unitUniformMeasure_def]

/-- Quantitative `W₁` coupling bound for block gluing:
`d_{W, 1}(μ₀ ⊗_{(u, s)} ν₀, μ₁ ⊗_{(u, s)} ν₁) ≤ u² d_{W, 1}(μ₀, μ₁) + (1 - u)² d_{W, 1}(ν₀, ν₁)`. -/
theorem wassersteinDist_blockGlue_le (u : unitInterval) (s : Bool) (μ₀ μ₁ ν₀ ν₁ : Permuton) :
    (blockGlue u s μ₀ ν₀).wassersteinDist (blockGlue u s μ₁ ν₁) ≤
      (u : ℝ) ^ 2 * μ₀.wassersteinDist μ₁ + (1 - (u : ℝ)) ^ 2 * ν₀.wassersteinDist ν₁ := by
  let a : ℝ≥0 := Real.toNNReal (u : ℝ)
  let b : ℝ≥0 := Real.toNNReal (1 - (u : ℝ))
  have ha : ENNReal.ofReal (u : ℝ) = (a : ℝ≥0∞) := by rw [ENNReal.ofReal]
  have hb : ENNReal.ofReal (1 - (u : ℝ)) = (b : ℝ≥0∞) := by rw [ENNReal.ofReal]
  have h1 : TauCeti.wassersteinEDist 1
      (μ₀.toMeasure.map (blockFstMap u s)) (μ₁.toMeasure.map (blockFstMap u s)) ≤
      (a : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ₀.toMeasure μ₁.toMeasure :=
    TauCeti.wassersteinEDist_map_le_mul measurable_edist (measurable_blockFstMap u s)
      (lipschitzWith_blockFstMap u s) μ₀.toMeasure μ₁.toMeasure
  have h2 : TauCeti.wassersteinEDist 1
      (ν₀.toMeasure.map (blockSndMap u s)) (ν₁.toMeasure.map (blockSndMap u s)) ≤
      (b : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ν₀.toMeasure ν₁.toMeasure :=
    TauCeti.wassersteinEDist_map_le_mul measurable_edist (measurable_blockSndMap u s)
      (lipschitzWith_blockSndMap u s) ν₀.toMeasure ν₁.toMeasure
  have hed : TauCeti.wassersteinEDist 1
      (blockGlue u s μ₀ ν₀).toMeasure (blockGlue u s μ₁ ν₁).toMeasure ≤
      (a : ℝ≥0∞) * ((a : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ₀.toMeasure μ₁.toMeasure) +
        (b : ℝ≥0∞) * ((b : ℝ≥0∞) * TauCeti.wassersteinEDist 1 ν₀.toMeasure ν₁.toMeasure) := by
    change TauCeti.wassersteinEDist 1
      (ENNReal.ofReal (u : ℝ) • μ₀.toMeasure.map (blockFstMap u s) +
        ENNReal.ofReal (1 - (u : ℝ)) • ν₀.toMeasure.map (blockSndMap u s))
      (ENNReal.ofReal (u : ℝ) • μ₁.toMeasure.map (blockFstMap u s) +
        ENNReal.ofReal (1 - (u : ℝ)) • ν₁.toMeasure.map (blockSndMap u s)) ≤ _
    rw [ha, hb, TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
    refine (TauCeti.transportCost_add_le _ _ _ _ _).trans ?_
    rw [TauCeti.transportCost_smul ENNReal.coe_ne_top,
      TauCeti.transportCost_smul ENNReal.coe_ne_top,
      ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
      ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
    exact add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)
  rw [← ofReal_wassersteinDist, ← ofReal_wassersteinDist, ← ofReal_wassersteinDist,
    ← ha, ← hb, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul u.property.1,
    ← ENNReal.ofReal_mul (unitInterval.one_sub_nonneg u), ← sq, ← sq,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (wassersteinDist_nonneg _ _))
      (mul_nonneg (sq_nonneg _) (wassersteinDist_nonneg _ _)),
    ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg (sq_nonneg _) (wassersteinDist_nonneg _ _))
        (mul_nonneg (sq_nonneg _) (wassersteinDist_nonneg _ _)))] at hed
  exact hed

private lemma edist_blockFstMap_le_of_mem_Icc {u₀ u₁ : unitInterval} {s : Bool} {p : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) :
    edist (blockFstMap u₀ s p) (blockFstMap u₁ s p) ≤ ENNReal.ofReal |(u₀ : ℝ) - u₁| := by
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  cases s
  · simp only [blockFstMap, Bool.false_eq_true, ↓reduceIte, Prod.dist_eq, Real.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.1.1], hp.1.2⟩)
    · have hsub : (1 - (u₀ : ℝ) + (u₀ : ℝ) * p.2) - (1 - (u₁ : ℝ) + (u₁ : ℝ) * p.2) =
          ((u₀ : ℝ) - u₁) * (p.2 - 1) := by ring
      rw [hsub, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
  · simp only [blockFstMap, ↓reduceIte, Prod.dist_eq, Real.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.1.1], hp.1.2⟩)
    · rw [← sub_mul, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩)

private lemma edist_blockSndMap_le_of_mem_Icc {u₀ u₁ : unitInterval} {s : Bool} {p : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) :
    edist (blockSndMap u₀ s p) (blockSndMap u₁ s p) ≤ ENNReal.ofReal |(u₀ : ℝ) - u₁| := by
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  cases s
  · simp only [blockSndMap, Bool.false_eq_true, ↓reduceIte, Prod.dist_eq, Real.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · have hsub : ((u₀ : ℝ) + (1 - (u₀ : ℝ)) * p.1) - ((u₁ : ℝ) + (1 - (u₁ : ℝ)) * p.1) =
          ((u₀ : ℝ) - u₁) * (1 - p.1) := by ring
      rw [hsub, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩)
    · have hsub : (1 - (u₀ : ℝ)) * p.2 - (1 - (u₁ : ℝ)) * p.2 =
          ((u₁ : ℝ) - u₀) * p.2 := by ring
      rw [hsub, abs_mul, abs_sub_comm]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.2.1], hp.2.2⟩)
  · simp only [blockSndMap, ↓reduceIte, Prod.dist_eq, Real.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · have hsub : ((u₀ : ℝ) + (1 - (u₀ : ℝ)) * p.1) - ((u₁ : ℝ) + (1 - (u₁ : ℝ)) * p.1) =
          ((u₀ : ℝ) - u₁) * (1 - p.1) := by ring
      rw [hsub, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩)
    · have hsub : ((u₀ : ℝ) + (1 - (u₀ : ℝ)) * p.2) - ((u₁ : ℝ) + (1 - (u₁ : ℝ)) * p.2) =
          ((u₀ : ℝ) - u₁) * (1 - p.2) := by ring
      rw [hsub, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩)

private lemma blockFstMap_mem_Icc {u : unitInterval} {s : Bool} {p : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) :
    (blockFstMap u s p).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (blockFstMap u s p).2 ∈ Set.Icc (0 : ℝ) 1 := by
  cases s
  · simp only [blockFstMap, Bool.false_eq_true, ↓reduceIte, mem_Icc]
    exact ⟨⟨by nlinarith [u.property.1, hp.1.1], by nlinarith [u.property.2, hp.1.1, hp.1.2]⟩,
      ⟨by nlinarith [u.property.1, u.property.2, hp.2.1], by nlinarith [u.property.1,
          u.property.2, hp.2.2]⟩⟩
  · simp only [blockFstMap, ↓reduceIte, mem_Icc]
    exact ⟨⟨by nlinarith [u.property.1, hp.1.1], by nlinarith [u.property.2, hp.1.1, hp.1.2]⟩,
      ⟨by nlinarith [u.property.1, hp.2.1], by nlinarith [u.property.2, hp.2.1, hp.2.2]⟩⟩

private lemma blockSndMap_mem_Icc {u : unitInterval} {s : Bool} {p : ℝ × ℝ}
    (hp : p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) :
    (blockSndMap u s p).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (blockSndMap u s p).2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h1u := unitInterval.one_sub_nonneg u
  have h1u1 := unitInterval.one_sub_le_one u
  cases s
  · simp only [blockSndMap, Bool.false_eq_true, ↓reduceIte, mem_Icc]
    exact ⟨⟨by nlinarith [u.property.1, u.property.2, hp.1.1], by nlinarith [u.property.1,
        u.property.2, hp.1.2]⟩,
      ⟨by nlinarith [h1u, hp.2.1], by nlinarith [h1u1, hp.2.1, hp.2.2]⟩⟩
  · simp only [blockSndMap, ↓reduceIte, mem_Icc]
    exact ⟨⟨by nlinarith [u.property.1, u.property.2, hp.1.1], by nlinarith [u.property.1,
        u.property.2, hp.1.2]⟩,
      ⟨by nlinarith [u.property.1, u.property.2, hp.2.1], by nlinarith [u.property.1,
          u.property.2, hp.2.2]⟩⟩

private lemma wassersteinEDist_map_diagonal_le (μ : Permuton) {f g : ℝ × ℝ → ℝ × ℝ}
    (hf : Measurable f) (hg : Measurable g) {C : ℝ≥0∞}
    (hfg : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 →
      edist (f p) (g p) ≤ C) :
    TauCeti.wassersteinEDist 1 (μ.toMeasure.map f) (μ.toMeasure.map g) ≤ C := by
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm μ.toMeasure.isCoupling_diagonalCoupling
    hf.aestronglyMeasurable hg.aestronglyMeasurable).trans ?_
  have hmem : ∀ᵐ z ∂μ.toMeasure.diagonalCoupling,
      z.1.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.1.2 ∈ Set.Icc (0 : ℝ) 1 :=
    μ.toMeasure.isCoupling_diagonalCoupling.measurePreserving_fst.quasiMeasurePreserving.ae
      μ.ae_mem_Icc
  have hae : ∀ᵐ z ∂μ.toMeasure.diagonalCoupling, ‖edist (f z.1) (g z.2)‖ₑ ≤ ‖C‖ₑ := by
    filter_upwards [ae_fst_eq_snd_diagonalCoupling μ.toMeasure, hmem] with z hdz hmz
    simp only [eNorm_eq_self]
    rw [← hdz]
    exact hfg z.1 hmz
  calc eLpNorm (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ edist (f z.1) (g z.2)) 1
        μ.toMeasure.diagonalCoupling
      ≤ eLpNorm (fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ C) 1 μ.toMeasure.diagonalCoupling :=
        eLpNorm_mono_eNorm_ae
          (measurable_edist.comp ((hf.comp measurable_fst).prodMk
            (hg.comp measurable_snd))).aestronglyMeasurable hae
    _ = C := by rw [eLpNorm_const _ one_ne_zero (IsProbabilityMeasure.ne_zero _)]; simp

private lemma wassersteinEDist_blockGlue_left_le_of_le {u₀ u₁ : unitInterval} (hu : u₀ ≤ u₁)
    (s : Bool) (μ ν : Permuton) :
    TauCeti.wassersteinEDist 1 (blockGlue u₀ s μ ν).toMeasure (blockGlue u₁ s μ ν).toMeasure ≤
      ENNReal.ofReal (2 * ((u₁ : ℝ) - u₀)) := by
  have hu' : (u₀ : ℝ) ≤ (u₁ : ℝ) := hu
  let δ : ℝ := (u₁ : ℝ) - u₀
  have hδ : 0 ≤ δ := sub_nonneg.mpr hu'
  have hsplit1 : ENNReal.ofReal (1 - (u₀ : ℝ)) =
      ENNReal.ofReal δ + ENNReal.ofReal (1 - (u₁ : ℝ)) := by
    rw [← ENNReal.ofReal_add hδ (unitInterval.one_sub_nonneg u₁)]
    congr 1; dsimp [δ]; ring
  have hsplit2 : ENNReal.ofReal (u₁ : ℝ) = ENNReal.ofReal (u₀ : ℝ) + ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add u₀.property.1 hδ]
    congr 1; dsimp [δ]; ring
  have hfst : TauCeti.wassersteinEDist 1
      (μ.toMeasure.map (blockFstMap u₀ s)) (μ.toMeasure.map (blockFstMap u₁ s)) ≤
      ENNReal.ofReal δ :=
    wassersteinEDist_map_diagonal_le μ (measurable_blockFstMap u₀ s) (measurable_blockFstMap u₁ s)
      fun p hp ↦ (edist_blockFstMap_le_of_mem_Icc hp).trans_eq
        (congrArg ENNReal.ofReal (by rw [abs_of_nonpos (sub_nonpos.mpr hu'), neg_sub]))
  have hsnd : TauCeti.wassersteinEDist 1
      (ν.toMeasure.map (blockSndMap u₀ s)) (ν.toMeasure.map (blockSndMap u₁ s)) ≤
      ENNReal.ofReal δ :=
    wassersteinEDist_map_diagonal_le ν (measurable_blockSndMap u₀ s) (measurable_blockSndMap u₁ s)
      fun p hp ↦ (edist_blockSndMap_le_of_mem_Icc hp).trans_eq
        (congrArg ENNReal.ofReal (by rw [abs_of_nonpos (sub_nonpos.mpr hu'), neg_sub]))
  have hmid : TauCeti.wassersteinEDist 1
      (ν.toMeasure.map (blockSndMap u₀ s)) (μ.toMeasure.map (blockFstMap u₁ s)) ≤ 1 := by
    have hp1 : IsProbabilityMeasure (ν.toMeasure.map (blockSndMap u₀ s)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_blockSndMap u₀ s).aemeasurable).mpr
        inferInstance
    have hp2 : IsProbabilityMeasure (μ.toMeasure.map (blockFstMap u₁ s)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_blockFstMap u₁ s).aemeasurable).mpr
        inferInstance
    exact wassersteinEDist_le_one_of_ae_mem_Icc _ _
      ((ae_map_iff (measurable_blockSndMap u₀ s).aemeasurable
        (measurableSet_Icc.prod measurableSet_Icc)).mpr
          (ν.ae_mem_Icc.mono fun _ hp ↦ blockSndMap_mem_Icc hp))
      ((ae_map_iff (measurable_blockFstMap u₁ s).aemeasurable
        (measurableSet_Icc.prod measurableSet_Icc)).mpr
          (μ.ae_mem_Icc.mono fun _ hp ↦ blockFstMap_mem_Icc hp))
  have hed : TauCeti.wassersteinEDist 1
      (blockGlue u₀ s μ ν).toMeasure (blockGlue u₁ s μ ν).toMeasure ≤
      ENNReal.ofReal (u₀ : ℝ) * ENNReal.ofReal δ +
        (ENNReal.ofReal δ * 1 + ENNReal.ofReal (1 - (u₁ : ℝ)) * ENNReal.ofReal δ) := by
    change TauCeti.wassersteinEDist 1
      (ENNReal.ofReal (u₀ : ℝ) • μ.toMeasure.map (blockFstMap u₀ s) +
        ENNReal.ofReal (1 - (u₀ : ℝ)) • ν.toMeasure.map (blockSndMap u₀ s))
      (ENNReal.ofReal (u₁ : ℝ) • μ.toMeasure.map (blockFstMap u₁ s) +
        ENNReal.ofReal (1 - (u₁ : ℝ)) • ν.toMeasure.map (blockSndMap u₁ s)) ≤ _
    rw [hsplit1, hsplit2, add_smul, add_smul,
      add_assoc (ENNReal.ofReal (u₀ : ℝ) • μ.toMeasure.map (blockFstMap u₁ s)),
      TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
    refine (TauCeti.transportCost_add_le _ _ _ _ _).trans ?_
    refine add_le_add ?_ ((TauCeti.transportCost_add_le _ _ _ _ _).trans (add_le_add ?_ ?_))
    · rw [TauCeti.transportCost_smul ENNReal.ofReal_ne_top,
        ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
      exact mul_le_mul_right hfst _
    · rw [TauCeti.transportCost_smul ENNReal.ofReal_ne_top,
        ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
      exact mul_le_mul_right hmid _
    · rw [TauCeti.transportCost_smul ENNReal.ofReal_ne_top,
        ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
      exact mul_le_mul_right hsnd _
  refine hed.trans ?_
  rw [mul_one, ← ENNReal.ofReal_mul u₀.property.1, ← ENNReal.ofReal_mul
      (unitInterval.one_sub_nonneg u₁),
    ← ENNReal.ofReal_add hδ (mul_nonneg (unitInterval.one_sub_nonneg u₁) hδ),
    ← ENNReal.ofReal_add (mul_nonneg u₀.property.1 hδ)
      (add_nonneg hδ (mul_nonneg (unitInterval.one_sub_nonneg u₁) hδ))]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [u₀.property.1, u₁.property.2, hu']

/-- Lipschitz bound in the split parameter for block gluing:
`d_{W, 1}(μ ⊗_{(u₀, s)} ν, μ ⊗_{(u₁, s)} ν) ≤ 2 |u₀ - u₁|`. -/
theorem wassersteinDist_blockGlue_left_le (u₀ u₁ : unitInterval) (s : Bool) (μ ν : Permuton) :
    (blockGlue u₀ s μ ν).wassersteinDist (blockGlue u₁ s μ ν) ≤ 2 * |(u₀ : ℝ) - u₁| := by
  rcases le_total u₀ u₁ with hu | hu
  · have hu' : (u₀ : ℝ) ≤ u₁ := hu
    rw [abs_of_nonpos (sub_nonpos.mpr hu'), neg_sub, wassersteinDist_eq_toReal_wassersteinEDist,
      ← ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * ((u₁ : ℝ) - u₀))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (wassersteinEDist_blockGlue_left_le_of_le hu s μ ν)
  · have hu' : (u₁ : ℝ) ≤ u₀ := hu
    rw [abs_of_nonneg (sub_nonneg.mpr hu'), wassersteinDist_comm,
      wassersteinDist_eq_toReal_wassersteinEDist,
      ← ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * ((u₀ : ℝ) - u₁))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (wassersteinEDist_blockGlue_left_le_of_le hu s μ ν)

/-- Joint continuity of `Permuton.blockGlue` in `(u, s, μ, ν)`. -/
theorem continuous_blockGlue :
    Continuous (fun q : unitInterval × Bool × Permuton × Permuton ↦
      blockGlue q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rw [homeomorphW1Subspace.isEmbedding.continuous_iff, continuous_iff_continuousAt]
  intro ⟨u, s, μ, ν⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun q : unitInterval × Bool × Permuton × Permuton ↦ |(q.1 : ℝ) - u|)
      (𝓝 (u, s, μ, ν)) (𝓝 0) := by
    have hcont : Continuous (fun q : unitInterval × Bool × Permuton × Permuton ↦ |(q.1 : ℝ) - u|) :=
      ((continuous_subtypeVal.comp continuous_fst).sub continuous_const).abs
    simpa using hcont.tendsto (u, s, μ, ν)
  have h2 : ∀ᶠ q : unitInterval × Bool × Permuton × Permuton in 𝓝 (u, s, μ, ν), q.2.1 = s :=
    ((isOpen_discrete {s}).preimage (continuous_fst.comp continuous_snd)).mem_nhds rfl
  have hdist_eq : ∀ ρ₁ ρ₂ : Permuton,
      dist (homeomorphW1Subspace ρ₁) (homeomorphW1Subspace ρ₂) = ρ₁.wassersteinDist ρ₂ := by
    intro ρ₁ ρ₂
    rw [Subtype.dist_eq, coe_homeomorphW1Subspace_apply, coe_homeomorphW1Subspace_apply,
      wassersteinDist_def]
  have h3 : Tendsto (fun q : unitInterval × Bool × Permuton × Permuton ↦
      q.2.2.1.wassersteinDist μ) (𝓝 (u, s, μ, ν)) (𝓝 0) := by
    have hcont : Continuous (fun q : unitInterval × Bool × Permuton × Permuton ↦
        dist (homeomorphW1Subspace q.2.2.1) (homeomorphW1Subspace μ)) :=
      (homeomorphW1Subspace.continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))).dist continuous_const
    have ht := hcont.tendsto (u, s, μ, ν)
    simp only [dist_self, hdist_eq] at ht
    exact ht
  have h4 : Tendsto (fun q : unitInterval × Bool × Permuton × Permuton ↦
      q.2.2.2.wassersteinDist ν) (𝓝 (u, s, μ, ν)) (𝓝 0) := by
    have hcont : Continuous (fun q : unitInterval × Bool × Permuton × Permuton ↦
        dist (homeomorphW1Subspace q.2.2.2) (homeomorphW1Subspace ν)) :=
      (homeomorphW1Subspace.continuous.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).dist continuous_const
    have ht := hcont.tendsto (u, s, μ, ν)
    simp only [dist_self, hdist_eq] at ht
    exact ht
  have hsum : Tendsto (fun q : unitInterval × Bool × Permuton × Permuton ↦
      2 * |(q.1 : ℝ) - u| + q.2.2.1.wassersteinDist μ + q.2.2.2.wassersteinDist ν)
      (𝓝 (u, s, μ, ν)) (𝓝 0) := by
    simpa using ((h1.const_mul 2).add h3).add h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [h2] with q hq2
  change dist (homeomorphW1Subspace (blockGlue q.1 q.2.1 q.2.2.1 q.2.2.2))
    (homeomorphW1Subspace (blockGlue u s μ ν)) ≤ _
  rw [hq2, hdist_eq]
  have htri := wassersteinDist_triangle (blockGlue q.1 s q.2.2.1 q.2.2.2)
    (blockGlue q.1 s μ ν) (blockGlue u s μ ν)
  have hb1 := wassersteinDist_blockGlue_le q.1 s q.2.2.1 μ q.2.2.2 ν
  have hb2 := wassersteinDist_blockGlue_left_le q.1 u s μ ν
  have hu1 : (q.1 : ℝ) ^ 2 ≤ 1 := by nlinarith [q.1.property.1, q.1.property.2]
  have hu2 : (1 - (q.1 : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [unitInterval.one_sub_nonneg q.1, unitInterval.one_sub_le_one q.1]
  have hb1' : (q.1 : ℝ) ^ 2 * q.2.2.1.wassersteinDist μ +
      (1 - (q.1 : ℝ)) ^ 2 * q.2.2.2.wassersteinDist ν ≤
      q.2.2.1.wassersteinDist μ + q.2.2.2.wassersteinDist ν :=
    add_le_add (mul_le_of_le_one_left (wassersteinDist_nonneg _ _) hu1)
      (mul_le_of_le_one_left (wassersteinDist_nonneg _ _) hu2)
  linarith

private def blockGlueW1 (q : (w1Subspace × w1Subspace) × (unitInterval × Bool)) : w1Subspace :=
  homeomorphW1Subspace
    (blockGlue q.2.1 q.2.2 (homeomorphW1Subspace.symm q.1.1) (homeomorphW1Subspace.symm q.1.2))

private lemma continuous_blockGlueW1 : Continuous blockGlueW1 :=
  homeomorphW1Subspace.continuous.comp <| continuous_blockGlue.comp <|
    (continuous_fst.comp continuous_snd).prodMk <|
      (continuous_snd.comp continuous_snd).prodMk <|
        (homeomorphW1Subspace.symm.continuous.comp (continuous_fst.comp continuous_fst)).prodMk <|
          homeomorphW1Subspace.symm.continuous.comp (continuous_snd.comp continuous_fst)

private lemma measurable_blockGlueW1 : Measurable blockGlueW1 :=
  continuous_blockGlueW1.measurable

private lemma hasFiniteMoment_w1Subspace (μ : Measure w1Subspace) [IsProbabilityMeasure μ]
    (p : ℝ≥0∞) : TauCeti.HasFiniteMoment p μ :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
    (Classical.arbitrary w1Subspace) isCompact_univ.isBounded (.of_forall fun _ ↦ Set.mem_univ _)

private instance instNonemptyWassersteinSpaceW1Subspace :
    Nonempty (TauCeti.WassersteinSpace 1 w1Subspace) :=
  ⟨TauCeti.WassersteinSpace.mk (Measure.dirac (Classical.arbitrary w1Subspace)).toProbabilityMeasure
    (TauCeti.hasFiniteMoment_dirac 1 _)⟩

private lemma isProbabilityMeasure_blockGlueW1_map (p : unitInterval)
    (P : TauCeti.WassersteinSpace 1 w1Subspace) :
    IsProbabilityMeasure
      ((((((P : ProbabilityMeasure w1Subspace) : Measure w1Subspace).prod
          ((P : ProbabilityMeasure w1Subspace) : Measure w1Subspace)).prod
          ((volume : Measure unitInterval).prod (bernoulliMeasure true false p)))).map
        blockGlueW1) :=
  (Measure.isProbabilityMeasure_map_iff measurable_blockGlueW1.aemeasurable).mpr inferInstance

/-- The distributional block-gluing operator `Permuton.blockGlueLaw p` on
`TauCeti.WassersteinSpace 1 Permuton.w1Subspace`, mapping a law `P` to the law of
`blockGlue U S μ₀ μ₁` for independent `μ₀, μ₁ ~ P`, `U ~ volume`, and
`S ~ bernoulliMeasure true false p`. -/
def blockGlueLaw (p : unitInterval) (P : TauCeti.WassersteinSpace 1 w1Subspace) :
    TauCeti.WassersteinSpace 1 w1Subspace :=
  let ρ : Measure w1Subspace := ((P : ProbabilityMeasure w1Subspace) : Measure w1Subspace)
  let η : Measure (unitInterval × Bool) :=
    (volume : Measure unitInterval).prod (bernoulliMeasure true false p)
  let law : Measure w1Subspace := ((ρ.prod ρ).prod η).map blockGlueW1
  have := isProbabilityMeasure_blockGlueW1_map p P
  TauCeti.WassersteinSpace.mk law.toProbabilityMeasure
    (hasFiniteMoment_w1Subspace (law.toProbabilityMeasure : Measure w1Subspace) 1)

/-- Measure-level characterization of `Permuton.blockGlueLaw`. -/
theorem toMeasure_blockGlueLaw (p : unitInterval) (P : TauCeti.WassersteinSpace 1 w1Subspace) :
    ((blockGlueLaw p P : ProbabilityMeasure w1Subspace) : Measure w1Subspace) =
      ((((((P : ProbabilityMeasure w1Subspace) : Measure w1Subspace).prod
          ((P : ProbabilityMeasure w1Subspace) : Measure w1Subspace)).prod
          ((volume : Measure unitInterval).prod (bernoulliMeasure true false p)))).map
        fun q : (w1Subspace × w1Subspace) × (unitInterval × Bool) ↦
          homeomorphW1Subspace (blockGlue q.2.1 q.2.2
            (homeomorphW1Subspace.symm q.1.1) (homeomorphW1Subspace.symm q.1.2))) := by
  dsimp only [blockGlueLaw]
  rw [TauCeti.WassersteinSpace.coe_mk, Measure.coe_toProbabilityMeasure]
  rfl

private lemma integral_unitInterval_sq_add_one_sub_sq :
    ∫ u : unitInterval, ((u : ℝ) ^ 2 + (1 - (u : ℝ)) ^ 2) ∂volume = 2 / 3 := by
  have heq : ∫ u : unitInterval, ((u : ℝ) ^ 2 + (1 - (u : ℝ)) ^ 2) ∂volume =
      ∫ x : ℝ, (x ^ 2 + (1 - x) ^ 2) ∂unitUniformMeasure := by
    rw [unitUniformMeasure_def, ← unitInterval.measurePreserving_subtypeVal.map_eq,
      integral_map unitInterval.measurableEmbedding_subtypeVal.measurable.aemeasurable
          (by fun_prop)]
  rw [heq, integral_unitUniformMeasure]
  have hsub : (fun x : ℝ ↦ x ^ 2 + (1 - x) ^ 2) = fun x ↦ 2 * x ^ 2 - 2 * x + 1 := by
    ext x; ring
  rw [hsub, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num

/-- `W₁` Lipschitz contraction estimate for `Permuton.blockGlueLaw`. -/
theorem edist_blockGlueLaw_le (p : unitInterval)
    (P Q : TauCeti.WassersteinSpace 1 w1Subspace) :
    edist (blockGlueLaw p P) (blockGlueLaw p Q) ≤
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) * edist P Q := by
  let μ : Measure w1Subspace := (P : ProbabilityMeasure w1Subspace)
  let ν : Measure w1Subspace := (Q : ProbabilityMeasure w1Subspace)
  let η : Measure (unitInterval × Bool) :=
    (volume : Measure unitInterval).prod (bernoulliMeasure true false p)
  obtain ⟨π₀, hπ₀, hπ₀_eq⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (X := w1Subspace) one_ne_zero ENNReal.one_ne_top μ ν
    ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩
  have hπ₀_prob : IsProbabilityMeasure π₀ := hπ₀.isProbabilityMeasure
  let π₁₂ := (π₀.prod π₀).map fun w : (w1Subspace × w1Subspace) × (w1Subspace × w1Subspace) ↦
    ((w.1.1, w.2.1), (w.1.2, w.2.2))
  have hπ₁₂ : TauCeti.IsCoupling π₁₂ (μ.prod μ) (ν.prod ν) := hπ₀.prodProdProdComm hπ₀
  have hcoup : TauCeti.IsCoupling
      ((π₁₂.prod η).map fun z ↦ (blockGlueW1 (z.1.1, z.2), blockGlueW1 (z.1.2, z.2)))
      ((blockGlueLaw p P : ProbabilityMeasure w1Subspace) : Measure w1Subspace)
      ((blockGlueLaw p Q : ProbabilityMeasure w1Subspace) : Measure w1Subspace) := by
    rw [toMeasure_blockGlueLaw, toMeasure_blockGlueLaw]
    exact hπ₁₂.map_prod η measurable_blockGlueW1 measurable_blockGlueW1
  rw [TauCeti.WassersteinSpace.edist_def]
  refine (TauCeti.wassersteinEDist_le hcoup 1).trans ?_
  have hswap_meas : Measurable (fun w : (w1Subspace × w1Subspace) × (w1Subspace × w1Subspace) ↦
      ((w.1.1, w.2.1), (w.1.2, w.2.2))) := by fun_prop
  have hpair_meas : Measurable (fun z : ((w1Subspace × w1Subspace) × (w1Subspace × w1Subspace)) ×
      (unitInterval × Bool) ↦ (blockGlueW1 (z.1.1, z.2), blockGlueW1 (z.1.2, z.2))) :=
    (measurable_blockGlueW1.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_blockGlueW1.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable hpair_meas.aemeasurable,
    eLpNorm_one_eq_lintegral_eNorm
      (measurable_edist.comp hpair_meas).aestronglyMeasurable]
  simp only [Function.comp_apply, eNorm_eq_self]
  have hcomp_meas : AEMeasurable
      (fun z : ((w1Subspace × w1Subspace) × (w1Subspace × w1Subspace)) × (unitInterval × Bool) ↦
        edist (blockGlueW1 (z.1.1, z.2)) (blockGlueW1 (z.1.2, z.2))) (π₁₂.prod η) :=
    (measurable_edist.comp hpair_meas).aemeasurable
  rw [lintegral_prod_symm _ hcomp_meas]
  have hinner : ∀ h : unitInterval × Bool,
      ∫⁻ w : (w1Subspace × w1Subspace) × (w1Subspace × w1Subspace),
        edist (blockGlueW1 (w.1, h)) (blockGlueW1 (w.2, h)) ∂π₁₂ ≤
      ENNReal.ofReal ((h.1 : ℝ) ^ 2 + (1 - (h.1 : ℝ)) ^ 2) * edist P Q := by
    intro ⟨u, s⟩
    have hinner_meas : Measurable (fun w : (w1Subspace × w1Subspace) × (w1Subspace × w1Subspace) ↦
        edist (blockGlueW1 (w.1, (u, s))) (blockGlueW1 (w.2, (u, s)))) :=
      measurable_edist.comp
        ((measurable_blockGlueW1.comp (measurable_fst.prodMk measurable_const)).prodMk
          (measurable_blockGlueW1.comp (measurable_snd.prodMk measurable_const)))
    dsimp only [π₁₂]
    rw [lintegral_map hinner_meas hswap_meas]
    have hpt : ∀ w : (w1Subspace × w1Subspace) × (w1Subspace × w1Subspace),
        edist (blockGlueW1 ((w.1.1, w.2.1), (u, s)))
          (blockGlueW1 ((w.1.2, w.2.2), (u, s))) ≤
        ENNReal.ofReal ((u : ℝ) ^ 2) * edist w.1.1 w.1.2 +
          ENNReal.ofReal ((1 - (u : ℝ)) ^ 2) * edist w.2.1 w.2.2 := by
      intro ⟨⟨w₀, w₁⟩, ⟨v₀, v₁⟩⟩
      let μ₀ := homeomorphW1Subspace.symm w₀
      let μ₁ := homeomorphW1Subspace.symm w₁
      let ν₀ := homeomorphW1Subspace.symm v₀
      let ν₁ := homeomorphW1Subspace.symm v₁
      have hdist_symm : ∀ x y : w1Subspace,
          dist x y =
            (homeomorphW1Subspace.symm x).wassersteinDist (homeomorphW1Subspace.symm y) := by
        intro x y
        rw [wassersteinDist_eq_toReal_wassersteinEDist, Subtype.dist_eq,
          TauCeti.WassersteinSpace.dist_def, toMeasure_homeomorphW1Subspace_symm,
          toMeasure_homeomorphW1Subspace_symm]
      have hdist_apply : ∀ ρ₁ ρ₂ : Permuton,
          dist (homeomorphW1Subspace ρ₁) (homeomorphW1Subspace ρ₂) =
            ρ₁.wassersteinDist ρ₂ := by
        intro ρ₁ ρ₂
        rw [Subtype.dist_eq, coe_homeomorphW1Subspace_apply, coe_homeomorphW1Subspace_apply,
          wassersteinDist_def]
      change edist (homeomorphW1Subspace (blockGlue u s μ₀ ν₀))
          (homeomorphW1Subspace (blockGlue u s μ₁ ν₁)) ≤ _
      rw [edist_dist, hdist_apply, edist_dist w₀ w₁, edist_dist v₀ v₁,
        hdist_symm w₀ w₁, hdist_symm v₀ v₁,
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (wassersteinDist_nonneg _ _))
          (mul_nonneg (sq_nonneg _) (wassersteinDist_nonneg _ _))]
      exact ENNReal.ofReal_le_ofReal (wassersteinDist_blockGlue_le u s μ₀ μ₁ ν₀ ν₁)
    refine (lintegral_mono hpt).trans ?_
    have hm1_meas : Measurable (fun w : (w1Subspace × w1Subspace) × (w1Subspace × w1Subspace) ↦
        edist w.1.1 w.1.2) :=
      measurable_edist.comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
    have hm2_meas : Measurable (fun w : (w1Subspace × w1Subspace) × (w1Subspace × w1Subspace) ↦
        edist w.2.1 w.2.2) :=
      measurable_edist.comp
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))
    rw [lintegral_add_left (hm1_meas.const_mul _),
      lintegral_const_mul _ hm1_meas, lintegral_const_mul _ hm2_meas]
    have hπ₀_lint : ∫⁻ a : w1Subspace × w1Subspace, edist a.1 a.2 ∂π₀ = edist P Q := by
      rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable] at hπ₀_eq
      simpa [eNorm_eq_self, TauCeti.WassersteinSpace.edist_def] using hπ₀_eq
    have hm1 : ∫⁻ w : (w1Subspace × w1Subspace) × (w1Subspace × w1Subspace),
        edist w.1.1 w.1.2 ∂(π₀.prod π₀) = edist P Q := by
      have hm_eq := Measure.map_fst_prod (μ := π₀) (ν := π₀)
      rw [measure_univ, one_smul] at hm_eq
      change ∫⁻ w, (fun z : w1Subspace × w1Subspace ↦ edist z.1 z.2) (Prod.fst w) ∂(π₀.prod π₀) =
        _
      rw [← lintegral_map measurable_edist measurable_fst, hm_eq, hπ₀_lint]
    have hm2 : ∫⁻ w : (w1Subspace × w1Subspace) × (w1Subspace × w1Subspace),
        edist w.2.1 w.2.2 ∂(π₀.prod π₀) = edist P Q := by
      have hm_eq := Measure.map_snd_prod (μ := π₀) (ν := π₀)
      rw [measure_univ, one_smul] at hm_eq
      change ∫⁻ w, (fun z : w1Subspace × w1Subspace ↦ edist z.1 z.2) (Prod.snd w) ∂(π₀.prod π₀) =
        _
      rw [← lintegral_map measurable_edist measurable_snd, hm_eq, hπ₀_lint]
    rw [hm1, hm2, ← add_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  refine (lintegral_mono hinner).trans ?_
  have hmeas_int : Measurable (fun u : unitInterval ↦
      ENNReal.ofReal ((u : ℝ) ^ 2 + (1 - (u : ℝ)) ^ 2) * edist P Q) := by fun_prop
  have hη_meas : AEMeasurable (fun a : unitInterval × Bool ↦
      ENNReal.ofReal ((a.1 : ℝ) ^ 2 + (1 - (a.1 : ℝ)) ^ 2) * edist P Q) η :=
    (hmeas_int.comp measurable_fst).aemeasurable
  dsimp only [η]
  rw [lintegral_prod _ hη_meas]
  simp_rw [lintegral_const, measure_univ, mul_one]
  rw [lintegral_mul_const _ (by fun_prop)]
  have hval : ∫⁻ u : unitInterval, ENNReal.ofReal ((u : ℝ) ^ 2 + (1 - (u : ℝ)) ^ 2) ∂volume =
      ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
    have hint : Integrable (fun u : unitInterval ↦ (u : ℝ) ^ 2 + (1 - (u : ℝ)) ^ 2) volume :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)),
      integral_unitInterval_sq_add_one_sub_sq, ENNReal.ofReal_eq_coe_nnreal (by norm_num)]
    rfl
  rw [hval]

/-- `Permuton.blockGlueLaw p` is a `(2 / 3)`-contraction on
`TauCeti.WassersteinSpace 1 Permuton.w1Subspace`. -/
theorem contractingWith_blockGlueLaw (p : unitInterval) :
    ContractingWith (2 / 3 : ℝ≥0) (blockGlueLaw p) :=
  ⟨by norm_num, edist_blockGlueLaw_le p⟩

/-- Canonical unique fixed point of `Permuton.blockGlueLaw p`, representing the law of the
recursive separable permuton of parameter `p`. -/
def fixedPointBlockGlueLaw (p : unitInterval) : TauCeti.WassersteinSpace 1 w1Subspace :=
  (contractingWith_blockGlueLaw p).fixedPoint (blockGlueLaw p)

/-- `fixedPointBlockGlueLaw p` is a fixed point of `Permuton.blockGlueLaw p`. -/
theorem fixedPointBlockGlueLaw_isFixedPt (p : unitInterval) :
    blockGlueLaw p (fixedPointBlockGlueLaw p) = fixedPointBlockGlueLaw p :=
  (contractingWith_blockGlueLaw p).fixedPoint_isFixedPt

/-- Existence and uniqueness of the fixed point of `Permuton.blockGlueLaw p`. -/
theorem existsUnique_fixedPoint_blockGlueLaw (p : unitInterval) :
    ∃! P : TauCeti.WassersteinSpace 1 w1Subspace, blockGlueLaw p P = P :=
  ⟨fixedPointBlockGlueLaw p, fixedPointBlockGlueLaw_isFixedPt p,
    fun _ hP ↦ (contractingWith_blockGlueLaw p).fixedPoint_unique hP⟩

/-- Non-vacuity witness for block gluing: skew-gluing `Permuton.id` with itself differs from
`Permuton.id`. -/
theorem blockGlue_id_false_ne_id :
    blockGlue (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) false Permuton.id Permuton.id ≠
      Permuton.id := by
  intro heq
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 2 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have h1 : (Permuton.id).toMeasure S = 0 := by
    rw [Permuton.id_def, Measure.map_apply (by fun_prop) hS]
    have hpre : (fun u : ℝ ↦ (u, u)) ⁻¹' S = {(1 / 2 : ℝ)} := by
      ext x
      simp only [mem_preimage, S, mem_prod, mem_Icc, mem_singleton_iff]
      constructor <;> intro h <;> [linarith; (subst h; norm_num)]
    rw [hpre, measure_singleton]
  have h2 : (blockGlue (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) false
      Permuton.id Permuton.id).toMeasure S = 1 / 2 := by
    rw [toMeasure_blockGlue_false, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hterm1 : (Permuton.id.toMeasure.map
        (fun p : ℝ × ℝ ↦ ((1 / 2 : ℝ) * p.1, (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * p.2))) S = 1 := by
      rw [Measure.map_apply (by fun_prop) hS, Permuton.id_def, Measure.map_apply (by fun_prop)
        (hS.preimage (by fun_prop))]
      have hpre : (fun u : ℝ ↦ (u, u)) ⁻¹' ((fun p : ℝ × ℝ ↦
            ((1 / 2 : ℝ) * p.1, (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ) * p.2)) ⁻¹' S) =
          Set.Icc (0 : ℝ) 1 := by
        ext x
        simp only [mem_preimage, S, mem_prod, mem_Icc]
        constructor <;> intro h <;> [exact ⟨by linarith, by linarith⟩;
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩]
      rw [hpre, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc, inter_self,
        Real.volume_Icc]
      norm_num
    have hterm2 : (Permuton.id.toMeasure.map (fun p : ℝ × ℝ ↦
        ((1 / 2 : ℝ) + (1 - (1 / 2 : ℝ)) * p.1, (1 - (1 / 2 : ℝ)) * p.2))) S = 0 := by
      rw [Measure.map_apply (by fun_prop) hS, Permuton.id_def, Measure.map_apply (by fun_prop)
        (hS.preimage (by fun_prop))]
      have hpre : (fun u : ℝ ↦ (u, u)) ⁻¹' ((fun p : ℝ × ℝ ↦
            ((1 / 2 : ℝ) + (1 - (1 / 2 : ℝ)) * p.1, (1 - (1 / 2 : ℝ)) * p.2)) ⁻¹' S) = ∅ := by
        ext x; simp only [mem_preimage, S, mem_prod, mem_Icc, mem_empty_iff_false, iff_false]
        intro h; linarith
      rw [hpre, measure_empty]
    simp only [hterm1, hterm2, mul_one, mul_zero, add_zero, ENNReal.ofReal_div_of_pos zero_lt_two]
    norm_num
  have hmeas := congrArg (fun ρ : Permuton ↦ ρ.toMeasure S) heq
  rw [h1, h2] at hmeas
  norm_num at hmeas

end Permuton

end ProbabilityTheory
