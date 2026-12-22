module

public import PaperLib.InformationTheory.KullbackLeibler.Transport
public import TauCeti.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Product
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Talagrand's Quadratic Transportation–Entropy Inequality

This file formalizes Talagrand's quadratic transportation–entropy inequality `T₂(c)`, proves its
exact tensorization on finite `ℓ²`-products of standard Borel spaces, and establishes Talagrand's
theorem unconditionally under standard Lean axioms for univariate and multivariate Gaussian
measures, together
with exact shift-calibration equality and sharpness witnesses.

## Main declarations

- `InformationTheory.HasQuadraticTransportEntropy`: the quadratic transportation–entropy predicate
  `T₂(c)` (`W₂(μ, ν) ^ 2 ≤ 2 * c * klDiv μ ν` for probability measures `μ` with `klDiv μ ν ≠ ∞`).
- `InformationTheory.HasQuadraticTransportEntropy.hasTransportEntropy`: hierarchy `T₂(c) ⟹ T₁(c)`.
- `InformationTheory.HasQuadraticTransportEntropy.map`: pushforward under `L`-Lipschitz maps with
  constant `L ^ 2 * c`.
- `InformationTheory.HasQuadraticTransportEntropy.prod_toLp_two`,
  `InformationTheory.hasQuadraticTransportEntropy_pi_toLp_two_fin`,
  `InformationTheory.hasQuadraticTransportEntropy_pi_toLp_two`,
  `InformationTheory.hasQuadraticTransportEntropy_pi_euclideanSpace`: exact tensorization of
  `T₂(c)` on binary and finite `ℓ²`-products.
- `InformationTheory.hasQuadraticTransportEntropy_gaussianReal_zero_one`: Talagrand's `T₂(1)`
  inequality for `gaussianReal 0 1` via monotone transport (`F_μ⁻¹ ∘ Φ`), Gaussian integration by
  parts, continuous compactly-perturbed approximation, and weak lower semicontinuity of `W₂`.
- `InformationTheory.hasQuadraticTransportEntropy_gaussianReal`,
  `InformationTheory.hasQuadraticTransportEntropy_stdGaussian`,
  `InformationTheory.wassersteinEDist_two_sq_le_two_mul_klDiv_stdGaussian`: general univariate
  `T₂(v)` and multivariate `stdGaussian E` `T₂(1)` inequalities.
- `InformationTheory.wassersteinEDist_two_gaussianReal_same_var`,
  `InformationTheory.wassersteinEDist_two_sq_gaussianReal_eq_two_mul_klDiv`,
  `InformationTheory.hasQuadraticTransportEntropy_gaussianReal_iff`,
  `InformationTheory.not_hasQuadraticTransportEntropy_gaussianReal_zero_two_one`: exact shift
  calibration, equality witness, and sharpness characterization `T₂(c) ↔ v ≤ c`.

## References

* Thomas A. Courtade, Max Fathi, *HWI inequalities in discrete spaces via couplings*,
  arXiv:2312.01368 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

section Basic

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- A measure `ν` on a pseudometric measurable space `X` satisfies Talagrand's quadratic
transportation–entropy inequality `T₂(c)` (`c : ℝ≥0`) if for every probability measure `μ` on `X`
with `klDiv μ ν ≠ ∞`, `TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤ 2 * c * klDiv μ ν`. Restricting to
`klDiv μ ν ≠ ∞` avoids the `0 * ∞ = 0` degeneracy in `ℝ≥0∞` at `c = 0`. -/
def HasQuadraticTransportEntropy (ν : Measure X) (c : ℝ≥0) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → klDiv μ ν ≠ ∞ →
    TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν

/-- Definitional unfolding of `InformationTheory.HasQuadraticTransportEntropy`. -/
theorem hasQuadraticTransportEntropy_def (ν : Measure X) (c : ℝ≥0) :
    HasQuadraticTransportEntropy ν c = (∀ μ : Measure X, IsProbabilityMeasure μ → klDiv μ ν ≠ ∞ →
      TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν) := by rfl

/-- Logical characterization of `InformationTheory.HasQuadraticTransportEntropy`. -/
@[simp, grind =]
theorem hasQuadraticTransportEntropy_iff {ν : Measure X} {c : ℝ≥0} :
    HasQuadraticTransportEntropy ν c ↔ ∀ μ : Measure X, IsProbabilityMeasure μ → klDiv μ ν ≠ ∞ →
      TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν := by rfl

/-- Applying `HasQuadraticTransportEntropy ν c` to a probability measure `μ` with `klDiv μ ν ≠ ∞`
bounds `TauCeti.wassersteinEDist 2 μ ν ^ 2` by `2 * c * klDiv μ ν`. -/
theorem HasQuadraticTransportEntropy.wassersteinEDist_sq_le {ν : Measure X} {c : ℝ≥0}
    (h : HasQuadraticTransportEntropy ν c) (μ : Measure X) [IsProbabilityMeasure μ]
    (hkl : klDiv μ ν ≠ ∞) :
    TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν :=
  h μ inferInstance hkl

/-- Monotonicity of `HasQuadraticTransportEntropy` in `c`: if `ν` satisfies `T₂(c₁)` and
`c₁ ≤ c₂`, then `ν` satisfies `T₂(c₂)`. -/
theorem HasQuadraticTransportEntropy.mono {ν : Measure X} {c₁ c₂ : ℝ≥0}
    (h : HasQuadraticTransportEntropy ν c₁) (hc : c₁ ≤ c₂) :
    HasQuadraticTransportEntropy ν c₂ := fun μ hμ hkl ↦
  (h μ hμ hkl).trans (by gcongr)

/-- When `0 < c`, `HasQuadraticTransportEntropy ν c` yields
`TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤ 2 * c * klDiv μ ν` unconditionally for every probability
measure `μ` on `X`, including when `klDiv μ ν = ∞`. -/
theorem HasQuadraticTransportEntropy.wassersteinEDist_sq_le_of_pos {ν : Measure X} {c : ℝ≥0}
    (h : HasQuadraticTransportEntropy ν c) (hc : 0 < c) (μ : Measure X) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν := by
  by_cases hkl : klDiv μ ν = ∞
  · rw [hkl, ENNReal.mul_top (mul_ne_zero two_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne'))]
    exact le_top
  · exact h μ inferInstance hkl

/-- Hierarchy of transportation–entropy inequalities (`T₂(c) ⟹ T₁(c)`): since `W₁ ≤ W₂` on
probability measures, any measure `ν` satisfying `HasQuadraticTransportEntropy ν c` also satisfies
`HasTransportEntropy ν c`. -/
theorem HasQuadraticTransportEntropy.hasTransportEntropy {ν : Measure X} {c : ℝ≥0}
    (h : HasQuadraticTransportEntropy ν c) : HasTransportEntropy ν c :=
  hasTransportEntropy_iff.mpr fun μ hμ hkl ↦
    (pow_le_pow_left (TauCeti.wassersteinEDist_mono_exponent one_le_two μ ν) 2).trans
      (h μ hμ hkl)

/-- When the extended ground distance on `X × X` is measurable, every Dirac probability measure
`Measure.dirac x₀` satisfies `T₂(0)`. -/
theorem hasQuadraticTransportEntropy_dirac_zero (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (x₀ : X) : HasQuadraticTransportEntropy (Measure.dirac x₀) 0 := by
  intro μ hμ hkl
  have hac : μ ≪ Measure.dirac x₀ := (klDiv_ne_top_iff.mp hkl).1
  have hμ_eq : μ = Measure.dirac x₀ := by
    ext s hs
    by_cases hx : x₀ ∈ s
    · have hμc : μ sᶜ = 0 := hac (by rw [Measure.dirac_apply' x₀ hs.compl]; simp [hx])
      have huniv : μ s + μ sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
      rw [hμc, add_zero] at huniv; rw [huniv, Measure.dirac_apply' x₀ hs]; simp [hx]
    · have hs0 : Measure.dirac x₀ s = 0 := by rw [Measure.dirac_apply' x₀ hs]; simp [hx]
      rw [hac hs0, hs0]
  rw [hμ_eq, TauCeti.wassersteinEDist_self_of_measurable_edist hd 2 (Measure.dirac x₀)]; simp

/-- When the extended ground distance on `X × X` is measurable, every Dirac probability measure
`Measure.dirac x₀` satisfies `T₂(c)` for all `c : ℝ≥0`. -/
theorem hasQuadraticTransportEntropy_dirac (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (x₀ : X) (c : ℝ≥0) : HasQuadraticTransportEntropy (Measure.dirac x₀) c :=
  (hasQuadraticTransportEntropy_dirac_zero hd x₀).mono zero_le

/-- Functoriality of `T₂(c)` under Lipschitz pushforwards: if `ν` is a probability measure on `X`
satisfying `HasQuadraticTransportEntropy ν c`, `g : X → Y` is measurable and `L`-Lipschitz, and
the extended distance on `Y × Y` is measurable, then `ν.map g` satisfies
`HasQuadraticTransportEntropy (ν.map g) (L ^ 2 * c)`. -/
theorem HasQuadraticTransportEntropy.map {ν : Measure X} [IsProbabilityMeasure ν]
    {c L : ℝ≥0} {g : X → Y} (hν : HasQuadraticTransportEntropy ν c)
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hg : Measurable g)
    (hLip : LipschitzWith L g) :
    HasQuadraticTransportEntropy (ν.map g) (L ^ 2 * c) := by
  intro μ' hμ'prob hkl'
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hac : μ' ≪ ν.map g := (klDiv_ne_top_iff.mp hkl').1
  let μ : Measure X := ν.fitLaw g μ'
  have hmap : μ.map g = μ' := Measure.map_fitLaw_of_absolutelyContinuous hg hac
  have hμprob : IsProbabilityMeasure μ := ⟨by
    rw [← preimage_univ (f := g), ← Measure.map_apply hg MeasurableSet.univ, hmap, measure_univ]⟩
  have hkl_eq : klDiv μ ν = klDiv μ' (ν.map g) := TauCeti.klDiv_fitLaw hg hac
  have hw : TauCeti.wassersteinEDist 2 μ' (ν.map g) ≤
      (L : ℝ≥0∞) * TauCeti.wassersteinEDist 2 μ ν :=
    hmap ▸ TauCeti.wassersteinEDist_map_le_mul hdY hg hLip μ ν
  calc TauCeti.wassersteinEDist 2 μ' (ν.map g) ^ 2
      ≤ ((L : ℝ≥0∞) * TauCeti.wassersteinEDist 2 μ ν) ^ 2 := pow_le_pow_left hw 2
    _ = (L : ℝ≥0∞) ^ 2 * TauCeti.wassersteinEDist 2 μ ν ^ 2 := mul_pow _ _ 2
    _ ≤ (L : ℝ≥0∞) ^ 2 * (2 * (c : ℝ≥0∞) * klDiv μ ν) :=
        mul_le_mul_right (hν μ hμprob (hkl_eq.symm ▸ hkl')) _
    _ = 2 * ((L ^ 2 * c : ℝ≥0) : ℝ≥0∞) * klDiv μ' (ν.map g) := by
        rw [hkl_eq]; push_cast; ring

end Basic

section Tensorization

private lemma isProb_map_toLp {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (p : ℝ≥0∞) : IsProbabilityMeasure (μ.map (WithLp.toLp p)) :=
  (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp p α).aemeasurable).mpr inferInstance

private lemma standardBorelSpace_withLp {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]
    (p : ℝ≥0∞) : StandardBorelSpace (WithLp p α) := by
  let _ := upgradeStandardBorel α
  let τ : TopologicalSpace (WithLp p α) :=
    TopologicalSpace.induced (WithLp.ofLp : WithLp p α → α) inferInstance
  let _ : TopologicalSpace (WithLp p α) := τ
  have hhomeo : Homeomorph (WithLp p α) α :=
    { toEquiv := WithLp.equiv p α, continuous_toFun := continuous_induced_dom,
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  refine ⟨τ, ⟨by
    change MeasurableSpace.comap (WithLp.ofLp : WithLp p α → α) _ = borel _
    rw [eq_borel_upgradeStandardBorel (α := α), borel_comap]⟩, hhomeo.isClosedEmbedding.polishSpace⟩

/-- **Binary tensorization of Talagrand's inequality `T₂(c)`**: on standard Borel second-countable
pseudometric spaces `X` and `Y`, if probability measures `ν₁` on `X` and `ν₂` on `Y` have finite
second moments and satisfy `HasQuadraticTransportEntropy ν₁ c` and
`HasQuadraticTransportEntropy ν₂ c`, then their product `(ν₁.prod ν₂).map (WithLp.toLp 2)` on the
`ℓ²`-product space `WithLp 2 (X × Y)` also satisfies `HasQuadraticTransportEntropy · c` with the
exact same constant `c`. -/
theorem HasQuadraticTransportEntropy.prod_toLp_two {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [StandardBorelSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [StandardBorelSpace Y]
    {ν₁ : Measure X} {ν₂ : Measure Y} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁_mom : TauCeti.HasFiniteMoment 2 ν₁) (hν₂_mom : TauCeti.HasFiniteMoment 2 ν₂)
    {c : ℝ≥0} (h₁ : HasQuadraticTransportEntropy ν₁ c) (h₂ : HasQuadraticTransportEntropy ν₂ c) :
    HasQuadraticTransportEntropy ((ν₁.prod ν₂).map (WithLp.toLp 2)) c := by
  have : Nonempty X := ν₁.nonempty_of_neZero
  have : Nonempty Y := ν₂.nonempty_of_neZero
  have : StandardBorelSpace (WithLp 2 (X × Y)) := standardBorelSpace_withLp 2
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  intro μ hμprob hkl
  let μ' : Measure (X × Y) := μ.map WithLp.ofLp
  have : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff
      (WithLp.measurable_ofLp 2 (X × Y)).aemeasurable).mpr hμprob
  have hμ_eq : μ'.map (WithLp.toLp 2) = μ := by
    rw [Measure.map_map (WithLp.measurable_toLp 2 _) (WithLp.measurable_ofLp 2 _)]
    simp [Function.comp_def]
  have hkl_eq : klDiv μ' (ν₁.prod ν₂) = klDiv μ ((ν₁.prod ν₂).map (WithLp.toLp 2)) := by
    have h1 := hμ_eq ▸ klDiv_map_le (μ := μ') (ν := ν₁.prod ν₂) (WithLp.measurable_toLp 2 (X × Y))
    have h2 := klDiv_map_le (μ := μ) (ν := (ν₁.prod ν₂).map (WithLp.toLp 2))
      (WithLp.measurable_ofLp 2 (X × Y))
    rw [Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)] at h2
    exact le_antisymm (by simpa [Function.comp_def] using h2) h1
  have hkl' : klDiv μ' (ν₁.prod ν₂) ≠ ∞ := hkl_eq.symm ▸ hkl
  have hdis : μ' = μ'.fst ⊗ₘ μ'.condKernel := (μ'.disintegrate μ'.condKernel).symm
  have hchain : klDiv μ' (ν₁.prod ν₂) =
      klDiv μ'.fst ν₁ + ∫⁻ x, klDiv (μ'.condKernel x) ν₂ ∂μ'.fst := by
    rw [← Measure.compProd_const]
    simpa [← hdis] using TauCeti.klDiv_compProd_eq_add_lintegral (μ := μ'.fst) (ν := ν₁)
      (κ := μ'.condKernel) (η := Kernel.const X ν₂)
  have hkl_fst : klDiv μ'.fst ν₁ ≠ ∞ := fun h ↦ hkl' (by rw [hchain, h, top_add])
  have hkl_int : ∫⁻ x, klDiv (μ'.condKernel x) ν₂ ∂μ'.fst ≠ ∞ :=
    fun h ↦ hkl' (by rw [hchain, h, add_top])
  have hkl_ae : ∀ᵐ x ∂μ'.fst, klDiv (μ'.condKernel x) ν₂ ≠ ∞ :=
    (ae_lt_top (Kernel.measurable_klDiv μ'.condKernel (Kernel.const X ν₂)) hkl_int).mono
      fun _ h ↦ h.ne
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ := by
    obtain ⟨x₀, _⟩ := TauCeti.hasFiniteMoment_def.mp hν₁_mom
    obtain ⟨y₀, hy₀⟩ := TauCeti.hasFiniteMoment_def.mp hν₂_mom
    have hw₁_ne : TauCeti.wassersteinEDist 2 μ'.fst ν₁ ≠ ∞ := fun htop ↦ by
      have hsq := h₁ μ'.fst inferInstance hkl_fst
      rw [htop, show (∞ : ℝ≥0∞) ^ 2 = ∞ by norm_num] at hsq
      exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
        hkl_fst) (top_le_iff.mp hsq)
    have hfst_edist : ∫⁻ x, edist x₀ x ^ (2 : ℝ) ∂μ'.fst ≠ ∞ := by
      have hfst_mom : TauCeti.HasFiniteMoment 2 μ'.fst :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
          hν₁_mom).mpr (by rwa [TauCeti.wassersteinEDist_comm measurable_edist])
      simpa using (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
        ENNReal.ofNat_ne_top x₀ μ'.fst).mp hfst_mom
    have hν₂_w_ne : TauCeti.wassersteinEDist 2 (Measure.dirac y₀) ν₂ ≠ ∞ :=
      (TauCeti.memLp_edist_iff_wassersteinEDist_dirac_ne_top measurable_edist y₀ ν₂).mp hy₀
    have hsnd_edist : ∫⁻ p : X × Y, edist y₀ p.2 ^ (2 : ℝ) ∂μ' ≠ ∞ := by
      rw [hdis, Measure.lintegral_compProd (by fun_prop)]
      have hpt : ∀ᵐ x ∂μ'.fst, ∫⁻ y, edist y₀ y ^ (2 : ℝ) ∂(μ'.condKernel x) ≤
          2 * (TauCeti.wassersteinEDist 2 (Measure.dirac y₀) ν₂ ^ 2 +
            2 * (c : ℝ≥0∞) * klDiv (μ'.condKernel x) ν₂) := by
        filter_upwards [hkl_ae] with x hx
        have htri : TauCeti.wassersteinEDist 2 (Measure.dirac y₀) (μ'.condKernel x) ≤
            TauCeti.wassersteinEDist 2 (Measure.dirac y₀) ν₂ +
              TauCeti.wassersteinEDist 2 (μ'.condKernel x) ν₂ := by
          rw [TauCeti.wassersteinEDist_comm measurable_edist 2 (μ'.condKernel x) ν₂]
          exact TauCeti.wassersteinEDist_triangle measurable_edist one_le_two _ ν₂ _
        rw [show (∫⁻ y, edist y₀ y ^ (2 : ℝ) ∂(μ'.condKernel x)) =
            TauCeti.wassersteinEDist 2 (Measure.dirac y₀) (μ'.condKernel x) ^ 2 by
          rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 2 y₀ (μ'.condKernel x)]
          simpa [ENNReal.rpow_two] using (TauCeti.eLpNorm_rpow_eq_lintegral (μ := μ'.condKernel x)
            two_ne_zero ENNReal.ofNat_ne_top (measurable_edist_right (x := y₀)).aemeasurable).symm]
        have hsq (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
          rcases eq_or_ne a ∞ with rfl | ha; · simp
          rcases eq_or_ne b ∞ with rfl | hb; · simp
          rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
            ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a.toReal - b.toReal)])
        exact (pow_le_pow_left htri 2).trans ((hsq _ _).trans (by
          gcongr; exact h₂ (μ'.condKernel x) inferInstance hx))
      refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hpt)
      rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left measurable_const,
        lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top <| ENNReal.add_ne_top.mpr
        ⟨ENNReal.pow_ne_top hν₂_w_ne,
          ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hkl_int⟩
    rw [← hμ_eq, TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top (WithLp.toLp 2 (x₀, y₀)),
      lintegral_map (by fun_prop) (WithLp.measurable_toLp 2 (X × Y)),
      show (fun p : X × Y ↦ edist (WithLp.toLp 2 (x₀, y₀)) (WithLp.toLp 2 p) ^
        (2 : ℝ≥0∞).toReal) = fun p ↦ edist x₀ p.1 ^ (2 : ℝ) + edist y₀ p.2 ^ (2 : ℝ) by
        ext p; simpa using TauCeti.edist_toLp_rpow (p := (2 : ℝ≥0∞)) (by norm_num) (x₀, y₀) p,
      lintegral_add_left (by fun_prop),
      show (∫⁻ p : X × Y, edist x₀ p.1 ^ (2 : ℝ) ∂μ') = ∫⁻ x : X, edist x₀ x ^ (2 : ℝ) ∂μ'.fst by
        rw [Measure.fst, lintegral_map (by fun_prop) measurable_fst]]
    exact ENNReal.add_ne_top.mpr ⟨hfst_edist, hsnd_edist⟩
  have hν_mom : TauCeti.HasFiniteMoment 2 ((ν₁.prod ν₂).map (WithLp.toLp 2)) :=
    (TauCeti.hasFiniteMoment_map_toLp_prod_iff (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
      measurable_edist measurable_edist).mpr ⟨hν₁_mom, hν₂_mom⟩
  let κ : Kernel X (WithLp 2 (X × Y)) := (Kernel.id ×ₖ μ'.condKernel).map (WithLp.toLp 2)
  let η : Kernel X (WithLp 2 (X × Y)) := (Kernel.id ×ₖ Kernel.const X ν₂).map (WithLp.toLp 2)
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ (WithLp.measurable_toLp 2 (X × Y))
  have : IsMarkovKernel η := Kernel.IsMarkovKernel.map _ (WithLp.measurable_toLp 2 (X × Y))
  have hκ_comp : κ ∘ₘ μ'.fst = μ := by
    rw [← Measure.map_comp _ _ (WithLp.measurable_toLp 2 _), ← Measure.compProd_eq_comp_prod,
      ← hdis, hμ_eq]
  have hη_comp : η ∘ₘ ν₁ = (ν₁.prod ν₂).map (WithLp.toLp 2) := by
    rw [← Measure.map_comp _ _ (WithLp.measurable_toLp 2 _), ← Measure.compProd_eq_comp_prod,
      Measure.compProd_const]
  have h_coupling_bound (γ : Measure (X × X)) (hγ : TauCeti.IsCoupling γ μ'.fst ν₁) :
      TauCeti.wassersteinEDist 2 μ ((ν₁.prod ν₂).map (WithLp.toLp 2)) ^ 2 ≤
        eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 γ ^ 2 +
          2 * (c : ℝ≥0∞) * ∫⁻ x, klDiv (μ'.condKernel x) ν₂ ∂μ'.fst := by
    let g : X × X → ℝ≥0∞ := fun z ↦
      (edist z.1 z.2 ^ 2 + 2 * (c : ℝ≥0∞) * klDiv (μ'.condKernel z.1) ν₂) ^ (1 / 2 : ℝ)
    have hg_meas : Measurable g :=
      ((measurable_edist.pow_const 2).add (((Kernel.measurable_klDiv μ'.condKernel
        (Kernel.const X ν₂)).comp measurable_fst).const_mul _)).pow_const _
    have hpt : ∀ᵐ z ∂γ, TauCeti.wassersteinEDist 2 (κ z.1) (η z.2) ≤ g z := by
      filter_upwards [hγ.measurePreserving_fst.quasiMeasurePreserving.ae hkl_ae] with z hz
      have hr : TauCeti.wassersteinEDist 2 (κ z.1) (η z.2) ^ (2 : ℝ) =
          edist z.1 z.2 ^ (2 : ℝ) +
            TauCeti.wassersteinEDist 2 (μ'.condKernel z.1) ν₂ ^ (2 : ℝ) := by
        rw [Kernel.map_apply _ (WithLp.measurable_toLp 2 _), Kernel.prod_apply, Kernel.id_apply,
          Kernel.map_apply _ (WithLp.measurable_toLp 2 _), Kernel.prod_apply, Kernel.id_apply,
          Kernel.const_apply]
        simpa [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero] using
          TauCeti.wassersteinEDist_map_toLp_prod_rpow (p := (2 : ℝ≥0∞))
            (μ₁ := Measure.dirac z.1) (ν₁ := Measure.dirac z.2) (μ₂ := μ'.condKernel z.1) (ν₂ := ν₂)
            ENNReal.ofNat_ne_top measurable_edist measurable_edist
      rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num), hr]
      simp only [g, one_div, ENNReal.rpow_inv_rpow two_ne_zero, ENNReal.rpow_two]
      gcongr; exact h₂ (μ'.condKernel z.1) inferInstance hz
    have hkern := TauCeti.wassersteinEDist_comp_le_eLpNorm one_le_two ENNReal.ofNat_ne_top
      (hκ_comp.symm ▸ hμ_mom) (hη_comp.symm ▸ hν_mom) hγ hpt
    rw [hκ_comp, hη_comp] at hkern
    refine (pow_le_pow_left hkern 2).trans_eq ?_
    rw [show eLpNorm g 2 γ ^ 2 = ∫⁻ z, g z ^ (2 : ℝ) ∂γ by
      simpa [ENNReal.rpow_two] using TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (μ := γ)
        two_ne_zero ENNReal.ofNat_ne_top hg_meas.aemeasurable]
    simp_rw [show ∀ z, g z ^ (2 : ℝ) =
      edist z.1 z.2 ^ 2 + 2 * (c : ℝ≥0∞) * klDiv (μ'.condKernel z.1) ν₂ from
      fun z ↦ by simp [g, one_div, ENNReal.rpow_inv_rpow two_ne_zero]]
    rw [lintegral_add_left (by fun_prop),
      show (∫⁻ z, edist z.1 z.2 ^ 2 ∂γ) = eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 γ ^ 2 by
        simpa [ENNReal.rpow_two] using (TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (μ := γ)
          two_ne_zero ENNReal.ofNat_ne_top (measurable_edist (α := X)).aemeasurable).symm,
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)]
    congr 2
    simpa [Function.comp_def] using hγ.measurePreserving_fst.lintegral_comp
      (f := fun x ↦ klDiv (μ'.condKernel x) ν₂)
      (Kernel.measurable_klDiv μ'.condKernel (Kernel.const X ν₂))
  have hw_le_add : TauCeti.wassersteinEDist 2 μ ((ν₁.prod ν₂).map (WithLp.toLp 2)) ^ 2 ≤
      TauCeti.wassersteinEDist 2 μ'.fst ν₁ ^ 2 +
        2 * (c : ℝ≥0∞) * ∫⁻ x, klDiv (μ'.condKernel x) ν₂ ∂μ'.fst := by
    set a := TauCeti.wassersteinEDist 2 μ'.fst ν₁
    set k := 2 * (c : ℝ≥0∞) * ∫⁻ x, klDiv (μ'.condKernel x) ν₂ ∂μ'.fst
    rcases eq_or_ne a ∞ with ha | ha
    · rw [ha]; simp
    · have ha' : Tendsto (fun n : ℕ ↦ a + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 a) := by
        simpa [add_zero] using tendsto_const_nhds.add
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat)
      have htend : Tendsto (fun n : ℕ ↦ (a + ENNReal.ofReal (1 / ((n : ℝ) + 1))) ^ 2 + k)
          atTop (𝓝 (a ^ 2 + k)) :=
        (((ENNReal.continuous_pow 2).add continuous_const).continuousAt.tendsto).comp ha'
      refine ge_of_tendsto htend (.of_forall fun n ↦ ?_)
      obtain ⟨γ, hγ, hγlt⟩ := TauCeti.wassersteinEDist_lt_iff.mp
        (ENNReal.lt_add_right ha
          (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).ne')
      exact (h_coupling_bound γ hγ).trans (by gcongr)
  calc TauCeti.wassersteinEDist 2 μ ((ν₁.prod ν₂).map (WithLp.toLp 2)) ^ 2
      ≤ TauCeti.wassersteinEDist 2 μ'.fst ν₁ ^ 2 +
          2 * (c : ℝ≥0∞) * ∫⁻ x, klDiv (μ'.condKernel x) ν₂ ∂μ'.fst := hw_le_add
    _ ≤ 2 * (c : ℝ≥0∞) * klDiv μ'.fst ν₁ +
          2 * (c : ℝ≥0∞) * ∫⁻ x, klDiv (μ'.condKernel x) ν₂ ∂μ'.fst := by
        gcongr; exact h₁ μ'.fst inferInstance hkl_fst
    _ = 2 * (c : ℝ≥0∞) * klDiv μ ((ν₁.prod ν₂).map (WithLp.toLp 2)) := by
        rw [← mul_add, ← hchain, hkl_eq]

private abbrev finSuccPiLpMap {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)] :
    WithLp 2 (X 0 × PiLp 2 (fun j : Fin n ↦ X (Fin.succAbove 0 j))) → PiLp 2 X :=
  fun w ↦ WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove X 0).symm (w.fst, w.snd.ofLp))

private lemma finSuccPiLpMap_measurable {n : ℕ} (X : Fin (n + 1) → Type*)
    [∀ i, MeasurableSpace (X i)] : Measurable (finSuccPiLpMap X) :=
  (WithLp.measurable_toLp 2 _).comp <| (MeasurableEquiv.piFinSuccAbove X 0).symm.measurable.comp <|
    (measurable_fst.comp (WithLp.measurable_ofLp 2 _)).prodMk
      ((WithLp.measurable_ofLp 2 _).comp (measurable_snd.comp (WithLp.measurable_ofLp 2 _)))

private lemma finSuccPiLpMap_isometry {n : ℕ} (X : Fin (n + 1) → Type*)
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)] :
    Isometry (finSuccPiLpMap X) := fun w₁ w₂ ↦ by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine ENNReal.rpow_left_injective hp.ne' ?_
  dsimp only
  rw [PiLp.edist_eq_sum hp, one_div, ENNReal.rpow_inv_rpow hp.ne', Fin.sum_univ_succAbove _ 0]
  have happ0 (p : X 0 × (∀ j : Fin n, X (Fin.succAbove 0 j))) :
      (MeasurableEquiv.piFinSuccAbove X 0).symm p 0 = p.1 :=
    congrArg Prod.fst ((MeasurableEquiv.piFinSuccAbove X 0).apply_symm_apply p)
  have happs (p : X 0 × (∀ j : Fin n, X (Fin.succAbove 0 j))) (j : Fin n) :
      (MeasurableEquiv.piFinSuccAbove X 0).symm p (Fin.succAbove 0 j) = p.2 j :=
    congrFun (congrArg Prod.snd ((MeasurableEquiv.piFinSuccAbove X 0).apply_symm_apply p)) j
  rw [show (finSuccPiLpMap X w₁).ofLp 0 = w₁.fst from happ0 _,
    show (finSuccPiLpMap X w₂).ofLp 0 = w₂.fst from happ0 _,
    show (∑ j : Fin n, edist ((finSuccPiLpMap X w₁).ofLp (Fin.succAbove 0 j))
        ((finSuccPiLpMap X w₂).ofLp (Fin.succAbove 0 j)) ^ (2 : ℝ≥0∞).toReal) =
      edist w₁.snd w₂.snd ^ (2 : ℝ≥0∞).toReal by
      rw [PiLp.edist_eq_sum hp, one_div, ENNReal.rpow_inv_rpow hp.ne']
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show (finSuccPiLpMap X w₁).ofLp (Fin.succAbove 0 j) = w₁.snd.ofLp j from happs _ j,
          show (finSuccPiLpMap X w₂).ofLp (Fin.succAbove 0 j) = w₂.snd.ofLp j from happs _ j],
    ← TauCeti.edist_toLp_rpow hp (w₁.fst, w₁.snd) (w₂.fst, w₂.snd)]
  rfl

private lemma finSuccPiLpMap_map_eq {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (ν i)] :
    (((ν 0).prod ((Measure.pi fun j : Fin n ↦ ν (Fin.succAbove 0 j)).map (WithLp.toLp 2))).map
      (WithLp.toLp 2)).map (finSuccPiLpMap X) = (Measure.pi ν).map (WithLp.toLp 2) := by
  have hprod_map :
      (ν 0).prod ((Measure.pi fun j : Fin n ↦ ν (Fin.succAbove 0 j)).map (WithLp.toLp 2)) =
      ((ν 0).prod (Measure.pi fun j : Fin n ↦ ν (Fin.succAbove 0 j))).map
        (Prod.map id (WithLp.toLp 2)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (WithLp.measurable_toLp 2 _), Measure.map_id]
  rw [hprod_map, Measure.map_map (finSuccPiLpMap_measurable X) (WithLp.measurable_toLp 2 _),
    Measure.map_map ((finSuccPiLpMap_measurable X).comp (WithLp.measurable_toLp 2 _))
      (measurable_id.prodMap (WithLp.measurable_toLp 2 _)),
    show ((finSuccPiLpMap X ∘ WithLp.toLp 2) ∘ Prod.map id (WithLp.toLp 2)) =
      WithLp.toLp 2 ∘ (MeasurableEquiv.piFinSuccAbove X 0).symm by ext ⟨x0, xs⟩ i; rfl,
    ← Measure.map_map (WithLp.measurable_toLp 2 _)
      (MeasurableEquiv.piFinSuccAbove X 0).symm.measurable,
    (measurePreserving_piFinSuccAbove ν 0).symm.map_eq]

private lemma hasFiniteMoment_two_piLp_fin :
    ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
      [∀ i, BorelSpace (X i)] [∀ i, SecondCountableTopology (X i)]
      {ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i, TauCeti.HasFiniteMoment 2 (ν i)) →
      TauCeti.HasFiniteMoment 2 ((Measure.pi ν).map (WithLp.toLp 2))
  | 0, X, _, _, _, _, ν, _, _ => by
    have : Unique (PiLp 2 X) := (WithLp.equiv 2 (∀ i, X i)).unique
    have := isProb_map_toLp (Measure.pi ν) 2
    exact TauCeti.hasFiniteMoment_def.mpr ⟨default, MemLp.of_eNorm_bound (C := 0)
      measurable_edist_right.aestronglyMeasurable ENNReal.zero_ne_top
      (.of_forall fun y ↦ by simp [Subsingleton.elim y default])⟩
  | n + 1, X, _, _, _, _, ν, _, hmom => by
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
    have := isProb_map_toLp (Measure.pi fun j : Fin n ↦ ν (Fin.succAbove 0 j)) 2
    have hprod := (TauCeti.hasFiniteMoment_map_toLp_prod_iff (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
      measurable_edist measurable_edist).mpr ⟨hmom 0,
      hasFiniteMoment_two_piLp_fin (fun j ↦ hmom (Fin.succAbove 0 j))⟩
    rw [← finSuccPiLpMap_map_eq ν]
    exact hprod.map (fun _ ↦ measurable_edist_right) (finSuccPiLpMap_measurable X)
      (finSuccPiLpMap_isometry X).lipschitzWith

/-- **Finite-product tensorization of Talagrand's inequality `T₂(c)` over `Fin n`**: for standard
Borel second-countable pseudometric spaces `X i` (`i : Fin n`) and probability measures `ν i` with
finite second moments satisfying `HasQuadraticTransportEntropy (ν i) c` for every `i`, the product
measure `(Measure.pi ν).map (WithLp.toLp 2)` on `PiLp 2 X` satisfies
`HasQuadraticTransportEntropy · c`. -/
theorem hasQuadraticTransportEntropy_pi_toLp_two_fin :
    ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
      [∀ i, BorelSpace (X i)] [∀ i, SecondCountableTopology (X i)] [∀ i, StandardBorelSpace (X i)]
      {ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ν i)] {c : ℝ≥0},
      (∀ i, TauCeti.HasFiniteMoment 2 (ν i)) → (∀ i, HasQuadraticTransportEntropy (ν i) c) →
      HasQuadraticTransportEntropy ((Measure.pi ν).map (WithLp.toLp 2)) c
  | 0, X, _, _, _, _, _, ν, _, c, _, _ => by
    have : Unique (PiLp 2 X) := (WithLp.equiv 2 (∀ i, X i)).unique
    have := isProb_map_toLp (Measure.pi ν) 2
    have hdir : (Measure.pi ν).map (WithLp.toLp 2) = Measure.dirac default := by
      ext s hs
      by_cases h : (default : PiLp 2 X) ∈ s
      · rw [show s = univ from eq_univ_of_forall fun x ↦ Subsingleton.elim default x ▸ h]; simp
      · have hs' : s = ∅ :=
          eq_empty_of_forall_notMem fun x hx ↦ h (Subsingleton.elim x default ▸ hx)
        rw [hs']; simp
    rw [hdir]; exact hasQuadraticTransportEntropy_dirac measurable_edist default c
  | n + 1, X, _, _, _, _, _, ν, _, c, hmom, hT => by
    have : StandardBorelSpace (PiLp 2 fun j : Fin n ↦ X (Fin.succAbove 0 j)) :=
      standardBorelSpace_withLp 2
    have := isProb_map_toLp (Measure.pi fun j : Fin n ↦ ν (Fin.succAbove 0 j)) 2
    have := isProb_map_toLp ((ν 0).prod
      ((Measure.pi fun j : Fin n ↦ ν (Fin.succAbove 0 j)).map (WithLp.toLp 2))) 2
    have hpush := ((hT 0).prod_toLp_two (hmom 0)
      (hasFiniteMoment_two_piLp_fin (fun j ↦ hmom (Fin.succAbove 0 j)))
      (hasQuadraticTransportEntropy_pi_toLp_two_fin (fun j ↦ hmom (Fin.succAbove 0 j))
        (fun j ↦ hT (Fin.succAbove 0 j)))).map measurable_edist (finSuccPiLpMap_measurable X)
      (finSuccPiLpMap_isometry X).lipschitzWith
    rwa [finSuccPiLpMap_map_eq ν, one_pow, one_mul] at hpush

/-- **Finite-product tensorization of Talagrand's inequality `T₂(c)`**: for any finite index type
`ι`, standard Borel second-countable pseudometric spaces `X i` (`i : ι`), and probability measures
`ν i` with finite second moments satisfying `HasQuadraticTransportEntropy (ν i) c` for every `i`,
the product measure `(Measure.pi ν).map (WithLp.toLp 2)` on `PiLp 2 X` satisfies
`HasQuadraticTransportEntropy ((Measure.pi ν).map (WithLp.toLp 2)) c`. -/
theorem hasQuadraticTransportEntropy_pi_toLp_two {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, StandardBorelSpace (X i)]
    {ν : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (ν i)] {c : ℝ≥0}
    (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (ν i))
    (hT : ∀ i, HasQuadraticTransportEntropy (ν i) c) :
    HasQuadraticTransportEntropy ((Measure.pi ν).map (WithLp.toLp 2)) c := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  have hfin := hasQuadraticTransportEntropy_pi_toLp_two_fin (X := fun k ↦ X (e.symm k))
    (ν := fun k ↦ ν (e.symm k)) (fun k ↦ hmom (e.symm k)) (fun k ↦ hT (e.symm k))
  let ψ : PiLp 2 (fun k ↦ X (e.symm k)) → PiLp 2 X :=
    fun y ↦ WithLp.toLp 2 (MeasurableEquiv.piCongrLeft X e.symm y.ofLp)
  have hψ_meas : Measurable ψ := (WithLp.measurable_toLp 2 _).comp <|
    (MeasurableEquiv.piCongrLeft X e.symm).measurable.comp (WithLp.measurable_ofLp 2 _)
  have hψ_iso : Isometry ψ := fun y₁ y₂ ↦ by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine ENNReal.rpow_left_injective hp.ne' ?_
    dsimp only [ψ]
    rw [PiLp.edist_eq_sum hp, PiLp.edist_eq_sum hp, one_div,
      ENNReal.rpow_inv_rpow hp.ne', ENNReal.rpow_inv_rpow hp.ne', ← e.symm.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [MeasurableEquiv.piCongrLeft]
  have := isProb_map_toLp (Measure.pi fun k : Fin (Fintype.card ι) ↦ ν (e.symm k)) 2
  have hmap : ((Measure.pi fun k : Fin (Fintype.card ι) ↦ ν (e.symm k)).map (WithLp.toLp 2)).map ψ =
      (Measure.pi ν).map (WithLp.toLp 2) := by
    rw [Measure.map_map hψ_meas (WithLp.measurable_toLp 2 _),
      show (ψ ∘ WithLp.toLp 2) = WithLp.toLp 2 ∘ MeasurableEquiv.piCongrLeft X e.symm from rfl,
      ← Measure.map_map (WithLp.measurable_toLp 2 _)
        (MeasurableEquiv.piCongrLeft X e.symm).measurable,
      Measure.pi_map_piCongrLeft e.symm ν]
  have hpush := hfin.map measurable_edist hψ_meas hψ_iso.lipschitzWith
  rwa [hmap, one_pow, one_mul] at hpush

/-- Specialization of `hasQuadraticTransportEntropy_pi_toLp_two` to `EuclideanSpace ℝ ι`: if each
coordinate probability measure `ν i` on `ℝ` (`i : ι`, `[Fintype ι]`) has finite second moment and
satisfies `HasQuadraticTransportEntropy (ν i) c`, then `(Measure.pi ν).map (WithLp.toLp 2)` on
`EuclideanSpace ℝ ι` satisfies `HasQuadraticTransportEntropy · c`. -/
theorem hasQuadraticTransportEntropy_pi_euclideanSpace {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {c : ℝ≥0}
    (hmom : ∀ i, TauCeti.HasFiniteMoment 2 (ν i))
    (hT : ∀ i, HasQuadraticTransportEntropy (ν i) c) :
    HasQuadraticTransportEntropy
      ((Measure.pi ν).map (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)) c :=
  hasQuadraticTransportEntropy_pi_toLp_two hmom hT

end Tensorization

section OneDimGaussian

private lemma klFun_mvt {u v : ℝ} (hu0 : 0 < u) (huv : u < v) :
    ∃ z ∈ Ioo u v, klFun v - klFun u = log z * (v - u) := by
  obtain ⟨z, hz, hd⟩ := exists_deriv_eq_slope klFun huv continuous_klFun.continuousOn
    fun z hz ↦ (hasDerivAt_klFun (hu0.trans hz.1).ne').differentiableAt.differentiableWithinAt
  rw [deriv_klFun, eq_div_iff (sub_pos.mpr huv).ne'] at hd; exact ⟨z, hz, hd.symm⟩

private lemma klFun_le_of_between_one {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (h : (1 ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ 1)) : klFun a ≤ klFun b := by
  rcases h with ⟨h1a, hab⟩ | ⟨hba, ha1⟩
  · rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · obtain ⟨z, hz, _⟩ := klFun_mvt (zero_lt_one.trans_le h1a) hlt
      nlinarith [log_nonneg (h1a.trans hz.1.le), sub_pos.mpr hlt]
  · rcases hba.eq_or_lt with rfl | hlt
    · exact le_rfl
    · by_cases hb : b = 0
      · subst hb; rw [klFun_zero, klFun_apply]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos ha0 (log_nonpos ha0 ha1)]
      · obtain ⟨z, hz, _⟩ := klFun_mvt (lt_of_le_of_ne hb0 (Ne.symm hb)) hlt
        nlinarith [log_nonpos (hb0.trans hz.1.le) (hz.2.le.trans ha1), sub_pos.mpr hlt]

private lemma klFun_lip_on_Icc {lo hi a b : ℝ} (hlo : 0 < lo)
    (ha1 : lo ≤ a) (ha2 : a ≤ hi) (hb1 : lo ≤ b) (hb2 : b ≤ hi) :
    |klFun a - klFun b| ≤ max |log lo| |log hi| * |a - b| := by
  have hstep {u v : ℝ} (hu1 : lo ≤ u) (hv2 : v ≤ hi) (huv : u < v) :
      |klFun v - klFun u| ≤ max |log lo| |log hi| * (v - u) := by
    obtain ⟨z, hz, hdiff⟩ := klFun_mvt (hlo.trans_le hu1) huv
    have hlogz : |log z| ≤ max |log lo| |log hi| := abs_le.mpr
      ⟨by linarith [log_le_log hlo (hu1.trans hz.1.le), neg_abs_le (log lo),
          le_max_left |log lo| |log hi|],
       (log_le_log (hlo.trans (hu1.trans_lt hz.1)) (hz.2.le.trans hv2)).trans
         ((le_abs_self _).trans (le_max_right _ _))⟩
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr huv)]
    exact mul_le_mul_of_nonneg_right hlogz (sub_pos.mpr huv).le
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_sub_comm (klFun a), abs_sub_comm a, abs_of_pos (sub_pos.mpr hab)]
    exact hstep ha1 hb2 hab
  · simp
  · rw [abs_of_pos (sub_pos.mpr hba)]; exact hstep hb1 ha2 hba

private lemma isProbabilityMeasure_withDensity_ofReal {ν : Measure ℝ}
    {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f ν) (hf_prob : ∫ y, f y ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun y ↦ ENNReal.ofReal (f y)) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_prob, ENNReal.ofReal_one]⟩

private lemma klDiv_withDensity_ofReal_eq_lintegral_klFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f ν)
    (hf_prob : ∫ y, f y ∂ν = 1) :
    klDiv (ν.withDensity fun y ↦ ENNReal.ofReal (f y)) ν =
      ∫⁻ y, ENNReal.ofReal (klFun (f y)) ∂ν := by
  have := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int hf_prob
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous ν _)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity ν hf_meas.ennreal_ofReal] with y hy
  rw [hy, ENNReal.toReal_ofReal (hf_nn y)]

private lemma wassersteinEDist_sq_le_two_klDiv_of_continuous_compactPerturb
    {f : ℝ → ℝ} {c R : ℝ} (hf_cont : Continuous f) (hc : 0 < c) (hf_ge : ∀ y, c ≤ f y)
    (hR : 0 < R) (hf_tail : ∀ y, R ≤ |y| → f y = 1)
    (hf_prob : ∫ y, f y ∂gaussianReal 0 1 = 1) :
    TauCeti.wassersteinEDist 2
        ((gaussianReal 0 1).withDensity fun y ↦ ENNReal.ofReal (f y)) (gaussianReal 0 1) ^ 2 ≤
      2 * klDiv ((gaussianReal 0 1).withDensity fun y ↦ ENNReal.ofReal (f y))
        (gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let μ : Measure ℝ := γ.withDensity fun y ↦ ENNReal.ofReal (f y)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y, f y ≤ M := by
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := f) (s := Icc (-R) R) hf_cont.continuousOn
    refine ⟨max M₀ 1, fun y ↦ ?_⟩
    by_cases hy : R ≤ |y|
    · rw [hf_tail y hy]; exact le_max_right _ _
    · exact (le_abs_self (f y)).trans
        ((Real.norm_eq_abs (f y) ▸ hM₀ y (abs_le.mp (le_of_not_ge hy))).trans (le_max_left _ _))
  have hf_pos (y : ℝ) : 0 < f y := hc.trans_le (hf_ge y)
  have hf_nn (y : ℝ) : 0 ≤ f y := (hf_pos y).le
  have hf_int : Integrable f γ := (integrable_const M).mono' hf_cont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn y)]; exact hM y)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_withDensity_ofReal hf_nn hf_int hf_prob
  let q : ℝ → ℝ := fun y ↦ f y * gaussianPDFReal 0 1 y
  have hq_cont : Continuous q := hf_cont.mul (by rw [gaussianPDFReal_def]; fun_prop)
  have hq_pos (y : ℝ) : 0 < q y := mul_pos (hf_pos y) (gaussianPDFReal_pos 0 1 y one_ne_zero)
  have hμ_vol : μ = volume.withDensity fun y ↦ ENNReal.ofReal (q y) := by
    have hγ_vol : γ = volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 1 y) := by
      rw [show γ = gaussianReal 0 1 from rfl, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        gaussianPDF_def]
    dsimp only [μ]
    rw [hγ_vol, ← withDensity_mul volume (measurable_gaussianPDFReal 0 1).ennreal_ofReal
      hf_cont.measurable.ennreal_ofReal]
    exact withDensity_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only [Pi.mul_apply, q]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 y), mul_comm])
  have hcdf_strict : StrictMono (cdf μ) :=
    TauCeti.Probability.strictMono_cdf_of_eq_withDensity hμ_vol hq_cont.aemeasurable hq_pos
  have hcdf_deriv (y : ℝ) : HasDerivAt (cdf μ) (q y) y :=
    TauCeti.Probability.hasDerivAt_cdf_of_eq_withDensity hμ_vol hq_cont.aemeasurable
      (ae_of_all _ fun t ↦ (hq_pos t).le) hq_cont.continuousAt
  have hcdf_cont : Continuous (cdf μ) :=
    continuous_iff_continuousAt.mpr fun y ↦ (hcdf_deriv y).continuousAt
  have hcdf_tail {y : ℝ} (hy : R ≤ |y|) : cdf μ y = cdf γ y := by
    rcases le_abs.mp hy with hge | hle
    · have hIoi : μ (Ioi y) = γ (Ioi y) := by
        rw [withDensity_apply _ measurableSet_Ioi,
          setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
            have := mem_Ioi.mp ht
            rw [hf_tail t (by rw [abs_of_pos (by linarith)]; linarith), ENNReal.ofReal_one],
          lintegral_one, Measure.restrict_apply_univ]
      have hcompl (ν : Measure ℝ) [IsProbabilityMeasure ν] : cdf ν y = 1 - ν.real (Ioi y) := by
        rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Ioi, compl_Ioi]
      rw [hcompl μ, hcompl γ, Measure.real, Measure.real, hIoi]
    · rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real]; congr 1
      rw [withDensity_apply _ measurableSet_Iic,
        setLIntegral_congr_fun measurableSet_Iic fun t ht ↦ by
          have := mem_Iic.mp ht
          rw [hf_tail t (by rw [abs_of_neg (by linarith)]; linarith), ENNReal.ofReal_one],
        lintegral_one, Measure.restrict_apply_univ]
  let Φ : ℝ → ℝ := cdf γ
  let T : ℝ → ℝ := fun x ↦ μ.quantile (Φ x)
  have hΦ_Ioo (x : ℝ) : Φ x ∈ Ioo 0 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
  have hT_tail {x : ℝ} (hx : R ≤ |x|) : T x = x := hcdf_strict.injective <|
    (Measure.cdf_quantile μ hcdf_cont (hΦ_Ioo x).1 (hΦ_Ioo x).2).trans (hcdf_tail hx).symm
  have hquant_cont : ContinuousOn μ.quantile (Ioo 0 1) :=
    Measure.continuousOn_quantile μ (hcdf_strict.strictMonoOn _)
  have hΦ_deriv (x : ℝ) : HasDerivAt Φ (gaussianPDFReal 0 1 x) x :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun x ↦ (hΦ_deriv x).continuousAt
  have hT_cont : Continuous T := hquant_cont.comp_continuous hΦ_cont hΦ_Ioo
  have hT_hasDeriv (x : ℝ) : HasDerivAt T (gaussianPDFReal 0 1 x / q (T x)) x := by
    have hd_inv : HasDerivAt μ.quantile (q (T x))⁻¹ (Φ x) :=
      HasDerivAt.of_local_left_inverse (hquant_cont.continuousAt (isOpen_Ioo.mem_nhds (hΦ_Ioo x)))
        (hcdf_deriv (T x)) (hq_pos (T x)).ne'
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hΦ_Ioo x)) fun v hv ↦
          Measure.cdf_quantile μ hcdf_cont hv.1 hv.2)
    simpa only [Function.comp_def, T, inv_mul_eq_div] using hd_inv.comp x (hΦ_deriv x)
  have hT_deriv (x : ℝ) : deriv T x = gaussianPDFReal 0 1 x / q (T x) := (hT_hasDeriv x).deriv
  have hT_map : γ.map T = μ := by
    refine Measure.ext_of_Iic _ _ fun y ↦ ?_
    rw [Measure.map_apply hT_cont.measurable measurableSet_Iic]
    have hpre : T ⁻¹' Iic y = Φ ⁻¹' Icc 0 (cdf μ y) := by
      ext x; simp only [T, mem_preimage, mem_Iic, mem_Icc,
        Measure.quantile_le_iff μ (hΦ_Ioo x).1 (hΦ_Ioo x).2]
      exact ⟨fun h ↦ ⟨(hΦ_Ioo x).1.le, h⟩, And.right⟩
    have : NullSingletonClass γ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    have hvol : (γ.map Φ) (Icc 0 (cdf μ y)) = μ (Iic y) := by
      rw [Measure.cdf_map_eq_volume_restrict γ, Measure.restrict_apply measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right (cdf_le_one μ y)), Real.volume_Icc, sub_zero,
        cdf_eq_real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    rw [Measure.map_apply hΦ_cont.measurable measurableSet_Icc] at hvol
    rw [hpre, hvol]
  have hpt_log (x : ℝ) : (T x ^ 2 - x ^ 2) / 2 + 1 - deriv T x ≤ log (f (T x)) := by
    have hd_pos : 0 < deriv T x :=
      hT_deriv x ▸ div_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (hq_pos (T x))
    have hprod : f (T x) * deriv T x = exp ((T x ^ 2 - x ^ 2) / 2) := by
      rw [hT_deriv, ← mul_div_assoc,
        show f (T x) * gaussianPDFReal 0 1 x / q (T x) =
          gaussianPDFReal 0 1 x / gaussianPDFReal 0 1 (T x) from
          mul_div_mul_left _ _ (hf_pos (T x)).ne', gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [mul_div_mul_left _ _ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'),
        ← Real.exp_sub]
      congr 1; ring
    have hlog_eq : log (f (T x)) + log (deriv T x) = (T x ^ 2 - x ^ 2) / 2 := by
      rw [← log_mul (hf_pos (T x)).ne' hd_pos.ne', hprod, log_exp]
    linarith [log_le_sub_one_of_pos hd_pos]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ x, |T x - x| ≤ K := by
    obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun x ↦ T x - x) (s := Icc (-R) R) (hT_cont.sub continuous_id).continuousOn
    refine ⟨max K₀ 0, fun x ↦ ?_⟩
    by_cases hx : R ≤ |x|
    · rw [hT_tail hx, sub_self, abs_zero]; exact le_max_right _ _
    · exact (Real.norm_eq_abs _ ▸ hK₀ x (abs_le.mp (le_of_not_ge hx))).trans (le_max_left _ _)
  have hx_memLp : MemLp (fun x : ℝ ↦ x) 2 γ := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hT_memLp : MemLp T 2 γ :=
    (funext fun x ↦ sub_add_cancel (T x) x : (fun x ↦ (T x - x) + x) = T) ▸
      (MemLp.of_bound (hT_cont.sub continuous_id).aestronglyMeasurable K
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hK x)).add hx_memLp
  have hxT_int : Integrable (fun x ↦ x * T x) γ := hx_memLp.integrable_mul hT_memLp
  have hdT_cont : Continuous (deriv T) := by
    rw [funext hT_deriv]
    exact Continuous.div (by rw [gaussianPDFReal_def]; fun_prop) (hq_cont.comp hT_cont)
      fun x ↦ (hq_pos (T x)).ne'
  have hdT_int : Integrable (deriv T) γ := by
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := deriv T) (s := Icc (-R) R) hdT_cont.continuousOn
    refine (integrable_const (max B₀ 1)).mono' hdT_cont.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    by_cases hx : R ≤ |x|
    · rw [show deriv T x = 1 by
        rw [hT_deriv, hT_tail hx]; dsimp only [q]
        rw [hf_tail x hx, one_mul, div_self (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'],
        Real.norm_eq_abs, abs_one]
      exact le_max_right B₀ 1
    · exact (hB₀ x (abs_le.mp (le_of_not_ge hx))).trans (le_max_left _ _)
  have hibp : ∫ x, x * T x ∂γ = ∫ x, deriv T x ∂γ :=
    TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal T
      (fun x ↦ (hT_hasDeriv x).differentiableAt) hxT_int hdT_int
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ y, |log (f y)| ≤ L :=
    ⟨max |log c| |log M|, fun y ↦ abs_le.mpr
      ⟨by linarith [log_le_log hc (hf_ge y), neg_abs_le (log c), le_max_left |log c| |log M|],
        (log_le_log (hf_pos y) (hM y)).trans ((le_abs_self _).trans (le_max_right _ _))⟩⟩
  have hlog_cont : Continuous fun y ↦ log (f y) :=
    continuousOn_log.comp_continuous hf_cont fun y ↦ (hf_pos y).ne'
  have hklFun_le (y : ℝ) : klFun (f y) ≤ M * L + 1 := by
    rw [klFun_apply]
    have hmul : f y * log (f y) ≤ M * L :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hf_nn y)).trans
        (mul_le_mul (hM y) (hL y) (abs_nonneg _) ((hf_nn y).trans (hM y)))
    linarith [hf_nn y]
  have hkl_ne_top : klDiv μ γ ≠ ∞ := by
    rw [klDiv_withDensity_ofReal_eq_lintegral_klFun hf_cont.measurable hf_nn hf_int hf_prob]
    exact ne_of_lt ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hklFun_le y)).trans_lt
      (by simp))
  have hkl_toReal : ∫ x, log (f (T x)) ∂γ = (klDiv μ γ).toReal := by
    have hklFun_int : Integrable (fun y ↦ klFun (f y)) γ :=
      (integrable_const (M * L + 1)).mono' (continuous_klFun.comp hf_cont).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg (hf_nn y))]; exact hklFun_le y)
    have hflog_int : Integrable (fun y ↦ f y * log (f y)) γ :=
      (integrable_const (M * L)).mono' (hf_cont.mul hlog_cont).aestronglyMeasurable
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn y)]
          exact mul_le_mul (hM y) (hL y) (abs_nonneg _) ((hf_nn y).trans (hM y)))
    have hkl_real : (klDiv μ γ).toReal = ∫ y, f y * log (f y) ∂γ := by
      rw [klDiv_withDensity_ofReal_eq_lintegral_klFun hf_cont.measurable hf_nn hf_int hf_prob,
        ← ofReal_integral_eq_lintegral_ofReal hklFun_int
          (ae_of_all _ fun y ↦ klFun_nonneg (hf_nn y)),
        ENNReal.toReal_ofReal (integral_nonneg fun y ↦ klFun_nonneg (hf_nn y)),
        show (fun y ↦ klFun (f y)) = fun y ↦ (f y * log (f y) + 1) - f y from rfl,
        integral_sub (f := fun y ↦ f y * log (f y) + 1) (g := f)
          (hflog_int.add (integrable_const 1)) hf_int,
        integral_add (f := fun y ↦ f y * log (f y)) (g := fun _ ↦ (1 : ℝ))
          hflog_int (integrable_const 1), hf_prob]
      simp
    have hmap_int : ∫ x, log (f (T x)) ∂γ = ∫ y, log (f y) ∂μ := by
      rw [← hT_map, integral_map hT_cont.aemeasurable hlog_cont.aestronglyMeasurable]
    rw [hkl_real, hmap_int]
    change ∫ y, log (f y) ∂(γ.withDensity fun y ↦ ENNReal.ofReal (f y)) = _
    rw [integral_withDensity_eq_integral_toReal_smul hf_cont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [ENNReal.toReal_ofReal (hf_nn y)])
  have hTsq_int : Integrable (fun x ↦ T x ^ 2) γ := hT_memLp.integrable_sq
  have hxsq_int : Integrable (fun x : ℝ ↦ x ^ 2) γ := hx_memLp.integrable_sq
  have hint_ineq : (1 / 2 : ℝ) * ∫ x, (T x - x) ^ 2 ∂γ ≤ (klDiv μ γ).toReal := by
    rw [← hkl_toReal]
    refine (le_of_eq ?_).trans (integral_mono
      (f := fun x ↦ (T x ^ 2 - x ^ 2) / 2 + 1 - deriv T x) (g := fun x ↦ log (f (T x)))
      ((((hTsq_int.sub hxsq_int).div_const 2).add (integrable_const 1)).sub hdT_int)
      ((integrable_const L).mono' (hlog_cont.comp hT_cont).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hL (T x))) hpt_log)
    have hsq_γ : ∫ x : ℝ, x ^ 2 ∂γ = 1 := by
      have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
      have hm := integral_id_gaussianReal (μ := 0) (v := 1)
      have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
      simp only [id_eq, Pi.pow_apply, NNReal.coe_one] at hvar hm hv
      change ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1
      rw [hvar, hm] at hv; linarith
    have hsub_sq : ∫ x, (T x - x) ^ 2 ∂γ =
        ∫ x, T x ^ 2 ∂γ - 2 * ∫ x, x * T x ∂γ + ∫ x, x ^ 2 ∂γ := by
      rw [show (fun x ↦ (T x - x) ^ 2) = fun x ↦ (T x ^ 2 - 2 * (x * T x)) + x ^ 2 by ext x; ring,
        integral_add (f := fun x ↦ T x ^ 2 - 2 * (x * T x)) (g := fun x ↦ x ^ 2)
          (hTsq_int.sub (hxT_int.const_mul 2)) hxsq_int,
        integral_sub (f := fun x ↦ T x ^ 2) (g := fun x ↦ 2 * (x * T x))
          hTsq_int (hxT_int.const_mul 2), integral_const_mul]
    rw [integral_sub (f := fun x ↦ (T x ^ 2 - x ^ 2) / 2 + 1) (g := deriv T)
          (((hTsq_int.sub hxsq_int).div_const 2).add (integrable_const 1)) hdT_int,
      integral_add (f := fun x ↦ (T x ^ 2 - x ^ 2) / 2) (g := fun _ ↦ (1 : ℝ))
          ((hTsq_int.sub hxsq_int).div_const 2) (integrable_const 1),
      integral_div, integral_sub (f := fun x ↦ T x ^ 2) (g := fun x ↦ x ^ 2) hTsq_int hxsq_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul, ← hibp, hsub_sq, hsq_γ]
    ring
  have hw_le : TauCeti.wassersteinEDist 2 μ γ ^ 2 ≤ ENNReal.ofReal (∫ x, (T x - x) ^ 2 ∂γ) := by
    have hcpl : TauCeti.IsCoupling (γ.map fun x ↦ (T x, x)) μ γ := by
      have hdiag : TauCeti.IsCoupling (γ.map fun x ↦ (x, x)) γ γ :=
        ⟨by rw [Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; exact Measure.map_id,
         by rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]; exact Measure.map_id⟩
      have hm := hdiag.map hT_cont.measurable measurable_id
      rwa [Measure.map_map (by fun_prop) (by fun_prop), hT_map, Measure.map_id] at hm
    refine (pow_le_pow_left (TauCeti.wassersteinEDist_le hcpl 2) 2).trans ?_
    have he1 := TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (μ := γ.map fun x ↦ (T x, x))
      two_ne_zero ENNReal.ofNat_ne_top (measurable_edist (α := ℝ)).aemeasurable
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at he1
    have hsq_int : Integrable (fun x ↦ (T x - x) ^ 2) γ := (hT_memLp.sub hx_memLp).integrable_sq
    rw [he1, lintegral_map (by fun_prop) (by fun_prop),
      ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun x ↦ sq_nonneg _)]
    exact le_of_eq (lintegral_congr fun x ↦ by
      dsimp only; rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs])
  calc TauCeti.wassersteinEDist 2 μ γ ^ 2
      ≤ ENNReal.ofReal (∫ x, (T x - x) ^ 2 ∂γ) := hw_le
    _ ≤ ENNReal.ofReal (2 * (klDiv μ γ).toReal) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = 2 * klDiv μ γ := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hkl_ne_top]

private lemma wassersteinEDist_sq_le_liminf_of_L1 {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {fn : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hfn_meas : ∀ n, Measurable (fn n)) (hg_meas : Measurable g)
    (hfn_nn : ∀ n y, 0 ≤ fn n y) (hg_nn : ∀ y, 0 ≤ g y)
    (hfn_int : ∀ n, Integrable (fn n) ν) (hg_int : Integrable g ν)
    (hfn_prob : ∀ n, ∫ y, fn n y ∂ν = 1) (hg_prob : ∫ y, g y ∂ν = 1)
    (hL1 : Tendsto (fun n ↦ ∫ y, |fn n y - g y| ∂ν) atTop (𝓝 0)) :
    TauCeti.wassersteinEDist 2 (ν.withDensity fun y ↦ ENNReal.ofReal (g y)) ν ^ 2 ≤
      liminf (fun n ↦ TauCeti.wassersteinEDist 2
        (ν.withDensity fun y ↦ ENNReal.ofReal (fn n y)) ν ^ 2) atTop := by
  let μn : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨ν.withDensity fun y ↦ ENNReal.ofReal (fn n y),
      isProbabilityMeasure_withDensity_ofReal (hfn_nn n) (hfn_int n) (hfn_prob n)⟩
  let μ : ProbabilityMeasure ℝ :=
    ⟨ν.withDensity fun y ↦ ENNReal.ofReal (g y),
      isProbabilityMeasure_withDensity_ofReal hg_nn hg_int hg_prob⟩
  have hweak : Tendsto μn atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    refine tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hL1.const_mul ‖φ‖)
    have hmul_int (h : ℝ → ℝ) (hh : Integrable h ν) : Integrable (fun y ↦ h y * φ y) ν :=
      (hh.norm.const_mul ‖φ‖).mono' (hh.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul (φ.norm_coe_le_norm y) le_rfl (abs_nonneg _) (norm_nonneg _))
    have hrew (h : ℝ → ℝ) (hm : Measurable h) (hnn : ∀ y, 0 ≤ h y) :
        ∫ y, φ y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (h y)) = ∫ y, h y * φ y ∂ν := by
      rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [ENNReal.toReal_ofReal (hnn y)])
    change dist (∫ y, φ y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (fn n y)))
      (∫ y, φ y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (g y))) ≤ _
    rw [hrew _ (hfn_meas n) (hfn_nn n), hrew _ hg_meas hg_nn, Real.dist_eq,
      ← integral_sub (hmul_int _ (hfn_int n)) (hmul_int _ hg_int)]
    calc |∫ y, (fn n y * φ y - g y * φ y) ∂ν|
        ≤ ∫ y, |fn n y * φ y - g y * φ y| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ y, ‖φ‖ * |fn n y - g y| ∂ν :=
          integral_mono (((hmul_int _ (hfn_int n)).sub (hmul_int _ hg_int)).abs)
            (((hfn_int n).sub hg_int).abs.const_mul ‖φ‖) fun y ↦ by
            rw [← sub_mul, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (Real.norm_eq_abs _ ▸ φ.norm_coe_le_norm y)
              (abs_nonneg _)
      _ = ‖φ‖ * ∫ y, |fn n y - g y| ∂ν := integral_const_mul _ _
  let νp : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  have hlsc := TauCeti.wassersteinEDist_le_liminf hweak (tendsto_const_nhds (x := νp)) 2
  have hmono : Monotone (fun a : ℝ≥0∞ ↦ a ^ 2) := fun _ _ h ↦ pow_le_pow_left h 2
  exact (pow_le_pow_left hlsc 2).trans_eq <|
    hmono.map_liminf_of_continuousAt (a := fun n ↦ TauCeti.wassersteinEDist 2 (μn n : Measure ℝ)
      (νp : Measure ℝ)) (ENNReal.continuous_pow 2).continuousAt

private lemma wassersteinEDist_sq_le_two_klDiv_of_bounded_compactPerturb
    {g : ℝ → ℝ} {c C R : ℝ} (hg_meas : Measurable g) (hc : 0 < c) (hg_ge : ∀ y, c ≤ g y)
    (hg_le : ∀ y, g y ≤ C) (hR : 0 < R) (hg_tail : ∀ y, R ≤ |y| → g y = 1)
    (hg_prob : ∫ y, g y ∂gaussianReal 0 1 = 1) :
    TauCeti.wassersteinEDist 2
        ((gaussianReal 0 1).withDensity fun y ↦ ENNReal.ofReal (g y)) (gaussianReal 0 1) ^ 2 ≤
      2 * klDiv ((gaussianReal 0 1).withDensity fun y ↦ ENNReal.ofReal (g y))
        (gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hc_le1 : c ≤ 1 := by simpa [hg_tail R (by rw [abs_of_pos hR])] using hg_ge R
  have h1_leC : 1 ≤ C := by simpa [hg_tail R (by rw [abs_of_pos hR])] using hg_le R
  have hg_nn (y : ℝ) : 0 ≤ g y := (hc.trans_le (hg_ge y)).le
  have hg_int : Integrable g γ := (integrable_const C).mono' hg_meas.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y)]; exact hg_le y)
  let ψ : ℝ → ℝ := fun y ↦ max 0 (1 - |y|)
  have hψ_cont : Continuous ψ := continuous_const.max (continuous_const.sub continuous_abs)
  have hψ_nn (y : ℝ) : 0 ≤ ψ y := le_max_left _ _
  have hψ_le1 (y : ℝ) : ψ y ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg y])
  have hψ_int : Integrable ψ γ := (integrable_const 1).mono' hψ_cont.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hψ_nn y)]; exact hψ_le1 y)
  let J : ℝ := ∫ y, ψ y ∂γ
  have hJ_pos : 0 < J := by
    have hγ_pos : 0 < γ.real (Ioo (-1 / 2 : ℝ) (1 / 2)) :=
      TauCeti.Probability.measureReal_gaussianReal_pos (m := 0) (v := 1) one_ne_zero
        (l := ((-1 / 2 : ℝ) : EReal)) (r := ((1 / 2 : ℝ) : EReal)) (s := Ioo (-1 / 2 : ℝ) (1 / 2))
        (EReal.coe_lt_coe_iff.mpr (by norm_num)) (by rw [EReal.preimage_coe_Ioo])
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 / 2) * γ.real (Ioo (-1 / 2 : ℝ) (1 / 2))) <|
      calc (1 / 2 : ℝ) * γ.real (Ioo (-1 / 2 : ℝ) (1 / 2))
          = ∫ _ in Ioo (-1 / 2 : ℝ) (1 / 2), (1 / 2 : ℝ) ∂γ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Ioo (-1 / 2 : ℝ) (1 / 2), ψ y ∂γ :=
              setIntegral_mono_on (integrableOn_const (by simp)) hψ_int.integrableOn
                measurableSet_Ioo fun y hy ↦ by
                have hy' : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
                exact (show (1 / 2 : ℝ) ≤ 1 - |y| by linarith).trans (le_max_right _ _)
        _ ≤ J := setIntegral_le_integral hψ_int (ae_of_all _ hψ_nn)
  have happrox (n : ℕ) : ∃ u : ℝ → ℝ, HasCompactSupport u ∧ Continuous u ∧
      (∫ y, |(g y - 1) - u y| ∂γ) ≤ min (1 / ((n : ℝ) + 1)) (c * J / 2) := by
    obtain ⟨u, hsupp, hle, hcont, _⟩ :=
      (hg_int.sub (integrable_const 1)).exists_hasCompactSupport_integral_sub_le
        (lt_min (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (by positivity : 0 < c * J / 2))
    exact ⟨u, hsupp, hcont, by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hle⟩
  choose un hun_supp hun_cont hun_le using happrox
  let vn : ℕ → ℝ → ℝ := fun n y ↦ max (c - 1) (min (C - 1) (un n y))
  have hvn_cont (n : ℕ) : Continuous (vn n) :=
    continuous_const.max (continuous_const.min (hun_cont n))
  have hvn_bounds (n : ℕ) (y : ℝ) : c - 1 ≤ vn n y ∧ vn n y ≤ C - 1 :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hvn_int (n : ℕ) : Integrable (vn n) γ :=
    (integrable_const (max |c - 1| |C - 1|)).mono' (hvn_cont n).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hvn_bounds n y).1, neg_abs_le (c - 1), le_max_left |c - 1| |C - 1|],
          by linarith [(hvn_bounds n y).2, le_abs_self (C - 1), le_max_right |c - 1| |C - 1|]⟩)
  have hvn_L1 (n : ℕ) : ∫ y, |g y - (1 + vn n y)| ∂γ ≤ min (1 / ((n : ℝ) + 1)) (c * J / 2) := by
    rw [show (fun y ↦ |g y - (1 + vn n y)|) = fun y ↦ |(g y - 1) - vn n y| by ext y; congr 1; ring]
    refine (integral_mono (f := fun y ↦ |(g y - 1) - vn n y|) (g := fun y ↦ |(g y - 1) - un n y|)
      (((hg_int.sub (integrable_const 1)).sub (hvn_int n)).abs)
      (((hg_int.sub (integrable_const 1)).sub
        ((hun_cont n).integrable_of_hasCompactSupport (hun_supp n))).abs) fun y ↦ ?_).trans
      (hun_le n)
    have hg1 : c - 1 ≤ g y - 1 := by linarith [hg_ge y]
    have hg2 : g y - 1 ≤ C - 1 := by linarith [hg_le y]
    dsimp only [vn]
    rcases le_total (un n y) (C - 1) with hleC | hgtC
    · rw [min_eq_right hleC]
      rcases le_total (c - 1) (un n y) with hgec | hltc
      · rw [max_eq_right hgec]
      · rw [max_eq_left hltc, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left hgtC, max_eq_right (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
  let δ : ℕ → ℝ := fun n ↦ 1 - ∫ y, (1 + vn n y) ∂γ
  have hδ_abs (n : ℕ) : |δ n| ≤ min (1 / ((n : ℝ) + 1)) (c * J / 2) := by
    have hdiff : δ n = ∫ y, (g y - (1 + vn n y)) ∂γ := by
      rw [integral_sub (f := g) (g := fun y ↦ 1 + vn n y) hg_int
        ((integrable_const 1).add (hvn_int n)), hg_prob]
    exact hdiff ▸ abs_integral_le_integral_abs.trans (hvn_L1 n)
  let fn : ℕ → ℝ → ℝ := fun n y ↦ 1 + vn n y + (δ n / J) * ψ y
  have hfn_cont (n : ℕ) : Continuous (fn n) :=
    (continuous_const.add (hvn_cont n)).add (continuous_const.mul hψ_cont)
  have hδJ (n : ℕ) : |δ n / J| ≤ c / 2 := by
    rw [abs_div, abs_of_pos hJ_pos, div_le_iff₀ hJ_pos]
    exact ((hδ_abs n).trans (min_le_right _ _)).trans_eq (by ring)
  have hfn_ge (n : ℕ) (y : ℝ) : c / 2 ≤ fn n y := by
    nlinarith [(hvn_bounds n y).1, hψ_nn y, hψ_le1 y,
      mul_le_mul_of_nonneg_right (abs_le.mp (hδJ n)).1 (hψ_nn y)]
  have hfn_le (n : ℕ) (y : ℝ) : fn n y ≤ C + c / 2 := by
    nlinarith [(hvn_bounds n y).2, hψ_nn y, hψ_le1 y,
      mul_le_mul_of_nonneg_right (abs_le.mp (hδJ n)).2 (hψ_nn y)]
  have hfn_nn (n : ℕ) (y : ℝ) : 0 ≤ fn n y := by linarith [hfn_ge n y]
  have hfn_int (n : ℕ) : Integrable (fn n) γ :=
    ((integrable_const 1).add (hvn_int n)).add (hψ_int.const_mul _)
  have hfn_prob (n : ℕ) : ∫ y, fn n y ∂γ = 1 := by
    rw [integral_add (f := fun y ↦ 1 + vn n y) (g := fun y ↦ (δ n / J) * ψ y)
        ((integrable_const 1).add (hvn_int n)) (hψ_int.const_mul _),
      integral_const_mul, show ∫ y, ψ y ∂γ = J from rfl, div_mul_cancel₀ _ hJ_pos.ne']
    dsimp only [δ]; ring
  have hfn_tail (n : ℕ) : ∃ Rn > 0, ∀ y, Rn ≤ |y| → fn n y = 1 := by
    obtain ⟨K, hK⟩ := (hun_supp n).isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max K 1 + 1, by positivity, fun y hy ↦ ?_⟩
    have hun0 : un n y = 0 := by
      by_contra hne
      have hdist : |y| ≤ K := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hK (subset_tsupport _ hne)
      linarith [le_max_left K 1]
    have hvn0 : vn n y = 0 := by
      dsimp only [vn]; rw [hun0, min_eq_right (by linarith), max_eq_right (by linarith)]
    have hψ0 : ψ y = 0 := max_eq_left (by linarith [le_max_right K 1])
    simp [fn, hvn0, hψ0]
  have hL1_tend : Tendsto (fun n ↦ ∫ y, |fn n y - g y| ∂γ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ))
    have hint1 : Integrable (fun y ↦ |g y - (1 + vn n y)|) γ :=
      (hg_int.sub ((integrable_const 1).add (hvn_int n))).abs
    calc ∫ y, |fn n y - g y| ∂γ
        ≤ ∫ y, (|g y - (1 + vn n y)| + |δ n / J| * ψ y) ∂γ :=
            integral_mono ((hfn_int n).sub hg_int).abs (hint1.add (hψ_int.const_mul _)) fun y ↦ by
              rw [show fn n y - g y = -(g y - (1 + vn n y)) + (δ n / J) * ψ y by dsimp [fn]; ring]
              exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg (hψ_nn y)])
      _ = ∫ y, |g y - (1 + vn n y)| ∂γ + |δ n| := by
            rw [integral_add hint1 (hψ_int.const_mul _), integral_const_mul, abs_div,
              abs_of_pos hJ_pos, div_mul_cancel₀ _ hJ_pos.ne']
      _ ≤ 2 * (1 / ((n : ℝ) + 1)) := by
            linarith [(hvn_L1 n).trans (min_le_left _ _), (hδ_abs n).trans (min_le_left _ _)]
      _ = 2 * ((n : ℝ) + 1)⁻¹ := by rw [one_div]
  have hkl_tend : Tendsto (fun n ↦ klDiv (γ.withDensity fun y ↦ ENNReal.ofReal (fn n y)) γ)
      atTop (𝓝 (klDiv (γ.withDensity fun y ↦ ENNReal.ofReal (g y)) γ)) := by
    let L : ℝ := max |log (c / 2)| |log (C + c / 2)|
    have hL_nn : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
    have hkl_int {h : ℝ → ℝ} (hm : Measurable h) (hge : ∀ y, c / 2 ≤ h y)
        (hle : ∀ y, h y ≤ C + c / 2) : Integrable (fun y ↦ klFun (h y)) γ :=
      (integrable_const (L * (C + c / 2 + 1))).mono'
        (measurable_klFun.comp hm).aestronglyMeasurable (ae_of_all _ fun y ↦ by
          have hnn : 0 ≤ h y := by linarith [hge y]
          rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg hnn),
            show klFun (h y) = |klFun (h y) - klFun 1| by
              rw [klFun_one, sub_zero, abs_of_nonneg (klFun_nonneg hnn)]]
          exact (klFun_lip_on_Icc (by positivity) (hge y) (hle y) (by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith, by linarith [hle y]⟩) hL_nn))
    have hkl_int_fn (n : ℕ) := hkl_int (hfn_cont n).measurable (hfn_ge n) (hfn_le n)
    have hkl_int_g :=
      hkl_int hg_meas (fun y ↦ by linarith [hg_ge y]) (fun y ↦ by linarith [hg_le y])
    have hreal_tend : Tendsto (fun n ↦ ∫ y, klFun (fn n y) ∂γ) atTop (𝓝 (∫ y, klFun (g y) ∂γ)) := by
      refine tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) (by simpa using hL1_tend.const_mul L)
      rw [Real.dist_eq, ← integral_sub (hkl_int_fn n) hkl_int_g]
      calc |∫ y, (klFun (fn n y) - klFun (g y)) ∂γ|
          ≤ ∫ y, |klFun (fn n y) - klFun (g y)| ∂γ := abs_integral_le_integral_abs
        _ ≤ ∫ y, L * |fn n y - g y| ∂γ :=
            integral_mono ((hkl_int_fn n).sub hkl_int_g).abs
              (((hfn_int n).sub hg_int).abs.const_mul L)
              fun y ↦ klFun_lip_on_Icc (by positivity) (hfn_ge n y) (hfn_le n y)
                (by linarith [hg_ge y]) (by linarith [hg_le y])
        _ = L * ∫ y, |fn n y - g y| ∂γ := integral_const_mul _ _
    have hkl_eq {h : ℝ → ℝ} (hm : Measurable h) (hnn : ∀ y, 0 ≤ h y) (hi : Integrable h γ)
        (hp : ∫ y, h y ∂γ = 1) (hki : Integrable (fun y ↦ klFun (h y)) γ) :
        klDiv (γ.withDensity fun y ↦ ENNReal.ofReal (h y)) γ =
          ENNReal.ofReal (∫ y, klFun (h y) ∂γ) := by
      rw [klDiv_withDensity_ofReal_eq_lintegral_klFun hm hnn hi hp,
        ofReal_integral_eq_lintegral_ofReal hki (ae_of_all _ fun y ↦ klFun_nonneg (hnn y))]
    simp_rw [fun n ↦ hkl_eq (hfn_cont n).measurable (hfn_nn n) (hfn_int n) (hfn_prob n)
      (hkl_int_fn n), hkl_eq hg_meas hg_nn hg_int hg_prob hkl_int_g]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_tend
  have hstepA (n : ℕ) : TauCeti.wassersteinEDist 2
      (γ.withDensity fun y ↦ ENNReal.ofReal (fn n y)) γ ^ 2 ≤
      2 * klDiv (γ.withDensity fun y ↦ ENNReal.ofReal (fn n y)) γ := by
    obtain ⟨Rn, hRn, htail⟩ := hfn_tail n
    exact wassersteinEDist_sq_le_two_klDiv_of_continuous_compactPerturb (hfn_cont n) (by positivity)
      (hfn_ge n) hRn htail (hfn_prob n)
  calc TauCeti.wassersteinEDist 2 (γ.withDensity fun y ↦ ENNReal.ofReal (g y)) γ ^ 2
      ≤ liminf (fun n ↦ TauCeti.wassersteinEDist 2
          (γ.withDensity fun y ↦ ENNReal.ofReal (fn n y)) γ ^ 2) atTop :=
        wassersteinEDist_sq_le_liminf_of_L1 (fun n ↦ (hfn_cont n).measurable) hg_meas
          hfn_nn hg_nn hfn_int hg_int hfn_prob hg_prob hL1_tend
    _ ≤ liminf (fun n ↦ 2 * klDiv (γ.withDensity fun y ↦ ENNReal.ofReal (fn n y)) γ) atTop :=
        liminf_le_liminf (.of_forall hstepA) (by isBoundedDefault) (by isBoundedDefault)
    _ = 2 * klDiv (γ.withDensity fun y ↦ ENNReal.ofReal (g y)) γ :=
        ((ENNReal.continuous_const_mul (a := 2) ENNReal.ofNat_ne_top).continuousAt.tendsto.comp
          hkl_tend).liminf_eq

/-- **Talagrand's quadratic transportation–entropy inequality `T₂(1)` for the standard univariate
Gaussian law**: for every Borel probability measure `μ` on `ℝ` with
`klDiv μ (gaussianReal 0 1) ≠ ∞`,
`TauCeti.wassersteinEDist 2 μ (gaussianReal 0 1) ^ 2 ≤ 2 * klDiv μ (gaussianReal 0 1)`. -/
theorem hasQuadraticTransportEntropy_gaussianReal_zero_one :
    HasQuadraticTransportEntropy (gaussianReal 0 1) 1 := by
  let γ : Measure ℝ := gaussianReal 0 1
  intro μ hμprob hkl
  have hac : μ ≪ γ := (klDiv_ne_top_iff.mp hkl).1
  let ρ : ℝ → ℝ := fun y ↦ (μ.rnDeriv γ y).toReal
  have hρ_meas : Measurable ρ := (Measure.measurable_rnDeriv μ γ).ennreal_toReal
  have hρ_nn (y : ℝ) : 0 ≤ ρ y := ENNReal.toReal_nonneg
  have hρ_int : Integrable ρ γ := Measure.integrable_toReal_rnDeriv
  have hρ_prob : ∫ y, ρ y ∂γ = 1 := by rw [Measure.integral_toReal_rnDeriv hac, probReal_univ]
  have hμ_eq : γ.withDensity (fun y ↦ ENNReal.ofReal (ρ y)) = μ := by
    rw [withDensity_congr_ae ((Measure.rnDeriv_lt_top μ γ).mono fun _ hy ↦
      ENNReal.ofReal_toReal hy.ne), Measure.withDensity_rnDeriv_eq μ γ hac]
  let qn : ℕ → ℝ → ℝ := fun n y ↦
    let m : ℝ := (n : ℝ) + 2
    if |y| < m then max (1 / m) (min m (ρ y)) else 1
  have hqn_meas (n : ℕ) : Measurable (qn n) :=
    Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
      (measurable_const.max (measurable_const.min hρ_meas)) measurable_const
  have hqn_bounds (n : ℕ) (y : ℝ) : 1 / ((n : ℝ) + 2) ≤ qn n y ∧ qn n y ≤ (n : ℝ) + 2 := by
    have hm1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hm_inv : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; exact hm1
    dsimp only [qn]; split_ifs
    · exact ⟨le_max_left _ _, max_le (hm_inv.trans hm1) (min_le_left _ _)⟩
    · exact ⟨hm_inv, hm1⟩
  have hqn_nn (n : ℕ) (y : ℝ) : 0 ≤ qn n y :=
    le_trans (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2)) (hqn_bounds n y).1
  have hqn_between (n : ℕ) (y : ℝ) :
      (1 ≤ qn n y ∧ qn n y ≤ ρ y) ∨ (ρ y ≤ qn n y ∧ qn n y ≤ 1) := by
    have hm1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hm_inv : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; exact hm1
    dsimp only [qn]; split_ifs
    · rcases le_total 1 (ρ y) with h1 | h1
      · left; have hmin := le_min hm1 h1
        rw [max_eq_right (hm_inv.trans hmin)]; exact ⟨hmin, min_le_right _ _⟩
      · right; rw [min_eq_right (h1.trans hm1)]; exact ⟨le_max_right _ _, max_le hm_inv h1⟩
    · exact (le_total 1 (ρ y)).imp (⟨le_rfl, ·⟩) (⟨·, le_rfl⟩)
  have hqn_int (n : ℕ) : Integrable (qn n) γ :=
    (integrable_const ((n : ℝ) + 2)).mono' (hqn_meas n).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hqn_nn n y)]; exact (hqn_bounds n y).2)
  let Zn : ℕ → ℝ := fun n ↦ ∫ y, qn n y ∂γ
  let Pn : ℕ → ℝ := fun n ↦ ∫ y, max 0 (qn n y - 1) ∂γ
  let Nn : ℕ → ℝ := fun n ↦ ∫ y, max 0 (1 - qn n y) ∂γ
  have hZ_sub (n : ℕ) : Zn n - 1 = Pn n - Nn n := by
    have hpt (y : ℝ) : qn n y - 1 = max 0 (qn n y - 1) - max 0 (1 - qn n y) := by
      rcases le_total 1 (qn n y) with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [show Zn n - 1 = ∫ y, (qn n y - 1) ∂γ by
        rw [integral_sub (hqn_int n) (integrable_const 1), integral_const, probReal_univ,
          smul_eq_mul, one_mul],
      funext hpt, integral_sub (f := fun y ↦ max 0 (qn n y - 1)) (g := fun y ↦ max 0 (1 - qn n y))
        ((integrable_const 0).sup ((hqn_int n).sub (integrable_const 1)))
        ((integrable_const 0).sup ((integrable_const 1).sub (hqn_int n)))]
  let gn : ℕ → ℝ → ℝ := fun n y ↦
    if 1 < Zn n then
      if 1 < qn n y then 1 + (1 - (Zn n - 1) / Pn n) * (qn n y - 1) else qn n y
    else if Zn n < 1 then
      if qn n y < 1 then 1 - (1 - (1 - Zn n) / Nn n) * (1 - qn n y) else qn n y
    else qn n y
  have hgn_meas (n : ℕ) : Measurable (gn n) := by
    dsimp only [gn]; split_ifs
    · exact Measurable.ite (measurableSet_lt measurable_const (hqn_meas n))
        (measurable_const.add (measurable_const.mul ((hqn_meas n).sub measurable_const)))
        (hqn_meas n)
    · exact Measurable.ite (measurableSet_lt (hqn_meas n) measurable_const)
        (measurable_const.sub (measurable_const.mul (measurable_const.sub (hqn_meas n))))
        (hqn_meas n)
    · exact hqn_meas n
  have hPn_ge (n : ℕ) (hZ : 1 < Zn n) : Zn n - 1 ≤ Pn n := by
    linarith [hZ_sub n, show 0 ≤ Nn n from integral_nonneg fun _ ↦ le_max_left _ _]
  have hNn_ge (n : ℕ) (hZ : Zn n < 1) : 1 - Zn n ≤ Nn n := by
    linarith [hZ_sub n, show 0 ≤ Pn n from integral_nonneg fun _ ↦ le_max_left _ _]
  have hgn_between_qn (n : ℕ) (y : ℝ) :
      (1 ≤ gn n y ∧ gn n y ≤ qn n y) ∨ (qn n y ≤ gn n y ∧ gn n y ≤ 1) := by
    dsimp only [gn]; split_ifs with hZ1 hq1 hZ2 hq2
    · left
      have hPpos : 0 < Pn n := lt_of_lt_of_le (by linarith) (hPn_ge n hZ1)
      have hθ0 : 0 ≤ 1 - (Zn n - 1) / Pn n := by
        rw [sub_nonneg, div_le_one hPpos]; exact hPn_ge n hZ1
      have hθ1 : 1 - (Zn n - 1) / Pn n ≤ 1 := by
        linarith [div_nonneg (show 0 ≤ Zn n - 1 by linarith) hPpos.le]
      constructor <;> nlinarith
    · exact (le_total 1 (qn n y)).imp (⟨·, le_rfl⟩) (⟨le_rfl, ·⟩)
    · right
      have hNpos : 0 < Nn n := lt_of_lt_of_le (by linarith) (hNn_ge n hZ2)
      have hθ0 : 0 ≤ 1 - (1 - Zn n) / Nn n := by
        rw [sub_nonneg, div_le_one hNpos]; exact hNn_ge n hZ2
      have hθ1 : 1 - (1 - Zn n) / Nn n ≤ 1 := by
        linarith [div_nonneg (show 0 ≤ 1 - Zn n by linarith) hNpos.le]
      constructor <;> nlinarith
    · exact (le_total 1 (qn n y)).imp (⟨·, le_rfl⟩) (⟨le_rfl, ·⟩)
    · exact (le_total 1 (qn n y)).imp (⟨·, le_rfl⟩) (⟨le_rfl, ·⟩)
  have hgn_bounds (n : ℕ) (y : ℝ) : 1 / ((n : ℝ) + 2) ≤ gn n y ∧ gn n y ≤ (n : ℝ) + 2 := by
    have hm1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hm_inv : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; exact hm1
    rcases hgn_between_qn n y with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hm_inv.trans h1, h2.trans (hqn_bounds n y).2⟩
    · exact ⟨(hqn_bounds n y).1.trans h1, h2.trans hm1⟩
  have hgn_nn (n : ℕ) (y : ℝ) : 0 ≤ gn n y :=
    le_trans (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2)) (hgn_bounds n y).1
  have hgn_tail (n : ℕ) (y : ℝ) (hy : (n : ℝ) + 2 ≤ |y|) : gn n y = 1 := by
    have hq1 : qn n y = 1 := ite_eq_right (not_lt.mpr hy)
    dsimp only [gn]; split_ifs <;> simp [hq1]
  have hgn_int (n : ℕ) : Integrable (gn n) γ :=
    (integrable_const ((n : ℝ) + 2)).mono' (hgn_meas n).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgn_nn n y)]; exact (hgn_bounds n y).2)
  have hgn_prob_and_diff (n : ℕ) :
      ∫ y, gn n y ∂γ = 1 ∧ ∫ y, |gn n y - qn n y| ∂γ = |1 - Zn n| := by
    by_cases hZ1 : 1 < Zn n
    · have hPpos : 0 < Pn n := lt_of_lt_of_le (by linarith) (hPn_ge n hZ1)
      have hdiff (y : ℝ) : gn n y - qn n y = -((Zn n - 1) / Pn n) * max 0 (qn n y - 1) := by
        dsimp only [gn]; rw [ite_eq_left hZ1]; split_ifs with hq
        · rw [max_eq_right (by linarith)]; ring
        · rw [max_eq_left (by linarith)]; ring
      have hle (y : ℝ) : gn n y - qn n y ≤ 0 := by
        rw [hdiff]; nlinarith [div_nonneg (show 0 ≤ Zn n - 1 by linarith) hPpos.le,
          le_max_left (0 : ℝ) (qn n y - 1)]
      have hint := integral_sub (hgn_int n) (hqn_int n)
      rw [funext hdiff, integral_const_mul, show ∫ y, max 0 (qn n y - 1) ∂γ = Pn n from rfl,
        neg_mul, div_mul_cancel₀ _ hPpos.ne'] at hint
      refine ⟨by linarith, ?_⟩
      rw [show (fun y ↦ |gn n y - qn n y|) = fun y ↦ -(gn n y - qn n y) from
          funext fun y ↦ abs_of_nonpos (hle y),
        integral_neg, integral_sub (hgn_int n) (hqn_int n), abs_of_neg (by linarith)]
      linarith
    · by_cases hZ2 : Zn n < 1
      · have hNpos : 0 < Nn n := lt_of_lt_of_le (by linarith) (hNn_ge n hZ2)
        have hdiff (y : ℝ) : gn n y - qn n y = ((1 - Zn n) / Nn n) * max 0 (1 - qn n y) := by
          dsimp only [gn]; rw [ite_eq_right hZ1, ite_eq_left hZ2]; split_ifs with hq
          · rw [max_eq_right (by linarith)]; ring
          · rw [max_eq_left (by linarith)]; ring
        have hge (y : ℝ) : 0 ≤ gn n y - qn n y := by
          rw [hdiff]; exact mul_nonneg (div_nonneg (by linarith) hNpos.le) (le_max_left _ _)
        have hint := integral_sub (hgn_int n) (hqn_int n)
        rw [funext hdiff, integral_const_mul, show ∫ y, max 0 (1 - qn n y) ∂γ = Nn n from rfl,
          div_mul_cancel₀ _ hNpos.ne'] at hint
        refine ⟨by linarith, ?_⟩
        rw [show (fun y ↦ |gn n y - qn n y|) = fun y ↦ gn n y - qn n y from
            funext fun y ↦ abs_of_nonneg (hge y),
          integral_sub (hgn_int n) (hqn_int n), abs_of_pos (by linarith)]
        linarith
      · have hZeq : Zn n = 1 := le_antisymm (not_lt.mp hZ1) (not_lt.mp hZ2)
        have heq : gn n = qn n := funext fun y ↦ by simp [gn, hZ1, hZ2]
        exact ⟨heq ▸ hZeq, by simp [heq, hZeq]⟩
  have hqn_L1 : Tendsto (fun n ↦ ∫ y, |qn n y - ρ y| ∂γ) atTop (𝓝 0) := by
    have hpt (y : ℝ) : Tendsto (fun n ↦ |qn n y - ρ y|) atTop (𝓝 0) := by
      have hev : ∀ᶠ n : ℕ in atTop, qn n y = ρ y ∨ ρ y = 0 ∧ qn n y = 1 / ((n : ℝ) + 2) := by
        obtain ⟨N, hN⟩ := exists_nat_gt (max |y| (max (ρ y) (if ρ y = 0 then 0 else (ρ y)⁻¹)))
        filter_upwards [eventually_ge_atTop N] with n hn
        have hn_gt : max |y| (max (ρ y) (if ρ y = 0 then 0 else (ρ y)⁻¹)) < (n : ℝ) + 2 :=
          lt_of_lt_of_le hN (by exact_mod_cast le_trans hn (Nat.le_add_right n 2))
        dsimp only [qn]
        rw [ite_eq_left ((le_max_left _ _).trans_lt hn_gt),
          min_eq_right (((le_max_left _ _).trans (le_max_right _ _)).trans hn_gt.le)]
        by_cases h0 : ρ y = 0
        · right; rw [h0, max_eq_left (by positivity)]; exact ⟨rfl, rfl⟩
        · left
          have hinv_lt : (ρ y)⁻¹ < (n : ℝ) + 2 := by
            simpa [h0] using ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn_gt
          exact max_eq_right <| by
            rw [one_div, inv_le_comm₀ (by positivity) (lt_of_le_of_ne (hρ_nn y) (Ne.symm h0))]
            exact hinv_lt.le
      refine tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hev] with n hn
      rcases hn with h | ⟨h0, h1⟩
      · rw [h, sub_self, abs_zero, dist_self]; positivity
      · rw [Real.dist_eq, sub_zero, abs_abs, h0, sub_zero, h1, abs_of_pos (by positivity)]
        gcongr; norm_num
    simpa using tendsto_integral_of_dominated_convergence (F := fun n y ↦ |qn n y - ρ y|)
      (fun y ↦ 1 + 2 * ρ y)
      (fun n ↦ (continuous_abs.measurable.comp ((hqn_meas n).sub hρ_meas)).aestronglyMeasurable)
      ((integrable_const 1).add (hρ_int.const_mul 2))
      (fun n ↦ ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        have hq_le : qn n y ≤ 1 + ρ y := by
          rcases hqn_between n y with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hρ_nn y]
        constructor <;> linarith [hqn_nn n y, hρ_nn y])
      (ae_of_all _ hpt)
  have hgn_L1 : Tendsto (fun n ↦ ∫ y, |gn n y - ρ y| ∂γ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa using hqn_L1.const_mul 2)
    have hZ_abs : |1 - Zn n| ≤ ∫ y, |qn n y - ρ y| ∂γ := by
      rw [abs_sub_comm, show Zn n - 1 = ∫ y, (qn n y - ρ y) ∂γ by
        rw [integral_sub (hqn_int n) hρ_int, hρ_prob]]
      exact abs_integral_le_integral_abs
    calc ∫ y, |gn n y - ρ y| ∂γ
        ≤ ∫ y, (|gn n y - qn n y| + |qn n y - ρ y|) ∂γ :=
            integral_mono ((hgn_int n).sub hρ_int).abs
              (((hgn_int n).sub (hqn_int n)).abs.add ((hqn_int n).sub hρ_int).abs)
              fun y ↦ by simpa using abs_add_le (gn n y - qn n y) (qn n y - ρ y)
      _ = |1 - Zn n| + ∫ y, |qn n y - ρ y| ∂γ := by
            rw [integral_add (f := fun y ↦ |gn n y - qn n y|) (g := fun y ↦ |qn n y - ρ y|)
              ((hgn_int n).sub (hqn_int n)).abs ((hqn_int n).sub hρ_int).abs,
              (hgn_prob_and_diff n).2]
      _ ≤ 2 * ∫ y, |qn n y - ρ y| ∂γ := by linarith
  have hstepB1 (n : ℕ) : TauCeti.wassersteinEDist 2
      (γ.withDensity fun y ↦ ENNReal.ofReal (gn n y)) γ ^ 2 ≤ 2 * klDiv μ γ := by
    refine (wassersteinEDist_sq_le_two_klDiv_of_bounded_compactPerturb (hgn_meas n) (by positivity)
      (fun y ↦ (hgn_bounds n y).1) (fun y ↦ (hgn_bounds n y).2) (by positivity)
      (hgn_tail n) (hgn_prob_and_diff n).1).trans (mul_le_mul_right ?_ 2)
    rw [klDiv_withDensity_ofReal_eq_lintegral_klFun (hgn_meas n) (hgn_nn n) (hgn_int n)
        (hgn_prob_and_diff n).1, klDiv_eq_lintegral_klFun_of_ac hac]
    exact lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal <|
      (klFun_le_of_between_one (hgn_nn n y) (hqn_nn n y) (hgn_between_qn n y)).trans
        (klFun_le_of_between_one (hqn_nn n y) (hρ_nn y) (hqn_between n y))
  calc TauCeti.wassersteinEDist 2 μ γ ^ 2
      ≤ liminf (fun n ↦ TauCeti.wassersteinEDist 2
          (γ.withDensity fun y ↦ ENNReal.ofReal (gn n y)) γ ^ 2) atTop :=
        hμ_eq ▸ wassersteinEDist_sq_le_liminf_of_L1 hgn_meas hρ_meas hgn_nn hρ_nn hgn_int hρ_int
          (fun n ↦ (hgn_prob_and_diff n).1) hρ_prob hgn_L1
    _ ≤ liminf (fun _ : ℕ ↦ 2 * klDiv μ γ) atTop :=
        liminf_le_liminf (.of_forall hstepB1) (by isBoundedDefault) (by isBoundedDefault)
    _ = 2 * ((1 : ℝ≥0) : ℝ≥0∞) * klDiv μ γ := by rw [liminf_const]; simp

end OneDimGaussian

section GaussianAndWitnesses

/-- **Talagrand's quadratic transportation–entropy inequality `T₂(v)` for univariate Gaussian
laws**: every real Gaussian measure `gaussianReal m v` (`m : ℝ`, `v : ℝ≥0`), including the
degenerate Dirac case `v = 0`, satisfies `HasQuadraticTransportEntropy (gaussianReal m v) v`. -/
theorem hasQuadraticTransportEntropy_gaussianReal (m : ℝ) (v : ℝ≥0) :
    HasQuadraticTransportEntropy (gaussianReal m v) v := by
  let g : ℝ → ℝ := (m + ·) ∘ ((v.sqrt : ℝ) * ·)
  have hg_meas : Measurable g := (measurable_const_add m).comp (measurable_const_mul (v.sqrt : ℝ))
  have hg_lip : LipschitzWith v.sqrt g :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [g, Function.comp_apply, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
        abs_of_nonneg v.sqrt.coe_nonneg, le_rfl]
  have hmap_eq : (gaussianReal 0 1).map g = gaussianReal m v := by
    rw [← Measure.map_map (measurable_const_add m) (measurable_const_mul (v.sqrt : ℝ)),
      gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1; ext; simp
  have hpush := hasQuadraticTransportEntropy_gaussianReal_zero_one.map measurable_edist
    hg_meas hg_lip
  rwa [hmap_eq, NNReal.sq_sqrt, mul_one] at hpush

/-- **Talagrand's quadratic transportation–entropy inequality `T₂(1)` for the standard multivariate
Gaussian measure**: on any finite-dimensional real inner product space `E`, `stdGaussian E`
satisfies `HasQuadraticTransportEntropy (stdGaussian E) 1`. -/
theorem hasQuadraticTransportEntropy_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    HasQuadraticTransportEntropy (stdGaussian E) 1 := by
  let d := Module.finrank ℝ E
  have hmom_real : TauCeti.HasFiniteMoment 2 (gaussianReal 0 1) := by
    rw [TauCeti.hasFiniteMoment_def]
    refine ⟨0, (memLp_id_gaussianReal 2).congr_eNorm measurable_edist_right.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)⟩
    simp [edist_dist, Real.eNorm_eq_ofReal_abs]
  have hpi : HasQuadraticTransportEntropy (stdGaussian (EuclideanSpace ℝ (Fin d))) 1 := by
    rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
    exact hasQuadraticTransportEntropy_pi_euclideanSpace (fun _ ↦ hmom_real)
      (fun _ ↦ hasQuadraticTransportEntropy_gaussianReal_zero_one)
  let b : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ E).repr.symm
  have hpush := hpi.map measurable_edist b.continuous.measurable b.isometry.lipschitzWith
  rwa [ProbabilityTheory.stdGaussian_map b, one_pow, one_mul] at hpush

/-- **Unconditional Talagrand quadratic transportation–entropy bound for `stdGaussian E`**: for
every Borel probability measure `μ` on a finite-dimensional real inner product space `E` (including
when `klDiv μ (stdGaussian E) = ∞`),
`TauCeti.wassersteinEDist 2 μ (stdGaussian E) ^ 2 ≤ 2 * klDiv μ (stdGaussian E)`. -/
theorem wassersteinEDist_two_sq_le_two_mul_klDiv_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2 μ (stdGaussian E) ^ 2 ≤ 2 * klDiv μ (stdGaussian E) := by
  simpa using (hasQuadraticTransportEntropy_stdGaussian E).wassersteinEDist_sq_le_of_pos
    zero_lt_one μ

/-- Exact `2`-Wasserstein distance between two equal-variance univariate Gaussian laws:
`TauCeti.wassersteinEDist 2 (gaussianReal m₁ v) (gaussianReal m₂ v) = ENNReal.ofReal |m₁ - m₂|`. -/
theorem wassersteinEDist_two_gaussianReal_same_var (m₁ m₂ : ℝ) (v : ℝ≥0) :
    TauCeti.wassersteinEDist 2 (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal |m₁ - m₂| := by
  rw [TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub one_le_two]
  have hcongr : (fun t ↦ (gaussianReal m₁ v).quantile t - (gaussianReal m₂ v).quantile t) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ m₁ - m₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [TauCeti.Probability.quantile_gaussianReal_eq_add_mul m₁ v hu,
      TauCeti.Probability.quantile_gaussianReal_eq_add_mul m₂ v hu]
    ring
  rw [eLpNorm_congr_ae hcongr, eLpNorm_const (m₁ - m₂) two_ne_zero (by simp)]
  simp [Real.eNorm_eq_ofReal_abs]

/-- **Sharp equality witness for Talagrand's `T₂(1)` inequality**: for every mean shift `m : ℝ`,
`gaussianReal m 1` attains exact equality against `gaussianReal 0 1` with
`W₂(gaussianReal m 1, gaussianReal 0 1) ^ 2 = ENNReal.ofReal (m ^ 2) = 2 * klDiv`. -/
theorem wassersteinEDist_two_sq_gaussianReal_eq_two_mul_klDiv (m : ℝ) :
    TauCeti.wassersteinEDist 2 (gaussianReal m 1) (gaussianReal 0 1) ^ 2 =
        ENNReal.ofReal (m ^ 2) ∧
      ENNReal.ofReal (m ^ 2) = 2 * klDiv (gaussianReal m 1) (gaussianReal 0 1) := by
  constructor
  · rw [wassersteinEDist_two_gaussianReal_same_var m 0 1, sub_zero,
      ← ENNReal.ofReal_pow (abs_nonneg m), sq_abs]
  · rw [klDiv_gaussianReal_same_var m 0 one_ne_zero, sub_zero, NNReal.coe_one, mul_one,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring

/-- **Exact characterization of `T₂(c)` for univariate Gaussian laws**: `gaussianReal m v` satisfies
`HasQuadraticTransportEntropy (gaussianReal m v) c` if and only if `v ≤ c`. -/
theorem hasQuadraticTransportEntropy_gaussianReal_iff {m : ℝ} {v c : ℝ≥0} :
    HasQuadraticTransportEntropy (gaussianReal m v) c ↔ v ≤ c := by
  refine ⟨fun h ↦ ?_, fun hvc ↦ (hasQuadraticTransportEntropy_gaussianReal m v).mono hvc⟩
  rcases eq_or_ne v 0 with rfl | hv
  · exact zero_le
  · have hineq := h (gaussianReal (m + 1) v) inferInstance (klDiv_gaussianReal_ne_top hv hv)
    rw [wassersteinEDist_two_gaussianReal_same_var (m + 1) m v, add_sub_cancel_left, abs_one,
      ENNReal.ofReal_one, one_pow, klDiv_gaussianReal_same_var (m + 1) m hv, add_sub_cancel_left,
      one_pow] at hineq
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hrhs : 2 * (c : ℝ≥0∞) * ENNReal.ofReal (1 / (2 * (v : ℝ))) =
        ENNReal.ofReal ((c : ℝ) / (v : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [hrhs, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
    have hcv : (v : ℝ) ≤ (c : ℝ) := by rwa [le_div_iff₀ hv_pos, one_mul] at hineq
    exact_mod_cast hcv

/-- **Sharpness negative witness**: `gaussianReal 0 2` does not satisfy `T₂(1)`. -/
theorem not_hasQuadraticTransportEntropy_gaussianReal_zero_two_one :
    ¬ HasQuadraticTransportEntropy (gaussianReal 0 2) 1 := by
  rw [hasQuadraticTransportEntropy_gaussianReal_iff]
  norm_num

end GaussianAndWitnesses

end InformationTheory
