module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Distance
public import TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.Extreme
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso

import PaperLib.Combinatorics.DenseGraphLimits.Quasirandom
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Algebra.GroupAction.FiniteSupportPerm
import TauCeti.Combinatorics.DenseGraphLimits.CutMetric.Triangle
import TauCeti.Combinatorics.DenseGraphLimits.ExchangeableGraphLaw.DissociatedRepresentation
import TauCeti.Combinatorics.DenseGraphLimits.Separation.Inverse
import TauCeti.MeasureTheory.Group.CountableAction
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Pure Graphons, Twin-Free Quotients, and Permutation-Ergodic Graph Laws

A graphon `W` on `(Ω, μ)` is **pure** (`Graphon.IsPure`) when, outside a null set `N`, two points
with almost everywhere equal slices `W x · =ᵃᵉ W y ·` are identical. Pure graphons are the
canonical representatives of isomorphism classes up to measure-preserving bijection modulo null
sets: two pure graphons on atomless standard Borel probability spaces have `cutDist U W = 0` (or
equivalently `infiniteSampleLaw U = infiniteSampleLaw W`) iff there exists a modulo-null
measure-preserving isomorphism `T : TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂` intertwining `U` and `W`
almost everywhere. Conversely, any graphon on a standard Borel space whose twin relation has
product measure zero admits a measure-preserving quotient onto a pure unit-interval graphon.

On infinite graphs `SimpleGraph ℕ`, permutation-invariant probability measures
(`DenseGraphLimits.IsPermInvariant`) and permutation-ergodic probability measures
(`DenseGraphLimits.IsPermErgodic`) coincide with
`TauCeti.DenseGraphLimits.exchangeableGraphProbabilityMeasures` and its extreme points, hence with
graphon sampling laws `TauCeti.DenseGraphLimits.infiniteSampleLaw W`, and distinct
permutation-ergodic measures are mutually singular.

## Main declarations

- Pure graphons and isomorphism invariance (`Graphon.IsPure`, `Graphon.IsPure.ae_eq_imp_eq`,
  `Graphon.IsPure.comap_of_mod0MeasureIso`), optimal zero-cut-distance couplings
  (`exists_coupling_cutNorm_overlayDiff_eq_zero_of_cutDist_eq_zero`), rigidity
  (`Graphon.IsPure.exists_mod0MeasureIso_of_cutDist_eq_zero`,
  `Graphon.IsPure.exists_mod0MeasureIso_of_infiniteSampleLaw_eq`), and pure unit-interval
  quotients (`Graphon.exists_pure_quotient`).
- Permutation-invariant and permutation-ergodic laws on `SimpleGraph ℕ`
  (`DenseGraphLimits.IsPermInvariant`, `DenseGraphLimits.IsPermErgodic`,
  `DenseGraphLimits.isPermInvariant_iff_mem_exchangeableGraphProbabilityMeasures`,
  `DenseGraphLimits.isPermErgodic_iff_mem_extremePoints`,
  `TauCeti.DenseGraphLimits.isPermErgodic_infiniteSampleLaw`,
  `DenseGraphLimits.exists_graphon_of_isPermErgodic`,
  `DenseGraphLimits.mutuallySingular_of_isPermErgodic_ne`).

## References

* F. V. Petrov, A. M. Vershik, *Uncountable Graphs and Invariant Measures on the Set of
  Universal Countable Graphs*, arXiv:0804.3386 (2008) (source licensed under CC BY 3.0).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology unitInterval

namespace TauCeti.DenseGraphLimits

private lemma measurable_graphon_left {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) (x : Ω) : Measurable (fun y ↦ W x y) :=
  W.measurable.comp (measurable_const.prodMk measurable_id)

private lemma measurable_graphon_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) (y : Ω) : Measurable (fun x ↦ W x y) :=
  W.measurable.comp (measurable_id.prodMk measurable_const)

private lemma graphon_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) (x y : Ω) : W x y ∈ Icc (0 : ℝ) 1 :=
  ⟨W.nonneg x y, W.le_one x y⟩

private lemma indicator_one_mem_Icc {α : Type*} (s : Set α) (x : α) :
    s.indicator (1 : α → ℝ) x ∈ Icc (0 : ℝ) 1 := by classical by_cases hx : x ∈ s <;> simp [hx]

private lemma mem_Icc_neg_one_of_Icc01 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [hx.1], hx.2⟩

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_sub_le_iff.2 ⟨by linarith [ha.2, hb.1], by linarith [hb.2, ha.1]⟩

private lemma measurable_abs_sub {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ |f x - g x|) :=
  continuous_abs.measurable.comp (hf.sub hg)

private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f μ := (integrable_const C).mono' hf.aestronglyMeasurable
  (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

private lemma integrable_of_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Integrable f μ :=
  integrable_of_abs_le μ hf 1 fun x ↦ by rw [abs_of_nonneg (hf01 x).1]; exact (hf01 x).2

private lemma integrable_abs_sub_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x ↦ |f x - g x|) μ := integrable_of_abs_le μ (measurable_abs_sub hf hg) 1
  fun x ↦ by rw [abs_abs]; exact abs_sub_le_one_of_mem_Icc (hf01 x) (hg01 x)

private lemma integral_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Icc (0 : ℝ) 1 := ⟨integral_nonneg fun x ↦ (hf01 x).1,
  (integral_mono (integrable_of_mem_Icc μ hf hf01) (integrable_const (1 : ℝ))
    fun x ↦ (hf01 x).2).trans_eq (by simp)⟩

private lemma integral_abs_sub_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (c : ℝ) {h : α → ℝ} (hi : Integrable h μ) :
    |c - ∫ x, h x ∂μ| ≤ ∫ x, |c - h x| ∂μ := by
  rw [show c - ∫ x, h x ∂μ = ∫ x, (c - h x) ∂μ by rw [integral_sub (integrable_const _) hi]; simp,
    ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae <|
    ae_of_all _ fun _ ↦ Real.norm_eq_abs _

private lemma ae_eq_of_integral_abs_sub_eq_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (h0 : ∫ x, |f x - g x| ∂μ = 0) : f =ᵐ[μ] g :=
  ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
    (integrable_abs_sub_Icc μ hf hg hf01 hg01)).1 h0).mono fun _ hx ↦ by
      simp only [Pi.zero_apply, abs_eq_zero, sub_eq_zero] at hx; exact hx

private lemma ae_prod_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [IsProbabilityMeasure ν] {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ q ∂(μ.prod ν), p q.1 :=
  (⟨measurable_fst, Measure.fst_prod⟩ :
    MeasurePreserving Prod.fst (μ.prod ν) μ).quasiMeasurePreserving.ae hp

private lemma ae_prod_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [IsProbabilityMeasure μ] [SFinite ν] {p : β → Prop} (hp : ∀ᵐ y ∂ν, p y) :
    ∀ᵐ q ∂(μ.prod ν), p q.2 :=
  (⟨measurable_snd, Measure.snd_prod⟩ :
    MeasurePreserving Prod.snd (μ.prod ν) ν).quasiMeasurePreserving.ae hp

private lemma integrable_of_continuous {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [CompactSpace α] (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### 1. Pure graphons -/

section Pure

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']

namespace Graphon

/-- A graphon `W` on `(Ω, μ)` is **pure** if, outside a measurable `μ`-null set `N`, any two
points `x, y ∉ N` whose slices `W x ·` and `W y ·` agree `μ`-almost everywhere are equal. -/
def IsPure (W : Graphon Ω μ) : Prop :=
  ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧
    ∀ x ∉ N, ∀ y ∉ N, (∀ᵐ z ∂μ, W x z = W y z) → x = y

/-- Defining statement of `Graphon.IsPure`. -/
theorem isPure_def (W : Graphon Ω μ) : W.IsPure = ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧
    ∀ x ∉ N, ∀ y ∉ N, (∀ᵐ z ∂μ, W x z = W y z) → x = y := by rfl

/-- A graphon `W` is pure iff there is a measurable null set off which `W x · =ᵃᵉ W y ·` forces
`x = y`. -/
@[simp, grind =]
theorem isPure_iff (W : Graphon Ω μ) : W.IsPure ↔ ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧
    ∀ x ∉ N, ∀ y ∉ N, (∀ᵐ z ∂μ, W x z = W y z) → x = y := by rfl

/-- For a pure graphon, almost every pair of points `(x, y)` with almost everywhere equal slices
is equal. -/
theorem IsPure.ae_eq_imp_eq {W : Graphon Ω μ} (hW : W.IsPure) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (∀ᵐ z ∂μ, W x z = W y z) → x = y := by
  obtain ⟨N, -, hN0, h⟩ := hW
  have hNc : ∀ᵐ x ∂μ, x ∉ N := ae_iff.2 (by simpa using hN0)
  filter_upwards [hNc] with x hx; filter_upwards [hNc] with y hy heq; exact h x hx y hy heq

private theorem isPure_comap_of_mod0MeasureIso {W : Graphon Ω μ}
    (e : TauCeti.Mod0MeasureIso Ω' Ω μ' μ) (hW : W.IsPure) :
    (W.comap e.toFun e.measurable_toFun μ').IsPure := by
  obtain ⟨N, hNm, hN0, hpure⟩ := hW
  let M' : Set Ω' := toMeasurable μ' {x' : Ω' | e.invFun (e.toFun x') ≠ x'}
  refine ⟨e.toFun ⁻¹' N ∪ M', (hNm.preimage e.measurable_toFun).union
    (measurableSet_toMeasurable _ _), measure_union_null
    (by rw [← Measure.map_apply e.measurable_toFun hNm, e.map_toFun, hN0])
    (by rw [measure_toMeasurable]; exact ae_iff.1 e.left_inv_ae), fun x' hx' y' hy' hslice ↦ ?_⟩
  have hinv : ∀ z' ∉ e.toFun ⁻¹' N ∪ M', e.invFun (e.toFun z') = z' := fun _ hz' ↦
    not_ne_iff.1 fun h ↦ hz' (Or.inr (subset_toMeasurable _ _ h))
  have hslice' : ∀ᵐ z ∂μ, W (e.toFun x') z = W (e.toFun y') z := by
    filter_upwards [e.symm.measurePreserving.quasiMeasurePreserving.ae hslice,
      e.right_inv_ae] with z hz hrz
    simpa only [comap_apply, e.symm_toFun, id_eq, hrz] using hz
  rw [← hinv x' hx', ← hinv y' hy',
    hpure _ (fun h ↦ hx' (Or.inl h)) _ (fun h ↦ hy' (Or.inl h)) hslice']

/-- Purity is invariant under pulling back along a modulo-null measure-preserving isomorphism. -/
theorem IsPure.comap_of_mod0MeasureIso (W : Graphon Ω μ)
    (e : TauCeti.Mod0MeasureIso Ω' Ω μ' μ) :
    (W.comap e.toFun e.measurable_toFun μ').IsPure ↔ W.IsPure := by
  refine ⟨fun hW' ↦ ?_, fun hW ↦ isPure_comap_of_mod0MeasureIso e hW⟩
  obtain ⟨N', hN'm, hN'0, hpure'⟩ := isPure_comap_of_mod0MeasureIso e.symm hW'
  let M : Set Ω := toMeasurable μ {x : Ω | e.toFun (e.invFun x) ≠ x}
  refine ⟨N' ∪ M, hN'm.union (measurableSet_toMeasurable _ _),
    measure_union_null hN'0 (by rw [measure_toMeasurable]; exact ae_iff.1 e.right_inv_ae),
    fun x hx y hy hslice ↦ hpure' x (fun h ↦ hx (Or.inl h)) y (fun h ↦ hy (Or.inl h)) ?_⟩
  have hinv : ∀ z ∉ N' ∪ M, e.toFun (e.invFun z) = z := fun _ hz ↦
    not_ne_iff.1 fun h ↦ hz (Or.inr (subset_toMeasurable _ _ h))
  filter_upwards [hslice, e.right_inv_ae] with z hz hrz
  simpa only [comap_apply, e.symm_toFun, hinv x hx, hinv y hy, id_eq, hrz] using hz

end Graphon

end Pure

/-! ### 2. Optimal couplings at zero cut distance -/

section CouplingAttainment

private lemma l1_approx_mem_Icc_of_measurable {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [BorelSpace α] [CompactSpace α] [SecondCountableTopology α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(α, ℝ), (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ ∫ x, |g x - f x| ∂μ < ε := by
  have hmem : MemLp f 1 μ := MemLp.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf01 x).1]; exact (hf01 x).2)
  obtain ⟨g₀, hg₀⟩ := Metric.denseRange_iff.1
    (ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num)) (hmem.toLp f) ε hε
  have hfi := integrable_of_mem_Icc μ hf hf01
  have hint : Integrable (fun x ↦ g₀ x - f x) μ :=
    (integrable_of_continuous μ g₀.continuous).sub hfi
  have hae : (⇑(ContinuousMap.toLp (E := ℝ) 1 μ ℝ g₀ - hmem.toLp f) : α → ℝ) =ᵐ[μ]
      fun x ↦ g₀ x - f x := by
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp (E := ℝ) 1 μ ℝ g₀) (hmem.toLp f),
      ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ g₀, hmem.coeFn_toLp] with x h1 h2 h3
    simp only [Pi.sub_apply] at h1; rw [h1, h2, h3]
  rw [← dist_comm, dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hae,
    eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
    show (∫ x, ‖g₀ x - f x‖ ∂μ) = ∫ x, |g₀ x - f x| ∂μ from
      integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)] at hg₀
  let g : C(α, ℝ) := ⟨fun x ↦ max 0 (min 1 (g₀ x)),
    continuous_const.max (continuous_const.min g₀.continuous)⟩
  refine ⟨g, fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    (integral_mono (f := fun x ↦ |g x - f x|) (g := fun x ↦ |g₀ x - f x|)
      ((integrable_of_continuous μ g.continuous).sub hfi).abs hint.abs fun x ↦ ?_).trans_lt hg₀⟩
  have hfx0 : 0 ≤ f x := (hf01 x).1; have hfx1 : f x ≤ 1 := (hf01 x).2; dsimp [g]
  rcases le_total (g₀ x) 0 with h0 | h0
  · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0, abs_of_nonpos (sub_nonpos.2 hfx0),
      abs_of_nonpos (by linarith)]; linarith
  · rcases le_total (g₀ x) 1 with h1 | h1
    · rw [min_eq_right h1, max_eq_right h0]
    · rw [min_eq_left h1, max_eq_right zero_le_one, abs_of_nonneg (sub_nonneg.2 hfx1),
        abs_of_nonneg (by linarith)]; linarith

private lemma abs_integral_sub_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g e₁ e₂ : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (he₁ : Integrable e₁ μ) (he₂ : Integrable e₂ μ) (hpt : ∀ x, |f x - g x| ≤ e₁ x + e₂ x) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ∫ x, e₁ x ∂μ + ∫ x, e₂ x ∂μ := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs, ← integral_add he₁ he₂]
  exact (norm_integral_le_integral_norm _).trans (integral_mono (hf.sub hg).norm (he₁.add he₂)
    fun x ↦ by rw [Real.norm_eq_abs]; exact hpt x)

private lemma overlayDiff_testIntegral_approx (U W : Graphon I (volume : Measure I))
    (Uc Wc f g : C(I × I, ℝ)) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg01 : ∀ y, g y ∈ Icc (0 : ℝ) 1) {ρ : Measure (I × I)} (hρ : IsCoupling ρ volume volume) :
    |(overlayDiff U W ρ).testIntegral ρ f g -
        ∫ q : (I × I) × (I × I), (Uc (q.1.1, q.2.1) - Wc (q.1.2, q.2.2)) * (f q.1 * g q.2)
          ∂(ρ.prod ρ)| ≤
      (∫ p : I × I, |Uc p - U p.1 p.2| ∂((volume : Measure I).prod volume)) +
        (∫ p : I × I, |Wc p - W p.1 p.2| ∂((volume : Measure I).prod volume)) := by
  let _ := hρ.isProbabilityMeasure
  have hmp1 := hρ.measurePreserving_fst.prod hρ.measurePreserving_fst
  have hmp2 := hρ.measurePreserving_snd.prod hρ.measurePreserving_snd
  have hUc_m : Measurable fun p : I × I ↦ |Uc p - U p.1 p.2| :=
    measurable_abs_sub Uc.continuous.measurable U.measurable
  have hWc_m : Measurable fun p : I × I ↦ |Wc p - W p.1 p.2| :=
    measurable_abs_sub Wc.continuous.measurable W.measurable
  have hUc_i : Integrable (fun q : (I × I) × (I × I) ↦ |Uc (q.1.1, q.2.1) - U q.1.1 q.2.1|)
      (ρ.prod ρ) := hmp1.integrable_comp_of_integrable ((integrable_of_continuous _
    Uc.continuous).sub (integrable_of_mem_Icc _ U.measurable
      fun p ↦ graphon_mem_Icc U p.1 p.2)).abs
  have hWc_i : Integrable (fun q : (I × I) × (I × I) ↦ |Wc (q.1.2, q.2.2) - W q.1.2 q.2.2|)
      (ρ.prod ρ) := hmp2.integrable_comp_of_integrable ((integrable_of_continuous _
    Wc.continuous).sub (integrable_of_mem_Icc _ W.measurable
      fun p ↦ graphon_mem_Icc W p.1 p.2)).abs
  rw [SymmKernel.testIntegral_def]
  refine (abs_integral_sub_integral_le (ρ.prod ρ) ((overlayDiff U W ρ).integrable_testIntegrand
    ρ f.continuous.measurable g.continuous.measurable (fun x ↦ mem_Icc_neg_one_of_Icc01 (hf01 x))
    (fun y ↦ mem_Icc_neg_one_of_Icc01 (hg01 y))) (integrable_of_continuous _ (by fun_prop))
    hUc_i hWc_i fun q ↦ ?_).trans_eq ?_
  · rw [overlayDiff_apply, show f q.1 * g q.2 * (U q.1.1 q.2.1 - W q.1.2 q.2.2) -
        (Uc (q.1.1, q.2.1) - Wc (q.1.2, q.2.2)) * (f q.1 * g q.2) = (f q.1 * g q.2) *
          ((U q.1.1 q.2.1 - Uc (q.1.1, q.2.1)) - (W q.1.2 q.2.2 - Wc (q.1.2, q.2.2))) by ring,
      abs_mul]
    have hfg : |f q.1 * g q.2| ≤ 1 := abs_le.2 ⟨by nlinarith [(hf01 q.1).1, (hg01 q.2).1],
      by nlinarith [(hf01 q.1).1, (hf01 q.1).2, (hg01 q.2).1, (hg01 q.2).2]⟩
    exact (mul_le_mul hfg (abs_sub _ _) (abs_nonneg _) zero_le_one).trans_eq
      (by rw [one_mul, abs_sub_comm (U _ _), abs_sub_comm (W _ _)])
  · congr 1 <;> [rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable
      hUc_m.aestronglyMeasurable]; rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable
      hWc_m.aestronglyMeasurable]] <;> rfl

private lemma testIntegral_indicator_sub_continuous_le (U W : Graphon I (volume : Measure I))
    {ρ : Measure (I × I)} [IsProbabilityMeasure ρ] {S T : Set (I × I)} (hS : MeasurableSet S)
    (hT : MeasurableSet T) {f g : C(I × I, ℝ)} (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hg01 : ∀ y, g y ∈ Icc (0 : ℝ) 1) :
    |(overlayDiff U W ρ).testIntegral ρ (S.indicator 1) (T.indicator 1) -
        (overlayDiff U W ρ).testIntegral ρ f g| ≤
      (∫ x, |f x - S.indicator 1 x| ∂ρ) + (∫ y, |g y - T.indicator 1 y| ∂ρ) := by
  have hfi : Integrable (fun q : (I × I) × (I × I) ↦ |f q.1 - S.indicator 1 q.1|) (ρ.prod ρ) :=
    MeasurePreserving.integrable_comp_of_integrable ⟨measurable_fst, Measure.fst_prod⟩
      (integrable_abs_sub_Icc ρ f.continuous.measurable (measurable_one.indicator hS)
        hf01 (indicator_one_mem_Icc S))
  have hgi : Integrable (fun q : (I × I) × (I × I) ↦ |g q.2 - T.indicator 1 q.2|) (ρ.prod ρ) :=
    MeasurePreserving.integrable_comp_of_integrable ⟨measurable_snd, Measure.snd_prod⟩
      (integrable_abs_sub_Icc ρ g.continuous.measurable (measurable_one.indicator hT)
        hg01 (indicator_one_mem_Icc T))
  rw [SymmKernel.testIntegral_def, SymmKernel.testIntegral_def]
  refine (abs_integral_sub_integral_le (ρ.prod ρ)
    ((overlayDiff U W ρ).integrable_testIntegrand ρ (measurable_one.indicator hS)
      (measurable_one.indicator hT) (fun x ↦ mem_Icc_neg_one_of_Icc01 (indicator_one_mem_Icc S x))
      (fun y ↦ mem_Icc_neg_one_of_Icc01 (indicator_one_mem_Icc T y)))
    ((overlayDiff U W ρ).integrable_testIntegrand ρ f.continuous.measurable
      g.continuous.measurable (fun x ↦ mem_Icc_neg_one_of_Icc01 (hf01 x))
      (fun y ↦ mem_Icc_neg_one_of_Icc01 (hg01 y))) hfi hgi fun q ↦ ?_).trans_eq ?_
  · rw [← sub_mul, abs_mul, show S.indicator 1 q.1 * T.indicator 1 q.2 - f q.1 * g q.2 =
      (S.indicator 1 q.1 - f q.1) * T.indicator 1 q.2 +
        f q.1 * (T.indicator 1 q.2 - g q.2) by ring]
    have hdiff : |(S.indicator 1 q.1 - f q.1) * T.indicator 1 q.2 +
        f q.1 * (T.indicator 1 q.2 - g q.2)| ≤
        |f q.1 - S.indicator 1 q.1| + |g q.2 - T.indicator 1 q.2| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (indicator_one_mem_Icc T q.2).1,
        abs_of_nonneg (hf01 q.1).1, abs_sub_comm (S.indicator 1 q.1),
        abs_sub_comm (T.indicator 1 q.2)]
      nlinarith [abs_nonneg (f q.1 - S.indicator 1 q.1), abs_nonneg (g q.2 - T.indicator 1 q.2),
        (indicator_one_mem_Icc T q.2).2, (hf01 q.1).2]
    exact (mul_le_mul hdiff (abs_overlayDiff_apply_le_one U W ρ q.1 q.2)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  · congr 1
    · conv_rhs => rw [← (Measure.fst_prod (μ := ρ) (ν := ρ))]
      rw [Measure.fst, integral_map measurable_fst.aemeasurable (measurable_abs_sub
        f.continuous.measurable (measurable_one.indicator hS)).aestronglyMeasurable]
    · conv_rhs => rw [← (Measure.snd_prod (μ := ρ) (ν := ρ))]
      rw [Measure.snd, integral_map measurable_snd.aemeasurable (measurable_abs_sub
        g.continuous.measurable (measurable_one.indicator hT)).aestronglyMeasurable]

/-- If two graphons on `[0, 1]` have cut distance zero, then some coupling of Lebesgue measure
with itself attains zero overlaid cut norm. -/
theorem exists_coupling_cutNorm_overlayDiff_eq_zero_of_cutDist_eq_zero
    {U W : Graphon I (volume : Measure I)} (hdist : cutDist U W = 0) :
    ∃ π : Coupling (Measure.toProbabilityMeasure (volume : Measure I))
        (Measure.toProbabilityMeasure (volume : Measure I)),
      cutNorm π.val.toMeasure (overlayDiff U W π.val.toMeasure) = 0 := by
  let μ₀ : ProbabilityMeasure I := Measure.toProbabilityMeasure (volume : Measure I)
  have hμ₀ : (μ₀ : Measure I) = volume := Measure.coe_toProbabilityMeasure _
  have hseq (n : ℕ) : ∃ π : Coupling μ₀ μ₀,
      cutNorm π.val.toMeasure (overlayDiff U W π.val.toMeasure) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨ρ, hρ, hcn⟩ := exists_isCoupling_cutNorm_lt U W (c := 1 / ((n : ℝ) + 1))
      (by rw [hdist]; positivity)
    exact ⟨⟨⟨ρ, hρ.isProbabilityMeasure⟩, by simpa [hμ₀] using hρ⟩, hcn⟩
  choose πs hπs using hseq
  obtain ⟨π₀, hπ₀, φ, hφ, htend⟩ :=
    (TauCeti.isCompact_setOfPred_isCoupling_of_compactSpace μ₀ μ₀).tendsto_subseq
      (x := fun n ↦ (πs n).val) fun n ↦ (πs n).property
  refine ⟨⟨π₀, hπ₀⟩, le_antisymm ?_ (cutNorm_nonneg _ _)⟩
  have hπ₀c : IsCoupling π₀.toMeasure volume volume := by simpa [hμ₀] using hπ₀
  have htest0 (f g : C(I × I, ℝ)) (hf01 : ∀ x, f x ∈ Icc (0 : ℝ) 1)
      (hg01 : ∀ y, g y ∈ Icc (0 : ℝ) 1) :
      (overlayDiff U W π₀.toMeasure).testIntegral π₀.toMeasure f g = 0 := by
    refine abs_eq_zero.1 <| le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    rw [zero_add]
    obtain ⟨Uc, -, hUc⟩ := l1_approx_mem_Icc_of_measurable ((volume : Measure I).prod volume)
      (f := fun p : I × I ↦ U p.1 p.2) U.measurable (fun p ↦ graphon_mem_Icc U p.1 p.2)
      (by positivity : 0 < ε / 8)
    obtain ⟨Wc, -, hWc⟩ := l1_approx_mem_Icc_of_measurable ((volume : Measure I).prod volume)
      (f := fun p : I × I ↦ W p.1 p.2) W.measurable (fun p ↦ graphon_mem_Icc W p.1 p.2)
      (by positivity : 0 < ε / 8)
    let Hb : BoundedContinuousFunction ((I × I) × (I × I)) ℝ :=
      BoundedContinuousFunction.mkOfCompact
        ⟨fun q ↦ (Uc (q.1.1, q.2.1) - Wc (q.1.2, q.2.2)) * (f q.1 * g q.2), by fun_prop⟩
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      ((ProbabilityMeasure.continuous_prod.tendsto (π₀, π₀)).comp
        (htend.prodMk_nhds htend))) Hb
    have hev1 : ∀ᶠ k in atTop, |∫ q, Hb q ∂(π₀.prod π₀ : Measure _) -
        ∫ q, Hb q ∂((πs (φ k)).val.prod (πs (φ k)).val : Measure _)| < ε / 4 := by
      filter_upwards [Metric.tendsto_nhds.1 ht (ε / 4) (by positivity)] with k hk
      rwa [Real.dist_eq, abs_sub_comm] at hk
    have hev2 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < ε / 4 :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1))
        atTop (𝓝 0)).comp hφ.tendsto_atTop).eventually (gt_mem_nhds (by positivity))
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists; let ρk := (πs (φ k)).val
    have hH_eq (ρ : ProbabilityMeasure (I × I)) :
        ∫ q : (I × I) × (I × I), (Uc (q.1.1, q.2.1) - Wc (q.1.2, q.2.2)) * (f q.1 * g q.2)
          ∂(ρ.toMeasure.prod ρ.toMeasure) = ∫ q, Hb q ∂(ρ.prod ρ : Measure _) := by
      rw [ProbabilityMeasure.toMeasure_prod]; rfl
    have hbound_pi := overlayDiff_testIntegral_approx U W Uc Wc f g hf01 hg01 hπ₀c
    have hbound_k := overlayDiff_testIntegral_approx U W Uc Wc f g hf01 hg01
      (by simpa [hμ₀] using (πs (φ k)).property)
    rw [hH_eq π₀] at hbound_pi; rw [hH_eq ρk, abs_sub_comm] at hbound_k
    let t0 := (overlayDiff U W π₀.toMeasure).testIntegral π₀.toMeasure f g
    let tk := (overlayDiff U W ρk.toMeasure).testIntegral ρk.toMeasure f g
    have hcn_k : |tk| < ε / 4 := (abs_testIntegral_le_cutNorm _ _
      f.continuous.measurable g.continuous.measurable hf01 hg01).trans_lt ((hπs (φ k)).trans hk2)
    linarith [abs_sub_le t0 (∫ q, Hb q ∂(π₀.prod π₀ : Measure _)) tk,
      abs_sub_le (∫ q, Hb q ∂(π₀.prod π₀ : Measure _)) (∫ q, Hb q ∂(ρk.prod ρk : Measure _)) tk,
      show |t0| ≤ |t0 - tk| + |tk| from by simpa using abs_sub_le t0 tk 0]
  refine cutNorm_le _ fun S hS T hT ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  obtain ⟨f, hf01, hf⟩ := l1_approx_mem_Icc_of_measurable π₀.toMeasure
    (measurable_one.indicator hS) (indicator_one_mem_Icc S) (half_pos hε)
  obtain ⟨g, hg01, hg⟩ := l1_approx_mem_Icc_of_measurable π₀.toMeasure
    (measurable_one.indicator hT) (indicator_one_mem_Icc T) (half_pos hε)
  rw [← (overlayDiff U W π₀.toMeasure).testIntegral_indicator_one π₀.toMeasure hS hT,
    ← sub_zero ((overlayDiff U W π₀.toMeasure).testIntegral π₀.toMeasure _ _),
    ← htest0 f g hf01 hg01]
  exact (testIntegral_indicator_sub_continuous_le U W hS hT hf01 hg01).trans (by linarith)

end CouplingAttainment

/-! ### 3. Isomorphism rigidity of pure graphons -/

section PureIso

private lemma ae_snd_eq_of_map_graph {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {μ : Measure α} {π : Measure (α × α)} {T : α → α} (hT : Measurable T)
    (hπ : π = μ.map fun x ↦ (x, T x)) : ∀ᵐ p ∂π, p.2 = T p.1 := by
  rw [hπ]; exact (ae_map_iff (f := fun x ↦ (x, T x)) (measurable_id.prodMk hT).aemeasurable
    (measurableSet_eq_fun measurable_snd (hT.comp measurable_fst))).2 (ae_of_all _ fun _ ↦ rfl)

private lemma exists_map_eq_of_coupling_ae {U W : Graphon I (volume : Measure I)}
    (hW : W.IsPure) {π : Measure (I × I)} (hπ : IsCoupling π volume volume)
    (hae : ∀ᵐ q ∂(π.prod π), U q.1.1 q.2.1 = W q.1.2 q.2.2) :
    ∃ T : I → I, Measurable T ∧ π = (volume : Measure I).map (fun x₁ ↦ (x₁, T x₁)) := by
  let _ := hπ.isProbabilityMeasure; obtain ⟨NW, -, hNW0, hpureW⟩ := hW
  let s : Set (I × I) := {p : I × I | p.2 ∉ NW ∧ ∀ᵐ q ∂π, U p.1 q.1 = W p.2 q.2}
  have hs : ∀ᵐ p ∂π, p ∈ s := by
    filter_upwards [hπ.measurePreserving_snd.quasiMeasurePreserving.ae
      (ae_iff.2 (by simpa using hNW0) : ∀ᵐ y ∂(volume : Measure I), y ∉ NW),
      Measure.ae_ae_of_ae_prod hae] with p hp1 hp2 using ⟨hp1, hp2⟩
  have hsub : ∀ᵐ x₁ ∂(volume : Measure I), {x₂ : I | (x₁, x₂) ∈ s}.Subsingleton := by
    refine ae_of_all _ fun x₁ x₂ hx₂ x₂' hx₂' ↦ hpureW x₂ hx₂.1 x₂' hx₂'.1 ?_
    have hmap := ae_map_iff (μ := π) measurable_snd.aemeasurable
      (measurableSet_eq_fun (measurable_graphon_left W x₂) (measurable_graphon_left W x₂'))
    rw [← Measure.snd, hπ.snd_eq] at hmap
    exact hmap.2 (by filter_upwards [hx₂.2, hx₂'.2] with q h1 h2 using h1.symm.trans h2)
  let T : I → I := fun x₁ ↦ ⟨max (0 : ℝ) (min 1 (∫ x₂, (x₂ : ℝ) ∂(π.condKernel x₁))),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hTmeas : Measurable T := Measurable.subtype_mk
    (measurable_const.max (measurable_const.min (StronglyMeasurable.integral_kernel
      (κ := π.condKernel) continuous_subtypeVal.stronglyMeasurable).measurable))
  have hker : π.condKernel =ᵐ[(volume : Measure I)] Kernel.deterministic T hTmeas := by
    filter_upwards [hπ.ae_exists_condKernel_eq_dirac hs hsub] with x₁ hx₁
    obtain ⟨x₂, -, hκ⟩ := hx₁
    rw [hκ, Kernel.deterministic_apply]; congr 1; apply Subtype.ext
    have hx₂0 : (0 : ℝ) ≤ x₂ := x₂.property.1; have hx₂1 : (x₂ : ℝ) ≤ 1 := x₂.property.2
    simp only [T, hκ, integral_dirac]; grind
  exact ⟨T, hTmeas, by rw [← hπ.compProd_condKernel, Measure.compProd_congr hker,
    Measure.compProd_deterministic]⟩

private lemma exists_mod0MeasureIso_unitInterval_of_cutDist_eq_zero
    {U W : Graphon I (volume : Measure I)} (hU : U.IsPure) (hW : W.IsPure)
    (hdist : cutDist U W = 0) :
    ∃ T : TauCeti.Mod0MeasureIso I I volume volume,
      ∀ᵐ p ∂((volume : Measure I).prod volume), U p.1 p.2 = W (T.toFun p.1) (T.toFun p.2) := by
  obtain ⟨π, hcn⟩ := exists_coupling_cutNorm_overlayDiff_eq_zero_of_cutDist_eq_zero hdist
  have hπ : IsCoupling π.val.toMeasure volume volume := by
    simpa [Measure.coe_toProbabilityMeasure] using π.property
  have hae : ∀ᵐ q ∂(π.val.toMeasure.prod π.val.toMeasure), U q.1.1 q.2.1 = W q.1.2 q.2.2 :=
    ((cutNorm_eq_zero_iff (μ := π.val.toMeasure) (overlayDiff U W π.val.toMeasure)).1 hcn).mono
      fun q hq ↦ by rwa [overlayDiff_apply, sub_eq_zero] at hq
  obtain ⟨T, hTmeas, hπT⟩ := exists_map_eq_of_coupling_ae hW hπ hae
  have hs1 :
      MeasurePreserving (Prod.swap : I × I → I × I) π.val.toMeasure π.swap.val.toMeasure :=
    ⟨measurable_swap, by rw [← ProbabilityMeasure.toMeasure_map, ← Coupling.coe_swap]⟩
  have hs2 :
      MeasurePreserving (Prod.swap : I × I → I × I) π.swap.val.toMeasure π.val.toMeasure :=
    ⟨measurable_swap, by rw [Coupling.coe_swap, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_swap measurable_swap,
      show (Prod.swap ∘ Prod.swap : I × I → I × I) = id from funext fun _ ↦ rfl, Measure.map_id]⟩
  have hπs : IsCoupling π.swap.val.toMeasure volume volume := by
    simpa [Measure.coe_toProbabilityMeasure] using π.swap.property
  obtain ⟨S, hSmeas, hπS⟩ := exists_map_eq_of_coupling_ae hU hπs
    (((hs2.prod hs2).quasiMeasurePreserving.ae hae).mono fun _ h ↦ h.symm)
  have hmemT := ae_snd_eq_of_map_graph hTmeas hπT
  have hmemS : ∀ᵐ p ∂π.val.toMeasure, p.1 = S p.2 :=
    (hs1.quasiMeasurePreserving.ae (ae_snd_eq_of_map_graph hSmeas hπS)).mono fun p hp ↦ by
      simpa only [Prod.snd_swap, Prod.fst_swap] using hp
  have hST : (fun x₁ ↦ S (T x₁)) =ᵐ[(volume : Measure I)] id := by
    change ∀ᵐ x₁ ∂(volume : Measure I), S (T x₁) = x₁; rw [← hπ.measurePreserving_fst.map_eq]
    exact (ae_map_iff (f := Prod.fst) measurable_fst.aemeasurable
      (measurableSet_eq_fun (hSmeas.comp hTmeas) measurable_id)).2 <| by
        filter_upwards [hmemT, hmemS] with p hT' hS'; change S (T p.1) = p.1; rw [← hT', ← hS']
  have hTS : (fun x₂ ↦ T (S x₂)) =ᵐ[(volume : Measure I)] id := by
    change ∀ᵐ x₂ ∂(volume : Measure I), T (S x₂) = x₂; rw [← hπ.measurePreserving_snd.map_eq]
    exact (ae_map_iff (f := Prod.snd) measurable_snd.aemeasurable
      (measurableSet_eq_fun (hTmeas.comp hSmeas) measurable_id)).2 <| by
        filter_upwards [hmemT, hmemS] with p hT' hS'; change T (S p.2) = p.2; rw [← hS', ← hT']
  exact ⟨⟨T, S, hTmeas, hSmeas,
    by have h := hπ.snd_eq; rwa [hπT, Measure.snd_map_prodMk (X := fun x₁ : I ↦ x₁)
      measurable_id hTmeas] at h,
    by have h := hπs.snd_eq; rwa [hπS, Measure.snd_map_prodMk (X := fun x₁ : I ↦ x₁)
      measurable_id hSmeas] at h, hST, hTS⟩,
    ((⟨measurable_id.prodMk hTmeas, hπT.symm⟩ :
      MeasurePreserving (fun x₁ : I ↦ (x₁, T x₁)) volume π.val.toMeasure).prod
      ⟨measurable_id.prodMk hTmeas, hπT.symm⟩).quasiMeasurePreserving.ae hae⟩

/-- **Rigidity of pure graphons under vanishing cut distance.** Two pure graphons on atomless
standard Borel probability spaces have cut distance zero iff—and in particular whenever—they are
intertwined almost everywhere by a modulo-null measure-preserving isomorphism. -/
theorem Graphon.IsPure.exists_mod0MeasureIso_of_cutDist_eq_zero
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
    [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] [NullSingletonClass μ₁]
    {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂] [NullSingletonClass μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (hU : U.IsPure) (hW : W.IsPure) (hdist : cutDist U W = 0) :
    ∃ T : TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂,
      ∀ᵐ p ∂(μ₁.prod μ₁), U p.1 p.2 = W (T.toFun p.1) (T.toFun p.2) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := Measure.exists_mpModNull_equiv_unitInterval μ₁
  obtain ⟨f₂, g₂, hf₂, hg₂, hgf₂, hfg₂⟩ := Measure.exists_mpModNull_equiv_unitInterval μ₂
  let e₁ : TauCeti.Mod0MeasureIso Ω₁ I μ₁ volume :=
    ⟨f₁, g₁, hf₁.measurable, hg₁.measurable, hf₁.map_eq, hg₁.map_eq, hgf₁, hfg₁⟩
  let e₂ : TauCeti.Mod0MeasureIso I Ω₂ volume μ₂ :=
    ⟨g₂, f₂, hg₂.measurable, hf₂.measurable, hg₂.map_eq, hf₂.map_eq, hfg₂, hgf₂⟩
  obtain ⟨e, he⟩ := exists_mod0MeasureIso_unitInterval_of_cutDist_eq_zero
    ((Graphon.IsPure.comap_of_mod0MeasureIso U e₁.symm).2 hU)
    ((Graphon.IsPure.comap_of_mod0MeasureIso W e₂).2 hW) (by
      rw [cutDist_comap_right _ W e₂.measurePreserving, cutDist_comm,
        cutDist_comap_right W U e₁.symm.measurePreserving, cutDist_comm, hdist])
  refine ⟨(e₁.trans e).trans e₂, ?_⟩
  filter_upwards [(hf₁.prod hf₁).quasiMeasurePreserving.ae he,
    ae_prod_fst hgf₁, ae_prod_snd hgf₁] with p hp hp1 hp2
  simpa only [Graphon.comap_apply, e₁.symm_toFun, Mod0MeasureIso.trans_toFun,
    Function.comp_apply, e₁, e₂, Prod.map_fst, Prod.map_snd, hp1, hp2] using hp

end PureIso

/-! ### 4. Rigidity from equal infinite sampling laws -/

section SampleLawIso

/-- Two graphons with equal infinite sampling laws have cut distance zero. -/
theorem cutDist_eq_zero_of_infiniteSampleLaw_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (h : infiniteSampleLaw U = infiniteSampleLaw W) : cutDist U W = 0 := by
  refine cutDist_eq_zero_of_forall_homDensity_eq_cross U W fun n F _ ↦ ?_
  have hs : ENNReal.ofReal (homDensity F U) = ENNReal.ofReal (homDensity F W) := by
    rw [← sampleGraph_Ici U F, ← sampleGraph_Ici W F,
      ← infiniteSampleLaw_map_restrictFin U n, ← infiniteSampleLaw_map_restrictFin W n, h]
  rwa [ENNReal.ofReal_eq_ofReal_iff (homDensity_nonneg F U) (homDensity_nonneg F W)] at hs

/-- **Rigidity of pure graphons under equal sampling laws.** Two pure graphons on atomless
standard Borel probability spaces with equal infinite sampling laws are intertwined almost
everywhere by a modulo-null measure-preserving isomorphism. -/
theorem Graphon.IsPure.exists_mod0MeasureIso_of_infiniteSampleLaw_eq
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁]
    [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] [NullSingletonClass μ₁]
    {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂] [NullSingletonClass μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (hU : U.IsPure) (hW : W.IsPure) (h : infiniteSampleLaw U = infiniteSampleLaw W) :
    ∃ T : TauCeti.Mod0MeasureIso Ω₁ Ω₂ μ₁ μ₂,
      ∀ᵐ p ∂(μ₁.prod μ₁), U p.1 p.2 = W (T.toFun p.1) (T.toFun p.2) :=
  hU.exists_mod0MeasureIso_of_cutDist_eq_zero hW (cutDist_eq_zero_of_infiniteSampleLaw_eq h)

end SampleLawIso

/-! ### 5. Pure unit-interval quotients -/

section PureQuotient

private lemma ae_prod_eq_of_ae_integral_abs_sub_eq_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f g : α × β → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ p, f p ∈ Icc (0 : ℝ) 1) (hg01 : ∀ p, g p ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ᵐ x ∂μ, ∫ y, |f (x, y) - g (x, y)| ∂ν = 0) : f =ᵐ[μ.prod ν] g :=
  ae_eq_of_integral_abs_sub_eq_zero _ hf hg hf01 hg01 <| by
    rw [integral_prod _ (integrable_abs_sub_Icc (μ.prod ν) hf hg hf01 hg01)]
    exact integral_eq_zero_of_ae h0

private lemma integral_abs_sub_integral_kernel_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f m : β → ℝ} {h : α → β → ℝ} (hf : Measurable f)
    (hm : Measurable m) (hh : Measurable (Function.uncurry h)) (hf01 : ∀ y, f y ∈ Icc (0 : ℝ) 1)
    (hh01 : ∀ x y, h x y ∈ Icc (0 : ℝ) 1) (heq : ∀ y, m y = ∫ x, h x y ∂μ) :
    ∫ y, |f y - m y| ∂ν ≤ ∫ x, (∫ y, |f y - h x y| ∂ν) ∂μ := by
  have hFi := integrable_abs_sub_Icc (μ.prod ν) (hf.comp measurable_snd) hh
    (fun p ↦ hf01 p.2) (fun p ↦ hh01 p.1 p.2)
  have hhl (y : β) : Measurable fun x ↦ h x y := hh.comp (measurable_id.prodMk measurable_const)
  calc ∫ y, |f y - m y| ∂ν
      ≤ ∫ y, (∫ x, |f y - h x y| ∂μ) ∂ν := integral_mono (integrable_abs_sub_Icc ν hf hm hf01
        fun y ↦ (heq y).symm ▸ integral_mem_Icc μ (hhl y) fun x ↦ hh01 x y)
        hFi.integral_prod_right fun y ↦ (heq y).symm ▸ integral_abs_sub_integral_le μ (f y)
          (integrable_of_mem_Icc μ (hhl y) fun x ↦ hh01 x y)
    _ = ∫ x, (∫ y, |f y - h x y| ∂ν) ∂μ := (integral_integral_swap hFi).symm

private lemma ae_slice_eq_of_forall_setIntegral_Iic_rat_eq
    (W : Graphon I (volume : Measure I)) {x₁ x₂ : I}
    (h : ∀ q : ℚ, ∫ z in {z : I | (z : ℝ) ≤ (q : ℝ)}, W x₁ z ∂volume =
      ∫ z in {z : I | (z : ℝ) ≤ (q : ℝ)}, W x₂ z ∂volume) :
    ∀ᵐ z ∂(volume : Measure I), W x₁ z = W x₂ z := by
  let S : ℚ → Set I := fun q ↦ {z : I | (z : ℝ) ≤ (q : ℝ)}; let C : Set (Set I) := range S
  have hpi : IsPiSystem C := fun _ ⟨q₁, h1⟩ _ ⟨q₂, h2⟩ _ ↦
    ⟨min q₁ q₂, by subst h1 h2; ext z; simp [S, le_min_iff]⟩
  have hgen : (inferInstance : MeasurableSpace I) = MeasurableSpace.generateFrom C := by
    rw [show (inferInstance : MeasurableSpace I) = MeasurableSpace.comap (Subtype.val : I → ℝ)
        (borel ℝ) from by rw [← BorelSpace.measurable_eq]; rfl,
      Real.borel_eq_generateFrom_Iic_rat, MeasurableSpace.comap_generateFrom]
    congr 1; ext s; simp only [C, S, mem_image, mem_iUnion, mem_singleton_iff, mem_range]
    exact ⟨fun ⟨_, ⟨q, hq⟩, hs⟩ ↦ ⟨q, by subst hq hs; rfl⟩,
      fun ⟨q, hq⟩ ↦ ⟨_, ⟨q, rfl⟩, by subst hq; rfl⟩⟩
  have hfi (x : I) : Integrable (W x) volume :=
    integrable_of_mem_Icc volume (measurable_graphon_left W x) (graphon_mem_Icc W x)
  have hof (x : I) (s : Set I) (hs : MeasurableSet s) :
      ENNReal.ofReal (∫ z in s, W x z ∂volume) =
        ((volume : Measure I).withDensity fun z ↦ ENNReal.ofReal (W x z)) s := by
    rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal (hfi x).integrableOn
      (ae_of_all _ fun z ↦ W.nonneg x z)]
  have hm : ∀ s ∈ C, ((volume : Measure I).withDensity fun z ↦ ENNReal.ofReal (W x₁ z)) s =
      ((volume : Measure I).withDensity fun z ↦ ENNReal.ofReal (W x₂ z)) s := by
    rintro _ ⟨q, rfl⟩
    rw [← hof x₁ (S q) (continuous_subtypeVal.measurable measurableSet_Iic),
      ← hof x₂ (S q) (continuous_subtypeVal.measurable measurableSet_Iic), h q]
  have hm_fin : IsFiniteMeasure ((volume : Measure I).withDensity fun z ↦
      ENNReal.ofReal (W x₁ z)) := isFiniteMeasure_withDensity_ofReal (hfi x₁).hasFiniteIntegral
  have hm_eq := ext_of_generate_finite C hgen hpi hm
    (by
      rw [← show S (1 : ℚ) = univ by ext z; simpa [S] using z.property.2]
      exact hm (S 1) ⟨1, rfl⟩)
  refine (((hfi x₁).sub (hfi x₂)).ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_).mono
    fun _ hz ↦ sub_eq_zero.1 hz
  have h1 : ENNReal.ofReal (∫ z in s, W x₁ z ∂volume) =
      ENNReal.ofReal (∫ z in s, W x₂ z ∂volume) := by
    rw [hof x₁ s hs, hof x₂ s hs]; exact congrFun (congrArg DFunLike.coe hm_eq) s
  rw [ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg hs fun z _ ↦ W.nonneg x₁ z)
    (setIntegral_nonneg hs fun z _ ↦ W.nonneg x₂ z)] at h1
  change ∫ z in s, (W x₁ z - W x₂ z) ∂volume = 0
  rw [integral_sub (hfi x₁).integrableOn (hfi x₂).integrableOn, h1, sub_self]

private lemma measurableSet_twinSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    MeasurableSet {q : Ω × Ω | ∀ᵐ w ∂μ, W q.1 w = W q.2 w} := by
  let D : (Ω × Ω) × Ω → ℝ := fun p ↦ |W p.1.1 p.2 - W p.1.2 p.2|
  rw [show {q : Ω × Ω | ∀ᵐ w ∂μ, W q.1 w = W q.2 w} = {q : Ω × Ω | ∫ w, D (q, w) ∂μ = 0} by
    ext q; rw [mem_ofPred_eq, mem_ofPred_eq, integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (integrable_abs_sub_Icc μ (measurable_graphon_left W q.1) (measurable_graphon_left W q.2)
        (graphon_mem_Icc W q.1) (graphon_mem_Icc W q.2))]
    exact ⟨fun h ↦ h.mono fun _ hw ↦ by simp [hw],
      fun h ↦ h.mono fun _ hw ↦ by simpa [sub_eq_zero] using hw⟩]
  exact (StronglyMeasurable.integral_prod_right (ν := μ) (f := fun q w ↦ D (q, w))
    (measurable_abs_sub (W.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)) (W.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd))).stronglyMeasurable).measurable (measurableSet_singleton 0)

private lemma exists_pure_quotient_seq (W' : Graphon I (volume : Measure I))
    (htwin' : ((volume : Measure I).prod volume)
      {p : I × I | ∀ᵐ z ∂volume, W' p.1 z = W' p.2 z} = 0) :
    ∃ (ν : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure ν) (_ : NullSingletonClass ν)
      (V₀ : Graphon (ℕ → ℝ) ν) (Φ : I → (ℕ → ℝ)),
      Measurable Φ ∧ (volume : Measure I).map Φ = ν ∧ V₀.IsPure ∧
        ∀ᵐ p ∂((volume : Measure I).prod volume), W' p.1 p.2 = V₀ (Φ p.1) (Φ p.2) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let S : ℕ → Set I := fun k ↦ {z : I | (z : ℝ) ≤ (e k : ℝ)}
  have hSm (k : ℕ) : MeasurableSet (S k) := continuous_subtypeVal.measurable measurableSet_Iic
  let Φ : I → (ℕ → ℝ) := fun x k ↦ ∫ z in S k, W' x z ∂volume
  have hΦ_meas : Measurable Φ := measurable_pi_iff.2 fun k ↦ by
    rw [show (fun x ↦ Φ x k) = fun x ↦ ∫ z, (S k).indicator (W' x) z ∂volume from
      funext fun x ↦ (integral_indicator (hSm k)).symm]
    exact (StronglyMeasurable.integral_prod_right (f := fun x z ↦ (S k).indicator (W' x) z)
      (Measurable.indicator W'.measurable (measurable_snd (hSm k))).stronglyMeasurable).measurable
  have hΦ_eq (x₁ x₂ : I) (h12 : Φ x₁ = Φ x₂) : ∀ᵐ z ∂volume, W' x₁ z = W' x₂ z :=
    ae_slice_eq_of_forall_setIntegral_Iic_rat_eq W' fun q ↦
      let ⟨k, hk⟩ := he q; hk ▸ congrFun h12 k
  let ν : Measure (ℕ → ℝ) := (volume : Measure I).map Φ
  have hνprob : IsProbabilityMeasure ν := ⟨by simp⟩
  have hνnull : NullSingletonClass ν := ⟨fun u ↦ by
    have hsub : (Φ ⁻¹' {u}) ×ˢ (Φ ⁻¹' {u}) ⊆
        {p : I × I | ∀ᵐ z ∂volume, W' p.1 z = W' p.2 z} := fun ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ↦
      hΦ_eq x₁ x₂ ((mem_singleton_iff.1 hx₁).trans (mem_singleton_iff.1 hx₂).symm)
    have hle := (measure_mono hsub).trans htwin'.le
    rw [Measure.prod_prod, nonpos_iff_eq_zero,
      ← Measure.map_apply hΦ_meas (measurableSet_singleton u)] at hle
    exact (mul_eq_zero.1 hle).elim id id⟩
  have hΦid : Measurable (fun x : I ↦ (Φ x, x)) := hΦ_meas.prodMk measurable_id
  let πΦ : Measure ((ℕ → ℝ) × I) := (volume : Measure I).map (fun x ↦ (Φ x, x))
  have hπΦ_prob : IsProbabilityMeasure πΦ := ⟨by simp⟩
  let κ : Kernel (ℕ → ℝ) I := πΦ.condKernel
  have hdisint : ν ⊗ₘ κ = πΦ := by
    rw [show ν = πΦ.fst by rw [Measure.fst, Measure.map_map measurable_fst hΦid]; rfl]
    exact Measure.IsCondKernel.disintegrate
  have hm_fib : MeasurableSet {p : (ℕ → ℝ) × I | Φ p.2 = p.1} :=
    measurableSet_eq_fun (hΦ_meas.comp measurable_snd) measurable_fst
  have hae_fib : ∀ᵐ u ∂ν, ∀ᵐ x ∂(κ u), Φ x = u := by
    rw [← Measure.ae_compProd_iff hm_fib, hdisint]
    exact (ae_map_iff (f := fun x ↦ (Φ x, x)) hΦid.aemeasurable hm_fib).2
      (ae_of_all _ fun _ ↦ rfl)
  let g : (ℕ → ℝ) → I → ℝ := fun u y ↦ ∫ x, W' x y ∂(κ u)
  have hg_meas : Measurable (Function.uncurry g) := by
    have hm := (StronglyMeasurable.integral_kernel_prod_right
      (κ := κ.comap Prod.fst measurable_fst) (f := fun (q : (ℕ → ℝ) × I) x ↦ W' x q.2)
      (W'.measurable.comp (measurable_snd.prodMk
        (measurable_snd.comp measurable_fst))).stronglyMeasurable).measurable
    simp_rw [Kernel.comap_apply] at hm; exact hm
  have hg_l (u : ℕ → ℝ) : Measurable (g u) := hg_meas.comp (measurable_const.prodMk measurable_id)
  have hg_bdd (u : ℕ → ℝ) (y : I) : g u y ∈ Icc (0 : ℝ) 1 :=
    integral_mem_Icc (κ u) (measurable_graphon_right W' y) fun x ↦ graphon_mem_Icc W' x y
  have hW'_eq_g : ∀ᵐ p ∂((volume : Measure I).prod volume), W' p.1 p.2 = g (Φ p.1) p.2 := by
    refine ae_prod_eq_of_ae_integral_abs_sub_eq_zero (f := fun p : I × I ↦ W' p.1 p.2)
      (g := fun p : I × I ↦ g (Φ p.1) p.2) W'.measurable
      (hg_meas.comp ((hΦ_meas.comp measurable_fst).prodMk measurable_snd))
      (fun p ↦ graphon_mem_Icc W' p.1 p.2) (fun p ↦ hg_bdd (Φ p.1) p.2) ?_
    filter_upwards [(⟨hΦ_meas, rfl⟩ : MeasurePreserving Φ volume ν).quasiMeasurePreserving.ae
      hae_fib] with x hx
    exact le_antisymm ((integral_abs_sub_integral_kernel_le (κ (Φ x)) volume
      (measurable_graphon_left W' x) (hg_l (Φ x)) W'.measurable (graphon_mem_Icc W' x)
      (fun a b ↦ graphon_mem_Icc W' a b) (fun _ ↦ rfl)).trans_eq (integral_eq_zero_of_ae
      (hx.mono fun x' hx' ↦ integral_eq_zero_of_ae ((hΦ_eq x' x hx').mono fun y hy ↦ by
        simp [hy])))) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hV₀_mem01 (u v : ℕ → ℝ) :
      (∫ p : I × I, W' p.1 p.2 ∂((κ u).prod (κ v))) ∈ Icc (0 : ℝ) 1 :=
    integral_mem_Icc ((κ u).prod (κ v)) W'.measurable fun p ↦ graphon_mem_Icc W' p.1 p.2
  let V₀ : Graphon (ℕ → ℝ) ν :=
    { toFun := fun u v ↦ ∫ p : I × I, W' p.1 p.2 ∂((κ u).prod (κ v))
      symm' := fun u v ↦ by
        rw [← Measure.prod_swap, show (∫ p : I × I, W' p.1 p.2 ∂Measure.map Prod.swap
            ((κ v).prod (κ u))) = ∫ p, Function.uncurry W' p ∂Measure.map Prod.swap
            ((κ v).prod (κ u)) from rfl, integral_map measurable_swap.aemeasurable
            W'.measurable.aestronglyMeasurable]
        exact integral_congr_ae (ae_of_all _ fun p ↦ W'.symm p.2 p.1)
      meas' := by
        let κ₂ : Kernel ((ℕ → ℝ) × (ℕ → ℝ)) (I × I) :=
          (κ.comap Prod.fst measurable_fst).prod (κ.comap Prod.snd measurable_snd)
        rw [show (Function.uncurry fun u v ↦ ∫ p : I × I, W' p.1 p.2 ∂((κ u).prod (κ v))) =
            fun q ↦ ∫ p : I × I, W' p.1 p.2 ∂(κ₂ q) by
          ext ⟨u, v⟩; simp [κ₂, Kernel.prod_apply, Kernel.comap_apply]]
        exact (StronglyMeasurable.integral_kernel
          (κ := κ₂) W'.measurable.stronglyMeasurable).measurable
      bdd' := ⟨1, fun u v ↦ abs_le.2 ⟨by linarith [(hV₀_mem01 u v).1], (hV₀_mem01 u v).2⟩⟩
      mem01' := hV₀_mem01 }
  have hV₀_eq_g (u v : ℕ → ℝ) : V₀ u v = ∫ x', g v x' ∂(κ u) := by
    change (∫ p : I × I, Function.uncurry W' p ∂((κ u).prod (κ v))) = _
    rw [integral_prod _ (integrable_of_mem_Icc _ W'.measurable
      fun p ↦ graphon_mem_Icc W' p.1 p.2)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ integral_congr_ae (ae_of_all _ fun _ ↦
      W'.symm _ _))
  have hg_eq_V₀ : ∀ᵐ p ∂((volume : Measure I).prod volume),
      g (Φ p.1) p.2 = V₀ (Φ p.1) (Φ p.2) := by
    have hg_r : Measurable (Function.uncurry fun x' y ↦ g (Φ y) x') :=
      hg_meas.comp ((hΦ_meas.comp measurable_snd).prodMk measurable_fst)
    let F : (ℕ → ℝ) × I → ℝ := fun q ↦ ∫ y, |g q.1 y - g (Φ y) q.2| ∂volume
    have hFm : Measurable F := (StronglyMeasurable.integral_prod_right
      (f := fun (q : (ℕ → ℝ) × I) y ↦ |g q.1 y - g (Φ y) q.2|) (measurable_abs_sub
        (hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (hg_meas.comp ((hΦ_meas.comp measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)))).stronglyMeasurable).measurable
    have hF_mem (q : (ℕ → ℝ) × I) : F q ∈ Icc (0 : ℝ) 1 := integral_mem_Icc volume
      (measurable_abs_sub (hg_l q.1) (hg_meas.comp (hΦ_meas.prodMk measurable_const)))
      fun y ↦ ⟨abs_nonneg _, abs_sub_le_one_of_mem_Icc (hg_bdd q.1 y) (hg_bdd (Φ y) q.2)⟩
    have hint_trip : ∫ u, (∫ x', F (u, x') ∂(κ u)) ∂ν = 0 := by
      rw [← Measure.integral_compProd (integrable_of_mem_Icc (ν ⊗ₘ κ) hFm hF_mem), hdisint]
      dsimp only [πΦ]; rw [integral_map hΦid.aemeasurable hFm.aestronglyMeasurable]
      have hW'_symm : ∀ᵐ p ∂((volume : Measure I).prod volume), W' p.1 p.2 = g (Φ p.2) p.1 :=
        ((⟨measurable_swap, Measure.prod_swap⟩ :
          MeasurePreserving (Prod.swap : I × I → I × I) _ _).quasiMeasurePreserving.ae
            hW'_eq_g).mono fun p hp ↦ (W'.symm p.1 p.2).trans hp
      rw [show (∫ x, F (Φ x, x) ∂volume) =
          ∫ p : I × I, |g (Φ p.1) p.2 - g (Φ p.2) p.1| ∂((volume : Measure I).prod volume) from
        (integral_prod _ (integrable_abs_sub_Icc ((volume : Measure I).prod volume)
          (hg_meas.comp ((hΦ_meas.comp measurable_fst).prodMk measurable_snd))
          (hg_meas.comp ((hΦ_meas.comp measurable_snd).prodMk measurable_fst))
          (fun p ↦ hg_bdd (Φ p.1) p.2) (fun p ↦ hg_bdd (Φ p.2) p.1))).symm]
      exact integral_eq_zero_of_ae <| by
        filter_upwards [hW'_eq_g, hW'_symm] with p hp1 hp2
        simp only [Pi.zero_apply, ← hp1, ← hp2, sub_self, abs_zero]
    have hV₀_i := integrable_abs_sub_Icc (ν.prod volume) hg_meas
      (V₀.measurable.comp (measurable_fst.prodMk (hΦ_meas.comp measurable_snd)))
      (fun p ↦ hg_bdd p.1 p.2) (fun p ↦ graphon_mem_Icc V₀ p.1 (Φ p.2))
    have hzero_nu : ∀ᵐ u ∂ν, ∫ y, |g u y - V₀ u (Φ y)| ∂volume = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
        hV₀_i.integral_prod_left).1 <| le_antisymm (le_trans (integral_mono
          hV₀_i.integral_prod_left (integrable_of_mem_Icc ν
            (StronglyMeasurable.integral_kernel_prod_right (κ := κ)
              (f := fun u x' ↦ F (u, x')) hFm.stronglyMeasurable).measurable fun u ↦
            integral_mem_Icc (κ u) (hFm.comp (measurable_const.prodMk measurable_id))
              fun x' ↦ hF_mem (u, x')) fun u ↦
          integral_abs_sub_integral_kernel_le (κ u) volume (h := fun x' y ↦ g (Φ y) x')
            (hg_l u) (V₀.measurable.comp (measurable_const.prodMk hΦ_meas)) hg_r
            (hg_bdd u) (fun x' y ↦ hg_bdd (Φ y) x') fun y ↦ hV₀_eq_g u (Φ y)) hint_trip.le)
        (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    exact ae_prod_eq_of_ae_integral_abs_sub_eq_zero (f := fun p : I × I ↦ g (Φ p.1) p.2)
      (g := fun p : I × I ↦ V₀ (Φ p.1) (Φ p.2))
      (hg_meas.comp ((hΦ_meas.comp measurable_fst).prodMk measurable_snd))
      (V₀.measurable.comp ((hΦ_meas.comp measurable_fst).prodMk (hΦ_meas.comp measurable_snd)))
      (fun p ↦ hg_bdd (Φ p.1) p.2) (fun p ↦ graphon_mem_Icc V₀ (Φ p.1) (Φ p.2))
      ((⟨hΦ_meas, rfl⟩ : MeasurePreserving Φ volume ν).quasiMeasurePreserving.ae hzero_nu)
  have hW'_eq_V₀ : ∀ᵐ p ∂((volume : Measure I).prod volume), W' p.1 p.2 = V₀ (Φ p.1) (Φ p.2) :=
    hW'_eq_g.mp (hg_eq_V₀.mono fun _ h2 h1 ↦ h1.trans h2)
  have hV₀_pure : V₀.IsPure := by
    let G : (ℕ → ℝ) × I → ℝ := fun q ↦ ∫ y, |W' q.2 y - V₀ q.1 (Φ y)| ∂volume
    have hGm : Measurable G := (StronglyMeasurable.integral_prod_right
      (f := fun (q : (ℕ → ℝ) × I) y ↦ |W' q.2 y - V₀ q.1 (Φ y)|) (measurable_abs_sub
        (W'.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        (V₀.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
          (hΦ_meas.comp measurable_snd)))).stronglyMeasurable).measurable
    let B : Set ((ℕ → ℝ) × I) := {q | Φ q.2 = q.1 ∧ G q = 0}
    have hBm : MeasurableSet B := hm_fib.inter (hGm (measurableSet_singleton 0))
    have haeB : ∀ᵐ u ∂ν, ∀ᵐ x ∂(κ u), (u, x) ∈ B := by
      refine (Measure.ae_compProd_iff hBm).1 ?_; rw [hdisint, ae_map_iff hΦid.aemeasurable hBm]
      filter_upwards [Measure.ae_ae_of_ae_prod hW'_eq_V₀] with x hx
      exact ⟨rfl, integral_eq_zero_of_ae (hx.mono fun y hy ↦ by simp [hy])⟩
    let N : Set (ℕ → ℝ) := toMeasurable ν {u : ℕ → ℝ | ¬ ∀ᵐ x ∂(κ u), (u, x) ∈ B}
    refine ⟨N, measurableSet_toMeasurable _ _,
      by rw [measure_toMeasurable]; exact ae_iff.1 haeB, fun u hu v hv huv ↦ ?_⟩
    have hex (w : ℕ → ℝ) (hw : w ∉ N) :
        ∃ x : I, Φ x = w ∧ ∀ᵐ y ∂volume, W' x y = V₀ w (Φ y) := by
      obtain ⟨x, hx1, hx2⟩ := (not_not.1 fun h ↦ hw (subset_toMeasurable _ _ h)).exists
      exact ⟨x, hx1, ae_eq_of_integral_abs_sub_eq_zero _ (measurable_graphon_left W' x)
        (V₀.measurable.comp (measurable_const.prodMk hΦ_meas)) (graphon_mem_Icc W' x)
        (fun y ↦ graphon_mem_Icc V₀ w (Φ y)) hx2⟩
    obtain ⟨x₁, hx₁_eq, hx₁_sl⟩ := hex u hu; obtain ⟨x₂, hx₂_eq, hx₂_sl⟩ := hex v hv
    have huv' : ∀ᵐ y ∂volume, V₀ u (Φ y) = V₀ v (Φ y) := (ae_map_iff hΦ_meas.aemeasurable
      (measurableSet_eq_fun (measurable_graphon_left V₀ u) (measurable_graphon_left V₀ v))).1 huv
    exact hx₁_eq.symm.trans ((funext fun k ↦ setIntegral_congr_ae (hSm k)
      ((hx₁_sl.and (hx₂_sl.and huv')).mono fun y ⟨h1, h2, h3⟩ _ ↦
        h1.trans (h3.trans h2.symm))).trans hx₂_eq)
  exact ⟨ν, hνprob, hνnull, V₀, Φ, hΦ_meas, rfl, hV₀_pure, hW'_eq_V₀⟩

/-- **Twin-free pure unit-interval quotients.** Any graphon on a standard Borel probability space
whose twin relation has product measure zero admits a measure-preserving quotient onto a pure
graphon on `[0, 1]`. -/
theorem Graphon.exists_pure_quotient
    {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ)
    (htwin : (μ.prod μ) {p : Ω × Ω | ∀ᵐ z ∂μ, W p.1 z = W p.2 z} = 0) :
    ∃ (V : Graphon I (volume : Measure I)) (f : Ω → I),
      MeasurePreserving f μ volume ∧ V.IsPure ∧
        ∀ᵐ p ∂(μ.prod μ), W p.1 p.2 = V (f p.1) (f p.2) := by
  have hnull : NullSingletonClass μ := ⟨fun x ↦ by
    have hsub : ({x} ×ˢ {x} : Set (Ω × Ω)) ⊆ {p : Ω × Ω | ∀ᵐ z ∂μ, W p.1 z = W p.2 z} := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩; have ha' : a = x := ha; have hb' : b = x := hb
      change ∀ᵐ z ∂μ, W a z = W b z; rw [ha', hb']; exact ae_of_all _ fun _ ↦ rfl
    rw [← mul_self_eq_zero, ← Measure.prod_prod, ← nonpos_iff_eq_zero]
    exact (measure_mono hsub).trans htwin.le⟩
  obtain ⟨f₀, g₀, hf₀, hg₀, hgf₀, -⟩ := Measure.exists_mpModNull_equiv_unitInterval μ
  let W' : Graphon I (volume : Measure I) := W.comap g₀ hg₀.measurable volume
  have htwin' : ((volume : Measure I).prod volume)
      {p : I × I | ∀ᵐ z ∂volume, W' p.1 z = W' p.2 z} = 0 := by
    rw [show {p : I × I | ∀ᵐ z ∂volume, W' p.1 z = W' p.2 z} =
        (Prod.map g₀ g₀) ⁻¹' {q : Ω × Ω | ∀ᵐ w ∂μ, W q.1 w = W q.2 w} by
      ext p; have hmap := ae_map_iff (μ := volume) hg₀.measurable.aemeasurable
        (measurableSet_eq_fun (measurable_graphon_left W (g₀ p.1))
          (measurable_graphon_left W (g₀ p.2)))
      rw [hg₀.map_eq] at hmap
      simpa only [mem_ofPred_eq, mem_preimage, Prod.map_fst, Prod.map_snd, W',
        Graphon.comap_apply] using hmap.symm,
      (hg₀.prod hg₀).measure_preimage (measurableSet_twinSet W).nullMeasurableSet, htwin]
  obtain ⟨ν, hνprob, hνnull, V₀, Φ, hΦ_meas, hΦ_map, hV₀_pure, hW'_eq_V₀⟩ :=
    exists_pure_quotient_seq W' htwin'
  obtain ⟨f₁, g₁, hf₁, hg₁, hgf₁, hfg₁⟩ := Measure.exists_mpModNull_equiv_unitInterval ν
  let e₁ : TauCeti.Mod0MeasureIso I (ℕ → ℝ) volume ν :=
    ⟨g₁, f₁, hg₁.measurable, hf₁.measurable, hg₁.map_eq, hf₁.map_eq, hfg₁, hgf₁⟩
  let mp0 : MeasurePreserving (Φ ∘ f₀) μ ν :=
    (⟨hΦ_meas, hΦ_map⟩ : MeasurePreserving Φ volume ν).comp hf₀
  refine ⟨V₀.comap e₁.toFun e₁.measurable_toFun volume, f₁ ∘ Φ ∘ f₀, hf₁.comp mp0,
    (Graphon.IsPure.comap_of_mod0MeasureIso V₀ e₁).2 hV₀_pure, ?_⟩
  filter_upwards [ae_prod_fst hgf₀, ae_prod_snd hgf₀,
    (hf₀.prod hf₀).quasiMeasurePreserving.ae hW'_eq_V₀,
    (mp0.prod mp0).quasiMeasurePreserving.ae (ae_prod_fst hgf₁),
    (mp0.prod mp0).quasiMeasurePreserving.ae (ae_prod_snd hgf₁)] with p hp1 hp2 hpW hq1 hq2
  simp only [Prod.map_fst, Prod.map_snd, Function.comp_apply] at hpW hq1 hq2
  simpa only [W', Graphon.comap_apply, e₁, Function.comp_apply, hp1, hp2, hq1, hq2] using hpW

end PureQuotient

end TauCeti.DenseGraphLimits

/-! ### 6. Permutation-invariant and permutation-ergodic graph laws -/

section PermErgodic

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

/-- A measure `ν` on `SimpleGraph ℕ` is **permutation-invariant** if it is a probability measure
invariant under every vertex permutation `τ : Equiv.Perm ℕ`. -/
def IsPermInvariant (ν : Measure (SimpleGraph ℕ)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ τ : Equiv.Perm ℕ, ν.map (SimpleGraph.comap ⇑τ) = ν

/-- Defining statement of `IsPermInvariant`. -/
theorem isPermInvariant_def (ν : Measure (SimpleGraph ℕ)) : IsPermInvariant ν =
    (IsProbabilityMeasure ν ∧ ∀ τ : Equiv.Perm ℕ, ν.map (SimpleGraph.comap ⇑τ) = ν) := by rfl

/-- Characterization of `IsPermInvariant`. -/
theorem isPermInvariant_iff (ν : Measure (SimpleGraph ℕ)) : IsPermInvariant ν ↔
    IsProbabilityMeasure ν ∧ ∀ τ : Equiv.Perm ℕ, ν.map (SimpleGraph.comap ⇑τ) = ν := by rfl

/-- A measure `ν` on `SimpleGraph ℕ` is **permutation-ergodic** if it is permutation-invariant and
every measurable almost-invariant event has measure `0` or full measure. -/
def IsPermErgodic (ν : Measure (SimpleGraph ℕ)) : Prop :=
  IsPermInvariant ν ∧ ∀ s : Set (SimpleGraph ℕ), MeasurableSet s →
    (∀ τ : Equiv.Perm ℕ, SimpleGraph.comap ⇑τ ⁻¹' s =ᵐ[ν] s) → ν s = 0 ∨ ν sᶜ = 0

/-- Defining statement of `IsPermErgodic`. -/
theorem isPermErgodic_def (ν : Measure (SimpleGraph ℕ)) :
    IsPermErgodic ν = (IsPermInvariant ν ∧ ∀ s : Set (SimpleGraph ℕ), MeasurableSet s →
      (∀ τ : Equiv.Perm ℕ, SimpleGraph.comap ⇑τ ⁻¹' s =ᵐ[ν] s) → ν s = 0 ∨ ν sᶜ = 0) := by rfl

/-- Characterization of `IsPermErgodic`. -/
theorem isPermErgodic_iff (ν : Measure (SimpleGraph ℕ)) :
    IsPermErgodic ν ↔ IsPermInvariant ν ∧ ∀ s : Set (SimpleGraph ℕ), MeasurableSet s →
      (∀ τ : Equiv.Perm ℕ, SimpleGraph.comap ⇑τ ⁻¹' s =ᵐ[ν] s) → ν s = 0 ∨ ν sᶜ = 0 := by rfl

/-- Permutation-invariant measures on `SimpleGraph ℕ` coincide with
`exchangeableGraphProbabilityMeasures`. -/
theorem isPermInvariant_iff_mem_exchangeableGraphProbabilityMeasures
    (ν : Measure (SimpleGraph ℕ)) :
    IsPermInvariant ν ↔ ν ∈ exchangeableGraphProbabilityMeasures :=
  (isPermInvariant_iff ν).trans (and_comm.trans mem_exchangeableGraphProbabilityMeasures_iff.symm)

private def restrictFinRing : Set (Set (SimpleGraph ℕ)) :=
  {u | ∃ (n : ℕ) (A : Set (SimpleGraph (Fin n))),
    u = (fun G : SimpleGraph ℕ ↦ G.restrictFin n) ⁻¹' A}

private lemma isSetRing_restrictFinRing : IsSetRing restrictFinRing :=
  IsSetRing.mk ⟨0, ∅, rfl⟩
    (fun _ _ ⟨n₁, A₁, h1⟩ ⟨n₂, A₂, h2⟩ ↦ ⟨max n₁ n₂,
      (SimpleGraph.comap (Fin.castLE (le_max_left n₁ n₂)) ⁻¹' A₁) ∪
        (SimpleGraph.comap (Fin.castLE (le_max_right n₁ n₂)) ⁻¹' A₂),
      by subst h1 h2; ext G; simp [SimpleGraph.comap_restrictFin_castLE]⟩)
    (fun _ _ ⟨n₁, A₁, h1⟩ ⟨n₂, A₂, h2⟩ ↦ ⟨max n₁ n₂,
      (SimpleGraph.comap (Fin.castLE (le_max_left n₁ n₂)) ⁻¹' A₁) \
        (SimpleGraph.comap (Fin.castLE (le_max_right n₁ n₂)) ⁻¹' A₂),
      by subst h1 h2; ext G; simp [SimpleGraph.comap_restrictFin_castLE]⟩)

private lemma generateFrom_restrictFinRing : (inferInstance : MeasurableSpace (SimpleGraph ℕ)) =
    MeasurableSpace.generateFrom restrictFinRing :=
  le_antisymm (SimpleGraph.generateFrom_restrictFinCylinders ▸ MeasurableSpace.generateFrom_mono
    fun _ hs ↦ let ⟨n, H, hH⟩ := SimpleGraph.mem_restrictFinCylinders.1 hs; ⟨n, {H}, hH⟩)
    (MeasurableSpace.generateFrom_le fun _ ⟨n, A, h⟩ ↦
      h ▸ (SimpleGraph.measurable_restrictFin n) (Set.toFinite A).measurableSet)

/-- Permutation-ergodic probability measures on `SimpleGraph ℕ` are precisely the extreme points
of `exchangeableGraphProbabilityMeasures`. -/
theorem isPermErgodic_iff_mem_extremePoints (ν : Measure (SimpleGraph ℕ)) :
    IsPermErgodic ν ↔ ν ∈ extremePoints ℝ≥0∞ exchangeableGraphProbabilityMeasures := by
  constructor
  · intro hν
    have hinv := hν.1; let _ := hinv.1
    let L : InfiniteExchangeableGraphLaw := ⟨ν, hinv.1, hinv.2⟩
    let _ := (jointlyExchangeable_arrayLaw hinv.2).smulInvariantMeasure
    rw [show ν = L.law from rfl, mem_extremePoints_iff_isDissociated L,
      isDissociated_iff_ergodicSMul L,
      TauCeti.MeasureTheory.ergodicSMul_iff_forall_smul_invariant]
    intro t ht ht_inv
    let s : Set (SimpleGraph ℕ) := SimpleGraph.adjArray ⁻¹' t
    have hs : MeasurableSet s := ht.preimage SimpleGraph.measurable_adjArray
    have hfinitary (τ : Equiv.Perm ℕ) (hτ : (MulAction.fixedBy ℕ τ)ᶜ.Finite) :
        SimpleGraph.comap ⇑τ ⁻¹' s = s := by
      let g := TauCeti.FinitaryPerm.ofPerm τ⁻¹ (hτ.subset fun x hx hfx ↦ hx <| by
        simpa only [mem_compl_iff, MulAction.mem_fixedBy] using
          (congrArg (τ⁻¹ • ·) hfx).symm.trans (inv_smul_smul τ x))
      ext G; change (SimpleGraph.comap ⇑τ G).adjArray ∈ t ↔ G.adjArray ∈ t
      rw [SimpleGraph.adjArray_comap, ← show g.toPerm⁻¹ = τ from
        by rw [TauCeti.FinitaryPerm.toPerm_ofPerm, inv_inv],
        ← TauCeti.Probability.finitaryPerm_smul_array_def]
      simpa using congrArg (fun u ↦ G.adjArray ∈ u) (ht_inv g)
    have hinv_all (π : Equiv.Perm ℕ) : SimpleGraph.comap ⇑π ⁻¹' s =ᵐ[ν] s := by
      rw [← measure_symmDiff_eq_zero_iff]; by_contra hne
      have hcov : ∃ D, D.Countable ∧ D ⊆ restrictFinRing ∧ ν (⋃₀ D)ᶜ = 0 :=
        ⟨{univ}, countable_singleton _, fun _ hw ↦
          ⟨0, univ, by rw [mem_singleton_iff.1 hw]; rfl⟩, by simp⟩
      obtain ⟨u, ⟨n, A, rfl⟩, hu⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
        isSetRing_restrictFinRing hcov generateFrom_restrictFinRing hs (ENNReal.half_pos hne)
      let sA : Set (SimpleGraph ℕ) := (fun G : SimpleGraph ℕ ↦ G.restrictFin n) ⁻¹' A
      have hum : MeasurableSet sA :=
        (SimpleGraph.measurable_restrictFin n) (Set.toFinite A).measurableSet
      obtain ⟨τ, hτ_fin, hτ_eq⟩ :=
        Equiv.Perm.exists_finite_compl_fixedBy_apply_eq_on_finset π (Finset.range n)
      have hu_eq : SimpleGraph.comap ⇑π ⁻¹' sA = SimpleGraph.comap ⇑τ ⁻¹' sA := by
        ext G; suffices (SimpleGraph.comap ⇑π G).restrictFin n =
            (SimpleGraph.comap ⇑τ G).restrictFin n by simp only [sA, mem_preimage, this]
        ext i j; simp only [SimpleGraph.restrictFin_adj, SimpleGraph.comap_adj,
          hτ_eq _ (Finset.mem_range.2 i.isLt), hτ_eq _ (Finset.mem_range.2 j.isLt)]
      have hsymm (τ' : Equiv.Perm ℕ) :
          ν (symmDiff (SimpleGraph.comap ⇑τ' ⁻¹' s) (SimpleGraph.comap ⇑τ' ⁻¹' sA)) =
            ν (symmDiff s sA) := by
        rw [← preimage_symmDiff,
          ← Measure.map_apply (SimpleGraph.measurable_comap τ') (hs.symmDiff hum), hinv.2 τ']
      have hsub : symmDiff (SimpleGraph.comap ⇑π ⁻¹' s) s ⊆
          symmDiff (SimpleGraph.comap ⇑π ⁻¹' s) (SimpleGraph.comap ⇑π ⁻¹' sA) ∪
          symmDiff (SimpleGraph.comap ⇑τ ⁻¹' sA) (SimpleGraph.comap ⇑τ ⁻¹' s) :=
        (symmDiff_triangle _ _ _).trans (union_subset subset_union_left
          (by rw [hu_eq, hfinitary τ hτ_fin]; exact subset_union_right))
      have hlt := (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt
        (ENNReal.add_lt_add (by rwa [hsymm π, symmDiff_comm])
          (by rwa [symmDiff_comm, hsymm τ, symmDiff_comm])))
      rw [ENNReal.add_halves] at hlt; exact lt_irrefl _ hlt
    rw [Filter.eventuallyEmptyOrUniv_iff]
    rcases hν.2 s hs hinv_all with h0 | h0
    · right; rw [ae_iff]; simp only [not_not]; change (arrayLaw ν) t = 0
      rwa [arrayLaw_def, Measure.map_apply SimpleGraph.measurable_adjArray ht]
    · left; rw [ae_iff]; change (arrayLaw ν) tᶜ = 0
      rwa [arrayLaw_def, Measure.map_apply SimpleGraph.measurable_adjArray ht.compl]
  · intro hν
    have hinv : IsPermInvariant ν :=
      (isPermInvariant_iff_mem_exchangeableGraphProbabilityMeasures ν).2 (extremePoints_subset hν)
    let _ := hinv.1; let L : InfiniteExchangeableGraphLaw := ⟨ν, hinv.1, hinv.2⟩
    let _ := (jointlyExchangeable_arrayLaw hinv.2).smulInvariantMeasure
    have herg :=
      (isDissociated_iff_ergodicSMul L).1 ((mem_extremePoints_iff_isDissociated L).1 hν)
    refine ⟨hinv, fun s hs hsinv ↦ ?_⟩
    have ht_inv (g : TauCeti.FinitaryPerm) :
        (fun x ↦ g • x) ⁻¹' (graphOfArray ⁻¹' s) =ᵐ[arrayLaw ν] (graphOfArray ⁻¹' s) := by
      rw [show (fun x ↦ g • x) ⁻¹' (graphOfArray ⁻¹' s) =
          graphOfArray ⁻¹' (SimpleGraph.comap ⇑(g.toPerm⁻¹) ⁻¹' s) from by ext x; simp
            [TauCeti.Probability.finitaryPerm_smul_array_def, graphOfArray_pairReindex],
        ← measure_symmDiff_eq_zero_iff, ← preimage_symmDiff, ← Measure.map_apply
          measurable_graphOfArray ((SimpleGraph.measurable_comap _ hs).symmDiff hs),
        ← graphLawOfArray_def, graphLawOfArray_arrayLaw ν, measure_symmDiff_eq_zero_iff]
      exact hsinv g.toPerm⁻¹
    obtain ⟨t', ht'm, ht'inv, ht'ae⟩ := TauCeti.MeasureTheory.exists_smul_invariant_ae_eq
      (hs.preimage measurable_graphOfArray) ht_inv
    rcases Filter.eventuallyEmptyOrUniv_iff.1
        ((TauCeti.MeasureTheory.ergodicSMul_iff_forall_smul_invariant.1 herg) t' ht'm ht'inv) with
      h1 | h1
    · right; have h2 : arrayLaw ν t'ᶜ = 0 := ae_iff.1 h1
      rw [measure_congr ht'ae.compl] at h2
      rwa [← graphLawOfArray_arrayLaw ν, graphLawOfArray_def,
        Measure.map_apply measurable_graphOfArray hs.compl]
    · left; have h2 : arrayLaw ν t' = 0 := (show t' = {a | ¬a ∉ t'} by ext a; simp) ▸ ae_iff.1 h1
      rw [measure_congr ht'ae] at h2
      rwa [← graphLawOfArray_arrayLaw ν, graphLawOfArray_def,
        Measure.map_apply measurable_graphOfArray hs]

/-- **Aldous--Hoover--Lovász representation for permutation-ergodic graph laws.** Every
permutation-ergodic probability measure on `SimpleGraph ℕ` arises as the infinite sampling law of
some graphon on `[0, 1]`. -/
theorem exists_graphon_of_isPermErgodic {ν : Measure (SimpleGraph ℕ)} (hν : IsPermErgodic ν) :
    ∃ W : Graphon I (volume : Measure I), infiniteSampleLaw W = ν := by
  let L : InfiniteExchangeableGraphLaw := ⟨ν, hν.1.1, hν.1.2⟩
  obtain ⟨W, hW⟩ := exists_graphon_of_isDissociated (volume : Measure I) _
    ((mem_extremePoints_iff_isDissociated L).1 ((isPermErgodic_iff_mem_extremePoints ν).1 hν))
  exact ⟨W, by rw [infiniteSampleLaw_eq_extension, ← hW, Equiv.apply_symm_apply]⟩

private noncomputable def blockEmbed (k m : ℕ) : Fin k ↪ ℕ :=
  ⟨fun i ↦ m * k + i.val, fun _ _ hij ↦ Fin.ext (Nat.add_left_cancel hij)⟩

private noncomputable def blockInd {k : ℕ} (H : SimpleGraph (Fin k)) (m : ℕ) :
    SimpleGraph ℕ → ℝ := Set.indicator ((SimpleGraph.comap ⇑(blockEmbed k m)) ⁻¹' {H}) 1

private noncomputable def blockAvg {k : ℕ} (H : SimpleGraph (Fin k)) (N : ℕ)
    (G : SimpleGraph ℕ) : ℝ := (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, blockInd H m G

private lemma measurable_blockInd {k : ℕ} (H : SimpleGraph (Fin k)) (m : ℕ) :
    Measurable (blockInd H m) :=
  measurable_one.indicator (SimpleGraph.measurable_comap _ (measurableSet_singleton H))

private lemma measurable_blockAvg {k : ℕ} (H : SimpleGraph (Fin k)) (N : ℕ) :
    Measurable (blockAvg H N) :=
  measurable_const.mul (Finset.measurable_sum _ fun m _ ↦ measurable_blockInd H m)

private lemma blockAvg_mem_Icc {k : ℕ} (H : SimpleGraph (Fin k)) {N : ℕ} (hN : 0 < N)
    (G : SimpleGraph ℕ) : blockAvg H N G ∈ Icc (0 : ℝ) 1 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦
    (indicator_one_mem_Icc _ G).1), (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun m _ ↦
      (indicator_one_mem_Icc _ G).2).trans_eq (by simp : (∑ _ ∈ Finset.range N, (1 : ℝ)) = N))
    (by positivity)).trans_eq (by field_simp)⟩

private lemma integral_blockInd {ν : Measure (SimpleGraph ℕ)} (hinv : IsPermInvariant ν)
    {k : ℕ} (H : SimpleGraph (Fin k)) (m : ℕ) :
    ∫ G, blockInd H m G ∂ν = (ν.map (·.restrictFin k) {H}).toReal := by
  let _ := hinv.1
  obtain ⟨τ, -, hτ⟩ := Equiv.Perm.exists_compl_fixedBy_subset_apply_eq
    (blockEmbed k m) ⟨Fin.val, Fin.val_injective⟩
  have hmap : ν.map (SimpleGraph.comap ⇑(blockEmbed k m)) = ν.map (·.restrictFin k) := by
    conv_lhs =>
      rw [← hinv.2 τ, Measure.map_map (SimpleGraph.measurable_comap _)
        (SimpleGraph.measurable_comap _), show SimpleGraph.comap ⇑(blockEmbed k m) ∘
          SimpleGraph.comap ⇑τ = fun G : SimpleGraph ℕ ↦ G.restrictFin k by
        ext G i j; simp [SimpleGraph.comap_adj, SimpleGraph.restrictFin_adj, hτ i, hτ j]]
  rw [blockInd, integral_indicator_one (SimpleGraph.measurable_comap _
      (measurableSet_singleton H)), MeasureTheory.measureReal_def,
    ← Measure.map_apply (SimpleGraph.measurable_comap _) (measurableSet_singleton H), hmap]

private lemma permErgodic_blockAvg_tail_le {ν : Measure (SimpleGraph ℕ)} (hν : IsPermErgodic ν)
    {k : ℕ} (H : SimpleGraph (Fin k)) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ν {G | δ ≤ |blockAvg H (2 ^ j) G - (ν.map (·.restrictFin k) {H}).toReal|} ≤
      ENNReal.ofReal (1 / δ ^ 2) * (2⁻¹ : ℝ≥0∞) ^ j := by
  classical
  let _ := hν.1.1; let p : ℝ := (ν.map (·.restrictFin k) {H}).toReal
  have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩
  have hb (m : ℕ) (G : SimpleGraph ℕ) : |blockInd H m G - p| ≤ 1 :=
    abs_sub_le_one_of_mem_Icc (indicator_one_mem_Icc _ G) hp01
  let L : InfiniteExchangeableGraphLaw := ⟨ν, hν.1.1, hν.1.2⟩
  have hjd : TauCeti.Probability.JointlyDissociated (arrayLaw ν) (fun q x ↦ x q) :=
    (isDissociated_iff_jointlyDissociated L).1
      ((mem_extremePoints_iff_isDissociated L).1 ((isPermErgodic_iff_mem_extremePoints ν).1 hν))
  have hcross (m₁ m₂ : ℕ) (hmne : m₁ ≠ m₂) :
      ∫ G, (blockInd H m₁ G - p) * (blockInd H m₂ G - p) ∂ν = 0 := by
    let Im (m : ℕ) : Finset ℕ := Finset.univ.image (blockEmbed k m)
    have hdisj : Disjoint (Im m₁) (Im m₂) := Finset.disjoint_left.2 fun a ha₁ ha₂ ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha₁; obtain ⟨j', -, hij⟩ := Finset.mem_image.1 ha₂
      rcases lt_or_gt_of_ne hmne with hlt | hlt <;>
        nlinarith [i.isLt, j'.isLt, show m₂ * k + j'.val = m₁ * k + i.val from hij]
    let ψ (m : ℕ) (y : (↥(Im m ×ˢ Im m)) → Bool) : ℝ :=
      (if ∀ i j' : Fin k, H.Adj i j' ↔ i ≠ j' ∧ y ⟨(blockEmbed k m i, blockEmbed k m j'),
        Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩ = true then 1 else 0) - p
    have hψm (m : ℕ) : Measurable (ψ m) := measurable_of_finite _
    let f (m : ℕ) (x : ℕ × ℕ → Bool) : ℝ := ψ m ((Im m ×ˢ Im m).restrict x)
    have hfm (m : ℕ) : Measurable (f m) :=
      (hψm m).comp (measurable_pi_iff.2 fun q ↦ measurable_pi_apply q.val)
    have hind' : f m₁ ⟂ᵢ[arrayLaw ν] f m₂ :=
      ((TauCeti.Probability.jointlyDissociated_iff_indepFun_restrict (μ := arrayLaw ν)
        (fun q ↦ measurable_pi_apply q)).1 hjd (Im m₁) (Im m₂) hdisj).comp (hψm m₁) (hψm m₂)
    have hψeq (m : ℕ) (G : SimpleGraph ℕ) : f m G.adjArray = blockInd H m G - p := by
      have hiff : (∀ i j' : Fin k, H.Adj i j' ↔
            i ≠ j' ∧ G.adjArray (blockEmbed k m i, blockEmbed k m j') = true) ↔
          SimpleGraph.comap ⇑(blockEmbed k m) G = H := by
        rw [eq_comm, SimpleGraph.ext_iff]; simp_rw [funext_iff, eq_iff_iff]
        exact forall₂_congr fun i j' ↦ by
          simp only [SimpleGraph.adjArray_apply, SimpleGraph.comap_adj, decide_eq_true_eq]
          rw [and_iff_right_of_imp fun hadj heq ↦ G.ne_of_adj hadj (by simp [heq])]
      dsimp only [f, ψ, blockInd]; by_cases hG : SimpleGraph.comap ⇑(blockEmbed k m) G = H
      · rw [Set.indicator_of_mem (by simp [hG]), Pi.one_apply,
          ite_eq_left_iff.2 fun h ↦ absurd (hiff.2 hG) (by simpa [Finset.restrict] using h)]
      · rw [Set.indicator_of_notMem (by simp [hG]),
          ite_eq_right_iff.2 fun h ↦ absurd (hiff.1 (by simpa [Finset.restrict] using h)) hG]
    have hprod_eq : ∫ G, (blockInd H m₁ G - p) * (blockInd H m₂ G - p) ∂ν =
        ∫ x, f m₁ x * f m₂ x ∂(arrayLaw ν) := by
      rw [arrayLaw_def, integral_map (f := fun x ↦ f m₁ x * f m₂ x)
        SimpleGraph.measurable_adjArray.aemeasurable
        ((hfm m₁).mul (hfm m₂) : Measurable fun x ↦ f m₁ x * f m₂ x).aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun G ↦ by dsimp; rw [hψeq m₁ G, hψeq m₂ G])
    have hzero_m : ∫ x, f m₁ x ∂(arrayLaw ν) = 0 := by
      rw [arrayLaw_def, integral_map SimpleGraph.measurable_adjArray.aemeasurable
          (hfm m₁).aestronglyMeasurable, integral_congr_ae (ae_of_all _ fun G ↦ hψeq m₁ G),
        integral_sub (integrable_of_mem_Icc ν (measurable_blockInd H m₁)
          (fun G ↦ indicator_one_mem_Icc _ G)) (integrable_const p),
        integral_blockInd hν.1 H m₁, integral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        measure_univ, ENNReal.toReal_one, one_mul, sub_self]
    rw [hprod_eq, hind'.integral_fun_mul_eq_mul_integral (hfm m₁).aestronglyMeasurable
      (hfm m₂).aestronglyMeasurable, hzero_m, zero_mul]
  let N : ℕ := 2 ^ j; have hN : 0 < N := pow_pos (by norm_num) j
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hi_pair (m₁ m₂ : ℕ) :
      Integrable (fun G ↦ (blockInd H m₁ G - p) * (blockInd H m₂ G - p)) ν :=
    integrable_of_abs_le ν (((measurable_blockInd H m₁).sub (measurable_const (a := p))).mul
      ((measurable_blockInd H m₂).sub (measurable_const (a := p)))) 1 fun G ↦ by
      rw [abs_mul]; exact (mul_le_mul (hb m₁ G) (hb m₂ G) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
  have hexp (G : SimpleGraph ℕ) : (blockAvg H N G - p) ^ 2 = (1 / (N : ℝ) ^ 2) *
      ∑ m₁ ∈ Finset.range N, ∑ m₂ ∈ Finset.range N,
        (blockInd H m₁ G - p) * (blockInd H m₂ G - p) := by
    have hsub : blockAvg H N G - p =
        (1 / (N : ℝ)) * ∑ m ∈ Finset.range N, (blockInd H m G - p) := by
      simp only [blockAvg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]; field_simp
    rw [hsub, mul_pow, one_div, inv_pow, ← one_div]; congr 1; rw [sq, Finset.sum_mul_sum]
  have hl2 : ∫ G, (blockAvg H N G - p) ^ 2 ∂ν ≤ 1 / (N : ℝ) := calc
    ∫ G, (blockAvg H N G - p) ^ 2 ∂ν
      = (1 / (N : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range N, ∑ m₂ ∈ Finset.range N,
          ∫ G, (blockInd H m₁ G - p) * (blockInd H m₂ G - p) ∂ν := by
        simp_rw [hexp, integral_const_mul]
        rw [integral_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦ hi_pair m₁ m₂]
        exact congrArg _ (Finset.sum_congr rfl fun m₁ _ ↦
          integral_finsetSum _ fun m₂ _ ↦ hi_pair m₁ m₂)
    _ = (1 / (N : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range N, ∫ G, (blockInd H m₁ G - p) ^ 2 ∂ν :=
        congrArg _ (Finset.sum_congr rfl fun m₁ hm₁ ↦ by
          rw [Finset.sum_eq_single m₁ (fun m₂ _ hne ↦ hcross m₁ m₂ hne.symm) (absurd hm₁ ·)]
          simp_rw [sq])
    _ ≤ (1 / (N : ℝ) ^ 2) * ∑ _m₁ ∈ Finset.range N, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m₁ _ ↦ (integral_mono
          (by simpa only [sq] using hi_pair m₁ m₁) (integrable_const (1 : ℝ)) fun G ↦ by
            simpa only [sq_abs] using (sq_le_one_iff_abs_le_one _).2 (hb m₁ G)).trans_eq
          (by simp)) (by positivity)
    _ = 1 / (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; field_simp
  have hi_sq : Integrable (fun G ↦ (blockAvg H N G - p) ^ 2) ν := integrable_of_abs_le ν
    (((measurable_blockAvg H N).sub (measurable_const (a := p))).pow_const 2) 1 fun G ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using (sq_le_one_iff_abs_le_one _).2
        (abs_sub_le_one_of_mem_Icc (blockAvg_mem_Icc H hN G) hp01)
  have hreal : ν.real {G | δ ≤ |blockAvg H N G - p|} ≤ (1 / δ ^ 2) * (1 / 2 : ℝ) ^ j := by
    have hsub : {G | δ ≤ |blockAvg H N G - p|} ⊆ {G | δ ^ 2 ≤ (blockAvg H N G - p) ^ 2} :=
      fun G hG ↦ by simpa only [mem_ofPred_eq, sq_abs] using pow_le_pow_left₀ hδ.le hG 2
    have h1 := ((mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg δ)).trans
      (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun G ↦ sq_nonneg (blockAvg H N G - p))
        hi_sq (δ ^ 2))).trans hl2
    rw [show (1 / (N : ℝ)) = (1 / 2 : ℝ) ^ j by simp [N]] at h1
    exact ((le_div_iff₀' (sq_pos_of_pos hδ)).2 h1).trans_eq (by ring)
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← MeasureTheory.measureReal_def]
  exact (ENNReal.ofReal_le_ofReal hreal).trans_eq <| by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      show ENNReal.ofReal (1 / 2) = (2⁻¹ : ℝ≥0∞) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]]

/-- Distinct permutation-ergodic probability measures on `SimpleGraph ℕ` are mutually singular. -/
theorem mutuallySingular_of_isPermErgodic_ne {ν₁ ν₂ : Measure (SimpleGraph ℕ)}
    (h₁ : IsPermErgodic ν₁) (h₂ : IsPermErgodic ν₂) (hne : ν₁ ≠ ν₂) : ν₁ ⟂ₘ ν₂ := by
  classical
  let _ := h₁.1.1; let _ := h₂.1.1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ν₁.map (·.restrictFin k) ≠ ν₂.map (·.restrictFin k) := by
    by_contra hall; push Not at hall; exact hne (SimpleGraph.measure_ext_of_map_restrictFin hall)
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin k),
      ν₁.map (·.restrictFin k) {H} ≠ ν₂.map (·.restrictFin k) {H} := by
    by_contra hall; push Not at hall; exact hk (Measure.ext_of_singleton hall)
  let p₁ : ℝ := (ν₁.map (·.restrictFin k) {H}).toReal
  let p₂ : ℝ := (ν₂.map (·.restrictFin k) {H}).toReal
  let δ : ℝ := |p₁ - p₂| / 3
  have hδ : 0 < δ := div_pos (abs_pos.2 (sub_ne_zero.2 fun hp ↦
    hH ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hp)))
    (by norm_num)
  let E : Set (SimpleGraph ℕ) := ⋃ K : ℕ, ⋂ m : ℕ, {G | |blockAvg H (2 ^ (K + m)) G - p₁| < δ}
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun K ↦ MeasurableSet.iInter fun m ↦
    (continuous_abs.measurable.comp
      ((measurable_blockAvg H (2 ^ (K + m))).sub measurable_const)) measurableSet_Iio
  have ht0 : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hE1 : ν₁ Eᶜ = 0 := by
    have hle : ∀ K : ℕ, ν₁ Eᶜ ≤ ENNReal.ofReal (1 / δ ^ 2) * (2⁻¹ : ℝ≥0∞) ^ K * 2 := fun K ↦ by
      have hsub : Eᶜ ⊆ ⋃ m : ℕ, {G | δ ≤ |blockAvg H (2 ^ (K + m)) G - p₁|} := fun G hG ↦ by
        simp only [E, mem_compl_iff, mem_iUnion, mem_iInter, mem_ofPred_eq, not_exists,
          not_forall, not_lt] at hG ⊢; exact hG K
      calc ν₁ Eᶜ ≤ ∑' m : ℕ, ν₁ {G | δ ≤ |blockAvg H (2 ^ (K + m)) G - p₁|} :=
            (measure_mono hsub).trans (measure_iUnion_le _)
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (1 / δ ^ 2) * (2⁻¹ : ℝ≥0∞) ^ (K + m) :=
            tsum_le_tsum fun m ↦ permErgodic_blockAvg_tail_le h₁ H hδ (K + m)
        _ = ENNReal.ofReal (1 / δ ^ 2) * (2⁻¹ : ℝ≥0∞) ^ K * 2 := by
            simp_rw [pow_add, ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
            congr 1; norm_num
    exact nonpos_iff_eq_zero.1 (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul ht0
        (Or.inr ENNReal.ofReal_ne_top)) (Or.inr (by simp))) (Eventually.of_forall hle))
  have hE2 : ν₂ E = 0 := by
    refine measure_iUnion_null fun K ↦ nonpos_iff_eq_zero.1 ?_
    have hle : ∀ m : ℕ, ν₂ (⋂ m' : ℕ, {G | |blockAvg H (2 ^ (K + m')) G - p₁| < δ}) ≤
        ENNReal.ofReal (1 / δ ^ 2) * (2⁻¹ : ℝ≥0∞) ^ (K + m) := fun m ↦ by
      refine (measure_mono fun G hG ↦ ?_).trans (permErgodic_blockAvg_tail_le h₂ H hδ (K + m))
      have hlt : |blockAvg H (2 ^ (K + m)) G - p₁| < δ := mem_iInter.1 hG m
      have htri := abs_sub_le p₁ (blockAvg H (2 ^ (K + m)) G) p₂
      rw [abs_sub_comm p₁ (blockAvg H (2 ^ (K + m)) G)] at htri
      change δ ≤ |blockAvg H (2 ^ (K + m)) G - p₂|
      linarith [show |p₁ - p₂| = 3 * δ by dsimp [δ]; ring]
    have ht : Tendsto (fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (K + m)) atTop (𝓝 0) := by
      simp_rw [add_comm K]; exact ht0.comp (Filter.tendsto_add_atTop_nat K)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top))
      (Eventually.of_forall hle)
  exact ⟨Eᶜ, hEm.compl, hE1, by simpa only [compl_compl] using hE2⟩

end DenseGraphLimits

section

open TauCeti.DenseGraphLimits

/-- Every infinite graphon sampling law is permutation-ergodic. -/
theorem TauCeti.DenseGraphLimits.isPermErgodic_infiniteSampleLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) :
    DenseGraphLimits.IsPermErgodic (infiniteSampleLaw W) :=
  (DenseGraphLimits.isPermErgodic_iff_mem_extremePoints _).2
    (infiniteSampleLaw_mem_extremePoints W)

end

end PermErgodic
