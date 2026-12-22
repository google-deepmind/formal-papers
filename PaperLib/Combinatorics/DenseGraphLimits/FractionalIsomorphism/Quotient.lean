module

public import PaperLib.Combinatorics.DenseGraphLimits.FractionalIsomorphism.TreeMoments
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext

/-!
# Common Quotient Graphons via Tree Profile Pair Measures

This module constructs the weighted pair measure `Graphon.weightedPairMeasure` and canonical
tree-profile quotient graphon `Graphon.quotientGraphon` on the compact Polish space
`(RootedTree → I, W.treeProfileLaw)`. Fractionally isomorphic graphons induce the same weighted
pair measure (`weightedPairMeasure_eq_of_areFractionallyIsomorphic`), so `U.quotientGraphon`
simultaneously captures the rectangle integrals of `U` and `W` over all tree-profile measurable
rectangles (`rectIntegral_quotientGraphon_eq`, `rectIntegral_quotientGraphon_eq_right`) and
approximates conditional degrees over arbitrary measurable sets `B ⊆ RootedTree → I` in `L¹` via
tree polynomials (`exists_treePoly_integral_sub_le`, `integral_abs_setIntegral_sub_quotient_le`).

## Main declarations

- `TauCeti.DenseGraphLimits.Graphon.weightedPairMeasure`,
  `TauCeti.DenseGraphLimits.Graphon.weightedPairMeasure_le_prod`,
  `TauCeti.DenseGraphLimits.Graphon.instIsFiniteMeasureWeightedPairMeasure`,
  `TauCeti.DenseGraphLimits.Graphon.weightedPairMeasure_swap`,
  `DenseGraphLimits.weightedPairMeasure_eq_of_areFractionallyIsomorphic`:
  pushforward of the `W`-weighted product measure along `(W.treeProfile, W.treeProfile)`,
  symmetry, domination by `W.treeProfileLaw.prod W.treeProfileLaw`, and invariance under
  fractional isomorphism.
- `TauCeti.DenseGraphLimits.Graphon.quotientGraphon`,
  `TauCeti.DenseGraphLimits.Graphon.quotientGraphon_ae_eq_rnDeriv`,
  `DenseGraphLimits.rectIntegral_quotientGraphon_eq`,
  `DenseGraphLimits.rectIntegral_quotientGraphon_eq_right`:
  canonical Radon–Nikodym quotient graphon on `(RootedTree → I, U.treeProfileLaw)` and exact
  rectangle-integral correspondence for `U` and any fractionally isomorphic graphon `W`.
- `DenseGraphLimits.TreePoly`, `DenseGraphLimits.TreePoly.evalAlg`,
  `DenseGraphLimits.TreePoly.parentPoly`, `DenseGraphLimits.integral_mul_evalAlg_treeProfile`,
  `DenseGraphLimits.exists_treePoly_integral_sub_le`,
  `DenseGraphLimits.abs_setIntegral_sub_parentPoly_le`,
  `DenseGraphLimits.integral_abs_setIntegral_sub_parentPoly_le`,
  `DenseGraphLimits.integral_abs_setIntegral_sub_quotient_le`:
  tree polynomials on `RootedTree → I`, Stone–Weierstrass `L¹` indicator approximation, and
  uniform/integrated degree approximation between `U`, `W`, and `U.quotientGraphon`.
- `DenseGraphLimits.weightedPairMeasure_const_half_eq_finiteGraphGraphon_top_two`,
  `DenseGraphLimits.rectIntegral_quotientGraphon_const_half_eq`,
  `DenseGraphLimits.rectIntegral_quotientGraphon_finiteGraphGraphon_top_two_eq`,
  `DenseGraphLimits.rectIntegral_quotientGraphon_const_half_univ`,
  `DenseGraphLimits.rectIntegral_quotientGraphon_finiteGraphGraphon_top_two_univ`,
  `DenseGraphLimits.quotientGraphon_const_half_ae_eq`,
  `DenseGraphLimits.quotientGraphon_finiteGraphGraphon_top_two_ae_eq`,
  `DenseGraphLimits.weightedPairMeasure_const_zero_ne_const_half`:
  concrete non-vacuity and separation witnesses on the constant `1/2`, `K₂`, and constant `0`
  graphons.

## References

* Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu, *On cospectral graphons*, arXiv:2411.13229
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set SimpleGraph
open scoped unitInterval Topology ENNReal

namespace TauCeti.DenseGraphLimits

open _root_.DenseGraphLimits

/-! ### Weighted Pair Measure and Common Quotient Graphon -/

section WeightedPairMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The **weighted pair measure** of a graphon `W`, obtained by pushing forward the `W`-weighted
product measure `W(x, y) d(μ × μ)(x, y)` along `(W.treeProfile, W.treeProfile)`. -/
def Graphon.weightedPairMeasure (W : Graphon Ω μ) :
    Measure ((RootedTree → I) × (RootedTree → I)) :=
  ((μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (W p.1 p.2))).map
    (Prod.map W.treeProfile W.treeProfile)

/-- Definitional unfolding of `Graphon.weightedPairMeasure`. -/
theorem Graphon.weightedPairMeasure_def (W : Graphon Ω μ) :
    W.weightedPairMeasure =
      ((μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (W p.1 p.2))).map
        (Prod.map W.treeProfile W.treeProfile) := by rfl

/-- The weighted pair measure is dominated by the product of the tree profile law with itself. -/
theorem Graphon.weightedPairMeasure_le_prod (W : Graphon Ω μ) :
    W.weightedPairMeasure ≤ W.treeProfileLaw.prod W.treeProfileLaw := by
  have hle : (μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (W p.1 p.2)) ≤ μ.prod μ := by
    calc
      (μ.prod μ).withDensity (fun p ↦ ENNReal.ofReal (W p.1 p.2))
          ≤ (μ.prod μ).withDensity 1 :=
        withDensity_mono (ae_of_all _ fun p ↦ ENNReal.ofReal_le_one.mpr (W.le_one p.1 p.2))
      _ = μ.prod μ := withDensity_one
  have hmap : (μ.prod μ).map (Prod.map W.treeProfile W.treeProfile) =
      W.treeProfileLaw.prod W.treeProfileLaw := by
    rw [Graphon.treeProfileLaw_def,
      Measure.map_prod_map μ μ W.measurable_treeProfile W.measurable_treeProfile]
  rw [Graphon.weightedPairMeasure_def, ← hmap]
  exact Measure.map_mono hle (W.measurable_treeProfile.prodMap W.measurable_treeProfile)

/-- The weighted pair measure of any graphon is finite. -/
instance Graphon.instIsFiniteMeasureWeightedPairMeasure (W : Graphon Ω μ) :
    IsFiniteMeasure W.weightedPairMeasure :=
  isFiniteMeasure_of_le (W.treeProfileLaw.prod W.treeProfileLaw) W.weightedPairMeasure_le_prod

/-- Swapping the two coordinates preserves `W.weightedPairMeasure`. -/
theorem Graphon.weightedPairMeasure_swap (W : Graphon Ω μ) :
    W.weightedPairMeasure.map Prod.swap = W.weightedPairMeasure := by
  let wDens : Ω × Ω → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (W p.1 p.2)
  have hwDens_meas : Measurable wDens := W.measurable.ennreal_ofReal
  let ρ : Measure (Ω × Ω) := (μ.prod μ).withDensity wDens
  have hρ_swap : ρ.map Prod.swap = ρ := by
    ext s hs
    rw [Measure.map_apply measurable_swap hs]
    simp only [ρ]
    rw [withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs]
    have hswap : (μ.prod μ).map Prod.swap = μ.prod μ := Measure.prod_swap
    conv_rhs => rw [← hswap]
    rw [setLIntegral_map hs hwDens_meas measurable_swap]
    refine setLIntegral_congr_fun (measurable_swap hs) fun p _ ↦ ?_
    simp only [wDens, Prod.fst_swap, Prod.snd_swap, W.symm p.2 p.1]
  have hmap : Prod.map W.treeProfile W.treeProfile ∘ (Prod.swap : Ω × Ω → Ω × Ω) =
      Prod.swap ∘ Prod.map W.treeProfile W.treeProfile := rfl
  rw [Graphon.weightedPairMeasure_def,
    Measure.map_map measurable_swap (W.measurable_treeProfile.prodMap W.measurable_treeProfile),
    ← hmap, ← Measure.map_map (W.measurable_treeProfile.prodMap W.measurable_treeProfile)
      measurable_swap, hρ_swap]

end WeightedPairMeasure

end TauCeti.DenseGraphLimits

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

section WeightedPairMeasureInt

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem setIntegral_weightedPairMeasure (W : Graphon Ω μ)
    {S : Set ((RootedTree → I) × (RootedTree → I))} (hS : MeasurableSet S)
    {f : (RootedTree → I) × (RootedTree → I) → ℝ} (hf : Measurable f) :
    ∫ q in S, f q ∂W.weightedPairMeasure =
      ∫ p in Prod.map W.treeProfile W.treeProfile ⁻¹' S,
        W p.1 p.2 * f (W.treeProfile p.1, W.treeProfile p.2) ∂(μ.prod μ) := by
  let wDens : Ω × Ω → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (W p.1 p.2)
  have hwDens_meas : Measurable wDens := W.measurable.ennreal_ofReal
  have hΦ : Measurable (Prod.map W.treeProfile W.treeProfile) :=
    W.measurable_treeProfile.prodMap W.measurable_treeProfile
  rw [Graphon.weightedPairMeasure_def,
    setIntegral_map hS hf.aestronglyMeasurable hΦ.aemeasurable]
  change ∫ p in Prod.map W.treeProfile W.treeProfile ⁻¹' S,
      f (Prod.map W.treeProfile W.treeProfile p) ∂(μ.prod μ).withDensity wDens = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hwDens_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ (hΦ hS)]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [wDens, smul_eq_mul, ENNReal.toReal_ofReal (W.nonneg p.1 p.2)]
  rfl

private theorem integral_weightedPairMeasure (W : Graphon Ω μ)
    {f : (RootedTree → I) × (RootedTree → I) → ℝ} (hf : Measurable f) :
    ∫ q, f q ∂W.weightedPairMeasure =
      ∫ p : Ω × Ω, W p.1 p.2 * f (W.treeProfile p.1, W.treeProfile p.2) ∂(μ.prod μ) := by
  rw [← setIntegral_univ, setIntegral_weightedPairMeasure W MeasurableSet.univ hf,
    Set.preimage_univ, setIntegral_univ]

end WeightedPairMeasureInt

section WeightedPairMeasureEq

open BoundedContinuousFunction

private def fstCoordBCF (T : RootedTree) : ((RootedTree → I) × (RootedTree → I)) →ᵇ ℝ :=
  mkOfBound ⟨fun q ↦ (q.1 T : ℝ),
    continuous_subtypeVal.comp ((continuous_apply T).comp continuous_fst)⟩ 1 fun q₁ q₂ ↦
    Real.dist_le_of_mem_Icc_01 (q₁.1 T).property (q₂.1 T).property

private def sndCoordBCF (T : RootedTree) : ((RootedTree → I) × (RootedTree → I)) →ᵇ ℝ :=
  mkOfBound ⟨fun q ↦ (q.2 T : ℝ),
    continuous_subtypeVal.comp ((continuous_apply T).comp continuous_snd)⟩ 1 fun q₁ q₂ ↦
    Real.dist_le_of_mem_Icc_01 (q₁.2 T).property (q₂.2 T).property

private theorem fstCoordBCF_apply (T : RootedTree) (q : (RootedTree → I) × (RootedTree → I)) :
    fstCoordBCF T q = (q.1 T : ℝ) := by rfl

private theorem sndCoordBCF_apply (T : RootedTree) (q : (RootedTree → I) × (RootedTree → I)) :
    sndCoordBCF T q = (q.2 T : ℝ) := by rfl

private theorem measurable_listProd_fst_snd (ts₁ ts₂ : List RootedTree) :
    Measurable fun q : (RootedTree → I) × (RootedTree → I) ↦
      (ts₁.map fun T ↦ (q.1 T : ℝ)).prod * (ts₂.map fun T ↦ (q.2 T : ℝ)).prod := by
  have h1 : Measurable fun φ : RootedTree → I ↦ (ts₁.map fun T ↦ (φ T : ℝ)).prod := by
    induction ts₁ with
    | nil => simp [measurable_const]
    | cons T ts ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (continuous_subtypeVal.comp (continuous_apply T)).measurable.mul ih
  have h2 : Measurable fun φ : RootedTree → I ↦ (ts₂.map fun T ↦ (φ T : ℝ)).prod := by
    induction ts₂ with
    | nil => simp [measurable_const]
    | cons T ts ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (continuous_subtypeVal.comp (continuous_apply T)).measurable.mul ih
  exact (h1.comp measurable_fst).mul (h2.comp measurable_snd)

private theorem integral_listProd_weightedPairMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : Graphon Ω μ) (ts₁ ts₂ : List RootedTree) :
    ∫ q, (ts₁.map fun T ↦ (q.1 T : ℝ)).prod * (ts₂.map fun T ↦ (q.2 T : ℝ)).prod
        ∂W.weightedPairMeasure =
      homDensity (RootedTree.node ((RootedTree.merge ts₂) ::
        (ts₁.flatMap RootedTree.children))).toGraph W := by
  rw [integral_weightedPairMeasure W (measurable_listProd_fst_snd ts₁ ts₂)]
  have hcongr : (fun p : Ω × Ω ↦ W p.1 p.2 *
      ((ts₁.map fun T ↦ (W.treeProfile p.1 T : ℝ)).prod *
        (ts₂.map fun T ↦ (W.treeProfile p.2 T : ℝ)).prod)) =
      fun p : Ω × Ω ↦ (RootedTree.node (ts₁.flatMap RootedTree.children)).treeDensity W p.1 *
        W p.1 p.2 * (RootedTree.node (ts₂.flatMap RootedTree.children)).treeDensity W p.2 := by
    funext p
    have hm₁ : (ts₁.map fun T ↦ (W.treeProfile p.1 T : ℝ)).prod =
        (RootedTree.node (ts₁.flatMap RootedTree.children)).treeDensity W p.1 := by
      simp_rw [Graphon.treeProfile_apply]
      rw [← RootedTree.treeDensity_merge, RootedTree.merge_def]
    have hm₂ : (ts₂.map fun T ↦ (W.treeProfile p.2 T : ℝ)).prod =
        (RootedTree.node (ts₂.flatMap RootedTree.children)).treeDensity W p.2 := by
      simp_rw [Graphon.treeProfile_apply]
      rw [← RootedTree.treeDensity_merge, RootedTree.merge_def]
    rw [hm₁, hm₂]
    ring
  rw [hcongr, RootedTree.integral_prod_treeDensity_mul_eq_homDensity, ← RootedTree.merge_def]

/-- **Invariance of weighted pair measures under fractional isomorphism.** If `U` and `W` are
fractionally isomorphic graphons, then they induce the exact same weighted pair measure on
`(RootedTree → I) × (RootedTree → I)`. -/
theorem weightedPairMeasure_eq_of_areFractionallyIsomorphic
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : AreFractionallyIsomorphic U W) :
    U.weightedPairMeasure = W.weightedPairMeasure := by
  let S : Submonoid (((RootedTree → I) × (RootedTree → I)) →ᵇ ℝ) :=
    Submonoid.closure (Set.range fstCoordBCF ∪ Set.range sndCoordBCF)
  refine TauCeti.MeasureTheory.ext_of_forall_mem_submonoid_integral_eq_of_polish (S := S) ?_ ?_
  · intro q₁ q₂ hne
    by_cases h1 : q₁.1 = q₂.1
    · have h2 : q₁.2 ≠ q₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      obtain ⟨T, hT⟩ := Function.ne_iff.mp h2
      refine ⟨sndCoordBCF T, Submonoid.subset_closure (Or.inr ⟨T, rfl⟩), ?_⟩
      simpa [sndCoordBCF_apply] using Subtype.coe_injective.ne hT
    · obtain ⟨T, hT⟩ := Function.ne_iff.mp h1
      refine ⟨fstCoordBCF T, Submonoid.subset_closure (Or.inl ⟨T, rfl⟩), ?_⟩
      simpa [fstCoordBCF_apply] using Subtype.coe_injective.ne hT
  · intro g hg
    have hrep : ∃ ts₁ ts₂ : List RootedTree, ∀ q,
        g q = (ts₁.map fun T ↦ (q.1 T : ℝ)).prod * (ts₂.map fun T ↦ (q.2 T : ℝ)).prod := by
      induction hg using Submonoid.closure_induction with
      | mem f hf =>
        rcases hf with ⟨T, rfl⟩ | ⟨T, rfl⟩
        · exact ⟨[T], [], fun q ↦ by simp [fstCoordBCF_apply]⟩
        · exact ⟨[], [T], fun q ↦ by simp [sndCoordBCF_apply]⟩
      | one => exact ⟨[], [], fun _ ↦ by simp⟩
      | mul a b _ _ ha hb =>
        obtain ⟨ts₁, ts₂, hab⟩ := ha
        obtain ⟨ts₁', ts₂', hbb⟩ := hb
        refine ⟨ts₁ ++ ts₁', ts₂ ++ ts₂', fun q ↦ ?_⟩
        simp only [FunLike.coe_mul, Pi.mul_apply, hab q, hbb q, List.map_append,
          List.prod_append]
        ring
    obtain ⟨ts₁, ts₂, hts⟩ := hrep
    simp_rw [hts, integral_listProd_weightedPairMeasure]
    exact h.homDensity_toGraph_eq _

end WeightedPairMeasureEq

end DenseGraphLimits

namespace TauCeti.DenseGraphLimits

open _root_.DenseGraphLimits

section QuotientGraphonDefs

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- The **tree-profile quotient graphon** of `U`, obtained by symmetrizing and clamping the
Radon–Nikodym derivative of `U.weightedPairMeasure` with respect to
`U.treeProfileLaw.prod U.treeProfileLaw`. -/
def Graphon.quotientGraphon (U : Graphon Ω₁ μ₁) : Graphon (RootedTree → I) U.treeProfileLaw :=
  Graphon.clampSymm U.treeProfileLaw
    (fun a b ↦
      (U.weightedPairMeasure.rnDeriv (U.treeProfileLaw.prod U.treeProfileLaw) (a, b)).toReal)
    ((Measure.measurable_rnDeriv U.weightedPairMeasure
      (U.treeProfileLaw.prod U.treeProfileLaw)).ennreal_toReal)

/-- Definitional unfolding of `Graphon.quotientGraphon`. -/
theorem Graphon.quotientGraphon_def (U : Graphon Ω₁ μ₁) :
    U.quotientGraphon = Graphon.clampSymm U.treeProfileLaw
      (fun a b ↦
        (U.weightedPairMeasure.rnDeriv (U.treeProfileLaw.prod U.treeProfileLaw) (a, b)).toReal)
      ((Measure.measurable_rnDeriv U.weightedPairMeasure
        (U.treeProfileLaw.prod U.treeProfileLaw)).ennreal_toReal) := by rfl

/-- Almost everywhere with respect to `U.treeProfileLaw.prod U.treeProfileLaw`, the quotient graphon
agrees with the Radon–Nikodym derivative of `U.weightedPairMeasure`. -/
theorem Graphon.quotientGraphon_ae_eq_rnDeriv (U : Graphon Ω₁ μ₁) :
    (fun p : (RootedTree → I) × (RootedTree → I) ↦ U.quotientGraphon p.1 p.2) =ᵐ[
        U.treeProfileLaw.prod U.treeProfileLaw]
      fun p ↦
        (U.weightedPairMeasure.rnDeriv (U.treeProfileLaw.prod U.treeProfileLaw) p).toReal := by
  let ρ := U.weightedPairMeasure
  let π := U.treeProfileLaw.prod U.treeProfileLaw
  let g : (RootedTree → I) × (RootedTree → I) → ℝ := fun p ↦ (ρ.rnDeriv π p).toReal
  let f : (RootedTree → I) → (RootedTree → I) → ℝ := fun a b ↦ g (a, b)
  have hf_meas : Measurable (Function.uncurry f) :=
    (Measure.measurable_rnDeriv ρ π).ennreal_toReal
  have hg_meas : Measurable g := hf_meas
  have hf_int : Integrable g π := by
    have h := Measure.integrableOn_toReal_rnDeriv (μ := ρ) (ν := π) (s := Set.univ)
      (measure_ne_top ρ Set.univ)
    simpa [g, integrableOn_univ] using h
  have hac : ρ ≪ π := Measure.absolutelyContinuous_of_le U.weightedPairMeasure_le_prod
  have hle_one : g ≤ᵐ[π] 1 := by
    refine ae_le_of_forall_setIntegral_le hf_int (integrable_const 1) fun s hs _ ↦ ?_
    change ∫ p in s, (ρ.rnDeriv π p).toReal ∂π ≤ ∫ _ in s, (1 : ℝ) ∂π
    rw [Measure.setIntegral_toReal_rnDeriv' hac hs, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top π s) (U.weightedPairMeasure_le_prod s)
  have hsymm_ae : g =ᵐ[π] (g ∘ Prod.swap) := by
    have hf_swap_int : Integrable (g ∘ Prod.swap) π := hf_int.swap
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hf_int hf_swap_int fun s hs _ ↦ ?_
    have heq1 : ∫ p in s, g p ∂π = ρ.real s := Measure.setIntegral_toReal_rnDeriv' hac hs
    have heq2 : ∫ p in s, (g ∘ Prod.swap) p ∂π = ρ.real (Prod.swap ⁻¹' s) := by
      have hs_swap : MeasurableSet (Prod.swap ⁻¹' s) := measurable_swap hs
      have hset : ∫ p in s, (g ∘ Prod.swap) p ∂π = ∫ q in Prod.swap ⁻¹' s, g q ∂π := by
        have hcomp : ∫ p in s, g (Prod.swap p) ∂π =
            ∫ p in Prod.swap ⁻¹' (Prod.swap ⁻¹' s), g (Prod.swap p) ∂π := by
          simp [Set.preimage_preimage]
        change ∫ p in s, g (Prod.swap p) ∂π = _
        rw [hcomp, ← setIntegral_map hs_swap hg_meas.aestronglyMeasurable
          measurable_swap.aemeasurable, Measure.prod_swap]
      rw [hset]
      exact Measure.setIntegral_toReal_rnDeriv' hac hs_swap
    have hρ_swap : ρ.real (Prod.swap ⁻¹' s) = ρ.real s := by
      rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_swap hs,
        show Measure.map Prod.swap ρ = ρ from U.weightedPairMeasure_swap]
    rw [heq1, heq2, hρ_swap]
  filter_upwards [hle_one, hsymm_ae] with p hp_le hp_symm
  have hmem : f p.1 p.2 ∈ Set.Icc (0 : ℝ) 1 := ⟨ENNReal.toReal_nonneg, hp_le⟩
  have hp_symm' : f p.1 p.2 = f p.2 p.1 := by
    change (ρ.rnDeriv π p).toReal = (ρ.rnDeriv π p.swap).toReal
    exact hp_symm
  rw [Graphon.quotientGraphon_def]
  exact Graphon.clampSymm_apply_of_symm_of_mem U.treeProfileLaw f hf_meas hp_symm' hmem

end QuotientGraphonDefs

end TauCeti.DenseGraphLimits

namespace DenseGraphLimits

open TauCeti.DenseGraphLimits

section QuotientGraphon

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

private theorem setIntegral_quotientGraphon_mul_eq (U : Graphon Ω₁ μ₁)
    {S : Set ((RootedTree → I) × (RootedTree → I))} (hS : MeasurableSet S)
    {f : (RootedTree → I) × (RootedTree → I) → ℝ} (hf : Measurable f) :
    ∫ q in S, U.quotientGraphon q.1 q.2 * f q ∂(U.treeProfileLaw.prod U.treeProfileLaw) =
      ∫ p in Prod.map U.treeProfile U.treeProfile ⁻¹' S,
        U p.1 p.2 * f (U.treeProfile p.1, U.treeProfile p.2) ∂(μ₁.prod μ₁) := by
  let ρ := U.weightedPairMeasure
  let π := U.treeProfileLaw.prod U.treeProfileLaw
  have hac : ρ ≪ π := Measure.absolutelyContinuous_of_le U.weightedPairMeasure_le_prod
  have hquot : (fun q ↦ U.quotientGraphon q.1 q.2 * f q) =ᵐ[π.restrict S]
      fun q ↦ (ρ.rnDeriv π q).toReal * f q := by
    refine ae_restrict_of_ae ?_
    filter_upwards [U.quotientGraphon_ae_eq_rnDeriv] with q hq
    rw [hq]
  rw [integral_congr_ae hquot]
  have hdens : ∫ q in S, (ρ.rnDeriv π q).toReal * f q ∂π =
      ∫ q in S, f q ∂(π.withDensity (ρ.rnDeriv π)) := by
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (Measure.measurable_rnDeriv ρ π)
      (ae_restrict_of_ae (Measure.rnDeriv_lt_top ρ π)) f hS]
    rfl
  rw [hdens, Measure.withDensity_rnDeriv_eq ρ π hac]
  exact setIntegral_weightedPairMeasure U hS hf

/-- **Rectangle-integral correspondence on the left.** Every measurable rectangle integral of
`U.quotientGraphon` equals the integral of `U` over the pulled-back rectangle in `Ω₁ × Ω₁`. -/
theorem rectIntegral_quotientGraphon_eq (U : Graphon Ω₁ μ₁)
    {A B : Set (RootedTree → I)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    U.quotientGraphon.toSymmKernel.rectIntegral U.treeProfileLaw A B =
      ∫ p in (U.treeProfile ⁻¹' A) ×ˢ (U.treeProfile ⁻¹' B), U p.1 p.2 ∂(μ₁.prod μ₁) := by
  rw [SymmKernel.rectIntegral_def]
  have h1 : (fun p : (RootedTree → I) × (RootedTree → I) ↦
      (U.quotientGraphon.toSymmKernel p.1 p.2)) =
      fun q ↦ U.quotientGraphon q.1 q.2 * (1 : ℝ) := by
    funext q
    simp [Graphon.coe_toSymmKernel]
  have hpre : Prod.map U.treeProfile U.treeProfile ⁻¹' (A ×ˢ B) =
      (U.treeProfile ⁻¹' A) ×ˢ (U.treeProfile ⁻¹' B) := rfl
  rw [h1, setIntegral_quotientGraphon_mul_eq U (hA.prod hB) (measurable_const (a := (1 : ℝ))),
    hpre]
  simp only [mul_one]

/-- **Rectangle-integral correspondence for fractionally isomorphic graphons.** If `U` and `W`
are fractionally isomorphic, then every measurable rectangle integral of `U.quotientGraphon` also
equals the integral of `W` over the pulled-back rectangle in `Ω₂ × Ω₂`. -/
theorem rectIntegral_quotientGraphon_eq_right {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂}
    (h : AreFractionallyIsomorphic U W) {A B : Set (RootedTree → I)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    U.quotientGraphon.toSymmKernel.rectIntegral U.treeProfileLaw A B =
      ∫ p in (W.treeProfile ⁻¹' A) ×ˢ (W.treeProfile ⁻¹' B), W p.1 p.2 ∂(μ₂.prod μ₂) := by
  rw [SymmKernel.rectIntegral_def]
  have h1 : (fun q : (RootedTree → I) × (RootedTree → I) ↦
      (U.quotientGraphon.toSymmKernel q.1 q.2)) =
      fun q ↦ U.quotientGraphon q.1 q.2 * (1 : ℝ) := by
    funext q
    simp [Graphon.coe_toSymmKernel]
  have hpreU : Prod.map U.treeProfile U.treeProfile ⁻¹' (A ×ˢ B) =
      (U.treeProfile ⁻¹' A) ×ˢ (U.treeProfile ⁻¹' B) := rfl
  have hpreW : Prod.map W.treeProfile W.treeProfile ⁻¹' (A ×ˢ B) =
      (W.treeProfile ⁻¹' A) ×ˢ (W.treeProfile ⁻¹' B) := rfl
  have hU := setIntegral_quotientGraphon_mul_eq U (hA.prod hB) (measurable_const (a := (1 : ℝ)))
  rw [hpreU] at hU
  have hU' : ∫ q in A ×ˢ B, (1 : ℝ) ∂U.weightedPairMeasure =
      ∫ p in (U.treeProfile ⁻¹' A) ×ˢ (U.treeProfile ⁻¹' B), U p.1 p.2 ∂(μ₁.prod μ₁) := by
    have ht := setIntegral_weightedPairMeasure U (hA.prod hB) (measurable_const (a := (1 : ℝ)))
    rw [hpreU] at ht
    simpa only [mul_one] using ht
  have hW : ∫ q in A ×ˢ B, (1 : ℝ) ∂W.weightedPairMeasure =
      ∫ p in (W.treeProfile ⁻¹' A) ×ˢ (W.treeProfile ⁻¹' B), W p.1 p.2 ∂(μ₂.prod μ₂) := by
    have ht := setIntegral_weightedPairMeasure W (hA.prod hB) (measurable_const (a := (1 : ℝ)))
    rw [hpreW] at ht
    simpa only [mul_one] using ht
  rw [h1]
  calc
    ∫ q in A ×ˢ B, U.quotientGraphon q.1 q.2 * (1 : ℝ) ∂(U.treeProfileLaw.prod U.treeProfileLaw)
        = ∫ p in (U.treeProfile ⁻¹' A) ×ˢ (U.treeProfile ⁻¹' B), U p.1 p.2 ∂(μ₁.prod μ₁) := by
          simpa only [mul_one] using hU
    _ = ∫ q in A ×ˢ B, (1 : ℝ) ∂U.weightedPairMeasure := hU'.symm
    _ = ∫ q in A ×ˢ B, (1 : ℝ) ∂W.weightedPairMeasure := by
          rw [weightedPairMeasure_eq_of_areFractionallyIsomorphic h]
    _ = ∫ p in (W.treeProfile ⁻¹' A) ×ˢ (W.treeProfile ⁻¹' B), W p.1 p.2 ∂(μ₂.prod μ₂) := hW

end QuotientGraphon

/-! ### Tree-Polynomial $L^1$ Degree Approximation -/

section TreePolynomials

/-- Syntactic polynomials in the rooted-tree evaluation coordinates on `RootedTree → I`,
represented as finite linear combinations of finite lists of rooted trees. -/
abbrev TreePoly : Type := List (ℝ × List RootedTree)

namespace TreePoly

/-- Algebra evaluation of a tree polynomial `p` at a tree profile `φ : RootedTree → I`. -/
def evalAlg (p : TreePoly) (φ : RootedTree → I) : ℝ :=
  (p.map fun (c, ts) ↦ c * (ts.map fun T ↦ (φ T : ℝ)).prod).sum

/-- Definitional unfolding of `TreePoly.evalAlg`. -/
theorem evalAlg_def (p : TreePoly) (φ : RootedTree → I) :
    evalAlg p φ = (p.map fun (c, ts) ↦ c * (ts.map fun T ↦ (φ T : ℝ)).prod).sum := by rfl

@[simp]
theorem evalAlg_nil (φ : RootedTree → I) : evalAlg [] φ = 0 := by
  simp [evalAlg]

@[simp]
theorem evalAlg_cons (c : ℝ) (ts : List RootedTree) (p : TreePoly) (φ : RootedTree → I) :
    evalAlg ((c, ts) :: p) φ =
      c * (ts.map fun T ↦ (φ T : ℝ)).prod + evalAlg p φ := by
  simp [evalAlg]

/-- Evaluation of the parent-shifted tree polynomial `TreePoly.parentPoly p`, obtained by gluing
each monomial's trees under a fresh root. -/
def parentPoly (p : TreePoly) (φ : RootedTree → I) : ℝ :=
  (p.map fun (c, ts) ↦ c * (φ (RootedTree.node [RootedTree.merge ts]) : ℝ)).sum

/-- Definitional unfolding of `TreePoly.parentPoly`. -/
theorem parentPoly_def (p : TreePoly) (φ : RootedTree → I) :
    parentPoly p φ =
      (p.map fun (c, ts) ↦ c * (φ (RootedTree.node [RootedTree.merge ts]) : ℝ)).sum := by rfl

@[simp]
theorem parentPoly_nil (φ : RootedTree → I) : parentPoly [] φ = 0 := by
  simp [parentPoly]

@[simp]
theorem parentPoly_cons (c : ℝ) (ts : List RootedTree) (p : TreePoly) (φ : RootedTree → I) :
    parentPoly ((c, ts) :: p) φ =
      c * (φ (RootedTree.node [RootedTree.merge ts]) : ℝ) + parentPoly p φ := by
  simp [parentPoly]

private def coeffAbsSum (p : TreePoly) : ℝ :=
  (p.map fun x ↦ |x.1|).sum

private theorem coeffAbsSum_nil : coeffAbsSum [] = 0 := by
  simp [coeffAbsSum]

private theorem coeffAbsSum_cons (c : ℝ) (ts : List RootedTree) (p : TreePoly) :
    coeffAbsSum ((c, ts) :: p) = |c| + coeffAbsSum p := by
  simp [coeffAbsSum]

private theorem evalAlg_append (p q : TreePoly) (φ : RootedTree → I) :
    evalAlg (p ++ q) φ = evalAlg p φ + evalAlg q φ := by
  induction p with
  | nil => simp
  | cons x p ih =>
    rcases x with ⟨c, ts⟩
    simp [ih, add_assoc]

private def singleMul (c₁ : ℝ) (ts₁ : List RootedTree) (q : TreePoly) : TreePoly :=
  q.map fun (c₂, ts₂) ↦ (c₁ * c₂, ts₁ ++ ts₂)

private def mul (p q : TreePoly) : TreePoly :=
  match p with
  | [] => []
  | (c, ts) :: p' => singleMul c ts q ++ mul p' q

private theorem evalAlg_singleMul (c₁ : ℝ) (ts₁ : List RootedTree) (q : TreePoly)
    (φ : RootedTree → I) :
    evalAlg (singleMul c₁ ts₁ q) φ =
      (c₁ * (ts₁.map fun T ↦ (φ T : ℝ)).prod) * evalAlg q φ := by
  induction q with
  | nil => simp [singleMul]
  | cons x q ih =>
    rcases x with ⟨c₂, ts₂⟩
    simp only [singleMul, List.map_cons, evalAlg_cons, List.map_append, List.prod_append] at ih ⊢
    rw [ih]
    ring

private theorem evalAlg_mul (p q : TreePoly) (φ : RootedTree → I) :
    evalAlg (mul p q) φ = evalAlg p φ * evalAlg q φ := by
  induction p with
  | nil => simp [mul]
  | cons x p ih =>
    rcases x with ⟨c, ts⟩
    simp only [mul, evalAlg_append, evalAlg_singleMul, evalAlg_cons, ih]
    ring

private theorem abs_evalAlg_le (p : TreePoly) (φ : RootedTree → I) :
    |evalAlg p φ| ≤ coeffAbsSum p := by
  induction p with
  | nil => simp [coeffAbsSum_nil]
  | cons x p ih =>
    rcases x with ⟨c, ts⟩
    have hprod : |(ts.map fun T ↦ (φ T : ℝ)).prod| ≤ 1 := by
      induction ts with
      | nil => simp
      | cons T ts' ihts =>
        simp only [List.map_cons, List.prod_cons, abs_mul]
        have hT : |(φ T : ℝ)| ≤ 1 := by
          rw [abs_of_nonneg (φ T).property.1]
          exact (φ T).property.2
        exact (mul_le_of_le_one_left (abs_nonneg _) hT).trans ihts
    rw [evalAlg_cons, coeffAbsSum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c) hprod

private theorem abs_parentPoly_le (p : TreePoly) (φ : RootedTree → I) :
    |parentPoly p φ| ≤ coeffAbsSum p := by
  induction p with
  | nil => simp [coeffAbsSum_nil]
  | cons x p ih =>
    rcases x with ⟨c, ts⟩
    rw [parentPoly_cons, coeffAbsSum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, abs_of_nonneg (φ (RootedTree.node [RootedTree.merge ts])).property.1]
    exact mul_le_of_le_one_right (abs_nonneg c)
      (φ (RootedTree.node [RootedTree.merge ts])).property.2

/-- Every tree polynomial `TreePoly.evalAlg p` is continuous on `RootedTree → I`. -/
theorem continuous_evalAlg (p : TreePoly) : Continuous (evalAlg p) := by
  induction p with
  | nil =>
    have hfun : evalAlg [] = fun _ ↦ 0 := funext evalAlg_nil
    rw [hfun]
    exact continuous_const
  | cons x p ih =>
    rcases x with ⟨c, ts⟩
    have hprod : Continuous fun φ : RootedTree → I ↦ (ts.map fun T ↦ (φ T : ℝ)).prod := by
      induction ts with
      | nil => simp [continuous_const]
      | cons T ts' ihts =>
        simp only [List.map_cons, List.prod_cons]
        exact (continuous_subtypeVal.comp (continuous_apply T)).mul ihts
    have hfun : evalAlg ((c, ts) :: p) =
        fun φ ↦ c * (ts.map fun T ↦ (φ T : ℝ)).prod + evalAlg p φ :=
      funext (evalAlg_cons c ts p)
    rw [hfun]
    exact (continuous_const.mul hprod).add ih

/-- Every parent-shifted tree polynomial `TreePoly.parentPoly p` is continuous on
`RootedTree → I`. -/
theorem continuous_parentPoly (p : TreePoly) : Continuous (parentPoly p) := by
  induction p with
  | nil =>
    have hfun : parentPoly [] = fun _ ↦ 0 := funext parentPoly_nil
    rw [hfun]
    exact continuous_const
  | cons x p ih =>
    rcases x with ⟨c, ts⟩
    have hfun : parentPoly ((c, ts) :: p) =
        fun φ ↦ c * (φ (RootedTree.node [RootedTree.merge ts]) : ℝ) + parentPoly p φ :=
      funext (parentPoly_cons c ts p)
    rw [hfun]
    have hc : Continuous fun φ : RootedTree → I ↦
        (φ (RootedTree.node [RootedTree.merge ts]) : ℝ) :=
      continuous_subtypeVal.comp (continuous_apply (RootedTree.node [RootedTree.merge ts]))
    exact (continuous_const.mul hc).add ih

/-- Every tree polynomial `TreePoly.evalAlg p` is measurable on `RootedTree → I`. -/
theorem measurable_evalAlg (p : TreePoly) : Measurable (evalAlg p) :=
  (continuous_evalAlg p).measurable

/-- Every parent-shifted tree polynomial `TreePoly.parentPoly p` is measurable on
`RootedTree → I`. -/
theorem measurable_parentPoly (p : TreePoly) : Measurable (parentPoly p) :=
  (continuous_parentPoly p).measurable

end TreePoly

end TreePolynomials

section PolyApprox

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_bounded_measurable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hbdd : ∀ x, |f x| ≤ C) :
    Integrable f ν := by
  refine (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hbdd x

private theorem integrable_abs_sub {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f g : α → ℝ} (hf : Measurable f) {Cf : ℝ} (hf_bdd : ∀ x, |f x| ≤ Cf)
    (hg : Measurable g) {Cg : ℝ} (hg_bdd : ∀ x, |g x| ≤ Cg) :
    Integrable (fun x ↦ |f x - g x|) ν :=
  integrable_bounded_measurable (continuous_abs.measurable.comp (hf.sub hg)) (C := Cf + Cg)
    fun x ↦ by
      rw [abs_abs]
      exact (abs_sub (f x) (g x)).trans (add_le_add (hf_bdd x) (hg_bdd x))

private theorem setIntegral_graphon_eq {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] (V : Graphon Ω' ν) {S : Set Ω'}
    (hS : MeasurableSet S) (x : Ω') :
    ∫ y in S, V x y ∂ν = ∫ y, V x y * S.indicator (fun _ ↦ (1 : ℝ)) y ∂ν := by
  rw [← integral_indicator hS]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ S <;> simp [hy]

private theorem measurable_setIntegral_graphon {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] (V : Graphon Ω' ν) {S : Set Ω'}
    (hS : MeasurableSet S) :
    Measurable fun x ↦ ∫ y in S, V x y ∂ν := by
  have hpart : (fun x ↦ ∫ y in S, V x y ∂ν) =
      V.toSymmKernel.partialIntegral ν (S.indicator fun _ ↦ (1 : ℝ)) := by
    funext x
    rw [SymmKernel.partialIntegral_def, setIntegral_graphon_eq V hS x]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp [Graphon.coe_toSymmKernel, mul_comm]
  rw [hpart]
  exact V.toSymmKernel.measurable_partialIntegral ν (measurable_const.indicator hS)

private theorem abs_setIntegral_graphon_le_one {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] (V : Graphon Ω' ν) {S : Set Ω'} (hS : MeasurableSet S) (x : Ω') :
    |∫ y in S, V x y ∂ν| ≤ 1 := by
  have hint : Integrable (fun y ↦ V x y) ν :=
    integrable_bounded_measurable (V.measurable.comp measurable_prodMk_left) (C := 1) fun y ↦ by
      rw [abs_of_nonneg (V.nonneg x y)]
      exact V.le_one x y
  have h0 : 0 ≤ ∫ y in S, V x y ∂ν := setIntegral_nonneg hS fun y _ ↦ V.nonneg x y
  have h1 : ∫ y in S, V x y ∂ν ≤ 1 :=
    (setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top ν _)) hS
      fun y _ ↦ V.le_one x y).trans (by simp [measureReal_le_one])
  rw [abs_of_nonneg h0]
  exact h1

/-- **Pointwise tree-polynomial integral identity.** Integrating `W x y` against
`TreePoly.evalAlg p` along `W.treeProfile` evaluates `TreePoly.parentPoly p` at
`W.treeProfile x`. -/
theorem integral_mul_evalAlg_treeProfile (W : Graphon Ω μ) (p : TreePoly) (x : Ω) :
    ∫ y, W x y * TreePoly.evalAlg p (W.treeProfile y) ∂μ =
      TreePoly.parentPoly p (W.treeProfile x) := by
  induction p with
  | nil => simp
  | cons term p ih =>
    rcases term with ⟨c, ts⟩
    have hmerge : ∀ y, (ts.map fun T ↦ (W.treeProfile y T : ℝ)).prod =
        (RootedTree.merge ts).treeDensity W y := fun y ↦ by
      simp_rw [Graphon.treeProfile_apply]
      exact (RootedTree.treeDensity_merge ts W y).symm
    have hfun : (fun y ↦ W x y * TreePoly.evalAlg ((c, ts) :: p) (W.treeProfile y)) =
        fun y ↦ c * (W x y * (RootedTree.merge ts).treeDensity W y) +
          W x y * TreePoly.evalAlg p (W.treeProfile y) := by
      funext y
      rw [TreePoly.evalAlg_cons, hmerge y]
      ring
    have hm1 : Measurable fun y ↦ c * (W x y * (RootedTree.merge ts).treeDensity W y) :=
      measurable_const.mul ((W.measurable.comp measurable_prodMk_left).mul
        ((RootedTree.merge ts).measurable_treeDensity W))
    have hint1 : Integrable (fun y ↦ c * (W x y * (RootedTree.merge ts).treeDensity W y)) μ := by
      refine integrable_bounded_measurable hm1 (C := |c|) fun y ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (W.nonneg x y),
        abs_of_nonneg ((RootedTree.merge ts).treeDensity_nonneg W y)]
      exact mul_le_of_le_one_right (abs_nonneg c)
        ((mul_le_of_le_one_left ((RootedTree.merge ts).treeDensity_nonneg W y)
          (W.le_one x y)).trans ((RootedTree.merge ts).treeDensity_le_one W y))
    have hm2 : Measurable fun y ↦ W x y * TreePoly.evalAlg p (W.treeProfile y) :=
      (W.measurable.comp measurable_prodMk_left).mul
        ((TreePoly.measurable_evalAlg p).comp W.measurable_treeProfile)
    have hint2 : Integrable (fun y ↦ W x y * TreePoly.evalAlg p (W.treeProfile y)) μ := by
      refine integrable_bounded_measurable hm2 (C := TreePoly.coeffAbsSum p) fun y ↦ ?_
      rw [abs_mul, abs_of_nonneg (W.nonneg x y)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (W.le_one x y)).trans
        (TreePoly.abs_evalAlg_le p (W.treeProfile y))
    have hstep : ∫ y, W x y * (RootedTree.merge ts).treeDensity W y ∂μ =
        (W.treeProfile x (RootedTree.node [RootedTree.merge ts]) : ℝ) := by
      rw [Graphon.treeProfile_apply, RootedTree.treeDensity_cons, RootedTree.treeDensity_leaf,
        mul_one]
    rw [hfun, integral_add hint1 hint2, integral_const_mul, hstep, ih, TreePoly.parentPoly_cons]

/-- **Tree-polynomial `L¹` indicator approximation.** For any measurable set `B ⊆ RootedTree → I`,
any Borel probability measure `ν` on `RootedTree → I`, and any `0 < η`, there exists a tree
polynomial `p : TreePoly` approximating `B.indicator 1` within `η` in `L¹(ν)`. -/
theorem exists_treePoly_integral_sub_le {B : Set (RootedTree → I)} (hB : MeasurableSet B)
    (ν : Measure (RootedTree → I)) [IsProbabilityMeasure ν] {η : ℝ} (hη : 0 < η) :
    ∃ p : TreePoly, ∫ φ, |B.indicator (fun _ ↦ (1 : ℝ)) φ - TreePoly.evalAlg p φ| ∂ν ≤ η := by
  let f : (RootedTree → I) → ℝ := B.indicator (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator hB
  have hfbdd : ∀ φ, |f φ| ≤ 1 := fun φ ↦ by by_cases hφ : φ ∈ B <;> simp [f, hφ]
  have hf_int : Integrable f ν := integrable_bounded_measurable hf_meas hfbdd
  obtain ⟨g, hg_int, _⟩ := hf_int.exists_boundedContinuous_integral_sub_le (half_pos hη)
  let evalCont : TreePoly → C(RootedTree → I, ℝ) :=
    fun p ↦ ⟨TreePoly.evalAlg p, TreePoly.continuous_evalAlg p⟩
  let A : Subalgebra ℝ C(RootedTree → I, ℝ) :=
    { carrier := Set.range evalCont
      mul_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨TreePoly.mul p q, ContinuousMap.ext (TreePoly.evalAlg_mul p q)⟩
      one_mem' := ⟨[(1, [])], ContinuousMap.ext fun φ ↦ by simp [evalCont]⟩
      add_mem' := by
        rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
        exact ⟨p ++ q, ContinuousMap.ext (TreePoly.evalAlg_append p q)⟩
      zero_mem' := ⟨[], ContinuousMap.ext fun φ ↦ by simp [evalCont]⟩
      algebraMap_mem' := fun r ↦ ⟨[(r, [])], ContinuousMap.ext fun φ ↦ by simp [evalCont]⟩ }
  have hsep : A.SeparatesPoints := by
    intro φ₁ φ₂ hne
    obtain ⟨T, hT⟩ := Function.ne_iff.mp hne
    refine ⟨evalCont [(1, [T])], ⟨evalCont [(1, [T])], ⟨[(1, [T])], rfl⟩, rfl⟩, ?_⟩
    simpa [evalCont] using Subtype.coe_injective.ne hT
  obtain ⟨⟨_, ⟨p, rfl⟩⟩, hp_norm⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep
      g.toContinuousMap (η / 2) (half_pos hη)
  have hp_pt : ∀ φ, |g φ - TreePoly.evalAlg p φ| ≤ η / 2 := fun φ ↦ by
    have h1 := ContinuousMap.norm_coe_le_norm (evalCont p - g.toContinuousMap) φ
    have h2 : |TreePoly.evalAlg p φ - g φ| ≤ η / 2 := by
      simpa [evalCont, Real.norm_eq_abs] using h1.trans hp_norm.le
    simpa [abs_sub_comm] using h2
  have hint_fg : Integrable (fun φ ↦ |f φ - g φ|) ν :=
    integrable_abs_sub hf_meas hfbdd g.continuous.measurable fun φ ↦
      (Real.norm_eq_abs (g φ)).symm ▸ g.norm_coe_le_norm φ
  have hint_fp : Integrable (fun φ ↦ |f φ - TreePoly.evalAlg p φ|) ν :=
    integrable_abs_sub hf_meas hfbdd (TreePoly.measurable_evalAlg p) (TreePoly.abs_evalAlg_le p)
  refine ⟨p, ?_⟩
  calc
    ∫ φ, |f φ - TreePoly.evalAlg p φ| ∂ν
        ≤ ∫ φ, (|f φ - g φ| + η / 2) ∂ν :=
          integral_mono hint_fp (hint_fg.add (integrable_const (η / 2))) fun φ ↦
            (abs_sub_le (f φ) (g φ) (TreePoly.evalAlg p φ)).trans (add_le_add le_rfl (hp_pt φ))
    _ = (∫ φ, |f φ - g φ| ∂ν) + ∫ _ : RootedTree → I, η / 2 ∂ν :=
          integral_add hint_fg (integrable_const (η / 2))
    _ ≤ η / 2 + η / 2 := by
          have hg' : ∫ φ, |f φ - g φ| ∂ν ≤ η / 2 := by simpa [Real.norm_eq_abs] using hg_int
          rw [show (∫ _ : RootedTree → I, η / 2 ∂ν) = η / 2 from by simp]
          exact add_le_add hg' le_rfl
    _ = η := add_halves η

private theorem abs_integral_mul_sub_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {k f g : α → ℝ} (hk_meas : Measurable k)
    (hk_mem : ∀ y, k y ∈ Icc (0 : ℝ) 1)
    (hf_meas : Measurable f) {Cf : ℝ} (hf_bdd : ∀ y, |f y| ≤ Cf)
    (hg_meas : Measurable g) {Cg : ℝ} (hg_bdd : ∀ y, |g y| ≤ Cg) :
    |(∫ y, k y * f y ∂ν) - (∫ y, k y * g y ∂ν)| ≤ ∫ y, |f y - g y| ∂ν := by
  have hkf : Integrable (fun y ↦ k y * f y) ν :=
    integrable_bounded_measurable (hk_meas.mul hf_meas) (C := Cf) fun y ↦ by
      rw [abs_mul, abs_of_nonneg (hk_mem y).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hk_mem y).2).trans (hf_bdd y)
  have hkg : Integrable (fun y ↦ k y * g y) ν :=
    integrable_bounded_measurable (hk_meas.mul hg_meas) (C := Cg) fun y ↦ by
      rw [abs_mul, abs_of_nonneg (hk_mem y).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hk_mem y).2).trans (hg_bdd y)
  have hsub : (∫ y, k y * f y ∂ν) - (∫ y, k y * g y ∂ν) = ∫ y, k y * (f y - g y) ∂ν := by
    rw [← integral_sub hkf hkg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    ring
  have habs_k : Integrable (fun y ↦ |k y * (f y - g y)|) ν :=
    integrable_bounded_measurable
      (continuous_abs.measurable.comp (hk_meas.mul (hf_meas.sub hg_meas))) (C := Cf + Cg)
      fun y ↦ by
        rw [abs_abs, abs_mul, abs_of_nonneg (hk_mem y).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hk_mem y).2).trans
          ((abs_sub (f y) (g y)).trans (add_le_add (hf_bdd y) (hg_bdd y)))
  have habs_fg : Integrable (fun y ↦ |f y - g y|) ν :=
    integrable_abs_sub hf_meas hf_bdd hg_meas hg_bdd
  rw [hsub]
  refine abs_integral_le_integral_abs.trans (integral_mono habs_k habs_fg fun y ↦ ?_)
  rw [abs_mul, abs_of_nonneg (hk_mem y).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hk_mem y).2

/-- **Pointwise degree-polynomial approximation bound.** For any graphon `W`, tree polynomial `p`,
and measurable `B ⊆ RootedTree → I`, the `B`-conditional degree error against
`TreePoly.parentPoly p` is uniformly bounded by the `L¹(W.treeProfileLaw)` error of
`TreePoly.evalAlg p` against `B.indicator 1`. -/
theorem abs_setIntegral_sub_parentPoly_le (W : Graphon Ω μ) (p : TreePoly)
    {B : Set (RootedTree → I)} (hB : MeasurableSet B) (x : Ω) :
    |(∫ y in W.treeProfile ⁻¹' B, W x y ∂μ) - TreePoly.parentPoly p (W.treeProfile x)| ≤
      ∫ φ, |B.indicator (fun _ ↦ (1 : ℝ)) φ - TreePoly.evalAlg p φ| ∂W.treeProfileLaw := by
  have hset : ∫ y in W.treeProfile ⁻¹' B, W x y ∂μ =
      ∫ y, W x y * B.indicator (fun _ ↦ (1 : ℝ)) (W.treeProfile y) ∂μ := by
    rw [setIntegral_graphon_eq W (W.measurable_treeProfile hB) x]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : W.treeProfile y ∈ B <;> simp [hy]
  have hmeas_ind : Measurable fun φ : RootedTree → I ↦ B.indicator (fun _ ↦ (1 : ℝ)) φ :=
    measurable_const.indicator hB
  have hbdd_ind : ∀ φ : RootedTree → I, |B.indicator (fun _ ↦ (1 : ℝ)) φ| ≤ 1 := fun φ ↦ by
    by_cases hφ : φ ∈ B <;> simp [hφ]
  have hbound : |(∫ y in W.treeProfile ⁻¹' B, W x y ∂μ) -
      TreePoly.parentPoly p (W.treeProfile x)| ≤
      ∫ y, |B.indicator (fun _ ↦ (1 : ℝ)) (W.treeProfile y) -
        TreePoly.evalAlg p (W.treeProfile y)| ∂μ := by
    rw [hset, ← integral_mul_evalAlg_treeProfile W p x]
    exact abs_integral_mul_sub_le (W.measurable.comp measurable_prodMk_left) (W.mem_Icc x)
      (hmeas_ind.comp W.measurable_treeProfile) (fun y ↦ hbdd_ind (W.treeProfile y))
      ((TreePoly.measurable_evalAlg p).comp W.measurable_treeProfile)
      (fun y ↦ TreePoly.abs_evalAlg_le p (W.treeProfile y))
  let diff : (RootedTree → I) → ℝ :=
    fun φ ↦ |B.indicator (fun _ ↦ (1 : ℝ)) φ - TreePoly.evalAlg p φ|
  have hdiff_meas : Measurable diff :=
    continuous_abs.measurable.comp (hmeas_ind.sub (TreePoly.measurable_evalAlg p))
  have hmap : ∫ y, diff (W.treeProfile y) ∂μ = ∫ φ, diff φ ∂W.treeProfileLaw := by
    rw [Graphon.treeProfileLaw_def,
      integral_map W.measurable_treeProfile.aemeasurable hdiff_meas.aestronglyMeasurable]
  exact hbound.trans_eq hmap

/-- **Integrated degree-polynomial approximation bound.** Integrating the pointwise bound
`abs_setIntegral_sub_parentPoly_le` over `μ` bounds the `L¹(μ)` conditional-degree error against
`TreePoly.parentPoly p ∘ W.treeProfile` by the `L¹(W.treeProfileLaw)` indicator approximation
error. -/
theorem integral_abs_setIntegral_sub_parentPoly_le (W : Graphon Ω μ) (p : TreePoly)
    {B : Set (RootedTree → I)} (hB : MeasurableSet B) :
    ∫ x, |(∫ y in W.treeProfile ⁻¹' B, W x y ∂μ) - TreePoly.parentPoly p (W.treeProfile x)| ∂μ ≤
      ∫ φ, |B.indicator (fun _ ↦ (1 : ℝ)) φ - TreePoly.evalAlg p φ| ∂W.treeProfileLaw := by
  let C := ∫ φ, |B.indicator (fun _ ↦ (1 : ℝ)) φ - TreePoly.evalAlg p φ| ∂W.treeProfileLaw
  have hint : Integrable (fun x ↦
      |(∫ y in W.treeProfile ⁻¹' B, W x y ∂μ) - TreePoly.parentPoly p (W.treeProfile x)|) μ :=
    integrable_abs_sub (measurable_setIntegral_graphon W (W.measurable_treeProfile hB))
      (abs_setIntegral_graphon_le_one W (W.measurable_treeProfile hB))
      ((TreePoly.measurable_parentPoly p).comp W.measurable_treeProfile)
      fun x ↦ TreePoly.abs_parentPoly_le p (W.treeProfile x)
  calc
    ∫ x, |(∫ y in W.treeProfile ⁻¹' B, W x y ∂μ) - TreePoly.parentPoly p (W.treeProfile x)| ∂μ
        ≤ ∫ _ : Ω, C ∂μ :=
          integral_mono hint (integrable_const C) fun x ↦
            abs_setIntegral_sub_parentPoly_le W p hB x
    _ = C := by simp

end PolyApprox

section QuotientApprox

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

private theorem ae_integral_quotientGraphon_mul_evalAlg (U : Graphon Ω₁ μ₁) (p : TreePoly) :
    (fun φ ↦ ∫ e, U.quotientGraphon φ e * TreePoly.evalAlg p e ∂U.treeProfileLaw)
        =ᵐ[U.treeProfileLaw]
      TreePoly.parentPoly p := by
  let ν := U.treeProfileLaw
  let lhs : (RootedTree → I) → ℝ :=
    fun φ ↦ ∫ e, U.quotientGraphon φ e * TreePoly.evalAlg p e ∂ν
  have hlhs_part :
      lhs = U.quotientGraphon.toSymmKernel.partialIntegral ν (TreePoly.evalAlg p) := by
    funext φ
    rw [SymmKernel.partialIntegral_def]
    refine integral_congr_ae (ae_of_all _ fun e ↦ ?_)
    dsimp only
    rw [Graphon.coe_toSymmKernel, mul_comm]
  have hlhs_meas : Measurable lhs := by
    rw [hlhs_part]
    exact U.quotientGraphon.toSymmKernel.measurable_partialIntegral ν
      (TreePoly.measurable_evalAlg p)
  let Cp := TreePoly.coeffAbsSum p
  have hlhs_int : Integrable lhs ν := by
    refine integrable_bounded_measurable hlhs_meas (C := Cp) fun φ ↦ ?_
    have hbdd_e : ∀ e, |U.quotientGraphon φ e * TreePoly.evalAlg p e| ≤ Cp := fun e ↦ by
      rw [abs_mul, abs_of_nonneg (U.quotientGraphon.nonneg φ e)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (U.quotientGraphon.le_one φ e)).trans (TreePoly.abs_evalAlg_le p e)
    have hint_e := integrable_bounded_measurable (ν := ν)
      ((U.quotientGraphon.measurable.comp measurable_prodMk_left).mul
        (TreePoly.measurable_evalAlg p)) hbdd_e
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hint_e.abs (integrable_const Cp) hbdd_e).trans_eq (by simp))
  have hrhs_int : Integrable (TreePoly.parentPoly p) ν :=
    integrable_bounded_measurable (TreePoly.measurable_parentPoly p) (TreePoly.abs_parentPoly_le p)
  refine Integrable.ae_eq_of_forall_setIntegral_eq lhs (TreePoly.parentPoly p) hlhs_int hrhs_int
    fun A hA _ ↦ ?_
  have hprod_int1 : IntegrableOn
      (fun q : (RootedTree → I) × (RootedTree → I) ↦
        U.quotientGraphon q.1 q.2 * TreePoly.evalAlg p q.2)
      (A ×ˢ Set.univ) (ν.prod ν) :=
    (integrable_bounded_measurable
      (U.quotientGraphon.measurable.mul ((TreePoly.measurable_evalAlg p).comp measurable_snd))
      (C := Cp) fun q ↦ by
        change |U.quotientGraphon q.1 q.2 * TreePoly.evalAlg p q.2| ≤ Cp
        rw [abs_mul, abs_of_nonneg (U.quotientGraphon.nonneg q.1 q.2)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (U.quotientGraphon.le_one q.1 q.2)).trans (TreePoly.abs_evalAlg_le p q.2)).integrableOn
  have hprod_int2 : IntegrableOn
      (fun r : Ω₁ × Ω₁ ↦ U r.1 r.2 * TreePoly.evalAlg p (U.treeProfile r.2))
      ((U.treeProfile ⁻¹' A) ×ˢ Set.univ) (μ₁.prod μ₁) :=
    (integrable_bounded_measurable
      (U.measurable.mul (((TreePoly.measurable_evalAlg p).comp U.measurable_treeProfile).comp
        measurable_snd)) (C := Cp) fun r ↦ by
        change |U r.1 r.2 * TreePoly.evalAlg p (U.treeProfile r.2)| ≤ Cp
        rw [abs_mul, abs_of_nonneg (U.nonneg r.1 r.2)]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (U.le_one r.1 r.2)).trans (TreePoly.abs_evalAlg_le p (U.treeProfile r.2))).integrableOn
  have hpre : Prod.map U.treeProfile U.treeProfile ⁻¹' (A ×ˢ Set.univ) =
      (U.treeProfile ⁻¹' A) ×ˢ Set.univ := rfl
  calc
    ∫ φ in A, lhs φ ∂ν
        = ∫ φ in A, ∫ e in Set.univ,
            U.quotientGraphon φ e * TreePoly.evalAlg p e ∂ν ∂ν := by
          simp only [lhs, setIntegral_univ]
    _ = ∫ q in A ×ˢ Set.univ,
          U.quotientGraphon q.1 q.2 * TreePoly.evalAlg p q.2 ∂(ν.prod ν) :=
          (setIntegral_prod _ hprod_int1).symm
    _ = ∫ r in (U.treeProfile ⁻¹' A) ×ˢ Set.univ,
          U r.1 r.2 * TreePoly.evalAlg p (U.treeProfile r.2) ∂(μ₁.prod μ₁) := by
          rw [← hpre]
          exact setIntegral_quotientGraphon_mul_eq U (hA.prod MeasurableSet.univ)
            ((TreePoly.measurable_evalAlg p).comp measurable_snd)
    _ = ∫ x in U.treeProfile ⁻¹' A, ∫ y in Set.univ,
          U x y * TreePoly.evalAlg p (U.treeProfile y) ∂μ₁ ∂μ₁ :=
          setIntegral_prod _ hprod_int2
    _ = ∫ x in U.treeProfile ⁻¹' A, TreePoly.parentPoly p (U.treeProfile x) ∂μ₁ := by
          refine setIntegral_congr_fun (U.measurable_treeProfile hA) fun x _ ↦ ?_
          rw [setIntegral_univ, integral_mul_evalAlg_treeProfile]
    _ = ∫ φ in A, TreePoly.parentPoly p φ ∂ν := by
          dsimp only [ν]
          rw [Graphon.treeProfileLaw_def]
          exact (setIntegral_map hA (TreePoly.measurable_parentPoly p).aestronglyMeasurable
            U.measurable_treeProfile.aemeasurable).symm

private theorem integral_abs_setIntegral_quotient_sub_parentPoly_le
    (U : Graphon Ω₁ μ₁) (p : TreePoly) {B : Set (RootedTree → I)} (hB : MeasurableSet B) :
    ∫ φ, |(∫ e in B, U.quotientGraphon φ e ∂U.treeProfileLaw) - TreePoly.parentPoly p φ|
        ∂U.treeProfileLaw ≤
      ∫ e, |B.indicator (fun _ ↦ (1 : ℝ)) e - TreePoly.evalAlg p e| ∂U.treeProfileLaw := by
  let ν := U.treeProfileLaw
  let C := ∫ e, |B.indicator (fun _ ↦ (1 : ℝ)) e - TreePoly.evalAlg p e| ∂ν
  have hmeas_ind : Measurable fun e : RootedTree → I ↦ B.indicator (fun _ ↦ (1 : ℝ)) e :=
    measurable_const.indicator hB
  have hbdd_ind : ∀ e : RootedTree → I, |B.indicator (fun _ ↦ (1 : ℝ)) e| ≤ 1 := fun e ↦ by
    by_cases he : e ∈ B <;> simp [he]
  have hae : ∀ᵐ φ ∂ν,
      |(∫ e in B, U.quotientGraphon φ e ∂ν) - TreePoly.parentPoly p φ| ≤ C := by
    filter_upwards [ae_integral_quotientGraphon_mul_evalAlg U p] with φ hφ
    rw [setIntegral_graphon_eq U.quotientGraphon hB φ, ← hφ]
    exact abs_integral_mul_sub_le (U.quotientGraphon.measurable.comp measurable_prodMk_left)
      (U.quotientGraphon.mem_Icc φ) hmeas_ind hbdd_ind (TreePoly.measurable_evalAlg p)
      (TreePoly.abs_evalAlg_le p)
  have hint : Integrable (fun φ ↦
      |(∫ e in B, U.quotientGraphon φ e ∂ν) - TreePoly.parentPoly p φ|) ν :=
    integrable_abs_sub (measurable_setIntegral_graphon U.quotientGraphon hB)
      (abs_setIntegral_graphon_le_one U.quotientGraphon hB)
      (TreePoly.measurable_parentPoly p) (TreePoly.abs_parentPoly_le p)
  calc
    ∫ φ, |(∫ e in B, U.quotientGraphon φ e ∂ν) - TreePoly.parentPoly p φ| ∂ν
        ≤ ∫ _ : RootedTree → I, C ∂ν :=
          integral_mono_ae hint (integrable_const C) hae
    _ = C := by simp

private theorem integral_abs_setIntegral_sub_quotient_of_areFractionallyIsomorphic
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : AreFractionallyIsomorphic U W)
    {B : Set (RootedTree → I)} (hB : MeasurableSet B) {η : ℝ} (hη : 0 < η) :
    ∫ x', |(∫ y' in W.treeProfile ⁻¹' B, W x' y' ∂μ₂) -
        (∫ e in B, U.quotientGraphon (W.treeProfile x') e ∂U.treeProfileLaw)| ∂μ₂ ≤ η := by
  obtain ⟨p, hp⟩ := exists_treePoly_integral_sub_le hB U.treeProfileLaw (half_pos hη)
  have hlaw : W.treeProfileLaw = U.treeProfileLaw :=
    (treeProfileLaw_eq_of_areFractionallyIsomorphic h).symm
  have h1 : ∫ x', |(∫ y' in W.treeProfile ⁻¹' B, W x' y' ∂μ₂) -
      TreePoly.parentPoly p (W.treeProfile x')| ∂μ₂ ≤ η / 2 := by
    refine (integral_abs_setIntegral_sub_parentPoly_le W p hB).trans ?_
    rw [hlaw]
    exact hp
  have h2 : ∫ x', |TreePoly.parentPoly p (W.treeProfile x') -
      (∫ e in B, U.quotientGraphon (W.treeProfile x') e ∂U.treeProfileLaw)| ∂μ₂ ≤ η / 2 := by
    have hm : Measurable fun φ : RootedTree → I ↦
        |TreePoly.parentPoly p φ - (∫ e in B, U.quotientGraphon φ e ∂U.treeProfileLaw)| :=
      continuous_abs.measurable.comp ((TreePoly.measurable_parentPoly p).sub
        (measurable_setIntegral_graphon U.quotientGraphon hB))
    rw [← integral_map W.measurable_treeProfile.aemeasurable hm.aestronglyMeasurable,
      ← Graphon.treeProfileLaw_def, hlaw]
    have hcomm : (fun φ ↦ |TreePoly.parentPoly p φ -
        (∫ e in B, U.quotientGraphon φ e ∂U.treeProfileLaw)|) =
        fun φ ↦ |(∫ e in B, U.quotientGraphon φ e ∂U.treeProfileLaw) -
          TreePoly.parentPoly p φ| := by
      funext φ
      exact abs_sub_comm _ _
    rw [hcomm]
    exact (integral_abs_setIntegral_quotient_sub_parentPoly_le U p hB).trans hp
  have hm_w : Measurable fun x' ↦ ∫ y' in W.treeProfile ⁻¹' B, W x' y' ∂μ₂ :=
    measurable_setIntegral_graphon W (W.measurable_treeProfile hB)
  have hm_q : Measurable fun x' ↦
      ∫ e in B, U.quotientGraphon (W.treeProfile x') e ∂U.treeProfileLaw :=
    (measurable_setIntegral_graphon U.quotientGraphon hB).comp W.measurable_treeProfile
  have hm_p : Measurable fun x' ↦ TreePoly.parentPoly p (W.treeProfile x') :=
    (TreePoly.measurable_parentPoly p).comp W.measurable_treeProfile
  have hint_all := integrable_abs_sub (ν := μ₂) hm_w
    (abs_setIntegral_graphon_le_one W (W.measurable_treeProfile hB)) hm_q
    fun x' ↦ abs_setIntegral_graphon_le_one U.quotientGraphon hB (W.treeProfile x')
  have hint_1 := integrable_abs_sub (ν := μ₂) hm_w
    (abs_setIntegral_graphon_le_one W (W.measurable_treeProfile hB)) hm_p
    fun x' ↦ TreePoly.abs_parentPoly_le p (W.treeProfile x')
  have hint_2 := integrable_abs_sub (ν := μ₂) hm_p
    (fun x' ↦ TreePoly.abs_parentPoly_le p (W.treeProfile x')) hm_q
    fun x' ↦ abs_setIntegral_graphon_le_one U.quotientGraphon hB (W.treeProfile x')
  calc
    ∫ x', |(∫ y' in W.treeProfile ⁻¹' B, W x' y' ∂μ₂) -
        (∫ e in B, U.quotientGraphon (W.treeProfile x') e ∂U.treeProfileLaw)| ∂μ₂
        ≤ ∫ x', (|(∫ y' in W.treeProfile ⁻¹' B, W x' y' ∂μ₂) -
              TreePoly.parentPoly p (W.treeProfile x')| +
            |TreePoly.parentPoly p (W.treeProfile x') -
              (∫ e in B, U.quotientGraphon (W.treeProfile x') e ∂U.treeProfileLaw)|) ∂μ₂ :=
          integral_mono hint_all (hint_1.add hint_2) fun x' ↦ abs_sub_le _ _ _
    _ = (∫ x', |(∫ y' in W.treeProfile ⁻¹' B, W x' y' ∂μ₂) -
            TreePoly.parentPoly p (W.treeProfile x')| ∂μ₂) +
          ∫ x', |TreePoly.parentPoly p (W.treeProfile x') -
            (∫ e in B, U.quotientGraphon (W.treeProfile x') e ∂U.treeProfileLaw)| ∂μ₂ :=
          integral_add hint_1 hint_2
    _ ≤ η / 2 + η / 2 := add_le_add h1 h2
    _ = η := add_halves η

/-- **`L¹` degree approximation by the common quotient graphon.** For any fractionally isomorphic
graphons `U` and `W`, measurable `B ⊆ RootedTree → I`, and `0 < η`, the `B`-conditional degrees
in both `U` and `W` lie within `η` in `L¹` of the conditional degree of `U.quotientGraphon`
evaluated at the corresponding tree profiles. -/
theorem integral_abs_setIntegral_sub_quotient_le
    {U : Graphon Ω₁ μ₁} {W : Graphon Ω₂ μ₂} (h : AreFractionallyIsomorphic U W)
    {B : Set (RootedTree → I)} (hB : MeasurableSet B) {η : ℝ} (hη : 0 < η) :
    (∫ x, |(∫ y in U.treeProfile ⁻¹' B, U x y ∂μ₁) -
        (∫ e in B, U.quotientGraphon (U.treeProfile x) e ∂U.treeProfileLaw)| ∂μ₁ ≤ η) ∧
      (∫ x', |(∫ y' in W.treeProfile ⁻¹' B, W x' y' ∂μ₂) -
        (∫ e in B, U.quotientGraphon (W.treeProfile x') e ∂U.treeProfileLaw)| ∂μ₂ ≤ η) :=
  ⟨integral_abs_setIntegral_sub_quotient_of_areFractionallyIsomorphic
      (AreFractionallyIsomorphic.refl U) hB hη,
    integral_abs_setIntegral_sub_quotient_of_areFractionallyIsomorphic h hB hη⟩

end QuotientApprox

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- The constant `1/2` graphon and `W_{K₂}` induce the exact same weighted pair measure on
`(RootedTree → I) × (RootedTree → I)`. -/
theorem weightedPairMeasure_const_half_eq_finiteGraphGraphon_top_two :
    (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).weightedPairMeasure =
      (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).weightedPairMeasure :=
  weightedPairMeasure_eq_of_areFractionallyIsomorphic
    areFractionallyIsomorphic_const_half_finiteGraphGraphon_top_two

/-- Every measurable rectangle integral of the quotient graphon of the constant `1/2` graphon
equals `(1 / 2) * μ(A) * μ(B)`. -/
theorem rectIntegral_quotientGraphon_const_half_eq {A B : Set (RootedTree → I)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).quotientGraphon
        ).toSymmKernel.rectIntegral
        (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).treeProfileLaw
        A B =
      (1 / 2 : ℝ) *
        ((Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).treeProfileLaw
          ).real A *
        ((Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).treeProfileLaw
          ).real B := by
  let W := Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩
  change W.quotientGraphon.toSymmKernel.rectIntegral W.treeProfileLaw A B =
    (1 / 2 : ℝ) * W.treeProfileLaw.real A * W.treeProfileLaw.real B
  rw [rectIntegral_quotientGraphon_eq W hA hB]
  have hconst : ∀ p : I × I, W p.1 p.2 = (1 / 2 : ℝ) := fun p ↦ Graphon.const_apply _ _ p.1 p.2
  simp_rw [hconst]
  rw [setIntegral_const, smul_eq_mul, measureReal_prod_prod]
  have hA_law : (volume : Measure I).real (W.treeProfile ⁻¹' A) = W.treeProfileLaw.real A := by
    rw [Graphon.treeProfileLaw_def, measureReal_def, measureReal_def,
      Measure.map_apply W.measurable_treeProfile hA]
  have hB_law : (volume : Measure I).real (W.treeProfile ⁻¹' B) = W.treeProfileLaw.real B := by
    rw [Graphon.treeProfileLaw_def, measureReal_def, measureReal_def,
      Measure.map_apply W.measurable_treeProfile hB]
  rw [hA_law, hB_law]
  ring

/-- Every measurable rectangle integral of the quotient graphon of `W_{K₂}` equals
`(1 / 2) * μ(A) * μ(B)`. -/
theorem rectIntegral_quotientGraphon_finiteGraphGraphon_top_two_eq {A B : Set (RootedTree → I)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).quotientGraphon.toSymmKernel.rectIntegral
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).treeProfileLaw A B =
      (1 / 2 : ℝ) *
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).treeProfileLaw.real A *
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).treeProfileLaw.real B := by
  let U := finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))
  let W := Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩
  change U.quotientGraphon.toSymmKernel.rectIntegral U.treeProfileLaw A B =
    (1 / 2 : ℝ) * U.treeProfileLaw.real A * U.treeProfileLaw.real B
  rw [rectIntegral_quotientGraphon_eq_right
      areFractionallyIsomorphic_const_half_finiteGraphGraphon_top_two.symm hA hB,
    ← rectIntegral_quotientGraphon_eq W hA hB,
    rectIntegral_quotientGraphon_const_half_eq hA hB,
    ← treeProfileLaw_const_half_eq_finiteGraphGraphon_top_two]

/-- On `Set.univ ×ˢ Set.univ`, the quotient graphon of the constant `1/2` graphon has rectangle
integral `1 / 2`. -/
theorem rectIntegral_quotientGraphon_const_half_univ :
    ((Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).quotientGraphon
        ).toSymmKernel.rectIntegral
        (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).treeProfileLaw
        Set.univ Set.univ = 1 / 2 := by
  rw [rectIntegral_quotientGraphon_const_half_eq MeasurableSet.univ MeasurableSet.univ]
  simp [measureReal_def]

/-- On `Set.univ ×ˢ Set.univ`, the quotient graphon of `W_{K₂}` has rectangle integral `1 / 2`. -/
theorem rectIntegral_quotientGraphon_finiteGraphGraphon_top_two_univ :
    (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).quotientGraphon.toSymmKernel.rectIntegral
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).treeProfileLaw Set.univ Set.univ =
      1 / 2 := by
  rw [rectIntegral_quotientGraphon_finiteGraphGraphon_top_two_eq MeasurableSet.univ
      MeasurableSet.univ]
  simp [measureReal_def]

private def halfTreeProfile : RootedTree → I := fun T ↦
  ⟨(1 / 2 : ℝ) ^ T.numEdges, pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩

private theorem treeProfileLaw_const_half_eq_dirac :
    (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).treeProfileLaw =
      Measure.dirac halfTreeProfile := by
  let W := Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩
  have hprof : W.treeProfile = fun _ : I ↦ halfTreeProfile := by
    funext x
    funext T
    apply Subtype.ext
    rw [Graphon.treeProfile_apply]
    exact RootedTree.treeDensity_of_forall_integral_eq W (fun y ↦ by simp [W]) T x
  rw [Graphon.treeProfileLaw_def, hprof, Measure.map_const]
  simp

private theorem quotientGraphon_ae_eq_half_of_treeProfileLaw_eq_dirac
    (V : Graphon I (volume : Measure I)) (hlaw : V.treeProfileLaw = Measure.dirac halfTreeProfile)
    (hrect : V.quotientGraphon.toSymmKernel.rectIntegral V.treeProfileLaw Set.univ Set.univ =
      1 / 2) :
    (fun p : (RootedTree → I) × (RootedTree → I) ↦ V.quotientGraphon p.1 p.2) =ᵐ[
        V.treeProfileLaw.prod V.treeProfileLaw]
      fun _ ↦ (1 / 2 : ℝ) := by
  have hprod : V.treeProfileLaw.prod V.treeProfileLaw =
      Measure.dirac (halfTreeProfile, halfTreeProfile) := by
    rw [hlaw, Measure.dirac_prod_dirac]
  have hval : V.quotientGraphon halfTreeProfile halfTreeProfile = 1 / 2 := by
    rw [SymmKernel.rectIntegral_def, hprod, Set.univ_prod_univ, setIntegral_univ,
      integral_dirac] at hrect
    simpa [Graphon.coe_toSymmKernel] using hrect
  rw [hprod]
  exact (ae_dirac_iff (measurableSet_eq_fun V.quotientGraphon.measurable measurable_const)).2 hval

/-- The quotient graphon of the constant `1/2` graphon agrees almost everywhere with `1 / 2`. -/
theorem quotientGraphon_const_half_ae_eq :
    (fun p : (RootedTree → I) × (RootedTree → I) ↦
        (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).quotientGraphon
          p.1 p.2) =ᵐ[
        (Graphon.const (volume : Measure I) ⟨1 / 2, by norm_num, by norm_num⟩).treeProfileLaw.prod
          (Graphon.const (volume : Measure I)
            ⟨1 / 2, by norm_num, by norm_num⟩).treeProfileLaw]
      fun _ ↦ (1 / 2 : ℝ) :=
  quotientGraphon_ae_eq_half_of_treeProfileLaw_eq_dirac _ treeProfileLaw_const_half_eq_dirac
    rectIntegral_quotientGraphon_const_half_univ

/-- The quotient graphon of `W_{K₂}` agrees almost everywhere with `1 / 2`. -/
theorem quotientGraphon_finiteGraphGraphon_top_two_ae_eq :
    (fun p : (RootedTree → I) × (RootedTree → I) ↦
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).quotientGraphon p.1 p.2) =ᵐ[
        (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).treeProfileLaw.prod
          (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))).treeProfileLaw]
      fun _ ↦ (1 / 2 : ℝ) :=
  quotientGraphon_ae_eq_half_of_treeProfileLaw_eq_dirac _
    ((treeProfileLaw_const_half_eq_finiteGraphGraphon_top_two.symm).trans
      treeProfileLaw_const_half_eq_dirac)
    rectIntegral_quotientGraphon_finiteGraphGraphon_top_two_univ

/-- **Negative separation witness for weighted pair measures.** The constant `0` and constant `1/2`
graphons have distinct weighted pair measures. -/
theorem weightedPairMeasure_const_zero_ne_const_half :
    (Graphon.const (volume : Measure I) 0).weightedPairMeasure ≠
      (Graphon.const (volume : Measure I)
        ⟨1 / 2, by norm_num, by norm_num⟩).weightedPairMeasure := by
  intro heq
  have h0 : ∫ q in (Set.univ : Set ((RootedTree → I) × (RootedTree → I))), (1 : ℝ)
      ∂(Graphon.const (volume : Measure I) 0).weightedPairMeasure = 0 := by
    rw [setIntegral_weightedPairMeasure _ MeasurableSet.univ (measurable_const (a := (1 : ℝ)))]
    simp [Graphon.const_apply]
  have hhalf : ∫ q in (Set.univ : Set ((RootedTree → I) × (RootedTree → I))), (1 : ℝ)
      ∂(Graphon.const (volume : Measure I)
        ⟨1 / 2, by norm_num, by norm_num⟩).weightedPairMeasure = 1 / 2 := by
    rw [setIntegral_weightedPairMeasure _ MeasurableSet.univ (measurable_const (a := (1 : ℝ)))]
    simp [Graphon.const_apply]
  rw [heq, hhalf] at h0
  norm_num at h0

end Witnesses

end DenseGraphLimits
