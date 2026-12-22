module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.FiltrationEnlargement.Basic
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.StochasticExponential

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Kernel.IndepFun
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Finance.SimpleStrategy.Basic
import TauCeti.Probability.Process.Patching

/-!
# Initial Product Filtration Enlargement and Brownian Stochastic Calculus Transfer

Given a probability space `(Ω₀, mΩ₀, μ₀)` representing independent time-zero information (such as
an independent initial random state) and a filtered probability space `(Ω, mΩ, ℱ, P)` carrying
Brownian motions and Itô integrals, we lift `ℱ` to the initial-product filtration
`MeasureTheory.Filtration.productInit mΩ₀ ℱ` on `Ω₀ × Ω` equipped with `μ₀.prod P`, with
`ℱ.productInit mΩ₀ t = mΩ₀.prod (ℱ t)`.

1. **Filtration lift and independence**: `Filtration.productInit`, `productInit_def`,
   `productInit_apply`, lifting `StronglyMeasurable` and `IsStronglyPredictable` along `Prod.snd`,
   preservation of independence against `mΩ₀.prod (ℱ s)` (`indep_comap_snd_productInit`),
   and independence of `Prod.fst`-measurable initial variables from all `Prod.snd`-measurable maps
   (`indepFun_fst_snd_prod`).
2. **Transfer of Brownian motion, integrability, and stochastic exponentials**:
   `IsFilteredPreBrownianReal.prod_left`, `IsFilteredIndepPreBrownian.prod_left`,
   `TauCeti.BrownianIntegrable.prod_left`, `TauCeti.LocallyBrownianIntegrable.prod_left`,
   `IsFilteredPreBrownianReal.itoIntegral_prod_left_indist`,
   `IsFilteredPreBrownianReal.localItoIntegral_prod_left_indist`, and
   `IsFilteredPreBrownianReal.stochasticExp_prod_left_indist`.
3. **Domain-authentic positive and negative witnesses**: independent Gaussian initialization over
   `ℝ × MultiWienerSpace (Fin 2)` preserving lifted Itô integrals, contrasted with lookahead
   enlargement on `SingleWienerSpace` breaking `IsFilteredPreBrownianReal`.

## Main declarations

* `MeasureTheory.Filtration.productInit`, `MeasureTheory.Filtration.productInit_def`,
  `MeasureTheory.Filtration.productInit_apply`,
  `MeasureTheory.stronglyMeasurable_productInit_fst`,
  `MeasureTheory.StronglyMeasurable.productInit_snd`,
  `MeasureTheory.IsStronglyPredictable.productInit_snd`
* `MeasureTheory.Filtration.indep_comap_fst_comap_snd_prod`,
  `MeasureTheory.Filtration.indep_comap_snd_productInit`,
  `ProbabilityTheory.indepFun_fst_snd_prod`
* `TauCeti.Probability.IsFilteredPreBrownianReal.prod_left`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.prod_left`,
  `TauCeti.BrownianIntegrable.prod_left`,
  `TauCeti.LocallyBrownianIntegrable.prod_left`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral_prod_left_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.localItoIntegral_prod_left_indist`,
  `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_prod_left_indist`
* `ProbabilityTheory.isFilteredIndepPreBrownian_multiWienerSpace`,
  `ProbabilityTheory.exists_productInit_independent_initial_itoIntegral`,
  `ProbabilityTheory.exists_not_isFilteredPreBrownianReal_terminal_enlargement`

## References

* Chiran B. Cherian, Yasemin Isik, Abhishek Halder, *Linear Exponential Quadratic Gaussian
  Covariance Steering*, arXiv:2609.12463 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Initial-product filtration, measurability, and independence -/

namespace MeasureTheory.Filtration

variable {Ω₀ Ω I E : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}

section Basic

variable [Preorder I]

/-- Initial product enlargement `ℱ.productInit mΩ₀` on `Ω₀ × Ω`, defined at time `t` by
`mΩ₀.prod (ℱ t) = comap Prod.fst mΩ₀ ⊔ comap Prod.snd (ℱ t)`. -/
def productInit (mΩ₀ : MeasurableSpace Ω₀) (ℱ : Filtration I mΩ) :
    Filtration I (mΩ₀.prod mΩ) where
  seq t := mΩ₀.prod (ℱ t)
  mono' _ _ hst := MeasurableSpace.prod_mono le_rfl (ℱ.mono hst)
  le' t := MeasurableSpace.prod_mono le_rfl (ℱ.le t)

/-- Definitional unfolding lemma for `MeasureTheory.Filtration.productInit`. -/
theorem productInit_def (mΩ₀ : MeasurableSpace Ω₀) (ℱ : Filtration I mΩ) :
    ℱ.productInit mΩ₀ =
      ⟨fun t ↦ mΩ₀.prod (ℱ t),
        fun _ _ hst ↦ MeasurableSpace.prod_mono le_rfl (ℱ.mono hst),
        fun t ↦ MeasurableSpace.prod_mono le_rfl (ℱ.le t)⟩ := rfl

/-- Pointwise $\sigma$-algebra evaluation of `MeasureTheory.Filtration.productInit`. -/
@[simp, grind =]
theorem productInit_apply (mΩ₀ : MeasurableSpace Ω₀) (ℱ : Filtration I mΩ) (t : I) :
    ℱ.productInit mΩ₀ t = mΩ₀.prod (ℱ t) := rfl

/-- Monotonicity of `Filtration.productInit` in the base filtration `ℱ`. -/
theorem productInit_mono (mΩ₀ : MeasurableSpace Ω₀) {ℱ 𝒢 : Filtration I mΩ} (h : ℱ ≤ 𝒢) :
    ℱ.productInit mΩ₀ ≤ 𝒢.productInit mΩ₀ := fun t ↦ MeasurableSpace.prod_mono le_rfl (h t)

end Basic

end MeasureTheory.Filtration

namespace MeasureTheory

variable {Ω₀ Ω E : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}

/-- Any strongly `mΩ₀`-measurable initial random variable lifts to a strongly
`(ℱ.productInit mΩ₀ t)`-measurable random variable via `Prod.fst`. -/
theorem stronglyMeasurable_productInit_fst {I : Type*} [Preorder I] (ℱ : Filtration I mΩ)
    [TopologicalSpace E] {f : Ω₀ → E} (hf : StronglyMeasurable[mΩ₀] f) (t : I) :
    StronglyMeasurable[ℱ.productInit mΩ₀ t] (fun p : Ω₀ × Ω ↦ f p.1) := by
  have hm : Measurable[mΩ₀.prod (ℱ t), mΩ₀] Prod.fst :=
    @measurable_fst Ω₀ Ω mΩ₀ (ℱ t)
  exact hf.comp_measurable hm

/-- Lifting a strongly `ℱ t`-measurable map along `Prod.snd` preserves strong measurability with
respect to `(ℱ.productInit mΩ₀) t`. -/
theorem StronglyMeasurable.productInit_snd {I : Type*} [Preorder I] {ℱ : Filtration I mΩ}
    [TopologicalSpace E] {t : I} {f : Ω → E} (hf : StronglyMeasurable[ℱ t] f)
    (mΩ₀ : MeasurableSpace Ω₀) :
    StronglyMeasurable[ℱ.productInit mΩ₀ t] (fun p : Ω₀ × Ω ↦ f p.2) := by
  have hm : Measurable[mΩ₀.prod (ℱ t), ℱ t] Prod.snd :=
    @measurable_snd Ω₀ Ω mΩ₀ (ℱ t)
  exact hf.comp_measurable hm

/-- Lifting a strongly `ℱ`-adapted process along `Prod.snd` preserves strong adaptedness with
respect to `ℱ.productInit mΩ₀`. -/
theorem StronglyAdapted.productInit_snd {I : Type*} [Preorder I] {ℱ : Filtration I mΩ}
    [TopologicalSpace E] {u : I → Ω → E} (hu : StronglyAdapted ℱ u)
    (mΩ₀ : MeasurableSpace Ω₀) :
    StronglyAdapted (ℱ.productInit mΩ₀) (fun t (p : Ω₀ × Ω) ↦ u t p.2) :=
  fun t ↦ (hu t).productInit_snd mΩ₀

/-- The map `(t, (ω₀, ω)) ↦ (t, ω)` is measurable from `(ℱ.productInit mΩ₀).predictable` to
`ℱ.predictable`. -/
theorem measurable_prodMap_snd_predictable {ℱ : Filtration ℝ≥0 mΩ} (mΩ₀ : MeasurableSpace Ω₀) :
    Measurable[(ℱ.productInit mΩ₀).predictable, ℱ.predictable]
      (Prod.map (id : ℝ≥0 → ℝ≥0) (Prod.snd : Ω₀ × Ω → Ω)) := by
  change @Measurable (ℝ≥0 × (Ω₀ × Ω)) (ℝ≥0 × Ω) (ℱ.productInit mΩ₀).predictable
    (MeasurableSpace.generateFrom _) (Prod.map id Prod.snd)
  refine @measurable_generateFrom (ℝ≥0 × (Ω₀ × Ω)) (ℝ≥0 × Ω)
    (ℱ.productInit mΩ₀).predictable _ (Prod.map id Prod.snd) ?_
  rintro _ (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · have hpre : Prod.map id (Prod.snd : Ω₀ × Ω → Ω) ⁻¹' ({(⊥ : ℝ≥0)} ×ˢ A) =
        {(⊥ : ℝ≥0)} ×ˢ (Prod.snd ⁻¹' A) := by
      ext ⟨t, p⟩; simp [Prod.map]
    rw [hpre]
    exact measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ.productInit mΩ₀)
      ((@measurable_snd Ω₀ Ω mΩ₀ (ℱ ⊥)) hA)
  · have hpre : Prod.map id (Prod.snd : Ω₀ × Ω → Ω) ⁻¹' (Set.Ioi i ×ˢ A) =
        Set.Ioi i ×ˢ (Prod.snd ⁻¹' A) := by
      ext ⟨t, p⟩; simp [Prod.map]
    rw [hpre]
    exact measurableSet_predictable_Ioi_prod (𝓕 := ℱ.productInit mΩ₀)
      ((@measurable_snd Ω₀ Ω mΩ₀ (ℱ i)) hA)

/-- Lifting a strongly `ℱ`-predictable process along `Prod.snd` preserves strong predictability with
respect to `ℱ.productInit mΩ₀`. -/
theorem IsStronglyPredictable.productInit_snd {ℱ : Filtration ℝ≥0 mΩ} [TopologicalSpace E]
    {H : ℝ≥0 → Ω → E} (hH : IsStronglyPredictable ℱ H) (mΩ₀ : MeasurableSpace Ω₀) :
    IsStronglyPredictable (ℱ.productInit mΩ₀) (fun t (p : Ω₀ × Ω) ↦ H t p.2) := by
  change StronglyMeasurable[(ℱ.productInit mΩ₀).predictable]
    ((Function.uncurry H) ∘ Prod.map id (Prod.snd : Ω₀ × Ω → Ω))
  exact hH.comp_measurable (measurable_prodMap_snd_predictable mΩ₀)

end MeasureTheory

namespace MeasureTheory.Filtration

variable {Ω₀ Ω I : Type*}

/-- On `(Ω₀ × Ω, μ₀.prod P)`, `comap Prod.fst mΩ₀` and `comap Prod.snd mΩ` are independent. -/
theorem indep_comap_fst_comap_snd_prod {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
    (μ₀ : Measure Ω₀) (P : Measure Ω)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure P] :
    Indep (MeasurableSpace.comap Prod.fst mΩ₀) (MeasurableSpace.comap Prod.snd mΩ) (μ₀.prod P) := by
  have hind : IndepFun (Prod.fst : Ω₀ × Ω → Ω₀) (Prod.snd : Ω₀ × Ω → Ω) (μ₀.prod P) :=
    indepFun_prod measurable_id measurable_id
  simpa only [IndepFun_iff_Indep, MeasurableSpace.comap_id] using hind

/-- Any sub-`σ`-algebra `m ≤ mΩ` independent of `ℱ s` under `P` remains independent of
`(ℱ.productInit mΩ₀) s = mΩ₀.prod (ℱ s)` when pulled back along `Prod.snd` to `μ₀.prod P`. -/
theorem indep_comap_snd_productInit [Preorder I] {m : MeasurableSpace Ω}
    {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω} {ℱ : Filtration I mΩ}
    (μ₀ : Measure Ω₀) {P : Measure Ω} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {s : I} (hind : Indep m (ℱ s) P) :
    Indep (m.comap (Prod.snd : Ω₀ × Ω → Ω)) (ℱ.productInit mΩ₀ s) (μ₀.prod P) := by
  let S₁ : Set (Set (Ω₀ × Ω)) := {E | MeasurableSet[m.comap (Prod.snd : Ω₀ × Ω → Ω)] E}
  let S₂ : Set (Set (Ω₀ × Ω)) :=
    {E | ∃ A₀ B, MeasurableSet[mΩ₀] A₀ ∧ MeasurableSet[ℱ s] B ∧ E = A₀ ×ˢ B}
  have hm₁ : m.comap (Prod.snd : Ω₀ × Ω → Ω) ≤ mΩ₀.prod mΩ :=
    (MeasurableSpace.comap_mono hm).trans (@measurable_snd Ω₀ Ω mΩ₀ mΩ).comap_le
  have hm₂ : ℱ.productInit mΩ₀ s ≤ mΩ₀.prod mΩ := (ℱ.productInit mΩ₀).le s
  have hpi₁ : IsPiSystem S₁ := fun A hA B hB _ ↦ @MeasurableSet.inter _ (m.comap Prod.snd) _ _ hA hB
  have hpi₂ : IsPiSystem S₂ := by
    rintro _ ⟨A₀, B₀, hA₀, hB₀, rfl⟩ _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _
    refine ⟨A₀ ∩ A₁, B₀ ∩ B₁, hA₀.inter hA₁, (@MeasurableSet.inter _ (ℱ s) _ _ hB₀ hB₁), ?_⟩
    rw [Set.prod_inter_prod]
  have hgen₁ : m.comap (Prod.snd : Ω₀ × Ω → Ω) = MeasurableSpace.generateFrom S₁ :=
    (@MeasurableSpace.generateFrom_measurableSet (Ω₀ × Ω) (m.comap Prod.snd)).symm
  have hgen₂ : ℱ.productInit mΩ₀ s = MeasurableSpace.generateFrom S₂ := by
    rw [productInit_apply]
    have hgp := @generateFrom_prod Ω₀ Ω mΩ₀ (ℱ s)
    refine hgp.symm.trans ?_
    congr 1; ext E
    simp only [S₂, Set.mem_image2, Set.mem_ofPred_eq]
    exact ⟨fun ⟨A₀, hA₀, B, hB, hE⟩ ↦ ⟨A₀, B, hA₀, hB, hE.symm⟩,
      fun ⟨A₀, B, hA₀, hB, hE⟩ ↦ ⟨A₀, hA₀, B, hB, hE.symm⟩⟩
  refine @IndepSets.indep _ _ _ (mΩ₀.prod mΩ) (μ₀.prod P) inferInstance _ _
    hm₁ hm₂ hpi₁ hpi₂ hgen₁ hgen₂ ?_
  rw [IndepSets_iff]
  rintro C' _ ⟨C, hC, rfl⟩ ⟨A₀, B, hA₀, hB, rfl⟩
  have hpre : (Prod.snd ⁻¹' C) ∩ (A₀ ×ˢ B) = A₀ ×ˢ (C ∩ B) := by
    ext ⟨ω₀, ω⟩; simp [Set.mem_prod, and_left_comm]
  have hfst : Prod.snd ⁻¹' C = (Set.univ : Set Ω₀) ×ˢ C := by
    ext ⟨ω₀, ω⟩; simp
  have hC_mΩ : MeasurableSet[mΩ] C := hm _ hC
  have hB_mΩ : MeasurableSet[mΩ] B := (ℱ.le s) _ hB
  rw [hpre, hfst, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  have hCB : P (C ∩ B) = P C * P B := (Indep_iff _ _ P).mp hind C B hC hB
  rw [hCB, measure_univ, one_mul]; ring

end MeasureTheory.Filtration

namespace ProbabilityTheory

/-- Any `mΩ₀`-measurable initial random variable `X₀ ∘ Prod.fst` is independent of any
`mΩ`-measurable functional `Y ∘ Prod.snd` under `μ₀.prod P`. -/
theorem indepFun_fst_snd_prod {Ω₀ Ω E F : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [MeasurableSpace F]
    {μ₀ : Measure Ω₀} {P : Measure Ω} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure P]
    {X₀ : Ω₀ → E} {Y : Ω → F} (hX₀ : Measurable X₀) (hY : Measurable Y) :
    IndepFun (fun p : Ω₀ × Ω ↦ X₀ p.1) (fun p : Ω₀ × Ω ↦ Y p.2) (μ₀.prod P) :=
  (indepFun_prod measurable_id measurable_id).comp hX₀ hY

end ProbabilityTheory

/-! ### 2. Lifting Brownian motions, integrability, Itô integrals, and stochastic exponentials -/

namespace TauCeti.BrownianIntegrable

variable {Ω₀ Ω : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Lifting a `BrownianIntegrable` integrand along `Prod.snd` preserves `BrownianIntegrable` under
`μ₀.prod P` and the initial-product filtration `ℱ.productInit mΩ₀`. -/
theorem prod_left {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure P] :
    BrownianIntegrable (ℱ.productInit mΩ₀) (μ₀.prod P) (fun t (p : Ω₀ × Ω) ↦ H t p.2) := by
  refine ⟨hH.isStronglyPredictable.productInit_snd mΩ₀, fun T ↦ ?_⟩
  have hmp : MeasurePreserving (Prod.map (id : ℝ≥0 → ℝ≥0) (Prod.snd : Ω₀ × Ω → Ω))
      (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod (μ₀.prod P))
      (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) :=
    (MeasurePreserving.id _).prod measurePreserving_snd
  have heq : (Function.uncurry fun t (p : Ω₀ × Ω) ↦ H t p.2) =
      (Function.uncurry H) ∘ Prod.map (id : ℝ≥0 → ℝ≥0) (Prod.snd : Ω₀ × Ω → Ω) := rfl
  rw [heq]
  exact (hH.memLp T).comp_measurePreserving hmp

end TauCeti.BrownianIntegrable

namespace TauCeti.LocallyBrownianIntegrable

variable {Ω₀ Ω : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- Lifting a `LocallyBrownianIntegrable` integrand along `Prod.snd` preserves
`LocallyBrownianIntegrable` under `μ₀.prod P` and `ℱ.productInit mΩ₀`. -/
theorem prod_left {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure P] :
    LocallyBrownianIntegrable (ℱ.productInit mΩ₀) (μ₀.prod P)
      (fun t (p : Ω₀ × Ω) ↦ H t p.2) :=
  ⟨hH.isStronglyPredictable.productInit_snd mΩ₀,
    measurePreserving_snd.quasiMeasurePreserving.ae hH.ae_memLp⟩

end TauCeti.LocallyBrownianIntegrable

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω₀ Ω : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- A filtered pre-Brownian motion `(W, ℱ, P)` remains a filtered pre-Brownian motion when lifted
to `(Ω₀ × Ω, ℱ.productInit mΩ₀, μ₀.prod P)`. -/
theorem prod_left (hW : IsFilteredPreBrownianReal ℱ W P) (mΩ₀ : MeasurableSpace Ω₀)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] :
    IsFilteredPreBrownianReal (ℱ.productInit mΩ₀) (fun t (p : Ω₀ × Ω) ↦ W t p.2) (μ₀.prod P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hadapt : Adapted (ℱ.productInit mΩ₀) (fun t (p : Ω₀ × Ω) ↦ W t p.2) := fun t ↦
    ((hW.adapted t).stronglyMeasurable.productInit_snd mΩ₀).measurable
  have hlaw : ∀ t : ℝ≥0,
      HasLaw (fun p : Ω₀ × Ω ↦ W t p.2) (gaussianReal 0 t) (μ₀.prod P) :=
    fun t ↦ (hW.hasLaw_eval t).fun_comp measurePreserving_snd.hasLaw
  have hindep : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (MeasurableSpace.comap (fun p : Ω₀ × Ω ↦ W t p.2 - W s p.2) inferInstance)
        (ℱ.productInit mΩ₀ s) (μ₀.prod P) := fun s t hst ↦ by
    have hm : MeasurableSpace.comap (W t - W s) inferInstance ≤ mΩ :=
      (((hW.adapted t).mono (ℱ.le t) le_rfl).sub
        ((hW.adapted s).mono (ℱ.le s) le_rfl)).comap_le
    have hcomp : MeasurableSpace.comap (fun p : Ω₀ × Ω ↦ W t p.2 - W s p.2) inferInstance =
        (MeasurableSpace.comap (W t - W s) inferInstance).comap (Prod.snd : Ω₀ × Ω → Ω) := by
      rw [MeasurableSpace.comap_comp]; rfl
    rw [hcomp]
    exact Filtration.indep_comap_snd_productInit μ₀ hm (hW.indep_sub hst)
  exact hadapt.isFilteredPreBrownianReal hlaw hindep

/-- Lifting the Brownian Itô integral along `Prod.snd` agrees up to `(μ₀.prod P)`-
indistinguishability with evaluating `hW.itoIntegral H` on the second coordinate. -/
theorem itoIntegral_prod_left_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : BrownianIntegrable ℱ P H)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] :
    (hW.prod_left mΩ₀ μ₀).itoIntegral (fun t (p : Ω₀ × Ω) ↦ H t p.2) ≡ᵐ[μ₀.prod P]
      fun t (p : Ω₀ × Ω) ↦ hW.itoIntegral H t p.2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let W' : ℝ≥0 → Ω₀ × Ω → ℝ := fun t p ↦ W t p.2
  let H' : ℝ≥0 → Ω₀ × Ω → ℝ := fun t p ↦ H t p.2
  let hW' := hW.prod_left mΩ₀ μ₀
  have hc' : ∀ᵐ p ∂(μ₀.prod P), Continuous (fun t ↦ W' t p) :=
    measurePreserving_snd.quasiMeasurePreserving.ae hc
  have hH' : BrownianIntegrable (ℱ.productInit mΩ₀) (μ₀.prod P) H' := hH.prod_left μ₀
  have hcr : ∀ᵐ p ∂(μ₀.prod P), Continuous (fun t ↦ hW.itoIntegral H t p.2) :=
    measurePreserving_snd.quasiMeasurePreserving.ae (hW.ae_continuous_itoIntegral hc hH)
  rw [indist_iff_forall_ae_eq (hW'.ae_continuous_itoIntegral hc' hH') hcr]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha_lp (m j : ℕ) (hj : j < n m) : MemLp (a m j) 2 P :=
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
      (.of_forall fun ω ↦ hb m j hj ω)
  let a' (m j : ℕ) (p : Ω₀ × Ω) : ℝ := a m j p.2
  have ha' (m j : ℕ) (hj : j < n m) : StronglyMeasurable[(ℱ.productInit mΩ₀) (τ m j)] (a' m j) :=
    (ha m j hj).productInit_snd mΩ₀
  have ha'_lp (m j : ℕ) (hj : j < n m) : MemLp (a' m j) 2 (μ₀.prod P) :=
    (ha_lp m j hj).comp_measurePreserving measurePreserving_snd
  have herr' : Tendsto (fun m ↦ eLpNorm
      (fun q : ℝ≥0 × (Ω₀ × Ω) ↦ simpleHolding (τ m) (n m) (a' m) q.1 q.2 - H' q.1 q.2) 2
        ((timeMeasure t).prod (μ₀.prod P))) atTop (𝓝 0) := by
    have hmp : MeasurePreserving (Prod.map (id : ℝ≥0 → ℝ≥0) (Prod.snd : Ω₀ × Ω → Ω))
        ((timeMeasure t).prod (μ₀.prod P)) ((timeMeasure t).prod P) :=
      (MeasurePreserving.id (timeMeasure t)).prod measurePreserving_snd
    have heq (m : ℕ) : eLpNorm (fun q : ℝ≥0 × (Ω₀ × Ω) ↦
        simpleHolding (τ m) (n m) (a' m) q.1 q.2 - H' q.1 q.2) 2
          ((timeMeasure t).prod (μ₀.prod P)) =
        eLpNorm (fun q : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 - H q.1 q.2) 2
          ((timeMeasure t).prod P) := by
      have hsub : (fun q : ℝ≥0 × (Ω₀ × Ω) ↦
          simpleHolding (τ m) (n m) (a' m) q.1 q.2 - H' q.1 q.2) =
          (fun q : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) q.1 q.2 - H q.1 q.2) ∘
            Prod.map (id : ℝ≥0 → ℝ≥0) (Prod.snd : Ω₀ × Ω → Ω) := by
        ext ⟨u, p⟩
        simp only [Function.comp_apply, Prod.map_apply, id_eq, simpleHolding_def, a', H']
      rw [hsub]
      refine eLpNorm_comp_measurePreserving ?_ hmp
      exact (((isStronglyPredictable_simpleHolding (ha m)).mono
        ℱ.predictable_le_prod).sub
        (hH.isStronglyPredictable.mono ℱ.predictable_le_prod)).aestronglyMeasurable
    simp_rw [heq]; exact herr t
  have hlim1 := (hW'.isBrownianItoIntegral_itoIntegral hc' hH').tendsto_simpleGains t n τ a'
    (fun m ↦ (hτ m).monotoneOn) ha' ha'_lp herr'
  have hlim2 : Tendsto (fun m ↦ eLpNorm
      (simpleGains (τ m) (n m) (a' m) W' t - fun p ↦ hW.itoIntegral H t p.2) 2
        (μ₀.prod P)) atTop (𝓝 0) := by
    have hsm := (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha ha_lp (herr t)
    have heq (m : ℕ) : eLpNorm
        (simpleGains (τ m) (n m) (a' m) W' t - fun p ↦ hW.itoIntegral H t p.2) 2
          (μ₀.prod P) =
        eLpNorm (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t) 2 P := by
      have hsub : (simpleGains (τ m) (n m) (a' m) W' t - fun p ↦ hW.itoIntegral H t p.2) =
          (simpleGains (τ m) (n m) (a m) W t - hW.itoIntegral H t) ∘ (Prod.snd : Ω₀ × Ω → Ω) := by
        ext p
        simp only [Pi.sub_apply, Function.comp_apply, simpleGains_def, a', W']
      rw [hsub]
      exact eLpNorm_comp_measurePreserving
        ((hW.memLp_simpleGains (hτ m).monotoneOn (ha m) (ha_lp m) t).aestronglyMeasurable.sub
          (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable)
        measurePreserving_snd
    simp_rw [heq]; exact hsm
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW'.memLp_simpleGains (hτ m).monotoneOn (ha' m) (ha'_lp m) t)
    (hW'.memLp_itoIntegral hc' hH' t)
    ((hW.memLp_itoIntegral hc hH t).comp_measurePreserving measurePreserving_snd)
    hlim1 hlim2

/-- Lifting the localized Brownian Itô integral along `Prod.snd` agrees up to
`(μ₀.prod P)`-indistinguishability with evaluating `hW.localItoIntegral H` on `p.2`. -/
theorem localItoIntegral_prod_left_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] :
    (hW.prod_left mΩ₀ μ₀).localItoIntegral (fun t (p : Ω₀ × Ω) ↦ H t p.2) ≡ᵐ[μ₀.prod P]
      fun t (p : Ω₀ × Ω) ↦ hW.localItoIntegral H t p.2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let W' : ℝ≥0 → Ω₀ × Ω → ℝ := fun t p ↦ W t p.2
  let H' : ℝ≥0 → Ω₀ × Ω → ℝ := fun t p ↦ H t p.2
  let hW' := hW.prod_left mΩ₀ μ₀
  have hc' : ∀ᵐ p ∂(μ₀.prod P), Continuous (fun t ↦ W' t p) :=
    measurePreserving_snd.quasiMeasurePreserving.ae hc
  have hH' : LocallyBrownianIntegrable (ℱ.productInit mΩ₀) (μ₀.prod P) H' := hH.prod_left μ₀
  obtain ⟨τ, hτ_loc, -, -, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  have hτ_stop (n : ℕ) : stoppedProcess (hW.localItoIntegral H) (τ n) ≡ᵐ[P]
      hW.itoIntegral (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0) :=
    hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH (hτ_loc.isStoppingTime n)
      (hτ_bi n)
  let τ' (n : ℕ) (p : Ω₀ × Ω) : WithTop ℝ≥0 := τ n p.2
  have hτ'_st (n : ℕ) : IsStoppingTime (ℱ.productInit mΩ₀) (τ' n) := fun t ↦ by
    have hst : MeasurableSet[ℱ t] {ω | τ n ω ≤ t} := hτ_loc.isStoppingTime n t
    have hpre : {p : Ω₀ × Ω | τ' n p ≤ t} = Prod.snd ⁻¹' {ω | τ n ω ≤ t} := by
      ext p; simp [τ']
    rw [hpre]
    exact @measurable_snd Ω₀ Ω mΩ₀ (ℱ t) _ hst
  have hτ'_top : ∀ᵐ p ∂(μ₀.prod P), Tendsto (fun n ↦ τ' n p) atTop (𝓝 ⊤) :=
    (measurePreserving_snd (μ := μ₀) (ν := P)).quasiMeasurePreserving.ae hτ_loc.tendsto_top
  refine indist_of_ae_eq_before_lifetimes hτ'_top fun n ↦ ?_
  let Hn (t : ℝ≥0) (ω : Ω) : ℝ := if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0
  let H'n (t : ℝ≥0) (p : Ω₀ × Ω) : ℝ := if (t : WithTop ℝ≥0) ≤ τ' n p then H' t p else 0
  have hH'n_eq : H'n = fun t (p : Ω₀ × Ω) ↦ Hn t p.2 := by
    ext t p; simp [H'n, Hn, τ', H']
  have hstop_lhs : stoppedProcess (hW'.localItoIntegral H') (τ' n) ≡ᵐ[μ₀.prod P]
      hW'.itoIntegral H'n :=
    hW'.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc' hH' (hτ'_st n)
      (hH'n_eq ▸ (hτ_bi n).prod_left μ₀)
  have hito_lift : hW'.itoIntegral H'n ≡ᵐ[μ₀.prod P] fun t (p : Ω₀ × Ω) ↦ hW.itoIntegral Hn t p.2 :=
    hH'n_eq ▸ hW.itoIntegral_prod_left_indist hc (hτ_bi n) μ₀
  have hstop_rhs : (fun t (p : Ω₀ × Ω) ↦ stoppedProcess (hW.localItoIntegral H) (τ n) t p.2) ≡ᵐ[
      μ₀.prod P] fun t (p : Ω₀ × Ω) ↦ hW.itoIntegral Hn t p.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae (hτ_stop n)
  filter_upwards [hstop_lhs, hito_lift, hstop_rhs] with p h1 h2 h3 t ht
  have hs1 : stoppedProcess (hW'.localItoIntegral H') (τ' n) t p = hW'.itoIntegral H'n t p := h1 t
  have hs2 : hW'.itoIntegral H'n t p = hW.itoIntegral Hn t p.2 := h2 t
  have hs3 : stoppedProcess (hW.localItoIntegral H) (τ n) t p.2 = hW.itoIntegral Hn t p.2 := h3 t
  have ht' : (t : WithTop ℝ≥0) ≤ τ n p.2 := ht
  rw [stoppedProcess_eq_of_le (show (t : WithTop ℝ≥0) ≤ τ' n p from ht')] at hs1
  rw [stoppedProcess_eq_of_le ht'] at hs3
  exact hs1.trans (hs2.trans hs3.symm)

/-- Lifting the Doléans–Dade stochastic exponential along `Prod.snd` agrees up to
`(μ₀.prod P)`-indistinguishability with evaluating `hW.stochasticExp H` on the second
coordinate. -/
theorem stochasticExp_prod_left_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] :
    (hW.prod_left mΩ₀ μ₀).stochasticExp (fun t (p : Ω₀ × Ω) ↦ H t p.2) ≡ᵐ[μ₀.prod P]
      fun t (p : Ω₀ × Ω) ↦ hW.stochasticExp H t p.2 := by
  filter_upwards [hW.localItoIntegral_prod_left_indist hc hH μ₀] with p hp t
  rw [stochasticExp_apply, stochasticExp_apply, hp t, itoQuadVar_apply, itoQuadVar_apply]

end TauCeti.Probability.IsFilteredPreBrownianReal

namespace ProbabilityTheory

variable {ι Ω₀ Ω : Type*} {mΩ₀ : MeasurableSpace Ω₀} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- An independent filtered pre-Brownian family `(B, ℱ, P)` remains an independent filtered
pre-Brownian family when lifted to `(Ω₀ × Ω, ℱ.productInit mΩ₀, μ₀.prod P)`. -/
theorem IsFilteredIndepPreBrownian.prod_left (hB : IsFilteredIndepPreBrownian ℱ B P)
    (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] :
    IsFilteredIndepPreBrownian (ℱ.productInit mΩ₀) (fun i t (p : Ω₀ × Ω) ↦ B i t p.2)
      (μ₀.prod P) := by
  have := hB.isProbabilityMeasure
  refine ⟨inferInstance, fun i ↦
      ((hB.coord_isFilteredPreBrownianReal i).prod_left mΩ₀ μ₀).toIsPreBrownianReal,
    fun i t ↦ (((hB.2.2.1 i t).stronglyMeasurable).productInit_snd mΩ₀).measurable,
    fun s t hst ↦ ⟨?_, ?_⟩⟩
  · have hi := (hB.2.2.2 hst).1
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S f hf
    have hpre (i : ι) :
        (fun p : Ω₀ × Ω ↦ B i t p.2 - B i s p.2) ⁻¹' f i =
          Prod.snd ⁻¹' ((fun ω ↦ B i t ω - B i s ω) ⁻¹' f i) := rfl
    have hpre_inter :
        (⋂ i ∈ S, (fun p : Ω₀ × Ω ↦ B i t p.2 - B i s p.2) ⁻¹' f i) =
          Prod.snd ⁻¹' (⋂ i ∈ S, (fun ω ↦ B i t ω - B i s ω) ⁻¹' f i) := by
      ext p; simp
    have hmeas_inc (i : ι) : Measurable[mΩ] (fun ω ↦ B i t ω - B i s ω) :=
      ((hB.2.2.1 i t).mono (ℱ.le t) le_rfl).sub ((hB.2.2.1 i s).mono (ℱ.le s) le_rfl)
    have hset_meas : MeasurableSet[mΩ] (⋂ i ∈ S, (fun ω ↦ B i t ω - B i s ω) ⁻¹' f i) :=
      Finset.measurableSet_biInter S fun i hiS ↦ hmeas_inc i (hf i hiS)
    rw [hpre_inter,
      (measurePreserving_snd (μ := μ₀) (ν := P)).measure_preimage hset_meas.nullMeasurableSet]
    have hrhs : (∏ i ∈ S, (μ₀.prod P) ((fun p : Ω₀ × Ω ↦ B i t p.2 - B i s p.2) ⁻¹' f i)) =
        ∏ i ∈ S, P ((fun ω ↦ B i t ω - B i s ω) ⁻¹' f i) := by
      refine Finset.prod_congr rfl fun i hiS ↦ ?_
      rw [hpre i]
      exact (measurePreserving_snd (μ := μ₀) (ν := P)).measure_preimage
        (hmeas_inc i (hf i hiS)).nullMeasurableSet
    rw [hrhs]
    exact hi S hf
  · have hm : MeasurableSpace.comap (fun ω i ↦ B i t ω - B i s ω) inferInstance ≤ mΩ := by
      have hm_eval : Measurable[mΩ] (fun ω i ↦ B i t ω - B i s ω) :=
        measurable_pi_iff.mpr fun i ↦
          ((hB.2.2.1 i t).mono (ℱ.le t) le_rfl).sub ((hB.2.2.1 i s).mono (ℱ.le s) le_rfl)
      exact hm_eval.comap_le
    have hcomp : MeasurableSpace.comap (fun (p : Ω₀ × Ω) i ↦ B i t p.2 - B i s p.2) inferInstance =
        (MeasurableSpace.comap (fun ω i ↦ B i t ω - B i s ω) inferInstance).comap
          (Prod.snd : Ω₀ × Ω → Ω) := by
      rw [MeasurableSpace.comap_comp]; rfl
    rw [hcomp]
    exact Filtration.indep_comap_snd_productInit μ₀ hm (hB.2.2.2 hst).2

/-- On `MultiWienerSpace κ`, the coordinate Brownian motions `multiWienerCoord` form a
filtered independent pre-Brownian family relative to `multiWienerFiltration κ` under
`multiWienerMeasure κ`. -/
theorem isFilteredIndepPreBrownian_multiWienerSpace {κ : Type*} [Fintype κ] :
    IsFilteredIndepPreBrownian (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) := by
  refine ⟨inferInstance,
    fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
    fun k ↦ adapted_multiWienerCoord k, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  refine indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst) ?_
  have hm_vec : Measurable[
      ⨆ k : κ, MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance]
      (fun ω k ↦ multiWienerCoord k t ω - multiWienerCoord k s ω) :=
    (@measurable_pi_iff (MultiWienerSpace κ) κ (fun _ ↦ ℝ)
      (⨆ k : κ, MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance) _ _).mpr fun k ↦
      Measurable.mono (comap_measurable (multiWienerCoord k t - multiWienerCoord k s))
        (le_iSup (fun j : κ ↦ MeasurableSpace.comap
          (multiWienerCoord j t - multiWienerCoord j s) inferInstance) k) le_rfl
  exact hm_vec.comap_le

end ProbabilityTheory

/-! ### 3. Domain-authentic positive and negative witnesses -/

namespace ProbabilityTheory

/-- **Positive witness**: equipping `ℝ × MultiWienerSpace (Fin 2)` with
`(gaussianReal 0 1).prod (multiWienerMeasure (Fin 2))` and `Filtration.productInit` yields an
initial standard normal random variable `X₀ ~ N(0, 1)` independent of the lifted Brownian Itô
integral of the unit integrand `H ≡ 1`, while preserving the lifted `IsFilteredIndepPreBrownian`
structure. -/
theorem exists_productInit_independent_initial_itoIntegral :
    ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : @Measure Ω₀ mΩ₀)
      (_ : @IsProbabilityMeasure Ω₀ mΩ₀ μ₀)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 2 → ℝ≥0 → Ω → ℝ)
      (X₀ : Ω₀ → ℝ) (H : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω₀ ∧ Nontrivial Ω ∧
      HasLaw X₀ (gaussianReal 0 1) μ₀ ∧
      H = (fun _ _ ↦ 1) ∧
      StronglyMeasurable[(ℱ.productInit mΩ₀) 0] (fun p : Ω₀ × Ω ↦ X₀ p.1) ∧
      IsFilteredIndepPreBrownian (ℱ.productInit mΩ₀)
        (fun i t (p : Ω₀ × Ω) ↦ B i t p.2) (μ₀.prod P) ∧
      ∃ (hW0 : IsFilteredPreBrownianReal ℱ (B 0) P),
        IndepFun (fun p : Ω₀ × Ω ↦ X₀ p.1)
          (fun p : Ω₀ × Ω ↦ (hW0.prod_left mΩ₀ μ₀).itoIntegral
            (fun t q ↦ H t q.2) 1 p) (μ₀.prod P) := by
  let Ω₀ := ℝ
  let μ₀ : Measure Ω₀ := gaussianReal 0 1
  let Ω := MultiWienerSpace (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2)
  let B := multiWienerCoord (κ := Fin 2)
  have hntΩ : Nontrivial Ω :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0 0) h)⟩
  let hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_multiWienerSpace
  let hW0 : IsFilteredPreBrownianReal ℱ (B 0) P := hB.coord_isFilteredPreBrownianReal 0
  let X₀ : Ω₀ → ℝ := id
  let H : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 1
  have hlawX0 : HasLaw X₀ (gaussianReal 0 1) μ₀ :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hH : BrownianIntegrable ℱ P H :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  refine ⟨Ω₀, inferInstance, μ₀, inferInstance, Ω, inferInstance, P, inferInstance,
    ℱ, B, X₀, H, inferInstance, hntΩ, hlawX0, rfl,
    stronglyMeasurable_productInit_fst ℱ measurable_id.stronglyMeasurable 0,
    hB.prod_left inferInstance μ₀, hW0, ?_⟩
  have hc0 : ∀ᵐ ω ∂P, Continuous (fun t ↦ B 0 t ω) :=
    .of_forall (continuous_multiWienerCoord 0)
  have hind_base : IndepFun (fun p : Ω₀ × Ω ↦ X₀ p.1)
      (fun p : Ω₀ × Ω ↦ hW0.itoIntegral H 1 p.2) (μ₀.prod P) :=
    indepFun_fst_snd_prod measurable_id
      ((hW0.isBrownianItoIntegral_itoIntegral hc0 hH).memLp
        1).aestronglyMeasurable.measurable_mk |>.congr .rfl <|
      measurePreserving_snd.quasiMeasurePreserving.ae
        (((hW0.isBrownianItoIntegral_itoIntegral hc0 hH).memLp
          1).aestronglyMeasurable.ae_eq_mk.symm)
  exact hind_base.congr .rfl
    ((hW0.itoIntegral_prod_left_indist hc0 hH μ₀).ae_eq_eval 1).symm

/-- **Negative witness**: on `SingleWienerSpace`, enlarging the natural Brownian filtration `ℱ₀`
by the terminal coordinate `W 1` (`ℱ t = ℱ₀ t ⊔ σ(W 1)`) preserves `Adapted ℱ W` yet breaks
`IsFilteredPreBrownianReal` (the increment `W 1 - W 0` becomes `ℱ 0`-measurable despite having
variance `1 ≠ 0`). -/
theorem exists_not_isFilteredPreBrownianReal_terminal_enlargement :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ₀ ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsFilteredPreBrownianReal ℱ₀ W P ∧
      (∀ t : ℝ≥0, ℱ t = ℱ₀ t ⊔ MeasurableSpace.comap (W 1) inferInstance) ∧
      Adapted ℱ W ∧ ¬ IsFilteredPreBrownianReal ℱ W P := by
  let Ω := SingleWienerSpace
  let P : Measure Ω := stdWienerInfinitePi
  let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
  let ℱ₀ : Filtration ℝ≥0 inferInstance := singleWienerFiltration
  let ℱ : Filtration ℝ≥0 inferInstance :=
    { seq t := ℱ₀ t ⊔ MeasurableSpace.comap (W 1) inferInstance
      mono' _ _ hst := sup_le_sup (ℱ₀.mono hst) le_rfl
      le' t := sup_le (ℱ₀.le t) (measurable_gluedWienerProcess 1).comap_le }
  have hnt : Nontrivial Ω :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : Ω ↦ f 0 0) h)⟩
  have hadapt : Adapted ℱ W := fun t ↦
    (isFilteredPreBrownianReal_singleGluedWiener.adapted t).mono le_sup_left le_rfl
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ₀, ℱ, W, hnt,
    isFilteredPreBrownianReal_singleGluedWiener, fun _ ↦ rfl, hadapt, fun hW ↦ ?_⟩
  have hind := hW.indep_sub (zero_le : (0 : ℝ≥0) ≤ 1)
  have hm_W1 : Measurable[ℱ 0] (W 1) :=
    (measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl
  have hm_inc : Measurable[ℱ 0] (W 1 - W 0) :=
    hm_W1.sub ((hadapt 0).mono (ℱ.mono (zero_le : (0 : ℝ≥0) ≤ 0)) le_rfl)
  have hself : IndepFun (fun ω ↦ W 1 ω - W 0 ω) (fun ω ↦ W 1 ω - W 0 ω) P :=
    (IndepFun_iff_Indep _ _ P).mpr (indep_of_indep_of_le_right hind hm_inc.comap_le)
  have hlaw : HasLaw (fun ω ↦ W 1 ω - W 0 ω) (gaussianReal 0 1) P := by
    have h := hW.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ 1)
    rw [tsub_zero] at h
    exact h
  have hm_sub : AEStronglyMeasurable (fun ω ↦ W 1 ω - W 0 ω) P :=
    (((hadapt 1).mono (ℱ.le 1) le_rfl).sub
      ((hadapt 0).mono (ℱ.le 0) le_rfl)).aestronglyMeasurable
  have hmean : ∫ ω, (W 1 ω - W 0 ω) ∂P = 0 := by
    simpa only [Function.comp_def, id_eq] using
      (hlaw.integral_comp (f := id) (by fun_prop)).trans integral_id_gaussianReal
  have hmul : ∫ ω, (W 1 ω - W 0 ω) * (W 1 ω - W 0 ω) ∂P = 0 := by
    rw [hself.integral_fun_mul_eq_mul_integral hm_sub hm_sub, hmean, mul_zero]
  have hvar : ∫ ω, (W 1 ω - W 0 ω) * (W 1 ω - W 0 ω) ∂P = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
    have heq_sq : ∫ ω, (W 1 ω - W 0 ω) * (W 1 ω - W 0 ω) ∂P =
        ∫ x : ℝ, (x - 0) ^ 2 ∂(gaussianReal 0 1) := by
      rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp [sq]
    simpa [heq_sq] using hv
  linarith

end ProbabilityTheory
