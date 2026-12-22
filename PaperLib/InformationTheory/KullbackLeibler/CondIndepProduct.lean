module

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Kernel.CondDistrib

import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Measure-Level Triple Conditional Mutual Information, Chain Rule, and Density Representation

This module develops the conditional-independence product measure
`InformationTheory.condIndepProduct` on triple product measurable spaces
$\alpha \times \beta \times \gamma$ (where $\alpha$ and $\beta$ are nonempty standard Borel spaces
and $\gamma$ is an arbitrary measurable space), factors measure-level conditional mutual information
`InformationTheory.condIndepMutualInfo` directly onto the canonical
`InformationTheory.condMutualInfoRV`, proves invariance under coordinatewise measurable embeddings
and strictly monotone transformations, and establishes the Bochner log-density ratio integral
representation against $\sigma$-finite product reference measures.

Following Lean's right-associative product convention $\alpha \times \beta \times \gamma =
\alpha \times (\beta \times \gamma)$, a triple $p : \alpha \times \beta \times \gamma$ has first
coordinate $p_1 : \alpha$ ($X$), second coordinate $p_{2,1} : \beta$ ($Y$), and third
(conditioning) coordinate $p_{2,2} : \gamma$ ($Z$).

## Main declarations

* `InformationTheory.condIndepProduct`, `InformationTheory.condIndepMutualInfo`,
  `InformationTheory.condIndepMutualInfo_eq_condMutualInfoRV`,
  `InformationTheory.condIndepMutualInfo_map_eq_condMutualInfoRV`: conditional-independence
  product measure $\mu^{\mathrm{ci}}$ reassembling the conditional marginals of $p_1$ and $p_{2,1}$
  given $p_{2,2}$, measure-level conditional mutual information factored onto
  `InformationTheory.condMutualInfoRV`, its KL divergence characterization
  $D(\mu \Vert \mu^{\mathrm{ci}})$, and pushforward identification with `condMutualInfoRV`.
* `InformationTheory.map_fst_snd_snd_condIndepProduct`,
  `InformationTheory.snd_condIndepProduct`, `InformationTheory.map_snd_snd_condIndepProduct`:
  exact preservation of the $(X, Z)$, $(Y, Z)$, and $Z$ marginals by `condIndepProduct`.
* `InformationTheory.condIndepMutualInfo_eq_zero_iff`,
  `InformationTheory.condIndepProduct_map_swap₁₂`, `InformationTheory.condIndepMutualInfo_swap₁₂`:
  characterization of vanishing conditional mutual information and symmetry in the first two
  coordinates.
* `InformationTheory.mutualInfo_eq_add_condIndepMutualInfo`,
  `InformationTheory.condIndepMutualInfo_le_mutualInfo`,
  `InformationTheory.toReal_condIndepMutualInfo_eq_sub`,
  `InformationTheory.condIndepMutualInfo_prod`, `InformationTheory.condIndepProduct_prod`:
  unconditional chain rule $I(X; (Y, Z)) = I(X; Z) + I(X; Y \mid Z)$ in $\mathbb{R}_{\ge 0}^\infty$,
  finite-valued real subtraction formula, and vanishing on triple product measures.
* `InformationTheory.condIndepProduct_map_of_measurableEmbedding`,
  `InformationTheory.condIndepMutualInfo_map_of_measurableEmbedding`,
  `InformationTheory.condIndepMutualInfo_map_prodCongr`,
  `InformationTheory.condIndepMutualInfo_map_strictMono`,
  `InformationTheory.condMutualInfoRV_comp_of_measurableEmbedding`,
  `InformationTheory.condMutualInfoRV_comp_strictMono`: exact invariance under coordinatewise
  measurable embeddings, measurable equivalences, and strictly monotone real transformations.
* `InformationTheory.condIndepProduct_withDensity_eq`,
  `InformationTheory.toReal_condIndepMutualInfo_withDensity`: explicit marginal-product density of
  `condIndepProduct` and Bochner log-density ratio integral representation of conditional mutual
  information with respect to $\sigma$-finite product reference measures.
* `InformationTheory.xorTripleBoolMeasure`,
  `InformationTheory.condIndepMutualInfo_xorTripleBoolMeasure`,
  `InformationTheory.exists_condIndepMutualInfo_pos_and_zero`: domain-authentic
  conditional-independence and parity-synergy witnesses on `Bool × Bool × Bool` under standard
  Lean axioms.

## References

* Ari Pakman, Amin Nejatbakhsh, Dar Gilboa, Abdullah Makkeh, Luca Mazzucato, et al., *Estimating
  the Unique Information of Continuous Variables*, arXiv:2102.00218 (2021) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

section DefsAndMarginals

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
  [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]

/-- The **conditional-independence product measure** associated with a finite measure $\mu$ on
$\alpha \times \beta \times \gamma$, obtained by coupling the third marginal
$(p \mapsto p_{2,2})_\# \mu$ with the fibrewise product of the regular conditional distributions
of $p_1$ given $p_{2,2}$ and of $p_{2,1}$ given $p_{2,2}$, and reordering $(z, (x, y)) \mapsto
(x, y, z)$. -/
noncomputable def condIndepProduct (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    Measure (α × β × γ) :=
  ((μ.map fun p ↦ p.2.2) ⊗ₘ
      (condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ ×ₖ
        condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ)).map
    fun q : γ × (α × β) ↦ (q.2.1, q.2.2, q.1)

/-- Definitional unfolding of `condIndepProduct` as the reordered composition-product of the third
marginal with the product of the two regular conditional distributions. -/
theorem condIndepProduct_def (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    condIndepProduct μ =
      ((μ.map fun p ↦ p.2.2) ⊗ₘ
          (condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ ×ₖ
            condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ)).map
        fun q : γ × (α × β) ↦ (q.2.1, q.2.2, q.1) :=
  (rfl)

/-- The conditional-independence product of a finite measure is finite. -/
instance instIsFiniteMeasureCondIndepProduct (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (condIndepProduct μ) := by
  rw [condIndepProduct_def]
  infer_instance

/-- The conditional-independence product of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureCondIndepProduct (μ : Measure (α × β × γ))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (condIndepProduct μ) := by
  rw [condIndepProduct_def]
  have hZ : IsProbabilityMeasure (μ.map fun p ↦ p.2.2) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma condIndepProduct_prod₃ (μ : Measure (α × β × γ)) [IsFiniteMeasure μ]
    {s : Set α} {t : Set β} {u : Set γ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hu : MeasurableSet u) :
    condIndepProduct μ (s ×ˢ t ×ˢ u) =
      ∫⁻ z in u,
        condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ z s *
          condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ z t
        ∂(μ.map fun p ↦ p.2.2) := by
  rw [condIndepProduct_def, Measure.map_apply (by fun_prop) (hs.prod (ht.prod hu))]
  have hpre :
      (fun q : γ × (α × β) ↦ (q.2.1, q.2.2, q.1)) ⁻¹' (s ×ˢ t ×ˢ u) = u ×ˢ (s ×ˢ t) := by
    ext ⟨z, x, y⟩
    simp only [Set.mem_preimage, Set.mem_prod]
    tauto
  rw [hpre, Measure.compProd_apply (hu.prod (hs.prod ht))]
  have h_ind : ∀ z : γ,
      (condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ ×ₖ
          condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ) z (Prod.mk z ⁻¹' (u ×ˢ (s ×ˢ t))) =
        u.indicator
          (fun z' ↦ condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ z' s *
            condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ z' t) z := by
    intro z
    by_cases hz : z ∈ u
    · have hp : Prod.mk z ⁻¹' (u ×ˢ (s ×ˢ t)) = s ×ˢ t := by
        ext ⟨x, y⟩
        simp [hz]
      rw [hp, Set.indicator_of_mem hz, Kernel.prod_apply, Measure.prod_prod]
    · have hp : Prod.mk z ⁻¹' (u ×ˢ (s ×ˢ t)) = ∅ := by
        ext ⟨x, y⟩
        simp [hz]
      rw [hp, Set.indicator_of_notMem hz, measure_empty]
  simp_rw [h_ind]
  exact lintegral_indicator hu _

/-- The conditional-independence product of the zero measure is the zero measure. -/
@[simp, grind =]
theorem condIndepProduct_zero : condIndepProduct (0 : Measure (α × β × γ)) = 0 := by
  simp [condIndepProduct_def]

/-- `condIndepProduct` preserves the joint marginal of the first and third coordinates $(X, Z)$. -/
@[simp, grind =]
theorem map_fst_snd_snd_condIndepProduct (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    (condIndepProduct μ).map (fun p ↦ (p.1, p.2.2)) = μ.map fun p ↦ (p.1, p.2.2) := by
  refine Measure.ext_prod fun {s u} hs hu ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod hu)]
  have hpre : (fun p : α × β × γ ↦ (p.1, p.2.2)) ⁻¹' (s ×ˢ u) = s ×ˢ Set.univ ×ˢ u := by
    ext ⟨x, y, z⟩
    simp
  rw [hpre, condIndepProduct_prod₃ μ hs MeasurableSet.univ hu]
  simp only [measure_univ, mul_one]
  have hcp := compProd_map_condDistrib (μ := μ) (X := fun p ↦ p.2.2) (Y := fun p ↦ p.1)
    (by fun_prop) (by fun_prop)
  have happ := congrArg (fun ν : Measure (γ × α) ↦ ν (u ×ˢ s)) hcp
  rw [Measure.compProd_apply_prod hu hs] at happ
  rw [happ, Measure.map_apply (by fun_prop) (hu.prod hs),
    Measure.map_apply (by fun_prop) (hs.prod hu)]
  congr 1
  ext ⟨x, y, z⟩
  simp [and_comm]

/-- `condIndepProduct` preserves the joint marginal `.snd` of the second and third coordinates
$(Y, Z)$. -/
@[simp, grind =]
theorem snd_condIndepProduct (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    (condIndepProduct μ).snd = μ.snd := by
  refine Measure.ext_prod fun {t u} ht hu ↦ ?_
  rw [Measure.snd_apply (ht.prod hu)]
  have hpre : Prod.snd ⁻¹' (t ×ˢ u) = (Set.univ : Set α) ×ˢ t ×ˢ u := by
    ext ⟨x, y, z⟩
    simp
  rw [hpre, condIndepProduct_prod₃ μ MeasurableSet.univ ht hu]
  simp only [measure_univ, one_mul]
  have hcp := compProd_map_condDistrib (μ := μ) (X := fun p ↦ p.2.2) (Y := fun p ↦ p.2.1)
    (by fun_prop) (by fun_prop)
  have happ := congrArg (fun ν : Measure (γ × β) ↦ ν (u ×ˢ t)) hcp
  rw [Measure.compProd_apply_prod hu ht] at happ
  rw [happ, Measure.map_apply (by fun_prop) (hu.prod ht), Measure.snd_apply (ht.prod hu)]
  congr 1
  ext ⟨x, y, z⟩
  simp [and_comm]

/-- `condIndepProduct` preserves the third (conditioning) coordinate marginal. -/
@[simp, grind =]
theorem map_snd_snd_condIndepProduct (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    (condIndepProduct μ).map (fun p ↦ p.2.2) = μ.map fun p ↦ p.2.2 := by
  refine Measure.ext fun u hu ↦ ?_
  rw [Measure.map_apply (by fun_prop) hu, Measure.map_apply (by fun_prop) hu]
  have hpre : (fun p : α × β × γ ↦ p.2.2) ⁻¹' u = Prod.snd ⁻¹' (Prod.snd ⁻¹' u) := rfl
  rw [hpre, ← Measure.snd_apply (measurable_snd hu), snd_condIndepProduct,
    Measure.snd_apply (measurable_snd hu)]

/-- The **conditional mutual information** $I(\mu_1; \mu_2 \mid \mu_3)$ of a finite joint measure
$\mu$ on $\alpha \times \beta \times \gamma$, factored directly onto the canonical
`InformationTheory.condMutualInfoRV` applied to the coordinate projections. -/
noncomputable def condIndepMutualInfo (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] : ℝ≥0∞ :=
  condMutualInfoRV (fun p : α × β × γ ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ

/-- `condIndepMutualInfo μ` coincides definitionally with the canonical `condMutualInfoRV` applied
to the coordinate projections on `α × β × γ`. -/
theorem condIndepMutualInfo_eq_condMutualInfoRV (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    condIndepMutualInfo μ =
      condMutualInfoRV (fun p : α × β × γ ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ :=
  (rfl)

private lemma klDiv_map_measurableEquiv' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Relative-entropy characterization of `condIndepMutualInfo` as
`klDiv μ (condIndepProduct μ)`. -/
theorem condIndepMutualInfo_def (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    condIndepMutualInfo μ = klDiv μ (condIndepProduct μ) := by
  let e : (γ × (α × β)) ≃ᵐ (α × β × γ) :=
    { toEquiv :=
        { toFun := fun q ↦ (q.2.1, q.2.2, q.1)
          invFun := fun p ↦ (p.2.2, (p.1, p.2.1))
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      measurable_toFun := by dsimp; fun_prop
      measurable_invFun := by dsimp; fun_prop }
  rw [condIndepMutualInfo_eq_condMutualInfoRV,
    condMutualInfoRV_eq_klDiv_compProd measurable_fst.aemeasurable
      measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable,
    condIndepProduct_def, ← klDiv_map_measurableEquiv' _ _ e]
  congr 1
  rw [Measure.map_map e.measurable (by fun_prop)]
  exact Measure.map_id

/-- The conditional mutual information of the zero measure is zero. -/
@[simp, grind =]
theorem condIndepMutualInfo_zero : condIndepMutualInfo (0 : Measure (α × β × γ)) = 0 := by
  rw [condIndepMutualInfo_eq_condMutualInfoRV, condMutualInfoRV_zero_measure]

/-- Identification of measure-level `condIndepMutualInfo` on the joint pushforward law
`(X, Y, Z)_\# P` with the canonical kernel-disintegration conditional mutual information
`condMutualInfoRV X Y Z P`. -/
theorem condIndepMutualInfo_map_eq_condMutualInfoRV {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condIndepMutualInfo (P.map fun ω ↦ (X ω, Y ω, Z ω)) = condMutualInfoRV X Y Z P := by
  rw [condIndepMutualInfo_eq_condMutualInfoRV, condMutualInfoRV_def, condMutualInfoRV_def]
  have hmap : (P.map fun ω ↦ (X ω, Y ω, Z ω)).map (fun p : α × β × γ ↦ (p.2.2, (p.1, p.2.1))) =
      P.map fun ω ↦ (Z ω, (X ω, Y ω)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk (hY.prodMk hZ))]
    rfl
  have hcongr : ∀ {m₁ m₂ : Measure (γ × (α × β))} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂],
      m₁ = m₂ →
        (∫⁻ z, mutualInfo (m₁.condKernel z) ∂m₁.fst) =
          ∫⁻ z, mutualInfo (m₂.condKernel z) ∂m₂.fst := by
    rintro m₁ _ _ _ rfl
    rfl
  exact hcongr hmap

end DefsAndMarginals

section CondIndepAndSymmetry

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
  [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]

/-- For a finite measure $\mu$ on $\alpha \times \beta \times \gamma$, the conditional mutual
information vanishes if and only if $\mu$ equals its conditional-independence product measure. -/
@[simp, grind =]
theorem condIndepMutualInfo_eq_zero_iff {μ : Measure (α × β × γ)} [IsFiniteMeasure μ] :
    condIndepMutualInfo μ = 0 ↔ μ = condIndepProduct μ := by
  rw [condIndepMutualInfo_def, klDiv_eq_zero_iff]

private def swap₁₂Equiv : (α × β × γ) ≃ᵐ (β × α × γ) where
  toEquiv :=
    { toFun := fun p ↦ (p.2.1, p.1, p.2.2)
      invFun := fun q ↦ (q.2.1, q.1, q.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

/-- Swapping the first two coordinates $(x, y, z) \mapsto (y, x, z)$ commutes with
`condIndepProduct`. -/
theorem condIndepProduct_map_swap₁₂ (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    condIndepProduct (μ.map fun p ↦ (p.2.1, p.1, p.2.2)) =
      (condIndepProduct μ).map fun p ↦ (p.2.1, p.1, p.2.2) := by
  let sw : α × β × γ → β × α × γ := fun p ↦ (p.2.1, p.1, p.2.2)
  have hsw : Measurable sw := by fun_prop
  have hμ₃ : (μ.map sw).map (fun q ↦ q.2.2) = μ.map fun p ↦ p.2.2 := by
    rw [Measure.map_map (by fun_prop) hsw]
    rfl
  have hcd₁ :
      condDistrib (fun q : β × α × γ ↦ q.1) (fun q ↦ q.2.2) (μ.map sw) =ᵐ[μ.map fun p ↦ p.2.2]
        condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ := by
    exact condDistrib_map (ν := μ) (f := sw)
      (X := fun q ↦ q.2.2) (Y := fun q ↦ q.1)
      (measurable_snd.comp measurable_snd).aemeasurable measurable_fst.aemeasurable
      hsw.aemeasurable
  have hcd₂ :
      condDistrib (fun q : β × α × γ ↦ q.2.1) (fun q ↦ q.2.2) (μ.map sw) =ᵐ[μ.map fun p ↦ p.2.2]
        condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ := by
    exact condDistrib_map (ν := μ) (f := sw)
      (X := fun q ↦ q.2.2) (Y := fun q ↦ q.2.1)
      (measurable_snd.comp measurable_snd).aemeasurable
      (measurable_fst.comp measurable_snd).aemeasurable hsw.aemeasurable
  refine Measure.ext_prod₃_iff.2 fun {t s u} ht hs hu ↦ ?_
  rw [condIndepProduct_prod₃ (μ.map sw) ht hs hu, hμ₃,
    Measure.map_apply hsw (ht.prod (hs.prod hu))]
  have hpre : sw ⁻¹' (t ×ˢ s ×ˢ u) = s ×ˢ t ×ˢ u := by
    ext ⟨x, y, z⟩
    simp [sw, and_left_comm]
  rw [hpre, condIndepProduct_prod₃ μ hs ht hu]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hcd₁, ae_restrict_of_ae hcd₂] with z hz₁ hz₂
  rw [hz₁, hz₂, mul_comm]

/-- Conditional mutual information is unconditionally symmetric under swapping the first two
coordinates $(x, y, z) \mapsto (y, x, z)$ of any finite measure. -/
theorem condIndepMutualInfo_swap₁₂ (μ : Measure (α × β × γ)) [IsFiniteMeasure μ] :
    condIndepMutualInfo (μ.map fun p ↦ (p.2.1, p.1, p.2.2)) = condIndepMutualInfo μ := by
  rw [condIndepMutualInfo_def, condIndepProduct_map_swap₁₂, condIndepMutualInfo_def]
  exact klDiv_map_measurableEquiv' μ (condIndepProduct μ) swap₁₂Equiv

end CondIndepAndSymmetry

section ChainRule

variable {α β γ Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
  [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]

/-- **Unconditional chain rule for mutual information**: for any probability measure $\mu$ on
$\alpha \times \beta \times \gamma = \alpha \times (\beta \times \gamma)$,
$I(X; (Y, Z)) = I(X; Z) + I(X; Y \mid Z)$ in $\mathbb{R}_{\ge 0}^\infty$, with no finiteness or
absolute-continuity hypotheses. -/
theorem mutualInfo_eq_add_condIndepMutualInfo (μ : Measure (α × β × γ)) [IsProbabilityMeasure μ] :
    mutualInfo μ = mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) + condIndepMutualInfo μ := by
  have h := mutualInfoRV_prod_right_eq_add (P := μ)
    (X := fun p : α × β × γ ↦ p.1) (Y := fun p ↦ p.2.1) (Z := fun p ↦ p.2.2)
    measurable_fst.aemeasurable measurable_snd.fst.aemeasurable measurable_snd.snd.aemeasurable
  rw [mutualInfoRV_def, mutualInfoRV_def] at h
  have hid : (fun p : α × β × γ ↦ (p.1, (p.2.1, p.2.2))) = id := rfl
  rw [hid, Measure.map_id] at h
  exact h

/-- Conditional mutual information $I(X; Y \mid Z)$ never exceeds the joint mutual information
$I(X; (Y, Z))$. -/
theorem condIndepMutualInfo_le_mutualInfo (μ : Measure (α × β × γ)) [IsProbabilityMeasure μ] :
    condIndepMutualInfo μ ≤ mutualInfo μ := by
  rw [mutualInfo_eq_add_condIndepMutualInfo]
  exact le_add_self

/-- Real subtraction form of the chain rule: when $I(X; (Y, Z)) < \infty$, the real-valued
conditional mutual information equals $(I(X; (Y, Z))).\mathrm{toReal} -
(I(X; Z)).\mathrm{toReal}$. -/
theorem toReal_condIndepMutualInfo_eq_sub {μ : Measure (α × β × γ)} [IsProbabilityMeasure μ]
    (hfin : mutualInfo μ ≠ ∞) :
    (condIndepMutualInfo μ).toReal =
      (mutualInfo μ).toReal - (mutualInfo (μ.map fun p ↦ (p.1, p.2.2))).toReal := by
  have h_eq := mutualInfo_eq_add_condIndepMutualInfo μ
  have h1 : mutualInfo (μ.map fun p ↦ (p.1, p.2.2)) ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin ?_
    rw [h_eq]
    exact le_self_add
  have h2 : condIndepMutualInfo μ ≠ ∞ :=
    ne_top_of_le_ne_top hfin (condIndepMutualInfo_le_mutualInfo μ)
  rw [h_eq, ENNReal.toReal_add h1 h2, add_sub_cancel_left]

/-- The conditional mutual information of a triple product of probability measures vanishes. -/
@[simp, grind =]
theorem condIndepMutualInfo_prod (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    condIndepMutualInfo (μ₁.prod (μ₂.prod μ₃)) = 0 := by
  have h := (mutualInfo_eq_add_condIndepMutualInfo (μ₁.prod (μ₂.prod μ₃))).symm
  rw [mutualInfo_prod, add_eq_zero] at h
  exact h.2

/-- The conditional-independence product of a triple product of probability measures is itself. -/
@[simp, grind =]
theorem condIndepProduct_prod (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃] :
    condIndepProduct (μ₁.prod (μ₂.prod μ₃)) = μ₁.prod (μ₂.prod μ₃) :=
  (condIndepMutualInfo_eq_zero_iff.mp (condIndepMutualInfo_prod μ₁ μ₂ μ₃)).symm

end ChainRule

section Invariance

variable {α β γ α' β' γ' Ω : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace α'] [MeasurableSpace β'] [MeasurableSpace γ'] [MeasurableSpace Ω]
  [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
  [StandardBorelSpace α'] [Nonempty α'] [StandardBorelSpace β'] [Nonempty β']

private lemma klDiv_map_of_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {f : X → Y} (hf : MeasurableEmbedding f) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim μ 0, Subsingleton.elim ν 0]
    simp
  · refine le_antisymm (klDiv_map_le μ ν hf.measurable) ?_
    have h := klDiv_map_le (μ.map f) (ν.map f) hf.measurable_invFun
    have hμ : (μ.map f).map hf.invFun = μ := by
      rw [Measure.map_map hf.measurable_invFun hf.measurable, hf.leftInverse_invFun.comp_eq_id,
        Measure.map_id]
    have hν : (ν.map f).map hf.invFun = ν := by
      rw [Measure.map_map hf.measurable_invFun hf.measurable, hf.leftInverse_invFun.comp_eq_id,
        Measure.map_id]
    rwa [hμ, hν] at h

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
  [StandardBorelSpace α'] [Nonempty α'] [StandardBorelSpace β'] [Nonempty β'] in
private lemma condDistrib_map_emb_ae_eq {X X' : Type*}
    [MeasurableSpace X] [MeasurableSpace X']
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace X'] [Nonempty X'] [Nonempty γ]
    (μ : Measure (α × β × γ)) [IsFiniteMeasure μ]
    {proj : α × β × γ → X} {proj' : α' × β' × γ' → X'}
    {fX : X → X'} {f₃ : γ → γ'}
    (hproj : Measurable proj) (hproj' : Measurable proj')
    (hfX : MeasurableEmbedding fX) (hf₃ : MeasurableEmbedding f₃)
    {F : α × β × γ → α' × β' × γ'} (hF : Measurable F)
    (hcommX : ∀ p, proj' (F p) = fX (proj p))
    (hcomm₃ : ∀ p, (F p).2.2 = f₃ p.2.2) :
    condDistrib proj' (fun p' ↦ p'.2.2) (μ.map F) =ᵐ[(μ.map F).map fun p' ↦ p'.2.2]
      ((condDistrib proj (fun p ↦ p.2.2) μ).map fX).comap hf₃.invFun hf₃.measurable_invFun := by
  let η : Kernel γ' X' :=
    ((condDistrib proj (fun p ↦ p.2.2) μ).map fX).comap hf₃.invFun hf₃.measurable_invFun
  have hμ₃' : (μ.map F).map (fun p' ↦ p'.2.2) = (μ.map fun p ↦ p.2.2).map f₃ := by
    rw [Measure.map_map (by fun_prop) hF, Measure.map_map hf₃.measurable (by fun_prop)]
    congr 1
    funext p
    exact hcomm₃ p
  have hμ₃'' : (μ.map F).map (Prod.snd ∘ Prod.snd) = (μ.map fun p ↦ p.2.2).map f₃ := hμ₃'
  refine condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_snd.comp measurable_snd).aemeasurable hproj'.aemeasurable ?_
  refine Measure.ext_prod fun {u' s'} hu' hs' ↦ ?_
  rw [hμ₃'', Measure.compProd_apply_prod hu' hs',
    setLIntegral_map hu' (Kernel.measurable_coe η hs') hf₃.measurable]
  have h_eval : ∀ z : γ,
      η (f₃ z) s' = condDistrib proj (fun p ↦ p.2.2) μ z (fX ⁻¹' s') := fun z ↦ by
    simp [η, Kernel.comap_apply, hf₃.leftInverse_invFun z,
      Kernel.map_apply _ hfX.measurable, Measure.map_apply hfX.measurable hs']
  simp_rw [h_eval]
  have hcp := compProd_map_condDistrib (μ := μ) (X := fun p ↦ p.2.2) (Y := proj)
    (by fun_prop) hproj.aemeasurable
  have happ := congrArg (fun ν : Measure (γ × X) ↦ ν ((f₃ ⁻¹' u') ×ˢ (fX ⁻¹' s'))) hcp
  rw [Measure.compProd_apply_prod (hf₃.measurable hu') (hfX.measurable hs')] at happ
  rw [happ, Measure.map_apply (by fun_prop) (hu'.prod hs'),
    Measure.map_apply hF ((Measurable.prodMk (by fun_prop) hproj') (hu'.prod hs')),
    Measure.map_apply (by fun_prop) ((hf₃.measurable hu').prod (hfX.measurable hs'))]
  congr 1
  ext p
  simp [hcommX p, hcomm₃ p]

/-- Pushing a finite measure forward along a product of coordinatewise measurable embeddings
commutes with `condIndepProduct`. -/
theorem condIndepProduct_map_of_measurableEmbedding (μ : Measure (α × β × γ)) [IsFiniteMeasure μ]
    {f₁ : α → α'} {f₂ : β → β'} {f₃ : γ → γ'}
    (hf₁ : MeasurableEmbedding f₁) (hf₂ : MeasurableEmbedding f₂) (hf₃ : MeasurableEmbedding f₃) :
    condIndepProduct (μ.map (Prod.map f₁ (Prod.map f₂ f₃))) =
      (condIndepProduct μ).map (Prod.map f₁ (Prod.map f₂ f₃)) := by
  rcases isEmpty_or_nonempty γ with hγ | hγ
  · have : IsEmpty (α × β × γ) := inferInstance
    have hμ0 : μ = 0 := Subsingleton.elim μ 0
    have h1 : μ.map (Prod.map f₁ (Prod.map f₂ f₃)) = 0 := by simp [hμ0]
    have h2 : (condIndepProduct μ).map (Prod.map f₁ (Prod.map f₂ f₃)) = 0 := by
      simp [Subsingleton.elim (condIndepProduct μ) 0]
    have hzero : ∀ (ν : Measure (α' × β' × γ')) [IsFiniteMeasure ν],
        ν = 0 → condIndepProduct ν = 0 := by
      rintro ν _ rfl
      exact condIndepProduct_zero
    rw [hzero _ h1, h2]
  · have : Nonempty γ := hγ
    let F : α × β × γ → α' × β' × γ' := Prod.map f₁ (Prod.map f₂ f₃)
    have hF : Measurable F := hf₁.measurable.prodMap (hf₂.measurable.prodMap hf₃.measurable)
    let μ' : Measure (α' × β' × γ') := μ.map F
    let μ₃ : Measure γ := μ.map fun p ↦ p.2.2
    have hμ₃' : μ'.map (fun p' ↦ p'.2.2) = μ₃.map f₃ := by
      rw [Measure.map_map (by fun_prop) hF, Measure.map_map hf₃.measurable (by fun_prop)]
      rfl
    let κ₁ : Kernel γ α := condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ
    let κ₂ : Kernel γ β := condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ
    let η₁ : Kernel γ' α' := (κ₁.map f₁).comap hf₃.invFun hf₃.measurable_invFun
    let η₂ : Kernel γ' β' := (κ₂.map f₂).comap hf₃.invFun hf₃.measurable_invFun
    have hη₁_eq :
        condDistrib (fun p' ↦ p'.1) (fun p' ↦ p'.2.2) μ' =ᵐ[μ'.map fun p' ↦ p'.2.2] η₁ :=
      condDistrib_map_emb_ae_eq μ measurable_fst measurable_fst hf₁ hf₃ hF
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hη₂_eq :
        condDistrib (fun p' ↦ p'.2.1) (fun p' ↦ p'.2.2) μ' =ᵐ[μ'.map fun p' ↦ p'.2.2] η₂ :=
      condDistrib_map_emb_ae_eq μ (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_snd) hf₂ hf₃ hF (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine Measure.ext_prod₃_iff.2 fun {s' t' u'} hs' ht' hu' ↦ ?_
    rw [condIndepProduct_prod₃ μ' hs' ht' hu', Measure.map_apply hF (hs'.prod (ht'.prod hu'))]
    have hpre : F ⁻¹' (s' ×ˢ t' ×ˢ u') = (f₁ ⁻¹' s') ×ˢ (f₂ ⁻¹' t') ×ˢ (f₃ ⁻¹' u') := by
      ext ⟨x, y, z⟩
      simp [F]
    rw [hpre, condIndepProduct_prod₃ μ (hf₁.measurable hs') (hf₂.measurable ht')
      (hf₃.measurable hu')]
    have hcongr :
        ∫⁻ z' in u',
          condDistrib (fun p' ↦ p'.1) (fun p' ↦ p'.2.2) μ' z' s' *
            condDistrib (fun p' ↦ p'.2.1) (fun p' ↦ p'.2.2) μ' z' t'
          ∂(μ'.map fun p' ↦ p'.2.2) =
        ∫⁻ z' in u', η₁ z' s' * η₂ z' t' ∂(μ₃.map f₃) := by
      rw [← hμ₃']
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hη₁_eq, ae_restrict_of_ae hη₂_eq] with z' hz₁ hz₂
      rw [hz₁, hz₂]
    rw [hcongr, setLIntegral_map (f := fun z' ↦ η₁ z' s' * η₂ z' t') hu'
      ((Kernel.measurable_coe η₁ hs').mul (Kernel.measurable_coe η₂ ht')) hf₃.measurable]
    refine setLIntegral_congr_fun (hf₃.measurable hu') fun z _ ↦ ?_
    simp [η₁, η₂, Kernel.comap_apply, hf₃.leftInverse_invFun z,
      Kernel.map_apply _ hf₁.measurable, Kernel.map_apply _ hf₂.measurable,
      Measure.map_apply hf₁.measurable hs', Measure.map_apply hf₂.measurable ht']
    rfl

/-- **Invariance of conditional mutual information under coordinatewise measurable embeddings**:
if $f_1, f_2, f_3$ are measurable embeddings, pushing $\mu$ forward along $f_1 \times f_2 \times
f_3$ preserves `condIndepMutualInfo` unconditionally. -/
theorem condIndepMutualInfo_map_of_measurableEmbedding (μ : Measure (α × β × γ))
    [IsFiniteMeasure μ]
    {f₁ : α → α'} {f₂ : β → β'} {f₃ : γ → γ'}
    (hf₁ : MeasurableEmbedding f₁) (hf₂ : MeasurableEmbedding f₂) (hf₃ : MeasurableEmbedding f₃) :
    condIndepMutualInfo (μ.map (Prod.map f₁ (Prod.map f₂ f₃))) = condIndepMutualInfo μ := by
  rw [condIndepMutualInfo_def, condIndepProduct_map_of_measurableEmbedding μ hf₁ hf₂ hf₃,
    condIndepMutualInfo_def]
  exact klDiv_map_of_measurableEmbedding (hf₁.prodMap (hf₂.prodMap hf₃)) μ (condIndepProduct μ)

/-- **Invariance of conditional mutual information under coordinatewise measurable equivalences**.
-/
theorem condIndepMutualInfo_map_prodCongr (μ : Measure (α × β × γ)) [IsFiniteMeasure μ]
    (e₁ : α ≃ᵐ α') (e₂ : β ≃ᵐ β') (e₃ : γ ≃ᵐ γ') :
    condIndepMutualInfo (μ.map (e₁.prodCongr (e₂.prodCongr e₃))) = condIndepMutualInfo μ :=
  condIndepMutualInfo_map_of_measurableEmbedding μ
    e₁.measurableEmbedding e₂.measurableEmbedding e₃.measurableEmbedding

/-- **Invariance of conditional mutual information on $\mathbb{R}^3$ under strictly monotone
reparameterizations**: any three strictly monotone functions $\varphi_1, \varphi_2, \varphi_3 :
\mathbb{R} \to \mathbb{R}$ preserve `condIndepMutualInfo` (without requiring continuity). -/
theorem condIndepMutualInfo_map_strictMono (μ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure μ]
    {φ₁ φ₂ φ₃ : ℝ → ℝ} (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂) (hφ₃ : StrictMono φ₃) :
    condIndepMutualInfo (μ.map (Prod.map φ₁ (Prod.map φ₂ φ₃))) = condIndepMutualInfo μ :=
  condIndepMutualInfo_map_of_measurableEmbedding μ
    (hφ₁.monotone.measurable.measurableEmbedding hφ₁.injective)
    (hφ₂.monotone.measurable.measurableEmbedding hφ₂.injective)
    (hφ₃.monotone.measurable.measurableEmbedding hφ₃.injective)

/-- Random-variable conditional mutual information is invariant under post-composition with
coordinatewise measurable embeddings. -/
theorem condMutualInfoRV_comp_of_measurableEmbedding {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P : Measure Ω} [IsFiniteMeasure P]
    {f₁ : α → α'} {f₂ : β → β'} {f₃ : γ → γ'}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hf₁ : MeasurableEmbedding f₁) (hf₂ : MeasurableEmbedding f₂) (hf₃ : MeasurableEmbedding f₃) :
    condMutualInfoRV (f₁ ∘ X) (f₂ ∘ Y) (f₃ ∘ Z) P = condMutualInfoRV X Y Z P := by
  have hF : Measurable (Prod.map f₁ (Prod.map f₂ f₃)) :=
    hf₁.measurable.prodMap (hf₂.measurable.prodMap hf₃.measurable)
  have hmap : (P.map fun ω ↦ (f₁ (X ω), f₂ (Y ω), f₃ (Z ω))) =
      (P.map fun ω ↦ (X ω, Y ω, Z ω)).map (Prod.map f₁ (Prod.map f₂ f₃)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (hX.prodMk (hY.prodMk hZ))]
    rfl
  rw [← condIndepMutualInfo_map_eq_condMutualInfoRV (hf₁.measurable.comp_aemeasurable hX)
      (hf₂.measurable.comp_aemeasurable hY) (hf₃.measurable.comp_aemeasurable hZ),
    ← condIndepMutualInfo_map_eq_condMutualInfoRV hX hY hZ]
  dsimp only [Function.comp_apply]
  have hcong :
      ∀ (μ₁ μ₂ : Measure (α' × β' × γ')) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂],
        μ₁ = μ₂ → condIndepMutualInfo μ₁ = condIndepMutualInfo μ₂ := by
    rintro μ₁ μ₂ _ _ rfl
    rfl
  exact (hcong _ _ hmap).trans (condIndepMutualInfo_map_of_measurableEmbedding _ hf₁ hf₂ hf₃)

/-- Random-variable conditional mutual information of real-valued random variables is invariant
under strictly monotone coordinatewise transformations. -/
theorem condMutualInfoRV_comp_strictMono {X Y Z : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {φ₁ φ₂ φ₃ : ℝ → ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hφ₁ : StrictMono φ₁) (hφ₂ : StrictMono φ₂) (hφ₃ : StrictMono φ₃) :
    condMutualInfoRV (φ₁ ∘ X) (φ₂ ∘ Y) (φ₃ ∘ Z) P = condMutualInfoRV X Y Z P :=
  condMutualInfoRV_comp_of_measurableEmbedding hX hY hZ
    (hφ₁.monotone.measurable.measurableEmbedding hφ₁.injective)
    (hφ₂.monotone.measurable.measurableEmbedding hφ₂.injective)
    (hφ₃.monotone.measurable.measurableEmbedding hφ₃.injective)

end Invariance

section DensityRepresentation

variable {α β γ : Type*}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]

private lemma integrable_of_integral_eq_one {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} (hf : ∫ x, f x ∂ν = 1) : Integrable f ν := by
  by_contra hni
  rw [integral_undef hni] at hf
  exact zero_ne_one hf

/-- A nonnegative function integrating to `1` against `ν` induces a probability measure via
`ν.withDensity (fun x ↦ ENNReal.ofReal (f x))`. -/
theorem isProbabilityMeasure_withDensity_of_integral_eq_one {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {f : X → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x) (hf_one : ∫ x, f x ∂ν = 1) :
    IsProbabilityMeasure (ν.withDensity fun x ↦ ENNReal.ofReal (f x)) where
  measure_univ := by
    have hint : Integrable f ν := integrable_of_integral_eq_one hf_one
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf_nonneg), hf_one,
      ENNReal.ofReal_one]

private lemma condDistrib_fst_withDensity_ae_eq {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [Nonempty X]
    (ν₁ : Measure X) [SigmaFinite ν₁] (ν₂ : Measure Y) [SigmaFinite ν₂]
    (ν₃ : Measure Z) [SigmaFinite ν₃]
    {q : X × Y × Z → ℝ} (hq_meas : Measurable q) (hq_nonneg : ∀ p, 0 ≤ q p)
    (hq_int : Integrable q (ν₁.prod (ν₂.prod ν₃)))
    {μ : Measure (X × Y × Z)} [IsFiniteMeasure μ]
    (hμ : μ = (ν₁.prod (ν₂.prod ν₃)).withDensity fun p ↦ ENNReal.ofReal (q p)) :
    let q₁₃ : X × Z → ℝ := fun xz ↦ ∫ y, q (xz.1, y, xz.2) ∂ν₂
    let q₃ : Z → ℝ := fun z ↦ ∫ xy : X × Y, q (xy.1, xy.2, z) ∂(ν₁.prod ν₂)
    let f₁ : Z → X → ℝ≥0∞ := fun z x ↦ ENNReal.ofReal (q₁₃ (x, z) / q₃ z)
    let A₁ : Set Z := {z | ∫⁻ x, f₁ z x ∂ν₁ = 1}
    ∃ (hA₁ : MeasurableSet A₁),
      (∀ᵐ z ∂ν₃, 0 < q₃ z → z ∈ A₁) ∧
      (μ.map (fun p ↦ p.2.2) = ν₃.withDensity fun z ↦ ENNReal.ofReal (q₃ z)) ∧
      condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ =ᵐ[μ.map fun p ↦ p.2.2]
        Kernel.piecewise hA₁ (Kernel.withDensity (Kernel.const Z ν₁) f₁)
          (Kernel.const Z (Measure.dirac (Classical.arbitrary X))) := by
  intro q₁₃ q₃ f₁ A₁
  have hq₁₃_meas : Measurable q₁₃ :=
    ((hq_meas.comp (by fun_prop : Measurable fun p : (X × Z) × Y ↦
      (p.1.1, p.2, p.1.2))).stronglyMeasurable.integral_prod_right
      (f := fun (xz : X × Z) (y : Y) ↦ q (xz.1, y, xz.2))).measurable
  have hq₃_meas : Measurable q₃ :=
    ((hq_meas.comp (by fun_prop : Measurable fun p : Z × (X × Y) ↦
      (p.2.1, p.2.2, p.1))).stronglyMeasurable.integral_prod_right
      (f := fun (z : Z) (xy : X × Y) ↦ q (xy.1, xy.2, z))).measurable
  have hq₁₃_nonneg : ∀ xz, 0 ≤ q₁₃ xz :=
    fun xz ↦ integral_nonneg fun y ↦ hq_nonneg (xz.1, y, xz.2)
  have hq₃_nonneg : ∀ z, 0 ≤ q₃ z :=
    fun z ↦ integral_nonneg fun xy ↦ hq_nonneg (xy.1, xy.2, z)
  have hq_int_assoc : Integrable (fun p : (X × Y) × Z ↦ q (p.1.1, p.1.2, p.2))
      ((ν₁.prod ν₂).prod ν₃) := by
    have hmp : MeasurePreserving MeasurableEquiv.prodAssoc
        ((ν₁.prod ν₂).prod ν₃) (ν₁.prod (ν₂.prod ν₃)) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    exact (hmp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).2 hq_int
  have hae_z : ∀ᵐ z ∂ν₃, Integrable (fun xy : X × Y ↦ q (xy.1, xy.2, z)) (ν₁.prod ν₂) :=
    hq_int_assoc.prod_left_ae
  have hf₁_meas : Measurable (Function.uncurry f₁) := by
    change Measurable fun zx : Z × X ↦ ENNReal.ofReal (q₁₃ (zx.2, zx.1) / q₃ zx.1)
    fun_prop
  have hA₁_meas : MeasurableSet A₁ :=
    hf₁_meas.lintegral_prod_right' (measurableSet_singleton 1)
  have hae_A₁ : ∀ᵐ z ∂ν₃, 0 < q₃ z → z ∈ A₁ := by
    filter_upwards [hae_z] with z hz hpos
    have h_int_x : Integrable (fun x ↦ q₁₃ (x, z)) ν₁ := hz.integral_prod_left
    have h_eq_q₃ : ∫ x, q₁₃ (x, z) ∂ν₁ = q₃ z := (integral_prod _ hz).symm
    change ∫⁻ x, ENNReal.ofReal (q₁₃ (x, z) / q₃ z) ∂ν₁ = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (h_int_x.div_const (q₃ z))
      (Filter.Eventually.of_forall fun x ↦ div_nonneg (hq₁₃_nonneg (x, z)) hpos.le),
      integral_div, h_eq_q₃, div_self hpos.ne', ENNReal.ofReal_one]
  have hq_enn : Measurable (fun p : X × Y × Z ↦ ENNReal.ofReal (q p)) := hq_meas.ennreal_ofReal
  have hμ₃_eq : μ.map (fun p ↦ p.2.2) = ν₃.withDensity (fun z ↦ ENNReal.ofReal (q₃ z)) := by
    ext u hu
    rw [hμ, Measure.map_apply (by fun_prop) hu,
      withDensity_apply _ ((by fun_prop : Measurable fun p : X × Y × Z ↦ p.2.2) hu),
      withDensity_apply _ hu]
    have hpre : (fun p : X × Y × Z ↦ p.2.2) ⁻¹' u = Set.univ ×ˢ Set.univ ×ˢ u := by
      ext ⟨x, y, z⟩
      simp
    rw [hpre, ← Measure.prod_restrict, ← Measure.prod_restrict]
    simp_rw [Measure.restrict_univ]
    have hmp : MeasurePreserving MeasurableEquiv.prodAssoc
        ((ν₁.prod ν₂).prod (ν₃.restrict u)) (ν₁.prod (ν₂.prod (ν₃.restrict u))) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    rw [← hmp.lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding,
      lintegral_prod_symm
        (fun p : (X × Y) × Z ↦ ENNReal.ofReal (q (MeasurableEquiv.prodAssoc p)))
        (hq_enn.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_z] with z hz
    change ∫⁻ xy : X × Y, ENNReal.ofReal (q (xy.1, xy.2, z)) ∂(ν₁.prod ν₂) = ENNReal.ofReal (q₃ z)
    rw [← ofReal_integral_eq_lintegral_ofReal hz
      (Filter.Eventually.of_forall fun xy ↦ hq_nonneg (xy.1, xy.2, z))]
  let η₁ : Kernel Z X :=
    Kernel.piecewise hA₁_meas (Kernel.withDensity (Kernel.const Z ν₁) f₁)
      (Kernel.const Z (Measure.dirac (Classical.arbitrary X)))
  have hη₁_markov : IsMarkovKernel η₁ :=
    ⟨fun z ↦ ⟨by
      by_cases hz : z ∈ A₁
      · simp only [η₁, Kernel.piecewise_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hz hn)]
        rw [Kernel.withDensity_apply' _ hf₁_meas, Kernel.const_apply, Measure.restrict_univ]
        exact hz
      · simp only [η₁, Kernel.piecewise_apply, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hz),
          Kernel.const_apply, measure_univ]⟩⟩
  refine ⟨hA₁_meas, hae_A₁, hμ₃_eq, ?_⟩
  refine condDistrib_ae_eq_of_measure_eq_compProd (by fun_prop) (by fun_prop) ?_
  refine Measure.ext_prod fun {u s} hu hs ↦ ?_
  rw [Measure.compProd_apply_prod hu hs, hμ₃_eq,
    setLIntegral_withDensity_eq_lintegral_mul₀
      (hq₃_meas.ennreal_ofReal.aemeasurable) (Kernel.measurable_coe η₁ hs).aemeasurable hu]
  have h_lhs : (μ.map fun p ↦ (p.2.2, p.1)) (u ×ˢ s) =
      ∫⁻ z in u, ∫⁻ x in s, ENNReal.ofReal (q₁₃ (x, z)) ∂ν₁ ∂ν₃ := by
    rw [hμ, Measure.map_apply (by fun_prop) (hu.prod hs),
      withDensity_apply _ ((by fun_prop : Measurable fun p : X × Y × Z ↦ (p.2.2, p.1))
        (hu.prod hs))]
    have hpre : (fun p : X × Y × Z ↦ (p.2.2, p.1)) ⁻¹' (u ×ˢ s) = s ×ˢ Set.univ ×ˢ u := by
      ext ⟨x, y, z⟩
      simp [and_comm]
    rw [hpre, ← Measure.prod_restrict, ← Measure.prod_restrict]
    simp_rw [Measure.restrict_univ]
    have hmp : MeasurePreserving MeasurableEquiv.prodAssoc
        (((ν₁.restrict s).prod ν₂).prod (ν₃.restrict u))
        ((ν₁.restrict s).prod (ν₂.prod (ν₃.restrict u))) :=
      ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
    rw [← hmp.lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding,
      lintegral_prod_symm
        (fun p : (X × Y) × Z ↦ ENNReal.ofReal (q (MeasurableEquiv.prodAssoc p)))
        (hq_enn.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_z] with z hz
    rw [lintegral_prod
      (fun xy : X × Y ↦ ENNReal.ofReal (q (MeasurableEquiv.prodAssoc (xy, z))))
      ((hq_enn.comp MeasurableEquiv.prodAssoc.measurable).comp
        (measurable_id.prodMk measurable_const)).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hz.prod_right_ae] with x hx
    exact (ofReal_integral_eq_lintegral_ofReal hx
      (Filter.Eventually.of_forall fun y ↦ hq_nonneg (x, y, z))).symm
  rw [h_lhs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hae_z, ae_restrict_of_ae hae_A₁] with z hz hzA₁
  dsimp only [Pi.mul_apply]
  rcases (hq₃_nonneg z).eq_or_lt with h0 | hpos
  · have hq₃_z : q₃ z = 0 := h0.symm
    rw [hq₃_z, ENNReal.ofReal_zero, zero_mul]
    have h_int_x : Integrable (fun x ↦ q₁₃ (x, z)) ν₁ := hz.integral_prod_left
    have h_zero_ae : (fun x ↦ q₁₃ (x, z)) =ᵐ[ν₁] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ hq₁₃_nonneg (x, z)) h_int_x).1
        ((integral_prod _ hz).symm.trans hq₃_z)
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_restrict_of_ae h_zero_ae] with x hx
    simp [hx]
  · have hz_mem : z ∈ A₁ := hzA₁ hpos
    simp only [η₁, Kernel.piecewise_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hz_mem hn)]
    rw [Kernel.withDensity_apply' _ hf₁_meas, Kernel.const_apply,
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [← ENNReal.ofReal_mul (hq₃_nonneg z), mul_div_cancel₀ _ hpos.ne']

/-- **Density formula for `condIndepProduct`**: if $\mu$ on $\alpha \times \beta \times \gamma$ has
nonnegative probability density $q$ with respect to a product $\nu_1 \otimes (\nu_2 \otimes \nu_3)$
of $\sigma$-finite measures, then `condIndepProduct μ` is weighted against
$\nu_1 \otimes (\nu_2 \otimes \nu_3)$ by the conditional-independence density
$q_{1,3}(x, z)\,q_{2,3}(y, z) / q_3(z)$ (which vanishes wherever $q_3(z) = 0$). -/
theorem condIndepProduct_withDensity_eq (ν₁ : Measure α) [SigmaFinite ν₁]
    (ν₂ : Measure β) [SigmaFinite ν₂] (ν₃ : Measure γ) [SigmaFinite ν₃]
    {q : α × β × γ → ℝ} (hq_meas : Measurable q) (hq_nonneg : ∀ p, 0 ≤ q p)
    (hq_one : ∫ p, q p ∂(ν₁.prod (ν₂.prod ν₃)) = 1) :
    let _ : IsProbabilityMeasure
        ((ν₁.prod (ν₂.prod ν₃)).withDensity fun p ↦ ENNReal.ofReal (q p)) :=
      isProbabilityMeasure_withDensity_of_integral_eq_one hq_nonneg hq_one
    condIndepProduct ((ν₁.prod (ν₂.prod ν₃)).withDensity fun p ↦ ENNReal.ofReal (q p)) =
      (ν₁.prod (ν₂.prod ν₃)).withDensity fun p ↦
        ENNReal.ofReal
          (((∫ y, q (p.1, y, p.2.2) ∂ν₂) * ∫ x, q (x, p.2.1, p.2.2) ∂ν₁) /
            ∫ xy : α × β, q (xy.1, xy.2, p.2.2) ∂(ν₁.prod ν₂)) := by
  let ν := ν₁.prod (ν₂.prod ν₃)
  let _ : IsProbabilityMeasure (ν.withDensity fun p ↦ ENNReal.ofReal (q p)) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hq_nonneg hq_one
  let μ := ν.withDensity fun p ↦ ENNReal.ofReal (q p)
  have hq_int : Integrable q ν := integrable_of_integral_eq_one hq_one
  let q₁₃ : α × γ → ℝ := fun xz ↦ ∫ y, q (xz.1, y, xz.2) ∂ν₂
  let q₂₃ : β × γ → ℝ := fun yz ↦ ∫ x, q (x, yz.1, yz.2) ∂ν₁
  let q₃ : γ → ℝ := fun z ↦ ∫ xy : α × β, q (xy.1, xy.2, z) ∂(ν₁.prod ν₂)
  have hq₁₃_nonneg : ∀ xz, 0 ≤ q₁₃ xz :=
    fun xz ↦ integral_nonneg fun y ↦ hq_nonneg (xz.1, y, xz.2)
  have hq₃_nonneg : ∀ z, 0 ≤ q₃ z :=
    fun z ↦ integral_nonneg fun xy ↦ hq_nonneg (xy.1, xy.2, z)
  have hq₁₃_meas : Measurable q₁₃ :=
    ((hq_meas.comp (by fun_prop : Measurable fun p : (α × γ) × β ↦
      (p.1.1, p.2, p.1.2))).stronglyMeasurable.integral_prod_right
      (f := fun (xz : α × γ) (y : β) ↦ q (xz.1, y, xz.2))).measurable
  have hq₂₃_meas : Measurable q₂₃ :=
    ((hq_meas.comp (by fun_prop : Measurable fun p : (β × γ) × α ↦
      (p.2, p.1.1, p.1.2))).stronglyMeasurable.integral_prod_right
      (f := fun (yz : β × γ) (x : α) ↦ q (x, yz.1, yz.2))).measurable
  have hq₃_meas : Measurable q₃ :=
    ((hq_meas.comp (by fun_prop : Measurable fun p : γ × (α × β) ↦
      (p.2.1, p.2.2, p.1))).stronglyMeasurable.integral_prod_right
      (f := fun (z : γ) (xy : α × β) ↦ q (xy.1, xy.2, z))).measurable
  obtain ⟨hA₁_meas, hae_A₁, hμ₃_eq, hcd₁⟩ :=
    condDistrib_fst_withDensity_ae_eq ν₁ ν₂ ν₃ hq_meas hq_nonneg hq_int (μ := μ) rfl
  -- Obtain `hcd₂` by applying `condDistrib_fst_withDensity_ae_eq` to the swapped measure `μ.map sw`
  let sw : (α × β × γ) ≃ᵐ (β × α × γ) := swap₁₂Equiv
  let q' : β × α × γ → ℝ := fun p ↦ q (p.2.1, p.1, p.2.2)
  have hsw_mp : MeasurePreserving sw ν (ν₂.prod (ν₁.prod ν₃)) := by
    have h1 : MeasurePreserving MeasurableEquiv.prodAssoc.symm
        ν ((ν₁.prod ν₂).prod ν₃) :=
      (measurePreserving_prodAssoc ν₁ ν₂ ν₃).symm
    have h2 : MeasurePreserving (MeasurableEquiv.prodComm.prodCongr (.refl γ))
        ((ν₁.prod ν₂).prod ν₃) ((ν₂.prod ν₁).prod ν₃) :=
      ⟨(MeasurableEquiv.prodComm.prodCongr (.refl γ)).measurable, by
        change ((ν₁.prod ν₂).prod ν₃).map (Prod.map Prod.swap id) = (ν₂.prod ν₁).prod ν₃
        rw [← Measure.map_prod_map (ν₁.prod ν₂) ν₃ measurable_swap measurable_id,
          Measure.prod_swap, Measure.map_id]⟩
    have h3 : MeasurePreserving MeasurableEquiv.prodAssoc
        ((ν₂.prod ν₁).prod ν₃) (ν₂.prod (ν₁.prod ν₃)) :=
      measurePreserving_prodAssoc ν₂ ν₁ ν₃
    exact (h3.comp h2).comp h1
  have hμ_sw : μ.map sw =
      (ν₂.prod (ν₁.prod ν₃)).withDensity (fun p ↦ ENNReal.ofReal (q' p)) := by
    rw [MeasurableEquiv.map_withDensity, hsw_mp.map_eq]
    rfl
  have hq'_int : Integrable q' (ν₂.prod (ν₁.prod ν₃)) :=
    (hsw_mp.integrable_comp_emb sw.measurableEmbedding).1 hq_int
  obtain ⟨hA₂_meas, hae_A₂', _, hcd₂_sw⟩ :=
    condDistrib_fst_withDensity_ae_eq ν₂ ν₁ ν₃ (hq_meas.comp sw.symm.measurable)
      (fun p ↦ hq_nonneg (sw.symm p)) hq'_int (μ := μ.map sw) hμ_sw
  let q₃' : γ → ℝ := fun z ↦ ∫ yx : β × α, (q ∘ sw.symm) (yx.1, yx.2, z) ∂(ν₂.prod ν₁)
  have hq₃'_eq : ∀ z, q₃' z = q₃ z :=
    fun z ↦ by
      have hmp : MeasurePreserving Prod.swap (ν₂.prod ν₁) (ν₁.prod ν₂) :=
        ⟨measurable_swap, Measure.prod_swap⟩
      exact hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (fun xy : α × β ↦ q (xy.1, xy.2, z))
  have hq₃'_meas : Measurable q₃' := by
    have : q₃' = q₃ := funext hq₃'_eq
    rw [this]
    exact hq₃_meas
  have hμ₃_sw : (μ.map sw).map (fun p ↦ p.2.2) = μ.map fun p ↦ p.2.2 := by
    rw [Measure.map_map (by fun_prop) sw.measurable]
    rfl
  rw [hμ₃_sw] at hcd₂_sw
  have hcd₂_map :
      condDistrib (fun p : β × α × γ ↦ p.1) (fun p ↦ p.2.2) (μ.map sw) =ᵐ[μ.map fun p ↦ p.2.2]
        condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ := by
    exact condDistrib_map (ν := μ) (f := sw)
      (X := fun p ↦ p.2.2) (Y := fun p ↦ p.1)
      (measurable_snd.comp measurable_snd).aemeasurable measurable_fst.aemeasurable
      sw.measurable.aemeasurable
  have hcd₂ := hcd₂_map.symm.trans hcd₂_sw
  let f₁ : γ → α → ℝ≥0∞ := fun z x ↦ ENNReal.ofReal (q₁₃ (x, z) / q₃ z)
  let f₂ : γ → β → ℝ≥0∞ := fun z y ↦ ENNReal.ofReal (q₂₃ (y, z) / q₃' z)
  have hf₁_meas : Measurable (Function.uncurry f₁) := by
    change Measurable fun zx : γ × α ↦ ENNReal.ofReal (q₁₃ (zx.2, zx.1) / q₃ zx.1)
    fun_prop
  have hf₂_meas : Measurable (Function.uncurry f₂) := by
    change Measurable fun zy : γ × β ↦ ENNReal.ofReal (q₂₃ (zy.2, zy.1) / q₃' zy.1)
    fun_prop
  let η₁ : Kernel γ α :=
    Kernel.piecewise hA₁_meas (Kernel.withDensity (Kernel.const γ ν₁) f₁)
      (Kernel.const γ (Measure.dirac (Classical.arbitrary α)))
  let η₂ : Kernel γ β :=
    Kernel.piecewise hA₂_meas (Kernel.withDensity (Kernel.const γ ν₂) f₂)
      (Kernel.const γ (Measure.dirac (Classical.arbitrary β)))
  refine Measure.ext_prod₃_iff.2 fun {s t u} hs ht hu ↦ ?_
  rw [condIndepProduct_prod₃ μ hs ht hu, withDensity_apply _ (hs.prod (ht.prod hu)),
    ← Measure.prod_restrict, ← Measure.prod_restrict]
  have hmp : MeasurePreserving MeasurableEquiv.prodAssoc
      (((ν₁.restrict s).prod (ν₂.restrict t)).prod (ν₃.restrict u))
      ((ν₁.restrict s).prod ((ν₂.restrict t).prod (ν₃.restrict u))) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  let r_fun : α × β × γ → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal ((q₁₃ (p.1, p.2.2) * q₂₃ (p.2.1, p.2.2)) / q₃ p.2.2)
  have hr_fun_meas : Measurable r_fun := by fun_prop
  rw [← hmp.lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding,
    lintegral_prod_symm
      (fun p : (α × β) × γ ↦ r_fun (MeasurableEquiv.prodAssoc p))
      (hr_fun_meas.comp MeasurableEquiv.prodAssoc.measurable).aemeasurable]
  have hcongr_μ₃ :
      ∫⁻ z in u,
        condDistrib (fun p ↦ p.1) (fun p ↦ p.2.2) μ z s *
          condDistrib (fun p ↦ p.2.1) (fun p ↦ p.2.2) μ z t ∂(μ.map fun p ↦ p.2.2) =
      ∫⁻ z in u, η₁ z s * η₂ z t ∂(μ.map fun p ↦ p.2.2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hcd₁, ae_restrict_of_ae hcd₂] with z hz₁ hz₂
    rw [hz₁, hz₂]
    rfl
  rw [hcongr_μ₃, hμ₃_eq]
  have hwd :
      ∫⁻ z in u, η₁ z s * η₂ z t ∂(ν₃.withDensity fun z ↦ ENNReal.ofReal (q₃ z)) =
        ∫⁻ z in u, ENNReal.ofReal (q₃ z) * (η₁ z s * η₂ z t) ∂ν₃ := by
    simpa [Pi.mul_apply] using
      setLIntegral_withDensity_eq_lintegral_mul₀
        hq₃_meas.ennreal_ofReal.aemeasurable
        ((Kernel.measurable_coe η₁ hs).mul (Kernel.measurable_coe η₂ ht)).aemeasurable hu
  change (∫⁻ z in u, η₁ z s * η₂ z t ∂(ν₃.withDensity fun z ↦ ENNReal.ofReal (q₃ z))) = _
  rw [hwd]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hae_A₁, ae_restrict_of_ae hae_A₂'] with z hzA₁ hzA₂
  change ENNReal.ofReal (q₃ z) * (η₁ z s * η₂ z t) =
    ∫⁻ xy : α × β, r_fun (xy.1, xy.2, z) ∂((ν₁.restrict s).prod (ν₂.restrict t))
  rw [lintegral_prod (fun xy : α × β ↦ r_fun (xy.1, xy.2, z))
    (hr_fun_meas.comp (Measurable.prodMk measurable_fst
      (Measurable.prodMk measurable_snd measurable_const))).aemeasurable]
  rcases (hq₃_nonneg z).eq_or_lt with h0 | hpos
  · have hq₃_z : q₃ z = 0 := h0.symm
    simp [r_fun, hq₃_z]
  · have hz₁ := hzA₁ hpos
    have hpos' : 0 < q₃' z := (hq₃'_eq z).symm ▸ hpos
    have hz₂ := hzA₂ hpos'
    simp only [η₁, η₂, Kernel.piecewise_apply, Set.mem_ofPred_eq, hz₁, hz₂, ↓reduceIte]
    rw [Kernel.withDensity_apply' _ hf₁_meas, Kernel.withDensity_apply' _ hf₂_meas,
      Kernel.const_apply, Kernel.const_apply, ← mul_assoc]
    have hf₁z : Measurable (f₁ z) := hf₁_meas.comp (measurable_const.prodMk measurable_id)
    have hf₂z : Measurable (f₂ z) := hf₂_meas.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_const_mul _ hf₁z, ← lintegral_mul_const _ (hf₁z.const_mul _)]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [← lintegral_const_mul _ hf₂z]
    refine setLIntegral_congr_fun ht fun y _ ↦ ?_
    change ENNReal.ofReal (q₃ z) * ENNReal.ofReal (q₁₃ (x, z) / q₃ z) *
        ENNReal.ofReal (q₂₃ (y, z) / q₃' z) =
      ENNReal.ofReal ((q₁₃ (x, z) * q₂₃ (y, z)) / q₃ z)
    rw [hq₃'_eq z, ← ENNReal.ofReal_mul (hq₃_nonneg z), mul_div_cancel₀ _ hpos.ne',
      ← ENNReal.ofReal_mul (hq₁₃_nonneg (x, z)), mul_div_assoc]

/-- **Density integral representation of conditional mutual information**: when $\mu$ has
nonnegative probability density $q$ against a $\sigma$-finite product reference measure
$\nu_1 \otimes (\nu_2 \otimes \nu_3)$ and `condIndepMutualInfo μ ≠ ∞`, the real-valued conditional
mutual information equals
$\int q(x, y, z) \log\!\bigl(\frac{q(x, y, z)\,q_3(z)}{q_{1,3}(x, z)\,q_{2,3}(y, z)}\bigr)
\,d(\nu_1 \otimes \nu_2 \otimes \nu_3)$. -/
theorem toReal_condIndepMutualInfo_withDensity (ν₁ : Measure α) [SigmaFinite ν₁]
    (ν₂ : Measure β) [SigmaFinite ν₂] (ν₃ : Measure γ) [SigmaFinite ν₃]
    {q : α × β × γ → ℝ} (hq_meas : Measurable q) (hq_nonneg : ∀ p, 0 ≤ q p)
    (hq_one : ∫ p, q p ∂(ν₁.prod (ν₂.prod ν₃)) = 1)
    (hfin :
      let _ : IsProbabilityMeasure
          ((ν₁.prod (ν₂.prod ν₃)).withDensity fun p ↦ ENNReal.ofReal (q p)) :=
        isProbabilityMeasure_withDensity_of_integral_eq_one hq_nonneg hq_one
      condIndepMutualInfo ((ν₁.prod (ν₂.prod ν₃)).withDensity fun p ↦ ENNReal.ofReal (q p)) ≠ ∞) :
    let _ : IsProbabilityMeasure
        ((ν₁.prod (ν₂.prod ν₃)).withDensity fun p ↦ ENNReal.ofReal (q p)) :=
      isProbabilityMeasure_withDensity_of_integral_eq_one hq_nonneg hq_one
    (condIndepMutualInfo
        ((ν₁.prod (ν₂.prod ν₃)).withDensity fun p ↦ ENNReal.ofReal (q p))).toReal =
      ∫ p,
        q p *
          Real.log
            ((q p * ∫ xy : α × β, q (xy.1, xy.2, p.2.2) ∂(ν₁.prod ν₂)) /
              ((∫ y, q (p.1, y, p.2.2) ∂ν₂) * ∫ x, q (x, p.2.1, p.2.2) ∂ν₁))
        ∂(ν₁.prod (ν₂.prod ν₃)) := by
  intro _
  let ν := ν₁.prod (ν₂.prod ν₃)
  let _ : IsProbabilityMeasure (ν.withDensity fun p ↦ ENNReal.ofReal (q p)) :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hq_nonneg hq_one
  let μ := ν.withDensity fun p ↦ ENNReal.ofReal (q p)
  let π := condIndepProduct μ
  let q₁₃ : α × γ → ℝ := fun xz ↦ ∫ y, q (xz.1, y, xz.2) ∂ν₂
  let q₂₃ : β × γ → ℝ := fun yz ↦ ∫ x, q (x, yz.1, yz.2) ∂ν₁
  let q₃ : γ → ℝ := fun z ↦ ∫ xy : α × β, q (xy.1, xy.2, z) ∂(ν₁.prod ν₂)
  let r : α × β × γ → ℝ := fun p ↦ (q₁₃ (p.1, p.2.2) * q₂₃ (p.2.1, p.2.2)) / q₃ p.2.2
  have hq₁₃_meas : Measurable q₁₃ :=
    ((hq_meas.comp (by fun_prop : Measurable fun p : (α × γ) × β ↦
      (p.1.1, p.2, p.1.2))).stronglyMeasurable.integral_prod_right
      (f := fun (xz : α × γ) (y : β) ↦ q (xz.1, y, xz.2))).measurable
  have hq₂₃_meas : Measurable q₂₃ :=
    ((hq_meas.comp (by fun_prop : Measurable fun p : (β × γ) × α ↦
      (p.2, p.1.1, p.1.2))).stronglyMeasurable.integral_prod_right
      (f := fun (yz : β × γ) (x : α) ↦ q (x, yz.1, yz.2))).measurable
  have hq₃_meas : Measurable q₃ :=
    ((hq_meas.comp (by fun_prop : Measurable fun p : γ × (α × β) ↦
      (p.2.1, p.2.2, p.1))).stronglyMeasurable.integral_prod_right
      (f := fun (z : γ) (xy : α × β) ↦ q (xy.1, xy.2, z))).measurable
  have hr_meas : Measurable r := by fun_prop
  have hq₃_nonneg : ∀ z, 0 ≤ q₃ z := fun z ↦ integral_nonneg fun xy ↦ hq_nonneg (xy.1, xy.2, z)
  have hr_nonneg : ∀ p, 0 ≤ r p := fun p ↦
    div_nonneg
      (mul_nonneg (integral_nonneg fun y ↦ hq_nonneg (p.1, y, p.2.2))
        (integral_nonneg fun x ↦ hq_nonneg (x, p.2.1, p.2.2)))
      (hq₃_nonneg p.2.2)
  have hπ_eq : π = ν.withDensity (fun p ↦ ENNReal.ofReal (r p)) :=
    condIndepProduct_withDensity_eq ν₁ ν₂ ν₃ hq_meas hq_nonneg hq_one
  have hfin' : klDiv μ π ≠ ∞ := by
    simpa [μ, π, condIndepMutualInfo_def] using hfin
  have ⟨hac, _⟩ := klDiv_ne_top_iff.1 hfin'
  have hrn_μ : μ.rnDeriv ν =ᵐ[ν] fun p ↦ ENNReal.ofReal (q p) :=
    Measure.rnDeriv_withDensity ν hq_meas.ennreal_ofReal
  have hrn_π : π.rnDeriv ν =ᵐ[ν] fun p ↦ ENNReal.ofReal (r p) := by
    rw [hπ_eq]
    exact Measure.rnDeriv_withDensity ν hr_meas.ennreal_ofReal
  have hrn_chain : μ.rnDeriv π * π.rnDeriv ν =ᵐ[ν] μ.rnDeriv ν :=
    Measure.rnDeriv_mul_rnDeriv hac
  have hrn_lt_top_μ : ∀ᵐ p ∂μ, μ.rnDeriv π p < ∞ :=
    hac.ae_le (Measure.rnDeriv_lt_top μ π)
  have hrn_lt_top_ν : ∀ᵐ p ∂ν, ENNReal.ofReal (q p) ≠ 0 → μ.rnDeriv π p < ∞ :=
    (ae_withDensity_iff hq_meas.ennreal_ofReal).1 hrn_lt_top_μ
  rw [condIndepMutualInfo_def,
    toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
    integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hrn_μ, hrn_π, hrn_chain, hrn_lt_top_ν] with p hμp hπp hch hlt
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hq_nonneg p)]
  rcases (hq_nonneg p).eq_or_lt with hq0 | hqpos
  · simp [← hq0]
  · have hof_ne : ENNReal.ofReal (q p) ≠ 0 := (ENNReal.ofReal_pos.2 hqpos).ne'
    have hfin_rn : μ.rnDeriv π p ≠ ∞ := (hlt hof_ne).ne
    have hmul_eq : μ.rnDeriv π p * ENNReal.ofReal (r p) = ENNReal.ofReal (q p) := by
      simpa [hμp, hπp] using hch
    have hr_of_ne : ENNReal.ofReal (r p) ≠ 0 := by
      intro hr0
      rw [hr0, mul_zero] at hmul_eq
      exact hof_ne hmul_eq.symm
    have hr_pos : 0 < r p := ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hr_of_ne)
    have htoReal_mul : (μ.rnDeriv π p).toReal * r p = q p := by
      have := congrArg ENNReal.toReal hmul_eq
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hr_nonneg p),
        ENNReal.toReal_ofReal (hq_nonneg p)] at this
    have hrn_eq : (μ.rnDeriv π p).toReal =
        (q p * q₃ p.2.2) / (q₁₃ (p.1, p.2.2) * q₂₃ (p.2.1, p.2.2)) := by
      have hdiv : (μ.rnDeriv π p).toReal = q p / r p := eq_div_of_mul_eq hr_pos.ne' htoReal_mul
      rw [hdiv]
      dsimp only [r]
      rw [div_div_eq_mul_div]
    rw [llr_def]
    dsimp only
    rw [hrn_eq]

end DensityRepresentation

section Witnesses

/-- The parity (XOR) triple coupling on `Bool × Bool × Bool`, defined as the pushforward of two
independent uniform Bernoulli bits $(b_1, b_2)$ along $(b_1, b_2) \mapsto (b_1 \oplus b_2, b_1,
b_2)$. Under this law, $(X, Z)$ are independent ($I(X; Z) = 0$) while $X = Y \oplus Z$ yields
strictly positive conditional mutual information $I(X; Y \mid Z) = \log 2$. -/
noncomputable def xorTripleBoolMeasure : Measure (Bool × Bool × Bool) :=
  (uniformBoolMeasure.prod uniformBoolMeasure).map fun b ↦ (bne b.1 b.2, b.1, b.2)

/-- Definitional unfolding of `xorTripleBoolMeasure` as the XOR pushforward of
`uniformBoolMeasure.prod uniformBoolMeasure`. -/
theorem xorTripleBoolMeasure_def :
    xorTripleBoolMeasure =
      (uniformBoolMeasure.prod uniformBoolMeasure).map fun b ↦ (bne b.1 b.2, b.1, b.2) :=
  (rfl)

/-- `xorTripleBoolMeasure` is a probability measure on `Bool × Bool × Bool`. -/
instance instIsProbabilityMeasureXorTripleBoolMeasure :
    IsProbabilityMeasure xorTripleBoolMeasure := by
  rw [xorTripleBoolMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private lemma uniformBoolProd_singleton (p : Bool × Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {p} = (4 : ℝ≥0∞)⁻¹ := by
  rcases p with ⟨b₁, b₂⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma map_fst_snd_snd_xorTripleBoolMeasure :
    xorTripleBoolMeasure.map (fun p ↦ (p.1, p.2.2)) =
      uniformBoolMeasure.prod uniformBoolMeasure := by
  rw [xorTripleBoolMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.ext_of_singleton fun ⟨x, z⟩ ↦ ?_
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (x, z)),
    uniformBoolProd_singleton (x, z)]
  have hpre :
      ((fun p : Bool × Bool × Bool ↦ (p.1, p.2.2)) ∘
        fun b : Bool × Bool ↦ (bne b.1 b.2, b.1, b.2)) ⁻¹' {(x, z)} = {(bne x z, z)} := by
    ext ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> cases x <;> cases z <;> simp
  rw [hpre, uniformBoolProd_singleton]

/-- The $(X, Z)$ marginal of `xorTripleBoolMeasure` has zero mutual information ($I(X; Z) = 0$). -/
@[simp, grind =]
theorem mutualInfo_map_fst_snd_snd_xorTripleBoolMeasure :
    mutualInfo (xorTripleBoolMeasure.map fun p ↦ (p.1, p.2.2)) = 0 := by
  rw [map_fst_snd_snd_xorTripleBoolMeasure, mutualInfo_prod]

private lemma xorTripleBoolMeasure_singleton (p : Bool × Bool × Bool) :
    xorTripleBoolMeasure {p} = if p.1 = bne p.2.1 p.2.2 then (4 : ℝ≥0∞)⁻¹ else 0 := by
  rw [xorTripleBoolMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton p)]
  rcases p with ⟨x, y, z⟩
  by_cases h : x = bne y z
  · subst h
    have hpre : (fun b : Bool × Bool ↦ (bne b.1 b.2, b.1, b.2)) ⁻¹' {(bne y z, y, z)} =
        {(y, z)} := by
      ext ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> cases y <;> cases z <;> simp
    simp [hpre, uniformBoolProd_singleton]
  · have hpre : (fun b : Bool × Bool ↦ (bne b.1 b.2, b.1, b.2)) ⁻¹' {(x, y, z)} = ∅ := by
      ext ⟨b₁, b₂⟩
      cases b₁ <;> cases b₂ <;> cases x <;> cases y <;> cases z <;> simp_all
    simp [h, hpre]

/-- Exact evaluation of the conditional mutual information of the parity triple coupling on
`Bool × Bool × Bool`: $I(X; Y \mid Z) = \log 2 > 0$, exhibiting synergy ($I(X; Z) = 0$ while
$I(X; Y \mid Z) = \log 2$). -/
@[simp, grind =]
theorem condIndepMutualInfo_xorTripleBoolMeasure :
    condIndepMutualInfo xorTripleBoolMeasure = ENNReal.ofReal (Real.log 2) := by
  have hchain := mutualInfo_eq_add_condIndepMutualInfo xorTripleBoolMeasure
  rw [mutualInfo_map_fst_snd_snd_xorTripleBoolMeasure, zero_add] at hchain
  rw [← hchain, mutualInfo_def]
  have hfst : xorTripleBoolMeasure.fst = uniformBoolMeasure := by
    have h1 : xorTripleBoolMeasure.fst =
        (xorTripleBoolMeasure.map fun p ↦ (p.1, p.2.2)).fst := by
      rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
      rfl
    rw [h1, map_fst_snd_snd_xorTripleBoolMeasure, Measure.fst_prod]
  have hsnd : xorTripleBoolMeasure.snd = uniformBoolMeasure.prod uniformBoolMeasure := by
    rw [Measure.snd, xorTripleBoolMeasure_def, Measure.map_map measurable_snd (by fun_prop)]
    exact Measure.map_id
  rw [hfst, hsnd]
  have hprod₃ : ∀ p : Bool × Bool × Bool,
      (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) {p} =
        (8 : ℝ≥0∞)⁻¹ := by
    rintro ⟨x, y, z⟩
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
      uniformBoolProd_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  have hne : ∀ p : Bool × Bool × Bool,
      (uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure)) {p} ≠ 0 := by
    intro p
    rw [hprod₃ p]
    simp
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Measure.real,
    xorTripleBoolMeasure_singleton, hprod₃, measure_univ, ENNReal.toReal_one,
    add_sub_cancel_right]
  norm_num
  ring_nf

/-- Non-vacuity witness on `Bool × Bool × Bool`: there exist both a joint probability measure with
strictly positive finite conditional mutual information ($\log 2$) and a joint probability measure
with zero conditional mutual information. -/
theorem exists_condIndepMutualInfo_pos_and_zero :
    (∃ (μ : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure μ),
        0 < condIndepMutualInfo μ ∧ condIndepMutualInfo μ ≠ ∞) ∧
      ∃ (ν : Measure (Bool × Bool × Bool)) (_ : IsProbabilityMeasure ν),
        condIndepMutualInfo ν = 0 := by
  refine ⟨⟨xorTripleBoolMeasure, inferInstance, ?_, ?_⟩,
    ⟨uniformBoolMeasure.prod (uniformBoolMeasure.prod uniformBoolMeasure), inferInstance,
      condIndepMutualInfo_prod uniformBoolMeasure uniformBoolMeasure uniformBoolMeasure⟩⟩
  · rw [condIndepMutualInfo_xorTripleBoolMeasure, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [condIndepMutualInfo_xorTripleBoolMeasure]
    exact ENNReal.ofReal_ne_top

end Witnesses

end InformationTheory
