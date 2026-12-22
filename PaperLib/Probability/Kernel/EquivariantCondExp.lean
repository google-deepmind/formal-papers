module

public import PaperLib.MeasureTheory.Group.QuasiInvariant
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Condexp

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import PaperLib.Probability.Kernel.CondExpKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.SetAlgebra
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Standard Borel Factorization and Mackey--Zimmer Equivariant Conditional Probabilities

This module develops the standard Borel structure on spaces of probability measures, universal
standard-Borel factorization of sub-$\sigma$-algebra measurable maps through regular conditional
probabilities, almost-everywhere equivariance under measure-preserving automorphisms, and the
Mackey--Zimmer averaged equivariant modification of regular conditional probabilities under group
actions.

## Main declarations

- `ProbabilityTheory.standardBorelSpace_probabilityMeasure`,
  `ProbabilityTheory.standardBorelSpace_probabilityMeasure_of_standardBorel`,
  `ProbabilityTheory.measurable_integral_probabilityMeasure`: standard Borel structure on
  `ProbabilityMeasure Ω` and Giry measurability of bounded measurable integrals.
- `ProbabilityTheory.mapSMulProb`, `ProbabilityTheory.probPushforwardMulAction`,
  `ProbabilityTheory.measurable_mapSMulProb`, `ProbabilityTheory.measurable_uncurry_mapSMulProb`:
  pushforward monoid/group action on `ProbabilityMeasure Ω` and joint measurability.
- `ProbabilityTheory.condExpProba`, `ProbabilityTheory.measurable_condExpProba`,
  `ProbabilityTheory.measurable_condExpProba_inf`,
  `ProbabilityTheory.measurable_condExpProba_ambient`,
  `ProbabilityTheory.exists_measurable_comp_condExpProba_ae_eq`: regular conditional probability
  map and universal almost-everywhere factorization of $m$-measurable standard-Borel maps.
- `ProbabilityTheory.ae_map_condExpProba_eq_comp_measureEquiv`,
  `ProbabilityTheory.ae_mapSMulProb_condExpProba_eq`,
  `ProbabilityTheory.map_condExpProba_mapSMulProb_invariant`,
  `ProbabilityTheory.exists_equiv_probMeasure_of_sigmaFinite`: almost-everywhere equivariance,
  invariance of the pushforward law, and equivalent probability measures for $\sigma$-finite
  measures.
- `ProbabilityTheory.essentialEquivSet`, `ProbabilityTheory.averagedCondExpProba`,
  `ProbabilityTheory.measurable_averagedCondExpProba`,
  `ProbabilityTheory.averagedCondExpProba_eq_of_ae_eq`,
  `ProbabilityTheory.ae_mem_essentialEquivSet_and_averagedCondExpProba_eq`,
  `ProbabilityTheory.smul_mem_essentialEquivSet`, `ProbabilityTheory.averagedCondExpProba_smul`,
  `ProbabilityTheory.mem_essentialEquivSet_of_forall_condExpProba_eq`,
  `ProbabilityTheory.averagedCondExpProba_eq_of_forall_condExpProba_eq`,
  `ProbabilityTheory.exists_equivariant_condExpProba_of_haar`: Mackey--Zimmer averaged equivariant
  modification of `condExpProba`.
- `ProbabilityTheory.symmetricBoolMeasure`, `ProbabilityTheory.boolBiasedMeasure`,
  `ProbabilityTheory.exists_measurable_comp_condExpProba_ae_eq_bool_top`,
  `ProbabilityTheory.not_exists_comp_condExpProba_ae_eq_id_bool_bot`,
  `ProbabilityTheory.essentialEquivSet_bool_bot_eq_univ`,
  `ProbabilityTheory.essentialEquivSet_bool_top_eq_univ`,
  `ProbabilityTheory.essentialEquivSet_bool_biased_bot_eq_empty`: nontrivial separation witnesses
  on `Bool`.

## References

* Florent Ygouf, *Isoperiodic dynamics in rank 1 affine invariant orbifolds*, arXiv:2101.01436
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Standard Borel structure, bounded integrals, and pushforward action -/

section ProbabilityMeasureAPI

/-- If `Ω` is a Polish space equipped with its Borel $\sigma$-algebra, then `ProbabilityMeasure Ω`
equipped with the Giry $\sigma$-algebra is a standard Borel space. -/
theorem standardBorelSpace_probabilityMeasure (Ω : Type*) [TopologicalSpace Ω] [PolishSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] :
    StandardBorelSpace (ProbabilityMeasure Ω) := by
  have : PolishSpace (ProbabilityMeasure Ω) := inferInstance
  have : BorelSpace (ProbabilityMeasure Ω) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  exact standardBorel_of_polish

/-- If `Ω` is a standard Borel space, then `ProbabilityMeasure Ω` equipped with the Giry
$\sigma$-algebra is a standard Borel space. -/
theorem standardBorelSpace_probabilityMeasure_of_standardBorel (Ω : Type*) [MeasurableSpace Ω]
    [StandardBorelSpace Ω] :
    StandardBorelSpace (ProbabilityMeasure Ω) := by
  let _ := upgradeStandardBorel Ω
  exact standardBorelSpace_probabilityMeasure Ω

/-- For any bounded measurable function $f : \Omega \to \mathbb{R}$ on a measurable space $\Omega$,
the expectation map $\nu \mapsto \int_\Omega f\,\mathrm{d}\nu$ is Giry-measurable on
`ProbabilityMeasure Ω`. -/
theorem measurable_integral_probabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf : Measurable f) (hbdd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Measurable (fun ν : ProbabilityMeasure Ω ↦ ∫ x, f x ∂(ν : Measure Ω)) := by
  rcases hbdd with ⟨C, hC⟩
  have heq : (fun ν : ProbabilityMeasure Ω ↦ ∫ x, f x ∂(ν : Measure Ω)) =
      fun ν : ProbabilityMeasure Ω ↦
        (∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure Ω)).toReal -
          (∫⁻ x, ENNReal.ofReal (-f x) ∂(ν : Measure Ω)).toReal := by
    funext ν
    have hint : Integrable f (ν : Measure Ω) :=
      (integrable_const C).mono' hf.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  rw [heq]
  exact (((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf)).comp
      measurable_subtypeVal).ennreal_toReal).sub
    (((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf.neg)).comp
      measurable_subtypeVal).ennreal_toReal)

section MapSMul

variable {G Ω : Type*} [SMul G Ω] [MeasurableSpace Ω] [MeasurableConstSMul G Ω]

/-- Pushforward of a probability measure $\nu$ on $\Omega$ along left translation $(g \cdot -)$ for
a measurable action. -/
noncomputable def mapSMulProb (g : G) (ν : ProbabilityMeasure Ω) : ProbabilityMeasure Ω :=
  ⟨(ν : Measure Ω).map (g • ·),
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul g).aemeasurable).mpr ν.property⟩

/-- Definitional equation for `ProbabilityTheory.mapSMulProb`. -/
theorem mapSMulProb_def (g : G) (ν : ProbabilityMeasure Ω) :
    mapSMulProb g ν =
      ⟨(ν : Measure Ω).map (g • ·),
        (Measure.isProbabilityMeasure_map_iff
            (measurable_const_smul g).aemeasurable).mpr ν.property⟩ :=
  rfl

@[simp, grind =]
theorem coe_mapSMulProb (g : G) (ν : ProbabilityMeasure Ω) :
    (mapSMulProb g ν : Measure Ω) = (ν : Measure Ω).map (g • ·) :=
  rfl

/-- `mapSMulProb g ν` agrees with `ProbabilityMeasure.map ν (g • ·)`. -/
theorem mapSMulProb_eq_map (g : G) (ν : ProbabilityMeasure Ω) :
    mapSMulProb g ν = ν.map (g • ·) :=
  Subtype.ext rfl

/-- Evaluation of `mapSMulProb g ν` on a measurable set $s \subseteq \Omega$. -/
theorem mapSMulProb_apply (g : G) (ν : ProbabilityMeasure Ω) {s : Set Ω} (hs : MeasurableSet s) :
    (mapSMulProb g ν : Measure Ω) s = (ν : Measure Ω) ((g • ·) ⁻¹' s) :=
  Measure.map_apply (measurable_const_smul g) hs

/-- For fixed `g : G`, the pushforward map `mapSMulProb g` is Giry-measurable. -/
@[fun_prop]
theorem measurable_mapSMulProb (g : G) :
    Measurable (mapSMulProb g : ProbabilityMeasure Ω → ProbabilityMeasure Ω) := by
  have heq : (mapSMulProb g : ProbabilityMeasure Ω → ProbabilityMeasure Ω) =
      fun ν ↦ ν.map (g • ·) :=
    funext (mapSMulProb_eq_map g)
  rw [heq]
  exact TauCeti.MeasureTheory.measurable_probabilityMeasure_map (measurable_const_smul g)

end MapSMul

section MapSMulAction

variable {G Ω : Type*} [Monoid G] [MulAction G Ω] [MeasurableSpace Ω] [MeasurableConstSMul G Ω]

@[simp, grind =]
theorem mapSMulProb_one (ν : ProbabilityMeasure Ω) : mapSMulProb (1 : G) ν = ν := by
  apply Subtype.ext
  change (ν : Measure Ω).map ((1 : G) • ·) = (ν : Measure Ω)
  simpa only [one_smul] using Measure.map_id'

@[simp, grind =]
theorem mapSMulProb_mul (g h : G) (ν : ProbabilityMeasure Ω) :
    mapSMulProb (g * h) ν = mapSMulProb g (mapSMulProb h ν) := by
  apply Subtype.ext
  change (ν : Measure Ω).map ((g * h) • ·) = ((ν : Measure Ω).map (h • ·)).map (g • ·)
  rw [Measure.map_map (measurable_const_smul g) (measurable_const_smul h)]
  congr 1 with x
  exact mul_smul g h x

end MapSMulAction

/-- The pushforward `MulAction` of a monoid `G` on `ProbabilityMeasure Ω` induced by a measurable
action of `G` on `Ω`. Defined explicitly rather than registered as a global instance to avoid
`SMul` diamonds with scalar multiplication on measures. -/
@[instance_reducible]
noncomputable def probPushforwardMulAction (G Ω : Type*) [Monoid G] [MulAction G Ω]
    [MeasurableSpace Ω] [MeasurableConstSMul G Ω] : MulAction G (ProbabilityMeasure Ω) where
  smul := mapSMulProb
  one_smul := mapSMulProb_one
  mul_smul := mapSMulProb_mul

@[simp, grind =]
theorem probPushforwardMulAction_smul {G Ω : Type*} [Monoid G] [MulAction G Ω] [MeasurableSpace Ω]
    [MeasurableConstSMul G Ω] (g : G) (ν : ProbabilityMeasure Ω) :
    (probPushforwardMulAction G Ω).smul g ν = mapSMulProb g ν :=
  rfl

@[simp, grind =]
theorem mapSMulProb_inv_mapSMulProb {G Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace Ω]
    [MeasurableConstSMul G Ω] (g : G) (ν : ProbabilityMeasure Ω) :
    mapSMulProb g⁻¹ (mapSMulProb g ν) = ν := by
  rw [← mapSMulProb_mul, inv_mul_cancel, mapSMulProb_one]

@[simp, grind =]
theorem mapSMulProb_mapSMulProb_inv {G Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace Ω]
    [MeasurableConstSMul G Ω] (g : G) (ν : ProbabilityMeasure Ω) :
    mapSMulProb g (mapSMulProb g⁻¹ ν) = ν := by
  rw [← mapSMulProb_mul, mul_inv_cancel, mapSMulProb_one]

/-- For a jointly measurable action `[MeasurableSMul₂ G Ω]`, the uncurried pushforward action
`G × ProbabilityMeasure Ω → ProbabilityMeasure Ω` is Giry-measurable. -/
theorem measurable_uncurry_mapSMulProb {G Ω : Type*} [SMul G Ω] [MeasurableSpace G]
    [MeasurableSpace Ω] [MeasurableSMul₂ G Ω] :
    Measurable (Function.uncurry (mapSMulProb (G := G) (Ω := Ω))) := by
  have heq : Function.uncurry (mapSMulProb (G := G) (Ω := Ω)) =
      (fun p : ProbabilityMeasure Ω × G ↦ p.1.map (p.2 • ·)) ∘ Prod.swap := by
    funext ⟨g, ν⟩
    exact mapSMulProb_eq_map g ν
  rw [heq]
  exact (TauCeti.MeasureTheory.measurable_probabilityMeasure_map_of_measurable_uncurry
    (f := fun (g : G) (x : Ω) ↦ g • x) measurable_smul).comp measurable_swap

end ProbabilityMeasureAPI

/-! ### Regular conditional probability map and universal standard-Borel factorization -/

section CondExpProbaAndFactorization

/-- The regular conditional probability map $\omega \mapsto \kappa_m(\omega)$ sending each point of
a standard Borel finite measure space $(\Omega, \mu)$ to the `ProbabilityMeasure Ω` given by
`ProbabilityTheory.condExpKernel μ m ω`. -/
noncomputable def condExpProba {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) :
    Ω → @ProbabilityMeasure Ω mΩ :=
  fun ω ↦ ⟨@condExpKernel Ω mΩ _ μ _ m ω, @IsMarkovKernel.isProbabilityMeasure Ω Ω m mΩ _ _ ω⟩

section CondExpProbaAPI

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

/-- Definitional equation for `ProbabilityTheory.condExpProba`. -/
theorem condExpProba_def :
    condExpProba μ m = fun ω ↦ ⟨condExpKernel μ m ω, inferInstance⟩ :=
  rfl

@[simp, grind =]
theorem coe_condExpProba (ω : Ω) : (condExpProba μ m ω : Measure Ω) = condExpKernel μ m ω :=
  rfl

/-- The regular conditional probability map `condExpProba μ m` is `m`-measurable into
`ProbabilityMeasure Ω`. -/
theorem measurable_condExpProba : Measurable[m] (condExpProba μ m) :=
  (condExpKernel μ m).measurable.subtype_mk

/-- Unconditional `(m ⊓ mΩ)`-measurability of `condExpProba μ m` into `ProbabilityMeasure Ω`. -/
theorem measurable_condExpProba_inf : Measurable[m ⊓ mΩ] (condExpProba μ m) := by
  rcases isEmpty_or_nonempty Ω with _ | _
  · intro s _
    have hemp : (condExpProba μ m) ⁻¹' s = ∅ := Set.eq_empty_of_isEmpty _
    rw [hemp]
    exact @MeasurableSet.empty Ω (m ⊓ mΩ)
  · have heq : (fun ω ↦ (condExpProba μ m ω : Measure Ω)) =
        fun ω ↦ @condDistrib Ω Ω Ω mΩ _ _ mΩ (m ⊓ mΩ) id id μ _ ω := by
      funext ω
      exact condExpKernel_apply_eq_condDistrib (μ := μ) (m := m) (ω := ω)
    have hmeas_inf :
        @Measurable Ω (@Measure Ω mΩ) (m ⊓ mΩ) (@Measure.instMeasurableSpace Ω mΩ)
          (fun ω ↦ (condExpProba μ m ω : Measure Ω)) := by
      rw [heq]
      exact (@condDistrib Ω Ω Ω mΩ _ _ mΩ (m ⊓ mΩ) id id μ _).measurable
    exact hmeas_inf.subtype_mk

/-- For any sub-$\sigma$-algebra $m \le m_\Omega$, `condExpProba μ m` is measurable with respect to
the ambient $\sigma$-algebra $m_\Omega$. -/
theorem measurable_condExpProba_ambient (hm : m ≤ mΩ) : Measurable (condExpProba μ m) :=
  (measurable_condExpProba μ).mono hm le_rfl

end CondExpProbaAPI

private theorem measurableEmbedding_arctan : MeasurableEmbedding Real.arctan := by
  have heq : Real.arctan =
      ((↑) : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) → ℝ) ∘ Real.tanOrderIso.toHomeomorph.symm :=
    rfl
  rw [heq]
  exact (MeasurableEmbedding.subtypeVal measurableSet_Ioo).comp
    Real.tanOrderIso.toHomeomorph.symm.toMeasurableEquiv.measurableEmbedding

/-- **Universal standard-Borel factorization through regular conditional probabilities**: on a
standard Borel finite measure space $(\Omega, m_\Omega, \mu)$ with a sub-$\sigma$-algebra
$m \le m_\Omega$, every $m$-measurable map $f : \Omega \to X$ into a standard Borel space $X$
factors $\mu$-almost everywhere as $f = \mathfrak{f} \circ \mathrm{condExpProba}\,\mu\,m$ for a
measurable map $\mathfrak{f} : \mathcal{P}(\Omega) \to X$. -/
theorem exists_measurable_comp_condExpProba_ae_eq {Ω X : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) [MeasurableSpace X] [StandardBorelSpace X] {f : Ω → X} (hf : Measurable[m] f) :
    ∃ 𝔣 : ProbabilityMeasure Ω → X, Measurable 𝔣 ∧ f =ᵐ[μ] 𝔣 ∘ condExpProba μ m := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · have : IsEmpty (ProbabilityMeasure Ω) := ⟨fun ν ↦ isEmptyElim ν.nonempty.some⟩
    refine ⟨isEmptyElim, fun s _ ↦ ?_, Eventually.of_forall isEmptyElim⟩
    have hemp : (isEmptyElim : ProbabilityMeasure Ω → X) ⁻¹' s = ∅ := Set.eq_empty_of_isEmpty _
    rw [hemp]
    exact MeasurableSet.empty
  · let φ : X → ℝ := Real.arctan ∘ embeddingReal X
    have hφ_emb : MeasurableEmbedding φ :=
      measurableEmbedding_arctan.comp (measurableEmbedding_embeddingReal X)
    have hφ_bdd : ∀ x : X, |φ x| ≤ Real.pi / 2 := fun x ↦
      abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have hφf_m : Measurable[m] (φ ∘ f) := hφ_emb.measurable.comp hf
    have hφf_amb : Measurable (φ ∘ f) := hφf_m.mono hm le_rfl
    have hφf_int : Integrable (φ ∘ f) μ :=
      (integrable_const (Real.pi / 2)).mono' hφf_amb.aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hφ_bdd (f ω))
    let h : ProbabilityMeasure Ω → ℝ := fun ν ↦ ∫ y, φ (f y) ∂(ν : Measure Ω)
    have hh_meas : Measurable h :=
      measurable_integral_probabilityMeasure hφf_amb ⟨Real.pi / 2, fun ω ↦ hφ_bdd (f ω)⟩
    have hfiber : (h ∘ condExpProba μ m) =ᵐ[μ] (φ ∘ f) :=
      fiberIntegral_condExpKernel_ae_eq_self hm hφf_int
        hφf_m.stronglyMeasurable.aestronglyMeasurable
    obtain ⟨ψ, hψ_meas, hψ_comp⟩ :=
      hφ_emb.exists_measurable_extend measurable_id (fun _ ↦ ⟨f ω₀⟩)
    refine ⟨ψ ∘ h, hψ_meas.comp hh_meas, ?_⟩
    filter_upwards [hfiber] with ω hω
    have hleft : ψ (φ (f ω)) = f ω := congrFun hψ_comp (f ω)
    have hω' : h (condExpProba μ m ω) = φ (f ω) := hω
    change f ω = ψ (h (condExpProba μ m ω))
    rw [hω', hleft]

end CondExpProbaAndFactorization

/-! ### Almost-everywhere equivariance and Mackey--Zimmer averaged modification -/

section EquivarianceAndMackeyZimmer

/-- Almost-everywhere equivariance of `condExpProba` under a measure-preserving measurable
automorphism `e : Ω ≃ᵐ Ω` leaving `m` invariant (`m.comap e = m`). -/
theorem ae_map_condExpProba_eq_comp_measureEquiv {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e μ μ) (hm_inv : m.comap e = m) :
    ∀ᵐ x ∂μ,
      (⟨(condExpProba μ m x : Measure Ω).map e,
        (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr
          (condExpProba μ m x).property⟩ : ProbabilityMeasure Ω) =
        condExpProba μ m (e x) := by
  classical
  set 𝒜 : Set (Set Ω) := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Ω) with h𝒜
  have hcount : 𝒜.Countable :=
    countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet
  have halg : IsSetAlgebra 𝒜 := isSetAlgebra_generateSetAlgebra
  have hgen : mΩ = MeasurableSpace.generateFrom 𝒜 := by
    rw [h𝒜, generateFrom_generateSetAlgebra_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hpi : IsPiSystem 𝒜 := fun s hs t ht _ ↦ halg.inter_mem hs ht
  have hmeas : ∀ A ∈ 𝒜, MeasurableSet A := fun A hA ↦
    hgen ▸ MeasurableSpace.measurableSet_generateFrom hA
  have hA_ae : ∀ A ∈ 𝒜,
      ∀ᵐ x ∂μ,
        ((condExpProba μ m x : Measure Ω).map e) A = (condExpProba μ m (e x) : Measure Ω) A := by
    intro A hA
    have hAm : MeasurableSet A := hmeas A hA
    have heAm : MeasurableSet (e ⁻¹' A) := e.measurable hAm
    let f : Ω → ℝ := A.indicator (1 : Ω → ℝ)
    have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hAm
    have hfe_eq : f ∘ e = (e ⁻¹' A).indicator (1 : Ω → ℝ) := by
      funext x
      by_cases hx : e x ∈ A <;> simp [f, hx]
    have hfe_int : Integrable (f ∘ e) μ := by
      rw [hfe_eq]
      exact (integrable_const (1 : ℝ)).indicator heAm
    have hpull : μ[f | m] ∘ e =ᵐ[μ] μ[f ∘ e | m] := by
      simpa only [hm_inv] using condExp_comp_measurePreserving hm he hf_int
    have hlhs : μ[f | m] ∘ e =ᵐ[μ] fun x ↦ (condExpKernel μ m (e x)).real A := by
      filter_upwards [he.quasiMeasurePreserving.ae_eq_comp
        (condExp_ae_eq_integral_condExpKernel hm hf_int)] with x hx
      simpa only [Function.comp_apply, f, integral_indicator_one hAm] using hx
    have hrhs : μ[f ∘ e | m] =ᵐ[μ] fun x ↦ (condExpKernel μ m x).real (e ⁻¹' A) := by
      filter_upwards [condExp_ae_eq_integral_condExpKernel hm hfe_int] with x hx
      simpa only [hfe_eq, integral_indicator_one heAm] using hx
    filter_upwards [hlhs.symm.trans (hpull.trans hrhs)] with x hx
    have hreal : (condExpKernel μ m (e x)).real A = (condExpKernel μ m x).real (e ⁻¹' A) := hx
    have henn : condExpKernel μ m (e x) A = condExpKernel μ m x (e ⁻¹' A) := by
      rw [measureReal_def, measureReal_def] at hreal
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
    rw [coe_condExpProba, coe_condExpProba, Measure.map_apply e.measurable hAm, henn]
  filter_upwards [(ae_ball_iff hcount).mpr hA_ae] with x hx
  apply Subtype.ext
  change (condExpKernel μ m x).map e = condExpKernel μ m (e x)
  exact ext_of_generate_finite 𝒜 hgen hpi (fun A hA ↦ hx A hA) (by simp)

/-- Almost-everywhere equivariance of `condExpProba` under a measure-preserving group translation
`(g • ·)` leaving `m` invariant (`m.comap (g • ·) = m`). -/
theorem ae_mapSMulProb_condExpProba_eq {G Ω : Type*} [Group G] [MulAction G Ω]
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableConstSMul G Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SMulInvariantMeasure G Ω μ]
    (hm : m ≤ mΩ) (g : G) (hm_inv : m.comap (g • ·) = m) :
    ∀ᵐ x ∂μ, mapSMulProb g (condExpProba μ m x) = condExpProba μ m (g • x) :=
  ae_map_condExpProba_eq_comp_measureEquiv hm (MeasurableEquiv.smul g)
    (measurePreserving_smul g μ) hm_inv

/-- For a measure-preserving group action on a standard Borel finite measure space $(\Omega, \mu)$
leaving a sub-$\sigma$-algebra $m \le m_\Omega$ invariant, the pushforward law
`Measure.map (condExpProba μ m) μ` on `ProbabilityMeasure Ω` is invariant under `mapSMulProb g`
for every `g : G`. -/
theorem map_condExpProba_mapSMulProb_invariant {G Ω : Type*} [Group G] [MulAction G Ω]
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableConstSMul G Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [SMulInvariantMeasure G Ω μ]
    (hm : m ≤ mΩ) (hm_inv : ∀ g : G, m.comap (g • ·) = m) :
    ∀ g : G, ∀ s : Set (ProbabilityMeasure Ω), MeasurableSet s →
      (Measure.map (condExpProba μ m) μ) (mapSMulProb g ⁻¹' s) =
        (Measure.map (condExpProba μ m) μ) s := by
  intro g s hs
  have hπ : Measurable (condExpProba μ m) := measurable_condExpProba_ambient μ hm
  have hg : Measurable (mapSMulProb g : ProbabilityMeasure Ω → ProbabilityMeasure Ω) :=
    measurable_mapSMulProb g
  have hcomp : Measure.map (mapSMulProb g ∘ condExpProba μ m) μ =
      Measure.map (condExpProba μ m) μ := by
    calc
      Measure.map (mapSMulProb g ∘ condExpProba μ m) μ
          = Measure.map (fun x ↦ condExpProba μ m (g • x)) μ :=
          Measure.map_congr (ae_mapSMulProb_condExpProba_eq hm g (hm_inv g))
      _ = Measure.map (condExpProba μ m) (Measure.map (g • ·) μ) :=
          (Measure.map_map hπ (measurable_const_smul g)).symm
      _ = Measure.map (condExpProba μ m) μ := by rw [MeasureTheory.map_smul g μ]
  rw [Measure.map_apply hπ (hg hs), ← preimage_comp, ← Measure.map_apply (hg.comp hπ) hs, hcomp]

/-- Every nonzero $\sigma$-finite measure $\nu$ on a measurable space admits a mutually absolutely
continuous probability measure $\nu'$. -/
theorem exists_equiv_probMeasure_of_sigmaFinite {G : Type*} [MeasurableSpace G] (ν : Measure G)
    [SigmaFinite ν] (hν : ν ≠ 0) :
    ∃ ν' : Measure G, IsProbabilityMeasure ν' ∧ ν' ≪ ν ∧ ν ≪ ν' := by
  obtain ⟨η, hη_fin, hνη, hην⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
  have hη_top : η Set.univ ≠ ⊤ := measure_ne_top η Set.univ
  have hη_zero : η Set.univ ≠ 0 := fun h0 ↦ hν (Measure.measure_univ_eq_zero.mp (hνη h0))
  refine ⟨(η Set.univ)⁻¹ • η, ⟨by simp [ENNReal.inv_mul_cancel hη_zero hη_top]⟩,
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by simp [hην hs],
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.inv_eq_zero, hη_top, false_or] at hs
  exact hνη hs

/-- The essential equivariance locus of `condExpProba μ m` with respect to a reference measure `mG`
on `G`: the set of points `x : Ω` for which `g ↦ mapSMulProb g⁻¹ (condExpProba μ m (g • x))` is
`mG`-almost everywhere constant. -/
def essentialEquivSet (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace G]
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableConstSMul G Ω] (mG : Measure G)
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) : Set Ω :=
  {x : Ω | ∃ ν : @ProbabilityMeasure Ω mΩ,
    ∀ᵐ g ∂mG, @mapSMulProb G Ω _ mΩ _ g⁻¹ (@condExpProba Ω mΩ _ μ _ m (g • x)) = ν}

section EssentialEquivSetAPI

variable {G Ω : Type*} [Group G] [MulAction G Ω] [MeasurableSpace G] {m : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableConstSMul G Ω]

/-- Definitional equation for `ProbabilityTheory.essentialEquivSet`. -/
theorem essentialEquivSet_def (mG : Measure G) (μ : Measure Ω) [IsFiniteMeasure μ] :
    essentialEquivSet G mG μ m =
      {x : Ω | ∃ ν : ProbabilityMeasure Ω,
        ∀ᵐ g ∂mG, mapSMulProb g⁻¹ (condExpProba μ m (g • x)) = ν} :=
  rfl

@[simp, grind =]
theorem mem_essentialEquivSet_iff {mG : Measure G} {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω} :
    x ∈ essentialEquivSet G mG μ m ↔
      ∃ ν : ProbabilityMeasure Ω,
        ∀ᵐ g ∂mG, mapSMulProb g⁻¹ (condExpProba μ m (g • x)) = ν :=
  Iff.rfl

private theorem ae_inv_smul_condExpProba_smul {mG : Measure G} [IsSMulQuasiInvariant Gᵐᵒᵖ G mG]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω} {ν : ProbabilityMeasure Ω}
    (hx : ∀ᵐ g ∂mG, mapSMulProb g⁻¹ (condExpProba μ m (g • x)) = ν) (h : G) :
    ∀ᵐ g ∂mG, mapSMulProb g⁻¹ (condExpProba μ m (g • (h • x))) = mapSMulProb h ν := by
  have hshift : ∀ᵐ g ∂mG, mapSMulProb (g * h)⁻¹ (condExpProba μ m ((g * h) • x)) = ν :=
    (IsSMulQuasiInvariant.tendsto_smul_ae (M := Gᵐᵒᵖ) (MulOpposite.op h)).eventually hx
  filter_upwards [hshift] with g hg
  have hinv : h * (g * h)⁻¹ = g⁻¹ := by group
  rw [← mul_smul, ← hinv, mapSMulProb_mul, hg]

/-- If `mG` is right-quasi-invariant (`IsSMulQuasiInvariant Gᵐᵒᵖ G mG`), then
`essentialEquivSet G mG μ m` is `G`-invariant. -/
theorem smul_mem_essentialEquivSet {mG : Measure G} [IsSMulQuasiInvariant Gᵐᵒᵖ G mG]
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω} (hx : x ∈ essentialEquivSet G mG μ m) (h : G) :
    h • x ∈ essentialEquivSet G mG μ m := by
  rcases hx with ⟨ν, hν⟩
  exact ⟨mapSMulProb h ν, ae_inv_smul_condExpProba_smul hν h⟩

/-- Membership in `essentialEquivSet G mG μ m` depends only on the orbit values of
`condExpProba μ m`. -/
theorem mem_essentialEquivSet_of_forall_condExpProba_eq {mG : Measure G} {μ : Measure Ω}
    [IsFiniteMeasure μ] {x y : Ω}
    (hxy : ∀ g : G, condExpProba μ m (g • x) = condExpProba μ m (g • y)) :
    x ∈ essentialEquivSet G mG μ m ↔ y ∈ essentialEquivSet G mG μ m := by
  simp only [mem_essentialEquivSet_iff, hxy]

end EssentialEquivSetAPI

/-- Measurability of the orbit slice
$g \mapsto (g^{-1})_* \mathrm{condExpProba}\,\mu\,m\,(g \cdot x)$ as a map
$G \to \mathrm{Measure}\,\Omega$. -/
theorem measurable_inv_smul_condExpProba_slice {G Ω : Type*} [Group G] [MeasurableSpace G]
    [MeasurableInv G] [MulAction G Ω] {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSMul₂ G Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (x : Ω) :
    Measurable fun g : G ↦ (mapSMulProb g⁻¹ (condExpProba μ m (g • x)) : Measure Ω) := by
  have hpair : Measurable fun g : G ↦ (g⁻¹, condExpProba μ m (g • x)) :=
    measurable_inv.prodMk
      (((measurable_condExpProba_inf μ).mono inf_le_right le_rfl).comp (measurable_smul_const x))
  exact measurable_subtypeVal.comp (measurable_uncurry_mapSMulProb.comp hpair)

/-- The Mackey--Zimmer averaged regular conditional probability obtained by integrating
$g \mapsto (g^{-1})_* \mathrm{condExpProba}\,\mu\,m\,(g \cdot x)$ against a probability measure
`mG'` on `G`. -/
noncomputable def averagedCondExpProba {G Ω : Type*} [Group G] [MeasurableSpace G]
    [MeasurableInv G] [MulAction G Ω] [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSMul₂ G Ω] (mG' : Measure G) [IsProbabilityMeasure mG'] (μ : Measure Ω)
    [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (x : Ω) : @ProbabilityMeasure Ω mΩ :=
  ⟨mG'.bind (fun g ↦
      (@mapSMulProb G Ω _ mΩ _ g⁻¹ (@condExpProba Ω mΩ _ μ _ m (g • x)) : @Measure Ω mΩ)),
    @isProbabilityMeasure_bind G Ω _ mΩ mG' _
      (fun g ↦
        (@mapSMulProb G Ω _ mΩ _ g⁻¹ (@condExpProba Ω mΩ _ μ _ m (g • x)) : @Measure Ω mΩ))
      (@measurable_inv_smul_condExpProba_slice G Ω _ _ _ _ m mΩ _ _ μ _ x).aemeasurable
      (Eventually.of_forall fun g ↦
        (@mapSMulProb G Ω _ mΩ _ g⁻¹ (@condExpProba Ω mΩ _ μ _ m (g • x))).property)⟩

section AveragedCondExpProbaAPI

variable {G Ω : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] [MulAction G Ω]
  {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSMul₂ G Ω]

/-- Definitional equation for `ProbabilityTheory.averagedCondExpProba`. -/
theorem averagedCondExpProba_def (mG' : Measure G) [IsProbabilityMeasure mG'] (μ : Measure Ω)
    [IsFiniteMeasure μ] (x : Ω) :
    averagedCondExpProba mG' μ m x =
      ⟨mG'.bind (fun g ↦ (mapSMulProb g⁻¹ (condExpProba μ m (g • x)) : Measure Ω)),
        isProbabilityMeasure_bind (measurable_inv_smul_condExpProba_slice μ x).aemeasurable
          (Eventually.of_forall fun g ↦ (mapSMulProb g⁻¹ (condExpProba μ m (g • x))).property)⟩ :=
  rfl

@[simp, grind =]
theorem coe_averagedCondExpProba (mG' : Measure G) [IsProbabilityMeasure mG'] (μ : Measure Ω)
    [IsFiniteMeasure μ] (x : Ω) :
    (averagedCondExpProba mG' μ m x : Measure Ω) =
      mG'.bind (fun g ↦ (mapSMulProb g⁻¹ (condExpProba μ m (g • x)) : Measure Ω)) :=
  rfl

/-- Set evaluation of `averagedCondExpProba mG' μ m x` as a lower Lebesgue integral over `mG'`. -/
theorem coe_averagedCondExpProba_apply (mG' : Measure G) [IsProbabilityMeasure mG'] (μ : Measure Ω)
    [IsFiniteMeasure μ] (x : Ω) {s : Set Ω} (hs : MeasurableSet s) :
    (averagedCondExpProba mG' μ m x : Measure Ω) s =
      ∫⁻ g, (mapSMulProb g⁻¹ (condExpProba μ m (g • x)) : Measure Ω) s ∂mG' := by
  rw [coe_averagedCondExpProba]
  exact Measure.bind_apply hs (measurable_inv_smul_condExpProba_slice μ x).aemeasurable

/-- The averaged regular conditional probability map `averagedCondExpProba mG' μ m` is measurable
from `Ω` to `ProbabilityMeasure Ω`. -/
theorem measurable_averagedCondExpProba (mG' : Measure G) [IsProbabilityMeasure mG']
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Measurable (averagedCondExpProba mG' μ m) := by
  refine (Measure.measurable_of_measurable_coe
    (fun x ↦ (averagedCondExpProba mG' μ m x : Measure Ω)) fun s hs ↦ ?_).subtype_mk
  have heq : (fun x : Ω ↦ (averagedCondExpProba mG' μ m x : Measure Ω) s) =
      fun x : Ω ↦ ∫⁻ g, (mapSMulProb g⁻¹ (condExpProba μ m (g • x)) : Measure Ω) s ∂mG' :=
    funext fun x ↦ coe_averagedCondExpProba_apply mG' μ x hs
  rw [heq]
  have hjoint : Measurable fun p : Ω × G ↦
      (mapSMulProb p.2⁻¹ (condExpProba μ m (p.2 • p.1)) : Measure Ω) s := by
    have hact : Measurable fun p : Ω × G ↦ p.2 • p.1 := measurable_smul.comp measurable_swap
    have hpair : Measurable fun p : Ω × G ↦ (p.2⁻¹, condExpProba μ m (p.2 • p.1)) :=
      (measurable_inv.comp measurable_snd).prodMk
        (((measurable_condExpProba_inf μ).mono inf_le_right le_rfl).comp hact)
    exact (Measure.measurable_coe hs).comp
      (measurable_subtypeVal.comp (measurable_uncurry_mapSMulProb.comp hpair))
  exact hjoint.lintegral_prod_right'

/-- If $g \mapsto (g^{-1})_* \mathrm{condExpProba}\,\mu\,m\,(g \cdot x)$ is `mG`-almost
everywhere equal to $\nu$ and `mG' ≪ mG`, then `averagedCondExpProba mG' μ m x = ν`. -/
theorem averagedCondExpProba_eq_of_ae_eq {mG mG' : Measure G} [IsProbabilityMeasure mG']
    (hmG' : mG' ≪ mG) {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω} {ν : ProbabilityMeasure Ω}
    (hx : ∀ᵐ g ∂mG, mapSMulProb g⁻¹ (condExpProba μ m (g • x)) = ν) :
    averagedCondExpProba mG' μ m x = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_averagedCondExpProba]
  have hae : (fun g ↦ (mapSMulProb g⁻¹ (condExpProba μ m (g • x)) : Measure Ω)) =ᵐ[mG']
      fun _ ↦ (ν : Measure Ω) :=
    Filter.Eventually.mono (hmG'.ae_le hx) fun _ hg ↦ congrArg Subtype.val hg
  rw [Measure.bind_congr_right hae, Measure.bind_const, measure_univ, one_smul]

/-- For a measure-preserving jointly measurable group action on a standard Borel finite measure
space leaving $m \le m_\Omega$ invariant, and equivalent measures $m_G \sim m_G'$ with $m_G'$ a
probability measure: for $\mu$-almost every $x \in \Omega$,
$(g^{-1})_* \mathrm{condExpProba}\,\mu\,m\,(g \cdot x) = \mathrm{condExpProba}\,\mu\,m\,x$ for
$m_G$-almost every $g \in G$; hence `essentialEquivSet G mG μ m` is $\mu$-conull and
`averagedCondExpProba mG' μ m =ᵐ[μ] condExpProba μ m`. -/
theorem ae_mem_essentialEquivSet_and_averagedCondExpProba_eq {mG mG' : Measure G}
    [IsProbabilityMeasure mG'] (hmG' : mG' ≪ mG) (hmG : mG ≪ mG') {μ : Measure Ω}
    [IsFiniteMeasure μ] [SMulInvariantMeasure G Ω μ] (hm : m ≤ mΩ)
    (hm_inv : ∀ g : G, m.comap (g • ·) = m) :
    (∀ᵐ x ∂μ, ∀ᵐ g ∂mG,
        mapSMulProb g⁻¹ (condExpProba μ m (g • x)) = condExpProba μ m x) ∧
      μ (essentialEquivSet G mG μ m)ᶜ = 0 ∧
      averagedCondExpProba mG' μ m =ᵐ[μ] condExpProba μ m := by
  have : StandardBorelSpace (ProbabilityMeasure Ω) :=
    standardBorelSpace_probabilityMeasure_of_standardBorel Ω
  have hf₁ : Measurable fun p : G × Ω ↦ mapSMulProb p.1⁻¹ (condExpProba μ m (p.1 • p.2)) :=
    measurable_uncurry_mapSMulProb.comp
      ((measurable_inv.comp measurable_fst).prodMk
        ((measurable_condExpProba_ambient μ hm).comp measurable_smul))
  have hf₂ : Measurable fun p : G × Ω ↦ condExpProba μ m p.2 :=
    (measurable_condExpProba_ambient μ hm).comp measurable_snd
  have hmeas_eq : MeasurableSet
      {p : G × Ω | mapSMulProb p.1⁻¹ (condExpProba μ m (p.1 • p.2)) = condExpProba μ m p.2} :=
    measurableSet_eq_fun hf₁ hf₂
  have hslice : ∀ᵐ g ∂mG', ∀ᵐ x ∂μ,
      mapSMulProb g⁻¹ (condExpProba μ m (g • x)) = condExpProba μ m x := by
    refine Eventually.of_forall fun g ↦ ?_
    filter_upwards [ae_mapSMulProb_condExpProba_eq hm g (hm_inv g)] with x hx
    rw [← hx, mapSMulProb_inv_mapSMulProb]
  have hswap : ∀ᵐ x ∂μ, ∀ᵐ g ∂mG',
      mapSMulProb g⁻¹ (condExpProba μ m (g • x)) = condExpProba μ m x :=
    (Measure.ae_ae_comm hmeas_eq).mp hslice
  have hae_mG : ∀ᵐ x ∂μ, ∀ᵐ g ∂mG,
      mapSMulProb g⁻¹ (condExpProba μ m (g • x)) = condExpProba μ m x :=
    hswap.mono fun _ hx ↦ hmG.ae_le hx
  refine ⟨hae_mG, ?_, hae_mG.mono fun x hx ↦ averagedCondExpProba_eq_of_ae_eq hmG' hx⟩
  rw [← mem_ae_iff]
  exact hae_mG.mono fun x hx ↦ ⟨condExpProba μ m x, hx⟩

/-- If `mG` is right-quasi-invariant (`IsSMulQuasiInvariant Gᵐᵒᵖ G mG`) and `mG' ≪ mG`, then
`averagedCondExpProba mG' μ m` is strictly `G`-equivariant on `essentialEquivSet G mG μ m`. -/
theorem averagedCondExpProba_smul {mG mG' : Measure G} [IsProbabilityMeasure mG']
    (hmG' : mG' ≪ mG) [IsSMulQuasiInvariant Gᵐᵒᵖ G mG] {μ : Measure Ω} [IsFiniteMeasure μ] {x : Ω}
    (hx : x ∈ essentialEquivSet G mG μ m) (h : G) :
    averagedCondExpProba mG' μ m (h • x) = mapSMulProb h (averagedCondExpProba mG' μ m x) := by
  rcases hx with ⟨ν, hν⟩
  rw [averagedCondExpProba_eq_of_ae_eq hmG' hν,
    averagedCondExpProba_eq_of_ae_eq hmG' (ae_inv_smul_condExpProba_smul hν h)]

/-- The value of `averagedCondExpProba mG' μ m` depends only on the orbit values of
`condExpProba μ m`. -/
theorem averagedCondExpProba_eq_of_forall_condExpProba_eq (mG' : Measure G)
    [IsProbabilityMeasure mG'] {μ : Measure Ω} [IsFiniteMeasure μ] {x y : Ω}
    (hxy : ∀ g : G, condExpProba μ m (g • x) = condExpProba μ m (g • y)) :
    averagedCondExpProba mG' μ m x = averagedCondExpProba mG' μ m y := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [coe_averagedCondExpProba, hxy]

end AveragedCondExpProbaAPI

/-- **Mackey--Zimmer equivariant regular conditional probability theorem**: let $G$ be a locally
compact, second-countable Borel topological group with left Haar measure $m_G$, acting jointly
measurably and measure-preservingly on a standard Borel finite measure space $(\Omega, \mu)$ with
$G$-invariant sub-$\sigma$-algebra $m \le m_\Omega$. Then there exists a measurable map
$\pi' : \Omega \to \mathcal{P}(\Omega)$ agreeing $\mu$-almost everywhere with `condExpProba μ m`
and a $G$-invariant $\mu$-conull set $E \subseteq \Omega$ on which $\pi'$ is strictly
$G$-equivariant and determined by the $G$-orbit of `condExpProba μ m`. -/
theorem exists_equivariant_condExpProba_of_haar {G Ω : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] (mG : Measure G) [mG.IsHaarMeasure] [MulAction G Ω] {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSMul₂ G Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [SMulInvariantMeasure G Ω μ] (hm : m ≤ mΩ)
    (hm_inv : ∀ g : G, m.comap (g • ·) = m) :
    ∃ (π' : Ω → ProbabilityMeasure Ω) (E : Set Ω),
      Measurable π' ∧
      π' =ᵐ[μ] condExpProba μ m ∧
      μ Eᶜ = 0 ∧
      (∀ x ∈ E, ∀ h : G, h • x ∈ E ∧ π' (h • x) = mapSMulProb h (π' x)) ∧
      (∀ x y : Ω, (∀ g : G, condExpProba μ m (g • x) = condExpProba μ m (g • y)) →
        (x ∈ E ↔ y ∈ E) ∧ π' x = π' y) := by
  have hmG_ne : mG ≠ 0 := by
    intro h0
    have hpos := Measure.IsOpenPosMeasure.open_pos (μ := mG) Set.univ isOpen_univ Set.univ_nonempty
    rw [h0] at hpos
    simp at hpos
  have : IsSMulQuasiInvariant Gᵐᵒᵖ G mG := by
    rw [isSMulQuasiInvariant_iff_forall_quasiMeasurePreserving]
    intro g
    exact quasiMeasurePreserving_mul_right mG (MulOpposite.unop g)
  obtain ⟨mG', hmG'_prob, hmG'_ac, hmG_ac⟩ := exists_equiv_probMeasure_of_sigmaFinite mG hmG_ne
  obtain ⟨_, hE_conull, hae_eq⟩ :=
    ae_mem_essentialEquivSet_and_averagedCondExpProba_eq (μ := μ) hmG'_ac hmG_ac hm hm_inv
  refine ⟨averagedCondExpProba mG' μ m, essentialEquivSet G mG μ m,
    measurable_averagedCondExpProba mG' μ, hae_eq, hE_conull, ?_, ?_⟩
  · intro x hx h
    exact ⟨smul_mem_essentialEquivSet hx h, averagedCondExpProba_smul hmG'_ac hx h⟩
  · intro x y hxy
    exact ⟨mem_essentialEquivSet_of_forall_condExpProba_eq hxy,
      averagedCondExpProba_eq_of_forall_condExpProba_eq mG' hxy⟩

end EquivarianceAndMackeyZimmer

/-! ### Nontrivial positive and negative separation witnesses on `Bool` -/

section BoolWitnesses

/-- The uniform probability measure $\frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ on `Bool`. -/
noncomputable def symmetricBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional equation for `ProbabilityTheory.symmetricBoolMeasure`. -/
theorem symmetricBoolMeasure_def :
    symmetricBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- `symmetricBoolMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_symmetricBoolMeasure : IsProbabilityMeasure symmetricBoolMeasure where
  measure_univ := by
    rw [symmetricBoolMeasure_def]
    simp [ENNReal.inv_two_add_inv_two]

/-- `symmetricBoolMeasure` is invariant under the symmetric group `Equiv.Perm Bool`. -/
instance smulInvariantMeasure_perm_symmetricBoolMeasure :
    SMulInvariantMeasure (Equiv.Perm Bool) Bool symmetricBoolMeasure where
  measure_preimage_smul g s _ := by
    rw [symmetricBoolMeasure_def]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    have hneq : g true ≠ g false := fun h ↦ Bool.noConfusion (g.injective h)
    have hind : ∀ b : Bool, ((g • ·) ⁻¹' s).indicator (1 : Bool → ℝ≥0∞) b =
        s.indicator (1 : Bool → ℝ≥0∞) (g b) := fun b ↦ by
      by_cases hgb : g b ∈ s <;> simp [hgb, Equiv.Perm.smul_def]
    rw [hind true, hind false]
    cases ht : g true <;> cases hf : g false
    · exact absurd (ht.trans hf.symm) hneq
    · rw [add_comm]
    · rfl
    · exact absurd (ht.trans hf.symm) hneq

/-- A biased probability measure $\frac{1}{3}\delta_{\mathrm{true}} +
\frac{2}{3}\delta_{\mathrm{false}}$ on `Bool` that is not invariant under `Equiv.Perm Bool`. -/
noncomputable def boolBiasedMeasure : Measure Bool :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac true + (2 / 3 : ℝ≥0∞) • Measure.dirac false

/-- Definitional equation for `ProbabilityTheory.boolBiasedMeasure`. -/
theorem boolBiasedMeasure_def :
    boolBiasedMeasure =
      (1 / 3 : ℝ≥0∞) • Measure.dirac true + (2 / 3 : ℝ≥0∞) • Measure.dirac false :=
  rfl

/-- `boolBiasedMeasure` is a probability measure on `Bool`. -/
instance isProbabilityMeasure_boolBiasedMeasure : IsProbabilityMeasure boolBiasedMeasure where
  measure_univ := by
    rw [boolBiasedMeasure_def]
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [show (1 / 3 : ℝ≥0∞) + 2 / 3 = (1 + 2 : ℝ≥0∞) / 3 by rw [ENNReal.add_div],
      show (1 + 2 : ℝ≥0∞) = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)

private theorem forall_of_ae_symmetricBoolMeasure {p : Bool → Prop}
    (h : ∀ᵐ b ∂symmetricBoolMeasure, p b) (b : Bool) : p b := by
  by_contra hb
  have hzero : symmetricBoolMeasure {b} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hb) (mem_ae_iff.mp h)
  cases b <;> simp [symmetricBoolMeasure_def] at hzero

private theorem condExpProba_bot_eq_const (μ : Measure Bool) [IsProbabilityMeasure μ] (b : Bool) :
    condExpProba μ ⊥ b = ⟨μ, inferInstance⟩ := by
  have hconst : condExpProba μ ⊥ true = condExpProba μ ⊥ false := by
    have : StandardBorelSpace (ProbabilityMeasure Bool) :=
      standardBorelSpace_probabilityMeasure_of_standardBorel Bool
    have hpre : MeasurableSet[⊥] ((condExpProba μ ⊥) ⁻¹' {condExpProba μ ⊥ true}) :=
      measurable_condExpProba μ (measurableSet_singleton _)
    rcases MeasurableSpace.measurableSet_bot_iff.mp hpre with hemp | huniv
    · exfalso
      have : true ∈ (∅ : Set Bool) := hemp ▸ Set.mem_singleton (condExpProba μ ⊥ true)
      exact this
    · exact (Set.mem_singleton_iff.mp (by rw [huniv]; trivial :
        false ∈ (condExpProba μ ⊥) ⁻¹' {condExpProba μ ⊥ true})).symm
  have hall : ∀ x : Bool, condExpKernel μ ⊥ x = condExpKernel μ ⊥ true := fun x ↦ by
    cases x
    · exact (coe_condExpProba μ false).symm.trans
        ((congrArg Subtype.val hconst.symm).trans (coe_condExpProba μ true))
    · rfl
  have hcomp : condExpKernel μ ⊥ ∘ₘ μ.trim bot_le = μ := condExpKernel_comp_trim bot_le
  have htrim_univ : (μ.trim bot_le) Set.univ = 1 := by
    rw [trim_measurableSet_eq bot_le MeasurableSet.univ, measure_univ]
  apply ProbabilityMeasure.toMeasure_injective
  change (condExpProba μ ⊥ b : Measure Bool) = μ
  rw [coe_condExpProba, hall b]
  refine Eq.trans ?_ hcomp
  ext s hs
  rw [Measure.bind_apply hs (condExpKernel μ ⊥).measurable.aemeasurable]
  simp_rw [hall]
  rw [lintegral_const, htrim_univ, mul_one]

/-- Positive factorization witness on `Bool` with `symmetricBoolMeasure` and `m = ⊤`: the identity
map `id : Bool → Bool` factors almost everywhere through `condExpProba symmetricBoolMeasure ⊤`. -/
theorem exists_measurable_comp_condExpProba_ae_eq_bool_top :
    ∃ 𝔣 : ProbabilityMeasure Bool → Bool,
      Measurable 𝔣 ∧ (id : Bool → Bool) =ᵐ[symmetricBoolMeasure]
        𝔣 ∘ condExpProba symmetricBoolMeasure ⊤ :=
  exists_measurable_comp_condExpProba_ae_eq (le_rfl : (⊤ : MeasurableSpace Bool) ≤ _) measurable_id

/-- Negative factorization witness on `Bool` with `symmetricBoolMeasure` and `m = ⊥`: the
non-constant map `id : Bool → Bool` does not factor almost everywhere through
`condExpProba symmetricBoolMeasure ⊥` via any map `ProbabilityMeasure Bool → Bool`. -/
theorem not_exists_comp_condExpProba_ae_eq_id_bool_bot :
    ¬ ∃ 𝔣 : ProbabilityMeasure Bool → Bool,
        Measurable 𝔣 ∧ (id : Bool → Bool) =ᵐ[symmetricBoolMeasure]
          𝔣 ∘ condExpProba symmetricBoolMeasure ⊥ := by
  rintro ⟨𝔣, -, hae⟩
  have ht : true = 𝔣 (condExpProba symmetricBoolMeasure ⊥ true) :=
    forall_of_ae_symmetricBoolMeasure hae true
  have hf : false = 𝔣 (condExpProba symmetricBoolMeasure ⊥ false) :=
    forall_of_ae_symmetricBoolMeasure hae false
  rw [condExpProba_bot_eq_const symmetricBoolMeasure true] at ht
  rw [condExpProba_bot_eq_const symmetricBoolMeasure false] at hf
  exact Bool.noConfusion (ht.trans hf.symm)

/-- Discrete measurable space on `Equiv.Perm Bool` for finite-group equivariance witnesses. -/
local instance instMeasurableSpacePermBool : MeasurableSpace (Equiv.Perm Bool) := ⊤

/-- Discrete measurable space property on `Equiv.Perm Bool`. -/
local instance instDiscreteMeasurableSpacePermBool :
    DiscreteMeasurableSpace (Equiv.Perm Bool) := ⟨fun _ ↦ trivial⟩

/-- Measurable constant-permutation action of `Equiv.Perm Bool` on `Bool`. -/
local instance instMeasurableConstSMulPermBool :
    MeasurableConstSMul (Equiv.Perm Bool) Bool := ⟨fun _ ↦ measurable_of_countable _⟩

/-- Positive equivariance-locus witness on `Bool` with `symmetricBoolMeasure`, `G = Equiv.Perm Bool`
equipped with counting measure, and `m = ⊥`: `essentialEquivSet = Set.univ`. -/
theorem essentialEquivSet_bool_bot_eq_univ :
    essentialEquivSet (Equiv.Perm Bool) Measure.count symmetricBoolMeasure ⊥ = Set.univ := by
  ext b
  simp only [mem_essentialEquivSet_iff, Set.mem_univ, iff_true]
  refine ⟨⟨symmetricBoolMeasure, inferInstance⟩, Eventually.of_forall fun g ↦ ?_⟩
  rw [condExpProba_bot_eq_const]
  apply ProbabilityMeasure.toMeasure_injective
  exact MeasureTheory.map_smul g⁻¹ symmetricBoolMeasure

/-- Positive equivariance-locus witness on `Bool` with `symmetricBoolMeasure`, `G = Equiv.Perm Bool`
equipped with counting measure, and `m = ⊤`: `essentialEquivSet = Set.univ`. -/
theorem essentialEquivSet_bool_top_eq_univ :
    essentialEquivSet (Equiv.Perm Bool) Measure.count symmetricBoolMeasure ⊤ = Set.univ := by
  have hdirac : ∀ x : Bool, condExpKernel symmetricBoolMeasure ⊤ x = Measure.dirac x := by
    intro x
    have hreal : (condExpKernel symmetricBoolMeasure ⊤ x).real {x} = 1 := by
      have hae := condExpKernel_real_ae_eq_indicator (μ := symmetricBoolMeasure)
        (m := ⊤) le_rfl (measurableSet_singleton x)
      simpa using forall_of_ae_symmetricBoolMeasure hae x
    have henn : condExpKernel symmetricBoolMeasure ⊤ x {x} = 1 :=
      (ENNReal.toReal_eq_one_iff _).mp (by rwa [measureReal_def] at hreal)
    have hcompl : condExpKernel symmetricBoolMeasure ⊤ x {x}ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton x), henn, tsub_self]
    ext s hs
    by_cases hxs : x ∈ s
    · rw [Measure.dirac_apply' x hs, Set.indicator_of_mem hxs, Pi.one_apply]
      exact le_antisymm prob_le_one (henn ▸ measure_mono (Set.singleton_subset_iff.mpr hxs))
    · rw [Measure.dirac_apply' x hs, Set.indicator_of_notMem hxs]
      exact measure_mono_null (Set.subset_compl_singleton_iff.mpr hxs) hcompl
  ext b
  simp only [mem_essentialEquivSet_iff, Set.mem_univ, iff_true]
  refine ⟨⟨Measure.dirac b, inferInstance⟩, Eventually.of_forall fun g ↦ ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_mapSMulProb, coe_condExpProba, hdirac (g • b), ProbabilityMeasure.coe_mk,
    Measure.map_dirac' (measurable_const_smul g⁻¹), inv_smul_smul]

/-- Negative equivariance-locus witness on `Bool` with the non-invariant `boolBiasedMeasure`,
`G = Equiv.Perm Bool` equipped with counting measure, and `m = ⊥`: `essentialEquivSet = ∅`. -/
theorem essentialEquivSet_bool_biased_bot_eq_empty :
    essentialEquivSet (Equiv.Perm Bool) Measure.count boolBiasedMeasure ⊥ = ∅ := by
  ext b
  simp only [mem_essentialEquivSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ν, hν⟩
  have hall : ∀ g : Equiv.Perm Bool,
      mapSMulProb g⁻¹ (condExpProba boolBiasedMeasure ⊥ (g • b)) = ν := fun g ↦ by
    by_contra hne
    have hzero : (Measure.count : Measure (Equiv.Perm Bool)) {g} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) (mem_ae_iff.mp hν)
    simp at hzero
  have heq := congrArg (fun ρ : ProbabilityMeasure Bool ↦ (ρ : Measure Bool) {true})
    ((hall 1).trans (hall (Equiv.swap true false)).symm)
  rw [mapSMulProb_apply _ _ (measurableSet_singleton true),
    mapSMulProb_apply _ _ (measurableSet_singleton true),
    condExpProba_bot_eq_const, condExpProba_bot_eq_const] at heq
  have hpre1 : ((1 : Equiv.Perm Bool)⁻¹ • ·) ⁻¹' ({true} : Set Bool) = {true} := by
    ext x; simp
  have hpre2 : ((Equiv.swap true false)⁻¹ • ·) ⁻¹' ({true} : Set Bool) = {false} := by
    ext x; cases x <;> simp [Equiv.Perm.smul_def]
  rw [hpre1, hpre2] at heq
  simp only [ProbabilityMeasure.coe_mk, boolBiasedMeasure_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem,
    Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true, Set.indicator_of_notMem,
    Bool.false_eq_true, Pi.one_apply, mul_one, mul_zero, add_zero, zero_add] at heq
  have hreal := congrArg ENNReal.toReal heq
  norm_num at hreal

end BoolWitnesses

end ProbabilityTheory
