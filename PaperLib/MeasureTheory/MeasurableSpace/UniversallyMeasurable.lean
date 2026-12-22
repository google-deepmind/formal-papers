module

public import PaperLib.MeasureTheory.Constructions.CoanalyticSet

import PaperLib.SetTheory.Descriptive.UniversalProjective
import PaperLib.SetTheory.Descriptive.VitaliSet
import TauCeti.MeasureTheory.MeasurableSpace.Analytic

/-!
# Universally Measurable Sets, the Universal $\sigma$-Algebra, and Unique Measure Extension

This module develops universally measurable subsets (`MeasureTheory.UniversallyMeasurableSet`) and
the universal $\sigma$-algebra (`MeasurableSpace.universallyMeasurable`, $\mathcal{M}^{\mathrm{u}}$)
on an arbitrary measurable space $(X, \mathcal{M})$, establishing:
- The $\sigma$-algebra closure laws of `MeasureTheory.UniversallyMeasurableSet`, the inclusion
  $\mathcal{M} \le \mathcal{M}^{\mathrm{u}}$, discrete/top collapse, and the lattice infimum
  representation
  $\mathcal{M}^{\mathrm{u}} = \bigsqcap_{\mu \text{ finite}} \mathcal{M}^{\mathrm{ae}(\mu)}$.
- The unconditional five-way measure-class equivalence
  (`MeasureTheory.universallyMeasurableSet_tfae`) showing that universal measurability coincides
  with $\mu$-null measurability across probability, finite, $\sigma$-finite, and $s$-finite
  measures on $(X, \mathcal{M})$ (including $X = \emptyset$).
- Contravariant pullback functoriality along measurable maps
  (`MeasureTheory.UniversallyMeasurableSet.preimage`, `Measurable.universallyMeasurable`) and
  idempotence $(\mathcal{M}^{\mathrm{u}})^{\mathrm{u}} = \mathcal{M}^{\mathrm{u}}$
  (`MeasurableSpace.universallyMeasurable_idem`).
- Lusin's universal measurability theorem for analytic ($\boldsymbol{\Sigma}^1_1$) sets,
  co-analytic ($\boldsymbol{\Pi}^1_1$) sets, and sets in $\sigma(\boldsymbol{\Sigma}^1_1(X))$ on
  arbitrary Hausdorff spaces with `[OpensMeasurableSpace X]`.
- The canonical extension `MeasureTheory.Measure.toUniversallyMeasurable` of any $s$-finite measure
  $\mu$ to $(X, \mathcal{M}^{\mathrm{u}})$, preservation of finiteness and probability mass, and
  uniqueness (`MeasureTheory.eq_toUniversallyMeasurable_of_forall_measurableSet`,
  `MeasureTheory.existsUnique_measure_universallyMeasurable_extending`) proved via measurable
  null-envelope sandwiches $T \setminus N \subseteq S \subseteq T \cup N$.
- Explicit separation witnesses on the Euclidean real line $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$
  exhibiting the strict two-step hierarchy
  $\mathcal{B}(\mathbb{R}) < \mathcal{B}(\mathbb{R})^{\mathrm{u}} < \top$.

## Main declarations

- `MeasureTheory.UniversallyMeasurableSet`, `MeasureTheory.universallyMeasurableSet_def`,
  `MeasureTheory.universallyMeasurableSet_iff`, `MeasurableSet.universallyMeasurableSet`,
  `MeasureTheory.UniversallyMeasurableSet.empty`, `MeasureTheory.UniversallyMeasurableSet.univ`,
  `MeasureTheory.UniversallyMeasurableSet.compl`, `MeasureTheory.UniversallyMeasurableSet.of_compl`,
  `MeasureTheory.UniversallyMeasurableSet.compl_iff`,
  `MeasureTheory.UniversallyMeasurableSet.inter`, `MeasureTheory.UniversallyMeasurableSet.union`,
  `MeasureTheory.UniversallyMeasurableSet.diff`, `MeasureTheory.UniversallyMeasurableSet.symmDiff`,
  `MeasureTheory.UniversallyMeasurableSet.iUnion`, `MeasureTheory.UniversallyMeasurableSet.iInter`:
  universally measurable sets and $\sigma$-algebra closure laws.
- `MeasurableSpace.universallyMeasurable`, `MeasurableSpace.universallyMeasurable_def`,
  `MeasurableSpace.measurableSet_universallyMeasurable_iff`,
  `MeasurableSpace.le_universallyMeasurable`,
  `MeasurableSpace.universallyMeasurable_eq_iInf_eventuallyMeasurableSpace`,
  `MeasurableSpace.universallyMeasurable_eq_top_of_discreteMeasurableSpace`,
  `MeasurableSpace.universallyMeasurable_top`, `MeasurableSpace.universallyMeasurable_idem`:
  the universal $\sigma$-algebra $\mathcal{M}^{\mathrm{u}}$, its lattice infimum identity, discrete
  collapse, and idempotence.
- `MeasureTheory.UniversallyMeasurableSet.nullMeasurableSet`,
  `MeasureTheory.universallyMeasurableSet_iff_forall_isProbabilityMeasure`,
  `MeasureTheory.universallyMeasurableSet_iff_forall_sigmaFinite`,
  `MeasureTheory.universallyMeasurableSet_iff_forall_sFinite`,
  `MeasureTheory.universallyMeasurableSet_tfae`: unconditional equivalence across probability,
  finite, $\sigma$-finite, and $s$-finite measures.
- `MeasureTheory.UniversallyMeasurableSet.preimage`, `Measurable.universallyMeasurable`:
  measurable pullback functoriality.
- `MeasureTheory.AnalyticSet.universallyMeasurableSet`,
  `MeasureTheory.IsCoanalyticSet.universallyMeasurableSet`,
  `MeasureTheory.generateFrom_analyticSet_le_universallyMeasurable`,
  `MeasureTheory.universallyMeasurableSet_of_generateFrom_analyticSet`: Lusin's universal
  measurability for analytic, co-analytic, and $\sigma(\boldsymbol{\Sigma}^1_1)$-measurable sets.
- `MeasureTheory.universallyMeasurable_le_nullMeasurableSpace`,
  `MeasureTheory.Measure.toUniversallyMeasurable`, `MeasureTheory.toUniversallyMeasurable_def`,
  `MeasureTheory.toUniversallyMeasurable_apply_of_universallyMeasurableSet`,
  `MeasureTheory.toUniversallyMeasurable_apply_of_measurableSet`,
  `MeasureTheory.toUniversallyMeasurable_apply`, `MeasureTheory.trim_toUniversallyMeasurable`,
  `MeasureTheory.isFiniteMeasure_toUniversallyMeasurable`,
  `MeasureTheory.isProbabilityMeasure_toUniversallyMeasurable`,
  `MeasureTheory.eq_toUniversallyMeasurable_of_forall_measurableSet`,
  `MeasureTheory.existsUnique_measure_universallyMeasurable_extending`: canonical universal measure
  extension and unique extension theorem for $s$-finite measures.
- `MeasureTheory.exists_not_universallyMeasurableSet_real`,
  `MeasureTheory.universallyMeasurable_real_lt_top`,
  `MeasureTheory.exists_analyticSet_not_measurableSet_real`,
  `MeasureTheory.exists_universallyMeasurableSet_not_measurableSet_real`,
  `MeasureTheory.borel_lt_universallyMeasurable_real`,
  `MeasureTheory.exists_nontrivial_strict_universallyMeasurable_hierarchy`: strict two-step
  separation $\mathcal{B}(\mathbb{R}) < \mathcal{B}(\mathbb{R})^{\mathrm{u}} < \top$.

## References

* Galit Ashkenazi-Golan, János Flesch, Arkadi Predtetchinski, Eilon Solan, *Approximations of
  expectations under infinite product measures*, arXiv:2404.07028 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasurableSpace Set
open scoped ENNReal MeasureTheory symmDiff

/-! ### Universally measurable sets and $\sigma$-algebra closure laws -/

namespace MeasureTheory

section UniversallyMeasurableSet

variable {X : Type*} [MeasurableSpace X]

/-- A subset $s \subseteq X$ of a measurable space $(X, \mathcal{M})$ is *universally measurable* if
it is $\mu$-null measurable (`MeasureTheory.NullMeasurableSet s μ`) for every finite measure $\mu$
on $(X, \mathcal{M})$. -/
def UniversallyMeasurableSet (s : Set X) : Prop :=
  ∀ (μ : Measure X) [IsFiniteMeasure μ], NullMeasurableSet s μ

/-- Definitional unfolding of `MeasureTheory.UniversallyMeasurableSet`. -/
theorem universallyMeasurableSet_def (s : Set X) :
    UniversallyMeasurableSet s =
      (∀ (μ : Measure X) [IsFiniteMeasure μ], NullMeasurableSet s μ) :=
  rfl

/-- Characterization of `MeasureTheory.UniversallyMeasurableSet` by null measurability under every
finite measure. -/
theorem universallyMeasurableSet_iff {s : Set X} :
    UniversallyMeasurableSet s ↔
      ∀ (μ : Measure X) [IsFiniteMeasure μ], NullMeasurableSet s μ :=
  Iff.rfl

/-- Every measurable subset of $(X, \mathcal{M})$ is universally measurable. -/
theorem _root_.MeasurableSet.universallyMeasurableSet {s : Set X} (hs : MeasurableSet s) :
    UniversallyMeasurableSet s :=
  fun _ _ ↦ hs.nullMeasurableSet

namespace UniversallyMeasurableSet

/-- The empty set is universally measurable on every measurable space. -/
@[simp, grind .]
protected theorem empty : UniversallyMeasurableSet (∅ : Set X) :=
  fun _ _ ↦ nullMeasurableSet_empty

/-- The whole space `Set.univ` is universally measurable on every measurable space. -/
@[simp, grind .]
protected theorem univ : UniversallyMeasurableSet (univ : Set X) :=
  fun _ _ ↦ nullMeasurableSet_univ

/-- The complement of a universally measurable set is universally measurable. -/
protected theorem compl {s : Set X} (hs : UniversallyMeasurableSet s) :
    UniversallyMeasurableSet sᶜ :=
  fun μ _ ↦ (hs μ).compl

/-- If $s^c$ is universally measurable, then $s$ is universally measurable. -/
protected theorem of_compl {s : Set X} (hs : UniversallyMeasurableSet sᶜ) :
    UniversallyMeasurableSet s :=
  fun μ _ ↦ (hs μ).of_compl

/-- Complement invariance for `MeasureTheory.UniversallyMeasurableSet`. -/
@[simp, grind =]
theorem compl_iff {s : Set X} :
    UniversallyMeasurableSet sᶜ ↔ UniversallyMeasurableSet s :=
  ⟨.of_compl, .compl⟩

/-- Binary intersections of universally measurable sets are universally measurable. -/
@[simp]
protected theorem inter {s t : Set X} (hs : UniversallyMeasurableSet s)
    (ht : UniversallyMeasurableSet t) :
    UniversallyMeasurableSet (s ∩ t) :=
  fun μ _ ↦ (hs μ).inter (ht μ)

/-- Binary unions of universally measurable sets are universally measurable. -/
@[simp]
protected theorem union {s t : Set X} (hs : UniversallyMeasurableSet s)
    (ht : UniversallyMeasurableSet t) :
    UniversallyMeasurableSet (s ∪ t) :=
  fun μ _ ↦ (hs μ).union (ht μ)

/-- Set differences of universally measurable sets are universally measurable. -/
@[simp]
protected theorem diff {s t : Set X} (hs : UniversallyMeasurableSet s)
    (ht : UniversallyMeasurableSet t) :
    UniversallyMeasurableSet (s \ t) :=
  fun μ _ ↦ (hs μ).diff (ht μ)

/-- Symmetric differences of universally measurable sets are universally measurable. -/
@[simp]
protected theorem symmDiff {s t : Set X} (hs : UniversallyMeasurableSet s)
    (ht : UniversallyMeasurableSet t) :
    UniversallyMeasurableSet (s ∆ t) :=
  fun μ _ ↦ (hs μ).symmDiff (ht μ)

/-- Countable unions of universally measurable sets are universally measurable. -/
protected theorem iUnion {ι : Sort*} [Countable ι] {f : ι → Set X}
    (hf : ∀ i, UniversallyMeasurableSet (f i)) :
    UniversallyMeasurableSet (⋃ i, f i) :=
  fun μ _ ↦ NullMeasurableSet.iUnion fun i ↦ hf i μ

/-- Countable intersections of universally measurable sets are universally measurable. -/
protected theorem iInter {ι : Sort*} [Countable ι] {f : ι → Set X}
    (hf : ∀ i, UniversallyMeasurableSet (f i)) :
    UniversallyMeasurableSet (⋂ i, f i) :=
  fun μ _ ↦ NullMeasurableSet.iInter fun i ↦ hf i μ

end UniversallyMeasurableSet

end UniversallyMeasurableSet

end MeasureTheory

/-! ### The universal $\sigma$-algebra $\mathcal{M}^{\mathrm{u}}$ and lattice infimum identity -/

namespace MeasurableSpace

/-- The *universal $\sigma$-algebra* $\mathcal{M}^{\mathrm{u}}$ on a measurable space
$(X, \mathcal{M})$, whose measurable sets are the universally measurable subsets of $X$. -/
@[instance_reducible]
def universallyMeasurable (X : Type*) [MeasurableSpace X] : MeasurableSpace X where
  MeasurableSet' := MeasureTheory.UniversallyMeasurableSet
  measurableSet_empty := MeasureTheory.UniversallyMeasurableSet.empty
  measurableSet_compl _ hs := hs.compl
  measurableSet_iUnion _ hf := MeasureTheory.UniversallyMeasurableSet.iUnion hf

/-- Definitional unfolding of `MeasurableSpace.universallyMeasurable`. -/
theorem universallyMeasurable_def (X : Type*) [MeasurableSpace X] :
    universallyMeasurable X =
      { MeasurableSet' := MeasureTheory.UniversallyMeasurableSet
        measurableSet_empty := MeasureTheory.UniversallyMeasurableSet.empty
        measurableSet_compl := fun _ hs ↦ hs.compl
        measurableSet_iUnion := fun _ hf ↦ MeasureTheory.UniversallyMeasurableSet.iUnion hf } :=
  rfl

/-- A subset $s \subseteq X$ is measurable in `MeasurableSpace.universallyMeasurable X` if and only
if it satisfies `MeasureTheory.UniversallyMeasurableSet s`. -/
@[simp, grind =]
theorem measurableSet_universallyMeasurable_iff {X : Type*} [MeasurableSpace X] {s : Set X} :
    MeasurableSet[universallyMeasurable X] s ↔ MeasureTheory.UniversallyMeasurableSet s :=
  Iff.rfl

/-- Every measurable space $(X, m)$ is coarser than its universal $\sigma$-algebra
`MeasurableSpace.universallyMeasurable X`. -/
theorem le_universallyMeasurable (X : Type*) [m : MeasurableSpace X] :
    m ≤ universallyMeasurable X :=
  fun _ hs ↦ hs.universallyMeasurableSet

/-- In the complete lattice of $\sigma$-algebras on $X$, `MeasurableSpace.universallyMeasurable X`
coincides with the infimum of `eventuallyMeasurableSpace m (ae μ)` over all finite measures $\mu$
on $(X, m)$. -/
theorem universallyMeasurable_eq_iInf_eventuallyMeasurableSpace
    (X : Type*) [m : MeasurableSpace X] :
    universallyMeasurable X =
      ⨅ (μ : MeasureTheory.Measure X) (_ : MeasureTheory.IsFiniteMeasure μ),
        eventuallyMeasurableSpace m (MeasureTheory.ae μ) := by
  ext s
  simp only [measurableSet_universallyMeasurable_iff, measurableSet_iInf]
  rfl

/-- On a discrete measurable space (`DiscreteMeasurableSpace X`), the universal $\sigma$-algebra
collapses to $\top$. -/
theorem universallyMeasurable_eq_top_of_discreteMeasurableSpace (X : Type*) [MeasurableSpace X]
    [DiscreteMeasurableSpace X] :
    universallyMeasurable X = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ MeasurableSet.of_discrete.universallyMeasurableSet

/-- The universal $\sigma$-algebra of the discrete power-set $\sigma$-algebra $\top$ is $\top$. -/
@[simp]
theorem universallyMeasurable_top (X : Type*) :
    @universallyMeasurable X ⊤ = ⊤ :=
  @universallyMeasurable_eq_top_of_discreteMeasurableSpace X ⊤ inferInstance

end MeasurableSpace

/-! ### Measure-class equivalence across probability, finite, $\sigma$-finite, and $s$-finite
measures -/

namespace MeasureTheory

section MeasureClassEquivalence

variable {X : Type*} [MeasurableSpace X]

/-- Every universally measurable set is $\mu$-null measurable for every $s$-finite measure $\mu$ on
$(X, \mathcal{M})$. -/
theorem UniversallyMeasurableSet.nullMeasurableSet {s : Set X} (hs : UniversallyMeasurableSet s)
    (μ : Measure X) [SFinite μ] :
    NullMeasurableSet s μ := by
  obtain ⟨ν, hν, hμν, -⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  exact (@hs ν hν).mono_ac hμν

/-- Unconditional probability-measure characterization (valid even when $X$ is empty): a subset
$s \subseteq X$ is universally measurable if and only if it is $\mu$-null measurable for every
probability measure $\mu$ on $(X, \mathcal{M})$. -/
theorem universallyMeasurableSet_iff_forall_isProbabilityMeasure {s : Set X} :
    UniversallyMeasurableSet s ↔
      ∀ (μ : Measure X) [IsProbabilityMeasure μ], NullMeasurableSet s μ := by
  refine ⟨fun hs μ _ ↦ hs μ, fun h μ _ ↦ ?_⟩
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact NullMeasurableSet.of_null (by simp)
  · have : NeZero μ := ⟨hμ⟩
    have hac : μ ≪ (μ univ)⁻¹ • μ := by
      refine Measure.AbsolutelyContinuous.mk fun t _ ht ↦ ?_
      rw [smul_apply, smul_eq_mul, mul_eq_zero] at ht
      exact ht.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top μ univ))
    exact (h ((μ univ)⁻¹ • μ)).mono_ac hac

/-- $\sigma$-finite-measure characterization: a subset $s \subseteq X$ is universally measurable if
and only if it is $\mu$-null measurable for every $\sigma$-finite measure $\mu$ on
$(X, \mathcal{M})$. -/
theorem universallyMeasurableSet_iff_forall_sigmaFinite {s : Set X} :
    UniversallyMeasurableSet s ↔
      ∀ (μ : Measure X) [SigmaFinite μ], NullMeasurableSet s μ :=
  ⟨fun hs μ _ ↦ hs.nullMeasurableSet μ, fun h μ _ ↦ h μ⟩

/-- $s$-finite-measure characterization: a subset $s \subseteq X$ is universally measurable if and
only if it is $\mu$-null measurable for every $s$-finite measure $\mu$ on $(X, \mathcal{M})$. -/
theorem universallyMeasurableSet_iff_forall_sFinite {s : Set X} :
    UniversallyMeasurableSet s ↔
      ∀ (μ : Measure X) [SFinite μ], NullMeasurableSet s μ :=
  ⟨fun hs μ _ ↦ hs.nullMeasurableSet μ, fun h μ _ ↦ h μ⟩

/-- Unconditional five-way equivalence (`List.TFAE`) for `MeasureTheory.UniversallyMeasurableSet`
across probability, finite, $\sigma$-finite, and $s$-finite measures on any measurable space
$(X, \mathcal{M})$. -/
theorem universallyMeasurableSet_tfae (s : Set X) :
    List.TFAE
      [UniversallyMeasurableSet s,
        ∀ (μ : Measure X) [IsProbabilityMeasure μ], NullMeasurableSet s μ,
        ∀ (μ : Measure X) [IsFiniteMeasure μ], NullMeasurableSet s μ,
        ∀ (μ : Measure X) [SigmaFinite μ], NullMeasurableSet s μ,
        ∀ (μ : Measure X) [SFinite μ], NullMeasurableSet s μ] := by
  tfae_have 1 ↔ 2 := universallyMeasurableSet_iff_forall_isProbabilityMeasure
  tfae_have 1 ↔ 3 := universallyMeasurableSet_iff
  tfae_have 1 ↔ 4 := universallyMeasurableSet_iff_forall_sigmaFinite
  tfae_have 1 ↔ 5 := universallyMeasurableSet_iff_forall_sFinite
  tfae_finish

end MeasureClassEquivalence

/-! ### Measurable pullback functoriality and idempotence -/

section Functoriality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Contravariant pullback functoriality: the preimage of a universally measurable set under a
measurable map is universally measurable. -/
theorem UniversallyMeasurableSet.preimage {s : Set Y} {f : X → Y}
    (hs : UniversallyMeasurableSet s) (hf : Measurable f) :
    UniversallyMeasurableSet (f ⁻¹' s) :=
  fun μ _ ↦ (hs (μ.map f)).preimage ⟨hf.aemeasurable, Measure.AbsolutelyContinuous.rfl⟩

/-- Every measurable map $f : (X, \mathcal{M}_X) \to (Y, \mathcal{M}_Y)$ remains measurable between
the induced universal $\sigma$-algebras $(\mathcal{M}_X^{\mathrm{u}}, \mathcal{M}_Y^{\mathrm{u}})$.
-/
theorem _root_.Measurable.universallyMeasurable {f : X → Y} (hf : Measurable f) :
    @Measurable X Y (universallyMeasurable X) (universallyMeasurable Y) f :=
  fun _ hs ↦ UniversallyMeasurableSet.preimage hs hf

end Functoriality

end MeasureTheory

namespace MeasurableSpace

/-- Universal $\sigma$-algebra formation is idempotent:
$(\mathcal{M}^{\mathrm{u}})^{\mathrm{u}} = \mathcal{M}^{\mathrm{u}}$. -/
@[simp]
theorem universallyMeasurable_idem (X : Type*) [m : MeasurableSpace X] :
    @universallyMeasurable X (universallyMeasurable X) = universallyMeasurable X := by
  refine le_antisymm (fun s hs μ hμ ↦ ?_)
    (@le_universallyMeasurable X (universallyMeasurable X))
  have hle : universallyMeasurable X ≤
      @MeasureTheory.NullMeasurableSpace.instMeasurableSpace X m μ :=
    fun _ ht ↦ @ht μ hμ
  let μ' : @MeasureTheory.Measure X (universallyMeasurable X) := μ.completion.trim hle
  have hcomp_fin : @MeasureTheory.IsFiniteMeasure X
      (@MeasureTheory.NullMeasurableSpace.instMeasurableSpace X m μ) μ.completion :=
    @MeasureTheory.IsFiniteMeasure.mk X
      (@MeasureTheory.NullMeasurableSpace.instMeasurableSpace X m μ) μ.completion
      (@MeasureTheory.measure_lt_top X m μ hμ univ)
  have hμ'_fin : @MeasureTheory.IsFiniteMeasure X (universallyMeasurable X) μ' :=
    @MeasureTheory.isFiniteMeasure_trim X (universallyMeasurable X)
      (@MeasureTheory.NullMeasurableSpace.instMeasurableSpace X m μ) μ.completion hle hcomp_fin
  obtain ⟨t, ht, hst⟩ := @hs μ' hμ'_fin
  exact (@ht μ hμ).congr (MeasureTheory.ae_of_ae_trim hle hst.symm)

end MeasurableSpace

/-! ### Lusin's universal measurability of analytic and co-analytic sets -/

namespace MeasureTheory

section LusinUniversalMeasurability

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Lusin's universal measurability theorem for analytic sets**: on any Hausdorff topological
space $X$ whose open sets are measurable, every analytic ($\boldsymbol{\Sigma}^1_1$) subset is
universally measurable. -/
theorem AnalyticSet.universallyMeasurableSet {s : Set X} (hs : AnalyticSet s) :
    UniversallyMeasurableSet s :=
  fun μ _ ↦ hs.nullMeasurableSet μ

/-- **Lusin's universal measurability theorem for co-analytic sets**: on any Hausdorff topological
space $X$ whose open sets are measurable, every co-analytic ($\boldsymbol{\Pi}^1_1$) subset is
universally measurable. -/
theorem IsCoanalyticSet.universallyMeasurableSet {s : Set X} (hs : IsCoanalyticSet s) :
    UniversallyMeasurableSet s :=
  hs.analyticSet_compl.universallyMeasurableSet.of_compl

variable (X) in
/-- On a Hausdorff space $X$ with `[OpensMeasurableSpace X]`, the $\sigma$-algebra generated by all
analytic subsets of $X$ is contained in `MeasurableSpace.universallyMeasurable X`. -/
theorem generateFrom_analyticSet_le_universallyMeasurable :
    MeasurableSpace.generateFrom {s : Set X | AnalyticSet s} ≤ universallyMeasurable X :=
  MeasurableSpace.generateFrom_le fun _ hs ↦ hs.universallyMeasurableSet

/-- On a Hausdorff space $X$ with `[OpensMeasurableSpace X]`, every set belonging to the
$\sigma$-algebra $\sigma(\boldsymbol{\Sigma}^1_1(X))$ generated by the analytic subsets of $X$ is
universally measurable. -/
theorem universallyMeasurableSet_of_generateFrom_analyticSet {s : Set X}
    (hs : MeasurableSet[MeasurableSpace.generateFrom {t : Set X | AnalyticSet t}] s) :
    UniversallyMeasurableSet s :=
  fun μ _ ↦ NullMeasurableSet.of_generateFrom_analyticSet μ hs

end LusinUniversalMeasurability

/-! ### Canonical universal measure extension and uniqueness for $s$-finite measures -/

section MeasureExtension

variable {X : Type*} [m : MeasurableSpace X]

/-- For every $s$-finite measure $\mu$ on $(X, m)$, the universal $\sigma$-algebra
`universallyMeasurable X` is coarser than the $\mu$-null measurable $\sigma$-algebra
`NullMeasurableSpace.instMeasurableSpace`. -/
theorem universallyMeasurable_le_nullMeasurableSpace (μ : Measure X) [SFinite μ] :
    universallyMeasurable X ≤ @NullMeasurableSpace.instMeasurableSpace X m μ :=
  fun _ hs ↦ UniversallyMeasurableSet.nullMeasurableSet hs μ

/-- Canonical extension $\overline{\mu}$ of an $s$-finite measure $\mu$ on $(X, \mathcal{M})$ to the
universal $\sigma$-algebra `(X, universallyMeasurable X)`, obtained by trimming the Carathéodory
completion `μ.completion` along `universallyMeasurable_le_nullMeasurableSpace μ`. -/
noncomputable def Measure.toUniversallyMeasurable (μ : Measure X) [SFinite μ] :
    @Measure X (universallyMeasurable X) :=
  μ.completion.trim (universallyMeasurable_le_nullMeasurableSpace μ)

/-- Definitional unfolding of `MeasureTheory.Measure.toUniversallyMeasurable`. -/
theorem toUniversallyMeasurable_def (μ : Measure X) [SFinite μ] :
    μ.toUniversallyMeasurable =
      μ.completion.trim (universallyMeasurable_le_nullMeasurableSpace μ) :=
  rfl

/-- On every universally measurable subset $s \subseteq X$, `μ.toUniversallyMeasurable s` agrees
with the outer measure `μ s`. -/
theorem toUniversallyMeasurable_apply_of_universallyMeasurableSet (μ : Measure X) [SFinite μ]
    {s : Set X} (hs : UniversallyMeasurableSet s) :
    μ.toUniversallyMeasurable s = μ s :=
  trim_measurableSet_eq (universallyMeasurable_le_nullMeasurableSpace μ) hs

/-- On every ambient $\mathcal{M}$-measurable subset $s \subseteq X$, `μ.toUniversallyMeasurable s`
agrees with `μ s`. -/
theorem toUniversallyMeasurable_apply_of_measurableSet (μ : Measure X) [SFinite μ]
    {s : Set X} (hs : MeasurableSet s) :
    μ.toUniversallyMeasurable s = μ s :=
  toUniversallyMeasurable_apply_of_universallyMeasurableSet μ hs.universallyMeasurableSet

/-- Because $\mathcal{M} \le \mathcal{M}^{\mathrm{u}}$, the outer measure induced by
`μ.toUniversallyMeasurable` coincides with `μ s` on every subset $s \subseteq X$. -/
@[simp, grind =]
theorem toUniversallyMeasurable_apply (μ : Measure X) [SFinite μ] (s : Set X) :
    μ.toUniversallyMeasurable s = μ s := by
  refine le_antisymm ?_
    (le_trim (μ := μ.completion) (universallyMeasurable_le_nullMeasurableSpace μ))
  calc
    μ.toUniversallyMeasurable s
        ≤ μ.toUniversallyMeasurable (toMeasurable μ s) :=
          measure_mono (μ := μ.toUniversallyMeasurable) (subset_toMeasurable μ s)
    _ = μ (toMeasurable μ s) :=
          toUniversallyMeasurable_apply_of_measurableSet μ (measurableSet_toMeasurable μ s)
    _ = μ s := measure_toMeasurable s

/-- Trimming `μ.toUniversallyMeasurable` back to the original $\sigma$-algebra $\mathcal{M}$
recovers $\mu$. -/
@[simp]
theorem trim_toUniversallyMeasurable (μ : Measure X) [SFinite μ] :
    μ.toUniversallyMeasurable.trim (le_universallyMeasurable X) = μ := by
  ext s hs
  rw [trim_measurableSet_eq (le_universallyMeasurable X) hs,
    toUniversallyMeasurable_apply_of_measurableSet μ hs]

/-- If $\mu$ is a finite measure on $(X, \mathcal{M})$, then `μ.toUniversallyMeasurable` is a finite
measure on `(X, universallyMeasurable X)`. -/
instance isFiniteMeasure_toUniversallyMeasurable (μ : Measure X) [IsFiniteMeasure μ] :
    @IsFiniteMeasure X (universallyMeasurable X) μ.toUniversallyMeasurable :=
  @IsFiniteMeasure.mk X (universallyMeasurable X) μ.toUniversallyMeasurable (by
    rw [toUniversallyMeasurable_apply_of_measurableSet μ MeasurableSet.univ]
    exact measure_lt_top μ univ)

/-- If $\mu$ is a probability measure on $(X, \mathcal{M})$, then `μ.toUniversallyMeasurable` is a
probability measure on `(X, universallyMeasurable X)`. -/
instance isProbabilityMeasure_toUniversallyMeasurable (μ : Measure X) [IsProbabilityMeasure μ] :
    @IsProbabilityMeasure X (universallyMeasurable X) μ.toUniversallyMeasurable :=
  @IsProbabilityMeasure.mk X (universallyMeasurable X) μ.toUniversallyMeasurable (by
    rw [toUniversallyMeasurable_apply_of_measurableSet μ MeasurableSet.univ]
    exact measure_univ)

/-- **Uniqueness of universal measure extension**: if $\mu$ is an $s$-finite measure on
$(X, \mathcal{M})$ and $\nu$ is any measure on `(X, universallyMeasurable X)` agreeing with $\mu$ on
$\mathcal{M}$, then $\nu = \mu.\mathrm{toUniversallyMeasurable}$. -/
theorem eq_toUniversallyMeasurable_of_forall_measurableSet {μ : Measure X} [SFinite μ]
    {ν : @Measure X (universallyMeasurable X)} (hν : ∀ s, MeasurableSet s → ν s = μ s) :
    ν = μ.toUniversallyMeasurable := by
  refine @Measure.ext X (universallyMeasurable X) ν μ.toUniversallyMeasurable fun s hs ↦ ?_
  obtain ⟨t, ht, hst⟩ := UniversallyMeasurableSet.nullMeasurableSet hs μ
  let N : Set X := toMeasurable μ (s ∆ t)
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ (s ∆ t)
  have hN_zero : μ N = 0 := by
    rw [measure_toMeasurable, measure_symmDiff_eq_zero_iff]
    exact hst
  have hsub_dt : s ∆ t ⊆ N := subset_toMeasurable μ (s ∆ t)
  have hsub_lo : t \ N ⊆ s := fun x hx ↦ by
    by_contra hxs
    exact hx.2 (hsub_dt (Or.inr ⟨hx.1, hxs⟩))
  have hsub_hi : s ⊆ t ∪ N := fun x hxs ↦ by
    by_cases hxt : x ∈ t
    · exact Or.inl hxt
    · exact Or.inr (hsub_dt (Or.inl ⟨hxs, hxt⟩))
  have hμ_diff : μ (t \ N) = μ t := by
    refine le_antisymm (measure_mono sdiff_subset) ?_
    calc
      μ t ≤ μ ((t \ N) ∪ N) := measure_mono (subset_sdiff_union t N)
      _ ≤ μ (t \ N) + μ N := measure_union_le (t \ N) N
      _ = μ (t \ N) := by rw [hN_zero, add_zero]
  have hμ_union : μ (t ∪ N) = μ t := by
    refine le_antisymm ?_ (measure_mono subset_union_left)
    calc
      μ (t ∪ N) ≤ μ t + μ N := measure_union_le t N
      _ = μ t := by rw [hN_zero, add_zero]
  have hν_lo : μ t ≤ ν s := by
    rw [← hμ_diff, ← hν (t \ N) (ht.diff hN_meas)]
    exact measure_mono (μ := ν) hsub_lo
  have hν_hi : ν s ≤ μ t := by
    calc
      ν s ≤ ν (t ∪ N) := measure_mono (μ := ν) hsub_hi
      _ = μ (t ∪ N) := hν (t ∪ N) (ht.union hN_meas)
      _ = μ t := hμ_union
  rw [toUniversallyMeasurable_apply_of_universallyMeasurableSet μ hs, measure_congr hst]
  exact le_antisymm hν_hi hν_lo

/-- Every $s$-finite measure $\mu$ on $(X, \mathcal{M})$ extends **uniquely** to a measure on the
universal $\sigma$-algebra `(X, universallyMeasurable X)`. -/
theorem existsUnique_measure_universallyMeasurable_extending (μ : Measure X) [SFinite μ] :
    ∃! ν : @Measure X (universallyMeasurable X), ∀ s, MeasurableSet s → ν s = μ s :=
  ⟨μ.toUniversallyMeasurable,
    fun _ hs ↦ toUniversallyMeasurable_apply_of_measurableSet μ hs,
    fun _ hν ↦ eq_toUniversallyMeasurable_of_forall_measurableSet hν⟩

end MeasureExtension

/-! ### Strict two-step separation $\mathcal{B}(\mathbb{R}) < \mathcal{B}(\mathbb{R})^{\mathrm{u}} <
\top$ on $\mathbb{R}$ -/

section RealSeparationWitnesses

private lemma not_universallyMeasurableSet_vitaliSetIco :
    ¬ UniversallyMeasurableSet Descriptive.vitaliSetIco :=
  fun h ↦ Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet (h.nullMeasurableSet volume)

/-- On the Euclidean real line $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$, there exists a subset (any
Vitali transversal in $[0, 1)$) that is not universally measurable. -/
theorem exists_not_universallyMeasurableSet_real :
    ∃ s : Set ℝ, ¬ UniversallyMeasurableSet s :=
  ⟨Descriptive.vitaliSetIco, not_universallyMeasurableSet_vitaliSetIco⟩

/-- On $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$, the universal $\sigma$-algebra is strictly coarser
than the discrete power-set $\sigma$-algebra $\top$. -/
theorem universallyMeasurable_real_lt_top :
    universallyMeasurable ℝ < (⊤ : MeasurableSpace ℝ) := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  obtain ⟨s, hs⟩ := exists_not_universallyMeasurableSet_real
  have htop : MeasurableSet[⊤] s := trivial
  rw [← heq, measurableSet_universallyMeasurable_iff] at htop
  exact hs htop

/-- On the Euclidean real line $\mathbb{R}$, there exists an analytic ($\boldsymbol{\Sigma}^1_1$)
subset that is not Borel measurable. -/
theorem exists_analyticSet_not_measurableSet_real :
    ∃ s : Set ℝ, AnalyticSet s ∧ ¬ MeasurableSet s := by
  obtain ⟨s, hs_sig, hs_not_pi⟩ :=
    Descriptive.exists_isProjectiveSigma_not_isProjectivePi_of_polish
      (X := ℝ) Set.not_countable_univ 1
  exact ⟨s, hs_sig.analyticSet, fun hm ↦ hs_not_pi hm.isProjectiveDelta_one.isProjectivePi⟩

/-- On $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$, there exists a universally measurable subset that is
not Borel measurable. -/
theorem exists_universallyMeasurableSet_not_measurableSet_real :
    ∃ s : Set ℝ, UniversallyMeasurableSet s ∧ ¬ MeasurableSet s := by
  obtain ⟨s, hs_ana, hs_not_meas⟩ := exists_analyticSet_not_measurableSet_real
  exact ⟨s, hs_ana.universallyMeasurableSet, hs_not_meas⟩

/-- On the Euclidean real line $\mathbb{R}$, the Borel $\sigma$-algebra `borel ℝ` is strictly
coarser than the universal $\sigma$-algebra `universallyMeasurable ℝ`. -/
theorem borel_lt_universallyMeasurable_real :
    borel ℝ < universallyMeasurable ℝ := by
  have hle : borel ℝ ≤ universallyMeasurable ℝ := by
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact le_universallyMeasurable ℝ
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨s, hs_univ, hs_not_meas⟩ := exists_universallyMeasurableSet_not_measurableSet_real
  apply hs_not_meas
  rw [BorelSpace.measurable_eq (α := ℝ), heq, measurableSet_universallyMeasurable_iff]
  exact hs_univ

/-- `[Nontrivial]` Polish standard Borel space witness exhibiting the strict two-step hierarchy
$m < m^{\mathrm{u}} < \top$. -/
theorem exists_nontrivial_strict_universallyMeasurable_hierarchy :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (_ : PolishSpace X)
      (m : MeasurableSpace X) (_ : BorelSpace X),
      m < @universallyMeasurable X m ∧
      @universallyMeasurable X m < (⊤ : MeasurableSpace X) :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa only [BorelSpace.measurable_eq (α := ℝ)] using borel_lt_universallyMeasurable_real,
    universallyMeasurable_real_lt_top⟩

end RealSeparationWitnesses

end MeasureTheory
