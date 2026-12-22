module

public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Null-Set $\sigma$-Algebra Augmentation, Eventual Measurability, and Trimmed Completeness

This module formalizes the $P$-null augmentation $\mathcal{F}^P = \sigma(\mathcal{F} \cup
\mathcal{N}_P)$ of a $\sigma$-algebra $\mathcal{F}$ on a measurable space $(\Omega, \mathcal{F}_0)$
equipped with a measure $P$, bridging the generated ambient-null augmentation directly with
`eventuallyMeasurableSpace` and trimmed measure completeness:
- The ambient $P$-null set system `MeasureTheory.nullSetSystem`
  ($\mathcal{N}_P = \{A \in \mathcal{F}_0 \mid P(A) = 0\}$), its closure under measurable
  intersections, set differences, and finite/countable unions, and its antitone behavior and
  invariance under mutual absolute continuity.
- The augmented $\sigma$-algebra `MeasureTheory.augmentSigma` ($\mathcal{F}^P$), its monotonicity in
  $\mathcal{F}$ and $P$, upper bound $\mathcal{F}^P \le \mathcal{F}_0$, fixed-point property at
  $\mathcal{F}_0$, and idempotence $(\mathcal{F}^P)^P = \mathcal{F}^P$.
- The symmetric-difference characterization of $\mathcal{F}^P$-measurable sets via
  $\mathcal{N}_P$, the exact lattice identity
  $\mathcal{F}^P = \mathcal{F}_0 \sqcap \mathrm{eventuallyMeasurableSpace}(\mathcal{F},
  \mathrm{ae}(P))$ when $\mathcal{F} \le \mathcal{F}_0$, the collapse
  $\mathcal{F}^P = \mathrm{eventuallyMeasurableSpace}(\mathcal{F}, \mathrm{ae}(P))$ under
  completeness of $P$, and preservation of completeness, finiteness, and probability total mass for
  the trimmed measure $P|_{\mathcal{F}^P}$.
- An explicit incomplete probability-measure witness on `Fin 3` (`MeasureTheory.fin3DiracZero` on
  `MeasureTheory.fin3SingletonZeroSigma`) exhibiting the strict three-tier separation
  $\perp < \perp^P < \mathrm{eventuallyMeasurableSpace}(\perp, \mathrm{ae}(P))$, demonstrating both
  the nontriviality of `MeasureTheory.augmentSigma` and the sharpness of `[P.IsComplete]`.

## Main declarations

- `MeasureTheory.nullSetSystem`, `MeasureTheory.nullSetSystem_def`,
  `MeasureTheory.mem_nullSetSystem_iff`: the collection $\mathcal{N}_P$ of
  $\mathcal{F}_0$-measurable $P$-null sets and its membership characterization.
- `MeasureTheory.empty_mem_nullSetSystem`, `MeasureTheory.inter_mem_nullSetSystem_left`,
  `MeasureTheory.inter_mem_nullSetSystem_right`, `MeasureTheory.diff_mem_nullSetSystem`,
  `MeasureTheory.union_mem_nullSetSystem`, `MeasureTheory.iUnion_mem_nullSetSystem`,
  `MeasureTheory.nullSetSystem_anti`, `MeasureTheory.nullSetSystem_eq_of_absolutelyContinuous`:
  closure and absolute-continuity properties of `MeasureTheory.nullSetSystem`.
- `MeasureTheory.augmentSigma`, `MeasureTheory.augmentSigma_def`,
  `MeasureTheory.measurableSet_augmentSigma_of_measurableSet`,
  `MeasureTheory.measurableSet_augmentSigma_of_mem_nullSetSystem`,
  `MeasureTheory.le_augmentSigma`, `MeasureTheory.augmentSigma_mono`,
  `MeasureTheory.augmentSigma_mono_measure`,
  `MeasureTheory.augmentSigma_eq_of_absolutelyContinuous`, `MeasureTheory.augmentSigma_le`,
  `MeasureTheory.augmentSigma_self`,
  `MeasureTheory.augmentSigma_idem`: order, monotonicity, invariance, and idempotence properties of
  $\mathcal{F}^P$.
- `MeasureTheory.exists_measurableSet_ae_eq_of_measurableSet_augmentSigma`,
  `MeasureTheory.augmentSigma_le_eventuallyMeasurableSpace`,
  `MeasureTheory.nullMeasurableSet_of_measurableSet_augmentSigma`,
  `MeasureTheory.measurableSet_augmentSigma_of_symmDiff_mem_nullSetSystem`,
  `MeasureTheory.measurableSet_augmentSigma_iff_exists_symmDiff_mem_nullSetSystem`,
  `MeasureTheory.augmentSigma_eq_inf_eventuallyMeasurableSpace`: symmetric-difference and
  `eventuallyMeasurableSpace` characterizations of $\mathcal{F}^P$ without assuming completeness.
- `MeasureTheory.measurableSet_augmentSigma_of_measure_eq_zero`,
  `MeasureTheory.measurableSet_augmentSigma_iff_exists_measurableSet_ae_eq`,
  `MeasureTheory.augmentSigma_eq_eventuallyMeasurableSpace`,
  `MeasureTheory.isComplete_trim_augmentSigma`, `MeasureTheory.isFiniteMeasure_trim_augmentSigma`,
  `MeasureTheory.isProbabilityMeasure_trim_augmentSigma`: complete-measure characterizations and
  trimmed-measure preservation theorems.
- `MeasureTheory.fin3SingletonZeroSigma`, `MeasureTheory.fin3DiracZero`,
  `MeasureTheory.isProbabilityMeasure_fin3DiracZero`, `MeasureTheory.not_isComplete_fin3DiracZero`,
  `MeasureTheory.bot_lt_augmentSigma_fin3DiracZero`,
  `MeasureTheory.augmentSigma_lt_eventuallyMeasurableSpace_fin3DiracZero`,
  `MeasureTheory.exists_incomplete_augmentSigma_lt_eventuallyMeasurableSpace_fin3`,
  `MeasureTheory.exists_incomplete_augmentSigma_lt_eventuallyMeasurableSpace`: explicit
  incomplete-measure separation witness on `Fin 3`.

## References

* S. S. Sangodele, M. E. Egwe, *Haar Measure on Fuzzy Lie Group*, arXiv:2607.11927 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasurableSpace Set
open scoped symmDiff

namespace MeasureTheory

section NullAugmentation

variable {Ω : Type*}

/-! ### Null-set system $\mathcal{N}_P$ and closure properties -/

/-- The collection $\mathcal{N}_P = \{A \in m_0 \mid P(A) = 0\}$ of $m_0$-measurable $P$-null
subsets of $\Omega$. -/
def nullSetSystem [m₀ : MeasurableSpace Ω] (P : Measure Ω) : Set (Set Ω) :=
  {A : Set Ω | MeasurableSet[m₀] A ∧ P A = 0}

/-- Definitional unfolding of `MeasureTheory.nullSetSystem`. -/
theorem nullSetSystem_def [m₀ : MeasurableSpace Ω] (P : Measure Ω) :
    nullSetSystem P = {A : Set Ω | MeasurableSet[m₀] A ∧ P A = 0} :=
  rfl

/-- Membership characterization for `MeasureTheory.nullSetSystem`. -/
@[simp, grind =]
theorem mem_nullSetSystem_iff [m₀ : MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω} :
    A ∈ nullSetSystem P ↔ MeasurableSet[m₀] A ∧ P A = 0 :=
  Iff.rfl

/-- The empty set belongs to `MeasureTheory.nullSetSystem` for every measure $P$. -/
theorem empty_mem_nullSetSystem [MeasurableSpace Ω] (P : Measure Ω) :
    ∅ ∈ nullSetSystem P :=
  ⟨MeasurableSet.empty, measure_empty⟩

/-- `MeasureTheory.nullSetSystem` is closed under intersection on the right with any ambient
measurable set. -/
theorem inter_mem_nullSetSystem_left [m₀ : MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    (hA : A ∈ nullSetSystem P) (hB : MeasurableSet[m₀] B) :
    A ∩ B ∈ nullSetSystem P :=
  ⟨hA.1.inter hB, measure_mono_null inter_subset_left hA.2⟩

/-- `MeasureTheory.nullSetSystem` is closed under intersection on the left with any ambient
measurable set. -/
theorem inter_mem_nullSetSystem_right [m₀ : MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    (hA : MeasurableSet[m₀] A) (hB : B ∈ nullSetSystem P) :
    A ∩ B ∈ nullSetSystem P :=
  ⟨hA.inter hB.1, measure_mono_null inter_subset_right hB.2⟩

/-- `MeasureTheory.nullSetSystem` is closed under set difference by any ambient measurable set. -/
theorem diff_mem_nullSetSystem [m₀ : MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    (hA : A ∈ nullSetSystem P) (hB : MeasurableSet[m₀] B) :
    A \ B ∈ nullSetSystem P :=
  ⟨hA.1.diff hB, measure_mono_null sdiff_subset hA.2⟩

/-- `MeasureTheory.nullSetSystem` is closed under binary unions. -/
theorem union_mem_nullSetSystem [MeasurableSpace Ω] {P : Measure Ω} {A B : Set Ω}
    (hA : A ∈ nullSetSystem P) (hB : B ∈ nullSetSystem P) :
    A ∪ B ∈ nullSetSystem P :=
  ⟨hA.1.union hB.1, measure_union_null hA.2 hB.2⟩

/-- `MeasureTheory.nullSetSystem` is closed under countable unions. -/
theorem iUnion_mem_nullSetSystem {ι : Sort*} [Countable ι] [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → Set Ω} (hf : ∀ i, f i ∈ nullSetSystem P) :
    (⋃ i, f i) ∈ nullSetSystem P :=
  ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, measure_iUnion_null fun i ↦ (hf i).2⟩

/-- If $P \ll Q$, then every $Q$-null ambient measurable set is $P$-null ambient measurable. -/
theorem nullSetSystem_anti [MeasurableSpace Ω] {P Q : Measure Ω} (hPQ : P ≪ Q) :
    nullSetSystem Q ⊆ nullSetSystem P :=
  fun _ hA ↦ ⟨hA.1, hPQ hA.2⟩

/-- Mutually absolutely continuous measures have identical ambient null-set systems. -/
theorem nullSetSystem_eq_of_absolutelyContinuous [MeasurableSpace Ω] {P Q : Measure Ω}
    (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    nullSetSystem P = nullSetSystem Q :=
  Subset.antisymm (nullSetSystem_anti hQP) (nullSetSystem_anti hPQ)

/-! ### Augmented $\sigma$-algebra $\mathcal{F}^P$, `eventuallyMeasurableSpace`, and trimming -/

/-- The augmented $\sigma$-algebra $\mathcal{F}^P = \sigma(m \cup \mathcal{N}_P)$ obtained by
adjoining all ambient $m_0$-measurable $P$-null sets to a $\sigma$-algebra $m$ on $\Omega$. -/
@[instance_reducible]
def augmentSigma (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) :
    MeasurableSpace Ω :=
  MeasurableSpace.generateFrom ({s : Set Ω | MeasurableSet[m] s} ∪ nullSetSystem P)

/-- Definitional unfolding of `MeasureTheory.augmentSigma`. -/
theorem augmentSigma_def (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) :
    augmentSigma m P =
      MeasurableSpace.generateFrom ({s : Set Ω | MeasurableSet[m] s} ∪ nullSetSystem P) :=
  rfl

/-- Every $m$-measurable set is measurable in `MeasureTheory.augmentSigma`. -/
theorem measurableSet_augmentSigma_of_measurableSet {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    (P : Measure Ω) {s : Set Ω} (hs : MeasurableSet[m] s) :
    MeasurableSet[augmentSigma m P] s :=
  measurableSet_generateFrom (Or.inl hs)

/-- Every set in `MeasureTheory.nullSetSystem` is measurable in `MeasureTheory.augmentSigma`. -/
theorem measurableSet_augmentSigma_of_mem_nullSetSystem (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) {A : Set Ω} (hA : A ∈ nullSetSystem P) :
    MeasurableSet[augmentSigma m P] A :=
  measurableSet_generateFrom (Or.inr hA)

/-- Every $\sigma$-algebra $m$ is contained in its $P$-null augmentation
`MeasureTheory.augmentSigma`. -/
theorem le_augmentSigma (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) :
    m ≤ augmentSigma m P :=
  fun _ hs ↦ measurableSet_augmentSigma_of_measurableSet P hs

/-- `MeasureTheory.augmentSigma` is monotone with respect to the $\sigma$-algebra $m$. -/
theorem augmentSigma_mono {m₁ m₂ : MeasurableSpace Ω} [MeasurableSpace Ω] (P : Measure Ω)
    (hm : m₁ ≤ m₂) :
    augmentSigma m₁ P ≤ augmentSigma m₂ P :=
  generateFrom_le fun _ hs ↦ hs.elim
    (fun hs₁ ↦ measurableSet_augmentSigma_of_measurableSet P (hm _ hs₁))
    (measurableSet_augmentSigma_of_mem_nullSetSystem m₂ P)

/-- If $P \ll Q$, then the $Q$-augmentation of $m$ is contained in the $P$-augmentation of $m$. -/
theorem augmentSigma_mono_measure (m : MeasurableSpace Ω) [MeasurableSpace Ω] {P Q : Measure Ω}
    (hPQ : P ≪ Q) :
    augmentSigma m Q ≤ augmentSigma m P :=
  generateFrom_le fun _ hs ↦ hs.elim
    (measurableSet_augmentSigma_of_measurableSet P)
    (fun hA ↦ measurableSet_augmentSigma_of_mem_nullSetSystem m P (nullSetSystem_anti hPQ hA))

/-- Mutually absolutely continuous measures induce identical null-augmented $\sigma$-algebras. -/
theorem augmentSigma_eq_of_absolutelyContinuous (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    {P Q : Measure Ω} (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    augmentSigma m P = augmentSigma m Q :=
  le_antisymm (augmentSigma_mono_measure m hQP) (augmentSigma_mono_measure m hPQ)

/-- If $m \le m_0$, then `MeasureTheory.augmentSigma` remains a sub-$\sigma$-algebra of $m_0$. -/
theorem augmentSigma_le {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    (hm : m ≤ m₀) :
    augmentSigma m P ≤ m₀ :=
  generateFrom_le (by rintro s (hs | hs); exacts [hm s hs, hs.1])

/-- Augmenting the ambient $\sigma$-algebra $m_0$ by its own $P$-null sets leaves $m_0$
unchanged. -/
@[simp]
theorem augmentSigma_self [m₀ : MeasurableSpace Ω] (P : Measure Ω) :
    augmentSigma m₀ P = m₀ :=
  le_antisymm (augmentSigma_le P le_rfl) (le_augmentSigma m₀ P)

/-- Null-set augmentation is idempotent: $(\mathcal{F}^P)^P = \mathcal{F}^P$. -/
@[simp]
theorem augmentSigma_idem (m : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) :
    augmentSigma (augmentSigma m P) P = augmentSigma m P :=
  le_antisymm
    (generateFrom_le fun _ hs ↦ hs.elim id (measurableSet_augmentSigma_of_mem_nullSetSystem m P))
    (le_augmentSigma (augmentSigma m P) P)

/-- `MeasureTheory.augmentSigma` is contained in the $\sigma$-algebra
`eventuallyMeasurableSpace m (ae P)` of sets $P$-almost everywhere equal to $m$-measurable sets. -/
theorem augmentSigma_le_eventuallyMeasurableSpace (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    augmentSigma m P ≤ eventuallyMeasurableSpace m (ae P) :=
  generateFrom_le (by
    rintro s (hs | hs)
    · exact ⟨s, hs, .rfl⟩
    · exact ⟨∅, @MeasurableSet.empty Ω m, ae_eq_empty.mpr hs.2⟩)

/-- Every set measurable in `MeasureTheory.augmentSigma` is $P$-almost everywhere equal to an
$m$-measurable set. -/
theorem exists_measurableSet_ae_eq_of_measurableSet_augmentSigma {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {s : Set Ω} (hs : MeasurableSet[augmentSigma m P] s) :
    ∃ t, MeasurableSet[m] t ∧ s =ᵐ[P] t :=
  augmentSigma_le_eventuallyMeasurableSpace m P s hs

/-- Whenever $m \le m_0$, every set measurable in `MeasureTheory.augmentSigma` is $P$-null
measurable (`MeasureTheory.NullMeasurableSet`). -/
theorem nullMeasurableSet_of_measurableSet_augmentSigma {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} (hm : m ≤ m₀) {s : Set Ω}
    (hs : MeasurableSet[augmentSigma m P] s) :
    NullMeasurableSet s P := by
  obtain ⟨t, ht, hst⟩ := exists_measurableSet_ae_eq_of_measurableSet_augmentSigma hs
  exact ⟨t, hm t ht, hst⟩

/-- If $t$ is $m$-measurable and the symmetric difference $s \triangle t$ belongs to
`MeasureTheory.nullSetSystem`, then $s$ is measurable in `MeasureTheory.augmentSigma`. -/
theorem measurableSet_augmentSigma_of_symmDiff_mem_nullSetSystem {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} {s t : Set Ω} (ht : MeasurableSet[m] t)
    (hd : symmDiff s t ∈ nullSetSystem P) :
    MeasurableSet[augmentSigma m P] s := by
  have ht' : MeasurableSet[augmentSigma m P] t :=
    measurableSet_augmentSigma_of_measurableSet P ht
  have hd' : MeasurableSet[augmentSigma m P] (s ∆ t) :=
    measurableSet_augmentSigma_of_mem_nullSetSystem m P hd
  simpa only [symmDiff_symmDiff_cancel_right] using
    @MeasurableSet.symmDiff Ω (augmentSigma m P) (s ∆ t) t hd' ht'

/-- When $m \le m_0$, a subset $s \subseteq \Omega$ is measurable in `MeasureTheory.augmentSigma`
if and only if $s \triangle t \in \mathcal{N}_P$ for some $m$-measurable set $t$. -/
theorem measurableSet_augmentSigma_iff_exists_symmDiff_mem_nullSetSystem {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} (hm : m ≤ m₀) {s : Set Ω} :
    MeasurableSet[augmentSigma m P] s ↔
      ∃ t, MeasurableSet[m] t ∧ symmDiff s t ∈ nullSetSystem P := by
  refine ⟨fun hs ↦ ?_, fun ⟨t, ht, hd⟩ ↦
    measurableSet_augmentSigma_of_symmDiff_mem_nullSetSystem ht hd⟩
  obtain ⟨t, ht, hst⟩ := exists_measurableSet_ae_eq_of_measurableSet_augmentSigma hs
  have hs₀ : MeasurableSet[m₀] s := augmentSigma_le P hm s hs
  exact ⟨t, ht, hs₀.symmDiff (hm t ht), measure_symmDiff_eq_zero_iff.mpr hst⟩

/-- When $m \le m_0$, the ambient-null augmentation `MeasureTheory.augmentSigma` coincides with the
infimum $m_0 \sqcap \mathrm{eventuallyMeasurableSpace}(m, \mathrm{ae}(P))$. -/
theorem augmentSigma_eq_inf_eventuallyMeasurableSpace {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (P : Measure Ω) (hm : m ≤ m₀) :
    augmentSigma m P = m₀ ⊓ eventuallyMeasurableSpace m (ae P) := by
  refine le_antisymm
    (le_inf (augmentSigma_le P hm) (augmentSigma_le_eventuallyMeasurableSpace m P)) fun s hs ↦ ?_
  obtain ⟨hs₀, t, ht, hst⟩ := measurableSet_inf.mp hs
  exact measurableSet_augmentSigma_of_symmDiff_mem_nullSetSystem ht
    ⟨hs₀.symmDiff (hm t ht), measure_symmDiff_eq_zero_iff.mpr hst⟩

/-- Under a complete measure $P$, every $P$-null subset is measurable in
`MeasureTheory.augmentSigma`. -/
theorem measurableSet_augmentSigma_of_measure_eq_zero (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω) [hP : P.IsComplete] {s : Set Ω} (hs : P s = 0) :
    MeasurableSet[augmentSigma m P] s :=
  measurableSet_augmentSigma_of_mem_nullSetSystem m P ⟨Measure.IsComplete.out hP s hs, hs⟩

/-- Under a complete ambient measure $P$, a set $s \subseteq \Omega$ is measurable in
`MeasureTheory.augmentSigma` if and only if $s =^P t$ for some $m$-measurable set $t$. -/
theorem measurableSet_augmentSigma_iff_exists_measurableSet_ae_eq {m : MeasurableSpace Ω}
    [MeasurableSpace Ω] (P : Measure Ω) [hP : P.IsComplete] {s : Set Ω} :
    MeasurableSet[augmentSigma m P] s ↔ ∃ t, MeasurableSet[m] t ∧ s =ᵐ[P] t := by
  refine ⟨exists_measurableSet_ae_eq_of_measurableSet_augmentSigma, ?_⟩
  rintro ⟨t, ht, hst⟩
  have hdiff : P (s ∆ t) = 0 := measure_symmDiff_eq_zero_iff.mpr hst
  exact measurableSet_augmentSigma_of_symmDiff_mem_nullSetSystem ht
    ⟨Measure.IsComplete.out hP (s ∆ t) hdiff, hdiff⟩

/-- Under a complete ambient measure $P$, `MeasureTheory.augmentSigma` coincides with
`eventuallyMeasurableSpace m (ae P)`. -/
theorem augmentSigma_eq_eventuallyMeasurableSpace (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [P.IsComplete] :
    augmentSigma m P = eventuallyMeasurableSpace m (ae P) :=
  MeasurableSpace.ext fun _ ↦ measurableSet_augmentSigma_iff_exists_measurableSet_ae_eq P

/-- If $(\Omega, m_0, P)$ is a complete measure space and $m \le m_0$, then the trimmed measure
`MeasureTheory.Measure.trim` on `MeasureTheory.augmentSigma` is complete. -/
theorem isComplete_trim_augmentSigma {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [P.IsComplete] (hm : m ≤ m₀) :
    (P.trim (augmentSigma_le P hm)).IsComplete :=
  ⟨fun _ hs ↦ measurableSet_augmentSigma_of_measure_eq_zero m P
    (measure_eq_zero_of_trim_eq_zero (augmentSigma_le P hm) hs)⟩

/-- If $P$ is a finite measure on $(\Omega, m_0)$ and $m \le m_0$, then the trimmed measure on
`MeasureTheory.augmentSigma` is a finite measure. -/
theorem isFiniteMeasure_trim_augmentSigma {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (hm : m ≤ m₀) :
    @IsFiniteMeasure Ω (augmentSigma m P) (P.trim (augmentSigma_le P hm)) :=
  @IsFiniteMeasure.mk Ω (augmentSigma m P) (P.trim (augmentSigma_le P hm)) (by
    rw [trim_measurableSet_eq (augmentSigma_le P hm) (@MeasurableSet.univ Ω (augmentSigma m P))]
    exact measure_lt_top P univ)

/-- If $P$ is a probability measure on $(\Omega, m_0)$ and $m \le m_0$, then the trimmed measure
on `MeasureTheory.augmentSigma` is a probability measure. -/
theorem isProbabilityMeasure_trim_augmentSigma {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ m₀) :
    @IsProbabilityMeasure Ω (augmentSigma m P) (P.trim (augmentSigma_le P hm)) :=
  @IsProbabilityMeasure.mk Ω (augmentSigma m P) (P.trim (augmentSigma_le P hm)) (by
    rw [trim_measurableSet_eq (augmentSigma_le P hm) (@MeasurableSet.univ Ω (augmentSigma m P))]
    exact measure_univ)

end NullAugmentation

/-! ### Incomplete-measure separation witness on `Fin 3` -/

/-- The four-element $\sigma$-algebra $\{\emptyset, \{0\}, \{1, 2\}, \mathrm{univ}\}$ on `Fin 3`
generated by the singleton $\{(0 : \mathrm{Fin}\, 3)\}$. -/
@[instance_reducible]
def fin3SingletonZeroSigma : MeasurableSpace (Fin 3) :=
  MeasurableSpace.generateFrom {{(0 : Fin 3)}}

section Fin3IncompleteSeparation

attribute [local instance] fin3SingletonZeroSigma

/-- The Dirac probability measure at $0$ on `Fin 3` equipped with
`MeasureTheory.fin3SingletonZeroSigma`. -/
noncomputable def fin3DiracZero : Measure (Fin 3) :=
  Measure.dirac 0

private lemma not_measurableSet_fin3SingletonZeroSigma_singleton_one :
    ¬ MeasurableSet {(1 : Fin 3)} := by
  intro h1_meas
  rcases measurableSet_generateFrom_singleton_iff.mp h1_meas with h | h | h | h
  · exact (singleton_nonempty (1 : Fin 3)).ne_empty h
  · have : (1 : Fin 3) = 0 := by simpa using congrArg ((1 : Fin 3) ∈ ·) h
    omega
  · have h2 : (2 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := by
      rw [h]
      simp
    have : (2 : Fin 3) = 1 := mem_singleton_iff.mp h2
    omega
  · have h0 : (0 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := by
      rw [h]
      exact mem_univ _
    have : (0 : Fin 3) = 1 := mem_singleton_iff.mp h0
    omega

private lemma fin3DiracZero_compl_singleton_zero :
    fin3DiracZero {(0 : Fin 3)}ᶜ = 0 := by
  have h0c_meas : MeasurableSet {(0 : Fin 3)}ᶜ :=
    (measurableSet_generateFrom (mem_singleton _)).compl
  rw [fin3DiracZero, Measure.dirac_apply' _ h0c_meas]
  simp

private lemma fin3DiracZero_singleton_one :
    fin3DiracZero {(1 : Fin 3)} = 0 :=
  measure_mono_null (fun x hx ↦ by
    rw [mem_singleton_iff] at hx
    subst hx
    simp) fin3DiracZero_compl_singleton_zero

/-- `MeasureTheory.fin3DiracZero` is a probability measure on
`MeasureTheory.fin3SingletonZeroSigma`. -/
theorem isProbabilityMeasure_fin3DiracZero :
    IsProbabilityMeasure fin3DiracZero :=
  Measure.dirac.isProbabilityMeasure

/-- `MeasureTheory.fin3DiracZero` is not complete on `MeasureTheory.fin3SingletonZeroSigma`, since
$\{1\}$ has outer measure $0$ inside $\{0\}^c = \{1, 2\}$ yet is not ambient-measurable. -/
theorem not_isComplete_fin3DiracZero :
    ¬ fin3DiracZero.IsComplete :=
  fun hcomp ↦ not_measurableSet_fin3SingletonZeroSigma_singleton_one
    (Measure.IsComplete.out hcomp _ fin3DiracZero_singleton_one)

/-- Augmenting the trivial $\sigma$-algebra $\perp$ on `Fin 3` by `MeasureTheory.fin3DiracZero`
strictly enlarges $\perp$ by adjoining the ambient null event $\{0\}^c = \{1, 2\}$. -/
theorem bot_lt_augmentSigma_fin3DiracZero :
    (⊥ : MeasurableSpace (Fin 3)) < augmentSigma ⊥ fin3DiracZero := by
  refine lt_of_le_of_ne (le_augmentSigma ⊥ fin3DiracZero) fun heq ↦ ?_
  have h0c_meas : MeasurableSet {(0 : Fin 3)}ᶜ :=
    (measurableSet_generateFrom (mem_singleton _)).compl
  have h0c_aug : MeasurableSet[augmentSigma ⊥ fin3DiracZero] {(0 : Fin 3)}ᶜ :=
    measurableSet_augmentSigma_of_mem_nullSetSystem ⊥ fin3DiracZero
      ⟨h0c_meas, fin3DiracZero_compl_singleton_zero⟩
  rw [← heq, MeasurableSpace.measurableSet_bot_iff] at h0c_aug
  rcases h0c_aug with h | h
  · have h1 : (1 : Fin 3) ∈ ({(0 : Fin 3)}ᶜ : Set (Fin 3)) := by simp
    rw [h] at h1
    exact notMem_empty _ h1
  · have h0 : (0 : Fin 3) ∈ ({(0 : Fin 3)}ᶜ : Set (Fin 3)) := by
      rw [h]
      exact mem_univ _
    exact h0 (mem_singleton 0)

/-- Because `MeasureTheory.fin3DiracZero` is incomplete on `MeasureTheory.fin3SingletonZeroSigma`,
`augmentSigma ⊥ fin3DiracZero` is strictly coarser than
`eventuallyMeasurableSpace ⊥ (ae fin3DiracZero)` (which contains the non-ambient-measurable null
singleton $\{1\}$). -/
theorem augmentSigma_lt_eventuallyMeasurableSpace_fin3DiracZero :
    augmentSigma (⊥ : MeasurableSpace (Fin 3)) fin3DiracZero <
      eventuallyMeasurableSpace (⊥ : MeasurableSpace (Fin 3)) (ae fin3DiracZero) := by
  refine lt_of_le_of_ne (augmentSigma_le_eventuallyMeasurableSpace ⊥ fin3DiracZero) fun heq ↦ ?_
  have h1_ev : MeasurableSet[eventuallyMeasurableSpace (⊥ : MeasurableSpace (Fin 3))
      (ae fin3DiracZero)] {(1 : Fin 3)} :=
    ⟨∅, @MeasurableSet.empty (Fin 3) ⊥, ae_eq_empty.mpr fin3DiracZero_singleton_one⟩
  rw [← heq] at h1_ev
  exact not_measurableSet_fin3SingletonZeroSigma_singleton_one
    (augmentSigma_le fin3DiracZero bot_le _ h1_ev)

end Fin3IncompleteSeparation

/-- Explicit separation witness on `Fin 3` showing that for an incomplete probability measure $P$
and a sub-$\sigma$-algebra $m \le m_0$, the ambient-null augmentation satisfies the strict
two-step hierarchy $m < m^P < \mathrm{eventuallyMeasurableSpace}(m, \mathrm{ae}(P))$. -/
theorem exists_incomplete_augmentSigma_lt_eventuallyMeasurableSpace_fin3 :
    ∃ (m : MeasurableSpace (Fin 3)) (m₀ : MeasurableSpace (Fin 3)) (P : Measure (Fin 3)),
      IsProbabilityMeasure P ∧
      ¬ P.IsComplete ∧
      m ≤ m₀ ∧
      m < augmentSigma m P ∧
      augmentSigma m P < eventuallyMeasurableSpace m (ae P) :=
  ⟨⊥, fin3SingletonZeroSigma, fin3DiracZero, isProbabilityMeasure_fin3DiracZero,
    not_isComplete_fin3DiracZero, bot_le, bot_lt_augmentSigma_fin3DiracZero,
    augmentSigma_lt_eventuallyMeasurableSpace_fin3DiracZero⟩

/-- `[Nontrivial]` carrier witness exhibiting an incomplete probability space $(\Omega, m_0, P)$
and sub-$\sigma$-algebra $m \le m_0$ with strict inclusions
$m < m^P < \mathrm{eventuallyMeasurableSpace}(m, \mathrm{ae}(P))$, demonstrating both the
nontriviality of `MeasureTheory.augmentSigma` and the necessity of `[P.IsComplete]` in
`MeasureTheory.augmentSigma_eq_eventuallyMeasurableSpace`. -/
theorem exists_incomplete_augmentSigma_lt_eventuallyMeasurableSpace :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (m : MeasurableSpace Ω) (m₀ : MeasurableSpace Ω)
      (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ¬ P.IsComplete ∧
      m ≤ m₀ ∧
      m < augmentSigma m P ∧
      augmentSigma m P < eventuallyMeasurableSpace m (ae P) :=
  ⟨Fin 3, inferInstance, ⊥, fin3SingletonZeroSigma, fin3DiracZero,
    isProbabilityMeasure_fin3DiracZero, not_isComplete_fin3DiracZero, bot_le,
    bot_lt_augmentSigma_fin3DiracZero,
    augmentSigma_lt_eventuallyMeasurableSpace_fin3DiracZero⟩

end MeasureTheory
