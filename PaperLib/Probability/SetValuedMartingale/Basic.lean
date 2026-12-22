module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-!
# Set-Valued Random Variables, $L^p$ Selections, and Decomposability

This module develops the foundational set-valued measurability and $L^p$-selection infrastructure
for Banach-valued correspondences: the standard hierarchy of nonempty closed, closed convex, bounded
closed convex, and compact convex subsets together with the set norm
$\|C\| = \sup\{\|x\| : x \in C\}$; closed-hit measurability vs. Effros measurability of random
closed sets; $L^p$-selection sets $S_F^p(\mathcal{A})$ and $L^p$-integrable boundedness;
measurable indicator pasting `MeasureTheory.piecewiseLp`, $\mathcal{A}$-decomposability, and
decomposable hulls and closures; and `[Nontrivial]` positive and negative decomposability
witnesses on $[0, 1]$ with Lebesgue measure separating closed convex subspaces from decomposable
selection sets.

## Main declarations

- `SetValuedMap.IsClosedNonempty`, `SetValuedMap.IsClosedConvexNonempty`,
  `SetValuedMap.IsBoundedClosedConvexNonempty`, `SetValuedMap.IsCompactConvexNonempty`,
  `SetValuedMap.setNorm`: standard hierarchy of nonempty closed, closed convex, bounded closed
  convex, and compact convex subsets of a normed space together with the set norm
  $\|C\| = \sup\{\|x\| : x \in C\}$.
- `MeasureTheory.IsClosedHitMeasurable`, `MeasureTheory.IsRandomSet`,
  `MeasureTheory.IsClosedHitRandomSet`,
  `MeasureTheory.IsClosedHitMeasurable.isEffrosMeasurable`,
  `MeasureTheory.IsEffrosMeasurable.isClosedHitMeasurable_of_isCompact`,
  `MeasureTheory.isClosedHitMeasurable_iff_isEffrosMeasurable`,
  `MeasureTheory.isClosedHitRandomSet_iff_isRandomSet`: Effros random closed sets, closed-hit
  measurability, unconditional implication from closed-hit to Effros measurability on pseudometric
  spaces, converse for compact-valued correspondences, and full equivalence over complete $s$-finite
  measure spaces.
- `MeasureTheory.lpSelections`, `MeasureTheory.IsIntegrablyBounded`,
  `MeasureTheory.isClosed_lpSelections`, `MeasureTheory.convex_lpSelections`,
  `MeasureTheory.IsIntegrablyBounded.lpSelections_nonempty`: $L^p$-selection sets
  $S_F^p(\mathcal{A})$, integrable boundedness, closedness, convexity, and
  Kuratowski–Ryll-Nardzewski nonemptiness.
- `MeasureTheory.piecewiseLp`, `MeasureTheory.IsDecomposable`,
  `MeasureTheory.decomposableHull`, `MeasureTheory.decomposableClosure`,
  `MeasureTheory.isDecomposable_decomposableHull`, `MeasureTheory.isDecomposable_closure`,
  `MeasureTheory.isDecomposable_decomposableClosure`, `MeasureTheory.isDecomposable_lpSelections`:
  measurable indicator pasting in $L^p$, $\mathcal{A}$-decomposability, and decomposable hulls and
  closures.
- `MeasureTheory.isDecomposable_lpSelections_unitInterval`,
  `MeasureTheory.not_isDecomposable_aeConst_unitInterval`: `[Nontrivial]` positive and negative
  decomposability witnesses on $[0, 1]$ with Lebesgue measure.

## References

* Luc Tri Tuyen, Vu Thai Luan, *A representation theorem for set-valued submartingales*,
  arXiv:2312.04006 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Nonempty Closed Convex Set Families and Set Norm -/

namespace SetValuedMap

section SetFamilies

variable {E : Type*}

/-- A subset $C \subseteq E$ of a topological space belongs to the family $\mathcal{K}(E)$ if it is
nonempty and closed. -/
def IsClosedNonempty [TopologicalSpace E] (C : Set E) : Prop :=
  C.Nonempty ∧ IsClosed C

/-- Definitional unfolding of `SetValuedMap.IsClosedNonempty`. -/
lemma isClosedNonempty_def [TopologicalSpace E] (C : Set E) :
    IsClosedNonempty C = (C.Nonempty ∧ IsClosed C) :=
  rfl

/-- Equivalence characterization of `SetValuedMap.IsClosedNonempty`. -/
@[simp, grind =]
lemma isClosedNonempty_iff [TopologicalSpace E] {C : Set E} :
    IsClosedNonempty C ↔ C.Nonempty ∧ IsClosed C :=
  Iff.rfl

/-- A subset $C \subseteq E$ of a topological real module belongs to $\mathcal{K}_{\mathrm{c}}(E)$
if it is nonempty, closed, and convex over $\mathbb{R}$. -/
def IsClosedConvexNonempty [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] (C : Set E) : Prop :=
  C.Nonempty ∧ IsClosed C ∧ Convex ℝ C

/-- Definitional unfolding of `SetValuedMap.IsClosedConvexNonempty`. -/
lemma isClosedConvexNonempty_def [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] (C : Set E) :
    IsClosedConvexNonempty C = (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C) :=
  rfl

/-- Equivalence characterization of `SetValuedMap.IsClosedConvexNonempty`. -/
@[simp, grind =]
lemma isClosedConvexNonempty_iff [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] {C : Set E} :
    IsClosedConvexNonempty C ↔ C.Nonempty ∧ IsClosed C ∧ Convex ℝ C :=
  Iff.rfl

/-- A subset $C \subseteq E$ of a pseudometric real module belongs to
$\mathcal{K}_{\mathrm{bc}}(E)$ if it is nonempty, metrically bounded, closed, and convex over
$\mathbb{R}$. -/
def IsBoundedClosedConvexNonempty [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
    (C : Set E) : Prop :=
  C.Nonempty ∧ Bornology.IsBounded C ∧ IsClosed C ∧ Convex ℝ C

/-- Definitional unfolding of `SetValuedMap.IsBoundedClosedConvexNonempty`. -/
lemma isBoundedClosedConvexNonempty_def [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
    (C : Set E) :
    IsBoundedClosedConvexNonempty C =
      (C.Nonempty ∧ Bornology.IsBounded C ∧ IsClosed C ∧ Convex ℝ C) :=
  rfl

/-- Equivalence characterization of `SetValuedMap.IsBoundedClosedConvexNonempty`. -/
@[simp, grind =]
lemma isBoundedClosedConvexNonempty_iff [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} :
    IsBoundedClosedConvexNonempty C ↔
      C.Nonempty ∧ Bornology.IsBounded C ∧ IsClosed C ∧ Convex ℝ C :=
  Iff.rfl

/-- A subset $C \subseteq E$ of a topological real module belongs to $\mathcal{K}_{\mathrm{kc}}(E)$
if it is nonempty, compact, and convex over $\mathbb{R}$. -/
def IsCompactConvexNonempty [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (C : Set E) : Prop :=
  C.Nonempty ∧ IsCompact C ∧ Convex ℝ C

/-- Definitional unfolding of `SetValuedMap.IsCompactConvexNonempty`. -/
lemma isCompactConvexNonempty_def [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] (C : Set E) :
    IsCompactConvexNonempty C = (C.Nonempty ∧ IsCompact C ∧ Convex ℝ C) :=
  rfl

/-- Equivalence characterization of `SetValuedMap.IsCompactConvexNonempty`. -/
@[simp, grind =]
lemma isCompactConvexNonempty_iff [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] {C : Set E} :
    IsCompactConvexNonempty C ↔ C.Nonempty ∧ IsCompact C ∧ Convex ℝ C :=
  Iff.rfl

/-- Every nonempty compact convex subset of a metric real module is nonempty, bounded, closed, and
convex ($\mathcal{K}_{\mathrm{kc}}(E) \subseteq \mathcal{K}_{\mathrm{bc}}(E)$). -/
lemma IsCompactConvexNonempty.isBoundedClosedConvexNonempty [MetricSpace E] [AddCommMonoid E]
    [Module ℝ E] {C : Set E} (hC : IsCompactConvexNonempty C) :
    IsBoundedClosedConvexNonempty C :=
  ⟨hC.1, hC.2.1.isBounded, hC.2.1.isClosed, hC.2.2⟩

/-- Every nonempty bounded closed convex subset is nonempty, closed, and convex
($\mathcal{K}_{\mathrm{bc}}(E) \subseteq \mathcal{K}_{\mathrm{c}}(E)$). -/
lemma IsBoundedClosedConvexNonempty.isClosedConvexNonempty [PseudoMetricSpace E] [AddCommMonoid E]
    [Module ℝ E] {C : Set E} (hC : IsBoundedClosedConvexNonempty C) :
    IsClosedConvexNonempty C :=
  ⟨hC.1, hC.2.2.1, hC.2.2.2⟩

/-- Every nonempty closed convex subset is nonempty and closed
($\mathcal{K}_{\mathrm{c}}(E) \subseteq \mathcal{K}(E)$). -/
lemma IsClosedConvexNonempty.isClosedNonempty [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {C : Set E} (hC : IsClosedConvexNonempty C) :
    IsClosedNonempty C :=
  ⟨hC.1, hC.2.1⟩

end SetFamilies

section SetNorm

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The set norm $\|C\| = \sup\{\|x\| : x \in C\}$ of a subset $C \subseteq E$ of a seminormed
additive group. -/
noncomputable def setNorm (C : Set E) : ℝ :=
  sSup (norm '' C)

/-- Definitional unfolding of `SetValuedMap.setNorm`. -/
lemma setNorm_def (C : Set E) :
    setNorm C = sSup (norm '' C) :=
  rfl

private lemma bddAbove_image_norm_of_isBounded {C : Set E} (hC : Bornology.IsBounded C) :
    BddAbove (norm '' C) := by
  obtain ⟨R, hR⟩ := hC.subset_closedBall 0
  refine ⟨R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa using hR hx

/-- For every bounded set $C \subseteq E$ and element $x \in C$, $\|x\| \le \|C\|$. -/
lemma norm_le_setNorm {C : Set E} (hC : Bornology.IsBounded C) {x : E} (hx : x ∈ C) :
    ‖x‖ ≤ setNorm C :=
  le_csSup (bddAbove_image_norm_of_isBounded hC) ⟨x, hx, rfl⟩

/-- The set norm of any nonempty subset $C \subseteq E$ is nonnegative. -/
lemma setNorm_nonneg {C : Set E} (hC : C.Nonempty) :
    0 ≤ setNorm C := by
  obtain ⟨x, hx⟩ := hC
  exact Real.sSup_nonneg' ⟨‖x‖, ⟨x, hx, rfl⟩, norm_nonneg x⟩

/-- For a nonempty bounded set $C \subseteq E$ and $M \in \mathbb{R}$, $\|C\| \le M$ if and only if
$\|x\| \le M$ for all $x \in C$. -/
lemma setNorm_le_iff {C : Set E} (hne : C.Nonempty) (hbdd : Bornology.IsBounded C) {M : ℝ} :
    setNorm C ≤ M ↔ ∀ x ∈ C, ‖x‖ ≤ M := by
  rw [setNorm_def, csSup_le_iff (bddAbove_image_norm_of_isBounded hbdd) (hne.image norm)]
  simp

/-- The set norm of a singleton $\{x\}$ equals $\|x\|$. -/
@[simp, grind =]
lemma setNorm_singleton (x : E) :
    setNorm ({x} : Set E) = ‖x‖ := by
  simp [setNorm]

end SetNorm

end SetValuedMap

/-! ### Closed-Hit Measurability vs. Effros Measurability for Random Closed Sets -/

namespace MeasureTheory

section RandomSets

variable {Ω E : Type*}

/-- Let $\mathcal{A}$ be a $\sigma$-algebra on $\Omega$ and let $E$ be a topological space. A
set-valued map $F : \Omega \to \mathcal{P}(E)$ is $\mathcal{A}$-closed-hit measurable if
$F^{-1}(C) = \{\omega \in \Omega \mid F(\omega) \cap C \neq \emptyset\}$ is
$\mathcal{A}$-measurable for every closed set $C \subseteq E$. -/
def IsClosedHitMeasurable (𝒜 : MeasurableSpace Ω) [TopologicalSpace E] (F : Ω → Set E) : Prop :=
  ∀ C : Set E, IsClosed C → MeasurableSet[𝒜] (SetValuedMap.preimage F C)

/-- Definitional unfolding of `MeasureTheory.IsClosedHitMeasurable`. -/
lemma isClosedHitMeasurable_def (𝒜 : MeasurableSpace Ω) [TopologicalSpace E] (F : Ω → Set E) :
    IsClosedHitMeasurable 𝒜 F =
      (∀ C : Set E, IsClosed C → MeasurableSet[𝒜] (SetValuedMap.preimage F C)) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsClosedHitMeasurable`. -/
@[simp, grind =]
lemma isClosedHitMeasurable_iff {𝒜 : MeasurableSpace Ω} [TopologicalSpace E] {F : Ω → Set E} :
    IsClosedHitMeasurable 𝒜 F ↔
      ∀ C : Set E, IsClosed C → MeasurableSet[𝒜] (SetValuedMap.preimage F C) :=
  Iff.rfl

/-- Let $\mathcal{A}$ be a $\sigma$-algebra on $\Omega$ and let $E$ be a topological space. A
correspondence $F : \Omega \to \mathcal{P}(E)$ is an $\mathcal{A}$-random closed set (in the
Effros sense) if $F(\omega)$ is nonempty and closed for every $\omega \in \Omega$ and $F$ is
$\mathcal{A}$-Effros measurable. -/
def IsRandomSet (𝒜 : MeasurableSpace Ω) [TopologicalSpace E] (F : Ω → Set E) : Prop :=
  (∀ ω, SetValuedMap.IsClosedNonempty (F ω)) ∧ @IsEffrosMeasurable Ω E 𝒜 _ F

/-- Definitional unfolding of `MeasureTheory.IsRandomSet`. -/
lemma isRandomSet_def (𝒜 : MeasurableSpace Ω) [TopologicalSpace E] (F : Ω → Set E) :
    IsRandomSet 𝒜 F =
      ((∀ ω, SetValuedMap.IsClosedNonempty (F ω)) ∧ @IsEffrosMeasurable Ω E 𝒜 _ F) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsRandomSet`. -/
@[simp, grind =]
lemma isRandomSet_iff {𝒜 : MeasurableSpace Ω} [TopologicalSpace E] {F : Ω → Set E} :
    IsRandomSet 𝒜 F ↔
      (∀ ω, SetValuedMap.IsClosedNonempty (F ω)) ∧ @IsEffrosMeasurable Ω E 𝒜 _ F :=
  Iff.rfl

/-- Let $\mathcal{A}$ be a $\sigma$-algebra on $\Omega$ and let $E$ be a topological space. A
correspondence $F : \Omega \to \mathcal{P}(E)$ is an $\mathcal{A}$-closed-hit random closed set if
$F(\omega)$ is nonempty and closed for every $\omega \in \Omega$ and $F$ is
$\mathcal{A}$-closed-hit measurable. -/
def IsClosedHitRandomSet (𝒜 : MeasurableSpace Ω) [TopologicalSpace E] (F : Ω → Set E) : Prop :=
  (∀ ω, SetValuedMap.IsClosedNonempty (F ω)) ∧ IsClosedHitMeasurable 𝒜 F

/-- Definitional unfolding of `MeasureTheory.IsClosedHitRandomSet`. -/
lemma isClosedHitRandomSet_def (𝒜 : MeasurableSpace Ω) [TopologicalSpace E] (F : Ω → Set E) :
    IsClosedHitRandomSet 𝒜 F =
      ((∀ ω, SetValuedMap.IsClosedNonempty (F ω)) ∧ IsClosedHitMeasurable 𝒜 F) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsClosedHitRandomSet`. -/
@[simp, grind =]
lemma isClosedHitRandomSet_iff {𝒜 : MeasurableSpace Ω} [TopologicalSpace E] {F : Ω → Set E} :
    IsClosedHitRandomSet 𝒜 F ↔
      (∀ ω, SetValuedMap.IsClosedNonempty (F ω)) ∧ IsClosedHitMeasurable 𝒜 F :=
  Iff.rfl

/-- On any pseudometric space $E$, every $\mathcal{A}$-closed-hit measurable correspondence
$F : \Omega \to \mathcal{P}(E)$ is $\mathcal{A}$-Effros measurable because every open subset of $E$
is a countable union of closed subsets. -/
theorem IsClosedHitMeasurable.isEffrosMeasurable {𝒜 : MeasurableSpace Ω} [PseudoMetricSpace E]
    {F : Ω → Set E} (hF : IsClosedHitMeasurable 𝒜 F) :
    @IsEffrosMeasurable Ω E 𝒜 _ F := by
  let _ : MeasurableSpace Ω := 𝒜
  rw [isEffrosMeasurable_iff]
  intro U hU
  rcases Uᶜ.eq_empty_or_nonempty with hUc | hUc
  · have hU_univ : U = Set.univ := compl_empty_iff.mp hUc
    rw [hU_univ]
    exact hF Set.univ isClosed_univ
  · have hU_eq : U = ⋃ n : ℕ, {x : E | ((n : ℝ) + 1)⁻¹ ≤ Metric.infDist x Uᶜ} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · intro hxU
        have hx_not : x ∉ Uᶜ := not_not_intro hxU
        have hpos : 0 < Metric.infDist x Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp hx_not
        obtain ⟨n, hn⟩ := exists_nat_gt (Metric.infDist x Uᶜ)⁻¹
        refine ⟨n, ?_⟩
        have hn1 : (Metric.infDist x Uᶜ)⁻¹ ≤ (n : ℝ) + 1 := hn.le.trans (by linarith)
        exact (inv_le_comm₀ hpos (by positivity)).mp hn1
      · rintro ⟨n, hn⟩
        have hpos : 0 < Metric.infDist x Uᶜ := lt_of_lt_of_le (by positivity) hn
        have hx_not : x ∉ Uᶜ := (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mpr hpos
        exact not_not.mp hx_not
    rw [hU_eq, SetValuedMap.preimage_iUnion]
    refine MeasurableSet.iUnion fun n ↦ hF _ ?_
    exact isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)

/-- On any pseudometric space $E$, every $\mathcal{A}$-closed-hit random closed set is an
$\mathcal{A}$-random closed set in the Effros sense. -/
lemma IsClosedHitRandomSet.isRandomSet {𝒜 : MeasurableSpace Ω} [PseudoMetricSpace E]
    {F : Ω → Set E} (hF : IsClosedHitRandomSet 𝒜 F) :
    IsRandomSet 𝒜 F :=
  ⟨hF.1, hF.2.isEffrosMeasurable⟩

/-- On any pseudometric space $E$, every $\mathcal{A}$-Effros-measurable correspondence with
compact fibers is $\mathcal{A}$-closed-hit measurable without any measure-completeness assumption
on $(\Omega, \mathcal{A})$. -/
theorem IsEffrosMeasurable.isClosedHitMeasurable_of_isCompact {𝒜 : MeasurableSpace Ω}
    [PseudoMetricSpace E] {F : Ω → Set E} (hF : @IsEffrosMeasurable Ω E 𝒜 _ F)
    (hK : ∀ ω, IsCompact (F ω)) :
    IsClosedHitMeasurable 𝒜 F := by
  let _ : MeasurableSpace Ω := 𝒜
  intro C hC
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  · have heq : SetValuedMap.preimage F C =
        ⋂ k : ℕ, SetValuedMap.preimage F {x : E | Metric.infDist x C < ((k : ℝ) + 1)⁻¹} := by
      ext ω
      simp only [SetValuedMap.mem_preimage_iff, mem_iInter]
      constructor
      · rintro ⟨x, hxF, hxC⟩ k
        refine ⟨x, hxF, ?_⟩
        rw [mem_ofPred_eq, Metric.infDist_zero_of_mem hxC]
        positivity
      · intro hk
        have hFk_ne : (F ω).Nonempty := by
          obtain ⟨x, hxF, _⟩ := hk 0
          exact ⟨x, hxF⟩
        obtain ⟨x₀, hx₀F, hx₀min⟩ :=
          (hK ω).exists_isMinOn hFk_ne (Metric.continuous_infDist_pt C).continuousOn
        have hd0 : Metric.infDist x₀ C = 0 := by
          refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) Metric.infDist_nonneg
          obtain ⟨k, hkε⟩ := exists_nat_gt ε⁻¹
          obtain ⟨y, hyF, hyk⟩ := hk k
          have hyk' : Metric.infDist y C < ((k : ℝ) + 1)⁻¹ := hyk
          have hle1 : Metric.infDist x₀ C ≤ Metric.infDist y C := hx₀min hyF
          have hle2 : ((k : ℝ) + 1)⁻¹ ≤ ε := by
            have hk1 : ε⁻¹ ≤ (k : ℝ) + 1 := hkε.le.trans (by linarith)
            exact (inv_le_comm₀ hε (by positivity)).mp hk1
          linarith
        exact ⟨x₀, hx₀F, (hC.mem_iff_infDist_zero hCne).mpr hd0⟩
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ isEffrosMeasurable_iff.mp hF _ ?_
    exact isOpen_lt (Metric.continuous_infDist_pt C) continuous_const

/-- Over a complete $s$-finite measure $\mu$ on $(\Omega, \mathcal{A})$ and a Polish pseudometric
Borel space $E$, closed-hit measurability and Effros measurability coincide for every closed-valued
correspondence $F : \Omega \to \mathcal{P}(E)$. -/
theorem isClosedHitMeasurable_iff_isEffrosMeasurable {𝒜 : MeasurableSpace Ω} (μ : @Measure Ω 𝒜)
    [@SFinite Ω 𝒜 μ] [@Measure.IsComplete Ω 𝒜 μ] [PseudoMetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {F : Ω → Set E} (hclosed : ∀ ω, IsClosed (F ω)) :
    IsClosedHitMeasurable 𝒜 F ↔ @IsEffrosMeasurable Ω E 𝒜 _ F := by
  let _ : MeasurableSpace Ω := 𝒜
  refine ⟨IsClosedHitMeasurable.isEffrosMeasurable, fun hEff C hC ↦ ?_⟩
  have hmeas : IsMeasurableSetValuedMap F :=
    (isMeasurableSetValuedMap_iff_isEffrosMeasurable μ hclosed).mpr hEff
  exact hmeas C hC.measurableSet

/-- Over a complete $s$-finite measure $\mu$ on $(\Omega, \mathcal{A})$ and a Polish pseudometric
Borel space $E$, `IsClosedHitRandomSet` and `IsRandomSet` are equivalent. -/
theorem isClosedHitRandomSet_iff_isRandomSet {𝒜 : MeasurableSpace Ω} (μ : @Measure Ω 𝒜)
    [@SFinite Ω 𝒜 μ] [@Measure.IsComplete Ω 𝒜 μ] [PseudoMetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {F : Ω → Set E} :
    IsClosedHitRandomSet 𝒜 F ↔ IsRandomSet 𝒜 F :=
  ⟨IsClosedHitRandomSet.isRandomSet, fun ⟨hne, hEff⟩ ↦
    ⟨hne, (isClosedHitMeasurable_iff_isEffrosMeasurable μ (fun ω ↦ (hne ω).2)).mpr hEff⟩⟩

end RandomSets

/-! ### $L^p$ Selections, Integrable Boundedness, and Decomposability -/

section LpSelectionsAndDecomposability

variable {Ω E : Type*} [NormedAddCommGroup E]

/-- Given a sub-$\sigma$-algebra $\mathcal{A}$ on $\Omega$, a measure $P$ on $(\Omega, m_\Omega)$,
an exponent $p \in [0, \infty]$, and a correspondence $F : \Omega \to \mathcal{P}(E)$, the set
$S_F^p(\mathcal{A})$ of $L^p$-selections of $F$ consists of all $f \in L^p(\Omega, P; E)$ that are
$P$-almost everywhere $\mathcal{A}$-strongly measurable and satisfy $f(\omega) \in F(\omega)$ for
$P$-almost every $\omega \in \Omega$. -/
def lpSelections (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ≥0∞)
    (F : Ω → Set E) : Set (Lp E p P) :=
  {f : Lp E p P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω}

/-- Definitional unfolding of `MeasureTheory.lpSelections`. -/
lemma lpSelections_def (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ≥0∞)
    (F : Ω → Set E) :
    lpSelections 𝒜 P p F =
      {f : Lp E p P | AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω} :=
  rfl

/-- Membership characterization for `MeasureTheory.lpSelections`. -/
@[simp, grind =]
lemma mem_lpSelections_iff {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {F : Ω → Set E} {f : Lp E p P} :
    f ∈ lpSelections 𝒜 P p F ↔ AEStronglyMeasurable[𝒜] f P ∧ ∀ᵐ ω ∂P, f ω ∈ F ω :=
  Iff.rfl

/-- If $F_1 = F_2$ $P$-almost everywhere, then $S_{F_1}^p(\mathcal{A}) = S_{F_2}^p(\mathcal{A})$. -/
lemma lpSelections_congr_ae {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {F₁ F₂ : Ω → Set E} (hF : F₁ =ᵐ[P] F₂) :
    lpSelections 𝒜 P p F₁ = lpSelections 𝒜 P p F₂ := by
  ext f
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hF] with ω hω h12
    rwa [← h12]
  · filter_upwards [h, hF] with ω hω h12
    rwa [h12]

/-- If $E$ is complete, $1 \le p \le \infty$, $\mathcal{A} \le m_\Omega$, and $F(\omega)$ is closed
for $P$-almost every $\omega \in \Omega$, then $S_F^p(\mathcal{A})$ is a closed subset of
$L^p(\Omega, P; E)$. -/
theorem isClosed_lpSelections [CompleteSpace E] {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {P : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Ω → Set E}
    (hclosed : ∀ᵐ ω ∂P, IsClosed (F ω)) :
    IsClosed (lpSelections 𝒜 P p F) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u g hu hg
  have hmeas_closed : IsClosed {f : Lp E p P | AEStronglyMeasurable[𝒜] f P} :=
    isClosed_aestronglyMeasurable h𝒜
  have hg_meas : AEStronglyMeasurable[𝒜] g P :=
    hmeas_closed.mem_of_tendsto hg (Eventually.of_forall fun n ↦ (hu n).1)
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hu_mem : ∀ᵐ ω ∂P, ∀ k : ℕ, u (ns k) ω ∈ F ω :=
    ae_all_iff.mpr fun k ↦ (hu (ns k)).2
  refine ⟨hg_meas, ?_⟩
  filter_upwards [hclosed, hns_ae, hu_mem] with ω hFω hlim hmem
  exact hFω.mem_of_tendsto hlim (Eventually.of_forall hmem)

/-- If $F(\omega)$ is convex over $\mathbb{R}$ for $P$-almost every $\omega \in \Omega$, then
$S_F^p(\mathcal{A})$ is convex in $L^p(\Omega, P; E)$. -/
theorem convex_lpSelections [NormedSpace ℝ E] {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ≥0∞} {F : Ω → Set E} (hconv : ∀ᵐ ω ∂P, Convex ℝ (F ω)) :
    Convex ℝ (lpSelections 𝒜 P p F) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  have h_ae : (a • f₁ + b • f₂ : Lp E p P) =ᵐ[P] fun ω ↦ a • f₁ ω + b • f₂ ω := by
    filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂] with
      ω hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply]
  refine ⟨((hf₁.1.const_smul a).add (hf₂.1.const_smul b)).congr h_ae.symm, ?_⟩
  filter_upwards [hconv, hf₁.2, hf₂.2, h_ae] with ω hFω h1 h2 heq
  rw [heq]
  exact hFω h1 h2 ha hb hab

/-- An $\mathcal{A}$-random closed set $F : \Omega \to \mathcal{P}(E)$ is $L^p$-integrably bounded
if there exists a function $\rho : \Omega \to \mathbb{R}$ that is $P$-almost everywhere
$\mathcal{A}$-strongly measurable with $\rho \in \mathcal{L}^p(P)$ and $\|x\| \le \rho(\omega)$ for
all $\omega \in \Omega$ and $x \in F(\omega)$. -/
def IsIntegrablyBounded (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ≥0∞)
    (F : Ω → Set E) : Prop :=
  IsRandomSet 𝒜 F ∧
    ∃ ρ : Ω → ℝ, AEStronglyMeasurable[𝒜] ρ P ∧ MemLp ρ p P ∧ ∀ ω, ∀ x ∈ F ω, ‖x‖ ≤ ρ ω

/-- Definitional unfolding of `MeasureTheory.IsIntegrablyBounded`. -/
lemma isIntegrablyBounded_def (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω)
    (p : ℝ≥0∞) (F : Ω → Set E) :
    IsIntegrablyBounded 𝒜 P p F =
      (IsRandomSet 𝒜 F ∧
        ∃ ρ : Ω → ℝ, AEStronglyMeasurable[𝒜] ρ P ∧ MemLp ρ p P ∧ ∀ ω, ∀ x ∈ F ω, ‖x‖ ≤ ρ ω) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsIntegrablyBounded`. -/
@[simp, grind =]
lemma isIntegrablyBounded_iff {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {F : Ω → Set E} :
    IsIntegrablyBounded 𝒜 P p F ↔
      IsRandomSet 𝒜 F ∧
        ∃ ρ : Ω → ℝ, AEStronglyMeasurable[𝒜] ρ P ∧ MemLp ρ p P ∧ ∀ ω, ∀ x ∈ F ω, ‖x‖ ≤ ρ ω :=
  Iff.rfl

/-- Every $L^p$-integrably bounded $\mathcal{A}$-random closed set into a complete separable normed
space $E$ (with $\mathcal{A} \le m_\Omega$) admits at least one $L^p$-selection in
$S_F^p(\mathcal{A})$. -/
theorem IsIntegrablyBounded.lpSelections_nonempty [CompleteSpace E] [SeparableSpace E]
    {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} {p : ℝ≥0∞} {F : Ω → Set E}
    (hF : IsIntegrablyBounded 𝒜 P p F) :
    (lpSelections 𝒜 P p F).Nonempty := by
  obtain ⟨⟨hFne, hFeff⟩, ρ, _, hρ_lp, hρ_bound⟩ := hF
  let mE : MeasurableSpace E := borel E
  have hBE : @BorelSpace E _ mE := ⟨rfl⟩
  let φ : Ω → E :=
    @measurableSelection Ω E 𝒜 _ _ mE hBE F (fun ω ↦ (hFne ω).1) (fun ω ↦ (hFne ω).2) hFeff
  have hφ_meas : @Measurable Ω E 𝒜 mE φ :=
    @measurable_measurableSelection Ω E 𝒜 _ _ mE hBE F (fun ω ↦ (hFne ω).1) (fun ω ↦ (hFne ω).2)
      hFeff
  have hφ_mem : ∀ ω, φ ω ∈ F ω :=
    @measurableSelection_mem Ω E 𝒜 _ _ mE hBE F (fun ω ↦ (hFne ω).1) (fun ω ↦ (hFne ω).2) hFeff
  have hφ_sm : StronglyMeasurable[𝒜] φ := by
    let _ : MeasurableSpace Ω := 𝒜
    let _ : MeasurableSpace E := mE
    exact hφ_meas.stronglyMeasurable
  have hφ_aem : @AEStronglyMeasurable Ω E _ mΩ _ φ P :=
    (hφ_sm.mono h𝒜).aestronglyMeasurable
  have hφ_lp : MemLp φ p P :=
    hρ_lp.of_le_mul (c := 1) hφ_aem
      (Eventually.of_forall fun ω ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact (hρ_bound ω (φ ω) (hφ_mem ω)).trans (le_abs_self (ρ ω)))
  refine ⟨hφ_lp.toLp φ, ?_, ?_⟩
  · exact hφ_sm.aestronglyMeasurable.congr hφ_lp.coeFn_toLp.symm
  · filter_upwards [hφ_lp.coeFn_toLp] with ω hω
    rw [hω]
    exact hφ_mem ω

/-- Piecewise indicator pasting $\mathbf{1}_A f_1 + \mathbf{1}_{\Omega \setminus A} f_2$ in
$L^p(\Omega, P; E)$ along a subset $A \subseteq \Omega$: equals the equivalence class of
`A.piecewise f₁ f₂` when $A$ is $P$-null measurable, and $f_2$ otherwise. -/
noncomputable def piecewiseLp [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ≥0∞) (A : Set Ω)
    (f₁ f₂ : Lp E p P) : Lp E p P := by
  classical
  exact if hA : NullMeasurableSet A P then
    (MemLp.piecewise hA ((Lp.memLp f₁).restrict A) ((Lp.memLp f₂).restrict Aᶜ)).toLp
      (A.piecewise f₁ f₂)
  else f₂

/-- Definitional unfolding of `MeasureTheory.piecewiseLp`. -/
lemma piecewiseLp_def [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ≥0∞) (A : Set Ω)
    (f₁ f₂ : Lp E p P) :
    piecewiseLp P p A f₁ f₂ =
      (let _ := Classical.propDecidable (NullMeasurableSet A P)
       let _ := Classical.decPred (· ∈ A)
       if hA : NullMeasurableSet A P then
         (MemLp.piecewise hA ((Lp.memLp f₁).restrict A) ((Lp.memLp f₂).restrict Aᶜ)).toLp
           (A.piecewise f₁ f₂)
       else f₂) :=
  rfl

/-- For every $P$-null-measurable set $A \subseteq \Omega$, `piecewiseLp P p A f₁ f₂` agrees
$P$-almost everywhere with `A.piecewise f₁ f₂`. -/
lemma piecewiseLp_coeFn [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞} {A : Set Ω}
    (hA : NullMeasurableSet A P) (f₁ f₂ : Lp E p P) [DecidablePred (· ∈ A)] :
    (piecewiseLp P p A f₁ f₂ : Ω → E) =ᵐ[P] A.piecewise f₁ f₂ := by
  have hd : piecewiseLp P p A f₁ f₂ =
      (let _ := Classical.decPred (· ∈ A)
       (MemLp.piecewise hA ((Lp.memLp f₁).restrict A) ((Lp.memLp f₂).restrict Aᶜ)).toLp
         (A.piecewise (f₁ : Ω → E) (f₂ : Ω → E))) := by
    dsimp only [piecewiseLp]
    split_ifs
    rfl
  rw [hd]
  refine (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ A <;> simp [Set.piecewise, hω]

/-- On $A$, `piecewiseLp P p A f₁ f₂` agrees $P$-almost everywhere with $f_1$; outside $A$, it
agrees $P$-almost everywhere with $f_2$. -/
lemma piecewiseLp_ae_eq [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞} {A : Set Ω}
    (hA : NullMeasurableSet A P) (f₁ f₂ : Lp E p P) :
    ∀ᵐ ω ∂P, (ω ∈ A → piecewiseLp P p A f₁ f₂ ω = f₁ ω) ∧
      (ω ∉ A → piecewiseLp P p A f₁ f₂ ω = f₂ ω) := by
  classical
  filter_upwards [piecewiseLp_coeFn hA f₁ f₂] with ω hω
  exact ⟨fun h ↦ hω.trans (piecewise_eq_of_mem _ _ _ h),
    fun h ↦ hω.trans (piecewise_eq_of_notMem _ _ _ h)⟩

/-- Indicator decomposition `piecewiseLp P p A f₁ f₂ =ᵐ[P] A.indicator f₁ + Aᶜ.indicator f₂` for
any $P$-null-measurable set $A$. -/
lemma piecewiseLp_coeFn_indicator [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞} {A : Set Ω}
    (hA : NullMeasurableSet A P) (f₁ f₂ : Lp E p P) :
    (piecewiseLp P p A f₁ f₂ : Ω → E) =ᵐ[P] A.indicator f₁ + Aᶜ.indicator f₂ := by
  filter_upwards [piecewiseLp_ae_eq hA f₁ f₂] with ω ⟨h1, h2⟩
  by_cases hω : ω ∈ A <;> simp [hω, h1, h2]

private lemma norm_piecewiseLp_sub_piecewiseLp_le [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set Ω} (hA : NullMeasurableSet A P)
    (f₁ g₁ f₂ g₂ : Lp E p P) :
    ‖piecewiseLp P p A f₁ f₂ - piecewiseLp P p A g₁ g₂‖ ≤ ‖f₁ - g₁‖ + ‖f₂ - g₂‖ := by
  let n₁ : Ω → ℝ := fun ω ↦ ‖(f₁ - g₁) ω‖
  let n₂ : Ω → ℝ := fun ω ↦ ‖(f₂ - g₂) ω‖
  have hle_pt : ∀ᵐ ω ∂P, ‖(piecewiseLp P p A f₁ f₂ - piecewiseLp P p A g₁ g₂) ω‖ ≤
      (n₁ + n₂) ω := by
    filter_upwards [Lp.coeFn_sub (piecewiseLp P p A f₁ f₂) (piecewiseLp P p A g₁ g₂),
      Lp.coeFn_sub f₁ g₁, Lp.coeFn_sub f₂ g₂,
      piecewiseLp_ae_eq hA f₁ f₂, piecewiseLp_ae_eq hA g₁ g₂] with
      ω hsub hsub1 hsub2 ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    dsimp only [n₁, n₂, Pi.add_apply]
    rw [hsub, Pi.sub_apply, hsub1, Pi.sub_apply, hsub2, Pi.sub_apply]
    by_cases hω : ω ∈ A
    · rw [hf1 hω, hg1 hω]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [hf2 hω, hg2 hω]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have heLp : eLpNorm (piecewiseLp P p A f₁ f₂ - piecewiseLp P p A g₁ g₂) p P ≤
      eLpNorm (f₁ - g₁) p P + eLpNorm (f₂ - g₂) p P := by
    calc
      eLpNorm (piecewiseLp P p A f₁ f₂ - piecewiseLp P p A g₁ g₂) p P
        ≤ eLpNorm (n₁ + n₂) p P :=
          eLpNorm_mono_ae_real (Lp.aestronglyMeasurable _) hle_pt
      _ ≤ eLpNorm n₁ p P + eLpNorm n₂ p P :=
          eLpNorm_add_le (Fact.out : 1 ≤ p)
      _ = eLpNorm (f₁ - g₁) p P + eLpNorm (f₂ - g₂) p P := by
          dsimp only [n₁, n₂]
          rw [eLpNorm_norm _ (Lp.aestronglyMeasurable (f₁ - g₁)),
            eLpNorm_norm _ (Lp.aestronglyMeasurable (f₂ - g₂))]
  have h1_ne : eLpNorm (f₁ - g₁) p P ≠ ∞ := (Lp.eLpNorm_lt_top (f₁ - g₁)).ne
  have h2_ne : eLpNorm (f₂ - g₂) p P ≠ ∞ := (Lp.eLpNorm_lt_top (f₂ - g₂)).ne
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1_ne, h2_ne⟩) heLp).trans_eq
    (ENNReal.toReal_add h1_ne h2_ne)

/-- A subset $M \subseteq L^p(\Omega, P; E)$ is $\mathcal{A}$-decomposable if
`piecewiseLp P p A f₁ f₂ ∈ M` whenever $f_1, f_2 \in M$ and $A$ is $\mathcal{A}$-measurable. -/
def IsDecomposable (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (M : Set (Lp E p P)) : Prop :=
  ∀ ⦃f₁ : Lp E p P⦄, f₁ ∈ M → ∀ ⦃f₂ : Lp E p P⦄, f₂ ∈ M →
    ∀ ⦃A : Set Ω⦄, MeasurableSet[𝒜] A → piecewiseLp P p A f₁ f₂ ∈ M

/-- Definitional unfolding of `MeasureTheory.IsDecomposable`. -/
lemma isDecomposable_def (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (M : Set (Lp E p P)) :
    IsDecomposable 𝒜 M =
      (∀ ⦃f₁ : Lp E p P⦄, f₁ ∈ M → ∀ ⦃f₂ : Lp E p P⦄, f₂ ∈ M →
        ∀ ⦃A : Set Ω⦄, MeasurableSet[𝒜] A → piecewiseLp P p A f₁ f₂ ∈ M) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsDecomposable`. -/
@[simp, grind =]
lemma isDecomposable_iff {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {M : Set (Lp E p P)} :
    IsDecomposable 𝒜 M ↔
      ∀ ⦃f₁ : Lp E p P⦄, f₁ ∈ M → ∀ ⦃f₂ : Lp E p P⦄, f₂ ∈ M →
        ∀ ⦃A : Set Ω⦄, MeasurableSet[𝒜] A → piecewiseLp P p A f₁ f₂ ∈ M :=
  Iff.rfl

/-- For $\mathcal{A} \le m_\Omega$, the $L^p$-selection set $S_F^p(\mathcal{A})$ of any
correspondence $F : \Omega \to \mathcal{P}(E)$ is $\mathcal{A}$-decomposable. -/
theorem isDecomposable_lpSelections {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {P : Measure Ω} {p : ℝ≥0∞} (F : Ω → Set E) :
    IsDecomposable 𝒜 (lpSelections 𝒜 P p F) := by
  intro f₁ hf₁ f₂ hf₂ A hA
  have hAm : MeasurableSet A := h𝒜 A hA
  have hAnull : NullMeasurableSet A P := hAm.nullMeasurableSet
  refine ⟨?_, ?_⟩
  · obtain ⟨g₁, hg₁_sm, hg₁_ae⟩ := hf₁.1
    obtain ⟨g₂, hg₂_sm, hg₂_ae⟩ := hf₂.1
    classical
    refine ⟨A.piecewise g₁ g₂, hg₁_sm.piecewise hA hg₂_sm, ?_⟩
    filter_upwards [piecewiseLp_ae_eq hAnull f₁ f₂, hg₁_ae, hg₂_ae] with ω ⟨hp1, hp2⟩ heq1 heq2
    by_cases hω : ω ∈ A
    · rw [hp1 hω, heq1, piecewise_eq_of_mem _ _ _ hω]
    · rw [hp2 hω, heq2, piecewise_eq_of_notMem _ _ _ hω]
  · filter_upwards [piecewiseLp_ae_eq hAnull f₁ f₂, hf₁.2, hf₂.2] with ω ⟨hp1, hp2⟩ hm1 hm2
    by_cases hω : ω ∈ A
    · rw [hp1 hω]; exact hm1
    · rw [hp2 hω]; exact hm2

/-- The $\mathcal{A}$-decomposable hull $\mathrm{dec}_{\mathcal{A}}(M)$ of a subset
$M \subseteq L^p(\Omega, P; E)$, defined as the intersection of all $\mathcal{A}$-decomposable
supersets of $M$. -/
def decomposableHull (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞}
    (M : Set (Lp E p P)) : Set (Lp E p P) :=
  ⋂₀ {N : Set (Lp E p P) | M ⊆ N ∧ IsDecomposable 𝒜 N}

/-- Definitional unfolding of `MeasureTheory.decomposableHull`. -/
lemma decomposableHull_def (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (M : Set (Lp E p P)) :
    decomposableHull 𝒜 M = ⋂₀ {N : Set (Lp E p P) | M ⊆ N ∧ IsDecomposable 𝒜 N} :=
  rfl

/-- Membership characterization for `MeasureTheory.decomposableHull`. -/
@[simp, grind =]
lemma mem_decomposableHull_iff {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {M : Set (Lp E p P)} {f : Lp E p P} :
    f ∈ decomposableHull 𝒜 M ↔
      ∀ N : Set (Lp E p P), M ⊆ N → IsDecomposable 𝒜 N → f ∈ N := by
  simp [decomposableHull]

/-- Every subset $M \subseteq L^p(\Omega, P; E)$ is contained in its $\mathcal{A}$-decomposable
hull. -/
lemma subset_decomposableHull {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} (M : Set (Lp E p P)) :
    M ⊆ decomposableHull 𝒜 M :=
  fun _ hf _ hN ↦ hN.1 hf

/-- The $\mathcal{A}$-decomposable hull of any subset $M \subseteq L^p(\Omega, P; E)$ is
$\mathcal{A}$-decomposable. -/
theorem isDecomposable_decomposableHull {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ≥0∞} (M : Set (Lp E p P)) :
    IsDecomposable 𝒜 (decomposableHull 𝒜 M) :=
  fun _ hf₁ _ hf₂ _ hA N hN ↦ hN.2 (hf₁ N hN) (hf₂ N hN) hA

/-- Minimality of `MeasureTheory.decomposableHull`: if $M \subseteq N$ and $N$ is
$\mathcal{A}$-decomposable, then $\mathrm{dec}_{\mathcal{A}}(M) \subseteq N$. -/
lemma decomposableHull_min {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} {M N : Set (Lp E p P)} (hMN : M ⊆ N) (hN : IsDecomposable 𝒜 N) :
    decomposableHull 𝒜 M ⊆ N :=
  fun _ hf ↦ hf N ⟨hMN, hN⟩

/-- For $1 \le p \le \infty$ and $\mathcal{A} \le m_\Omega$, the norm closure in
$L^p(\Omega, P; E)$ of any $\mathcal{A}$-decomposable subset is $\mathcal{A}$-decomposable. -/
theorem isDecomposable_closure {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {M : Set (Lp E p P)} (hM : IsDecomposable 𝒜 M) :
    IsDecomposable 𝒜 (closure M) := by
  intro f₁ hf₁ f₂ hf₂ A hA
  have hAm : MeasurableSet A := h𝒜 A hA
  rw [Metric.mem_closure_iff] at hf₁ hf₂ ⊢
  intro ε hε
  obtain ⟨g₁, hg₁M, hg₁⟩ := hf₁ (ε / 2) (half_pos hε)
  obtain ⟨g₂, hg₂M, hg₂⟩ := hf₂ (ε / 2) (half_pos hε)
  refine ⟨piecewiseLp P p A g₁ g₂, hM hg₁M hg₂M hA, ?_⟩
  rw [dist_eq_norm] at hg₁ hg₂ ⊢
  have hle := norm_piecewiseLp_sub_piecewiseLp_le hAm.nullMeasurableSet f₁ g₁ f₂ g₂
  linarith

/-- The $\mathcal{A}$-decomposable closure $\overline{\mathrm{dec}}_{\mathcal{A}}(M)$ of a subset
$M \subseteq L^p(\Omega, P; E)$ ($1 \le p \le \infty$), defined as the $L^p$-norm closure of
`MeasureTheory.decomposableHull 𝒜 M`. -/
noncomputable def decomposableClosure (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (M : Set (Lp E p P)) : Set (Lp E p P) :=
  closure (decomposableHull 𝒜 M)

/-- Definitional unfolding of `MeasureTheory.decomposableClosure`. -/
lemma decomposableClosure_def (𝒜 : MeasurableSpace Ω) [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (M : Set (Lp E p P)) :
    decomposableClosure 𝒜 M = closure (decomposableHull 𝒜 M) :=
  rfl

/-- Membership characterization for `MeasureTheory.decomposableClosure`. -/
@[simp, grind =]
lemma mem_decomposableClosure_iff {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {M : Set (Lp E p P)} {f : Lp E p P} :
    f ∈ decomposableClosure 𝒜 M ↔ f ∈ closure (decomposableHull 𝒜 M) :=
  Iff.rfl

/-- Every subset $M \subseteq L^p(\Omega, P; E)$ ($1 \le p \le \infty$) is contained in its
$\mathcal{A}$-decomposable closure. -/
lemma subset_decomposableClosure {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (M : Set (Lp E p P)) :
    M ⊆ decomposableClosure 𝒜 M :=
  (subset_decomposableHull M).trans subset_closure

/-- The $\mathcal{A}$-decomposable closure is norm-closed in $L^p(\Omega, P; E)$. -/
lemma isClosed_decomposableClosure {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (M : Set (Lp E p P)) :
    IsClosed (decomposableClosure 𝒜 M) :=
  isClosed_closure

/-- For $1 \le p \le \infty$ and $\mathcal{A} \le m_\Omega$, `decomposableClosure 𝒜 M` is
$\mathcal{A}$-decomposable. -/
theorem isDecomposable_decomposableClosure {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {P : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (M : Set (Lp E p P)) :
    IsDecomposable 𝒜 (decomposableClosure 𝒜 M) :=
  isDecomposable_closure h𝒜 (isDecomposable_decomposableHull M)

/-- Minimality of `MeasureTheory.decomposableClosure`: if $M \subseteq N$, $N$ is closed, and $N$
is $\mathcal{A}$-decomposable, then $\overline{\mathrm{dec}}_{\mathcal{A}}(M) \subseteq N$. -/
lemma decomposableClosure_min {𝒜 : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {M N : Set (Lp E p P)} (hMN : M ⊆ N) (hN_closed : IsClosed N)
    (hN_dec : IsDecomposable 𝒜 N) :
    decomposableClosure 𝒜 M ⊆ N :=
  hN_closed.closure_subset_iff.mpr (decomposableHull_min hMN hN_dec)

end LpSelectionsAndDecomposability

/-! ### `[Nontrivial]` Positive and Negative Decomposability Witnesses on $[0, 1]$ -/

section DecomposabilityWitnesses

/-- On $[0, 1]$ equipped with its Borel $\sigma$-algebra and restricted Lebesgue measure, the
$L^2$-selection set of the constant closed convex interval $[0, 1] \subseteq \mathbb{R}$ is
nonempty, closed, convex, and decomposable. -/
theorem isDecomposable_lpSelections_unitInterval :
    let μ := (MeasureSpace.volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    let M := lpSelections (inferInstance : MeasurableSpace ℝ) μ 2
      (fun _ : ℝ ↦ Set.Icc (0 : ℝ) 1)
    M.Nonempty ∧ IsClosed M ∧ Convex ℝ M ∧
      IsDecomposable (inferInstance : MeasurableSpace ℝ) M := by
  intro μ M
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hIb : IsIntegrablyBounded (inferInstance : MeasurableSpace ℝ) μ 2
      (fun _ : ℝ ↦ Set.Icc (0 : ℝ) 1) := by
    refine ⟨⟨fun _ ↦ ⟨⟨0, by norm_num⟩, isClosed_Icc⟩, isEffrosMeasurable_const _⟩,
      fun _ ↦ 1, aestronglyMeasurable_const, memLp_const (1 : ℝ), fun _ x hx ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩
  exact ⟨hIb.lpSelections_nonempty le_rfl,
    isClosed_lpSelections le_rfl (Eventually.of_forall fun _ ↦ isClosed_Icc),
    convex_lpSelections (Eventually.of_forall fun _ ↦ convex_Icc 0 1),
    isDecomposable_lpSelections le_rfl _⟩

/-- On $[0, 1]$ equipped with its Borel $\sigma$-algebra and restricted Lebesgue measure, the set
of almost-everywhere constant functions in $L^2([0, 1]; \mathbb{R})$ is nonempty, convex, and NOT
decomposable, separating closed convex subspaces from decomposable selection sets. -/
theorem not_isDecomposable_aeConst_unitInterval :
    let μ := (MeasureSpace.volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    let C : Set (Lp ℝ 2 μ) := {f : Lp ℝ 2 μ | ∃ c : ℝ, (f : ℝ → ℝ) =ᵐ[μ] fun _ ↦ c}
    C.Nonempty ∧ Convex ℝ C ∧ ¬ IsDecomposable (inferInstance : MeasurableSpace ℝ) C := by
  intro μ C
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨0, 0, Lp.coeFn_zero ℝ 2 μ⟩, ?_, ?_⟩
  · intro f₁ ⟨c₁, hc₁⟩ f₂ ⟨c₂, hc₂⟩ a b _ _ _
    refine ⟨a * c₁ + b * c₂, ?_⟩
    filter_upwards [Lp.coeFn_add (a • f₁) (b • f₂), Lp.coeFn_smul a f₁, Lp.coeFn_smul b f₂,
      hc₁, hc₂] with x hadd h1 h2 hfc1 hfc2
    rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, hfc1, hfc2,
      smul_eq_mul, smul_eq_mul]
  · intro hdec
    let f₁ : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
    let f₀ : Lp ℝ 2 μ := 0
    let A : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
    have hA_meas : MeasurableSet A := measurableSet_Icc
    obtain ⟨c, hc⟩ := hdec ⟨1, (memLp_const (1 : ℝ)).coeFn_toLp⟩ ⟨0, Lp.coeFn_zero ℝ 2 μ⟩ hA_meas
    let B₁ : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
    let B₂ : Set ℝ := Set.Ioc (1 / 2 : ℝ) 1
    have hμB₁ : μ B₁ ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hμB₂ : μ B₂ ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc_left (by norm_num))), Real.volume_Ioc]
      exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hae : ∀ᵐ x ∂μ, (x ∈ A → (1 : ℝ) = c) ∧ (x ∉ A → (0 : ℝ) = c) := by
      filter_upwards [piecewiseLp_ae_eq hA_meas.nullMeasurableSet f₁ f₀,
        (memLp_const (1 : ℝ)).coeFn_toLp, Lp.coeFn_zero ℝ 2 μ, hc] with x ⟨hp1, hp2⟩ h1 h0 hcx
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have h_eq : f₁ x = c := (hp1 hx).symm.trans hcx
        have h1' : f₁ x = 1 := h1
        exact h1'.symm.trans h_eq
      · have h_eq : f₀ x = c := (hp2 hx).symm.trans hcx
        have h0' : f₀ x = 0 := h0
        exact h0'.symm.trans h_eq
    have hex₁ : ∃ x ∈ B₁, (x ∈ A → (1 : ℝ) = c) ∧ (x ∉ A → (0 : ℝ) = c) := by
      by_contra hnone
      have hsub : B₁ ⊆ {x : ℝ | ¬ ((x ∈ A → (1 : ℝ) = c) ∧ (x ∉ A → (0 : ℝ) = c))} :=
        fun x hxB hxg ↦ hnone ⟨x, hxB, hxg⟩
      exact hμB₁ (measure_mono_null hsub hae)
    have hex₂ : ∃ x ∈ B₂, (x ∈ A → (1 : ℝ) = c) ∧ (x ∉ A → (0 : ℝ) = c) := by
      by_contra hnone
      have hsub : B₂ ⊆ {x : ℝ | ¬ ((x ∈ A → (1 : ℝ) = c) ∧ (x ∉ A → (0 : ℝ) = c))} :=
        fun x hxB hxg ↦ hnone ⟨x, hxB, hxg⟩
      exact hμB₂ (measure_mono_null hsub hae)
    obtain ⟨x₁, hx₁B, hc_one, _⟩ := hex₁
    obtain ⟨x₂, hx₂B, _, hc_zero⟩ := hex₂
    have h1_eq_c : (1 : ℝ) = c := hc_one hx₁B
    have h0_eq_c : (0 : ℝ) = c := hc_zero fun h ↦ not_lt_of_ge h.2 hx₂B.1
    linarith

end DecomposabilityWitnesses

end MeasureTheory
