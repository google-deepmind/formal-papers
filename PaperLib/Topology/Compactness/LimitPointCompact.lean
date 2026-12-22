module

public import PaperLib.Topology.Compactness.Metacompact

import Mathlib.Topology.Perfect

/-!
# Limit Point Compactness, Fréchet's Duality, and Metric Compactness Equivalences

This module develops limit point compactness (`IsLimitPointCompact`, `LimitPointCompactSpace`),
relative limit point compactness (`IsRelLimitPointCompact`), and relative compactness
(`IsRelCompact`), establishes Fréchet's 1904 countable nested closed intersection duality for
countable compactness, proves the $T_1$ equivalence with countable compactness, the
second-countable upgrade of sequential compactness to compactness, and the unconditional metric
space equivalences (including total boundedness, separability, second-countability, the four-way
`TFAE` between compactness, sequential compactness, countable compactness, and limit point
compactness, the metric equivalence of relative compactness and relative limit point compactness,
and the characterization of sequential compactness as closedness plus relative compactness), and
exhibits canonical separation and non-vacuity witnesses on
`TopologicalSpace.FirstUncountableOrdinal`, `Set ℕ → Bool`, `Set ℕ → unitInterval`,
`ℝ → unitInterval`, `ℕ × WithTopology Bool ⊤`, and `ℝ`.

## Main declarations

- `IsLimitPointCompact`, `LimitPointCompactSpace`, `IsRelLimitPointCompact`, `IsRelCompact`:
  definitions and complete `@[simp]` / `_def` / `_iff` APIs, closed-subset permanence, embedding
  and homeomorphism invariance, and implication bridges.
- `countablyCompactSpace_iff_nested_closed_iInter_nonempty`,
  `isCountablyCompact_iff_nested_closed_iInter_nonempty`: Fréchet's 1904 countable nested closed
  intersection characterization of countable compactness.
- `isLimitPointCompact_iff_isCountablyCompact`,
  `limitPointCompactSpace_iff_countablyCompactSpace`,
  `compactSpace_of_seqCompactSpace_secondCountableTopology`: $T_1$ and second-countable bridges.
- `Metric.totallyBounded_of_isLimitPointCompact`, `Metric.separableSpace_of_limitPointCompactSpace`,
  `Metric.secondCountableTopology_of_limitPointCompactSpace`, `Metric.isCompact_tfae`,
  `Metric.compactSpace_tfae`, `Metric.isRelCompact_iff_isRelLimitPointCompact`,
  `Metric.isSeqCompact_iff_isClosed_and_isRelLimitPointCompact`,
  `Metric.isSeqCompact_iff_isClosed_and_isRelCompact`: unconditional metric space equivalences.
- `TopologicalSpace.limitPointCompactSpace_firstUncountableOrdinal`,
  `TopologicalSpace.not_seqCompactSpace_set_nat_bool`,
  `TopologicalSpace.not_seqCompactSpace_set_nat_unitInterval`,
  `TopologicalSpace.not_seqCompactSpace_real_unitInterval`,
  `TopologicalSpace.not_t1Space_nat_prod_indiscreteBool`,
  `TopologicalSpace.limitPointCompactSpace_nat_prod_indiscreteBool`,
  `TopologicalSpace.not_countablyCompactSpace_nat_prod_indiscreteBool`: canonical separation and
  sharpness witnesses.
-/

@[expose] public section

open Filter Function Set Topology

/-! ### Definitions and basic API -/

section LimitPointCompact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

/-- A subset $s$ of a topological space $X$ is *limit point compact* (or has the
Bolzano--Weierstrass property) if every infinite subset $t \subseteq s$ admits an accumulation
point in $s$. -/
def IsLimitPointCompact (s : Set X) : Prop :=
  ∀ t ⊆ s, t.Infinite → ∃ a ∈ s, AccPt a (𝓟 t)

/-- Explicit equational unfolding of `IsLimitPointCompact`. -/
lemma isLimitPointCompact_def (s : Set X) :
    IsLimitPointCompact s = ∀ t ⊆ s, t.Infinite → ∃ a ∈ s, AccPt a (𝓟 t) :=
  rfl

/-- A subset is limit point compact if and only if every infinite subset has an accumulation point
in the set. -/
@[simp, grind =]
theorem isLimitPointCompact_iff :
    IsLimitPointCompact s ↔ ∀ t ⊆ s, t.Infinite → ∃ a ∈ s, AccPt a (𝓟 t) :=
  Iff.rfl

/-- The empty set is limit point compact. -/
theorem isLimitPointCompact_empty : IsLimitPointCompact (∅ : Set X) :=
  fun _ hts ht ↦ False.elim (ht (finite_empty.subset hts))

/-- Every finite subset of a topological space is limit point compact. -/
theorem Set.Finite.isLimitPointCompact (hs : s.Finite) : IsLimitPointCompact s :=
  fun _ hts ht ↦ False.elim (ht (hs.subset hts))

/-- A closed subset of a limit point compact set is limit point compact. -/
theorem IsLimitPointCompact.of_isClosed_subset (hs : IsLimitPointCompact s) (ht : IsClosed t)
    (hts : t ⊆ s) : IsLimitPointCompact t := by
  intro u hut hu
  rcases hs u (hut.trans hts) hu with ⟨a, -, ha⟩
  have hmem : a ∈ closure t := closure_mono hut ha.clusterPt.mem_closure
  exact ⟨a, ht.closure_eq ▸ hmem, ha⟩

/-- Every countably compact subset is limit point compact. -/
theorem IsCountablyCompact.isLimitPointCompact (hs : IsCountablyCompact s) :
    IsLimitPointCompact s :=
  fun _ hts ht ↦ hs.exists_accPt_of_infinite hts ht

/-- Every compact subset is limit point compact. -/
theorem IsCompact.isLimitPointCompact (hs : IsCompact s) : IsLimitPointCompact s :=
  hs.isCountablyCompact.isLimitPointCompact

/-- Every sequentially compact subset is limit point compact. -/
theorem IsSeqCompact.isLimitPointCompact (hs : IsSeqCompact s) : IsLimitPointCompact s :=
  hs.isCountablyCompact.isLimitPointCompact

private lemma isEmbedding_accPt_image_iff {f : X → Y} (hf : IsEmbedding f) {x : X} {u : Set X} :
    AccPt x (𝓟 u) ↔ AccPt (f x) (𝓟 (f '' u)) := by
  rw [accPt_iff_nhds, accPt_iff_nhds]
  constructor
  · intro h V hV
    rcases h (f ⁻¹' V) (hf.continuous.continuousAt.preimage_mem_nhds hV) with ⟨y, ⟨hyV, hyu⟩, hyx⟩
    exact ⟨f y, ⟨hyV, mem_image_of_mem f hyu⟩, hf.injective.ne hyx⟩
  · intro h U hU
    rw [hf.nhds_eq_comap, mem_comap] at hU
    rcases hU with ⟨V, hV, hVU⟩
    rcases h V hV with ⟨_, ⟨hzV, y, hyu, rfl⟩, hne⟩
    exact ⟨y, ⟨hVU hzV, hyu⟩, fun hyx ↦ hne (congrArg f hyx)⟩

/-- A topological embedding preserves and reflects limit point compactness of subsets. -/
theorem Topology.IsEmbedding.isLimitPointCompact_iff {f : X → Y} (hf : IsEmbedding f) :
    IsLimitPointCompact s ↔ IsLimitPointCompact (f '' s) := by
  constructor
  · intro hs u hus hu
    have hpre : f '' (f ⁻¹' u ∩ s) = u := by
      rw [image_preimage_inter, inter_eq_left.mpr hus]
    have hinf : (f ⁻¹' u ∩ s).Infinite := fun hfin ↦ hu (hpre ▸ hfin.image f)
    rcases hs (f ⁻¹' u ∩ s) inter_subset_right hinf with ⟨a, has, ha⟩
    refine ⟨f a, mem_image_of_mem f has, ?_⟩
    rwa [← hpre, ← isEmbedding_accPt_image_iff hf]
  · intro hfs u hus hu
    have hinf : (f '' u).Infinite := hu.image hf.injective.injOn
    rcases hfs (f '' u) (image_mono hus) hinf with ⟨_, ⟨a, has, rfl⟩, ha⟩
    exact ⟨a, has, (isEmbedding_accPt_image_iff hf).mpr ha⟩

/-- A subset of a subtype is limit point compact if and only if its image in the ambient space is
limit point compact. -/
theorem Subtype.isLimitPointCompact_iff {p : X → Prop} {u : Set {x // p x}} :
    IsLimitPointCompact u ↔ IsLimitPointCompact ((↑) '' u : Set X) :=
  IsEmbedding.subtypeVal.isLimitPointCompact_iff

end LimitPointCompact

/-- A topological space $X$ is *limit point compact* if the whole space `Set.univ` is limit point
compact, i.e., every infinite subset of $X$ admits an accumulation point in $X$. -/
class LimitPointCompactSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- The whole space `Set.univ` is limit point compact. -/
  isLimitPointCompact_univ : IsLimitPointCompact (Set.univ : Set X)

section LimitPointCompactSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}

/-- A topological space is limit point compact if and only if every infinite subset has an
accumulation point. -/
@[simp, grind =]
theorem limitPointCompactSpace_iff :
    LimitPointCompactSpace X ↔ ∀ u : Set X, u.Infinite → ∃ a : X, AccPt a (𝓟 u) :=
  ⟨fun h u hu ↦ let ⟨a, _, ha⟩ := h.isLimitPointCompact_univ u (subset_univ u) hu; ⟨a, ha⟩,
    fun h ↦ ⟨fun u _ hu ↦ let ⟨a, ha⟩ := h u hu; ⟨a, mem_univ a, ha⟩⟩⟩

/-- `Set.univ` is limit point compact if and only if the space satisfies
`LimitPointCompactSpace`. -/
theorem isLimitPointCompact_univ_iff :
    IsLimitPointCompact (Set.univ : Set X) ↔ LimitPointCompactSpace X :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.isLimitPointCompact_univ⟩

/-- A subset $s \subseteq X$ is limit point compact in $X$ if and only if `Set.univ` is limit point
compact in the subspace $s$. -/
theorem isLimitPointCompact_iff_isLimitPointCompact_univ :
    IsLimitPointCompact s ↔ IsLimitPointCompact (Set.univ : Set s) := by
  rw [Subtype.isLimitPointCompact_iff, image_univ, Subtype.range_coe]

/-- A subset $s \subseteq X$ is limit point compact in $X$ if and only if $s$ with the subspace
topology is a `LimitPointCompactSpace`. -/
theorem isLimitPointCompact_iff_limitPointCompactSpace :
    IsLimitPointCompact s ↔ LimitPointCompactSpace s :=
  isLimitPointCompact_iff_isLimitPointCompact_univ.trans isLimitPointCompact_univ_iff

/-- Limit point compactness is a topological invariant under homeomorphisms. -/
theorem Homeomorph.limitPointCompactSpace_iff (e : X ≃ₜ Y) :
    LimitPointCompactSpace X ↔ LimitPointCompactSpace Y := by
  rw [← isLimitPointCompact_univ_iff, ← isLimitPointCompact_univ_iff,
    e.isEmbedding.isLimitPointCompact_iff, image_univ, e.range_coe]

/-- Every countably compact space is limit point compact. -/
instance (priority := 100) CountablyCompactSpace.toLimitPointCompactSpace
    [CountablyCompactSpace X] : LimitPointCompactSpace X where
  isLimitPointCompact_univ := CountablyCompactSpace.isCountablyCompact_univ.isLimitPointCompact

/-- Every closed subset of a limit point compact space is limit point compact. -/
theorem IsClosed.isLimitPointCompact [LimitPointCompactSpace X] (hs : IsClosed s) :
    IsLimitPointCompact s :=
  LimitPointCompactSpace.isLimitPointCompact_univ.of_isClosed_subset hs (subset_univ s)

/-- A subset $s$ of a topological space $X$ is *relatively limit point compact* if every infinite
subset $t \subseteq s$ admits an accumulation point in the ambient space $X$. -/
def IsRelLimitPointCompact (s : Set X) : Prop :=
  ∀ t ⊆ s, t.Infinite → ∃ a : X, AccPt a (𝓟 t)

/-- Explicit equational unfolding of `IsRelLimitPointCompact`. -/
lemma isRelLimitPointCompact_def (s : Set X) :
    IsRelLimitPointCompact s = ∀ t ⊆ s, t.Infinite → ∃ a : X, AccPt a (𝓟 t) :=
  rfl

/-- A subset is relatively limit point compact if and only if every infinite subset has an
accumulation point in the ambient space. -/
@[simp, grind =]
theorem isRelLimitPointCompact_iff :
    IsRelLimitPointCompact s ↔ ∀ t ⊆ s, t.Infinite → ∃ a : X, AccPt a (𝓟 t) :=
  Iff.rfl

/-- The empty set is relatively limit point compact. -/
theorem isRelLimitPointCompact_empty : IsRelLimitPointCompact (∅ : Set X) :=
  fun _ hts ht ↦ False.elim (ht (finite_empty.subset hts))

/-- Every limit point compact subset is relatively limit point compact. -/
theorem IsLimitPointCompact.isRelLimitPointCompact (hs : IsLimitPointCompact s) :
    IsRelLimitPointCompact s :=
  fun _ hts ht ↦ let ⟨a, _, ha⟩ := hs _ hts ht; ⟨a, ha⟩

/-- Every subset of a relatively limit point compact set is relatively limit point compact. -/
theorem IsRelLimitPointCompact.mono (ht : IsRelLimitPointCompact t) (hst : s ⊆ t) :
    IsRelLimitPointCompact s :=
  fun _ hus hu ↦ ht _ (hus.trans hst) hu

/-- Every finite subset of a topological space is relatively limit point compact. -/
theorem Set.Finite.isRelLimitPointCompact (hs : s.Finite) : IsRelLimitPointCompact s :=
  hs.isLimitPointCompact.isRelLimitPointCompact

/-- A closed relatively limit point compact subset is limit point compact. -/
theorem IsRelLimitPointCompact.isLimitPointCompact_of_isClosed (hs : IsRelLimitPointCompact s)
    (hsc : IsClosed s) : IsLimitPointCompact s := by
  intro t hts ht
  rcases hs t hts ht with ⟨a, ha⟩
  have hmem : a ∈ closure s := closure_mono hts ha.clusterPt.mem_closure
  exact ⟨a, hsc.closure_eq ▸ hmem, ha⟩

/-- A closed subset is limit point compact if and only if it is relatively limit point compact. -/
theorem isLimitPointCompact_iff_isRelLimitPointCompact_of_isClosed (hsc : IsClosed s) :
    IsLimitPointCompact s ↔ IsRelLimitPointCompact s :=
  ⟨IsLimitPointCompact.isRelLimitPointCompact, fun h ↦ h.isLimitPointCompact_of_isClosed hsc⟩

/-- A subset $s$ of a topological space $X$ is *relatively compact* if its closure $\overline{s}$
is compact in $X$. -/
def IsRelCompact (s : Set X) : Prop :=
  IsCompact (closure s)

/-- Explicit equational unfolding of `IsRelCompact`. -/
lemma isRelCompact_def (s : Set X) : IsRelCompact s = IsCompact (closure s) :=
  rfl

/-- A subset is relatively compact if and only if its closure is compact. -/
@[simp, grind =]
theorem isRelCompact_iff : IsRelCompact s ↔ IsCompact (closure s) :=
  Iff.rfl

/-- The empty set is relatively compact. -/
theorem isRelCompact_empty : IsRelCompact (∅ : Set X) := by
  rw [isRelCompact_iff, closure_empty]
  exact isCompact_empty

/-- In an $R_1$ topological space (in particular, any Hausdorff, regular, or pseudometric space),
every compact subset is relatively compact. -/
theorem IsCompact.isRelCompact [R1Space X] (hs : IsCompact s) : IsRelCompact s :=
  hs.closure

/-- Every subset of a relatively compact set is relatively compact. -/
theorem IsRelCompact.mono (ht : IsRelCompact t) (hst : s ⊆ t) : IsRelCompact s :=
  ht.of_isClosed_subset isClosed_closure (closure_mono hst)

/-- Unconditionally in every topological space, every relatively compact subset is relatively limit
point compact. -/
theorem IsRelCompact.isRelLimitPointCompact (hs : IsRelCompact s) :
    IsRelLimitPointCompact s := by
  intro t hts ht
  rcases hs.isCountablyCompact.exists_accPt_of_infinite (hts.trans subset_closure) ht with
    ⟨a, -, ha⟩
  exact ⟨a, ha⟩

/-- A closed relatively compact subset is compact. -/
theorem IsRelCompact.isCompact_of_isClosed (hs : IsRelCompact s) (hsc : IsClosed s) :
    IsCompact s := by
  rwa [isRelCompact_iff, hsc.closure_eq] at hs

/-- A closed subset is compact if and only if it is relatively compact. -/
theorem isCompact_iff_isRelCompact_of_isClosed (hsc : IsClosed s) :
    IsCompact s ↔ IsRelCompact s := by
  rw [isRelCompact_iff, hsc.closure_eq]

end LimitPointCompactSpace

/-! ### Fréchet's 1904 countable nested closed intersection duality -/

section FrechetDuality

variable {X : Type*} [TopologicalSpace X]

/-- **Fréchet's countable nested closed intersection duality**: a topological space $X$ is
countably compact if and only if every antitone sequence $E_0 \supseteq E_1 \supseteq \cdots$ of
nonempty closed subsets of $X$ has nonempty intersection $\bigcap_{n \in \mathbb{N}} E_n$. -/
theorem countablyCompactSpace_iff_nested_closed_iInter_nonempty :
    CountablyCompactSpace X ↔
      ∀ E : ℕ → Set X, (∀ n, (E n).Nonempty) → (∀ n, IsClosed (E n)) →
        (∀ n, E (n + 1) ⊆ E n) → (⋂ n, E n).Nonempty := by
  constructor
  · intro hX E hne hclosed hstep
    have hanti : Antitone E := antitone_nat_of_succ_le hstep
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hcov : (univ : Set X) ⊆ ⋃ n, (E n)ᶜ := by
      rw [← compl_iInter, hempty, compl_empty]
    rcases hX.isCountablyCompact_univ.elim_finite_subcover
        (fun n ↦ (hclosed n).isOpen_compl) hcov with ⟨t, ht⟩
    let N : ℕ := t.sup id
    rcases hne N with ⟨x, hx⟩
    rcases mem_iUnion₂.mp (ht (mem_univ x)) with ⟨n, hnt, hxn⟩
    exact hxn (hanti (Finset.le_sup (f := id) hnt) hx)
  · intro hnest
    rw [← isCountablyCompact_univ_iff, isCountablyCompact_iff_countable_open_cover]
    intro U hUo hcov
    by_contra hnofin
    push Not at hnofin
    let E : ℕ → Set X := fun n ↦ (⋃ k ∈ Finset.range (n + 1), U k)ᶜ
    have hE_closed : ∀ n, IsClosed (E n) :=
      fun n ↦ (isOpen_biUnion fun k _ ↦ hUo k).isClosed_compl
    have hE_ne : ∀ n, (E n).Nonempty := by
      intro n
      have hnsub := hnofin (Finset.range (n + 1))
      rw [not_subset] at hnsub
      rcases hnsub with ⟨x, -, hx⟩
      exact ⟨x, hx⟩
    have hE_step : ∀ n, E (n + 1) ⊆ E n := fun n ↦
      compl_subset_compl.mpr <|
        biUnion_subset_biUnion_left (Finset.range_mono (Nat.le_succ (n + 1)))
    rcases hnest E hE_ne hE_closed hE_step with ⟨x, hx⟩
    rcases mem_iUnion.mp (hcov (mem_univ x)) with ⟨k, hxk⟩
    have hxkE : x ∈ E k := mem_iInter.mp hx k
    exact hxkE (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), hxk⟩)

/-- **Fréchet's countable nested closed intersection duality for subsets**: a subset $E \subseteq X$
is countably compact if and only if every antitone sequence $F_0 \supseteq F_1 \supseteq \cdots$ of
nonempty closed subsets of the subspace $E$ has nonempty intersection
$\bigcap_{n \in \mathbb{N}} F_n$. -/
theorem isCountablyCompact_iff_nested_closed_iInter_nonempty {E : Set X} :
    IsCountablyCompact E ↔
      ∀ F : ℕ → Set E, (∀ n, (F n).Nonempty) → (∀ n, IsClosed (F n)) →
        (∀ n, F (n + 1) ⊆ F n) → (⋂ n, F n).Nonempty :=
  isCountablyCompact_iff_countablyCompactSpace.trans
    countablyCompactSpace_iff_nested_closed_iInter_nonempty

end FrechetDuality

/-! ### $T_1$, second-countable, and unconditional metric space equivalences -/

section SeparationAndCountability

variable {X : Type*} [TopologicalSpace X]

/-- In a $T_1$ topological space, a subset is limit point compact if and only if it is countably
compact. -/
theorem isLimitPointCompact_iff_isCountablyCompact [T1Space X] {s : Set X} :
    IsLimitPointCompact s ↔ IsCountablyCompact s :=
  isCountablyCompact_iff_infinite_subset_has_accPt.symm

/-- A $T_1$ topological space is limit point compact if and only if it is countably compact. -/
theorem limitPointCompactSpace_iff_countablyCompactSpace [T1Space X] :
    LimitPointCompactSpace X ↔ CountablyCompactSpace X := by
  rw [← isLimitPointCompact_univ_iff, ← isCountablyCompact_univ_iff,
    isLimitPointCompact_iff_isCountablyCompact]

/-- Every second-countable sequentially compact topological space is compact. -/
theorem compactSpace_of_seqCompactSpace_secondCountableTopology
    [SeqCompactSpace X] [SecondCountableTopology X] : CompactSpace X :=
  LindelofSpace.compactSpace

end SeparationAndCountability

namespace Metric

section MetricCompact

variable {X : Type*} [MetricSpace X]

/-- Every limit point compact subset of a metric space is totally bounded. -/
theorem totallyBounded_of_isLimitPointCompact {s : Set X} (hs : IsLimitPointCompact s) :
    TotallyBounded s :=
  ((isLimitPointCompact_iff_isCountablyCompact.mp hs).isSeqCompact).totallyBounded

/-- Every limit point compact metric space is separable. -/
theorem separableSpace_of_limitPointCompactSpace [LimitPointCompactSpace X] :
    TopologicalSpace.SeparableSpace X :=
  TopologicalSpace.isSeparable_univ_iff.mp
    (totallyBounded_of_isLimitPointCompact
      LimitPointCompactSpace.isLimitPointCompact_univ).isSeparable

/-- Every limit point compact metric space is second-countable. -/
theorem secondCountableTopology_of_limitPointCompactSpace [LimitPointCompactSpace X] :
    SecondCountableTopology X :=
  have := separableSpace_of_limitPointCompactSpace (X := X)
  UniformSpace.secondCountable_of_separable X

/-- In a metric space, compactness, sequential compactness, countable compactness, and limit point
compactness are equivalent for every subset $s \subseteq X$. -/
theorem isCompact_tfae {s : Set X} :
    [IsCompact s, IsSeqCompact s, IsCountablyCompact s, IsLimitPointCompact s].TFAE := by
  tfae_have 1 → 2 := IsCompact.isSeqCompact
  tfae_have 2 → 3 := IsSeqCompact.isCountablyCompact
  tfae_have 3 → 4 := IsCountablyCompact.isLimitPointCompact
  tfae_have 4 → 1 := fun h ↦
    ((isLimitPointCompact_iff_isCountablyCompact.mp h).isSeqCompact).isCompact
  tfae_finish

end MetricCompact

/-- In a metric space, compactness, sequential compactness, countable compactness, and limit point
compactness are equivalent for the whole space $X$. -/
theorem compactSpace_tfae (X : Type*) [MetricSpace X] :
    [CompactSpace X, SeqCompactSpace X, CountablyCompactSpace X,
      LimitPointCompactSpace X].TFAE := by
  tfae_have 1 ↔ 2 := by
    rw [← isCompact_univ_iff, ← isSeqCompact_univ_iff]
    exact isCompact_tfae.out 1 2
  tfae_have 2 ↔ 3 := by
    rw [← isSeqCompact_univ_iff, ← isCountablyCompact_univ_iff]
    exact isCompact_tfae.out 2 3
  tfae_have 3 ↔ 4 := by
    rw [← isCountablyCompact_univ_iff, ← isLimitPointCompact_univ_iff]
    exact isCompact_tfae.out 3 4
  tfae_finish

section MetricRelCompact

variable {X : Type*} [MetricSpace X]

private lemma isLimitPointCompact_closure_of_isRelLimitPointCompact {s : Set X}
    (hs : IsRelLimitPointCompact s) : IsLimitPointCompact (closure s) := by
  intro t hts ht
  let f := ht.natEmbedding
  let x : ℕ → X := (↑) ∘ f
  have hx_inj : Injective x := Subtype.val_injective.comp f.injective
  have hx_mem : ∀ n, x n ∈ t := fun n ↦ (f n).property
  have happrox : ∀ n, ∃ y ∈ s, dist (x n) y < 1 / ((n : ℝ) + 1) := fun n ↦
    Metric.mem_closure_iff.mp (hts (hx_mem n)) (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hy_mem hy_dist using happrox
  by_cases hfin : (range y).Finite
  · have : Finite (range y) := hfin.to_subtype
    rcases Finite.exists_infinite_fiber (rangeFactorization y) with ⟨z, hzf⟩
    have hzf_set : (rangeFactorization y ⁻¹' {z}).Infinite := Set.infinite_coe_iff.mp hzf
    rcases z with ⟨_, n₀, rfl⟩
    have hzf' : (y ⁻¹' {y n₀}).Infinite :=
      hzf_set.mono fun n hn ↦ by
        have h : rangeFactorization y n = ⟨y n₀, mem_range_self n₀⟩ := hn
        exact congrArg Subtype.val h
    refine ⟨y n₀, subset_closure (hy_mem n₀), accPt_iff_nhds.mpr fun U hU ↦ ?_⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
    rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
    have hbad : ({n : ℕ | n < N} ∪ {n : ℕ | x n = y n₀}).Finite :=
      (finite_lt_nat N).union ((finite_singleton (y n₀)).preimage hx_inj.injOn)
    rcases (hzf'.sdiff hbad).nonempty with ⟨n, hyn, hnbad⟩
    have hNle : N ≤ n := not_lt.mp fun hlt ↦ hnbad (Or.inl hlt)
    have hne : x n ≠ y n₀ := fun heq ↦ hnbad (Or.inr heq)
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNle 1)
    have hdist : dist (x n) (y n₀) < ε := by
      have hyn' : y n = y n₀ := mem_preimage.mp hyn
      rw [← hyn']
      linarith [hy_dist n]
    exact ⟨x n, ⟨hball (mem_ball.mpr hdist), hx_mem n⟩, hne⟩
  · rcases hs (range y) (range_subset_iff.mpr hy_mem) hfin with ⟨a, ha⟩
    have ha_cl : a ∈ closure s :=
      closure_mono (range_subset_iff.mpr hy_mem) ha.clusterPt.mem_closure
    refine ⟨a, ha_cl, accPt_iff_nhds.mpr fun U hU ↦ ?_⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
    rcases exists_nat_one_div_lt (half_pos hε) with ⟨N, hN⟩
    have hinf_ball : (ball a (ε / 2) ∩ range y).Infinite :=
      Infinite.of_accPt (ha.nhds_inter (ball_mem_nhds a (half_pos hε)))
    have hbad : (y '' ({n : ℕ | n < N} ∪ {n : ℕ | x n = a})).Finite :=
      ((finite_lt_nat N).union ((finite_singleton a).preimage hx_inj.injOn)).image y
    rcases (hinf_ball.sdiff hbad).nonempty with ⟨_, ⟨⟨hdist_y, n, rfl⟩, hnotbad⟩⟩
    have hNle : N ≤ n := not_lt.mp fun hlt ↦ hnotbad ⟨n, Or.inl hlt, rfl⟩
    have hne : x n ≠ a := fun heq ↦ hnotbad ⟨n, Or.inr heq, rfl⟩
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNle 1)
    have hdist : dist (x n) a < ε := by
      linarith [dist_triangle (x n) (y n) a, hy_dist n, mem_ball.mp hdist_y]
    exact ⟨x n, ⟨hball (mem_ball.mpr hdist), hx_mem n⟩, hne⟩

/-- In a metric space, a subset is relatively compact if and only if it is relatively limit point
compact. -/
theorem isRelCompact_iff_isRelLimitPointCompact {s : Set X} :
    IsRelCompact s ↔ IsRelLimitPointCompact s :=
  ⟨IsRelCompact.isRelLimitPointCompact, fun hs ↦
    (isCompact_tfae.out 4 1).mp (isLimitPointCompact_closure_of_isRelLimitPointCompact hs)⟩

/-- In a metric space, a subset is sequentially compact if and only if it is closed and relatively
limit point compact. -/
theorem isSeqCompact_iff_isClosed_and_isRelLimitPointCompact {s : Set X} :
    IsSeqCompact s ↔ IsClosed s ∧ IsRelLimitPointCompact s := by
  constructor
  · intro hs
    exact ⟨hs.isCompact.isClosed, hs.isLimitPointCompact.isRelLimitPointCompact⟩
  · rintro ⟨hsc, hrel⟩
    exact (isCompact_tfae.out 4 2).mp (hrel.isLimitPointCompact_of_isClosed hsc)

/-- In a metric space, a subset is sequentially compact if and only if it is closed and relatively
compact. -/
theorem isSeqCompact_iff_isClosed_and_isRelCompact {s : Set X} :
    IsSeqCompact s ↔ IsClosed s ∧ IsRelCompact s :=
  isSeqCompact_iff_isClosed_and_isRelLimitPointCompact.trans
    (and_congr_right fun _ ↦ isRelCompact_iff_isRelLimitPointCompact.symm)

end MetricRelCompact

end Metric

/-! ### Canonical separation and sharpness witnesses -/

namespace TopologicalSpace

/-- The space of countable ordinals `FirstUncountableOrdinal` is limit point compact (as well as
sequentially compact, countably compact, and $T_2$, yet neither Lindelöf nor compact). -/
theorem limitPointCompactSpace_firstUncountableOrdinal :
    LimitPointCompactSpace FirstUncountableOrdinal :=
  have := countablyCompactSpace_firstUncountableOrdinal
  inferInstance

private lemma not_seqCompactSpace_set_nat_fun {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {y₀ y₁ : Y} (hne : y₀ ≠ y₁) : ¬ SeqCompactSpace (Set ℕ → Y) := by
  classical
  intro hseq
  let f : ℕ → Set ℕ → Y := fun n s ↦ if n ∈ s then y₁ else y₀
  rcases hseq.isSeqCompact_univ (fun n ↦ mem_univ (f n)) with ⟨g, -, φ, hφ, hlim⟩
  let A : Set ℕ := range (fun k ↦ φ (2 * k))
  have hlimA : Tendsto (fun k ↦ f (φ k) A) atTop (𝓝 (g A)) := (tendsto_pi_nhds.mp hlim) A
  have heven : Tendsto (fun k ↦ f (φ (2 * k)) A) atTop (𝓝 (g A)) :=
    hlimA.comp (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
  have hodd : Tendsto (fun k ↦ f (φ (2 * k + 1)) A) atTop (𝓝 (g A)) :=
    hlimA.comp (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
  have heven_eq : (fun k ↦ f (φ (2 * k)) A) = fun _ ↦ y₁ := by
    ext k
    simp [f, A]
  have hodd_eq : (fun k ↦ f (φ (2 * k + 1)) A) = fun _ ↦ y₀ := by
    ext k
    have hnot : φ (2 * k + 1) ∉ A := by
      rintro ⟨j, hj⟩
      have heq := hφ.injective hj
      omega
    simp [f, hnot]
  rw [heven_eq] at heven
  rw [hodd_eq] at hodd
  exact hne ((tendsto_nhds_unique tendsto_const_nhds hodd).trans
    (tendsto_nhds_unique heven tendsto_const_nhds))

/-- The compact Hausdorff product space `Set ℕ → Bool` is not sequentially compact. -/
theorem not_seqCompactSpace_set_nat_bool : ¬ SeqCompactSpace (Set ℕ → Bool) :=
  not_seqCompactSpace_set_nat_fun Bool.false_ne_true

/-- The compact Hausdorff cube `Set ℕ → unitInterval` is not sequentially compact. -/
theorem not_seqCompactSpace_set_nat_unitInterval : ¬ SeqCompactSpace (Set ℕ → unitInterval) :=
  not_seqCompactSpace_set_nat_fun (zero_ne_one (α := unitInterval))

/-- The compact Hausdorff uncountable cube `ℝ → unitInterval` is not sequentially compact. -/
theorem not_seqCompactSpace_real_unitInterval : ¬ SeqCompactSpace (ℝ → unitInterval) := by
  intro hseq
  have hcard : Cardinal.mk (Set ℕ) = Cardinal.mk ℝ := by
    rw [Cardinal.mk_set, Cardinal.mk_nat, Cardinal.mk_real, Cardinal.two_power_aleph0]
  rcases Cardinal.eq.mp hcard with ⟨e⟩
  refine not_seqCompactSpace_set_nat_unitInterval ⟨fun u _ ↦ ?_⟩
  rcases hseq.isSeqCompact_univ (fun n ↦ mem_univ (u n ∘ e.symm)) with ⟨g, -, φ, hφ, hlim⟩
  refine ⟨g ∘ e, mem_univ _, φ, hφ, tendsto_pi_nhds.mpr fun s ↦ ?_⟩
  have hcoord := (tendsto_pi_nhds.mp hlim) (e s)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hcoord

private lemma mem_nhds_nat_prod_indiscreteBool {n : ℕ} {b b' : WithTopology Bool ⊤}
    {U : Set (ℕ × WithTopology Bool ⊤)} (hU : U ∈ 𝓝 (n, b')) : (n, b) ∈ U := by
  rcases mem_nhds_prod_iff.mp hU with ⟨s, hs, t, ht, hst⟩
  rcases mem_nhds_iff.mp ht with ⟨W, hWt, hWo, hb'W⟩
  have htop : WithTopology.toTopology (⊤ : TopologicalSpace Bool) ⁻¹' W = ∅ ∨
      WithTopology.toTopology (⊤ : TopologicalSpace Bool) ⁻¹' W = univ :=
    (TopologicalSpace.isOpen_top_iff _).mp ((WithTopology.isOpen_iff ⊤).mp hWo)
  have hbW : b ∈ W := by
    rcases htop with hemp | huniv
    · exfalso
      have hmem : WithTopology.ofTopology b' ∈
          WithTopology.toTopology (⊤ : TopologicalSpace Bool) ⁻¹' W := by
        simpa using hb'W
      rw [hemp] at hmem
      exact hmem
    · have hmem : WithTopology.ofTopology b ∈
          WithTopology.toTopology (⊤ : TopologicalSpace Bool) ⁻¹' W := by
        rw [huniv]
        exact mem_univ _
      simpa using hmem
  exact hst ⟨mem_of_mem_nhds hs, hWt hbW⟩

/-- The product `ℕ × WithTopology Bool ⊤` of discrete `ℕ` with the two-point indiscrete space is
not $T_1$. -/
theorem not_t1Space_nat_prod_indiscreteBool : ¬ T1Space (ℕ × WithTopology Bool ⊤) := by
  intro hT1
  let b₀ : WithTopology Bool ⊤ := WithTopology.toTopology (⊤ : TopologicalSpace Bool) false
  let b₁ : WithTopology Bool ⊤ := WithTopology.toTopology (⊤ : TopologicalSpace Bool) true
  have hopen : IsOpen ({(0, b₀)}ᶜ : Set (ℕ × WithTopology Bool ⊤)) :=
    isClosed_singleton.isOpen_compl
  have hne : (0, b₁) ≠ (0, b₀) := by
    intro h
    have hb : b₁ = b₀ := congrArg Prod.snd h
    exact Bool.false_ne_true (congrArg WithTopology.ofTopology hb).symm
  have hmem : (0, b₀) ∈ ({(0, b₀)}ᶜ : Set (ℕ × WithTopology Bool ⊤)) :=
    mem_nhds_nat_prod_indiscreteBool (hopen.mem_nhds hne)
  exact hmem rfl

/-- The product `ℕ × WithTopology Bool ⊤` is limit point compact: every point $(n, b)$ is
accompanied by $(n, \neg b)$ in every neighborhood of $(n, \neg b)$. -/
theorem limitPointCompactSpace_nat_prod_indiscreteBool :
    LimitPointCompactSpace (ℕ × WithTopology Bool ⊤) := by
  refine limitPointCompactSpace_iff.mpr fun t ht ↦ ?_
  rcases ht.nonempty with ⟨⟨n, b⟩, hnb⟩
  let b' : WithTopology Bool ⊤ :=
    WithTopology.toTopology (⊤ : TopologicalSpace Bool) (!WithTopology.ofTopology b)
  refine ⟨(n, b'), accPt_iff_nhds.mpr fun U hU ↦ ⟨(n, b), ⟨?_, hnb⟩, ?_⟩⟩
  · exact mem_nhds_nat_prod_indiscreteBool hU
  · intro heq
    have hb : b = b' := congrArg Prod.snd heq
    have hof : WithTopology.ofTopology b = !WithTopology.ofTopology b :=
      congrArg WithTopology.ofTopology hb
    cases hval : WithTopology.ofTopology b <;> simp [hval] at hof

/-- The product `ℕ × WithTopology Bool ⊤` is not countably compact. -/
theorem not_countablyCompactSpace_nat_prod_indiscreteBool :
    ¬ CountablyCompactSpace (ℕ × WithTopology Bool ⊤) := by
  intro hcc
  let U : ℕ → Set (ℕ × WithTopology Bool ⊤) := fun n ↦ Prod.fst ⁻¹' {n}
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ (isOpen_discrete {n}).preimage continuous_fst
  have hcov : (univ : Set (ℕ × WithTopology Bool ⊤)) ⊆ ⋃ n, U n :=
    fun p _ ↦ mem_iUnion.mpr ⟨p.1, rfl⟩
  rcases hcc.isCountablyCompact_univ.elim_finite_subcover hUo hcov with ⟨t, ht⟩
  let m : ℕ := t.sup id + 1
  let b₀ : WithTopology Bool ⊤ := WithTopology.toTopology (⊤ : TopologicalSpace Bool) false
  rcases mem_iUnion₂.mp (ht (mem_univ (m, b₀))) with ⟨n, hnt, hmn⟩
  have hle : n ≤ t.sup id := Finset.le_sup (f := id) hnt
  have heq : m = n := hmn
  omega

/-- There exists a nontrivial compact Hausdorff (hence countably compact and limit point compact)
topological space that is not sequentially compact, witnessed by `Set ℕ → Bool`. -/
theorem exists_nontrivial_compactSpace_not_seqCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @T2Space X t ∧ @CompactSpace X t ∧ ¬ @SeqCompactSpace X t :=
  ⟨Set ℕ → Bool, inferInstance,
    ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ Bool.false_ne_true (congrFun h ∅)⟩,
    inferInstance, inferInstance, not_seqCompactSpace_set_nat_bool⟩

/-- There exists a nontrivial Hausdorff sequentially compact, countably compact, and limit point
compact topological space that is neither Lindelöf nor compact, witnessed by
`FirstUncountableOrdinal`. -/
theorem exists_nontrivial_seqCompactSpace_not_compactSpace :
    ∃ (X : Type 1) (t : TopologicalSpace X),
      Nontrivial X ∧ @T2Space X t ∧ @SeqCompactSpace X t ∧ @CountablyCompactSpace X t ∧
        @LimitPointCompactSpace X t ∧ ¬ @LindelofSpace X t ∧ ¬ @CompactSpace X t :=
  ⟨FirstUncountableOrdinal, inferInstance, inferInstance, t2Space_firstUncountableOrdinal,
    seqCompactSpace_firstUncountableOrdinal, countablyCompactSpace_firstUncountableOrdinal,
    limitPointCompactSpace_firstUncountableOrdinal, not_lindelofSpace_firstUncountableOrdinal,
    not_compactSpace_firstUncountableOrdinal⟩

/-- There exists a nontrivial limit point compact topological space that is neither $T_1$ nor
countably compact, witnessed by `ℕ × WithTopology Bool ⊤`. -/
theorem exists_nontrivial_limitPointCompactSpace_not_countablyCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @LimitPointCompactSpace X t ∧ ¬ @T1Space X t ∧
        ¬ @CountablyCompactSpace X t :=
  ⟨ℕ × WithTopology Bool ⊤, inferInstance,
    ⟨(0, WithTopology.toTopology ⊤ false), (1, WithTopology.toTopology ⊤ false),
      fun h ↦ Nat.zero_ne_one (congrArg Prod.fst h)⟩,
    limitPointCompactSpace_nat_prod_indiscreteBool, not_t1Space_nat_prod_indiscreteBool,
    not_countablyCompactSpace_nat_prod_indiscreteBool⟩

end TopologicalSpace

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

private lemma nontrivial_Ioo_zero_one : (Ioo (0 : ℝ) 1).Nontrivial :=
  ⟨1 / 3, ⟨by norm_num, by norm_num⟩, 2 / 3, ⟨by norm_num, by norm_num⟩, by norm_num⟩

private lemma not_isCompact_Ioo_zero_one : ¬ IsCompact (Ioo (0 : ℝ) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  exact lt_irrefl (0 : ℝ) (h.isClosed.closure_eq ▸ h0).1

private lemma not_isLimitPointCompact_Ioo_zero_one : ¬ IsLimitPointCompact (Ioo (0 : ℝ) 1) :=
  fun h ↦ not_isCompact_Ioo_zero_one ((Metric.isCompact_tfae.out 4 1).mp h)

/-- There exists a nontrivial limit point compact subset of $\mathbb{R}$, witnessed by $[0, 1]$. -/
theorem exists_nontrivial_isLimitPointCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ IsLimitPointCompact s :=
  ⟨Icc (0 : ℝ) 1, ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩,
    isCompact_Icc.isLimitPointCompact⟩

/-- There exists a nontrivial subset of $\mathbb{R}$ that is not limit point compact, witnessed by
$(0, 1)$. -/
theorem exists_nontrivial_not_isLimitPointCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ ¬ IsLimitPointCompact s :=
  ⟨Ioo (0 : ℝ) 1, nontrivial_Ioo_zero_one, not_isLimitPointCompact_Ioo_zero_one⟩

/-- There exists a nontrivial limit point compact topological space, witnessed by `unitInterval`. -/
theorem exists_nontrivial_limitPointCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ @LimitPointCompactSpace X t :=
  ⟨unitInterval, inferInstance, ⟨0, 1, zero_ne_one⟩, inferInstance⟩

/-- There exists a nontrivial topological space that is not limit point compact, witnessed by
$\mathbb{R}$. -/
theorem exists_nontrivial_not_limitPointCompactSpace :
    ∃ (X : Type) (t : TopologicalSpace X), Nontrivial X ∧ ¬ @LimitPointCompactSpace X t :=
  ⟨ℝ, inferInstance, inferInstance, fun h ↦
    not_compactSpace_iff.mpr inferInstance ((Metric.compactSpace_tfae ℝ).out 4 1 |>.mp h)⟩

/-- There exists a nontrivial relatively limit point compact subset of $\mathbb{R}$ that is not
limit point compact, witnessed by $(0, 1)$. -/
theorem exists_nontrivial_isRelLimitPointCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ IsRelLimitPointCompact s ∧ ¬ IsLimitPointCompact s :=
  ⟨Ioo (0 : ℝ) 1, nontrivial_Ioo_zero_one,
    (isCompact_Icc.isLimitPointCompact.isRelLimitPointCompact).mono Ioo_subset_Icc_self,
    not_isLimitPointCompact_Ioo_zero_one⟩

/-- There exists a nontrivial subset of $\mathbb{R}$ that is not relatively limit point compact,
witnessed by `Set.univ`. -/
theorem exists_nontrivial_not_isRelLimitPointCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ ¬ IsRelLimitPointCompact s := by
  refine ⟨univ, nontrivial_univ, fun h ↦ ?_⟩
  have hcomp : CompactSpace ℝ := by
    rw [← isCompact_univ_iff]
    exact (Metric.isRelCompact_iff_isRelLimitPointCompact.mpr h).isCompact_of_isClosed isClosed_univ
  exact not_compactSpace_iff.mpr inferInstance hcomp

/-- There exists a nontrivial relatively compact subset of $\mathbb{R}$ that is not compact,
witnessed by $(0, 1)$. -/
theorem exists_nontrivial_isRelCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ IsRelCompact s ∧ ¬ IsCompact s := by
  refine ⟨Ioo (0 : ℝ) 1, nontrivial_Ioo_zero_one, ?_, not_isCompact_Ioo_zero_one⟩
  rw [isRelCompact_iff, closure_Ioo zero_ne_one]
  exact isCompact_Icc

/-- There exists a nontrivial subset of $\mathbb{R}$ that is not relatively compact, witnessed by
`Set.univ`. -/
theorem exists_nontrivial_not_isRelCompact :
    ∃ s : Set ℝ, s.Nontrivial ∧ ¬ IsRelCompact s := by
  refine ⟨univ, nontrivial_univ, fun h ↦ ?_⟩
  have hcomp : CompactSpace ℝ := isCompact_univ_iff.mp (h.isCompact_of_isClosed isClosed_univ)
  exact not_compactSpace_iff.mpr inferInstance hcomp

end Witnesses

end
