module

public import PaperLib.Dynamics.Ergodic.UniqueErgodicity
public import PaperLib.Probability.Kernel.WeakFeller
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Invariance

import PaperLib.Topology.FixedPoint.ProbabilityMeasure
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Partition Minimal Sets, Ergodic Kernel Semigroups, and Coudène–Hopf Ergodicity

Leaf-saturated topological minimality, support-minimality for ergodic Markov kernel semigroups,
strong stable leaves and Coudène–Hopf Birkhoff-average constancy and ergodicity transfer, the
conservative half-rotation counterexample on `AddCircle (1 : ℝ)`, Baxendale ergodic integral
transfer, and authentic `[Nontrivial]` witnesses on `AddCircle (1 : ℝ)` and `ℝ`.

## Main declarations

- `Dynamics.leafOf`, `Dynamics.IsLeafSaturated`, `Dynamics.IsPartitionMinimalSubset`,
  `Dynamics.IsPartitionTransitiveSet`, `Dynamics.IsPartitionMinimalSubset.eq_or_disjoint`,
  `Dynamics.isPartitionMinimalSubset_iff_forall_closure_leafOf_eq`,
  `Dynamics.isPartitionMinimalSubset_iff_isPartitionTransitiveSet`,
  `Dynamics.exists_isPartitionMinimalSubset_of_isCompact_isClosed`,
  `Dynamics.exists_isPartitionMinimalSubset_of_isCompact`.
- `ProbabilityTheory.IsKernelSemigroupErgodic`,
  `ProbabilityTheory.IsKernelSemigroupErgodic.measure_eq_zero_or_one_of_isLeafSaturated`,
  `ProbabilityTheory.IsKernelSemigroupErgodic.exists_pos_kernel_pos_of_cesaro_tendsto`,
  `ProbabilityTheory.IsKernelSemigroupErgodic.support_eq_closure_iUnion_support`,
  `ProbabilityTheory.IsKernelSemigroupErgodic.isPartitionMinimalSubset_support`,
  `ProbabilityTheory.IsKernelSemigroupErgodic.isPartitionTransitiveSet_support`,
  `Dynamics.IsPartitionMinimalSubset.support_eq_of_subset`,
  `Dynamics.IsPartitionMinimalSubset.exists_weak_limit_support_eq`.
- `Dynamics.strongStableLeaf`, `Dynamics.equivalence_strongStableRel`,
  `Dynamics.mapsTo_strongStableLeaf`, `Dynamics.eq_of_mem_strongStableLeaf_of_invariant`,
  `Dynamics.tendsto_birkhoffAverage_of_mem_strongStableLeaf`,
  `MeasureTheory.ergodic_of_strongStableLeaf_of_equivalent`,
  `AddCircle.erratum_conservative_half_shift_empty_inter`,
  `MeasureTheory.ergodic_integral_baxendale_transfer`,
  `MeasureTheory.ergodic_integral_baxendale_zero_drift`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Leaf Saturation, Partition Minimal Sets, and Transitive Sets -/

namespace Dynamics

section LeafSaturation
variable {M N : Type*} {r : M → M → Prop}

/-- The partition leaf through `x : M` determined by a relation `r : M → M → Prop`. -/
def leafOf (r : M → M → Prop) (x : M) : Set M := {y : M | r x y}

/-- Definitional expansion of `Dynamics.leafOf`. -/
lemma leafOf_def (r : M → M → Prop) (x : M) : leafOf r x = {y : M | r x y} := rfl

/-- Membership characterization of `Dynamics.leafOf`. -/
@[simp, grind =] lemma mem_leafOf_iff {x y : M} : y ∈ leafOf r x ↔ r x y := Iff.rfl

/-- Every point belongs to its own leaf when `r` is an equivalence relation. -/
lemma mem_leafOf_self (hr : Equivalence r) (x : M) : x ∈ leafOf r x := hr.refl x

/-- Related points determine identical leaves under an equivalence relation. -/
theorem leafOf_eq_of_rel (hr : Equivalence r) {x y : M} (hxy : r x y) :
    leafOf r x = leafOf r y :=
  Set.ext fun _ ↦ ⟨fun hxz ↦ hr.trans (hr.symm hxy) hxz, fun hyz ↦ hr.trans hxy hyz⟩

/-- A subset `S ⊆ M` is *leaf-saturated* with respect to `r : M → M → Prop` if `x ∈ S` and
`r x y` imply `y ∈ S`. -/
def IsLeafSaturated (r : M → M → Prop) (S : Set M) : Prop := ∀ x ∈ S, ∀ y, r x y → y ∈ S

/-- Definitional expansion of `Dynamics.IsLeafSaturated`. -/
lemma isLeafSaturated_def (r : M → M → Prop) (S : Set M) :
    IsLeafSaturated r S = (∀ x ∈ S, ∀ y, r x y → y ∈ S) := rfl

/-- Characterization of `Dynamics.IsLeafSaturated`. -/
@[simp, grind =] lemma isLeafSaturated_iff {S : Set M} :
    IsLeafSaturated r S ↔ ∀ x ∈ S, ∀ y, r x y → y ∈ S := Iff.rfl

/-- Every individual leaf of an equivalence relation is leaf-saturated. -/
theorem isLeafSaturated_leafOf (hr : Equivalence r) (x : M) :
    IsLeafSaturated r (leafOf r x) := fun _ hy _ hyz ↦ hr.trans hy hyz

/-- The empty set is leaf-saturated for every relation `r`. -/
theorem isLeafSaturated_empty (r : M → M → Prop) : IsLeafSaturated r (∅ : Set M) :=
  fun _ hx ↦ hx.elim

/-- `Set.univ` is leaf-saturated for every relation `r`. -/
theorem isLeafSaturated_univ (r : M → M → Prop) : IsLeafSaturated r (Set.univ : Set M) :=
  fun _ _ _ _ ↦ trivial

/-- Binary unions of leaf-saturated sets are leaf-saturated. -/
theorem IsLeafSaturated.union {S T : Set M} (hS : IsLeafSaturated r S) (hT : IsLeafSaturated r T) :
    IsLeafSaturated r (S ∪ T) :=
  fun _ hx _ hxy ↦ hx.elim (fun h ↦ Or.inl (hS _ h _ hxy)) (fun h ↦ Or.inr (hT _ h _ hxy))

/-- Binary intersections of leaf-saturated sets are leaf-saturated. -/
theorem IsLeafSaturated.inter {S T : Set M} (hS : IsLeafSaturated r S) (hT : IsLeafSaturated r T) :
    IsLeafSaturated r (S ∩ T) := fun _ hx _ hxy ↦ ⟨hS _ hx.1 _ hxy, hT _ hx.2 _ hxy⟩

/-- Complements of leaf-saturated sets are leaf-saturated for any equivalence relation `r`. -/
theorem IsLeafSaturated.compl (hr : Equivalence r) {S : Set M} (hS : IsLeafSaturated r S) :
    IsLeafSaturated r Sᶜ := fun _ hx _ hxy hy ↦ hx (hS _ hy _ (hr.symm hxy))

/-- Arbitrary `sUnion`s of leaf-saturated sets are leaf-saturated. -/
theorem IsLeafSaturated.sUnion {𝒞 : Set (Set M)} (h𝒞 : ∀ S ∈ 𝒞, IsLeafSaturated r S) :
    IsLeafSaturated r (⋃₀ 𝒞) := by
  rintro x ⟨S, hS𝒞, hxS⟩ y hxy; exact ⟨S, hS𝒞, h𝒞 S hS𝒞 x hxS y hxy⟩

/-- Arbitrary indexed unions of leaf-saturated sets are leaf-saturated. -/
theorem IsLeafSaturated.iUnion {ι : Sort*} {S : ι → Set M} (hS : ∀ i, IsLeafSaturated r (S i)) :
    IsLeafSaturated r (⋃ i, S i) := fun x hx y hxy ↦
  let ⟨i, hxi⟩ := mem_iUnion.mp hx; mem_iUnion.mpr ⟨i, hS i x hxi y hxy⟩

/-- Arbitrary `sInter`s of leaf-saturated sets are leaf-saturated. -/
theorem IsLeafSaturated.sInter {𝒞 : Set (Set M)} (h𝒞 : ∀ S ∈ 𝒞, IsLeafSaturated r S) :
    IsLeafSaturated r (⋂₀ 𝒞) := fun x hx y hxy S hS𝒞 ↦ h𝒞 S hS𝒞 x (hx S hS𝒞) y hxy

/-- Arbitrary indexed intersections of leaf-saturated sets are leaf-saturated. -/
theorem IsLeafSaturated.iInter {ι : Sort*} {S : ι → Set M} (hS : ∀ i, IsLeafSaturated r (S i)) :
    IsLeafSaturated r (⋂ i, S i) := by
  intro x hx y hxy; rw [mem_iInter] at hx ⊢; exact fun i ↦ hS i x (hx i) y hxy

/-- Preimages of leaf-saturated sets under relation-preserving maps are leaf-saturated. -/
theorem IsLeafSaturated.preimage {rM : M → M → Prop} {rN : N → N → Prop} {f : M → N}
    (hf : ∀ x y, rM x y → rN (f x) (f y)) {S : Set N} (hS : IsLeafSaturated rN S) :
    IsLeafSaturated rM (f ⁻¹' S) := fun x hx y hxy ↦ hS (f x) hx (f y) (hf x y hxy)

end LeafSaturation

section PartitionMinimalSets
variable {M : Type*} [TopologicalSpace M] {r : M → M → Prop} {K : Set M}

/-- A subset `K ⊆ M` is a *partition minimal set* with respect to `r : M → M → Prop` if `K` is
nonempty, closed, leaf-saturated, and contains no proper nonempty closed leaf-saturated subset. -/
def IsPartitionMinimalSubset (r : M → M → Prop) (K : Set M) : Prop :=
  K.Nonempty ∧ IsClosed K ∧ IsLeafSaturated r K ∧
    ∀ C : Set M, C ⊆ K → C.Nonempty → IsClosed C → IsLeafSaturated r C → C = K

/-- Definitional expansion of `Dynamics.IsPartitionMinimalSubset`. -/
lemma isPartitionMinimalSubset_def (r : M → M → Prop) (K : Set M) :
    IsPartitionMinimalSubset r K = (K.Nonempty ∧ IsClosed K ∧ IsLeafSaturated r K ∧
      ∀ C : Set M, C ⊆ K → C.Nonempty → IsClosed C → IsLeafSaturated r C → C = K) := rfl

/-- Characterization of `Dynamics.IsPartitionMinimalSubset`. -/
@[simp, grind =] lemma isPartitionMinimalSubset_iff :
    IsPartitionMinimalSubset r K ↔ K.Nonempty ∧ IsClosed K ∧ IsLeafSaturated r K ∧
      ∀ C : Set M, C ⊆ K → C.Nonempty → IsClosed C → IsLeafSaturated r C → C = K := Iff.rfl

/-- Nonemptiness projection of `Dynamics.IsPartitionMinimalSubset`. -/
lemma IsPartitionMinimalSubset.nonempty (hK : IsPartitionMinimalSubset r K) : K.Nonempty := hK.1

/-- Closedness projection of `Dynamics.IsPartitionMinimalSubset`. -/
lemma IsPartitionMinimalSubset.isClosed (hK : IsPartitionMinimalSubset r K) : IsClosed K := hK.2.1

/-- Leaf-saturation projection of `Dynamics.IsPartitionMinimalSubset`. -/
lemma IsPartitionMinimalSubset.isLeafSaturated (hK : IsPartitionMinimalSubset r K) :
    IsLeafSaturated r K := hK.2.2.1

/-- Minimality projection of `Dynamics.IsPartitionMinimalSubset`. -/
lemma IsPartitionMinimalSubset.eq_of_subset {C : Set M} (hK : IsPartitionMinimalSubset r K)
    (hCK : C ⊆ K) (hCne : C.Nonempty) (hCcl : IsClosed C) (hCsat : IsLeafSaturated r C) : C = K :=
  hK.2.2.2 C hCK hCne hCcl hCsat

/-- A subset `K ⊆ M` is a *partition transitive set* with respect to `r : M → M → Prop` if `K` is
a partition minimal set admitting a dense leaf `closure (leafOf r x) = K` for some `x ∈ K`. -/
def IsPartitionTransitiveSet (r : M → M → Prop) (K : Set M) : Prop :=
  IsPartitionMinimalSubset r K ∧ ∃ x ∈ K, closure (leafOf r x) = K

/-- Definitional expansion of `Dynamics.IsPartitionTransitiveSet`. -/
lemma isPartitionTransitiveSet_def (r : M → M → Prop) (K : Set M) :
    IsPartitionTransitiveSet r K =
      (IsPartitionMinimalSubset r K ∧ ∃ x ∈ K, closure (leafOf r x) = K) := rfl

/-- Characterization of `Dynamics.IsPartitionTransitiveSet`. -/
@[simp, grind =] lemma isPartitionTransitiveSet_iff :
    IsPartitionTransitiveSet r K ↔
      IsPartitionMinimalSubset r K ∧ ∃ x ∈ K, closure (leafOf r x) = K := Iff.rfl

/-- Every partition transitive set is a partition minimal set. -/
lemma IsPartitionTransitiveSet.isPartitionMinimalSubset (hK : IsPartitionTransitiveSet r K) :
    IsPartitionMinimalSubset r K := hK.1

/-- Every partition transitive set contains a point whose leaf is dense in `K`. -/
lemma IsPartitionTransitiveSet.exists_dense_leafOf (hK : IsPartitionTransitiveSet r K) :
    ∃ x ∈ K, closure (leafOf r x) = K := hK.2

/-- Two partition minimal sets `K₁, K₂ ⊆ M` are either equal or disjoint. -/
theorem IsPartitionMinimalSubset.eq_or_disjoint {K₁ K₂ : Set M}
    (h₁ : IsPartitionMinimalSubset r K₁) (h₂ : IsPartitionMinimalSubset r K₂) :
    K₁ = K₂ ∨ Disjoint K₁ K₂ := by
  by_cases hdisj : Disjoint K₁ K₂
  · exact Or.inr hdisj
  · rw [Set.not_disjoint_iff_nonempty_inter] at hdisj
    have hcl := h₁.isClosed.inter h₂.isClosed
    have hsat := h₁.isLeafSaturated.inter h₂.isLeafSaturated
    exact Or.inl ((h₁.eq_of_subset inter_subset_left hdisj hcl hsat).symm.trans
      (h₂.eq_of_subset inter_subset_right hdisj hcl hsat))

/-- Leaf-closure density characterization of `Dynamics.IsPartitionMinimalSubset`: when `r` is an
equivalence relation whose leaf closures are leaf-saturated, `K` is partition minimal iff `K` is
nonempty, closed, leaf-saturated, and every leaf in `K` is dense in `K`. -/
theorem isPartitionMinimalSubset_iff_forall_closure_leafOf_eq (hr : Equivalence r)
    (hcl_sat : ∀ x : M, IsLeafSaturated r (closure (leafOf r x))) :
    IsPartitionMinimalSubset r K ↔
      K.Nonempty ∧ IsClosed K ∧ IsLeafSaturated r K ∧ ∀ x ∈ K, closure (leafOf r x) = K := by
  constructor
  · intro hK
    exact ⟨hK.nonempty, hK.isClosed, hK.isLeafSaturated, fun x hx ↦
      hK.eq_of_subset (closure_minimal (hK.isLeafSaturated x hx) hK.isClosed)
        ⟨x, subset_closure (mem_leafOf_self hr x)⟩ isClosed_closure (hcl_sat x)⟩
  · rintro ⟨hKne, hKcl, hKsat, hdense⟩
    refine ⟨hKne, hKcl, hKsat, fun C hCK ⟨x, hxC⟩ hCcl hCsat ↦ Subset.antisymm hCK ?_⟩
    rw [← hdense x (hCK hxC)]; exact closure_minimal (hCsat x hxC) hCcl

/-- When `r` is an equivalence relation whose leaf closures are leaf-saturated, partition minimal
sets coincide with partition transitive sets. -/
theorem isPartitionMinimalSubset_iff_isPartitionTransitiveSet (hr : Equivalence r)
    (hcl_sat : ∀ x : M, IsLeafSaturated r (closure (leafOf r x))) :
    IsPartitionMinimalSubset r K ↔ IsPartitionTransitiveSet r K :=
  ⟨fun hK ↦ let ⟨x, hx⟩ := hK.nonempty
    ⟨hK, x, hx, ((isPartitionMinimalSubset_iff_forall_closure_leafOf_eq hr hcl_sat).mp hK).2.2.2
      x hx⟩, fun hK ↦ hK.isPartitionMinimalSubset⟩

/-- **Existence of partition minimal sets (general topological space)**: every nonempty compact
closed leaf-saturated subset `K ⊆ M` contains a partition minimal subset `K₀ ⊆ K`. -/
theorem exists_isPartitionMinimalSubset_of_isCompact_isClosed
    (hK : IsCompact K) (hKcl : IsClosed K) (hKne : K.Nonempty) (hKsat : IsLeafSaturated r K) :
    ∃ K₀ ⊆ K, IsPartitionMinimalSubset r K₀ := by
  let S : Set (Set M) := {C : Set M | C ⊆ K ∧ C.Nonempty ∧ IsClosed C ∧ IsLeafSaturated r C}
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hchain hcne
    have : Nonempty c := hcne.to_subtype
    have hdir : Directed (· ⊇ ·) (fun s : c ↦ (s : Set M)) := fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦
      (hchain.total hs₁ hs₂).elim (fun h ↦ ⟨⟨s₁, hs₁⟩, Subset.rfl, h⟩)
        (fun h ↦ ⟨⟨s₂, hs₂⟩, h, Subset.rfl⟩)
    have hne_inter : (⋂ s : c, (s : Set M)).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun s : c ↦ (s : Set M)) hdir (fun s ↦ (hcS s.property).2.1)
        (fun s ↦ hK.of_isClosed_subset (hcS s.property).2.2.1 (hcS s.property).1) (fun s ↦
            (hcS s.property).2.2.1)
    rcases hcne with ⟨s₀, hs₀⟩
    refine ⟨⋂ s ∈ c, s, ⟨(biInter_subset_of_mem hs₀).trans (hcS hs₀).1,
      by rwa [biInter_eq_iInter], isClosed_biInter fun s hs ↦ (hcS hs).2.2.1,
      IsLeafSaturated.iInter fun s ↦ IsLeafSaturated.iInter fun hs ↦ (hcS hs).2.2.2⟩,
      fun s hs ↦ biInter_subset_of_mem hs⟩
  rcases zorn_superset_nonempty S hzorn K ⟨Subset.rfl, hKne, hKcl, hKsat⟩ with ⟨K₀, hK₀K, hK₀min⟩
  rcases hK₀min.prop with ⟨_, hK₀ne, hK₀cl, hK₀sat⟩
  exact ⟨K₀, hK₀K, hK₀ne, hK₀cl, hK₀sat, fun C hCK₀ hCne hCcl hCsat ↦
    Subset.antisymm hCK₀ (hK₀min.le_of_le ⟨hCK₀.trans hK₀K, hCne, hCcl, hCsat⟩ hCK₀)⟩

/-- **Existence of partition minimal sets (Hausdorff space)**: in a $T_2$ space `M`, every nonempty
compact leaf-saturated subset `K ⊆ M` contains a partition minimal subset `K₀ ⊆ K`. -/
theorem exists_isPartitionMinimalSubset_of_isCompact [T2Space M]
    (hK : IsCompact K) (hKne : K.Nonempty) (hKsat : IsLeafSaturated r K) :
    ∃ K₀ ⊆ K, IsPartitionMinimalSubset r K₀ :=
  exists_isPartitionMinimalSubset_of_isCompact_isClosed hK hK.isClosed hKne hKsat

end PartitionMinimalSets
end Dynamics

/-! ### 2. Ergodic Kernel Semigroups, Support Dichotomy, and Support-Minimality -/

namespace ProbabilityTheory

section ErgodicKernelSemigroup
variable {M : Type*} [MeasurableSpace M] {κ : ℝ≥0 → Kernel M M} {μ : Measure M}

/-- A probability measure `μ` is *ergodic for a kernel semigroup* `κ : ℝ≥0 → Kernel M M` if `μ` is
invariant under every `κ t` and every measurable `κ`-almost-invariant set
(satisfying `κ t x A = A.indicator 1 x` for `μ`-a.e. `x` and all `t : ℝ≥0`) has measure `0` or
`1`. -/
def IsKernelSemigroupErgodic (κ : ℝ≥0 → Kernel M M) (μ : Measure M) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ t : ℝ≥0, (κ t).Invariant μ) ∧
    ∀ ⦃A : Set M⦄, MeasurableSet A →
      (∀ t : ℝ≥0, ∀ᵐ x ∂μ, κ t x A = A.indicator (1 : M → ℝ≥0∞) x) → μ A = 0 ∨ μ A = 1

/-- Definitional expansion of `ProbabilityTheory.IsKernelSemigroupErgodic`. -/
lemma isKernelSemigroupErgodic_def (κ : ℝ≥0 → Kernel M M) (μ : Measure M) :
    IsKernelSemigroupErgodic κ μ = (IsProbabilityMeasure μ ∧ (∀ t : ℝ≥0, (κ t).Invariant μ) ∧
      ∀ ⦃A : Set M⦄, MeasurableSet A →
        (∀ t : ℝ≥0, ∀ᵐ x ∂μ, κ t x A = A.indicator (1 : M → ℝ≥0∞) x) → μ A = 0 ∨ μ A = 1) := rfl

/-- Characterization of `ProbabilityTheory.IsKernelSemigroupErgodic`. -/
@[simp, grind =] lemma isKernelSemigroupErgodic_iff :
    IsKernelSemigroupErgodic κ μ ↔ IsProbabilityMeasure μ ∧ (∀ t : ℝ≥0, (κ t).Invariant μ) ∧
      ∀ ⦃A : Set M⦄, MeasurableSet A →
        (∀ t : ℝ≥0, ∀ᵐ x ∂μ, κ t x A = A.indicator (1 : M → ℝ≥0∞) x) → μ A = 0 ∨ μ A = 1 := Iff.rfl

/-- Probability-measure projection of `ProbabilityTheory.IsKernelSemigroupErgodic`. -/
lemma IsKernelSemigroupErgodic.isProbabilityMeasure (hμ : IsKernelSemigroupErgodic κ μ) :
    IsProbabilityMeasure μ := hμ.1

/-- Kernel-invariance projection of `ProbabilityTheory.IsKernelSemigroupErgodic`. -/
lemma IsKernelSemigroupErgodic.invariant (hμ : IsKernelSemigroupErgodic κ μ) (t : ℝ≥0) :
    (κ t).Invariant μ := hμ.2.1 t

/-- Zero-one law projection of `ProbabilityTheory.IsKernelSemigroupErgodic`. -/
lemma IsKernelSemigroupErgodic.measure_eq_zero_or_one (hμ : IsKernelSemigroupErgodic κ μ)
    {A : Set M} (hA : MeasurableSet A)
    (hinv : ∀ t : ℝ≥0, ∀ᵐ x ∂μ, κ t x A = A.indicator (1 : M → ℝ≥0∞) x) :
    μ A = 0 ∨ μ A = 1 := hμ.2.2 hA hinv

/-- One-sided almost-sure absorption implies two-sided almost-sure absorption under a finite
`κ`-invariant measure. -/
theorem ae_kernel_apply_eq_indicator_of_ae_mem {κ : Kernel M M} [IsFiniteMeasure μ]
    (hinv : κ.Invariant μ) {A : Set M} (hA : MeasurableSet A)
    (hmem : ∀ᵐ x ∂μ, x ∈ A → κ x A = 1) :
    ∀ᵐ x ∂μ, κ x A = A.indicator (1 : M → ℝ≥0∞) x := by
  have hinv_A : ∫⁻ x, κ x A ∂μ = μ A := by rw [← Measure.bind_apply hA κ.aemeasurable, hinv.def]
  have hon_A : ∫⁻ x in A, κ x A ∂μ = μ A := by
    rw [setLIntegral_congr_fun_ae hA (by filter_upwards [hmem] with x hx hAx using hx hAx),
      setLIntegral_one]
  have hsplit : ∫⁻ x in Aᶜ, κ x A ∂μ + μ A = 0 + μ A := by
    rw [zero_add]; nth_rw 1 [← hon_A]; rw [add_comm, lintegral_add_compl _ hA, hinv_A]
  have hnot : ∀ᵐ x ∂μ, x ∉ A → κ x A = 0 := by
    filter_upwards [(setLIntegral_eq_zero_iff hA.compl (κ.measurable_coe hA)).mp
      ((ENNReal.add_left_inj (measure_ne_top μ A)).mp hsplit)] with x hx hnot using hx hnot
  filter_upwards [hmem, hnot] with x hx₁ hx₂
  by_cases hAx : x ∈ A <;> simp [hAx, hx₁, hx₂]

/-- **Leaf-saturated 0–1 law**: if `μ` is ergodic for a foliated Markov kernel semigroup `κ`
(`κ t x (leafOf r x) = 1` for every `t` and `μ`-a.e. `x`), then every measurable leaf-saturated
set `S` satisfies `μ S = 0` or `μ S = 1`. -/
theorem IsKernelSemigroupErgodic.measure_eq_zero_or_one_of_isLeafSaturated
    {r : M → M → Prop} [∀ t, IsMarkovKernel (κ t)] (hμ : IsKernelSemigroupErgodic κ μ)
    (hfol : ∀ t : ℝ≥0, ∀ᵐ x ∂μ, κ t x (Dynamics.leafOf r x) = 1)
    {S : Set M} (hSm : MeasurableSet S) (hSsat : Dynamics.IsLeafSaturated r S) :
    μ S = 0 ∨ μ S = 1 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine hμ.measure_eq_zero_or_one hSm fun t ↦
    ae_kernel_apply_eq_indicator_of_ae_mem (hμ.invariant t) hSm ?_
  filter_upwards [hfol t] with x hx hxS
  exact le_antisymm (prob_le_one (μ := κ t x)) (hx ▸ measure_mono (hSsat x hxS))

/-- **Cesàro positivity**: if the continuous-time Cesàro averages
`T⁻¹ * ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) x).real U` converge to `μ.real U` as `T → ∞` and
`0 < μ U`, then there exists `t > 0` with `0 < κ t x U`. -/
theorem IsKernelSemigroupErgodic.exists_pos_kernel_pos_of_cesaro_tendsto
    (hμ : IsKernelSemigroupErgodic κ μ) {x : M} {U : Set M}
    (hces : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) x).real U)
      atTop (𝓝 (μ.real U)))
    (hUpos : 0 < μ U) : ∃ t : ℝ≥0, 0 < t ∧ 0 < κ t x U := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hreal_pos : 0 < μ.real U := ENNReal.toReal_pos hUpos.ne' (measure_ne_top μ U)
  rcases ((eventually_gt_atTop (0 : ℝ)).and
    (hces.eventually (Ioi_mem_nhds hreal_pos))).exists with ⟨T, hTpos, hint_pos⟩
  have hIpos : 0 < ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) x).real U :=
    pos_of_mul_pos_right hint_pos (inv_nonneg.mpr hTpos.le)
  by_contra hnone; push Not at hnone
  have hzero : ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) x).real U = 0 := by
    have hcongr : Set.EqOn (fun s : ℝ ↦ (κ (Real.toNNReal s) x).real U) (fun _ ↦ 0)
        (Set.Ioc 0 T) := fun s hs ↦ by
      have hle0 : κ (Real.toNNReal s) x U = 0 :=
        le_antisymm (hnone (Real.toNNReal s) (Real.toNNReal_pos.mpr hs.1)) bot_le
      simp [measureReal_def, hle0]
    rw [intervalIntegral.integral_of_le hTpos.le, setIntegral_congr_fun measurableSet_Ioc hcongr,
      integral_zero]
  linarith

section SupportMinimality
variable [TopologicalSpace M]

/-- **Cesàro support identity**: if at `x : M` every positive-time kernel support
`(κ t x).support` is contained in `μ.support` and open sets satisfy the Cesàro limit
`T⁻¹ * ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) x).real U → μ.real U`, then
`μ.support = closure (⋃ (t : ℝ≥0) (_ : 0 < t), (κ t x).support)`. -/
theorem IsKernelSemigroupErgodic.support_eq_closure_iUnion_support
    [HereditarilyLindelofSpace M] (hμ : IsKernelSemigroupErgodic κ μ)
    {x : M} (hsub : ∀ t : ℝ≥0, 0 < t → (κ t x).support ⊆ μ.support)
    (hces : ∀ U : Set M, IsOpen U →
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) x).real U)
        atTop (𝓝 (μ.real U))) :
    μ.support = closure (⋃ (t : ℝ≥0) (_ : 0 < t), (κ t x).support) := by
  refine Subset.antisymm ?_ (closure_minimal (iUnion₂_subset hsub) Measure.isClosed_support)
  intro y hy; rw [mem_closure_iff]; intro U hUopen hyU
  have hUpos : 0 < μ U := by rw [Measure.support_eq_forall_isOpen] at hy; exact hy U hyU hUopen
  obtain ⟨t, htpos, hκpos⟩ := hμ.exists_pos_kernel_pos_of_cesaro_tendsto (hces U hUopen) hUpos
  obtain ⟨z, hzU, hzsupp⟩ := Measure.nonempty_inter_support_of_pos hκpos
  exact ⟨z, hzU, mem_iUnion₂.mpr ⟨t, htpos, hzsupp⟩⟩

/-- **Almost-everywhere leaf-closure support identity**: for an ergodic probability measure `μ` of
a foliated kernel semigroup `κ` with leaf-saturated support, if `μ`-a.e. `x` satisfies
`(κ t x).support = closure (leafOf r x)` for all `t > 0` and open-set Cesàro convergence to `μ`,
then `μ`-a.e. `x` lies in `μ.support` and satisfies
`μ.support = closure (⋃ (t : ℝ≥0) (_ : 0 < t), (κ t x).support) = closure (leafOf r x)`. -/
theorem IsKernelSemigroupErgodic.ae_support_eq_closure_leafOf
    [HereditarilyLindelofSpace M] {r : M → M → Prop} (hμ : IsKernelSemigroupErgodic κ μ)
    (hsupp_sat : Dynamics.IsLeafSaturated r μ.support)
    (hae : ∀ᵐ x ∂μ,
      (∀ t : ℝ≥0, 0 < t → (κ t x).support = closure (Dynamics.leafOf r x)) ∧
      (∀ U : Set M, IsOpen U →
        Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) x).real U)
          atTop (𝓝 (μ.real U)))) :
    ∀ᵐ x ∂μ, x ∈ μ.support ∧
      μ.support = closure (⋃ (t : ℝ≥0) (_ : 0 < t), (κ t x).support) ∧
      μ.support = closure (Dynamics.leafOf r x) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  filter_upwards [Measure.support_mem_ae (μ := μ), hae] with x hx ⟨hksupp, hces⟩
  have hsub : ∀ t : ℝ≥0, 0 < t → (κ t x).support ⊆ μ.support := fun t ht ↦
    hksupp t ht ▸ closure_minimal (hsupp_sat x hx) Measure.isClosed_support
  have hEq8 := hμ.support_eq_closure_iUnion_support hsub hces
  have hunion : (⋃ (t : ℝ≥0) (_ : 0 < t), (κ t x).support) = closure (Dynamics.leafOf r x) := by
    ext z; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ hksupp t ht ▸ hz,
      fun hz ↦ ⟨1, zero_lt_one, (hksupp 1 zero_lt_one).symm ▸ hz⟩⟩
  exact ⟨hx, hEq8, by rw [hEq8, hunion, closure_closure]⟩

/-- **Existence of a dense leaf in the support of an ergodic measure**: under the `μ`-a.e.
Cesàro and leaf-closure kernel-support hypotheses, `μ.support` contains a point `x` whose leaf
closure equals `μ.support`. -/
theorem IsKernelSemigroupErgodic.exists_dense_leafOf_support
    [HereditarilyLindelofSpace M] {r : M → M → Prop} (hμ : IsKernelSemigroupErgodic κ μ)
    (hsupp_sat : Dynamics.IsLeafSaturated r μ.support)
    (hae : ∀ᵐ x ∂μ,
      (∀ t : ℝ≥0, 0 < t → (κ t x).support = closure (Dynamics.leafOf r x)) ∧
      (∀ U : Set M, IsOpen U →
        Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) x).real U)
          atTop (𝓝 (μ.real U)))) :
    ∃ x ∈ μ.support, closure (Dynamics.leafOf r x) = μ.support := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : (ae μ).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x, hx, _, hcl⟩ := (hμ.ae_support_eq_closure_leafOf hsupp_sat hae).exists
  exact ⟨x, hx, hcl.symm⟩

/-- **Support minimality (from the 0–1 law and no null closed leaf-saturated subsets)**: on a
hereditarily Lindelöf Borel space, if `μ` is ergodic for a leafwise Markov kernel semigroup `κ`
whose leaf-saturated support `μ.support` contains no proper nonempty closed leaf-saturated
`μ`-null subset, then `μ.support` is a partition minimal set. -/
theorem IsKernelSemigroupErgodic.isPartitionMinimalSubset_support_of_no_null_subset
    [HereditarilyLindelofSpace M] [OpensMeasurableSpace M] {r : M → M → Prop}
    [∀ t, IsMarkovKernel (κ t)] (hμ : IsKernelSemigroupErgodic κ μ)
    (hfol : ∀ t : ℝ≥0, ∀ᵐ x ∂μ, κ t x (Dynamics.leafOf r x) = 1)
    (hsupp_sat : Dynamics.IsLeafSaturated r μ.support)
    (hno_null : ∀ C : Set M, C ⊆ μ.support → C.Nonempty → IsClosed C →
      Dynamics.IsLeafSaturated r C → μ C ≠ 0) :
    Dynamics.IsPartitionMinimalSubset r μ.support := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine ⟨Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ), Measure.isClosed_support,
    hsupp_sat, fun C hCK hCne hCcl hCsat ↦ Subset.antisymm hCK ?_⟩
  rcases hμ.measure_eq_zero_or_one_of_isLeafSaturated hfol hCcl.measurableSet hCsat with h0 | h1
  · exact absurd h0 (hno_null C hCK hCne hCcl hCsat)
  · exact Measure.support_subset_of_isClosed hCcl
      (mem_ae_iff.mpr ((prob_compl_eq_zero_iff hCcl.measurableSet).mpr h1))

/-- **Support minimality (everywhere Cesàro specialization)**: if `μ` is ergodic for a foliated
Markov kernel semigroup `κ` whose support `μ.support` is leaf-saturated and whose positive-time
transition kernels at every `y ∈ μ.support` satisfy `(κ t y).support = closure (leafOf r y)` and
the Cesàro limit on open sets, then `μ.support` is a partition minimal set (provided leaf closures
are leaf-saturated). -/
theorem IsKernelSemigroupErgodic.isPartitionMinimalSubset_support
    [HereditarilyLindelofSpace M] {r : M → M → Prop} (hr : Equivalence r)
    (hcl_sat : ∀ y : M, Dynamics.IsLeafSaturated r (closure (Dynamics.leafOf r y)))
    (hμ : IsKernelSemigroupErgodic κ μ)
    (hsupp_sat : Dynamics.IsLeafSaturated r μ.support)
    (hpoint : ∀ y ∈ μ.support,
      (∀ t : ℝ≥0, 0 < t → (κ t y).support = closure (Dynamics.leafOf r y)) ∧
      (∀ U : Set M, IsOpen U →
        Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) y).real U)
          atTop (𝓝 (μ.real U)))) :
    Dynamics.IsPartitionMinimalSubset r μ.support := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [Dynamics.isPartitionMinimalSubset_iff_forall_closure_leafOf_eq hr hcl_sat]
  refine ⟨Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ), Measure.isClosed_support,
    hsupp_sat, fun y hy ↦ ?_⟩
  obtain ⟨hksupp, hces⟩ := hpoint y hy
  have hEq8 := hμ.support_eq_closure_iUnion_support
    (fun t ht ↦ hksupp t ht ▸ closure_minimal (hsupp_sat y hy) Measure.isClosed_support) hces
  have hunion : (⋃ (t : ℝ≥0) (_ : 0 < t), (κ t y).support) = closure (Dynamics.leafOf r y) := by
    ext z; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ hksupp t ht ▸ hz,
      fun hz ↦ ⟨1, zero_lt_one, (hksupp 1 zero_lt_one).symm ▸ hz⟩⟩
  rw [hEq8, hunion, closure_closure]

/-- **Support transitivity (everywhere Cesàro specialization)**: under the hypotheses of
`IsKernelSemigroupErgodic.isPartitionMinimalSubset_support`, `μ.support` is a partition transitive
set. -/
theorem IsKernelSemigroupErgodic.isPartitionTransitiveSet_support
    [HereditarilyLindelofSpace M] {r : M → M → Prop} (hr : Equivalence r)
    (hcl_sat : ∀ y : M, Dynamics.IsLeafSaturated r (closure (Dynamics.leafOf r y)))
    (hμ : IsKernelSemigroupErgodic κ μ)
    (hsupp_sat : Dynamics.IsLeafSaturated r μ.support)
    (hpoint : ∀ y ∈ μ.support,
      (∀ t : ℝ≥0, 0 < t → (κ t y).support = closure (Dynamics.leafOf r y)) ∧
      (∀ U : Set M, IsOpen U →
        Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, (κ (Real.toNNReal s) y).real U)
          atTop (𝓝 (μ.real U)))) :
    Dynamics.IsPartitionTransitiveSet r μ.support :=
  (Dynamics.isPartitionMinimalSubset_iff_isPartitionTransitiveSet hr hcl_sat).mp
    (hμ.isPartitionMinimalSubset_support hr hcl_sat hsupp_sat hpoint)

end SupportMinimality

section ErgodicExtremePoints

open scoped BoundedContinuousFunction

/-- Any `κ`-almost-invariant measurable set `A` preserves kernel invariance upon restriction
`μ.restrict A`. -/
theorem kernel_invariant_restrict_of_ae_indicator {κ : Kernel M M} [IsMarkovKernel κ]
    {μ : Measure M} (hinv : κ.Invariant μ) {A : Set M} (hA : MeasurableSet A)
    (hAinv : ∀ᵐ x ∂μ, κ x A = A.indicator (1 : M → ℝ≥0∞) x) :
    κ.Invariant (μ.restrict A) := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, Measure.restrict_apply hs]
  have h1 : ∀ᵐ x ∂μ, x ∈ A → κ x (s ∩ A) = κ x s := by
    filter_upwards [hAinv] with x hx hxA
    have hκA : κ x A = 1 := by simpa [hxA] using hx
    have hκAc : κ x Aᶜ = 0 := (prob_compl_eq_zero_iff hA).mpr hκA
    have hzero : κ x (s \ A) = 0 := measure_mono_null (Set.sdiff_subset_compl s A) hκAc
    rw [← measure_inter_add_sdiff s hA, hzero, add_zero]
  have h2 : ∀ᵐ x ∂μ, x ∈ Aᶜ → κ x (s ∩ A) = 0 := by
    filter_upwards [hAinv] with x hx hxAc
    have hnotA : x ∉ A := hxAc
    have hκA : κ x A = 0 := by simpa [hnotA] using hx
    exact measure_mono_null Set.inter_subset_right hκA
  have h_eq : ∫⁻ x in A, κ x s ∂μ = ∫⁻ x in A, κ x (s ∩ A) ∂μ :=
    setLIntegral_congr_fun_ae hA (by filter_upwards [h1] with x hx hxA using (hx hxA).symm)
  have h_compl : ∫⁻ x in Aᶜ, κ x (s ∩ A) ∂μ = 0 := by
    rw [setLIntegral_congr_fun_ae hA.compl h2, lintegral_zero]
  rw [h_eq, ← add_zero (∫⁻ x in A, κ x (s ∩ A) ∂μ), ← h_compl, lintegral_add_compl _ hA,
    ← Measure.bind_apply (hs.inter hA) κ.aemeasurable, hinv.def]

/-- **Extreme-point characterization of ergodicity (sufficient direction)**: if `μ` is an extreme
point of the convex set of `κ`-invariant probability measures concentrated on a set `K` (in the
sense that `μ` cannot be written as a strict convex combination of two distinct `κ`-invariant
probability measures concentrated on `K`), then `μ` is ergodic for `κ`. -/
theorem isKernelSemigroupErgodic_of_extreme [∀ t, IsMarkovKernel (κ t)]
    {K : Set M} {μ : Measure M} [IsProbabilityMeasure μ]
    (hinv : ∀ t : ℝ≥0, (κ t).Invariant μ) (hμK : μ Kᶜ = 0)
    (hext : ∀ (ν₁ ν₂ : Measure M) (_ : IsProbabilityMeasure ν₁) (_ : IsProbabilityMeasure ν₂),
      (∀ t : ℝ≥0, (κ t).Invariant ν₁) → (∀ t : ℝ≥0, (κ t).Invariant ν₂) →
      ν₁ Kᶜ = 0 → ν₂ Kᶜ = 0 →
      ∀ (a b : ℝ≥0), 0 < a → 0 < b → a + b = 1 →
        a • ν₁ + b • ν₂ = μ → ν₁ = μ) :
    IsKernelSemigroupErgodic κ μ := by
  refine ⟨inferInstance, hinv, fun A hAm hAinv ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hA0, hA1⟩ := hnot
  have hAc_ne : μ Aᶜ ≠ 0 := fun h0 ↦ hA1 ((prob_compl_eq_zero_iff hAm).mp h0)
  have hA_ne_top : μ A ≠ ∞ := measure_ne_top μ A
  have hAc_ne_top : μ Aᶜ ≠ ∞ := measure_ne_top μ Aᶜ
  let a : ℝ≥0 := (μ A).toNNReal
  let b : ℝ≥0 := (μ Aᶜ).toNNReal
  have ha_coe : (a : ℝ≥0∞) = μ A := ENNReal.coe_toNNReal hA_ne_top
  have hb_coe : (b : ℝ≥0∞) = μ Aᶜ := ENNReal.coe_toNNReal hAc_ne_top
  have ha_pos : 0 < a := ENNReal.toNNReal_pos hA0 hA_ne_top
  have hb_pos : 0 < b := ENNReal.toNNReal_pos hAc_ne hAc_ne_top
  have hab : a + b = 1 := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ENNReal.coe_one, ha_coe, hb_coe,
      measure_add_measure_compl hAm, measure_univ]
  let ν₁ : Measure M := (μ A)⁻¹ • μ.restrict A
  let ν₂ : Measure M := (μ Aᶜ)⁻¹ • μ.restrict Aᶜ
  have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
    simp only [ν₁, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hA0 hA_ne_top⟩
  have hν₂_prob : IsProbabilityMeasure ν₂ := ⟨by
    simp only [ν₂, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hAc_ne hAc_ne_top⟩
  have hAc_inv : ∀ t : ℝ≥0, ∀ᵐ x ∂μ, κ t x Aᶜ = Aᶜ.indicator (1 : M → ℝ≥0∞) x := fun t ↦ by
    filter_upwards [hAinv t] with x hx
    by_cases hxA : x ∈ A
    · have h1 : κ t x A = 1 := by simpa [hxA] using hx
      simp [hxA, (prob_compl_eq_zero_iff hAm).mpr h1]
    · have h0 : κ t x A = 0 := by simpa [hxA] using hx
      have h1 : κ t x Aᶜ = 1 := by
        have := measure_add_measure_compl (μ := κ t x) hAm
        rw [h0, zero_add, measure_univ] at this
        exact this
      simp [hxA, h1]
  have hν₁_inv : ∀ t : ℝ≥0, (κ t).Invariant ν₁ := fun t ↦ by
    change (κ t) ∘ₘ ((μ A)⁻¹ • μ.restrict A) = (μ A)⁻¹ • μ.restrict A
    rw [Measure.comp_smul]
    congr 1
    exact kernel_invariant_restrict_of_ae_indicator (hinv t) hAm (hAinv t)
  have hν₂_inv : ∀ t : ℝ≥0, (κ t).Invariant ν₂ := fun t ↦ by
    change (κ t) ∘ₘ ((μ Aᶜ)⁻¹ • μ.restrict Aᶜ) = (μ Aᶜ)⁻¹ • μ.restrict Aᶜ
    rw [Measure.comp_smul]
    congr 1
    exact kernel_invariant_restrict_of_ae_indicator (hinv t) hAm.compl (hAc_inv t)
  have hν₁_K : ν₁ Kᶜ = 0 := by
    have hrest : (μ.restrict A) Kᶜ = 0 := by
      rw [Measure.restrict_apply' hAm]
      exact measure_mono_null Set.inter_subset_left hμK
    simp only [ν₁, smul_apply, smul_eq_mul, hrest, mul_zero]
  have hν₂_K : ν₂ Kᶜ = 0 := by
    have hrest : (μ.restrict Aᶜ) Kᶜ = 0 := by
      rw [Measure.restrict_apply' hAm.compl]
      exact measure_mono_null Set.inter_subset_left hμK
    simp only [ν₂, smul_apply, smul_eq_mul, hrest, mul_zero]
  have hcomb : a • ν₁ + b • ν₂ = μ := by
    ext s hs
    rw [add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply]
    simp only [ν₁, ν₂, smul_apply, smul_eq_mul, ha_coe, hb_coe, ← mul_assoc,
      ENNReal.mul_inv_cancel hA0 hA_ne_top, ENNReal.mul_inv_cancel hAc_ne hAc_ne_top, one_mul,
      Measure.restrict_apply hs]
    rw [← measure_union (Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      disjoint_compl_right) (hs.inter hAm.compl), ← Set.inter_union_distrib_left,
      Set.union_compl_self, Set.inter_univ]
  have hν₁_eq : ν₁ = μ :=
    hext ν₁ ν₂ hν₁_prob hν₂_prob hν₁_inv hν₂_inv hν₁_K hν₂_K a b ha_pos hb_pos hab hcomb
  have hμA_one : μ A = 1 := by
    have h1 := congrArg (fun m : Measure M ↦ m A) hν₁_eq
    simp only [ν₁, smul_apply, smul_eq_mul, Measure.restrict_apply hAm,
      Set.inter_self, ENNReal.inv_mul_cancel hA0 hA_ne_top] at h1
    exact h1.symm
  exact hA1 hμA_one

/-- **Krein–Milman existence of an ergodic invariant probability measure on a compact closed set**:
on a Hausdorff Borel space `M` satisfying `HasOuterApproxClosed M`, let `K ⊆ M` be a compact closed
set and `κ` a family of weakly Feller Markov kernels. If there exists at least one `κ`-invariant
probability measure concentrated on `K`, then there exists an **ergodic** `κ`-invariant probability
measure `μ` concentrated on `K` (`IsKernelSemigroupErgodic κ μ` and `(μ : Measure M) Kᶜ = 0`). -/
theorem exists_isKernelSemigroupErgodic_of_exists_invariant
    [TopologicalSpace M] [T2Space M] [HasOuterApproxClosed M] [BorelSpace M]
    {κ : ℝ≥0 → Kernel M M} [∀ t, IsMarkovKernel (κ t)]
    (hWF : ∀ t : ℝ≥0, IsWeakFellerKernel (κ t))
    {K : Set M} (hK_cpt : IsCompact K)
    {μ₀ : ProbabilityMeasure M} (hμ₀_inv : ∀ t : ℝ≥0, (κ t).Invariant (μ₀ : Measure M))
    (hμ₀_K : (μ₀ : Measure M) Kᶜ = 0) :
    ∃ μ : ProbabilityMeasure M,
      IsKernelSemigroupErgodic κ (μ : Measure M) ∧ (μ : Measure M) Kᶜ = 0 := by
  let S_K : Set (ProbabilityMeasure M) := {ρ | ∀ _ : ℕ, ρ Kᶜ ≤ (0 : ℝ≥0)}
  let S : Set (ProbabilityMeasure M) :=
    {ρ : ProbabilityMeasure M | (∀ t : ℝ≥0, (κ t).Invariant (ρ : Measure M)) ∧
      (ρ : Measure M) Kᶜ = 0}
  have hSK_cpt : IsCompact S_K :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (K := fun _ ↦ K) (u := fun _ ↦ 0) tendsto_const_nhds (fun _ ↦ hK_cpt) (Or.inr monotone_const)
  have hbind_int : ∀ (t : ℝ≥0) (ρ : ProbabilityMeasure M) (f : M →ᵇ ℝ),
      ∫ x, (∫ y, f y ∂(κ t x)) ∂(ρ : Measure M) = ∫ y, f y ∂((ρ : Measure M).bind (κ t)) := by
    intro t ρ f
    rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
    · simp [Kernel.const_apply]
    · rw [← Measure.comp_eq_comp_const_apply]; exact f.integrable _
  have hS_eq : S = S_K ∩ ⋂ (t : ℝ≥0) (f : M →ᵇ ℝ),
      {ρ : ProbabilityMeasure M |
        ∫ x, (∫ y, f y ∂(κ t x)) ∂(ρ : Measure M) = ∫ x, f x ∂(ρ : Measure M)} := by
    ext ρ
    simp only [S, S_K, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hinv, hK0⟩
      refine ⟨fun _ ↦ by
        rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hK0]; simp,
        fun t f ↦ by rw [hbind_int t ρ f, (hinv t).def]⟩
    · rintro ⟨hK0, hEq⟩
      refine ⟨fun t ↦ ?_, le_antisymm (by
        simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
          ENNReal.coe_le_coe.mpr (hK0 0)) bot_le⟩
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
      rw [← hEq t f, hbind_int t ρ f]
  have hS_closed_inv : IsClosed (⋂ (t : ℝ≥0) (f : M →ᵇ ℝ),
      {ρ : ProbabilityMeasure M |
        ∫ x, (∫ y, f y ∂(κ t x)) ∂(ρ : Measure M) = ∫ x, f x ∂(ρ : Measure M)}) := by
    refine isClosed_iInter fun t ↦ isClosed_iInter fun f ↦ ?_
    let Tf : M →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ ∫ y, f y ∂(κ t x), (hWF t).continuous_integral f⟩ (2 * ‖f‖) fun x y ↦ by
        have hb : ∀ z, ‖∫ w, f w ∂(κ t z)‖ ≤ ‖f‖ := fun z ↦ by
          have := norm_integral_le_of_norm_le_const (μ := κ t z) (C := ‖f‖)
            (ae_of_all _ fun w ↦ f.norm_coe_le_norm w)
          simpa using this
        calc dist (∫ w, f w ∂(κ t x)) (∫ w, f w ∂(κ t y))
            ≤ ‖∫ w, f w ∂(κ t x)‖ + ‖∫ w, f w ∂(κ t y)‖ := dist_le_norm_add_norm _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (hb x) (hb y)
          _ = 2 * ‖f‖ := (two_mul _).symm
    exact isClosed_eq (ProbabilityMeasure.continuous_integral Tf)
      (ProbabilityMeasure.continuous_integral f)
  have hS_cpt : IsCompact S := by
    rw [hS_eq]; exact hSK_cpt.inter_right hS_closed_inv
  have hS_ne : S.Nonempty := ⟨μ₀, hμ₀_inv, hμ₀_K⟩
  have : LocallyConvexSpace ℝ (WeakDual ℝ (M →ᵇ ℝ)) := weakDual_locallyConvexSpace (M →ᵇ ℝ)
  have hImg_cpt : IsCompact (ProbabilityMeasure.toWeakDualBCF '' S) :=
    hS_cpt.image continuous_toWeakDualBCF
  obtain ⟨φ, ⟨μ, hμS, rfl⟩, hμ_ext⟩ := hImg_cpt.extremePoints_nonempty (hS_ne.image _)
  refine ⟨μ, isKernelSemigroupErgodic_of_extreme hμS.1 hμS.2 ?_, hμS.2⟩
  intro ν₁ ν₂ hν₁p hν₂p hν₁i hν₂i hν₁K hν₂K a b ha hb hab hcomb
  let ρ₁ : ProbabilityMeasure M := ⟨ν₁, hν₁p⟩
  let ρ₂ : ProbabilityMeasure M := ⟨ν₂, hν₂p⟩
  have hρ₁S : ρ₁ ∈ S := ⟨hν₁i, hν₁K⟩
  have hρ₂S : ρ₂ ∈ S := ⟨hν₂i, hν₂K⟩
  have hmem_seg : μ.toWeakDualBCF ∈ openSegment ℝ ρ₁.toWeakDualBCF ρ₂.toWeakDualBCF := by
    refine ⟨(a : ℝ), (b : ℝ), by exact_mod_cast ha, by exact_mod_cast hb,
      by exact_mod_cast hab, WeakDual.toStrongDual.injective ?_⟩
    ext f
    simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
      ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul]
    rw [← hcomb]
    have hint₁ : Integrable f (a • ν₁) :=
      (f.integrable ν₁).smul_measure ENNReal.coe_ne_top
    have hint₂ : Integrable f (b • ν₂) :=
      (f.integrable ν₂).smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure]
    rfl
  have heq_dual : ρ₁.toWeakDualBCF = μ.toWeakDualBCF :=
    hμ_ext ⟨ρ₁, hρ₁S, rfl⟩ ⟨ρ₂, hρ₂S, rfl⟩ hmem_seg
  exact congrArg Subtype.val (injective_toWeakDualBCF heq_dual)

end ErgodicExtremePoints
end ErgodicKernelSemigroup
end ProbabilityTheory

namespace Dynamics

section MinimalSetMeasures
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M]

/-- **Support equality on a partition minimal set**: if `K` is a partition minimal set and `μ` is a
probability measure with leaf-saturated support `μ.support ⊆ K` on a hereditarily Lindelöf space,
then `μ.support = K`. -/
theorem IsPartitionMinimalSubset.support_eq_of_subset [HereditarilyLindelofSpace M]
    {r : M → M → Prop} {K : Set M} (hK : IsPartitionMinimalSubset r K)
    {μ : Measure M} [IsProbabilityMeasure μ] (hsub : μ.support ⊆ K)
    (hsat : IsLeafSaturated r μ.support) : μ.support = K :=
  hK.eq_of_subset hsub (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ))
    Measure.isClosed_support hsat

/-- **Compact existence via weak cluster point**: on a Hausdorff Borel hereditarily Lindelöf space,
if `K` is a compact partition minimal set and `ν : ℕ → ProbabilityMeasure M` is a sequence of
probability measures supported in `K`, then `ν` admits a weak cluster point `μ` with
`μ.support ⊆ K`; moreover, whenever `μ.support` is leaf-saturated, `μ.support = K`. -/
theorem IsPartitionMinimalSubset.exists_weak_limit_support_eq [T2Space M] [BorelSpace M]
    [HereditarilyLindelofSpace M] {r : M → M → Prop} {K : Set M}
    (hK : IsPartitionMinimalSubset r K) (hK_cpt : IsCompact K)
    (ν : ℕ → ProbabilityMeasure M) (hνK : ∀ n : ℕ, (ν n : Measure M) Kᶜ = 0) :
    ∃ μ : ProbabilityMeasure M,
      MapClusterPt μ atTop ν ∧ (μ : Measure M).support ⊆ K ∧
        (IsLeafSaturated r (μ : Measure M).support → (μ : Measure M).support = K) := by
  have hS_cpt : IsCompact {ρ : ProbabilityMeasure M | ∀ _ : ℕ, ρ Kᶜ ≤ (0 : ℝ≥0)} :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (K := fun _ ↦ K) (u := fun _ ↦ 0) tendsto_const_nhds (fun _ ↦ hK_cpt) (Or.inr monotone_const)
  have hmem : ∀ n : ℕ, ν n ∈ {ρ : ProbabilityMeasure M | ∀ _ : ℕ, ρ Kᶜ ≤ (0 : ℝ≥0)} := fun n _ ↦ by
    rw [← ENNReal.coe_le_coe, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hνK n]; simp
  obtain ⟨μ, hμK, hcl⟩ := hS_cpt.exists_mapClusterPt (f := atTop) (u := ν)
    (tendsto_principal.mpr (Eventually.of_forall hmem))
  have hμ_zero : (μ : Measure M) Kᶜ = 0 := le_antisymm (by
    simpa [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using
      ENNReal.coe_le_coe.mpr (hμK 0)) bot_le
  have hsupp_sub : (μ : Measure M).support ⊆ K :=
    Measure.support_subset_of_isClosed hK.isClosed (mem_ae_iff.mpr hμ_zero)
  exact ⟨μ, hcl, hsupp_sub, fun hsat ↦ hK.support_eq_of_subset hsupp_sub hsat⟩

end MinimalSetMeasures

/-! ### 3. Strong Stable Leaves, Coudène–Hopf Ergodicity, and Erratum Witness -/

section StrongStableLeaves
variable {M : Type*} [PseudoMetricSpace M]

/-- The *strong stable leaf* through `x : M` for a self-map `φ : M → M`:
`L_x = {y ∈ M | dist (φ^[n] x) (φ^[n] y) → 0 as n → ∞}`. -/
def strongStableLeaf (φ : M → M) (x : M) : Set M :=
  {y : M | Tendsto (fun n : ℕ ↦ dist (φ^[n] x) (φ^[n] y)) atTop (𝓝 0)}

/-- Definitional expansion of `Dynamics.strongStableLeaf`. -/
lemma strongStableLeaf_def (φ : M → M) (x : M) :
    strongStableLeaf φ x =
      {y : M | Tendsto (fun n : ℕ ↦ dist (φ^[n] x) (φ^[n] y)) atTop (𝓝 0)} := rfl

/-- Membership characterization of `Dynamics.strongStableLeaf`. -/
@[simp, grind =] lemma mem_strongStableLeaf_iff {φ : M → M} {x y : M} :
    y ∈ strongStableLeaf φ x ↔
      Tendsto (fun n : ℕ ↦ dist (φ^[n] x) (φ^[n] y)) atTop (𝓝 0) := Iff.rfl

/-- The strong stable relation `y ∈ strongStableLeaf φ x` is an equivalence relation on `M`. -/
theorem equivalence_strongStableRel (φ : M → M) :
    Equivalence (fun x y : M ↦ y ∈ strongStableLeaf φ x) where
  refl x := by simp [strongStableLeaf]
  symm h := by simpa only [mem_strongStableLeaf_iff, dist_comm] using h
  trans {x y z} hxy hyz := by
    rw [mem_strongStableLeaf_iff] at hxy hyz ⊢
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ (φ^[n] y) _)
      (by simpa using hxy.add hyz)

/-- The strong stable foliation is forward invariant: `φ` maps `strongStableLeaf φ x` into
`strongStableLeaf φ (φ x)`. -/
theorem mapsTo_strongStableLeaf (φ : M → M) (x : M) :
    MapsTo φ (strongStableLeaf φ x) (strongStableLeaf φ (φ x)) := fun y hy ↦ by
  rw [mem_strongStableLeaf_iff] at hy ⊢
  simpa only [Function.iterate_succ_apply] using (tendsto_add_atTop_iff_nat 1).mpr hy

private lemma tendsto_dist_comp_of_mem_strongStableLeaf {E : Type*} [PseudoMetricSpace E]
    {φ : M → M} {f : M → E} (hf : UniformContinuous f) {x y : M}
    (hy : y ∈ strongStableLeaf φ x) :
    Tendsto (fun n : ℕ ↦ dist (f (φ^[n] x)) (f (φ^[n] y))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hy) δ hδpos
  exact ⟨N, fun n hn ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hδ (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN n hn)⟩

/-- Every uniformly continuous `φ`-invariant function into a metric space is constant along strong
stable leaves of `φ`. -/
theorem eq_of_mem_strongStableLeaf_of_invariant {E : Type*} [MetricSpace E]
    {φ : M → M} {f : M → E} (hf_uc : UniformContinuous f) (hinv : f ∘ φ = f)
    {x y : M} (hy : y ∈ strongStableLeaf φ x) : f x = f y := by
  have hit : ∀ (n : ℕ) (z : M), f (φ^[n] z) = f z := fun n z ↦ by
    induction n with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← Function.comp_apply (f := f), hinv, ih]
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    (by simpa only [hit] using tendsto_dist_comp_of_mem_strongStableLeaf hf_uc hy))

/-- **Coudène–Hopf Birkhoff-average invariance along strong stable leaves**: for any uniformly
continuous observable `g : M → ℝ`, if `y ∈ strongStableLeaf φ x` and `birkhoffAverage ℝ φ g n x`
converges to `L`, then `birkhoffAverage ℝ φ g n y` also converges to `L`. -/
theorem tendsto_birkhoffAverage_of_mem_strongStableLeaf {φ : M → M} {g : M → ℝ}
    (hg : UniformContinuous g) {x y : M} (hy : y ∈ strongStableLeaf φ x) {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ φ g n x) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ φ g n y) atTop (𝓝 L) := by
  have hdiff_zero : Tendsto (fun k : ℕ ↦ g (φ^[k] y) - g (φ^[k] x)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq] using
        tendsto_dist_comp_of_mem_strongStableLeaf hg hy)
  have hces_zero :
      Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ φ g n y - birkhoffAverage ℝ φ g n x) atTop (𝓝 0) := by
    have hEq : (fun n : ℕ ↦ birkhoffAverage ℝ φ g n y - birkhoffAverage ℝ φ g n x) =
        fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g (φ^[k] y) - g (φ^[k] x)) := by
      ext n; simp [birkhoffAverage, birkhoffSum, Finset.sum_sub_distrib, mul_sub]
    rw [hEq]; exact hdiff_zero.cesaro
  simpa using hL.add hces_zero

end StrongStableLeaves
end Dynamics

namespace MeasureTheory

section CoudeneHopfErgodicity
variable {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]

/-- **Coudène–Hopf Ergodicity Criterion**: let `φ : M → M` preserve a measure `ν` mutually
absolutely continuous with `μ` (`ν ≪ μ` and `μ ≪ ν`). If every `φ`-invariant measurable indicator
`A.indicator 1` agrees `ν`-a.e. with a function constant along strong stable leaves of `φ`, and
every leaf-constant representative of a measurable indicator is `μ`-a.e. constant, then `φ` is
ergodic with respect to `ν`. -/
theorem ergodic_of_strongStableLeaf_of_equivalent {φ : M → M} {ν μ : Measure M}
    (hmp : MeasurePreserving φ ν ν) (hνμ : ν ≪ μ) (hμν : μ ≪ ν)
    (hcoudene : ∀ ⦃A : Set M⦄, MeasurableSet A → φ ⁻¹' A = A →
      ∃ g : M → ℝ, (∀ x y, y ∈ Dynamics.strongStableLeaf φ x → g x = g y) ∧
        A.indicator (1 : M → ℝ) =ᵐ[ν] g)
    (herg_leaf : ∀ g : M → ℝ,
      (∀ x y, y ∈ Dynamics.strongStableLeaf φ x → g x = g y) →
      ∀ ⦃A : Set M⦄, MeasurableSet A → A.indicator (1 : M → ℝ) =ᵐ[μ] g →
      ∃ c : ℝ, g =ᵐ[μ] fun _ ↦ c) :
    Ergodic φ ν := by
  refine Ergodic.of_preimage_eq hmp fun A hAm hAinv ↦ ?_
  obtain ⟨g, hglef, hAg_ν⟩ := hcoudene hAm hAinv
  obtain ⟨c, hgc_μ⟩ := herg_leaf g hglef hAm (hμν.ae_le hAg_ν)
  have hAc_ν : A.indicator (1 : M → ℝ) =ᵐ[ν] fun _ ↦ c := hAg_ν.trans (hνμ.ae_le hgc_μ)
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hc : c = 0
  · right; filter_upwards [hAc_ν] with x hx hxA; simp [hxA, hc] at hx
  · left; filter_upwards [hAc_ν] with x hx; by_contra hxA; simp [hxA] at hx; exact hc hx.symm

end CoudeneHopfErgodicity

/-! ### 4. Ergodic Integral Transfer Helper for Baxendale's Formula -/

section BaxendaleTransfer
variable {M : Type*} [MeasurableSpace M]

/-- **Ergodic Baxendale integral transfer**: whenever the pointwise divergence identity
`2 * divV x + sumDerivDivX x = -(normHSq x - divLeaf x + 2 * innerKV x)` holds `μ`-a.e., the
Baxendale ergodic integral simplifies directly to
`-(1 / 2 : ℝ) * ∫ x, (normHSq x - divLeaf x + 2 * innerKV x) ∂μ`. -/
theorem ergodic_integral_baxendale_transfer {μ : Measure M}
    {divV sumDerivDivX normHSq divLeaf innerKV : M → ℝ}
    (hid : ∀ᵐ x ∂μ,
      2 * divV x + sumDerivDivX x = -(normHSq x - divLeaf x + 2 * innerKV x)) :
    (1 / 2 : ℝ) * ∫ x, (2 * divV x + sumDerivDivX x) ∂μ =
      -(1 / 2 : ℝ) * ∫ x, (normHSq x - divLeaf x + 2 * innerKV x) ∂μ := by
  rw [integral_congr_ae hid, integral_neg, mul_neg, neg_mul]

/-- **Zero-drift Baxendale nonpositivity specialization**: under the zero-drift identity
`sumDerivDivX =ᵐ[μ] fun x ↦ -(normHSq x - divLeaf x)` with `Integrable normHSq μ`,
`Integrable divLeaf μ`, `∫ x, divLeaf x ∂μ = 0`, and `0 ≤ᵐ[μ] normHSq`, the ergodic Baxendale
integral reduces to `-(1 / 2 : ℝ) * ∫ x, normHSq x ∂μ` and is nonpositive. -/
theorem ergodic_integral_baxendale_zero_drift {μ : Measure M}
    {sumDerivDivX normHSq divLeaf : M → ℝ}
    (hid : ∀ᵐ x ∂μ, sumDerivDivX x = -(normHSq x - divLeaf x))
    (hH_int : Integrable normHSq μ) (hD_int : Integrable divLeaf μ)
    (hD_zero : ∫ x, divLeaf x ∂μ = 0) (hH_nonneg : ∀ᵐ x ∂μ, 0 ≤ normHSq x) :
    (1 / 2 : ℝ) * ∫ x, sumDerivDivX x ∂μ = -(1 / 2 : ℝ) * ∫ x, normHSq x ∂μ ∧
      (1 / 2 : ℝ) * ∫ x, sumDerivDivX x ∂μ ≤ 0 := by
  have heq : (1 / 2 : ℝ) * ∫ x, sumDerivDivX x ∂μ = -(1 / 2 : ℝ) * ∫ x, normHSq x ∂μ := by
    have htr := ergodic_integral_baxendale_transfer (μ := μ)
      (divV := 0) (sumDerivDivX := sumDerivDivX) (normHSq := normHSq)
      (divLeaf := divLeaf) (innerKV := 0)
      (by filter_upwards [hid] with x hx using by simpa using hx)
    simp only [Pi.zero_apply, mul_zero, zero_add, add_zero] at htr
    rw [htr, integral_sub hH_int hD_int, hD_zero, sub_zero]
  exact ⟨heq, heq ▸ by linarith [integral_nonneg_of_ae hH_nonneg]⟩

end BaxendaleTransfer
end MeasureTheory

/-! ### 5. Half-Rotation Counterexample and Authentic `[Nontrivial]` Witnesses -/

namespace AddCircle

section ErratumThreeAndCircleWitnesses

private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma norm_half_unitAddCircle : ‖(↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))‖ = 1 / 2 := by
  simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))

private lemma nontrivial_unitAddCircle : Nontrivial (AddCircle (1 : ℝ)) :=
  ⟨0, ↑((1 : ℝ) / 2), fun h ↦ by
    have hn := congrArg (‖·‖) h.symm; rw [norm_zero, norm_half_unitAddCircle] at hn; norm_num at hn⟩

private lemma disjoint_ball_zero_half_unitAddCircle :
    Disjoint (Metric.ball (0 : AddCircle (1 : ℝ)) (1 / 8))
      (Metric.ball (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ)) (1 / 8)) :=
  Set.disjoint_left.mpr fun x hx0 hx2 ↦ by
    have h0 : ‖x‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_zero_right] using hx0
    have h2 : ‖x - (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx2
    have htri : ‖(↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))‖ ≤
        ‖x‖ + ‖x - (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))‖ := by
      simpa [sub_sub_cancel] using norm_sub_le x (x - (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ)))
    linarith [norm_half_unitAddCircle]

/-- **Conservative half-rotation disjoint-preimage witness on `AddCircle (1 : ℝ)`**: the
half-rotation `φ(x) = x + 1/2` preserves `AddCircle.haarAddCircle` and is
`MeasureTheory.Conservative`, yet the nonempty open ball `A = Metric.ball 0 (1 / 8)` has positive
measure and satisfies `φ^[0] ⁻¹' A ∩ φ^[1] ⁻¹' A = ∅`. -/
theorem erratum_conservative_half_shift_empty_inter :
    let φ : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := (· + (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ)))
    let A : Set (AddCircle (1 : ℝ)) := Metric.ball (0 : AddCircle (1 : ℝ)) (1 / 8)
    MeasurePreserving φ (@haarAddCircle 1 _) (@haarAddCircle 1 _) ∧
      Conservative φ (@haarAddCircle 1 _) ∧
      IsOpen A ∧ A.Nonempty ∧ 0 < (@haarAddCircle 1 _) A ∧
      φ^[0] ⁻¹' A ∩ φ^[1] ⁻¹' A = ∅ := by
  intro φ A
  have hmp : MeasurePreserving φ (@haarAddCircle 1 _) (@haarAddCircle 1 _) :=
    measurePreserving_add_right (@haarAddCircle 1 _) (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))
  refine ⟨hmp, hmp.conservative, Metric.isOpen_ball, ⟨0, Metric.mem_ball_self (by norm_num)⟩,
    Metric.measure_ball_pos _ 0 (by norm_num), ?_⟩
  ext x
  simp only [Function.iterate_zero, Function.iterate_one, preimage_id, mem_inter_iff,
    mem_preimage, mem_empty_iff_false, iff_false, not_and]
  intro hx0 hx1
  have h0 : ‖x‖ < 1 / 8 := by simpa [A, Metric.mem_ball, dist_zero_right] using hx0
  have h1 : ‖x + (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))‖ < 1 / 8 := by
    simpa [A, φ, Metric.mem_ball, dist_zero_right] using hx1
  have htri : ‖(↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))‖ ≤
      ‖x + (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))‖ + ‖x‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (x + (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ))) x
  linarith [norm_half_unitAddCircle]

/-- On `AddCircle (1 : ℝ)`, the orbit-equivalence partition of the irrational rotation
`x ↦ x + √2` makes `Set.univ` a partition minimal and partition transitive set. -/
theorem isPartitionTransitiveSet_irrational_rotation :
    let r : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → Prop :=
      fun x y ↦ ∃ k : ℤ, y = x + k • (↑(Real.sqrt 2) : AddCircle (1 : ℝ))
    Dynamics.IsPartitionTransitiveSet r (Set.univ : Set (AddCircle (1 : ℝ))) := by
  intro r
  have hr : Equivalence r :=
    { refl := fun x ↦ ⟨0, by simp⟩
      symm := fun {x y} ⟨k, hk⟩ ↦ ⟨-k, by simp [hk]⟩
      trans := fun {x y z} ⟨k, hk⟩ ⟨m, hm⟩ ↦ ⟨k + m, by rw [hm, hk, add_zsmul, add_assoc]⟩ }
  have hdense_zero : DenseRange (fun k : ℤ ↦ k • (↑(Real.sqrt 2) : AddCircle (1 : ℝ))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff, div_one]; exact irrational_sqrt_two
  have hclosure : ∀ x : AddCircle (1 : ℝ), closure (Dynamics.leafOf r x) = Set.univ := fun x ↦ by
    have hleaf : Dynamics.leafOf r x =
        (Homeomorph.addLeft x) ''
          Set.range (fun k : ℤ ↦ k • (↑(Real.sqrt 2) : AddCircle (1 : ℝ))) := by
      ext y; simp only [Dynamics.mem_leafOf_iff, mem_image, mem_range, Homeomorph.coe_addLeft, r]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k • (↑(Real.sqrt 2) : AddCircle (1 : ℝ)), ⟨k, rfl⟩, hk.symm⟩,
        fun ⟨_, ⟨k, rfl⟩, hy⟩ ↦ ⟨k, hy.symm⟩⟩
    rw [hleaf, ← (Homeomorph.addLeft x).image_closure, hdense_zero.closure_range,
      Set.image_univ, (Homeomorph.addLeft x).range_coe]
  have hcl_sat : ∀ x : AddCircle (1 : ℝ),
      Dynamics.IsLeafSaturated r (closure (Dynamics.leafOf r x)) := fun x ↦ by
    rw [hclosure x]; exact Dynamics.isLeafSaturated_univ r
  rw [← Dynamics.isPartitionMinimalSubset_iff_isPartitionTransitiveSet hr hcl_sat,
    Dynamics.isPartitionMinimalSubset_iff_forall_closure_leafOf_eq hr hcl_sat]
  exact ⟨Set.univ_nonempty, isClosed_univ, Dynamics.isLeafSaturated_univ r, fun x _ ↦ hclosure x⟩

/-- Under the equality partition `(· = ·)` on `AddCircle (1 : ℝ)` (corresponding to `id`), every
singleton `{x}` is a partition minimal set, whereas `Set.univ` is not partition minimal. -/
theorem isPartitionMinimalSubset_eq_singleton (x : AddCircle (1 : ℝ)) :
    Dynamics.IsPartitionMinimalSubset (Eq : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → Prop) {x} ∧
      ¬ Dynamics.IsPartitionMinimalSubset (Eq : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) → Prop)
          Set.univ := by
  refine ⟨⟨singleton_nonempty x, isClosed_singleton, fun _ ha _ hab ↦ hab ▸ ha,
    fun C hC hCne _ _ ↦ Subset.antisymm hC (singleton_subset_iff.mpr <| by
      rcases hCne with ⟨y, hyC⟩; rwa [← mem_singleton_iff.mp (hC hyC)])⟩, fun huniv ↦ ?_⟩
  have hsing : ({x} : Set (AddCircle (1 : ℝ))) = Set.univ :=
    huniv.eq_of_subset (subset_univ _) (singleton_nonempty x) isClosed_singleton
      (fun _ ha _ hab ↦ hab ▸ ha)
  have hne : x + (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ)) ≠ x := fun heq ↦ by
    have hnorm := congrArg (‖·‖) (by simpa using congrArg (· - x) heq :
      (↑((1 : ℝ) / 2) : AddCircle (1 : ℝ)) = 0)
    rw [norm_zero, norm_half_unitAddCircle] at hnorm; norm_num at hnorm
  exact hne (mem_singleton_iff.mp (hsing.symm ▸ mem_univ _))

end ErratumThreeAndCircleWitnesses
end AddCircle

namespace Dynamics

section Witnesses

/-- Authentic `[Nontrivial]` witness of a partition minimal and transitive set (realized by an
irrational rotation partition on `AddCircle (1 : ℝ)`). -/
theorem exists_nontrivial_isPartitionTransitiveSet :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : Nontrivial M) (r : M → M → Prop) (K : Set M),
      IsPartitionTransitiveSet r K :=
  ⟨AddCircle (1 : ℝ), inferInstance, AddCircle.nontrivial_unitAddCircle,
    fun x y ↦ ∃ k : ℤ, y = x + k • (↑(Real.sqrt 2) : AddCircle (1 : ℝ)), Set.univ,
    AddCircle.isPartitionTransitiveSet_irrational_rotation⟩

/-- Authentic `[Nontrivial]` witness of a closed leaf-saturated set that is not partition minimal
(realized by `Set.univ` under the equality partition on `AddCircle (1 : ℝ)`). -/
theorem exists_nontrivial_not_isPartitionMinimalSubset :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : Nontrivial M) (r : M → M → Prop) (K : Set M),
      K.Nonempty ∧ IsClosed K ∧ IsLeafSaturated r K ∧ ¬ IsPartitionMinimalSubset r K :=
  ⟨AddCircle (1 : ℝ), inferInstance, AddCircle.nontrivial_unitAddCircle, Eq, Set.univ,
    Set.univ_nonempty, isClosed_univ, isLeafSaturated_univ Eq,
    (AddCircle.isPartitionMinimalSubset_eq_singleton 0).2⟩

/-- For the contraction `x ↦ x / 2` on `ℝ`, every strong stable leaf is `Set.univ`. -/
theorem strongStableLeaf_half_real (x : ℝ) :
    strongStableLeaf (fun t : ℝ ↦ t / 2) x = Set.univ := by
  have hit : ∀ (n : ℕ) (z : ℝ), (fun t : ℝ ↦ t / 2)^[n] z = z / (2 : ℝ) ^ n := fun n z ↦ by
    induction n generalizing z with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply, ih, div_div, pow_succ']
  ext y; simp only [mem_strongStableLeaf_iff, mem_univ, iff_true]
  have hdist : (fun n : ℕ ↦ dist ((fun t : ℝ ↦ t / 2)^[n] x) ((fun t : ℝ ↦ t / 2)^[n] y)) =
      fun n : ℕ ↦ |x - y| * ((1 / 2 : ℝ) ^ n) := by
    ext n; have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
    rw [hit n x, hit n y, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hpos, one_div, inv_pow,
      div_eq_mul_inv]
  rw [hdist]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).const_mul |x - y|

/-- For the identity map `id` on a metric space `M`, every strong stable leaf is `{x}`. -/
theorem strongStableLeaf_id {M : Type*} [MetricSpace M] (x : M) :
    strongStableLeaf (id : M → M) x = {x} := by
  ext y; simp only [mem_strongStableLeaf_iff, Function.iterate_id, id_eq, mem_singleton_iff]
  exact ⟨fun h ↦ (dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)).symm,
    fun h ↦ by simp [h]⟩

end Witnesses
end Dynamics

namespace ProbabilityTheory

section SemigroupWitnesses

private instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- Authentic `[Nontrivial]` witness of an ergodic kernel semigroup: the constant Haar kernel
semigroup `t ↦ Kernel.const (AddCircle 1) haarAddCircle` is ergodic for `haarAddCircle`. -/
theorem exists_nontrivial_isKernelSemigroupErgodic :
    ∃ (M : Type) (_ : MeasurableSpace M) (_ : Nontrivial M)
      (κ : ℝ≥0 → Kernel M M) (μ : Measure M), IsKernelSemigroupErgodic κ μ := by
  let μ : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 _
  let κ : ℝ≥0 → Kernel (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) := fun _ ↦ Kernel.const _ μ
  refine ⟨AddCircle (1 : ℝ), inferInstance, AddCircle.nontrivial_unitAddCircle,
    κ, μ, inferInstance, fun _ ↦ ?_, fun A hAm hinv ↦ ?_⟩
  · ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp [κ, lintegral_const, measure_univ]
  · have hae := hinv 0; simp only [κ, Kernel.const_apply] at hae
    by_cases hA0 : μ A = 0
    · exact Or.inl hA0
    · right
      have hnot_null : ¬ (∀ᵐ x ∂μ, x ∉ A) := fun h ↦ hA0 (by simpa [ae_iff] using h)
      have hex : ∃ x ∈ A, μ A = A.indicator (1 : AddCircle (1 : ℝ) → ℝ≥0∞) x := by
        by_contra hnone; push Not at hnone
        exact hnot_null (by filter_upwards [hae] with x hx hxA using hnone x hxA hx)
      rcases hex with ⟨x, hxA, hEq⟩; simpa [hxA] using hEq

/-- Authentic `[Nontrivial]` witness of a non-ergodic kernel semigroup: the identity kernel
semigroup `t ↦ Kernel.id` on `AddCircle (1 : ℝ)` preserves `haarAddCircle` but fails the 0–1 law
on `Metric.ball 0 (1 / 8)`. -/
theorem exists_nontrivial_not_isKernelSemigroupErgodic :
    ∃ (M : Type) (_ : MeasurableSpace M) (_ : Nontrivial M)
      (κ : ℝ≥0 → Kernel M M) (μ : Measure M),
      IsProbabilityMeasure μ ∧ (∀ t : ℝ≥0, (κ t).Invariant μ) ∧
        ¬ IsKernelSemigroupErgodic κ μ := by
  let μ : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 _
  let κ : ℝ≥0 → Kernel (AddCircle (1 : ℝ)) (AddCircle (1 : ℝ)) := fun _ ↦ Kernel.id
  refine ⟨AddCircle (1 : ℝ), inferInstance, AddCircle.nontrivial_unitAddCircle,
    κ, μ, inferInstance, fun _ ↦ by simp [κ, Kernel.Invariant], fun herg ↦ ?_⟩
  let A : Set (AddCircle (1 : ℝ)) := Metric.ball (0 : AddCircle (1 : ℝ)) (1 / 8)
  have hAm : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hinv : ∀ t : ℝ≥0, ∀ᵐ x ∂μ, κ t x A = A.indicator (1 : AddCircle (1 : ℝ) → ℝ≥0∞) x :=
    fun _ ↦ Eventually.of_forall fun x ↦ by simp [κ, Kernel.id_apply, Measure.dirac_apply' _ hAm]
  rcases herg.measure_eq_zero_or_one hAm hinv with h0 | h1
  · exact (Metric.measure_ball_pos μ 0 (by norm_num)).ne' h0
  · exact (Metric.measure_ball_pos μ _ (by norm_num)).ne'
      (measure_mono_null AddCircle.disjoint_ball_zero_half_unitAddCircle.subset_compl_left
        ((prob_compl_eq_zero_iff hAm).mpr h1))

end SemigroupWitnesses
end ProbabilityTheory
