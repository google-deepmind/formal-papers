module

public import Mathlib.Analysis.LocallyConvex.Bounded

import PaperLib.Topology.Bornology.Order
import Mathlib.Analysis.Real.Cardinality

/-!
# Bornology Bases, Countable Generation, and Closure-Stable Bornologies

This module develops bornology bases (`Bornology.IsBase`), the countable-set bornology
(`Bornology.countable`), countably generated ($\sigma$-bounded) bornologies
(`(cobounded α).IsCountablyGenerated`) together with their canonical monotone bounded exhaustions
(`Bornology.exhaustionSeq`) and Cantor diagonalization obstructions, and closure-stable
topological bornologies (`Bornology.IsClosedBornology`).

## Main declarations

- `Bornology.IsBase`: predicate asserting that a family `B : Set (Set α)` consists of bounded sets
  and cofinally dominates all bounded subsets of `α`.
- `Bornology.isBase_iff_hasBasis_cobounded`: equivalence between `Bornology.IsBase B` and
  `(cobounded α).HasBasis (· ∈ B) compl`.
- `Bornology.IsBase.comap_cobounded_le_iff`, `LocallyBoundedMap.ofIsBase`: base criterion and
  bundled constructor for locally bounded maps.
- `Bornology.IsBase.prod`, `Bornology.IsBase.induced`, `Bornology.IsBase.subtype`: permanence of
  bornology bases under binary products, induced bornologies, and subtypes.
- `Bornology.countable`: the bornology on `α` whose bounded sets are the countable subsets of `α`.
- `Bornology.isCountablyGenerated_cobounded_iff_exists_countable_isBase`,
  `Bornology.isCountablyGenerated_cobounded_iff_exists_monotone_seq`,
  `Bornology.isCountablyGenerated_cobounded_tfae`: characterizations of
  `(cobounded α).IsCountablyGenerated` via countable bornology bases and monotone bounded
  exhaustions.
- `Bornology.exhaustionSeq`: canonical monotone sequence of bounded sets exhausting a bornology
  with countably generated cobounded filter.
- `Bornology.isCountablyGenerated_cofinite_iff_countable`,
  `Bornology.isCountablyGenerated_countable_iff_countable`,
  `Bornology.not_isCountablyGenerated_pi_of_infinite`,
  `Bornology.isCountablyGenerated_pi_const_iff`, `Bornology.not_isCountablyGenerated_pi_nat_real`:
  sharp countability classifications and Cantor diagonalization obstructions.
- `Bornology.IsClosedBornology`: typeclass on a topological space with bornology asserting that the
  topological closure of every bounded set is bounded, characterized by
  `Bornology.isClosedBornology_iff_isBase_closed`.
- `Bornology.instIsClosedBornologyRelativelyCompact`, `Bornology.instIsClosedBornologyInCompact`,
  `Bornology.instIsClosedBornologyVonNBornology`, `Bornology.instIsClosedBornologyCofinite`,
  `Bornology.not_isClosedBornology_countable_real`: canonical instances on metric, compact,
  relativized, and von Neumann bornologies together with the Euclidean `ℝ` separation witness for
  `Bornology.countable ℝ`.

## References

* Akshay Kumar, Varun Jindal, *The finest locally convex topology of an extended locally convex
  space*, arXiv:2208.00389 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Bornology

/-! ### Cofinite bornology characterizations and bornology bases -/

section Cofinite
variable {α : Type*}

/-- A set is bounded in `Bornology.cofinite` if and only if it is finite. -/
@[grind =]
theorem isBounded_cofinite_iff {s : Set α} : @IsBounded α Bornology.cofinite s ↔ s.Finite := by
  rw [@isBounded_def α Bornology.cofinite, show @cobounded α Bornology.cofinite = Filter.cofinite
    from rfl, Filter.mem_cofinite, compl_compl]

/-- A type equipped with `Bornology.cofinite` is a `BoundedSpace` if and only if it is finite. -/
@[grind =]
theorem boundedSpace_cofinite_iff : @BoundedSpace α Bornology.cofinite ↔ Finite α :=
  (@isBounded_univ α Bornology.cofinite).symm.trans
    (isBounded_cofinite_iff.trans Set.finite_univ_iff)
end Cofinite

section IsBase
/-- A family `B : Set (Set α)` is a *bornology base* on `α` if every member of `B` is bounded and
every bounded subset of `α` is contained in some member of `B`. -/
def IsBase {α : Type*} [Bornology α] (B : Set (Set α)) : Prop :=
  (∀ b ∈ B, IsBounded b) ∧ ∀ ⦃s : Set α⦄, IsBounded s → ∃ b ∈ B, s ⊆ b

section Basic
variable {α β : Type*} [Bornology α]

/-- Unfolding characterization of `Bornology.IsBase`. -/
@[simp, grind =]
theorem isBase_iff {B : Set (Set α)} :
    IsBase B ↔
      (∀ b ∈ B, IsBounded b) ∧ ∀ ⦃s : Set α⦄, IsBounded s → ∃ b ∈ B, s ⊆ b :=
  Iff.rfl

/-- Every member of a bornology base is bounded. -/
theorem IsBase.isBounded {B : Set (Set α)} (hB : IsBase B) {b : Set α} (hb : b ∈ B) :
    IsBounded b := hB.1 b hb

/-- Every bounded subset is contained in some member of a bornology base. -/
theorem IsBase.exists_subset {B : Set (Set α)} (hB : IsBase B) {s : Set α} (hs : IsBounded s) :
    ∃ b ∈ B, s ⊆ b := hB.2 hs

/-- A family `B` is a bornology base if and only if boundedness is equivalent to being contained in
some member of `B`. -/
theorem isBase_iff_isBounded_iff {B : Set (Set α)} :
    IsBase B ↔ ∀ s : Set α, IsBounded s ↔ ∃ b ∈ B, s ⊆ b := by
  refine ⟨fun hB s ↦ ⟨fun hs ↦ hB.exists_subset hs, ?_⟩,
    fun h ↦ ⟨?_, fun s hs ↦ (h s).1 hs⟩⟩
  · rintro ⟨b, hb, hsb⟩; exact (hB.isBounded hb).subset hsb
  · exact fun b hb ↦ (h b).2 ⟨b, hb, Subset.rfl⟩

/-- A family `B` is a bornology base on `α` if and only if the complements of members of `B` form a
filter basis of `cobounded α`. -/
theorem isBase_iff_hasBasis_cobounded {B : Set (Set α)} :
    IsBase B ↔ (cobounded α).HasBasis (· ∈ B) compl := by
  rw [isBase_iff_isBounded_iff, Filter.hasBasis_iff]
  refine ⟨fun h t ↦ ?_, fun h s ↦ ?_⟩
  · simpa only [← isCobounded_def, ← isBounded_compl_iff, compl_subset_comm] using h tᶜ
  · simpa only [isBounded_def, compl_subset_compl] using h sᶜ

/-- Complements of a bornology base form a basis of the cobounded filter. -/
theorem IsBase.hasBasis_cobounded {B : Set (Set α)} (hB : IsBase B) :
    (cobounded α).HasBasis (· ∈ B) compl := isBase_iff_hasBasis_cobounded.1 hB

/-- Enlarging a bornology base within the class of bounded sets yields a bornology base. -/
theorem IsBase.superset {B₁ B₂ : Set (Set α)} (hB₁ : IsBase B₁) (hsub : B₁ ⊆ B₂)
    (hbdd : ∀ b ∈ B₂, IsBounded b) : IsBase B₂ :=
  ⟨hbdd, fun _ hs ↦ let ⟨b, hb, hsb⟩ := hB₁.exists_subset hs; ⟨b, hsub hb, hsb⟩⟩

/-- Every bornology base is nonempty, even on an empty carrier, since `∅` is bounded. -/
theorem IsBase.nonempty {B : Set (Set α)} (hB : IsBase B) : B.Nonempty :=
  let ⟨b, hb, _⟩ := hB.exists_subset isBounded_empty; ⟨b, hb⟩

/-- The union of all members of a bornology base equals `Set.univ`. -/
theorem IsBase.sUnion_eq_univ {B : Set (Set α)} (hB : IsBase B) : ⋃₀ B = Set.univ :=
  Set.eq_univ_iff_forall.2 fun x ↦
    let ⟨b, hb, hxb⟩ := hB.exists_subset (isBounded_singleton (x := x))
    Set.mem_sUnion.2 ⟨b, hb, hxb (Set.mem_singleton x)⟩

/-- The empty family of subsets is never a bornology base. -/
theorem not_isBase_empty : ¬ IsBase (∅ : Set (Set α)) := fun hB ↦ hB.nonempty.ne_empty rfl

/-- The family of all bounded subsets is the largest bornology base on `α`. -/
theorem isBase_setOf_isBounded : IsBase {s : Set α | IsBounded s} :=
  ⟨fun _ hs ↦ hs, fun s hs ↦ ⟨s, hs, Subset.rfl⟩⟩

/-- On a `BoundedSpace`, the singleton `{Set.univ}` is a bornology base. -/
theorem isBase_singleton_univ [BoundedSpace α] : IsBase ({Set.univ} : Set (Set α)) :=
  ⟨by simp [BoundedSpace.bounded_univ], fun s _ ↦ ⟨Set.univ, rfl, s.subset_univ⟩⟩

/-- The singleton `{Set.univ}` is a bornology base on `α` if and only if `BoundedSpace α`
holds. -/
theorem isBase_singleton_univ_iff : IsBase ({Set.univ} : Set (Set α)) ↔ BoundedSpace α :=
  ⟨fun hB ↦ ⟨hB.isBounded rfl⟩, fun _ ↦ isBase_singleton_univ⟩

/-- Base criterion for cobounded filter pullbacks: `(cobounded β).comap f ≤ cobounded α` holds
if and only if `f` maps every member of a bornology base `B` on `α` to a bounded subset of
`β`. -/
theorem IsBase.comap_cobounded_le_iff [Bornology β] {B : Set (Set α)} (hB : IsBase B)
    {f : α → β} :
    (cobounded β).comap f ≤ cobounded α ↔ ∀ b ∈ B, IsBounded (f '' b) := by
  rw [Bornology.comap_cobounded_le_iff]
  refine ⟨fun h b hb ↦ h (hB.isBounded hb), fun h s hs ↦ ?_⟩
  obtain ⟨b, hb, hsb⟩ := hB.exists_subset hs
  exact (h b hb).subset (Set.image_mono hsb)
end Basic

section UniquenessAndCofinite
variable {α : Type*}

/-- Two bornologies on `α` admitting a common bornology base `B` are equal. -/
theorem IsBase.eq_of_isBase {t₁ t₂ : Bornology α} {B : Set (Set α)}
    (h₁ : @IsBase α t₁ B) (h₂ : @IsBase α t₂ B) : t₁ = t₂ := by
  rw [ext_iff_isBounded]; intro s
  rw [(@isBase_iff_isBounded_iff α t₁ B).1 h₁ s,
    (@isBase_iff_isBounded_iff α t₂ B).1 h₂ s]

/-- Finite subsets form a bornology base for `Bornology.cofinite`. -/
theorem isBase_cofinite : @IsBase α Bornology.cofinite {s : Set α | s.Finite} :=
  ⟨fun _ hs ↦ isBounded_cofinite_iff.2 hs,
    fun s hs ↦ ⟨s, isBounded_cofinite_iff.1 hs, Subset.rfl⟩⟩
end UniquenessAndCofinite

section MetricBase
/-- Closed balls of natural-number radii centered at `x₀` form a bornology base on any
`PseudoMetricSpace`. -/
theorem isBase_range_closedBall_nat {α : Type*} [PseudoMetricSpace α] (x₀ : α) :
    IsBase (Set.range fun n : ℕ ↦ Metric.closedBall x₀ (n : ℝ)) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩; exact Metric.isBounded_closedBall
  · obtain ⟨r, hr⟩ := hs.subset_closedBall x₀
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨Metric.closedBall x₀ (n : ℝ), Set.mem_range_self n,
      hr.trans (Metric.closedBall_subset_closedBall hn)⟩

/-- Nontrivial negative base witness on Euclidean `ℝ`: no single closed ball forms a bornology
base on `ℝ`, even though `{Metric.closedBall x₀ r}` is nonempty and consists of bounded sets. -/
theorem not_isBase_singleton_closedBall_real (x₀ r : ℝ) :
    ¬ IsBase ({Metric.closedBall x₀ r} : Set (Set ℝ)) := by
  intro hB
  let y : ℝ := x₀ + (max r 0 + 1)
  obtain ⟨b, hb, hyb⟩ := hB.exists_subset (isBounded_singleton (x := y))
  rw [Set.mem_singleton_iff] at hb; subst hb
  have hydist : dist y x₀ ≤ r := Metric.mem_closedBall.1 (hyb (Set.mem_singleton y))
  have hpos : 0 < max r 0 + 1 := by positivity
  have heq : dist y x₀ = max r 0 + 1 := by
    rw [Real.dist_eq, show y - x₀ = max r 0 + 1 by ring, abs_of_pos hpos]
  linarith [le_max_left r 0]
end MetricBase

section LocallyBoundedMap
variable {α β : Type*} [Bornology α] [Bornology β]

/-- Construct a `LocallyBoundedMap` by verifying boundedness of images only on a bornology base `B`
of the domain. -/
def _root_.LocallyBoundedMap.ofIsBase {B : Set (Set α)} (hB : IsBase B) (f : α → β)
    (hf : ∀ b ∈ B, IsBounded (f '' b)) : LocallyBoundedMap α β where
  toFun := f
  comap_cobounded_le' := hB.comap_cobounded_le_iff.2 hf

/-- Unfolding equation for `LocallyBoundedMap.ofIsBase`. -/
theorem _root_.LocallyBoundedMap.ofIsBase_def {B : Set (Set α)} (hB : IsBase B) (f : α → β)
    (hf : ∀ b ∈ B, IsBounded (f '' b)) :
    LocallyBoundedMap.ofIsBase hB f hf = ⟨f, hB.comap_cobounded_le_iff.2 hf⟩ := rfl

/-- Coercion of `LocallyBoundedMap.ofIsBase` recovers the underlying function. -/
@[simp, grind =]
theorem _root_.LocallyBoundedMap.coe_ofIsBase {B : Set (Set α)} (hB : IsBase B) (f : α → β)
    (hf : ∀ b ∈ B, IsBounded (f '' b)) : ⇑(LocallyBoundedMap.ofIsBase hB f hf) = f := rfl

/-- Pointwise evaluation of `LocallyBoundedMap.ofIsBase`. -/
@[simp, grind =]
theorem _root_.LocallyBoundedMap.ofIsBase_apply {B : Set (Set α)} (hB : IsBase B) (f : α → β)
    (hf : ∀ b ∈ B, IsBounded (f '' b)) (a : α) :
    LocallyBoundedMap.ofIsBase hB f hf a = f a := rfl
end LocallyBoundedMap

section Permanence
/-- Binary Cartesian products of bornology bases form a bornology base on `α × β`
(unconditionally, including when `α` or `β` is empty). -/
theorem IsBase.prod {α β : Type*} [Bornology α] [Bornology β] {B₁ : Set (Set α)}
    {B₂ : Set (Set β)} (hB₁ : IsBase B₁) (hB₂ : IsBase B₂) :
    IsBase (Set.image2 (· ×ˢ ·) B₁ B₂) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact (hB₁.isBounded hb₁).prod (hB₂.isBounded hb₂)
  · obtain ⟨b₁, hb₁, hsub₁⟩ := hB₁.exists_subset hs.image_fst
    obtain ⟨b₂, hb₂, hsub₂⟩ := hB₂.exists_subset hs.image_snd
    exact ⟨b₁ ×ˢ b₂, Set.mem_image2_of_mem hb₁ hb₂, fun p hp ↦
      ⟨hsub₁ (Set.mem_image_of_mem Prod.fst hp),
        hsub₂ (Set.mem_image_of_mem Prod.snd hp)⟩⟩

/-- Preimages of a bornology base `B` on `β` along `f : α → β` form a bornology base for
`Bornology.induced f`. -/
theorem IsBase.induced {α β : Type*} [Bornology β] {B : Set (Set β)} (hB : IsBase B)
    (f : α → β) : @IsBase α (Bornology.induced f) ((fun b ↦ f ⁻¹' b) '' B) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact isBounded_induced.2 ((hB.isBounded hb).subset (Set.image_preimage_subset f b))
  · obtain ⟨b, hb, hfb⟩ := hB.exists_subset (isBounded_induced.1 hs)
    exact ⟨f ⁻¹' b, Set.mem_image_of_mem _ hb, Set.image_subset_iff.1 hfb⟩

/-- Intersecting a bornology base `B` on `α` with a subtype `Subtype p` via preimage along
`Subtype.val` yields a bornology base on `Subtype p`. -/
theorem IsBase.subtype {α : Type*} [Bornology α] {B : Set (Set α)} (hB : IsBase B)
    {p : α → Prop} : IsBase ((fun b ↦ (Subtype.val : Subtype p → α) ⁻¹' b) '' B) :=
  hB.induced Subtype.val
end Permanence
end IsBase

/-! ### The countable-set bornology -/

section CountableBornology
/-- The bornology on `α` whose bounded sets are precisely the countable subsets of `α`. -/
@[instance_reducible]
def countable (α : Type*) : Bornology α :=
  Bornology.ofBounded {s : Set α | s.Countable} Set.countable_empty
    (fun _ hs _ hst ↦ hs.mono hst) (fun _ hs _ ht ↦ hs.union ht) Set.countable_singleton

/-- Explicit constructor equation for `Bornology.countable`. -/
theorem countable_def (α : Type*) :
    countable α = Bornology.ofBounded {s : Set α | s.Countable} Set.countable_empty
      (fun _ hs _ hst ↦ hs.mono hst) (fun _ hs _ ht ↦ hs.union ht)
      Set.countable_singleton := rfl

/-- A set is bounded in `Bornology.countable α` if and only if it is countable. -/
@[simp, grind =]
theorem isBounded_countable_iff {α : Type*} {s : Set α} :
    @IsBounded α (countable α) s ↔ s.Countable := isBounded_ofBounded_iff _

/-- A type `α` equipped with `Bornology.countable α` is a `BoundedSpace` if and only if `α` is
countable. -/
@[simp, grind =]
theorem boundedSpace_countable_iff {α : Type*} :
    @BoundedSpace α (countable α) ↔ Countable α :=
  (@isBounded_univ α (countable α)).symm.trans
    (isBounded_countable_iff.trans Set.countable_univ_iff)

/-- Countable subsets form a bornology base for `Bornology.countable α`. -/
theorem isBase_countable {α : Type*} : @IsBase α (countable α) {s : Set α | s.Countable} :=
  ⟨fun _ hs ↦ isBounded_countable_iff.2 hs,
    fun s hs ↦ ⟨s, isBounded_countable_iff.1 hs, Subset.rfl⟩⟩
end CountableBornology

/-! ### Countably generated ($\sigma$-bounded) bornologies -/

section IsCountablyGenerated

section Characterizations
variable {α : Type*} [Bornology α]

/-- A bornology on `α` has countably generated cobounded filter if and only if it admits a
countable bornology base. -/
theorem isCountablyGenerated_cobounded_iff_exists_countable_isBase :
    (cobounded α).IsCountablyGenerated ↔ ∃ B : Set (Set α), B.Countable ∧ IsBase B := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hBc, hB⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := @Filter.exists_antitone_basis _ (cobounded α) h
    refine ⟨Set.range fun n : ℕ ↦ (x n)ᶜ, Set.countable_range _,
      ⟨?_, fun s hs ↦ ?_⟩⟩
    · rintro _ ⟨n, rfl⟩; exact isBounded_compl_iff.2 (hx.mem n)
    · obtain ⟨n, hn⟩ := hx.mem_iff.1 hs.compl
      exact ⟨(x n)ᶜ, Set.mem_range_self n, Set.subset_compl_comm.1 hn⟩
  · exact Filter.HasCountableBasis.isCountablyGenerated ⟨hB.hasBasis_cobounded, hBc⟩

/-- A bornology on `α` has countably generated cobounded filter if and only if it admits a monotone
sequence of bounded subsets exhausting all bounded subsets of `α`. -/
theorem isCountablyGenerated_cobounded_iff_exists_monotone_seq :
    (cobounded α).IsCountablyGenerated ↔
      ∃ E : ℕ → Set α, Monotone E ∧ (∀ n : ℕ, IsBounded (E n)) ∧
        ∀ ⦃s : Set α⦄, IsBounded s → ∃ n : ℕ, s ⊆ E n := by
  refine ⟨fun h ↦ ?_, fun ⟨E, _, hEbdd, hEsub⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := @Filter.exists_antitone_basis _ (cobounded α) h
    refine ⟨fun n : ℕ ↦ (x n)ᶜ, fun m n hmn ↦ compl_subset_compl.2 (hx.antitone hmn),
      fun n ↦ isBounded_compl_iff.2 (hx.mem n), fun s hs ↦ ?_⟩
    obtain ⟨n, hn⟩ := hx.mem_iff.1 hs.compl; exact ⟨n, Set.subset_compl_comm.1 hn⟩
  · refine isCountablyGenerated_cobounded_iff_exists_countable_isBase.2
      ⟨Set.range E, Set.countable_range E, ⟨?_, fun s hs ↦ ?_⟩⟩
    · rintro _ ⟨n, rfl⟩; exact hEbdd n
    · obtain ⟨n, hn⟩ := hEsub hs; exact ⟨E n, Set.mem_range_self n, hn⟩

/-- Any indexed family `E : ι → Set α` cofinally covering all bounded subsets of `α` (in
particular, any monotone cofinal bounded sequence `E : ℕ → Set α`) has union equal to
`Set.univ`. -/
theorem iUnion_eq_univ_of_forall_isBounded_exists_subset {ι : Sort*} {E : ι → Set α}
    (hE : ∀ ⦃s : Set α⦄, IsBounded s → ∃ i : ι, s ⊆ E i) :
    (⋃ i : ι, E i) = Set.univ :=
  Set.eq_univ_iff_forall.2 fun x ↦
    let ⟨i, hi⟩ := hE (isBounded_singleton (x := x))
    Set.mem_iUnion.2 ⟨i, hi (Set.mem_singleton x)⟩
end Characterizations

/-- Three-way equivalence between countable generation of `cobounded α`, existence of a countable
bornology base, and existence of a monotone bounded exhaustion sequence. -/
theorem isCountablyGenerated_cobounded_tfae (α : Type*) [Bornology α] :
    List.TFAE [
      (cobounded α).IsCountablyGenerated,
      ∃ B : Set (Set α), B.Countable ∧ IsBase B,
      ∃ E : ℕ → Set α, Monotone E ∧ (∀ n : ℕ, IsBounded (E n)) ∧
        ∀ ⦃s : Set α⦄, IsBounded s → ∃ n : ℕ, s ⊆ E n] := by
  tfae_have 1 ↔ 2 := isCountablyGenerated_cobounded_iff_exists_countable_isBase
  tfae_have 1 ↔ 3 := isCountablyGenerated_cobounded_iff_exists_monotone_seq
  tfae_finish

section ExhaustionSeq
/-- Canonical monotone sequence of bounded sets exhausting a bornology with countably generated
cobounded filter on `α`. -/
noncomputable def exhaustionSeq (α : Type*) [Bornology α] [(cobounded α).IsCountablyGenerated] :
    ℕ → Set α :=
  (isCountablyGenerated_cobounded_iff_exists_monotone_seq.1 ‹_›).choose

/-- Defining specification of `Bornology.exhaustionSeq`: monotonicity, boundedness of every stage,
and cofinality among bounded subsets. -/
theorem exhaustionSeq_spec (α : Type*) [Bornology α] [(cobounded α).IsCountablyGenerated] :
    Monotone (exhaustionSeq α) ∧ (∀ n : ℕ, IsBounded (exhaustionSeq α n)) ∧
      ∀ ⦃s : Set α⦄, IsBounded s → ∃ n : ℕ, s ⊆ exhaustionSeq α n :=
  (isCountablyGenerated_cobounded_iff_exists_monotone_seq.1 ‹_›).choose_spec

section ExhaustionProps
variable {α : Type*} [Bornology α] [(cobounded α).IsCountablyGenerated]

/-- The canonical exhaustion sequence `Bornology.exhaustionSeq α` is monotone. -/
theorem exhaustionSeq_monotone : Monotone (exhaustionSeq α) := (exhaustionSeq_spec α).1

/-- Every stage of `Bornology.exhaustionSeq α` is bounded. -/
@[simp]
theorem isBounded_exhaustionSeq (n : ℕ) : IsBounded (exhaustionSeq α n) :=
  (exhaustionSeq_spec α).2.1 n

/-- Every bounded subset of `α` is contained in some stage of `Bornology.exhaustionSeq α`. -/
theorem exists_subset_exhaustionSeq {s : Set α} (hs : IsBounded s) :
    ∃ n : ℕ, s ⊆ exhaustionSeq α n := (exhaustionSeq_spec α).2.2 hs

/-- In a bornology with countably generated cobounded filter, a subset is bounded if and only if it
is contained in some stage of `Bornology.exhaustionSeq α`. -/
theorem isBounded_iff_exists_subset_exhaustionSeq {s : Set α} :
    IsBounded s ↔ ∃ n : ℕ, s ⊆ exhaustionSeq α n :=
  ⟨exists_subset_exhaustionSeq, fun ⟨n, hn⟩ ↦ (isBounded_exhaustionSeq n).subset hn⟩

/-- The range of `Bornology.exhaustionSeq α` is a bornology base on `α`. -/
theorem isBase_range_exhaustionSeq : IsBase (Set.range (exhaustionSeq α)) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩; exact isBounded_exhaustionSeq n
  · obtain ⟨n, hn⟩ := exists_subset_exhaustionSeq hs
    exact ⟨exhaustionSeq α n, Set.mem_range_self n, hn⟩

/-- The stages of `Bornology.exhaustionSeq α` cover `Set.univ`. -/
@[simp, grind =]
theorem iUnion_exhaustionSeq_eq_univ : (⋃ n : ℕ, exhaustionSeq α n) = Set.univ :=
  iUnion_eq_univ_of_forall_isBounded_exists_subset fun _ ↦ exists_subset_exhaustionSeq

/-- Complements of `Bornology.exhaustionSeq α` form an antitone basis of `cobounded α`. -/
theorem hasAntitoneBasis_cobounded_compl_exhaustionSeq :
    (cobounded α).HasAntitoneBasis fun n : ℕ ↦ (exhaustionSeq α n)ᶜ := by
  refine ⟨⟨fun t ↦ ?_⟩, fun m n hmn ↦ compl_subset_compl.2 (exhaustionSeq_monotone hmn)⟩
  simp only [true_and, ← isCobounded_def, ← isBounded_compl_iff,
    isBounded_iff_exists_subset_exhaustionSeq, compl_subset_comm]
end ExhaustionProps
end ExhaustionSeq

section Permanence
/-- Every `BoundedSpace` has a countably generated cobounded filter (`cobounded α = ⊥`). -/
instance (priority := 100) _root_.BoundedSpace.instIsCountablyGeneratedCobounded {α : Type*}
    [Bornology α] [BoundedSpace α] : (cobounded α).IsCountablyGenerated := by
  rw [cobounded_eq_bot]; infer_instance

/-- Every `PseudoMetricSpace` has a countably generated metric cobounded filter. -/
instance _root_.PseudoMetricSpace.instIsCountablyGeneratedCobounded {α : Type*}
    [PseudoMetricSpace α] : (cobounded α).IsCountablyGenerated := by
  cases isEmpty_or_nonempty α with
  | inl hα => exact inferInstance
  | inr hα =>
    obtain ⟨x₀⟩ := hα
    exact isCountablyGenerated_cobounded_iff_exists_countable_isBase.2
      ⟨_, Set.countable_range _, isBase_range_closedBall_nat x₀⟩

/-- Pulling back a bornology with countably generated cobounded filter along `f : α → β` yields
a bornology with countably generated cobounded filter. -/
theorem isCountablyGenerated_cobounded_induced {α β : Type*} [Bornology β]
    [(cobounded β).IsCountablyGenerated] (f : α → β) :
    (@cobounded α (Bornology.induced f)).IsCountablyGenerated :=
  Filter.comap.isCountablyGenerated (cobounded β) f

/-- Subtypes inherit countable generation of the cobounded filter. -/
instance _root_.Subtype.instIsCountablyGeneratedCobounded {α : Type*} [Bornology α]
    [(cobounded α).IsCountablyGenerated] {p : α → Prop} :
    (cobounded (Subtype p)).IsCountablyGenerated :=
  isCountablyGenerated_cobounded_induced Subtype.val

/-- Binary products of bornologies with countably generated cobounded filters have countably
generated cobounded filters. -/
instance _root_.Prod.instIsCountablyGeneratedCobounded {α β : Type*} [Bornology α] [Bornology β]
    [(cobounded α).IsCountablyGenerated] [(cobounded β).IsCountablyGenerated] :
    (cobounded (α × β)).IsCountablyGenerated :=
  Filter.coprod.isCountablyGenerated (cobounded α) (cobounded β)

/-- Finite indexed products of bornologies with countably generated cobounded filters have
countably generated cobounded filters. -/
instance _root_.Pi.instIsCountablyGeneratedCobounded {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, Bornology (X i)] [∀ i, (cobounded (X i)).IsCountablyGenerated] :
    (cobounded (∀ i, X i)).IsCountablyGenerated := by
  refine isCountablyGenerated_cobounded_iff_exists_monotone_seq.2
    ⟨fun n ↦ Set.univ.pi fun i ↦ exhaustionSeq (X i) n,
      fun m n hmn ↦ Set.pi_mono fun i _ ↦ exhaustionSeq_monotone hmn,
      fun n ↦ IsBounded.pi fun i ↦ isBounded_exhaustionSeq n, fun s hs ↦ ?_⟩
  choose g hg using fun i : ι ↦ exists_subset_exhaustionSeq (hs.image_eval i)
  obtain ⟨N, hN⟩ := (Set.finite_range g).bddAbove
  exact ⟨N, fun x hx i _ ↦
    exhaustionSeq_monotone (hN (Set.mem_range_self i)) (hg i (Set.mem_image_of_mem _ hx))⟩
end Permanence

section Obstructions

/-- `Bornology.cofinite` on `α` has countably generated cobounded filter if and only if `α` is
countable. -/
@[grind =]
theorem isCountablyGenerated_cofinite_iff_countable {α : Type*} :
    (@cobounded α Bornology.cofinite).IsCountablyGenerated ↔ Countable α := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · rw [← Set.countable_univ_iff, ← @iUnion_exhaustionSeq_eq_univ α Bornology.cofinite h]
    exact Set.countable_iUnion fun n ↦
      (isBounded_cofinite_iff.1 (@isBounded_exhaustionSeq α Bornology.cofinite h n)).countable
  · exact (@isCountablyGenerated_cobounded_iff_exists_countable_isBase α Bornology.cofinite).2
      ⟨{s : Set α | s.Finite}, Set.Countable.ofPred_finite, isBase_cofinite⟩

/-- `Bornology.countable α` has countably generated cobounded filter if and only if `α` is
countable. -/
@[grind =]
theorem isCountablyGenerated_countable_iff_countable {α : Type*} :
    (@cobounded α (countable α)).IsCountablyGenerated ↔ Countable α := by
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · rw [← Set.countable_univ_iff, ← @iUnion_exhaustionSeq_eq_univ α (countable α) h]
    exact Set.countable_iUnion fun n ↦
      isBounded_countable_iff.1 (@isBounded_exhaustionSeq α (countable α) h n)
  · exact @BoundedSpace.instIsCountablyGeneratedCobounded α (countable α)
      (boundedSpace_countable_iff.2 hc)

/-- `Bornology.cofinite` on `ℝ` does not have a countably generated cobounded filter. -/
theorem not_isCountablyGenerated_cofinite_real :
    ¬ (@cobounded ℝ Bornology.cofinite).IsCountablyGenerated := by
  rw [isCountablyGenerated_cofinite_iff_countable, ← Set.countable_univ_iff]
  exact Cardinal.not_countable_real

/-- `Bornology.countable ℝ` does not have a countably generated cobounded filter. -/
theorem not_isCountablyGenerated_countable_real :
    ¬ (@cobounded ℝ (countable ℝ)).IsCountablyGenerated := by
  rw [isCountablyGenerated_countable_iff_countable, ← Set.countable_univ_iff]
  exact Cardinal.not_countable_real

/-- Cantor diagonalization obstruction: an infinite product of unbounded bornological spaces never
has a countably generated cobounded filter. -/
theorem not_isCountablyGenerated_pi_of_infinite {ι : Type*} [Infinite ι] {X : ι → Type*}
    [∀ i, Bornology (X i)] (hX : ∀ i, ¬ BoundedSpace (X i)) :
    ¬ (cobounded (∀ i, X i)).IsCountablyGenerated := by
  intro hcg
  classical
  let e : ℕ ↪ ι := Infinite.natEmbedding ι
  have hne_univ : ∀ i : ι, ¬ IsBounded (Set.univ : Set (X i)) := fun i hu ↦
    hX i (isBounded_univ.1 hu)
  have hnonempty : ∀ i : ι, Nonempty (X i) := fun i ↦
    let ⟨x, _⟩ := nonempty_of_not_isBounded (hne_univ i); ⟨x⟩
  have hex :
      ∀ n : ℕ, ∃ y : X (e n), y ∉ Function.eval (e n) '' exhaustionSeq (∀ i, X i) n := by
    intro n; by_contra! hall
    exact hne_univ (e n) (((isBounded_exhaustionSeq n).image_eval (e n)).subset fun y _ ↦ hall y)
  choose y hy using hex
  let f : ∀ i, X i := fun i ↦
    if h : ∃ n : ℕ, e n = i then cast (congrArg X h.choose_spec) (y h.choose)
    else (hnonempty i).some
  have hf_mem : f ∈ ⋃ n : ℕ, exhaustionSeq (∀ i, X i) n := by
    rw [iUnion_exhaustionSeq_eq_univ]; exact Set.mem_univ f
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hf_mem
  apply hy n
  refine ⟨f, hn, ?_⟩
  have hex_n : ∃ m : ℕ, e m = e n := ⟨n, rfl⟩
  have hcast : ∀ (m : ℕ) (hm : e m = e n), cast (congrArg X hm) (y m) = y n := by
    intro m hm; obtain rfl : m = n := e.injective hm; rfl
  simp only [Function.eval, f, hex_n, ↓reduceDIte]
  exact hcast hex_n.choose hex_n.choose_spec

/-- For an infinite index type `ι`, the product bornology on `ι → α` has countably generated
cobounded filter if and only if `α` is a `BoundedSpace`. -/
theorem isCountablyGenerated_pi_const_iff {ι α : Type*} [Infinite ι] [Bornology α] :
    (cobounded (ι → α)).IsCountablyGenerated ↔ BoundedSpace α := by
  refine ⟨fun hcg ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hb
  exact not_isCountablyGenerated_pi_of_infinite (fun _ ↦ hb) hcg

/-- Cantor diagonalization obstruction on `ℕ → ℝ`: the product bornology on real sequences
does not have a countably generated cobounded filter. -/
theorem not_isCountablyGenerated_pi_nat_real : ¬ (cobounded (ℕ → ℝ)).IsCountablyGenerated :=
  mt isCountablyGenerated_pi_const_iff.1 not_boundedSpace_real
end Obstructions
end IsCountablyGenerated

/-! ### Closure-stable topological bornologies -/

section IsClosedBornology

/-- A bornology on a topological space `α` is a *closed bornology* (or *closure-stable*) if the
topological closure of every bounded subset of `α` is bounded. -/
class IsClosedBornology (α : Type*) [TopologicalSpace α] [Bornology α] : Prop where
  /-- The topological closure of any bounded set is bounded. -/
  isBounded_closure : ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (closure s)

section Basic
variable {α : Type*} [TopologicalSpace α] [Bornology α]

/-- Unfolding characterization of `Bornology.IsClosedBornology`. -/
theorem isClosedBornology_iff :
    IsClosedBornology α ↔ ∀ ⦃s : Set α⦄, IsBounded s → IsBounded (closure s) :=
  ⟨fun h ↦ h.isBounded_closure, fun h ↦ ⟨h⟩⟩

/-- In a closed bornology, the topological closure of any bounded set is bounded. -/
theorem IsBounded.closure_of_isClosedBornology [IsClosedBornology α] {s : Set α}
    (hs : IsBounded s) : IsBounded (closure s) := IsClosedBornology.isBounded_closure hs

/-- In a closed bornology, `closure s` is bounded if and only if `s` is bounded. -/
theorem isBounded_closure_iff_of_isClosedBornology [IsClosedBornology α] {s : Set α} :
    IsBounded (closure s) ↔ IsBounded s :=
  ⟨fun h ↦ h.subset subset_closure, fun h ↦ h.closure_of_isClosedBornology⟩

/-- Closed-base characterization: `Bornology.IsClosedBornology α` holds if and only if the closed
bounded subsets of `α` form a bornology base. -/
theorem isClosedBornology_iff_isBase_closed :
    IsClosedBornology α ↔ IsBase {C : Set α | IsClosed C ∧ IsBounded C} := by
  refine ⟨fun h ↦ ⟨fun _ hC ↦ hC.2, fun s hs ↦ ?_⟩, fun hB ↦ ⟨fun s hs ↦ ?_⟩⟩
  · exact ⟨closure s, ⟨isClosed_closure, h.isBounded_closure hs⟩, subset_closure⟩
  · obtain ⟨C, ⟨hC_closed, hC_bdd⟩, hsC⟩ := hB.exists_subset hs
    exact hC_bdd.subset (closure_minimal hsC hC_closed)

/-- In a closed bornology, closed bounded subsets form a bornology base. -/
theorem isBase_closed_of_isClosedBornology [IsClosedBornology α] :
    IsBase {C : Set α | IsClosed C ∧ IsBounded C} :=
  isClosedBornology_iff_isBase_closed.1 ‹_›

/-- Every bounded set in a closed bornology is contained in a closed bounded set. -/
theorem IsClosedBornology.exists_isClosed_isBounded_subset [IsClosedBornology α] {s : Set α}
    (hs : IsBounded s) : ∃ C : Set α, IsClosed C ∧ IsBounded C ∧ s ⊆ C :=
  ⟨closure s, isClosed_closure, hs.closure_of_isClosedBornology, subset_closure⟩
end Basic

section InstancesAndPermanence

/-- Every `BoundedSpace` equipped with a topology is a closed bornology. -/
instance (priority := 100) _root_.BoundedSpace.instIsClosedBornology {α : Type*}
    [TopologicalSpace α] [Bornology α] [BoundedSpace α] : IsClosedBornology α where
  isBounded_closure _ _ := IsBounded.all _

/-- Every `PseudoMetricSpace` is a closed bornology under its metric topology and bornology. -/
instance _root_.PseudoMetricSpace.instIsClosedBornology {α : Type*} [PseudoMetricSpace α] :
    IsClosedBornology α where
  isBounded_closure _ hs := hs.closure

/-- On any `T1Space`, `Bornology.cofinite` is a closed bornology because finite sets are closed. -/
instance instIsClosedBornologyCofinite (X : Type*) [TopologicalSpace X] [T1Space X] :
    @IsClosedBornology X _ Bornology.cofinite :=
  @IsClosedBornology.mk X _ Bornology.cofinite fun s hs ↦ by
    have hfin : s.Finite := isBounded_cofinite_iff.1 hs
    rw [hfin.isClosed.closure_eq]; exact hs

/-- On any `R0Space`, `Bornology.relativelyCompact X` is a closed bornology. -/
instance instIsClosedBornologyRelativelyCompact (X : Type*) [TopologicalSpace X] [R0Space X] :
    @IsClosedBornology X _ (relativelyCompact X) :=
  @IsClosedBornology.mk X _ (relativelyCompact X) fun _ hs ↦
    relativelyCompact.isBounded_iff.2 <| by
      rw [closure_closure]; exact relativelyCompact.isBounded_iff.1 hs

/-- On any `R1Space`, `Bornology.inCompact X` is a closed bornology. -/
instance instIsClosedBornologyInCompact (X : Type*) [TopologicalSpace X] [R1Space X] :
    @IsClosedBornology X _ (inCompact X) :=
  @IsClosedBornology.mk X _ (inCompact X) fun _ hs ↦ by
    obtain ⟨K, hK, hsK⟩ := inCompact.isBounded_iff.1 hs
    exact inCompact.isBounded_iff.2 ⟨closure K, hK.closure, closure_mono hsK⟩

/-- On any regular `T1Space` topological module with continuous scalar multiplication over a normed
field `𝕜`, the von Neumann bornology `Bornology.vonNBornology 𝕜 E` is a closed bornology. -/
instance instIsClosedBornologyVonNBornology (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [T1Space E] [RegularSpace E] [ContinuousSMul 𝕜 E] :
    @IsClosedBornology E _ (vonNBornology 𝕜 E) :=
  @IsClosedBornology.mk E _ (vonNBornology 𝕜 E) fun _ hs ↦
    (isBounded_iff_isVonNBounded 𝕜).2 ((isBounded_iff_isVonNBounded 𝕜).1 hs).closure

/-- Pulling back a closed bornology along a continuous map `f : α → β` yields a closed bornology
on `α`. -/
theorem IsClosedBornology.induced {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [Bornology β] [IsClosedBornology β] {f : α → β} (hf : Continuous f) :
    @IsClosedBornology α _ (Bornology.induced f) :=
  @IsClosedBornology.mk α _ (Bornology.induced f) fun _ hs ↦
    isBounded_induced.2 <|
      ((isBounded_induced.1 hs).closure_of_isClosedBornology).subset
        (image_closure_subset_closure_image hf)

/-- Every subtype of a space with a closed bornology inherits a closed bornology. -/
instance _root_.Subtype.instIsClosedBornology {α : Type*} [TopologicalSpace α] [Bornology α]
    [IsClosedBornology α] {p : α → Prop} : IsClosedBornology (Subtype p) :=
  IsClosedBornology.induced continuous_subtypeVal

/-- For a closed subset `s` of `α`, pushing forward subsets of `s` along `Subtype.val` preserves
and reflects the conjunction of closedness and boundedness. -/
theorem _root_.IsClosed.isClosed_and_isBounded_image_subtype_val {α : Type*} [TopologicalSpace α]
    [Bornology α] {s : Set α} (hs : IsClosed s) {t : Set s} :
    IsClosed ((Subtype.val '' t) : Set α) ∧ IsBounded ((Subtype.val '' t) : Set α) ↔
      IsClosed t ∧ IsBounded t :=
  and_congr hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.symm
    isBounded_image_subtypeVal

/-- Binary products of closed bornologies are closed bornologies. -/
instance _root_.Prod.instIsClosedBornology {α β : Type*} [TopologicalSpace α] [Bornology α]
    [IsClosedBornology α] [TopologicalSpace β] [Bornology β] [IsClosedBornology β] :
    IsClosedBornology (α × β) where
  isBounded_closure s hs := by
    have hsub : closure s ⊆ closure (Prod.fst '' s) ×ˢ closure (Prod.snd '' s) := by
      rw [← closure_prod_eq]
      exact closure_mono fun p hp ↦
        ⟨Set.mem_image_of_mem Prod.fst hp, Set.mem_image_of_mem Prod.snd hp⟩
    exact (hs.image_fst.closure_of_isClosedBornology.prod
      hs.image_snd.closure_of_isClosedBornology).subset hsub

/-- Arbitrary indexed products of closed bornologies are closed bornologies. -/
instance _root_.Pi.instIsClosedBornology {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Bornology (X i)] [∀ i, IsClosedBornology (X i)] :
    IsClosedBornology (∀ i, X i) where
  isBounded_closure _ hs :=
    forall_isBounded_image_eval_iff.1 fun i ↦
      ((hs.image_eval i).closure_of_isClosedBornology).subset
        (image_closure_subset_closure_image (continuous_apply i))

/-- Separation witness on Euclidean `ℝ`: `Bornology.countable ℝ` is not a closed bornology,
since `Set.range ((↑) : ℚ → ℝ)` is countable whereas its Euclidean closure `Set.univ` is
uncountable. -/
theorem not_isClosedBornology_countable_real :
    ¬ @IsClosedBornology ℝ _ (countable ℝ) := by
  intro h
  have hrat : @IsBounded ℝ (countable ℝ) (Set.range ((↑) : ℚ → ℝ)) :=
    isBounded_countable_iff.2 (Set.countable_range _)
  have hcl : (closure (Set.range ((↑) : ℚ → ℝ))).Countable :=
    isBounded_countable_iff.1 (@IsClosedBornology.isBounded_closure ℝ _ (countable ℝ) h _ hrat)
  rw [Rat.denseRange_cast.closure_range] at hcl
  exact Cardinal.not_countable_real hcl
end InstancesAndPermanence
end IsClosedBornology
end Bornology
