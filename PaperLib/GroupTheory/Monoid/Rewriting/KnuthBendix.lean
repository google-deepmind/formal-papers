module

public import PaperLib.GroupTheory.Monoid.Rewriting.StringRewriting
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Algebra.FreeMonoid.Antidiagonal

/-!
# Levi's Word Splitting, Overlap and Inclusion Critical Pairs, and the Knuth–Bendix Theorem

This module develops Levi's prefix and relative-factor word-splitting lemmas on canonical free
monoids `FreeMonoid α`, overlap and inclusion critical pairs and critical-pair joinability for
string rewriting systems `R : FreeMonoid α → FreeMonoid α → Prop`, the unconditional Knuth–Bendix
Critical Pair Theorem characterizing local confluence, Nivat's convergence `List.TFAE` criterion
under termination, finiteness of the critical-pair locus for finite rule sets, and concrete
convergent commutation versus terminating non-confluent overlap and inclusion separation witnesses
over `Bool`.

## Main declarations

* `PaperLib.FreeMonoid.levi_prefix_of_length_le`, `PaperLib.FreeMonoid.levi_prefix_unique`,
  `PaperLib.FreeMonoid.levi_prefix_or`, `PaperLib.FreeMonoid.levi_factor_trichotomy`: Levi's prefix
  equidivisibility and relative factor-position trichotomy in `FreeMonoid α`.
* `PaperLib.FreeMonoid.IsOverlapCriticalPair`, `PaperLib.FreeMonoid.overlapCriticalPairs`,
  `PaperLib.FreeMonoid.IsInclusionCriticalPair`, `PaperLib.FreeMonoid.inclusionCriticalPairs`,
  `PaperLib.FreeMonoid.IsCriticalPair`, `PaperLib.FreeMonoid.criticalPairs`,
  `PaperLib.FreeMonoid.IsCriticalPairJoinable`: overlap critical pairs, inclusion critical pairs,
  critical-pair sets, and critical-pair joinability.
* `PaperLib.FreeMonoid.rewriteStep_left_of_overlap`,
  `PaperLib.FreeMonoid.rewriteStep_right_of_overlap`,
  `PaperLib.FreeMonoid.IsOverlapCriticalPair.exists_common_rewriteStep`,
  `PaperLib.FreeMonoid.rewriteStep_left_of_inclusion`,
  `PaperLib.FreeMonoid.rewriteStep_right_of_inclusion`,
  `PaperLib.FreeMonoid.IsInclusionCriticalPair.exists_common_rewriteStep`,
  `PaperLib.FreeMonoid.IsCriticalPair.exists_common_rewriteStep`: common one-step ancestors of
  critical pairs.
* `PaperLib.FreeMonoid.IsLocallyConfluentSystem.isCriticalPairJoinable`,
  `PaperLib.FreeMonoid.isLocallyConfluentSystem_of_isCriticalPairJoinable`,
  `PaperLib.FreeMonoid.isLocallyConfluentSystem_iff_isCriticalPairJoinable`,
  `PaperLib.FreeMonoid.isLocallyConfluentSystem_iff_overlap_and_inclusion`: the Knuth–Bendix
  Critical Pair Theorem.
* `PaperLib.FreeMonoid.knuth_bendix_convergence_tfae`,
  `PaperLib.FreeMonoid.isConvergentSystem_iff_isCriticalPairJoinable`,
  `PaperLib.FreeMonoid.isConfluentSystem_iff_isCriticalPairJoinable`,
  `PaperLib.FreeMonoid.finite_overlapCriticalPairs`,
  `PaperLib.FreeMonoid.finite_inclusionCriticalPairs`, `PaperLib.FreeMonoid.finite_criticalPairs`:
  Nivat's convergence criterion and finiteness of critical-pair sets for finite rewriting systems.
* `PaperLib.FreeMonoid.commBoolRel`, `PaperLib.FreeMonoid.isConvergentSystem_commBoolRel`,
  `PaperLib.FreeMonoid.instCommMonoidPresentedMonoidCommBoolRel`,
  `PaperLib.FreeMonoid.infinite_presentedMonoid_commBoolRel`,
  `PaperLib.FreeMonoid.nonConfluentOverlapRel`,
  `PaperLib.FreeMonoid.not_isConfluentSystem_nonConfluentOverlapRel`,
  `PaperLib.FreeMonoid.nonConfluentInclusionRel`,
  `PaperLib.FreeMonoid.not_isConfluentSystem_nonConfluentInclusionRel`: convergent commutation
  system and terminating non-confluent overlap and inclusion separation witnesses on
  `FreeMonoid Bool`.

## References

* F. Baader and T. Nipkow, *Term Rewriting and All That*, Cambridge University Press, 1998,
  ISBN 0-521-77920-0.
* J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series 12, Oxford University Press, 1995, doi:10.1093/oso/9780198511946.001.0001.
* G. Huet, *Confluent reductions: Abstract properties and applications to term rewriting systems*,
  Journal of the ACM, 1980, doi:10.1145/322217.322230.
* F. Otto, M. Katsura, and Y. Kobayashi, *Infinite Convergent String-rewriting Systems and
  Cross-sections for Finitely Presented Monoids*, Journal of Symbolic Computation, 1998,
  doi:10.1006/jsco.1998.0230.
* C. C. Squier, *Word problems and a homological finiteness condition for monoids*, Journal of Pure
  and Applied Algebra, 1987, doi:10.1016/0022-4049(87)90129-0.
* Islam Foniqi, *Twisted right-angled Artin groups*, arXiv:2407.06933 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.FreeMonoid

open _root_.FreeMonoid

universe u

section LeviSplitting

variable {α : Type u}

/-- **Levi's prefix equidivisibility (existence)**: if `x * y = z * w` in `FreeMonoid α` and
`x.toList.length ≤ z.toList.length`, there exists `m : FreeMonoid α` with `z = x * m` and
`y = m * w`. -/
theorem levi_prefix_of_length_le {x y z w : FreeMonoid α} (h : x * y = z * w)
    (hlen : x.toList.length ≤ z.toList.length) :
    ∃ m : FreeMonoid α, z = x * m ∧ y = m * w := by
  have hlist : x.toList ++ y.toList = z.toList ++ w.toList := by
    simpa only [toList_mul] using congr_arg toList h
  have htake : z.toList.take x.toList.length = x.toList := by
    have ht := congr_arg (List.take x.toList.length) hlist
    rw [List.take_left, List.take_append_of_le_length hlen] at ht
    exact ht.symm
  have hz : z = x * ofList (z.toList.drop x.toList.length) := by
    refine FreeMonoid.ext ?_
    calc
      z.toList = z.toList.take x.toList.length ++ z.toList.drop x.toList.length :=
        (List.take_append_drop x.toList.length z.toList).symm
      _ = x.toList ++ (ofList (z.toList.drop x.toList.length)).toList := by
        rw [htake, toList_ofList]
      _ = (x * ofList (z.toList.drop x.toList.length)).toList := toList_mul _ _
  refine ⟨ofList (z.toList.drop x.toList.length), hz, ?_⟩
  exact mul_left_cancel (a := x) (by rw [h, ← mul_assoc, ← hz])

/-- **Levi's prefix equidivisibility (unique existence)**: if `x * y = z * w` in `FreeMonoid α` and
`x.toList.length ≤ z.toList.length`, there exists a unique `m : FreeMonoid α` such that
`z = x * m` and `y = m * w`. -/
theorem levi_prefix_unique {x y z w : FreeMonoid α} (h : x * y = z * w)
    (hlen : x.toList.length ≤ z.toList.length) :
    ∃! m : FreeMonoid α, z = x * m ∧ y = m * w := by
  rcases levi_prefix_of_length_le h hlen with ⟨m, hzm, hym⟩
  exact ⟨m, ⟨hzm, hym⟩, fun m' ⟨hzm', _⟩ ↦ mul_left_cancel (hzm'.symm.trans hzm)⟩

/-- **Levi's prefix equidivisibility disjunction**: if `x * y = z * w` in `FreeMonoid α`, either
`z = x * m` and `y = m * w` for some `m`, or `x = z * m` and `w = m * y` for some `m`. -/
theorem levi_prefix_or {x y z w : FreeMonoid α} (h : x * y = z * w) :
    (∃ m : FreeMonoid α, z = x * m ∧ y = m * w) ∨
      (∃ m : FreeMonoid α, x = z * m ∧ w = m * y) :=
  (le_total x.toList.length z.toList.length).imp (levi_prefix_of_length_le h)
    (levi_prefix_of_length_le h.symm)

/-- **Levi's relative factor-position trichotomy**: if `p₁ * l₁ * q₁ = p₂ * l₂ * q₂` in
`FreeMonoid α` with `p₁.toList.length ≤ p₂.toList.length`, then the occurrences of `l₁` and `l₂`
are either disjoint, nested (`l₂` inside `l₁`), or properly overlapping along `b ≠ 1`. -/
theorem levi_factor_trichotomy {p₁ l₁ q₁ p₂ l₂ q₂ : FreeMonoid α}
    (h : p₁ * l₁ * q₁ = p₂ * l₂ * q₂) (hlen : p₁.toList.length ≤ p₂.toList.length) :
    (∃ m : FreeMonoid α, p₂ = p₁ * l₁ * m ∧ q₁ = m * l₂ * q₂) ∨
      (∃ a c : FreeMonoid α, l₁ = a * l₂ * c ∧ p₂ = p₁ * a ∧ q₂ = c * q₁) ∨
      (∃ a b c : FreeMonoid α, b ≠ 1 ∧ l₁ = a * b ∧ l₂ = b * c ∧ p₂ = p₁ * a ∧ q₁ = c * q₂) := by
  have hp : p₁ * (l₁ * q₁) = p₂ * (l₂ * q₂) := by simpa only [mul_assoc] using h
  rcases levi_prefix_of_length_le hp hlen with ⟨a, rfl, ha⟩
  rcases le_or_gt l₁.toList.length a.toList.length with hla | hal
  · have ha' : l₁ * q₁ = a * (l₂ * q₂) := by simpa only [mul_assoc] using ha
    rcases levi_prefix_of_length_le ha' hla with ⟨m, rfl, hm⟩
    exact Or.inl ⟨m, by simp only [mul_assoc], by simpa only [mul_assoc] using hm⟩
  · have ha' : a * (l₂ * q₂) = l₁ * q₁ := by simpa only [mul_assoc] using ha.symm
    rcases levi_prefix_of_length_le ha' hal.le with ⟨b, hlab, hb⟩
    have hb_ne : b ≠ 1 := by
      rintro rfl
      rw [mul_one] at hlab
      exact hal.ne (congr_arg (fun w : FreeMonoid α ↦ w.toList.length) hlab.symm)
    rcases le_or_gt l₂.toList.length b.toList.length with hlb | hbl
    · rcases levi_prefix_of_length_le hb hlb with ⟨c, rfl, hc⟩
      exact Or.inr (Or.inl ⟨a, c, by simp only [hlab, mul_assoc], rfl, hc⟩)
    · rcases levi_prefix_of_length_le hb.symm hbl.le with ⟨c, rfl, hc⟩
      exact Or.inr (Or.inr ⟨a, b, c, hb_ne, hlab, rfl, rfl, hc⟩)

end LeviSplitting

section CriticalPairDefs

variable {α : Type u}

/-- An ordered pair `(u, v)` in `FreeMonoid α` is an **overlap critical pair** of `R` if there
exist rules `R l₁ r₁` and `R l₂ r₂` and words `a, b, c` with `b ≠ 1`, `l₁ = a * b`, `l₂ = b * c`,
`u = r₁ * c`, and `v = a * r₂`. -/
@[expose] def IsOverlapCriticalPair (R : FreeMonoid α → FreeMonoid α → Prop)
    (u v : FreeMonoid α) : Prop :=
  ∃ l₁ r₁ l₂ r₂ a b c : FreeMonoid α,
    R l₁ r₁ ∧ R l₂ r₂ ∧ b ≠ 1 ∧ l₁ = a * b ∧ l₂ = b * c ∧ u = r₁ * c ∧ v = a * r₂

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsOverlapCriticalPair`. -/
theorem isOverlapCriticalPair_def (R : FreeMonoid α → FreeMonoid α → Prop)
    (u v : FreeMonoid α) :
    IsOverlapCriticalPair R u v = ∃ l₁ r₁ l₂ r₂ a b c : FreeMonoid α,
      R l₁ r₁ ∧ R l₂ r₂ ∧ b ≠ 1 ∧ l₁ = a * b ∧ l₂ = b * c ∧ u = r₁ * c ∧ v = a * r₂ := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsOverlapCriticalPair`. -/
@[grind =]
theorem isOverlapCriticalPair_iff {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} :
    IsOverlapCriticalPair R u v ↔ ∃ l₁ r₁ l₂ r₂ a b c : FreeMonoid α,
      R l₁ r₁ ∧ R l₂ r₂ ∧ b ≠ 1 ∧ l₁ = a * b ∧ l₂ = b * c ∧ u = r₁ * c ∧ v = a * r₂ := Iff.rfl

/-- The set of all overlap critical pairs of a string rewriting system `R`. -/
@[expose] def overlapCriticalPairs (R : FreeMonoid α → FreeMonoid α → Prop) :
    Set (FreeMonoid α × FreeMonoid α) :=
  {p | IsOverlapCriticalPair R p.1 p.2}

/-- Definitional unfolding of `PaperLib.FreeMonoid.overlapCriticalPairs`. -/
theorem overlapCriticalPairs_def (R : FreeMonoid α → FreeMonoid α → Prop) :
    overlapCriticalPairs R = {p | IsOverlapCriticalPair R p.1 p.2} := rfl

/-- Membership characterization for `PaperLib.FreeMonoid.overlapCriticalPairs`. -/
@[simp, grind =]
theorem mem_overlapCriticalPairs_iff {R : FreeMonoid α → FreeMonoid α → Prop}
    {p : FreeMonoid α × FreeMonoid α} :
    p ∈ overlapCriticalPairs R ↔ IsOverlapCriticalPair R p.1 p.2 := Iff.rfl

/-- An ordered pair `(u, v)` in `FreeMonoid α` is an **inclusion critical pair** of `R` if there
exist rules `R l₁ r₁` and `R l₂ r₂` and words `a, c` with `l₁ = a * l₂ * c`, `u = r₁`, and
`v = a * r₂ * c`. -/
@[expose] def IsInclusionCriticalPair (R : FreeMonoid α → FreeMonoid α → Prop)
    (u v : FreeMonoid α) : Prop :=
  ∃ l₁ r₁ l₂ r₂ a c : FreeMonoid α,
    R l₁ r₁ ∧ R l₂ r₂ ∧ l₁ = a * l₂ * c ∧ u = r₁ ∧ v = a * r₂ * c

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsInclusionCriticalPair`. -/
theorem isInclusionCriticalPair_def (R : FreeMonoid α → FreeMonoid α → Prop)
    (u v : FreeMonoid α) :
    IsInclusionCriticalPair R u v = ∃ l₁ r₁ l₂ r₂ a c : FreeMonoid α,
      R l₁ r₁ ∧ R l₂ r₂ ∧ l₁ = a * l₂ * c ∧ u = r₁ ∧ v = a * r₂ * c := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsInclusionCriticalPair`. -/
@[grind =]
theorem isInclusionCriticalPair_iff {R : FreeMonoid α → FreeMonoid α → Prop}
    {u v : FreeMonoid α} :
    IsInclusionCriticalPair R u v ↔ ∃ l₁ r₁ l₂ r₂ a c : FreeMonoid α,
      R l₁ r₁ ∧ R l₂ r₂ ∧ l₁ = a * l₂ * c ∧ u = r₁ ∧ v = a * r₂ * c := Iff.rfl

/-- The set of all inclusion critical pairs of a string rewriting system `R`. -/
@[expose] def inclusionCriticalPairs (R : FreeMonoid α → FreeMonoid α → Prop) :
    Set (FreeMonoid α × FreeMonoid α) :=
  {p | IsInclusionCriticalPair R p.1 p.2}

/-- Definitional unfolding of `PaperLib.FreeMonoid.inclusionCriticalPairs`. -/
theorem inclusionCriticalPairs_def (R : FreeMonoid α → FreeMonoid α → Prop) :
    inclusionCriticalPairs R = {p | IsInclusionCriticalPair R p.1 p.2} := rfl

/-- Membership characterization for `PaperLib.FreeMonoid.inclusionCriticalPairs`. -/
@[simp, grind =]
theorem mem_inclusionCriticalPairs_iff {R : FreeMonoid α → FreeMonoid α → Prop}
    {p : FreeMonoid α × FreeMonoid α} :
    p ∈ inclusionCriticalPairs R ↔ IsInclusionCriticalPair R p.1 p.2 := Iff.rfl

/-- An ordered pair `(u, v)` in `FreeMonoid α` is a **critical pair** of `R` if it is either an
overlap critical pair or an inclusion critical pair of `R`. -/
@[expose] def IsCriticalPair (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid α) : Prop :=
  IsOverlapCriticalPair R u v ∨ IsInclusionCriticalPair R u v

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsCriticalPair`. -/
theorem isCriticalPair_def (R : FreeMonoid α → FreeMonoid α → Prop) (u v : FreeMonoid α) :
    IsCriticalPair R u v = (IsOverlapCriticalPair R u v ∨ IsInclusionCriticalPair R u v) := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsCriticalPair`. -/
@[simp, grind =]
theorem isCriticalPair_iff {R : FreeMonoid α → FreeMonoid α → Prop} {u v : FreeMonoid α} :
    IsCriticalPair R u v ↔ IsOverlapCriticalPair R u v ∨ IsInclusionCriticalPair R u v := Iff.rfl

/-- The set of all critical pairs (overlap or inclusion) of a string rewriting system `R`. -/
@[expose] def criticalPairs (R : FreeMonoid α → FreeMonoid α → Prop) :
    Set (FreeMonoid α × FreeMonoid α) :=
  {p | IsCriticalPair R p.1 p.2}

/-- Definitional unfolding of `PaperLib.FreeMonoid.criticalPairs`. -/
theorem criticalPairs_def (R : FreeMonoid α → FreeMonoid α → Prop) :
    criticalPairs R = {p | IsCriticalPair R p.1 p.2} := rfl

/-- Membership characterization for `PaperLib.FreeMonoid.criticalPairs`. -/
@[simp, grind =]
theorem mem_criticalPairs_iff {R : FreeMonoid α → FreeMonoid α → Prop}
    {p : FreeMonoid α × FreeMonoid α} :
    p ∈ criticalPairs R ↔ IsCriticalPair R p.1 p.2 := Iff.rfl

/-- `criticalPairs R` decomposes as `overlapCriticalPairs R ∪ inclusionCriticalPairs R`. -/
theorem criticalPairs_eq_union (R : FreeMonoid α → FreeMonoid α → Prop) :
    criticalPairs R = overlapCriticalPairs R ∪ inclusionCriticalPairs R := rfl

/-- A string rewriting system `R` is **critical-pair joinable** if every critical pair `(u, v)` of
`R` is `R`-joinable (`RewriteJoinable R u v`). -/
@[expose] def IsCriticalPairJoinable (R : FreeMonoid α → FreeMonoid α → Prop) : Prop :=
  ∀ ⦃u v : FreeMonoid α⦄, IsCriticalPair R u v → RewriteJoinable R u v

/-- Definitional unfolding of `PaperLib.FreeMonoid.IsCriticalPairJoinable`. -/
theorem isCriticalPairJoinable_def (R : FreeMonoid α → FreeMonoid α → Prop) :
    IsCriticalPairJoinable R =
      ∀ ⦃u v : FreeMonoid α⦄, IsCriticalPair R u v → RewriteJoinable R u v := rfl

/-- Characterization of `PaperLib.FreeMonoid.IsCriticalPairJoinable`. -/
@[grind =]
theorem isCriticalPairJoinable_iff {R : FreeMonoid α → FreeMonoid α → Prop} :
    IsCriticalPairJoinable R ↔
      ∀ ⦃u v : FreeMonoid α⦄, IsCriticalPair R u v → RewriteJoinable R u v := Iff.rfl

/-- `IsCriticalPairJoinable R` holds if and only if all overlap critical pairs and all inclusion
critical pairs of `R` are `R`-joinable. -/
theorem isCriticalPairJoinable_iff_overlap_and_inclusion
    {R : FreeMonoid α → FreeMonoid α → Prop} :
    IsCriticalPairJoinable R ↔
      (∀ ⦃u v : FreeMonoid α⦄, IsOverlapCriticalPair R u v → RewriteJoinable R u v) ∧
        (∀ ⦃u v : FreeMonoid α⦄, IsInclusionCriticalPair R u v → RewriteJoinable R u v) :=
  ⟨fun h ↦ ⟨fun _ _ hov ↦ h (Or.inl hov), fun _ _ hinc ↦ h (Or.inr hinc)⟩,
    fun ⟨hov, hinc⟩ _ _ hcp ↦ hcp.elim (hov ·) (hinc ·)⟩

end CriticalPairDefs

section KnuthBendixTheorem

variable {α : Type u} {R : FreeMonoid α → FreeMonoid α → Prop}

/-- Left fork of an overlap decomposition `l₁ = a * b`: `a * b * c →_R r₁ * c`. -/
theorem rewriteStep_left_of_overlap {l₁ r₁ a b c : FreeMonoid α} (h₁ : R l₁ r₁)
    (hl₁ : l₁ = a * b) : RewriteStep R (a * b * c) (r₁ * c) :=
  hl₁ ▸ (RewriteStep.of_rule h₁).mul_right c

/-- Right fork of an overlap decomposition `l₂ = b * c`: `a * b * c →_R a * r₂`. -/
theorem rewriteStep_right_of_overlap {l₂ r₂ a b c : FreeMonoid α} (h₂ : R l₂ r₂)
    (hl₂ : l₂ = b * c) : RewriteStep R (a * b * c) (a * r₂) := by
  simpa only [mul_assoc] using (hl₂ ▸ (RewriteStep.of_rule h₂).mul_left a)

/-- Every overlap critical pair `(u, v)` of `R` arises from a common one-step ancestor `w` with
`RewriteStep R w u` and `RewriteStep R w v`. -/
theorem IsOverlapCriticalPair.exists_common_rewriteStep {u v : FreeMonoid α}
    (h : IsOverlapCriticalPair R u v) :
    ∃ w : FreeMonoid α, RewriteStep R w u ∧ RewriteStep R w v := by
  rcases h with ⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, _, hl₁, hl₂, rfl, rfl⟩
  exact ⟨a * b * c, rewriteStep_left_of_overlap h₁ hl₁, rewriteStep_right_of_overlap h₂ hl₂⟩

/-- Outer fork of an inclusion decomposition: `l₁ →_R r₁`. -/
theorem rewriteStep_left_of_inclusion {l₁ r₁ : FreeMonoid α} (h₁ : R l₁ r₁) :
    RewriteStep R l₁ r₁ :=
  RewriteStep.of_rule h₁

/-- Inner fork of an inclusion decomposition `l₁ = a * l₂ * c`: `l₁ →_R a * r₂ * c`. -/
theorem rewriteStep_right_of_inclusion {l₁ l₂ r₂ a c : FreeMonoid α} (h₂ : R l₂ r₂)
    (hl₁ : l₁ = a * l₂ * c) : RewriteStep R l₁ (a * r₂ * c) :=
  hl₁ ▸ (RewriteStep.of_rule h₂).mul_context a c

/-- Every inclusion critical pair `(u, v)` of `R` arises from a common one-step ancestor `w` with
`RewriteStep R w u` and `RewriteStep R w v`. -/
theorem IsInclusionCriticalPair.exists_common_rewriteStep {u v : FreeMonoid α}
    (h : IsInclusionCriticalPair R u v) :
    ∃ w : FreeMonoid α, RewriteStep R w u ∧ RewriteStep R w v := by
  rcases h with ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, rfl, rfl⟩
  exact ⟨l₁, rewriteStep_left_of_inclusion h₁, rewriteStep_right_of_inclusion h₂ hl₁⟩

/-- Every critical pair `(u, v)` of `R` arises from a common one-step ancestor `w` satisfying
`RewriteStep R w u` and `RewriteStep R w v`. -/
theorem IsCriticalPair.exists_common_rewriteStep {u v : FreeMonoid α}
    (h : IsCriticalPair R u v) :
    ∃ w : FreeMonoid α, RewriteStep R w u ∧ RewriteStep R w v :=
  h.elim IsOverlapCriticalPair.exists_common_rewriteStep
    IsInclusionCriticalPair.exists_common_rewriteStep

/-- Every locally confluent string rewriting system is critical-pair joinable. -/
theorem IsLocallyConfluentSystem.isCriticalPairJoinable (hloc : IsLocallyConfluentSystem R) :
    IsCriticalPairJoinable R := by
  intro u v hcp
  rcases hcp.exists_common_rewriteStep with ⟨w, hwu, hwv⟩
  exact isLocallyConfluentSystem_iff.mp hloc w u v hwu hwv

private lemma rewriteJoinable_of_steps_of_length_le (hcp : IsCriticalPairJoinable R)
    {p₁ q₁ l₁ r₁ p₂ q₂ l₂ r₂ : FreeMonoid α} (h₁ : R l₁ r₁) (h₂ : R l₂ r₂)
    (hw : p₁ * l₁ * q₁ = p₂ * l₂ * q₂) (hlen : p₁.toList.length ≤ p₂.toList.length) :
    RewriteJoinable R (p₁ * r₁ * q₁) (p₂ * r₂ * q₂) := by
  rcases levi_factor_trichotomy hw hlen with ⟨m, rfl, rfl⟩ | ⟨a, c, hl₁, rfl, rfl⟩ |
      ⟨a, b, c, hb, hl₁, hl₂, rfl, rfl⟩
  · refine rewriteJoinable_iff.mpr ⟨p₁ * r₁ * m * r₂ * q₂, ?_, ?_⟩
    · refine RewritesTo.single (rewriteStep_iff.mpr ⟨p₁ * r₁ * m, q₂, l₂, r₂, h₂, ?_, rfl⟩)
      simp only [mul_assoc]
    · refine RewritesTo.single (rewriteStep_iff.mpr ⟨p₁, m * r₂ * q₂, l₁, r₁, h₁, ?_, ?_⟩)
      · simp only [mul_assoc]
      · simp only [mul_assoc]
  · have hj : RewriteJoinable R r₁ (a * r₂ * c) :=
      hcp (Or.inr ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, rfl, rfl⟩)
    simpa only [mul_assoc] using hj.mul_context p₁ q₁
  · have hj : RewriteJoinable R (r₁ * c) (a * r₂) :=
      hcp (Or.inl ⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, hb, hl₁, hl₂, rfl, rfl⟩)
    simpa only [mul_assoc] using hj.mul_context p₁ q₂

/-- **Knuth–Bendix sufficiency**: if every critical pair of `R` is joinable, then `R` is locally
confluent. -/
theorem isLocallyConfluentSystem_of_isCriticalPairJoinable (hcp : IsCriticalPairJoinable R) :
    IsLocallyConfluentSystem R := by
  rw [isLocallyConfluentSystem_iff]
  intro w x y hwx hwy
  rcases rewriteStep_iff.mp hwx with ⟨p₁, q₁, l₁, r₁, h₁, rfl, rfl⟩
  rcases rewriteStep_iff.mp hwy with ⟨p₂, q₂, l₂, r₂, h₂, hw, rfl⟩
  rcases le_total p₁.toList.length p₂.toList.length with hle | hle
  · exact rewriteJoinable_of_steps_of_length_le hcp h₁ h₂ hw hle
  · exact (rewriteJoinable_of_steps_of_length_le hcp h₂ h₁ hw.symm hle).symm

/-- **Knuth–Bendix Critical Pair Theorem**: a string rewriting system `R` is locally confluent if
and only if `R` is critical-pair joinable. -/
theorem isLocallyConfluentSystem_iff_isCriticalPairJoinable :
    IsLocallyConfluentSystem R ↔ IsCriticalPairJoinable R :=
  ⟨IsLocallyConfluentSystem.isCriticalPairJoinable,
    isLocallyConfluentSystem_of_isCriticalPairJoinable⟩

/-- Expanded form of the Knuth–Bendix Critical Pair Theorem separating overlap and inclusion
critical pairs. -/
theorem isLocallyConfluentSystem_iff_overlap_and_inclusion :
    IsLocallyConfluentSystem R ↔
      (∀ ⦃u v : FreeMonoid α⦄, IsOverlapCriticalPair R u v → RewriteJoinable R u v) ∧
        (∀ ⦃u v : FreeMonoid α⦄, IsInclusionCriticalPair R u v → RewriteJoinable R u v) :=
  isLocallyConfluentSystem_iff_isCriticalPairJoinable.trans
    isCriticalPairJoinable_iff_overlap_and_inclusion

/-- **Nivat's Convergence Criterion (`List.TFAE`)**: for a terminating string rewriting system `R`,
convergence, the Church–Rosser property, local confluence, and critical-pair joinability are
equivalent. -/
theorem knuth_bendix_convergence_tfae (hterm : IsTerminatingSystem R) :
    List.TFAE [IsConvergentSystem R, IsChurchRosserSystem R,
      IsLocallyConfluentSystem R, IsCriticalPairJoinable R] := by
  tfae_have 1 → 2 := IsConvergentSystem.isChurchRosserSystem
  tfae_have 2 → 3 := fun hcr ↦ hcr.isConfluentSystem.isLocallyConfluentSystem
  tfae_have 3 → 1 := IsConvergentSystem.of_isLocallyConfluentSystem hterm
  tfae_have 3 ↔ 4 := isLocallyConfluentSystem_iff_isCriticalPairJoinable
  tfae_finish

/-- Under termination, `R` is convergent if and only if every critical pair of `R` is joinable. -/
theorem isConvergentSystem_iff_isCriticalPairJoinable (hterm : IsTerminatingSystem R) :
    IsConvergentSystem R ↔ IsCriticalPairJoinable R :=
  ⟨fun hconv ↦ hconv.isLocallyConfluentSystem.isCriticalPairJoinable,
    fun hcp ↦ IsConvergentSystem.of_isLocallyConfluentSystem hterm
      (isLocallyConfluentSystem_of_isCriticalPairJoinable hcp)⟩

/-- Under termination, `R` is confluent if and only if every critical pair of `R` is joinable. -/
theorem isConfluentSystem_iff_isCriticalPairJoinable (hterm : IsTerminatingSystem R) :
    IsConfluentSystem R ↔ IsCriticalPairJoinable R :=
  ⟨fun hconf ↦ hconf.isLocallyConfluentSystem.isCriticalPairJoinable,
    fun hcp ↦ (IsConvergentSystem.of_isLocallyConfluentSystem hterm
      (isLocallyConfluentSystem_of_isCriticalPairJoinable hcp)).isConfluentSystem⟩

/-- If the rule set `{p | R p.1 p.2}` is finite, then `overlapCriticalPairs R` is finite. -/
theorem finite_overlapCriticalPairs
    (hR : {p : FreeMonoid α × FreeMonoid α | R p.1 p.2}.Finite) :
    (overlapCriticalPairs R).Finite := by
  refine Set.Finite.subset (hR.biUnion fun p₁ _ ↦ hR.biUnion fun p₂ _ ↦
    (Finset.mulAntidiagonal p₁.1).finite_toSet.biUnion fun s₁ _ ↦
      ((Finset.mulAntidiagonal p₂.1).finite_toSet.image fun s₂ ↦
        (p₁.2 * s₂.2, s₁.1 * p₂.2))) ?_
  rintro ⟨u, v⟩ ⟨l₁, r₁, l₂, r₂, a, b, c, h₁, h₂, _, hl₁, hl₂, hu, hv⟩
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_mulAntidiagonal]
  exact ⟨(l₁, r₁), h₁, (l₂, r₂), h₂, (a, b), hl₁.symm, (b, c), hl₂.symm, Prod.ext hu.symm hv.symm⟩

/-- If the rule set `{p | R p.1 p.2}` is finite, then `inclusionCriticalPairs R` is finite. -/
theorem finite_inclusionCriticalPairs
    (hR : {p : FreeMonoid α × FreeMonoid α | R p.1 p.2}.Finite) :
    (inclusionCriticalPairs R).Finite := by
  refine Set.Finite.subset (hR.biUnion fun p₁ _ ↦ hR.biUnion fun p₂ _ ↦
    (Finset.mulAntidiagonal p₁.1).finite_toSet.biUnion fun s₁ _ ↦
      ((Finset.mulAntidiagonal s₁.1).finite_toSet.image fun s₂ ↦
        (p₁.2, s₂.1 * p₂.2 * s₁.2))) ?_
  rintro ⟨u, v⟩ ⟨l₁, r₁, l₂, r₂, a, c, h₁, h₂, hl₁, hu, hv⟩
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe, Finset.mem_mulAntidiagonal]
  exact ⟨(l₁, r₁), h₁, (l₂, r₂), h₂, (a * l₂, c), hl₁.symm, (a, l₂), rfl, Prod.ext hu.symm hv.symm⟩

/-- If the rule set `{p | R p.1 p.2}` is finite, then `criticalPairs R` is finite. -/
theorem finite_criticalPairs
    (hR : {p : FreeMonoid α × FreeMonoid α | R p.1 p.2}.Finite) :
    (criticalPairs R).Finite := by
  rw [criticalPairs_eq_union]
  exact (finite_overlapCriticalPairs hR).union (finite_inclusionCriticalPairs hR)

end KnuthBendixTheorem

section SeparationWitnesses

/-- Commutation string rewriting rule `{(x y, y x)}` on `FreeMonoid Bool`, where `true` models `x`
and `false` models `y` (`false < true`). -/
@[expose] def commBoolRel (l r : FreeMonoid Bool) : Prop :=
  l = of true * of false ∧ r = of false * of true

/-- Definitional unfolding of `PaperLib.FreeMonoid.commBoolRel`. -/
theorem commBoolRel_def (l r : FreeMonoid Bool) :
    commBoolRel l r = (l = of true * of false ∧ r = of false * of true) := rfl

/-- Characterization of the commutation rewriting rule `PaperLib.FreeMonoid.commBoolRel`. -/
@[simp, grind =]
theorem commBoolRel_iff {l r : FreeMonoid Bool} :
    commBoolRel l r ↔ l = of true * of false ∧ r = of false * of true := Iff.rfl

/-- `commBoolRel` is compatible with `ShortlexLT` on `FreeMonoid Bool`. -/
theorem shortlexLT_of_commBoolRel {l r : FreeMonoid Bool} (h : commBoolRel l r) :
    ShortlexLT r l := by
  rcases h with ⟨rfl, rfl⟩
  rw [shortlexLT_iff]
  exact List.Shortlex.of_lex rfl (.rel Bool.false_lt_true)

/-- `commBoolRel` is terminating on `FreeMonoid Bool`. -/
theorem isTerminatingSystem_commBoolRel : IsTerminatingSystem commBoolRel :=
  isTerminatingSystem_of_forall_shortlexLT fun _ _ ↦ shortlexLT_of_commBoolRel

private lemma eq_one_of_length_zero {α : Type u} {w : FreeMonoid α}
    (h : w.toList.length = 0) : w = 1 :=
  FreeMonoid.ext (List.length_eq_zero_iff.mp h)

/-- Every critical pair of `commBoolRel` equals `(of false * of true, of false * of true)`. -/
theorem eq_of_isCriticalPair_commBoolRel {u v : FreeMonoid Bool}
    (h : IsCriticalPair commBoolRel u v) :
    (u, v) = (of false * of true, of false * of true) := by
  rcases h with ⟨_, _, _, _, a, b, c, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hb, h1, h2, rfl, rfl⟩ |
      ⟨_, _, _, _, a, c, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h1, rfl, rfl⟩
  · have hlen1 : 2 = a.toList.length + b.toList.length := by
      simpa only [toList_mul, toList_of, List.length_append, List.length_singleton] using
        congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) h1
    have hlen2 : 2 = b.toList.length + c.toList.length := by
      simpa only [toList_mul, toList_of, List.length_append, List.length_singleton] using
        congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) h2
    have hb_pos : 0 < b.toList.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hb (eq_one_of_length_zero h0)
    rcases (by omega : b.toList.length = 1 ∨ b.toList.length = 2) with hb1 | hb2
    · have ha1 : a.toList.length = 1 := by omega
      match ha_eq : a.toList, hb_eq : b.toList with
      | [x], [y] =>
        have h1l : [true, false] = [x, y] := by
          simpa only [toList_mul, toList_of, ha_eq, hb_eq, List.singleton_append] using
            congr_arg toList h1
        have h2l : [true, false] = y :: c.toList := by
          simpa only [toList_mul, toList_of, hb_eq, List.singleton_append] using
            congr_arg toList h2
        injection h1l with _ htail
        injection htail with hy _
        subst hy
        injection h2l with htf _
        cases htf
      | [], _ => simp [ha_eq] at ha1
      | _ :: _ :: _, _ => simp [ha_eq] at ha1
      | [_], [] => simp [hb_eq] at hb1
      | [_], _ :: _ :: _ => simp [hb_eq] at hb1
    · obtain rfl : a = 1 := eq_one_of_length_zero (by omega)
      obtain rfl : c = 1 := eq_one_of_length_zero (by omega)
      simp
  · have hlen : 2 = a.toList.length + 2 + c.toList.length := by
      simpa only [toList_mul, toList_of, List.length_append, List.length_singleton] using
        congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) h1
    obtain rfl : a = 1 := eq_one_of_length_zero (by omega)
    obtain rfl : c = 1 := eq_one_of_length_zero (by omega)
    simp

/-- `commBoolRel` is critical-pair joinable. -/
theorem isCriticalPairJoinable_commBoolRel : IsCriticalPairJoinable commBoolRel := by
  intro u v hcp
  have heq := eq_of_isCriticalPair_commBoolRel hcp
  injection heq with hu hv
  subst hu hv
  exact RewriteJoinable.refl _

/-- `commBoolRel` is a convergent string rewriting system on `FreeMonoid Bool`. -/
theorem isConvergentSystem_commBoolRel : IsConvergentSystem commBoolRel :=
  (isConvergentSystem_iff_isCriticalPairJoinable isTerminatingSystem_commBoolRel).mpr
    isCriticalPairJoinable_commBoolRel

/-- A word `w : FreeMonoid Bool` is `commBoolRel`-irreducible iff it has no factor
`of true * of false`. -/
theorem isRewriteIrreducible_commBoolRel_iff (w : FreeMonoid Bool) :
    IsRewriteIrreducible commBoolRel w ↔
      ∀ p q : FreeMonoid Bool, w ≠ p * (of true * of false) * q := by
  rw [isRewriteIrreducible_iff_forall_ne_mul]
  exact ⟨fun h p q ↦ h p q (of true * of false) (of false * of true) ⟨rfl, rfl⟩,
    fun h p q _ _ hlr ↦ hlr.1 ▸ h p q⟩

private lemma mk_commBoolRel_of_comm (a b : Bool) :
    PresentedMonoid.mk commBoolRel (of a) * PresentedMonoid.mk commBoolRel (of b) =
      PresentedMonoid.mk commBoolRel (of b) * PresentedMonoid.mk commBoolRel (of a) := by
  have htf : PresentedMonoid.mk commBoolRel (of true * of false) =
      PresentedMonoid.mk commBoolRel (of false * of true) :=
    presentedMonoid_mk_eq_iff_thueEquiv.mpr (.of_rule ⟨rfl, rfl⟩)
  cases a <;> cases b
  · rfl
  · simpa only [map_mul] using htf.symm
  · simpa only [map_mul] using htf
  · rfl

private lemma mk_commBoolRel_of_mul_comm (a : Bool) (w : FreeMonoid Bool) :
    PresentedMonoid.mk commBoolRel (of a) * PresentedMonoid.mk commBoolRel w =
      PresentedMonoid.mk commBoolRel w * PresentedMonoid.mk commBoolRel (of a) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul b u ih =>
    simp only [map_mul]
    rw [← mul_assoc, mk_commBoolRel_of_comm a b, mul_assoc, ih, ← mul_assoc]

/-- Multiplication in `PresentedMonoid commBoolRel` is commutative. -/
theorem presentedMonoid_commBoolRel_mul_comm (x y : PresentedMonoid commBoolRel) :
    x * y = y * x := by
  refine PresentedMonoid.inductionOn₂ x y fun u v ↦ ?_
  induction u using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a u' ih =>
    simp only [map_mul]
    rw [mul_assoc, ih, ← mul_assoc, mk_commBoolRel_of_mul_comm a v, mul_assoc]

/-- `CommMonoid` instance on `PresentedMonoid commBoolRel`. -/
instance instCommMonoidPresentedMonoidCommBoolRel :
    CommMonoid (PresentedMonoid commBoolRel) where
  mul_comm := presentedMonoid_commBoolRel_mul_comm

private lemma mem_false_of_pow (n : ℕ) {b : Bool}
    (hb : b ∈ ((of false : FreeMonoid Bool) ^ n).toList) : b = false := by
  induction n with
  | zero => simp at hb
  | succ k ih =>
    rw [pow_succ, toList_mul, toList_of, List.mem_append, List.mem_singleton] at hb
    exact hb.elim ih id

private lemma isRewriteIrreducible_commBoolRel_pow_false (n : ℕ) :
    IsRewriteIrreducible commBoolRel ((of false : FreeMonoid Bool) ^ n) := by
  rw [isRewriteIrreducible_commBoolRel_iff]
  intro p q h
  have hmem : true ∈ ((of false : FreeMonoid Bool) ^ n).toList := by
    rw [h]
    simp
  exact Bool.noConfusion (mem_false_of_pow n hmem)

/-- `PresentedMonoid commBoolRel` is infinite, witnessed by the injective powers `y^n`. -/
theorem infinite_presentedMonoid_commBoolRel : Infinite (PresentedMonoid commBoolRel) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ PresentedMonoid.mk commBoolRel ((of false) ^ n)) fun m n hmn ↦ ?_
  have hnf := (isConvergentSystem_commBoolRel.presentedMonoid_mk_eq_iff_normalForm_eq).mp hmn
  rw [isConvergentSystem_commBoolRel.normalForm_eq_self_of_isRewriteIrreducible
      (isRewriteIrreducible_commBoolRel_pow_false m),
    isConvergentSystem_commBoolRel.normalForm_eq_self_of_isRewriteIrreducible
      (isRewriteIrreducible_commBoolRel_pow_false n)] at hnf
  have hlen := congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) hnf
  have pow_len : ∀ k : ℕ, (((of false : FreeMonoid Bool) ^ k).toList).length = k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [pow_succ, ih]
  rwa [pow_len, pow_len] at hlen

/-- Terminating non-confluent overlap witness `{(x x, 1), (x y, 1)}` on `FreeMonoid Bool`. -/
@[expose] def nonConfluentOverlapRel (l r : FreeMonoid Bool) : Prop :=
  (l = of true * of true ∧ r = 1) ∨ (l = of true * of false ∧ r = 1)

/-- Definitional unfolding of `PaperLib.FreeMonoid.nonConfluentOverlapRel`. -/
theorem nonConfluentOverlapRel_def (l r : FreeMonoid Bool) :
    nonConfluentOverlapRel l r =
      ((l = of true * of true ∧ r = 1) ∨ (l = of true * of false ∧ r = 1)) := rfl

/-- Characterization of `PaperLib.FreeMonoid.nonConfluentOverlapRel`. -/
@[simp, grind =]
theorem nonConfluentOverlapRel_iff {l r : FreeMonoid Bool} :
    nonConfluentOverlapRel l r ↔
      (l = of true * of true ∧ r = 1) ∨ (l = of true * of false ∧ r = 1) := Iff.rfl

/-- `nonConfluentOverlapRel` is length-reducing (`0 < 2` on both rules). -/
theorem isLengthReducing_nonConfluentOverlapRel : IsLengthReducing nonConfluentOverlapRel := by
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- `nonConfluentOverlapRel` is terminating. -/
theorem isTerminatingSystem_nonConfluentOverlapRel :
    IsTerminatingSystem nonConfluentOverlapRel :=
  isLengthReducing_nonConfluentOverlapRel.isTerminatingSystem

/-- `(of false, of true)` is an overlap critical pair of `nonConfluentOverlapRel`, arising from
`of true * of true * of false = (of true * of true) * of false = of true * (of true * of false)`. -/
theorem isOverlapCriticalPair_nonConfluentOverlapRel :
    IsOverlapCriticalPair nonConfluentOverlapRel (of false) (of true) :=
  ⟨of true * of true, 1, of true * of false, 1, of true, of true, of false,
    Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, FreeMonoid.of_ne_one true, rfl, rfl,
    (one_mul _).symm, (mul_one _).symm⟩

private lemma isRewriteIrreducible_nonConfluentOverlapRel_of (b : Bool) :
    IsRewriteIrreducible nonConfluentOverlapRel (of b) := by
  rw [isRewriteIrreducible_iff_forall_ne_mul]
  rintro p q _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h
  · have hlen := congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) h
    simp only [toList_of, List.length_singleton, toList_mul, List.length_append] at hlen; omega
  · have hlen := congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) h
    simp only [toList_of, List.length_singleton, toList_mul, List.length_append] at hlen; omega

/-- The overlap critical pair `(of false, of true)` is not joinable under
`nonConfluentOverlapRel`. -/
theorem not_rewriteJoinable_nonConfluentOverlapRel :
    ¬ RewriteJoinable nonConfluentOverlapRel (of false) (of true) := by
  intro hj
  have heq := eq_of_rewriteJoinable_of_isRewriteIrreducible hj
    (isRewriteIrreducible_nonConfluentOverlapRel_of false)
    (isRewriteIrreducible_nonConfluentOverlapRel_of true)
  exact Bool.noConfusion (of_injective heq)

/-- `nonConfluentOverlapRel` is not critical-pair joinable. -/
theorem not_isCriticalPairJoinable_nonConfluentOverlapRel :
    ¬ IsCriticalPairJoinable nonConfluentOverlapRel :=
  fun hcp ↦ not_rewriteJoinable_nonConfluentOverlapRel
    (hcp (Or.inl isOverlapCriticalPair_nonConfluentOverlapRel))

/-- `nonConfluentOverlapRel` is not locally confluent. -/
theorem not_isLocallyConfluentSystem_nonConfluentOverlapRel :
    ¬ IsLocallyConfluentSystem nonConfluentOverlapRel :=
  fun hloc ↦ not_isCriticalPairJoinable_nonConfluentOverlapRel hloc.isCriticalPairJoinable

/-- `nonConfluentOverlapRel` is not confluent. -/
theorem not_isConfluentSystem_nonConfluentOverlapRel :
    ¬ IsConfluentSystem nonConfluentOverlapRel :=
  fun hconf ↦ not_isLocallyConfluentSystem_nonConfluentOverlapRel hconf.isLocallyConfluentSystem

/-- Terminating non-confluent inclusion witness `{(x y x, x), (y x, y)}` on `FreeMonoid Bool`. -/
@[expose] def nonConfluentInclusionRel (l r : FreeMonoid Bool) : Prop :=
  (l = of true * of false * of true ∧ r = of true) ∨ (l = of false * of true ∧ r = of false)

/-- Definitional unfolding of `PaperLib.FreeMonoid.nonConfluentInclusionRel`. -/
theorem nonConfluentInclusionRel_def (l r : FreeMonoid Bool) :
    nonConfluentInclusionRel l r =
      ((l = of true * of false * of true ∧ r = of true) ∨
        (l = of false * of true ∧ r = of false)) := rfl

/-- Characterization of `PaperLib.FreeMonoid.nonConfluentInclusionRel`. -/
@[simp, grind =]
theorem nonConfluentInclusionRel_iff {l r : FreeMonoid Bool} :
    nonConfluentInclusionRel l r ↔
      (l = of true * of false * of true ∧ r = of true) ∨
        (l = of false * of true ∧ r = of false) := Iff.rfl

/-- `nonConfluentInclusionRel` is length-reducing (`1 < 3` and `1 < 2`). -/
theorem isLengthReducing_nonConfluentInclusionRel : IsLengthReducing nonConfluentInclusionRel := by
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- `nonConfluentInclusionRel` is terminating. -/
theorem isTerminatingSystem_nonConfluentInclusionRel :
    IsTerminatingSystem nonConfluentInclusionRel :=
  isLengthReducing_nonConfluentInclusionRel.isTerminatingSystem

/-- `(of true, of true * of false)` is an inclusion critical pair of `nonConfluentInclusionRel`. -/
theorem isInclusionCriticalPair_nonConfluentInclusionRel :
    IsInclusionCriticalPair nonConfluentInclusionRel (of true) (of true * of false) :=
  ⟨of true * of false * of true, of true, of false * of true, of false, of true, 1,
    Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by simp only [mul_one, mul_assoc], rfl,
    by simp only [mul_one]⟩

private lemma isRewriteIrreducible_nonConfluentInclusionRel_x :
    IsRewriteIrreducible nonConfluentInclusionRel (of true) := by
  rw [isRewriteIrreducible_iff_forall_ne_mul]
  rintro p q _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h
  · have hlen := congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) h
    simp only [toList_of, List.length_singleton, toList_mul, List.length_append] at hlen
    omega
  · have hlen := congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) h
    simp only [toList_of, List.length_singleton, toList_mul, List.length_append] at hlen
    omega

private lemma isRewriteIrreducible_nonConfluentInclusionRel_xy :
    IsRewriteIrreducible nonConfluentInclusionRel (of true * of false) := by
  rw [isRewriteIrreducible_iff_forall_ne_mul]
  rintro p q _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h
  · have hlen := congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) h
    simp only [toList_of, List.length_singleton, toList_mul, List.length_append] at hlen
    omega
  · have hlen : 2 = p.toList.length + 2 + q.toList.length := by
      simpa only [toList_mul, toList_of, List.length_append, List.length_singleton] using
        congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) h
    obtain rfl : p = 1 := eq_one_of_length_zero (by omega)
    obtain rfl : q = 1 := eq_one_of_length_zero (by omega)
    simp only [one_mul, mul_one] at h
    have hl : [true, false] = [false, true] := by
      simpa only [toList_mul, toList_of, List.singleton_append] using congr_arg toList h
    injection hl with htf _
    cases htf

/-- The inclusion critical pair `(of true, of true * of false)` is not joinable under
`nonConfluentInclusionRel`. -/
theorem not_rewriteJoinable_nonConfluentInclusionRel :
    ¬ RewriteJoinable nonConfluentInclusionRel (of true) (of true * of false) := by
  intro hj
  have heq := eq_of_rewriteJoinable_of_isRewriteIrreducible hj
    isRewriteIrreducible_nonConfluentInclusionRel_x
    isRewriteIrreducible_nonConfluentInclusionRel_xy
  have hlen := congr_arg (fun w : FreeMonoid Bool ↦ w.toList.length) heq
  simp at hlen

/-- `nonConfluentInclusionRel` is not critical-pair joinable. -/
theorem not_isCriticalPairJoinable_nonConfluentInclusionRel :
    ¬ IsCriticalPairJoinable nonConfluentInclusionRel :=
  fun hcp ↦ not_rewriteJoinable_nonConfluentInclusionRel
    (hcp (Or.inr isInclusionCriticalPair_nonConfluentInclusionRel))

/-- `nonConfluentInclusionRel` is not locally confluent. -/
theorem not_isLocallyConfluentSystem_nonConfluentInclusionRel :
    ¬ IsLocallyConfluentSystem nonConfluentInclusionRel :=
  fun hloc ↦ not_isCriticalPairJoinable_nonConfluentInclusionRel hloc.isCriticalPairJoinable

/-- `nonConfluentInclusionRel` is not confluent. -/
theorem not_isConfluentSystem_nonConfluentInclusionRel :
    ¬ IsConfluentSystem nonConfluentInclusionRel :=
  fun hconf ↦ not_isLocallyConfluentSystem_nonConfluentInclusionRel hconf.isLocallyConfluentSystem

end SeparationWitnesses

end PaperLib.FreeMonoid
