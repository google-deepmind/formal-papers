module

public import PaperLib.Combinatorics.SeparationSystem.Defs
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.Order.Ring.Nat

/-!
# Abstract Separation Systems, Lattices, Orientations, and Structural Submodularity

Domain-agnostic theory of abstract separation systems and universes of separations in the sense
of Diestel's tangle framework: partially ordered sets with an order-reversing involution,
lattice universes of separations, unoriented pairs, partial and total orientations, consistent
orientations, real/ordered order functions, sublevel separation systems, and structural
submodularity of sublevel sets of submodular order functions (and monotone compositions thereof).

## Main declarations

- `Combinatorics.SeparationOrder`: typeclass extending `PartialOrder`,
  `Separation.SepInvolution`, and `Separation.IsOrderReversingInvolution` with `SeparationOrder.rev`
  (`rev_rev`, `rev_le_rev_iff`), together with `SeparationOrder.unoriented` and
  involution/order-reversal lemmas.
- `Combinatorics.SeparationLattice`: lattice universe of separations extending `Lattice` and
  `SeparationOrder`, with De Morgan laws `SeparationLattice.rev_sup` and
  `SeparationLattice.rev_inf`, and the canonical product universe
  `Combinatorics.instSeparationLatticeProdOrderDual` on `α × αᵒᵈ`.
- `Combinatorics.IsRevClosed`, `Combinatorics.IsPartialOrientation`,
  `Combinatorics.IsOrientation`, `Combinatorics.IsConsistentOrientation`: involution-closed
  subsystems, partial orientations (characterized via orientations on their symmetrization in
  `isPartialOrientation_iff_exists_isOrientation`), total orientations with restriction
  (`IsOrientation.inter_subset`), and consistency (`IsConsistentOrientation`).
- `Combinatorics.IsOrderFunction`, `Combinatorics.sublevel`,
  `Combinatorics.IsStructurallySubmodular`: order functions, sublevel sets `sublevel S f k`,
  and structural submodularity deduced from `TauCeti.IsSubmodular` and monotone compositions
  (`isStructurallySubmodular_sublevel_of_monotone_comp`,
  `isStructurallySubmodular_sublevel_of_isSubmodular`).
- Witnesses on `ℤ × ℤᵒᵈ`: `Combinatorics.intBox`, `Combinatorics.intBoxPos`,
  `Combinatorics.isRevClosed_intBox`, `Combinatorics.isOrientation_intBoxPos`,
  `Combinatorics.isConsistentOrientation_intBoxPos`,
  `Combinatorics.not_isConsistentOrientation_intInconsistentPair`,
  `Combinatorics.isOrderFunction_intAbsSum`, `Combinatorics.isSubmodular_intAbsSum`,
  `Combinatorics.isStructurallySubmodular_intSublevel`.

## References

* Reinhard Diestel, Christian Elbracht, Joshua Erde, Maximilian Teegen, *Duality and tangles of
  set separations*, arXiv:2109.08398 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 1. Separation Orders and Separation Lattices -/

section SeparationOrder

/-- A partially ordered set equipped with an order-reversing involution `rev`, modeling an
abstract system of oriented separations $(\vec{S}, \le, {}^*)$. -/
class SeparationOrder (α : Type*) extends PartialOrder α,
  Separation.SepInvolution α, Separation.IsOrderReversingInvolution α

/-- Reversing the orientation of an oriented separation. -/
@[expose] def SeparationOrder.rev {α : Type*} [SeparationOrder α] : α → α :=
  Separation.sepInv

variable {α : Type*} [SeparationOrder α]

/-- Reversing twice returns the original oriented separation. -/
@[simp, grind =]
theorem SeparationOrder.rev_rev (s : α) :
    SeparationOrder.rev (SeparationOrder.rev s) = s :=
  Separation.sepInv_sepInv s

/-- Reversing orientations reverses the partial order. -/
@[simp, grind =]
theorem SeparationOrder.rev_le_rev_iff (r s : α) :
    SeparationOrder.rev r ≤ SeparationOrder.rev s ↔ s ≤ r :=
  Separation.sepInv_le_sepInv_iff

/-- Orientation reversal is injective. -/
theorem SeparationOrder.rev_injective : Function.Injective (SeparationOrder.rev (α := α)) :=
  Separation.sepInv_injective

@[simp, grind =]
theorem SeparationOrder.rev_inj {r s : α} :
    SeparationOrder.rev r = SeparationOrder.rev s ↔ r = s :=
  Separation.sepInv_inj

@[simp, grind =]
theorem SeparationOrder.rev_lt_rev_iff {r s : α} :
    SeparationOrder.rev r < SeparationOrder.rev s ↔ s < r :=
  Separation.sepInv_lt_sepInv_iff

/-- Order-comparison symmetry with `rev` on the right: `r ≤ rev s ↔ s ≤ rev r`. -/
theorem SeparationOrder.le_rev_comm {r s : α} :
    r ≤ SeparationOrder.rev s ↔ s ≤ SeparationOrder.rev r :=
  Separation.le_sepInv_iff_sepInv_le

/-- Order-comparison symmetry with `rev` on the left: `rev r ≤ s ↔ rev s ≤ r`. -/
theorem SeparationOrder.rev_le_comm {r s : α} :
    SeparationOrder.rev r ≤ s ↔ SeparationOrder.rev s ≤ r :=
  Separation.sepInv_le_iff_le_sepInv

/-- Equality symmetry with orientation reversal: `r = rev s ↔ s = rev r`. -/
theorem SeparationOrder.eq_rev_comm {r s : α} :
    r = SeparationOrder.rev s ↔ s = SeparationOrder.rev r :=
  Separation.eq_sepInv_iff_sepInv_eq.trans eq_comm

/-- The unoriented separation `{s, rev s}` associated with an oriented separation `s`. -/
@[expose] def SeparationOrder.unoriented (s : α) : Set α := {s, SeparationOrder.rev s}

/-- Definitional expansion of `SeparationOrder.unoriented`. -/
theorem SeparationOrder.unoriented_def (s : α) :
    SeparationOrder.unoriented s = {s, SeparationOrder.rev s} := rfl

@[simp, grind =]
theorem SeparationOrder.mem_unoriented_iff {r s : α} :
    r ∈ SeparationOrder.unoriented s ↔ r = s ∨ r = SeparationOrder.rev s := Iff.rfl

@[simp, grind =]
theorem SeparationOrder.unoriented_rev (s : α) :
    SeparationOrder.unoriented (SeparationOrder.rev s) = SeparationOrder.unoriented s := by
  ext x
  simp only [SeparationOrder.mem_unoriented_iff, SeparationOrder.rev_rev, or_comm]

/-- `SeparationOrder.unoriented` agrees with equality in `Separation.UnorientedSep`. -/
theorem SeparationOrder.unoriented_eq_iff_mk_eq {r s : α} :
    SeparationOrder.unoriented r = SeparationOrder.unoriented s ↔
      Separation.UnorientedSep.mk r = Separation.UnorientedSep.mk s := by
  rw [Separation.UnorientedSep.mk_eq_iff]
  constructor
  · intro h
    have hr : r ∈ SeparationOrder.unoriented s := by
      rw [← h]
      exact Or.inl rfl
    exact SeparationOrder.mem_unoriented_iff.mp hr
  · rintro (rfl | rfl)
    · rfl
    · exact SeparationOrder.unoriented_rev s

/-- Two oriented separations induce the same unoriented separation iff they agree up to
orientation reversal. -/
theorem SeparationOrder.unoriented_eq_iff {r s : α} :
    SeparationOrder.unoriented r = SeparationOrder.unoriented s ↔
      r = s ∨ r = SeparationOrder.rev s :=
  SeparationOrder.unoriented_eq_iff_mk_eq.trans Separation.UnorientedSep.mk_eq_iff

end SeparationOrder

section SeparationLattice

/-- A lattice universe of oriented separations: a `Lattice` equipped with a compatible
`SeparationOrder`. -/
class SeparationLattice (α : Type*) extends Lattice α, SeparationOrder α

variable {α : Type*} [SeparationLattice α]

@[simp, grind =]
theorem SeparationLattice.rev_sup (r s : α) :
    SeparationOrder.rev (r ⊔ s) = SeparationOrder.rev r ⊓ SeparationOrder.rev s :=
  Separation.sepInv_sup r s

@[simp, grind =]
theorem SeparationLattice.rev_inf (r s : α) :
    SeparationOrder.rev (r ⊓ s) = SeparationOrder.rev r ⊔ SeparationOrder.rev s :=
  Separation.sepInv_inf r s

end SeparationLattice

section ProdOrderDual

/-- Any `PartialOrder α` yields a canonical separation order on `α × αᵒᵈ` with reversal
`(a, b) ↦ (ofDual b, toDual a)`. -/
instance instSeparationOrderProdOrderDual {α : Type*} [PartialOrder α] :
    SeparationOrder (α × αᵒᵈ) where
  sepInv x := (OrderDual.ofDual x.2, OrderDual.toDual x.1)
  sepInv_sepInv _ := rfl
  sepInv_le_sepInv_iff r s := by
    simp only [Prod.le_def, OrderDual.toDual_le_toDual, OrderDual.ofDual_le_ofDual, and_comm]

/-- Any `Lattice α` yields a canonical separation lattice on `α × αᵒᵈ`. -/
instance instSeparationLatticeProdOrderDual {α : Type*} [Lattice α] :
    SeparationLattice (α × αᵒᵈ) where

@[simp, grind =]
theorem prodOrderDual_rev_fst {α : Type*} [PartialOrder α] (x : α × αᵒᵈ) :
    (SeparationOrder.rev x).1 = OrderDual.ofDual x.2 := by rfl

@[simp, grind =]
theorem prodOrderDual_rev_snd {α : Type*} [PartialOrder α] (x : α × αᵒᵈ) :
    (SeparationOrder.rev x).2 = OrderDual.toDual x.1 := by rfl

end ProdOrderDual

/-! ### 2. Subsystems, Orientations, and Consistency -/

section Orientations

variable {α : Type*} [SeparationOrder α]

/-- A subset `S` of a separation order is closed under orientation reversal if `s ∈ S` implies
`rev s ∈ S`. -/
@[expose] def IsRevClosed (S : Set α) : Prop := Separation.IsSepClosed S

/-- Definitional expansion of `IsRevClosed`. -/
theorem isRevClosed_def (S : Set α) :
    IsRevClosed S ↔ ∀ ⦃s : α⦄, s ∈ S → SeparationOrder.rev s ∈ S :=
  Separation.isSepClosed_iff S

/-- Membership in an involution-closed set is preserved by `rev`. -/
theorem IsRevClosed.rev_mem {S : Set α} (hS : IsRevClosed S) {s : α} (hs : s ∈ S) :
    SeparationOrder.rev s ∈ S :=
  Separation.IsSepClosed.sepInv_mem hS hs

@[simp, grind =]
theorem IsRevClosed.rev_mem_iff {S : Set α} (hS : IsRevClosed S) {s : α} :
    SeparationOrder.rev s ∈ S ↔ s ∈ S :=
  (Separation.IsSepClosed.mem_iff_sepInv_mem hS).symm

/-- The empty set is involution-closed. -/
theorem isRevClosed_empty : IsRevClosed (∅ : Set α) := fun _ h ↦ h.elim

/-- The full universe is involution-closed. -/
theorem isRevClosed_univ : IsRevClosed (Set.univ : Set α) := Separation.isSepClosed_univ

/-- Intersections of involution-closed sets are involution-closed. -/
theorem IsRevClosed.inter {S T : Set α} (hS : IsRevClosed S) (hT : IsRevClosed T) :
    IsRevClosed (S ∩ T) := Separation.IsSepClosed.inter hS hT

/-- Unions of involution-closed sets are involution-closed. -/
theorem IsRevClosed.union {S T : Set α} (hS : IsRevClosed S) (hT : IsRevClosed T) :
    IsRevClosed (S ∪ T) := fun _ hs ↦ hs.elim (fun h ↦ Or.inl (hS h)) (fun h ↦ Or.inr (hT h))

/-- A subset `O` of a separation order is a *partial orientation* if it never contains both `s`
and `rev s`. -/
@[expose] def IsPartialOrientation (O : Set α) : Prop :=
  ∀ ⦃s : α⦄, s ∈ O → SeparationOrder.rev s ∉ O

/-- Definitional expansion of `IsPartialOrientation`. -/
theorem isPartialOrientation_def (O : Set α) :
    IsPartialOrientation O ↔ ∀ ⦃s : α⦄, s ∈ O → SeparationOrder.rev s ∉ O := Iff.rfl

/-- Subsets of partial orientations are partial orientations. -/
theorem IsPartialOrientation.mono {O₁ O₂ : Set α} (hsub : O₁ ⊆ O₂)
    (hO₂ : IsPartialOrientation O₂) : IsPartialOrientation O₁ :=
  fun _ hs hrev ↦ hO₂ (hsub hs) (hsub hrev)

/-- Any element of a partial orientation differs from its reverse. -/
theorem IsPartialOrientation.ne_rev_of_mem {O : Set α} (hO : IsPartialOrientation O)
    {s : α} (hs : s ∈ O) : s ≠ SeparationOrder.rev s := by
  intro heq
  exact hO hs (heq ▸ hs)

/-- A subset `O` is an *orientation* of `S` if `O ⊆ S` and for every `s ∈ S`, `O` contains
`s` or `rev s` exclusively. -/
def IsOrientation (S O : Set α) : Prop :=
  Separation.IsOrientationOn S O ∧ ∀ ⦃s : α⦄, s ∈ S → ¬ Separation.IsDegenerate s

/-- Forgetful view of `Combinatorics.IsOrientation` as `Separation.IsOrientationOn`. -/
theorem IsOrientation.toIsOrientationOn {S O : Set α} (hO : IsOrientation S O) :
    Separation.IsOrientationOn S O := hO.1

/-- Equivalence between `Combinatorics.IsOrientation` and `Separation.IsOrientationOn` plus
absence of degenerate separations in `S`. -/
theorem isOrientation_iff_isOrientationOn {S O : Set α} :
    IsOrientation S O ↔
      Separation.IsOrientationOn S O ∧ ∀ ⦃s : α⦄, s ∈ S → ¬ Separation.IsDegenerate s :=
  Iff.rfl

/-- Definitional expansion of `IsOrientation`. -/
theorem isOrientation_def (S O : Set α) :
    IsOrientation S O ↔ O ⊆ S ∧ ∀ ⦃s : α⦄, s ∈ S →
      (s ∈ O ∨ SeparationOrder.rev s ∈ O) ∧ ¬ (s ∈ O ∧ SeparationOrder.rev s ∈ O) := by
  rw [isOrientation_iff_isOrientationOn, Separation.isOrientationOn_iff]
  constructor
  · rintro ⟨⟨hsub, hor, hnand⟩, hndeg⟩
    refine ⟨hsub, fun s hs ↦ ⟨hor s hs, ?_⟩⟩
    exact hnand s hs fun heq ↦ hndeg hs ((Separation.isDegenerate_iff s).mpr heq.symm)
  · rintro ⟨hsub, h⟩
    refine ⟨⟨hsub, fun s hs ↦ (h hs).1, fun s hs _ ↦ (h hs).2⟩, fun s hs hdeg ↦ ?_⟩
    have heq : SeparationOrder.rev s = s := (Separation.isDegenerate_iff s).mp hdeg
    rcases (h hs).1 with hm | hm
    · exact (h hs).2 ⟨hm, heq.symm ▸ hm⟩
    · exact (h hs).2 ⟨heq ▸ hm, hm⟩

/-- An orientation of `S` is contained in `S`. -/
theorem IsOrientation.subset {S O : Set α} (hO : IsOrientation S O) : O ⊆ S :=
  hO.toIsOrientationOn.subset

/-- Every orientation is in particular a partial orientation. -/
theorem IsOrientation.toIsPartialOrientation {S O : Set α} (hO : IsOrientation S O) :
    IsPartialOrientation O := by
  intro s hs hrev
  exact (((isOrientation_def S O).mp hO).2 (hO.subset hs)).2 ⟨hs, hrev⟩

/-- An orientation of `S` contains at least one of `s` and `rev s` for each `s ∈ S`. -/
theorem IsOrientation.mem_or_rev_mem {S O : Set α} (hO : IsOrientation S O)
    {s : α} (hs : s ∈ S) : s ∈ O ∨ SeparationOrder.rev s ∈ O :=
  hO.toIsOrientationOn.mem_or_sepInv_mem hs

/-- For `s ∈ S`, `rev s ∈ O` iff `s ∉ O` whenever `O` is an orientation of `S`. -/
theorem IsOrientation.rev_mem_iff {S O : Set α} (hO : IsOrientation S O)
    {s : α} (hs : s ∈ S) : SeparationOrder.rev s ∈ O ↔ s ∉ O :=
  ⟨fun hr h ↦ (((isOrientation_def S O).mp hO).2 hs).2 ⟨h, hr⟩,
    fun hn ↦ hO.toIsOrientationOn.sepInv_mem_of_not_mem hs hn⟩

/-- No self-inverse element `s = rev s` can belong to a set admitting an orientation. -/
theorem IsOrientation.ne_rev_of_mem {S O : Set α} (hO : IsOrientation S O)
    {s : α} (hs : s ∈ S) : s ≠ SeparationOrder.rev s :=
  fun heq ↦ hO.2 hs ((Separation.isDegenerate_iff s).mpr heq.symm)

/-- Restricting an orientation of `S` to an involution-closed subset `S' ⊆ S` yields an
orientation of `S'`. -/
theorem IsOrientation.inter_subset {S S' O : Set α} (hO : IsOrientation S O)
    (hS' : IsRevClosed S') (hsub : S' ⊆ S) : IsOrientation S' (O ∩ S') := by
  refine (isOrientation_def S' (O ∩ S')).mpr ⟨Set.inter_subset_right, fun s hs ↦ ?_⟩
  have hS : s ∈ S := hsub hs
  have hrS' : SeparationOrder.rev s ∈ S' := hS' hs
  have hmem := ((isOrientation_def S O).mp hO).2 hS
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ hmem.2 ⟨h1.1, h2.1⟩⟩
  rcases hmem.1 with h | h
  · exact Or.inl ⟨h, hs⟩
  · exact Or.inr ⟨h, hrS'⟩

/-- A subset `O` is a partial orientation if and only if it is an orientation of some
involution-closed subset `S`. -/
theorem isPartialOrientation_iff_exists_isOrientation (O : Set α) :
    IsPartialOrientation O ↔ ∃ S : Set α, IsRevClosed S ∧ IsOrientation S O := by
  constructor
  · intro hO
    refine ⟨O ∪ SeparationOrder.rev '' O, ?_, (isOrientation_def _ _).mpr ?_⟩
    · rintro s (hs | ⟨t, ht, rfl⟩)
      · exact Or.inr ⟨s, hs, rfl⟩
      · change SeparationOrder.rev (SeparationOrder.rev t) ∈ _
        exact Or.inl (by simpa only [SeparationOrder.rev_rev] using ht)
    · refine ⟨Set.subset_union_left, ?_⟩
      rintro s (hs | ⟨t, ht, rfl⟩)
      · exact ⟨Or.inl hs, fun ⟨h1, h2⟩ ↦ hO h1 h2⟩
      · refine ⟨Or.inr ?_, fun ⟨h1, h2⟩ ↦ hO h1 h2⟩
        simpa only [SeparationOrder.rev_rev] using ht
  · rintro ⟨_, _, hO⟩
    exact hO.toIsPartialOrientation

/-- Consistency of a subset `O` of oriented separations: no two distinct unoriented separations
`r, s` with `r ≤ s` have both `rev r ∈ O` and `s ∈ O`. -/
def IsConsistentOrientation (O : Set α) : Prop := Separation.IsConsistent O

/-- View `Combinatorics.IsConsistentOrientation` as `Separation.IsConsistent`. -/
theorem IsConsistentOrientation.toIsConsistent {O : Set α} (hO : IsConsistentOrientation O) :
    Separation.IsConsistent O := hO

/-- Equivalence between `Combinatorics.IsConsistentOrientation` and `Separation.IsConsistent`. -/
theorem isConsistentOrientation_iff_isConsistent {O : Set α} :
    IsConsistentOrientation O ↔ Separation.IsConsistent O := Iff.rfl

/-- Definitional expansion of `IsConsistentOrientation`. -/
theorem isConsistentOrientation_def (O : Set α) :
    IsConsistentOrientation O ↔
      ∀ ⦃r s : α⦄, r ≤ s → SeparationOrder.unoriented r ≠ SeparationOrder.unoriented s →
        SeparationOrder.rev r ∈ O → s ∈ O → False := by
  rw [isConsistentOrientation_iff_isConsistent, Separation.isConsistent_iff]
  constructor
  · intro h r s hle hne hr hs
    have hle' : Separation.sepInv (SeparationOrder.rev r) ≤ s := by
      change SeparationOrder.rev (SeparationOrder.rev r) ≤ s
      simpa only [SeparationOrder.rev_rev] using hle
    exact hne (SeparationOrder.unoriented_eq_iff_mk_eq.mpr
      ((Separation.UnorientedSep.mk_sepInv r) ▸ h hr hs hle'))
  · intro h a b ha hb hle
    by_contra hne
    have hne' : SeparationOrder.unoriented (SeparationOrder.rev a) ≠
        SeparationOrder.unoriented b := by
      intro heq
      have heq' : Separation.UnorientedSep.mk (Separation.sepInv a) =
          Separation.UnorientedSep.mk b := SeparationOrder.unoriented_eq_iff_mk_eq.mp heq
      rw [Separation.UnorientedSep.mk_sepInv] at heq'
      exact hne heq'
    refine h hle hne' ?_ hb
    change SeparationOrder.rev (SeparationOrder.rev a) ∈ O
    simpa only [SeparationOrder.rev_rev] using ha

/-- Any downward-closed orientation of an involution-closed set is consistent. -/
theorem isConsistentOrientation_of_downward_closed {O : Set α}
    (hpart : IsPartialOrientation O)
    (hdown : ∀ ⦃r s : α⦄, r ≤ s → s ∈ O → r ∈ O) :
    IsConsistentOrientation O := by
  refine (isConsistentOrientation_def O).mpr fun r s hle _ hr hs ↦ ?_
  exact hpart (hdown hle hs) hr

/-- Consistent orientations are downward closed across distinct unoriented separations. -/
theorem IsConsistentOrientation.mem_of_le {S O : Set α} (hO : IsOrientation S O)
    (hcon : IsConsistentOrientation O) {r s : α} (hrS : r ∈ S) (hle : r ≤ s)
    (hne : SeparationOrder.unoriented r ≠ SeparationOrder.unoriented s) (hs : s ∈ O) :
    r ∈ O :=
  hcon.toIsConsistent.mem_of_le_of_ne_sepInv hO.toIsOrientationOn hrS hs hle fun heq ↦
    hne (SeparationOrder.unoriented_eq_iff.mpr (.inr heq))

end Orientations

/-! ### 3. Order Functions, Sublevel Systems, and Structural Submodularity -/

section OrderFunctions

variable {α : Type*}

/-- An order function on a separation order: nonnegative and symmetric under `rev`. -/
@[expose] def IsOrderFunction [SeparationOrder α] {K : Type*} [Preorder K] [Zero K]
    (f : α → K) : Prop :=
  (∀ s : α, 0 ≤ f s) ∧ (∀ s : α, f (SeparationOrder.rev s) = f s)

/-- Definitional expansion of `IsOrderFunction`. -/
theorem isOrderFunction_def [SeparationOrder α] {K : Type*} [Preorder K] [Zero K] (f : α → K) :
    IsOrderFunction f ↔ (∀ s : α, 0 ≤ f s) ∧ (∀ s : α, f (SeparationOrder.rev s) = f s) :=
  Iff.rfl

/-- An order function takes nonnegative values. -/
theorem IsOrderFunction.nonneg [SeparationOrder α] {K : Type*} [Preorder K] [Zero K]
    {f : α → K} (hf : IsOrderFunction f) (s : α) : 0 ≤ f s := hf.1 s

/-- An order function is invariant under `rev`. -/
theorem IsOrderFunction.rev_eq [SeparationOrder α] {K : Type*} [Preorder K] [Zero K]
    {f : α → K} (hf : IsOrderFunction f) (s : α) : f (SeparationOrder.rev s) = f s := hf.2 s

/-- The sublevel separation system `S_k = {s ∈ S | f s < k}` of elements of `S` of order `< k`. -/
@[expose] def sublevel (S : Set α) {K : Type*} [LT K] (f : α → K) (k : K) : Set α :=
  {s ∈ S | f s < k}

/-- Definitional expansion of `sublevel`. -/
theorem sublevel_def (S : Set α) {K : Type*} [LT K] (f : α → K) (k : K) :
    sublevel S f k = {s ∈ S | f s < k} := rfl

@[simp, grind =]
theorem mem_sublevel_iff {S : Set α} {K : Type*} [LT K] {f : α → K} {k : K} {s : α} :
    s ∈ sublevel S f k ↔ s ∈ S ∧ f s < k := Iff.rfl

/-- Sublevel sets are monotone in the threshold `k`. -/
theorem sublevel_mono_right {S : Set α} {K : Type*} [Preorder K] {f : α → K}
    {k₁ k₂ : K} (hk : k₁ ≤ k₂) : sublevel S f k₁ ⊆ sublevel S f k₂ :=
  fun _ hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 hk⟩

/-- Sublevel sets are monotone in the ambient subset `S`. -/
theorem sublevel_mono_left {S₁ S₂ : Set α} {K : Type*} [LT K] {f : α → K} {k : K}
    (hS : S₁ ⊆ S₂) : sublevel S₁ f k ⊆ sublevel S₂ f k :=
  fun _ hs ↦ ⟨hS hs.1, hs.2⟩

/-- Sublevel sets of an involution-closed subsystem under a symmetric function are
involution-closed. -/
theorem IsRevClosed.sublevel [SeparationOrder α] {S : Set α} (hS : IsRevClosed S)
    {K : Type*} [LT K] {f : α → K} (hsym : ∀ s : α, f (SeparationOrder.rev s) = f s) (k : K) :
    IsRevClosed (sublevel S f k) :=
  fun s hs ↦ ⟨hS hs.1, by change f (SeparationOrder.rev s) < k; simpa only [hsym s] using hs.2⟩

/-- Restricting an orientation of `sublevel S f k₂` to `sublevel S f k₁` (`k₁ ≤ k₂`) yields an
orientation of `sublevel S f k₁` whenever `S` and `f` are symmetric under `rev`. -/
theorem IsOrientation.sublevel [SeparationOrder α] {S : Set α} (hS : IsRevClosed S)
    {K : Type*} [Preorder K] {f : α → K} (hsym : ∀ s : α, f (SeparationOrder.rev s) = f s)
    {k₁ k₂ : K} (hk : k₁ ≤ k₂) {O : Set α} (hO : IsOrientation (sublevel S f k₂) O) :
    IsOrientation (sublevel S f k₁) (O ∩ sublevel S f k₁) :=
  hO.inter_subset (hS.sublevel hsym k₁) (sublevel_mono_right hk)

/-- Structural submodularity in a `SeparationLattice`: for any `r, s ∈ S`, either `r ⊓ s ∈ S`
or `r ⊔ s ∈ S`. -/
@[expose] def IsStructurallySubmodular [SeparationLattice α] (S : Set α) : Prop :=
  Separation.IsStructurallySubmodular S

/-- Definitional expansion of `IsStructurallySubmodular`. -/
theorem isStructurallySubmodular_def [SeparationLattice α] (S : Set α) :
    IsStructurallySubmodular S ↔ ∀ ⦃r s : α⦄, r ∈ S → s ∈ S → r ⊓ s ∈ S ∨ r ⊔ s ∈ S := by
  rw [IsStructurallySubmodular, Separation.isStructurallySubmodular_iff]
  exact forall₄_congr fun _ _ _ _ ↦ or_comm

/-- Any submodular function on a linearly ordered commutative additive monoid satisfies
`f (r ⊓ s) ≤ max (f r) (f s) ∨ f (r ⊔ s) ≤ max (f r) (f s)`. -/
theorem submodular_inf_or_sup_le_max [Lattice α] {K : Type*}
    [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] [AddLeftStrictMono K]
    {f : α → K} (hf : TauCeti.IsSubmodular f) (r s : α) :
    f (r ⊓ s) ≤ max (f r) (f s) ∨ f (r ⊔ s) ≤ max (f r) (f s) := by
  by_contra! h
  have h1 : max (f r) (f s) + max (f r) (f s) < f (r ⊔ s) + f (r ⊓ s) :=
    add_lt_add h.2 h.1
  have h2 : f (r ⊔ s) + f (r ⊓ s) ≤ max (f r) (f s) + max (f r) (f s) :=
    (hf.apply r s).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  exact (not_le_of_gt h1) h2

/-- A sublevel set of a monotone composition `φ ∘ f` of a submodular function `f` on a sublattice
`S` is structurally submodular. -/
theorem isStructurallySubmodular_sublevel_of_monotone_comp [SeparationLattice α]
    {S : Set α} (hinf : ∀ ⦃r s : α⦄, r ∈ S → s ∈ S → r ⊓ s ∈ S)
    (hsup : ∀ ⦃r s : α⦄, r ∈ S → s ∈ S → r ⊔ s ∈ S)
    {K M : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] [AddLeftStrictMono K]
    [LinearOrder M] {f : α → K} (hf : TauCeti.IsSubmodular f)
    {φ : K → M} (hφ : Monotone φ) (k : M) :
    IsStructurallySubmodular (sublevel S (φ ∘ f) k) := by
  refine (isStructurallySubmodular_def _).mpr fun r s hr hs ↦ ?_
  rcases submodular_inf_or_sup_le_max hf r s with hle | hle
  · refine Or.inl ⟨hinf hr.1 hs.1, ?_⟩
    have hmax : φ (max (f r) (f s)) < k := by
      rw [hφ.map_max]
      exact max_lt hr.2 hs.2
    exact lt_of_le_of_lt (hφ hle) hmax
  · refine Or.inr ⟨hsup hr.1 hs.1, ?_⟩
    have hmax : φ (max (f r) (f s)) < k := by
      rw [hφ.map_max]
      exact max_lt hr.2 hs.2
    exact lt_of_le_of_lt (hφ hle) hmax

/-- A sublevel set of a submodular function on a sublattice `S` is structurally submodular. -/
theorem isStructurallySubmodular_sublevel_of_isSubmodular [SeparationLattice α]
    {S : Set α} (hinf : ∀ ⦃r s : α⦄, r ∈ S → s ∈ S → r ⊓ s ∈ S)
    (hsup : ∀ ⦃r s : α⦄, r ∈ S → s ∈ S → r ⊔ s ∈ S)
    {K : Type*} [AddCommMonoid K] [LinearOrder K] [IsOrderedAddMonoid K] [AddLeftStrictMono K]
    {f : α → K} (hf : TauCeti.IsSubmodular f) (k : K) :
    IsStructurallySubmodular (sublevel S f k) :=
  isStructurallySubmodular_sublevel_of_monotone_comp hinf hsup hf monotone_id k

end OrderFunctions

/-! ### 4. Concrete Witnesses on `ℤ × ℤᵒᵈ` -/

section Witnesses

/-- Symmetric sublattice box `[-2, 2] × [-2, 2]` in `ℤ × ℤᵒᵈ` avoiding the self-dual diagonal. -/
@[expose] def intBox : Set (ℤ × ℤᵒᵈ) :=
  {x | -2 ≤ x.1 ∧ x.1 ≤ 2 ∧ -2 ≤ OrderDual.ofDual x.2 ∧ OrderDual.ofDual x.2 ≤ 2 ∧
    x.1 ≠ OrderDual.ofDual x.2}

/-- Strict lower-half subset `{x ∈ intBox | x.1 < ofDual x.2}`. -/
@[expose] def intBoxPos : Set (ℤ × ℤᵒᵈ) :=
  {x ∈ intBox | x.1 < OrderDual.ofDual x.2}

/-- `intBox` is closed under orientation reversal. -/
theorem isRevClosed_intBox : IsRevClosed intBox := by
  rintro x ⟨h1, h2, h3, h4, hne⟩
  exact ⟨h3, h4, h1, h2, fun h ↦ hne h.symm⟩

/-- `intBoxPos` is an orientation of `intBox`. -/
theorem isOrientation_intBoxPos : IsOrientation intBox intBoxPos := by
  refine (isOrientation_def _ _).mpr ⟨fun _ h ↦ h.1, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x.1 (OrderDual.ofDual x.2) with hlt | heq | hgt
  · refine ⟨Or.inl ⟨hx, hlt⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    exact absurd h1.2 (not_lt_of_gt h2.2)
  · exact absurd heq hx.2.2.2.2
  · refine ⟨Or.inr ⟨isRevClosed_intBox hx, hgt⟩, fun ⟨h1, _⟩ ↦ ?_⟩
    exact absurd h1.2 (not_lt_of_gt hgt)

/-- `intBoxPos` is a consistent orientation. -/
theorem isConsistentOrientation_intBoxPos : IsConsistentOrientation intBoxPos := by
  refine (isConsistentOrientation_def _).mpr fun r s hle _ hr hs ↦ ?_
  have hrlt : OrderDual.ofDual r.2 < r.1 := hr.2
  have hslt : s.1 < OrderDual.ofDual s.2 := hs.2
  have h1 : r.1 ≤ s.1 := hle.1
  have h2 : OrderDual.ofDual s.2 ≤ OrderDual.ofDual r.2 := OrderDual.ofDual_le_ofDual.mpr hle.2
  omega

/-- Concrete non-consistent partial orientation on `ℤ × ℤᵒᵈ`: `r = (-2, toDual 1)` and
`s = (-1, toDual 0)` satisfy `r ≤ s` with distinct unoriented pairs, yet `rev r` and `s` both
lie in the pair. -/
@[expose] def intInconsistentPair : Set (ℤ × ℤᵒᵈ) :=
  {(1, OrderDual.toDual (-2)), (-1, OrderDual.toDual 0)}

/-- `intInconsistentPair` is a partial orientation but fails `IsConsistentOrientation`. -/
theorem not_isConsistentOrientation_intInconsistentPair :
    IsPartialOrientation intInconsistentPair ∧ ¬ IsConsistentOrientation intInconsistentPair := by
  refine ⟨?_, ?_⟩
  · intro x hx hrev
    rcases hx with rfl | rfl <;> rcases hrev with h | h <;>
      simp [Prod.ext_iff] at h
  · intro hcon
    let r : ℤ × ℤᵒᵈ := (-2, OrderDual.toDual 1)
    let s : ℤ × ℤᵒᵈ := (-1, OrderDual.toDual 0)
    have hle : r ≤ s := ⟨by decide, OrderDual.toDual_le_toDual.mpr (by decide)⟩
    have hne : SeparationOrder.unoriented r ≠ SeparationOrder.unoriented s := by
      intro heq
      have hmem : r ∈ SeparationOrder.unoriented s := heq ▸ Or.inl rfl
      rcases hmem with h | h <;> simp [r, s, Prod.ext_iff] at h
    exact (isConsistentOrientation_def _).mp hcon hle hne (Or.inl rfl) (Or.inr rfl)

/-- The `ℓ¹` order function `(a, b) ↦ |a| + |b|` on `ℤ × ℤᵒᵈ` is symmetric and nonnegative. -/
theorem isOrderFunction_intAbsSum :
    IsOrderFunction (fun x : ℤ × ℤᵒᵈ ↦ x.1.natAbs + (OrderDual.ofDual x.2).natAbs) := by
  refine ⟨fun _ ↦ Nat.zero_le _, fun x ↦ ?_⟩
  simp [Nat.add_comm]

/-- Submodularity of `(a, b) ↦ |a| + |b|` on `ℤ × ℤᵒᵈ`. -/
theorem isSubmodular_intAbsSum :
    TauCeti.IsSubmodular (fun x : ℤ × ℤᵒᵈ ↦ x.1.natAbs + (OrderDual.ofDual x.2).natAbs) := by
  rw [TauCeti.isSubmodular_def]
  intro x y
  have h1 : (max x.1 y.1).natAbs + (min x.1 y.1).natAbs = x.1.natAbs + y.1.natAbs := by
    rcases le_total x.1 y.1 with h | h <;> simp [h, Nat.add_comm]
  have h2 : (min (OrderDual.ofDual x.2) (OrderDual.ofDual y.2)).natAbs +
      (max (OrderDual.ofDual x.2) (OrderDual.ofDual y.2)).natAbs =
      (OrderDual.ofDual x.2).natAbs + (OrderDual.ofDual y.2).natAbs := by
    rcases le_total (OrderDual.ofDual x.2) (OrderDual.ofDual y.2) with h | h <;>
      simp [h, Nat.add_comm]
  change ((x ⊔ y).1.natAbs + (OrderDual.ofDual (x ⊔ y).2).natAbs) +
      ((x ⊓ y).1.natAbs + (OrderDual.ofDual (x ⊓ y).2).natAbs) ≤
      (x.1.natAbs + (OrderDual.ofDual x.2).natAbs) + (y.1.natAbs + (OrderDual.ofDual y.2).natAbs)
  have hsup1 : (x ⊔ y).1 = max x.1 y.1 := rfl
  have hinf1 : (x ⊓ y).1 = min x.1 y.1 := rfl
  have hsup2 : OrderDual.ofDual (x ⊔ y).2 = min (OrderDual.ofDual x.2) (OrderDual.ofDual y.2) :=
    rfl
  have hinf2 : OrderDual.ofDual (x ⊓ y).2 = max (OrderDual.ofDual x.2) (OrderDual.ofDual y.2) :=
    rfl
  rw [hsup1, hinf1, hsup2, hinf2]
  omega

/-- Concrete structural submodularity witness on `ℤ × ℤᵒᵈ`. -/
theorem isStructurallySubmodular_intSublevel (k : ℕ) :
    IsStructurallySubmodular
      (sublevel Set.univ (fun x : ℤ × ℤᵒᵈ ↦ x.1.natAbs + (OrderDual.ofDual x.2).natAbs) k) :=
  isStructurallySubmodular_sublevel_of_isSubmodular (fun _ _ _ _ ↦ trivial)
    (fun _ _ _ _ ↦ trivial) isSubmodular_intAbsSum k

end Witnesses

end Combinatorics
