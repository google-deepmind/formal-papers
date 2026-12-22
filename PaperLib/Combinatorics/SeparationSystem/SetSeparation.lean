module

public import PaperLib.Combinatorics.SeparationSystem.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Set Separations, Set Partitions, Profiles, Tangles, and Incidence Order Functions

Canonical lattice universes of oriented separations (`SetSeparation V`) and bipartitions
(`SetPartition V`) of an arbitrary set `V`, together with profiles, regularity, three-set
tangle consistency, and submodular incidence-based order functions.

## Main declarations

- `Combinatorics.SetSeparation`: oriented set separations `(A, B)` with `A ∪ B = Set.univ`,
  equipped with `SeparationLattice (SetSeparation V)`, `SetSeparation.sides`,
  `SetSeparation.sepSet`, `SetSeparation.ofCompl`, and `SetSeparation.unoriented_eq_iff_sides`.
- `Combinatorics.SetPartition`: oriented bipartitions `(A, B)` with `Disjoint A B` and
  `A ∪ B = Set.univ`, equipped with `SeparationLattice (SetPartition V)` and the lattice
  homomorphism `SetPartition.toLatticeHom : LatticeHom (SetPartition V) (SetSeparation V)`.
- `Combinatorics.IsTripleFree`, `Combinatorics.IsSetTangle`, `Combinatorics.IsRegular`,
  `Combinatorics.IsProfileProp`, `Combinatorics.IsProfile`, `Combinatorics.IsRegularProfile`,
  `Combinatorics.IsSetTangle.toIsRegularProfile`, `Combinatorics.IsPartitionTripleFree`,
  `Combinatorics.IsPartitionTangle`: tangle and profile axioms on set separations and partitions.
- `Combinatorics.fiberOrder`, `Combinatorics.incidenceOrder`,
  `Combinatorics.partitionFiberOrder`, `Combinatorics.partitionIncidenceOrder`: incidence-based
  order functions, symmetry, nonnegativity, `two_mul_fiberOrder_eq`, and submodularity
  (`isSubmodular_fiberOrder`, `isSubmodular_incidenceOrder`,
  `isSubmodular_partitionFiberOrder`, `isSubmodular_partitionIncidenceOrder`).
- Witnesses on `Fin 3` and `Fin 4`: `Combinatorics.fin3PrincipalPartitionTangle`,
  `Combinatorics.isPartitionTangle_fin3Principal`, `Combinatorics.fin4SmallSepOrientation`,
  `Combinatorics.isSetTangle_fin4SmallSep`.

## References

* Reinhard Diestel, Christian Elbracht, Joshua Erde, Maximilian Teegen, *Duality and tangles of
  set separations*, arXiv:2109.08398 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### 1. Set Separations -/

section SetSeparation

/-- An oriented set separation `(fst, snd)` of `V`: a pair of subsets whose union is `Set.univ`. -/
structure SetSeparation (V : Type*) where
  /-- The first side `A` (the side oriented away from). -/
  fst : Set V
  /-- The second side `B` (the side oriented towards). -/
  snd : Set V
  /-- The two sides cover `V`. -/
  union_eq : fst ∪ snd = Set.univ

@[ext]
theorem SetSeparation.ext {V : Type*} {s₁ s₂ : SetSeparation V}
    (h₁ : s₁.fst = s₂.fst) (h₂ : s₁.snd = s₂.snd) : s₁ = s₂ := by
  cases s₁; cases s₂; cases h₁; cases h₂; rfl

/-- The unoriented pair `{fst, snd}` of sides of a set separation. -/
def SetSeparation.sides {V : Type*} (s : SetSeparation V) : Set (Set V) :=
  {s.fst, s.snd}

/-- Definitional expansion of `SetSeparation.sides`. -/
theorem SetSeparation.sides_def {V : Type*} (s : SetSeparation V) :
    s.sides = {s.fst, s.snd} := by rfl

@[simp, grind =]
theorem SetSeparation.mem_sides_iff {V : Type*} {s : SetSeparation V} {A : Set V} :
    A ∈ s.sides ↔ A = s.fst ∨ A = s.snd := Iff.rfl

/-- The separator `fst ∩ snd` of an oriented set separation. -/
def SetSeparation.sepSet {V : Type*} (s : SetSeparation V) : Set V :=
  s.fst ∩ s.snd

/-- Definitional expansion of `SetSeparation.sepSet`. -/
theorem SetSeparation.sepSet_def {V : Type*} (s : SetSeparation V) :
    s.sepSet = s.fst ∩ s.snd := by rfl

/-- Every element of `V` lies in at least one side of `s`. -/
theorem SetSeparation.mem_fst_or_snd {V : Type*} (s : SetSeparation V) (v : V) :
    v ∈ s.fst ∨ v ∈ s.snd :=
  (Set.mem_union _ _ _).mp (s.union_eq.symm ▸ Set.mem_univ v)

/-- The complement of `s.fst` is contained in `s.snd`. -/
theorem SetSeparation.compl_fst_subset_snd {V : Type*} (s : SetSeparation V) :
    s.fstᶜ ⊆ s.snd := by
  intro v hv
  exact (s.mem_fst_or_snd v).resolve_left hv

/-- The complement of `s.snd` is contained in `s.fst`. -/
theorem SetSeparation.compl_snd_subset_fst {V : Type*} (s : SetSeparation V) :
    s.sndᶜ ⊆ s.fst := by
  intro v hv
  exact (s.mem_fst_or_snd v).resolve_right hv

/-- The separation `(A, Aᶜ)` induced by a single subset `A`. -/
def SetSeparation.ofCompl {V : Type*} (A : Set V) : SetSeparation V where
  fst := A
  snd := Aᶜ
  union_eq := Set.union_compl_self A

@[simp, grind =]
theorem SetSeparation.ofCompl_fst {V : Type*} (A : Set V) :
    (SetSeparation.ofCompl A).fst = A := by rfl

@[simp, grind =]
theorem SetSeparation.ofCompl_snd {V : Type*} (A : Set V) :
    (SetSeparation.ofCompl A).snd = Aᶜ := by rfl

/-- The maximal-overlap separation `(Set.univ, Set.univ)`. -/
@[expose] def SetSeparation.univPair (V : Type*) : SetSeparation V where
  fst := Set.univ
  snd := Set.univ
  union_eq := Set.union_self Set.univ

/-- The bottom separation `(∅, Set.univ)`. -/
@[expose] def SetSeparation.emptyUniv (V : Type*) : SetSeparation V where
  fst := ∅
  snd := Set.univ
  union_eq := Set.empty_union Set.univ

/-- The top separation `(Set.univ, ∅)`. -/
@[expose] def SetSeparation.univEmpty (V : Type*) : SetSeparation V where
  fst := Set.univ
  snd := ∅
  union_eq := Set.union_empty Set.univ

theorem setSeparation_sup_union {V : Type*} (r s : SetSeparation V) :
    (r.fst ∪ s.fst) ∪ (r.snd ∩ s.snd) = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
  rcases r.mem_fst_or_snd v with hr | hr <;> rcases s.mem_fst_or_snd v with hs | hs <;> tauto

theorem setSeparation_inf_union {V : Type*} (r s : SetSeparation V) :
    (r.fst ∩ s.fst) ∪ (r.snd ∪ s.snd) = Set.univ := by
  ext v
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
  rcases r.mem_fst_or_snd v with hr | hr <;> rcases s.mem_fst_or_snd v with hs | hs <;> tauto

/-- Canonical separation lattice on `SetSeparation V`:
`(A, B) ≤ (C, D) ↔ A ⊆ C ∧ D ⊆ B`, `(A, B) ⊔ (C, D) = (A ∪ C, B ∩ D)`,
`(A, B) ⊓ (C, D) = (A ∩ C, B ∪ D)`, and `rev (A, B) = (B, A)`. -/
instance SetSeparation.instSeparationLattice {V : Type*} :
    SeparationLattice (SetSeparation V) where
  le r s := r.fst ⊆ s.fst ∧ s.snd ⊆ r.snd
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := SetSeparation.ext
    (Set.Subset.antisymm h₁₂.1 h₂₁.1) (Set.Subset.antisymm h₂₁.2 h₁₂.2)
  sup r s := ⟨r.fst ∪ s.fst, r.snd ∩ s.snd, setSeparation_sup_union r s⟩
  le_sup_left _ _ := ⟨Set.subset_union_left, Set.inter_subset_left⟩
  le_sup_right _ _ := ⟨Set.subset_union_right, Set.inter_subset_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨Set.union_subset h₁.1 h₂.1, Set.subset_inter h₁.2 h₂.2⟩
  inf r s := ⟨r.fst ∩ s.fst, r.snd ∪ s.snd, setSeparation_inf_union r s⟩
  inf_le_left _ _ := ⟨Set.inter_subset_left, Set.subset_union_left⟩
  inf_le_right _ _ := ⟨Set.inter_subset_right, Set.subset_union_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨Set.subset_inter h₁.1 h₂.1, Set.union_subset h₁.2 h₂.2⟩
  sepInv s := ⟨s.snd, s.fst, Set.union_comm s.snd s.fst ▸ s.union_eq⟩
  sepInv_sepInv _ := SetSeparation.ext rfl rfl
  sepInv_le_sepInv_iff _ _ := and_comm

@[simp, grind =]
theorem SetSeparation.le_iff {V : Type*} {r s : SetSeparation V} :
    r ≤ s ↔ r.fst ⊆ s.fst ∧ s.snd ⊆ r.snd := Iff.rfl

@[simp, grind =]
theorem SetSeparation.sup_fst {V : Type*} (r s : SetSeparation V) :
    (r ⊔ s).fst = r.fst ∪ s.fst := rfl

@[simp, grind =]
theorem SetSeparation.sup_snd {V : Type*} (r s : SetSeparation V) :
    (r ⊔ s).snd = r.snd ∩ s.snd := rfl

@[simp, grind =]
theorem SetSeparation.inf_fst {V : Type*} (r s : SetSeparation V) :
    (r ⊓ s).fst = r.fst ∩ s.fst := rfl

@[simp, grind =]
theorem SetSeparation.inf_snd {V : Type*} (r s : SetSeparation V) :
    (r ⊓ s).snd = r.snd ∪ s.snd := rfl

@[simp, grind =]
theorem SetSeparation.rev_fst {V : Type*} (s : SetSeparation V) :
    (SeparationOrder.rev s).fst = s.snd := rfl

@[simp, grind =]
theorem SetSeparation.rev_snd {V : Type*} (s : SetSeparation V) :
    (SeparationOrder.rev s).snd = s.fst := rfl

@[simp, grind =]
theorem SetSeparation.sides_rev {V : Type*} (s : SetSeparation V) :
    (SeparationOrder.rev s).sides = s.sides := by
  ext A; simp [or_comm]

/-- Two oriented set separations determine the same unoriented separation iff they have the same
unordered pair of sides. -/
theorem SetSeparation.unoriented_eq_iff_sides {V : Type*} {r s : SetSeparation V} :
    SeparationOrder.unoriented r = SeparationOrder.unoriented s ↔ r.sides = s.sides := by
  rw [SeparationOrder.unoriented_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · rfl
    · exact SetSeparation.sides_rev s
  · intro h
    have hf : r.fst ∈ s.sides := h ▸ Or.inl rfl
    have hs : r.snd ∈ s.sides := h ▸ Or.inr rfl
    have hsf : s.fst ∈ r.sides := h.symm ▸ Or.inl rfl
    have hss : s.snd ∈ r.sides := h.symm ▸ Or.inr rfl
    rcases hf with hf | hf <;> rcases hs with hs | hs
    · have h1 : s.snd = s.fst := by
        rcases hss with hss | hss
        · exact hss.trans hf
        · exact hss.trans hs
      exact Or.inl (SetSeparation.ext hf (hs.trans h1.symm))
    · exact Or.inl (SetSeparation.ext hf hs)
    · exact Or.inr (SetSeparation.ext hf hs)
    · have h1 : s.fst = s.snd := by
        rcases hsf with hsf | hsf
        · exact hsf.trans hf
        · exact hsf.trans hs
      exact Or.inl (SetSeparation.ext (hf.trans h1.symm) hs)

end SetSeparation

/-! ### 2. Set Partitions -/

section SetPartition

/-- An oriented bipartition `(fst, snd)` of `V`: disjoint subsets covering `Set.univ`. -/
structure SetPartition (V : Type*) where
  /-- The first part `A`. -/
  fst : Set V
  /-- The second part `B`. -/
  snd : Set V
  /-- The two parts are disjoint. -/
  disjoint : Disjoint fst snd
  /-- The two parts cover `V`. -/
  union_eq : fst ∪ snd = Set.univ

@[ext]
theorem SetPartition.ext {V : Type*} {p₁ p₂ : SetPartition V}
    (h₁ : p₁.fst = p₂.fst) (h₂ : p₁.snd = p₂.snd) : p₁ = p₂ := by
  cases p₁; cases p₂; cases h₁; cases h₂; rfl

/-- Forgetful embedding of a set partition into `SetSeparation V`. -/
@[expose] def SetPartition.toSetSeparation {V : Type*} (p : SetPartition V) : SetSeparation V where
  fst := p.fst
  snd := p.snd
  union_eq := p.union_eq

/-- Definitional expansion of `SetPartition.toSetSeparation`. -/
theorem SetPartition.toSetSeparation_def {V : Type*} (p : SetPartition V) :
    p.toSetSeparation = ⟨p.fst, p.snd, p.union_eq⟩ := rfl

@[simp, grind =]
theorem SetPartition.toSetSeparation_fst {V : Type*} (p : SetPartition V) :
    p.toSetSeparation.fst = p.fst := rfl

@[simp, grind =]
theorem SetPartition.toSetSeparation_snd {V : Type*} (p : SetPartition V) :
    p.toSetSeparation.snd = p.snd := rfl

/-- `SetPartition.toSetSeparation` is injective. -/
theorem SetPartition.toSetSeparation_injective {V : Type*} :
    Function.Injective (SetPartition.toSetSeparation (V := V)) := by
  intro p₁ p₂ h
  exact SetPartition.ext (congrArg SetSeparation.fst h) (congrArg SetSeparation.snd h)

@[simp, grind =]
theorem SetPartition.toSetSeparation_inj {V : Type*} {p₁ p₂ : SetPartition V} :
    p₁.toSetSeparation = p₂.toSetSeparation ↔ p₁ = p₂ :=
  SetPartition.toSetSeparation_injective.eq_iff

/-- The second part of a partition equals the complement of the first part. -/
theorem SetPartition.snd_eq_compl {V : Type*} (p : SetPartition V) : p.snd = p.fstᶜ := by
  ext v
  have hdisj := Set.disjoint_left.mp p.disjoint
  have hor := (Set.mem_union _ _ _).mp (p.union_eq.symm ▸ Set.mem_univ v)
  exact ⟨fun hv hfst ↦ hdisj hfst hv, fun hnot ↦ hor.resolve_left hnot⟩

/-- The first part of a partition equals the complement of the second part. -/
theorem SetPartition.fst_eq_compl {V : Type*} (p : SetPartition V) : p.fst = p.sndᶜ := by
  rw [p.snd_eq_compl, compl_compl]

/-- The bipartition `(A, Aᶜ)` induced by a subset `A`. -/
def SetPartition.ofSubset {V : Type*} (A : Set V) : SetPartition V where
  fst := A
  snd := Aᶜ
  disjoint := disjoint_compl_right
  union_eq := Set.union_compl_self A

@[simp, grind =]
theorem SetPartition.ofSubset_fst {V : Type*} (A : Set V) :
    (SetPartition.ofSubset A).fst = A := by rfl

@[simp, grind =]
theorem SetPartition.ofSubset_snd {V : Type*} (A : Set V) :
    (SetPartition.ofSubset A).snd = Aᶜ := by rfl

/-- Canonical separation lattice on `SetPartition V`. -/
instance SetPartition.instSeparationLattice {V : Type*} :
    SeparationLattice (SetPartition V) where
  le p q := p.fst ⊆ q.fst ∧ q.snd ⊆ p.snd
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := SetPartition.ext
    (Set.Subset.antisymm h₁₂.1 h₂₁.1) (Set.Subset.antisymm h₂₁.2 h₁₂.2)
  sup p q :=
    ⟨p.fst ∪ q.fst, p.snd ∩ q.snd,
      Set.disjoint_union_left.mpr
        ⟨Set.disjoint_of_subset_right Set.inter_subset_left p.disjoint,
         Set.disjoint_of_subset_right Set.inter_subset_right q.disjoint⟩,
      setSeparation_sup_union p.toSetSeparation q.toSetSeparation⟩
  le_sup_left _ _ := ⟨Set.subset_union_left, Set.inter_subset_left⟩
  le_sup_right _ _ := ⟨Set.subset_union_right, Set.inter_subset_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨Set.union_subset h₁.1 h₂.1, Set.subset_inter h₁.2 h₂.2⟩
  inf p q :=
    ⟨p.fst ∩ q.fst, p.snd ∪ q.snd,
      Set.disjoint_union_right.mpr
        ⟨Set.disjoint_of_subset_left Set.inter_subset_left p.disjoint,
         Set.disjoint_of_subset_left Set.inter_subset_right q.disjoint⟩,
      setSeparation_inf_union p.toSetSeparation q.toSetSeparation⟩
  inf_le_left _ _ := ⟨Set.inter_subset_left, Set.subset_union_left⟩
  inf_le_right _ _ := ⟨Set.inter_subset_right, Set.subset_union_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨Set.subset_inter h₁.1 h₂.1, Set.union_subset h₁.2 h₂.2⟩
  sepInv p := ⟨p.snd, p.fst, p.disjoint.symm, Set.union_comm p.snd p.fst ▸ p.union_eq⟩
  sepInv_sepInv _ := SetPartition.ext rfl rfl
  sepInv_le_sepInv_iff _ _ := and_comm

@[simp, grind =]
theorem SetPartition.le_iff {V : Type*} {p q : SetPartition V} :
    p ≤ q ↔ p.fst ⊆ q.fst ∧ q.snd ⊆ p.snd := Iff.rfl

@[simp, grind =]
theorem SetPartition.sup_fst {V : Type*} (p q : SetPartition V) :
    (p ⊔ q).fst = p.fst ∪ q.fst := rfl

@[simp, grind =]
theorem SetPartition.sup_snd {V : Type*} (p q : SetPartition V) :
    (p ⊔ q).snd = p.snd ∩ q.snd := rfl

@[simp, grind =]
theorem SetPartition.inf_fst {V : Type*} (p q : SetPartition V) :
    (p ⊓ q).fst = p.fst ∩ q.fst := rfl

@[simp, grind =]
theorem SetPartition.inf_snd {V : Type*} (p q : SetPartition V) :
    (p ⊓ q).snd = p.snd ∪ q.snd := rfl

@[simp, grind =]
theorem SetPartition.rev_fst {V : Type*} (p : SetPartition V) :
    (SeparationOrder.rev p).fst = p.snd := rfl

@[simp, grind =]
theorem SetPartition.rev_snd {V : Type*} (p : SetPartition V) :
    (SeparationOrder.rev p).snd = p.fst := rfl

@[simp, grind =]
theorem SetPartition.toSetSeparation_rev {V : Type*} (p : SetPartition V) :
    (SeparationOrder.rev p).toSetSeparation = SeparationOrder.rev p.toSetSeparation := rfl

@[simp, grind =]
theorem SetPartition.toSetSeparation_sup {V : Type*} (p q : SetPartition V) :
    (p ⊔ q).toSetSeparation = p.toSetSeparation ⊔ q.toSetSeparation := rfl

@[simp, grind =]
theorem SetPartition.toSetSeparation_inf {V : Type*} (p q : SetPartition V) :
    (p ⊓ q).toSetSeparation = p.toSetSeparation ⊓ q.toSetSeparation := rfl

theorem SetPartition.toSetSeparation_le_iff {V : Type*} {p q : SetPartition V} :
    p.toSetSeparation ≤ q.toSetSeparation ↔ p ≤ q := Iff.rfl

/-- `SetPartition.toSetSeparation` as a `LatticeHom` into `SetSeparation V`. -/
def SetPartition.toLatticeHom (V : Type*) : LatticeHom (SetPartition V) (SetSeparation V) where
  toFun := SetPartition.toSetSeparation
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

@[simp, grind =]
theorem SetPartition.toLatticeHom_apply {V : Type*} (p : SetPartition V) :
    SetPartition.toLatticeHom V p = p.toSetSeparation := by rfl

end SetPartition

/-! ### 3. Profiles, Regularity, and Tangles -/

section TanglesAndProfiles

variable {V : Type*}

/-- Three-set tangle consistency (`†`): no three separations in `O` have first sides covering
all of `V`. -/
def IsTripleFree (O : Set (SetSeparation V)) : Prop :=
  ∀ ⦃s₁ s₂ s₃ : SetSeparation V⦄, s₁ ∈ O → s₂ ∈ O → s₃ ∈ O →
    s₁.fst ∪ s₂.fst ∪ s₃.fst ≠ Set.univ

/-- Definitional expansion of `IsTripleFree`. -/
theorem isTripleFree_def (O : Set (SetSeparation V)) :
    IsTripleFree O ↔ ∀ ⦃s₁ s₂ s₃ : SetSeparation V⦄, s₁ ∈ O → s₂ ∈ O → s₃ ∈ O →
      s₁.fst ∪ s₂.fst ∪ s₃.fst ≠ Set.univ := Iff.rfl

/-- A set-separation tangle of `S`: an orientation of `S` satisfying `IsTripleFree`. -/
def IsSetTangle (S O : Set (SetSeparation V)) : Prop :=
  IsOrientation S O ∧ IsTripleFree O

/-- Definitional expansion of `IsSetTangle`. -/
theorem isSetTangle_def (S O : Set (SetSeparation V)) :
    IsSetTangle S O ↔ IsOrientation S O ∧ IsTripleFree O := Iff.rfl

/-- Regularity of a set of oriented separations: `O` contains no cosmall separation
`(Set.univ, B)`. -/
def IsRegular (O : Set (SetSeparation V)) : Prop :=
  ∀ B : Set V, SetSeparation.mk Set.univ B (Set.univ_union B) ∉ O

/-- Definitional expansion of `IsRegular`. -/
theorem isRegular_def (O : Set (SetSeparation V)) :
    IsRegular O ↔ ∀ B : Set V, SetSeparation.mk Set.univ B (Set.univ_union B) ∉ O := Iff.rfl

/-- A set `O` is regular iff no element `s ∈ O` has `s.fst = Set.univ`. -/
theorem isRegular_iff_fst_ne_univ (O : Set (SetSeparation V)) :
    IsRegular O ↔ ∀ ⦃s : SetSeparation V⦄, s ∈ O → s.fst ≠ Set.univ := by
  constructor
  · intro hreg s hs hfst
    have hmem : SetSeparation.mk Set.univ s.snd (Set.univ_union s.snd) ∈ O := by
      have heq : SetSeparation.mk Set.univ s.snd (Set.univ_union s.snd) = s :=
        SetSeparation.ext hfst.symm rfl
      simpa only [heq] using hs
    exact hreg s.snd hmem
  · intro hne B hmem
    exact hne hmem rfl

/-- The profile property for set separations: consistency together with closure against
`{r, s, (r ⊔ s)*}`. -/
def IsProfileProp (O : Set (SetSeparation V)) : Prop :=
  IsConsistentOrientation O ∧
    ∀ ⦃r s : SetSeparation V⦄, r ∈ O → s ∈ O → SeparationOrder.rev (r ⊔ s) ∉ O

/-- Definitional expansion of `IsProfileProp`. -/
theorem isProfileProp_def (O : Set (SetSeparation V)) :
    IsProfileProp O ↔ IsConsistentOrientation O ∧
      ∀ ⦃r s : SetSeparation V⦄, r ∈ O → s ∈ O → SeparationOrder.rev (r ⊔ s) ∉ O := Iff.rfl

/-- A profile of `S`: an orientation of `S` satisfying `IsProfileProp`. -/
def IsProfile (S P : Set (SetSeparation V)) : Prop :=
  IsOrientation S P ∧ IsProfileProp P

/-- Definitional expansion of `IsProfile`. -/
theorem isProfile_def (S P : Set (SetSeparation V)) :
    IsProfile S P ↔ IsOrientation S P ∧ IsProfileProp P := Iff.rfl

/-- A regular profile of `S`: a profile of `S` that is also regular. -/
def IsRegularProfile (S P : Set (SetSeparation V)) : Prop :=
  IsProfile S P ∧ IsRegular P

/-- Definitional expansion of `IsRegularProfile`. -/
theorem isRegularProfile_def (S P : Set (SetSeparation V)) :
    IsRegularProfile S P ↔ IsProfile S P ∧ IsRegular P := Iff.rfl

/-- Every set-separation tangle is a regular profile. -/
theorem IsSetTangle.toIsRegularProfile {S τ : Set (SetSeparation V)} (hτ : IsSetTangle S τ) :
    IsRegularProfile S τ := by
  refine ⟨⟨hτ.1, ⟨?_, ?_⟩⟩, ?_⟩
  · refine (isConsistentOrientation_def _).mpr fun r s hle _ hr hs ↦ ?_
    have huniv : (SeparationOrder.rev r).fst ∪ s.fst ∪ s.fst = Set.univ := by
      ext v
      simp only [SetSeparation.rev_fst, Set.mem_union, Set.mem_univ, iff_true]
      rcases r.mem_fst_or_snd v with hrf | hrs
      · exact Or.inl (Or.inr (hle.1 hrf))
      · exact Or.inl (Or.inl hrs)
    exact hτ.2 hr hs hs huniv
  · intro r s hr hs hrev
    have huniv : r.fst ∪ s.fst ∪ (SeparationOrder.rev (r ⊔ s)).fst = Set.univ := by
      ext v
      simp only [SetSeparation.rev_fst, SetSeparation.sup_snd, Set.mem_union, Set.mem_inter_iff,
        Set.mem_univ, iff_true]
      rcases r.mem_fst_or_snd v with hrf | hrs <;>
        rcases s.mem_fst_or_snd v with hsf | hss <;> tauto
    exact hτ.2 hr hs hrev huniv
  · rw [isRegular_iff_fst_ne_univ]
    intro s hs hfst
    have huniv : s.fst ∪ s.fst ∪ s.fst = Set.univ := by
      rw [hfst, Set.union_self, Set.union_self]
    exact hτ.2 hs hs hs huniv

/-- Three-set tangle consistency (`†`) for set partitions. -/
def IsPartitionTripleFree (O : Set (SetPartition V)) : Prop :=
  ∀ ⦃p₁ p₂ p₃ : SetPartition V⦄, p₁ ∈ O → p₂ ∈ O → p₃ ∈ O →
    p₁.fst ∪ p₂.fst ∪ p₃.fst ≠ Set.univ

/-- Definitional expansion of `IsPartitionTripleFree`. -/
theorem isPartitionTripleFree_def (O : Set (SetPartition V)) :
    IsPartitionTripleFree O ↔ ∀ ⦃p₁ p₂ p₃ : SetPartition V⦄, p₁ ∈ O → p₂ ∈ O → p₃ ∈ O →
      p₁.fst ∪ p₂.fst ∪ p₃.fst ≠ Set.univ := Iff.rfl

/-- A set-partition tangle of `S`: an orientation of `S` satisfying `IsPartitionTripleFree`. -/
def IsPartitionTangle (S O : Set (SetPartition V)) : Prop :=
  IsOrientation S O ∧ IsPartitionTripleFree O

/-- Definitional expansion of `IsPartitionTangle`. -/
theorem isPartitionTangle_def (S O : Set (SetPartition V)) :
    IsPartitionTangle S O ↔ IsOrientation S O ∧ IsPartitionTripleFree O := Iff.rfl

end TanglesAndProfiles

/-! ### 4. Incidence Order Functions and Submodularity -/

section IncidenceOrder

/-- Single-fiber incidence order contribution on a subset `U : Set V`:
`min |U ∩ A| |U ∩ B| - |U ∩ A ∩ B| / 2`. -/
noncomputable def fiberOrder {V : Type*} (U : Set V) (s : SetSeparation V) : ℝ :=
  (min (U ∩ s.fst).ncard (U ∩ s.snd).ncard : ℝ) - ((U ∩ s.fst ∩ s.snd).ncard : ℝ) / 2

/-- Definitional expansion of `fiberOrder`. -/
theorem fiberOrder_def {V : Type*} (U : Set V) (s : SetSeparation V) :
    fiberOrder U s =
      (min (U ∩ s.fst).ncard (U ∩ s.snd).ncard : ℝ) - ((U ∩ s.fst ∩ s.snd).ncard : ℝ) / 2 := by
  rfl

@[simp, grind =]
theorem fiberOrder_rev {V : Type*} (U : Set V) (s : SetSeparation V) :
    fiberOrder U (SeparationOrder.rev s) = fiberOrder U s := by
  have hinter : U ∩ s.snd ∩ s.fst = U ∩ s.fst ∩ s.snd := by
    ext v; simp only [Set.mem_inter_iff]; tauto
  simp only [fiberOrder_def, SetSeparation.rev_fst, SetSeparation.rev_snd, min_comm, hinter]

/-- Exact doubled identity `2 * fiberOrder U s = |U| - ||U ∩ A| - |U ∩ B||` on finite `U`. -/
theorem two_mul_fiberOrder_eq {V : Type*} {U : Set V} (hU : U.Finite) (s : SetSeparation V) :
    2 * fiberOrder U s = (U.ncard : ℝ) -
      ((|((U ∩ s.fst).ncard : ℤ) - ((U ∩ s.snd).ncard : ℤ)| : ℤ) : ℝ) := by
  have hfst : (U ∩ s.fst).Finite := hU.inter_of_left _
  have hsnd : (U ∩ s.snd).Finite := hU.inter_of_left _
  have hunion : (U ∩ s.fst) ∪ (U ∩ s.snd) = U := by
    ext v
    simp only [Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hv
      rcases s.mem_fst_or_snd v with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h⟩
  have hinter : (U ∩ s.fst) ∩ (U ∩ s.snd) = U ∩ s.fst ∩ s.snd := by
    ext v; simp only [Set.mem_inter_iff]; tauto
  have hcard : U.ncard + (U ∩ s.fst ∩ s.snd).ncard =
      (U ∩ s.fst).ncard + (U ∩ s.snd).ncard := by
    have hc := Set.ncard_union_add_ncard_inter (U ∩ s.fst) (U ∩ s.snd) hfst hsnd
    rw [hunion, hinter] at hc
    exact hc
  have hcardZ : (U.ncard : ℤ) + ((U ∩ s.fst ∩ s.snd).ncard : ℤ) =
      ((U ∩ s.fst).ncard : ℤ) + ((U ∩ s.snd).ncard : ℤ) := by
    exact_mod_cast hcard
  rw [fiberOrder_def]
  rcases le_total (U ∩ s.fst).ncard (U ∩ s.snd).ncard with h | h
  · have hleR : ((U ∩ s.fst).ncard : ℝ) ≤ ((U ∩ s.snd).ncard : ℝ) := Nat.cast_le.mpr h
    have hleZ : ((U ∩ s.fst).ncard : ℤ) ≤ ((U ∩ s.snd).ncard : ℤ) := Int.ofNat_le.mpr h
    have habsZ : |((U ∩ s.fst).ncard : ℤ) - ((U ∩ s.snd).ncard : ℤ)| =
        ((U ∩ s.snd).ncard : ℤ) - ((U ∩ s.fst).ncard : ℤ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hleZ), neg_sub]
    rw [min_eq_left hleR, habsZ]
    have hcardR : (U.ncard : ℝ) + ((U ∩ s.fst ∩ s.snd).ncard : ℝ) =
        ((U ∩ s.fst).ncard : ℝ) + ((U ∩ s.snd).ncard : ℝ) := by exact_mod_cast hcard
    push_cast
    linarith
  · have hleR : ((U ∩ s.snd).ncard : ℝ) ≤ ((U ∩ s.fst).ncard : ℝ) := Nat.cast_le.mpr h
    have hleZ : ((U ∩ s.snd).ncard : ℤ) ≤ ((U ∩ s.fst).ncard : ℤ) := Int.ofNat_le.mpr h
    have habsZ : |((U ∩ s.fst).ncard : ℤ) - ((U ∩ s.snd).ncard : ℤ)| =
        ((U ∩ s.fst).ncard : ℤ) - ((U ∩ s.snd).ncard : ℤ) :=
      abs_of_nonneg (sub_nonneg.mpr hleZ)
    rw [min_eq_right hleR, habsZ]
    have hcardR : (U.ncard : ℝ) + ((U ∩ s.fst ∩ s.snd).ncard : ℝ) =
        ((U ∩ s.fst).ncard : ℝ) + ((U ∩ s.snd).ncard : ℝ) := by exact_mod_cast hcard
    push_cast
    linarith

/-- `fiberOrder U s` is nonnegative whenever `U` is finite. -/
theorem fiberOrder_nonneg {V : Type*} {U : Set V} (hU : U.Finite) (s : SetSeparation V) :
    0 ≤ fiberOrder U s := by
  have h2 := two_mul_fiberOrder_eq hU s
  have h1 : (U ∩ s.fst).ncard ≤ U.ncard := Set.ncard_le_ncard Set.inter_subset_left hU
  have h2' : (U ∩ s.snd).ncard ≤ U.ncard := Set.ncard_le_ncard Set.inter_subset_left hU
  have h1Z : ((U ∩ s.fst).ncard : ℤ) ≤ (U.ncard : ℤ) := Int.ofNat_le.mpr h1
  have h2Z : ((U ∩ s.snd).ncard : ℤ) ≤ (U.ncard : ℤ) := Int.ofNat_le.mpr h2'
  have hle : |((U ∩ s.fst).ncard : ℤ) - ((U ∩ s.snd).ncard : ℤ)| ≤ (U.ncard : ℤ) := by
    rw [abs_sub_le_iff]
    constructor <;> omega
  have hleR : ((|((U ∩ s.fst).ncard : ℤ) - ((U ∩ s.snd).ncard : ℤ)| : ℤ) : ℝ) ≤
      (U.ncard : ℝ) := by exact_mod_cast hle
  linarith

/-- `fiberOrder U` is an order function whenever `U` is finite. -/
theorem isOrderFunction_fiberOrder {V : Type*} {U : Set V} (hU : U.Finite) :
    IsOrderFunction (fiberOrder U) :=
  ⟨fiberOrder_nonneg hU, fiberOrder_rev U⟩

private theorem abs_sub_add_abs_sub_le_of_sum_eq {x₁ y₁ x₂ y₂ p₁ q₁ p₂ q₂ : ℤ}
    (hsx : p₁ + q₁ = x₁ + y₁) (hsy : p₂ + q₂ = x₂ + y₂)
    (hx₁ : x₁ ≤ p₁) (hqx₁ : q₁ ≤ x₁)
    (hpx₂ : p₂ ≤ x₂) (hpy₂ : p₂ ≤ y₂) (hxq₂ : x₂ ≤ q₂) :
    |x₁ - x₂| + |y₁ - y₂| ≤ |p₁ - p₂| + |q₁ - q₂| := by
  have hpq : q₁ - q₂ ≤ x₁ - x₂ ∧ q₁ - q₂ ≤ y₁ - y₂ ∧ x₁ - x₂ ≤ p₁ - p₂ ∧ y₁ - y₂ ≤ p₁ - p₂ := by
    omega
  rcases le_or_gt 0 (q₁ - q₂) with hq | hq
  · have hx0 : 0 ≤ x₁ - x₂ := hq.trans hpq.1
    have hy0 : 0 ≤ y₁ - y₂ := hq.trans hpq.2.1
    have hp0 : 0 ≤ p₁ - p₂ := hx0.trans hpq.2.2.1
    rw [abs_of_nonneg hq, abs_of_nonneg hx0, abs_of_nonneg hy0, abs_of_nonneg hp0]
    omega
  · rcases le_or_gt (p₁ - p₂) 0 with hp | hp
    · have hx0 : x₁ - x₂ ≤ 0 := hpq.2.2.1.trans hp
      have hy0 : y₁ - y₂ ≤ 0 := hpq.2.2.2.trans hp
      rw [abs_of_neg hq, abs_of_nonpos hx0, abs_of_nonpos hy0, abs_of_nonpos hp]
      omega
    · rw [abs_of_neg hq, abs_of_nonneg hp.le]
      rcases le_total 0 (x₁ - x₂) with hx0 | hx0 <;> rcases le_total 0 (y₁ - y₂) with hy0 | hy0
      · rw [abs_of_nonneg hx0, abs_of_nonneg hy0]; omega
      · rw [abs_of_nonneg hx0, abs_of_nonpos hy0]; omega
      · rw [abs_of_nonpos hx0, abs_of_nonneg hy0]; omega
      · rw [abs_of_nonpos hx0, abs_of_nonpos hy0]; omega

/-- `fiberOrder U` is submodular on `SetSeparation V` whenever `U` is finite. -/
theorem isSubmodular_fiberOrder {V : Type*} {U : Set V} (hU : U.Finite) :
    TauCeti.IsSubmodular (fiberOrder U) := by
  rw [TauCeti.isSubmodular_def]
  intro r s
  have ha_sum : ((U ∩ (r ⊔ s).fst).ncard : ℤ) + ((U ∩ (r ⊓ s).fst).ncard : ℤ) =
      ((U ∩ r.fst).ncard : ℤ) + ((U ∩ s.fst).ncard : ℤ) := by
    have hu : (U ∩ r.fst) ∪ (U ∩ s.fst) = U ∩ (r ⊔ s).fst := by
      ext v; simp [and_or_left]
    have hi : (U ∩ r.fst) ∩ (U ∩ s.fst) = U ∩ (r ⊓ s).fst := by
      ext v; simp only [Set.mem_inter_iff, SetSeparation.inf_fst]; tauto
    have hc := Set.ncard_union_add_ncard_inter (U ∩ r.fst) (U ∩ s.fst)
      (hU.inter_of_left _) (hU.inter_of_left _)
    rw [hu, hi] at hc
    exact_mod_cast hc
  have hb_sum : ((U ∩ (r ⊔ s).snd).ncard : ℤ) + ((U ∩ (r ⊓ s).snd).ncard : ℤ) =
      ((U ∩ r.snd).ncard : ℤ) + ((U ∩ s.snd).ncard : ℤ) := by
    have hu : (U ∩ r.snd) ∪ (U ∩ s.snd) = U ∩ (r ⊓ s).snd := by
      ext v; simp [and_or_left]
    have hi : (U ∩ r.snd) ∩ (U ∩ s.snd) = U ∩ (r ⊔ s).snd := by
      ext v; simp only [Set.mem_inter_iff, SetSeparation.sup_snd]; tauto
    have hc := Set.ncard_union_add_ncard_inter (U ∩ r.snd) (U ∩ s.snd)
      (hU.inter_of_left _) (hU.inter_of_left _)
    rw [hu, hi] at hc
    have hc' : (U ∩ (r ⊔ s).snd).ncard + (U ∩ (r ⊓ s).snd).ncard =
        (U ∩ r.snd).ncard + (U ∩ s.snd).ncard := by omega
    exact_mod_cast hc'
  have hr_fst_sup : ((U ∩ r.fst).ncard : ℤ) ≤ (U ∩ (r ⊔ s).fst).ncard :=
    Int.ofNat_le.mpr (Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, Or.inl h.2⟩) (hU.inter_of_left _))
  have hr_fst_inf : ((U ∩ (r ⊓ s).fst).ncard : ℤ) ≤ (U ∩ r.fst).ncard :=
    Int.ofNat_le.mpr (Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2.1⟩) (hU.inter_of_left _))
  have hr_snd_sup : ((U ∩ (r ⊔ s).snd).ncard : ℤ) ≤ (U ∩ r.snd).ncard :=
    Int.ofNat_le.mpr (Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2.1⟩) (hU.inter_of_left _))
  have hs_snd_sup : ((U ∩ (r ⊔ s).snd).ncard : ℤ) ≤ (U ∩ s.snd).ncard :=
    Int.ofNat_le.mpr (Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, h.2.2⟩) (hU.inter_of_left _))
  have hr_snd_inf : ((U ∩ r.snd).ncard : ℤ) ≤ (U ∩ (r ⊓ s).snd).ncard :=
    Int.ofNat_le.mpr (Set.ncard_le_ncard (fun _ h ↦ ⟨h.1, Or.inl h.2⟩) (hU.inter_of_left _))
  have habs := abs_sub_add_abs_sub_le_of_sum_eq ha_sum hb_sum
    hr_fst_sup hr_fst_inf
    hr_snd_sup hs_snd_sup hr_snd_inf
  have habsR :
      ((|((U ∩ r.fst).ncard : ℤ) - ((U ∩ r.snd).ncard : ℤ)| : ℤ) : ℝ) +
        ((|((U ∩ s.fst).ncard : ℤ) - ((U ∩ s.snd).ncard : ℤ)| : ℤ) : ℝ) ≤
      ((|((U ∩ (r ⊔ s).fst).ncard : ℤ) - ((U ∩ (r ⊔ s).snd).ncard : ℤ)| : ℤ) : ℝ) +
        ((|((U ∩ (r ⊓ s).fst).ncard : ℤ) - ((U ∩ (r ⊓ s).snd).ncard : ℤ)| : ℤ) : ℝ) := by
    exact_mod_cast habs
  have hsup := two_mul_fiberOrder_eq hU (r ⊔ s)
  have hinf := two_mul_fiberOrder_eq hU (r ⊓ s)
  have hr := two_mul_fiberOrder_eq hU r
  have hs := two_mul_fiberOrder_eq hU s
  linarith

/-- Incidence order of a set separation across a finite family of fibers `F : ι → Set V`:
`∑ i, fiberOrder (F i) s`. -/
noncomputable def incidenceOrder {ι V : Type*} [Fintype ι] (F : ι → Set V)
    (s : SetSeparation V) : ℝ :=
  ∑ i : ι, fiberOrder (F i) s

/-- Definitional expansion of `incidenceOrder`. -/
theorem incidenceOrder_def {ι V : Type*} [Fintype ι] (F : ι → Set V) (s : SetSeparation V) :
    incidenceOrder F s = ∑ i : ι, fiberOrder (F i) s := by rfl

@[simp, grind =]
theorem incidenceOrder_rev {ι V : Type*} [Fintype ι] (F : ι → Set V) (s : SetSeparation V) :
    incidenceOrder F (SeparationOrder.rev s) = incidenceOrder F s := by
  simp only [incidenceOrder_def, fiberOrder_rev]

/-- `incidenceOrder F s` is nonnegative whenever each fiber `F i` is finite. -/
theorem incidenceOrder_nonneg {ι V : Type*} [Fintype ι] {F : ι → Set V}
    (hF : ∀ i, (F i).Finite) (s : SetSeparation V) : 0 ≤ incidenceOrder F s :=
  Finset.sum_nonneg fun i _ ↦ fiberOrder_nonneg (hF i) s

/-- `incidenceOrder F` is an order function whenever each fiber `F i` is finite. -/
theorem isOrderFunction_incidenceOrder {ι V : Type*} [Fintype ι] {F : ι → Set V}
    (hF : ∀ i, (F i).Finite) : IsOrderFunction (incidenceOrder F) :=
  ⟨incidenceOrder_nonneg hF, incidenceOrder_rev F⟩

/-- `incidenceOrder F` is submodular whenever each fiber `F i` is finite. -/
theorem isSubmodular_incidenceOrder {ι V : Type*} [Fintype ι] {F : ι → Set V}
    (hF : ∀ i, (F i).Finite) : TauCeti.IsSubmodular (incidenceOrder F) := by
  rw [TauCeti.isSubmodular_def]
  intro r s
  calc
    incidenceOrder F (r ⊔ s) + incidenceOrder F (r ⊓ s)
        = ∑ i : ι, (fiberOrder (F i) (r ⊔ s) + fiberOrder (F i) (r ⊓ s)) := by
          simp only [incidenceOrder_def, Finset.sum_add_distrib]
    _ ≤ ∑ i : ι, (fiberOrder (F i) r + fiberOrder (F i) s) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (isSubmodular_fiberOrder (hF i)).apply r s
    _ = incidenceOrder F r + incidenceOrder F s := by
          simp only [incidenceOrder_def, Finset.sum_add_distrib]

/-- Single-fiber incidence order on a set partition `p : SetPartition V`:
`min |U ∩ A| |U ∩ B|`. -/
noncomputable def partitionFiberOrder {V : Type*} (U : Set V) (p : SetPartition V) : ℝ :=
  (min (U ∩ p.fst).ncard (U ∩ p.snd).ncard : ℝ)

/-- Definitional expansion of `partitionFiberOrder`. -/
theorem partitionFiberOrder_def {V : Type*} (U : Set V) (p : SetPartition V) :
    partitionFiberOrder U p = (min (U ∩ p.fst).ncard (U ∩ p.snd).ncard : ℝ) := by rfl

/-- On a partition, `fiberOrder U p.toSetSeparation` reduces to `partitionFiberOrder U p`. -/
@[simp, grind =]
theorem fiberOrder_toSetSeparation {V : Type*} (U : Set V) (p : SetPartition V) :
    fiberOrder U p.toSetSeparation = partitionFiberOrder U p := by
  have hinter : U ∩ p.fst ∩ p.snd = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hf⟩, hs⟩
    exact Set.disjoint_left.mp p.disjoint hf hs
  simp [fiberOrder_def, partitionFiberOrder_def, hinter]

@[simp, grind =]
theorem partitionFiberOrder_rev {V : Type*} (U : Set V) (p : SetPartition V) :
    partitionFiberOrder U (SeparationOrder.rev p) = partitionFiberOrder U p := by
  simp only [partitionFiberOrder_def, SetPartition.rev_fst, SetPartition.rev_snd, min_comm]

/-- `partitionFiberOrder U p` is always nonnegative. -/
theorem partitionFiberOrder_nonneg {V : Type*} (U : Set V) (p : SetPartition V) :
    0 ≤ partitionFiberOrder U p := by
  rw [partitionFiberOrder_def]
  positivity

/-- `partitionFiberOrder U` is submodular on `SetPartition V` whenever `U` is finite. -/
theorem isSubmodular_partitionFiberOrder {V : Type*} {U : Set V} (hU : U.Finite) :
    TauCeti.IsSubmodular (partitionFiberOrder U) := by
  have heq : partitionFiberOrder U = fiberOrder U ∘ SetPartition.toLatticeHom V := by
    funext p
    simp
  rw [heq]
  exact (isSubmodular_fiberOrder hU).comp_latticeHom (SetPartition.toLatticeHom V)

/-- Incidence order of a set partition across a finite family of fibers `F : ι → Set V`:
`∑ i, min |F i ∩ A| |F i ∩ B|`. -/
noncomputable def partitionIncidenceOrder {ι V : Type*} [Fintype ι] (F : ι → Set V)
    (p : SetPartition V) : ℝ :=
  ∑ i : ι, partitionFiberOrder (F i) p

/-- Definitional expansion of `partitionIncidenceOrder`. -/
theorem partitionIncidenceOrder_def {ι V : Type*} [Fintype ι] (F : ι → Set V)
    (p : SetPartition V) :
    partitionIncidenceOrder F p = ∑ i : ι, partitionFiberOrder (F i) p := by rfl

/-- On a partition, `incidenceOrder F p.toSetSeparation` equals `partitionIncidenceOrder F p`. -/
@[simp, grind =]
theorem incidenceOrder_toSetSeparation {ι V : Type*} [Fintype ι] (F : ι → Set V)
    (p : SetPartition V) :
    incidenceOrder F p.toSetSeparation = partitionIncidenceOrder F p := by
  simp [incidenceOrder_def, partitionIncidenceOrder_def]

@[simp, grind =]
theorem partitionIncidenceOrder_rev {ι V : Type*} [Fintype ι] (F : ι → Set V)
    (p : SetPartition V) :
    partitionIncidenceOrder F (SeparationOrder.rev p) = partitionIncidenceOrder F p := by
  simp only [partitionIncidenceOrder_def, partitionFiberOrder_rev]

/-- `partitionIncidenceOrder F p` is always nonnegative. -/
theorem partitionIncidenceOrder_nonneg {ι V : Type*} [Fintype ι] (F : ι → Set V)
    (p : SetPartition V) : 0 ≤ partitionIncidenceOrder F p :=
  Finset.sum_nonneg fun i _ ↦ partitionFiberOrder_nonneg (F i) p

/-- `partitionIncidenceOrder F` is an order function. -/
theorem isOrderFunction_partitionIncidenceOrder {ι V : Type*} [Fintype ι] (F : ι → Set V) :
    IsOrderFunction (partitionIncidenceOrder F) :=
  ⟨partitionIncidenceOrder_nonneg F, partitionIncidenceOrder_rev F⟩

/-- `partitionIncidenceOrder F` is submodular whenever each fiber `F i` is finite. -/
theorem isSubmodular_partitionIncidenceOrder {ι V : Type*} [Fintype ι] {F : ι → Set V}
    (hF : ∀ i, (F i).Finite) : TauCeti.IsSubmodular (partitionIncidenceOrder F) := by
  have heq : partitionIncidenceOrder F = incidenceOrder F ∘ SetPartition.toLatticeHom V := by
    funext p
    simp
  rw [heq]
  exact (isSubmodular_incidenceOrder hF).comp_latticeHom (SetPartition.toLatticeHom V)

end IncidenceOrder

/-! ### 5. Concrete Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Principal bipartition tangle at `0 : Fin 3`: all bipartitions `(A, B)` of `Fin 3` with
`0 ∉ A`. -/
@[expose] def fin3PrincipalPartitionTangle : Set (SetPartition (Fin 3)) :=
  {p | (0 : Fin 3) ∉ p.fst}

/-- `fin3PrincipalPartitionTangle` is a partition tangle of the full universe
`SetPartition (Fin 3)`. -/
theorem isPartitionTangle_fin3Principal :
    IsPartitionTangle Set.univ fin3PrincipalPartitionTangle := by
  refine ⟨(isOrientation_def _ _).mpr ⟨Set.subset_univ _, fun p _ ↦ ?_⟩, ?_⟩
  · by_cases h0 : (0 : Fin 3) ∈ p.fst
    · have hnot : (0 : Fin 3) ∉ p.snd := fun hs ↦ Set.disjoint_left.mp p.disjoint h0 hs
      exact ⟨Or.inr hnot, fun ⟨h1, _⟩ ↦ h1 h0⟩
    · exact ⟨Or.inl h0, fun ⟨_, h2⟩ ↦ h2 (p.toSetSeparation.compl_fst_subset_snd h0)⟩
  · intro p₁ p₂ p₃ h₁ h₂ h₃ huniv
    have hmem : (0 : Fin 3) ∈ p₁.fst ∪ p₂.fst ∪ p₃.fst := huniv.symm ▸ Set.mem_univ 0
    rcases hmem with (h | h) | h
    · exact h₁ h
    · exact h₂ h
    · exact h₃ h

/-- Sublevel set of separations of `Fin 4` with `fiberOrder Set.univ s < 1` oriented towards
strictly larger second side. -/
def fin4SmallSepOrientation : Set (SetSeparation (Fin 4)) :=
  {s ∈ sublevel Set.univ (fiberOrder (Set.univ : Set (Fin 4))) (1 : ℝ) |
    s.fst.ncard < s.snd.ncard}

/-- Definitional expansion of `fin4SmallSepOrientation`. -/
theorem fin4SmallSepOrientation_def :
    fin4SmallSepOrientation =
      {s ∈ sublevel Set.univ (fiberOrder (Set.univ : Set (Fin 4))) (1 : ℝ) |
        s.fst.ncard < s.snd.ncard} := by rfl

@[simp, grind =]
theorem mem_fin4SmallSepOrientation_iff {s : SetSeparation (Fin 4)} :
    s ∈ fin4SmallSepOrientation ↔
      s ∈ sublevel Set.univ (fiberOrder (Set.univ : Set (Fin 4))) (1 : ℝ) ∧
        s.fst.ncard < s.snd.ncard := Iff.rfl

private theorem abs_diff_ge_three_of_fin4_lt {s : SetSeparation (Fin 4)}
    (hs : fiberOrder (Set.univ : Set (Fin 4)) s < (1 : ℝ)) :
    (3 : ℤ) ≤ |((s.fst.ncard : ℤ)) - ((s.snd.ncard : ℤ))| := by
  have hfin : (Set.univ : Set (Fin 4)).Finite := Set.finite_univ
  have h2 := two_mul_fiberOrder_eq hfin s
  have hcard_univ : ((Set.univ : Set (Fin 4)).ncard : ℝ) = 4 := by simp
  rw [hcard_univ, Set.univ_inter, Set.univ_inter] at h2
  have hltR : (2 : ℝ) < ((|((s.fst.ncard : ℤ)) - ((s.snd.ncard : ℤ))| : ℤ) : ℝ) := by
    linarith
  have hltZ : (2 : ℤ) < |((s.fst.ncard : ℤ)) - ((s.snd.ncard : ℤ))| := by
    exact_mod_cast hltR
  omega

private theorem ncard_fst_le_one_of_fin4_lt {s : SetSeparation (Fin 4)}
    (hs : s ∈ fin4SmallSepOrientation) : s.fst.ncard ≤ 1 := by
  have hfin : (Set.univ : Set (Fin 4)).Finite := Set.finite_univ
  have hge3 := abs_diff_ge_three_of_fin4_lt hs.1.2
  have hcard_univ : (Set.univ : Set (Fin 4)).ncard = 4 := by simp
  have hle_s2 : s.snd.ncard ≤ 4 := by
    calc s.snd.ncard ≤ (Set.univ : Set (Fin 4)).ncard := Set.ncard_le_ncard (Set.subset_univ _) hfin
    _ = 4 := hcard_univ
  have hlt' : s.fst.ncard < s.snd.ncard := hs.2
  have hsub : ((s.fst.ncard : ℤ) - (s.snd.ncard : ℤ)) < 0 := by omega
  rw [abs_of_neg hsub] at hge3
  omega

/-- `fin4SmallSepOrientation` is a genuine set-separation tangle on `Fin 4` at threshold `1`. -/
theorem isSetTangle_fin4SmallSep :
    IsSetTangle (sublevel Set.univ (fiberOrder (Set.univ : Set (Fin 4))) (1 : ℝ))
      fin4SmallSepOrientation := by
  refine ⟨(isOrientation_def _ _).mpr ⟨fun _ h ↦ h.1, fun s hs ↦ ?_⟩, ?_⟩
  · have hge3 := abs_diff_ge_three_of_fin4_lt hs.2
    have hne : s.fst.ncard ≠ s.snd.ncard := by
      intro heq
      rw [heq, sub_self, abs_zero] at hge3
      omega
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · refine ⟨Or.inl ⟨hs, hlt'⟩, fun ⟨h1, h2'⟩ ↦ ?_⟩
      exact absurd h1.2 (not_lt_of_gt h2'.2)
    · have hrev_sub : SeparationOrder.rev s ∈
          sublevel Set.univ (fiberOrder (Set.univ : Set (Fin 4))) (1 : ℝ) :=
        ⟨trivial, by simpa only [fiberOrder_rev] using hs.2⟩
      refine ⟨Or.inr ⟨hrev_sub, hgt'⟩, fun ⟨h1, _⟩ ↦ ?_⟩
      exact absurd h1.2 (not_lt_of_gt hgt')
  · intro s₁ s₂ s₃ h₁ h₂ h₃ huniv
    have hle1 : s₁.fst.ncard ≤ 1 := ncard_fst_le_one_of_fin4_lt h₁
    have hle2 : s₂.fst.ncard ≤ 1 := ncard_fst_le_one_of_fin4_lt h₂
    have hle3 : s₃.fst.ncard ≤ 1 := ncard_fst_le_one_of_fin4_lt h₃
    have h12 : (s₁.fst ∪ s₂.fst).ncard ≤ s₁.fst.ncard + s₂.fst.ncard :=
      Set.ncard_union_le s₁.fst s₂.fst
    have h123 : (s₁.fst ∪ s₂.fst ∪ s₃.fst).ncard ≤ (s₁.fst ∪ s₂.fst).ncard + s₃.fst.ncard :=
      Set.ncard_union_le (s₁.fst ∪ s₂.fst) s₃.fst
    rw [huniv] at h123
    have hcard_univ : (Set.univ : Set (Fin 4)).ncard = 4 := by simp
    omega

end Witnesses

end Combinatorics
