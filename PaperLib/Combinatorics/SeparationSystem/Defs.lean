module

public import Mathlib.Data.Set.Finite.Basic

/-!
# Abstract Separation Systems: Involutions, Unoriented Separations, Orientations, and Profiles

Carrier-based foundations of abstract separation systems, nested and tree sets, consistent
orientations, distinguishing families, structural submodularity, profiles, separation isomorphisms,
and separation-closed sub-carriers following Diestel and Elbracht–Kneip.

## Main declarations

- `Separation.SepInvolution`, `Separation.sepInv`, `Separation.IsOrderReversingInvolution`,
  `Separation.sepInv_le_iff_le_sepInv`, `Separation.le_sepInv_iff_sepInv_le`,
  `Separation.sepInv_lt_iff_lt_sepInv`, `Separation.lt_sepInv_iff_sepInv_lt`,
  `Separation.sepInvOrderIso`, `Separation.IsDegenerate`, `Separation.sepSetoid`,
  `Separation.UnorientedSep`, `Separation.UnorientedSep.mk`, `Separation.IsSepClosed`,
  `Separation.unorientedSet`, `Separation.orientedSet`, `Separation.AreNested`,
  `Separation.AreCrossing`, `Separation.UnorientedSep.IsNested`,
  `Separation.UnorientedSep.IsCrossing`, `Separation.IsNestedSet`, `Separation.IsTreeSet`,
  `Separation.IsOrientationOn`, `Separation.IsOrientation`, `Separation.IsConsistent`,
  `Separation.Distinguishes`, `Separation.DistinguishesFamily`,
  `Separation.IsNestedSet.isTreeSet_of_distinguishes`, `Separation.IsStructurallySubmodular`,
  `Separation.HasProfileProperty`, `Separation.IsProfileOn`, `Separation.SepIso`,
  `Separation.SepIso.mapUnoriented`, `Separation.SepSub`, `Separation.SepSub.unorientedEquiv`.

## References

* Christian Elbracht, Jay Lilian Kneip, *A canonical tree-of-tangles theorem for structurally
  submodular separation systems*, arXiv:2009.02091 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Separation

/-! ### Involution, Degenerate Separations, and Order Reversal -/

/-- A carrier equipped with an involutive inversion `sepInv : α → α` reversing separations. -/
class SepInvolution (α : Type*) where
  /-- The inverse (reversed orientation) of an oriented separation. -/
  sepInv : α → α
  /-- Applying `sepInv` twice returns the original separation. -/
  sepInv_sepInv : ∀ a : α, sepInv (sepInv a) = a

export SepInvolution (sepInv sepInv_sepInv)

section Involution
variable {α : Type*} [SepInvolution α]
@[simp, grind =] theorem sepInv_idem (a : α) : sepInv (sepInv a) = a := sepInv_sepInv a

/-- `sepInv` is an involution on `α`. -/
theorem sepInv_involutive : Function.Involutive (sepInv : α → α) := sepInv_idem

/-- `sepInv` is injective. -/
theorem sepInv_injective : Function.Injective (sepInv : α → α) := sepInv_involutive.injective

/-- `sepInv` is surjective. -/
theorem sepInv_surjective : Function.Surjective (sepInv : α → α) := sepInv_involutive.surjective

/-- `sepInv` is bijective. -/
theorem sepInv_bijective : Function.Bijective (sepInv : α → α) := sepInv_involutive.bijective

@[simp, grind =] theorem sepInv_inj {a b : α} : sepInv a = sepInv b ↔ a = b :=
  sepInv_injective.eq_iff

theorem sepInv_eq_iff_eq_sepInv {a b : α} : sepInv a = b ↔ a = sepInv b := sepInv_involutive.eq_iff

theorem eq_sepInv_iff_sepInv_eq {a b : α} : a = sepInv b ↔ sepInv a = b :=
  sepInv_eq_iff_eq_sepInv.symm

/-- An oriented separation `a` is *degenerate* if `sepInv a = a`. -/
@[expose] def IsDegenerate (a : α) : Prop := sepInv a = a

theorem isDegenerate_def (a : α) : IsDegenerate a = (sepInv a = a) := rfl

@[simp, grind =] theorem isDegenerate_iff (a : α) : IsDegenerate a ↔ sepInv a = a := Iff.rfl

theorem isDegenerate_sepInv_iff (a : α) : IsDegenerate (sepInv a) ↔ IsDegenerate a := by
  simp [eq_comm]
end Involution

/-- Mixin asserting that `sepInv` reverses the partial order on `α`. -/
class IsOrderReversingInvolution (α : Type*) [PartialOrder α] [SepInvolution α] : Prop where
  /-- Inversion reverses the partial order on oriented separations. -/
  sepInv_le_sepInv_iff : ∀ a b : α, sepInv a ≤ sepInv b ↔ b ≤ a

section OrderReversing
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]
@[simp, grind =] theorem sepInv_le_sepInv_iff {a b : α} : sepInv a ≤ sepInv b ↔ b ≤ a :=
  IsOrderReversingInvolution.sepInv_le_sepInv_iff a b

@[simp, grind =] theorem sepInv_lt_sepInv_iff {a b : α} : sepInv a < sepInv b ↔ b < a := by
  simp only [lt_iff_le_not_ge, sepInv_le_sepInv_iff]

theorem sepInv_le_iff_le_sepInv {a b : α} : sepInv a ≤ b ↔ sepInv b ≤ a := by
  rw [← sepInv_le_sepInv_iff, sepInv_idem]

theorem le_sepInv_iff_sepInv_le {a b : α} : a ≤ sepInv b ↔ b ≤ sepInv a := by
  rw [← sepInv_le_sepInv_iff, sepInv_idem]

theorem sepInv_lt_iff_lt_sepInv {a b : α} : sepInv a < b ↔ sepInv b < a := by
  rw [← sepInv_lt_sepInv_iff, sepInv_idem]

theorem lt_sepInv_iff_sepInv_lt {a b : α} : a < sepInv b ↔ b < sepInv a := by
  rw [← sepInv_lt_sepInv_iff, sepInv_idem]

/-- `sepInv` is antitone on `α`. -/
theorem sepInv_antitone : Antitone (sepInv : α → α) := fun _ _ h ↦ sepInv_le_sepInv_iff.mpr h
end OrderReversing

/-- The order isomorphism `α ≃o αᵒᵈ` induced by an order-reversing involution `sepInv`. -/
def sepInvOrderIso (α : Type*) [PartialOrder α] [SepInvolution α]
    [IsOrderReversingInvolution α] : α ≃o αᵒᵈ where
  toFun a := OrderDual.toDual (sepInv a)
  invFun a := sepInv (OrderDual.ofDual a)
  left_inv a := sepInv_idem a
  right_inv a := congrArg OrderDual.toDual (sepInv_idem (OrderDual.ofDual a))
  map_rel_iff' {a b} := sepInv_le_sepInv_iff (a := b) (b := a)

@[simp] theorem sepInvOrderIso_apply {α : Type*} [PartialOrder α] [SepInvolution α]
    [IsOrderReversingInvolution α] (a : α) :
    sepInvOrderIso α a = OrderDual.toDual (sepInv a) := by
  rfl

@[simp] theorem sepInvOrderIso_symm_apply {α : Type*} [PartialOrder α] [SepInvolution α]
    [IsOrderReversingInvolution α] (a : αᵒᵈ) :
    (sepInvOrderIso α).symm a = sepInv (OrderDual.ofDual a) := by
  rfl

section LatticeInvolution
variable {U : Type*} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
@[simp, grind =] theorem sepInv_sup (a b : U) : sepInv (a ⊔ b) = sepInv a ⊓ sepInv b :=
  le_antisymm
    (le_inf (sepInv_le_sepInv_iff.mpr le_sup_left) (sepInv_le_sepInv_iff.mpr le_sup_right))
    (le_sepInv_iff_sepInv_le.mpr
      (sup_le (le_sepInv_iff_sepInv_le.mp inf_le_left) (le_sepInv_iff_sepInv_le.mp inf_le_right)))

@[simp, grind =] theorem sepInv_inf (a b : U) : sepInv (a ⊓ b) = sepInv a ⊔ sepInv b :=
  sepInv_inj.mp (by simp)
end LatticeInvolution
section SetInstances
/-- Subsets `Set V` carry a canonical separation involution given by set complementation `ᶜ`. -/
instance instSepInvolutionSet (V : Type*) : SepInvolution (Set V) where
  sepInv A := Aᶜ; sepInv_sepInv := compl_compl

@[simp, grind =] theorem sepInv_set_eq {V : Type*} (A : Set V) : sepInv A = Aᶜ := rfl

/-- Set complementation on `Set V` is an order-reversing involution with respect to `⊆`. -/
instance instIsOrderReversingInvolutionSet (V : Type*) : IsOrderReversingInvolution (Set V) where
  sepInv_le_sepInv_iff _ _ :=
    ⟨fun h _ hxB ↦ by_contra fun hxA ↦ h hxA hxB, fun h _ hxA hxB ↦ hxA (h hxB)⟩
end SetInstances

/-! ### Unoriented Separations, `IsSepClosed`, `unorientedSet`, and `orientedSet` -/

/-- The equivalence relation on `α` identifying each oriented separation `a` with `sepInv a`. -/
def sepSetoid (α : Type*) [SepInvolution α] : Setoid α where
  r a b := a = b ∨ a = sepInv b
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    by rintro a b (rfl | rfl); exacts [Or.inl rfl, Or.inr (sepInv_idem b).symm],
    by rintro a b c (rfl | rfl) (rfl | rfl)
       exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (sepInv_idem c)]⟩

/-- The quotient of `α` identifying each oriented separation `a` with `sepInv a`. -/
@[expose] def UnorientedSep (α : Type*) [SepInvolution α] : Type _ := Quotient (sepSetoid α)

section Unoriented
variable {α : Type*} [SepInvolution α]
@[simp, grind =] theorem sepSetoid_r {a b : α} : (sepSetoid α).r a b ↔ a = b ∨ a = sepInv b :=
  Iff.rfl

/-- The underlying unoriented separation `{a, sepInv a}` of `a : α`. -/
def UnorientedSep.mk (a : α) : UnorientedSep α := Quotient.mk (sepSetoid α) a

theorem UnorientedSep.mk_def (a : α) : UnorientedSep.mk a = Quotient.mk (sepSetoid α) a := by
  rfl

/-- Induction principle for `UnorientedSep α`. -/
@[elab_as_elim] theorem UnorientedSep.inductionOn {motive : UnorientedSep α → Prop}
    (s : UnorientedSep α) (h : ∀ a : α, motive (UnorientedSep.mk a)) : motive s :=
  Quotient.inductionOn s h

@[simp, grind =] theorem UnorientedSep.mk_eq_iff {a b : α} :
    UnorientedSep.mk a = UnorientedSep.mk b ↔ a = b ∨ a = sepInv b := Quotient.eq

@[simp, grind =] theorem UnorientedSep.mk_sepInv (a : α) :
    UnorientedSep.mk (sepInv a) = UnorientedSep.mk a := UnorientedSep.mk_eq_iff.mpr (Or.inr rfl)

/-- Membership `a ∈ s` holds when `s` is the equivalence class `UnorientedSep.mk a`. -/
instance instMembershipUnorientedSep : Membership α (UnorientedSep α) where
  mem s a := UnorientedSep.mk a = s

@[simp, grind =] theorem UnorientedSep.mem_mk_iff {a b : α} :
    a ∈ UnorientedSep.mk b ↔ a = b ∨ a = sepInv b := UnorientedSep.mk_eq_iff

@[simp, grind =] theorem UnorientedSep.sepInv_mem_iff {s : UnorientedSep α} {a : α} :
    sepInv a ∈ s ↔ a ∈ s := by
  change UnorientedSep.mk (sepInv a) = s ↔ UnorientedSep.mk a = s; rw [UnorientedSep.mk_sepInv]

theorem UnorientedSep.mem_mk_self (a : α) : a ∈ UnorientedSep.mk a :=
  UnorientedSep.mem_mk_iff.mpr (Or.inl rfl)

theorem UnorientedSep.sepInv_mem_mk (a : α) : sepInv a ∈ UnorientedSep.mk a :=
  UnorientedSep.sepInv_mem_iff.mpr (UnorientedSep.mem_mk_self a)

@[ext] theorem UnorientedSep.ext {r s : UnorientedSep α} (h : ∀ a : α, a ∈ r ↔ a ∈ s) : r = s := by
  induction r using UnorientedSep.inductionOn with | h a =>
  exact (h a).mp (UnorientedSep.mem_mk_self a)

/-- Every unoriented separation has at least one oriented representative. -/
theorem UnorientedSep.exists_rep (s : UnorientedSep α) : ∃ a : α, a ∈ s :=
  UnorientedSep.inductionOn s fun a ↦ ⟨a, UnorientedSep.mem_mk_self a⟩

theorem UnorientedSep.eq_mk_of_mem {s : UnorientedSep α} {a : α} (h : a ∈ s) :
    s = UnorientedSep.mk a := h.symm

/-- Two oriented representatives of the same unoriented separation are equal or inverse. -/
theorem UnorientedSep.eq_or_eq_sepInv_of_mem {s : UnorientedSep α} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) : a = b ∨ a = sepInv b := by
  rw [UnorientedSep.eq_mk_of_mem hb, UnorientedSep.mem_mk_iff] at ha; exact ha

/-- An element of `s` cannot equal the inverse of an element outside `s`. -/
theorem UnorientedSep.ne_sepInv_of_mem_of_not_mem {s : UnorientedSep α} {a b : α}
    (ha : a ∈ s) (hb : b ∉ s) : a ≠ sepInv b :=
  fun h ↦ hb (UnorientedSep.sepInv_mem_iff.mp (h ▸ ha))

/-- When `α` is finite, `UnorientedSep α` is finite. -/
instance instFiniteUnorientedSep [Finite α] : Finite (UnorientedSep α) :=
  Finite.of_surjective UnorientedSep.mk Quotient.mk_surjective

/-- A subset `S : Set α` is *separation-closed* if it is closed under `sepInv`. -/
@[expose] def IsSepClosed (S : Set α) : Prop := ∀ ⦃a : α⦄, a ∈ S → sepInv a ∈ S

theorem isSepClosed_def (S : Set α) : IsSepClosed S = (∀ ⦃a : α⦄, a ∈ S → sepInv a ∈ S) := rfl

theorem isSepClosed_iff (S : Set α) : IsSepClosed S ↔ ∀ ⦃a : α⦄, a ∈ S → sepInv a ∈ S := Iff.rfl

@[simp] theorem isSepClosed_univ : IsSepClosed (Set.univ : Set α) := fun _ _ ↦ trivial

theorem IsSepClosed.sepInv_mem {S : Set α} (hS : IsSepClosed S) {a : α} (ha : a ∈ S) :
    sepInv a ∈ S := hS ha

theorem IsSepClosed.mem_iff_sepInv_mem {S : Set α} (hS : IsSepClosed S) {a : α} :
    a ∈ S ↔ sepInv a ∈ S := ⟨fun h ↦ hS h, fun h ↦ sepInv_idem a ▸ hS h⟩

theorem IsSepClosed.inter {S T : Set α} (hS : IsSepClosed S) (hT : IsSepClosed T) :
    IsSepClosed (S ∩ T) := fun _ ha ↦ ⟨hS ha.1, hT ha.2⟩

/-- The set of unoriented separations having at least one orientation in `S`. -/
def unorientedSet (S : Set α) : Set (UnorientedSep α) := {s | ∃ a ∈ S, s = UnorientedSep.mk a}

theorem unorientedSet_def (S : Set α) :
    unorientedSet S = {s | ∃ a ∈ S, s = UnorientedSep.mk a} := by rfl

@[simp, grind =] theorem mem_unorientedSet_iff {S : Set α} {s : UnorientedSep α} :
    s ∈ unorientedSet S ↔ ∃ a ∈ S, s = UnorientedSep.mk a := Iff.rfl

@[simp] theorem unorientedSet_univ : unorientedSet (Set.univ : Set α) = Set.univ := by
  ext s; exact UnorientedSep.inductionOn s fun _ ↦ by simp

theorem mk_mem_unorientedSet {S : Set α} {a : α} (ha : a ∈ S) :
    UnorientedSep.mk a ∈ unorientedSet S := ⟨a, ha, rfl⟩

theorem IsSepClosed.mk_mem_unorientedSet_iff {S : Set α} (hS : IsSepClosed S) {a : α} :
    UnorientedSep.mk a ∈ unorientedSet S ↔ a ∈ S :=
  ⟨fun ⟨_, hb, hEq⟩ ↦ (UnorientedSep.mk_eq_iff.mp hEq).elim (· ▸ hb) (· ▸ hS.sepInv_mem hb),
    mk_mem_unorientedSet⟩

theorem IsSepClosed.mem_of_mem_unorientedSet {S : Set α} (hS : IsSepClosed S)
    {s : UnorientedSep α} (hs : s ∈ unorientedSet S) {a : α} (has : a ∈ s) : a ∈ S := by
  rw [UnorientedSep.eq_mk_of_mem has] at hs; exact hS.mk_mem_unorientedSet_iff.mp hs

theorem unorientedSet_mono {S T : Set α} (hST : S ⊆ T) : unorientedSet S ⊆ unorientedSet T :=
  fun _ ⟨a, ha, hs⟩ ↦ ⟨a, hST ha, hs⟩

theorem IsSepClosed.unorientedSet_finite {S : Set α} (hS : IsSepClosed S) (hfin : S.Finite) :
    (unorientedSet S).Finite :=
  (hfin.image UnorientedSep.mk).subset fun s hs ↦
    let ⟨a, has⟩ := s.exists_rep; ⟨a, hS.mem_of_mem_unorientedSet hs has, has⟩

/-- The separation-closed set of all oriented separations whose unoriented class lies in `N`. -/
def orientedSet (N : Set (UnorientedSep α)) : Set α := {a | UnorientedSep.mk a ∈ N}

theorem orientedSet_def (N : Set (UnorientedSep α)) :
    orientedSet N = {a | UnorientedSep.mk a ∈ N} := by rfl

@[simp, grind =] theorem mem_orientedSet_iff {N : Set (UnorientedSep α)} {a : α} :
    a ∈ orientedSet N ↔ UnorientedSep.mk a ∈ N := Iff.rfl

/-- `orientedSet N` is always closed under `sepInv`. -/
theorem isSepClosed_orientedSet (N : Set (UnorientedSep α)) : IsSepClosed (orientedSet N) :=
  fun _ ha ↦ by simpa [mem_orientedSet_iff] using ha

@[simp] theorem unorientedSet_orientedSet (N : Set (UnorientedSep α)) :
    unorientedSet (orientedSet N) = N := by
  ext s; refine UnorientedSep.inductionOn s fun a ↦ ⟨?_, fun ha ↦ ⟨a, ha, rfl⟩⟩
  rintro ⟨b, hb, hEq⟩; rw [mem_orientedSet_iff] at hb; rwa [hEq]

theorem IsSepClosed.orientedSet_unorientedSet {S : Set α} (hS : IsSepClosed S) :
    orientedSet (unorientedSet S) = S := by
  ext a; rw [mem_orientedSet_iff, hS.mk_mem_unorientedSet_iff]

/-- If `N` is a finite set of unoriented separations, then `orientedSet N` is finite. -/
theorem orientedSet_finite {N : Set (UnorientedSep α)} (hN : N.Finite) :
    (orientedSet N).Finite := by
  classical
  let rep : UnorientedSep α → α := fun s ↦ s.exists_rep.choose
  have hrep : ∀ s : UnorientedSep α, rep s ∈ s := fun s ↦ s.exists_rep.choose_spec
  refine ((hN.image rep).union (hN.image fun s ↦ sepInv (rep s))).subset fun a ha ↦ ?_
  rw [mem_orientedSet_iff] at ha
  exact (UnorientedSep.eq_or_eq_sepInv_of_mem (UnorientedSep.mem_mk_self a)
    (hrep (UnorientedSep.mk a))).imp (fun h ↦ ⟨_, ha, h.symm⟩) (fun h ↦ ⟨_, ha, h.symm⟩)
end Unoriented

/-! ### Nestedness, Crossing, Nested Sets, and Tree Sets -/

section NestedDefs
variable {α : Type*} [PartialOrder α] [SepInvolution α]
/-- Oriented separations `a` and `b` are *nested* if comparable up to `sepInv`. -/
def AreNested (a b : α) : Prop := a ≤ b ∨ a ≤ sepInv b ∨ b ≤ a ∨ sepInv b ≤ a

theorem areNested_def (a b : α) :
    AreNested a b = (a ≤ b ∨ a ≤ sepInv b ∨ b ≤ a ∨ sepInv b ≤ a) := by rfl

theorem areNested_iff {a b : α} :
    AreNested a b ↔ a ≤ b ∨ a ≤ sepInv b ∨ b ≤ a ∨ sepInv b ≤ a := Iff.rfl

theorem AreNested.refl (a : α) : AreNested a a := Or.inl le_rfl

theorem AreNested.of_le {a b : α} (h : a ≤ b) : AreNested a b := Or.inl h

theorem AreNested.of_le_sepInv {a b : α} (h : a ≤ sepInv b) : AreNested a b := Or.inr (Or.inl h)

/-- Two oriented separations *cross* if they are not nested. -/
def AreCrossing (a b : α) : Prop := ¬ AreNested a b

theorem areCrossing_def (a b : α) : AreCrossing a b = ¬ AreNested a b := by rfl

theorem areCrossing_iff {a b : α} : AreCrossing a b ↔ ¬ AreNested a b := Iff.rfl

theorem AreCrossing.irrefl (a : α) : ¬ AreCrossing a a := fun h ↦ h (AreNested.refl a)

/-- Crossing oriented separations have distinct underlying unoriented separations. -/
theorem AreCrossing.ne_unoriented {a b : α} (h : AreCrossing a b) :
    UnorientedSep.mk a ≠ UnorientedSep.mk b := fun hEq ↦
  (UnorientedSep.mk_eq_iff.mp hEq).elim (fun h' ↦ h (h' ▸ AreNested.refl a))
    (fun h' ↦ h (Or.inr (Or.inr (Or.inr (h' ▸ le_rfl)))))

/-- Two unoriented separations `r` and `s` are *nested* if `∃ a ∈ r, ∃ b ∈ s, a ≤ b`. -/
def UnorientedSep.IsNested (r s : UnorientedSep α) : Prop := ∃ a ∈ r, ∃ b ∈ s, a ≤ b

theorem UnorientedSep.isNested_def (r s : UnorientedSep α) :
    r.IsNested s = (∃ a ∈ r, ∃ b ∈ s, a ≤ b) := by rfl

theorem UnorientedSep.isNested_iff {r s : UnorientedSep α} :
    r.IsNested s ↔ ∃ a ∈ r, ∃ b ∈ s, a ≤ b := Iff.rfl

theorem UnorientedSep.IsNested.refl (r : UnorientedSep α) : r.IsNested r :=
  let ⟨a, ha⟩ := r.exists_rep; ⟨a, ha, a, ha, le_rfl⟩

/-- Two unoriented separations *cross* if they are not nested. -/
def UnorientedSep.IsCrossing (r s : UnorientedSep α) : Prop := ¬ r.IsNested s

theorem UnorientedSep.isCrossing_def (r s : UnorientedSep α) :
    r.IsCrossing s = ¬ r.IsNested s := by rfl

theorem UnorientedSep.isCrossing_iff {r s : UnorientedSep α} :
    r.IsCrossing s ↔ ¬ r.IsNested s := Iff.rfl

theorem UnorientedSep.IsCrossing.irrefl (r : UnorientedSep α) : ¬ r.IsCrossing r :=
  fun h ↦ h (UnorientedSep.IsNested.refl r)

theorem UnorientedSep.IsCrossing.ne {r s : UnorientedSep α} (h : r.IsCrossing s) : r ≠ s :=
  fun hEq ↦ h (hEq ▸ UnorientedSep.IsNested.refl r)

/-- A set `N` of unoriented separations is *nested* if its elements are pairwise nested. -/
def IsNestedSet (N : Set (UnorientedSep α)) : Prop := ∀ ⦃r⦄, r ∈ N → ∀ ⦃s⦄, s ∈ N → r.IsNested s

theorem isNestedSet_def (N : Set (UnorientedSep α)) :
    IsNestedSet N = (∀ ⦃r⦄, r ∈ N → ∀ ⦃s⦄, s ∈ N → r.IsNested s) := by rfl

theorem isNestedSet_iff {N : Set (UnorientedSep α)} :
    IsNestedSet N ↔ ∀ ⦃r⦄, r ∈ N → ∀ ⦃s⦄, s ∈ N → r.IsNested s := Iff.rfl

theorem IsNestedSet.subset {M N : Set (UnorientedSep α)} (hN : IsNestedSet N) (hMN : M ⊆ N) :
    IsNestedSet M := fun _ hr _ hs ↦ hN (hMN hr) (hMN hs)

/-- A nested set `N` is a *tree set* if no `r ≠ s` in `N` have `a ∈ r, b ∈ s` with `a ≤ b` and
`a ≤ sepInv b`. -/
def IsTreeSet (N : Set (UnorientedSep α)) : Prop :=
  IsNestedSet N ∧ ∀ ⦃r⦄, r ∈ N → ∀ ⦃s⦄, s ∈ N → r ≠ s →
    ∀ ⦃a⦄, a ∈ r → ∀ ⦃b⦄, b ∈ s → ¬ (a ≤ b ∧ a ≤ sepInv b)

theorem isTreeSet_def (N : Set (UnorientedSep α)) :
    IsTreeSet N = (IsNestedSet N ∧ ∀ ⦃r⦄, r ∈ N → ∀ ⦃s⦄, s ∈ N → r ≠ s →
      ∀ ⦃a⦄, a ∈ r → ∀ ⦃b⦄, b ∈ s → ¬ (a ≤ b ∧ a ≤ sepInv b)) := by rfl

theorem isTreeSet_iff {N : Set (UnorientedSep α)} :
    IsTreeSet N ↔ IsNestedSet N ∧ ∀ ⦃r⦄, r ∈ N → ∀ ⦃s⦄, s ∈ N → r ≠ s →
      ∀ ⦃a⦄, a ∈ r → ∀ ⦃b⦄, b ∈ s → ¬ (a ≤ b ∧ a ≤ sepInv b) := Iff.rfl

theorem IsTreeSet.isNestedSet {N : Set (UnorientedSep α)} (hN : IsTreeSet N) : IsNestedSet N := hN.1

theorem IsTreeSet.subset {M N : Set (UnorientedSep α)} (hN : IsTreeSet N) (hMN : M ⊆ N) :
    IsTreeSet M :=
  ⟨hN.1.subset hMN, fun _ hr _ hs hne _ ha _ hb ↦ hN.2 (hMN hr) (hMN hs) hne ha hb⟩
end NestedDefs

section NestedOrderReversing
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]
theorem AreNested.symm {a b : α} (h : AreNested a b) : AreNested b a := by
  rcases h with h | h | h | h
  exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl (le_sepInv_iff_sepInv_le.mp h)), Or.inl h,
    Or.inr (Or.inr (Or.inr (sepInv_le_iff_le_sepInv.mp h)))]

private lemma areNested_of_sepInv_left {a b : α} (h : AreNested (sepInv a) b) : AreNested a b := by
  rcases h with h | h | h | h
  exacts [Or.inr (Or.inr (Or.inr (sepInv_le_iff_le_sepInv.mp h))),
    Or.inr (Or.inr (Or.inl (sepInv_le_sepInv_iff.mp h))),
    Or.inr (Or.inl (le_sepInv_iff_sepInv_le.mpr h)),
    Or.inl (by simpa using le_sepInv_iff_sepInv_le.mp h)]

@[simp, grind =] theorem areNested_sepInv_left {a b : α} :
    AreNested (sepInv a) b ↔ AreNested a b :=
  ⟨areNested_of_sepInv_left, fun h ↦ areNested_of_sepInv_left (by simpa using h)⟩

@[simp, grind =] theorem areNested_sepInv_right {a b : α} :
    AreNested a (sepInv b) ↔ AreNested a b :=
  ⟨fun h ↦ (areNested_sepInv_left.mp h.symm).symm, fun h ↦ (areNested_sepInv_left.mpr h.symm).symm⟩

theorem AreCrossing.symm {a b : α} (h : AreCrossing a b) : AreCrossing b a := fun hba ↦ h hba.symm

@[simp, grind =] theorem areCrossing_sepInv_left {a b : α} :
    AreCrossing (sepInv a) b ↔ AreCrossing a b := not_congr areNested_sepInv_left

@[simp, grind =] theorem areCrossing_sepInv_right {a b : α} :
    AreCrossing a (sepInv b) ↔ AreCrossing a b := not_congr areNested_sepInv_right

@[simp, grind =] theorem UnorientedSep.isNested_mk_iff {a b : α} :
    (UnorientedSep.mk a).IsNested (UnorientedSep.mk b) ↔ AreNested a b := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    rcases UnorientedSep.mem_mk_iff.mp hx with rfl | rfl <;>
      rcases UnorientedSep.mem_mk_iff.mp hy with rfl | rfl
    exacts [Or.inl hxy, Or.inr (Or.inl hxy),
      Or.inr (Or.inr (Or.inr (sepInv_le_iff_le_sepInv.mp hxy))),
      Or.inr (Or.inr (Or.inl (sepInv_le_sepInv_iff.mp hxy)))]
  · rintro (h | h | h | h)
    exacts [⟨a, UnorientedSep.mem_mk_self a, b, UnorientedSep.mem_mk_self b, h⟩,
      ⟨a, UnorientedSep.mem_mk_self a, sepInv b, UnorientedSep.sepInv_mem_mk b, h⟩,
      ⟨sepInv a, UnorientedSep.sepInv_mem_mk a, sepInv b, UnorientedSep.sepInv_mem_mk b,
        sepInv_le_sepInv_iff.mpr h⟩,
      ⟨sepInv a, UnorientedSep.sepInv_mem_mk a, b, UnorientedSep.mem_mk_self b,
        sepInv_le_iff_le_sepInv.mpr h⟩]

theorem UnorientedSep.IsNested.symm {r s : UnorientedSep α} (h : r.IsNested s) : s.IsNested r := by
  induction r using UnorientedSep.inductionOn with | h a =>
  induction s using UnorientedSep.inductionOn with | h b =>
  exact UnorientedSep.isNested_mk_iff.mpr (UnorientedSep.isNested_mk_iff.mp h).symm

@[simp, grind =] theorem UnorientedSep.isCrossing_mk_iff {a b : α} :
    (UnorientedSep.mk a).IsCrossing (UnorientedSep.mk b) ↔ AreCrossing a b :=
  not_congr UnorientedSep.isNested_mk_iff

theorem UnorientedSep.IsCrossing.symm {r s : UnorientedSep α} (h : r.IsCrossing s) :
    s.IsCrossing r := fun hsr ↦ h hsr.symm

/-- Union of two nested sets whose elements are pairwise cross-nested. -/
theorem IsNestedSet.union {M N : Set (UnorientedSep α)} (hM : IsNestedSet M) (hN : IsNestedSet N)
    (hMN : ∀ ⦃r⦄, r ∈ M → ∀ ⦃s⦄, s ∈ N → r.IsNested s) : IsNestedSet (M ∪ N) := by
  rintro r (hr | hr) s (hs | hs); exacts [hM hr hs, hMN hr hs, (hMN hs hr).symm, hN hr hs]
end NestedOrderReversing

/-! ### Orientations, Consistency, Distinguishing Sets, and Profiles -/

section Orientations
variable {α : Type*} [SepInvolution α]
/-- `O` is an *orientation* of `S : Set α` if `O ⊆ S` and `O` contains a unique representative of
each `s ∈ unorientedSet S`. -/
def IsOrientationOn (S O : Set α) : Prop := O ⊆ S ∧ ∀ s ∈ unorientedSet S, ∃! a, a ∈ s ∧ a ∈ O

theorem isOrientationOn_def (S O : Set α) :
    IsOrientationOn S O = (O ⊆ S ∧ ∀ s ∈ unorientedSet S, ∃! a, a ∈ s ∧ a ∈ O) := by rfl

/-- Characterization of `IsOrientationOn S O` via `a ∈ O ∨ sepInv a ∈ O` and non-overlap. -/
theorem isOrientationOn_iff {S O : Set α} :
    IsOrientationOn S O ↔ O ⊆ S ∧ (∀ a ∈ S, a ∈ O ∨ sepInv a ∈ O) ∧
      ∀ a ∈ S, a ≠ sepInv a → ¬ (a ∈ O ∧ sepInv a ∈ O) := by
  constructor
  · rintro ⟨hsub, huniq⟩
    refine ⟨hsub, fun a ha ↦ ?_, fun a ha hne ⟨haO, hinvO⟩ ↦ ?_⟩
    · obtain ⟨x, ⟨hx, hxO⟩, -⟩ := huniq (UnorientedSep.mk a) (mk_mem_unorientedSet ha)
      exact (UnorientedSep.mem_mk_iff.mp hx).elim (fun h ↦ Or.inl (h ▸ hxO))
        fun h ↦ Or.inr (h ▸ hxO)
    · obtain ⟨x, -, hxuniq⟩ := huniq (UnorientedSep.mk a) (mk_mem_unorientedSet ha)
      exact hne ((hxuniq a ⟨UnorientedSep.mem_mk_self a, haO⟩).trans
        (hxuniq (sepInv a) ⟨UnorientedSep.sepInv_mem_mk a, hinvO⟩).symm)
  · rintro ⟨hsub, hor, hnand⟩; refine ⟨hsub, ?_⟩; rintro _ ⟨a, ha, rfl⟩
    have uq : ∀ x ∈ UnorientedSep.mk a, x ∈ O → ∀ y, y ∈ UnorientedSep.mk a ∧ y ∈ O → y = x := by
      rintro x hx hxO y ⟨hy, hyO⟩
      by_contra hxy
      rcases UnorientedSep.mem_mk_iff.mp hx with rfl | rfl <;>
        rcases UnorientedSep.mem_mk_iff.mp hy with rfl | rfl
      · exact hxy rfl
      · exact hnand x ha (Ne.symm hxy) ⟨hxO, hyO⟩
      · exact hnand y ha hxy ⟨hyO, hxO⟩
      · exact hxy rfl
    exact (hor a ha).elim
      (fun haO ↦ ⟨a, ⟨UnorientedSep.mem_mk_self a, haO⟩, uq a (UnorientedSep.mem_mk_self a) haO⟩)
      fun hinvO ↦ ⟨sepInv a, ⟨UnorientedSep.sepInv_mem_mk a, hinvO⟩,
        uq (sepInv a) (UnorientedSep.sepInv_mem_mk a) hinvO⟩

/-- A global *orientation* of `α` is an orientation of `Set.univ`. -/
def IsOrientation (O : Set α) : Prop := IsOrientationOn Set.univ O

theorem isOrientation_def (O : Set α) : IsOrientation O = IsOrientationOn Set.univ O := by rfl

theorem isOrientation_iff {O : Set α} : IsOrientation O ↔
    (∀ a : α, a ∈ O ∨ sepInv a ∈ O) ∧ ∀ a : α, a ≠ sepInv a → ¬ (a ∈ O ∧ sepInv a ∈ O) := by
  simp [isOrientation_def, isOrientationOn_iff]

theorem IsOrientationOn.subset {S O : Set α} (hO : IsOrientationOn S O) : O ⊆ S := hO.1

theorem IsOrientationOn.mem_or_sepInv_mem {S O : Set α} (hO : IsOrientationOn S O) {a : α}
    (ha : a ∈ S) : a ∈ O ∨ sepInv a ∈ O := (isOrientationOn_iff.mp hO).2.1 a ha

theorem IsOrientationOn.sepInv_mem_of_not_mem {S O : Set α} (hO : IsOrientationOn S O) {a : α}
    (ha : a ∈ S) (hna : a ∉ O) : sepInv a ∈ O := (hO.mem_or_sepInv_mem ha).resolve_left hna

theorem IsOrientationOn.not_mem_of_sepInv_mem {S O : Set α} (hO : IsOrientationOn S O) {a : α}
    (hne : a ≠ sepInv a) (hinv : sepInv a ∈ O) : a ∉ O :=
  fun haO ↦ (isOrientationOn_iff.mp hO).2.2 a (hO.subset haO) hne ⟨haO, hinv⟩

/-- Distinct orientations `P ≠ Q` of `S` satisfy `∃ a ∈ P, a ∉ Q`. -/
theorem IsOrientationOn.exists_mem_not_mem_of_ne {S P Q : Set α}
    (hP : IsOrientationOn S P) (hQ : IsOrientationOn S Q) (hne : P ≠ Q) : ∃ a ∈ P, a ∉ Q := by
  by_contra h; push Not at h
  refine hne (Set.Subset.antisymm h fun b hbQ ↦ by_contra fun hbP ↦ ?_)
  have hinvP : sepInv b ∈ P := hP.sepInv_mem_of_not_mem (hQ.subset hbQ) hbP
  exact hQ.not_mem_of_sepInv_mem (fun hEq ↦ hbP (by rwa [hEq])) (h (sepInv b) hinvP) hbQ

/-- Distinct orientations `P ≠ Q` of `S` admit `a ∈ P` with `sepInv a ∈ Q` and `a ≠ sepInv a`. -/
theorem IsOrientationOn.exists_mem_sepInv_mem_of_ne {S P Q : Set α}
    (hP : IsOrientationOn S P) (hQ : IsOrientationOn S Q) (hne : P ≠ Q) :
    ∃ a ∈ P, sepInv a ∈ Q ∧ a ≠ sepInv a := by
  obtain ⟨a, haP, haQ⟩ := hP.exists_mem_not_mem_of_ne hQ hne
  have hinvQ : sepInv a ∈ Q := hQ.sepInv_mem_of_not_mem (hP.subset haP) haQ
  exact ⟨a, haP, hinvQ, fun hEq ↦ haQ (by rwa [hEq])⟩

/-- `s` *distinguishes* `P` and `Q` via a non-degenerate `a ∈ s` with `a ∈ P` and `sepInv a ∈ Q`. -/
def Distinguishes (s : UnorientedSep α) (P Q : Set α) : Prop :=
  ∃ a ∈ s, a ∈ P ∧ sepInv a ∈ Q ∧ a ≠ sepInv a

theorem distinguishes_def (s : UnorientedSep α) (P Q : Set α) :
    Distinguishes s P Q = (∃ a ∈ s, a ∈ P ∧ sepInv a ∈ Q ∧ a ≠ sepInv a) := by rfl

theorem distinguishes_iff {s : UnorientedSep α} {P Q : Set α} :
    Distinguishes s P Q ↔ ∃ a ∈ s, a ∈ P ∧ sepInv a ∈ Q ∧ a ≠ sepInv a := Iff.rfl

/-- For orientations `P, Q` of `S`, `Distinguishes s P Q` holds iff `∃ a ∈ s, a ∈ P ∧ a ∉ Q`. -/
theorem distinguishes_iff_mem_not_mem {S P Q : Set α}
    (hP : IsOrientationOn S P) (hQ : IsOrientationOn S Q) {s : UnorientedSep α} :
    Distinguishes s P Q ↔ ∃ a ∈ s, a ∈ P ∧ a ∉ Q := by
  refine ⟨fun ⟨a, has, haP, hinvQ, hne⟩ ↦ ⟨a, has, haP, hQ.not_mem_of_sepInv_mem hne hinvQ⟩, ?_⟩
  rintro ⟨a, has, haP, haQ⟩; have hinvQ := hQ.sepInv_mem_of_not_mem (hP.subset haP) haQ
  exact ⟨a, has, haP, hinvQ, fun hEq ↦ haQ (by rwa [hEq])⟩

theorem Distinguishes.symm {s : UnorientedSep α} {P Q : Set α} (h : Distinguishes s P Q) :
    Distinguishes s Q P := by
  obtain ⟨a, has, haP, hinvQ, hne⟩ := h
  exact ⟨sepInv a, UnorientedSep.sepInv_mem_iff.mpr has, hinvQ, by simpa using haP,
    fun hEq ↦ hne (by simpa [eq_comm] using hEq)⟩

/-- If `s` distinguishes orientations `P, Q` of `S` and `b ∈ P ∩ Q`, then `s ≠ mk b`. -/
theorem Distinguishes.ne_unoriented {S P Q : Set α} {s : UnorientedSep α}
    (h : Distinguishes s P Q) (hP : IsOrientationOn S P) (hQ : IsOrientationOn S Q)
    {b : α} (hbP : b ∈ P) (hbQ : b ∈ Q) : s ≠ UnorientedSep.mk b := by
  rintro rfl; obtain ⟨a, has, haP, hinvQ, hne⟩ := h
  rcases UnorientedSep.mem_mk_iff.mp has with rfl | rfl
  · exact hQ.not_mem_of_sepInv_mem hne hinvQ hbQ
  · exact hP.not_mem_of_sepInv_mem hne (by simpa using hbP) haP

/-- Any two distinct orientations `P ≠ Q` of `S` are distinguished by some `s ∈ unorientedSet S`. -/
theorem IsOrientationOn.exists_distinguishes_of_ne {S P Q : Set α}
    (hP : IsOrientationOn S P) (hQ : IsOrientationOn S Q) (hne : P ≠ Q) :
    ∃ s ∈ unorientedSet S, Distinguishes s P Q :=
  let ⟨a, haP, hinvQ, hne_inv⟩ := hP.exists_mem_sepInv_mem_of_ne hQ hne
  ⟨UnorientedSep.mk a, mk_mem_unorientedSet (hP.subset haP),
    a, UnorientedSep.mem_mk_self a, haP, hinvQ, hne_inv⟩

/-- `N` *distinguishes* `Pcal` if every `P ≠ Q` in `Pcal` is distinguished by some `s ∈ N`. -/
def DistinguishesFamily (N : Set (UnorientedSep α)) (Pcal : Set (Set α)) : Prop :=
  ∀ ⦃P Q : Set α⦄, P ∈ Pcal → Q ∈ Pcal → P ≠ Q → ∃ s ∈ N, Distinguishes s P Q

theorem distinguishesFamily_def (N : Set (UnorientedSep α)) (Pcal : Set (Set α)) :
    DistinguishesFamily N Pcal =
      (∀ ⦃P Q : Set α⦄, P ∈ Pcal → Q ∈ Pcal → P ≠ Q → ∃ s ∈ N, Distinguishes s P Q) := by rfl

theorem distinguishesFamily_iff {N : Set (UnorientedSep α)} {Pcal : Set (Set α)} :
    DistinguishesFamily N Pcal ↔
      ∀ ⦃P Q : Set α⦄, P ∈ Pcal → Q ∈ Pcal → P ≠ Q → ∃ s ∈ N, Distinguishes s P Q := Iff.rfl

theorem DistinguishesFamily.mono_left {M N : Set (UnorientedSep α)} {Pcal : Set (Set α)}
    (h : DistinguishesFamily M Pcal) (hMN : M ⊆ N) : DistinguishesFamily N Pcal :=
  fun _ _ hP hQ hne ↦ let ⟨s, hs, hd⟩ := h hP hQ hne; ⟨s, hMN hs, hd⟩

theorem DistinguishesFamily.mono_right {N : Set (UnorientedSep α)} {Pcal Qcal : Set (Set α)}
    (h : DistinguishesFamily N Qcal) (hPQ : Pcal ⊆ Qcal) : DistinguishesFamily N Pcal :=
  fun _ _ hP hQ hne ↦ h (hPQ hP) (hPQ hQ) hne

theorem DistinguishesFamily.union_left {M N : Set (UnorientedSep α)} {Pcal : Set (Set α)}
    (h : DistinguishesFamily M Pcal) : DistinguishesFamily (M ∪ N) Pcal :=
  h.mono_left Set.subset_union_left
end Orientations

section Consistency
variable {α : Type*} [PartialOrder α] [SepInvolution α]
/-- `O` is *consistent* if no `a, b ∈ O` satisfy `sepInv a ≤ b` and `mk a ≠ mk b`. -/
def IsConsistent (O : Set α) : Prop :=
  ∀ ⦃a b : α⦄, a ∈ O → b ∈ O → sepInv a ≤ b → UnorientedSep.mk a = UnorientedSep.mk b

theorem isConsistent_def (O : Set α) : IsConsistent O =
    (∀ ⦃a b : α⦄, a ∈ O → b ∈ O → sepInv a ≤ b → UnorientedSep.mk a = UnorientedSep.mk b) := by
  rfl

theorem isConsistent_iff {O : Set α} : IsConsistent O ↔
    ∀ ⦃a b : α⦄, a ∈ O → b ∈ O → sepInv a ≤ b → UnorientedSep.mk a = UnorientedSep.mk b := Iff.rfl

theorem IsConsistent.subset {O O' : Set α} (hO : IsConsistent O) (hsub : O' ⊆ O) :
    IsConsistent O' := fun _ _ ha hb hle ↦ hO (hsub ha) (hsub hb) hle

theorem IsConsistent.eq_mk_of_sepInv_le {O : Set α} (hO : IsConsistent O) {a b : α}
    (ha : a ∈ O) (hb : b ∈ O) (hle : sepInv a ≤ b) : UnorientedSep.mk a = UnorientedSep.mk b :=
  hO ha hb hle

theorem IsConsistent.not_sepInv_le_of_ne {O : Set α} (hO : IsConsistent O) {a b : α}
    (ha : a ∈ O) (hb : b ∈ O) (hne : UnorientedSep.mk a ≠ UnorientedSep.mk b) : ¬ sepInv a ≤ b :=
  fun hle ↦ hne (hO ha hb hle)

/-- Downward closure of a consistent orientation `O` of `S` away from `sepInv b`. -/
theorem IsConsistent.mem_of_le_of_ne_sepInv {S O : Set α} (hcons : IsConsistent O)
    (hO : IsOrientationOn S O) {a b : α} (haS : a ∈ S) (hbO : b ∈ O) (hle : a ≤ b)
    (hne : a ≠ sepInv b) : a ∈ O := by
  by_contra haO
  have hmk := hcons (hO.sepInv_mem_of_not_mem haS haO) hbO (by simpa using hle)
  rw [UnorientedSep.mk_sepInv, UnorientedSep.mk_eq_iff] at hmk
  exact hmk.elim (fun hEq ↦ haO (hEq ▸ hbO)) hne

/-- Helper downward-closure lemma for consistent orientations when `a ∈ r` and `b ∉ r`. -/
theorem IsConsistent.mem_of_le_of_mem_of_not_mem {S O : Set α} (hcons : IsConsistent O)
    (hO : IsOrientationOn S O) {r : UnorientedSep α} {a b : α} (haS : a ∈ S) (hbO : b ∈ O)
    (hle : a ≤ b) (har : a ∈ r) (hbr : b ∉ r) : a ∈ O :=
  hcons.mem_of_le_of_ne_sepInv hO haS hbO hle (UnorientedSep.ne_sepInv_of_mem_of_not_mem har hbr)

/-- Every nested set `N` whose elements distinguish pairs of consistent orientations of `S` is a
tree set. -/
theorem IsNestedSet.isTreeSet_of_distinguishes {S : Set α} {N : Set (UnorientedSep α)}
    (hS : IsSepClosed S) (hN : IsNestedSet N)
    (hdist : ∀ s ∈ N, ∃ P Q, IsOrientationOn S P ∧ IsConsistent P ∧
      IsOrientationOn S Q ∧ IsConsistent Q ∧ Distinguishes s P Q) : IsTreeSet N := by
  refine ⟨hN, fun r hr s hs hne a har b hbs ⟨hab, hainv⟩ ↦ ?_⟩
  have hmemU : ∀ t ∈ N, t ∈ unorientedSet S := fun t ht ↦ by
    obtain ⟨_, _, hP, _, _, _, x, hxt, hxP, -, -⟩ := hdist t ht
    exact ⟨x, hP.subset hxP, UnorientedSep.eq_mk_of_mem hxt⟩
  have haS : a ∈ S := hS.mem_of_mem_unorientedSet (hmemU r hr) har
  have hbS : b ∈ S := hS.mem_of_mem_unorientedSet (hmemU s hs) hbs
  have hbr : b ∉ r :=
    fun hm ↦ hne ((UnorientedSep.eq_mk_of_mem hm).trans (UnorientedSep.eq_mk_of_mem hbs).symm)
  have hinvbr : sepInv b ∉ r := fun hm ↦ hbr (UnorientedSep.sepInv_mem_iff.mp hm)
  have elim {Q : Set α} (hQ : IsOrientationOn S Q) (hcQ : IsConsistent Q)
      (hinvQ : sepInv a ∈ Q) (hnea : a ≠ sepInv a) : False :=
    (hQ.mem_or_sepInv_mem hbS).elim
      (fun hbQ ↦ hQ.not_mem_of_sepInv_mem hnea hinvQ
        (hcQ.mem_of_le_of_mem_of_not_mem hQ haS hbQ hab har hbr))
      (fun hinvbQ ↦ hQ.not_mem_of_sepInv_mem hnea hinvQ
        (hcQ.mem_of_le_of_mem_of_not_mem hQ haS hinvbQ hainv har hinvbr))
  obtain ⟨P, Q, hP, hcP, hQ, hcQ, x, hxr, hxP, hinvQ, hnex⟩ := hdist r hr
  rcases UnorientedSep.eq_or_eq_sepInv_of_mem har hxr with rfl | rfl
  · exact elim hQ hcQ hinvQ hnex
  · exact elim hP hcP (by simpa using hxP) (by simpa [eq_comm] using hnex)
end Consistency
section SubmodularDefs
variable {U : Type*} [Lattice U]
/-- `S : Set U` is *structurally submodular* if `∀ a b ∈ S, a ⊔ b ∈ S ∨ a ⊓ b ∈ S`. -/
def IsStructurallySubmodular (S : Set U) : Prop :=
  ∀ ⦃a b : U⦄, a ∈ S → b ∈ S → (a ⊔ b) ∈ S ∨ (a ⊓ b) ∈ S

theorem isStructurallySubmodular_def (S : Set U) :
    IsStructurallySubmodular S = (∀ ⦃a b : U⦄, a ∈ S → b ∈ S → (a ⊔ b) ∈ S ∨ (a ⊓ b) ∈ S) := by
  rfl

theorem isStructurallySubmodular_iff {S : Set U} :
    IsStructurallySubmodular S ↔ ∀ ⦃a b : U⦄, a ∈ S → b ∈ S → (a ⊔ b) ∈ S ∨ (a ⊓ b) ∈ S := Iff.rfl
end SubmodularDefs
section ProfilePredicates
variable {U : Type*} [Lattice U] [SepInvolution U]
/-- A set `P : Set U` has the *profile property* if `∀ a b ∈ P, (sepInv a ⊓ sepInv b) ∉ P`. -/
def HasProfileProperty (P : Set U) : Prop :=
  ∀ ⦃a b : U⦄, a ∈ P → b ∈ P → (sepInv a ⊓ sepInv b) ∉ P

theorem hasProfileProperty_def (P : Set U) :
    HasProfileProperty P = (∀ ⦃a b : U⦄, a ∈ P → b ∈ P → (sepInv a ⊓ sepInv b) ∉ P) := by rfl

theorem hasProfileProperty_iff {P : Set U} :
    HasProfileProperty P ↔ ∀ ⦃a b : U⦄, a ∈ P → b ∈ P → (sepInv a ⊓ sepInv b) ∉ P := Iff.rfl

/-- `P` is a *profile* on `S` if it is a consistent orientation with `HasProfileProperty`. -/
def IsProfileOn (S P : Set U) : Prop :=
  IsOrientationOn S P ∧ IsConsistent P ∧ HasProfileProperty P

theorem isProfileOn_def (S P : Set U) :
    IsProfileOn S P = (IsOrientationOn S P ∧ IsConsistent P ∧ HasProfileProperty P) := by rfl

@[simp, grind =] theorem isProfileOn_iff {S P : Set U} :
    IsProfileOn S P ↔ IsOrientationOn S P ∧ IsConsistent P ∧ HasProfileProperty P := Iff.rfl

theorem IsProfileOn.isOrientationOn {S P : Set U} (hP : IsProfileOn S P) : IsOrientationOn S P :=
  hP.1

theorem IsProfileOn.isConsistent {S P : Set U} (hP : IsProfileOn S P) : IsConsistent P := hP.2.1

theorem IsProfileOn.hasProfileProperty {S P : Set U} (hP : IsProfileOn S P) :
    HasProfileProperty P := hP.2.2

/-- No profile can contain a degenerate separation `a = sepInv a`. -/
theorem IsProfileOn.ne_sepInv {S P : Set U} (hP : IsProfileOn S P) {a : U} (ha : a ∈ P) :
    a ≠ sepInv a := fun hEq ↦ by
  have hnot := hP.hasProfileProperty ha ha; rw [← hEq, inf_idem] at hnot; exact hnot ha
end ProfilePredicates

section ProfileOrderReversing
variable {U : Type*} [Lattice U] [SepInvolution U] [IsOrderReversingInvolution U]
/-- An orientation `P` of `S` with `HasProfileProperty P` is closed under joins in `S`. -/
theorem HasProfileProperty.sup_mem_of_isOrientationOn {S P : Set U}
    (hprop : HasProfileProperty P) (hP : IsOrientationOn S P) {a b : U}
    (ha : a ∈ P) (hb : b ∈ P) (hsup : a ⊔ b ∈ S) : a ⊔ b ∈ P :=
  (hP.mem_or_sepInv_mem hsup).resolve_right fun hinv ↦ hprop ha hb (sepInv_sup a b ▸ hinv)
end ProfileOrderReversing

/-! ### Separation Isomorphisms `SepIso` -/

/-- An isomorphism between two separation posets preserving both `≤` and `sepInv`. -/
structure SepIso (α : Type*) (β : Type*) [PartialOrder α] [SepInvolution α]
    [PartialOrder β] [SepInvolution β] extends α ≃o β where
  /-- A separation isomorphism commutes with `sepInv`. -/
  map_sepInv' : ∀ a : α, toEquiv (sepInv a) = sepInv (toEquiv a)

/-- Identity separation isomorphism on `α`. -/
@[expose] def SepIso.refl (α : Type*) [PartialOrder α] [SepInvolution α] : SepIso α α :=
  { OrderIso.refl α with map_sepInv' := fun _ ↦ rfl }

section IsoBasic
variable {α β γ : Type*} [PartialOrder α] [SepInvolution α]
  [PartialOrder β] [SepInvolution β] [PartialOrder γ] [SepInvolution γ]
/-- `SepIso α β` is a bundled equivalence between `α` and `β`. -/
instance instEquivLikeSepIso : EquivLike (SepIso α β) α β where
  coe e := e.toFun; inv e := e.invFun
  left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `SepIso α β` is a bundled order isomorphism class between `α` and `β`. -/
instance instOrderIsoClassSepIso : OrderIsoClass (SepIso α β) α β where
  map_le_map_iff e := e.map_rel_iff'

@[ext] theorem SepIso.ext {e₁ e₂ : SepIso α β} (h : ∀ a : α, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem SepIso.coe_toRelIso (e : SepIso α β) : ⇑e.toRelIso = ⇑e := rfl

@[simp, grind =] theorem SepIso.map_sepInv (e : SepIso α β) (a : α) : e (sepInv a) = sepInv (e a) :=
  e.map_sepInv' a

@[simp] theorem SepIso.refl_apply (a : α) : SepIso.refl α a = a := by rfl

/-- Inverse of a separation isomorphism. -/
@[expose] def SepIso.symm (e : SepIso α β) : SepIso β α :=
  { e.toRelIso.symm with
    map_sepInv' := fun b ↦ e.toEquiv.injective (by
      change e.toEquiv (e.toEquiv.symm (sepInv b)) = e.toEquiv (sepInv (e.toEquiv.symm b))
      rw [e.map_sepInv', Equiv.apply_symm_apply, Equiv.apply_symm_apply]) }

@[simp] theorem SepIso.symm_symm (e : SepIso α β) : e.symm.symm = e := by rfl

@[simp] theorem SepIso.symm_apply_apply (e : SepIso α β) (a : α) : e.symm (e a) = a := e.left_inv a

@[simp] theorem SepIso.apply_symm_apply (e : SepIso α β) (b : β) : e (e.symm b) = b := e.right_inv b

/-- Composition of separation isomorphisms `(e₂.comp e₁) a = e₂ (e₁ a)`. -/
@[expose] def SepIso.comp (e₂ : SepIso β γ) (e₁ : SepIso α β) : SepIso α γ :=
  { e₁.toRelIso.trans e₂.toRelIso with
    map_sepInv' := fun a ↦ by
      change e₂ (e₁ (sepInv a)) = sepInv (e₂ (e₁ a)); rw [e₁.map_sepInv, e₂.map_sepInv] }

@[simp] theorem SepIso.comp_apply (e₂ : SepIso β γ) (e₁ : SepIso α β) (a : α) :
    e₂.comp e₁ a = e₂ (e₁ a) := by rfl

theorem SepIso.mem_image_iff (e : SepIso α β) {S : Set α} {a : α} :
    e a ∈ e '' S ↔ a ∈ S :=
  ⟨by rintro ⟨x, hx, hEq⟩; exact EquivLike.injective e hEq ▸ hx, fun ha ↦ ⟨a, ha, rfl⟩⟩

private lemma symm_image_image (e : SepIso α β) (S : Set α) : e.symm '' (e '' S) = S := by
  ext a; exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx,
    fun ha ↦ ⟨e a, ⟨a, ha, rfl⟩, e.symm_apply_apply a⟩⟩

@[simp] theorem SepIso.map_areNested_iff (e : SepIso α β) {a b : α} :
    AreNested (e a) (e b) ↔ AreNested a b := by
  simp only [areNested_iff, ← e.map_sepInv, map_le_map_iff]

@[simp] theorem SepIso.map_areCrossing_iff (e : SepIso α β) {a b : α} :
    AreCrossing (e a) (e b) ↔ AreCrossing a b := by simp [areCrossing_iff]

private lemma isSepClosed_image (e : SepIso α β) {S : Set α} (hS : IsSepClosed S) :
    IsSepClosed (e '' S) := by rintro _ ⟨a, ha, rfl⟩; exact ⟨sepInv a, hS ha, e.map_sepInv a⟩

@[simp] theorem SepIso.isSepClosed_image_iff (e : SepIso α β) {S : Set α} :
    IsSepClosed (e '' S) ↔ IsSepClosed S :=
  ⟨fun h ↦ symm_image_image e S ▸ isSepClosed_image e.symm h, isSepClosed_image e⟩

/-- Equivalence on unoriented separations induced by a `SepIso`. -/
def SepIso.mapUnoriented (e : SepIso α β) : UnorientedSep α ≃ UnorientedSep β where
  toFun := Quotient.lift (fun a ↦ UnorientedSep.mk (e a)) (by
    rintro a b (rfl | rfl); exacts [rfl, by rw [e.map_sepInv, UnorientedSep.mk_sepInv]])
  invFun := Quotient.lift (fun b ↦ UnorientedSep.mk (e.symm b)) (by
    rintro a b (rfl | rfl); exacts [rfl, by rw [e.symm.map_sepInv, UnorientedSep.mk_sepInv]])
  left_inv s := UnorientedSep.inductionOn s fun a ↦ congrArg UnorientedSep.mk (e.symm_apply_apply a)
  right_inv s :=
    UnorientedSep.inductionOn s fun b ↦ congrArg UnorientedSep.mk (e.apply_symm_apply b)

@[simp, grind =] theorem SepIso.mapUnoriented_mk (e : SepIso α β) (a : α) :
    e.mapUnoriented (UnorientedSep.mk a) = UnorientedSep.mk (e a) := by rfl

@[simp] theorem SepIso.mapUnoriented_symm (e : SepIso α β) :
    e.mapUnoriented.symm = e.symm.mapUnoriented :=
  Equiv.ext fun s ↦ UnorientedSep.inductionOn s fun _ ↦ rfl

@[simp] theorem SepIso.mapUnoriented_refl :
    (SepIso.refl α).mapUnoriented = Equiv.refl (UnorientedSep α) :=
  Equiv.ext fun s ↦ UnorientedSep.inductionOn s fun _ ↦ rfl

@[simp] theorem SepIso.mapUnoriented_comp (e₂ : SepIso β γ) (e₁ : SepIso α β) :
    (e₂.comp e₁).mapUnoriented = e₁.mapUnoriented.trans e₂.mapUnoriented :=
  Equiv.ext fun s ↦ UnorientedSep.inductionOn s fun _ ↦ rfl

@[simp, grind =] theorem SepIso.mem_mapUnoriented_iff (e : SepIso α β) {s : UnorientedSep α}
    {a : α} : e a ∈ e.mapUnoriented s ↔ a ∈ s := by
  induction s using UnorientedSep.inductionOn with | h x =>
  simp only [SepIso.mapUnoriented_mk, UnorientedSep.mem_mk_iff, ← e.map_sepInv,
    (EquivLike.injective e).eq_iff]

@[simp] theorem SepIso.mapUnoriented_unorientedSet (e : SepIso α β) (S : Set α) :
    e.mapUnoriented '' unorientedSet S = unorientedSet (e '' S) := by
  ext t; exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨e a, ⟨a, ha, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨UnorientedSep.mk a, ⟨a, ha, rfl⟩, rfl⟩⟩

private lemma isConsistent_image (e : SepIso α β) {O : Set α} (hO : IsConsistent O) :
    IsConsistent (e '' O) := by
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hle
  rw [← e.map_sepInv, map_le_map_iff] at hle; simpa using congrArg e.mapUnoriented (hO ha hb hle)

@[simp] theorem SepIso.map_isConsistent_iff (e : SepIso α β) {O : Set α} :
    IsConsistent (e '' O) ↔ IsConsistent O :=
  ⟨fun h ↦ symm_image_image e O ▸ isConsistent_image e.symm h, isConsistent_image e⟩

private lemma isOrientationOn_image (e : SepIso α β) {S O : Set α} (hO : IsOrientationOn S O) :
    IsOrientationOn (e '' S) (e '' O) := by
  obtain ⟨hsub, hor, hnand⟩ := isOrientationOn_iff.mp hO
  refine isOrientationOn_iff.mpr ⟨Set.image_mono hsub, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (hor a ha).imp (fun h ↦ ⟨a, h, rfl⟩) fun h ↦ e.map_sepInv a ▸ ⟨sepInv a, h, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩ hne ⟨haO, hinvO⟩
    rw [← e.map_sepInv, e.mem_image_iff] at hinvO
    exact hnand a ha (fun hEq ↦ hne (by rw [← e.map_sepInv, ← hEq]))
      ⟨e.mem_image_iff.mp haO, hinvO⟩

@[simp] theorem SepIso.map_isOrientationOn_iff (e : SepIso α β) {S O : Set α} :
    IsOrientationOn (e '' S) (e '' O) ↔ IsOrientationOn S O :=
  ⟨fun h ↦ symm_image_image e S ▸ symm_image_image e O ▸ isOrientationOn_image e.symm h,
    isOrientationOn_image e⟩

@[simp] theorem SepIso.map_isOrientation_iff (e : SepIso α β) {O : Set α} :
    IsOrientation (e '' O) ↔ IsOrientation O := by
  rw [isOrientation_def, isOrientation_def,
    ← Set.image_univ_of_surjective (EquivLike.surjective e), e.map_isOrientationOn_iff]

private lemma mapUnoriented_isNested (e : SepIso α β) {r s : UnorientedSep α} (h : r.IsNested s) :
    (e.mapUnoriented r).IsNested (e.mapUnoriented s) :=
  let ⟨a₁, ha₁, a₂, ha₂, hle⟩ := h
  ⟨e a₁, e.mem_mapUnoriented_iff.mpr ha₁, e a₂, e.mem_mapUnoriented_iff.mpr ha₂,
    (map_le_map_iff e).mpr hle⟩

@[simp] theorem SepIso.mapUnoriented_isNested_iff (e : SepIso α β) {r s : UnorientedSep α} :
    (e.mapUnoriented r).IsNested (e.mapUnoriented s) ↔ r.IsNested s :=
  ⟨fun h ↦ by simpa [← SepIso.mapUnoriented_symm] using mapUnoriented_isNested e.symm h,
    mapUnoriented_isNested e⟩

@[simp] theorem SepIso.mapUnoriented_isCrossing_iff (e : SepIso α β) {r s : UnorientedSep α} :
    (e.mapUnoriented r).IsCrossing (e.mapUnoriented s) ↔ r.IsCrossing s :=
  not_congr e.mapUnoriented_isNested_iff

@[simp] theorem SepIso.mapUnoriented_isNestedSet_iff (e : SepIso α β) {N : Set (UnorientedSep α)} :
    IsNestedSet (e.mapUnoriented '' N) ↔ IsNestedSet N :=
  ⟨fun hN _ hr _ hs ↦ e.mapUnoriented_isNested_iff.mp (hN ⟨_, hr, rfl⟩ ⟨_, hs, rfl⟩),
    by rintro hN _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩; exact e.mapUnoriented_isNested_iff.mpr (hN hr hs)⟩

private lemma isTreeSet_mapUnoriented (e : SepIso α β) {N : Set (UnorientedSep α)}
    (hN : IsTreeSet N) : IsTreeSet (e.mapUnoriented '' N) := by
  refine ⟨e.mapUnoriented_isNestedSet_iff.mpr hN.1, ?_⟩
  rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ hne b₁ hb₁ b₂ hb₂ ⟨h₁, h₂⟩
  exact hN.2 hr hs (fun hEq ↦ hne (congrArg e.mapUnoriented hEq))
    ((e.mem_mapUnoriented_iff (a := e.symm b₁)).mp (by simpa using hb₁))
    ((e.mem_mapUnoriented_iff (a := e.symm b₂)).mp (by simpa using hb₂))
    ⟨(map_le_map_iff e).mp (by simpa using h₁),
      (map_le_map_iff e).mp (by simpa [e.map_sepInv] using h₂)⟩

@[simp] theorem SepIso.mapUnoriented_isTreeSet_iff (e : SepIso α β) {N : Set (UnorientedSep α)} :
    IsTreeSet (e.mapUnoriented '' N) ↔ IsTreeSet N :=
  ⟨fun h ↦ by simpa [← SepIso.mapUnoriented_symm, Set.image_image] using
      isTreeSet_mapUnoriented e.symm h, isTreeSet_mapUnoriented e⟩

private lemma distinguishes_mapUnoriented (e : SepIso α β) {s : UnorientedSep α} {P Q : Set α}
    (h : Distinguishes s P Q) : Distinguishes (e.mapUnoriented s) (e '' P) (e '' Q) := by
  obtain ⟨a, has, haP, hinvQ, hne⟩ := h
  refine ⟨e a, e.mem_mapUnoriented_iff.mpr has, ⟨a, haP, rfl⟩,
    e.map_sepInv a ▸ ⟨sepInv a, hinvQ, rfl⟩, ?_⟩
  rw [← e.map_sepInv]; exact (EquivLike.injective e).ne hne

@[simp] theorem SepIso.mapUnoriented_distinguishes_iff (e : SepIso α β) {s : UnorientedSep α}
    {P Q : Set α} : Distinguishes (e.mapUnoriented s) (e '' P) (e '' Q) ↔ Distinguishes s P Q :=
  ⟨fun h ↦ by simpa [← SepIso.mapUnoriented_symm, symm_image_image] using
      distinguishes_mapUnoriented e.symm h, distinguishes_mapUnoriented e⟩

@[simp] theorem SepIso.mapUnoriented_distinguishesFamily_iff (e : SepIso α β)
    {N : Set (UnorientedSep α)} {Pcal : Set (Set α)} :
    DistinguishesFamily (e.mapUnoriented '' N) ((fun P ↦ e '' P) '' Pcal) ↔
      DistinguishesFamily N Pcal := by
  have hinj := Set.image_injective.mpr (EquivLike.injective e)
  refine ⟨fun h P Q hP hQ hne ↦ ?_, ?_⟩
  · obtain ⟨_, ⟨s, hsN, rfl⟩, hdist⟩ := h ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩ (hinj.ne hne)
    exact ⟨s, hsN, e.mapUnoriented_distinguishes_iff.mp hdist⟩
  · rintro h _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩ hne
    obtain ⟨s, hsN, hdist⟩ := h hP hQ (fun hEq ↦ hne (congrArg _ hEq))
    exact ⟨e.mapUnoriented s, ⟨s, hsN, rfl⟩, e.mapUnoriented_distinguishes_iff.mpr hdist⟩
end IsoBasic

/-! ### Separation-Closed Sub-Carriers `SepSub` -/

/-- The separation-closed sub-carrier of elements belonging to `S : Set α`. -/
@[ext] structure SepSub {α : Type*} [SepInvolution α] (S : Set α) (_hS : IsSepClosed S) where
  /-- The underlying ambient element in `α`. -/
  val : α
  /-- Membership witness `val ∈ S`. -/
  mem : val ∈ S

section SubInvolution
variable {α : Type*} [SepInvolution α] {S : Set α} {hS : IsSepClosed S}
attribute [coe] SepSub.val
/-- Coercion from `SepSub S hS` to the ambient separation carrier `α`. -/
instance instCoeOutSepSub : CoeOut (SepSub S hS) α where coe := SepSub.val

/-- Separation involution on `SepSub S hS` restricted from `α`. -/
instance instSepInvolutionSepSub : SepInvolution (SepSub S hS) where
  sepInv x := ⟨sepInv x.val, hS.sepInv_mem x.mem⟩
  sepInv_sepInv x := SepSub.ext (sepInv_idem x.val)

@[simp, grind =] theorem SepSub.sepInv_val (x : SepSub S hS) : (sepInv x).val = sepInv x.val := rfl

@[simp, grind =] theorem SepSub.val_inj {x y : SepSub S hS} : x.val = y.val ↔ x = y :=
  ⟨SepSub.ext, congrArg SepSub.val⟩

/-- Finiteness of `SepSub S hS` from `Finite S`. -/
instance instFiniteSepSub [Finite S] : Finite (SepSub S hS) :=
  Finite.of_equiv S ⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.val, x.mem⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical map sending `UnorientedSep (SepSub S hS)` to the ambient `UnorientedSep α`. -/
def SepSub.toAmbientUnoriented (r : UnorientedSep (SepSub S hS)) : UnorientedSep α :=
  Quotient.lift (fun x : SepSub S hS ↦ UnorientedSep.mk x.val)
    (by rintro x y (rfl | rfl); exacts [rfl, by rw [SepSub.sepInv_val, UnorientedSep.mk_sepInv]]) r

@[simp, grind =] theorem SepSub.toAmbientUnoriented_mk (x : SepSub S hS) :
    SepSub.toAmbientUnoriented (UnorientedSep.mk x) = UnorientedSep.mk x.val := by rfl

theorem SepSub.toAmbientUnoriented_mem (r : UnorientedSep (SepSub S hS)) :
    SepSub.toAmbientUnoriented r ∈ unorientedSet S :=
  UnorientedSep.inductionOn r fun x ↦ ⟨x.val, x.mem, rfl⟩

theorem SepSub.toAmbientUnoriented_injective :
    Function.Injective (SepSub.toAmbientUnoriented (S := S) (hS := hS)) := by
  intro r₁ r₂ hEq; induction r₁ using UnorientedSep.inductionOn with | h x =>
  induction r₂ using UnorientedSep.inductionOn with | h y =>
  simp only [SepSub.toAmbientUnoriented_mk, UnorientedSep.mk_eq_iff] at hEq ⊢
  exact hEq.imp SepSub.ext SepSub.ext

@[simp, grind =] theorem SepSub.mem_toAmbientUnoriented_iff {r : UnorientedSep (SepSub S hS)}
    {x : SepSub S hS} : x.val ∈ SepSub.toAmbientUnoriented r ↔ x ∈ r := by
  induction r using UnorientedSep.inductionOn with | h y => simp [← SepSub.sepInv_val]

/-- Equivalence `{s : UnorientedSep α // s ∈ unorientedSet S} ≃ UnorientedSep (SepSub S hS)`. -/
noncomputable def SepSub.unorientedEquiv (S : Set α) (hS : IsSepClosed S) :
    {s : UnorientedSep α // s ∈ unorientedSet S} ≃ UnorientedSep (SepSub S hS) :=
  (Equiv.ofBijective
    (fun r : UnorientedSep (SepSub S hS) ↦
      (⟨SepSub.toAmbientUnoriented r, SepSub.toAmbientUnoriented_mem r⟩ :
        {s : UnorientedSep α // s ∈ unorientedSet S}))
    ⟨fun _ _ h ↦ SepSub.toAmbientUnoriented_injective (congrArg Subtype.val h),
      fun ⟨_, a, ha, hs⟩ ↦ ⟨UnorientedSep.mk ⟨a, ha⟩, Subtype.ext hs.symm⟩⟩).symm

@[simp] theorem SepSub.unorientedEquiv_symm_coe (r : UnorientedSep (SepSub S hS)) :
    ((SepSub.unorientedEquiv S hS).symm r : UnorientedSep α) = SepSub.toAmbientUnoriented r := by
  rfl

@[simp] theorem SepSub.toAmbientUnoriented_unorientedEquiv
    (s : {s : UnorientedSep α // s ∈ unorientedSet S}) :
    SepSub.toAmbientUnoriented (SepSub.unorientedEquiv S hS s) = s.val :=
  congrArg Subtype.val ((SepSub.unorientedEquiv S hS).symm_apply_apply s)

@[simp] theorem SepSub.unorientedEquiv_mk (a : α) (ha : a ∈ S) :
    SepSub.unorientedEquiv S hS ⟨UnorientedSep.mk a, mk_mem_unorientedSet ha⟩ =
      UnorientedSep.mk ⟨a, ha⟩ :=
  (SepSub.unorientedEquiv S hS).symm.injective (Subtype.ext (by simp))

@[simp] theorem SepSub.mem_unorientedEquiv_iff {s : {s : UnorientedSep α // s ∈ unorientedSet S}}
    {x : SepSub S hS} : x ∈ SepSub.unorientedEquiv S hS s ↔ x.val ∈ s.val := by
  rw [← SepSub.mem_toAmbientUnoriented_iff, SepSub.toAmbientUnoriented_unorientedEquiv]

@[simp] theorem SepSub.isOrientation_preimage_iff {P : Set α} (hPS : P ⊆ S) :
    IsOrientation {x : SepSub S hS | x.val ∈ P} ↔ IsOrientationOn S P := by
  rw [isOrientation_iff, isOrientationOn_iff]
  exact ⟨fun ⟨hor, hnand⟩ ↦ ⟨hPS, fun a ha ↦ hor ⟨a, ha⟩, fun a ha hne h ↦
      hnand ⟨a, ha⟩ (fun hEq ↦ hne (congrArg SepSub.val hEq)) h⟩,
    fun ⟨_, hor, hnand⟩ ↦ ⟨fun x ↦ hor x.val x.mem, fun x hne h ↦
      hnand x.val x.mem (fun hEq ↦ hne (SepSub.ext hEq)) h⟩⟩

@[simp] theorem SepSub.isOrientationOn_val_image_iff {P : Set (SepSub S hS)} :
    IsOrientationOn S (SepSub.val '' P) ↔ IsOrientation P := by
  have hpre : {x : SepSub S hS | x.val ∈ SepSub.val '' P} = P := by ext x; simp
  rw [← SepSub.isOrientation_preimage_iff (by rintro _ ⟨x, -, rfl⟩; exact x.mem), hpre]

@[simp] theorem SepSub.distinguishes_unorientedEquiv_iff
    {s : {s : UnorientedSep α // s ∈ unorientedSet S}} {P Q : Set α} :
    Distinguishes (SepSub.unorientedEquiv S hS s)
      {x : SepSub S hS | x.val ∈ P} {x : SepSub S hS | x.val ∈ Q} ↔ Distinguishes s.val P Q :=
  ⟨fun ⟨x, hxs, hxP, hinvQ, hne⟩ ↦ ⟨x.val, SepSub.mem_unorientedEquiv_iff.mp hxs,
    hxP, hinvQ, fun hEq ↦ hne (SepSub.ext hEq)⟩, fun ⟨a, has, haP, hinvQ, hne⟩ ↦
    ⟨⟨a, hS.mem_of_mem_unorientedSet s.property has⟩, SepSub.mem_unorientedEquiv_iff.mpr has,
      haP, hinvQ, fun hEq ↦ hne (congrArg SepSub.val hEq)⟩⟩
end SubInvolution

section SubPartialOrder
variable {α : Type*} [PartialOrder α] [SepInvolution α] {S : Set α} {hS : IsSepClosed S}
/-- Partial order on `SepSub S hS` induced by the ambient `PartialOrder α`. -/
instance instPartialOrderSepSub : PartialOrder (SepSub S hS) where
  le x y := x.val ≤ y.val; lt x y := x.val < y.val; le_refl x := le_refl x.val
  le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := SepSub.ext (le_antisymm h₁ h₂)

@[simp, grind =] theorem SepSub.val_le_val {x y : SepSub S hS} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp, grind =] theorem SepSub.val_lt_val {x y : SepSub S hS} : x.val < y.val ↔ x < y := Iff.rfl

@[simp] theorem SepSub.areNested_iff {x y : SepSub S hS} :
    AreNested x y ↔ AreNested x.val y.val := Iff.rfl

@[simp] theorem SepSub.areCrossing_iff {x y : SepSub S hS} :
    AreCrossing x y ↔ AreCrossing x.val y.val := Iff.rfl

@[simp] theorem SepSub.isNested_toAmbientUnoriented_iff {r₁ r₂ : UnorientedSep (SepSub S hS)} :
    (SepSub.toAmbientUnoriented r₁).IsNested (SepSub.toAmbientUnoriented r₂) ↔ r₁.IsNested r₂ := by
  refine ⟨?_, fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x.val, SepSub.mem_toAmbientUnoriented_iff.mpr hx,
    y.val, SepSub.mem_toAmbientUnoriented_iff.mpr hy, hxy⟩⟩
  rintro ⟨a, ha, b, hb, hab⟩
  exact ⟨⟨a, hS.mem_of_mem_unorientedSet (SepSub.toAmbientUnoriented_mem r₁) ha⟩,
    (SepSub.mem_toAmbientUnoriented_iff (x := ⟨a, _⟩)).mp ha,
    ⟨b, hS.mem_of_mem_unorientedSet (SepSub.toAmbientUnoriented_mem r₂) hb⟩,
    (SepSub.mem_toAmbientUnoriented_iff (x := ⟨b, _⟩)).mp hb, hab⟩

@[simp] theorem SepSub.isNested_unorientedEquiv_iff
    {s₁ s₂ : {s : UnorientedSep α // s ∈ unorientedSet S}} :
    (SepSub.unorientedEquiv S hS s₁).IsNested (SepSub.unorientedEquiv S hS s₂) ↔
      s₁.val.IsNested s₂.val := by
  rw [← SepSub.isNested_toAmbientUnoriented_iff,
    SepSub.toAmbientUnoriented_unorientedEquiv, SepSub.toAmbientUnoriented_unorientedEquiv]

@[simp] theorem SepSub.isNestedSet_toAmbientUnoriented_image_iff
    {N : Set (UnorientedSep (SepSub S hS))} :
    IsNestedSet (SepSub.toAmbientUnoriented '' N) ↔ IsNestedSet N :=
  ⟨fun hN _ hr₁ _ hr₂ ↦ SepSub.isNested_toAmbientUnoriented_iff.mp (hN ⟨_, hr₁, rfl⟩ ⟨_, hr₂, rfl⟩),
    by rintro hN _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
       exact SepSub.isNested_toAmbientUnoriented_iff.mpr (hN hr₁ hr₂)⟩

@[simp] theorem SepSub.isTreeSet_toAmbientUnoriented_image_iff
    {N : Set (UnorientedSep (SepSub S hS))} :
    IsTreeSet (SepSub.toAmbientUnoriented '' N) ↔ IsTreeSet N := by
  rw [isTreeSet_iff, isTreeSet_iff, SepSub.isNestedSet_toAmbientUnoriented_image_iff]
  refine and_congr_right' ⟨fun h r₁ hr₁ r₂ hr₂ hne x hx y hy ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact h ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩ (SepSub.toAmbientUnoriented_injective.ne hne)
      (SepSub.mem_toAmbientUnoriented_iff.mpr hx) (SepSub.mem_toAmbientUnoriented_iff.mpr hy)
      ⟨h₁, h₂⟩
  · rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ hne a ha b hb ⟨h₁, h₂⟩
    let x : SepSub S hS := ⟨a, hS.mem_of_mem_unorientedSet (SepSub.toAmbientUnoriented_mem r₁) ha⟩
    let y : SepSub S hS := ⟨b, hS.mem_of_mem_unorientedSet (SepSub.toAmbientUnoriented_mem r₂) hb⟩
    exact h hr₁ hr₂ (fun hEq ↦ hne (congrArg SepSub.toAmbientUnoriented hEq))
      ((SepSub.mem_toAmbientUnoriented_iff (x := x)).mp ha)
      ((SepSub.mem_toAmbientUnoriented_iff (x := y)).mp hb) ⟨h₁, h₂⟩

@[simp] theorem SepSub.isConsistent_preimage_iff {P : Set α} (hPS : P ⊆ S) :
    IsConsistent {x : SepSub S hS | x.val ∈ P} ↔ IsConsistent P := by
  refine ⟨fun hcons a b ha hb hle ↦ ?_, fun hcons x y hx hy hle ↦
    SepSub.toAmbientUnoriented_injective (by simpa using hcons hx hy hle)⟩
  have hEq := hcons (a := ⟨a, hPS ha⟩) (b := ⟨b, hPS hb⟩) ha hb hle
  simpa using congrArg (SepSub.toAmbientUnoriented (S := S) (hS := hS)) hEq

@[simp] theorem SepSub.isConsistent_val_image_iff {P : Set (SepSub S hS)} :
    IsConsistent (SepSub.val '' P) ↔ IsConsistent P := by
  have hpre : {x : SepSub S hS | x.val ∈ SepSub.val '' P} = P := by ext x; simp
  rw [← SepSub.isConsistent_preimage_iff (by rintro _ ⟨x, -, rfl⟩; exact x.mem), hpre]
end SubPartialOrder

section SubOrderReversing
variable {α : Type*} [PartialOrder α] [SepInvolution α] [IsOrderReversingInvolution α]
  {S : Set α} {hS : IsSepClosed S}
/-- `SepSub S hS` inherits `IsOrderReversingInvolution` from the ambient separation poset `α`. -/
instance instIsOrderReversingInvolutionSepSub : IsOrderReversingInvolution (SepSub S hS) where
  sepInv_le_sepInv_iff x y := sepInv_le_sepInv_iff (a := x.val) (b := y.val)
end SubOrderReversing
end Separation
