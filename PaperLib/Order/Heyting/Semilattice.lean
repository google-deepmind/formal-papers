module

public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.Nucleus
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Heyting Semilattices, Implicative Ideals, Continuous Morphisms, and Nuclear Ranges

A *Heyting semilattice* (also known as a Brouwerian semilattice or implicative meet-semilattice) is
a meet-semilattice with top element `⊤` equipped with a binary implication `⇨` right-adjoint to
meet: `a ≤ b ⇨ c ↔ a ⊓ b ≤ c`. Every generalized Heyting algebra is a Heyting semilattice, while
general Heyting semilattices need not admit binary joins.

This module develops the equational calculus of Heyting semilattices, open and closed sets
associated to an element, the complete distributive lattice of implicative ideals (dual filters
closed under `⊤`, `⊓`, and `x ⇨ ·`) together with the Boolean complementation of closed and open
ideals, continuous maps ($l$-morphisms) characterized via the Frobenius reciprocity condition, and
nuclear ranges (`Set.range ν` for `ν : Nucleus H`), culminating in their preservation under
continuous direct images and their representation as intersections of products of closed and open
sets.

## Main declarations

- `HeytingSemilattice`, `HeytingSemilattice.instOfGeneralizedHeytingAlgebra`: class of Heyting
  semilattices and canonical instance from `GeneralizedHeytingAlgebra`.
- `HeytingSemilattice.le_himp_iff'`, `HeytingSemilattice.le_himp_comm`,
  `HeytingSemilattice.le_himp`, `HeytingSemilattice.himp_self`,
  `HeytingSemilattice.himp_eq_top_iff`, `HeytingSemilattice.top_himp`,
  `HeytingSemilattice.himp_top`, `HeytingSemilattice.himp_inf_distrib`,
  `HeytingSemilattice.himp_himp`, `HeytingSemilattice.himp_himp_comm`,
  `HeytingSemilattice.le_himp_himp_self`, `HeytingSemilattice.himp_himp_inf_himp`: fundamental
  identities of Heyting semilattices.
- `HeytingSemilattice.openSet`, `HeytingSemilattice.closedSet`, `HeytingSemilattice.topSingleton`,
  `HeytingSemilattice.openSet_eq_setOf_himp_eq`,
  `HeytingSemilattice.closedSet_subset_closedSet_iff`,
  `HeytingSemilattice.openSet_subset_openSet_iff`, `HeytingSemilattice.closedSet_bot`,
  `HeytingSemilattice.closedSet_top`, `HeytingSemilattice.closedSet_inf`,
  `HeytingSemilattice.closedSet_sup`, `HeytingSemilattice.openSet_bot`,
  `HeytingSemilattice.openSet_top`, `HeytingSemilattice.openSet_inf`,
  `HeytingSemilattice.openSet_sup`: open and closed sets and their Heyting-algebra calculus.
- `HeytingSemilattice.Ideal`, `HeytingSemilattice.Ideal.instCompleteLattice`,
  `HeytingSemilattice.Ideal.sup_coe_eq_image2_inf`,
  `HeytingSemilattice.Ideal.instDistribLattice`, `HeytingSemilattice.closedIdeal`,
  `HeytingSemilattice.openIdeal`, `HeytingSemilattice.isCompl_closedIdeal_openIdeal`: complete
  distributive lattice of ideals and complementation of closed and open ideals.
- `HeytingSemilattice.IsContinuous`, `HeytingSemilattice.isContinuous_iff_frobenius`: continuous
  maps between Heyting semilattices and their Frobenius reciprocity characterization.
- `HeytingSemilattice.IsNuclearRange`, `HeytingSemilattice.Nucleus.himp_apply_left`,
  `HeytingSemilattice.Nucleus.map_himp_le`, `HeytingSemilattice.Nucleus.map_himp_right`,
  `HeytingSemilattice.openNucleus`, `HeytingSemilattice.isNuclearRange_openSet`,
  `HeytingSemilattice.forall_isNuclearRange_closedSet_iff_exists_generalizedHeytingAlgebra`,
  `HeytingSemilattice.forall_isNuclearRange_closedSet_nonempty_generalizedHeytingAlgebra`,
  `HeytingSemilattice.IsContinuous.image_isNuclearRange`,
  `HeytingSemilattice.Nucleus.range_eq_sInter`: nuclear ranges, open nuclei, generalized Heyting
  algebra criterion, continuous direct image preservation, and canonical intersection formula.

## References

* João Areias, Jorge Picado, *Basic zero-dimensional spaces: a unifying framework for continuity
  and openness*, arXiv:2608.06285 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

/-- A *Heyting semilattice* (Brouwerian semilattice) is a meet-semilattice with top element `⊤`
equipped with a Heyting implication `⇨` satisfying the residuation law `a ≤ b ⇨ c ↔ a ⊓ b ≤ c`. -/
class HeytingSemilattice (H : Type*) extends SemilatticeInf H, OrderTop H, HImp H where
  /-- Residuation characterization of Heyting implication. -/
  le_himp_iff (a b c : H) : a ≤ b ⇨ c ↔ a ⊓ b ≤ c

namespace HeytingSemilattice

/-- Every `GeneralizedHeytingAlgebra` is canonically a `HeytingSemilattice`. -/
instance (priority := 100) instOfGeneralizedHeytingAlgebra {H : Type*}
    [GeneralizedHeytingAlgebra H] : HeytingSemilattice H where
  le_himp_iff := GeneralizedHeytingAlgebra.le_himp_iff

section Calculus

variable {H : Type*} [HeytingSemilattice H]

/-- Commuted residuation characterization of Heyting implication. -/
theorem le_himp_iff' {a b c : H} : a ≤ b ⇨ c ↔ b ⊓ a ≤ c :=
  (le_himp_iff a b c).trans <| by rw [inf_comm]

/-- Exchange symmetry for `≤` and `⇨`. -/
theorem le_himp_comm {a b c : H} : a ≤ b ⇨ c ↔ b ≤ a ⇨ c :=
  (le_himp_iff a b c).trans le_himp_iff'.symm

/-- Every element implies itself conditionally on any antecedent: `a ≤ b ⇨ a`. -/
theorem le_himp {a b : H} : a ≤ b ⇨ a :=
  (le_himp_iff a b a).mpr inf_le_left

/-- Modus ponens in meet form: `(a ⇨ b) ⊓ a ≤ b`. -/
theorem himp_inf_le {a b : H} : (a ⇨ b) ⊓ a ≤ b :=
  (le_himp_iff (a ⇨ b) a b).mp le_rfl

/-- Commuted modus ponens in meet form: `a ⊓ (a ⇨ b) ≤ b`. -/
theorem inf_himp_le {a b : H} : a ⊓ (a ⇨ b) ≤ b := by
  rw [inf_comm]
  exact himp_inf_le

/-- Meet absorption with implication: `a ⊓ (a ⇨ b) = a ⊓ b`. -/
theorem inf_himp (a b : H) : a ⊓ (a ⇨ b) = a ⊓ b :=
  le_antisymm (le_inf inf_le_left inf_himp_le)
    (le_inf (inf_le_left : a ⊓ b ≤ a) (le_trans (inf_le_right : a ⊓ b ≤ b) le_himp))

/-- Commuted meet absorption with implication: `(a ⇨ b) ⊓ a = b ⊓ a`. -/
theorem himp_inf_self (a b : H) : (a ⇨ b) ⊓ a = b ⊓ a := by
  rw [inf_comm, inf_himp, inf_comm]

/-- Self-implication equals `⊤`. -/
@[simp, grind =]
theorem himp_self (a : H) : a ⇨ a = ⊤ :=
  eq_top_iff.mpr <| (le_himp_iff ⊤ a a).mpr inf_le_right

/-- `a ⇨ b = ⊤` if and only if `a ≤ b`. -/
@[simp, grind =]
theorem himp_eq_top_iff {a b : H} : a ⇨ b = ⊤ ↔ a ≤ b := by
  rw [eq_top_iff, le_himp_iff, top_inf_eq]

/-- `⊤` is a left identity for `⇨`. -/
@[simp, grind =]
theorem top_himp (a : H) : ⊤ ⇨ a = a :=
  le_antisymm (by simpa using (le_himp_iff (⊤ ⇨ a) ⊤ a).mp le_rfl) le_himp

/-- `⊤` is a right zero for `⇨`. -/
@[simp, grind =]
theorem himp_top (a : H) : a ⇨ ⊤ = ⊤ :=
  eq_top_iff.mpr <| (le_himp_iff ⊤ a ⊤).mpr le_top

/-- Right-distributivity of `⇨` over binary meets: `(a ⇨ b) ⊓ (a ⇨ c) = a ⇨ (b ⊓ c)`. -/
theorem himp_inf_distrib (a b c : H) : (a ⇨ b) ⊓ (a ⇨ c) = a ⇨ (b ⊓ c) :=
  eq_of_forall_le_iff fun x ↦ by
    simp only [le_inf_iff, le_himp_iff]

/-- Currying law for Heyting implication: `a ⇨ (b ⇨ c) = (a ⊓ b) ⇨ c`. -/
theorem himp_himp (a b c : H) : a ⇨ (b ⇨ c) = (a ⊓ b) ⇨ c :=
  eq_of_forall_le_iff fun x ↦ by simp only [le_himp_iff, inf_assoc]

/-- Left commutativity of nested Heyting implications: `a ⇨ (b ⇨ c) = b ⇨ (a ⇨ c)`. -/
theorem himp_himp_comm (a b c : H) : a ⇨ (b ⇨ c) = b ⇨ (a ⇨ c) := by
  rw [himp_himp, inf_comm, ← himp_himp]

/-- Double-implication lower bound: `a ≤ (a ⇨ b) ⇨ b`. -/
theorem le_himp_himp_self (a b : H) : a ≤ (a ⇨ b) ⇨ b :=
  le_himp_comm.mp le_rfl

/-- Reconstruction identity: `((a ⇨ b) ⇨ b) ⊓ (a ⇨ b) = b`. -/
theorem himp_himp_inf_himp (a b : H) : ((a ⇨ b) ⇨ b) ⊓ (a ⇨ b) = b :=
  le_antisymm himp_inf_le (le_inf le_himp le_himp)

/-- Monotonicity of `⇨` in the consequent. -/
theorem himp_le_himp_left {a b c : H} (h : a ≤ b) : c ⇨ a ≤ c ⇨ b :=
  (le_himp_iff (c ⇨ a) c b).mpr (himp_inf_le.trans h)

/-- Antitonicity of `⇨` in the antecedent. -/
theorem himp_le_himp_right {a b c : H} (h : a ≤ b) : b ⇨ c ≤ a ⇨ c :=
  (le_himp_iff (b ⇨ c) a c).mpr ((inf_le_inf_left (b ⇨ c) h).trans himp_inf_le)

/-- Mixed variance of `⇨`. -/
theorem himp_le_himp {a b c d : H} (hab : a ≤ b) (hcd : c ≤ d) : b ⇨ c ≤ a ⇨ d :=
  (himp_le_himp_right hab).trans (himp_le_himp_left hcd)

/-- Idempotence of curried implication: `a ⇨ (a ⇨ b) = a ⇨ b`. -/
@[simp, grind =]
theorem himp_idem (a b : H) : a ⇨ (a ⇨ b) = a ⇨ b := by
  rw [himp_himp, inf_idem]

/-- `a ≤ a ⇨ b` if and only if `a ≤ b`. -/
@[simp, grind =]
theorem le_himp_iff_left {a b : H} : a ≤ a ⇨ b ↔ a ≤ b := by
  rw [le_himp_iff, inf_idem]

end Calculus

/-! ### Open and closed sets -/

section OpenClosedSets

variable {H : Type*} [HeytingSemilattice H]

/-- The open set of an element `a : H`, defined as the image `Set.range (a ⇨ ·)`. -/
def openSet (a : H) : Set H :=
  Set.range (a ⇨ ·)

/-- The closed set of an element `a : H`, defined as the principal upset `Set.Ici a`. -/
def closedSet (a : H) : Set H :=
  Set.Ici a

/-- The singleton `{⊤}` in `H`. -/
def topSingleton : Set H :=
  {⊤}

/-- Unfolding formula for `openSet`. -/
theorem openSet_def (a : H) : openSet a = Set.range (a ⇨ ·) := rfl

/-- Unfolding formula for `closedSet`. -/
theorem closedSet_def (a : H) : closedSet a = Set.Ici a := rfl

/-- Unfolding formula for `topSingleton`. -/
theorem topSingleton_def : (topSingleton : Set H) = {⊤} := rfl

/-- Membership in `closedSet a`. -/
@[simp, grind =]
theorem mem_closedSet_iff {a x : H} : x ∈ closedSet a ↔ a ≤ x := Iff.rfl

/-- Membership in `topSingleton`. -/
@[simp, grind =]
theorem mem_topSingleton_iff {x : H} : x ∈ (topSingleton : Set H) ↔ x = ⊤ := Iff.rfl

/-- Fixed-point characterization of `openSet a`: `x ∈ openSet a ↔ a ⇨ x = x`. -/
@[simp, grind =]
theorem mem_openSet_iff {a x : H} : x ∈ openSet a ↔ a ⇨ x = x := by
  refine ⟨?_, fun hx ↦ ⟨x, hx⟩⟩
  rintro ⟨y, rfl⟩
  exact himp_idem a y

/-- Set-builder fixed-point identity `openSet a = {x | a ⇨ x = x}`. -/
theorem openSet_eq_setOf_himp_eq (a : H) : openSet a = {x | a ⇨ x = x} :=
  Set.ext fun _ ↦ mem_openSet_iff

/-- Inclusion order on closed sets reverses the order on `H`. -/
@[simp, grind =]
theorem closedSet_subset_closedSet_iff {a b : H} : closedSet b ⊆ closedSet a ↔ a ≤ b :=
  Set.Ici_subset_Ici

/-- Inclusion order on open sets agrees with the order on `H`. -/
@[simp, grind =]
theorem openSet_subset_openSet_iff {a b : H} : openSet a ⊆ openSet b ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun hab x hx ↦ ?_⟩
  · have hmem : a ⇨ b ∈ openSet a := ⟨b, rfl⟩
    have hb : b ⇨ (a ⇨ b) = a ⇨ b := mem_openSet_iff.mp (h hmem)
    rw [himp_himp_comm, himp_self, himp_top] at hb
    exact himp_eq_top_iff.mp hb.symm
  · rw [mem_openSet_iff] at hx ⊢
    exact le_antisymm ((himp_le_himp_right hab).trans hx.le) le_himp

/-- The closed set of `⊤` is `{⊤}`. -/
@[simp, grind =]
theorem closedSet_top : closedSet (⊤ : H) = topSingleton :=
  Set.Ici_top

/-- The open set of `⊤` is `Set.univ`. -/
@[simp, grind =]
theorem openSet_top : openSet (⊤ : H) = Set.univ := by
  ext x
  simp [top_himp]

end OpenClosedSets

section OpenClosedHeytingAlgebra

variable {H : Type*} [HeytingAlgebra H]

/-- In a Heyting algebra, the closed set of `⊥` is `Set.univ`. -/
@[simp, grind =]
theorem closedSet_bot : closedSet (⊥ : H) = Set.univ :=
  Set.Ici_bot

/-- In a Heyting algebra, `closedSet (a ⊓ b)` is the pointwise meet of `closedSet a` and
`closedSet b`. -/
theorem closedSet_inf (a b : H) :
    closedSet (a ⊓ b) = Set.image2 (· ⊓ ·) (closedSet a) (closedSet b) := by
  ext z
  simp only [mem_closedSet_iff, Set.mem_image2]
  refine ⟨fun hz ↦ ⟨a ⊔ z, le_sup_left, b ⊔ z, le_sup_left, ?_⟩, ?_⟩
  · rw [← sup_inf_right, sup_eq_right.mpr hz]
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact inf_le_inf hx hy

/-- In a Heyting algebra, `closedSet (a ⊔ b)` is the intersection `closedSet a ∩ closedSet b`. -/
theorem closedSet_sup (a b : H) : closedSet (a ⊔ b) = closedSet a ∩ closedSet b :=
  Set.ext fun _ ↦ sup_le_iff

/-- In a Heyting algebra, the open set of `⊥` is `{⊤}`. -/
@[simp, grind =]
theorem openSet_bot : openSet (⊥ : H) = topSingleton := by
  ext x
  simp [_root_.bot_himp, eq_comm]

/-- In a Heyting algebra, `openSet (a ⊓ b)` is the intersection `openSet a ∩ openSet b`. -/
theorem openSet_inf (a b : H) : openSet (a ⊓ b) = openSet a ∩ openSet b := by
  ext x
  simp only [mem_openSet_iff, Set.mem_inter_iff, ← _root_.himp_himp]
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [hb, ha]⟩
  have hle : b ⇨ x ≤ x := (le_himp : b ⇨ x ≤ a ⇨ (b ⇨ x)).trans h.le
  have hb : b ⇨ x = x := le_antisymm hle le_himp
  have ha : a ⇨ x = x := by rwa [hb] at h
  exact ⟨ha, hb⟩

/-- In a Heyting algebra, `openSet (a ⊔ b)` is the pointwise meet of `openSet a` and
`openSet b`. -/
theorem openSet_sup (a b : H) :
    openSet (a ⊔ b) = Set.image2 (· ⊓ ·) (openSet a) (openSet b) := by
  ext z
  simp only [mem_openSet_iff, Set.mem_image2]
  refine ⟨fun hz ↦ ⟨a ⇨ z, himp_idem a z, b ⇨ z, himp_idem b z, ?_⟩, ?_⟩
  · rw [← sup_himp_distrib, hz]
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [sup_himp_distrib]
    refine le_antisymm ?_ (le_inf le_himp le_himp)
    calc ((a ⇨ (x ⊓ y)) ⊓ (b ⇨ (x ⊓ y)))
      _ ≤ (a ⇨ x) ⊓ (b ⇨ y) :=
          inf_le_inf (himp_le_himp_left inf_le_left) (himp_le_himp_left inf_le_right)
      _ = x ⊓ y := by rw [hx, hy]

end OpenClosedHeytingAlgebra

/-! ### Ideals of a Heyting semilattice -/

variable (H : Type*) [HeytingSemilattice H] in
/-- An *ideal* (implicative filter) of a Heyting semilattice `H` is a subset containing `⊤`,
closed under binary meets `⊓`, and closed under `x ⇨ ·` for every `x : H`. -/
structure Ideal where
  /-- The underlying subset of `H`. -/
  carrier : Set H
  /-- Every ideal contains `⊤`. -/
  top_mem' : ⊤ ∈ carrier
  /-- Every ideal is closed under binary meets. -/
  inf_mem' : ∀ a ∈ carrier, ∀ b ∈ carrier, a ⊓ b ∈ carrier
  /-- Every ideal is closed under implication on the right. -/
  himp_mem' : ∀ x : H, ∀ t ∈ carrier, x ⇨ t ∈ carrier

namespace Ideal

section Basic

variable {H : Type*} [HeytingSemilattice H]

/-- `SetLike` instance on `Ideal H`. -/
instance instSetLike : SetLike (Ideal H) H where
  coe I := I.carrier
  coe_injective I J h := by cases I; cases J; congr

/-- Partial order on `Ideal H` induced by carrier inclusion. -/
instance instPartialOrder : PartialOrder (Ideal H) :=
  PartialOrder.lift (fun I : Ideal H ↦ I.carrier) fun I J h ↦ by cases I; cases J; congr

/-- Extensionality for ideals via elementwise membership. -/
@[ext]
theorem ext {I J : Ideal H} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

/-- Membership in `I.carrier` is membership in `I`. -/
@[simp, grind =]
theorem mem_carrier {I : Ideal H} {x : H} : x ∈ I.carrier ↔ x ∈ I := Iff.rfl

/-- Every ideal contains `⊤`. -/
@[simp]
theorem top_mem (I : Ideal H) : ⊤ ∈ I := I.top_mem'

/-- Ideals are closed under binary meets. -/
theorem inf_mem {I : Ideal H} {a b : H} (ha : a ∈ I) (hb : b ∈ I) : a ⊓ b ∈ I :=
  I.inf_mem' a ha b hb

/-- Ideals are closed under `x ⇨ ·` for any `x : H`. -/
theorem himp_mem {I : Ideal H} (x : H) {t : H} (ht : t ∈ I) : x ⇨ t ∈ I :=
  I.himp_mem' x t ht

/-- Arbitrary intersection of a family of ideals. -/
instance instInfSet : InfSet (Ideal H) where
  sInf S :=
    { carrier := ⋂₀ ((↑) '' S)
      top_mem' := by
        rintro _ ⟨I, _, rfl⟩
        exact I.top_mem
      inf_mem' := fun a ha b hb ↦ by
        rintro _ ⟨I, hI, rfl⟩
        exact I.inf_mem (ha _ ⟨I, hI, rfl⟩) (hb _ ⟨I, hI, rfl⟩)
      himp_mem' := fun x t ht ↦ by
        rintro _ ⟨I, hI, rfl⟩
        exact I.himp_mem x (ht _ ⟨I, hI, rfl⟩) }

/-- Carrier of `sInf S` in `Ideal H`. -/
@[simp, grind =]
theorem coe_sInf (S : Set (Ideal H)) : ((sInf S : Ideal H) : Set H) = ⋂₀ ((↑) '' S) := rfl

/-- Membership in `sInf S` in `Ideal H`. -/
@[simp]
theorem mem_sInf {S : Set (Ideal H)} {x : H} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  change x ∈ ⋂₀ ((↑) '' S) ↔ ∀ I ∈ S, x ∈ I
  simp

/-- Complete lattice structure on `Ideal H` with `sInf` given by set intersection. -/
instance instCompleteLattice : CompleteLattice (Ideal H) where
  __ := instPartialOrder
  __ := completeLatticeOfInf (Ideal H) fun S ↦
    ⟨by intro I hI x hx; exact (mem_sInf.mp hx) I hI,
     by intro _ hL x hx; exact mem_sInf.mpr fun I hI ↦ hL hI hx⟩

/-- Carrier of `⊥` in `Ideal H`. -/
@[simp, grind =]
theorem coe_bot : ((⊥ : Ideal H) : Set H) = topSingleton := by
  ext x
  simp only [SetLike.mem_coe, mem_topSingleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (⊥ : Ideal H).top_mem⟩
  let botIdeal : Ideal H :=
    { carrier := topSingleton
      top_mem' := rfl
      inf_mem' := fun a ha b hb ↦ by
        rw [mem_topSingleton_iff] at ha hb ⊢
        simp [ha, hb]
      himp_mem' := fun y t ht ↦ by
        rw [mem_topSingleton_iff] at ht ⊢
        simp [ht, himp_top] }
  exact (bot_le : (⊥ : Ideal H) ≤ botIdeal) hx

/-- Membership in `⊥` in `Ideal H`. -/
@[simp]
theorem mem_bot_iff {x : H} : x ∈ (⊥ : Ideal H) ↔ x = ⊤ := by
  rw [← SetLike.mem_coe, coe_bot, mem_topSingleton_iff]

/-- Carrier of `⊤` in `Ideal H`. -/
@[simp, grind =]
theorem coe_top : ((⊤ : Ideal H) : Set H) = Set.univ := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
  exact (le_top : (⟨Set.univ, trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩ :
    Ideal H) ≤ ⊤) trivial

/-- Membership in `⊤` in `Ideal H`. -/
@[simp]
theorem mem_top (x : H) : x ∈ (⊤ : Ideal H) := by
  rw [← SetLike.mem_coe, coe_top]
  trivial

/-- Carrier of binary meet `I₁ ⊓ I₂` in `Ideal H`. -/
@[simp, grind =]
theorem coe_inf (I₁ I₂ : Ideal H) : ((I₁ ⊓ I₂ : Ideal H) : Set H) = (I₁ : Set H) ∩ I₂ := by
  ext x
  refine ⟨fun hx ↦ ⟨(inf_le_left : I₁ ⊓ I₂ ≤ I₁) hx, (inf_le_right : I₁ ⊓ I₂ ≤ I₂) hx⟩, ?_⟩
  rintro ⟨hx₁, hx₂⟩
  have hle : sInf ({I₁, I₂} : Set (Ideal H)) ≤ I₁ ⊓ I₂ :=
    le_inf (sInf_le (by simp)) (sInf_le (by simp))
  exact hle (mem_sInf.mpr fun I hI ↦ by
    rcases Set.mem_insert_iff.mp hI with rfl | hI'
    · exact hx₁
    · rw [Set.mem_singleton_iff.mp hI']; exact hx₂)

/-- Membership in binary meet `I₁ ⊓ I₂` in `Ideal H`. -/
@[simp]
theorem mem_inf {I₁ I₂ : Ideal H} {x : H} : x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := by
  rw [← SetLike.mem_coe, coe_inf, Set.mem_inter_iff]
  rfl

private def supAux (I₁ I₂ : Ideal H) : Ideal H where
  carrier := Set.image2 (· ⊓ ·) I₁ I₂
  top_mem' := ⟨⊤, I₁.top_mem, ⊤, I₂.top_mem, top_inf_eq ⊤⟩
  inf_mem' := by
    rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ ⊓ a₂, I₁.inf_mem ha₁ ha₂, b₁ ⊓ b₂, I₂.inf_mem hb₁ hb₂, ?_⟩
    exact inf_inf_inf_comm a₁ a₂ b₁ b₂
  himp_mem' := by
    rintro z _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨z ⇨ a, I₁.himp_mem z ha, z ⇨ b, I₂.himp_mem z hb, himp_inf_distrib z a b⟩

private lemma sup_eq_supAux (I₁ I₂ : Ideal H) : I₁ ⊔ I₂ = supAux I₁ I₂ := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · intro a ha
    exact ⟨a, ha, ⊤, I₂.top_mem, inf_top_eq a⟩
  · intro b hb
    exact ⟨⊤, I₁.top_mem, b, hb, top_inf_eq b⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (I₁ ⊔ I₂).inf_mem ((le_sup_left : I₁ ≤ I₁ ⊔ I₂) ha) ((le_sup_right : I₂ ≤ I₁ ⊔ I₂) hb)

/-- Carrier of binary join `I₁ ⊔ I₂` in `Ideal H` as pointwise meets `Set.image2 (· ⊓ ·) I₁ I₂`. -/
theorem sup_coe_eq_image2_inf (I₁ I₂ : Ideal H) :
    ((I₁ ⊔ I₂ : Ideal H) : Set H) = Set.image2 (· ⊓ ·) I₁ I₂ := by
  rw [sup_eq_supAux]
  rfl

/-- Membership in binary join `I₁ ⊔ I₂` in `Ideal H`. -/
@[simp]
theorem mem_sup_iff {I₁ I₂ : Ideal H} {x : H} :
    x ∈ I₁ ⊔ I₂ ↔ ∃ a ∈ I₁, ∃ b ∈ I₂, a ⊓ b = x := by
  rw [← SetLike.mem_coe, sup_coe_eq_image2_inf]
  rfl

/-- `Ideal H` is a distributive lattice. -/
instance instDistribLattice : DistribLattice (Ideal H) where
  le_sup_inf I₁ I₂ I₃ x hx := by
    rcases mem_inf.mp hx with ⟨hx₁₂, hx₁₃⟩
    rcases mem_sup_iff.mp hx₁₂ with ⟨a₁, ha₁, b, hb, h₁⟩
    rcases mem_sup_iff.mp hx₁₃ with ⟨a₂, ha₂, c, hc, h₂⟩
    refine mem_sup_iff.mpr ⟨a₁ ⊓ a₂, I₁.inf_mem ha₁ ha₂, a₂ ⇨ (a₁ ⇨ x), mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
    · have h1 : a₁ ⇨ x = a₁ ⇨ b := by
        rw [← h₁, ← himp_inf_distrib, himp_self, top_inf_eq]
      rw [h1]
      exact I₂.himp_mem a₂ (I₂.himp_mem a₁ hb)
    · have h2 : a₂ ⇨ x = a₂ ⇨ c := by
        rw [← h₂, ← himp_inf_distrib, himp_self, top_inf_eq]
      rw [himp_himp_comm, h2]
      exact I₃.himp_mem a₁ (I₃.himp_mem a₂ hc)
    · have hax₁ : a₁ ⊓ x = x := by
        rw [← h₁, ← inf_assoc, inf_idem]
      have hax₂ : a₂ ⊓ x = x := by
        rw [← h₂, ← inf_assoc, inf_idem]
      calc (a₁ ⊓ a₂) ⊓ (a₂ ⇨ (a₁ ⇨ x))
        _ = a₁ ⊓ (a₂ ⊓ (a₂ ⇨ (a₁ ⇨ x))) := inf_assoc a₁ a₂ _
        _ = a₁ ⊓ (a₂ ⊓ (a₁ ⇨ x)) := by rw [inf_himp]
        _ = a₂ ⊓ (a₁ ⊓ (a₁ ⇨ x)) := inf_left_comm a₁ a₂ _
        _ = a₂ ⊓ (a₁ ⊓ x) := by rw [inf_himp]
        _ = x := by rw [hax₁, hax₂]

end Basic

end Ideal

section ClosedOpenIdeals

variable {H : Type*} [HeytingSemilattice H]

/-- The closed ideal generated by `a : H`, with carrier `closedSet a = Set.Ici a`. -/
def closedIdeal (a : H) : Ideal H where
  carrier := closedSet a
  top_mem' := le_top
  inf_mem' _ hx _ hy := le_inf hx hy
  himp_mem' _ _ ht := ht.trans le_himp

/-- Carrier of `closedIdeal a`. -/
@[simp, grind =]
theorem coe_closedIdeal (a : H) : (closedIdeal a : Set H) = closedSet a := rfl

/-- Membership in `closedIdeal a`. -/
@[simp]
theorem mem_closedIdeal_iff {a x : H} : x ∈ closedIdeal a ↔ a ≤ x := Iff.rfl

/-- The open ideal generated by `a : H`, with carrier `openSet a = Set.range (a ⇨ ·)`. -/
def openIdeal (a : H) : Ideal H where
  carrier := openSet a
  top_mem' := ⟨⊤, himp_top a⟩
  inf_mem' x hx y hy := by
    rw [mem_openSet_iff] at hx hy ⊢
    rw [← himp_inf_distrib, hx, hy]
  himp_mem' x t ht := by
    rw [mem_openSet_iff] at ht ⊢
    rw [himp_himp_comm, ht]

/-- Carrier of `openIdeal a`. -/
@[simp, grind =]
theorem coe_openIdeal (a : H) : (openIdeal a : Set H) = openSet a := rfl

/-- Membership in `openIdeal a`. -/
@[simp]
theorem mem_openIdeal_iff {a x : H} : x ∈ openIdeal a ↔ a ⇨ x = x := mem_openSet_iff

/-- For every `a : H`, `closedIdeal a` and `openIdeal a` are complements in `Ideal H`. -/
theorem isCompl_closedIdeal_openIdeal (a : H) : IsCompl (closedIdeal a) (openIdeal a) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨le_antisymm ?_ bot_le, le_antisymm le_top ?_⟩
  · intro x hx
    change x ∈ closedIdeal a ⊓ openIdeal a at hx
    rcases Ideal.mem_inf.mp hx with ⟨hca, hoa⟩
    rw [mem_closedIdeal_iff] at hca
    rw [mem_openIdeal_iff] at hoa
    change x ∈ (⊥ : Ideal H)
    rw [Ideal.mem_bot_iff, ← hoa, himp_eq_top_iff.mpr hca]
  · intro x _
    refine Ideal.mem_sup_iff.mpr ⟨(a ⇨ x) ⇨ x, le_himp_himp_self a x, a ⇨ x, ?_, ?_⟩
    · rw [mem_openIdeal_iff]
      exact himp_idem a x
    · exact himp_himp_inf_himp a x

end ClosedOpenIdeals

/-! ### Continuous maps ($l$-morphisms) -/

section Continuous

/-- A map `f : H₁ → H₂` between Heyting semilattices is *continuous* (an $l$-morphism) if it
admits a left adjoint `fStar : H₂ → H₁` preserving `⊤` and binary meets `⊓`. -/
def IsContinuous {H₁ H₂ : Type*} [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    (f : H₁ → H₂) : Prop :=
  ∃ fStar : H₂ → H₁, GaloisConnection fStar f ∧
    fStar ⊤ = ⊤ ∧ ∀ a b, fStar (a ⊓ b) = fStar a ⊓ fStar b

/-- Unfolding formula for `IsContinuous`. -/
theorem isContinuous_def {H₁ H₂ : Type*} [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    (f : H₁ → H₂) :
    IsContinuous f =
      (∃ fStar : H₂ → H₁, GaloisConnection fStar f ∧
        fStar ⊤ = ⊤ ∧ ∀ a b, fStar (a ⊓ b) = fStar a ⊓ fStar b) := rfl

/-- Characterization of `IsContinuous`. -/
@[simp, grind =]
theorem isContinuous_iff {H₁ H₂ : Type*} [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {f : H₁ → H₂} :
    IsContinuous f ↔
      ∃ fStar : H₂ → H₁, GaloisConnection fStar f ∧
        fStar ⊤ = ⊤ ∧ ∀ a b, fStar (a ⊓ b) = fStar a ⊓ fStar b := Iff.rfl

/-- The identity map on a Heyting semilattice is continuous. -/
theorem isContinuous_id {H : Type*} [HeytingSemilattice H] : IsContinuous (id : H → H) :=
  ⟨id, GaloisConnection.id, rfl, fun _ _ ↦ rfl⟩

/-- Composition of continuous maps between Heyting semilattices is continuous. -/
theorem IsContinuous.comp {H₁ H₂ H₃ : Type*} [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    [HeytingSemilattice H₃] {g : H₂ → H₃} {f : H₁ → H₂} (hg : IsContinuous g)
    (hf : IsContinuous f) : IsContinuous (g ∘ f) := by
  rcases hg with ⟨gStar, hgc_g, htop_g, hinf_g⟩
  rcases hf with ⟨fStar, hgc_f, htop_f, hinf_f⟩
  refine ⟨fStar ∘ gStar, hgc_g.compose hgc_f, ?_, fun a b ↦ ?_⟩
  · simp [htop_g, htop_f]
  · simp [hinf_g, hinf_f]

/-- Every continuous map preserves `⊤`. -/
theorem IsContinuous.map_top {H₁ H₂ : Type*} [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {f : H₁ → H₂} (hf : IsContinuous f) : f ⊤ = ⊤ := by
  rcases hf with ⟨_, hgc, _, _⟩
  exact hgc.u_top

/-- Every continuous map preserves binary meets. -/
theorem IsContinuous.map_inf {H₁ H₂ : Type*} [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {f : H₁ → H₂} (hf : IsContinuous f) (a b : H₁) : f (a ⊓ b) = f a ⊓ f b := by
  rcases hf with ⟨_, hgc, _, _⟩
  exact hgc.u_inf

/-- Every continuous map is monotone. -/
theorem IsContinuous.monotone {H₁ H₂ : Type*} [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    {f : H₁ → H₂} (hf : IsContinuous f) : Monotone f := by
  rcases hf with ⟨_, hgc, _, _⟩
  exact hgc.monotone_u

/-- A map `f : H₁ → H₂` between Heyting semilattices is continuous if and only if it reflects `⊤`
(`f a = ⊤ → a = ⊤`) and admits a left adjoint `fStar` satisfying the Frobenius reciprocity law
`f (fStar b ⇨ a) = b ⇨ f a`. -/
theorem isContinuous_iff_frobenius {H₁ H₂ : Type*} [HeytingSemilattice H₁] [HeytingSemilattice H₂]
    (f : H₁ → H₂) :
    IsContinuous f ↔
      (∀ a, f a = ⊤ → a = ⊤) ∧
        ∃ fStar : H₂ → H₁, GaloisConnection fStar f ∧
          ∀ (a : H₁) (b : H₂), f (fStar b ⇨ a) = b ⇨ f a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨fStar, hgc, htop, hinf⟩
    refine ⟨fun a ha ↦ eq_top_iff.mpr ?_, fStar, hgc, fun a b ↦ eq_of_forall_le_iff fun c ↦ ?_⟩
    · calc (⊤ : H₁) = fStar ⊤ := htop.symm
        _ = fStar (f a) := by rw [ha]
        _ ≤ a := hgc.l_u_le a
    · rw [← hgc c (fStar b ⇨ a), le_himp_iff, ← hinf c b, hgc (c ⊓ b) a, ← le_himp_iff]
  · rintro ⟨hker, fStar, hgc, hfrob⟩
    refine ⟨fStar, hgc, hker (fStar ⊤) (eq_top_iff.mpr (hgc.le_u_l ⊤)), fun x y ↦ ?_⟩
    refine le_antisymm (le_inf (hgc.monotone_l inf_le_left) (hgc.monotone_l inf_le_right)) ?_
    rw [← le_himp_iff, hgc x _, hfrob (fStar (x ⊓ y)) y, le_himp_iff]
    exact hgc.le_u_l (x ⊓ y)

end Continuous

/-! ### Nuclear ranges -/

section NuclearRanges

variable {H : Type*} [HeytingSemilattice H]

/-- A subset `N : Set H` of a Heyting semilattice is a *nuclear range* if `N = Set.range ν` for
some nucleus `ν : Nucleus H`. -/
def IsNuclearRange (N : Set H) : Prop :=
  ∃ ν : Nucleus H, Set.range ν = N

/-- Unfolding formula for `IsNuclearRange`. -/
theorem isNuclearRange_def (N : Set H) :
    IsNuclearRange N = (∃ ν : Nucleus H, Set.range ν = N) := rfl

/-- Characterization of `IsNuclearRange`. -/
@[simp, grind =]
theorem isNuclearRange_iff {N : Set H} :
    IsNuclearRange N ↔ ∃ ν : Nucleus H, Set.range ν = N := Iff.rfl

/-- A nucleus `ν` satisfies `ν (a ⇨ b) ≤ a ⇨ ν b`. -/
theorem Nucleus.map_himp_le (ν : Nucleus H) (a b : H) : ν (a ⇨ b) ≤ a ⇨ ν b := by
  rw [le_himp_iff]
  calc ν (a ⇨ b) ⊓ a
    _ ≤ ν (a ⇨ b) ⊓ ν a := inf_le_inf_left _ ν.le_apply
    _ = ν ((a ⇨ b) ⊓ a) := (ν.map_inf (x := a ⇨ b) (y := a)).symm
    _ ≤ ν b := ν.monotone himp_inf_le

/-- A nucleus `ν` satisfies `a ⇨ ν b = ν a ⇨ ν b`. -/
theorem Nucleus.himp_apply_left (ν : Nucleus H) (a b : H) : a ⇨ ν b = ν a ⇨ ν b := by
  refine le_antisymm ?_ (himp_le_himp_right ν.le_apply)
  rw [le_himp_iff]
  calc (a ⇨ ν b) ⊓ ν a
    _ ≤ ν (a ⇨ ν b) ⊓ ν a := inf_le_inf_right _ ν.le_apply
    _ = ν ((a ⇨ ν b) ⊓ a) := (ν.map_inf (x := a ⇨ ν b) (y := a)).symm
    _ ≤ ν (ν b) := ν.monotone himp_inf_le
    _ = ν b := ν.idempotent b

/-- A nucleus `ν` fixes `a ⇨ ν b`: `ν (a ⇨ ν b) = a ⇨ ν b`. -/
@[simp, grind =]
theorem Nucleus.map_himp_right (ν : Nucleus H) (a b : H) : ν (a ⇨ ν b) = a ⇨ ν b :=
  le_antisymm ((Nucleus.map_himp_le ν a (ν b)).trans_eq (by rw [ν.idempotent])) ν.le_apply

/-- The open nucleus `x ↦ a ⇨ x` on a Heyting semilattice `H`. -/
def openNucleus (a : H) : Nucleus H where
  toFun x := a ⇨ x
  map_inf' x y := (himp_inf_distrib a x y).symm
  idempotent' x := by rw [himp_himp, inf_idem]
  le_apply' _ := le_himp

/-- Unfolding formula for `openNucleus`. -/
theorem openNucleus_def (a : H) : ⇑(openNucleus a) = fun x ↦ a ⇨ x := rfl

/-- Application formula for `openNucleus`. -/
@[simp, grind =]
theorem openNucleus_apply (a x : H) : openNucleus a x = a ⇨ x := rfl

/-- The range of `openNucleus a` is `openSet a`. -/
@[simp, grind =]
theorem range_openNucleus (a : H) : Set.range (openNucleus a) = openSet a := rfl

/-- Every open set `openSet a` is a nuclear range. -/
theorem isNuclearRange_openSet (a : H) : IsNuclearRange (openSet a) :=
  ⟨openNucleus a, range_openNucleus a⟩

/-- Every closed set `closedSet a` is a nuclear range if and only if `H` admits a compatible
generalized Heyting algebra structure (i.e. binary joins compatible with the order on `H`). -/
theorem forall_isNuclearRange_closedSet_iff_exists_generalizedHeytingAlgebra :
    (∀ a : H, IsNuclearRange (closedSet a)) ↔
      ∃ gha : GeneralizedHeytingAlgebra H,
        gha.toPartialOrder = (inferInstance : PartialOrder H) := by
  refine ⟨fun h ↦ ?_, fun ⟨gha, hpo⟩ a ↦ ?_⟩
  · choose ν hν using h
    refine ⟨{
      sup := fun a b ↦ ν a b
      le_sup_left := fun a b ↦ by
        have hmem : ν a b ∈ closedSet a := hν a ▸ ⟨b, rfl⟩
        exact hmem
      le_sup_right := fun a b ↦ (ν a).le_apply
      sup_le := fun a b c hac hbc ↦ by
        have hmem : c ∈ Set.range (ν a) := (hν a).symm ▸ hac
        rcases hmem with ⟨d, rfl⟩
        calc ν a b ≤ ν a (ν a d) := (ν a).monotone hbc
          _ = ν a d := (ν a).idempotent d
      le_himp_iff := HeytingSemilattice.le_himp_iff }, rfl⟩
  · have hle : ∀ x y : H, @LE.le H gha.toLE x y ↔ x ≤ y := fun x y ↦ by
      change @LE.le H gha.toPartialOrder.toLE x y ↔
        @LE.le H (inferInstance : PartialOrder H).toLE x y
      rw [hpo]
    have hinf_eq : ∀ x y : H, @Min.min H gha.toSemilatticeInf.toMin x y = x ⊓ y := fun x y ↦ by
      refine le_antisymm ?_ ?_
      · exact le_inf ((hle _ _).mp (@inf_le_left H gha.toSemilatticeInf x y))
          ((hle _ _).mp (@inf_le_right H gha.toSemilatticeInf x y))
      · rw [← hle]
        exact @le_inf H gha.toSemilatticeInf (x ⊓ y) x y
          ((hle _ _).mpr inf_le_left) ((hle _ _).mpr inf_le_right)
    refine ⟨{
      toFun := fun x ↦ @Max.max H gha.toSemilatticeSup.toMax a x
      map_inf' := fun x y ↦ by
        rw [← hinf_eq, ← hinf_eq]
        exact @sup_inf_left H gha.toDistribLattice a x y
      idempotent' := fun x ↦ by
        rw [← @sup_assoc H gha.toSemilatticeSup, @sup_idem H gha.toSemilatticeSup]
      le_apply' := fun x ↦ (hle _ _).mp (@le_sup_right H gha.toSemilatticeSup a x) }, ?_⟩
    ext x
    simp only [Set.mem_range, Nucleus.coe_mk, InfHom.coe_mk, mem_closedSet_iff]
    refine ⟨?_, fun hax ↦ ⟨x, (@sup_eq_right H gha.toSemilatticeSup a x).mpr ((hle _ _).mpr hax)⟩⟩
    rintro ⟨y, rfl⟩
    exact (hle _ _).mp (@le_sup_left H gha.toSemilatticeSup a y)

/-- If every closed set in `H` is a nuclear range, then `H` admits a generalized Heyting algebra
structure. -/
theorem forall_isNuclearRange_closedSet_nonempty_generalizedHeytingAlgebra
    (h : ∀ a : H, IsNuclearRange (closedSet a)) : Nonempty (GeneralizedHeytingAlgebra H) :=
  let ⟨gha, _⟩ := forall_isNuclearRange_closedSet_iff_exists_generalizedHeytingAlgebra.mp h
  ⟨gha⟩

/-- Continuous maps between Heyting semilattices preserve nuclear ranges under direct image. -/
theorem IsContinuous.image_isNuclearRange {H₁ H₂ : Type*} [HeytingSemilattice H₁]
    [HeytingSemilattice H₂] {f : H₁ → H₂} (hf : IsContinuous f) {N : Set H₁}
    (hN : IsNuclearRange N) : IsNuclearRange (f '' N) := by
  rcases hf with ⟨fStar, hgc, _, hinf⟩
  rcases hN with ⟨ν, rfl⟩
  let μ : Nucleus H₂ :=
    { toFun := fun y ↦ f (ν (fStar y))
      map_inf' := fun x y ↦ by
        rw [hinf, ν.map_inf, hgc.u_inf]
      idempotent' := fun y ↦
        hgc.monotone_u ((ν.monotone (hgc.l_u_le (ν (fStar y)))).trans_eq (ν.idempotent (fStar y)))
      le_apply' := fun y ↦ (hgc.le_u_l y).trans (hgc.monotone_u ν.le_apply) }
  refine ⟨μ, ?_⟩
  ext z
  simp only [Set.mem_range, Nucleus.coe_mk, InfHom.coe_mk, Set.mem_image, μ]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨ν (fStar y), ⟨fStar y, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨f (ν x), le_antisymm ?_ ((hgc.le_u_l _).trans (hgc.monotone_u ν.le_apply))⟩
    exact hgc.monotone_u ((ν.monotone (hgc.l_u_le (ν x))).trans_eq (ν.idempotent x))

/-- Every nuclear range `Set.range ν` equals the intersection of all pointwise meet-products
`Set.image2 (· ⊓ ·) (closedSet a) (openSet b)` over pairs `(a, b)` with `ν a = ν b`. -/
theorem Nucleus.range_eq_sInter (ν : Nucleus H) :
    Set.range ν =
      ⋂₀ {S : Set H | ∃ a b, ν a = ν b ∧ S = Set.image2 (· ⊓ ·) (closedSet a) (openSet b)} := by
  ext x
  simp only [Set.mem_range, Set.mem_sInter]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩ _ ⟨a, b, hab, rfl⟩
    refine ⟨(b ⇨ ν y) ⇨ ν y, ?_, b ⇨ ν y, ⟨ν y, rfl⟩, himp_himp_inf_himp b (ν y)⟩
    rw [mem_closedSet_iff, le_himp_iff]
    calc a ⊓ (b ⇨ ν y)
      _ ≤ ν a ⊓ (b ⇨ ν y) := inf_le_inf_right _ ν.le_apply
      _ = ν b ⊓ (b ⇨ ν y) := by rw [hab]
      _ = ν b ⊓ (ν b ⇨ ν y) := by rw [Nucleus.himp_apply_left]
      _ ≤ ν y := inf_himp_le
  · intro h
    have hmem : x ∈ Set.image2 (· ⊓ ·) (closedSet (ν x)) (openSet x) :=
      h _ ⟨ν x, x, ν.idempotent x, rfl⟩
    rcases hmem with ⟨u, hu, v, hv, rfl⟩
    rw [mem_closedSet_iff] at hu
    rw [mem_openSet_iff] at hv
    have hv_top : v = ⊤ := by
      rw [← hv, himp_eq_top_iff]
      exact inf_le_right
    dsimp only at hu ⊢
    rw [hv_top, inf_top_eq] at hu ⊢
    exact ⟨u, le_antisymm hu ν.le_apply⟩

/-! ### Concrete witnesses -/

/-- `Bool` is a `HeytingSemilattice` via its canonical `HeytingAlgebra` structure. -/
example : HeytingSemilattice Bool := inferInstance

/-- In `Bool`, `closedIdeal false` and `openIdeal false` are complementary ideals. -/
theorem isCompl_closedIdeal_openIdeal_bool_false :
    IsCompl (closedIdeal false) (openIdeal false) :=
  isCompl_closedIdeal_openIdeal false

/-- In `Bool`, `openSet false` is a nuclear range equal to `{true}`. -/
theorem isNuclearRange_openSet_bool_false : IsNuclearRange (openSet false) :=
  isNuclearRange_openSet false

end NuclearRanges

end HeytingSemilattice
