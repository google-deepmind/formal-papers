module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Sublattice

import Mathlib.Algebra.Order.Group.Lattice
import Mathlib.Basic.Real.Basic

/-!
# Truncation Homomorphisms and Infinitely Distributive Lattices

This module develops two foundational pieces of lattice-theoretic infrastructure:

1. **Interval truncation maps and distributivity (`PaperLib.Order.clipBotSup`,
   `PaperLib.Order.clipTopInf`)**: the maps $f_{s,t}(x) = (x \sqcap t) \sqcup s$ and
   $g_{s,t}(x) = (x \sqcup s) \sqcap t$ on a lattice $L$, the characterization of distributivity
   via $f_{s,t}$ and $g_{s,t}$ being lattice homomorphisms, and the canonical normalization
   identities $f_{s,t} = f_{s, s \sqcup t} = g_{s, s \sqcup t}$ and
   $g_{s,t} = g_{s \sqcap t, t} = f_{s \sqcap t, t}$ in distributive lattices.
2. **Infinite distributivity (`PaperLib.Order.IsMeetInfiniteDistrib`,
   `PaperLib.Order.IsJoinInfiniteDistrib`, `PaperLib.Order.IsInfiniteDistrib`)**: the
   meet-infinite and join-infinite distributive laws for arbitrary existing infima and suprema in
   a lattice $L$, together with duality on $L^{\mathrm{op}}$, derived finite distributivity,
   canonical instances for frames, coframes, complete distributive lattices, linear orders, and
   commutative lattice-ordered groups, and separating witnesses.

## Main definitions

- `PaperLib.Order.clipBotSup`, `PaperLib.Order.clipTopInf`: lower-then-upper and upper-then-lower
  interval truncation maps on a lattice.
- `PaperLib.Order.clipBotSupHom`, `PaperLib.Order.clipTopInfHom`: bundled lattice homomorphisms
  on distributive lattices.
- `PaperLib.Order.IsMeetInfiniteDistrib`, `PaperLib.Order.IsJoinInfiniteDistrib`,
  `PaperLib.Order.IsInfiniteDistrib`: meet-infinite, join-infinite, and two-sided infinite
  distributivity typeclasses for arbitrary existing infima and suprema.
- `PaperLib.Order.BoolProdWithTopNatExc`: concrete distributive sublattice of
  `Bool × WithTop ℕ` separating distributivity from join-infinite distributivity.

## Main results

- `PaperLib.Order.isDistrib_iff_forall_clipBotSup_hom`,
  `PaperLib.Order.isDistrib_iff_forall_clipTopInf_hom`: characterization of distributivity via
  interval truncation homomorphisms.
- `PaperLib.Order.clipBotSup_eq_clipBotSup_sup_right`,
  `PaperLib.Order.clipBotSup_eq_clipTopInf_sup_right`,
  `PaperLib.Order.clipTopInf_eq_clipTopInf_inf_left`,
  `PaperLib.Order.clipTopInf_eq_clipBotSup_inf_left`: normalization identities for truncation maps
  in distributive lattices.
- `PaperLib.Order.IsInfiniteDistrib.toDistribLattice`,
  `PaperLib.Order.IsInfiniteDistrib.of_linearOrder`,
  `PaperLib.Order.IsInfiniteDistrib.of_orderedAddCommGroup`: derived distributivity and canonical
  infinitely distributive instances.
- `PaperLib.Order.not_isJoinInfiniteDistrib_boolProdWithTopNatExc`,
  `PaperLib.Order.not_isInfiniteDistrib_boolProdWithTopNatExc`: separating witnesses.

## References

- K. Abela and E. Chetcuti, *Unbounded order convergence on infinitely distributive lattices*,
  Positivity (2025), `doi:10.1007/s11117-025-01136-w`.
- G. Birkhoff, *Lattice Theory*, American Mathematical Society Colloquium Publications, Vol. 25,
  1940.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`.
- G. Grätzer, *Lattice Theory: Foundation*, Birkhäuser Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`.
-/

public section

namespace PaperLib.Order

section TruncationMaps

variable {L : Type*} [Lattice L]

/-- Lower-then-upper lattice truncation map $f_{s,t}(x) = (x \sqcap t) \sqcup s$. -/
@[expose] def clipBotSup (s t x : L) : L := (x ⊓ t) ⊔ s

/-- Upper-then-lower lattice truncation map $g_{s,t}(x) = (x \sqcup s) \sqcap t$. -/
@[expose] def clipTopInf (s t x : L) : L := (x ⊔ s) ⊓ t

/-- Evaluation of `PaperLib.Order.clipBotSup`. -/
@[grind =]
lemma clipBotSup_apply (s t x : L) : clipBotSup s t x = (x ⊓ t) ⊔ s := rfl

/-- Evaluation of `PaperLib.Order.clipTopInf`. -/
@[grind =]
lemma clipTopInf_apply (s t x : L) : clipTopInf s t x = (x ⊔ s) ⊓ t := rfl

/-- Monotonicity of `PaperLib.Order.clipBotSup s t`. -/
lemma clipBotSup_monotone (s t : L) : Monotone (clipBotSup s t) :=
  fun _ _ h ↦ sup_le_sup_right (inf_le_inf_right t h) s

/-- Monotonicity of `PaperLib.Order.clipTopInf s t`. -/
lemma clipTopInf_monotone (s t : L) : Monotone (clipTopInf s t) :=
  fun _ _ h ↦ inf_le_inf_right t (sup_le_sup_right h s)

/-- `PaperLib.Order.clipBotSup s t` acts as the identity on `[s, t]`. -/
lemma clipBotSup_of_mem_Icc {s t x : L} (hx : x ∈ Set.Icc s t) : clipBotSup s t x = x := by
  rw [clipBotSup_apply, inf_eq_left.mpr hx.2, sup_eq_left.mpr hx.1]

/-- `PaperLib.Order.clipTopInf s t` acts as the identity on `[s, t]`. -/
lemma clipTopInf_of_mem_Icc {s t x : L} (hx : x ∈ Set.Icc s t) : clipTopInf s t x = x := by
  rw [clipTopInf_apply, sup_eq_left.mpr hx.1, inf_eq_left.mpr hx.2]

/-- When `s ≤ t`, `PaperLib.Order.clipBotSup s t` maps every element into `[s, t]`. -/
lemma clipBotSup_mem_Icc {s t : L} (hst : s ≤ t) (x : L) : clipBotSup s t x ∈ Set.Icc s t :=
  ⟨le_sup_right, sup_le inf_le_right hst⟩

/-- When `s ≤ t`, `PaperLib.Order.clipTopInf s t` maps every element into `[s, t]`. -/
lemma clipTopInf_mem_Icc {s t : L} (hst : s ≤ t) (x : L) : clipTopInf s t x ∈ Set.Icc s t :=
  ⟨le_inf le_sup_right hst, inf_le_right⟩

/-- Duality between `PaperLib.Order.clipBotSup` and `PaperLib.Order.clipTopInf` under
`OrderDual`. -/
@[simp]
lemma toDual_clipBotSup (s t x : L) :
    OrderDual.toDual (clipBotSup s t x) =
      clipTopInf (OrderDual.toDual t) (OrderDual.toDual s) (OrderDual.toDual x) := by
  simp only [clipBotSup_apply, clipTopInf_apply, toDual_sup, toDual_inf]

/-- Duality between `PaperLib.Order.clipTopInf` and `PaperLib.Order.clipBotSup` under
`OrderDual`. -/
@[simp]
lemma toDual_clipTopInf (s t x : L) :
    OrderDual.toDual (clipTopInf s t x) =
      clipBotSup (OrderDual.toDual t) (OrderDual.toDual s) (OrderDual.toDual x) := by
  simp only [clipTopInf_apply, clipBotSup_apply, toDual_inf, toDual_sup]

/-- Dual distributivity derived from `a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem sup_inf_of_inf_sup {M : Type*} [Lattice M]
    (hdist : ∀ a b c : M, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) (u v w : M) :
    u ⊔ (v ⊓ w) = (u ⊔ v) ⊓ (u ⊔ w) := by
  calc u ⊔ (v ⊓ w) = (u ⊔ (u ⊓ w)) ⊔ (v ⊓ w) := by rw [sup_inf_self]
    _ = (u ⊔ (w ⊓ u)) ⊔ (w ⊓ v) := by rw [inf_comm u w, inf_comm v w]
    _ = u ⊔ (w ⊓ (u ⊔ v)) := by rw [sup_assoc, ← hdist w u v]
    _ = (u ⊓ (u ⊔ v)) ⊔ ((u ⊔ v) ⊓ w) := by rw [inf_sup_self, inf_comm w (u ⊔ v)]
    _ = ((u ⊔ v) ⊓ u) ⊔ ((u ⊔ v) ⊓ w) := by rw [inf_comm u (u ⊔ v)]
    _ = (u ⊔ v) ⊓ (u ⊔ w) := (hdist (u ⊔ v) u w).symm

/-- A lattice `L` is distributive if and only if every `PaperLib.Order.clipBotSup s t` preserves
binary joins and meets. -/
theorem isDistrib_iff_forall_clipBotSup_hom :
    (∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ↔
      ∀ s t : L, (∀ x y : L, clipBotSup s t (x ⊔ y) = clipBotSup s t x ⊔ clipBotSup s t y) ∧
        (∀ x y : L, clipBotSup s t (x ⊓ y) = clipBotSup s t x ⊓ clipBotSup s t y) := by
  refine ⟨fun hdist s t ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩, fun h a b c ↦ ?_⟩
  · have hsup : (x ⊔ y) ⊓ t = (x ⊓ t) ⊔ (y ⊓ t) := by
      rw [inf_comm, hdist t x y, inf_comm t x, inf_comm t y]
    simp only [clipBotSup_apply, hsup]
    exact le_antisymm
      (sup_le (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_left))
        (le_sup_of_le_left le_sup_right))
      (sup_le (sup_le (le_sup_of_le_left le_sup_left) le_sup_right)
        (sup_le (le_sup_of_le_left le_sup_right) le_sup_right))
  · have hdual := sup_inf_of_inf_sup hdist
    have hinf_t : (x ⊓ y) ⊓ t = (x ⊓ t) ⊓ (y ⊓ t) :=
      le_antisymm
        (le_inf (le_inf (inf_le_of_left_le inf_le_left) inf_le_right)
          (le_inf (inf_le_of_left_le inf_le_right) inf_le_right))
        (le_inf (le_inf (inf_le_of_left_le inf_le_left) (inf_le_of_right_le inf_le_left))
          (inf_le_of_left_le inf_le_right))
    simp only [clipBotSup_apply, hinf_t]
    rw [sup_comm ((x ⊓ t) ⊓ (y ⊓ t)) s, hdual s (x ⊓ t) (y ⊓ t), sup_comm s (x ⊓ t),
      sup_comm s (y ⊓ t)]
  · have h1 := (h (b ⊓ a) a).1 b c
    simp only [clipBotSup_apply] at h1
    have hbc : (b ⊔ c) ⊓ a = ((b ⊔ c) ⊓ a) ⊔ (b ⊓ a) :=
      (sup_eq_left.mpr (inf_le_inf_right a le_sup_left)).symm
    have hid : ((b ⊓ a) ⊔ (b ⊓ a)) ⊔ ((c ⊓ a) ⊔ (b ⊓ a)) = (b ⊓ a) ⊔ (c ⊓ a) :=
      le_antisymm
        (sup_le (sup_le le_sup_left le_sup_left) (sup_le le_sup_right le_sup_left))
        (sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_left))
    calc a ⊓ (b ⊔ c) = (b ⊔ c) ⊓ a := inf_comm _ _
      _ = ((b ⊔ c) ⊓ a) ⊔ (b ⊓ a) := hbc
      _ = ((b ⊓ a) ⊔ (b ⊓ a)) ⊔ ((c ⊓ a) ⊔ (b ⊓ a)) := by
          simpa only [sup_idem] using h1
      _ = (b ⊓ a) ⊔ (c ⊓ a) := hid
      _ = (a ⊓ b) ⊔ (a ⊓ c) := by rw [inf_comm b a, inf_comm c a]

/-- A lattice `L` is distributive if and only if every `PaperLib.Order.clipTopInf s t` preserves
binary joins and meets. -/
theorem isDistrib_iff_forall_clipTopInf_hom :
    (∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ↔
      ∀ s t : L, (∀ x y : L, clipTopInf s t (x ⊔ y) = clipTopInf s t x ⊔ clipTopInf s t y) ∧
        (∀ x y : L, clipTopInf s t (x ⊓ y) = clipTopInf s t x ⊓ clipTopInf s t y) := by
  have hdual_dist :
      (∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ↔
        ∀ a b c : Lᵒᵈ, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
    refine ⟨fun h a b c ↦ ?_, fun h a b c ↦ ?_⟩
    · exact congrArg OrderDual.toDual
        (sup_inf_of_inf_sup h (OrderDual.ofDual a) (OrderDual.ofDual b) (OrderDual.ofDual c))
    · have h' : ∀ u v w : L, u ⊔ (v ⊓ w) = (u ⊔ v) ⊓ (u ⊔ w) := fun u v w ↦
        congrArg OrderDual.ofDual (h (OrderDual.toDual u) (OrderDual.toDual v) (OrderDual.toDual w))
      calc a ⊓ (b ⊔ c) = (a ⊓ (a ⊔ c)) ⊓ (b ⊔ c) := by rw [inf_sup_self]
        _ = (a ⊓ (c ⊔ a)) ⊓ (c ⊔ b) := by rw [sup_comm a c, sup_comm b c]
        _ = a ⊓ (c ⊔ (a ⊓ b)) := by rw [inf_assoc, ← h' c a b]
        _ = (a ⊔ (a ⊓ b)) ⊓ ((a ⊓ b) ⊔ c) := by rw [sup_inf_self, sup_comm c (a ⊓ b)]
        _ = ((a ⊓ b) ⊔ a) ⊓ ((a ⊓ b) ⊔ c) := by rw [sup_comm a (a ⊓ b)]
        _ = (a ⊓ b) ⊔ (a ⊓ c) := (h' (a ⊓ b) a c).symm
  rw [hdual_dist, isDistrib_iff_forall_clipBotSup_hom]
  constructor
  · intro H s t
    obtain ⟨hs, hi⟩ := H (OrderDual.toDual t) (OrderDual.toDual s)
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h0 := congrArg OrderDual.ofDual (hi (OrderDual.toDual x) (OrderDual.toDual y))
      change clipTopInf s t (x ⊔ y) = clipTopInf s t x ⊔ clipTopInf s t y
      exact h0
    · have h0 := congrArg OrderDual.ofDual (hs (OrderDual.toDual x) (OrderDual.toDual y))
      change clipTopInf s t (x ⊓ y) = clipTopInf s t x ⊓ clipTopInf s t y
      exact h0
  · intro H s t
    obtain ⟨hs, hi⟩ := H (OrderDual.ofDual t) (OrderDual.ofDual s)
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have h0 := congrArg OrderDual.toDual (hi (OrderDual.ofDual x) (OrderDual.ofDual y))
      change clipBotSup s t (x ⊔ y) = clipBotSup s t x ⊔ clipBotSup s t y
      exact h0
    · have h0 := congrArg OrderDual.toDual (hs (OrderDual.ofDual x) (OrderDual.ofDual y))
      change clipBotSup s t (x ⊓ y) = clipBotSup s t x ⊓ clipBotSup s t y
      exact h0

section DistribLattice

variable {D : Type*} [DistribLattice D]

/-- Bundled lattice homomorphism $x \mapsto (x \sqcap t) \sqcup s$ on a distributive lattice. -/
@[expose] def clipBotSupHom (s t : D) : LatticeHom D D where
  toFun := clipBotSup s t
  map_sup' :=
    (isDistrib_iff_forall_clipBotSup_hom.mp (fun a b c ↦ inf_sup_left a b c) s t).1
  map_inf' :=
    (isDistrib_iff_forall_clipBotSup_hom.mp (fun a b c ↦ inf_sup_left a b c) s t).2

/-- Bundled lattice homomorphism $x \mapsto (x \sqcup s) \sqcap t$ on a distributive lattice. -/
@[expose] def clipTopInfHom (s t : D) : LatticeHom D D where
  toFun := clipTopInf s t
  map_sup' :=
    (isDistrib_iff_forall_clipTopInf_hom.mp (fun a b c ↦ inf_sup_left a b c) s t).1
  map_inf' :=
    (isDistrib_iff_forall_clipTopInf_hom.mp (fun a b c ↦ inf_sup_left a b c) s t).2

/-- Evaluation of `PaperLib.Order.clipBotSupHom`. -/
@[simp, grind =]
lemma clipBotSupHom_apply (s t x : D) : clipBotSupHom s t x = clipBotSup s t x := rfl

/-- Evaluation of `PaperLib.Order.clipTopInfHom`. -/
@[simp, grind =]
lemma clipTopInfHom_apply (s t x : D) : clipTopInfHom s t x = clipTopInf s t x := rfl

/-- In a distributive lattice, $f_{s,t} = f_{s, s \sqcup t}$. -/
lemma clipBotSup_eq_clipBotSup_sup_right (s t x : D) :
    clipBotSup s t x = clipBotSup s (s ⊔ t) x := by
  simp only [clipBotSup_apply]
  refine le_antisymm (sup_le (le_sup_of_le_left (inf_le_inf_left x le_sup_right)) le_sup_right) ?_
  rw [inf_sup_left]
  exact sup_le (sup_le (le_sup_of_le_right inf_le_right) le_sup_left) le_sup_right

/-- In a distributive lattice, $f_{s,t} = g_{s, s \sqcup t}$. -/
lemma clipBotSup_eq_clipTopInf_sup_right (s t x : D) :
    clipBotSup s t x = clipTopInf s (s ⊔ t) x := by
  simp only [clipBotSup_apply, clipTopInf_apply]
  calc (x ⊓ t) ⊔ s = (s ⊔ x) ⊓ (s ⊔ t) := by
        rw [sup_comm (x ⊓ t) s, sup_inf_left]
    _ = (x ⊔ s) ⊓ (s ⊔ t) := by rw [sup_comm s x]

/-- In a distributive lattice, $g_{s,t} = g_{s \sqcap t, t}$. -/
lemma clipTopInf_eq_clipTopInf_inf_left (s t x : D) :
    clipTopInf s t x = clipTopInf (s ⊓ t) t x := by
  simp only [clipTopInf_apply]
  calc (x ⊔ s) ⊓ t = (x ⊓ t) ⊔ (s ⊓ t) := inf_sup_right x s t
    _ = ((x ⊔ (s ⊓ t)) ⊓ t) := by
        rw [inf_sup_right, inf_of_le_left (inf_le_right : s ⊓ t ≤ t)]

/-- In a distributive lattice, $g_{s,t} = f_{s \sqcap t, t}$. -/
lemma clipTopInf_eq_clipBotSup_inf_left (s t x : D) :
    clipTopInf s t x = clipBotSup (s ⊓ t) t x := by
  simp only [clipTopInf_apply, clipBotSup_apply]
  exact inf_sup_right x s t

end DistribLattice

end TruncationMaps

/-! ### Infinite Distributivity Classes -/

section Classes

/-- A lattice satisfies the *meet-infinite distributive law* if binary join distributes over all
existing arbitrary infima: whenever `IsGLB S a`, `IsGLB ((x ⊔ ·) '' S) (x ⊔ a)`. -/
class IsMeetInfiniteDistrib (L : Type*) [Lattice L] : Prop where
  isGLB_sup_image (x : L) {S : Set L} {a : L} : IsGLB S a → IsGLB ((x ⊔ ·) '' S) (x ⊔ a)

/-- A lattice satisfies the *join-infinite distributive law* if binary meet distributes over all
existing arbitrary suprema: whenever `IsLUB S a`, `IsLUB ((x ⊓ ·) '' S) (x ⊓ a)`. -/
class IsJoinInfiniteDistrib (L : Type*) [Lattice L] : Prop where
  isLUB_inf_image (x : L) {S : Set L} {a : L} : IsLUB S a → IsLUB ((x ⊓ ·) '' S) (x ⊓ a)

/-- A lattice is *infinitely distributive* if it satisfies both the meet-infinite and
join-infinite distributive laws. -/
class IsInfiniteDistrib (L : Type*) [Lattice L] : Prop extends
    IsMeetInfiniteDistrib L, IsJoinInfiniteDistrib L

section BasicAPI

variable {L : Type*} [Lattice L]

/-- Definitional characterization of `PaperLib.Order.IsMeetInfiniteDistrib`. -/
lemma isMeetInfiniteDistrib_iff :
    IsMeetInfiniteDistrib L ↔
      ∀ (x : L) (S : Set L) (a : L), IsGLB S a → IsGLB ((x ⊔ ·) '' S) (x ⊔ a) :=
  ⟨fun h x _ _ hS ↦ h.isGLB_sup_image x hS, fun h ↦ ⟨fun x _ _ hS ↦ h x _ _ hS⟩⟩

/-- Definitional characterization of `PaperLib.Order.IsJoinInfiniteDistrib`. -/
lemma isJoinInfiniteDistrib_iff :
    IsJoinInfiniteDistrib L ↔
      ∀ (x : L) (S : Set L) (a : L), IsLUB S a → IsLUB ((x ⊓ ·) '' S) (x ⊓ a) :=
  ⟨fun h x _ _ hS ↦ h.isLUB_inf_image x hS, fun h ↦ ⟨fun x _ _ hS ↦ h x _ _ hS⟩⟩

/-- Definitional characterization of `PaperLib.Order.IsInfiniteDistrib`. -/
lemma isInfiniteDistrib_iff :
    IsInfiniteDistrib L ↔ IsMeetInfiniteDistrib L ∧ IsJoinInfiniteDistrib L :=
  ⟨fun h ↦ ⟨h.toIsMeetInfiniteDistrib, h.toIsJoinInfiniteDistrib⟩,
    fun ⟨hM, hJ⟩ ↦ { toIsMeetInfiniteDistrib := hM, toIsJoinInfiniteDistrib := hJ }⟩

/-- Right-handed meet-infinite distributivity: `IsGLB S a → IsGLB ((· ⊔ x) '' S) (a ⊔ x)`. -/
theorem isGLB_sup_image_right [IsMeetInfiniteDistrib L] (x : L) {S : Set L} {a : L}
    (hS : IsGLB S a) : IsGLB ((· ⊔ x) '' S) (a ⊔ x) := by
  simpa only [sup_comm _ x] using IsMeetInfiniteDistrib.isGLB_sup_image x hS

/-- Right-handed join-infinite distributivity: `IsLUB S a → IsLUB ((· ⊓ x) '' S) (a ⊓ x)`. -/
theorem isLUB_inf_image_right [IsJoinInfiniteDistrib L] (x : L) {S : Set L} {a : L}
    (hS : IsLUB S a) : IsLUB ((· ⊓ x) '' S) (a ⊓ x) := by
  simpa only [inf_comm _ x] using IsJoinInfiniteDistrib.isLUB_inf_image x hS

/-- Meet-infinite distributivity on `L` yields join-infinite distributivity on `Lᵒᵈ`. -/
instance instIsJoinInfiniteDistribOrderDual [IsMeetInfiniteDistrib L] :
    IsJoinInfiniteDistrib Lᵒᵈ where
  isLUB_inf_image x {S} {a} hS := by
    have hglb : IsGLB (OrderDual.ofDual '' S) (OrderDual.ofDual a) :=
      ⟨fun _ ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hS.1 hy,
        fun _ hz ↦ hS.2 fun _ hy ↦ hz (Set.mem_image_of_mem _ hy)⟩
    have hsup := IsMeetInfiniteDistrib.isGLB_sup_image (OrderDual.ofDual x) hglb
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hsup.1 ⟨OrderDual.ofDual y, Set.mem_image_of_mem _ hy, rfl⟩
    · intro b hb
      exact hsup.2 fun _ ⟨_, ⟨y, hy, rfl⟩, hyeq⟩ ↦ hyeq ▸ hb ⟨y, hy, rfl⟩

/-- Join-infinite distributivity on `L` yields meet-infinite distributivity on `Lᵒᵈ`. -/
instance instIsMeetInfiniteDistribOrderDual [IsJoinInfiniteDistrib L] :
    IsMeetInfiniteDistrib Lᵒᵈ where
  isGLB_sup_image x {S} {a} hS := by
    have hlub : IsLUB (OrderDual.ofDual '' S) (OrderDual.ofDual a) :=
      ⟨fun _ ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hS.1 hy,
        fun _ hz ↦ hS.2 fun _ hy ↦ hz (Set.mem_image_of_mem _ hy)⟩
    have hinf := IsJoinInfiniteDistrib.isLUB_inf_image (OrderDual.ofDual x) hlub
    refine ⟨?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hinf.1 ⟨OrderDual.ofDual y, Set.mem_image_of_mem _ hy, rfl⟩
    · intro b hb
      exact hinf.2 fun _ ⟨_, ⟨y, hy, rfl⟩, hyeq⟩ ↦ hyeq ▸ hb ⟨y, hy, rfl⟩

/-- Infinite distributivity is self-dual under `OrderDual`. -/
instance instIsInfiniteDistribOrderDual [IsInfiniteDistrib L] : IsInfiniteDistrib Lᵒᵈ where

/-- Every join-infinitely distributive lattice is a distributive lattice. -/
@[expose, instance_reducible]
def IsJoinInfiniteDistrib.toDistribLattice [IsJoinInfiniteDistrib L] : DistribLattice L :=
  have hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := fun a b c ↦ by
    have h1 : IsLUB ({b, c} : Set L) (b ⊔ c) := isLUB_pair
    have h2 := IsJoinInfiniteDistrib.isLUB_inf_image a h1
    rw [Set.image_pair] at h2
    exact h2.unique isLUB_pair
  { le_sup_inf x y z := (sup_inf_of_inf_sup hinf_sup x y z).ge }

/-- Every meet-infinitely distributive lattice is a distributive lattice. -/
@[expose, instance_reducible]
def IsMeetInfiniteDistrib.toDistribLattice [IsMeetInfiniteDistrib L] : DistribLattice L where
  le_sup_inf x y z := by
    have h1 : IsGLB ({y, z} : Set L) (y ⊓ z) := isGLB_pair
    have h2 := IsMeetInfiniteDistrib.isGLB_sup_image x h1
    rw [Set.image_pair] at h2
    exact (h2.unique isGLB_pair).ge

/-- Every infinitely distributive lattice is a distributive lattice. -/
@[expose, instance_reducible]
def IsInfiniteDistrib.toDistribLattice [IsInfiniteDistrib L] : DistribLattice L :=
  IsJoinInfiniteDistrib.toDistribLattice

end BasicAPI

/-! ### Canonical Instances -/

section Instances

/-- Every frame satisfies the join-infinite distributive law. -/
instance (priority := 100) IsJoinInfiniteDistrib.of_frame {F : Type*} [_root_.Order.Frame F] :
    IsJoinInfiniteDistrib F where
  isLUB_inf_image x {S} {a} hS := by
    have ha : sSup S = a := hS.sSup_eq
    have heq : sSup ((x ⊓ ·) '' S) = x ⊓ a := by
      rw [← ha, inf_sSup_eq, sSup_image]
    rw [← heq]
    exact isLUB_sSup _

/-- Every coframe satisfies the meet-infinite distributive law. -/
instance (priority := 100) IsMeetInfiniteDistrib.of_coframe {C : Type*} [_root_.Order.Coframe C] :
    IsMeetInfiniteDistrib C where
  isGLB_sup_image x {S} {a} hS := by
    have ha : sInf S = a := hS.sInf_eq
    have heq : sInf ((x ⊔ ·) '' S) = x ⊔ a := by
      rw [← ha, sup_sInf_eq, sInf_image]
    rw [← heq]
    exact isGLB_sInf _

/-- Every complete distributive lattice is infinitely distributive. -/
instance (priority := 100) IsInfiniteDistrib.of_completeDistribLattice
    {D : Type*} [CompleteDistribLattice D] : IsInfiniteDistrib D where

private theorem linearOrder_isLUB_inf_image {L : Type*} [LinearOrder L] (x : L) {S : Set L}
    {a : L} (hS : IsLUB S a) : IsLUB ((x ⊓ ·) '' S) (x ⊓ a) := by
  refine ⟨by rintro _ ⟨y, hy, rfl⟩; exact inf_le_inf_left x (hS.1 hy), fun w hw ↦ ?_⟩
  rcases le_or_gt a x with hax | hxa
  · have hle : a ≤ w := by
      refine hS.2 fun y hy ↦ ?_
      have hyx : y ≤ x := (hS.1 hy).trans hax
      simpa [inf_eq_right.mpr hyx] using hw ⟨y, hy, rfl⟩
    simpa [inf_eq_right.mpr hax] using hle
  · have hnot : ¬ (∀ y ∈ S, y ≤ x) := fun h ↦ not_le_of_gt hxa (hS.2 h)
    push Not at hnot
    obtain ⟨y, hy, hxy⟩ := hnot
    have hxw : x ≤ w := by simpa [inf_eq_left.mpr hxy.le] using hw ⟨y, hy, rfl⟩
    exact le_trans inf_le_left hxw

/-- Every linear order is infinitely distributive. -/
instance (priority := 100) IsInfiniteDistrib.of_linearOrder {L : Type*} [LinearOrder L] :
    IsInfiniteDistrib L where
  isLUB_inf_image := linearOrder_isLUB_inf_image
  isGLB_sup_image x {S} {a} hS := by
    have hlub : IsLUB (OrderDual.toDual '' S) (OrderDual.toDual a) :=
      ⟨fun _ ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hS.1 hy,
        fun _ hz ↦ hS.2 fun _ hy ↦ hz (Set.mem_image_of_mem _ hy)⟩
    have hinf := linearOrder_isLUB_inf_image (OrderDual.toDual x) hlub
    refine ⟨by rintro _ ⟨y, hy, rfl⟩; exact sup_le_sup_left (hS.1 hy) x, fun w hw ↦ ?_⟩
    exact hinf.2 fun _ ⟨_, ⟨y, hy, rfl⟩, hyeq⟩ ↦ hyeq ▸ hw ⟨y, hy, rfl⟩

/-- Every commutative lattice-ordered additive group is infinitely distributive. -/
theorem IsInfiniteDistrib.of_orderedAddCommGroup (G : Type*) [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] : IsInfiniteDistrib G := by
  refine { isGLB_sup_image := fun x {S} {a} hS ↦ ?_, isLUB_inf_image := fun x {S} {a} hS ↦ ?_ }
  · refine ⟨by rintro _ ⟨y, hy, rfl⟩; exact sup_le_sup_left (hS.1 hy) x, fun w hw ↦ ?_⟩
    have ha : w + (x ⊓ a) - x ≤ a := hS.2 fun y hy ↦ by
      have h1 : w + (x ⊓ a) ≤ (x ⊔ y) + (x ⊓ y) :=
        add_le_add (hw ⟨y, hy, rfl⟩) (inf_le_inf_left x (hS.1 hy))
      have h2 : w + (x ⊓ a) ≤ x + y := h1.trans_eq (by rw [add_comm (x ⊔ y), inf_add_sup])
      simpa [add_comm x y] using sub_le_sub_right h2 x
    have hsum : w + (x ⊓ a) ≤ (x ⊔ a) + (x ⊓ a) := by
      calc w + (x ⊓ a) = x + (w + (x ⊓ a) - x) := (add_sub_cancel x _).symm
        _ ≤ x + a := add_le_add_right ha x
        _ = (x ⊔ a) + (x ⊓ a) := by rw [← inf_add_sup x a, add_comm]
    exact le_of_add_le_add_right hsum
  · refine ⟨by rintro _ ⟨y, hy, rfl⟩; exact inf_le_inf_left x (hS.1 hy), fun w hw ↦ ?_⟩
    have ha : a ≤ (x ⊔ a) + w - x := hS.2 fun y hy ↦ by
      have h1 : (x ⊓ y) + (x ⊔ y) ≤ w + (x ⊔ a) :=
        add_le_add (hw ⟨y, hy, rfl⟩) (sup_le_sup_left (hS.1 hy) x)
      have h2 : x + y ≤ (x ⊔ a) + w :=
        (inf_add_sup x y).symm.trans_le (h1.trans_eq (add_comm w _))
      simpa [add_comm x y] using sub_le_sub_right h2 x
    have hsum : (x ⊔ a) + (x ⊓ a) ≤ (x ⊔ a) + w := by
      calc (x ⊔ a) + (x ⊓ a) = x + a := by rw [add_comm, inf_add_sup]
        _ ≤ x + ((x ⊔ a) + w - x) := add_le_add_right ha x
        _ = (x ⊔ a) + w := add_sub_cancel x _
    exact le_of_add_le_add_left hsum

end Instances

end Classes

/-! ### Non-Vacuity and Separating Witnesses -/

section Witnesses

example : IsInfiniteDistrib ℝ := inferInstance

example : IsInfiniteDistrib Bool := inferInstance

/-- Sublattice of `Bool × WithTop ℕ` obtained by removing `(false, ⊤)`, providing a concrete
distributive lattice that fails join-infinite distributivity. -/
@[expose] def BoolProdWithTopNatExc : Sublattice (Bool × WithTop ℕ) where
  carrier := {p | p ≠ (false, ⊤)}
  supClosed' p hp q hq heq := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    simp only [Set.mem_ofPred_eq, ne_eq] at hp hq heq
    have hac : a ⊔ c = false := congrArg Prod.fst heq
    have hbd : b ⊔ d = ⊤ := congrArg Prod.snd heq
    have ha : a = false := by cases a <;> cases c <;> simp_all
    have hc : c = false := by cases a <;> cases c <;> simp_all
    rcases max_choice b d with hmax | hmax
    · exact hp (Prod.ext ha (hmax ▸ hbd))
    · exact hq (Prod.ext hc (hmax ▸ hbd))
  infClosed' p hp q hq heq := by
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    simp only [Set.mem_ofPred_eq, ne_eq] at hp hq heq
    have hac : a ⊓ c = false := congrArg Prod.fst heq
    have hbd : b ⊓ d = ⊤ := congrArg Prod.snd heq
    have hb : b = ⊤ := top_unique (hbd ▸ min_le_left b d)
    have hd : d = ⊤ := top_unique (hbd ▸ min_le_right b d)
    rcases Bool.eq_false_or_eq_true a with rfl | rfl
    · have hc : c = false := by cases c <;> simp_all
      exact hq (Prod.ext hc hd)
    · have hc : c = false := by cases c <;> simp_all
      exact hq (Prod.ext hc hd)

/-- Membership characterization for `PaperLib.Order.BoolProdWithTopNatExc`. -/
@[simp]
lemma mem_boolProdWithTopNatExc {p : Bool × WithTop ℕ} :
    p ∈ BoolProdWithTopNatExc ↔ p ≠ (false, ⊤) := Iff.rfl

/-- Negative witness: `PaperLib.Order.BoolProdWithTopNatExc` is a distributive lattice that fails
the join-infinite distributive law. -/
theorem not_isJoinInfiniteDistrib_boolProdWithTopNatExc :
    ¬ IsJoinInfiniteDistrib BoolProdWithTopNatExc := by
  intro hJ
  let S : Set BoolProdWithTopNatExc :=
    {p | ∃ n : ℕ, p.val = (false, (n : WithTop ℕ))}
  let topEl : BoolProdWithTopNatExc := ⟨(true, ⊤), by simp⟩
  let probe : BoolProdWithTopNatExc := ⟨(true, (0 : ℕ)), by simp⟩
  have hlub : IsLUB S topEl := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, b⟩, hab⟩ ⟨n, hEq⟩
      change (a, b) ≤ (true, ⊤)
      simp only [Prod.mk.injEq] at hEq
      exact ⟨by simp [hEq.1], le_top⟩
    · rintro ⟨⟨a, b⟩, hab⟩ hup
      have hb : b = ⊤ := by
        by_contra hbne
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hbne
        have hmem : (⟨(false, ((n + 1 : ℕ) : WithTop ℕ)), by simp⟩ : BoolProdWithTopNatExc) ∈ S :=
          ⟨n + 1, rfl⟩
        have hle : (false, ((n + 1 : ℕ) : WithTop ℕ)) ≤ (a, b) := hup hmem
        have h2 : (((n + 1 : ℕ) : ℕ) : WithTop ℕ) ≤ ((n : ℕ) : WithTop ℕ) := by
          have hle2 := hle.2
          rw [← hn] at hle2
          exact hle2
        have h3 : n + 1 ≤ n := WithTop.coe_le_coe.mp h2
        omega
      have ha : a = true := by
        cases a
        · exact False.elim (hab (Prod.ext rfl hb))
        · rfl
      exact ⟨by simp [ha], by simp [hb]⟩
  have hinf := hJ.isLUB_inf_image probe hlub
  have hle_zero : ∀ y ∈ (probe ⊓ ·) '' S,
      y ≤ (⟨(false, (0 : ℕ)), by simp⟩ : BoolProdWithTopNatExc) := by
    rintro _ ⟨⟨⟨a, b⟩, hab⟩, ⟨n, hEq⟩, rfl⟩
    change ((true, (0 : WithTop ℕ)) ⊓ (a, b)) ≤ (false, (0 : WithTop ℕ))
    simp only [Prod.mk.injEq] at hEq
    rw [hEq.1]
    exact ⟨by simp, inf_le_left⟩
  have hbot : probe ⊓ topEl ≤ (⟨(false, (0 : ℕ)), by simp⟩ : BoolProdWithTopNatExc) :=
    hinf.2 hle_zero
  have hfalse : (true : Bool) ≤ false := by
    simpa [probe, topEl] using hbot.1
  exact Bool.false_ne_true (le_antisymm hfalse (Bool.false_le true)).symm

/-- Negative witness: `PaperLib.Order.BoolProdWithTopNatExc` is not infinitely distributive. -/
theorem not_isInfiniteDistrib_boolProdWithTopNatExc :
    ¬ IsInfiniteDistrib BoolProdWithTopNatExc := fun h ↦
  not_isJoinInfiniteDistrib_boolProdWithTopNatExc h.toIsJoinInfiniteDistrib

end Witnesses

end PaperLib.Order
