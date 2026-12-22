module

public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
public import Mathlib.Data.ZMod.Basic

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Massouros Hyperfields, Weak Hyperfields, and Finite-Order Existence

This module constructs the classical families of Krasner hyperfields due to Massouros and proves
the finite-order existence and non-uniqueness theorems for finite Krasner hyperfields and Krasner
quotient hyperfields:

1. **Massouros hyperfield (`MassourosHyperfield F`)**: for any field `F`, equips `F` with its
   original multiplication and negation while redefining hyperaddition on nonzero non-opposite
   elements by `x + y = {x, y, x +_F y}` and `x + (-x) = F`.
2. **Weak hyperfield (`WeakHyperfield G`)**: for any abelian group `G`, equips `WithZero G` with
   the weak Krasner hyperfield operations `-x = x`, `x + x = WithZero G` (`x ≠ 0`), and
   `x + y = {x, y}` (`x, y ≠ 0`, `x ≠ y`).
3. **Full-nonzero hyperfield (`FullNonzeroHyperfield G`) and isomorphism separation**: equips
   `WithZero G` with `-x = x`, `x + x = WithZero G` (`x ≠ 0`), and `x + y = {z | z ≠ 0}` for
   distinct nonzero `x ≠ y`, proving `IsEmpty (KrasnerEquiv (WeakHyperfield G)
   (FullNonzeroHyperfield G))` whenever `3 ≤ Fintype.card G`.
4. **Quotient cardinality, finite-order existence, and non-isomorphic pairs**: identifies
   `KrasnerQuotient N ≃ Option (Fˣ ⧸ N)` over any field `F`, proving
   `Fintype.card (KrasnerQuotient N) = N.index + 1` for finite fields, realizing every finite order
   `n ≥ 2` both via `WeakHyperfield` and via `KrasnerQuotient N` of `ZMod p` (using Dirichlet's
   theorem), and constructing non-isomorphic Krasner hyperfields of every finite order `n ≥ 2`.

## Main declarations
- `MassourosHyperfield`, `MassourosHyperfield.equiv`, `MassourosHyperfield.instKrasnerHyperfield`:
  Massouros's hyperfield on any field `F`.
- `WeakHyperfield`, `WeakHyperfield.equiv`, `WeakHyperfield.equivOption`,
  `WeakHyperfield.Fintype.card_eq_succ`, `WeakHyperfield.instKrasnerHyperfield`: weak Krasner
  hyperfield on `WithZero G` for any commutative group `G`.
- `FullNonzeroHyperfield`, `FullNonzeroHyperfield.equiv`, `FullNonzeroHyperfield.equivOption`,
  `FullNonzeroHyperfield.Fintype.card_eq_succ`, `FullNonzeroHyperfield.instKrasnerHyperfield`,
  `WeakHyperfield.isEmpty_krasnerEquiv_fullNonzeroHyperfield`: full-nonzero hyperfield on
  `WithZero G` and non-isomorphism with `WeakHyperfield G` when `3 ≤ Fintype.card G`.
- `KrasnerQuotient.equivOptionQuotient`, `KrasnerQuotient.card_eq_index_add_one`: cardinality
  formula `N.index + 1` for finite-field Krasner quotients.
- `KrasnerHyperfield.exists_finite_card_eq`, `KrasnerQuotient.exists_finite_card_eq`,
  `KrasnerHyperfield.exists_nonIso_same_card`: existence and non-uniqueness up to isomorphism of
  finite Krasner hyperfields of every order `n ≥ 2`.

## References

* Surdive Atamewoue Tsafack, Ogadoa Amassayoga, Babatunde Onasanya, Yuming Feng, *Existence
  theorem of finite Krasner hyperfields*, arXiv:2104.08888 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

section SharedHelpers

private lemma hadd_assoc_of_zero {H : Type*} [HyperAdd H] [Zero H]
    (hz_l : ∀ x : H, HyperAdd.hadd 0 x = {x}) (hz_r : ∀ x : H, HyperAdd.hadd x 0 = {x})
    {a b c : H} (h : a = 0 ∨ b = 0 ∨ c = 0) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  rcases h with rfl | rfl | rfl
  · rw [hz_l, haddRight_singleton]; ext z; simp [mem_haddLeft_iff, hz_l]
  · rw [hz_r, hz_l, haddRight_singleton, haddLeft_singleton]
  · rw [hz_r, haddLeft_singleton]; ext z; simp [mem_haddRight_iff, hz_r]

private lemma haddLeft_eq_univ_of_mem_univ {H : Type*} [HyperAdd H] (a : H) {b : H}
    (B : Set H) (hb : b ∈ B) (huniv : HyperAdd.hadd a b = Set.univ) : haddLeft a B = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ ↦ mem_haddLeft_iff.mpr ⟨b, hb, huniv.symm ▸ trivial⟩

private lemma haddRight_eq_univ_of_mem_univ {H : Type*} [HyperAdd H] (A : Set H) {b : H}
    (c : H) (hb : b ∈ A) (huniv : HyperAdd.hadd b c = Set.univ) : haddRight A c = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ ↦ mem_haddRight_iff.mpr ⟨b, hb, huniv.symm ▸ trivial⟩

private lemma mul_hadd_zero_of_nonempty {R : Type*} [HyperAdd R] [MulZeroClass R]
    (hne : ∀ y z : R, (HyperAdd.hadd y z).Nonempty) (hz_l : ∀ x : R, HyperAdd.hadd 0 x = {x})
    (y z : R) : (0 * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (0 * y) (0 * z) := by
  rw [zero_mul, zero_mul, hz_l]
  ext w
  simp only [Set.mem_image, Set.mem_singleton_iff, zero_mul]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨u, hu⟩ := hne y z; ⟨u, hu, h.symm⟩⟩

private lemma hadd_mul_of_comm_mul_hadd {R : Type*} [CommSemigroup R] [HyperAdd R]
    (hmul : ∀ x y z : R, (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z))
    (x y z : R) : (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) := by
  rw [(by funext w; exact mul_comm w z : (· * z) = (z * ·)), hmul, mul_comm z x, mul_comm z y]

end SharedHelpers

/-! ### Section 1: Massouros Hyperfield on a Field -/

/-- Type wrapper equipping a field `F` with Massouros's hyperaddition (`x + y = {x, y, x +_F y}`
for nonzero `y ≠ -x` and `x + (-x) = F`) while preserving the field multiplication and negation. -/
@[ext] structure MassourosHyperfield (F : Type*) where
  /-- Underlying element of `F`. -/
  val : F

namespace MassourosHyperfield

section EquivAndCard
variable {F : Type*}

/-- Canonical bijection `MassourosHyperfield F ≃ F`. -/
def equiv : MassourosHyperfield F ≃ F :=
  ⟨MassourosHyperfield.val, MassourosHyperfield.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `MassourosHyperfield.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : MassourosHyperfield F) : equiv x = x.val := rfl

/-- Inverse evaluation of `MassourosHyperfield.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (a : F) : equiv.symm a = ⟨a⟩ := rfl

/-- `MassourosHyperfield F` inherits `Fintype` from `F`. -/
instance instFintype [Fintype F] : Fintype (MassourosHyperfield F) :=
  Fintype.ofEquiv F equiv.symm

/-- `MassourosHyperfield F` has the same finite cardinality as `F`. -/
@[simp] theorem Fintype.card_eq [Fintype F] :
    Fintype.card (MassourosHyperfield F) = Fintype.card F :=
  Fintype.card_congr equiv

/-- `MassourosHyperfield F` inherits nontriviality from `F`. -/
instance instNontrivial [Nontrivial F] : Nontrivial (MassourosHyperfield F) :=
  equiv.nontrivial

end EquivAndCard

section Ops
variable {F : Type*}

/-- Zero element of `MassourosHyperfield F`. -/
instance instZero [Zero F] : Zero (MassourosHyperfield F) := ⟨⟨0⟩⟩

/-- Multiplicative identity of `MassourosHyperfield F`. -/
instance instOne [One F] : One (MassourosHyperfield F) := ⟨⟨1⟩⟩

/-- Additive negation on `MassourosHyperfield F`. -/
instance instNeg [Neg F] : Neg (MassourosHyperfield F) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Multiplicative inversion on `MassourosHyperfield F`. -/
instance instInv [Inv F] : Inv (MassourosHyperfield F) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Division on `MassourosHyperfield F`. -/
instance instDiv [Div F] : Div (MassourosHyperfield F) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩

/-- Multiplication on `MassourosHyperfield F`. -/
instance instMul [Mul F] : Mul (MassourosHyperfield F) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Underlying value of `0 : MassourosHyperfield F`. -/
@[simp, grind =] theorem val_zero [Zero F] : (0 : MassourosHyperfield F).val = 0 := rfl

/-- Underlying value of `1 : MassourosHyperfield F`. -/
@[simp, grind =] theorem val_one [One F] : (1 : MassourosHyperfield F).val = 1 := rfl

/-- Underlying value of `-x` in `MassourosHyperfield F`. -/
@[simp, grind =] theorem val_neg [Neg F] (x : MassourosHyperfield F) : (-x).val = -x.val := rfl

/-- Underlying value of `x⁻¹` in `MassourosHyperfield F`. -/
@[simp, grind =] theorem val_inv [Inv F] (x : MassourosHyperfield F) : x⁻¹.val = x.val⁻¹ := rfl

/-- Underlying value of `x / y` in `MassourosHyperfield F`. -/
@[simp, grind =] theorem val_div [Div F] (x y : MassourosHyperfield F) :
    (x / y).val = x.val / y.val := rfl

/-- Underlying value of `x * y` in `MassourosHyperfield F`. -/
@[simp, grind =] theorem val_mul [Mul F] (x y : MassourosHyperfield F) :
    (x * y).val = x.val * y.val := rfl

/-- Wrapping `0 : F` yields `0 : MassourosHyperfield F`. -/
@[simp, grind =] theorem mk_zero [Zero F] : (⟨0⟩ : MassourosHyperfield F) = 0 := rfl

/-- Wrapping `1 : F` yields `1 : MassourosHyperfield F`. -/
@[simp, grind =] theorem mk_one [One F] : (⟨1⟩ : MassourosHyperfield F) = 1 := rfl

/-- Wrapping `-a` yields `-⟨a⟩` in `MassourosHyperfield F`. -/
@[simp, grind =] theorem mk_neg [Neg F] (a : F) : (⟨-a⟩ : MassourosHyperfield F) = -⟨a⟩ := rfl

/-- Wrapping `a⁻¹` yields `⟨a⟩⁻¹` in `MassourosHyperfield F`. -/
@[simp, grind =] theorem mk_inv [Inv F] (a : F) : (⟨a⁻¹⟩ : MassourosHyperfield F) = ⟨a⟩⁻¹ := rfl

/-- Wrapping `a / b` yields `⟨a⟩ / ⟨b⟩` in `MassourosHyperfield F`. -/
@[simp, grind =] theorem mk_div [Div F] (a b : F) :
    (⟨a / b⟩ : MassourosHyperfield F) = ⟨a⟩ / ⟨b⟩ := rfl

/-- Wrapping `a * b` yields `⟨a⟩ * ⟨b⟩` in `MassourosHyperfield F`. -/
@[simp, grind =] theorem mk_mul [Mul F] (a b : F) :
    (⟨a * b⟩ : MassourosHyperfield F) = ⟨a⟩ * ⟨b⟩ := rfl

/-- `CommGroupWithZero` instance on `MassourosHyperfield F` inherited from `[Field F]`. -/
instance instCommGroupWithZero [Field F] : CommGroupWithZero (MassourosHyperfield F) where
  mul_assoc a b c := MassourosHyperfield.ext (mul_assoc a.val b.val c.val)
  one_mul a := MassourosHyperfield.ext (one_mul a.val)
  mul_one a := MassourosHyperfield.ext (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := MassourosHyperfield.ext (pow_zero a.val)
  npow_succ n a := MassourosHyperfield.ext (pow_succ a.val n)
  mul_comm a b := MassourosHyperfield.ext (mul_comm a.val b.val)
  zero_mul a := MassourosHyperfield.ext (zero_mul a.val)
  mul_zero a := MassourosHyperfield.ext (mul_zero a.val)
  div_eq_mul_inv a b := MassourosHyperfield.ext (div_eq_mul_inv a.val b.val)
  zpow n a := ⟨a.val ^ n⟩
  zpow_zero' a := MassourosHyperfield.ext (DivInvMonoid.zpow_zero' a.val)
  zpow_succ' n a := MassourosHyperfield.ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := MassourosHyperfield.ext (DivInvMonoid.zpow_neg' n a.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg MassourosHyperfield.val h)⟩
  inv_zero := MassourosHyperfield.ext inv_zero
  mul_inv_cancel _ ha :=
    MassourosHyperfield.ext (mul_inv_cancel₀ (fun h ↦ ha (MassourosHyperfield.ext h)))

end Ops

section HyperAddAPI
variable {F : Type*} [Zero F] [Add F] [Neg F]

/-- Massouros's binary hyperaddition on `MassourosHyperfield F`, defined without `[DecidableEq F]`:
`0 + y = {y}`, `x + 0 = {x}`, `x + (-x) = univ` for `x ≠ 0`, and `x + y = {x, y, ⟨x.val + y.val⟩}`
when `x ≠ 0`, `y ≠ 0`, and `y ≠ -x`. -/
instance instHyperAdd : HyperAdd (MassourosHyperfield F) where
  hadd x y :=
    {z | (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y = -x) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ y ≠ -x ∧ (z = x ∨ z = y ∨ z.val = x.val + y.val))}

/-- Definitional unfolding of `HyperAdd.hadd` on `MassourosHyperfield F`. -/
lemma hadd_def (x y : MassourosHyperfield F) :
    HyperAdd.hadd x y =
      {z | (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y = -x) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ y ≠ -x ∧ (z = x ∨ z = y ∨ z.val = x.val + y.val))} := rfl

/-- Membership characterization for `HyperAdd.hadd` on `MassourosHyperfield F`. -/
@[simp, grind =] theorem mem_hadd_iff {x y z : MassourosHyperfield F} :
    z ∈ HyperAdd.hadd x y ↔
      (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ y ≠ 0 ∧ y = -x) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ y ≠ -x ∧ (z = x ∨ z = y ∨ z.val = x.val + y.val)) :=
  Iff.rfl

/-- Left scalar identity `0 + x = {x}` in `MassourosHyperfield F`. -/
theorem zero_hadd (x : MassourosHyperfield F) : HyperAdd.hadd 0 x = {x} := by
  ext z; rw [mem_hadd_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h₁, h₂⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact h₂.trans h₁.symm
    · exact (h rfl).elim
    · exact (h rfl).elim
  · exact fun h ↦ .inl ⟨rfl, h⟩

/-- Right scalar identity `x + 0 = {x}` in `MassourosHyperfield F`. -/
theorem hadd_zero (x : MassourosHyperfield F) : HyperAdd.hadd x 0 = {x} := by
  ext z; rw [mem_hadd_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)
    · exact h₂.trans h₁.symm
    · exact h
    · exact (h rfl).elim
    · exact (h rfl).elim
  · exact fun h ↦ .inr (.inl ⟨rfl, h⟩)

end HyperAddAPI

section FieldHyperAdd
variable {F : Type*} [Field F]

private lemma neg_ne_zero_of_ne_zero {x : MassourosHyperfield F} (hx : x ≠ 0) : -x ≠ 0 :=
  fun h ↦ hx (MassourosHyperfield.ext (neg_eq_zero.mp (congrArg MassourosHyperfield.val h)))

/-- For any nonzero element `x` of `MassourosHyperfield F`, `x + (-x) = Set.univ`. -/
theorem hadd_neg_of_ne_zero {x : MassourosHyperfield F} (hx : x ≠ 0) :
    HyperAdd.hadd x (-x) = Set.univ := by
  ext z; rw [mem_hadd_iff]
  exact ⟨fun _ ↦ trivial, fun _ ↦ .inr (.inr (.inl ⟨hx, neg_ne_zero_of_ne_zero hx, rfl⟩))⟩

/-- For nonzero `x, y : MassourosHyperfield F` with `y ≠ -x`, `x + y = {x, y, ⟨x.val + y.val⟩}`. -/
theorem hadd_of_ne_zero_of_ne_neg {x y : MassourosHyperfield F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : y ≠ -x) : HyperAdd.hadd x y = {x, y, ⟨x.val + y.val⟩} := by
  ext z; rw [mem_hadd_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, hz⟩)
    · exact (hx h).elim
    · exact (hy h).elim
    · exact (hne h).elim
    · rcases hz with rfl | rfl | h
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (MassourosHyperfield.ext h))
  · intro hz
    refine .inr (.inr (.inr ⟨hx, hy, hne, ?_⟩))
    rcases hz with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

/-- Commutativity of hyperaddition on `MassourosHyperfield F`. -/
theorem hadd_comm (x y : MassourosHyperfield F) :
    HyperAdd.hadd x y = HyperAdd.hadd y x := by
  have hneg : ∀ {a b : MassourosHyperfield F}, a = -b ↔ b = -a := fun {a b} ↦ by
    simp only [MassourosHyperfield.ext_iff, val_neg, eq_neg_iff_add_eq_zero, add_comm]
  have hsub : ∀ a b : MassourosHyperfield F, HyperAdd.hadd a b ⊆ HyperAdd.hadd b a := by
    rintro a b z (h | h | ⟨ha, hb, hab⟩ | ⟨ha, hb, hab, hz⟩)
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (.inl ⟨hb, ha, hneg.mp hab⟩))
    · refine .inr (.inr (.inr ⟨hb, ha, fun h ↦ hab (hneg.mp h), ?_⟩))
      rcases hz with rfl | rfl | hz
      exacts [.inr (.inl rfl), .inl rfl, .inr (.inr (hz.trans (add_comm _ _)))]
  exact Set.Subset.antisymm (hsub x y) (hsub y x)

/-- Nonemptiness of every binary hypersum on `MassourosHyperfield F`. -/
theorem hadd_nonempty (x y : MassourosHyperfield F) : (HyperAdd.hadd x y).Nonempty := by
  by_cases hx : x = 0; · subst hx; exact ⟨y, by rw [zero_hadd]; rfl⟩
  by_cases hy : y = 0; · subst hy; exact ⟨x, by rw [hadd_zero]; rfl⟩
  by_cases hne : y = -x
  · subst hne; exact ⟨0, by rw [hadd_neg_of_ne_zero hx]; trivial⟩
  · exact ⟨x, by rw [hadd_of_ne_zero_of_ne_neg hx hy hne]; simp⟩

private lemma left_mem_hadd_of_ne_zero {x y : MassourosHyperfield F} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ∈ HyperAdd.hadd x y := by
  by_cases hne : y = -x
  · subst hne; rw [hadd_neg_of_ne_zero hx]; trivial
  · rw [hadd_of_ne_zero_of_ne_neg hx hy hne]; simp

private lemma right_mem_hadd_of_ne_zero {x y : MassourosHyperfield F} (hx : x ≠ 0) (hy : y ≠ 0) :
    y ∈ HyperAdd.hadd x y := by
  rw [hadd_comm]; exact left_mem_hadd_of_ne_zero hy hx

private lemma neg_hadd_of_ne_zero {x : MassourosHyperfield F} (hx : x ≠ 0) :
    HyperAdd.hadd (-x) x = Set.univ := by
  rw [hadd_comm]; exact hadd_neg_of_ne_zero hx

/-- Associativity of hyperaddition on `MassourosHyperfield F`. -/
theorem hadd_assoc (a b c : MassourosHyperfield F) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  by_cases ha : a = 0; · exact hadd_assoc_of_zero zero_hadd hadd_zero (.inl ha)
  by_cases hb : b = 0; · exact hadd_assoc_of_zero zero_hadd hadd_zero (.inr (.inl hb))
  by_cases hc : c = 0; · exact hadd_assoc_of_zero zero_hadd hadd_zero (.inr (.inr hc))
  by_cases hba : b = -a
  · have h1 := haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c (b := -c)
      (by rw [hba, hadd_neg_of_ne_zero ha]; trivial) (neg_hadd_of_ne_zero hc)
    have h2 := haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c) (b := -a)
      (hba ▸ left_mem_hadd_of_ne_zero hb hc) (hadd_neg_of_ne_zero ha)
    exact h1.trans h2.symm
  by_cases hcb : c = -b
  · have hnc : -c = b := MassourosHyperfield.ext (by simp [hcb])
    have h1 := haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c (b := -c)
      (by rw [hnc]; exact right_mem_hadd_of_ne_zero ha hb) (neg_hadd_of_ne_zero hc)
    have h2 := haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c) (b := -a)
      (by rw [hcb, hadd_neg_of_ne_zero hb]; trivial) (hadd_neg_of_ne_zero ha)
    exact h1.trans h2.symm
  let s : MassourosHyperfield F := ⟨a.val + b.val⟩
  let t : MassourosHyperfield F := ⟨b.val + c.val⟩
  have hs : s ≠ 0 := fun h ↦ hba <| MassourosHyperfield.ext <| eq_neg_iff_add_eq_zero.mpr <| by
    rw [add_comm]; exact congrArg MassourosHyperfield.val h
  have ht : t ≠ 0 := fun h ↦ hcb <| MassourosHyperfield.ext <| eq_neg_iff_add_eq_zero.mpr <| by
    rw [add_comm]; exact congrArg MassourosHyperfield.val h
  have hab_set : HyperAdd.hadd a b = {a, b, s} := hadd_of_ne_zero_of_ne_neg ha hb hba
  have hbc_set : HyperAdd.hadd b c = {b, c, t} := hadd_of_ne_zero_of_ne_neg hb hc hcb
  by_cases hca : c = -a
  · have h1 := haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c
      (left_mem_hadd_of_ne_zero ha hb) (by rw [hca]; exact hadd_neg_of_ne_zero ha)
    have h2 := haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c) (b := c)
      (right_mem_hadd_of_ne_zero hb hc) (by rw [hca]; exact hadd_neg_of_ne_zero ha)
    exact h1.trans h2.symm
  have hcs_iff : c = -s ↔ t = -a := by
    simp only [MassourosHyperfield.ext_iff, val_neg, s, t, eq_neg_iff_add_eq_zero]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  by_cases hcs : c = -s
  · have hta : t = -a := hcs_iff.mp hcs
    have h1 := haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c (b := s)
      (by rw [hab_set]; simp) (by rw [hcs]; exact hadd_neg_of_ne_zero hs)
    have h2 := haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c) (b := t)
      (by rw [hbc_set]; simp) (by rw [hta]; exact hadd_neg_of_ne_zero ha)
    exact h1.trans h2.symm
  have hta : t ≠ -a := fun h ↦ hcs (hcs_iff.mpr h)
  ext z
  simp only [mem_haddRight_iff, mem_haddLeft_iff, hab_set, hbc_set, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hua | hub | hus, hzu⟩
    · rw [hua, hadd_of_ne_zero_of_ne_neg ha hc hca] at hzu
      rcases hzu with hza | hzc | hzs
      · rw [hza]; exact ⟨b, .inl rfl, left_mem_hadd_of_ne_zero ha hb⟩
      · rw [hzc]; exact ⟨c, .inr (.inl rfl), right_mem_hadd_of_ne_zero ha hc⟩
      · refine ⟨c, .inr (.inl rfl), ?_⟩
        rw [hadd_of_ne_zero_of_ne_neg ha hc hca]; exact .inr (.inr hzs)
    · rw [hub, hadd_of_ne_zero_of_ne_neg hb hc hcb] at hzu
      rcases hzu with hzb | hzc | hzt
      · rw [hzb]; exact ⟨b, .inl rfl, right_mem_hadd_of_ne_zero ha hb⟩
      · rw [hzc]; exact ⟨c, .inr (.inl rfl), right_mem_hadd_of_ne_zero ha hc⟩
      · rw [hzt]; exact ⟨t, .inr (.inr rfl), right_mem_hadd_of_ne_zero ha ht⟩
    · rw [hus, hadd_of_ne_zero_of_ne_neg hs hc hcs] at hzu
      rcases hzu with hzs | hzc | hzw
      · rw [hzs]; exact ⟨b, .inl rfl, by rw [hab_set]; simp [s]⟩
      · rw [hzc]; exact ⟨c, .inr (.inl rfl), right_mem_hadd_of_ne_zero ha hc⟩
      · refine ⟨t, .inr (.inr rfl), ?_⟩
        rw [hadd_of_ne_zero_of_ne_neg ha ht hta]
        exact .inr (.inr (hzw.trans (MassourosHyperfield.ext (add_assoc a.val b.val c.val))))
  · rintro ⟨v, hva | hvb | hvt, hzv⟩
    · rw [hva, hadd_of_ne_zero_of_ne_neg ha hb hba] at hzv
      rcases hzv with hza | hzb | hzs
      · rw [hza]; exact ⟨a, .inl rfl, left_mem_hadd_of_ne_zero ha hc⟩
      · rw [hzb]; exact ⟨b, .inr (.inl rfl), left_mem_hadd_of_ne_zero hb hc⟩
      · rw [hzs]; exact ⟨s, .inr (.inr rfl), left_mem_hadd_of_ne_zero hs hc⟩
    · rw [hvb, hadd_of_ne_zero_of_ne_neg ha hc hca] at hzv
      rcases hzv with hza | hzc | hzs
      · rw [hza]; exact ⟨a, .inl rfl, left_mem_hadd_of_ne_zero ha hc⟩
      · rw [hzc]; exact ⟨a, .inl rfl, right_mem_hadd_of_ne_zero ha hc⟩
      · refine ⟨a, .inl rfl, ?_⟩
        rw [hadd_of_ne_zero_of_ne_neg ha hc hca]; exact .inr (.inr hzs)
    · rw [hvt, hadd_of_ne_zero_of_ne_neg ha ht hta] at hzv
      rcases hzv with hza | hzt | hzw
      · rw [hza]; exact ⟨a, .inl rfl, left_mem_hadd_of_ne_zero ha hc⟩
      · rw [hzt]; exact ⟨b, .inr (.inl rfl), by rw [hbc_set]; simp [t]⟩
      · refine ⟨s, .inr (.inr rfl), ?_⟩
        rw [hadd_of_ne_zero_of_ne_neg hs hc hcs]
        exact .inr (.inr (hzw.trans (MassourosHyperfield.ext (add_assoc a.val b.val c.val).symm)))

private lemma mem_hadd_rev_left {x y z : MassourosHyperfield F} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) := by
  have hneg0 : -(0 : MassourosHyperfield F) = 0 := MassourosHyperfield.ext neg_zero
  have hnegneg : ∀ u : MassourosHyperfield F, -(-u) = u := fun u ↦
    MassourosHyperfield.ext (neg_neg u.val)
  rw [mem_hadd_iff] at hz
  rcases hz with ⟨rfl, hzy⟩ | ⟨rfl, hzx⟩ | ⟨hx, hy, hyx⟩ | ⟨hx, hy, hne, hz⟩
  · rw [hzy]
    by_cases hy0 : y = 0
    · rw [hy0, hneg0, zero_hadd]; rfl
    · rw [hadd_neg_of_ne_zero hy0]; trivial
  · rw [hzx, hneg0, hadd_zero]; rfl
  · rw [hyx, hnegneg]
    by_cases hz0 : z = 0
    · subst hz0; rw [zero_hadd]; rfl
    · by_cases hzx : z = -x
      · subst hzx; rw [neg_hadd_of_ne_zero hx]; trivial
      · have hne' : x ≠ -z := fun h ↦ hzx (by rw [h, hnegneg])
        rw [hadd_of_ne_zero_of_ne_neg hz0 hx hne']; simp
  · have hny : -y ≠ 0 := neg_ne_zero_of_ne_zero hy
    have hz0 : z ≠ 0 := fun h0 ↦ by
      subst h0
      rcases hz with rfl | rfl | hval
      · exact hx rfl
      · exact hy rfl
      · exact hne (MassourosHyperfield.ext (eq_neg_of_add_eq_zero_right hval.symm))
    by_cases hnyz : -y = -z
    · rw [hnyz, hadd_neg_of_ne_zero hz0]; trivial
    · rw [hadd_of_ne_zero_of_ne_neg hz0 hny hnyz]
      rcases hz with rfl | hzy | hval
      · simp
      · exfalso; apply hnyz; rw [hzy]
      · exact .inr (.inr (MassourosHyperfield.ext (by simp [hval])))

/-- Reversibility of hyperaddition on `MassourosHyperfield F`. -/
theorem mem_hadd_rev {x y z : MassourosHyperfield F} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) ∧ y ∈ HyperAdd.hadd (-x) z :=
  ⟨mem_hadd_rev_left hz, by rw [hadd_comm] at hz ⊢; exact mem_hadd_rev_left hz⟩

/-- Left distributivity of multiplication over hyperaddition on `MassourosHyperfield F`. -/
theorem mul_hadd (x y z : MassourosHyperfield F) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  by_cases hx : x = 0
  · subst hx; exact mul_hadd_zero_of_nonempty hadd_nonempty zero_hadd y z
  have hmul_inj : Function.Injective (x * ·) := mul_right_injective₀ hx
  have hmul_eq_zero : ∀ u : MassourosHyperfield F, x * u = 0 ↔ u = 0 := fun u ↦ by
    simp [mul_eq_zero, hx]
  have hmul_neg : ∀ u : MassourosHyperfield F, x * (-u) = -(x * u) := fun u ↦
    MassourosHyperfield.ext (mul_neg x.val u.val)
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_hadd_iff] at hu ⊢
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hy, hz, rfl⟩ | ⟨hy, hz, hne, hu⟩
    · exact .inl ⟨by simp, rfl⟩
    · exact .inr (.inl ⟨by simp, rfl⟩)
    · exact .inr (.inr (.inl ⟨mt (hmul_eq_zero y).mp hy,
        mt (hmul_eq_zero (-y)).mp (neg_ne_zero_of_ne_zero hy), hmul_neg y⟩))
    · refine .inr (.inr (.inr ⟨mt (hmul_eq_zero y).mp hy, mt (hmul_eq_zero z).mp hz,
        fun h ↦ hne (hmul_inj (h.trans (hmul_neg y).symm)), ?_⟩))
      rcases hu with rfl | rfl | hu
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (by simp only [val_mul, hu, mul_add]))]
  · intro hw
    refine ⟨x⁻¹ * w, ?_, mul_inv_cancel_left₀ hx w⟩
    rw [mem_hadd_iff] at hw ⊢
    rcases hw with ⟨hxy, hwz⟩ | ⟨hxz, hwy⟩ | ⟨hxy, hxz, heq⟩ | ⟨hxy, hxz, hne, hw⟩
    · exact .inl ⟨(hmul_eq_zero y).mp hxy, by rw [hwz, inv_mul_cancel_left₀ hx z]⟩
    · exact .inr (.inl ⟨(hmul_eq_zero z).mp hxz, by rw [hwy, inv_mul_cancel_left₀ hx y]⟩)
    · exact .inr (.inr (.inl ⟨fun h ↦ hxy ((hmul_eq_zero y).mpr h),
        fun h ↦ hxz ((hmul_eq_zero z).mpr h), hmul_inj (heq.trans (hmul_neg y).symm)⟩))
    · refine .inr (.inr (.inr ⟨fun h ↦ hxy ((hmul_eq_zero y).mpr h),
        fun h ↦ hxz ((hmul_eq_zero z).mpr h), fun h ↦ hne (by rw [h, hmul_neg]), ?_⟩))
      rcases hw with rfl | rfl | hw
      · exact .inl (inv_mul_cancel_left₀ hx y)
      · exact .inr (.inl (inv_mul_cancel_left₀ hx z))
      · have hxval : x.val ≠ 0 := fun h ↦ hx (MassourosHyperfield.ext h)
        exact .inr (.inr (by
          change x.val⁻¹ * w.val = y.val + z.val
          rw [hw, val_mul, val_mul, ← mul_add, inv_mul_cancel_left₀ hxval]))

/-- Right distributivity of multiplication over hyperaddition on `MassourosHyperfield F`. -/
theorem hadd_mul (x y z : MassourosHyperfield F) :
    (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) :=
  hadd_mul_of_comm_mul_hadd mul_hadd x y z

/-- Every field `F` defines a `KrasnerHyperfield` structure on `MassourosHyperfield F`. -/
instance instKrasnerHyperfield : KrasnerHyperfield (MassourosHyperfield F) where
  hadd_nonempty := hadd_nonempty
  hadd_assoc := hadd_assoc
  zero_hadd := zero_hadd
  hadd_zero := hadd_zero
  mem_hadd_rev := mem_hadd_rev
  hadd_comm := hadd_comm
  mul_hadd := mul_hadd
  hadd_mul := hadd_mul

end FieldHyperAdd

end MassourosHyperfield

/-! ### Section 2: Weak Hyperfield on `WithZero G` -/

/-- Type wrapper equipping `WithZero G` with the weak Krasner hyperfield structure
(`-x = x`, `x + x = univ` for `x ≠ 0`, and `x + y = {x, y}` for distinct nonzero `x ≠ y`). -/
@[ext] structure WeakHyperfield (G : Type*) where
  /-- Underlying value in `WithZero G`. -/
  val : WithZero G

namespace WeakHyperfield

section EquivAndCard
variable {G : Type*}

/-- Canonical bijection `WeakHyperfield G ≃ WithZero G`. -/
def equiv : WeakHyperfield G ≃ WithZero G :=
  ⟨WeakHyperfield.val, WeakHyperfield.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `WeakHyperfield.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : WeakHyperfield G) : equiv x = x.val := rfl

/-- Inverse evaluation of `WeakHyperfield.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (a : WithZero G) : equiv.symm a = ⟨a⟩ := rfl

/-- Canonical bijection `WeakHyperfield G ≃ Option G`. -/
def equivOption : WeakHyperfield G ≃ Option G where
  toFun x := WithZero.recZeroCoe none some x.val
  invFun o := ⟨Option.elim o 0 WithZero.coe⟩
  left_inv x := by cases x with | mk v => induction v using WithZero.recZeroCoe <;> rfl
  right_inv o := by cases o <;> rfl

/-- `WeakHyperfield G` inherits `Fintype` from `Option G` whenever `Fintype G` holds. -/
instance instFintype [Fintype G] : Fintype (WeakHyperfield G) :=
  Fintype.ofEquiv (Option G) equivOption.symm

/-- Cardinality of a finite weak hyperfield: `Fintype.card (WeakHyperfield G) = Fintype.card G + 1`.
-/
@[simp] theorem Fintype.card_eq_succ [Fintype G] :
    Fintype.card (WeakHyperfield G) = Fintype.card G + 1 :=
  (Fintype.card_congr equivOption).trans Fintype.card_option

end EquivAndCard

section Ops
variable {G : Type*}

/-- Zero element `⟨0⟩` of `WeakHyperfield G`. -/
instance instZero : Zero (WeakHyperfield G) := ⟨⟨0⟩⟩

/-- Multiplicative identity `⟨1⟩` of `WeakHyperfield G`. -/
instance instOne [One G] : One (WeakHyperfield G) := ⟨⟨1⟩⟩

/-- Self-inverse negation `-x = x` on `WeakHyperfield G`. -/
instance instNeg : Neg (WeakHyperfield G) := ⟨fun x ↦ x⟩

/-- Multiplicative inversion on `WeakHyperfield G`. -/
instance instInv [Inv G] : Inv (WeakHyperfield G) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Division on `WeakHyperfield G`. -/
instance instDiv [Div G] : Div (WeakHyperfield G) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩

/-- Multiplication on `WeakHyperfield G`. -/
instance instMul [Mul G] : Mul (WeakHyperfield G) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- `WeakHyperfield G` is nontrivial whenever `One G` holds. -/
instance instNontrivial [One G] : Nontrivial (WeakHyperfield G) :=
  ⟨⟨0, 1, fun h ↦ WithZero.zero_ne_coe (congrArg WeakHyperfield.val h)⟩⟩

/-- Evaluation of `WeakHyperfield.equivOption` at `0`. -/
@[simp, grind =] theorem equivOption_zero (G : Type*) :
    equivOption (0 : WeakHyperfield G) = none := rfl

/-- Evaluation of `WeakHyperfield.equivOption` at a nonzero wrapped element. -/
@[simp, grind =] theorem equivOption_coe (g : G) :
    equivOption (⟨(g : WithZero G)⟩ : WeakHyperfield G) = some g := rfl

/-- Inverse evaluation of `WeakHyperfield.equivOption` at `none`. -/
@[simp, grind =] theorem equivOption_symm_none (G : Type*) :
    equivOption.symm (none : Option G) = 0 := rfl

/-- Inverse evaluation of `WeakHyperfield.equivOption` at `some g`. -/
@[simp, grind =] theorem equivOption_symm_some (g : G) :
    equivOption.symm (some g) = ⟨(g : WithZero G)⟩ := rfl

/-- Underlying value of `0 : WeakHyperfield G`. -/
@[simp, grind =] theorem val_zero : (0 : WeakHyperfield G).val = 0 := rfl

/-- Underlying value of `1 : WeakHyperfield G`. -/
@[simp, grind =] theorem val_one [One G] : (1 : WeakHyperfield G).val = 1 := rfl

/-- Self-inverse negation `-x = x` on `WeakHyperfield G`. -/
@[simp, grind =] theorem neg_eq_self (x : WeakHyperfield G) : -x = x := rfl

/-- Underlying value of `x⁻¹` in `WeakHyperfield G`. -/
@[simp, grind =] theorem val_inv [Inv G] (x : WeakHyperfield G) : x⁻¹.val = x.val⁻¹ := rfl

/-- Underlying value of `x / y` in `WeakHyperfield G`. -/
@[simp, grind =] theorem val_div [Div G] (x y : WeakHyperfield G) :
    (x / y).val = x.val / y.val := rfl

/-- Underlying value of `x * y` in `WeakHyperfield G`. -/
@[simp, grind =] theorem val_mul [Mul G] (x y : WeakHyperfield G) :
    (x * y).val = x.val * y.val := rfl

/-- Wrapping `0 : WithZero G` yields `0 : WeakHyperfield G`. -/
@[simp, grind =] theorem mk_zero : (⟨0⟩ : WeakHyperfield G) = 0 := rfl

/-- Wrapping `1 : WithZero G` yields `1 : WeakHyperfield G`. -/
@[simp, grind =] theorem mk_one [One G] : (⟨1⟩ : WeakHyperfield G) = 1 := rfl

/-- Wrapping `a⁻¹` yields `⟨a⟩⁻¹` in `WeakHyperfield G`. -/
@[simp, grind =] theorem mk_inv [Inv G] (a : WithZero G) : (⟨a⁻¹⟩ : WeakHyperfield G) = ⟨a⟩⁻¹ := rfl

/-- Wrapping `a / b` yields `⟨a⟩ / ⟨b⟩` in `WeakHyperfield G`. -/
@[simp, grind =] theorem mk_div [Div G] (a b : WithZero G) :
    (⟨a / b⟩ : WeakHyperfield G) = ⟨a⟩ / ⟨b⟩ := rfl

/-- Wrapping `a * b` yields `⟨a⟩ * ⟨b⟩` in `WeakHyperfield G`. -/
@[simp, grind =] theorem mk_mul [Mul G] (a b : WithZero G) :
    (⟨a * b⟩ : WeakHyperfield G) = ⟨a⟩ * ⟨b⟩ := rfl

/-- `CommGroupWithZero` instance on `WeakHyperfield G` inherited from `WithZero G`. -/
instance instCommGroupWithZero [CommGroup G] : CommGroupWithZero (WeakHyperfield G) where
  mul_assoc a b c := WeakHyperfield.ext (mul_assoc a.val b.val c.val)
  one_mul a := WeakHyperfield.ext (one_mul a.val)
  mul_one a := WeakHyperfield.ext (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := WeakHyperfield.ext (pow_zero a.val)
  npow_succ n a := WeakHyperfield.ext (pow_succ a.val n)
  mul_comm a b := WeakHyperfield.ext (mul_comm a.val b.val)
  zero_mul a := WeakHyperfield.ext (zero_mul a.val)
  mul_zero a := WeakHyperfield.ext (mul_zero a.val)
  div_eq_mul_inv a b := WeakHyperfield.ext (div_eq_mul_inv a.val b.val)
  zpow n a := ⟨a.val ^ n⟩
  zpow_zero' a := WeakHyperfield.ext (DivInvMonoid.zpow_zero' a.val)
  zpow_succ' n a := WeakHyperfield.ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := WeakHyperfield.ext (DivInvMonoid.zpow_neg' n a.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg WeakHyperfield.val h)⟩
  inv_zero := WeakHyperfield.ext inv_zero
  mul_inv_cancel _ ha :=
    WeakHyperfield.ext (mul_inv_cancel₀ (fun h ↦ ha (WeakHyperfield.ext h)))

end Ops

section HyperAddAPI
variable {G : Type*}

/-- Weak hyperaddition on `WeakHyperfield G`, defined without `[DecidableEq G]`: `0 + y = {y}`,
`x + 0 = {x}`, `x + x = Set.univ` (`x ≠ 0`), and `x + y = {x, y}` (`x ≠ 0`, `y ≠ 0`, `x ≠ y`).
-/
instance instHyperAdd : HyperAdd (WeakHyperfield G) where
  hadd x y :=
    {z | (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ x = y) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (z = x ∨ z = y))}

/-- Definitional unfolding of `HyperAdd.hadd` on `WeakHyperfield G`. -/
lemma hadd_def (x y : WeakHyperfield G) :
    HyperAdd.hadd x y =
      {z | (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ x = y) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (z = x ∨ z = y))} := rfl

/-- Membership characterization for `HyperAdd.hadd` on `WeakHyperfield G`. -/
@[simp, grind =] theorem mem_hadd_iff {x y z : WeakHyperfield G} :
    z ∈ HyperAdd.hadd x y ↔
      (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ x = y) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (z = x ∨ z = y)) :=
  Iff.rfl

/-- Left scalar identity `0 + x = {x}` in `WeakHyperfield G`. -/
theorem zero_hadd (x : WeakHyperfield G) : HyperAdd.hadd 0 x = {x} := by
  ext z; rw [mem_hadd_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h₁, h₂⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact h₂.trans h₁.symm
    · exact (h rfl).elim
    · exact (h rfl).elim
  · exact fun h ↦ .inl ⟨rfl, h⟩

/-- Right scalar identity `x + 0 = {x}` in `WeakHyperfield G`. -/
theorem hadd_zero (x : WeakHyperfield G) : HyperAdd.hadd x 0 = {x} := by
  ext z; rw [mem_hadd_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨_, h⟩ | ⟨hx, h⟩ | ⟨_, h, _⟩)
    · exact h₂.trans h₁.symm
    · exact h
    · exact (hx h).elim
    · exact (h rfl).elim
  · exact fun h ↦ .inr (.inl ⟨rfl, h⟩)

/-- For any nonzero element `x : WeakHyperfield G`, `x + x = Set.univ`. -/
theorem hadd_self_of_ne_zero {x : WeakHyperfield G} (hx : x ≠ 0) :
    HyperAdd.hadd x x = Set.univ := by
  ext z; rw [mem_hadd_iff]; exact ⟨fun _ ↦ trivial, fun _ ↦ .inr (.inr (.inl ⟨hx, rfl⟩))⟩

/-- For distinct nonzero elements `x, y : WeakHyperfield G`, `x + y = {x, y}`. -/
theorem hadd_of_ne_zero_of_ne {x y : WeakHyperfield G} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    HyperAdd.hadd x y = {x, y} := by
  ext z; rw [mem_hadd_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, hz⟩)
    · exact (hx h).elim
    · exact (hy h).elim
    · exact (hne h).elim
    · exact hz
  · exact fun hz ↦ .inr (.inr (.inr ⟨hx, hy, hne, hz⟩))

/-- Commutativity of hyperaddition on `WeakHyperfield G`. -/
theorem hadd_comm (x y : WeakHyperfield G) :
    HyperAdd.hadd x y = HyperAdd.hadd y x := by
  have hsub : ∀ a b : WeakHyperfield G, HyperAdd.hadd a b ⊆ HyperAdd.hadd b a := by
    rintro a b z (h | h | ⟨ha, rfl⟩ | ⟨ha, hb, hne, hz⟩)
    exacts [.inr (.inl h), .inl h, .inr (.inr (.inl ⟨ha, rfl⟩)),
      .inr (.inr (.inr ⟨hb, ha, hne.symm, hz.symm⟩))]
  exact Set.Subset.antisymm (hsub x y) (hsub y x)

/-- Nonemptiness of every binary hypersum on `WeakHyperfield G`. -/
theorem hadd_nonempty (x y : WeakHyperfield G) : (HyperAdd.hadd x y).Nonempty := by
  by_cases hx : x = 0; · subst hx; exact ⟨y, by rw [zero_hadd]; rfl⟩
  by_cases hy : y = 0; · subst hy; exact ⟨x, by rw [hadd_zero]; rfl⟩
  by_cases heq : x = y
  · subst heq; exact ⟨0, by rw [hadd_self_of_ne_zero hx]; trivial⟩
  · exact ⟨x, by rw [hadd_of_ne_zero_of_ne hx hy heq]; simp⟩

private lemma left_mem_hadd_of_ne_zero {x y : WeakHyperfield G} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ∈ HyperAdd.hadd x y := by
  by_cases heq : x = y
  · subst heq; rw [hadd_self_of_ne_zero hx]; trivial
  · rw [hadd_of_ne_zero_of_ne hx hy heq]; simp

private lemma right_mem_hadd_of_ne_zero {x y : WeakHyperfield G} (hx : x ≠ 0) (hy : y ≠ 0) :
    y ∈ HyperAdd.hadd x y := by
  rw [hadd_comm]; exact left_mem_hadd_of_ne_zero hy hx

/-- Associativity of hyperaddition on `WeakHyperfield G`. -/
theorem hadd_assoc (a b c : WeakHyperfield G) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  by_cases ha : a = 0; · exact hadd_assoc_of_zero zero_hadd hadd_zero (.inl ha)
  by_cases hb : b = 0; · exact hadd_assoc_of_zero zero_hadd hadd_zero (.inr (.inl hb))
  by_cases hc : c = 0; · exact hadd_assoc_of_zero zero_hadd hadd_zero (.inr (.inr hc))
  by_cases hab : a = b
  · exact (haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c
        (by rw [hab, hadd_self_of_ne_zero hb]; trivial) (hadd_self_of_ne_zero hc)).trans
      (haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c)
        (by rw [hab]; exact left_mem_hadd_of_ne_zero hb hc) (hadd_self_of_ne_zero ha)).symm
  by_cases hbc : b = c
  · exact (haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c
        (by rw [← hbc]; exact right_mem_hadd_of_ne_zero ha hb) (hadd_self_of_ne_zero hc)).trans
      (haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c)
        (by rw [hbc, hadd_self_of_ne_zero hc]; trivial) (hadd_self_of_ne_zero ha)).symm
  by_cases hac : a = c
  · exact (haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c
        (by rw [← hac]; exact left_mem_hadd_of_ne_zero ha hb) (hadd_self_of_ne_zero hc)).trans
      (haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c)
        (by rw [hac]; exact right_mem_hadd_of_ne_zero hb hc) (hadd_self_of_ne_zero ha)).symm
  ext z
  simp only [mem_haddRight_iff, mem_haddLeft_iff, hadd_of_ne_zero_of_ne ha hb hab,
    hadd_of_ne_zero_of_ne hb hc hbc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, hua | hub, hzu⟩
    · rw [hua, hadd_of_ne_zero_of_ne ha hc hac] at hzu
      rcases hzu with hza | hzc
      · rw [hza]; exact ⟨b, .inl rfl, left_mem_hadd_of_ne_zero ha hb⟩
      · rw [hzc]; exact ⟨c, .inr rfl, right_mem_hadd_of_ne_zero ha hc⟩
    · rw [hub, hadd_of_ne_zero_of_ne hb hc hbc] at hzu
      rcases hzu with hzb | hzc
      · rw [hzb]; exact ⟨b, .inl rfl, right_mem_hadd_of_ne_zero ha hb⟩
      · rw [hzc]; exact ⟨c, .inr rfl, right_mem_hadd_of_ne_zero ha hc⟩
  · rintro ⟨v, hvb | hvc, hzv⟩
    · rw [hvb, hadd_of_ne_zero_of_ne ha hb hab] at hzv
      rcases hzv with hza | hzb
      · rw [hza]; exact ⟨a, .inl rfl, left_mem_hadd_of_ne_zero ha hc⟩
      · rw [hzb]; exact ⟨b, .inr rfl, left_mem_hadd_of_ne_zero hb hc⟩
    · rw [hvc, hadd_of_ne_zero_of_ne ha hc hac] at hzv
      rcases hzv with hza | hzc
      · rw [hza]; exact ⟨a, .inl rfl, left_mem_hadd_of_ne_zero ha hc⟩
      · rw [hzc]; exact ⟨a, .inl rfl, right_mem_hadd_of_ne_zero ha hc⟩

private lemma mem_hadd_rev_left {x y z : WeakHyperfield G} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) := by
  rw [neg_eq_self]
  rw [mem_hadd_iff] at hz
  rcases hz with ⟨rfl, hzy⟩ | ⟨rfl, hzx⟩ | ⟨hx, rfl⟩ | ⟨hx, hy, _, rfl | rfl⟩
  · rw [hzy]
    by_cases hy0 : y = 0
    · subst hy0; rw [zero_hadd]; rfl
    · rw [hadd_self_of_ne_zero hy0]; trivial
  · rw [hzx, hadd_zero]; rfl
  · by_cases hz0 : z = 0
    · subst hz0; rw [zero_hadd]; rfl
    · exact right_mem_hadd_of_ne_zero hz0 hx
  · exact left_mem_hadd_of_ne_zero hx hy
  · rw [hadd_self_of_ne_zero hy]; trivial

/-- Reversibility of hyperaddition on `WeakHyperfield G`. -/
theorem mem_hadd_rev {x y z : WeakHyperfield G} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) ∧ y ∈ HyperAdd.hadd (-x) z :=
  ⟨mem_hadd_rev_left hz, by rw [hadd_comm] at hz ⊢; exact mem_hadd_rev_left hz⟩

end HyperAddAPI

section HyperfieldInstance
variable {G : Type*} [CommGroup G]

/-- Left distributivity of multiplication over hyperaddition on `WeakHyperfield G`. -/
theorem mul_hadd (x y z : WeakHyperfield G) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  by_cases hx : x = 0
  · subst hx; exact mul_hadd_zero_of_nonempty hadd_nonempty zero_hadd y z
  have hmul_inj : Function.Injective (x * ·) := mul_right_injective₀ hx
  have hmul_eq_zero : ∀ u : WeakHyperfield G, x * u = 0 ↔ u = 0 := fun u ↦ by
    simp [mul_eq_zero, hx]
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_hadd_iff] at hu ⊢
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, hz, hne, hu⟩
    · exact .inl ⟨by simp, rfl⟩
    · exact .inr (.inl ⟨by simp, rfl⟩)
    · exact .inr (.inr (.inl ⟨mt (hmul_eq_zero y).mp hy, rfl⟩))
    · refine .inr (.inr (.inr ⟨mt (hmul_eq_zero y).mp hy, mt (hmul_eq_zero z).mp hz,
        fun h ↦ hne (hmul_inj h), ?_⟩))
      rcases hu with rfl | rfl
      exacts [.inl rfl, .inr rfl]
  · intro hw
    refine ⟨x⁻¹ * w, ?_, mul_inv_cancel_left₀ hx w⟩
    rw [mem_hadd_iff] at hw ⊢
    rcases hw with ⟨hxy, hwz⟩ | ⟨hxz, hwy⟩ | ⟨hxy, heq⟩ | ⟨hxy, hxz, hne, hw⟩
    · exact .inl ⟨(hmul_eq_zero y).mp hxy, by rw [hwz, inv_mul_cancel_left₀ hx z]⟩
    · exact .inr (.inl ⟨(hmul_eq_zero z).mp hxz, by rw [hwy, inv_mul_cancel_left₀ hx y]⟩)
    · exact .inr (.inr (.inl ⟨fun h ↦ hxy ((hmul_eq_zero y).mpr h), hmul_inj heq⟩))
    · refine .inr (.inr (.inr ⟨fun h ↦ hxy ((hmul_eq_zero y).mpr h),
        fun h ↦ hxz ((hmul_eq_zero z).mpr h), fun h ↦ hne (congrArg (x * ·) h), ?_⟩))
      rcases hw with rfl | rfl
      exacts [.inl (inv_mul_cancel_left₀ hx y), .inr (inv_mul_cancel_left₀ hx z)]

/-- Right distributivity of multiplication over hyperaddition on `WeakHyperfield G`. -/
theorem hadd_mul (x y z : WeakHyperfield G) :
    (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) :=
  hadd_mul_of_comm_mul_hadd mul_hadd x y z

/-- Every commutative group `G` defines a `KrasnerHyperfield` on `WeakHyperfield G`. -/
instance instKrasnerHyperfield : KrasnerHyperfield (WeakHyperfield G) where
  hadd_nonempty := hadd_nonempty
  hadd_assoc := hadd_assoc
  zero_hadd := zero_hadd
  hadd_zero := hadd_zero
  mem_hadd_rev := mem_hadd_rev
  hadd_comm := hadd_comm
  mul_hadd := mul_hadd
  hadd_mul := hadd_mul

end HyperfieldInstance

end WeakHyperfield

/-! ### Section 3: Full-Nonzero Hyperfield on `WithZero G` and Separation Theorem -/

/-- Type wrapper equipping `WithZero G` with the full-nonzero Krasner hyperfield structure
(`-x = x`, `x + x = univ` for `x ≠ 0`, and `x + y = {z | z ≠ 0}` for distinct nonzero `x ≠ y`). -/
@[ext] structure FullNonzeroHyperfield (G : Type*) where
  /-- Underlying value in `WithZero G`. -/
  val : WithZero G

namespace FullNonzeroHyperfield

section EquivAndCard
variable {G : Type*}

/-- Canonical bijection `FullNonzeroHyperfield G ≃ WithZero G`. -/
def equiv : FullNonzeroHyperfield G ≃ WithZero G :=
  ⟨FullNonzeroHyperfield.val, FullNonzeroHyperfield.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `FullNonzeroHyperfield.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : FullNonzeroHyperfield G) : equiv x = x.val := rfl

/-- Inverse evaluation of `FullNonzeroHyperfield.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (a : WithZero G) : equiv.symm a = ⟨a⟩ := rfl

/-- Canonical bijection `FullNonzeroHyperfield G ≃ Option G`. -/
def equivOption : FullNonzeroHyperfield G ≃ Option G where
  toFun x := WithZero.recZeroCoe none some x.val
  invFun o := ⟨Option.elim o 0 WithZero.coe⟩
  left_inv x := by cases x with | mk v => induction v using WithZero.recZeroCoe <;> rfl
  right_inv o := by cases o <;> rfl

/-- `FullNonzeroHyperfield G` inherits `Fintype` from `Option G` whenever `Fintype G` holds. -/
instance instFintype [Fintype G] : Fintype (FullNonzeroHyperfield G) :=
  Fintype.ofEquiv (Option G) equivOption.symm

/-- Cardinality of a finite full-nonzero hyperfield:
`Fintype.card (FullNonzeroHyperfield G) = Fintype.card G + 1`. -/
@[simp] theorem Fintype.card_eq_succ [Fintype G] :
    Fintype.card (FullNonzeroHyperfield G) = Fintype.card G + 1 :=
  (Fintype.card_congr equivOption).trans Fintype.card_option

end EquivAndCard

section Ops
variable {G : Type*}

/-- Zero element `⟨0⟩` of `FullNonzeroHyperfield G`. -/
instance instZero : Zero (FullNonzeroHyperfield G) := ⟨⟨0⟩⟩

/-- Multiplicative identity `⟨1⟩` of `FullNonzeroHyperfield G`. -/
instance instOne [One G] : One (FullNonzeroHyperfield G) := ⟨⟨1⟩⟩

/-- Self-inverse negation `-x = x` on `FullNonzeroHyperfield G`. -/
instance instNeg : Neg (FullNonzeroHyperfield G) := ⟨fun x ↦ x⟩

/-- Multiplicative inversion on `FullNonzeroHyperfield G`. -/
instance instInv [Inv G] : Inv (FullNonzeroHyperfield G) := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Division on `FullNonzeroHyperfield G`. -/
instance instDiv [Div G] : Div (FullNonzeroHyperfield G) := ⟨fun x y ↦ ⟨x.val / y.val⟩⟩

/-- Multiplication on `FullNonzeroHyperfield G`. -/
instance instMul [Mul G] : Mul (FullNonzeroHyperfield G) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- `FullNonzeroHyperfield G` is nontrivial whenever `One G` holds. -/
instance instNontrivial [One G] : Nontrivial (FullNonzeroHyperfield G) :=
  ⟨⟨0, 1, fun h ↦ WithZero.zero_ne_coe (congrArg FullNonzeroHyperfield.val h)⟩⟩

/-- Evaluation of `FullNonzeroHyperfield.equivOption` at `0`. -/
@[simp, grind =] theorem equivOption_zero (G : Type*) :
    equivOption (0 : FullNonzeroHyperfield G) = none := rfl

/-- Evaluation of `FullNonzeroHyperfield.equivOption` at a nonzero wrapped element. -/
@[simp, grind =] theorem equivOption_coe (g : G) :
    equivOption (⟨(g : WithZero G)⟩ : FullNonzeroHyperfield G) = some g := rfl

/-- Inverse evaluation of `FullNonzeroHyperfield.equivOption` at `none`. -/
@[simp, grind =] theorem equivOption_symm_none (G : Type*) :
    equivOption.symm (none : Option G) = 0 := rfl

/-- Inverse evaluation of `FullNonzeroHyperfield.equivOption` at `some g`. -/
@[simp, grind =] theorem equivOption_symm_some (g : G) :
    equivOption.symm (some g) = ⟨(g : WithZero G)⟩ := rfl

/-- Underlying value of `0 : FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem val_zero : (0 : FullNonzeroHyperfield G).val = 0 := rfl

/-- Underlying value of `1 : FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem val_one [One G] : (1 : FullNonzeroHyperfield G).val = 1 := rfl

/-- Self-inverse negation `-x = x` on `FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem neg_eq_self (x : FullNonzeroHyperfield G) : -x = x := rfl

/-- Underlying value of `x⁻¹` in `FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem val_inv [Inv G] (x : FullNonzeroHyperfield G) : x⁻¹.val = x.val⁻¹ := rfl

/-- Underlying value of `x / y` in `FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem val_div [Div G] (x y : FullNonzeroHyperfield G) :
    (x / y).val = x.val / y.val := rfl

/-- Underlying value of `x * y` in `FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem val_mul [Mul G] (x y : FullNonzeroHyperfield G) :
    (x * y).val = x.val * y.val := rfl

/-- Wrapping `0 : WithZero G` yields `0 : FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem mk_zero : (⟨0⟩ : FullNonzeroHyperfield G) = 0 := rfl

/-- Wrapping `1 : WithZero G` yields `1 : FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem mk_one [One G] : (⟨1⟩ : FullNonzeroHyperfield G) = 1 := rfl

/-- Wrapping `a⁻¹` yields `⟨a⟩⁻¹` in `FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem mk_inv [Inv G] (a : WithZero G) :
    (⟨a⁻¹⟩ : FullNonzeroHyperfield G) = ⟨a⟩⁻¹ := rfl

/-- Wrapping `a / b` yields `⟨a⟩ / ⟨b⟩` in `FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem mk_div [Div G] (a b : WithZero G) :
    (⟨a / b⟩ : FullNonzeroHyperfield G) = ⟨a⟩ / ⟨b⟩ := rfl

/-- Wrapping `a * b` yields `⟨a⟩ * ⟨b⟩` in `FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem mk_mul [Mul G] (a b : WithZero G) :
    (⟨a * b⟩ : FullNonzeroHyperfield G) = ⟨a⟩ * ⟨b⟩ := rfl

/-- `CommGroupWithZero` instance on `FullNonzeroHyperfield G` inherited from `WithZero G`. -/
instance instCommGroupWithZero [CommGroup G] : CommGroupWithZero (FullNonzeroHyperfield G) where
  mul_assoc a b c := FullNonzeroHyperfield.ext (mul_assoc a.val b.val c.val)
  one_mul a := FullNonzeroHyperfield.ext (one_mul a.val)
  mul_one a := FullNonzeroHyperfield.ext (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := FullNonzeroHyperfield.ext (pow_zero a.val)
  npow_succ n a := FullNonzeroHyperfield.ext (pow_succ a.val n)
  mul_comm a b := FullNonzeroHyperfield.ext (mul_comm a.val b.val)
  zero_mul a := FullNonzeroHyperfield.ext (zero_mul a.val)
  mul_zero a := FullNonzeroHyperfield.ext (mul_zero a.val)
  div_eq_mul_inv a b := FullNonzeroHyperfield.ext (div_eq_mul_inv a.val b.val)
  zpow n a := ⟨a.val ^ n⟩
  zpow_zero' a := FullNonzeroHyperfield.ext (DivInvMonoid.zpow_zero' a.val)
  zpow_succ' n a := FullNonzeroHyperfield.ext (DivInvMonoid.zpow_succ' n a.val)
  zpow_neg' n a := FullNonzeroHyperfield.ext (DivInvMonoid.zpow_neg' n a.val)
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg FullNonzeroHyperfield.val h)⟩
  inv_zero := FullNonzeroHyperfield.ext inv_zero
  mul_inv_cancel _ ha :=
    FullNonzeroHyperfield.ext (mul_inv_cancel₀ (fun h ↦ ha (FullNonzeroHyperfield.ext h)))

end Ops

section HyperAddAPI
variable {G : Type*}

/-- Full-nonzero hyperaddition on `FullNonzeroHyperfield G`, defined without `[DecidableEq G]`:
`0 + y = {y}`, `x + 0 = {x}`, `x + x = Set.univ` (`x ≠ 0`), and `x + y = {z | z ≠ 0}` for
distinct nonzero `x ≠ y`. -/
instance instHyperAdd : HyperAdd (FullNonzeroHyperfield G) where
  hadd x y :=
    {z | (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ x = y) ∨
      (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ z ≠ 0)}

/-- Definitional unfolding of `HyperAdd.hadd` on `FullNonzeroHyperfield G`. -/
lemma hadd_def (x y : FullNonzeroHyperfield G) :
    HyperAdd.hadd x y =
      {z | (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ x = y) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ z ≠ 0)} := rfl

/-- Membership characterization for `HyperAdd.hadd` on `FullNonzeroHyperfield G`. -/
@[simp, grind =] theorem mem_hadd_iff {x y z : FullNonzeroHyperfield G} :
    z ∈ HyperAdd.hadd x y ↔
      (x = 0 ∧ z = y) ∨ (y = 0 ∧ z = x) ∨ (x ≠ 0 ∧ x = y) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ z ≠ 0) :=
  Iff.rfl

/-- Left scalar identity `0 + x = {x}` in `FullNonzeroHyperfield G`. -/
theorem zero_hadd (x : FullNonzeroHyperfield G) : HyperAdd.hadd 0 x = {x} := by
  ext z; rw [mem_hadd_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h₁, h₂⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact h
    · exact h₂.trans h₁.symm
    · exact (h rfl).elim
    · exact (h rfl).elim
  · exact fun h ↦ .inl ⟨rfl, h⟩

/-- Right scalar identity `x + 0 = {x}` in `FullNonzeroHyperfield G`. -/
theorem hadd_zero (x : FullNonzeroHyperfield G) : HyperAdd.hadd x 0 = {x} := by
  ext z; rw [mem_hadd_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨_, h⟩ | ⟨hx, h⟩ | ⟨_, h, _⟩)
    · exact h₂.trans h₁.symm
    · exact h
    · exact (hx h).elim
    · exact (h rfl).elim
  · exact fun h ↦ .inr (.inl ⟨rfl, h⟩)

/-- For any nonzero element `x : FullNonzeroHyperfield G`, `x + x = Set.univ`. -/
theorem hadd_self_of_ne_zero {x : FullNonzeroHyperfield G} (hx : x ≠ 0) :
    HyperAdd.hadd x x = Set.univ := by
  ext z; rw [mem_hadd_iff]; exact ⟨fun _ ↦ trivial, fun _ ↦ .inr (.inr (.inl ⟨hx, rfl⟩))⟩

/-- For distinct nonzero elements `x, y : FullNonzeroHyperfield G`, `x + y = {z | z ≠ 0}`. -/
theorem hadd_of_ne_zero_of_ne {x y : FullNonzeroHyperfield G} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : x ≠ y) : HyperAdd.hadd x y = {z | z ≠ 0} := by
  ext z; rw [mem_hadd_iff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, hz⟩)
    · exact (hx h).elim
    · exact (hy h).elim
    · exact (hne h).elim
    · exact hz
  · exact fun hz ↦ .inr (.inr (.inr ⟨hx, hy, hne, hz⟩))

/-- Commutativity of hyperaddition on `FullNonzeroHyperfield G`. -/
theorem hadd_comm (x y : FullNonzeroHyperfield G) :
    HyperAdd.hadd x y = HyperAdd.hadd y x := by
  have hsub : ∀ a b : FullNonzeroHyperfield G, HyperAdd.hadd a b ⊆ HyperAdd.hadd b a := by
    rintro a b z (h | h | ⟨ha, rfl⟩ | ⟨ha, hb, hne, hz⟩)
    exacts [.inr (.inl h), .inl h, .inr (.inr (.inl ⟨ha, rfl⟩)),
      .inr (.inr (.inr ⟨hb, ha, hne.symm, hz⟩))]
  exact Set.Subset.antisymm (hsub x y) (hsub y x)

/-- Nonemptiness of every binary hypersum on `FullNonzeroHyperfield G`. -/
theorem hadd_nonempty (x y : FullNonzeroHyperfield G) : (HyperAdd.hadd x y).Nonempty := by
  by_cases hx : x = 0; · subst hx; exact ⟨y, by rw [zero_hadd]; rfl⟩
  by_cases hy : y = 0; · subst hy; exact ⟨x, by rw [hadd_zero]; rfl⟩
  by_cases heq : x = y
  · subst heq; exact ⟨0, by rw [hadd_self_of_ne_zero hx]; trivial⟩
  · exact ⟨x, by rw [hadd_of_ne_zero_of_ne hx hy heq]; exact hx⟩

private lemma left_mem_hadd_of_ne_zero {x y : FullNonzeroHyperfield G} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ∈ HyperAdd.hadd x y := by
  by_cases heq : x = y
  · subst heq; rw [hadd_self_of_ne_zero hx]; trivial
  · rw [hadd_of_ne_zero_of_ne hx hy heq]; exact hx

private lemma right_mem_hadd_of_ne_zero {x y : FullNonzeroHyperfield G} (hx : x ≠ 0) (hy : y ≠ 0) :
    y ∈ HyperAdd.hadd x y := by
  rw [hadd_comm]; exact left_mem_hadd_of_ne_zero hy hx

/-- Associativity of hyperaddition on `FullNonzeroHyperfield G`. -/
theorem hadd_assoc (a b c : FullNonzeroHyperfield G) :
    haddRight (HyperAdd.hadd a b) c = haddLeft a (HyperAdd.hadd b c) := by
  by_cases ha : a = 0; · exact hadd_assoc_of_zero zero_hadd hadd_zero (.inl ha)
  by_cases hb : b = 0; · exact hadd_assoc_of_zero zero_hadd hadd_zero (.inr (.inl hb))
  by_cases hc : c = 0; · exact hadd_assoc_of_zero zero_hadd hadd_zero (.inr (.inr hc))
  by_cases hab : a = b
  · exact (haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c
        (by rw [hab, hadd_self_of_ne_zero hb]; trivial) (hadd_self_of_ne_zero hc)).trans
      (haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c)
        (by rw [hab]; exact left_mem_hadd_of_ne_zero hb hc) (hadd_self_of_ne_zero ha)).symm
  by_cases hbc : b = c
  · exact (haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c
        (by rw [← hbc]; exact right_mem_hadd_of_ne_zero ha hb) (hadd_self_of_ne_zero hc)).trans
      (haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c)
        (by rw [hbc, hadd_self_of_ne_zero hc]; trivial) (hadd_self_of_ne_zero ha)).symm
  exact (haddRight_eq_univ_of_mem_univ (HyperAdd.hadd a b) c
      (by rw [hadd_of_ne_zero_of_ne ha hb hab]; exact hc) (hadd_self_of_ne_zero hc)).trans
    (haddLeft_eq_univ_of_mem_univ a (HyperAdd.hadd b c)
      (by rw [hadd_of_ne_zero_of_ne hb hc hbc]; exact ha) (hadd_self_of_ne_zero ha)).symm

private lemma mem_hadd_rev_left {x y z : FullNonzeroHyperfield G} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) := by
  rw [neg_eq_self]
  rw [mem_hadd_iff] at hz
  rcases hz with ⟨rfl, hzy⟩ | ⟨rfl, hzx⟩ | ⟨hx, rfl⟩ | ⟨hx, hy, _, hz0⟩
  · rw [hzy]
    by_cases hy0 : y = 0
    · subst hy0; rw [zero_hadd]; rfl
    · rw [hadd_self_of_ne_zero hy0]; trivial
  · rw [hzx, hadd_zero]; rfl
  · by_cases hz0 : z = 0
    · subst hz0; rw [zero_hadd]; rfl
    · exact right_mem_hadd_of_ne_zero hz0 hx
  · by_cases hzy : z = y
    · subst hzy; rw [hadd_self_of_ne_zero hy]; trivial
    · rw [hadd_of_ne_zero_of_ne hz0 hy hzy]; exact hx

/-- Reversibility of hyperaddition on `FullNonzeroHyperfield G`. -/
theorem mem_hadd_rev {x y z : FullNonzeroHyperfield G} (hz : z ∈ HyperAdd.hadd x y) :
    x ∈ HyperAdd.hadd z (-y) ∧ y ∈ HyperAdd.hadd (-x) z :=
  ⟨mem_hadd_rev_left hz, by rw [hadd_comm] at hz ⊢; exact mem_hadd_rev_left hz⟩

end HyperAddAPI

section HyperfieldInstance
variable {G : Type*} [CommGroup G]

/-- Left distributivity of multiplication over hyperaddition on `FullNonzeroHyperfield G`. -/
theorem mul_hadd (x y z : FullNonzeroHyperfield G) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  by_cases hx : x = 0
  · subst hx; exact mul_hadd_zero_of_nonempty hadd_nonempty zero_hadd y z
  have hmul_inj : Function.Injective (x * ·) := mul_right_injective₀ hx
  have hmul_eq_zero : ∀ u : FullNonzeroHyperfield G, x * u = 0 ↔ u = 0 := fun u ↦ by
    simp [mul_eq_zero, hx]
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_hadd_iff] at hu ⊢
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, hz, hne, hu⟩
    · exact .inl ⟨by simp, rfl⟩
    · exact .inr (.inl ⟨by simp, rfl⟩)
    · exact .inr (.inr (.inl ⟨mt (hmul_eq_zero y).mp hy, rfl⟩))
    · exact .inr (.inr (.inr ⟨mt (hmul_eq_zero y).mp hy, mt (hmul_eq_zero z).mp hz,
        fun h ↦ hne (hmul_inj h), mt (hmul_eq_zero u).mp hu⟩))
  · intro hw
    refine ⟨x⁻¹ * w, ?_, mul_inv_cancel_left₀ hx w⟩
    rw [mem_hadd_iff] at hw ⊢
    rcases hw with ⟨hxy, hwz⟩ | ⟨hxz, hwy⟩ | ⟨hxy, heq⟩ | ⟨hxy, hxz, hne, hw0⟩
    · exact .inl ⟨(hmul_eq_zero y).mp hxy, by rw [hwz, inv_mul_cancel_left₀ hx z]⟩
    · exact .inr (.inl ⟨(hmul_eq_zero z).mp hxz, by rw [hwy, inv_mul_cancel_left₀ hx y]⟩)
    · exact .inr (.inr (.inl ⟨fun h ↦ hxy ((hmul_eq_zero y).mpr h), hmul_inj heq⟩))
    · exact .inr (.inr (.inr ⟨fun h ↦ hxy ((hmul_eq_zero y).mpr h),
        fun h ↦ hxz ((hmul_eq_zero z).mpr h), fun h ↦ hne (congrArg (x * ·) h),
        fun h ↦ hw0 (by rw [← mul_inv_cancel_left₀ hx w, h, mul_zero])⟩))

/-- Right distributivity of multiplication over hyperaddition on `FullNonzeroHyperfield G`. -/
theorem hadd_mul (x y z : FullNonzeroHyperfield G) :
    (· * z) '' HyperAdd.hadd x y = HyperAdd.hadd (x * z) (y * z) :=
  hadd_mul_of_comm_mul_hadd mul_hadd x y z

/-- Every commutative group `G` defines a `KrasnerHyperfield` on `FullNonzeroHyperfield G`. -/
instance instKrasnerHyperfield : KrasnerHyperfield (FullNonzeroHyperfield G) where
  hadd_nonempty := hadd_nonempty
  hadd_assoc := hadd_assoc
  zero_hadd := zero_hadd
  hadd_zero := hadd_zero
  mem_hadd_rev := mem_hadd_rev
  hadd_comm := hadd_comm
  mul_hadd := mul_hadd
  hadd_mul := hadd_mul

end HyperfieldInstance

end FullNonzeroHyperfield

namespace WeakHyperfield

/-- Whenever `G` is a finite commutative group with `3 ≤ Fintype.card G`, `WeakHyperfield G` and
`FullNonzeroHyperfield G` are non-isomorphic Krasner hyperfields of the same cardinality
`Fintype.card G + 1` (since `1 + g` has cardinality `2` in `WeakHyperfield G` versus
`Fintype.card G ≥ 3` in `FullNonzeroHyperfield G` for `g ≠ 0, 1`). -/
theorem isEmpty_krasnerEquiv_fullNonzeroHyperfield {G : Type*} [CommGroup G] [Fintype G]
    (hcard : 3 ≤ Fintype.card G) :
    IsEmpty (KrasnerEquiv (WeakHyperfield G) (FullNonzeroHyperfield G)) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  let g : WeakHyperfield G := ⟨(g₀ : WithZero G)⟩
  have hg0 : g ≠ 0 := fun h ↦ WithZero.coe_ne_zero (congrArg WeakHyperfield.val h)
  have hg1 : g ≠ 1 := fun h ↦ hg₀ (WithZero.coe_inj.mp (congrArg WeakHyperfield.val h))
  have himg : e '' HyperAdd.hadd (1 : WeakHyperfield G) g =
      HyperAdd.hadd (e 1) (e g) := e.image_hadd 1 g
  have h1g : HyperAdd.hadd (1 : WeakHyperfield G) g = {1, g} :=
    hadd_of_ne_zero_of_ne one_ne_zero hg0 hg1.symm
  have heg0 : e g ≠ 0 := fun h ↦ hg0 (EquivLike.injective e (h.trans e.map_zero.symm))
  have heg1 : e g ≠ 1 := fun h ↦ hg1 (EquivLike.injective e (h.trans e.map_one.symm))
  have hrhs : HyperAdd.hadd (e 1) (e g) = {z : FullNonzeroHyperfield G | z ≠ 0} := by
    rw [e.map_one]
    exact FullNonzeroHyperfield.hadd_of_ne_zero_of_ne one_ne_zero heg0 heg1.symm
  rw [h1g, hrhs, Set.image_pair, e.map_one] at himg
  have hsub : (Finset.univ : Finset (FullNonzeroHyperfield G)) ⊆ {0, 1, e g} := by
    intro z _
    by_cases hz : z = 0
    · subst hz; simp
    · have hzmem : z ∈ ({1, e g} : Set (FullNonzeroHyperfield G)) := by
        rw [himg]; exact hz
      rcases Set.mem_insert_iff.mp hzmem with rfl | hz'
      · simp
      · rw [Set.mem_singleton_iff] at hz'; subst hz'; simp
  have hle : Fintype.card (FullNonzeroHyperfield G) ≤ 3 :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
  rw [FullNonzeroHyperfield.Fintype.card_eq_succ] at hle
  omega

end WeakHyperfield

/-! ### Section 4: `KrasnerQuotient` Cardinality, Finite-Order Existence, and Non-Uniqueness -/

namespace KrasnerQuotient

/-- Equivalence identifying a field's Krasner quotient `KrasnerQuotient N` with
`Option (Fˣ ⧸ N)` by separating the zero coset `0` from nonzero unit cosets. -/
noncomputable def equivOptionQuotient {F : Type*} [Field F] (N : Subgroup Fˣ) :
    KrasnerQuotient N ≃ Option (Fˣ ⧸ N) :=
  let hdec := Classical.decEq F
  { toFun := Quotient.lift
      (fun x : F ↦ if hx : x = 0 then none else some (QuotientGroup.mk (Units.mk0 x hx)))
      fun x y ⟨u, hu, hy⟩ ↦ by
        subst hy
        by_cases hx : x = 0
        · simp [hx]
        · have hxu : x * (u : F) ≠ 0 := mul_ne_zero hx u.ne_zero
          simp only [hx, hxu, ↓reduceDIte, Option.some.injEq, QuotientGroup.eq]
          convert hu
          ext
          simp
    invFun := fun o ↦ Option.elim o (0 : KrasnerQuotient N)
      (Quotient.lift (fun u : Fˣ ↦ mk N (u : F)) fun u v huv ↦ by
        have huv' : u⁻¹ * v ∈ N := QuotientGroup.leftRel_apply.mp huv
        exact Quotient.sound ⟨u⁻¹ * v, huv', by simp⟩)
    left_inv := KrasnerQuotient.ind fun x ↦ by
      by_cases hx : x = 0
      · subst hx
        change Option.elim (if h : (0 : F) = 0 then none else
          some (QuotientGroup.mk (Units.mk0 0 h))) _ _ = mk N 0
        simp [mk_zero]
      · change Option.elim (if h : x = 0 then none else
            some (QuotientGroup.mk (Units.mk0 x h))) _ _ = mk N x
        simp only [hx, ↓reduceDIte, Option.elim_some]
        change mk N ((Units.mk0 x hx : Fˣ) : F) = mk N x
        rfl
    right_inv := fun o ↦ by
      cases o with
      | none =>
        change (if h : (0 : F) = 0 then none else
          some (QuotientGroup.mk (Units.mk0 0 h))) = none
        simp
      | some q =>
        refine QuotientGroup.induction_on q fun u ↦ ?_
        change (if h : (u : F) = 0 then none else
          some (QuotientGroup.mk (Units.mk0 (u : F) h))) = some (QuotientGroup.mk u)
        simp only [u.ne_zero, ↓reduceDIte, Option.some.injEq]
        congr 1; exact Units.ext rfl }

/-- `KrasnerQuotient.equivOptionQuotient` maps `0` to `none`. -/
@[simp, grind =] theorem equivOptionQuotient_zero {F : Type*} [Field F] (N : Subgroup Fˣ) :
    equivOptionQuotient N 0 = none := by
  let hdec := Classical.decEq F
  rw [← mk_zero N]
  change (if h : (0 : F) = 0 then none else
    some (QuotientGroup.mk (Units.mk0 0 h))) = none
  simp

/-- `KrasnerQuotient.equivOptionQuotient` maps the coset of a unit `u : Fˣ` to `some (u : Fˣ ⧸ N)`.
-/
@[simp, grind =] theorem equivOptionQuotient_mk_units {F : Type*} [Field F] (N : Subgroup Fˣ)
    (u : Fˣ) :
    equivOptionQuotient N (mk N (u : F)) = some (QuotientGroup.mk u) := by
  let hdec := Classical.decEq F
  change (if h : (u : F) = 0 then none else
    some (QuotientGroup.mk (Units.mk0 (u : F) h))) = some (QuotientGroup.mk u)
  simp [u.ne_zero]

/-- The inverse of `KrasnerQuotient.equivOptionQuotient` maps `none` to `0`. -/
@[simp, grind =] theorem equivOptionQuotient_symm_none {F : Type*} [Field F] (N : Subgroup Fˣ) :
    (equivOptionQuotient N).symm none = 0 := rfl

/-- The inverse of `KrasnerQuotient.equivOptionQuotient` maps `some (QuotientGroup.mk u)` to
`mk N (u : F)`. -/
@[simp, grind =] theorem equivOptionQuotient_symm_some {F : Type*} [Field F] (N : Subgroup Fˣ)
    (u : Fˣ) :
    (equivOptionQuotient N).symm (some (QuotientGroup.mk u)) = mk N (u : F) := rfl

/-- Cardinality formula for a Krasner quotient of a field `F` with finite quotient:
`Fintype.card (KrasnerQuotient N) = N.index + 1`. -/
theorem card_eq_index_add_one {F : Type*} [Field F] (N : Subgroup Fˣ)
    [Fintype (KrasnerQuotient N)] :
    Fintype.card (KrasnerQuotient N) = N.index + 1 := by
  classical
  have hfinQ : Fintype (Fˣ ⧸ N) := fintypeOfOptionEquiv (equivOptionQuotient N)
  calc
    Fintype.card (KrasnerQuotient N)
        = @Fintype.card (Option (Fˣ ⧸ N)) (@instFintypeOption _ hfinQ) :=
          Fintype.card_congr (equivOptionQuotient N)
    _ = @Fintype.card (Fˣ ⧸ N) hfinQ + 1 := @Fintype.card_option _ hfinQ
    _ = Nat.card (Fˣ ⧸ N) + 1 := by rw [@Fintype.card_eq_nat_card _ hfinQ]
    _ = N.index + 1 := by rw [Subgroup.index_eq_card]

/-- Realization of every finite order `n ≥ 2` as a Krasner quotient hyperfield `ZMod p / N` of a
prime finite field `ZMod p`, via Dirichlet's theorem on primes `p ≡ 1 [MOD (n - 1)]`. -/
theorem exists_finite_card_eq (n : ℕ) (hn : 2 ≤ n) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup (ZMod p)ˣ) (_ : Fintype (KrasnerQuotient N)),
      Fintype.card (KrasnerQuotient N) = n := by
  classical
  set m := n - 1
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 1 hm0 (Nat.coprime_one_left m)
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hm_dvd : m ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hmod.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcardU : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hordg : orderOf g = p - 1 := hg.trans hcardU
  let N : Subgroup (ZMod p)ˣ := Subgroup.zpowers (g ^ m)
  have hord_gm : orderOf (g ^ m) = (p - 1) / m := by
    rw [orderOf_pow_of_dvd hm0 (hordg ▸ hm_dvd), hordg]
  have hcardN : Nat.card N = (p - 1) / m := by
    rw [Nat.card_zpowers, hord_gm]
  have hq_pos : 0 < (p - 1) / m := by
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    exact Nat.div_pos (Nat.le_of_dvd hp1 hm_dvd) (Nat.pos_of_ne_zero hm0)
  have hmul : N.index * ((p - 1) / m) = m * ((p - 1) / m) := by
    calc
      N.index * ((p - 1) / m) = N.index * Nat.card N := by rw [hcardN]
      _ = Nat.card (ZMod p)ˣ := Subgroup.index_mul_card N
      _ = p - 1 := hcardU
      _ = m * ((p - 1) / m) := (Nat.mul_div_cancel' hm_dvd).symm
  have hindex : N.index = m := Nat.mul_right_cancel hq_pos hmul
  have hfinKQ : Fintype (KrasnerQuotient N) :=
    Fintype.ofEquiv _ (equivOptionQuotient N).symm
  refine ⟨p, hpFact, N, hfinKQ, ?_⟩
  rw [card_eq_index_add_one N, hindex]
  omega

end KrasnerQuotient

namespace KrasnerHyperfield

/-- Every finite integer order `n ≥ 2` is realized by a finite Krasner hyperfield, concretely
`WeakHyperfield (Multiplicative (ZMod (n - 1)))`. -/
theorem exists_finite_card_eq (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K : Type) (_ : Fintype K) (_ : KrasnerHyperfield K), Fintype.card K = n := by
  have hne : NeZero (n - 1) := ⟨by omega⟩
  refine ⟨WeakHyperfield (Multiplicative (ZMod (n - 1))), inferInstance, inferInstance, ?_⟩
  rw [WeakHyperfield.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card]
  omega

private lemma isEmpty_krasnerEquiv_discreteZMod_weakHyperfield (p : ℕ) [Fact p.Prime] :
    IsEmpty (KrasnerEquiv (DiscreteHyper (ZMod p))
      (WeakHyperfield (Multiplicative (ZMod (p - 1))))) := by
  refine ⟨fun e ↦ ?_⟩
  have hmem : (1 : WeakHyperfield (Multiplicative (ZMod (p - 1)))) ∈
      HyperAdd.hadd (1 : WeakHyperfield (Multiplicative (ZMod (p - 1)))) 1 := by
    rw [WeakHyperfield.hadd_self_of_ne_zero one_ne_zero]
    trivial
  have hback : e.symm 1 ∈
      e.symm '' HyperAdd.hadd (1 : WeakHyperfield (Multiplicative (ZMod (p - 1)))) 1 :=
    ⟨1, hmem, rfl⟩
  rw [e.symm.image_hadd, e.symm.map_one] at hback
  have h11 : HyperAdd.hadd (1 : DiscreteHyper (ZMod p)) 1 = {⟨(1 : ZMod p) + 1⟩} := rfl
  rw [h11, Set.mem_singleton_iff] at hback
  have hval : (1 : ZMod p) = 1 + 1 := congrArg DiscreteHyper.val hback
  have h01 : (0 : ZMod p) = 1 := by
    calc
      (0 : ZMod p) = 1 - 1 := (sub_self 1).symm
      _ = (1 + 1) - 1 := by rw [← hval]
      _ = 1 := add_sub_cancel_right 1 1
  exact zero_ne_one h01

/-- For every integer `n ≥ 2`, there exist at least two non-isomorphic finite Krasner hyperfields
of cardinality `n`. -/
theorem exists_nonIso_same_card (n : ℕ) (hn : 2 ≤ n) :
    ∃ (K₁ K₂ : Type) (_ : Fintype K₁) (_ : Fintype K₂)
      (_ : KrasnerHyperfield K₁) (_ : KrasnerHyperfield K₂),
      Fintype.card K₁ = n ∧ Fintype.card K₂ = n ∧ IsEmpty (KrasnerEquiv K₁ K₂) := by
  by_cases hn2 : n = 2
  · subst hn2
    have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let hfin2 : Fintype (DiscreteHyper (ZMod 2)) := Fintype.ofEquiv (ZMod 2) DiscreteHyper.equiv
    refine ⟨DiscreteHyper (ZMod 2), WeakHyperfield (Multiplicative (ZMod 1)),
      hfin2, inferInstance, inferInstance, inferInstance,
      ?_, ?_, isEmpty_krasnerEquiv_discreteZMod_weakHyperfield 2⟩
    · rw [@Fintype.card_congr _ _ hfin2 _ DiscreteHyper.equiv.symm, ZMod.card]
    · rw [WeakHyperfield.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card]
  · by_cases hn3 : n = 3
    · subst hn3
      have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      let hfin3 : Fintype (DiscreteHyper (ZMod 3)) := Fintype.ofEquiv (ZMod 3) DiscreteHyper.equiv
      refine ⟨DiscreteHyper (ZMod 3), WeakHyperfield (Multiplicative (ZMod 2)),
        hfin3, inferInstance, inferInstance, inferInstance,
        ?_, ?_, isEmpty_krasnerEquiv_discreteZMod_weakHyperfield 3⟩
      · rw [@Fintype.card_congr _ _ hfin3 _ DiscreteHyper.equiv.symm, ZMod.card]
      · rw [WeakHyperfield.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card]
    · have hn4 : 4 ≤ n := by omega
      have hne : NeZero (n - 1) := ⟨by omega⟩
      let G := Multiplicative (ZMod (n - 1))
      have hcardG : 3 ≤ Fintype.card G := by
        rw [Fintype.card_multiplicative, ZMod.card]
        omega
      refine ⟨WeakHyperfield G, FullNonzeroHyperfield G, inferInstance, inferInstance,
        inferInstance, inferInstance, ?_, ?_,
        WeakHyperfield.isEmpty_krasnerEquiv_fullNonzeroHyperfield hcardG⟩
      · rw [WeakHyperfield.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card]
        omega
      · rw [FullNonzeroHyperfield.Fintype.card_eq_succ, Fintype.card_multiplicative, ZMod.card]
        omega

end KrasnerHyperfield

end
