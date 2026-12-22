module

public import PaperLib.GroupTheory.Semigroup.LeftIdealCategory

/-!
# Normal Bands, Natural Partial Order, and the Yamada–Kimura Structure Theorem

This module develops the theory of normal bands (idempotent semigroups satisfying
$a b c a = a c b a$): equational calculus and permanence properties, the natural partial order
`Semigroup.BandOrder` and Green's relations on bands and normal bands, the Yamada–Kimura structure
theorem characterizing normal bands as strong semilattices of rectangular bands, and concrete
`[Nontrivial]` positive and negative separation witnesses.

## Main declarations

- `Semigroup.IsNormalBand`, `Semigroup.isNormalBand_iff`, `Semigroup.IsNormalBand.mul_self`,
  `Semigroup.IsNormalBand.isIdempotentElem`, `Semigroup.IsNormalBand.isRegular`,
  `Semigroup.instIsRegularSemigroupOfIsNormalBand`, `Semigroup.IsNormalBand.mul_middle_idem`,
  `Semigroup.IsNormalBand.mul_middle_comm`,
  `Semigroup.isNormalBand_iff_isBand_and_mul_middle_comm`, `MulEquiv.isNormalBand_iff`,
  `Semigroup.isNormalBand_mulOpposite_iff`, `Semigroup.IsRectangularBand.isNormalBand`,
  `Semigroup.IsLeftZeroSemigroup.isNormalBand`, `Semigroup.IsRightZeroSemigroup.isNormalBand`,
  `Semigroup.InfSemigroup.instIsNormalBand`, `Subsemigroup.isNormalBand`,
  `Semigroup.StrongSemilattice.isNormalBand_of_isRectangularBand`.
- `Semigroup.IsBand.regularLE_iff`, `Semigroup.IsBand.greenLLE_iff`,
  `Semigroup.IsBand.greenRLE_iff`, `Semigroup.IsBand.greenL_iff`,
  `Semigroup.IsBand.greenR_iff`, `Semigroup.BandOrder`, `Semigroup.toBandOrder`,
  `Semigroup.ofBandOrder`, `Semigroup.instPartialOrderBandOrder`,
  `Semigroup.bandOrder_le_iff_mul`, `Semigroup.IsNormalBand.regularLE_mul_left`,
  `Semigroup.IsNormalBand.regularLE_mul_right`, `Semigroup.IsNormalBand.regularLE_mul_mono`,
  `Semigroup.IsNormalBand.mul_eq_of_greenL`, `Semigroup.IsNormalBand.mul_eq_of_greenR`,
  `Semigroup.IsNormalBand.sandwich_iff_regularLE_mul`,
  `Semigroup.IsNormalBand.regularLE_of_sandwich_of_greenLLE`,
  `Semigroup.IsNormalBand.greenJLE_iff`, `Semigroup.IsNormalBand.greenJ_iff`,
  `Semigroup.IsNormalBand.greenJ_iff_greenD`,
  `Semigroup.IsNormalBand.eq_of_greenJ_of_regularLE`,
  `Semigroup.IsNormalBand.existsUnique_greenJ_mul_sandwich`.
- `Semigroup.greenJCon`, `Semigroup.GreenJQuotient`, `Semigroup.GreenJQuotient.mk`,
  `Semigroup.GreenJQuotient.instSemilatticeInf`, `Semigroup.greenJClassSubsemigroup`,
  `Semigroup.isRectangularBand_greenJClassSubsemigroup`,
  `Semigroup.isSemilatticePartition_greenJClassSubsemigroup`, `Semigroup.greenJConnectHom`,
  `Semigroup.greenJConnectHom_coe_eq_mul_mul`, `Semigroup.greenJStrongBundle`,
  `Semigroup.mul_eq_greenJConnectHom_mul`, `Semigroup.mulEquivStrongSemilattice`,
  `Semigroup.isNormalBand_tfae`,
  `Semigroup.isNormalBand_iff_exists_strongSemilattice_rectangularBand`.
- `Semigroup.TwoLevelNormalBand`, `Semigroup.twoLevelTop`, `Semigroup.twoLevelBot`,
  `Semigroup.instIsNormalBandTwoLevelNormalBand`, `Semigroup.instNontrivialTwoLevelNormalBand`,
  `Semigroup.not_isRectangularBand_twoLevelNormalBand`, `Semigroup.not_comm_twoLevelNormalBand`,
  `Semigroup.not_isLeftRegularBand_twoLevelNormalBand`,
  `Semigroup.not_isRightRegularBand_twoLevelNormalBand`,
  `Semigroup.isBand_withOne_rightZeroSemigroup_bool`,
  `Semigroup.isRightRegularBand_withOne_rightZeroSemigroup_bool`,
  `Semigroup.not_isNormalBand_withOne_rightZeroSemigroup_bool`.

## References

* C S Preenu, A R Rajan, K S Zeenath, *Partial Order in the Normal Category Arising from Normal
  Bands*, arXiv:2105.01135 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace Semigroup

/-! ### 1. Normal Band Class and Equational Calculus -/

section NormalBandClass

/-- Typeclass asserting that a semigroup $B$ is a *normal band*: every element is idempotent
($x^2 = x$) and multiplication satisfies the normality identity $a b c a = a c b a$. -/
class IsNormalBand (B : Type*) [Semigroup B] : Prop where
  /-- Every element of $B$ is idempotent ($x^2 = x$). -/
  isBand : IsBand B
  /-- Normality law: $a b c a = a c b a$ for all $a, b, c \in B$. -/
  mul_normal : ∀ a b c : B, a * b * c * a = a * c * b * a

/-- Characterization of `Semigroup.IsNormalBand` as an idempotent semigroup satisfying
$a b c a = a c b a$. -/
@[simp, grind =] theorem isNormalBand_iff {B : Type*} [Semigroup B] :
    IsNormalBand B ↔ IsBand B ∧ ∀ a b c : B, a * b * c * a = a * c * b * a :=
  ⟨fun h ↦ ⟨h.isBand, h.mul_normal⟩, fun ⟨hB, hN⟩ ↦ ⟨hB, hN⟩⟩

namespace IsNormalBand

/-- Every normal band is a von Neumann regular semigroup. -/
theorem isRegular (B : Type*) [Semigroup B] [IsNormalBand B] : IsRegular B :=
  fun a ↦ ⟨a, isInnerInverse_iff.mpr (by rw [IsNormalBand.isBand a, IsNormalBand.isBand a])⟩

section EquationalCalculus
variable {B : Type*} [Semigroup B] [IsNormalBand B]

/-- Idempotence in a normal band: $a^2 = a$. -/
@[simp, grind =]
theorem mul_self (a : B) : a * a = a := IsNormalBand.isBand a

/-- Every element of a normal band is idempotent. -/
theorem isIdempotentElem (a : B) : IsIdempotentElem a := mul_self a

/-- Middle idempotent absorption in a normal band: $a x a y a = a x y a$. -/
theorem mul_middle_idem (a x y : B) : a * x * a * y * a = a * x * y * a := by
  calc a * x * a * y * a
      = a * (x * a) * y * a := by rw [mul_assoc a x a]
    _ = a * y * (x * a) * a := mul_normal a (x * a) y
    _ = a * y * x * (a * a) := by simp only [mul_assoc]
    _ = a * y * x * a := by rw [mul_self]
    _ = a * x * y * a := mul_normal a y x

/-- Four-factor middle commutativity in a normal band: $a b c d = a c b d$. -/
theorem mul_middle_comm (a b c d : B) : a * b * c * d = a * c * b * d := by
  have hL : a * b * c * d * a = a * c * b * d * a := by
    calc a * b * c * d * a
        = a * (b * c) * d * a := by simp only [mul_assoc]
      _ = a * (b * c) * a * d * a := (mul_middle_idem a (b * c) d).symm
      _ = (a * b * c * a) * d * a := by simp only [mul_assoc]
      _ = (a * c * b * a) * d * a := by rw [mul_normal a b c]
      _ = a * (c * b) * a * d * a := by simp only [mul_assoc]
      _ = a * (c * b) * d * a := mul_middle_idem a (c * b) d
      _ = a * c * b * d * a := by simp only [mul_assoc]
  have hR : d * a * b * c * d = d * a * c * b * d := by
    calc d * a * b * c * d
        = d * a * (b * c) * d := by simp only [mul_assoc]
      _ = d * a * d * (b * c) * d := (mul_middle_idem d a (b * c)).symm
      _ = d * a * (d * b * c * d) := by simp only [mul_assoc]
      _ = d * a * (d * c * b * d) := by rw [mul_normal d b c]
      _ = d * a * d * (c * b) * d := by simp only [mul_assoc]
      _ = d * a * (c * b) * d := mul_middle_idem d a (c * b)
      _ = d * a * c * b * d := by simp only [mul_assoc]
  calc a * b * c * d
      = (a * b * c * d) * (a * b * c * d) := (mul_self _).symm
    _ = (a * b * c * d * a) * (b * c * d) := by simp only [mul_assoc]
    _ = (a * c * b * d * a) * (b * c * d) := by rw [hL]
    _ = (a * c * b) * (d * a * b * c * d) := by simp only [mul_assoc]
    _ = (a * c * b) * (d * a * c * b * d) := by rw [hR]
    _ = (a * c * b * d) * (a * c * b * d) := by simp only [mul_assoc]
    _ = a * c * b * d := mul_self _

end EquationalCalculus
end IsNormalBand

/-- Every normal band carries an `IsRegularSemigroup` instance. -/
instance instIsRegularSemigroupOfIsNormalBand (B : Type*) [Semigroup B] [IsNormalBand B] :
    IsRegularSemigroup B := ⟨IsNormalBand.isRegular B⟩

/-- A semigroup is a normal band if and only if it is a band satisfying the four-factor middle
commutativity law $a b c d = a c b d$. -/
theorem isNormalBand_iff_isBand_and_mul_middle_comm {B : Type*} [Semigroup B] :
    IsNormalBand B ↔ IsBand B ∧ ∀ a b c d : B, a * b * c * d = a * c * b * d :=
  ⟨fun h ↦ ⟨h.isBand, @IsNormalBand.mul_middle_comm B _ h⟩,
   fun ⟨hB, hM⟩ ↦ ⟨hB, fun a b c ↦ hM a b c a⟩⟩

/-- Passing to `MulOpposite` preserves and reflects `Semigroup.IsNormalBand`. -/
theorem isNormalBand_mulOpposite_iff {B : Type*} [Semigroup B] :
    IsNormalBand Bᵐᵒᵖ ↔ IsNormalBand B := by
  refine ⟨fun h ↦ ⟨fun x ↦ MulOpposite.op_injective (h.isBand (MulOpposite.op x)),
    fun a b c ↦ MulOpposite.op_injective ?_⟩,
    fun h ↦ ⟨fun x ↦ MulOpposite.unop_injective (h.isBand x.unop),
      fun a b c ↦ MulOpposite.unop_injective ?_⟩⟩
  · simpa only [← MulOpposite.op_mul, mul_assoc] using
      h.mul_normal (MulOpposite.op a) (MulOpposite.op c) (MulOpposite.op b)
  · simpa only [MulOpposite.unop_mul, mul_assoc] using h.mul_normal a.unop c.unop b.unop

/-- Every rectangular band is a normal band. -/
theorem IsRectangularBand.isNormalBand {B : Type*} [Semigroup B] (hB : IsRectangularBand B) :
    IsNormalBand B where
  isBand := hB.isBand
  mul_normal a b c := by rw [mul_assoc a b c, hB a (b * c), mul_assoc a c b, hB a (c * b)]

/-- Every left-zero semigroup is a normal band. -/
theorem IsLeftZeroSemigroup.isNormalBand {B : Type*} [Semigroup B] (hB : IsLeftZeroSemigroup B) :
    IsNormalBand B := hB.isRectangularBand.isNormalBand

/-- Every right-zero semigroup is a normal band. -/
theorem IsRightZeroSemigroup.isNormalBand {B : Type*} [Semigroup B] (hB : IsRightZeroSemigroup B) :
    IsNormalBand B := hB.isRectangularBand.isNormalBand

/-- Every meet-semilattice viewed as `InfSemigroup Y` is a normal band. -/
instance InfSemigroup.instIsNormalBand {Y : Type*} [SemilatticeInf Y] :
    IsNormalBand (InfSemigroup Y) where
  isBand a := a.isIdempotentElem
  mul_normal a b c := by rw [mul_assoc a b c, mul_comm b c, ← mul_assoc]

private lemma strongSemilattice_map_heq {Y : Type*} [SemilatticeInf Y] {S : Y → Type*}
    [∀ α, Semigroup (S α)] (B : StrongSemilatticeBundle Y S) {α β γ : Y}
    (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : S α) :
    HEq (B.map h₁ x) (B.map h₂ x) := by
  subst h; rfl

/-- Any strong semilattice of rectangular bands is a normal band. -/
theorem StrongSemilattice.isNormalBand_of_isRectangularBand {Y : Type*} [SemilatticeInf Y]
    {S : Y → Type*} [∀ α, Semigroup (S α)] (B : StrongSemilatticeBundle Y S)
    (hS : ∀ α : Y, IsRectangularBand (S α)) : IsNormalBand (StrongSemilattice B) where
  isBand x := StrongSemilattice.isIdempotentElem_iff.mpr ((hS x.idx).isBand x.val)
  mul_normal a b c := by
    have hidx : (a * b * c * a).idx = (a * c * b * a).idx := by
      simp only [StrongSemilattice.mul_idx, inf_assoc, inf_left_comm]
    refine StrongSemilattice.ext hidx ?_
    have hL : (a * b * c * a).val =
        B.map (inf_le_right : (a * b * c * a).idx ≤ a.idx) a.val := by
      simp only [StrongSemilattice.mul_val, map_mul, B.map_comp]
      rw [mul_assoc (B.map _ a.val), hS _]
    have hR : (a * c * b * a).val =
        B.map (inf_le_right : (a * c * b * a).idx ≤ a.idx) a.val := by
      simp only [StrongSemilattice.mul_val, map_mul, B.map_comp]
      rw [mul_assoc (B.map _ a.val), hS _]
    rw [hL, hR]
    exact strongSemilattice_map_heq B _ _ hidx a.val

end NormalBandClass

end Semigroup

namespace MulEquiv

open Semigroup

/-- Multiplicative equivalences preserve and reflect `Semigroup.IsNormalBand`. -/
theorem isNormalBand_iff {B B' : Type*} [Semigroup B] [Semigroup B'] (e : B ≃* B') :
    IsNormalBand B ↔ IsNormalBand B' :=
  ⟨fun h ↦
      { isBand := fun y ↦ by
          simpa only [← map_mul, e.apply_symm_apply] using congrArg e (h.isBand (e.symm y))
        mul_normal := fun a b c ↦ by
          simpa only [← map_mul, e.apply_symm_apply] using
            congrArg e (h.mul_normal (e.symm a) (e.symm b) (e.symm c)) },
    fun h ↦
      { isBand := fun x ↦ by
          simpa only [← map_mul, e.symm_apply_apply] using congrArg e.symm (h.isBand (e x))
        mul_normal := fun a b c ↦ by
          simpa only [← map_mul, e.symm_apply_apply] using
            congrArg e.symm (h.mul_normal (e a) (e b) (e c)) }⟩

end MulEquiv

namespace Subsemigroup

open Semigroup

/-- Every subsemigroup of a normal band is a normal band. -/
theorem isNormalBand {B : Type*} [Semigroup B] [IsNormalBand B] (T : Subsemigroup B) :
    IsNormalBand T where
  isBand x := Subtype.ext (IsNormalBand.mul_self x.val)
  mul_normal a b c := Subtype.ext (IsNormalBand.mul_normal a.val b.val c.val)

end Subsemigroup

namespace Semigroup

/-! ### 2. Natural Partial Order and Green's Relations on Bands and Normal Bands -/

section BandGreenRelations
variable {B : Type*} [Semigroup B]

/-- In any band, Hartwig–Nambooripad's natural partial order `RegularLE a b` coincides with
$a b = a \land b a = a$. -/
theorem IsBand.regularLE_iff (hB : IsBand B) {a b : B} :
    RegularLE a b ↔ a * b = a ∧ b * a = a := regularLE_idempotents_iff (hB a) (hB b)

/-- In any band, Green's $\le_{\mathcal{L}}$ quasi-order coincides with $a b = a$. -/
theorem IsBand.greenLLE_iff (hB : IsBand B) {a b : B} : GreenLLE a b ↔ a * b = a :=
  ⟨IsIdempotentElem.mul_eq_left_of_greenLLE (hB b), fun h ↦ h ▸ greenLLE_mul_left a b⟩

/-- In any band, Green's $\le_{\mathcal{R}}$ quasi-order coincides with $b a = a$. -/
theorem IsBand.greenRLE_iff (hB : IsBand B) {a b : B} : GreenRLE a b ↔ b * a = a :=
  ⟨IsIdempotentElem.mul_eq_right_of_greenRLE (hB b), fun h ↦ h ▸ greenRLE_mul_right b a⟩

/-- In any band, Green's $\mathcal{L}$-equivalence coincides with $a b = a \land b a = b$. -/
theorem IsBand.greenL_iff (hB : IsBand B) {a b : B} : GreenL a b ↔ a * b = a ∧ b * a = b :=
  and_congr hB.greenLLE_iff hB.greenLLE_iff

/-- In any band, Green's $\mathcal{R}$-equivalence coincides with $b a = a \land a b = b$. -/
theorem IsBand.greenR_iff (hB : IsBand B) {a b : B} : GreenR a b ↔ b * a = a ∧ a * b = b :=
  and_congr hB.greenRLE_iff hB.greenRLE_iff

end BandGreenRelations

section BandOrderSynonym

/-- Type synonym equipping a band `B` with its natural partial order `Semigroup.RegularLE`. -/
def BandOrder (B : Type*) : Type _ := B

/-- Definitional unfolding of `Semigroup.BandOrder`. -/
lemma bandOrder_def (B : Type*) : BandOrder B = B := rfl

/-- Canonical bijection from `B` to `BandOrder B`. -/
def toBandOrder {B : Type*} : B ≃ BandOrder B := Equiv.refl B

/-- Canonical bijection from `BandOrder B` to `B`. -/
def ofBandOrder {B : Type*} : BandOrder B ≃ B := Equiv.refl B

@[simp, grind =] theorem ofBandOrder_toBandOrder {B : Type*} (a : B) :
    ofBandOrder (toBandOrder a) = a := rfl

@[simp, grind =] theorem toBandOrder_ofBandOrder {B : Type*} (x : BandOrder B) :
    toBandOrder (ofBandOrder x) = x := rfl

/-- Natural partial order on `BandOrder B` for a normal band $B$, induced by `RegularLE`. -/
instance instPartialOrderBandOrder (B : Type*) [Semigroup B] [IsNormalBand B] :
    PartialOrder (BandOrder B) where
  le x y := RegularLE (ofBandOrder x) (ofBandOrder y)
  le_refl x := RegularLE.refl (IsNormalBand.isRegular B) (ofBandOrder x)
  le_trans _ _ _ h₁ h₂ := RegularLE.trans (IsNormalBand.isRegular B) h₁ h₂
  le_antisymm _ _ h₁ h₂ := ofBandOrder.injective (RegularLE.antisymm h₁ h₂)

@[simp, grind =] theorem bandOrder_le_iff {B : Type*} [Semigroup B] [IsNormalBand B] {a b : B} :
    toBandOrder a ≤ toBandOrder b ↔ RegularLE a b := Iff.rfl

/-- Multiplicative characterization of the natural partial order on `BandOrder B`:
$a \le b \iff a b = a \land b a = a$. -/
theorem bandOrder_le_iff_mul {B : Type*} [Semigroup B] [IsNormalBand B] {a b : B} :
    toBandOrder a ≤ toBandOrder b ↔ a * b = a ∧ b * a = a := IsNormalBand.isBand.regularLE_iff

end BandOrderSynonym

namespace IsNormalBand

variable {B : Type*} [Semigroup B] [IsNormalBand B]

/-- Left multiplication preserves `RegularLE` in a normal band. -/
theorem regularLE_mul_left (c : B) {a b : B} (h : RegularLE a b) :
    RegularLE (c * a) (c * b) := by
  obtain ⟨hab, hba⟩ := isBand.regularLE_iff.mp h
  refine isBand.regularLE_iff.mpr ⟨?_, ?_⟩
  · calc (c * a) * (c * b) = c * a * c * b := (mul_assoc (c * a) c b).symm
      _ = c * c * a * b := mul_middle_comm c a c b
      _ = c * (a * b) := by rw [mul_self, mul_assoc]
      _ = c * a := by rw [hab]
  · calc (c * b) * (c * a) = c * b * c * a := (mul_assoc (c * b) c a).symm
      _ = c * c * b * a := mul_middle_comm c b c a
      _ = c * (b * a) := by rw [mul_self, mul_assoc]
      _ = c * a := by rw [hba]

/-- Right multiplication preserves `RegularLE` in a normal band. -/
theorem regularLE_mul_right {a b : B} (h : RegularLE a b) (c : B) :
    RegularLE (a * c) (b * c) := by
  obtain ⟨hab, hba⟩ := isBand.regularLE_iff.mp h
  refine isBand.regularLE_iff.mpr ⟨?_, ?_⟩
  · calc (a * c) * (b * c) = a * c * b * c := (mul_assoc (a * c) b c).symm
      _ = a * b * c * c := mul_middle_comm a c b c
      _ = (a * b) * (c * c) := mul_assoc (a * b) c c
      _ = a * c := by rw [hab, mul_self]
  · calc (b * c) * (a * c) = b * c * a * c := (mul_assoc (b * c) a c).symm
      _ = b * a * c * c := mul_middle_comm b c a c
      _ = (b * a) * (c * c) := mul_assoc (b * a) c c
      _ = a * c := by rw [hba, mul_self]

/-- Multiplication in a normal band is monotone with respect to `RegularLE`. -/
theorem regularLE_mul_mono {a b c d : B} (hab : RegularLE a b) (hcd : RegularLE c d) :
    RegularLE (a * c) (b * d) :=
  RegularLE.trans (isRegular B) (regularLE_mul_right hab c) (regularLE_mul_left b hcd)

/-- In a normal band, $\mathcal{L}$-equivalent right factors produce identical products:
$b \mathrel{\mathcal{L}} b' \implies a b = a b'$. -/
theorem mul_eq_of_greenL (a : B) {b b' : B} (h : GreenL b b') : a * b = a * b' := by
  obtain ⟨hbb', hb'b⟩ := isBand.greenL_iff.mp h
  calc a * b = a * (b * (b' * b)) := by rw [hb'b, hbb']
    _ = a * b * b' * b := by simp only [mul_assoc]
    _ = a * b' * b * b := mul_middle_comm a b b' b
    _ = a * (b' * (b * b)) := by simp only [mul_assoc]
    _ = a * b' := by rw [mul_self, hb'b]

/-- In a normal band, $\mathcal{R}$-equivalent left factors produce identical products:
$a \mathrel{\mathcal{R}} a' \implies a b = a' b$. -/
theorem mul_eq_of_greenR {a a' : B} (h : GreenR a a') (b : B) : a * b = a' * b := by
  obtain ⟨ha'a, haa'⟩ := isBand.greenR_iff.mp h
  calc a * b = ((a * a') * a) * b := by rw [haa', ha'a]
    _ = a * a' * a * b := rfl
    _ = a * a * a' * b := mul_middle_comm a a' a b
    _ = a' * b := by rw [mul_self, haa']

/-- In a normal band, $a u b = u$ holds if and only if $u \le a b$ in the natural partial order. -/
theorem sandwich_iff_regularLE_mul {a b u : B} : a * u * b = u ↔ RegularLE u (a * b) := by
  rw [isBand.regularLE_iff]
  refine ⟨fun hu ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · calc u * (a * b) = (a * u * b) * (a * b) := by rw [hu]
      _ = a * (u * b) * a * b := by simp only [mul_assoc]
      _ = a * a * (u * b) * b := mul_middle_comm a (u * b) a b
      _ = a * u * (b * b) := by rw [mul_self]; simp only [mul_assoc]
      _ = u := by rw [mul_self, hu]
  · calc (a * b) * u = (a * b) * (a * u * b) := by rw [hu]
      _ = a * b * (a * u) * b := by simp only [mul_assoc]
      _ = a * (a * u) * b * b := mul_middle_comm a b (a * u) b
      _ = (a * a) * u * (b * b) := by simp only [mul_assoc]
      _ = u := by rw [mul_self, mul_self, hu]
  · have hau : a * u = u := by
      calc a * u = a * ((a * b) * u) := by rw [h₂]
        _ = (a * a) * b * u := by simp only [mul_assoc]
        _ = u := by rw [mul_self, h₂]
    have hub : u * b = u := by
      calc u * b = (u * (a * b)) * b := by rw [h₁]
        _ = u * (a * (b * b)) := by simp only [mul_assoc]
        _ = u := by rw [mul_self, h₁]
    rw [hau, hub]

/-- Within the sandwich set $\{x \in B \mid a x b = x\}$ of a normal band, Green's
$\le_{\mathcal{L}}$ quasi-order implies the natural partial order `RegularLE`. -/
theorem regularLE_of_sandwich_of_greenLLE {a b u v : B}
    (hu : a * u * b = u) (hv : a * v * b = v) (hL : GreenLLE u v) : RegularLE u v := by
  have huv : u * v = u := isBand.greenLLE_iff.mp hL
  have hav : a * v = v := by
    calc a * v = a * (a * v * b) := by rw [hv]
      _ = (a * a) * v * b := by simp only [mul_assoc]
      _ = v := by rw [mul_self, hv]
  have hub : u * b = u := by
    calc u * b = (a * u * b) * b := by rw [hu]
      _ = a * u * (b * b) := by simp only [mul_assoc]
      _ = u := by rw [mul_self, hu]
  refine isBand.regularLE_iff.mpr ⟨huv, ?_⟩
  calc v * u = (a * v) * (u * b) := by rw [hav, hub]
    _ = a * v * u * b := by simp only [mul_assoc]
    _ = a * u * v * b := mul_middle_comm a v u b
    _ = a * (u * v) * b := by simp only [mul_assoc]
    _ = u := by rw [huv, hu]

/-- In a normal band, Green's $\le_{\mathcal{J}}$ quasi-order coincides with $a b a = a$. -/
theorem greenJLE_iff {a b : B} : GreenJLE a b ↔ a * b * a = a := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ ?_, fun h ↦
    ⟨a, a, by rw [← WithOne.coe_mul, ← WithOne.coe_mul, h]⟩⟩
  cases u with
  | one =>
    cases v with
    | one =>
      rw [one_mul, mul_one, WithOne.coe_inj] at huv
      rw [huv, mul_self, mul_self]
    | coe t =>
      rw [one_mul, ← WithOne.coe_mul, WithOne.coe_inj] at huv
      have hba : b * a = a := by rw [← huv, ← mul_assoc, mul_self]
      rw [mul_assoc, hba, mul_self]
  | coe s =>
    cases v with
    | one =>
      rw [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at huv
      have hab : a * b = a := by rw [← huv, mul_assoc, mul_self]
      rw [hab, mul_self]
    | coe t =>
      rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at huv
      calc a * b * a = (s * b) * t * b * a := by rw [← huv]
        _ = (s * b) * b * t * a := mul_middle_comm (s * b) t b a
        _ = s * (b * b) * t * a := by rw [mul_assoc s b b]
        _ = s * b * t * a := by rw [mul_self]
        _ = a * a := by rw [huv]
        _ = a := mul_self a

/-- In a normal band, Green's $\mathcal{J}$-equivalence coincides with
$a b a = a \land b a b = b$. -/
theorem greenJ_iff {a b : B} : GreenJ a b ↔ a * b * a = a ∧ b * a * b = b :=
  and_congr greenJLE_iff greenJLE_iff

/-- In a normal band, Green's $\mathcal{J}$ and $\mathcal{D}$ relations coincide. -/
theorem greenJ_iff_greenD {a b : B} : GreenJ a b ↔ GreenD a b := by
  refine ⟨fun hJ ↦ ?_, GreenD.greenJ⟩
  obtain ⟨h₁, h₂⟩ := greenJ_iff.mp hJ
  refine ⟨b * a, isBand.greenL_iff.mpr ⟨?_, ?_⟩, isBand.greenR_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← mul_assoc, h₁]
  · rw [mul_assoc, mul_self]
  · rw [← mul_assoc, mul_self]
  · exact h₂

/-- Within a single $\mathcal{J}$-class of a normal band, the natural partial order `RegularLE`
is discrete: $u \mathrel{\mathcal{J}} v \land u \le v \implies u = v$. -/
theorem eq_of_greenJ_of_regularLE {u v : B} (hJ : GreenJ u v) (hLE : RegularLE u v) : u = v := by
  obtain ⟨_, hvu⟩ := greenJ_iff.mp hJ
  obtain ⟨huv₁, hvu₁⟩ := isBand.regularLE_iff.mp hLE
  calc u = u * v := huv₁.symm
    _ = v * u * v := by rw [hvu₁]
    _ = v := hvu

/-- In a normal band, $a b$ is the unique element of $J_{a b}$ fixed by the sandwich $u \mapsto
a u b$. -/
theorem existsUnique_greenJ_mul_sandwich (a b : B) :
    ∃! u : B, GreenJ u (a * b) ∧ a * u * b = u :=
  ⟨a * b, ⟨GreenJ.refl (a * b), by rw [← mul_assoc, mul_self, mul_assoc, mul_self]⟩,
   fun _ ⟨hJ, hs⟩ ↦ eq_of_greenJ_of_regularLE hJ (sandwich_iff_regularLE_mul.mp hs)⟩

/-- Multiplication in a normal band is monotone with respect to `GreenJLE`. -/
theorem greenJLE_mul {a₁ a₂ b₁ b₂ : B}
    (ha : GreenJLE a₁ a₂) (hb : GreenJLE b₁ b₂) : GreenJLE (a₁ * b₁) (a₂ * b₂) := by
  rw [greenJLE_iff] at ha hb ⊢
  calc (a₁ * b₁) * (a₂ * b₂) * (a₁ * b₁)
      = a₁ * b₁ * a₂ * (b₂ * a₁ * b₁) := by simp only [mul_assoc]
    _ = a₁ * a₂ * b₁ * (b₂ * a₁ * b₁) := mul_middle_comm a₁ b₁ a₂ (b₂ * a₁ * b₁)
    _ = (a₁ * a₂) * (b₁ * b₂) * a₁ * b₁ := by simp only [mul_assoc]
    _ = (a₁ * a₂) * a₁ * (b₁ * b₂) * b₁ := mul_middle_comm (a₁ * a₂) (b₁ * b₂) a₁ b₁
    _ = (a₁ * a₂ * a₁) * (b₁ * b₂ * b₁) := by simp only [mul_assoc]
    _ = a₁ * b₁ := by rw [ha, hb]

end IsNormalBand

/-! ### 3. Yamada–Kimura Structure Theorem -/

section YamadaKimura

/-- Green's $\mathcal{J}$-relation as a multiplicative congruence on a normal band $B$. -/
def greenJCon (B : Type*) [Semigroup B] [IsNormalBand B] : Con B where
  r := GreenJ
  iseqv := greenJ_equivalence
  mul' h₁ h₂ := ⟨IsNormalBand.greenJLE_mul h₁.1 h₂.1, IsNormalBand.greenJLE_mul h₁.2 h₂.2⟩

/-- Definitional unfolding of `Semigroup.greenJCon`. -/
lemma greenJCon_def (B : Type*) [Semigroup B] [IsNormalBand B] (a b : B) :
    greenJCon B a b = GreenJ a b := rfl

@[simp, grind =] theorem greenJCon_iff {B : Type*} [Semigroup B] [IsNormalBand B] {a b : B} :
    greenJCon B a b ↔ GreenJ a b := Iff.rfl

/-- The quotient meet-semilattice $B / \mathcal{J}$ of a normal band $B$. -/
def GreenJQuotient (B : Type*) [Semigroup B] [IsNormalBand B] : Type _ :=
  (greenJCon B).Quotient

namespace GreenJQuotient

/-- Definitional unfolding of `Semigroup.GreenJQuotient`. -/
lemma def_eq (B : Type*) [Semigroup B] [IsNormalBand B] :
    GreenJQuotient B = (greenJCon B).Quotient := rfl

section QuotientAPI
variable {B : Type*} [Semigroup B] [IsNormalBand B]

/-- Canonical quotient projection $B \to B / \mathcal{J}$. -/
def mk (a : B) : GreenJQuotient B := (greenJCon B).mkMulHom a

/-- Definitional unfolding of `Semigroup.GreenJQuotient.mk`. -/
lemma mk_def (a : B) : mk a = (greenJCon B).mkMulHom a := rfl

/-- Induction principle on `GreenJQuotient B` via `GreenJQuotient.mk`. -/
@[elab_as_elim, induction_eliminator]
protected theorem inductionOn {C : GreenJQuotient B → Prop} (x : GreenJQuotient B)
    (h : ∀ a : B, C (mk a)) : C x := Quotient.ind h x

/-- `Semigroup.GreenJQuotient.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (B := B)) := Quotient.mk''_surjective

@[simp, grind =] theorem mk_eq_mk_iff {a b : B} : mk a = mk b ↔ GreenJ a b :=
  (greenJCon B).eq.trans greenJCon_iff

/-- Meet-semilattice structure on `GreenJQuotient B`, with `mk a ⊓ mk b = mk (a * b)` and
`mk a ≤ mk b ↔ GreenJLE a b`. -/
instance instSemilatticeInf : SemilatticeInf (GreenJQuotient B) where
  le := Quotient.lift₂ GreenJLE fun _ _ _ _ ha hb ↦ propext
    ⟨fun h ↦ (ha : GreenJ _ _).2.trans (h.trans (hb : GreenJ _ _).1),
     fun h ↦ (ha : GreenJ _ _).1.trans (h.trans (hb : GreenJ _ _).2)⟩
  le_refl x := x.inductionOn fun a ↦ GreenJLE.refl a
  le_trans x y z := x.inductionOn fun a ↦ y.inductionOn fun b ↦ z.inductionOn fun c hab hbc ↦
    GreenJLE.trans hab hbc
  le_antisymm x y := x.inductionOn fun a ↦ y.inductionOn fun b hab hba ↦
    Quotient.sound ⟨hab, hba⟩
  inf := Quotient.lift₂ (fun a b ↦ mk (a * b)) fun _ _ _ _ ha hb ↦
    mk_eq_mk_iff.mpr ((greenJCon B).mul ha hb)
  inf_le_left x y := x.inductionOn fun a ↦ y.inductionOn fun b ↦ greenJLE_mul_right a b
  inf_le_right x y := x.inductionOn fun a ↦ y.inductionOn fun b ↦ greenJLE_mul_left a b
  le_inf z x y := z.inductionOn fun c ↦ x.inductionOn fun a ↦ y.inductionOn fun b hca hcb ↦ by
    change GreenJLE c a at hca; change GreenJLE c b at hcb; change GreenJLE c (a * b)
    rw [IsNormalBand.greenJLE_iff] at hca hcb ⊢
    calc c * (a * b) * c = c * a * b * c := by simp only [mul_assoc]
      _ = c * a * c * b * c := (IsNormalBand.mul_middle_idem c a b).symm
      _ = (c * a * c) * b * c := by simp only [mul_assoc]
      _ = c * b * c := by rw [hca]
      _ = c := hcb

@[simp, grind =] theorem mk_le_mk_iff {a b : B} : mk a ≤ mk b ↔ GreenJLE a b := Iff.rfl

@[simp, grind =] theorem mk_inf_mk (a b : B) : mk a ⊓ mk b = mk (a * b) := rfl

end QuotientAPI
end GreenJQuotient

section GreenJClasses
variable {B : Type*} [Semigroup B] [IsNormalBand B]

/-- The $\mathcal{J}$-class of $\alpha \in B / \mathcal{J}$ as a subsemigroup of a normal band
$B$. -/
def greenJClassSubsemigroup (α : GreenJQuotient B) : Subsemigroup B where
  carrier := {a : B | GreenJQuotient.mk a = α}
  mul_mem' {a b} ha hb := by
    change GreenJQuotient.mk (a * b) = α
    rw [← GreenJQuotient.mk_inf_mk, ha, hb, inf_idem]

/-- Definitional unfolding of `Semigroup.greenJClassSubsemigroup`. -/
lemma greenJClassSubsemigroup_def (α : GreenJQuotient B) :
    (greenJClassSubsemigroup α : Set B) = {a : B | GreenJQuotient.mk a = α} := rfl

@[simp, grind =] theorem mem_greenJClassSubsemigroup_iff {α : GreenJQuotient B} {a : B} :
    a ∈ greenJClassSubsemigroup α ↔ GreenJQuotient.mk a = α := Iff.rfl

/-- Every $\mathcal{J}$-class subsemigroup of a normal band is a rectangular band. -/
theorem isRectangularBand_greenJClassSubsemigroup (α : GreenJQuotient B) :
    IsRectangularBand (greenJClassSubsemigroup α) := fun a b ↦ Subtype.ext <|
  (IsNormalBand.greenJ_iff.mp (GreenJQuotient.mk_eq_mk_iff.mp (a.property.trans b.property.symm))).1

private lemma mul_mul_eq_of_greenJ (a : B) {b b' : B} (hJ : GreenJ b b') :
    a * b * a = a * b' * a := by
  set u : B := a * b * a; set v : B := a * b' * a
  have hJuv : GreenJ u v :=
    (greenJCon B).mul ((greenJCon B).mul (GreenJ.refl a) hJ) (GreenJ.refl a)
  obtain ⟨huvu, hvuv⟩ := IsNormalBand.greenJ_iff.mp hJuv
  have huv : u * v = a * b * b' * a := by
    calc u * v = a * b * (a * a) * b' * a := by simp only [u, v, mul_assoc]
      _ = a * b * a * b' * a := by rw [IsNormalBand.mul_self]
      _ = a * b * b' * a := IsNormalBand.mul_middle_idem a b b'
  have hvu : v * u = a * b * b' * a := by
    calc v * u = a * b' * (a * a) * b * a := by simp only [u, v, mul_assoc]
      _ = a * b' * a * b * a := by rw [IsNormalBand.mul_self]
      _ = a * b' * b * a := IsNormalBand.mul_middle_idem a b' b
      _ = a * b * b' * a := IsNormalBand.mul_normal a b' b
  have hcomm : u * v = v * u := huv.trans hvu.symm
  have hu_eq : u = u * v := by
    calc u = u * v * u := huvu.symm
      _ = u * (u * v) := by rw [mul_assoc, hcomm]
      _ = u * v := by rw [← mul_assoc, IsNormalBand.mul_self]
  have hv_eq : v = u * v := by
    calc v = u * v * v := by rw [hcomm, hvuv]
      _ = u * v := by rw [mul_assoc, IsNormalBand.mul_self]
  exact hu_eq.trans hv_eq.symm

/-- Canonical connecting homomorphism $\phi_{\alpha,\beta} : E_\alpha \to_{\mathrm{n}*} E_\beta$
for $\beta \le \alpha$ in `GreenJQuotient B`, sending $a \mapsto a b a$ for any $b \in E_\beta$. -/
noncomputable def greenJConnectHom {α β : GreenJQuotient B} (h : β ≤ α) :
    greenJClassSubsemigroup α →ₙ* greenJClassSubsemigroup β :=
  let b : B := Classical.choose (GreenJQuotient.mk_surjective β)
  have hb : GreenJQuotient.mk b = β := Classical.choose_spec (GreenJQuotient.mk_surjective β)
  { toFun := fun a ↦ ⟨a.val * b * a.val, by
      change GreenJQuotient.mk (a.val * b * a.val) = β
      rw [← GreenJQuotient.mk_inf_mk, ← GreenJQuotient.mk_inf_mk, a.property, hb,
        inf_eq_right.mpr h, inf_eq_left.mpr h]⟩
    map_mul' := fun a₁ a₂ ↦ Subtype.ext <| by
      have ha₁ : a₁.val * a₂.val * a₁.val = a₁.val :=
        (IsNormalBand.greenJ_iff.mp (GreenJQuotient.mk_eq_mk_iff.mp
            (a₁.property.trans a₂.property.symm))).1
      change (a₁.val * a₂.val) * b * (a₁.val * a₂.val) =
          (a₁.val * b * a₁.val) * (a₂.val * b * a₂.val)
      have hL : (a₁.val * a₂.val) * b * (a₁.val * a₂.val) = a₁.val * b * a₂.val := by
        calc (a₁.val * a₂.val) * b * (a₁.val * a₂.val)
            = (a₁.val * a₂.val) * b * a₁.val * a₂.val := (mul_assoc _ _ _).symm
          _ = (a₁.val * a₂.val) * a₁.val * b * a₂.val :=
              IsNormalBand.mul_middle_comm (a₁.val * a₂.val) b a₁.val a₂.val
          _ = a₁.val * b * a₂.val := by rw [ha₁]
      have hR : (a₁.val * b * a₁.val) * (a₂.val * b * a₂.val) = a₁.val * b * a₂.val := by
        calc (a₁.val * b * a₁.val) * (a₂.val * b * a₂.val)
            = a₁.val * b * (a₁.val * a₂.val) * (b * a₂.val) := by simp only [mul_assoc]
          _ = a₁.val * (a₁.val * a₂.val) * b * (b * a₂.val) :=
              IsNormalBand.mul_middle_comm a₁.val b (a₁.val * a₂.val) (b * a₂.val)
          _ = (a₁.val * a₁.val) * a₂.val * (b * b) * a₂.val := by simp only [mul_assoc]
          _ = a₁.val * a₂.val * b * a₂.val := by rw [IsNormalBand.mul_self, IsNormalBand.mul_self]
          _ = a₁.val * b * a₂.val * a₂.val := IsNormalBand.mul_middle_comm a₁.val a₂.val b a₂.val
          _ = a₁.val * b * a₂.val := by rw [mul_assoc, IsNormalBand.mul_self]
      exact hL.trans hR.symm }

/-- Representative-independence formula for `Semigroup.greenJConnectHom`: for any
$b \in E_\beta$, $\phi_{\alpha,\beta}(a) = a b a$. -/
theorem greenJConnectHom_coe_eq_mul_mul {α β : GreenJQuotient B} (h : β ≤ α)
    (a : greenJClassSubsemigroup α) {b : B} (hb : b ∈ greenJClassSubsemigroup β) :
    (greenJConnectHom h a : B) = (a : B) * b * (a : B) := by
  have hb₀ : GreenJQuotient.mk (Classical.choose (GreenJQuotient.mk_surjective β)) = β :=
    Classical.choose_spec (GreenJQuotient.mk_surjective β)
  exact mul_mul_eq_of_greenJ a.val (GreenJQuotient.mk_eq_mk_iff.mp (hb₀.trans hb.symm))

/-- In a normal band, multiplication factors through the connecting homomorphisms
`Semigroup.greenJConnectHom` into the meet $\mathcal{J}$-class. -/
theorem mul_eq_greenJConnectHom_mul {α β : GreenJQuotient B} {a b : B}
    (ha : a ∈ greenJClassSubsemigroup α) (hb : b ∈ greenJClassSubsemigroup β) :
    a * b =
      (greenJConnectHom (inf_le_left : α ⊓ β ≤ α) ⟨a, ha⟩ : B) *
        (greenJConnectHom (inf_le_right : α ⊓ β ≤ β) ⟨b, hb⟩ : B) := by
  have hab : a * b ∈ greenJClassSubsemigroup (α ⊓ β) := by
    rw [mem_greenJClassSubsemigroup_iff, ← GreenJQuotient.mk_inf_mk, ha, hb]
  rw [greenJConnectHom_coe_eq_mul_mul (inf_le_left : α ⊓ β ≤ α) ⟨a, ha⟩ hab,
    greenJConnectHom_coe_eq_mul_mul (inf_le_right : α ⊓ β ≤ β) ⟨b, hb⟩ hab]
  have ha' : a * (a * b) * a = a * b * a := by
    rw [← mul_assoc a a b, IsNormalBand.mul_self]
  have hb' : b * (a * b) * b = b * a * b := by
    rw [mul_assoc b (a * b) b, mul_assoc a b b, IsNormalBand.mul_self, ← mul_assoc]
  rw [ha', hb']
  calc a * b = (a * b) * (a * b) := (IsNormalBand.mul_self _).symm
    _ = a * (b * a) * b := by simp only [mul_assoc]
    _ = a * ((b * a) * (b * a)) * b := by rw [IsNormalBand.mul_self]
    _ = (a * b * a) * (b * a * b) := by simp only [mul_assoc]

end GreenJClasses

/-- The $\mathcal{J}$-classes of a normal band form a semilattice partition over
`GreenJQuotient B`. -/
theorem isSemilatticePartition_greenJClassSubsemigroup (B : Type*) [Semigroup B] [IsNormalBand B] :
    IsSemilatticePartition (greenJClassSubsemigroup (B := B)) :=
  ⟨fun _ _ hne ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hne (ha.symm.trans hb),
   fun s ↦ ⟨GreenJQuotient.mk s, rfl⟩,
   fun _ _ _ _ ha hb ↦ by
     rw [mem_greenJClassSubsemigroup_iff, ← GreenJQuotient.mk_inf_mk, ha, hb]⟩

/-- The strong semilattice bundle on `GreenJQuotient B` formed by the $\mathcal{J}$-class
subsemigroups and `Semigroup.greenJConnectHom`. -/
noncomputable def greenJStrongBundle (B : Type*) [Semigroup B] [IsNormalBand B] :
    StrongSemilatticeBundle (GreenJQuotient B) (fun α ↦ greenJClassSubsemigroup α) where
  map _ _ h := greenJConnectHom h
  map_refl _ a := Subtype.ext <| by
    rw [greenJConnectHom_coe_eq_mul_mul le_rfl a a.property, IsNormalBand.mul_self,
      IsNormalBand.mul_self]
  map_comp α β γ h₁ h₂ a := Subtype.ext <| by
    obtain ⟨b, hb⟩ := GreenJQuotient.mk_surjective (B := B) β
    obtain ⟨c, hc⟩ := GreenJQuotient.mk_surjective (B := B) γ
    have hbcb : b * c * b ∈ greenJClassSubsemigroup γ := by
      change GreenJQuotient.mk (b * c * b) = γ
      rw [← GreenJQuotient.mk_inf_mk, ← GreenJQuotient.mk_inf_mk, hb, hc,
        inf_eq_right.mpr h₂, inf_eq_left.mpr h₂]
    rw [greenJConnectHom_coe_eq_mul_mul h₂ _ hc, greenJConnectHom_coe_eq_mul_mul h₁ a hb,
      greenJConnectHom_coe_eq_mul_mul (h₂.trans h₁) a hc]
    calc a.val * b * a.val * c * (a.val * b * a.val)
        = a.val * b * a.val * (c * a.val * b) * a.val := by simp only [mul_assoc]
      _ = a.val * b * (c * a.val * b) * a.val :=
          IsNormalBand.mul_middle_idem a.val b (c * a.val * b)
      _ = a.val * (b * c) * a.val * b * a.val := by simp only [mul_assoc]
      _ = a.val * (b * c) * b * a.val := IsNormalBand.mul_middle_idem a.val (b * c) b
      _ = a.val * (b * c * b) * a.val := by simp only [mul_assoc]
      _ = a.val * c * a.val := mul_mul_eq_of_greenJ a.val
          (GreenJQuotient.mk_eq_mk_iff.mp (hbcb.trans hc.symm))

@[simp, grind =] theorem greenJStrongBundle_map {B : Type*} [Semigroup B] [IsNormalBand B]
    {α β : GreenJQuotient B} (h : β ≤ α) :
    (greenJStrongBundle B).map h = greenJConnectHom h := rfl

private lemma strongSemilattice_ext_sub {Y : Type*} [SemilatticeInf Y] {S : Type*} [Semigroup S]
    {E : Y → Subsemigroup S} {Φ : StrongSemilatticeBundle Y (fun α ↦ E α)} {α β : Y}
    {a : E α} {b : E β} (h : α = β) (hv : (a : S) = (b : S)) :
    (⟨α, a⟩ : StrongSemilattice Φ) = ⟨β, b⟩ := by
  cases h; exact congrArg (StrongSemilattice.mk α) (Subtype.ext hv)

/-- Canonical Yamada–Kimura isomorphism $B \simeq^* \mathcal{S}(B / \mathcal{J}; E_\alpha;
\phi_{\alpha,\beta})$ from a normal band to the strong semilattice of its $\mathcal{J}$-classes.
-/
noncomputable def mulEquivStrongSemilattice (B : Type*) [Semigroup B] [IsNormalBand B] :
    B ≃* StrongSemilattice (greenJStrongBundle B) where
  toFun a := ⟨GreenJQuotient.mk a, ⟨a, rfl⟩⟩
  invFun x := x.val.val
  left_inv _ := rfl
  right_inv := by rintro ⟨α, ⟨a, ha⟩⟩; exact strongSemilattice_ext_sub ha rfl
  map_mul' a b := by
    exact strongSemilattice_ext_sub (GreenJQuotient.mk_inf_mk a b).symm
      (mul_eq_greenJConnectHom_mul (α := GreenJQuotient.mk a) (β := GreenJQuotient.mk b) rfl rfl)

section MulEquivAPI
variable {B : Type*} [Semigroup B] [IsNormalBand B]

@[simp, grind =] theorem mulEquivStrongSemilattice_apply_idx (a : B) :
    (mulEquivStrongSemilattice B a).idx = GreenJQuotient.mk a := rfl

@[simp, grind =] theorem mulEquivStrongSemilattice_apply_val (a : B) :
    ((mulEquivStrongSemilattice B a).val : B) = a := rfl

@[simp, grind =] theorem mulEquivStrongSemilattice_symm_apply
    (x : StrongSemilattice (greenJStrongBundle B)) :
    (mulEquivStrongSemilattice B).symm x = (x.val : B) := rfl

end MulEquivAPI

/-- **Yamada–Kimura structure theorem (three-way TFAE)**: a semigroup $B$ is a normal band if and
only if it admits an internal strong semilattice decomposition into rectangular bands, if and only
if it is a band satisfying $a b c d = a c b d$. -/
theorem isNormalBand_tfae (B : Type u) [Semigroup B] :
    [IsNormalBand B,
     ∃ (Γ : Type u) (_ : SemilatticeInf Γ) (E : Γ → Subsemigroup B)
       (Φ : StrongSemilatticeBundle Γ (fun α ↦ E α)),
       IsSemilatticePartition E ∧ (∀ α : Γ, IsRectangularBand (E α)) ∧
         ∀ ⦃α β : Γ⦄ ⦃a b : B⦄ (ha : a ∈ E α) (hb : b ∈ E β),
           a * b = (Φ.map (inf_le_left : α ⊓ β ≤ α) ⟨a, ha⟩ : B) *
             (Φ.map (inf_le_right : α ⊓ β ≤ β) ⟨b, hb⟩ : B),
     IsBand B ∧ ∀ a b c d : B, a * b * c * d = a * c * b * d].TFAE := by
  tfae_have 1 → 2 := fun h ↦ by
    have : IsNormalBand B := h
    exact ⟨GreenJQuotient B, inferInstance, greenJClassSubsemigroup, greenJStrongBundle B,
      isSemilatticePartition_greenJClassSubsemigroup B,
      isRectangularBand_greenJClassSubsemigroup,
      fun _ _ _ _ ha hb ↦ mul_eq_greenJConnectHom_mul ha hb⟩
  tfae_have 2 → 1 := by
    rintro ⟨Γ, _, E, Φ, hPart, hRect, hMul⟩
    let idxOf : B → Γ := fun s ↦ Classical.choose (hPart.exists_mem s)
    have hMem : ∀ s : B, s ∈ E (idxOf s) := fun s ↦ Classical.choose_spec (hPart.exists_mem s)
    let e : B ≃* StrongSemilattice Φ :=
      { toFun := fun s ↦ ⟨idxOf s, ⟨s, hMem s⟩⟩
        invFun := fun x ↦ x.val.val
        left_inv := fun _ ↦ rfl
        right_inv := by
          rintro ⟨α, ⟨s, hs⟩⟩
          exact strongSemilattice_ext_sub (hPart.eq_of_mem (hMem s) hs) rfl
        map_mul' := fun a b ↦
          strongSemilattice_ext_sub
            (hPart.eq_of_mem (hMem (a * b)) (hPart.mul_mem (hMem a) (hMem b)))
            (hMul (hMem a) (hMem b)) }
    exact e.isNormalBand_iff.mpr (StrongSemilattice.isNormalBand_of_isRectangularBand Φ hRect)
  tfae_have 1 ↔ 3 := isNormalBand_iff_isBand_and_mul_middle_comm
  tfae_finish

/-- External Yamada–Kimura characterization: a semigroup $B$ is a normal band if and only if it is
multiplicatively isomorphic to a strong semilattice of rectangular bands. -/
theorem isNormalBand_iff_exists_strongSemilattice_rectangularBand (B : Type u) [Semigroup B] :
    IsNormalBand B ↔
      ∃ (Γ : Type u) (_ : SemilatticeInf Γ) (S : Γ → Type u) (_ : ∀ α, Semigroup (S α))
        (Φ : StrongSemilatticeBundle Γ S),
        (∀ α : Γ, IsRectangularBand (S α)) ∧ Nonempty (B ≃* StrongSemilattice Φ) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have : IsNormalBand B := h
    exact ⟨GreenJQuotient B, inferInstance, fun α ↦ greenJClassSubsemigroup α,
      fun _ ↦ inferInstance, greenJStrongBundle B, isRectangularBand_greenJClassSubsemigroup,
      ⟨mulEquivStrongSemilattice B⟩⟩
  · rintro ⟨Γ, _, S, _, Φ, hRect, ⟨e⟩⟩
    exact e.isNormalBand_iff.mpr (StrongSemilattice.isNormalBand_of_isRectangularBand Φ hRect)

end YamadaKimura

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section NontrivialWitnesses

/-- Fiber family over `Bool` (`false < true`) for `TwoLevelNormalBand`: `RightZeroSemigroup Bool`
at `true` and `LeftZeroSemigroup Bool × RightZeroSemigroup Bool` at `false`. -/
def twoLevelFiber : Bool → Type
  | true => RightZeroSemigroup Bool
  | false => LeftZeroSemigroup Bool × RightZeroSemigroup Bool

/-- Fiberwise semigroup instances on `twoLevelFiber`. -/
instance instSemigroupTwoLevelFiber : ∀ b : Bool, Semigroup (twoLevelFiber b)
  | true => inferInstanceAs (Semigroup (RightZeroSemigroup Bool))
  | false => inferInstanceAs (Semigroup (LeftZeroSemigroup Bool × RightZeroSemigroup Bool))

/-- Strong semilattice bundle over `Bool` with connecting map
$\varphi_{\mathrm{true},\mathrm{false}}(r) = (\mathrm{false}, r)$. -/
def twoLevelBundle : StrongSemilatticeBundle Bool twoLevelFiber where
  map α β h := match α, β with
    | true, true => MulHom.id (RightZeroSemigroup Bool)
    | false, false => MulHom.id (LeftZeroSemigroup Bool × RightZeroSemigroup Bool)
    | true, false =>
      { toFun := fun r ↦ (⟨false⟩, r)
        map_mul' := fun _ _ ↦ rfl }
    | false, true => False.elim (absurd h (by decide))
  map_refl α x := by cases α <;> rfl
  map_comp α β γ h₁ h₂ x := by
    cases α <;> cases β <;> cases γ <;>
      first | rfl | exact False.elim (absurd h₁ (by decide)) |
        exact False.elim (absurd h₂ (by decide))

/-- A concrete 6-element normal band constructed as a two-level strong semilattice of rectangular
bands over `Bool` (`RightZeroSemigroup Bool` above
`LeftZeroSemigroup Bool × RightZeroSemigroup Bool`). -/
def TwoLevelNormalBand : Type := StrongSemilattice twoLevelBundle

/-- Definitional unfolding of `Semigroup.TwoLevelNormalBand`. -/
lemma twoLevelNormalBand_def : TwoLevelNormalBand = StrongSemilattice twoLevelBundle := rfl

/-- Semigroup structure on `Semigroup.TwoLevelNormalBand`. -/
instance instSemigroupTwoLevelNormalBand : Semigroup TwoLevelNormalBand :=
  inferInstanceAs (Semigroup (StrongSemilattice twoLevelBundle))

/-- Top-fiber element `(true, r)` of `TwoLevelNormalBand`. -/
def twoLevelTop (r : Bool) : TwoLevelNormalBand :=
  StrongSemilattice.of twoLevelBundle true ⟨r⟩

/-- Definitional unfolding of `Semigroup.twoLevelTop`. -/
lemma twoLevelTop_def (r : Bool) :
    twoLevelTop r = StrongSemilattice.of twoLevelBundle true ⟨r⟩ := rfl

/-- Bottom-fiber element `(false, (l, r))` of `TwoLevelNormalBand`. -/
def twoLevelBot (l r : Bool) : TwoLevelNormalBand :=
  StrongSemilattice.of twoLevelBundle false (⟨l⟩, ⟨r⟩)

/-- Definitional unfolding of `Semigroup.twoLevelBot`. -/
lemma twoLevelBot_def (l r : Bool) :
    twoLevelBot l r = StrongSemilattice.of twoLevelBundle false (⟨l⟩, ⟨r⟩) := rfl

@[simp, grind =] theorem twoLevelTop_mul_twoLevelTop (r₁ r₂ : Bool) :
    twoLevelTop r₁ * twoLevelTop r₂ = twoLevelTop r₂ := rfl

@[simp, grind =] theorem twoLevelBot_mul_twoLevelBot (l₁ r₁ l₂ r₂ : Bool) :
    twoLevelBot l₁ r₁ * twoLevelBot l₂ r₂ = twoLevelBot l₁ r₂ := rfl

@[simp, grind =] theorem twoLevelTop_mul_twoLevelBot (r₁ l₂ r₂ : Bool) :
    twoLevelTop r₁ * twoLevelBot l₂ r₂ = twoLevelBot false r₂ := rfl

@[simp, grind =] theorem twoLevelBot_mul_twoLevelTop (l₁ r₁ r₂ : Bool) :
    twoLevelBot l₁ r₁ * twoLevelTop r₂ = twoLevelBot l₁ r₂ := rfl

private lemma twoLevelTop_injective : Function.Injective twoLevelTop := fun _ _ h ↦
  congrArg RightZeroSemigroup.val (StrongSemilattice.of_injective twoLevelBundle true h)

private lemma twoLevelBot_injective {l₁ r₁ l₂ r₂ : Bool}
    (h : twoLevelBot l₁ r₁ = twoLevelBot l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have hp := StrongSemilattice.of_injective twoLevelBundle false h
  exact ⟨congrArg (fun p ↦ p.1.val) hp, congrArg (fun p ↦ p.2.val) hp⟩

/-- `TwoLevelNormalBand` is a normal band. -/
instance instIsNormalBandTwoLevelNormalBand : IsNormalBand TwoLevelNormalBand :=
  StrongSemilattice.isNormalBand_of_isRectangularBand twoLevelBundle fun b ↦
    match b with
    | true => (RightZeroSemigroup.isRightZeroSemigroup Bool).isRectangularBand
    | false => isRectangularBand_prod (LeftZeroSemigroup.isLeftZeroSemigroup Bool)
        (RightZeroSemigroup.isRightZeroSemigroup Bool)

/-- `TwoLevelNormalBand` is nontrivial. -/
instance instNontrivialTwoLevelNormalBand : Nontrivial TwoLevelNormalBand :=
  ⟨⟨twoLevelTop true, twoLevelBot false false, fun h ↦
    Bool.false_ne_true.symm (congrArg StrongSemilattice.idx h)⟩⟩

/-- `TwoLevelNormalBand` is not a rectangular band. -/
theorem not_isRectangularBand_twoLevelNormalBand : ¬ IsRectangularBand TwoLevelNormalBand :=
  fun h ↦ by
    have heq := h (twoLevelTop true) (twoLevelBot false false)
    simp only [twoLevelTop_mul_twoLevelBot, twoLevelBot_mul_twoLevelTop] at heq
    exact Bool.false_ne_true (congrArg StrongSemilattice.idx heq)

/-- `TwoLevelNormalBand` is not commutative (not a semilattice). -/
theorem not_comm_twoLevelNormalBand : ¬ ∀ x y : TwoLevelNormalBand, x * y = y * x := fun h ↦ by
  have heq := h (twoLevelTop true) (twoLevelTop false)
  simp only [twoLevelTop_mul_twoLevelTop] at heq
  exact Bool.false_ne_true (twoLevelTop_injective heq)

/-- `TwoLevelNormalBand` is not a left regular band. -/
theorem not_isLeftRegularBand_twoLevelNormalBand : ¬ IsLeftRegularBand TwoLevelNormalBand :=
  fun h ↦ by
    have heq := h.2 (twoLevelTop true) (twoLevelTop false)
    simp only [twoLevelTop_mul_twoLevelTop] at heq
    exact Bool.false_ne_true.symm (twoLevelTop_injective heq)

/-- `TwoLevelNormalBand` is not a right regular band. -/
theorem not_isRightRegularBand_twoLevelNormalBand : ¬ IsRightRegularBand TwoLevelNormalBand :=
  fun h ↦ by
    have heq := h.2 (twoLevelBot true false) (twoLevelBot false false)
    simp only [twoLevelBot_mul_twoLevelBot] at heq
    exact Bool.false_ne_true.symm (twoLevelBot_injective heq).1

/-- Adjoining an identity to `RightZeroSemigroup Bool` yields a band. -/
theorem isBand_withOne_rightZeroSemigroup_bool :
    IsBand (WithOne (RightZeroSemigroup Bool)) := fun x ↦ by
  cases x with
  | one => exact mul_one 1
  | coe a => rw [← WithOne.coe_mul, RightZeroSemigroup.mul_eq]

/-- Adjoining an identity to `RightZeroSemigroup Bool` yields a right regular band. -/
theorem isRightRegularBand_withOne_rightZeroSemigroup_bool :
    IsRightRegularBand (WithOne (RightZeroSemigroup Bool)) :=
  ⟨isBand_withOne_rightZeroSemigroup_bool, fun e f ↦ by
    cases e with
    | one => simp only [one_mul, mul_one]
    | coe a =>
      cases f with
      | one => simp only [one_mul, mul_one, ← WithOne.coe_mul, RightZeroSemigroup.mul_eq]
      | coe b => simp only [← WithOne.coe_mul, RightZeroSemigroup.mul_eq]⟩

/-- Adjoining an identity to `RightZeroSemigroup Bool` fails to be a normal band, separating
normal bands from right regular bands. -/
theorem not_isNormalBand_withOne_rightZeroSemigroup_bool :
    ¬ IsNormalBand (WithOne (RightZeroSemigroup Bool)) := fun h ↦ by
  have heq := h.mul_normal (1 : WithOne (RightZeroSemigroup Bool))
    (↑(⟨false⟩ : RightZeroSemigroup Bool)) (↑(⟨true⟩ : RightZeroSemigroup Bool))
  simp only [one_mul, mul_one, ← WithOne.coe_mul, RightZeroSemigroup.mul_eq,
    WithOne.coe_inj, RightZeroSemigroup.ext_iff] at heq
  exact Bool.false_ne_true.symm heq

end NontrivialWitnesses

end Semigroup
