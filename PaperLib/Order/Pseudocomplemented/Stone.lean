module

public import PaperLib.Order.Pseudocomplemented.Basic
public import Mathlib.Order.PFilter
public import Mathlib.Order.WithBotTop

import Mathlib.Data.Fin.Basic

/-!
# Stone Lattices, Dense Filters, and Pseudocomplemented Lattice Congruences

This module develops Stone lattices (`PaperLib.IsStoneLattice`) as bounded distributive
pseudocomplemented lattices satisfying the Stone identity $x^* \sqcup x^{**} = \top$, establishes
the Stone–De Morgan law $(x \sqcap y)^* = x^* \sqcup y^*$ and double-complement join distributivity
$(x \sqcup y)^{**} = x^{**} \sqcup y^{**}$, constructs the canonical dense-element filter
(`PaperLib.ComplPseudocomplementedLattice.denseFilter`), proves equational characterizations of
Stone lattices via implication operations (`PaperLib.ComplPseudocomplementedLattice.ofImp`,
`PaperLib.IsStoneLattice.ofImp`,
`PaperLib.IsStoneLattice.exists_isStoneLattice_compl_eq_imp_bot_iff`),
defines congruences of pseudocomplemented lattices (`PaperLib.PseudocomplementedLatticeCon`)
together with their complete lattice structure, and provides finite separation witnesses, all proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.ComplPseudocomplementedLattice.inf_compl_inf_eq_self`,
  `PaperLib.ComplPseudocomplementedLattice.inf_compl_inf_eq`,
  `PaperLib.ComplPseudocomplementedLattice.denseElements`,
  `PaperLib.ComplPseudocomplementedLattice.denseFilter`: non-distributive absorption identities
  $a \sqcap (a^* \sqcap b)^* = a$ and $x \sqcap (x \sqcap y)^* = x \sqcap y^*$, and the canonical
  filter of dense elements.
- `PaperLib.IsStoneLattice`, `PaperLib.IsStoneLattice.compl_inf_eq`,
  `PaperLib.IsStoneLattice.compl_compl_sup_eq`, `PaperLib.BooleanAlgebra.isStoneLattice`,
  `PaperLib.IsStoneLattice.of_total`, `PaperLib.Prod.instIsStoneLattice`,
  `PaperLib.Pi.instIsStoneLattice`, `PaperLib.OrderIso.isStoneLattice`: Stone lattice typeclass,
  Stone–De Morgan and double-complement join identities, canonical instances, and closure under
  products and order isomorphisms.
- `PaperLib.ComplPseudocomplementedLattice.ofImp`, `PaperLib.IsStoneLattice.ofImp`,
  `PaperLib.IsStoneLattice.imp_identities`,
  `PaperLib.IsStoneLattice.exists_isStoneLattice_compl_eq_imp_bot_iff`: equational characterization
  of Stone lattices via a binary implication operation on a bounded distributive lattice.
- `PaperLib.PseudocomplementedLatticeCon`,
  `PaperLib.PseudocomplementedLatticeCon.instCompleteLattice`,
  `PaperLib.PseudocomplementedLatticeCon.oneClass`: congruences of pseudocomplemented lattices and
  their complete lattice structure.
- `PaperLib.WithTop.instComplPseudocomplementedLattice`,
  `PaperLib.ComplPseudocomplementedLattice.exists_nonBoolean_stone`,
  `PaperLib.ComplPseudocomplementedLattice.exists_distrib_not_stone`,
  `PaperLib.PentagonN5.forall_compl_sup_compl_compl`: separation witnesses between Boolean algebras,
  Stone lattices, distributive pseudocomplemented lattices, and non-distributive lattices satisfying
  the Stone identity.

## References

- R. Balbes and A. Horn (1970), *Stone lattices*, Duke Math. J. 37(3), 537–545,
  DOI `10.1215/s0012-7094-70-03768-3`.
- W. H. Cornish (1973), *Congruences on distributive pseudocomplemented lattices*,
  Bull. Austral. Math. Soc. 8(2), 161–179, DOI `10.1017/s0004972700042404`.
- G. Grätzer (2011), *Lattice Theory: Foundation*, Springer/Birkhäuser,
  DOI `10.1007/978-3-0348-0018-1`, ISBN `978-3-0348-0018-1`.
* Ivan Chajda, Helmut Länger, *Implications in pseudocomplemented and Stone lattices*,
  arXiv:2401.05541 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Dense Filters and Pseudocomplement Absorption -/

namespace ComplPseudocomplementedLattice

section DenseFilter

/-- Non-distributive pseudocomplement absorption identity `a ⊓ (aᶜ ⊓ b)ᶜ = a`. -/
@[simp, grind =]
theorem inf_compl_inf_eq_self {L : Type*} [ComplPseudocomplementedLattice L] (a b : L) :
    a ⊓ (aᶜ ⊓ b)ᶜ = a :=
  inf_eq_left.mpr ((le_compl_compl a).trans (compl_anti inf_le_left))

/-- Non-distributive pseudocomplement meet absorption `x ⊓ (x ⊓ y)ᶜ = x ⊓ yᶜ`. -/
@[simp, grind =]
theorem inf_compl_inf_eq {L : Type*} [ComplPseudocomplementedLattice L] (x y : L) :
    x ⊓ (x ⊓ y)ᶜ = x ⊓ yᶜ := by
  refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left x (compl_anti inf_le_right))
  rw [le_compl_iff_inf_eq_bot]
  calc
    y ⊓ (x ⊓ (x ⊓ y)ᶜ) = (x ⊓ y) ⊓ (x ⊓ y)ᶜ := by rw [← inf_assoc, inf_comm y x]
    _ = ⊥ := inf_compl_eq_bot (x ⊓ y)

/-- The set `D(L) = {x : L | IsDense x}` of dense elements of a pseudocomplemented lattice. -/
@[expose]
def denseElements (L : Type*) [ComplPseudocomplementedLattice L] : Set L :=
  { x : L | IsDense x }

lemma denseElements_def (L : Type*) [ComplPseudocomplementedLattice L] :
    denseElements L = { x : L | IsDense x } := rfl

@[simp, grind =]
theorem mem_denseElements {L : Type*} [ComplPseudocomplementedLattice L] {x : L} :
    x ∈ denseElements L ↔ IsDense x := Iff.rfl

/-- The canonical filter `D(L)` of dense elements of a pseudocomplemented lattice. -/
@[expose]
def denseFilter (L : Type*) [ComplPseudocomplementedLattice L] : _root_.Order.PFilter L :=
  _root_.Order.IsPFilter.toPFilter (F := denseElements L) <| _root_.Order.IsPFilter.of_def
    ⟨(⊥ : L)ᶜ, isDense_compl_bot⟩
    (fun x hx y hy ↦ ⟨x ⊓ y, hx.inf hy, inf_le_left, inf_le_right⟩)
    (fun hxy hx ↦ hx.mono hxy)

@[simp, grind =]
theorem mem_denseFilter {L : Type*} [ComplPseudocomplementedLattice L] {x : L} :
    x ∈ denseFilter L ↔ IsDense x :=
  Iff.rfl

theorem coe_denseFilter (L : Type*) [ComplPseudocomplementedLattice L] :
    (denseFilter L : Set L) = denseElements L :=
  Set.ext fun _ ↦ mem_denseFilter

end DenseFilter

end ComplPseudocomplementedLattice

/-! ### Stone Lattices and Stone Calculus -/

/-- A **Stone lattice** is a distributive pseudocomplemented lattice satisfying the Stone identity
`xᶜ ⊔ xᶜᶜ = (⊥ : L)ᶜ` (equivalently `xᶜ ⊔ xᶜᶜ = ⊤` when `OrderTop L` is present). -/
class IsStoneLattice (L : Type*) [ComplPseudocomplementedLattice L] : Prop where
  /-- Distributivity of the underlying lattice. -/
  le_sup_inf : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)
  /-- The Stone identity `xᶜ ⊔ xᶜᶜ = (⊥ : L)ᶜ`. -/
  compl_sup_compl_compl : ∀ x : L, xᶜ ⊔ xᶜᶜ = (⊥ : L)ᶜ

instance IsStoneLattice.toIsDistribLattice (L : Type*) [ComplPseudocomplementedLattice L]
    [IsStoneLattice L] : IsDistribLattice L where
  le_sup_inf := IsStoneLattice.le_sup_inf

theorem isStoneLattice_iff (L : Type*) [ComplPseudocomplementedLattice L] :
    IsStoneLattice L ↔
      (∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) ∧ (∀ x : L, xᶜ ⊔ xᶜᶜ = (⊥ : L)ᶜ) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem isStoneLattice_of_isDistribLattice {L : Type*} [ComplPseudocomplementedLattice L]
    [IsDistribLattice L] (h : ∀ x : L, xᶜ ⊔ xᶜᶜ = (⊥ : L)ᶜ) : IsStoneLattice L :=
  ⟨IsDistribLattice.le_sup_inf, h⟩

section StoneCalculus

variable {L : Type*} [ComplPseudocomplementedLattice L]

/-- When `L` carries `[OrderTop L]` and `[IsDistribLattice L]`, `IsStoneLattice L` is equivalent
to `∀ x, xᶜ ⊔ xᶜᶜ = ⊤`. -/
theorem isStoneLattice_iff_compl_sup_compl_compl_eq_top [OrderTop L] [IsDistribLattice L] :
    IsStoneLattice L ↔ ∀ x : L, xᶜ ⊔ xᶜᶜ = ⊤ := by
  refine ⟨fun ⟨_, h⟩ x ↦ by simpa using h x, fun h ↦ ?_⟩
  exact isStoneLattice_of_isDistribLattice fun x ↦ by simpa using h x

/-- When `L` carries `[OrderTop L]` and `[IsDistribLattice L]`, `IsStoneLattice L` holds if and
only if `xᶜ` and `xᶜᶜ` are complements of each other for every `x : L`. -/
theorem isStoneLattice_iff_isCompl_compl [OrderTop L] [IsDistribLattice L] :
    let _ : BoundedOrder L := ⟨⟩
    IsStoneLattice L ↔ ∀ x : L, IsCompl xᶜ xᶜᶜ := by
  let _ : BoundedOrder L := ⟨⟩
  rw [isStoneLattice_iff_compl_sup_compl_compl_eq_top]
  exact forall_congr' fun x ↦
    ⟨fun h ↦ IsCompl.of_eq (ComplPseudocomplementedLattice.inf_compl_eq_bot xᶜ) h,
      fun h ↦ h.sup_eq_top⟩

namespace IsStoneLattice

/-- Top-element form `xᶜ ⊔ xᶜᶜ = ⊤` of the Stone identity when `[OrderTop L]` is available. -/
@[simp, grind =]
theorem compl_sup_compl_compl_eq_top [OrderTop L] [IsStoneLattice L] (x : L) :
    xᶜ ⊔ xᶜᶜ = ⊤ :=
  (isStoneLattice_iff_compl_sup_compl_compl_eq_top.mp ‹_›) x

/-- In a Stone lattice with `[OrderTop L]`, `xᶜ` and `xᶜᶜ` are complements of each other. -/
theorem isCompl_compl [OrderTop L] [IsStoneLattice L] (x : L) :
    let _ : BoundedOrder L := ⟨⟩
    IsCompl xᶜ xᶜᶜ :=
  (isStoneLattice_iff_isCompl_compl.mp ‹_›) x

/-- Second De Morgan law `(x ⊓ y)ᶜ = xᶜ ⊔ yᶜ` in a Stone lattice. -/
@[simp, grind =]
theorem compl_inf_eq [IsStoneLattice L] (x y : L) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ := by
  refine le_antisymm ?_ (ComplPseudocomplementedLattice.compl_sup_compl_le x y)
  let d : DistribLattice L := IsDistribLattice.toDistribLattice
  have h1 : (x ⊓ y)ᶜ ⊓ xᶜᶜ ≤ yᶜ := by
    rw [ComplPseudocomplementedLattice.le_compl_iff_inf_eq_bot, inf_comm y _,
      inf_comm _ xᶜᶜ, inf_assoc, ComplPseudocomplementedLattice.inf_compl_compl_eq_bot_iff,
      ← inf_assoc, inf_comm _ (x ⊓ y)ᶜ, inf_assoc]
    exact ComplPseudocomplementedLattice.compl_inf_eq_bot (x ⊓ y)
  calc
    (x ⊓ y)ᶜ = (x ⊓ y)ᶜ ⊓ (⊥ : L)ᶜ :=
      (inf_of_le_left (ComplPseudocomplementedLattice.le_compl_bot (x ⊓ y)ᶜ)).symm
    _ = (x ⊓ y)ᶜ ⊓ (xᶜ ⊔ xᶜᶜ) := by rw [IsStoneLattice.compl_sup_compl_compl x]
    _ = ((x ⊓ y)ᶜ ⊓ xᶜ) ⊔ ((x ⊓ y)ᶜ ⊓ xᶜᶜ) := @inf_sup_left L d (x ⊓ y)ᶜ xᶜ xᶜᶜ
    _ ≤ xᶜ ⊔ yᶜ := sup_le (inf_le_right.trans le_sup_left) (h1.trans le_sup_right)

/-- Double-pseudocomplement distributivity over joins `(x ⊔ y)ᶜᶜ = xᶜᶜ ⊔ yᶜᶜ` in a Stone lattice. -/
@[grind =]
theorem compl_compl_sup_eq [IsStoneLattice L] (x y : L) : (x ⊔ y)ᶜᶜ = xᶜᶜ ⊔ yᶜᶜ := by
  rw [ComplPseudocomplementedLattice.compl_sup_eq, compl_inf_eq]

end IsStoneLattice

end StoneCalculus

section StoneInstances

/-- Every `BooleanAlgebra` is a `IsStoneLattice` with respect to
`BooleanAlgebra.toComplPseudocomplementedLattice`. -/
theorem BooleanAlgebra.isStoneLattice {B : Type*} [BooleanAlgebra B] :
    @IsStoneLattice B BooleanAlgebra.toComplPseudocomplementedLattice := by
  let _ : ComplPseudocomplementedLattice B := BooleanAlgebra.toComplPseudocomplementedLattice
  refine isStoneLattice_of_isDistribLattice fun x ↦ ?_
  change xᶜ ⊔ xᶜᶜ = (⊥ : B)ᶜ
  rw [compl_compl, sup_comm, sup_compl_eq_top, compl_bot]

/-- Every totally ordered pseudocomplemented lattice is a `IsStoneLattice`. -/
theorem IsStoneLattice.of_total {L : Type*} [ComplPseudocomplementedLattice L]
    (hTotal : ∀ x y : L, x ≤ y ∨ y ≤ x) : IsStoneLattice L := by
  refine ⟨fun x y z ↦ ?_, fun x ↦ ?_⟩
  · rcases hTotal y z with hyz | hzy
    · rw [inf_eq_left.mpr hyz]
      exact inf_le_left
    · rw [inf_eq_right.mpr hzy]
      exact inf_le_right
  · rcases hTotal x xᶜ with hxx | hxc
    · obtain rfl : x = ⊥ := ComplPseudocomplementedLattice.le_compl_self_iff.mp hxx
      rw [ComplPseudocomplementedLattice.compl_compl_bot, sup_bot_eq]
    · have hbot : xᶜ = ⊥ :=
        le_bot_iff.mp ((inf_eq_right.mpr hxc).symm.trans
          (ComplPseudocomplementedLattice.inf_compl_eq_bot x)).le
      rw [hbot, bot_sup_eq]

namespace Prod

/-- Direct product of two Stone lattices is a Stone lattice. -/
instance instIsStoneLattice {L M : Type*} [ComplPseudocomplementedLattice L] [IsStoneLattice L]
    [ComplPseudocomplementedLattice M] [IsStoneLattice M] : IsStoneLattice (L × M) where
  le_sup_inf x y z :=
    ⟨IsStoneLattice.le_sup_inf x.1 y.1 z.1, IsStoneLattice.le_sup_inf x.2 y.2 z.2⟩
  compl_sup_compl_compl x := by
    ext
    · exact IsStoneLattice.compl_sup_compl_compl x.1
    · exact IsStoneLattice.compl_sup_compl_compl x.2

end Prod

namespace Pi

/-- Indexed direct product of Stone lattices is a Stone lattice. -/
instance instIsStoneLattice {ι : Type*} {L : ι → Type*}
    [∀ i, ComplPseudocomplementedLattice (L i)] [∀ i, IsStoneLattice (L i)] :
    IsStoneLattice (∀ i, L i) where
  le_sup_inf x y z i := IsStoneLattice.le_sup_inf (x i) (y i) (z i)
  compl_sup_compl_compl x := by
    ext i
    exact IsStoneLattice.compl_sup_compl_compl (x i)

end Pi

/-- Transport `IsStoneLattice` forward along an order isomorphism `e : L ≃o M`. -/
theorem OrderIso.isStoneLattice {L M : Type*} [ComplPseudocomplementedLattice L] [IsStoneLattice L]
    [Lattice M] [OrderBot M] (e : L ≃o M) :
    @IsStoneLattice M (OrderIso.complPseudocomplementedLattice e) := by
  let _ : ComplPseudocomplementedLattice M := OrderIso.complPseudocomplementedLattice e
  refine ⟨fun x y z ↦ ?_, fun y ↦ ?_⟩
  · rw [← e.symm.le_iff_le]
    simp only [map_inf, map_sup]
    exact IsStoneLattice.le_sup_inf (e.symm x) (e.symm y) (e.symm z)
  · have h1 : yᶜ = e (e.symm y)ᶜ := rfl
    have h2 : yᶜᶜ = e (e.symm y)ᶜᶜ := by
      change e (e.symm (e (e.symm y)ᶜ))ᶜ = e (e.symm y)ᶜᶜ
      rw [e.symm_apply_apply]
    have hbot : (⊥ : M)ᶜ = e (⊥ : L)ᶜ := by
      change e (e.symm (⊥ : M))ᶜ = e (⊥ : L)ᶜ
      rw [map_bot]
    rw [h2, h1, hbot, ← map_sup, IsStoneLattice.compl_sup_compl_compl]

end StoneInstances

/-! ### Equational Characterization via Implication -/

namespace ComplPseudocomplementedLattice

/-- Construct a `ComplPseudocomplementedLattice` on a bounded distributive lattice from a binary
operation `imp` satisfying `x ⊓ imp ⊥ ⊥ = x`, `x ⊓ imp x ⊥ = ⊥`, and
`x ⊓ imp (x ⊓ y) ⊥ = x ⊓ imp y ⊥`. -/
@[expose, instance_reducible]
def ofImp {L : Type*} [DistribLattice L] [BoundedOrder L] (imp : L → L → L)
    (h1 : ∀ x : L, x ⊓ imp ⊥ ⊥ = x) (h2 : ∀ x : L, x ⊓ imp x ⊥ = ⊥)
    (h3 : ∀ x y : L, x ⊓ imp (x ⊓ y) ⊥ = x ⊓ imp y ⊥) : ComplPseudocomplementedLattice L where
  compl x := imp x ⊥
  inf_eq_bot_iff_le_compl a b := by
    refine ⟨fun hab ↦ ?_, fun hba ↦ ?_⟩
    · have h := h3 b a
      rw [inf_comm b a, hab, h1 b] at h
      exact inf_eq_left.mp h.symm
    · exact le_bot_iff.mp ((inf_le_inf_left a hba).trans_eq (h2 a))

@[simp]
theorem ofImp_compl {L : Type*} [DistribLattice L] [BoundedOrder L] (imp : L → L → L)
    (h1 : ∀ x : L, x ⊓ imp ⊥ ⊥ = x) (h2 : ∀ x : L, x ⊓ imp x ⊥ = ⊥)
    (h3 : ∀ x y : L, x ⊓ imp (x ⊓ y) ⊥ = x ⊓ imp y ⊥) (x : L) :
    @Compl.compl L (ofImp imp h1 h2 h3).toCompl x = imp x ⊥ := rfl

end ComplPseudocomplementedLattice

namespace IsStoneLattice

/-- Construct a `IsStoneLattice` on a bounded distributive lattice from a binary operation `imp`
satisfying the three pseudocomplement identities plus `imp x ⊥ ⊔ imp (imp x ⊥) ⊥ = ⊤`. -/
theorem ofImp {L : Type*} [DistribLattice L] [BoundedOrder L] (imp : L → L → L)
    (h1 : ∀ x : L, x ⊓ imp ⊥ ⊥ = x) (h2 : ∀ x : L, x ⊓ imp x ⊥ = ⊥)
    (h3 : ∀ x y : L, x ⊓ imp (x ⊓ y) ⊥ = x ⊓ imp y ⊥)
    (h4 : ∀ x : L, imp x ⊥ ⊔ imp (imp x ⊥) ⊥ = ⊤) :
    @IsStoneLattice L (ComplPseudocomplementedLattice.ofImp imp h1 h2 h3) := by
  let _ : ComplPseudocomplementedLattice L := ComplPseudocomplementedLattice.ofImp imp h1 h2 h3
  rw [isStoneLattice_iff_compl_sup_compl_compl_eq_top]
  exact h4

/-- Any Stone lattice with `[OrderTop L]` satisfies the four equational implication identities
with respect to any binary operation `imp` satisfying `∀ x, imp x ⊥ = xᶜ`. -/
theorem imp_identities {L : Type*} [ComplPseudocomplementedLattice L] [OrderTop L]
    [IsStoneLattice L] (imp : L → L → L) (himp : ∀ x : L, imp x ⊥ = xᶜ) :
    (∀ x : L, x ⊓ imp ⊥ ⊥ = x) ∧
    (∀ x : L, x ⊓ imp x ⊥ = ⊥) ∧
    (∀ x y : L, x ⊓ imp (x ⊓ y) ⊥ = x ⊓ imp y ⊥) ∧
    (∀ x : L, imp x ⊥ ⊔ imp (imp x ⊥) ⊥ = ⊤) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_⟩
  · simp [himp]
  · simp [himp]
  · rw [himp, himp, ComplPseudocomplementedLattice.inf_compl_inf_eq]
  · simp [himp]

private theorem imp_identities_of_eq {L : Type*} (imp : L → L → L)
    [d : DistribLattice L] [b : @BoundedOrder L d.toLE]
    (lat : Lattice L) (obot : @OrderBot L lat.toLE) (c : Compl L)
    (hiff : ∀ x y : L, @Min.min L lat.toMin x y = @Bot.bot L obot.toBot ↔
      @LE.le L lat.toLE y (c.compl x))
    (hstone : @IsStoneLattice L
      { toLattice := lat, toOrderBot := obot, toCompl := c, inf_eq_bot_iff_le_compl := hiff })
    (hlat : lat = d.toLattice)
    (himp : ∀ x : L, c.compl x = imp x (@Bot.bot L obot.toBot))
    (bot0 : L) (hbot0 : bot0 = @Bot.bot L b.toBot)
    (inf0 : L → L → L) (hinf0 : inf0 = @Min.min L d.toMin)
    (sup0 : L → L → L) (hsup0 : sup0 = @Max.max L d.toMax)
    (top0 : L) (htop0 : top0 = @Top.top L b.toTop) :
    (∀ x : L, inf0 x (imp bot0 bot0) = x) ∧
    (∀ x : L, inf0 x (imp x bot0) = bot0) ∧
    (∀ x y : L, inf0 x (imp (inf0 x y) bot0) = inf0 x (imp y bot0)) ∧
    (∀ x : L, sup0 (imp x bot0) (imp (imp x bot0) bot0) = top0) := by
  subst hlat hbot0 hinf0 hsup0 htop0
  rcases obot with ⟨hbot_le⟩
  rename_i b_bot
  rcases b_bot with ⟨bot'⟩
  have hbot : bot' = ⊥ := le_antisymm (hbot_le ⊥) bot_le
  subst hbot
  let inst' : ComplPseudocomplementedLattice L :=
    { toLattice := d.toLattice
      toOrderBot := ⟨hbot_le⟩
      toCompl := c
      inf_eq_bot_iff_le_compl := hiff }
  have hstone' : @IsStoneLattice L inst' := hstone
  exact @imp_identities L inst' b.toOrderTop hstone' imp fun x ↦ (himp x).symm

/-- Equational characterization of Stone lattices via a binary implication operation `imp`:
a bounded distributive lattice `(L, ⊔, ⊓, ⊥, ⊤)` admits a Stone lattice structure with
pseudocomplement `xᶜ = imp x ⊥` if and only if `imp` satisfies the four Stone implication
identities. -/
theorem exists_isStoneLattice_compl_eq_imp_bot_iff {L : Type*} [d : DistribLattice L]
    [b : BoundedOrder L] (imp : L → L → L) :
    (∃ inst : ComplPseudocomplementedLattice L,
        inst.toLattice = d.toLattice ∧
        @IsStoneLattice L inst ∧
        ∀ x : L, @Compl.compl L inst.toCompl x = imp x ⊥) ↔
      (∀ x : L, x ⊓ imp ⊥ ⊥ = x) ∧
      (∀ x : L, x ⊓ imp x ⊥ = ⊥) ∧
      (∀ x y : L, x ⊓ imp (x ⊓ y) ⊥ = x ⊓ imp y ⊥) ∧
      (∀ x : L, imp x ⊥ ⊔ imp (imp x ⊥) ⊥ = ⊤) := by
  constructor
  · rintro ⟨inst, hlat, hstone, himp⟩
    exact @imp_identities_of_eq L imp d b inst.toLattice inst.toOrderBot inst.toCompl
      inst.inf_eq_bot_iff_le_compl hstone hlat himp
      (@Bot.bot L b.toBot) rfl (@Min.min L d.toMin) rfl (@Max.max L d.toMax) rfl
      (@Top.top L b.toTop) rfl
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨ComplPseudocomplementedLattice.ofImp imp h1 h2 h3, rfl,
      ofImp imp h1 h2 h3 h4, fun _ ↦ rfl⟩

end IsStoneLattice

/-! ### Congruences of Pseudocomplemented Lattices -/

/-- A congruence relation on a pseudocomplemented lattice `(L, ⊔, ⊓, ᶜ, ⊥)`, i.e. a lattice
congruence compatible with pseudocomplementation `ᶜ`. -/
structure PseudocomplementedLatticeCon (L : Type*) [ComplPseudocomplementedLattice L]
    extends LatticeCon L where
  /-- Compatibility of the congruence with pseudocomplementation `ᶜ`. -/
  compl' : ∀ {x y : L}, r x y → r xᶜ yᶜ

namespace PseudocomplementedLatticeCon

section Basic

variable {L : Type*} [ComplPseudocomplementedLattice L]

/-- Coerce a `PseudocomplementedLatticeCon L` to its underlying binary relation. -/
instance instFunLike : FunLike (PseudocomplementedLatticeCon L) L (L → Prop) where
  coe c := c.r
  coe_injective c₁ c₂ h := by
    rcases c₁ with ⟨⟨⟨r₁, _⟩, _, _⟩, _⟩
    rcases c₂ with ⟨⟨⟨r₂, _⟩, _, _⟩, _⟩
    subst h
    rfl

@[simp]
lemma coe_toLatticeCon (c : PseudocomplementedLatticeCon L) (x y : L) :
    c.toLatticeCon x y ↔ c x y := Iff.rfl

lemma rel_eq_coe (c : PseudocomplementedLatticeCon L) : c.r = c := rfl

/-- Two congruences on a pseudocomplemented lattice coincide iff they relate the same pairs. -/
@[ext]
theorem ext {c₁ c₂ : PseudocomplementedLatticeCon L} (h : ∀ x y : L, c₁ x y ↔ c₂ x y) :
    c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun x ↦ funext fun y ↦ propext (h x y)

/-- Reflexivity of `c : PseudocomplementedLatticeCon L`. -/
theorem refl (c : PseudocomplementedLatticeCon L) (x : L) : c x x :=
  c.toLatticeCon.refl x

/-- Symmetry of `c : PseudocomplementedLatticeCon L`. -/
theorem symm (c : PseudocomplementedLatticeCon L) {x y : L} (h : c x y) : c y x :=
  c.toLatticeCon.symm h

/-- Transitivity of `c : PseudocomplementedLatticeCon L`. -/
theorem trans (c : PseudocomplementedLatticeCon L) {x y z : L} (h₁ : c x y) (h₂ : c y z) :
    c x z :=
  c.toLatticeCon.trans h₁ h₂

/-- Compatibility of `c : PseudocomplementedLatticeCon L` with binary joins. -/
theorem sup_rel (c : PseudocomplementedLatticeCon L) {a₁ b₁ a₂ b₂ : L}
    (h₁ : c a₁ b₁) (h₂ : c a₂ b₂) : c (a₁ ⊔ a₂) (b₁ ⊔ b₂) :=
  c.toLatticeCon.sup h₁ h₂

/-- Compatibility of `c : PseudocomplementedLatticeCon L` with binary meets. -/
theorem inf_rel (c : PseudocomplementedLatticeCon L) {a₁ b₁ a₂ b₂ : L}
    (h₁ : c a₁ b₁) (h₂ : c a₂ b₂) : c (a₁ ⊓ a₂) (b₁ ⊓ b₂) :=
  c.toLatticeCon.inf h₁ h₂

/-- Compatibility of `c : PseudocomplementedLatticeCon L` with pseudocomplementation. -/
theorem compl (c : PseudocomplementedLatticeCon L) {x y : L} (h : c x y) : c xᶜ yᶜ :=
  c.compl' h

/-- Partial order on `PseudocomplementedLatticeCon L` by relational inclusion. -/
instance instPartialOrder : PartialOrder (PseudocomplementedLatticeCon L) where
  le c₁ c₂ := ∀ ⦃x y : L⦄, c₁ x y → c₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

lemma le_def {c₁ c₂ : PseudocomplementedLatticeCon L} :
    c₁ ≤ c₂ ↔ ∀ ⦃x y : L⦄, c₁ x y → c₂ x y := Iff.rfl

/-- Bounded order on `PseudocomplementedLatticeCon L`. -/
noncomputable instance instBoundedOrder : BoundedOrder (PseudocomplementedLatticeCon L) where
  bot :=
    { toLatticeCon := ⊥
      compl' := fun h ↦ h ▸ rfl }
  bot_le c x _ h := h ▸ c.refl x
  top :=
    { toLatticeCon := ⊤
      compl' := fun _ ↦ trivial }
  le_top _ _ _ _ := trivial

@[simp, grind =]
theorem bot_apply (x y : L) : (⊥ : PseudocomplementedLatticeCon L) x y ↔ x = y := Iff.rfl

@[simp, grind =]
theorem top_apply (x y : L) : (⊤ : PseudocomplementedLatticeCon L) x y ↔ True := Iff.rfl

/-- Binary meet of congruences on a pseudocomplemented lattice. -/
noncomputable instance instMin : Min (PseudocomplementedLatticeCon L) where
  min c₁ c₂ :=
    { toLatticeCon := c₁.toLatticeCon ⊓ c₂.toLatticeCon
      compl' := fun h ↦ ⟨c₁.compl h.1, c₂.compl h.2⟩ }

/-- Arbitrary infimum of congruences on a pseudocomplemented lattice. -/
noncomputable instance instInfSet : InfSet (PseudocomplementedLatticeCon L) where
  sInf S :=
    { toLatticeCon := sInf (toLatticeCon '' S)
      compl' := by
        rintro x y h _ ⟨c, hc, rfl⟩
        exact c.compl (h c.toLatticeCon ⟨c, hc, rfl⟩) }

@[simp, grind =]
lemma inf_apply (c₁ c₂ : PseudocomplementedLatticeCon L) (x y : L) :
    (c₁ ⊓ c₂) x y ↔ c₁ x y ∧ c₂ x y := Iff.rfl

@[simp, grind =]
lemma sInf_apply (S : Set (PseudocomplementedLatticeCon L)) (x y : L) :
    sInf S x y ↔ ∀ c ∈ S, c x y := by
  change (∀ c' ∈ toLatticeCon '' S, c' x y) ↔ ∀ c ∈ S, c x y
  simp

/-- Complete lattice structure on `PseudocomplementedLatticeCon L`. -/
noncomputable instance instCompleteLattice : CompleteLattice (PseudocomplementedLatticeCon L) where
  inf := Min.min
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top _ _ _ _ := trivial
  bot := ⊥
  bot_le c x _ h := h ▸ c.refl x
  __ := completeLatticeOfInf (PseudocomplementedLatticeCon L) fun S ↦
    ⟨fun c hc _ _ h ↦ (sInf_apply S _ _).mp h c hc,
     fun _ hb _ _ h ↦ (sInf_apply S _ _).mpr fun _ hc ↦ hb hc h⟩

/-- The congruence class `[⊤]c = {x : L | c ⊤ x}` of the greatest element `⊤` modulo
`c : PseudocomplementedLatticeCon L`. -/
@[expose]
def oneClass [OrderTop L] (c : PseudocomplementedLatticeCon L) : Set L :=
  { x : L | c ⊤ x }

lemma oneClass_def [OrderTop L] (c : PseudocomplementedLatticeCon L) :
    c.oneClass = { x : L | c ⊤ x } := rfl

@[simp, grind =]
theorem mem_oneClass [OrderTop L] (c : PseudocomplementedLatticeCon L) {x : L} :
    x ∈ c.oneClass ↔ c ⊤ x := Iff.rfl

end Basic

end PseudocomplementedLatticeCon

/-! ### Finite Separation Witnesses -/

section Witnesses

namespace WithTop

/-- Equip `WithTop L` with a canonical `ComplPseudocomplementedLattice` structure whenever `L` is a
`ComplPseudocomplementedLattice` with decidable equality at `⊥`. -/
instance instComplPseudocomplementedLattice {L : Type*} [ComplPseudocomplementedLattice L]
    [DecidablePred (· = (⊥ : L))] : ComplPseudocomplementedLattice (_root_.WithTop L) where
  compl
    | ⊤ => ⊥
    | (a : L) => if a = ⊥ then ⊤ else ((aᶜ : L) : _root_.WithTop L)
  inf_eq_bot_iff_le_compl u v := by
    cases u with
    | top =>
      simp
    | coe a =>
      by_cases ha : a = ⊥
      · subst ha
        simp
      · simp only [ha, ↓reduceIte]
        cases v with
        | top =>
          simp [ha]
        | coe b =>
          change ((a ⊓ b : L) : _root_.WithTop L) = ((⊥ : L) : _root_.WithTop L) ↔
            (b : _root_.WithTop L) ≤ ((aᶜ : L) : _root_.WithTop L)
          rw [_root_.WithTop.coe_eq_coe, _root_.WithTop.coe_le_coe,
            ComplPseudocomplementedLattice.inf_eq_bot_iff_le_compl]

@[simp, grind =]
theorem compl_coe {L : Type*} [ComplPseudocomplementedLattice L] [DecidablePred (· = (⊥ : L))]
    (a : L) : (a : _root_.WithTop L)ᶜ = if a = ⊥ then ⊤ else ((aᶜ : L) : _root_.WithTop L) := rfl

end WithTop

namespace ComplPseudocomplementedLattice

/-- Non-Boolean Stone lattice witness: `Bool × Fin 3` equipped with coordinatewise
pseudocomplementation is a nontrivial Stone lattice that is not a Boolean algebra. -/
theorem exists_nonBoolean_stone :
    ∃ (L : Type) (_ : ComplPseudocomplementedLattice L) (_ : OrderTop L),
      IsStoneLattice L ∧ Nontrivial L ∧ ∃ x : L, xᶜᶜ ≠ x := by
  let _ : ComplPseudocomplementedLattice Bool := BooleanAlgebra.toComplPseudocomplementedLattice
  let _ : ComplPseudocomplementedLattice (Fin 3) := HeytingAlgebra.toComplPseudocomplementedLattice
  have hStoneBool : IsStoneLattice Bool := BooleanAlgebra.isStoneLattice
  have hStoneFin3 : IsStoneLattice (Fin 3) := IsStoneLattice.of_total le_total
  refine ⟨Bool × Fin 3, inferInstance, inferInstance, inferInstance,
    inferInstance, (true, 1), ?_⟩
  decide

/-- Non-Stone distributive witness: `WithTop (Bool × Bool)` is a nontrivial bounded distributive
pseudocomplemented lattice failing the Stone identity. -/
theorem exists_distrib_not_stone :
    ∃ (L : Type) (_ : ComplPseudocomplementedLattice L) (_ : OrderTop L),
      IsDistribLattice L ∧ Nontrivial L ∧ ¬ IsStoneLattice L := by
  let _ : ComplPseudocomplementedLattice (Bool × Bool) :=
    BooleanAlgebra.toComplPseudocomplementedLattice
  refine ⟨_root_.WithTop (Bool × Bool), inferInstance, inferInstance, inferInstance,
    inferInstance, fun h ↦ ?_⟩
  have htop : ((true, false) : _root_.WithTop (Bool × Bool))ᶜ ⊔
      ((true, false) : _root_.WithTop (Bool × Bool))ᶜᶜ = ⊤ :=
    @IsStoneLattice.compl_sup_compl_compl_eq_top (_root_.WithTop (Bool × Bool)) _ _ h (true, false)
  revert htop
  decide

end ComplPseudocomplementedLattice

namespace PentagonN5

/-- The non-modular pentagon lattice `PentagonN5` satisfies the Stone identity `xᶜ ⊔ xᶜᶜ = ⊤`
identically despite failing distributivity. -/
theorem forall_compl_sup_compl_compl : ∀ x : _root_.PentagonN5, xᶜ ⊔ xᶜᶜ = ⊤ := by
  intro x
  cases x <;> decide

end PentagonN5

end Witnesses

end PaperLib

end
