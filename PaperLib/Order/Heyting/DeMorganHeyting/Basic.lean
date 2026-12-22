/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# De Morgan Heyting Algebras and Infinite Distributivity

This module defines De Morgan Heyting algebras (`PaperLib.DeMorganHeytingAlgebra`) and complete De
Morgan Heyting algebras (`PaperLib.CompleteDeMorganHeytingAlgebra`) on top of `HeytingAlgebra`,
`Order.Frame`, and `InvolutionLattice.DeMorganAlgebra`, and develops:

1. **Axioms and JID/MID equivalence**: equivalence between the join-infinite distributive law (JID)
   and frame/Heyting structure on a complete lattice (`PaperLib.Order.jid_iff_exists_frame`),
   arbitrary supremum/infimum De Morgan laws (`PaperLib.InvolutionLattice.inv_sSup`,
   `PaperLib.InvolutionLattice.inv_sInf`, `PaperLib.InvolutionLattice.inv_iSup`,
   `PaperLib.InvolutionLattice.inv_iInf`), and automatic verification of the meet-infinite
   distributive law (MID) (`PaperLib.CompleteDeMorganHeytingAlgebra.sup_sInf_eq`,
   `PaperLib.CompleteDeMorganHeytingAlgebra.sup_iInf_eq`) and coframe/complete-distributive
   structure.
2. **Canonical constructions**: Boolean algebras and complete Boolean algebras
   (`PaperLib.BooleanAlgebra.toDeMorganHeytingAlgebra`,
   `PaperLib.CompleteBooleanAlgebra.toCompleteDeMorganHeytingAlgebra`), binary products
   (`PaperLib.Prod.instDeMorganHeytingAlgebra`,
   `PaperLib.Prod.instCompleteDeMorganHeytingAlgebra`), and pointwise indexed function algebras
   (`PaperLib.Pi.instDeMorganHeytingAlgebra`, `PaperLib.Pi.instCompleteDeMorganHeytingAlgebra`).
3. **De Morgan implication**: the unary-involution implication
   `PaperLib.InvolutionLattice.deMorganImp` ($a \to b := a' \vee b$), its boundary and monotonicity
   laws, and its coincidence with Heyting implication on Boolean algebras
   (`PaperLib.InvolutionLattice.deMorganImp_eq_himp_of_boolean`).

## Main declarations

- `PaperLib.DeMorganHeytingAlgebra`, `PaperLib.CompleteDeMorganHeytingAlgebra`,
  `PaperLib.CompleteDeMorganHeytingAlgebra.ofMinimalAxioms`,
  `PaperLib.CompleteDeMorganHeytingAlgebra.ofFrame`: typeclasses and constructors for De Morgan
  Heyting algebras and complete De Morgan Heyting algebras.
- `PaperLib.Order.jid_iff_exists_frame`, `PaperLib.InvolutionLattice.inv_sSup`,
  `PaperLib.InvolutionLattice.inv_sInf`, `PaperLib.InvolutionLattice.inv_iSup`,
  `PaperLib.InvolutionLattice.inv_iInf`, `PaperLib.CompleteDeMorganHeytingAlgebra.sup_sInf_eq`,
  `PaperLib.CompleteDeMorganHeytingAlgebra.sInf_sup_eq`,
  `PaperLib.CompleteDeMorganHeytingAlgebra.sup_iInf_eq`,
  `PaperLib.CompleteDeMorganHeytingAlgebra.iInf_sup_eq`,
  `PaperLib.CompleteDeMorganHeytingAlgebra.coframeMinimalAxioms`,
  `PaperLib.CompleteDeMorganHeytingAlgebra.toCoframe`,
  `PaperLib.CompleteDeMorganHeytingAlgebra.toCompleteDistribLattice`: JID equivalence, infinitary
  De Morgan laws, MID identities, and coframe/complete-distributive bridges.
- `PaperLib.BooleanAlgebra.toDeMorganHeytingAlgebra`,
  `PaperLib.CompleteBooleanAlgebra.toCompleteDeMorganHeytingAlgebra`,
  `PaperLib.Prod.instDeMorganHeytingAlgebra`, `PaperLib.Prod.instCompleteDeMorganHeytingAlgebra`,
  `PaperLib.Pi.instDeMorganHeytingAlgebra`, `PaperLib.Pi.instCompleteDeMorganHeytingAlgebra`:
  standard algebraic and pointwise function instances.
- `PaperLib.InvolutionLattice.deMorganImp`: De Morgan implication $a' \vee b$ and its calculus.

## References

* Jouni Järvinen, Michiro Kondo, *Relational correspondences for L-fuzzy rough approximations
  defined on De Morgan Heyting algebras*, arXiv:2307.16055 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib

section DeMorganHeytingClasses

/-- A **De Morgan Heyting algebra** is a Heyting algebra equipped with an antitone involution
`InvolutionLattice.inv` making it simultaneously a De Morgan algebra. -/
class DeMorganHeytingAlgebra (L : Type*) extends
    HeytingAlgebra L, _root_.InvolutionLattice.DeMorganAlgebra L

/-- A **complete De Morgan Heyting algebra** is a complete lattice equipped with both a frame
(complete Heyting algebra) structure and an antitone involution. -/
class CompleteDeMorganHeytingAlgebra (L : Type*) extends
    _root_.Order.Frame L, DeMorganHeytingAlgebra L

namespace CompleteDeMorganHeytingAlgebra

/-- Construct a `CompleteDeMorganHeytingAlgebra` from a complete lattice satisfying the
join-infinite distributive law (`Order.Frame.MinimalAxioms`) and equipped with an antitone
involution `f`. -/
@[expose, instance_reducible]
def ofMinimalAxioms {L : Type*} [CompleteLattice L]
    (minAx : _root_.Order.Frame.MinimalAxioms L)
    (f : L → L) (hanti : ∀ ⦃a b : L⦄, a ≤ b → f b ≤ f a)
    (hinv : ∀ a : L, f (f a) = a) : CompleteDeMorganHeytingAlgebra L where
  __ := _root_.Order.Frame.ofMinimalAxioms minAx
  __ := @_root_.Order.Frame.toDistribLattice L (_root_.Order.Frame.ofMinimalAxioms minAx)
  inv := f
  inv_antitone := hanti
  inv_inv := hinv

/-- Definitional unfolding of `PaperLib.CompleteDeMorganHeytingAlgebra.ofMinimalAxioms`. -/
lemma ofMinimalAxioms_def {L : Type*} [CompleteLattice L]
    (minAx : _root_.Order.Frame.MinimalAxioms L)
    (f : L → L) (hanti : ∀ ⦃a b : L⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : L, f (f a) = a) :
    ofMinimalAxioms minAx f hanti hinv =
      { __ := _root_.Order.Frame.ofMinimalAxioms minAx
        __ := @_root_.Order.Frame.toDistribLattice L (_root_.Order.Frame.ofMinimalAxioms minAx)
        inv := f
        inv_antitone := hanti
        inv_inv := hinv } :=
  rfl

/-- Evaluation of the involution constructed by
`PaperLib.CompleteDeMorganHeytingAlgebra.ofMinimalAxioms`. -/
lemma inv_ofMinimalAxioms {L : Type*} [CompleteLattice L]
    (minAx : _root_.Order.Frame.MinimalAxioms L)
    (f : L → L) (hanti : ∀ ⦃a b : L⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : L, f (f a) = a)
    (a : L) :
    @_root_.InvolutionLattice.inv L
      (ofMinimalAxioms minAx f hanti hinv).toInvolutionLattice a = f a :=
  rfl

/-- Construct a `CompleteDeMorganHeytingAlgebra` from an `Order.Frame` equipped with an antitone
involution `f`. -/
@[expose, instance_reducible]
def ofFrame {L : Type*} [_root_.Order.Frame L] (f : L → L)
    (hanti : ∀ ⦃a b : L⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : L, f (f a) = a) :
    CompleteDeMorganHeytingAlgebra L where
  __ := ‹_root_.Order.Frame L›
  __ := (inferInstance : DistribLattice L)
  inv := f
  inv_antitone := hanti
  inv_inv := hinv

/-- Definitional unfolding of `PaperLib.CompleteDeMorganHeytingAlgebra.ofFrame`. -/
lemma ofFrame_def {L : Type*} [_root_.Order.Frame L] (f : L → L)
    (hanti : ∀ ⦃a b : L⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : L, f (f a) = a) :
    ofFrame f hanti hinv =
      { __ := ‹_root_.Order.Frame L›
        __ := (inferInstance : DistribLattice L)
        inv := f
        inv_antitone := hanti
        inv_inv := hinv } :=
  rfl

/-- Evaluation of the involution constructed by
`PaperLib.CompleteDeMorganHeytingAlgebra.ofFrame`. -/
lemma inv_ofFrame {L : Type*} [_root_.Order.Frame L] (f : L → L)
    (hanti : ∀ ⦃a b : L⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : L, f (f a) = a) (a : L) :
    @_root_.InvolutionLattice.inv L (ofFrame f hanti hinv).toInvolutionLattice a = f a :=
  rfl

end CompleteDeMorganHeytingAlgebra

end DeMorganHeytingClasses

section JIDAndMID

namespace Order

/-- A complete lattice satisfies the join-infinite distributive law (JID) if and only if it admits
an `Order.Frame` (complete Heyting algebra) structure extending its complete lattice order. -/
theorem jid_iff_exists_frame {L : Type*} [CompleteLattice L] :
    (∀ (a : L) (s : Set L), a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b) ↔
      ∃ F : _root_.Order.Frame L, F.toCompleteLattice = ‹CompleteLattice L› := by
  constructor
  · intro hjid
    exact ⟨_root_.Order.Frame.ofMinimalAxioms ⟨fun a s ↦ (hjid a s).le⟩, rfl⟩
  · rintro ⟨F, hF⟩ a s
    have h := @inf_sSup_eq L F s a
    rwa [hF] at h

end Order

namespace InvolutionLattice

open _root_.InvolutionLattice

variable {L : Type*} [CompleteDeMorganHeytingAlgebra L]

/-- Infinitary De Morgan law for `sSup` in a complete De Morgan Heyting algebra:
$(\bigvee S)' = \bigwedge \{s' \mid s \in S\}$. -/
@[simp, grind =]
theorem inv_sSup (s : Set L) : inv (sSup s) = sInf (inv '' s) := by
  have h := congrArg OrderDual.ofDual ((selfDualOrderIso L).map_sSup s)
  simpa [sInf_image] using h

/-- Infinitary De Morgan law for `sInf` in a complete De Morgan Heyting algebra:
$(\bigwedge S)' = \bigvee \{s' \mid s \in S\}$. -/
@[simp, grind =]
theorem inv_sInf (s : Set L) : inv (sInf s) = sSup (inv '' s) := by
  have h := congrArg OrderDual.ofDual ((selfDualOrderIso L).map_sInf s)
  simpa [sSup_image] using h

/-- Infinitary De Morgan law for indexed suprema `iSup` in a complete De Morgan Heyting algebra:
$(\bigvee_i f_i)' = \bigwedge_i f_i'$. -/
@[simp, grind =]
theorem inv_iSup {ι : Sort*} (f : ι → L) : inv (⨆ i, f i) = ⨅ i, inv (f i) := by
  rw [iSup, inv_sSup, ← Set.range_comp, sInf_range]
  rfl

/-- Infinitary De Morgan law for indexed infima `iInf` in a complete De Morgan Heyting algebra:
$(\bigwedge_i f_i)' = \bigvee_i f_i'$. -/
@[simp, grind =]
theorem inv_iInf {ι : Sort*} (f : ι → L) : inv (⨅ i, f i) = ⨆ i, inv (f i) := by
  rw [iInf, inv_sInf, ← Set.range_comp, sSup_range]
  rfl

end InvolutionLattice

namespace CompleteDeMorganHeytingAlgebra

open _root_.InvolutionLattice PaperLib.InvolutionLattice

variable {L : Type*} [CompleteDeMorganHeytingAlgebra L]

/-- Meet-infinite distributive law (MID) for `sInf` on the right in a complete De Morgan Heyting
algebra: $a \vee \bigwedge S = \bigwedge_{b \in S} (a \vee b)$. -/
theorem sup_sInf_eq {s : Set L} {a : L} : a ⊔ sInf s = ⨅ b ∈ s, a ⊔ b := by
  apply _root_.InvolutionLattice.inv_bijective.injective
  rw [inv_sup, inv_sInf, inf_sSup_eq, inv_iInf]
  simp_rw [inv_iInf, inv_sup]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x hx ↦ ?_
    rcases hx with ⟨b, hb, rfl⟩
    exact le_iSup₂ (f := fun b (_ : b ∈ s) ↦ inv a ⊓ inv b) b hb
  · refine iSup₂_le fun b hb ↦ ?_
    exact le_iSup₂ (f := fun x (_ : x ∈ inv '' s) ↦ inv a ⊓ x) (inv b) ⟨b, hb, rfl⟩

/-- Meet-infinite distributive law (MID) for `sInf` on the left in a complete De Morgan Heyting
algebra: $(\bigwedge S) \vee b = \bigwedge_{a \in S} (a \vee b)$. -/
theorem sInf_sup_eq {s : Set L} {b : L} : sInf s ⊔ b = ⨅ a ∈ s, a ⊔ b := by
  simpa only [sup_comm] using @sup_sInf_eq L _ s b

/-- Meet-infinite distributive law (MID) for indexed infima on the right in a complete De Morgan
Heyting algebra: $a \vee \bigwedge_i f_i = \bigwedge_i (a \vee f_i)$. -/
theorem sup_iInf_eq {ι : Sort*} (a : L) (f : ι → L) : a ⊔ (⨅ i, f i) = ⨅ i, a ⊔ f i := by
  rw [iInf, sup_sInf_eq, iInf_range]

/-- Meet-infinite distributive law (MID) for indexed infima on the left in a complete De Morgan
Heyting algebra: $(\bigwedge_i f_i) \vee a = \bigwedge_i (f_i \vee a)$. -/
theorem iInf_sup_eq {ι : Sort*} (f : ι → L) (a : L) : (⨅ i, f i) ⊔ a = ⨅ i, f i ⊔ a := by
  simpa only [sup_comm] using sup_iInf_eq a f

/-- Meet-infinite distributive law (MID) for doubly indexed infima on the right. -/
theorem sup_iInf₂_eq {ι : Sort*} {κ : ι → Sort*} {f : ∀ i, κ i → L} (a : L) :
    a ⊔ (⨅ i, ⨅ j, f i j) = ⨅ i, ⨅ j, a ⊔ f i j := by
  simp only [sup_iInf_eq]

/-- Meet-infinite distributive law (MID) for doubly indexed infima on the left. -/
theorem iInf₂_sup_eq {ι : Sort*} {κ : ι → Sort*} {f : ∀ i, κ i → L} (a : L) :
    (⨅ i, ⨅ j, f i j) ⊔ a = ⨅ i, ⨅ j, f i j ⊔ a := by
  simp only [iInf_sup_eq]

variable (L) in
/-- Every complete De Morgan Heyting algebra satisfies the minimal coframe axioms (MID). -/
theorem coframeMinimalAxioms : _root_.Order.Coframe.MinimalAxioms L where
  iInf_sup_le_sup_sInf _ _ := sup_sInf_eq.ge

variable (L) in
/-- Induced coframe structure on a complete De Morgan Heyting algebra via (MID). -/
@[expose, instance_reducible]
noncomputable def toCoframe : _root_.Order.Coframe L :=
  _root_.Order.Coframe.ofMinimalAxioms (coframeMinimalAxioms L)

variable (L) in
/-- Induced complete distributive lattice structure on a complete De Morgan Heyting algebra,
combining its frame structure with the derived coframe structure. -/
@[expose, instance_reducible]
noncomputable def toCompleteDistribLattice : CompleteDistribLattice L where
  __ := (inferInstance : _root_.Order.Frame L)
  __ := toCoframe L

end CompleteDeMorganHeytingAlgebra

end JIDAndMID

section Instances

/- Safe global instance: every `BooleanAlgebra` is canonically a `DeMorganHeytingAlgebra` with
`inv a = aᶜ`. -/
/-- Every Boolean algebra is canonically a `DeMorganHeytingAlgebra` with De Morgan involution
equal to Boolean complementation. -/
instance (priority := 100) BooleanAlgebra.toDeMorganHeytingAlgebra {L : Type*} [BooleanAlgebra L] :
    DeMorganHeytingAlgebra L where
  __ := (inferInstance : HeytingAlgebra L)
  __ := (inferInstance : _root_.InvolutionLattice.DeMorganAlgebra L)

/- Safe global instance: every `CompleteBooleanAlgebra` is canonically a
`CompleteDeMorganHeytingAlgebra`. -/
/-- Every complete Boolean algebra is canonically a `CompleteDeMorganHeytingAlgebra` with De Morgan
involution equal to Boolean complementation. -/
instance (priority := 100) CompleteBooleanAlgebra.toCompleteDeMorganHeytingAlgebra
    {L : Type*} [CompleteBooleanAlgebra L] : CompleteDeMorganHeytingAlgebra L where
  __ := (inferInstance : _root_.Order.Frame L)
  __ := (inferInstance : DeMorganHeytingAlgebra L)

/-- Cartesian product of two `DeMorganHeytingAlgebra`s with coordinatewise operations. -/
instance Prod.instDeMorganHeytingAlgebra {L₁ L₂ : Type*} [DeMorganHeytingAlgebra L₁]
    [DeMorganHeytingAlgebra L₂] : DeMorganHeytingAlgebra (L₁ × L₂) where
  __ := Prod.instHeytingAlgebra
  __ := (inferInstance : DistribLattice (L₁ × L₂))
  inv x := (_root_.InvolutionLattice.inv x.1, _root_.InvolutionLattice.inv x.2)
  inv_antitone _ _ h :=
    ⟨_root_.InvolutionLattice.inv_antitone h.1, _root_.InvolutionLattice.inv_antitone h.2⟩
  inv_inv x :=
    Prod.ext (_root_.InvolutionLattice.inv_inv x.1) (_root_.InvolutionLattice.inv_inv x.2)

/-- First projection of the De Morgan involution on a binary product. -/
@[simp, grind =]
lemma InvolutionLattice.prod_inv_fst {L₁ L₂ : Type*} [DeMorganHeytingAlgebra L₁]
    [DeMorganHeytingAlgebra L₂] (x : L₁ × L₂) :
    (_root_.InvolutionLattice.inv x).1 = _root_.InvolutionLattice.inv x.1 :=
  rfl

/-- Second projection of the De Morgan involution on a binary product. -/
@[simp, grind =]
lemma InvolutionLattice.prod_inv_snd {L₁ L₂ : Type*} [DeMorganHeytingAlgebra L₁]
    [DeMorganHeytingAlgebra L₂] (x : L₁ × L₂) :
    (_root_.InvolutionLattice.inv x).2 = _root_.InvolutionLattice.inv x.2 :=
  rfl

/-- Cartesian product of two `CompleteDeMorganHeytingAlgebra`s with coordinatewise operations. -/
instance Prod.instCompleteDeMorganHeytingAlgebra {L₁ L₂ : Type*}
    [CompleteDeMorganHeytingAlgebra L₁] [CompleteDeMorganHeytingAlgebra L₂] :
    CompleteDeMorganHeytingAlgebra (L₁ × L₂) where
  __ := Prod.instFrame
  __ := Prod.instDeMorganHeytingAlgebra

/-- Pointwise `DeMorganHeytingAlgebra` structure on an indexed product `∀ i, π i`. -/
instance Pi.instDeMorganHeytingAlgebra {ι : Type*} {π : ι → Type*}
    [∀ i, DeMorganHeytingAlgebra (π i)] : DeMorganHeytingAlgebra (∀ i, π i) where
  __ := Pi.instHeytingAlgebra
  __ := (inferInstance : DistribLattice (∀ i, π i))
  inv f i := _root_.InvolutionLattice.inv (f i)
  inv_antitone _ _ h i := _root_.InvolutionLattice.inv_antitone (h i)
  inv_inv f := funext fun i ↦ _root_.InvolutionLattice.inv_inv (f i)

/-- Pointwise evaluation of `InvolutionLattice.inv` on a function space `∀ i, π i`. -/
@[simp, grind =]
lemma InvolutionLattice.pi_inv_apply {ι : Type*} {π : ι → Type*}
    [∀ i, DeMorganHeytingAlgebra (π i)] (f : ∀ i, π i) (i : ι) :
    _root_.InvolutionLattice.inv f i = _root_.InvolutionLattice.inv (f i) :=
  rfl

/-- Pointwise `CompleteDeMorganHeytingAlgebra` structure on an indexed product `∀ i, π i`. -/
instance Pi.instCompleteDeMorganHeytingAlgebra {ι : Type*} {π : ι → Type*}
    [∀ i, CompleteDeMorganHeytingAlgebra (π i)] :
    CompleteDeMorganHeytingAlgebra (∀ i, π i) where
  __ := Pi.instFrame
  __ := Pi.instDeMorganHeytingAlgebra

end Instances

section DeMorganImplication

namespace InvolutionLattice

open _root_.InvolutionLattice

/-- The **De Morgan implication** $a \to b := a' \vee b$ on an involution lattice. -/
@[expose]
def deMorganImp {L : Type*} [_root_.InvolutionLattice L] (a b : L) : L :=
  inv a ⊔ b

/-- Definitional unfolding of `PaperLib.InvolutionLattice.deMorganImp`. -/
lemma deMorganImp_def {L : Type*} [_root_.InvolutionLattice L] (a b : L) :
    deMorganImp a b = inv a ⊔ b :=
  rfl

/-- Evaluation of `PaperLib.InvolutionLattice.deMorganImp`. -/
@[grind =]
lemma deMorganImp_eq {L : Type*} [_root_.InvolutionLattice L] (a b : L) :
    deMorganImp a b = inv a ⊔ b :=
  rfl

/-- In a bounded involution lattice, $\bot \to b = \top$. -/
@[simp, grind =]
theorem deMorganImp_bot_left {L : Type*} [BoundedInvolutionLattice L] (b : L) :
    deMorganImp ⊥ b = ⊤ := by
  rw [deMorganImp_def, inv_bot, top_sup_eq]

/-- In a bounded involution lattice, $a \to \top = \top$. -/
@[simp, grind =]
theorem deMorganImp_top_right {L : Type*} [BoundedInvolutionLattice L] (a : L) :
    deMorganImp a ⊤ = ⊤ := by
  rw [deMorganImp_def, sup_top_eq]

/-- In a bounded involution lattice, $\top \to b = b$. -/
@[simp, grind =]
theorem deMorganImp_top_left {L : Type*} [BoundedInvolutionLattice L] (b : L) :
    deMorganImp ⊤ b = b := by
  rw [deMorganImp_def, inv_top, bot_sup_eq]

/-- In a bounded involution lattice, $a \to \bot = a'$. -/
@[simp, grind =]
theorem deMorganImp_bot_right {L : Type*} [BoundedInvolutionLattice L] (a : L) :
    deMorganImp a ⊥ = inv a := by
  rw [deMorganImp_def, sup_bot_eq]

/-- De Morgan implication is antitone in its first argument. -/
theorem deMorganImp_antitone_left {L : Type*} [_root_.InvolutionLattice L] (b : L) :
    Antitone (fun a : L ↦ deMorganImp a b) :=
  fun _ _ h ↦ sup_le_sup_right (inv_antitone h) b

/-- De Morgan implication is monotone in its second argument. -/
theorem deMorganImp_monotone_right {L : Type*} [_root_.InvolutionLattice L] (a : L) :
    Monotone (fun b : L ↦ deMorganImp a b) :=
  fun _ _ h ↦ sup_le_sup_left h (inv a)

/-- In any Boolean algebra (with canonical involution $a' = a^{\mathrm{c}}$), De Morgan implication
coincides with Heyting implication: $a' \vee b = a \Rightarrow b$. -/
@[grind =]
theorem deMorganImp_eq_himp_of_boolean {L : Type*} [BooleanAlgebra L] (a b : L) :
    deMorganImp a b = a ⇨ b := by
  rw [deMorganImp_def, _root_.BooleanAlgebra.inv_eq_compl, himp_eq, sup_comm]

end InvolutionLattice

end DeMorganImplication

end PaperLib
