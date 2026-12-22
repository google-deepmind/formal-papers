module

public import PaperLib.Order.TransferLattice.Generation
public import PaperLib.Order.TransferLattice.WeakFactorization
public import Mathlib.Data.Fin.Rev
public import Mathlib.Topology.UnitInterval

/-!
# Self-Duality of Transfer Order Lattices and Infinite Counterexample

This module develops the order-reversing duality `Order.TransferOrder.dualMap` induced by a
poset duality `e : P ≃o Pᵒᵈ` on a lattice `P`, its identification with opposite-category weak
factorization system transport on finite lattices, the order anti-isomorphism
`Order.TransferOrder.dualOrderIso` on finite self-dual lattices, its explicit downward-extension
characterization, concrete computations on `Fin 3`, and the sharpness counterexample on
`unitInterval` showing that `[Finite P]` cannot be dropped.

## Main declarations

- `Order.dualInv`, `Order.dualOpEquiv`: inverse duality `P ≃o Pᵒᵈ` and the categorical
  equivalence `Pᵒᵖ ≌ P` associated with `e : P ≃o Pᵒᵈ`.
- `Order.TransferOrder.dualMap`, `Order.TransferOrder.dualMap_rel_iff`,
  `Order.TransferOrder.dualMap_rel_iff_of_involutive`, `Order.TransferOrder.dualMap_antitone`,
  `Order.TransferOrder.dualMap_bot`, `Order.TransferOrder.dualMap_top`: the explicit duality
  map on `TransferOrder P` for an arbitrary lattice `P`, together with its categorical
  identifications `Order.TransferOrder.toMorphismProperty_dualMap_eq_inverseImage`,
  `Order.TransferOrder.toMorphismProperty_dualMap_eq_map`, and
  `Order.TransferOrder.toMorphismProperty_dualMap_eq_compl_map_downwardExt`.
- `Order.TransferOrder.instIsWeakFactorizationSystem_dualMap`,
  `Order.TransferOrder.dualMap_eq_wfs_op_dual`,
  `Order.TransferOrder.dualMap_eq_wfs_op_map`,
  `Order.TransferOrder.dualMap_dualMap_dualInv`,
  `Order.TransferOrder.dualMap_dualMap_of_involutive`,
  `Order.TransferOrder.dualOrderIso`: on a finite lattice `P`, `dualMap` coincides with weak
  factorization system opposite-dual transport and defines an order isomorphism
  `TransferOrder P ≃o (TransferOrder P)ᵒᵈ` that is an involution whenever `e` is involutive.
- `Order.finChainDual`, `Order.TransferOrder.dualMap_finThreeZeroOne`,
  `Order.TransferOrder.dualMap_finThreeZeroLe`, `Order.TransferOrder.dualMap_finThreeOneTwo`,
  `Order.TransferOrder.finThreeZeroOne_ne_finThreeZeroLe`: finite `[Nontrivial]` witnesses on
  `Fin 3`.
- `Order.unitIntervalDual`, `Order.unitIntervalTransfer`,
  `Order.unitIntervalTransfer_ne_top`, `Order.downwardExtRel_unitIntervalTransfer`,
  `Order.dualMap_unitIntervalTransfer`, `Order.dualMap_top_unitInterval`,
  `Order.dualMap_unitIntervalTransfer_eq_dualMap_top`,
  `Order.dualMap_dualMap_unitIntervalTransfer`,
  `Order.dualMap_dualMap_unitIntervalTransfer_ne`,
  `Order.not_hasFactorization_unitIntervalTransfer`: sharpness counterexample on `unitInterval`
  demonstrating that without `[Finite P]`, factorization and bijectivity/involutivity of `dualMap`
  fail.

## References

* Evan E. Franchere, Kyle Ormsby, Angélica M Osorno, Weihang Qin, Riley Waugh, *Self-duality of
  the lattice of transfer systems via weak factorization systems*, arXiv:2102.04415 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

open CategoryTheory
open scoped PaperLib.CategoryTheory.MorphismProperty.IsWeakFactorizationSystem

universe u

section DualityEquivalences

/-- Given a self-duality `e : P ≃o Pᵒᵈ`, `dualInv e : P ≃o Pᵒᵈ` is the opposite-inverse duality
whose underlying order-reversing map on `P` is `x ↦ e.symm (OrderDual.toDual x)`. -/
def dualInv {P : Type u} [LE P] (e : P ≃o Pᵒᵈ) : P ≃o Pᵒᵈ where
  toFun x := OrderDual.toDual (e.symm (OrderDual.toDual x))
  invFun y := OrderDual.ofDual (e (OrderDual.ofDual y))
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' {x y} := by simp [Equiv.coe_fn_mk]

/-- Definitional characterization of `Order.dualInv`. -/
lemma dualInv_def {P : Type u} [LE P] (e : P ≃o Pᵒᵈ) :
    (dualInv e : P → Pᵒᵈ) = fun x ↦ OrderDual.toDual (e.symm (OrderDual.toDual x)) := rfl

/-- Forward evaluation of `Order.dualInv`. -/
@[simp, grind =]
lemma dualInv_apply {P : Type u} [LE P] (e : P ≃o Pᵒᵈ) (x : P) :
    dualInv e x = OrderDual.toDual (e.symm (OrderDual.toDual x)) := rfl

/-- Inverse evaluation of `Order.dualInv`. -/
@[simp, grind =]
lemma dualInv_symm_apply {P : Type u} [LE P] (e : P ≃o Pᵒᵈ) (y : Pᵒᵈ) :
    (dualInv e).symm y = OrderDual.ofDual (e (OrderDual.ofDual y)) := rfl

/-- `Order.dualInv` is an involution on `P ≃o Pᵒᵈ`. -/
@[simp]
lemma dualInv_dualInv {P : Type u} [LE P] (e : P ≃o Pᵒᵈ) : dualInv (dualInv e) = e := by
  ext x
  rfl

/-- When `e : P ≃o Pᵒᵈ` acts involutively on `P`, `dualInv e = e`. -/
theorem dualInv_eq_self_of_involutive {P : Type u} [LE P] {e : P ≃o Pᵒᵈ}
    (hinv : ∀ x : P, e.symm (OrderDual.toDual x) = OrderDual.ofDual (e x)) :
    dualInv e = e := by
  ext x
  simp [hinv x]

/-- Categorical equivalence `Pᵒᵖ ≌ P` induced by a poset self-duality `e : P ≃o Pᵒᵈ`, sending
`op x ↦ OrderDual.ofDual (e x)` and inversely `a ↦ op (e.symm (OrderDual.toDual a))`. -/
def dualOpEquiv {P : Type u} [Preorder P] (e : P ≃o Pᵒᵈ) : Pᵒᵖ ≌ P :=
  (CategoryTheory.orderDualEquivalence P).symm.trans
    (OrderIso.equivalence (e.dual.trans (OrderIso.dualDual P).symm))

/-- Definitional characterization of `Order.dualOpEquiv`. -/
lemma dualOpEquiv_def {P : Type u} [Preorder P] (e : P ≃o Pᵒᵈ) :
    dualOpEquiv e =
      (CategoryTheory.orderDualEquivalence P).symm.trans
        (OrderIso.equivalence (e.dual.trans (OrderIso.dualDual P).symm)) := rfl

/-- Object action of `(dualOpEquiv e).functor : Pᵒᵖ ⥤ P`. -/
@[simp]
lemma dualOpEquiv_functor_obj {P : Type u} [Preorder P] (e : P ≃o Pᵒᵈ) (x : Pᵒᵖ) :
    (dualOpEquiv e).functor.obj x = OrderDual.ofDual (e x.unop) := rfl

/-- Object action of `(dualOpEquiv e).inverse : P ⥤ Pᵒᵖ`. -/
@[simp]
lemma dualOpEquiv_inverse_obj {P : Type u} [Preorder P] (e : P ≃o Pᵒᵈ) (a : P) :
    (dualOpEquiv e).inverse.obj a = Opposite.op (e.symm (OrderDual.toDual a)) := rfl

end DualityEquivalences

namespace TransferOrder

section DualMapGeneralLattice

variable {P : Type u} [Lattice P]

/-- Dual transfer order `dualMap e R` on an arbitrary lattice `P` equipped with a self-duality
`e : P ≃o Pᵒᵈ`, defined explicitly by `a ≤ b` and `¬ R.downwardExtRel (e⁻¹ b) (e⁻¹ a)`. -/
def dualMap (e : P ≃o Pᵒᵈ) (R : TransferOrder P) : TransferOrder P :=
  mkOfInf
    (fun a b ↦ a ≤ b ∧
      ¬ R.downwardExtRel (e.symm (OrderDual.toDual b)) (e.symm (OrderDual.toDual a)))
    (fun h ↦ h.1)
    (fun _ ↦ ⟨le_rfl, downwardExtRel.irrefl R _⟩)
    (fun {a b c} hab hbc ↦ ⟨hab.1.trans hbc.1, fun ⟨x, hcx, hxa, hRx⟩ ↦ by
      have hba : e.symm (OrderDual.toDual b) ≤ e.symm (OrderDual.toDual a) :=
        e.symm.monotone (OrderDual.toDual_le_toDual.mpr hab.1)
      have hcb : e.symm (OrderDual.toDual c) ≤ e.symm (OrderDual.toDual b) :=
        e.symm.monotone (OrderDual.toDual_le_toDual.mpr hbc.1)
      have hinf : R.rel (x ⊓ e.symm (OrderDual.toDual b)) (e.symm (OrderDual.toDual b)) :=
        R.inf_closed hRx hba
      have hle : e.symm (OrderDual.toDual c) ≤ x ⊓ e.symm (OrderDual.toDual b) :=
        le_inf hcx hcb
      by_cases heq : x ⊓ e.symm (OrderDual.toDual b) = e.symm (OrderDual.toDual b)
      · have hbx : e.symm (OrderDual.toDual b) ≤ x := heq ▸ inf_le_left
        exact hab.2 ⟨x, hbx, hxa, hRx⟩
      · exact hbc.2 ⟨x ⊓ e.symm (OrderDual.toDual b), hle,
          lt_of_le_of_ne inf_le_right heq, hinf⟩⟩)
    (fun {a b c} hab hcb ↦ ⟨inf_le_right, fun ⟨x, hcx, hxac, hRx⟩ ↦ by
      have hto : e.symm (OrderDual.toDual (a ⊓ c)) =
          e.symm (OrderDual.toDual a) ⊔ e.symm (OrderDual.toDual c) := by
        refine le_antisymm ?_
          (sup_le (e.symm.monotone (OrderDual.toDual_le_toDual.mpr inf_le_left))
            (e.symm.monotone (OrderDual.toDual_le_toDual.mpr inf_le_right)))
        rw [e.symm_apply_le]
        have ha :
            OrderDual.toDual a ≤ e (e.symm (OrderDual.toDual a) ⊔ e.symm (OrderDual.toDual c)) :=
          e.symm_apply_le.mp le_sup_left
        have hc :
            OrderDual.toDual c ≤ e (e.symm (OrderDual.toDual a) ⊔ e.symm (OrderDual.toDual c)) :=
          e.symm_apply_le.mp le_sup_right
        exact OrderDual.toDual_le.mpr
          (le_inf (OrderDual.toDual_le.mp ha) (OrderDual.toDual_le.mp hc))
      rw [hto] at hxac hRx
      have hbc' : e.symm (OrderDual.toDual b) ≤ e.symm (OrderDual.toDual c) :=
        e.symm.monotone (OrderDual.toDual_le_toDual.mpr hcb)
      have hba' : e.symm (OrderDual.toDual b) ≤ e.symm (OrderDual.toDual a) :=
        e.symm.monotone (OrderDual.toDual_le_toDual.mpr hab.1)
      have hinf : R.rel (x ⊓ e.symm (OrderDual.toDual a)) (e.symm (OrderDual.toDual a)) :=
        R.inf_closed hRx le_sup_left
      have hle : e.symm (OrderDual.toDual b) ≤ x ⊓ e.symm (OrderDual.toDual a) :=
        le_inf (hbc'.trans hcx) hba'
      have hne : x ⊓ e.symm (OrderDual.toDual a) ≠ e.symm (OrderDual.toDual a) := by
        intro heq
        have hax : e.symm (OrderDual.toDual a) ≤ x := heq ▸ inf_le_left
        exact hxac.not_ge (sup_le hax hcx)
      exact hab.2 ⟨x ⊓ e.symm (OrderDual.toDual a), hle,
        lt_of_le_of_ne inf_le_right hne, hinf⟩⟩)

/-- Definitional characterization of `Order.TransferOrder.dualMap`. -/
lemma dualMap_def (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    (R.dualMap e).rel = fun a b ↦ a ≤ b ∧
      ¬ R.downwardExtRel (e.symm (OrderDual.toDual b)) (e.symm (OrderDual.toDual a)) := rfl

/-- Explicit pointwise characterization of `Order.TransferOrder.dualMap`. -/
@[simp, grind =]
theorem dualMap_rel_iff (e : P ≃o Pᵒᵈ) (R : TransferOrder P) (a b : P) :
    (R.dualMap e).rel a b ↔
      a ≤ b ∧ ¬ R.downwardExtRel (e.symm (OrderDual.toDual b)) (e.symm (OrderDual.toDual a)) :=
  Iff.rfl

/-- When `e : P ≃o Pᵒᵈ` is involutive, `(R.dualMap e).rel a b` holds if and only if `a ≤ b` and
`¬ R.downwardExtRel (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a))`. -/
theorem dualMap_rel_iff_of_involutive {e : P ≃o Pᵒᵈ}
    (hinv : ∀ x : P, e.symm (OrderDual.toDual x) = OrderDual.ofDual (e x))
    (R : TransferOrder P) (a b : P) :
    (R.dualMap e).rel a b ↔
      a ≤ b ∧ ¬ R.downwardExtRel (OrderDual.ofDual (e b)) (OrderDual.ofDual (e a)) := by
  rw [dualMap_rel_iff, hinv b, hinv a]

/-- `Order.TransferOrder.dualMap e` is antitone on `TransferOrder P`. -/
theorem dualMap_antitone (e : P ≃o Pᵒᵈ) : Antitone (dualMap e) := by
  intro R₁ R₂ h a b hab
  exact ⟨hab.1, fun hext ↦ hab.2 (downwardExtRel_mono h hext)⟩

/-- `dualMap e` maps the discrete transfer order `⊥` to `⊤`. -/
@[simp]
theorem dualMap_bot (e : P ≃o Pᵒᵈ) : (⊥ : TransferOrder P).dualMap e = ⊤ :=
  ext_rel fun _ _ ↦ by
    simp

/-- `dualMap e` maps the ambient transfer order `⊤` to `⊥`. -/
@[simp]
theorem dualMap_top (e : P ≃o Pᵒᵈ) : (⊤ : TransferOrder P).dualMap e = ⊥ :=
  ext_rel fun a b ↦ by
    rw [dualMap_rel_iff, downwardExtRel_top, bot_rel, e.symm.lt_iff_lt,
      OrderDual.toDual_lt_toDual]
    exact ⟨fun ⟨hab, hna⟩ ↦ by_contra fun hne ↦ hna (lt_of_le_of_ne hab hne),
      fun h ↦ h ▸ ⟨le_rfl, lt_irrefl _⟩⟩

/-- Categorical inverse-image identification of `(R.dualMap e).toMorphismProperty` as
`((R.toMorphismProperty.llp).op).inverseImage (dualOpEquiv e).inverse`. -/
theorem toMorphismProperty_dualMap_eq_inverseImage (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    (R.dualMap e).toMorphismProperty =
      (R.toMorphismProperty.llp.op).inverseImage (dualOpEquiv e).inverse := by
  ext a b f
  rw [toMorphismProperty_apply, dualMap_rel_iff, MorphismProperty.inverseImage_iff,
    MorphismProperty.op]
  have hllp :
      R.toMorphismProperty.llp ((dualOpEquiv e).inverse.map f).unop ↔
        ¬ R.downwardExtRel (e.symm (OrderDual.toDual b)) (e.symm (OrderDual.toDual a)) :=
    toMorphismProperty_llp_apply R ((dualOpEquiv e).inverse.map f).unop
  rw [hllp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨f.le, h⟩⟩

/-- Categorical pushforward identification of `(R.dualMap e).toMorphismProperty` as
`((R.toMorphismProperty.llp).op).map (dualOpEquiv e).functor`. -/
theorem toMorphismProperty_dualMap_eq_map (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    (R.dualMap e).toMorphismProperty =
      (R.toMorphismProperty.llp.op).map (dualOpEquiv e).functor := by
  rw [toMorphismProperty_dualMap_eq_inverseImage]
  exact (R.toMorphismProperty.llp.op).inverseImage_equivalence_functor_eq_map_inverse
    (dualOpEquiv e)

/-- Explicit complement-of-pushforward identification of `(R.dualMap e).toMorphismProperty` in terms
of `R.downwardExt`. -/
theorem toMorphismProperty_dualMap_eq_compl_map_downwardExt (e : P ≃o Pᵒᵈ)
    (R : TransferOrder P) :
    (R.dualMap e).toMorphismProperty =
      ((R.downwardExt.op).map (dualOpEquiv e).functor)ᶜ := by
  have : R.downwardExt.IsStableUnderRetracts :=
    isStableUnderRetracts_of_partialOrder R.downwardExt
  have hmap : (R.downwardExt.op).map (dualOpEquiv e).functor =
      (R.downwardExt.op).inverseImage (dualOpEquiv e).inverse :=
    ((R.downwardExt.op).inverseImage_equivalence_functor_eq_map_inverse
      (dualOpEquiv e)).symm
  rw [hmap]
  ext a b f
  rw [toMorphismProperty_apply, dualMap_rel_iff]
  change (a ≤ b ∧ ¬ R.downwardExtRel _ _) ↔
    ¬ (R.downwardExt.op).inverseImage (dualOpEquiv e).inverse f
  rw [MorphismProperty.inverseImage_iff, MorphismProperty.op,
    R.downwardExt_iff ((dualOpEquiv e).inverse.map f).unop]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨f.le, h⟩⟩

end DualMapGeneralLattice

section FiniteLatticeDuality

variable {P : Type u} [Lattice P] [Finite P]

/-- On a finite lattice `P` with self-duality `e : P ≃o Pᵒᵈ`, transporting the WFS
`(R.toMorphismProperty.llp, R.toMorphismProperty)` via opposite-category duality and `dualOpEquiv e`
yields a weak factorization system with right class `(R.dualMap e).toMorphismProperty`. -/
instance instIsWeakFactorizationSystem_dualMap (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    MorphismProperty.IsWeakFactorizationSystem
      (R.toMorphismProperty.op.inverseImage (dualOpEquiv e).inverse)
      (R.dualMap e).toMorphismProperty := by
  rw [toMorphismProperty_dualMap_eq_inverseImage]
  infer_instance

/-- On a finite lattice `P`, `R.dualMap e` coincides with `transferOrderOfWFS` applied to the
inverse-image opposite-dual weak factorization system. -/
theorem dualMap_eq_wfs_op_dual (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    R.dualMap e =
      transferOrderOfWFS
        (R.toMorphismProperty.op.inverseImage (dualOpEquiv e).inverse)
        (R.toMorphismProperty.llp.op.inverseImage (dualOpEquiv e).inverse) :=
  toMorphismProperty_injective <| by
    rw [toMorphismProperty_transferOrderOfWFS, toMorphismProperty_dualMap_eq_inverseImage]

/-- On a finite lattice `P`, `R.dualMap e` coincides with `transferOrderOfWFS` applied to the
pushforward opposite-dual weak factorization system `((R.llp)ᵒᵖ)^e`. -/
theorem dualMap_eq_wfs_op_map (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    R.dualMap e =
      transferOrderOfWFS
        (R.toMorphismProperty.op.map (dualOpEquiv e).functor)
        (R.toMorphismProperty.llp.op.map (dualOpEquiv e).functor) :=
  toMorphismProperty_injective <| by
    rw [toMorphismProperty_transferOrderOfWFS, toMorphismProperty_dualMap_eq_map]

/-- On a finite lattice `P`, `(R.dualMap e).toMorphismProperty.llp` is the pullback of
`R.toMorphismProperty.op` along `(dualOpEquiv e).inverse`. -/
theorem toMorphismProperty_dualMap_llp (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    (R.dualMap e).toMorphismProperty.llp =
      R.toMorphismProperty.op.inverseImage (dualOpEquiv e).inverse :=
  (eq_llp_of_isWeakFactorizationSystem
    (R.toMorphismProperty.op.inverseImage (dualOpEquiv e).inverse) (R.dualMap e)).symm

/-- On a finite lattice `P`, applying `dualMap (dualInv e)` after `dualMap e` recovers `R`. -/
@[simp]
theorem dualMap_dualMap_dualInv (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    (R.dualMap e).dualMap (dualInv e) = R := by
  refine toMorphismProperty_injective ?_
  ext a b f
  rw [toMorphismProperty_dualMap_eq_inverseImage, MorphismProperty.inverseImage_iff,
    MorphismProperty.op, toMorphismProperty_dualMap_llp, MorphismProperty.inverseImage_iff,
    MorphismProperty.op, toMorphismProperty_apply, toMorphismProperty_apply]
  simp only [dualOpEquiv_inverse_obj, Opposite.unop_op, dualInv_symm_apply,
    OrderDual.toDual_ofDual, e.symm_apply_apply, OrderDual.ofDual_toDual]

/-- On a finite lattice `P`, applying `dualMap e` after `dualMap (dualInv e)` recovers `R`. -/
@[simp]
theorem dualMap_dualInv_dualMap (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    (R.dualMap (dualInv e)).dualMap e = R := by
  conv_rhs => rw [← dualMap_dualMap_dualInv (dualInv e) R]
  rw [dualInv_dualInv]

/-- If `e : P ≃o Pᵒᵈ` is involutive on a finite lattice `P`, then `dualMap e` is an involution on
`TransferOrder P`. -/
theorem dualMap_dualMap_of_involutive {e : P ≃o Pᵒᵈ}
    (hinv : ∀ x : P, e.symm (OrderDual.toDual x) = OrderDual.ofDual (e x))
    (R : TransferOrder P) :
    (R.dualMap e).dualMap e = R := by
  conv_rhs => rw [← dualMap_dualMap_dualInv e R]
  rw [dualInv_eq_self_of_involutive hinv]

/-- On a finite lattice `P`, `dualMap e` reverses and reflects the inclusion order on
`TransferOrder P`. -/
@[simp]
theorem dualMap_le_dualMap_iff (e : P ≃o Pᵒᵈ) {R₁ R₂ : TransferOrder P} :
    R₂.dualMap e ≤ R₁.dualMap e ↔ R₁ ≤ R₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ dualMap_antitone e h⟩
  have hinv := dualMap_antitone (dualInv e) h
  rwa [dualMap_dualMap_dualInv, dualMap_dualMap_dualInv] at hinv

/-- Self-duality of the lattice of transfer orders on a finite self-dual lattice `(P, e)`:
`R ↦ OrderDual.toDual (R.dualMap e)` is an order isomorphism
`TransferOrder P ≃o (TransferOrder P)ᵒᵈ`. -/
def dualOrderIso (e : P ≃o Pᵒᵈ) : TransferOrder P ≃o (TransferOrder P)ᵒᵈ where
  toFun R := OrderDual.toDual (R.dualMap e)
  invFun S := (OrderDual.ofDual S).dualMap (dualInv e)
  left_inv R := dualMap_dualMap_dualInv e R
  right_inv S := OrderDual.ofDual.injective (dualMap_dualInv_dualMap e (OrderDual.ofDual S))
  map_rel_iff' {_ _} := dualMap_le_dualMap_iff e

/-- Definitional characterization of `Order.TransferOrder.dualOrderIso`. -/
lemma dualOrderIso_def (e : P ≃o Pᵒᵈ) :
    dualOrderIso e =
      { toFun := fun R ↦ OrderDual.toDual (R.dualMap e)
        invFun := fun S ↦ (OrderDual.ofDual S).dualMap (dualInv e)
        left_inv := dualMap_dualMap_dualInv e
        right_inv := fun S ↦
          OrderDual.ofDual.injective (dualMap_dualInv_dualMap e (OrderDual.ofDual S))
        map_rel_iff' := dualMap_le_dualMap_iff e } := rfl

/-- Forward evaluation of `Order.TransferOrder.dualOrderIso`. -/
@[simp, grind =]
lemma dualOrderIso_apply (e : P ≃o Pᵒᵈ) (R : TransferOrder P) :
    dualOrderIso e R = OrderDual.toDual (R.dualMap e) := rfl

/-- Inverse evaluation of `Order.TransferOrder.dualOrderIso`. -/
@[simp, grind =]
lemma dualOrderIso_symm_apply (e : P ≃o Pᵒᵈ) (S : (TransferOrder P)ᵒᵈ) :
    (dualOrderIso e).symm S = (OrderDual.ofDual S).dualMap (dualInv e) := rfl

/-- When `e` is involutive on a finite lattice `P`, `(dualOrderIso e).symm` acts by `dualMap e`. -/
theorem dualOrderIso_symm_apply_of_involutive {e : P ≃o Pᵒᵈ}
    (hinv : ∀ x : P, e.symm (OrderDual.toDual x) = OrderDual.ofDual (e x))
    (S : (TransferOrder P)ᵒᵈ) :
    (dualOrderIso e).symm S = (OrderDual.ofDual S).dualMap e := by
  rw [dualOrderIso_symm_apply, dualInv_eq_self_of_involutive hinv]

end FiniteLatticeDuality

end TransferOrder

section FinThreeWitnesses

/-- Canonical involutive order duality `Fin n ≃o (Fin n)ᵒᵈ` given by `Fin.rev`. -/
def finChainDual (n : ℕ) : Fin n ≃o (Fin n)ᵒᵈ where
  toFun i := OrderDual.toDual i.rev
  invFun j := (OrderDual.ofDual j).rev
  left_inv i := by simp
  right_inv j := by simp
  map_rel_iff' {i j} := by simp [Equiv.coe_fn_mk, Fin.rev_le_rev]

/-- Forward evaluation of `Order.finChainDual`. -/
@[simp, grind =]
lemma finChainDual_apply (n : ℕ) (i : Fin n) :
    finChainDual n i = OrderDual.toDual i.rev := rfl

/-- Inverse evaluation of `Order.finChainDual`. -/
@[simp, grind =]
lemma finChainDual_symm_apply (n : ℕ) (j : (Fin n)ᵒᵈ) :
    (finChainDual n).symm j = (OrderDual.ofDual j).rev := rfl

/-- `Order.finChainDual n` is involutive. -/
theorem finChainDual_involutive (n : ℕ) (i : Fin n) :
    (finChainDual n).symm (OrderDual.toDual i) = OrderDual.ofDual (finChainDual n i) := rfl

namespace TransferOrder

private lemma downwardExtRel_finThreeZeroOne (u v : Fin 3) :
    finThreeZeroOne.downwardExtRel u v ↔ u = 0 ∧ v = 1 := by
  rw [downwardExtRel_iff]
  refine ⟨fun ⟨x, hux, hxv, hRx⟩ ↦ ?_, fun ⟨hu, hv⟩ ↦ ⟨0, hu ▸ le_rfl, hv ▸ by decide, ?_⟩⟩
  · rcases (finThreeZeroOne_rel x v).mp hRx with rfl | ⟨rfl, rfl⟩
    · exact absurd hxv (lt_irrefl _)
    · exact ⟨le_antisymm hux (Fin.zero_le _), rfl⟩
  · subst hv; exact Or.inr ⟨rfl, rfl⟩

/-- Concrete duality computation on `Fin 3`: `dualMap (finChainDual 3)` sends `finThreeZeroOne` to
`finThreeZeroLe`. -/
theorem dualMap_finThreeZeroOne :
    finThreeZeroOne.dualMap (finChainDual 3) = finThreeZeroLe := by
  refine ext_rel fun a b ↦ ?_
  rw [dualMap_rel_iff, finChainDual_symm_apply, finChainDual_symm_apply,
    OrderDual.ofDual_toDual, OrderDual.ofDual_toDual, downwardExtRel_finThreeZeroOne,
    finThreeZeroLe_rel]
  fin_cases a <;> fin_cases b <;> decide

/-- Concrete duality computation on `Fin 3`: `dualMap (finChainDual 3)` sends `finThreeZeroLe` to
`finThreeZeroOne`. -/
theorem dualMap_finThreeZeroLe :
    finThreeZeroLe.dualMap (finChainDual 3) = finThreeZeroOne := by
  calc
    finThreeZeroLe.dualMap (finChainDual 3)
        = (finThreeZeroOne.dualMap (finChainDual 3)).dualMap (finChainDual 3) := by
          rw [dualMap_finThreeZeroOne]
    _ = finThreeZeroOne :=
          dualMap_dualMap_of_involutive (finChainDual_involutive 3) finThreeZeroOne

/-- Concrete duality computation on `Fin 3`: `finThreeOneTwo` is fixed by
`dualMap (finChainDual 3)`. -/
theorem dualMap_finThreeOneTwo :
    finThreeOneTwo.dualMap (finChainDual 3) = finThreeOneTwo := by
  refine ext_rel fun a b ↦ ?_
  rw [dualMap_rel_iff, finChainDual_symm_apply, finChainDual_symm_apply,
    OrderDual.ofDual_toDual, OrderDual.ofDual_toDual, downwardExtRel_iff]
  simp only [finThreeOneTwo_rel]
  fin_cases a <;> fin_cases b <;> decide

/-- Non-degeneracy separation on `Fin 3`: `finThreeZeroOne ≠ finThreeZeroLe`. -/
theorem finThreeZeroOne_ne_finThreeZeroLe :
    finThreeZeroOne ≠ finThreeZeroLe := by
  intro h
  have h02 : finThreeZeroOne.rel 0 2 := h ▸ Or.inr rfl
  simp at h02

end TransferOrder

end FinThreeWitnesses

section UnitIntervalCounterexample

/-- Involutive order duality on `unitInterval` (`Set.Icc (0 : ℝ) 1`) given by
`unitInterval.symm` (`t ↦ 1 - t`). -/
noncomputable def unitIntervalDual : unitInterval ≃o unitIntervalᵒᵈ where
  toFun x := OrderDual.toDual (unitInterval.symm x)
  invFun y := unitInterval.symm (OrderDual.ofDual y)
  left_inv x := by simp
  right_inv y := by simp
  map_rel_iff' {x y} := by simp [Equiv.coe_fn_mk]

/-- Forward evaluation of `Order.unitIntervalDual`. -/
@[simp, grind =]
lemma unitIntervalDual_apply (x : unitInterval) :
    unitIntervalDual x = OrderDual.toDual (unitInterval.symm x) := rfl

/-- Inverse evaluation of `Order.unitIntervalDual`. -/
@[simp, grind =]
lemma unitIntervalDual_symm_apply (y : unitIntervalᵒᵈ) :
    unitIntervalDual.symm y = unitInterval.symm (OrderDual.ofDual y) := rfl

/-- `Order.unitIntervalDual` is involutive. -/
theorem unitIntervalDual_involutive (x : unitInterval) :
    unitIntervalDual.symm (OrderDual.toDual x) = OrderDual.ofDual (unitIntervalDual x) := rfl

/-- Proper transfer order on `unitInterval` relating `x ≤ y` precisely when `x = y` or `0 < x`. -/
def unitIntervalTransfer : TransferOrder unitInterval :=
  TransferOrder.mkOfInf (fun x y : unitInterval ↦ x = y ∨ (0 < x ∧ x ≤ y))
    (by
      rintro x y (rfl | ⟨_, hxy⟩)
      · exact le_rfl
      · exact hxy)
    (fun _ ↦ Or.inl rfl)
    (by
      rintro x y z (rfl | ⟨hx, hxy⟩) hyz
      · exact hyz
      · rcases hyz with rfl | ⟨_, hyz⟩
        · exact Or.inr ⟨hx, hxy⟩
        · exact Or.inr ⟨hx, hxy.trans hyz⟩)
    (by
      rintro x y z (rfl | ⟨hx, _⟩) hzy
      · rw [inf_of_le_right hzy]
        exact Or.inl rfl
      · rcases eq_or_lt_of_le (unitInterval.nonneg' (t := z)) with h0z | hzpos
        · rw [← h0z, inf_of_le_right unitInterval.nonneg']
          exact Or.inl rfl
        · exact Or.inr ⟨lt_min hx hzpos, inf_le_right⟩)

/-- Pointwise relation characterization for `Order.unitIntervalTransfer`. -/
@[simp, grind =]
lemma unitIntervalTransfer_rel (x y : unitInterval) :
    unitIntervalTransfer.rel x y ↔ x = y ∨ (0 < x ∧ x ≤ y) := Iff.rfl

/-- `Order.unitIntervalTransfer` is strictly smaller than `⊤` on `unitInterval`. -/
theorem unitIntervalTransfer_ne_top :
    unitIntervalTransfer ≠ (⊤ : TransferOrder unitInterval) := by
  intro h
  have h01 : unitIntervalTransfer.rel 0 1 := h ▸ (unitInterval.nonneg' (t := 1))
  simp at h01

/-- Every strict inequality `a < b` in `unitInterval` lies in the downward extension relation of
`Order.unitIntervalTransfer`. -/
theorem downwardExtRel_unitIntervalTransfer (a b : unitInterval) :
    unitIntervalTransfer.downwardExtRel a b ↔ a < b := by
  rw [TransferOrder.downwardExtRel_iff]
  refine ⟨fun ⟨x, hax, hxb, _⟩ ↦ lt_of_le_of_lt hax hxb, fun hab ↦ ?_⟩
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := a)) with ha0 | hapos
  · have hbpos : (0 : ℝ) < b := by
      have hsub : (a : ℝ) < b := hab
      have ha_coe : (a : ℝ) = 0 := congrArg Subtype.val ha0.symm
      linarith
    have hmem : (b : ℝ) / 2 ∈ unitInterval :=
      ⟨by linarith, by have hb1 : (b : ℝ) ≤ 1 := unitInterval.le_one b; linarith⟩
    let m : unitInterval := ⟨(b : ℝ) / 2, hmem⟩
    have hm0 : (0 : unitInterval) < m :=
      Subtype.coe_lt_coe.mp (by change (0 : ℝ) < (b : ℝ) / 2; linarith)
    have hmb : m < b :=
      Subtype.coe_lt_coe.mp (by change (b : ℝ) / 2 < b; linarith)
    exact ⟨m, ha0 ▸ unitInterval.nonneg', hmb, Or.inr ⟨hm0, hmb.le⟩⟩
  · exact ⟨a, le_rfl, hab, Or.inr ⟨hapos, hab.le⟩⟩

/-- On the infinite lattice `unitInterval`, `dualMap unitIntervalDual` collapses
`unitIntervalTransfer` to `⊥`. -/
theorem dualMap_unitIntervalTransfer :
    unitIntervalTransfer.dualMap unitIntervalDual = ⊥ := by
  refine TransferOrder.ext_rel fun a b ↦ ?_
  rw [TransferOrder.dualMap_rel_iff, unitIntervalDual_symm_apply, unitIntervalDual_symm_apply,
    OrderDual.ofDual_toDual, OrderDual.ofDual_toDual, downwardExtRel_unitIntervalTransfer,
    TransferOrder.bot_rel, unitInterval.symm_lt_symm, not_lt, ← le_antisymm_iff]

/-- On `unitInterval`, `dualMap unitIntervalDual` also maps `⊤` to `⊥`. -/
theorem dualMap_top_unitInterval :
    (⊤ : TransferOrder unitInterval).dualMap unitIntervalDual = ⊥ :=
  TransferOrder.dualMap_top unitIntervalDual

/-- Non-injectivity sharpness witness on `unitInterval`: distinct transfer orders
`unitIntervalTransfer ≠ ⊤` have the same image `⊥` under `dualMap unitIntervalDual`. -/
theorem dualMap_unitIntervalTransfer_eq_dualMap_top :
    unitIntervalTransfer.dualMap unitIntervalDual =
      (⊤ : TransferOrder unitInterval).dualMap unitIntervalDual := by
  rw [dualMap_unitIntervalTransfer, dualMap_top_unitInterval]

/-- Applying `dualMap unitIntervalDual` twice to `unitIntervalTransfer` produces `⊤`. -/
theorem dualMap_dualMap_unitIntervalTransfer :
    (unitIntervalTransfer.dualMap unitIntervalDual).dualMap unitIntervalDual = ⊤ := by
  rw [dualMap_unitIntervalTransfer, TransferOrder.dualMap_bot]

/-- Non-involutivity sharpness witness on `unitInterval`: applying `dualMap unitIntervalDual` twice
to `unitIntervalTransfer` fails to recover `unitIntervalTransfer`. -/
theorem dualMap_dualMap_unitIntervalTransfer_ne :
    (unitIntervalTransfer.dualMap unitIntervalDual).dualMap unitIntervalDual ≠
      unitIntervalTransfer := by
  rw [dualMap_dualMap_unitIntervalTransfer]
  exact unitIntervalTransfer_ne_top.symm

/-- Factorization sharpness witness on `unitInterval`:
`(unitIntervalTransfer.toMorphismProperty.llp, unitIntervalTransfer.toMorphismProperty)` fails
`HasFactorization`, showing `[Finite P]` is essential for constructing weak factorization systems
from arbitrary transfer orders. -/
theorem not_hasFactorization_unitIntervalTransfer :
    ¬ MorphismProperty.HasFactorization
      unitIntervalTransfer.toMorphismProperty.llp
      unitIntervalTransfer.toMorphismProperty := by
  intro hfac
  let f : (0 : unitInterval) ⟶ 1 := homOfLE (unitInterval.nonneg' (t := 1))
  let d := MorphismProperty.factorizationData
    unitIntervalTransfer.toMorphismProperty.llp unitIntervalTransfer.toMorphismProperty f
  have hllp := (TransferOrder.toMorphismProperty_llp_apply unitIntervalTransfer d.i).mp d.hi
  rw [downwardExtRel_unitIntervalTransfer] at hllp
  have hm0 : d.Z = 0 := le_antisymm (le_of_not_gt hllp) unitInterval.nonneg'
  have hR : unitIntervalTransfer.rel d.Z 1 :=
    (unitIntervalTransfer.toMorphismProperty_apply d.p).mp d.hp
  rw [hm0, unitIntervalTransfer_rel] at hR
  simp at hR

end UnitIntervalCounterexample

end Order
