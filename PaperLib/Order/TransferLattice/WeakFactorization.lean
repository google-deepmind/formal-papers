module

public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.WeakFactorization
public import PaperLib.Order.TransferLattice.Defs

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic

/-!
# Weak Factorization Systems and Transfer Orders on Lattices

This module establishes the correspondence between transfer orders on a lattice `P` and weak
factorization systems (`CategoryTheory.MorphismProperty.IsWeakFactorizationSystem`) on the
associated preorder category `P`.

## Main declarations

- `Order.hasLiftingProperty_iff_le`: elementary characterization of `HasLiftingProperty` in a
  preorder category `P` in terms of `≤`.
- `Order.isStableUnderRetracts_of_partialOrder`: in a partial order category `P`, every morphism
  property is automatically closed under arrow retracts.
- `Order.transferOrderOfWFS`, `Order.toMorphismProperty_transferOrderOfWFS`: the transfer order
  determined by the right class `R` of any weak factorization system `(L, R)` on a partial order
  `P`.
- `Order.TransferOrder.toMorphismProperty_llp_apply`,
  `Order.TransferOrder.toMorphismProperty_llp_eq_compl_downwardExt`: explicit characterization of
  the left lifting class `R.toMorphismProperty.llp` on an arbitrary lattice `P` as the complement
  `R.downwardExtᶜ` of the downward extension morphism property.
- `Order.TransferOrder.instHasFactorization_llp_toMorphismProperty`,
  `Order.TransferOrder.instIsWeakFactorizationSystem_llp_toMorphismProperty`,
  `Order.TransferOrder.eq_llp_of_isWeakFactorizationSystem`,
  `Order.TransferOrder.existsUnique_isWeakFactorizationSystem`: existence and uniqueness of the
  weak factorization system `(R.toMorphismProperty.llp, R.toMorphismProperty)` for any transfer
  order `R` on a finite lattice `P`.
- `Order.transferOrderEquivWFS`, `Order.transferOrderEquivLeftWFS`: order isomorphism between
  `TransferOrder P` and right classes of weak factorization systems on a finite lattice `P`, and
  the induced order anti-isomorphism with left classes via
  `PaperLib.CategoryTheory.MorphismProperty.wfsOrderIso`.

## References

* Evan E. Franchere, Kyle Ormsby, Angélica M Osorno, Weihang Qin, Riley Waugh, *Self-duality of
  the lattice of transfer systems via weak factorization systems*, arXiv:2102.04415 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

open CategoryTheory PaperLib.CategoryTheory

universe u

section PreorderAndPartialOrderLifting

/-- In a preorder category `P`, a morphism `i : a ⟶ b` has the left lifting property against
`p : x ⟶ y` if and only if every commuting square `a ≤ x` and `b ≤ y` admits a diagonal `b ≤ x`. -/
theorem hasLiftingProperty_iff_le {P : Type u} [Preorder P] {a b x y : P}
    (i : a ⟶ b) (p : x ⟶ y) :
    HasLiftingProperty i p ↔ (a ≤ x → b ≤ y → b ≤ x) := by
  refine ⟨fun h hax hby ↦ ?_, fun h ↦ ⟨fun {u v} _ ↦ ?_⟩⟩
  · have sq : CommSq (homOfLE hax) i p (homOfLE hby) := ⟨Subsingleton.elim _ _⟩
    exact sq.lift.le
  · exact ⟨⟨{ l := homOfLE (h u.le v.le)
              fac_left := Subsingleton.elim _ _
              fac_right := Subsingleton.elim _ _ }⟩⟩

/-- In the category associated to a partial order `P`, every retract of an arrow is equal to that
arrow, so every `MorphismProperty P` is stable under arrow retracts. -/
theorem isStableUnderRetracts_of_partialOrder {P : Type u} [PartialOrder P]
    (W : MorphismProperty P) : W.IsStableUnderRetracts where
  of_retract {_ _ _ _ _ _} h hg :=
    W.of_eq hg (le_antisymm h.i.left.le h.r.left.le).symm
      (le_antisymm h.i.right.le h.r.right.le).symm (Subsingleton.elim _ _)

end PreorderAndPartialOrderLifting

section TransferOrderOfWFS

variable {P : Type u} [PartialOrder P]

/-- The transfer order on a partial order `P` determined by the right class `R` of a weak
factorization system `(L, R)` on the preorder category `P`. -/
def transferOrderOfWFS (L R : MorphismProperty P) [MorphismProperty.IsWeakFactorizationSystem L R] :
    TransferOrder P where
  rel x y := ∃ f : x ⟶ y, R f
  le_of_rel' := fun ⟨f, _⟩ ↦ f.le
  refl' x := ⟨𝟙 x, (MorphismProperty.IsWeakFactorizationSystem.isMultiplicative_right L R).id_mem x⟩
  trans' := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦
    ⟨f ≫ g, (MorphismProperty.IsWeakFactorizationSystem.isMultiplicative_right L R).comp_mem
      f g hf hg⟩
  glb_closed' := fun {_ _ _ _} ⟨f, hf⟩ hzy hglb ↦
    ⟨homOfLE (hglb.1 (Set.mem_insert_of_mem _ rfl)),
      (MorphismProperty.IsWeakFactorizationSystem.isStableUnderBaseChange_right L R).of_isPullback
        (f := homOfLE hzy) (g := f) (f' := homOfLE (hglb.1 (Set.mem_insert _ _)))
        (g' := homOfLE (hglb.1 (Set.mem_insert_of_mem _ rfl)))
        (isPullback_iff_isGLB.mpr hglb) hf⟩

/-- Definitional characterization of `Order.transferOrderOfWFS`. -/
lemma transferOrderOfWFS_def (L R : MorphismProperty P)
    [MorphismProperty.IsWeakFactorizationSystem L R] :
    (transferOrderOfWFS L R).rel = fun x y ↦ ∃ f : x ⟶ y, R f := rfl

/-- Pointwise relation characterization for `Order.transferOrderOfWFS`. -/
@[simp, grind =]
lemma transferOrderOfWFS_rel (L R : MorphismProperty P)
    [MorphismProperty.IsWeakFactorizationSystem L R] (x y : P) :
    (transferOrderOfWFS L R).rel x y ↔ ∃ f : x ⟶ y, R f := Iff.rfl

/-- Converting `transferOrderOfWFS L R` back to a morphism property recovers `R`. -/
@[simp, grind =]
theorem toMorphismProperty_transferOrderOfWFS (L R : MorphismProperty P)
    [MorphismProperty.IsWeakFactorizationSystem L R] :
    (transferOrderOfWFS L R).toMorphismProperty = R := by
  ext _ _ f
  rw [TransferOrder.toMorphismProperty_apply, transferOrderOfWFS_rel]
  exact ⟨fun ⟨g, hg⟩ ↦ Subsingleton.elim f g ▸ hg, fun hf ↦ ⟨f, hf⟩⟩

/-- When `R` is a transfer order whose morphism property is the right class of a weak factorization
system `(L, R.toMorphismProperty)`, `transferOrderOfWFS` recovers `R`. -/
@[simp]
theorem transferOrderOfWFS_toMorphismProperty (L : MorphismProperty P) (R : TransferOrder P)
    [MorphismProperty.IsWeakFactorizationSystem L R.toMorphismProperty] :
    transferOrderOfWFS L R.toMorphismProperty = R :=
  TransferOrder.toMorphismProperty_injective (toMorphismProperty_transferOrderOfWFS L _)

end TransferOrderOfWFS

namespace TransferOrder

section DownwardExtensionLifting

variable {P : Type u} [Lattice P]

/-- On an arbitrary lattice `P`, a morphism `f : x ⟶ y` has the left lifting property against
`R.toMorphismProperty` if and only if it does not lie in `R.downwardExtRel`. -/
@[simp, grind =]
theorem toMorphismProperty_llp_apply (R : TransferOrder P) {x y : P} (f : x ⟶ y) :
    R.toMorphismProperty.llp f ↔ ¬ R.downwardExtRel x y := by
  rw [MorphismProperty.mem_llp_iff]
  refine ⟨fun h ⟨z, hxz, hzy, hRz⟩ ↦ ?_, fun hnot u v g hg ↦ ?_⟩
  · have hlift := (hasLiftingProperty_iff_le f (homOfLE (R.le_of_rel hRz))).mp
      (h _ ((R.toMorphismProperty_apply _).mpr hRz)) hxz le_rfl
    exact hzy.not_ge hlift
  · rw [hasLiftingProperty_iff_le]
    intro hxu hyv
    have hinf : R.rel (u ⊓ y) y := R.inf_closed ((R.toMorphismProperty_apply g).mp hg) hyv
    have hle : x ≤ u ⊓ y := le_inf hxu f.le
    have heq : u ⊓ y = y := by
      refine le_antisymm inf_le_right ?_
      by_contra hlt
      exact hnot ⟨u ⊓ y, hle, lt_of_le_of_ne inf_le_right (fun h' ↦ hlt h'.ge), hinf⟩
    exact heq ▸ inf_le_left

/-- On an arbitrary lattice `P`, the left lifting class `R.toMorphismProperty.llp` equals the
complement `R.downwardExtᶜ` of the downward extension morphism property. -/
theorem toMorphismProperty_llp_eq_compl_downwardExt (R : TransferOrder P) :
    R.toMorphismProperty.llp = R.downwardExtᶜ := by
  ext _ _ f
  exact (toMorphismProperty_llp_apply R f).trans (not_congr (R.downwardExt_iff f)).symm

end DownwardExtensionLifting

section FiniteLatticeWFS

variable {P : Type u} [Lattice P] [Finite P]

private lemma exists_factorization_of_finite_lattice (R : TransferOrder P) {x y : P}
    (f : x ⟶ y) :
    ∃ m : P, ∃ hxm : x ≤ m, ∃ _ : m ≤ y,
      R.toMorphismProperty.llp (homOfLE hxm) ∧ R.rel m y := by
  classical
  let s : Finset P := (Set.toFinite {w : P | x ≤ w ∧ R.rel w y}).toFinset
  have hys : y ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨f.le, R.rel_refl y⟩
  have hs : s.Nonempty := ⟨y, hys⟩
  have hm : x ≤ s.inf' hs id ∧ R.rel (s.inf' hs id) y := by
    refine Finset.inf'_induction (p := fun w ↦ x ≤ w ∧ R.rel w y) hs id
      (fun a₁ ha₁ a₂ ha₂ ↦ ?_) fun w hw ↦ ?_
    · exact ⟨le_inf ha₁.1 ha₂.1, R.rel_trans (R.inf_closed ha₁.2 (R.le_of_rel ha₂.2)) ha₂.2⟩
    · exact (Set.Finite.mem_toFinset _).mp hw
  refine ⟨s.inf' hs id, hm.1, R.le_of_rel hm.2, ?_, hm.2⟩
  rw [toMorphismProperty_llp_apply]
  rintro ⟨u, hxu, hum, hRum⟩
  have hus : u ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨hxu, R.rel_trans hRum hm.2⟩
  exact hum.not_ge (Finset.inf'_le id hus)

/-- On a finite lattice `P`, `(R.toMorphismProperty.llp, R.toMorphismProperty)` admits
factorizations. -/
instance instHasFactorization_llp_toMorphismProperty (R : TransferOrder P) :
    MorphismProperty.HasFactorization R.toMorphismProperty.llp R.toMorphismProperty where
  nonempty_mapFactorizationData {_ _} f := by
    obtain ⟨m, hxm, hmy, hllp, hR⟩ := exists_factorization_of_finite_lattice R f
    exact ⟨{
      Z := m
      i := homOfLE hxm
      p := homOfLE hmy
      fac := Subsingleton.elim _ _
      hi := hllp
      hp := (R.toMorphismProperty_apply (homOfLE hmy)).mpr hR }⟩

/-- On a finite lattice `P`, every transfer order `R` determines a weak factorization system
`(R.toMorphismProperty.llp, R.toMorphismProperty)`. -/
instance instIsWeakFactorizationSystem_llp_toMorphismProperty (R : TransferOrder P) :
    MorphismProperty.IsWeakFactorizationSystem R.toMorphismProperty.llp R.toMorphismProperty :=
  have := isStableUnderRetracts_of_partialOrder R.toMorphismProperty
  MorphismProperty.IsWeakFactorizationSystem.mk'
    R.toMorphismProperty.llp R.toMorphismProperty fun _ p hi hp ↦ hi p hp

end FiniteLatticeWFS

section Uniqueness

/-- Uniqueness of the left class of a weak factorization system with right class
`R.toMorphismProperty`. -/
theorem eq_llp_of_isWeakFactorizationSystem {P : Type u} [PartialOrder P]
    (L : MorphismProperty P) (R : TransferOrder P)
    [MorphismProperty.IsWeakFactorizationSystem L R.toMorphismProperty] :
    L = R.toMorphismProperty.llp :=
  (MorphismProperty.IsWeakFactorizationSystem.llp (W₁ := L) (W₂ := R.toMorphismProperty)).symm

/-- On a finite lattice `P`, each transfer order `R` is the right class of a unique weak
factorization system on `P`. -/
theorem existsUnique_isWeakFactorizationSystem {P : Type u} [Lattice P] [Finite P]
    (R : TransferOrder P) :
    ∃! L : MorphismProperty P,
      MorphismProperty.IsWeakFactorizationSystem L R.toMorphismProperty :=
  ⟨R.toMorphismProperty.llp, inferInstance,
    fun L _ ↦ eq_llp_of_isWeakFactorizationSystem L R⟩

end Uniqueness

end TransferOrder

section Equivalences

variable (P : Type u) [Lattice P] [Finite P]

/-- Order isomorphism between transfer orders on a finite lattice `P` and right classes of weak
factorization systems on the preorder category `P`. -/
def transferOrderEquivWFS :
    TransferOrder P ≃o
      {W₂ : MorphismProperty P // ∃ W₁, MorphismProperty.IsWeakFactorizationSystem W₁ W₂} where
  toFun R := ⟨R.toMorphismProperty,
    ⟨R.toMorphismProperty.llp,
      TransferOrder.instIsWeakFactorizationSystem_llp_toMorphismProperty R⟩⟩
  invFun W :=
    { rel := fun x y ↦ ∃ f : x ⟶ y, W.val f
      le_of_rel' := fun ⟨f, _⟩ ↦ f.le
      refl' := fun x ↦ let ⟨L, _⟩ := W.property
        ⟨𝟙 x, (MorphismProperty.IsWeakFactorizationSystem.isMultiplicative_right L W.val).id_mem x⟩
      trans' := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ let ⟨L, _⟩ := W.property
        ⟨f ≫ g, (MorphismProperty.IsWeakFactorizationSystem.isMultiplicative_right L W.val).comp_mem
          f g hf hg⟩
      glb_closed' := fun {_ _ _ _} ⟨f, hf⟩ hzy hglb ↦ let ⟨L, _⟩ := W.property
        ⟨homOfLE (hglb.1 (Set.mem_insert_of_mem _ rfl)),
          (MorphismProperty.IsWeakFactorizationSystem.isStableUnderBaseChange_right L
            W.val).of_isPullback
            (f := homOfLE hzy) (g := f) (f' := homOfLE (hglb.1 (Set.mem_insert _ _)))
            (g' := homOfLE (hglb.1 (Set.mem_insert_of_mem _ rfl)))
            (isPullback_iff_isGLB.mpr hglb) hf⟩ }
  left_inv R := TransferOrder.ext_rel fun x y ↦
    ⟨fun ⟨f, hf⟩ ↦ (R.toMorphismProperty_apply f).mp hf,
      fun hxy ↦ ⟨homOfLE (R.le_of_rel hxy), (R.toMorphismProperty_apply _).mpr hxy⟩⟩
  right_inv W := Subtype.ext <| by
    ext _ _ f
    change (∃ g : _ ⟶ _, W.val g) ↔ W.val f
    exact ⟨fun ⟨g, hg⟩ ↦ Subsingleton.elim f g ▸ hg, fun hf ↦ ⟨f, hf⟩⟩
  map_rel_iff' := TransferOrder.toMorphismProperty_le_iff

/-- Definitional characterization of `Order.transferOrderEquivWFS`. -/
lemma transferOrderEquivWFS_def :
    transferOrderEquivWFS P =
      { toFun := fun R ↦ ⟨R.toMorphismProperty,
          ⟨R.toMorphismProperty.llp,
            TransferOrder.instIsWeakFactorizationSystem_llp_toMorphismProperty R⟩⟩
        invFun := fun W ↦
          { rel := fun x y ↦ ∃ f : x ⟶ y, W.val f
            le_of_rel' := fun ⟨f, _⟩ ↦ f.le
            refl' := fun x ↦ let ⟨L, _⟩ := W.property
              ⟨𝟙 x,
                (MorphismProperty.IsWeakFactorizationSystem.isMultiplicative_right L W.val).id_mem
                  x⟩
            trans' := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ let ⟨L, _⟩ := W.property
              ⟨f ≫ g,
                (MorphismProperty.IsWeakFactorizationSystem.isMultiplicative_right L W.val).comp_mem
                  f g hf hg⟩
            glb_closed' := fun {_ _ _ _} ⟨f, hf⟩ hzy hglb ↦ let ⟨L, _⟩ := W.property
              ⟨homOfLE (hglb.1 (Set.mem_insert_of_mem _ rfl)),
                (MorphismProperty.IsWeakFactorizationSystem.isStableUnderBaseChange_right L
                  W.val).of_isPullback
                  (f := homOfLE hzy) (g := f) (f' := homOfLE (hglb.1 (Set.mem_insert _ _)))
                  (g' := homOfLE (hglb.1 (Set.mem_insert_of_mem _ rfl)))
                  (isPullback_iff_isGLB.mpr hglb) hf⟩ }
        left_inv := (transferOrderEquivWFS P).left_inv
        right_inv := (transferOrderEquivWFS P).right_inv
        map_rel_iff' := TransferOrder.toMorphismProperty_le_iff } := rfl

variable {P}

/-- Forward evaluation of `Order.transferOrderEquivWFS`. -/
@[simp, grind =]
lemma transferOrderEquivWFS_apply (R : TransferOrder P) :
    transferOrderEquivWFS P R =
      ⟨R.toMorphismProperty,
        ⟨R.toMorphismProperty.llp,
          TransferOrder.instIsWeakFactorizationSystem_llp_toMorphismProperty R⟩⟩ := rfl

/-- Relation characterization of the inverse map `(transferOrderEquivWFS P).symm`. -/
@[simp, grind =]
lemma transferOrderEquivWFS_symm_apply_rel
    (W : {W₂ : MorphismProperty P // ∃ W₁, MorphismProperty.IsWeakFactorizationSystem W₁ W₂})
    (x y : P) :
    ((transferOrderEquivWFS P).symm W).rel x y ↔ ∃ f : x ⟶ y, W.val f := Iff.rfl

/-- Applying `toMorphismProperty` to `(transferOrderEquivWFS P).symm W` recovers `W.1`. -/
@[simp, grind =]
lemma toMorphismProperty_transferOrderEquivWFS_symm
    (W : {W₂ : MorphismProperty P // ∃ W₁, MorphismProperty.IsWeakFactorizationSystem W₁ W₂}) :
    ((transferOrderEquivWFS P).symm W).toMorphismProperty = W.val := by
  ext _ _ f
  rw [TransferOrder.toMorphismProperty_apply, transferOrderEquivWFS_symm_apply_rel]
  exact ⟨fun ⟨g, hg⟩ ↦ Subsingleton.elim f g ▸ hg, fun hf ↦ ⟨f, hf⟩⟩

/-- When `L` witnesses `IsWeakFactorizationSystem L W.1`, `(transferOrderEquivWFS P).symm W` agrees
with `transferOrderOfWFS L W.1`. -/
lemma transferOrderEquivWFS_symm_apply_eq_transferOrderOfWFS
    (W : {W₂ : MorphismProperty P // ∃ W₁, MorphismProperty.IsWeakFactorizationSystem W₁ W₂})
    (L : MorphismProperty P) [MorphismProperty.IsWeakFactorizationSystem L W.val] :
    (transferOrderEquivWFS P).symm W = transferOrderOfWFS L W.val :=
  TransferOrder.toMorphismProperty_injective (by simp)

variable (P)

/-- Order anti-isomorphism between transfer orders on a finite lattice `P` and left classes of weak
factorization systems on `P`, obtained by composing `Order.transferOrderEquivWFS` with
`PaperLib.CategoryTheory.MorphismProperty.wfsOrderIso`. -/
def transferOrderEquivLeftWFS :
    TransferOrder P ≃o
      ({W₁ : MorphismProperty P // ∃ W₂, MorphismProperty.IsWeakFactorizationSystem W₁ W₂})ᵒᵈ where
  toFun R := OrderDual.toDual
    ((MorphismProperty.wfsOrderIso P).symm (OrderDual.toDual (transferOrderEquivWFS P R)))
  invFun S :=
    (transferOrderEquivWFS P).symm
      (OrderDual.ofDual (MorphismProperty.wfsOrderIso P (OrderDual.ofDual S)))
  left_inv R := by
    dsimp only
    rw [OrderDual.ofDual_toDual, (MorphismProperty.wfsOrderIso P).apply_symm_apply,
      OrderDual.ofDual_toDual, (transferOrderEquivWFS P).symm_apply_apply]
  right_inv S := OrderDual.ofDual.injective <| by
    dsimp only
    rw [OrderDual.ofDual_toDual, (transferOrderEquivWFS P).apply_symm_apply,
      OrderDual.toDual_ofDual, (MorphismProperty.wfsOrderIso P).symm_apply_apply]
  map_rel_iff' {R₁ R₂} := by
    simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
    rw [(MorphismProperty.wfsOrderIso P).symm.le_iff_le, OrderDual.toDual_le_toDual]
    exact (transferOrderEquivWFS P).le_iff_le

/-- Definitional characterization of `Order.transferOrderEquivLeftWFS`. -/
lemma transferOrderEquivLeftWFS_def :
    transferOrderEquivLeftWFS P =
      { toFun := fun R ↦ OrderDual.toDual
          ((MorphismProperty.wfsOrderIso P).symm (OrderDual.toDual (transferOrderEquivWFS P R)))
        invFun := fun S ↦ (transferOrderEquivWFS P).symm
          (OrderDual.ofDual (MorphismProperty.wfsOrderIso P (OrderDual.ofDual S)))
        left_inv := (transferOrderEquivLeftWFS P).left_inv
        right_inv := (transferOrderEquivLeftWFS P).right_inv
        map_rel_iff' := (transferOrderEquivLeftWFS P).map_rel_iff' } := rfl

variable {P}

/-- Forward evaluation of `Order.transferOrderEquivLeftWFS`. -/
@[simp, grind =]
lemma transferOrderEquivLeftWFS_apply (R : TransferOrder P) :
    transferOrderEquivLeftWFS P R =
      OrderDual.toDual
        ⟨R.toMorphismProperty.llp,
          ⟨R.toMorphismProperty,
            TransferOrder.instIsWeakFactorizationSystem_llp_toMorphismProperty R⟩⟩ := rfl

/-- Inverse evaluation of `Order.transferOrderEquivLeftWFS`. -/
@[simp, grind =]
lemma transferOrderEquivLeftWFS_symm_apply
    (S : ({W₁ : MorphismProperty P // ∃ W₂, MorphismProperty.IsWeakFactorizationSystem W₁ W₂})ᵒᵈ) :
    (transferOrderEquivLeftWFS P).symm S =
      (transferOrderEquivWFS P).symm
        (OrderDual.ofDual (MorphismProperty.wfsOrderIso P (OrderDual.ofDual S))) := rfl

/-- Applying `toMorphismProperty` to `(transferOrderEquivLeftWFS P).symm S` yields
`(OrderDual.ofDual S).1.rlp`. -/
lemma toMorphismProperty_transferOrderEquivLeftWFS_symm
    (S : ({W₁ : MorphismProperty P // ∃ W₂, MorphismProperty.IsWeakFactorizationSystem W₁ W₂})ᵒᵈ) :
    ((transferOrderEquivLeftWFS P).symm S).toMorphismProperty = (OrderDual.ofDual S).val.rlp := by
  simp

end Equivalences

section FinThreeWitness

/-- Concrete nontriviality witness for weak factorization systems on `Fin 3`:
`(finThreeZeroOne.toMorphismProperty.llp, finThreeZeroOne.toMorphismProperty)` is a weak
factorization system whose right class is strictly between `isomorphisms (Fin 3)` and `⊤`. -/
theorem exists_nontrivial_wfs_finThree :
    ∃ (L : MorphismProperty (Fin 3)) (R : TransferOrder (Fin 3)),
      MorphismProperty.IsWeakFactorizationSystem L R.toMorphismProperty ∧
        MorphismProperty.isomorphisms (Fin 3) < R.toMorphismProperty ∧
        R.toMorphismProperty < ⊤ := by
  refine ⟨TransferOrder.finThreeZeroOne.toMorphismProperty.llp,
    TransferOrder.finThreeZeroOne, inferInstance, ?_, ?_⟩
  · rw [← TransferOrder.toMorphismProperty_bot]
    exact lt_of_le_of_ne
      (TransferOrder.toMorphismProperty_le_iff.mpr TransferOrder.bot_lt_finThreeZeroOne.le)
      (fun h ↦ TransferOrder.bot_lt_finThreeZeroOne.ne
        (TransferOrder.toMorphismProperty_injective h))
  · rw [← TransferOrder.toMorphismProperty_top]
    exact lt_of_le_of_ne
      (TransferOrder.toMorphismProperty_le_iff.mpr TransferOrder.finThreeZeroOne_lt_top.le)
      (fun h ↦ TransferOrder.finThreeZeroOne_lt_top.ne
        (TransferOrder.toMorphismProperty_injective h))

end FinThreeWitness

end Order
