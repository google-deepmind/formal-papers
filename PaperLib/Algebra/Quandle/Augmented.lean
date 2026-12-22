module

public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.Quandle.Constructions

import Mathlib.GroupTheory.Perm.Fin

/-!
# Augmented Racks, Equivariant Morphisms, and Induced Racks

Building on `Mathlib.Algebra.Quandle`, `PaperLib.Algebra.Quandle.Basic`, and
`PaperLib.Algebra.Quandle.Constructions`, this module develops Fenn--Rourke augmented racks,
equivariant morphisms and equivalences, induced left-acting racks and quandles, canonical
group-conjugation and cyclic-shift models, the universal enveloping augmentation realizing every
rack as an augmented rack, and concrete examples and counterexamples on `Equiv.Perm (Fin 3)`.

In Fenn and Rourke's right-action convention, an augmented rack consists of a group `G`, a right
`G`-set `X` (`MulAction Gᵐᵒᵖ X` via `x · g = MulOpposite.op g • x`), and an augmentation map
`ν : X → G` satisfying `ν (x · g) = g⁻¹ * ν x * g`. Setting `x ◃ y = augRightAct ν y x` equips
`Rack.Augmented G X ν` with a `Rack` (and a `Quandle` when `op (ν x) • x = x` for all `x`).

## Main declarations
- `Rack.IsAugmentedMap`, `Rack.isAugmentedMap_def`, `Rack.isAugmentedMap_iff`,
  `Rack.IsAugmentedQuandle`, `Rack.isAugmentedQuandle_def`, `Rack.isAugmentedQuandle_iff`,
  `Rack.augRightAct`, `Rack.augRightInvAct`, `Rack.augRightAct_augRightInvAct`,
  `Rack.augRightInvAct_augRightAct`, `Rack.augRightAct_op_smul`, `Rack.augRightAct_self_distrib`,
  `Rack.augRightInvAct_self_distrib`: augmentation predicates, right operations, and
  self-distributivity.
- `Rack.AugmentedHom`, `Rack.AugmentedHom.id`, `Rack.AugmentedHom.comp`, `Rack.AugmentedEquiv`,
  `Rack.AugmentedEquiv.refl`, `Rack.AugmentedEquiv.symm`, `Rack.AugmentedEquiv.trans`,
  `Rack.AugmentedEquiv.toHom`, `Rack.AugmentedEquiv.ofBijective`,
  `Rack.AugmentedEquiv.instGroup`: equivariant morphisms, equivalences, and invariance of
  augmentation properties.
- `Rack.Augmented`, `Rack.Augmented.equiv`, `Rack.Augmented.instRack`, `Rack.Augmented.instQuandle`,
  `Rack.Augmented.quandleOfFix`, `Rack.AugmentedHom.toShelfHom`,
  `Rack.AugmentedEquiv.toShelfEquiv`, `Rack.Augmented.toConjHom`,
  `Rack.Augmented.rightActAutHom`: induced racks/quandles, functoriality, adjoint conjugation maps,
  right `G`-automorphisms, and criteria (faithful, involutory, trivial, medial, connected).
- `Rack.InnerConj`, `Rack.InnerConj.augmentedEquivConj`, `Rack.InnerConj.augmentedZPowEquivConjN`,
  `Rack.CyclicShift`, `Rack.CyclicShift.aug`, `Rack.CyclicShift.isAugmentedQuandle_iff`,
  `Rack.CyclicShift.exists_act_self_ne_three`, `Rack.EnvelRight`, `Rack.equivAugmentedEnvelGroup`,
  `Rack.permFin3VertexAug`, `Rack.permFin3VertexAugmentedEquivDihedral`,
  `Rack.not_isAugmentedMap_const_swap_perm_fin3`,
  `Rack.exists_perm_fin3_isAugmentedMap_and_not`: canonical models, universal enveloping
  realization, and concrete examples and counterexamples on `Equiv.Perm (Fin 3)`.

## References

* Masahico Saito, Emanuele Zappala, *Yang-Baxter Solutions from Categorical Augmented Racks*,
  arXiv:2312.01033 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quandles

namespace Rack

/-! ### Augmentation Maps and Induced Right Operations -/

/-- Fenn--Rourke augmentation condition for `ν : X → G` on a right `G`-set `X` (`MulAction Gᵐᵒᵖ X`):
`ν (MulOpposite.op g • x) = g⁻¹ * ν x * g` for all `x : X` and `g : G`. -/
class IsAugmentedMap (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] (ν : X → G) : Prop where
  /-- Equivariance of `ν` from the right `G`-action on `X` to right group conjugation on `G`. -/
  map_op_smul : ∀ (x : X) (g : G), ν (MulOpposite.op g • x) = g⁻¹ * ν x * g

/-- Idempotent Fenn--Rourke augmentation condition: `ν : X → G` is an augmented map fixing every
element under its own right action (`MulOpposite.op (ν x) • x = x`). -/
class IsAugmentedQuandle (G : Type*) {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] (ν : X → G) : Prop
    extends IsAugmentedMap G ν where
  /-- Every element `x : X` is fixed under the right action of `ν x`. -/
  fix_op_smul : ∀ x : X, MulOpposite.op (ν x) • x = x

section AugOps
variable {G X : Type*} [Group G] [MulAction Gᵐᵒᵖ X]

/-- Characterization of `Rack.IsAugmentedMap G ν` by right-conjugation equivariance. -/
theorem isAugmentedMap_iff {ν : X → G} :
    IsAugmentedMap G ν ↔ ∀ (x : X) (g : G), ν (MulOpposite.op g • x) = g⁻¹ * ν x * g :=
  ⟨fun h ↦ h.map_op_smul, fun h ↦ ⟨h⟩⟩

variable (G) in
/-- Definitional unfolding of `Rack.IsAugmentedMap`. -/
theorem isAugmentedMap_def (ν : X → G) :
    IsAugmentedMap G ν = (∀ (x : X) (g : G), ν (MulOpposite.op g • x) = g⁻¹ * ν x * g) :=
  propext isAugmentedMap_iff

/-- Characterization of `Rack.IsAugmentedQuandle G ν`. -/
theorem isAugmentedQuandle_iff {ν : X → G} :
    IsAugmentedQuandle G ν ↔
      (∀ (x : X) (g : G), ν (MulOpposite.op g • x) = g⁻¹ * ν x * g) ∧
        ∀ x : X, MulOpposite.op (ν x) • x = x :=
  ⟨fun h ↦ ⟨h.map_op_smul, h.fix_op_smul⟩,
    fun h ↦ { map_op_smul := h.1, fix_op_smul := h.2 }⟩

variable (G) in
/-- Definitional unfolding of `Rack.IsAugmentedQuandle`. -/
theorem isAugmentedQuandle_def (ν : X → G) :
    IsAugmentedQuandle G ν =
      ((∀ (x : X) (g : G), ν (MulOpposite.op g • x) = g⁻¹ * ν x * g) ∧
        ∀ x : X, MulOpposite.op (ν x) • x = x) :=
  propext isAugmentedQuandle_iff

/-- Evaluating an augmented map after right action by `g⁻¹` conjugates by `g`. -/
theorem IsAugmentedMap.map_op_inv_smul {ν : X → G} [IsAugmentedMap G ν] (x : X) (g : G) :
    ν (MulOpposite.op g⁻¹ • x) = g * ν x * g⁻¹ := by
  simpa only [inv_inv] using IsAugmentedMap.map_op_smul (ν := ν) x g⁻¹

variable (G X) in
/-- The constant map `x ↦ 1` is an idempotent augmented map for every right `G`-action. -/
instance instIsAugmentedQuandleConstOne : IsAugmentedQuandle G (fun _ : X ↦ (1 : G)) where
  map_op_smul _ _ := by group
  fix_op_smul _ := by simp

/-- On a nonempty right `G`-set `X`, `fun _ ↦ c` satisfies `IsAugmentedMap G` iff `c ∈ center G`. -/
theorem isAugmentedMap_const_iff_mem_center [Nonempty X] {c : G} :
    IsAugmentedMap G (fun _ : X ↦ c) ↔ c ∈ Subgroup.center G := by
  rw [isAugmentedMap_iff, Subgroup.mem_center_iff]
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun h g ↦ ?_, fun hc _ g ↦ ?_⟩
  · calc g * c = g * (g⁻¹ * c * g) := congrArg (g * ·) (h x₀ g)
      _ = c * g := by group
  · calc c = g⁻¹ * (g * c) := by group
      _ = g⁻¹ * (c * g) := by rw [hc g]
      _ = g⁻¹ * c * g := by group

/-- Any integer power `x ↦ ν x ^ n` (`n : ℤ`) of an augmented map is again an augmented map. -/
theorem IsAugmentedMap.zpow {ν : X → G} [IsAugmentedMap G ν] (n : ℤ) :
    IsAugmentedMap G (fun x : X ↦ ν x ^ n) where
  map_op_smul x g := by
    rw [IsAugmentedMap.map_op_smul (ν := ν) x g]
    calc (g⁻¹ * ν x * g) ^ n = (g⁻¹ * ν x * (g⁻¹)⁻¹) ^ n := by rw [inv_inv]
      _ = g⁻¹ * ν x ^ n * (g⁻¹)⁻¹ := conj_zpow
      _ = g⁻¹ * ν x ^ n * g := by rw [inv_inv]

/-- Pointwise group inversion `x ↦ (ν x)⁻¹` of an augmented map is again an augmented map. -/
theorem IsAugmentedMap.inv {ν : X → G} [IsAugmentedMap G ν] :
    IsAugmentedMap G (fun x : X ↦ (ν x)⁻¹) where
  map_op_smul x g := by rw [IsAugmentedMap.map_op_smul (ν := ν) x g]; group

/-- Pointwise group inversion `x ↦ (ν x)⁻¹` of an idempotent augmented map is again idempotent. -/
theorem IsAugmentedQuandle.inv {ν : X → G} [IsAugmentedQuandle G ν] :
    IsAugmentedQuandle G (fun x : X ↦ (ν x)⁻¹) where
  toIsAugmentedMap := IsAugmentedMap.inv
  fix_op_smul x := by
    have hfix := IsAugmentedQuandle.fix_op_smul (G := G) (ν := ν) x
    calc MulOpposite.op (ν x)⁻¹ • x
        = MulOpposite.op (ν x)⁻¹ • (MulOpposite.op (ν x) • x) := by rw [hfix]
      _ = x := by
          rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]

/-- Fenn--Rourke right augmented action `x * y = x · ν y = MulOpposite.op (ν y) • x`. -/
def augRightAct (ν : X → G) (x y : X) : X := MulOpposite.op (ν y) • x

/-- Inverse Fenn--Rourke right augmented action `x *⁻¹ y = x · (ν y)⁻¹`. -/
def augRightInvAct (ν : X → G) (x y : X) : X := MulOpposite.op (ν y)⁻¹ • x

/-- Definitional unfolding of `Rack.augRightAct`. -/
theorem augRightAct_def (ν : X → G) (x y : X) : augRightAct ν x y = MulOpposite.op (ν y) • x := rfl

/-- Definitional unfolding of `Rack.augRightInvAct`. -/
theorem augRightInvAct_def (ν : X → G) (x y : X) :
    augRightInvAct ν x y = MulOpposite.op (ν y)⁻¹ • x := rfl

/-- Right cancellation `augRightAct ν (augRightInvAct ν x y) y = x`. -/
@[simp, grind =] theorem augRightAct_augRightInvAct (ν : X → G) (x y : X) :
    augRightAct ν (augRightInvAct ν x y) y = x := by
  rw [augRightAct_def, augRightInvAct_def, ← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel,
    MulOpposite.op_one, one_smul]

/-- Left cancellation `augRightInvAct ν (augRightAct ν x y) y = x`. -/
@[simp, grind =] theorem augRightInvAct_augRightAct (ν : X → G) (x y : X) :
    augRightInvAct ν (augRightAct ν x y) y = x := by
  rw [augRightAct_def, augRightInvAct_def, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
    MulOpposite.op_one, one_smul]

/-- Permutation of `X` given by right augmented action `x ↦ augRightAct ν x y` for fixed `y : X`. -/
def augRightActEquiv (ν : X → G) (y : X) : X ≃ X :=
  ⟨fun x ↦ augRightAct ν x y, fun x ↦ augRightInvAct ν x y,
    fun x ↦ augRightInvAct_augRightAct ν x y, fun x ↦ augRightAct_augRightInvAct ν x y⟩

@[simp, grind =] theorem augRightActEquiv_apply (ν : X → G) (y x : X) :
    augRightActEquiv ν y x = augRightAct ν x y := rfl

@[simp, grind =] theorem augRightActEquiv_symm_apply (ν : X → G) (y x : X) :
    (augRightActEquiv ν y).symm x = augRightInvAct ν x y := rfl

/-- Right augmented action by any fixed `y : X` is bijective. -/
theorem augRightAct_bijective (ν : X → G) (y : X) :
    Function.Bijective (fun x ↦ augRightAct ν x y) := (augRightActEquiv ν y).bijective

/-- Augmentation value on `augRightAct ν x y`: `ν (x * y) = (ν y)⁻¹ * ν x * ν y`. -/
theorem nu_augRightAct (ν : X → G) [IsAugmentedMap G ν] (x y : X) :
    ν (augRightAct ν x y) = (ν y)⁻¹ * ν x * ν y := IsAugmentedMap.map_op_smul x (ν y)

/-- Augmentation value on `augRightInvAct ν x y`: `ν (x *⁻¹ y) = ν y * ν x * (ν y)⁻¹`. -/
theorem nu_augRightInvAct (ν : X → G) [IsAugmentedMap G ν] (x y : X) :
    ν (augRightInvAct ν x y) = ν y * ν x * (ν y)⁻¹ := IsAugmentedMap.map_op_inv_smul x (ν y)

/-- Right `G`-action distributes over `Rack.augRightAct`. -/
theorem augRightAct_op_smul {ν : X → G} [IsAugmentedMap G ν] (x y : X) (g : G) :
    augRightAct ν (MulOpposite.op g • x) (MulOpposite.op g • y) =
      MulOpposite.op g • augRightAct ν x y := by
  rw [augRightAct_def, augRightAct_def, IsAugmentedMap.map_op_smul (ν := ν) y g, ← mul_smul,
    ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]; congr 2; group

/-- Right `G`-action distributes over `Rack.augRightInvAct`. -/
theorem augRightInvAct_op_smul {ν : X → G} [IsAugmentedMap G ν] (x y : X) (g : G) :
    augRightInvAct ν (MulOpposite.op g • x) (MulOpposite.op g • y) =
      MulOpposite.op g • augRightInvAct ν x y := by
  rw [augRightInvAct_def, augRightInvAct_def, IsAugmentedMap.map_op_smul (ν := ν) y g, ← mul_smul,
    ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]; congr 2; group

/-- Right self-distributivity of `Rack.augRightAct` under `Rack.IsAugmentedMap`. -/
theorem augRightAct_self_distrib {ν : X → G} [IsAugmentedMap G ν] (x y z : X) :
    augRightAct ν (augRightAct ν x y) z =
      augRightAct ν (augRightAct ν x z) (augRightAct ν y z) :=
  (augRightAct_op_smul x y (ν z)).symm

/-- Right self-distributivity of `Rack.augRightInvAct` under `Rack.IsAugmentedMap`. -/
theorem augRightInvAct_self_distrib {ν : X → G} [IsAugmentedMap G ν] (x y z : X) :
    augRightInvAct ν (augRightInvAct ν x y) z =
      augRightInvAct ν (augRightInvAct ν x z) (augRightInvAct ν y z) :=
  (augRightInvAct_op_smul x y (ν z)⁻¹).symm
end AugOps

section AugCommGroup
variable (G : Type*) {X : Type*} [CommGroup G] [MulAction Gᵐᵒᵖ X]
/-- Over a commutative group `G`, every constant map `X → G` is an augmented map. -/
instance instIsAugmentedMapConstCommGroup (c : G) : IsAugmentedMap G (fun _ : X ↦ c) where
  map_op_smul _ _ := by simp [mul_comm, mul_left_comm]
end AugCommGroup

/-! ### Equivariant Morphisms and Equivalences of Augmented Racks -/

/-- Morphism of augmented racks over `G`: a right `G`-equivariant map preserving `ν`. -/
structure AugmentedHom {G X₁ X₂ : Type*} [Group G] [MulAction Gᵐᵒᵖ X₁] [MulAction Gᵐᵒᵖ X₂]
    (ν₁ : X₁ → G) (ν₂ : X₂ → G) where
  /-- Underlying map on carriers. -/
  toFun : X₁ → X₂
  /-- Right `G`-equivariance: `f (MulOpposite.op g • x) = MulOpposite.op g • f x`. -/
  map_op_smul' : ∀ (x : X₁) (g : G), toFun (MulOpposite.op g • x) = MulOpposite.op g • toFun x
  /-- Preservation of the augmentation map: `ν₂ (toFun x) = ν₁ x`. -/
  nu_comp' : ∀ x : X₁, ν₂ (toFun x) = ν₁ x

namespace AugmentedHom
section Basic
variable {G X₁ X₂ X₃ X₄ : Type*} [Group G]
  [MulAction Gᵐᵒᵖ X₁] [MulAction Gᵐᵒᵖ X₂] [MulAction Gᵐᵒᵖ X₃] [MulAction Gᵐᵒᵖ X₄]
  {ν₁ : X₁ → G} {ν₂ : X₂ → G} {ν₃ : X₃ → G} {ν₄ : X₄ → G}

/-- `FunLike` instance for `Rack.AugmentedHom`. -/
instance instFunLike : FunLike (AugmentedHom ν₁ ν₂) X₁ X₂ where
  coe f := f.toFun; coe_injective | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

@[simp] theorem toFun_eq_coe (f : AugmentedHom ν₁ ν₂) : f.toFun = f := rfl

@[simp, grind =] theorem mk_apply (toFun : X₁ → X₂)
    (hsmul : ∀ (x : X₁) (g : G), toFun (MulOpposite.op g • x) = MulOpposite.op g • toFun x)
    (hnu : ∀ x : X₁, ν₂ (toFun x) = ν₁ x) (x : X₁) :
    (mk toFun hsmul hnu : AugmentedHom ν₁ ν₂) x = toFun x := rfl

/-- Two morphisms of augmented racks are equal iff they agree pointwise. -/
@[ext] theorem ext {f₁ f₂ : AugmentedHom ν₁ ν₂} (h : ∀ x, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Every `Rack.AugmentedHom` is right `G`-equivariant. -/
@[simp, grind =] theorem map_op_smul (f : AugmentedHom ν₁ ν₂) (x : X₁) (g : G) :
    f (MulOpposite.op g • x) = MulOpposite.op g • f x := f.map_op_smul' x g

/-- Every `Rack.AugmentedHom` preserves the augmentation map (`ν₂ (f x) = ν₁ x`). -/
theorem nu_comp (f : AugmentedHom ν₁ ν₂) (x : X₁) : ν₂ (f x) = ν₁ x := f.nu_comp' x

@[simp] theorem nu_comp_coe (f : AugmentedHom ν₁ ν₂) : ν₂ ∘ f = ν₁ := funext f.nu_comp

/-- Every `Rack.AugmentedHom` preserves `Rack.augRightAct`. -/
@[simp, grind =] theorem map_augRightAct (f : AugmentedHom ν₁ ν₂) (x y : X₁) :
    f (augRightAct ν₁ x y) = augRightAct ν₂ (f x) (f y) := by
  rw [augRightAct_def, augRightAct_def, f.map_op_smul, f.nu_comp]

/-- Every `Rack.AugmentedHom` preserves `Rack.augRightInvAct`. -/
@[simp, grind =] theorem map_augRightInvAct (f : AugmentedHom ν₁ ν₂) (x y : X₁) :
    f (augRightInvAct ν₁ x y) = augRightInvAct ν₂ (f x) (f y) := by
  rw [augRightInvAct_def, augRightInvAct_def, f.map_op_smul, f.nu_comp]

/-- Identity morphism on an augmented carrier `(X₁, ν₁)`. -/
def id (ν₁ : X₁ → G) : AugmentedHom ν₁ ν₁ := ⟨fun x ↦ x, fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- `AugmentedHom ν₁ ν₁` is inhabited by `AugmentedHom.id ν₁`. -/
instance instInhabited (ν₁ : X₁ → G) : Inhabited (AugmentedHom ν₁ ν₁) := ⟨id ν₁⟩

@[simp, grind =] theorem id_apply (ν₁ : X₁ → G) (x : X₁) : id ν₁ x = x := rfl

@[simp] theorem coe_id (ν₁ : X₁ → G) : ⇑(id ν₁) = _root_.id := rfl

/-- Composition of morphisms of augmented racks. -/
def comp (g : AugmentedHom ν₂ ν₃) (f : AugmentedHom ν₁ ν₂) : AugmentedHom ν₁ ν₃ :=
  ⟨fun x ↦ g (f x), fun x a ↦ by rw [f.map_op_smul, g.map_op_smul],
    fun x ↦ by rw [g.nu_comp, f.nu_comp]⟩

@[simp, grind =] theorem comp_apply (g : AugmentedHom ν₂ ν₃) (f : AugmentedHom ν₁ ν₂) (x : X₁) :
    g.comp f x = g (f x) := rfl

@[simp] theorem coe_comp (g : AugmentedHom ν₂ ν₃) (f : AugmentedHom ν₁ ν₂) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] theorem comp_id (f : AugmentedHom ν₁ ν₂) : f.comp (id ν₁) = f := by ext x; rfl

@[simp, grind =] theorem id_comp (f : AugmentedHom ν₁ ν₂) : (id ν₂).comp f = f := by ext x; rfl

@[simp, grind =] theorem comp_assoc (h : AugmentedHom ν₃ ν₄) (g : AugmentedHom ν₂ ν₃)
    (f : AugmentedHom ν₁ ν₂) : (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

/-- `Rack.IsAugmentedMap` pulls back unconditionally along any `Rack.AugmentedHom`. -/
theorem isAugmentedMap_comap [IsAugmentedMap G ν₂] (f : AugmentedHom ν₁ ν₂) :
    IsAugmentedMap G ν₁ :=
  ⟨fun x g ↦ by rw [← f.nu_comp, f.map_op_smul, IsAugmentedMap.map_op_smul (ν := ν₂), f.nu_comp]⟩

/-- `Rack.IsAugmentedMap` descends along any surjective `Rack.AugmentedHom`. -/
theorem isAugmentedMap_of_surjective [IsAugmentedMap G ν₁] (f : AugmentedHom ν₁ ν₂)
    (hf : Function.Surjective f) : IsAugmentedMap G ν₂ where
  map_op_smul y g := by
    obtain ⟨x, rfl⟩ := hf y
    rw [← f.map_op_smul, f.nu_comp, IsAugmentedMap.map_op_smul (ν := ν₁), f.nu_comp]

/-- `Rack.IsAugmentedQuandle` pulls back along any injective `Rack.AugmentedHom`. -/
theorem isAugmentedQuandle_of_injective [IsAugmentedQuandle G ν₂] (f : AugmentedHom ν₁ ν₂)
    (hf : Function.Injective f) : IsAugmentedQuandle G ν₁ where
  toIsAugmentedMap := f.isAugmentedMap_comap
  fix_op_smul x := hf <| by
    rw [f.map_op_smul, ← f.nu_comp, IsAugmentedQuandle.fix_op_smul (G := G) (ν := ν₂)]

/-- `Rack.IsAugmentedQuandle` descends along any surjective `Rack.AugmentedHom`. -/
theorem isAugmentedQuandle_of_surjective [IsAugmentedQuandle G ν₁] (f : AugmentedHom ν₁ ν₂)
    (hf : Function.Surjective f) : IsAugmentedQuandle G ν₂ where
  toIsAugmentedMap := f.isAugmentedMap_of_surjective hf
  fix_op_smul y := by
    obtain ⟨x, rfl⟩ := hf y
    rw [f.nu_comp, ← f.map_op_smul, IsAugmentedQuandle.fix_op_smul (G := G) (ν := ν₁)]
end Basic
end AugmentedHom

/-- Isomorphism of augmented racks over `G`: a right `G`-equivariant bijection preserving `ν`. -/
structure AugmentedEquiv {G X₁ X₂ : Type*} [Group G] [MulAction Gᵐᵒᵖ X₁] [MulAction Gᵐᵒᵖ X₂]
    (ν₁ : X₁ → G) (ν₂ : X₂ → G) extends X₁ ≃ X₂ where
  /-- Right `G`-equivariance: `e (MulOpposite.op g • x) = MulOpposite.op g • e x`. -/
  map_op_smul' : ∀ (x : X₁) (g : G), toFun (MulOpposite.op g • x) = MulOpposite.op g • toFun x
  /-- Preservation of the augmentation map: `ν₂ (e x) = ν₁ x`. -/
  nu_comp' : ∀ x : X₁, ν₂ (toFun x) = ν₁ x

/-- Underlying bijection `X₁ ≃ X₂` of an `AugmentedEquiv`. -/
add_decl_doc AugmentedEquiv.toEquiv

namespace AugmentedEquiv
section Basic
variable {G X₁ X₂ X₃ X₄ : Type*} [Group G]
  [MulAction Gᵐᵒᵖ X₁] [MulAction Gᵐᵒᵖ X₂] [MulAction Gᵐᵒᵖ X₃] [MulAction Gᵐᵒᵖ X₄]
  {ν₁ : X₁ → G} {ν₂ : X₂ → G} {ν₃ : X₃ → G} {ν₄ : X₄ → G}

/-- `EquivLike` instance for `Rack.AugmentedEquiv`. -/
instance instEquivLike : EquivLike (AugmentedEquiv ν₁ ν₂) X₁ X₂ where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

/-- Underlying `Rack.AugmentedHom` of a `Rack.AugmentedEquiv`. -/
def toHom (e : AugmentedEquiv ν₁ ν₂) : AugmentedHom ν₁ ν₂ := ⟨e, e.map_op_smul', e.nu_comp'⟩

@[simp] theorem toEquiv_eq_coe (e : AugmentedEquiv ν₁ ν₂) : e.toEquiv = e := rfl

@[simp] theorem coe_toEquiv (e : AugmentedEquiv ν₁ ν₂) : ⇑(e : X₁ ≃ X₂) = e := rfl

@[simp] theorem coe_toHom (e : AugmentedEquiv ν₁ ν₂) : ⇑e.toHom = e := rfl

@[simp, grind =] theorem toHom_apply (e : AugmentedEquiv ν₁ ν₂) (x : X₁) : e.toHom x = e x := rfl

@[simp] theorem toFun_eq_coe (e : AugmentedEquiv ν₁ ν₂) : e.toFun = e := rfl

/-- Two augmented equivalences are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : AugmentedEquiv ν₁ ν₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Every `Rack.AugmentedEquiv` is right `G`-equivariant. -/
@[simp, grind =] theorem map_op_smul (e : AugmentedEquiv ν₁ ν₂) (x : X₁) (g : G) :
    e (MulOpposite.op g • x) = MulOpposite.op g • e x := e.map_op_smul' x g

/-- Every `Rack.AugmentedEquiv` preserves the augmentation map (`ν₂ (e x) = ν₁ x`). -/
theorem nu_comp (e : AugmentedEquiv ν₁ ν₂) (x : X₁) : ν₂ (e x) = ν₁ x := e.nu_comp' x

@[simp] theorem nu_comp_coe (e : AugmentedEquiv ν₁ ν₂) : ν₂ ∘ e = ν₁ := funext e.nu_comp

/-- Every `Rack.AugmentedEquiv` preserves `Rack.augRightAct`. -/
@[simp, grind =] theorem map_augRightAct (e : AugmentedEquiv ν₁ ν₂) (x y : X₁) :
    e (augRightAct ν₁ x y) = augRightAct ν₂ (e x) (e y) := e.toHom.map_augRightAct x y

/-- Every `Rack.AugmentedEquiv` preserves `Rack.augRightInvAct`. -/
@[simp, grind =] theorem map_augRightInvAct (e : AugmentedEquiv ν₁ ν₂) (x y : X₁) :
    e (augRightInvAct ν₁ x y) = augRightInvAct ν₂ (e x) (e y) := e.toHom.map_augRightInvAct x y

/-- Bijectivity of an `AugmentedEquiv`. -/
protected theorem bijective (e : AugmentedEquiv ν₁ ν₂) : Function.Bijective e :=
  EquivLike.bijective e

/-- Injectivity of an `AugmentedEquiv`. -/
protected theorem injective (e : AugmentedEquiv ν₁ ν₂) : Function.Injective e :=
  EquivLike.injective e

/-- Surjectivity of an `AugmentedEquiv`. -/
protected theorem surjective (e : AugmentedEquiv ν₁ ν₂) : Function.Surjective e :=
  EquivLike.surjective e

/-- Identity equivalence on an augmented carrier `(X₁, ν₁)`. -/
@[refl] def refl (ν₁ : X₁ → G) : AugmentedEquiv ν₁ ν₁ :=
  { Equiv.refl X₁ with map_op_smul' := fun _ _ ↦ rfl, nu_comp' := fun _ ↦ rfl }

/-- `AugmentedEquiv ν₁ ν₁` is inhabited by `AugmentedEquiv.refl ν₁`. -/
instance instInhabited (ν₁ : X₁ → G) : Inhabited (AugmentedEquiv ν₁ ν₁) := ⟨refl ν₁⟩

@[simp, grind =] theorem refl_apply (ν₁ : X₁ → G) (x : X₁) : refl ν₁ x = x := rfl

@[simp] theorem coe_refl (ν₁ : X₁ → G) : ⇑(refl ν₁) = _root_.id := rfl

@[simp] theorem toHom_refl (ν₁ : X₁ → G) : (refl ν₁).toHom = AugmentedHom.id ν₁ := rfl

/-- Inverse of an `AugmentedEquiv`: the inverse bijection automatically preserves both the right
`G`-action and the augmentation map. -/
@[symm] def symm (e : AugmentedEquiv ν₁ ν₂) : AugmentedEquiv ν₂ ν₁ :=
  { e.toEquiv.symm with
    map_op_smul' := fun y g ↦ e.injective <| by
      change e (e.invFun (MulOpposite.op g • y)) = e (MulOpposite.op g • e.invFun y)
      rw [e.map_op_smul]
      exact (e.right_inv (MulOpposite.op g • y)).trans (congrArg _ (e.right_inv y).symm)
    nu_comp' := fun y ↦ by
      change ν₁ (e.invFun y) = ν₂ y
      rw [← e.nu_comp (e.invFun y)]; exact congrArg ν₂ (e.right_inv y) }

@[simp] theorem coe_toEquiv_symm (e : AugmentedEquiv ν₁ ν₂) : ⇑(e : X₁ ≃ X₂).symm = e.symm := rfl

@[simp] theorem invFun_eq_symm (e : AugmentedEquiv ν₁ ν₂) : e.invFun = e.symm := rfl

@[simp, grind =] theorem symm_symm (e : AugmentedEquiv ν₁ ν₂) : e.symm.symm = e := rfl

@[simp, grind =] theorem symm_apply_apply (e : AugmentedEquiv ν₁ ν₂) (x : X₁) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : AugmentedEquiv ν₁ ν₂) (y : X₂) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

@[simp] theorem refl_symm (ν₁ : X₁ → G) : (refl ν₁).symm = refl ν₁ := rfl

/-- Characterization of `e.symm y = x` as `y = e x`. -/
theorem symm_apply_eq (e : AugmentedEquiv ν₁ ν₂) {y : X₂} {x : X₁} :
    e.symm y = x ↔ y = e x := e.toEquiv.symm_apply_eq

/-- Characterization of `x = e.symm y` as `e x = y`. -/
theorem eq_symm_apply (e : AugmentedEquiv ν₁ ν₂) {y : X₂} {x : X₁} :
    x = e.symm y ↔ e x = y := e.toEquiv.eq_symm_apply

/-- Composition of augmented equivalences in diagram order (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[trans] def trans (e₁ : AugmentedEquiv ν₁ ν₂) (e₂ : AugmentedEquiv ν₂ ν₃) :
    AugmentedEquiv ν₁ ν₃ :=
  { e₁.toEquiv.trans e₂.toEquiv with
    map_op_smul' := fun x g ↦ by
      change e₂ (e₁ (MulOpposite.op g • x)) = MulOpposite.op g • e₂ (e₁ x)
      rw [e₁.map_op_smul, e₂.map_op_smul]
    nu_comp' := fun x ↦ by change ν₃ (e₂ (e₁ x)) = ν₁ x; rw [e₂.nu_comp, e₁.nu_comp] }

@[simp, grind =] theorem trans_apply (e₁ : AugmentedEquiv ν₁ ν₂) (e₂ : AugmentedEquiv ν₂ ν₃)
    (x : X₁) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem coe_trans (e₁ : AugmentedEquiv ν₁ ν₂) (e₂ : AugmentedEquiv ν₂ ν₃) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp] theorem toHom_trans (e₁ : AugmentedEquiv ν₁ ν₂) (e₂ : AugmentedEquiv ν₂ ν₃) :
    (e₁.trans e₂).toHom = e₂.toHom.comp e₁.toHom := rfl

@[simp] theorem symm_trans_apply (e₁ : AugmentedEquiv ν₁ ν₂) (e₂ : AugmentedEquiv ν₂ ν₃)
    (z : X₃) : (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

@[simp, grind =] theorem trans_refl (e : AugmentedEquiv ν₁ ν₂) : e.trans (refl ν₂) = e := by
  ext x; rfl

@[simp, grind =] theorem refl_trans (e : AugmentedEquiv ν₁ ν₂) : (refl ν₁).trans e = e := by
  ext x; rfl

/-- Associativity of `AugmentedEquiv.trans`. -/
theorem trans_assoc (e₁ : AugmentedEquiv ν₁ ν₂) (e₂ : AugmentedEquiv ν₂ ν₃)
    (e₃ : AugmentedEquiv ν₃ ν₄) : (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext x; rfl

@[simp, grind =] theorem symm_trans_self (e : AugmentedEquiv ν₁ ν₂) : e.symm.trans e = refl ν₂ := by
  ext y; simp

@[simp, grind =] theorem self_trans_symm (e : AugmentedEquiv ν₁ ν₂) : e.trans e.symm = refl ν₁ := by
  ext x; simp

/-- Every bijective `Rack.AugmentedHom` upgrades to a `Rack.AugmentedEquiv`. -/
noncomputable def ofBijective (f : AugmentedHom ν₁ ν₂) (hf : Function.Bijective f) :
    AugmentedEquiv ν₁ ν₂ :=
  { Equiv.ofBijective f hf with map_op_smul' := f.map_op_smul, nu_comp' := f.nu_comp }

@[simp, grind =] theorem ofBijective_apply (f : AugmentedHom ν₁ ν₂) (hf : Function.Bijective f)
    (x : X₁) : ofBijective f hf x = f x := rfl

@[simp] theorem coe_ofBijective (f : AugmentedHom ν₁ ν₂) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl

@[simp] theorem toHom_ofBijective (f : AugmentedHom ν₁ ν₂) (hf : Function.Bijective f) :
    (ofBijective f hf).toHom = f := by ext x; rfl

/-- `Rack.IsAugmentedMap` is invariant under `Rack.AugmentedEquiv`. -/
theorem isAugmentedMap_congr (e : AugmentedEquiv ν₁ ν₂) :
    IsAugmentedMap G ν₁ ↔ IsAugmentedMap G ν₂ :=
  ⟨fun _ ↦ e.symm.toHom.isAugmentedMap_comap, fun _ ↦ e.toHom.isAugmentedMap_comap⟩

/-- `Rack.IsAugmentedQuandle` is invariant under `Rack.AugmentedEquiv`. -/
theorem isAugmentedQuandle_congr (e : AugmentedEquiv ν₁ ν₂) :
    IsAugmentedQuandle G ν₁ ↔ IsAugmentedQuandle G ν₂ :=
  ⟨fun _ ↦ e.toHom.isAugmentedQuandle_of_surjective e.surjective,
    fun _ ↦ e.symm.toHom.isAugmentedQuandle_of_surjective e.symm.surjective⟩
end Basic

section AutGroup
variable {G X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] {ν : X → G}
/-- Automorphism group structure on `AugmentedEquiv ν ν` under composition. -/
instance instGroup : Group (AugmentedEquiv ν ν) where
  mul e₁ e₂ := e₂.trans e₁; one := refl ν; inv := symm
  mul_assoc _ _ _ := rfl; one_mul _ := rfl; mul_one _ := rfl; inv_mul_cancel := self_trans_symm

@[simp, grind =] theorem one_apply (x : X) : (1 : AugmentedEquiv ν ν) x = x := rfl

@[simp, grind =] theorem mul_apply (e₁ e₂ : AugmentedEquiv ν ν) (x : X) :
    (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp] theorem inv_apply (e : AugmentedEquiv ν ν) (x : X) : e⁻¹ x = e.symm x := rfl
end AutGroup
end AugmentedEquiv

/-! ### Induced Left-Acting Racks and Quandles (`Rack.Augmented`) -/

/-- Type wrapper equipping `(X, ν)` with the induced rack `x ◃ y = augRightAct ν y x`. -/
@[ext] structure Augmented (G X : Type*) [Group G] [MulAction Gᵐᵒᵖ X] (ν : X → G) where
  /-- Wraps an element of `X` into `Rack.Augmented G X ν`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace Augmented
section Carrier
variable {G X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] {ν : X → G}
@[simp] theorem val_ofVal (x : X) : (ofVal x : Augmented G X ν).val = x := rfl

@[simp] theorem ofVal_val (x : Augmented G X ν) : ofVal x.val = x := rfl

variable (G X ν) in
/-- Canonical bijection between `Rack.Augmented G X ν` and `X`. -/
def equiv : Augmented G X ν ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : Augmented G X ν) : equiv G X ν x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv G X ν).symm x = ofVal x := rfl

/-- `Rack.Augmented G X ν` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (Augmented G X ν) := h.map ofVal

/-- `Rack.Augmented G X ν` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (Augmented G X ν) := ⟨ofVal default⟩

/-- `Rack.Augmented G X ν` is a subsingleton whenever `X` is a subsingleton. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (Augmented G X ν) :=
  (equiv G X ν).injective.subsingleton

/-- `Rack.Augmented G X ν` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (Augmented G X ν) :=
  (equiv G X ν).symm.injective.nontrivial

/-- `Rack.Augmented G X ν` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (Augmented G X ν) :=
  Finite.of_equiv X (equiv G X ν).symm

/-- `Rack.Augmented G X ν` carries decidable equality whenever `X` does. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (Augmented G X ν) :=
  (equiv G X ν).decidableEq
end Carrier

section FintypeCarrier
variable {G X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] {ν : X → G}
/-- `Rack.Augmented G X ν` carries a canonical `Fintype` structure whenever `X` does. -/
instance instFintype [Fintype X] : Fintype (Augmented G X ν) :=
  Fintype.ofEquiv X (equiv G X ν).symm
end FintypeCarrier

section RackStructure
variable {G X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] {ν : X → G}

/-- Induced left-acting `Rack` structure on `Rack.Augmented G X ν` when `[IsAugmentedMap G ν]`. -/
instance instRack [IsAugmentedMap G ν] : Rack (Augmented G X ν) where
  act x y := ofVal (augRightAct ν y.val x.val)
  self_distrib {x y z} := Augmented.ext (augRightAct_self_distrib z.val y.val x.val)
  invAct x y := ofVal (augRightInvAct ν y.val x.val)
  left_inv x y := Augmented.ext (augRightInvAct_augRightAct ν y.val x.val)
  right_inv x y := Augmented.ext (augRightAct_augRightInvAct ν y.val x.val)

/-- Forward rack operation on `Rack.Augmented G X ν`: `ofVal (augRightAct ν y.val x.val)`. -/
@[simp, grind =] theorem act_eq [IsAugmentedMap G ν] (x y : Augmented G X ν) :
    x ◃ y = ofVal (augRightAct ν y.val x.val) := rfl

/-- Inverse rack operation on `Rack.Augmented G X ν`: `ofVal (augRightInvAct ν y.val x.val)`. -/
@[simp, grind =] theorem invAct_eq [IsAugmentedMap G ν] (x y : Augmented G X ν) :
    x ◃⁻¹ y = ofVal (augRightInvAct ν y.val x.val) := rfl

/-- Explicit right-action formula for `x ◃ y` on `Rack.Augmented G X ν`. -/
theorem act_eq_op_smul [IsAugmentedMap G ν] (x y : Augmented G X ν) :
    x ◃ y = ofVal (MulOpposite.op (ν x.val) • y.val) := rfl

/-- Explicit right-action formula for `x ◃⁻¹ y` on `Rack.Augmented G X ν`. -/
theorem invAct_eq_op_smul [IsAugmentedMap G ν] (x y : Augmented G X ν) :
    x ◃⁻¹ y = ofVal (MulOpposite.op (ν x.val)⁻¹ • y.val) := rfl

/-- Induced `Quandle` structure on `Rack.Augmented G X ν` when `[IsAugmentedQuandle G ν]`. -/
instance instQuandle [IsAugmentedQuandle G ν] : Quandle (Augmented G X ν) where
  fix {x} := Augmented.ext (IsAugmentedQuandle.fix_op_smul x.val)

/-- Constructs `Quandle (Augmented G X ν)` from `∀ x : X, MulOpposite.op (ν x) • x = x`. -/
@[instance_reducible]
def quandleOfFix [IsAugmentedMap G ν] (hfix : ∀ x : X, MulOpposite.op (ν x) • x = x) :
    Quandle (Augmented G X ν) := { fix := fun {x} ↦ Augmented.ext (hfix x.val) }

/-- `Augmented G X ν` satisfies `x ◃ x = x` for all `x` iff `∀ x : X, op (ν x) • x = x`. -/
theorem act_self_eq_self_iff [IsAugmentedMap G ν] :
    (∀ x : Augmented G X ν, x ◃ x = x) ↔ ∀ x : X, MulOpposite.op (ν x) • x = x :=
  ⟨fun h x ↦ congrArg val (h (ofVal x)), fun h x ↦ Augmented.ext (h x.val)⟩

variable (G X ν) in
/-- Canonical shelf homomorphism `Augmented G X ν →◃ Quandle.Conj G` sending `x ↦ (ν x.val)⁻¹`. -/
def toConjHom [IsAugmentedMap G ν] : Augmented G X ν →◃ Quandle.Conj G where
  toFun x := ((ν x.val)⁻¹ : G)
  map_act' {x y} := by
    change (ν (augRightAct ν y.val x.val))⁻¹ = (ν x.val)⁻¹ * (ν y.val)⁻¹ * ((ν x.val)⁻¹)⁻¹
    rw [nu_augRightAct ν]; group

@[simp, grind =] theorem toConjHom_apply [IsAugmentedMap G ν] (x : Augmented G X ν) :
    toConjHom G X ν x = ((ν x.val)⁻¹ : Quandle.Conj G) := rfl

variable (G X ν) in
/-- Group homomorphism `Gᵐᵒᵖ →* (Augmented G X ν ≃◃ Augmented G X ν)` from the right `G`-action. -/
def rightActAutHom [IsAugmentedMap G ν] : Gᵐᵒᵖ →* (Augmented G X ν ≃◃ Augmented G X ν) where
  toFun g :=
    { (equiv G X ν).trans ((MulAction.toPerm g).trans (equiv G X ν).symm) with
      map_act' := fun {x y} ↦
        Augmented.ext (augRightAct_op_smul y.val x.val (MulOpposite.unop g)).symm }
  map_one' := by ext x; exact one_smul Gᵐᵒᵖ x.val
  map_mul' g₁ g₂ := by ext x; exact mul_smul g₁ g₂ x.val

@[simp, grind =] theorem rightActAutHom_apply [IsAugmentedMap G ν] (g : Gᵐᵒᵖ)
    (x : Augmented G X ν) : rightActAutHom G X ν g x = ofVal (g • x.val) := rfl

@[simp, grind =] theorem rightActAutHom_symm_apply [IsAugmentedMap G ν] (g : Gᵐᵒᵖ)
    (x : Augmented G X ν) : (rightActAutHom G X ν g).symm x = ofVal (g⁻¹ • x.val) := rfl

/-- Evaluating `rightActAutHom` at `MulOpposite.op (ν x.val)` recovers `Rack.innerAut x`. -/
theorem rightActAutHom_op_nu [IsAugmentedMap G ν] (x : Augmented G X ν) :
    rightActAutHom G X ν (MulOpposite.op (ν x.val)) = Rack.innerAut x := by ext y; rfl

variable (G X) in
/-- Canonical isomorphism `Augmented G X (fun _ ↦ 1) ≃◃ Shelf.Trivial X` for `ν = 1`. -/
def constOneEquivTrivial : Augmented G X (fun _ : X ↦ (1 : G)) ≃◃ Shelf.Trivial X :=
  { (equiv G X (fun _ : X ↦ (1 : G))).trans (Shelf.Trivial.equiv X).symm with
    map_act' := fun {_ _} ↦ by ext; simp [augRightAct_def] }

@[simp, grind =] theorem constOneEquivTrivial_apply (x : Augmented G X (fun _ : X ↦ (1 : G))) :
    constOneEquivTrivial G X x = Shelf.Trivial.ofVal x.val := rfl

@[simp, grind =] theorem constOneEquivTrivial_symm_apply (y : Shelf.Trivial X) :
    (constOneEquivTrivial G X).symm y = ofVal y.val := rfl

/-- Canonical rack isomorphism from `x ↦ (ν x)⁻¹` onto the opposite rack `(Augmented G X ν)ᵐᵒᵖ`. -/
def invAugEquivOpposite [IsAugmentedMap G ν] :
    @ShelfEquiv (Augmented G X (fun x ↦ (ν x)⁻¹)) (Augmented G X ν)ᵐᵒᵖ
      (@Rack.toShelf _ (@instRack G X _ _ _ IsAugmentedMap.inv)) _ :=
  let _ : Rack (Augmented G X (fun x ↦ (ν x)⁻¹)) := @instRack G X _ _ _ IsAugmentedMap.inv
  { toEquiv := (equiv G X (fun x ↦ (ν x)⁻¹)).trans ((equiv G X ν).symm.trans MulOpposite.opEquiv)
    map_act' := fun {_ _} ↦ rfl }
end RackStructure
end Augmented

namespace AugmentedHom
section Functoriality
variable {G X₁ X₂ X₃ : Type*} [Group G]
  [MulAction Gᵐᵒᵖ X₁] [MulAction Gᵐᵒᵖ X₂] [MulAction Gᵐᵒᵖ X₃]
  {ν₁ : X₁ → G} {ν₂ : X₂ → G} {ν₃ : X₃ → G}
/-- Every `Rack.AugmentedHom` induces a `ShelfHom` between the induced augmented racks. -/
def toShelfHom [IsAugmentedMap G ν₁] [IsAugmentedMap G ν₂] (f : AugmentedHom ν₁ ν₂) :
    Augmented G X₁ ν₁ →◃ Augmented G X₂ ν₂ :=
  ⟨fun x ↦ Augmented.ofVal (f x.val), fun {x y} ↦ Augmented.ext (f.map_augRightAct y.val x.val)⟩

@[simp, grind =] theorem toShelfHom_apply [IsAugmentedMap G ν₁] [IsAugmentedMap G ν₂]
    (f : AugmentedHom ν₁ ν₂) (x : Augmented G X₁ ν₁) :
    f.toShelfHom x = Augmented.ofVal (f x.val) := rfl

@[simp] theorem toShelfHom_id [IsAugmentedMap G ν₁] :
    (id ν₁).toShelfHom = ShelfHom.id (Augmented G X₁ ν₁) := by ext x; rfl

/-- Functoriality of `AugmentedHom.toShelfHom` under composition. -/
theorem toShelfHom_comp [IsAugmentedMap G ν₁] [IsAugmentedMap G ν₂] [IsAugmentedMap G ν₃]
    (g : AugmentedHom ν₂ ν₃) (f : AugmentedHom ν₁ ν₂) :
    (g.comp f).toShelfHom = g.toShelfHom.comp f.toShelfHom := by ext x; rfl
end Functoriality
end AugmentedHom

namespace AugmentedEquiv
section Functoriality
variable {G X₁ X₂ X₃ : Type*} [Group G]
  [MulAction Gᵐᵒᵖ X₁] [MulAction Gᵐᵒᵖ X₂] [MulAction Gᵐᵒᵖ X₃]
  {ν₁ : X₁ → G} {ν₂ : X₂ → G} {ν₃ : X₃ → G}
/-- Every `Rack.AugmentedEquiv` induces a `ShelfEquiv` between the induced augmented racks. -/
def toShelfEquiv [IsAugmentedMap G ν₁] [IsAugmentedMap G ν₂] (e : AugmentedEquiv ν₁ ν₂) :
    Augmented G X₁ ν₁ ≃◃ Augmented G X₂ ν₂ :=
  { (Augmented.equiv G X₁ ν₁).trans (e.toEquiv.trans (Augmented.equiv G X₂ ν₂).symm) with
    map_act' := fun {x y} ↦ Augmented.ext (e.map_augRightAct y.val x.val) }

@[simp, grind =] theorem toShelfEquiv_apply [IsAugmentedMap G ν₁] [IsAugmentedMap G ν₂]
    (e : AugmentedEquiv ν₁ ν₂) (x : Augmented G X₁ ν₁) :
    e.toShelfEquiv x = Augmented.ofVal (e x.val) := rfl

@[simp, grind =] theorem toShelfEquiv_symm_apply [IsAugmentedMap G ν₁] [IsAugmentedMap G ν₂]
    (e : AugmentedEquiv ν₁ ν₂) (y : Augmented G X₂ ν₂) :
    e.toShelfEquiv.symm y = Augmented.ofVal (e.symm y.val) := rfl

@[simp] theorem toShelfHom_toShelfEquiv [IsAugmentedMap G ν₁] [IsAugmentedMap G ν₂]
    (e : AugmentedEquiv ν₁ ν₂) : e.toShelfEquiv.toShelfHom = e.toHom.toShelfHom := rfl

@[simp] theorem toShelfEquiv_refl [IsAugmentedMap G ν₁] :
    (refl ν₁).toShelfEquiv = ShelfEquiv.refl (Augmented G X₁ ν₁) := by ext x; rfl

@[simp] theorem toShelfEquiv_symm [IsAugmentedMap G ν₁] [IsAugmentedMap G ν₂]
    (e : AugmentedEquiv ν₁ ν₂) : e.symm.toShelfEquiv = e.toShelfEquiv.symm := by ext y; rfl

/-- Functoriality of `AugmentedEquiv.toShelfEquiv` under `trans`. -/
theorem toShelfEquiv_trans [IsAugmentedMap G ν₁] [IsAugmentedMap G ν₂] [IsAugmentedMap G ν₃]
    (e₁ : AugmentedEquiv ν₁ ν₂) (e₂ : AugmentedEquiv ν₂ ν₃) :
    (e₁.trans e₂).toShelfEquiv = e₁.toShelfEquiv.trans e₂.toShelfEquiv := by ext x; rfl
end Functoriality
end AugmentedEquiv

/-! ### Structural Criteria on Induced Augmented Racks -/

section StructuralCriteria
variable {G X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] {ν : X → G} [IsAugmentedMap G ν]

/-- `Augmented G X ν` is a trivial shelf iff every `ν x` acts trivially on `X`. -/
theorem isTrivial_augmented_iff :
    Shelf.IsTrivial (Augmented G X ν) ↔ ∀ x y : X, MulOpposite.op (ν x) • y = y := by
  rw [Shelf.isTrivial_iff]
  exact ⟨fun h x y ↦ congrArg Augmented.val (h (.ofVal x) (.ofVal y)),
    fun h x y ↦ Augmented.ext (h x.val y.val)⟩

/-- `Augmented G X ν` is involutory iff every `ν x ^ 2` acts trivially on `X`. -/
theorem isInvolutory_augmented_iff :
    IsInvolutory (Augmented G X ν) ↔ ∀ x y : X, MulOpposite.op (ν x ^ 2) • y = y := by
  rw [isInvolutory_iff]
  have hsq (a b : X) :
      ((Augmented.ofVal a : Augmented G X ν) ◃ Augmented.ofVal a ◃ Augmented.ofVal b).val =
        MulOpposite.op (ν a ^ 2) • b := by
    simp only [Augmented.act_eq, Augmented.val_ofVal, augRightAct_def, ← mul_smul,
      ← MulOpposite.op_mul, sq]
  exact ⟨fun h x y ↦ (hsq x y).symm.trans (congrArg Augmented.val (h (.ofVal x) (.ofVal y))),
    fun h x y ↦ Augmented.ext ((hsq x.val y.val).trans (h x.val y.val))⟩

/-- `Augmented G X ν` is faithful iff distinct elements induce distinct right actions via `ν`. -/
theorem isFaithful_augmented_iff :
    IsFaithful (Augmented G X ν) ↔
      ∀ x y : X, (∀ z : X, MulOpposite.op (ν x) • z = MulOpposite.op (ν y) • z) → x = y := by
  rw [isFaithful_iff]
  refine ⟨fun h x y hxy ↦ congrArg Augmented.val (h (.ofVal x) (.ofVal y) fun z ↦
      Augmented.ext (hxy z.val)),
    fun h x y hxy ↦ Augmented.ext (h x.val y.val fun z ↦
      congrArg Augmented.val (hxy (.ofVal z)))⟩

/-- When `FaithfulSMul Gᵐᵒᵖ X` holds, `Augmented G X ν` is faithful iff `ν` is injective. -/
theorem isFaithful_augmented_iff_injective [FaithfulSMul Gᵐᵒᵖ X] :
    IsFaithful (Augmented G X ν) ↔ Function.Injective ν := by
  rw [isFaithful_augmented_iff, Function.Injective]
  refine ⟨fun h x y hν ↦ h x y fun z ↦ by rw [hν],
    fun hinj x y hxy ↦ hinj (MulOpposite.op_injective (eq_of_smul_eq_smul hxy))⟩

/-- Whenever all augmentation values commute pairwise, `Augmented G X ν` is medial. -/
theorem isAbelian_augmented_of_nu_comm (hcomm : ∀ x y : X, ν x * ν y = ν y * ν x) :
    IsAbelian (Augmented G X ν) := by
  rw [isAbelian_iff]; intro x y z w; ext
  simp only [Augmented.act_eq, Augmented.val_ofVal, augRightAct_def,
    IsAugmentedMap.map_op_smul (ν := ν)]
  have hconj (a b : X) : (ν a)⁻¹ * ν b * ν a = ν b := by
    rw [mul_assoc, hcomm b a, inv_mul_cancel_left]
  rw [hconj x.val y.val, hconj x.val z.val, ← mul_smul, ← mul_smul, ← MulOpposite.op_mul,
    ← MulOpposite.op_mul, hcomm z.val y.val]

/-- Whenever `X` is nonempty and `Gᵐᵒᵖ` acts pretransitively on `X`, `Augmented G X ν` is
homogeneous. -/
theorem isHomogeneous_augmented [Nonempty X] [MulAction.IsPretransitive Gᵐᵒᵖ X] :
    IsHomogeneous (Augmented G X ν) := by
  rw [isHomogeneous_iff]; refine ⟨inferInstance, fun x y ↦ ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Gᵐᵒᵖ x.val y.val
  exact ⟨Augmented.rightActAutHom G X ν g, Augmented.ext hg⟩

/-- Whenever `X` is nonempty, `Gᵐᵒᵖ` acts pretransitively on `X`, and `Set.range ν` generates `G`,
`Augmented G X ν` is connected (`Rack.IsConnected`). -/
theorem isConnected_augmented [Nonempty X] [MulAction.IsPretransitive Gᵐᵒᵖ X]
    (hgen : Subgroup.closure (Set.range ν) = ⊤) : IsConnected (Augmented G X ν) := by
  rw [isConnected_iff]; refine ⟨inferInstance, fun x y ↦ ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Gᵐᵒᵖ x.val y.val
  have hin : ∀ u ∈ Subgroup.closure (Set.range ν),
      Augmented.rightActAutHom G X ν (MulOpposite.op u) ∈
        innerAutSubgroup (Augmented G X ν) := by
    intro u hmem
    induction hmem using Subgroup.closure_induction with
    | mem v hv =>
      obtain ⟨z, rfl⟩ := hv
      rw [show z = (Augmented.ofVal z : Augmented G X ν).val from rfl,
        Augmented.rightActAutHom_op_nu]
      exact innerAut_mem_innerAutSubgroup _
    | one => rw [MulOpposite.op_one, map_one]; exact Subgroup.one_mem _
    | mul a b _ _ iha ihb => rw [MulOpposite.op_mul, map_mul]; exact Subgroup.mul_mem _ ihb iha
    | inv a _ iha => rw [MulOpposite.op_inv, map_inv]; exact Subgroup.inv_mem _ iha
  exact ⟨⟨Augmented.rightActAutHom G X ν g,
    hin (MulOpposite.unop g) (hgen ▸ Subgroup.mem_top _)⟩, Augmented.ext hg⟩
end StructuralCriteria

section CommGroupAbelian
variable {G X : Type*} [CommGroup G] [MulAction Gᵐᵒᵖ X] {ν : X → G} [IsAugmentedMap G ν]
/-- Every augmented rack over a commutative group `G` is medial (`Rack.IsAbelian`). -/
theorem isAbelian_augmented_of_commGroup : IsAbelian (Augmented G X ν) :=
  isAbelian_augmented_of_nu_comm fun x y ↦ mul_comm (ν x) (ν y)
end CommGroupAbelian

/-! ### Canonical Example 1: Right Group Conjugation (`Rack.InnerConj`) -/

/-- Type wrapper equipping a group `G` with right conjugation `op g • x = g⁻¹ * x * g`. -/
@[ext] structure InnerConj (G : Type*) where
  /-- Wraps an element of `G` into `Rack.InnerConj G`. -/
  ofVal ::
  /-- Extracts the underlying group element in `G`. -/
  val : G

namespace InnerConj
section Carrier
variable {G : Type*}
@[simp] theorem val_ofVal (g : G) : (ofVal g : InnerConj G).val = g := rfl

@[simp] theorem ofVal_val (x : InnerConj G) : ofVal x.val = x := rfl

variable (G) in
/-- Canonical bijection between `Rack.InnerConj G` and `G`. -/
def equiv : InnerConj G ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : InnerConj G) : equiv G x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofVal g := rfl

/-- `Rack.InnerConj G` is nonempty whenever `G` is nonempty. -/
instance instNonempty [h : Nonempty G] : Nonempty (InnerConj G) := h.map ofVal

/-- `Rack.InnerConj G` is inhabited by `ofVal 1` whenever `G` has `1`. -/
instance instInhabited [One G] : Inhabited (InnerConj G) := ⟨ofVal 1⟩

/-- `Rack.InnerConj G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (InnerConj G) :=
  (equiv G).symm.injective.nontrivial

/-- `Rack.InnerConj G` is finite whenever `G` is finite. -/
instance instFinite [Finite G] : Finite (InnerConj G) := Finite.of_equiv G (equiv G).symm

/-- `Rack.InnerConj G` carries decidable equality whenever `G` does. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (InnerConj G) := (equiv G).decidableEq
end Carrier

section FintypeCarrier
variable {G : Type*}
/-- `Rack.InnerConj G` carries a canonical `Fintype` structure whenever `G` does. -/
instance instFintype [Fintype G] : Fintype (InnerConj G) := Fintype.ofEquiv G (equiv G).symm
end FintypeCarrier

section Group
variable {G : Type*} [Group G]
/-- Right conjugation action `MulOpposite.op g • ofVal x = ofVal (g⁻¹ * x * g)` on `InnerConj G`. -/
instance instMulAction : MulAction Gᵐᵒᵖ (InnerConj G) where
  smul g x := ofVal ((MulOpposite.unop g)⁻¹ * x.val * MulOpposite.unop g)
  one_smul x := InnerConj.ext (by change (1 : G)⁻¹ * x.val * 1 = x.val; group)
  mul_smul g₁ g₂ x := InnerConj.ext <| by
    change (MulOpposite.unop g₂ * MulOpposite.unop g₁)⁻¹ * x.val *
        (MulOpposite.unop g₂ * MulOpposite.unop g₁) =
      (MulOpposite.unop g₁)⁻¹ * ((MulOpposite.unop g₂)⁻¹ * x.val * MulOpposite.unop g₂) *
        MulOpposite.unop g₁
    group

@[simp, grind =] theorem op_smul_ofVal (g x : G) :
    MulOpposite.op g • (ofVal x : InnerConj G) = ofVal (g⁻¹ * x * g) := rfl

@[simp, grind =] theorem val_op_smul (g : G) (x : InnerConj G) :
    (MulOpposite.op g • x).val = g⁻¹ * x.val * g := rfl

/-- The identity unwrap `InnerConj.val : InnerConj G → G` satisfies `Rack.IsAugmentedMap`. -/
instance instIsAugmentedMap : IsAugmentedMap G (val : InnerConj G → G) := ⟨fun _ _ ↦ rfl⟩

/-- `InnerConj.val : InnerConj G → G` satisfies `Rack.IsAugmentedQuandle`. -/
instance instIsAugmentedQuandle : IsAugmentedQuandle G (val : InnerConj G → G) where
  fix_op_smul x := InnerConj.ext (by change x.val⁻¹ * x.val * x.val = x.val; group)

/-- For every `n : ℤ`, `x ↦ x.val ^ n` on `InnerConj G` is an idempotent augmented map. -/
theorem isAugmentedQuandle_zpow (n : ℤ) :
    IsAugmentedQuandle G (fun x : InnerConj G ↦ x.val ^ n) where
  toIsAugmentedMap := IsAugmentedMap.zpow n
  fix_op_smul x := InnerConj.ext <| by
    change (x.val ^ n)⁻¹ * x.val * x.val ^ n = x.val
    rw [← zpow_neg, ← zpow_add_one, ← zpow_add, neg_add_cancel_comm, zpow_one]

variable (G) in
/-- Canonical quandle isomorphism `Augmented G (InnerConj G) InnerConj.val ≃◃ Quandle.Conj G`
given by group inversion `x ↦ x.val.val⁻¹`. -/
def augmentedEquivConj :
    Augmented G (InnerConj G) (val : InnerConj G → G) ≃◃ Quandle.Conj G :=
  { (Augmented.equiv G (InnerConj G) val).trans ((equiv G).trans (Equiv.inv G)) with
    map_act' := fun {x y} ↦ by
      change (x.val.val⁻¹ * y.val.val * x.val.val)⁻¹ =
        x.val.val⁻¹ * y.val.val⁻¹ * (x.val.val⁻¹)⁻¹
      group }

@[simp, grind =] theorem augmentedEquivConj_apply
    (x : Augmented G (InnerConj G) (val : InnerConj G → G)) :
    augmentedEquivConj G x = (x.val.val⁻¹ : Quandle.Conj G) := rfl

@[simp, grind =] theorem augmentedEquivConj_symm_apply (g : Quandle.Conj G) :
    (augmentedEquivConj G).symm g = Augmented.ofVal (ofVal (g : G)⁻¹) := rfl

variable (G) in
/-- Canonical quandle isomorphism onto `Quandle.ConjN n G` via `x ↦ ConjN.ofVal x.val.val⁻¹`. -/
def augmentedZPowEquivConjN (n : ℤ) :
    @ShelfEquiv (Augmented G (InnerConj G) (fun x : InnerConj G ↦ x.val ^ n)) (Quandle.ConjN n G)
      (@Rack.toShelf _ (@Augmented.instRack G (InnerConj G) _ _ _ (IsAugmentedMap.zpow n))) _ :=
  let _ : Rack (Augmented G (InnerConj G) (fun x : InnerConj G ↦ x.val ^ n)) :=
    @Augmented.instRack G (InnerConj G) _ _ _ (IsAugmentedMap.zpow n)
  { toEquiv :=
      (Augmented.equiv G (InnerConj G) (fun x : InnerConj G ↦ x.val ^ n)).trans
        ((equiv G).trans ((Equiv.inv G).trans (Quandle.ConjN.equiv n G).symm))
    map_act' := fun {x y} ↦ by
      ext
      change ((x.val.val ^ n)⁻¹ * y.val.val * x.val.val ^ n)⁻¹ =
        (x.val.val⁻¹) ^ n * y.val.val⁻¹ * (x.val.val⁻¹) ^ (-n)
      rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_zpow, zpow_neg]; group }
end Group
end InnerConj

/-! ### Canonical Example 2: Cyclic Shift Racks (`Rack.CyclicShift`) -/

/-- Type wrapper on `ZMod n` carrying right translation by `Multiplicative ℤ`. -/
@[ext] structure CyclicShift (n : ℕ) where
  /-- Wraps a residue class in `ZMod n` into `Rack.CyclicShift n`. -/
  ofVal ::
  /-- Extracts the underlying residue class in `ZMod n`. -/
  val : ZMod n

namespace CyclicShift
section Carrier
variable {n : ℕ}
@[simp] theorem val_ofVal (a : ZMod n) : (ofVal a : CyclicShift n).val = a := rfl

@[simp] theorem ofVal_val (x : CyclicShift n) : ofVal x.val = x := rfl

variable (n) in
/-- Canonical bijection between `Rack.CyclicShift n` and `ZMod n`. -/
def equiv : CyclicShift n ≃ ZMod n := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : CyclicShift n) : equiv n x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (a : ZMod n) : (equiv n).symm a = ofVal a := rfl

/-- `Rack.CyclicShift n` is always nonempty (`ofVal 0`). -/
instance instNonempty (n : ℕ) : Nonempty (CyclicShift n) := ⟨ofVal 0⟩

/-- `Rack.CyclicShift n` is inhabited by `ofVal 0`. -/
instance instInhabited (n : ℕ) : Inhabited (CyclicShift n) := ⟨ofVal 0⟩

/-- `Rack.CyclicShift n` is nontrivial whenever `1 < n`. -/
instance instNontrivial [Fact (1 < n)] : Nontrivial (CyclicShift n) :=
  (equiv n).symm.injective.nontrivial

/-- `Rack.CyclicShift n` carries decidable equality inherited from `ZMod n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (CyclicShift n) := (equiv n).decidableEq

/-- `Rack.CyclicShift n` carries a canonical `Fintype` structure when `[NeZero n]`. -/
instance instFintype (n : ℕ) [NeZero n] : Fintype (CyclicShift n) :=
  Fintype.ofEquiv (ZMod n) (equiv n).symm

/-- Right action of `Multiplicative ℤ` on `CyclicShift n` by integer translation modulo `n`. -/
instance instMulAction (n : ℕ) : MulAction (Multiplicative ℤ)ᵐᵒᵖ (CyclicShift n) where
  smul g x := ofVal (x.val + ((Multiplicative.toAdd (MulOpposite.unop g) : ℤ) : ZMod n))
  one_smul x := CyclicShift.ext <| by
    change x.val + ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ZMod n) = x.val
    rw [toAdd_one, Int.cast_zero, add_zero]
  mul_smul g₁ g₂ x := CyclicShift.ext <| by
    change x.val +
        ((Multiplicative.toAdd (MulOpposite.unop g₂ * MulOpposite.unop g₁) : ℤ) : ZMod n) =
      (x.val + ((Multiplicative.toAdd (MulOpposite.unop g₂) : ℤ) : ZMod n)) +
        ((Multiplicative.toAdd (MulOpposite.unop g₁) : ℤ) : ZMod n)
    rw [toAdd_mul, Int.cast_add, add_assoc]

@[simp, grind =] theorem op_ofAdd_smul (k : ℤ) (x : CyclicShift n) :
    MulOpposite.op (Multiplicative.ofAdd k) • x = ofVal (x.val + (k : ZMod n)) := by
  refine CyclicShift.ext ?_
  change x.val + ((Multiplicative.toAdd (Multiplicative.ofAdd k) : ℤ) : ZMod n) = x.val + ↑k
  rw [toAdd_ofAdd]

/-- `Multiplicative ℤ` acts pretransitively on `CyclicShift n` by translation. -/
instance instIsPretransitive (n : ℕ) :
    MulAction.IsPretransitive (Multiplicative ℤ)ᵐᵒᵖ (CyclicShift n) where
  exists_smul_eq x y := by
    have ⟨k, hk⟩ : ∃ k : ℤ, (k : ZMod n) = y.val - x.val :=
      match n, x, y with
      | 0, x, y => ⟨y.val - x.val, Int.cast_id⟩
      | _ + 1, x, y => ⟨(y.val - x.val).val, by simp⟩
    exact ⟨MulOpposite.op (Multiplicative.ofAdd k), by rw [op_ofAdd_smul, hk, add_sub_cancel]⟩

/-- Constant unit augmentation `x ↦ Multiplicative.ofAdd 1` on `Rack.CyclicShift n`. -/
def aug (n : ℕ) : CyclicShift n → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd 1

@[simp, grind =] theorem aug_apply (n : ℕ) (x : CyclicShift n) :
    aug n x = Multiplicative.ofAdd 1 := rfl

/-- `CyclicShift.aug n` is an augmented map over the abelian group `Multiplicative ℤ`. -/
instance instIsAugmentedMap (n : ℕ) : IsAugmentedMap (Multiplicative ℤ) (aug n) :=
  inferInstanceAs
    (IsAugmentedMap (Multiplicative ℤ) (fun _ : CyclicShift n ↦ Multiplicative.ofAdd 1))

/-- Right augmented action on `CyclicShift n` shifts by `+ 1` (`x * y = x + 1`). -/
@[simp, grind =] theorem augRightAct_aug (x y : CyclicShift n) :
    augRightAct (aug n) x y = ofVal (x.val + 1) := by
  rw [augRightAct_def, aug_apply, op_ofAdd_smul, Int.cast_one]

/-- Inverse right augmented action on `CyclicShift n` shifts by `- 1` (`x *⁻¹ y = x - 1`). -/
@[simp, grind =] theorem augRightInvAct_aug (x y : CyclicShift n) :
    augRightInvAct (aug n) x y = ofVal (x.val - 1) := by
  rw [augRightInvAct_def, aug_apply, ← ofAdd_neg, op_ofAdd_smul, Int.cast_neg, Int.cast_one,
    sub_eq_add_neg]

/-- The induced cyclic shift rack on `CyclicShift n` is medial (`Rack.IsAbelian`) for every `n`. -/
theorem isAbelian_augmented (n : ℕ) :
    IsAbelian (Augmented (Multiplicative ℤ) (CyclicShift n) (aug n)) :=
  isAbelian_augmented_of_commGroup

/-- The induced cyclic shift rack on `CyclicShift n` is connected (`Rack.IsConnected`). -/
theorem isConnected_augmented_cyclicShift (n : ℕ) :
    IsConnected (Augmented (Multiplicative ℤ) (CyclicShift n) (aug n)) := by
  refine Rack.isConnected_augmented (ν := aug n) ?_
  rw [eq_top_iff]; intro g _
  have hg : g = Multiplicative.ofAdd 1 ^ Multiplicative.toAdd g := by
    rw [← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd]
  rw [hg]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (k := Set.range (aug n)) ⟨ofVal 0, rfl⟩) _

/-- `CyclicShift.aug n` is idempotent (`IsAugmentedQuandle`) iff `n = 1`. -/
theorem isAugmentedQuandle_iff {n : ℕ} :
    IsAugmentedQuandle (Multiplicative ℤ) (aug n) ↔ n = 1 := by
  rw [Rack.isAugmentedQuandle_iff]
  refine ⟨fun ⟨_, hfix⟩ ↦ ?_, fun hn ↦ ⟨(instIsAugmentedMap n).map_op_smul, fun x ↦ ?_⟩⟩
  · have h0 := congrArg val (hfix (ofVal 0))
    rw [aug_apply, op_ofAdd_smul, val_ofVal, val_ofVal, Int.cast_one, zero_add] at h0
    exact ZMod.one_eq_zero_iff.mp h0
  · subst hn; exact CyclicShift.ext (Subsingleton.elim _ _)

/-- For `n = 3`, `CyclicShift.aug 3` is not an idempotent augmented map. -/
theorem not_isAugmentedQuandle_three :
    ¬ IsAugmentedQuandle (Multiplicative ℤ) (aug 3) := by rw [isAugmentedQuandle_iff]; decide

/-- For `n = 3`, the induced cyclic shift rack is not a quandle: `0 ◃ 0 = 1 ≠ 0`. -/
theorem exists_act_self_ne_three :
    let x₀ : Augmented (Multiplicative ℤ) (CyclicShift 3) (aug 3) := Augmented.ofVal (ofVal 0)
    x₀ ◃ x₀ = Augmented.ofVal (ofVal 1) ∧ x₀ ◃ x₀ ≠ x₀ := by
  refine ⟨by simp, ?_⟩
  simp only [Augmented.act_eq, augRightAct_aug, zero_add, ne_eq, Augmented.ext_iff,
    CyclicShift.ext_iff]; decide

/-- For `n = 3`, the induced cyclic shift rack is not faithful (`0 ◃ y = 1 ◃ y` while `0 ≠ 1`). -/
theorem not_isFaithful_augmented_three :
    ¬ IsFaithful (Augmented (Multiplicative ℤ) (CyclicShift 3) (aug 3)) := by
  rw [isFaithful_augmented_iff]; intro h
  exact absurd (congrArg val (h (ofVal 0) (ofVal 1) fun _ ↦ rfl)) (by decide)
end Carrier
end CyclicShift

/-! ### Universal Enveloping Augmentation (Every Rack is an Augmented Rack) -/

/-- Wrapper equipping a rack `R` with right action `op g • ofVal y = ofVal (envelAction g⁻¹ y)`. -/
@[ext] structure EnvelRight (R : Type*) [Rack R] where
  /-- Wraps an element of `R` into `Rack.EnvelRight R`. -/
  ofVal ::
  /-- Extracts the underlying rack element in `R`. -/
  val : R

namespace EnvelRight
section Rack
variable {R : Type*} [Rack R]
@[simp] theorem val_ofVal (x : R) : (ofVal x : EnvelRight R).val = x := rfl

@[simp] theorem ofVal_val (x : EnvelRight R) : ofVal x.val = x := rfl

variable (R) in
/-- Canonical bijection between `Rack.EnvelRight R` and `R`. -/
def equiv : EnvelRight R ≃ R := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Right action of `Rack.EnvelGroup R` on `EnvelRight R` via `g ↦ envelAction g⁻¹`. -/
instance instMulAction : MulAction (EnvelGroup R)ᵐᵒᵖ (EnvelRight R) where
  smul g x := ofVal (envelAction (MulOpposite.unop g)⁻¹ x.val)
  one_smul x := EnvelRight.ext <| by
    change envelAction (1 : EnvelGroup R)⁻¹ x.val = x.val
    rw [inv_one, map_one, Equiv.Perm.one_apply]
  mul_smul g₁ g₂ x := EnvelRight.ext <| by
    change envelAction (MulOpposite.unop g₂ * MulOpposite.unop g₁)⁻¹ x.val =
      envelAction (MulOpposite.unop g₁)⁻¹ (envelAction (MulOpposite.unop g₂)⁻¹ x.val)
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

@[simp, grind =] theorem op_smul_ofVal (g : EnvelGroup R) (x : R) :
    MulOpposite.op g • (ofVal x : EnvelRight R) = ofVal (envelAction g⁻¹ x) := rfl

private lemma toEnvelGroup_envelAction (w : EnvelGroup R) (x : R) :
    toEnvelGroup R (envelAction w x) = w * toEnvelGroup R x * w⁻¹ := by
  let K : Subgroup (EnvelGroup R) :=
    { carrier := {g | ∀ y : R, toEnvelGroup R (envelAction g y) = g * toEnvelGroup R y * g⁻¹}
      one_mem' := fun y ↦ by rw [map_one, Equiv.Perm.one_apply]; group
      mul_mem' := fun {a b} ha hb y ↦ by rw [map_mul, Equiv.Perm.mul_apply, ha, hb]; group
      inv_mem' := fun {a} ha y ↦ by
        have key := ha (envelAction a⁻¹ y)
        have hact : envelAction a (envelAction a⁻¹ y) = y := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
        rw [hact] at key
        calc toEnvelGroup R (envelAction a⁻¹ y)
            = a⁻¹ * (a * toEnvelGroup R (envelAction a⁻¹ y) * a⁻¹) * a := by group
          _ = a⁻¹ * toEnvelGroup R y * (a⁻¹)⁻¹ := by rw [← key, inv_inv] }
  let f : R →◃ Quandle.Conj K :=
    ⟨fun z ↦ ⟨toEnvelGroup R z, fun y ↦ by rw [envelAction_prop]; exact (toEnvelGroup R).map_act⟩,
      fun {_ _} ↦ Subtype.ext (toEnvelGroup R).map_act⟩
  have hsec : K.subtype.comp (toEnvelGroup.map f) = MonoidHom.id (EnvelGroup R) :=
    toEnvelGroup.map.symm.injective <| DFunLike.ext _ _ fun z ↦
      congrArg Subtype.val (DFunLike.congr_fun (toEnvelGroup.univ R K f) z)
  have hw : ((toEnvelGroup.map f w : K) : EnvelGroup R) = w := DFunLike.congr_fun hsec w
  simpa only [hw] using (toEnvelGroup.map f w).property x

variable (R) in
/-- Universal augmentation `EnvelRight R → EnvelGroup R` given by `x ↦ (toEnvelGroup R x.val)⁻¹`. -/
def aug (x : EnvelRight R) : EnvelGroup R := (toEnvelGroup R x.val)⁻¹

@[simp, grind =] theorem aug_apply (x : EnvelRight R) : aug R x = (toEnvelGroup R x.val)⁻¹ := rfl

/-- `EnvelRight.aug R` satisfies Fenn and Rourke's augmentation identity unconditionally. -/
instance instIsAugmentedMap : IsAugmentedMap (EnvelGroup R) (aug R) where
  map_op_smul x g := by
    change (toEnvelGroup R (envelAction g⁻¹ x.val))⁻¹ = g⁻¹ * (toEnvelGroup R x.val)⁻¹ * g
    rw [toEnvelGroup_envelAction g⁻¹ x.val]; group
end Rack
end EnvelRight

/-- Fenn--Rourke universal representation: every rack `R` is isomorphic to an augmented rack. -/
def equivAugmentedEnvelGroup (R : Type*) [Rack R] :
    R ≃◃ Augmented (EnvelGroup R) (EnvelRight R) (EnvelRight.aug R) :=
  { (EnvelRight.equiv R).symm.trans
      (Augmented.equiv (EnvelGroup R) (EnvelRight R) (EnvelRight.aug R)).symm with
    map_act' := fun {x y} ↦ Augmented.ext <| EnvelRight.ext <| by
      change x ◃ y = envelAction ((toEnvelGroup R x)⁻¹)⁻¹ y; rw [inv_inv, envelAction_prop] }

@[simp, grind =] theorem equivAugmentedEnvelGroup_apply {R : Type*} [Rack R] (x : R) :
    equivAugmentedEnvelGroup R x = Augmented.ofVal (EnvelRight.ofVal x) := rfl

@[simp, grind =] theorem equivAugmentedEnvelGroup_symm_apply {R : Type*} [Rack R]
    (y : Augmented (EnvelGroup R) (EnvelRight R) (EnvelRight.aug R)) :
    (equivAugmentedEnvelGroup R).symm y = y.val.val := rfl

/-! ### Non-Trivial Positive and Negative Witnesses on `Equiv.Perm (Fin 3)` -/

/-- Type wrapper on `Fin 3` carrying the right action `op g • ofVal i = ofVal (g⁻¹ i)`. -/
@[ext] structure PermFin3Vertex where
  /-- Wraps a vertex `i : Fin 3` into `Rack.PermFin3Vertex`. -/
  ofVal ::
  /-- Underlying vertex in `Fin 3`. -/
  val : Fin 3

namespace PermFin3Vertex
@[simp] theorem val_ofVal (i : Fin 3) : (ofVal i).val = i := rfl

@[simp] theorem ofVal_val (x : PermFin3Vertex) : ofVal x.val = x := rfl

/-- Canonical bijection `PermFin3Vertex ≃ Fin 3`. -/
def equiv : PermFin3Vertex ≃ Fin 3 := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Right action of `Equiv.Perm (Fin 3)` on `PermFin3Vertex` (`op g • ofVal i = ofVal (g⁻¹ i)`). -/
instance instMulAction : MulAction (Equiv.Perm (Fin 3))ᵐᵒᵖ PermFin3Vertex where
  smul g x := ofVal ((MulOpposite.unop g)⁻¹ x.val)
  one_smul _ := PermFin3Vertex.ext rfl
  mul_smul g₁ g₂ x := PermFin3Vertex.ext <| by
    change (MulOpposite.unop g₂ * MulOpposite.unop g₁)⁻¹ x.val =
      (MulOpposite.unop g₁)⁻¹ ((MulOpposite.unop g₂)⁻¹ x.val)
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

@[simp, grind =] theorem op_smul_ofVal (g : Equiv.Perm (Fin 3)) (i : Fin 3) :
    MulOpposite.op g • ofVal i = ofVal (g⁻¹ i) := rfl
end PermFin3Vertex

/-- Geometric triangle-reflection augmentation `i ↦ Equiv.swap (i + 1) (i + 2)` on `Fin 3`. -/
def permFin3VertexAug (x : PermFin3Vertex) : Equiv.Perm (Fin 3) :=
  Equiv.swap (x.val + 1) (x.val + 2)

@[simp, grind =] theorem permFin3VertexAug_apply (x : PermFin3Vertex) :
    permFin3VertexAug x = Equiv.swap (x.val + 1) (x.val + 2) := rfl

/-- `Rack.permFin3VertexAug` is an idempotent augmented map over `Equiv.Perm (Fin 3)`. -/
instance instIsAugmentedQuandlePermFin3VertexAug :
    IsAugmentedQuandle (Equiv.Perm (Fin 3)) permFin3VertexAug where
  map_op_smul := by
    rintro ⟨i⟩ g; simp only [PermFin3Vertex.op_smul_ofVal, permFin3VertexAug_apply]
    revert i g; decide
  fix_op_smul := by
    rintro ⟨i⟩
    simp only [permFin3VertexAug_apply, PermFin3Vertex.op_smul_ofVal, PermFin3Vertex.ext_iff]
    revert i; decide

/-- Quandle isomorphism identifying `permFin3VertexAug` with `Quandle.Dihedral 3`. -/
def permFin3VertexAugmentedEquivDihedral :
    Augmented (Equiv.Perm (Fin 3)) PermFin3Vertex permFin3VertexAug ≃◃ Quandle.Dihedral 3 :=
  { (Augmented.equiv (Equiv.Perm (Fin 3)) PermFin3Vertex permFin3VertexAug).trans
      (PermFin3Vertex.equiv.trans
        ((ZMod.finEquiv 3).symm.toEquiv.trans (Quandle.Dihedral.equivZMod 3).symm)) with
    map_act' := by
      rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩; ext
      simp only [Augmented.act_eq, augRightAct_def, permFin3VertexAug_apply,
        PermFin3Vertex.op_smul_ofVal, Quandle.Dihedral.toZMod_act]
      change ((ZMod.finEquiv 3).symm ((Equiv.swap (i + 1) (i + 2))⁻¹ j) : ZMod 3) =
        2 * (ZMod.finEquiv 3).symm i - (ZMod.finEquiv 3).symm j
      revert i j; decide }

/-- Negative witness on `Equiv.Perm (Fin 3)`: constant map to `Equiv.swap 0 1` fails
`Rack.IsAugmentedMap`. -/
theorem not_isAugmentedMap_const_swap_perm_fin3 :
    ¬ IsAugmentedMap (Equiv.Perm (Fin 3))
        (fun _ : InnerConj (Equiv.Perm (Fin 3)) ↦ Equiv.swap (0 : Fin 3) 1) := by
  rw [isAugmentedMap_const_iff_mem_center, Subgroup.mem_center_iff]
  intro h; exact absurd (h (Equiv.swap 1 2)) (by decide)

/-- Negative witness on `Equiv.Perm (Fin 3)`: `x ↦ Equiv.swap 0 1 * x.val` fails
`Rack.IsAugmentedMap` and its induced `augRightAct` fails right self-distributivity. -/
theorem not_isAugmentedMap_leftMul_swap_perm_fin3 :
    let ν : InnerConj (Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3) :=
      fun x ↦ Equiv.swap 0 1 * x.val
    ¬ IsAugmentedMap (Equiv.Perm (Fin 3)) ν ∧
      ∃ x y z : InnerConj (Equiv.Perm (Fin 3)),
        augRightAct ν (augRightAct ν x y) z ≠
          augRightAct ν (augRightAct ν x z) (augRightAct ν y z) := by
  dsimp only
  refine ⟨fun h ↦ ?_, ⟨.ofVal (Equiv.swap 0 1), .ofVal 1, .ofVal (Equiv.swap 1 2), ?_⟩⟩
  · have hbad := h.map_op_smul (.ofVal 1) (Equiv.swap 1 2)
    simp only [InnerConj.op_smul_ofVal] at hbad; exact absurd hbad (by decide)
  · simp only [augRightAct_def, InnerConj.op_smul_ofVal, ne_eq, InnerConj.ext_iff]; decide

/-- Benchmark theorem on `Equiv.Perm (Fin 3)`: non-abelian positive witness with non-trivial rack
action alongside a bijective negative witness failing `IsAugmentedMap`. -/
theorem exists_perm_fin3_isAugmentedMap_and_not :
    (∃ (ν : InnerConj (Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3))
        (hν : IsAugmentedMap (Equiv.Perm (Fin 3)) ν),
      ∃ x y : Augmented (Equiv.Perm (Fin 3)) (InnerConj (Equiv.Perm (Fin 3))) ν,
        @Shelf.act _ (@Rack.toShelf _ (@Augmented.instRack _ _ _ _ ν hν)) x y ≠ y) ∧
    (∃ ν : InnerConj (Equiv.Perm (Fin 3)) → Equiv.Perm (Fin 3),
      Function.Bijective ν ∧ ¬ IsAugmentedMap (Equiv.Perm (Fin 3)) ν) := by
  refine ⟨⟨InnerConj.val, inferInstance, .ofVal (.ofVal (Equiv.swap 0 1)),
    .ofVal (.ofVal (Equiv.swap 1 2)), ?_⟩,
    ⟨fun x ↦ Equiv.swap 0 1 * x.val, ?_, not_isAugmentedMap_leftMul_swap_perm_fin3.1⟩⟩
  · simp only [Augmented.act_eq, augRightAct_def, InnerConj.op_smul_ofVal, ne_eq,
      Augmented.ext_iff, InnerConj.ext_iff]; decide
  · exact ((InnerConj.equiv (Equiv.Perm (Fin 3))).trans
      (Equiv.mulLeft (Equiv.swap (0 : Fin 3) 1))).bijective

end Rack

end
