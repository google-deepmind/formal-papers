module

public import PaperLib.Algebra.Quandle.Basic
public import Mathlib.Algebra.Module.Equiv.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel

/-!
# Core, $n$-Fold Conjugation, Alexander, and Homogeneous Coset Quandles

Quandle constructions from groups, left modules over arbitrary associative unital rings with a
distinguished unit, and group automorphisms fixing a subgroup pointwise, culminating in Joyce's
homogeneous representation theorem.

## Main declarations
- `Quandle.Core`, `Quandle.Core.equiv`, `Quandle.Core.instQuandle`, `Quandle.Core.map`,
  `Quandle.Core.mapEquiv`, `Rack.isInvolutory_core`, `Rack.isAbelian_core_iff`,
  `Rack.isAbelian_core_of_commGroup`, `Rack.exists_group_isAbelian_core_not_comm`,
  `Quandle.AddCore`, `Quandle.AddCore.equiv`, `Quandle.AddCore.instQuandle`,
  `Quandle.AddCore.map`, `Quandle.AddCore.mapEquiv`, `Rack.isInvolutory_addCore`,
  `Rack.isAbelian_addCore`, `Quandle.addCoreZModEquivDihedral`: Takasaki--Joyce core quandles.
- `Quandle.ConjN`, `Quandle.ConjN.equiv`, `Quandle.ConjN.instQuandle`, `Quandle.ConjN.map`,
  `Quandle.ConjN.mapEquiv`, `Quandle.conjNZeroEquivTrivial`, `Quandle.conjNOneEquivConj`: $n$-fold
  conjugation quandles for `n : ℤ` and specializations at `n = 0` and `n = 1`.
- `Quandle.Alexander`, `Quandle.Alexander.equiv`, `Quandle.Alexander.instQuandle`,
  `Quandle.Alexander.map`, `Quandle.Alexander.mapEquiv`, `Rack.isAbelian_alexander`,
  `Rack.isFaithful_alexander_iff`, `Rack.isFaithful_alexander_iff_ker_eq_bot`,
  `Rack.isConnected_alexander_iff`, `Quandle.alexanderZModNegOneEquivDihedral`: Alexander quandles
  over arbitrary associative unital rings `R`, mediality, faithfulness, and connectedness.
- `Quandle.IsJoycePair`, `Quandle.JoyceCoset`, `Quandle.JoyceCoset.mk`,
  `Quandle.JoyceCoset.equivQuotient`, `Quandle.JoyceCoset.instQuandle`,
  `Quandle.JoyceCoset.leftMulAut`, `Rack.isHomogeneous_joyceCoset`, `Quandle.joyceConjAut`,
  `Quandle.instIsJoycePairStabilizer`, `Quandle.joyceOrbitHom`, `Quandle.joyceCosetEquiv`,
  `Quandle.joyceConjAutTop`, `Quandle.joyceCosetTopEquiv`, `Quandle.joyceConjAutInner`,
  `Quandle.joyceCosetInnerEquiv`: Joyce's coset quandles and representation theorem.

## References

* E. Markhinina, T. Nasybullov, *Verbal quandles with one parameter*, arXiv:2204.11308 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quandles

/-! ### Takasaki--Joyce Core Quandles (`Core` and `AddCore`) -/

namespace Quandle
/-- Type wrapper equipping a group `G` with the core quandle `x ◃ y = x * y⁻¹ * x`. -/
@[ext] structure Core (G : Type*) where
  /-- Wraps an element of `G` into `Quandle.Core G`. -/
  ofVal ::
  /-- Extracts the underlying element of `G`. -/
  val : G

namespace Core
section Carrier
variable {G : Type*}
/-- Extracting `.val` after `Quandle.Core.ofVal` recovers `g`. -/
@[simp] theorem val_ofVal (g : G) : (ofVal g).val = g := rfl

/-- Wrapping `x.val` via `Quandle.Core.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : Core G) : ofVal x.val = x := rfl

variable (G) in
/-- Canonical bijection between `Quandle.Core G` and `G`. -/
def equiv : Core G ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.Core.equiv G`. -/
@[simp, grind =] theorem equiv_apply (x : Core G) : equiv G x = x.val := rfl

/-- Evaluation of `(Quandle.Core.equiv G).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofVal g := rfl

/-- `Quandle.Core G` is nonempty whenever `G` is nonempty. -/
instance instNonempty [h : Nonempty G] : Nonempty (Core G) := h.map ofVal

/-- `Quandle.Core G` is inhabited by `ofVal 1` whenever `G` has `1`. -/
instance instInhabited [One G] : Inhabited (Core G) := ⟨ofVal 1⟩

/-- `Quandle.Core G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (Core G) := (equiv G).symm.injective.nontrivial

/-- `Quandle.Core G` is finite whenever `G` is finite. -/
instance instFinite [Finite G] : Finite (Core G) := Finite.of_equiv G (equiv G).symm

/-- `Quandle.Core G` carries a canonical `Fintype` structure whenever `G` does. -/
instance instFintype [Fintype G] : Fintype (Core G) := Fintype.ofEquiv G (equiv G).symm
end Carrier
section Group
variable {G H K : Type*} [Group G] [Group H] [Group K]
/-- Takasaki--Joyce core quandle structure on `Quandle.Core G` (`x ◃ y = x * y⁻¹ * x`). -/
instance instQuandle : Quandle (Core G) where
  act x y := ofVal (x.val * y.val⁻¹ * x.val); invAct x y := ofVal (x.val * y.val⁻¹ * x.val)
  self_distrib := Core.ext (by dsimp; group)
  left_inv _ _ := Core.ext (by dsimp; group); right_inv _ _ := Core.ext (by dsimp; group)
  fix := Core.ext (by dsimp; group)

/-- Forward quandle operation on `Quandle.Core G`: `x * y⁻¹ * x`. -/
@[simp, grind =] theorem act_eq (x y : Core G) : x ◃ y = ofVal (x.val * y.val⁻¹ * x.val) := rfl

/-- Inverse quandle operation on `Quandle.Core G`: `x * y⁻¹ * x`. -/
@[simp, grind =] theorem invAct_eq (x y : Core G) : x ◃⁻¹ y = ofVal (x.val * y.val⁻¹ * x.val) := rfl

/-- Functorial action of `Quandle.Core` on group homomorphisms `f : G →* H`. -/
def map (f : G →* H) : Core G →◃ Core H := ⟨fun x ↦ ofVal (f x.val), by intro x y; ext; simp⟩

/-- Evaluation of `Quandle.Core.map f`. -/
@[simp, grind =] theorem map_apply (f : G →* H) (x : Core G) : map f x = ofVal (f x.val) := rfl

/-- `Quandle.Core.map` sends `MonoidHom.id G` to `ShelfHom.id (Core G)`. -/
@[simp] theorem map_id : map (MonoidHom.id G) = ShelfHom.id (Core G) := by ext x; rfl

/-- Composition law for `Quandle.Core.map`. -/
theorem map_comp (g : H →* K) (f : G →* H) : map (g.comp f) = (map g).comp (map f) := by ext x; rfl

/-- Every group isomorphism `e : G ≃* H` induces a quandle isomorphism `Core G ≃◃ Core H`. -/
def mapEquiv (e : G ≃* H) : Core G ≃◃ Core H :=
  { (equiv G).trans (e.toEquiv.trans (equiv H).symm) with map_act' := by intro x y; ext; simp }

/-- Evaluation of `Quandle.Core.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_apply (e : G ≃* H) (x : Core G) :
    mapEquiv e x = ofVal (e x.val) := rfl

/-- Evaluation of `(Quandle.Core.mapEquiv e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : G ≃* H) (y : Core H) :
    (mapEquiv e).symm y = ofVal (e.symm y.val) := rfl

/-- `Quandle.Core.mapEquiv` preserves `MulEquiv.refl G`. -/
@[simp] theorem mapEquiv_refl : mapEquiv (MulEquiv.refl G) = ShelfEquiv.refl (Core G) := by
  ext x; rfl

/-- Composition law for `Quandle.Core.mapEquiv`. -/
theorem mapEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by ext x; rfl
end Group
end Core
/-- Type wrapper equipping an additive group `A` with the core quandle `x ◃ y = x - y + x`. -/
@[ext] structure AddCore (A : Type*) where
  /-- Wraps an element of `A` into `Quandle.AddCore A`. -/
  ofVal ::
  /-- Extracts the underlying element of `A`. -/
  val : A

namespace AddCore
section Carrier
variable {A : Type*}
/-- Extracting `.val` after `Quandle.AddCore.ofVal` recovers `a`. -/
@[simp] theorem val_ofVal (a : A) : (ofVal a).val = a := rfl

/-- Wrapping `x.val` via `Quandle.AddCore.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : AddCore A) : ofVal x.val = x := rfl

variable (A) in
/-- Canonical bijection between `Quandle.AddCore A` and `A`. -/
def equiv : AddCore A ≃ A := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.AddCore.equiv A`. -/
@[simp, grind =] theorem equiv_apply (x : AddCore A) : equiv A x = x.val := rfl

/-- Evaluation of `(Quandle.AddCore.equiv A).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (a : A) : (equiv A).symm a = ofVal a := rfl

/-- `Quandle.AddCore A` is nonempty whenever `A` is nonempty. -/
instance instNonempty [h : Nonempty A] : Nonempty (AddCore A) := h.map ofVal

/-- `Quandle.AddCore A` is inhabited by `ofVal 0` whenever `A` has `0`. -/
instance instInhabited [Zero A] : Inhabited (AddCore A) := ⟨ofVal 0⟩

/-- `Quandle.AddCore A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivial [Nontrivial A] : Nontrivial (AddCore A) :=
  (equiv A).symm.injective.nontrivial

/-- `Quandle.AddCore A` is finite whenever `A` is finite. -/
instance instFinite [Finite A] : Finite (AddCore A) := Finite.of_equiv A (equiv A).symm

/-- `Quandle.AddCore A` carries a canonical `Fintype` structure whenever `A` does. -/
instance instFintype [Fintype A] : Fintype (AddCore A) := Fintype.ofEquiv A (equiv A).symm
end Carrier
section AddGroup
variable {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
/-- Additive Takasaki--Joyce core quandle structure on `Quandle.AddCore A` (`x ◃ y = x - y + x`). -/
instance instQuandle : Quandle (AddCore A) where
  act x y := ofVal (x.val - y.val + x.val); invAct x y := ofVal (x.val - y.val + x.val)
  self_distrib := AddCore.ext <| by
    dsimp; simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_neg_cancel_left,
      neg_add_cancel_left]
  left_inv _ _ := AddCore.ext (by dsimp; simp [sub_eq_add_neg, add_assoc])
  right_inv _ _ := AddCore.ext (by dsimp; simp [sub_eq_add_neg, add_assoc])
  fix := AddCore.ext (by simp [sub_self])

/-- Forward quandle operation on `Quandle.AddCore A`: `x - y + x`. -/
@[simp, grind =] theorem act_eq (x y : AddCore A) : x ◃ y = ofVal (x.val - y.val + x.val) := rfl

/-- Inverse quandle operation on `Quandle.AddCore A`: `x - y + x`. -/
@[simp, grind =] theorem invAct_eq (x y : AddCore A) : x ◃⁻¹ y = ofVal (x.val - y.val + x.val) :=
  rfl

/-- Functorial action of `Quandle.AddCore` on additive group homomorphisms `f : A →+ B`. -/
def map (f : A →+ B) : AddCore A →◃ AddCore B := ⟨fun x ↦ ofVal (f x.val), by intro x y; ext; simp⟩

/-- Evaluation of `Quandle.AddCore.map f`. -/
@[simp, grind =] theorem map_apply (f : A →+ B) (x : AddCore A) : map f x = ofVal (f x.val) := rfl

/-- `Quandle.AddCore.map` sends `AddMonoidHom.id A` to `ShelfHom.id (AddCore A)`. -/
@[simp] theorem map_id : map (AddMonoidHom.id A) = ShelfHom.id (AddCore A) := by ext x; rfl

/-- Composition law for `Quandle.AddCore.map`. -/
theorem map_comp (g : B →+ C) (f : A →+ B) : map (g.comp f) = (map g).comp (map f) := by ext x; rfl

/-- Every additive group isomorphism `e : A ≃+ B` induces `AddCore A ≃◃ AddCore B`. -/
def mapEquiv (e : A ≃+ B) : AddCore A ≃◃ AddCore B :=
  { (equiv A).trans (e.toEquiv.trans (equiv B).symm) with map_act' := by intro x y; ext; simp }

/-- Evaluation of `Quandle.AddCore.mapEquiv e`. -/
@[simp, grind =] theorem mapEquiv_apply (e : A ≃+ B) (x : AddCore A) :
    mapEquiv e x = ofVal (e x.val) := rfl

/-- Evaluation of `(Quandle.AddCore.mapEquiv e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : A ≃+ B) (y : AddCore B) :
    (mapEquiv e).symm y = ofVal (e.symm y.val) := rfl

/-- `Quandle.AddCore.mapEquiv` preserves `AddEquiv.refl A`. -/
@[simp] theorem mapEquiv_refl : mapEquiv (AddEquiv.refl A) = ShelfEquiv.refl (AddCore A) := by
  ext x; rfl

/-- Composition law for `Quandle.AddCore.mapEquiv`. -/
theorem mapEquiv_trans (e₁ : A ≃+ B) (e₂ : B ≃+ C) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by ext x; rfl
end AddGroup
section AddCommGroup
variable {A : Type*} [AddCommGroup A]
/-- Over an additive abelian group `A`, the additive core quandle operation equals `2 • x - y`. -/
theorem act_eq_two_nsmul_sub (x y : AddCore A) : x ◃ y = ofVal (2 • x.val - y.val) := by
  ext; simp only [act_eq, val_ofVal]; abel

/-- Over an additive abelian group `A`, the inverse additive core operation equals `2 • x - y`. -/
theorem invAct_eq_two_nsmul_sub (x y : AddCore A) : x ◃⁻¹ y = ofVal (2 • x.val - y.val) := by
  ext; simp only [invAct_eq, val_ofVal]; abel
end AddCommGroup
end AddCore
/-- Canonical quandle isomorphism `AddCore (ZMod n) ≃◃ Dihedral n` for every `n : ℕ`. -/
def addCoreZModEquivDihedral (n : ℕ) : AddCore (ZMod n) ≃◃ Dihedral n :=
  { (AddCore.equiv (ZMod n)).trans (Dihedral.equivZMod n).symm with
    map_act' := by intro x y; ext; dsimp; ring }

/-- Evaluation of `Quandle.addCoreZModEquivDihedral n`. -/
@[simp, grind =] theorem addCoreZModEquivDihedral_apply (n : ℕ) (x : AddCore (ZMod n)) :
    addCoreZModEquivDihedral n x = Dihedral.ofZMod x.val := rfl

/-- Evaluation of `(Quandle.addCoreZModEquivDihedral n).symm`. -/
@[simp, grind =] theorem addCoreZModEquivDihedral_symm_apply (n : ℕ) (y : Dihedral n) :
    (addCoreZModEquivDihedral n).symm y = AddCore.ofVal (Dihedral.toZMod y) := rfl
end Quandle
namespace Rack
/-- For every group `G`, the core quandle `Quandle.Core G` is involutory (a kei). -/
theorem isInvolutory_core {G : Type*} [Group G] : Rack.IsInvolutory (Quandle.Core G) := by
  rw [Rack.isInvolutory_iff]; intro x y; ext
  simp only [Quandle.Core.act_eq, Quandle.Core.val_ofVal]; group

/-- `Quandle.Core G` is medial (`Rack.IsAbelian`) iff
`x * y⁻¹ * x * z⁻¹ * w * z⁻¹ * x * y⁻¹ * x = x * z⁻¹ * x * y⁻¹ * w * y⁻¹ * x * z⁻¹ * x` holds for
all `x y z w : G`. -/
theorem isAbelian_core_iff {G : Type*} [Group G] :
    Rack.IsAbelian (Quandle.Core G) ↔
      ∀ x y z w : G,
        x * y⁻¹ * x * z⁻¹ * w * z⁻¹ * x * y⁻¹ * x =
          x * z⁻¹ * x * y⁻¹ * w * y⁻¹ * x * z⁻¹ * x := by
  rw [Rack.isAbelian_iff]
  have expand (a b c d : G) :
      ((Quandle.Core.ofVal a ◃ Quandle.Core.ofVal b) ◃
        (Quandle.Core.ofVal c ◃ Quandle.Core.ofVal d)).val =
        a * b⁻¹ * a * c⁻¹ * d * c⁻¹ * a * b⁻¹ * a := by
    simp only [Quandle.Core.act_eq, Quandle.Core.val_ofVal]; group
  refine ⟨fun h x y z w ↦ ?_, fun h x y z w ↦ ?_⟩
  · simpa only [expand] using congrArg Quandle.Core.val
      (h (.ofVal x) (.ofVal y) (.ofVal z) (.ofVal w))
  · ext; simpa only [Quandle.Core.ofVal_val, expand] using h x.val y.val z.val w.val

/-- For every commutative group `G`, the core quandle `Quandle.Core G` is medial. -/
theorem isAbelian_core_of_commGroup {G : Type*} [CommGroup G] :
    Rack.IsAbelian (Quandle.Core G) := by
  rw [isAbelian_core_iff]; intro x y z w
  calc x * y⁻¹ * x * z⁻¹ * w * z⁻¹ * x * y⁻¹ * x =
        (x * x * x * x) * (y⁻¹ * y⁻¹) * (z⁻¹ * z⁻¹) * w := by
        simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = x * z⁻¹ * x * y⁻¹ * w * y⁻¹ * x * z⁻¹ * x := by
        simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma core_medial_of_sq_comm_of_pow_four {G : Type*} [Group G]
    (hcomm : ∀ g h : G, g ^ 2 * h = h * g ^ 2) (hpow4 : ∀ g : G, g ^ 4 = 1) (x y z w : G) :
    x * y⁻¹ * x * z⁻¹ * w * z⁻¹ * x * y⁻¹ * x =
      x * z⁻¹ * x * y⁻¹ * w * y⁻¹ * x * z⁻¹ * x := by
  have hsq_inv (g : G) : (g ^ 2)⁻¹ = g ^ 2 := by
    refine mul_left_cancel (a := g ^ 2) ?_; rw [mul_inv_cancel, ← pow_add, hpow4]
  have hflip (c d : G) : (c⁻¹ * d) ^ 2 = (c * d⁻¹) ^ 2 := by
    calc (c⁻¹ * d) ^ 2 = ((d⁻¹ * c)⁻¹) ^ 2 := by congr 1; group
      _ = (d⁻¹ * c) ^ 2 := (inv_pow (d⁻¹ * c) 2).trans (hsq_inv _)
      _ = d * (d⁻¹ * c) ^ 2 * d⁻¹ := by rw [← hcomm (d⁻¹ * c) d]; group
      _ = (c * d⁻¹) ^ 2 := by simp only [sq]; group
  have hkey (a b c d : G) :
      a * b⁻¹ * a * c⁻¹ * d * c⁻¹ * a * b⁻¹ * a = (c * d⁻¹) ^ 2 * ((b * d⁻¹) ^ 2 * d) := by
    have h1 : a * b⁻¹ * a = (a * b⁻¹) ^ 2 * b := by simp only [sq]; group
    have h2 : c⁻¹ * d * c⁻¹ = (c * d⁻¹) ^ 2 * d⁻¹ := by rw [← hflip]; simp only [sq]; group
    rw [show a * b⁻¹ * a * c⁻¹ * d * c⁻¹ * a * b⁻¹ * a =
      (a * b⁻¹ * a) * ((c⁻¹ * d * c⁻¹) * (a * b⁻¹ * a)) by group, h1, h2]
    calc (a * b⁻¹) ^ 2 * b * ((c * d⁻¹) ^ 2 * d⁻¹ * ((a * b⁻¹) ^ 2 * b)) =
          (a * b⁻¹) ^ 2 * (b * ((c * d⁻¹) ^ 2 * (d⁻¹ * ((a * b⁻¹) ^ 2 * b)))) := by group
      _ = ((a * b⁻¹) ^ 2 * (a * b⁻¹) ^ 2) * (b * ((c * d⁻¹) ^ 2 * (d⁻¹ * b))) := by
          rw [← mul_assoc d⁻¹, ← hcomm (a * b⁻¹) d⁻¹, mul_assoc, ← mul_assoc ((c * d⁻¹) ^ 2),
            ← hcomm (a * b⁻¹), mul_assoc, ← mul_assoc b, ← hcomm (a * b⁻¹) b]; group
      _ = (c * d⁻¹) ^ 2 * (b * d⁻¹ * b) := by
          rw [← pow_add, hpow4, one_mul, ← mul_assoc b, ← hcomm (c * d⁻¹) b]; group
      _ = (c * d⁻¹) ^ 2 * ((b * d⁻¹) ^ 2 * d) := by simp only [sq]; group
  rw [hkey x y z w, hkey x z y w, ← mul_assoc, ← mul_assoc, hcomm (z * w⁻¹) ((y * w⁻¹) ^ 2)]

private def d4Subgroup : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {p | ∀ i : Fin 4, p (i + 2) = p i + 2}
  mul_mem' {p q} hp hq i := by change p (q (i + 2)) = p (q i) + 2; rw [hq i, hp (q i)]
  one_mem' _ := rfl
  inv_mem' {p} hp i := p.injective <| by
    change p (p.symm (i + 2)) = p (p.symm i + 2)
    rw [hp (p.symm i), p.apply_symm_apply, p.apply_symm_apply]

private lemma d4_sq_cases (p : Equiv.Perm (Fin 4)) :
    (∀ i : Fin 4, p (i + 2) = p i + 2) →
      (∀ i : Fin 4, (p * p) i = i) ∨ (∀ i : Fin 4, (p * p) i = i + 2) := by revert p; decide

/-- There exists a non-abelian group `G` (`D₄ ≤ Equiv.Perm (Fin 4)`) whose core quandle
`Quandle.Core G` is medial (`Rack.IsAbelian`), witnessing that `Rack.isAbelian_core_of_commGroup`
is not reversible and that `(z * w⁻¹ * z)⁻¹` in `Rack.isAbelian_core_iff` cannot be replaced by
`w⁻¹ * z`. -/
theorem exists_group_isAbelian_core_not_comm :
    ∃ (G : Type) (inst : Group G),
      @Rack.IsAbelian (Quandle.Core G) (@Quandle.toRack _ (@Quandle.Core.instQuandle G inst)) ∧
        (∃ a b : G, a * b ≠ b * a) ∧
        ¬ ∀ x y z w : G,
          x * y⁻¹ * x * w⁻¹ * z * x * y⁻¹ * x = x * z⁻¹ * x * w⁻¹ * y * x * z⁻¹ * x := by
  refine ⟨d4Subgroup, inferInstance, ?_,
    ⟨⟨Equiv.swap 0 2, show ∀ i : Fin 4, _ = _ + 2 by decide⟩,
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, show ∀ i : Fin 4, _ = _ + 2 by decide⟩,
      fun h ↦ absurd (congrArg Subtype.val h) (by decide)⟩,
    fun h ↦ absurd (congrArg Subtype.val (h 1
      ⟨Equiv.swap 0 2 * (Equiv.swap 0 1 * Equiv.swap 2 3), show ∀ i : Fin 4, _ = _ + 2 by decide⟩
      ⟨Equiv.swap 0 2, show ∀ i : Fin 4, _ = _ + 2 by decide⟩ 1)) (by decide)⟩
  rw [isAbelian_core_iff]
  refine core_medial_of_sq_comm_of_pow_four (fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ Subtype.ext <| Equiv.ext
    fun i ↦ ?_) (fun ⟨p, hp⟩ ↦ Subtype.ext <| Equiv.ext fun i ↦ ?_)
  · rcases d4_sq_cases p hp with h1 | h2
    · change (p * p) (q i) = q ((p * p) i); rw [h1, h1]
    · change (p * p) (q i) = q ((p * p) i); rw [h2, h2, hq i]
  · rcases d4_sq_cases p hp with h1 | h2
    · change (p * p) ((p * p) i) = i; rw [h1, h1]
    · change (p * p) ((p * p) i) = i; rw [h2, h2, add_assoc]
      exact (congrArg (i + ·) (by decide : (2 : Fin 4) + 2 = 0)).trans (add_zero i)

/-- The core quandle `Quandle.Core (Equiv.Perm (Fin 3))` is not medial (`Rack.IsAbelian`). -/
theorem not_isAbelian_core_perm_fin3 : ¬ Rack.IsAbelian (Quandle.Core (Equiv.Perm (Fin 3))) := by
  rw [isAbelian_core_iff]; intro h
  exact absurd (h 1 (Equiv.swap 1 2) (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

/-- For every additive group `A`, `Quandle.AddCore A` is involutory (a kei). -/
theorem isInvolutory_addCore {A : Type*} [AddGroup A] : Rack.IsInvolutory (Quandle.AddCore A) := by
  rw [Rack.isInvolutory_iff]; intro x y; exact Rack.right_inv x y

/-- For every additive abelian group `A`, `Quandle.AddCore A` is medial (`Rack.IsAbelian`). -/
theorem isAbelian_addCore {A : Type*} [AddCommGroup A] : Rack.IsAbelian (Quandle.AddCore A) := by
  rw [Rack.isAbelian_iff]; intro x y z w; ext
  simp only [Quandle.AddCore.act_eq, Quandle.AddCore.val_ofVal]; abel
end Rack
/-! ### $n$-Fold Conjugation Quandles (`ConjN`) -/

namespace Quandle
/-- Type wrapper equipping a group `G` with the $n$-fold conjugation quandle (`n : ℤ`). -/
@[ext] structure ConjN (n : ℤ) (G : Type*) where
  /-- Wraps an element of `G` into `Quandle.ConjN n G`. -/
  ofVal ::
  /-- Extracts the underlying element of `G`. -/
  val : G

namespace ConjN
section Carrier
variable {n : ℤ} {G : Type*}
/-- Extracting `.val` after `Quandle.ConjN.ofVal` recovers `g`. -/
@[simp] theorem val_ofVal (g : G) : (ofVal g : ConjN n G).val = g := rfl

/-- Wrapping `x.val` via `Quandle.ConjN.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val (x : ConjN n G) : ofVal x.val = x := rfl

variable (n G) in
/-- Canonical bijection between `Quandle.ConjN n G` and `G`. -/
def equiv : ConjN n G ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.ConjN.equiv n G`. -/
@[simp, grind =] theorem equiv_apply (x : ConjN n G) : equiv n G x = x.val := rfl

/-- Evaluation of `(Quandle.ConjN.equiv n G).symm`. -/
@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv n G).symm g = ofVal g := rfl

/-- `Quandle.ConjN n G` is nonempty whenever `G` is nonempty. -/
instance instNonempty [h : Nonempty G] : Nonempty (ConjN n G) := h.map ofVal

/-- `Quandle.ConjN n G` is inhabited by `ofVal 1` whenever `G` has `1`. -/
instance instInhabited [One G] : Inhabited (ConjN n G) := ⟨ofVal 1⟩

/-- `Quandle.ConjN n G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (ConjN n G) :=
  (equiv n G).symm.injective.nontrivial

/-- `Quandle.ConjN n G` is finite whenever `G` is finite. -/
instance instFinite [Finite G] : Finite (ConjN n G) := Finite.of_equiv G (equiv n G).symm

/-- `Quandle.ConjN n G` carries a canonical `Fintype` structure whenever `G` does. -/
instance instFintype [Fintype G] : Fintype (ConjN n G) := Fintype.ofEquiv G (equiv n G).symm
end Carrier
section Group
variable (n : ℤ) {G H K : Type*} [Group G] [Group H] [Group K]
/-- $n$-fold conjugation quandle structure on `Quandle.ConjN n G` (`x ^ n * y * x ^ (-n)`). -/
instance instQuandle : Quandle (ConjN n G) where
  act x y := ofVal (x.val ^ n * y.val * x.val ^ (-n))
  invAct x y := ofVal (x.val ^ (-n) * y.val * x.val ^ n)
  self_distrib := ConjN.ext (by dsimp; simp only [zpow_neg, conj_zpow]; group)
  left_inv _ _ := ConjN.ext (by dsimp; group); right_inv _ _ := ConjN.ext (by dsimp; group)
  fix := ConjN.ext (by dsimp; group)

/-- Forward quandle operation on `Quandle.ConjN n G`: `x ^ n * y * x ^ (-n)`. -/
@[simp, grind =] theorem act_eq {n : ℤ} (x y : ConjN n G) :
    x ◃ y = ofVal (x.val ^ n * y.val * x.val ^ (-n)) := rfl

/-- Inverse quandle operation on `Quandle.ConjN n G`: `x ^ (-n) * y * x ^ n`. -/
@[simp, grind =] theorem invAct_eq {n : ℤ} (x y : ConjN n G) :
    x ◃⁻¹ y = ofVal (x.val ^ (-n) * y.val * x.val ^ n) := rfl

/-- Functorial action of `Quandle.ConjN n` on group homomorphisms `f : G →* H`. -/
def map (f : G →* H) : ConjN n G →◃ ConjN n H := ⟨fun x ↦ ofVal (f x.val), by intro x y; ext; simp⟩

/-- Evaluation of `Quandle.ConjN.map n f`. -/
@[simp, grind =] theorem map_apply (f : G →* H) (x : ConjN n G) : map n f x = ofVal (f x.val) := rfl

/-- `Quandle.ConjN.map n` sends `MonoidHom.id G` to `ShelfHom.id (ConjN n G)`. -/
@[simp] theorem map_id : map n (MonoidHom.id G) = ShelfHom.id (ConjN n G) := by ext x; rfl

/-- Composition law for `Quandle.ConjN.map`. -/
theorem map_comp (g : H →* K) (f : G →* H) : map n (g.comp f) = (map n g).comp (map n f) := by
  ext x; rfl

/-- Every group isomorphism `e : G ≃* H` induces `ConjN n G ≃◃ ConjN n H`. -/
def mapEquiv (e : G ≃* H) : ConjN n G ≃◃ ConjN n H :=
  { (equiv n G).trans (e.toEquiv.trans (equiv n H).symm) with map_act' := by intro x y; ext; simp }

/-- Evaluation of `Quandle.ConjN.mapEquiv n e`. -/
@[simp, grind =] theorem mapEquiv_apply (e : G ≃* H) (x : ConjN n G) :
    mapEquiv n e x = ofVal (e x.val) := rfl

/-- Evaluation of `(Quandle.ConjN.mapEquiv n e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (e : G ≃* H) (y : ConjN n H) :
    (mapEquiv n e).symm y = ofVal (e.symm y.val) := rfl

/-- `Quandle.ConjN.mapEquiv n` preserves `MulEquiv.refl G`. -/
@[simp] theorem mapEquiv_refl : mapEquiv n (MulEquiv.refl G) = ShelfEquiv.refl (ConjN n G) := by
  ext x; rfl

/-- Composition law for `Quandle.ConjN.mapEquiv`. -/
theorem mapEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    mapEquiv n (e₁.trans e₂) = (mapEquiv n e₁).trans (mapEquiv n e₂) := by ext x; rfl
end Group
end ConjN
/-- Canonical quandle isomorphism `ConjN 0 G ≃◃ Shelf.Trivial G` at `n = 0`. -/
def conjNZeroEquivTrivial (G : Type*) [Group G] : ConjN 0 G ≃◃ Shelf.Trivial G :=
  { (ConjN.equiv 0 G).trans (Shelf.Trivial.equiv G).symm with map_act' := by intro x y; ext; simp }

/-- Evaluation of `Quandle.conjNZeroEquivTrivial G`. -/
@[simp, grind =] theorem conjNZeroEquivTrivial_apply {G : Type*} [Group G] (x : ConjN 0 G) :
    conjNZeroEquivTrivial G x = Shelf.Trivial.ofVal x.val := rfl

/-- Evaluation of `(Quandle.conjNZeroEquivTrivial G).symm`. -/
@[simp, grind =] theorem conjNZeroEquivTrivial_symm_apply {G : Type*} [Group G]
    (y : Shelf.Trivial G) : (conjNZeroEquivTrivial G).symm y = ConjN.ofVal y.val := rfl

/-- Canonical quandle isomorphism `ConjN 1 G ≃◃ Conj G` recovering conjugation at `n = 1`. -/
def conjNOneEquivConj (G : Type*) [Group G] : ConjN 1 G ≃◃ Conj G :=
  { ConjN.equiv 1 G with map_act' := by intro x y; simp }

/-- Evaluation of `Quandle.conjNOneEquivConj G`. -/
@[simp, grind =] theorem conjNOneEquivConj_apply {G : Type*} [Group G] (x : ConjN 1 G) :
    conjNOneEquivConj G x = (x.val : Conj G) := rfl

/-- Evaluation of `(Quandle.conjNOneEquivConj G).symm`. -/
@[simp, grind =] theorem conjNOneEquivConj_symm_apply {G : Type*} [Group G] (y : Conj G) :
    (conjNOneEquivConj G).symm y = ConjN.ofVal (y : G) := rfl

/-! ### Alexander / Affine Quandles over Arbitrary Unital Rings (`Alexander`) -/
/-- Type wrapper equipping a left `R`-module `M` over an associative unital ring `R` and a unit
`t : Rˣ` with the Alexander (affine) quandle `x ◃ y = t • y + (1 - t) • x`. -/
@[ext]
structure Alexander (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M] (t : Rˣ) where
  /-- Wraps an element of `M` into `Quandle.Alexander R M t`. -/
  ofVal ::
  /-- Extracts the underlying element of `M`. -/
  val : M

namespace Alexander
section Module
variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
/-- Extracting `.val` after `Quandle.Alexander.ofVal` recovers `m`. -/
@[simp] theorem val_ofVal {t : Rˣ} (m : M) : (ofVal m : Alexander R M t).val = m := rfl

/-- Wrapping `x.val` via `Quandle.Alexander.ofVal` recovers `x`. -/
@[simp] theorem ofVal_val {t : Rˣ} (x : Alexander R M t) : ofVal x.val = x := rfl

variable (R M) in
/-- Canonical bijection between `Quandle.Alexander R M t` and `M`. -/
def equiv (t : Rˣ) : Alexander R M t ≃ M := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.Alexander.equiv R M t`. -/
@[simp, grind =] theorem equiv_apply {t : Rˣ} (x : Alexander R M t) : equiv R M t x = x.val := rfl

/-- Evaluation of `(Quandle.Alexander.equiv R M t).symm`. -/
@[simp, grind =] theorem equiv_symm_apply {t : Rˣ} (m : M) : (equiv R M t).symm m = ofVal m := rfl

/-- `Quandle.Alexander R M t` is always nonempty (`ofVal 0`). -/
instance instNonempty (t : Rˣ) : Nonempty (Alexander R M t) := ⟨ofVal 0⟩

/-- `Quandle.Alexander R M t` is inhabited by `ofVal 0`. -/
instance instInhabited (t : Rˣ) : Inhabited (Alexander R M t) := ⟨ofVal 0⟩

/-- `Quandle.Alexander R M t` is nontrivial whenever `M` is nontrivial. -/
instance instNontrivial (t : Rˣ) [Nontrivial M] : Nontrivial (Alexander R M t) :=
  (equiv R M t).symm.injective.nontrivial

/-- `Quandle.Alexander R M t` is finite whenever `M` is finite. -/
instance instFinite (t : Rˣ) [Finite M] : Finite (Alexander R M t) :=
  Finite.of_equiv M (equiv R M t).symm

/-- `Quandle.Alexander R M t` carries a canonical `Fintype` structure whenever `M` does. -/
instance instFintype (t : Rˣ) [Fintype M] : Fintype (Alexander R M t) :=
  Fintype.ofEquiv M (equiv R M t).symm

private lemma alexander_cancel (s : Rˣ) (x y : M) :
    (s : R) • ((↑s⁻¹ : R) • y + (1 - (↑s⁻¹ : R)) • x) + (1 - (s : R)) • x = y := by
  rw [smul_add, ← mul_smul, ← mul_smul, Units.mul_inv, one_smul, add_assoc, ← add_smul]
  have hzero : (s : R) * (1 - (↑s⁻¹ : R)) + (1 - (s : R)) = 0 := by
    rw [mul_sub, mul_one, Units.mul_inv]; abel
  rw [hzero, zero_smul, add_zero]

/-- Alexander quandle structure on `Quandle.Alexander R M t` over an associative unital ring `R`. -/
instance instQuandle (t : Rˣ) : Quandle (Alexander R M t) where
  act x y := ofVal ((t : R) • y.val + (1 - (t : R)) • x.val)
  invAct x y := ofVal ((↑t⁻¹ : R) • y.val + (1 - (↑t⁻¹ : R)) • x.val)
  self_distrib := by
    intro x y z; ext; dsimp
    simp only [smul_add, ← mul_smul, ← ((Commute.one_right (t : R)).sub_right rfl).eq]
    have hsum : (t : R) * (1 - (t : R)) + (1 - (t : R)) * (1 - (t : R)) = 1 - (t : R) := by
      rw [← add_mul, add_sub_cancel, one_mul]
    calc ((t : R) * (t : R)) • z.val + ((t : R) * (1 - (t : R))) • y.val + (1 - (t : R)) • x.val =
          ((t : R) * (t : R)) • z.val + ((t : R) * (1 - (t : R))) • y.val +
            (((t : R) * (1 - (t : R))) • x.val + ((1 - (t : R)) * (1 - (t : R))) • x.val) := by
          rw [← add_smul, hsum]
      _ = ((t : R) * (t : R)) • z.val + ((t : R) * (1 - (t : R))) • x.val +
          (((t : R) * (1 - (t : R))) • y.val + ((1 - (t : R)) * (1 - (t : R))) • x.val) := by abel
  left_inv x y := by ext; exact alexander_cancel t⁻¹ x.val y.val
  right_inv x y := by ext; exact alexander_cancel t x.val y.val
  fix := Alexander.ext (by dsimp; rw [← add_smul, add_sub_cancel, one_smul])

/-- Forward quandle operation on `Quandle.Alexander R M t`: `t • y + (1 - t) • x`. -/
@[simp, grind =] theorem act_eq {t : Rˣ} (x y : Alexander R M t) :
    x ◃ y = ofVal ((t : R) • y.val + (1 - (t : R)) • x.val) := rfl

/-- Inverse quandle operation on `Quandle.Alexander R M t`: `t⁻¹ • y + (1 - t⁻¹) • x`. -/
@[simp, grind =] theorem invAct_eq {t : Rˣ} (x y : Alexander R M t) :
    x ◃⁻¹ y = ofVal ((↑t⁻¹ : R) • y.val + (1 - (↑t⁻¹ : R)) • x.val) := rfl

/-- Every `R`-linear map `f : M →ₗ[R] N` induces `Alexander R M t →◃ Alexander R N t`. -/
def map (t : Rˣ) (f : M →ₗ[R] N) : Alexander R M t →◃ Alexander R N t :=
  ⟨fun x ↦ ofVal (f x.val), by intro x y; ext; simp⟩

/-- Evaluation of `Quandle.Alexander.map t f`. -/
@[simp, grind =] theorem map_apply (t : Rˣ) (f : M →ₗ[R] N) (x : Alexander R M t) :
    map t f x = ofVal (f x.val) := rfl

/-- `Quandle.Alexander.map t` sends `LinearMap.id` to `ShelfHom.id (Alexander R M t)`. -/
@[simp] theorem map_id (t : Rˣ) :
    map t (LinearMap.id : M →ₗ[R] M) = ShelfHom.id (Alexander R M t) := by ext x; rfl

/-- Composition law for `Quandle.Alexander.map`. -/
theorem map_comp (t : Rˣ) (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    map t (g.comp f) = (map t g).comp (map t f) := by ext x; rfl

/-- Every `R`-linear equivalence `e : M ≃ₗ[R] N` induces `Alexander R M t ≃◃ Alexander R N t`. -/
def mapEquiv (t : Rˣ) (e : M ≃ₗ[R] N) : Alexander R M t ≃◃ Alexander R N t :=
  { (equiv R M t).trans (e.toEquiv.trans (equiv R N t).symm) with
    map_act' := by intro x y; ext; simp }

/-- Evaluation of `Quandle.Alexander.mapEquiv t e`. -/
@[simp, grind =] theorem mapEquiv_apply (t : Rˣ) (e : M ≃ₗ[R] N) (x : Alexander R M t) :
    mapEquiv t e x = ofVal (e x.val) := rfl

/-- Evaluation of `(Quandle.Alexander.mapEquiv t e).symm`. -/
@[simp, grind =] theorem mapEquiv_symm_apply (t : Rˣ) (e : M ≃ₗ[R] N) (y : Alexander R N t) :
    (mapEquiv t e).symm y = ofVal (e.symm y.val) := rfl

/-- `Quandle.Alexander.mapEquiv t` preserves `LinearEquiv.refl R M`. -/
@[simp] theorem mapEquiv_refl (t : Rˣ) :
    mapEquiv t (LinearEquiv.refl R M) = ShelfEquiv.refl (Alexander R M t) := by ext x; rfl

/-- Composition law for `Quandle.Alexander.mapEquiv`. -/
theorem mapEquiv_trans (t : Rˣ) (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    mapEquiv t (e₁.trans e₂) = (mapEquiv t e₁).trans (mapEquiv t e₂) := by ext x; rfl
end Module
end Alexander
/-- Canonical quandle isomorphism `Alexander (ZMod n) (ZMod n) (-1) ≃◃ Dihedral n`. -/
def alexanderZModNegOneEquivDihedral (n : ℕ) : Alexander (ZMod n) (ZMod n) (-1) ≃◃ Dihedral n :=
  { (Alexander.equiv (ZMod n) (ZMod n) (-1)).trans (Dihedral.equivZMod n).symm with
    map_act' := by intro x y; ext; dsimp; ring }

/-- Evaluation of `Quandle.alexanderZModNegOneEquivDihedral n`. -/
@[simp, grind =] theorem alexanderZModNegOneEquivDihedral_apply (n : ℕ)
    (x : Alexander (ZMod n) (ZMod n) (-1)) :
    alexanderZModNegOneEquivDihedral n x = Dihedral.ofZMod x.val := rfl

/-- Evaluation of `(Quandle.alexanderZModNegOneEquivDihedral n).symm`. -/
@[simp, grind =] theorem alexanderZModNegOneEquivDihedral_symm_apply (n : ℕ) (y : Dihedral n) :
    (alexanderZModNegOneEquivDihedral n).symm y = Alexander.ofVal (Dihedral.toZMod y) := rfl
end Quandle
namespace Rack
section Alexander
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
/-- Every Alexander quandle `Quandle.Alexander R M t` over an associative unital ring `R` is
medial (`Rack.IsAbelian`). -/
theorem isAbelian_alexander (t : Rˣ) : Rack.IsAbelian (Quandle.Alexander R M t) := by
  rw [Rack.isAbelian_iff]; intro x y z w; ext
  simp only [Quandle.Alexander.act_eq, Quandle.Alexander.val_ofVal, smul_add, ← mul_smul]
  rw [((Commute.one_left (t : R)).sub_left rfl).eq]; abel

/-- `Quandle.Alexander R M t` is faithful iff `m ↦ (1 - t) • m` on `M` is injective. -/
theorem isFaithful_alexander_iff (t : Rˣ) :
    Rack.IsFaithful (Quandle.Alexander R M t) ↔
      Function.Injective (fun m : M ↦ (1 - (t : R)) • m) := by
  rw [Rack.isFaithful_iff]
  refine ⟨fun h m₁ m₂ hm ↦ ?_, fun hinj x y hxy ↦ ?_⟩
  · have hm' : (1 - (t : R)) • m₁ = (1 - (t : R)) • m₂ := hm
    refine congrArg Quandle.Alexander.val (h (.ofVal m₁) (.ofVal m₂) fun z ↦ ?_)
    ext; simp only [Quandle.Alexander.act_eq, Quandle.Alexander.val_ofVal, hm']
  · ext; apply hinj
    simpa only [Quandle.Alexander.act_eq, Quandle.Alexander.val_ofVal, smul_zero, zero_add] using
      congrArg Quandle.Alexander.val (hxy (.ofVal 0))

/-- Kernel characterization of faithfulness for `Quandle.Alexander R M t` (`ker(1 - t) = {0}`). -/
theorem isFaithful_alexander_iff_ker_eq_bot (t : Rˣ) :
    Rack.IsFaithful (Quandle.Alexander R M t) ↔ ∀ m : M, (1 - (t : R)) • m = 0 → m = 0 := by
  rw [isFaithful_alexander_iff]
  refine ⟨fun hinj m hm ↦ hinj (hm.trans (smul_zero _).symm), fun hker m₁ m₂ hm ↦ ?_⟩
  have hm' : (1 - (t : R)) • m₁ = (1 - (t : R)) • m₂ := hm
  refine sub_eq_zero.mp (hker (m₁ - m₂) ?_); rw [smul_sub, hm', sub_self]

private lemma alexander_range_one_sub_invariant (t : Rˣ)
    {g : Quandle.Alexander R M t ≃◃ Quandle.Alexander R M t}
    (hg : g ∈ Rack.innerAutSubgroup (Quandle.Alexander R M t)) :
    ∀ u : Quandle.Alexander R M t,
      u.val ∈ Set.range (fun m : M ↦ (1 - (t : R)) • m) ↔
        (g u).val ∈ Set.range (fun m : M ↦ (1 - (t : R)) • m) := by
  rw [Rack.innerAutSubgroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨x, rfl⟩ := hw; intro u; refine ⟨?_, ?_⟩
    · rintro ⟨m, hm⟩; have hm' : (1 - (t : R)) • m = u.val := hm
      refine ⟨(t : R) • m + x.val, ?_⟩
      change (1 - (t : R)) • ((t : R) • m + x.val) = (Rack.innerAut x u).val
      rw [smul_add, ← mul_smul, ((Commute.one_left (t : R)).sub_left rfl).eq, mul_smul, hm',
        Rack.innerAut_apply, Quandle.Alexander.act_eq, Quandle.Alexander.val_ofVal]
    · rintro ⟨m, hm⟩; have hm' : (1 - (t : R)) • m = (x ◃ u).val := hm
      refine ⟨(↑t⁻¹ : R) • m - (↑t⁻¹ : R) • x.val, ?_⟩
      have hinv : u.val = (↑t⁻¹ : R) • (x ◃ u).val + (1 - (↑t⁻¹ : R)) • x.val := by
        simpa only [Quandle.Alexander.invAct_eq, Quandle.Alexander.val_ofVal] using
          congrArg Quandle.Alexander.val (Rack.invAct_act_eq x u).symm
      change (1 - (t : R)) • ((↑t⁻¹ : R) • m - (↑t⁻¹ : R) • x.val) = u.val
      rw [hinv, ← hm', smul_sub, ← mul_smul, ← mul_smul,
        ((Commute.one_left (↑t⁻¹ : R)).sub_left t.commute_coe_inv).eq, mul_smul, mul_sub, mul_one,
        Units.inv_mul, sub_eq_add_neg, ← neg_smul, neg_sub]
  | one => exact fun _ ↦ Iff.rfl
  | mul g₁ g₂ _ _ ih₁ ih₂ => exact fun u ↦ (ih₂ u).trans (ih₁ (g₂ u))
  | inv g₁ _ ih => exact fun u ↦ by simpa only [ShelfEquiv.apply_inv_self] using (ih (g₁⁻¹ u)).symm

/-- `Quandle.Alexander R M t` is connected (`Rack.IsConnected`) iff `m ↦ (1 - t) • m` on `M` is
surjective. -/
theorem isConnected_alexander_iff (t : Rˣ) :
    Rack.IsConnected (Quandle.Alexander R M t) ↔
      Function.Surjective (fun m : M ↦ (1 - (t : R)) • m) := by
  rw [Rack.isConnected_iff]
  refine ⟨fun ⟨_, htr⟩ y ↦ ?_, fun hsurj ↦ ⟨inferInstance, fun x y ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, hgy⟩ := htr (.ofVal 0) (.ofVal y)
    have hmem := (alexander_range_one_sub_invariant t hg (.ofVal 0)).mp ⟨0, smul_zero _⟩
    have hg_eq : g (.ofVal 0) = .ofVal y := hgy
    rwa [hg_eq] at hmem
  · obtain ⟨a, ha⟩ := hsurj x.val; obtain ⟨b, hb⟩ := hsurj y.val
    let xa : Quandle.Alexander R M t := .ofVal a; let xb : Quandle.Alexander R M t := .ofVal b
    refine ⟨⟨Rack.innerAut xb * (Rack.innerAut xa)⁻¹,
      Subgroup.mul_mem _ (Rack.innerAut_mem_innerAutSubgroup xb)
        (Subgroup.inv_mem _ (Rack.innerAut_mem_innerAutSubgroup xa))⟩, ?_⟩
    have ha0 : Rack.innerAut xa (.ofVal 0) = x := by ext; simp [xa, ha]
    have hb0 : Rack.innerAut xb (.ofVal 0) = y := by ext; simp [xb, hb]
    change Rack.innerAut xb ((Rack.innerAut xa)⁻¹ x) = y
    rw [← ha0, ShelfEquiv.inv_apply_self, hb0]
end Alexander
end Rack
/-! ### Joyce's Homogeneous Coset Quandles and Representation Theorem -/

namespace Quandle
/-- Compatibility condition for Joyce's coset quandle: `φ : MulAut G` fixes `H` pointwise. -/
class IsJoycePair {G : Type*} [Group G] (H : Subgroup G) (φ : MulAut G) : Prop where
  /-- Pointwise fixing of `H` by `φ`. -/
  fix_mem : ∀ ⦃h : G⦄, h ∈ H → φ h = h

/-- Characterization of `Quandle.IsJoycePair H φ` as pointwise fixing of `H` by `φ`. -/
@[simp, grind =] theorem isJoycePair_iff {G : Type*} [Group G] (H : Subgroup G) (φ : MulAut G) :
    IsJoycePair H φ ↔ ∀ h ∈ H, φ h = h := ⟨fun h ↦ h.fix_mem, fun h ↦ ⟨h⟩⟩

/-- If `φ` fixes `H` pointwise, then its inverse `φ.symm` also fixes `H` pointwise. -/
theorem IsJoycePair.symm {G : Type*} [Group G] (H : Subgroup G) (φ : MulAut G) [IsJoycePair H φ] :
    IsJoycePair H φ.symm :=
  ⟨fun h hh ↦ φ.injective <| by rw [φ.apply_symm_apply, IsJoycePair.fix_mem hh]⟩
namespace IsJoycePair
/-- The trivial subgroup `⊥` forms a Joyce pair with every group automorphism `φ`. -/
instance instBot {G : Type*} [Group G] (φ : MulAut G) :
    IsJoycePair (⊥ : Subgroup G) φ := ⟨fun _ hh ↦ by rw [Subgroup.mem_bot.mp hh, map_one]⟩

/-- Every subgroup `H` forms a Joyce pair with the identity automorphism `1 : MulAut G`. -/
instance instOne {G : Type*} [Group G] (H : Subgroup G) :
    IsJoycePair H (1 : MulAut G) := ⟨fun _ _ ↦ rfl⟩
end IsJoycePair
/-- `MulAut.conj z` forms a Joyce pair with `H` iff `z` centralizes every element of `H`. -/
theorem isJoycePair_conj_iff {G : Type*} [Group G] (H : Subgroup G) (z : G) :
    IsJoycePair H (MulAut.conj z) ↔ ∀ h ∈ H, z * h * z⁻¹ = h := by
  simp only [isJoycePair_iff, MulAut.conj_apply]

/-- Any element `z : G` centralizing `H` induces a Joyce pair `(H, MulAut.conj z)`. -/
theorem IsJoycePair.conj_of_centralizes {G : Type*} [Group G] (H : Subgroup G) {z : G}
    (hz : ∀ h ∈ H, z * h * z⁻¹ = h) : IsJoycePair H (MulAut.conj z) :=
  (isJoycePair_conj_iff H z).mpr hz

/-- Positive witness for `Quandle.IsJoycePair` on `Equiv.Perm (Fin 3)`. -/
theorem isJoycePair_zpowers_swap_perm_fin3 :
    IsJoycePair (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
      (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) := by
  rw [isJoycePair_conj_iff]; rintro _ ⟨k, rfl⟩; group

/-- Negative witness for `Quandle.IsJoycePair` on `Equiv.Perm (Fin 3)`. -/
theorem not_isJoycePair_zpowers_swap_perm_fin3 :
    ¬ IsJoycePair (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
      (MulAut.conj (Equiv.swap (1 : Fin 3) 2)) := by
  rw [isJoycePair_conj_iff]; intro h; exact absurd (h _ ⟨1, zpow_one _⟩) (by decide)

/-- Nontrivial positive and negative witnesses for `Quandle.IsJoycePair`. -/
theorem exists_nontrivial_isJoycePair_and_not :
    (∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Subgroup G) (φ : MulAut G),
      φ ≠ 1 ∧ IsJoycePair H φ) ∧
    (∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Subgroup G) (φ : MulAut G),
      ¬ IsJoycePair H φ) := by
  refine ⟨⟨Equiv.Perm (Fin 3), inferInstance, inferInstance,
    Subgroup.zpowers (Equiv.swap 0 1), MulAut.conj (Equiv.swap 0 1), ?_,
    isJoycePair_zpowers_swap_perm_fin3⟩,
    ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance,
      Subgroup.zpowers (Equiv.swap 0 1), MulAut.conj (Equiv.swap 1 2),
      not_isJoycePair_zpowers_swap_perm_fin3⟩⟩
  intro h1
  have hbad : MulAut.conj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) = Equiv.swap 1 2 := by
    rw [h1]; rfl
  simp only [MulAut.conj_apply] at hbad; exact absurd hbad (by decide)

/-- Carrier of Joyce's homogeneous coset quandle $\mathcal{Q}(G, H, \varphi)$ on `G ⧸ H`. -/
@[ext] structure JoyceCoset {G : Type*} [Group G] (H : Subgroup G) (φ : MulAut G) where
  /-- Wraps a left coset in `G ⧸ H` into `Quandle.JoyceCoset H φ`. -/
  ofCoset ::
  /-- Underlying left coset in `G ⧸ H`. -/
  coset : G ⧸ H

namespace JoyceCoset
section Carrier
variable {G : Type*} [Group G] {H : Subgroup G} {φ : MulAut G}
/-- Extracting `.coset` after `Quandle.JoyceCoset.ofCoset` recovers `q`. -/
@[simp] theorem coset_ofCoset (q : G ⧸ H) : (ofCoset q : JoyceCoset H φ).coset = q := rfl

/-- Wrapping `x.coset` via `Quandle.JoyceCoset.ofCoset` recovers `x`. -/
@[simp] theorem ofCoset_coset (x : JoyceCoset H φ) : ofCoset x.coset = x := rfl

/-- Canonical equivalence between `Quandle.JoyceCoset H φ` and `G ⧸ H`. -/
def equivQuotient (H : Subgroup G) (φ : MulAut G) : JoyceCoset H φ ≃ G ⧸ H :=
  ⟨coset, ofCoset, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `Quandle.JoyceCoset.equivQuotient H φ`. -/
@[simp, grind =] theorem equivQuotient_apply (x : JoyceCoset H φ) :
    equivQuotient H φ x = x.coset := rfl

/-- Evaluation of `(Quandle.JoyceCoset.equivQuotient H φ).symm`. -/
@[simp, grind =] theorem equivQuotient_symm_apply (q : G ⧸ H) :
    (equivQuotient H φ).symm q = ofCoset q := rfl

/-- Canonical projection `G → Quandle.JoyceCoset H φ` sending `g` to `gH`. -/
def mk (H : Subgroup G) (φ : MulAut G) (g : G) : JoyceCoset H φ := ⟨QuotientGroup.mk g⟩

/-- Definitional unfolding of `Quandle.JoyceCoset.mk`. -/
theorem mk_def (H : Subgroup G) (φ : MulAut G) (g : G) : mk H φ g = ⟨QuotientGroup.mk g⟩ := rfl

/-- Underlying left coset of `Quandle.JoyceCoset.mk H φ g`. -/
@[simp, grind =] theorem coset_mk (g : G) : (mk H φ g).coset = QuotientGroup.mk g := rfl

/-- `ofCoset (QuotientGroup.mk g)` equals `Quandle.JoyceCoset.mk H φ g`. -/
@[simp] theorem ofCoset_quotientMk (g : G) :
    (ofCoset (QuotientGroup.mk g) : JoyceCoset H φ) = mk H φ g := rfl

/-- Two representatives define the same element of `JoyceCoset H φ` iff `a⁻¹ * b ∈ H`. -/
theorem mk_eq_mk_iff {a b : G} : mk H φ a = mk H φ b ↔ a⁻¹ * b ∈ H := by
  simp only [JoyceCoset.ext_iff, coset_mk, QuotientGroup.eq]

/-- Induction principle for `Quandle.JoyceCoset H φ` along coset representatives `mk H φ a`. -/
@[elab_as_elim] theorem ind {motive : JoyceCoset H φ → Prop}
    (h : ∀ a : G, motive (mk H φ a)) (x : JoyceCoset H φ) : motive x := by
  obtain ⟨q⟩ := x; exact Quotient.inductionOn q h

/-- `Quandle.JoyceCoset H φ` is always nonempty (`mk H φ 1`). -/
instance instNonempty : Nonempty (JoyceCoset H φ) := ⟨mk H φ 1⟩

/-- `Quandle.JoyceCoset H φ` is inhabited by `mk H φ 1`. -/
instance instInhabited : Inhabited (JoyceCoset H φ) := ⟨mk H φ 1⟩

/-- `Quandle.JoyceCoset H φ` is nontrivial whenever `G ⧸ H` is nontrivial. -/
instance instNontrivial [Nontrivial (G ⧸ H)] : Nontrivial (JoyceCoset H φ) :=
  (equivQuotient H φ).symm.injective.nontrivial

/-- `Quandle.JoyceCoset H φ` is finite whenever `G ⧸ H` is finite. -/
instance instFinite [Finite (G ⧸ H)] : Finite (JoyceCoset H φ) :=
  Finite.of_equiv (G ⧸ H) (equivQuotient H φ).symm

/-- `Quandle.JoyceCoset H φ` carries a canonical `Fintype` structure whenever `G ⧸ H` does. -/
instance instFintype [Fintype (G ⧸ H)] : Fintype (JoyceCoset H φ) :=
  Fintype.ofEquiv (G ⧸ H) (equivQuotient H φ).symm
end Carrier
section JoyceQuandle
variable {G : Type*} [Group G] {H : Subgroup G} {φ : MulAut G}
private lemma cosetOp_wellDefined (ψ : MulAut G)
    (hψ : ∀ ⦃h : G⦄, h ∈ H → ψ h = h) {a₁ b₁ a₂ b₂ : G}
    (ha : QuotientGroup.leftRel H a₁ a₂) (hb : QuotientGroup.leftRel H b₁ b₂) :
    (QuotientGroup.mk (a₁ * ψ (a₁⁻¹ * b₁)) : G ⧸ H) = QuotientGroup.mk (a₂ * ψ (a₂⁻¹ * b₂)) := by
  rw [QuotientGroup.eq]; rw [QuotientGroup.leftRel_apply] at ha hb
  have hψ_eq : ψ (a₂⁻¹ * b₂) = (a₁⁻¹ * a₂)⁻¹ * ψ (a₁⁻¹ * b₁) * (b₁⁻¹ * b₂) := by
    rw [show a₂⁻¹ * b₂ = (a₁⁻¹ * a₂)⁻¹ * (a₁⁻¹ * b₁) * (b₁⁻¹ * b₂) by group,
      map_mul, map_mul, hψ (H.inv_mem ha), hψ hb]
  rwa [show (a₁ * ψ (a₁⁻¹ * b₁))⁻¹ * (a₂ * ψ (a₂⁻¹ * b₂)) = b₁⁻¹ * b₂ by rw [hψ_eq]; group]
section Pair
variable [IsJoycePair H φ]

variable (H φ) in
/-- Joyce's homogeneous coset quandle structure on `Quandle.JoyceCoset H φ` for `[IsJoycePair H φ]`,
with `(aH) ◃ (bH) = (a * φ (a⁻¹ * b))H` and `(aH) ◃⁻¹ (bH) = (a * φ.symm (a⁻¹ * b))H`. -/
instance instQuandle : Quandle (JoyceCoset H φ) where
  act x y := ⟨Quotient.liftOn₂' x.coset y.coset (fun a b ↦ QuotientGroup.mk (a * φ (a⁻¹ * b)))
    fun _ _ _ _ ha hb ↦ by exact cosetOp_wellDefined φ IsJoycePair.fix_mem ha hb⟩
  invAct x y := ⟨Quotient.liftOn₂' x.coset y.coset
    (fun a b ↦ QuotientGroup.mk (a * φ.symm (a⁻¹ * b)))
    fun _ _ _ _ ha hb ↦ by exact cosetOp_wellDefined φ.symm (IsJoycePair.symm H φ).fix_mem ha hb⟩
  self_distrib := by
    intro x y z; induction x using ind with | h a =>
    induction y using ind with | h b => induction z using ind with | h c =>
    change mk H φ (a * φ (a⁻¹ * (b * φ (b⁻¹ * c)))) =
      mk H φ ((a * φ (a⁻¹ * b)) * φ ((a * φ (a⁻¹ * b))⁻¹ * (a * φ (a⁻¹ * c))))
    congr 1
    have hinner : (a * φ (a⁻¹ * b))⁻¹ * (a * φ (a⁻¹ * c)) = φ (b⁻¹ * c) := by
      calc (a * φ (a⁻¹ * b))⁻¹ * (a * φ (a⁻¹ * c)) = (φ (a⁻¹ * b))⁻¹ * φ (a⁻¹ * c) := by group
        _ = φ ((a⁻¹ * b)⁻¹ * (a⁻¹ * c)) := by rw [← map_inv, ← map_mul]
        _ = φ (b⁻¹ * c) := by congr 1; group
    rw [hinner, mul_assoc, ← map_mul, ← mul_assoc a⁻¹ b]
  left_inv x y := by
    induction x using ind with | h a => induction y using ind with | h b =>
    change mk H φ (a * φ.symm (a⁻¹ * (a * φ (a⁻¹ * b)))) = mk H φ b
    congr 1; rw [inv_mul_cancel_left, φ.symm_apply_apply, mul_inv_cancel_left]
  right_inv x y := by
    induction x using ind with | h a => induction y using ind with | h b =>
    change mk H φ (a * φ (a⁻¹ * (a * φ.symm (a⁻¹ * b)))) = mk H φ b
    congr 1; rw [inv_mul_cancel_left, φ.apply_symm_apply, mul_inv_cancel_left]
  fix := by
    intro x; induction x using ind with | h a =>
    change mk H φ (a * φ (a⁻¹ * a)) = mk H φ a; rw [inv_mul_cancel, map_one, mul_one]

/-- Forward quandle operation on coset representatives in `Quandle.JoyceCoset H φ`. -/
@[simp, grind =] theorem mk_act_mk (a b : G) : mk H φ a ◃ mk H φ b = mk H φ (a * φ (a⁻¹ * b)) := rfl

/-- Inverse quandle operation on coset representatives in `Quandle.JoyceCoset H φ`. -/
@[simp, grind =] theorem mk_invAct_mk (a b : G) :
    mk H φ a ◃⁻¹ mk H φ b = mk H φ (a * φ.symm (a⁻¹ * b)) := rfl

variable (H φ) in
/-- Action of `G` by quandle automorphisms on `JoyceCoset H φ` via `g • (aH) = (g * a)H`. -/
def leftMulAut : G →* (JoyceCoset H φ ≃◃ JoyceCoset H φ) where
  toFun g :=
    { toFun := fun x ↦ ⟨g • x.coset⟩
      invFun := fun x ↦ ⟨g⁻¹ • x.coset⟩
      left_inv := fun x ↦ JoyceCoset.ext (inv_smul_smul g x.coset)
      right_inv := fun x ↦ JoyceCoset.ext (smul_inv_smul g x.coset)
      map_act' := fun {x y} ↦ by
        induction x using ind with | h a => induction y using ind with | h b =>
        change mk H φ (g * (a * φ (a⁻¹ * b))) = mk H φ ((g * a) * φ ((g * a)⁻¹ * (g * b)))
        congr 1; rw [show (g * a)⁻¹ * (g * b) = a⁻¹ * b by group, mul_assoc] }
  map_one' := ShelfEquiv.ext fun x ↦ JoyceCoset.ext (one_smul G x.coset)
  map_mul' g₁ g₂ := ShelfEquiv.ext fun x ↦ JoyceCoset.ext (mul_smul g₁ g₂ x.coset)

/-- Action of `Quandle.JoyceCoset.leftMulAut H φ g` on a coset representative. -/
@[simp, grind =] theorem leftMulAut_mk (g a : G) : leftMulAut H φ g (mk H φ a) = mk H φ (g * a) :=
  rfl

/-- Action of `(Quandle.JoyceCoset.leftMulAut H φ g).symm` on a coset representative. -/
@[simp, grind =] theorem leftMulAut_symm_mk (g a : G) :
    (leftMulAut H φ g).symm (mk H φ a) = mk H φ (g⁻¹ * a) := rfl
end Pair
variable (H) in
/-- Centralizer specialization of Joyce's coset quandle for `φ = MulAut.conj z`. -/
theorem mk_act_mk_conj (z : G) [IsJoycePair H (MulAut.conj z)] (a b : G) :
    mk H (MulAut.conj z) a ◃ mk H (MulAut.conj z) b =
      mk H (MulAut.conj z) (a * z * a⁻¹ * b * z⁻¹) := by
  rw [mk_act_mk, MulAut.conj_apply]; congr 1; group

variable (H) in
/-- Simplified coset quandle formula `(aH) ◃ (bH) = (a * z * a⁻¹ * b)H` when `z ∈ H` centralizes
`H`. -/
theorem mk_act_mk_conj_of_mem {z : G} [IsJoycePair H (MulAut.conj z)] (hz : z ∈ H) (a b : G) :
    mk H (MulAut.conj z) a ◃ mk H (MulAut.conj z) b =
      mk H (MulAut.conj z) (a * z * a⁻¹ * b) := by
  rw [mk_act_mk_conj, mk_eq_mk_iff]
  rwa [show (a * z * a⁻¹ * b * z⁻¹)⁻¹ * (a * z * a⁻¹ * b) = z by group]
end JoyceQuandle
end JoyceCoset
end Quandle
namespace Rack
/-- Every Joyce coset quandle `Quandle.JoyceCoset H φ` is homogeneous (`Rack.IsHomogeneous`). -/
theorem isHomogeneous_joyceCoset {G : Type*} [Group G] (H : Subgroup G) (φ : MulAut G)
    [Quandle.IsJoycePair H φ] : Rack.IsHomogeneous (Quandle.JoyceCoset H φ) := by
  rw [Rack.isHomogeneous_iff]; refine ⟨inferInstance, fun x y ↦ ?_⟩
  induction x using Quandle.JoyceCoset.ind with | h a =>
  induction y using Quandle.JoyceCoset.ind with | h b =>
  exact ⟨Quandle.JoyceCoset.leftMulAut H φ (b * a⁻¹), by
    rw [Quandle.JoyceCoset.leftMulAut_mk, inv_mul_cancel_right]⟩
end Rack
namespace Quandle
section JoyceRepresentation
variable {Q : Type*} [Quandle Q]
private lemma stabilizer_comm_innerAut {x₀ : Q} {h : Q ≃◃ Q} (hh : h x₀ = x₀) :
    Rack.innerAut x₀ * h * (Rack.innerAut x₀)⁻¹ = h := by
  have hh_inv : h⁻¹ x₀ = x₀ := h.symm_apply_eq.mpr hh.symm
  have hconj : h⁻¹ * Rack.innerAut x₀ * h = Rack.innerAut x₀ := by
    simpa only [inv_inv, hh_inv] using Rack.conj_innerAut h⁻¹ x₀
  calc Rack.innerAut x₀ * h * (Rack.innerAut x₀)⁻¹ =
        h * (h⁻¹ * Rack.innerAut x₀ * h) * (Rack.innerAut x₀)⁻¹ := by group
    _ = h := by rw [hconj]; group

private lemma joyce_inv_conj_mem (x₀ : Q) (G : Subgroup (Q ≃◃ Q)) [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) {g : Q ≃◃ Q} (hg : g ∈ G) :
    (Rack.innerAut x₀)⁻¹ * g * Rack.innerAut x₀ ∈ G := by
  set L : Q ≃◃ Q := Rack.innerAut x₀
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G x₀ (L⁻¹ (g x₀))
  have hk_apply : k.val x₀ = L⁻¹ (g x₀) := hk
  set k' : Q ≃◃ Q := L * k.val * L⁻¹
  have hk'_apply : k' x₀ = g x₀ := by
    change L (k.val (L⁻¹ x₀)) = g x₀
    rw [Rack.innerAut_inv_apply, Quandle.fix_inv, hk_apply, ShelfEquiv.apply_inv_self]
  set h : Q ≃◃ Q := k'⁻¹ * g
  have hh_mem : h ∈ G := G.mul_mem (G.inv_mem (hnorm k.val k.property)) hg
  have hh_fix : h x₀ = x₀ := by
    change k'⁻¹ (g x₀) = x₀; rw [← hk'_apply, ShelfEquiv.inv_apply_self]
  have hcomm : L⁻¹ * h * L = h := by
    calc L⁻¹ * h * L = L⁻¹ * (L * h * L⁻¹) * L := by rw [stabilizer_comm_innerAut hh_fix]
      _ = h := by group
  rw [show L⁻¹ * g * L = k.val * (L⁻¹ * h * L) by simp only [h, k']; group, hcomm]
  exact G.mul_mem k.property hh_mem

/-- Group automorphism of a transitive subgroup `G ≤ Q ≃◃ Q` normalized by `Rack.innerAut x₀`,
given by conjugation `g ↦ Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹`. -/
def joyceConjAut (x₀ : Q) (G : Subgroup (Q ≃◃ Q)) [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) : MulAut G where
  toFun g := ⟨Rack.innerAut x₀ * g.val * (Rack.innerAut x₀)⁻¹, hnorm g.val g.property⟩
  invFun g := ⟨(Rack.innerAut x₀)⁻¹ * g.val * Rack.innerAut x₀,
    by exact joyce_inv_conj_mem x₀ G hnorm g.property⟩
  left_inv _ := Subtype.ext (by dsimp; group); right_inv _ := Subtype.ext (by dsimp; group)
  map_mul' _ _ := Subtype.ext (by dsimp; group)

/-- Underlying automorphism value of `Quandle.joyceConjAut x₀ G hnorm g`. -/
@[simp, grind =] theorem coe_joyceConjAut_apply (x₀ : Q) (G : Subgroup (Q ≃◃ Q))
    [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) (g : G) :
    (joyceConjAut x₀ G hnorm g : Q ≃◃ Q) = Rack.innerAut x₀ * g.val * (Rack.innerAut x₀)⁻¹ := rfl

/-- Underlying automorphism value of `(Quandle.joyceConjAut x₀ G hnorm).symm g`. -/
@[simp, grind =] theorem coe_joyceConjAut_symm_apply (x₀ : Q) (G : Subgroup (Q ≃◃ Q))
    [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) (g : G) :
    ((joyceConjAut x₀ G hnorm).symm g : Q ≃◃ Q) =
      (Rack.innerAut x₀)⁻¹ * g.val * Rack.innerAut x₀ := rfl

/-- Conjugation by `Rack.innerAut x₀` fixes `MulAction.stabilizer G x₀` pointwise. -/
instance instIsJoycePairStabilizer (x₀ : Q) (G : Subgroup (Q ≃◃ Q)) [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) :
    IsJoycePair (MulAction.stabilizer G x₀) (joyceConjAut x₀ G hnorm) where
  fix_mem := fun _ hg ↦ Subtype.ext <| stabilizer_comm_innerAut hg

/-- Canonical orbit shelf homomorphism `JoyceCoset (MulAction.stabilizer G x₀) _ →◃ Q` sending
`gH ↦ g • x₀`. -/
def joyceOrbitHom (x₀ : Q) (G : Subgroup (Q ≃◃ Q)) [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) :
    JoyceCoset (MulAction.stabilizer G x₀) (joyceConjAut x₀ G hnorm) →◃ Q where
  toFun c := Quotient.liftOn' c.coset (fun g : G ↦ g • x₀) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply, MulAction.mem_stabilizer_iff] at hab
    have hsmul : a • ((a⁻¹ * b) • x₀) = a • x₀ := congrArg (a • ·) hab
    rw [← mul_smul, mul_inv_cancel_left] at hsmul; exact hsmul.symm
  map_act' := fun {u v} ↦ by
    induction u using JoyceCoset.ind with | h a => induction v using JoyceCoset.ind with | h b =>
    change a.val (Rack.innerAut x₀ (a.val⁻¹ (b.val ((Rack.innerAut x₀)⁻¹ x₀)))) =
        a.val x₀ ◃ b.val x₀
    rw [Rack.innerAut_inv_apply, Quandle.fix_inv, Rack.innerAut_apply, a.val.map_act,
      ShelfEquiv.apply_inv_self]

/-- Evaluation of `Quandle.joyceOrbitHom` on a coset representative. -/
@[simp, grind =] theorem joyceOrbitHom_mk (x₀ : Q) (G : Subgroup (Q ≃◃ Q))
    [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) (g : G) :
    joyceOrbitHom x₀ G hnorm (JoyceCoset.mk _ _ g) = g • x₀ := rfl

/-- **Joyce's Homogeneous Representation Theorem**: for any quandle `Q`, basepoint `x₀ : Q`, and
transitive subgroup `G ≤ Q ≃◃ Q` normalized by `Rack.innerAut x₀`, the orbit map `gH ↦ g • x₀` is
a quandle isomorphism `JoyceCoset (MulAction.stabilizer G x₀) (joyceConjAut x₀ G hnorm) ≃◃ Q`. -/
noncomputable def joyceCosetEquiv (x₀ : Q) (G : Subgroup (Q ≃◃ Q)) [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) :
    JoyceCoset (MulAction.stabilizer G x₀) (joyceConjAut x₀ G hnorm) ≃◃ Q :=
  ShelfEquiv.ofBijective (joyceOrbitHom x₀ G hnorm) ⟨fun u v huv ↦ by
    induction u using JoyceCoset.ind with | h a => induction v using JoyceCoset.ind with | h b =>
    rw [JoyceCoset.mk_eq_mk_iff, MulAction.mem_stabilizer_iff, mul_smul]
    change a.val⁻¹ (b.val x₀) = x₀
    have hab : a.val x₀ = b.val x₀ := huv
    rw [← hab, ShelfEquiv.inv_apply_self],
    fun y ↦ let ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ y; ⟨JoyceCoset.mk _ _ g, hg⟩⟩

/-- Evaluation of `Quandle.joyceCosetEquiv` on a coset representative. -/
@[simp, grind =] theorem joyceCosetEquiv_mk (x₀ : Q) (G : Subgroup (Q ≃◃ Q))
    [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) (g : G) :
    joyceCosetEquiv x₀ G hnorm (JoyceCoset.mk _ _ g) = g • x₀ := rfl

/-- Evaluation of `(Quandle.joyceCosetEquiv).symm` on an orbit element `g • x₀`. -/
@[simp, grind =] theorem joyceCosetEquiv_symm_smul (x₀ : Q) (G : Subgroup (Q ≃◃ Q))
    [MulAction.IsPretransitive G Q]
    (hnorm : ∀ g ∈ G, Rack.innerAut x₀ * g * (Rack.innerAut x₀)⁻¹ ∈ G) (g : G) :
    (joyceCosetEquiv x₀ G hnorm).symm (g • x₀) = JoyceCoset.mk _ _ g :=
  (joyceCosetEquiv x₀ G hnorm).symm_apply_eq.mpr rfl

/-- Conjugation by `Rack.innerAut x₀` on the full automorphism subgroup `⊤ : Subgroup (Q ≃◃ Q)`. -/
def joyceConjAutTop (x₀ : Q) : MulAut (⊤ : Subgroup (Q ≃◃ Q)) where
  toFun g := ⟨Rack.innerAut x₀ * g.val * (Rack.innerAut x₀)⁻¹, Subgroup.mem_top _⟩
  invFun g := ⟨(Rack.innerAut x₀)⁻¹ * g.val * Rack.innerAut x₀, Subgroup.mem_top _⟩
  left_inv _ := Subtype.ext (by dsimp; group); right_inv _ := Subtype.ext (by dsimp; group)
  map_mul' _ _ := Subtype.ext (by dsimp; group)

/-- Underlying automorphism value of `Quandle.joyceConjAutTop x₀ g`. -/
@[simp, grind =] theorem coe_joyceConjAutTop_apply (x₀ : Q) (g : (⊤ : Subgroup (Q ≃◃ Q))) :
    (joyceConjAutTop x₀ g : Q ≃◃ Q) = Rack.innerAut x₀ * g.val * (Rack.innerAut x₀)⁻¹ := rfl

/-- `joyceConjAutTop x₀` fixes `MulAction.stabilizer (⊤ : Subgroup (Q ≃◃ Q)) x₀` pointwise. -/
instance instIsJoycePairStabilizerTop (x₀ : Q) :
    IsJoycePair (MulAction.stabilizer (⊤ : Subgroup (Q ≃◃ Q)) x₀) (joyceConjAutTop x₀) where
  fix_mem := fun _ hg ↦ Subtype.ext <| stabilizer_comm_innerAut hg

/-- Homogeneous specialization of Joyce's representation theorem (`G = ⊤ : Subgroup (Q ≃◃ Q)`). -/
noncomputable def joyceCosetTopEquiv (hQ : Rack.IsHomogeneous Q) (x₀ : Q) :
    JoyceCoset (MulAction.stabilizer (⊤ : Subgroup (Q ≃◃ Q)) x₀) (joyceConjAutTop x₀) ≃◃ Q :=
  let htr : MulAction.IsPretransitive (⊤ : Subgroup (Q ≃◃ Q)) Q :=
    ⟨fun x y ↦ let ⟨α, hα⟩ := (Rack.isHomogeneous_iff.mp hQ).2 x y; ⟨⟨α, Subgroup.mem_top α⟩, hα⟩⟩
  @joyceCosetEquiv Q _ x₀ ⊤ htr fun _ _ ↦ Subgroup.mem_top _

/-- Evaluation of `Quandle.joyceCosetTopEquiv hQ x₀` on a coset representative. -/
@[simp, grind =] theorem joyceCosetTopEquiv_mk (hQ : Rack.IsHomogeneous Q) (x₀ : Q)
    (g : (⊤ : Subgroup (Q ≃◃ Q))) :
    joyceCosetTopEquiv hQ x₀ (JoyceCoset.mk _ _ g) = g • x₀ := rfl

/-- Evaluation of `(Quandle.joyceCosetTopEquiv hQ x₀).symm` on `g • x₀`. -/
@[simp, grind =] theorem joyceCosetTopEquiv_symm_smul (hQ : Rack.IsHomogeneous Q) (x₀ : Q)
    (g : (⊤ : Subgroup (Q ≃◃ Q))) :
    (joyceCosetTopEquiv hQ x₀).symm (g • x₀) = JoyceCoset.mk _ _ g :=
  (joyceCosetTopEquiv hQ x₀).symm_apply_eq.mpr rfl

/-- Conjugation by `Rack.innerAut x₀` on `Rack.innerAutSubgroup Q`. -/
def joyceConjAutInner (x₀ : Q) : MulAut (Rack.innerAutSubgroup Q) where
  toFun g := ⟨Rack.innerAut x₀ * g.val * (Rack.innerAut x₀)⁻¹,
    (Rack.innerAutSubgroup_normal Q).conj_mem g.val g.property (Rack.innerAut x₀)⟩
  invFun g := ⟨(Rack.innerAut x₀)⁻¹ * g.val * Rack.innerAut x₀, by
    simpa only [inv_inv] using
      (Rack.innerAutSubgroup_normal Q).conj_mem g.val g.property (Rack.innerAut x₀)⁻¹⟩
  left_inv _ := Subtype.ext (by dsimp; group); right_inv _ := Subtype.ext (by dsimp; group)
  map_mul' _ _ := Subtype.ext (by dsimp; group)

/-- Underlying automorphism value of `Quandle.joyceConjAutInner x₀ g`. -/
@[simp, grind =] theorem coe_joyceConjAutInner_apply (x₀ : Q) (g : Rack.innerAutSubgroup Q) :
    (joyceConjAutInner x₀ g : Q ≃◃ Q) = Rack.innerAut x₀ * g.val * (Rack.innerAut x₀)⁻¹ := rfl

/-- `joyceConjAutInner x₀` fixes `MulAction.stabilizer (Rack.innerAutSubgroup Q) x₀` pointwise. -/
instance instIsJoycePairStabilizerInner (x₀ : Q) :
    IsJoycePair (MulAction.stabilizer (Rack.innerAutSubgroup Q) x₀) (joyceConjAutInner x₀) where
  fix_mem := fun _ hg ↦ Subtype.ext <| stabilizer_comm_innerAut hg

/-- Connected specialization of Joyce's representation theorem (`G = Rack.innerAutSubgroup Q`). -/
noncomputable def joyceCosetInnerEquiv (hQ : Rack.IsConnected Q) (x₀ : Q) :
    JoyceCoset (MulAction.stabilizer (Rack.innerAutSubgroup Q) x₀) (joyceConjAutInner x₀) ≃◃ Q :=
  let htr : MulAction.IsPretransitive (Rack.innerAutSubgroup Q) Q :=
    (Rack.isConnected_def Q ▸ hQ).2
  @joyceCosetEquiv Q _ x₀ (Rack.innerAutSubgroup Q) htr fun g hg ↦
    (Rack.innerAutSubgroup_normal Q).conj_mem g hg (Rack.innerAut x₀)

/-- Evaluation of `Quandle.joyceCosetInnerEquiv hQ x₀` on a coset representative. -/
@[simp, grind =] theorem joyceCosetInnerEquiv_mk (hQ : Rack.IsConnected Q) (x₀ : Q)
    (g : Rack.innerAutSubgroup Q) :
    joyceCosetInnerEquiv hQ x₀ (JoyceCoset.mk _ _ g) = g • x₀ := rfl

/-- Evaluation of `(Quandle.joyceCosetInnerEquiv hQ x₀).symm` on `g • x₀`. -/
@[simp, grind =] theorem joyceCosetInnerEquiv_symm_smul (hQ : Rack.IsConnected Q) (x₀ : Q)
    (g : Rack.innerAutSubgroup Q) :
    (joyceCosetInnerEquiv hQ x₀).symm (g • x₀) = JoyceCoset.mk _ _ g :=
  (joyceCosetInnerEquiv hQ x₀).symm_apply_eq.mpr rfl
end JoyceRepresentation
end Quandle
end
