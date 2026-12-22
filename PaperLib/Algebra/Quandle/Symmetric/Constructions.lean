module

public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.Symmetric.Basic

import Mathlib.Tactic.Group

/-!
# Standard Symmetric Quandle Constructions and Separating Witnesses

Building on `PaperLib.Algebra.Quandle.Constructions` and
`PaperLib.Algebra.Quandle.Symmetric.Basic`, this module constructs the standard families of
symmetric quandles (trivial quandles equipped with arbitrary involutions, conjugation quandles with
group inversion, and core, additive core, and dihedral quandles with trivial or central
involutions) and establishes `[Nontrivial]` non-vacuity and sharpness witnesses separating
`Quandle`, `Rack.IsInvolutory`, `Quandle.SymmetricQuandle`, and
`Quandle.SymmetricRack.IsTrivialSymm`.

## Main declarations

- `Shelf.Trivial.isGoodInvolution_iff`, `Shelf.Trivial.isGoodInvolution_ofVal_iff`,
  `Quandle.SymmetricQuandle.ofTrivial`, `Quandle.SymQuandle.TrivialWith`,
  `Quandle.SymQuandle.TrivialSwapBool`: trivial quandles with arbitrary involutions and the
  two-element fixed-point-free swap symmetric quandle.
- `Quandle.Conj.isGoodInvolution_inv`, `Quandle.Conj.instSymmetricQuandle`, `Quandle.conj_symm_eq`:
  symmetric quandle structure on conjugation quandles via group inversion.
- `Quandle.Core.instSymmetricQuandle`, `Quandle.Core.isGoodInvolution_mul_iff`,
  `Quandle.Core.isGoodInvolution_mul_central`, `Quandle.Core.ofCentralMul`,
  `Quandle.AddCore.instSymmetricQuandle`, `Quandle.Dihedral.instSymmetricQuandle`: symmetric quandle
  structures on core, additive core, and dihedral quandles, and characterization of central
  left-multiplication good involutions on `Quandle.Core G`.
- `Quandle.not_isGoodInvolution_id_conj_perm_fin3`, `Quandle.symm_ne_id_conj_perm_fin3`,
  `Quandle.exists_nontrivial_not_isInvolutory_symm_ne_id`,
  `Quandle.exists_nontrivial_quandle_no_goodInvolution`,
  `Quandle.SymQuandle.trivialSwapBool_isTrivial`, `Quandle.SymQuandle.trivialSwapBool_symm_ne`,
  `Quandle.SymQuandle.not_isTrivialSymm_trivialSwapBool`,
  `Quandle.SymQuandle.exists_nontrivial_isTrivial_symm_ne`: `[Nontrivial]` non-vacuity and
  sharpness witnesses.

## References

* Biswadeep Karmakar, Deepanshi Saraf, Mahender Singh, *Generalized (co)homology of symmetric
  quandles over homogeneous Beck modules*, arXiv:2401.14143 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Quandles

/-! ### Trivial Quandles Equipped with Involutions -/

namespace Shelf.Trivial

/-- On a trivial quandle `Shelf.Trivial X`, a map `σ : Trivial X → Trivial X` is a good involution
if and only if `σ` is involutive. -/
theorem isGoodInvolution_iff {X : Type*} (σ : Trivial X → Trivial X) :
    Rack.IsGoodInvolution σ ↔ Function.Involutive σ :=
  ⟨fun h ↦ h.involutive, fun h ↦ ⟨h, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

/-- On a trivial quandle `Shelf.Trivial X`, lifting `σ : X → X` via `ofVal (σ x.val)` gives a
good involution if and only if `σ` is involutive. -/
theorem isGoodInvolution_ofVal_iff {X : Type*} (σ : X → X) :
    Rack.IsGoodInvolution (fun x : Trivial X ↦ ofVal (σ x.val)) ↔ Function.Involutive σ := by
  rw [isGoodInvolution_iff]
  refine ⟨fun h a ↦ congrArg val (h (ofVal a)), fun h x ↦ Trivial.ext (h x.val)⟩

end Shelf.Trivial

namespace Quandle

namespace SymmetricQuandle

/-- Equips `Shelf.Trivial X` with a symmetric quandle structure induced by an involution
`σ : X → X` (`hσ : Function.Involutive σ`). -/
@[instance_reducible]
def ofTrivial {X : Type*} (σ : X → X) (hσ : Function.Involutive σ) :
    SymmetricQuandle (Shelf.Trivial X) :=
  ofGoodInvolution (fun x : Shelf.Trivial X ↦ Shelf.Trivial.ofVal (σ x.val))
    ((Shelf.Trivial.isGoodInvolution_ofVal_iff σ).mpr hσ)

/-- Evaluation of `SymmetricRack.symm` under `SymmetricQuandle.ofTrivial σ hσ`. -/
@[simp] theorem ofTrivial_symm {X : Type*} (σ : X → X) (hσ : Function.Involutive σ)
    (x : Shelf.Trivial X) :
    @SymmetricRack.symm (Shelf.Trivial X) (ofTrivial σ hσ).toSymmetricRack x =
      Shelf.Trivial.ofVal (σ x.val) := rfl

end SymmetricQuandle

namespace SymQuandle

/-- Type wrapper equipping a type `X` and an involution `σ : X → X` (`hσ : Function.Involutive σ`)
with the trivial quandle operation `x ◃ y = y` and good involution `symm x = ofVal (σ x.val)`. -/
@[ext]
structure TrivialWith {X : Type*} (σ : X → X) (hσ : Function.Involutive σ) where
  /-- Wraps an element of `X` into `Quandle.SymQuandle.TrivialWith σ hσ`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace TrivialWith
variable {X : Type*} {σ : X → X} {hσ : Function.Involutive σ}
@[simp] theorem val_ofVal (x : X) : (ofVal x : TrivialWith σ hσ).val = x := rfl

@[simp] theorem ofVal_val (x : TrivialWith σ hσ) : ofVal x.val = x := rfl

variable (σ hσ) in
/-- Canonical bijection between `Quandle.SymQuandle.TrivialWith σ hσ` and `X`. -/
def equiv : TrivialWith σ hσ ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : TrivialWith σ hσ) : equiv σ hσ x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv σ hσ).symm x = ofVal x := rfl

/-- `SymQuandle.TrivialWith σ hσ` is nonempty whenever `X` is nonempty. -/
instance instNonempty [h : Nonempty X] : Nonempty (TrivialWith σ hσ) := h.map ofVal

/-- `SymQuandle.TrivialWith σ hσ` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (TrivialWith σ hσ) := ⟨ofVal default⟩

/-- `SymQuandle.TrivialWith σ hσ` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (TrivialWith σ hσ) :=
  (equiv σ hσ).symm.injective.nontrivial

/-- `SymQuandle.TrivialWith σ hσ` is finite whenever `X` is finite. -/
instance instFinite [Finite X] : Finite (TrivialWith σ hσ) :=
  Finite.of_equiv X (equiv σ hσ).symm

/-- `SymQuandle.TrivialWith σ hσ` carries a canonical `Fintype` structure whenever `X` does. -/
instance instFintype [Fintype X] : Fintype (TrivialWith σ hσ) :=
  Fintype.ofEquiv X (equiv σ hσ).symm

/-- `SymQuandle.TrivialWith σ hσ` carries decidable equality inherited from `X`. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (TrivialWith σ hσ) :=
  (equiv σ hσ).decidableEq

/-- Canonical symmetric quandle structure on `Quandle.SymQuandle.TrivialWith σ hσ`. -/
instance instSymmetricQuandle : SymmetricQuandle (TrivialWith σ hσ) where
  act _ y := y
  self_distrib := rfl
  invAct _ y := y
  left_inv _ _ := rfl
  right_inv _ _ := rfl
  fix := rfl
  symm x := ofVal (σ x.val)
  symm_symm' x := TrivialWith.ext (hσ x.val)
  symm_act' _ _ := rfl
  symm_act_eq_invAct' _ _ := rfl

@[simp, grind =] theorem act_eq (x y : TrivialWith σ hσ) : x ◃ y = y := rfl

@[simp, grind =] theorem invAct_eq (x y : TrivialWith σ hσ) : x ◃⁻¹ y = y := rfl

@[simp, grind =] theorem symm_eq (x : TrivialWith σ hσ) :
    SymmetricRack.symm x = ofVal (σ x.val) := rfl
end TrivialWith

/-- Two-element trivial symmetric quandle on `Bool` equipped with the fixed-point-free involution
`Bool.not`. -/
abbrev TrivialSwapBool : Type := TrivialWith Bool.not Bool.involutive_not
end SymQuandle

/-! ### Conjugation, Core, Additive Core, and Dihedral Symmetric Quandles -/

namespace Conj
/-- Group inversion `x ↦ x⁻¹` is a good involution on the conjugation quandle `Quandle.Conj G`. -/
theorem isGoodInvolution_inv (G : Type*) [Group G] :
    Rack.IsGoodInvolution (fun x : Conj G ↦ ((x : G)⁻¹ : Conj G)) := by
  refine ⟨fun x ↦ inv_inv (x : G), fun x y ↦ ?_, fun x y ↦ ?_⟩
  · change ((y : G) * (x : G) * (y : G)⁻¹)⁻¹ = (y : G) * (x : G)⁻¹ * (y : G)⁻¹; group
  · rw [conj_act_eq_conj, conj_invAct_eq]; group

/-- Canonical symmetric quandle structure on `Quandle.Conj G` with good involution `x ↦ x⁻¹`. -/
instance instSymmetricQuandle {G : Type*} [Group G] : SymmetricQuandle (Conj G) :=
  SymmetricQuandle.ofGoodInvolution (fun x : Conj G ↦ ((x : G)⁻¹ : Conj G))
    (isGoodInvolution_inv G)
end Conj

/-- Explicit formula for the good involution on `Quandle.Conj G`: `symm x = x⁻¹`. -/
@[simp, grind =] theorem conj_symm_eq {G : Type*} [Group G] (x : Conj G) :
    SymmetricRack.symm x = ((x : G)⁻¹ : Conj G) := rfl

namespace Core
/-- The identity map is a good involution on every core quandle `Quandle.Core G`, giving the
canonical symmetric quandle structure on `Quandle.Core G`. -/
instance instSymmetricQuandle {G : Type*} [Group G] : SymmetricQuandle (Core G) :=
  SymmetricQuandle.ofGoodInvolution _root_.id
    (Rack.isGoodInvolution_id_iff_isInvolutory.mpr Rack.isInvolutory_core)

/-- Evaluation of the canonical good involution on `Quandle.Core G`: `symm x = x`. -/
@[simp, grind =] theorem symm_eq {G : Type*} [Group G] (x : Core G) :
    SymmetricRack.symm x = x := rfl

/-- Left multiplication by `z : G` on `Quandle.Core G` is a good involution if and only if
`z ∈ Subgroup.center G` and `z ^ 2 = 1`. -/
theorem isGoodInvolution_mul_iff {G : Type*} [Group G] (z : G) :
    Rack.IsGoodInvolution (fun x : Core G ↦ ofVal (z * x.val)) ↔
      z ∈ Subgroup.center G ∧ z ^ 2 = 1 := by
  rw [Rack.isGoodInvolution_iff]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ?_, fun ⟨hz, hz2⟩ ↦ ?_⟩
  · have hz2 : z ^ 2 = 1 := by
      have h := congrArg val (h1 (ofVal 1))
      simpa only [val_ofVal, mul_one, sq] using h
    have hinv : z⁻¹ = z := inv_eq_of_mul_eq_one_left (by simpa only [sq] using hz2)
    refine ⟨Subgroup.mem_center_iff.mpr fun y ↦ ?_, hz2⟩
    have h := congrArg val (h2 (ofVal 1) (ofVal y))
    simp only [act_eq, val_ofVal, inv_one, mul_one, hinv] at h
    exact (mul_right_cancel ((mul_assoc z y y).trans h)).symm
  · have hzc : ∀ g : G, g * z = z * g := Subgroup.mem_center_iff.mp hz
    have hzsq : z * z = 1 := by simpa only [sq] using hz2
    have hinv : z⁻¹ = z := inv_eq_of_mul_eq_one_left hzsq
    refine ⟨fun x ↦ Core.ext ?_, fun x y ↦ Core.ext ?_, fun x y ↦ Core.ext ?_⟩
    · simp only [← mul_assoc, hzsq, one_mul]
    · simp only [act_eq, val_ofVal, mul_inv_rev, hinv]
      calc z * (y.val * x.val⁻¹ * y.val) = (z * y.val) * x.val⁻¹ * y.val := by group
        _ = (y.val * z) * x.val⁻¹ * y.val := by rw [hzc y.val]
        _ = y.val * (x.val⁻¹ * z) * y.val := by rw [mul_assoc y.val z x.val⁻¹, ← hzc x.val⁻¹]
    · simp only [act_eq, invAct_eq, val_ofVal]
      calc z * y.val * x.val⁻¹ * (z * y.val) = z * y.val * (x.val⁻¹ * z) * y.val := by group
        _ = z * y.val * (z * x.val⁻¹) * y.val := by rw [hzc x.val⁻¹]
        _ = z * (y.val * z) * x.val⁻¹ * y.val := by group
        _ = (z * z) * y.val * x.val⁻¹ * y.val := by rw [hzc y.val]; group
        _ = y.val * x.val⁻¹ * y.val := by rw [hzsq, one_mul]

/-- Left multiplication by a central involution `z` (`z ∈ Subgroup.center G` and `z ^ 2 = 1`) is a
good involution on `Quandle.Core G`. -/
theorem isGoodInvolution_mul_central {G : Type*} [Group G] {z : G}
    (hz : z ∈ Subgroup.center G) (hz2 : z ^ 2 = 1) :
    Rack.IsGoodInvolution (fun x : Core G ↦ ofVal (z * x.val)) :=
  (isGoodInvolution_mul_iff z).mpr ⟨hz, hz2⟩

/-- Symmetric quandle structure on `Quandle.Core G` with good involution given by left
multiplication by a central involution `z` (`z ∈ Subgroup.center G` and `z ^ 2 = 1`). -/
@[instance_reducible]
def ofCentralMul {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G) (hz2 : z ^ 2 = 1) :
    SymmetricQuandle (Core G) :=
  SymmetricQuandle.ofGoodInvolution (fun x : Core G ↦ ofVal (z * x.val))
    (isGoodInvolution_mul_central hz hz2)

/-- Evaluation of `SymmetricRack.symm` under `Quandle.Core.ofCentralMul hz hz2`. -/
@[simp] theorem ofCentralMul_symm {G : Type*} [Group G] {z : G} (hz : z ∈ Subgroup.center G)
    (hz2 : z ^ 2 = 1) (x : Core G) :
    @SymmetricRack.symm (Core G) (ofCentralMul hz hz2).toSymmetricRack x = ofVal (z * x.val) :=
  rfl
end Core

namespace AddCore
/-- Canonical symmetric quandle structure on `Quandle.AddCore A` with good involution `_root_.id`.
-/
instance instSymmetricQuandle {A : Type*} [AddGroup A] : SymmetricQuandle (AddCore A) :=
  SymmetricQuandle.ofGoodInvolution _root_.id
    (Rack.isGoodInvolution_id_iff_isInvolutory.mpr Rack.isInvolutory_addCore)

/-- Evaluation of the canonical good involution on `Quandle.AddCore A`: `symm x = x`. -/
@[simp, grind =] theorem symm_eq {A : Type*} [AddGroup A] (x : AddCore A) :
    SymmetricRack.symm x = x := rfl
end AddCore

namespace Dihedral
/-- Canonical symmetric quandle structure on `Quandle.Dihedral n` with good involution
`_root_.id`. -/
instance instSymmetricQuandle (n : ℕ) : SymmetricQuandle (Dihedral n) :=
  SymmetricQuandle.ofGoodInvolution _root_.id
    (Rack.isGoodInvolution_id_iff_isInvolutory.mpr (isInvolutory_dihedral n))

/-- Evaluation of the canonical good involution on `Quandle.Dihedral n`: `symm x = x`. -/
@[simp, grind =] theorem symm_eq {n : ℕ} (x : Dihedral n) : SymmetricRack.symm x = x := rfl
end Dihedral

/-! ### `[Nontrivial]` Non-Vacuity and Sharpness Witnesses -/

/-- On `Quandle.Conj (Equiv.Perm (Fin 3))`, the identity map is not a good involution because the
conjugation quandle of `S₃` is not involutory. -/
theorem not_isGoodInvolution_id_conj_perm_fin3 :
    ¬ Rack.IsGoodInvolution
        (_root_.id : Conj (Equiv.Perm (Fin 3)) → Conj (Equiv.Perm (Fin 3))) := by
  rw [Rack.isGoodInvolution_id_iff_isInvolutory]
  exact not_isInvolutory_conj_perm_fin3

/-- The canonical good involution `x ↦ x⁻¹` on `Quandle.Conj (Equiv.Perm (Fin 3))` is not the
identity map. -/
theorem symm_ne_id_conj_perm_fin3 :
    (SymmetricRack.symm : Conj (Equiv.Perm (Fin 3)) → Conj (Equiv.Perm (Fin 3))) ≠ _root_.id :=
  fun h ↦ not_isGoodInvolution_id_conj_perm_fin3 (h ▸ SymmetricRack.isGoodInvolution _)

/-- Non-vacuity and sharpness witness: `Conj (Equiv.Perm (Fin 3))` is a `[Nontrivial]`
non-involutory symmetric quandle for which `_root_.id` fails to be a good involution and
`symm ≠ id`. -/
theorem exists_nontrivial_not_isInvolutory_symm_ne_id :
    ∃ (Q : Type) (_ : SymmetricQuandle Q) (_ : Nontrivial Q),
      ¬ Rack.IsInvolutory Q ∧
        ¬ Rack.IsGoodInvolution (_root_.id : Q → Q) ∧
        (SymmetricRack.symm : Q → Q) ≠ _root_.id :=
  ⟨Conj (Equiv.Perm (Fin 3)), inferInstance, inferInstance,
    not_isInvolutory_conj_perm_fin3,
    not_isGoodInvolution_id_conj_perm_fin3,
    symm_ne_id_conj_perm_fin3⟩

/-- Sharpness witness: there exists a `[Nontrivial]` quandle (`Alexander (ZMod 5) (ZMod 5) 2`)
admitting no good involution whatsoever, so `Quandle.SymmetricQuandle` is strictly stronger than
`Quandle`. -/
theorem exists_nontrivial_quandle_no_goodInvolution :
    ∃ (Q : Type) (_ : _root_.Quandle Q) (_ : Nontrivial Q),
      ¬ ∃ symm : Q → Q, Rack.IsGoodInvolution symm := by
  have : Fact (1 < 5) := ⟨by decide⟩
  let t : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  refine ⟨Alexander (ZMod 5) (ZMod 5) t, inferInstance, inferInstance, ?_⟩
  rintro ⟨σ, hσ⟩
  have h0 : (σ (.ofVal 0) ◃ (.ofVal 0 : Alexander (ZMod 5) (ZMod 5) t)).val =
      ((.ofVal 0 : Alexander (ZMod 5) (ZMod 5) t) ◃⁻¹ .ofVal 0).val :=
    congrArg Alexander.val (hσ.symm_act_eq_invAct (.ofVal 0) (.ofVal 0))
  have h1 : (σ (.ofVal 0) ◃ (.ofVal 1 : Alexander (ZMod 5) (ZMod 5) t)).val =
      ((.ofVal 0 : Alexander (ZMod 5) (ZMod 5) t) ◃⁻¹ .ofVal 1).val :=
    congrArg Alexander.val (hσ.symm_act_eq_invAct (.ofVal 1) (.ofVal 0))
  simp only [Alexander.act_eq, Alexander.invAct_eq, Alexander.val_ofVal, smul_eq_mul, mul_zero,
    zero_add, mul_one, add_zero] at h0 h1
  have hti : (↑t⁻¹ : ZMod 5) = 3 := rfl
  rw [hti] at h1
  have hz : (σ (.ofVal 0)).val = 0 := by
    have hmul : ∀ a : ZMod 5, (1 - (2 : ZMod 5)) * a = 0 → a = 0 := by decide
    exact hmul _ h0
  rw [hz, mul_zero, add_zero] at h1
  exact absurd h1 (by decide)

namespace SymQuandle
/-- `Quandle.SymQuandle.TrivialSwapBool` is a trivial shelf (`x ◃ y = y`). -/
theorem trivialSwapBool_isTrivial : Shelf.IsTrivial TrivialSwapBool := fun _ _ ↦ rfl

/-- The good involution on `Quandle.SymQuandle.TrivialSwapBool` has no fixed points. -/
theorem trivialSwapBool_symm_ne (x : TrivialSwapBool) : SymmetricRack.symm x ≠ x := by
  intro h
  have hv := congrArg TrivialWith.val h
  cases hx : x.val <;> simp only [TrivialWith.symm_eq, hx] at hv <;> exact Bool.noConfusion hv

/-- `Quandle.SymQuandle.TrivialSwapBool` does not have a trivial good involution, even though it
is an involutory quandle. -/
theorem not_isTrivialSymm_trivialSwapBool : ¬ SymmetricRack.IsTrivialSymm TrivialSwapBool :=
  fun h ↦ trivialSwapBool_symm_ne (.ofVal false) (h _)

/-- Non-vacuity and sharpness witness: `Quandle.SymQuandle.TrivialSwapBool` is a `[Nontrivial]`
trivial symmetric quandle whose good involution is fixed-point-free (so `Rack.IsInvolutory` does
not imply `Quandle.SymmetricRack.IsTrivialSymm`). -/
theorem exists_nontrivial_isTrivial_symm_ne :
    ∃ (Q : Type) (_ : SymmetricQuandle Q) (_ : Nontrivial Q),
      Shelf.IsTrivial Q ∧ ¬ SymmetricRack.IsTrivialSymm Q ∧ ∀ x : Q, SymmetricRack.symm x ≠ x :=
  ⟨TrivialSwapBool, inferInstance, inferInstance,
    trivialSwapBool_isTrivial, not_isTrivialSymm_trivialSwapBool, trivialSwapBool_symm_ne⟩
end SymQuandle

end Quandle

end
