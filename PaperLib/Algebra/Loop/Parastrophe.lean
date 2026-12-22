module

public import PaperLib.Algebra.Loop.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring

/-!
# Quasigroup Parastrophes, Subquasigroups, Normal Congruences, and Distributive Quasigroups

Foundational theory of subgroupoids, subquasigroups, normal congruences, normal subquasigroups,
quotient quasigroups, the five parastrophes (conjugates) of a quasigroup, and distributive
quasigroups (idempotence, translation automorphisms, flexibility, parastrophe invariance, empty
left and right nuclei for nontrivial distributive quasigroups, coset subquasigroups and normality,
and distributivity of quotients).

## Main declarations

- `Quasigroup.IsSubgroupoid`, `Quasigroup.IsSubquasigroup`,
  `Quasigroup.IsSubquasigroup.toSubgroupoid`, `Quasigroup.IsSubquasigroup.quasigroup`,
  `Quasigroup.loop_isSubloop_iff`, `Quasigroup.group_isSubloop_tfae`:
  subgroupoids, subquasigroups, and characterizations for loops and groups.
- `Quasigroup.IsNormalCongruence`, `Quasigroup.IsNormalSubquasigroup`,
  `Quasigroup.normalSetoid`, `Quasigroup.Quotient`, `Quasigroup.Quotient.instQuasigroup`,
  `Quasigroup.Quotient.equivLeftCosets`, `Quasigroup.Quotient.equivRightCosets`:
  normal congruence relations, normal subquasigroups, quotient quasigroups, and coset bijections.
- `Quasigroup.ParastropheLdiv`, `Quasigroup.ParastropheRdiv`, `Quasigroup.ParastropheOp`,
  `Quasigroup.ParastropheOpRdiv`, `Quasigroup.ParastropheOpLdiv`,
  `Quasigroup.isSubquasigroup_parastropheLdiv_iff`,
  `Quasigroup.isSubquasigroup_parastropheRdiv_iff`,
  `Quasigroup.isSubquasigroup_parastropheOp_iff`,
  `Quasigroup.isSubquasigroup_parastropheOpRdiv_iff`,
  `Quasigroup.isSubquasigroup_parastropheOpLdiv_iff`:
  the five parastrophes of a quasigroup and subquasigroup invariance.
- `Quasigroup.IsLeftDistributive`, `Quasigroup.IsRightDistributive`, `Quasigroup.IsDistributive`,
  `Quasigroup.IsDistributive.mul_self`, `Quasigroup.IsDistributive.leftMulEquiv`,
  `Quasigroup.IsDistributive.rightMulEquiv`, `Quasigroup.IsDistributive.flexible`,
  `Quasigroup.isDistributive_parastropheLdiv`, `Quasigroup.isDistributive_parastropheRdiv`,
  `Quasigroup.isDistributive_parastropheOp`, `Quasigroup.isDistributive_parastropheOpRdiv`,
  `Quasigroup.isDistributive_parastropheOpLdiv`, `Quasigroup.leftNucleus`,
  `Quasigroup.rightNucleus`, `Quasigroup.IsDistributive.leftNucleus_eq_empty`,
  `Quasigroup.IsDistributive.rightNucleus_eq_empty`, `Quasigroup.leftCoset`,
  `Quasigroup.rightCoset`, `Quasigroup.IsDistributive.isSubquasigroup_leftCoset`,
  `Quasigroup.IsDistributive.isSubquasigroup_rightCoset`,
  `Quasigroup.IsDistributive.leftCosetMulEquiv`, `Quasigroup.IsDistributive.rightCosetMulEquiv`,
  `Quasigroup.IsDistributive.isNormalSubquasigroup_leftCoset`,
  `Quasigroup.IsDistributive.isNormalSubquasigroup_rightCoset`,
  `Quasigroup.IsDistributive.isDistributive_quotient`:
  distributive quasigroups, nuclei, cosets, and quotients.
- `Quasigroup.MidpointZMod3`, `Quasigroup.AffineGF4`:
  concrete finite `[Nontrivial]` commutative and non-commutative distributive quasigroup witnesses.

## References

* Anthony Oyem, Temitope Gbolahan Jaiyeola, *Parastrophes and Cosets of Soft Quasigroups*,
  arXiv:2207.06582 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Quasigroup

/-! ### Subgroupoids, Subquasigroups, Normal Congruences, and Quotients -/

section Subquasigroup

/-- Left coset `x * H = {x * h | h ∈ H}` of a subset `H` in a magma `Q`. -/
def leftCoset {Q : Type*} [Mul Q] (x : Q) (H : Set Q) : Set Q :=
  (fun h ↦ x * h) '' H

/-- Right coset `H * x = {h * x | h ∈ H}` of a subset `H` in a magma `Q`. -/
def rightCoset {Q : Type*} [Mul Q] (H : Set Q) (x : Q) : Set Q :=
  (fun h ↦ h * x) '' H

/-- A nonempty subset `H` of a magma `(Q, *)` is a *subgroupoid* if it is closed under
multiplication. -/
def IsSubgroupoid (Q : Type*) [Mul Q] (H : Set Q) : Prop :=
  H.Nonempty ∧ ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H

/-- A nonempty subset `H` of a quasigroup `(Q, *, ldiv, rdiv)` is a *subquasigroup* if it is
closed under multiplication, left division, and right division. -/
def IsSubquasigroup (Q : Type*) [Quasigroup Q] (H : Set Q) : Prop :=
  H.Nonempty ∧
  (∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H) ∧
  (∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → ldiv x y ∈ H) ∧
  (∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → rdiv x y ∈ H)

@[simp, grind =]
theorem isSubgroupoid_iff {Q : Type*} [Mul Q] {H : Set Q} :
    IsSubgroupoid Q H ↔ H.Nonempty ∧ ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H := Iff.rfl

@[simp, grind =]
theorem isSubquasigroup_iff {Q : Type*} [Quasigroup Q] {H : Set Q} :
    IsSubquasigroup Q H ↔
      H.Nonempty ∧
      (∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H) ∧
      (∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → ldiv x y ∈ H) ∧
      (∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → rdiv x y ∈ H) := Iff.rfl

/-- Every subquasigroup is a subgroupoid. -/
theorem IsSubquasigroup.toSubgroupoid {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : IsSubquasigroup Q H) : IsSubgroupoid Q H :=
  ⟨hH.1, hH.2.1⟩

/-- The whole carrier `Set.univ` of a nonempty quasigroup is a subquasigroup. -/
theorem isSubquasigroup_univ (Q : Type*) [Quasigroup Q] [Nonempty Q] :
    IsSubquasigroup Q Set.univ :=
  ⟨Set.univ_nonempty, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- A subquasigroup `H` of `Q` inherits a canonical `Quasigroup` structure on the subtype `H`. -/
@[instance_reducible]
def IsSubquasigroup.quasigroup {Q : Type*} [Quasigroup Q] {H : Set Q}
    (hH : IsSubquasigroup Q H) : Quasigroup H where
  mul x y := ⟨x.val * y.val, hH.2.1 x.property y.property⟩
  ldiv x y := ⟨ldiv x.val y.val, hH.2.2.1 x.property y.property⟩
  rdiv x y := ⟨rdiv x.val y.val, hH.2.2.2 x.property y.property⟩
  mul_ldiv_cancel x y := Subtype.ext (mul_ldiv_cancel x.val y.val)
  ldiv_mul_cancel x y := Subtype.ext (ldiv_mul_cancel x.val y.val)
  rdiv_mul_cancel x y := Subtype.ext (rdiv_mul_cancel x.val y.val)
  mul_rdiv_cancel x y := Subtype.ext (mul_rdiv_cancel x.val y.val)

/-- In a loop `L`, a subset `H` is a subloop if and only if `H` is a subquasigroup containing
`1`. -/
theorem loop_isSubloop_iff {L : Type*} [Loop L] {H : Set L} :
    Loop.IsSubloop H ↔ IsSubquasigroup L H ∧ (1 : L) ∈ H := by
  constructor
  · intro hH
    exact ⟨⟨⟨1, hH.one_mem⟩, hH.2.1, hH.2.2.1, hH.2.2.2⟩, hH.one_mem⟩
  · rintro ⟨hH, h1⟩
    exact ⟨h1, hH.2.1, hH.2.2.1, hH.2.2.2⟩

/-- An equivalence relation `r` on a quasigroup `Q` is a *normal congruence* if it is a
two-sided congruence (`r a b → r c d → r (a * c) (b * d)`) satisfying left and right
cancellation (`r (c * a) (c * b) → r a b` and `r (a * c) (b * c) → r a b`). -/
def IsNormalCongruence {Q : Type*} [Quasigroup Q] (r : Q → Q → Prop) : Prop :=
  Equivalence r ∧
  (∀ ⦃a b c : Q⦄, r (c * a) (c * b) → r a b) ∧
  (∀ ⦃a b c : Q⦄, r (a * c) (b * c) → r a b) ∧
  (∀ ⦃a b c d : Q⦄, r a b → r c d → r (a * c) (b * d))

/-- A subset `H` of a quasigroup `Q` is a *normal subquasigroup* if `H` is a subquasigroup that
arises as an equivalence class of some normal congruence on `Q`. -/
def IsNormalSubquasigroup (Q : Type*) [Quasigroup Q] (H : Set Q) : Prop :=
  IsSubquasigroup Q H ∧ ∃ r : Q → Q → Prop, IsNormalCongruence r ∧ ∃ e : Q, H = {x : Q | r x e}

/-- The setoid associated to a normal congruence `r` on `Q`. -/
def normalSetoid {Q : Type*} [Quasigroup Q] {r : Q → Q → Prop} (hr : IsNormalCongruence r) :
    Setoid Q where
  r := r
  iseqv := hr.1

/-- The quotient of a quasigroup `Q` by a normal congruence `r`. -/
def Quotient {Q : Type*} [Quasigroup Q] {r : Q → Q → Prop} (hr : IsNormalCongruence r) :
    Type _ :=
  _root_.Quotient (normalSetoid hr)

namespace Quotient

variable {Q : Type*} [Quasigroup Q] {r : Q → Q → Prop} (hr : IsNormalCongruence r)
include hr

/-- Canonical projection from `Q` to `Quasigroup.Quotient hr`. -/
def mk (x : Q) : Quotient hr :=
  _root_.Quotient.mk (normalSetoid hr) x

theorem sound {x y : Q} (h : r x y) : mk hr x = mk hr y :=
  _root_.Quotient.sound h

theorem exact {x y : Q} (h : mk hr x = mk hr y) : r x y :=
  _root_.Quotient.exact h

/-- A normal congruence respects left division. -/
theorem ldiv_rel {a b c d : Q} (hab : r a b) (hcd : r c d) : r (ldiv a c) (ldiv b d) := by
  apply hr.2.1 (c := a)
  have h1 : r (a * ldiv a c) c := by rw [mul_ldiv_cancel]; exact hr.1.refl c
  have h2 : r (b * ldiv b d) d := by rw [mul_ldiv_cancel]; exact hr.1.refl d
  have h3 : r (a * ldiv b d) (b * ldiv b d) := hr.2.2.2 hab (hr.1.refl _)
  exact hr.1.trans h1 (hr.1.trans hcd (hr.1.symm (hr.1.trans h3 h2)))

/-- A normal congruence respects right division. -/
theorem rdiv_rel {a b c d : Q} (hab : r a b) (hcd : r c d) : r (rdiv a c) (rdiv b d) := by
  apply hr.2.2.1 (c := c)
  have h1 : r (rdiv a c * c) a := by rw [rdiv_mul_cancel]; exact hr.1.refl a
  have h2 : r (rdiv b d * d) b := by rw [rdiv_mul_cancel]; exact hr.1.refl b
  have h3 : r (rdiv b d * c) (rdiv b d * d) := hr.2.2.2 (hr.1.refl _) hcd
  exact hr.1.trans h1 (hr.1.trans hab (hr.1.symm (hr.1.trans h3 h2)))

/-- The quotient of a quasigroup by a normal congruence carries a canonical `Quasigroup`
structure. -/
instance instQuasigroup : Quasigroup (Quotient hr) where
  mul := _root_.Quotient.map₂ (· * ·) fun _ _ hab _ _ hcd ↦ hr.2.2.2 hab hcd
  ldiv := _root_.Quotient.map₂ ldiv fun _ _ hab _ _ hcd ↦ ldiv_rel hr hab hcd
  rdiv := _root_.Quotient.map₂ rdiv fun _ _ hab _ _ hcd ↦ rdiv_rel hr hab hcd
  mul_ldiv_cancel := _root_.Quotient.ind₂ fun x y ↦ congrArg (mk hr) (mul_ldiv_cancel x y)
  ldiv_mul_cancel := _root_.Quotient.ind₂ fun x y ↦ congrArg (mk hr) (ldiv_mul_cancel x y)
  rdiv_mul_cancel := _root_.Quotient.ind₂ fun x y ↦ congrArg (mk hr) (rdiv_mul_cancel x y)
  mul_rdiv_cancel := _root_.Quotient.ind₂ fun x y ↦ congrArg (mk hr) (mul_rdiv_cancel x y)

@[simp]
theorem mk_mul (x y : Q) : mk hr (x * y) = mk hr x * mk hr y := rfl

@[simp]
theorem mk_ldiv (x y : Q) : mk hr (ldiv x y) = ldiv (mk hr x) (mk hr y) := rfl

@[simp]
theorem mk_rdiv (x y : Q) : mk hr (rdiv x y) = rdiv (mk hr x) (mk hr y) := rfl

/-- When `H = {x | r x e}` is an equivalence class of a normal congruence `r`, the left coset
`x * H` coincides with the equivalence class of `x * e`. -/
theorem leftCoset_eq_class {H : Set Q} {e : Q} (hH : H = {x : Q | r x e}) (x : Q) :
    leftCoset x H = {z : Q | r z (x * e)} := by
  ext z
  simp only [leftCoset, Set.mem_image, hH, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact hr.2.2.2 (hr.1.refl x) hh
  · intro hz
    refine ⟨ldiv x z, ?_, mul_ldiv_cancel x z⟩
    apply hr.2.1 (c := x)
    rw [mul_ldiv_cancel]
    exact hz

/-- When `H = {x | r x e}` is an equivalence class of a normal congruence `r`, the right coset
`H * x` coincides with the equivalence class of `e * x`. -/
theorem rightCoset_eq_class {H : Set Q} {e : Q} (hH : H = {x : Q | r x e}) (x : Q) :
    rightCoset H x = {z : Q | r z (e * x)} := by
  ext z
  simp only [rightCoset, Set.mem_image, hH, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact hr.2.2.2 hh (hr.1.refl x)
  · intro hz
    refine ⟨rdiv z x, ?_, rdiv_mul_cancel z x⟩
    apply hr.2.2.1 (c := x)
    rw [rdiv_mul_cancel]
    exact hz

/-- Canonical bijection between `Quasigroup.Quotient hr` and the set of left cosets
`Set.range (fun x : Q ↦ leftCoset x H)` when `H = {x | r x e}`. -/
noncomputable def equivLeftCosets {H : Set Q} {e : Q} (hH : H = {x : Q | r x e}) :
    Quotient hr ≃ Set.range (fun x : Q ↦ leftCoset x H) where
  toFun := _root_.Quotient.lift (fun z ↦ ⟨leftCoset (rdiv z e) H, ⟨rdiv z e, rfl⟩⟩) fun a b hab ↦ by
    apply Subtype.ext
    dsimp only
    rw [leftCoset_eq_class hr hH, leftCoset_eq_class hr hH, rdiv_mul_cancel, rdiv_mul_cancel]
    ext w
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ hr.1.trans h hab, fun h ↦ hr.1.trans h (hr.1.symm hab)⟩
  invFun c := mk hr (c.property.choose * e)
  left_inv := _root_.Quotient.ind fun z ↦ by
    let p : leftCoset (rdiv z e) H ∈ Set.range fun x : Q ↦ leftCoset x H := ⟨rdiv z e, rfl⟩
    change mk hr (p.choose * e) = mk hr z
    have hp : leftCoset p.choose H = leftCoset (rdiv z e) H := p.choose_spec
    generalize p.choose = x at hp ⊢
    rw [leftCoset_eq_class hr hH, leftCoset_eq_class hr hH, rdiv_mul_cancel] at hp
    apply sound hr
    have hmem : x * e ∈ {w : Q | r w z} := by
      rw [← hp]
      exact hr.1.refl _
    exact hmem
  right_inv c := by
    apply Subtype.ext
    change leftCoset (rdiv (c.property.choose * e) e) H = c.val
    rw [mul_rdiv_cancel]
    exact c.property.choose_spec

/-- Canonical bijection between `Quasigroup.Quotient hr` and the set of right cosets
`Set.range (fun x : Q ↦ rightCoset H x)` when `H = {x | r x e}`. -/
noncomputable def equivRightCosets {H : Set Q} {e : Q} (hH : H = {x : Q | r x e}) :
    Quotient hr ≃ Set.range (fun x : Q ↦ rightCoset H x) where
  toFun := _root_.Quotient.lift
      (fun z ↦ ⟨rightCoset H (ldiv e z), ⟨ldiv e z, rfl⟩⟩) fun a b hab ↦ by
    apply Subtype.ext
    dsimp only
    rw [rightCoset_eq_class hr hH, rightCoset_eq_class hr hH, mul_ldiv_cancel, mul_ldiv_cancel]
    ext w
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ hr.1.trans h hab, fun h ↦ hr.1.trans h (hr.1.symm hab)⟩
  invFun c := mk hr (e * c.property.choose)
  left_inv := _root_.Quotient.ind fun z ↦ by
    let p : rightCoset H (ldiv e z) ∈ Set.range fun x : Q ↦ rightCoset H x := ⟨ldiv e z, rfl⟩
    change mk hr (e * p.choose) = mk hr z
    have hp : rightCoset H p.choose = rightCoset H (ldiv e z) := p.choose_spec
    generalize p.choose = x at hp ⊢
    rw [rightCoset_eq_class hr hH, rightCoset_eq_class hr hH, mul_ldiv_cancel] at hp
    apply sound hr
    have hmem : e * x ∈ {w : Q | r w z} := by
      rw [← hp]
      exact hr.1.refl _
    exact hmem
  right_inv c := by
    apply Subtype.ext
    change rightCoset H (ldiv e (e * c.property.choose)) = c.val
    rw [ldiv_mul_cancel]
    exact c.property.choose_spec

end Quotient

end Subquasigroup

/-! ### Five Parastrophes of a Quasigroup -/

section Parastrophes

/-- First parastrophe `(Q, \)` of a quasigroup `(Q, *)`, with multiplication `x *₁ y = ldiv x y`
(`x * z = y`). -/
@[ext] structure ParastropheLdiv (Q : Type*) where
  /-- Underlying element of `Q`. -/
  val : Q

/-- Second parastrophe `(Q, /)` of a quasigroup `(Q, *)`, with multiplication `x *₂ y = rdiv x y`
(`z * y = x`). -/
@[ext] structure ParastropheRdiv (Q : Type*) where
  /-- Underlying element of `Q`. -/
  val : Q

/-- Third parastrophe `(Q, ⊛)` of a quasigroup `(Q, *)`, with opposite multiplication
`x *₃ y = y * x`. -/
@[ext] structure ParastropheOp (Q : Type*) where
  /-- Underlying element of `Q`. -/
  val : Q

/-- Fourth parastrophe `(Q, //)` of a quasigroup `(Q, *)`, with opposite right division
`x *₄ y = rdiv y x` (`z * x = y`). -/
@[ext] structure ParastropheOpRdiv (Q : Type*) where
  /-- Underlying element of `Q`. -/
  val : Q

/-- Fifth parastrophe `(Q, \\)` of a quasigroup `(Q, *)`, with opposite left division
`x *₅ y = ldiv y x` (`y * z = x`). -/
@[ext] structure ParastropheOpLdiv (Q : Type*) where
  /-- Underlying element of `Q`. -/
  val : Q

/-- Canonical bijection between `Q` and `ParastropheLdiv Q`. -/
def equivParastropheLdiv (Q : Type*) : Q ≃ ParastropheLdiv Q where
  toFun := ParastropheLdiv.mk
  invFun := ParastropheLdiv.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bijection between `Q` and `ParastropheRdiv Q`. -/
def equivParastropheRdiv (Q : Type*) : Q ≃ ParastropheRdiv Q where
  toFun := ParastropheRdiv.mk
  invFun := ParastropheRdiv.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bijection between `Q` and `ParastropheOp Q`. -/
def equivParastropheOp (Q : Type*) : Q ≃ ParastropheOp Q where
  toFun := ParastropheOp.mk
  invFun := ParastropheOp.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bijection between `Q` and `ParastropheOpRdiv Q`. -/
def equivParastropheOpRdiv (Q : Type*) : Q ≃ ParastropheOpRdiv Q where
  toFun := ParastropheOpRdiv.mk
  invFun := ParastropheOpRdiv.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical bijection between `Q` and `ParastropheOpLdiv Q`. -/
def equivParastropheOpLdiv (Q : Type*) : Q ≃ ParastropheOpLdiv Q where
  toFun := ParastropheOpLdiv.mk
  invFun := ParastropheOpLdiv.val
  left_inv _ := rfl
  right_inv _ := rfl

section Instances

variable {Q : Type*} [Quasigroup Q]

/-- Quasigroup structure on the left-division parastrophe `(Q, \)`. -/
instance ParastropheLdiv.instQuasigroup : Quasigroup (ParastropheLdiv Q) where
  mul x y := ⟨ldiv x.val y.val⟩
  ldiv x y := ⟨x.val * y.val⟩
  rdiv x y := ⟨rdiv y.val x.val⟩
  mul_ldiv_cancel x y := ParastropheLdiv.ext (ldiv_mul_cancel x.val y.val)
  ldiv_mul_cancel x y := ParastropheLdiv.ext (mul_ldiv_cancel x.val y.val)
  rdiv_mul_cancel x y := ParastropheLdiv.ext (ldiv_eq_iff.mpr (rdiv_mul_cancel y.val x.val))
  mul_rdiv_cancel x y := ParastropheLdiv.ext (rdiv_eq_iff.mpr (mul_ldiv_cancel x.val y.val))

/-- Quasigroup structure on the right-division parastrophe `(Q, /)`. -/
instance ParastropheRdiv.instQuasigroup : Quasigroup (ParastropheRdiv Q) where
  mul x y := ⟨rdiv x.val y.val⟩
  ldiv x y := ⟨ldiv y.val x.val⟩
  rdiv x y := ⟨x.val * y.val⟩
  mul_ldiv_cancel x y := ParastropheRdiv.ext (rdiv_eq_iff.mpr (mul_ldiv_cancel y.val x.val))
  ldiv_mul_cancel x y := ParastropheRdiv.ext (ldiv_eq_iff.mpr (rdiv_mul_cancel x.val y.val))
  rdiv_mul_cancel x y := ParastropheRdiv.ext (mul_rdiv_cancel x.val y.val)
  mul_rdiv_cancel x y := ParastropheRdiv.ext (rdiv_mul_cancel x.val y.val)

/-- Quasigroup structure on the opposite-multiplication parastrophe `(Q, ⊛)`. -/
instance ParastropheOp.instQuasigroup : Quasigroup (ParastropheOp Q) where
  mul x y := ⟨y.val * x.val⟩
  ldiv x y := ⟨rdiv y.val x.val⟩
  rdiv x y := ⟨ldiv y.val x.val⟩
  mul_ldiv_cancel x y := ParastropheOp.ext (rdiv_mul_cancel y.val x.val)
  ldiv_mul_cancel x y := ParastropheOp.ext (mul_rdiv_cancel y.val x.val)
  rdiv_mul_cancel x y := ParastropheOp.ext (mul_ldiv_cancel y.val x.val)
  mul_rdiv_cancel x y := ParastropheOp.ext (ldiv_mul_cancel y.val x.val)

/-- Quasigroup structure on the opposite-right-division parastrophe `(Q, //)`. -/
instance ParastropheOpRdiv.instQuasigroup : Quasigroup (ParastropheOpRdiv Q) where
  mul x y := ⟨rdiv y.val x.val⟩
  ldiv x y := ⟨y.val * x.val⟩
  rdiv x y := ⟨ldiv x.val y.val⟩
  mul_ldiv_cancel x y := ParastropheOpRdiv.ext (mul_rdiv_cancel y.val x.val)
  ldiv_mul_cancel x y := ParastropheOpRdiv.ext (rdiv_mul_cancel y.val x.val)
  rdiv_mul_cancel x y := ParastropheOpRdiv.ext (rdiv_eq_iff.mpr (mul_ldiv_cancel x.val y.val))
  mul_rdiv_cancel x y := ParastropheOpRdiv.ext (ldiv_eq_iff.mpr (rdiv_mul_cancel y.val x.val))

/-- Quasigroup structure on the opposite-left-division parastrophe `(Q, \\)`. -/
instance ParastropheOpLdiv.instQuasigroup : Quasigroup (ParastropheOpLdiv Q) where
  mul x y := ⟨ldiv y.val x.val⟩
  ldiv x y := ⟨rdiv x.val y.val⟩
  rdiv x y := ⟨y.val * x.val⟩
  mul_ldiv_cancel x y := ParastropheOpLdiv.ext (ldiv_eq_iff.mpr (rdiv_mul_cancel x.val y.val))
  ldiv_mul_cancel x y := ParastropheOpLdiv.ext (rdiv_eq_iff.mpr (mul_ldiv_cancel y.val x.val))
  rdiv_mul_cancel x y := ParastropheOpLdiv.ext (ldiv_mul_cancel y.val x.val)
  mul_rdiv_cancel x y := ParastropheOpLdiv.ext (mul_ldiv_cancel y.val x.val)

@[simp] theorem parastropheLdiv_mul (x y : ParastropheLdiv Q) :
    (x * y).val = ldiv x.val y.val := rfl

@[simp] theorem parastropheLdiv_ldiv (x y : ParastropheLdiv Q) :
    (ldiv x y).val = x.val * y.val := rfl

@[simp] theorem parastropheLdiv_rdiv (x y : ParastropheLdiv Q) :
    (rdiv x y).val = rdiv y.val x.val := rfl

@[simp] theorem parastropheRdiv_mul (x y : ParastropheRdiv Q) :
    (x * y).val = rdiv x.val y.val := rfl

@[simp] theorem parastropheRdiv_ldiv (x y : ParastropheRdiv Q) :
    (ldiv x y).val = ldiv y.val x.val := rfl

@[simp] theorem parastropheRdiv_rdiv (x y : ParastropheRdiv Q) :
    (rdiv x y).val = x.val * y.val := rfl

@[simp] theorem parastropheOp_mul (x y : ParastropheOp Q) :
    (x * y).val = y.val * x.val := rfl

@[simp] theorem parastropheOp_ldiv (x y : ParastropheOp Q) :
    (ldiv x y).val = rdiv y.val x.val := rfl

@[simp] theorem parastropheOp_rdiv (x y : ParastropheOp Q) :
    (rdiv x y).val = ldiv y.val x.val := rfl

@[simp] theorem parastropheOpRdiv_mul (x y : ParastropheOpRdiv Q) :
    (x * y).val = rdiv y.val x.val := rfl

@[simp] theorem parastropheOpRdiv_ldiv (x y : ParastropheOpRdiv Q) :
    (ldiv x y).val = y.val * x.val := rfl

@[simp] theorem parastropheOpRdiv_rdiv (x y : ParastropheOpRdiv Q) :
    (rdiv x y).val = ldiv x.val y.val := rfl

@[simp] theorem parastropheOpLdiv_mul (x y : ParastropheOpLdiv Q) :
    (x * y).val = ldiv y.val x.val := rfl

@[simp] theorem parastropheOpLdiv_ldiv (x y : ParastropheOpLdiv Q) :
    (ldiv x y).val = rdiv x.val y.val := rfl

@[simp] theorem parastropheOpLdiv_rdiv (x y : ParastropheOpLdiv Q) :
    (rdiv x y).val = y.val * x.val := rfl

/-- A subset `H` of `Q` is a subquasigroup of `(Q, *)` if and only if its image in
`ParastropheLdiv Q` is a subquasigroup. -/
theorem isSubquasigroup_parastropheLdiv_iff {H : Set Q} :
    IsSubquasigroup (ParastropheLdiv Q) (ParastropheLdiv.mk '' H) ↔ IsSubquasigroup Q H := by
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨x, hx⟩, ?_, ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hldiv ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have h : z = a * b := congrArg ParastropheLdiv.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hmul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have h : z = ldiv a b := congrArg ParastropheLdiv.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hrdiv ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      have h : z = rdiv a b := congrArg ParastropheLdiv.val hzeq
      rwa [← h]
  · rintro ⟨⟨x, hx⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨⟨x⟩, ⟨x, hx, rfl⟩⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨ldiv a b, hldiv ha hb, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a * b, hmul ha hb, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨rdiv b a, hrdiv hb ha, rfl⟩

/-- A subset `H` of `Q` is a subquasigroup of `(Q, *)` if and only if its image in
`ParastropheRdiv Q` is a subquasigroup. -/
theorem isSubquasigroup_parastropheRdiv_iff {H : Set Q} :
    IsSubquasigroup (ParastropheRdiv Q) (ParastropheRdiv.mk '' H) ↔ IsSubquasigroup Q H := by
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨x, hx⟩, ?_, ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hrdiv ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have h : z = a * b := congrArg ParastropheRdiv.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hldiv ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      have h : z = ldiv a b := congrArg ParastropheRdiv.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hmul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have h : z = rdiv a b := congrArg ParastropheRdiv.val hzeq
      rwa [← h]
  · rintro ⟨⟨x, hx⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨⟨x⟩, ⟨x, hx, rfl⟩⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨rdiv a b, hrdiv ha hb, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨ldiv b a, hldiv hb ha, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨a * b, hmul ha hb, rfl⟩

/-- A subset `H` of `Q` is a subquasigroup of `(Q, *)` if and only if its image in
`ParastropheOp Q` is a subquasigroup. -/
theorem isSubquasigroup_parastropheOp_iff {H : Set Q} :
    IsSubquasigroup (ParastropheOp Q) (ParastropheOp.mk '' H) ↔ IsSubquasigroup Q H := by
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨x, hx⟩, ?_, ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hmul ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      have h : z = a * b := congrArg ParastropheOp.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hrdiv ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      have h : z = ldiv a b := congrArg ParastropheOp.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hldiv ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      have h : z = rdiv a b := congrArg ParastropheOp.val hzeq
      rwa [← h]
  · rintro ⟨⟨x, hx⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨⟨x⟩, ⟨x, hx, rfl⟩⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨b * a, hmul hb ha, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨rdiv b a, hrdiv hb ha, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨ldiv b a, hldiv hb ha, rfl⟩

/-- A subset `H` of `Q` is a subquasigroup of `(Q, *)` if and only if its image in
`ParastropheOpRdiv Q` is a subquasigroup. -/
theorem isSubquasigroup_parastropheOpRdiv_iff {H : Set Q} :
    IsSubquasigroup (ParastropheOpRdiv Q) (ParastropheOpRdiv.mk '' H) ↔ IsSubquasigroup Q H := by
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨x, hx⟩, ?_, ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hldiv ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      have h : z = a * b := congrArg ParastropheOpRdiv.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hrdiv ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have h : z = ldiv a b := congrArg ParastropheOpRdiv.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hmul ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      have h : z = rdiv a b := congrArg ParastropheOpRdiv.val hzeq
      rwa [← h]
  · rintro ⟨⟨x, hx⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨⟨x⟩, ⟨x, hx, rfl⟩⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨rdiv b a, hrdiv hb ha, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨b * a, hmul hb ha, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨ldiv a b, hldiv ha hb, rfl⟩

/-- A subset `H` of `Q` is a subquasigroup of `(Q, *)` if and only if its image in
`ParastropheOpLdiv Q` is a subquasigroup. -/
theorem isSubquasigroup_parastropheOpLdiv_iff {H : Set Q} :
    IsSubquasigroup (ParastropheOpLdiv Q) (ParastropheOpLdiv.mk '' H) ↔ IsSubquasigroup Q H := by
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨x, hx⟩, ?_, ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hrdiv ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      have h : z = a * b := congrArg ParastropheOpLdiv.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hmul ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩
      have h : z = ldiv a b := congrArg ParastropheOpLdiv.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hldiv ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have h : z = rdiv a b := congrArg ParastropheOpLdiv.val hzeq
      rwa [← h]
  · rintro ⟨⟨x, hx⟩, hmul, hldiv, hrdiv⟩
    refine ⟨⟨⟨x⟩, ⟨x, hx, rfl⟩⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨ldiv b a, hldiv hb ha, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨rdiv a b, hrdiv ha hb, rfl⟩
    · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      exact ⟨b * a, hmul hb ha, rfl⟩

/-- A nonempty subset `H` of a quasigroup `Q` is a subquasigroup if and only if `H`, its image in
`ParastropheRdiv Q`, and its image in `ParastropheLdiv Q` are subgroupoids. -/
theorem isSubquasigroup_iff_subgroupoids {H : Set Q} :
    IsSubquasigroup Q H ↔
      IsSubgroupoid Q H ∧
      IsSubgroupoid (ParastropheRdiv Q) (ParastropheRdiv.mk '' H) ∧
      IsSubgroupoid (ParastropheLdiv Q) (ParastropheLdiv.mk '' H) := by
  constructor
  · intro hH
    exact ⟨hH.toSubgroupoid,
      (isSubquasigroup_parastropheRdiv_iff.mpr hH).toSubgroupoid,
      (isSubquasigroup_parastropheLdiv_iff.mpr hH).toSubgroupoid⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1.1, h1.2, ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := h3.2 ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have h : z = ldiv a b := congrArg ParastropheLdiv.val hzeq
      rwa [← h]
    · intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := h2.2 ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      have h : z = rdiv a b := congrArg ParastropheRdiv.val hzeq
      rwa [← h]

/-- For a nonempty subset `H` of a group `G`, the following are equivalent:
1. `H` is a subloop of `G`.
2. `H` is the underlying set of a subgroup of `G`.
3. `H` is a subgroupoid of the right-division parastrophe `(G, /)`.
4. `H` is a subgroupoid of the left-division parastrophe `(G, \)`. -/
theorem group_isSubloop_tfae {G : Type*} [Group G] {H : Set G} (hH : H.Nonempty) :
    List.TFAE [
      Loop.IsSubloop H,
      ∃ K : Subgroup G, (K : Set G) = H,
      IsSubgroupoid (ParastropheRdiv G) (ParastropheRdiv.mk '' H),
      IsSubgroupoid (ParastropheLdiv G) (ParastropheLdiv.mk '' H)
    ] := by
  tfae_have 1 → 2 := by
    intro hsub
    refine ⟨{
      carrier := H
      one_mem' := hsub.one_mem
      mul_mem' := fun ha hb ↦ hsub.mul_mem ha hb
      inv_mem' := fun {x} hx ↦ by
        have h := hsub.ldiv_mem hx hsub.one_mem
        simpa [Loop.group_ldiv] using h
    }, rfl⟩
  tfae_have 2 → 3 := by
    rintro ⟨K, rfl⟩
    obtain ⟨x, hx⟩ := hH
    refine ⟨⟨⟨x⟩, ⟨x, hx, rfl⟩⟩, ?_⟩
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b⁻¹, K.mul_mem ha (K.inv_mem hb), rfl⟩
  tfae_have 3 → 4 := by
    rintro ⟨_, hrdiv⟩
    obtain ⟨x, hx⟩ := hH
    have h1 : (1 : G) ∈ H := by
      obtain ⟨z, hz, hzeq⟩ := hrdiv ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
      have hxx : z = x * x⁻¹ := congrArg ParastropheRdiv.val hzeq
      rw [mul_inv_cancel] at hxx
      rwa [← hxx]
    have hinv : ∀ ⦃y : G⦄, y ∈ H → y⁻¹ ∈ H := by
      intro y hy
      obtain ⟨z, hz, hzeq⟩ := hrdiv ⟨1, h1, rfl⟩ ⟨y, hy, rfl⟩
      have h1y : z = 1 * y⁻¹ := congrArg ParastropheRdiv.val hzeq
      rw [one_mul] at h1y
      rwa [← h1y]
    have hmul : ∀ ⦃a b : G⦄, a ∈ H → b ∈ H → a * b ∈ H := by
      intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hrdiv ⟨a, ha, rfl⟩ ⟨b⁻¹, hinv hb, rfl⟩
      have hab : z = a * (b⁻¹)⁻¹ := congrArg ParastropheRdiv.val hzeq
      rw [inv_inv] at hab
      rwa [← hab]
    refine ⟨⟨⟨x⟩, ⟨x, hx, rfl⟩⟩, ?_⟩
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a⁻¹ * b, hmul (hinv ha) hb, rfl⟩
  tfae_have 4 → 1 := by
    rintro ⟨_, hldiv⟩
    obtain ⟨x, hx⟩ := hH
    have h1 : (1 : G) ∈ H := by
      obtain ⟨z, hz, hzeq⟩ := hldiv ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
      have hxx : z = x⁻¹ * x := congrArg ParastropheLdiv.val hzeq
      rw [inv_mul_cancel] at hxx
      rwa [← hxx]
    have hinv : ∀ ⦃y : G⦄, y ∈ H → y⁻¹ ∈ H := by
      intro y hy
      obtain ⟨z, hz, hzeq⟩ := hldiv ⟨y, hy, rfl⟩ ⟨1, h1, rfl⟩
      have hy1 : z = y⁻¹ * 1 := congrArg ParastropheLdiv.val hzeq
      rw [mul_one] at hy1
      rwa [← hy1]
    have hmul : ∀ ⦃a b : G⦄, a ∈ H → b ∈ H → a * b ∈ H := by
      intro a b ha hb
      obtain ⟨z, hz, hzeq⟩ := hldiv ⟨a⁻¹, hinv ha, rfl⟩ ⟨b, hb, rfl⟩
      have hab : z = (a⁻¹)⁻¹ * b := congrArg ParastropheLdiv.val hzeq
      rw [inv_inv] at hab
      rwa [← hab]
    refine ⟨h1, fun _ _ ha hb ↦ hmul ha hb, ?_, ?_⟩
    · intro a b ha hb
      simpa [Loop.group_ldiv] using hmul (hinv ha) hb
    · intro a b ha hb
      simpa [Loop.group_rdiv] using hmul ha (hinv hb)
  tfae_finish

end Instances

end Parastrophes

/-! ### Distributive Quasigroups, Nuclei, Cosets, and Quotients -/

section Distributive

/-- A magma `(Q, *)` is *left distributive* if `x * (y * z) = (x * y) * (x * z)` for all
`x, y, z : Q`. -/
def IsLeftDistributive (Q : Type*) [Mul Q] : Prop :=
  ∀ x y z : Q, x * (y * z) = (x * y) * (x * z)

/-- A magma `(Q, *)` is *right distributive* if `(y * z) * x = (y * x) * (z * x)` for all
`x, y, z : Q`. -/
def IsRightDistributive (Q : Type*) [Mul Q] : Prop :=
  ∀ x y z : Q, (y * z) * x = (y * x) * (z * x)

/-- A magma `(Q, *)` is *distributive* if it is both left and right distributive. -/
def IsDistributive (Q : Type*) [Mul Q] : Prop :=
  IsLeftDistributive Q ∧ IsRightDistributive Q

@[simp, grind =]
theorem isLeftDistributive_iff {Q : Type*} [Mul Q] :
    IsLeftDistributive Q ↔ ∀ x y z : Q, x * (y * z) = (x * y) * (x * z) := Iff.rfl

@[simp, grind =]
theorem isRightDistributive_iff {Q : Type*} [Mul Q] :
    IsRightDistributive Q ↔ ∀ x y z : Q, (y * z) * x = (y * x) * (z * x) := Iff.rfl

@[simp, grind =]
theorem isDistributive_iff {Q : Type*} [Mul Q] :
    IsDistributive Q ↔ IsLeftDistributive Q ∧ IsRightDistributive Q := Iff.rfl

/-- The left nucleus `N_λ(Q) = {a | ∀ x y, (a * x) * y = a * (x * y)}` of a magma `Q`. -/
def leftNucleus (Q : Type*) [Mul Q] : Set Q :=
  {a : Q | ∀ x y : Q, (a * x) * y = a * (x * y)}

/-- The right nucleus `N_ρ(Q) = {a | ∀ x y, (x * y) * a = x * (y * a)}` of a magma `Q`. -/
def rightNucleus (Q : Type*) [Mul Q] : Set Q :=
  {a : Q | ∀ x y : Q, (x * y) * a = x * (y * a)}

namespace IsDistributive

variable {Q : Type*} [Quasigroup Q] (hQ : IsDistributive Q)

include hQ

/-- Every distributive quasigroup is idempotent: `x * x = x`. -/
theorem mul_self (x : Q) : x * x = x := by
  have h1 : x * (x * x) = (x * x) * (x * x) := hQ.1 x x x
  exact mul_right_cancel h1.symm

/-- Left multiplication by `x` in a distributive quasigroup is a multiplicative automorphism. -/
def leftMulEquiv (x : Q) : Q ≃* Q where
  toEquiv := leftMulPerm x
  map_mul' y z := hQ.1 x y z

/-- Right multiplication by `x` in a distributive quasigroup is a multiplicative automorphism. -/
def rightMulEquiv (x : Q) : Q ≃* Q where
  toEquiv := rightMulPerm x
  map_mul' y z := hQ.2 x y z

@[simp] theorem leftMulEquiv_apply (x y : Q) : leftMulEquiv hQ x y = x * y := rfl

@[simp] theorem leftMulEquiv_symm_apply (x y : Q) : (leftMulEquiv hQ x).symm y = ldiv x y := rfl

@[simp] theorem rightMulEquiv_apply (x y : Q) : rightMulEquiv hQ x y = y * x := rfl

@[simp] theorem rightMulEquiv_symm_apply (x y : Q) : (rightMulEquiv hQ x).symm y = rdiv y x := rfl

/-- Every distributive quasigroup is flexible: `x * (y * x) = (x * y) * x`. -/
theorem flexible (x y : Q) : x * (y * x) = (x * y) * x := by
  calc x * (y * x) = (x * y) * (x * x) := hQ.1 x y x
    _ = (x * y) * x := by rw [hQ.mul_self x]

/-- Left multiplication distributes over left division in a distributive quasigroup. -/
theorem mul_ldiv (x y z : Q) : x * ldiv y z = ldiv (x * y) (x * z) := by
  apply mul_left_cancel (x := x * y)
  calc (x * y) * (x * ldiv y z) = x * (y * ldiv y z) := (hQ.1 x y _).symm
    _ = x * z := by rw [mul_ldiv_cancel]
    _ = (x * y) * ldiv (x * y) (x * z) := (mul_ldiv_cancel _ _).symm

/-- Right multiplication distributes over right division in a distributive quasigroup. -/
theorem rdiv_mul (x y z : Q) : rdiv y z * x = rdiv (y * x) (z * x) := by
  apply mul_right_cancel (x := z * x)
  calc (rdiv y z * x) * (z * x) = (rdiv y z * z) * x := (hQ.2 x _ z).symm
    _ = y * x := by rw [rdiv_mul_cancel]
    _ = rdiv (y * x) (z * x) * (z * x) := (rdiv_mul_cancel _ _).symm

/-- Left division distributes over multiplication in a distributive quasigroup:
`x \ (y * z) = (x \ y) * (x \ z)`. -/
theorem ldiv_mul (x y z : Q) : ldiv x (y * z) = ldiv x y * ldiv x z := by
  apply mul_left_cancel (x := x)
  rw [mul_ldiv_cancel, hQ.1 x, mul_ldiv_cancel, mul_ldiv_cancel]

/-- Right division distributes over multiplication in a distributive quasigroup:
`(y * z) / x = (y / x) * (z / x)`. -/
theorem mul_rdiv (x y z : Q) : rdiv (y * z) x = rdiv y x * rdiv z x := by
  apply mul_right_cancel (x := x)
  rw [rdiv_mul_cancel, hQ.2 x, rdiv_mul_cancel, rdiv_mul_cancel]

end IsDistributive

/-- The opposite-multiplication parastrophe `(Q, ⊛)` of a distributive quasigroup is a
distributive quasigroup. -/
theorem isDistributive_parastropheOp {Q : Type*} [Quasigroup Q] (hQ : IsDistributive Q) :
    IsDistributive (ParastropheOp Q) :=
  ⟨fun x y z ↦ ParastropheOp.ext (hQ.2 x.val z.val y.val),
   fun x y z ↦ ParastropheOp.ext (hQ.1 x.val z.val y.val)⟩

/-- The left-division parastrophe `(Q, \)` of a distributive quasigroup is a distributive
quasigroup. -/
theorem isDistributive_parastropheLdiv {Q : Type*} [Quasigroup Q] (hQ : IsDistributive Q) :
    IsDistributive (ParastropheLdiv Q) := by
  refine ⟨fun x y z ↦ ParastropheLdiv.ext ?_, fun x y z ↦ ParastropheLdiv.ext ?_⟩
  · dsimp only [parastropheLdiv_mul]
    apply mul_left_cancel (x := ldiv x.val y.val)
    rw [mul_ldiv_cancel, ← hQ.ldiv_mul, mul_ldiv_cancel]
  · dsimp only [parastropheLdiv_mul]
    apply mul_left_cancel (x := ldiv y.val x.val)
    rw [mul_ldiv_cancel]
    apply mul_left_cancel (x := z.val)
    let u : Q := ldiv y.val z.val
    let v : Q := ldiv y.val x.val
    let w : Q := ldiv u v
    have hux : ldiv u x.val = ldiv u y.val * w := by
      have hx : x.val = y.val * v := (mul_ldiv_cancel y.val x.val).symm
      rw [hx, hQ.ldiv_mul]
    have hvw : v * ldiv u x.val = y.val * w := by
      rw [hux]
      calc v * (ldiv u y.val * w)
          = (u * w) * (ldiv u y.val * w) := by dsimp only [w]; rw [mul_ldiv_cancel]
        _ = (u * ldiv u y.val) * w := (hQ.2 w u (ldiv u y.val)).symm
        _ = y.val * w := by rw [mul_ldiv_cancel]
    have hzy : z.val = y.val * u := (mul_ldiv_cancel y.val z.val).symm
    calc z.val * (v * ldiv u x.val)
        = (y.val * u) * (y.val * w) := by rw [hvw]; nth_rw 1 [hzy]
      _ = y.val * (u * w) := (hQ.1 y.val u w).symm
      _ = y.val * v := by dsimp only [w]; rw [mul_ldiv_cancel]
      _ = x.val := mul_ldiv_cancel y.val x.val
      _ = z.val * ldiv z.val x.val := (mul_ldiv_cancel z.val x.val).symm

/-- The right-division parastrophe `(Q, /)` of a distributive quasigroup is a distributive
quasigroup. -/
theorem isDistributive_parastropheRdiv {Q : Type*} [Quasigroup Q] (hQ : IsDistributive Q) :
    IsDistributive (ParastropheRdiv Q) := by
  have hop := isDistributive_parastropheLdiv (isDistributive_parastropheOp hQ)
  refine ⟨fun x y z ↦ ParastropheRdiv.ext ?_, fun x y z ↦ ParastropheRdiv.ext ?_⟩
  · exact congrArg (fun a ↦ a.val.val) (hop.2 ⟨⟨x.val⟩⟩ ⟨⟨z.val⟩⟩ ⟨⟨y.val⟩⟩)
  · exact congrArg (fun a ↦ a.val.val) (hop.1 ⟨⟨x.val⟩⟩ ⟨⟨z.val⟩⟩ ⟨⟨y.val⟩⟩)

/-- The opposite-left-division parastrophe `(Q, \\)` of a distributive quasigroup is a
distributive quasigroup. -/
theorem isDistributive_parastropheOpLdiv {Q : Type*} [Quasigroup Q] (hQ : IsDistributive Q) :
    IsDistributive (ParastropheOpLdiv Q) :=
  ⟨fun x y z ↦ ParastropheOpLdiv.ext
     (congrArg ParastropheLdiv.val ((isDistributive_parastropheLdiv hQ).2 ⟨x.val⟩ ⟨z.val⟩ ⟨y.val⟩)),
   fun x y z ↦ ParastropheOpLdiv.ext
     (congrArg ParastropheLdiv.val ((isDistributive_parastropheLdiv hQ).1 ⟨x.val⟩ ⟨z.val⟩ ⟨y.val⟩))⟩

/-- The opposite-right-division parastrophe `(Q, //)` of a distributive quasigroup is a
distributive quasigroup. -/
theorem isDistributive_parastropheOpRdiv {Q : Type*} [Quasigroup Q] (hQ : IsDistributive Q) :
    IsDistributive (ParastropheOpRdiv Q) :=
  ⟨fun x y z ↦ ParastropheOpRdiv.ext
     (congrArg ParastropheRdiv.val ((isDistributive_parastropheRdiv hQ).2 ⟨x.val⟩ ⟨z.val⟩ ⟨y.val⟩)),
   fun x y z ↦ ParastropheOpRdiv.ext
     (congrArg ParastropheRdiv.val ((isDistributive_parastropheRdiv hQ).1 ⟨x.val⟩ ⟨z.val⟩ ⟨y.val⟩))⟩

namespace IsDistributive

variable {Q : Type*} [Quasigroup Q] (hQ : IsDistributive Q)
include hQ

/-- In a nontrivial distributive quasigroup, the left nucleus is empty. -/
theorem leftNucleus_eq_empty [Nontrivial Q] : leftNucleus Q = ∅ := by
  ext a
  simp only [leftNucleus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro ha
  have h1 : ∀ y : Q, a * y = y := fun y ↦ by
    have h := ha a y
    rw [hQ.mul_self a] at h
    exact (mul_left_cancel h).symm
  have h2 : ∀ y : Q, y * a = y := fun y ↦ by
    have h : y * (a * y) = (y * a) * y := hQ.flexible y a
    rw [h1 y] at h
    have h' : y * y = (y * a) * y := hQ.mul_self y ▸ h
    exact (mul_right_cancel h').symm
  have h3 : ∀ y z : Q, y * z = z := fun y z ↦ by
    have h := hQ.1 y a z
    rw [h1 z, h2 y] at h
    exact (mul_left_cancel h).symm
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Q
  have hxa : x = a := by rw [← h2 x, h3 x a]
  have hya : y = a := by rw [← h2 y, h3 y a]
  exact hxy (hxa.trans hya.symm)

/-- In a nontrivial distributive quasigroup, the right nucleus is empty. -/
theorem rightNucleus_eq_empty [Nontrivial Q] : rightNucleus Q = ∅ := by
  ext a
  simp only [rightNucleus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro ha
  have h1 : ∀ y : Q, y * a = y := fun y ↦ by
    have h := ha y a
    rw [hQ.mul_self a] at h
    exact mul_right_cancel h
  have h2 : ∀ y : Q, a * y = y := fun y ↦ by
    have h : y * (a * y) = (y * a) * y := hQ.flexible y a
    rw [h1 y] at h
    exact mul_left_cancel h
  have h3 : ∀ y z : Q, y * z = z := fun y z ↦ by
    have h := hQ.1 y a z
    rw [h2 z, h1 y] at h
    exact (mul_left_cancel h).symm
  obtain ⟨x, y, hxy⟩ := exists_pair_ne Q
  have hxa : x = a := by rw [← h1 x, h3 x a]
  have hya : y = a := by rw [← h1 y, h3 y a]
  exact hxy (hxa.trans hya.symm)

/-- Every left coset `x * H` of a subquasigroup `H` in a distributive quasigroup `Q` is a
subquasigroup of `Q`. -/
theorem isSubquasigroup_leftCoset {H : Set Q} (hH : IsSubquasigroup Q H) (x : Q) :
    IsSubquasigroup Q (leftCoset x H) := by
  obtain ⟨e, he⟩ := hH.1
  refine ⟨⟨x * e, e, he, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, hH.2.1 ha hb, hQ.1 x a b⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨ldiv a b, hH.2.2.1 ha hb, hQ.mul_ldiv x a b⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨rdiv a b, hH.2.2.2 ha hb, ?_⟩
    apply mul_right_cancel (x := x * b)
    rw [← hQ.1 x, rdiv_mul_cancel, rdiv_mul_cancel]

/-- Every right coset `H * x` of a subquasigroup `H` in a distributive quasigroup `Q` is a
subquasigroup of `Q`. -/
theorem isSubquasigroup_rightCoset {H : Set Q} (hH : IsSubquasigroup Q H) (x : Q) :
    IsSubquasigroup Q (rightCoset H x) := by
  obtain ⟨e, he⟩ := hH.1
  refine ⟨⟨e * x, e, he, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, hH.2.1 ha hb, hQ.2 x a b⟩
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨ldiv a b, hH.2.2.1 ha hb, ?_⟩
    apply mul_left_cancel (x := a * x)
    rw [← hQ.2 x, mul_ldiv_cancel, mul_ldiv_cancel]
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨rdiv a b, hH.2.2.2 ha hb, hQ.rdiv_mul x a b⟩

/-- Every left coset `x * H` of a subquasigroup `H` in a distributive quasigroup `Q` is
isomorphic as a quasigroup to `H`. -/
def leftCosetMulEquiv {H : Set Q} (hH : IsSubquasigroup Q H) (x : Q) :
    @MulEquiv H (leftCoset x H)
      (@Quasigroup.toMul H (IsSubquasigroup.quasigroup hH))
      (@Quasigroup.toMul (leftCoset x H)
        (IsSubquasigroup.quasigroup (hQ.isSubquasigroup_leftCoset hH x))) :=
  @MulEquiv.mk H (leftCoset x H)
    (@Quasigroup.toMul H (IsSubquasigroup.quasigroup hH))
    (@Quasigroup.toMul (leftCoset x H)
      (IsSubquasigroup.quasigroup (hQ.isSubquasigroup_leftCoset hH x)))
    { toFun := fun y ↦ ⟨x * y.val, y.val, y.property, rfl⟩
      invFun := fun z ↦ ⟨ldiv x z.val, by
        obtain ⟨y, hy, hyz⟩ := z.property
        rw [← hyz, ldiv_mul_cancel]
        exact hy⟩
      left_inv := fun y ↦ Subtype.ext (ldiv_mul_cancel x y.val)
      right_inv := fun z ↦ Subtype.ext (mul_ldiv_cancel x z.val) }
    (fun y z ↦ Subtype.ext (hQ.1 x y.val z.val))

/-- Every right coset `H * x` of a subquasigroup `H` in a distributive quasigroup `Q` is
isomorphic as a quasigroup to `H`. -/
def rightCosetMulEquiv {H : Set Q} (hH : IsSubquasigroup Q H) (x : Q) :
    @MulEquiv H (rightCoset H x)
      (@Quasigroup.toMul H (IsSubquasigroup.quasigroup hH))
      (@Quasigroup.toMul (rightCoset H x)
        (IsSubquasigroup.quasigroup (hQ.isSubquasigroup_rightCoset hH x))) :=
  @MulEquiv.mk H (rightCoset H x)
    (@Quasigroup.toMul H (IsSubquasigroup.quasigroup hH))
    (@Quasigroup.toMul (rightCoset H x)
      (IsSubquasigroup.quasigroup (hQ.isSubquasigroup_rightCoset hH x)))
    { toFun := fun y ↦ ⟨y.val * x, y.val, y.property, rfl⟩
      invFun := fun z ↦ ⟨rdiv z.val x, by
        obtain ⟨y, hy, hyz⟩ := z.property
        rw [← hyz, mul_rdiv_cancel]
        exact hy⟩
      left_inv := fun y ↦ Subtype.ext (mul_rdiv_cancel y.val x)
      right_inv := fun z ↦ Subtype.ext (rdiv_mul_cancel z.val x) }
    (fun y z ↦ Subtype.ext (hQ.2 x y.val z.val))

/-- Every left coset `x * H` of a normal subquasigroup `H` in a distributive quasigroup `Q` is a
normal subquasigroup of `Q`. -/
theorem isNormalSubquasigroup_leftCoset {H : Set Q} (hH : IsNormalSubquasigroup Q H) (x : Q) :
    IsNormalSubquasigroup Q (leftCoset x H) := by
  refine ⟨hQ.isSubquasigroup_leftCoset hH.1 x, ?_⟩
  obtain ⟨r, hr, e, rfl⟩ := hH.2
  let rx : Q → Q → Prop := fun a b ↦ r (ldiv x a) (ldiv x b)
  refine ⟨rx, ?_, x * e, ?_⟩
  · refine ⟨⟨fun a ↦ hr.1.refl _, fun h ↦ hr.1.symm h, fun h1 h2 ↦ hr.1.trans h1 h2⟩, ?_, ?_, ?_⟩
    · intro a b c h
      have h' : r (ldiv x c * ldiv x a) (ldiv x c * ldiv x b) := by
        simpa only [rx, hQ.ldiv_mul] using h
      exact hr.2.1 h'
    · intro a b c h
      have h' : r (ldiv x a * ldiv x c) (ldiv x b * ldiv x c) := by
        simpa only [rx, hQ.ldiv_mul] using h
      exact hr.2.2.1 h'
    · intro a b c d hab hcd
      have h' : r (ldiv x a * ldiv x c) (ldiv x b * ldiv x d) := hr.2.2.2 hab hcd
      simpa only [rx, hQ.ldiv_mul] using h'
  · ext a
    simp only [leftCoset, Set.mem_image, Set.mem_ofPred_eq, rx, ldiv_mul_cancel]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [ldiv_mul_cancel]
    · intro ha
      exact ⟨ldiv x a, ha, mul_ldiv_cancel x a⟩

/-- Every right coset `H * x` of a normal subquasigroup `H` in a distributive quasigroup `Q` is a
normal subquasigroup of `Q`. -/
theorem isNormalSubquasigroup_rightCoset {H : Set Q} (hH : IsNormalSubquasigroup Q H) (x : Q) :
    IsNormalSubquasigroup Q (rightCoset H x) := by
  refine ⟨hQ.isSubquasigroup_rightCoset hH.1 x, ?_⟩
  obtain ⟨r, hr, e, rfl⟩ := hH.2
  let rx : Q → Q → Prop := fun a b ↦ r (rdiv a x) (rdiv b x)
  refine ⟨rx, ?_, e * x, ?_⟩
  · refine ⟨⟨fun a ↦ hr.1.refl _, fun h ↦ hr.1.symm h, fun h1 h2 ↦ hr.1.trans h1 h2⟩, ?_, ?_, ?_⟩
    · intro a b c h
      have h' : r (rdiv c x * rdiv a x) (rdiv c x * rdiv b x) := by
        simpa only [rx, hQ.mul_rdiv] using h
      exact hr.2.1 h'
    · intro a b c h
      have h' : r (rdiv a x * rdiv c x) (rdiv b x * rdiv c x) := by
        simpa only [rx, hQ.mul_rdiv] using h
      exact hr.2.2.1 h'
    · intro a b c d hab hcd
      have h' : r (rdiv a x * rdiv c x) (rdiv b x * rdiv d x) := hr.2.2.2 hab hcd
      simpa only [rx, hQ.mul_rdiv] using h'
  · ext a
    simp only [rightCoset, Set.mem_image, Set.mem_ofPred_eq, rx, mul_rdiv_cancel]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [mul_rdiv_cancel]
    · intro ha
      exact ⟨rdiv a x, ha, rdiv_mul_cancel a x⟩

/-- The quotient of a distributive quasigroup by any normal congruence is a distributive
quasigroup. -/
theorem isDistributive_quotient {r : Q → Q → Prop} (hr : IsNormalCongruence r) :
    IsDistributive (Quotient hr) := by
  refine ⟨?_, ?_⟩
  · refine _root_.Quotient.ind fun x ↦ _root_.Quotient.ind fun y ↦ _root_.Quotient.ind fun z ↦ ?_
    exact congrArg (Quotient.mk hr) (hQ.1 x y z)
  · refine _root_.Quotient.ind fun x ↦ _root_.Quotient.ind fun y ↦ _root_.Quotient.ind fun z ↦ ?_
    exact congrArg (Quotient.mk hr) (hQ.2 x y z)

end IsDistributive

end Distributive

/-! ### Concrete Distributive Quasigroup Witnesses -/

section Witnesses

/-- The 3-element commutative distributive midpoint quasigroup `(ℤ/3ℤ, 2x + 2y)`. -/
@[ext] structure MidpointZMod3 where
  /-- Underlying residue class modulo 3. -/
  val : ZMod 3

instance MidpointZMod3.instDecidableEq : DecidableEq MidpointZMod3 :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨fun h ↦ MidpointZMod3.ext h, fun h ↦ h ▸ rfl⟩

instance MidpointZMod3.instFintype : Fintype MidpointZMod3 :=
  Fintype.ofEquiv (ZMod 3) ⟨MidpointZMod3.mk, MidpointZMod3.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance MidpointZMod3.instNontrivial : Nontrivial MidpointZMod3 :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Distributive quasigroup structure on `MidpointZMod3` given by `x * y = 2x + 2y`. -/
instance MidpointZMod3.instQuasigroup : Quasigroup MidpointZMod3 where
  mul x y := ⟨2 * x.val + 2 * y.val⟩
  ldiv x y := ⟨2 * y.val - x.val⟩
  rdiv x y := ⟨2 * x.val - y.val⟩
  mul_ldiv_cancel := by decide
  ldiv_mul_cancel := by decide
  rdiv_mul_cancel := by decide
  mul_rdiv_cancel := by decide

/-- `MidpointZMod3` is a distributive quasigroup. -/
theorem MidpointZMod3.isDistributive : IsDistributive MidpointZMod3 := by
  refine ⟨?_, ?_⟩ <;> intro x y z <;> revert x y z <;> decide

/-- `MidpointZMod3` is commutative. -/
theorem MidpointZMod3.mul_comm (x y : MidpointZMod3) : x * y = y * x := by
  revert x y
  decide

/-- The 4-element non-commutative distributive affine quasigroup over `𝔽₄`, with multiplication
`(a, b) * (c, d) = (b + c + d, a + b + c)` corresponding to `ω x + ω² y` where `ω² = ω + 1`. -/
@[ext] structure AffineGF4 where
  /-- Constant coordinate in `𝔽₂`. -/
  fst : ZMod 2
  /-- Coefficient of `ω` in `𝔽₂`. -/
  snd : ZMod 2

instance AffineGF4.instDecidableEq : DecidableEq AffineGF4 :=
  fun a b ↦ decidable_of_iff (a.fst = b.fst ∧ a.snd = b.snd)
    ⟨fun ⟨h1, h2⟩ ↦ AffineGF4.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

instance AffineGF4.instFintype : Fintype AffineGF4 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.fst, x.snd), fun _ ↦ rfl, fun _ ↦ rfl⟩

instance AffineGF4.instNontrivial : Nontrivial AffineGF4 :=
  ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩⟩

/-- Non-commutative distributive quasigroup structure on `AffineGF4`. -/
instance AffineGF4.instQuasigroup : Quasigroup AffineGF4 where
  mul x y := ⟨x.snd + y.fst + y.snd, x.fst + x.snd + y.fst⟩
  ldiv x y := ⟨x.fst + x.snd + y.snd, x.fst + y.fst + y.snd⟩
  rdiv x y := ⟨x.fst + x.snd + y.snd, x.fst + y.fst + y.snd⟩
  mul_ldiv_cancel := by decide
  ldiv_mul_cancel := by decide
  rdiv_mul_cancel := by decide
  mul_rdiv_cancel := by decide

/-- `AffineGF4` is a distributive quasigroup. -/
theorem AffineGF4.isDistributive : IsDistributive AffineGF4 := by
  refine ⟨?_, ?_⟩ <;> intro x y z <;> revert x y z <;> decide

/-- `AffineGF4` is non-commutative. -/
theorem AffineGF4.not_mul_comm : ¬ ∀ x y : AffineGF4, x * y = y * x := by
  decide

end Witnesses

end Quasigroup
