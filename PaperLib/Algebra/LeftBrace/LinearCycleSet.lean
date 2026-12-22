module

public import PaperLib.Algebra.YangBaxter.LinearCycleSet
public import PaperLib.Algebra.LeftBrace.CycleSetBridge

import Mathlib.Algebra.Group.Ext

/-!
# Linear Cycle Sets, Rump's Left Brace Equivalence, and Left-Brace Ideal Bridge

This module factors `LeftBrace.LinearCycleSet`, `LeftBrace.TrivialLinearCycleSet`,
`LeftBrace.LinearCycleSetHom`, `LeftBrace.LinearCycleSetEquiv`, and linear cycle set ideal,
central ideal, socle, and center theory onto the canonical `YangBaxter.LinearCycleSet` API in
`PaperLib.Algebra.YangBaxter.LinearCycleSet`, and develops Rump's constructive correspondence
between `YangBaxter.LinearCycleSet` and `LeftBrace` (together with the explicit `MulOpposite`
duality with `YangBaxter.RightBrace`). All results are proved under standard Lean axioms.

## Main declarations

- `LeftBrace.LinearCycleSet`, `LeftBrace.TrivialLinearCycleSet`, `LeftBrace.LinearCycleSetHom`,
  `LeftBrace.LinearCycleSetEquiv`: compatibility aliases to the canonical `YangBaxter` carriers.
- `LeftBrace.LinearCycleSet.braceMul`, `LeftBrace.LinearCycleSet.braceInv`,
  `LeftBrace.LinearCycleSet.toLeftBrace`, `LeftBrace.toLinearCycleSet`,
  `LeftBrace.toLinearCycleSet_toLeftBrace`,
  `LeftBrace.LinearCycleSet.toLeftBrace_toLinearCycleSet`,
  `LeftBrace.LinearCycleSet.equivLeftBrace`,
  `LeftBrace.toLinearCycleSetMulOppositeEquiv`: Rump's constructive equivalence between linear
  cycle sets and left braces, and explicit `MulOpposite` duality with right braces.
- `LeftBrace.LinearCycleSet.toLeftBraceHom`, `LeftBrace.homToLinearCycleSetHom`,
  `LeftBrace.socle_toLinearCycleSet`, `LeftBrace.isIdeal_toAddSubgroup_toLinearCycleSet`,
  `LeftBrace.LinearCycleSet.IsIdeal.lambda_mem_toLeftBrace`,
  `LeftBrace.LinearCycleSet.isIdeal_toLeftBrace`: functorial morphism and ideal/socle
  correspondence with `LeftBrace`.

## References

* Jorge Guccione, Juan José Guccione, Christian Valqui, *Cohomology of Trivial Linear Cycle
  Sets*, arXiv:2606.05520 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace LeftBrace

open YangBaxter (CycleSet NondegenerateCycleSet CycleSetHom CycleSetEquiv)

/-! ### Canonical carrier aliases and `lcdot` interface -/

/-- Canonical alias for `YangBaxter.LinearCycleSet`. -/
abbrev LinearCycleSet := YangBaxter.LinearCycleSet

namespace LinearCycleSet

/-- The cycle-set binary operation $h \cdot l$ (`lcdot h l`), defined as
`YangBaxter.LinearCycleSet.sigma h l`. -/
abbrev lcdot {H : Type*} [LinearCycleSet H] (h l : H) : H :=
  YangBaxter.LinearCycleSet.sigma h l

/-- Every left translation $m \mapsto l \cdot m$ is bijective. -/
theorem bijective_lcdot {H : Type*} [LinearCycleSet H] (l : H) : Function.Bijective (lcdot l) :=
  (YangBaxter.LinearCycleSet.sigma l).bijective

/-- Left translations distribute over addition: $h \cdot (l + m) = h \cdot l + h \cdot m$. -/
theorem lcdot_add {H : Type*} [LinearCycleSet H] (h l m : H) :
    lcdot h (l + m) = lcdot h l + lcdot h m :=
  YangBaxter.LinearCycleSet.sigma_add h l m

/-- Right compatibility with addition: $(h + l) \cdot m = (h \cdot l) \cdot (h \cdot m)$. -/
theorem add_lcdot {H : Type*} [LinearCycleSet H] (h l m : H) :
    lcdot (h + l) m = lcdot (lcdot h l) (lcdot h m) :=
  YangBaxter.LinearCycleSet.add_sigma h l m

/-- Two `LinearCycleSet` structures on $H$ coincide if and only if their additions and `lcdot`
operations agree pointwise. -/
theorem ext {H : Type*} {c₁ c₂ : LinearCycleSet H}
    (h_add : ∀ x y : H, c₁.toAddCommGroup.add x y = c₂.toAddCommGroup.add x y)
    (h_lcdot : ∀ x y : H, @LinearCycleSet.lcdot H c₁ x y = @LinearCycleSet.lcdot H c₂ x y) :
    c₁ = c₂ :=
  YangBaxter.LinearCycleSet.ext (funext fun x ↦ funext (h_add x)) h_lcdot

section BasicIdentities

variable {H : Type*} [LinearCycleSet H]

/-- Every left translation in a linear cycle set fixes $0$: $h \cdot 0 = 0$. -/
theorem lcdot_zero (h : H) : lcdot h 0 = 0 :=
  YangBaxter.LinearCycleSet.sigma_zero_right h

/-- Left translation by $0$ in a linear cycle set is the identity: $0 \cdot m = m$. -/
theorem zero_lcdot (m : H) : lcdot 0 m = m :=
  YangBaxter.LinearCycleSet.sigma_zero_left m

/-- Left translation commutes with negation: $h \cdot (-l) = -(h \cdot l)$. -/
theorem lcdot_neg (h l : H) : lcdot h (-l) = -lcdot h l :=
  YangBaxter.LinearCycleSet.sigma_neg_right h l

/-- Left translation distributes over subtraction: $h \cdot (l - m) = h \cdot l - h \cdot m$. -/
theorem lcdot_sub (h l m : H) : lcdot h (l - m) = lcdot h l - lcdot h m :=
  YangBaxter.LinearCycleSet.sigma_sub_right h l m

/-- Left translation commutes with $\mathbb{N}$-scalar multiplication. -/
theorem lcdot_nsmul (h : H) (n : ℕ) (l : H) : lcdot h (n • l) = n • lcdot h l :=
  YangBaxter.LinearCycleSet.sigma_nsmul_right h n l

/-- Left translation commutes with $\mathbb{Z}$-scalar multiplication. -/
theorem lcdot_zsmul (h : H) (n : ℤ) (l : H) : lcdot h (n • l) = n • lcdot h l :=
  YangBaxter.LinearCycleSet.sigma_zsmul_right h n l

/-- Explicit left inverse of $m \mapsto h \cdot m$: $(-(h \cdot h)) \cdot (h \cdot m) = m$. -/
theorem lcdot_neg_lcdot_self (h m : H) : lcdot (-lcdot h h) (lcdot h m) = m :=
  YangBaxter.LinearCycleSet.sigma_neg_sq_sigma h m

/-- Explicit right inverse of $m \mapsto h \cdot m$: $h \cdot ((-(h \cdot h)) \cdot y) = y$. -/
theorem lcdot_lcdot_neg_lcdot_self (h y : H) : lcdot h (lcdot (-lcdot h h) y) = y :=
  YangBaxter.LinearCycleSet.sigma_sigma_neg_sq h y

/-- The additive group automorphism $m \mapsto h \cdot m$ of $H$, aliased to
`YangBaxter.LinearCycleSet.sigmaAddEquiv`. -/
abbrev lcdotAddEquiv (h : H) : H ≃+ H :=
  YangBaxter.LinearCycleSet.sigmaAddEquiv h

/-- Definitional equality for `LeftBrace.LinearCycleSet.lcdotAddEquiv`. -/
theorem lcdotAddEquiv_def (h : H) :
    lcdotAddEquiv h =
      { toFun := lcdot h
        invFun := lcdot (-lcdot h h)
        left_inv := lcdot_neg_lcdot_self h
        right_inv := lcdot_lcdot_neg_lcdot_self h
        map_add' := lcdot_add h } :=
  AddEquiv.ext fun _ ↦ rfl

/-- Applying `lcdotAddEquiv h` evaluates `lcdot h`. -/
theorem lcdotAddEquiv_apply (h l : H) : lcdotAddEquiv h l = lcdot h l := rfl

/-- Applying `(lcdotAddEquiv h).symm` evaluates `lcdot (-lcdot h h)`. -/
theorem lcdotAddEquiv_symm_apply (h l : H) :
    (lcdotAddEquiv h).symm l = lcdot (-lcdot h h) l :=
  YangBaxter.LinearCycleSet.sigma_symm_eq_sigma_neg_sq h l

/-- At $0$, `lcdotAddEquiv` is the identity additive automorphism. -/
theorem lcdotAddEquiv_zero : lcdotAddEquiv (0 : H) = AddEquiv.refl H :=
  YangBaxter.LinearCycleSet.sigmaAddEquiv_zero

/-- Rump's cycle identity $(h \cdot l) \cdot (h \cdot m) = (l \cdot h) \cdot (l \cdot m)$ in any
linear cycle set. -/
theorem cycle_eq (h l m : H) :
    lcdot (lcdot h l) (lcdot h m) = lcdot (lcdot l h) (lcdot l m) :=
  YangBaxter.LinearCycleSet.cycle_eq h l m

/-- Every linear cycle set is canonically a `YangBaxter.CycleSet` via
$\sigma_h(l) = h \cdot l$. -/
@[instance_reducible, expose] def instCycleSet : CycleSet H :=
  YangBaxter.LinearCycleSet.instCycleSet

/-- Evaluation of `CycleSet.sigma` on a linear cycle set. -/
theorem sigma_apply (h l : H) : CycleSet.sigma h l = lcdot h l := rfl

/-- Evaluation of `(CycleSet.sigma h).symm` on a linear cycle set. -/
theorem sigma_symm_apply (h l : H) :
    (CycleSet.sigma h).symm l = lcdot (-lcdot h h) l :=
  YangBaxter.LinearCycleSet.sigma_symm_eq_sigma_neg_sq h l

/-- On a linear cycle set, `CycleSet.sqMap` is $h \mapsto h \cdot h$. -/
theorem sqMap_eq (h : H) : CycleSet.sqMap H h = lcdot h h := rfl

/-! ### Rump's Left Brace Construction and `MulOpposite` Duality -/

/-- Rump's circle multiplication $h * l = h + (-(h \cdot h)) \cdot l$ induced by a linear cycle
set $H$. -/
@[expose] def braceMul (h l : H) : H := h + lcdot (-lcdot h h) l

/-- Definitional equality for `LeftBrace.LinearCycleSet.braceMul`. -/
theorem braceMul_def : braceMul = fun h l : H ↦ h + lcdot (-lcdot h h) l := rfl

/-- Evaluation of `braceMul`. -/
@[simp, grind =]
theorem braceMul_apply (h l : H) : braceMul h l = h + lcdot (-lcdot h h) l := rfl

/-- Multiplicative inverse $h^{\circ -1} = -(h \cdot h)$ for Rump's circle operation
`braceMul`. -/
@[expose] def braceInv (h : H) : H := -lcdot h h

/-- Definitional equality for `LeftBrace.LinearCycleSet.braceInv`. -/
theorem braceInv_def : braceInv = fun h : H ↦ -lcdot h h := rfl

/-- Evaluation of `braceInv`. -/
@[simp, grind =]
theorem braceInv_apply (h : H) : braceInv h = -lcdot h h := rfl

/-- Duality between `braceMul` and the circle product of `YangBaxter.LinearCycleSet.toRightBrace`:
$h *_L l = l *_R h$. -/
theorem braceMul_eq_toRightBrace_mul (h l : H) :
    braceMul h l =
      @HMul.hMul H H H
        (@instHMul H (YangBaxter.LinearCycleSet.toRightBrace inferInstance).toMul) l h := by
  rw [braceMul_apply, YangBaxter.LinearCycleSet.toRightBrace_mul,
    YangBaxter.LinearCycleSet.sigma_symm_eq_sigma_neg_sq, add_comm]

/-- Duality between `braceInv` and the inverse of `YangBaxter.LinearCycleSet.toRightBrace`. -/
theorem braceInv_eq_toRightBrace_inv (h : H) :
    braceInv h =
      @Inv.inv H (YangBaxter.LinearCycleSet.toRightBrace inferInstance).toInv h := by
  rw [braceInv_apply, YangBaxter.LinearCycleSet.toRightBrace_inv,
    YangBaxter.LinearCycleSet.sigma_neg_right]

/-- Left translations convert `braceMul` into reversed composition:
$(h * l) \cdot m = l \cdot (h \cdot m)$. -/
theorem lcdot_braceMul (h l m : H) : lcdot (braceMul h l) m = lcdot l (lcdot h m) := by
  rw [braceMul_apply, add_lcdot, lcdot_lcdot_neg_lcdot_self]

/-- Associativity of Rump's circle multiplication `braceMul`, deduced from `toRightBrace`. -/
theorem braceMul_assoc (h l m : H) :
    braceMul (braceMul h l) m = braceMul h (braceMul l m) := by
  let _ : YangBaxter.RightBrace H := YangBaxter.LinearCycleSet.toRightBrace inferInstance
  simp only [braceMul_eq_toRightBrace_mul]
  exact (mul_assoc m l h).symm

/-- Left identity law $0 * l = l$ for `braceMul`. -/
@[grind =]
theorem zero_braceMul (l : H) : braceMul 0 l = l := by
  simp [lcdot]

/-- Right identity law $h * 0 = h$ for `braceMul`. -/
@[grind =]
theorem braceMul_zero (h : H) : braceMul h 0 = h := by
  simp [lcdot]

/-- Right inverse law $h * (-(h \cdot h)) = 0$ for `braceMul`. -/
@[grind =]
theorem braceMul_braceInv_cancel (h : H) : braceMul h (braceInv h) = 0 := by
  let _ : YangBaxter.RightBrace H := YangBaxter.LinearCycleSet.toRightBrace inferInstance
  rw [braceMul_eq_toRightBrace_mul, braceInv_eq_toRightBrace_inv]
  exact inv_mul_cancel h

/-- `braceInv` ($h \mapsto -(h \cdot h)$) is an involution on every linear cycle set. -/
@[grind =]
theorem braceInv_braceInv (h : H) : braceInv (braceInv h) = h := by
  let _ : YangBaxter.RightBrace H := YangBaxter.LinearCycleSet.toRightBrace inferInstance
  rw [braceInv_eq_toRightBrace_inv, braceInv_eq_toRightBrace_inv]
  exact inv_inv h

/-- Left inverse law $(-(h \cdot h)) * h = 0$ for `braceMul`. -/
@[grind =]
theorem braceInv_braceMul_cancel (h : H) : braceMul (braceInv h) h = 0 := by
  let _ : YangBaxter.RightBrace H := YangBaxter.LinearCycleSet.toRightBrace inferInstance
  rw [braceMul_eq_toRightBrace_mul, braceInv_eq_toRightBrace_inv]
  exact mul_inv_cancel h

/-- Left brace compatibility $h * (l + m) + h = h * l + h * m$ for `braceMul`. -/
theorem braceMul_add_add_self (h l m : H) :
    braceMul h (l + m) + h = braceMul h l + braceMul h m := by
  let _ : YangBaxter.RightBrace H := YangBaxter.LinearCycleSet.toRightBrace inferInstance
  simp only [braceMul_eq_toRightBrace_mul]
  exact YangBaxter.RightBrace.add_mul_add_self l m h

variable (H) in
/-- Explicit computable permutation packaging the squaring map $h \mapsto h \cdot h$ of a linear
cycle set $H$. -/
@[expose] def sqMapPerm : Equiv.Perm H :=
  YangBaxter.LinearCycleSet.sqPerm H

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSet.sqMapPerm`. -/
theorem sqMapPerm_def :
    sqMapPerm H =
      { toFun := CycleSet.sqMap H
        invFun := fun y ↦ -lcdot (-y) (-y)
        left_inv := fun h ↦ by
          change -YangBaxter.LinearCycleSet.sigma (-(lcdot h h)) (-(lcdot h h)) = h
          rw [YangBaxter.LinearCycleSet.sigma_neg_right, neg_neg,
            ← YangBaxter.LinearCycleSet.sqInv_apply]
          exact YangBaxter.LinearCycleSet.sqInv_sqMap h
        right_inv := fun y ↦ by
          change lcdot (-lcdot (-y) (-y)) (-lcdot (-y) (-y)) = y
          have h1 : -lcdot (-y) (-y) = YangBaxter.LinearCycleSet.sqInv y := by
            change -YangBaxter.LinearCycleSet.sigma (-y) (-y) = YangBaxter.LinearCycleSet.sqInv y
            rw [YangBaxter.LinearCycleSet.sqInv_apply, YangBaxter.LinearCycleSet.sigma_neg_right,
              neg_neg]
          rw [h1]
          exact YangBaxter.LinearCycleSet.sqMap_sqInv y } :=
  Equiv.ext fun _ ↦ rfl

/-- Evaluation of `sqMapPerm` on a linear cycle set. -/
theorem sqMapPerm_apply (h : H) : sqMapPerm H h = lcdot h h := rfl

/-- Evaluation of `(sqMapPerm H).symm` on a linear cycle set. -/
theorem sqMapPerm_symm_apply (y : H) : (sqMapPerm H).symm y = -lcdot (-y) (-y) := by
  change YangBaxter.LinearCycleSet.sqInv y = -YangBaxter.LinearCycleSet.sigma (-y) (-y)
  rw [YangBaxter.LinearCycleSet.sqInv_apply, YangBaxter.LinearCycleSet.sigma_neg_right, neg_neg]

/-- Every linear cycle set (of arbitrary cardinality) is non-degenerate as a cycle set. -/
theorem instIsNondegenerate : CycleSet.IsNondegenerate H :=
  YangBaxter.LinearCycleSet.instIsNondegenerate

variable (H) in
/-- Bundled canonical `NondegenerateCycleSet` associated to a linear cycle set $H$. -/
@[expose] def toNondegenerateCycleSet : NondegenerateCycleSet H :=
  YangBaxter.LinearCycleSet.toNondegenerateCycleSet H

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSet.toNondegenerateCycleSet`. -/
theorem toNondegenerateCycleSet_def :
    toNondegenerateCycleSet H =
      { toCycleSet := instCycleSet, bijective_sqMap := (sqMapPerm H).bijective } := rfl

variable (H) in
/-- Rump's canonical `LeftBrace` structure on a linear cycle set $H$, sharing $(H, +)$ and
equipping $H$ with multiplication $h * l = h + (-(h \cdot h)) \cdot l$, identity $0$, and inverse
$-(h \cdot h)$. -/
@[instance_reducible, expose] def toLeftBrace : LeftBrace H where
  toAddCommGroup := inferInstance
  one := 0
  mul := braceMul
  inv := braceInv
  mul_assoc := braceMul_assoc
  one_mul := zero_braceMul
  mul_one := braceMul_zero
  inv_mul_cancel := braceInv_braceMul_cancel
  mul_add_add_self := braceMul_add_add_self

/-- Multiplication in `LinearCycleSet.toLeftBrace H` is `braceMul`. -/
theorem toLeftBrace_mul (h l : H) :
    (toLeftBrace H).toGroup.mul h l = h + lcdot (-lcdot h h) l := rfl

/-- Multiplicative identity in `LinearCycleSet.toLeftBrace H` is $0$. -/
theorem toLeftBrace_one :
    (toLeftBrace H).toGroup.one = (0 : H) := rfl

/-- Multiplicative inverse in `LinearCycleSet.toLeftBrace H` is $-(h \cdot h)$. -/
theorem toLeftBrace_inv (h : H) :
    (toLeftBrace H).toGroup.inv h = -lcdot h h := rfl

/-- The $\lambda$-action of `LinearCycleSet.toLeftBrace H` is
$\lambda_h(l) = (-(h \cdot h)) \cdot l$. -/
theorem toLeftBrace_lambda_apply (h l : H) :
    @LeftBrace.lambda H (toLeftBrace H) h l = lcdot (-lcdot h h) l := by
  change -h + braceMul h l = lcdot (-lcdot h h) l
  rw [braceMul_apply, neg_add_cancel_left]

/-- Rump's permutation $\sigma_h(l)$ of `LinearCycleSet.toLeftBrace H` recovers $h \cdot l$. -/
theorem toLeftBrace_sigmaPerm_apply (h l : H) :
    @LeftBrace.sigmaPerm H (toLeftBrace H) h l = lcdot h l := by
  change @LeftBrace.lambda H (toLeftBrace H) (braceInv h) l = lcdot h l
  rw [toLeftBrace_lambda_apply]
  change lcdot (braceInv (braceInv h)) l = lcdot h l
  rw [braceInv_braceInv]

end BasicIdentities

end LinearCycleSet


/-- Rump's canonical `YangBaxter.LinearCycleSet` structure on any left brace $A$, sharing $(A, +)$
and setting $\sigma_a(b) = \lambda_{a^{-1}}(b)$. -/
@[instance_reducible, expose] def toLinearCycleSet (A : Type*) [LeftBrace A] :
    LeftBrace.LinearCycleSet A where
  toAddCommGroup := inferInstance
  sigma := sigmaPerm
  sigma_add a b c := map_add (lambda a⁻¹) b c
  add_sigma a b c := by
    simp only [sigmaPerm_apply]
    have hab : a + b = a * lambda a⁻¹ b := add_eq_mul_lambda_inv a b
    have hinv : (a + b)⁻¹ = (lambda a⁻¹ b)⁻¹ * a⁻¹ := by rw [hab, mul_inv_rev]
    rw [hinv, lambda_mul_apply]

/-- Evaluation of `lcdot` in `LeftBrace.toLinearCycleSet A`. -/
@[simp, grind =]
theorem toLinearCycleSet_lcdot {A : Type*} [LeftBrace A] (a b : A) :
    @LeftBrace.LinearCycleSet.lcdot A (toLinearCycleSet A) a b = lambda a⁻¹ b := rfl

/-- Under `MulOpposite.opEquiv`, the linear cycle set `LeftBrace.toLinearCycleSet A` is
isomorphic to the linear cycle set associated to the opposite right brace
`LeftBrace.toRightBraceMulOpposite`. -/
@[expose] def toLinearCycleSetMulOppositeEquiv (A : Type*) [L : LeftBrace A] :
    @YangBaxter.LinearCycleSetEquiv A Aᵐᵒᵖ (toLinearCycleSet A)
      (LeftBrace.toRightBraceMulOpposite L).toLinearCycleSet :=
  let _ : YangBaxter.LinearCycleSet A := toLinearCycleSet A
  let _ : YangBaxter.RightBrace Aᵐᵒᵖ := LeftBrace.toRightBraceMulOpposite L
  let _ : YangBaxter.LinearCycleSet Aᵐᵒᵖ := YangBaxter.RightBrace.toLinearCycleSet inferInstance
  { toFun := MulOpposite.op
    invFun := MulOpposite.unop
    left_inv := MulOpposite.unop_op
    right_inv := MulOpposite.op_unop
    map_add' := fun _ _ ↦ rfl
    map_sigma' := fun x y ↦ by
      change MulOpposite.op (lambda x⁻¹ y) =
        YangBaxter.LinearCycleSet.sigma (MulOpposite.op x) (MulOpposite.op y)
      apply (YangBaxter.RightBrace.lambdaOpAddEquiv (MulOpposite.op x)).injective
      rw [YangBaxter.RightBrace.toLinearCycleSet_sigma_apply, AddEquiv.apply_symm_apply,
        YangBaxter.RightBrace.lambdaOpAddEquiv_apply, YangBaxter.RightBrace.lambdaOpFun_apply]
      change MulOpposite.op (x * lambda x⁻¹ y - x) = MulOpposite.op y
      rw [mul_eq_add_lambda, add_sub_cancel_left, ← lambda_mul_apply, mul_inv_cancel,
        lambda_one_apply] }

/-- Converting a linear cycle set $H$ to a left brace and back recovers the original
`LinearCycleSet` structure. -/
@[simp]
theorem toLinearCycleSet_toLeftBrace (H : Type*) [inst : LeftBrace.LinearCycleSet H] :
    @toLinearCycleSet H (LeftBrace.LinearCycleSet.toLeftBrace H) = inst := by
  refine LeftBrace.LinearCycleSet.ext (fun _ _ ↦ rfl) fun h l ↦ ?_
  exact @LeftBrace.LinearCycleSet.toLeftBrace_sigmaPerm_apply H inst h l


namespace LinearCycleSet

/-- Converting a left brace $A$ to a linear cycle set and back recovers the original `LeftBrace`
structure. -/
@[simp]
theorem toLeftBrace_toLinearCycleSet (A : Type*) [inst : LeftBrace A] :
    @toLeftBrace A (LeftBrace.toLinearCycleSet A) = inst := by
  generalize hlb : @toLeftBrace A (LeftBrace.toLinearCycleSet A) = lb
  have hgrp : lb.toGroup = inst.toGroup := @Group.ext A lb.toGroup inst.toGroup
    (funext fun a ↦ funext fun b ↦ by
      subst hlb
      change (@toLeftBrace A (LeftBrace.toLinearCycleSet A)).toGroup.mul a b = a * b
      rw [@toLeftBrace_mul A (LeftBrace.toLinearCycleSet A) a b,
        LeftBrace.toLinearCycleSet_lcdot, LeftBrace.toLinearCycleSet_lcdot]
      have hsq : LeftBrace.lambda a⁻¹ a = -a⁻¹ := LeftBrace.sqMap_eq_neg_inv a
      rw [hsq, neg_neg, inv_inv, ← LeftBrace.mul_eq_add_lambda])
  have hadd : lb.toAddCommGroup = inst.toAddCommGroup := by
    subst hlb; rfl
  rcases lb with @⟨g_add₁, g_mul₁, _⟩
  rcases inst with @⟨g_add₂, g_mul₂, _⟩
  dsimp only at hadd hgrp
  subst hadd hgrp
  rfl

/-- Rump's canonical bijection between `LinearCycleSet` structures and `LeftBrace` structures on a
type $H$. -/
@[expose] def equivLeftBrace (H : Type*) : LinearCycleSet H ≃ LeftBrace H where
  toFun := fun inst ↦ @toLeftBrace H inst
  invFun := fun inst ↦ @LeftBrace.toLinearCycleSet H inst
  left_inv := fun inst ↦ @LeftBrace.toLinearCycleSet_toLeftBrace H inst
  right_inv := fun inst ↦ @toLeftBrace_toLinearCycleSet H inst

/-- Definitional equality for `LeftBrace.LinearCycleSet.equivLeftBrace`. -/
theorem equivLeftBrace_def (H : Type*) :
    equivLeftBrace H =
      { toFun := fun inst ↦ @toLeftBrace H inst
        invFun := fun inst ↦ @LeftBrace.toLinearCycleSet H inst
        left_inv := fun inst ↦ @LeftBrace.toLinearCycleSet_toLeftBrace H inst
        right_inv := fun inst ↦ @toLeftBrace_toLinearCycleSet H inst } := rfl

/-- Applying `equivLeftBrace` constructs `LinearCycleSet.toLeftBrace`. -/
@[simp, grind =]
theorem equivLeftBrace_apply {H : Type*} (inst : LinearCycleSet H) :
    equivLeftBrace H inst = @toLeftBrace H inst := rfl

/-- Applying `(equivLeftBrace H).symm` constructs `LeftBrace.toLinearCycleSet`. -/
@[simp, grind =]
theorem equivLeftBrace_symm_apply {H : Type*} (inst : LeftBrace H) :
    (equivLeftBrace H).symm inst = @LeftBrace.toLinearCycleSet H inst := rfl

/-! ### Trivial linear cycle sets -/

/-- Alias for `YangBaxter.LinearCycleSet.IsTrivial`. -/
abbrev IsTrivial := YangBaxter.LinearCycleSet.IsTrivial

/-- Definitional equality for `LeftBrace.LinearCycleSet.IsTrivial`. -/
theorem isTrivial_def (H : Type*) [LinearCycleSet H] :
    IsTrivial H = (∀ h l : H, lcdot h l = l) := rfl

/-- Unfolding characterization of `LeftBrace.LinearCycleSet.IsTrivial`. -/
theorem isTrivial_iff {H : Type*} [LinearCycleSet H] :
    IsTrivial H ↔ ∀ h l : H, lcdot h l = l := Iff.rfl

/-- `LinearCycleSet.toLeftBrace H` is a trivial left brace if and only if $H$ is a trivial linear
cycle set. -/
theorem isTrivial_toLeftBrace_iff (H : Type*) [LinearCycleSet H] :
    @LeftBrace.IsTrivial H (toLeftBrace H) ↔ IsTrivial H := by
  rw [@LeftBrace.isTrivial_iff_forall_sigma_eq H (toLeftBrace H), isTrivial_iff]
  refine forall_congr' fun h ↦ forall_congr' fun l ↦ ?_
  change @LeftBrace.sigmaPerm H (toLeftBrace H) h l = l ↔ lcdot h l = l
  rw [toLeftBrace_sigmaPerm_apply]

end LinearCycleSet


/-- `LeftBrace.toLinearCycleSet A` is a trivial linear cycle set if and only if $A$ is a trivial
left brace. -/
theorem isTrivial_toLinearCycleSet_iff (A : Type*) [LeftBrace A] :
    @LeftBrace.LinearCycleSet.IsTrivial A (toLinearCycleSet A) ↔ IsTrivial A := by
  rw [← @LeftBrace.LinearCycleSet.isTrivial_toLeftBrace_iff A (toLinearCycleSet A),
    LeftBrace.LinearCycleSet.toLeftBrace_toLinearCycleSet]


/-- Canonical alias for `YangBaxter.TrivialLinearCycleSet`. -/
abbrev TrivialLinearCycleSet := YangBaxter.TrivialLinearCycleSet

namespace TrivialLinearCycleSet

variable {G : Type*}

/-- Extensionality for `TrivialLinearCycleSet G`. -/
theorem ext {x y : TrivialLinearCycleSet G} (h : x.toAdd = y.toAdd) : x = y :=
  YangBaxter.TrivialLinearCycleSet.ext h

/-- Extracting `toAdd` after `ofAdd` is the identity. -/
theorem toAdd_ofAdd (g : G) : (YangBaxter.TrivialLinearCycleSet.ofAdd g).toAdd = g := rfl

/-- Wrapping `toAdd` in `ofAdd` recovers the element. -/
theorem ofAdd_toAdd (x : TrivialLinearCycleSet G) :
    YangBaxter.TrivialLinearCycleSet.ofAdd x.toAdd = x := rfl

variable (G) in
/-- Canonical equivalence between `TrivialLinearCycleSet G` and $G$. -/
abbrev equiv : TrivialLinearCycleSet G ≃ G :=
  YangBaxter.TrivialLinearCycleSet.equiv G

variable (G) in
/-- Definitional equality for `LeftBrace.TrivialLinearCycleSet.equiv`. -/
theorem equiv_def :
    equiv G = ⟨YangBaxter.TrivialLinearCycleSet.toAdd, YangBaxter.TrivialLinearCycleSet.ofAdd,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `TrivialLinearCycleSet.equiv`. -/
theorem equiv_apply (x : TrivialLinearCycleSet G) : equiv G x = x.toAdd := rfl

/-- Evaluation of `(TrivialLinearCycleSet.equiv G).symm`. -/
theorem equiv_symm_apply (g : G) :
    (equiv G).symm g = YangBaxter.TrivialLinearCycleSet.ofAdd g := rfl

/-- Additive commutative group structure on `TrivialLinearCycleSet G` inherited from $G$. -/
@[instance_reducible, expose] def instAddCommGroup [AddCommGroup G] :
    AddCommGroup (TrivialLinearCycleSet G) :=
  YangBaxter.TrivialLinearCycleSet.instAddCommGroup

/-- Underlying value of $0$ in `TrivialLinearCycleSet G`. -/
theorem toAdd_zero [AddCommGroup G] : (0 : TrivialLinearCycleSet G).toAdd = 0 := rfl

/-- Underlying value of a sum in `TrivialLinearCycleSet G`. -/
theorem toAdd_add [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    (x + y).toAdd = x.toAdd + y.toAdd := rfl

/-- Underlying value of a negation in `TrivialLinearCycleSet G`. -/
theorem toAdd_neg [AddCommGroup G] (x : TrivialLinearCycleSet G) : (-x).toAdd = -x.toAdd := rfl

/-- Underlying value of a difference in `TrivialLinearCycleSet G`. -/
theorem toAdd_sub [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    (x - y).toAdd = x.toAdd - y.toAdd := rfl

/-- Underlying value of an $\mathbb{N}$-multiple in `TrivialLinearCycleSet G`. -/
theorem toAdd_nsmul [AddCommGroup G] (n : ℕ) (x : TrivialLinearCycleSet G) :
    (n • x).toAdd = n • x.toAdd := rfl

/-- Underlying value of a $\mathbb{Z}$-multiple in `TrivialLinearCycleSet G`. -/
theorem toAdd_zsmul [AddCommGroup G] (n : ℤ) (x : TrivialLinearCycleSet G) :
    (n • x).toAdd = n • x.toAdd := rfl

variable (G) in
/-- Additive group isomorphism between `TrivialLinearCycleSet G` and $G$. -/
abbrev addEquiv [AddCommGroup G] : TrivialLinearCycleSet G ≃+ G :=
  YangBaxter.TrivialLinearCycleSet.addEquiv G

variable (G) in
/-- Definitional equality for `LeftBrace.TrivialLinearCycleSet.addEquiv`. -/
theorem addEquiv_def [AddCommGroup G] :
    addEquiv G = { toEquiv := equiv G, map_add' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `TrivialLinearCycleSet.addEquiv`. -/
theorem addEquiv_apply [AddCommGroup G] (x : TrivialLinearCycleSet G) :
    addEquiv G x = x.toAdd := rfl

/-- Evaluation of `(TrivialLinearCycleSet.addEquiv G).symm`. -/
theorem addEquiv_symm_apply [AddCommGroup G] (g : G) :
    (addEquiv G).symm g = YangBaxter.TrivialLinearCycleSet.ofAdd g := rfl

/-- Canonical trivial `LinearCycleSet` instance on `TrivialLinearCycleSet G` with
$x \cdot y = y$. -/
@[instance_reducible, expose] def instLinearCycleSet [AddCommGroup G] :
    LinearCycleSet (TrivialLinearCycleSet G) :=
  YangBaxter.TrivialLinearCycleSet.instLinearCycleSet

/-- On `TrivialLinearCycleSet G`, every left translation acts as the identity. -/
theorem lcdot_eq [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    LinearCycleSet.lcdot x y = y := rfl

/-- `TrivialLinearCycleSet G` satisfies `LinearCycleSet.IsTrivial`. -/
theorem isTrivial [AddCommGroup G] : LinearCycleSet.IsTrivial (TrivialLinearCycleSet G) :=
  YangBaxter.TrivialLinearCycleSet.isTrivial

/-- `Nontrivial` instance on `TrivialLinearCycleSet G`. -/
theorem instNontrivial [Nontrivial G] : Nontrivial (TrivialLinearCycleSet G) :=
  YangBaxter.TrivialLinearCycleSet.instNontrivial

/-- `Fintype` instance on `TrivialLinearCycleSet G`. -/
@[instance_reducible, expose] def instFintype [Fintype G] : Fintype (TrivialLinearCycleSet G) :=
  YangBaxter.TrivialLinearCycleSet.instFintype

/-- `Finite` instance on `TrivialLinearCycleSet G`. -/
theorem instFinite [Finite G] : Finite (TrivialLinearCycleSet G) :=
  YangBaxter.TrivialLinearCycleSet.instFinite

/-- `DecidableEq` instance on `TrivialLinearCycleSet G`. -/
@[expose] def instDecidableEq [DecidableEq G] : DecidableEq (TrivialLinearCycleSet G) :=
  YangBaxter.TrivialLinearCycleSet.instDecidableEq

end TrivialLinearCycleSet

/-! ### Morphisms and equivalences of linear cycle sets -/

/-- Canonical alias for `YangBaxter.LinearCycleSetHom`. -/
abbrev LinearCycleSetHom := YangBaxter.LinearCycleSetHom

namespace LinearCycleSetHom

variable {H K L M : Type*}
  [LinearCycleSet H] [LinearCycleSet K] [LinearCycleSet L] [LinearCycleSet M]

/-- `FunLike` instance for homomorphisms of linear cycle sets. -/
@[instance_reducible, expose] def instFunLike : FunLike (LinearCycleSetHom H K) H K :=
  YangBaxter.LinearCycleSetHom.instFunLike

/-- Every `LinearCycleSetHom` is an additive monoid homomorphism. -/
theorem instAddMonoidHomClass :
    AddMonoidHomClass (LinearCycleSetHom H K) H K :=
  YangBaxter.LinearCycleSetHom.instAddMonoidHomClass

/-- Extensionality for `LinearCycleSetHom`. -/
theorem ext {f g : LinearCycleSetHom H K} (h : ∀ x : H, f x = g x) : f = g :=
  YangBaxter.LinearCycleSetHom.ext h

/-- Coercing `f.toAddMonoidHom` agrees with direct evaluation of `f`. -/
theorem toAddMonoidHom_apply (f : LinearCycleSetHom H K) (x : H) :
    f.toAddMonoidHom x = f x := rfl

/-- Every homomorphism of linear cycle sets intertwines `lcdot`. -/
theorem map_lcdot (f : LinearCycleSetHom H K) (h l : H) :
    f (LinearCycleSet.lcdot h l) = LinearCycleSet.lcdot (f h) (f l) :=
  f.map_sigma h l

/-- Every homomorphism of linear cycle sets intertwines inverse left translations. -/
theorem map_lcdotAddEquiv_symm (f : LinearCycleSetHom H K) (h l : H) :
    f ((LinearCycleSet.lcdotAddEquiv h).symm l) =
      (LinearCycleSet.lcdotAddEquiv (f h)).symm (f l) :=
  f.map_sigma_symm h l

/-- Underlying `CycleSetHom` of a homomorphism of linear cycle sets. -/
abbrev toCycleSetHom (f : LinearCycleSetHom H K) : CycleSetHom H K :=
  YangBaxter.LinearCycleSetHom.toCycleSetHom f

/-- Definitional equality for `LeftBrace.LinearCycleSetHom.toCycleSetHom`. -/
theorem toCycleSetHom_def (f : LinearCycleSetHom H K) :
    f.toCycleSetHom = ⟨f, f.map_lcdot⟩ := rfl

/-- Evaluation of `f.toCycleSetHom`. -/
theorem toCycleSetHom_apply (f : LinearCycleSetHom H K) (x : H) :
    f.toCycleSetHom x = f x := rfl

variable (H) in
/-- Identity homomorphism on a linear cycle set $H$. -/
abbrev id : LinearCycleSetHom H H :=
  YangBaxter.LinearCycleSetHom.id H

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSetHom.id`. -/
theorem id_def :
    LinearCycleSetHom.id H =
      { toAddMonoidHom := AddMonoidHom.id H, map_sigma' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `LinearCycleSetHom.id`. -/
theorem id_apply (x : H) : LinearCycleSetHom.id H x = x := rfl

/-- Composition of linear cycle set homomorphisms. -/
abbrev comp (g : LinearCycleSetHom K L) (f : LinearCycleSetHom H K) :
    LinearCycleSetHom H L :=
  YangBaxter.LinearCycleSetHom.comp g f

/-- Definitional equality for `LeftBrace.LinearCycleSetHom.comp`. -/
theorem comp_def (g : LinearCycleSetHom K L) (f : LinearCycleSetHom H K) :
    g.comp f =
      { toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
        map_sigma' := (g.comp f).map_sigma' } := rfl

/-- Evaluation of a composite linear cycle set homomorphism. -/
theorem comp_apply (g : LinearCycleSetHom K L) (f : LinearCycleSetHom H K) (x : H) :
    (g.comp f) x = g (f x) := rfl

/-- Right identity law for composition of linear cycle set homomorphisms. -/
theorem comp_id (f : LinearCycleSetHom H K) : f.comp (LinearCycleSetHom.id H) = f :=
  YangBaxter.LinearCycleSetHom.comp_id f

/-- Left identity law for composition of linear cycle set homomorphisms. -/
theorem id_comp (f : LinearCycleSetHom H K) : (LinearCycleSetHom.id K).comp f = f :=
  YangBaxter.LinearCycleSetHom.id_comp f

/-- Associativity of composition of linear cycle set homomorphisms. -/
theorem comp_assoc (h : LinearCycleSetHom L M) (g : LinearCycleSetHom K L)
    (f : LinearCycleSetHom H K) :
    h.comp (g.comp f) = (h.comp g).comp f :=
  YangBaxter.LinearCycleSetHom.comp_assoc h g f

/-- Additive kernel `{x : H | f x = 0}` of a linear cycle set homomorphism. -/
abbrev ker (f : LinearCycleSetHom H K) : AddSubgroup H :=
  YangBaxter.LinearCycleSetHom.ker f

/-- Definitional equality for `LeftBrace.LinearCycleSetHom.ker`. -/
theorem ker_def (f : LinearCycleSetHom H K) : f.ker = f.toAddMonoidHom.ker := rfl

/-- Membership in `f.ker` holds if and only if $f(x) = 0$. -/
theorem mem_ker (f : LinearCycleSetHom H K) {x : H} : x ∈ f.ker ↔ f x = 0 := Iff.rfl

/-- Additive range of a linear cycle set homomorphism. -/
abbrev range (f : LinearCycleSetHom H K) : AddSubgroup K :=
  YangBaxter.LinearCycleSetHom.range f

/-- Definitional equality for `LeftBrace.LinearCycleSetHom.range`. -/
theorem range_def (f : LinearCycleSetHom H K) : f.range = f.toAddMonoidHom.range := rfl

/-- Membership in `f.range` holds if and only if $y$ lies in the image of $f$. -/
theorem mem_range (f : LinearCycleSetHom H K) {y : K} : y ∈ f.range ↔ ∃ x : H, f x = y := Iff.rfl

/-- Rump's functorial conversion of a `LinearCycleSetHom H K` into a `LeftBraceHom` between
`LinearCycleSet.toLeftBrace H` and `LinearCycleSet.toLeftBrace K`. -/
@[expose] def toLeftBraceHom (f : LinearCycleSetHom H K) :
    @LeftBraceHom H K (LinearCycleSet.toLeftBrace H) (LinearCycleSet.toLeftBrace K) :=
  let _ : LeftBrace H := LinearCycleSet.toLeftBrace H
  let _ : LeftBrace K := LinearCycleSet.toLeftBrace K
  { toFun := f
    map_zero' := map_zero f
    map_add' := map_add f
    map_one' := map_zero f
    map_mul' := fun h l ↦ by
      change f (h + LinearCycleSet.lcdot (-LinearCycleSet.lcdot h h) l) =
        f h + LinearCycleSet.lcdot (-LinearCycleSet.lcdot (f h) (f h)) (f l)
      rw [map_add, f.map_lcdot, map_neg, f.map_lcdot] }

end LinearCycleSetHom


/-- Rump's functorial conversion of a `LeftBraceHom A B` into a `LeftBrace.LinearCycleSetHom`
between `toLinearCycleSet A` and `toLinearCycleSet B`. -/
@[expose] def homToLinearCycleSetHom {A B : Type*} [LeftBrace A] [LeftBrace B]
    (f : LeftBraceHom A B) :
    @LeftBrace.LinearCycleSetHom A B (toLinearCycleSet A) (toLinearCycleSet B) :=
  let _ : LeftBrace.LinearCycleSet A := toLinearCycleSet A
  let _ : LeftBrace.LinearCycleSet B := toLinearCycleSet B
  { toAddMonoidHom := f.toAddMonoidHom
    map_sigma' := fun a b ↦ by
      change f (lambda a⁻¹ b) = lambda (f a)⁻¹ (f b)
      rw [f.map_lambda, map_inv] }


/-- Canonical alias for `YangBaxter.LinearCycleSetEquiv`. -/
abbrev LinearCycleSetEquiv := YangBaxter.LinearCycleSetEquiv

namespace LinearCycleSetEquiv

variable {H K L : Type*} [LinearCycleSet H] [LinearCycleSet K] [LinearCycleSet L]

/-- `EquivLike` instance for equivalences of linear cycle sets. -/
@[instance_reducible, expose] def instEquivLike : EquivLike (LinearCycleSetEquiv H K) H K :=
  YangBaxter.LinearCycleSetEquiv.instEquivLike

/-- Every `LinearCycleSetEquiv` is an additive group equivalence. -/
theorem instAddEquivClass :
    AddEquivClass (LinearCycleSetEquiv H K) H K :=
  YangBaxter.LinearCycleSetEquiv.instAddEquivClass

/-- Extensionality for `LinearCycleSetEquiv`. -/
theorem ext {e₁ e₂ : LinearCycleSetEquiv H K} (h : ∀ x : H, e₁ x = e₂ x) : e₁ = e₂ :=
  YangBaxter.LinearCycleSetEquiv.ext h

/-- Coercing `e.toAddEquiv` agrees with direct evaluation of `e`. -/
theorem toAddEquiv_apply (e : LinearCycleSetEquiv H K) (x : H) : e.toAddEquiv x = e x := rfl

/-- Every equivalence of linear cycle sets intertwines `lcdot`. -/
theorem map_lcdot (e : LinearCycleSetEquiv H K) (h l : H) :
    e (LinearCycleSet.lcdot h l) = LinearCycleSet.lcdot (e h) (e l) :=
  e.map_sigma h l

/-- Underlying `LinearCycleSetHom` of a linear cycle set equivalence. -/
abbrev toLinearCycleSetHom (e : LinearCycleSetEquiv H K) : LinearCycleSetHom H K :=
  YangBaxter.LinearCycleSetEquiv.toLinearCycleSetHom e

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.toLinearCycleSetHom`. -/
theorem toLinearCycleSetHom_def (e : LinearCycleSetEquiv H K) :
    e.toLinearCycleSetHom =
      { toAddMonoidHom := e.toAddEquiv.toAddMonoidHom, map_sigma' := e.map_lcdot } := rfl

/-- Evaluation of `e.toLinearCycleSetHom`. -/
theorem toLinearCycleSetHom_apply (e : LinearCycleSetEquiv H K) (x : H) :
    e.toLinearCycleSetHom x = e x := rfl

/-- Underlying `CycleSetEquiv` of a linear cycle set equivalence. -/
abbrev toCycleSetEquiv (e : LinearCycleSetEquiv H K) : CycleSetEquiv H K :=
  YangBaxter.LinearCycleSetEquiv.toCycleSetEquiv e

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.toCycleSetEquiv`. -/
theorem toCycleSetEquiv_def (e : LinearCycleSetEquiv H K) :
    e.toCycleSetEquiv = ⟨e.toAddEquiv.toEquiv, e.map_lcdot⟩ := rfl

/-- Evaluation of `e.toCycleSetEquiv`. -/
theorem toCycleSetEquiv_apply (e : LinearCycleSetEquiv H K) (x : H) :
    e.toCycleSetEquiv x = e x := rfl

/-- Evaluation of `e.toCycleSetEquiv.symm`. -/
theorem toCycleSetEquiv_symm_apply (e : LinearCycleSetEquiv H K) (y : K) :
    e.toCycleSetEquiv.symm y = e.symm y := rfl

variable (H) in
/-- Identity equivalence of a linear cycle set $H$. -/
abbrev refl : LinearCycleSetEquiv H H :=
  YangBaxter.LinearCycleSetEquiv.refl H

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.refl`. -/
theorem refl_def :
    LinearCycleSetEquiv.refl H =
      { toAddEquiv := AddEquiv.refl H, map_sigma' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `LinearCycleSetEquiv.refl`. -/
theorem refl_apply (x : H) : LinearCycleSetEquiv.refl H x = x := rfl

/-- Inverse of a linear cycle set equivalence. -/
abbrev symm (e : LinearCycleSetEquiv H K) : LinearCycleSetEquiv K H :=
  YangBaxter.LinearCycleSetEquiv.symm e

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.symm`. -/
theorem symm_def (e : LinearCycleSetEquiv H K) :
    e.symm = ⟨e.toAddEquiv.symm, e.symm.map_sigma'⟩ := rfl

/-- Applying `e.toAddEquiv.symm` agrees with `e.symm`. -/
theorem toAddEquiv_symm_apply (e : LinearCycleSetEquiv H K) (y : K) :
    e.toAddEquiv.symm y = e.symm y := rfl

/-- Applying `e` after `e.symm` yields the identity. -/
theorem apply_symm_apply (e : LinearCycleSetEquiv H K) (y : K) : e (e.symm y) = y :=
  e.toAddEquiv.apply_symm_apply y

/-- Applying `e.symm` after `e` yields the identity. -/
theorem symm_apply_apply (e : LinearCycleSetEquiv H K) (x : H) : e.symm (e x) = x :=
  e.toAddEquiv.symm_apply_apply x

/-- Double inverse of a `LinearCycleSetEquiv` recovers the original equivalence. -/
theorem symm_symm (e : LinearCycleSetEquiv H K) : e.symm.symm = e :=
  YangBaxter.LinearCycleSetEquiv.symm_symm e

/-- Composition of equivalences of linear cycle sets. -/
abbrev trans (e₁ : LinearCycleSetEquiv H K) (e₂ : LinearCycleSetEquiv K L) :
    LinearCycleSetEquiv H L :=
  YangBaxter.LinearCycleSetEquiv.trans e₁ e₂

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.trans`. -/
theorem trans_def (e₁ : LinearCycleSetEquiv H K) (e₂ : LinearCycleSetEquiv K L) :
    e₁.trans e₂ =
      { toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
        map_sigma' := (e₁.trans e₂).map_sigma' } := rfl

/-- Evaluation of a composite linear cycle set equivalence. -/
theorem trans_apply (e₁ : LinearCycleSetEquiv H K) (e₂ : LinearCycleSetEquiv K L) (x : H) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Evaluation of the inverse of a composite linear cycle set equivalence. -/
theorem trans_symm_apply (e₁ : LinearCycleSetEquiv H K) (e₂ : LinearCycleSetEquiv K L) (z : L) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Upgrade a bijective `LinearCycleSetHom` to a `LinearCycleSetEquiv`. -/
noncomputable abbrev ofBijective (f : LinearCycleSetHom H K)
    (hf : Function.Bijective f) : LinearCycleSetEquiv H K :=
  YangBaxter.LinearCycleSetEquiv.ofBijective f hf

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.ofBijective`. -/
theorem ofBijective_def (f : LinearCycleSetHom H K) (hf : Function.Bijective f) :
    ofBijective f hf =
      { toAddEquiv := AddEquiv.ofBijective f.toAddMonoidHom hf,
        map_sigma' := f.map_lcdot } := rfl

/-- Evaluation of `LinearCycleSetEquiv.ofBijective`. -/
theorem ofBijective_apply (f : LinearCycleSetHom H K) (hf : Function.Bijective f) (x : H) :
    ofBijective f hf x = f x := rfl

end LinearCycleSetEquiv

/-! ### Ideals, central ideals, socle, center, and LeftBrace ideal bridge -/

namespace LinearCycleSet

section IdealsAndCenter

variable {H : Type*} [LinearCycleSet H]

/-- Alias for `YangBaxter.LinearCycleSet.IsIdeal`. -/
abbrev IsIdeal := @YangBaxter.LinearCycleSet.IsIdeal

/-- Left-translation invariance of an ideal in terms of `lcdot`. -/
theorem IsIdeal.lcdot_mem {I : AddSubgroup H} [hI : IsIdeal I] (h : H) {y : H} (hy : y ∈ I) :
    lcdot h y ∈ I :=
  hI.sigma_mem h hy

/-- Trivial left action modulo an ideal in terms of `lcdot`. -/
theorem IsIdeal.lcdot_sub_mem {I : AddSubgroup H} [hI : IsIdeal I] {y : H} (hy : y ∈ I) (h : H) :
    lcdot y h - h ∈ I :=
  hI.sigma_sub_mem hy h

/-- Unfolding characterization of `LeftBrace.LinearCycleSet.IsIdeal`. -/
theorem isIdeal_iff {I : AddSubgroup H} :
    IsIdeal I ↔
      (∀ h : H, ∀ {y : H}, y ∈ I → lcdot h y ∈ I) ∧
        (∀ {y : H}, y ∈ I → ∀ h : H, lcdot y h - h ∈ I) :=
  YangBaxter.LinearCycleSet.isIdeal_iff

/-- The zero subgroup $\bot \le H$ is an ideal of $H$. -/
theorem instIsIdealBot : IsIdeal (⊥ : AddSubgroup H) :=
  YangBaxter.LinearCycleSet.instIsIdealBot

/-- The whole group $\top \le H$ is an ideal of $H$. -/
theorem instIsIdealTop : IsIdeal (⊤ : AddSubgroup H) :=
  YangBaxter.LinearCycleSet.instIsIdealTop

end IdealsAndCenter

end LinearCycleSet

namespace LinearCycleSetHom

/-- The kernel of any linear cycle set homomorphism $f : H \to K$ is an ideal of $H$. -/
theorem instIsIdealKer {H K : Type*} [LinearCycleSet H] [LinearCycleSet K]
    (f : LinearCycleSetHom H K) : LinearCycleSet.IsIdeal f.ker :=
  YangBaxter.LinearCycleSetHom.instIsIdealKer f

end LinearCycleSetHom

namespace LinearCycleSet

section SocleAndCenter

variable {H : Type*} [LinearCycleSet H]

/-- Alias for `YangBaxter.LinearCycleSet.IsCentralIdeal`. -/
abbrev IsCentralIdeal := @YangBaxter.LinearCycleSet.IsCentralIdeal

/-- Trivial left action by elements of a central ideal in terms of `lcdot`. -/
theorem IsCentralIdeal.lcdot_left_eq {I : AddSubgroup H} [hI : IsCentralIdeal I] {y : H}
    (hy : y ∈ I) (h : H) : lcdot y h = h :=
  hI.sigma_left_eq hy h

/-- Trivial action on elements of a central ideal in terms of `lcdot`. -/
theorem IsCentralIdeal.lcdot_right_eq {I : AddSubgroup H} [hI : IsCentralIdeal I] (h : H) {y : H}
    (hy : y ∈ I) : lcdot h y = y :=
  hI.sigma_right_eq h hy

/-- Unfolding characterization of `LeftBrace.LinearCycleSet.IsCentralIdeal`. -/
theorem isCentralIdeal_iff {I : AddSubgroup H} :
    IsCentralIdeal I ↔
      (∀ {y : H}, y ∈ I → ∀ h : H, lcdot y h = h) ∧
        (∀ h : H, ∀ {y : H}, y ∈ I → lcdot h y = y) :=
  YangBaxter.LinearCycleSet.isCentralIdeal_iff

/-- Every central ideal of a linear cycle set is in particular an ideal. -/
theorem IsCentralIdeal.toIsIdeal (I : AddSubgroup H) [hI : IsCentralIdeal I] : IsIdeal I :=
  YangBaxter.LinearCycleSet.IsCentralIdeal.toIsIdeal I

/-- The zero subgroup $\bot \le H$ is a central ideal of $H$. -/
theorem instIsCentralIdealBot : IsCentralIdeal (⊥ : AddSubgroup H) :=
  YangBaxter.LinearCycleSet.instIsCentralIdealBot

variable (H) in
/-- Alias for `YangBaxter.LinearCycleSet.socle`. -/
abbrev socle : AddSubgroup H := YangBaxter.LinearCycleSet.socle H

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSet.socle`. -/
theorem socle_def :
    socle H =
      { carrier := {y : H | ∀ h : H, lcdot y h = h}
        zero_mem' := zero_lcdot
        add_mem' := (socle H).add_mem'
        neg_mem' := (socle H).neg_mem' } := rfl

/-- Membership characterization for `LinearCycleSet.socle`. -/
theorem mem_socle_iff {y : H} : y ∈ socle H ↔ ∀ h : H, lcdot y h = h := Iff.rfl

/-- Rump's theorem that the socle $\mathrm{Soc}(H)$ of any linear cycle set is an ideal of $H$. -/
theorem instIsIdealSocle : IsIdeal (socle H) :=
  YangBaxter.LinearCycleSet.instIsIdealSocle

/-- A linear cycle set $H$ is trivial if and only if $\mathrm{Soc}(H) = \top$. -/
theorem isTrivial_iff_socle_eq_top : IsTrivial H ↔ socle H = ⊤ :=
  YangBaxter.LinearCycleSet.isTrivial_iff_socle_eq_top

variable (H) in
/-- Alias for `YangBaxter.LinearCycleSet.center`. -/
abbrev center : AddSubgroup H := YangBaxter.LinearCycleSet.center H

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSet.center`. -/
theorem center_def :
    center H =
      { carrier := {y : H | y ∈ socle H ∧ ∀ h : H, lcdot h y = y}
        zero_mem' := (center H).zero_mem'
        add_mem' := (center H).add_mem'
        neg_mem' := (center H).neg_mem' } := rfl

/-- Membership characterization for `LinearCycleSet.center`. -/
theorem mem_center_iff {y : H} :
    y ∈ center H ↔ (∀ h : H, lcdot y h = h) ∧ ∀ h : H, lcdot h y = y := Iff.rfl

/-- The center $\zeta(H)$ is contained in the socle $\mathrm{Soc}(H)$. -/
theorem center_le_socle : center H ≤ socle H :=
  YangBaxter.LinearCycleSet.center_le_socle

/-- The center $\zeta(H)$ of any linear cycle set is a central ideal. -/
theorem instIsCentralIdealCenter : IsCentralIdeal (center H) :=
  YangBaxter.LinearCycleSet.instIsCentralIdealCenter

/-- Every central ideal of $H$ is contained in $\zeta(H)$, so $\zeta(H)$ is the largest central
ideal of $H$. -/
theorem le_center_of_isCentralIdeal (I : AddSubgroup H) [IsCentralIdeal I] :
    I ≤ center H :=
  YangBaxter.LinearCycleSet.le_center_of_isCentralIdeal I

/-- A linear cycle set $H$ is trivial if and only if $\zeta(H) = \top$. -/
theorem isTrivial_iff_center_eq_top : IsTrivial H ↔ center H = ⊤ :=
  YangBaxter.LinearCycleSet.isTrivial_iff_center_eq_top

end SocleAndCenter

end LinearCycleSet


/-- On any left brace $A$, the socle of `LeftBrace.toLinearCycleSet A` coincides with the additive
subgroup underlying `LeftBrace.socle A`. -/
theorem socle_toLinearCycleSet (A : Type*) [LeftBrace A] :
    @LeftBrace.LinearCycleSet.socle A (toLinearCycleSet A) =
      IsLeftIdeal.toAddSubgroup (socle A) := by
  ext y
  rw [@LeftBrace.LinearCycleSet.mem_socle_iff A (toLinearCycleSet A), mem_toAddSubgroup_iff,
    mem_socle_iff_lambda_apply]
  refine ⟨fun hy h ↦ ?_, fun hy h ↦ ?_⟩
  · have h1 := hy (lambda y h)
    simp only [toLinearCycleSet_lcdot] at h1
    rw [← lambda_mul_apply, inv_mul_cancel, lambda_one_apply] at h1
    exact h1.symm
  · simp only [toLinearCycleSet_lcdot]
    apply (lambdaAddEquiv y).injective
    change lambda y (lambda y⁻¹ h) = lambda y h
    rw [← lambda_mul_apply, mul_inv_cancel, lambda_one_apply, hy h]

/-- Every left brace ideal $I \le A$ induces a linear cycle set ideal
`IsLeftIdeal.toAddSubgroup I` in `LeftBrace.toLinearCycleSet A`. -/
theorem isIdeal_toAddSubgroup_toLinearCycleSet {A : Type*} [LeftBrace A]
    (I : Subgroup A) [IsIdeal I] :
    @LeftBrace.LinearCycleSet.IsIdeal A (toLinearCycleSet A)
      (IsLeftIdeal.toAddSubgroup I) := by
  refine @YangBaxter.LinearCycleSet.IsIdeal.mk A (toLinearCycleSet A)
    (IsLeftIdeal.toAddSubgroup I) (fun h {y} hy ↦ ?_) (fun {y} hy h ↦ ?_)
  · rw [mem_toAddSubgroup_iff] at hy ⊢
    exact IsLeftIdeal.lambda_mem h⁻¹ hy
  · rw [mem_toAddSubgroup_iff] at hy ⊢
    exact (IsLeftIdeal.isIdeal_iff_lambda_sub_mem I).mp inferInstance y⁻¹ (inv_mem hy) h


namespace LinearCycleSet

/-- Every linear cycle set ideal $I \le H$ is invariant under the $\lambda$-action of
`LinearCycleSet.toLeftBrace H`. -/
theorem IsIdeal.lambda_mem_toLeftBrace {H : Type*} [LinearCycleSet H]
    (I : AddSubgroup H) [hI : IsIdeal I] (a : H) {x : H} (hx : x ∈ I) :
    @LeftBrace.lambda H (toLeftBrace H) a x ∈ I := by
  rw [toLeftBrace_lambda_apply]
  exact hI.sigma_mem (-lcdot a a) hx

/-- Every linear cycle set ideal $I \le H$ forms a `LeftBrace.IsIdeal` as a subgroup of
`LinearCycleSet.toLeftBrace H`. -/
theorem isIdeal_toLeftBrace {H : Type*} [LinearCycleSet H] (I : AddSubgroup H) [hI : IsIdeal I] :
    @LeftBrace.IsIdeal H (toLeftBrace H)
      (@LeftBrace.toSubgroupOfLambdaInvariant H (toLeftBrace H) I
        fun a _ hx ↦ IsIdeal.lambda_mem_toLeftBrace I a hx) := by
  refine @LeftBrace.isIdeal_toSubgroupOfLambdaInvariant H (toLeftBrace H) I _ fun u hu a ↦ ?_
  rw [toLeftBrace_lambda_apply]
  exact hI.sigma_sub_mem (I.neg_mem (hI.sigma_mem u hu)) a

/-- Concrete non-triviality witness: the linear cycle set associated to `ZMod4LeftBrace` is not
trivial ($1 \cdot 1 = 3 \ne 1$ in $\mathbb{Z}/4\mathbb{Z}$). -/
theorem not_isTrivial_zmod4LeftBrace :
    ¬ @IsTrivial ZMod4LeftBrace (LeftBrace.toLinearCycleSet ZMod4LeftBrace) := by
  rw [LeftBrace.isTrivial_toLinearCycleSet_iff]
  exact ZMod4LeftBrace.not_isTrivial

/-- Positive non-vacuity witness: there exists a nontrivial linear cycle set satisfying
`LinearCycleSet.IsTrivial`. -/
theorem exists_nontrivial_isTrivial :
    ∃ (H : Type) (inst : LinearCycleSet H), Nontrivial H ∧ @IsTrivial H inst :=
  YangBaxter.LinearCycleSet.exists_nontrivial_isTrivial

/-- Negative separation witness: there exists a nontrivial linear cycle set not satisfying
`LinearCycleSet.IsTrivial`. -/
theorem exists_nontrivial_not_isTrivial :
    ∃ (H : Type) (inst : LinearCycleSet H), Nontrivial H ∧ ¬ @IsTrivial H inst :=
  ⟨ZMod4LeftBrace, LeftBrace.toLinearCycleSet ZMod4LeftBrace, inferInstance,
    not_isTrivial_zmod4LeftBrace⟩

end LinearCycleSet

end LeftBrace
