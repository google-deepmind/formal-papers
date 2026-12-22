module

public import PaperLib.Algebra.LeftBrace.Retraction
public import PaperLib.Algebra.YangBaxter.RightBrace

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Right Brace Ideals, Factor Braces, Modules, the Socle, and Retraction

This module develops right ideals, two-sided ideals, simple right braces, and factor right braces
(`YangBaxter.RightBrace.IsRightIdeal`, `YangBaxter.RightBrace.IsIdeal`,
`YangBaxter.RightBrace.IsSimple`, `YangBaxter.RightBrace.instRightBraceQuotient`,
`YangBaxter.RightBrace.Quotient.mk`), right brace modules (`YangBaxter.RightBrace.Module`,
`YangBaxter.RightBrace.Module.equivAddAutHom`, `YangBaxter.RightBrace.instModuleSelf`,
`YangBaxter.RightBrace.IsRightIdeal.instModule`), the socle ideal (`YangBaxter.RightBrace.socle`),
the canonical non-degenerate cycle set of a right brace (`YangBaxter.RightBrace.toCycleSet`,
`YangBaxter.RightBrace.isNondegenerate_toCycleSet`, `YangBaxter.RightBraceHom.toCycleSetHom`,
`YangBaxter.RightBraceEquiv.toCycleSetEquiv`), and the retraction isomorphism
(`YangBaxter.RightBrace.retEquivQuotientSocle`,
`YangBaxter.RightBrace.retCycleSetEquivQuotientSocle`), together with concrete witnesses on
`ZMod4LeftBraceᵐᵒᵖ`, `Dihedral6LeftBraceᵐᵒᵖ`, and `TrivialRightBrace (ZMod 2)`. All results are
proved under standard Lean axioms.

## Main declarations

- `YangBaxter.RightBrace.IsRightIdeal`, `YangBaxter.RightBrace.IsIdeal`,
  `YangBaxter.RightBrace.IsSimple`, `YangBaxter.RightBrace.IsRightIdeal.toAddSubgroup`,
  `YangBaxter.RightBrace.toSubgroupOfLambdaOpInvariant`,
  `YangBaxter.RightBrace.IsRightIdeal.normal_iff_lambdaOp_sub_mem`,
  `YangBaxter.RightBrace.IsRightIdeal.isIdeal_iff_ringMul_mem`: right ideals, ideals, simplicity,
  additive subgroup correspondence, and star-product characterizations.
- `YangBaxter.RightBrace.mul_inv_mem_iff_sub_mem`,
  `YangBaxter.RightBrace.instRightBraceQuotient`, `YangBaxter.RightBrace.Quotient.mk`,
  `YangBaxter.RightBrace.Quotient.ker_mk`, `YangBaxter.RightBrace.Quotient.addKer_mk`,
  `YangBaxter.RightBraceHom.map_ringMul`: coset coincidence and factor right braces.
- `YangBaxter.RightBrace.Module`, `YangBaxter.RightBrace.Module.equivAddAutHom`,
  `YangBaxter.RightBrace.instModuleSelf`, `YangBaxter.RightBrace.IsRightIdeal.instModule`: right
  brace modules, additive-automorphism anti-representation equivalence, and canonical instances.
- `YangBaxter.RightBrace.socle`, `YangBaxter.RightBrace.instIsIdealSocle`,
  `YangBaxter.RightBrace.isTrivial_iff_socle_eq_top`, `YangBaxter.RightBrace.mem_socle_iff_ringMul`,
  `YangBaxter.RightBrace.mem_socle_iff_ringMul_add`: the socle ideal and ring-multiplication
  characterizations.
- `YangBaxter.RightBrace.toCycleSet`, `YangBaxter.RightBrace.isNondegenerate_toCycleSet`,
  `YangBaxter.RightBraceHom.toCycleSetHom`, `YangBaxter.RightBraceEquiv.toCycleSetEquiv`,
  `YangBaxter.RightBrace.retEquivQuotientSocle`,
  `YangBaxter.RightBrace.retCycleSetEquivQuotientSocle`: canonical non-degenerate cycle set,
  functoriality, and retraction cycle-set isomorphism.
- `YangBaxter.instRightBraceZMod4LeftBraceMulOpposite`,
  `YangBaxter.instRightBraceDihedral6LeftBraceMulOpposite`,
  `YangBaxter.RightBrace.isSimple_trivialRightBrace_zmod2`,
  `YangBaxter.RightBrace.zmod4Op_socle_ne_bot_and_ne_top`,
  `YangBaxter.RightBrace.zmod4Op_module_act_ne_zero`: concrete witnesses.

## References

* Pravin Bhandari, Miguel Córdoba, Jamie Henderson, Scott Warrander, *On the extraordinary
  construction of cycle sets by Wolfgang Rump*, arXiv:2106.05149 (2021) (source licensed under
  CC BY 4.0).
-/

public section

namespace YangBaxter

section RightIdealsAndIdeals

namespace RightBrace

variable {A : Type*} [RightBrace A]

private theorem lambdaOp_op_inv_self (a b : A) :
    lambdaOp (MulOpposite.op a⁻¹) (lambdaOp (MulOpposite.op a) b) = b := by
  rw [MulOpposite.op_inv, lambdaOp_inv_self_apply]

private theorem apply_lambdaOp_op_inv_self (a b : A) :
    lambdaOp (MulOpposite.op a) (lambdaOp (MulOpposite.op a⁻¹) b) = b := by
  rw [MulOpposite.op_inv, apply_lambdaOp_inv_self]

/-- A subgroup $I \le (A, \cdot)$ of a right brace $A$ is a **right ideal** if
$\lambda^{\mathrm{op}}_{\mathrm{op}(a)}(x) \in I$ for every $a \in A$ and $x \in I$. -/
class IsRightIdeal (I : Subgroup A) : Prop where
  /-- Closure of `I` under `RightBrace.lambdaOp (MulOpposite.op a)` for every `a : A`. -/
  lambdaOp_mem : ∀ a : A, ∀ {x : A}, x ∈ I → lambdaOp (MulOpposite.op a) x ∈ I

/-- A subgroup $I \le (A, \cdot)$ is an **ideal** of $A$ if it is both a right ideal of $A$ and
normal in $(A, \cdot)$. -/
class IsIdeal (I : Subgroup A) : Prop extends IsRightIdeal I, I.Normal

/-- Construct `RightBrace.IsIdeal` from `RightBrace.IsRightIdeal` and `Subgroup.Normal`. -/
theorem IsIdeal.of_normal (I : Subgroup A) [IsRightIdeal I] [I.Normal] : IsIdeal I := ⟨⟩

@[grind =] theorem isRightIdeal_iff {I : Subgroup A} :
    IsRightIdeal I ↔ ∀ a : A, ∀ x ∈ I, lambdaOp (MulOpposite.op a) x ∈ I :=
  ⟨fun h a _ hx ↦ h.lambdaOp_mem a hx, fun h ↦ ⟨fun a {_} hx ↦ h a _ hx⟩⟩

@[grind =] theorem isIdeal_iff {I : Subgroup A} : IsIdeal I ↔ IsRightIdeal I ∧ I.Normal :=
  ⟨fun h ↦ ⟨h.toIsRightIdeal, h.toNormal⟩, fun ⟨hR, hN⟩ ↦ @IsIdeal.of_normal A _ I hR hN⟩

/-- Every right ideal $I$ (`Subgroup` $A$) is an additive subgroup of $(A, +)$. -/
@[expose]
def IsRightIdeal.toAddSubgroup (I : Subgroup A) [IsRightIdeal I] : AddSubgroup A where
  carrier := I
  zero_mem' := by rw [← one_eq_zero]; exact I.one_mem
  add_mem' {x y} hx hy := by
    rw [add_eq_lambdaOp_inv_mul]; exact I.mul_mem (IsRightIdeal.lambdaOp_mem y⁻¹ hx) hy
  neg_mem' {x} hx := by
    rw [← lambdaOp_apply_inv_self x]; exact IsRightIdeal.lambdaOp_mem x (I.inv_mem hx)

/-- Definitional equality for `RightBrace.IsRightIdeal.toAddSubgroup`. -/
theorem IsRightIdeal.toAddSubgroup_def (I : Subgroup A) [IsRightIdeal I] :
    (IsRightIdeal.toAddSubgroup I : Set A) = I := rfl

@[simp, grind =] theorem mem_toAddSubgroup_iff (I : Subgroup A) [IsRightIdeal I] {x : A} :
    x ∈ IsRightIdeal.toAddSubgroup I ↔ x ∈ I := Iff.rfl

@[simp, grind =] theorem coe_toAddSubgroup (I : Subgroup A) [IsRightIdeal I] :
    (IsRightIdeal.toAddSubgroup I : Set A) = (I : Set A) := rfl

/-- Every right ideal $I$ contains $0$. -/
theorem IsRightIdeal.zero_mem (I : Subgroup A) [IsRightIdeal I] : (0 : A) ∈ I :=
  (IsRightIdeal.toAddSubgroup I).zero_mem

/-- Every right ideal $I$ is closed under addition. -/
theorem IsRightIdeal.add_mem {I : Subgroup A} [IsRightIdeal I] {x y : A}
    (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I :=
  (IsRightIdeal.toAddSubgroup I).add_mem hx hy

/-- Every right ideal $I$ is closed under negation. -/
theorem IsRightIdeal.neg_mem {I : Subgroup A} [IsRightIdeal I] {x : A} (hx : x ∈ I) : -x ∈ I :=
  (IsRightIdeal.toAddSubgroup I).neg_mem hx

/-- Every right ideal $I$ is closed under subtraction. -/
theorem IsRightIdeal.sub_mem {I : Subgroup A} [IsRightIdeal I] {x y : A}
    (hx : x ∈ I) (hy : y ∈ I) : x - y ∈ I :=
  (IsRightIdeal.toAddSubgroup I).sub_mem hx hy

/-- Any $\lambda^{\mathrm{op}}$-invariant additive subgroup $J \le (A, +)$ is a multiplicative
subgroup of $(A, \cdot)$ with the same carrier. -/
@[expose]
def toSubgroupOfLambdaOpInvariant (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambdaOp (MulOpposite.op a) x ∈ J) : Subgroup A where
  carrier := J
  one_mem' := by rw [one_eq_zero]; exact J.zero_mem
  mul_mem' {x y} hx hy := by rw [mul_eq_lambdaOp_add]; exact J.add_mem (hJ y x hx) hy
  inv_mem' {x} hx := by rw [inv_eq_neg_lambdaOp_inv]; exact J.neg_mem (hJ x⁻¹ x hx)

/-- Definitional equality for `RightBrace.toSubgroupOfLambdaOpInvariant`. -/
theorem toSubgroupOfLambdaOpInvariant_def (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambdaOp (MulOpposite.op a) x ∈ J) :
    (toSubgroupOfLambdaOpInvariant J hJ : Set A) = J := rfl

@[simp, grind =] theorem mem_toSubgroupOfLambdaOpInvariant_iff (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambdaOp (MulOpposite.op a) x ∈ J) {x : A} :
    x ∈ toSubgroupOfLambdaOpInvariant J hJ ↔ x ∈ J := Iff.rfl

@[simp, grind =] theorem coe_toSubgroupOfLambdaOpInvariant (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambdaOp (MulOpposite.op a) x ∈ J) :
    (toSubgroupOfLambdaOpInvariant J hJ : Set A) = (J : Set A) := rfl

/-- For any $\lambda^{\mathrm{op}}$-invariant additive subgroup $J$,
`RightBrace.toSubgroupOfLambdaOpInvariant` $J$ $hJ$ is a right ideal of $A$. -/
instance instIsRightIdealToSubgroupOfLambdaOpInvariant (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambdaOp (MulOpposite.op a) x ∈ J) :
    IsRightIdeal (toSubgroupOfLambdaOpInvariant J hJ) where
  lambdaOp_mem a {_} hx := hJ a _ hx

@[simp, grind =] theorem toAddSubgroup_toSubgroupOfLambdaOpInvariant (J : AddSubgroup A)
    (hJ : ∀ a : A, ∀ x ∈ J, lambdaOp (MulOpposite.op a) x ∈ J) :
    IsRightIdeal.toAddSubgroup (toSubgroupOfLambdaOpInvariant J hJ) = J := by ext x; rfl

@[simp, grind =] theorem toSubgroupOfLambdaOpInvariant_toAddSubgroup (I : Subgroup A)
    [IsRightIdeal I] (hJ : ∀ a : A, ∀ x ∈ IsRightIdeal.toAddSubgroup I,
      lambdaOp (MulOpposite.op a) x ∈ IsRightIdeal.toAddSubgroup I) :
    toSubgroupOfLambdaOpInvariant (IsRightIdeal.toAddSubgroup I) hJ = I := by ext x; rfl

/-- Identity $\lambda^{\mathrm{op}}_{\mathrm{op}(a)}(x) - x = \mathrm{ringMul}(x, a)$. -/
@[grind =] theorem lambdaOp_sub_self_eq_ringMul (a x : A) :
    lambdaOp (MulOpposite.op a) x - x = ringMul x a := by
  rw [lambdaOp_op_apply, ringMul_apply]; abel

/-- Identity $\lambda^{\mathrm{op}}_{\mathrm{op}(u)}(a) - a = \mathrm{ringMul}(a, u)$. -/
theorem lambdaOp_sub_eq_ringMul (u a : A) :
    lambdaOp (MulOpposite.op u) a - a = ringMul a u := lambdaOp_sub_self_eq_ringMul u a

/-- An additive subgroup $J \le (A, +)$ is $\lambda^{\mathrm{op}}$-invariant iff
$\mathrm{ringMul}(x, a) \in J$ for all $x \in J$ and $a \in A$. -/
theorem lambdaOp_mem_iff_ringMul_mem (J : AddSubgroup A) :
    (∀ a : A, ∀ x ∈ J, lambdaOp (MulOpposite.op a) x ∈ J) ↔
      ∀ x ∈ J, ∀ a : A, ringMul x a ∈ J := by
  refine ⟨fun h x hx a ↦ ?_, fun h a x hx ↦ ?_⟩
  · rw [← lambdaOp_sub_self_eq_ringMul]; exact J.sub_mem (h a x hx) hx
  · have hsub : lambdaOp (MulOpposite.op a) x - x ∈ J := by
      rw [lambdaOp_sub_self_eq_ringMul]; exact h x hx a
    have hadd := J.add_mem hsub hx; rwa [sub_add_cancel] at hadd

/-- Every right ideal $I$ satisfies $\mathrm{ringMul}(x, a) \in I$ for all $x \in I, a \in A$. -/
theorem IsRightIdeal.ringMul_mem {I : Subgroup A} [IsRightIdeal I] {x : A}
    (hx : x ∈ I) (a : A) : ringMul x a ∈ I := by
  rw [← lambdaOp_sub_self_eq_ringMul]
  exact IsRightIdeal.sub_mem (IsRightIdeal.lambdaOp_mem a hx) hx

/-- An additive subgroup $J \le (A, +)$ is the carrier of a right ideal iff
$\mathrm{ringMul}(x, a) \in J$ for all $x \in J$ and $a \in A$. -/
theorem exists_isRightIdeal_iff_ringMul_mem (J : AddSubgroup A) :
    (∃ I : Subgroup A, IsRightIdeal I ∧ (I : Set A) = J) ↔
      ∀ x ∈ J, ∀ a : A, ringMul x a ∈ J := by
  constructor
  · rintro ⟨I, hI, hIJ⟩ x hx a
    have hxI : x ∈ I := SetLike.mem_coe.mp (hIJ.symm ▸ hx)
    exact SetLike.mem_coe.mp (hIJ ▸ @IsRightIdeal.ringMul_mem A _ I hI x hxI a)
  · intro h
    exact ⟨toSubgroupOfLambdaOpInvariant J ((lambdaOp_mem_iff_ringMul_mem J).mpr h),
      inferInstance, rfl⟩

/-- Conjugation identity $a^{-1} \cdot u \cdot a = \lambda^{\mathrm{op}}_{\mathrm{op}(a)}(u +
(\lambda^{\mathrm{op}}_{\mathrm{op}(u)}(a^{-1}) - a^{-1}))$. -/
theorem inv_mul_mul_eq_lambdaOp_add_sub (a u : A) :
    a⁻¹ * u * a =
      lambdaOp (MulOpposite.op a) (u + (lambdaOp (MulOpposite.op u) a⁻¹ - a⁻¹)) := by
  have h1 : u + (lambdaOp (MulOpposite.op u) a⁻¹ - a⁻¹) = a⁻¹ * u - a⁻¹ := by
    rw [lambdaOp_op_apply]; abel
  rw [h1, map_sub, lambdaOp_apply_inv_self, lambdaOp_op_apply]; abel

/-- Conjugation rearrangement $\lambda^{\mathrm{op}}_{\mathrm{op}(u)}(a^{-1}) - a^{-1} =
\lambda^{\mathrm{op}}_{\mathrm{op}(a^{-1})}(a^{-1} \cdot u \cdot a) - u$. -/
theorem lambdaOp_sub_inv_eq_lambdaOp_inv_conj_sub (a u : A) :
    lambdaOp (MulOpposite.op u) a⁻¹ - a⁻¹ =
      lambdaOp (MulOpposite.op a⁻¹) (a⁻¹ * u * a) - u := by
  rw [inv_mul_mul_eq_lambdaOp_add_sub a u, lambdaOp_op_inv_self]; abel

/-- **Star-product characterization of ideals**: a right ideal $I$ is normal in $(A, \cdot)$ iff
$\lambda^{\mathrm{op}}_{\mathrm{op}(u)}(a) - a \in I$ for all $u \in I$ and $a \in A$. -/
theorem IsRightIdeal.normal_iff_lambdaOp_sub_mem (I : Subgroup A) [IsRightIdeal I] :
    I.Normal ↔ ∀ u ∈ I, ∀ a : A, lambdaOp (MulOpposite.op u) a - a ∈ I := by
  constructor
  · intro hN u hu a
    have hsub : lambdaOp (MulOpposite.op a) (a * u * a⁻¹) - u ∈ I :=
      IsRightIdeal.sub_mem (IsRightIdeal.lambdaOp_mem a (hN.conj_mem u hu a)) hu
    have hid := lambdaOp_sub_inv_eq_lambdaOp_inv_conj_sub a⁻¹ u
    rw [inv_inv] at hid; rw [hid]; exact hsub
  · intro h; refine ⟨fun u hu a ↦ ?_⟩
    have hid := inv_mul_mul_eq_lambdaOp_add_sub a⁻¹ u
    rw [inv_inv] at hid; rw [hid]
    exact IsRightIdeal.lambdaOp_mem a⁻¹ (IsRightIdeal.add_mem hu (h u hu a))

/-- A right ideal $I$ is normal in $(A, \cdot)$ iff $\mathrm{ringMul}(a, u) \in I$ for all
$a \in A$ and $u \in I$. -/
theorem IsRightIdeal.normal_iff_ringMul_mem (I : Subgroup A) [IsRightIdeal I] :
    I.Normal ↔ ∀ a : A, ∀ u ∈ I, ringMul a u ∈ I := by
  rw [IsRightIdeal.normal_iff_lambdaOp_sub_mem I]
  exact ⟨fun h a u hu ↦ by simpa only [lambdaOp_sub_eq_ringMul] using h u hu a,
    fun h u hu a ↦ by simpa only [lambdaOp_sub_eq_ringMul] using h a u hu⟩

/-- A right ideal $I$ is an ideal of $A$ iff
$\lambda^{\mathrm{op}}_{\mathrm{op}(u)}(a) - a \in I$ for all $u \in I$ and $a \in A$. -/
theorem IsRightIdeal.isIdeal_iff_lambdaOp_sub_mem (I : Subgroup A) [hR : IsRightIdeal I] :
    IsIdeal I ↔ ∀ u ∈ I, ∀ a : A, lambdaOp (MulOpposite.op u) a - a ∈ I := by
  rw [isIdeal_iff, and_iff_right hR, IsRightIdeal.normal_iff_lambdaOp_sub_mem I]

/-- A right ideal $I$ is an ideal of $A$ iff $\mathrm{ringMul}(a, u) \in I$ for all
$a \in A$ and $u \in I$. -/
theorem IsRightIdeal.isIdeal_iff_ringMul_mem (I : Subgroup A) [hR : IsRightIdeal I] :
    IsIdeal I ↔ ∀ a : A, ∀ u ∈ I, ringMul a u ∈ I := by
  rw [isIdeal_iff, and_iff_right hR, IsRightIdeal.normal_iff_ringMul_mem I]

/-- If $I$ is an ideal of $A$, then $\mathrm{ringMul}(a, u) \in I$ for all $a \in A, u \in I$. -/
theorem IsIdeal.ringMul_mem_left {I : Subgroup A} [hI : IsIdeal I] (a : A) {u : A} (hu : u ∈ I) :
    ringMul a u ∈ I := (IsRightIdeal.isIdeal_iff_ringMul_mem I).mp hI a u hu

/-- Pullback of an ideal along a right brace homomorphism is an ideal. -/
instance IsIdeal.comap {B : Type*} [RightBrace B] (f : RightBraceHom A B) (J : Subgroup B)
    [hJ : IsIdeal J] : IsIdeal (J.comap f.toMonoidHom) where
  lambdaOp_mem a {x} hx := by
    change f (lambdaOp (MulOpposite.op a) x) ∈ J
    rw [f.map_lambdaOp]; exact hJ.lambdaOp_mem (f a) hx
  conj_mem x hx g := by
    change f (g * x * g⁻¹) ∈ J
    rw [map_mul, map_mul, map_inv]; exact hJ.conj_mem (f x) hx (f g)

/-- The trivial subgroup $\bot$ is a right ideal of $A$. -/
instance instIsRightIdealBot : IsRightIdeal (⊥ : Subgroup A) where
  lambdaOp_mem a {_} hx := by rw [Subgroup.mem_bot] at hx ⊢; rw [hx, one_eq_zero, map_zero]

/-- The trivial subgroup $\bot$ is an ideal of $A$. -/
instance instIsIdealBot : IsIdeal (⊥ : Subgroup A) where

/-- The whole subgroup $\top$ is a right ideal of $A$. -/
instance instIsRightIdealTop : IsRightIdeal (⊤ : Subgroup A) where
  lambdaOp_mem _ {_} _ := Subgroup.mem_top _

/-- The whole subgroup $\top$ is an ideal of $A$. -/
instance instIsIdealTop : IsIdeal (⊤ : Subgroup A) where

variable (A) in
/-- A right brace $A$ is **simple** if $A$ is nontrivial and its only ideals are $\bot$ and $\top$.
-/
def IsSimple : Prop := Nontrivial A ∧ ∀ I : Subgroup A, IsIdeal I → I = ⊥ ∨ I = ⊤

variable (A) in
/-- Definitional equality for `RightBrace.IsSimple`. -/
theorem isSimple_def :
    IsSimple A = (Nontrivial A ∧ ∀ I : Subgroup A, IsIdeal I → I = ⊥ ∨ I = ⊤) := by rfl

@[simp, grind =] theorem isSimple_iff :
    IsSimple A ↔ Nontrivial A ∧ ∀ I : Subgroup A, IsIdeal I → I = ⊥ ∨ I = ⊤ := by rfl

end RightBrace

end RightIdealsAndIdeals

section QuotientRightBraces

namespace RightBrace

variable {A : Type*} [RightBrace A]

/-- For a right ideal $I$ and $a, b \in A$, $a \cdot b^{-1} \in I \iff a - b \in I$. -/
theorem mul_inv_mem_iff_sub_mem (I : Subgroup A) [IsRightIdeal I] {a b : A} :
    a * b⁻¹ ∈ I ↔ a - b ∈ I := by
  have hid : lambdaOp (MulOpposite.op b) (a * b⁻¹) = a - b := by
    rw [lambdaOp_op_apply, mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨fun h ↦ hid ▸ IsRightIdeal.lambdaOp_mem b h, fun h ↦ ?_⟩
  have h1 : lambdaOp (MulOpposite.op b⁻¹) (a - b) ∈ I := IsRightIdeal.lambdaOp_mem b⁻¹ h
  rwa [← hid, lambdaOp_op_inv_self] at h1

private theorem neg_add_mem_iff_sub_mem (I : Subgroup A) [IsRightIdeal I] {a b : A} :
    -a + b ∈ I ↔ a - b ∈ I := by
  constructor
  · intro h; have hn := IsRightIdeal.neg_mem h
    have heq : -(-a + b) = a - b := by abel
    rwa [heq] at hn
  · intro h; have hn := IsRightIdeal.neg_mem h
    have heq : -(a - b) = -a + b := by abel
    rwa [heq] at hn

/-- Two elements $a, b \in A$ are equivalent modulo `IsRightIdeal.toAddSubgroup` $I$ iff
$a \cdot b^{-1} \in I$. -/
theorem addLeftRel_iff_mul_inv_mem (I : Subgroup A) [IsRightIdeal I] {a b : A} :
    @HasEquiv.Equiv A
        (@instHasEquivOfSetoid A (QuotientAddGroup.leftRel (IsRightIdeal.toAddSubgroup I))) a b ↔
      a * b⁻¹ ∈ I := by
  change QuotientAddGroup.leftRel (IsRightIdeal.toAddSubgroup I) a b ↔ a * b⁻¹ ∈ I
  rw [QuotientAddGroup.leftRel_apply, mem_toAddSubgroup_iff, neg_add_mem_iff_sub_mem,
    mul_inv_mem_iff_sub_mem]

/-- Quotient right brace structure on $A / I_{\mathrm{add}}$ for any normal right ideal $I$. -/
instance instRightBraceQuotient (I : Subgroup A) [IsRightIdeal I] [hN : I.Normal] :
    RightBrace (A ⧸ IsRightIdeal.toAddSubgroup I) where
  one := (1 : A)
  mul := Quotient.map₂ (· * ·) fun a₁ a₂ ha b₁ b₂ hb ↦ by
    rw [addLeftRel_iff_mul_inv_mem I] at ha hb ⊢
    have heq : (a₁ * b₁) * (a₂ * b₂)⁻¹ = (a₁ * (b₁ * b₂⁻¹) * a₁⁻¹) * (a₁ * a₂⁻¹) := by group
    rw [heq]; exact I.mul_mem (hN.conj_mem _ hb a₁) ha
  inv := Quotient.map (·⁻¹) fun a b hab ↦ by
    rw [addLeftRel_iff_mul_inv_mem I] at hab ⊢
    have heq : a⁻¹ * b⁻¹⁻¹ = a⁻¹ * (a * b⁻¹)⁻¹ * a⁻¹⁻¹ := by group
    rw [heq]; exact hN.conj_mem _ (I.inv_mem hab) a⁻¹
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c ↦
    congr_arg QuotientAddGroup.mk (mul_assoc a b c)
  one_mul x := Quotient.inductionOn x fun a ↦ congr_arg QuotientAddGroup.mk (one_mul a)
  mul_one x := Quotient.inductionOn x fun a ↦ congr_arg QuotientAddGroup.mk (mul_one a)
  inv_mul_cancel x := Quotient.inductionOn x fun a ↦
    congr_arg QuotientAddGroup.mk (inv_mul_cancel a)
  add_mul_add_self x y z := Quotient.inductionOn₃ x y z fun a b c ↦
    congr_arg QuotientAddGroup.mk (add_mul_add_self a b c)

/-- Canonical surjective right brace homomorphism $A \to A / I_{\mathrm{add}}$. -/
@[expose]
def Quotient.mk (I : Subgroup A) [IsRightIdeal I] [I.Normal] :
    RightBraceHom A (A ⧸ IsRightIdeal.toAddSubgroup I) where
  toFun := QuotientAddGroup.mk; map_zero' := rfl; map_add' _ _ := rfl
  map_one' := rfl; map_mul' _ _ := rfl

/-- Definitional equality for `RightBrace.Quotient.mk`. -/
theorem Quotient.mk_def (I : Subgroup A) [IsRightIdeal I] [I.Normal] :
    (Quotient.mk I : A → A ⧸ IsRightIdeal.toAddSubgroup I) = QuotientAddGroup.mk := rfl

@[grind =] theorem Quotient.mk_apply (I : Subgroup A) [IsRightIdeal I] [I.Normal] (a : A) :
    Quotient.mk I a = (a : A ⧸ IsRightIdeal.toAddSubgroup I) := rfl

/-- The canonical projection `RightBrace.Quotient.mk` is surjective. -/
theorem Quotient.mk_surjective (I : Subgroup A) [IsRightIdeal I] [I.Normal] :
    Function.Surjective (Quotient.mk I) := QuotientAddGroup.mk_surjective

@[simp, grind =] theorem Quotient.mk_eq_zero_iff (I : Subgroup A) [IsRightIdeal I] [I.Normal]
    {a : A} : Quotient.mk I a = 0 ↔ a ∈ I := by
  rw [Quotient.mk_apply, QuotientAddGroup.eq_zero_iff, mem_toAddSubgroup_iff]

@[grind =] theorem Quotient.mk_eq_one_iff (I : Subgroup A) [IsRightIdeal I] [I.Normal] {a : A} :
    Quotient.mk I a = 1 ↔ a ∈ I := by
  rw [one_eq_zero, Quotient.mk_eq_zero_iff]

/-- Membership in the multiplicative kernel of `RightBrace.Quotient.mk` equals membership in $I$.
-/
theorem Quotient.mem_ker_mk_iff (I : Subgroup A) [IsRightIdeal I] [I.Normal] {a : A} :
    a ∈ (Quotient.mk I).toMonoidHom.ker ↔ a ∈ I := by
  rw [MonoidHom.mem_ker, RightBraceHom.toMonoidHom_apply, Quotient.mk_eq_one_iff]

@[simp, grind =] theorem Quotient.ker_mk (I : Subgroup A) [IsRightIdeal I] [I.Normal] :
    (Quotient.mk I).toMonoidHom.ker = I := by
  ext a; exact Quotient.mem_ker_mk_iff I

@[simp, grind =] theorem Quotient.addKer_mk (I : Subgroup A) [IsRightIdeal I] [I.Normal] :
    (Quotient.mk I).toAddMonoidHom.ker = IsRightIdeal.toAddSubgroup I :=
  QuotientAddGroup.ker_mk' (IsRightIdeal.toAddSubgroup I)

end RightBrace

namespace RightBraceHom

/-- Every right brace homomorphism preserves `RightBrace.ringMul`. -/
@[grind =] theorem map_ringMul {A B : Type*} [RightBrace A] [RightBrace B]
    (f : RightBraceHom A B) (a b : A) :
    f (RightBrace.ringMul a b) = RightBrace.ringMul (f a) (f b) := by
  rw [RightBrace.ringMul_apply, RightBrace.ringMul_apply, map_sub, map_sub, map_mul]

end RightBraceHom

end QuotientRightBraces

section RightBraceModules

namespace RightBrace

/-- A **right brace module** over a right brace $A$ is an abelian group $(M, +)$ with right action
`act : M → A → M` satisfying additivity in $M$, vanishing at $0 \in A$, and
$\mathrm{act}(x, a \cdot b) = \mathrm{act}(\mathrm{act}(x, a), b) + \mathrm{act}(x, a) +
\mathrm{act}(x, b)$. -/
class Module (A M : Type*) [RightBrace A] [AddCommGroup M] where
  /-- Right brace module action $M \times A \to M$. -/
  act : M → A → M
  /-- Additivity in the module variable. -/
  add_act : ∀ x y : M, ∀ a : A, act (x + y) a = act x a + act y a
  /-- Multiplicative compatibility with circle multiplication in $A$. -/
  act_mul : ∀ x : M, ∀ a b : A, act x (a * b) = act (act x a) b + act x a + act x b
  /-- Action by $0 \in A$ vanishes. -/
  act_zero : ∀ x : M, act x 0 = 0

namespace Module

section Basic

variable {A M : Type*} [RightBrace A] [AddCommGroup M]

/-- Extensionality for `RightBrace.Module` structures on `(A, M)`. -/
@[ext] theorem ext ⦃m₁ m₂ : Module A M⦄
    (h : ∀ x : M, ∀ a : A, @act A M _ _ m₁ x a = @act A M _ _ m₂ x a) : m₁ = m₂ := by
  have heq : @act A M _ _ m₁ = @act A M _ _ m₂ := funext fun x ↦ funext (h x)
  cases m₁; cases m₂; congr

variable [Module A M]

/-- In any right brace module, $0 \in M$ is fixed at $0$ under every $a \in A$. -/
@[simp, grind =] theorem zero_act (a : A) : act (0 : M) a = 0 := by
  have h := add_act (0 : M) 0 a; rw [add_zero] at h
  exact (add_right_inj (act (0 : M) a)).mp (h.symm.trans (add_zero _).symm)

/-- In any right brace module, the action commutes with negation in $M$. -/
@[simp, grind =] theorem neg_act (x : M) (a : A) : act (-x) a = -act x a := by
  apply eq_neg_of_add_eq_zero_left; rw [← add_act, neg_add_cancel, zero_act]

/-- In any right brace module, the action preserves subtraction in $M$. -/
@[simp, grind =] theorem sub_act (x y : M) (a : A) : act (x - y) a = act x a - act y a := by
  rw [sub_eq_add_neg, add_act, neg_act, ← sub_eq_add_neg]

/-- Additive automorphism $x \mapsto \mathrm{act}(x, a) + x$ of $(M, +)$ associated to $a \in A$.
-/
def actAddEquiv (a : A) : M ≃+ M where
  toFun x := act x a + x; invFun x := act x a⁻¹ + x
  left_inv x := by
    have h := act_mul x a a⁻¹; rw [mul_inv_cancel, one_eq_zero, act_zero] at h
    calc act (act x a + x) a⁻¹ + (act x a + x)
        = (act (act x a) a⁻¹ + act x a + act x a⁻¹) + x := by rw [add_act]; abel
      _ = x := by rw [← h, zero_add]
  right_inv x := by
    have h := act_mul x a⁻¹ a; rw [inv_mul_cancel, one_eq_zero, act_zero] at h
    calc act (act x a⁻¹ + x) a + (act x a⁻¹ + x)
        = (act (act x a⁻¹) a + act x a⁻¹ + act x a) + x := by rw [add_act]; abel
      _ = x := by rw [← h, zero_add]
  map_add' x y := by rw [add_act]; abel

/-- Definitional equality for `RightBrace.Module.actAddEquiv`. -/
theorem actAddEquiv_def (a : A) : (actAddEquiv a : M → M) = fun x ↦ act x a + x := by rfl

@[simp, grind =] theorem actAddEquiv_apply (a : A) (x : M) :
    actAddEquiv a x = act x a + x := by rfl

@[simp, grind =] theorem actAddEquiv_symm_apply (a : A) (x : M) :
    (actAddEquiv a).symm x = act x a⁻¹ + x := by rfl

variable (A M) in
/-- Anti-homomorphism $A^{\mathrm{op}} \to^* \mathrm{Multiplicative}(\mathrm{AddAut}\,M)$ induced
by a right brace module structure on $M$. -/
def toAddAutHom : Aᵐᵒᵖ →* Multiplicative (AddAut M) where
  toFun u := Multiplicative.ofAdd (actAddEquiv u.unop)
  map_one' := by ext x; change act x (1 : A) + x = x; rw [one_eq_zero, act_zero, zero_add]
  map_mul' u v := by
    ext x; change act x (v.unop * u.unop) + x = act (act x v.unop + x) u.unop + (act x v.unop + x)
    rw [add_act, act_mul]; abel

variable (A M) in
/-- Definitional equality for `RightBrace.Module.toAddAutHom`. -/
theorem toAddAutHom_def (u : Aᵐᵒᵖ) :
    toAddAutHom A M u = Multiplicative.ofAdd (actAddEquiv u.unop) := by rfl

@[simp, grind =] theorem toAddAutHom_apply (a : A) (x : M) :
    (toAddAutHom A M (MulOpposite.op a)).toAdd x = act x a + x := by rfl

end Basic

variable (A M : Type*) [RightBrace A] [AddCommGroup M]

/-- Canonical bijection between right brace module structures `RightBrace.Module A M` and
homomorphisms $A^{\mathrm{op}} \to^* \mathrm{Multiplicative}(\mathrm{AddAut}\,M)$. -/
def equivAddAutHom : Module A M ≃ (Aᵐᵒᵖ →* Multiplicative (AddAut M)) where
  toFun m := @toAddAutHom A M _ _ m
  invFun φ :=
    { act := fun x a ↦ (φ (MulOpposite.op a)).toAdd x - x
      add_act := fun x y a ↦ by rw [map_add]; abel
      act_mul := fun x a b ↦ by
        have hmul : φ (MulOpposite.op (a * b)) = φ (MulOpposite.op b) * φ (MulOpposite.op a) := by
          rw [MulOpposite.op_mul, map_mul]
        have happ : (φ (MulOpposite.op (a * b))).toAdd x =
            (φ (MulOpposite.op b)).toAdd ((φ (MulOpposite.op a)).toAdd x) :=
          congrArg (fun f : Multiplicative (AddAut M) ↦ f.toAdd x) hmul
        have hsub : (φ (MulOpposite.op b)).toAdd ((φ (MulOpposite.op a)).toAdd x - x + x) =
            (φ (MulOpposite.op b)).toAdd ((φ (MulOpposite.op a)).toAdd x - x) +
              (φ (MulOpposite.op b)).toAdd x := map_add (φ (MulOpposite.op b)).toAdd _ _
        rw [sub_add_cancel] at hsub; rw [happ, hsub]; abel
      act_zero := fun x ↦ by rw [← one_eq_zero, MulOpposite.op_one, map_one]; exact sub_self x }
  left_inv _ := Module.ext fun _ _ ↦ add_sub_cancel_right _ _
  right_inv φ := by
    apply DFunLike.ext; intro u; apply Multiplicative.toAdd.injective; apply AddEquiv.ext; intro x
    change ((φ (MulOpposite.op u.unop)).toAdd x - x) + x = (φ u).toAdd x
    rw [MulOpposite.op_unop, sub_add_cancel]

/-- Definitional equality for `RightBrace.Module.equivAddAutHom`. -/
theorem equivAddAutHom_def (m : Module A M) :
    equivAddAutHom A M m = @toAddAutHom A M _ _ m := by rfl

@[simp, grind =] theorem equivAddAutHom_apply (m : Module A M) (a : A) (x : M) :
    (equivAddAutHom A M m (MulOpposite.op a)).toAdd x = @act A M _ _ m x a + x := by rfl

/-- Evaluation of the inverse of `RightBrace.Module.equivAddAutHom`. -/
theorem equivAddAutHom_symm_apply (φ : Aᵐᵒᵖ →* Multiplicative (AddAut M)) (x : M) (a : A) :
    @act A M _ _ ((equivAddAutHom A M).symm φ) x a = (φ (MulOpposite.op a)).toAdd x - x := by rfl

end Module

/-- Every right brace $A$ is a right brace module over itself via `RightBrace.ringMul`. -/
instance instModuleSelf {A : Type*} [RightBrace A] : Module A A where
  act := ringMul; add_act := ringMul_add_left
  act_mul x a b := by
    have h := ringMul_circle_right x a b
    rw [← mul_eq_add_add_ringMul a b] at h; rw [h]; abel
  act_zero x := by rw [ringMul_apply, mul_zero, sub_self, zero_sub, neg_zero]

@[simp, grind =] theorem act_self_apply {A : Type*} [RightBrace A] (x a : A) :
    Module.act x a = ringMul x a := rfl

/-- Every right ideal $I$ (`IsRightIdeal.toAddSubgroup` $I$) is a right brace module over $A$
via `RightBrace.ringMul`. -/
instance IsRightIdeal.instModule {A : Type*} [RightBrace A] (I : Subgroup A) [IsRightIdeal I] :
    Module A (IsRightIdeal.toAddSubgroup I) where
  act x a := ⟨ringMul x.val a, IsRightIdeal.ringMul_mem x.property a⟩
  add_act x y a := Subtype.ext (ringMul_add_left x.val y.val a)
  act_mul x a b := Subtype.ext (Module.act_mul (A := A) (M := A) x.val a b)
  act_zero x := Subtype.ext (Module.act_zero (A := A) (M := A) x.val)

@[simp, grind =] theorem IsRightIdeal.coe_module_act {A : Type*} [RightBrace A]
    (I : Subgroup A) [IsRightIdeal I] (x : IsRightIdeal.toAddSubgroup I) (a : A) :
    (Module.act x a : A) = ringMul x.val a := rfl

end RightBrace

end RightBraceModules

section SocleAndCycleSet

namespace RightBrace

variable {A : Type*} [RightBrace A]

variable (A) in
/-- The **socle** of a right brace $A$, the unopposite of the kernel of `RightBrace.lambdaOp`. -/
def socle : Subgroup A := (lambdaOp : Aᵐᵒᵖ →* Multiplicative (AddAut A)).ker.unop

variable (A) in
/-- Definitional equality for `RightBrace.socle`. -/
theorem socle_def : socle A = (lambdaOp : Aᵐᵒᵖ →* Multiplicative (AddAut A)).ker.unop := by rfl

/-- $a \in \mathrm{socle}(A)$ iff $\lambda^{\mathrm{op}}_{\mathrm{op}(a)} = 1$. -/
theorem mem_socle_iff_lambdaOp_eq_one {a : A} :
    a ∈ socle A ↔ lambdaOp (MulOpposite.op a) = 1 :=
  Subgroup.mem_unop.trans MonoidHom.mem_ker

/-- $a \in \mathrm{socle}(A)$ iff $\lambda^{\mathrm{op}}_{\mathrm{op}(a)}(b) = b$ for all $b$. -/
theorem mem_socle_iff_lambdaOp_apply {a : A} :
    a ∈ socle A ↔ ∀ b : A, lambdaOp (MulOpposite.op a) b = b := by
  rw [mem_socle_iff_lambdaOp_eq_one]
  exact ⟨fun h b ↦ by rw [h]; rfl, fun h ↦ by ext b; exact h b⟩

/-- $a \in \mathrm{socle}(A)$ iff $b \cdot a = b + a$ for all $b \in A$. -/
@[simp, grind =] theorem mem_socle_iff {a : A} : a ∈ socle A ↔ ∀ b : A, b * a = b + a := by
  rw [mem_socle_iff_lambdaOp_apply]
  exact ⟨fun h b ↦ by rw [mul_eq_lambdaOp_add, h b],
    fun h b ↦ by rw [lambdaOp_op_apply, h b, add_sub_cancel_right]⟩

/-- $a \in \mathrm{socle}(A)$ iff $\mathrm{ringMul}(b, a) = 0$ for all $b \in A$. -/
theorem mem_socle_iff_ringMul {a : A} : a ∈ socle A ↔ ∀ b : A, ringMul b a = 0 := by
  rw [mem_socle_iff]
  refine ⟨fun h b ↦ by rw [ringMul_apply, h b]; abel, fun h b ↦ ?_⟩
  have hb := h b; rw [ringMul_apply] at hb
  calc b * a = (b * a - b - a) + (b + a) := by abel
    _ = b + a := by rw [hb, zero_add]

/-- The socle `RightBrace.socle` $A$ is a normal subgroup of $(A, \cdot)$. -/
instance instNormalSocle : (socle A).Normal :=
  have _ : (lambdaOp : Aᵐᵒᵖ →* Multiplicative (AddAut A)).ker.Normal := MonoidHom.normal_ker _
  Subgroup.unop.instNormal

/-- For $a \in \mathrm{socle}(A)$ and $b \in A$, $\lambda^{\mathrm{op}}_{\mathrm{op}(b)}(a) =
b^{-1} \cdot a \cdot b$. -/
theorem lambdaOp_eq_conj_of_mem_socle {a : A} (ha : a ∈ socle A) (b : A) :
    lambdaOp (MulOpposite.op b) a = b⁻¹ * a * b := by
  have hba : b⁻¹ * a = b⁻¹ + a := mem_socle_iff.mp ha b⁻¹
  calc lambdaOp (MulOpposite.op b) a = a * b - b := lambdaOp_op_apply b a
    _ = 0 + a * b - b := by rw [zero_add]
    _ = b⁻¹ * b + a * b - b := by rw [← one_eq_zero, inv_mul_cancel]
    _ = (b⁻¹ + a) * b := by rw [add_mul]
    _ = b⁻¹ * a * b := by rw [hba]

/-- The socle `RightBrace.socle` $A$ is a right ideal of $A$. -/
instance instIsRightIdealSocle : IsRightIdeal (socle A) where
  lambdaOp_mem b {a} ha := by
    rw [lambdaOp_eq_conj_of_mem_socle ha b]
    simpa only [inv_inv] using instNormalSocle.conj_mem a ha b⁻¹

/-- The socle `RightBrace.socle` $A$ is an ideal of $A$. -/
instance instIsIdealSocle : IsIdeal (socle A) where

/-- A right brace $A$ is trivial if and only if `RightBrace.socle` $A = \top$. -/
theorem isTrivial_iff_socle_eq_top : IsTrivial A ↔ socle A = ⊤ := by
  rw [isTrivial_iff, Subgroup.eq_top_iff']
  exact ⟨fun h a ↦ mem_socle_iff.mpr fun b ↦ h b a, fun h a b ↦ mem_socle_iff.mp (h b) a⟩

/-- $c \in \mathrm{socle}(A)$ iff $\mathrm{ringMul}(a, b + c) = \mathrm{ringMul}(a, b)$ for
all $a, b \in A$. -/
theorem mem_socle_iff_ringMul_add {c : A} :
    c ∈ socle A ↔ ∀ a b : A, ringMul a (b + c) = ringMul a b := by
  constructor
  · intro hc a b
    have hbc : b * c = b + c := mem_socle_iff.mp hc b
    have habc : (a * b) * c = a * b + c := mem_socle_iff.mp hc (a * b)
    calc ringMul a (b + c) = a * (b * c) - a - (b + c) := by rw [ringMul_apply, hbc]
      _ = (a * b + c) - a - (b + c) := by rw [← mul_assoc, habc]
      _ = ringMul a b := by rw [ringMul_apply]; abel
  · intro h; rw [mem_socle_iff_ringMul]; intro a
    have h0 := h a 0; rw [zero_add] at h0
    rw [h0, ringMul_apply, mul_zero, sub_self, zero_sub, neg_zero]

/-- Cycle set permutation $\sigma_a = (\lambda^{\mathrm{op}}_a)^{-1}$ of a right brace $A$. -/
def sigmaPerm (a : A) : Equiv.Perm A := (lambdaOpAddEquiv a).symm.toEquiv

/-- Definitional equality for `RightBrace.sigmaPerm`. -/
theorem sigmaPerm_def (a : A) : sigmaPerm a = (lambdaOpAddEquiv a).symm.toEquiv := by rfl

@[simp, grind =] theorem sigmaPerm_apply (a b : A) :
    sigmaPerm a b = lambdaOp (MulOpposite.op a⁻¹) b := by rfl

@[simp, grind =] theorem sigmaPerm_symm_apply (a b : A) :
    (sigmaPerm a).symm b = lambdaOp (MulOpposite.op a) b := by rfl

/-- In any right brace $A$, $\sigma_a(b) \cdot a = b + a$ for all $a, b \in A$. -/
theorem sigmaPerm_mul (a b : A) : sigmaPerm a b * a = b + a := by
  rw [sigmaPerm_apply, mul_eq_lambdaOp_add, apply_lambdaOp_op_inv_self]

/-- In any right brace $A$, $a^{-1} \cdot (\sigma_a(b))^{-1} = b^{-1} \cdot (\sigma_b(a))^{-1}$.
-/
theorem inv_mul_sigmaPerm_inv (a b : A) :
    a⁻¹ * (sigmaPerm a b)⁻¹ = b⁻¹ * (sigmaPerm b a)⁻¹ := by
  rw [← mul_inv_rev, ← mul_inv_rev, sigmaPerm_mul, sigmaPerm_mul, add_comm]

/-- Rump's cycle identity for `RightBrace.sigmaPerm`. -/
theorem cycle_eq_sigmaPerm (a b c : A) :
    sigmaPerm (sigmaPerm a b) (sigmaPerm a c) = sigmaPerm (sigmaPerm b a) (sigmaPerm b c) := by
  calc sigmaPerm (sigmaPerm a b) (sigmaPerm a c)
      = lambdaOp (MulOpposite.op (sigmaPerm a b)⁻¹) (lambdaOp (MulOpposite.op a⁻¹) c) := rfl
    _ = lambdaOp (MulOpposite.op (a⁻¹ * (sigmaPerm a b)⁻¹)) c := by
        rw [MulOpposite.op_mul, lambdaOp_mul_apply]
    _ = lambdaOp (MulOpposite.op (b⁻¹ * (sigmaPerm b a)⁻¹)) c := by rw [inv_mul_sigmaPerm_inv]
    _ = sigmaPerm (sigmaPerm b a) (sigmaPerm b c) := by
        rw [MulOpposite.op_mul, lambdaOp_mul_apply]; rfl

variable (A) in
/-- Canonical cycle set structure on any right brace $A$. -/
@[instance_reducible]
def toCycleSet : CycleSet A where
  sigma := sigmaPerm
  cycle_eq := cycle_eq_sigmaPerm

variable (A) in
/-- Definitional equality for `RightBrace.toCycleSet`. -/
theorem toCycleSet_def : toCycleSet A = ⟨sigmaPerm, cycle_eq_sigmaPerm⟩ := by rfl

@[simp, grind =] theorem sigma_apply (a b : A) :
    @CycleSet.sigma A (toCycleSet A) a b = lambdaOp (MulOpposite.op a⁻¹) b := by rfl

@[simp, grind =] theorem sigma_symm_apply (a b : A) :
    (@CycleSet.sigma A (toCycleSet A) a).symm b = lambdaOp (MulOpposite.op a) b := by rfl

/-- On any right brace $A$, the squaring map $T(a) = \sigma_a(a)$ equals $-(a^{-1})$. -/
@[grind =] theorem sqMap_eq_neg_inv (a : A) :
    @CycleSet.sqMap A (toCycleSet A) a = -a⁻¹ := by
  rw [@CycleSet.sqMap_apply A (toCycleSet A), sigma_apply, ← neg_inj, neg_neg,
    ← inv_eq_neg_lambdaOp_inv]

variable (A) in
/-- Explicit permutation packaging the squaring map $T(a) = -(a^{-1})$ of a right brace $A$. -/
def sqMapPerm : Equiv.Perm A where
  toFun := @CycleSet.sqMap A (toCycleSet A)
  invFun b := (-b)⁻¹
  left_inv a := by dsimp only; rw [sqMap_eq_neg_inv, neg_neg, inv_inv]
  right_inv b := by dsimp only; rw [sqMap_eq_neg_inv, inv_inv, neg_neg]

variable (A) in
/-- Definitional equality for `RightBrace.sqMapPerm`. -/
theorem sqMapPerm_def : (sqMapPerm A : A → A) = @CycleSet.sqMap A (toCycleSet A) := by rfl

@[simp, grind =] theorem sqMapPerm_apply (a : A) : sqMapPerm A a = -a⁻¹ := sqMap_eq_neg_inv a

@[simp, grind =] theorem sqMapPerm_symm_apply (b : A) : (sqMapPerm A).symm b = (-b)⁻¹ := by rfl

variable (A) in
/-- The canonical cycle set `RightBrace.toCycleSet A` of any right brace $A$ is non-degenerate. -/
theorem isNondegenerate_toCycleSet : @CycleSet.IsNondegenerate A (toCycleSet A) :=
  @CycleSet.IsNondegenerate.mk A (toCycleSet A) (sqMapPerm A).bijective

end RightBrace

namespace RightBraceHom
variable {A B C : Type*} [RightBrace A] [RightBrace B] [RightBrace C]

/-- Every right brace homomorphism $f : A \to B$ induces a cycle set homomorphism between
`RightBrace.toCycleSet A` and `RightBrace.toCycleSet B`. -/
def toCycleSetHom (f : RightBraceHom A B) :
    @CycleSetHom A B (RightBrace.toCycleSet A) (RightBrace.toCycleSet B) :=
  @CycleSetHom.mk A B (RightBrace.toCycleSet A) (RightBrace.toCycleSet B) f fun a b ↦ by
    rw [RightBrace.sigma_apply, RightBrace.sigma_apply, f.map_lambdaOp, map_inv]

/-- Definitional equality for `RightBraceHom.toCycleSetHom`. -/
theorem toCycleSetHom_def (f : RightBraceHom A B) : (f.toCycleSetHom : A → B) = f := by rfl

@[simp, grind =] theorem toCycleSetHom_apply (f : RightBraceHom A B) (a : A) :
    f.toCycleSetHom a = f a := by rfl

variable (A) in
@[simp, grind =] theorem toCycleSetHom_id :
    (RightBraceHom.id A).toCycleSetHom = @CycleSetHom.id A (RightBrace.toCycleSet A) :=
  @CycleSetHom.ext A A (RightBrace.toCycleSet A) (RightBrace.toCycleSet A) _ _ fun _ ↦ rfl

@[simp, grind =] theorem toCycleSetHom_comp (g : RightBraceHom B C) (f : RightBraceHom A B) :
    (g.comp f).toCycleSetHom =
      @CycleSetHom.comp A B C (RightBrace.toCycleSet A) (RightBrace.toCycleSet B)
        (RightBrace.toCycleSet C) g.toCycleSetHom f.toCycleSetHom :=
  @CycleSetHom.ext A C (RightBrace.toCycleSet A) (RightBrace.toCycleSet C) _ _ fun _ ↦ rfl

end RightBraceHom

namespace RightBraceEquiv
variable {A B C : Type*} [RightBrace A] [RightBrace B] [RightBrace C]

/-- Every right brace isomorphism $e : A \simeq B$ induces a cycle set isomorphism between
`RightBrace.toCycleSet A` and `RightBrace.toCycleSet B`. -/
def toCycleSetEquiv (e : RightBraceEquiv A B) :
    @CycleSetEquiv A B (RightBrace.toCycleSet A) (RightBrace.toCycleSet B) :=
  @CycleSetEquiv.mk A B (RightBrace.toCycleSet A) (RightBrace.toCycleSet B)
    e.toAddEquiv.toEquiv
    (@CycleSetHom.map_sigma' A B (RightBrace.toCycleSet A) (RightBrace.toCycleSet B)
      e.toRightBraceHom.toCycleSetHom)

/-- Definitional equality for `RightBraceEquiv.toCycleSetEquiv`. -/
theorem toCycleSetEquiv_def (e : RightBraceEquiv A B) :
    (@CycleSetEquiv.toEquiv A B (RightBrace.toCycleSet A) (RightBrace.toCycleSet B)
      e.toCycleSetEquiv) = e.toAddEquiv.toEquiv := by rfl

@[simp, grind =] theorem toCycleSetEquiv_apply (e : RightBraceEquiv A B) (a : A) :
    e.toCycleSetEquiv a = e a := by rfl

@[simp, grind =] theorem toCycleSetEquiv_symm_apply (e : RightBraceEquiv A B) (b : B) :
    (@CycleSetEquiv.symm A B (RightBrace.toCycleSet A) (RightBrace.toCycleSet B)
      e.toCycleSetEquiv) b = e.symm b := by rfl

variable (A) in
@[simp, grind =] theorem toCycleSetEquiv_refl :
    (RightBraceEquiv.refl A).toCycleSetEquiv =
      @CycleSetEquiv.refl A (RightBrace.toCycleSet A) :=
  @CycleSetEquiv.ext A A (RightBrace.toCycleSet A) (RightBrace.toCycleSet A) _ _ fun _ ↦ rfl

@[simp, grind =] theorem toCycleSetEquiv_symm (e : RightBraceEquiv A B) :
    e.symm.toCycleSetEquiv =
      @CycleSetEquiv.symm A B (RightBrace.toCycleSet A) (RightBrace.toCycleSet B)
        e.toCycleSetEquiv :=
  @CycleSetEquiv.ext B A (RightBrace.toCycleSet B) (RightBrace.toCycleSet A) _ _ fun _ ↦ rfl

@[simp, grind =] theorem toCycleSetEquiv_trans (e₁ : RightBraceEquiv A B)
    (e₂ : RightBraceEquiv B C) :
    (e₁.trans e₂).toCycleSetEquiv =
      @CycleSetEquiv.trans A B C (RightBrace.toCycleSet A) (RightBrace.toCycleSet B)
        (RightBrace.toCycleSet C) e₁.toCycleSetEquiv e₂.toCycleSetEquiv :=
  @CycleSetEquiv.ext A C (RightBrace.toCycleSet A) (RightBrace.toCycleSet C) _ _ fun _ ↦ rfl

end RightBraceEquiv

namespace RightBrace
variable {A : Type*} [RightBrace A]

/-- On any right brace $A$, $a \sim_\sigma b$ iff $a \cdot b^{-1} \in \mathrm{socle}(A)$. -/
theorem retractSetoid_rel_iff_mul_inv_mem_socle {a b : A} :
    @CycleSet.retractSetoid A (toCycleSet A) a b ↔ a * b⁻¹ ∈ socle A := by
  rw [@CycleSet.retractSetoid_rel A (toCycleSet A), mem_socle_iff_lambdaOp_apply]
  refine ⟨fun h c ↦ ?_, fun h ↦ Equiv.ext fun c ↦ ?_⟩
  · have hc := Equiv.congr_fun h (lambdaOp (MulOpposite.op a) c)
    rw [sigma_apply, sigma_apply, lambdaOp_op_inv_self] at hc
    rw [MulOpposite.op_mul, lambdaOp_mul_apply]; exact hc.symm
  · have hinv : b * a⁻¹ ∈ socle A := by
      simpa only [mul_inv_rev, inv_inv] using (socle A).inv_mem (mem_socle_iff_lambdaOp_apply.mpr h)
    rw [sigma_apply, sigma_apply]
    calc lambdaOp (MulOpposite.op a⁻¹) c
        = lambdaOp (MulOpposite.op (b * a⁻¹)) (lambdaOp (MulOpposite.op b⁻¹) c) := by
          rw [MulOpposite.op_mul, lambdaOp_mul_apply, apply_lambdaOp_op_inv_self]
      _ = lambdaOp (MulOpposite.op b⁻¹) c := mem_socle_iff_lambdaOp_apply.mp hinv _

/-- On any right brace $A$, $a \sim_\sigma b$ iff $a - b \in \mathrm{socle}(A)$. -/
theorem retractSetoid_rel_iff_sub_mem_socle {a b : A} :
    @CycleSet.retractSetoid A (toCycleSet A) a b ↔ a - b ∈ socle A := by
  rw [retractSetoid_rel_iff_mul_inv_mem_socle, mul_inv_mem_iff_sub_mem (socle A)]

variable (A) in
/-- On any right brace $A$, the retraction congruence coincides with the additive left coset
relation modulo `RightBrace.socle` $A$. -/
theorem retractSetoid_eq_addLeftRel_socle :
    @CycleSet.retractSetoid A (toCycleSet A) =
      QuotientAddGroup.leftRel (IsRightIdeal.toAddSubgroup (socle A)) :=
  Setoid.ext fun _ _ ↦
    retractSetoid_rel_iff_mul_inv_mem_socle.trans (addLeftRel_iff_mul_inv_mem (socle A)).symm

variable (A) in
/-- Canonical bijection $\mathrm{Ret}(A) \simeq A / \mathrm{socle}(A)_{\mathrm{add}}$. -/
def retEquivQuotientSocle :
    @CycleSet.Ret A (toCycleSet A) ≃ A ⧸ IsRightIdeal.toAddSubgroup (socle A) where
  toFun := Quotient.lift (Quotient.mk (socle A)) fun a b hab ↦
    (Quotient.mk_apply (socle A) a).trans
      ((Quotient.sound (retractSetoid_eq_addLeftRel_socle A ▸ hab)).trans
        (Quotient.mk_apply (socle A) b).symm)
  invFun := Quotient.lift (@CycleSet.retMk A (toCycleSet A)) fun _ _ hab ↦
    Quotient.sound (retractSetoid_eq_addLeftRel_socle A ▸ hab)
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

variable (A) in
/-- Evaluation formula for `RightBrace.retEquivQuotientSocle` on canonical representatives. -/
theorem retEquivQuotientSocle_def (a : A) :
    retEquivQuotientSocle A (@CycleSet.retMk A (toCycleSet A) a) = Quotient.mk (socle A) a := by
  rfl

@[simp, grind =] theorem retEquivQuotientSocle_apply (a : A) :
    retEquivQuotientSocle A (@CycleSet.retMk A (toCycleSet A) a) = Quotient.mk (socle A) a := by
  rfl

@[simp, grind =] theorem retEquivQuotientSocle_symm_apply (a : A) :
    (retEquivQuotientSocle A).symm (Quotient.mk (socle A) a) =
      @CycleSet.retMk A (toCycleSet A) a := by rfl

variable (A) in
/-- Canonical cycle set isomorphism $\mathrm{Ret}(A) \simeq A / \mathrm{socle}(A)_{\mathrm{add}}$.
-/
def retCycleSetEquivQuotientSocle :
    @CycleSetEquiv (@CycleSet.Ret A (toCycleSet A))
      (A ⧸ IsRightIdeal.toAddSubgroup (socle A))
      (@CycleSet.instCycleSetRet A (toCycleSet A)
        (@CycleSet.instIsCongruenceRetractOfNondegenerate A (toCycleSet A)
          (isNondegenerate_toCycleSet A)))
      (toCycleSet (A ⧸ IsRightIdeal.toAddSubgroup (socle A))) :=
  let _ : CycleSet A := toCycleSet A
  let _ : CycleSet.IsNondegenerate A := isNondegenerate_toCycleSet A
  let _ : CycleSet (A ⧸ IsRightIdeal.toAddSubgroup (socle A)) :=
    toCycleSet (A ⧸ IsRightIdeal.toAddSubgroup (socle A))
  @CycleSetEquiv.mk (CycleSet.Ret A) (A ⧸ IsRightIdeal.toAddSubgroup (socle A)) _ _
    (retEquivQuotientSocle A)
    fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun a b ↦
      (Quotient.mk (socle A)).toCycleSetHom.map_sigma a b

variable (A) in
/-- Evaluation formula for `RightBrace.retCycleSetEquivQuotientSocle` on canonical representatives.
-/
theorem retCycleSetEquivQuotientSocle_def (a : A) :
    retCycleSetEquivQuotientSocle A (@CycleSet.retMk A (toCycleSet A) a) =
      Quotient.mk (socle A) a := by rfl

@[simp, grind =] theorem retCycleSetEquivQuotientSocle_apply (a : A) :
    retCycleSetEquivQuotientSocle A (@CycleSet.retMk A (toCycleSet A) a) =
      Quotient.mk (socle A) a := by rfl

variable (A) in
@[simp, grind =] theorem retCycleSetEquivQuotientSocle_toEquiv :
    (@CycleSetEquiv.toEquiv (@CycleSet.Ret A (toCycleSet A))
      (A ⧸ IsRightIdeal.toAddSubgroup (socle A))
      (@CycleSet.instCycleSetRet A (toCycleSet A)
        (@CycleSet.instIsCongruenceRetractOfNondegenerate A (toCycleSet A)
          (isNondegenerate_toCycleSet A)))
      (toCycleSet (A ⧸ IsRightIdeal.toAddSubgroup (socle A)))
      (retCycleSetEquivQuotientSocle A)) = retEquivQuotientSocle A := by rfl

@[simp, grind =] theorem retCycleSetEquivQuotientSocle_symm_apply (a : A) :
    (@CycleSetEquiv.symm (@CycleSet.Ret A (toCycleSet A))
      (A ⧸ IsRightIdeal.toAddSubgroup (socle A))
      (@CycleSet.instCycleSetRet A (toCycleSet A)
        (@CycleSet.instIsCongruenceRetractOfNondegenerate A (toCycleSet A)
          (isNondegenerate_toCycleSet A)))
      (toCycleSet (A ⧸ IsRightIdeal.toAddSubgroup (socle A)))
      (retCycleSetEquivQuotientSocle A)) (Quotient.mk (socle A) a) =
      @CycleSet.retMk A (toCycleSet A) a := by rfl

end RightBrace

end SocleAndCycleSet

section Witnesses

/-- Canonical right brace structure on `ZMod4LeftBraceᵐᵒᵖ`. -/
instance instRightBraceZMod4LeftBraceMulOpposite : RightBrace ZMod4LeftBraceᵐᵒᵖ :=
  LeftBrace.toRightBraceMulOpposite inferInstance

/-- Canonical right brace structure on `Dihedral6LeftBraceᵐᵒᵖ`. -/
instance instRightBraceDihedral6LeftBraceMulOpposite : RightBrace Dihedral6LeftBraceᵐᵒᵖ :=
  LeftBrace.toRightBraceMulOpposite inferInstance

namespace RightBrace

/-- On `ZMod4LeftBraceᵐᵒᵖ`, `MulOpposite.op (ZMod4LeftBrace.mk 2)` lies in `RightBrace.socle`. -/
theorem zmod4Op_mk2_mem_socle :
    MulOpposite.op (ZMod4LeftBrace.mk 2) ∈ socle ZMod4LeftBraceᵐᵒᵖ := by
  rw [mem_socle_iff]; intro b; obtain ⟨hb, rfl⟩ := MulOpposite.op_surjective b
  apply MulOpposite.unop_injective; change ZMod4LeftBrace.mk 2 * hb = hb + ZMod4LeftBrace.mk 2
  revert hb; decide

/-- On `ZMod4LeftBraceᵐᵒᵖ`, `MulOpposite.op (ZMod4LeftBrace.mk 1)` is not in `RightBrace.socle`.
-/
theorem zmod4Op_mk1_not_mem_socle :
    MulOpposite.op (ZMod4LeftBrace.mk 1) ∉ socle ZMod4LeftBraceᵐᵒᵖ := by
  intro h; have h1 := congrArg (fun x : ZMod4LeftBraceᵐᵒᵖ ↦ x.unop)
    (mem_socle_iff.mp h (MulOpposite.op (ZMod4LeftBrace.mk 1)))
  revert h1; decide

/-- `RightBrace.socle ZMod4LeftBraceᵐᵒᵖ` is nontrivial ($\ne \bot$) and proper ($\ne \top$). -/
theorem zmod4Op_socle_ne_bot_and_ne_top :
    socle ZMod4LeftBraceᵐᵒᵖ ≠ ⊥ ∧ socle ZMod4LeftBraceᵐᵒᵖ ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, fun htop ↦ zmod4Op_mk1_not_mem_socle (htop ▸ Subgroup.mem_top _)⟩
  have hmem := zmod4Op_mk2_mem_socle; rw [hbot, Subgroup.mem_bot] at hmem
  have hv := congrArg (fun x : ZMod4LeftBraceᵐᵒᵖ ↦ x.unop.val) hmem; revert hv; decide

/-- The right brace module action of `ZMod4LeftBraceᵐᵒᵖ` on itself and on
`IsRightIdeal.toAddSubgroup ⊤` is nontrivial. -/
theorem zmod4Op_module_act_ne_zero :
    Module.act (MulOpposite.op (ZMod4LeftBrace.mk 1)) (MulOpposite.op (ZMod4LeftBrace.mk 1)) ≠ 0 ∧
      Module.act (⟨MulOpposite.op (ZMod4LeftBrace.mk 1), Subgroup.mem_top _⟩ :
          IsRightIdeal.toAddSubgroup (⊤ : Subgroup ZMod4LeftBraceᵐᵒᵖ))
        (MulOpposite.op (ZMod4LeftBrace.mk 1)) ≠ 0 := by
  have h1 : Module.act (MulOpposite.op (ZMod4LeftBrace.mk 1))
      (MulOpposite.op (ZMod4LeftBrace.mk 1)) ≠ 0 := by
    intro h; have hv := congrArg (fun x : ZMod4LeftBraceᵐᵒᵖ ↦ x.unop.val) h; revert hv; decide
  exact ⟨h1, fun h ↦ h1 (congrArg Subtype.val h)⟩

/-- Non-vacuity witness for `RightBrace.IsSimple`: `TrivialRightBrace (ZMod 2)` is simple. -/
theorem isSimple_trivialRightBrace_zmod2 : IsSimple (TrivialRightBrace (ZMod 2)) := by
  refine ⟨inferInstance, fun I _ ↦ ?_⟩
  have hcases : ∀ x : TrivialRightBrace (ZMod 2), x = 1 ∨ x = TrivialRightBrace.ofAdd 1 := by
    rintro ⟨v⟩; have hv : v = 0 ∨ v = 1 := by revert v; decide
    exact hv.imp (congrArg TrivialRightBrace.ofAdd) (congrArg TrivialRightBrace.ofAdd)
  by_cases h1 : TrivialRightBrace.ofAdd 1 ∈ I
  · right; rw [Subgroup.eq_top_iff']; intro x
    rcases hcases x with rfl | rfl <;> [exact I.one_mem; exact h1]
  · left; rw [Subgroup.eq_bot_iff_forall]; intro x hx
    rcases hcases x with rfl | rfl <;> [rfl; exact absurd hx h1]

end RightBrace

end Witnesses

end YangBaxter
