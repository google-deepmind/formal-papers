module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Noetherian.Defs

import TauCeti.Algebra.Module.Injective.SelfInjective

/-!
# Subset Annihilators, Galois Connections, and the Ikeda--Nakayama Criterion

For a subset `S` of a semiring `R`, this module defines the left annihilator
`Ring.leftAnnihilator S : Ideal R` (`{x : R | ∀ s ∈ S, x * s = 0}`) and the right annihilator
`Ring.rightAnnihilator S : Submodule Rᵐᵒᵖ R` (`{x : R | ∀ s ∈ S, s * x = 0}`), bundles the
two-sided ideal view `Ring.rightAnnihilatorIdeal J : Ideal R` for right ideals `J`, establishes
opposite-ring compatibility and the antitone Galois connection between subsets and one-sided ideals,
constructs `Ring.annihilatorOrderIso` under full double-annihilator hypotheses, and proves the
Ikeda--Nakayama annihilator characterizations of left and right self-injectivity.

## Main declarations

- `Ring.leftAnnihilator`, `Ring.rightAnnihilator`, `Ring.rightAnnihilatorIdeal`: left and right
  annihilators of `S : Set R` and bundled two-sided ideal view for `J : Submodule Rᵐᵒᵖ R`, with
  `Ring.leftAnnihilator_def`, `Ring.rightAnnihilator_def`, `Ring.rightAnnihilatorIdeal_def`,
  `Ring.mem_leftAnnihilator`, `Ring.mem_rightAnnihilator`, `Ring.mem_rightAnnihilatorIdeal`,
  `Ring.coe_leftAnnihilator`, `Ring.coe_rightAnnihilator`, `Ring.coe_rightAnnihilatorIdeal`,
  `Ring.rightAnnihilator_eq_comap_bot_colon`, `Ring.mul_mem_left_rightAnnihilator`,
  `Ring.instIsTwoSidedLeftAnnihilator`, and `Ring.instIsTwoSidedRightAnnihilatorIdeal`.
- `Ring.op_mem_leftAnnihilator_iff`, `Ring.op_mem_rightAnnihilator_iff`,
  `Ring.mem_leftAnnihilator_preimage_unop`, `Ring.mem_rightAnnihilator_preimage_unop`,
  `Ring.mem_rightAnnihilator_iff_mem_leftAnnihilator`, `Ring.leftAnnihilator_span_eq_annihilator`,
  `Ring.leftAnnihilator_coe_ideal_span`: opposite-ring duality and commutative specializations.
- `Ring.rightAnnihilator_coe_span`, `Ring.leftAnnihilator_coe_span`, `Ring.rightAnnihilator_sup`,
  `Ring.leftAnnihilator_sup`, `Ring.rightAnnihilator_iSup`, `Ring.leftAnnihilator_iSup`: span
  invariance and supremum-to-infimum laws.
- `Ring.subset_leftAnnihilator_iff`, `Ring.subset_leftAnnihilator_rightAnnihilator`,
  `Ring.subset_rightAnnihilator_leftAnnihilator`, `Ring.le_leftAnnihilator_rightAnnihilator`,
  `Ring.le_rightAnnihilator_leftAnnihilator`, `Ring.le_rightAnnihilator_iff`,
  `Ring.annihilatorGaloisConnection`, `Ring.leftAnnihilator_rightAnnihilator_leftAnnihilator`,
  `Ring.rightAnnihilator_leftAnnihilator_rightAnnihilator`: subset and ideal Galois adjunctions,
  double-annihilator inflation, and triple-annihilator identities.
- `Ring.annihilatorOrderIso`, `Ring.rightAnnihilator_inf_of_double_annihilator`,
  `Ring.leftAnnihilator_inf_of_double_annihilator`,
  `Ring.rightAnnihilator_iInf_of_double_annihilator`,
  `Ring.leftAnnihilator_iInf_of_double_annihilator`: bundled order anti-isomorphism
  `Ideal R ≃o (Submodule Rᵐᵒᵖ R)ᵒᵈ` and binary and indexed intersection-to-sum laws.
- `Ring.rightAnnihilator_leftAnnihilator_eq_of_fg`,
  `Ring.rightAnnihilator_leftAnnihilator_span_singleton`, `Ring.rightAnnihilator_inf`,
  `Ring.leftAnnihilator_rightAnnihilator_eq_of_fg`,
  `Ring.leftAnnihilator_rightAnnihilator_span_singleton`, `Ring.leftAnnihilator_inf`,
  `Ring.exists_mulRight_of_fg_of_ikeda_nakayama`, `Ring.exists_mulLeft_of_fg_of_ikeda_nakayama`,
  `Ring.baer_self_of_ikeda_nakayama`, `Ring.moduleInjective_self_of_ikeda_nakayama`,
  `Ring.moduleInjective_self_iff_ikeda_nakayama`, `Ring.baer_op_self_of_ikeda_nakayama`,
  `Ring.moduleInjective_op_self_of_ikeda_nakayama`,
  `Ring.moduleInjective_op_self_iff_ikeda_nakayama`: Ikeda--Nakayama theorems and converses.
- `Ring.leftAnnihilator_zmod_four_two`, `Ring.leftAnnihilator_rightAnnihilator_zmod_four_span_two`,
  `Ring.moduleInjective_zmod_four`, `Ring.leftAnnihilator_rightAnnihilator_int_span_two_ne`,
  `Ring.not_moduleInjective_int`: concrete nontrivial witnesses on `ZMod 4` and `ℤ`.
-/

@[expose] public section

namespace Ring

/-! ### Subset left and right annihilators -/

section SemiringDefs

variable {R : Type*} [Semiring R]

/-- The **left annihilator** of a subset `S` of a semiring `R`, defined as the colon left ideal
`(⊥ : Submodule R R).colon S` consisting of all `x : R` such that `x * s = 0` for every `s ∈ S`. -/
def leftAnnihilator (S : Set R) : Ideal R := (⊥ : Submodule R R).colon S

/-- Definitional expansion of `Ring.leftAnnihilator` as `(⊥ : Submodule R R).colon S`. -/
theorem leftAnnihilator_def (S : Set R) : leftAnnihilator S = (⊥ : Submodule R R).colon S := rfl

@[simp, grind =] theorem mem_leftAnnihilator {S : Set R} {x : R} :
    x ∈ leftAnnihilator S ↔ ∀ s ∈ S, x * s = 0 := by
  simp [leftAnnihilator_def, Submodule.mem_colon]

/-- The underlying set of `Ring.leftAnnihilator S` is `{x : R | ∀ s ∈ S, x * s = 0}`. -/
theorem coe_leftAnnihilator (S : Set R) :
    (leftAnnihilator S : Set R) = {x : R | ∀ s ∈ S, x * s = 0} := by ext; simp

/-- The **right annihilator** of a subset `S` of a semiring `R`, realized as the right ideal
`Submodule Rᵐᵒᵖ R` with carrier `{x : R | ∀ s ∈ S, s * x = 0}`. -/
def rightAnnihilator (S : Set R) : Submodule Rᵐᵒᵖ R where
  carrier := {x : R | ∀ s ∈ S, s * x = 0}
  add_mem' ha hb s hs := by rw [mul_add, ha s hs, hb s hs, add_zero]
  zero_mem' s _ := mul_zero s
  smul_mem' _ {_} hx s hs := by rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, hx s hs, zero_mul]

/-- Definitional expansion of `Ring.rightAnnihilator`. -/
theorem rightAnnihilator_def (S : Set R) :
    rightAnnihilator S =
      { carrier := {x : R | ∀ s ∈ S, s * x = 0}
        add_mem' := fun ha hb s hs ↦ by rw [mul_add, ha s hs, hb s hs, add_zero]
        zero_mem' := fun s _ ↦ mul_zero s
        smul_mem' := fun _ {_} hx s hs ↦ by
          rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, hx s hs, zero_mul] } := rfl

/-- The underlying set of `Ring.rightAnnihilator S` is `{x : R | ∀ s ∈ S, s * x = 0}`. -/
theorem coe_rightAnnihilator (S : Set R) :
    (rightAnnihilator S : Set R) = {x : R | ∀ s ∈ S, s * x = 0} := rfl

@[simp, grind =] theorem mem_rightAnnihilator {S : Set R} {x : R} :
    x ∈ rightAnnihilator S ↔ ∀ s ∈ S, s * x = 0 := Iff.rfl

/-- Identification of `Ring.rightAnnihilator S` with the submodule preimage under
`MulOpposite.opLinearEquiv Rᵐᵒᵖ` of the colon ideal `(⊥ : Submodule Rᵐᵒᵖ R).colon S`. -/
theorem rightAnnihilator_eq_comap_bot_colon (S : Set R) :
    rightAnnihilator S =
      Submodule.comap (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap
        ((⊥ : Submodule Rᵐᵒᵖ R).colon S) := by
  ext x
  simp [Submodule.mem_colon]

/-- The left annihilator of any left ideal `I : Ideal R` is a two-sided ideal of `R`. -/
instance instIsTwoSidedLeftAnnihilator (I : Ideal R) :
    (leftAnnihilator (I : Set R)).IsTwoSided := by
  rw [leftAnnihilator_def]
  infer_instance

/-- For any right ideal `J : Submodule Rᵐᵒᵖ R`, `Ring.rightAnnihilator (J : Set R)` is closed under
left multiplication by elements of `R`. -/
theorem mul_mem_left_rightAnnihilator {J : Submodule Rᵐᵒᵖ R} (r : R) {x : R}
    (hx : x ∈ rightAnnihilator (J : Set R)) : r * x ∈ rightAnnihilator (J : Set R) :=
  mem_rightAnnihilator.mpr fun s hs ↦
    (mul_assoc s r x).symm.trans
      (mem_rightAnnihilator.mp hx (s * r) (J.smul_mem (MulOpposite.op r) hs))

/-- For any right ideal `J : Submodule Rᵐᵒᵖ R`, the right annihilator of `J` bundled as an `Ideal R`
with carrier `(rightAnnihilator (J : Set R) : Set R)`. -/
def rightAnnihilatorIdeal (J : Submodule Rᵐᵒᵖ R) : Ideal R where
  carrier := (rightAnnihilator (J : Set R) : Set R)
  add_mem' ha hb := (rightAnnihilator (J : Set R)).add_mem ha hb
  zero_mem' := (rightAnnihilator (J : Set R)).zero_mem
  smul_mem' r {_} hx := mul_mem_left_rightAnnihilator r hx

/-- Definitional expansion of `Ring.rightAnnihilatorIdeal`. -/
theorem rightAnnihilatorIdeal_def (J : Submodule Rᵐᵒᵖ R) :
    rightAnnihilatorIdeal J =
      { carrier := (rightAnnihilator (J : Set R) : Set R)
        add_mem' := fun ha hb ↦ (rightAnnihilator (J : Set R)).add_mem ha hb
        zero_mem' := (rightAnnihilator (J : Set R)).zero_mem
        smul_mem' := fun r {_} hx ↦ mul_mem_left_rightAnnihilator r hx } := rfl

/-- The underlying set of `Ring.rightAnnihilatorIdeal J` is `(rightAnnihilator J : Set R)`. -/
@[simp] theorem coe_rightAnnihilatorIdeal (J : Submodule Rᵐᵒᵖ R) :
    (rightAnnihilatorIdeal J : Set R) = (rightAnnihilator (J : Set R) : Set R) := rfl

/-- Membership in `Ring.rightAnnihilatorIdeal J` matches `Ring.rightAnnihilator (J : Set R)`. -/
@[simp, grind =] theorem mem_rightAnnihilatorIdeal {J : Submodule Rᵐᵒᵖ R} {x : R} :
    x ∈ rightAnnihilatorIdeal J ↔ x ∈ rightAnnihilator (J : Set R) := Iff.rfl

/-- The right annihilator of any right ideal `J : Submodule Rᵐᵒᵖ R`, bundled as `Ideal R` via
`Ring.rightAnnihilatorIdeal J`, is a two-sided ideal of `R`. -/
instance instIsTwoSidedRightAnnihilatorIdeal (J : Submodule Rᵐᵒᵖ R) :
    (rightAnnihilatorIdeal J).IsTwoSided where
  mul_mem_of_left b hx := (rightAnnihilator (J : Set R)).smul_mem (MulOpposite.op b) hx

/-- For a left ideal `I : Ideal R`, `Ring.leftAnnihilator (I : Set R)` coincides with the module
annihilator `I.annihilator`. -/
theorem leftAnnihilator_eq_annihilator (I : Ideal R) :
    leftAnnihilator (I : Set R) = I.annihilator := Submodule.bot_colon

/-- Opposite-ring duality: `MulOpposite.op x` lies in `leftAnnihilator (MulOpposite.op '' S)` if
and only if `x` lies in `rightAnnihilator S`. -/
theorem op_mem_leftAnnihilator_iff {S : Set R} {x : R} :
    MulOpposite.op x ∈ leftAnnihilator (MulOpposite.op '' S) ↔ x ∈ rightAnnihilator S := by
  simp [← MulOpposite.op_mul]

/-- Opposite-ring duality: `MulOpposite.op x` lies in `rightAnnihilator (MulOpposite.op '' S)` if
and only if `x` lies in `leftAnnihilator S`. -/
theorem op_mem_rightAnnihilator_iff {S : Set R} {x : R} :
    MulOpposite.op x ∈ rightAnnihilator (MulOpposite.op '' S) ↔ x ∈ leftAnnihilator S := by
  simp [← MulOpposite.op_mul]

/-- Preimage form of opposite-ring duality for `Ring.leftAnnihilator`: `x ∈ Rᵐᵒᵖ` annihilates
`MulOpposite.unop ⁻¹' S` on the left if and only if `x.unop` annihilates `S` on the right. -/
theorem mem_leftAnnihilator_preimage_unop {S : Set R} {x : Rᵐᵒᵖ} :
    x ∈ leftAnnihilator (MulOpposite.unop ⁻¹' S) ↔ x.unop ∈ rightAnnihilator S := by
  simp only [mem_leftAnnihilator, mem_rightAnnihilator, Set.mem_preimage]
  exact ⟨fun h s hs ↦ congrArg MulOpposite.unop (h (MulOpposite.op s) hs),
    fun h y hy ↦ MulOpposite.unop_injective (by simpa using h y.unop hy)⟩

/-- Preimage form of opposite-ring duality for `Ring.rightAnnihilator`: `x ∈ Rᵐᵒᵖ` annihilates
`MulOpposite.unop ⁻¹' S` on the right if and only if `x.unop` annihilates `S` on the left. -/
theorem mem_rightAnnihilator_preimage_unop {S : Set R} {x : Rᵐᵒᵖ} :
    x ∈ rightAnnihilator (MulOpposite.unop ⁻¹' S) ↔ x.unop ∈ leftAnnihilator S := by
  simp only [mem_rightAnnihilator, mem_leftAnnihilator, Set.mem_preimage]
  exact ⟨fun h s hs ↦ congrArg MulOpposite.unop (h (MulOpposite.op s) hs),
    fun h y hy ↦ MulOpposite.unop_injective (by simpa using h y.unop hy)⟩

end SemiringDefs

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, right and left subset annihilators have the same elements. -/
theorem mem_rightAnnihilator_iff_mem_leftAnnihilator {S : Set R} {x : R} :
    x ∈ rightAnnihilator S ↔ x ∈ leftAnnihilator S := by simp [mul_comm]

/-- Over a commutative semiring, `leftAnnihilator S` equals `(Ideal.span S).annihilator`. -/
theorem leftAnnihilator_span_eq_annihilator (S : Set R) :
    leftAnnihilator S = (Ideal.span S).annihilator := Submodule.bot_colon'

/-- Over a commutative semiring, `Ring.leftAnnihilator` is invariant under `Ideal.span`. -/
@[simp] theorem leftAnnihilator_coe_ideal_span (S : Set R) :
    leftAnnihilator ((Ideal.span S : Ideal R) : Set R) = leftAnnihilator S := by
  rw [leftAnnihilator_def, Ideal.colon_span, ← leftAnnihilator_def]

end CommSemiring

/-! ### Antitone Galois connection and lattice identities -/

section GaloisConnection

variable {R : Type*} [Semiring R]

@[simp] theorem leftAnnihilator_empty : leftAnnihilator (∅ : Set R) = ⊤ := Submodule.colon_empty

@[simp] theorem rightAnnihilator_empty : rightAnnihilator (∅ : Set R) = ⊤ := by ext; simp

@[simp] theorem leftAnnihilator_singleton_zero : leftAnnihilator ({0} : Set R) = ⊤ := by ext; simp

@[simp] theorem rightAnnihilator_singleton_zero : rightAnnihilator ({0} : Set R) = ⊤ := by ext; simp

/-- The left annihilator of the zero submodule `(⊥ : Submodule S R)` is `⊤`. -/
theorem leftAnnihilator_bot {S : Type*} [Semiring S] [Module S R] :
    leftAnnihilator ((⊥ : Submodule S R) : Set R) = ⊤ := by simp

/-- The right annihilator of the zero submodule `(⊥ : Submodule S R)` is `⊤`. -/
theorem rightAnnihilator_bot {S : Type*} [Semiring S] [Module S R] :
    rightAnnihilator ((⊥ : Submodule S R) : Set R) = ⊤ := by simp

@[simp] theorem leftAnnihilator_univ : leftAnnihilator (Set.univ : Set R) = ⊥ := by
  ext x
  simp only [mem_leftAnnihilator, Set.mem_univ, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa using h 1, fun h s ↦ by simp [h]⟩

@[simp] theorem rightAnnihilator_univ : rightAnnihilator (Set.univ : Set R) = ⊥ := by
  ext x
  simp only [mem_rightAnnihilator, Set.mem_univ, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ by simpa using h 1, fun h s ↦ by simp [h]⟩

@[simp] theorem leftAnnihilator_singleton_one : leftAnnihilator ({1} : Set R) = ⊥ := by ext; simp

@[simp] theorem rightAnnihilator_singleton_one : rightAnnihilator ({1} : Set R) = ⊥ := by ext; simp

/-- The left annihilator of the top submodule `(⊤ : Submodule S R)` is `⊥`. -/
theorem leftAnnihilator_top {S : Type*} [Semiring S] [Module S R] :
    leftAnnihilator ((⊤ : Submodule S R) : Set R) = ⊥ := by simp

/-- The right annihilator of the top submodule `(⊤ : Submodule S R)` is `⊥`. -/
theorem rightAnnihilator_top {S : Type*} [Semiring S] [Module S R] :
    rightAnnihilator ((⊤ : Submodule S R) : Set R) = ⊥ := by simp

/-- Subset-level antitone Galois adjunction between `Ring.leftAnnihilator` and
`Ring.rightAnnihilator`: `S ⊆ leftAnnihilator T` if and only if `T ⊆ rightAnnihilator S`. -/
theorem subset_leftAnnihilator_iff {S T : Set R} :
    S ⊆ (leftAnnihilator T : Set R) ↔ T ⊆ (rightAnnihilator S : Set R) :=
  ⟨fun h _ ht ↦ mem_rightAnnihilator.mpr fun _ hs ↦ mem_leftAnnihilator.mp (h hs) _ ht,
   fun h _ hs ↦ mem_leftAnnihilator.mpr fun _ ht ↦ mem_rightAnnihilator.mp (h ht) _ hs⟩

/-- `Ring.leftAnnihilator` reverses subset inclusions. -/
theorem leftAnnihilator_anti : Antitone (leftAnnihilator (R := R)) :=
  fun _ _ h ↦ Submodule.colon_mono le_rfl h

/-- `Ring.rightAnnihilator` reverses subset inclusions. -/
theorem rightAnnihilator_anti : Antitone (rightAnnihilator (R := R)) :=
  fun _ _ h _ hx s hs ↦ hx s (h hs)

@[simp] theorem leftAnnihilator_union (S₁ S₂ : Set R) :
    leftAnnihilator (S₁ ∪ S₂) = leftAnnihilator S₁ ⊓ leftAnnihilator S₂ := Submodule.colon_union

@[simp] theorem rightAnnihilator_union (S₁ S₂ : Set R) :
    rightAnnihilator (S₁ ∪ S₂) = rightAnnihilator S₁ ⊓ rightAnnihilator S₂ := by
  ext x
  simp [or_imp, forall_and]

@[simp] theorem leftAnnihilator_iUnion {ι : Sort*} (f : ι → Set R) :
    leftAnnihilator (⋃ i, f i) = ⨅ i, leftAnnihilator (f i) := Submodule.colon_iUnion f

@[simp] theorem rightAnnihilator_iUnion {ι : Sort*} (f : ι → Set R) :
    rightAnnihilator (⋃ i, f i) = ⨅ i, rightAnnihilator (f i) := by
  ext x
  simp [Submodule.mem_iInf, @forall_comm _ R]

/-- The right annihilator of `Ideal.span S` coincides with `Ring.rightAnnihilator S`. -/
@[simp] theorem rightAnnihilator_coe_span (S : Set R) :
    rightAnnihilator ((Ideal.span S : Ideal R) : Set R) = rightAnnihilator S := by
  refine le_antisymm (rightAnnihilator_anti Submodule.subset_span) fun x hx ↦ ?_
  refine mem_rightAnnihilator.mpr fun s hs ↦ ?_
  induction hs using Submodule.span_induction with
  | mem y hy => exact mem_rightAnnihilator.mp hx y hy
  | zero => exact zero_mul x
  | add y z _ _ hy hz => rw [add_mul, hy, hz, add_zero]
  | smul r y _ hy => rw [smul_eq_mul, mul_assoc, hy, mul_zero]

/-- The left annihilator of `Submodule.span Rᵐᵒᵖ S` coincides with `Ring.leftAnnihilator S`. -/
@[simp] theorem leftAnnihilator_coe_span (S : Set R) :
    leftAnnihilator ((Submodule.span Rᵐᵒᵖ S : Submodule Rᵐᵒᵖ R) : Set R) = leftAnnihilator S := by
  refine le_antisymm (leftAnnihilator_anti Submodule.subset_span) fun x hx ↦ ?_
  refine mem_leftAnnihilator.mpr fun s hs ↦ ?_
  induction hs using Submodule.span_induction with
  | mem y hy => exact mem_leftAnnihilator.mp hx y hy
  | zero => exact mul_zero x
  | add y z _ _ hy hz => rw [mul_add, hy, hz, add_zero]
  | smul r y _ hy => rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, hy, zero_mul]

/-- `Ring.rightAnnihilator` sends binary suprema of left ideals to infima of right ideals. -/
@[simp] theorem rightAnnihilator_sup (I₁ I₂ : Ideal R) :
    rightAnnihilator ((I₁ ⊔ I₂ : Ideal R) : Set R) =
      rightAnnihilator (I₁ : Set R) ⊓ rightAnnihilator (I₂ : Set R) := by
  have h : I₁ ⊔ I₂ = Ideal.span ((I₁ : Set R) ∪ (I₂ : Set R)) := by
    rw [Ideal.span_union, Ideal.span_eq, Ideal.span_eq]
  rw [h, rightAnnihilator_coe_span, rightAnnihilator_union]

/-- `Ring.leftAnnihilator` sends binary suprema of right ideals to infima of left ideals. -/
@[simp] theorem leftAnnihilator_sup (J₁ J₂ : Submodule Rᵐᵒᵖ R) :
    leftAnnihilator ((J₁ ⊔ J₂ : Submodule Rᵐᵒᵖ R) : Set R) =
      leftAnnihilator (J₁ : Set R) ⊓ leftAnnihilator (J₂ : Set R) := by
  have h : J₁ ⊔ J₂ = Submodule.span Rᵐᵒᵖ ((J₁ : Set R) ∪ (J₂ : Set R)) := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [h, leftAnnihilator_coe_span, leftAnnihilator_union]

/-- `Ring.rightAnnihilator` sends indexed suprema of left ideals to infima of right ideals. -/
@[simp] theorem rightAnnihilator_iSup {ι : Sort*} (I : ι → Ideal R) :
    rightAnnihilator ((⨆ i, I i : Ideal R) : Set R) = ⨅ i, rightAnnihilator (I i : Set R) := by
  have h : (⨆ i, I i) = Ideal.span (⋃ i, (I i : Set R)) := by
    rw [Ideal.span_iUnion]
    simp only [Submodule.span_eq]
  rw [h, rightAnnihilator_coe_span, rightAnnihilator_iUnion]

/-- `Ring.leftAnnihilator` sends indexed suprema of right ideals to infima of left ideals. -/
@[simp] theorem leftAnnihilator_iSup {ι : Sort*} (J : ι → Submodule Rᵐᵒᵖ R) :
    leftAnnihilator ((⨆ i, J i : Submodule Rᵐᵒᵖ R) : Set R) =
      ⨅ i, leftAnnihilator (J i : Set R) := by
  have h : (⨆ i, J i) = Submodule.span Rᵐᵒᵖ (⋃ i, (J i : Set R)) := by
    rw [Submodule.span_iUnion]
    simp only [Submodule.span_eq]
  rw [h, leftAnnihilator_coe_span, leftAnnihilator_iUnion]

/-- Inflation law for subsets: `S ⊆ leftAnnihilator (rightAnnihilator S)`. -/
theorem subset_leftAnnihilator_rightAnnihilator (S : Set R) :
    S ⊆ (leftAnnihilator (rightAnnihilator S : Set R) : Set R) :=
  subset_leftAnnihilator_iff.mpr Set.Subset.rfl

/-- Inflation law for subsets: `S ⊆ rightAnnihilator (leftAnnihilator S)`. -/
theorem subset_rightAnnihilator_leftAnnihilator (S : Set R) :
    S ⊆ (rightAnnihilator (leftAnnihilator S : Set R) : Set R) :=
  subset_leftAnnihilator_iff.mp Set.Subset.rfl

/-- Inflation law for left ideals: `I ≤ leftAnnihilator (rightAnnihilator I)`. -/
theorem le_leftAnnihilator_rightAnnihilator (I : Ideal R) :
    I ≤ leftAnnihilator (rightAnnihilator (I : Set R) : Set R) :=
  subset_leftAnnihilator_rightAnnihilator (I : Set R)

/-- Inflation law for right ideals: `J ≤ rightAnnihilator (leftAnnihilator J)`. -/
theorem le_rightAnnihilator_leftAnnihilator (J : Submodule Rᵐᵒᵖ R) :
    J ≤ rightAnnihilator (leftAnnihilator (J : Set R) : Set R) :=
  subset_rightAnnihilator_leftAnnihilator (J : Set R)

/-- Antitone Galois adjunction between `Ring.rightAnnihilator` and `Ring.leftAnnihilator`. -/
theorem le_rightAnnihilator_iff {I : Ideal R} {J : Submodule Rᵐᵒᵖ R} :
    J ≤ rightAnnihilator (I : Set R) ↔ I ≤ leftAnnihilator (J : Set R) :=
  subset_leftAnnihilator_iff.symm

/-- `Ring.rightAnnihilator` and `Ring.leftAnnihilator` form an antitone Galois connection between
`Ideal R` and `Submodule Rᵐᵒᵖ R` (viewed in `OrderDual`). -/
theorem annihilatorGaloisConnection :
    GaloisConnection
      (fun I : Ideal R ↦ OrderDual.toDual (rightAnnihilator (I : Set R)))
      (fun J : (Submodule Rᵐᵒᵖ R)ᵒᵈ ↦
        leftAnnihilator ((OrderDual.ofDual J : Submodule Rᵐᵒᵖ R) : Set R)) :=
  fun _ _ ↦ le_rightAnnihilator_iff

@[simp] theorem leftAnnihilator_rightAnnihilator_leftAnnihilator (S : Set R) :
    leftAnnihilator (rightAnnihilator (leftAnnihilator S : Set R) : Set R) = leftAnnihilator S :=
  le_antisymm (leftAnnihilator_anti (subset_rightAnnihilator_leftAnnihilator S))
    (le_leftAnnihilator_rightAnnihilator (leftAnnihilator S))

@[simp] theorem rightAnnihilator_leftAnnihilator_rightAnnihilator (S : Set R) :
    rightAnnihilator (leftAnnihilator (rightAnnihilator S : Set R) : Set R) = rightAnnihilator S :=
  le_antisymm (rightAnnihilator_anti (subset_leftAnnihilator_rightAnnihilator S))
    (le_rightAnnihilator_leftAnnihilator (rightAnnihilator S))

/-- When every left ideal and every right ideal of `R` is closed under double annihilators,
`Ring.rightAnnihilator` and `Ring.leftAnnihilator` assemble into an explicit order isomorphism
`Ideal R ≃o (Submodule Rᵐᵒᵖ R)ᵒᵈ`. -/
def annihilatorOrderIso
    (hl : ∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I)
    (hr : ∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J) :
    Ideal R ≃o (Submodule Rᵐᵒᵖ R)ᵒᵈ where
  toFun I := OrderDual.toDual (rightAnnihilator (I : Set R))
  invFun J := leftAnnihilator ((OrderDual.ofDual J : Submodule Rᵐᵒᵖ R) : Set R)
  left_inv I := hl I
  right_inv J := OrderDual.toDual.injective (hr (OrderDual.ofDual J))
  map_rel_iff' {I₁ I₂} := by
    change rightAnnihilator (I₂ : Set R) ≤ rightAnnihilator (I₁ : Set R) ↔ I₁ ≤ I₂
    rw [le_rightAnnihilator_iff, hl]

/-- Definitional expansion of `Ring.annihilatorOrderIso`. -/
theorem annihilatorOrderIso_def
    (hl : ∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I)
    (hr : ∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J) :
    annihilatorOrderIso hl hr =
      { toFun := fun I ↦ OrderDual.toDual (rightAnnihilator (I : Set R))
        invFun := fun J ↦ leftAnnihilator ((OrderDual.ofDual J : Submodule Rᵐᵒᵖ R) : Set R)
        left_inv := hl
        right_inv := fun J ↦ OrderDual.toDual.injective (hr (OrderDual.ofDual J))
        map_rel_iff' := fun {_ _} ↦ (annihilatorOrderIso hl hr).map_rel_iff' } := rfl

@[simp, grind =] theorem annihilatorOrderIso_apply
    (hl : ∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I)
    (hr : ∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J)
    (I : Ideal R) :
    annihilatorOrderIso hl hr I = OrderDual.toDual (rightAnnihilator (I : Set R)) := rfl

@[simp, grind =] theorem annihilatorOrderIso_symm_apply
    (hl : ∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I)
    (hr : ∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J)
    (J : (Submodule Rᵐᵒᵖ R)ᵒᵈ) :
    (annihilatorOrderIso hl hr).symm J =
      leftAnnihilator ((OrderDual.ofDual J : Submodule Rᵐᵒᵖ R) : Set R) := rfl

/-- Under full double-annihilator closure on both left and right ideals, `Ring.rightAnnihilator`
sends binary intersections of left ideals to sums of right ideals. -/
theorem rightAnnihilator_inf_of_double_annihilator
    (hl : ∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I)
    (hr : ∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J)
    (I₁ I₂ : Ideal R) :
    rightAnnihilator ((I₁ ⊓ I₂ : Ideal R) : Set R) =
      rightAnnihilator (I₁ : Set R) ⊔ rightAnnihilator (I₂ : Set R) :=
  congrArg OrderDual.ofDual ((annihilatorOrderIso hl hr).map_inf I₁ I₂)

/-- Under full double-annihilator closure on both left and right ideals, `Ring.leftAnnihilator`
sends binary intersections of right ideals to sums of left ideals. -/
theorem leftAnnihilator_inf_of_double_annihilator
    (hl : ∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I)
    (hr : ∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J)
    (J₁ J₂ : Submodule Rᵐᵒᵖ R) :
    leftAnnihilator ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) =
      leftAnnihilator (J₁ : Set R) ⊔ leftAnnihilator (J₂ : Set R) :=
  (annihilatorOrderIso hl hr).symm.map_sup (OrderDual.toDual J₁) (OrderDual.toDual J₂)

/-- Under full double-annihilator closure on both left and right ideals, `Ring.rightAnnihilator`
sends indexed intersections of left ideals to indexed sums of right ideals. -/
theorem rightAnnihilator_iInf_of_double_annihilator {ι : Sort*}
    (hl : ∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I)
    (hr : ∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J)
    (I : ι → Ideal R) :
    rightAnnihilator ((⨅ i, I i : Ideal R) : Set R) = ⨆ i, rightAnnihilator (I i : Set R) :=
  congrArg OrderDual.ofDual ((annihilatorOrderIso hl hr).map_iInf I)

/-- Under full double-annihilator closure on both left and right ideals, `Ring.leftAnnihilator`
sends indexed intersections of right ideals to indexed sums of left ideals. -/
theorem leftAnnihilator_iInf_of_double_annihilator {ι : Sort*}
    (hl : ∀ I : Ideal R, leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I)
    (hr : ∀ J : Submodule Rᵐᵒᵖ R, rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J)
    (J : ι → Submodule Rᵐᵒᵖ R) :
    leftAnnihilator ((⨅ i, J i : Submodule Rᵐᵒᵖ R) : Set R) =
      ⨆ i, leftAnnihilator (J i : Set R) :=
  (annihilatorOrderIso hl hr).symm.map_iSup (fun i ↦ OrderDual.toDual (J i))

end GaloisConnection

/-! ### Ikeda--Nakayama annihilator characterizations -/

section IkedaNakayama

variable {R : Type*} [Ring R]

private theorem coe_leftAnnihilator_preimage_unop (S : Set R) :
    (leftAnnihilator (MulOpposite.unop ⁻¹' S) : Set Rᵐᵒᵖ) =
      MulOpposite.unop ⁻¹' (rightAnnihilator S : Set R) :=
  Set.ext fun _ ↦ mem_leftAnnihilator_preimage_unop

private theorem coe_rightAnnihilator_preimage_unop (S : Set R) :
    (rightAnnihilator (MulOpposite.unop ⁻¹' S) : Set Rᵐᵒᵖ) =
      MulOpposite.unop ⁻¹' (leftAnnihilator S : Set R) :=
  Set.ext fun _ ↦ mem_rightAnnihilator_preimage_unop

private theorem op_ikeda_nakayama_prin
    (h_prin : ∀ a : R,
      leftAnnihilator (rightAnnihilator (Ideal.span {a} : Set R) : Set R) = Ideal.span {a})
    (b : Rᵐᵒᵖ) :
    rightAnnihilator (leftAnnihilator (Submodule.span (Rᵐᵒᵖ)ᵐᵒᵖ {b} : Set Rᵐᵒᵖ) : Set Rᵐᵒᵖ) =
      Submodule.span (Rᵐᵒᵖ)ᵐᵒᵖ {b} := by
  have hspan : (Submodule.span (Rᵐᵒᵖ)ᵐᵒᵖ ({b} : Set Rᵐᵒᵖ) : Set Rᵐᵒᵖ) =
      MulOpposite.unop ⁻¹' (Ideal.span ({b.unop} : Set R) : Set R) := by
    ext y
    simp only [SetLike.mem_coe, Submodule.mem_span_singleton, Set.mem_preimage]
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨q.unop.unop, ?_⟩, fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op (MulOpposite.op r), ?_⟩⟩
    · exact MulOpposite.op_injective (by simpa [MulOpposite.smul_eq_mul_unop] using hq)
    · exact MulOpposite.unop_injective (by simpa [MulOpposite.smul_eq_mul_unop] using hr)
  apply SetLike.coe_injective
  rw [hspan, coe_leftAnnihilator_preimage_unop, coe_rightAnnihilator_preimage_unop, h_prin b.unop]

private theorem op_ikeda_nakayama_inf
    (h_inf : ∀ J₁ J₂ : Submodule Rᵐᵒᵖ R,
      leftAnnihilator ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) =
        leftAnnihilator (J₁ : Set R) ⊔ leftAnnihilator (J₂ : Set R))
    (I₁ I₂ : Ideal Rᵐᵒᵖ) :
    rightAnnihilator ((I₁ ⊓ I₂ : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) =
      rightAnnihilator (I₁ : Set Rᵐᵒᵖ) ⊔ rightAnnihilator (I₂ : Set Rᵐᵒᵖ) := by
  let e : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := MulOpposite.opLinearEquiv Rᵐᵒᵖ
  have hpre : ∀ K : Ideal Rᵐᵒᵖ,
      (K : Set Rᵐᵒᵖ) = MulOpposite.unop ⁻¹' (Submodule.comap e.toLinearMap K : Set R) :=
    fun K ↦ by ext z; simp [e]
  let J₁ : Submodule Rᵐᵒᵖ R := Submodule.comap e.toLinearMap I₁
  let J₂ : Submodule Rᵐᵒᵖ R := Submodule.comap e.toLinearMap I₂
  ext y
  have hy := SetLike.ext_iff.mp (h_inf J₁ J₂) y.unop
  have hmem : y ∈ rightAnnihilator ((I₁ ⊓ I₂ : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) ↔
      y.unop ∈ leftAnnihilator ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) := by
    rw [hpre (I₁ ⊓ I₂)]
    exact mem_rightAnnihilator_preimage_unop
  refine hmem.trans (hy.trans ?_)
  simp only [Submodule.mem_sup, hpre I₁, hpre I₂]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨MulOpposite.op a, mem_rightAnnihilator_preimage_unop.mpr ha,
      MulOpposite.op b, mem_rightAnnihilator_preimage_unop.mpr hb,
      MulOpposite.unop_injective (by simpa using hab)⟩,
    fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u.unop, mem_rightAnnihilator_preimage_unop.mp hu, v.unop,
      mem_rightAnnihilator_preimage_unop.mp hv, congrArg MulOpposite.unop huv⟩⟩

/-- **Ikeda--Nakayama double-annihilator theorem** for a left self-injective ring: every finitely
generated right ideal `J` of `R` satisfies `rightAnnihilator (leftAnnihilator J) = J`. -/
theorem rightAnnihilator_leftAnnihilator_eq_of_fg [Module.Injective R R]
    {J : Submodule Rᵐᵒᵖ R} (hJ : J.FG) :
    rightAnnihilator (leftAnnihilator (J : Set R) : Set R) = J := by
  refine le_antisymm (fun x hx ↦ ?_) (le_rightAnnihilator_leftAnnihilator J)
  obtain ⟨s, hs⟩ := hJ
  have hxs : x ∈ rightAnnihilator (leftAnnihilator (s : Set R) : Set R) := by
    rwa [← hs, leftAnnihilator_coe_span] at hx
  obtain ⟨c, rfl⟩ := TauCeti.exists_eq_sum_mul_of_forall_mul_eq_zero (a := fun i : s ↦ (i : R))
    (fun r hr ↦ mem_rightAnnihilator.mp hxs r
      (mem_leftAnnihilator.mpr fun y hy ↦ hr ⟨y, hy⟩))
  refine J.sum_mem fun i _ ↦ ?_
  rw [← hs]
  exact Submodule.smul_mem _ (MulOpposite.op (c i)) (Submodule.subset_span i.property)

/-- Over a left self-injective ring, every principal right ideal `a R` is annihilator-closed. -/
theorem rightAnnihilator_leftAnnihilator_span_singleton [Module.Injective R R] (a : R) :
    rightAnnihilator (leftAnnihilator (Submodule.span Rᵐᵒᵖ ({a} : Set R) : Set R) : Set R) =
      Submodule.span Rᵐᵒᵖ {a} :=
  rightAnnihilator_leftAnnihilator_eq_of_fg (Submodule.fg_span_singleton a)

/-- **Ikeda--Nakayama intersection theorem** in Baer form: if the regular left `R`-module satisfies
Baer's criterion, then `rightAnnihilator (I₁ ⊓ I₂) = rightAnnihilator I₁ ⊔ rightAnnihilator I₂`
for all left ideals `I₁, I₂ : Ideal R`. -/
theorem rightAnnihilator_inf_of_baer (hR : Module.Baer R R) (I₁ I₂ : Ideal R) :
    rightAnnihilator ((I₁ ⊓ I₂ : Ideal R) : Set R) =
      rightAnnihilator (I₁ : Set R) ⊔ rightAnnihilator (I₂ : Set R) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (rightAnnihilator_anti inf_le_left) (rightAnnihilator_anti inf_le_right))
  let φ : R →ₗ.[R] R := ⟨I₁, (LinearMap.mulRight R x).comp I₁.subtype⟩
  let ψ : R →ₗ.[R] R := ⟨I₂, 0⟩
  have H : ∀ (u : φ.domain) (v : ψ.domain), (u : R) = v → φ u = ψ v := fun u v huv ↦
    mem_rightAnnihilator.mp hx u ⟨u.property, huv ▸ v.property⟩
  obtain ⟨h, hh⟩ := hR (I₁ ⊔ I₂) (φ.sup ψ H).toFun
  let c : R := h 1
  have hmul : ∀ r : R, h r = r * c := fun r ↦ by
    simpa [c, smul_eq_mul] using map_smul h r (1 : R)
  have hxc : x - c ∈ rightAnnihilator (I₁ : Set R) := by
    refine mem_rightAnnihilator.mpr fun a ha ↦ ?_
    have ha' : a * c = a * x := by
      rw [← hmul a, hh a (Submodule.mem_sup_left ha)]
      exact (LinearPMap.sup_apply H ⟨a, ha⟩ 0 _ (add_zero a)).trans (by simp [φ, ψ])
    rw [mul_sub, ha', sub_self]
  have hc : c ∈ rightAnnihilator (I₂ : Set R) := by
    refine mem_rightAnnihilator.mpr fun b hb ↦ ?_
    rw [← hmul b, hh b (Submodule.mem_sup_right hb)]
    exact (LinearPMap.sup_apply H 0 ⟨b, hb⟩ _ (zero_add b)).trans (by simp [φ, ψ])
  rw [← sub_add_cancel x c]
  exact Submodule.add_mem_sup hxc hc

/-- **Ikeda--Nakayama intersection theorem** for a left self-injective ring: for all left ideals
`I₁, I₂ : Ideal R`, `rightAnnihilator (I₁ ⊓ I₂) = rightAnnihilator I₁ ⊔ rightAnnihilator I₂`. -/
theorem rightAnnihilator_inf [Module.Injective R R] (I₁ I₂ : Ideal R) :
    rightAnnihilator ((I₁ ⊓ I₂ : Ideal R) : Set R) =
      rightAnnihilator (I₁ : Set R) ⊔ rightAnnihilator (I₂ : Set R) :=
  rightAnnihilator_inf_of_baer (Module.Baer.of_injective (R := R) (Q := R) inferInstance) I₁ I₂

/-- **Ikeda--Nakayama double-annihilator theorem** for a right self-injective ring: every finitely
generated left ideal `I` of `R` satisfies `leftAnnihilator (rightAnnihilator I) = I`. -/
theorem leftAnnihilator_rightAnnihilator_eq_of_fg [Module.Injective Rᵐᵒᵖ R]
    {I : Ideal R} (hI : I.FG) :
    leftAnnihilator (rightAnnihilator (I : Set R) : Set R) = I := by
  refine le_antisymm (fun x hx ↦ ?_) (le_leftAnnihilator_rightAnnihilator I)
  obtain ⟨s, hs⟩ := hI
  have hxs : x ∈ leftAnnihilator (rightAnnihilator (s : Set R) : Set R) := by
    rwa [← hs, rightAnnihilator_coe_span] at hx
  obtain ⟨c, rfl⟩ := TauCeti.exists_eq_sum_mul_of_forall_mul_eq_zero' (a := fun i : s ↦ (i : R))
    (fun r hr ↦ mem_leftAnnihilator.mp hxs r
      (mem_rightAnnihilator.mpr fun y hy ↦ hr ⟨y, hy⟩))
  refine I.sum_mem fun i _ ↦ ?_
  rw [← hs]
  exact Ideal.mul_mem_left _ (c i) (Submodule.subset_span i.property)

/-- Over a right self-injective ring, every principal left ideal `R a` is annihilator-closed. -/
theorem leftAnnihilator_rightAnnihilator_span_singleton [Module.Injective Rᵐᵒᵖ R] (a : R) :
    leftAnnihilator (rightAnnihilator (Ideal.span ({a} : Set R) : Set R) : Set R) =
      Ideal.span {a} :=
  leftAnnihilator_rightAnnihilator_eq_of_fg (Submodule.fg_span_singleton a)

/-- **Ikeda--Nakayama intersection theorem** in Baer form for right ideals: if `R` as a right
`R`-module satisfies Baer's criterion, then
`leftAnnihilator (J₁ ⊓ J₂) = leftAnnihilator J₁ ⊔ leftAnnihilator J₂` for all right ideals
`J₁, J₂ : Submodule Rᵐᵒᵖ R`. -/
theorem leftAnnihilator_inf_of_baer (hR : Module.Baer Rᵐᵒᵖ R) (J₁ J₂ : Submodule Rᵐᵒᵖ R) :
    leftAnnihilator ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) =
      leftAnnihilator (J₁ : Set R) ⊔ leftAnnihilator (J₂ : Set R) := by
  let e : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := MulOpposite.opLinearEquiv Rᵐᵒᵖ
  let I₁ : Ideal Rᵐᵒᵖ := Submodule.comap e.symm.toLinearMap J₁
  let I₂ : Ideal Rᵐᵒᵖ := Submodule.comap e.symm.toLinearMap J₂
  have hI : rightAnnihilator ((I₁ ⊓ I₂ : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) =
      rightAnnihilator (I₁ : Set Rᵐᵒᵖ) ⊔ rightAnnihilator (I₂ : Set Rᵐᵒᵖ) :=
    rightAnnihilator_inf_of_baer ((Module.Baer.congr e).mp hR) I₁ I₂
  ext x
  have hx := SetLike.ext_iff.mp hI (MulOpposite.op x)
  rw [show ((I₁ ⊓ I₂ : Ideal Rᵐᵒᵖ) : Set Rᵐᵒᵖ) =
      MulOpposite.unop ⁻¹' ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) from rfl,
    mem_rightAnnihilator_preimage_unop] at hx
  refine hx.trans ?_
  simp only [Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, hyz⟩ ↦ ⟨y.unop, mem_rightAnnihilator_preimage_unop.mp hy, z.unop,
      mem_rightAnnihilator_preimage_unop.mp hz, congrArg MulOpposite.unop hyz⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨MulOpposite.op a, mem_rightAnnihilator_preimage_unop.mpr ha,
      MulOpposite.op b, mem_rightAnnihilator_preimage_unop.mpr hb, congrArg MulOpposite.op hab⟩⟩

/-- **Ikeda--Nakayama intersection theorem** for a right self-injective ring: for all right ideals
`J₁, J₂ : Submodule Rᵐᵒᵖ R`,
`leftAnnihilator (J₁ ⊓ J₂) = leftAnnihilator J₁ ⊔ leftAnnihilator J₂`. -/
theorem leftAnnihilator_inf [Module.Injective Rᵐᵒᵖ R] (J₁ J₂ : Submodule Rᵐᵒᵖ R) :
    leftAnnihilator ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) =
      leftAnnihilator (J₁ : Set R) ⊔ leftAnnihilator (J₂ : Set R) :=
  leftAnnihilator_inf_of_baer (Module.Baer.of_injective (R := Rᵐᵒᵖ) (Q := R) inferInstance) J₁ J₂

/-- **Ikeda--Nakayama converse on finitely generated left ideals** (without Noetherianity): if
every principal right ideal `a R` is closed under `rightAnnihilator ∘ leftAnnihilator` and
`rightAnnihilator` converts binary intersections of left ideals into sums of right ideals, then
every `R`-linear map `g : I →ₗ[R] R` on a finitely generated left ideal `I` is given by right
multiplication by some `c : R`. -/
theorem exists_mulRight_of_fg_of_ikeda_nakayama
    (h_prin : ∀ a : R,
      rightAnnihilator (leftAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) : Set R) =
        Submodule.span Rᵐᵒᵖ {a})
    (h_inf : ∀ I₁ I₂ : Ideal R,
      rightAnnihilator ((I₁ ⊓ I₂ : Ideal R) : Set R) =
        rightAnnihilator (I₁ : Set R) ⊔ rightAnnihilator (I₂ : Set R))
    {I : Ideal R} (hI : I.FG) (g : I →ₗ[R] R) :
    ∃ c : R, ∀ (x : R) (hx : x ∈ I), g ⟨x, hx⟩ = x * c := by
  classical
  obtain ⟨s, rfl⟩ := hI
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, fun x hx ↦ ?_⟩
    have hsub : (⟨x, hx⟩ : Ideal.span _) = 0 := Subtype.ext (by simpa using hx)
    rw [hsub, map_zero, mul_zero]
  | insert a s ha ih =>
    let I₀ : Ideal R := Ideal.span ((insert a s : Finset R) : Set R)
    let I₁ : Ideal R := Ideal.span {a}
    let I₂ : Ideal R := Ideal.span (s : Set R)
    have hsup : I₁ ⊔ I₂ = I₀ := by
      simp only [I₀, I₁, I₂, Finset.coe_insert, Set.insert_eq, Ideal.span_union]
    have hI₁ : I₁ ≤ I₀ := hsup ▸ le_sup_left
    have hI₂ : I₂ ≤ I₀ := hsup ▸ le_sup_right
    have haI : a ∈ I₀ := hI₁ (Ideal.mem_span_singleton_self a)
    have hy : g ⟨a, haI⟩ ∈
        rightAnnihilator (leftAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) : Set R) := by
      rw [leftAnnihilator_coe_span]
      refine mem_rightAnnihilator.mpr fun r hr ↦ ?_
      have hra : r * a = 0 := mem_leftAnnihilator.mp hr a (Set.mem_singleton a)
      have hsmul : r • (⟨a, haI⟩ : I₀) = 0 := Subtype.ext (by simpa [smul_eq_mul] using hra)
      rw [← smul_eq_mul, ← map_smul, hsmul, map_zero]
    rw [h_prin a, Submodule.mem_span_singleton] at hy
    obtain ⟨q, hq⟩ := hy
    let c₁ : R := q.unop
    have hc₁ : ∀ (x : R) (hx₁ : x ∈ I₁), g ⟨x, hI₁ hx₁⟩ = x * c₁ := fun x hx₁ ↦ by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx₁
      have hrx : (⟨r * a, hI₁ hx₁⟩ : I₀) = r • ⟨a, haI⟩ := Subtype.ext (smul_eq_mul r a).symm
      rw [hrx, map_smul, smul_eq_mul, ← hq, MulOpposite.smul_eq_mul_unop, mul_assoc]
    obtain ⟨c₂, hc₂⟩ := ih (g.comp (Submodule.inclusion hI₂))
    have hc₁₂ : c₁ - c₂ ∈ rightAnnihilator ((I₁ ⊓ I₂ : Ideal R) : Set R) :=
      mem_rightAnnihilator.mpr fun z hz ↦ by
        rw [mul_sub, ← hc₁ z hz.1, ← hc₂ z hz.2]
        exact sub_self _
    rw [h_inf I₁ I₂, Submodule.mem_sup] at hc₁₂
    obtain ⟨d₁, hd₁, d₂, hd₂, hd⟩ := hc₁₂
    refine ⟨c₁ - d₁, fun x hx ↦ ?_⟩
    have hx' : x ∈ I₁ ⊔ I₂ := by rwa [hsup]
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx'
    have huv : (⟨u + v, hx⟩ : I₀) = ⟨u, hI₁ hu⟩ + ⟨v, hI₂ hv⟩ := rfl
    have hcd : c₁ - d₁ = c₂ + d₂ := by
      rw [sub_eq_iff_eq_add.mp hd.symm]
      abel
    rw [huv, map_add, add_mul, hc₁ u hu, mul_sub, mem_rightAnnihilator.mp hd₁ u hu, sub_zero,
      hcd, mul_add, mem_rightAnnihilator.mp hd₂ v hv, add_zero]
    exact congrArg (u * c₁ + ·) (hc₂ v hv)

/-- **Ikeda--Nakayama converse on finitely generated right ideals** (without Noetherianity): if
every principal left ideal `R a` is closed under `leftAnnihilator ∘ rightAnnihilator` and
`leftAnnihilator` converts binary intersections of right ideals into sums of left ideals, then
every `Rᵐᵒᵖ`-linear map `g : J →ₗ[Rᵐᵒᵖ] R` on a finitely generated right ideal `J` is given by
left multiplication by some `c : R`. -/
theorem exists_mulLeft_of_fg_of_ikeda_nakayama
    (h_prin : ∀ a : R,
      leftAnnihilator (rightAnnihilator (Ideal.span {a} : Set R) : Set R) = Ideal.span {a})
    (h_inf : ∀ J₁ J₂ : Submodule Rᵐᵒᵖ R,
      leftAnnihilator ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) =
        leftAnnihilator (J₁ : Set R) ⊔ leftAnnihilator (J₂ : Set R))
    {J : Submodule Rᵐᵒᵖ R} (hJ : J.FG) (g : J →ₗ[Rᵐᵒᵖ] R) :
    ∃ c : R, ∀ (x : R) (hx : x ∈ J), g ⟨x, hx⟩ = c * x := by
  obtain ⟨s, rfl⟩ := hJ
  let e : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := MulOpposite.opLinearEquiv Rᵐᵒᵖ
  let J₀ : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ (s : Set R)
  let I : Ideal Rᵐᵒᵖ := J₀.map e.toLinearMap
  let f : I →ₗ[Rᵐᵒᵖ] J₀ :=
    { toFun := fun y ↦ ⟨y.val.unop, by
        obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.property
        exact (congrArg MulOpposite.unop hxy) ▸ hx⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let g' : I →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun := fun y ↦ MulOpposite.op (g (f y))
      map_add' := fun _ _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ by simp [map_smul] }
  obtain ⟨d, hd⟩ := exists_mulRight_of_fg_of_ikeda_nakayama (R := Rᵐᵒᵖ)
    (op_ikeda_nakayama_prin h_prin) (op_ikeda_nakayama_inf h_inf)
    ((Submodule.fg_span s.finite_toSet).map e.toLinearMap) g'
  exact ⟨d.unop, fun x hx ↦ by
    simpa [g', f, e] using congrArg MulOpposite.unop (hd (e x) (Submodule.mem_map_of_mem hx))⟩

end IkedaNakayama

section NoetherianIkedaNakayama

variable {R : Type*} [Ring R]

/-- Over a left Noetherian ring `R`, the Ikeda--Nakayama annihilator conditions imply that the
regular left `R`-module satisfies Baer's criterion. -/
theorem baer_self_of_ikeda_nakayama [IsNoetherianRing R]
    (h_prin : ∀ a : R,
      rightAnnihilator (leftAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) : Set R) =
        Submodule.span Rᵐᵒᵖ {a})
    (h_inf : ∀ I₁ I₂ : Ideal R,
      rightAnnihilator ((I₁ ⊓ I₂ : Ideal R) : Set R) =
        rightAnnihilator (I₁ : Set R) ⊔ rightAnnihilator (I₂ : Set R)) :
    Module.Baer R R := fun I g ↦ by
  obtain ⟨c, hc⟩ :=
    exists_mulRight_of_fg_of_ikeda_nakayama h_prin h_inf (IsNoetherian.noetherian I) g
  exact ⟨LinearMap.mulRight R c, fun x hx ↦ (hc x hx).symm⟩

/-- Over a left Noetherian ring `R`, the Ikeda--Nakayama annihilator conditions imply left
self-injectivity `Module.Injective R R`. -/
theorem moduleInjective_self_of_ikeda_nakayama [IsNoetherianRing R]
    (h_prin : ∀ a : R,
      rightAnnihilator (leftAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) : Set R) =
        Submodule.span Rᵐᵒᵖ {a})
    (h_inf : ∀ I₁ I₂ : Ideal R,
      rightAnnihilator ((I₁ ⊓ I₂ : Ideal R) : Set R) =
        rightAnnihilator (I₁ : Set R) ⊔ rightAnnihilator (I₂ : Set R)) :
    Module.Injective R R :=
  (baer_self_of_ikeda_nakayama h_prin h_inf).injective

/-- **Ikeda--Nakayama theorem** for left Noetherian rings: `R` is left self-injective if and only
if every principal right ideal `a R` equals `rightAnnihilator (leftAnnihilator (a R))` and
`rightAnnihilator (I₁ ⊓ I₂) = rightAnnihilator I₁ ⊔ rightAnnihilator I₂` for all left ideals
`I₁, I₂ : Ideal R`. -/
theorem moduleInjective_self_iff_ikeda_nakayama [IsNoetherianRing R] :
    Module.Injective R R ↔
      (∀ a : R,
        rightAnnihilator (leftAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) : Set R) =
          Submodule.span Rᵐᵒᵖ {a}) ∧
      ∀ I₁ I₂ : Ideal R,
        rightAnnihilator ((I₁ ⊓ I₂ : Ideal R) : Set R) =
          rightAnnihilator (I₁ : Set R) ⊔ rightAnnihilator (I₂ : Set R) :=
  ⟨fun _ ↦ ⟨rightAnnihilator_leftAnnihilator_span_singleton, rightAnnihilator_inf⟩,
   fun ⟨h₁, h₂⟩ ↦ moduleInjective_self_of_ikeda_nakayama h₁ h₂⟩

/-- Over a right Noetherian ring (`[IsNoetherianRing Rᵐᵒᵖ]`), the dual Ikeda--Nakayama annihilator
conditions imply that `R` as a right `R`-module satisfies Baer's criterion. -/
theorem baer_op_self_of_ikeda_nakayama [IsNoetherianRing Rᵐᵒᵖ]
    (h_prin : ∀ a : R,
      leftAnnihilator (rightAnnihilator (Ideal.span {a} : Set R) : Set R) = Ideal.span {a})
    (h_inf : ∀ J₁ J₂ : Submodule Rᵐᵒᵖ R,
      leftAnnihilator ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) =
        leftAnnihilator (J₁ : Set R) ⊔ leftAnnihilator (J₂ : Set R)) :
    Module.Baer Rᵐᵒᵖ R :=
  (Module.Baer.congr (MulOpposite.opLinearEquiv Rᵐᵒᵖ)).mpr
    (baer_self_of_ikeda_nakayama (op_ikeda_nakayama_prin h_prin) (op_ikeda_nakayama_inf h_inf))

/-- Over a right Noetherian ring (`[IsNoetherianRing Rᵐᵒᵖ]`), the dual Ikeda--Nakayama annihilator
conditions imply right self-injectivity `Module.Injective Rᵐᵒᵖ R`. -/
theorem moduleInjective_op_self_of_ikeda_nakayama [IsNoetherianRing Rᵐᵒᵖ]
    (h_prin : ∀ a : R,
      leftAnnihilator (rightAnnihilator (Ideal.span {a} : Set R) : Set R) = Ideal.span {a})
    (h_inf : ∀ J₁ J₂ : Submodule Rᵐᵒᵖ R,
      leftAnnihilator ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) =
        leftAnnihilator (J₁ : Set R) ⊔ leftAnnihilator (J₂ : Set R)) :
    Module.Injective Rᵐᵒᵖ R :=
  (baer_op_self_of_ikeda_nakayama h_prin h_inf).injective

/-- **Ikeda--Nakayama theorem** for right Noetherian rings: `R` is right self-injective if and only
if every principal left ideal `R a` equals `leftAnnihilator (rightAnnihilator (R a))` and
`leftAnnihilator (J₁ ⊓ J₂) = leftAnnihilator J₁ ⊔ leftAnnihilator J₂` for all right ideals
`J₁, J₂ : Submodule Rᵐᵒᵖ R`. -/
theorem moduleInjective_op_self_iff_ikeda_nakayama [IsNoetherianRing Rᵐᵒᵖ] :
    Module.Injective Rᵐᵒᵖ R ↔
      (∀ a : R,
        leftAnnihilator (rightAnnihilator (Ideal.span {a} : Set R) : Set R) = Ideal.span {a}) ∧
      ∀ J₁ J₂ : Submodule Rᵐᵒᵖ R,
        leftAnnihilator ((J₁ ⊓ J₂ : Submodule Rᵐᵒᵖ R) : Set R) =
          leftAnnihilator (J₁ : Set R) ⊔ leftAnnihilator (J₂ : Set R) :=
  ⟨fun _ ↦ ⟨leftAnnihilator_rightAnnihilator_span_singleton, leftAnnihilator_inf⟩,
   fun ⟨h₁, h₂⟩ ↦ moduleInjective_op_self_of_ikeda_nakayama h₁ h₂⟩

end NoetherianIkedaNakayama

/-! ### Concrete nontrivial witnesses on `ZMod 4` and `ℤ` -/

section Witnesses

/-- In `ZMod 4`, the left annihilator of `{2}` is the principal ideal `Ideal.span {2}`. -/
theorem leftAnnihilator_zmod_four_two :
    leftAnnihilator ({(2 : ZMod 4)} : Set (ZMod 4)) = Ideal.span {(2 : ZMod 4)} := by
  ext x
  simp only [mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq, Ideal.mem_span_singleton']
  revert x
  decide

/-- In `ZMod 4`, the nonzero non-unit ideal `Ideal.span {2}` equals its double annihilator. -/
theorem leftAnnihilator_rightAnnihilator_zmod_four_span_two :
    leftAnnihilator
        (rightAnnihilator ((Ideal.span {(2 : ZMod 4)} : Ideal (ZMod 4)) : Set (ZMod 4)) :
          Set (ZMod 4)) =
      Ideal.span {(2 : ZMod 4)} := by
  have hcoe : (rightAnnihilator ({(2 : ZMod 4)} : Set (ZMod 4)) : Set (ZMod 4)) =
      (leftAnnihilator ({(2 : ZMod 4)} : Set (ZMod 4)) : Set (ZMod 4)) :=
    Set.ext fun _ ↦ mem_rightAnnihilator_iff_mem_leftAnnihilator
  rw [rightAnnihilator_coe_span, hcoe, leftAnnihilator_zmod_four_two,
    leftAnnihilator_coe_ideal_span, leftAnnihilator_zmod_four_two]

private theorem ideal_zmod_four_trichotomy (I : Ideal (ZMod 4)) :
    I = ⊥ ∨ I = Ideal.span {(2 : ZMod 4)} ∨ I = ⊤ := by
  by_cases h1 : (1 : ZMod 4) ∈ I
  · exact Or.inr (Or.inr ((Ideal.eq_top_iff_one I).mpr h1))
  by_cases h3 : (3 : ZMod 4) ∈ I
  · exfalso
    have h33 : (3 : ZMod 4) * 3 = 1 := by decide
    exact h1 (h33 ▸ I.mul_mem_left 3 h3)
  by_cases h2 : (2 : ZMod 4) ∈ I
  · refine Or.inr (Or.inl (le_antisymm (fun x hx ↦ ?_)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2))))
    rw [Ideal.mem_span_singleton']
    have hdiv : ∀ y : ZMod 4, y ≠ 1 → y ≠ 3 → ∃ r : ZMod 4, r * 2 = y := by decide
    exact hdiv x (fun e ↦ h1 (e ▸ hx)) (fun e ↦ h3 (e ▸ hx))
  · refine Or.inl ((Submodule.eq_bot_iff I).mpr fun x hx ↦ ?_)
    have hzero : ∀ y : ZMod 4, y ≠ 1 → y ≠ 2 → y ≠ 3 → y = 0 := by decide
    exact hzero x (fun e ↦ h1 (e ▸ hx)) (fun e ↦ h2 (e ▸ hx)) (fun e ↦ h3 (e ▸ hx))

/-- The finite ring `ZMod 4` (with nonzero nilpotent element `2`) is self-injective, verified via
the Ikeda--Nakayama criterion `Ring.moduleInjective_self_of_ikeda_nakayama`. -/
theorem moduleInjective_zmod_four : Module.Injective (ZMod 4) (ZMod 4) := by
  refine moduleInjective_self_of_ikeda_nakayama (fun a ↦ ?_) (fun I₁ I₂ ↦ ?_)
  · ext x
    rw [leftAnnihilator_coe_span, mem_rightAnnihilator]
    simp only [SetLike.mem_coe, mem_leftAnnihilator, Set.mem_singleton_iff, forall_eq,
      Submodule.mem_span_singleton, MulOpposite.smul_eq_mul_unop]
    refine ⟨fun h ↦ ?_, fun ⟨q, hq⟩ r hr ↦ by rw [← hq, ← mul_assoc, hr, zero_mul]⟩
    have hdec : ∀ u v : ZMod 4,
        (∀ r : ZMod 4, r * u = 0 → r * v = 0) → ∃ c : ZMod 4, u * c = v := by decide
    obtain ⟨c, hc⟩ := hdec a x h
    exact ⟨MulOpposite.op c, hc⟩
  · have hlin : I₁ ≤ I₂ ∨ I₂ ≤ I₁ := by
      rcases ideal_zmod_four_trichotomy I₁ with rfl | rfl | rfl
      · exact Or.inl bot_le
      · rcases ideal_zmod_four_trichotomy I₂ with rfl | rfl | rfl
        exacts [Or.inr bot_le, Or.inl le_rfl, Or.inl le_top]
      · exact Or.inr le_top
    rcases hlin with hle | hle
    · rw [inf_eq_left.mpr hle, sup_eq_left.mpr (rightAnnihilator_anti hle)]
    · rw [inf_eq_right.mpr hle, sup_eq_right.mpr (rightAnnihilator_anti hle)]

/-- Over `ℤ`, the principal ideal `Ideal.span {2}` fails double-annihilator closure:
`leftAnnihilator (rightAnnihilator (Ideal.span {2})) = ⊤ ≠ Ideal.span {2}`. -/
theorem leftAnnihilator_rightAnnihilator_int_span_two_ne :
    leftAnnihilator (rightAnnihilator ((Ideal.span {(2 : ℤ)} : Ideal ℤ) : Set ℤ) : Set ℤ) ≠
      Ideal.span {(2 : ℤ)} := by
  have hr : rightAnnihilator ((Ideal.span {(2 : ℤ)} : Ideal ℤ) : Set ℤ) = ⊥ := by
    rw [rightAnnihilator_coe_span]
    ext x
    simp
  rw [hr, leftAnnihilator_bot]
  intro h
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h ▸ Submodule.mem_top
  rw [Ideal.mem_span_singleton] at h1
  omega

/-- The ring of integers `ℤ` is Noetherian and nontrivial, yet not self-injective. -/
theorem not_moduleInjective_int : ¬ Module.Injective ℤ ℤ := by
  intro h
  have hspan := rightAnnihilator_leftAnnihilator_span_singleton (R := ℤ) (2 : ℤ)
  have hl : leftAnnihilator (Submodule.span ℤᵐᵒᵖ ({(2 : ℤ)} : Set ℤ) : Set ℤ) = ⊥ := by
    rw [leftAnnihilator_coe_span]
    ext x
    simp
  rw [hl, rightAnnihilator_bot] at hspan
  have h1 : (1 : ℤ) ∈ Submodule.span ℤᵐᵒᵖ ({(2 : ℤ)} : Set ℤ) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_singleton] at h1
  obtain ⟨q, hq⟩ := h1
  have hmul : (2 : ℤ) * q.unop = 1 := hq
  omega

end Witnesses

end Ring
