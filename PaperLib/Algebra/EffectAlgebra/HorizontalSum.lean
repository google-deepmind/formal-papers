module

public import PaperLib.Algebra.EffectAlgebra.Defs
public import PaperLib.Algebra.EffectAlgebra.Refinement

/-!
# Horizontal Sums of Effect Algebras

This module specializes the indexed horizontal (0–1 pasted) sum `Order.HorizontalSumEA` from
`PaperLib.Algebra.EffectAlgebra.Refinement` to the binary case
`QuantumLogic.HorizontalSumEA E₁ E₂`, identifying the bottom elements `0` and top elements `1` of
two effect algebras `E₁` and `E₂` while keeping nontrivial interior elements disjoint and
non-orthogonal across summands.

## Main declarations

- `QuantumLogic.horizontalSumFamily`, `QuantumLogic.horizontalSumFamilyInst`,
  `QuantumLogic.HorizontalSumEA`: binary 0–1 pasting of `E₁` and `E₂` factored onto
  `Order.HorizontalSumEA` over `Bool` (using `ULift` to preserve full `.{u, v}` universe
  polymorphism).
- `QuantumLogic.HorizontalSumEA.zero`, `QuantumLogic.HorizontalSumEA.one`,
  `QuantumLogic.HorizontalSumEA.inl`, `QuantumLogic.HorizontalSumEA.inr`: constructors/aliases for
  the shared bounds and left/right interior elements.
- `QuantumLogic.HorizontalSumEA.ofLeft`, `QuantumLogic.HorizontalSumEA.ofRight`: canonical
  embeddings of `E₁` and `E₂` into `HorizontalSumEA E₁ E₂`, with injectivity and preservation of
  `0` and `1` (the latter for nontrivial summands).
- `QuantumLogic.HorizontalSumEA.oadd`, `QuantumLogic.HorizontalSumEA.ocompl`,
  `QuantumLogic.HorizontalSumEA.instEffectAlgebra`: Foulis–Bennett effect algebra structure on
  `HorizontalSumEA E₁ E₂`, unified definitionally with `Order.HorizontalSumEA.instEffectAlgebra`.
- `QuantumLogic.HorizontalSumEA.oadd_ofLeft`, `QuantumLogic.HorizontalSumEA.oadd_ofRight`,
  `QuantumLogic.HorizontalSumEA.ocompl_ofLeft`, `QuantumLogic.HorizontalSumEA.ocompl_ofRight`,
  `QuantumLogic.HorizontalSumEA.ofLeft_le_iff`, `QuantumLogic.HorizontalSumEA.ofRight_le_iff`,
  `QuantumLogic.HorizontalSumEA.eq_ofLeft_or_ofRight`: embedding API for partial addition,
  orthocomplementation, and the induced partial order.
- `QuantumLogic.HorizontalSumEA.isSharp_ofLeft_iff`,
  `QuantumLogic.HorizontalSumEA.isSharp_ofRight_iff`,
  `QuantumLogic.HorizontalSumEA.isSharp_icc_sum_iff`: sharpness preservation and characterization
  of sharp elements in horizontal sums of ordered-ring unit intervals.

## References

* Shen Jun, Wu Junde, *Remarks on the sequential effect algebras*, arXiv:0903.5116 (2009)
  (source licensed under CC BY 3.0).
-/

public section

universe u v

namespace QuantumLogic

/-- Two-element family over `Bool` placing universe-lifted copies of `E₁` at `false` and `E₂` at
`true`, used to factor binary horizontal sums onto `Order.HorizontalSumEA`. -/
@[expose] def horizontalSumFamily (E₁ : Type u) (E₂ : Type v) : Bool → Type (max u v) :=
  Bool.rec (ULift.{v} E₁) (ULift.{u} E₂)

/-- Componentwise `Order.EffectAlgebra` instances for `horizontalSumFamily E₁ E₂`, obtained from
`Order.EffectAlgebra.ulift`. -/
@[instance_reducible]
instance horizontalSumFamilyInst
    (E₁ : Type u) (E₂ : Type v) [EffectAlgebra E₁] [EffectAlgebra E₂] :
    ∀ b : Bool, Order.EffectAlgebra (horizontalSumFamily E₁ E₂ b) :=
  Bool.rec Order.EffectAlgebra.ulift Order.EffectAlgebra.ulift

/-- The horizontal sum (0–1 pasting) of two effect algebras `E₁` and `E₂`, realized directly as
the `Bool`-indexed `Order.HorizontalSumEA` of `horizontalSumFamily E₁ E₂`. -/
abbrev HorizontalSumEA (E₁ : Type u) (E₂ : Type v) [EffectAlgebra E₁] [EffectAlgebra E₂] :
    Type (max u v) :=
  Order.HorizontalSumEA Bool (horizontalSumFamily E₁ E₂)

namespace HorizontalSumEA

section Embeddings

variable {E₁ : Type u} {E₂ : Type v} [EffectAlgebra E₁] [EffectAlgebra E₂]

/-- The shared bottom element `0` of `HorizontalSumEA E₁ E₂`. -/
abbrev zero : HorizontalSumEA E₁ E₂ :=
  Order.HorizontalSumEA.zero

/-- The shared top element `1` of `HorizontalSumEA E₁ E₂`. -/
abbrev one : HorizontalSumEA E₁ E₂ :=
  Order.HorizontalSumEA.one

/-- A nontrivial interior element from the left summand `E₁`. -/
abbrev inl (x : E₁) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : HorizontalSumEA E₁ E₂ :=
  Order.HorizontalSumEA.mid false ⟨x⟩
    (fun h ↦ hx0 (congrArg ULift.down h)) (fun h ↦ hx1 (congrArg ULift.down h))

/-- A nontrivial interior element from the right summand `E₂`. -/
abbrev inr (y : E₂) (hy0 : y ≠ 0) (hy1 : y ≠ 1) : HorizontalSumEA E₁ E₂ :=
  Order.HorizontalSumEA.mid true ⟨y⟩
    (fun h ↦ hy0 (congrArg ULift.down h)) (fun h ↦ hy1 (congrArg ULift.down h))

/-- Case eliminator for `HorizontalSumEA E₁ E₂` in terms of `zero`, `one`, `inl`, and `inr`. -/
@[expose, elab_as_elim] def cases {motive : HorizontalSumEA E₁ E₂ → Sort*}
    (zero : motive zero)
    (one : motive one)
    (inl : ∀ (x : E₁) (hx0 : x ≠ 0) (hx1 : x ≠ 1), motive (inl x hx0 hx1))
    (inr : ∀ (y : E₂) (hy0 : y ≠ 0) (hy1 : y ≠ 1), motive (inr y hy0 hy1)) :
    ∀ u : HorizontalSumEA E₁ E₂, motive u
  | .zero => zero
  | .one => one
  | .mid false ⟨x⟩ hx0 hx1 =>
      inl x (fun h ↦ hx0 (congrArg ULift.up h)) (fun h ↦ hx1 (congrArg ULift.up h))
  | .mid true ⟨y⟩ hy0 hy1 =>
      inr y (fun h ↦ hy0 (congrArg ULift.up h)) (fun h ↦ hy1 (congrArg ULift.up h))

/-- Canonical embedding of `E₁` into `HorizontalSumEA E₁ E₂`. -/
@[expose] noncomputable def ofLeft (x : E₁) : HorizontalSumEA E₁ E₂ :=
  Order.HorizontalSumEA.of (E := horizontalSumFamily E₁ E₂) false ⟨x⟩

/-- Canonical embedding of `E₂` into `HorizontalSumEA E₁ E₂`. -/
@[expose] noncomputable def ofRight (y : E₂) : HorizontalSumEA E₁ E₂ :=
  Order.HorizontalSumEA.of (E := horizontalSumFamily E₁ E₂) true ⟨y⟩

private lemma nontrivial_ulift {E : Type u} [Nontrivial E] : Nontrivial (ULift.{v} E) :=
  let ⟨a, b, hab⟩ := exists_pair_ne E
  ⟨⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg ULift.down h)⟩⟩

/-- Evaluation of `ofLeft x` when `x ≠ 0` and `x ≠ 1`. -/
theorem ofLeft_eq_inl {x : E₁} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    (ofLeft x : HorizontalSumEA E₁ E₂) = inl x hx0 hx1 :=
  @Order.HorizontalSumEA.of_mid Bool (horizontalSumFamily E₁ E₂) (horizontalSumFamilyInst E₁ E₂)
    false ⟨x⟩ (fun h ↦ hx0 (congrArg ULift.down h)) (fun h ↦ hx1 (congrArg ULift.down h))

/-- Evaluation of `ofRight y` when `y ≠ 0` and `y ≠ 1`. -/
theorem ofRight_eq_inr {y : E₂} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    (ofRight y : HorizontalSumEA E₁ E₂) = inr y hy0 hy1 :=
  @Order.HorizontalSumEA.of_mid Bool (horizontalSumFamily E₁ E₂) (horizontalSumFamilyInst E₁ E₂)
    true ⟨y⟩ (fun h ↦ hy0 (congrArg ULift.down h)) (fun h ↦ hy1 (congrArg ULift.down h))

/-- `ofLeft` is injective. -/
theorem ofLeft_injective : Function.Injective (ofLeft : E₁ → HorizontalSumEA E₁ E₂) :=
  fun _ _ h ↦ ULift.up.inj
    (@Order.HorizontalSumEA.of_injective Bool (horizontalSumFamily E₁ E₂)
      (horizontalSumFamilyInst E₁ E₂) false _ _ h)

/-- `ofRight` is injective. -/
theorem ofRight_injective : Function.Injective (ofRight : E₂ → HorizontalSumEA E₁ E₂) :=
  fun _ _ h ↦ ULift.up.inj
    (@Order.HorizontalSumEA.of_injective Bool (horizontalSumFamily E₁ E₂)
      (horizontalSumFamilyInst E₁ E₂) true _ _ h)

@[simp]
theorem ofLeft_inj {x₁ x₂ : E₁} :
    (ofLeft x₁ : HorizontalSumEA E₁ E₂) = ofLeft x₂ ↔ x₁ = x₂ :=
  ofLeft_injective.eq_iff

@[simp]
theorem ofRight_inj {y₁ y₂ : E₂} :
    (ofRight y₁ : HorizontalSumEA E₁ E₂) = ofRight y₂ ↔ y₁ = y₂ :=
  ofRight_injective.eq_iff

/-- Effect algebra structure on `HorizontalSumEA E₁ E₂`, unified definitionally with
`Order.HorizontalSumEA.instEffectAlgebra`. -/
@[instance_reducible]
noncomputable instance instEffectAlgebra : EffectAlgebra (HorizontalSumEA E₁ E₂) :=
  @Order.HorizontalSumEA.instEffectAlgebra Bool
    (horizontalSumFamily E₁ E₂) (horizontalSumFamilyInst E₁ E₂)

/-- Partial orthogonal addition on `HorizontalSumEA E₁ E₂`. -/
noncomputable abbrev oadd :
    HorizontalSumEA E₁ E₂ → HorizontalSumEA E₁ E₂ → Option (HorizontalSumEA E₁ E₂) :=
  EffectAlgebra.oadd

/-- Orthosupplementation on `HorizontalSumEA E₁ E₂`. -/
noncomputable abbrev ocompl : HorizontalSumEA E₁ E₂ → HorizontalSumEA E₁ E₂ :=
  EffectAlgebra.ocompl

/-- Normalization of `HorizontalSumEA.zero` to `0`. -/
theorem zero_eq : (HorizontalSumEA.zero : HorizontalSumEA E₁ E₂) = 0 :=
  rfl

/-- Normalization of `HorizontalSumEA.one` to `1`. -/
theorem one_eq : (HorizontalSumEA.one : HorizontalSumEA E₁ E₂) = 1 :=
  rfl

/-- `ofLeft` maps `0` to `0`. -/
@[simp]
theorem ofLeft_zero : (ofLeft (0 : E₁) : HorizontalSumEA E₁ E₂) = 0 :=
  @Order.HorizontalSumEA.of_zero Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) false

/-- When `E₁` is nontrivial, `ofLeft` maps `1` to `1`. -/
@[simp]
theorem ofLeft_one [Nontrivial E₁] : (ofLeft (1 : E₁) : HorizontalSumEA E₁ E₂) = 1 :=
  @Order.HorizontalSumEA.of_one Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) false nontrivial_ulift

/-- `ofRight` maps `0` to `0`. -/
@[simp]
theorem ofRight_zero : (ofRight (0 : E₂) : HorizontalSumEA E₁ E₂) = 0 :=
  @Order.HorizontalSumEA.of_zero Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) true

/-- When `E₂` is nontrivial, `ofRight` maps `1` to `1`. -/
@[simp]
theorem ofRight_one [Nontrivial E₂] : (ofRight (1 : E₂) : HorizontalSumEA E₁ E₂) = 1 :=
  @Order.HorizontalSumEA.of_one Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) true nontrivial_ulift

/-- `ofLeft x = 0` iff `x = 0`. -/
@[simp]
theorem ofLeft_eq_zero_iff {x : E₁} : (ofLeft x : HorizontalSumEA E₁ E₂) = 0 ↔ x = 0 := by
  rw [← ofLeft_zero (E₁ := E₁) (E₂ := E₂), ofLeft_inj]

/-- When `E₁` is nontrivial, `ofLeft x = 1` iff `x = 1`. -/
@[simp]
theorem ofLeft_eq_one_iff [Nontrivial E₁] {x : E₁} :
    (ofLeft x : HorizontalSumEA E₁ E₂) = 1 ↔ x = 1 := by
  rw [← ofLeft_one (E₁ := E₁) (E₂ := E₂), ofLeft_inj]

/-- `ofRight y = 0` iff `y = 0`. -/
@[simp]
theorem ofRight_eq_zero_iff {y : E₂} : (ofRight y : HorizontalSumEA E₁ E₂) = 0 ↔ y = 0 := by
  rw [← ofRight_zero (E₁ := E₁) (E₂ := E₂), ofRight_inj]

/-- When `E₂` is nontrivial, `ofRight y = 1` iff `y = 1`. -/
@[simp]
theorem ofRight_eq_one_iff [Nontrivial E₂] {y : E₂} :
    (ofRight y : HorizontalSumEA E₁ E₂) = 1 ↔ y = 1 := by
  rw [← ofRight_one (E₁ := E₁) (E₂ := E₂), ofRight_inj]

/-- Identification of `EffectAlgebra.oadd` with `HorizontalSumEA.oadd`. -/
theorem oadd_eq (u v : HorizontalSumEA E₁ E₂) :
    EffectAlgebra.oadd u v = oadd u v :=
  rfl

/-- Identification of `EffectAlgebra.ocompl` with `HorizontalSumEA.ocompl`. -/
theorem ocompl_eq (u : HorizontalSumEA E₁ E₂) :
    EffectAlgebra.ocompl u = ocompl u :=
  rfl

/-- `ofLeft` preserves partial orthogonal addition. -/
@[simp]
theorem oadd_ofLeft (x y : E₁) :
    EffectAlgebra.oadd (ofLeft x : HorizontalSumEA E₁ E₂) (ofLeft y) =
      (EffectAlgebra.oadd x y).map ofLeft := by
  by_cases hnt : Nontrivial E₁
  · have h := @Order.HorizontalSumEA.of_oadd? Bool (horizontalSumFamily E₁ E₂)
      (horizontalSumFamilyInst E₁ E₂) false nontrivial_ulift ⟨x⟩ ⟨y⟩
    refine h.trans ?_
    change ((EffectAlgebra.oadd x y).map ULift.up).map _ = _
    cases EffectAlgebra.oadd x y <;> rfl
  · have : Subsingleton E₁ := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0, ofLeft_zero, EffectAlgebra.zero_oadd,
      EffectAlgebra.zero_oadd, Option.map_some, ofLeft_zero]

/-- `ofRight` preserves partial orthogonal addition. -/
@[simp]
theorem oadd_ofRight (x y : E₂) :
    EffectAlgebra.oadd (ofRight x : HorizontalSumEA E₁ E₂) (ofRight y) =
      (EffectAlgebra.oadd x y).map ofRight := by
  by_cases hnt : Nontrivial E₂
  · have h := @Order.HorizontalSumEA.of_oadd? Bool (horizontalSumFamily E₁ E₂)
      (horizontalSumFamilyInst E₁ E₂) true nontrivial_ulift ⟨x⟩ ⟨y⟩
    refine h.trans ?_
    change ((EffectAlgebra.oadd x y).map ULift.up).map _ = _
    cases EffectAlgebra.oadd x y <;> rfl
  · have : Subsingleton E₂ := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0, ofRight_zero, EffectAlgebra.zero_oadd,
      EffectAlgebra.zero_oadd, Option.map_some, ofRight_zero]

/-- Non-zero elements from opposite summands are not orthogonal (`oadd = none`). -/
theorem oadd_ofLeft_ofRight {x : E₁} {y : E₂} (hx : x ≠ 0) (hy : y ≠ 0) :
    EffectAlgebra.oadd (ofLeft x : HorizontalSumEA E₁ E₂) (ofRight y) = none :=
  @Order.HorizontalSumEA.oadd?_of_ne Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) false true Bool.false_ne_true ⟨x⟩ ⟨y⟩
    (fun h ↦ hx (congrArg ULift.down h)) (fun h ↦ hy (congrArg ULift.down h))

/-- Non-zero elements from opposite summands are not orthogonal (`oadd = none`). -/
theorem oadd_ofRight_ofLeft {y : E₂} {x : E₁} (hy : y ≠ 0) (hx : x ≠ 0) :
    EffectAlgebra.oadd (ofRight y : HorizontalSumEA E₁ E₂) (ofLeft x) = none := by
  rw [EffectAlgebra.oadd_comm, oadd_ofLeft_ofRight hx hy]

/-- When `E₁` is nontrivial, `ofLeft` preserves orthosupplementation. -/
@[simp]
theorem ocompl_ofLeft [Nontrivial E₁] (x : E₁) :
    EffectAlgebra.ocompl (ofLeft x : HorizontalSumEA E₁ E₂) =
      ofLeft (EffectAlgebra.ocompl x) :=
  (@Order.HorizontalSumEA.of_compl Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) false nontrivial_ulift ⟨x⟩).symm

/-- When `E₂` is nontrivial, `ofRight` preserves orthosupplementation. -/
@[simp]
theorem ocompl_ofRight [Nontrivial E₂] (x : E₂) :
    EffectAlgebra.ocompl (ofRight x : HorizontalSumEA E₁ E₂) =
      ofRight (EffectAlgebra.ocompl x) :=
  (@Order.HorizontalSumEA.of_compl Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) true nontrivial_ulift ⟨x⟩).symm

/-- `ofLeft` is an order embedding. -/
@[simp]
theorem ofLeft_le_iff {x y : E₁} :
    (ofLeft x : HorizontalSumEA E₁ E₂) ≤ ofLeft y ↔ x ≤ y :=
  (@Order.HorizontalSumEA.of_le_iff Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) false ⟨x⟩ ⟨y⟩).trans
    Order.GeneralizedEffectAlgebra.ulift_le_iff

/-- `ofRight` is an order embedding. -/
@[simp]
theorem ofRight_le_iff {x y : E₂} :
    (ofRight x : HorizontalSumEA E₁ E₂) ≤ ofRight y ↔ x ≤ y :=
  (@Order.HorizontalSumEA.of_le_iff Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) true ⟨x⟩ ⟨y⟩).trans
    Order.GeneralizedEffectAlgebra.ulift_le_iff

/-- When `E₁` is nontrivial, every element of `HorizontalSumEA E₁ E₂` lies in the range of
`ofLeft` or `ofRight`. -/
theorem eq_ofLeft_or_ofRight [Nontrivial E₁] (u : HorizontalSumEA E₁ E₂) :
    (∃ x : E₁, u = ofLeft x) ∨ (∃ y : E₂, u = ofRight y) := by
  cases u with
  | zero => exact Or.inl ⟨0, ofLeft_zero.symm⟩
  | one => exact Or.inl ⟨1, ofLeft_one.symm⟩
  | mid b z hz0 hz1 =>
    cases b with
    | false =>
      exact Or.inl ⟨z.down, (ofLeft_eq_inl (fun h ↦ hz0 (congrArg ULift.up h))
        (fun h ↦ hz1 (congrArg ULift.up h))).symm⟩
    | true =>
      exact Or.inr ⟨z.down, (ofRight_eq_inr (fun h ↦ hz0 (congrArg ULift.up h))
        (fun h ↦ hz1 (congrArg ULift.up h))).symm⟩

private lemma eq_ofLeft_or_ofRight_right [Nontrivial E₂] (u : HorizontalSumEA E₁ E₂) :
    (∃ x : E₁, u = ofLeft x) ∨ (∃ y : E₂, u = ofRight y) := by
  cases u with
  | zero => exact Or.inr ⟨0, ofRight_zero.symm⟩
  | one => exact Or.inr ⟨1, ofRight_one.symm⟩
  | mid b z hz0 hz1 =>
    cases b with
    | false =>
      exact Or.inl ⟨z.down, (ofLeft_eq_inl (fun h ↦ hz0 (congrArg ULift.up h))
        (fun h ↦ hz1 (congrArg ULift.up h))).symm⟩
    | true =>
      exact Or.inr ⟨z.down, (ofRight_eq_inr (fun h ↦ hz0 (congrArg ULift.up h))
        (fun h ↦ hz1 (congrArg ULift.up h))).symm⟩

private lemma not_ofRight_le_ofLeft {x : E₁} {y : E₂}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ¬ ((ofRight y : HorizontalSumEA E₁ E₂) ≤ ofLeft x) :=
  @Order.HorizontalSumEA.not_of_le_of_ne Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) true false Bool.false_ne_true.symm ⟨y⟩ ⟨x⟩
    (fun h ↦ hy0 (congrArg ULift.down h)) (fun h ↦ hy1 (congrArg ULift.down h))
    (fun h ↦ hx0 (congrArg ULift.down h)) (fun h ↦ hx1 (congrArg ULift.down h))

private lemma not_ofLeft_le_ofRight {x : E₁} {y : E₂}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    ¬ ((ofLeft x : HorizontalSumEA E₁ E₂) ≤ ofRight y) :=
  @Order.HorizontalSumEA.not_of_le_of_ne Bool (horizontalSumFamily E₁ E₂)
    (horizontalSumFamilyInst E₁ E₂) false true Bool.false_ne_true ⟨x⟩ ⟨y⟩
    (fun h ↦ hx0 (congrArg ULift.down h)) (fun h ↦ hx1 (congrArg ULift.down h))
    (fun h ↦ hy0 (congrArg ULift.down h)) (fun h ↦ hy1 (congrArg ULift.down h))

private lemma not_one_le_and_ocompl {E : Type*} [EffectAlgebra E] [Nontrivial E] {x : E}
    (h1 : 1 ≤ x) (h2 : 1 ≤ EffectAlgebra.ocompl x) : False := by
  rw [EffectAlgebra.one_le_iff] at h1 h2
  rw [h1, EffectAlgebra.ocompl_one] at h2
  exact EffectAlgebra.zero_ne_one h2

/-- An element `ofLeft x` is sharp in `HorizontalSumEA E₁ E₂` iff `x` is sharp in `E₁`. -/
@[simp]
theorem isSharp_ofLeft_iff {x : E₁} :
    EffectAlgebra.IsSharp (ofLeft x : HorizontalSumEA E₁ E₂) ↔ EffectAlgebra.IsSharp x := by
  by_cases hnt : Nontrivial E₁
  · refine ⟨fun h y hyx hyxc ↦ ?_, fun h u hu1 hu2 ↦ ?_⟩
    · have hu := h (ofLeft_le_iff.mpr hyx)
        (by rw [ocompl_ofLeft]; exact ofLeft_le_iff.mpr hyxc)
      exact ofLeft_injective (hu.trans ofLeft_zero.symm)
    · rcases eq_ofLeft_or_ofRight u with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [ocompl_ofLeft] at hu2
        rw [h (ofLeft_le_iff.mp hu1) (ofLeft_le_iff.mp hu2), ofLeft_zero]
      · rcases eq_or_ne y 0 with rfl | hy0
        · exact ofRight_zero
        · have : Nontrivial E₂ := ⟨⟨y, 0, hy0⟩⟩
          rcases eq_or_ne y 1 with rfl | hy1
          · rw [ofRight_one] at hu1 hu2
            exact False.elim (not_one_le_and_ocompl hu1 hu2)
          · exfalso
            rcases eq_or_ne x 0 with rfl | hx0
            · rw [ofLeft_zero, EffectAlgebra.le_zero_iff, ofRight_eq_inr hy0 hy1] at hu1
              cases hu1
            · rcases eq_or_ne x 1 with rfl | hx1
              · rw [ocompl_ofLeft, EffectAlgebra.ocompl_one, ofLeft_zero,
                  EffectAlgebra.le_zero_iff, ofRight_eq_inr hy0 hy1] at hu2
                cases hu2
              · exact not_ofRight_le_ofLeft hx0 hx1 hy0 hy1 hu1
  · have : Subsingleton E₁ := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim x 0, ofLeft_zero]
    exact iff_of_true EffectAlgebra.isSharp_zero EffectAlgebra.isSharp_zero

/-- An element `ofRight y` is sharp in `HorizontalSumEA E₁ E₂` iff `y` is sharp in `E₂`. -/
@[simp]
theorem isSharp_ofRight_iff {y : E₂} :
    EffectAlgebra.IsSharp (ofRight y : HorizontalSumEA E₁ E₂) ↔ EffectAlgebra.IsSharp y := by
  by_cases hnt : Nontrivial E₂
  · refine ⟨fun h z hzy hzyc ↦ ?_, fun h u hu1 hu2 ↦ ?_⟩
    · have hu := h (ofRight_le_iff.mpr hzy)
        (by rw [ocompl_ofRight]; exact ofRight_le_iff.mpr hzyc)
      exact ofRight_injective (hu.trans ofRight_zero.symm)
    · rcases eq_ofLeft_or_ofRight_right u with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · rcases eq_or_ne z 0 with rfl | hz0
        · exact ofLeft_zero
        · have : Nontrivial E₁ := ⟨⟨z, 0, hz0⟩⟩
          rcases eq_or_ne z 1 with rfl | hz1
          · rw [ofLeft_one] at hu1 hu2
            exact False.elim (not_one_le_and_ocompl hu1 hu2)
          · exfalso
            rcases eq_or_ne y 0 with rfl | hy0
            · rw [ofRight_zero, EffectAlgebra.le_zero_iff, ofLeft_eq_inl hz0 hz1] at hu1
              cases hu1
            · rcases eq_or_ne y 1 with rfl | hy1
              · rw [ocompl_ofRight, EffectAlgebra.ocompl_one, ofRight_zero,
                  EffectAlgebra.le_zero_iff, ofLeft_eq_inl hz0 hz1] at hu2
                cases hu2
              · exact not_ofLeft_le_ofRight hz0 hz1 hy0 hy1 hu1
      · rw [ocompl_ofRight] at hu2
        rw [h (ofRight_le_iff.mp hu1) (ofRight_le_iff.mp hu2), ofRight_zero]
  · have : Subsingleton E₂ := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim y 0, ofRight_zero]
    exact iff_of_true EffectAlgebra.isSharp_zero EffectAlgebra.isSharp_zero

/-- Characterization of sharp elements in the horizontal sum of two ordered-ring unit intervals
`Set.Icc (0 : R) 1`: only `0` and `1` are sharp. -/
theorem isSharp_icc_sum_iff {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    (u : HorizontalSumEA (Set.Icc (0 : R) 1) (Set.Icc (0 : R) 1)) :
    EffectAlgebra.IsSharp u ↔ u = 0 ∨ u = 1 := by
  have : Nontrivial (Set.Icc (0 : R) 1) := EffectAlgebra.nontrivial_icc
  rcases eq_ofLeft_or_ofRight u with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [isSharp_ofLeft_iff, EffectAlgebra.isSharp_icc_iff, ofLeft_eq_zero_iff, ofLeft_eq_one_iff]
  · rw [isSharp_ofRight_iff, EffectAlgebra.isSharp_icc_iff, ofRight_eq_zero_iff, ofRight_eq_one_iff]

end Embeddings

end HorizontalSumEA

end QuantumLogic
