module

public import PaperLib.Algebra.SkewBrace.Simple

import Mathlib.Tactic.Ring

/-!
# Two-Sided Skew Braces, Inner Conjugation Automorphisms, and Jacobson Radical Nilpotency

This module develops **two-sided skew braces** (`SkewLeftBrace.IsTwoSided`)—skew left braces
$(A, +, \cdot)$ satisfying the right skew distributivity law
$(a + b) \cdot c = a \cdot c - c + b \cdot c$ alongside left skew distributivity—together with
their inner multiplicative conjugation automorphisms, ideal promotion for characteristic additive
subgroups, closure properties, Jacobson radical ring identities and lateral nilpotency when $(A, +)$
is abelian and finite, and a concrete $8$-element separation witness on $\mathbb{Z}/8\mathbb{Z}$.

## Main declarations

- `SkewLeftBrace.IsTwoSided`, `SkewLeftBrace.isTwoSided_iff`, `SkewLeftBrace.add_mul`,
  `SkewLeftBrace.neg_mul`, `SkewLeftBrace.sub_mul`, `SkewLeftBrace.conj_add`: two-sided skew brace
  typeclass and right-side distributivity and multiplicative conjugation identities.
- `SkewLeftBrace.conjEquiv`, `SkewLeftBrace.Subbrace.isIdeal_ofCharacteristicAddSubgroup`,
  `SkewLeftBrace.Ideal.ofCharacteristicAddSubgroup`: inner multiplicative conjugation as a skew
  left brace automorphism $x \mapsto a \cdot x \cdot a^{-1}$, and promotion of characteristic
  subgroups of $(A, +)$ to two-sided ideals.
- `SkewLeftBrace.IsTrivial.isTwoSided`, `SkewLeftBrace.IsAlmostTrivial.isTwoSided`,
  `SkewLeftBrace.IsTwoSided.of_surjective`, `SkewLeftBrace.instIsTwoSidedQuotient`,
  `SkewLeftBrace.isTwoSided_congr`, `SkewLeftBrace.instIsTwoSidedSubtype`,
  `SkewLeftBrace.instIsTwoSidedIdealSubtype`, `SkewLeftBrace.instIsTwoSidedOpposite`,
  `SkewLeftBrace.instIsTwoSidedProd`: closure of two-sided skew braces under triviality, almost
  triviality, surjective homomorphisms, quotients, isomorphisms, subbraces, ideals, opposite skew
  left braces, and binary direct products.
- `SkewLeftBrace.star_add_of_addComm`, `SkewLeftBrace.add_star_of_addComm`,
  `SkewLeftBrace.star_neg_right_of_addComm`, `SkewLeftBrace.star_neg_left_of_addComm`,
  `SkewLeftBrace.star_assoc_of_addComm`, `SkewLeftBrace.add_inv_add_star_inv_of_addComm`,
  `SkewLeftBrace.starSubgroup_assoc_of_addComm`,
  `SkewLeftBrace.leftSeries_univ_eq_rightSeries_univ_of_addComm`,
  `SkewLeftBrace.isRightNilpotent_of_isTwoSided_of_addComm`,
  `SkewLeftBrace.isLeftNilpotent_of_isTwoSided_of_addComm`,
  `SkewLeftBrace.squareIdeal_lt_top_of_isTwoSided_of_addComm`: Jacobson radical ring identities and
  right/left nilpotency of finite additively commutative two-sided skew braces.
- `ZMod8TwoSidedBrace`, `ZMod8TwoSidedBrace.instSkewLeftBrace`,
  `ZMod8TwoSidedBrace.instIsTwoSided`, `ZMod8TwoSidedBrace.not_isTrivial`,
  `ZMod8TwoSidedBrace.not_isAlmostTrivial`, `ZMod8TwoSidedBrace.star_star_one_ne_zero`,
  `SkewLeftBrace.exists_nontrivial_isTwoSided_not_isTrivial_not_isAlmostTrivial`: concrete
  two-sided brace of order $8$ with $a \cdot b = a + b + 2 a b$ separating `IsTwoSided` from both
  `IsTrivial` and `IsAlmostTrivial` with nilpotency index $3$.

## References

* Marco Damele, Vicent Pérez Calabuig, *On a Cauchy theorem for finite skew braces*,
  arXiv:2602.22080 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SkewLeftBrace

open PaperLib
open PaperLib.SkewLeftBrace

/-! ### 1. Two-Sided Skew Braces and Right-Side Distributivity Identities -/

/-- A skew left brace $A$ is **two-sided** (`SkewLeftBrace.IsTwoSided A`) if it satisfies the right
skew distributivity law $(a + b) \cdot c = a \cdot c - c + b \cdot c$ for all $a, b, c \in A$. -/
class IsTwoSided (A : Type*) [SkewLeftBrace A] : Prop where
  /-- Right skew distributivity law $(a + b) \cdot c = a \cdot c - c + b \cdot c$. -/
  add_mul : ∀ a b c : A, (a + b) * c = a * c - c + b * c

section RightIdentities

variable {A : Type*} [SkewLeftBrace A]

variable (A) in
/-- Logical characterization of `SkewLeftBrace.IsTwoSided`. -/
@[simp, grind =]
theorem isTwoSided_iff : IsTwoSided A ↔ ∀ a b c : A, (a + b) * c = a * c - c + b * c :=
  ⟨fun h ↦ h.add_mul, fun h ↦ ⟨h⟩⟩

/-- Right skew distributivity in a two-sided skew brace:
$(a + b) \cdot c = a \cdot c - c + b \cdot c$. -/
theorem add_mul [IsTwoSided A] (a b c : A) : (a + b) * c = a * c - c + b * c :=
  IsTwoSided.add_mul a b c

/-- Right multiplication of an additive inverse in a two-sided skew brace:
$(-b) \cdot a = a - b \cdot a + a$. -/
theorem neg_mul [IsTwoSided A] (b a : A) : (-b) * a = a - b * a + a := by
  have h := add_mul b (-b) a
  rw [add_neg_cancel, zero_mul] at h
  have h1 : b * a + (-a + (-b) * a) = a := by
    simpa only [sub_eq_add_neg, add_assoc] using h.symm
  have h2 : -a + (-b) * a = -(b * a) + a := eq_neg_add_of_add_eq h1
  rw [← add_neg_cancel_left a ((-b) * a), h2, sub_eq_add_neg, add_assoc]

/-- Right skew distributivity over subtraction in a two-sided skew brace:
$(b - c) \cdot a = b \cdot a - c \cdot a + a$. -/
theorem sub_mul [IsTwoSided A] (b c a : A) : (b - c) * a = b * a - c * a + a := by
  rw [sub_eq_add_neg, add_mul, neg_mul]
  simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

/-- Multiplicative conjugation distributes over addition in a two-sided skew brace:
$a \cdot (b + c) \cdot a^{-1} = a \cdot b \cdot a^{-1} + a \cdot c \cdot a^{-1}$. -/
theorem conj_add [IsTwoSided A] (a b c : A) :
    a * (b + c) * a⁻¹ = a * b * a⁻¹ + a * c * a⁻¹ := by
  have hneg : (-a) * a⁻¹ = a⁻¹ + a⁻¹ := by
    rw [neg_mul, mul_inv_cancel, one_eq_zero, sub_zero]
  rw [mul_add, sub_eq_add_neg, add_mul, add_mul, hneg]
  simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left, add_neg_cancel_left]

end RightIdentities

/-! ### 2. Inner Conjugation Automorphisms and Characteristic Additive Subgroups -/

section ConjAndCharacteristic

variable {A : Type*} [SkewLeftBrace A]

/-- Inner multiplicative conjugation $x \mapsto a \cdot x \cdot a^{-1}$ bundled as a skew left brace
automorphism of a two-sided skew brace $A$, with inverse $x \mapsto a^{-1} \cdot x \cdot a$. -/
def conjEquiv [IsTwoSided A] (a : A) : SkewLeftBraceEquiv A A where
  toFun x := a * x * a⁻¹
  invFun x := a⁻¹ * x * a
  left_inv x := by group
  right_inv x := by group
  map_add' x y := conj_add a x y
  map_mul' x y := by group

/-- Definitional equality for `SkewLeftBrace.conjEquiv`. -/
theorem conjEquiv_def [IsTwoSided A] (a : A) :
    conjEquiv a =
      { toFun := fun x ↦ a * x * a⁻¹
        invFun := fun x ↦ a⁻¹ * x * a
        left_inv := fun x ↦ by group
        right_inv := fun x ↦ by group
        map_add' := fun x y ↦ conj_add a x y
        map_mul' := fun x y ↦ by group } :=
  rfl

/-- Applying `SkewLeftBrace.conjEquiv` conjugates by $a$ in $(A, \cdot)$. -/
@[simp, grind =]
theorem conjEquiv_apply [IsTwoSided A] (a x : A) : conjEquiv a x = a * x * a⁻¹ := rfl

/-- Applying the inverse of `SkewLeftBrace.conjEquiv` conjugates by $a^{-1}$ in $(A, \cdot)$. -/
@[simp, grind =]
theorem conjEquiv_symm_apply [IsTwoSided A] (a x : A) : (conjEquiv a).symm x = a⁻¹ * x * a := rfl

/-- In a two-sided skew brace $A$, every characteristic additive subgroup $H \le (A, +)$ defines a
two-sided ideal subbrace of $A$. -/
theorem Subbrace.isIdeal_ofCharacteristicAddSubgroup [IsTwoSided A] (H : AddSubgroup A)
    [hH : H.Characteristic] :
    (Subbrace.ofCharacteristicAddSubgroup H).IsIdeal :=
  ⟨Subbrace.isStrongLeftIdeal_ofCharacteristicAddSubgroup H,
    ⟨fun n hn g ↦ (SetLike.ext_iff.mp (hH.fixed (conjEquiv g).toAddEquiv) n).mpr hn⟩⟩

/-- Bundled two-sided ideal `Ideal.ofCharacteristicAddSubgroup H` associated to a characteristic
additive subgroup $H \le (A, +)$ of a two-sided skew brace $A$. -/
def Ideal.ofCharacteristicAddSubgroup [IsTwoSided A] (H : AddSubgroup A) [H.Characteristic] :
    Ideal A :=
  Ideal.ofSubbrace (Subbrace.ofCharacteristicAddSubgroup H)
    (Subbrace.isIdeal_ofCharacteristicAddSubgroup H)

/-- Definitional equality for `SkewLeftBrace.Ideal.ofCharacteristicAddSubgroup`. -/
theorem Ideal.ofCharacteristicAddSubgroup_def [IsTwoSided A] (H : AddSubgroup A)
    [H.Characteristic] :
    Ideal.ofCharacteristicAddSubgroup H =
      Ideal.ofSubbrace (Subbrace.ofCharacteristicAddSubgroup H)
        (Subbrace.isIdeal_ofCharacteristicAddSubgroup H) :=
  rfl

/-- Membership in `Ideal.ofCharacteristicAddSubgroup H` coincides with membership in $H$. -/
@[simp, grind =]
theorem Ideal.mem_ofCharacteristicAddSubgroup [IsTwoSided A] (H : AddSubgroup A)
    [H.Characteristic] {x : A} :
    x ∈ Ideal.ofCharacteristicAddSubgroup H ↔ x ∈ H :=
  Iff.rfl

/-- The underlying additive subgroup of `Ideal.ofCharacteristicAddSubgroup H` is $H$. -/
@[simp, grind =]
theorem Ideal.toAddSubgroup_ofCharacteristicAddSubgroup [IsTwoSided A] (H : AddSubgroup A)
    [H.Characteristic] :
    (Ideal.ofCharacteristicAddSubgroup H).toAddSubgroup = H :=
  SetLike.ext fun _ ↦ Iff.rfl

end ConjAndCharacteristic

/-! ### 3. Closure Properties of `IsTwoSided` -/

section ClosureSingle

variable {A : Type*} [SkewLeftBrace A]

/-- Every trivial skew left brace is two-sided. -/
theorem IsTrivial.isTwoSided (h : IsTrivial A) : IsTwoSided A :=
  ⟨fun a b c ↦ by
    rw [h (a + b) c, h a c, h b c]
    simp only [sub_eq_add_neg, add_assoc, add_neg_cancel_left]⟩

/-- Every almost trivial skew left brace is two-sided. -/
theorem IsAlmostTrivial.isTwoSided (h : IsAlmostTrivial A) : IsTwoSided A :=
  ⟨fun a b c ↦ by
    rw [h (a + b) c, h a c, h b c]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]⟩

/-- Every subbrace of a two-sided skew brace is two-sided. -/
instance instIsTwoSidedSubtype [IsTwoSided A] (S : Subbrace A) : IsTwoSided S :=
  ⟨fun a b c ↦ Subtype.ext (add_mul a.val b.val c.val)⟩

/-- Every ideal of a two-sided skew brace is two-sided on its underlying subtype. -/
instance instIsTwoSidedIdealSubtype [IsTwoSided A] (I : Ideal A) : IsTwoSided I :=
  ⟨fun a b c ↦ Subtype.ext (add_mul a.val b.val c.val)⟩

/-- If $A$ is a two-sided skew brace, then its opposite skew left brace `Opposite A` is also
two-sided. -/
instance instIsTwoSidedOpposite [IsTwoSided A] : IsTwoSided (Opposite A) :=
  ⟨fun x y z ↦ Opposite.ext <| by
    simp only [Opposite.unop_mul, Opposite.unop_add, Opposite.unop_neg, add_mul, sub_eq_add_neg,
      add_assoc]⟩

end ClosureSingle

section ClosureTwo

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Surjective skew left brace homomorphisms transport `IsTwoSided`. -/
theorem IsTwoSided.of_surjective [IsTwoSided A] (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsTwoSided B := by
  refine ⟨fun x y z ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  obtain ⟨c, rfl⟩ := hf z
  rw [← f.map_add, ← f.map_mul, add_mul, f.map_add, f.map_sub, f.map_mul, f.map_mul]

/-- Skew left brace isomorphisms preserve `IsTwoSided`. -/
theorem isTwoSided_congr (e : SkewLeftBraceEquiv A B) : IsTwoSided A ↔ IsTwoSided B :=
  ⟨fun _ ↦ IsTwoSided.of_surjective e.toSkewLeftBraceHom e.surjective,
   fun _ ↦ IsTwoSided.of_surjective e.symm.toSkewLeftBraceHom e.symm.surjective⟩

/-- Binary direct products of two-sided skew braces are two-sided. -/
instance instIsTwoSidedProd [IsTwoSided A] [IsTwoSided B] : IsTwoSided (A × B) :=
  ⟨fun x y z ↦ Prod.ext (add_mul x.1 y.1 z.1) (add_mul x.2 y.2 z.2)⟩

end ClosureTwo

section ClosureQuotient

variable {A : Type*} [SkewLeftBrace A]

/-- Every quotient of a two-sided skew brace by an ideal is two-sided. -/
instance instIsTwoSidedQuotient [IsTwoSided A] (I : Ideal A) :
    IsTwoSided (A ⧸ I.toAddSubgroup) :=
  IsTwoSided.of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective I)

end ClosureQuotient

/-! ### 4. Jacobson Radical Ring Identities and Nilpotency on Finite Abelian-Type Braces -/

section JacobsonRadicalAndNilpotency

variable {A : Type*} [SkewLeftBrace A]

/-- In any additively commutative skew left brace, the star product distributes over addition on the
right: $a \ast (b + c) = a \ast b + a \ast c$. -/
theorem star_add_of_addComm (hcomm : ∀ x y : A, x + y = y + x) (a b c : A) :
    star a (b + c) = star a b + star a c := by
  rw [star_add, add_assoc (star a b) b (star a c), hcomm b (star a c), ← add_assoc,
    add_sub_cancel_right]

/-- In any additively commutative two-sided skew brace, the star product distributes over addition
on the left: $(a + b) \ast c = a \ast c + b \ast c$. -/
theorem add_star_of_addComm [IsTwoSided A] (hcomm : ∀ x y : A, x + y = y + x) (a b c : A) :
    star (a + b) c = star a c + star b c := by
  have hlhs : star (a + b) c = -b + (-a + a * c - c) + b * c - c := by
    rw [star_apply, add_mul, neg_add_rev]
    simp only [sub_eq_add_neg, add_assoc]
  rw [hlhs, ← star_apply a c, hcomm (-b) (star a c)]
  simp only [star_apply b c, sub_eq_add_neg, add_assoc]

/-- In any additively commutative skew left brace, $a \ast (-b) = -(a \ast b)$. -/
theorem star_neg_right_of_addComm (hcomm : ∀ x y : A, x + y = y + x) (a b : A) :
    star a (-b) = -star a b := by
  have h := star_add_of_addComm hcomm a b (-b)
  rw [add_neg_cancel, star_zero_right] at h
  rw [← neg_add_cancel_left (star a b) (star a (-b)), ← h, add_zero]

/-- In any additively commutative two-sided skew brace, $(-a) \ast b = -(a \ast b)$. -/
theorem star_neg_left_of_addComm [IsTwoSided A] (hcomm : ∀ x y : A, x + y = y + x) (a b : A) :
    star (-a) b = -star a b := by
  have h := add_star_of_addComm hcomm a (-a) b
  rw [add_neg_cancel, star_zero_left] at h
  rw [← neg_add_cancel_left (star a b) (star (-a) b), ← h, add_zero]

/-- In any additively commutative two-sided skew brace, the star product is associative:
$(a \ast b) \ast c = a \ast (b \ast c)$. -/
theorem star_assoc_of_addComm [IsTwoSided A] (hcomm : ∀ x y : A, x + y = y + x) (a b c : A) :
    star (star a b) c = star a (star b c) := by
  have h1 : star (a * b) c = star (star a b) c + (star a c + star b c) := by
    rw [mul_eq_add_star_add a b, add_star_of_addComm hcomm, add_star_of_addComm hcomm,
      hcomm (star a c) (star (star a b) c), add_assoc]
  have h2 : star (a * b) c = star a (star b c) + (star a c + star b c) := by
    rw [mul_star a b c, add_assoc, hcomm (star b c) (star a c)]
  exact add_right_cancel (h1.symm.trans h2)

/-- Jacobson quasi-regularity identity in any additively commutative skew left brace:
$r + r^{-1} + r \ast r^{-1} = 0$ for every $r \in A$. -/
theorem add_inv_add_star_inv_of_addComm (hcomm : ∀ x y : A, x + y = y + x) (r : A) :
    r + r⁻¹ + star r r⁻¹ = 0 := by
  have h := mul_eq_add_star_add r r⁻¹
  rw [mul_inv_cancel, one_eq_zero, add_assoc, hcomm (star r r⁻¹) r⁻¹, ← add_assoc] at h
  exact h.symm

/-- Setwise associativity $(X \ast Y) \ast Z = X \ast (Y \ast Z)$ of `SkewLeftBrace.starSubgroup` in
any additively commutative two-sided skew brace. -/
theorem starSubgroup_assoc_of_addComm [IsTwoSided A] (hcomm : ∀ x y : A, x + y = y + x)
    (X Y Z : Set A) :
    starSubgroup (starSubgroup X Y : Set A) Z = starSubgroup X (starSubgroup Y Z : Set A) := by
  refine le_antisymm ?_ ?_
  · rw [starSubgroup_le_iff]
    intro u hu z hz
    let Nz : AddSubgroup A :=
      { carrier := {w : A | star w z ∈ starSubgroup X (starSubgroup Y Z : Set A)}
        zero_mem' := by rw [Set.mem_ofPred_eq, star_zero_left]; exact zero_mem _
        add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
          rw [Set.mem_ofPred_eq, add_star_of_addComm hcomm]; exact add_mem hv₁ hv₂
        neg_mem' := fun {v} hv ↦ by
          rw [Set.mem_ofPred_eq, star_neg_left_of_addComm hcomm]; exact neg_mem hv }
    refine (starSubgroup_le_iff (H := Nz).mpr fun x hx y hy ↦ ?_) hu
    change star (star x y) z ∈ starSubgroup X (starSubgroup Y Z : Set A)
    rw [star_assoc_of_addComm hcomm]
    exact star_mem_starSubgroup hx (star_mem_starSubgroup hy hz)
  · rw [starSubgroup_le_iff]
    intro x hx w hw
    let Mx : AddSubgroup A :=
      { carrier := {v : A | star x v ∈ starSubgroup (starSubgroup X Y : Set A) Z}
        zero_mem' := by rw [Set.mem_ofPred_eq, star_zero_right]; exact zero_mem _
        add_mem' := fun {v₁ v₂} hv₁ hv₂ ↦ by
          rw [Set.mem_ofPred_eq, star_add_of_addComm hcomm]; exact add_mem hv₁ hv₂
        neg_mem' := fun {v} hv ↦ by
          rw [Set.mem_ofPred_eq, star_neg_right_of_addComm hcomm]; exact neg_mem hv }
    refine (starSubgroup_le_iff (H := Mx).mpr fun y hy z hz ↦ ?_) hw
    change star x (star y z) ∈ starSubgroup (starSubgroup X Y : Set A) Z
    rw [← star_assoc_of_addComm hcomm]
    exact star_mem_starSubgroup (star_mem_starSubgroup hx hy) hz

private lemma starSubgroup_univ_rightSeries_of_addComm [IsTwoSided A]
    (hcomm : ∀ x y : A, x + y = y + x) (n : ℕ) :
    starSubgroup (Set.univ : Set A) (rightSeries (Set.univ : Set A) Set.univ n : Set A) =
      rightSeries (Set.univ : Set A) Set.univ (n + 1) := by
  induction n with
  | zero =>
    rw [rightSeries_succ, rightSeries_zero, AddSubgroup.closure_univ]
    rfl
  | succ n ih =>
    rw [rightSeries_succ (Set.univ : Set A) Set.univ n, ← starSubgroup_assoc_of_addComm hcomm, ih]
    rfl

/-- In any additively commutative two-sided skew brace, the global left and right star series
coincide termwise: $L^n(A, A) = R^n(A, A)$ for every $n \in \mathbb{N}$. -/
theorem leftSeries_univ_eq_rightSeries_univ_of_addComm [IsTwoSided A]
    (hcomm : ∀ x y : A, x + y = y + x) (n : ℕ) :
    leftSeries (Set.univ : Set A) Set.univ n = rightSeries (Set.univ : Set A) Set.univ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [leftSeries_succ, ih, starSubgroup_univ_rightSeries_of_addComm hcomm]

private def singleRightStarSubgroup (hcomm : ∀ x y : A, x + y = y + x) (x : A) : AddSubgroup A where
  carrier := {y : A | ∃ r : A, star x r = y}
  zero_mem' := ⟨0, star_zero_right x⟩
  add_mem' := by
    rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
    exact ⟨r₁ + r₂, star_add_of_addComm hcomm x r₁ r₂⟩
  neg_mem' := by
    rintro _ ⟨r, rfl⟩
    exact ⟨-r, star_neg_right_of_addComm hcomm x r⟩

private lemma addSubgroup_eq_of_le_of_natCard_ge [Finite A] {H K : AddSubgroup A}
    (hle : H ≤ K) (hcard : Nat.card K ≤ Nat.card H) : H = K := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hsub : (H : Set A).toFinset ⊆ (K : Set A).toFinset :=
    Set.toFinset_subset_toFinset.mpr hle
  have hcH : (H : Set A).toFinset.card = Nat.card H := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl
  have hcK : (K : Set A).toFinset.card = Nat.card K := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]; rfl
  have hfin : (H : Set A).toFinset = (K : Set A).toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact SetLike.coe_injective (Set.toFinset_inj.mp hfin)

private lemma exists_nonzero_rightAnnihilator_of_isTwoSided_of_addComm [IsTwoSided A] [Finite A]
    [Nontrivial A] (hcomm : ∀ x y : A, x + y = y + x) :
    ∃ J : AddSubgroup A, J ≠ ⊥ ∧ ∀ x ∈ J, ∀ r : A, star x r = 0 := by
  let P : Set (AddSubgroup A) := {H | H ≠ ⊥ ∧ ∀ x ∈ H, ∀ r : A, star x r ∈ H}
  have htop_ne : (⊤ : AddSubgroup A) ≠ ⊥ := by
    intro hEq
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    exact ha (AddSubgroup.mem_bot.mp (hEq ▸ AddSubgroup.mem_top a))
  have hP : P.Nonempty := ⟨⊤, htop_ne, fun _ _ _ ↦ AddSubgroup.mem_top _⟩
  let wf : WellFounded (InvImage (· < ·) (fun H : AddSubgroup A ↦ Nat.card H)) :=
    InvImage.wf _ Nat.lt_wfRel.wf
  let J := wf.min P hP
  obtain ⟨hJ_ne, hJ_inv⟩ := wf.min_mem P hP
  have hJ_min : ∀ K ∈ P, ¬ Nat.card K < Nat.card J := fun _ hK ↦ wf.not_lt_min P hK
  refine ⟨J, hJ_ne, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x, hxJ, r₀, hr₀⟩ := hnot
  let Hx := singleRightStarSubgroup hcomm x
  have hHx_ne : Hx ≠ ⊥ := by
    intro hEq
    have hmem : star x r₀ ∈ Hx := ⟨r₀, rfl⟩
    exact hr₀ (AddSubgroup.mem_bot.mp (hEq ▸ hmem))
  have hHx_inv : ∀ y ∈ Hx, ∀ s : A, star y s ∈ Hx := by
    rintro _ ⟨r, rfl⟩ s
    exact ⟨star r s, (star_assoc_of_addComm hcomm x r s).symm⟩
  have hHx_le : Hx ≤ J := by
    rintro _ ⟨r, rfl⟩
    exact hJ_inv x hxJ r
  have hHx_eq : Hx = J :=
    addSubgroup_eq_of_le_of_natCard_ge hHx_le (Nat.not_lt.mp (hJ_min Hx ⟨hHx_ne, hHx_inv⟩))
  have hneg_mem : -x ∈ Hx := hHx_eq.symm ▸ J.neg_mem hxJ
  obtain ⟨r, hr⟩ := hneg_mem
  have hzero : star x (r + r⁻¹ + star r r⁻¹) = 0 := by
    rw [add_inv_add_star_inv_of_addComm hcomm r, star_zero_right]
  rw [star_add_of_addComm hcomm, star_add_of_addComm hcomm, ← star_assoc_of_addComm hcomm, hr,
    star_neg_left_of_addComm hcomm, add_assoc, add_neg_cancel, add_zero] at hzero
  have hx0 : x = 0 := neg_eq_zero.mp hzero
  rw [hx0, star_zero_left] at hr₀
  exact hr₀ rfl

/-- Every finite additively commutative two-sided skew brace is right nilpotent. -/
theorem isRightNilpotent_of_isTwoSided_of_addComm [IsTwoSided A] [Finite A]
    (hcomm : ∀ x y : A, x + y = y + x) : IsRightNilpotent A := by
  suffices ∀ (n : ℕ) (B : Type _) [SkewLeftBrace B] [IsTwoSided B] [Finite B],
      Nat.card B = n → (∀ x y : B, x + y = y + x) → IsRightNilpotent B from
    this (Nat.card A) A rfl hcomm
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ _ _ hcard hcommB
    by_cases hsub : Subsingleton B
    · exact isRightNilpotent_iff_rightSeries.mpr
        ⟨0, eq_bot_iff.mpr fun x _ ↦ AddSubgroup.mem_bot.mpr (hsub.elim x 0)⟩
    · let _ : Nontrivial B := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨J, hJ_ne, hJ_star⟩ := exists_nonzero_rightAnnihilator_of_isTwoSided_of_addComm hcommB
      have hJ_soc : J ≤ (socle B).toAddSubgroup := by
        intro x hx
        rw [Ideal.mem_toAddSubgroup, mem_socle_iff_star_eq_zero]
        refine ⟨hJ_star x hx, fun b ↦ ?_⟩
        rw [hcommB x b, add_sub_cancel_right, sub_self]
      have hsoc_ne : (socle B).toAddSubgroup ≠ ⊥ := fun hbot ↦
        hJ_ne (eq_bot_iff.mpr (hbot ▸ hJ_soc))
      have hsoc_nt : Nontrivial (socle B).toAddSubgroup := by
        by_contra hnt
        rw [not_nontrivial_iff_subsingleton] at hnt
        exact hsoc_ne (eq_bot_iff.mpr fun x hx ↦
          AddSubgroup.mem_bot.mpr (congrArg Subtype.val (hnt.elim ⟨x, hx⟩ ⟨0, zero_mem _⟩)))
      let S := socle B
      let Q := B ⧸ S.toAddSubgroup
      have hcardS_gt : 1 < Nat.card S.toAddSubgroup := Finite.one_lt_card_iff_nontrivial.mpr hsoc_nt
      have hposQ : 0 < Nat.card Q := Nat.card_pos
      have hmul : Nat.card S.toAddSubgroup * Nat.card Q = n := by
        rw [← hcard, ← S.toAddSubgroup.index_eq_card]
        exact S.toAddSubgroup.card_mul_index
      have hlt : Nat.card Q < n := by
        calc
          Nat.card Q = 1 * Nat.card Q := (one_mul _).symm
          _ < Nat.card S.toAddSubgroup * Nat.card Q :=
            Nat.mul_lt_mul_of_pos_right hcardS_gt hposQ
          _ = n := hmul
      have hcommQ : ∀ x y : Q, x + y = y + x := fun x y ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective S x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective S y
        change Ideal.Quotient.mk S a + Ideal.Quotient.mk S b =
          Ideal.Quotient.mk S b + Ideal.Quotient.mk S a
        rw [← (Ideal.Quotient.mk S).map_add, ← (Ideal.Quotient.mk S).map_add, hcommB a b]
      have hnilQ : IsRightNilpotent Q := ih (Nat.card Q) hlt Q rfl hcommQ
      obtain ⟨m, hm⟩ := isRightNilpotent_iff_rightSeries.mp hnilQ
      have hmap := map_rightSeries (Ideal.Quotient.mk S) (Set.univ : Set B) Set.univ m
      rw [Set.image_univ_of_surjective (Ideal.Quotient.mk_surjective S), hm] at hmap
      refine isRightNilpotent_iff_rightSeries.mpr ⟨m + 1, eq_bot_iff.mpr ?_⟩
      rw [rightSeries_succ, starSubgroup_le_iff]
      intro u hu v _
      have huQ : Ideal.Quotient.mk S u = 0 :=
        AddSubgroup.mem_bot.mp (hmap ▸ AddSubgroup.mem_map_of_mem _ hu)
      have huS : u ∈ socle B := (Ideal.Quotient.mk_eq_zero_iff S).mp huQ
      exact AddSubgroup.mem_bot.mpr ((mem_socle_iff_star_eq_zero.mp huS).1 v)

/-- Every finite additively commutative two-sided skew brace is left nilpotent. -/
theorem isLeftNilpotent_of_isTwoSided_of_addComm [IsTwoSided A] [Finite A]
    (hcomm : ∀ x y : A, x + y = y + x) : IsLeftNilpotent A := by
  obtain ⟨n, hn⟩ :=
    isRightNilpotent_iff_rightSeries.mp (isRightNilpotent_of_isTwoSided_of_addComm hcomm)
  exact isLeftNilpotent_iff_leftSeries.mpr
    ⟨n, (leftSeries_univ_eq_rightSeries_univ_of_addComm hcomm n).trans hn⟩

/-- For every finite nontrivial additively commutative two-sided skew brace $A$, the square ideal
is strictly smaller than $A$: $A^2 < \top$. -/
theorem squareIdeal_lt_top_of_isTwoSided_of_addComm [IsTwoSided A] [Finite A] [Nontrivial A]
    (hcomm : ∀ x y : A, x + y = y + x) : squareIdeal A < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  have hstar_top : starSubgroup (Set.univ : Set A) Set.univ = ⊤ := by
    rw [← toAddSubgroup_squareIdeal, htop, Ideal.toAddSubgroup_top]
  have hall : ∀ n : ℕ, rightSeries (Set.univ : Set A) Set.univ n = ⊤ := by
    intro n
    induction n with
    | zero => rw [rightSeries_zero, AddSubgroup.closure_univ]
    | succ n ih =>
      rw [rightSeries_succ, ih]
      exact hstar_top
  obtain ⟨n, hn⟩ :=
    isRightNilpotent_iff_rightSeries.mp (isRightNilpotent_of_isTwoSided_of_addComm hcomm)
  have htop_bot : (⊤ : AddSubgroup A) = ⊥ := (hall n).symm.trans hn
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact ha (AddSubgroup.mem_bot.mp (htop_bot ▸ AddSubgroup.mem_top a))

end JacobsonRadicalAndNilpotency

end SkewLeftBrace

/-! ### 5. Concrete Order-$8$ Two-Sided Brace Witness (`ZMod8TwoSidedBrace`) -/

/-- Concrete carrier on `ZMod 8` equipped with standard modulo-$8$ addition and Jacobson radical
multiplication $a \cdot b = a + b + 2 a b$, forming a nontrivial two-sided skew brace of order $8$
and nilpotency index $3$ that is neither trivial nor almost trivial. -/
structure ZMod8TwoSidedBrace where
  /-- Wrap a residue in `ZMod 8` into `ZMod8TwoSidedBrace`. -/
  ofZMod ::
  /-- Underlying residue in `ZMod 8`. -/
  val : ZMod 8

namespace ZMod8TwoSidedBrace

/-- Extensionality for `ZMod8TwoSidedBrace`. -/
@[ext]
theorem ext {x y : ZMod8TwoSidedBrace} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Canonical bijection between `ZMod8TwoSidedBrace` and `ZMod 8`. -/
def equiv : ZMod8TwoSidedBrace ≃ ZMod 8 :=
  ⟨val, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional equality for `ZMod8TwoSidedBrace.equiv`. -/
theorem equiv_def : equiv = ⟨val, ofZMod, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `ZMod8TwoSidedBrace.equiv`. -/
@[simp, grind =]
theorem equiv_apply (x : ZMod8TwoSidedBrace) : equiv x = x.val := rfl

/-- Evaluation of the inverse of `ZMod8TwoSidedBrace.equiv`. -/
@[simp, grind =]
theorem equiv_symm_apply (z : ZMod 8) : equiv.symm z = ofZMod z := rfl

/-- Decidable equality on `ZMod8TwoSidedBrace` inherited from `ZMod 8`. -/
instance instDecidableEq : DecidableEq ZMod8TwoSidedBrace :=
  equiv.decidableEq

/-- Additive commutative group structure on `ZMod8TwoSidedBrace` given by addition in `ZMod 8`. -/
instance instAddCommGroup : AddCommGroup ZMod8TwoSidedBrace where
  zero := ofZMod 0
  add x y := ofZMod (x.val + y.val)
  neg x := ofZMod (-x.val)
  sub x y := ofZMod (x.val - y.val)
  nsmul n x := ofZMod (n • x.val)
  zsmul n x := ofZMod (n • x.val)
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  add_comm x y := ext (add_comm x.val y.val)

/-- Multiplicative group structure on `ZMod8TwoSidedBrace` with identity `ofZMod 0`, product
$x \cdot y = x + y + 2 x y$, and inverse $x^{-1} = -x + 2 x^2 - 4 x^3$. -/
instance instGroup : Group ZMod8TwoSidedBrace where
  one := ofZMod 0
  mul x y := ofZMod (x.val + y.val + 2 * x.val * y.val)
  inv x := ofZMod (-x.val + 2 * x.val ^ 2 - 4 * x.val ^ 3)
  mul_assoc x y z := ext <| by
    change (x.val + y.val + 2 * x.val * y.val) + z.val +
        2 * (x.val + y.val + 2 * x.val * y.val) * z.val =
      x.val + (y.val + z.val + 2 * y.val * z.val) +
        2 * x.val * (y.val + z.val + 2 * y.val * z.val)
    ring
  one_mul x := ext <| by
    change 0 + x.val + 2 * 0 * x.val = x.val
    ring
  mul_one x := ext <| by
    change x.val + 0 + 2 * x.val * 0 = x.val
    ring
  inv_mul_cancel x := ext <| by
    change (-x.val + 2 * x.val ^ 2 - 4 * x.val ^ 3) + x.val +
      2 * (-x.val + 2 * x.val ^ 2 - 4 * x.val ^ 3) * x.val = 0
    calc
      (-x.val + 2 * x.val ^ 2 - 4 * x.val ^ 3) + x.val +
          2 * (-x.val + 2 * x.val ^ 2 - 4 * x.val ^ 3) * x.val
        = -(8 : ZMod 8) * x.val ^ 4 := by ring
      _ = 0 := by
        have h8 : (8 : ZMod 8) = 0 := rfl
        rw [h8, neg_zero, zero_mul]

/-- Underlying residue of $0$ in `ZMod8TwoSidedBrace`. -/
@[simp, grind =]
theorem val_zero : (0 : ZMod8TwoSidedBrace).val = 0 := rfl

/-- Underlying residue of $1$ in `ZMod8TwoSidedBrace`. -/
@[grind =]
theorem val_one : (1 : ZMod8TwoSidedBrace).val = 0 := rfl

/-- Underlying residue of a sum in `ZMod8TwoSidedBrace`. -/
@[simp, grind =]
theorem val_add (x y : ZMod8TwoSidedBrace) : (x + y).val = x.val + y.val := rfl

/-- Underlying residue of an additive inverse in `ZMod8TwoSidedBrace`. -/
@[simp, grind =]
theorem val_neg (x : ZMod8TwoSidedBrace) : (-x).val = -x.val := rfl

/-- Underlying residue of a difference in `ZMod8TwoSidedBrace`. -/
@[simp, grind =]
theorem val_sub (x y : ZMod8TwoSidedBrace) : (x - y).val = x.val - y.val := rfl

/-- Underlying residue of a product in `ZMod8TwoSidedBrace`. -/
@[simp, grind =]
theorem val_mul (x y : ZMod8TwoSidedBrace) :
    (x * y).val = x.val + y.val + 2 * x.val * y.val := rfl

/-- Underlying residue of a multiplicative inverse in `ZMod8TwoSidedBrace`. -/
@[simp, grind =]
theorem val_inv (x : ZMod8TwoSidedBrace) :
    x⁻¹.val = -x.val + 2 * x.val ^ 2 - 4 * x.val ^ 3 := rfl

/-- Skew left brace instance on `ZMod8TwoSidedBrace`. -/
instance instSkewLeftBrace : SkewLeftBrace ZMod8TwoSidedBrace where
  mul_add a b c := ext <| by
    simp only [val_mul, val_add, val_sub]
    ring

/-- `ZMod8TwoSidedBrace` is a two-sided skew brace. -/
instance instIsTwoSided : SkewLeftBrace.IsTwoSided ZMod8TwoSidedBrace where
  add_mul a b c := ext <| by
    simp only [val_mul, val_add, val_sub]
    ring

/-- `Fintype` instance on `ZMod8TwoSidedBrace` of cardinality $8$. -/
instance instFintype : Fintype ZMod8TwoSidedBrace :=
  Fintype.ofEquiv (ZMod 8) equiv.symm

/-- `Finite` instance on `ZMod8TwoSidedBrace`. -/
instance instFinite : Finite ZMod8TwoSidedBrace :=
  Finite.of_equiv (ZMod 8) equiv.symm

/-- `ZMod8TwoSidedBrace` is nontrivial (`ofZMod 0 ≠ ofZMod 1`). -/
instance instNontrivial : Nontrivial ZMod8TwoSidedBrace :=
  ⟨⟨ofZMod 0, ofZMod 1, fun h ↦ by
    have hv : (0 : ZMod 8) = 1 := congrArg val h
    revert hv
    decide⟩⟩

/-- `ZMod8TwoSidedBrace` has cardinality $8$. -/
theorem natCard_eq : Nat.card ZMod8TwoSidedBrace = 8 := by
  rw [Nat.card_congr equiv, Nat.card_zmod]

/-- Formula for the star product in `ZMod8TwoSidedBrace`: $(x \ast y).\mathrm{val} = 2 x y$. -/
@[grind =]
theorem val_star (x y : ZMod8TwoSidedBrace) :
    (PaperLib.SkewLeftBrace.star x y).val = 2 * x.val * y.val := by
  rw [PaperLib.SkewLeftBrace.star_apply, val_sub, val_add, val_neg, val_mul]
  ring

/-- `ZMod8TwoSidedBrace` is not a trivial skew left brace (`1 * 1 = 4 ≠ 2 = 1 + 1`). -/
theorem not_isTrivial : ¬ SkewLeftBrace.IsTrivial ZMod8TwoSidedBrace := by
  intro h
  have hv : (ofZMod 1 * ofZMod 1).val = (ofZMod 1 + ofZMod 1).val :=
    congrArg val (h (ofZMod 1) (ofZMod 1))
  rw [val_mul, val_add] at hv
  revert hv
  decide

/-- `ZMod8TwoSidedBrace` is not an almost trivial skew left brace (`1 * 1 = 4 ≠ 2 = 1 + 1`). -/
theorem not_isAlmostTrivial : ¬ SkewLeftBrace.IsAlmostTrivial ZMod8TwoSidedBrace := by
  intro h
  have hv : (ofZMod 1 * ofZMod 1).val = (ofZMod 1 + ofZMod 1).val :=
    congrArg val (h (ofZMod 1) (ofZMod 1))
  rw [val_mul, val_add] at hv
  revert hv
  decide

/-- Witness of nilpotency index $3$ in `ZMod8TwoSidedBrace`: $(1 \ast 1) \ast 1 = 4 \ne 0$. -/
theorem star_star_one_ne_zero :
    PaperLib.SkewLeftBrace.star (PaperLib.SkewLeftBrace.star (ofZMod 1) (ofZMod 1))
      (ofZMod 1) ≠ 0 := by
  intro h
  have hv :
      (PaperLib.SkewLeftBrace.star (PaperLib.SkewLeftBrace.star (ofZMod 1) (ofZMod 1))
        (ofZMod 1)).val = (0 : ZMod8TwoSidedBrace).val :=
    congrArg val h
  rw [val_star, val_star, val_zero] at hv
  revert hv
  decide

end ZMod8TwoSidedBrace

namespace SkewLeftBrace

/-- **Separation witness (`IsTwoSided` vs. `IsTrivial` and `IsAlmostTrivial`)**: there exists a
nontrivial two-sided skew brace (`ZMod8TwoSidedBrace`, of order $8$ and nilpotency index $3$) that
is neither trivial nor almost trivial. -/
theorem exists_nontrivial_isTwoSided_not_isTrivial_not_isAlmostTrivial :
    ∃ (A : Type) (_ : SkewLeftBrace A),
      Nontrivial A ∧ IsTwoSided A ∧ ¬ IsTrivial A ∧ ¬ IsAlmostTrivial A :=
  ⟨ZMod8TwoSidedBrace, inferInstance, inferInstance, inferInstance,
    ZMod8TwoSidedBrace.not_isTrivial, ZMod8TwoSidedBrace.not_isAlmostTrivial⟩

end SkewLeftBrace
