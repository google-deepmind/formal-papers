module

public import PaperLib.Algebra.SkewBrace.JordanHolder
public import PaperLib.Algebra.SkewBrace.Opposite

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Atoms.Finite

/-!
# Almost Trivial Skew Braces, Square Ideals, Simple Braces, and Prime-Order Braces

This module extends the Koch--Truman opposite skew left brace `SkewLeftBrace.Opposite`
(`Opposite A` with reversed addition $x +_{\mathrm{op}} y = y + x$ and unchanged multiplication
$x \cdot y$) with the opposite star product, order isomorphisms of subbrace and ideal lattices,
almost trivial skew left braces, the universal trivial and almost-trivial commutator ideals $A^2$
and $(A^{\mathrm{op}})^2$, simple skew left braces, minimal ideals, the fixed-point subbrace
$\mathrm{Fix}(A)$, and the structure of prime-order skew left braces:

1. **Opposite cardinality, opposite star product, and lattice order isomorphisms**:
   `SkewLeftBrace.Opposite.natCard_eq`, the opposite star product
   $a \ast^{\mathrm{op}} b = -b + a \cdot b - a$ (`SkewLeftBrace.starOpp`) and setwise subgroup
   (`SkewLeftBrace.starOppSubgroup`), and order isomorphisms `SkewLeftBrace.Subbrace.equivOpposite`
   and `SkewLeftBrace.Ideal.equivOpposite` between subbraces and ideals of $A$ and `Opposite A`.
2. **Almost trivial skew left braces and commutator ideals**: almost trivial skew left braces
   (`SkewLeftBrace.IsAlmostTrivial`, $a \cdot b = b + a$), duality with `SkewLeftBrace.IsTrivial`
   via `SkewLeftBrace.Opposite`, and the universal trivial / almost-trivial quotient ideals
   $A^2 = A \ast A$ (`SkewLeftBrace.squareIdeal`) and $(A^{\mathrm{op}})^2 = A \ast^{\mathrm{op}} A$
   (`SkewLeftBrace.oppSquareIdeal`).
3. **Simple skew left braces, minimal ideals, $\mathrm{Fix}(A)$, and prime-order braces**: simple
   skew left braces (`SkewLeftBrace.IsSimple`), invariance under `SkewLeftBrace.Opposite` and
   isomorphisms, existence of minimal ideals in finite skew left braces, the fixed-point subbrace
   $\mathrm{Fix}(A)$ (`SkewLeftBrace.fixSubbrace`), $p$-divisibility of $|\mathrm{Fix}(A)|$ for
   finite $p$-group skew left braces, and the theorem that every skew left brace of prime order is
   abelian and simple (`SkewLeftBrace.isAbelian_of_prime_natCard`,
   `SkewLeftBrace.isSimple_of_prime_natCard`).

## Main declarations

- `SkewLeftBrace.Opposite.instSubsingleton`, `SkewLeftBrace.Opposite.natCard_eq`,
  `SkewLeftBrace.mul_sub_self_eq_add_lambdaFun_sub`, `SkewLeftBrace.starOpp`,
  `SkewLeftBrace.unop_star_opposite`, `SkewLeftBrace.starOppSubgroup`,
  `SkewLeftBraceHom.map_starOpp`, `SkewLeftBraceHom.map_starOppSubgroup`: opposite cardinality and
  opposite star product.
- `SkewLeftBrace.Subbrace.equivOpposite`, `SkewLeftBrace.Ideal.equivOpposite`: order isomorphisms
  of subbraces and ideals between $A$ and `Opposite A`.
- `SkewLeftBrace.IsAlmostTrivial`, `SkewLeftBrace.isAlmostTrivial_iff_isTrivial_opposite`,
  `SkewLeftBrace.isTrivial_iff_isAlmostTrivial_opposite`,
  `SkewLeftBrace.isAlmostTrivial_iff_starOpp_eq_zero`, `SkewLeftBrace.IsAbelian.isTrivial`,
  `SkewLeftBrace.IsAbelian.isAlmostTrivial`, `SkewLeftBrace.squareIdeal`,
  `SkewLeftBrace.isTrivial_quotient_iff_squareIdeal_le`, `SkewLeftBrace.oppSquareIdeal`,
  `SkewLeftBrace.isAlmostTrivial_quotient_iff_oppSquareIdeal_le`: almost trivial skew braces and
  commutator ideals $A^2$ and $(A^{\mathrm{op}})^2$.
- `SkewLeftBrace.IsSimple`, `SkewLeftBrace.isSimple_opposite_iff`, `SkewLeftBrace.isSimple_congr`,
  `SkewLeftBrace.Ideal.exists_isMinimal_le`, `SkewLeftBrace.Ideal.exists_isMinimal`,
  `SkewLeftBrace.Ideal.exists_isMinimal_lt_top`: simple skew braces and minimal ideals.
- `SkewLeftBrace.fixSubbrace`, `SkewLeftBrace.isTrivial_fixSubbrace`,
  `SkewLeftBrace.dvd_natCard_fixSubbrace_of_isPGroup`, `SkewLeftBrace.isAbelian_of_prime_natCard`,
  `SkewLeftBrace.isSimple_of_prime_natCard`,
  `SkewLeftBrace.exists_nontrivial_isAlmostTrivial_not_isTrivial`: fixed-point subbrace,
  prime-order skew braces, and `[Nontrivial]` separation witness.

## References

* Marco Damele, Vicent Pérez Calabuig, *On a Cauchy theorem for finite skew braces*,
  arXiv:2602.22080 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace SkewLeftBrace

open PaperLib
open PaperLib.SkewLeftBrace

/-! ### 1. Additional `Opposite` Instances and Opposite Star Product -/

namespace Opposite

section CarrierExtra

variable {A : Type*}

/-- If $A$ is a subsingleton, then `Opposite A` is a subsingleton. -/
instance instSubsingleton [Subsingleton A] : Subsingleton (Opposite A) :=
  (equiv A).injective.subsingleton

variable (A) in
/-- `Opposite A` has the same `Nat.card` as $A$. -/
theorem natCard_eq : Nat.card (Opposite A) = Nat.card A :=
  Nat.card_congr (equiv A)

end CarrierExtra

end Opposite

section OppositeStar

variable {A : Type*} [SkewLeftBrace A]

/-- Conjugation formula relating the opposite $\lambda$-action to `lambdaFun`:
$a \cdot b - a = a + \lambda_a(b) - a$. -/
theorem mul_sub_self_eq_add_lambdaFun_sub (a b : A) :
    a * b - a = a + lambdaFun a b - a :=
  congrArg (· - a) (mul_eq_add_lambdaFun a b)

/-- The **opposite star product** $a \ast^{\mathrm{op}} b = -b + a \cdot b - a$ on a skew left
brace $A$, equal to the star product computed in `Opposite A`. -/
def starOpp (a b : A) : A := -b + a * b - a

/-- Definitional equality for `SkewLeftBrace.starOpp`. -/
theorem starOpp_def (a b : A) : starOpp a b = -b + a * b - a := rfl

/-- Evaluation of `SkewLeftBrace.starOpp`. -/
@[simp, grind =]
theorem starOpp_apply (a b : A) : starOpp a b = -b + a * b - a := rfl

/-- The star product in `Opposite A` coincides with `SkewLeftBrace.starOpp`. -/
theorem unop_star_opposite (a b : A) :
    (star (Opposite.op a) (Opposite.op b)).unop = starOpp a b := by
  rw [star_eq_lambdaFun_sub, Opposite.unop_sub, Opposite.lambdaFun_eq, Opposite.unop_op,
    Opposite.unop_op, starOpp_apply]
  simp only [sub_eq_add_neg, add_assoc]

/-- The **opposite star subgroup**
$X \ast^{\mathrm{op}} Y = \langle x \ast^{\mathrm{op}} y \mid x \in X,\, y \in Y \rangle_+$
generated in $(A, +)$ by all opposite star products of elements of $X$ and $Y$. -/
def starOppSubgroup (X Y : Set A) : AddSubgroup A :=
  AddSubgroup.closure (Set.image2 starOpp X Y)

/-- Definitional equality for `SkewLeftBrace.starOppSubgroup`. -/
theorem starOppSubgroup_def (X Y : Set A) :
    starOppSubgroup X Y = AddSubgroup.closure (Set.image2 starOpp X Y) := rfl

/-- Every generator $x \ast^{\mathrm{op}} y$ with $x \in X$ and $y \in Y$ belongs to
`starOppSubgroup X Y`. -/
theorem starOpp_mem_starOppSubgroup {X Y : Set A} {x y : A} (hx : x ∈ X) (hy : y ∈ Y) :
    starOpp x y ∈ starOppSubgroup X Y :=
  AddSubgroup.subset_closure ⟨x, hx, y, hy, rfl⟩

/-- `starOppSubgroup X Y` is contained in an additive subgroup $H$ if and only if
$x \ast^{\mathrm{op}} y \in H$ for all $x \in X$ and $y \in Y$. -/
@[simp, grind =]
theorem starOppSubgroup_le_iff {X Y : Set A} {H : AddSubgroup A} :
    starOppSubgroup X Y ≤ H ↔ ∀ x ∈ X, ∀ y ∈ Y, starOpp x y ∈ H := by
  rw [starOppSubgroup_def, AddSubgroup.closure_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, heq⟩ ↦ heq ▸ h x hx y hy⟩

/-- `SkewLeftBrace.starOppSubgroup` is monotone in both subset arguments. -/
theorem starOppSubgroup_mono {X₁ X₂ Y₁ Y₂ : Set A} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    starOppSubgroup X₁ Y₁ ≤ starOppSubgroup X₂ Y₂ :=
  starOppSubgroup_le_iff.mpr fun _ hx _ hy ↦ starOpp_mem_starOppSubgroup (hX hx) (hY hy)

end OppositeStar

section OppositeStarHom

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Every skew left brace homomorphism preserves `SkewLeftBrace.starOpp`:
$f(a \ast^{\mathrm{op}} b) = f(a) \ast^{\mathrm{op}} f(b)$. -/
@[grind =]
theorem _root_.SkewLeftBraceHom.map_starOpp (f : SkewLeftBraceHom A B) (a b : A) :
    f (starOpp a b) = starOpp (f a) (f b) := by
  rw [starOpp_apply, starOpp_apply, f.map_sub, f.map_add, f.map_neg, f.map_mul]

/-- Every skew left brace homomorphism transports setwise opposite star subgroups:
$f(X \ast^{\mathrm{op}} Y) = f(X) \ast^{\mathrm{op}} f(Y)$. -/
theorem _root_.SkewLeftBraceHom.map_starOppSubgroup (f : SkewLeftBraceHom A B) (X Y : Set A) :
    (starOppSubgroup X Y).map f.toAddMonoidHom = starOppSubgroup (f '' X) (f '' Y) := by
  rw [starOppSubgroup_def, starOppSubgroup_def, AddMonoidHom.map_closure, Set.image_image2]
  congr 1
  ext b
  simp only [Set.mem_image2, _root_.SkewLeftBraceHom.map_starOpp, f.toAddMonoidHom_apply]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, f y, ⟨y, hy, rfl⟩, h⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x, hx, y, hy, h⟩⟩

end OppositeStarHom

/-! ### 2. Subbrace and Ideal Order Isomorphisms Between $A$ and `Opposite A` -/

section LatticeIsomorphisms

variable {A : Type*} [SkewLeftBrace A]

/-- Order isomorphism between the subbrace lattices of $A$ and `Opposite A`. -/
def Subbrace.equivOpposite : Subbrace A ≃o Subbrace (Opposite A) where
  toFun S :=
    { carrier := {x : Opposite A | x.unop ∈ S}
      zero_mem' := S.zero_mem'
      add_mem' := fun hx hy ↦ S.add_mem' hy hx
      neg_mem' := fun hx ↦ S.neg_mem' hx
      mul_mem' := fun hx hy ↦ S.mul_mem' hx hy
      inv_mem' := fun hx ↦ S.inv_mem' hx }
  invFun T :=
    { carrier := {a : A | Opposite.op a ∈ T}
      zero_mem' := T.zero_mem'
      add_mem' := fun ha hb ↦ T.add_mem' hb ha
      neg_mem' := fun ha ↦ T.neg_mem' ha
      mul_mem' := fun ha hb ↦ T.mul_mem' ha hb
      inv_mem' := fun ha ↦ T.inv_mem' ha }
  left_inv _ := Subbrace.ext fun _ ↦ Iff.rfl
  right_inv _ := Subbrace.ext fun x ↦ by cases x; exact Iff.rfl
  map_rel_iff' := ⟨fun h a ha ↦ @h (Opposite.op a) ha, fun h _ hx ↦ h hx⟩

/-- Membership in `Subbrace.equivOpposite S` corresponds to membership in $S$. -/
@[simp, grind =]
theorem Subbrace.mem_equivOpposite_iff {S : Subbrace A} {a : A} :
    Opposite.op a ∈ Subbrace.equivOpposite S ↔ a ∈ S :=
  Iff.rfl

/-- Membership in `Subbrace.equivOpposite.symm T` corresponds to membership in $T$. -/
@[simp, grind =]
theorem Subbrace.mem_equivOpposite_symm_iff {T : Subbrace (Opposite A)} {a : A} :
    a ∈ Subbrace.equivOpposite.symm T ↔ Opposite.op a ∈ T :=
  Iff.rfl

/-- `Subbrace.equivOpposite S` agrees carrierwise with `Opposite.subbraceEquiv S`. -/
theorem Subbrace.equivOpposite_eq_subbraceEquiv (S : Subbrace A) :
    Subbrace.equivOpposite S = Opposite.subbraceEquiv S := by
  ext x
  rw [Opposite.mem_subbraceEquiv]
  cases x
  exact Iff.rfl

/-- Order isomorphism between the ideal lattices of $A$ and `Opposite A`: a subset of $A$ is an
ideal of $A$ if and only if it is an ideal of `Opposite A`. -/
def Ideal.equivOpposite : Ideal A ≃o Ideal (Opposite A) where
  toFun I := Ideal.ofSubbrace (Subbrace.equivOpposite I.toSubbrace) <| by
    rw [Subbrace.equivOpposite_eq_subbraceEquiv, Opposite.isIdeal_subbraceEquiv_iff]
    exact I.isIdeal_toSubbrace
  invFun J := Ideal.ofSubbrace (Subbrace.equivOpposite.symm J.toSubbrace) <| by
    rw [← Opposite.isIdeal_subbraceEquiv_iff, ← Subbrace.equivOpposite_eq_subbraceEquiv,
      Subbrace.equivOpposite.apply_symm_apply]
    exact J.isIdeal_toSubbrace
  left_inv _ := Ideal.ext fun _ ↦ Iff.rfl
  right_inv _ := Ideal.ext fun x ↦ by cases x; exact Iff.rfl
  map_rel_iff' := ⟨fun h a ha ↦ @h (Opposite.op a) ha, fun h _ hx ↦ h hx⟩

/-- Membership in `Ideal.equivOpposite I` corresponds to membership in $I$. -/
@[simp, grind =]
theorem Ideal.mem_equivOpposite_iff {I : Ideal A} {a : A} :
    Opposite.op a ∈ Ideal.equivOpposite I ↔ a ∈ I :=
  Iff.rfl

/-- Membership in `Ideal.equivOpposite.symm J` corresponds to membership in $J$. -/
@[simp, grind =]
theorem Ideal.mem_equivOpposite_symm_iff {J : Ideal (Opposite A)} {a : A} :
    a ∈ Ideal.equivOpposite.symm J ↔ Opposite.op a ∈ J :=
  Iff.rfl

end LatticeIsomorphisms

/-! ### 3. Almost Trivial Skew Left Braces -/

section AlmostTrivial

variable {A : Type*} [SkewLeftBrace A]

variable (A) in
/-- A skew left brace $A$ is **almost trivial** (`SkewLeftBrace.IsAlmostTrivial A`) if
$a \cdot b = b + a$ for all $a, b \in A$. -/
def IsAlmostTrivial : Prop := ∀ a b : A, a * b = b + a

variable (A) in
/-- Definitional equality for `SkewLeftBrace.IsAlmostTrivial`. -/
theorem isAlmostTrivial_def : IsAlmostTrivial A = (∀ a b : A, a * b = b + a) := rfl

/-- Logical characterization of `SkewLeftBrace.IsAlmostTrivial`. -/
@[simp, grind =]
theorem isAlmostTrivial_iff : IsAlmostTrivial A ↔ ∀ a b : A, a * b = b + a := Iff.rfl

/-- A skew left brace $A$ is almost trivial if and only if its opposite skew left brace
`Opposite A` is trivial. -/
theorem isAlmostTrivial_iff_isTrivial_opposite :
    IsAlmostTrivial A ↔ IsTrivial (Opposite A) := by
  rw [isAlmostTrivial_iff, isTrivial_iff]
  exact ⟨fun h x y ↦ Opposite.ext (h x.unop y.unop),
    fun h a b ↦ congrArg Opposite.unop (h (Opposite.op a) (Opposite.op b))⟩

/-- A skew left brace $A$ is trivial if and only if its opposite skew left brace `Opposite A` is
almost trivial. -/
theorem isTrivial_iff_isAlmostTrivial_opposite :
    IsTrivial A ↔ IsAlmostTrivial (Opposite A) := by
  rw [isTrivial_iff, isAlmostTrivial_iff]
  exact ⟨fun h x y ↦ Opposite.ext (h x.unop y.unop),
    fun h a b ↦ congrArg Opposite.unop (h (Opposite.op a) (Opposite.op b))⟩

/-- A skew left brace $A$ is almost trivial if and only if $a \ast^{\mathrm{op}} b = 0$ for all
$a, b \in A$. -/
theorem isAlmostTrivial_iff_starOpp_eq_zero :
    IsAlmostTrivial A ↔ ∀ a b : A, starOpp a b = 0 := by
  rw [isAlmostTrivial_iff_isTrivial_opposite, isTrivial_iff_star_eq_zero]
  refine ⟨fun h a b ↦ ?_, fun h x y ↦ ?_⟩
  · rw [← unop_star_opposite, h]
    rfl
  · obtain ⟨a⟩ := x
    obtain ⟨b⟩ := y
    exact Opposite.ext ((unop_star_opposite a b).trans (h a b))

/-- Every abelian skew left brace is trivial. -/
theorem IsAbelian.isTrivial (h : IsAbelian A) : IsTrivial A := by
  intro a b
  exact (mem_center_iff_eq.mp (h ▸ Ideal.mem_top a) b).1

/-- Every abelian skew left brace is almost trivial. -/
theorem IsAbelian.isAlmostTrivial (h : IsAbelian A) : IsAlmostTrivial A := by
  intro a b
  have hc := mem_center_iff_eq.mp (h ▸ Ideal.mem_top a) b
  exact hc.1.trans hc.2.1

/-- Every subbrace of an almost trivial skew left brace is almost trivial. -/
theorem IsAlmostTrivial.subbrace (hA : IsAlmostTrivial A) (S : Subbrace A) : IsAlmostTrivial S :=
  fun x y ↦ Subtype.ext (hA x.val y.val)

/-- Every subbrace of a trivial skew left brace is trivial. -/
theorem IsTrivial.subbrace (hA : IsTrivial A) (S : Subbrace A) : IsTrivial S :=
  fun x y ↦ Subtype.ext (hA x.val y.val)

end AlmostTrivial

section AlmostTrivialSurjective

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Surjective skew left brace homomorphisms preserve `IsAlmostTrivial`. -/
theorem IsAlmostTrivial.of_surjective (hA : IsAlmostTrivial A) (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsAlmostTrivial B := by
  intro x y
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  rw [← f.map_mul, ← f.map_add, hA a b]

/-- Surjective skew left brace homomorphisms preserve `IsTrivial`. -/
theorem IsTrivial.of_surjective (hA : IsTrivial A) (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsTrivial B := by
  intro x y
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  rw [← f.map_mul, ← f.map_add, hA a b]

end AlmostTrivialSurjective

/-! ### 4. Commutator Ideals $A^2$ and $(A^{\mathrm{op}})^2$ -/

section CommutatorIdeals

variable {A : Type*} [SkewLeftBrace A]

variable (A) in
/-- The **square ideal** $A^2 = A^{(2)} = A \ast A$ (`SkewLeftBrace.squareIdeal A`) of a skew left
brace $A$, defined as `rightPower A 1`. -/
def squareIdeal : Ideal A := rightPower A 1

variable (A) in
/-- Definitional equality for `SkewLeftBrace.squareIdeal`. -/
theorem squareIdeal_def : squareIdeal A = rightPower A 1 := rfl

/-- Underlying additive subgroup of `squareIdeal A`: $(A^2)_+ = A \ast A$. -/
theorem toAddSubgroup_squareIdeal :
    (squareIdeal A).toAddSubgroup = starSubgroup (Set.univ : Set A) Set.univ :=
  rfl

/-- Every star product $a \ast b$ lies in `squareIdeal A`. -/
theorem star_mem_squareIdeal (a b : A) : star a b ∈ squareIdeal A := by
  rw [← Ideal.mem_toAddSubgroup, toAddSubgroup_squareIdeal]
  exact star_mem_starSubgroup (Set.mem_univ a) (Set.mem_univ b)

/-- A skew left brace $A$ is trivial if and only if $A^2 = \bot$. -/
theorem isTrivial_iff_squareIdeal_eq_bot : IsTrivial A ↔ squareIdeal A = ⊥ := by
  rw [isTrivial_iff_starSubgroup_univ_eq_bot, ← Ideal.toAddSubgroup_inj, toAddSubgroup_squareIdeal,
    Ideal.toAddSubgroup_bot]

/-- Universal property of `squareIdeal A`: for any ideal $I$ of $A$, the quotient skew left brace
$A / I$ is trivial if and only if $A^2 \le I$. -/
theorem isTrivial_quotient_iff_squareIdeal_le {I : Ideal A} :
    IsTrivial (A ⧸ I.toAddSubgroup) ↔ squareIdeal A ≤ I := by
  rw [isTrivial_iff_star_eq_zero]
  change (∀ x y : A ⧸ I.toAddSubgroup, star x y = 0) ↔
    (squareIdeal A).toAddSubgroup ≤ I.toAddSubgroup
  rw [toAddSubgroup_squareIdeal, starSubgroup_le_iff]
  constructor
  · intro h a _ b _
    rw [Ideal.mem_toAddSubgroup, ← Ideal.Quotient.mk_eq_zero_iff, (Ideal.Quotient.mk I).map_star]
    exact h _ _
  · intro h x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective I x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective I y
    rw [← (Ideal.Quotient.mk I).map_star, Ideal.Quotient.mk_eq_zero_iff]
    exact h a (Set.mem_univ a) b (Set.mem_univ b)

variable (A) in
/-- The **opposite square ideal** $(A^{\mathrm{op}})^2$ (`SkewLeftBrace.oppSquareIdeal A`),
defined as the ideal of $A$ corresponding under `Ideal.equivOpposite` to the square ideal of
`Opposite A`. -/
def oppSquareIdeal : Ideal A :=
  Ideal.equivOpposite.symm (rightPower (Opposite A) 1)

variable (A) in
/-- Definitional equality for `SkewLeftBrace.oppSquareIdeal`. -/
theorem oppSquareIdeal_def :
    oppSquareIdeal A = Ideal.equivOpposite.symm (rightPower (Opposite A) 1) := rfl

/-- Underlying additive subgroup of `oppSquareIdeal A`:
$((A^{\mathrm{op}})^2)_+ = A \ast^{\mathrm{op}} A$. -/
theorem toAddSubgroup_oppSquareIdeal :
    (oppSquareIdeal A).toAddSubgroup = starOppSubgroup (Set.univ : Set A) Set.univ := by
  refine le_antisymm ?_ ?_
  · intro a ha
    let H := starOppSubgroup (Set.univ : Set A) Set.univ
    let Hopp : AddSubgroup (Opposite A) :=
      { carrier := {z : Opposite A | z.unop ∈ H}
        zero_mem' := H.zero_mem
        add_mem' := fun hu hv ↦ H.add_mem hv hu
        neg_mem' := fun hu ↦ H.neg_mem hu }
    have hle : (squareIdeal (Opposite A)).toAddSubgroup ≤ Hopp := by
      rw [toAddSubgroup_squareIdeal, starSubgroup_le_iff]
      intro u _ v _
      obtain ⟨x⟩ := u
      obtain ⟨y⟩ := v
      change (star (Opposite.op x) (Opposite.op y)).unop ∈ H
      rw [unop_star_opposite]
      exact starOpp_mem_starOppSubgroup (Set.mem_univ x) (Set.mem_univ y)
    exact hle (Ideal.mem_equivOpposite_symm_iff.mp ha)
  · rw [starOppSubgroup_le_iff]
    intro a _ b _
    rw [Ideal.mem_toAddSubgroup, oppSquareIdeal_def, Ideal.mem_equivOpposite_symm_iff]
    have hmem : star (Opposite.op a) (Opposite.op b) ∈ squareIdeal (Opposite A) :=
      star_mem_squareIdeal _ _
    rwa [show star (Opposite.op a) (Opposite.op b) = Opposite.op (starOpp a b) from
      Opposite.ext (unop_star_opposite a b)] at hmem

/-- Every opposite star product $a \ast^{\mathrm{op}} b$ lies in `oppSquareIdeal A`. -/
theorem starOpp_mem_oppSquareIdeal (a b : A) : starOpp a b ∈ oppSquareIdeal A := by
  rw [← Ideal.mem_toAddSubgroup, toAddSubgroup_oppSquareIdeal]
  exact starOpp_mem_starOppSubgroup (Set.mem_univ a) (Set.mem_univ b)

/-- A skew left brace $A$ is almost trivial if and only if $(A^{\mathrm{op}})^2 = \bot$. -/
theorem isAlmostTrivial_iff_oppSquareIdeal_eq_bot :
    IsAlmostTrivial A ↔ oppSquareIdeal A = ⊥ := by
  rw [isAlmostTrivial_iff_isTrivial_opposite, isTrivial_iff_squareIdeal_eq_bot, oppSquareIdeal_def,
    squareIdeal_def, ← Ideal.equivOpposite.symm.injective.eq_iff, Ideal.equivOpposite.symm.map_bot]

/-- Universal property of `oppSquareIdeal A`: for any ideal $I$ of $A$, the quotient skew left brace
$A / I$ is almost trivial if and only if $(A^{\mathrm{op}})^2 \le I$. -/
theorem isAlmostTrivial_quotient_iff_oppSquareIdeal_le {I : Ideal A} :
    IsAlmostTrivial (A ⧸ I.toAddSubgroup) ↔ oppSquareIdeal A ≤ I := by
  rw [isAlmostTrivial_iff_starOpp_eq_zero]
  change (∀ x y : A ⧸ I.toAddSubgroup, starOpp x y = 0) ↔
    (oppSquareIdeal A).toAddSubgroup ≤ I.toAddSubgroup
  rw [toAddSubgroup_oppSquareIdeal, starOppSubgroup_le_iff]
  constructor
  · intro h a _ b _
    rw [Ideal.mem_toAddSubgroup, ← Ideal.Quotient.mk_eq_zero_iff,
      _root_.SkewLeftBraceHom.map_starOpp (Ideal.Quotient.mk I)]
    exact h _ _
  · intro h x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective I x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective I y
    rw [← _root_.SkewLeftBraceHom.map_starOpp (Ideal.Quotient.mk I), Ideal.Quotient.mk_eq_zero_iff]
    exact h a (Set.mem_univ a) b (Set.mem_univ b)

end CommutatorIdeals

/-! ### 5. Simple Skew Left Braces and Minimal Ideals -/

section SimpleAndMinimal

variable {A : Type*} [SkewLeftBrace A]

variable (A) in
/-- A skew left brace $A$ is **simple** (`SkewLeftBrace.IsSimple A`) if it is nontrivial and its
only ideals are $\bot$ and $\top$. -/
def IsSimple : Prop := Nontrivial A ∧ ∀ I : Ideal A, I = ⊥ ∨ I = ⊤

variable (A) in
/-- Definitional equality for `SkewLeftBrace.IsSimple`. -/
theorem isSimple_def : IsSimple A = (Nontrivial A ∧ ∀ I : Ideal A, I = ⊥ ∨ I = ⊤) := rfl

/-- Logical characterization of `SkewLeftBrace.IsSimple`. -/
@[simp, grind =]
theorem isSimple_iff : IsSimple A ↔ Nontrivial A ∧ ∀ I : Ideal A, I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Every simple skew left brace is nontrivial. -/
theorem IsSimple.nontrivial (h : IsSimple A) : Nontrivial A := h.1

/-- In a simple skew left brace $A$, every ideal equals $\bot$ or $\top$. -/
theorem IsSimple.eq_bot_or_eq_top (h : IsSimple A) (I : Ideal A) : I = ⊥ ∨ I = ⊤ := h.2 I

/-- `Opposite A` is simple if and only if $A$ is simple. -/
theorem isSimple_opposite_iff : IsSimple (Opposite A) ↔ IsSimple A := by
  have hnt : Nontrivial (Opposite A) ↔ Nontrivial A :=
    ⟨fun _ ↦ (Opposite.equiv A).injective.nontrivial, fun _ ↦ inferInstance⟩
  rw [isSimple_iff, isSimple_iff, hnt]
  refine and_congr_right fun _ ↦ ⟨fun h I ↦ ?_, fun h J ↦ ?_⟩
  · rcases h (Ideal.equivOpposite I) with hbot | htop
    · rw [← Ideal.equivOpposite.map_bot, Ideal.equivOpposite.injective.eq_iff] at hbot
      exact Or.inl hbot
    · rw [← Ideal.equivOpposite.map_top, Ideal.equivOpposite.injective.eq_iff] at htop
      exact Or.inr htop
  · rcases h (Ideal.equivOpposite.symm J) with hbot | htop
    · rw [← Ideal.equivOpposite.symm.map_bot, Ideal.equivOpposite.symm.injective.eq_iff] at hbot
      exact Or.inl hbot
    · rw [← Ideal.equivOpposite.symm.map_top, Ideal.equivOpposite.symm.injective.eq_iff] at htop
      exact Or.inr htop

/-- In a finite skew left brace $A$, every nonzero ideal $I \ne \bot$ contains a minimal ideal
$M \le I$. -/
theorem Ideal.exists_isMinimal_le [Finite A] {I : Ideal A} (hI : I ≠ ⊥) :
    ∃ M : Ideal A, SkewLeftBrace.Ideal.IsMinimal M ∧ M ≤ I := by
  obtain ⟨M, hAtom, hMI⟩ := (eq_bot_or_exists_atom_le I).resolve_left hI
  exact ⟨M, Ideal.isAtom_iff_isMinimal.mp hAtom, hMI⟩

/-- Every finite nontrivial skew left brace possesses at least one minimal ideal. -/
theorem Ideal.exists_isMinimal [Finite A] [Nontrivial A] :
    ∃ M : Ideal A, SkewLeftBrace.Ideal.IsMinimal M := by
  have htop_ne_bot : (⊤ : Ideal A) ≠ ⊥ := by
    intro hEq
    obtain ⟨a, b, hab⟩ := exists_pair_ne A
    have ha : a = 0 := Ideal.mem_bot.mp (hEq ▸ Ideal.mem_top a)
    have hb : b = 0 := Ideal.mem_bot.mp (hEq ▸ Ideal.mem_top b)
    exact hab (ha.trans hb.symm)
  obtain ⟨M, hM, _⟩ := Ideal.exists_isMinimal_le htop_ne_bot
  exact ⟨M, hM⟩

/-- Every finite nontrivial non-simple skew left brace possesses a proper minimal ideal
$M < \top$. -/
theorem Ideal.exists_isMinimal_lt_top [Finite A] [hnt : Nontrivial A] (hns : ¬ IsSimple A) :
    ∃ M : Ideal A, SkewLeftBrace.Ideal.IsMinimal M ∧ M < ⊤ := by
  have hnot_all : ¬ ∀ I : Ideal A, I = ⊥ ∨ I = ⊤ := fun hall ↦ hns ⟨hnt, hall⟩
  push Not at hnot_all
  obtain ⟨I, hI_bot, hI_top⟩ := hnot_all
  obtain ⟨M, hM, hMI⟩ := Ideal.exists_isMinimal_le hI_bot
  exact ⟨M, hM, lt_of_le_of_lt hMI (lt_top_iff_ne_top.mpr hI_top)⟩

end SimpleAndMinimal

section SimpleCongr

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

private lemma isSimple_of_equiv (hA : IsSimple A) (e : SkewLeftBraceEquiv A B) : IsSimple B := by
  let _ : Nontrivial A := hA.nontrivial
  refine ⟨e.injective.nontrivial, fun J ↦ ?_⟩
  rcases hA.eq_bot_or_eq_top (J.comap e.toSkewLeftBraceHom) with hbot | htop
  · left
    ext b
    rw [Ideal.mem_bot]
    refine ⟨fun hb ↦ ?_, fun hb ↦ hb ▸ J.zero_mem'⟩
    have hmem : e.symm b ∈ J.comap e.toSkewLeftBraceHom := by
      rw [Ideal.mem_comap, SkewLeftBraceEquiv.toSkewLeftBraceHom_apply, e.apply_symm_apply]
      exact hb
    have hzero : e.symm b = 0 := Ideal.mem_bot.mp (hbot ▸ hmem)
    rw [← e.apply_symm_apply b, hzero, e.map_zero]
  · right
    ext b
    refine ⟨fun _ ↦ Ideal.mem_top b, fun _ ↦ ?_⟩
    have hmem : e.symm b ∈ J.comap e.toSkewLeftBraceHom := htop ▸ Ideal.mem_top (e.symm b)
    rw [Ideal.mem_comap, SkewLeftBraceEquiv.toSkewLeftBraceHom_apply, e.apply_symm_apply] at hmem
    exact hmem

/-- Skew left brace isomorphisms preserve simplicity. -/
theorem isSimple_congr (e : SkewLeftBraceEquiv A B) : IsSimple A ↔ IsSimple B :=
  ⟨fun h ↦ isSimple_of_equiv h e, fun h ↦ isSimple_of_equiv h e.symm⟩

end SimpleCongr

/-! ### 6. Fixed-Point Subbrace $\mathrm{Fix}(A)$ and Prime-Order Skew Left Braces -/

section FixAndPrimeOrder

variable {A : Type*} [SkewLeftBrace A]

variable (A) in
/-- The **fixed-point subbrace**
$\mathrm{Fix}(A) = \{b \in A \mid \forall a \in A,\; \lambda_a(b) = b\}$ of elements fixed by all
$\lambda_a$ ($a \in A$). -/
def fixSubbrace : Subbrace A :=
  Subbrace.ofLambdaInvariant
    { carrier := {b : A | ∀ a : A, lambdaFun a b = b}
      zero_mem' := fun a ↦ lambdaFun_zero_right a
      add_mem' := fun {x y} hx hy a ↦ by rw [lambdaFun_add, hx a, hy a]
      neg_mem' := fun {x} hx a ↦ by rw [lambdaFun_neg, hx a] }
    (fun a x hx c ↦ by rw [hx a]; exact hx c)

variable (A) in
/-- Definitional equality for `SkewLeftBrace.fixSubbrace`. -/
theorem fixSubbrace_def :
    fixSubbrace A =
      Subbrace.ofLambdaInvariant
        { carrier := {b : A | ∀ a : A, lambdaFun a b = b}
          zero_mem' := fun a ↦ lambdaFun_zero_right a
          add_mem' := fun {x y} hx hy a ↦ by rw [lambdaFun_add, hx a, hy a]
          neg_mem' := fun {x} hx a ↦ by rw [lambdaFun_neg, hx a] }
        (fun a x hx c ↦ by rw [hx a]; exact hx c) := rfl

/-- Membership characterization of `SkewLeftBrace.fixSubbrace`. -/
@[simp, grind =]
theorem mem_fixSubbrace_iff {b : A} :
    b ∈ fixSubbrace A ↔ ∀ a : A, lambdaFun a b = b :=
  Iff.rfl

/-- The fixed-point subbrace $\mathrm{Fix}(A)$ is a trivial skew left brace. -/
theorem isTrivial_fixSubbrace : IsTrivial (fixSubbrace A) := by
  intro x y
  apply Subtype.ext
  change x.val * y.val = x.val + y.val
  rw [mul_eq_add_lambdaFun, y.property x.val]

private structure LambdaAct (B : Type*) where
  val : B

private instance instMulActionLambdaAct : MulAction A (LambdaAct A) where
  smul a x := ⟨lambdaFun a x.val⟩
  one_smul x := congrArg LambdaAct.mk (lambdaFun_one x.val)
  mul_smul a b x := congrArg LambdaAct.mk (lambdaFun_mul a b x.val)

/-- If $(A, \cdot)$ is a finite $p$-group and $p \mid |A|$, then $p \mid |\mathrm{Fix}(A)|$. -/
theorem dvd_natCard_fixSubbrace_of_isPGroup [Finite A] {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p A) (hdvd : p ∣ Nat.card A) :
    p ∣ Nat.card (fixSubbrace A) := by
  let eAct : LambdaAct A ≃ A := ⟨LambdaAct.val, LambdaAct.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Finite (LambdaAct A) := Finite.of_equiv A eAct.symm
  let eFix : MulAction.fixedPoints A (LambdaAct A) ≃ fixSubbrace A :=
    { toFun := fun x ↦ ⟨x.val.val, fun a ↦ congrArg LambdaAct.val (x.property a)⟩
      invFun := fun y ↦ ⟨⟨y.val⟩, fun a ↦ congrArg LambdaAct.mk (y.property a)⟩
      left_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hdvdAct : p ∣ Nat.card (LambdaAct A) := by rwa [Nat.card_congr eAct]
  have hmod := hp.card_modEq_card_fixedPoints (LambdaAct A)
  rw [Nat.card_congr eFix] at hmod
  exact Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans hdvdAct.modEq_zero_nat)

/-- Every skew left brace of prime cardinality is abelian. -/
theorem isAbelian_of_prime_natCard (hp : (Nat.card A).Prime) : IsAbelian A := by
  let _ : Finite A := Nat.finite_of_card_ne_zero hp.ne_zero
  let _ : Fact (Nat.card A).Prime := ⟨hp⟩
  have hpG : IsPGroup (Nat.card A) A :=
    IsPGroup.of_card (n := 1) (pow_one (Nat.card A)).symm
  have hdvd : Nat.card A ∣ Nat.card (fixSubbrace A) :=
    dvd_natCard_fixSubbrace_of_isPGroup hpG dvd_rfl
  have hpos : 0 < Nat.card (fixSubbrace A) :=
    Finite.card_pos_iff.mpr ⟨⟨0, (fixSubbrace A).zero_mem'⟩⟩
  have hcard_eq : Nat.card (fixSubbrace A).toSubgroup = Nat.card A :=
    le_antisymm (Subgroup.card_le_card_group (fixSubbrace A).toSubgroup)
      (Nat.le_of_dvd hpos hdvd)
  have hfix_top : (fixSubbrace A).toSubgroup = ⊤ :=
    Subgroup.eq_top_of_card_eq (fixSubbrace A).toSubgroup hcard_eq
  have hcard_mul : Nat.card (Multiplicative A) = Nat.card A :=
    Nat.card_congr Multiplicative.toAdd
  have hcyc : IsCyclic (Multiplicative A) := isCyclic_of_prime_card hcard_mul
  have hcomm := hcyc.isMulCommutative
  rw [isAbelian_iff_socle_eq_top, eq_top_iff]
  intro a _
  refine mem_socle_iff.mpr ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · have hb : b ∈ fixSubbrace A :=
      Subbrace.mem_toSubgroup (fixSubbrace A) |>.mp (hfix_top ▸ Subgroup.mem_top b)
    exact (mem_fixSubbrace_iff.mp hb) a
  · exact Multiplicative.ofAdd.injective
      (hcomm.is_comm.comm (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))

/-- Every skew left brace of prime cardinality is simple. -/
theorem isSimple_of_prime_natCard (hp : (Nat.card A).Prime) : IsSimple A := by
  let _ : Finite A := Nat.finite_of_card_ne_zero hp.ne_zero
  refine ⟨Finite.one_lt_card_iff_nontrivial.mp hp.one_lt, fun I ↦ ?_⟩
  have hdvd : Nat.card I.toSubgroup ∣ Nat.card A :=
    Subgroup.card_subgroup_dvd_card I.toSubgroup
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hself
  · left
    apply Ideal.toSubbrace_injective
    apply Subbrace.toSubgroup_injective
    rw [Ideal.toSubbrace_bot, Subbrace.toSubgroup_bot]
    exact (Subgroup.eq_bot_iff_card I.toSubgroup).mpr h1
  · right
    apply Ideal.toSubbrace_injective
    apply Subbrace.toSubgroup_injective
    rw [Ideal.toSubbrace_top, Subbrace.toSubgroup_top]
    exact Subgroup.eq_top_of_card_eq I.toSubgroup hself

end FixAndPrimeOrder

/-! ### 7. `[Nontrivial]` Separation Witness -/

section Witnesses

/-- **Separation witness (`IsAlmostTrivial` vs. `IsTrivial`)**: the opposite skew left brace of the
trivial skew left brace on $\mathrm{Sym}(3)$ is nontrivial and almost trivial, yet not trivial. -/
theorem exists_nontrivial_isAlmostTrivial_not_isTrivial :
    ∃ (A : Type) (inst : SkewLeftBrace A),
      Nontrivial A ∧ @IsAlmostTrivial A inst ∧ ¬ @IsTrivial A inst := by
  let T := Opposite (TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))))
  have halmost : IsAlmostTrivial T :=
    isTrivial_iff_isAlmostTrivial_opposite.mp TrivialSkewLeftBrace.isTrivial
  refine ⟨T, inferInstance, inferInstance, halmost, fun htriv ↦ ?_⟩
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let x : T := Opposite.op (TrivialSkewLeftBrace.ofAdd (Additive.ofMul s1))
  let y : T := Opposite.op (TrivialSkewLeftBrace.ofAdd (Additive.ofMul s2))
  have hxy : (x * y).unop.toAdd = (x + y).unop.toAdd :=
    congrArg (fun z : T ↦ z.unop.toAdd) (htriv x y)
  have h0 : (s1 * s2) 0 = (s2 * s1) 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (Additive.ofMul.injective hxy)
  revert h0
  decide

end Witnesses

end SkewLeftBrace
