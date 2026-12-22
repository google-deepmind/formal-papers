/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Groupoid.PartialGroupoid
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Convolution Groupoid Algebras of Algebraic Partial Groupoids

For a commutative semiring `R` and a Lawson partial groupoid `𝒢 : CategoryTheory.PartialGroupoid G`,
this module constructs the convolution groupoid algebra
`CategoryTheory.PartialGroupoid.GroupoidAlgebra R 𝒢` as finitely supported `R`-linear
combinations on `G` with multiplication extending partial composition by zero on non-composable
pairs: `of 𝒢 R g * of 𝒢 R h = of 𝒢 R (𝒢.mul g h hgh)` when `hgh : 𝒢.Comp g h`, and `0`
otherwise. When the identity set `𝒢.identities` is finite, the sum of basis elements over
`𝒢.identities` provides a multiplicative identity, making `GroupoidAlgebra R 𝒢` a unital
`R`-algebra satisfying the expected universal property and recovering `MonoidAlgebra R M` when
`𝒢 = PartialGroupoid.ofGroup M`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `CategoryTheory.PartialGroupoid.GroupoidAlgebra`: convolution groupoid algebra over `R` on `𝒢`.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.of`: canonical basis embedding
  `G → GroupoidAlgebra R 𝒢`.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.mul`: convolution product on
  `GroupoidAlgebra R 𝒢`.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.toFinsuppLinearEquiv`,
  `CategoryTheory.PartialGroupoid.GroupoidAlgebra.basis`: canonical `R`-linear equivalence with
  `G →₀ R` and `R`-module basis indexed by `G`.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.lift`: universal `R`-algebra homomorphism from
  `GroupoidAlgebra R 𝒢`.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.ofGroupAlgEquivMonoidAlgebra`: canonical
  `R`-algebra isomorphism `GroupoidAlgebra R (PartialGroupoid.ofGroup M) ≃ₐ[R] MonoidAlgebra R M`.

## Main results

* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.of_mul_of_comp`,
  `CategoryTheory.PartialGroupoid.GroupoidAlgebra.of_mul_of_not_comp`: product formulas on basis
  elements.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.instNonUnitalSemiring`,
  `CategoryTheory.PartialGroupoid.GroupoidAlgebra.instNonUnitalRing`: associative non-unital
  convolution algebra structure.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.one_def`,
  `CategoryTheory.PartialGroupoid.GroupoidAlgebra.instSemiring`,
  `CategoryTheory.PartialGroupoid.GroupoidAlgebra.instRing`,
  `CategoryTheory.PartialGroupoid.GroupoidAlgebra.instAlgebra`: unital semiring, ring, and
  `R`-algebra structures when `𝒢.identities` is finite.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.of_isIdentity_mul_self`,
  `CategoryTheory.PartialGroupoid.GroupoidAlgebra.of_isIdentity_mul_of_ne`: orthogonal idempotents
  on `𝒢.identities`.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.lift_of`,
  `CategoryTheory.PartialGroupoid.GroupoidAlgebra.algHom_ext`: universal property evaluation and
  uniqueness.
* `CategoryTheory.PartialGroupoid.GroupoidAlgebra.nontrivial_groupoidAlgebra_pair_bool`:
  non-vacuity witness on `PartialGroupoid.pair Bool`.

## References

* Jean Renault, *A Groupoid Approach to C*-Algebras*, Lecture Notes in Mathematics 793,
  Springer Berlin Heidelberg, 1980, Ch. I, §1.1; Ch. II, §1,
  doi:10.1007/bfb0091072, ISBN 978-3-540-09977-2.
* Mark V. Lawson, *Inverse Semigroups: The Theory of Partial Symmetries*, World Scientific,
  1998, Chapter 3, doi:10.1142/3645, ISBN 978-981-02-3316-7.
* Fernando Abadie, *On partial actions and groupoids*, Proc. Amer. Math. Soc. 132 (2004),
  1037--1047, doi:10.1090/s0002-9939-03-07300-3.
* Wesley G. Lautenschlaeger, Thaísa Tamusiunas, *Partial groupoid representations and a relation
  with the Birget-Rhodes expansion*, arXiv:2304.00191 (2023) (source licensed under CC BY 4.0).

## Tags

groupoid algebra, partial groupoid, convolution algebra, monoid algebra
-/

public section

namespace CategoryTheory
namespace PartialGroupoid

universe u v w

/-- The convolution groupoid algebra `R𝒢` over a commutative semiring `R` associated with an
algebraic partial groupoid `𝒢 : PartialGroupoid G`, realized as finitely supported `R`-linear
combinations on `G`. -/
@[ext]
structure GroupoidAlgebra (R : Type v) [CommSemiring R] {G : Type u} (𝒢 : PartialGroupoid G) where
  /-- Construct an element of `GroupoidAlgebra R 𝒢` from its coefficient function `G →₀ R`. -/
  ofCoeff ::
  /-- The coefficient function `G →₀ R` of an element of `GroupoidAlgebra R 𝒢`. -/
  coeff : G →₀ R

namespace GroupoidAlgebra

section Additive

variable {G : Type u} {𝒢 : PartialGroupoid G} {R : Type v} [CommSemiring R]

/-- Recover the underlying coefficient function from `ofCoeff`. -/
lemma coeff_ofCoeff (f : G →₀ R) : (ofCoeff (𝒢 := 𝒢) f).coeff = f := rfl

/-- Eta rule reconstructing a `GroupoidAlgebra` element from its coefficient function. -/
lemma ofCoeff_coeff (a : GroupoidAlgebra R 𝒢) : ofCoeff a.coeff = a := rfl

instance instZero : Zero (GroupoidAlgebra R 𝒢) := ⟨ofCoeff 0⟩

instance instInhabited : Inhabited (GroupoidAlgebra R 𝒢) := ⟨0⟩

noncomputable instance instAdd : Add (GroupoidAlgebra R 𝒢) :=
  ⟨fun a b ↦ ofCoeff (a.coeff + b.coeff)⟩

noncomputable instance instSMul {S : Type*} [SMulZeroClass S R] :
    SMul S (GroupoidAlgebra R 𝒢) :=
  ⟨fun r a ↦ ofCoeff (r • a.coeff)⟩

/-- Coefficients of the zero element in `GroupoidAlgebra R 𝒢` vanish identically. -/
@[simp, grind =]
lemma coeff_zero : (0 : GroupoidAlgebra R 𝒢).coeff = 0 := rfl

/-- Coefficients of a sum in `GroupoidAlgebra R 𝒢` are the pointwise sum of coefficients. -/
@[simp, grind =]
lemma coeff_add (a b : GroupoidAlgebra R 𝒢) : (a + b).coeff = a.coeff + b.coeff := rfl

/-- Coefficients of a scalar multiple in `GroupoidAlgebra R 𝒢`. -/
@[simp, grind =]
lemma coeff_smul {S : Type*} [SMulZeroClass S R] (r : S) (a : GroupoidAlgebra R 𝒢) :
    (r • a).coeff = r • a.coeff := rfl

noncomputable instance instAddCommMonoid : AddCommMonoid (GroupoidAlgebra R 𝒢) where
  add_assoc a b c := by apply GroupoidAlgebra.ext; exact add_assoc _ _ _
  zero_add a := by apply GroupoidAlgebra.ext; exact zero_add _
  add_zero a := by apply GroupoidAlgebra.ext; exact add_zero _
  add_comm a b := by apply GroupoidAlgebra.ext; exact add_comm _ _
  nsmul n a := ofCoeff (n • a.coeff)
  nsmul_zero a := by apply GroupoidAlgebra.ext; exact zero_nsmul _
  nsmul_succ n a := by apply GroupoidAlgebra.ext; exact succ_nsmul _ _

noncomputable instance instModule {S : Type*} [Semiring S] [Module S R] :
    Module S (GroupoidAlgebra R 𝒢) where
  one_smul a := by apply GroupoidAlgebra.ext; exact one_smul _ _
  mul_smul r s a := by apply GroupoidAlgebra.ext; exact mul_smul _ _ _
  smul_zero r := by apply GroupoidAlgebra.ext; exact smul_zero _
  smul_add r a b := by apply GroupoidAlgebra.ext; exact smul_add _ _ _
  add_smul r s a := by apply GroupoidAlgebra.ext; exact add_smul _ _ _
  zero_smul a := by apply GroupoidAlgebra.ext; exact zero_smul _ _

instance instSMulCommClass {S₁ S₂ : Type*} [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
    [SMulCommClass S₁ S₂ R] : SMulCommClass S₁ S₂ (GroupoidAlgebra R 𝒢) where
  smul_comm r s a := by apply GroupoidAlgebra.ext; exact smul_comm _ _ _

instance instIsScalarTower {S₁ S₂ : Type*} [SMul S₁ S₂] [SMulZeroClass S₁ R] [SMulZeroClass S₂ R]
    [IsScalarTower S₁ S₂ R] : IsScalarTower S₁ S₂ (GroupoidAlgebra R 𝒢) where
  smul_assoc r s a := by apply GroupoidAlgebra.ext; exact smul_assoc _ _ _

section RingAdditive

variable {R' : Type v} [CommRing R'] {𝒢' : PartialGroupoid G}

noncomputable instance instNeg : Neg (GroupoidAlgebra R' 𝒢') :=
  ⟨fun a ↦ ofCoeff (-a.coeff)⟩

noncomputable instance instSub : Sub (GroupoidAlgebra R' 𝒢') :=
  ⟨fun a b ↦ ofCoeff (a.coeff - b.coeff)⟩

/-- Coefficients of the additive inverse in `GroupoidAlgebra R' 𝒢'`. -/
@[simp, grind =]
lemma coeff_neg (a : GroupoidAlgebra R' 𝒢') : (-a).coeff = -a.coeff := rfl

/-- Coefficients of a difference in `GroupoidAlgebra R' 𝒢'`. -/
@[simp, grind =]
lemma coeff_sub (a b : GroupoidAlgebra R' 𝒢') : (a - b).coeff = a.coeff - b.coeff := rfl

noncomputable instance instAddCommGroup : AddCommGroup (GroupoidAlgebra R' 𝒢') where
  neg_add_cancel a := by apply GroupoidAlgebra.ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by apply GroupoidAlgebra.ext; exact sub_eq_add_neg _ _
  zsmul n a := ofCoeff (n • a.coeff)
  zsmul_zero' a := by apply GroupoidAlgebra.ext; exact zero_zsmul _
  zsmul_succ' n a := by apply GroupoidAlgebra.ext; exact SubNegMonoid.zsmul_succ' n a.coeff
  zsmul_neg' n a := by apply GroupoidAlgebra.ext; exact SubNegMonoid.zsmul_neg' n a.coeff

end RingAdditive

variable (𝒢) (R) in
/-- Canonical basis element `[g]` in `GroupoidAlgebra R 𝒢` corresponding to `g : G`. -/
@[expose] noncomputable def of (g : G) : GroupoidAlgebra R 𝒢 :=
  ofCoeff (Finsupp.single g 1)

variable (𝒢) (R) in
/-- The coefficient function of the basis element `of 𝒢 R g` is `Finsupp.single g 1`. -/
@[simp, grind =]
lemma coeff_of (g : G) : (of 𝒢 R g).coeff = Finsupp.single g 1 := rfl

/-- When `R` is nontrivial, the basis embedding `of 𝒢 R : G → GroupoidAlgebra R 𝒢` is injective. -/
lemma of_injective [Nontrivial R] : Function.Injective (of 𝒢 R) := by
  intro g h hgh
  have hc := congrArg (fun x : GroupoidAlgebra R 𝒢 ↦ x.coeff g) hgh
  simp only [coeff_of, Finsupp.single_eq_same] at hc
  by_contra hne
  rw [Finsupp.single_eq_of_ne hne] at hc
  exact one_ne_zero hc

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (u : ι → GroupoidAlgebra R 𝒢) :
    (∑ i ∈ s, u i).coeff = ∑ i ∈ s, (u i).coeff := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, coeff_add, ih, Finset.sum_insert hi]

/-- Every element `a : GroupoidAlgebra R 𝒢` equals the finite sum of `a.coeff g • of 𝒢 R g`. -/
lemma sum_coeff_smul_of (a : GroupoidAlgebra R 𝒢) :
    a.coeff.sum (fun g r ↦ r • of 𝒢 R g) = a := by
  apply GroupoidAlgebra.ext
  simp only [Finsupp.sum, coeff_finset_sum]
  calc
    ∑ g ∈ a.coeff.support, (a.coeff g • of 𝒢 R g).coeff
        = ∑ g ∈ a.coeff.support, Finsupp.single g (a.coeff g) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          simp [Finsupp.smul_single]
    _ = a.coeff := Finsupp.sum_single a.coeff

end Additive

section Mul

variable {G : Type u} {𝒢 : PartialGroupoid G} {R : Type v} [CommSemiring R]

/-- Convolution product on `GroupoidAlgebra R 𝒢`. -/
@[expose] noncomputable def mul (a b : GroupoidAlgebra R 𝒢) : GroupoidAlgebra R 𝒢 :=
  ofCoeff (a.coeff.sum fun g r ↦ b.coeff.sum fun h s ↦
    match 𝒢.mul? g h with
    | some z => Finsupp.single z (r * s)
    | none => 0)

noncomputable instance instMul : Mul (GroupoidAlgebra R 𝒢) := ⟨mul⟩

/-- Definitional formula for convolution multiplication on `GroupoidAlgebra R 𝒢`. -/
lemma mul_def (a b : GroupoidAlgebra R 𝒢) :
    a * b = ofCoeff (a.coeff.sum fun g r ↦ b.coeff.sum fun h s ↦
      match 𝒢.mul? g h with
      | some z => Finsupp.single z (r * s)
      | none => 0) := rfl

/-- Left multiplication by `0` in `GroupoidAlgebra R 𝒢` vanishes. -/
lemma zero_mul' (b : GroupoidAlgebra R 𝒢) : (0 : GroupoidAlgebra R 𝒢) * b = 0 := by
  apply GroupoidAlgebra.ext
  simp [mul_def]

/-- Right multiplication by `0` in `GroupoidAlgebra R 𝒢` vanishes. -/
lemma mul_zero' (a : GroupoidAlgebra R 𝒢) : a * (0 : GroupoidAlgebra R 𝒢) = 0 := by
  apply GroupoidAlgebra.ext
  simp [mul_def]

/-- Right distributivity of convolution multiplication over addition. -/
lemma add_mul' (a₁ a₂ b : GroupoidAlgebra R 𝒢) : (a₁ + a₂) * b = a₁ * b + a₂ * b := by
  apply GroupoidAlgebra.ext
  simp only [mul_def, coeff_add, coeff_ofCoeff]
  rw [Finsupp.sum_add_index'
    (fun g ↦ by
      simp only [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro h _
      cases 𝒢.mul? g h <;> simp)
    (fun g r₁ r₂ ↦ by
      rw [← Finsupp.sum_add]
      refine Finsupp.sum_congr fun h _ ↦ ?_
      cases 𝒢.mul? g h <;> simp [add_mul, Finsupp.single_add])]

/-- Left distributivity of convolution multiplication over addition. -/
lemma mul_add' (a b₁ b₂ : GroupoidAlgebra R 𝒢) : a * (b₁ + b₂) = a * b₁ + a * b₂ := by
  apply GroupoidAlgebra.ext
  simp only [mul_def, coeff_add, coeff_ofCoeff]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun g _ ↦ ?_
  rw [Finsupp.sum_add_index'
    (fun h ↦ by cases 𝒢.mul? g h <;> simp)
    (fun h s₁ s₂ ↦ by cases 𝒢.mul? g h <;> simp [mul_add, Finsupp.single_add])]

/-- Left scalar compatibility of convolution multiplication. -/
lemma smul_mul' (r : R) (a b : GroupoidAlgebra R 𝒢) : (r • a) * b = r • (a * b) := by
  apply GroupoidAlgebra.ext
  simp only [mul_def, coeff_smul, coeff_ofCoeff, Finsupp.smul_sum]
  rw [Finsupp.sum_smul_index'
    (fun g ↦ by
      simp only [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro h _
      cases 𝒢.mul? g h <;> simp)]
  refine Finsupp.sum_congr fun g _ ↦ ?_
  refine Finsupp.sum_congr fun h _ ↦ ?_
  cases 𝒢.mul? g h with
  | none => simp
  | some z => simp only [Finsupp.smul_single, smul_eq_mul, Semigroup.mul_assoc]

/-- Right scalar compatibility of convolution multiplication. -/
lemma mul_smul' (r : R) (a b : GroupoidAlgebra R 𝒢) : a * (r • b) = r • (a * b) := by
  apply GroupoidAlgebra.ext
  simp only [mul_def, coeff_smul, coeff_ofCoeff, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun g _ ↦ ?_
  rw [Finsupp.sum_smul_index'
    (fun h ↦ by cases 𝒢.mul? g h <;> simp)]
  refine Finsupp.sum_congr fun h _ ↦ ?_
  cases 𝒢.mul? g h <;> simp [Finsupp.smul_single, mul_left_comm]

private lemma of_mul_of_match (g h : G) :
    of 𝒢 R g * of 𝒢 R h =
      ofCoeff (match 𝒢.mul? g h with | some z => Finsupp.single z (1 : R) | none => 0) := by
  apply GroupoidAlgebra.ext
  simp only [mul_def, coeff_of, coeff_ofCoeff]
  rw [Finsupp.sum_single_index (by
        simp only [Finsupp.sum]
        apply Finset.sum_eq_zero
        intro k _
        cases 𝒢.mul? g k <;> simp),
    Finsupp.sum_single_index (by cases 𝒢.mul? g h <;> simp)]
  simp only [one_mul]

/-- Product of two basis elements `[g]` and `[h]` in `GroupoidAlgebra R 𝒢` when `g` and `h` are
composable. -/
@[simp]
lemma of_mul_of_comp {g h : G} (hgh : 𝒢.Comp g h) :
    of 𝒢 R g * of 𝒢 R h = of 𝒢 R (𝒢.mul g h hgh) := by
  rw [of_mul_of_match, 𝒢.mul?_eq_some hgh]
  rfl

/-- Product of two basis elements `[g]` and `[h]` in `GroupoidAlgebra R 𝒢` when `g` and `h` are
not composable. -/
lemma of_mul_of_not_comp {g h : G} (hgh : ¬ 𝒢.Comp g h) :
    of 𝒢 R g * of 𝒢 R h = 0 := by
  rw [of_mul_of_match, 𝒢.mul?_eq_none_iff.mpr hgh]
  rfl

private lemma of_mul_assoc (g h l : G) :
    (of 𝒢 R g * of 𝒢 R h) * of 𝒢 R l = of 𝒢 R g * (of 𝒢 R h * of 𝒢 R l) := by
  by_cases hgh : 𝒢.Comp g h
  · by_cases hhl : 𝒢.Comp h l
    · rw [of_mul_of_comp hgh, of_mul_of_comp (𝒢.comp_mul_left hgh hhl),
        of_mul_of_comp hhl, of_mul_of_comp (𝒢.comp_mul_right hgh hhl), 𝒢.mul_assoc hgh hhl]
    · have h1 : ¬ 𝒢.Comp (𝒢.mul g h hgh) l := by
        intro hc
        apply hhl
        refine ((𝒢.comp_assoc_left_iff g h l).mp ?_).2
        change ((𝒢.mul? g h).bind (𝒢.mul? · l)).isSome = true
        rw [𝒢.mul?_eq_some hgh, Option.bind_some]
        exact hc
      rw [of_mul_of_comp hgh, of_mul_of_not_comp h1, of_mul_of_not_comp hhl, mul_zero']
  · by_cases hhl : 𝒢.Comp h l
    · have h2 : ¬ 𝒢.Comp g (𝒢.mul h l hhl) := by
        intro hc
        apply hgh
        refine ((𝒢.comp_assoc_iff g h l).mp ?_).1
        change ((𝒢.mul? h l).bind (𝒢.mul? g ·)).isSome = true
        rw [𝒢.mul?_eq_some hhl, Option.bind_some]
        exact hc
      rw [of_mul_of_not_comp hgh, zero_mul', of_mul_of_comp hhl, of_mul_of_not_comp h2]
    · rw [of_mul_of_not_comp hgh, zero_mul', of_mul_of_not_comp hhl, mul_zero']

private lemma induction_on {P : GroupoidAlgebra R 𝒢 → Prop} (h0 : P 0)
    (hof : ∀ (g : G) (r : R), P (r • of 𝒢 R g))
    (hadd : ∀ a b, P a → P b → P (a + b)) (a : GroupoidAlgebra R 𝒢) : P a := by
  rcases a with ⟨f⟩
  induction f using Finsupp.induction with
  | zero => exact h0
  | @single_add g r f' _ _ ih =>
    have h1 : ofCoeff (Finsupp.single g r + f') = r • of 𝒢 R g + ofCoeff f' := by
      apply GroupoidAlgebra.ext
      simp [of, Finsupp.smul_single]
    rw [h1]
    exact hadd _ _ (hof g r) ih

noncomputable instance instNonUnitalSemiring :
    NonUnitalSemiring (GroupoidAlgebra R 𝒢) where
  left_distrib := mul_add'
  right_distrib := add_mul'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_assoc a b c := by
    induction a using induction_on with
    | h0 => simp [zero_mul']
    | hof g r =>
      induction b using induction_on with
      | h0 => simp [zero_mul', mul_zero']
      | hof h s =>
        induction c using induction_on with
        | h0 => simp [mul_zero']
        | hof l t =>
          simp only [smul_mul', mul_smul', of_mul_assoc]
        | hadd c₁ c₂ ih₁ ih₂ => simp [mul_add', ih₁, ih₂]
      | hadd b₁ b₂ ih₁ ih₂ => simp [mul_add', add_mul', ih₁, ih₂]
    | hadd a₁ a₂ ih₁ ih₂ => simp [add_mul', ih₁, ih₂]

noncomputable instance instNonUnitalRing {R' : Type v} [CommRing R']
    {𝒢' : PartialGroupoid G} : NonUnitalRing (GroupoidAlgebra R' 𝒢') where
  neg_add_cancel a := by apply GroupoidAlgebra.ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by apply GroupoidAlgebra.ext; exact sub_eq_add_neg _ _
  zsmul n a := ofCoeff (n • a.coeff)
  zsmul_zero' a := by apply GroupoidAlgebra.ext; exact zero_zsmul _
  zsmul_succ' n a := by apply GroupoidAlgebra.ext; exact SubNegMonoid.zsmul_succ' n a.coeff
  zsmul_neg' n a := by apply GroupoidAlgebra.ext; exact SubNegMonoid.zsmul_neg' n a.coeff

end Mul

section Unital

variable {G : Type u} {𝒢 : PartialGroupoid G} {R : Type v} [CommSemiring R]

/-- When `𝒢.identities` is finite, the multiplicative unit of `GroupoidAlgebra R 𝒢` is the sum of
the basis elements `[e]` over all identities `e ∈ 𝒢₀`. -/
noncomputable instance instOne [Fintype 𝒢.identities] : One (GroupoidAlgebra R 𝒢) :=
  ⟨∑ e : 𝒢.identities, of 𝒢 R e.val⟩

/-- Definitional formula for `1` as the sum of basis elements over `𝒢.identities`. -/
lemma one_def [Fintype 𝒢.identities] :
    (1 : GroupoidAlgebra R 𝒢) = ∑ e : 𝒢.identities, of 𝒢 R e.val := rfl

private lemma one_mul_of [Fintype 𝒢.identities] (g : G) :
    (1 : GroupoidAlgebra R 𝒢) * of 𝒢 R g = of 𝒢 R g := by
  rw [one_def, Finset.sum_mul]
  rw [Finset.sum_eq_single ⟨𝒢.ran g, 𝒢.isIdentity_ran g⟩]
  · exact (of_mul_of_comp (𝒢.comp_ran g)).trans (by simp)
  · intro e _ hne
    apply of_mul_of_not_comp
    intro hc
    exact hne (Subtype.ext (𝒢.ran_unique e.property hc))
  · intro hnr
    exact False.elim (hnr (Finset.mem_univ _))

private lemma of_mul_one [Fintype 𝒢.identities] (g : G) :
    of 𝒢 R g * (1 : GroupoidAlgebra R 𝒢) = of 𝒢 R g := by
  rw [one_def, Finset.mul_sum]
  rw [Finset.sum_eq_single ⟨𝒢.dom g, 𝒢.isIdentity_dom g⟩]
  · exact (of_mul_of_comp (𝒢.comp_dom g)).trans (by simp)
  · intro e _ hne
    apply of_mul_of_not_comp
    intro hc
    exact hne (Subtype.ext (𝒢.dom_unique e.property hc))
  · intro hnd
    exact False.elim (hnd (Finset.mem_univ _))

noncomputable instance instSemiring [Fintype 𝒢.identities] :
    Semiring (GroupoidAlgebra R 𝒢) where
  one_mul a := by
    induction a using induction_on with
    | h0 => simp
    | hof g r => rw [mul_smul', one_mul_of]
    | hadd a₁ a₂ ih₁ ih₂ => rw [mul_add', ih₁, ih₂]
  mul_one a := by
    induction a using induction_on with
    | h0 => simp
    | hof g r => rw [smul_mul', of_mul_one]
    | hadd a₁ a₂ ih₁ ih₂ => rw [add_mul', ih₁, ih₂]

noncomputable instance instRing {R' : Type v} [CommRing R'] {𝒢' : PartialGroupoid G}
    [Fintype 𝒢'.identities] : Ring (GroupoidAlgebra R' 𝒢') where
  neg_add_cancel a := by apply GroupoidAlgebra.ext; exact neg_add_cancel _
  sub_eq_add_neg a b := by apply GroupoidAlgebra.ext; exact sub_eq_add_neg _ _
  zsmul n a := ofCoeff (n • a.coeff)
  zsmul_zero' a := by apply GroupoidAlgebra.ext; exact zero_zsmul _
  zsmul_succ' n a := by apply GroupoidAlgebra.ext; exact SubNegMonoid.zsmul_succ' n a.coeff
  zsmul_neg' n a := by apply GroupoidAlgebra.ext; exact SubNegMonoid.zsmul_neg' n a.coeff

noncomputable instance instAlgebra [Fintype 𝒢.identities] :
    Algebra R (GroupoidAlgebra R 𝒢) :=
  Algebra.ofModule smul_mul' mul_smul'

/-- Each identity basis element `of 𝒢 R e` is idempotent. -/
@[simp]
lemma of_isIdentity_mul_self {e : G} (he : 𝒢.IsIdentity e) :
    of 𝒢 R e * of 𝒢 R e = of 𝒢 R e := by
  rw [of_mul_of_comp (𝒢.comp_of_isIdentity_self he), 𝒢.mul_left_of_isIdentity he]

/-- Distinct identity basis elements are orthogonal in `GroupoidAlgebra R 𝒢`. -/
lemma of_isIdentity_mul_of_ne {e f : G} (he : 𝒢.IsIdentity e) (hf : 𝒢.IsIdentity f)
    (hne : e ≠ f) : of 𝒢 R e * of 𝒢 R f = 0 := by
  apply of_mul_of_not_comp
  intro hc
  exact hne (𝒢.eq_of_isIdentity_comp he hf hc)

/-! ### Canonical Module Basis and Universal Property -/

end Unital

section BasisAndLift

variable {G : Type u} {𝒢 : PartialGroupoid G}

/-- Canonical `R`-linear equivalence identifying `GroupoidAlgebra R 𝒢` with `G →₀ R`. -/
@[expose] def toFinsuppLinearEquiv (𝒢 : PartialGroupoid G) (R : Type v) [CommSemiring R] :
    GroupoidAlgebra R 𝒢 ≃ₗ[R] (G →₀ R) where
  toFun := GroupoidAlgebra.coeff
  invFun := GroupoidAlgebra.ofCoeff
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `R`-module basis of `GroupoidAlgebra R 𝒢` indexed by `G`. -/
@[expose] noncomputable def basis (𝒢 : PartialGroupoid G) (R : Type v) [CommSemiring R] :
    Module.Basis G R (GroupoidAlgebra R 𝒢) :=
  Finsupp.basisSingleOne.map (toFinsuppLinearEquiv 𝒢 R).symm

/-- The canonical basis evaluates to `of 𝒢 R g` at each `g : G`. -/
@[simp]
lemma basis_apply (𝒢 : PartialGroupoid G) (R : Type v) [CommSemiring R] (g : G) :
    basis 𝒢 R g = of 𝒢 R g := rfl

private lemma sum_coeff_add {R : Type v} [CommSemiring R] {A : Type w} [AddCommMonoid A]
    [Module R A] (f : G → A) (a b : GroupoidAlgebra R 𝒢) :
    (a + b).coeff.sum (fun g r ↦ r • f g) =
      a.coeff.sum (fun g r ↦ r • f g) + b.coeff.sum (fun g r ↦ r • f g) := by
  rw [coeff_add, Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])]

private lemma sum_coeff_smul_of_single {R : Type v} [CommSemiring R] {A : Type w} [AddCommMonoid A]
    [Module R A] (f : G → A) (c : R) (x : G) :
    (c • of 𝒢 R x).coeff.sum (fun y t ↦ t • f y) = c • f x := by
  simp [of, Finsupp.smul_single, Finsupp.sum_single_index]

private lemma sum_coeff_finset_sum_of {R : Type v} [CommSemiring R] {A : Type w} [AddCommMonoid A]
    [Module R A] {ι : Type*} (s : Finset ι) (u : ι → G) (f : G → A) :
    (∑ i ∈ s, of 𝒢 R (u i)).coeff.sum (fun g r ↦ r • f g) = ∑ i ∈ s, f (u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, coeff_add,
      Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul]),
      ih, Finset.sum_insert hi]
    simp [of, Finsupp.sum_single_index]

private lemma sum_coeff_smul {R : Type v} [CommSemiring R] {A : Type w} [AddCommMonoid A]
    [Module R A] (f : G → A) (c : R) (a : GroupoidAlgebra R 𝒢) :
    (c • a).coeff.sum (fun g r ↦ r • f g) = c • a.coeff.sum (fun g r ↦ r • f g) := by
  rw [coeff_smul, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun g _ ↦ ?_
  rw [smul_eq_mul, mul_smul]

/-- Universal property of `GroupoidAlgebra R 𝒢`: any map `f : G → A` respecting partial
multiplication (with `0` on non-composable pairs) and summing to `1` over `𝒢.identities` extends
uniquely to an `R`-algebra homomorphism `GroupoidAlgebra R 𝒢 →ₐ[R] A`. -/
@[expose] noncomputable def lift (𝒢 : PartialGroupoid G) (R : Type v) [CommSemiring R]
    [Fintype 𝒢.identities] {A : Type w} [Semiring A] [Algebra R A] (f : G → A)
    (hmul_comp : ∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h), f g * f h = f (𝒢.mul g h hgh))
    (hmul_not_comp : ∀ ⦃g h : G⦄, ¬ 𝒢.Comp g h → f g * f h = 0)
    (hone : ∑ e : 𝒢.identities, f e.val = 1) :
    GroupoidAlgebra R 𝒢 →ₐ[R] A where
  toFun a := a.coeff.sum fun g r ↦ r • f g
  map_one' := by
    rw [one_def, sum_coeff_finset_sum_of, hone]
  map_mul' a b := by
    induction a using induction_on with
    | h0 => simp
    | hof g r =>
      induction b using induction_on with
      | h0 => simp
      | hof h s =>
        rw [smul_mul', mul_smul', ← smul_assoc]
        by_cases hgh : 𝒢.Comp g h
        · rw [of_mul_of_comp hgh, sum_coeff_smul_of_single, sum_coeff_smul_of_single,
            sum_coeff_smul_of_single, smul_mul_smul_comm, hmul_comp hgh]
          rfl
        · rw [of_mul_of_not_comp hgh, sum_coeff_smul_of_single, sum_coeff_smul_of_single,
            smul_mul_smul_comm, hmul_not_comp hgh, smul_zero, smul_zero, coeff_zero,
            Finsupp.sum_zero_index]
      | hadd b₁ b₂ ih₁ ih₂ =>
        rw [mul_add', sum_coeff_add, sum_coeff_add, mul_add, ih₁, ih₂]
    | hadd a₁ a₂ ih₁ ih₂ =>
      rw [add_mul', sum_coeff_add, sum_coeff_add, add_mul, ih₁, ih₂]
  map_zero' := by simp
  map_add' a b := by exact sum_coeff_add f a b
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, one_def, sum_coeff_smul, sum_coeff_finset_sum_of, hone,
      ← Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `lift` on a basis element `of 𝒢 R g`. -/
@[simp]
lemma lift_of (𝒢 : PartialGroupoid G) (R : Type v) [CommSemiring R] [Fintype 𝒢.identities]
    {A : Type w} [Semiring A] [Algebra R A] (f : G → A)
    (hmul_comp : ∀ ⦃g h : G⦄ (hgh : 𝒢.Comp g h), f g * f h = f (𝒢.mul g h hgh))
    (hmul_not_comp : ∀ ⦃g h : G⦄, ¬ 𝒢.Comp g h → f g * f h = 0)
    (hone : ∑ e : 𝒢.identities, f e.val = 1) (g : G) :
    lift 𝒢 R f hmul_comp hmul_not_comp hone (of 𝒢 R g) = f g := by
  simp [lift, of, Finsupp.sum_single_index]

/-- Two `R`-algebra homomorphisms out of `GroupoidAlgebra R 𝒢` agreeing on all basis elements
`of 𝒢 R g` are equal. -/
@[ext]
theorem algHom_ext {R : Type v} [CommSemiring R] [Fintype 𝒢.identities]
    {A : Type w} [Semiring A] [Algebra R A]
    {φ ψ : GroupoidAlgebra R 𝒢 →ₐ[R] A}
    (h : ∀ g : G, φ (of 𝒢 R g) = ψ (of 𝒢 R g)) : φ = ψ := by
  ext a
  induction a using induction_on with
  | h0 => simp
  | hof g r => simp [map_smul, h]
  | hadd a₁ a₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

end BasisAndLift

/-! ### Comparison with `MonoidAlgebra` and Non-Vacuity Witnesses -/

section MonoidComparison

variable (M : Type u) [Group M] (R : Type v) [CommSemiring R]

/-- `Fintype` instance on `(ofGroup M).identities`, which is the singleton `{1}`. -/
@[expose, instance_reducible]
def fintypeIdentitiesOfGroup : Fintype (ofGroup M).identities where
  elems := {⟨1, ofGroup_isIdentity_iff.mpr rfl⟩}
  complete := by
    rintro ⟨e, he⟩
    have h1 : e = 1 := ofGroup_isIdentity_iff.mp he
    subst h1
    simp

omit R in
private lemma univ_identities_ofGroup [Fintype (ofGroup M).identities] :
    (Finset.univ : Finset (ofGroup M).identities) = {⟨1, ofGroup_isIdentity_iff.mpr rfl⟩} := by
  ext ⟨e, he⟩
  have h1 : e = 1 := ofGroup_isIdentity_iff.mp he
  subst h1
  simp

/-- For a group `M` viewed as a single-object partial groupoid `ofGroup M`,
`GroupoidAlgebra R (ofGroup M)` is canonically `R`-algebra isomorphic to Mathlib's
`MonoidAlgebra R M`. -/
@[expose] noncomputable def ofGroupAlgEquivMonoidAlgebra [Fintype (ofGroup M).identities] :
    GroupoidAlgebra R (ofGroup M) ≃ₐ[R] MonoidAlgebra R M :=
  let φ₁ : GroupoidAlgebra R (ofGroup M) →ₐ[R] MonoidAlgebra R M :=
    lift (ofGroup M) R (fun g : M ↦ MonoidAlgebra.single g 1)
      (fun _ _ _ ↦ by simp [MonoidAlgebra.single_mul_single])
      (fun _ _ hnc ↦ False.elim (hnc (ofGroup_comp _ _)))
      (by
        rw [univ_identities_ofGroup M, Finset.sum_singleton]
        rfl)
  let φ₂ : MonoidAlgebra R M →ₐ[R] GroupoidAlgebra R (ofGroup M) :=
    MonoidAlgebra.lift R (GroupoidAlgebra R (ofGroup M)) M
      { toFun := of (ofGroup M) R
        map_one' := by rw [one_def, univ_identities_ofGroup M, Finset.sum_singleton]
        map_mul' := fun g h ↦ (of_mul_of_comp (ofGroup_comp g h)).symm }
  AlgEquiv.ofAlgHom φ₁ φ₂
    (by
      apply MonoidAlgebra.algHom_ext'
      · ext g a
        have h1 : φ₂ (MonoidAlgebra.of R M g) = of (ofGroup M) R g := MonoidAlgebra.lift_of _ g
        change (φ₁ (φ₂ (MonoidAlgebra.of R M g))).coeff a = (MonoidAlgebra.of R M g).coeff a
        rw [h1]
        exact congrArg (fun x : MonoidAlgebra R M ↦ x.coeff a) (lift_of _ _ _ _ _ _ g)
      · ext)
    (by
      ext g
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ₁, φ₂, lift_of,
        MonoidAlgebra.lift_single, one_smul]
      rfl)

/-- Action of `ofGroupAlgEquivMonoidAlgebra` on basis elements. -/
@[simp]
lemma ofGroupAlgEquivMonoidAlgebra_of [Fintype (ofGroup M).identities] (g : M) :
    ofGroupAlgEquivMonoidAlgebra M R (of (ofGroup M) R g) = MonoidAlgebra.single g 1 := by
  simp [ofGroupAlgEquivMonoidAlgebra]

end MonoidComparison

/-- Non-vacuity witness on `PartialGroupoid.pair Bool`: the diagonal elements `(false, false)`
and `(true, true)` give nontrivial orthogonal idempotents acting as a two-sided multiplicative
identity in `GroupoidAlgebra ℤ (pair Bool)`. -/
theorem nontrivial_groupoidAlgebra_pair_bool :
    let 𝒢 := PartialGroupoid.pair Bool
    let e := of 𝒢 ℤ (false, false) + of 𝒢 ℤ (true, true)
    of 𝒢 ℤ (false, false) * of 𝒢 ℤ (false, false) = of 𝒢 ℤ (false, false) ∧
    of 𝒢 ℤ (true, true) * of 𝒢 ℤ (true, true) = of 𝒢 ℤ (true, true) ∧
    of 𝒢 ℤ (false, false) * of 𝒢 ℤ (true, true) = 0 ∧
    ∀ a : GroupoidAlgebra ℤ 𝒢, e * a = a ∧ a * e = a := by
  intro 𝒢 e
  refine ⟨of_isIdentity_mul_self (by simp [𝒢]), of_isIdentity_mul_self (by simp [𝒢]),
    of_isIdentity_mul_of_ne (by simp [𝒢]) (by simp [𝒢]) (by decide), fun a ↦ ?_⟩
  let inst : Fintype 𝒢.identities := by classical exact Subtype.fintype _
  have he : e = (1 : GroupoidAlgebra ℤ 𝒢) := by
    rw [one_def]
    have huniv : (Finset.univ : Finset 𝒢.identities) =
        {⟨(false, false), by simp [𝒢]⟩, ⟨(true, true), by simp [𝒢]⟩} := by
      classical
      ext ⟨⟨a, b⟩, hab⟩
      cases a <;> cases b <;> simp [𝒢] at hab ⊢
    rw [huniv, Finset.sum_pair (by decide)]
  rw [he]
  exact ⟨one_mul a, mul_one a⟩

end GroupoidAlgebra
end PartialGroupoid
end CategoryTheory
