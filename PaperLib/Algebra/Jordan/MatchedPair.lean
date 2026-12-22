module

public import PaperLib.Algebra.Jordan.Bimodule
public import PaperLib.Algebra.TwoDimAlgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Matched Pairs, Bicrossed Products, and Semidirect Extensions of Jordan Algebras

Over an arbitrary commutative ring `R`, this module develops:

1. **Matched pairs of commutative Jordan algebras**: `CommJordan.IsMatchedPair` for `R`-bilinear
   maps `actR : V →ₗ[R] A →ₗ[R] V` and `actL : V →ₗ[R] A →ₗ[R] A`, pairing a right action of
   `A` on `V` and a left action of `V` on `A` via the six compatibility identities `(MP1)`–`(MP6)`
   (note: `(MP4)` carries the homogeneous degree-$(2, 0, 1, 1)$ term $(y \triangleright (x
   \triangleright a)) a$).
2. **Bicrossed products**: the bilinear operation `CommJordan.bicrossedMul` and bundled carrier
   `CommJordan.Bicrossed actR actL` ($A \bowtie V$) with canonical embeddings `inl`, `inr`,
   complementary ranges `isCompl_range_inl_range_inr`, and the characterization
   `CommJordan.isMatchedPair_iff_isCommJordan_bicrossed`: $A \bowtie V$ is a commutative Jordan
   algebra if and only if $(A, V, \triangleleft, \triangleright)$ is a matched pair.
3. **Semidirect products, null split extensions, and split monomorphisms**:
   `CommJordan.IsLeftSemidirectPair` (`(L1)`–`(L3)`), `CommJordan.IsRightSemidirectPair`
   (`(R1)`–`(R3)`), the null split extension of a Jordan algebra by a Jordan bimodule
   (`CommJordan.IsBimodule.isRightSemidirectPair_abelian`), and the equivalence between right
   semidirect products and split monomorphisms of Jordan algebras
   (`NonUnitalAlgHom.splitEquivRightSemidirect`).
4. **Nontrivial positive and negative witnesses**: an explicit $5$-dimensional nonassociative
   Jordan matched pair over `ℚ` with both `actR ≠ 0` and `actL ≠ 0`, contrasted with actions
   satisfying `IsRightAction` and `IsLeftAction` that fail `IsMatchedPair`.

## Main declarations

- `CommJordan.IsMatchedPair`, `CommJordan.isMatchedPair_def`, `CommJordan.isMatchedPair_iff`,
  `CommJordan.isMatchedPair_zero`
- `CommJordan.bicrossedMul`, `CommJordan.Bicrossed`, `CommJordan.Bicrossed.toProdEquiv`,
  `CommJordan.Bicrossed.inl`, `CommJordan.Bicrossed.inr`,
  `CommJordan.Bicrossed.isCompl_range_inl_range_inr`,
  `CommJordan.IsMatchedPair.isCommJordan_bicrossed`,
  `CommJordan.isMatchedPair_iff_isCommJordan_bicrossed`
- `CommJordan.IsLeftSemidirectPair`, `CommJordan.isLeftSemidirectPair_iff_isMatchedPair_zero`,
  `CommJordan.isLeftSemidirectPair_iff_isCommJordan`
- `CommJordan.IsRightSemidirectPair`, `CommJordan.isRightSemidirectPair_iff_isMatchedPair_zero`,
  `CommJordan.isRightSemidirectPair_iff_isCommJordan`
- `CommJordan.IsBimodule.abelianRightAction`, `CommJordan.IsBimodule.isRightSemidirectPair_abelian`,
  `CommJordan.IsBimodule.isCommJordan_nullSplitExt`
- `CommJordan.Bicrossed.fstHomOfActLZero`, `CommJordan.Bicrossed.ker_fstHomOfActLZero`,
  `CommJordan.Bicrossed.isTwoSidedIdealSubmodule_range_inr_of_actL_zero`,
  `NonUnitalAlgHom.kerSubalgebra`, `NonUnitalAlgHom.splitRightAction`,
  `NonUnitalAlgHom.isRightSemidirectPair_splitRightAction`,
  `NonUnitalAlgHom.splitEquivRightSemidirect`
- `CommJordan.exists_nonzero_isMatchedPair_rat`,
  `CommJordan.exists_actions_not_isMatchedPair_rat`

## References

* A. L. Agore, G. Militaru, *The factorization problem for Jordan algebras. Applications*,
  arXiv:2202.05121 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace CommJordan

/-! ### 1. Matched Pairs of Commutative Jordan Algebras -/

section MatchedPairDefs

variable {R A V : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing V] [Module R V]

/-- Two commutative Jordan `R`-algebras `A` and `V` equipped with `R`-bilinear maps
`actR : V →ₗ[R] A →ₗ[R] V` and `actL : V →ₗ[R] A →ₗ[R] A` form a *matched pair of Jordan
algebras* if `actR` is a right action of `A` on `V`, `actL` is a left action of `V` on `A`,
and the six compatibility identities `(MP1)`–`(MP6)` hold. -/
def IsMatchedPair (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A) : Prop :=
  IsRightAction actR ∧ IsLeftAction actL ∧
  (∀ (a : A) (x : V),
    a * actL x (a * a) + actL (actR x (a * a)) a =
      a * a * actL x a + actL (actR x a) (a * a)) ∧
  (∀ (a : A) (x : V),
    actR x (actL (x * x) a) + actR (x * x) a * x =
      actR (x * x) (actL x a) + x * x * actR x a) ∧
  (∀ (a b : A) (x : V),
    (2 : R) • (actR (actR (actR x a) b) a + actR x (actL x a * b) +
        actR x (actL (actR x a) b) + actR (actR x a) b * x) +
      actR (actR (x * x) b) a + actR x (b * (a * a)) =
    (2 : R) • (actR (actR x a) (b * a) + actR (actR x a) (actL x b) +
        actR (actR x b) (actL x a) + actR x a * actR x b) +
      actR (x * x) (b * a) + actR (actR x b) (a * a)) ∧
  (∀ (a : A) (x y : V),
    (2 : R) • (actL y (actL x a) * a + actL x (actL y (actL x a)) +
        actL (actR y (actL x a)) a + actL (actR x a * y) a) +
      actL (x * x * y) a + actL x (actL y (a * a)) =
    (2 : R) • (actL y a * actL x a + actL (x * y) (actL x a) +
        actL (actR y a) (actL x a) + actL (actR x a) (actL y a)) +
      actL (x * x) (actL y a) + actL (x * y) (a * a)) ∧
  (∀ (a : A) (x y : V),
    (2 : R) • (actR (actR y (actL x a)) a + actR (actR x a * y) a +
        actR x (actL y (actL x a)) + actR y (actL x a) * x + actR x a * y * x) +
      actR (x * x * y) a + actR x (actL y (a * a)) + actR y (a * a) * x =
    (2 : R) • (actR (actR x a) (actL y a) + actR (actR y a) (actL x a) +
        actR (x * y) (actL x a) + actR x a * (x * y) + actR x a * actR y a) +
      actR (x * x) (actL y a) + actR (x * y) (a * a) + x * x * actR y a) ∧
  (∀ (a b : A) (x : V),
    (2 : R) • (actL x a * b * a + actL (actR x a) b * a +
        actL (actR (actR x a) b) a + actL x (actL x a * b) + actL x (actL (actR x a) b)) +
      actL (x * x) b * a + actL (actR (x * x) b) a + actL x (a * a * b) =
    (2 : R) • (actL x a * (a * b) + actL (actR x a) (b * a) + actL x a * actL x b +
        actL (actR x b) (actL x a) + actL (actR x a) (actL x b)) +
      actL (x * x) (b * a) + actL (actR x b) (a * a) + a * a * actL x b)

/-- Definitional unfolding of `CommJordan.IsMatchedPair`. -/
theorem isMatchedPair_def (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A) :
    IsMatchedPair actR actL =
      (IsRightAction actR ∧ IsLeftAction actL ∧
       (∀ a x, a * actL x (a * a) + actL (actR x (a * a)) a =
         a * a * actL x a + actL (actR x a) (a * a)) ∧
       (∀ a x, actR x (actL (x * x) a) + actR (x * x) a * x =
         actR (x * x) (actL x a) + x * x * actR x a) ∧
       (∀ a b x, (2 : R) • (actR (actR (actR x a) b) a + actR x (actL x a * b) +
           actR x (actL (actR x a) b) + actR (actR x a) b * x) +
           actR (actR (x * x) b) a + actR x (b * (a * a)) =
         (2 : R) • (actR (actR x a) (b * a) + actR (actR x a) (actL x b) +
           actR (actR x b) (actL x a) + actR x a * actR x b) +
           actR (x * x) (b * a) + actR (actR x b) (a * a)) ∧
       (∀ a x y, (2 : R) • (actL y (actL x a) * a + actL x (actL y (actL x a)) +
           actL (actR y (actL x a)) a + actL (actR x a * y) a) +
           actL (x * x * y) a + actL x (actL y (a * a)) =
         (2 : R) • (actL y a * actL x a + actL (x * y) (actL x a) +
           actL (actR y a) (actL x a) + actL (actR x a) (actL y a)) +
           actL (x * x) (actL y a) + actL (x * y) (a * a)) ∧
       (∀ a x y, (2 : R) • (actR (actR y (actL x a)) a + actR (actR x a * y) a +
           actR x (actL y (actL x a)) + actR y (actL x a) * x + actR x a * y * x) +
           actR (x * x * y) a + actR x (actL y (a * a)) + actR y (a * a) * x =
         (2 : R) • (actR (actR x a) (actL y a) + actR (actR y a) (actL x a) +
           actR (x * y) (actL x a) + actR x a * (x * y) + actR x a * actR y a) +
           actR (x * x) (actL y a) + actR (x * y) (a * a) + x * x * actR y a) ∧
       (∀ a b x, (2 : R) • (actL x a * b * a + actL (actR x a) b * a +
           actL (actR (actR x a) b) a + actL x (actL x a * b) + actL x (actL (actR x a) b)) +
           actL (x * x) b * a + actL (actR (x * x) b) a + actL x (a * a * b) =
         (2 : R) • (actL x a * (a * b) + actL (actR x a) (b * a) + actL x a * actL x b +
           actL (actR x b) (actL x a) + actL (actR x a) (actL x b)) +
           actL (x * x) (b * a) + actL (actR x b) (a * a) + a * a * actL x b)) :=
  rfl

/-- Characterization of `CommJordan.IsMatchedPair`. -/
@[simp, grind =]
theorem isMatchedPair_iff {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A} :
    IsMatchedPair actR actL ↔
      IsRightAction actR ∧ IsLeftAction actL ∧
      (∀ a x, a * actL x (a * a) + actL (actR x (a * a)) a =
        a * a * actL x a + actL (actR x a) (a * a)) ∧
      (∀ a x, actR x (actL (x * x) a) + actR (x * x) a * x =
        actR (x * x) (actL x a) + x * x * actR x a) ∧
      (∀ a b x, (2 : R) • (actR (actR (actR x a) b) a + actR x (actL x a * b) +
          actR x (actL (actR x a) b) + actR (actR x a) b * x) +
          actR (actR (x * x) b) a + actR x (b * (a * a)) =
        (2 : R) • (actR (actR x a) (b * a) + actR (actR x a) (actL x b) +
          actR (actR x b) (actL x a) + actR x a * actR x b) +
          actR (x * x) (b * a) + actR (actR x b) (a * a)) ∧
      (∀ a x y, (2 : R) • (actL y (actL x a) * a + actL x (actL y (actL x a)) +
          actL (actR y (actL x a)) a + actL (actR x a * y) a) +
          actL (x * x * y) a + actL x (actL y (a * a)) =
        (2 : R) • (actL y a * actL x a + actL (x * y) (actL x a) +
          actL (actR y a) (actL x a) + actL (actR x a) (actL y a)) +
          actL (x * x) (actL y a) + actL (x * y) (a * a)) ∧
      (∀ a x y, (2 : R) • (actR (actR y (actL x a)) a + actR (actR x a * y) a +
          actR x (actL y (actL x a)) + actR y (actL x a) * x + actR x a * y * x) +
          actR (x * x * y) a + actR x (actL y (a * a)) + actR y (a * a) * x =
        (2 : R) • (actR (actR x a) (actL y a) + actR (actR y a) (actL x a) +
          actR (x * y) (actL x a) + actR x a * (x * y) + actR x a * actR y a) +
          actR (x * x) (actL y a) + actR (x * y) (a * a) + x * x * actR y a) ∧
      (∀ a b x, (2 : R) • (actL x a * b * a + actL (actR x a) b * a +
          actL (actR (actR x a) b) a + actL x (actL x a * b) + actL x (actL (actR x a) b)) +
          actL (x * x) b * a + actL (actR (x * x) b) a + actL x (a * a * b) =
        (2 : R) • (actL x a * (a * b) + actL (actR x a) (b * a) + actL x a * actL x b +
          actL (actR x b) (actL x a) + actL (actR x a) (actL x b)) +
          actL (x * x) (b * a) + actL (actR x b) (a * a) + a * a * actL x b) :=
  Iff.rfl

section Accessors

variable {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}

/-- Right action property extracted from a matched pair. -/
theorem IsMatchedPair.rightAction (h : IsMatchedPair actR actL) : IsRightAction actR := h.1

/-- Left action property extracted from a matched pair. -/
theorem IsMatchedPair.leftAction (h : IsMatchedPair actR actL) : IsLeftAction actL := h.2.1

/-- Compatibility `(MP1)` of a Jordan matched pair. -/
theorem IsMatchedPair.mp1 (h : IsMatchedPair actR actL) (a : A) (x : V) :
    a * actL x (a * a) + actL (actR x (a * a)) a =
      a * a * actL x a + actL (actR x a) (a * a) := h.2.2.1 a x

/-- Compatibility `(MP2)` of a Jordan matched pair. -/
theorem IsMatchedPair.mp2 (h : IsMatchedPair actR actL) (a : A) (x : V) :
    actR x (actL (x * x) a) + actR (x * x) a * x =
      actR (x * x) (actL x a) + x * x * actR x a := h.2.2.2.1 a x

/-- Compatibility `(MP3)` of a Jordan matched pair. -/
theorem IsMatchedPair.mp3 (h : IsMatchedPair actR actL) (a b : A) (x : V) :
    (2 : R) • (actR (actR (actR x a) b) a + actR x (actL x a * b) +
        actR x (actL (actR x a) b) + actR (actR x a) b * x) +
      actR (actR (x * x) b) a + actR x (b * (a * a)) =
    (2 : R) • (actR (actR x a) (b * a) + actR (actR x a) (actL x b) +
        actR (actR x b) (actL x a) + actR x a * actR x b) +
      actR (x * x) (b * a) + actR (actR x b) (a * a) := h.2.2.2.2.1 a b x

/-- Compatibility `(MP4)` of a Jordan matched pair. -/
theorem IsMatchedPair.mp4 (h : IsMatchedPair actR actL) (a : A) (x y : V) :
    (2 : R) • (actL y (actL x a) * a + actL x (actL y (actL x a)) +
        actL (actR y (actL x a)) a + actL (actR x a * y) a) +
      actL (x * x * y) a + actL x (actL y (a * a)) =
    (2 : R) • (actL y a * actL x a + actL (x * y) (actL x a) +
        actL (actR y a) (actL x a) + actL (actR x a) (actL y a)) +
      actL (x * x) (actL y a) + actL (x * y) (a * a) := h.2.2.2.2.2.1 a x y

/-- Compatibility `(MP5)` of a Jordan matched pair. -/
theorem IsMatchedPair.mp5 (h : IsMatchedPair actR actL) (a : A) (x y : V) :
    (2 : R) • (actR (actR y (actL x a)) a + actR (actR x a * y) a +
        actR x (actL y (actL x a)) + actR y (actL x a) * x + actR x a * y * x) +
      actR (x * x * y) a + actR x (actL y (a * a)) + actR y (a * a) * x =
    (2 : R) • (actR (actR x a) (actL y a) + actR (actR y a) (actL x a) +
        actR (x * y) (actL x a) + actR x a * (x * y) + actR x a * actR y a) +
      actR (x * x) (actL y a) + actR (x * y) (a * a) + x * x * actR y a :=
  h.2.2.2.2.2.2.1 a x y

/-- Compatibility `(MP6)` of a Jordan matched pair. -/
theorem IsMatchedPair.mp6 (h : IsMatchedPair actR actL) (a b : A) (x : V) :
    (2 : R) • (actL x a * b * a + actL (actR x a) b * a +
        actL (actR (actR x a) b) a + actL x (actL x a * b) + actL x (actL (actR x a) b)) +
      actL (x * x) b * a + actL (actR (x * x) b) a + actL x (a * a * b) =
    (2 : R) • (actL x a * (a * b) + actL (actR x a) (b * a) + actL x a * actL x b +
        actL (actR x b) (actL x a) + actL (actR x a) (actL x b)) +
      actL (x * x) (b * a) + actL (actR x b) (a * a) + a * a * actL x b :=
  h.2.2.2.2.2.2.2 a b x

end Accessors

/-- Trivial zero actions `(0, 0)` form a matched pair of Jordan algebras (direct product). -/
theorem isMatchedPair_zero :
    IsMatchedPair (0 : V →ₗ[R] A →ₗ[R] V) (0 : V →ₗ[R] A →ₗ[R] A) :=
  ⟨isRightAction_zero, isLeftAction_zero,
   fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp,
   fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

end MatchedPairDefs

/-! ### 2. Bicrossed Products of Jordan Algebras -/

section BicrossedMul

variable {R A V : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalNonAssocCommRing V] [Module R V] [IsScalarTower R V V] [SMulCommClass R V V]

/-- The bicrossed product `R`-bilinear multiplication on `A × V` associated to `actR` and `actL`:
`(a, x) ∘ (b, y) = (a * b + x ▷ b + y ▷ a, x ◁ b + y ◁ a + x * y)`. -/
def bicrossedMul (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A) :
    (A × V) →ₗ[R] (A × V) →ₗ[R] (A × V) where
  toFun u :=
    { toFun := fun v ↦
        (u.1 * v.1 + actL u.2 v.1 + actL v.2 u.1,
         actR u.2 v.1 + actR v.2 u.1 + u.2 * v.2)
      map_add' := fun v₁ v₂ ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add, LinearMap.add_apply] <;>
          abel
      map_smul' := fun c v ↦ by
        ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, mul_smul_comm, map_smul,
            LinearMap.smul_apply, smul_add] }
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro v
    ext <;> simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, LinearMap.coe_mk,
      AddHom.coe_mk, add_mul, map_add] <;> abel
  map_smul' c u := by
    apply LinearMap.ext; intro v
    ext <;>
      simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, LinearMap.smul_apply,
        LinearMap.coe_mk, AddHom.coe_mk, smul_mul_assoc, map_smul, smul_add]

/-- Definitional unfolding of `CommJordan.bicrossedMul`. -/
theorem bicrossedMul_def (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (a b : A) (x y : V) :
    bicrossedMul actR actL (a, x) (b, y) =
      (a * b + actL x b + actL y a, actR x b + actR y a + x * y) :=
  rfl

/-- Componentwise evaluation of `CommJordan.bicrossedMul`. -/
@[simp, grind =]
theorem bicrossedMul_apply (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (u v : A × V) :
    bicrossedMul actR actL u v =
      (u.1 * v.1 + actL u.2 v.1 + actL v.2 u.1,
       actR u.2 v.1 + actR v.2 u.1 + u.2 * v.2) :=
  rfl

/-- Commutativity of `CommJordan.bicrossedMul`. -/
theorem bicrossedMul_comm (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A)
    (u v : A × V) :
    bicrossedMul actR actL u v = bicrossedMul actR actL v u := by
  ext <;> simp only [bicrossedMul_apply, mul_comm] <;> abel

end BicrossedMul

/-- Type wrapper equipping `A × V` with the bicrossed product multiplication
`(a, x) ∘ (b, y) = (a * b + x ▷ b + y ▷ a, x ◁ b + y ◁ a + x * y)`, avoiding diamond conflicts
with `Prod.instMul`. -/
@[ext]
structure Bicrossed {R A V : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing A] [Module R A]
    [NonUnitalNonAssocCommRing V] [Module R V]
    (actR : V →ₗ[R] A →ₗ[R] V) (actL : V →ₗ[R] A →ₗ[R] A) where
  /-- Component in `A`. -/
  fst : A
  /-- Component in `V`. -/
  snd : V

namespace Bicrossed

section AlgebraicInstances

variable {R A V : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing V] [Module R V]
  {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}

/-- Zero element `⟨0, 0⟩` of `Bicrossed actR actL`. -/
instance : Zero (Bicrossed actR actL) := ⟨⟨0, 0⟩⟩

/-- Default inhabited element `0` of `Bicrossed actR actL`. -/
instance : Inhabited (Bicrossed actR actL) := ⟨0⟩

/-- Componentwise addition on `Bicrossed actR actL`. -/
instance : Add (Bicrossed actR actL) := ⟨fun u v ↦ ⟨u.fst + v.fst, u.snd + v.snd⟩⟩

/-- Componentwise negation on `Bicrossed actR actL`. -/
instance : Neg (Bicrossed actR actL) := ⟨fun u ↦ ⟨-u.fst, -u.snd⟩⟩

/-- Componentwise subtraction on `Bicrossed actR actL`. -/
instance : Sub (Bicrossed actR actL) := ⟨fun u v ↦ ⟨u.fst - v.fst, u.snd - v.snd⟩⟩

/-- Componentwise scalar multiplication by `S` acting on `A` and `V`. -/
instance {S : Type*} [SMul S A] [SMul S V] : SMul S (Bicrossed actR actL) :=
  ⟨fun s u ↦ ⟨s • u.fst, s • u.snd⟩⟩

/-- Bicrossed product multiplication on `Bicrossed actR actL`. -/
instance : Mul (Bicrossed actR actL) :=
  ⟨fun u v ↦
    ⟨u.fst * v.fst + actL u.snd v.fst + actL v.snd u.fst,
     actR u.snd v.fst + actR v.snd u.fst + u.snd * v.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : Bicrossed actR actL).fst = 0 := rfl

@[simp, grind =] theorem zero_snd : (0 : Bicrossed actR actL).snd = 0 := rfl

@[simp, grind =] theorem add_fst (u v : Bicrossed actR actL) :
    (u + v).fst = u.fst + v.fst := rfl

@[simp, grind =] theorem add_snd (u v : Bicrossed actR actL) :
    (u + v).snd = u.snd + v.snd := rfl

@[simp, grind =] theorem neg_fst (u : Bicrossed actR actL) : (-u).fst = -u.fst := rfl

@[simp, grind =] theorem neg_snd (u : Bicrossed actR actL) : (-u).snd = -u.snd := rfl

@[simp, grind =] theorem sub_fst (u v : Bicrossed actR actL) :
    (u - v).fst = u.fst - v.fst := rfl

@[simp, grind =] theorem sub_snd (u v : Bicrossed actR actL) :
    (u - v).snd = u.snd - v.snd := rfl

@[simp, grind =] theorem smul_fst {S : Type*} [SMul S A] [SMul S V] (s : S)
    (u : Bicrossed actR actL) : (s • u).fst = s • u.fst := rfl

@[simp, grind =] theorem smul_snd {S : Type*} [SMul S A] [SMul S V] (s : S)
    (u : Bicrossed actR actL) : (s • u).snd = s • u.snd := rfl

@[simp, grind =] theorem mul_fst (u v : Bicrossed actR actL) :
    (u * v).fst = u.fst * v.fst + actL u.snd v.fst + actL v.snd u.fst := rfl

@[simp, grind =] theorem mul_snd (u v : Bicrossed actR actL) :
    (u * v).snd = actR u.snd v.fst + actR v.snd u.fst + u.snd * v.snd := rfl

section RingAndModule

/-- Commutative nonassociative ring structure on `Bicrossed actR actL` with diamond-free
`nsmul`/`zsmul`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (Bicrossed actR actL) where
  add_assoc _ _ _ := Bicrossed.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Bicrossed.ext (zero_add _) (zero_add _)
  add_zero _ := Bicrossed.ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero x := Bicrossed.ext (zero_nsmul x.fst) (zero_nsmul x.snd)
  nsmul_succ n x := Bicrossed.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  zsmul := (· • ·)
  zsmul_zero' x :=
    Bicrossed.ext (SubNegMonoid.zsmul_zero' x.fst) (SubNegMonoid.zsmul_zero' x.snd)
  zsmul_succ' n x :=
    Bicrossed.ext (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x :=
    Bicrossed.ext (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  neg_add_cancel _ := Bicrossed.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Bicrossed.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := Bicrossed.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  left_distrib _ _ _ := by ext <;> simp [mul_add, map_add] <;> abel
  right_distrib _ _ _ := by ext <;> simp [add_mul, map_add] <;> abel
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp [mul_comm] <;> abel

/-- Componentwise `R`-module structure on `Bicrossed actR actL`. -/
instance instModule : Module R (Bicrossed actR actL) where
  one_smul _ := Bicrossed.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Bicrossed.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Bicrossed.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Bicrossed.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Bicrossed.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Bicrossed.ext (zero_smul _ _) (zero_smul _ _)

variable (actR actL) in
/-- Canonical `R`-linear isomorphism `Bicrossed actR actL ≃ₗ[R] A × V`. -/
def toProdEquiv : Bicrossed actR actL ≃ₗ[R] A × V where
  toFun u := (u.fst, u.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem toProdEquiv_apply (u : Bicrossed actR actL) :
    toProdEquiv actR actL u = (u.fst, u.snd) := rfl

@[simp, grind =] theorem toProdEquiv_symm_fst (p : A × V) :
    ((toProdEquiv actR actL).symm p).fst = p.1 := rfl

@[simp, grind =] theorem toProdEquiv_symm_snd (p : A × V) :
    ((toProdEquiv actR actL).symm p).snd = p.2 := rfl

section ScalarTower

variable [IsScalarTower R A A] [SMulCommClass R A A]
  [IsScalarTower R V V] [SMulCommClass R V V]

/-- Left scalar associativity for `Bicrossed actR actL` over `R`. -/
instance instIsScalarTower :
    IsScalarTower R (Bicrossed actR actL) (Bicrossed actR actL) where
  smul_assoc _ _ _ := by ext <;> simp [smul_mul_assoc, map_smul, smul_add]

/-- Right scalar commutativity for `Bicrossed actR actL` over `R`. -/
instance instSMulCommClass :
    SMulCommClass R (Bicrossed actR actL) (Bicrossed actR actL) where
  smul_comm _ _ _ := by ext <;> simp [mul_smul_comm, map_smul, smul_add]

/-- Compatibility between `Bicrossed` multiplication and `bicrossedMul`. -/
theorem toProdEquiv_mul (u v : Bicrossed actR actL) :
    toProdEquiv actR actL (u * v) =
      bicrossedMul actR actL (toProdEquiv actR actL u) (toProdEquiv actR actL v) :=
  rfl

end ScalarTower

variable (actR actL) in
/-- Canonical embedding `A →ₙₐ[R] Bicrossed actR actL`, `a ↦ (a, 0)`. -/
def inl : A →ₙₐ[R] Bicrossed actR actL where
  toFun a := ⟨a, 0⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

variable (actR actL) in
/-- Canonical embedding `V →ₙₐ[R] Bicrossed actR actL`, `x ↦ (0, x)`. -/
def inr : V →ₙₐ[R] Bicrossed actR actL where
  toFun x := ⟨0, x⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

@[simp, grind =] theorem inl_fst (a : A) : (inl actR actL a).fst = a := rfl

@[simp, grind =] theorem inl_snd (a : A) : (inl actR actL a).snd = 0 := rfl

@[simp, grind =] theorem inr_fst (x : V) : (inr actR actL x).fst = 0 := rfl

@[simp, grind =] theorem inr_snd (x : V) : (inr actR actL x).snd = x := rfl

/-- Injectivity of the left inclusion `inl`. -/
theorem inl_injective : Function.Injective (inl actR actL) :=
  fun _ _ h ↦ congrArg fst h

/-- Injectivity of the right inclusion `inr`. -/
theorem inr_injective : Function.Injective (inr actR actL) :=
  fun _ _ h ↦ congrArg snd h

/-- Mixed product `inl a * inr x = (x ▷ a, x ◁ a)` in `Bicrossed`. -/
@[simp, grind =]
theorem inl_mul_inr (a : A) (x : V) :
    inl actR actL a * inr actR actL x = ⟨actL x a, actR x a⟩ := by
  ext <;> simp

/-- Mixed product `inr x * inl a = (x ▷ a, x ◁ a)` in `Bicrossed`. -/
@[simp, grind =]
theorem inr_mul_inl (x : V) (a : A) :
    inr actR actL x * inl actR actL a = ⟨actL x a, actR x a⟩ := by
  ext <;> simp

/-- Every element `u` of `A ⋈ V` decomposes as `inl u.fst + inr u.snd`. -/
theorem eq_inl_add_inr (u : Bicrossed actR actL) :
    u = inl actR actL u.fst + inr actR actL u.snd := by
  ext <;> simp

/-- `LinearMap.range (inl : A →ₗ[R] A ⋈ V)` and `LinearMap.range (inr : V →ₗ[R] A ⋈ V)` are
complementary `R`-submodules. -/
theorem isCompl_range_inl_range_inr :
    IsCompl (LinearMap.range (inl actR actL : A →ₗ[R] Bicrossed actR actL))
      (LinearMap.range (inr actR actL : V →ₗ[R] Bicrossed actR actL)) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · ext u
    simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.coe_ofClass, Submodule.mem_bot]
    refine ⟨fun ⟨⟨a, ha⟩, ⟨x, hx⟩⟩ ↦ ?_, fun hu ↦ ⟨⟨0, by simp [hu]⟩, ⟨0, by simp [hu]⟩⟩⟩
    ext <;> [rw [← hx]; rw [← ha]] <;> simp
  · ext u
    simp only [Submodule.mem_top, iff_true]
    exact (eq_inl_add_inr u).symm ▸ Submodule.add_mem_sup ⟨u.fst, rfl⟩ ⟨u.snd, rfl⟩

end RingAndModule

end AlgebraicInstances

end Bicrossed

/-! ### 3. Matched Pair Theorem for Bicrossed Products -/

private lemma jordan_sq_mul_mul_assoc {A : Type*} [NonUnitalNonAssocCommRing A] [IsCommJordan A]
    (a b : A) : a * a * b * a = a * a * (b * a) := by
  rw [mul_comm (a * a) b, mul_comm _ a, ← IsCommJordan.lmul_comm_rmul_rmul a b,
    mul_comm (a * b) (a * a), mul_comm a b]

section BicrossedTheorem

variable {R A V : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A] [IsCommJordan A]
  [NonUnitalNonAssocCommRing V] [Module R V] [IsCommJordan V]
  {actR : V →ₗ[R] A →ₗ[R] V} {actL : V →ₗ[R] A →ₗ[R] A}

omit [IsCommJordan V] in
private theorem bicrossed_jordan_fst_b0 (h : IsMatchedPair actR actL)
    (a b : A) (x : V) :
    ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * ⟨b, 0⟩ * ⟨a, x⟩).fst =
      ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * (⟨b, 0⟩ * ⟨a, x⟩)).fst := by
  have hcomb : (a * a * b * a - a * a * (b * a)) +
      (actL x (actL (x * x) b) - actL (x * x) (actL x b)) +
      (((2 : R) • (actL x a * b * a + actL (actR x a) b * a +
          actL (actR (actR x a) b) a + actL x (actL x a * b) + actL x (actL (actR x a) b)) +
        actL (x * x) b * a + actL (actR (x * x) b) a + actL x (a * a * b)) -
       ((2 : R) • (actL x a * (a * b) + actL (actR x a) (b * a) + actL x a * actL x b +
          actL (actR x b) (actL x a) + actL (actR x a) (actL x b)) +
        actL (x * x) (b * a) + actL (actR x b) (a * a) + a * a * actL x b)) = 0 := by
    rw [sub_eq_zero.mpr (jordan_sq_mul_mul_assoc a b),
      sub_eq_zero.mpr (h.leftAction x b), sub_eq_zero.mpr (h.mp6 a b x), add_zero, add_zero]
  simp only [two_smul] at hcomb
  simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, mul_add, add_mul, map_add,
    LinearMap.add_apply, map_zero, LinearMap.zero_apply, zero_mul, mul_zero,
    add_zero, zero_add]
  apply eq_of_sub_eq_zero
  rw [← hcomb]
  simp only [mul_comm b a]
  abel

omit [IsCommJordan A] [IsCommJordan V] in
private theorem bicrossed_jordan_snd_b0 (h : IsMatchedPair actR actL)
    (a b : A) (x : V) :
    ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * ⟨b, 0⟩ * ⟨a, x⟩).snd =
      ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * (⟨b, 0⟩ * ⟨a, x⟩)).snd := by
  have hcomb : (actR x (actL (x * x) b) + actR (x * x) b * x -
        (actR (x * x) (actL x b) + x * x * actR x b)) +
      (((2 : R) • (actR (actR (actR x a) b) a + actR x (actL x a * b) +
          actR x (actL (actR x a) b) + actR (actR x a) b * x) +
        actR (actR (x * x) b) a + actR x (b * (a * a))) -
       ((2 : R) • (actR (actR x a) (b * a) + actR (actR x a) (actL x b) +
          actR (actR x b) (actL x a) + actR x a * actR x b) +
        actR (x * x) (b * a) + actR (actR x b) (a * a))) = 0 := by
    rw [sub_eq_zero.mpr (h.mp2 b x), sub_eq_zero.mpr (h.mp3 a b x), add_zero]
  simp only [two_smul] at hcomb
  simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, add_mul, map_add, LinearMap.add_apply,
    map_zero, LinearMap.zero_apply, zero_mul, mul_zero, add_zero, zero_add]
  apply eq_of_sub_eq_zero
  rw [← hcomb]
  simp only [mul_comm b (a * a)]
  abel

omit [IsCommJordan A] [IsCommJordan V] in
private theorem bicrossed_jordan_fst_y0 (h : IsMatchedPair actR actL)
    (a : A) (x y : V) :
    ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * ⟨0, y⟩ * ⟨a, x⟩).fst =
      ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * (⟨0, y⟩ * ⟨a, x⟩)).fst := by
  have hcomb : (a * actL y (a * a) + actL (actR y (a * a)) a -
        (a * a * actL y a + actL (actR y a) (a * a))) +
      (((2 : R) • (actL y (actL x a) * a + actL x (actL y (actL x a)) +
          actL (actR y (actL x a)) a + actL (actR x a * y) a) +
        actL (x * x * y) a + actL x (actL y (a * a))) -
       ((2 : R) • (actL y a * actL x a + actL (x * y) (actL x a) +
          actL (actR y a) (actL x a) + actL (actR x a) (actL y a)) +
        actL (x * x) (actL y a) + actL (x * y) (a * a))) = 0 := by
    rw [sub_eq_zero.mpr (h.mp1 a y), sub_eq_zero.mpr (h.mp4 a x y), add_zero]
  simp only [two_smul] at hcomb
  simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, add_mul, map_add, LinearMap.add_apply,
    map_zero, zero_mul, mul_zero, add_zero, zero_add]
  apply eq_of_sub_eq_zero
  rw [← hcomb]
  simp only [mul_comm (actL y (a * a)) a, mul_comm (actL x a) (actL y a),
    mul_comm (actR x a) y, mul_comm y x]
  abel

omit [IsCommJordan A] in
private theorem bicrossed_jordan_snd_y0 (h : IsMatchedPair actR actL)
    (a : A) (x y : V) :
    ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * ⟨0, y⟩ * ⟨a, x⟩).snd =
      ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * (⟨0, y⟩ * ⟨a, x⟩)).snd := by
  have hcomb : (x * x * y * x - x * x * (y * x)) +
      (actR (actR y (a * a)) a - actR (actR y a) (a * a)) +
      (((2 : R) • (actR (actR y (actL x a)) a + actR (actR x a * y) a +
          actR x (actL y (actL x a)) + actR y (actL x a) * x + actR x a * y * x) +
        actR (x * x * y) a + actR x (actL y (a * a)) + actR y (a * a) * x) -
       ((2 : R) • (actR (actR x a) (actL y a) + actR (actR y a) (actL x a) +
          actR (x * y) (actL x a) + actR x a * (x * y) + actR x a * actR y a) +
        actR (x * x) (actL y a) + actR (x * y) (a * a) + x * x * actR y a)) = 0 := by
    rw [sub_eq_zero.mpr (jordan_sq_mul_mul_assoc x y),
      sub_eq_zero.mpr (h.rightAction y a), sub_eq_zero.mpr (h.mp5 a x y), add_zero, add_zero]
  simp only [two_smul] at hcomb
  simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, mul_add, add_mul, map_add,
    LinearMap.add_apply, map_zero, zero_mul, mul_zero, add_zero, zero_add]
  apply eq_of_sub_eq_zero
  rw [← hcomb]
  simp only [mul_comm (actR y (a * a)) x, mul_comm (x * x) (actR y a),
    mul_comm (actR x a) y, mul_comm (actR y (actL x a)) x, mul_comm (y * actR x a) x,
    mul_comm y x]
  abel

/-- Any matched pair `(actR, actL)` of Jordan algebras equips `Bicrossed actR actL` with a
commutative Jordan algebra structure. -/
theorem IsMatchedPair.isCommJordan_bicrossed (h : IsMatchedPair actR actL) :
    IsCommJordan (Bicrossed actR actL) where
  lmul_comm_rmul_rmul u v := by
    rcases u with ⟨a, x⟩
    rcases v with ⟨b, y⟩
    have h1 : (⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * ⟨b, y⟩ * ⟨a, x⟩ =
        (⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * (⟨b, y⟩ * ⟨a, x⟩) := by
      have hv : (⟨b, y⟩ : Bicrossed actR actL) = ⟨b, 0⟩ + ⟨0, y⟩ := by ext <;> simp
      rw [hv, mul_add, add_mul, add_mul, mul_add]
      congr 1 <;> exact Bicrossed.ext
        (by first | exact bicrossed_jordan_fst_b0 h a b x | exact bicrossed_jordan_fst_y0 h a x y)
        (by first | exact bicrossed_jordan_snd_b0 h a b x | exact bicrossed_jordan_snd_y0 h a x y)
    rw [mul_comm (⟨a, x⟩ : Bicrossed actR actL) ⟨b, y⟩,
      mul_comm (⟨b, y⟩ * ⟨a, x⟩ : Bicrossed actR actL) (⟨a, x⟩ * ⟨a, x⟩),
      mul_comm (⟨b, y⟩ : Bicrossed actR actL) (⟨a, x⟩ * ⟨a, x⟩),
      mul_comm (⟨a, x⟩ : Bicrossed actR actL) ((⟨a, x⟩ * ⟨a, x⟩) * ⟨b, y⟩)]
    exact h1.symm

/-- Automatic `IsCommJordan` instance on `Bicrossed actR actL` under
`[Fact (IsMatchedPair actR actL)]`. -/
instance [hMP : Fact (IsMatchedPair actR actL)] : IsCommJordan (Bicrossed actR actL) :=
  hMP.out.isCommJordan_bicrossed

/-- **Bicrossed product theorem**: `Bicrossed actR actL` is a commutative Jordan algebra if and
only if `(A, V, actR, actL)` is a matched pair of Jordan algebras. -/
theorem isMatchedPair_iff_isCommJordan_bicrossed :
    IsMatchedPair actR actL ↔ IsCommJordan (Bicrossed actR actL) := by
  refine ⟨fun h ↦ h.isCommJordan_bicrossed, fun hJ ↦ ?_⟩
  have hj (a b : A) (x y : V) :
      ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * ⟨b, y⟩) * ⟨a, x⟩ =
        (⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * (⟨b, y⟩ * ⟨a, x⟩) := by
    have h := hJ.lmul_comm_rmul_rmul ⟨a, x⟩ ⟨b, y⟩
    rw [mul_comm ((⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) * ⟨b, y⟩) ⟨a, x⟩,
      mul_comm (⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) ⟨b, y⟩,
      mul_comm (⟨a, x⟩ * ⟨a, x⟩ : Bicrossed actR actL) (⟨b, y⟩ * ⟨a, x⟩),
      mul_comm (⟨b, y⟩ : Bicrossed actR actL) ⟨a, x⟩]
    exact h.symm
  have hfst (a b : A) (x y : V) := congrArg Bicrossed.fst (hj a b x y)
  have hsnd (a b : A) (x y : V) := congrArg Bicrossed.snd (hj a b x y)
  have hRight : IsRightAction actR := fun x a ↦ by
    have h0 := hsnd a 0 0 x
    simpa [Bicrossed.mul_fst, Bicrossed.mul_snd] using h0
  have hLeft : IsLeftAction actL := fun x b ↦ by
    have h0 := hfst 0 b x 0
    simpa [Bicrossed.mul_fst, Bicrossed.mul_snd] using h0
  have h1 : ∀ (a : A) (x : V),
      a * actL x (a * a) + actL (actR x (a * a)) a =
        a * a * actL x a + actL (actR x a) (a * a) := fun a x ↦ by
    have h0 := hfst a 0 0 x
    simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, zero_mul, mul_zero, map_zero,
      LinearMap.zero_apply, add_zero, zero_add] at h0
    rwa [mul_comm (actL x (a * a)) a] at h0
  have h2 : ∀ (b : A) (x : V),
      actR x (actL (x * x) b) + actR (x * x) b * x =
        actR (x * x) (actL x b) + x * x * actR x b := fun b x ↦ by
    have h0 := hsnd 0 b x 0
    simpa [Bicrossed.mul_fst, Bicrossed.mul_snd] using h0
  refine ⟨hRight, hLeft, h1, h2, ?_, ?_, ?_, ?_⟩
  · intro a b x
    have h0 := hsnd a b x 0
    simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, add_mul, map_add,
      LinearMap.add_apply, map_zero, LinearMap.zero_apply, zero_mul, mul_zero,
      add_zero, zero_add, two_smul] at h0 ⊢
    have hsum := congrArg₂ (· + ·) (sub_eq_zero.mpr h0) (sub_eq_zero.mpr (h2 b x).symm)
    rw [add_zero] at hsum
    apply eq_of_sub_eq_zero
    rw [← hsum]
    simp only [mul_comm b (a * a)]
    abel
  · intro a x y
    have h0 := hfst a 0 x y
    simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, add_mul, map_add,
      LinearMap.add_apply, map_zero, zero_mul, mul_zero,
      add_zero, zero_add, two_smul] at h0 ⊢
    have hsum := congrArg₂ (· + ·) (sub_eq_zero.mpr h0) (sub_eq_zero.mpr (h1 a y).symm)
    rw [add_zero] at hsum
    apply eq_of_sub_eq_zero
    rw [← hsum]
    simp only [mul_comm (actL y (a * a)) a, mul_comm (actL x a) (actL y a),
      mul_comm (actR x a) y, mul_comm y x]
    abel
  · intro a x y
    have h0 := hsnd a 0 x y
    have hV := jordan_sq_mul_mul_assoc x y
    simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, mul_add, add_mul, map_add,
      LinearMap.add_apply, map_zero, zero_mul, mul_zero,
      add_zero, zero_add, two_smul] at h0 ⊢
    have hsum := congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (sub_eq_zero.mpr h0) (sub_eq_zero.mpr hV.symm))
      (sub_eq_zero.mpr (hRight y a).symm)
    rw [add_zero, add_zero] at hsum
    apply eq_of_sub_eq_zero
    rw [← hsum]
    simp only [mul_comm (actR y (a * a)) x, mul_comm (x * x) (actR y a),
      mul_comm (actR x a) y, mul_comm (actR y (actL x a)) x, mul_comm (y * actR x a) x,
      mul_comm y x]
    abel
  · intro a b x
    have h0 := hfst a b x 0
    have hA := jordan_sq_mul_mul_assoc a b
    simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, mul_add, add_mul, map_add,
      LinearMap.add_apply, map_zero, LinearMap.zero_apply, zero_mul, mul_zero,
      add_zero, zero_add, two_smul] at h0 ⊢
    have hsum := congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (sub_eq_zero.mpr h0) (sub_eq_zero.mpr hA.symm))
      (sub_eq_zero.mpr (hLeft x b).symm)
    rw [add_zero, add_zero] at hsum
    apply eq_of_sub_eq_zero
    rw [← hsum]
    simp only [mul_comm b a]
    abel

end BicrossedTheorem

/-! ### 4. Semidirect Products and Null Split Extensions -/

section Semidirect

variable {R A V : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing V] [Module R V]

/-- A bilinear map `actL : V →ₗ[R] A →ₗ[R] A` defines a *left semidirect product*
`A ⋉ V` (`Bicrossed 0 actL`) when `actL` is a left action of `V` on `A` satisfying `(L1)`–`(L3)`. -/
def IsLeftSemidirectPair (actL : V →ₗ[R] A →ₗ[R] A) : Prop :=
  IsLeftAction actL ∧
  (∀ (a : A) (x : V), a * actL x (a * a) = a * a * actL x a) ∧
  (∀ (a : A) (x y : V),
    (2 : R) • (actL y (actL x a) * a - actL y a * actL x a +
        actL x (actL y (actL x a)) - actL (x * y) (actL x a)) =
      actL (x * x) (actL y a) - actL (x * x * y) a +
        actL (x * y) (a * a) - actL x (actL y (a * a))) ∧
  (∀ (a b : A) (x : V),
    (2 : R) • (actL x a * b * a - actL x a * (a * b) +
        actL x (actL x a * b) - actL x a * actL x b) =
      actL (x * x) (b * a) - actL (x * x) b * a +
        a * a * actL x b - actL x (a * a * b))

/-- Definitional unfolding of `CommJordan.IsLeftSemidirectPair`. -/
theorem isLeftSemidirectPair_def (actL : V →ₗ[R] A →ₗ[R] A) :
    IsLeftSemidirectPair actL =
      (IsLeftAction actL ∧
       (∀ (a : A) (x : V), a * actL x (a * a) = a * a * actL x a) ∧
       (∀ (a : A) (x y : V),
         (2 : R) • (actL y (actL x a) * a - actL y a * actL x a +
             actL x (actL y (actL x a)) - actL (x * y) (actL x a)) =
           actL (x * x) (actL y a) - actL (x * x * y) a +
             actL (x * y) (a * a) - actL x (actL y (a * a))) ∧
       (∀ (a b : A) (x : V),
         (2 : R) • (actL x a * b * a - actL x a * (a * b) +
             actL x (actL x a * b) - actL x a * actL x b) =
           actL (x * x) (b * a) - actL (x * x) b * a +
             a * a * actL x b - actL x (a * a * b))) :=
  rfl

/-- Characterization of `CommJordan.IsLeftSemidirectPair`. -/
@[simp, grind =]
theorem isLeftSemidirectPair_iff {actL : V →ₗ[R] A →ₗ[R] A} :
    IsLeftSemidirectPair actL ↔
      IsLeftAction actL ∧
      (∀ (a : A) (x : V), a * actL x (a * a) = a * a * actL x a) ∧
      (∀ (a : A) (x y : V),
        (2 : R) • (actL y (actL x a) * a - actL y a * actL x a +
            actL x (actL y (actL x a)) - actL (x * y) (actL x a)) =
          actL (x * x) (actL y a) - actL (x * x * y) a +
            actL (x * y) (a * a) - actL x (actL y (a * a))) ∧
      (∀ (a b : A) (x : V),
        (2 : R) • (actL x a * b * a - actL x a * (a * b) +
            actL x (actL x a * b) - actL x a * actL x b) =
          actL (x * x) (b * a) - actL (x * x) b * a +
            a * a * actL x b - actL x (a * a * b)) :=
  Iff.rfl

/-- A left semidirect pair `actL` is equivalent to a matched pair `(0, actL)`. -/
theorem isLeftSemidirectPair_iff_isMatchedPair_zero (actL : V →ₗ[R] A →ₗ[R] A) :
    IsLeftSemidirectPair actL ↔ IsMatchedPair (0 : V →ₗ[R] A →ₗ[R] V) actL := by
  simp only [isLeftSemidirectPair_iff, isMatchedPair_iff, isRightAction_zero,
    LinearMap.zero_apply, map_zero, add_zero, zero_mul, mul_zero, smul_zero,
    forall_const, true_and]
  refine ⟨fun ⟨hL, hl1, hl2, hl3⟩ ↦ ⟨hL, hl1, fun a x y ↦ ?_, fun a b x ↦ ?_⟩,
    fun ⟨hL, hm1, hm4, hm6⟩ ↦ ⟨hL, hm1, fun a x y ↦ ?_, fun a b x ↦ ?_⟩⟩
  · have h := congrArg (fun z ↦ z + actL (x * x * y) a + actL x (actL y (a * a)) +
        (2 : R) • (actL y a * actL x a + actL (x * y) (actL x a))) (hl2 a x y)
    simp only [smul_sub, smul_add] at h ⊢
    have heq := sub_eq_zero.mpr h
    rw [← sub_eq_zero, ← heq]
    abel
  · have h := congrArg (fun z ↦ z + actL (x * x) b * a + actL x (a * a * b) +
        (2 : R) • (actL x a * (a * b) + actL x a * actL x b)) (hl3 a b x)
    simp only [smul_sub, smul_add] at h ⊢
    have heq := sub_eq_zero.mpr h
    rw [← sub_eq_zero, ← heq]
    abel
  · have heq := sub_eq_zero.mpr (hm4 a x y)
    simp only [smul_sub, smul_add] at heq ⊢
    rw [← sub_eq_zero, ← heq]
    abel
  · have heq := sub_eq_zero.mpr (hm6 a b x)
    simp only [smul_sub, smul_add] at heq ⊢
    rw [← sub_eq_zero, ← heq]
    abel

/-- `Bicrossed 0 actL` is a commutative Jordan algebra if and only if `actL` satisfies
`IsLeftSemidirectPair actL`. -/
theorem isLeftSemidirectPair_iff_isCommJordan [IsCommJordan A] [IsCommJordan V]
    (actL : V →ₗ[R] A →ₗ[R] A) :
    IsLeftSemidirectPair actL ↔ IsCommJordan (Bicrossed (0 : V →ₗ[R] A →ₗ[R] V) actL) :=
  (isLeftSemidirectPair_iff_isMatchedPair_zero actL).trans
    isMatchedPair_iff_isCommJordan_bicrossed

/-- A bilinear map `actR : V →ₗ[R] A →ₗ[R] V` defines a *right semidirect product* `A ⋊ V`
(`Bicrossed actR 0`) when `actR` is a right action of `A` on `V` satisfying `(R1)`–`(R3)`. -/
def IsRightSemidirectPair (actR : V →ₗ[R] A →ₗ[R] V) : Prop :=
  IsRightAction actR ∧
  (∀ (a : A) (x : V), x * actR (x * x) a = x * x * actR x a) ∧
  (∀ (a b : A) (x : V),
    (2 : R) • (actR (actR (actR x a) b) a - actR (actR x a) (b * a) +
        actR (actR x a) b * x - actR x a * actR x b) =
      actR (x * x) (b * a) - actR (actR (x * x) b) a +
        actR (actR x b) (a * a) - actR x (b * (a * a))) ∧
  (∀ (a : A) (x y : V),
    (2 : R) • (actR (actR x a * y) a - actR x a * actR y a +
        actR x a * y * x - actR x a * (x * y)) =
      actR (x * y) (a * a) - actR y (a * a) * x +
        x * x * actR y a - actR (x * x * y) a)

/-- Definitional unfolding of `CommJordan.IsRightSemidirectPair`. -/
theorem isRightSemidirectPair_def (actR : V →ₗ[R] A →ₗ[R] V) :
    IsRightSemidirectPair actR =
      (IsRightAction actR ∧
       (∀ (a : A) (x : V), x * actR (x * x) a = x * x * actR x a) ∧
       (∀ (a b : A) (x : V),
         (2 : R) • (actR (actR (actR x a) b) a - actR (actR x a) (b * a) +
             actR (actR x a) b * x - actR x a * actR x b) =
           actR (x * x) (b * a) - actR (actR (x * x) b) a +
             actR (actR x b) (a * a) - actR x (b * (a * a))) ∧
       (∀ (a : A) (x y : V),
         (2 : R) • (actR (actR x a * y) a - actR x a * actR y a +
             actR x a * y * x - actR x a * (x * y)) =
           actR (x * y) (a * a) - actR y (a * a) * x +
             x * x * actR y a - actR (x * x * y) a)) :=
  rfl

/-- Characterization of `CommJordan.IsRightSemidirectPair`. -/
@[simp, grind =]
theorem isRightSemidirectPair_iff {actR : V →ₗ[R] A →ₗ[R] V} :
    IsRightSemidirectPair actR ↔
      IsRightAction actR ∧
      (∀ (a : A) (x : V), x * actR (x * x) a = x * x * actR x a) ∧
      (∀ (a b : A) (x : V),
        (2 : R) • (actR (actR (actR x a) b) a - actR (actR x a) (b * a) +
            actR (actR x a) b * x - actR x a * actR x b) =
          actR (x * x) (b * a) - actR (actR (x * x) b) a +
            actR (actR x b) (a * a) - actR x (b * (a * a))) ∧
      (∀ (a : A) (x y : V),
        (2 : R) • (actR (actR x a * y) a - actR x a * actR y a +
            actR x a * y * x - actR x a * (x * y)) =
          actR (x * y) (a * a) - actR y (a * a) * x +
            x * x * actR y a - actR (x * x * y) a) :=
  Iff.rfl

/-- A right semidirect pair `actR` is equivalent to a matched pair `(actR, 0)`. -/
theorem isRightSemidirectPair_iff_isMatchedPair_zero (actR : V →ₗ[R] A →ₗ[R] V) :
    IsRightSemidirectPair actR ↔ IsMatchedPair actR (0 : V →ₗ[R] A →ₗ[R] A) := by
  simp only [isRightSemidirectPair_iff, isMatchedPair_iff, isLeftAction_zero,
    LinearMap.zero_apply, map_zero, add_zero, zero_add, zero_mul, mul_zero, smul_zero,
    forall_const, true_and, and_true]
  refine ⟨fun ⟨hR, hr1, hr2, hr3⟩ ↦ ⟨hR, fun a x ↦ ?_, fun a b x ↦ ?_, fun a x y ↦ ?_⟩,
    fun ⟨hR, hm2, hm3, hm5⟩ ↦ ⟨hR, fun a x ↦ ?_, fun a b x ↦ ?_, fun a x y ↦ ?_⟩⟩
  · rw [mul_comm (actR (x * x) a) x]; exact hr1 a x
  · have heq := sub_eq_zero.mpr (hr2 a b x)
    simp only [smul_sub, smul_add] at heq
    rw [← sub_eq_zero, ← heq]
    simp only [two_smul]
    abel
  · have heq := sub_eq_zero.mpr (hr3 a x y)
    simp only [smul_sub, smul_add] at heq
    rw [← sub_eq_zero, ← heq]
    simp only [two_smul]
    abel
  · rw [mul_comm x (actR (x * x) a)]; exact hm2 a x
  · have heq := sub_eq_zero.mpr (hm3 a b x)
    simp only [smul_sub, smul_add] at heq ⊢
    rw [← sub_eq_zero, ← heq]
    abel
  · have heq := sub_eq_zero.mpr (hm5 a x y)
    simp only [smul_sub, smul_add] at heq ⊢
    rw [← sub_eq_zero, ← heq]
    abel

/-- `Bicrossed actR 0` is a commutative Jordan algebra if and only if `actR` satisfies
`IsRightSemidirectPair actR`. -/
theorem isRightSemidirectPair_iff_isCommJordan [IsCommJordan A] [IsCommJordan V]
    (actR : V →ₗ[R] A →ₗ[R] V) :
    IsRightSemidirectPair actR ↔ IsCommJordan (Bicrossed actR (0 : V →ₗ[R] A →ₗ[R] A)) :=
  (isRightSemidirectPair_iff_isMatchedPair_zero actR).trans
    isMatchedPair_iff_isCommJordan_bicrossed

section NullSplitExtension

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Transports a right bilinear map `r : M →ₗ[R] A →ₗ[R] M` onto `Abelian M`. -/
def IsBimodule.abelianRightAction (r : M →ₗ[R] A →ₗ[R] M) :
    Abelian M →ₗ[R] A →ₗ[R] Abelian M where
  toFun x :=
    { toFun := fun a ↦ ⟨r x.val a⟩
      map_add' := fun _ _ ↦ Abelian.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Abelian.ext (map_smul _ _ _) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Abelian.ext (by simp)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Abelian.ext (by simp)

@[simp, grind =]
theorem IsBimodule.abelianRightAction_apply (r : M →ₗ[R] A →ₗ[R] M)
    (x : Abelian M) (a : A) :
    IsBimodule.abelianRightAction r x a = ⟨r x.val a⟩ :=
  rfl

/-- Every Jordan bimodule `(l, r)` over `A` yields a right semidirect pair on the abelian
Jordan algebra `Abelian M` (the null split extension). -/
theorem IsBimodule.isRightSemidirectPair_abelian
    {l : A →ₗ[R] M →ₗ[R] M} {r : M →ₗ[R] A →ₗ[R] M} (h : IsBimodule l r) :
    IsRightSemidirectPair (IsBimodule.abelianRightAction r) := by
  refine ⟨fun x a ↦ Abelian.ext (h.isRightAction x.val a),
    fun _ _ ↦ by simp, fun a b x ↦ Abelian.ext ?_, fun _ _ _ ↦ by simp⟩
  have hb := h.bim3 a b x.val
  simp only [Abelian.mul_eq_zero, map_zero, LinearMap.zero_apply, sub_zero,
    Abelian.smul_val, Abelian.sub_val, Abelian.add_val, Abelian.zero_val,
    IsBimodule.abelianRightAction_apply]
  rw [h.1, h.1, h.1, h.1, h.1, h.1, h.1, mul_comm b a, mul_comm b (a * a), two_smul]
  rw [two_smul] at hb
  rw [← sub_eq_zero]
  trans ((l (a * a * b) x.val - l (a * a) (l b x.val)) -
    ((l (a * b) (l a x.val) - l a (l b (l a x.val))) +
      (l (a * b) (l a x.val) - l a (l b (l a x.val)))))
  · abel
  · exact sub_eq_zero.mpr hb

/-- The null split extension `Bicrossed (IsBimodule.abelianRightAction r) 0` of a Jordan
algebra `A` by a Jordan bimodule `(l, r)` is a commutative Jordan algebra. -/
theorem IsBimodule.isCommJordan_nullSplitExt [IsCommJordan A]
    {l : A →ₗ[R] M →ₗ[R] M} {r : M →ₗ[R] A →ₗ[R] M} (h : IsBimodule l r) :
    IsCommJordan (Bicrossed (IsBimodule.abelianRightAction r) (0 : Abelian M →ₗ[R] A →ₗ[R] A)) :=
  (isRightSemidirectPair_iff_isCommJordan _).mp h.isRightSemidirectPair_abelian

end NullSplitExtension

end Semidirect

/-! ### 5. Split Monomorphisms and Right Semidirect Products -/

section SplitMonomorphism

variable {R A V : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing V] [Module R V]

/-- Canonical projection `Bicrossed actR 0 →ₙₐ[R] A` for a right semidirect product. -/
def Bicrossed.fstHomOfActLZero (actR : V →ₗ[R] A →ₗ[R] V) :
    Bicrossed actR (0 : V →ₗ[R] A →ₗ[R] A) →ₙₐ[R] A where
  toFun u := u.fst
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := by simp

@[simp, grind =]
theorem Bicrossed.fstHomOfActLZero_apply (actR : V →ₗ[R] A →ₗ[R] V)
    (u : Bicrossed actR (0 : V →ₗ[R] A →ₗ[R] A)) :
    Bicrossed.fstHomOfActLZero actR u = u.fst :=
  rfl

/-- The projection `Bicrossed.fstHomOfActLZero actR` splits `Bicrossed.inl actR 0`. -/
@[simp]
theorem Bicrossed.fstHomOfActLZero_comp_inl (actR : V →ₗ[R] A →ₗ[R] V) :
    (Bicrossed.fstHomOfActLZero actR).comp (Bicrossed.inl actR 0) = NonUnitalAlgHom.id R A := by
  ext a; rfl

/-- The kernel of `Bicrossed.fstHomOfActLZero actR` coincides with `LinearMap.range (inr actR 0)`
as sets. -/
theorem Bicrossed.ker_fstHomOfActLZero (actR : V →ₗ[R] A →ₗ[R] V) :
    (TwoSidedIdeal.ker (Bicrossed.fstHomOfActLZero actR) : Set (Bicrossed actR 0)) =
      (LinearMap.range (Bicrossed.inr actR (0 : V →ₗ[R] A →ₗ[R] A) :
        V →ₗ[R] Bicrossed actR 0) : Set (Bicrossed actR 0)) := by
  ext u
  simp only [SetLike.mem_coe, TwoSidedIdeal.mem_ker, Bicrossed.fstHomOfActLZero_apply,
    LinearMap.mem_range, LinearMap.coe_ofClass]
  exact ⟨fun h ↦ ⟨u.snd, Bicrossed.ext h.symm rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ rfl⟩

/-- `LinearMap.range (inr actR 0)` is a two-sided ideal submodule of `Bicrossed actR 0`. -/
theorem Bicrossed.isTwoSidedIdealSubmodule_range_inr_of_actL_zero
    (actR : V →ₗ[R] A →ₗ[R] V) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R
      (LinearMap.range (Bicrossed.inr actR (0 : V →ₗ[R] A →ₗ[R] A) :
        V →ₗ[R] Bicrossed actR 0)) := by
  have hL : NonAssocAlgebra.IsLeftIdealSubmodule R
      (LinearMap.range (Bicrossed.inr actR (0 : V →ₗ[R] A →ₗ[R] A) :
        V →ₗ[R] Bicrossed actR 0)) := by
    rintro u v ⟨x, rfl⟩
    exact ⟨actR x u.fst + u.snd * x, by ext <;> simp [add_comm]⟩
  exact ⟨hL, fun v hv u ↦ mul_comm v u ▸ hL u v hv⟩

end SplitMonomorphism

section SplitMonomorphismConverse

variable {R A E : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing A] [Module R A]
  [NonUnitalNonAssocCommRing E] [Module R E]

/-- Kernel of a non-unital `R`-algebra homomorphism `p : E →ₙₐ[R] A`, bundled as a
`NonUnitalSubalgebra R E`. -/
def _root_.NonUnitalAlgHom.kerSubalgebra (p : E →ₙₐ[R] A) : NonUnitalSubalgebra R E where
  carrier := {x : E | p x = 0}
  zero_mem' := map_zero p
  add_mem' hx hy := show p _ = 0 by rw [map_add, show p _ = 0 from hx, show p _ = 0 from hy,
    add_zero]
  mul_mem' hx _ := show p _ = 0 by rw [map_mul, show p _ = 0 from hx, zero_mul]
  smul_mem' r _ hx := show p _ = 0 by rw [map_smul, show p _ = 0 from hx, smul_zero]

@[simp, grind =]
theorem _root_.NonUnitalAlgHom.mem_kerSubalgebra_iff (p : E →ₙₐ[R] A) {x : E} :
    x ∈ p.kerSubalgebra ↔ p x = 0 :=
  Iff.rfl

section SplitAction

variable [IsScalarTower R E E] [SMulCommClass R E E]

/-- Right action of `A` on `p.kerSubalgebra` induced by a split monomorphism `(i, p)`:
`x ◁ a = x * i a`. -/
def _root_.NonUnitalAlgHom.splitRightAction (i : A →ₙₐ[R] E) (p : E →ₙₐ[R] A) :
    p.kerSubalgebra →ₗ[R] A →ₗ[R] p.kerSubalgebra where
  toFun x :=
    { toFun := fun a ↦ ⟨(x : E) * i a, by
        rw [NonUnitalAlgHom.mem_kerSubalgebra_iff, map_mul,
          (NonUnitalAlgHom.mem_kerSubalgebra_iff p).mp x.property, zero_mul]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [mul_smul_comm]) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp [add_mul])
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (by simp [smul_mul_assoc])

@[simp, grind =]
theorem _root_.NonUnitalAlgHom.splitRightAction_apply_coe (i : A →ₙₐ[R] E)
    (p : E →ₙₐ[R] A) (x : p.kerSubalgebra) (a : A) :
    ((NonUnitalAlgHom.splitRightAction i p x a : p.kerSubalgebra) : E) = (x : E) * i a :=
  rfl

/-- Canonical isomorphism `Bicrossed (NonUnitalAlgHom.splitRightAction i p) 0 ≃ₙₐ[R] E`
associated to a split monomorphism `i : A →ₙₐ[R] E` with retraction `p : E →ₙₐ[R] A`
satisfying `p.comp i = NonUnitalAlgHom.id R A`. -/
def _root_.NonUnitalAlgHom.splitEquivRightSemidirect (i : A →ₙₐ[R] E) (p : E →ₙₐ[R] A)
    (hsec : p.comp i = NonUnitalAlgHom.id R A) :
    Bicrossed (NonUnitalAlgHom.splitRightAction i p) (0 : p.kerSubalgebra →ₗ[R] A →ₗ[R] A)
      ≃ₙₐ[R] E where
  toFun u := i u.fst + u.snd
  invFun e :=
    ⟨p e, ⟨e - i (p e), by
      rw [NonUnitalAlgHom.mem_kerSubalgebra_iff, map_sub,
        show p (i (p e)) = p e from DFunLike.congr_fun hsec (p e), sub_self]⟩⟩
  left_inv u := by
    have hpu : p u.snd = 0 := (NonUnitalAlgHom.mem_kerSubalgebra_iff p).mp u.snd.property
    have hpi : p (i u.fst) = u.fst := DFunLike.congr_fun hsec u.fst
    ext <;> simp [hpu, hpi]
  right_inv e := by simp
  map_add' u v := by
    simp only [Bicrossed.add_fst, Bicrossed.add_snd, map_add, NonUnitalSubalgebra.coe_add]
    abel
  map_smul' r u := by
    simp only [Bicrossed.smul_fst, Bicrossed.smul_snd, map_smul, SetLike.val_smul, smul_add]
  map_mul' u v := by
    simp only [Bicrossed.mul_fst, Bicrossed.mul_snd, LinearMap.zero_apply, add_zero,
      map_mul, NonUnitalSubalgebra.coe_add, NonUnitalSubalgebra.coe_mul,
      NonUnitalAlgHom.splitRightAction_apply_coe, add_mul, mul_add]
    rw [mul_comm (i u.fst) (v.snd : E)]
    abel

@[simp, grind =]
theorem _root_.NonUnitalAlgHom.splitEquivRightSemidirect_apply (i : A →ₙₐ[R] E)
    (p : E →ₙₐ[R] A) (hsec : p.comp i = NonUnitalAlgHom.id R A)
    (u : Bicrossed (NonUnitalAlgHom.splitRightAction i p) 0) :
    NonUnitalAlgHom.splitEquivRightSemidirect i p hsec u = i u.fst + u.snd :=
  rfl

/-- For any split monomorphism `i : A →ₙₐ[R] E` with retraction `p : E →ₙₐ[R] A` into a
commutative Jordan `R`-algebra `E`, `splitRightAction i p` satisfies `IsRightSemidirectPair`. -/
theorem _root_.NonUnitalAlgHom.isRightSemidirectPair_splitRightAction
    [IsCommJordan A] [IsCommJordan E]
    (i : A →ₙₐ[R] E) (p : E →ₙₐ[R] A) (hsec : p.comp i = NonUnitalAlgHom.id R A) :
    IsRightSemidirectPair (NonUnitalAlgHom.splitRightAction i p) := by
  rw [isRightSemidirectPair_iff_isCommJordan]
  let e := NonUnitalAlgHom.splitEquivRightSemidirect i p hsec
  exact ⟨fun u v ↦ e.injective <| by
    simpa only [NonUnitalAlgEquiv.coe_toRingEquiv, map_mul] using
      IsCommJordan.lmul_comm_rmul_rmul (e u) (e v)⟩

end SplitAction

end SplitMonomorphismConverse

/-! ### 6. Positive and Negative Witnesses -/

section Witnesses

@[ext]
private structure Jordan3Rat where
  val : Fin 3 → ℚ

private instance : Zero Jordan3Rat := ⟨⟨0⟩⟩

private instance : Add Jordan3Rat := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance : Neg Jordan3Rat := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance : Sub Jordan3Rat := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance : SMul ℚ Jordan3Rat := ⟨fun r x ↦ ⟨r • x.val⟩⟩

private instance : Mul Jordan3Rat :=
  ⟨fun x y ↦ ⟨![x.val 0 * y.val 0, x.val 0 * y.val 1 + x.val 1 * y.val 0,
    (1 / 2 : ℚ) * (x.val 0 * y.val 2 + x.val 2 * y.val 0)]⟩⟩

@[simp] private theorem Jordan3Rat.zero_val (i : Fin 3) : (0 : Jordan3Rat).val i = 0 := rfl

@[simp] private theorem Jordan3Rat.add_val (x y : Jordan3Rat) (i : Fin 3) :
    (x + y).val i = x.val i + y.val i := rfl

@[simp] private theorem Jordan3Rat.smul_val (r : ℚ) (x : Jordan3Rat) (i : Fin 3) :
    (r • x).val i = r * x.val i := rfl

@[simp] private theorem Jordan3Rat.mul_val (x y : Jordan3Rat) :
    (x * y).val = ![x.val 0 * y.val 0, x.val 0 * y.val 1 + x.val 1 * y.val 0,
      (1 / 2 : ℚ) * (x.val 0 * y.val 2 + x.val 2 * y.val 0)] := rfl

private instance : AddCommGroup Jordan3Rat where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := Jordan3Rat.ext (add_assoc _ _ _)
  zero_add _ := Jordan3Rat.ext (zero_add _)
  add_zero _ := Jordan3Rat.ext (add_zero _)
  neg_add_cancel _ := Jordan3Rat.ext (neg_add_cancel _)
  add_comm _ _ := Jordan3Rat.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Jordan3Rat.ext (sub_eq_add_neg _ _)

private instance : NonUnitalNonAssocCommRing Jordan3Rat where
  __ := (inferInstance : AddCommGroup Jordan3Rat)
  left_distrib a b c := Jordan3Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring
  right_distrib a b c := Jordan3Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring
  zero_mul a := Jordan3Rat.ext <| funext fun i ↦ by fin_cases i <;> simp
  mul_zero a := Jordan3Rat.ext <| funext fun i ↦ by fin_cases i <;> simp
  mul_comm a b := Jordan3Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring

private instance : Module ℚ Jordan3Rat where
  one_smul _ := Jordan3Rat.ext (one_smul _ _)
  mul_smul _ _ _ := Jordan3Rat.ext (mul_smul _ _ _)
  smul_zero _ := Jordan3Rat.ext (smul_zero _)
  smul_add _ _ _ := Jordan3Rat.ext (smul_add _ _ _)
  add_smul _ _ _ := Jordan3Rat.ext (add_smul _ _ _)
  zero_smul x := Jordan3Rat.ext (zero_smul ℚ x.val)

private instance : IsScalarTower ℚ Jordan3Rat Jordan3Rat :=
  ⟨fun r x y ↦ Jordan3Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring⟩

private instance : SMulCommClass ℚ Jordan3Rat Jordan3Rat :=
  ⟨fun r x y ↦ Jordan3Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring⟩

private instance : IsCommJordan Jordan3Rat :=
  ⟨fun a b ↦ Jordan3Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring⟩

@[ext]
private structure Jordan2Rat where
  val : Fin 2 → ℚ

private instance : Zero Jordan2Rat := ⟨⟨0⟩⟩

private instance : Add Jordan2Rat := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

private instance : Neg Jordan2Rat := ⟨fun x ↦ ⟨-x.val⟩⟩

private instance : Sub Jordan2Rat := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

private instance : SMul ℚ Jordan2Rat := ⟨fun r x ↦ ⟨r • x.val⟩⟩

private instance : Mul Jordan2Rat :=
  ⟨fun x y ↦ ⟨![x.val 0 * y.val 0, (1 / 2 : ℚ) * (x.val 0 * y.val 1 + x.val 1 * y.val 0)]⟩⟩

@[simp] private theorem Jordan2Rat.zero_val (i : Fin 2) : (0 : Jordan2Rat).val i = 0 := rfl

@[simp] private theorem Jordan2Rat.add_val (x y : Jordan2Rat) (i : Fin 2) :
    (x + y).val i = x.val i + y.val i := rfl

@[simp] private theorem Jordan2Rat.smul_val (r : ℚ) (x : Jordan2Rat) (i : Fin 2) :
    (r • x).val i = r * x.val i := rfl

@[simp] private theorem Jordan2Rat.mul_val (x y : Jordan2Rat) :
    (x * y).val = ![x.val 0 * y.val 0, (1 / 2 : ℚ) * (x.val 0 * y.val 1 + x.val 1 * y.val 0)] :=
  rfl

private instance : AddCommGroup Jordan2Rat where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := Jordan2Rat.ext (add_assoc _ _ _)
  zero_add _ := Jordan2Rat.ext (zero_add _)
  add_zero _ := Jordan2Rat.ext (add_zero _)
  neg_add_cancel _ := Jordan2Rat.ext (neg_add_cancel _)
  add_comm _ _ := Jordan2Rat.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Jordan2Rat.ext (sub_eq_add_neg _ _)

private instance : NonUnitalNonAssocCommRing Jordan2Rat where
  __ := (inferInstance : AddCommGroup Jordan2Rat)
  left_distrib a b c := Jordan2Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring
  right_distrib a b c := Jordan2Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring
  zero_mul a := Jordan2Rat.ext <| funext fun i ↦ by fin_cases i <;> simp
  mul_zero a := Jordan2Rat.ext <| funext fun i ↦ by fin_cases i <;> simp
  mul_comm a b := Jordan2Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring

private instance : Module ℚ Jordan2Rat where
  one_smul _ := Jordan2Rat.ext (one_smul _ _)
  mul_smul _ _ _ := Jordan2Rat.ext (mul_smul _ _ _)
  smul_zero _ := Jordan2Rat.ext (smul_zero _)
  smul_add _ _ _ := Jordan2Rat.ext (smul_add _ _ _)
  add_smul _ _ _ := Jordan2Rat.ext (add_smul _ _ _)
  zero_smul x := Jordan2Rat.ext (zero_smul ℚ x.val)

private instance : IsScalarTower ℚ Jordan2Rat Jordan2Rat :=
  ⟨fun r x y ↦ Jordan2Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring⟩

private instance : SMulCommClass ℚ Jordan2Rat Jordan2Rat :=
  ⟨fun r x y ↦ Jordan2Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring⟩

private instance : IsCommJordan Jordan2Rat :=
  ⟨fun a b ↦ Jordan2Rat.ext <| funext fun i ↦ by fin_cases i <;> simp <;> ring⟩

/-- Positive `[Nontrivial]` witness: there exist non-abelian commutative Jordan `ℚ`-algebras
`A` and `V` carrying a matched pair with both `actR ≠ 0` and `actL ≠ 0`. -/
theorem exists_nonzero_isMatchedPair_rat :
    ∃ (A V : Type) (_ : NonUnitalNonAssocCommRing A) (_ : Module ℚ A)
      (_ : IsScalarTower ℚ A A) (_ : SMulCommClass ℚ A A) (_ : IsCommJordan A)
      (_ : NonUnitalNonAssocCommRing V) (_ : Module ℚ V)
      (_ : IsScalarTower ℚ V V) (_ : SMulCommClass ℚ V V) (_ : IsCommJordan V)
      (actR : V →ₗ[ℚ] A →ₗ[ℚ] V) (actL : V →ₗ[ℚ] A →ₗ[ℚ] A),
      (∃ a : A, a * a ≠ 0) ∧ (∃ x : V, x * x ≠ 0) ∧
      actR ≠ 0 ∧ actL ≠ 0 ∧ IsMatchedPair actR actL := by
  let actR : Jordan2Rat →ₗ[ℚ] Jordan3Rat →ₗ[ℚ] Jordan2Rat :=
    LinearMap.mk₂ ℚ (fun x a ↦ ⟨![0, (1 / 2 : ℚ) * (x.val 1 * a.val 0)]⟩)
      (fun _ _ _ ↦ Jordan2Rat.ext <| funext fun i ↦ by fin_cases i; (all_goals simp); ring)
      (fun _ _ _ ↦ Jordan2Rat.ext <| funext fun i ↦ by fin_cases i; (all_goals simp); ring)
      (fun _ _ _ ↦ Jordan2Rat.ext <| funext fun i ↦ by fin_cases i; (all_goals simp); ring)
      (fun _ _ _ ↦ Jordan2Rat.ext <| funext fun i ↦ by fin_cases i; (all_goals simp); ring)
  let actL : Jordan2Rat →ₗ[ℚ] Jordan3Rat →ₗ[ℚ] Jordan3Rat :=
    LinearMap.mk₂ ℚ (fun x a ↦ ⟨![0, 0, (1 / 2 : ℚ) * (x.val 0 * a.val 2)]⟩)
      (fun _ _ _ ↦ Jordan3Rat.ext <| funext fun i ↦ by fin_cases i; (all_goals simp); ring)
      (fun _ _ _ ↦ Jordan3Rat.ext <| funext fun i ↦ by fin_cases i; (all_goals simp); ring)
      (fun _ _ _ ↦ Jordan3Rat.ext <| funext fun i ↦ by fin_cases i; (all_goals simp); ring)
      (fun _ _ _ ↦ Jordan3Rat.ext <| funext fun i ↦ by fin_cases i; (all_goals simp); ring)
  have hRne : actR ≠ 0 := fun h ↦ by
    have hv := congrArg (fun f : Jordan2Rat →ₗ[ℚ] Jordan3Rat →ₗ[ℚ] Jordan2Rat ↦
      (f ⟨![0, 1]⟩ ⟨![1, 0, 0]⟩).val 1) h
    simp [actR] at hv
  have hLne : actL ≠ 0 := fun h ↦ by
    have hv := congrArg (fun f : Jordan2Rat →ₗ[ℚ] Jordan3Rat →ₗ[ℚ] Jordan3Rat ↦
      (f ⟨![1, 0]⟩ ⟨![0, 0, 1]⟩).val 2) h
    simp [actL] at hv
  have hMP : IsMatchedPair actR actL := by
    rw [isMatchedPair_iff]
    refine ⟨fun x a ↦ Jordan2Rat.ext <| funext fun i ↦ by
        fin_cases i; (all_goals simp [actR]); ring,
      fun x a ↦ Jordan3Rat.ext <| funext fun i ↦ by
        fin_cases i; (all_goals simp [actL]); ring,
      fun a x ↦ Jordan3Rat.ext <| funext fun i ↦ by
        fin_cases i; (all_goals simp [actR, actL]); ring,
      fun a x ↦ Jordan2Rat.ext <| funext fun i ↦ by
        fin_cases i; (all_goals simp [actR, actL]); ring,
      fun a b x ↦ Jordan2Rat.ext <| funext fun i ↦ by
        fin_cases i; (all_goals simp [actR, actL, two_smul]); ring,
      fun a x y ↦ Jordan3Rat.ext <| funext fun i ↦ by
        fin_cases i; (all_goals simp [actR, actL, two_smul]); ring,
      fun a x y ↦ Jordan2Rat.ext <| funext fun i ↦ by
        fin_cases i; (all_goals simp [actR, actL, two_smul]); ring,
      fun a b x ↦ Jordan3Rat.ext <| funext fun i ↦ by
        fin_cases i; (all_goals simp [actR, actL, two_smul]); ring⟩
  refine ⟨Jordan3Rat, Jordan2Rat, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    actR, actL, ⟨⟨![1, 0, 0]⟩, fun h ↦ by
      have h0 := congrArg (fun z : Jordan3Rat ↦ z.val 0) h
      simp at h0⟩,
    ⟨⟨![1, 0]⟩, fun h ↦ by
      have h0 := congrArg (fun z : Jordan2Rat ↦ z.val 0) h
      simp at h0⟩,
    hRne, hLne, hMP⟩

/-- Negative `[Nontrivial]` witness: satisfying `IsRightAction` and `IsLeftAction` does not
suffice for `IsMatchedPair` (or `IsRightSemidirectPair`). -/
theorem exists_actions_not_isMatchedPair_rat :
    ∃ (actR : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) (actL : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ),
      IsRightAction actR ∧ IsLeftAction actL ∧ ¬ IsMatchedPair actR actL := by
  let actR : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
    LinearMap.mk₂ ℚ (fun x a ↦ 2 * x * a)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by ring)
  have hR : IsRightAction actR := fun x a ↦ by simp [actR]; ring
  refine ⟨actR, 0, hR, isLeftAction_zero, fun hMP ↦ ?_⟩
  have h3 := hMP.mp3 1 1 1
  simp [actR] at h3
  norm_num at h3

end Witnesses

end CommJordan
