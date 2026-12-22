module

public import PaperLib.RingTheory.Azumaya.Progenerator
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.RingTheory.Morita.Matrix
public import TauCeti.Algebra.Category.ModuleCat.Generator
public import TauCeti.CategoryTheory.Generator.GeneratorCogenerator
public import TauCeti.RingTheory.Idempotents.Primitive.Decomposition
public import TauCeti.RingTheory.Morita.Corner.Basic
public import TauCeti.RingTheory.Morita.Corner.Exact
public import TauCeti.RingTheory.Morita.Corner.Induction
public import TauCeti.RingTheory.Morita.Corner.Simple

import PaperLib.Algebra.BrauerGroup.Morita
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.RingTheory.Idempotents.Matrix

/-!
# Progenerators, Full Matrix Corners, and Universe-Polymorphic Morita Theory

This module proves invariance of progenerators under equivalences of module categories and
explicit universe lowering for finitely generated projective modules, proves the four-way
progenerator and full-matrix-corner characterization of `R`-Morita equivalence over any
`[CommSemiring R]`, and deduces unrestricted universe-polymorphic transitivity and
opposite-algebra symmetry together with cross-universe and non-full idempotent witnesses.

## Main declarations

* `CategoryTheory.Equivalence.isSeparator_functor_obj_iff`,
  `CategoryTheory.Equivalence.isGenerator_functor_obj_iff`,
  `CategoryTheory.Equivalence.isProgenerator_functor_obj_iff`
* `Module.Projective.ringUniverseModel`, `Module.Projective.ringUniverseModelEquiv`,
  `Module.Projective.ringUniverseModelEndAlgEquiv`
* `ModuleCat.instLinearToMatrixModCat`, `MoritaEquivalence.matrix`,
  `LinearMap.endAlgEquivCorner`
* `MoritaEquivalence.ofMatrixCorner`, `MoritaEquivalence.ofProgeneratorEndOp`,
  `isMoritaEquivalent_tfae`, `isMoritaEquivalent_iff_exists_progenerator_endOp`,
  `isMoritaEquivalent_iff_exists_full_matrix_corner`
* `MoritaEquivalence.transUniv`, `IsMoritaEquivalent.trans_univ`,
  `MoritaEquivalence.op`, `IsMoritaEquivalent.op_iff`,
  `Int.not_isMoritaEquivalent_corner_fst_prod`
-/

public section

open CategoryTheory
open scoped ModuleCat.Algebra Matrix.Module

universe u₀ u₁ u₂ u₃ v v' w

/-! ### 1. Categorical Separator Characterization and Equivalence Invariance -/

namespace CategoryTheory
section SeparatorInvariance
variable {C : Type u₁} [Category.{v} C] {D : Type u₂} [Category.{v'} D]

/-- Categorical isomorphism preserves and reflects `CategoryTheory.IsSeparator`. -/
theorem isSeparator_congr {G H : C} (e : G ≅ H) : IsSeparator G ↔ IsSeparator H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Any equivalence of categories `E : C ≌ D` preserves and reflects categorical separators. -/
@[simp, grind =]
theorem Equivalence.isSeparator_functor_obj_iff (E : C ≌ D) (G : C) :
    IsSeparator (E.functor.obj G) ↔ IsSeparator G :=
  ⟨fun h ↦ (h.of_equivalence E.symm).of_iso (E.unitIso.app G).symm, fun h ↦ h.of_equivalence E⟩
end SeparatorInvariance
end CategoryTheory

namespace CategoryTheory.Equivalence
section ModuleCatInvariance
variable {A : Type u₁} [Ring A] {B : Type u₂} [Ring B]

/-- Any equivalence `E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` between module categories in
universes containing copies of `A` and `B` preserves and reflects module generators. -/
theorem isGenerator_functor_obj_iff [Small.{v} A] [Small.{v'} B]
    (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) (M : ModuleCat.{v} A) :
    TauCeti.Module.IsGenerator B (E.functor.obj M) ↔ TauCeti.Module.IsGenerator A M := by
  rw [← ModuleCat.isSeparator_iff_isGenerator, ← ModuleCat.isSeparator_iff_isGenerator,
    E.isSeparator_functor_obj_iff]

/-- Any equivalence `E : ModuleCat.{v} A ≌ ModuleCat.{v'} B` between module categories in
universes containing copies of `A` and `B` preserves and reflects progenerators. -/
theorem isProgenerator_functor_obj_iff [Small.{v} A] [Small.{v'} B]
    (E : ModuleCat.{v} A ≌ ModuleCat.{v'} B) (M : ModuleCat.{v} A) :
    Module.IsProgenerator B (E.functor.obj M) ↔ Module.IsProgenerator A M := by
  rw [Module.isProgenerator_iff, Module.isProgenerator_iff, E.finite_functor_obj_iff,
    E.projective_functor_obj_iff, E.isGenerator_functor_obj_iff]
end ModuleCatInvariance
end CategoryTheory.Equivalence

/-! ### 2. Universe Lowering for Finitely Generated Projective Modules -/

namespace Module.Projective
section RingUniverseModel
variable (B : Type u₂) [Semiring B] (P₀ : Type v) [AddCommMonoid P₀] [Module B P₀]
  [Module.Finite B P₀] [Module.Projective B P₀]

/-- Coordinate dimension witnessing `P₀` as a direct summand of `Fin n → B`. -/
noncomputable def splitDim : ℕ := (Module.Finite.exists_comp_eq_id_of_projective B P₀).choose

private noncomputable def splitProj : (Fin (splitDim B P₀) → B) →ₗ[B] P₀ :=
  (Module.Finite.exists_comp_eq_id_of_projective B P₀).choose_spec.choose

private noncomputable def splitSect : P₀ →ₗ[B] (Fin (splitDim B P₀) → B) :=
  (Module.Finite.exists_comp_eq_id_of_projective B P₀).choose_spec.choose_spec.choose

/-- Submodule of `Fin (splitDim B P₀) → B` cut out by the idempotent splitting endomorphism
`s ∘ₗ p` associated to a finitely generated projective `B`-module `P₀`. -/
noncomputable def ringUniverseSubmodule : Submodule B (Fin (splitDim B P₀) → B) :=
  LinearMap.range (splitSect B P₀ ∘ₗ splitProj B P₀)

/-- Explicit `B`-submodule realization of a finitely generated projective module `P₀ : Type v`
inside `Fin n → B : Type u₂` in the universe of `B`, constructed as the range of `s ∘ₗ p`. -/
noncomputable abbrev ringUniverseModel : Type u₂ :=
  ↥(ringUniverseSubmodule B P₀)

/-- Canonical `B`-linear isomorphism `ringUniverseModel B P₀ ≃ₗ[B] P₀` between the lowered model in
`Type u₂` and the original finitely generated projective `B`-module `P₀ : Type v`. -/
noncomputable def ringUniverseModelEquiv : ringUniverseModel B P₀ ≃ₗ[B] P₀ :=
  let h := (Module.Finite.exists_comp_eq_id_of_projective B P₀).choose_spec.choose_spec.choose_spec
  (LinearEquiv.ofEq _ _ (LinearMap.range_comp_of_range_eq_top (splitSect B P₀)
    (LinearMap.range_eq_top.mpr h.1))).trans (LinearEquiv.ofInjective (splitSect B P₀) h.2.1).symm

/-- `Module.Projective.ringUniverseModel B P₀` is finitely generated over `B`. -/
theorem finite_ringUniverseModel : Module.Finite B (ringUniverseModel B P₀) :=
  Module.Finite.equiv (ringUniverseModelEquiv B P₀).symm

/-- `Module.Projective.ringUniverseModel B P₀` is projective over `B`. -/
theorem projective_ringUniverseModel : Module.Projective B (ringUniverseModel B P₀) :=
  Module.Projective.of_equiv (ringUniverseModelEquiv B P₀).symm

/-- `ringUniverseModel B P₀` is a `B`-progenerator if and only if `P₀` is a `B`-progenerator. -/
theorem isProgenerator_ringUniverseModel_iff :
    Module.IsProgenerator B (ringUniverseModel B P₀) ↔ Module.IsProgenerator B P₀ :=
  (ringUniverseModelEquiv B P₀).isProgenerator_iff

/-- Conjugation across `ringUniverseModelEquiv` induces an `R`-algebra isomorphism
`Module.End B P₀ ≃ₐ[R] Module.End B (ringUniverseModel B P₀)`. -/
noncomputable def ringUniverseModelEndAlgEquiv (R : Type u₀) [CommSemiring R] [Algebra R B]
    [Module R P₀] [IsScalarTower R B P₀] :
    Module.End B P₀ ≃ₐ[R] Module.End B (ringUniverseModel B P₀) :=
  (ringUniverseModelEquiv B P₀).symm.conjAlgEquiv R

/-- Unfolding formula for `Module.Projective.ringUniverseModelEndAlgEquiv`. -/
theorem ringUniverseModelEndAlgEquiv_def (R : Type u₀) [CommSemiring R] [Algebra R B]
    [Module R P₀] [IsScalarTower R B P₀] (f : Module.End B P₀) :
    ringUniverseModelEndAlgEquiv B P₀ R f =
      (ringUniverseModelEquiv B P₀).symm.toLinearMap ∘ₗ f ∘ₗ
        (ringUniverseModelEquiv B P₀).toLinearMap :=
  (rfl)

/-- Evaluation of `ringUniverseModelEndAlgEquiv` conjugates `f` by `ringUniverseModelEquiv`. -/
@[simp, grind =]
theorem ringUniverseModelEndAlgEquiv_apply (R : Type u₀) [CommSemiring R] [Algebra R B]
    [Module R P₀] [IsScalarTower R B P₀] (f : Module.End B P₀) (x : ringUniverseModel B P₀) :
    ringUniverseModelEndAlgEquiv B P₀ R f x =
      (ringUniverseModelEquiv B P₀).symm (f (ringUniverseModelEquiv B P₀ x)) :=
  (rfl)

/-- Evaluation of `(ringUniverseModelEndAlgEquiv B P₀ R).symm` conjugates `g` back to `P₀`. -/
@[simp, grind =]
theorem ringUniverseModelEndAlgEquiv_symm_apply (R : Type u₀) [CommSemiring R] [Algebra R B]
    [Module R P₀] [IsScalarTower R B P₀]
    (g : Module.End B (ringUniverseModel B P₀)) (p : P₀) :
    (ringUniverseModelEndAlgEquiv B P₀ R).symm g p =
      ringUniverseModelEquiv B P₀ (g ((ringUniverseModelEquiv B P₀).symm p)) :=
  (rfl)
end RingUniverseModel

/-- When `P₀` is a `B`-progenerator, `Module.Projective.ringUniverseModel B P₀` is a
`B`-progenerator in the universe of `B`. -/
theorem isProgenerator_ringUniverseModel (B : Type u₂) [Semiring B]
    (P₀ : Type v) [AddCommMonoid P₀] [Module B P₀] [Module.IsProgenerator B P₀] :
    Module.IsProgenerator B (ringUniverseModel B P₀) :=
  (isProgenerator_ringUniverseModel_iff B P₀).mpr inferInstance
end Module.Projective

/-! ### 3. CommSemiring Matrix Morita Equivalence and Corner Algebra Transport -/

namespace ModuleCat
section MatrixLinear
variable (R : Type u₀) [CommSemiring R] (B : Type u₂) [Ring B] [Algebra R B]
variable (ι : Type u₃) [Fintype ι] [DecidableEq ι]

/-- Over any commutative semiring `R` (without requiring additive negation on `R`), the matrix
amplification functor `ModuleCat.toMatrixModCat B ι : ModuleCat B ⥤ ModuleCat (Matrix ι ι B)` is
`R`-linear. -/
instance instLinearToMatrixModCat : (ModuleCat.toMatrixModCat.{u₂, u₃, v} B ι).Linear R where
  map_smul f r := by
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_smul]
    apply DFunLike.ext
    intro v
    change ((r • f).hom).mapMatrixModule ι v =
      algebraMap R (Matrix ι ι B) r • ((f.hom).mapMatrixModule ι v)
    have halg : algebraMap R (Matrix ι ι B) r =
        Matrix.diagonal (fun _ : ι ↦ algebraMap R B r) := rfl
    rw [halg, Matrix.Module.diagonal_const_smul]
    ext i
    simp only [ModuleCat.hom_smul, Pi.smul_apply]
    rfl
end MatrixLinear
end ModuleCat

namespace MoritaEquivalence

/-- Over any commutative semiring `R`, an associative `R`-algebra `B` is `R`-Morita equivalent to
`Matrix ι ι B` for any nonempty finite index type `ι` (`i : ι`), generalizing Mathlib's
`moritaEquivalenceMatrix` from `[CommRing R]` to `[CommSemiring R]`. -/
def matrix (R : Type u₀) [CommSemiring R] (B : Type u₂) [Ring B] [Algebra R B]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    MoritaEquivalence R B (Matrix ι ι B) where
  eqv := ModuleCat.matrixEquivalence B i
  linear := inferInstanceAs ((ModuleCat.toMatrixModCat B ι).Linear R)

/-- The underlying categorical equivalence of `MoritaEquivalence.matrix R B i` is
`ModuleCat.matrixEquivalence B i`. -/
@[simp, grind =]
theorem matrix_eqv (R : Type u₀) [CommSemiring R] (B : Type u₂) [Ring B] [Algebra R B]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (MoritaEquivalence.matrix R B i).eqv = ModuleCat.matrixEquivalence B i :=
  (rfl)
end MoritaEquivalence

namespace IsMoritaEquivalent

/-- Over any commutative semiring `R`, `B` and `Matrix ι ι B` are `R`-Morita equivalent for any
nonempty finite index type `ι`. -/
theorem matrixOfCommSemiring (R : Type u₀) [CommSemiring R] (B : Type u₂) [Ring B] [Algebra R B]
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsMoritaEquivalent R B (Matrix ι ι B) :=
  ⟨Nonempty.map (MoritaEquivalence.matrix R B) inferInstance⟩
end IsMoritaEquivalent

namespace IsIdempotentElem
section OppositeFullness

/-- If `e` generates `S` as a two-sided ideal, then `MulOpposite.op e` generates `Sᵐᵒᵖ` as a
two-sided ideal. -/
theorem twoSidedIdeal_span_op_eq_top {S : Type*} [Ring S] {e : S}
    (hfull : TwoSidedIdeal.span {e} = ⊤) :
    TwoSidedIdeal.span {MulOpposite.op e} = ⊤ :=
  TwoSidedIdeal.opOrderIso.symm.injective <|
    (top_unique <| hfull ▸ TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr <|
      TwoSidedIdeal.mem_unop_iff.mpr (TwoSidedIdeal.subset_span rfl))).trans
      (map_top TwoSidedIdeal.opOrderIso.symm).symm

/-- Canonical `R`-algebra isomorphism `(he.Corner)ᵐᵒᵖ ≃ₐ[R] he.op.Corner`
identifying the opposite of an idempotent corner with the corner of the opposite idempotent. -/
def cornerMulOppositeAlgEquiv (R : Type u₀) [CommSemiring R] {S : Type*} [Semiring S]
    [Algebra R S] {e : S} (he : IsIdempotentElem e) :
    (he.Corner)ᵐᵒᵖ ≃ₐ[R] he.op.Corner where
  toFun x := ⟨MulOpposite.op x.unop.val, (Subsemigroup.mem_corner_iff he.op).mpr
    ⟨MulOpposite.unop_injective (he.corner_val_mul x.unop),
      MulOpposite.unop_injective (he.mul_corner_val x.unop)⟩⟩
  invFun y := MulOpposite.op ⟨y.val.unop, (Subsemigroup.mem_corner_iff he).mpr
    ⟨congrArg MulOpposite.unop ((Subsemigroup.mem_corner_iff he.op).mp y.property).2,
      congrArg MulOpposite.unop ((Subsemigroup.mem_corner_iff he.op).mp y.property).1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end OppositeFullness
end IsIdempotentElem

namespace LinearMap
section SplitCorner
variable (R : Type u₀) [CommSemiring R] {B : Type u₂} [Semiring B] [Algebra R B]
variable {P : Type v} [AddCommMonoid P] [Module R P] [Module B P] [IsScalarTower R B P]
variable {X : Type v'} [AddCommMonoid X] [Module R X] [Module B X] [IsScalarTower R B X]

/-- If `i : P →ₗ[B] X` and `p : X →ₗ[B] P` split an idempotent `u = i ∘ₗ p : Module.End B X`
(`p ∘ₗ i = LinearMap.id`), inflation `g ↦ i ∘ₗ g ∘ₗ p` and compression `c ↦ p ∘ₗ c.1 ∘ₗ i` define
an `R`-algebra isomorphism `Module.End B P ≃ₐ[R] hu.Corner`. -/
def endAlgEquivCorner {u : Module.End B X} (hu : IsIdempotentElem u)
    (i : P →ₗ[B] X) (p : X →ₗ[B] P) (hpi : p ∘ₗ i = LinearMap.id) (hip : i ∘ₗ p = u) :
    Module.End B P ≃ₐ[R] hu.Corner :=
  have hmem (g : Module.End B P) : i ∘ₗ g ∘ₗ p ∈ Subsemigroup.corner u :=
    (Subsemigroup.mem_corner_iff hu).mpr
      ⟨by
          rw [Module.End.mul_eq_comp, ← hip]
          ext x
          simpa using congrArg i (LinearMap.congr_fun hpi (g (p x))),
        by
          rw [Module.End.mul_eq_comp, ← hip]
          ext x
          simpa using congrArg (i ∘ₗ g) (LinearMap.congr_fun hpi (p x))⟩
  have h1 : ∀ y, p (i y) = y := LinearMap.congr_fun hpi
  let fFun : Module.End B P → hu.Corner := fun g ↦ ⟨i ∘ₗ g ∘ₗ p, hmem g⟩
  let gFun : hu.Corner → Module.End B P := fun c ↦ p ∘ₗ c.val ∘ₗ i
  { toFun := fFun, invFun := gFun
    left_inv g := by ext x; change p ((i ∘ₗ g ∘ₗ p) (i x)) = g x; simp [h1]
    right_inv c := Subtype.ext <| by
      have hl : u ∘ₗ c.val = c.val := hu.mul_corner_val c
      have hr : c.val ∘ₗ u = c.val := hu.corner_val_mul c
      calc i ∘ₗ (p ∘ₗ c.val ∘ₗ i) ∘ₗ p = (i ∘ₗ p) ∘ₗ (c.val ∘ₗ (i ∘ₗ p)) := by ext; rfl
        _ = c.val := by rw [hip, hr, hl]
    map_mul' g h := Subtype.ext <| by
      rw [IsIdempotentElem.Corner.val_mul]
      ext x; change i (g (h (p x))) = i (g (p (i (h (p x))))); simp [h1]
    map_add' g h := Subtype.ext <| by
      rw [IsIdempotentElem.Corner.val_add]
      change i ∘ₗ (g + h) ∘ₗ p = (i ∘ₗ g ∘ₗ p) + (i ∘ₗ h ∘ₗ p)
      ext x; simp
    map_smul' r g := Subtype.ext <| by
      rw [IsIdempotentElem.Corner.val_smul]; ext x
      change i (r • g (p x)) = r • i (g (p x))
      exact LinearMap.map_smul_of_tower i r (g (p x)) }

/-- Underlying endomorphism of `LinearMap.endAlgEquivCorner R hu i p hpi hip g` is
`i ∘ₗ g ∘ₗ p`. -/
@[simp, grind =]
theorem val_endAlgEquivCorner_apply {u : Module.End B X} (hu : IsIdempotentElem u)
    (i : P →ₗ[B] X) (p : X →ₗ[B] P) (hpi : p ∘ₗ i = LinearMap.id) (hip : i ∘ₗ p = u)
    (g : Module.End B P) :
    (endAlgEquivCorner R hu i p hpi hip g).val = i ∘ₗ g ∘ₗ p :=
  (rfl)

/-- Evaluation of `(LinearMap.endAlgEquivCorner R hu i p hpi hip).symm c` is `p ∘ₗ c.1 ∘ₗ i`. -/
@[simp, grind =]
theorem endAlgEquivCorner_symm_apply {u : Module.End B X} (hu : IsIdempotentElem u)
    (i : P →ₗ[B] X) (p : X →ₗ[B] P) (hpi : p ∘ₗ i = LinearMap.id) (hip : i ∘ₗ p = u)
    (c : hu.Corner) :
    (endAlgEquivCorner R hu i p hpi hip).symm c = p ∘ₗ c.val ∘ₗ i :=
  (rfl)
end SplitCorner
end LinearMap

/-! ### 4. Four-Way Progenerator and Matrix-Corner Characterization -/

namespace MoritaEquivalence
section MatrixCornerEquivalence

private noncomputable def matrixCornerEquivalence {R : Type u₀} [CommSemiring R]
    {A : Type u₁} [Ring A] [Algebra R A] {B : Type u₂} [Ring B] [Algebra R B]
    {n : ℕ} [NeZero n] {E : Matrix (Fin n) (Fin n) B}
    (hE : IsIdempotentElem E) (hfull : TwoSidedIdeal.span {E} = ⊤) (f : A ≃ₐ[R] hE.Corner) :
    ModuleCat.{max w u₂} A ≌ ModuleCat.{max w u₂} B :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv f.symm.toRingEquiv).trans
    ((hE.cornerEquivalence.{max w u₂, u₂} hfull).symm.trans
      (ModuleCat.matrixEquivalence.{u₂, 0, max w u₂} B (0 : Fin n)).symm)

private theorem matrixCornerEquivalence_linear {R : Type u₀} [CommSemiring R]
    {A : Type u₁} [Ring A] [Algebra R A] {B : Type u₂} [Ring B] [Algebra R B]
    {n : ℕ} [NeZero n] {E : Matrix (Fin n) (Fin n) B}
    (hE : IsIdempotentElem E) (hfull : TwoSidedIdeal.span {E} = ⊤) (f : A ≃ₐ[R] hE.Corner) :
    (matrixCornerEquivalence.{u₀, u₁, u₂, w} hE hfull f).functor.Linear R := by
  let eqv1 : ModuleCat.{max w u₂} A ≌ ModuleCat.{max w u₂} hE.Corner :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv f.symm.toRingEquiv
  let eqv2 : ModuleCat.{max w u₂} hE.Corner ≌ ModuleCat.{max w u₂} (Matrix (Fin n) (Fin n) B) :=
    (hE.cornerEquivalence.{max w u₂, u₂} hfull).symm
  let eqv3 : ModuleCat.{max w u₂} (Matrix (Fin n) (Fin n) B) ≌ ModuleCat.{max w u₂} B :=
    (ModuleCat.matrixEquivalence.{u₂, 0, max w u₂} B (0 : Fin n)).symm
  have _ : (hE.cornerEquivalence.{max w u₂, u₂} hfull).functor.Linear R :=
    inferInstanceAs (hE.cornerFunctor.{max w u₂}.Linear R)
  have _ : (ModuleCat.matrixEquivalence.{u₂, 0, max w u₂} B (0 : Fin n)).functor.Linear R :=
    inferInstanceAs ((ModuleCat.toMatrixModCat B (Fin n)).Linear R)
  have _ : eqv1.functor.Linear R :=
    ModuleCat.Algebra.restrictScalarsEquivalenceOfRingEquiv_linear f.symm
  have _ : eqv2.functor.Linear R :=
    (hE.cornerEquivalence.{max w u₂, u₂} hfull).inverseLinear R
  have _ : eqv3.functor.Linear R :=
    (ModuleCat.matrixEquivalence.{u₂, 0, max w u₂} B (0 : Fin n)).inverseLinear R
  have _ : (eqv2.trans eqv3).functor.Linear R :=
    Functor.instLinearComp eqv2.functor eqv3.functor
  exact Functor.instLinearComp eqv1.functor (eqv2.trans eqv3).functor
end MatrixCornerEquivalence

section Constructors
variable {R : Type u₀} [CommSemiring R]
variable {A : Type u₁} [Ring A] [Algebra R A]
variable {B : Type u₂} [Ring B] [Algebra R B]

/-- Given a positive matrix size `n` (`[NeZero n]`), a full idempotent matrix
`E ∈ Matrix (Fin n) (Fin n) B` (`hfull : TwoSidedIdeal.span {E} = ⊤`), and an `R`-algebra
isomorphism `f : A ≃ₐ[R] hE.Corner`, construct an explicit `R`-Morita equivalence
`MoritaEquivalence R A B` across independent universes `u₁` and `u₂` by composing scalar
restriction along `f.symm`, the universe-polymorphic full-idempotent corner equivalence, and the
inverse matrix equivalence in `ModuleCat.{max u₁ u₂}`. -/
noncomputable def ofMatrixCorner {n : ℕ} [NeZero n] {E : Matrix (Fin n) (Fin n) B}
    (hE : IsIdempotentElem E) (hfull : TwoSidedIdeal.span {E} = ⊤) (f : A ≃ₐ[R] hE.Corner) :
    MoritaEquivalence R A B where
  eqv := matrixCornerEquivalence.{u₀, u₁, u₂, u₁} hE hfull f
  linear := matrixCornerEquivalence_linear.{u₀, u₁, u₂, u₁} hE hfull f

/-- Unfolding formula for the underlying equivalence of `MoritaEquivalence.ofMatrixCorner`. -/
theorem ofMatrixCorner_eqv {n : ℕ} [NeZero n] {E : Matrix (Fin n) (Fin n) B}
    (hE : IsIdempotentElem E) (hfull : TwoSidedIdeal.span {E} = ⊤) (f : A ≃ₐ[R] hE.Corner) :
    (ofMatrixCorner hE hfull f).eqv =
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv f.symm.toRingEquiv).trans
        ((hE.cornerEquivalence.{max u₁ u₂, u₂} hfull).symm.trans
          (ModuleCat.matrixEquivalence.{u₂, 0, max u₁ u₂} B (0 : Fin n)).symm) :=
  (rfl)

/-- Every left `B`-progenerator `P` equipped with a compatible `R`-action induces a positive
integer `n` (`NeZero n`), a full idempotent matrix `E : Matrix (Fin n) (Fin n) B`, and an
`R`-algebra isomorphism `(Module.End B P)ᵐᵒᵖ ≃ₐ[R] hE.Corner`. -/
theorem _root_.Module.IsProgenerator.exists_full_matrix_corner
    (P : Type v) [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P]
    [Module.IsProgenerator B P] :
    ∃ (n : ℕ) (_ : NeZero n) (E : Matrix (Fin n) (Fin n) B) (hE : IsIdempotentElem E),
      TwoSidedIdeal.span {E} = ⊤ ∧ Nonempty ((Module.End B P)ᵐᵒᵖ ≃ₐ[R] hE.Corner) := by
  obtain ⟨m, p₀, i₀, _, _, hpi₀⟩ := Module.Finite.exists_comp_eq_id_of_projective B P
  obtain ⟨n, hn, p, i, hpi⟩ :
      ∃ (n : ℕ) (_ : NeZero n) (p : (Fin n → B) →ₗ[B] P) (i : P →ₗ[B] Fin n → B),
        p ∘ₗ i = LinearMap.id := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨1, inferInstance, 0, 0, LinearMap.ext fun x ↦ ?_⟩
      have hpx : p₀ (i₀ x) = x := LinearMap.congr_fun hpi₀ x
      rw [Subsingleton.elim (i₀ x) 0, map_zero] at hpx
      simp [← hpx]
    · have : NeZero m := ⟨Nat.ne_of_gt hm⟩
      exact ⟨m, inferInstance, p₀, i₀, hpi₀⟩
  let u : Module.End B (Fin n → B) := i ∘ₗ p
  have hu : IsIdempotentElem u := by
    rw [IsIdempotentElem, Module.End.mul_eq_comp]
    exact LinearMap.ext fun v ↦ congrArg i (LinearMap.congr_fun hpi (p v))
  let Φ : Matrix (Fin n) (Fin n) B ≃ₐ[R] (Module.End B (Fin n → B))ᵐᵒᵖ :=
    matrixAlgEquivEndVecMulOpposite R
  let E : Matrix (Fin n) (Fin n) B := Φ.symm (MulOpposite.op u)
  have hE : IsIdempotentElem E := hu.op.map Φ.symm.toRingEquiv.toMonoidHom
  let eEndOp : (Module.End B P)ᵐᵒᵖ ≃ₐ[R] hE.Corner :=
    (AlgEquiv.op (LinearMap.endAlgEquivCorner R hu i p hpi rfl)).trans
      ((hu.cornerMulOppositeAlgEquiv R).trans (hu.op.cornerAlgEquiv hE Φ.symm rfl))
  obtain ⟨r, φ, x, hgen⟩ := TauCeti.Module.IsGenerator.exists_sum_eq_one (R := B) (M := P)
  have huFull : TwoSidedIdeal.span {u} = ⊤ := by
    refine (TwoSidedIdeal.one_mem_iff _).mp ?_
    let α : Fin n → Fin r → Module.End B (Fin n → B) := fun j s ↦
      LinearMap.single B (fun _ : Fin n ↦ B) j ∘ₗ φ s ∘ₗ p
    let β : Fin n → Fin r → Module.End B (Fin n → B) := fun j s ↦
      LinearMap.toSpanSingleton B (Fin n → B) (i (x s)) ∘ₗ LinearMap.proj j
    have hid : (1 : Module.End B (Fin n → B)) =
        ∑ j : Fin n, ∑ s : Fin r, α j s * u * β j s := by
      refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
      simp only [one_apply_eq_self, LinearMap.sum_apply, Finset.sum_apply,
        mul_apply_eq_comp, α, β, u, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearMap.toSpanSingleton_apply]
      have hpi_eq : ∀ y : P, p (i y) = y := LinearMap.congr_fun hpi
      have hpsmul : ∀ (j : Fin n) (s : Fin r),
          φ s (p (i (p (v j • i (x s))))) = v j * φ s (x s) := fun j s ↦ by
        rw [map_smul, hpi_eq, hpi_eq, map_smul, smul_eq_mul]
      simp_rw [hpsmul, LinearMap.single_apply, Pi.single_apply]
      have hsum_k : (∑ j : Fin n, ∑ s : Fin r, if k = j then v j * φ s (x s) else 0) =
          ∑ j : Fin n, if k = j then ∑ s : Fin r, v j * φ s (x s) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by by_cases hkj : k = j <;> simp [hkj]
      rw [hsum_k, Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ k), ← Finset.mul_sum, hgen,
        mul_one]
    rw [hid]
    exact sum_mem fun j _ ↦ sum_mem fun s _ ↦
      TwoSidedIdeal.mul_mem_right _ _ _
        (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span rfl))
  have hEFull : TwoSidedIdeal.span {E} = ⊤ := by
    simpa [E] using
      TwoSidedIdeal.span_image_eq_top Φ.symm (IsIdempotentElem.twoSidedIdeal_span_op_eq_top huFull)
  exact ⟨n, hn, E, hE, hEFull, ⟨eEndOp⟩⟩

/-- Given any left `B`-progenerator `P` (in an arbitrary universe `v`) equipped with a compatible
`R`-action and an `R`-algebra isomorphism `f : A ≃ₐ[R] (Module.End B P)ᵐᵒᵖ`, construct an explicit
`R`-Morita equivalence `MoritaEquivalence R A B`. -/
noncomputable def ofProgeneratorEndOp
    {P : Type v} [AddCommGroup P] [Module R P] [Module B P] [IsScalarTower R B P]
    [Module.IsProgenerator B P] (f : A ≃ₐ[R] (Module.End B P)ᵐᵒᵖ) :
    MoritaEquivalence R A B :=
  let h := Module.IsProgenerator.exists_full_matrix_corner (R := R) (B := B) P
  let _ : NeZero h.choose := h.choose_spec.choose
  let hE := h.choose_spec.choose_spec.choose_spec.choose
  have hfull := h.choose_spec.choose_spec.choose_spec.choose_spec.1
  ofMatrixCorner hE hfull (f.trans (Classical.choice
    h.choose_spec.choose_spec.choose_spec.choose_spec.2))

/-- Every `R`-Morita equivalence `e : MoritaEquivalence R A B` produces a left `B`-progenerator
`P : Type u₂` in the universe of `B` (carrying a compatible `R`-scalar tower) together with an
`R`-algebra isomorphism `A ≃ₐ[R] (Module.End B P)ᵐᵒᵖ`. -/
theorem exists_progenerator_endOp (e : MoritaEquivalence R A B) :
    ∃ (P : Type u₂) (_ : AddCommGroup P) (_ : Module R P) (_ : Module B P)
      (_ : IsScalarTower R B P),
      Module.IsProgenerator B P ∧ Nonempty (A ≃ₐ[R] (Module.End B P)ᵐᵒᵖ) := by
  let A_up : ModuleCat.{max u₁ u₂} A := ModuleCat.of A (ULift.{u₂} A)
  have hA_prog : Module.IsProgenerator A A_up :=
    Module.IsProgenerator.of_linearEquiv (ULift.moduleEquiv (R := A) (M := A)).symm
  have _ : Small.{max u₁ u₂} A := small_max.{u₂} A
  have _ : Small.{max u₁ u₂} B := small_max.{u₁} B
  let P₀ : ModuleCat.{max u₁ u₂} B := e.eqv.functor.obj A_up
  have _ : Module.IsProgenerator B P₀ :=
    (e.eqv.isProgenerator_functor_obj_iff A_up).mpr hA_prog
  let eEnd : Aᵐᵒᵖ ≃ₐ[R] Module.End B (Module.Projective.ringUniverseModel B P₀) :=
    (ModuleCat.uliftRegularEndAlgEquiv.{u₀, u₁, u₂} R A).trans
      ((e.endAlgEquiv A_up).trans
        ((ModuleCat.endModuleEndAlgEquiv R P₀).trans
          (Module.Projective.ringUniverseModelEndAlgEquiv B P₀ R)))
  exact ⟨Module.Projective.ringUniverseModel B P₀, inferInstance, inferInstance, inferInstance,
    inferInstance, Module.Projective.isProgenerator_ringUniverseModel B P₀,
    ⟨(AlgEquiv.opOp R A).trans (AlgEquiv.op eEnd)⟩⟩

/-- Every `R`-Morita equivalence `e : MoritaEquivalence R A B` produces a positive integer `n ≥ 1`
(`[NeZero n]`), a full idempotent matrix `E ∈ Matrix (Fin n) (Fin n) B`, and an `R`-algebra
isomorphism `A ≃ₐ[R] hE.Corner`. -/
theorem exists_full_matrix_corner (e : MoritaEquivalence R A B) :
    ∃ (n : ℕ) (_ : NeZero n) (E : Matrix (Fin n) (Fin n) B) (hE : IsIdempotentElem E),
      TwoSidedIdeal.span {E} = ⊤ ∧ Nonempty (A ≃ₐ[R] hE.Corner) := by
  obtain ⟨P, _, _, _, _, _, ⟨f⟩⟩ := e.exists_progenerator_endOp
  obtain ⟨n, hn, E, hE, hfull, ⟨g⟩⟩ :=
    Module.IsProgenerator.exists_full_matrix_corner (R := R) (B := B) P
  exact ⟨n, hn, E, hE, hfull, ⟨f.trans g⟩⟩
end Constructors
end MoritaEquivalence

section ProgeneratorCornerTFAE
variable (R : Type u₀) [CommSemiring R]
variable (A : Type u₁) [Ring A] [Algebra R A]
variable (B : Type u₂) [Ring B] [Algebra R B]

/-- **Fundamental Progenerator and Matrix-Corner Characterization of Morita Equivalence.**
Over any commutative semiring `R` and unital associative `R`-algebras `A : Type u₁` and
`B : Type u₂`, the following four statements are equivalent:
1. `A` and `B` are `R`-Morita equivalent (`IsMoritaEquivalent R A B`);
2. there exist a left `B`-progenerator `P : Type u₂` (with compatible `R`-scalar action) and an
   `R`-algebra isomorphism `A ≃ₐ[R] (Module.End B P)ᵐᵒᵖ`;
3. there exist a positive integer `n` (`NeZero n`), a full idempotent matrix
   `E ∈ Matrix (Fin n) (Fin n) B` (`TwoSidedIdeal.span {E} = ⊤`), and an `R`-algebra isomorphism
   `A ≃ₐ[R] hE.Corner`;
4. there exist a left `A`-progenerator `Q : Type u₁` (with compatible `R`-scalar action) and an
   `R`-algebra isomorphism `B ≃ₐ[R] (Module.End A Q)ᵐᵒᵖ`. -/
theorem isMoritaEquivalent_tfae :
    [IsMoritaEquivalent R A B,
      ∃ (P : Type u₂) (_ : AddCommGroup P) (_ : Module R P) (_ : Module B P)
        (_ : IsScalarTower R B P),
        Module.IsProgenerator B P ∧ Nonempty (A ≃ₐ[R] (Module.End B P)ᵐᵒᵖ),
      ∃ (n : ℕ) (_ : NeZero n) (E : Matrix (Fin n) (Fin n) B) (hE : IsIdempotentElem E),
        TwoSidedIdeal.span {E} = ⊤ ∧ Nonempty (A ≃ₐ[R] hE.Corner),
      ∃ (Q : Type u₁) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
        (_ : IsScalarTower R A Q),
        Module.IsProgenerator A Q ∧ Nonempty (B ≃ₐ[R] (Module.End A Q)ᵐᵒᵖ)].TFAE := by
  tfae_have 1 → 2 := fun ⟨⟨e⟩⟩ ↦ e.exists_progenerator_endOp
  tfae_have 2 → 3 := by
    rintro ⟨P, _, _, _, _, _, ⟨f⟩⟩
    obtain ⟨n, hn, E, hE, hfull, ⟨g⟩⟩ :=
      Module.IsProgenerator.exists_full_matrix_corner (R := R) (B := B) P
    exact ⟨n, hn, E, hE, hfull, ⟨f.trans g⟩⟩
  tfae_have 3 → 1 := fun ⟨_, _, _, hE, hfull, ⟨f⟩⟩ ↦ ⟨⟨MoritaEquivalence.ofMatrixCorner hE hfull f⟩⟩
  tfae_have 1 → 4 := fun h ↦ h.symm R |>.cond.elim fun e ↦ e.exists_progenerator_endOp
  tfae_have 4 → 1 := fun ⟨_, _, _, _, _, _, ⟨f⟩⟩ ↦
    IsMoritaEquivalent.symm R ⟨⟨MoritaEquivalence.ofProgeneratorEndOp f⟩⟩
  tfae_finish

variable {R A B}

/-- `A` and `B` are `R`-Morita equivalent if and only if `A ≃ₐ[R] (Module.End B P)ᵐᵒᵖ` for some
left `B`-progenerator `P : Type u₂` in the universe of `B`. -/
theorem isMoritaEquivalent_iff_exists_progenerator_endOp :
    IsMoritaEquivalent R A B ↔
      ∃ (P : Type u₂) (_ : AddCommGroup P) (_ : Module R P) (_ : Module B P)
        (_ : IsScalarTower R B P),
        Module.IsProgenerator B P ∧ Nonempty (A ≃ₐ[R] (Module.End B P)ᵐᵒᵖ) :=
  (isMoritaEquivalent_tfae R A B).out 1 2 rfl rfl

/-- Variant of `isMoritaEquivalent_iff_exists_progenerator_endOp` equipping a pure left `B`-module
`P : Type u₂` with its canonical restricted `R`-action `Module.compHom P (algebraMap R B)`. -/
theorem isMoritaEquivalent_iff_exists_progenerator_endOp_compHom :
    IsMoritaEquivalent R A B ↔
      ∃ (P : Type u₂) (_ : AddCommGroup P) (_ : Module B P),
        let _ : Module R P := Module.compHom P (algebraMap R B)
        have _ : IsScalarTower R B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        Module.IsProgenerator B P ∧ Nonempty (A ≃ₐ[R] (Module.End B P)ᵐᵒᵖ) := by
  rw [isMoritaEquivalent_iff_exists_progenerator_endOp]
  constructor
  · rintro ⟨P, hAdd, hModR, hModB, hTow, hProg, ⟨f⟩⟩
    let _ : AddCommGroup P := hAdd
    let _ : Module B P := hModB
    refine ⟨P, hAdd, hModB, ?_⟩
    dsimp only
    let mR' : Module R P := Module.compHom P (algebraMap R B)
    have hEqMod : hModR = mR' := by
      ext r p
      let _ : Module R P := hModR
      have _ : IsScalarTower R B P := hTow
      exact (IsScalarTower.algebraMap_smul B r p).symm
    subst hEqMod
    have hEqTow :
        hTow = (let _ : Module R P := mR'; IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl) :=
      Subsingleton.elim _ _
    subst hEqTow
    exact ⟨hProg, ⟨f⟩⟩
  · rintro ⟨P, hAdd, hModB, hProg, ⟨f⟩⟩
    let _ : AddCommGroup P := hAdd
    let _ : Module B P := hModB
    let mR : Module R P := Module.compHom P (algebraMap R B)
    exact ⟨P, hAdd, mR, hModB, IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl, hProg, ⟨f⟩⟩

/-- `A` and `B` are `R`-Morita equivalent if and only if `A` is `R`-isomorphic to the corner ring
`E Mₙ(B) E` of a full idempotent matrix `E ∈ Matrix (Fin n) (Fin n) B` (`n ≠ 0`). -/
theorem isMoritaEquivalent_iff_exists_full_matrix_corner :
    IsMoritaEquivalent R A B ↔
      ∃ (n : ℕ) (_ : NeZero n) (E : Matrix (Fin n) (Fin n) B) (hE : IsIdempotentElem E),
        TwoSidedIdeal.span {E} = ⊤ ∧ Nonempty (A ≃ₐ[R] hE.Corner) :=
  (isMoritaEquivalent_tfae R A B).out 1 3 rfl rfl

/-- Symmetric characterization: `A` and `B` are `R`-Morita equivalent if and only if
`B ≃ₐ[R] (Module.End A Q)ᵐᵒᵖ` for some left `A`-progenerator `Q : Type u₁` in the universe of
`A`. -/
theorem isMoritaEquivalent_iff_exists_left_progenerator_endOp :
    IsMoritaEquivalent R A B ↔
      ∃ (Q : Type u₁) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q)
        (_ : IsScalarTower R A Q),
        Module.IsProgenerator A Q ∧ Nonempty (B ≃ₐ[R] (Module.End A Q)ᵐᵒᵖ) :=
  (isMoritaEquivalent_tfae R A B).out 1 4 rfl rfl
end ProgeneratorCornerTFAE

/-! ### 5. Universe-Polymorphic Transitivity and Opposite-Algebra Symmetry -/

namespace MoritaEquivalence
section TransUniv

private noncomputable def transViaIntermediate {R : Type u₀} [CommSemiring R]
    {A : Type u₁} [Ring A] [Algebra R A] {B : Type u₂} [Ring B] [Algebra R B]
    {D C : Type u₃} [Ring D] [Algebra R D] [Ring C] [Algebra R C]
    {n m : ℕ} [NeZero n] [NeZero m]
    {E : Matrix (Fin n) (Fin n) B} (hE : IsIdempotentElem E)
    (hEfull : TwoSidedIdeal.span {E} = ⊤) (fA : A ≃ₐ[R] hE.Corner) (fB : B ≃ₐ[R] D)
    {F : Matrix (Fin m) (Fin m) C} (hF : IsIdempotentElem F)
    (hFfull : TwoSidedIdeal.span {F} = ⊤) (fD : D ≃ₐ[R] hF.Corner) :
    MoritaEquivalence R A C :=
  let fMat : Matrix (Fin n) (Fin n) B ≃ₐ[R] Matrix (Fin n) (Fin n) D := fB.mapMatrix
  have hE' : IsIdempotentElem (fMat E) := hE.map fMat.toRingEquiv.toMonoidHom
  have hE'full : TwoSidedIdeal.span {fMat E} = ⊤ := by
    simpa using TwoSidedIdeal.span_image_eq_top fMat hEfull
  let fA' : A ≃ₐ[R] hE'.Corner := fA.trans (hE.cornerAlgEquiv hE' fMat rfl)
  let eqvAD := matrixCornerEquivalence.{u₀, u₁, u₃, u₁} hE' hE'full fA'
  let eqvDC := matrixCornerEquivalence.{u₀, u₃, u₃, u₁} hF hFfull fD
  have _ : eqvAD.functor.Linear R :=
    matrixCornerEquivalence_linear.{u₀, u₁, u₃, u₁} hE' hE'full fA'
  have _ : eqvDC.functor.Linear R :=
    matrixCornerEquivalence_linear.{u₀, u₃, u₃, u₁} hF hFfull fD
  { eqv := eqvAD.trans eqvDC
    linear := Functor.instLinearComp eqvAD.functor eqvDC.functor }

/-- **Unrestricted universe-polymorphic composition of Morita equivalences.** Given
`eAB : MoritaEquivalence R A B` and `eBC : MoritaEquivalence R B C` across arbitrary independent
algebra universes `u₁`, `u₂`, and `u₃`, construct a composite `MoritaEquivalence R A C` in
`ModuleCat.{max u₁ u₃}` by realizing `A` and `B` as full matrix corners over `B` and `C` and
instantiating the universe-polymorphic corner and matrix equivalences over `C`. -/
noncomputable def transUniv {R : Type u₀} [CommSemiring R]
    {A : Type u₁} [Ring A] [Algebra R A]
    {B : Type u₂} [Ring B] [Algebra R B]
    {C : Type u₃} [Ring C] [Algebra R C]
    (eAB : MoritaEquivalence R A B) (eBC : MoritaEquivalence R B C) :
    MoritaEquivalence R A C :=
  let hAB := eAB.exists_full_matrix_corner
  let _ : NeZero hAB.choose := hAB.choose_spec.choose
  let hE := hAB.choose_spec.choose_spec.choose_spec.choose
  have hEfull := hAB.choose_spec.choose_spec.choose_spec.choose_spec.1
  let fA := Classical.choice hAB.choose_spec.choose_spec.choose_spec.choose_spec.2
  let hBC := eBC.exists_full_matrix_corner
  let _ : NeZero hBC.choose := hBC.choose_spec.choose
  let hF := hBC.choose_spec.choose_spec.choose_spec.choose
  have hFfull := hBC.choose_spec.choose_spec.choose_spec.choose_spec.1
  let fB := Classical.choice hBC.choose_spec.choose_spec.choose_spec.choose_spec.2
  transViaIntermediate hE hEfull fA fB hF hFfull AlgEquiv.refl
end TransUniv
end MoritaEquivalence

namespace IsMoritaEquivalent

/-- **Unrestricted universe-polymorphic transitivity of Morita equivalence.** For associative
unital `R`-algebras `A : Type u₁`, `B : Type u₂`, and `C : Type u₃` over any commutative semiring
`R` in arbitrary universes, `IsMoritaEquivalent R A B` and `IsMoritaEquivalent R B C` imply
`IsMoritaEquivalent R A C`. -/
theorem trans_univ {R : Type u₀} [CommSemiring R]
    {A : Type u₁} [Ring A] [Algebra R A]
    {B : Type u₂} [Ring B] [Algebra R B]
    {C : Type u₃} [Ring C] [Algebra R C]
    (hAB : IsMoritaEquivalent R A B) (hBC : IsMoritaEquivalent R B C) :
    IsMoritaEquivalent R A C :=
  ⟨Nonempty.map2 MoritaEquivalence.transUniv hAB.cond hBC.cond⟩
end IsMoritaEquivalent

namespace MoritaEquivalence

/-- Every `R`-Morita equivalence `e : MoritaEquivalence R A B` induces an explicit `R`-Morita
equivalence `MoritaEquivalence R Aᵐᵒᵖ Bᵐᵒᵖ` between opposite `R`-algebras. -/
noncomputable def op {R : Type u₀} [CommSemiring R]
    {A : Type u₁} [Ring A] [Algebra R A] {B : Type u₂} [Ring B] [Algebra R B]
    (e : MoritaEquivalence R A B) : MoritaEquivalence R Aᵐᵒᵖ Bᵐᵒᵖ :=
  let h := e.exists_full_matrix_corner
  let n : ℕ := h.choose
  let _ : NeZero n := h.choose_spec.choose
  let E : Matrix (Fin n) (Fin n) B := h.choose_spec.choose_spec.choose
  let hE : IsIdempotentElem E := h.choose_spec.choose_spec.choose_spec.choose
  have hfull : TwoSidedIdeal.span {E} = ⊤ := h.choose_spec.choose_spec.choose_spec.choose_spec.1
  let f : A ≃ₐ[R] hE.Corner :=
    Classical.choice h.choose_spec.choose_spec.choose_spec.choose_spec.2
  let ψ : (Matrix (Fin n) (Fin n) B)ᵐᵒᵖ ≃ₐ[R] Matrix (Fin n) (Fin n) Bᵐᵒᵖ :=
    AlgEquiv.mopMatrix.symm
  have hEStar : IsIdempotentElem (ψ (MulOpposite.op E)) :=
    hE.op.map ψ.toRingEquiv.toMonoidHom
  have hEStarFull : TwoSidedIdeal.span {ψ (MulOpposite.op E)} = ⊤ := by
    simpa using
      TwoSidedIdeal.span_image_eq_top ψ (IsIdempotentElem.twoSidedIdeal_span_op_eq_top hfull)
  let fOp : Aᵐᵒᵖ ≃ₐ[R] hEStar.Corner :=
    (AlgEquiv.op f).trans
      ((hE.cornerMulOppositeAlgEquiv R).trans (hE.op.cornerAlgEquiv hEStar ψ rfl))
  ofMatrixCorner hEStar hEStarFull fOp
end MoritaEquivalence

namespace IsMoritaEquivalent

/-- If `A` and `B` are `R`-Morita equivalent, then `Aᵐᵒᵖ` and `Bᵐᵒᵖ` are `R`-Morita equivalent. -/
theorem op {R : Type u₀} [CommSemiring R] {A : Type u₁} [Ring A] [Algebra R A]
    {B : Type u₂} [Ring B] [Algebra R B] (h : IsMoritaEquivalent R A B) :
    IsMoritaEquivalent R Aᵐᵒᵖ Bᵐᵒᵖ :=
  ⟨h.cond.map MoritaEquivalence.op⟩

/-- **Opposite-algebra symmetry of Morita equivalence.** Two associative unital `R`-algebras `A`
and `B` over a commutative semiring `R` are `R`-Morita equivalent if and only if `Aᵐᵒᵖ` and `Bᵐᵒᵖ`
are `R`-Morita equivalent. -/
theorem op_iff (R : Type u₀) [CommSemiring R] (A : Type u₁) [Ring A] [Algebra R A]
    (B : Type u₂) [Ring B] [Algebra R B] :
    IsMoritaEquivalent R Aᵐᵒᵖ Bᵐᵒᵖ ↔ IsMoritaEquivalent R A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.op⟩
  have h1 : IsMoritaEquivalent R A Aᵐᵒᵖᵐᵒᵖ := IsMoritaEquivalent.of_algEquiv R (AlgEquiv.opOp R A)
  have h2 : IsMoritaEquivalent R Bᵐᵒᵖᵐᵒᵖ B :=
    IsMoritaEquivalent.of_algEquiv R (AlgEquiv.opOp R B).symm
  exact (h1.trans_univ h.op).trans_univ h2
end IsMoritaEquivalent

/-! ### 6. Active `[Nontrivial]` Cross-Universe and Non-Full Idempotent Witnesses -/

section Witnesses

/-- Active cross-universe positive witness: `ULift.{1} ℤ : Type 1` (equipped with its canonical
`ℤ`-algebra structure) is `ℤ`-Morita equivalent to `Matrix (Fin 2) (Fin 2) ℤ : Type 0`, realized
via the full idempotent diagonal matrix unit `Matrix.single (0 : Fin 2) 0 (1 : ℤ)`. -/
theorem IsMoritaEquivalent.ulift_int_matrix_two :
    let _ : Algebra ℤ (ULift.{1} ℤ) := RingHom.toAlgebra (Int.castRingHom (ULift.{1} ℤ))
    IsMoritaEquivalent ℤ (ULift.{1} ℤ) (Matrix (Fin 2) (Fin 2) ℤ) := by
  let _ : Algebra ℤ (ULift.{1} ℤ) := RingHom.toAlgebra (Int.castRingHom (ULift.{1} ℤ))
  have hU : IsMoritaEquivalent ℤ (ULift.{1} ℤ) ℤ :=
    IsMoritaEquivalent.of_algEquiv ℤ
      { toFun x := x.down, invFun z := ULift.up z, left_inv _ := rfl, right_inv _ := rfl,
        map_mul' _ _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact hU.trans_univ (IsMoritaEquivalent.matrixOfCommSemiring ℤ ℤ (Fin 2))

/-- Active full-idempotent witness: `Matrix.single (0 : Fin 2) 0 (1 : ℤ)` is an idempotent in the
nontrivial ring `Matrix (Fin 2) (Fin 2) ℤ` generating the entire matrix ring as a two-sided
ideal. -/
theorem Matrix.exists_nontrivial_full_idempotent_fin_two_int :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) ∧
      IsIdempotentElem (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) ∧
      TwoSidedIdeal.span {Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)} = ⊤ :=
  ⟨inferInstance, Matrix.isIdempotentElem_single_one (0 : Fin 2),
    Matrix.twoSidedIdeal_span_single_one_eq_top (0 : Fin 2)⟩

/-- In the nontrivial product ring `ℤ × ℤ`, the first-factor projection `(1, 0)` is idempotent. -/
theorem Int.isIdempotentElem_fst_prod : IsIdempotentElem ((1 : ℤ), (0 : ℤ)) := by
  ext <;> simp

/-- Negative fullness witness: the nonzero idempotent `(1, 0) : ℤ × ℤ` is **not** full
(`TwoSidedIdeal.span {(1, 0)} ≠ ⊤`), because its second coordinate vanishes on the entire generated
two-sided ideal. -/
theorem Int.not_full_fst_idempotent_prod :
    TwoSidedIdeal.span {((1 : ℤ), (0 : ℤ))} ≠ ⊤ := by
  intro htop
  let H : AddSubgroup (ℤ × ℤ) :=
    { carrier := {x | x.2 = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by change (_ + _) = (0 : ℤ); rw [ha, hb, add_zero]
      neg_mem' := fun ha ↦ by change -_ = (0 : ℤ); rw [ha, neg_zero] }
  have hsub : (TwoSidedIdeal.span {((1 : ℤ), (0 : ℤ))} : Set (ℤ × ℤ)) ⊆ H := by
    rw [TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff]
    rintro a _ ⟨⟩ b; change (a * ((1 : ℤ), (0 : ℤ)) * b).2 = 0; simp
  have h1 : ((1 : ℤ), (1 : ℤ)) ∈ TwoSidedIdeal.span {((1 : ℤ), (0 : ℤ))} :=
    htop ▸ TwoSidedIdeal.mem_top (ℤ × ℤ)
  exact one_ne_zero (hsub h1)

/-- The corner ring of the non-full idempotent `(1, 0) : ℤ × ℤ` is canonically isomorphic to `ℤ` via
first-coordinate projection. -/
def Int.cornerFstProdRingEquiv : Int.isIdempotentElem_fst_prod.Corner ≃+* ℤ where
  toFun x := x.val.1
  invFun z := ⟨(z, 0), (Subsemigroup.mem_corner_iff Int.isIdempotentElem_fst_prod).mpr
    ⟨by ext <;> simp, by ext <;> simp⟩⟩
  left_inv x := Subtype.ext <| by
    have h2 : (0 : ℤ) * x.val.2 = x.val.2 :=
      congrArg Prod.snd (Int.isIdempotentElem_fst_prod.mul_corner_val x)
    rw [zero_mul] at h2
    ext <;> [rfl; exact h2]
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Negative Morita witness: `ℤ` (isomorphic to the corner of the non-full idempotent `(1, 0)` in
`ℤ × ℤ`) is **not** `ℤ`-Morita equivalent to `ℤ × ℤ`, demonstrating that the fullness hypothesis
`TwoSidedIdeal.span {e} = ⊤` in `IsIdempotentElem.isMoritaEquivalent_corner` and
`isMoritaEquivalent_tfae` cannot be dropped. -/
theorem Int.not_isMoritaEquivalent_prod_self :
    ¬ IsMoritaEquivalent ℤ ℤ (ℤ × ℤ) := by
  rintro ⟨⟨e⟩⟩
  obtain ⟨P, hPAdd, hPR, hPB, _, hPProg, ⟨⟨gE, hadd, hmul, _⟩⟩⟩ :=
    (e.symm ℤ).exists_progenerator_endOp
  let _ : AddCommGroup P := hPAdd
  let _ : Module ℤ P := hPB
  have _ : Module.IsProgenerator ℤ P := hPProg
  have hEqMod : hPR = hPB := Subsingleton.elim _ _
  subst hEqMod
  have hCentral : Algebra.IsCentral ℤ (Module.End ℤ P) := inferInstance
  let gR : (ℤ × ℤ) ≃+* (Module.End ℤ P)ᵐᵒᵖ := { gE with map_mul' := hmul, map_add' := hadd }
  let u : Module.End ℤ P := (gR ((1 : ℤ), (0 : ℤ))).unop
  have hu_center : u ∈ Subalgebra.center ℤ (Module.End ℤ P) := by
    rw [Subalgebra.mem_center_iff]
    intro h
    obtain ⟨x, hx⟩ := gR.surjective (MulOpposite.op h)
    have hcomm : ((1 : ℤ), (0 : ℤ)) * x = x * ((1 : ℤ), (0 : ℤ)) := mul_comm _ _
    simpa [u, hx] using congrArg (fun y ↦ (gR y).unop) hcomm
  obtain ⟨z, hz⟩ := Algebra.mem_bot.mp (hCentral.out hu_center)
  have hpair : ((1 : ℤ), (0 : ℤ)) = algebraMap ℤ (ℤ × ℤ) z :=
    gR.injective ((MulOpposite.unop_injective hz.symm).trans (by
      change MulOpposite.op (algebraMap ℤ (Module.End ℤ P) z) = gR (algebraMap ℤ (ℤ × ℤ) z)
      simp [eq_intCast]))
  exact one_ne_zero ((congrArg Prod.fst hpair).trans (congrArg Prod.snd hpair).symm)

/-- Evaluation of `Int.cornerFstProdRingEquiv` extracts the first coordinate `x.1.1`. -/
@[simp, grind =]
theorem Int.cornerFstProdRingEquiv_apply (x : Int.isIdempotentElem_fst_prod.Corner) :
    Int.cornerFstProdRingEquiv x = x.val.1 :=
  (rfl)

/-- Negative corner-Morita witness: the corner `Int.isIdempotentElem_fst_prod.Corner` (`≃+* ℤ`) of
the non-full idempotent `(1, 0) : ℤ × ℤ` is **not** `ℤ`-Morita equivalent to `ℤ × ℤ`. -/
theorem Int.not_isMoritaEquivalent_corner_fst_prod :
    ¬ IsMoritaEquivalent ℤ Int.isIdempotentElem_fst_prod.Corner (ℤ × ℤ) := fun h ↦
  Int.not_isMoritaEquivalent_prod_self
    ((IsMoritaEquivalent.of_algEquiv ℤ
      (AlgEquiv.ofCommutes Int.cornerFstProdRingEquiv.symm fun _ ↦
        Subtype.ext (Prod.ext (by simp) (by simp)))).trans ℤ h)
end Witnesses

end
