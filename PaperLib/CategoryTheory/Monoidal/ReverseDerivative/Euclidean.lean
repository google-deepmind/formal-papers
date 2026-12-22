/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.CategoryTheory.Widesubcategory

import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth Maps Between Euclidean Spaces, Adjoint-Fréchet Reverse Derivatives, and Jacobians

This module constructs the smooth Euclidean category `PaperLib.CategoryTheory.EuclideanCat`
($\mathbf{Euc}$) whose objects are finite-dimensional real inner product spaces and whose morphisms
`E ⟶ F` are infinitely differentiable (`C^∞`) maps `E → F`. All constructions and proofs are
established under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

We equip `EuclideanCat` with:
* a `CartesianMonoidalCategory` structure (with induced `BraidedCategory` and `SymmetricCategory`
  structures) via `CartesianMonoidalCategory.ofChosenFiniteProducts` whose terminal unit
  `𝟙_ EuclideanCat` is definitionally `EuclideanCat.space 0` ($\mathbb{R}^0$) and whose binary
  product `E ⊗ F` has underlying space `WithLp 2 (E × F)` definitionally;
* diamond-free `CartesianLeftAdditiveCategory`, `CartesianLeftAdditiveGroupCategory`, and
  `Module ℝ (E ⟶ F)` structures given by pointwise vector operations;
* a `CartesianReverseDerivativeCategory` structure with adjoint-Fréchet reverse derivative
  `(revDeriv f) p = (fderiv ℝ f (WithLp.ofLp p).1).adjoint (WithLp.ofLp p).2`, whose induced forward
  differential combinator `cartDeriv f` evaluates the Fréchet derivative
  `(cartDeriv f) p = fderiv ℝ f (WithLp.ofLp p).1 (WithLp.ofLp p).2` and recovers the Euclidean
  gradient `_root_.gradient` on scalar objectives `E ⟶ space 1`.

We further establish the continuous-linear and `IsLinearMap ℝ` characterizations of `IsDiffLinear`
and the general adjoint formula for `linearDagger`, matrix morphisms (`ofMatrix`) and coordinate
Jacobian matrix formulas (`jacobianMatrix`) on `EuclideanCat.space n`, finite limits in the wide
subcategory `LinearSubcat` of differential-linear morphisms via finite-dimensional kernels,
additive/ordered-ring equivalences for global elements (`pointEquiv`, `scalarEquiv`,
`scalarRingEquiv`), and concrete quadratic, bilinear, and **RD.7** composition-order witnesses.

## Main definitions

* `PaperLib.CategoryTheory.EuclideanCat`, `PaperLib.CategoryTheory.EuclideanCat.of`,
  `PaperLib.CategoryTheory.EuclideanCat.space`, `PaperLib.CategoryTheory.EuclideanCat.Hom`,
  `PaperLib.CategoryTheory.EuclideanCat.instCategory`: bundled finite-dimensional real inner
  product spaces and smooth maps `ContDiff ℝ ∞`.
* `PaperLib.CategoryTheory.EuclideanCat.prodObj`,
  `PaperLib.CategoryTheory.EuclideanCat.instCartesianMonoidalCategory`,
  `PaperLib.CategoryTheory.EuclideanCat.instBraidedCategory`,
  `PaperLib.CategoryTheory.EuclideanCat.instSymmetricCategory`,
  `PaperLib.CategoryTheory.EuclideanCat.instCartesianLeftAdditiveCategory`,
  `PaperLib.CategoryTheory.EuclideanCat.instCartesianLeftAdditiveGroupCategory`,
  `PaperLib.CategoryTheory.EuclideanCat.instModuleRealHom`: chosen `L²` finite products, symmetric
  monoidal structure, and pointwise Cartesian left-additive real vector space structure.
* `PaperLib.CategoryTheory.EuclideanCat.eucRevDeriv`,
  `PaperLib.CategoryTheory.EuclideanCat.instCartesianReverseDerivativeCategory`: adjoint-Fréchet
  reverse derivative combinator (**RD.1**–**RD.7**).
* `PaperLib.CategoryTheory.EuclideanCat.ofCLM`, `PaperLib.CategoryTheory.EuclideanCat.ofMatrix`,
  `PaperLib.CategoryTheory.EuclideanCat.diffLinearProperty`,
  `PaperLib.CategoryTheory.EuclideanCat.LinearSubcat`,
  `PaperLib.CategoryTheory.EuclideanCat.jacobianMatrix`,
  `PaperLib.CategoryTheory.EuclideanCat.pointEquiv`,
  `PaperLib.CategoryTheory.EuclideanCat.scalarEquiv`,
  `PaperLib.CategoryTheory.EuclideanCat.scalarRingEquiv`: continuous linear and matrix embeddings,
  wide linear subcategory, coordinate Jacobian matrix, and global-element equivalences and ordered
  scalar ring structure.

## Main results

* `PaperLib.CategoryTheory.EuclideanCat.revDeriv_apply`,
  `PaperLib.CategoryTheory.EuclideanCat.cartDeriv_apply`,
  `PaperLib.CategoryTheory.EuclideanCat.revDeriv_toSpaceOne_eq_gradient`: Fréchet adjoint, forward
  Fréchet derivative, and Euclidean gradient specialization formulas.
* `PaperLib.CategoryTheory.EuclideanCat.isDiffLinear_ofCLM`,
  `PaperLib.CategoryTheory.EuclideanCat.isDiffLinear_iff_isLinearMap`,
  `PaperLib.CategoryTheory.EuclideanCat.isDiffLinear_iff_exists_clm`,
  `PaperLib.CategoryTheory.EuclideanCat.linearDagger_apply`,
  `PaperLib.CategoryTheory.EuclideanCat.linearDagger_ofCLM`,
  `PaperLib.CategoryTheory.EuclideanCat.inner_linearDagger_of_isDiffLinear`: characterization of
  differential-linear maps via `ℝ`-linear / continuous linear maps and identification of
  `linearDagger` with `ContinuousLinearMap.adjoint`.
* `PaperLib.CategoryTheory.EuclideanCat.instHasEqualizersLinearSubcat`,
  `PaperLib.CategoryTheory.EuclideanCat.instHasFiniteLimitsLinearSubcat`: equalizers via
  finite-dimensional kernels and existence of all finite limits in `LinearSubcat`.
* `PaperLib.CategoryTheory.EuclideanCat.ofMatrix_id`,
  `PaperLib.CategoryTheory.EuclideanCat.ofMatrix_comp`,
  `PaperLib.CategoryTheory.EuclideanCat.isDiffLinear_ofMatrix`,
  `PaperLib.CategoryTheory.EuclideanCat.isDiffLinear_iff_exists_matrix`,
  `PaperLib.CategoryTheory.EuclideanCat.linearDagger_ofMatrix`: matrix morphisms on
  `EuclideanCat.space n` and matrix transpose daggers.
* `PaperLib.CategoryTheory.EuclideanCat.ofLp_cartDeriv_toLp`,
  `PaperLib.CategoryTheory.EuclideanCat.ofLp_revDeriv_toLp`: coordinate Jacobian matrix and
  forward/reverse matrix-vector multiplication formulas ($J_f(x) u$ and $J_f(x)^{\mathsf{T}} v$).
* `PaperLib.CategoryTheory.EuclideanCat.sqMap`,
  `PaperLib.CategoryTheory.EuclideanCat.not_isDiffLinear_sqMap`,
  `PaperLib.CategoryTheory.EuclideanCat.linearDagger_sqMap`,
  `PaperLib.CategoryTheory.EuclideanCat.mulMap`,
  `PaperLib.CategoryTheory.EuclideanCat.revDeriv_revDeriv_mulMap_fst_apply`,
  `PaperLib.CategoryTheory.EuclideanCat.not_isDiffLinear_mulMap`,
  `PaperLib.CategoryTheory.EuclideanCat.isDiffLinear_ofMatrix_three`,
  `PaperLib.CategoryTheory.euclidean_not_postcomp_prodInterchange`: concrete quadratic, bilinear,
  linear, and **RD.7** composition-order witnesses.

## References

* R. F. Blute, J. R. B. Cockett, and R. A. G. Seely, *Cartesian Differential Categories*,
  Theory and Applications of Categories 22(23) (2009), 622–672.
  DOI: `10.70930/tac/y9rglypb`.
* R. Cockett, G. Cruttwell, J. Gallagher, J.-S. P. Lemay, B. MacAdam, G. Plotkin, and D. Pronk,
  *Reverse Derivative Categories*, 28th EACSL Annual Conference on Computer Science Logic
  (CSL 2020), LIPIcs 152, 2020, 18:1–18:16.
  DOI: `10.4230/LIPIcs.CSL.2020.18`.
* G. S. H. Cruttwell, B. Gavranović, N. Ghani, P. Wilson, and F. Zanasi,
  *Categorical Foundations of Gradient-Based Learning*, Programming Languages and Systems
  (ESOP 2022), Springer, 2022, 1–28.
  DOI: `10.1007/978-3-030-99336-8_1`.
* S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics,
  Springer-Verlag, 1971.
  DOI: `10.1007/978-1-4612-9839-7`.
* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Mathematical Society Lecture Note
  Series, Cambridge University Press, 2006.
  DOI: `10.1017/CBO9780511550812`.
* E. Riehl, *Category Theory in Context*, Dover Publications, 2017.
  ISBN: `048680903X`.
* Dan Shiebler, *Generalized Optimization: A First Step Towards Category Theoretic Learning
  Theory*, arXiv:2109.10262 (2021) (source licensed under CC BY 4.0).

## Tags

reverse derivative category, Cartesian differential category, Euclidean space, Fréchet derivative,
Hilbert adjoint, gradient, Jacobian matrix
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.CartesianMonoidalCategory
open _root_.CategoryTheory.Limits
open scoped ContDiff InnerProductSpace Matrix

/-! ### 1. Objects, smooth morphisms, and category structure -/

/-- Bundled finite-dimensional real inner product spaces (Euclidean vector spaces), forming the
objects of the smooth Euclidean category `EuclideanCat`. -/
structure EuclideanCat : Type 1 where
  /-- Underlying type of vectors. -/
  carrier : Type
  /-- Canonical normed abelian group structure on `carrier`. -/
  [normedAddCommGroup : NormedAddCommGroup carrier]
  /-- Real inner product space structure on `carrier`. -/
  [innerProductSpace : InnerProductSpace ℝ carrier]
  /-- Finite-dimensionality of `carrier` over `ℝ`. -/
  [finiteDimensional : FiniteDimensional ℝ carrier]

namespace EuclideanCat

/-- Coercion from an object of `EuclideanCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort EuclideanCat Type :=
  ⟨EuclideanCat.carrier⟩

attribute [coe] EuclideanCat.carrier
attribute [instance] normedAddCommGroup innerProductSpace finiteDimensional

/-- Bundle a finite-dimensional real inner product space as an object of `EuclideanCat`. -/
abbrev of (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    EuclideanCat where
  carrier := E

/-- The standard `n`-dimensional real coordinate space `EuclideanSpace ℝ (Fin n)` as an object of
`EuclideanCat`. -/
noncomputable abbrev space (n : ℕ) : EuclideanCat where
  carrier := EuclideanSpace ℝ (Fin n)

/-- Definitional unfolding of `EuclideanCat.space`. -/
theorem space_def (n : ℕ) :
    (space n).carrier = EuclideanSpace ℝ (Fin n) := rfl

/-- A morphism `Hom E F` in `EuclideanCat` is an infinitely differentiable (`C^∞`) map `E → F`. -/
@[ext]
structure Hom (E F : EuclideanCat) : Type where
  /-- Underlying function between Euclidean vector spaces. -/
  toFun : E → F
  /-- Smoothness (`ContDiff ℝ ∞`) of `toFun`. -/
  smooth : ContDiff ℝ ∞ toFun

/-- `FunLike` instance on `EuclideanCat.Hom E F`. -/
instance instFunLike (E F : EuclideanCat) : FunLike (Hom E F) E F where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Category structure on `EuclideanCat` with `C^∞` maps, identities, and diagrammatic composition
`f ≫ g = g ∘ f`. -/
instance instCategory : Category.{0} EuclideanCat where
  Hom := Hom
  id _ := ⟨id, contDiff_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.smooth.comp f.smooth⟩

/-- Function coercion on `EuclideanCat.Hom E F`. -/
instance instCoeFunHom (E F : EuclideanCat) : CoeFun (Hom E F) (fun _ ↦ E → F) :=
  ⟨Hom.toFun⟩

/-- Function coercion on categorical morphisms `E ⟶ F` in `EuclideanCat`. -/
instance instCoeFunQuiverHom (E F : EuclideanCat) : CoeFun (E ⟶ F) (fun _ ↦ E → F) :=
  ⟨Hom.toFun⟩

attribute [coe] Hom.toFun

/-- Pointwise extensionality for categorical morphisms `E ⟶ F` in `EuclideanCat`. -/
@[ext]
theorem hom_ext {E F : EuclideanCat} {f g : E ⟶ F} (h : ∀ x : E, f x = g x) : f = g :=
  Hom.ext (funext h)

/-- Every morphism `f : E ⟶ F` in `EuclideanCat` is infinitely differentiable (`ContDiff ℝ ∞`). -/
@[fun_prop]
theorem contDiff_hom {E F : EuclideanCat} (f : E ⟶ F) : ContDiff ℝ ∞ (f : E → F) :=
  f.smooth

/-- Every morphism `f : E ⟶ F` in `EuclideanCat` is differentiable at every basepoint `x : E`. -/
@[fun_prop]
theorem differentiableAt_hom {E F : EuclideanCat} (f : E ⟶ F) (x : E) :
    DifferentiableAt ℝ (f : E → F) x :=
  (f.smooth.differentiable (by simp)).differentiableAt

@[simp]
theorem mk_apply {E F : EuclideanCat} (fn : E → F) (hfn : ContDiff ℝ ∞ fn) (x : E) :
    (⟨fn, hfn⟩ : E ⟶ F) x = fn x := rfl

@[simp]
theorem id_apply (E : EuclideanCat) (x : E) : (𝟙 E : E ⟶ E) x = x := rfl

@[simp]
theorem comp_apply {E F G : EuclideanCat} (f : E ⟶ F) (g : F ⟶ G) (x : E) :
    (f ≫ g) x = g (f x) := rfl

/-! ### 2. Chosen `L²` finite products and `CartesianMonoidalCategory` structure -/

/-- Orthogonal direct-sum `L²` product `WithLp 2 (E × F)` of two Euclidean spaces `E` and `F`. -/
noncomputable abbrev prodObj (E F : EuclideanCat) : EuclideanCat where
  carrier := WithLp 2 (E × F)

/-- Definitional unfolding of `prodObj`. -/
theorem prodObj_def (E F : EuclideanCat) :
    (prodObj E F).carrier = WithLp 2 (E × F) := rfl

/-- Chosen terminal limit cone in `EuclideanCat` with tip `EuclideanCat.space 0`
($\mathbb{R}^0$). -/
noncomputable abbrev terminalLimitCone : LimitCone (Functor.empty.{0} EuclideanCat) where
  cone := asEmptyCone (space 0)
  isLimit :=
    { lift := fun _ ↦ ⟨fun _ ↦ 0, contDiff_const⟩
      fac := fun _ j ↦ j.as.elim
      uniq := fun _ m _ ↦ hom_ext fun x ↦ Subsingleton.elim (α := ↥(space 0)) (m x) 0 }

/-- Chosen binary product limit cone in `EuclideanCat` with tip `prodObj E F`. -/
noncomputable abbrev binaryProductLimitCone (E F : EuclideanCat) : LimitCone (pair E F) where
  cone := BinaryFan.mk (P := prodObj E F)
    ⟨fun p ↦ (WithLp.ofLp p).1, (WithLp.fstL 2 ℝ E F).contDiff⟩
    ⟨fun p ↦ (WithLp.ofLp p).2, (WithLp.sndL 2 ℝ E F).contDiff⟩
  isLimit := BinaryFan.IsLimit.mk _
    (fun f g ↦ ⟨fun x ↦ WithLp.toLp 2 (f x, g x),
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.contDiff).comp
        (f.smooth.prodMk g.smooth)⟩)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun f g m hf hg ↦ hom_ext fun x ↦ by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (congrArg (fun h ↦ h x) hf) (congrArg (fun h ↦ h x) hg))

/-- Chosen `CartesianMonoidalCategory` structure on `EuclideanCat` with unit `EuclideanCat.space 0`
and tensor product `WithLp 2 (E × F)`. -/
@[instance_reducible]
noncomputable instance instCartesianMonoidalCategory : CartesianMonoidalCategory EuclideanCat :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone

/-- Canonical braided monoidal structure on `EuclideanCat` induced by its Cartesian product. -/
@[instance_reducible]
noncomputable instance instBraidedCategory : BraidedCategory EuclideanCat :=
  .ofCartesianMonoidalCategory

/-- Canonical symmetric monoidal structure on `EuclideanCat`. -/
@[instance_reducible]
noncomputable instance instSymmetricCategory : SymmetricCategory EuclideanCat := inferInstance

/-- The monoidal unit `𝟙_ EuclideanCat` is definitionally `EuclideanCat.space 0`. -/
theorem tensorUnit_eq : (𝟙_ EuclideanCat) = space 0 := rfl

/-- The carrier of the monoidal unit `𝟙_ EuclideanCat` has a unique element `0`. -/
instance instUniqueTensorUnit : Unique ↥(𝟙_ EuclideanCat) :=
  (WithLp.equiv 2 (Fin 0 → ℝ)).unique

/-- The carrier of `E ⊗ F` in `EuclideanCat` is definitionally `WithLp 2 (E × F)`. -/
theorem carrier_tensorObj (E F : EuclideanCat) :
    (E ⊗ F).carrier = WithLp 2 (E × F) := rfl

/-- Orthogonal direct-sum inner product formula on `E ⊗ F`. -/
theorem tensorObj_inner_apply (E F : EuclideanCat) (p q : ↥(E ⊗ F)) :
    ⟪p, q⟫_ℝ = ⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ := rfl

@[simp]
theorem fst_apply (E F : EuclideanCat) (p : ↥(E ⊗ F)) :
    (fst E F) p = (WithLp.ofLp p).1 := rfl

@[simp]
theorem snd_apply (E F : EuclideanCat) (p : ↥(E ⊗ F)) :
    (snd E F) p = (WithLp.ofLp p).2 := rfl

@[simp]
theorem lift_apply {T E F : EuclideanCat} (f : T ⟶ E) (g : T ⟶ F) (x : T) :
    (lift f g) x = WithLp.toLp 2 (f x, g x) := rfl

/-- Applying `WithLp.ofLp` to `(lift f g) x` recovers `(f x, g x)` definitionally. -/
theorem ofLp_lift_apply {T E F : EuclideanCat} (f : T ⟶ E) (g : T ⟶ F) (x : T) :
    WithLp.ofLp ((lift f g) x) = (f x, g x) := rfl

@[simp]
theorem tensorHom_apply {E₁ F₁ E₂ F₂ : EuclideanCat} (f : E₁ ⟶ F₁) (g : E₂ ⟶ F₂)
    (p : ↥(E₁ ⊗ E₂)) :
    (f ⊗ₘ g) p = WithLp.toLp 2 (f (WithLp.ofLp p).1, g (WithLp.ofLp p).2) := rfl

/-- Applying `WithLp.ofLp` to `(f ⊗ₘ g) p` recovers `(f p.1, g p.2)` definitionally. -/
theorem ofLp_tensorHom_apply {E₁ F₁ E₂ F₂ : EuclideanCat} (f : E₁ ⟶ F₁) (g : E₂ ⟶ F₂)
    (p : ↥(E₁ ⊗ E₂)) :
    WithLp.ofLp ((f ⊗ₘ g) p) = (f (WithLp.ofLp p).1, g (WithLp.ofLp p).2) := rfl

@[simp]
theorem whiskerLeft_apply (E : EuclideanCat) {F₁ F₂ : EuclideanCat} (g : F₁ ⟶ F₂)
    (p : ↥(E ⊗ F₁)) :
    (E ◁ g) p = WithLp.toLp 2 ((WithLp.ofLp p).1, g (WithLp.ofLp p).2) := rfl

@[simp]
theorem whiskerRight_apply {E₁ E₂ : EuclideanCat} (f : E₁ ⟶ E₂) (F : EuclideanCat)
    (p : ↥(E₁ ⊗ F)) :
    (f ▷ F) p = WithLp.toLp 2 (f (WithLp.ofLp p).1, (WithLp.ofLp p).2) := rfl

@[simp]
theorem associator_hom_apply (E F G : EuclideanCat) (p : ↥((E ⊗ F) ⊗ G)) :
    (α_ E F G).hom p =
      WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).1,
        WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).2, (WithLp.ofLp p).2)) := rfl

@[simp]
theorem associator_inv_apply (E F G : EuclideanCat) (p : ↥(E ⊗ (F ⊗ G))) :
    (α_ E F G).inv p =
      WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp p).1, (WithLp.ofLp (WithLp.ofLp p).2).1),
        (WithLp.ofLp (WithLp.ofLp p).2).2) := rfl

@[simp]
theorem braiding_hom_apply (E F : EuclideanCat) (p : ↥(E ⊗ F)) :
    (β_ E F).hom p = WithLp.toLp 2 ((WithLp.ofLp p).2, (WithLp.ofLp p).1) := by
  rw [← CartesianMonoidalCategory.lift_snd_fst]
  rfl

@[simp]
theorem braiding_inv_apply (E F : EuclideanCat) (p : ↥(F ⊗ E)) :
    (β_ E F).inv p = WithLp.toLp 2 ((WithLp.ofLp p).2, (WithLp.ofLp p).1) := by
  have h : (β_ E F).inv = lift (snd F E) (fst F E) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h]
  rfl

@[simp]
theorem toUnit_apply (E : EuclideanCat) (x : E) : (toUnit E) x = 0 := rfl

/-! ### 3. Pointwise Cartesian left-additive, abelian group, and `ℝ`-module hom-structure -/

/-- Pointwise `CartesianLeftAdditiveCategory` structure on `EuclideanCat`. -/
@[instance_reducible]
noncomputable instance instCartesianLeftAdditiveCategory :
    CartesianLeftAdditiveCategory EuclideanCat where
  homMonoid E F :=
    { zero := ⟨fun _ ↦ 0, contDiff_const⟩
      add := fun f g ↦ ⟨fun x ↦ f x + g x, f.smooth.add g.smooth⟩
      nsmul := fun n f ↦ ⟨fun x ↦ n • f x, by
        simpa [Nat.cast_smul_eq_nsmul ℝ n] using f.smooth.const_smul (n : ℝ)⟩
      add_assoc := fun f g h ↦ hom_ext fun x ↦ add_assoc (f x) (g x) (h x)
      zero_add := fun f ↦ hom_ext fun x ↦ zero_add (f x)
      add_zero := fun f ↦ hom_ext fun x ↦ add_zero (f x)
      nsmul_zero := fun f ↦ hom_ext fun x ↦ zero_nsmul (f x)
      nsmul_succ := fun n f ↦ hom_ext fun x ↦ succ_nsmul (f x) n
      add_comm := fun f g ↦ hom_ext fun x ↦ add_comm (f x) (g x) }
  comp_add _ _ _ := rfl
  comp_zero _ := rfl
  add_fst _ _ := rfl
  zero_fst := rfl
  add_snd _ _ := rfl
  zero_snd := rfl

/-- Pointwise `CartesianLeftAdditiveGroupCategory` structure on `EuclideanCat`, extending
`instCartesianLeftAdditiveCategory` without typeclass diamonds. -/
@[instance_reducible]
noncomputable instance instCartesianLeftAdditiveGroupCategory :
    CartesianLeftAdditiveGroupCategory EuclideanCat where
  homNeg _ _ := ⟨fun f ↦ ⟨fun x ↦ -f x, f.smooth.neg⟩⟩
  homSub _ _ := ⟨fun f g ↦ ⟨fun x ↦ f x - g x, f.smooth.sub g.smooth⟩⟩
  homZSMul _ _ := ⟨fun z f ↦ ⟨fun x ↦ z • f x, by
    simpa [Int.cast_smul_eq_zsmul ℝ z] using f.smooth.const_smul (z : ℝ)⟩⟩
  sub_eq_add_neg f g := hom_ext fun x ↦ sub_eq_add_neg (f x) (g x)
  neg_add_cancel f := hom_ext fun x ↦ neg_add_cancel (f x)
  zsmul_zero' f := hom_ext fun x ↦ zero_zsmul (f x)
  zsmul_succ' n f := hom_ext fun x ↦ SubNegMonoid.zsmul_succ' n (f x)
  zsmul_neg' n f := hom_ext fun x ↦ SubNegMonoid.zsmul_neg' n (f x)

/-- Pointwise real vector space structure on smooth morphisms `E ⟶ F` in `EuclideanCat`. -/
noncomputable instance instModuleRealHom (E F : EuclideanCat) : Module ℝ (E ⟶ F) where
  smul c f := ⟨fun x ↦ c • f x, f.smooth.const_smul c⟩
  one_smul _ := hom_ext fun _ ↦ one_smul ℝ _
  mul_smul _ _ _ := hom_ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := hom_ext fun _ ↦ smul_zero _
  smul_add _ _ _ := hom_ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := hom_ext fun _ ↦ add_smul _ _ _
  zero_smul _ := hom_ext fun _ ↦ zero_smul ℝ _

@[simp]
theorem zero_apply {E F : EuclideanCat} (x : E) : (0 : E ⟶ F) x = 0 := rfl

@[simp]
theorem add_apply {E F : EuclideanCat} (f g : E ⟶ F) (x : E) :
    (f + g) x = f x + g x := rfl

@[simp]
theorem neg_apply {E F : EuclideanCat} (f : E ⟶ F) (x : E) :
    (-f) x = -f x := rfl

@[simp]
theorem sub_apply {E F : EuclideanCat} (f g : E ⟶ F) (x : E) :
    (f - g) x = f x - g x := rfl

@[simp]
theorem smul_apply {E F : EuclideanCat} (c : ℝ) (f : E ⟶ F) (x : E) :
    (c • f) x = c • f x := rfl

@[simp]
theorem inlCart_apply (E F : EuclideanCat) (x : E) :
    (inlCart E F) x = WithLp.toLp 2 (x, 0) := by
  rw [inlCart_def, lift_apply, id_apply, zero_apply]

@[simp]
theorem inrCart_apply (E F : EuclideanCat) (y : F) :
    (inrCart E F) y = WithLp.toLp 2 (0, y) := by
  rw [inrCart_def, lift_apply, zero_apply, id_apply]

@[simp]
theorem prodInterchange_apply (A B D E : EuclideanCat) (p : ↥((A ⊗ B) ⊗ (D ⊗ E))) :
    (prodInterchange A B D E) p =
      WithLp.toLp 2
        (WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).1, (WithLp.ofLp (WithLp.ofLp p).2).1),
         WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).2, (WithLp.ofLp (WithLp.ofLp p).2).2)) := by
  rw [prodInterchange_def, lift_apply, tensorHom_apply, tensorHom_apply, fst_apply, fst_apply,
    snd_apply, snd_apply]

/-! ### 4. Adjoint-Fréchet reverse derivative and **RD.1**--**RD.7** -/

/-- Smoothness (`ContDiff ℝ ∞`) of the adjoint-Fréchet reverse derivative
`p ↦ (fderiv ℝ f p.1).adjoint p.2` for a morphism `f : E ⟶ F` in `EuclideanCat`. -/
theorem contDiff_adjoint_fderiv {E F : EuclideanCat} (f : E ⟶ F) :
    ContDiff ℝ ∞
      (fun p : ↥(E ⊗ F) ↦ (fderiv ℝ f (WithLp.ofLp p).1).adjoint (WithLp.ofLp p).2) := by
  have hfd : ContDiff ℝ ∞ (fun p : ↥(E ⊗ F) ↦ fderiv ℝ f (WithLp.ofLp p).1) :=
    (f.smooth.fderiv_right (m := ∞) (by simp)).comp (WithLp.fstL 2 ℝ E F).contDiff
  have hadj : ContDiff ℝ ∞ (ContinuousLinearMap.adjoint : (E →L[ℝ] F) → (F →L[ℝ] E)) :=
    (ContinuousLinearMap.adjoint : (E →L[ℝ] F) ≃ₗᵢ[ℝ] (F →L[ℝ] E)).contDiff
  exact (hadj.comp hfd).clm_apply (WithLp.sndL 2 ℝ E F).contDiff

/-- Adjoint-Fréchet reverse derivative morphism `E ⊗ F ⟶ E` sending `(x, dy)` to
`(fderiv ℝ f x).adjoint dy`. -/
@[expose]
noncomputable def eucRevDeriv {E F : EuclideanCat} (f : E ⟶ F) : E ⊗ F ⟶ E where
  toFun p := (fderiv ℝ f (WithLp.ofLp p).1).adjoint (WithLp.ofLp p).2
  smooth := contDiff_adjoint_fderiv f

/-- Definitional unfolding of `eucRevDeriv`. -/
theorem eucRevDeriv_def {E F : EuclideanCat} (f : E ⟶ F) (p : ↥(E ⊗ F)) :
    (eucRevDeriv f) p = (fderiv ℝ f (WithLp.ofLp p).1).adjoint (WithLp.ofLp p).2 := rfl

/-- Directional derivative of `eucRevDeriv k` along a pure cotangent perturbation `(0, dy)` at any
basepoint `(x₀, y₀)`. -/
private theorem fderiv_eucRevDeriv_inr {X Y : EuclideanCat} (k : X ⟶ Y) (x₀ : X) (y₀ dy : Y) :
    fderiv ℝ (eucRevDeriv k) (WithLp.toLp 2 (x₀, y₀)) (WithLp.toLp 2 (0, dy)) =
      (fderiv ℝ k x₀).adjoint dy := by
  let p₀ : ↥(X ⊗ Y) := WithLp.toLp 2 (x₀, (0 : Y))
  let ι : Y →L[ℝ] ↥(X ⊗ Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ X Y)
  have hφ : HasFDerivAt (fun y : Y ↦ p₀ + ι y) ι y₀ :=
    ι.hasFDerivAt.const_add p₀
  have heq :
      (fun y : Y ↦ p₀ + ι y) = (fun y : Y ↦ (WithLp.toLp 2 (x₀, y) : ↥(X ⊗ Y))) := by
    ext y
    apply WithLp.ofLp_injective 2
    change (x₀, (0 : Y)) + (0, y) = (x₀, y)
    simp
  rw [heq] at hφ
  have hcomp :
      HasFDerivAt (fun y : Y ↦ (eucRevDeriv k) (WithLp.toLp 2 (x₀, y)))
        ((fderiv ℝ (eucRevDeriv k) (WithLp.toLp 2 (x₀, y₀))).comp ι) y₀ :=
    (differentiableAt_hom (eucRevDeriv k) (WithLp.toLp 2 (x₀, y₀))).hasFDerivAt.comp y₀ hφ
  have hlin :
      HasFDerivAt (fun y : Y ↦ (fderiv ℝ k x₀).adjoint y) (fderiv ℝ k x₀).adjoint y₀ :=
    (fderiv ℝ k x₀).adjoint.hasFDerivAt
  have huniq :
      (fderiv ℝ (eucRevDeriv k) (WithLp.toLp 2 (x₀, y₀))).comp ι = (fderiv ℝ k x₀).adjoint :=
    hcomp.unique hlin
  simpa [ι] using DFunLike.congr_fun huniq dy

/-- Projecting `eucRevDeriv (eucRevDeriv k)` onto its second factor evaluates `fderiv ℝ k x₀ dx`
for every basepoint `(x₀, y₀)` and tangent vector `dx`. -/
private theorem snd_eucRevDeriv_eucRevDeriv {X Y : EuclideanCat} (k : X ⟶ Y)
    (x₀ : X) (y₀ : Y) (dx : X) :
    (WithLp.ofLp
      ((eucRevDeriv (eucRevDeriv k))
        (WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₀), dx)))).2 =
      fderiv ℝ k x₀ dx := by
  refine ext_inner_right ℝ fun dy ↦ ?_
  calc
    ⟪(WithLp.ofLp
        ((eucRevDeriv (eucRevDeriv k))
          (WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₀), dx)))).2, dy⟫_ℝ
      = ⟪(eucRevDeriv (eucRevDeriv k))
          (WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₀), dx)),
          (WithLp.toLp 2 (0, dy) : ↥(X ⊗ Y))⟫_ℝ := by
          simp [tensorObj_inner_apply]
    _ = ⟪dx, fderiv ℝ (eucRevDeriv k) (WithLp.toLp 2 (x₀, y₀)) (WithLp.toLp 2 (0, dy))⟫_ℝ := by
          rw [eucRevDeriv_def]
          exact ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = ⟪dx, (fderiv ℝ k x₀).adjoint dy⟫_ℝ := by
          rw [fderiv_eucRevDeriv_inr]
    _ = ⟪fderiv ℝ k x₀ dx, dy⟫_ℝ := by
          rw [ContinuousLinearMap.adjoint_inner_right]

/-- Pointwise evaluation of `(inlCart X Y ⊗ₘ 𝟙 X) ≫ eucRevDeriv (eucRevDeriv k) ≫ snd X Y`. -/
private theorem eucCartDeriv_apply {X Y : EuclideanCat} (k : X ⟶ Y) (p : ↥(X ⊗ X)) :
    ((inlCart X Y ⊗ₘ 𝟙 X) ≫ eucRevDeriv (eucRevDeriv k) ≫ snd X Y) p =
      fderiv ℝ k (WithLp.ofLp p).1 (WithLp.ofLp p).2 := by
  rw [tensorHom_id, comp_apply, comp_apply, whiskerRight_apply, inlCart_apply, snd_apply]
  exact snd_eucRevDeriv_eucRevDeriv k (WithLp.ofLp p).1 0 (WithLp.ofLp p).2

/-- Explicit Fréchet derivative of the bundled first derivative `p ↦ fderiv ℝ f p.1 p.2` on
`E ⊗ E`. -/
private theorem fderiv_bundled_fderiv_apply {E F : EuclideanCat} (f : E ⟶ F) (x u v w : E) :
    fderiv ℝ (fun p : ↥(E ⊗ E) ↦ fderiv ℝ f (WithLp.ofLp p).1 (WithLp.ofLp p).2)
        (WithLp.toLp 2 (x, u)) (WithLp.toLp 2 (v, w)) =
      fderiv ℝ (fderiv ℝ f) x v u + fderiv ℝ f x w := by
  have hDf_smooth : ContDiff ℝ ∞ (fderiv ℝ f) := f.smooth.fderiv_right (m := ∞) (by simp)
  have hDf_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hDf_smooth.differentiable (by simp)).differentiableAt
  have h1 :
      HasFDerivAt (fun p : ↥(E ⊗ E) ↦ fderiv ℝ f (WithLp.fstL 2 ℝ E E p))
        ((fderiv ℝ (fderiv ℝ f) x).comp (WithLp.fstL 2 ℝ E E)) (WithLp.toLp 2 (x, u)) :=
    hDf_diff.hasFDerivAt.comp (WithLp.toLp 2 (x, u)) (WithLp.fstL 2 ℝ E E).hasFDerivAt
  have h2 :
      HasFDerivAt (WithLp.sndL 2 ℝ E E) (WithLp.sndL 2 ℝ E E) (WithLp.toLp 2 (x, u)) :=
    (WithLp.sndL 2 ℝ E E).hasFDerivAt
  have hclm := h1.clm_apply h2
  simpa [add_comm] using DFunLike.congr_fun hclm.fderiv (WithLp.toLp 2 (v, w))

/-- `CartesianReverseDerivativeCategory` structure on `EuclideanCat` given by the adjoint-Fréchet
reverse derivative `revDeriv f (x, dy) = (fderiv ℝ f x).adjoint dy`. -/
@[instance_reducible]
noncomputable instance instCartesianReverseDerivativeCategory :
    CartesianReverseDerivativeCategory EuclideanCat where
  revDeriv := eucRevDeriv
  revDeriv_add {A B} f g := hom_ext fun p ↦ by
    have hadd :
        fderiv ℝ (f + g : A ⟶ B) p.fst = fderiv ℝ f p.fst + fderiv ℝ g p.fst :=
      ((differentiableAt_hom f _).hasFDerivAt.add (differentiableAt_hom g _).hasFDerivAt).fderiv
    simp [eucRevDeriv_def, hadd]
  revDeriv_zero {A B} := hom_ext fun p ↦ by
    have hzero : fderiv ℝ (0 : A ⟶ B) p.fst = 0 := fderiv_const_apply 0
    simp [eucRevDeriv_def, hzero]
  lift_add_revDeriv a b c f := hom_ext fun z ↦ by
    simp [eucRevDeriv_def]
  lift_zero_revDeriv a f := hom_ext fun z ↦ by
    simp [eucRevDeriv_def]
  revDeriv_id A := hom_ext fun p ↦ by
    have hid : fderiv ℝ (𝟙 A : A ⟶ A) p.fst = ContinuousLinearMap.id ℝ A :=
      (hasFDerivAt_id p.fst).fderiv
    simp [eucRevDeriv_def, hid, ContinuousLinearMap.adjoint_id]
  revDeriv_fst A B := hom_ext fun p ↦ by
    have hfst : fderiv ℝ (fst A B) p.fst = WithLp.fstL 2 ℝ A B :=
      (WithLp.fstL 2 ℝ A B).fderiv
    refine ext_inner_right ℝ fun q ↦ ?_
    rw [eucRevDeriv_def]
    dsimp only [WithLp.fst, WithLp.snd] at hfst ⊢
    rw [hfst]
    calc
      ⟪(WithLp.fstL 2 ℝ A B).adjoint (WithLp.ofLp p).2, q⟫_ℝ
        = ⟪(WithLp.ofLp p).2, WithLp.fstL 2 ℝ A B q⟫_ℝ :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪((snd (A ⊗ B) A ≫ inlCart A B) p : ↥(A ⊗ B)), q⟫_ℝ := by
            simp [tensorObj_inner_apply]
  revDeriv_snd A B := hom_ext fun p ↦ by
    have hsnd : fderiv ℝ (snd A B) p.fst = WithLp.sndL 2 ℝ A B :=
      (WithLp.sndL 2 ℝ A B).fderiv
    refine ext_inner_right ℝ fun q ↦ ?_
    rw [eucRevDeriv_def]
    dsimp only [WithLp.fst, WithLp.snd] at hsnd ⊢
    rw [hsnd]
    calc
      ⟪(WithLp.sndL 2 ℝ A B).adjoint (WithLp.ofLp p).2, q⟫_ℝ
        = ⟪(WithLp.ofLp p).2, WithLp.sndL 2 ℝ A B q⟫_ℝ :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪((snd (A ⊗ B) B ≫ inrCart A B) p : ↥(A ⊗ B)), q⟫_ℝ := by
            simp [tensorObj_inner_apply]
  revDeriv_lift {A B D} f g := hom_ext fun p ↦ by
    let e : (B × D) ≃L[ℝ] ↥(B ⊗ D) := (WithLp.prodContinuousLinearEquiv 2 ℝ B D).symm
    have hpair :
        HasFDerivAt (lift f g)
          (e.toContinuousLinearMap.comp
            ((fderiv ℝ f p.fst).prod (fderiv ℝ g p.fst)))
          p.fst :=
      e.toContinuousLinearMap.hasFDerivAt.comp p.fst
        ((differentiableAt_hom f _).hasFDerivAt.prodMk (differentiableAt_hom g _).hasFDerivAt)
    refine ext_inner_right ℝ fun u ↦ ?_
    calc
      ⟪(eucRevDeriv (lift f g)) p, u⟫_ℝ
        = ⟪p.snd, fderiv ℝ (lift f g) p.fst u⟫_ℝ := by
            rw [eucRevDeriv_def]
            exact ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = ⟪(p.snd).fst, fderiv ℝ f p.fst u⟫_ℝ +
          ⟪(p.snd).snd, fderiv ℝ g p.fst u⟫_ℝ := by
            rw [hpair.fderiv]
            change ⟪p.snd,
              (WithLp.toLp 2 (fderiv ℝ f p.fst u, fderiv ℝ g p.fst u) : ↥(B ⊗ D))⟫_ℝ = _
            rw [tensorObj_inner_apply]
            rfl
      _ = ⟪(fderiv ℝ f p.fst).adjoint (p.snd).fst +
            (fderiv ℝ g p.fst).adjoint (p.snd).snd, u⟫_ℝ := by
            rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
              ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪(((𝟙 A ⊗ₘ fst B D) ≫ eucRevDeriv f + (𝟙 A ⊗ₘ snd B D) ≫ eucRevDeriv g) p), u⟫_ℝ := by
            simp [eucRevDeriv_def]
  revDeriv_toUnit A := hom_ext fun p ↦ by
    have hzero : fderiv ℝ (toUnit A) p.fst = 0 := by
      rw [toUnit_eq_zero]
      exact fderiv_const_apply 0
    simp [eucRevDeriv_def, hzero]
  revDeriv_comp {A B D} f g := hom_ext fun p ↦ by
    have hcomp :
        fderiv ℝ (f ≫ g) p.fst =
          (fderiv ℝ g (f p.fst)).comp (fderiv ℝ f p.fst) :=
      fderiv_comp p.fst (differentiableAt_hom g _) (differentiableAt_hom f _)
    simp [eucRevDeriv_def, hcomp, ContinuousLinearMap.adjoint_comp]
  revDeriv_linear_snd {A B} f := hom_ext fun p ↦ by
    let a : A := p.fst
    let u : A := (p.snd).fst
    let b : B := (p.snd).snd
    calc
      (lift (𝟙 A ⊗ₘ fst A B) ((0 : A ⟶ A) ⊗ₘ snd A B) ≫
          ((inlCart A B ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (A ⊗ B)) ≫
            eucRevDeriv (eucRevDeriv (eucRevDeriv f)) ≫ snd (A ⊗ B) A) p
        = (WithLp.ofLp
            ((eucRevDeriv (eucRevDeriv (eucRevDeriv f)))
              (WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2 (a, (0 : B)), u),
                WithLp.toLp 2 ((0 : A), b))))).2 := by
            simp [a, u, b]
      _ = fderiv ℝ (eucRevDeriv f) (WithLp.toLp 2 (a, 0)) (WithLp.toLp 2 (0, b)) :=
            snd_eucRevDeriv_eucRevDeriv (eucRevDeriv f) (WithLp.toLp 2 (a, 0)) u
              (WithLp.toLp 2 (0, b))
      _ = (fderiv ℝ f a).adjoint b :=
            fderiv_eucRevDeriv_inr f a 0 b
      _ = ((𝟙 A ⊗ₘ snd A B) ≫ eucRevDeriv f) p := by
            simp [eucRevDeriv_def, a, b]
  revDeriv_symm {A B} f := by
    set df : A ⊗ A ⟶ B := (inlCart A B ⊗ₘ 𝟙 A) ≫ eucRevDeriv (eucRevDeriv f) ≫ snd A B
    have hdf_eq : (df : ↥(A ⊗ A) → B) = fun q ↦ fderiv ℝ f (WithLp.ofLp q).1 (WithLp.ofLp q).2 :=
      funext fun q ↦ eucCartDeriv_apply f q
    refine hom_ext fun p ↦ ?_
    let x : A := (p.fst).fst
    let u : A := (p.fst).snd
    let v : A := (p.snd).fst
    let w : A := (p.snd).snd
    have hp : p = WithLp.toLp 2 (WithLp.toLp 2 (x, u), WithLp.toLp 2 (v, w)) := by
      apply WithLp.ofLp_injective 2
      ext <;> rfl
    rw [hp]
    have hlhs :
        ((inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫ eucRevDeriv (eucRevDeriv df) ≫ snd (A ⊗ A) B)
            (WithLp.toLp 2 (WithLp.toLp 2 (x, u), WithLp.toLp 2 (v, w))) =
          fderiv ℝ (fderiv ℝ f) x v u + fderiv ℝ f x w := by
      rw [eucCartDeriv_apply df, hdf_eq]
      exact fderiv_bundled_fderiv_apply f x u v w
    have hrhs :
        (prodInterchange A A A A ≫ (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫
            eucRevDeriv (eucRevDeriv df) ≫ snd (A ⊗ A) B)
            (WithLp.toLp 2 (WithLp.toLp 2 (x, u), WithLp.toLp 2 (v, w))) =
          fderiv ℝ (fderiv ℝ f) x u v + fderiv ℝ f x w := by
      rw [comp_apply, prodInterchange_apply, eucCartDeriv_apply df, hdf_eq]
      exact fderiv_bundled_fderiv_apply f x v u w
    rw [hlhs, hrhs, (f.smooth.contDiffAt.isSymmSndFDerivAt (by simp)).eq v u]

/-- Pointwise evaluation of `revDeriv f` on `EuclideanCat`. -/
@[simp]
theorem revDeriv_apply {E F : EuclideanCat} (f : E ⟶ F) (p : ↥(E ⊗ F)) :
    (revDeriv f) p = (fderiv ℝ f (WithLp.ofLp p).1).adjoint (WithLp.ofLp p).2 := rfl

/-- Pointwise evaluation of the induced forward differential combinator `cartDeriv f` on
`EuclideanCat`: it coincides with the Fréchet derivative `fderiv ℝ f`. -/
@[simp]
theorem cartDeriv_apply {E F : EuclideanCat} (f : E ⟶ F) (p : ↥(E ⊗ E)) :
    (cartDeriv f) p = fderiv ℝ f (WithLp.ofLp p).1 (WithLp.ofLp p).2 := by
  rw [cartDeriv_eq_revDeriv]
  exact eucCartDeriv_apply f p

/-- Gradient bridge: for any scalar objective `ℓ : E ⟶ space 1` on a finite-dimensional real inner
product space `E`, evaluating `revDeriv ℓ` at `(x, e₀)` recovers the Euclidean gradient
`_root_.gradient (fun u : E ↦ (ℓ u) 0) x`. -/
theorem revDeriv_toSpaceOne_eq_gradient {E : EuclideanCat} (ℓ : E ⟶ space 1) (x : E) :
    (revDeriv ℓ) (WithLp.toLp 2 (x, EuclideanSpace.single 0 1)) =
      _root_.gradient (fun u : E ↦ (ℓ u) 0) x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [revDeriv_apply, ContinuousLinearMap.adjoint_inner_left]
  have hgrad : ⟪_root_.gradient (fun u : E ↦ (ℓ u) 0) x, v⟫_ℝ =
      fderiv ℝ (fun u : E ↦ (ℓ u) 0) x v := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hfd : fderiv ℝ (fun u : E ↦ (ℓ u) 0) x = π₀.comp (fderiv ℝ ℓ x) :=
    (π₀.hasFDerivAt.comp x (differentiableAt_hom ℓ x).hasFDerivAt).fderiv
  rw [hgrad, hfd, ContinuousLinearMap.comp_apply]
  change ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ), fderiv ℝ ℓ x v⟫_ℝ = (fderiv ℝ ℓ x v) 0
  simp [PiLp.inner_apply, EuclideanSpace.single]

/-! ### 5. Continuous linear morphisms, matrix morphisms, linear daggers, and finite limits -/

/-- Bundle a continuous `ℝ`-linear map `L : E →L[ℝ] F` as a smooth morphism `E ⟶ F` in
`EuclideanCat`. -/
@[expose]
def ofCLM {E F : EuclideanCat} (L : E →L[ℝ] F) : E ⟶ F where
  toFun := L
  smooth := L.contDiff

/-- Definitional unfolding of `ofCLM`. -/
theorem ofCLM_def {E F : EuclideanCat} (L : E →L[ℝ] F) :
    ofCLM L = ⟨L, L.contDiff⟩ := rfl

@[simp]
theorem ofCLM_apply {E F : EuclideanCat} (L : E →L[ℝ] F) (x : E) :
    (ofCLM L) x = L x := rfl

/-- The underlying function of `ofCLM L` is definitionally `⇑L`. -/
theorem coe_ofCLM {E F : EuclideanCat} (L : E →L[ℝ] F) :
    (ofCLM L : E → F) = L := rfl

@[simp]
theorem ofCLM_id (E : EuclideanCat) : ofCLM (ContinuousLinearMap.id ℝ E) = 𝟙 E := rfl

@[simp]
theorem ofCLM_zero (E F : EuclideanCat) : ofCLM (0 : E →L[ℝ] F) = 0 := rfl

@[simp]
theorem ofCLM_add {E F : EuclideanCat} (L₁ L₂ : E →L[ℝ] F) :
    ofCLM (L₁ + L₂) = ofCLM L₁ + ofCLM L₂ := rfl

@[reassoc, simp]
theorem ofCLM_comp {E F G : EuclideanCat} (L₁ : E →L[ℝ] F) (L₂ : F →L[ℝ] G) :
    ofCLM L₁ ≫ ofCLM L₂ = ofCLM (L₂.comp L₁) := rfl

/-- Every continuous linear morphism `ofCLM L` in `EuclideanCat` is differential-linear. -/
@[simp]
theorem isDiffLinear_ofCLM {E F : EuclideanCat} (L : E →L[ℝ] F) :
    IsDiffLinear (ofCLM L) := by
  rw [isDiffLinear_iff]
  ext p
  rw [cartDeriv_apply, coe_ofCLM, L.fderiv, comp_apply, snd_apply, ofCLM_apply]

/-- A smooth morphism `f : E ⟶ F` in `EuclideanCat` is differential-linear if and only if it is
induced by a continuous `ℝ`-linear map `L : E →L[ℝ] F`. -/
theorem isDiffLinear_iff_exists_clm {E F : EuclideanCat} {f : E ⟶ F} :
    IsDiffLinear f ↔ ∃ L : E →L[ℝ] F, f = ofCLM L := by
  refine ⟨fun hf ↦ ⟨fderiv ℝ f 0, ?_⟩, ?_⟩
  · rw [isDiffLinear_iff] at hf
    ext x
    have hx := congrArg (fun h : E ⊗ E ⟶ F ↦ h (WithLp.toLp 2 (0, x))) hf
    simpa using hx.symm
  · rintro ⟨L, rfl⟩
    exact isDiffLinear_ofCLM L

/-- A smooth morphism `f : E ⟶ F` in `EuclideanCat` is differential-linear if and only if its
underlying function is `ℝ`-linear. -/
theorem isDiffLinear_iff_isLinearMap {E F : EuclideanCat} {f : E ⟶ F} :
    IsDiffLinear f ↔ IsLinearMap ℝ (f : E → F) := by
  rw [isDiffLinear_iff_exists_clm]
  refine ⟨?_, ?_⟩
  · rintro ⟨L, rfl⟩
    exact L.isLinear
  · intro hlin
    let L : E →ₗ[ℝ] F := { toFun := f, map_add' := hlin.map_add, map_smul' := hlin.map_smul }
    exact ⟨L.toContinuousLinearMap, hom_ext fun _ ↦ rfl⟩

/-- Pointwise evaluation of `linearDagger f` for an arbitrary smooth morphism `f : E ⟶ F` in
`EuclideanCat`: `(linearDagger f) y = (fderiv ℝ f 0).adjoint y`. -/
@[simp]
theorem linearDagger_apply {E F : EuclideanCat} (f : E ⟶ F) (y : F) :
    (linearDagger f) y = (fderiv ℝ f 0).adjoint y := by
  rw [linearDagger_def, comp_apply, inrCart_apply, revDeriv_apply]

/-- On continuous linear morphisms `ofCLM L`, the categorical `linearDagger` coincides with the
Hilbert-space adjoint `L.adjoint`. -/
@[simp]
theorem linearDagger_ofCLM {E F : EuclideanCat} (L : E →L[ℝ] F) :
    linearDagger (ofCLM L) = ofCLM L.adjoint := by
  rw [linearDagger_def]
  ext y
  rw [comp_apply, inrCart_apply, revDeriv_apply, coe_ofCLM, L.fderiv]
  simp

/-- For any differential-linear morphism `f : E ⟶ F` in `EuclideanCat`, `linearDagger f : F ⟶ E`
satisfies the inner-product adjoint identity `⟪f u, v⟫_ℝ = ⟪u, (linearDagger f) v⟫_ℝ`. -/
theorem inner_linearDagger_of_isDiffLinear {E F : EuclideanCat} {f : E ⟶ F}
    (hf : IsDiffLinear f) (u : E) (v : F) :
    ⟪f u, v⟫_ℝ = ⟪u, (linearDagger f) v⟫_ℝ := by
  obtain ⟨L, rfl⟩ := isDiffLinear_iff_exists_clm.mp hf
  rw [linearDagger_ofCLM, ofCLM_apply, ofCLM_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Linear morphism `EuclideanCat.space a ⟶ EuclideanCat.space b` induced by a real `b × a` matrix
`M` acting by `x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)`. -/
@[expose]
noncomputable def ofMatrix {a b : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) :
    space a ⟶ space b :=
  ofCLM M.toEuclideanLin.toContinuousLinearMap

/-- Definitional unfolding of `ofMatrix` in terms of `ofCLM`. -/
theorem ofMatrix_def {a b : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) :
    ofMatrix M = ofCLM M.toEuclideanLin.toContinuousLinearMap := rfl

@[simp]
theorem ofMatrix_apply {a b : ℕ} (M : Matrix (Fin b) (Fin a) ℝ)
    (x : EuclideanSpace ℝ (Fin a)) :
    (ofMatrix M) x = WithLp.toLp 2 (M *ᵥ x.ofLp) := rfl

/-- The `a × a` identity matrix induces the categorical identity morphism on `space a`. -/
@[simp]
theorem ofMatrix_id (a : ℕ) :
    ofMatrix (1 : Matrix (Fin a) (Fin a) ℝ) = 𝟙 (space a) := by
  ext x
  simp

/-- Diagrammatic composition of matrix morphisms reverses matrix multiplication order:
`ofMatrix N ≫ ofMatrix M = ofMatrix (M * N)`. -/
@[reassoc, simp]
theorem ofMatrix_comp {a b c : ℕ} (N : Matrix (Fin b) (Fin a) ℝ)
    (M : Matrix (Fin c) (Fin b) ℝ) :
    ofMatrix N ≫ ofMatrix M = ofMatrix (M * N) := by
  ext x
  simp

/-- Every matrix morphism `ofMatrix M` is differential-linear. -/
@[simp]
theorem isDiffLinear_ofMatrix {a b : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) :
    IsDiffLinear (ofMatrix M) :=
  isDiffLinear_ofCLM _

/-- A smooth morphism `space a ⟶ space b` is differential-linear if and only if it is induced by a
real `b × a` matrix. -/
theorem isDiffLinear_iff_exists_matrix {a b : ℕ} {f : space a ⟶ space b} :
    IsDiffLinear f ↔ ∃ M : Matrix (Fin b) (Fin a) ℝ, f = ofMatrix M := by
  rw [isDiffLinear_iff_exists_clm]
  refine ⟨?_, ?_⟩
  · rintro ⟨L, rfl⟩
    refine ⟨Matrix.toEuclideanLin.symm L.toLinearMap, ?_⟩
    refine hom_ext fun x ↦ ?_
    have h := DFunLike.congr_fun (Matrix.toEuclideanLin.apply_symm_apply L.toLinearMap) x
    exact h.symm
  · rintro ⟨M, rfl⟩
    exact ⟨M.toEuclideanLin.toContinuousLinearMap, rfl⟩

/-- The categorical `linearDagger` of `ofMatrix M` is `ofMatrix M.transpose`. -/
@[simp]
theorem linearDagger_ofMatrix {a b : ℕ} (M : Matrix (Fin b) (Fin a) ℝ) :
    linearDagger (ofMatrix M) = ofMatrix M.transpose := by
  rw [ofMatrix_def, linearDagger_ofCLM]
  refine hom_ext fun y ↦ ?_
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ofCLM_apply, ContinuousLinearMap.adjoint_inner_left, ofMatrix_apply]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ i : Fin b, (M *ᵥ x.ofLp) i * y i = ∑ j : Fin a, x j * (Mᵀ *ᵥ y.ofLp) j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The multiplicative `MorphismProperty` selecting differential-linear morphisms in
`EuclideanCat`. -/
@[expose]
def diffLinearProperty : MorphismProperty EuclideanCat :=
  fun _ _ f ↦ IsDiffLinear f

/-- Characterization of `diffLinearProperty` via `IsDiffLinear`. -/
theorem diffLinearProperty_iff {E F : EuclideanCat} (f : E ⟶ F) :
    diffLinearProperty f ↔ IsDiffLinear f := Iff.rfl

instance instContainsIdentitiesDiffLinearProperty :
    diffLinearProperty.ContainsIdentities where
  id_mem E := IsDiffLinear.id E

instance instIsStableUnderCompositionDiffLinearProperty :
    diffLinearProperty.IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

instance instIsMultiplicativeDiffLinearProperty :
    diffLinearProperty.IsMultiplicative where

/-- The wide subcategory `Lin(Euc)` of differential-linear morphisms in `EuclideanCat`. -/
abbrev LinearSubcat := WideSubcategory diffLinearProperty

/-- `LinearSubcat` inherits chosen finite products (`CartesianMonoidalCategory`) from
`EuclideanCat`. -/
noncomputable instance instCartesianMonoidalCategoryLinearSubcat :
    CartesianMonoidalCategory LinearSubcat :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    { cone := asEmptyCone ⟨𝟙_ EuclideanCat⟩
      isLimit := IsTerminal.ofUniqueHom
        (fun X ↦ ⟨toUnit X.obj, IsDiffLinear.toUnit X.obj⟩)
        (fun _ _ ↦ InducedWideCategory.Hom.ext (toUnit_unique _ _)) }
    (fun X Y ↦
      { cone := BinaryFan.mk (P := ⟨X.obj ⊗ Y.obj⟩)
          ⟨fst X.obj Y.obj, IsDiffLinear.fst X.obj Y.obj⟩
          ⟨snd X.obj Y.obj, IsDiffLinear.snd X.obj Y.obj⟩
        isLimit := BinaryFan.IsLimit.mk _
          (fun f g ↦ ⟨lift f.hom g.hom, f.property.lift g.property⟩)
          (fun f g ↦ InducedWideCategory.Hom.ext (lift_fst f.hom g.hom))
          (fun f g ↦ InducedWideCategory.Hom.ext (lift_snd f.hom g.hom))
          (fun f g m hf hg ↦ InducedWideCategory.Hom.ext <|
            CartesianMonoidalCategory.hom_ext m.hom (lift f.hom g.hom)
              (by simpa using congrArg InducedWideCategory.Hom.hom hf)
              (by simpa using congrArg InducedWideCategory.Hom.hom hg)) })

/-- Every parallel pair in `LinearSubcat` has an equalizer realized by the finite-dimensional
kernel submodule `ker (L₁ - L₂)`. -/
noncomputable instance instHasEqualizersLinearSubcat : Limits.HasEqualizers LinearSubcat := by
  have hlim : ∀ {X Y : LinearSubcat} {f g : X ⟶ Y}, HasLimit (parallelPair f g) := by
    intro X Y f g
    obtain ⟨L₁, hL₁⟩ := isDiffLinear_iff_exists_clm.mp f.property
    obtain ⟨L₂, hL₂⟩ := isDiffLinear_iff_exists_clm.mp g.property
    let K : Submodule ℝ X.obj := LinearMap.ker (L₁ - L₂).toLinearMap
    let KObj : LinearSubcat := ⟨of ↥K⟩
    let e : KObj ⟶ X := ⟨ofCLM K.subtypeL, isDiffLinear_ofCLM _⟩
    have heq : e ≫ f = e ≫ g := InducedWideCategory.Hom.ext (hom_ext fun u ↦ by
      have hdiff : L₁ (K.subtypeL u) = L₂ (K.subtypeL u) := sub_eq_zero.mp u.property
      change f.hom (K.subtypeL u) = g.hom (K.subtypeL u)
      rw [hL₁, hL₂, ofCLM_apply, ofCLM_apply, hdiff])
    have forkMem (s : Fork f g) : ∀ w, fderiv ℝ s.ι.hom 0 w ∈ K := fun w ↦ by
      obtain ⟨Ls, hLs⟩ := isDiffLinear_iff_exists_clm.mp s.ι.property
      have hcond := congrArg (fun φ : s.pt ⟶ Y ↦ φ.hom w) s.condition
      change f.hom (s.ι.hom w) = g.hom (s.ι.hom w) at hcond
      rw [hL₁, hL₂, hLs, ofCLM_apply, ofCLM_apply, ofCLM_apply] at hcond
      have hfd : fderiv ℝ s.ι.hom 0 = Ls := by rw [hLs, coe_ofCLM, Ls.fderiv]
      rw [hfd]
      exact sub_eq_zero.mpr hcond
    refine ⟨⟨Fork.ofι e heq, Fork.IsLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm ↦ ?_)⟩⟩
    · let uCLM : s.pt.obj →L[ℝ] ↥K :=
        ((fderiv ℝ s.ι.hom 0).toLinearMap.codRestrict K (forkMem s)).toContinuousLinearMap
      exact ⟨ofCLM uCLM, isDiffLinear_ofCLM _⟩
    · refine InducedWideCategory.Hom.ext (hom_ext fun w ↦ ?_)
      obtain ⟨Ls, hLs⟩ := isDiffLinear_iff_exists_clm.mp s.ι.property
      have hfd : fderiv ℝ s.ι.hom 0 = Ls := by rw [hLs, coe_ofCLM, Ls.fderiv]
      change (fderiv ℝ s.ι.hom 0 w : X.obj) = s.ι.hom w
      rw [hfd, hLs, ofCLM_apply]
    · refine InducedWideCategory.Hom.ext (hom_ext fun w ↦ ?_)
      have hm' : (m.hom ≫ e.hom) w = s.ι.hom w := congrArg (fun φ : s.pt ⟶ X ↦ φ.hom w) hm
      apply Subtype.ext
      change (m.hom ≫ e.hom) w = fderiv ℝ s.ι.hom 0 w
      rw [hm']
      obtain ⟨Ls, hLs⟩ := isDiffLinear_iff_exists_clm.mp s.ι.property
      have hfd : fderiv ℝ s.ι.hom 0 = Ls := by rw [hLs, coe_ofCLM, Ls.fderiv]
      rw [hfd, hLs, ofCLM_apply]
  exact @Limits.hasEqualizers_of_hasLimit_parallelPair _ _ hlim

/-- `LinearSubcat` has all finite limits (from chosen finite products and equalizers). -/
noncomputable instance instHasFiniteLimitsLinearSubcat : Limits.HasFiniteLimits LinearSubcat :=
  Limits.hasFiniteLimits_of_hasEqualizers_and_finite_products

/-! ### 6. Coordinate Jacobian matrix and global elements -/

/-- The `b × a` coordinate Jacobian matrix $J_f(x)$ of a smooth morphism
`f : EuclideanCat.space a ⟶ EuclideanCat.space b` at basepoint `x : EuclideanSpace ℝ (Fin a)`. -/
@[expose]
noncomputable def jacobianMatrix {a b : ℕ} (f : space a ⟶ space b)
    (x : EuclideanSpace ℝ (Fin a)) : Matrix (Fin b) (Fin a) ℝ :=
  fun i j ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin a) ↦ (f z) i) x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {a b : ℕ} (f : space a ⟶ space b)
    (x : EuclideanSpace ℝ (Fin a)) :
    jacobianMatrix f x =
      fun i j ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin a) ↦ (f z) i) x
        (EuclideanSpace.single j 1) := rfl

@[simp]
theorem jacobianMatrix_apply {a b : ℕ} (f : space a ⟶ space b)
    (x : EuclideanSpace ℝ (Fin a)) (i : Fin b) (j : Fin a) :
    jacobianMatrix f x i j =
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin a) ↦ (f z) i) x (EuclideanSpace.single j 1) := rfl

/-- Entrywise identification of `jacobianMatrix f x i j` with the `i`-th coordinate of
`fderiv ℝ f x (EuclideanSpace.single j 1)`. -/
theorem jacobianMatrix_apply_eq_fderiv {a b : ℕ} (f : space a ⟶ space b)
    (x : EuclideanSpace ℝ (Fin a)) (i : Fin b) (j : Fin a) :
    jacobianMatrix f x i j = (fderiv ℝ f x (EuclideanSpace.single j 1)) i := by
  let πᵢ : EuclideanSpace ℝ (Fin b) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin b ↦ ℝ) i
  have hcomp :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin a) ↦ (f z) i)
        (πᵢ.comp (fderiv ℝ f x)) x :=
    πᵢ.hasFDerivAt.comp x (differentiableAt_hom f x).hasFDerivAt
  rw [jacobianMatrix_apply, hcomp.fderiv]
  rfl

/-- Coordinate Jacobian formula for the induced forward derivative `cartDeriv f`:
`D[f](x, dx) = J_f(x) *ᵥ dx`. -/
theorem ofLp_cartDeriv_toLp {a b : ℕ} (f : space a ⟶ space b)
    (x dx : EuclideanSpace ℝ (Fin a)) :
    WithLp.ofLp ((cartDeriv f) (WithLp.toLp 2 (x, dx))) =
      jacobianMatrix f x *ᵥ dx.ofLp := by
  have hdx : dx = ∑ j : Fin a, dx j • EuclideanSpace.single j 1 := by
    simpa using ((EuclideanSpace.basisFun (Fin a) ℝ).sum_repr dx).symm
  ext i
  change ((cartDeriv f) (WithLp.toLp 2 (x, dx))) i = (jacobianMatrix f x *ᵥ dx.ofLp) i
  rw [cartDeriv_apply]
  dsimp only
  conv_lhs => rw [hdx]
  rw [map_sum]
  let πᵢ : EuclideanSpace ℝ (Fin b) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin b ↦ ℝ) i
  change πᵢ (∑ j : Fin a, fderiv ℝ f x (dx j • EuclideanSpace.single j 1)) =
    (jacobianMatrix f x *ᵥ dx.ofLp) i
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change dx j * (fderiv ℝ f x (EuclideanSpace.single j 1)) i = jacobianMatrix f x i j * dx j
  rw [jacobianMatrix_apply_eq_fderiv, mul_comm]

/-- Coordinate Jacobian transpose formula for the reverse derivative `revDeriv f`:
`R[f](x, dy) = (J_f(x))ᵀ *ᵥ dy`. -/
theorem ofLp_revDeriv_toLp {a b : ℕ} (f : space a ⟶ space b)
    (x : EuclideanSpace ℝ (Fin a)) (dy : EuclideanSpace ℝ (Fin b)) :
    WithLp.ofLp ((revDeriv f) (WithLp.toLp 2 (x, dy))) =
      (jacobianMatrix f x).transpose *ᵥ dy.ofLp := by
  ext j
  have hsingle :
      ∀ w : EuclideanSpace ℝ (Fin a), w j = ⟪w, EuclideanSpace.single j 1⟫_ℝ := fun w ↦ by
    simp [PiLp.inner_apply, EuclideanSpace.single]
  change ((revDeriv f) (WithLp.toLp 2 (x, dy))) j =
    ((jacobianMatrix f x).transpose *ᵥ dy.ofLp) j
  rw [hsingle, revDeriv_apply, ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jacobianMatrix_apply_eq_fderiv, mul_comm]

/-- Additive group equivalence between global elements `𝟙_ EuclideanCat ⟶ E` and vectors in `E`. -/
@[expose]
noncomputable def pointEquiv (E : EuclideanCat) : (𝟙_ EuclideanCat ⟶ E) ≃+ E where
  toFun g := g 0
  invFun v := ⟨fun _ ↦ v, contDiff_const⟩
  left_inv g := hom_ext fun u ↦ congrArg g (Subsingleton.elim 0 u)
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem pointEquiv_apply (E : EuclideanCat) (g : 𝟙_ EuclideanCat ⟶ E) :
    pointEquiv E g = g 0 := rfl

@[simp]
theorem pointEquiv_symm_apply (E : EuclideanCat) (v : E) (u : ↥(𝟙_ EuclideanCat)) :
    (pointEquiv E).symm v u = v := rfl

/-- Additive group equivalence between global elements `𝟙_ EuclideanCat ⟶ space 1` and real
scalars `ℝ`. -/
@[expose]
noncomputable def scalarEquiv : (𝟙_ EuclideanCat ⟶ space 1) ≃+ ℝ where
  toFun g := (g 0) 0
  invFun r := ⟨fun _ ↦ EuclideanSpace.single 0 r, contDiff_const⟩
  left_inv g := hom_ext fun u ↦ by
    ext i
    rw [Subsingleton.elim u 0, Subsingleton.elim i 0]
    simp
  right_inv r := by
    simp
  map_add' _ _ := rfl

@[simp]
theorem scalarEquiv_apply (g : 𝟙_ EuclideanCat ⟶ space 1) :
    scalarEquiv g = (g 0) 0 := rfl

@[simp]
theorem scalarEquiv_symm_apply (r : ℝ) (u : ↥(𝟙_ EuclideanCat)) :
    scalarEquiv.symm r u = EuclideanSpace.single 0 r := rfl

/-- Coordinatewise commutative ring structure on global points `𝟙_ EuclideanCat ⟶ space n`,
extending the pointwise `AddCommGroup` structure without typeclass diamonds. -/
@[instance_reducible]
noncomputable instance instCommRingGlobal (n : ℕ) : CommRing (𝟙_ EuclideanCat ⟶ space n) where
  toAddCommGroup := CartesianLeftAdditiveGroupCategory.homAddCommGroup (𝟙_ EuclideanCat) (space n)
  one := ⟨fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1), contDiff_const⟩
  mul a b := ⟨fun _ ↦ WithLp.toLp 2 (fun i ↦ a 0 i * b 0 i), contDiff_const⟩
  natCast k := ⟨fun _ ↦ WithLp.toLp 2 (fun _ ↦ (k : ℝ)), contDiff_const⟩
  intCast k := ⟨fun _ ↦ WithLp.toLp 2 (fun _ ↦ (k : ℝ)), contDiff_const⟩
  mul_assoc _ _ _ := hom_ext fun _ ↦ by ext i; exact mul_assoc _ _ _
  one_mul a := hom_ext fun u ↦ by ext i; rw [Subsingleton.elim u 0]; exact one_mul (a 0 i)
  mul_one a := hom_ext fun u ↦ by ext i; rw [Subsingleton.elim u 0]; exact mul_one (a 0 i)
  left_distrib a b c := hom_ext fun _ ↦ by
    ext i; change a 0 i * (b + c) 0 i = a 0 i * b 0 i + a 0 i * c 0 i
    rw [add_apply]; exact left_distrib _ _ _
  right_distrib a b c := hom_ext fun _ ↦ by
    ext i; change (a + b) 0 i * c 0 i = a 0 i * c 0 i + b 0 i * c 0 i
    rw [add_apply]; exact right_distrib _ _ _
  zero_mul a := hom_ext fun _ ↦ by ext i; change (0 : ℝ) * a 0 i = 0; exact zero_mul _
  mul_zero a := hom_ext fun _ ↦ by ext i; change a 0 i * (0 : ℝ) = 0; exact mul_zero _
  mul_comm _ _ := hom_ext fun _ ↦ by ext i; exact mul_comm _ _
  natCast_zero := hom_ext fun _ ↦ by ext i; change ((0 : ℕ) : ℝ) = 0; simp
  natCast_succ k := hom_ext fun _ ↦ by
    ext i
    change ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1
    simp
  intCast_ofNat _ := hom_ext fun _ ↦ by ext i; rfl
  intCast_negSucc k := hom_ext fun _ ↦ by
    ext i
    change ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ)
    simp

@[simp]
theorem unitOne_apply (n : ℕ) (u : ↥(𝟙_ EuclideanCat)) (i : Fin n) :
    (1 : 𝟙_ EuclideanCat ⟶ space n) u i = 1 := rfl

@[simp]
theorem unitMul_apply {n : ℕ} (a b : 𝟙_ EuclideanCat ⟶ space n) (u : ↥(𝟙_ EuclideanCat))
    (i : Fin n) : (a * b) u i = a u i * b u i := by
  rw [Subsingleton.elim u 0]
  rfl

/-- Ring isomorphism identifying scalar points `𝟙_ EuclideanCat ⟶ space 1` with `ℝ`. -/
@[expose]
noncomputable def scalarRingEquiv : (𝟙_ EuclideanCat ⟶ space 1) ≃+* ℝ where
  toEquiv := scalarEquiv.toEquiv
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp]
theorem scalarRingEquiv_apply (g : 𝟙_ EuclideanCat ⟶ space 1) :
    scalarRingEquiv g = (g 0) 0 := rfl

@[simp]
theorem scalarRingEquiv_symm_apply (r : ℝ) (u : ↥(𝟙_ EuclideanCat)) :
    scalarRingEquiv.symm r u = EuclideanSpace.single 0 r := rfl

/-- Linear order on scalar points `𝟙_ EuclideanCat ⟶ space 1` transported from `ℝ`. -/
@[instance_reducible]
noncomputable instance instLinearOrderScalar : LinearOrder (𝟙_ EuclideanCat ⟶ space 1) :=
  LinearOrder.lift' scalarRingEquiv scalarRingEquiv.injective

/-- Characterization of the non-strict order `≤` on scalar points `𝟙_ EuclideanCat ⟶ space 1`
by their unique coordinate in `ℝ`. -/
theorem scalar_le_iff (a b : 𝟙_ EuclideanCat ⟶ space 1) : a ≤ b ↔ (a 0) 0 ≤ (b 0) 0 := Iff.rfl

/-- Characterization of the strict order `<` on scalar points `𝟙_ EuclideanCat ⟶ space 1`
by their unique coordinate in `ℝ`. -/
theorem scalar_lt_iff (a b : 𝟙_ EuclideanCat ⟶ space 1) : a < b ↔ (a 0) 0 < (b 0) 0 := Iff.rfl

/-- Strict ordered ring structure on `𝟙_ EuclideanCat ⟶ space 1` transported from `ℝ`. -/
noncomputable instance instIsStrictOrderedRingScalar :
    IsStrictOrderedRing (𝟙_ EuclideanCat ⟶ space 1) :=
  Function.Injective.isStrictOrderedRing scalarRingEquiv
    (map_zero _) (map_one _) (map_add _) (map_mul _) Iff.rfl Iff.rfl

/-! ### 7. Nonlinear and composition-order benchmark examples -/

/-- Smooth 1D squaring morphism `x ↦ single 0 ((x 0)^2)` on `EuclideanCat.space 1`. -/
@[expose]
noncomputable def sqMap : space 1 ⟶ space 1 where
  toFun x := EuclideanSpace.single 0 ((x 0) ^ 2)
  smooth := by
    have hproj : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).contDiff.pow 2
    have hsmul :
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.single 0 ((x 0) ^ 2)) =
          fun x ↦ ((x 0) ^ 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i
      simp [EuclideanSpace.single]
    rw [hsmul]
    exact hproj.smul contDiff_const

@[simp]
theorem sqMap_apply (x : EuclideanSpace ℝ (Fin 1)) :
    sqMap x = EuclideanSpace.single 0 ((x 0) ^ 2) := rfl

/-- `sqMap` is nonzero in `space 1 ⟶ space 1`. -/
theorem sqMap_ne_zero : sqMap ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ : space 1 ⟶ space 1 ↦ (φ (EuclideanSpace.single 0 1)) 0) h
  simp at h1

private theorem hasFDerivAt_sqMap (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (sqMap : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp
        ((2 * x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1))) x := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  let ι₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hfun : (sqMap : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
      fun z ↦ ι₀ (π₀ z * π₀ z) := by
    ext z i
    simp [ι₀, π₀, sq, EuclideanSpace.single]
  have hlin : (2 * x 0) • π₀ = π₀ x • π₀ + π₀ x • π₀ := by
    ext v; simp [π₀]; ring
  rw [hfun]
  exact ι₀.hasFDerivAt.comp x (hlin ▸ π₀.hasFDerivAt.mul π₀.hasFDerivAt)

/-- Forward derivative formula for `sqMap`: `D[sqMap](x, v)₀ = 2 x₀ v₀`. -/
theorem cartDeriv_sqMap_apply (x v : EuclideanSpace ℝ (Fin 1)) :
    ((cartDeriv sqMap) (WithLp.toLp 2 (x, v))) 0 = 2 * x 0 * v 0 := by
  rw [cartDeriv_apply, (hasFDerivAt_sqMap x).fderiv]
  simp [mul_assoc]

/-- Reverse derivative formula for `sqMap`: `R[sqMap](x, y)₀ = 2 x₀ y₀`. -/
theorem revDeriv_sqMap_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    ((revDeriv sqMap) (WithLp.toLp 2 (x, y))) 0 = 2 * x 0 * y 0 := by
  have hsingle : ∀ w : EuclideanSpace ℝ (Fin 1), w 0 = ⟪w, EuclideanSpace.single 0 1⟫_ℝ :=
    fun w ↦ by simp [PiLp.inner_apply, EuclideanSpace.single]
  rw [hsingle, revDeriv_apply, ContinuousLinearMap.adjoint_inner_left, (hasFDerivAt_sqMap x).fderiv]
  simp [PiLp.inner_apply, EuclideanSpace.single, mul_assoc, mul_comm, mul_left_comm]

/-- The linear dagger of `sqMap` vanishes (`sqMap† = 0`) even though `sqMap ≠ 0`. -/
@[simp]
theorem linearDagger_sqMap : linearDagger sqMap = 0 := by
  refine hom_ext fun y ↦ ?_
  ext i
  rw [Fin.eq_zero i, linearDagger_def, comp_apply, inrCart_apply, revDeriv_sqMap_apply, zero_apply]
  simp

/-- The smooth squaring morphism `sqMap` on `EuclideanCat.space 1` is not differential-linear. -/
theorem not_isDiffLinear_sqMap : ¬ IsDiffLinear sqMap := by
  intro hf
  let c : 𝟙_ EuclideanCat ⟶ space 1 := scalarEquiv.symm 1
  have hadd := hf.add_comp c c
  have hval : ((1 : ℝ) + 1) ^ 2 = 1 ^ 2 + 1 ^ 2 := by
    have h0 := congrArg (fun h : 𝟙_ EuclideanCat ⟶ space 1 ↦ (h 0) 0) hadd
    simpa [c, EuclideanSpace.single] using h0
  norm_num at hval

/-- Smooth bilinear multiplication morphism `m(x₀, x₁) = single 0 (x₀ * x₁)` from `space 2` to
`space 1`. -/
@[expose]
noncomputable def mulMap : space 2 ⟶ space 1 where
  toFun x := EuclideanSpace.single 0 (x 0 * x 1)
  smooth := by
    have hprod : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 * x 1) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.mul
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
    have hsmul :
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.single 0 (x 0 * x 1)) =
          fun x ↦ (x 0 * x 1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext x i
      simp [EuclideanSpace.single]
    rw [hsmul]
    exact hprod.smul contDiff_const

@[simp]
theorem mulMap_apply (x : EuclideanSpace ℝ (Fin 2)) :
    mulMap x = EuclideanSpace.single 0 (x 0 * x 1) := rfl

private theorem hasFDerivAt_mulMap (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (mulMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).comp
        (x 1 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
          x 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2))) x := by
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
  let ι₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hfun : (mulMap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1)) =
      fun z ↦ ι₀ (π₀ z * π₁ z) := by
    ext z i
    simp [ι₀, π₀, π₁, EuclideanSpace.single]
  have hlin : x 1 • π₀ + x 0 • π₁ = π₀ x • π₁ + π₁ x • π₀ := by
    ext v; simp [π₀, π₁, add_comm]
  rw [hfun]
  exact ι₀.hasFDerivAt.comp x (hlin ▸ π₀.hasFDerivAt.mul π₁.hasFDerivAt)

/-- Forward derivative formula for `mulMap`: `D[mulMap](x, v)₀ = x₁ v₀ + x₀ v₁`. -/
theorem cartDeriv_mulMap_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    ((cartDeriv mulMap) (WithLp.toLp 2 (x, v))) 0 = x 1 * v 0 + x 0 * v 1 := by
  rw [cartDeriv_apply, (hasFDerivAt_mulMap x).fderiv]
  simp

/-- Reverse derivative formula for `mulMap`: `R[mulMap](x, y) = (x₁ y₀, x₀ y₀)`. -/
theorem revDeriv_mulMap_apply (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1)) :
    (revDeriv mulMap) (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 ![x 1 * y 0, x 0 * y 0] := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [revDeriv_apply, ContinuousLinearMap.adjoint_inner_left, (hasFDerivAt_mulMap x).fderiv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Fin.sum_univ_one, ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, PiLp.proj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, EuclideanSpace.single, PiLp.single_apply,
    PiLp.smul_apply, smul_eq_mul, ↓reduceIte, mul_one]
  ring

/-- Mixed partial symmetry on the first component of `revDeriv (revDeriv mulMap)`:
`(R[R[mulMap]]((x, y), v))₁ = (y₀ v₁, y₀ v₀)`. -/
theorem revDeriv_revDeriv_mulMap_fst_apply (x v : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 1)) :
    (revDeriv (revDeriv mulMap) ≫ fst (space 2) (space 1))
        (WithLp.toLp 2 (WithLp.toLp 2 (x, y), v)) =
      WithLp.toLp 2 ![y 0 * v 1, y 0 * v 0] := by
  refine ext_inner_right ℝ fun dx ↦ ?_
  have hinner :
      ⟪(revDeriv (revDeriv mulMap) ≫ fst (space 2) (space 1))
          (WithLp.toLp 2 (WithLp.toLp 2 (x, y), v)), dx⟫_ℝ =
        ⟪(revDeriv (revDeriv mulMap)) (WithLp.toLp 2 (WithLp.toLp 2 (x, y), v)),
          (WithLp.toLp 2 (dx, (0 : EuclideanSpace ℝ (Fin 1))) : ↥(space 2 ⊗ space 1))⟫_ℝ := by
    simp [tensorObj_inner_apply]
  rw [hinner, revDeriv_apply, ContinuousLinearMap.adjoint_inner_left]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.mkContinuous
      { toFun := fun u ↦ WithLp.toLp 2 ![u 1 * y 0, u 0 * y 0]
        map_add' := fun u₁ u₂ ↦ by ext k; fin_cases k <;> simp <;> ring
        map_smul' := fun c u ↦ by ext k; fin_cases k <;> simp <;> ring }
      (|y 0|) fun u ↦ by
        rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)), mul_pow,
          sq_abs, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [Matrix.cons_val_zero, Matrix.cons_val_one]
        ring_nf
        exact le_rfl)
  let p₀ : ↥(space 2 ⊗ space 1) := WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), y)
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] ↥(space 2 ⊗ space 1) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (space 2) (space 1)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (space 2) (space 1))
  have hφ : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ p₀ + ι u) ι x :=
    ι.hasFDerivAt.const_add p₀
  have hpeq :
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ p₀ + ι u) =
        fun u ↦ (WithLp.toLp 2 (u, y) : ↥(space 2 ⊗ space 1)) := by
    ext u; apply WithLp.ofLp_injective 2; change ((0 : EuclideanSpace ℝ (Fin 2)), y) + (u, 0) = _
    simp
  rw [hpeq] at hφ
  have hcomp :
      HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (revDeriv mulMap) (WithLp.toLp 2 (u, y)))
        ((fderiv ℝ (revDeriv mulMap) (WithLp.toLp 2 (x, y))).comp ι) x :=
    (differentiableAt_hom (revDeriv mulMap) (WithLp.toLp 2 (x, y))).hasFDerivAt.comp x hφ
  have hLeq :
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ (revDeriv mulMap) (WithLp.toLp 2 (u, y))) = L := by
    ext u k
    rw [revDeriv_mulMap_apply]
    rfl
  rw [hLeq] at hcomp
  have hfd_dx :
      fderiv ℝ (revDeriv mulMap) (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (dx, 0)) = L dx := by
    simpa [ι] using DFunLike.congr_fun (hcomp.unique L.hasFDerivAt) dx
  rw [hfd_dx]
  change ⟪v, WithLp.toLp 2 ![dx 1 * y 0, dx 0 * y 0]⟫_ℝ =
    ⟪WithLp.toLp 2 ![y 0 * v 1, y 0 * v 0], dx⟫_ℝ
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The bilinear multiplication morphism `mulMap` is not differential-linear. -/
theorem not_isDiffLinear_mulMap : ¬ IsDiffLinear mulMap := by
  intro hf
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have heq := congrArg
    (fun φ : space 2 ⊗ space 2 ⟶ space 1 ↦ (φ (WithLp.toLp 2 (0, v))) 0) hf.cartDeriv_eq
  rw [cartDeriv_mulMap_apply, comp_apply, snd_apply, mulMap_apply] at heq
  norm_num [v, EuclideanSpace.single] at heq

/-- Scalar multiplication by `3` via the `1 × 1` matrix `Matrix.of (fun _ _ ↦ 3)` on
`EuclideanCat.space 1` is differential-linear. -/
theorem isDiffLinear_ofMatrix_three :
    IsDiffLinear (ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℝ))) :=
  isDiffLinear_ofMatrix _

end EuclideanCat

/-- Non-tautology witness for the **RD.7** composition order in `EuclideanCat`: on
`E = EuclideanCat.space 1` and `B = (E ⊗ E) ⊗ (E ⊗ E)`, the linear embedding
`f = lift (lift 0 (𝟙 E)) (lift 0 0) : E ⟶ B` satisfies **RD.7** (precomposing
`cartDeriv (cartDeriv f)` with `prodInterchange E E E E`), whereas postcomposing
`cartDeriv (cartDeriv f)` with `prodInterchange E E E E` swaps the inner slots of `B` and is
strictly distinct from `cartDeriv (cartDeriv f)`. -/
theorem euclidean_not_postcomp_prodInterchange :
    let E : EuclideanCat := EuclideanCat.space 1
    let f : E ⟶ (E ⊗ E) ⊗ (E ⊗ E) := lift (lift 0 (𝟙 E)) (lift 0 0)
    cartDeriv (cartDeriv f) ≠ cartDeriv (cartDeriv f) ≫ prodInterchange E E E E := by
  intro E f h
  have hf : IsDiffLinear f :=
    ((IsDiffLinear.zero E E).lift (IsDiffLinear.id E)).lift
      ((IsDiffLinear.zero E E).lift (IsDiffLinear.zero E E))
  have hdf : IsDiffLinear (cartDeriv f) := by
    rw [hf.cartDeriv_eq]
    exact (IsDiffLinear.snd E E).comp hf
  have hddf : cartDeriv (cartDeriv f) = snd (E ⊗ E) (E ⊗ E) ≫ snd E E ≫ f := by
    rw [hdf.cartDeriv_eq]
    simp [hf.cartDeriv_eq]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let q : ↥((E ⊗ E) ⊗ (E ⊗ E)) := WithLp.toLp 2 (0, WithLp.toLp 2 (0, e₀))
  have hval := congrArg (fun k : (E ⊗ E) ⊗ (E ⊗ E) ⟶ (E ⊗ E) ⊗ (E ⊗ E) ↦
    ((WithLp.ofLp ((WithLp.ofLp (k q)).1)).2 : EuclideanSpace ℝ (Fin 1)) 0) h
  rw [hddf] at hval
  simp [q, f, e₀] at hval

end PaperLib.CategoryTheory
