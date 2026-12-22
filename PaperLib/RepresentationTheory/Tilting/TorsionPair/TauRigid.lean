module

public import PaperLib.RepresentationTheory.Tilting.TorsionPair.CrawleyBoevey
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Translate

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Basic
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.AuslanderReiten.DoubleTranspose.Basic
import TauCeti.Algebra.Module.AuslanderReiten.HomCokernel
import TauCeti.Algebra.Module.AuslanderReiten.ProjectiveSummand
import TauCeti.Algebra.Module.Dual.ProjectiveInjective
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite
import TauCeti.LinearAlgebra.Dual.Cogenerator

/-!
# $\tau$-Rigid Modules, Auslander–Smalø Duality, and Smalø's Theorem for Torsion Classes

This module develops the $\tau$-tilting infrastructure over a finite-dimensional $k$-algebra
$\Lambda$ needed for Demonet–Iyama–Jasso's torsion-finiteness theorem:

1. **Scalar $k$-duality on `ModuleCat`**: contravariant duals `PaperLib.ModuleCat.finDimDual` and
   `PaperLib.ModuleCat.finDimDualLeft` exchanging `ModuleCat Λ` and `ModuleCat Λᵐᵒᵖ`, preserving
   exactness, finite-dimensionality, and Hom-orthogonals, and sending finite-dimensional torsion
   pairs `(U, V)` in `mod(Λ)` to finite-dimensional torsion pairs `(D V, D U)` in `mod(Λᵐᵒᵖ)`.
2. **Auslander–Smalø criterion and $\tau$-rigid modules**: the predicate
   `PaperLib.ModuleCat.IsTauRigid`, Auslander–Smalø's equivalence
   `Subsingleton (N ⟶ arTranslate k M) ↔ Ext¹(M, Fac(N)) = 0`, and the fact that `Fac(M)` is a
   finite-dimensional torsion class whenever `M` is $\tau$-rigid.

## Main declarations

* `PaperLib.ModuleCat.finDimDual`, `PaperLib.ModuleCat.finDimDualMap`,
  `PaperLib.ModuleCat.finDimDualLeft`, `PaperLib.ModuleCat.finDimDualLeftMap`,
  `PaperLib.ModuleCat.finDimDualEvalIso`, `PaperLib.ModuleCat.finDimDualProp`:
  scalar $k$-duality between `ModuleCat.{u} Λ` and `ModuleCat.{u} Λᵐᵒᵖ` and its induced image on
  object properties.
* `PaperLib.ModuleCat.isFinDimTorsionPair_finDimDualProp`: $k$-duality sends a finite-dimensional
  torsion pair `(U, V)` over `Λ` to a finite-dimensional torsion pair `(D V, D U)` over `Λᵐᵒᵖ`.
* `PaperLib.ModuleCat.IsExtOneSplit`, `PaperLib.ModuleCat.IsTauRigid`,
  `PaperLib.ModuleCat.subsingleton_hom_arTranslate_iff_isExtOneSplit_fac`,
  `PaperLib.ModuleCat.isFinDimTorsionClass_fac_of_isTauRigid`,
  `PaperLib.ModuleCat.isTauRigid_of_projective`:
  Auslander–Smalø criterion and $\tau$-rigid modules.

## References

* Maurice Auslander and Sverre O. Smalø, *Almost split sequences in subcategories*, J. Algebra
  (1981), DOI: 10.1016/0021-8693(81)90214-3.
* Sverre O. Smalø, *Torsion Theories and Tilting Modules*, Bull. London Math. Soc. (1984),
  DOI: 10.1112/blms/16.5.518.
* Maurice Auslander, Idun Reiten, and Sverre O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics **36**, Cambridge University Press (1995),
  ISBN: 978-0-521-41134-9, DOI: 10.1017/cbo9780511623608.
* Ibrahim Assem, Daniel Simson, and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras*, London Mathematical Society Student Texts **65**, Cambridge University
  Press (2006), DOI: 10.1017/cbo9780511614309.
* Takahide Adachi, Osamu Iyama, and Idun Reiten, *$\tau$-tilting theory*, Compositio Math.
  (2014), DOI: 10.1112/s0010437x13007422.
* Florian Eisele, Geoffrey Janssens, and Theo Raedschelders, *A reduction theorem for $\tau$-rigid
  modules*, Math. Z. (2018), DOI: 10.1007/s00209-018-2067-4.
* Laurent Demonet, Osamu Iyama, and Gustavo Jasso, *$\tau$-Tilting Finite Algebras, Bricks, and
  $g$-Vectors*, Int. Math. Res. Not. (2019), DOI: 10.1093/imrn/rnx135.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open _root_.ModuleCat (arTranslate nonempty_iso_arTranslate isZero_arTranslate_iff)
open scoped _root_.ModuleCat ZeroObject

universe u

namespace PaperLib.ModuleCat

/-! ### 1. Scalar `k`-Duality Between `ModuleCat Λ` and `ModuleCat Λᵐᵒᵖ` -/

section ScalarDuality

variable (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

private lemma exists_dual_ne_zero {V : Type*} [AddCommGroup V] [Module k V] {x : V} (hx : x ≠ 0) :
    ∃ φ : Module.Dual k V, φ x ≠ 0 := by
  have hne : x ∉ (⊥ : Submodule k V) := by simpa using hx
  obtain ⟨φ, _, hφ⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule k V) →ₗ[k] k) hne 1
  exact ⟨φ, by rw [hφ]; exact one_ne_zero⟩

private lemma finiteDimensional_of_dual {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k (Module.Dual k V)] : FiniteDimensional k V := by
  refine FiniteDimensional.of_injective (Module.Dual.eval k V) ?_
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero k hx0
  exact hφ (by simpa using LinearMap.congr_fun hx φ)

/-- The `k`-linear dual `Hom_k(X, k)` of a left `Λ`-module `X`, equipped with its canonical left
`Λᵐᵒᵖ`-module structure `(op a • φ) x = φ (a • x)`. -/
@[expose] def finDimDual (X : ModuleCat.{u} Λ) : ModuleCat.{u} Λᵐᵒᵖ :=
  let : Module Λᵐᵒᵖ (Module.Dual k X) :=
    { smul := fun a φ ↦
        { toFun := fun x ↦ φ (a.unop • x)
          map_add' := fun x y ↦ by rw [smul_add, map_add]
          map_smul' := fun c x ↦ by
            rw [RingHom.id_apply, ← algebraMap_smul Λ c, smul_smul, ← Algebra.commutes,
              ← smul_smul, algebraMap_smul, map_smul] }
      one_smul := fun φ ↦ by ext x; change φ ((1 : Λ) • x) = φ x; rw [one_smul]
      mul_smul := fun a b φ ↦ by
        ext x
        change φ ((b.unop * a.unop) • x) = φ (b.unop • (a.unop • x))
        rw [mul_smul]
      smul_zero := fun _ ↦ by ext x; rfl
      smul_add := fun _ _ _ ↦ by ext x; rfl
      add_smul := fun a b φ ↦ by
        ext x
        change φ ((a.unop + b.unop) • x) = φ (a.unop • x) + φ (b.unop • x)
        rw [add_smul, map_add]
      zero_smul := fun φ ↦ by ext x; change φ ((0 : Λ) • x) = 0; rw [zero_smul, map_zero] }
  ModuleCat.of Λᵐᵒᵖ (Module.Dual k X)

/-- The `k`-linear equivalence identifying `finDimDual k X` with `Module.Dual k X`. -/
@[expose] def finDimDualEquiv (X : ModuleCat.{u} Λ) : finDimDual k X ≃ₗ[k] Module.Dual k X where
  toFun φ := φ
  invFun φ := φ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c φ := by
    ext x
    change (show Module.Dual k X from φ) ((algebraMap k Λ c) • x) =
      c * (show Module.Dual k X from φ) x
    rw [algebraMap_smul, map_smul, smul_eq_mul]

/-- Action of `Λᵐᵒᵖ` on `finDimDual k X`. -/
@[simp]
lemma finDimDualEquiv_smul (X : ModuleCat.{u} Λ) (a : Λᵐᵒᵖ) (φ : finDimDual k X) (x : X) :
    finDimDualEquiv k X (a • φ) x = finDimDualEquiv k X φ (a.unop • x) := rfl

/-- Finite-dimensionality is preserved by `finDimDual`. -/
instance finiteDimensional_finDimDual (X : ModuleCat.{u} Λ) [FiniteDimensional k X] :
    FiniteDimensional k (finDimDual k X) :=
  (finDimDualEquiv k X).symm.finiteDimensional

/-- Contravariant action of `finDimDual` on morphisms in `ModuleCat.{u} Λ`. -/
@[expose] def finDimDualMap {X Y : ModuleCat.{u} Λ} (f : X ⟶ Y) :
    finDimDual k Y ⟶ finDimDual k X :=
  ModuleCat.ofHom (X := finDimDual k Y) (Y := finDimDual k X)
    { toFun := fun φ ↦
        (finDimDualEquiv k X).symm ((finDimDualEquiv k Y φ).comp (f.hom.restrictScalars k))
      map_add' := fun _ _ ↦ (finDimDualEquiv k X).injective (by ext x; rfl)
      map_smul' := fun a φ ↦ (finDimDualEquiv k X).injective <| by
        ext x
        change finDimDualEquiv k Y φ (a.unop • f.hom x) =
          finDimDualEquiv k Y φ (f.hom (a.unop • x))
        rw [f.hom.map_smul] }

/-- Evaluation formula for `finDimDualMap`. -/
@[simp, grind =]
lemma finDimDualMap_apply {X Y : ModuleCat.{u} Λ} (f : X ⟶ Y) (φ : finDimDual k Y) (x : X) :
    finDimDualEquiv k X ((finDimDualMap k f).hom φ) x = finDimDualEquiv k Y φ (f.hom x) := rfl

@[simp]
lemma finDimDualMap_id (X : ModuleCat.{u} Λ) :
    finDimDualMap k (𝟙 X) = 𝟙 (finDimDual k X) := by
  apply ModuleCat.hom_ext; ext φ
  exact (finDimDualEquiv k X).injective (by ext x; rfl)

@[simp]
lemma finDimDualMap_comp {X Y Z : ModuleCat.{u} Λ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    finDimDualMap k (f ≫ g) = finDimDualMap k g ≫ finDimDualMap k f := by
  apply ModuleCat.hom_ext; ext φ
  exact (finDimDualEquiv k X).injective (by ext x; rfl)

@[simp]
lemma finDimDualMap_zero (X Y : ModuleCat.{u} Λ) :
    finDimDualMap k (0 : X ⟶ Y) = 0 := by
  apply ModuleCat.hom_ext; ext φ
  exact (finDimDualEquiv k X).injective (by ext x; simp)

/-- The `k`-linear dual `Hom_k(Z, k)` of a left `Λᵐᵒᵖ`-module `Z`, equipped with its canonical left
`Λ`-module structure `(a • ψ) z = ψ (op a • z)`. -/
@[expose] def finDimDualLeft (Z : ModuleCat.{u} Λᵐᵒᵖ) : ModuleCat.{u} Λ :=
  let : Module Λ (Module.Dual k Z) :=
    { smul := fun a ψ ↦
        { toFun := fun z ↦ ψ (MulOpposite.op a • z)
          map_add' := fun z w ↦ by rw [smul_add, map_add]
          map_smul' := fun c z ↦ by
            rw [RingHom.id_apply, ← algebraMap_smul Λᵐᵒᵖ c, smul_smul, ← Algebra.commutes,
              ← smul_smul, algebraMap_smul, map_smul] }
      one_smul := fun ψ ↦ by ext z; change ψ ((1 : Λᵐᵒᵖ) • z) = ψ z; rw [one_smul]
      mul_smul := fun a b ψ ↦ by
        ext z
        change ψ ((MulOpposite.op b * MulOpposite.op a) • z) =
          ψ (MulOpposite.op b • (MulOpposite.op a • z))
        rw [mul_smul]
      smul_zero := fun _ ↦ by ext z; rfl
      smul_add := fun _ _ _ ↦ by ext z; rfl
      add_smul := fun a b ψ ↦ by
        ext z
        change ψ ((MulOpposite.op a + MulOpposite.op b) • z) =
          ψ (MulOpposite.op a • z) + ψ (MulOpposite.op b • z)
        rw [add_smul, map_add]
      zero_smul := fun ψ ↦ by ext z; change ψ ((0 : Λᵐᵒᵖ) • z) = 0; rw [zero_smul, map_zero] }
  ModuleCat.of Λ (Module.Dual k Z)

/-- The `k`-linear equivalence identifying `finDimDualLeft k Z` with `Module.Dual k Z`. -/
@[expose] def finDimDualLeftEquiv (Z : ModuleCat.{u} Λᵐᵒᵖ) :
    finDimDualLeft k Z ≃ₗ[k] Module.Dual k Z where
  toFun ψ := ψ
  invFun ψ := ψ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c ψ := by
    ext z
    change (show Module.Dual k Z from ψ) (MulOpposite.op (algebraMap k Λ c) • z) =
      c * (show Module.Dual k Z from ψ) z
    have h1 : MulOpposite.op (algebraMap k Λ c) = algebraMap k Λᵐᵒᵖ c := rfl
    rw [h1, algebraMap_smul, map_smul, smul_eq_mul]

/-- Action of `Λ` on `finDimDualLeft k Z`. -/
@[simp]
lemma finDimDualLeftEquiv_smul (Z : ModuleCat.{u} Λᵐᵒᵖ) (a : Λ) (ψ : finDimDualLeft k Z)
    (z : Z) :
    finDimDualLeftEquiv k Z (a • ψ) z = finDimDualLeftEquiv k Z ψ (MulOpposite.op a • z) := rfl

/-- Finite-dimensionality is preserved by `finDimDualLeft`. -/
instance finiteDimensional_finDimDualLeft (Z : ModuleCat.{u} Λᵐᵒᵖ) [FiniteDimensional k Z] :
    FiniteDimensional k (finDimDualLeft k Z) :=
  (finDimDualLeftEquiv k Z).symm.finiteDimensional

/-- Contravariant action of `finDimDualLeft` on morphisms in `ModuleCat.{u} Λᵐᵒᵖ`. -/
@[expose] def finDimDualLeftMap {Z W : ModuleCat.{u} Λᵐᵒᵖ} (g : Z ⟶ W) :
    finDimDualLeft k W ⟶ finDimDualLeft k Z :=
  ModuleCat.ofHom (X := finDimDualLeft k W) (Y := finDimDualLeft k Z)
    { toFun := fun ψ ↦
        (finDimDualLeftEquiv k Z).symm ((finDimDualLeftEquiv k W ψ).comp (g.hom.restrictScalars k))
      map_add' := fun _ _ ↦ (finDimDualLeftEquiv k Z).injective (by ext z; rfl)
      map_smul' := fun a ψ ↦ (finDimDualLeftEquiv k Z).injective <| by
        ext z
        change finDimDualLeftEquiv k W ψ (MulOpposite.op a • g.hom z) =
          finDimDualLeftEquiv k W ψ (g.hom (MulOpposite.op a • z))
        rw [g.hom.map_smul] }

/-- Evaluation formula for `finDimDualLeftMap`. -/
@[simp, grind =]
lemma finDimDualLeftMap_apply {Z W : ModuleCat.{u} Λᵐᵒᵖ} (g : Z ⟶ W) (ψ : finDimDualLeft k W)
    (z : Z) :
    finDimDualLeftEquiv k Z ((finDimDualLeftMap k g).hom ψ) z =
      finDimDualLeftEquiv k W ψ (g.hom z) := rfl

@[simp]
lemma finDimDualLeftMap_id (Z : ModuleCat.{u} Λᵐᵒᵖ) :
    finDimDualLeftMap k (𝟙 Z) = 𝟙 (finDimDualLeft k Z) := by
  apply ModuleCat.hom_ext
  ext ψ
  exact (finDimDualLeftEquiv k Z).injective (by ext z; rfl)

@[simp]
lemma finDimDualLeftMap_comp {Z W T : ModuleCat.{u} Λᵐᵒᵖ} (f : Z ⟶ W) (g : W ⟶ T) :
    finDimDualLeftMap k (f ≫ g) = finDimDualLeftMap k g ≫ finDimDualLeftMap k f := by
  apply ModuleCat.hom_ext
  ext ψ
  exact (finDimDualLeftEquiv k Z).injective (by ext z; rfl)

/-- Evaluation map `X ⟶ finDimDualLeft k (finDimDual k X)`. -/
@[expose] def finDimDualEval (X : ModuleCat.{u} Λ) :
    X ⟶ finDimDualLeft k (finDimDual k X) :=
  ModuleCat.ofHom (X := X) (Y := finDimDualLeft k (finDimDual k X))
    { toFun := fun x ↦ (finDimDualLeftEquiv k (finDimDual k X)).symm
        ((Module.Dual.eval k X x).comp (finDimDualEquiv k X).toLinearMap)
      map_add' := fun x y ↦ (finDimDualLeftEquiv k _).injective <| by
        ext φ; exact map_add (finDimDualEquiv k X φ) x y
      map_smul' := fun _ _ ↦ (finDimDualLeftEquiv k _).injective <| by
        ext φ; rfl }

/-- Evaluation formula for `finDimDualEval`. -/
@[simp, grind =]
lemma finDimDualEval_apply (X : ModuleCat.{u} Λ) (x : X) (φ : finDimDual k X) :
    finDimDualLeftEquiv k (finDimDual k X) ((finDimDualEval k X).hom x) φ =
      finDimDualEquiv k X φ x := rfl

/-- For finite-dimensional `X`, canonical evaluation is an isomorphism
`X ≅ finDimDualLeft k (finDimDual k X)`. -/
@[expose] noncomputable def finDimDualEvalIso (X : ModuleCat.{u} Λ) [FiniteDimensional k X] :
    X ≅ finDimDualLeft k (finDimDual k X) := by
  have hiso : IsIso (finDimDualEval k X) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have hbij : Function.Bijective (fun x : X ↦
        (LinearEquiv.dualMap (finDimDualEquiv k X)) ((Module.evalEquiv k X) x)) :=
      (LinearEquiv.dualMap (finDimDualEquiv k X)).bijective.comp
        (Module.evalEquiv k X).bijective
    have hcomp : (fun x : X ↦ finDimDualLeftEquiv k (finDimDual k X) ((finDimDualEval k X).hom x)) =
        (fun x : X ↦ (LinearEquiv.dualMap (finDimDualEquiv k X)) ((Module.evalEquiv k X) x)) := by
      funext x
      ext φ
      rfl
    rw [← hcomp] at hbij
    exact (Function.Bijective.of_comp_iff' (finDimDualLeftEquiv k (finDimDual k X)).bijective
      (finDimDualEval k X).hom).mp hbij
  exact asIso (finDimDualEval k X)

@[simp]
lemma finDimDualEvalIso_hom (X : ModuleCat.{u} Λ) [FiniteDimensional k X] :
    (finDimDualEvalIso k X).hom = finDimDualEval k X := rfl

/-- Evaluation map `Z ⟶ finDimDual k (finDimDualLeft k Z)`. -/
@[expose] def finDimDualLeftEval (Z : ModuleCat.{u} Λᵐᵒᵖ) :
    Z ⟶ finDimDual k (finDimDualLeft k Z) :=
  ModuleCat.ofHom (X := Z) (Y := finDimDual k (finDimDualLeft k Z))
    { toFun := fun z ↦ (finDimDualEquiv k (finDimDualLeft k Z)).symm
        ((Module.Dual.eval k Z z).comp (finDimDualLeftEquiv k Z).toLinearMap)
      map_add' := fun z w ↦ (finDimDualEquiv k _).injective <| by
        ext ψ; exact map_add (finDimDualLeftEquiv k Z ψ) z w
      map_smul' := fun _ _ ↦ (finDimDualEquiv k _).injective <| by
        ext ψ; rfl }

/-- Evaluation formula for `finDimDualLeftEval`. -/
@[simp, grind =]
lemma finDimDualLeftEval_apply (Z : ModuleCat.{u} Λᵐᵒᵖ) (z : Z) (ψ : finDimDualLeft k Z) :
    finDimDualEquiv k (finDimDualLeft k Z) ((finDimDualLeftEval k Z).hom z) ψ =
      finDimDualLeftEquiv k Z ψ z := rfl

/-- For finite-dimensional `Z : ModuleCat Λᵐᵒᵖ`, canonical evaluation is an isomorphism
`Z ≅ finDimDual k (finDimDualLeft k Z)`. -/
@[expose] noncomputable def finDimDualLeftEvalIso (Z : ModuleCat.{u} Λᵐᵒᵖ) [FiniteDimensional k Z] :
    Z ≅ finDimDual k (finDimDualLeft k Z) := by
  have hiso : IsIso (finDimDualLeftEval k Z) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    have hbij : Function.Bijective (fun z : Z ↦
        (LinearEquiv.dualMap (finDimDualLeftEquiv k Z)) ((Module.evalEquiv k Z) z)) :=
      (LinearEquiv.dualMap (finDimDualLeftEquiv k Z)).bijective.comp
        (Module.evalEquiv k Z).bijective
    have hcomp :
        (fun z : Z ↦ finDimDualEquiv k (finDimDualLeft k Z) ((finDimDualLeftEval k Z).hom z)) =
        (fun z : Z ↦ (LinearEquiv.dualMap (finDimDualLeftEquiv k Z))
          ((Module.evalEquiv k Z) z)) := by
      funext z
      ext ψ
      rfl
    rw [← hcomp] at hbij
    exact (Function.Bijective.of_comp_iff' (finDimDualEquiv k (finDimDualLeft k Z)).bijective
      (finDimDualLeftEval k Z).hom).mp hbij
  exact asIso (finDimDualLeftEval k Z)

/-- Adjunction bijection `(X ⟶ finDimDualLeft k Z) ≃ (Z ⟶ finDimDual k X)`. -/
@[expose] def homFinDimDualLeftEquiv (X : ModuleCat.{u} Λ) (Z : ModuleCat.{u} Λᵐᵒᵖ) :
    (X ⟶ finDimDualLeft k Z) ≃ (Z ⟶ finDimDual k X) where
  toFun f := ModuleCat.ofHom (X := Z) (Y := finDimDual k X)
    { toFun := fun z ↦ (finDimDualEquiv k X).symm
        { toFun := fun x ↦ finDimDualLeftEquiv k Z (f.hom x) z
          map_add' := fun x y ↦ by rw [map_add, map_add]; rfl
          map_smul' := fun c x ↦ by
            have h1 := f.hom.map_smul (algebraMap k Λ c) x
            rw [algebraMap_smul, algebraMap_smul] at h1
            have h2 := congrArg (fun ψ ↦ finDimDualLeftEquiv k Z ψ z) h1
            simp [map_smul] at h2 ⊢ }
      map_add' := fun z w ↦ (finDimDualEquiv k X).injective <| by
        ext x; exact map_add (finDimDualLeftEquiv k Z (f.hom x)) z w
      map_smul' := fun a z ↦ (finDimDualEquiv k X).injective <| by
        ext x
        change finDimDualLeftEquiv k Z (f.hom x) (a • z) =
          finDimDualLeftEquiv k Z (f.hom (a.unop • x)) z
        rw [f.hom.map_smul, finDimDualLeftEquiv_smul, MulOpposite.op_unop] }
  invFun g := ModuleCat.ofHom (X := X) (Y := finDimDualLeft k Z)
    { toFun := fun x ↦ (finDimDualLeftEquiv k Z).symm
        { toFun := fun z ↦ finDimDualEquiv k X (g.hom z) x
          map_add' := fun z w ↦ by rw [map_add, map_add]; rfl
          map_smul' := fun c z ↦ by
            have h1 := g.hom.map_smul (algebraMap k Λᵐᵒᵖ c) z
            rw [algebraMap_smul, algebraMap_smul] at h1
            have h2 := congrArg (fun φ ↦ finDimDualEquiv k X φ x) h1
            simp [map_smul] at h2 ⊢ }
      map_add' := fun x y ↦ (finDimDualLeftEquiv k Z).injective <| by
        ext z; exact map_add (finDimDualEquiv k X (g.hom z)) x y
      map_smul' := fun a x ↦ (finDimDualLeftEquiv k Z).injective <| by
        ext z
        change finDimDualEquiv k X (g.hom z) (a • x) =
          finDimDualEquiv k X (g.hom (MulOpposite.op a • z)) x
        rw [g.hom.map_smul, finDimDualEquiv_smul, MulOpposite.unop_op] }
  left_inv f := by
    apply ModuleCat.hom_ext
    ext x
    exact (finDimDualLeftEquiv k Z).injective (by ext z; rfl)
  right_inv g := by
    apply ModuleCat.hom_ext
    ext z
    exact (finDimDualEquiv k X).injective (by ext x; rfl)

/-- `finDimDualMap` sends epimorphisms to monomorphisms. -/
lemma mono_finDimDualMap_of_epi {X Y : ModuleCat.{u} Λ} (f : X ⟶ Y) [Epi f] :
    Mono (finDimDualMap k f) := by
  rw [ModuleCat.mono_iff_injective]
  intro φ ψ h
  apply (finDimDualEquiv k Y).injective
  ext y
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance y
  have h1 := LinearMap.congr_fun (congrArg (finDimDualEquiv k X) h) x
  simpa only [finDimDualMap_apply] using h1

/-- `finDimDualMap` sends monomorphisms to epimorphisms. -/
lemma epi_finDimDualMap_of_mono {X Y : ModuleCat.{u} Λ} (f : X ⟶ Y) [Mono f] :
    Epi (finDimDualMap k f) := by
  rw [ModuleCat.epi_iff_surjective]
  intro φ
  have hinj : Function.Injective (f.hom.restrictScalars k) :=
    (ModuleCat.mono_iff_injective f).mp inferInstance
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective (f.hom.restrictScalars k)
    (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨(finDimDualEquiv k Y).symm ((finDimDualEquiv k X φ).comp ψ), ?_⟩
  apply (finDimDualEquiv k X).injective
  ext x
  have hx : ψ (f.hom x) = x := LinearMap.congr_fun hψ x
  simp [hx]

/-- `finDimDualMap` reverses short exact sequences. -/
lemma shortExact_finDimDual {S : ShortComplex (ModuleCat.{u} Λ)} (hS : S.ShortExact) :
    (ShortComplex.mk (finDimDualMap k S.g) (finDimDualMap k S.f)
      (by rw [← finDimDualMap_comp, S.zero, finDimDualMap_zero])).ShortExact := by
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have : Mono (finDimDualMap k S.g) := mono_finDimDualMap_of_epi k S.g
  have : Epi (finDimDualMap k S.f) := epi_finDimDualMap_of_mono k S.f
  refine ShortComplex.ShortExact.mk ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro φ hφ
  have hker : ∀ x : S.X₁, finDimDualEquiv k S.X₂ φ (S.f.hom x) = 0 := fun x ↦ by
    have h1 := LinearMap.congr_fun (congrArg (finDimDualEquiv k S.X₁) hφ) x
    simpa [finDimDualMap_apply] using h1
  have hrange : LinearMap.ker S.g.hom = LinearMap.range S.f.hom :=
    ((ShortComplex.moduleCat_exact_iff_range_eq_ker S).mp hS.exact).symm
  have hsurj : Function.Surjective (S.g.hom.restrictScalars k) :=
    (ModuleCat.epi_iff_surjective S.g).mp inferInstance
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (S.g.hom.restrictScalars k)
    (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨(finDimDualEquiv k S.X₃).symm ((finDimDualEquiv k S.X₂ φ).comp s), ?_⟩
  apply (finDimDualEquiv k S.X₂).injective
  ext y
  have hdiff : s (S.g.hom y) - y ∈ LinearMap.ker S.g.hom := by
    rw [LinearMap.mem_ker, map_sub]
    have := LinearMap.congr_fun hs (S.g.hom y)
    simpa using sub_eq_zero.mpr this
  rw [hrange] at hdiff
  obtain ⟨x, hx⟩ := hdiff
  have hz : finDimDualEquiv k S.X₂ φ (s (S.g.hom y) - y) = 0 := by
    rw [← hx]; exact hker x
  rw [map_sub, sub_eq_zero] at hz
  simpa [finDimDualMap_apply] using hz

/-- The image of a class `P : ObjectProperty (ModuleCat.{u} Λ)` under `k`-duality:
a left `Λᵐᵒᵖ`-module `Z` belongs to `finDimDualProp k P` iff `Z` is finite-dimensional and
`finDimDualLeft k Z` belongs to `P`. -/
@[expose] def finDimDualProp (P : ObjectProperty (ModuleCat.{u} Λ)) :
    ObjectProperty (ModuleCat.{u} Λᵐᵒᵖ) :=
  fun (Z : ModuleCat.{u} Λᵐᵒᵖ) ↦ FiniteDimensional k Z ∧ P (finDimDualLeft k Z)

/-- Definitional formula for `finDimDualProp`. -/
lemma finDimDualProp_def (P : ObjectProperty (ModuleCat.{u} Λ)) :
    finDimDualProp k P = fun (Z : ModuleCat.{u} Λᵐᵒᵖ) ↦
      FiniteDimensional k Z ∧ P (finDimDualLeft k Z) := rfl

/-- Membership characterization for `finDimDualProp`. -/
@[simp, grind =]
lemma finDimDualProp_iff (P : ObjectProperty (ModuleCat.{u} Λ)) (Z : ModuleCat.{u} Λᵐᵒᵖ) :
    finDimDualProp k P Z ↔ FiniteDimensional k Z ∧ P (finDimDualLeft k Z) := Iff.rfl

/-- For an isomorphism-closed class `P ≤ finDimProp k Λ`, `finDimDual k X ∈ finDimDualProp k P`
iff `P X`. -/
lemma finDimDualProp_finDimDual_iff {P : ObjectProperty (ModuleCat.{u} Λ)}
    [P.IsClosedUnderIsomorphisms] (hP : P ≤ finDimProp k Λ) (X : ModuleCat.{u} Λ) :
    finDimDualProp k P (finDimDual k X) ↔ P X := by
  constructor
  · rintro ⟨hfin, hPX⟩
    have : FiniteDimensional k (finDimDual k X) := hfin
    have : FiniteDimensional k (Module.Dual k X) := (finDimDualEquiv k X).finiteDimensional
    have : FiniteDimensional k X := finiteDimensional_of_dual k
    exact P.prop_of_iso (finDimDualEvalIso k X).symm hPX
  · intro hPX
    have : FiniteDimensional k X := hP X hPX
    exact ⟨inferInstance, P.prop_of_iso (finDimDualEvalIso k X) hPX⟩

/-- `finDimDualProp` is monotone. -/
lemma monotone_finDimDualProp : Monotone (finDimDualProp k (Λ := Λ)) :=
  fun _ _ h _ hZ ↦ ⟨hZ.1, h _ hZ.2⟩

/-- `finDimDualProp` is strictly monotone on isomorphism-closed subclasses of `finDimProp k Λ`. -/
lemma finDimDualProp_lt_finDimDualProp {P Q : ObjectProperty (ModuleCat.{u} Λ)}
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms]
    (hP : P ≤ finDimProp k Λ) (hQ : Q ≤ finDimProp k Λ) (h : P < Q) :
    finDimDualProp k P < finDimDualProp k Q := by
  refine lt_of_le_of_ne (monotone_finDimDualProp k h.le) fun heq ↦ h.ne (le_antisymm h.le ?_)
  intro X hQX
  have h1 : finDimDualProp k Q (finDimDual k X) :=
    (finDimDualProp_finDimDual_iff k hQ X).mpr hQX
  rw [← heq] at h1
  exact (finDimDualProp_finDimDual_iff k hP X).mp h1

/-- `finDimDualProp k P` is closed under isomorphisms whenever `P` is. -/
instance isClosedUnderIsomorphisms_finDimDualProp (P : ObjectProperty (ModuleCat.{u} Λ))
    [P.IsClosedUnderIsomorphisms] : (finDimDualProp k P).IsClosedUnderIsomorphisms where
  of_iso e hZ := by
    have : FiniteDimensional k _ := hZ.1
    refine ⟨(e.toLinearEquiv.restrictScalars k).finiteDimensional, ?_⟩
    let e' : finDimDualLeft k _ ≅ finDimDualLeft k _ :=
      { hom := finDimDualLeftMap k e.inv
        inv := finDimDualLeftMap k e.hom
        hom_inv_id := by rw [← finDimDualLeftMap_comp, e.hom_inv_id, finDimDualLeftMap_id]
        inv_hom_id := by rw [← finDimDualLeftMap_comp, e.inv_hom_id, finDimDualLeftMap_id] }
    exact P.prop_of_iso e' hZ.2

/-- Scalar `k`-duality maps any finite-dimensional torsion pair `(U, V)` in `mod(Λ)` to a
finite-dimensional torsion pair `(finDimDualProp k V, finDimDualProp k U)` in `mod(Λᵐᵒᵖ)`. -/
theorem isFinDimTorsionPair_finDimDualProp {U V : ObjectProperty (ModuleCat.{u} Λ)}
    (hUV : IsFinDimTorsionPair k Λ U V) :
    IsFinDimTorsionPair k Λᵐᵒᵖ (finDimDualProp k V) (finDimDualProp k U) := by
  have : U.IsClosedUnderIsomorphisms := hUV.2.2.1
  have : V.IsClosedUnderIsomorphisms := hUV.2.2.2.1
  refine ⟨fun Z hZ ↦ hZ.1, fun Z hZ ↦ hZ.1, inferInstance, inferInstance, ?_, ?_⟩
  · intro A B f hA hB
    have : FiniteDimensional k A := hA.1
    have : FiniteDimensional k B := hB.1
    have h0 : finDimDualLeftMap k f = 0 := hUV.2.2.2.2.1 _ hB.2 hA.2
    apply ModuleCat.hom_ext
    ext a
    by_contra hfa
    obtain ⟨ψ, hψ⟩ := exists_dual_ne_zero k hfa
    have h1 : finDimDualLeftEquiv k A ((finDimDualLeftMap k f).hom
        ((finDimDualLeftEquiv k B).symm ψ)) a = 0 := by
      rw [h0]
      simp
    simp only [finDimDualLeftMap_apply, LinearEquiv.apply_symm_apply] at h1
    exact hψ h1
  · intro X hXfin
    have : FiniteDimensional k X := hXfin
    obtain ⟨S, hSX₂, hS, hU1, hV3⟩ := hUV.2.2.2.2.2 (finDimDualLeft k X) inferInstance
    let Sd := ShortComplex.mk (finDimDualMap k S.g) (finDimDualMap k S.f)
      (by rw [← finDimDualMap_comp, S.zero, finDimDualMap_zero])
    have hSd : Sd.ShortExact := shortExact_finDimDual k hS
    let e2 : finDimDual k S.X₂ ≅ X :=
      { hom := finDimDualMap k (eqToHom hSX₂.symm) ≫ (finDimDualLeftEvalIso k X).inv
        inv := finDimDualLeftEval k X ≫ finDimDualMap k (eqToHom hSX₂)
        hom_inv_id := by
          have hinv : (finDimDualLeftEvalIso k X).inv ≫ finDimDualLeftEval k X = 𝟙 _ :=
            (finDimDualLeftEvalIso k X).inv_hom_id
          rw [Category.assoc, reassoc_of% hinv, ← finDimDualMap_comp, eqToHom_trans, eqToHom_refl,
            finDimDualMap_id]
        inv_hom_id := by
          rw [Category.assoc]
          have h1 : finDimDualMap k (eqToHom hSX₂) ≫ finDimDualMap k (eqToHom hSX₂.symm) = 𝟙 _ := by
            rw [← finDimDualMap_comp, eqToHom_trans, eqToHom_refl, finDimDualMap_id]
          rw [reassoc_of% h1]
          exact (finDimDualLeftEvalIso k X).hom_inv_id }
    let S' : ShortComplex (ModuleCat.{u} Λᵐᵒᵖ) :=
      ShortComplex.mk (finDimDualMap k S.g ≫ e2.hom) (e2.inv ≫ finDimDualMap k S.f)
        (by rw [Category.assoc, e2.hom_inv_id_assoc, ← finDimDualMap_comp, S.zero,
          finDimDualMap_zero])
    have hS' : S'.ShortExact :=
      ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := Sd) (S₂ := S') (Iso.refl _) e2 (Iso.refl _)
          (by simp [Sd, S']) (by simp [Sd, S', e2.hom_inv_id_assoc])) hSd
    exact ⟨S', rfl, hS',
      (finDimDualProp_finDimDual_iff k hUV.2.1 S.X₃).mpr hV3,
      (finDimDualProp_finDimDual_iff k hUV.1 S.X₁).mpr hU1⟩

end ScalarDuality

/-! ### 2. Auslander–Smalø Criterion and $\tau$-Rigid Modules -/

section AuslanderSmalo

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- Splitting of all short exact sequences `0 ⟶ Y ⟶ E ⟶ M ⟶ 0` in `ModuleCat.{u} Λ`. -/
@[expose] def IsExtOneSplit (M Y : ModuleCat.{u} Λ) : Prop :=
  ∀ (S : ShortComplex (ModuleCat.{u} Λ)), S.ShortExact → S.X₁ = Y → S.X₃ = M →
    ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃

/-- Definitional formula for `IsExtOneSplit`. -/
lemma isExtOneSplit_def (M Y : ModuleCat.{u} Λ) :
    IsExtOneSplit M Y =
      ∀ (S : ShortComplex (ModuleCat.{u} Λ)), S.ShortExact → S.X₁ = Y → S.X₃ = M →
        ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := rfl

/-- `IsExtOneSplit` is invariant under isomorphisms in both arguments. -/
lemma isExtOneSplit_of_iso {M M' Y Y' : ModuleCat.{u} Λ} (eM : M ≅ M') (eY : Y ≅ Y')
    (h : IsExtOneSplit M Y) : IsExtOneSplit M' Y' := by
  intro S hS hX1 hX3
  subst hX1; subst hX3
  let S' : ShortComplex (ModuleCat.{u} Λ) :=
    ShortComplex.mk (eY.hom ≫ S.f) (S.g ≫ eM.inv)
      (by rw [Category.assoc, S.zero_assoc, zero_comp, comp_zero])
  have hS' : S'.ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk eY.symm (Iso.refl _) eM.symm (by simp [S']) (by simp [S'])) hS
  obtain ⟨s, hs⟩ := h S' hS' rfl rfl
  refine ⟨eM.inv ≫ s, ?_⟩
  have h1 : s ≫ S.g ≫ eM.inv = 𝟙 M := hs
  calc eM.inv ≫ s ≫ S.g
      = (eM.inv ≫ (s ≫ S.g ≫ eM.inv)) ≫ eM.hom := by simp [Category.assoc]
    _ = (eM.inv ≫ 𝟙 M) ≫ eM.hom := by rw [h1]
    _ = 𝟙 S.X₃ := by simp

omit [FiniteDimensional k Λ] in
/-- If `f.lcomp k N : (P₀ →ₗ[Λ] N) →ₗ[k] (P₁ →ₗ[Λ] N)` is surjective, then every short exact
sequence `0 ⟶ Y ⟶ E ⟶ P₀ ⧸ range f ⟶ 0` with `Y ∈ isFinitelyGeneratedByObj N` splits. -/
lemma isExtOneSplit_cokernel_of_surjective_lcomp
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [Module.Projective Λ P₀]
    [AddCommGroup P₁] [Module Λ P₁] [Module.Projective Λ P₁]
    (f : P₁ →ₗ[Λ] P₀) (N : ModuleCat.{u} Λ)
    (hsurj : Function.Surjective (f.lcomp k N))
    {Y : ModuleCat.{u} Λ} (hY : ObjectProperty.isFinitelyGeneratedByObj N Y) :
    IsExtOneSplit (ModuleCat.of Λ (P₀ ⧸ LinearMap.range f)) Y := by
  intro S hS hX1 hX3
  subst hX1
  obtain ⟨m, q, hq⟩ := hY
  have : Projective (ModuleCat.of Λ P₀) := ModuleCat.projective_of_categoryTheory_projective _
  have : Projective (ModuleCat.of Λ P₁) := ModuleCat.projective_of_categoryTheory_projective _
  have : Epi S.g := hS.epi_g
  have : Mono S.f := hS.mono_f
  let π : ModuleCat.of Λ P₀ ⟶ S.X₃ :=
    ModuleCat.ofHom (LinearMap.range f).mkQ ≫ eqToHom hX3.symm
  let h0 : ModuleCat.of Λ P₀ ⟶ S.X₂ := Projective.factorThru π S.g
  have hh0 : h0 ≫ S.g = π := Projective.factorThru_comp π S.g
  have hfcomp : (ModuleCat.ofHom f ≫ h0) ≫ S.g = 0 := by
    rw [Category.assoc, hh0]
    apply ModuleCat.hom_ext
    ext x
    change (eqToHom hX3.symm).hom ((LinearMap.range f).mkQ (f x)) = 0
    have hx : (LinearMap.range f).mkQ (f x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    rw [hx, map_zero]
  obtain ⟨h1, hh1⟩ := hS.exact.lift' (ModuleCat.ofHom f ≫ h0) hfcomp
  let h1' : ModuleCat.of Λ P₁ ⟶ biproduct (fun _ : Fin m ↦ N) := Projective.factorThru h1 q
  have hh1' : h1' ≫ q = h1 := Projective.factorThru_comp h1 q
  have hlift : ∀ i : Fin m, ∃ s : P₀ →ₗ[Λ] N, s ∘ₗ f = (h1' ≫ biproduct.π _ i).hom := fun i ↦
    hsurj (h1' ≫ biproduct.π _ i).hom
  choose s hs using hlift
  let s' : ModuleCat.of Λ P₀ ⟶ biproduct (fun _ : Fin m ↦ N) :=
    biproduct.lift (fun i ↦ ModuleCat.ofHom (s i))
  have hs' : ModuleCat.ofHom f ≫ s' = h1' := by
    apply biproduct.hom_ext
    intro i
    rw [Category.assoc, biproduct.lift_π]
    exact ModuleCat.hom_ext (hs i)
  let u : P₀ →ₗ[Λ] S.X₂ := (h0 - s' ≫ q ≫ S.f).hom
  have huker : LinearMap.range f ≤ LinearMap.ker u := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    have hcomp : ModuleCat.ofHom f ≫ (h0 - s' ≫ q ≫ S.f) = 0 := by
      rw [Preadditive.comp_sub, reassoc_of% hs', reassoc_of% hh1', hh1, sub_self]
    exact ConcreteCategory.congr_hom hcomp x
  let lift : ModuleCat.of Λ (P₀ ⧸ LinearMap.range f) ⟶ S.X₂ :=
    ModuleCat.ofHom ((LinearMap.range f).liftQ u huker)
  refine ⟨eqToHom hX3 ≫ lift, ?_⟩
  have hepi : Epi π := by
    dsimp only [π]
    have : Epi (ModuleCat.ofHom (LinearMap.range f).mkQ) :=
      (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
    exact epi_comp _ _
  rw [← cancel_epi π, Category.comp_id]
  have hπlift : π ≫ eqToHom hX3 ≫ lift = h0 - s' ≫ q ≫ S.f := by
    dsimp only [π]
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    apply ModuleCat.hom_ext
    ext x
    change ((LinearMap.range f).liftQ u huker) ((LinearMap.range f).mkQ x) = u x
    rfl
  calc π ≫ (eqToHom hX3 ≫ lift) ≫ S.g
      = (π ≫ eqToHom hX3 ≫ lift) ≫ S.g := by rw [← Category.assoc]
    _ = (h0 - s' ≫ q ≫ S.f) ≫ S.g := by rw [hπlift]
    _ = π := by
      rw [Preadditive.sub_comp, Category.assoc, Category.assoc, S.zero,
        comp_zero, comp_zero, sub_zero, hh0]

omit [FiniteDimensional k Λ] in
/-- If every short exact sequence `0 ⟶ Y ⟶ E ⟶ P₀ ⧸ range f ⟶ 0` splits, then every
`Λ`-linear map `range f →ₗ[Λ] Y` extends to `P₀ →ₗ[Λ] Y`, so `LinearMap.HomCocycleQuotient f Y`
is subsingleton. -/
private lemma subsingleton_homCocycleQuotient_of_isExtOneSplit
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀]
    [AddCommGroup P₁] [Module Λ P₁]
    (f : P₁ →ₗ[Λ] P₀) (Y : ModuleCat.{u} Λ)
    (hsplit : IsExtOneSplit (ModuleCat.of Λ (P₀ ⧸ LinearMap.range f)) Y) :
    Subsingleton (LinearMap.HomCocycleQuotient (k := k) f Y) := by
  let e := LinearMap.homCocycleQuotientEquivRange (k := k) f (N := Y)
  rw [e.toEquiv.subsingleton_congr]
  refine ⟨fun a b ↦ ?_⟩
  suffices hzero : ∀ c : (LinearMap.range f →ₗ[Λ] Y) ⧸
      LinearMap.range ((LinearMap.range f).subtype.lcomp k Y), c = 0 by
    rw [hzero a, hzero b]
  intro c
  induction c using Submodule.Quotient.induction_on with | _ h =>
  rw [Submodule.Quotient.mk_eq_zero]
  let K : Submodule Λ (Y × P₀) :=
    LinearMap.range ((LinearMap.inl Λ Y P₀).comp h -
      (LinearMap.inr Λ Y P₀).comp (LinearMap.range f).subtype)
  let E : ModuleCat.{u} Λ := ModuleCat.of Λ ((Y × P₀) ⧸ K)
  let i : Y ⟶ E := ModuleCat.ofHom (K.mkQ.comp (LinearMap.inl Λ Y P₀))
  let p_raw : (Y × P₀) →ₗ[Λ] (P₀ ⧸ LinearMap.range f) :=
    (LinearMap.range f).mkQ.comp (LinearMap.snd Λ Y P₀)
  have hp_ker : K ≤ LinearMap.ker p_raw := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    simp [p_raw, (Submodule.Quotient.mk_eq_zero _).mpr x.property]
  let p : E ⟶ ModuleCat.of Λ (P₀ ⧸ LinearMap.range f) := ModuleCat.ofHom (K.liftQ p_raw hp_ker)
  have hip : i ≫ p = 0 := by
    apply ModuleCat.hom_ext
    ext y
    change (LinearMap.range f).mkQ (0 : P₀) = 0
    exact map_zero _
  let S : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk i p hip
  have hmono : Mono i := by
    rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro y hy
    have hmem : (y, (0 : P₀)) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hy
    obtain ⟨x, hx⟩ := hmem
    have hx2 : -x.val = 0 := by simpa using congrArg Prod.snd hx
    have hx0 : x = 0 := Subtype.ext (neg_eq_zero.mp hx2)
    have hx1 : h x = y := by simpa using congrArg Prod.fst hx
    rw [hx0, map_zero] at hx1
    exact hx1.symm
  have hepi : Epi p := by
    rw [ModuleCat.epi_iff_surjective]
    intro q
    induction q using Submodule.Quotient.induction_on with | _ x =>
    exact ⟨Submodule.Quotient.mk (0, x), rfl⟩
  have hexact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    induction z using Submodule.Quotient.induction_on with | _ yx =>
    have hx : yx.2 ∈ LinearMap.range f := (Submodule.Quotient.mk_eq_zero _).mp hz
    refine ⟨yx.1 + h ⟨yx.2, hx⟩, ?_⟩
    change Submodule.Quotient.mk (yx.1 + h ⟨yx.2, hx⟩, (0 : P₀)) = Submodule.Quotient.mk yx
    rw [Submodule.Quotient.eq]
    refine ⟨⟨yx.2, hx⟩, ?_⟩
    ext <;> simp
  have hS : S.ShortExact := ShortComplex.ShortExact.mk hexact
  obtain ⟨s, hs⟩ := hsplit S hS rfl rfl
  let jP : ModuleCat.of Λ P₀ ⟶ E := ModuleCat.ofHom (K.mkQ.comp (LinearMap.inr Λ Y P₀))
  let diff : ModuleCat.of Λ P₀ ⟶ E := jP - ModuleCat.ofHom (LinearMap.range f).mkQ ≫ s
  have hdiffp : diff ≫ p = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs, Category.comp_id]
    apply ModuleCat.hom_ext
    ext x
    change (LinearMap.range f).mkQ x - (LinearMap.range f).mkQ x = 0
    exact sub_self _
  obtain ⟨hExt, hhExt⟩ := hS.exact.lift' diff hdiffp
  refine ⟨hExt.hom, ?_⟩
  ext x
  have h1 : i.hom (hExt.hom x.val) = diff.hom x.val := ConcreteCategory.congr_hom hhExt x.val
  have hmk0 : (LinearMap.range f).mkQ x.val = 0 := (Submodule.Quotient.mk_eq_zero _).mpr x.property
  have h2 : diff.hom x.val = Submodule.Quotient.mk ((0 : Y), x.val) := by
    change Submodule.Quotient.mk ((0 : Y), x.val) - s.hom ((LinearMap.range f).mkQ x.val) = _
    rw [hmk0, map_zero, sub_zero]
  have h3 : Submodule.Quotient.mk ((0 : Y), x.val) = i.hom (h x) := by
    change Submodule.Quotient.mk ((0 : Y), x.val) = Submodule.Quotient.mk (h x, (0 : P₀))
    rw [Submodule.Quotient.eq]
    refine ⟨-x, ?_⟩
    ext <;> simp
  exact (ModuleCat.mono_iff_injective i).mp hmono (h1.trans (h2.trans h3))

/-- The dual `D(Λ_Λ)` is a finite-dimensional injective cogenerator of `mod(Λ)`. -/
private lemma exists_finDim_injective_embedding (Y : ModuleCat.{u} Λ) [FiniteDimensional k Y] :
    ∃ (I : ModuleCat.{u} Λ) (ι : Y ⟶ I),
      FiniteDimensional k I ∧ Injective I ∧ Mono ι := by
  have h_emb : ∀ (L : ModuleCat.{u} Λᵐᵒᵖ) (_eL : L ≃ₗ[Λᵐᵒᵖ] Λᵐᵒᵖ),
      ∃ (I : ModuleCat.{u} Λ) (ι : Y ⟶ I),
        FiniteDimensional k I ∧ Injective I ∧ Mono ι := fun L eL ↦ by
    let eLk : L ≃ₗ[k] Λ :=
      { toFun := fun x ↦ (eL x).unop
        invFun := fun a ↦ eL.symm (MulOpposite.op a)
        left_inv := fun x ↦ by simp
        right_inv := fun a ↦ by simp
        map_add' := fun x y ↦ by rw [map_add]; rfl
        map_smul' := fun c x ↦ by
          change (eL ((algebraMap k Λᵐᵒᵖ c) • x)).unop = c • (eL x).unop
          rw [eL.map_smul]
          change (eL x).unop * algebraMap k Λ c = c • (eL x).unop
          rw [← Algebra.commutes, ← Algebra.smul_def] }
    have hLfin : FiniteDimensional k L := eLk.symm.finiteDimensional
    have hLproj : Module.Projective Λᵐᵒᵖ L := Module.Projective.of_equiv eL.symm
    let Q : ModuleCat.{u} Λ := finDimDualLeft k L
    have hQfin : FiniteDimensional k Q := inferInstance
    let eQ : Q ≃ₗ[k] Module.Dual k Λ :=
      (finDimDualLeftEquiv k L).trans (LinearEquiv.dualMap eLk.symm)
    have heQ : ∀ (a : Λ) (q : Q) (x : Λ), eQ (a • q) x = eQ q (x * a) := fun a q x ↦ by
      change finDimDualLeftEquiv k L (a • q) (eLk.symm x) =
        finDimDualLeftEquiv k L q (eLk.symm (x * a))
      rw [finDimDualLeftEquiv_smul]
      congr 1
      apply eL.injective
      rw [eL.map_smul]
      change MulOpposite.op a * eL (eL.symm (MulOpposite.op x)) =
        eL (eL.symm (MulOpposite.op (x * a)))
      simp [MulOpposite.op_mul]
    have hQinj : Module.Injective Λ Q :=
      ((finDimDualLeftEquiv k L).moduleInjective_iff_projective_of_dual
        (fun a q x ↦ finDimDualLeftEquiv_smul k L a q x)).mpr hLproj
    have hQinjObj : Injective Q := (Module.injective_iff_injective_object Λ Q).mp hQinj
    obtain ⟨n, f, hf⟩ := eQ.exists_injective_linearMap_pi_of_dual heQ Y
    let B : ℕ → ModuleCat.{u} Λ := fun m ↦ biproduct (fun _ : Fin m ↦ Q)
    have hfin_inj : ∀ m : ℕ, FiniteDimensional k (B m) ∧ Injective (B m) := by
      intro m
      induction m with
      | zero =>
        have hzero : IsZero (B 0) := by
          rw [IsZero.iff_id_eq_zero]
          apply biproduct.hom_ext
          intro i
          exact Fin.elim0 i
        refine ⟨(finDimProp_iff k Λ (B 0)).mp ((finDimProp k Λ).prop_of_isZero hzero), ?_⟩
        exact ⟨fun {_ _} _ _ _ ↦ ⟨0, hzero.eq_of_tgt _ _⟩⟩
      | succ m ih =>
        obtain ⟨ih_fin, ih_inj⟩ := ih
        let pHead : B (m + 1) ⟶ B m :=
          biproduct.lift fun i ↦ biproduct.π (fun _ : Fin (m + 1) ↦ Q) i.castSucc
        let iHead : B m ⟶ B (m + 1) :=
          biproduct.desc fun i ↦ biproduct.ι (fun _ : Fin (m + 1) ↦ Q) i.castSucc
        have hiHead_last : biproduct.ι (fun _ : Fin (m + 1) ↦ Q) (Fin.last m) ≫ pHead = 0 := by
          apply biproduct.hom_ext
          intro j
          simp [pHead, (Fin.castSucc_ne_last j).symm]
        have hiHead_cast : ∀ j : Fin m,
            biproduct.ι (fun _ : Fin (m + 1) ↦ Q) j.castSucc ≫ pHead =
              biproduct.ι (fun _ : Fin m ↦ Q) j := fun j ↦ by
          apply biproduct.hom_ext
          intro r
          simp [pHead, biproduct.ι_π, Fin.castSucc_inj]
        let e : B (m + 1) ≅ B m ⊞ Q :=
          { hom := biprod.lift pHead (biproduct.π (fun _ : Fin (m + 1) ↦ Q) (Fin.last m))
            inv := biprod.desc iHead (biproduct.ι (fun _ : Fin (m + 1) ↦ Q) (Fin.last m))
            hom_inv_id := by
              apply biproduct.hom_ext'
              intro i
              rw [Category.comp_id, biprod.lift_desc, Preadditive.comp_add]
              refine Fin.lastCases ?_ ?_ i
              · rw [← Category.assoc, hiHead_last, zero_comp, zero_add, ← Category.assoc]
                simp
              · intro j
                rw [← Category.assoc, hiHead_cast j, ← Category.assoc,
                  biproduct.ι_π_ne _ (Fin.castSucc_ne_last j), zero_comp, add_zero]
                simp [iHead]
            inv_hom_id := by
              apply biprod.hom_ext'
              · apply biproduct.hom_ext'
                intro j
                apply biprod.hom_ext
                · simp [iHead, hiHead_cast j]
                · simp [iHead, Fin.castSucc_ne_last j]
              · apply biprod.hom_ext
                · simp [hiHead_last]
                · simp }
        have hbiprod_inj : Injective (B m ⊞ Q) := by
          refine ⟨fun {_ _} u v _ ↦ ?_⟩
          obtain ⟨g₁, hg₁⟩ := ih_inj.factors (u ≫ biprod.fst) v
          obtain ⟨g₂, hg₂⟩ := hQinjObj.factors (u ≫ biprod.snd) v
          refine ⟨biprod.lift g₁ g₂, ?_⟩
          apply biprod.hom_ext
          · rw [Category.assoc, biprod.lift_fst, hg₁]
          · rw [Category.assoc, biprod.lift_snd, hg₂]
        exact ⟨(finDimProp_iff k Λ (B (m + 1))).mp ((finDimProp k Λ).prop_of_iso e.symm
          ((finDimProp k Λ).prop_biprod ((finDimProp_iff k Λ (B m)).mpr ih_fin)
            ((finDimProp_iff k Λ Q).mpr hQfin))),
          Injective.of_iso e.symm hbiprod_inj⟩
    let comp_i : Fin n → (Y ⟶ Q) := fun i ↦
      ModuleCat.ofHom (X := Y) (Y := Q)
        ({ toFun := fun y ↦ f y i
           map_add' := fun y₁ y₂ ↦ by rw [map_add]; rfl
           map_smul' := fun a y ↦ by rw [map_smul]; rfl } : Y →ₗ[Λ] Q)
    let ι : Y ⟶ B n := biproduct.lift comp_i
    have hιmono : Mono ι := by
      rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
      intro y hy
      apply hf
      rw [map_zero]
      funext i
      have hi : (biproduct.π (fun _ : Fin n ↦ Q) i).hom (ι.hom y) = 0 := by
        rw [hy, map_zero]
      have hcomp : ι ≫ biproduct.π (fun _ : Fin n ↦ Q) i = comp_i i := biproduct.lift_π comp_i i
      have hval := ConcreteCategory.congr_hom hcomp y
      exact hval.symm.trans hi
    exact ⟨B n, ι, (hfin_inj n).1, (hfin_inj n).2, hιmono⟩
  exact h_emb (ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) (LinearEquiv.refl Λᵐᵒᵖ Λᵐᵒᵖ)

omit [FiniteDimensional k Λ] in
/-- Every submodule of a finite-dimensional injective `Λ`-module admits an injective hull
(a direct summand of the ambient injective in which the submodule is essential). -/
private lemma exists_essential_injective_hull {I : ModuleCat.{u} Λ} [FiniteDimensional k I]
    [Module.Injective Λ I] (A : Submodule Λ I) :
    ∃ E : Submodule Λ I, A ≤ E ∧
      (∀ N : Submodule Λ I, N ≤ E → N ⊓ A = ⊥ → N = ⊥) ∧
      Module.Injective Λ E := by
  let S : Set ℕ :=
    {d | ∃ E : Submodule Λ I, A ≤ E ∧
      (∀ N : Submodule Λ I, N ≤ E → N ⊓ A = ⊥ → N = ⊥) ∧ Module.finrank k E = d}
  have hS_ne : S.Nonempty := ⟨Module.finrank k A, A, le_rfl, fun N hN hbot ↦ by
    rwa [inf_of_le_left hN] at hbot, rfl⟩
  have hS_bdd : BddAbove S := ⟨Module.finrank k I, by
    rintro d ⟨E, _, _, rfl⟩; exact Submodule.finrank_le (E.restrictScalars k)⟩
  obtain ⟨E, hAE, hEss, hEmax⟩ := Nat.sSup_mem hS_ne hS_bdd
  let SC : Set ℕ := {d | ∃ C : Submodule Λ I, E ⊓ C = ⊥ ∧ Module.finrank k C = d}
  have hSC_ne : SC.Nonempty := ⟨Module.finrank k (⊥ : Submodule Λ I), ⊥, inf_bot_eq E, rfl⟩
  have hSC_bdd : BddAbove SC := ⟨Module.finrank k I, by
    rintro d ⟨C, _, rfl⟩; exact Submodule.finrank_le (C.restrictScalars k)⟩
  obtain ⟨C, hEC, hCmax⟩ := Nat.sSup_mem hSC_ne hSC_bdd
  let q : E →ₗ[Λ] (I ⧸ C) := C.mkQ.comp E.subtype
  have hq_inj : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have heC : (e : I) ∈ C := (Submodule.Quotient.mk_eq_zero C).mp he
    have heEC : (e : I) ∈ E ⊓ C := ⟨e.property, heC⟩
    rw [hEC] at heEC
    exact Subtype.ext heEC
  have hq_ess : ∀ L : Submodule Λ (I ⧸ C), L ⊓ LinearMap.range q = ⊥ → L = ⊥ := by
    intro L hL
    let L' : Submodule Λ I := L.comap C.mkQ
    have hCL' : C ≤ L' := fun x hx ↦ by
      change C.mkQ x ∈ L
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr hx]
      exact L.zero_mem
    have hEL' : E ⊓ L' = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxE, hxL'⟩
      have hmem : C.mkQ x ∈ L ⊓ LinearMap.range q := ⟨hxL', ⟨⟨x, hxE⟩, rfl⟩⟩
      rw [hL] at hmem
      have hxC : x ∈ C := (Submodule.Quotient.mk_eq_zero C).mp hmem
      have hxEC : x ∈ E ⊓ C := ⟨hxE, hxC⟩
      rwa [hEC] at hxEC
    have hle : Module.finrank k L' ≤ Module.finrank k C := by
      rw [hCmax]
      exact le_csSup hSC_bdd ⟨L', hEL', rfl⟩
    have hEq : C.restrictScalars k = L'.restrictScalars k :=
      Submodule.eq_of_le_of_finrank_le hCL' hle
    have hCEq : C = L' := by ext x; exact SetLike.ext_iff.mp hEq x
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective C y
    have hxL' : x ∈ L' := hy
    rw [← hCEq] at hxL'
    rw [Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero C).mpr hxL'
  obtain ⟨φ, hφ⟩ := Module.Injective.out (R := Λ) (Q := I) q hq_inj E.subtype
  have _hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    refine hq_ess (LinearMap.ker φ) ?_
    rw [eq_bot_iff]
    rintro _ ⟨hker, ⟨e, rfl⟩⟩
    have he0 : (e : I) = 0 := by
      have h1 := hφ e
      simpa [LinearMap.mem_ker.mp hker] using h1.symm
    have hsub : e = 0 := Subtype.ext he0
    rw [hsub, map_zero]
    exact Submodule.zero_mem ⊥
  have hE_le : E ≤ LinearMap.range φ := fun x hx ↦ ⟨q ⟨x, hx⟩, hφ ⟨x, hx⟩⟩
  have hφ_ess : ∀ N : Submodule Λ I, N ≤ LinearMap.range φ → N ⊓ A = ⊥ → N = ⊥ := by
    intro N hN hNA
    have hNE : N ⊓ E = ⊥ := hEss (N ⊓ E) inf_le_right (by
      rw [inf_assoc, inf_of_le_right hAE, hNA])
    let L : Submodule Λ (I ⧸ C) := N.comap φ
    have hLq : L ⊓ LinearMap.range q = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨hyL, ⟨e, rfl⟩⟩
      have heN : (e : I) ∈ N := by
        have h1 := hφ e
        simpa [L, h1] using hyL
      have he0 : (e : I) ∈ E ⊓ N := ⟨e.property, heN⟩
      rw [inf_comm, hNE] at he0
      have hsub : e = 0 := Subtype.ext he0
      rw [hsub, map_zero]
      exact Submodule.zero_mem ⊥
    have hLbot : L = ⊥ := hq_ess L hLq
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := hN hx
    have hy : y ∈ L := hx
    rw [hLbot] at hy
    rw [hy, map_zero]
    exact Submodule.zero_mem ⊥
  have hfin_le : Module.finrank k (LinearMap.range φ) ≤ Module.finrank k E := by
    rw [hEmax]
    exact le_csSup hS_bdd ⟨LinearMap.range φ, hAE.trans hE_le, hφ_ess, rfl⟩
  have hEqRange : E.restrictScalars k = (LinearMap.range φ).restrictScalars k :=
    Submodule.eq_of_le_of_finrank_le hE_le hfin_le
  have hRange : LinearMap.range φ = E := by ext x; exact (SetLike.ext_iff.mp hEqRange x).symm
  let r : I →ₗ[Λ] E :=
    (φ.comp C.mkQ).codRestrict E fun x ↦ by rw [← hRange]; exact ⟨C.mkQ x, rfl⟩
  have hre : r.comp E.subtype = LinearMap.id := by
    ext e
    exact hφ e
  have hEinj : Module.Injective Λ E := by
    refine ⟨fun {X Y} _ _ _ _ g hg u ↦ ?_⟩
    obtain ⟨v, hv⟩ := Module.Injective.out (R := Λ) (Q := I) g hg (E.subtype.comp u)
    refine ⟨r.comp v, fun x ↦ ?_⟩
    have h1 := hv x
    have h2 := LinearMap.congr_fun hre (u x)
    simpa [LinearMap.comp_apply, h1] using h2
  exact ⟨E, hAE, hEss, hEinj⟩

/-- For a minimal projective presentation `p : P₁ →ₗ[Λ] P₀` (`IsSuperfluous (ker p)`),
`AuslanderReitenTranslate k p` admits no nonzero finite-dimensional injective retract. -/
private lemma subsingleton_of_injective_retract_translate
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [Module.Projective Λ P₀]
    [AddCommGroup P₁] [Module Λ P₁] [Module.Finite Λ P₁] [Module.Projective Λ P₁]
    {p : P₁ →ₗ[Λ] P₀} (hsup : IsSuperfluous (LinearMap.ker p))
    (E : ModuleCat.{u} Λ) [FiniteDimensional k E] [Module.Injective Λ E]
    (i : E →ₗ[Λ] AuslanderReitenTranslate k k p)
    (r : AuslanderReitenTranslate k k p →ₗ[Λ] E)
    (hri : r.comp i = LinearMap.id) : Subsingleton E := by
  let Q : ModuleCat.{u} Λᵐᵒᵖ := finDimDual k E
  have hQfin : FiniteDimensional k Q := inferInstance
  have hQproj : Module.Projective Λᵐᵒᵖ Q := by
    let eQ : E ≃ₗ[k] Module.Dual k Q :=
      ((finDimDualEvalIso k E).toLinearEquiv.restrictScalars k).trans (finDimDualLeftEquiv k Q)
    exact (eQ.moduleInjective_iff_projective_of_dual (fun a x φ ↦ by
      change finDimDualLeftEquiv k Q ((finDimDualEval k E).hom (a • x)) φ =
        finDimDualLeftEquiv k Q ((finDimDualEval k E).hom x) (MulOpposite.op a • φ)
      simp)).mp inferInstance
  let Tr : Type u := AuslanderReitenTranspose p
  have hTrfin : FiniteDimensional k Tr := Module.Finite.trans Λᵐᵒᵖ Tr
  have hi_k : ∀ (c : k) (x : E), i (c • x) = c • i x := fun c x ↦ MatlisDual.ext fun t ↦ by
    have h1 : i (c • x) = (algebraMap k Λ c) • i x := by rw [← algebraMap_smul Λ c x, i.map_smul]
    rw [h1, MatlisDual.smul_apply, show MulOpposite.op (algebraMap k Λ c) = algebraMap k Λᵐᵒᵖ c
      from rfl, algebraMap_smul, map_smul, LinearEquiv.map_smul]; rfl
  have hr_k : ∀ (c : k) (φ : AuslanderReitenTranslate k k p), r (c • φ) = c • r φ := fun c φ ↦ by
    have h2 : (algebraMap k Λ c) • φ = c • φ := MatlisDual.ext fun t ↦ by
      rw [MatlisDual.smul_apply, show MulOpposite.op (algebraMap k Λ c) = algebraMap k Λᵐᵒᵖ c
        from rfl, algebraMap_smul, map_smul, LinearEquiv.map_smul]; rfl
    rw [← h2, r.map_smul, algebraMap_smul]
  let rQ : Tr →ₗ[Λᵐᵒᵖ] Q :=
    { toFun := fun t ↦ (finDimDualEquiv k E).symm
        { toFun := fun x ↦ MatlisDual.equivLinearMap k k Tr (i x) t
          map_add' := fun x y ↦ by rw [map_add, map_add]; rfl
          map_smul' := fun c x ↦ by rw [hi_k, map_smul]; rfl }
      map_add' := fun t₁ t₂ ↦ (finDimDualEquiv k E).injective <| by
        ext x; exact map_add (MatlisDual.equivLinearMap k k Tr (i x)) t₁ t₂
      map_smul' := fun a t ↦ (finDimDualEquiv k E).injective <| by
        ext x
        change MatlisDual.equivLinearMap k k Tr (i x) (a • t) =
          MatlisDual.equivLinearMap k k Tr (i (a.unop • x)) t
        rw [i.map_smul, MatlisDual.smul_apply, MulOpposite.op_unop] }
  let mkDual : Q → Module.Dual k (Module.Dual k Tr) := fun φ ↦
    { toFun := fun ψ ↦ finDimDualEquiv k E φ (r ((MatlisDual.equivLinearMap k k Tr).symm ψ))
      map_add' := fun ψ₁ ψ₂ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c ψ ↦ by rw [map_smul, hr_k, map_smul]; rfl }
  let eTr := MatlisDual.equivLinearMap k k Tr
  let sQ : Q →ₗ[Λᵐᵒᵖ] Tr :=
    { toFun := fun φ ↦ (Module.evalEquiv k Tr).symm (mkDual φ)
      map_add' := fun φ₁ φ₂ ↦ (Module.evalEquiv k Tr).injective <| by ext ψ; simp [mkDual]
      map_smul' := fun a φ ↦ (Module.evalEquiv k Tr).injective <| by
        ext ψ
        have h1 : (Module.evalEquiv k Tr) (a • (Module.evalEquiv k Tr).symm (mkDual φ)) ψ =
            finDimDualEquiv k E φ (r (a.unop • eTr.symm ψ)) := by
          have h2 := LinearMap.congr_fun ((Module.evalEquiv k Tr).apply_symm_apply (mkDual φ))
            (eTr (a.unop • eTr.symm ψ))
          rw [Module.evalEquiv_apply, Module.Dual.eval_apply, MatlisDual.smul_apply,
            MulOpposite.op_unop, LinearEquiv.apply_symm_apply] at h2
          change ψ (a • (Module.evalEquiv k Tr).symm (mkDual φ)) =
            finDimDualEquiv k E φ (r (eTr.symm (eTr (a.unop • eTr.symm ψ)))) at h2
          rwa [LinearEquiv.symm_apply_apply] at h2
        rw [LinearEquiv.apply_symm_apply, RingHom.id_apply]
        change finDimDualEquiv k E (a • φ) (r (eTr.symm ψ)) = _
        rw [h1, finDimDualEquiv_smul, r.map_smul] }
  have hrQsQ : rQ.comp sQ = LinearMap.id := by
    ext φ; apply (finDimDualEquiv k E).injective; ext x
    have h1 := LinearMap.congr_fun ((Module.evalEquiv k Tr).apply_symm_apply (mkDual φ))
      (eTr (i x))
    change (eTr (i x)) ((Module.evalEquiv k Tr).symm (mkDual φ)) =
      finDimDualEquiv k E φ (r (eTr.symm (eTr (i x)))) at h1
    rwa [LinearEquiv.symm_apply_apply, show r (i x) = x from LinearMap.congr_fun hri x] at h1
  have hQsub : Subsingleton Q := hsup.subsingleton_of_retract_auslanderReitenTranspose rQ sQ hrQsQ
  have hDsub : Subsingleton (Module.Dual k E) :=
    (finDimDualEquiv k E).toEquiv.subsingleton_congr.mp hQsub
  refine ⟨fun x y ↦ ?_⟩
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero k (sub_ne_zero.mpr hne)
  exact hφ (by rw [Subsingleton.elim φ 0]; rfl)

/-- **Auslander–Smalø splitting criterion (presentation form)**: for a minimal projective
presentation `p : P₁ →ₗ[Λ] P₀` of `M = P₀ ⧸ range p` and any finite-dimensional `N`,
`Hom_Λ(N, D Tr p) = 0` if and only if every short exact sequence `0 ⟶ Y ⟶ E ⟶ M ⟶ 0` with
`Y ∈ Fac(N)` splits. -/
theorem subsingleton_hom_translate_iff_isExtOneSplit_fac
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [Module.Finite Λ P₀] [Module.Projective Λ P₀]
    [AddCommGroup P₁] [Module Λ P₁] [Module.Finite Λ P₁] [Module.Projective Λ P₁]
    {p : P₁ →ₗ[Λ] P₀} (hsup : IsSuperfluous (LinearMap.ker p))
    (N : ModuleCat.{u} Λ) [FiniteDimensional k N] :
    Subsingleton (N ⟶ ModuleCat.of Λ (AuslanderReitenTranslate k k p)) ↔
      ∀ Y : ModuleCat.{u} Λ,
        (ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λ) Y →
        IsExtOneSplit (ModuleCat.of Λ (P₀ ⧸ LinearMap.range p)) Y := by
  constructor
  · intro hsub Y ⟨hYfac, _⟩
    have hsurj : Function.Surjective (p.lcomp k N) := by
      have hdual : Subsingleton (Module.Dual k ((P₁ →ₗ[Λ] N) ⧸ LinearMap.range (p.lcomp k N))) := by
        let e1 := LinearMap.auslanderReitenHomCokernelDualEquiv (k := k) (N := N) (E := k) p
        have hsub2 : Subsingleton (N →ₗ[Λ] AuslanderReitenTranslate k k p) :=
          ⟨fun f g ↦ congrArg ModuleCat.Hom.hom
            (Subsingleton.elim (ModuleCat.ofHom f) (ModuleCat.ofHom g))⟩
        exact e1.toEquiv.subsingleton_congr.mpr hsub2
      intro g; by_contra hg
      have hne : (Submodule.Quotient.mk g : (P₁ →ₗ[Λ] N) ⧸ LinearMap.range (p.lcomp k N)) ≠ 0 := by
        rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
      obtain ⟨φ, hφ⟩ := exists_dual_ne_zero k hne
      exact hφ (by rw [Subsingleton.elim φ 0]; rfl)
    exact isExtOneSplit_cokernel_of_surjective_lcomp (k := k) p N hsurj hYfac
  · intro hsplit
    refine ⟨fun f g ↦ ?_⟩
    suffices hzero : ∀ φ : N ⟶ ModuleCat.of Λ (AuslanderReitenTranslate k k p), φ = 0 by
      rw [hzero f, hzero g]
    let T : ModuleCat.{u} Λ := ModuleCat.of Λ (AuslanderReitenTranslate k k p)
    have h_step : ∀ (Y : ModuleCat.{u} Λ) (qY : N ⟶ Y) (j : Y ⟶ T),
        Epi qY → Mono j → j ≠ 0 → False := fun Y qY j hqY_epi hj_mono hj_ne ↦ by
      have hYfinProp : finDimProp k Λ Y :=
        (finDimProp k Λ).prop_of_epi qY ((finDimProp_iff k Λ N).mpr inferInstance)
      have hYfin : FiniteDimensional k Y := (finDimProp_iff k Λ Y).mp hYfinProp
      have hYfac : ObjectProperty.isFinitelyGeneratedByObj N Y := by
        refine ⟨1, biproduct.π (fun _ : Fin 1 ↦ N) 0 ≫ qY, ?_⟩
        exact epi_comp _ _
      have hcocyc : Subsingleton (LinearMap.HomCocycleQuotient (k := k) p Y) :=
        subsingleton_homCocycleQuotient_of_isExtOneSplit (k := k) p Y
          (hsplit Y ⟨hYfac, hYfinProp⟩)
      let eSt := LinearMap.auslanderReitenStableHomEquiv (k := k) p Y
      have hstSub : Subsingleton
          ((ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor.obj Y ⟶
            (ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor.obj T) :=
        eSt.toEquiv.subsingleton_congr.mpr (by
          refine ⟨fun u v ↦ LinearMap.ext fun x ↦ ?_⟩
          rw [hcocyc.elim x 0, map_zero, map_zero])
      have hj_st : (ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor.map j = 0 :=
        Subsingleton.elim _ _
      have hj_fac : (ExactStructure.abelian (ModuleCat.{u} Λ)).isInjective.FactorsThrough j :=
        (ExactStructure.injectiveStableFunctor_map_eq_zero_iff
          (E := ExactStructure.abelian (ModuleCat.{u} Λ)) (f := j)).mp hj_st
      obtain ⟨J, hJinj, a, b, hab⟩ := (ObjectProperty.factorsThrough_iff _ _).mp hj_fac
      have hJinjObj : Injective J := (ExactStructure.abelian_isInjective_iff J).mp hJinj
      have hJinjMod : Module.Injective Λ J :=
        (Module.injective_iff_injective_object Λ J).mpr hJinjObj
      obtain ⟨I₀, ι₀, hI₀fin, hI₀injObj, hι₀mono⟩ := exists_finDim_injective_embedding (k := k) Y
      have hI₀injMod : Module.Injective Λ I₀ :=
        (Module.injective_iff_injective_object Λ I₀).mpr hI₀injObj
      obtain ⟨u, hu⟩ := Module.Injective.out (R := Λ) (Q := J) ι₀.hom
        ((ModuleCat.mono_iff_injective ι₀).mp hι₀mono) a.hom
      let b' : I₀ →ₗ[Λ] AuslanderReitenTranslate k k p := b.hom.comp u
      have hb'ι : b'.comp ι₀.hom = j.hom := by
        apply LinearMap.ext
        intro y
        change b.hom (u (ι₀.hom y)) = j.hom y
        rw [hu y]
        exact (ConcreteCategory.congr_hom hab y).symm
      obtain ⟨E, hAE, hEss, hEinj⟩ :=
        exists_essential_injective_hull (k := k) (I := I₀) (LinearMap.range ι₀.hom)
      have hb'E_inj : Function.Injective (b'.comp E.subtype) := by
        rw [← LinearMap.ker_eq_bot]
        have hbot : (LinearMap.ker (b'.comp E.subtype)).map E.subtype = ⊥ := by
          refine hEss _ (Submodule.map_subtype_le E _) ?_
          rw [eq_bot_iff]
          rintro _ ⟨⟨e, heker, rfl⟩, ⟨y, hy⟩⟩
          have hjy : j.hom y = 0 := by
            have h1 : b' (ι₀.hom y) = j.hom y := LinearMap.congr_fun hb'ι y
            rw [← h1, hy]
            exact LinearMap.mem_ker.mp heker
          have hy0 : y = 0 := (ModuleCat.mono_iff_injective j).mp hj_mono (by simpa using hjy)
          rw [← hy, hy0, map_zero]
          exact Submodule.zero_mem ⊥
        rw [eq_bot_iff]
        intro e he
        have : (e : I₀) ∈ (LinearMap.ker (b'.comp E.subtype)).map E.subtype := ⟨e, he, rfl⟩
        rw [hbot] at this
        exact Subtype.ext this
      obtain ⟨rE, hrE⟩ := Module.Injective.out (R := Λ) (Q := E)
        (b'.comp E.subtype) hb'E_inj LinearMap.id
      have _hrE' : rE.comp (b'.comp E.subtype) = LinearMap.id := LinearMap.ext hrE
      have h_sub_aux : ∀ (EMod : ModuleCat.{u} Λ) (_eIso : EMod ≅ ModuleCat.of Λ E),
          Subsingleton EMod := fun EMod eIso ↦ by
        have : Mono (ModuleCat.ofHom E.subtype) :=
          (ModuleCat.mono_iff_injective _).mpr E.injective_subtype
        have hEModFin : FiniteDimensional k EMod :=
          (finDimProp_iff k Λ EMod).mp ((finDimProp k Λ).prop_of_mono
            (eIso.hom ≫ ModuleCat.ofHom E.subtype) ((finDimProp_iff k Λ I₀).mpr hI₀fin))
        have hInjE : Injective (ModuleCat.of Λ E) :=
          (Module.injective_iff_injective_object Λ _).mp hEinj
        have hEModInj : Module.Injective Λ EMod :=
          (Module.injective_iff_injective_object Λ EMod).mpr (Injective.of_iso eIso.symm hInjE)
        exact subsingleton_of_injective_retract_translate (k := k) hsup EMod
          ((b'.comp E.subtype).comp eIso.hom.hom) (eIso.inv.hom.comp rE) (by
            apply LinearMap.ext
            intro x
            change eIso.inv.hom (rE ((b'.comp E.subtype) (eIso.hom.hom x))) = x
            rw [hrE (eIso.hom.hom x)]
            exact ConcreteCategory.congr_hom eIso.hom_inv_id x)
      have hEsub : Subsingleton E :=
        h_sub_aux (ModuleCat.of Λ E) (Iso.refl _)
      apply hj_ne
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      have hy0 : (⟨ι₀.hom y, hAE ⟨y, rfl⟩⟩ : E) = 0 := Subsingleton.elim _ _
      have hiy0 : ι₀.hom y = 0 := congrArg Subtype.val hy0
      have h1 := LinearMap.congr_fun hb'ι y
      simpa [hiy0] using h1.symm
    intro φ
    by_contra hφ
    let Y : ModuleCat.{u} Λ := ModuleCat.of Λ (LinearMap.range φ.hom)
    let qY : N ⟶ Y := ModuleCat.ofHom (X := N) (Y := Y) φ.hom.rangeRestrict
    let j : Y ⟶ T := ModuleCat.ofHom (LinearMap.range φ.hom).subtype
    refine h_step Y qY j
      ((ModuleCat.epi_iff_surjective qY).mpr (LinearMap.surjective_rangeRestrict φ.hom))
      ((ModuleCat.mono_iff_injective j).mpr (LinearMap.range φ.hom).injective_subtype) ?_
    intro hj0
    apply hφ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ConcreteCategory.congr_hom hj0 ⟨φ.hom x, ⟨x, rfl⟩⟩

end AuslanderSmalo

section TauRigidDef

/-- A finite-dimensional left `Λ`-module `M` is **$\tau$-rigid** if `Hom_Λ(M, τ M) = 0`. -/
@[expose] def IsTauRigid (k : Type u) {Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (M : ModuleCat.{u} Λ) [Module.Finite Λ M] : Prop :=
  Subsingleton (M ⟶ arTranslate k k M)

/-- Definitional formula for `IsTauRigid`. -/
lemma isTauRigid_def (k : Type u) {Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    IsTauRigid k M = Subsingleton (M ⟶ arTranslate k k M) := rfl

/-- Characterization of `IsTauRigid`. -/
@[simp, grind =]
lemma isTauRigid_iff (k : Type u) {Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [FiniteDimensional k Λ] (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    IsTauRigid k M ↔ Subsingleton (M ⟶ arTranslate k k M) := Iff.rfl

end TauRigidDef

section AuslanderSmaloTauRigid

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- **Auslander–Smalø splitting criterion**: for finite-dimensional left `Λ`-modules `M` and `N`,
`Hom_Λ(N, τ M) = 0` if and only if every short exact sequence `0 ⟶ Y ⟶ E ⟶ M ⟶ 0` with
`Y ∈ Fac(N)` splits. -/
theorem subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (M N : ModuleCat.{u} Λ)
    [FiniteDimensional k M] [FiniteDimensional k N] :
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    Subsingleton (N ⟶ arTranslate k k M) ↔
      ∀ Y : ModuleCat.{u} Λ,
        (ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λ) Y → IsExtOneSplit M Y := by
  dsimp only
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : Module.FinitePresentation Λ M := Module.finitePresentation_of_finite Λ M
  obtain ⟨P, hP⟩ := FiniteProjectivePresentation.exists_isMinimal (M := M)
  obtain ⟨eT⟩ := nonempty_iso_arTranslate k k M P hP
  let eM : ModuleCat.of Λ (P.P₀ ⧸ LinearMap.range P.p) ≅ M :=
    (P.exact.linearEquivOfSurjective P.surjective).toModuleIso
  have h1 : Subsingleton (N ⟶ arTranslate k k M) ↔
      Subsingleton (N ⟶ ModuleCat.of Λ (AuslanderReitenTranslate k k P.p)) :=
    ⟨fun h ↦ ⟨fun f g ↦ by
        have := Subsingleton.elim (f ≫ eT.inv) (g ≫ eT.inv)
        simpa [Category.assoc] using this =≫ eT.hom⟩,
      fun h ↦ ⟨fun f g ↦ by
        have := Subsingleton.elim (f ≫ eT.hom) (g ≫ eT.hom)
        simpa [Category.assoc] using this =≫ eT.inv⟩⟩
  rw [h1, subsingleton_hom_translate_iff_isExtOneSplit_fac (k := k) hP.isSuperfluous_ker N]
  exact ⟨fun h Y hY ↦ isExtOneSplit_of_iso eM (Iso.refl Y) (h Y hY),
    fun h Y hY ↦ isExtOneSplit_of_iso eM.symm (Iso.refl Y) (h Y hY)⟩

omit [FiniteDimensional k Λ] in
/-- If every short exact sequence `0 ⟶ Y ⟶ E ⟶ M ⟶ 0` with `Y ∈ Fac(M)` splits, then
`Fac(M) = isFinitelyGeneratedByObj M ⊓ finDimProp k Λ` is a finite-dimensional torsion class. -/
theorem isFinDimTorsionClass_fac_of_isExtOneSplit (M : ModuleCat.{u} Λ)
    (hsplit : ∀ Y : ModuleCat.{u} Λ,
      (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) Y → IsExtOneSplit M Y) :
    IsFinDimTorsionClass k Λ (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) := by
  rw [isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) _ inf_le_right]
  refine ⟨⟨0, isZero_zero _, (ObjectProperty.isFinitelyGeneratedByObj M).prop_zero,
      (finDimProp k Λ).prop_zero⟩,
    ⟨fun p _ ⟨h1, h2⟩ ↦ ⟨(ObjectProperty.isFinitelyGeneratedByObj M).prop_of_epi p h1,
      (finDimProp k Λ).prop_of_epi p h2⟩⟩, ?_,
    ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun X Y ⟨hX1, hX2⟩ ⟨hY1, hY2⟩ ↦
      ⟨?_, (finDimProp k Λ).prop_biprod hX2 hY2⟩⟩
  · constructor
    intro S hS ⟨hAfac, hAfin⟩ ⟨hCfac, hCfin⟩
    have hBfin : FiniteDimensional k S.X₂ :=
      (finDimProp k Λ).prop_X₂_of_shortExact hS hAfin hCfin
    refine ⟨?_, hBfin⟩
    obtain ⟨r, pA, hpA⟩ := hAfac
    obtain ⟨s, pC, hpC⟩ := hCfac
    have hlift : ∀ j : Fin s, ∃ u : M ⟶ S.X₂, u ≫ S.g = biproduct.ι _ j ≫ pC := fun j ↦ by
      let g_j : M ⟶ S.X₃ := biproduct.ι (fun _ : Fin s ↦ M) j ≫ pC
      let P : ModuleCat.{u} Λ := pullback S.g g_j
      have : Mono S.f := hS.mono_f
      have : Epi S.g := hS.epi_g
      let iP : S.X₁ ⟶ P := pullback.lift S.f 0 (by simp [S.zero])
      let pP : P ⟶ M := pullback.snd S.g g_j
      have hipP : iP ≫ pP = 0 := by simp [iP, pP]
      let SP : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk iP pP hipP
      have hSP_mono : Mono iP := by
        have : Mono (iP ≫ pullback.fst S.g g_j) := by
          dsimp only [iP]
          rw [pullback.lift_fst]
          infer_instance
        exact mono_of_mono iP (pullback.fst S.g g_j)
      have hSP_epi : Epi pP := inferInstance
      have hSP_exact : SP.Exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro z hz
        have hzg : S.g.hom ((pullback.fst S.g g_j).hom z) = 0 := by
          have hcond := ConcreteCategory.congr_hom (pullback.condition (f := S.g) (g := g_j)) z
          have hz0 : pP.hom z = 0 := hz
          simpa [pP, hz0] using hcond
        obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS.exact _ hzg
        refine ⟨a, ?_⟩
        have hf1 : (pullback.fst S.g g_j).hom (iP.hom a) = (pullback.fst S.g g_j).hom z := by
          have h1 : iP ≫ pullback.fst S.g g_j = S.f := pullback.lift_fst _ _ _
          have := ConcreteCategory.congr_hom h1 a
          simpa [ha] using this
        have hf2 : (pullback.snd S.g g_j).hom (iP.hom a) = (pullback.snd S.g g_j).hom z := by
          have h2 : iP ≫ pullback.snd S.g g_j = 0 := pullback.lift_snd _ _ _
          have h2a : (pullback.snd S.g g_j).hom (iP.hom a) = 0 := by
            simpa using ConcreteCategory.congr_hom h2 a
          exact h2a.trans hz.symm
        have hhom : ModuleCat.ofHom (LinearMap.toSpanSingleton Λ P (iP.hom a)) =
            ModuleCat.ofHom (LinearMap.toSpanSingleton Λ P z) := by
          apply pullback.hom_ext <;> apply ModuleCat.hom_ext <;> exact LinearMap.ext fun r ↦ by
            simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
              ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, map_smul]
            first | rw [hf1] | rw [hf2]
        simpa using ConcreteCategory.congr_hom hhom (1 : Λ)
      obtain ⟨σ, hσ⟩ :=
        hsplit S.X₁ ⟨⟨r, pA, hpA⟩, hAfin⟩ SP (ShortComplex.ShortExact.mk hSP_exact) rfl rfl
      refine ⟨σ ≫ pullback.fst S.g g_j, ?_⟩
      have hσ' : σ ≫ pullback.snd S.g g_j = 𝟙 M := hσ
      rw [Category.assoc, pullback.condition, reassoc_of% hσ', Category.id_comp]
    choose u hu using hlift
    let uC : biproduct (fun _ : Fin s ↦ M) ⟶ S.X₂ := biproduct.desc u
    have huC : uC ≫ S.g = pC := by
      apply biproduct.hom_ext'; intro j; rw [← Category.assoc, biproduct.ι_desc, hu j]
    let pB : biproduct (fun _ : Fin (r + s) ↦ M) ⟶ S.X₂ :=
      biproduct.desc fun i ↦
        if h : i.val < r then biproduct.ι (fun _ : Fin r ↦ M) ⟨i.val, h⟩ ≫ pA ≫ S.f
        else biproduct.ι (fun _ : Fin s ↦ M) ⟨i.val - r, by omega⟩ ≫ uC
    refine ⟨r + s, pB, (ModuleCat.epi_iff_surjective pB).mpr fun y ↦ ?_⟩
    obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective pC).mp hpC (S.g.hom y)
    have hdiff : S.g.hom (y - uC.hom c) = 0 := by
      have huc : S.g.hom (uC.hom c) = pC.hom c := ConcreteCategory.congr_hom huC c
      rw [map_sub, huc, hc, sub_self]
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS.exact _ hdiff
    obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective pA).mp hpA a
    let e : biproduct (fun _ : Fin r ↦ M) ⟶ biproduct (fun _ : Fin (r + s) ↦ M) :=
      biproduct.desc fun i ↦ biproduct.ι (fun _ : Fin (r + s) ↦ M) ⟨i.val, by omega⟩
    let e' : biproduct (fun _ : Fin s ↦ M) ⟶ biproduct (fun _ : Fin (r + s) ↦ M) :=
      biproduct.desc fun j ↦ biproduct.ι (fun _ : Fin (r + s) ↦ M) ⟨r + j.val, by omega⟩
    have he : e ≫ pB = pA ≫ S.f := by apply biproduct.hom_ext'; intro i; simp [e, pB, i.isLt]
    have he' : e' ≫ pB = uC := by
      apply biproduct.hom_ext'; intro j
      have hnot : ¬ (r + j.val < r) := by omega
      simp [e', pB, hnot]
    refine ⟨e.hom b + e'.hom c, ?_⟩
    have h1 : pB.hom (e.hom b) = S.f.hom a := by
      simpa [hb] using ConcreteCategory.congr_hom he b
    have h2 : pB.hom (e'.hom c) = uC.hom c := ConcreteCategory.congr_hom he' c
    rw [map_add, h1, h2, ha, sub_add_cancel]
  · obtain ⟨r, pX, hpX⟩ := hX1
    obtain ⟨s, pY, hpY⟩ := hY1
    let pXY : biproduct (fun _ : Fin (r + s) ↦ M) ⟶ X ⊞ Y :=
      biproduct.desc fun i ↦
        if h : i.val < r then biproduct.ι (fun _ : Fin r ↦ M) ⟨i.val, h⟩ ≫ pX ≫ biprod.inl
        else biproduct.ι (fun _ : Fin s ↦ M) ⟨i.val - r, by omega⟩ ≫ pY ≫ biprod.inr
    refine ⟨r + s, pXY, ?_⟩
    let e : biproduct (fun _ : Fin r ↦ M) ⟶ biproduct (fun _ : Fin (r + s) ↦ M) :=
      biproduct.desc fun i ↦ biproduct.ι (fun _ : Fin (r + s) ↦ M) ⟨i.val, by omega⟩
    let e' : biproduct (fun _ : Fin s ↦ M) ⟶ biproduct (fun _ : Fin (r + s) ↦ M) :=
      biproduct.desc fun j ↦ biproduct.ι (fun _ : Fin (r + s) ↦ M) ⟨r + j.val, by omega⟩
    have he : e ≫ pXY = pX ≫ biprod.inl := by
      apply biproduct.hom_ext'; intro i; simp [e, pXY, i.isLt]
    have he' : e' ≫ pXY = pY ≫ biprod.inr := by
      apply biproduct.hom_ext'; intro j
      have hnot : ¬ (r + j.val < r) := by omega
      simp [e', pXY, hnot]
    rw [ModuleCat.epi_iff_surjective]
    intro z
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective pX).mp hpX ((biprod.fst : X ⊞ Y ⟶ X).hom z)
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective pY).mp hpY ((biprod.snd : X ⊞ Y ⟶ Y).hom z)
    refine ⟨e.hom x + e'.hom y, ?_⟩
    rw [map_add]
    have h1 : pXY.hom (e.hom x) =
        (biprod.inl : X ⟶ X ⊞ Y).hom ((biprod.fst : X ⊞ Y ⟶ X).hom z) := by
      simpa [hx] using ConcreteCategory.congr_hom he x
    have h2 : pXY.hom (e'.hom y) =
        (biprod.inr : Y ⟶ X ⊞ Y).hom ((biprod.snd : X ⊞ Y ⟶ Y).hom z) := by
      simpa [hy] using ConcreteCategory.congr_hom he' y
    have htot := ConcreteCategory.congr_hom (biprod.total (X := X) (Y := Y)) z
    rw [h1, h2]
    exact htot

/-- Every $\tau$-rigid finite-dimensional left `Λ`-module `M` generates a finite-dimensional
torsion class `Fac(M) = isFinitelyGeneratedByObj M ⊓ finDimProp k Λ`. -/
theorem isFinDimTorsionClass_fac_of_isTauRigid (M : ModuleCat.{u} Λ) [FiniteDimensional k M]
    (hM : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      IsTauRigid k M) :
    IsFinDimTorsionClass k Λ (ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) := by
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  exact isFinDimTorsionClass_fac_of_isExtOneSplit (k := k) M
    ((subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mp hM)

/-- Every finite-dimensional projective `Λ`-module is $\tau$-rigid (since its Auslander–Reiten
translate vanishes). -/
theorem isTauRigid_of_projective (P : ModuleCat.{u} Λ) [FiniteDimensional k P]
    [Module.Projective Λ P] :
    let : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
    IsTauRigid k P := by
  dsimp only
  let : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
  rw [isTauRigid_iff]
  have hE : ∀ 𝔪 : Ideal k, 𝔪.IsMaximal → Nontrivial (k ⧸ 𝔪 →ₗ[k] k) := fun 𝔪 h𝔪 ↦ by
    have hbot : 𝔪 = ⊥ := (Ideal.eq_bot_or_top 𝔪).resolve_right h𝔪.ne_top
    rw [hbot]
    exact ⟨⟨(Submodule.quotEquivOfEqBot ⊥ rfl).toLinearMap, 0, fun h ↦
      by simpa using LinearMap.congr_fun h (Submodule.Quotient.mk 1)⟩⟩
  have hzero : IsZero (arTranslate k k P) :=
    (isZero_arTranslate_iff (A := Λ) (E := k) hE P).mpr inferInstance
  exact ⟨fun f g ↦ hzero.eq_of_tgt f g⟩

end AuslanderSmaloTauRigid

section TauRigidWitnesses

/-- Positive `[Nontrivial]` witness: over `ℚ`, the regular module `ModuleCat.of ℚ ℚ` is
`τ`-rigid. -/
theorem isTauRigid_rat_self : IsTauRigid ℚ (ModuleCat.of ℚ ℚ) :=
  isTauRigid_of_projective (k := ℚ) (ModuleCat.of ℚ ℚ)

/-- Negative `[Nontrivial]` witness: over `DualNumber ℚ`, the simple module `ℚ` (via projection
to the first coordinate) is not `τ`-rigid because `0 → ℚ → DualNumber ℚ → ℚ → 0` does not split. -/
theorem not_isTauRigid_dualNumber_rat :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Algebra ℚ Λ) (_ : FiniteDimensional ℚ Λ)
      (M : ModuleCat.{0} Λ) (_ : Module.Finite Λ M), ¬ IsTauRigid ℚ M := by
  let Λ := DualNumber ℚ
  let : Module Λ ℚ :=
    { smul := fun r x ↦ r.fst * x, one_smul := fun x ↦ one_mul x,
      mul_smul := fun r s x ↦ by change (r.fst * s.fst) * x = r.fst * (s.fst * x); rw [mul_assoc],
      smul_zero := fun r ↦ mul_zero _, smul_add := fun r x y ↦ mul_add _ _ _,
      add_smul := fun r s x ↦ add_mul _ _ _, zero_smul := fun x ↦ zero_mul _ }
  let M : ModuleCat.{0} Λ := ModuleCat.of Λ ℚ
  have hΛfin : FiniteDimensional ℚ Λ := FiniteDimensional.of_injective
    ({ toFun := fun x : Λ ↦ (x.fst, x.snd), map_add' := fun _ _ ↦ rfl,
       map_smul' := fun _ _ ↦ rfl } : Λ →ₗ[ℚ] ℚ × ℚ)
    fun a b h ↦ by ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
  have hMfin : FiniteDimensional ℚ M :=
    Module.Finite.equiv (LinearEquiv.refl ℚ ℚ)
  have hMmod : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite ℚ Λ M
  refine ⟨Λ, inferInstance, inferInstance, hΛfin, M, hMmod, fun htau ↦ ?_⟩
  have hsplit := (@subsingleton_hom_arTranslate_iff_isExtOneSplit_fac ℚ Λ _ _ _ hΛfin M M
    hMfin hMfin).mp (by rwa [← isTauRigid_iff]) M
    ⟨ObjectProperty.isFinitelyGeneratedByObj_self M, (@finDimProp_iff ℚ Λ _ _ _ M).mpr hMfin⟩
  let f : M ⟶ ModuleCat.of Λ Λ := ModuleCat.ofHom
    { toFun := fun x ↦ TrivSqZeroExt.inr x,
      map_add' := fun a b ↦ TrivSqZeroExt.inr_add (R := ℚ) a b,
      map_smul' := fun r x ↦ by
        change TrivSqZeroExt.inr (r.fst * x) = r * TrivSqZeroExt.inr x
        ext <;> [change (0 : ℚ) = r.fst * 0; change r.fst * x = r.fst * x + r.snd * 0] <;> ring }
  let g : ModuleCat.of Λ Λ ⟶ M := ModuleCat.ofHom
    { toFun := fun r ↦ r.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfg : f ≫ g = 0 := by apply ModuleCat.hom_ext; ext x; rfl
  have hS : (ShortComplex.mk f g hfg).ShortExact := ShortComplex.ShortExact.mk' (by
    rw [ShortComplex.moduleCat_exact_iff]; intro x hx
    exact ⟨x.snd, by ext <;> simp [f, show x.fst = 0 from hx]⟩)
    ((ModuleCat.mono_iff_injective f).mpr fun a b h ↦ congrArg TrivSqZeroExt.snd h)
    ((ModuleCat.epi_iff_surjective g).mpr fun x ↦ ⟨TrivSqZeroExt.inl x, rfl⟩)
  obtain ⟨s, hs⟩ := hsplit _ hS rfl rfl
  have hs1 : (s.hom 1).fst = 1 := ConcreteCategory.congr_hom hs 1
  have heps : (DualNumber.eps : Λ) • s.hom 1 = 0 := by
    have h1 := s.hom.map_smul (DualNumber.eps : Λ) (1 : M)
    have h0 : (DualNumber.eps : Λ) • (1 : M) = 0 := zero_mul 1
    rw [h0, map_zero] at h1; exact h1.symm
  have h2 : ((DualNumber.eps : Λ) • s.hom 1).snd = 0 := congrArg TrivSqZeroExt.snd heps
  change (0 : ℚ) * (s.hom 1).snd + 1 * (s.hom 1).fst = 0 at h2
  rw [hs1, zero_mul, one_mul, zero_add] at h2
  exact one_ne_zero h2

end TauRigidWitnesses
end PaperLib.ModuleCat
