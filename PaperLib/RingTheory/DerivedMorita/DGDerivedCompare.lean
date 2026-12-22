module

public import PaperLib.RingTheory.DerivedMorita.DerivedCompact
public import PaperLib.RingTheory.DerivedMorita.DGHomotopyLift
public import PaperLib.RingTheory.DerivedMorita.HomotopySplitting
public import PaperLib.RingTheory.DerivedMorita.KProjectiveDG
public import Mathlib.Algebra.Category.ModuleCat.Products
public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.Algebra.Homology.ModuleCat.QuasiIso
public import TauCeti.Algebra.Module.GradedModule.GradedObject
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure
public import TauCeti.RingTheory.GradedAlgebra.Trivial

import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-!
# Comparison Between Right DG Modules Over `Cᵐᵒᵖ` and `D(Mod-C)`

This module constructs the triangulated comparison between right DG modules over an ordinary ring
`Cᵐᵒᵖ` (concentrated in degree `0` with zero differential) and the unbounded derived category
`DerivedCategory (ModuleCat.{u} C)`, proving localizing generation of `D(Mod-C)` by `C[0]`.

## Main declarations

* `TauCeti.DGDerivedCompare.trivialOpDGAlgebra`: `Cᵐᵒᵖ` viewed as a DG `R₀`-algebra in degree `0`.
* `TauCeti.DGDerivedCompare.toCochainFunctor`, `TauCeti.DGDerivedCompare.toHomotopyFunctor`,
  `TauCeti.DGDerivedCompare.toDerivedFunctor`: exact `R₀`-linear triangulated coproduct-preserving
  comparison functors from right DG `Cᵐᵒᵖ`-modules to `Ch(Mod-C)`, `K(Mod-C)`, and `D(Mod-C)`.
* `TauCeti.DGDerivedCompare.isIso_toDerivedFunctor_map_of_isQuasiIsoClosed`: closed
  quasi-isomorphisms become isomorphisms in `D(Mod-C)`.
* `TauCeti.DGDerivedCompare.eq_top_of_localizing_derived`: every `Type u`-coproduct-closed
  isomorphism-closed triangulated subcategory of `D(Mod-C)` containing `C[0]` is `⊤`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated MulOpposite ZeroObject
open scoped DirectSum ModuleCat.Algebra

namespace TauCeti.DGDerivedCompare

universe u w

/-! ### Comparison Functors to `Ch(Mod-C)`, `K(Mod-C)`, and `D(Mod-C)` -/

section Comparison

attribute [local implicit_reducible] ForgetEnrichment dgClosedToHomotopy
  DGHomotopyCategory.of DGHomotopyCategory.underlying

/-- `Cᵐᵒᵖ` viewed as a differential graded `R₀`-algebra concentrated in degree `0` with zero
differential. -/
theorem trivialOpDGAlgebra (R₀ C : Type u) [CommRing R₀] [Ring C] [Algebra R₀ C] :
    IsDGAlgebra (trivialGrading R₀ Cᵐᵒᵖ) (0 : Cᵐᵒᵖ →ₗ[R₀] Cᵐᵒᵖ) :=
  isDGAlgebra_zero (trivialGrading R₀ Cᵐᵒᵖ)

/-- Type synonym equipping a right `Cᵐᵒᵖ`-module `M` (i.e. a `(Cᵐᵒᵖ)ᵐᵒᵖ`-module) with the
corresponding left `C`-module structure `c • x = op (op c) • x`, avoiding scalar diamonds. -/
@[ext]
structure ToLeftMod (C M : Type u) where
  /-- Underlying element of `M`. -/
  val : M

/-- Type synonym equipping a left `C`-module `M` with `R₀`- and `(Cᵐᵒᵖ)ᵐᵒᵖ`-module structures
without scalar diamonds. -/
@[ext]
structure AsOpRight (R₀ C M : Type u) where
  /-- Underlying element of `M`. -/
  val : M

section Wrappers

instance {C M : Type u} [AddCommGroup M] : AddCommGroup (ToLeftMod C M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  nsmul_zero x := ToLeftMod.ext (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := ToLeftMod.ext (AddMonoid.nsmul_succ n x.val)
  zsmul_zero' x := ToLeftMod.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := ToLeftMod.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ToLeftMod.ext (SubNegMonoid.zsmul_neg' n x.val)
  add_assoc a b c := ToLeftMod.ext (add_assoc a.val b.val c.val)
  zero_add a := ToLeftMod.ext (zero_add a.val)
  add_zero a := ToLeftMod.ext (add_zero a.val)
  neg_add_cancel a := ToLeftMod.ext (neg_add_cancel a.val)
  add_comm a b := ToLeftMod.ext (add_comm a.val b.val)

@[simp]
theorem toLeftMod_add_val {C M : Type u} [AddCommGroup M] (x y : ToLeftMod C M) :
    (x + y).val = x.val + y.val := rfl

@[simp]
theorem toLeftMod_zero_val {C M : Type u} [AddCommGroup M] :
    (0 : ToLeftMod C M).val = 0 := rfl

@[simp]
theorem toLeftMod_neg_val {C M : Type u} [AddCommGroup M] (x : ToLeftMod C M) :
    (-x).val = -x.val := rfl

instance {C M : Type u} [Ring C] [AddCommGroup M] [Module (Cᵐᵒᵖ)ᵐᵒᵖ M] :
    Module C (ToLeftMod C M) where
  smul c x := ⟨(op (op c) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val⟩
  one_smul x := ToLeftMod.ext (by
    change (op (op (1 : C)) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val = x.val
    rw [MulOpposite.op_one, MulOpposite.op_one, one_smul])
  mul_smul c₁ c₂ x := ToLeftMod.ext (by
    change (op (op (c₁ * c₂)) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val =
      (op (op c₁) : (Cᵐᵒᵖ)ᵐᵒᵖ) • ((op (op c₂) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val)
    rw [MulOpposite.op_mul, MulOpposite.op_mul, mul_smul])
  smul_zero c := ToLeftMod.ext (smul_zero _)
  smul_add c x y := ToLeftMod.ext (smul_add _ x.val y.val)
  add_smul c₁ c₂ x := ToLeftMod.ext (by
    change (op (op (c₁ + c₂)) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val =
      (op (op c₁) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val + (op (op c₂) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val
    rw [MulOpposite.op_add, MulOpposite.op_add, add_smul])
  zero_smul x := ToLeftMod.ext (by
    change (op (op (0 : C)) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val = 0
    rw [MulOpposite.op_zero, MulOpposite.op_zero, zero_smul])

@[simp]
theorem toLeftMod_smul_val {C M : Type u} [Ring C] [AddCommGroup M] [Module (Cᵐᵒᵖ)ᵐᵒᵖ M]
    (c : C) (x : ToLeftMod C M) : (c • x).val = (op (op c) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val := rfl

theorem toLeftMod_algebraMap_smul_val {R₀ C M : Type u} [CommRing R₀] [Ring C] [Algebra R₀ C]
    [AddCommGroup M] [Module R₀ M] [Module (Cᵐᵒᵖ)ᵐᵒᵖ M] [IsScalarTower R₀ (Cᵐᵒᵖ)ᵐᵒᵖ M]
    (r : R₀) (x : ToLeftMod C M) : (algebraMap R₀ C r • x).val = r • x.val := by
  change (op (op (algebraMap R₀ C r)) : (Cᵐᵒᵖ)ᵐᵒᵖ) • x.val = r • x.val
  have h : (op (op (algebraMap R₀ C r)) : (Cᵐᵒᵖ)ᵐᵒᵖ) = algebraMap R₀ (Cᵐᵒᵖ)ᵐᵒᵖ r := rfl
  rw [h, algebraMap_smul]

instance {R₀ C M : Type u} [AddCommGroup M] : AddCommGroup (AsOpRight R₀ C M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  nsmul_zero x := AsOpRight.ext (AddMonoid.nsmul_zero x.val)
  nsmul_succ n x := AsOpRight.ext (AddMonoid.nsmul_succ n x.val)
  zsmul_zero' x := AsOpRight.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := AsOpRight.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := AsOpRight.ext (SubNegMonoid.zsmul_neg' n x.val)
  add_assoc a b c := AsOpRight.ext (add_assoc a.val b.val c.val)
  zero_add a := AsOpRight.ext (zero_add a.val)
  add_zero a := AsOpRight.ext (add_zero a.val)
  neg_add_cancel a := AsOpRight.ext (neg_add_cancel a.val)
  add_comm a b := AsOpRight.ext (add_comm a.val b.val)

instance {R₀ C M : Type u} [CommRing R₀] [Ring C] [Algebra R₀ C] [AddCommGroup M] [Module C M] :
    Module R₀ (AsOpRight R₀ C M) where
  smul r x := ⟨algebraMap R₀ C r • x.val⟩
  one_smul x := AsOpRight.ext (by
    change algebraMap R₀ C 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul r₁ r₂ x := AsOpRight.ext (by
    change algebraMap R₀ C (r₁ * r₂) • x.val = algebraMap R₀ C r₁ • (algebraMap R₀ C r₂ • x.val)
    rw [map_mul, mul_smul])
  smul_zero r := AsOpRight.ext (smul_zero _)
  smul_add r x y := AsOpRight.ext (smul_add _ x.val y.val)
  add_smul r₁ r₂ x := AsOpRight.ext (by
    change algebraMap R₀ C (r₁ + r₂) • x.val =
      algebraMap R₀ C r₁ • x.val + algebraMap R₀ C r₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := AsOpRight.ext (by
    change algebraMap R₀ C 0 • x.val = 0; rw [map_zero, zero_smul])

instance {R₀ C M : Type u} [Ring C] [AddCommGroup M] [Module C M] :
    Module (Cᵐᵒᵖ)ᵐᵒᵖ (AsOpRight R₀ C M) where
  smul a x := ⟨unop (unop a) • x.val⟩
  one_smul x := AsOpRight.ext (by
    change unop (unop (1 : (Cᵐᵒᵖ)ᵐᵒᵖ)) • x.val = x.val
    rw [MulOpposite.unop_one, MulOpposite.unop_one, one_smul])
  mul_smul a₁ a₂ x := AsOpRight.ext (by
    change unop (unop (a₁ * a₂)) • x.val = unop (unop a₁) • (unop (unop a₂) • x.val)
    rw [MulOpposite.unop_mul, MulOpposite.unop_mul, mul_smul])
  smul_zero a := AsOpRight.ext (smul_zero _)
  smul_add a x y := AsOpRight.ext (smul_add _ x.val y.val)
  add_smul a₁ a₂ x := AsOpRight.ext (by
    change unop (unop (a₁ + a₂)) • x.val = unop (unop a₁) • x.val + unop (unop a₂) • x.val
    rw [MulOpposite.unop_add, MulOpposite.unop_add, add_smul])
  zero_smul x := AsOpRight.ext (by
    change unop (unop (0 : (Cᵐᵒᵖ)ᵐᵒᵖ)) • x.val = 0
    rw [MulOpposite.unop_zero, MulOpposite.unop_zero, zero_smul])

instance {R₀ C M : Type u} [CommRing R₀] [Ring C] [Algebra R₀ C] [AddCommGroup M] [Module C M] :
    IsScalarTower R₀ (Cᵐᵒᵖ)ᵐᵒᵖ (AsOpRight R₀ C M) where
  smul_assoc r a x := AsOpRight.ext (by
    change unop (unop (r • a)) • x.val = algebraMap R₀ C r • (unop (unop a) • x.val)
    rw [MulOpposite.unop_smul, MulOpposite.unop_smul, Algebra.smul_def, mul_smul])

end Wrappers

/-- Shorthand for curved DG right modules of curvature zero over `trivialOpDGAlgebra R₀ C`. -/
abbrev TrivialCurvedMod (R₀ C : Type u) [CommRing R₀] [Ring C] [Algebra R₀ C] :=
  CurvedDGRightModuleCat.{u, u, u} (trivialOpDGAlgebra R₀ C).isCurvedDGAlgebra_zero

/-- Shorthand for the closed category of right DG modules over `trivialOpDGAlgebra R₀ C`. -/
abbrev TrivialClosedCat (R₀ C : Type u) [CommRing R₀] [Ring C] [Algebra R₀ C] :=
  ForgetEnrichment (CochainComplex (ModuleCat.{u} R₀) ℤ) (TrivialCurvedMod R₀ C)

variable {R₀ C : Type u} [CommRing R₀] [Ring C] [Algebra R₀ C]

/-- The degree-`p` piece of a right DG `Cᵐᵒᵖ`-module viewed as a `C`-submodule of
`ToLeftMod C M`. -/
def leftPiece (M : TrivialCurvedMod R₀ C) (p : ℤ) : Submodule C (ToLeftMod C M) where
  carrier := {x | x.val ∈ M.grading p}
  add_mem' ha hb := (M.grading p).add_mem ha hb
  zero_mem' := (M.grading p).zero_mem
  smul_mem' c x hx := by
    have hc : (op (op c) : (Cᵐᵒᵖ)ᵐᵒᵖ) ∈
        (InternalGrading.ofDecomposition (trivialGrading R₀ Cᵐᵒᵖ)).opposite.piece 0 := by
      rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece]
      exact (mem_trivialGrading_iff R₀ Cᵐᵒᵖ).mpr (Or.inl rfl)
    change (c • x).val ∈ M.grading p
    rw [toLeftMod_smul_val]
    simpa only [vadd_eq_add, zero_add] using
      SetLike.GradedSMul.smul_mem (B := M.grading) hc hx

@[simp]
theorem mem_leftPiece_iff (M : TrivialCurvedMod R₀ C) (p : ℤ) (x : ToLeftMod C M) :
    x ∈ leftPiece M p ↔ x.val ∈ M.grading p := Iff.rfl

/-- The differential of a right DG `Cᵐᵒᵖ`-module is `C`-linear (since `d_{Cᵐᵒᵖ} = 0`). -/
def leftDiff (M : TrivialCurvedMod R₀ C) : ToLeftMod C M →ₗ[C] ToLeftMod C M where
  toFun x := ⟨M.differential x.val⟩
  map_add' x y := ToLeftMod.ext (map_add M.differential x.val y.val)
  map_smul' c x := ToLeftMod.ext (by
    dsimp only [RingHom.id_apply]
    change M.differential (op (op c) • x.val) = op (op c) • M.differential x.val
    induction x.val using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp
    | homogeneous y =>
      have h := M.isCurvedDGRightModule.leibniz y.property (op c)
      simpa only [LinearMap.zero_apply, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] using h
    | add y₁ y₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂])

@[simp]
theorem leftDiff_apply_val (M : TrivialCurvedMod R₀ C) (x : ToLeftMod C M) :
    (leftDiff M x).val = M.differential x.val := rfl

/-- `leftDiff M` is homogeneous of degree `1` on `leftPiece M`. -/
theorem leftDiff_isHomogeneous (M : TrivialCurvedMod R₀ C) :
    LinearMap.IsHomogeneous (leftDiff M) (leftPiece M) (leftPiece M) 1 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦
    M.isCurvedDGRightModule.isHomogeneous.map_mem hx

/-- `leftDiff M` squares to zero on each degree piece. -/
theorem leftDiff_sq (M : TrivialCurvedMod R₀ C) (p : ℤ) (x : leftPiece M p) :
    leftDiff M (leftDiff M x) = 0 :=
  ToLeftMod.ext (by
    change M.differential (M.differential x.val.val) = 0
    have h := M.isCurvedDGRightModule.sq_eq x.val.val
    simpa only [MulOpposite.op_zero, zero_smul] using h)

/-- The `C`-module cochain complex associated to a right DG `Cᵐᵒᵖ`-module. -/
abbrev toCochainObj (M : TrivialCurvedMod R₀ C) : CochainComplex (ModuleCat.{u} C) ℤ :=
  TauCeti.gradedCochainComplex (leftPiece M) (leftDiff M)
    (leftDiff_isHomogeneous M) (leftDiff_sq M)

/-- The degree-`p` term of `toCochainObj M` identified with `leftPiece M p`. -/
noncomputable abbrev toCochainXEquiv (M : TrivialCurvedMod R₀ C) (p : ℤ) :
    (toCochainObj M).X p ≃ₗ[C] leftPiece M p :=
  TauCeti.gradedCochainComplexXEquiv p

/-- Extract the underlying element in `M` of an element of `(toCochainObj M).X p`. -/
noncomputable def toCochainVal {M : TrivialCurvedMod R₀ C} {p : ℤ}
    (x : (toCochainObj M).X p) : M :=
  (toCochainXEquiv M p x).val.val

theorem toCochainVal_mem {M : TrivialCurvedMod R₀ C} {p : ℤ}
    (x : (toCochainObj M).X p) : toCochainVal x ∈ M.grading p :=
  (toCochainXEquiv M p x).property

theorem toCochainX_ext {M : TrivialCurvedMod R₀ C} {p : ℤ}
    {x y : (toCochainObj M).X p} (h : toCochainVal x = toCochainVal y) : x = y :=
  (toCochainXEquiv M p).injective (Subtype.ext (ToLeftMod.ext h))

/-- Construct an element of `(toCochainObj M).X p` from an element of `M.grading p`. -/
noncomputable def toCochainMk {M : TrivialCurvedMod R₀ C} {p : ℤ} (m : M) (hm : m ∈ M.grading p) :
    (toCochainObj M).X p :=
  (toCochainXEquiv M p).symm ⟨⟨m⟩, hm⟩

@[simp]
theorem toCochainVal_mk {M : TrivialCurvedMod R₀ C} {p : ℤ} (m : M) (hm : m ∈ M.grading p) :
    toCochainVal (toCochainMk m hm) = m := by
  simp [toCochainVal, toCochainMk]

@[simp]
theorem toCochainVal_zero {M : TrivialCurvedMod R₀ C} {p : ℤ} :
    toCochainVal (0 : (toCochainObj M).X p) = 0 := by
  simp [toCochainVal]

@[simp]
theorem toCochainVal_add {M : TrivialCurvedMod R₀ C} {p : ℤ}
    (x y : (toCochainObj M).X p) :
    toCochainVal (x + y) = toCochainVal x + toCochainVal y := by
  simp [toCochainVal]

@[simp]
theorem toCochainVal_neg {M : TrivialCurvedMod R₀ C} {p : ℤ} (x : (toCochainObj M).X p) :
    toCochainVal (-x) = -toCochainVal x := by
  simp [toCochainVal]

@[simp]
theorem toCochainVal_smul {M : TrivialCurvedMod R₀ C} {p : ℤ} (c : C)
    (x : (toCochainObj M).X p) :
    toCochainVal (c • x) = (op (op c) : (Cᵐᵒᵖ)ᵐᵒᵖ) • toCochainVal x := by
  simp [toCochainVal]

theorem toCochainVal_d {M : TrivialCurvedMod R₀ C} {p q : ℤ} (hpq : p + 1 = q)
    (x : (toCochainObj M).X p) :
    toCochainVal (((toCochainObj M).d p q).hom x) = M.differential (toCochainVal x) :=
  congrArg ToLeftMod.val (TauCeti.gradedCochainComplexXEquiv_d_of_add_one_eq hpq x)

/-- Lift a `(Cᵐᵒᵖ)ᵐᵒᵖ`-linear map `g : M →ₗ[(Cᵐᵒᵖ)ᵐᵒᵖ] N` to a `C`-linear map
`ToLeftMod C M →ₗ[C] ToLeftMod C N`. -/
def toLeftModLinearMap {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module (Cᵐᵒᵖ)ᵐᵒᵖ M] [Module (Cᵐᵒᵖ)ᵐᵒᵖ N] (g : M →ₗ[(Cᵐᵒᵖ)ᵐᵒᵖ] N) :
    ToLeftMod C M →ₗ[C] ToLeftMod C N where
  toFun x := ⟨g x.val⟩
  map_add' x y := ToLeftMod.ext (map_add g x.val y.val)
  map_smul' c x := ToLeftMod.ext (map_smul g (op (op c)) x.val)

@[simp]
theorem toLeftModLinearMap_apply_val {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module (Cᵐᵒᵖ)ᵐᵒᵖ M] [Module (Cᵐᵒᵖ)ᵐᵒᵖ N] (g : M →ₗ[(Cᵐᵒᵖ)ᵐᵒᵖ] N) (x : ToLeftMod C M) :
    (toLeftModLinearMap g x).val = g x.val := rfl

/-- The cochain map induced by a closed morphism of right DG `Cᵐᵒᵖ`-modules. -/
noncomputable abbrev toCochainMap {M N : TrivialCurvedMod R₀ C}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N) :
    toCochainObj M ⟶ toCochainObj N :=
  TauCeti.gradedCochainComplexHom (toLeftModLinearMap (CurvedDGRightModuleCat.closedHom f))
    (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      simpa only [add_zero, mem_leftPiece_iff, toLeftModLinearMap_apply_val] using
        CurvedDGRightModuleCat.closedHom_mem f hx)
    (fun _ x ↦ ToLeftMod.ext (CurvedDGRightModuleCat.differential_closedHom f x.val.val))

@[simp]
theorem toCochainVal_toCochainMap {M N : TrivialCurvedMod R₀ C}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N)
    (p : ℤ) (x : (toCochainObj M).X p) :
    toCochainVal (((toCochainMap f).f p).hom x) =
      CurvedDGRightModuleCat.closedHom f (toCochainVal x) :=
  congrArg ToLeftMod.val
    (TauCeti.gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ p x)

variable (R₀ C) in
/-- Comparison functor from closed right DG `Cᵐᵒᵖ`-modules to `CochainComplex (ModuleCat C) ℤ`. -/
@[implicit_reducible]
noncomputable def toCochainFunctor :
    TrivialClosedCat R₀ C ⥤ CochainComplex (ModuleCat.{u} C) ℤ where
  obj X := toCochainObj (ForgetEnrichment.to _ X)
  map f := toCochainMap f
  map_id X := TauCeti.gradedCochainComplex_hom_ext fun p x ↦ ToLeftMod.ext (by
    change toCochainVal (((toCochainMap (𝟙 X)).f p).hom x) = toCochainVal x
    rw [toCochainVal_toCochainMap]
    change CurvedDGRightModuleCat.closedHom
        (𝟙 (ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ)
          (ForgetEnrichment.to _ X))) (toCochainVal x) = toCochainVal x
    rw [CurvedDGRightModuleCat.closedHom_id]
    rfl)
  map_comp f g := TauCeti.gradedCochainComplex_hom_ext fun p x ↦ ToLeftMod.ext (by
    change toCochainVal (((toCochainMap (f ≫ g)).f p).hom x) =
      toCochainVal (((toCochainMap g).f p).hom (((toCochainMap f).f p).hom x))
    rw [toCochainVal_toCochainMap, toCochainVal_toCochainMap, toCochainVal_toCochainMap,
      CurvedDGRightModuleCat.closedHom_comp]
    rfl)

instance : (toCochainFunctor R₀ C).Additive where
  map_add {X Y} f g := TauCeti.gradedCochainComplex_hom_ext fun p x ↦ ToLeftMod.ext (by
    change toCochainVal (((toCochainMap (f + g)).f p).hom x) =
      toCochainVal (((toCochainMap f).f p).hom x + ((toCochainMap g).f p).hom x)
    rw [toCochainVal_add, toCochainVal_toCochainMap, toCochainVal_toCochainMap,
      toCochainVal_toCochainMap, CurvedDGRightModuleCat.closedHom_add]
    rfl)

instance : (toCochainFunctor R₀ C).Linear R₀ where
  map_smul {X Y} f r := TauCeti.gradedCochainComplex_hom_ext fun p x ↦ ToLeftMod.ext (by
    change toCochainVal (((toCochainMap (r • f)).f p).hom x) =
      toCochainVal (algebraMap R₀ C r • ((toCochainMap f).f p).hom x)
    rw [toCochainVal_smul, toCochainVal_toCochainMap, toCochainVal_toCochainMap,
      CurvedDGRightModuleCat.closedHom_smul, LinearMap.smul_apply]
    have h : (op (op (algebraMap R₀ C r)) : (Cᵐᵒᵖ)ᵐᵒᵖ) = algebraMap R₀ (Cᵐᵒᵖ)ᵐᵒᵖ r := rfl
    rw [h, algebraMap_smul])

/-- Componentwise shift isomorphism `toCochainObj (M.shift n) ≅ (toCochainObj M)⟦n⟧`. -/
noncomputable def toCochainShiftIso (n : ℤ) (M : TrivialCurvedMod R₀ C) :
    toCochainObj (M.shift n) ≅ (toCochainObj M)⟦n⟧ :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦
      (toCochainXEquiv (M.shift n) p).toModuleIso ≪≫
        ({ toFun := fun x ↦ ⟨⟨x.val.val⟩, by simpa only [mem_leftPiece_iff,
              CurvedDGRightModuleCat.shift_grading] using x.property⟩
           invFun := fun x ↦ ⟨⟨x.val.val⟩, by simpa only [mem_leftPiece_iff,
              CurvedDGRightModuleCat.shift_grading] using x.property⟩
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } :
          leftPiece (M.shift n) p ≃ₗ[C] leftPiece M (p + n)).toModuleIso ≪≫
        (toCochainXEquiv M (p + n)).toModuleIso.symm)
    (fun p q hpq ↦ by
      obtain rfl : p + 1 = q := hpq
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply toCochainX_ext
      have hL : toCochainVal (((toCochainXEquiv (M.shift n) (p + 1)).toModuleIso ≪≫
          ({ toFun := fun y ↦ ⟨⟨y.val.val⟩, by simpa only [mem_leftPiece_iff,
                CurvedDGRightModuleCat.shift_grading] using y.property⟩
             invFun := fun y ↦ ⟨⟨y.val.val⟩, by simpa only [mem_leftPiece_iff,
                CurvedDGRightModuleCat.shift_grading] using y.property⟩
             left_inv := fun _ ↦ rfl
             right_inv := fun _ ↦ rfl
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } :
            leftPiece (M.shift n) (p + 1) ≃ₗ[C] leftPiece M (p + 1 + n)).toModuleIso ≪≫
          (toCochainXEquiv M (p + 1 + n)).toModuleIso.symm).hom.hom
            (((toCochainObj (M.shift n)).d p (p + 1)).hom x)) =
          (M.shift n).differential (toCochainVal x) := by
        let y : (toCochainObj (M.shift n)).X (p + 1) :=
          ((toCochainObj (M.shift n)).d p (p + 1)).hom x
        have hy : (toCochainVal (M := M.shift n) y : M) ∈ M.grading (p + 1 + n) := by
          simpa only [CurvedDGRightModuleCat.shift_grading] using toCochainVal_mem y
        change toCochainVal (toCochainMk (M := M) (p := p + 1 + n)
          (toCochainVal (M := M.shift n) y) hy) = _
        rw [toCochainVal_mk]
        exact toCochainVal_d (M := M.shift n) rfl x
      have hR : toCochainVal ((((toCochainObj M)⟦n⟧).d p (p + 1)).hom
          ((((toCochainXEquiv (M.shift n) p).toModuleIso ≪≫
            ({ toFun := fun y ↦ ⟨⟨y.val.val⟩, by simpa only [mem_leftPiece_iff,
                  CurvedDGRightModuleCat.shift_grading] using y.property⟩
               invFun := fun y ↦ ⟨⟨y.val.val⟩, by simpa only [mem_leftPiece_iff,
                  CurvedDGRightModuleCat.shift_grading] using y.property⟩
               left_inv := fun _ ↦ rfl
               right_inv := fun _ ↦ rfl
               map_add' := fun _ _ ↦ rfl
               map_smul' := fun _ _ ↦ rfl } :
              leftPiece (M.shift n) p ≃ₗ[C] leftPiece M (p + n)).toModuleIso ≪≫
            (toCochainXEquiv M (p + n)).toModuleIso.symm).hom.hom x))) =
          n.negOnePow • M.differential (toCochainVal (M := M.shift n) x) := by
        let m : M := toCochainVal (M := M.shift n) x
        have hm : m ∈ M.grading (p + n) := by
          simpa only [CurvedDGRightModuleCat.shift_grading] using toCochainVal_mem x
        change toCochainVal ((n.negOnePow • (toCochainObj M).d (p + n) (p + 1 + n)).hom
          (toCochainMk (M := M) (p := p + n) m hm)) = _
        rw [ModuleCat.hom_smul, LinearMap.smul_apply, Units.smul_def, Units.smul_def]
        have hzsmul : ∀ (k : ℤ) (v : (toCochainObj M).X (p + 1 + n)),
            toCochainVal (k • v) = k • toCochainVal v := fun k v ↦ by
          change ((toCochainXEquiv M (p + 1 + n) (k • v)).val : ToLeftMod C M).val = _
          rw [map_zsmul]; rfl
        rw [hzsmul, toCochainVal_d (by omega), toCochainVal_mk]
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hL, hR] using
        (CurvedDGRightModuleCat.shift_differential_apply M n
          (toCochainVal (M := M.shift n) x)).symm)

/-- Action of `toCochainShiftIso` on underlying elements. -/
theorem toCochainVal_toCochainShiftIso_hom (n : ℤ) (M : TrivialCurvedMod R₀ C) (p : ℤ)
    (x : (toCochainObj (M.shift n)).X p) :
    toCochainVal (((toCochainShiftIso n M).hom.f p).hom x) = toCochainVal x := by
  simp [toCochainShiftIso, toCochainVal]

/-- Naturality of `toCochainShiftIso` with respect to closed morphisms. -/
theorem toCochainShiftIso_naturality (n : ℤ) {M N : TrivialCurvedMod R₀ C}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N) :
    let g : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) (M.shift n) ⟶
        ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) (N.shift n) :=
      (CurvedDGRightModuleCat.closedShiftFunctor n).map f
    toCochainMap g ≫ (toCochainShiftIso n N).hom =
      (toCochainShiftIso n M).hom ≫ (toCochainMap f)⟦n⟧' := by
  intro g
  ext p x
  apply toCochainX_ext
  change toCochainVal (((toCochainShiftIso n N).hom.f p).hom (((toCochainMap g).f p).hom x)) =
    toCochainVal (((toCochainMap f).f (p + n)).hom (((toCochainShiftIso n M).hom.f p).hom x))
  rw [toCochainVal_toCochainShiftIso_hom, toCochainVal_toCochainMap, toCochainVal_toCochainMap,
    toCochainVal_toCochainShiftIso_hom]
  exact LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_closedShiftFunctor_map n f)
    (toCochainVal x)

/-- Natural shift commutation isomorphism for `toCochainFunctor R₀ C`. -/
noncomputable def toCochainFunctorCommShiftIso (n : ℤ) :
    shiftFunctor (TrivialClosedCat R₀ C) n ⋙ toCochainFunctor R₀ C ≅
      toCochainFunctor R₀ C ⋙ shiftFunctor (CochainComplex (ModuleCat.{u} C) ℤ) n :=
  NatIso.ofComponents (fun X ↦ toCochainShiftIso n (ForgetEnrichment.to _ X)) fun {X Y} f ↦
    toCochainShiftIso_naturality n (M := ForgetEnrichment.to _ X) (N := ForgetEnrichment.to _ Y) f

private theorem toCochainVal_XIsoOfEq_hom {M : TrivialCurvedMod R₀ C} {p q : ℤ} (h : p = q)
    (x : (toCochainObj M).X p) :
    toCochainVal (((toCochainObj M).XIsoOfEq h).hom.hom x) = toCochainVal x := by
  subst h; simp

private theorem toCochainShiftIso_zero (M : TrivialCurvedMod R₀ C) :
    (toCochainShiftIso 0 M).hom =
      toCochainMap (CurvedDGRightModuleCat.closedShiftZeroIso M).hom ≫
        ((shiftFunctorZero (CochainComplex (ModuleCat.{u} C) ℤ) ℤ).inv.app (toCochainObj M)) := by
  ext p x
  apply toCochainX_ext
  have hZ : ((shiftFunctorZero (CochainComplex (ModuleCat.{u} C) ℤ) ℤ).inv.app
      (toCochainObj M)).f p =
      ((toCochainObj M).XIsoOfEq (add_zero p).symm).hom := rfl
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    toCochainVal_toCochainShiftIso_hom, hZ, toCochainVal_XIsoOfEq_hom, toCochainVal_toCochainMap]
  exact (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_closedShiftZeroIso_hom M)
    (toCochainVal x)).symm

private theorem toCochainShiftIso_add (M : TrivialCurvedMod R₀ C) (a b : ℤ) :
    (toCochainShiftIso (a + b) M).hom =
      toCochainMap (CurvedDGRightModuleCat.closedShiftAddIso M a b).hom ≫
        (toCochainShiftIso b (M.shift a)).hom ≫
        ((toCochainShiftIso a M).hom)⟦b⟧' ≫
        ((shiftFunctorAdd (CochainComplex (ModuleCat.{u} C) ℤ) a b).inv.app
          (toCochainObj M)) := by
  ext p x
  apply toCochainX_ext
  have hA : ((shiftFunctorAdd (CochainComplex (ModuleCat.{u} C) ℤ) a b).inv.app
      (toCochainObj M)).f p =
      ((toCochainObj M).XIsoOfEq
        (show p + (a + b) = p + b + a by rw [add_comm a, add_assoc]).symm).hom := rfl
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  change toCochainVal (((toCochainShiftIso (a + b) M).hom.f p).hom x) =
    toCochainVal ((((shiftFunctorAdd (CochainComplex (ModuleCat.{u} C) ℤ)
      a b).inv.app (toCochainObj M)).f p).hom
      (((toCochainShiftIso a M).hom.f (p + b)).hom
        (((toCochainShiftIso b (M.shift a)).hom.f p).hom
          (((toCochainMap (CurvedDGRightModuleCat.closedShiftAddIso M a b).hom).f p).hom x))))
  rw [toCochainVal_toCochainShiftIso_hom, hA, toCochainVal_XIsoOfEq_hom,
    toCochainVal_toCochainShiftIso_hom, toCochainVal_toCochainShiftIso_hom,
    toCochainVal_toCochainMap]
  exact (LinearMap.congr_fun (CurvedDGRightModuleCat.closedHom_closedShiftAddIso_hom M a b)
    (toCochainVal x)).symm

noncomputable instance : (toCochainFunctor R₀ C).CommShift ℤ where
  commShiftIso := toCochainFunctorCommShiftIso
  commShiftIso_zero := by
    apply Iso.ext; apply NatTrans.ext; funext X
    rw [Functor.CommShift.isoZero_hom_app]
    have h0 : (shiftFunctorZero (TrivialClosedCat R₀ C) ℤ).hom.app X =
        (CurvedDGRightModuleCat.closedShiftZeroIso (ForgetEnrichment.to _ X)).hom :=
      CurvedDGRightModuleCat.closedShiftFunctorZeroIso_hom_app X
    dsimp only [toCochainFunctorCommShiftIso, NatIso.ofComponents_hom_app, toCochainFunctor]
    rw [h0]
    exact toCochainShiftIso_zero (ForgetEnrichment.to _ X)
  commShiftIso_add a b := by
    apply Iso.ext; apply NatTrans.ext; funext X
    rw [Functor.CommShift.isoAdd_hom_app]
    have hA : (shiftFunctorAdd (TrivialClosedCat R₀ C) a b).hom.app X =
        (CurvedDGRightModuleCat.closedShiftAddIso (ForgetEnrichment.to _ X) a b).hom :=
      CurvedDGRightModuleCat.closedShiftFunctorAddIso_hom_app a b X
    dsimp only [toCochainFunctorCommShiftIso, NatIso.ofComponents_hom_app, toCochainFunctor]
    rw [hA]
    exact toCochainShiftIso_add (ForgetEnrichment.to _ X) a b

/-- `toCochainFunctor R₀ C` preserves `Type u`-indexed coproducts. -/
noncomputable instance (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (toCochainFunctor R₀ C) where
  preservesColimit {K} := by
    let M : J → TrivialCurvedMod R₀ C := fun j ↦ ForgetEnrichment.to _ (K.obj ⟨j⟩)
    let eK : Discrete.functor (fun j ↦ ForgetEnrichment.of _ (M j)) ≅ K :=
      Discrete.natIso fun ⟨j⟩ ↦ Iso.refl _
    have hpres : PreservesColimit (Discrete.functor fun j ↦ ForgetEnrichment.of _ (M j))
        (toCochainFunctor R₀ C) := by
      refine preservesColimit_of_preserves_colimit_cocone
        (CurvedDGRightModuleCat.closedDirectSumCofanIsColimit M) ?_
      refine HomologicalComplex.isColimitOfEval _ _ fun p ↦ ?_
      classical
      let Z : J → ModuleCat.{u} C := fun j ↦ (toCochainObj (M j)).X p
      let valDS (x : leftPiece (CurvedDGRightModuleCat.directSum M) p) : ⨁ i : J, M i := x.val.val
      let toDS : (⨁ j : J, (toCochainObj (M j)).X p) →ₗ[C]
          leftPiece (CurvedDGRightModuleCat.directSum M) p :=
        DirectSum.toModule C J _ fun j ↦
          { toFun := fun x ↦ ⟨⟨DirectSum.of (fun i ↦ M i) j (toCochainVal x)⟩, by
              rw [mem_leftPiece_iff, CurvedDGRightModuleCat.mem_directSum_grading_iff]
              intro i
              by_cases hji : j = i
              · subst hji; simpa only [DirectSum.of_eq_same] using toCochainVal_mem x
              · dsimp only
                rw [DirectSum.of_eq_of_ne j i _ (fun h ↦ hji h.symm)]
                exact ((M i).grading p).zero_mem⟩
            map_add' := fun x y ↦ Subtype.ext (ToLeftMod.ext (by
              simp only [toCochainVal_add, map_add]; rfl))
            map_smul' := fun c x ↦ Subtype.ext (ToLeftMod.ext (by
              dsimp only [RingHom.id_apply]
              change DirectSum.of (fun i ↦ M i) j (toCochainVal (c • x)) =
                (op (op c) : (Cᵐᵒᵖ)ᵐᵒᵖ) • DirectSum.of (fun i ↦ M i) j (toCochainVal x)
              rw [toCochainVal_smul, DirectSum.of_smul])) }
      let fromDS : leftPiece (CurvedDGRightModuleCat.directSum M) p →
          (⨁ j : J, (toCochainObj (M j)).X p) := fun x ↦
        DirectSum.mk (fun j ↦ (toCochainObj (M j)).X p) (valDS x).support fun j ↦
          toCochainMk ((valDS x) j.val)
            ((CurvedDGRightModuleCat.mem_directSum_grading_iff M p (valDS x)).mp
              x.property j.val)
      have htoDS_of (j : J) (x : (toCochainObj (M j)).X p) :
          valDS (toDS (DirectSum.of (fun k ↦ (toCochainObj (M k)).X p) j x)) =
            DirectSum.of (fun i ↦ M i) j (toCochainVal x) := by
        rw [← DirectSum.lof_eq_of C]
        dsimp only [valDS, toDS]
        rw [DirectSum.toModule_lof]
        rfl
      have htoDS_apply (v : ⨁ j : J, (toCochainObj (M j)).X p) (i : J) :
          valDS (toDS v) i = toCochainVal (v i) := by
        induction v using DirectSum.induction_on with
        | zero => simp [valDS]
        | of j x =>
          rw [htoDS_of]
          by_cases hji : j = i
          · subst hji; simp [DirectSum.of_eq_same]
          · simp [DirectSum.of_eq_of_ne j i _ (fun h ↦ hji h.symm)]
        | add v₁ v₂ h₁ h₂ =>
          rw [map_add]
          change (valDS (toDS v₁) + valDS (toDS v₂)) i = toCochainVal ((v₁ + v₂) i)
          rw [DirectSum.add_apply, DirectSum.add_apply, h₁, h₂, toCochainVal_add]
      let eDS : (⨁ j : J, (toCochainObj (M j)).X p) ≃ₗ[C]
          (toCochainObj (CurvedDGRightModuleCat.directSum M)).X p :=
        ({ toFun := toDS
           invFun := fromDS
           left_inv := fun v ↦ by
             ext i
             apply toCochainX_ext
             by_cases hi : i ∈ (valDS (toDS v)).support
             · simp only [fromDS, DirectSum.mk_apply_of_mem hi, toCochainVal_mk, htoDS_apply]
             · simp only [fromDS, DirectSum.mk_apply_of_notMem hi, toCochainVal_zero]
               have h0 := DFinsupp.notMem_support_iff.mp hi
               rw [htoDS_apply] at h0
               exact h0.symm
           right_inv := fun x ↦ by
             apply Subtype.ext; apply ToLeftMod.ext; apply DFinsupp.ext; intro i
             change valDS (toDS (fromDS x)) i = valDS x i
             rw [htoDS_apply]
             by_cases hi : i ∈ (valDS x).support
             · simp [fromDS, DirectSum.mk_apply_of_mem hi]
             · simp [fromDS, DirectSum.mk_apply_of_notMem hi, DFinsupp.notMem_support_iff.mp hi]
           map_add' := toDS.map_add
           map_smul' := toDS.map_smul } :
          (⨁ j : J, (toCochainObj (M j)).X p) ≃ₗ[C]
            leftPiece (CurvedDGRightModuleCat.directSum M) p).trans
          (toCochainXEquiv (CurvedDGRightModuleCat.directSum M) p).symm
      let eD : (Discrete.functor fun j ↦ ForgetEnrichment.of _ (M j)) ⋙
          toCochainFunctor R₀ C ⋙ HomologicalComplex.eval (ModuleCat.{u} C) (.up ℤ) p ≅
          Discrete.functor Z :=
        Discrete.natIso fun ⟨j⟩ ↦ Iso.refl (Z j)
      refine IsColimit.ofIsoColimit
        ((IsColimit.precomposeHomEquiv eD _).symm (ModuleCat.coproductCoconeIsColimit Z))
        (Cocone.ext eDS.toModuleIso fun ⟨j⟩ ↦ ?_)
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
      let y' : (toCochainObj (M j)).X p := y
      apply toCochainX_ext
      change toCochainVal ((toCochainXEquiv _ p).symm
          (toDS (DirectSum.of (fun k ↦ (toCochainObj (M k)).X p) j y'))) =
        toCochainVal (((toCochainMap (CurvedDGRightModuleCat.closedDirectSumι M j)).f p).hom y')
      have hL : toCochainVal ((toCochainXEquiv (CurvedDGRightModuleCat.directSum M) p).symm
          (toDS (DirectSum.of (fun k ↦ (toCochainObj (M k)).X p) j y'))) =
          valDS (toDS (DirectSum.of (fun k ↦ (toCochainObj (M k)).X p) j y')) := by
        simp [toCochainVal, valDS]
      rw [hL, htoDS_of, toCochainVal_toCochainMap,
        CurvedDGRightModuleCat.closedHom_closedDirectSumι]
      rfl
    exact preservesColimit_of_iso_diagram (toCochainFunctor R₀ C) eK

/-- Two closed morphisms of right DG `Cᵐᵒᵖ`-modules with the same homotopy class induce homotopic
cochain maps. -/
theorem toCochainFunctor_homotopy_invariant {X Y : TrivialClosedCat R₀ C} (f g : X ⟶ Y)
    (hfg : (dgClosedToHomotopy R₀).map f = (dgClosedToHomotopy R₀).map g) :
    (toCochainFunctor R₀ C ⋙ HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map f =
      (toCochainFunctor R₀ C ⋙ HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)).map g := by
  let M : TrivialCurvedMod R₀ C := ForgetEnrichment.to _ X
  let N : TrivialCurvedMod R₀ C := ForgetEnrichment.to _ Y
  let f' : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N := f
  let g' : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N := g
  obtain ⟨k, hk⟩ := (CurvedDGRightModuleCat.quotient_map_eq_iff_exists_homotopy f' g').mp hfg
  have hH : Homotopy (toCochainMap f') (toCochainMap g') :=
    TauCeti.gradedCochainComplexHomotopy _ _ _ _ (toLeftModLinearMap k.val)
      (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦
        TauCeti.dgRightModuleCochains.map_mem k hx)
      (fun _ x ↦ ToLeftMod.ext (by
        have hx := hk x.val.val
        change CurvedDGRightModuleCat.closedHom f' x.val.val =
          N.differential (k.val x.val.val) + k.val (M.differential x.val.val) +
            CurvedDGRightModuleCat.closedHom g' x.val.val
        exact eq_add_of_sub_eq hx))
  exact HomotopyCategory.eq_of_homotopy _ _ hH

variable (R₀ C) in
/-- Comparison functor from the DG homotopy category of right DG `Cᵐᵒᵖ`-modules to
`HomotopyCategory (ModuleCat.{u} C) (.up ℤ)`. -/
noncomputable def toHomotopyFunctor :
    DGKProjective.DGHomotopyCat (trivialOpDGAlgebra R₀ C) ⥤
      HomotopyCategory (ModuleCat.{u} C) (.up ℤ) :=
  DGHomotopyCategory.lift R₀
    (toCochainFunctor R₀ C ⋙ HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ))
    (fun _ _ f g h ↦ toCochainFunctor_homotopy_invariant f g h)

variable (R₀ C) in
/-- Natural isomorphism identifying `dgClosedToHomotopy ⋙ toHomotopyFunctor` with
`toCochainFunctor ⋙ HomotopyCategory.quotient`. -/
noncomputable def dgClosedCompToHomotopyIso :
    dgClosedToHomotopy R₀ ⋙ toHomotopyFunctor R₀ C ≅
      toCochainFunctor R₀ C ⋙ HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ) :=
  DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R₀
    (toCochainFunctor R₀ C ⋙ HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ))
    (fun _ _ f g h ↦ toCochainFunctor_homotopy_invariant f g h)

instance : (toHomotopyFunctor R₀ C).Additive :=
  additiveLift _ _

instance : (toHomotopyFunctor R₀ C).Linear R₀ :=
  linearLift _ _

noncomputable instance : (toHomotopyFunctor R₀ C).CommShift ℤ :=
  commShiftLift _ _

/-- Isomorphism identifying `toCochainObj (cone f)` with Mathlib's
`mappingCone (toCochainMap f)`. -/
noncomputable def toCochainConeIso {M N : TrivialCurvedMod R₀ C}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N) :
    toCochainObj (CurvedDGRightModuleCat.cone f) ≅ CochainComplex.mappingCone (toCochainMap f) := by
  let φ := toCochainMap f
  have hcone {p : ℤ} (z : (toCochainObj (CurvedDGRightModuleCat.cone f)).X p) :
      (toCochainVal z).1 ∈ M.grading (p + 1) ∧ (toCochainVal z).2 ∈ N.grading p := by
    have hz : toCochainVal z ∈ (M.grading (p + 1)).prod (N.grading p) := by
      simpa only [CurvedDGRightModuleCat.cone_grading] using toCochainVal_mem z
    exact Submodule.mem_prod.mp hz
  let hom_p (p : ℤ) : (toCochainObj (CurvedDGRightModuleCat.cone f)).X p ⟶
      (CochainComplex.mappingCone φ).X p :=
    ModuleCat.ofHom
      { toFun := fun z ↦
          ((CochainComplex.mappingCone.inl φ).v (p + 1) p (by omega)).hom
              (toCochainMk (toCochainVal z).1 (hcone z).1) +
            ((CochainComplex.mappingCone.inr φ).f p).hom
              (toCochainMk (toCochainVal z).2 (hcone z).2)
        map_add' := fun z₁ z₂ ↦ by
          have h1 : toCochainMk (toCochainVal (z₁ + z₂)).1 (hcone (z₁ + z₂)).1 =
              toCochainMk (toCochainVal z₁).1 (hcone z₁).1 +
                toCochainMk (toCochainVal z₂).1 (hcone z₂).1 :=
            toCochainX_ext (by simp only [toCochainVal_mk, toCochainVal_add]; rfl)
          have h2 : toCochainMk (toCochainVal (z₁ + z₂)).2 (hcone (z₁ + z₂)).2 =
              toCochainMk (toCochainVal z₁).2 (hcone z₁).2 +
                toCochainMk (toCochainVal z₂).2 (hcone z₂).2 :=
            toCochainX_ext (by simp only [toCochainVal_mk, toCochainVal_add]; rfl)
          rw [h1, h2, map_add, map_add]; abel
        map_smul' := fun c z ↦ by
          dsimp only [RingHom.id_apply]
          have h1 : toCochainMk (toCochainVal (c • z)).1 (hcone (c • z)).1 =
              c • toCochainMk (toCochainVal z).1 (hcone z).1 :=
            toCochainX_ext (by simp only [toCochainVal_mk, toCochainVal_smul]; rfl)
          have h2 : toCochainMk (toCochainVal (c • z)).2 (hcone (c • z)).2 =
              c • toCochainMk (toCochainVal z).2 (hcone z).2 :=
            toCochainX_ext (by simp only [toCochainVal_mk, toCochainVal_smul]; rfl)
          rw [h1, h2, map_smul, map_smul, ← smul_add]; rfl }
  let fst_p (p : ℤ) : (CochainComplex.mappingCone φ).X p ⟶ (toCochainObj M).X (p + 1) :=
    (CochainComplex.mappingCone.fst φ).val.v p (p + 1) rfl
  let snd_p (p : ℤ) : (CochainComplex.mappingCone φ).X p ⟶ (toCochainObj N).X p :=
    (CochainComplex.mappingCone.snd φ).v p p (add_zero p)
  let invLin (p : ℤ) : ((CochainComplex.mappingCone φ).X p : Type u) →ₗ[C]
      ((toCochainObj (CurvedDGRightModuleCat.cone f)).X p : Type u) :=
    { toFun := fun w ↦
        toCochainMk (M := CurvedDGRightModuleCat.cone f)
          (toCochainVal ((fst_p p).hom w), toCochainVal ((snd_p p).hom w)) (by
            rw [CurvedDGRightModuleCat.cone_grading, Submodule.mem_prod]
            exact ⟨toCochainVal_mem _, toCochainVal_mem _⟩)
      map_add' := fun w₁ w₂ ↦ toCochainX_ext (by
        rw [toCochainVal_mk, toCochainVal_add, toCochainVal_mk, toCochainVal_mk,
          map_add, map_add, toCochainVal_add, toCochainVal_add]
        rfl)
      map_smul' := fun c w ↦ toCochainX_ext (by
        dsimp only [RingHom.id_apply]
        rw [toCochainVal_mk, toCochainVal_smul, toCochainVal_mk,
          map_smul, map_smul, toCochainVal_smul, toCochainVal_smul]
        rfl) }
  let inv_p (p : ℤ) : (CochainComplex.mappingCone φ).X p ⟶
      (toCochainObj (CurvedDGRightModuleCat.cone f)).X p :=
    ModuleCat.ofHom (invLin p)
  have hhom_p (p : ℤ) (z : (toCochainObj (CurvedDGRightModuleCat.cone f)).X p) :
      (hom_p p).hom z =
        ((CochainComplex.mappingCone.inl φ).v (p + 1) p (by omega)).hom
            (toCochainMk (toCochainVal z).1 (hcone z).1) +
          ((CochainComplex.mappingCone.inr φ).f p).hom
            (toCochainMk (toCochainVal z).2 (hcone z).2) := rfl
  have hinv_p (p : ℤ) (w : (CochainComplex.mappingCone φ).X p) :
      toCochainVal ((inv_p p).hom w) =
        (toCochainVal (((CochainComplex.mappingCone.fst φ).val.v p (p + 1) rfl).hom w),
         toCochainVal (((CochainComplex.mappingCone.snd φ).v p p (add_zero p)).hom w)) :=
    toCochainVal_mk _ _
  have hinl_fst (r : ℤ) (x : (toCochainObj M).X (r + 1)) :
      ((CochainComplex.mappingCone.fst φ).val.v r (r + 1) rfl).hom
        (((CochainComplex.mappingCone.inl φ).v (r + 1) r (by omega)).hom x) = x := by
    have h := congrArg (fun u ↦ u.hom x)
      (CochainComplex.mappingCone.inl_v_fst_v φ (r + 1) r (by omega))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h
  have hinl_snd (r : ℤ) (x : (toCochainObj M).X (r + 1)) :
      ((CochainComplex.mappingCone.snd φ).v r r (add_zero r)).hom
        (((CochainComplex.mappingCone.inl φ).v (r + 1) r (by omega)).hom x) = 0 := by
    have h := congrArg (fun u ↦ u.hom x)
      (CochainComplex.mappingCone.inl_v_snd_v φ (r + 1) r (by omega))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using h
  have hinr_fst (r : ℤ) (y : (toCochainObj N).X r) :
      ((CochainComplex.mappingCone.fst φ).val.v r (r + 1) rfl).hom
        (((CochainComplex.mappingCone.inr φ).f r).hom y) = 0 := by
    have h := congrArg (fun u ↦ u.hom y)
      (CochainComplex.mappingCone.inr_f_fst_v φ r (r + 1) rfl)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] using h
  have hinr_snd (r : ℤ) (y : (toCochainObj N).X r) :
      ((CochainComplex.mappingCone.snd φ).v r r (add_zero r)).hom
        (((CochainComplex.mappingCone.inr φ).f r).hom y) = y := by
    have h := congrArg (fun u ↦ u.hom y)
      (CochainComplex.mappingCone.inr_f_snd_v φ r)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h
  have hcomp_iso (p : ℤ) : IsIso (hom_p p) := by
    refine ⟨inv_p p, ?_, ?_⟩
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      apply toCochainX_ext
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
        hinv_p, hhom_p, map_add, map_add, hinl_fst, hinr_fst, hinl_snd, hinr_snd,
        add_zero, zero_add, toCochainVal_mk, toCochainVal_mk]
      rfl
    · rw [CochainComplex.mappingCone.ext_from_iff φ (p + 1) p rfl]
      constructor
      · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
          Category.comp_id, hhom_p]
        have hv : toCochainVal ((inv_p p).hom
            (((CochainComplex.mappingCone.inl φ).v (p + 1) p (by omega)).hom x)) =
            (toCochainVal x, (0 : N)) := by
          rw [hinv_p, hinl_fst, hinl_snd, toCochainVal_zero]
        have hx1 : toCochainMk (toCochainVal ((inv_p p).hom
            (((CochainComplex.mappingCone.inl φ).v (p + 1) p (by omega)).hom x))).1
            (hcone _).1 = x :=
          toCochainX_ext (by rw [toCochainVal_mk, hv])
        have hx2 : toCochainMk (toCochainVal ((inv_p p).hom
            (((CochainComplex.mappingCone.inl φ).v (p + 1) p (by omega)).hom x))).2
            (hcone _).2 = 0 :=
          toCochainX_ext (by rw [toCochainVal_mk, hv, toCochainVal_zero])
        rw [hx1, hx2, map_zero, add_zero]
      · apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
          Category.comp_id, hhom_p]
        have hv : toCochainVal ((inv_p p).hom
            (((CochainComplex.mappingCone.inr φ).f p).hom y)) =
            ((0 : M), toCochainVal y) := by
          rw [hinv_p, hinr_fst, hinr_snd, toCochainVal_zero]
        have hy1 : toCochainMk (toCochainVal ((inv_p p).hom
            (((CochainComplex.mappingCone.inr φ).f p).hom y))).1 (hcone _).1 = 0 :=
          toCochainX_ext (by rw [toCochainVal_mk, hv, toCochainVal_zero])
        have hy2 : toCochainMk (toCochainVal ((inv_p p).hom
            (((CochainComplex.mappingCone.inr φ).f p).hom y))).2 (hcone _).2 = y :=
          toCochainX_ext (by rw [toCochainVal_mk, hv])
        rw [hy1, hy2, map_zero, zero_add]
  refine HomologicalComplex.Hom.isoOfComponents (fun p ↦ asIso (hom_p p)) ?_
  intro p q hpq
  obtain rfl : p + 1 = q := hpq
  rw [CochainComplex.mappingCone.ext_to_iff φ (p + 1) (p + 1 + 1) rfl]
  constructor
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    dsimp only [asIso_hom]
    rw [Category.assoc, CochainComplex.mappingCone.d_fst_v φ p (p + 1) (p + 1 + 1) rfl rfl,
      Preadditive.comp_neg, ModuleCat.hom_neg, LinearMap.neg_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      hhom_p, hhom_p, map_add, map_add, map_add,
      hinl_fst p, hinr_fst p, hinl_fst (p + 1), hinr_fst (p + 1),
      map_zero, add_zero, add_zero]
    apply toCochainX_ext
    rw [toCochainVal_neg, toCochainVal_d rfl, toCochainVal_mk, toCochainVal_mk,
      toCochainVal_d rfl]
    exact (congrArg Prod.fst
      (CurvedDGRightModuleCat.cone_differential_apply f (toCochainVal z))).symm
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
    dsimp only [asIso_hom]
    rw [Category.assoc, CochainComplex.mappingCone.d_snd_v φ p (p + 1) rfl,
      Preadditive.comp_add, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      hhom_p, hhom_p, map_add, map_add, map_add, map_add, map_add,
      hinl_fst p, hinr_fst p, hinl_snd p, hinr_snd p,
      hinl_snd (p + 1), hinr_snd (p + 1), map_zero, map_zero, add_zero, zero_add, zero_add]
    apply toCochainX_ext
    rw [toCochainVal_add, toCochainVal_toCochainMap, toCochainVal_d rfl,
      toCochainVal_mk, toCochainVal_mk, toCochainVal_mk, toCochainVal_d rfl]
    exact (congrArg Prod.snd
      (CurvedDGRightModuleCat.cone_differential_apply f (toCochainVal z))).symm

private theorem toCochainConeIso_hom_f_apply {M N : TrivialCurvedMod R₀ C}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N)
    (p : ℤ) (z : (toCochainObj (CurvedDGRightModuleCat.cone f)).X p)
    (h1 : (toCochainVal z).1 ∈ M.grading (p + 1)) (h2 : (toCochainVal z).2 ∈ N.grading p) :
    ((toCochainConeIso f).hom.f p).hom z =
      ((CochainComplex.mappingCone.inl (toCochainMap f)).v (p + 1) p (by omega)).hom
          (toCochainMk (toCochainVal z).1 h1) +
        ((CochainComplex.mappingCone.inr (toCochainMap f)).f p).hom
          (toCochainMk (toCochainVal z).2 h2) := rfl

/-- `toHomotopyFunctor R₀ C` is a triangulated functor. -/
instance : (toHomotopyFunctor R₀ C).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨M, N, f, ⟨e⟩⟩ :=
      (CurvedDGRightModuleCat.mem_distTriang_iff_nonempty_iso_coneTriangle T).mp hT
    let Q := HomotopyCategory.quotient (ModuleCat.{u} C) (.up ℤ)
    let eL := dgClosedCompToHomotopyIso R₀ C
    let eTri : (toHomotopyFunctor R₀ C).mapTriangle.obj
          (CurvedDGRightModuleCat.coneTriangle f) ≅
        CochainComplex.mappingCone.triangleh (toCochainMap f) := by
      refine Triangle.isoMk _ _ (eL.app (ForgetEnrichment.of _ M))
        (eL.app (ForgetEnrichment.of _ N))
        (eL.app (ForgetEnrichment.of _ (CurvedDGRightModuleCat.cone f)) ≪≫
          Q.mapIso (toCochainConeIso f)) ?_ ?_ ?_
      · exact eL.hom.naturality f
      · dsimp only [Functor.mapTriangle_obj, Triangle.mk_obj₂, Triangle.mk_obj₃,
          Triangle.mk_mor₂, Iso.trans_hom, Functor.mapIso_hom]
        rw [Iso.app_hom, Iso.app_hom, CurvedDGRightModuleCat.coneTriangle_mor₂, ← Category.assoc]
        have hnat := eL.hom.naturality (CurvedDGRightModuleCat.coneInclusion f)
        dsimp only [Functor.comp_map] at hnat
        rw [hnat, Category.assoc]
        congr 1
        dsimp only [Functor.comp_map, toCochainFunctor]
        rw [← Q.map_comp]
        congr 1
        ext p y
        rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
        have hy : toCochainVal
            (((toCochainMap (CurvedDGRightModuleCat.coneInclusion f)).f p).hom y) =
            (0, toCochainVal y) := by
          rw [toCochainVal_toCochainMap, CurvedDGRightModuleCat.closedHom_coneInclusion]; rfl
        have h1mem : (toCochainVal (((toCochainMap
            (CurvedDGRightModuleCat.coneInclusion f)).f p).hom y)).1 ∈ M.grading (p + 1) := by
          rw [hy]; exact (M.grading (p + 1)).zero_mem
        have h2mem : (toCochainVal (((toCochainMap
            (CurvedDGRightModuleCat.coneInclusion f)).f p).hom y)).2 ∈ N.grading p := by
          rw [hy]; exact toCochainVal_mem y
        rw [toCochainConeIso_hom_f_apply f p _ h1mem h2mem]
        have h1 : toCochainMk (toCochainVal (((toCochainMap
            (CurvedDGRightModuleCat.coneInclusion f)).f p).hom y)).1 h1mem = 0 :=
          toCochainX_ext (by rw [toCochainVal_mk, hy, toCochainVal_zero])
        have h2 : toCochainMk (toCochainVal (((toCochainMap
            (CurvedDGRightModuleCat.coneInclusion f)).f p).hom y)).2 h2mem = y :=
          toCochainX_ext (by rw [toCochainVal_mk, hy])
        rw [h1, h2, map_zero, zero_add]
        rfl
      · dsimp only [Functor.mapTriangle_obj, Triangle.mk_obj₃, Triangle.mk_obj₁,
          Triangle.mk_mor₃, Iso.trans_hom, Functor.mapIso_hom]
        rw [Iso.app_hom, Iso.app_hom]
        let X_M : TrivialClosedCat R₀ C := ForgetEnrichment.of _ M
        let g₃ : ForgetEnrichment.of _ (CurvedDGRightModuleCat.cone f) ⟶ X_M⟦(1 : ℤ)⟧ :=
          CurvedDGRightModuleCat.coneProjection f
        let f₃ : (CurvedDGRightModuleCat.coneTriangle f).obj₃ ⟶
            (CurvedDGRightModuleCat.coneTriangle f).obj₁⟦(1 : ℤ)⟧ :=
          (dgClosedToHomotopy R₀).map (CurvedDGRightModuleCat.coneProjection f)
        have hmor₃ : (CurvedDGRightModuleCat.coneTriangle f).mor₃ = -f₃ := rfl
        have hf₃ : f₃ = (dgClosedToHomotopy R₀).map g₃ ≫
            ((dgClosedToHomotopy R₀).commShiftIso (1 : ℤ)).hom.app X_M := by
          rw [CurvedDGRightModuleCat.dgClosedToHomotopy_commShiftIso_hom_app]
          change f₃ = f₃ ≫ 𝟙 _
          rw [Category.comp_id]
        have hcs :
            (toHomotopyFunctor R₀ C).map
                (((dgClosedToHomotopy R₀).commShiftIso (1 : ℤ)).hom.app X_M) ≫
              ((toHomotopyFunctor R₀ C).commShiftIso (1 : ℤ)).hom.app
                ((dgClosedToHomotopy R₀).obj X_M) ≫
              (eL.hom.app X_M)⟦(1 : ℤ)⟧' =
            eL.hom.app (X_M⟦(1 : ℤ)⟧) ≫
              ((toCochainFunctor R₀ C ⋙ Q).commShiftIso (1 : ℤ)).hom.app X_M := by
          have h1 := liftCommShiftIso_hom_app
            (toCochainFunctor R₀ C ⋙ Q)
            (fun _ _ f g h ↦ toCochainFunctor_homotopy_invariant f g h) (1 : ℤ) X_M
          let hInv : ∀ ⦃X Y : TrivialClosedCat R₀ C⦄ (f g : X ⟶ Y),
              (dgClosedToHomotopy R₀).map f = (dgClosedToHomotopy R₀).map g →
                (toCochainFunctor R₀ C ⋙ Q).map f = (toCochainFunctor R₀ C ⋙ Q).map g :=
            fun _ _ f g h ↦ toCochainFunctor_homotopy_invariant f g h
          change (DGHomotopyCategory.lift R₀ (toCochainFunctor R₀ C ⋙ Q) hInv).map
              (((dgClosedToHomotopy R₀).commShiftIso (1 : ℤ)).hom.app X_M) ≫
            (liftCommShiftIso (toCochainFunctor R₀ C ⋙ Q) hInv (1 : ℤ)).hom.app
              ((dgClosedToHomotopy R₀).obj X_M) ≫
            ((DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R₀
              (toCochainFunctor R₀ C ⋙ Q) hInv).hom.app X_M)⟦(1 : ℤ)⟧' =
            (DGHomotopyCategory.dgClosedToHomotopyCompLiftIso R₀
              (toCochainFunctor R₀ C ⋙ Q) hInv).hom.app (X_M⟦(1 : ℤ)⟧) ≫
              ((toCochainFunctor R₀ C ⋙ Q).commShiftIso (1 : ℤ)).hom.app X_M
          rw [h1, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
            Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
            Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp,
            Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
          simp only [Functor.comp_obj, Category.comp_id]
        have hnat : (toHomotopyFunctor R₀ C).map ((dgClosedToHomotopy R₀).map g₃) ≫
              eL.hom.app (X_M⟦(1 : ℤ)⟧) =
            eL.hom.app (ForgetEnrichment.of _ (CurvedDGRightModuleCat.cone f)) ≫
              Q.map ((toCochainFunctor R₀ C).map g₃) :=
          eL.hom.naturality g₃
        rw [hmor₃, hf₃, Functor.map_neg, Functor.map_comp, Preadditive.neg_comp,
          Preadditive.neg_comp, Category.assoc, Category.assoc,
          show (toHomotopyFunctor R₀ C).map
              (((dgClosedToHomotopy R₀).commShiftIso (1 : ℤ)).hom.app X_M) ≫
            ((toHomotopyFunctor R₀ C).commShiftIso (1 : ℤ)).hom.app
              (CurvedDGRightModuleCat.coneTriangle f).obj₁ ≫
            (eL.hom.app X_M)⟦(1 : ℤ)⟧' =
            eL.hom.app (X_M⟦(1 : ℤ)⟧) ≫
              ((toCochainFunctor R₀ C ⋙ Q).commShiftIso (1 : ℤ)).hom.app X_M from hcs,
          ← Category.assoc, hnat, Category.assoc, Category.assoc, ← Preadditive.comp_neg]
        congr 1
        rw [Functor.commShiftIso_comp_hom_app, ← Preadditive.neg_comp,
          ← Q.map_neg, ← Q.map_comp_assoc]
        change Q.map ((-toCochainMap (CurvedDGRightModuleCat.coneProjection f)) ≫
              (toCochainShiftIso 1 M).hom) ≫
            (Q.commShiftIso (1 : ℤ)).hom.app (toCochainObj M) =
          Q.map (toCochainConeIso f).hom ≫
            Q.map (CochainComplex.mappingCone.triangle (toCochainMap f)).mor₃ ≫
            (Q.commShiftIso (1 : ℤ)).hom.app (toCochainObj M)
        rw [← Q.map_comp_assoc]
        congr 2
        ext p z
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.neg_f_apply,
          ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.hom_neg, LinearMap.neg_apply]
        have hz_cone : (toCochainVal z).1 ∈ M.grading (p + 1) ∧
            (toCochainVal z).2 ∈ N.grading p := by
          have hz := toCochainVal_mem z
          rw [CurvedDGRightModuleCat.cone_grading, Submodule.mem_prod] at hz
          exact hz
        rw [toCochainConeIso_hom_f_apply f p z hz_cone.1 hz_cone.2, map_add]
        have hinl := congrArg (fun u ↦ u.hom (toCochainMk (toCochainVal z).1 hz_cone.1))
          (CochainComplex.mappingCone.inl_v_triangle_mor₃_f (toCochainMap f) (p + 1) p (by omega))
        have hinr := congrArg (fun u ↦ u.hom (toCochainMk (toCochainVal z).2 hz_cone.2))
          (CochainComplex.mappingCone.inr_f_triangle_mor₃_f (toCochainMap f) p)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply,
          ModuleCat.hom_zero, LinearMap.zero_apply] at hinl hinr
        rw [hinl, hinr, add_zero]
        apply toCochainX_ext
        rw [map_neg, toCochainVal_neg, toCochainVal_neg,
          toCochainVal_toCochainShiftIso_hom, toCochainVal_toCochainMap,
          CurvedDGRightModuleCat.closedHom_coneProjection,
          CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl,
          Iso.refl_inv, ModuleCat.hom_id, LinearMap.id_apply, toCochainVal_mk]
        rfl
    exact isomorphic_distinguished _
      (HomotopyCategory.mappingCone_triangleh_distinguished (toCochainMap f)) _
      ((toHomotopyFunctor R₀ C).mapTriangle.mapIso e ≪≫ eTri)

variable (R₀ C) in
/-- Comparison functor from the DG homotopy category of right DG `Cᵐᵒᵖ`-modules to
`DerivedCategory (ModuleCat.{u} C)`. -/
noncomputable def toDerivedFunctor [HasDerivedCategory.{w} (ModuleCat.{u} C)] :
    DGKProjective.DGHomotopyCat (trivialOpDGAlgebra R₀ C) ⥤ DerivedCategory (ModuleCat.{u} C) :=
  toHomotopyFunctor R₀ C ⋙ DerivedCategory.Qh

variable (R₀ C) in
/-- Natural isomorphism identifying `dgClosedToHomotopy ⋙ toDerivedFunctor` with
`toCochainFunctor ⋙ DerivedCategory.Q`. -/
noncomputable def dgClosedCompToDerivedIso [HasDerivedCategory.{w} (ModuleCat.{u} C)] :
    dgClosedToHomotopy R₀ ⋙ toDerivedFunctor R₀ C ≅
      toCochainFunctor R₀ C ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (dgClosedCompToHomotopyIso R₀ C) DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (toCochainFunctor R₀ C)
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} C))

instance [HasDerivedCategory.{w} (ModuleCat.{u} C)] :
    (toDerivedFunctor R₀ C).Additive :=
  inferInstanceAs ((toHomotopyFunctor R₀ C ⋙ DerivedCategory.Qh).Additive)

instance [HasDerivedCategory.{w} (ModuleCat.{u} C)] :
    (toDerivedFunctor R₀ C).Linear R₀ :=
  inferInstanceAs ((toHomotopyFunctor R₀ C ⋙ DerivedCategory.Qh).Linear R₀)

noncomputable instance [HasDerivedCategory.{w} (ModuleCat.{u} C)] :
    (toDerivedFunctor R₀ C).CommShift ℤ :=
  inferInstanceAs ((toHomotopyFunctor R₀ C ⋙ DerivedCategory.Qh).CommShift ℤ)

instance [HasDerivedCategory.{w} (ModuleCat.{u} C)] :
    (toDerivedFunctor R₀ C).IsTriangulated :=
  inferInstanceAs ((toHomotopyFunctor R₀ C ⋙ DerivedCategory.Qh).IsTriangulated)

noncomputable instance [HasDerivedCategory.{w} (ModuleCat.{u} C)] (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (toDerivedFunctor R₀ C) := by
  have : AB4OfSize.{u} (ModuleCat.{u} C) := TauCeti.moduleCat_ab4OfSize.{u, u} C
  have : HasExactColimitsOfShape (Discrete J) (ModuleCat.{u} C) :=
    AB4OfSize.ofShape J
  exact preservesColimitsOfShape_of_dgClosedCompIso
    (toDerivedFunctor R₀ C) (toCochainFunctor R₀ C ⋙ DerivedCategory.Q)
    (dgClosedCompToDerivedIso R₀ C) J

/-- A closed quasi-isomorphism of right DG `Cᵐᵒᵖ`-modules induces a quasi-isomorphism of cochain
complexes in `CochainComplex (ModuleCat C) ℤ`. -/
theorem quasiIso_toCochainMap_of_isQuasiIsoClosed {M N : TrivialCurvedMod R₀ C}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N)
    (hf : DGKProjective.IsQuasiIsoClosed (trivialOpDGAlgebra R₀ C) f) :
    QuasiIso (toCochainMap f) := by
  rw [TauCeti.quasiIso_gradedCochainComplexHom_iff]
  intro n x y hx hy hdx hfx
  have hM := M.toDG.isDGRightModule
  have hN := N.toDG.isDGRightModule
  have hx' : x.val ∈ M.grading (n + 1) := hx
  have hy' : y.val ∈ N.grading n := hy
  have hdx' : M.differential x.val = 0 := congrArg ToLeftMod.val hdx
  have hfx' : CurvedDGRightModuleCat.closedHom f x.val = N.differential y.val :=
    congrArg ToLeftMod.val hfx
  obtain ⟨u₀, hu₀⟩ := hf.2 x.val y.val hdx' hfx'
  let u₁ : M := (DirectSum.decompose M.grading u₀ n : M)
  have hu₁_mem : u₁ ∈ M.grading n := SetLike.coe_mem _
  have hdu₁ : M.differential u₁ = x.val := by
    have h1 := hM.map_decompose n u₀
    rw [hu₀, DirectSum.decompose_of_mem_same M.grading hx'] at h1
    exact h1
  have hdy' : N.differential (y.val - CurvedDGRightModuleCat.closedHom f u₁) = 0 := by
    rw [map_sub, ← hfx', CurvedDGRightModuleCat.differential_closedHom, hdu₁, sub_self]
  obtain ⟨c₀, v₀, hdc₀, hcv⟩ := hf.1 _ hdy'
  let c : M := (DirectSum.decompose M.grading c₀ n : M)
  let v : N := (DirectSum.decompose N.grading v₀ (n - 1) : N)
  have hc_mem : c ∈ M.grading n := SetLike.coe_mem _
  have hv_mem : v ∈ N.grading (n - 1) := SetLike.coe_mem _
  have hdc : M.differential c = 0 := by
    have h1 := hM.map_decompose n c₀
    rw [hdc₀, DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero] at h1
    exact h1
  have hdv : N.differential v = (DirectSum.decompose N.grading (N.differential v₀) n : N) := by
    have h1 := hN.map_decompose (n - 1) v₀
    have hn : n - 1 + 1 = n := sub_add_cancel n 1
    rw [← hn]; exact h1
  have hfc : CurvedDGRightModuleCat.closedHom f c =
      (DirectSum.decompose N.grading (CurvedDGRightModuleCat.closedHom f c₀) n : N) := by
    have hhom := CurvedDGRightModuleCat.isHomogeneous_closedHom f
    have h1 := hhom.map_decompose n c₀
    have hn : n + 0 = n := add_zero n
    rw [← hn]; exact h1
  have hyu_mem : y.val - CurvedDGRightModuleCat.closedHom f u₁ ∈ N.grading n :=
    (N.grading n).sub_mem hy' (CurvedDGRightModuleCat.closedHom_mem f hu₁_mem)
  have hcv_n : CurvedDGRightModuleCat.closedHom f c + N.differential v =
      y.val - CurvedDGRightModuleCat.closedHom f u₁ := by
    rw [hfc, hdv, ← Submodule.coe_add, ← DFinsupp.add_apply, ← DirectSum.decompose_add, hcv,
      DirectSum.decompose_of_mem_same N.grading hyu_mem]
  refine ⟨⟨u₁ + c⟩, (M.grading n).add_mem hu₁_mem hc_mem, ⟨v⟩, hv_mem,
    ToLeftMod.ext ?_, ToLeftMod.ext ?_⟩
  · change M.differential (u₁ + c) = x.val
    rw [map_add, hdu₁, hdc, add_zero]
  · change CurvedDGRightModuleCat.closedHom f (u₁ + c) + N.differential v = y.val
    rw [map_add, add_assoc, hcv_n, add_sub_cancel]

/-- A closed quasi-isomorphism of right DG `Cᵐᵒᵖ`-modules becomes an isomorphism under
`toDerivedFunctor R₀ C`. -/
theorem isIso_toDerivedFunctor_map_of_isQuasiIsoClosed
    [HasDerivedCategory.{w} (ModuleCat.{u} C)] {M N : TrivialCurvedMod R₀ C}
    (f : ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) M ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat.{u} R₀) ℤ) N)
    (hf : DGKProjective.IsQuasiIsoClosed (trivialOpDGAlgebra R₀ C) f) :
    IsIso ((toDerivedFunctor R₀ C).map ((dgClosedToHomotopy R₀).map f)) := by
  have : QuasiIso (toCochainMap f) := quasiIso_toCochainMap_of_isQuasiIsoClosed f hf
  have hQ : IsIso ((toCochainFunctor R₀ C ⋙ DerivedCategory.Q).map f) :=
    inferInstanceAs (IsIso (DerivedCategory.Q.map (toCochainMap f)))
  exact (NatIso.isIso_map_iff (dgClosedCompToDerivedIso R₀ C) f).mpr hQ

variable (R₀ C) in
/-- Internal `ℤ`-grading on `⨁ p : ℤ, AsOpRight R₀ C (K.X p)` induced by the degrees of `K`. -/
noncomputable def ofCochainGrading (K : CochainComplex (ModuleCat.{u} C) ℤ) :=
  InternalGrading.ofGradedObject R₀
    (fun p : ℤ ↦ ModuleCat.of R₀ (AsOpRight R₀ C (K.X p)))

variable (R₀ C) in
/-- Total differential on `⨁ p : ℤ, AsOpRight R₀ C (K.X p)` induced by the differentials of `K`. -/
noncomputable def ofCochainDiff (K : CochainComplex (ModuleCat.{u} C) ℤ) :
    (⨁ p : ℤ, AsOpRight R₀ C (K.X p)) →ₗ[R₀] (⨁ p : ℤ, AsOpRight R₀ C (K.X p)) :=
  DirectSum.toModule R₀ ℤ _ fun p ↦
    (DirectSum.lof R₀ ℤ (fun q ↦ AsOpRight R₀ C (K.X q)) (p + 1)).comp
      ({ toFun := fun x ↦ ⟨(K.d p (p + 1)).hom x.val⟩
         map_add' := fun x y ↦ AsOpRight.ext (map_add _ x.val y.val)
         map_smul' := fun r x ↦ AsOpRight.ext (by
           dsimp only [RingHom.id_apply]
           change (K.d p (p + 1)).hom (algebraMap R₀ C r • x.val) =
             algebraMap R₀ C r • (K.d p (p + 1)).hom x.val
           exact map_smul _ (algebraMap R₀ C r) x.val) } :
        AsOpRight R₀ C (K.X p) →ₗ[R₀] AsOpRight R₀ C (K.X (p + 1)))

variable (R₀ C) in
/-- Graded right `Cᵐᵒᵖ`-action compatibility for `ofCochainGrading R₀ C K`. -/
noncomputable instance ofCochainGradedSMul (K : CochainComplex (ModuleCat.{u} C) ℤ) :
    SetLike.GradedSMul (InternalGrading.ofDecomposition (trivialGrading R₀ Cᵐᵒᵖ)).opposite.piece
      (ofCochainGrading R₀ C K).piece where
  smul_mem {p q} {a x} ha hx := by
    rw [InternalGrading.mem_opposite_piece_iff, InternalGrading.ofDecomposition_piece,
      mem_trivialGrading_iff] at ha
    rcases ha with rfl | h0
    · simp only [vadd_eq_add, zero_add]
      rw [ofCochainGrading, InternalGrading.ofGradedObject_piece, LinearMap.mem_range] at hx ⊢
      obtain ⟨y, rfl⟩ := hx
      refine ⟨a • y, ?_⟩
      change DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) q (a • y) =
        a • DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) q y
      rw [DirectSum.of_smul]
    · rw [show a = 0 from MulOpposite.unop_injective h0, zero_smul]
      exact ((ofCochainGrading R₀ C K).piece (p +ᵥ q)).zero_mem

variable (R₀ C) in
/-- Build a right DG `Cᵐᵒᵖ`-module from a cochain complex
`K : CochainComplex (ModuleCat.{u} C) ℤ`. -/
@[implicit_reducible]
noncomputable def ofCochainObj (K : CochainComplex (ModuleCat.{u} C) ℤ) :
    TrivialCurvedMod R₀ C :=
  { carrier := ⨁ p : ℤ, AsOpRight R₀ C (K.X p)
    grading := (ofCochainGrading R₀ C K).piece
    decomposition := (ofCochainGrading R₀ C K).isInternal.chooseDecomposition
    gradedSMul := ofCochainGradedSMul R₀ C K
    differential := ofCochainDiff R₀ C K
    isCurvedDGRightModule :=
      ⟨LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
        rw [ofCochainGrading, InternalGrading.ofGradedObject_piece, LinearMap.mem_range] at hx ⊢
        obtain ⟨y, rfl⟩ := hx
        exact ⟨⟨(K.d p (p + 1)).hom y.val⟩, by simp [ofCochainDiff]⟩,
       fun {p x} hx a ↦ by
        rw [ofCochainGrading, InternalGrading.ofGradedObject_piece, LinearMap.mem_range] at hx
        obtain ⟨y, rfl⟩ := hx
        simp only [LinearMap.zero_apply, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
        change ofCochainDiff R₀ C K
            (op a • DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) p y) =
          op a • ofCochainDiff R₀ C K (DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) p y)
        rw [← DirectSum.of_smul, ← DirectSum.lof_eq_of R₀, ← DirectSum.lof_eq_of R₀]
        simp only [ofCochainDiff, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [DirectSum.lof_eq_of R₀, DirectSum.lof_eq_of R₀, ← DirectSum.of_smul]
        congr 1
        exact AsOpRight.ext (map_smul (K.d p (p + 1)).hom (unop a) y.val),
       fun x ↦ by
        simp only [MulOpposite.op_zero, zero_smul]
        induction x using DirectSum.induction_on with
        | zero => simp
        | of p y =>
          rw [← DirectSum.lof_eq_of R₀]
          simp only [ofCochainDiff, DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
          have h0 : (K.d (p + 1) (p + 1 + 1)).hom ((K.d p (p + 1)).hom y.val) = 0 :=
            HomologicalComplex.d_comp_d_apply K p (p + 1) (p + 1 + 1) y.val
          change DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) (p + 1 + 1) ⟨_⟩ = 0
          rw [h0]
          exact map_zero (DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) (p + 1 + 1))
        | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]⟩ }

/-- View an element of `(ofCochainObj R₀ C K).carrier` as an element of the direct sum
`⨁ q : ℤ, AsOpRight R₀ C (K.X q)`. -/
abbrev ofCochainCarrier (K : CochainComplex (ModuleCat.{u} C) ℤ)
    (x : (ofCochainObj R₀ C K).carrier) : ⨁ q : ℤ, AsOpRight R₀ C (K.X q) := x

/-- Applying `toCochainObj` to `ofCochainObj R₀ C K` recovers `K` up to isomorphism. -/
noncomputable def toCochainObjOfCochainObjIso (K : CochainComplex (ModuleCat.{u} C) ℤ) :
    toCochainObj (ofCochainObj R₀ C K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦
      (toCochainXEquiv (ofCochainObj R₀ C K) p).toModuleIso ≪≫
        ({ toFun := fun z ↦ (ofCochainCarrier K z.val.val p).val
           invFun := fun x ↦
             ⟨⟨DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) p ⟨x⟩⟩, by
               change DirectSum.of _ p ⟨x⟩ ∈ (ofCochainGrading R₀ C K).piece p
               rw [ofCochainGrading, InternalGrading.ofGradedObject_piece, LinearMap.mem_range]
               exact ⟨⟨x⟩, rfl⟩⟩
           left_inv := fun z ↦ by
             have hzmem := z.property
             change ofCochainCarrier K z.val.val ∈ (ofCochainGrading R₀ C K).piece p at hzmem
             rw [ofCochainGrading, InternalGrading.ofGradedObject_piece,
               LinearMap.mem_range] at hzmem
             obtain ⟨y, hy⟩ := hzmem
             apply Subtype.ext; apply ToLeftMod.ext
             have hz : ofCochainCarrier K z.val.val =
                 DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) p y := hy.symm
             change DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) p
                 ⟨(ofCochainCarrier K z.val.val p).val⟩ =
               ofCochainCarrier K z.val.val
             rw [hz, DirectSum.of_eq_same]
           right_inv := fun x ↦ by
             change (DirectSum.of (fun q ↦ AsOpRight R₀ C (K.X q)) p ⟨x⟩ p).val = x
             rw [DirectSum.of_eq_same]
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun c z ↦ by
             dsimp only [RingHom.id_apply]
             let v : ⨁ q : ℤ, AsOpRight R₀ C (K.X q) := z.val.val
             change ((op (op c) • v) p).val = c • (v p).val
             rw [DirectSum.smul_apply]; rfl } :
          leftPiece (ofCochainObj R₀ C K) p ≃ₗ[C] K.X p).toModuleIso)
    (fun p q hpq ↦ by
      obtain rfl : p + 1 = q := hpq
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
      have hzmem := toCochainVal_mem z
      change ofCochainCarrier K (toCochainVal z) ∈ (ofCochainGrading R₀ C K).piece p at hzmem
      rw [ofCochainGrading, InternalGrading.ofGradedObject_piece, LinearMap.mem_range] at hzmem
      obtain ⟨y, hy⟩ := hzmem
      have hz : ofCochainCarrier K (toCochainVal z) =
          DirectSum.of (fun r ↦ AsOpRight R₀ C (K.X r)) p y := hy.symm
      change (K.d p (p + 1)).hom (ofCochainCarrier K (toCochainVal z) p).val =
        (ofCochainCarrier K
          (toCochainVal (((toCochainObj (ofCochainObj R₀ C K)).d p (p + 1)).hom z)) (p + 1)).val
      rw [toCochainVal_d rfl, hz, DirectSum.of_eq_same]
      change _ = (ofCochainDiff R₀ C K (ofCochainCarrier K (toCochainVal z)) (p + 1)).val
      rw [hz]
      change _ = (ofCochainDiff R₀ C K
          (DirectSum.lof R₀ ℤ (fun r ↦ AsOpRight R₀ C (K.X r)) p y) (p + 1)).val
      rw [ofCochainDiff, DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of,
        DirectSum.of_eq_same]
      rfl)

variable (R₀ C) in
/-- The free rank-one right DG `Cᵐᵒᵖ`-module maps under `toCochainObj` to `C[0]`. -/
noncomputable def toCochainObjFreeObjIso :
    toCochainObj (DGKProjective.freeObj (trivialOpDGAlgebra R₀ C)) ≅
      (CochainComplex.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun p ↦ ?_) (fun p q hpq ↦ ?_)
  · by_cases hp : p = 0
    · subst hp
      refine (toCochainXEquiv (DGKProjective.freeObj (trivialOpDGAlgebra R₀ C)) 0).toModuleIso ≪≫
        LinearEquiv.toModuleIso
        ({ toFun := fun z ↦ unop z.val.val
           invFun := fun c ↦ ⟨⟨op c⟩, (mem_trivialGrading_iff R₀ Cᵐᵒᵖ).mpr (Or.inl rfl)⟩
           left_inv := fun _ ↦ Subtype.ext (ToLeftMod.ext rfl)
           right_inv := fun _ ↦ rfl
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun c z ↦ by
             dsimp only [RingHom.id_apply]
             change unop (z.val.val * op c) = c * unop z.val.val
             rw [unop_mul, unop_op] } :
          leftPiece (DGKProjective.freeObj (trivialOpDGAlgebra R₀ C)) 0 ≃ₗ[C] C) ≪≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of C C)).symm
    · have hzero1 :
          IsZero ((toCochainObj (DGKProjective.freeObj (trivialOpDGAlgebra R₀ C))).X p) := by
        rw [ModuleCat.isZero_iff_subsingleton]
        refine ⟨fun x y ↦ toCochainX_ext ?_⟩
        have hx := (mem_trivialGrading_iff R₀ Cᵐᵒᵖ).mp (toCochainVal_mem x) |>.resolve_left hp
        have hy := (mem_trivialGrading_iff R₀ Cᵐᵒᵖ).mp (toCochainVal_mem y) |>.resolve_left hp
        rw [hx, hy]
      have hzero2 : IsZero (((CochainComplex.singleFunctor (ModuleCat.{u} C) 0).obj
          (ModuleCat.of C C)).X p) :=
        HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of C C) p hp
      exact hzero1.iso hzero2
  · obtain rfl : p + 1 = q := hpq
    have hd1 :
        (toCochainObj (DGKProjective.freeObj (trivialOpDGAlgebra R₀ C))).d p (p + 1) = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      apply toCochainX_ext
      rw [toCochainVal_d rfl]
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply, toCochainVal_zero]
    have hd2 : ((CochainComplex.singleFunctor (ModuleCat.{u} C) 0).obj
        (ModuleCat.of C C)).d p (p + 1) = 0 :=
      HomologicalComplex.single_obj_d (.up ℤ) 0 (ModuleCat.of C C) p (p + 1)
    rw [hd1, hd2, Limits.zero_comp, Limits.comp_zero]

variable (R₀ C) in
/-- The free rank-one right DG `Cᵐᵒᵖ`-module maps under `toDerivedFunctor` to `C[0]`. -/
noncomputable def toDerivedFunctorFreeIso [HasDerivedCategory.{w} (ModuleCat.{u} C)] :
    (toDerivedFunctor R₀ C).obj (DGKProjective.freeHomotopyObj (trivialOpDGAlgebra R₀ C)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C) :=
  (dgClosedCompToDerivedIso R₀ C).app
      (ForgetEnrichment.of _ (DGKProjective.freeObj (trivialOpDGAlgebra R₀ C))) ≪≫
    DerivedCategory.Q.mapIso (toCochainObjFreeObjIso R₀ C) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} C) 0).symm.app (ModuleCat.of C C))

variable (C) in
/-- **Localizing Generation of `D(Mod-C)`**: every `Type u`-coproduct-closed isomorphism-closed
triangulated subcategory of `DerivedCategory (ModuleCat.{u} C)` containing `C[0]` is `⊤`. -/
theorem eq_top_of_localizing_derived [HasDerivedCategory.{w} (ModuleCat.{u} C)]
    (Q : ObjectProperty (DerivedCategory (ModuleCat.{u} C)))
    [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    [∀ J : Type u, Q.IsClosedUnderColimitsOfShape (Discrete J)]
    (hReg : Q ((DerivedCategory.singleFunctor (ModuleCat.{u} C) 0).obj (ModuleCat.of C C))) :
    Q = ⊤ := by
  let R₀ : Type u := Subring.center C
  let _ : Algebra R₀ C :=
    { algebraMap := (Subring.center C).subtype
      smul := fun r c ↦ r.val * c
      commutes' := fun r c ↦ (Subring.mem_center_iff.mp r.property c).symm
      smul_def' := fun _ _ ↦ rfl }
  let P : ObjectProperty (DGKProjective.DGHomotopyCat (trivialOpDGAlgebra R₀ C)) :=
    Q.inverseImage (toDerivedFunctor R₀ C)
  have hFree : P (DGKProjective.freeHomotopyObj (trivialOpDGAlgebra R₀ C)) :=
    Q.prop_of_iso (toDerivedFunctorFreeIso R₀ C).symm hReg
  ext X
  refine (iff_true _).mpr ?_
  let K : CochainComplex (ModuleCat.{u} C) ℤ := DerivedCategory.Q.objPreimage X
  obtain ⟨M, g, hg, hMP⟩ := DGKProjective.exists_quasiIso_cellResolution
    (trivialOpDGAlgebra R₀ C) (ofCochainObj R₀ C K) P hFree
  have : IsIso ((toDerivedFunctor R₀ C).map ((dgClosedToHomotopy R₀).map g)) :=
    isIso_toDerivedFunctor_map_of_isQuasiIsoClosed g hg
  let e : (toDerivedFunctor R₀ C).obj (DGHomotopyCategory.of R₀ M) ≅ X :=
    asIso ((toDerivedFunctor R₀ C).map ((dgClosedToHomotopy R₀).map g)) ≪≫
      (dgClosedCompToDerivedIso R₀ C).app (ForgetEnrichment.of _ (ofCochainObj R₀ C K)) ≪≫
      DerivedCategory.Q.mapIso (toCochainObjOfCochainObjIso K) ≪≫
      DerivedCategory.Q.objObjPreimageIso X
  exact Q.prop_of_iso e hMP

end Comparison

end TauCeti.DGDerivedCompare
