module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import Mathlib.RingTheory.Coalgebra.Equiv
public import Mathlib.RingTheory.Coalgebra.Hom

import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# Right Module Coalgebras, Comultiplication Maps, and Canonical Wrappers

This module develops comultiplication-compatible linear maps (`PaperLib.Coalgebra.IsComulMap`),
right module coalgebras over a bialgebra (`PaperLib.Bialgebra.IsActionComulCompatible`,
`PaperLib.Bialgebra.IsRightModuleCoalgebra`), equivariant morphisms and equivalences
(`PaperLib.Bialgebra.RightModCoalgHom`, `PaperLib.Bialgebra.RightModCoalgEquiv`), and the three
canonical carrier wrappers (`PaperLib.Bialgebra.TrivialRightModule`,
`PaperLib.Bialgebra.RightReg`, `PaperLib.Bialgebra.TensorRightModule`).

Linear and algebraic braid and Yang–Baxter operators and non-trivial positive, sharpness, and
separation witnesses live in `PaperLib.RingTheory.TensorProduct.YangBaxter`.

## Main definitions

- `PaperLib.Coalgebra.IsComulMap`, `PaperLib.CoalgEquiv.ofBijectiveIsComulMap`:
  comultiplication-compatible linear maps and promotion of bijective comultiplication maps to
  coalgebra equivalences.
- `PaperLib.Bialgebra.rightActMap`, `PaperLib.Bialgebra.pairRightAction`,
  `PaperLib.Bialgebra.IsActionComulCompatible`, `PaperLib.Bialgebra.IsRightModuleCoalgebra`,
  `PaperLib.Bialgebra.rightActCoalgHom`: right module coalgebras over an `R`-bialgebra.
- `PaperLib.Bialgebra.RightModCoalgHom`, `PaperLib.Bialgebra.RightModCoalgEquiv`:
  equivariant morphisms and equivalences of right module coalgebras.
- `PaperLib.Bialgebra.TrivialRightModule`, `PaperLib.Bialgebra.RightReg`,
  `PaperLib.Bialgebra.TensorRightModule`: trivial, regular, and diagonal tensor-product right
  module coalgebra carriers.

## Main results

- `PaperLib.Coalgebra.IsComulMap.counit_comp_of_bijective`: every bijective linear
  comultiplication map between coalgebras preserves the counit automatically.
- `PaperLib.Bialgebra.TrivialRightModule.instIsRightModuleCoalgebra`,
  `PaperLib.Bialgebra.RightReg.instIsRightModuleCoalgebra`: unconditional right module-coalgebra
  structures on the trivial and regular carriers.
- `PaperLib.Bialgebra.TensorRightModule.counit_op_smul`,
  `PaperLib.Bialgebra.TensorRightModule.instIsActionComulCompatible`,
  `PaperLib.Bialgebra.TensorRightModule.instIsRightModuleCoalgebra`: unconditional counit
  compatibility and cocommutative diagonal tensor-product closure.

## References

* [S. Montgomery, *Hopf algebras and their actions on rings*][Montgomery1993] (1993),
  CBMS Regional Conf. Ser. in Math. 82, AMS, doi:10.1090/cbms/082.
* [C. Kassel, *Quantum groups*][Kassel1995] (1995), Springer-Verlag, New York,
  doi:10.1007/978-1-4612-0783-2.
* Y. Doi, *Unifying Hopf modules*, J. Algebra 153 (1992), 373–385,
  doi:10.1016/0021-8693(92)90160-n.
* T. Brzeziński, *On modules associated to coalgebra Galois extensions*, J. Algebra 215 (1999),
  290–317, doi:10.1006/jabr.1998.7738.
* S. Dăscălescu, C. Năstăsescu, Ș. Raianu, *Hopf Algebras: An Introduction*, Marcel Dekker, 2001.
* Masahico Saito, Emanuele Zappala, *Yang-Baxter Solutions from Categorical Augmented Racks*,
  arXiv:2312.01033 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct Coalgebra

/-! ### 1. Comultiplication-compatible linear maps -/

namespace PaperLib.Coalgebra

section IsComulMap

/-- An `R`-linear map `f : A →ₗ[R] B` between `CoalgebraStruct R` modules is a comultiplication map
if `(f ⊗ f) ∘ₗ comul = comul ∘ₗ f`. -/
@[expose]
def IsComulMap (R A B : Type*) [CommSemiring R]
    [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
    [AddCommMonoid B] [Module R B] [CoalgebraStruct R B] (f : A →ₗ[R] B) : Prop :=
  _root_.TensorProduct.map f f ∘ₗ CoalgebraStruct.comul = CoalgebraStruct.comul ∘ₗ f

variable {R A B C D : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [CoalgebraStruct R A]
  [AddCommMonoid B] [Module R B] [CoalgebraStruct R B]
  [AddCommMonoid C] [Module R C] [CoalgebraStruct R C]
  [AddCommMonoid D] [Module R D] [CoalgebraStruct R D]

/-- Definitional equation for `PaperLib.Coalgebra.IsComulMap`. -/
theorem isComulMap_def (f : A →ₗ[R] B) :
    IsComulMap R A B f =
      (_root_.TensorProduct.map f f ∘ₗ CoalgebraStruct.comul = CoalgebraStruct.comul ∘ₗ f) := rfl

/-- Characterization of `PaperLib.Coalgebra.IsComulMap` by the comultiplication diagram. -/
@[simp, grind =]
theorem isComulMap_iff (f : A →ₗ[R] B) :
    IsComulMap R A B f ↔
      _root_.TensorProduct.map f f ∘ₗ CoalgebraStruct.comul = CoalgebraStruct.comul ∘ₗ f :=
  Iff.rfl

/-- Elementwise comultiplication intertwining for a map satisfying
`PaperLib.Coalgebra.IsComulMap`. -/
theorem IsComulMap.map_comul {f : A →ₗ[R] B} (hf : IsComulMap R A B f) (a : A) :
    _root_.TensorProduct.map f f (CoalgebraStruct.comul a) = CoalgebraStruct.comul (f a) :=
  LinearMap.congr_fun ((isComulMap_iff f).mp hf) a

/-- Every coalgebra homomorphism satisfies `PaperLib.Coalgebra.IsComulMap`. -/
theorem IsComulMap.of_coalgHom (f : A →ₗc[R] B) : IsComulMap R A B (f : A →ₗ[R] B) :=
  (isComulMap_iff (f : A →ₗ[R] B)).mpr (CoalgHomClass.map_comp_comul f)

/-- The identity linear map satisfies `PaperLib.Coalgebra.IsComulMap`. -/
theorem IsComulMap.id : IsComulMap R A A (LinearMap.id (R := R) (M := A)) := by
  rw [isComulMap_iff, _root_.TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]

/-- Composition of two `PaperLib.Coalgebra.IsComulMap` linear maps satisfies
`PaperLib.Coalgebra.IsComulMap`. -/
theorem IsComulMap.comp {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : IsComulMap R B C g) (hf : IsComulMap R A B f) :
    IsComulMap R A C (g ∘ₗ f) := by
  rw [isComulMap_iff] at hf hg ⊢
  rw [_root_.TensorProduct.map_comp, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
    hg, LinearMap.comp_assoc]

/-- The tensor product of two `PaperLib.Coalgebra.IsComulMap` linear maps satisfies
`PaperLib.Coalgebra.IsComulMap`. -/
theorem IsComulMap.tensorMap {f : A →ₗ[R] B} {g : C →ₗ[R] D}
    (hf : IsComulMap R A B f) (hg : IsComulMap R C D g) :
    IsComulMap R (A ⊗[R] C) (B ⊗[R] D) (_root_.TensorProduct.map f g) := by
  rw [isComulMap_iff]
  apply _root_.TensorProduct.ext'
  intro a c
  change _root_.TensorProduct.map (_root_.TensorProduct.map f g) (_root_.TensorProduct.map f g)
      (_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R A A C C
        (CoalgebraStruct.comul a ⊗ₜ[R] CoalgebraStruct.comul c)) =
    _root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R B B D D
      (CoalgebraStruct.comul (f a) ⊗ₜ[R] CoalgebraStruct.comul (g c))
  rw [← hf.map_comul a, ← hg.map_comul c]
  induction CoalgebraStruct.comul (R := R) a using _root_.TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, _root_.TensorProduct.add_tmul] at hx hy ⊢; rw [hx, hy]
  | tmul a₁ a₂ =>
    induction CoalgebraStruct.comul (R := R) c using _root_.TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, _root_.TensorProduct.tmul_add] at hx hy ⊢; rw [hx, hy]
    | tmul c₁ c₂ => rfl

end IsComulMap

section BialgebraMul

/-- Multiplication `LinearMap.mul' R H : H ⊗[R] H →ₗ[R] H` of an `R`-bialgebra `H` is a
comultiplication map. -/
theorem IsComulMap.mul' (R H : Type*) [CommSemiring R] [Semiring H] [_root_.Bialgebra R H] :
    IsComulMap R (H ⊗[R] H) H (LinearMap.mul' R H) := by
  rw [isComulMap_iff]
  apply _root_.TensorProduct.ext'
  intro a b
  change _root_.TensorProduct.map (LinearMap.mul' R H) (LinearMap.mul' R H)
      (_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R H H H H
        (CoalgebraStruct.comul a ⊗ₜ[R] CoalgebraStruct.comul b)) =
    CoalgebraStruct.comul (a * b)
  rw [_root_.Bialgebra.comul_mul]
  induction CoalgebraStruct.comul (R := R) a using _root_.TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [add_mul, map_add, _root_.TensorProduct.add_tmul] at hx hy ⊢; rw [hx, hy]
  | tmul a₁ a₂ =>
    induction CoalgebraStruct.comul (R := R) b using _root_.TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [mul_add, map_add, _root_.TensorProduct.tmul_add] at hx hy ⊢; rw [hx, hy]
    | tmul b₁ b₂ =>
      simp only [_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq,
        _root_.TensorProduct.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
        LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul]

end BialgebraMul

section BijectiveCounit

variable {R A B : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [_root_.Coalgebra R A]
  [AddCommMonoid B] [Module R B] [_root_.Coalgebra R B]

/-- Any bijective `R`-linear map `f : A →ₗ[R] B` between `R`-coalgebras satisfying
`PaperLib.Coalgebra.IsComulMap` automatically preserves the counit: `counit ∘ₗ f = counit`. -/
theorem IsComulMap.counit_comp_of_bijective {f : A →ₗ[R] B}
    (hf : IsComulMap R A B f) (hbij : Function.Bijective f) :
    CoalgebraStruct.counit ∘ₗ f = CoalgebraStruct.counit := by
  let e : A ≃ₗ[R] B := LinearEquiv.ofBijective f hbij
  let ε' : B →ₗ[R] R := CoalgebraStruct.counit (R := R) ∘ₗ e.symm.toLinearMap
  have hε'_f (a : A) : ε' (f a) = CoalgebraStruct.counit (R := R) a := by
    change CoalgebraStruct.counit (R := R) (e.symm (e a)) = CoalgebraStruct.counit (R := R) a
    rw [e.symm_apply_apply]
  have h_r_comul (a : A) :
      ε'.rTensor B (CoalgebraStruct.comul (f a)) = (1 : R) ⊗ₜ[R] f a := by
    rw [← hf.map_comul a, ← LinearMap.comp_apply, LinearMap.rTensor_comp_map]
    have h1 : ε' ∘ₗ f = CoalgebraStruct.counit (R := R) := LinearMap.ext hε'_f
    rw [h1, ← LinearMap.lTensor_comp_rTensor]
    change (LinearMap.lTensor R f) (CoalgebraStruct.counit.rTensor A (CoalgebraStruct.comul a)) =
      (1 : R) ⊗ₜ[R] f a
    rw [_root_.Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul]
  have h_eq (z : B ⊗[R] B) :
      (_root_.TensorProduct.rid R R).toLinearMap
          ((CoalgebraStruct.counit (R := R) (A := B)).lTensor R (ε'.rTensor B z)) =
        (_root_.TensorProduct.lid R R).toLinearMap
          (ε'.rTensor R ((CoalgebraStruct.counit (R := R) (A := B)).lTensor B z)) := by
    induction z using _root_.TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul b₁ b₂ =>
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
        _root_.TensorProduct.lid_tmul, _root_.TensorProduct.rid_tmul, smul_eq_mul, mul_comm]
  ext a
  have h1 := h_eq (CoalgebraStruct.comul (R := R) (f a))
  have hL : (_root_.TensorProduct.rid R R).toLinearMap
      ((CoalgebraStruct.counit (R := R) (A := B)).lTensor R
        (ε'.rTensor B (CoalgebraStruct.comul (f a)))) =
      CoalgebraStruct.counit (R := R) (f a) := by
    rw [h_r_comul a, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
      _root_.TensorProduct.rid_tmul,
      smul_eq_mul, mul_one]
  have hR : (_root_.TensorProduct.lid R R).toLinearMap
      (ε'.rTensor R ((CoalgebraStruct.counit (R := R) (A := B)).lTensor B
        (CoalgebraStruct.comul (f a)))) =
      CoalgebraStruct.counit (R := R) a := by
    rw [_root_.Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
      _root_.TensorProduct.lid_tmul, smul_eq_mul, mul_one]
    exact hε'_f a
  exact hL.symm.trans (h1.trans hR)

end BijectiveCounit

end PaperLib.Coalgebra

namespace PaperLib.CoalgEquiv

/-- Promote a bijective `R`-linear comultiplication map `f : A →ₗ[R] B` between `R`-coalgebras to
a `CoalgEquiv R A B`. -/
@[expose]
noncomputable def ofBijectiveIsComulMap {R A B : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [_root_.Coalgebra R A]
    [AddCommMonoid B] [Module R B] [_root_.Coalgebra R B]
    (f : A →ₗ[R] B) (hf : PaperLib.Coalgebra.IsComulMap R A B f) (hbij : Function.Bijective f) :
    A ≃ₗc[R] B :=
  _root_.CoalgEquiv.ofBijective
    (f := ⟨f, hf.counit_comp_of_bijective hbij, (PaperLib.Coalgebra.isComulMap_iff f).mp hf⟩) hbij

/-- Forward evaluation of `PaperLib.CoalgEquiv.ofBijectiveIsComulMap`. -/
@[simp, grind =]
theorem coe_ofBijectiveIsComulMap {R A B : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [_root_.Coalgebra R A]
    [AddCommMonoid B] [Module R B] [_root_.Coalgebra R B]
    (f : A →ₗ[R] B) (hf : PaperLib.Coalgebra.IsComulMap R A B f) (hbij : Function.Bijective f) :
    (ofBijectiveIsComulMap f hf hbij : A → B) = f := rfl

end PaperLib.CoalgEquiv

/-! ### 2. Right module coalgebras, equivariant morphisms, and canonical wrappers -/

namespace PaperLib.Bialgebra

section RightActionMaps

variable (R H X Y : Type*) [CommSemiring R] [Semiring H] [Algebra R H]
  [AddCommMonoid X] [Module R X] [Module Hᵐᵒᵖ X] [IsScalarTower R Hᵐᵒᵖ X]

/-- Right action contraction `X ⊗[R] H →ₗ[R] X` sending `x ⊗ₜ h` to `MulOpposite.op h • x`. -/
@[expose]
noncomputable def rightActMap : X ⊗[R] H →ₗ[R] X :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R (fun x h ↦ MulOpposite.op h • x)
    (fun _ _ _ ↦ smul_add _ _ _)
    (fun r x h ↦ by
      have hr (y : X) : r • y = MulOpposite.op (algebraMap R H r) • y := by
        simp [Algebra.algebraMap_eq_smul_one, smul_assoc]
      rw [hr x, ← mul_smul, ← MulOpposite.op_mul, Algebra.commutes, MulOpposite.op_mul,
        mul_smul, ← hr])
    (fun _ _ _ ↦ by rw [MulOpposite.op_add, add_smul])
    (fun _ _ _ ↦ by rw [MulOpposite.op_smul, smul_assoc])

/-- Definitional equation for `PaperLib.Bialgebra.rightActMap`. -/
theorem rightActMap_def : rightActMap R H X =
    _root_.TensorProduct.lift (LinearMap.mk₂ R (fun x h ↦ MulOpposite.op h • x)
      (fun _ _ _ ↦ smul_add _ _ _)
      (fun r x h ↦ by
        have hr (y : X) : r • y = MulOpposite.op (algebraMap R H r) • y := by
          simp [Algebra.algebraMap_eq_smul_one, smul_assoc]
        rw [hr x, ← mul_smul, ← MulOpposite.op_mul, Algebra.commutes, MulOpposite.op_mul,
          mul_smul, ← hr])
      (fun _ _ _ ↦ by rw [MulOpposite.op_add, add_smul])
      (fun _ _ _ ↦ by rw [MulOpposite.op_smul, smul_assoc])) := rfl

/-- Evaluation of `PaperLib.Bialgebra.rightActMap` on a pure tensor `x ⊗ₜ h`. -/
@[simp, grind =]
theorem rightActMap_tmul (x : X) (h : H) :
    rightActMap R H X (x ⊗ₜ[R] h) = MulOpposite.op h • x := rfl

variable [AddCommMonoid Y] [Module R Y] [Module Hᵐᵒᵖ Y] [IsScalarTower R Hᵐᵒᵖ Y]

/-- Tensor-pair right action `(X ⊗[R] Y) ⊗[R] (H ⊗[R] H) →ₗ[R] X ⊗[R] Y` sending
`(x ⊗ₜ y) ⊗ₜ (h₁ ⊗ₜ h₂)` to `(MulOpposite.op h₁ • x) ⊗ₜ (MulOpposite.op h₂ • y)`. -/
@[expose]
noncomputable def pairRightAction : (X ⊗[R] Y) ⊗[R] (H ⊗[R] H) →ₗ[R] X ⊗[R] Y :=
  _root_.TensorProduct.map (rightActMap R H X) (rightActMap R H Y) ∘ₗ
    (_root_.TensorProduct.tensorTensorTensorComm R X Y H H).toLinearMap

/-- Definitional equation for `PaperLib.Bialgebra.pairRightAction`. -/
theorem pairRightAction_def : pairRightAction R H X Y =
    _root_.TensorProduct.map (rightActMap R H X) (rightActMap R H Y) ∘ₗ
      (_root_.TensorProduct.tensorTensorTensorComm R X Y H H).toLinearMap := rfl

/-- Evaluation of `PaperLib.Bialgebra.pairRightAction` on pure tensors `(x ⊗ₜ y) ⊗ₜ (h₁ ⊗ₜ h₂)`. -/
@[simp, grind =]
theorem pairRightAction_tmul (x : X) (y : Y) (h₁ h₂ : H) :
    pairRightAction R H X Y ((x ⊗ₜ[R] y) ⊗ₜ[R] (h₁ ⊗ₜ[R] h₂)) =
      (MulOpposite.op h₁ • x) ⊗ₜ[R] (MulOpposite.op h₂ • y) := rfl

end RightActionMaps

section RightModuleCoalgebraClasses

/-- Compatibility of a right `H`-module structure with the comultiplication of an `R`-coalgebra `X`:
`comul (op h • x) = pairRightAction R H X X (comul x ⊗ₜ comul h)`. -/
class IsActionComulCompatible (R H X : Type*) [CommSemiring R] [Semiring H] [_root_.Bialgebra R H]
    [AddCommMonoid X] [Module R X] [_root_.Coalgebra R X] [Module Hᵐᵒᵖ X] [IsScalarTower R Hᵐᵒᵖ X] :
    Prop where
  /-- Comultiplication intertwines the right `H`-action with the tensor-pair right action. -/
  comul_op_smul : ∀ (x : X) (h : H),
    CoalgebraStruct.comul (R := R) (MulOpposite.op h • x) =
      pairRightAction R H X X (CoalgebraStruct.comul (R := R) x ⊗ₜ[R] CoalgebraStruct.comul (R :=
        R) h)

/-- A right `H`-module coalgebra over a bialgebra `H`: a right `H`-module `X` equipped with an
`R`-coalgebra structure whose comultiplication and counit respect the right `H`-action. -/
class IsRightModuleCoalgebra (R H X : Type*) [CommSemiring R] [Semiring H] [_root_.Bialgebra R H]
    [AddCommMonoid X] [Module R X] [_root_.Coalgebra R X] [Module Hᵐᵒᵖ X] [IsScalarTower R Hᵐᵒᵖ X] :
    Prop extends IsActionComulCompatible R H X where
  /-- Counit preserves the right `H`-action via multiplication in `R`. -/
  counit_op_smul : ∀ (x : X) (h : H),
    CoalgebraStruct.counit (R := R) (MulOpposite.op h • x) =
      CoalgebraStruct.counit (R := R) x * CoalgebraStruct.counit (R := R) h

section ClassAPI

variable {R H X : Type*} [CommSemiring R] [Semiring H] [_root_.Bialgebra R H]
  [AddCommMonoid X] [Module R X] [_root_.Coalgebra R X] [Module Hᵐᵒᵖ X] [IsScalarTower R Hᵐᵒᵖ X]

/-- Definitional equivalence for `PaperLib.Bialgebra.IsActionComulCompatible`. -/
theorem isActionComulCompatible_def :
    IsActionComulCompatible R H X ↔
      ∀ (x : X) (h : H),
        CoalgebraStruct.comul (R := R) (MulOpposite.op h • x) =
          pairRightAction R H X X
            (CoalgebraStruct.comul (R := R) x ⊗ₜ[R] CoalgebraStruct.comul (R := R) h) :=
  ⟨fun h ↦ h.comul_op_smul, fun h ↦ ⟨h⟩⟩

/-- Characterization of `PaperLib.Bialgebra.IsActionComulCompatible`. -/
@[grind =]
theorem isActionComulCompatible_iff :
    IsActionComulCompatible R H X ↔
      ∀ (x : X) (h : H),
        CoalgebraStruct.comul (R := R) (MulOpposite.op h • x) =
          pairRightAction R H X X
            (CoalgebraStruct.comul (R := R) x ⊗ₜ[R] CoalgebraStruct.comul (R := R) h) :=
  isActionComulCompatible_def

/-- Sweedler sum expansion of `IsActionComulCompatible.comul_op_smul` along representations of
`comul x` and `comul h`. -/
theorem IsActionComulCompatible.comul_op_smul_sum [IsActionComulCompatible R H X]
    {x : X} {h : H} {ι κ : Type*} (rx : _root_.Coalgebra.Repr R x ι)
      (rh : _root_.Coalgebra.Repr R h κ) :
    CoalgebraStruct.comul (R := R) (MulOpposite.op h • x) =
      ∑ i ∈ rx.index, ∑ j ∈ rh.index,
        (MulOpposite.op (rh.left j) • rx.left i) ⊗ₜ[R]
          (MulOpposite.op (rh.right j) • rx.right i) := by
  rw [IsActionComulCompatible.comul_op_smul, ← rx.eq, ← rh.eq, _root_.TensorProduct.sum_tmul,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact pairRightAction_tmul R H X X (rx.left i) (rx.right i) (rh.left j) (rh.right j)

/-- Under `IsActionComulCompatible R H X`, the contraction `rightActMap R H X` satisfies
`PaperLib.Coalgebra.IsComulMap`. -/
theorem isComulMap_rightActMap [IsActionComulCompatible R H X] :
    PaperLib.Coalgebra.IsComulMap R (X ⊗[R] H) X (rightActMap R H X) := by
  rw [PaperLib.Coalgebra.isComulMap_iff]
  apply _root_.TensorProduct.ext'
  intro x h
  change _root_.TensorProduct.map (rightActMap R H X) (rightActMap R H X)
      (CoalgebraStruct.comul (R := R) (x ⊗ₜ[R] h)) =
    CoalgebraStruct.comul (R := R) (rightActMap R H X (x ⊗ₜ[R] h))
  rw [rightActMap_tmul, IsActionComulCompatible.comul_op_smul, _root_.TensorProduct.comul_tmul]
  change _root_.TensorProduct.map (rightActMap R H X) (rightActMap R H X)
    (_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm R R R R X X H H
      (CoalgebraStruct.comul (R := R) x ⊗ₜ[R] CoalgebraStruct.comul (R := R) h)) = _
  rw [_root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
  rfl

/-- Definitional equivalence for `PaperLib.Bialgebra.IsRightModuleCoalgebra`. -/
theorem isRightModuleCoalgebra_def :
    IsRightModuleCoalgebra R H X ↔
      IsActionComulCompatible R H X ∧
        ∀ (x : X) (h : H),
          CoalgebraStruct.counit (R := R) (MulOpposite.op h • x) =
            CoalgebraStruct.counit (R := R) x * CoalgebraStruct.counit (R := R) h :=
  ⟨fun h ↦ ⟨h.toIsActionComulCompatible, h.counit_op_smul⟩,
   fun ⟨h₁, h₂⟩ ↦ { toIsActionComulCompatible := h₁, counit_op_smul := h₂ }⟩

/-- Characterization of `PaperLib.Bialgebra.IsRightModuleCoalgebra`. -/
@[grind =]
theorem isRightModuleCoalgebra_iff :
    IsRightModuleCoalgebra R H X ↔
      (∀ (x : X) (h : H),
        CoalgebraStruct.comul (R := R) (MulOpposite.op h • x) =
          pairRightAction R H X X
            (CoalgebraStruct.comul (R := R) x ⊗ₜ[R] CoalgebraStruct.comul (R := R) h)) ∧
      (∀ (x : X) (h : H),
        CoalgebraStruct.counit (R := R) (MulOpposite.op h • x) =
          CoalgebraStruct.counit (R := R) x * CoalgebraStruct.counit (R := R) h) :=
  ⟨fun h ↦ ⟨h.comul_op_smul, h.counit_op_smul⟩,
   fun ⟨h₁, h₂⟩ ↦ { comul_op_smul := h₁, counit_op_smul := h₂ }⟩

variable (R H X) in
/-- The right action `X ⊗[R] H →ₗc[R] X` of a right `H`-module coalgebra `X` as a bundled
coalgebra homomorphism. -/
@[expose]
noncomputable def rightActCoalgHom [IsRightModuleCoalgebra R H X] : X ⊗[R] H →ₗc[R] X where
  toLinearMap := rightActMap R H X
  counit_comp := _root_.TensorProduct.ext' fun x h ↦ by
    simp [IsRightModuleCoalgebra.counit_op_smul, mul_comm]
  map_comp_comul := (PaperLib.Coalgebra.isComulMap_iff _).mp isComulMap_rightActMap

/-- Forward evaluation of `PaperLib.Bialgebra.rightActCoalgHom` on a pure tensor `x ⊗ₜ h`. -/
@[simp, grind =]
theorem rightActCoalgHom_tmul [IsRightModuleCoalgebra R H X] (x : X) (h : H) :
    rightActCoalgHom R H X (x ⊗ₜ[R] h) = MulOpposite.op h • x := rfl

end ClassAPI

end RightModuleCoalgebraClasses

section RightModCoalgHom

/-- Bundled equivariant coalgebra morphism between right `H`-module coalgebras `X` and `Y`. -/
@[ext]
structure RightModCoalgHom (R H X Y : Type*) [CommSemiring R] [Semiring H] [Algebra R H]
    [AddCommMonoid X] [Module R X] [CoalgebraStruct R X] [Module Hᵐᵒᵖ X]
    [AddCommMonoid Y] [Module R Y] [CoalgebraStruct R Y] [Module Hᵐᵒᵖ Y]
    extends X →ₗc[R] Y where
  /-- Equivariance with respect to the right `H`-action. -/
  map_op_smul' : ∀ (h : H) (x : X),
    toCoalgHom (MulOpposite.op h • x) = MulOpposite.op h • toCoalgHom x

namespace RightModCoalgHom

variable {R H X Y Z W : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
  [AddCommMonoid X] [Module R X] [CoalgebraStruct R X] [Module Hᵐᵒᵖ X]
  [AddCommMonoid Y] [Module R Y] [CoalgebraStruct R Y] [Module Hᵐᵒᵖ Y]
  [AddCommMonoid Z] [Module R Z] [CoalgebraStruct R Z] [Module Hᵐᵒᵖ Z]
  [AddCommMonoid W] [Module R W] [CoalgebraStruct R W] [Module Hᵐᵒᵖ W]

/-- `FunLike` instance on `PaperLib.Bialgebra.RightModCoalgHom`. -/
instance instFunLike : FunLike (RightModCoalgHom R H X Y) X Y where
  coe f := f.toCoalgHom
  coe_injective f g h := by
    cases f; cases g; congr; exact CoalgHom.ext (congr_fun h)

/-- `CoalgHomClass` instance on `PaperLib.Bialgebra.RightModCoalgHom`. -/
instance instCoalgHomClass : CoalgHomClass (RightModCoalgHom R H X Y) R X Y where
  map_add f := f.toCoalgHom.map_add
  map_smulₛₗ f := f.toCoalgHom.map_smul
  counit_comp f := f.toCoalgHom.counit_comp
  map_comp_comul f := f.toCoalgHom.map_comp_comul

/-- `MulActionHomClass` instance over `Hᵐᵒᵖ` on `PaperLib.Bialgebra.RightModCoalgHom`. -/
instance instMulActionHomClassOp :
    MulActionHomClass (RightModCoalgHom R H X Y) Hᵐᵒᵖ X Y where
  map_smulₛₗ f c x := f.map_op_smul' c.unop x

/-- Coercion of `f.toCoalgHom` agrees with `f`. -/
@[simp, grind =] theorem coe_toCoalgHom (f : RightModCoalgHom R H X Y) : ⇑f.toCoalgHom = f := rfl

/-- Evaluation of `f.toCoalgHom` at `x` equals `f x`. -/
@[simp, grind =] theorem toCoalgHom_apply (f : RightModCoalgHom R H X Y) (x : X) :
    f.toCoalgHom x = f x := rfl

/-- Equivariance of `RightModCoalgHom` under the right `H`-action. -/
@[grind =] theorem map_op_smul (f : RightModCoalgHom R H X Y) (h : H) (x : X) :
    f (MulOpposite.op h • x) = MulOpposite.op h • f x := f.map_op_smul' h x

variable (R H X) in
/-- Identity morphism of a right `H`-module coalgebra. -/
@[expose]
def id : RightModCoalgHom R H X X where
  toCoalgHom := CoalgHom.id R X
  map_op_smul' _ _ := rfl

/-- Evaluation of `RightModCoalgHom.id` at `x` returns `x`. -/
@[simp, grind =] theorem id_apply (x : X) : id R H X x = x := rfl

/-- Underlying `CoalgHom` of `RightModCoalgHom.id` is `CoalgHom.id`. -/
@[simp] theorem toCoalgHom_id : (id R H X).toCoalgHom = CoalgHom.id R X := rfl

/-- Composition of two `RightModCoalgHom` morphisms. -/
@[expose]
def comp (g : RightModCoalgHom R H Y Z) (f : RightModCoalgHom R H X Y) :
    RightModCoalgHom R H X Z where
  toCoalgHom := g.toCoalgHom.comp f.toCoalgHom
  map_op_smul' h x := by simp

/-- Evaluation of `g.comp f` at `x` equals `g (f x)`. -/
@[simp, grind =] theorem comp_apply (g : RightModCoalgHom R H Y Z)
    (f : RightModCoalgHom R H X Y) (x : X) : g.comp f x = g (f x) := rfl

/-- Underlying `CoalgHom` of `g.comp f` is `g.toCoalgHom.comp f.toCoalgHom`. -/
@[simp] theorem toCoalgHom_comp (g : RightModCoalgHom R H Y Z) (f : RightModCoalgHom R H X Y) :
    (g.comp f).toCoalgHom = g.toCoalgHom.comp f.toCoalgHom := rfl

/-- Left identity law for composition of `RightModCoalgHom`. -/
@[simp] theorem id_comp (f : RightModCoalgHom R H X Y) : (id R H Y).comp f = f := by ext x; rfl

/-- Right identity law for composition of `RightModCoalgHom`. -/
@[simp] theorem comp_id (f : RightModCoalgHom R H X Y) : f.comp (id R H X) = f := by ext x; rfl

/-- Associativity of composition of `RightModCoalgHom`. -/
@[simp] theorem comp_assoc (h : RightModCoalgHom R H Z W) (g : RightModCoalgHom R H Y Z)
    (f : RightModCoalgHom R H X Y) : (h.comp g).comp f = h.comp (g.comp f) := rfl

end RightModCoalgHom

/-- Bundled equivariant coalgebra equivalence between right `H`-module coalgebras `X` and `Y`. -/
@[ext]
structure RightModCoalgEquiv (R H X Y : Type*) [CommSemiring R] [Semiring H] [Algebra R H]
    [AddCommMonoid X] [Module R X] [CoalgebraStruct R X] [Module Hᵐᵒᵖ X]
    [AddCommMonoid Y] [Module R Y] [CoalgebraStruct R Y] [Module Hᵐᵒᵖ Y]
    extends X ≃ₗc[R] Y where
  /-- Equivariance of the forward equivalence with respect to the right `H`-action. -/
  map_op_smul' : ∀ (h : H) (x : X),
    toCoalgEquiv (MulOpposite.op h • x) = MulOpposite.op h • toCoalgEquiv x

namespace RightModCoalgEquiv

variable {R H X Y Z : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
  [AddCommMonoid X] [Module R X] [CoalgebraStruct R X] [Module Hᵐᵒᵖ X]
  [AddCommMonoid Y] [Module R Y] [CoalgebraStruct R Y] [Module Hᵐᵒᵖ Y]
  [AddCommMonoid Z] [Module R Z] [CoalgebraStruct R Z] [Module Hᵐᵒᵖ Z]

/-- `EquivLike` instance on `PaperLib.Bialgebra.RightModCoalgEquiv`. -/
instance instEquivLike : EquivLike (RightModCoalgEquiv R H X Y) X Y where
  coe e := e.toCoalgEquiv
  inv e := e.toCoalgEquiv.symm
  left_inv e := e.toCoalgEquiv.left_inv
  right_inv e := e.toCoalgEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact _root_.CoalgEquiv.ext (congr_fun h)

/-- `CoalgEquivClass` instance on `PaperLib.Bialgebra.RightModCoalgEquiv`. -/
instance instCoalgEquivClass : CoalgEquivClass (RightModCoalgEquiv R H X Y) R X Y where
  map_add e := e.toCoalgEquiv.map_add
  map_smulₛₗ e := e.toCoalgEquiv.map_smul
  counit_comp e := e.toCoalgEquiv.counit_comp
  map_comp_comul e := e.toCoalgEquiv.map_comp_comul

/-- `MulActionHomClass` instance over `Hᵐᵒᵖ` on `PaperLib.Bialgebra.RightModCoalgEquiv`. -/
instance instMulActionHomClassOp :
    MulActionHomClass (RightModCoalgEquiv R H X Y) Hᵐᵒᵖ X Y where
  map_smulₛₗ e c x := e.map_op_smul' c.unop x

/-- Coercion of `e.toCoalgEquiv` agrees with `e`. -/
@[simp, grind =] theorem coe_toCoalgEquiv (e : RightModCoalgEquiv R H X Y) :
    ⇑e.toCoalgEquiv = e := rfl

/-- Evaluation of `e.toCoalgEquiv` at `x` equals `e x`. -/
@[simp, grind =] theorem toCoalgEquiv_apply (e : RightModCoalgEquiv R H X Y) (x : X) :
    e.toCoalgEquiv x = e x := rfl

/-- Underlying forward `RightModCoalgHom` of `e : RightModCoalgEquiv R H X Y`. -/
@[expose]
def toHom (e : RightModCoalgEquiv R H X Y) : RightModCoalgHom R H X Y where
  toCoalgHom := e.toCoalgEquiv.toCoalgHom
  map_op_smul' := e.map_op_smul'

/-- Evaluation of `e.toHom` at `x` equals `e x`. -/
@[simp, grind =] theorem toHom_apply (e : RightModCoalgEquiv R H X Y) (x : X) :
    e.toHom x = e x := rfl

/-- Equivariance of `RightModCoalgEquiv` under the right `H`-action. -/
@[grind =] theorem map_op_smul (e : RightModCoalgEquiv R H X Y) (h : H) (x : X) :
    e (MulOpposite.op h • x) = MulOpposite.op h • e x := e.map_op_smul' h x

variable (R H X) in
/-- Reflexive identity equivalence of a right `H`-module coalgebra. -/
@[expose]
def refl : RightModCoalgEquiv R H X X where
  toCoalgEquiv := _root_.CoalgEquiv.refl R X
  map_op_smul' _ _ := rfl

/-- Evaluation of `RightModCoalgEquiv.refl` at `x` returns `x`. -/
@[simp, grind =] theorem refl_apply (x : X) : refl R H X x = x := rfl

/-- Inverse equivalence of a `RightModCoalgEquiv`. -/
@[expose, symm]
def symm (e : RightModCoalgEquiv R H X Y) : RightModCoalgEquiv R H Y X where
  toCoalgEquiv := e.toCoalgEquiv.symm
  map_op_smul' h y := e.toCoalgEquiv.injective <| by
    change e.toCoalgEquiv (e.toCoalgEquiv.symm (MulOpposite.op h • y)) =
      e.toCoalgEquiv (MulOpposite.op h • e.toCoalgEquiv.symm y)
    rw [e.toCoalgEquiv.apply_symm_apply, e.map_op_smul', e.toCoalgEquiv.apply_symm_apply]

/-- Underlying `CoalgEquiv` of `e.symm` is `e.toCoalgEquiv.symm`. -/
@[simp] theorem symm_toCoalgEquiv (e : RightModCoalgEquiv R H X Y) :
    e.symm.toCoalgEquiv = e.toCoalgEquiv.symm := rfl

/-- Left inverse cancellation for `RightModCoalgEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : RightModCoalgEquiv R H X Y) (x : X) :
    e.symm (e x) = x := e.toCoalgEquiv.symm_apply_apply x

/-- Right inverse cancellation for `RightModCoalgEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : RightModCoalgEquiv R H X Y) (y : Y) :
    e (e.symm y) = y := e.toCoalgEquiv.apply_symm_apply y

/-- Transitive composition of two `RightModCoalgEquiv` equivalences. -/
@[expose, trans]
def trans (e₁ : RightModCoalgEquiv R H X Y) (e₂ : RightModCoalgEquiv R H Y Z) :
    RightModCoalgEquiv R H X Z where
  toCoalgEquiv := e₁.toCoalgEquiv.trans e₂.toCoalgEquiv
  map_op_smul' h x := by simp

/-- Evaluation of `e₁.trans e₂` at `x` equals `e₂ (e₁ x)`. -/
@[simp, grind =] theorem trans_apply (e₁ : RightModCoalgEquiv R H X Y)
    (e₂ : RightModCoalgEquiv R H Y Z) (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Promote a bijective `RightModCoalgHom` to a `RightModCoalgEquiv`. -/
@[expose]
noncomputable def ofBijective (f : RightModCoalgHom R H X Y) (hf : Function.Bijective f) :
    RightModCoalgEquiv R H X Y where
  toCoalgEquiv := _root_.CoalgEquiv.ofBijective (f := f.toCoalgHom) hf
  map_op_smul' h x := f.map_op_smul h x

/-- Forward evaluation of `RightModCoalgEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : RightModCoalgHom R H X Y)
    (hf : Function.Bijective f) (x : X) : ofBijective f hf x = f x := rfl

end RightModCoalgEquiv

end RightModCoalgHom

section Wrappers

/-! #### Type wrapper 1: `PaperLib.Bialgebra.TrivialRightModule` -/

/-- Dedicated carrier wrapping an `R`-coalgebra `X` with the trivial right `H`-module action
`MulOpposite.op h • x = counit h • x` induced by the counit of `H`. -/
@[ext]
structure TrivialRightModule (R H X : Type*) where ofVal ::
  /-- Underlying element in `X`. -/
  val : X

namespace TrivialRightModule

section Basic

variable (R H X : Type*)

/-- Canonical equivalence `TrivialRightModule R H X ≃ X`. -/
@[expose]
def equiv : TrivialRightModule R H X ≃ X where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `TrivialRightModule.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : TrivialRightModule R H X) :
    equiv R H X x = x.val := rfl

/-- Inverse evaluation of `TrivialRightModule.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv R H X).symm x = ofVal x := rfl

end Basic

section AddCommMonoid

variable {R H X : Type*} [AddCommMonoid X]
instance instAddCommMonoid : AddCommMonoid (TrivialRightModule R H X) where
  zero := ofVal 0
  add x y := ofVal (x.val + y.val)
  nsmul n x := ofVal (n • x.val)
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_smul ℕ _
  nsmul_succ n a := by ext; exact succ_nsmul _ n
  add_comm a b := by ext; exact add_comm _ _

/-- `val` of `0` in `TrivialRightModule`. -/
@[simp, grind =] theorem val_zero : (0 : TrivialRightModule R H X).val = 0 := rfl

/-- `val` of `x + y` in `TrivialRightModule`. -/
@[simp, grind =] theorem val_add (x y : TrivialRightModule R H X) :
    (x + y).val = x.val + y.val := rfl

/-- `val` of `n • x` in `TrivialRightModule`. -/
@[simp, grind =] theorem val_nsmul (n : ℕ) (x : TrivialRightModule R H X) :
    (n • x).val = n • x.val := rfl

end AddCommMonoid

section ModuleAndCoalgebra

variable {R H X : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]
instance instModule : Module R (TrivialRightModule R H X) where
  smul r x := ofVal (r • x.val)
  one_smul x := by ext; exact one_smul R _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r _ _
  add_smul r s x := by ext; exact add_smul r s _
  zero_smul x := by ext; exact zero_smul R _

/-- `val` of `r • x` in `TrivialRightModule`. -/
@[simp, grind =] theorem val_smul (r : R) (x : TrivialRightModule R H X) :
    (r • x).val = r • x.val := rfl

variable (R H X) in
/-- `R`-linear equivalence `TrivialRightModule R H X ≃ₗ[R] X`. -/
@[expose]
def linearEquiv : TrivialRightModule R H X ≃ₗ[R] X where
  toFun := val
  invFun := ofVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `TrivialRightModule.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_apply (x : TrivialRightModule R H X) :
    linearEquiv R H X x = x.val := rfl

/-- Inverse evaluation of `TrivialRightModule.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_symm_apply (x : X) :
    (linearEquiv R H X).symm x = ofVal x := rfl

section RightModule

variable [Semiring H] [_root_.Bialgebra R H]

/-- Right `H`-module structure on `TrivialRightModule R H X` via
`op h • x = ofVal (ε h • x.val)`. -/
noncomputable instance instModuleOp : Module Hᵐᵒᵖ (TrivialRightModule R H X) :=
  Module.compHom (TrivialRightModule R H X)
    ({ toFun := fun c : Hᵐᵒᵖ ↦ CoalgebraStruct.counit (R := R) c.unop • LinearMap.id
       map_one' := by ext x; simp
       map_mul' := fun a b ↦ by
         ext x
         change (CoalgebraStruct.counit (R := R) (b.unop * a.unop)) • x.val =
           CoalgebraStruct.counit (R := R) a.unop • CoalgebraStruct.counit (R := R) b.unop • x.val
         rw [_root_.Bialgebra.counit_mul, mul_comm, mul_smul]
       map_zero' := by ext x; simp
       map_add' := fun a b ↦ by ext x; simp [add_smul] } :
      Hᵐᵒᵖ →+* Module.End R (TrivialRightModule R H X))

/-- Evaluation of the trivial right `H`-action on `TrivialRightModule R H X`. -/
@[simp, grind =] theorem op_smul_apply (h : H) (x : TrivialRightModule R H X) :
    MulOpposite.op h • x = ofVal (CoalgebraStruct.counit (R := R) h • x.val) := rfl

instance instIsScalarTowerOp : IsScalarTower R Hᵐᵒᵖ (TrivialRightModule R H X) :=
  ⟨fun r c x ↦ by
    obtain ⟨h, rfl⟩ := MulOpposite.op_surjective c
    rw [← MulOpposite.op_smul]; ext
    change CoalgebraStruct.counit (R := R) (r • h) • x.val =
      r • (CoalgebraStruct.counit (R := R) h • x.val)
    rw [LinearMap.map_smul, smul_eq_mul, smul_smul, mul_comm]⟩

end RightModule

variable [_root_.Coalgebra R X]

/-- Coalgebra structure on `TrivialRightModule R H X` transferred from `X`. -/
noncomputable instance instCoalgebra : _root_.Coalgebra R (TrivialRightModule R H X) :=
  (linearEquiv R H X).coalgebra R

variable (R H X) in
/-- `R`-coalgebra equivalence `TrivialRightModule R H X ≃ₗc[R] X`. -/
@[expose]
noncomputable def coalgEquiv : TrivialRightModule R H X ≃ₗc[R] X where
  toLinearEquiv := linearEquiv R H X
  counit_comp := by ext; rfl
  map_comp_comul := by
    ext x
    change _root_.TensorProduct.map (linearEquiv R H X).toLinearMap
        (linearEquiv R H X).toLinearMap
        (_root_.TensorProduct.map (linearEquiv R H X).symm.toLinearMap
          (linearEquiv R H X).symm.toLinearMap (CoalgebraStruct.comul x.val)) =
      CoalgebraStruct.comul x.val
    rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]; simp

/-- Forward evaluation of `TrivialRightModule.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_apply (x : TrivialRightModule R H X) :
    coalgEquiv R H X x = x.val := rfl

/-- Inverse evaluation of `TrivialRightModule.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_symm_apply (x : X) :
    (coalgEquiv R H X).symm x = ofVal x := rfl

/-- Comultiplication on `TrivialRightModule R H X` matches `X`. -/
@[simp, grind =] theorem comul_ofVal (x : X) :
    CoalgebraStruct.comul (R := R) (ofVal x : TrivialRightModule R H X) =
      _root_.TensorProduct.map (linearEquiv R H X).symm.toLinearMap
        (linearEquiv R H X).symm.toLinearMap (CoalgebraStruct.comul (R := R) x) := rfl

/-- Counit on `TrivialRightModule R H X` matches `X`. -/
@[simp, grind =] theorem counit_ofVal (x : X) :
    CoalgebraStruct.counit (R := R) (ofVal x : TrivialRightModule R H X) =
      CoalgebraStruct.counit (R := R) x := rfl

variable [Semiring H] [_root_.Bialgebra R H]

/-- Every `R`-coalgebra `X` with the counit-induced trivial right `H`-action is a right
`H`-module coalgebra. -/
noncomputable instance instIsRightModuleCoalgebra :
    IsRightModuleCoalgebra R H (TrivialRightModule R H X) where
  comul_op_smul x h := by
    have hsmul : MulOpposite.op h • x = CoalgebraStruct.counit (R := R) h • x := by ext; rfl
    rw [hsmul, LinearMap.map_smul]
    have h_pair (z : TrivialRightModule R H X ⊗[R] TrivialRightModule R H X) (w : H ⊗[R] H) :
        pairRightAction R H (TrivialRightModule R H X) (TrivialRightModule R H X) (z ⊗ₜ[R] w) =
          (CoalgebraStruct.counit (R := R) (A := H ⊗[R] H) w) • z := by
      induction z using _root_.TensorProduct.inductionOn with
      | add a b ha hb =>
        simp only [_root_.TensorProduct.add_tmul, map_add, smul_add] at ha hb ⊢; rw [ha, hb]
      | tmul x₁ x₂ =>
        induction w using _root_.TensorProduct.inductionOn with
        | add u v hu hv =>
          simp only [_root_.TensorProduct.tmul_add, map_add, add_smul] at hu hv ⊢; rw [hu, hv]
        | tmul h₁ h₂ =>
          rw [pairRightAction_tmul, op_smul_apply, op_smul_apply]
          have hs1 : ofVal (CoalgebraStruct.counit (R := R) h₁ • x₁.val) =
              CoalgebraStruct.counit (R := R) h₁ • x₁ := rfl
          have hs2 : ofVal (CoalgebraStruct.counit (R := R) h₂ • x₂.val) =
              CoalgebraStruct.counit (R := R) h₂ • x₂ := rfl
          rw [hs1, hs2, _root_.TensorProduct.smul_tmul, smul_smul, _root_.TensorProduct.counit_tmul,
            smul_eq_mul, mul_comm, _root_.TensorProduct.tmul_smul]
    rw [h_pair]
    have hc : CoalgebraStruct.counit (R := R) (A := H ⊗[R] H) (CoalgebraStruct.comul h) =
        CoalgebraStruct.counit (R := R) h := by
      have h1 := congrArg (CoalgebraStruct.counit (R :=
        R) ∘ₗ (_root_.TensorProduct.lid R H).toLinearMap)
        (_root_.Coalgebra.rTensor_counit_comul (R := R) h)
      have h2 : ∀ w : H ⊗[R] H,
          (CoalgebraStruct.counit (R := R) ∘ₗ (_root_.TensorProduct.lid R H).toLinearMap)
            ((CoalgebraStruct.counit (R := R) (A := H)).rTensor H w) =
          CoalgebraStruct.counit (R := R) (A := H ⊗[R] H) w := by
        intro w
        induction w using _root_.TensorProduct.inductionOn with
        | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
        | tmul h₁ h₂ =>
          simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
            _root_.TensorProduct.lid_tmul, map_smul, _root_.TensorProduct.counit_tmul,
            smul_eq_mul, mul_comm]
      rw [← h2]; exact h1.trans (by simp)
    rw [hc]
  counit_op_smul x h := by
    rw [op_smul_apply]
    change CoalgebraStruct.counit (R := R) (CoalgebraStruct.counit (R := R) h • x.val) =
      CoalgebraStruct.counit (R := R) x.val * CoalgebraStruct.counit (R := R) h
    rw [LinearMap.map_smul, smul_eq_mul, mul_comm]

end ModuleAndCoalgebra

end TrivialRightModule

/-! #### Type wrapper 2: `PaperLib.Bialgebra.RightReg` -/

/-- Dedicated carrier wrapping an `R`-bialgebra `H` with the regular right `H`-module action
`MulOpposite.op h • x = ofVal (x.val * h)`. -/
@[ext]
structure RightReg (R H : Type*) where ofVal ::
  /-- Underlying element in `H`. -/
  val : H

namespace RightReg

section Basic

variable (R H : Type*)

/-- Canonical equivalence `RightReg R H ≃ H`. -/
@[expose]
def equiv : RightReg R H ≃ H where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `RightReg.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : RightReg R H) : equiv R H x = x.val := rfl

/-- Inverse evaluation of `RightReg.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (h : H) : (equiv R H).symm h = ofVal h := rfl

end Basic

section AddCommMonoid

variable {R H : Type*} [AddCommMonoid H]
instance instAddCommMonoid : AddCommMonoid (RightReg R H) where
  zero := ofVal 0
  add x y := ofVal (x.val + y.val)
  nsmul n x := ofVal (n • x.val)
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_smul ℕ _
  nsmul_succ n a := by ext; exact succ_nsmul _ n
  add_comm a b := by ext; exact add_comm _ _

/-- `val` of `0` in `RightReg`. -/
@[simp, grind =] theorem val_zero : (0 : RightReg R H).val = 0 := rfl

/-- `val` of `x + y` in `RightReg`. -/
@[simp, grind =] theorem val_add (x y : RightReg R H) : (x + y).val = x.val + y.val := rfl

/-- `val` of `n • x` in `RightReg`. -/
@[simp, grind =] theorem val_nsmul (n : ℕ) (x : RightReg R H) : (n • x).val = n • x.val := rfl

end AddCommMonoid

section RightAction

variable {R H : Type*} [Semiring H]

/-- Right `H`-module structure on `RightReg R H` via `op h • x = ofVal (x.val * h)`. -/
instance instModuleOp : Module Hᵐᵒᵖ (RightReg R H) where
  smul c x := ofVal (x.val * c.unop)
  one_smul x := by ext; exact mul_one _
  mul_smul a b x := by ext; exact (mul_assoc _ _ _).symm
  smul_zero a := by ext; exact zero_mul _
  smul_add a x y := by ext; exact add_mul _ _ _
  add_smul a b x := by ext; exact mul_add _ _ _
  zero_smul x := by ext; exact mul_zero _

/-- Evaluation of the regular right `H`-action on `RightReg R H`. -/
@[simp, grind =] theorem op_smul_apply (h : H) (x : RightReg R H) :
    MulOpposite.op h • x = ofVal (x.val * h) := rfl

end RightAction

section ModuleAndCoalgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [_root_.Bialgebra R H]
instance instModule : Module R (RightReg R H) where
  smul r x := ofVal (r • x.val)
  one_smul x := by ext; exact one_smul R _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r _ _
  add_smul r s x := by ext; exact add_smul r s _
  zero_smul x := by ext; exact zero_smul R _

/-- `val` of `r • x` in `RightReg`. -/
@[simp, grind =] theorem val_smul (r : R) (x : RightReg R H) : (r • x).val = r • x.val := rfl

variable (R H) in
/-- `R`-linear equivalence `RightReg R H ≃ₗ[R] H`. -/
@[expose]
def linearEquiv : RightReg R H ≃ₗ[R] H where
  toFun := val
  invFun := ofVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `RightReg.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_apply (x : RightReg R H) : linearEquiv R H x = x.val := rfl

/-- Inverse evaluation of `RightReg.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_symm_apply (h : H) :
    (linearEquiv R H).symm h = ofVal h := rfl

instance instIsScalarTowerOp : IsScalarTower R Hᵐᵒᵖ (RightReg R H) :=
  ⟨fun r c x ↦ by
    obtain ⟨h, rfl⟩ := MulOpposite.op_surjective c
    rw [← MulOpposite.op_smul]; ext
    change x.val * (r • h) = r • (x.val * h)
    rw [Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes r x.val, mul_assoc]⟩

/-- Coalgebra structure on `RightReg R H` transferred from `H`. -/
noncomputable instance instCoalgebra : _root_.Coalgebra R (RightReg R H) :=
  (linearEquiv R H).coalgebra R

variable (R H) in
/-- `R`-coalgebra equivalence `RightReg R H ≃ₗc[R] H`. -/
@[expose]
noncomputable def coalgEquiv : RightReg R H ≃ₗc[R] H where
  toLinearEquiv := linearEquiv R H
  counit_comp := by ext; rfl
  map_comp_comul := by
    ext x
    change _root_.TensorProduct.map (linearEquiv R H).toLinearMap
        (linearEquiv R H).toLinearMap
        (_root_.TensorProduct.map (linearEquiv R H).symm.toLinearMap
          (linearEquiv R H).symm.toLinearMap (CoalgebraStruct.comul x.val)) =
      CoalgebraStruct.comul x.val
    rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]; simp

/-- Forward evaluation of `RightReg.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_apply (x : RightReg R H) : coalgEquiv R H x = x.val := rfl

/-- Inverse evaluation of `RightReg.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_symm_apply (h : H) :
    (coalgEquiv R H).symm h = ofVal h := rfl

/-- Comultiplication on `RightReg R H` matches `H`. -/
@[simp, grind =] theorem comul_ofVal (h : H) :
    CoalgebraStruct.comul (R := R) (ofVal h : RightReg R H) =
      _root_.TensorProduct.map (linearEquiv R H).symm.toLinearMap
        (linearEquiv R H).symm.toLinearMap (CoalgebraStruct.comul (R := R) h) := rfl

/-- Counit on `RightReg R H` matches `H`. -/
@[simp, grind =] theorem counit_ofVal (h : H) :
    CoalgebraStruct.counit (R := R) (ofVal h : RightReg R H) = CoalgebraStruct.counit (R := R) h :=
      rfl

/-- Every `R`-bialgebra `H` with right regular multiplication forms a right `H`-module coalgebra
`RightReg R H`. -/
noncomputable instance instIsRightModuleCoalgebra :
    IsRightModuleCoalgebra R H (RightReg R H) where
  comul_op_smul x h := by
    rw [op_smul_apply, comul_ofVal, _root_.Bialgebra.comul_mul]
    have h1 : CoalgebraStruct.comul (R := R) x =
        _root_.TensorProduct.map (linearEquiv R H).symm.toLinearMap
          (linearEquiv R H).symm.toLinearMap (CoalgebraStruct.comul (R := R) x.val) := rfl
    rw [h1]
    induction CoalgebraStruct.comul (R := R) x.val using _root_.TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [add_mul, map_add, _root_.TensorProduct.add_tmul] at hu hv ⊢; rw [hu, hv]
    | tmul x₁ x₂ =>
      induction CoalgebraStruct.comul (R := R) h using _root_.TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [mul_add, map_add, _root_.TensorProduct.tmul_add] at hu hv ⊢; rw [hu, hv]
      | tmul h₁ h₂ =>
        simp only [_root_.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          pairRightAction_tmul, op_smul_apply]
        rfl
  counit_op_smul x h := by
    rw [op_smul_apply, counit_ofVal, _root_.Bialgebra.counit_mul]; rfl

end ModuleAndCoalgebra

end RightReg

/-! #### Type wrapper 3: `PaperLib.Bialgebra.TensorRightModule` -/

/-- Dedicated carrier wrapping the tensor product `X ⊗[R] Y` of two right `H`-modules with the
diagonal right `H`-action
`MulOpposite.op h • z = ofVal (pairRightAction R H X Y (z.val ⊗ₜ comul h))`. -/
@[ext]
structure TensorRightModule (R H X Y : Type*) [CommSemiring R] [AddCommMonoid X] [Module R X]
    [AddCommMonoid Y] [Module R Y] where ofVal ::
  /-- Underlying tensor element in `X ⊗[R] Y`. -/
  val : X ⊗[R] Y

namespace TensorRightModule

section Basic

variable (R H X Y : Type*) [CommSemiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- Canonical equivalence `TensorRightModule R H X Y ≃ X ⊗[R] Y`. -/
@[expose]
def equiv : TensorRightModule R H X Y ≃ X ⊗[R] Y where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `TensorRightModule.equiv`. -/
@[simp, grind =] theorem equiv_apply (z : TensorRightModule R H X Y) :
    equiv R H X Y z = z.val := rfl

/-- Inverse evaluation of `TensorRightModule.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (z : X ⊗[R] Y) :
    (equiv R H X Y).symm z = ofVal z := rfl

end Basic

section ModuleAndCoalgebra

variable {R H X Y : Type*} [CommSemiring R]
  [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y]
instance instAddCommMonoid : AddCommMonoid (TensorRightModule R H X Y) where
  zero := ofVal 0
  add x y := ofVal (x.val + y.val)
  nsmul n x := ofVal (n • x.val)
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul_zero a := by ext; exact zero_smul ℕ _
  nsmul_succ n a := by ext; exact succ_nsmul _ n
  add_comm a b := by ext; exact add_comm _ _

/-- `val` of `0` in `TensorRightModule`. -/
@[simp, grind =] theorem val_zero : (0 : TensorRightModule R H X Y).val = 0 := rfl

/-- `val` of `x + y` in `TensorRightModule`. -/
@[simp, grind =] theorem val_add (x y : TensorRightModule R H X Y) :
    (x + y).val = x.val + y.val := rfl

/-- `val` of `n • x` in `TensorRightModule`. -/
@[simp, grind =] theorem val_nsmul (n : ℕ) (x : TensorRightModule R H X Y) :
    (n • x).val = n • x.val := rfl

instance instModule : Module R (TensorRightModule R H X Y) where
  smul r x := ofVal (r • x.val)
  one_smul x := by ext; exact one_smul R _
  mul_smul r s x := by ext; exact mul_smul r s _
  smul_zero r := by ext; exact smul_zero r
  smul_add r x y := by ext; exact smul_add r _ _
  add_smul r s x := by ext; exact add_smul r s _
  zero_smul x := by ext; exact zero_smul R _

/-- `val` of `r • x` in `TensorRightModule`. -/
@[simp, grind =] theorem val_smul (r : R) (x : TensorRightModule R H X Y) :
    (r • x).val = r • x.val := rfl

variable (R H X Y) in
/-- `R`-linear equivalence `TensorRightModule R H X Y ≃ₗ[R] X ⊗[R] Y`. -/
@[expose]
def linearEquiv : TensorRightModule R H X Y ≃ₗ[R] X ⊗[R] Y where
  toFun := val
  invFun := ofVal
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `TensorRightModule.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_apply (z : TensorRightModule R H X Y) :
    linearEquiv R H X Y z = z.val := rfl

/-- Inverse evaluation of `TensorRightModule.linearEquiv`. -/
@[simp, grind =] theorem linearEquiv_symm_apply (z : X ⊗[R] Y) :
    (linearEquiv R H X Y).symm z = ofVal z := rfl

section CoalgebraInst

variable [_root_.Coalgebra R X] [_root_.Coalgebra R Y]

/-- Coalgebra structure on `TensorRightModule R H X Y` transferred from `X ⊗[R] Y`. -/
noncomputable instance instCoalgebra : _root_.Coalgebra R (TensorRightModule R H X Y) :=
  (linearEquiv R H X Y).coalgebra R

variable (R H X Y) in
/-- `R`-coalgebra equivalence `TensorRightModule R H X Y ≃ₗc[R] X ⊗[R] Y`. -/
@[expose]
noncomputable def coalgEquiv : TensorRightModule R H X Y ≃ₗc[R] X ⊗[R] Y where
  toLinearEquiv := linearEquiv R H X Y
  counit_comp := by ext; rfl
  map_comp_comul := by
    ext z
    change _root_.TensorProduct.map (linearEquiv R H X Y).toLinearMap
        (linearEquiv R H X Y).toLinearMap
        (_root_.TensorProduct.map (linearEquiv R H X Y).symm.toLinearMap
          (linearEquiv R H X Y).symm.toLinearMap (CoalgebraStruct.comul z.val)) =
      CoalgebraStruct.comul z.val
    rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]; simp

/-- Forward evaluation of `TensorRightModule.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_apply (z : TensorRightModule R H X Y) :
    coalgEquiv R H X Y z = z.val := rfl

/-- Inverse evaluation of `TensorRightModule.coalgEquiv`. -/
@[simp, grind =] theorem coalgEquiv_symm_apply (z : X ⊗[R] Y) :
    (coalgEquiv R H X Y).symm z = ofVal z := rfl

/-- Comultiplication on `TensorRightModule R H X Y` matches `X ⊗[R] Y`. -/
@[simp, grind =] theorem comul_ofVal (z : X ⊗[R] Y) :
    CoalgebraStruct.comul (R := R) (ofVal z : TensorRightModule R H X Y) =
      _root_.TensorProduct.map (linearEquiv R H X Y).symm.toLinearMap
        (linearEquiv R H X Y).symm.toLinearMap (CoalgebraStruct.comul (R := R) z) := rfl

/-- Counit on `TensorRightModule R H X Y` matches `X ⊗[R] Y`. -/
@[simp, grind =] theorem counit_ofVal (z : X ⊗[R] Y) :
    CoalgebraStruct.counit (R := R) (ofVal z : TensorRightModule R H X Y) =
      CoalgebraStruct.counit (R := R) z := rfl

end CoalgebraInst

section RightAction

variable [Semiring H] [_root_.Bialgebra R H]
  [Module Hᵐᵒᵖ X] [IsScalarTower R Hᵐᵒᵖ X] [Module Hᵐᵒᵖ Y] [IsScalarTower R Hᵐᵒᵖ Y]

/-- Diagonal right `H`-module structure on `TensorRightModule R H X Y` via `Δ_H`. -/
noncomputable instance instModuleOp : Module Hᵐᵒᵖ (TensorRightModule R H X Y) :=
  let rightAct (h : H) : TensorRightModule R H X Y →ₗ[R] TensorRightModule R H X Y :=
    (linearEquiv R H X Y).symm.toLinearMap ∘ₗ
      (_root_.TensorProduct.curry (pairRightAction R H X Y)).flip (CoalgebraStruct.comul (R :=
        R) h) ∘ₗ
      (linearEquiv R H X Y).toLinearMap
  have hmul_aux (w₁ w₂ : H ⊗[R] H) (x : X) (y : Y) :
      pairRightAction R H X Y ((x ⊗ₜ[R] y) ⊗ₜ[R] (w₁ * w₂)) =
        pairRightAction R H X Y
          (pairRightAction R H X Y ((x ⊗ₜ[R] y) ⊗ₜ[R] w₁) ⊗ₜ[R] w₂) := by
    induction w₁ using _root_.TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [add_mul, _root_.TensorProduct.tmul_add, _root_.TensorProduct.add_tmul, map_add]
        at hu hv ⊢
      rw [hu, hv]
    | tmul b₁ b₂ =>
      induction w₂ using _root_.TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [mul_add, _root_.TensorProduct.tmul_add, map_add] at hu hv ⊢
        rw [hu, hv]
      | tmul a₁ a₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, pairRightAction_tmul,
          MulOpposite.op_mul, mul_smul]
  Module.compHom (TensorRightModule R H X Y)
    ({ toFun := fun c : Hᵐᵒᵖ ↦ rightAct c.unop
       map_one' := by
         apply LinearMap.ext; rintro ⟨zval⟩
         induction zval using _root_.TensorProduct.inductionOn with
         | add u v hu hv =>
           have hadd : (ofVal (u + v) : TensorRightModule R H X Y) = ofVal u + ofVal v := rfl
           rw [hadd, map_add, hu, hv]; rfl
         | tmul x y =>
           change ofVal (pairRightAction R H X Y ((x ⊗ₜ[R] y) ⊗ₜ[R] CoalgebraStruct.comul (R :=
             R) 1)) =
             ofVal (x ⊗ₜ[R] y)
           rw [_root_.Bialgebra.comul_one, Algebra.TensorProduct.one_def, pairRightAction_tmul,
             MulOpposite.op_one, one_smul, one_smul]
       map_mul' := fun a b ↦ by
         apply LinearMap.ext; rintro ⟨zval⟩
         induction zval using _root_.TensorProduct.inductionOn with
         | add u v hu hv =>
           have hadd : (ofVal (u + v) : TensorRightModule R H X Y) = ofVal u + ofVal v := rfl
           rw [hadd, map_add]
           change _ = rightAct a.unop (rightAct b.unop (ofVal u + ofVal v))
           rw [map_add, map_add]
           exact congrArg₂ (· + ·) hu hv
         | tmul x y =>
           change ofVal (pairRightAction R H X Y
               ((x ⊗ₜ[R] y) ⊗ₜ[R] CoalgebraStruct.comul (R := R) (b.unop * a.unop))) =
             ofVal (pairRightAction R H X Y (pairRightAction R H X Y
               ((x ⊗ₜ[R] y) ⊗ₜ[R] CoalgebraStruct.comul (R := R) b.unop) ⊗ₜ[R]
                 CoalgebraStruct.comul (R := R) a.unop))
           rw [_root_.Bialgebra.comul_mul, hmul_aux]
       map_zero' := by
         apply LinearMap.ext; rintro ⟨zval⟩
         ext
         change pairRightAction R H X Y (zval ⊗ₜ[R] CoalgebraStruct.comul (R := R) (0 : H)) = 0
         simp
       map_add' := fun a b ↦ by
         apply LinearMap.ext; rintro ⟨zval⟩
         ext
         change pairRightAction R H X Y (zval ⊗ₜ[R] CoalgebraStruct.comul (R :=
           R) (a.unop + b.unop)) =
           pairRightAction R H X Y (zval ⊗ₜ[R] CoalgebraStruct.comul (R := R) a.unop) +
             pairRightAction R H X Y (zval ⊗ₜ[R] CoalgebraStruct.comul (R := R) b.unop)
         rw [map_add, _root_.TensorProduct.tmul_add, map_add] } :
      Hᵐᵒᵖ →+* Module.End R (TensorRightModule R H X Y))

/-- Evaluation of the diagonal right `H`-action on `TensorRightModule R H X Y`. -/
@[simp, grind =]
theorem op_smul_apply (h : H) (z : TensorRightModule R H X Y) :
    MulOpposite.op h • z =
      ofVal (pairRightAction R H X Y (z.val ⊗ₜ[R] CoalgebraStruct.comul (R := R) h)) := rfl

/-- Pure-tensor evaluation of the diagonal right `H`-action along a representation `r` of
`comul h`. -/
theorem op_smul_ofVal_tmul_sum {h : H} {ι : Type*} (r : _root_.Coalgebra.Repr R h ι) (x : X) (y : Y)
    :
    MulOpposite.op h • (ofVal (x ⊗ₜ[R] y) : TensorRightModule R H X Y) =
      ofVal (∑ i ∈ r.index,
        (MulOpposite.op (r.left i) • x) ⊗ₜ[R] (MulOpposite.op (r.right i) • y)) := by
  rw [op_smul_apply, ← r.eq, _root_.TensorProduct.tmul_sum, map_sum]
  congr 1

instance instIsScalarTowerOp : IsScalarTower R Hᵐᵒᵖ (TensorRightModule R H X Y) :=
  ⟨fun r c z ↦ by
    obtain ⟨h, rfl⟩ := MulOpposite.op_surjective c
    rw [← MulOpposite.op_smul, op_smul_apply, op_smul_apply]
    ext
    change pairRightAction R H X Y (z.val ⊗ₜ[R] CoalgebraStruct.comul (R := R) (r • h)) =
      r • pairRightAction R H X Y (z.val ⊗ₜ[R] CoalgebraStruct.comul (R := R) h)
    rw [LinearMap.map_smul, _root_.TensorProduct.tmul_smul, LinearMap.map_smul]⟩

section Compatibility

variable [_root_.Coalgebra R X] [_root_.Coalgebra R Y]

/-- Counit compatibility on `TensorRightModule R H X Y` holds unconditionally (without
cocommutativity of `H`) whenever `X` and `Y` satisfy counit compatibility. -/
theorem counit_op_smul [IsRightModuleCoalgebra R H X] [IsRightModuleCoalgebra R H Y]
    (z : TensorRightModule R H X Y) (h : H) :
    CoalgebraStruct.counit (R := R) (MulOpposite.op h • z) =
      CoalgebraStruct.counit (R := R) z * CoalgebraStruct.counit (R := R) h := by
  rw [op_smul_apply, counit_ofVal, counit_ofVal]
  obtain ⟨zval⟩ := z
  induction zval using _root_.TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [_root_.TensorProduct.add_tmul, map_add, add_mul] at ha hb ⊢; rw [ha, hb]
  | tmul x y =>
    have hsum := congrArg (CoalgebraStruct.counit (R := R) (A := X ⊗[R] Y))
      (congrArg val (op_smul_ofVal_tmul_sum (R := R) (ℛ R h) x y))
    rw [op_smul_apply] at hsum
    simp only [map_sum, _root_.TensorProduct.counit_tmul, IsRightModuleCoalgebra.counit_op_smul,
      smul_eq_mul] at hsum ⊢
    have hmul :
        ∑ i ∈ (ℛ R h).index,
          (CoalgebraStruct.counit (R := R) y * CoalgebraStruct.counit (R := R) ((ℛ R h).right i)) *
            (CoalgebraStruct.counit (R := R) x * CoalgebraStruct.counit (R := R) ((ℛ R h).left i)) =
          (CoalgebraStruct.counit (R := R) y * CoalgebraStruct.counit (R := R) x) *
            ∑ i ∈ (ℛ R h).index,
              CoalgebraStruct.counit (R := R) ((ℛ R h).left i) *
                CoalgebraStruct.counit (R := R) ((ℛ R h).right i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hmul] at hsum
    have hc : ∑ i ∈ (ℛ R h).index,
        CoalgebraStruct.counit (R := R) ((ℛ R h).left i) *
          CoalgebraStruct.counit (R := R) ((ℛ R h).right i) =
        CoalgebraStruct.counit (R := R) h := by
      have h1 := congrArg (CoalgebraStruct.counit (R :=
        R) ∘ₗ (_root_.TensorProduct.lid R H).toLinearMap)
        (_root_.Coalgebra.sum_counit_tmul_eq (ℛ R h))
      simp only [LinearMap.comp_apply, map_sum, LinearEquiv.coe_toLinearMap,
        _root_.TensorProduct.lid_tmul] at h1
      simpa [mul_comm] using h1
    rw [hc] at hsum
    exact hsum

private lemma comul_op_smul_tmul_cocomm [_root_.Coalgebra.IsCocomm R H]
    [IsActionComulCompatible R H X] [IsActionComulCompatible R H Y]
    (x : X) (y : Y) (h : H) :
    CoalgebraStruct.comul (R :=
      R) (MulOpposite.op h • (ofVal (x ⊗ₜ[R] y) : TensorRightModule R H X Y)) =
      pairRightAction R H (TensorRightModule R H X Y) (TensorRightModule R H X Y)
        (CoalgebraStruct.comul (R := R) (ofVal (x ⊗ₜ[R] y)) ⊗ₜ[R] CoalgebraStruct.comul (R :=
          R) h) := by
  let e : TensorRightModule R H X Y ≃ₗ[R] X ⊗[R] Y := linearEquiv R H X Y
  apply (_root_.TensorProduct.congr e e).injective
  have he1 (k : H) (z : X ⊗[R] Y) :
      e (MulOpposite.op k • (ofVal z : TensorRightModule R H X Y)) =
        pairRightAction R H X Y (z ⊗ₜ[R] CoalgebraStruct.comul (R := R) k) := rfl
  have hLHS : (_root_.TensorProduct.congr e e)
      (CoalgebraStruct.comul (R := R)
        (MulOpposite.op h • (ofVal (x ⊗ₜ[R] y) : TensorRightModule R H X Y))) =
      CoalgebraStruct.comul (R := R)
        (pairRightAction R H X Y ((x ⊗ₜ[R] y) ⊗ₜ[R] CoalgebraStruct.comul (R := R) h)) := by
    rw [op_smul_apply, comul_ofVal]
    change _root_.TensorProduct.map e.toLinearMap e.toLinearMap
        (_root_.TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap _) = _
    rw [← LinearMap.comp_apply, ← _root_.TensorProduct.map_comp]; simp
  have hRHS : (_root_.TensorProduct.congr e e)
      (pairRightAction R H (TensorRightModule R H X Y) (TensorRightModule R H X Y)
        (CoalgebraStruct.comul (R := R) (ofVal (x ⊗ₜ[R] y)) ⊗ₜ[R] CoalgebraStruct.comul (R :=
          R) h)) =
      _root_.TensorProduct.map (pairRightAction R H X Y) (pairRightAction R H X Y)
        (_root_.TensorProduct.map
            ((CoalgebraStruct.comul (R := R) (A := H)).lTensor (X ⊗[R] Y))
            ((CoalgebraStruct.comul (R := R) (A := H)).lTensor (X ⊗[R] Y))
          ((_root_.TensorProduct.tensorTensorTensorComm R (X ⊗[R] Y) (X ⊗[R] Y) H H)
            (CoalgebraStruct.comul (R := R) (x ⊗ₜ[R] y) ⊗ₜ[R] CoalgebraStruct.comul (R :=
              R) h))) := by
    rw [comul_ofVal]
    induction CoalgebraStruct.comul (R := R) (x ⊗ₜ[R] y) using _root_.TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [map_add, _root_.TensorProduct.add_tmul] at ha hb ⊢; rw [ha, hb]
    | tmul z₁ z₂ =>
      induction CoalgebraStruct.comul (R := R) h using _root_.TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [_root_.TensorProduct.tmul_add, map_add] at hu hv ⊢; rw [hu, hv]
      | tmul h₁ h₂ =>
        change e (MulOpposite.op h₁ • ofVal z₁) ⊗ₜ[R] e (MulOpposite.op h₂ • ofVal z₂) =
          pairRightAction R H X Y (z₁ ⊗ₜ[R] CoalgebraStruct.comul (R := R) h₁) ⊗ₜ[R]
            pairRightAction R H X Y (z₂ ⊗ₜ[R] CoalgebraStruct.comul (R := R) h₂)
        rw [he1 h₁ z₁, he1 h₂ z₂]
  rw [hLHS, hRHS]
  have h4 :
      (_root_.TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
          (_root_.TensorProduct.map (CoalgebraStruct.comul (R := R) (A := H))
            (CoalgebraStruct.comul (R := R) (A := H)) (CoalgebraStruct.comul (R := R) h)) =
        _root_.TensorProduct.map (CoalgebraStruct.comul (R := R) (A := H))
          (CoalgebraStruct.comul (R := R) (A := H)) (CoalgebraStruct.comul (R := R) h) := by
    have hlin : (_root_.TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap ∘ₗ
        _root_.TensorProduct.map (CoalgebraStruct.comul (R := R) (A := H))
          (CoalgebraStruct.comul (R := R) (A := H)) ∘ₗ CoalgebraStruct.comul (R := R) (A := H) =
        _root_.TensorProduct.map (CoalgebraStruct.comul (R := R) (A := H))
          (CoalgebraStruct.comul (R := R) (A := H)) ∘ₗ CoalgebraStruct.comul (R := R) (A := H) := by
      simp [coassoc_simps]
    exact LinearMap.congr_fun hlin h
  let actPair :
      ((X ⊗[R] X) ⊗[R] (Y ⊗[R] Y)) ⊗[R] ((H ⊗[R] H) ⊗[R] (H ⊗[R] H)) →ₗ[R]
        (X ⊗[R] Y) ⊗[R] (X ⊗[R] Y) :=
    (_root_.TensorProduct.tensorTensorTensorComm R X X Y Y).toLinearMap ∘ₗ
      _root_.TensorProduct.map (pairRightAction R H X X) (pairRightAction R H Y Y) ∘ₗ
      (_root_.TensorProduct.tensorTensorTensorComm R
        (X ⊗[R] X) (Y ⊗[R] Y) (H ⊗[R] H) (H ⊗[R] H)).toLinearMap
  have hL_eq :
      CoalgebraStruct.comul (R := R) (A := X ⊗[R] Y)
        (pairRightAction R H X Y ((x ⊗ₜ[R] y) ⊗ₜ[R] CoalgebraStruct.comul (R := R) h)) =
        actPair ((CoalgebraStruct.comul (R := R) x ⊗ₜ[R] CoalgebraStruct.comul (R := R) y) ⊗ₜ[R]
          (_root_.TensorProduct.map (CoalgebraStruct.comul (R := R) (A := H))
            (CoalgebraStruct.comul (R := R) (A := H)) (CoalgebraStruct.comul (R := R) h))) := by
    induction CoalgebraStruct.comul (R := R) h using _root_.TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [_root_.TensorProduct.tmul_add, map_add] at hu hv ⊢; rw [hu, hv]
    | tmul h₁ h₂ =>
      simp only [pairRightAction_tmul, _root_.TensorProduct.comul_tmul,
        _root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq,
        IsActionComulCompatible.comul_op_smul, _root_.TensorProduct.map_tmul]
      rfl
  have hR_eq :
      _root_.TensorProduct.map (pairRightAction R H X Y) (pairRightAction R H X Y)
        (_root_.TensorProduct.map
            ((CoalgebraStruct.comul (R := R) (A := H)).lTensor (X ⊗[R] Y))
            ((CoalgebraStruct.comul (R := R) (A := H)).lTensor (X ⊗[R] Y))
          ((_root_.TensorProduct.tensorTensorTensorComm R (X ⊗[R] Y) (X ⊗[R] Y) H H)
            (CoalgebraStruct.comul (R := R) (x ⊗ₜ[R] y) ⊗ₜ[R] CoalgebraStruct.comul (R := R) h))) =
        actPair ((CoalgebraStruct.comul (R := R) x ⊗ₜ[R] CoalgebraStruct.comul (R := R) y) ⊗ₜ[R]
          ((_root_.TensorProduct.tensorTensorTensorComm R H H H H).toLinearMap
            (_root_.TensorProduct.map (CoalgebraStruct.comul (R := R) (A := H))
              (CoalgebraStruct.comul (R := R) (A := H)) (CoalgebraStruct.comul (R := R) h)))) := by
    rw [_root_.TensorProduct.comul_tmul,
      _root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
    induction CoalgebraStruct.comul (R := R) x using _root_.TensorProduct.inductionOn with
    | add a b ha hb =>
      simp only [_root_.TensorProduct.add_tmul, map_add] at ha hb ⊢; rw [ha, hb]
    | tmul x₁ x₂ =>
      induction CoalgebraStruct.comul (R := R) y using _root_.TensorProduct.inductionOn with
      | add c d hc hd =>
        simp only [_root_.TensorProduct.tmul_add, map_add, _root_.TensorProduct.add_tmul] at hc hd ⊢
        rw [hc, hd]
      | tmul y₁ y₂ =>
        induction CoalgebraStruct.comul (R := R) h using _root_.TensorProduct.inductionOn with
        | add u v hu hv =>
          simp only [_root_.TensorProduct.tmul_add, map_add] at hu hv ⊢; rw [hu, hv]
        | tmul h₁ h₂ =>
          rw [_root_.TensorProduct.tensorTensorTensorComm_tmul,
            _root_.TensorProduct.tensorTensorTensorComm_tmul,
            _root_.TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
            _root_.TensorProduct.map_tmul, _root_.TensorProduct.map_tmul]
          induction CoalgebraStruct.comul (R := R) h₁ using _root_.TensorProduct.inductionOn with
          | add u₁ v₁ hu₁ hv₁ =>
            simp only [_root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add,
              map_add] at hu₁ hv₁ ⊢
            rw [hu₁, hv₁]
          | tmul h₁₁ h₁₂ =>
            induction CoalgebraStruct.comul (R := R) h₂ using _root_.TensorProduct.inductionOn with
            | add u₂ v₂ hu₂ hv₂ =>
              simp only [_root_.TensorProduct.tmul_add, map_add] at hu₂ hv₂ ⊢; rw [hu₂, hv₂]
            | tmul h₂₁ h₂₂ => rfl
  rw [hL_eq, hR_eq, h4]

/-- Over any cocommutative bialgebra `H`, `TensorRightModule R H X Y` satisfies
`PaperLib.Bialgebra.IsActionComulCompatible` whenever `X` and `Y` do. -/
noncomputable instance instIsActionComulCompatible [_root_.Coalgebra.IsCocomm R H]
    [IsActionComulCompatible R H X] [IsActionComulCompatible R H Y] :
    IsActionComulCompatible R H (TensorRightModule R H X Y) where
  comul_op_smul z h := by
    obtain ⟨zval⟩ := z
    induction zval using _root_.TensorProduct.inductionOn with
    | add a b ha hb =>
      have hadd : (ofVal (a + b) : TensorRightModule R H X Y) = ofVal a + ofVal b := rfl
      rw [hadd, smul_add, map_add, ha, hb, map_add, _root_.TensorProduct.add_tmul, map_add]
    | tmul x y =>
      exact comul_op_smul_tmul_cocomm x y h

/-- Over any cocommutative bialgebra `H`, `TensorRightModule R H X Y` is a right
`H`-module coalgebra whenever `X` and `Y` are. -/
noncomputable instance instIsRightModuleCoalgebra [_root_.Coalgebra.IsCocomm R H]
    [IsRightModuleCoalgebra R H X] [IsRightModuleCoalgebra R H Y] :
    IsRightModuleCoalgebra R H (TensorRightModule R H X Y) where
  counit_op_smul := counit_op_smul

end Compatibility

end RightAction

end ModuleAndCoalgebra

end TensorRightModule

end Wrappers

end PaperLib.Bialgebra
