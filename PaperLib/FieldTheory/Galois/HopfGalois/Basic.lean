module

public import PaperLib.RingTheory.OreLocalization.HopfModuleAlgebra
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.HopfAlgebra.Basic
public import TauCeti.Algebra.HopfAlgebra.Subalgebra

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation

/-!
# Field Hopf–Galois Structures and the Forward Greither–Pareigis Theorem

This module develops field Hopf–Galois structures on Galois extensions and the forward
Greither–Pareigis structure theorem under standard Lean axioms:

1. **Field Hopf–Galois structures, morphisms, and minimality**:
   `PaperLib.HopfAlgebra.fieldGaloisMap`, `PaperLib.HopfAlgebra.IsFieldHopfGalois`, dimension
   equality `Module.finrank K H = Module.finrank K L`, action-preserving bialgebra equivalences
   `PaperLib.HopfAlgebra.FieldHopfGaloisEquiv`, Hopf subalgebra order isomorphisms, and minimal
   structures `PaperLib.HopfAlgebra.IsMinimalFieldHopfGalois`.
2. **Regular permutation embeddings and Greither–Pareigis subgroups**:
   `PaperLib.Equiv.Perm.leftRegularHom`, `PaperLib.Equiv.Perm.rightRegularHom`,
   `PaperLib.Equiv.Perm.leftRegularSubgroup`, `PaperLib.Equiv.Perm.rightRegularSubgroup`,
   `PaperLib.Equiv.Perm.IsGreitherPareigisSubgroup`, `PaperLib.Equiv.Perm.mulLeftConjAut`, and
   the abelianity criterion `PaperLib.Equiv.Perm.leftRegularSubgroup_eq_rightRegularSubgroup_iff`.
3. **Galois splitting and the forward Greither–Pareigis theorem**:
   `PaperLib.HopfAlgebra.galoisSplitAlgEquiv`, `PaperLib.HopfAlgebra.galoisIdempotent`,
   `PaperLib.HopfAlgebra.baseChangeActAlgHom`, `PaperLib.HopfAlgebra.splitActAlgHom`,
   `PaperLib.HopfAlgebra.splitEvalMap`, `PaperLib.HopfAlgebra.groupLikePermHom`,
   `PaperLib.HopfAlgebra.greitherPareigisSubgroup`,
   `PaperLib.HopfAlgebra.baseChangeGreitherPareigisBialgEquiv`, and the Greither–Pareigis subgroup
   instance `PaperLib.HopfAlgebra.instIsGreitherPareigisSubgroup`.

## Main declarations

- `PaperLib.HopfAlgebra.fieldGaloisMap`, `PaperLib.HopfAlgebra.IsFieldHopfGalois`,
  `PaperLib.HopfAlgebra.IsFieldHopfGalois.finrank_eq`, `PaperLib.HopfAlgebra.FieldHopfGaloisEquiv`,
  `PaperLib.HopfAlgebra.IsMinimalFieldHopfGalois`.
- `PaperLib.Equiv.Perm.leftRegularHom`, `PaperLib.Equiv.Perm.rightRegularHom`,
  `PaperLib.Equiv.Perm.leftRegularSubgroup`, `PaperLib.Equiv.Perm.rightRegularSubgroup`,
  `PaperLib.Equiv.Perm.IsGreitherPareigisSubgroup`, `PaperLib.Equiv.Perm.mulLeftConjAut`,
  `PaperLib.Equiv.Perm.leftRegularSubgroup_eq_rightRegularSubgroup_iff`.
- `PaperLib.HopfAlgebra.galoisSplitAlgEquiv`, `PaperLib.HopfAlgebra.galoisIdempotent`,
  `PaperLib.HopfAlgebra.groupLikePermHom`, `PaperLib.HopfAlgebra.greitherPareigisSubgroup`,
  `PaperLib.HopfAlgebra.baseChangeGroupLikeBialgEquiv`,
  `PaperLib.HopfAlgebra.groupLikeMulEquivGreitherPareigisSubgroup`,
  `PaperLib.HopfAlgebra.baseChangeGreitherPareigisBialgEquiv`,
  `PaperLib.HopfAlgebra.instIsGreitherPareigisSubgroup`.

## References

* S. U. Chase and M. E. Sweedler, *Hopf Algebras and Galois Theory*, Lecture Notes in Mathematics
  97, Springer-Verlag, Berlin, 1969, doi:10.1007/bfb0101433.
* C. Greither and B. Pareigis, *Hopf Galois theory for separable field extensions*, J. Algebra
  (1987), doi:10.1016/0021-8693(87)90029-9.
* L. N. Childs, *Taming Wild Extensions: Hopf Algebras and Local Galois Module Theory*,
  Mathematical Surveys and Monographs 80, AMS, 2000, doi:10.1090/surv/080.
* L. N. Childs, C. Greither, K. Keating, A. Koch, T. Kohl, P. J. Truman, and R. G. Underwood,
  *Hopf Algebras and Galois Module Theory*, Mathematical Surveys and Monographs 260, AMS, 2021,
  doi:10.1090/surv/260.
* Marco Damele, *Classification of finite left-simple skew braces*, arXiv:2609.35542 (2026)
  (source licensed under CC0 1.0).
-/

public section

open scoped Coalgebra TensorProduct

namespace PaperLib

/-! ### 1. Hopf Subalgebra Lattice Bounds and Transport -/

section HopfSubalgebraTransport

private lemma smul_comm_tower {k H A : Type*} [CommSemiring k] [Semiring H] [Algebra k H]
    [AddCommMonoid A] [Module k A] [Module H A] [IsScalarTower k H A]
    (c : k) (h : H) (a : A) : h • (c • a) = c • (h • a) := by
  have h1 : ∀ x : A, c • x = algebraMap k H c • x := fun x ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  rw [h1 a, ← mul_smul, ← Algebra.commutes, mul_smul, ← h1 (h • a)]

namespace Subalgebra

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

/-- The bottom `R`-subalgebra `⊥ : Subalgebra R H` is always a Hopf subalgebra. -/
theorem isHopfSubalgebra_bot : (⊥ : Subalgebra R H).IsHopfSubalgebra where
  comul_mem {_} hx := by
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    have hc : algebraMap R H c ∈ (⊥ : Subalgebra R H).toSubmodule := Algebra.mem_bot.mpr ⟨c, rfl⟩
    have h1 : (1 : H) ∈ (⊥ : Subalgebra R H).toSubmodule := one_mem (⊥ : Subalgebra R H)
    refine ⟨⟨algebraMap R H c, hc⟩ ⊗ₜ[R] ⟨1, h1⟩, ?_⟩
    change algebraMap R H c ⊗ₜ[R] (1 : H) = Coalgebra.comul (algebraMap R H c)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
  antipode_mem {_} hx := by
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact Algebra.mem_bot.mpr ⟨c, rfl⟩

/-- The improper `R`-subalgebra `⊤ : Subalgebra R H` is always a Hopf subalgebra. -/
theorem isHopfSubalgebra_top : (⊤ : Subalgebra R H).IsHopfSubalgebra where
  comul_mem {x} _ :=
    TensorProduct.map_surjective (fun y ↦ ⟨⟨y, trivial⟩, rfl⟩)
      (fun y ↦ ⟨⟨y, trivial⟩, rfl⟩) (Coalgebra.comul x)
  antipode_mem {_} _ := trivial

/-- Image of a Hopf subalgebra along a bialgebra equivalence between Hopf algebras is a Hopf
subalgebra. -/
theorem IsHopfSubalgebra.map_bialgEquiv {H₂ : Type*} [Semiring H₂] [HopfAlgebra R H₂]
    {A : Subalgebra R H} (hA : A.IsHopfSubalgebra) (e : H ≃ₐc[R] H₂) :
    (A.map e.toAlgEquiv.toAlgHom).IsHopfSubalgebra where
  comul_mem {_} hx := by
    rcases hx with ⟨a, ha, rfl⟩
    change Coalgebra.comul (e.toBialgHom a) ∈ _
    let f : A.toSubmodule →ₗ[R] (A.map e.toAlgEquiv.toAlgHom).toSubmodule :=
      { toFun := fun u ↦ ⟨e u.val, ⟨u.val, u.property, rfl⟩⟩
        map_add' := fun u v ↦ Subtype.ext (map_add e u.val v.val)
        map_smul' := fun r u ↦ Subtype.ext (map_smul e r u.val) }
    have hcomm : ∀ t : A.toSubmodule ⊗[R] A.toSubmodule,
        TensorProduct.map (A.map e.toAlgEquiv.toAlgHom).toSubmodule.subtype
          (A.map e.toAlgEquiv.toAlgHom).toSubmodule.subtype (TensorProduct.map f f t) =
          TensorProduct.map (e.toBialgHom : H →ₗ[R] H₂) (e.toBialgHom : H →ₗ[R] H₂)
            (TensorProduct.map A.toSubmodule.subtype A.toSubmodule.subtype t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul u v => rfl
      | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    obtain ⟨t, ht⟩ := hA.comul_mem ha
    refine ⟨TensorProduct.map f f t, ?_⟩
    rw [hcomm t, ht]
    exact CoalgHomClass.map_comp_comul_apply e.toBialgHom a
  antipode_mem {_} hx := by
    rcases hx with ⟨a, ha, rfl⟩
    change HopfAlgebra.antipode R (e a) ∈ A.map e.toAlgEquiv.toAlgHom
    rw [← BialgHomClass.map_antipode e a]
    exact ⟨HopfAlgebra.antipode R a, hA.antipode_mem ha, rfl⟩

end Subalgebra

/-- Every `R`-bialgebra equivalence `e : H₁ ≃ₐc[R] H₂` between Hopf algebras induces an order
isomorphism between their posets of Hopf `R`-subalgebras. -/
@[expose]
def BialgEquiv.hopfSubalgebraOrderIso {R H₁ H₂ : Type*} [CommSemiring R] [Semiring H₁]
    [HopfAlgebra R H₁] [Semiring H₂] [HopfAlgebra R H₂] (e : H₁ ≃ₐc[R] H₂) :
    {A : Subalgebra R H₁ // A.IsHopfSubalgebra} ≃o
      {A : Subalgebra R H₂ // A.IsHopfSubalgebra} where
  toFun A :=
    ⟨A.val.map e.toAlgEquiv.toAlgHom, Subalgebra.IsHopfSubalgebra.map_bialgEquiv A.property e⟩
  invFun B :=
    ⟨B.val.map e.symm.toAlgEquiv.toAlgHom,
      Subalgebra.IsHopfSubalgebra.map_bialgEquiv B.property e.symm⟩
  left_inv A := Subtype.ext <| _root_.Subalgebra.ext fun x ↦ by
    simp only [_root_.Subalgebra.mem_map]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; exact (e.symm_apply_apply a ▸ h) ▸ ha,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  right_inv B := Subtype.ext <| _root_.Subalgebra.ext fun y ↦ by
    simp only [_root_.Subalgebra.mem_map]
    exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, h⟩; exact (e.apply_symm_apply b ▸ h) ▸ hb,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  map_rel_iff' {A₁ A₂} := by
    change A₁.val.map e.toAlgEquiv.toAlgHom ≤ A₂.val.map e.toAlgEquiv.toAlgHom ↔ A₁.val ≤ A₂.val
    refine ⟨fun h x hx ↦ ?_, _root_.Subalgebra.map_mono⟩
    obtain ⟨y, hy, heq⟩ := h ⟨x, hx, rfl⟩
    exact e.injective heq ▸ hy

@[simp, grind =]
theorem BialgEquiv.coe_hopfSubalgebraOrderIso_apply {R H₁ H₂ : Type*} [CommSemiring R]
    [Semiring H₁] [HopfAlgebra R H₁] [Semiring H₂] [HopfAlgebra R H₂]
    (e : H₁ ≃ₐc[R] H₂) (A : {A : Subalgebra R H₁ // A.IsHopfSubalgebra}) :
    (BialgEquiv.hopfSubalgebraOrderIso e A).val = A.val.map e.toAlgEquiv.toAlgHom := rfl

end HopfSubalgebraTransport

/-! ### 2. Field Hopf–Galois Structures, Morphisms, and Minimality -/

namespace HopfAlgebra

section FieldHopfGaloisDefs

private def fieldGaloisBilin (K L H : Type*) [Field K] [Field L] [Algebra K L] [Ring H]
    [Algebra K H] [Module H L] [IsScalarTower K H L] : L →ₗ[K] H →ₗ[K] (L →ₗ[K] L) :=
  LinearMap.mk₂ K
    (fun x h ↦
      { toFun := fun y ↦ x * (h • y)
        map_add' := fun y₁ y₂ ↦ by rw [smul_add, mul_add]
        map_smul' := fun c y ↦ by rw [smul_comm_tower, mul_smul_comm]; rfl })
    (fun x₁ x₂ h ↦ by ext y; exact add_mul x₁ x₂ (h • y))
    (fun c x h ↦ by ext y; exact smul_mul_assoc c x (h • y))
    (fun x h₁ h₂ ↦ by
      ext y; change x * ((h₁ + h₂) • y) = x * (h₁ • y) + x * (h₂ • y); rw [add_smul, mul_add])
    (fun c x h ↦ by
      ext y; change x * ((c • h) • y) = c • (x * (h • y)); rw [smul_assoc, mul_smul_comm])

/-- The canonical $K$-linear **field Galois map** `L ⊗[K] H →ₗ[K] (L →ₗ[K] L)` sending pure
tensors `x ⊗ₜ h` to `y ↦ x * (h • y)`. -/
noncomputable def fieldGaloisMap (K L H : Type*) [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L] :
    L ⊗[K] H →ₗ[K] (L →ₗ[K] L) :=
  TensorProduct.lift (fieldGaloisBilin K L H)

/-- Characterization of `PaperLib.HopfAlgebra.fieldGaloisMap` on pure tensors. -/
theorem fieldGaloisMap_def (K L H : Type*) [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L] (x : L) (h : H) :
    fieldGaloisMap K L H (x ⊗ₜ[K] h) =
      { toFun := fun y ↦ x * (h • y)
        map_add' := fun y₁ y₂ ↦ by rw [smul_add, mul_add]
        map_smul' := fun c y ↦ by rw [smul_comm_tower, mul_smul_comm]; rfl } := by
  rw [fieldGaloisMap]; rfl

/-- On pure tensors, `fieldGaloisMap K L H` sends `x ⊗ₜ h` and `y` to `x * (h • y)`. -/
@[simp, grind =]
theorem fieldGaloisMap_tmul_apply {K L H : Type*} [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L] (x : L) (h : H) (y : L) :
    fieldGaloisMap K L H (x ⊗ₜ[K] h) y = x * (h • y) := by
  rw [fieldGaloisMap]; rfl

/-- A left $H$-module algebra action of a $K$-Hopf algebra $H$ on a field extension $L/K$ defines
a **field Hopf–Galois structure** (`PaperLib.HopfAlgebra.IsFieldHopfGalois`) if
`fieldGaloisMap K L H` is bijective. -/
class IsFieldHopfGalois (K L H : Type*) [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] : Prop where
  /-- Bijectivity of the canonical $K$-linear Galois map `L ⊗[K] H →ₗ[K] (L →ₗ[K] L)`. -/
  bijective_fieldGaloisMap : Function.Bijective (fieldGaloisMap K L H)

theorem isFieldHopfGalois_def (K L H : Type*) [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] :
    IsFieldHopfGalois K L H = Function.Bijective (fieldGaloisMap K L H) :=
  propext ⟨fun h ↦ h.bijective_fieldGaloisMap, fun h ↦ ⟨h⟩⟩

@[grind =]
theorem isFieldHopfGalois_iff {K L H : Type*} [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] :
    IsFieldHopfGalois K L H ↔ Function.Bijective (fieldGaloisMap K L H) :=
  ⟨fun h ↦ h.bijective_fieldGaloisMap, fun h ↦ ⟨h⟩⟩

/-- Canonical $K$-linear equivalence `(L ⊗[K] H) ≃ₗ[K] (L →ₗ[K] L)` of a field Hopf–Galois
structure. -/
noncomputable def IsFieldHopfGalois.fieldGaloisLinearEquiv (K L H : Type*) [Field K] [Field L]
    [Algebra K L] [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] [IsFieldHopfGalois K L H] :
    (L ⊗[K] H) ≃ₗ[K] (L →ₗ[K] L) :=
  LinearEquiv.ofBijective (fieldGaloisMap K L H) IsFieldHopfGalois.bijective_fieldGaloisMap

@[simp, grind =]
theorem IsFieldHopfGalois.fieldGaloisLinearEquiv_apply {K L H : Type*} [Field K] [Field L]
    [Algebra K L] [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] [IsFieldHopfGalois K L H] (t : L ⊗[K] H) :
    IsFieldHopfGalois.fieldGaloisLinearEquiv K L H t = fieldGaloisMap K L H t := by
  rw [fieldGaloisLinearEquiv]; rfl

/-- Every Hopf algebra $H$ giving a field Hopf–Galois structure on a finite extension $L/K$ is
finite-dimensional over $K$. -/
theorem IsFieldHopfGalois.finiteDimensional (K L H : Type*) [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] [IsFieldHopfGalois K L H] [FiniteDimensional K L] :
    FiniteDimensional K H :=
  FiniteDimensional.of_injective
    ((fieldGaloisMap K L H).comp (TensorProduct.mk K L H 1))
    (IsFieldHopfGalois.bijective_fieldGaloisMap.injective.comp
      (Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective))

/-- Dimension identity $\dim_K(H) = [L : K]$ for any field Hopf–Galois structure $H$ on a
finite-dimensional extension $L/K$. -/
theorem IsFieldHopfGalois.finrank_eq (K L H : Type*) [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] [IsFieldHopfGalois K L H] [FiniteDimensional K L] :
    Module.finrank K H = Module.finrank K L := by
  have : FiniteDimensional K H := IsFieldHopfGalois.finiteDimensional K L H
  have hmul : Module.finrank K L * Module.finrank K H =
      Module.finrank K L * Module.finrank K L :=
    Module.finrank_tensorProduct.symm.trans <|
      (IsFieldHopfGalois.fieldGaloisLinearEquiv K L H).finrank_eq.trans
        (Module.finrank_linearMap K K L L)
  exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul

end FieldHopfGaloisDefs

section FieldHopfGaloisEquiv

/-- Local bounded-order instance on Hopf subalgebras over a commutative semiring. -/
local instance instBoundedOrderHopfSubalgebraBasic {R H : Type*} [CommSemiring R] [Semiring H]
    [HopfAlgebra R H] : BoundedOrder {A : Subalgebra R H // A.IsHopfSubalgebra} where
  top := ⟨⊤, Subalgebra.isHopfSubalgebra_top⟩
  le_top A := (le_top : A.val ≤ ⊤)
  bot := ⟨⊥, Subalgebra.isHopfSubalgebra_bot⟩
  bot_le A := (bot_le : ⊥ ≤ A.val)

/-- A **Hopf–Galois equivalence** (`PaperLib.HopfAlgebra.FieldHopfGaloisEquiv`) between $K$-Hopf
algebras $H_1$ and $H_2$ acting as left module algebras on $L/K$ is a $K$-bialgebra isomorphism
`toBialgEquiv : H₁ ≃ₐc[K] H₂` (automatically intertwining antipodes) that preserves the action on
$L$. -/
structure FieldHopfGaloisEquiv (K L H₁ H₂ : Type*) [Field K] [Field L] [Algebra K L]
    [Ring H₁] [HopfAlgebra K H₁] [Module H₁ L] [IsScalarTower K H₁ L]
    [Bialgebra.LeftModuleAlgebra K H₁ L]
    [Ring H₂] [HopfAlgebra K H₂] [Module H₂ L] [IsScalarTower K H₂ L]
    [Bialgebra.LeftModuleAlgebra K H₂ L] where
  /-- Underlying $K$-bialgebra isomorphism $H_1 \simeq_{\mathrm{bialg}} H_2$. -/
  toBialgEquiv : H₁ ≃ₐc[K] H₂
  /-- Compatibility of the $K$-bialgebra isomorphism with the module actions on $L$. -/
  map_smul' : ∀ (h : H₁) (x : L), toBialgEquiv h • x = h • x

namespace FieldHopfGaloisEquiv

variable {K L H₁ H₂ H₃ : Type*} [Field K] [Field L] [Algebra K L]
  [Ring H₁] [HopfAlgebra K H₁] [Module H₁ L] [IsScalarTower K H₁ L]
  [Bialgebra.LeftModuleAlgebra K H₁ L]
  [Ring H₂] [HopfAlgebra K H₂] [Module H₂ L] [IsScalarTower K H₂ L]
  [Bialgebra.LeftModuleAlgebra K H₂ L]
  [Ring H₃] [HopfAlgebra K H₃] [Module H₃ L] [IsScalarTower K H₃ L]
  [Bialgebra.LeftModuleAlgebra K H₃ L]

instance instEquivLike : EquivLike (FieldHopfGaloisEquiv K L H₁ H₂) H₁ H₂ where
  coe e := e.toBialgEquiv
  inv e := e.toBialgEquiv.symm
  left_inv e := e.toBialgEquiv.left_inv
  right_inv e := e.toBialgEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {e₁ e₂ : FieldHopfGaloisEquiv K L H₁ H₂} (h : ∀ x : H₁, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem toBialgEquiv_apply (e : FieldHopfGaloisEquiv K L H₁ H₂) (h : H₁) :
    e.toBialgEquiv h = e h := rfl

@[simp, grind =]
theorem map_smul (e : FieldHopfGaloisEquiv K L H₁ H₂) (h : H₁) (x : L) :
    e h • x = h • x := e.map_smul' h x

@[simp, grind =]
theorem map_antipode (e : FieldHopfGaloisEquiv K L H₁ H₂) (h : H₁) :
    e (HopfAlgebra.antipode K h) = HopfAlgebra.antipode K (e h) :=
  BialgHomClass.map_antipode e.toBialgEquiv h

variable (K L H₁) in
/-- Reflexive `FieldHopfGaloisEquiv` on `(K, L, H₁)`. -/
@[expose]
def refl : FieldHopfGaloisEquiv K L H₁ H₁ where
  toBialgEquiv := _root_.BialgEquiv.refl K H₁
  map_smul' _ _ := rfl

variable (K L H₁) in
theorem refl_def : (refl K L H₁).toBialgEquiv = _root_.BialgEquiv.refl K H₁ := rfl

@[simp, grind =]
theorem refl_apply (h : H₁) : refl K L H₁ h = h := rfl

/-- Symmetric inverse of a `FieldHopfGaloisEquiv`. -/
@[expose]
def symm (e : FieldHopfGaloisEquiv K L H₁ H₂) : FieldHopfGaloisEquiv K L H₂ H₁ where
  toBialgEquiv := e.toBialgEquiv.symm
  map_smul' h x := by
    have h1 := e.map_smul (e.toBialgEquiv.symm h) x
    rw [← toBialgEquiv_apply, _root_.BialgEquiv.apply_symm_apply] at h1
    exact h1.symm

theorem symm_def (e : FieldHopfGaloisEquiv K L H₁ H₂) :
    e.symm.toBialgEquiv = e.toBialgEquiv.symm := rfl

@[simp, grind =]
theorem symm_apply_apply (e : FieldHopfGaloisEquiv K L H₁ H₂) (h : H₁) :
    e.symm (e h) = h := e.toBialgEquiv.symm_apply_apply h

@[simp, grind =]
theorem apply_symm_apply (e : FieldHopfGaloisEquiv K L H₁ H₂) (h : H₂) :
    e (e.symm h) = h := e.toBialgEquiv.apply_symm_apply h

/-- Composition of two `FieldHopfGaloisEquiv`s. -/
@[expose]
def trans (e₁ : FieldHopfGaloisEquiv K L H₁ H₂) (e₂ : FieldHopfGaloisEquiv K L H₂ H₃) :
    FieldHopfGaloisEquiv K L H₁ H₃ where
  toBialgEquiv := e₁.toBialgEquiv.trans e₂.toBialgEquiv
  map_smul' h x := (e₂.map_smul (e₁ h) x).trans (e₁.map_smul h x)

theorem trans_def (e₁ : FieldHopfGaloisEquiv K L H₁ H₂) (e₂ : FieldHopfGaloisEquiv K L H₂ H₃) :
    (e₁.trans e₂).toBialgEquiv = e₁.toBialgEquiv.trans e₂.toBialgEquiv := rfl

@[simp, grind =]
theorem trans_apply (e₁ : FieldHopfGaloisEquiv K L H₁ H₂) (e₂ : FieldHopfGaloisEquiv K L H₂ H₃)
    (h : H₁) : (e₁.trans e₂) h = e₂ (e₁ h) := rfl

theorem fieldGaloisMap_comp (e : FieldHopfGaloisEquiv K L H₁ H₂) :
    (fieldGaloisMap K L H₂).comp
      (TensorProduct.congr (LinearEquiv.refl K L) e.toBialgEquiv.toLinearEquiv).toLinearMap =
      fieldGaloisMap K L H₁ := by
  refine TensorProduct.ext' fun x h ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, fieldGaloisMap_tmul_apply]
  change x * (e h • y) = x * (h • y)
  rw [e.map_smul]

/-- `IsFieldHopfGalois` is invariant under `FieldHopfGaloisEquiv`. -/
theorem isFieldHopfGalois_iff (e : FieldHopfGaloisEquiv K L H₁ H₂) :
    IsFieldHopfGalois K L H₁ ↔ IsFieldHopfGalois K L H₂ := by
  rw [PaperLib.HopfAlgebra.isFieldHopfGalois_iff, PaperLib.HopfAlgebra.isFieldHopfGalois_iff,
    ← e.fieldGaloisMap_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact Function.Bijective.of_comp_iff (fieldGaloisMap K L H₂)
    (TensorProduct.congr (LinearEquiv.refl K L) e.toBialgEquiv.toLinearEquiv).bijective

theorem isFieldHopfGalois (e : FieldHopfGaloisEquiv K L H₁ H₂) [IsFieldHopfGalois K L H₁] :
    IsFieldHopfGalois K L H₂ :=
  e.isFieldHopfGalois_iff.mp inferInstance

/-- Order isomorphism between the Hopf $K$-subalgebra posets of $H_1$ and $H_2$ induced by a
`FieldHopfGaloisEquiv`. -/
@[expose]
def hopfSubalgebraOrderIso (e : FieldHopfGaloisEquiv K L H₁ H₂) :
    {A : Subalgebra K H₁ // A.IsHopfSubalgebra} ≃o
      {A : Subalgebra K H₂ // A.IsHopfSubalgebra} :=
  BialgEquiv.hopfSubalgebraOrderIso e.toBialgEquiv

@[simp, grind =]
theorem coe_hopfSubalgebraOrderIso_apply (e : FieldHopfGaloisEquiv K L H₁ H₂)
    (A : {A : Subalgebra K H₁ // A.IsHopfSubalgebra}) :
    (e.hopfSubalgebraOrderIso A).val = A.val.map e.toBialgEquiv.toAlgEquiv.toAlgHom := rfl

end FieldHopfGaloisEquiv

/-- A $K$-Hopf algebra `H` acting as a left module algebra on `L/K` defines a **minimal**
field Hopf–Galois structure (`PaperLib.HopfAlgebra.IsMinimalFieldHopfGalois`) if it is a field
Hopf–Galois structure with $\dim_K(H) \neq 1$ whose only Hopf $K$-subalgebras are $\bot$ and
$\top$. -/
@[expose]
def IsMinimalFieldHopfGalois (K L H : Type*) [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] : Prop :=
  IsFieldHopfGalois K L H ∧
    Module.finrank K H ≠ 1 ∧ ∀ A : Subalgebra K H, A.IsHopfSubalgebra → A = ⊥ ∨ A = ⊤

theorem isMinimalFieldHopfGalois_def (K L H : Type*) [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] :
    IsMinimalFieldHopfGalois K L H =
      (IsFieldHopfGalois K L H ∧
        Module.finrank K H ≠ 1 ∧ ∀ A : Subalgebra K H, A.IsHopfSubalgebra → A = ⊥ ∨ A = ⊤) := rfl

@[grind =]
theorem isMinimalFieldHopfGalois_iff {K L H : Type*} [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] :
    IsMinimalFieldHopfGalois K L H ↔
      IsFieldHopfGalois K L H ∧
        Module.finrank K H ≠ 1 ∧ ∀ A : Subalgebra K H, A.IsHopfSubalgebra → A = ⊥ ∨ A = ⊤ :=
  Iff.rfl

/-- Minimality of field Hopf–Galois structures is invariant under `FieldHopfGaloisEquiv`. -/
theorem FieldHopfGaloisEquiv.isMinimalFieldHopfGalois_iff {K L H₁ H₂ : Type*} [Field K] [Field L]
    [Algebra K L] [Ring H₁] [HopfAlgebra K H₁] [Module H₁ L] [IsScalarTower K H₁ L]
    [Bialgebra.LeftModuleAlgebra K H₁ L]
    [Ring H₂] [HopfAlgebra K H₂] [Module H₂ L] [IsScalarTower K H₂ L]
    [Bialgebra.LeftModuleAlgebra K H₂ L]
    (e : FieldHopfGaloisEquiv K L H₁ H₂) :
    IsMinimalFieldHopfGalois K L H₁ ↔ IsMinimalFieldHopfGalois K L H₂ := by
  rw [PaperLib.HopfAlgebra.isMinimalFieldHopfGalois_iff,
    PaperLib.HopfAlgebra.isMinimalFieldHopfGalois_iff, e.toBialgEquiv.toLinearEquiv.finrank_eq]
  refine and_congr e.isFieldHopfGalois_iff (and_congr_right fun _ ↦ ⟨fun h₁ B hB ↦ ?_,
      fun h₂ A hA ↦ ?_⟩)
  · rcases h₁ (e.hopfSubalgebraOrderIso.symm ⟨B, hB⟩).val
        (e.hopfSubalgebraOrderIso.symm ⟨B, hB⟩).property with hbot | htop
    · left
      have hb : e.hopfSubalgebraOrderIso.symm ⟨B, hB⟩ = ⊥ := Subtype.ext hbot
      exact congrArg Subtype.val ((e.hopfSubalgebraOrderIso.symm_apply_eq.mp hb).trans
        e.hopfSubalgebraOrderIso.map_bot)
    · right
      have ht : e.hopfSubalgebraOrderIso.symm ⟨B, hB⟩ = ⊤ := Subtype.ext htop
      exact congrArg Subtype.val ((e.hopfSubalgebraOrderIso.symm_apply_eq.mp ht).trans
        e.hopfSubalgebraOrderIso.map_top)
  · rcases h₂ (e.hopfSubalgebraOrderIso ⟨A, hA⟩).val
        (e.hopfSubalgebraOrderIso ⟨A, hA⟩).property with hbot | htop
    · left
      have hb : e.hopfSubalgebraOrderIso ⟨A, hA⟩ = ⊥ := Subtype.ext hbot
      exact congrArg Subtype.val ((e.hopfSubalgebraOrderIso.eq_symm_apply.mpr hb).trans
        e.hopfSubalgebraOrderIso.symm.map_bot)
    · right
      have ht : e.hopfSubalgebraOrderIso ⟨A, hA⟩ = ⊤ := Subtype.ext htop
      exact congrArg Subtype.val ((e.hopfSubalgebraOrderIso.eq_symm_apply.mpr ht).trans
        e.hopfSubalgebraOrderIso.symm.map_top)

end FieldHopfGaloisEquiv

end HopfAlgebra

/-! ### 3. Regular Permutation Embeddings and Greither–Pareigis Subgroups -/

namespace Equiv.Perm

section RegularSubgroups

variable (G : Type*) [Group G]

/-- The **left regular homomorphism** `G →* Equiv.Perm G` sending `τ` to `Equiv.mulLeft τ`
(`σ ↦ τ * σ`). -/
@[expose]
def leftRegularHom : G →* Equiv.Perm G where
  toFun := Equiv.mulLeft
  map_one' := by ext x; exact one_mul x
  map_mul' τ₁ τ₂ := by ext x; exact mul_assoc τ₁ τ₂ x

theorem leftRegularHom_def (τ : G) : leftRegularHom G τ = Equiv.mulLeft τ := rfl

variable {G} in
@[simp, grind =]
theorem leftRegularHom_apply (τ σ : G) : leftRegularHom G τ σ = τ * σ := rfl

theorem leftRegularHom_injective : Function.Injective (leftRegularHom G) :=
  fun _ _ h ↦ by simpa using Equiv.congr_fun h 1

/-- The **right regular homomorphism** `G →* Equiv.Perm G` sending `γ` to `Equiv.mulRight γ⁻¹`
(`σ ↦ σ * γ⁻¹`). -/
@[expose]
def rightRegularHom : G →* Equiv.Perm G where
  toFun γ := Equiv.mulRight γ⁻¹
  map_one' := by ext x; simp
  map_mul' γ₁ γ₂ := by ext x; simp [mul_assoc]

theorem rightRegularHom_def (γ : G) : rightRegularHom G γ = Equiv.mulRight γ⁻¹ := rfl

variable {G} in
@[simp, grind =]
theorem rightRegularHom_apply (γ σ : G) : rightRegularHom G γ σ = σ * γ⁻¹ := rfl

theorem rightRegularHom_injective : Function.Injective (rightRegularHom G) :=
  fun _ _ h ↦ inv_injective (by simpa using Equiv.congr_fun h 1)

/-- The **left regular subgroup** `(leftRegularHom G).range ≤ Equiv.Perm G`. -/
@[expose]
def leftRegularSubgroup : Subgroup (Equiv.Perm G) := (leftRegularHom G).range

theorem leftRegularSubgroup_def : leftRegularSubgroup G = (leftRegularHom G).range := rfl

/-- The **right regular subgroup** `(rightRegularHom G).range ≤ Equiv.Perm G`. -/
@[expose]
def rightRegularSubgroup : Subgroup (Equiv.Perm G) := (rightRegularHom G).range

theorem rightRegularSubgroup_def : rightRegularSubgroup G = (rightRegularHom G).range := rfl

variable {G} in
/-- A subgroup `N : Subgroup (Equiv.Perm G)` is a **Greither–Pareigis subgroup**
(`PaperLib.Equiv.Perm.IsGreitherPareigisSubgroup`) if it acts regularly on `G` and is normalized by
`Equiv.mulLeft τ` for every `τ : G`. -/
class IsGreitherPareigisSubgroup (N : Subgroup (Equiv.Perm G)) : Prop where
  /-- Regularity (sharp transitivity) of `N` on `G`. -/
  existsUnique_apply : ∀ x y : G, ∃! ν : N, (ν : Equiv.Perm G) x = y
  /-- Normalization of `N` under conjugation by left translations `Equiv.mulLeft τ`. -/
  mulLeft_conj_mem : ∀ (τ : G) {ν : Equiv.Perm G},
    ν ∈ N → Equiv.mulLeft τ * ν * (Equiv.mulLeft τ)⁻¹ ∈ N

variable {G} in
theorem isGreitherPareigisSubgroup_def (N : Subgroup (Equiv.Perm G)) :
    IsGreitherPareigisSubgroup N =
      ((∀ x y : G, ∃! ν : N, (ν : Equiv.Perm G) x = y) ∧
        ∀ (τ : G) (ν : Equiv.Perm G), ν ∈ N → Equiv.mulLeft τ * ν * (Equiv.mulLeft τ)⁻¹ ∈ N) :=
  propext ⟨fun h ↦ ⟨h.existsUnique_apply, fun τ _ hν ↦ h.mulLeft_conj_mem τ hν⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun τ {_} hν ↦ h₂ τ _ hν⟩⟩

variable {G} in
@[grind =]
theorem isGreitherPareigisSubgroup_iff {N : Subgroup (Equiv.Perm G)} :
    IsGreitherPareigisSubgroup N ↔
      (∀ x y : G, ∃! ν : N, (ν : Equiv.Perm G) x = y) ∧
        ∀ (τ : G) (ν : Equiv.Perm G), ν ∈ N → Equiv.mulLeft τ * ν * (Equiv.mulLeft τ)⁻¹ ∈ N :=
  ⟨fun h ↦ ⟨h.existsUnique_apply, fun τ _ hν ↦ h.mulLeft_conj_mem τ hν⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun τ {_} hν ↦ h₂ τ _ hν⟩⟩

variable {G} in
/-- Conjugation action `τ ↦ (ν ↦ mulLeft τ * ν * (mulLeft τ)⁻¹)` on a Greither–Pareigis
subgroup `N`. -/
@[expose]
def mulLeftConjAut (N : Subgroup (Equiv.Perm G))
    [IsGreitherPareigisSubgroup N] : G →* MulAut N where
  toFun τ :=
    { toFun := fun ν ↦ ⟨Equiv.mulLeft τ * ν.val * (Equiv.mulLeft τ)⁻¹,
        IsGreitherPareigisSubgroup.mulLeft_conj_mem τ ν.property⟩
      invFun := fun ν ↦ ⟨Equiv.mulLeft τ⁻¹ * ν.val * (Equiv.mulLeft τ⁻¹)⁻¹,
        IsGreitherPareigisSubgroup.mulLeft_conj_mem τ⁻¹ ν.property⟩
      left_inv := fun ν ↦ Subtype.ext <| by
        dsimp only
        have h : Equiv.mulLeft τ⁻¹ = (Equiv.mulLeft τ)⁻¹ := Equiv.inv_mulLeft τ ▸ rfl
        rw [h]; group
      right_inv := fun ν ↦ Subtype.ext <| by
        dsimp only
        have h : Equiv.mulLeft τ⁻¹ = (Equiv.mulLeft τ)⁻¹ := Equiv.inv_mulLeft τ ▸ rfl
        rw [h]; group
      map_mul' := fun ν₁ ν₂ ↦ Subtype.ext <| by
        change Equiv.mulLeft τ * (ν₁.val * ν₂.val) * (Equiv.mulLeft τ)⁻¹ =
          (Equiv.mulLeft τ * ν₁.val * (Equiv.mulLeft τ)⁻¹) *
            (Equiv.mulLeft τ * ν₂.val * (Equiv.mulLeft τ)⁻¹)
        group }
  map_one' := MulEquiv.ext fun ν ↦ Subtype.ext <| by
    change Equiv.mulLeft 1 * ν.val * (Equiv.mulLeft 1)⁻¹ = ν.val
    rw [← leftRegularHom_def, map_one]; group
  map_mul' τ₁ τ₂ := MulEquiv.ext fun ν ↦ Subtype.ext <| by
    change Equiv.mulLeft (τ₁ * τ₂) * ν.val * (Equiv.mulLeft (τ₁ * τ₂))⁻¹ =
      Equiv.mulLeft τ₁ * (Equiv.mulLeft τ₂ * ν.val * (Equiv.mulLeft τ₂)⁻¹) * (Equiv.mulLeft τ₁)⁻¹
    rw [← leftRegularHom_def, ← leftRegularHom_def, ← leftRegularHom_def, map_mul]; group

variable {G} in
@[simp, grind =]
theorem coe_mulLeftConjAut_apply {N : Subgroup (Equiv.Perm G)}
    [IsGreitherPareigisSubgroup N] (τ : G) (ν : N) :
    (mulLeftConjAut N τ ν : Equiv.Perm G) = Equiv.mulLeft τ * ν.val * (Equiv.mulLeft τ)⁻¹ := rfl

/-- `rightRegularSubgroup G` is a Greither–Pareigis subgroup on `G`. -/
instance instIsGreitherPareigisSubgroupRightRegular :
    IsGreitherPareigisSubgroup (rightRegularSubgroup G) where
  existsUnique_apply x y := by
    refine ⟨⟨rightRegularHom G (y⁻¹ * x), y⁻¹ * x, rfl⟩, by change x * (y⁻¹ * x)⁻¹ = y; group, ?_⟩
    rintro ⟨_, γ, rfl⟩ hγ
    apply Subtype.ext; change rightRegularHom G γ = rightRegularHom G (y⁻¹ * x); congr 1
    have h1 : γ⁻¹ = x⁻¹ * y := eq_inv_mul_of_mul_eq (hγ : x * γ⁻¹ = y)
    exact inv_injective (h1.trans (by group : x⁻¹ * y = (y⁻¹ * x)⁻¹))
  mulLeft_conj_mem τ {_} := by
    rintro ⟨γ, rfl⟩
    refine ⟨γ, Equiv.ext fun σ ↦ ?_⟩
    simp only [_root_.Equiv.Perm.mul_apply, Equiv.inv_mulLeft, rightRegularHom_apply]
    change σ * γ⁻¹ = τ * ((τ⁻¹ * σ) * γ⁻¹); group

theorem isGreitherPareigisSubgroup_rightRegularSubgroup :
    IsGreitherPareigisSubgroup (rightRegularSubgroup G) := inferInstance

/-- `leftRegularSubgroup G` is a Greither–Pareigis subgroup on `G`. -/
instance instIsGreitherPareigisSubgroupLeftRegular :
    IsGreitherPareigisSubgroup (leftRegularSubgroup G) where
  existsUnique_apply x y := by
    refine ⟨⟨leftRegularHom G (y * x⁻¹), y * x⁻¹, rfl⟩, by change (y * x⁻¹) * x = y; group, ?_⟩
    rintro ⟨_, τ, rfl⟩ hτ
    apply Subtype.ext; change leftRegularHom G τ = leftRegularHom G (y * x⁻¹); congr 1
    exact eq_mul_inv_of_mul_eq hτ
  mulLeft_conj_mem τ {_} := by
    rintro ⟨γ, rfl⟩
    refine ⟨τ * γ * τ⁻¹, Equiv.ext fun σ ↦ ?_⟩
    simp only [_root_.Equiv.Perm.mul_apply, Equiv.inv_mulLeft, leftRegularHom_apply]
    change (τ * γ * τ⁻¹) * σ = τ * (γ * (τ⁻¹ * σ)); group

theorem isGreitherPareigisSubgroup_leftRegularSubgroup :
    IsGreitherPareigisSubgroup (leftRegularSubgroup G) := inferInstance

/-- `leftRegularSubgroup G = rightRegularSubgroup G` if and only if `G` is commutative. -/
theorem leftRegularSubgroup_eq_rightRegularSubgroup_iff :
    leftRegularSubgroup G = rightRegularSubgroup G ↔ Std.Commutative (· * · : G → G → G) := by
  constructor
  · intro hEq
    refine ⟨fun a b ↦ ?_⟩
    rcases (hEq ▸ ⟨a, rfl⟩ : leftRegularHom G a ∈ rightRegularSubgroup G) with ⟨γ, hγ⟩
    have h1 : γ⁻¹ = a := by simpa using Equiv.congr_fun hγ 1
    simpa [h1] using (Equiv.congr_fun hγ b).symm
  · intro hcomm
    ext π; constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a⁻¹, Equiv.ext fun σ ↦ by
        rw [rightRegularHom_apply, inv_inv, leftRegularHom_apply]; exact hcomm.comm σ a⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨γ⁻¹, Equiv.ext fun σ ↦ by
        rw [leftRegularHom_apply, rightRegularHom_apply]; exact hcomm.comm γ⁻¹ σ⟩

end RegularSubgroups

end Equiv.Perm

/-! ### 4. Galois Splitting of `L ⊗[K] L` and Forward Greither–Pareigis Theory -/

namespace HopfAlgebra

section GaloisSplitting

private lemma scalarAut_smul_eq_map {K L V : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] [AddCommMonoid V] [Module K V] (σ : L ≃ₐ[K] L) (z : L ⊗[K] V) :
    σ • z = TensorProduct.map σ.toLinearMap LinearMap.id z := by
  induction z using TensorProduct.inductionOn with
  | tmul c v => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy]

/-- The canonical Galois splitting $L$-algebra homomorphism
`L ⊗[K] L →ₐ[L] ((L ≃ₐ[K] L) → L)` sending `c ⊗ₜ y` to `σ ↦ c * σ y`. -/
noncomputable def galoisSplitAlgHom (K L : Type*) [Field K] [Field L] [Algebra K L] :
    L ⊗[K] L →ₐ[L] ((L ≃ₐ[K] L) → L) :=
  AlgHom.pi fun σ : L ≃ₐ[K] L ↦ AlgHom.liftEquiv K L L L σ.toAlgHom

@[simp, grind =]
theorem galoisSplitAlgHom_tmul_apply {K L : Type*} [Field K] [Field L] [Algebra K L]
    (c y : L) (σ : L ≃ₐ[K] L) :
    galoisSplitAlgHom K L (c ⊗ₜ[K] y) σ = c * σ y := by
  simp [galoisSplitAlgHom]

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem galoisSplitAlgHom_bijective : Function.Bijective (galoisSplitAlgHom K L) := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  have hinj_chars : Function.Injective
      (fun σ : L ≃ₐ[K] L ↦ AlgHom.liftEquiv K L L L σ.toAlgHom) :=
    fun _ _ h ↦ AlgEquiv.ext fun y ↦ by simpa using DFunLike.congr_fun h (1 ⊗ₜ[K] y)
  have hsurj := AlgHom.surjective_pi_of_injective _ hinj_chars
  have hdim : Module.finrank L (L ⊗[K] L) = Module.finrank L ((L ≃ₐ[K] L) → L) := by
    rw [Module.finrank_tensorProduct, Module.finrank_self, one_mul, Module.finrank_pi,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (galoisSplitAlgHom K L).toLinearMap) hdim).mpr hsurj, hsurj⟩

/-- The **Galois splitting equivalence** `L ⊗[K] L ≃ₐ[L] ((L ≃ₐ[K] L) → L)` sending `c ⊗ₜ y` to
`σ ↦ c * σ y`. -/
noncomputable def galoisSplitAlgEquiv : L ⊗[K] L ≃ₐ[L] ((L ≃ₐ[K] L) → L) :=
  AlgEquiv.ofBijective (galoisSplitAlgHom K L) (galoisSplitAlgHom_bijective K L)

theorem galoisSplitAlgEquiv_def :
    galoisSplitAlgEquiv K L =
      AlgEquiv.ofBijective (galoisSplitAlgHom K L) (galoisSplitAlgHom_bijective K L) := by
  rw [galoisSplitAlgEquiv]

variable {K L} in
@[simp, grind =]
theorem galoisSplitAlgEquiv_tmul_apply (c y : L) (σ : L ≃ₐ[K] L) :
    galoisSplitAlgEquiv K L (c ⊗ₜ[K] y) σ = c * σ y := by
  simp [galoisSplitAlgEquiv]

/-- The primitive orthogonal idempotent `e_ρ ∈ L ⊗[K] L` corresponding to `Pi.single ρ 1` under
`galoisSplitAlgEquiv K L`. -/
noncomputable def galoisIdempotent (ρ : L ≃ₐ[K] L) : L ⊗[K] L :=
  have := Classical.decEq (L ≃ₐ[K] L)
  (galoisSplitAlgEquiv K L).symm (Pi.single ρ 1)

variable {K L} in
theorem galoisSplitAlgEquiv_smul_apply (τ σ : L ≃ₐ[K] L) (z : L ⊗[K] L) :
    galoisSplitAlgEquiv K L (τ • z) σ = τ (galoisSplitAlgEquiv K L z (τ⁻¹ * σ)) := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    simp only [TauCeti.ScalarAut.smul_tmul, galoisSplitAlgEquiv_tmul_apply, map_mul,
      AlgEquiv.mul_apply]
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  | add x y hx hy =>
    rw [smul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, hx, hy]

variable {K L} in
/-- The scalar-factor Galois action permutes primitive idempotents by left multiplication:
`τ • galoisIdempotent K L ρ = galoisIdempotent K L (τ * ρ)`. -/
@[simp, grind =]
theorem smul_galoisIdempotent (τ ρ : L ≃ₐ[K] L) :
    τ • galoisIdempotent K L ρ = galoisIdempotent K L (τ * ρ) := by
  classical
  apply (galoisSplitAlgEquiv K L).injective
  ext σ
  rw [galoisSplitAlgEquiv_smul_apply, galoisIdempotent, galoisIdempotent]
  change τ ((galoisSplitAlgEquiv K L ((galoisSplitAlgEquiv K L).symm (Pi.single ρ 1)))
    (τ⁻¹ * σ)) =
    (galoisSplitAlgEquiv K L ((galoisSplitAlgEquiv K L).symm (Pi.single (τ * ρ) 1))) σ
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  by_cases h : σ = τ * ρ
  · subst h; simp
  · have h' : τ⁻¹ * σ ≠ ρ := fun hc ↦ h (by rw [← hc, ← mul_assoc, mul_inv_cancel, one_mul])
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

private noncomputable def galoisLinearCombEquiv : ((L ≃ₐ[K] L) → L) ≃ₗ[K] (L →ₗ[K] L) := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  let f : ((L ≃ₐ[K] L) → L) →ₗ[K] (L →ₗ[K] L) :=
    { toFun := fun v ↦
        { toFun := fun y ↦ ∑ ρ : L ≃ₐ[K] L, v ρ * ρ y
          map_add' := fun y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c y ↦ by
            simp only [RingHom.id_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun ρ _ ↦ by ring }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ LinearMap.ext fun y ↦ by
        change (∑ ρ : L ≃ₐ[K] L, (c • v) ρ * ρ y) = c • ∑ ρ : L ≃ₐ[K] L, v ρ * ρ y
        simp only [Pi.smul_apply, Algebra.smul_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ ↦ by ring }
  have hinj : Function.Injective f := fun v₁ v₂ hv ↦ by
    have hli : LinearIndependent L (fun ρ : L ≃ₐ[K] L ↦ (ρ : L → L)) :=
      (linearIndependent_monoidHom L L).comp
        (fun ρ ↦ ρ.toRingHom.toMonoidHom)
        (fun _ _ hστ ↦ AlgEquiv.ext fun y ↦ congrArg (fun m : L →* L ↦ m y) hστ)
    have hsub : ∑ ρ : L ≃ₐ[K] L, (v₁ ρ - v₂ ρ) • (ρ : L → L) = 0 := by
      ext y
      have hy := LinearMap.congr_fun hv y
      change (∑ ρ : L ≃ₐ[K] L, v₁ ρ * ρ y) = ∑ ρ : L ≃ₐ[K] L, v₂ ρ * ρ y at hy
      simp [sub_mul, Finset.sum_sub_distrib, sub_eq_zero.mpr hy]
    ext ρ
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hsub ρ)
  have hdim : Module.finrank K ((L ≃ₐ[K] L) → L) = Module.finrank K (L →ₗ[K] L) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank K L,
      Module.finrank_linearMap K K L L]
  exact LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

end GaloisSplitting

section GreitherPareigisForward

section BaseChangeAction

variable {K L H : Type*} [Field K] [Field L] [Algebra K L] [Ring H] [Algebra K H]
  [Module H L] [IsScalarTower K H L]

variable (K L H) in
private noncomputable def actEndAlgHom : H →ₐ[K] (L →ₗ[K] L) where
  toFun h :=
    { toFun := (h • ·)
      map_add' := smul_add h
      map_smul' := fun c y ↦ smul_comm_tower c h y }
  map_one' := LinearMap.ext (one_smul H)
  map_mul' h₁ h₂ := LinearMap.ext (mul_smul h₁ h₂)
  map_zero' := LinearMap.ext fun y ↦ zero_smul H y
  map_add' h₁ h₂ := LinearMap.ext fun y ↦ add_smul h₁ h₂ y
  commutes' c := LinearMap.ext fun y ↦ by
    change algebraMap K H c • y = c • y
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

variable (K L H) in
private noncomputable def baseChangeEndAlgHom : H →ₐ[K] (L ⊗[K] L →ₗ[L] L ⊗[K] L) where
  toFun h := LinearMap.baseChange L (actEndAlgHom K L H h)
  map_one' := LinearMap.ext fun z ↦ by
    rw [map_one]
    induction z using TensorProduct.inductionOn with
    | tmul d y => rw [LinearMap.baseChange_tmul]; rfl
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  map_mul' h₁ h₂ := LinearMap.ext fun z ↦ by
    rw [map_mul]
    induction z using TensorProduct.inductionOn with
    | tmul d y =>
      rw [LinearMap.baseChange_tmul]
      change d ⊗ₜ[K] (actEndAlgHom K L H h₁ (actEndAlgHom K L H h₂ y)) =
        LinearMap.baseChange L (actEndAlgHom K L H h₁)
          (LinearMap.baseChange L (actEndAlgHom K L H h₂) (d ⊗ₜ[K] y))
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  map_zero' := LinearMap.ext fun z ↦ by
    rw [map_zero]
    induction z using TensorProduct.inductionOn with
    | tmul d y => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  map_add' h₁ h₂ := LinearMap.ext fun z ↦ by
    rw [map_add]
    induction z using TensorProduct.inductionOn with
    | tmul d y => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
  commutes' c := LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul d y =>
      rw [LinearMap.baseChange_tmul, AlgHom.commutes]
      change d ⊗ₜ[K] (c • y) = (algebraMap K (L ⊗[K] L →ₗ[L] L ⊗[K] L) c) (d ⊗ₜ[K] y)
      rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
        ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    | add u v hu hv => rw [map_add, map_add, hu, hv]

variable (K L H) in
/-- Base-changed representation `L ⊗[K] H →ₐ[L] (L ⊗[K] L →ₗ[L] L ⊗[K] L)` sending `c ⊗ₜ h` to
`d ⊗ₜ y ↦ (c * d) ⊗ₜ (h • y)`. -/
noncomputable def baseChangeActAlgHom : L ⊗[K] H →ₐ[L] (L ⊗[K] L →ₗ[L] L ⊗[K] L) :=
  AlgHom.liftEquiv K L H (L ⊗[K] L →ₗ[L] L ⊗[K] L) (baseChangeEndAlgHom K L H)

/-- On pure tensors, `baseChangeActAlgHom` sends `c ⊗ₜ h` and `d ⊗ₜ y` to `(c * d) ⊗ₜ (h • y)`. -/
@[simp, grind =]
theorem baseChangeActAlgHom_tmul_tmul (c : L) (h : H) (d y : L) :
    baseChangeActAlgHom K L H (c ⊗ₜ[K] h) (d ⊗ₜ[K] y) = (c * d) ⊗ₜ[K] (h • y) := by
  rw [baseChangeActAlgHom, AlgHom.liftEquiv_tmul, LinearMap.smul_apply]
  change c • LinearMap.baseChange L (actEndAlgHom K L H h) (d ⊗ₜ[K] y) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

/-- Galois equivariance of the base-changed action on `L ⊗[K] L`:
`τ • (baseChangeActAlgHom K L H b z) = baseChangeActAlgHom K L H (τ • b) (τ • z)`. -/
theorem baseChangeActAlgHom_smul (τ : L ≃ₐ[K] L) (b : L ⊗[K] H) (z : L ⊗[K] L) :
    τ • (baseChangeActAlgHom K L H b z) = baseChangeActAlgHom K L H (τ • b) (τ • z) := by
  induction b using TensorProduct.inductionOn with
  | tmul c h =>
    induction z using TensorProduct.inductionOn with
    | tmul d y =>
      simp only [TauCeti.ScalarAut.smul_tmul, baseChangeActAlgHom_tmul_tmul, map_mul]
    | add z₁ z₂ hz₁ hz₂ => rw [map_add, smul_add, smul_add, map_add, hz₁, hz₂]
  | add b₁ b₂ hb₁ hb₂ =>
    rw [map_add, LinearMap.add_apply, smul_add, smul_add, map_add, LinearMap.add_apply, hb₁, hb₂]

variable (K L H) in
private noncomputable def baseChangeMulBilin (b₁ b₂ : L ⊗[K] H) :
    (L ⊗[K] L) →ₗ[L] (L ⊗[K] L) →ₗ[L] (L ⊗[K] L) where
  toFun z₁ :=
    { toFun := fun z₂ ↦ baseChangeActAlgHom K L H b₁ z₁ * baseChangeActAlgHom K L H b₂ z₂
      map_add' := fun u v ↦ by rw [map_add, mul_add]
      map_smul' := fun c u ↦ by rw [map_smul, mul_smul_comm]; rfl }
  map_add' u v := LinearMap.ext fun w ↦ by simp only [map_add, add_mul]; rfl
  map_smul' c u := LinearMap.ext fun w ↦ by simp only [map_smul, smul_mul_assoc]; rfl

variable (K L H) in
private noncomputable def baseChangeComulActMap :
    (L ⊗[K] H) ⊗[L] (L ⊗[K] H) →ₗ[L] (L ⊗[K] L) →ₗ[L] (L ⊗[K] L) →ₗ[L] (L ⊗[K] L) :=
  TensorProduct.lift
    { toFun := fun b₁ ↦
        { toFun := fun b₂ ↦ baseChangeMulBilin K L H b₁ b₂
          map_add' := fun u v ↦ LinearMap.ext fun z₁ ↦ LinearMap.ext fun z₂ ↦ by
            simp [baseChangeMulBilin, map_add, mul_add]
          map_smul' := fun c u ↦ LinearMap.ext fun z₁ ↦ LinearMap.ext fun z₂ ↦ by
            simp [baseChangeMulBilin, map_smul] }
      map_add' := fun u v ↦ LinearMap.ext fun b₂ ↦ LinearMap.ext fun z₁ ↦ LinearMap.ext fun z₂ ↦ by
        simp [baseChangeMulBilin, map_add, add_mul]
      map_smul' := fun c u ↦ LinearMap.ext fun b₂ ↦ LinearMap.ext fun z₁ ↦ LinearMap.ext fun z₂ ↦ by
        simp [baseChangeMulBilin, map_smul] }

private theorem baseChangeComulActMap_sum {ι : Type*}
    (s : Finset ι) (g : ι → (L ⊗[K] H) ⊗[L] (L ⊗[K] H)) (z₁ z₂ : L ⊗[K] L) :
    baseChangeComulActMap K L H (∑ i ∈ s, g i) z₁ z₂ =
      ∑ i ∈ s, baseChangeComulActMap K L H (g i) z₁ z₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, LinearMap.add_apply, LinearMap.add_apply, ih,
      Finset.sum_insert ha]

variable (K L H) in
/-- Base-changed representation transported across `galoisSplitAlgEquiv K L` to act on
`(L ≃ₐ[K] L) → L`. -/
noncomputable def splitActAlgHom [FiniteDimensional K L] [IsGalois K L] :
    L ⊗[K] H →ₐ[L] (((L ≃ₐ[K] L) → L) →ₗ[L] ((L ≃ₐ[K] L) → L)) where
  toFun b :=
    (galoisSplitAlgEquiv K L).toLinearEquiv.toLinearMap.comp
      ((baseChangeActAlgHom K L H b).comp
        (galoisSplitAlgEquiv K L).symm.toLinearEquiv.toLinearMap)
  map_one' := LinearMap.ext fun f ↦ by simp
  map_mul' b₁ b₂ := LinearMap.ext fun f ↦ by simp [map_mul]
  map_zero' := LinearMap.ext fun f ↦ by simp
  map_add' b₁ b₂ := LinearMap.ext fun f ↦ by simp [map_add]
  commutes' c := LinearMap.ext fun f ↦ by simp [Algebra.algebraMap_eq_smul_one]

/-- Compatibility of `splitActAlgHom` with `galoisSplitAlgEquiv` and `baseChangeActAlgHom`. -/
@[simp, grind =]
theorem splitActAlgHom_apply_galoisSplit [FiniteDimensional K L] [IsGalois K L]
    (b : L ⊗[K] H) (z : L ⊗[K] L) :
    splitActAlgHom K L H b (galoisSplitAlgEquiv K L z) =
      galoisSplitAlgEquiv K L (baseChangeActAlgHom K L H b z) := by
  simp [splitActAlgHom]

variable (K L H) in
/-- Coordinate evaluation map `Ψ_σ : L ⊗[K] H →ₗ[L] ((L ≃ₐ[K] L) → L)` sending `b` to
`ρ ↦ splitActAlgHom K L H b (Pi.single ρ 1) σ`. -/
noncomputable def splitEvalMap [FiniteDimensional K L] [IsGalois K L] (σ : L ≃ₐ[K] L) :
    L ⊗[K] H →ₗ[L] ((L ≃ₐ[K] L) → L) := by
  classical
  exact
    { toFun := fun b ρ ↦ splitActAlgHom K L H b (Pi.single ρ 1) σ
      map_add' := fun b₁ b₂ ↦ funext fun ρ ↦ by simp [map_add]
      map_smul' := fun c b ↦ funext fun ρ ↦ by simp [map_smul] }

/-- Evaluation formula for `splitEvalMap` on any `DecidableEq (L ≃ₐ[K] L)` instance. -/
@[simp, grind =]
theorem splitEvalMap_apply [FiniteDimensional K L] [IsGalois K L]
    [inst : DecidableEq (L ≃ₐ[K] L)] (σ : L ≃ₐ[K] L) (b : L ⊗[K] H) (ρ : L ≃ₐ[K] L) :
    splitEvalMap K L H σ b ρ = splitActAlgHom K L H b (Pi.single ρ 1) σ := by
  rw [splitEvalMap]
  change splitActAlgHom K L H b
      (@Pi.single (L ≃ₐ[K] L) (fun _ ↦ L) _ (Classical.decEq _) ρ 1) σ =
    splitActAlgHom K L H b
      (@Pi.single (L ≃ₐ[K] L) (fun _ ↦ L) _ inst ρ 1) σ
  rw [Subsingleton.elim (Classical.decEq (L ≃ₐ[K] L)) inst]

private theorem splitEvalMap_apply_eq [FiniteDimensional K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L) (b : L ⊗[K] H) (ρ : L ≃ₐ[K] L) :
    splitEvalMap K L H σ b ρ =
      galoisSplitAlgEquiv K L (baseChangeActAlgHom K L H b (galoisIdempotent K L ρ)) σ := by
  classical
  rw [splitEvalMap_apply, galoisIdempotent, splitActAlgHom]; simp

private theorem splitEvalMap_eq_of_one [FiniteDimensional K L] [IsGalois K L]
    (σ : L ≃ₐ[K] L) (b : L ⊗[K] H) (ρ : L ≃ₐ[K] L) :
    splitEvalMap K L H σ b ρ = σ (splitEvalMap K L H 1 (σ⁻¹ • b) (σ⁻¹ * ρ)) := by
  rw [splitEvalMap_apply_eq, splitEvalMap_apply_eq, ← smul_galoisIdempotent σ⁻¹ ρ,
    ← baseChangeActAlgHom_smul, galoisSplitAlgEquiv_smul_apply, inv_inv, mul_one]
  exact (σ.apply_symm_apply _).symm

end BaseChangeAction

private theorem baseChangeActAlgHom_one {K L H : Type*} [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] (b : L ⊗[K] H) :
    baseChangeActAlgHom K L H b 1 = Coalgebra.counit (R := L) b • (1 : L ⊗[K] L) := by
  induction b using TensorProduct.inductionOn with
  | tmul c h =>
    change baseChangeActAlgHom K L H (c ⊗ₜ[K] h) (1 ⊗ₜ[K] 1) = _
    rw [baseChangeActAlgHom_tmul_tmul, Bialgebra.LeftModuleAlgebra.smul_one (k := K), mul_one,
      TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.TensorProduct.one_def,
      ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    simp [Algebra.smul_def, mul_comm]
  | add b₁ b₂ hb₁ hb₂ =>
    rw [map_add, LinearMap.add_apply, map_add, add_smul, hb₁, hb₂]

private theorem baseChangeActAlgHom_mul {K L H : Type*} [Field K] [Field L] [Algebra K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] (b : L ⊗[K] H) (z₁ z₂ : L ⊗[K] L) :
    baseChangeActAlgHom K L H b (z₁ * z₂) =
      baseChangeComulActMap K L H (Coalgebra.comul (R := L) b) z₁ z₂ := by
  induction b using TensorProduct.inductionOn with
  | tmul c h =>
    induction z₁ using TensorProduct.inductionOn with
    | tmul d₁ y₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul d₂ y₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, baseChangeActAlgHom_tmul_tmul,
          Bialgebra.LeftModuleAlgebra.smul_mul_eq_sum (k := K) (H := H) (A := L) (ℛ K h),
          TensorProduct.tmul_sum, TauCeti.Coalgebra.baseChange_comul_tmul, ← (ℛ K h).eq,
          TensorProduct.tmul_sum, map_sum, baseChangeComulActMap_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          baseChangeComulActMap, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
          baseChangeMulBilin, baseChangeActAlgHom_tmul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul]
        congr 1; ring
      | add w₁ w₂ hw₁ hw₂ => rw [mul_add, map_add, map_add, hw₁, hw₂]
    | add u₁ u₂ hu₁ hu₂ => rw [add_mul, map_add, map_add, LinearMap.add_apply, hu₁, hu₂]
  | add b₁ b₂ hb₁ hb₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, hb₁, hb₂]

variable (K L H : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L] [Bialgebra.LeftModuleAlgebra K H L]

private theorem splitActAlgHom_one (b : L ⊗[K] H) :
    splitActAlgHom K L H b 1 = Coalgebra.counit (R := L) b • (1 : (L ≃ₐ[K] L) → L) := by
  have h1 : (1 : (L ≃ₐ[K] L) → L) = galoisSplitAlgEquiv K L 1 := (map_one _).symm
  rw [h1, splitActAlgHom_apply_galoisSplit, baseChangeActAlgHom_one, map_smul]

private theorem splitActAlgHom_mul (b : L ⊗[K] H) (f₁ f₂ : (L ≃ₐ[K] L) → L) :
    splitActAlgHom K L H b (f₁ * f₂) =
      ∑ i ∈ (ℛ L b).index,
        splitActAlgHom K L H ((ℛ L b).left i) f₁ *
          splitActAlgHom K L H ((ℛ L b).right i) f₂ := by
  let z₁ := (galoisSplitAlgEquiv K L).symm f₁
  let z₂ := (galoisSplitAlgEquiv K L).symm f₂
  have hf₁ : f₁ = galoisSplitAlgEquiv K L z₁ := (AlgEquiv.apply_symm_apply _ f₁).symm
  have hf₂ : f₂ = galoisSplitAlgEquiv K L z₂ := (AlgEquiv.apply_symm_apply _ f₂).symm
  rw [hf₁, hf₂, ← map_mul, splitActAlgHom_apply_galoisSplit, baseChangeActAlgHom_mul,
    ← (ℛ L b).eq, baseChangeComulActMap_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [baseChangeComulActMap, baseChangeMulBilin, splitActAlgHom_apply_galoisSplit]

omit [Bialgebra.LeftModuleAlgebra K H L] in
private theorem galoisLinearCombEquiv_comp_splitEvalMap_one :
    (galoisLinearCombEquiv K L).toLinearMap.comp
      ((splitEvalMap K L H 1).restrictScalars K) = fieldGaloisMap K L H := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  refine TensorProduct.ext' fun c h ↦ LinearMap.ext fun y ↦ ?_
  have hexp : galoisSplitAlgEquiv K L (1 ⊗ₜ[K] y) =
      ∑ ρ : L ≃ₐ[K] L, ρ y • (Pi.single ρ 1 : (L ≃ₐ[K] L) → L) := by
    ext τ
    rw [galoisSplitAlgEquiv_tmul_apply, one_mul, Finset.sum_apply,
      Finset.sum_eq_single τ (fun ρ _ hρ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hρ)]) (by simp)]
    simp
  have hact := congrArg (fun f ↦ splitActAlgHom K L H (c ⊗ₜ[K] h) f 1) hexp
  rw [splitActAlgHom_apply_galoisSplit, baseChangeActAlgHom_tmul_tmul, mul_one,
    galoisSplitAlgEquiv_tmul_apply, AlgEquiv.one_apply, map_sum, Finset.sum_apply] at hact
  change (∑ ρ : L ≃ₐ[K] L, splitEvalMap K L H 1 (c ⊗ₜ[K] h) ρ * ρ y) = c * (h • y)
  rw [hact]
  exact Finset.sum_congr rfl fun ρ _ ↦ by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, splitEvalMap_apply]

/-- Over a finite Galois extension `L/K`, `H` defines a field Hopf–Galois structure if and only if
the split coordinate evaluation map `splitEvalMap K L H 1` is bijective. -/
theorem isFieldHopfGalois_iff_bijective_splitEvalMap_one :
    IsFieldHopfGalois K L H ↔ Function.Bijective (splitEvalMap K L H 1) := by
  rw [isFieldHopfGalois_iff, ← galoisLinearCombEquiv_comp_splitEvalMap_one K L H,
    LinearMap.coe_comp]
  exact (galoisLinearCombEquiv K L).bijective.of_comp_iff' _

private theorem splitEvalMap_bijective [IsFieldHopfGalois K L H] (σ : L ≃ₐ[K] L) :
    Function.Bijective (splitEvalMap K L H σ) := by
  have h1 := (isFieldHopfGalois_iff_bijective_splitEvalMap_one K L H).mp inferInstance
  refine ⟨fun b₁ b₂ hb ↦ ?_, fun v ↦ ?_⟩
  · have hb' : splitEvalMap K L H 1 (σ⁻¹ • b₁) = splitEvalMap K L H 1 (σ⁻¹ • b₂) := by
      ext τ
      apply σ.injective
      have hτ := congrFun hb (σ * τ)
      rw [splitEvalMap_eq_of_one σ b₁ (σ * τ),
        splitEvalMap_eq_of_one σ b₂ (σ * τ), inv_mul_cancel_left] at hτ
      exact hτ
    simpa using congrArg (σ • ·) (h1.injective hb')
  · obtain ⟨b₀, hb₀⟩ := h1.surjective (fun τ ↦ σ.symm (v (σ * τ)))
    refine ⟨σ • b₀, funext fun ρ ↦ ?_⟩
    rw [splitEvalMap_eq_of_one σ (σ • b₀) ρ, inv_smul_smul, hb₀]
    dsimp only
    rw [mul_inv_cancel_left, σ.apply_symm_apply]

private noncomputable def groupLikeSplitAlgHom (g : GroupLike L (L ⊗[K] H)) :
    ((L ≃ₐ[K] L) → L) →ₐ[L] ((L ≃ₐ[K] L) → L) :=
  AlgHom.ofLinearMap (splitActAlgHom K L H g.val)
    (by rw [splitActAlgHom_one, g.isGroupLikeElem_val.counit_eq_one, one_smul])
    (fun f₁ f₂ ↦ by
      have h1 : baseChangeActAlgHom K L H g.val
          ((galoisSplitAlgEquiv K L).symm f₁ * (galoisSplitAlgEquiv K L).symm f₂) =
          baseChangeActAlgHom K L H g.val ((galoisSplitAlgEquiv K L).symm f₁) *
            baseChangeActAlgHom K L H g.val ((galoisSplitAlgEquiv K L).symm f₂) := by
        rw [baseChangeActAlgHom_mul, g.isGroupLikeElem_val.comul_eq_tmul_self]; rfl
      change galoisSplitAlgEquiv K L
          (baseChangeActAlgHom K L H g.val ((galoisSplitAlgEquiv K L).symm (f₁ * f₂))) = _
      rw [map_mul, h1, map_mul]; rfl)

private noncomputable def groupLikeCoord (g : GroupLike L (L ⊗[K] H)) (σ : L ≃ₐ[K] L) :
    L ≃ₐ[K] L :=
  (Pi.evalAlgHomEquiv L (L ≃ₐ[K] L)).symm
    ((Pi.evalAlgHom L (fun _ ↦ L) σ).comp (groupLikeSplitAlgHom K L H g))

private theorem groupLikeCoord_eval (g : GroupLike L (L ⊗[K] H))
    (f : (L ≃ₐ[K] L) → L) (σ : L ≃ₐ[K] L) :
    splitActAlgHom K L H g.val f σ = f (groupLikeCoord K L H g σ) := by
  have h := DFunLike.congr_fun
    ((Pi.evalAlgHomEquiv L (L ≃ₐ[K] L)).apply_symm_apply
      ((Pi.evalAlgHom L (fun _ ↦ L) σ).comp (groupLikeSplitAlgHom K L H g))) f
  rw [Pi.evalAlgHomEquiv_apply, Pi.evalAlgHom_apply, AlgHom.comp_apply,
    Pi.evalAlgHom_apply] at h
  exact h.symm

private theorem groupLikeCoord_one (σ : L ≃ₐ[K] L) : groupLikeCoord K L H 1 σ = σ := by
  apply (Pi.evalAlgHomEquiv L (L ≃ₐ[K] L)).injective
  ext f
  rw [Pi.evalAlgHomEquiv_apply, Pi.evalAlgHomEquiv_apply, Pi.evalAlgHom_apply,
    Pi.evalAlgHom_apply, ← groupLikeCoord_eval K L H 1 f σ, GroupLike.val_one, map_one]
  rfl

private theorem groupLikeCoord_mul (g₁ g₂ : GroupLike L (L ⊗[K] H)) (σ : L ≃ₐ[K] L) :
    groupLikeCoord K L H (g₁ * g₂) σ = groupLikeCoord K L H g₂ (groupLikeCoord K L H g₁ σ) := by
  apply (Pi.evalAlgHomEquiv L (L ≃ₐ[K] L)).injective
  ext f
  rw [Pi.evalAlgHomEquiv_apply, Pi.evalAlgHomEquiv_apply, Pi.evalAlgHom_apply,
    Pi.evalAlgHom_apply, ← groupLikeCoord_eval K L H (g₁ * g₂) f σ, GroupLike.val_mul, map_mul]
  change splitActAlgHom K L H g₁.val (splitActAlgHom K L H g₂.val f) σ = _
  rw [groupLikeCoord_eval K L H g₁ _ σ, groupLikeCoord_eval K L H g₂ f _]

/-- The canonical homomorphism `GroupLike L (L ⊗[K] H) →* Equiv.Perm (L ≃ₐ[K] L)` describing the
permutation action of group-like elements of `L ⊗[K] H` on the primitive Galois idempotents. -/
noncomputable def groupLikePermHom : GroupLike L (L ⊗[K] H) →* Equiv.Perm (L ≃ₐ[K] L) where
  toFun g :=
    { toFun := groupLikeCoord K L H g⁻¹
      invFun := groupLikeCoord K L H g
      left_inv := fun σ ↦ by rw [← groupLikeCoord_mul, inv_mul_cancel, groupLikeCoord_one]
      right_inv := fun σ ↦ by rw [← groupLikeCoord_mul, mul_inv_cancel, groupLikeCoord_one] }
  map_one' := Equiv.ext fun σ ↦ by simp [groupLikeCoord_one]
  map_mul' g₁ g₂ := Equiv.ext fun σ ↦ by
    change groupLikeCoord K L H (g₁ * g₂)⁻¹ σ =
      groupLikeCoord K L H g₁⁻¹ (groupLikeCoord K L H g₂⁻¹ σ)
    rw [mul_inv_rev, groupLikeCoord_mul]

/-- Each group-like element `g : GroupLike L (L ⊗[K] H)` acts on `(L ≃ₐ[K] L) → L` by precomposing
with `(groupLikePermHom K L H g).symm`. -/
theorem splitActAlgHom_groupLike_apply (g : GroupLike L (L ⊗[K] H))
    (f : (L ≃ₐ[K] L) → L) (σ : L ≃ₐ[K] L) :
    splitActAlgHom K L H g.val f σ = f ((groupLikePermHom K L H g).symm σ) := by
  rw [groupLikePermHom]; exact groupLikeCoord_eval K L H g f σ

/-- Action of a group-like element `g` on the coordinate idempotent `Pi.single ρ 1`. -/
theorem splitActAlgHom_groupLike_single [DecidableEq (L ≃ₐ[K] L)]
    (g : GroupLike L (L ⊗[K] H)) (ρ : L ≃ₐ[K] L) :
    splitActAlgHom K L H g.val (Pi.single ρ 1) = Pi.single (groupLikePermHom K L H g ρ) 1 := by
  ext σ
  rw [splitActAlgHom_groupLike_apply]
  change (Pi.single ρ (1 : L) : (L ≃ₐ[K] L) → L) ((groupLikePermHom K L H g).symm σ) =
    (Pi.single (groupLikePermHom K L H g ρ) (1 : L) : (L ≃ₐ[K] L) → L) σ
  by_cases h : σ = groupLikePermHom K L H g ρ
  · subst h; simp
  · have h' : (groupLikePermHom K L H g).symm σ ≠ ρ :=
      fun hc ↦ h (by rw [← hc, Equiv.apply_symm_apply])
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h]

/-- Uniqueness characterization of `groupLikePermHom K L H g`. -/
theorem groupLikePermHom_eq_iff (g : GroupLike L (L ⊗[K] H)) (π : Equiv.Perm (L ≃ₐ[K] L)) :
    groupLikePermHom K L H g = π ↔
      ∀ (f : (L ≃ₐ[K] L) → L) (σ : L ≃ₐ[K] L), splitActAlgHom K L H g.val f σ = f (π.symm σ) := by
  refine ⟨fun h f σ ↦ h ▸ splitActAlgHom_groupLike_apply K L H g f σ, fun h ↦ ?_⟩
  classical
  apply Equiv.symm_bijective.injective
  refine Equiv.ext fun σ ↦ ?_
  have h0 := h (Pi.single (π.symm σ) 1) σ
  rw [splitActAlgHom_groupLike_apply, Pi.single_eq_same] at h0
  by_contra hne
  rw [Pi.single_eq_of_ne hne] at h0
  exact zero_ne_one h0

/-- Galois equivariance of `groupLikePermHom`: the scalar-factor action `τ • g` corresponds to
conjugation by `Equiv.mulLeft τ` in `Equiv.Perm (L ≃ₐ[K] L)`. -/
theorem groupLikePermHom_smul (τ : L ≃ₐ[K] L) (g : GroupLike L (L ⊗[K] H)) :
    groupLikePermHom K L H (τ • g) =
      Equiv.mulLeft τ * groupLikePermHom K L H g * (Equiv.mulLeft τ)⁻¹ := by
  refine Equiv.ext fun σ ↦ ?_
  have hidemp_inj : Function.Injective (galoisIdempotent K L) := by
    classical
    intro ρ₁ ρ₂ h
    have h' := congrArg (galoisSplitAlgEquiv K L) h
    simp only [galoisIdempotent, AlgEquiv.apply_symm_apply] at h'
    by_contra hne
    have h0 := congrFun h' ρ₁
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
    exact one_ne_zero h0
  have hidemp_act : ∀ (g' : GroupLike L (L ⊗[K] H)) (ρ : L ≃ₐ[K] L),
      baseChangeActAlgHom K L H g'.val (galoisIdempotent K L ρ) =
        galoisIdempotent K L (groupLikePermHom K L H g' ρ) := fun g' ρ ↦ by
    classical
    apply (galoisSplitAlgEquiv K L).injective
    simpa [splitActAlgHom, galoisIdempotent] using splitActAlgHom_groupLike_single K L H g' ρ
  apply hidemp_inj
  have h1 : τ • baseChangeActAlgHom K L H g.val (galoisIdempotent K L (τ⁻¹ * σ)) =
      galoisIdempotent K L (τ * groupLikePermHom K L H g (τ⁻¹ * σ)) := by
    rw [hidemp_act, smul_galoisIdempotent]
  rw [baseChangeActAlgHom_smul, smul_galoisIdempotent, mul_inv_cancel_left] at h1
  change galoisIdempotent K L (groupLikePermHom K L H (τ • g) σ) =
    galoisIdempotent K L (τ * groupLikePermHom K L H g (τ⁻¹ * σ))
  exact (hidemp_act (τ • g) σ).symm.trans h1

/-- The **Greither–Pareigis regular subgroup** `(groupLikePermHom K L H).range` inside
`Equiv.Perm (L ≃ₐ[K] L)` associated to a field Hopf–Galois structure `H` on `L/K`. -/
noncomputable def greitherPareigisSubgroup : Subgroup (Equiv.Perm (L ≃ₐ[K] L)) :=
  (groupLikePermHom K L H).range

theorem greitherPareigisSubgroup_def :
    greitherPareigisSubgroup K L H = (groupLikePermHom K L H).range := by
  rw [greitherPareigisSubgroup]

private theorem isGroupLikeElem_splitEvalMap_symm_single [IsFieldHopfGalois K L H]
    [DecidableEq (L ≃ₐ[K] L)] (k : L ≃ₐ[K] L) :
    IsGroupLikeElem L
      ((LinearEquiv.ofBijective (splitEvalMap K L H 1)
        (splitEvalMap_bijective K L H 1)).symm (Pi.single k 1)) := by
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  let eΨ := LinearEquiv.ofBijective (splitEvalMap K L H 1) (splitEvalMap_bijective K L H 1)
  let gk := eΨ.symm (Pi.single k 1)
  have hgk : splitEvalMap K L H 1 gk = Pi.single k 1 := eΨ.apply_symm_apply (Pi.single k 1)
  have hcomul_id (b : L ⊗[K] H) (ρ₁ ρ₂ : L ≃ₐ[K] L) :
      ∑ i ∈ (ℛ L b).index,
        splitEvalMap K L H 1 ((ℛ L b).left i) ρ₁ *
          splitEvalMap K L H 1 ((ℛ L b).right i) ρ₂ =
        if ρ₁ = ρ₂ then splitEvalMap K L H 1 b ρ₁ else 0 := by
    have hprod : (Pi.single ρ₁ (1 : L) : (L ≃ₐ[K] L) → L) * Pi.single ρ₂ 1 =
        if ρ₁ = ρ₂ then Pi.single ρ₁ 1 else 0 := by
      ext τ
      split_ifs with hρ
      · subst hρ; by_cases hτ : τ = ρ₁ <;> simp [hτ]
      · simp only [Pi.mul_apply, Pi.zero_apply]
        by_cases hτ : τ = ρ₁
        · subst hτ; simp [Pi.single_eq_of_ne hρ]
        · simp [Pi.single_eq_of_ne hτ]
    have hm := congrFun (splitActAlgHom_mul K L H b (Pi.single ρ₁ 1) (Pi.single ρ₂ 1)) 1
    rw [hprod, Finset.sum_apply] at hm
    have hsum_eq : (∑ i ∈ (ℛ L b).index,
        (splitActAlgHom K L H ((ℛ L b).left i) (Pi.single ρ₁ 1) *
          splitActAlgHom K L H ((ℛ L b).right i) (Pi.single ρ₂ 1)) 1) =
        ∑ i ∈ (ℛ L b).index,
          splitEvalMap K L H 1 ((ℛ L b).left i) ρ₁ *
            splitEvalMap K L H 1 ((ℛ L b).right i) ρ₂ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.mul_apply, splitEvalMap_apply, splitEvalMap_apply]
    rw [← hsum_eq]
    split_ifs at hm ⊢ with hρ
    · rw [splitEvalMap_apply]; exact hm.symm
    · rw [map_zero, Pi.zero_apply] at hm; exact hm.symm
  have hcounit_id (b : L ⊗[K] H) :
      ∑ ρ : L ≃ₐ[K] L, splitEvalMap K L H 1 b ρ = Coalgebra.counit (R := L) b := by
    have h1 : (1 : (L ≃ₐ[K] L) → L) = ∑ ρ : L ≃ₐ[K] L, Pi.single ρ 1 := by
      simpa using (Finset.univ_sum_single (1 : (L ≃ₐ[K] L) → L)).symm
    have hc := congrFun (splitActAlgHom_one K L H b) 1
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hc
    rw [← hc, h1, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [splitEvalMap_apply]
  refine ⟨by rw [← hcounit_id gk, hgk]; simp, ?_⟩
  apply (TensorProduct.congr eΨ eΨ).injective
  have hbij_pi : Function.Bijective
      (AlgHom.pi fun ρ : L ≃ₐ[K] L ↦ Pi.evalAlgHom L (fun _ ↦ L) ρ) :=
    ⟨fun _ _ hf ↦ funext fun ρ ↦ congrFun hf ρ, fun f ↦ ⟨f, rfl⟩⟩
  apply Algebra.TensorProduct.eq_of_pi_injective_of_pi_bijective hbij_pi.injective hbij_pi
  intro ρ₁ ρ₂
  have lhs_eq :
      (Algebra.TensorProduct.lift (Pi.evalAlgHom L (fun _ ↦ L) ρ₁)
        (Pi.evalAlgHom L (fun _ ↦ L) ρ₂) (fun _ _ ↦ Commute.all _ _))
        (TensorProduct.congr eΨ eΨ (Coalgebra.comul (R := L) gk)) =
        ∑ i ∈ (ℛ L gk).index,
          splitEvalMap K L H 1 ((ℛ L gk).left i) ρ₁ *
            splitEvalMap K L H 1 ((ℛ L gk).right i) ρ₂ := by
    rw [← (ℛ L gk).eq, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [eΨ]
  rw [lhs_eq, hcomul_id gk ρ₁ ρ₂, hgk]
  simp only [TensorProduct.congr_tmul, Algebra.TensorProduct.lift_tmul, Pi.evalAlgHom_apply]
  change (if ρ₁ = ρ₂ then (Pi.single k (1 : L) : (L ≃ₐ[K] L) → L) ρ₁ else 0) =
    splitEvalMap K L H 1 gk ρ₁ * splitEvalMap K L H 1 gk ρ₂
  rw [hgk]
  by_cases h₁ : ρ₁ = k
  · subst h₁
    by_cases h₂ : ρ₂ = ρ₁
    · subst h₂; simp
    · simp [Ne.symm h₂]
  · simp [Pi.single_eq_of_ne h₁]

/-- Over a field Hopf–Galois structure `H` on `L/K`, the group-like elements of `L ⊗[K] H` span
`L ⊗[K] H` as an `L`-vector space. -/
theorem span_groupLike_baseChange_eq_top [IsFieldHopfGalois K L H] :
    Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[K] H))) = ⊤ := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  let eΨ := LinearEquiv.ofBijective (splitEvalMap K L H 1) (splitEvalMap_bijective K L H 1)
  rw [eq_top_iff]
  intro b _
  have hb_exp : splitEvalMap K L H 1 b =
      ∑ k : L ≃ₐ[K] L, splitEvalMap K L H 1 b k • Pi.single k 1 := by
    ext τ
    rw [Finset.sum_apply,
      Finset.sum_eq_single τ (fun k _ hk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hk)]) (by simp)]
    simp
  have hb_eq : b = ∑ k : L ≃ₐ[K] L, splitEvalMap K L H 1 b k • eΨ.symm (Pi.single k 1) := by
    apply eΨ.injective
    change splitEvalMap K L H 1 b = _
    rw [map_sum]
    conv_lhs => rw [hb_exp]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul]
      exact congrArg (splitEvalMap K L H 1 b k • ·) (eΨ.apply_symm_apply (Pi.single k 1)).symm
  rw [hb_eq]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ <| Submodule.subset_span
    ⟨⟨eΨ.symm (Pi.single k 1), isGroupLikeElem_splitEvalMap_symm_single K L H k⟩, rfl⟩

/-- Canonical base-change $L$-bialgebra equivalence
`MonoidAlgebra L (GroupLike L (L ⊗[K] H)) ≃ₐc[L] L ⊗[K] H`. -/
noncomputable def baseChangeGroupLikeBialgEquiv [IsFieldHopfGalois K L H] :
    MonoidAlgebra L (GroupLike L (L ⊗[K] H)) ≃ₐc[L] L ⊗[K] H :=
  TauCeti.GroupLike.evaluationBialgEquiv L (L ⊗[K] H) (span_groupLike_baseChange_eq_top K L H)

@[simp, grind =]
theorem baseChangeGroupLikeBialgEquiv_single [IsFieldHopfGalois K L H]
    (g : GroupLike L (L ⊗[K] H)) (c : L) :
    baseChangeGroupLikeBialgEquiv K L H (MonoidAlgebra.single g c) = c • g.val := by
  rw [baseChangeGroupLikeBialgEquiv, TauCeti.GroupLike.evaluationBialgEquiv_apply,
    MonoidAlgebra.liftGroupLikeBialgHom_single]

private theorem groupLikePermHom_apply_injective [IsFieldHopfGalois K L H] (x : L ≃ₐ[K] L) :
    Function.Injective (fun g : GroupLike L (L ⊗[K] H) ↦ groupLikePermHom K L H g x) := by
  classical
  intro g₁ g₂ hx
  let σ := groupLikePermHom K L H g₁ x
  have hΨ : ∀ g : GroupLike L (L ⊗[K] H), groupLikePermHom K L H g x = σ →
      splitEvalMap K L H σ g.val = Pi.single x 1 := fun g hg ↦ by
    ext ρ
    rw [splitEvalMap_apply, splitActAlgHom_groupLike_single]
    by_cases hρ : ρ = x
    · subst hρ; rw [hg]; simp
    · have hne : groupLikePermHom K L H g ρ ≠ σ :=
        fun hc ↦ hρ ((groupLikePermHom K L H g).injective (hc.trans hg.symm))
      rw [Pi.single_eq_of_ne hne.symm, Pi.single_eq_of_ne hρ]
  apply GroupLike.val_injective
  exact (splitEvalMap_bijective K L H σ).injective ((hΨ g₁ rfl).trans (hΨ g₂ hx.symm).symm)

/-- Injectivity of `groupLikePermHom K L H` for any field Hopf–Galois structure `H` on `L/K`. -/
theorem groupLikePermHom_injective [IsFieldHopfGalois K L H] :
    Function.Injective (groupLikePermHom K L H) :=
  fun _ _ h ↦ groupLikePermHom_apply_injective K L H 1 (Equiv.congr_fun h 1)

/-- Group isomorphism `GroupLike L (L ⊗[K] H) ≃* greitherPareigisSubgroup K L H`. -/
noncomputable def groupLikeMulEquivGreitherPareigisSubgroup [IsFieldHopfGalois K L H] :
    GroupLike L (L ⊗[K] H) ≃* greitherPareigisSubgroup K L H :=
  MulEquiv.ofBijective
    ((groupLikePermHom K L H).codRestrict (greitherPareigisSubgroup K L H)
      fun g ↦ (greitherPareigisSubgroup_def K L H).symm ▸ ⟨g, rfl⟩)
    ⟨fun _ _ h ↦ groupLikePermHom_injective K L H (congrArg Subtype.val h), fun ν ↦ by
      obtain ⟨g, hg⟩ := (greitherPareigisSubgroup_def K L H ▸ ν.property :
        ν.val ∈ (groupLikePermHom K L H).range)
      exact ⟨g, Subtype.ext hg⟩⟩

@[simp, grind =]
theorem coe_groupLikeMulEquivGreitherPareigisSubgroup_apply [IsFieldHopfGalois K L H]
    (g : GroupLike L (L ⊗[K] H)) :
    (groupLikeMulEquivGreitherPareigisSubgroup K L H g : Equiv.Perm (L ≃ₐ[K] L)) =
      groupLikePermHom K L H g := by
  rw [groupLikeMulEquivGreitherPareigisSubgroup]; rfl

/-- Base-change $L$-bialgebra isomorphism
`L ⊗[K] H ≃ₐc[L] MonoidAlgebra L (greitherPareigisSubgroup K L H)`. -/
noncomputable def baseChangeGreitherPareigisBialgEquiv [IsFieldHopfGalois K L H] :
    L ⊗[K] H ≃ₐc[L] MonoidAlgebra L (greitherPareigisSubgroup K L H) :=
  (baseChangeGroupLikeBialgEquiv K L H).symm.trans
    (MonoidAlgebra.domCongrBialgEquiv L L (groupLikeMulEquivGreitherPareigisSubgroup K L H))

@[simp, grind =]
theorem baseChangeGreitherPareigisBialgEquiv_groupLike [IsFieldHopfGalois K L H]
    (g : GroupLike L (L ⊗[K] H)) :
    baseChangeGreitherPareigisBialgEquiv K L H g.val =
      MonoidAlgebra.single (groupLikeMulEquivGreitherPareigisSubgroup K L H g) 1 := by
  have h1 : (baseChangeGroupLikeBialgEquiv K L H).symm g.val = MonoidAlgebra.single g 1 := by
    apply EquivLike.injective (baseChangeGroupLikeBialgEquiv K L H)
    rw [_root_.BialgEquiv.apply_symm_apply, baseChangeGroupLikeBialgEquiv_single, one_smul]
  rw [baseChangeGreitherPareigisBialgEquiv]
  change MonoidAlgebra.domCongr L L (groupLikeMulEquivGreitherPareigisSubgroup K L H)
      ((baseChangeGroupLikeBialgEquiv K L H).symm g.val) = _
  rw [h1]
  exact MonoidAlgebra.domCongr_single
    (groupLikeMulEquivGreitherPareigisSubgroup K L H) g 1

@[simp, grind =]
theorem baseChangeGreitherPareigisBialgEquiv_symm_single [IsFieldHopfGalois K L H]
    (ν : greitherPareigisSubgroup K L H) (c : L) :
    (baseChangeGreitherPareigisBialgEquiv K L H).symm (MonoidAlgebra.single ν c) =
      c • ((groupLikeMulEquivGreitherPareigisSubgroup K L H).symm ν).val := by
  apply EquivLike.injective (baseChangeGreitherPareigisBialgEquiv K L H)
  rw [_root_.BialgEquiv.apply_symm_apply, map_smul, baseChangeGreitherPareigisBialgEquiv_groupLike,
    MulEquiv.apply_symm_apply, MonoidAlgebra.smul_single', mul_one]

/-- **Greither–Pareigis Forward Theorem**: for any field Hopf–Galois structure `H` on a finite
Galois extension `L/K`, `greitherPareigisSubgroup K L H` is a Greither–Pareigis subgroup on
`L ≃ₐ[K] L` (regular and normalized by `Equiv.mulLeft`). -/
instance instIsGreitherPareigisSubgroup [IsFieldHopfGalois K L H] :
    Equiv.Perm.IsGreitherPareigisSubgroup (greitherPareigisSubgroup K L H) where
  existsUnique_apply x y := by
    classical
    let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
    let eΨ := LinearEquiv.ofBijective (splitEvalMap K L H 1) (splitEvalMap_bijective K L H 1)
    let toGL : (L ≃ₐ[K] L) → GroupLike L (L ⊗[K] H) :=
      fun k ↦ ⟨eΨ.symm (Pi.single k 1), isGroupLikeElem_splitEvalMap_symm_single K L H k⟩
    have htoGL_surj : Function.Surjective toGL := fun g ↦ by
      refine ⟨(groupLikePermHom K L H g).symm 1, GroupLike.val_injective ?_⟩
      apply eΨ.injective
      change eΨ (eΨ.symm _) = splitEvalMap K L H 1 g.val
      rw [eΨ.apply_symm_apply]
      ext ρ
      rw [splitEvalMap_apply, splitActAlgHom_groupLike_single]
      by_cases hρ : ρ = (groupLikePermHom K L H g).symm 1
      · subst hρ; simp
      · have hne : (1 : L ≃ₐ[K] L) ≠ groupLikePermHom K L H g ρ := fun hc ↦
          hρ ((congrArg (groupLikePermHom K L H g).symm hc).trans
            (Equiv.symm_apply_apply _ ρ)).symm
        rw [Pi.single_eq_of_ne hρ, Pi.single_eq_of_ne hne]
    have htoGL_inj : Function.Injective toGL := fun k₁ k₂ hk ↦ by
      have h' := congrArg (fun g : GroupLike L (L ⊗[K] H) ↦ eΨ g.val) hk
      simp only [toGL, LinearEquiv.apply_symm_apply] at h'
      by_contra hne
      have h0 := congrFun h' k₁
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
      exact one_ne_zero h0
    let eCard : (L ≃ₐ[K] L) ≃ greitherPareigisSubgroup K L H :=
      (Equiv.ofBijective toGL ⟨htoGL_inj, htoGL_surj⟩).trans
        (groupLikeMulEquivGreitherPareigisSubgroup K L H).toEquiv
    let _ : Fintype (greitherPareigisSubgroup K L H) := Fintype.ofEquiv (L ≃ₐ[K] L) eCard
    let evalX : greitherPareigisSubgroup K L H → (L ≃ₐ[K] L) := fun ν ↦ ν.val x
    have hinj : Function.Injective evalX := fun ν₁ ν₂ h ↦ by
      obtain ⟨g₁, hg₁⟩ := (greitherPareigisSubgroup_def K L H ▸ ν₁.property :
        ν₁.val ∈ (groupLikePermHom K L H).range)
      obtain ⟨g₂, hg₂⟩ := (greitherPareigisSubgroup_def K L H ▸ ν₂.property :
        ν₂.val ∈ (groupLikePermHom K L H).range)
      have h' : groupLikePermHom K L H g₁ x = groupLikePermHom K L H g₂ x := by
        simpa [hg₁, hg₂] using h
      exact Subtype.ext (hg₁.symm.trans ((congrArg (groupLikePermHom K L H)
        (groupLikePermHom_apply_injective K L H x h')).trans hg₂))
    have hbij : Function.Bijective evalX :=
      (Fintype.bijective_iff_injective_and_card evalX).mpr ⟨hinj, Fintype.card_congr eCard.symm⟩
    exact hbij.existsUnique y
  mulLeft_conj_mem τ {ν} hν := by
    obtain ⟨g, rfl⟩ := (greitherPareigisSubgroup_def K L H ▸ hν :
      ν ∈ (groupLikePermHom K L H).range)
    rw [greitherPareigisSubgroup_def]
    exact ⟨τ • g, groupLikePermHom_smul K L H τ g⟩

theorem isGreitherPareigisSubgroup_greitherPareigisSubgroup [IsFieldHopfGalois K L H] :
    Equiv.Perm.IsGreitherPareigisSubgroup (greitherPareigisSubgroup K L H) := inferInstance

theorem groupLikeMulEquivGreitherPareigisSubgroup_smul [IsFieldHopfGalois K L H]
    (τ : L ≃ₐ[K] L) (g : GroupLike L (L ⊗[K] H)) :
    groupLikeMulEquivGreitherPareigisSubgroup K L H (τ • g) =
      Equiv.Perm.mulLeftConjAut (greitherPareigisSubgroup K L H) τ
        (groupLikeMulEquivGreitherPareigisSubgroup K L H g) :=
  Subtype.ext (groupLikePermHom_smul K L H τ g)

end GreitherPareigisForward

end HopfAlgebra

end PaperLib
