module

public import PaperLib.Algebra.Jordan.Bimodule
public import PaperLib.Algebra.Jordan.Extension
public import PaperLib.Algebra.NonAssociative.Jordan.Basic

import PaperLib.Algebra.NonAssoc.LeftSymmetric
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Second Cohomology and Central Extensions of Commutative Jordan Algebras

Over an arbitrary commutative ring `R`, this module develops Jordan 2-cocycles, coboundaries, second
cohomology `H2`, central extension algebras `J_θ`, section recovery, and cocycle linearization:

1. **Jordan 2-cocycles, coboundaries, and $H^2$**: `CommJordan.IsJordanCocycle`,
   `CommJordan.cocycleSubmodule` ($Z^2(J, V)$), `CommJordan.coboundaryBilin`,
   `CommJordan.coboundaryHom` ($\delta : C^1(J, V) \to Z^2(J, V)$),
   `CommJordan.coboundarySubmodule`, `CommJordan.H2`
   ($H^2(J, V) = Z^2(J, V) \mathbin{/} \delta C^1(J, V)$), and the coboundary dimension formula
   $\dim \delta C^1(J, V) = \dim J^2 \cdot \dim V$ over fields.
2. **Central extension construction and section recovery**: `CommJordan.BilinExt` (bilinear product
   extensions characterizing $Z^2(J, V)$ via `IsCommJordan`), `CommJordan.CentralExt` ($J_\theta$),
   `CommJordan.shearEquiv` (isomorphisms induced by coboundaries), `CommJordan.sectionCocycle`,
   `CommJordan.centralExtEquivOfSection`, and decomposition of Jordan algebras over a field as
   central extensions of `J ⧸ Z(J)` by `Z(J)`.
3. **Linearization of Jordan 2-cocycles**: `CommJordan.IsLinearizedJordanCocycle`, forward
   implication when `2` is invertible, converse when `3` is invertible, and a
   characteristic-`3` sharpness counterexample on `ZMod 3`.

## Main declarations

- `CommJordan.IsJordanCocycle`, `CommJordan.cocycleSubmodule`, `CommJordan.coboundaryBilin`,
  `CommJordan.coboundaryHom`, `CommJordan.coboundarySubmodule`, `CommJordan.H2`,
  `CommJordan.H2.mk`, `CommJordan.finrank_coboundarySubmodule_eq_mul`,
  `CommJordan.finrank_coboundarySubmodule`
- `CommJordan.BilinExt`, `CommJordan.isJordanCocycle_iff_bilinExt`, `CommJordan.CentralExt`,
  `CommJordan.CentralExt.inl`, `CommJordan.CentralExt.proj`,
  `CommJordan.CentralExt.isCentralExtension_centralExt`, `CommJordan.shearEquiv`,
  `CommJordan.isEquivExtension_of_h2_eq`, `CommJordan.centralExtZeroEquivProdAlg`,
  `CommJordan.centralExtCoboundaryEquivProdAlg`,
  `CommJordan.isTrivialExtension_centralExt_coboundary`, `CommJordan.sectionCocycleBilin`,
  `CommJordan.sectionCocycle`, `CommJordan.centralExtEquivOfSection`,
  `CommJordan.isCentralExtension_ideal_quotient`, `CommJordan.annihilatorIdeal`,
  `CommJordan.exists_centralExt_algEquiv_quotient`,
  `CommJordan.exists_centralExt_algEquiv_quotient_annihilator`,
  `CommJordan.finrank_quotient_annihilatorIdeal_lt`
- `CommJordan.IsLinearizedJordanCocycle`,
  `CommJordan.isLinearizedJordanCocycle_of_isJordanCocycle`,
  `CommJordan.isJordanCocycle_of_isLinearizedJordanCocycle`,
  `CommJordan.not_isJordanCocycle_of_isLinearized_zmod3`

## References

* A. S. Hegazi, H. Abdelwahab, *Construction of Nilpotent Jordan Algebras Over any Arbitrary
  Fields*, arXiv:1301.6349 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace CommJordan

/-! ### 1. Jordan 2-Cocycles, Coboundaries, and $H^2(J, V)$ -/

section Cocycles

variable {R J V : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [AddCommGroup V] [Module R V]

/-- A bilinear map `θ : J →ₗ[R] J →ₗ[R] V` is a *Jordan 2-cocycle* if it is symmetric
(`θ x y = θ y x`) and satisfies the cocycle Jordan identity
`θ (x * x) (x * y) = θ x (x * x * y)` for all `x, y : J`. -/
def IsJordanCocycle (θ : J →ₗ[R] J →ₗ[R] V) : Prop :=
  (∀ x y : J, θ x y = θ y x) ∧ (∀ x y : J, θ (x * x) (x * y) = θ x (x * x * y))

/-- Definitional unfolding of `CommJordan.IsJordanCocycle`. -/
theorem isJordanCocycle_def (θ : J →ₗ[R] J →ₗ[R] V) :
    IsJordanCocycle θ =
      ((∀ x y : J, θ x y = θ y x) ∧ (∀ x y : J, θ (x * x) (x * y) = θ x (x * x * y))) :=
  rfl

/-- Characterization of `CommJordan.IsJordanCocycle`. -/
@[simp, grind =]
theorem isJordanCocycle_iff {θ : J →ₗ[R] J →ₗ[R] V} :
    IsJordanCocycle θ ↔
      (∀ x y : J, θ x y = θ y x) ∧ (∀ x y : J, θ (x * x) (x * y) = θ x (x * x * y)) :=
  Iff.rfl

variable (R J V)

/-- The `R`-submodule $Z^2(J, V)$ of Jordan 2-cocycles `J →ₗ[R] J →ₗ[R] V`. -/
def cocycleSubmodule : Submodule R (J →ₗ[R] J →ₗ[R] V) where
  carrier := {θ | IsJordanCocycle θ}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {θ₁ θ₂} h₁ h₂ :=
    ⟨fun x y ↦ by simp [h₁.1 x y, h₂.1 x y],
     fun x y ↦ by simp [h₁.2 x y, h₂.2 x y]⟩
  smul_mem' r {θ} h :=
    ⟨fun x y ↦ by simp [h.1 x y],
     fun x y ↦ by simp [h.2 x y]⟩

variable {R J V}

@[simp, grind =]
theorem mem_cocycleSubmodule_iff {θ : J →ₗ[R] J →ₗ[R] V} :
    θ ∈ cocycleSubmodule R J V ↔ IsJordanCocycle θ :=
  Iff.rfl

theorem isJordanCocycle_of_mem (θ : cocycleSubmodule R J V) :
    IsJordanCocycle (θ : J →ₗ[R] J →ₗ[R] V) :=
  θ.property

section Coboundary

variable [SMulCommClass R J J] [IsScalarTower R J J]

/-- The bilinear coboundary map `(δ f)(x, y) = f (x * y)` associated to a 1-cochain
`f : J →ₗ[R] V`. -/
def coboundaryBilin (f : J →ₗ[R] V) : J →ₗ[R] J →ₗ[R] V where
  toFun x := f.comp (LinearMap.mul R J x)
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    change f ((x₁ + x₂) * y) = f (x₁ * y) + f (x₂ * y)
    rw [add_mul, map_add]
  map_smul' r x := LinearMap.ext fun y ↦ by
    change f ((r • x) * y) = r • f (x * y)
    rw [smul_mul_assoc, map_smul]

@[simp, grind =]
theorem coboundaryBilin_apply (f : J →ₗ[R] V) (x y : J) :
    coboundaryBilin f x y = f (x * y) :=
  rfl

/-- Every coboundary `δ f` of a 1-cochain `f : J →ₗ[R] V` on a commutative Jordan algebra `J`
is a Jordan 2-cocycle. -/
theorem isJordanCocycle_coboundaryBilin [IsCommJordan J] (f : J →ₗ[R] V) :
    IsJordanCocycle (coboundaryBilin f) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [coboundaryBilin_apply, mul_comm x y]
  · simp only [coboundaryBilin_apply]
    rw [mul_comm (x * x) (x * y), IsCommJordan.lmul_comm_rmul_rmul, mul_comm y (x * x)]

variable (R J V) [IsCommJordan J]

/-- The `R`-linear coboundary operator `δ : C^1(J, V) →ₗ[R] Z^2(J, V)` sending `f` to
`(x, y) ↦ f (x * y)`. -/
def coboundaryHom : (J →ₗ[R] V) →ₗ[R] cocycleSubmodule R J V where
  toFun f := ⟨coboundaryBilin f, isJordanCocycle_coboundaryBilin f⟩
  map_add' _ _ := Subtype.ext <| by ext x y; simp
  map_smul' _ _ := Subtype.ext <| by ext x y; simp

variable {R J V}

@[simp, grind =]
theorem coboundaryHom_apply_coe (f : J →ₗ[R] V) :
    (coboundaryHom R J V f : J →ₗ[R] J →ₗ[R] V) = coboundaryBilin f :=
  rfl

variable (R J V)

/-- The `R`-submodule `δ C^1(J, V)` of Jordan 2-coboundaries inside `cocycleSubmodule R J V`. -/
def coboundarySubmodule : Submodule R (cocycleSubmodule R J V) :=
  LinearMap.range (coboundaryHom R J V)

theorem coboundarySubmodule_def :
    coboundarySubmodule R J V = LinearMap.range (coboundaryHom R J V) :=
  rfl

variable {R J V}

@[simp, grind =]
theorem mem_coboundarySubmodule_iff {θ : cocycleSubmodule R J V} :
    θ ∈ coboundarySubmodule R J V ↔
      ∃ f : J →ₗ[R] V, (θ : J →ₗ[R] J →ₗ[R] V) = coboundaryBilin f := by
  simp only [coboundarySubmodule, LinearMap.mem_range, Subtype.ext_iff,
    coboundaryHom_apply_coe, eq_comm]

variable (R J V)

/-- The second Jordan cohomology module $H^2(J, V) = Z^2(J, V) \mathbin{/} \delta C^1(J, V)$
with trivial coefficients in `V`. -/
def H2 : Type _ :=
  cocycleSubmodule R J V ⧸ coboundarySubmodule R J V

/-- Unfolding characterization of `CommJordan.H2`. -/
theorem h2_def : H2 R J V = (cocycleSubmodule R J V ⧸ coboundarySubmodule R J V) :=
  rfl

/-- Additive commutative group structure on `H2 R J V`. -/
instance instAddCommGroupH2 : AddCommGroup (H2 R J V) :=
  inferInstanceAs (AddCommGroup (cocycleSubmodule R J V ⧸ coboundarySubmodule R J V))

/-- `R`-module structure on `H2 R J V`. -/
instance instModuleH2 : Module R (H2 R J V) :=
  inferInstanceAs (Module R (cocycleSubmodule R J V ⧸ coboundarySubmodule R J V))

/-- Quotient projection `Z^2(J, V) →ₗ[R] H^2(J, V)`. -/
def H2.mk : cocycleSubmodule R J V →ₗ[R] H2 R J V :=
  (coboundarySubmodule R J V).mkQ

variable {R J V}

@[simp, grind =]
theorem H2.mk_eq_zero_iff {θ : cocycleSubmodule R J V} :
    H2.mk R J V θ = 0 ↔ θ ∈ coboundarySubmodule R J V :=
  Submodule.Quotient.mk_eq_zero (coboundarySubmodule R J V)

theorem H2.mk_surjective : Function.Surjective (H2.mk R J V) :=
  Submodule.mkQ_surjective (coboundarySubmodule R J V)

theorem H2.mk_eq_mk_iff {θ₁ θ₂ : cocycleSubmodule R J V} :
    H2.mk R J V θ₁ = H2.mk R J V θ₂ ↔
      ∃ f : J →ₗ[R] V,
        (θ₁ : J →ₗ[R] J →ₗ[R] V) = (θ₂ : J →ₗ[R] J →ₗ[R] V) + coboundaryBilin f := by
  rw [← sub_eq_zero, ← map_sub, H2.mk_eq_zero_iff, mem_coboundarySubmodule_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    have hsub := eq_add_of_sub_eq hf
    change (θ₁ : J →ₗ[R] J →ₗ[R] V) = coboundaryBilin f + (θ₂ : J →ₗ[R] J →ₗ[R] V) at hsub
    simpa [add_comm] using hsub
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    simp only [Submodule.coe_sub, hf, add_sub_cancel_left]

/-- Induction principle for elements of `H2 R J V`. -/
theorem H2.induction_on {motive : H2 R J V → Prop} (c : H2 R J V)
    (h : ∀ θ : cocycleSubmodule R J V, motive (H2.mk R J V θ)) : motive c :=
  Submodule.Quotient.induction_on (coboundarySubmodule R J V) c h

end Coboundary

end Cocycles

section CoboundaryFinrank

variable (K J V : Type*) [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [SMulCommClass K J J] [IsScalarTower K J J] [IsCommJordan J]
  [AddCommGroup V] [Module K V] [FiniteDimensional K J] [FiniteDimensional K V]

/-- Dimension of the coboundary space `δ C^1(J, V)` over a field `K` equals
`finrank K (squareSubmodule K J) * finrank K V`. -/
theorem finrank_coboundarySubmodule_eq_mul :
    Module.finrank K (coboundarySubmodule K J V) =
      Module.finrank K (NonAssocAlgebra.squareSubmodule K J) * Module.finrank K V := by
  let S := NonAssocAlgebra.squareSubmodule K J
  let res : (J →ₗ[K] V) →ₗ[K] (S →ₗ[K] V) :=
    { toFun := fun f ↦ f.comp S.subtype
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hker : LinearMap.ker (coboundaryHom K J V) = LinearMap.ker res := by
    ext f
    simp only [LinearMap.mem_ker, Subtype.ext_iff, coboundaryHom_apply_coe, ZeroMemClass.coe_zero,
      res, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hf
      ext ⟨x, hx⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply]
      have hle : S ≤ LinearMap.ker f := by
        rw [show S = NonAssocAlgebra.squareSubmodule K J from rfl,
          NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
        intro a _ b _
        simpa using LinearMap.congr_fun (LinearMap.congr_fun hf a) b
      exact hle hx
    · intro hf
      ext a b
      have hab : a * b ∈ S := NonAssocAlgebra.mul_mem_squareSubmodule a b
      simpa using LinearMap.congr_fun hf ⟨a * b, hab⟩
  have hres_surj : Function.Surjective res := by
    intro g
    obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
    let p : J →ₗ[K] S := S.projectionOnto T hT
    refine ⟨g.comp p, ?_⟩
    ext ⟨x, hx⟩
    simp [res, p, Submodule.projectionOnto_apply_of_mem_left hT hx]
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker (coboundaryHom K J V)
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker res
  rw [← hker, LinearMap.range_eq_top.mpr hres_surj, finrank_top] at hrn₂
  rw [← hrn₂] at hrn₁
  have hcancel : Module.finrank K (LinearMap.range (coboundaryHom K J V)) =
      Module.finrank K (S →ₗ[K] V) := Nat.add_right_cancel hrn₁
  rw [coboundarySubmodule_def, hcancel, Module.finrank_linearMap]

/-- Dimension of the scalar coboundary space `δ C^1(J, K)` equals `dim J^2`. -/
theorem finrank_coboundarySubmodule :
    Module.finrank K (coboundarySubmodule K J K) =
      Module.finrank K (NonAssocAlgebra.squareSubmodule K J) := by
  simpa using finrank_coboundarySubmodule_eq_mul K J K

end CoboundaryFinrank

/-! ### 2. Central Extension Algebras $J_\theta$, Equivalence, and Sections -/

section BilinAndCentralExt

variable {R J V : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [AddCommGroup V] [Module R V]

/-- Raw bilinear extension carrier `J ⊕ V` with product `(x, v) * (y, w) = (x * y, θ x y)` for an
arbitrary bilinear map `θ : J →ₗ[R] J →ₗ[R] V`. -/
@[ext]
structure BilinExt (θ : J →ₗ[R] J →ₗ[R] V) where
  /-- Base component in `J`. -/
  base : J
  /-- Center component in `V`. -/
  center : V

namespace BilinExt

variable {θ : J →ₗ[R] J →ₗ[R] V}

/-- Zero element `⟨0, 0⟩` of `BilinExt θ`. -/
instance : Zero (BilinExt θ) := ⟨⟨0, 0⟩⟩

/-- Default inhabited element `0` of `BilinExt θ`. -/
instance : Inhabited (BilinExt θ) := ⟨0⟩

/-- Componentwise addition on `BilinExt θ`. -/
instance : Add (BilinExt θ) := ⟨fun x y ↦ ⟨x.base + y.base, x.center + y.center⟩⟩

/-- Componentwise negation on `BilinExt θ`. -/
instance : Neg (BilinExt θ) := ⟨fun x ↦ ⟨-x.base, -x.center⟩⟩

/-- Componentwise subtraction on `BilinExt θ`. -/
instance : Sub (BilinExt θ) := ⟨fun x y ↦ ⟨x.base - y.base, x.center - y.center⟩⟩

/-- Bilinear-cocycle twisted multiplication `(x, v) * (y, w) = (x * y, θ x y)`. -/
instance : Mul (BilinExt θ) := ⟨fun x y ↦ ⟨x.base * y.base, θ x.base y.base⟩⟩

/-- Componentwise scalar multiplication on `BilinExt θ`. -/
instance {S : Type*} [SMul S J] [SMul S V] : SMul S (BilinExt θ) :=
  ⟨fun s x ↦ ⟨s • x.base, s • x.center⟩⟩

@[simp, grind =] theorem zero_base : (0 : BilinExt θ).base = 0 := rfl

@[simp, grind =] theorem zero_center : (0 : BilinExt θ).center = 0 := rfl

@[simp, grind =] theorem add_base (x y : BilinExt θ) : (x + y).base = x.base + y.base := rfl

@[simp, grind =] theorem add_center (x y : BilinExt θ) :
    (x + y).center = x.center + y.center := rfl

@[simp, grind =] theorem neg_base (x : BilinExt θ) : (-x).base = -x.base := rfl

@[simp, grind =] theorem neg_center (x : BilinExt θ) : (-x).center = -x.center := rfl

@[simp, grind =] theorem sub_base (x y : BilinExt θ) : (x - y).base = x.base - y.base := rfl

@[simp, grind =] theorem sub_center (x y : BilinExt θ) :
    (x - y).center = x.center - y.center := rfl

@[simp, grind =] theorem mul_base (x y : BilinExt θ) : (x * y).base = x.base * y.base := rfl

@[simp, grind =] theorem mul_center (x y : BilinExt θ) : (x * y).center = θ x.base y.base := rfl

@[simp, grind =] theorem smul_base {S : Type*} [SMul S J] [SMul S V] (s : S) (x : BilinExt θ) :
    (s • x).base = s • x.base := rfl

@[simp, grind =] theorem smul_center {S : Type*} [SMul S J] [SMul S V] (s : S) (x : BilinExt θ) :
    (s • x).center = s • x.center := rfl

/-- Non-unital nonassociative ring structure on `BilinExt θ`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (BilinExt θ) where
  add_assoc _ _ _ := BilinExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := BilinExt.ext (zero_add _) (zero_add _)
  add_zero _ := BilinExt.ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero x := BilinExt.ext (zero_nsmul x.base) (zero_nsmul x.center)
  nsmul_succ n x := BilinExt.ext (succ_nsmul x.base n) (succ_nsmul x.center n)
  zsmul := (· • ·)
  zsmul_zero' x :=
    BilinExt.ext (SubNegMonoid.zsmul_zero' x.base) (SubNegMonoid.zsmul_zero' x.center)
  zsmul_succ' n x :=
    BilinExt.ext (SubNegMonoid.zsmul_succ' n x.base) (SubNegMonoid.zsmul_succ' n x.center)
  zsmul_neg' n x :=
    BilinExt.ext (SubNegMonoid.zsmul_neg' n x.base) (SubNegMonoid.zsmul_neg' n x.center)
  neg_add_cancel _ := BilinExt.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := BilinExt.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := BilinExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  left_distrib _ _ _ := BilinExt.ext (left_distrib _ _ _) (map_add _ _ _)
  right_distrib _ _ _ := BilinExt.ext (right_distrib _ _ _) (LinearMap.map_add₂ _ _ _ _)
  zero_mul _ := BilinExt.ext (zero_mul _) (LinearMap.map_zero₂ _ _)
  mul_zero _ := BilinExt.ext (mul_zero _) (map_zero _)

/-- `R`-module structure on `BilinExt θ`. -/
instance instModule : Module R (BilinExt θ) where
  one_smul _ := BilinExt.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := BilinExt.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := BilinExt.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := BilinExt.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := BilinExt.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := BilinExt.ext (zero_smul R _) (zero_smul R _)

/-- Left scalar associativity on `BilinExt θ`. -/
instance instIsScalarTower [IsScalarTower R J J] :
    IsScalarTower R (BilinExt θ) (BilinExt θ) where
  smul_assoc r x y :=
    BilinExt.ext (smul_assoc r x.base y.base) (LinearMap.map_smul₂ θ r x.base y.base)

/-- Right scalar commutativity on `BilinExt θ`. -/
instance instSMulCommClass [SMulCommClass R J J] :
    SMulCommClass R (BilinExt θ) (BilinExt θ) where
  smul_comm r x y := BilinExt.ext (smul_comm r x.base y.base) (map_smul (θ x.base) r y.base).symm

end BilinExt

/-- Characterization of Jordan 2-cocycles via `BilinExt θ`: `BilinExt θ` is commutative and
satisfies the Jordan identity `(u * v) * (u * u) = u * (v * (u * u))` if and only if
`θ ∈ cocycleSubmodule R J V`. -/
theorem isJordanCocycle_iff_bilinExt [IsCommJordan J] (θ : J →ₗ[R] J →ₗ[R] V) :
    ((∀ u v : BilinExt θ, u * v = v * u) ∧
      (∀ u v : BilinExt θ, u * v * (u * u) = u * (v * (u * u)))) ↔
      θ ∈ cocycleSubmodule R J V := by
  constructor
  · rintro ⟨hcomm, hjord⟩
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · exact congrArg BilinExt.center (hcomm ⟨x, 0⟩ ⟨y, 0⟩)
    · have hj := congrArg BilinExt.center (hjord ⟨x, 0⟩ ⟨y, 0⟩)
      simp only [BilinExt.mul_center, BilinExt.mul_base] at hj
      have hs : ∀ a b : J, θ a b = θ b a := fun a b ↦
        congrArg BilinExt.center (hcomm ⟨a, 0⟩ ⟨b, 0⟩)
      rw [hs (x * y) (x * x), mul_comm y (x * x)] at hj
      exact hj
  · intro hθ
    have hsymm := (mem_cocycleSubmodule_iff.mp hθ).1
    have hjord := (mem_cocycleSubmodule_iff.mp hθ).2
    refine ⟨fun u v ↦ BilinExt.ext (mul_comm _ _) (hsymm _ _), fun u v ↦ BilinExt.ext ?_ ?_⟩
    · exact IsCommJordan.lmul_comm_rmul_rmul u.base v.base
    · simp only [BilinExt.mul_center, BilinExt.mul_base]
      rw [hsymm (u.base * v.base) (u.base * u.base), mul_comm v.base (u.base * u.base)]
      exact hjord u.base v.base

/-- Central extension algebra $J_\theta = J \oplus V$ associated to a Jordan 2-cocycle
`θ ∈ Z^2(J, V)`, with multiplication `(x, v) * (y, w) = (x * y, θ x y)`. -/
@[ext]
structure CentralExt (θ : cocycleSubmodule R J V) where
  /-- Base component in `J`. -/
  base : J
  /-- Central component in `V`. -/
  center : V

namespace CentralExt

variable {θ : cocycleSubmodule R J V}

/-- Zero element `⟨0, 0⟩` of `CentralExt θ`. -/
instance : Zero (CentralExt θ) := ⟨⟨0, 0⟩⟩

/-- Default inhabited element `0` of `CentralExt θ`. -/
instance : Inhabited (CentralExt θ) := ⟨0⟩

/-- Componentwise addition on `CentralExt θ`. -/
instance : Add (CentralExt θ) := ⟨fun x y ↦ ⟨x.base + y.base, x.center + y.center⟩⟩

/-- Componentwise negation on `CentralExt θ`. -/
instance : Neg (CentralExt θ) := ⟨fun x ↦ ⟨-x.base, -x.center⟩⟩

/-- Componentwise subtraction on `CentralExt θ`. -/
instance : Sub (CentralExt θ) := ⟨fun x y ↦ ⟨x.base - y.base, x.center - y.center⟩⟩

/-- Twisted multiplication `(x, v) * (y, w) = (x * y, θ x y)` on `CentralExt θ`. -/
instance : Mul (CentralExt θ) :=
  ⟨fun x y ↦ ⟨x.base * y.base, (θ : J →ₗ[R] J →ₗ[R] V) x.base y.base⟩⟩

/-- Componentwise scalar multiplication on `CentralExt θ`. -/
instance {S : Type*} [SMul S J] [SMul S V] : SMul S (CentralExt θ) :=
  ⟨fun s x ↦ ⟨s • x.base, s • x.center⟩⟩

@[simp, grind =] theorem zero_base : (0 : CentralExt θ).base = 0 := rfl

@[simp, grind =] theorem zero_center : (0 : CentralExt θ).center = 0 := rfl

@[simp, grind =] theorem add_base (x y : CentralExt θ) : (x + y).base = x.base + y.base := rfl

@[simp, grind =] theorem add_center (x y : CentralExt θ) :
    (x + y).center = x.center + y.center := rfl

@[simp, grind =] theorem neg_base (x : CentralExt θ) : (-x).base = -x.base := rfl

@[simp, grind =] theorem neg_center (x : CentralExt θ) : (-x).center = -x.center := rfl

@[simp, grind =] theorem sub_base (x y : CentralExt θ) : (x - y).base = x.base - y.base := rfl

@[simp, grind =] theorem sub_center (x y : CentralExt θ) :
    (x - y).center = x.center - y.center := rfl

@[simp, grind =] theorem mul_base (x y : CentralExt θ) : (x * y).base = x.base * y.base := rfl

@[simp, grind =] theorem mul_center (x y : CentralExt θ) :
    (x * y).center = (θ : J →ₗ[R] J →ₗ[R] V) x.base y.base := rfl

@[simp, grind =] theorem smul_base {S : Type*} [SMul S J] [SMul S V] (s : S) (x : CentralExt θ) :
    (s • x).base = s • x.base := rfl

@[simp, grind =] theorem smul_center {S : Type*} [SMul S J] [SMul S V] (s : S) (x : CentralExt θ) :
    (s • x).center = s • x.center := rfl

/-- Non-unital nonassociative commutative ring structure on `CentralExt θ`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (CentralExt θ) where
  add_assoc _ _ _ := CentralExt.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := CentralExt.ext (zero_add _) (zero_add _)
  add_zero _ := CentralExt.ext (add_zero _) (add_zero _)
  nsmul := (· • ·)
  nsmul_zero x := CentralExt.ext (zero_nsmul x.base) (zero_nsmul x.center)
  nsmul_succ n x := CentralExt.ext (succ_nsmul x.base n) (succ_nsmul x.center n)
  zsmul := (· • ·)
  zsmul_zero' x :=
    CentralExt.ext (SubNegMonoid.zsmul_zero' x.base) (SubNegMonoid.zsmul_zero' x.center)
  zsmul_succ' n x :=
    CentralExt.ext (SubNegMonoid.zsmul_succ' n x.base) (SubNegMonoid.zsmul_succ' n x.center)
  zsmul_neg' n x :=
    CentralExt.ext (SubNegMonoid.zsmul_neg' n x.base) (SubNegMonoid.zsmul_neg' n x.center)
  neg_add_cancel _ := CentralExt.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := CentralExt.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := CentralExt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  left_distrib _ _ _ := CentralExt.ext (left_distrib _ _ _) (map_add _ _ _)
  right_distrib _ _ _ := CentralExt.ext (right_distrib _ _ _) (LinearMap.map_add₂ _ _ _ _)
  zero_mul _ := CentralExt.ext (zero_mul _) (LinearMap.map_zero₂ _ _)
  mul_zero _ := CentralExt.ext (mul_zero _) (map_zero _)
  mul_comm x y :=
      CentralExt.ext (mul_comm _ _) ((mem_cocycleSubmodule_iff.mp θ.property).1 x.base y.base)

/-- Any central extension `CentralExt θ` of a commutative Jordan algebra `J` by a Jordan
2-cocycle `θ` is a commutative Jordan algebra. -/
instance instIsCommJordan [IsCommJordan J] : IsCommJordan (CentralExt θ) where
  lmul_comm_rmul_rmul u v := by
    refine CentralExt.ext (IsCommJordan.lmul_comm_rmul_rmul u.base v.base) ?_
    simp only [mul_center, mul_base]
    rw [(mem_cocycleSubmodule_iff.mp θ.property).1 (u.base * v.base) (u.base * u.base),
      mul_comm v.base (u.base * u.base)]
    exact (mem_cocycleSubmodule_iff.mp θ.property).2 u.base v.base

/-- `R`-module structure on `CentralExt θ`. -/
instance instModule : Module R (CentralExt θ) where
  one_smul _ := CentralExt.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := CentralExt.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := CentralExt.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := CentralExt.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := CentralExt.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := CentralExt.ext (zero_smul R _) (zero_smul R _)

/-- Left scalar associativity on `CentralExt θ`. -/
instance instIsScalarTower [IsScalarTower R J J] :
    IsScalarTower R (CentralExt θ) (CentralExt θ) where
  smul_assoc r x y := CentralExt.ext (smul_assoc r x.base y.base)
    (LinearMap.map_smul₂ (θ : J →ₗ[R] J →ₗ[R] V) r x.base y.base)

/-- Right scalar commutativity on `CentralExt θ`. -/
instance instSMulCommClass [SMulCommClass R J J] :
    SMulCommClass R (CentralExt θ) (CentralExt θ) where
  smul_comm r x y := CentralExt.ext (smul_comm r x.base y.base)
    (map_smul ((θ : J →ₗ[R] J →ₗ[R] V) x.base) r y.base).symm

variable (θ)

/-- Canonical `R`-algebra inclusion `Abelian V →ₙₐ[R] CentralExt θ`. -/
def inl : Abelian V →ₙₐ[R] CentralExt θ where
  toFun v := ⟨0, v.val⟩
  map_mul' _ _ := CentralExt.ext (mul_zero 0).symm (LinearMap.map_zero₂ _ 0).symm
  map_zero' := rfl
  map_add' x y := CentralExt.ext (add_zero 0).symm (Abelian.add_val x y)
  map_smul' r x := CentralExt.ext (smul_zero r).symm (Abelian.smul_val r x)

/-- Canonical projection `CentralExt θ →ₙₐ[R] J`. -/
def proj : CentralExt θ →ₙₐ[R] J where
  toFun := base
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `R`-linear equivalence `CentralExt θ ≃ₗ[R] J × V`. -/
def toProdLinearEquiv : CentralExt θ ≃ₗ[R] J × V where
  toFun x := (x.base, x.center)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {θ}

@[simp, grind =] theorem inl_apply (v : Abelian V) : inl θ v = ⟨0, v.val⟩ := rfl

@[simp, grind =] theorem proj_apply (x : CentralExt θ) : proj θ x = x.base := rfl

@[simp, grind =] theorem toProdLinearEquiv_apply (x : CentralExt θ) :
    toProdLinearEquiv (R := R) θ x = (x.base, x.center) := rfl

@[simp, grind =] theorem toProdLinearEquiv_symm_apply (p : J × V) :
    (toProdLinearEquiv (R := R) θ).symm p = ⟨p.1, p.2⟩ := rfl

theorem inl_injective : Function.Injective (inl θ) :=
  fun _ _ h ↦ Abelian.ext (congrArg center h)

theorem proj_surjective : Function.Surjective (proj θ) :=
  fun x ↦ ⟨⟨x, 0⟩, rfl⟩

/-- The canonical sequence `Abelian V →inl CentralExt θ →proj J` is a central extension. -/
theorem isCentralExtension_centralExt [IsScalarTower R J J] [SMulCommClass R J J] :
    IsCentralExtension (inl θ) (proj θ) := by
  refine ⟨⟨inl_injective, proj_surjective, fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
  · constructor
    · rintro ⟨v, rfl⟩; rfl
    · intro h0; exact ⟨⟨x.center⟩, CentralExt.ext h0.symm rfl⟩
  · rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker] at hx
    change x.base = 0 at hx
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro y
    refine ⟨CentralExt.ext ?_ ?_, CentralExt.ext ?_ ?_⟩ <;>
      simp [hx, map_zero]

end CentralExt

/-- Coboundary shear isomorphism `CentralExt θ₂ ≃ₙₐ[R] CentralExt θ₁` when
`θ₁ = θ₂ + δ f`. -/
def shearEquiv [IsScalarTower R J J] [SMulCommClass R J J]
    {θ₁ θ₂ : cocycleSubmodule R J V} (f : J →ₗ[R] V)
    (hf : (θ₁ : J →ₗ[R] J →ₗ[R] V) = (θ₂ : J →ₗ[R] J →ₗ[R] V) + coboundaryBilin f) :
    CentralExt θ₂ ≃ₙₐ[R] CentralExt θ₁ where
  toFun x := ⟨x.base, f x.base + x.center⟩
  invFun y := ⟨y.base, y.center - f y.base⟩
  left_inv x := CentralExt.ext rfl (by simp)
  right_inv y := CentralExt.ext rfl (by simp)
  map_mul' x y := by
    refine CentralExt.ext rfl ?_
    have heval := LinearMap.congr_fun (LinearMap.congr_fun hf x.base) y.base
    simp only [LinearMap.add_apply, coboundaryBilin_apply] at heval
    simp [heval, add_comm]
  map_add' x y := CentralExt.ext rfl (by simp [map_add]; abel)
  map_smul' r x := CentralExt.ext rfl (by simp [map_smul])

@[simp, grind =]
theorem shearEquiv_apply [IsScalarTower R J J] [SMulCommClass R J J]
    {θ₁ θ₂ : cocycleSubmodule R J V} (f : J →ₗ[R] V)
    (hf : (θ₁ : J →ₗ[R] J →ₗ[R] V) = (θ₂ : J →ₗ[R] J →ₗ[R] V) + coboundaryBilin f)
    (x : CentralExt θ₂) :
    shearEquiv f hf x = ⟨x.base, f x.base + x.center⟩ :=
  rfl

@[simp, grind =]
theorem shearEquiv_symm_apply [IsScalarTower R J J] [SMulCommClass R J J]
    {θ₁ θ₂ : cocycleSubmodule R J V} (f : J →ₗ[R] V)
    (hf : (θ₁ : J →ₗ[R] J →ₗ[R] V) = (θ₂ : J →ₗ[R] J →ₗ[R] V) + coboundaryBilin f)
    (y : CentralExt θ₁) :
    (shearEquiv f hf).symm y = ⟨y.base, y.center - f y.base⟩ :=
  rfl

/-- Cohomologous 2-cocycles define equivalent central extensions. -/
theorem isEquivExtension_of_h2_eq [IsCommJordan J] [IsScalarTower R J J] [SMulCommClass R J J]
    {θ₁ θ₂ : cocycleSubmodule R J V} (h : H2.mk R J V θ₁ = H2.mk R J V θ₂) :
    IsEquivExtension (CentralExt.inl θ₂) (CentralExt.proj θ₂)
      (CentralExt.inl θ₁) (CentralExt.proj θ₁) := by
  obtain ⟨f, hf⟩ := H2.mk_eq_mk_iff.mp h
  refine ⟨shearEquiv f hf, fun v ↦ ?_, fun _ ↦ rfl⟩
  exact CentralExt.ext rfl (by simp)

/-- The trivial cocycle `0 ∈ Z^2(J, V)` produces the direct product `ProdAlg J (Abelian V)`. -/
def centralExtZeroEquivProdAlg :
    CentralExt (0 : cocycleSubmodule R J V) ≃ₙₐ[R] ProdAlg J (Abelian V) where
  toFun x := ⟨x.base, ⟨x.center⟩⟩
  invFun p := ⟨p.fst, p.snd.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem centralExtZeroEquivProdAlg_apply (x : CentralExt (0 : cocycleSubmodule R J V)) :
    centralExtZeroEquivProdAlg (R := R) x = ⟨x.base, ⟨x.center⟩⟩ :=
  rfl

@[simp, grind =]
theorem centralExtZeroEquivProdAlg_symm_apply (p : ProdAlg J (Abelian V)) :
    (centralExtZeroEquivProdAlg (R := R)).symm p = ⟨p.fst, p.snd.val⟩ :=
  rfl

/-- A central extension defined by a 2-coboundary `δ f` is isomorphic to `ProdAlg J (Abelian V)`. -/
def centralExtCoboundaryEquivProdAlg [IsCommJordan J] [IsScalarTower R J J] [SMulCommClass R J J]
    (f : J →ₗ[R] V) :
    CentralExt (coboundaryHom R J V f) ≃ₙₐ[R] ProdAlg J (Abelian V) :=
  (shearEquiv (-f) (by
    ext x y
    simp)).trans centralExtZeroEquivProdAlg

/-- A central extension defined by a 2-coboundary is a trivial extension. -/
theorem isTrivialExtension_centralExt_coboundary [IsCommJordan J] [IsScalarTower R J J]
    [SMulCommClass R J J] (f : J →ₗ[R] V) :
    IsTrivialExtension (CentralExt.inl (coboundaryHom R J V f))
      (CentralExt.proj (coboundaryHom R J V f)) := by
  have heq : IsEquivExtension (CentralExt.inl (coboundaryHom R J V f))
      (CentralExt.proj (coboundaryHom R J V f))
      (ProdAlg.inl R (Abelian V) J) (ProdAlg.sndHom R (Abelian V) J) := by
    refine ⟨(centralExtCoboundaryEquivProdAlg f).trans (ProdAlg.comm R J (Abelian V)),
      fun v ↦ ?_, fun _ ↦ rfl⟩
    exact ProdAlg.ext (Abelian.ext (by simp [centralExtCoboundaryEquivProdAlg])) rfl
  exact isTrivialExtension_iff_isEquivExtension_prodAlg.mpr heq

end BilinAndCentralExt

section SectionRecovery

variable {R L P M : Type*} [CommRing R]
  [NonUnitalNonAssocCommRing L] [Module R L]
  [NonUnitalNonAssocCommRing P] [Module R P] [IsScalarTower R P P] [SMulCommClass R P P]
  [NonUnitalNonAssocCommRing M] [Module R M] [IsScalarTower R M M] [SMulCommClass R M M]

/-- Canonical `R`-linear equivalence identifying the kernel `L` of an extension
`L →ε P →proj M` with `(ker proj).toSubmodule`. -/
noncomputable def kerLinearEquivOfExtension {ε : L →ₙₐ[R] P} {proj : P →ₙₐ[R] M}
    (hext : IsExtension ε proj) :
    L ≃ₗ[R] (NonAssocAlgebra.Ideal.ker proj).toSubmodule :=
  let εLin : L →ₗ[R] (NonAssocAlgebra.Ideal.ker proj).toSubmodule :=
    (NonAssocAlgebra.Ideal.homToLinearMap ε).codRestrict _ fun l ↦ by
      rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker]
      exact (hext.2.2 (ε l)).mp ⟨l, rfl⟩
  LinearEquiv.ofBijective εLin
    ⟨fun _ _ hab ↦ hext.1 (congrArg Subtype.val hab),
     fun ⟨p, hp⟩ ↦ by
       rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker] at hp
       obtain ⟨l, hl⟩ := (hext.2.2 p).mpr hp
       exact ⟨l, Subtype.ext hl⟩⟩

/-- Bilinear defect `(x, y) ↦ ε⁻¹(s x * s y - s (x * y))` of a linear section `s : M →ₗ[R] P`
of a central extension `L →ε P →proj M`. -/
noncomputable def sectionCocycleBilin {ε : L →ₙₐ[R] P} {proj : P →ₙₐ[R] M}
    (hext : IsCentralExtension ε proj) (s : M →ₗ[R] P) (hs : ∀ m : M, proj (s m) = m) :
    M →ₗ[R] M →ₗ[R] L :=
  let e := kerLinearEquivOfExtension hext.1
  let defect : M →ₗ[R] M →ₗ[R] (NonAssocAlgebra.Ideal.ker proj).toSubmodule :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨s x * s y - s (x * y), by
            rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker,
              map_sub, map_mul, hs, hs, hs, sub_self]⟩
          map_add' := fun _ _ ↦ Subtype.ext <| by
            simp only [map_add, mul_add, Submodule.coe_add]
            abel
          map_smul' := fun _ _ ↦ Subtype.ext <| by
            simp only [map_smul, mul_smul_comm, SetLike.val_smul, RingHom.id_apply, smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by
        simp only [map_add, add_mul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          Submodule.coe_add]
        abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| by
        simp only [map_smul, smul_mul_assoc, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, SetLike.val_smul, RingHom.id_apply, smul_sub] }
  { toFun := fun x ↦ e.symm.toLinearMap.comp (defect x)
    map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
      simp [map_add]
    map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
      simp [map_smul] }

theorem sectionCocycleBilin_spec {ε : L →ₙₐ[R] P} {proj : P →ₙₐ[R] M}
    (hext : IsCentralExtension ε proj) (s : M →ₗ[R] P) (hs : ∀ m : M, proj (s m) = m)
    (x y : M) :
    ε (sectionCocycleBilin hext s hs x y) = s x * s y - s (x * y) := by
  let e := kerLinearEquivOfExtension hext.1
  have h1 : ((e (e.symm ⟨s x * s y - s (x * y), by
      rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker,
        map_sub, map_mul, hs, hs, hs, sub_self]⟩) :
      (NonAssocAlgebra.Ideal.ker proj).toSubmodule) : P) = s x * s y - s (x * y) := by
    rw [e.apply_symm_apply]
  exact h1

variable [IsCommJordan P] [IsCommJordan M]

/-- The bilinear defect `sectionCocycleBilin` of a central extension section is a Jordan
2-cocycle. -/
theorem isJordanCocycle_sectionCocycleBilin {ε : L →ₙₐ[R] P} {proj : P →ₙₐ[R] M}
    (hext : IsCentralExtension ε proj) (s : M →ₗ[R] P) (hs : ∀ m : M, proj (s m) = m) :
    IsJordanCocycle (sectionCocycleBilin hext s hs) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · apply hext.1.1
    rw [sectionCocycleBilin_spec, sectionCocycleBilin_spec, mul_comm (s x) (s y), mul_comm x y]
  · apply hext.1.1
    rw [sectionCocycleBilin_spec, sectionCocycleBilin_spec]
    have hann : ∀ a b : M, s a * s b - s (a * b) ∈ NonAssocAlgebra.annihilator R P := fun a b ↦ by
      apply hext.2
      rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker,
        map_sub, map_mul, hs, hs, hs, sub_self]
    have hkillL : ∀ (a b : M) (p : P), (s a * s b - s (a * b)) * p = 0 := fun a b p ↦
      (NonAssocAlgebra.mem_annihilator_iff.mp (hann a b) p).1
    have hkillR : ∀ (a b : M) (p : P), p * (s a * s b - s (a * b)) = 0 := fun a b p ↦
      (NonAssocAlgebra.mem_annihilator_iff.mp (hann a b) p).2
    have hmul : s (x * x) * s (x * y) = s x * s (x * x * y) := by
      have e1 : s (x * x) * s (x * y) = (s x * s x) * s (x * y) := by
        have hL := hkillL x x (s (x * y))
        rw [sub_mul, sub_eq_zero] at hL
        exact hL.symm
      have e2 : (s x * s x) * s (x * y) = (s x * s x) * (s x * s y) := by
        have hR := hkillR x y (s x * s x)
        rw [mul_sub, sub_eq_zero] at hR
        exact hR.symm
      have e3 : (s x * s x) * (s x * s y) = s x * ((s x * s x) * s y) := by
        rw [mul_comm (s x * s x) (s x * s y), mul_comm (s x * s x) (s y)]
        exact IsCommJordan.lmul_comm_rmul_rmul (s x) (s y)
      have e4 : s x * ((s x * s x) * s y) = s x * (s (x * x) * s y) := by
        congr 1
        have hL := hkillL x x (s y)
        rw [sub_mul, sub_eq_zero] at hL
        exact hL
      have e5 : s x * (s (x * x) * s y) = s x * s (x * x * y) := by
        have hR := hkillR (x * x) y (s x)
        rw [mul_sub, sub_eq_zero] at hR
        exact hR
      exact e1.trans (e2.trans (e3.trans (e4.trans e5)))
    have hbase : (x * x) * (x * y) = x * (x * x * y) := by
      rw [mul_comm (x * x) (x * y), mul_comm (x * x) y]
      exact IsCommJordan.lmul_comm_rmul_rmul x y
    rw [hmul, hbase]

/-- The Jordan 2-cocycle `Z^2(M, L)` associated to a linear section `s : M →ₗ[R] P` of a
central extension `L →ε P →proj M`. -/
noncomputable def sectionCocycle {ε : L →ₙₐ[R] P} {proj : P →ₙₐ[R] M}
    (hext : IsCentralExtension ε proj) (s : M →ₗ[R] P) (hs : ∀ m : M, proj (s m) = m) :
    cocycleSubmodule R M L :=
  ⟨sectionCocycleBilin hext s hs, isJordanCocycle_sectionCocycleBilin hext s hs⟩

/-- Equivalence of any central extension `L →ε P →proj M` admitting a linear section `s` with the
constructed central extension `CentralExt (sectionCocycle hext s hs)`. -/
noncomputable def centralExtEquivOfSection {ε : L →ₙₐ[R] P} {proj : P →ₙₐ[R] M}
    (hext : IsCentralExtension ε proj) (s : M →ₗ[R] P) (hs : ∀ m : M, proj (s m) = m) :
    P ≃ₙₐ[R] CentralExt (sectionCocycle hext s hs) :=
  let e := kerLinearEquivOfExtension hext.1
  let diffKer : P →ₗ[R] (NonAssocAlgebra.Ideal.ker proj).toSubmodule :=
    { toFun := fun p ↦ ⟨p - s (proj p), by
        rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker,
          map_sub, hs, sub_self]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [map_add, Submodule.coe_add]
        abel
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [map_smul, SetLike.val_smul, RingHom.id_apply, smul_sub] }
  { toFun := fun p ↦ ⟨proj p, e.symm (diffKer p)⟩
    invFun := fun x ↦ s x.base + ε x.center
    left_inv := fun p ↦ by
      have he : ε (e.symm (diffKer p)) = p - s (proj p) := by
        change ((e (e.symm (diffKer p)) :
          (NonAssocAlgebra.Ideal.ker proj).toSubmodule) : P) = p - s (proj p)
        rw [e.apply_symm_apply]
        rfl
      change s (proj p) + ε (e.symm (diffKer p)) = p
      rw [he, add_sub_cancel]
    right_inv := fun x ↦ by
      refine CentralExt.ext ?_ ?_
      · simp only [map_add, hs, (hext.1.2.2 (ε x.center)).mp ⟨x.center, rfl⟩, add_zero]
      · apply e.injective
        apply Subtype.ext
        have he : ((e (e.symm (diffKer (s x.base + ε x.center))) :
            (NonAssocAlgebra.Ideal.ker proj).toSubmodule) : P) =
            (s x.base + ε x.center) - s (proj (s x.base + ε x.center)) := by
          rw [e.apply_symm_apply]
          rfl
        change ((e (e.symm (diffKer (s x.base + ε x.center))) :
            (NonAssocAlgebra.Ideal.ker proj).toSubmodule) : P) = ε x.center
        rw [he, map_add, hs, (hext.1.2.2 (ε x.center)).mp ⟨x.center, rfl⟩, add_zero]
        abel
    map_mul' := fun p q ↦ by
      refine CentralExt.ext (map_mul proj p q) ?_
      have hp : p = s (proj p) + ε (e.symm (diffKer p)) := by
        have h1 : ε (e.symm (diffKer p)) = p - s (proj p) := by
          change ((e (e.symm (diffKer p)) :
            (NonAssocAlgebra.Ideal.ker proj).toSubmodule) : P) = p - s (proj p)
          rw [e.apply_symm_apply]
          rfl
        rw [h1, add_sub_cancel]
      have hq : q = s (proj q) + ε (e.symm (diffKer q)) := by
        have h1 : ε (e.symm (diffKer q)) = q - s (proj q) := by
          change ((e (e.symm (diffKer q)) :
            (NonAssocAlgebra.Ideal.ker proj).toSubmodule) : P) = q - s (proj q)
          rw [e.apply_symm_apply]
          rfl
        rw [h1, add_sub_cancel]
      have hann : ∀ l : L, ε l ∈ NonAssocAlgebra.annihilator R P := fun l ↦ by
        apply hext.2
        rw [NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker]
        exact (hext.1.2.2 (ε l)).mp ⟨l, rfl⟩
      have hpq : p * q = s (proj p) * s (proj q) := by
        conv_lhs => rw [hp, hq]
        rw [add_mul, mul_add, mul_add,
          (NonAssocAlgebra.mem_annihilator_iff.mp (hann _) _).2,
          (NonAssocAlgebra.mem_annihilator_iff.mp (hann _) _).1,
          (NonAssocAlgebra.mem_annihilator_iff.mp (hann _) _).1]
        simp
      apply hext.1.1
      change ε (e.symm (diffKer (p * q))) = ε (sectionCocycleBilin hext s hs (proj p) (proj q))
      have hL : ε (e.symm (diffKer (p * q))) = p * q - s (proj (p * q)) := by
        change ((e (e.symm (diffKer (p * q))) :
          (NonAssocAlgebra.Ideal.ker proj).toSubmodule) : P) = p * q - s (proj (p * q))
        rw [e.apply_symm_apply]
        rfl
      rw [hL, sectionCocycleBilin_spec, hpq, map_mul, hs, hs]
    map_add' := fun p q ↦ CentralExt.ext (map_add proj p q)
      (map_add (e.symm.toLinearMap.comp diffKer) p q)
    map_smul' := fun r p ↦ CentralExt.ext (map_smul proj r p)
      (map_smul (e.symm.toLinearMap.comp diffKer) r p) }

@[simp, grind =]
theorem centralExtEquivOfSection_apply {ε : L →ₙₐ[R] P} {proj : P →ₙₐ[R] M}
    (hext : IsCentralExtension ε proj) (s : M →ₗ[R] P) (hs : ∀ m : M, proj (s m) = m) (p : P) :
    (centralExtEquivOfSection hext s hs p).base = proj p :=
  rfl

@[simp, grind =]
theorem centralExtEquivOfSection_symm_apply {ε : L →ₙₐ[R] P} {proj : P →ₙₐ[R] M}
    (hext : IsCentralExtension ε proj) (s : M →ₗ[R] P) (hs : ∀ m : M, proj (s m) = m)
    (x : CentralExt (sectionCocycle hext s hs)) :
    (centralExtEquivOfSection hext s hs).symm x = s x.base + ε x.center :=
  rfl

end SectionRecovery

/-- Quotient of a commutative Jordan algebra by a two-sided ideal inherits `IsCommJordan`. -/
scoped instance instIsCommJordanQuotient {R J : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing J] [Module R J] (I : NonAssocAlgebra.Ideal R J) [IsCommJordan J] :
    IsCommJordan (J ⧸ I) where
  lmul_comm_rmul_rmul := by
    rintro ⟨x⟩ ⟨y⟩
    exact congrArg I.mkQ (IsCommJordan.lmul_comm_rmul_rmul x y)

section FieldCentralQuotient

variable (K : Type*) [Field K]

/-- The two-sided annihilator ideal `NonAssocAlgebra.annihilator K J` of a commutative
algebra. -/
def annihilatorIdeal (J : Type*) [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] : NonAssocAlgebra.Ideal K J :=
  NonAssocAlgebra.Ideal.ofMulMem (NonAssocAlgebra.annihilator K J)
    (fun a _ hx ↦ by
      rw [NonAssocAlgebra.mem_annihilator_iff] at hx ⊢
      intro y
      rw [(hx a).2, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩)
    (fun _ hx a ↦ by
      rw [NonAssocAlgebra.mem_annihilator_iff] at hx ⊢
      intro y
      rw [(hx a).1, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩)

section

variable {J : Type*} [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J]

@[simp, grind =]
theorem toSubmodule_annihilatorIdeal :
    (annihilatorIdeal K J).toSubmodule = NonAssocAlgebra.annihilator K J :=
  rfl

@[simp, grind =]
theorem mem_annihilatorIdeal_iff {x : J} :
    x ∈ annihilatorIdeal K J ↔ x ∈ NonAssocAlgebra.annihilator K J :=
  Iff.rfl

/-- Any two-sided ideal `I` of a commutative Jordan `K`-algebra `J` contained in the annihilator
`NonAssocAlgebra.annihilator K J` realizes `J` as a central extension of `J ⧸ I` by `I`. -/
theorem isCentralExtension_ideal_quotient (I : NonAssocAlgebra.Ideal K J)
    (hI : I.toSubmodule ≤ NonAssocAlgebra.annihilator K J) :
    IsCentralExtension I.subtype I.mkQ := by
  refine ⟨⟨I.subtype_injective, I.mkQ_surjective, fun x ↦ ?_⟩, ?_⟩
  · constructor
    · rintro ⟨_, rfl⟩
      exact NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr (by simp)
    · intro hx
      rw [NonAssocAlgebra.Ideal.mkQ_eq_zero_iff] at hx
      exact ⟨⟨x, hx⟩, rfl⟩
  · simpa [NonAssocAlgebra.Ideal.ker_mkQ] using hI

/-- When `J` is finite-dimensional with nontrivial annihilator `Z(J) ≠ ⊥`, the quotient
`J ⧸ annihilatorIdeal K J` has strictly smaller dimension than `J`. -/
theorem finrank_quotient_annihilatorIdeal_lt [FiniteDimensional K J]
    (hZ : NonAssocAlgebra.annihilator K J ≠ ⊥) :
    Module.finrank K (J ⧸ annihilatorIdeal K J) < Module.finrank K J := by
  have hpos : 0 < Module.finrank K (annihilatorIdeal K J).toSubmodule :=
    Nat.pos_of_ne_zero fun h0 ↦ hZ (Submodule.finrank_eq_zero.mp h0)
  have hadd := Submodule.finrank_quotient_add_finrank (annihilatorIdeal K J).toSubmodule
  change Module.finrank K (J ⧸ annihilatorIdeal K J) +
      Module.finrank K (annihilatorIdeal K J).toSubmodule = Module.finrank K J at hadd
  omega

variable [IsCommJordan J]

/-- Every commutative Jordan algebra `J` over a field `K` with a two-sided central ideal `I`
is isomorphic to `CentralExt θ` for some `θ : cocycleSubmodule K (J ⧸ I) I`. -/
theorem exists_centralExt_algEquiv_quotient (I : NonAssocAlgebra.Ideal K J)
    (hI : I.toSubmodule ≤ NonAssocAlgebra.annihilator K J) :
    ∃ θ : cocycleSubmodule K (J ⧸ I) I, Nonempty (J ≃ₙₐ[K] CentralExt θ) := by
  have hExt : IsCentralExtension I.subtype I.mkQ := isCentralExtension_ideal_quotient K I hI
  obtain ⟨s, hs⟩ :=
    (NonAssocAlgebra.Ideal.homToLinearMap I.mkQ).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr I.mkQ_surjective)
  have hs' : ∀ m : J ⧸ I, I.mkQ (s m) = m := fun m ↦ LinearMap.congr_fun hs m
  exact ⟨sectionCocycle hExt s hs', ⟨centralExtEquivOfSection hExt s hs'⟩⟩

/-- Every commutative Jordan algebra `J` over a field `K` is isomorphic to a central extension
`CentralExt θ` of `J ⧸ annihilatorIdeal K J` by `annihilatorIdeal K J`. -/
theorem exists_centralExt_algEquiv_quotient_annihilator :
    ∃ θ : cocycleSubmodule K (J ⧸ annihilatorIdeal K J) (annihilatorIdeal K J),
      Nonempty (J ≃ₙₐ[K] CentralExt θ) :=
  exists_centralExt_algEquiv_quotient K (annihilatorIdeal K J) le_rfl

end

end FieldCentralQuotient

/-! ### 3. Linearization of Jordan 2-Cocycles and Characteristic-3 Sharpness -/

section Linearization

variable {R J V : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [AddCommGroup V] [Module R V]

/-- Multilinearized cocycle identity for a symmetric bilinear map `θ : J →ₗ[R] J →ₗ[R] V`:
`θ x (v * (y * z)) + θ y (v * (x * z)) + θ z (v * (x * y)) =
  θ (x * y) (z * v) + θ (y * z) (x * v) + θ (x * z) (y * v)`. -/
def IsLinearizedJordanCocycle (θ : J →ₗ[R] J →ₗ[R] V) : Prop :=
  (∀ x y : J, θ x y = θ y x) ∧
    ∀ x y z v : J,
      θ x (v * (y * z)) + θ y (v * (x * z)) + θ z (v * (x * y)) =
        θ (x * y) (z * v) + θ (y * z) (x * v) + θ (x * z) (y * v)

theorem isLinearizedJordanCocycle_def (θ : J →ₗ[R] J →ₗ[R] V) :
    IsLinearizedJordanCocycle θ =
      ((∀ x y : J, θ x y = θ y x) ∧
        ∀ x y z v : J,
          θ x (v * (y * z)) + θ y (v * (x * z)) + θ z (v * (x * y)) =
            θ (x * y) (z * v) + θ (y * z) (x * v) + θ (x * z) (y * v)) :=
  rfl

@[simp, grind =]
theorem isLinearizedJordanCocycle_iff {θ : J →ₗ[R] J →ₗ[R] V} :
    IsLinearizedJordanCocycle θ ↔
      (∀ x y : J, θ x y = θ y x) ∧
        ∀ x y z v : J,
          θ x (v * (y * z)) + θ y (v * (x * z)) + θ z (v * (x * y)) =
            θ (x * y) (z * v) + θ (y * z) (x * v) + θ (x * z) (y * v) :=
  Iff.rfl

/-- Over any commutative ring `R` in which `2` is invertible, every Jordan 2-cocycle satisfies
the linearized cocycle identity. -/
theorem isLinearizedJordanCocycle_of_isJordanCocycle [Invertible (2 : R)]
    {θ : J →ₗ[R] J →ₗ[R] V} (hθ : IsJordanCocycle θ) :
    IsLinearizedJordanCocycle θ := by
  refine ⟨hθ.1, fun x y z v ↦ ?_⟩
  let F : J → V := fun w ↦ θ (w * w) (w * v) - θ w (w * w * v)
  have hF0 : ∀ w : J, F w = 0 := fun w ↦ sub_eq_zero.mpr (hθ.2 w v)
  have hpol :
      F (x + y + z) - F (x + y) - F (x + z) - F (y + z) + F x + F y + F z = 0 := by
    rw [hF0, hF0, hF0, hF0, hF0, hF0, hF0]
    simp
  have htwo :
      (2 : R) •
          ((θ (x * y) (z * v) + θ (y * z) (x * v) + θ (x * z) (y * v)) -
            (θ x (v * (y * z)) + θ y (v * (x * z)) + θ z (v * (x * y)))) =
        0 := by
    rw [← hpol]
    dsimp only [F]
    simp only [add_mul, mul_add, map_add, LinearMap.add_apply, two_smul]
    simp only [mul_comm y x, mul_comm z x, mul_comm z y, mul_comm v (y * z), mul_comm v (x * z),
      mul_comm v (x * y), hθ.1 (y * z) (x * v), hθ.1 (x * z) (y * v), hθ.1 (x * y) (z * v)]
    simp only [hθ.1 (x * y) _, hθ.1 (x * z) _, hθ.1 (y * z) _]
    abel
  have hdiff :
      (θ (x * y) (z * v) + θ (y * z) (x * v) + θ (x * z) (y * v)) -
        (θ x (v * (y * z)) + θ y (v * (x * z)) + θ z (v * (x * y))) = 0 := by
    simpa [smul_smul] using congrArg (⅟(2 : R) • ·) htwo
  exact (sub_eq_zero.mp hdiff).symm

/-- When `3` is invertible in `R`, any symmetric bilinear map satisfying the linearized cocycle
identity is a Jordan 2-cocycle. -/
theorem isJordanCocycle_of_isLinearizedJordanCocycle [Invertible (3 : R)]
    {θ : J →ₗ[R] J →ₗ[R] V} (hlin : IsLinearizedJordanCocycle θ) :
    IsJordanCocycle θ := by
  refine ⟨hlin.1, fun x y ↦ ?_⟩
  have h := hlin.2 x x x y
  have h3 : (3 : R) • θ x (y * (x * x)) = (3 : R) • θ (x * x) (x * y) := by
    have hsum : (3 : R) • θ x (y * (x * x)) =
        θ x (y * (x * x)) + θ x (y * (x * x)) + θ x (y * (x * x)) := by
      rw [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    have hsum' : (3 : R) • θ (x * x) (x * y) =
        θ (x * x) (x * y) + θ (x * x) (x * y) + θ (x * x) (x * y) := by
      rw [show (3 : R) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [hsum, hsum']
    simpa [mul_comm (x * x) (x * y), hlin.1 (x * y) (x * x)] using h
  have hmul : θ x (y * (x * x)) = θ (x * x) (x * y) := by
    simpa [smul_smul] using congrArg (⅟(3 : R) • ·) h3
  rw [mul_comm (x * x) y, ← hmul]

/-! #### Sharpness witness in characteristic 3 -/

private def witnessJ22Mul :
    (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
  ((LinearMap.mul (ZMod 3) (ZMod 3)).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)).compr₂
    (LinearMap.single (ZMod 3) (fun _ : Fin 2 ↦ ZMod 3) 1)

private theorem witnessJ22Mul_symm (x y : Fin 2 → ZMod 3) :
    witnessJ22Mul x y = witnessJ22Mul y x :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, mul_comm (x 0) (y 0)⟩)

/-- Characteristic-`3` sharpness counterexample: on the `2`-dimensional nilpotent Jordan algebra
`a² = b` over `ZMod 3` (where `2` is invertible but `3 = 0`), the symmetric bilinear form
`(x, y) ↦ x₁ y₁` satisfies `IsLinearizedJordanCocycle` yet fails `IsJordanCocycle`. -/
theorem not_isJordanCocycle_of_isLinearized_zmod3 :
    ∃ (J : Type) (_ : NonUnitalNonAssocCommRing J) (_ : Module (ZMod 3) J)
      (_ : IsCommJordan J) (θ : J →ₗ[ZMod 3] J →ₗ[ZMod 3] ZMod 3),
      IsLinearizedJordanCocycle θ ∧ ¬ IsJordanCocycle θ := by
  have hm0 (u v : LinearMap.BilinAlg witnessJ22Mul) : (u * v).val 0 = 0 := rfl
  have hm1 (u v : LinearMap.BilinAlg witnessJ22Mul) : (u * v).val 1 = u.val 0 * v.val 0 := rfl
  let _instComm : NonUnitalNonAssocCommRing (LinearMap.BilinAlg witnessJ22Mul) :=
    { __ := LinearMap.BilinAlg.instNonUnitalNonAssocRing
      mul_comm x y := LinearMap.BilinAlg.ext (witnessJ22Mul_symm x.val y.val) }
  let _instJord : IsCommJordan (LinearMap.BilinAlg witnessJ22Mul) :=
    { lmul_comm_rmul_rmul x y := LinearMap.BilinAlg.ext <| funext <| Fin.forall_fin_two.mpr
        ⟨by simp [hm0], by simp [hm1, hm0]⟩ }
  let θ : LinearMap.BilinAlg witnessJ22Mul →ₗ[ZMod 3]
      LinearMap.BilinAlg witnessJ22Mul →ₗ[ZMod 3] ZMod 3 :=
    (LinearMap.mul (ZMod 3) (ZMod 3)).compl₁₂
      ((LinearMap.proj 1).comp (LinearMap.ofBilinAlg witnessJ22Mul).toLinearMap)
      ((LinearMap.proj 1).comp (LinearMap.ofBilinAlg witnessJ22Mul).toLinearMap)
  have hθ (u v : LinearMap.BilinAlg witnessJ22Mul) : θ u v = u.val 1 * v.val 1 := rfl
  refine ⟨LinearMap.BilinAlg witnessJ22Mul, _instComm, inferInstance, _instJord, θ, ?_, ?_⟩
  · refine ⟨fun x y ↦ mul_comm (x.val 1) (y.val 1), fun x y z v ↦ ?_⟩
    have hl : θ x (v * (y * z)) + θ y (v * (x * z)) + θ z (v * (x * y)) = 0 := by
      simp [hθ, hm1, hm0]
    have hr : θ (x * y) (z * v) + θ (y * z) (x * v) + θ (x * z) (y * v) =
        (3 : ZMod 3) * (x.val 0 * y.val 0 * z.val 0 * v.val 0) := by
      simp only [hθ, hm1]; ring
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [hl, hr, h3, zero_mul]
  · intro ⟨_, hcoc⟩
    let a : LinearMap.BilinAlg witnessJ22Mul := ⟨![1, 0]⟩
    have hval := hcoc a a
    have hl : θ (a * a) (a * a) = 1 := by simp [hθ, hm1, a]
    have hr : θ a (a * a * a) = 0 := by simp [hθ, hm1, hm0, a]
    rw [hl, hr] at hval
    exact one_ne_zero hval

end Linearization

end CommJordan
