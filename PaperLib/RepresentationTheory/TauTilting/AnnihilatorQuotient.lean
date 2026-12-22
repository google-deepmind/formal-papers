module

public import PaperLib.RepresentationTheory.TauTilting.Basic
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.TauRigid

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Annihilator Quotient Rings and Projective Lifting

Given a finite-dimensional `k`-algebra `Λ` and a `Λ`-module `U`, this module constructs the
two-sided annihilator ideal `annIdeal U`, the faithful quotient algebra `AnnQuot U = Λ / ann_Λ(U)`,
restriction `RestrictQuot` along `Λ →+* AnnQuot U`, annihilated module wrappers `AnnMod`, and
quotient modules `annQuotMod U X = X / ann_Λ(U) X`, and proves:

1. Finite-dimensionality and projectivity preservation (`finiteDimensional_annQuot`,
   `finiteDimensional_annModOf`, `finiteDimensional_annQuotMod`, `projective_annQuotMod`).
2. Preservation of indecomposability and pairwise non-isomorphism for indecomposable projectives
   having nonzero morphisms into `U` (`indecomposable_annQuotMod_family`).
3. Annihilation of `Fac(U)` (`ann_of_mem_facClass`) and biproduct compatibility of `annHomOf`
   (`annHomOfBiproductIso`).

## Main declarations

* `ModuleCat.annIdeal`, `ModuleCat.AnnQuot`, `ModuleCat.annQuotHom`, `ModuleCat.RestrictQuot`,
  `ModuleCat.restrictQuotObj`, `ModuleCat.quotByAnn`, `ModuleCat.annQuotMod`, `ModuleCat.AnnMod`,
  `ModuleCat.annModOf`, `ModuleCat.annHomOf`, `ModuleCat.dualAnnQuotMod`.
* `ModuleCat.projective_annQuotMod`, `ModuleCat.indecomposable_annQuotMod_family`.

## References

* Peigen Cao, *Modules determined by their Newton polytopes*, arXiv:2501.07310 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

section AnnihilatorQuotient

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

/-- Coordinate-wise vanishing implies vanishing in a biproduct of modules. -/
lemma eq_zero_of_pi_eq_zero_ann {R : Type u} [Ring R] {ι : Type}
    {X : ι → ModuleCat.{u} R} [HasBiproduct X] (z : (biproduct X : ModuleCat.{u} R))
    (hz : ∀ j, (biproduct.π X j).hom z = 0) : z = 0 := by
  let φ : ModuleCat.of R R ⟶ (biproduct X : ModuleCat.{u} R) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (biproduct X : ModuleCat.{u} R) z)
  have hφ : φ = 0 := by
    apply biproduct.hom_ext; intro j
    apply ModuleCat.hom_ext; refine LinearMap.ext fun r ↦ ?_
    simp only [zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    change (biproduct.π X j).hom
      (LinearMap.toSpanSingleton R (biproduct X : ModuleCat.{u} R) z r) = 0
    rw [LinearMap.toSpanSingleton_apply, (biproduct.π X j).hom.map_smul, hz j, smul_zero]
  simpa [φ] using ConcreteCategory.congr_hom hφ (1 : R)

/-- Two-sided annihilator ideal of a `Λ`-module `U`. -/
def annIdeal {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ) : TwoSidedIdeal Λ :=
  TwoSidedIdeal.mk' { c : Λ | ∀ u : U, c • u = 0 }
    (fun _ ↦ zero_smul Λ _)
    (fun ha hb u ↦ by rw [add_smul, ha u, hb u, add_zero])
    (fun ha u ↦ by rw [neg_smul, ha u, neg_zero])
    (fun {c d} hd u ↦ by rw [mul_smul, hd u, smul_zero])
    (fun {c d} hc u ↦ by rw [mul_smul, hc (d • u)])

@[simp, grind =] lemma mem_annIdeal_iff {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ) (c : Λ) :
    c ∈ annIdeal U ↔ ∀ u : U, c • u = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ c

/-- Quotient ring `Λ / ann_Λ(U)`. -/
def AnnQuot {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ) : Type u :=
  (annIdeal U).ringCon.Quotient

noncomputable instance instRingAnnQuot {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ) :
    Ring (AnnQuot U) :=
  inferInstanceAs (Ring (annIdeal U).ringCon.Quotient)

/-- Canonical quotient ring homomorphism `Λ →+* AnnQuot U`. -/
noncomputable def annQuotHom {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ) :
    Λ →+* AnnQuot U :=
  (annIdeal U).ringCon.mk'

lemma annQuotHom_surjective {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ) :
    Function.Surjective (annQuotHom U) :=
  (annIdeal U).ringCon.mk'_surjective

@[simp, grind =] lemma annQuotHom_eq_zero_iff {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ) (c : Λ) :
    annQuotHom U c = 0 ↔ c ∈ annIdeal U := by
  refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
  · have hrel : (annIdeal U).ringCon c 0 := Quotient.exact' h
    have hsub : c - 0 ∈ annIdeal U := (TwoSidedIdeal.rel_iff (annIdeal U) c 0).mp hrel
    rwa [sub_zero] at hsub
  · refine Quotient.sound' ?_
    change (annIdeal U).ringCon c 0
    rw [TwoSidedIdeal.rel_iff (annIdeal U) c 0, sub_zero]
    exact hc

noncomputable instance instAlgebraAnnQuot {k : Type u} [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] (U : ModuleCat.{u} Λ) : Algebra k (AnnQuot U) :=
  RingHom.toAlgebra' ((annQuotHom U).comp (algebraMap k Λ)) fun c x ↦ by
    obtain ⟨a, rfl⟩ := annQuotHom_surjective U x
    change annQuotHom U (algebraMap k Λ c * a) = annQuotHom U (a * algebraMap k Λ c)
    rw [Algebra.commutes]

lemma finiteDimensional_annQuot {k : Type u} [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] [FiniteDimensional k Λ] (U : ModuleCat.{u} Λ) :
    FiniteDimensional k (AnnQuot U) := by
  let qLin : Λ →ₗ[k] AnnQuot U :=
    { toFun := annQuotHom U, map_add' := (annQuotHom U).map_add,
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul]; rfl }
  exact FiniteDimensional.of_surjective qLin (annQuotHom_surjective U)

/-- Wrapper restricting an `AnnQuot U`-module to a `Λ`-module via `annQuotHom U`. -/
@[ext] structure RestrictQuot {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ)
    (E : ModuleCat.{u} (AnnQuot U)) where
  /-- The underlying element of `E`. -/
  val : E

instance instAddCommGroupRestrictQuot {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ)
    (E : ModuleCat.{u} (AnnQuot U)) : AddCommGroup (RestrictQuot U E) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg RestrictQuot.mk (add_assoc _ _ _)
  zero_add _ := congrArg RestrictQuot.mk (zero_add _)
  add_zero _ := congrArg RestrictQuot.mk (add_zero _)
  nsmul_zero _ := congrArg RestrictQuot.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg RestrictQuot.mk (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg RestrictQuot.mk (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg RestrictQuot.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg RestrictQuot.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg RestrictQuot.mk (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg RestrictQuot.mk (neg_add_cancel _)
  add_comm _ _ := congrArg RestrictQuot.mk (add_comm _ _)

noncomputable instance instModuleRestrictQuot {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ)
    (E : ModuleCat.{u} (AnnQuot U)) : Module Λ (RestrictQuot U E) where
  smul c x := ⟨annQuotHom U c • x.val⟩
  one_smul x := congrArg RestrictQuot.mk (by rw [map_one, one_smul])
  mul_smul c d x := congrArg RestrictQuot.mk (by
    change annQuotHom U (c * d) • x.val = annQuotHom U c • (annQuotHom U d • x.val)
    rw [map_mul, mul_smul])
  smul_zero c := congrArg RestrictQuot.mk (smul_zero _)
  smul_add c x y := congrArg RestrictQuot.mk (smul_add _ _ _)
  add_smul c d x := congrArg RestrictQuot.mk (by
    change annQuotHom U (c + d) • x.val = annQuotHom U c • x.val + annQuotHom U d • x.val
    rw [map_add, add_smul])
  zero_smul x := congrArg RestrictQuot.mk (by rw [map_zero, zero_smul])

/-- Restricts an `AnnQuot U`-module to `ModuleCat Λ` along `annQuotHom U`. -/
noncomputable def restrictQuotObj {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ)
    (E : ModuleCat.{u} (AnnQuot U)) : ModuleCat.{u} Λ :=
  ModuleCat.of Λ (RestrictQuot U E)

/-- The `Λ`-submodule `ann_Λ(U) · X ≤ X`. -/
def quotByAnn {Λ : Type u} [Ring Λ] (U X : ModuleCat.{u} Λ) : Submodule Λ X :=
  Submodule.span Λ { x : X | ∃ c ∈ annIdeal U, ∃ y : X, c • y = x }

noncomputable instance instModuleAnnQuotQuot {Λ : Type u} [Ring Λ]
    (U X : ModuleCat.{u} Λ) : Module (AnnQuot U) (X ⧸ quotByAnn U X) :=
  let K := quotByAnn U X
  { smul := fun a z ↦ Quotient.liftOn₂' a z (fun c x ↦ Submodule.Quotient.mk (c • x))
      fun c₁ x₁ c₂ x₂ hc hx ↦ by
        apply (Submodule.Quotient.eq K).mpr
        have hsub : c₁ - c₂ ∈ annIdeal U :=
          (TwoSidedIdeal.rel_iff (annIdeal U) c₁ c₂).mp hc
        have hx' : x₁ - x₂ ∈ K := (Submodule.quotientRel_def (p := K)).mp hx
        have h1 : (c₁ - c₂) • x₁ ∈ K :=
          Submodule.subset_span (R := Λ) (s := { x : X | ∃ c ∈ annIdeal U, ∃ y : X, c • y = x })
            ⟨c₁ - c₂, hsub, x₁, rfl⟩
        have h2 : c₂ • (x₁ - x₂) ∈ K := K.smul_mem c₂ hx'
        have heq : c₁ • x₁ - c₂ • x₂ = (c₁ - c₂) • x₁ + c₂ • (x₁ - x₂) := by
          rw [sub_smul, smul_sub]; abel
        rw [heq]; exact K.add_mem h1 h2
    one_smul := fun z ↦ Submodule.Quotient.induction_on (p := K) z fun x ↦ by
      change Submodule.Quotient.mk ((1 : Λ) • x) = Submodule.Quotient.mk x; rw [one_smul]
    mul_smul := fun a b z ↦ Quotient.inductionOn₂ a b fun c d ↦
      Submodule.Quotient.induction_on (p := K) z fun x ↦ by
        change Submodule.Quotient.mk ((c * d) • x) = Submodule.Quotient.mk (c • (d • x))
        rw [mul_smul]
    smul_zero := fun a ↦ Quotient.inductionOn a fun c ↦ by
      change Submodule.Quotient.mk (c • (0 : X)) = 0; rw [smul_zero, Submodule.Quotient.mk_zero]
    smul_add := fun a z₁ z₂ ↦ Quotient.inductionOn a fun c ↦
      Submodule.Quotient.induction_on (p := K) z₁ fun x₁ ↦
        Submodule.Quotient.induction_on (p := K) z₂ fun x₂ ↦ by
          change Submodule.Quotient.mk (c • (x₁ + x₂)) =
            Submodule.Quotient.mk (c • x₁) + Submodule.Quotient.mk (c • x₂)
          rw [smul_add, Submodule.Quotient.mk_add]
    add_smul := fun a b z ↦ Quotient.inductionOn₂ a b fun c d ↦
      Submodule.Quotient.induction_on (p := K) z fun x ↦ by
        change Submodule.Quotient.mk ((c + d) • x) =
          Submodule.Quotient.mk (c • x) + Submodule.Quotient.mk (d • x)
        rw [add_smul, Submodule.Quotient.mk_add]
    zero_smul := fun z ↦ Submodule.Quotient.induction_on (p := K) z fun x ↦ by
      change Submodule.Quotient.mk ((0 : Λ) • x) = 0; rw [zero_smul, Submodule.Quotient.mk_zero] }

/-- The quotient `AnnQuot U`-module `X / ann_Λ(U) X`. -/
noncomputable abbrev annQuotMod {Λ : Type u} [Ring Λ]
    (U X : ModuleCat.{u} Λ) : ModuleCat.{u} (AnnQuot U) :=
  ModuleCat.of (AnnQuot U) (X ⧸ quotByAnn U X)

/-- Wrapper viewing a `Λ`-module `Y` annihilated by `annIdeal U` as an `AnnQuot U`-module. -/
@[ext] structure AnnMod {Λ : Type u} [Ring Λ] (U Y : ModuleCat.{u} Λ) where
  /-- The underlying element of `Y`. -/
  val : Y

instance instAddCommGroupAnnMod {Λ : Type u} [Ring Λ] (U Y : ModuleCat.{u} Λ) :
    AddCommGroup (AnnMod U Y) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := congrArg AnnMod.mk (add_assoc _ _ _)
  zero_add _ := congrArg AnnMod.mk (zero_add _)
  add_zero _ := congrArg AnnMod.mk (add_zero _)
  nsmul_zero _ := congrArg AnnMod.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg AnnMod.mk (succ_nsmul _ _)
  sub_eq_add_neg _ _ := congrArg AnnMod.mk (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg AnnMod.mk (zero_zsmul _)
  zsmul_succ' _ _ := congrArg AnnMod.mk (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg AnnMod.mk (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := congrArg AnnMod.mk (neg_add_cancel _)
  add_comm _ _ := congrArg AnnMod.mk (add_comm _ _)

/-- `AnnQuot U`-module structure on `AnnMod U Y` when `annIdeal U` annihilates `Y`. -/
@[instance_reducible]
noncomputable def instModuleAnnMod {Λ : Type u} [Ring Λ] (U Y : ModuleCat.{u} Λ)
    (hY : ∀ c ∈ annIdeal U, ∀ y : Y, c • y = 0) : Module (AnnQuot U) (AnnMod U Y) where
  smul a y := Quotient.liftOn' a (fun c ↦ (⟨c • y.val⟩ : AnnMod U Y)) fun c₁ c₂ hrel ↦ by
    apply AnnMod.ext
    have hsub : c₁ - c₂ ∈ annIdeal U :=
      (TwoSidedIdeal.rel_iff (annIdeal U) c₁ c₂).mp hrel
    have h0 : (c₁ - c₂) • y.val = 0 := hY (c₁ - c₂) hsub y.val
    rwa [sub_smul, sub_eq_zero] at h0
  one_smul y := AnnMod.ext (one_smul Λ y.val)
  mul_smul a b y := Quotient.inductionOn₂ a b fun c d ↦ AnnMod.ext (mul_smul c d y.val)
  smul_zero a := Quotient.inductionOn a fun c ↦ AnnMod.ext (smul_zero c)
  smul_add a y₁ y₂ := Quotient.inductionOn a fun c ↦
    AnnMod.ext (smul_add c y₁.val y₂.val)
  add_smul a b y := Quotient.inductionOn₂ a b fun c d ↦
    AnnMod.ext (add_smul c d y.val)
  zero_smul y := AnnMod.ext (zero_smul Λ y.val)

/-- Views `Y` as an object of `ModuleCat (AnnQuot U)` when `annIdeal U` annihilates `Y`. -/
noncomputable def annModOf {Λ : Type u} [Ring Λ] (U Y : ModuleCat.{u} Λ)
    (hY : ∀ c ∈ annIdeal U, ∀ y : Y, c • y = 0) : ModuleCat.{u} (AnnQuot U) :=
  @ModuleCat.of (AnnQuot U) _ (AnnMod U Y) _ (instModuleAnnMod U Y hY)

lemma finiteDimensional_annModOf {k : Type u} [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] (U Y : ModuleCat.{u} Λ) [FiniteDimensional k Y]
    (hY : ∀ c ∈ annIdeal U, ∀ y : Y, c • y = 0) :
    FiniteDimensional k (annModOf U Y hY) := by
  let _ := instModuleAnnMod U Y hY
  let e : (Y : Type u) ≃ₗ[k] (annModOf U Y hY : Type u) :=
    { toFun := AnnMod.mk, invFun := AnnMod.val,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun c y ↦ AnnMod.ext (algebraMap_smul Λ c y).symm }
  exact LinearEquiv.finiteDimensional e

/-- Induced morphism in `ModuleCat (AnnQuot U)` between modules annihilated by `annIdeal U`. -/
noncomputable def annHomOf {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ)
    {Y Z : ModuleCat.{u} Λ} (hY : ∀ c ∈ annIdeal U, ∀ y : Y, c • y = 0)
    (hZ : ∀ c ∈ annIdeal U, ∀ z : Z, c • z = 0) (g : Y ⟶ Z) :
    annModOf U Y hY ⟶ annModOf U Z hZ :=
  let := instModuleAnnMod U Y hY
  let := instModuleAnnMod U Z hZ
  ModuleCat.ofHom
    { toFun := fun y ↦ ⟨g.hom y.val⟩,
      map_add' := fun y₁ y₂ ↦ AnnMod.ext (g.hom.map_add y₁.val y₂.val),
      map_smul' := fun a y ↦ Quotient.inductionOn a fun c ↦
        AnnMod.ext (g.hom.map_smul c y.val) }

lemma annHomOf_apply {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ)
    {Y Z : ModuleCat.{u} Λ} (hY : ∀ c ∈ annIdeal U, ∀ y : Y, c • y = 0)
    (hZ : ∀ c ∈ annIdeal U, ∀ z : Z, c • z = 0) (g : Y ⟶ Z) (y : annModOf U Y hY) :
    (annHomOf U hY hZ g).hom y = ⟨g.hom y.val⟩ := rfl

/-- Left `AnnQuot U`-module structure on `Hom_k(AnnQuot U, k)` via right multiplication. -/
@[instance_reducible]
noncomputable def instModuleDualAnnQuot {k : Type u} [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] (U : ModuleCat.{u} Λ) : Module (AnnQuot U) (AnnQuot U →ₗ[k] k) where
  smul a φ :=
    { toFun := fun x ↦ φ (x * a), map_add' := fun _ _ ↦ by rw [add_mul, map_add],
      map_smul' := fun c x ↦ by
        change φ ((algebraMap k (AnnQuot U) c * x) * a) = c • φ (x * a)
        rw [mul_assoc, ← Algebra.smul_def, map_smul] }
  one_smul φ := LinearMap.ext fun x ↦ by change φ (x * 1) = φ x; rw [mul_one]
  mul_smul a b φ := LinearMap.ext fun x ↦ by
    change φ (x * (a * b)) = φ ((x * a) * b); rw [mul_assoc]
  smul_zero _ := LinearMap.ext fun _ ↦ rfl
  smul_add _ _ _ := LinearMap.ext fun _ ↦ rfl
  add_smul a b φ := LinearMap.ext fun x ↦ by
    change φ (x * (a + b)) = φ (x * a) + φ (x * b); rw [mul_add, map_add]
  zero_smul φ := LinearMap.ext fun x ↦ by
    change φ (x * 0) = 0; rw [mul_zero, map_zero]

/-- The `k`-dual `Hom_k(AnnQuot U, k)` as an injective cogenerator in `ModuleCat (AnnQuot U)`. -/
noncomputable def dualAnnQuotMod {k : Type u} [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] (U : ModuleCat.{u} Λ) : ModuleCat.{u} (AnnQuot U) :=
  @ModuleCat.of (AnnQuot U) _ (AnnQuot U →ₗ[k] k) _ (instModuleDualAnnQuot U)

lemma finiteDimensional_annQuotMod {k : Type u} [Field k] {Λ : Type u} [Ring Λ]
    [Algebra k Λ] (U X : ModuleCat.{u} Λ) [FiniteDimensional k X] :
    FiniteDimensional k (annQuotMod U X) := by
  let πk : (X : Type u) →ₗ[k] (annQuotMod U X : Type u) :=
    { toFun := Submodule.Quotient.mk,
      map_add' := fun _ _ ↦ Submodule.Quotient.mk_add (quotByAnn U X),
      map_smul' := fun c x ↦ by
        change Submodule.Quotient.mk (c • x) =
          Submodule.Quotient.mk ((algebraMap k Λ c) • x)
        rw [algebraMap_smul] }
  exact FiniteDimensional.of_surjective πk fun z ↦
    Submodule.Quotient.mk_surjective (quotByAnn U X) z

/-- If `X` is projective in `ModuleCat Λ`, then `X / ann_Λ(U) X` is projective in
`ModuleCat (AnnQuot U)`. -/
lemma projective_annQuotMod {Λ : Type u} [Ring Λ]
    (U X : ModuleCat.{u} Λ) [Projective X] :
    Projective (annQuotMod U X) := by
  refine ⟨fun {E Z} u e _ ↦ ?_⟩
  let qΛ := annQuotHom U
  let πX : (X : Type u) →ₗ[Λ] (restrictQuotObj U Z : Type u) :=
    { toFun := fun x ↦ ⟨u.hom (Submodule.Quotient.mk x)⟩,
      map_add' := fun x y ↦ congrArg RestrictQuot.mk <| by
        rw [Submodule.Quotient.mk_add (quotByAnn U X)]; exact u.hom.map_add _ _,
      map_smul' := fun c x ↦ congrArg RestrictQuot.mk <| by
        change u.hom (qΛ c • Submodule.Quotient.mk x) = qΛ c • u.hom (Submodule.Quotient.mk x)
        exact u.hom.map_smul (qΛ c) _ }
  let e_Λ : restrictQuotObj U E ⟶ restrictQuotObj U Z := ModuleCat.ofHom
    { toFun := fun x ↦ ⟨e.hom x.val⟩,
      map_add' := fun x y ↦ congrArg RestrictQuot.mk (e.hom.map_add x.val y.val),
      map_smul' := fun c x ↦ congrArg RestrictQuot.mk (e.hom.map_smul (qΛ c) x.val) }
  have : Epi e_Λ := (ModuleCat.epi_iff_surjective e_Λ).mpr fun ⟨z⟩ ↦ by
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective e).mp inferInstance z
    exact ⟨⟨y⟩, rfl⟩
  let v : X ⟶ restrictQuotObj U E := Projective.factorThru (ModuleCat.ofHom πX) e_Λ
  have hv_ker : quotByAnn U X ≤ LinearMap.ker v.hom := Submodule.span_le.mpr <| by
    rintro _ ⟨c, hc, y, rfl⟩
    refine LinearMap.mem_ker.mpr ?_
    rw [v.hom.map_smul]
    apply RestrictQuot.ext
    change qΛ c • (v.hom y).val = 0
    rw [(annQuotHom_eq_zero_iff U c).mpr hc, zero_smul]
  let qLift : (X ⧸ quotByAnn U X) →ₗ[Λ] RestrictQuot U E :=
    Submodule.liftQ (quotByAnn U X) v.hom hv_ker
  let vbar : annQuotMod U X ⟶ E := ModuleCat.ofHom
    { toFun := fun z ↦ (qLift z).val,
      map_add' := fun z₁ z₂ ↦ congrArg RestrictQuot.val (qLift.map_add z₁ z₂),
      map_smul' := fun a z ↦ Quotient.inductionOn a fun c ↦
        Submodule.Quotient.induction_on (p := quotByAnn U X) z fun x ↦ by
          change (v.hom (c • x)).val = qΛ c • (v.hom x).val
          rw [v.hom.map_smul]; rfl }
  refine ⟨vbar, ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_⟩
  refine Submodule.Quotient.induction_on (p := quotByAnn U X) z fun x ↦ ?_
  exact congrArg RestrictQuot.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (Projective.factorThru_comp (ModuleCat.ofHom πX) e_Λ)) x)

/-- Pairwise non-isomorphic indecomposable projectives `P₀ a` with `Hom_Λ(P₀ a, U) ≠ 0` remain
indecomposable and pairwise non-isomorphic after reducing modulo `ann_Λ(U)`. -/
lemma indecomposable_annQuotMod_family {k : Type u} [Field k]
    {Λ : Type u} [Ring Λ] [Algebra k Λ]
    (U : ModuleCat.{u} Λ) {r : ℕ} (P₀ : Fin r → ModuleCat.{u} Λ)
    (hP₀fin : ∀ a, FiniteDimensional k (P₀ a)) (hP₀proj : ∀ a, Projective (P₀ a))
    (hP₀ind : ∀ a, Indecomposable (P₀ a))
    (hP₀neq : ∀ a b, a ≠ b → ¬ Nonempty (P₀ a ≅ P₀ b))
    (hP₀_homU : ∀ a, ¬ Subsingleton (P₀ a ⟶ U)) :
    (∀ a, Indecomposable (annQuotMod U (P₀ a))) ∧
      (∀ a b, a ≠ b → ¬ Nonempty (annQuotMod U (P₀ a) ≅ annQuotMod U (P₀ b))) := by
  let Λbar := AnnQuot U
  let qΛ := annQuotHom U
  let Pbar : Fin r → ModuleCat.{u} Λbar := fun a ↦ annQuotMod U (P₀ a)
  have hPbar_nz : ∀ a, ¬ IsZero (Pbar a) := fun a hz ↦ by
    have hsub : Subsingleton (Pbar a) := ModuleCat.isZero_iff_subsingleton.mp hz
    have htop : quotByAnn U (P₀ a) = ⊤ := eq_top_iff.mpr fun x _ ↦
      (Submodule.Quotient.mk_eq_zero (quotByAnn U (P₀ a))).mp (hsub.elim _ 0)
    refine hP₀_homU a ⟨fun φ₁ φ₂ ↦ ?_⟩
    suffices h0 : ∀ φ : P₀ a ⟶ U, φ = 0 by rw [h0 φ₁, h0 φ₂]
    intro φ
    have hker : quotByAnn U (P₀ a) ≤ LinearMap.ker φ.hom := Submodule.span_le.mpr <| by
      rintro _ ⟨c, hc, y, rfl⟩
      refine LinearMap.mem_ker.mpr ?_
      rw [φ.hom.map_smul]
      exact (mem_annIdeal_iff U c).mp hc _
    apply ModuleCat.hom_ext; ext x
    exact hker (htop ▸ Submodule.mem_top)
  refine ⟨fun a ↦ ?_, fun a b hab ⟨e⟩ ↦ ?_⟩
  · have := hP₀fin a; have := hP₀proj a
    have hP₀_fl : IsFiniteLength Λ (P₀ a) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr
        ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩
    have hP₀_ind_mod : TauCeti.IsIndecomposableModule Λ (P₀ a) :=
      (TauCeti.indecomposable_iff_isIndecomposableModule (P₀ a)).mp (hP₀ind a)
    have hlocE : IsLocalRing (Module.End Λ (P₀ a)) :=
      TauCeti.isLocalRing_end_of_isIndecomposable hP₀_fl hP₀_ind_mod
    let Φ : Module.End Λ (P₀ a) →+* Module.End Λbar (Pbar a) :=
      { toFun := fun g ↦
          { toFun := Submodule.mapQ (quotByAnn U (P₀ a)) (quotByAnn U (P₀ a)) g
              ((Submodule.span_le (R := Λ)).mpr fun _ hx ↦ by
                rcases hx with ⟨c, hc, y, rfl⟩
                exact Submodule.subset_span ⟨c, hc, g y, (g.map_smul c y).symm⟩)
            map_add' := fun z₁ z₂ ↦ map_add _ z₁ z₂
            map_smul' := fun b z ↦ Quotient.inductionOn b fun c ↦
              Submodule.Quotient.induction_on (p := quotByAnn U (P₀ a)) z fun x ↦ by
                change Submodule.Quotient.mk (g (c • x)) = Submodule.Quotient.mk (c • g x)
                rw [g.map_smul] }
        map_one' := LinearMap.ext fun z ↦
          Submodule.Quotient.induction_on (p := quotByAnn U (P₀ a)) z fun _ ↦ rfl
        map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun z ↦
          Submodule.Quotient.induction_on (p := quotByAnn U (P₀ a)) z fun _ ↦ rfl
        map_zero' := LinearMap.ext fun z ↦
          Submodule.Quotient.induction_on (p := quotByAnn U (P₀ a)) z fun _ ↦
            Submodule.Quotient.mk_zero _
        map_add' := fun _ _ ↦ LinearMap.ext fun z ↦
          Submodule.Quotient.induction_on (p := quotByAnn U (P₀ a)) z fun _ ↦ rfl }
    have hΦ_surj : Function.Surjective Φ := fun u ↦ by
      let π_Λ : P₀ a ⟶ restrictQuotObj U (Pbar a) := ModuleCat.ofHom
        { toFun := fun x ↦ ⟨Submodule.Quotient.mk x⟩,
          map_add' := fun _ _ ↦ congrArg RestrictQuot.mk (Submodule.Quotient.mk_add _),
          map_smul' := fun _ _ ↦ rfl }
      have : Epi π_Λ := (ModuleCat.epi_iff_surjective π_Λ).mpr fun ⟨z⟩ ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (quotByAnn U (P₀ a)) z
        exact ⟨x, rfl⟩
      let uπ : P₀ a ⟶ restrictQuotObj U (Pbar a) := ModuleCat.ofHom
        { toFun := fun x ↦ ⟨u (Submodule.Quotient.mk x)⟩,
          map_add' := fun x y ↦ congrArg RestrictQuot.mk <| by
            rw [Submodule.Quotient.mk_add (quotByAnn U (P₀ a))]; exact u.map_add _ _,
          map_smul' := fun c x ↦ congrArg RestrictQuot.mk <| by
            change u (qΛ c • Submodule.Quotient.mk x) = qΛ c • u (Submodule.Quotient.mk x)
            exact u.map_smul (qΛ c) _ }
      let g : P₀ a ⟶ P₀ a := Projective.factorThru uπ π_Λ
      refine ⟨g.hom, LinearMap.ext fun z ↦ ?_⟩
      refine Submodule.Quotient.induction_on (p := quotByAnn U (P₀ a)) z fun x ↦ ?_
      exact congrArg RestrictQuot.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (Projective.factorThru_comp uπ π_Λ)) x)
    have hnt : Nontrivial (Module.End Λbar (Pbar a)) := by
      refine ⟨⟨1, 0, fun h10 ↦ hPbar_nz a ?_⟩⟩
      rw [IsZero.iff_id_eq_zero]
      apply ModuleCat.hom_ext; exact h10
    have : IsLocalRing (Module.End Λbar (Pbar a)) := IsLocalRing.of_surjective' Φ hΦ_surj
    refine ⟨hPbar_nz a, fun X Y e ↦ ?_⟩
    let idemp : Module.End Λbar (Pbar a) := (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv).hom
    have hidemp : idemp * idemp = idemp := by
      ext z; change (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv ≫
        e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv).hom z = _
      simp; rfl
    rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing (a := idemp) hidemp with h0 | h1
    · left; rw [IsZero.iff_id_eq_zero]
      have hfst : (biprod.fst : X ⊞ Y ⟶ X) ≫ (biprod.inl : X ⟶ X ⊞ Y) = 0 := by
        have h' : e.inv ≫ (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv) ≫ e.hom = 0 := by
          have : e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv = 0 := ModuleCat.hom_ext h0
          rw [this]; simp
        simpa [Category.assoc] using h'
      have hid : (𝟙 X : X ⟶ X) = 0 := by
        simpa [Category.assoc] using
          congrArg (fun x ↦ (biprod.inl : X ⟶ X ⊞ Y) ≫ x ≫ (biprod.fst : X ⊞ Y ⟶ X)) hfst
      exact hid
    · right; rw [IsZero.iff_id_eq_zero]
      have hsnd : (biprod.snd : X ⊞ Y ⟶ Y) ≫ (biprod.inr : Y ⟶ X ⊞ Y) = 0 := by
        have hid1 : e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv = 𝟙 _ := ModuleCat.hom_ext h1
        have hfst : (biprod.fst : X ⊞ Y ⟶ X) ≫ (biprod.inl : X ⟶ X ⊞ Y) = 𝟙 (X ⊞ Y) := by
          simpa [Category.assoc] using congrArg (fun φ ↦ e.inv ≫ φ ≫ e.hom) hid1
        have htot : (biprod.fst : X ⊞ Y ⟶ X) ≫ (biprod.inl : X ⟶ X ⊞ Y) +
            (biprod.snd : X ⊞ Y ⟶ Y) ≫ (biprod.inr : Y ⟶ X ⊞ Y) = 𝟙 (X ⊞ Y) := biprod.total
        rw [hfst] at htot; exact add_eq_left.mp htot
      have hid : (𝟙 Y : Y ⟶ Y) = 0 := by
        simpa [Category.assoc] using
          congrArg (fun x ↦ (biprod.inr : Y ⟶ X ⊞ Y) ≫ x ≫ (biprod.snd : X ⊞ Y ⟶ Y)) hsnd
      exact hid
  · have := hP₀fin a; have := hP₀fin b; have := hP₀proj a; have := hP₀proj b
    let liftMap : ∀ (x y : Fin r) (φ : Pbar x ⟶ Pbar y), P₀ x →ₗ[Λ] P₀ y := fun x y φ ↦ by
      let π_y : P₀ y ⟶ restrictQuotObj U (Pbar y) := ModuleCat.ofHom
        { toFun := fun z ↦ ⟨Submodule.Quotient.mk z⟩,
          map_add' := fun _ _ ↦ congrArg RestrictQuot.mk (Submodule.Quotient.mk_add _),
          map_smul' := fun _ _ ↦ rfl }
      have : Epi π_y := (ModuleCat.epi_iff_surjective π_y).mpr fun ⟨z⟩ ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (quotByAnn U (P₀ y)) z
        exact ⟨w, rfl⟩
      let φπ : P₀ x ⟶ restrictQuotObj U (Pbar y) := ModuleCat.ofHom
        { toFun := fun z ↦ ⟨φ.hom (Submodule.Quotient.mk z)⟩,
          map_add' := fun z₁ z₂ ↦ congrArg RestrictQuot.mk <| by
            rw [Submodule.Quotient.mk_add (quotByAnn U (P₀ x))]; exact φ.hom.map_add _ _,
          map_smul' := fun c z ↦ congrArg RestrictQuot.mk <| by
            change φ.hom (qΛ c • Submodule.Quotient.mk z) = qΛ c • φ.hom (Submodule.Quotient.mk z)
            exact φ.hom.map_smul (qΛ c) _ }
      exact (Projective.factorThru φπ π_y).hom
    have hlift_spec : ∀ (x y : Fin r) (φ : Pbar x ⟶ Pbar y) (z : P₀ x),
        Submodule.Quotient.mk (liftMap x y φ z) = φ.hom (Submodule.Quotient.mk z) :=
      fun x y φ z ↦ by
      let π_y : P₀ y ⟶ restrictQuotObj U (Pbar y) := ModuleCat.ofHom
        { toFun := fun z ↦ ⟨Submodule.Quotient.mk z⟩,
          map_add' := fun _ _ ↦ congrArg RestrictQuot.mk (Submodule.Quotient.mk_add _),
          map_smul' := fun _ _ ↦ rfl }
      have : Epi π_y := (ModuleCat.epi_iff_surjective π_y).mpr fun ⟨z⟩ ↦ by
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (quotByAnn U (P₀ y)) z
        exact ⟨w, rfl⟩
      let φπ : P₀ x ⟶ restrictQuotObj U (Pbar y) := ModuleCat.ofHom
        { toFun := fun z ↦ ⟨φ.hom (Submodule.Quotient.mk z)⟩,
          map_add' := fun z₁ z₂ ↦ congrArg RestrictQuot.mk <| by
            rw [Submodule.Quotient.mk_add (quotByAnn U (P₀ x))]; exact φ.hom.map_add _ _,
          map_smul' := fun c z ↦ congrArg RestrictQuot.mk <| by
            change φ.hom (qΛ c • Submodule.Quotient.mk z) = qΛ c • φ.hom (Submodule.Quotient.mk z)
            exact φ.hom.map_smul (qΛ c) _ }
      exact congrArg RestrictQuot.val (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (Projective.factorThru_comp φπ π_y)) z)
    let u := liftMap a b e.hom
    let v := liftMap b a e.inv
    let g : Module.End Λ (P₀ a) := v.comp u
    have hg_proj : ∀ z : P₀ a, Submodule.Quotient.mk (g z) =
        (Submodule.Quotient.mk z : Pbar a) := fun z ↦ by
      dsimp only [g, LinearMap.comp_apply]
      rw [hlift_spec b a e.inv, hlift_spec a b e.hom]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) _
    have hg_not_unit : ¬ IsUnit g := fun hunit ↦ by
      obtain ⟨ginv, hginv⟩ := hunit
      let rRet : Retract (P₀ a) (P₀ b) :=
        { i := ModuleCat.ofHom u,
          r := ModuleCat.ofHom ((ginv⁻¹ : (Module.End Λ (P₀ a))ˣ).val.comp v),
          retract := by
            apply ModuleCat.hom_ext; ext z
            change ((ginv⁻¹ : (Module.End Λ (P₀ a))ˣ).val * g) z = z
            rw [← hginv, Units.inv_mul]; rfl }
      have hPb_ind_mod : TauCeti.IsIndecomposableModule Λ (P₀ b) :=
        (TauCeti.indecomposable_iff_isIndecomposableModule (P₀ b)).mp (hP₀ind b)
      have hidemp : IsIdempotentElem (rRet.r ≫ rRet.i).hom := by
        ext z
        change (rRet.r ≫ rRet.i ≫ rRet.r ≫ rRet.i).hom z = (rRet.r ≫ rRet.i).hom z
        rw [rRet.retract_assoc]
      rcases (TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem.mp
        hPb_ind_mod).2 _ hidemp with h0 | h1
      · apply (hP₀ind a).1
        rw [IsZero.iff_id_eq_zero]
        have hri : rRet.r ≫ rRet.i = 0 := ModuleCat.hom_ext h0
        have h' : (rRet.i ≫ rRet.r) ≫ rRet.i ≫ rRet.r = 0 := by
          rw [Category.assoc, ← Category.assoc rRet.r, hri, zero_comp, comp_zero]
        simpa [rRet.retract] using h'
      · exact hP₀neq a b hab ⟨{
          hom := rRet.i, inv := rRet.r,
          hom_inv_id := rRet.retract, inv_hom_id := ModuleCat.hom_ext h1 }⟩
    have hP₀_ind_mod : TauCeti.IsIndecomposableModule Λ (P₀ a) :=
      (TauCeti.indecomposable_iff_isIndecomposableModule (P₀ a)).mp (hP₀ind a)
    let im : ℕ → Submodule k (P₀ a) := fun n ↦ LinearMap.range ((g ^ n).restrictScalars k)
    have hanti : Antitone im := antitone_nat_of_succ_le fun n _ ⟨x, hx⟩ ↦
      ⟨g x, by
        change (g ^ n) (g x) = _
        rw [← mul_apply_eq_comp, ← pow_succ]
        exact hx⟩
    let rk : ℕ → ℕ := fun n ↦ Module.finrank k (im n)
    have hrk_anti : Antitone rk := fun i j hij ↦ Submodule.finrank_mono (hanti hij)
    have hex_eq : ∃ N, rk (N + 1) = rk N := by
      by_contra hall; push Not at hall
      have hstrict : ∀ n, rk n + n ≤ rk 0 := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          have hlt : rk (n + 1) < rk n :=
            Nat.lt_of_le_of_ne (hrk_anti (Nat.le_succ n)) (hall n)
          omega
      have := hstrict (rk 0 + 1); omega
    obtain ⟨N, hN⟩ := hex_eq
    have him_eq : im (N + 1) = im N := Submodule.eq_of_le_of_finrank_eq (hanti (Nat.le_succ N)) hN
    let φ : im N →ₗ[k] im N :=
      { toFun := fun y ↦ ⟨g y.val, by
          obtain ⟨x, hx⟩ := y.property
          have hx' : (g ^ N) x = y.val := hx
          refine ⟨g x, ?_⟩
          change (g ^ N) (g x) = g y.val
          rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hx']⟩
        map_add' := fun y₁ y₂ ↦ Subtype.ext (g.map_add y₁.val y₂.val)
        map_smul' := fun c y ↦ Subtype.ext ((g.restrictScalars k).map_smul c y.val) }
    have hφ_surj : Function.Surjective φ := fun y ↦ by
      have hy1 : y.val ∈ im (N + 1) := him_eq.symm ▸ y.property
      obtain ⟨x, hx⟩ := hy1
      have hx' : (g ^ (N + 1)) x = y.val := hx
      refine ⟨⟨(g ^ N) x, ⟨x, rfl⟩⟩, Subtype.ext ?_⟩
      change g ((g ^ N) x) = y.val
      rw [← mul_apply_eq_comp, ← pow_succ', hx']
    have hφ_inj : Function.Injective φ := LinearMap.injective_iff_surjective.mpr hφ_surj
    have hφ_pow_surj : ∀ m : ℕ, Function.Surjective (φ ^ m) := fun m ↦ by
      induction m with
      | zero => exact Function.surjective_id
      | succ m ih => rw [pow_succ]; exact ih.comp hφ_surj
    have hφ_pow_inj : ∀ m : ℕ, Function.Injective (φ ^ m) := fun m ↦ by
      induction m with
      | zero => exact Function.injective_id
      | succ m ih => rw [pow_succ]; exact ih.comp hφ_inj
    have hφ_pow_val : ∀ (m : ℕ) (y : im N), ((φ ^ m) y).val = (g ^ m) y.val := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro y
        rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp]
        exact ih (φ y)
    have hex_proj : ∀ x : P₀ a, ∃ y : im N, (g ^ N) y.val = (g ^ N) x := fun x ↦ by
      obtain ⟨y, hy⟩ := hφ_pow_surj N ⟨(g ^ N) x, ⟨x, rfl⟩⟩
      exact ⟨y, (hφ_pow_val N y).symm.trans (congrArg Subtype.val hy)⟩
    choose yProj hyProj using hex_proj
    have hyProj_uniq : ∀ (x : P₀ a) (y : im N), (g ^ N) y.val = (g ^ N) x → y = yProj x :=
      fun x y hy ↦ hφ_pow_inj N <| Subtype.ext <|
        (hφ_pow_val N y).trans (hy.trans ((hyProj x).symm.trans (hφ_pow_val N (yProj x)).symm))
    let eProj : Module.End Λ (P₀ a) :=
      { toFun := fun x ↦ (yProj x).val
        map_add' := fun x₁ x₂ ↦ by
          have h1 : yProj x₁ + yProj x₂ = yProj (x₁ + x₂) :=
            hyProj_uniq (x₁ + x₂) (yProj x₁ + yProj x₂) <| by
              change (g ^ N) ((yProj x₁).val + (yProj x₂).val) = (g ^ N) (x₁ + x₂)
              rw [map_add, map_add, hyProj x₁, hyProj x₂]
          exact (congrArg Subtype.val h1).symm
        map_smul' := fun c x ↦ by
          let cy : im N := ⟨c • (yProj x).val, by
            obtain ⟨z, hz⟩ := (yProj x).property
            have hz' : (g ^ N) z = (yProj x).val := hz
            exact ⟨c • z, by
              change (g ^ N) (c • z) = c • (yProj x).val
              rw [(g ^ N).map_smul, hz']⟩⟩
          have h1 : cy = yProj (c • x) :=
            hyProj_uniq (c • x) cy <| by
              change (g ^ N) (c • (yProj x).val) = (g ^ N) (c • x)
              rw [(g ^ N).map_smul, (g ^ N).map_smul, hyProj x]
          exact (congrArg Subtype.val h1).symm }
    have heProj_idemp : IsIdempotentElem eProj := by
      ext x; dsimp [eProj]
      exact congrArg Subtype.val (hyProj_uniq (yProj x).val (yProj x) rfl).symm
    have hgN0 : g ^ N = 0 := by
      rcases (TauCeti.isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem.mp
        hP₀_ind_mod).2 eProj heProj_idemp with h0 | h1
      · ext x
        have hx0 : (yProj x).val = 0 := LinearMap.congr_fun h0 x
        have hgx := hyProj x
        rw [hx0, map_zero] at hgx
        exact hgx.symm
      · exfalso; apply hg_not_unit
        have hgN_inj : Function.Injective (g ^ N) := by
          rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
          rw [LinearMap.mem_ker] at hx
          have hx_im : x ∈ im N := by
            have h1x : (yProj x).val = x := LinearMap.congr_fun h1 x
            rw [← h1x]; exact (yProj x).property
          have h0' : (⟨x, hx_im⟩ : im N) = 0 :=
            hφ_pow_inj N (Subtype.ext <| (hφ_pow_val N ⟨x, hx_im⟩).trans
              (hx.trans (congrArg Subtype.val (map_zero (φ ^ N))).symm))
          exact congrArg Subtype.val h0'
        have hg_inj : Function.Injective g := by
          intro x₁ x₂ hxeq
          apply hgN_inj
          have h1 : g ((g ^ N) x₁) = g ((g ^ N) x₂) := by
            rw [← mul_apply_eq_comp, ← pow_succ', pow_succ, mul_apply_eq_comp, hxeq,
              ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp]
          exact congrArg Subtype.val
            (hφ_inj (Subtype.ext h1 : φ ⟨(g ^ N) x₁, ⟨x₁, rfl⟩⟩ = φ ⟨(g ^ N) x₂, ⟨x₂, rfl⟩⟩))
        have hsurj_g : Function.Surjective g :=
          (LinearMap.injective_iff_surjective (f := g.restrictScalars k)).mp hg_inj
        let eg : (P₀ a : Type u) ≃ₗ[Λ] (P₀ a : Type u) :=
          LinearEquiv.ofBijective g ⟨hg_inj, hsurj_g⟩
        exact ⟨⟨g, eg.symm.toLinearMap, LinearMap.ext eg.apply_symm_apply,
          LinearMap.ext eg.symm_apply_apply⟩, rfl⟩
    have hg_pow_proj : ∀ (n : ℕ) (z : P₀ a),
        Submodule.Quotient.mk ((g ^ n) z) = (Submodule.Quotient.mk z : Pbar a) := by
      intro n; induction n with
      | zero => intro z; rfl
      | succ n ih => intro z; rw [pow_succ', mul_apply_eq_comp, hg_proj, ih]
    refine hPbar_nz a ?_
    rw [IsZero.iff_id_eq_zero]
    apply ModuleCat.hom_ext; refine LinearMap.ext fun z ↦ ?_
    refine Submodule.Quotient.induction_on (p := quotByAnn U (P₀ a)) z fun x ↦ ?_
    have h0 := hg_pow_proj N x
    rw [hgN0, LinearMap.zero_apply, Submodule.Quotient.mk_zero] at h0
    exact h0.symm

/-- Every object in `Fac(U)` is annihilated by `annIdeal U`. -/
lemma ann_of_mem_facClass {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]
    (U Y : ModuleCat.{u} Λ) (hYU : facClass k U Y) :
    ∀ c ∈ annIdeal U, ∀ y : Y, c • y = 0 := by
  obtain ⟨⟨d, π, _⟩, _⟩ := hYU
  intro c hc y
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp inferInstance y
  rw [← π.hom.map_smul]
  suffices hz : c • z = 0 by rw [hz, map_zero]
  refine eq_zero_of_pi_eq_zero_ann (c • z) fun j ↦ ?_
  rw [(biproduct.π (fun _ : Fin d ↦ U) j).hom.map_smul]
  exact (mem_annIdeal_iff U c).mp hc _

/-- `annModOf U` commutes with finite biproducts up to canonical isomorphism. -/
noncomputable def annHomOfBiproductIso {Λ : Type u} [Ring Λ] (U : ModuleCat.{u} Λ)
    {s : ℕ} (X : Fin s → ModuleCat.{u} Λ)
    (hXsum : ∀ c ∈ annIdeal U, ∀ w : (biproduct X : ModuleCat.{u} Λ), c • w = 0)
    (hXj : ∀ j c (_ : c ∈ annIdeal U) (y : X j), c • y = 0) :
    annModOf U (biproduct X) hXsum ≅ biproduct (fun j ↦ annModOf U (X j) (hXj j)) :=
  let fLift : ∀ j, annModOf U (biproduct X) hXsum ⟶ annModOf U (X j) (hXj j) :=
    fun j ↦ annHomOf U hXsum (hXj j) (biproduct.π X j)
  let gDesc : ∀ j, annModOf U (X j) (hXj j) ⟶ annModOf U (biproduct X) hXsum :=
    fun j ↦ annHomOf U (hXj j) hXsum (biproduct.ι X j)
  { hom := biproduct.lift fLift
    inv := biproduct.desc gDesc
    hom_inv_id := by
      have hcomp : biproduct.lift fLift ≫ biproduct.desc gDesc =
          ∑ j : Fin s, fLift j ≫ gDesc j := by
        calc biproduct.lift fLift ≫ biproduct.desc gDesc
            = biproduct.lift fLift ≫
                𝟙 (biproduct fun j ↦ annModOf U (X j) (hXj j)) ≫ biproduct.desc gDesc := by simp
          _ = biproduct.lift fLift ≫
                (∑ j : Fin s, biproduct.π (fun i ↦ annModOf U (X i) (hXj i)) j ≫
                  biproduct.ι (fun i ↦ annModOf U (X i) (hXj i)) j) ≫
                  biproduct.desc gDesc := by rw [biproduct.total]
          _ = ∑ j : Fin s,
                (biproduct.lift fLift ≫ biproduct.π (fun i ↦ annModOf U (X i) (hXj i)) j) ≫
                  (biproduct.ι (fun i ↦ annModOf U (X i) (hXj i)) j ≫ biproduct.desc gDesc) := by
              simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
          _ = ∑ j : Fin s, fLift j ≫ gDesc j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [biproduct.lift_π, biproduct.ι_desc]
      rw [hcomp]
      apply ModuleCat.hom_ext; refine LinearMap.ext fun m₀ ↦ ?_
      have htot : (∑ j : Fin s, biproduct.π X j ≫ biproduct.ι X j) = 𝟙 (biproduct X) :=
        biproduct.total
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom htot) m₀.val
      rw [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_id, LinearMap.id_apply] at h1
      have hsum_val : ∀ (S : Finset (Fin s))
          (f : Fin s → (annModOf U (biproduct X) hXsum ⟶ annModOf U (biproduct X) hXsum))
          (z : annModOf U (biproduct X) hXsum),
          ((∑ d ∈ S, f d).hom z).val = ∑ d ∈ S, ((f d).hom z).val := by
        intro S f z; induction S using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ModuleCat.hom_add, LinearMap.add_apply]
          exact congrArg (_ + ·) ih
      apply AnnMod.ext
      rw [hsum_val]
      exact h1
    inv_hom_id := by
      apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext; intro j'
      simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
      by_cases hj : j = j'
      · subst hj; rw [biproduct.ι_π_self]
        apply ModuleCat.hom_ext; ext ⟨y⟩; apply AnnMod.ext
        dsimp only [fLift, gDesc, annHomOf, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.ofHom_hom, ModuleCat.hom_id, LinearMap.id_apply]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (biproduct.ι_π_self X j)) y
      · rw [biproduct.ι_π_ne _ hj]
        apply ModuleCat.hom_ext; ext ⟨y⟩; apply AnnMod.ext
        dsimp only [fLift, gDesc, annHomOf, ModuleCat.hom_comp, LinearMap.comp_apply,
          ModuleCat.ofHom_hom, ModuleCat.hom_zero, LinearMap.zero_apply]
        exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (biproduct.ι_π_ne X hj)) y }

end AnnihilatorQuotient

end ModuleCat
