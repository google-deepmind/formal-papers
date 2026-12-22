module

public import PaperLib.FieldTheory.Galois.HopfGalois.Basic

import Mathlib.Algebra.Ring.InjSurj
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Bialgebra.BaseChange
import TauCeti.Algebra.Bialgebra.GaloisDescent
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Backward Greither–Pareigis Descent, Classification, and Classical Structures

This module completes the Greither–Pareigis correspondence for finite Galois field extensions
`L/K` under standard Lean axioms, constructing the Galois-invariant Hopf algebra associated to
every Greither–Pareigis regular subgroup of `Equiv.Perm (L ≃ₐ[K] L)`, classifying all field
Hopf–Galois structures up to `PaperLib.HopfAlgebra.FieldHopfGaloisEquiv`, and characterizing
classical and canonical non-classical structures.

## Main declarations

- `PaperLib.HopfAlgebra.greitherPareigisGroupAlgAction`: semilinear Galois action on
  `MonoidAlgebra L N` combining coefficient automorphisms with `PaperLib.Equiv.Perm.mulLeftConjAut`.
- `PaperLib.HopfAlgebra.GreitherPareigisHopfAlgebra`: the Galois-invariant `K`-Hopf algebra
  `(L[N])^G` associated to a Greither–Pareigis subgroup `N ≤ Equiv.Perm (L ≃ₐ[K] L)`, equipped with
  its left module algebra action on `L`, `PaperLib.HopfAlgebra.IsFieldHopfGalois` instance,
  base-change bialgebra equivalence
  `PaperLib.HopfAlgebra.GreitherPareigisHopfAlgebra.baseChangeBialgEquiv`, and subgroup recovery
  `PaperLib.HopfAlgebra.greitherPareigisSubgroup_greitherPareigisHopfAlgebra`.
- `PaperLib.HopfAlgebra.nonempty_fieldHopfGaloisEquiv_iff`,
  `PaperLib.HopfAlgebra.fieldHopfGaloisEquivGreitherPareigis`: classification of field
  Hopf–Galois structures on `L/K` up to `PaperLib.HopfAlgebra.FieldHopfGaloisEquiv` by their
  Greither–Pareigis subgroups.
- `PaperLib.HopfAlgebra.ClassicalHopfAlgebra`,
  `PaperLib.HopfAlgebra.IsClassicalFieldHopfGalois`,
  `PaperLib.HopfAlgebra.CanonicalNonclassicalHopfAlgebra`,
  `PaperLib.HopfAlgebra.IsCanonicalNonclassicalFieldHopfGalois`,
  `PaperLib.HopfAlgebra.not_isClassicalFieldHopfGalois_canonicalNonclassical_of_not_comm`: classical
  and canonical non-classical field Hopf–Galois structures and non-abelian non-classicality.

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

namespace Equiv.Perm

/-- Inclusion between two Greither–Pareigis subgroups on a group `G` forces equality by sharp
transitivity at `1 : G`. -/
theorem IsGreitherPareigisSubgroup.eq_of_le {G : Type*} [Group G]
    {N₁ N₂ : Subgroup (Equiv.Perm G)}
    [IsGreitherPareigisSubgroup N₁] [IsGreitherPareigisSubgroup N₂] (hle : N₁ ≤ N₂) :
    N₁ = N₂ := by
  refine le_antisymm hle fun π hπ ↦ ?_
  obtain ⟨ν, hν, -⟩ := IsGreitherPareigisSubgroup.existsUnique_apply (N := N₁) (1 : G) (π 1)
  have heq : (⟨ν.val, hle ν.property⟩ : N₂) = ⟨π, hπ⟩ :=
    (IsGreitherPareigisSubgroup.existsUnique_apply (N := N₂) (1 : G) (π 1)).unique hν rfl
  have hval : ν.val = π := congrArg Subtype.val heq
  exact hval ▸ ν.property

end Equiv.Perm

namespace HopfAlgebra

private theorem map_toLinearMap_id_eq_smul {K L M : Type*} [CommSemiring K] [Semiring L]
    [Algebra K L] [AddCommMonoid M] [Module K M] (τ : L ≃ₐ[K] L) (u : L ⊗[K] M) :
    TensorProduct.map τ.toLinearMap LinearMap.id u = τ • u := by
  induction u using TensorProduct.inductionOn with
  | tmul c m => simp
  | add p q hp hq => rw [map_add, smul_add, hp, hq]

private theorem monoidAlgebra_comul_single_eq {R G : Type*} [CommSemiring R] [Monoid G]
    (g : G) (c : R) :
    Coalgebra.comul (R := R) (MonoidAlgebra.single g c) =
      MonoidAlgebra.single g c ⊗ₜ[R] MonoidAlgebra.single g 1 := by
  have hgl : Coalgebra.comul (R := R) (MonoidAlgebra.single g (1 : R)) =
      MonoidAlgebra.single g 1 ⊗ₜ[R] MonoidAlgebra.single g 1 :=
    (MonoidAlgebra.isGroupLikeElem_single_one (R := R) (A := R) g).comul_eq_tmul_self
  have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : R) := by
    rw [MonoidAlgebra.smul_single', mul_one]
  rw [hsc, map_smul, hgl, TensorProduct.smul_tmul', ← hsc]

/-! ### 1. Semilinear Galois Action and Greither–Pareigis Invariant Hopf Algebra -/

section GreitherPareigisDescent

section GroupAlgAction

variable (K L : Type*) [Field K] [Field L] [Algebra K L]
  (N : Subgroup (Equiv.Perm (L ≃ₐ[K] L))) [Equiv.Perm.IsGreitherPareigisSubgroup N]

/-- Semilinear Galois action `(L ≃ₐ[K] L) →* (MonoidAlgebra L N ≃ₐ[K] MonoidAlgebra L N)` sending
`MonoidAlgebra.single ν c` under `τ` to
`MonoidAlgebra.single (PaperLib.Equiv.Perm.mulLeftConjAut N τ ν) (τ c)`. -/
noncomputable def greitherPareigisGroupAlgAction :
    (L ≃ₐ[K] L) →* (MonoidAlgebra L N ≃ₐ[K] MonoidAlgebra L N) :=
  ((MonoidAlgebra.mapRangeAlgAut K N).noncommCoprod
      ((MonoidAlgebra.domCongrAut (R := K) (A := L)).comp (Equiv.Perm.mulLeftConjAut N))
      (fun _ _ ↦ by ext x ν; simp)).comp
    { toFun := fun σ ↦ (σ, σ), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

variable {K L N}

@[simp, grind =]
theorem greitherPareigisGroupAlgAction_single (τ : L ≃ₐ[K] L) (ν : N) (c : L) :
    greitherPareigisGroupAlgAction K L N τ (MonoidAlgebra.single ν c) =
      MonoidAlgebra.single (Equiv.Perm.mulLeftConjAut N τ ν) (τ c) := by
  change MonoidAlgebra.mapRangeAlgAut K N τ
    (MonoidAlgebra.domCongrAut (R := K) (A := L) (Equiv.Perm.mulLeftConjAut N τ)
      (MonoidAlgebra.single ν c)) = _
  simp

theorem greitherPareigisGroupAlgAction_smul (τ : L ≃ₐ[K] L) (a : L) (w : MonoidAlgebra L N) :
    greitherPareigisGroupAlgAction K L N τ (a • w) =
      τ a • greitherPareigisGroupAlgAction K L N τ w := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [smul_add, map_add, ih₁, ih₂, map_add, smul_add]
  | single ν c =>
    rw [MonoidAlgebra.smul_single', greitherPareigisGroupAlgAction_single, map_mul,
      greitherPareigisGroupAlgAction_single, MonoidAlgebra.smul_single']

private theorem counit_greitherPareigisGroupAlgAction (τ : L ≃ₐ[K] L) (w : MonoidAlgebra L N) :
    Coalgebra.counit (R := L) (greitherPareigisGroupAlgAction K L N τ w) =
      τ (Coalgebra.counit (R := L) w) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single ν c => simp

private theorem antipode_greitherPareigisGroupAlgAction (τ : L ≃ₐ[K] L) (w : MonoidAlgebra L N) :
    HopfAlgebra.antipode L (greitherPareigisGroupAlgAction K L N τ w) =
      greitherPareigisGroupAlgAction K L N τ (HopfAlgebra.antipode L w) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single ν c => simp [map_inv]

end GroupAlgAction

/-- The **Greither–Pareigis Hopf algebra** `H_N = (L[N])^{\mathrm{Gal}(L/K)}` associated to a
Greither–Pareigis subgroup `N ≤ Equiv.Perm (L ≃ₐ[K] L)` on a finite Galois extension `L/K`. -/
structure GreitherPareigisHopfAlgebra (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (N : Subgroup (Equiv.Perm (L ≃ₐ[K] L))) [Equiv.Perm.IsGreitherPareigisSubgroup N] where
  /-- Underlying element of the split group algebra `MonoidAlgebra L N`. -/
  val : MonoidAlgebra L N
  /-- Invariance under `greitherPareigisGroupAlgAction K L N τ` for all `τ : L ≃ₐ[K] L`. -/
  mem_invariants' : ∀ τ : L ≃ₐ[K] L, greitherPareigisGroupAlgAction K L N τ val = val

namespace GreitherPareigisHopfAlgebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {N : Subgroup (Equiv.Perm (L ≃ₐ[K] L))} [Equiv.Perm.IsGreitherPareigisSubgroup N]

@[ext] theorem ext {x y : GreitherPareigisHopfAlgebra K L N} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

theorem val_injective : Function.Injective (val (K := K) (L := L) (N := N)) := fun _ _ ↦ ext

theorem mem_invariants (x : GreitherPareigisHopfAlgebra K L N) (τ : L ≃ₐ[K] L) :
    greitherPareigisGroupAlgAction K L N τ x.val = x.val := x.mem_invariants' τ

noncomputable instance instZero : Zero (GreitherPareigisHopfAlgebra K L N) :=
  ⟨0, by intro _; exact map_zero _⟩
noncomputable instance instOne : One (GreitherPareigisHopfAlgebra K L N) :=
  ⟨1, by intro _; exact map_one _⟩
noncomputable instance instAdd : Add (GreitherPareigisHopfAlgebra K L N) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by intro τ; rw [map_add, x.mem_invariants τ, y.mem_invariants τ]⟩⟩
noncomputable instance instNeg : Neg (GreitherPareigisHopfAlgebra K L N) :=
  ⟨fun x ↦ ⟨-x.val, by intro τ; rw [map_neg, x.mem_invariants τ]⟩⟩
noncomputable instance instSub : Sub (GreitherPareigisHopfAlgebra K L N) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by intro τ; rw [map_sub, x.mem_invariants τ, y.mem_invariants τ]⟩⟩
noncomputable instance instMul : Mul (GreitherPareigisHopfAlgebra K L N) :=
  ⟨fun x y ↦ ⟨x.val * y.val, by intro τ; rw [map_mul, x.mem_invariants τ, y.mem_invariants τ]⟩⟩
noncomputable instance instNSmul : SMul ℕ (GreitherPareigisHopfAlgebra K L N) :=
  ⟨fun n x ↦ ⟨n • x.val, by intro τ; rw [map_nsmul, x.mem_invariants τ]⟩⟩
noncomputable instance instZSmul : SMul ℤ (GreitherPareigisHopfAlgebra K L N) :=
  ⟨fun n x ↦ ⟨n • x.val, by intro τ; rw [map_zsmul, x.mem_invariants τ]⟩⟩
noncomputable instance instNPow : Pow (GreitherPareigisHopfAlgebra K L N) ℕ :=
  ⟨fun x n ↦ ⟨x.val ^ n, by intro τ; rw [map_pow, x.mem_invariants τ]⟩⟩
noncomputable instance instNatCast : NatCast (GreitherPareigisHopfAlgebra K L N) :=
  ⟨fun n ↦ ⟨n, by intro _; exact map_natCast _ n⟩⟩
noncomputable instance instIntCast : IntCast (GreitherPareigisHopfAlgebra K L N) :=
  ⟨fun n ↦ ⟨n, by intro _; exact map_intCast _ n⟩⟩

noncomputable instance instRing : Ring (GreitherPareigisHopfAlgebra K L N) :=
  val_injective.ring val (by rfl) (by rfl) (by intro _ _; rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
    (by intro _; rfl) (by intro _; rfl)

@[simp, grind =] theorem val_zero : (0 : GreitherPareigisHopfAlgebra K L N).val = 0 := rfl
@[simp, grind =] theorem val_one : (1 : GreitherPareigisHopfAlgebra K L N).val = 1 := rfl
@[simp, grind =] theorem val_add (x y : GreitherPareigisHopfAlgebra K L N) :
    (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : GreitherPareigisHopfAlgebra K L N) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : GreitherPareigisHopfAlgebra K L N) :
    (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_mul (x y : GreitherPareigisHopfAlgebra K L N) :
    (x * y).val = x.val * y.val := rfl

noncomputable instance instAlgebra : Algebra K (GreitherPareigisHopfAlgebra K L N) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap K (MonoidAlgebra L N) c, fun _ ↦ AlgEquiv.commutes _ c⟩
      map_one' := ext (map_one _)
      map_mul' := fun _ _ ↦ ext (map_mul _ _ _)
      map_zero' := ext (map_zero _)
      map_add' := fun _ _ ↦ ext (map_add _ _ _) }
  commutes' c x := ext (Algebra.commutes c x.val)
  smul c x := ⟨c • x.val, fun τ ↦ by rw [map_smul, x.mem_invariants τ]⟩
  smul_def' c x := ext (Algebra.smul_def c x.val)

@[simp, grind =]
theorem val_smul (c : K) (x : GreitherPareigisHopfAlgebra K L N) : (c • x).val = c • x.val := rfl

@[simp, grind =]
theorem val_algebraMap (c : K) :
    (algebraMap K (GreitherPareigisHopfAlgebra K L N) c).val =
      algebraMap K (MonoidAlgebra L N) c := rfl

variable (K L N) in
/-- Canonical injective `K`-algebra inclusion into `MonoidAlgebra L N`. -/
@[expose]
noncomputable def valAlgHom : GreitherPareigisHopfAlgebra K L N →ₐ[K] MonoidAlgebra L N where
  toFun := val; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  commutes' _ := rfl

@[simp, grind =]
theorem valAlgHom_apply (x : GreitherPareigisHopfAlgebra K L N) : valAlgHom K L N x = x.val := rfl

private theorem liftEquiv_valAlgHom_bijective :
    Function.Bijective
      (AlgHom.liftEquiv K L (GreitherPareigisHopfAlgebra K L N) (MonoidAlgebra L N)
        (valAlgHom K L N)) := by
  let ρ : Representation K (L ≃ₐ[K] L) (MonoidAlgebra L N) :=
    { toFun := fun τ ↦ (greitherPareigisGroupAlgAction K L N τ).toLinearMap
      map_one' := by ext x; simp
      map_mul' := fun _ _ ↦ by ext x; simp }
  let f := AlgHom.liftEquiv K L (GreitherPareigisHopfAlgebra K L N) (MonoidAlgebra L N)
    (valAlgHom K L N)
  have hinj : Function.Injective f := by
    have h := TauCeti.GaloisDescent.liftBaseChange_injective_of_invariant
      (L := L) (ρ := ρ) (f := (valAlgHom K L N).toLinearMap) (fun _ _ h ↦ val_injective h)
      (fun τ a x ↦ by
        rw [AlgEquiv.smul_def]
        exact (greitherPareigisGroupAlgAction_smul τ a x.val).trans
          (congrArg (τ a • ·) (x.mem_invariants τ)))
    rwa [← AlgHom.liftEquiv_toLinearMap] at h
  have hspan : Submodule.span L (ρ.invariants : Set (MonoidAlgebra L N)) = ⊤ :=
    TauCeti.GaloisDescent.span_invariants_eq_top (ρ := ρ) greitherPareigisGroupAlgAction_smul
  refine ⟨hinj, (LinearMap.range_eq_top (f := f.toLinearMap)).mp (top_unique ?_)⟩
  rw [← hspan, Submodule.span_le]
  exact fun w hw ↦ ⟨1 ⊗ₜ[K] ⟨w, fun τ ↦ (ρ.mem_invariants w).mp hw τ⟩, by simp [f]⟩

variable (K L N) in
/-- Scalar-extension `L`-algebra isomorphism
`L ⊗[K] GreitherPareigisHopfAlgebra K L N ≃ₐ[L] MonoidAlgebra L N`. -/
noncomputable def baseChangeAlgEquiv :
    L ⊗[K] GreitherPareigisHopfAlgebra K L N ≃ₐ[L] MonoidAlgebra L N :=
  AlgEquiv.ofBijective
    (AlgHom.liftEquiv K L (GreitherPareigisHopfAlgebra K L N) (MonoidAlgebra L N)
      (valAlgHom K L N))
    liftEquiv_valAlgHom_bijective

@[simp, grind =]
theorem baseChangeAlgEquiv_tmul (c : L) (x : GreitherPareigisHopfAlgebra K L N) :
    baseChangeAlgEquiv K L N (c ⊗ₜ[K] x) = c • x.val :=
  (AlgEquiv.ofBijective_apply _ _ _).trans (AlgHom.liftEquiv_tmul _ c x)

theorem baseChangeAlgEquiv_smul (τ : L ≃ₐ[K] L)
    (z : L ⊗[K] GreitherPareigisHopfAlgebra K L N) :
    baseChangeAlgEquiv K L N (TensorProduct.map τ.toLinearMap LinearMap.id z) =
      greitherPareigisGroupAlgAction K L N τ (baseChangeAlgEquiv K L N z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, LinearMap.id_apply,
      baseChangeAlgEquiv_tmul, greitherPareigisGroupAlgAction_smul, x.mem_invariants τ]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]

private noncomputable def descendedCounitMap :
    L ⊗[K] GreitherPareigisHopfAlgebra K L N →ₐ[L] L ⊗[K] K :=
  (Algebra.TensorProduct.rid K L L).symm.toAlgHom.comp
    ((Bialgebra.counitAlgHom L (MonoidAlgebra L N)).comp (baseChangeAlgEquiv K L N).toAlgHom)

private theorem descendedCounitMap_equivariant (τ : L ≃ₐ[K] L)
    (z : L ⊗[K] GreitherPareigisHopfAlgebra K L N) :
    descendedCounitMap (TensorProduct.map τ.toLinearMap LinearMap.id z) =
      TensorProduct.map τ.toLinearMap LinearMap.id (descendedCounitMap z) := by
  simp only [descendedCounitMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, baseChangeAlgEquiv_smul,
    Bialgebra.counitAlgHom_apply, counit_greitherPareigisGroupAlgAction,
    Algebra.TensorProduct.rid_symm_apply, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply,
    LinearMap.id_apply]

/-- Galois-descended counit homomorphism `GreitherPareigisHopfAlgebra K L N →ₐ[K] K`. -/
noncomputable def descendedCounit : GreitherPareigisHopfAlgebra K L N →ₐ[K] K :=
  descendedCounitMap.galoisDescend descendedCounitMap_equivariant

private theorem algebraMap_descendedCounit (x : GreitherPareigisHopfAlgebra K L N) :
    algebraMap K L (descendedCounit x) = Coalgebra.counit (R := L) x.val := by
  have h := congrArg (Algebra.TensorProduct.rid K L L)
    (AlgHom.one_tmul_galoisDescend descendedCounitMap descendedCounitMap_equivariant x)
  change Algebra.TensorProduct.rid K L L (1 ⊗ₜ[K] descendedCounit x) =
    Algebra.TensorProduct.rid K L L (descendedCounitMap (1 ⊗ₜ[K] x)) at h
  simpa [descendedCounitMap, Algebra.smul_def] using h

variable (K L N) in
private noncomputable def tensorSquareBaseChangeEquiv :
    L ⊗[K] (GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) ≃ₐ[L]
      MonoidAlgebra L N ⊗[L] MonoidAlgebra L N :=
  (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv K L
    (GreitherPareigisHopfAlgebra K L N) (GreitherPareigisHopfAlgebra K L N)).trans
    (Algebra.TensorProduct.congr (baseChangeAlgEquiv K L N) (baseChangeAlgEquiv K L N))

private theorem tensorSquareBaseChangeEquiv_smul_symm_tmul (τ : L ≃ₐ[K] L)
    (w₁ w₂ : MonoidAlgebra L N) :
    tensorSquareBaseChangeEquiv K L N
        (TensorProduct.map τ.toLinearMap LinearMap.id
          ((tensorSquareBaseChangeEquiv K L N).symm (w₁ ⊗ₜ[L] w₂))) =
      greitherPareigisGroupAlgAction K L N τ w₁ ⊗ₜ[L]
        greitherPareigisGroupAlgAction K L N τ w₂ := by
  have hsymm (u₁ u₂ : L ⊗[K] GreitherPareigisHopfAlgebra K L N) :
      (tensorSquareBaseChangeEquiv K L N).symm
        (baseChangeAlgEquiv K L N u₁ ⊗ₜ[L] baseChangeAlgEquiv K L N u₂) =
        (TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv K L
          (GreitherPareigisHopfAlgebra K L N) (GreitherPareigisHopfAlgebra K L N)).symm
          (u₁ ⊗ₜ[L] u₂) :=
    (tensorSquareBaseChangeEquiv K L N).injective (by simp [tensorSquareBaseChangeEquiv])
  rw [← (baseChangeAlgEquiv K L N).apply_symm_apply w₁,
    ← (baseChangeAlgEquiv K L N).apply_symm_apply w₂, hsymm, ← baseChangeAlgEquiv_smul,
    ← baseChangeAlgEquiv_smul]
  generalize (baseChangeAlgEquiv K L N).symm w₁ = u₁, (baseChangeAlgEquiv K L N).symm w₂ = u₂
  induction u₁ using TensorProduct.inductionOn with
  | tmul c₁ x₁ =>
    induction u₂ using TensorProduct.inductionOn with
    | tmul c₂ x₂ =>
      rw [TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_symm_tmul]
      simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, LinearMap.id_apply, map_mul,
        tensorSquareBaseChangeEquiv, AlgEquiv.trans_apply,
        TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul,
        Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
        AlgEquiv.coe_toAlgHom, baseChangeAlgEquiv_tmul, one_smul]
      rw [mul_comm (τ c₁) (τ c₂), mul_smul, TensorProduct.smul_tmul]
    | add p q hp hq =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, hp, hq, map_add, map_add,
        TensorProduct.tmul_add]
  | add p q hp hq =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, hp, hq, map_add, map_add,
      TensorProduct.add_tmul]

private theorem comul_greitherPareigisGroupAlgAction (τ : L ≃ₐ[K] L) (w : MonoidAlgebra L N) :
    Coalgebra.comul (R := L) (greitherPareigisGroupAlgAction K L N τ w) =
      tensorSquareBaseChangeEquiv K L N
        (TensorProduct.map τ.toLinearMap LinearMap.id
          ((tensorSquareBaseChangeEquiv K L N).symm (Coalgebra.comul (R := L) w))) := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single ν c =>
    rw [greitherPareigisGroupAlgAction_single, monoidAlgebra_comul_single_eq,
      monoidAlgebra_comul_single_eq, tensorSquareBaseChangeEquiv_smul_symm_tmul,
      greitherPareigisGroupAlgAction_single, greitherPareigisGroupAlgAction_single, map_one]

private noncomputable def descendedComulMap :
    L ⊗[K] GreitherPareigisHopfAlgebra K L N →ₐ[L]
      L ⊗[K] (GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) :=
  (tensorSquareBaseChangeEquiv K L N).symm.toAlgHom.comp
    ((Bialgebra.comulAlgHom L (MonoidAlgebra L N)).comp (baseChangeAlgEquiv K L N).toAlgHom)

private theorem descendedComulMap_equivariant (τ : L ≃ₐ[K] L)
    (z : L ⊗[K] GreitherPareigisHopfAlgebra K L N) :
    descendedComulMap (TensorProduct.map τ.toLinearMap LinearMap.id z) =
      TensorProduct.map τ.toLinearMap LinearMap.id (descendedComulMap z) := by
  apply (tensorSquareBaseChangeEquiv K L N).injective
  simp only [descendedComulMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.apply_symm_apply, baseChangeAlgEquiv_smul, Bialgebra.comulAlgHom_apply,
    comul_greitherPareigisGroupAlgAction]

/-- Galois-descended comultiplication algebra homomorphism on
`GreitherPareigisHopfAlgebra K L N`. -/
noncomputable def descendedComul :
    GreitherPareigisHopfAlgebra K L N →ₐ[K]
      GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N :=
  descendedComulMap.galoisDescend descendedComulMap_equivariant

variable (K L N) in
private noncomputable def tensorInclusion :
    GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N →ₐ[K]
      MonoidAlgebra L N ⊗[L] MonoidAlgebra L N :=
  ((tensorSquareBaseChangeEquiv K L N).toAlgHom.restrictScalars K).comp
    Algebra.TensorProduct.includeRight

@[simp]
private theorem tensorInclusion_tmul (x y : GreitherPareigisHopfAlgebra K L N) :
    tensorInclusion K L N (x ⊗ₜ[K] y) = x.val ⊗ₜ[L] y.val := by
  simp [tensorInclusion, tensorSquareBaseChangeEquiv]

@[simp]
private theorem tensorInclusion_descendedComul (x : GreitherPareigisHopfAlgebra K L N) :
    tensorInclusion K L N (descendedComul x) = Coalgebra.comul (R := L) x.val := by
  have h := congrArg (tensorSquareBaseChangeEquiv K L N)
    (AlgHom.one_tmul_galoisDescend descendedComulMap descendedComulMap_equivariant x)
  rw [← descendedComul] at h
  exact h.trans (by simp [descendedComulMap])

variable (K L N) in
private noncomputable def tripleInclusion :
    GreitherPareigisHopfAlgebra K L N ⊗[K]
        (GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) →ₐ[K]
      MonoidAlgebra L N ⊗[L] (MonoidAlgebra L N ⊗[L] MonoidAlgebra L N) :=
  (((TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv K L (GreitherPareigisHopfAlgebra K L N)
      (GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N)).trans
    (Algebra.TensorProduct.congr (baseChangeAlgEquiv K L N)
      (tensorSquareBaseChangeEquiv K L N))).toAlgHom.restrictScalars K).comp
    Algebra.TensorProduct.includeRight

private theorem tripleInclusion_injective : Function.Injective (tripleInclusion K L N) :=
  (((TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv K L _ _).trans
    (Algebra.TensorProduct.congr (baseChangeAlgEquiv K L N)
      (tensorSquareBaseChangeEquiv K L N))).injective).comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective)

@[simp]
private theorem tripleInclusion_tmul (x : GreitherPareigisHopfAlgebra K L N)
    (t : GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) :
    tripleInclusion K L N (x ⊗ₜ[K] t) = x.val ⊗ₜ[L] tensorInclusion K L N t := by
  simp [tripleInclusion, tensorInclusion]

private theorem tripleInclusion_assoc_tmul
    (t : GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N)
    (z : GreitherPareigisHopfAlgebra K L N) :
    tripleInclusion K L N (TensorProduct.assoc K _ _ _ (t ⊗ₜ[K] z)) =
      TensorProduct.assoc L _ _ _ (tensorInclusion K L N t ⊗ₜ[L] z.val) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add x y hx hy => simp [TensorProduct.add_tmul, hx, hy]

private theorem descendedComul_coassoc :
    (TensorProduct.assoc K _ _ _).toLinearMap ∘ₗ descendedComul.toLinearMap.rTensor _ ∘ₗ
        descendedComul.toLinearMap =
      (descendedComul (K := K) (L := L) (N := N)).toLinearMap.lTensor _ ∘ₗ
        descendedComul.toLinearMap := by
  have hleft (t : GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) :
      tripleInclusion K L N (TensorProduct.assoc K _ _ _ (descendedComul.toLinearMap.rTensor _ t)) =
        TensorProduct.assoc L _ _ _
          ((Coalgebra.comul (R := L)).rTensor _ (tensorInclusion K L N t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul x y => simp [tripleInclusion_assoc_tmul]
    | add x y hx hy => simp [hx, hy]
  have hright (t : GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) :
      tripleInclusion K L N (descendedComul.toLinearMap.lTensor _ t) =
        (Coalgebra.comul (R := L)).lTensor _ (tensorInclusion K L N t) := by
    induction t using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => simp [hx, hy]
  refine LinearMap.ext fun x ↦ tripleInclusion_injective ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, AlgHom.toLinearMap_apply, hleft,
    hright, tensorInclusion_descendedComul] using Coalgebra.coassoc_apply (R := L) x.val

private theorem descendedComul_counit_left :
    descendedCounit.toLinearMap.rTensor _ ∘ₗ descendedComul.toLinearMap =
      TensorProduct.mk K K (GreitherPareigisHopfAlgebra K L N) 1 := by
  have h (t : GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) :
      ((TensorProduct.lid K _) (descendedCounit.toLinearMap.rTensor _ t)).val =
        TensorProduct.lid L _
          ((Coalgebra.counit (R := L)).rTensor _ (tensorInclusion K L N t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.lid_tmul,
        tensorInclusion_tmul, val_smul, ← algebraMap_descendedCounit,
        IsScalarTower.algebraMap_smul]
    | add x y hx hy => simp [hx, hy]
  refine LinearMap.ext fun x ↦ (TensorProduct.lid K _).injective (val_injective ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, tensorInclusion_descendedComul,
    Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul, TensorProduct.mk_apply]

private theorem descendedComul_counit_right :
    descendedCounit.toLinearMap.lTensor _ ∘ₗ descendedComul.toLinearMap =
      (TensorProduct.mk K (GreitherPareigisHopfAlgebra K L N) K).flip 1 := by
  have h (t : GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) :
      ((TensorProduct.rid K _) (descendedCounit.toLinearMap.lTensor _ t)).val =
        TensorProduct.rid L _
          ((Coalgebra.counit (R := L)).lTensor _ (tensorInclusion K L N t)) := by
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.rid_tmul,
        tensorInclusion_tmul, val_smul, ← algebraMap_descendedCounit,
        IsScalarTower.algebraMap_smul]
    | add x y hx hy => simp [hx, hy]
  refine LinearMap.ext fun x ↦ (TensorProduct.rid K _).injective (val_injective ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h, tensorInclusion_descendedComul,
    Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul, LinearMap.flip_apply,
    TensorProduct.mk_apply]

noncomputable instance instCoalgebraStruct :
    CoalgebraStruct K (GreitherPareigisHopfAlgebra K L N) where
  comul := descendedComul.toLinearMap; counit := descendedCounit.toLinearMap

noncomputable instance instCoalgebra : Coalgebra K (GreitherPareigisHopfAlgebra K L N) where
  coassoc := by exact descendedComul_coassoc
  rTensor_counit_comp_comul := by exact descendedComul_counit_left
  lTensor_counit_comp_comul := by exact descendedComul_counit_right

noncomputable instance instBialgebra : Bialgebra K (GreitherPareigisHopfAlgebra K L N) where
  counit_one := by change descendedCounit 1 = 1; exact map_one descendedCounit
  mul_compr₂_counit := by ext x y; exact map_mul descendedCounit x y
  comul_one := by change descendedComul 1 = 1; exact map_one descendedComul
  mul_compr₂_comul := by ext x y; exact map_mul descendedComul x y

private theorem algebraMap_counit_eq (x : GreitherPareigisHopfAlgebra K L N) :
    algebraMap K L (Coalgebra.counit (R := K) x) = Coalgebra.counit (R := L) x.val :=
  algebraMap_descendedCounit x

private theorem tensorInclusion_comul_eq (x : GreitherPareigisHopfAlgebra K L N) :
    tensorInclusion K L N (Coalgebra.comul (R := K) x) = Coalgebra.comul (R := L) x.val :=
  tensorInclusion_descendedComul x

/-- Galois-descended antipode linear map on `GreitherPareigisHopfAlgebra K L N`. -/
noncomputable def descendedAntipode :
    GreitherPareigisHopfAlgebra K L N →ₗ[K] GreitherPareigisHopfAlgebra K L N where
  toFun x := ⟨HopfAlgebra.antipode L x.val, by
    intro τ; rw [← antipode_greitherPareigisGroupAlgAction, x.mem_invariants τ]⟩
  map_add' := by intro x y; exact ext (map_add _ x.val y.val)
  map_smul' := by
    intro c x; apply ext; simp only [RingHom.id_apply, val_smul]
    rw [← IsScalarTower.algebraMap_smul L c x.val, map_smul, IsScalarTower.algebraMap_smul]

noncomputable instance instHopfAlgebraStruct :
    HopfAlgebraStruct K (GreitherPareigisHopfAlgebra K L N) where antipode := descendedAntipode

noncomputable instance instHopfAlgebra : HopfAlgebra K (GreitherPareigisHopfAlgebra K L N) where
  mul_antipode_rTensor_comul := by
    have h (t : GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) :
        (LinearMap.mul' K _ (descendedAntipode.rTensor _ t)).val =
          LinearMap.mul' L _ ((HopfAlgebra.antipode L).rTensor _ (tensorInclusion K L N t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul x y => simp [tensorInclusion_tmul]; rfl
      | add x y hx hy => simp [hx, hy]
    refine LinearMap.ext fun x ↦ val_injective ?_
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, val_algebraMap]
    change (LinearMap.mul' K _ (descendedAntipode.rTensor _ (Coalgebra.comul (R := K) x))).val = _
    rw [h, tensorInclusion_comul_eq, HopfAlgebra.mul_antipode_rTensor_comul_apply,
      ← algebraMap_counit_eq, ← IsScalarTower.algebraMap_apply K L (MonoidAlgebra L N)]
  mul_antipode_lTensor_comul := by
    have h (t : GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) :
        (LinearMap.mul' K _ (descendedAntipode.lTensor _ t)).val =
          LinearMap.mul' L _ ((HopfAlgebra.antipode L).lTensor _ (tensorInclusion K L N t)) := by
      induction t using TensorProduct.inductionOn with
      | tmul x y => simp [tensorInclusion_tmul]; rfl
      | add x y hx hy => simp [hx, hy]
    refine LinearMap.ext fun x ↦ val_injective ?_
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, val_algebraMap]
    change (LinearMap.mul' K _ (descendedAntipode.lTensor _ (Coalgebra.comul (R := K) x))).val = _
    rw [h, tensorInclusion_comul_eq, HopfAlgebra.mul_antipode_lTensor_comul_apply,
      ← algebraMap_counit_eq, ← IsScalarTower.algebraMap_apply K L (MonoidAlgebra L N)]

@[simp, grind =]
theorem val_antipode (x : GreitherPareigisHopfAlgebra K L N) :
    (HopfAlgebra.antipode K x).val = HopfAlgebra.antipode L x.val := by rfl

variable (K L N) in
/-- Canonical base-change `L`-bialgebra equivalence
`L ⊗[K] GreitherPareigisHopfAlgebra K L N ≃ₐc[L] MonoidAlgebra L N`. -/
noncomputable def baseChangeBialgEquiv :
    L ⊗[K] GreitherPareigisHopfAlgebra K L N ≃ₐc[L] MonoidAlgebra L N :=
  BialgEquiv.ofAlgEquiv (baseChangeAlgEquiv K L N)
    (by
      apply Algebra.TensorProduct.ext'; intro c x
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, baseChangeAlgEquiv_tmul,
        Bialgebra.counitAlgHom_apply, LinearMap.map_smul, smul_eq_mul, ← algebraMap_counit_eq,
        Bialgebra.counitAlgHom_apply, TensorProduct.counit_tmul, CommSemiring.counit_apply,
        Algebra.smul_def, mul_comm])
    (by
      apply Algebra.TensorProduct.ext'; intro c x
      change Algebra.TensorProduct.map (baseChangeAlgEquiv K L N).toAlgHom
          (baseChangeAlgEquiv K L N).toAlgHom (Coalgebra.comul (c ⊗ₜ[K] x)) =
        Coalgebra.comul (baseChangeAlgEquiv K L N (c ⊗ₜ[K] x))
      rw [TauCeti.Coalgebra.baseChange_comul_tmul, baseChangeAlgEquiv_tmul, LinearMap.map_smul,
        ← tensorInclusion_comul_eq]
      induction (Coalgebra.comul (R := K) x) using TensorProduct.inductionOn with
      | tmul u v =>
        rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, baseChangeAlgEquiv_tmul,
          baseChangeAlgEquiv_tmul, one_smul, tensorInclusion_tmul, TensorProduct.smul_tmul']
      | add p q hp hq =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add, smul_add, hp, hq])

@[simp, grind =]
theorem baseChangeBialgEquiv_tmul (c : L) (x : GreitherPareigisHopfAlgebra K L N) :
    baseChangeBialgEquiv K L N (c ⊗ₜ[K] x) = c • x.val := baseChangeAlgEquiv_tmul c x

theorem baseChangeBialgEquiv_smul (τ : L ≃ₐ[K] L)
    (z : L ⊗[K] GreitherPareigisHopfAlgebra K L N) :
    baseChangeBialgEquiv K L N (τ • z) =
      greitherPareigisGroupAlgAction K L N τ (baseChangeBialgEquiv K L N z) := by
  rw [← map_toLinearMap_id_eq_smul]; exact baseChangeAlgEquiv_smul τ z

/-! ### 2. Descended Left Module Algebra Action and Field Hopf–Galois Property -/

private noncomputable def splitModelActAlgHom :
    MonoidAlgebra L N →ₐ[L] (((L ≃ₐ[K] L) → L) →ₗ[L] ((L ≃ₐ[K] L) → L)) :=
  MonoidAlgebra.lift L (((L ≃ₐ[K] L) → L) →ₗ[L] ((L ≃ₐ[K] L) → L)) N
    { toFun := fun ν ↦ { toFun := fun f σ ↦ f (ν.val.symm σ), map_add' := fun _ _ ↦ rfl,
                         map_smul' := fun _ _ ↦ rfl }
      map_one' := LinearMap.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }

omit [FiniteDimensional K L] [IsGalois K L] [Equiv.Perm.IsGreitherPareigisSubgroup N] in
@[simp]
private theorem splitModelActAlgHom_single_apply (ν : N) (c : L)
    (f : (L ≃ₐ[K] L) → L) (σ : L ≃ₐ[K] L) :
    splitModelActAlgHom (MonoidAlgebra.single ν c) f σ = c * f (ν.val.symm σ) := by
  rw [splitModelActAlgHom, MonoidAlgebra.lift_single]; rfl

private noncomputable def modelTensorActAlgHom :
    MonoidAlgebra L N →ₐ[L] (L ⊗[K] L →ₗ[L] L ⊗[K] L) where
  toFun w := (galoisSplitAlgEquiv K L).symm.toLinearEquiv.toLinearMap.comp
    ((splitModelActAlgHom w).comp (galoisSplitAlgEquiv K L).toLinearEquiv.toLinearMap)
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp [map_mul]
  map_zero' := LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
  commutes' _ := LinearMap.ext fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one]

omit [Equiv.Perm.IsGreitherPareigisSubgroup N] in
private theorem galoisSplitAlgEquiv_modelTensorAct (w : MonoidAlgebra L N) (z : L ⊗[K] L) :
    galoisSplitAlgEquiv K L (modelTensorActAlgHom w z) =
      splitModelActAlgHom w (galoisSplitAlgEquiv K L z) := by simp [modelTensorActAlgHom]

private theorem modelTensorActAlgHom_smul (τ : L ≃ₐ[K] L) (w : MonoidAlgebra L N) (z : L ⊗[K] L) :
    τ • modelTensorActAlgHom w z =
      modelTensorActAlgHom (greitherPareigisGroupAlgAction K L N τ w) (τ • z) := by
  apply (galoisSplitAlgEquiv K L).injective; ext σ
  rw [galoisSplitAlgEquiv_smul_apply, galoisSplitAlgEquiv_modelTensorAct,
    galoisSplitAlgEquiv_modelTensorAct]
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, Pi.add_apply, ih₁, ih₂]
  | single ν c =>
    rw [splitModelActAlgHom_single_apply, greitherPareigisGroupAlgAction_single,
      splitModelActAlgHom_single_apply, galoisSplitAlgEquiv_smul_apply, map_mul]
    congr 2
    have hsymm :
        ((Equiv.Perm.mulLeftConjAut N τ ν).val).symm σ = τ * ν.val.symm (τ⁻¹ * σ) := by
      apply (Equiv.Perm.mulLeftConjAut N τ ν).val.injective
      rw [Equiv.apply_symm_apply]; symm
      change (Equiv.mulLeft τ * ν.val * (Equiv.mulLeft τ)⁻¹) (τ * ν.val.symm (τ⁻¹ * σ)) = σ
      simp [Equiv.inv_mulLeft]
    rw [hsymm, inv_mul_cancel_left]

omit [Equiv.Perm.IsGreitherPareigisSubgroup N] in
private theorem modelTensorActAlgHom_one (w : MonoidAlgebra L N) :
    modelTensorActAlgHom w 1 = Coalgebra.counit (R := L) w • (1 : L ⊗[K] L) := by
  apply (galoisSplitAlgEquiv K L).injective
  rw [galoisSplitAlgEquiv_modelTensorAct, map_one (galoisSplitAlgEquiv K L), map_smul,
    map_one (galoisSplitAlgEquiv K L)]
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, map_add, add_smul, ih₁, ih₂]
  | single ν c => ext σ; simp

omit [FiniteDimensional K L] [IsGalois K L] [Equiv.Perm.IsGreitherPareigisSubgroup N] in
private theorem splitModelActAlgHom_single_mul (ν : N) (f₁ f₂ : (L ≃ₐ[K] L) → L) :
    splitModelActAlgHom (MonoidAlgebra.single ν 1) (f₁ * f₂) =
      splitModelActAlgHom (MonoidAlgebra.single ν 1) f₁ *
        splitModelActAlgHom (MonoidAlgebra.single ν 1) f₂ := by ext σ; simp

omit [Equiv.Perm.IsGreitherPareigisSubgroup N] in
private theorem modelTensorActAlgHom_single_mul (ν : N) (z₁ z₂ : L ⊗[K] L) :
    modelTensorActAlgHom (MonoidAlgebra.single ν 1) (z₁ * z₂) =
      modelTensorActAlgHom (MonoidAlgebra.single ν 1) z₁ *
        modelTensorActAlgHom (MonoidAlgebra.single ν 1) z₂ := by
  apply (galoisSplitAlgEquiv K L).injective
  rw [galoisSplitAlgEquiv_modelTensorAct, map_mul, splitModelActAlgHom_single_mul, map_mul,
    galoisSplitAlgEquiv_modelTensorAct, galoisSplitAlgEquiv_modelTensorAct]

noncomputable instance instSMul : SMul (GreitherPareigisHopfAlgebra K L N) L where
  smul x y := x.val.coeff.sum fun ν c ↦ c * (ν.val.symm 1) y

theorem smul_def (x : GreitherPareigisHopfAlgebra K L N) (y : L) :
    x • y = x.val.coeff.sum fun ν c ↦ c * (ν.val.symm 1) y := rfl

private theorem one_tmul_smul_eq (x : GreitherPareigisHopfAlgebra K L N) (y : L) :
    (1 : L) ⊗ₜ[K] (x • y) = modelTensorActAlgHom x.val (1 ⊗ₜ[K] y) := by
  have hinv_lhs : ∀ τ : L ≃ₐ[K] L, τ • ((1 : L) ⊗ₜ[K] (x • y)) = 1 ⊗ₜ[K] (x • y) := by simp
  have hinv_rhs : ∀ τ : L ≃ₐ[K] L,
      τ • modelTensorActAlgHom x.val (1 ⊗ₜ[K] y) = modelTensorActAlgHom x.val (1 ⊗ₜ[K] y) :=
    fun τ ↦ by rw [modelTensorActAlgHom_smul, x.mem_invariants τ]; simp
  have hsum_eval (w : MonoidAlgebra L N) :
      w.coeff.sum (fun ν c ↦ c * (ν.val.symm 1) y) =
        splitModelActAlgHom w (galoisSplitAlgEquiv K L (1 ⊗ₜ[K] y)) 1 := by
    induction w using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun ν ↦ zero_mul ((ν.val.symm 1) y))
        (fun ν c₁ c₂ ↦ add_mul c₁ c₂ ((ν.val.symm 1) y)), map_add, LinearMap.add_apply,
        Pi.add_apply, hu, hv]
    | single ν c =>
      rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul ((ν.val.symm 1) y)),
        splitModelActAlgHom_single_apply, galoisSplitAlgEquiv_tmul_apply, one_mul]
  have h1 : galoisSplitAlgEquiv K L (1 ⊗ₜ[K] (x • y)) 1 =
      galoisSplitAlgEquiv K L (modelTensorActAlgHom x.val (1 ⊗ₜ[K] y)) 1 := by
    rw [galoisSplitAlgEquiv_tmul_apply, one_mul, AlgEquiv.one_apply,
      galoisSplitAlgEquiv_modelTensorAct, smul_def, hsum_eval]
  apply (galoisSplitAlgEquiv K L).injective; ext σ
  have hl : galoisSplitAlgEquiv K L (1 ⊗ₜ[K] (x • y)) σ =
      σ (galoisSplitAlgEquiv K L (1 ⊗ₜ[K] (x • y)) 1) := by
    conv_lhs => rw [← hinv_lhs σ, galoisSplitAlgEquiv_smul_apply, inv_mul_cancel]
  have hr : galoisSplitAlgEquiv K L (modelTensorActAlgHom x.val (1 ⊗ₜ[K] y)) σ =
      σ (galoisSplitAlgEquiv K L (modelTensorActAlgHom x.val (1 ⊗ₜ[K] y)) 1) := by
    conv_lhs => rw [← hinv_rhs σ, galoisSplitAlgEquiv_smul_apply, inv_mul_cancel]
  rw [hl, hr, h1]

variable (K) in
omit [FiniteDimensional K L] [IsGalois K L] in
private theorem one_tmul_inj {y₁ y₂ : L} (h : (1 : L) ⊗ₜ[K] y₁ = 1 ⊗ₜ[K] y₂) : y₁ = y₂ :=
  Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective h

noncomputable instance instModule : Module (GreitherPareigisHopfAlgebra K L N) L where
  one_smul := by
    intro y; exact one_tmul_inj K (by rw [one_tmul_smul_eq, val_one, map_one, one_apply_eq_self])
  mul_smul := by
    intro x₁ x₂ y; refine one_tmul_inj K ?_
    rw [one_tmul_smul_eq, val_mul, map_mul]
    change modelTensorActAlgHom x₁.val (modelTensorActAlgHom x₂.val (1 ⊗ₜ[K] y)) = _
    rw [← one_tmul_smul_eq, ← one_tmul_smul_eq]
  smul_zero := by
    intro x; exact one_tmul_inj K (by rw [one_tmul_smul_eq, TensorProduct.tmul_zero, map_zero])
  smul_add := by
    intro x y₁ y₂; exact one_tmul_inj K (by
      rw [one_tmul_smul_eq, TensorProduct.tmul_add, map_add, ← one_tmul_smul_eq,
        ← one_tmul_smul_eq, TensorProduct.tmul_add])
  add_smul := by
    intro x₁ x₂ y; exact one_tmul_inj K (by
      rw [one_tmul_smul_eq, val_add, map_add, LinearMap.add_apply, ← one_tmul_smul_eq,
        ← one_tmul_smul_eq, TensorProduct.tmul_add])
  zero_smul := by
    intro y; exact one_tmul_inj K (by
      rw [one_tmul_smul_eq, val_zero, map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero])

instance instIsScalarTower : IsScalarTower K (GreitherPareigisHopfAlgebra K L N) L where
  smul_assoc c x y := one_tmul_inj K <| by
    rw [one_tmul_smul_eq, val_smul, ← IsScalarTower.algebraMap_smul L c x.val, map_smul,
      LinearMap.smul_apply, ← one_tmul_smul_eq, TensorProduct.smul_tmul', smul_eq_mul,
      Algebra.algebraMap_eq_smul_one, mul_one, TensorProduct.smul_tmul]

instance instLeftModuleAlgebra :
    Bialgebra.LeftModuleAlgebra K (GreitherPareigisHopfAlgebra K L N) L where
  smul_one_eq x := one_tmul_inj K <| by
    rw [one_tmul_smul_eq]
    change modelTensorActAlgHom x.val 1 = _
    rw [modelTensorActAlgHom_one, ← algebraMap_counit_eq, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul', smul_eq_mul, Algebra.algebraMap_eq_smul_one, mul_one,
      TensorProduct.smul_tmul]
  smul_mul_eq x y₁ y₂ := one_tmul_inj K <| by
    let B : MonoidAlgebra L N ⊗[L] MonoidAlgebra L N →ₗ[L] L ⊗[K] L :=
      TensorProduct.lift
        { toFun := fun w₁ ↦
            { toFun := fun w₂ ↦ modelTensorActAlgHom w₁ (1 ⊗ₜ[K] y₁) *
                modelTensorActAlgHom w₂ (1 ⊗ₜ[K] y₂)
              map_add' := fun _ _ ↦ by rw [map_add, LinearMap.add_apply, mul_add]
              map_smul' := fun _ _ ↦ by rw [map_smul, LinearMap.smul_apply, mul_smul_comm]; rfl }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_mul]
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }
    have hB_comul (w : MonoidAlgebra L N) :
        modelTensorActAlgHom w ((1 ⊗ₜ[K] y₁) * (1 ⊗ₜ[K] y₂)) = B (Coalgebra.comul (R := L) w) := by
      induction w using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, map_add, map_add, ih₁, ih₂]
      | single ν c =>
        have hsc : MonoidAlgebra.single ν c = c • MonoidAlgebra.single ν (1 : L) := by
          rw [MonoidAlgebra.smul_single', mul_one]
        rw [monoidAlgebra_comul_single_eq, hsc, map_smul, LinearMap.smul_apply,
          modelTensorActAlgHom_single_mul]
        simp only [B, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_smul, LinearMap.smul_apply, smul_mul_assoc]
    have hB_inc (t : GreitherPareigisHopfAlgebra K L N ⊗[K] GreitherPareigisHopfAlgebra K L N) :
        B (tensorInclusion K L N t) =
          1 ⊗ₜ[K] Bialgebra.actMulLinearMap K (GreitherPareigisHopfAlgebra K L N) L t y₁ y₂ := by
      induction t using TensorProduct.inductionOn with
      | tmul u v =>
        simp only [tensorInclusion_tmul, B, TensorProduct.lift.tmul, LinearMap.coe_mk,
          AddHom.coe_mk, ← one_tmul_smul_eq, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          Bialgebra.actMulLinearMap_tmul]
      | add p q hp hq =>
        simp only [map_add, LinearMap.add_apply, hp, hq, TensorProduct.tmul_add]
    rw [one_tmul_smul_eq, show (1 : L) ⊗ₜ[K] (y₁ * y₂) = (1 ⊗ₜ[K] y₁) * (1 ⊗ₜ[K] y₂) by simp,
      hB_comul, ← tensorInclusion_comul_eq, hB_inc]

private theorem splitActAlgHom_eq_splitModel (b : L ⊗[K] GreitherPareigisHopfAlgebra K L N) :
    splitActAlgHom K L (GreitherPareigisHopfAlgebra K L N) b =
      splitModelActAlgHom (baseChangeBialgEquiv K L N b) := by
  have hbc : baseChangeActAlgHom K L (GreitherPareigisHopfAlgebra K L N) b =
      modelTensorActAlgHom (baseChangeBialgEquiv K L N b) := by
    induction b using TensorProduct.inductionOn with
    | tmul c x =>
      refine LinearMap.ext fun z ↦ ?_
      induction z using TensorProduct.inductionOn with
      | tmul d y =>
        have hd : d ⊗ₜ[K] y = d • (1 ⊗ₜ[K] y) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [baseChangeActAlgHom_tmul_tmul, baseChangeBialgEquiv_tmul, map_smul,
          LinearMap.smul_apply, hd, map_smul, ← one_tmul_smul_eq, smul_smul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  refine LinearMap.ext fun f ↦ ?_
  rw [← (galoisSplitAlgEquiv K L).apply_symm_apply f, splitActAlgHom_apply_galoisSplit, hbc,
    galoisSplitAlgEquiv_modelTensorAct, (galoisSplitAlgEquiv K L).apply_symm_apply]

/-- `GreitherPareigisHopfAlgebra K L N` defines a field Hopf–Galois structure on `L/K`. -/
instance instIsFieldHopfGalois :
    IsFieldHopfGalois K L (GreitherPareigisHopfAlgebra K L N) := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  rw [isFieldHopfGalois_iff_bijective_splitEvalMap_one]
  let eβ : N ≃ (L ≃ₐ[K] L) :=
    { toFun := fun ν ↦ ν.val.symm 1
      invFun := fun ρ ↦
        Classical.choose (Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) ρ 1)
      left_inv := fun ν ↦ ((Classical.choose_spec
        (Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) (ν.val.symm 1) 1)).2 ν
        (Equiv.apply_symm_apply ν.val 1)).symm
      right_inv := fun ρ ↦ (Equiv.symm_apply_eq _).mpr (Classical.choose_spec
        (Equiv.Perm.IsGreitherPareigisSubgroup.existsUnique_apply (N := N) ρ 1)).1.symm }
  let _ : Fintype N := Fintype.ofEquiv (L ≃ₐ[K] L) eβ.symm
  let eLinN : MonoidAlgebra L N ≃ₗ[L] (N → L) :=
    (MonoidAlgebra.coeffLinearEquiv L).trans (Finsupp.linearEquivFunOnFinite L L N)
  let _ : FiniteDimensional L (MonoidAlgebra L N) := LinearEquiv.finiteDimensional eLinN.symm
  let _ : FiniteDimensional L (L ⊗[K] GreitherPareigisHopfAlgebra K L N) :=
    LinearEquiv.finiteDimensional (baseChangeBialgEquiv K L N).symm.toAlgEquiv.toLinearEquiv
  have hdim : Module.finrank L (L ⊗[K] GreitherPareigisHopfAlgebra K L N) =
      Module.finrank L ((L ≃ₐ[K] L) → L) := by
    rw [(baseChangeBialgEquiv K L N).toAlgEquiv.toLinearEquiv.finrank_eq, eLinN.finrank_eq,
      Module.finrank_pi, Fintype.card_congr eβ, Module.finrank_pi]
  have hsurj : Function.Surjective
      (splitEvalMap K L (GreitherPareigisHopfAlgebra K L N) 1) := fun v ↦ by
    refine ⟨∑ ρ : L ≃ₐ[K] L,
      v ρ • (baseChangeBialgEquiv K L N).symm (MonoidAlgebra.single (eβ.symm ρ) 1), ?_⟩
    rw [map_sum]; ext τ; rw [Finset.sum_apply]
    have hsingle (ρ : L ≃ₐ[K] L) :
        splitEvalMap K L (GreitherPareigisHopfAlgebra K L N) 1
          ((baseChangeBialgEquiv K L N).symm (MonoidAlgebra.single (eβ.symm ρ) 1)) =
          Pi.single ρ 1 := by
      ext σ
      rw [splitEvalMap_apply, splitActAlgHom_eq_splitModel, BialgEquiv.apply_symm_apply,
        splitModelActAlgHom_single_apply, one_mul, show ((eβ.symm ρ).val).symm 1 = ρ from
        eβ.apply_symm_apply ρ]
      by_cases hσ : σ = ρ <;> simp [hσ]
    simp only [map_smul, hsingle, Pi.smul_apply]
    rw [Finset.sum_eq_single τ
      (fun ρ _ hρ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hρ)]) (by simp)]; simp
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩

end GreitherPareigisHopfAlgebra

/-- **Greither–Pareigis Subgroup Recovery**: the Greither–Pareigis subgroup of
`GreitherPareigisHopfAlgebra K L N` equals `N`. -/
@[simp, grind =]
theorem greitherPareigisSubgroup_greitherPareigisHopfAlgebra (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (N : Subgroup (Equiv.Perm (L ≃ₐ[K] L))) [Equiv.Perm.IsGreitherPareigisSubgroup N] :
    greitherPareigisSubgroup K L (GreitherPareigisHopfAlgebra K L N) = N := by
  symm; refine Equiv.Perm.IsGreitherPareigisSubgroup.eq_of_le fun π hπ ↦ ?_
  let ν : N := ⟨π, hπ⟩
  let g₀ : GroupLike L (MonoidAlgebra L N) :=
    ⟨MonoidAlgebra.single ν 1, MonoidAlgebra.isGroupLikeElem_single_one ν⟩
  let g : GroupLike L (L ⊗[K] GreitherPareigisHopfAlgebra K L N) :=
    (GreitherPareigisHopfAlgebra.baseChangeBialgEquiv K L N).symm.toBialgHom.mapGroupLike g₀
  have hg : g.val =
      (GreitherPareigisHopfAlgebra.baseChangeBialgEquiv K L N).symm (MonoidAlgebra.single ν 1) :=
    BialgHom.val_mapGroupLike _ g₀
  have hperm : groupLikePermHom K L (GreitherPareigisHopfAlgebra K L N) g = π := by
    rw [groupLikePermHom_eq_iff]; intro f σ
    rw [hg, GreitherPareigisHopfAlgebra.splitActAlgHom_eq_splitModel,
      BialgEquiv.apply_symm_apply, GreitherPareigisHopfAlgebra.splitModelActAlgHom_single_apply,
      one_mul]
  rw [greitherPareigisSubgroup_def]; exact ⟨g, hperm⟩

end GreitherPareigisDescent

/-! ### 3. Classification of Field Hopf–Galois Structures up to Equivalence -/

section Classification

private theorem greitherPareigisSubgroup_le_of_fieldHopfGaloisEquiv {K L A B : Type*}
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Ring A] [HopfAlgebra K A] [Module A L] [IsScalarTower K A L]
    [Bialgebra.LeftModuleAlgebra K A L]
    [Ring B] [HopfAlgebra K B] [Module B L] [IsScalarTower K B L]
    [Bialgebra.LeftModuleAlgebra K B L]
    (e : FieldHopfGaloisEquiv K L A B) :
    greitherPareigisSubgroup K L A ≤ greitherPareigisSubgroup K L B := by
  intro π hπ
  obtain ⟨g, rfl⟩ := (greitherPareigisSubgroup_def K L A ▸ hπ :
    π ∈ (groupLikePermHom K L A).range)
  let F : L ⊗[K] A →ₐc[L] L ⊗[K] B :=
    Bialgebra.TensorProduct.map (BialgHom.id L L) e.toBialgEquiv.toBialgHom
  have hbc (b : L ⊗[K] A) (z : L ⊗[K] L) :
      baseChangeActAlgHom K L B (F b) z = baseChangeActAlgHom K L A b z := by
    induction b using TensorProduct.inductionOn with
    | tmul c h =>
      induction z using TensorProduct.inductionOn with
      | tmul d y =>
        change baseChangeActAlgHom K L B (c ⊗ₜ[K] e h) (d ⊗ₜ[K] y) = _
        rw [baseChangeActAlgHom_tmul_tmul, baseChangeActAlgHom_tmul_tmul, e.map_smul]
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    | add p q hp hq =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hp, hq]
  have hperm : groupLikePermHom K L B (F.mapGroupLike g) = groupLikePermHom K L A g := by
    rw [groupLikePermHom_eq_iff]; intro f σ
    rw [BialgHom.val_mapGroupLike, ← (galoisSplitAlgEquiv K L).apply_symm_apply f,
      splitActAlgHom_apply_galoisSplit, hbc, ← splitActAlgHom_apply_galoisSplit,
      (galoisSplitAlgEquiv K L).apply_symm_apply, splitActAlgHom_groupLike_apply]
  rw [greitherPareigisSubgroup_def]; exact ⟨F.mapGroupLike g, hperm⟩

private theorem bialgHom_equivariant_of_groupLike {K L A B : Type*}
    [Field K] [Field L] [Algebra K L] [Ring A] [Bialgebra K A] [Ring B] [Bialgebra K B]
    (f : L ⊗[K] A →ₐc[L] L ⊗[K] B)
    (hspan : Submodule.span L (Set.range (GroupLike.val (R := L) (A := L ⊗[K] A))) = ⊤)
    (hgl : ∀ (τ : L ≃ₐ[K] L) (g : GroupLike L (L ⊗[K] A)), f (τ • g).val = τ • (f g.val))
    (τ : L ≃ₐ[K] L) (x : L ⊗[K] A) :
    f (TensorProduct.map τ.toLinearMap LinearMap.id x) =
      TensorProduct.map τ.toLinearMap LinearMap.id (f x) := by
  have hsm := (BialgHom.map_smul_iff_groupLike f hspan τ).mpr fun g ↦ by
    apply GroupLike.val_injective
    rw [TauCeti.ScalarAut.val_smul, BialgHom.val_mapGroupLike, BialgHom.val_mapGroupLike]
    exact hgl τ g
  rw [map_toLinearMap_id_eq_smul, map_toLinearMap_id_eq_smul]; exact hsm x

variable {K L H₁ H₂ : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [IsGalois K L]
  [Ring H₁] [HopfAlgebra K H₁] [Module H₁ L] [IsScalarTower K H₁ L]
  [Bialgebra.LeftModuleAlgebra K H₁ L] [IsFieldHopfGalois K L H₁]
  [Ring H₂] [HopfAlgebra K H₂] [Module H₂ L] [IsScalarTower K H₂ L]
  [Bialgebra.LeftModuleAlgebra K H₂ L] [IsFieldHopfGalois K L H₂]

omit [IsFieldHopfGalois K L H₁] [IsFieldHopfGalois K L H₂] in
/-- Every `FieldHopfGaloisEquiv` preserves `greitherPareigisSubgroup`. -/
theorem greitherPareigisSubgroup_eq_of_fieldHopfGaloisEquiv
    (e : FieldHopfGaloisEquiv K L H₁ H₂) :
    greitherPareigisSubgroup K L H₁ = greitherPareigisSubgroup K L H₂ :=
  le_antisymm (greitherPareigisSubgroup_le_of_fieldHopfGaloisEquiv e)
    (greitherPareigisSubgroup_le_of_fieldHopfGaloisEquiv e.symm)

/-- Construct a `FieldHopfGaloisEquiv K L H₁ H₂` from equality of Greither–Pareigis subgroups. -/
noncomputable def fieldHopfGaloisEquivOfSubgroupEq
    (hN : greitherPareigisSubgroup K L H₁ = greitherPareigisSubgroup K L H₂) :
    FieldHopfGaloisEquiv K L H₁ H₂ := by
  let ψ : GroupLike L (L ⊗[K] H₁) ≃* GroupLike L (L ⊗[K] H₂) :=
    (groupLikeMulEquivGreitherPareigisSubgroup K L H₁).trans
      ((MulEquiv.subgroupCongr hN).trans
        (groupLikeMulEquivGreitherPareigisSubgroup K L H₂).symm)
  have hψ_perm (g : GroupLike L (L ⊗[K] H₁)) :
      groupLikePermHom K L H₂ (ψ g) = groupLikePermHom K L H₁ g := by
    rw [← coe_groupLikeMulEquivGreitherPareigisSubgroup_apply,
      ← coe_groupLikeMulEquivGreitherPareigisSubgroup_apply]
    change ((groupLikeMulEquivGreitherPareigisSubgroup K L H₂
      ((groupLikeMulEquivGreitherPareigisSubgroup K L H₂).symm
        (MulEquiv.subgroupCongr hN
          (groupLikeMulEquivGreitherPareigisSubgroup K L H₁ g)))) : Equiv.Perm (L ≃ₐ[K] L)) = _
    rw [MulEquiv.apply_symm_apply]; rfl
  have hψ_smul (τ : L ≃ₐ[K] L) (g : GroupLike L (L ⊗[K] H₁)) : ψ (τ • g) = τ • ψ g := by
    apply groupLikePermHom_injective K L H₂
    rw [hψ_perm, groupLikePermHom_smul, groupLikePermHom_smul, hψ_perm]
  let F : L ⊗[K] H₁ ≃ₐc[L] L ⊗[K] H₂ :=
    (baseChangeGroupLikeBialgEquiv K L H₁).symm.trans
      ((MonoidAlgebra.domCongrBialgEquiv L L ψ).trans (baseChangeGroupLikeBialgEquiv K L H₂))
  have hF_gl (g : GroupLike L (L ⊗[K] H₁)) : F g.val = (ψ g).val := by
    have h1 : (baseChangeGroupLikeBialgEquiv K L H₁).symm g.val = MonoidAlgebra.single g 1 := by
      apply EquivLike.injective (baseChangeGroupLikeBialgEquiv K L H₁)
      rw [BialgEquiv.apply_symm_apply, baseChangeGroupLikeBialgEquiv_single, one_smul]
    change baseChangeGroupLikeBialgEquiv K L H₂
      (MonoidAlgebra.domCongr L L ψ ((baseChangeGroupLikeBialgEquiv K L H₁).symm g.val)) = _
    rw [h1, MonoidAlgebra.domCongr_single, baseChangeGroupLikeBialgEquiv_single, one_smul]
  have hF_symm_gl (g : GroupLike L (L ⊗[K] H₂)) : F.symm g.val = (ψ.symm g).val :=
    EquivLike.injective F (by rw [BialgEquiv.apply_symm_apply, hF_gl, MulEquiv.apply_symm_apply])
  have hF_eq := bialgHom_equivariant_of_groupLike F.toBialgHom
    (span_groupLike_baseChange_eq_top K L H₁) fun τ g ↦ by
      change F (τ • g).val = τ • (F g.val); rw [hF_gl, hψ_smul, hF_gl]; rfl
  have hF_symm_eq := bialgHom_equivariant_of_groupLike F.symm.toBialgHom
    (span_groupLike_baseChange_eq_top K L H₂) fun τ g ↦ by
      change F.symm (τ • g).val = τ • (F.symm g.val)
      have hψ_symm : ψ.symm (τ • g) = τ • ψ.symm g :=
        ψ.injective (by rw [MulEquiv.apply_symm_apply, hψ_smul, MulEquiv.apply_symm_apply])
      rw [hF_symm_gl, hψ_symm, hF_symm_gl]; rfl
  let φ : H₁ →ₐc[K] H₂ := F.toBialgHom.galoisDescend hF_eq
  let φ_inv : H₂ →ₐc[K] H₁ := F.symm.toBialgHom.galoisDescend hF_symm_eq
  have hleft : φ_inv.comp φ = BialgHom.id K H₁ := by
    ext h; apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap K L).injective
    change (1 : L) ⊗ₜ[K] φ_inv (φ h) = 1 ⊗ₜ[K] h
    rw [BialgHom.one_tmul_galoisDescend, BialgHom.one_tmul_galoisDescend]
    exact BialgEquiv.symm_apply_apply F (1 ⊗ₜ[K] h)
  have hright : φ.comp φ_inv = BialgHom.id K H₂ := by
    ext h; apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap K L).injective
    change (1 : L) ⊗ₜ[K] φ (φ_inv h) = 1 ⊗ₜ[K] h
    rw [BialgHom.one_tmul_galoisDescend, BialgHom.one_tmul_galoisDescend]
    exact BialgEquiv.apply_symm_apply F (1 ⊗ₜ[K] h)
  have hsplit_eq : (splitActAlgHom K L H₂).toLinearMap.comp F.toBialgHom.toLinearMap =
      (splitActAlgHom K L H₁).toLinearMap := by
    apply LinearMap.ext_on_range (span_groupLike_baseChange_eq_top K L H₁); intro g
    refine LinearMap.ext fun f ↦ funext fun σ ↦ ?_
    change splitActAlgHom K L H₂ (F g.val) f σ = splitActAlgHom K L H₁ g.val f σ
    rw [hF_gl, splitActAlgHom_groupLike_apply, splitActAlgHom_groupLike_apply, hψ_perm]
  refine { toBialgEquiv := BialgEquiv.ofBialgHom φ φ_inv hright hleft, map_smul' := fun h y ↦ ?_ }
  apply Algebra.TensorProduct.includeRight_injective (A := L) (algebraMap K L).injective
  apply (galoisSplitAlgEquiv K L).injective
  have hb : (1 : L) ⊗ₜ[K] φ h = F (1 ⊗ₜ[K] h) := BialgHom.one_tmul_galoisDescend _ hF_eq h
  have hsp := LinearMap.congr_fun (LinearMap.congr_fun hsplit_eq (1 ⊗ₜ[K] h))
    (galoisSplitAlgEquiv K L (1 ⊗ₜ[K] y))
  change galoisSplitAlgEquiv K L (1 ⊗ₜ[K] (φ h • y)) = galoisSplitAlgEquiv K L (1 ⊗ₜ[K] (h • y))
  have h1 : (1 : L) ⊗ₜ[K] (φ h • y) = baseChangeActAlgHom K L H₂ (1 ⊗ₜ[K] φ h) (1 ⊗ₜ[K] y) := by
    rw [baseChangeActAlgHom_tmul_tmul, one_mul]
  have h2 : (1 : L) ⊗ₜ[K] (h • y) = baseChangeActAlgHom K L H₁ (1 ⊗ₜ[K] h) (1 ⊗ₜ[K] y) := by
    rw [baseChangeActAlgHom_tmul_tmul, one_mul]
  rw [h1, h2, hb, ← splitActAlgHom_apply_galoisSplit, ← splitActAlgHom_apply_galoisSplit]
  exact hsp

/-- **Greither–Pareigis Classification Theorem**: two field Hopf–Galois structures `H₁` and `H₂` on
a finite Galois extension `L/K` are Hopf–Galois equivalent if and only if they have the same
Greither–Pareigis subgroup in `Equiv.Perm (L ≃ₐ[K] L)`. -/
theorem nonempty_fieldHopfGaloisEquiv_iff :
    Nonempty (FieldHopfGaloisEquiv K L H₁ H₂) ↔
      greitherPareigisSubgroup K L H₁ = greitherPareigisSubgroup K L H₂ :=
  ⟨fun ⟨e⟩ ↦ greitherPareigisSubgroup_eq_of_fieldHopfGaloisEquiv e,
    fun h ↦ ⟨fieldHopfGaloisEquivOfSubgroupEq h⟩⟩

end Classification

/-- Canonical `FieldHopfGaloisEquiv` from any field Hopf–Galois structure `H` on `L/K` to
`GreitherPareigisHopfAlgebra K L (greitherPareigisSubgroup K L H)`. -/
noncomputable def fieldHopfGaloisEquivGreitherPareigis (K L H : Type*)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L]
    [Bialgebra.LeftModuleAlgebra K H L] [IsFieldHopfGalois K L H] :
    FieldHopfGaloisEquiv K L H
      (GreitherPareigisHopfAlgebra K L (greitherPareigisSubgroup K L H)) :=
  fieldHopfGaloisEquivOfSubgroupEq
    (greitherPareigisSubgroup_greitherPareigisHopfAlgebra K L
      (greitherPareigisSubgroup K L H)).symm

/-! ### 4. Classical and Canonical Non-Classical Field Hopf–Galois Structures -/

section ClassicalAndCanonicalNonclassical

/-- The **classical Hopf algebra** `K[\mathrm{Gal}(L/K)]` of a field extension `L/K`, equipped with
the natural Galois-automorphism left module algebra action on `L`. -/
structure ClassicalHopfAlgebra (K L : Type*) [Field K] [Field L] [Algebra K L] where
  /-- Underlying element of the group algebra `MonoidAlgebra K (L ≃ₐ[K] L)`. -/
  val : MonoidAlgebra K (L ≃ₐ[K] L)

namespace ClassicalHopfAlgebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

@[ext] theorem ext {x y : ClassicalHopfAlgebra K L} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

theorem val_injective : Function.Injective (val (K := K) (L := L)) := fun _ _ ↦ ext

/-- Monomial constructor `MonoidAlgebra.single γ c` in `ClassicalHopfAlgebra K L`. -/
@[expose]
noncomputable def single (γ : L ≃ₐ[K] L) (c : K) : ClassicalHopfAlgebra K L :=
  ⟨MonoidAlgebra.single γ c⟩

@[simp, grind =]
theorem val_single (γ : L ≃ₐ[K] L) (c : K) : (single γ c).val = MonoidAlgebra.single γ c := rfl

noncomputable instance instZero : Zero (ClassicalHopfAlgebra K L) := ⟨⟨0⟩⟩
noncomputable instance instOne : One (ClassicalHopfAlgebra K L) := ⟨⟨1⟩⟩
noncomputable instance instAdd : Add (ClassicalHopfAlgebra K L) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
noncomputable instance instNeg : Neg (ClassicalHopfAlgebra K L) := ⟨fun x ↦ ⟨-x.val⟩⟩
noncomputable instance instSub : Sub (ClassicalHopfAlgebra K L) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
noncomputable instance instMul : Mul (ClassicalHopfAlgebra K L) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
noncomputable instance instNSmul : SMul ℕ (ClassicalHopfAlgebra K L) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
noncomputable instance instZSmul : SMul ℤ (ClassicalHopfAlgebra K L) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
noncomputable instance instNPow : Pow (ClassicalHopfAlgebra K L) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩
noncomputable instance instNatCast : NatCast (ClassicalHopfAlgebra K L) := ⟨fun n ↦ ⟨n⟩⟩
noncomputable instance instIntCast : IntCast (ClassicalHopfAlgebra K L) := ⟨fun n ↦ ⟨n⟩⟩

noncomputable instance instRing : Ring (ClassicalHopfAlgebra K L) :=
  val_injective.ring val (by rfl) (by rfl) (by intro _ _; rfl) (by intro _ _; rfl) (by intro _; rfl)
    (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl) (by intro _ _; rfl)
    (by intro _; rfl) (by intro _; rfl)

noncomputable instance instAlgebra : Algebra K (ClassicalHopfAlgebra K L) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap K (MonoidAlgebra K (L ≃ₐ[K] L)) c⟩
      map_one' := ext (map_one _)
      map_mul' := fun _ _ ↦ ext (map_mul _ _ _)
      map_zero' := ext (map_zero _)
      map_add' := fun _ _ ↦ ext (map_add _ _ _) }
  commutes' c x := ext (Algebra.commutes c x.val)
  smul c x := ⟨c • x.val⟩
  smul_def' c x := ext (Algebra.smul_def c x.val)

variable (K L) in
/-- Underlying `K`-algebra equivalence
`ClassicalHopfAlgebra K L ≃ₐ[K] MonoidAlgebra K (L ≃ₐ[K] L)`. -/
@[expose]
def toMonoidAlgebraAlgEquiv : ClassicalHopfAlgebra K L ≃ₐ[K] MonoidAlgebra K (L ≃ₐ[K] L) where
  toFun := val; invFun x := ⟨x⟩; left_inv x := by cases x; rfl
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Comultiplication $K$-algebra homomorphism on `ClassicalHopfAlgebra K L`. -/
noncomputable def classicalComulAlgHom :
    ClassicalHopfAlgebra K L →ₐ[K] ClassicalHopfAlgebra K L ⊗[K] ClassicalHopfAlgebra K L :=
  (Algebra.TensorProduct.congr (toMonoidAlgebraAlgEquiv K L).symm
    (toMonoidAlgebraAlgEquiv K L).symm).toAlgHom.comp
    ((Bialgebra.comulAlgHom K (MonoidAlgebra K (L ≃ₐ[K] L))).comp
      (toMonoidAlgebraAlgEquiv K L).toAlgHom)

/-- Counit $K$-algebra homomorphism `ClassicalHopfAlgebra K L →ₐ[K] K`. -/
noncomputable def classicalCounitAlgHom : ClassicalHopfAlgebra K L →ₐ[K] K :=
  (Bialgebra.counitAlgHom K (MonoidAlgebra K (L ≃ₐ[K] L))).comp
    (toMonoidAlgebraAlgEquiv K L).toAlgHom

private theorem single_eq_smul_single_one (γ : L ≃ₐ[K] L) (c : K) :
    single γ c = c • single γ 1 :=
  ext (by change MonoidAlgebra.single γ c = c • MonoidAlgebra.single γ 1; simp)

private theorem classicalComul_single (γ : L ≃ₐ[K] L) (c : K) :
    classicalComulAlgHom (single γ c) = single γ c ⊗ₜ[K] single γ 1 := by
  rw [single_eq_smul_single_one γ c, map_smul, ← TensorProduct.smul_tmul']; congr 1
  change Algebra.TensorProduct.congr (toMonoidAlgebraAlgEquiv K L).symm
    (toMonoidAlgebraAlgEquiv K L).symm (Coalgebra.comul (MonoidAlgebra.single γ (1 : K))) = _
  rw [monoidAlgebra_comul_single_eq, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]; rfl

private theorem classicalCounit_single (γ : L ≃ₐ[K] L) (c : K) :
    classicalCounitAlgHom (single γ c) = c := by
  change Coalgebra.counit (R := K) (MonoidAlgebra.single γ c) = c
  rw [MonoidAlgebra.counit_single, CommSemiring.counit_apply]

@[elab_as_elim]
private theorem induction_on {P : ClassicalHopfAlgebra K L → Prop} (x : ClassicalHopfAlgebra K L)
    (zero : P 0) (add : ∀ u v, P u → P v → P (u + v)) (single : ∀ γ c, P (single γ c)) : P x := by
  rw [show x = ⟨x.val⟩ by cases x; rfl]
  induction x.val using MonoidAlgebra.induction_linear with
  | zero => exact zero | add u v hu hv => exact add ⟨u⟩ ⟨v⟩ hu hv | single γ c => exact single γ c

noncomputable instance instCoalgebraStruct : CoalgebraStruct K (ClassicalHopfAlgebra K L) where
  comul := classicalComulAlgHom.toLinearMap; counit := classicalCounitAlgHom.toLinearMap

noncomputable instance instCoalgebra : Coalgebra K (ClassicalHopfAlgebra K L) where
  coassoc := LinearMap.ext fun x ↦ by
    induction x using induction_on with
    | zero => simp | add u v hu hv => simp only [map_add, hu, hv]
    | single γ c =>
      change TensorProduct.assoc K _ _ _
        (classicalComulAlgHom.toLinearMap.rTensor _ (classicalComulAlgHom (single γ c))) =
        classicalComulAlgHom.toLinearMap.lTensor _ (classicalComulAlgHom (single γ c))
      rw [classicalComul_single, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, classicalComul_single,
        classicalComul_single, TensorProduct.assoc_tmul]
  rTensor_counit_comp_comul := LinearMap.ext fun x ↦ by
    induction x using induction_on with
    | zero => simp | add u v hu hv => simp only [map_add, hu, hv]
    | single γ c =>
      change classicalCounitAlgHom.toLinearMap.rTensor _ (classicalComulAlgHom (single γ c)) =
        (1 : K) ⊗ₜ[K] single γ c
      rw [classicalComul_single, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        classicalCounit_single, single_eq_smul_single_one γ c, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  lTensor_counit_comp_comul := LinearMap.ext fun x ↦ by
    induction x using induction_on with
    | zero => simp | add u v hu hv => simp only [map_add, hu, hv]
    | single γ c =>
      change classicalCounitAlgHom.toLinearMap.lTensor _ (classicalComulAlgHom (single γ c)) =
        single γ c ⊗ₜ[K] (1 : K)
      rw [classicalComul_single, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        classicalCounit_single]

noncomputable instance instBialgebra : Bialgebra K (ClassicalHopfAlgebra K L) where
  counit_one := by change classicalCounitAlgHom 1 = 1; exact map_one classicalCounitAlgHom
  mul_compr₂_counit := by ext x y; exact map_mul classicalCounitAlgHom x y
  comul_one := by change classicalComulAlgHom 1 = 1; exact map_one classicalComulAlgHom
  mul_compr₂_comul := by ext x y; exact map_mul classicalComulAlgHom x y

/-- Antipode $K$-linear map on `ClassicalHopfAlgebra K L`. -/
noncomputable def classicalAntipode :
    ClassicalHopfAlgebra K L →ₗ[K] ClassicalHopfAlgebra K L :=
  (toMonoidAlgebraAlgEquiv K L).symm.toLinearEquiv.toLinearMap.comp
    ((HopfAlgebra.antipode K).comp (toMonoidAlgebraAlgEquiv K L).toLinearEquiv.toLinearMap)

private theorem classicalAntipode_single (γ : L ≃ₐ[K] L) (c : K) :
    classicalAntipode (single γ c) = single γ⁻¹ c := by
  change (toMonoidAlgebraAlgEquiv K L).symm
    (HopfAlgebra.antipode K (MonoidAlgebra.single γ c)) = _
  rw [MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply]; rfl

noncomputable instance instHopfAlgebraStruct : HopfAlgebraStruct K (ClassicalHopfAlgebra K L) where
  antipode := classicalAntipode

noncomputable instance instHopfAlgebra : HopfAlgebra K (ClassicalHopfAlgebra K L) where
  mul_antipode_rTensor_comul := LinearMap.ext fun x ↦ by
    induction x using induction_on with
    | zero => simp | add u v hu hv => simp only [map_add, hu, hv]
    | single γ c =>
      change LinearMap.mul' K _ (classicalAntipode.rTensor _ (classicalComulAlgHom (single γ c))) =
        algebraMap K (ClassicalHopfAlgebra K L) (classicalCounitAlgHom (single γ c))
      rw [classicalComul_single, LinearMap.rTensor_tmul, classicalAntipode_single,
        classicalCounit_single, LinearMap.mul'_apply]; apply ext
      change MonoidAlgebra.single γ⁻¹ c * MonoidAlgebra.single γ 1 = algebraMap K _ c
      rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, Algebra.algebraMap_eq_smul_one,
        MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]
  mul_antipode_lTensor_comul := LinearMap.ext fun x ↦ by
    induction x using induction_on with
    | zero => simp | add u v hu hv => simp only [map_add, hu, hv]
    | single γ c =>
      change LinearMap.mul' K _ (classicalAntipode.lTensor _ (classicalComulAlgHom (single γ c))) =
        algebraMap K (ClassicalHopfAlgebra K L) (classicalCounitAlgHom (single γ c))
      rw [classicalComul_single, LinearMap.lTensor_tmul, classicalAntipode_single,
        classicalCounit_single, LinearMap.mul'_apply]; apply ext
      change MonoidAlgebra.single γ c * MonoidAlgebra.single γ⁻¹ 1 = algebraMap K _ c
      rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, Algebra.algebraMap_eq_smul_one,
        MonoidAlgebra.one_def, MonoidAlgebra.smul_single', mul_one]

variable (K L) in
/-- Canonical `K`-bialgebra equivalence
`ClassicalHopfAlgebra K L ≃ₐc[K] MonoidAlgebra K (L ≃ₐ[K] L)`. -/
noncomputable def toMonoidAlgebraBialgEquiv :
    ClassicalHopfAlgebra K L ≃ₐc[K] MonoidAlgebra K (L ≃ₐ[K] L) :=
  BialgEquiv.ofAlgEquiv (toMonoidAlgebraAlgEquiv K L) (by ext; rfl) <| AlgHom.ext fun x ↦ by
    induction x using induction_on with
    | zero => simp | add u v hu hv => simp only [map_add, hu, hv]
    | single γ c =>
      change Algebra.TensorProduct.map (toMonoidAlgebraAlgEquiv K L).toAlgHom
          (toMonoidAlgebraAlgEquiv K L).toAlgHom (classicalComulAlgHom (single γ c)) =
        Coalgebra.comul (MonoidAlgebra.single γ c)
      rw [classicalComul_single, Algebra.TensorProduct.map_tmul, monoidAlgebra_comul_single_eq]; rfl

/-- Natural Galois action representation `MonoidAlgebra K (L ≃ₐ[K] L) →ₐ[K] (L →ₗ[K] L)`. -/
noncomputable def classicalRepAlgHom : MonoidAlgebra K (L ≃ₐ[K] L) →ₐ[K] (L →ₗ[K] L) :=
  MonoidAlgebra.lift K (L →ₗ[K] L) (L ≃ₐ[K] L)
    { toFun := fun γ ↦ γ.toLinearMap, map_one' := LinearMap.ext fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }

noncomputable instance instModule : Module (ClassicalHopfAlgebra K L) L where
  smul x y := classicalRepAlgHom x.val y
  one_smul := by intro y; change classicalRepAlgHom 1 y = y; rw [map_one, one_apply_eq_self]
  mul_smul := by intro x₁ x₂ y; change classicalRepAlgHom (x₁.val * x₂.val) y = _; rw [map_mul]; rfl
  smul_zero := by intro x; exact map_zero (classicalRepAlgHom x.val)
  smul_add := by intro x y₁ y₂; exact map_add (classicalRepAlgHom x.val) y₁ y₂
  add_smul := by intro x₁ x₂ y; change classicalRepAlgHom (x₁.val + x₂.val) y = _; rw [map_add]; rfl
  zero_smul := by intro y; change classicalRepAlgHom 0 y = 0; rw [map_zero]; rfl

@[simp, grind =]
theorem single_smul (γ : L ≃ₐ[K] L) (c : K) (y : L) : single γ c • y = c • γ y := by
  change classicalRepAlgHom (MonoidAlgebra.single γ c) y = _
  rw [classicalRepAlgHom, MonoidAlgebra.lift_single]; rfl

instance instIsScalarTower : IsScalarTower K (ClassicalHopfAlgebra K L) L where
  smul_assoc c x y := by
    change classicalRepAlgHom (c • x.val) y = c • classicalRepAlgHom x.val y
    rw [map_smul, LinearMap.smul_apply]

instance instLeftModuleAlgebra : Bialgebra.LeftModuleAlgebra K (ClassicalHopfAlgebra K L) L where
  smul_one_eq x := by
    induction x using induction_on with
    | zero => simp
    | add u v hu hv => rw [add_smul, map_add, add_smul, hu, hv]
    | single γ c =>
      rw [single_smul, map_one]
      change c • (1 : L) = classicalCounitAlgHom (single γ c) • (1 : L)
      rw [classicalCounit_single]
  smul_mul_eq x a b := by
    induction x using induction_on with
    | zero => simp
    | add u v hu hv =>
      rw [add_smul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hu, hv]
    | single γ c =>
      rw [single_smul, map_mul]
      change c • (γ a * γ b) =
        Bialgebra.actMulLinearMap K _ L (classicalComulAlgHom (single γ c)) a b
      rw [classicalComul_single, Bialgebra.actMulLinearMap_tmul, single_smul, single_smul, one_smul,
        smul_mul_assoc]

private theorem splitActAlgHom_one_tmul_single [FiniteDimensional K L] [IsGalois K L]
    (γ : L ≃ₐ[K] L) (f : (L ≃ₐ[K] L) → L) (σ : L ≃ₐ[K] L) :
    splitActAlgHom K L (ClassicalHopfAlgebra K L) (1 ⊗ₜ[K] single γ 1) f σ =
      f ((Equiv.Perm.rightRegularHom (L ≃ₐ[K] L) γ).symm σ) := by
  let z := (galoisSplitAlgEquiv K L).symm f
  have hf : f = galoisSplitAlgEquiv K L z := ((galoisSplitAlgEquiv K L).apply_symm_apply f).symm
  have hsymm : (Equiv.Perm.rightRegularHom (L ≃ₐ[K] L) γ).symm σ = σ * γ :=
    (Equiv.Perm.rightRegularHom (L ≃ₐ[K] L) γ).injective (by simp)
  rw [hf, splitActAlgHom_apply_galoisSplit, hsymm]
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    rw [baseChangeActAlgHom_tmul_tmul, one_mul, single_smul, one_smul,
      galoisSplitAlgEquiv_tmul_apply, galoisSplitAlgEquiv_tmul_apply, AlgEquiv.mul_apply]
  | add u v hu hv => rw [map_add, map_add, Pi.add_apply, hu, hv, map_add, Pi.add_apply]

/-- `ClassicalHopfAlgebra K L` defines a field Hopf–Galois structure on any finite Galois extension
`L/K`. -/
instance instIsFieldHopfGalois [FiniteDimensional K L] [IsGalois K L] :
    IsFieldHopfGalois K L (ClassicalHopfAlgebra K L) := by
  classical
  let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
  rw [isFieldHopfGalois_iff_bijective_splitEvalMap_one]
  let eLinK : ClassicalHopfAlgebra K L ≃ₗ[K] ((L ≃ₐ[K] L) → K) :=
    (toMonoidAlgebraAlgEquiv K L).toLinearEquiv.trans
      ((MonoidAlgebra.coeffLinearEquiv K).trans (Finsupp.linearEquivFunOnFinite K K (L ≃ₐ[K] L)))
  let eLinL : L ⊗[K] ClassicalHopfAlgebra K L ≃ₗ[L] ((L ≃ₐ[K] L) → L) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) eLinK).trans
      (TensorProduct.piScalarRight K L L (L ≃ₐ[K] L))
  let _ : FiniteDimensional L (L ⊗[K] ClassicalHopfAlgebra K L) :=
    LinearEquiv.finiteDimensional eLinL.symm
  have hsurj : Function.Surjective (splitEvalMap K L (ClassicalHopfAlgebra K L) 1) := fun v ↦ by
    refine ⟨∑ ρ : L ≃ₐ[K] L, v ρ • ((1 : L) ⊗ₜ[K] single ρ 1), ?_⟩
    rw [map_sum]; ext τ; rw [Finset.sum_apply]
    have hsingle (ρ : L ≃ₐ[K] L) :
        splitEvalMap K L (ClassicalHopfAlgebra K L) 1 (1 ⊗ₜ[K] single ρ 1) = Pi.single ρ 1 := by
      ext σ; rw [splitEvalMap_apply, splitActAlgHom_one_tmul_single]
      have hsymm : (Equiv.Perm.rightRegularHom (L ≃ₐ[K] L) ρ).symm 1 = ρ :=
        (Equiv.Perm.rightRegularHom (L ≃ₐ[K] L) ρ).injective (by simp)
      rw [hsymm]; by_cases hσ : σ = ρ <;> simp [hσ]
    simp only [map_smul, hsingle, Pi.smul_apply]
    rw [Finset.sum_eq_single τ
      (fun ρ _ hρ ↦ by simp [Pi.single_eq_of_ne (Ne.symm hρ)]) (by simp)]
    simp
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eLinL.finrank_eq).mpr hsurj,
    hsurj⟩

end ClassicalHopfAlgebra

/-- The Greither–Pareigis subgroup of `ClassicalHopfAlgebra K L` is
`PaperLib.Equiv.Perm.rightRegularSubgroup (L ≃ₐ[K] L)`. -/
@[simp, grind =]
theorem greitherPareigisSubgroup_classicalHopfAlgebra (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    greitherPareigisSubgroup K L (ClassicalHopfAlgebra K L) =
      Equiv.Perm.rightRegularSubgroup (L ≃ₐ[K] L) := by
  symm
  refine Equiv.Perm.IsGreitherPareigisSubgroup.eq_of_le ?_
  rintro _ ⟨γ, rfl⟩
  have hglK : IsGroupLikeElem K (ClassicalHopfAlgebra.single (K := K) γ 1) :=
    ⟨ClassicalHopfAlgebra.classicalCounit_single γ 1,
      ClassicalHopfAlgebra.classicalComul_single γ 1⟩
  have hgl : IsGroupLikeElem L ((1 : L) ⊗ₜ[K] ClassicalHopfAlgebra.single γ 1) := by
    refine ⟨?_, ?_⟩
    · rw [TensorProduct.counit_tmul, CommSemiring.counit_apply, hglK.counit_eq_one,
        Algebra.smul_def, map_one, mul_one]
    · rw [TauCeti.Coalgebra.baseChange_comul_tmul, hglK.comul_eq_tmul_self]; simp
  let g : GroupLike L (L ⊗[K] ClassicalHopfAlgebra K L) :=
    ⟨1 ⊗ₜ[K] ClassicalHopfAlgebra.single γ 1, hgl⟩
  have hperm : groupLikePermHom K L (ClassicalHopfAlgebra K L) g =
      Equiv.Perm.rightRegularHom (L ≃ₐ[K] L) γ := by
    rw [groupLikePermHom_eq_iff]; intro f σ
    exact ClassicalHopfAlgebra.splitActAlgHom_one_tmul_single γ f σ
  rw [greitherPareigisSubgroup_def]; exact ⟨g, hperm⟩

section ClassicalPredicate

variable (K L H : Type*) [Field K] [Field L] [Algebra K L] [Ring H] [HopfAlgebra K H]
  [Module H L] [IsScalarTower K H L] [Bialgebra.LeftModuleAlgebra K H L]

/-- A field Hopf–Galois structure `H` on `L/K` is **classical** if it is Hopf–Galois equivalent to
`ClassicalHopfAlgebra K L`. -/
def IsClassicalFieldHopfGalois : Prop :=
  Nonempty (FieldHopfGaloisEquiv K L H (ClassicalHopfAlgebra K L))

theorem isClassicalFieldHopfGalois_def :
    IsClassicalFieldHopfGalois K L H =
      Nonempty (FieldHopfGaloisEquiv K L H (ClassicalHopfAlgebra K L)) := by
  rw [IsClassicalFieldHopfGalois]

variable {K L H} in
@[simp, grind =]
theorem isClassicalFieldHopfGalois_iff :
    IsClassicalFieldHopfGalois K L H ↔
      Nonempty (FieldHopfGaloisEquiv K L H (ClassicalHopfAlgebra K L)) := by
  rw [isClassicalFieldHopfGalois_def]

theorem isClassicalFieldHopfGalois_classicalHopfAlgebra :
    IsClassicalFieldHopfGalois K L (ClassicalHopfAlgebra K L) :=
  isClassicalFieldHopfGalois_iff.mpr ⟨FieldHopfGaloisEquiv.refl K L (ClassicalHopfAlgebra K L)⟩

end ClassicalPredicate

section CanonicalNonclassical

variable (K L H : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Ring H] [HopfAlgebra K H] [Module H L] [IsScalarTower K H L] [Bialgebra.LeftModuleAlgebra K H L]

variable {K L H} in
/-- A field Hopf–Galois structure `H` on `L/K` is classical if and only if its Greither–Pareigis
subgroup is `PaperLib.Equiv.Perm.rightRegularSubgroup (L ≃ₐ[K] L)`. -/
theorem isClassicalFieldHopfGalois_iff_greitherPareigisSubgroup [IsFieldHopfGalois K L H] :
    IsClassicalFieldHopfGalois K L H ↔
      greitherPareigisSubgroup K L H = Equiv.Perm.rightRegularSubgroup (L ≃ₐ[K] L) := by
  rw [isClassicalFieldHopfGalois_iff, nonempty_fieldHopfGaloisEquiv_iff,
    greitherPareigisSubgroup_classicalHopfAlgebra]

/-- The **canonical non-classical Hopf algebra** `(L[N_{\mathrm{left}}(G)])^G` on a finite Galois
extension `L/K`, obtained by Greither–Pareigis descent from
`PaperLib.Equiv.Perm.leftRegularSubgroup`. -/
abbrev CanonicalNonclassicalHopfAlgebra : Type _ :=
  GreitherPareigisHopfAlgebra K L (Equiv.Perm.leftRegularSubgroup (L ≃ₐ[K] L))

/-- The Greither–Pareigis subgroup of `CanonicalNonclassicalHopfAlgebra K L` is
`PaperLib.Equiv.Perm.leftRegularSubgroup (L ≃ₐ[K] L)`. -/
@[grind =]
theorem greitherPareigisSubgroup_canonicalNonclassicalHopfAlgebra :
    greitherPareigisSubgroup K L (CanonicalNonclassicalHopfAlgebra K L) =
      Equiv.Perm.leftRegularSubgroup (L ≃ₐ[K] L) :=
  greitherPareigisSubgroup_greitherPareigisHopfAlgebra K L
    (Equiv.Perm.leftRegularSubgroup (L ≃ₐ[K] L))

/-- A field Hopf–Galois structure `H` on `L/K` is **canonical non-classical** if it is Hopf–Galois
equivalent to `CanonicalNonclassicalHopfAlgebra K L`. -/
def IsCanonicalNonclassicalFieldHopfGalois : Prop :=
  Nonempty (FieldHopfGaloisEquiv K L H (CanonicalNonclassicalHopfAlgebra K L))

theorem isCanonicalNonclassicalFieldHopfGalois_def :
    IsCanonicalNonclassicalFieldHopfGalois K L H =
      Nonempty (FieldHopfGaloisEquiv K L H (CanonicalNonclassicalHopfAlgebra K L)) := by
  rw [IsCanonicalNonclassicalFieldHopfGalois]

variable {K L H} in
@[simp, grind =]
theorem isCanonicalNonclassicalFieldHopfGalois_iff :
    IsCanonicalNonclassicalFieldHopfGalois K L H ↔
      Nonempty (FieldHopfGaloisEquiv K L H (CanonicalNonclassicalHopfAlgebra K L)) := by
  rw [isCanonicalNonclassicalFieldHopfGalois_def]

theorem isCanonicalNonclassicalFieldHopfGalois_canonicalNonclassical :
    IsCanonicalNonclassicalFieldHopfGalois K L (CanonicalNonclassicalHopfAlgebra K L) :=
  isCanonicalNonclassicalFieldHopfGalois_iff.mpr
    ⟨FieldHopfGaloisEquiv.refl K L (CanonicalNonclassicalHopfAlgebra K L)⟩

variable {K L H} in
/-- A field Hopf–Galois structure `H` on `L/K` is canonical non-classical if and only if its
Greither–Pareigis subgroup is `PaperLib.Equiv.Perm.leftRegularSubgroup (L ≃ₐ[K] L)`. -/
theorem isCanonicalNonclassicalFieldHopfGalois_iff_greitherPareigisSubgroup
    [IsFieldHopfGalois K L H] :
    IsCanonicalNonclassicalFieldHopfGalois K L H ↔
      greitherPareigisSubgroup K L H = Equiv.Perm.leftRegularSubgroup (L ≃ₐ[K] L) := by
  rw [isCanonicalNonclassicalFieldHopfGalois_iff, nonempty_fieldHopfGaloisEquiv_iff,
    greitherPareigisSubgroup_canonicalNonclassicalHopfAlgebra]

/-- `CanonicalNonclassicalHopfAlgebra K L` is classical if and only if `L ≃ₐ[K] L` is abelian. -/
theorem isClassicalFieldHopfGalois_canonicalNonclassical_iff_comm :
    IsClassicalFieldHopfGalois K L (CanonicalNonclassicalHopfAlgebra K L) ↔
      Std.Commutative (· * · : (L ≃ₐ[K] L) → (L ≃ₐ[K] L) → (L ≃ₐ[K] L)) := by
  rw [isClassicalFieldHopfGalois_iff_greitherPareigisSubgroup,
    greitherPareigisSubgroup_canonicalNonclassicalHopfAlgebra,
    Equiv.Perm.leftRegularSubgroup_eq_rightRegularSubgroup_iff]

/-- Whenever `L ≃ₐ[K] L` is non-abelian, `CanonicalNonclassicalHopfAlgebra K L` is genuinely
non-classical (not Hopf–Galois equivalent to `ClassicalHopfAlgebra K L`). -/
theorem not_isClassicalFieldHopfGalois_canonicalNonclassical_of_not_comm
    (hnc : ¬ Std.Commutative (· * · : (L ≃ₐ[K] L) → (L ≃ₐ[K] L) → (L ≃ₐ[K] L))) :
    ¬ IsClassicalFieldHopfGalois K L (CanonicalNonclassicalHopfAlgebra K L) :=
  mt (isClassicalFieldHopfGalois_canonicalNonclassical_iff_comm K L).mp hnc

end CanonicalNonclassical

end ClassicalAndCanonicalNonclassical

end HopfAlgebra

end PaperLib
