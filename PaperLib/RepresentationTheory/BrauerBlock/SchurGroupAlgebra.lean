module

public import PaperLib.RepresentationTheory.BrauerBlock.SchurSplit
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
public import TauCeti.RingTheory.TensorProduct.MonoidAlgebra

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RepresentationTheory.Symmetric.Specht.Completeness

/-!
# Schur-Split Group Algebras, Character Orthonormality, and Split Block Idempotents

Specializes central field-extension permanence from `SchurSplit` to group algebras via
`MonoidAlgebra.tensorCommAlgEquivL : L ⊗[k] k[G] ≃ₐ[L] L[G]` and establishes split character
orthonormality, degree-square sums, and explicit central block idempotents over splitting fields.

## Main declarations

* `MonoidAlgebra.baseChangeModule`, `MonoidAlgebra.baseChangeMap`,
  `MonoidAlgebra.isSchurSplit_of_extension`, `MonoidAlgebra.map_jacobson_eq`,
  `MonoidAlgebra.isProjectiveCover_baseChange`, `MonoidAlgebra.centralIdempotentsMapOrderIso`.
* `TauCeti.ClassFunction.characterPairing_ofCharacter_orthonormal_of_isSchurSplit`,
  `TauCeti.Representation.sum_finrank_sq_eq_card_of_isSchurSplit`,
  `TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent_of_isSchurSplit`,
  `TauCeti.Representation.isBlockIdempotent_primitiveCentralIdempotent_of_isSchurSplit`,
  `TauCeti.Representation.completeOrthogonalIdempotents_primitiveCentralIdempotent_of_isSchurSplit`.
-/

public section

open scoped MonoidAlgebra Pointwise TensorProduct

universe u u' v w w'

/-! ### 1. Group-Algebra Scalar Extension and Schur-Split Permanence -/

namespace MonoidAlgebra

section BaseChangeModule
variable {k : Type u} {L : Type u'} {G : Type v} [CommRing k] [CommRing L] [Algebra k L] [Monoid G]

variable (L) in
/-- Scalar extension of a left $k[G]$-module $M$ to a left $L[G]$-module $L \otimes_k M$. -/
noncomputable instance baseChangeModule (M : Type w) [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] : Module L[G] (L ⊗[k] M) :=
  let _ : Module (L ⊗[k] k[G]) (L ⊗[k] M) := TauCeti.CentralBaseChange.module k L k[G] M
  Module.compHom (L ⊗[k] M) (tensorCommAlgEquivL k L G).symm.toRingHom

attribute [local instance low] TauCeti.CentralBaseChange.module

@[simp, grind =]
theorem single_smul_tmul {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (g : G) (c d : L) (m : M) :
    (single g c : L[G]) • (d ⊗ₜ[k] m) = (c * d) ⊗ₜ[k] (single g (1 : k) • m) := by
  change (tensorCommAlgEquivL k L G).symm (single g c) • (d ⊗ₜ[k] m) = _
  rw [tensorCommAlgEquivL_symm_single, TauCeti.CentralBaseChange.tmul_smul_tmul]

instance isScalarTower_baseChangeModule (M : Type w) [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] : IsScalarTower L L[G] (L ⊗[k] M) :=
  IsScalarTower.of_algebraMap_smul fun c z ↦ by
    change (tensorCommAlgEquivL k L G).symm (algebraMap L L[G] c) • z = c • z
    rw [(tensorCommAlgEquivL k L G).symm.commutes c]
    exact algebraMap_smul (L ⊗[k] k[G]) c z

instance smulCommClass_baseChangeModule (M : Type w) [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] : SMulCommClass L[G] L (L ⊗[k] M) where
  smul_comm x c z := by
    change (tensorCommAlgEquivL k L G).symm x • (c • z) =
      c • ((tensorCommAlgEquivL k L G).symm x • z)
    exact smul_comm _ c z

variable (L) in
/-- Scalar extension of a $k[G]$-linear map $f : M \to N$ to an $L[G]$-linear map. -/
noncomputable def baseChangeMap {M : Type w} {N : Type w'} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N] (f : M →ₗ[k[G]] N) : L ⊗[k] M →ₗ[L[G]] L ⊗[k] N where
  toFun := TauCeti.CentralBaseChange.map (A := k) L f
  map_add' := map_add _
  map_smul' x z := (TauCeti.CentralBaseChange.map (A := k) L f).map_smul
    ((tensorCommAlgEquivL k L G).symm x) z

@[simp, grind =]
theorem baseChangeMap_tmul {M : Type w} {N : Type w'} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N] (f : M →ₗ[k[G]] N) (c : L) (m : M) :
    baseChangeMap L f (c ⊗ₜ[k] m) = c ⊗ₜ[k] f m :=
  TauCeti.CentralBaseChange.map_tmul f c m

variable (L) in
/-- Scalar extension of a $k[G]$-linear equivalence $e : M \simeq N$ to an $L[G]$-linear one. -/
noncomputable def baseChangeCongr {M : Type w} {N : Type w'} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N] (e : M ≃ₗ[k[G]] N) : L ⊗[k] M ≃ₗ[L[G]] L ⊗[k] N :=
  LinearEquiv.ofLinearMap (baseChangeMap L e.toLinearMap) (baseChangeMap L e.symm.toLinearMap)
    (LinearMap.ext fun z ↦ by induction z using TensorProduct.inductionOn <;> simp_all)
    (LinearMap.ext fun z ↦ by induction z using TensorProduct.inductionOn <;> simp_all)

@[simp, grind =]
theorem baseChangeCongr_tmul {M : Type w} {N : Type w'} [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N] [Module k[G] N]
    [IsScalarTower k k[G] N] (e : M ≃ₗ[k[G]] N) (c : L) (m : M) :
    baseChangeCongr L e (c ⊗ₜ[k] m) = c ⊗ₜ[k] e m :=
  baseChangeMap_tmul e.toLinearMap c m

private theorem tensorCommAlgEquivL_smul {M : Type w} [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] (u : L ⊗[k] k[G]) (z : L ⊗[k] M) :
    (tensorCommAlgEquivL k L G u) • z = u • z := by
  change (tensorCommAlgEquivL k L G).symm (tensorCommAlgEquivL k L G u) • z = u • z
  rw [AlgEquiv.symm_apply_apply]

private noncomputable def baseChangeSubmoduleOrderIso (M : Type w) [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] :
    Submodule (L ⊗[k] k[G]) (L ⊗[k] M) ≃o Submodule L[G] (L ⊗[k] M) where
  toFun U :=
    { carrier := U, add_mem' := U.add_mem, zero_mem' := U.zero_mem,
      smul_mem' := fun x _ ↦ U.smul_mem ((tensorCommAlgEquivL k L G).symm x) }
  invFun W :=
    { carrier := W, add_mem' := W.add_mem, zero_mem' := W.zero_mem,
      smul_mem' := fun u z hz ↦ tensorCommAlgEquivL_smul u z ▸ W.smul_mem _ hz }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private noncomputable def linearEquivOfCentralBaseChange {M : Type w} {N : Type w'} [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M] [AddCommGroup N] [Module k N]
    [Module k[G] N] [IsScalarTower k k[G] N] :
    ((L ⊗[k] M) ≃ₗ[L ⊗[k] k[G]] (L ⊗[k] N)) ≃ ((L ⊗[k] M) ≃ₗ[L[G]] (L ⊗[k] N)) where
  toFun e :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := map_add e, map_smul' := fun x z ↦ by
        rw [RingHom.id_apply]
        exact e.map_smul ((tensorCommAlgEquivL k L G).symm x) z }
  invFun e :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := map_add e, map_smul' := fun u z ↦ by
        rw [RingHom.id_apply, ← tensorCommAlgEquivL_smul, ← tensorCommAlgEquivL_smul]
        exact e.map_smul (tensorCommAlgEquivL k L G u) z }
  left_inv _ := rfl
  right_inv _ := rfl

private theorem tensorCommAlgEquivL_includeRight (x : k[G]) :
    tensorCommAlgEquivL k L G ((Algebra.TensorProduct.includeRight : k[G] →ₐ[k] L ⊗[k] k[G]) x) =
      mapRingHom G (algebraMap k L) x := by
  ext g
  simp [Algebra.TensorProduct.includeRight_apply, tensorCommAlgEquivL_tmul, coeff_mapAlgHom,
    coeff_mapRingHom]

end BaseChangeModule
end MonoidAlgebra

/-! ### Permanence of `k[G]` → `L[G]` across Field Extensions -/

private theorem exists_quotient_linearEquiv {R : Type*} [Ring R] (S : Type*) [AddCommGroup S]
    [Module R S] [IsSimpleModule R S] :
    ∃ (𝔪 : Ideal R) (_ : IsSimpleModule R (R ⧸ 𝔪)), Nonempty ((R ⧸ 𝔪) ≃ₗ[R] S) := by
  have := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  let φ : R →ₗ[R] S := LinearMap.toSpanSingleton R S s
  have hsurj : Function.Surjective φ := LinearMap.range_eq_top.mp <|
    (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hbot ↦ hs <| by
      have h1 := LinearMap.mem_range_self φ 1
      rw [hbot, Submodule.mem_bot] at h1; simpa [φ] using h1
  exact ⟨LinearMap.ker φ, IsSimpleModule.congr (φ.quotKerEquivOfSurjective hsurj),
    ⟨φ.quotKerEquivOfSurjective hsurj⟩⟩

section GroupAlgebraFieldExtension
variable {k : Type u} {L : Type u'} {G : Type v} [Field k] [Field L] [Algebra k L] [Group G]
  [Finite G]

attribute [local instance low] TauCeti.CentralBaseChange.module
omit [Finite G] in
private theorem mapRingHom_algebraMap_injective :
    Function.Injective (MonoidAlgebra.mapRingHom G (algebraMap k L)) := fun x y hxy ↦ by
  ext g; exact (algebraMap k L).injective
    (by simpa only [MonoidAlgebra.coeff_mapRingHom] using congrArg (fun z ↦ z.coeff g) hxy)

/-- Simple left $k[G]$-modules become isomorphic over $L[G]$ iff isomorphic over $k[G]$. -/
theorem MonoidAlgebra.nonempty_baseChange_linearEquiv_iff {S₁ : Type w} {S₂ : Type w'}
    [AddCommGroup S₁] [Module k S₁] [Module k[G] S₁] [IsScalarTower k k[G] S₁]
    [IsSimpleModule k[G] S₁] [AddCommGroup S₂] [Module k S₂] [Module k[G] S₂]
    [IsScalarTower k k[G] S₂] [IsSimpleModule k[G] S₂] :
    Nonempty ((L ⊗[k] S₁) ≃ₗ[L[G]] (L ⊗[k] S₂)) ↔ Nonempty (S₁ ≃ₗ[k[G]] S₂) := by
  obtain ⟨𝔪₁, _, ⟨f₁⟩⟩ := exists_quotient_linearEquiv (R := k[G]) S₁
  obtain ⟨𝔪₂, _, ⟨f₂⟩⟩ := exists_quotient_linearEquiv (R := k[G]) S₂
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨baseChangeCongr L e⟩⟩
  obtain ⟨e₀⟩ := (Algebra.IsSchurSplit.nonempty_centralBaseChange_linearEquiv_iff
    (k := k) (L := L) (A := k[G])).mp
    ⟨(linearEquivOfCentralBaseChange (k := k) (L := L) (G := G)).symm
      ((baseChangeCongr L f₁).trans (e.trans (baseChangeCongr L f₂).symm))⟩
  exact ⟨f₁.symm.trans (e₀.trans f₂)⟩

/-- Canonical $L[G]$-linear equivalence `(L ⊗[k] ρ.asModule) ≃ₗ[L[G]] (ρ.baseChange L).asModule`. -/
noncomputable def MonoidAlgebra.asModuleBaseChangeLinearEquiv {V : Type w} [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) :
    (L ⊗[k] ρ.asModule) ≃ₗ[L[G]] (ρ.baseChange L).asModule :=
  let eL : L ⊗[k] ρ.asModule ≃ₗ[L] (ρ.baseChange L).asModule :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl L L) ρ.asModuleEquiv).trans
      (ρ.baseChange L).asModuleEquiv.symm
  have heL : ∀ (x : L) (y : ρ.asModule),
      (ρ.baseChange L).asModuleEquiv (eL (x ⊗ₜ[k] y)) = x ⊗ₜ[k] ρ.asModuleEquiv y := fun x y ↦ by
    simp only [eL, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  { toFun := eL, invFun := eL.symm, left_inv := eL.left_inv, right_inv := eL.right_inv,
    map_add' := map_add eL, map_smul' := fun x z ↦ by
      rw [RingHom.id_apply]
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => rw [add_smul, map_add eL, add_smul, hu, hv]
      | single g c =>
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => rw [smul_add, map_add eL, map_add eL, smul_add, hu, hv]
        | tmul d m =>
          apply (ρ.baseChange L).asModuleEquiv.injective
          rw [single_smul_tmul, (ρ.baseChange L).asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, heL, heL, ρ.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single_one, LinearMap.smul_apply,
            Representation.baseChange_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
            smul_eq_mul] }

/-- Irreducible $k$-representations become equivalent over $L$ iff equivalent over $k$. -/
theorem _root_.PaperLib.RepresentationTheory.BrauerBlock.nonempty_equiv_baseChange_iff {V : Type w}
  {W : Type w'} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) [ρ.IsIrreducible] [σ.IsIrreducible] :
    Nonempty ((ρ.baseChange L).Equiv (σ.baseChange L)) ↔ Nonempty (ρ.Equiv σ) := by
  have : IsSimpleModule k[G] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp ‹_›
  have : IsSimpleModule k[G] σ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule σ).mp ‹_›
  rw [TauCeti.Representation.nonempty_equiv_iff, TauCeti.Representation.nonempty_equiv_iff]
  refine ⟨fun ⟨e⟩ ↦ (MonoidAlgebra.nonempty_baseChange_linearEquiv_iff (L := L)).mp
    ⟨(MonoidAlgebra.asModuleBaseChangeLinearEquiv (L := L) ρ).trans
      (e.trans (MonoidAlgebra.asModuleBaseChangeLinearEquiv (L := L) σ).symm)⟩, fun ⟨e⟩ ↦
    ⟨(MonoidAlgebra.asModuleBaseChangeLinearEquiv (L := L) ρ).symm.trans
      ((MonoidAlgebra.baseChangeCongr L e).trans
        (MonoidAlgebra.asModuleBaseChangeLinearEquiv (L := L) σ))⟩⟩

/-- Scalar extension along $L / k$ preserves `Algebra.IsSchurSplit` for finite group algebras. -/
theorem MonoidAlgebra.isSchurSplit_of_extension [Algebra.IsSchurSplit k k[G]] :
    Algebra.IsSchurSplit L L[G] :=
  (AlgEquiv.isSchurSplit_iff (tensorCommAlgEquivL k L G)).mp
    (Algebra.IsSchurSplit.tensorProduct_left (k := k) (L := L) (A := k[G]))

variable [Algebra.IsSchurSplit k k[G]]
namespace MonoidAlgebra

/-- Scalar extension preserves `Module.IsSchurSplit` on simple left $k[G]$-modules. -/
theorem isSchurSplit_baseChange (S : Type w) [AddCommGroup S] [Module k S] [Module k[G] S]
    [IsScalarTower k k[G] S] [IsSimpleModule k[G] S] : Module.IsSchurSplit L L[G] (L ⊗[k] S) := by
  have : FiniteDimensional k S :=
    Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := k) (A := k[G]) S
  have hC : Module.IsSchurSplit L (L ⊗[k] k[G]) (L ⊗[k] S) :=
    Algebra.IsSchurSplit.isSchurSplit_centralBaseChange (L := L)
      (Algebra.IsSchurSplit.isSchurSplit (k := k) (A := k[G]) S)
  have hSimp : IsSimpleModule L[G] (L ⊗[k] S) :=
    (isSimpleModule_iff L[G] (L ⊗[k] S)).mpr
      ((baseChangeSubmoduleOrderIso (k := k) (L := L) (G := G) S).isSimpleOrder_iff.mp
        ((isSimpleModule_iff (L ⊗[k] k[G]) (L ⊗[k] S)).mp hC.isSimpleModule))
  refine Module.isSchurSplit_iff_forall_exists_smul.mpr ⟨hSimp, fun g ↦ hC.exists_smul_eq
    { toFun := g, map_add' := map_add g, map_smul' := fun u z ↦ by
        rw [RingHom.id_apply, ← tensorCommAlgEquivL_smul, ← tensorCommAlgEquivL_smul]
        exact g.map_smul (tensorCommAlgEquivL k L G u) z }⟩

/-- Simple left $k[G]$-modules remain simple over $L[G]$ when $k[G]$ is Schur-split. -/
theorem isSimpleModule_baseChange (S : Type w) [AddCommGroup S] [Module k S] [Module k[G] S]
    [IsScalarTower k k[G] S] [IsSimpleModule k[G] S] : IsSimpleModule L[G] (L ⊗[k] S) :=
  (isSchurSplit_baseChange (k := k) (L := L) (G := G) S).isSimpleModule

/-- Simple left $L[G]$-modules arise by scalar extension from simple quotients of $k[G]$. -/
theorem exists_baseChange_linearEquiv_of_isSimpleModule (T : Type w) [AddCommGroup T]
    [Module L[G] T] [IsSimpleModule L[G] T] :
    ∃ (𝔪 : Ideal k[G]) (_ : IsSimpleModule k[G] (k[G] ⧸ 𝔪)),
      Nonempty ((L ⊗[k] (k[G] ⧸ 𝔪)) ≃ₗ[L[G]] T) := by
  let eAlg := tensorCommAlgEquivL k L G
  let _ : Module (L ⊗[k] k[G]) T := Module.compHom T eAlg.toRingHom
  let subIso : Submodule L[G] T ≃o Submodule (L ⊗[k] k[G]) T :=
    { toFun := fun U ↦ { carrier := U, add_mem' := U.add_mem, zero_mem' := U.zero_mem,
                         smul_mem' := fun u _ ht ↦ U.smul_mem (eAlg u) ht }
      invFun := fun W ↦ { carrier := W, add_mem' := W.add_mem, zero_mem' := W.zero_mem,
                          smul_mem' := fun x _ ht ↦
                            eAlg.apply_symm_apply x ▸ W.smul_mem (eAlg.symm x) ht }
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have : IsSimpleModule (L ⊗[k] k[G]) T :=
    (isSimpleModule_iff _ T).mpr (subIso.isSimpleOrder_iff.mp ((isSimpleModule_iff L[G] T).mp ‹_›))
  obtain ⟨𝔪, h𝔪, ⟨e⟩⟩ :=
    Algebra.IsSchurSplit.exists_centralBaseChange_linearEquiv_of_isSimpleModule
      (k := k) (L := L) (A := k[G]) T
  refine ⟨𝔪, h𝔪, ⟨{ toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
                    map_add' := map_add e, map_smul' := fun x z ↦ ?_ }⟩⟩
  rw [RingHom.id_apply]
  have h := e.map_smul (eAlg.symm x) z
  change e (eAlg.symm x • z) = eAlg (eAlg.symm x) • e z at h
  rwa [eAlg.apply_symm_apply] at h

/-- Over a Schur-split $k[G]$, the extended Jacobson radical equals `Ring.jacobson L[G]`. -/
theorem map_jacobson_eq :
    Ideal.map (mapRingHom G (algebraMap k L)) (Ring.jacobson k[G]) = Ring.jacobson L[G] := by
  let e : L ⊗[k] k[G] ≃+* L[G] := (tensorCommAlgEquivL k L G).toRingEquiv
  have hcomp : e.toRingHom.comp
      (Algebra.TensorProduct.includeRight : k[G] →ₐ[k] L ⊗[k] k[G]).toRingHom =
      mapRingHom G (algebraMap k L) := RingHom.ext tensorCommAlgEquivL_includeRight
  have hjacEquiv : Ideal.map e.toRingHom (Ring.jacobson (L ⊗[k] k[G])) = Ring.jacobson L[G] := by
    have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
    have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (Ring.le_comap_jacobson e.toRingHom))
      fun y hy ↦ ?_
    rw [← e.apply_symm_apply y]
    exact Ideal.mem_map_of_mem e.toRingHom (Ring.le_comap_jacobson e.symm.toRingHom hy)
  rw [← hcomp, ← Ideal.map_map,
    Algebra.IsSchurSplit.map_jacobson_includeRight (k := k) (L := L) (A := k[G]), hjacEquiv]

/-- Scalar extension preserves projective covers of finitely generated modules over $k[G]$. -/
theorem isProjectiveCover_baseChange {P M : Type*} [AddCommGroup P] [Module k P] [Module k[G] P]
    [IsScalarTower k k[G] P] [AddCommGroup M] [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [Module.Finite k[G] M] {f : P →ₗ[k[G]] M} (hf : TauCeti.IsProjectiveCover f) :
    TauCeti.IsProjectiveCover (baseChangeMap L f) := by
  have hcovC : TauCeti.IsProjectiveCover (TauCeti.CentralBaseChange.map (A := k) L f) :=
    hf.centralBaseChange (k := k) (L := L)
  let e := tensorCommAlgEquivL k L G
  have hproj : Module.Projective L[G] (L ⊗[k] P) := by
    have := hcovC.projective
    refine Module.Projective.of_lifting_property'' fun φ hφ ↦ ?_
    let _ : Module (L ⊗[k] k[G]) ((L ⊗[k] P) →₀ L[G]) := Module.compHom _ e.toRingHom
    let φ' : ((L ⊗[k] P) →₀ L[G]) →ₗ[L ⊗[k] k[G]] L ⊗[k] P :=
      { toFun := φ, map_add' := map_add φ, map_smul' := fun u a ↦ by
          rw [RingHom.id_apply, ← tensorCommAlgEquivL_smul]; exact φ.map_smul (e u) a }
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property φ' LinearMap.id hφ
    refine ⟨{ toFun := σ, map_add' := map_add σ, map_smul' := fun x z ↦ ?_ },
      LinearMap.ext fun z ↦ LinearMap.congr_fun hσ z⟩
    rw [RingHom.id_apply]
    have h := σ.map_smul (e.symm x) z
    change σ (e.symm x • z) = e (e.symm x) • σ z at h
    rwa [e.apply_symm_apply] at h
  refine ⟨hproj, hcovC.surjective, TauCeti.isSuperfluous_iff.mpr fun U hU ↦ ?_⟩
  let iso := baseChangeSubmoduleOrderIso (k := k) (L := L) (G := G) P
  have hker : iso.symm (LinearMap.ker (baseChangeMap L f)) =
      LinearMap.ker (TauCeti.CentralBaseChange.map (A := k) L f) := by
    ext z
    suffices baseChangeMap L f z = 0 ↔ TauCeti.CentralBaseChange.map (A := k) L f z = 0 by
      simpa [iso, baseChangeSubmoduleOrderIso]
    rfl
  have hsup : LinearMap.ker (TauCeti.CentralBaseChange.map (A := k) L f) ⊔ iso.symm U = ⊤ := by
    rw [← hker, ← map_sup, hU, map_top]
  exact iso.symm.injective
    ((hcovC.isSuperfluous_ker.eq_top_of_sup_eq_top hsup).trans (map_top iso.symm).symm)

/-- `mapRingHom G (algebraMap k L)` induces an order isomorphism on central idempotents. -/
noncomputable def centralIdempotentsMapOrderIso :
    TauCeti.centralIdempotents k[G] ≃o TauCeti.centralIdempotents L[G] :=
  (Algebra.IsSchurSplit.centralIdempotentsIncludeRightOrderIso (k := k) (L := L) (A := k[G])).trans
    (tensorCommAlgEquivL k L G).toRingEquiv.centralIdempotentsOrderIso

@[simp, grind =]
theorem coe_centralIdempotentsMapOrderIso_apply (c : TauCeti.centralIdempotents k[G]) :
    (centralIdempotentsMapOrderIso (k := k) (L := L) (G := G) c : L[G]) =
      mapRingHom G (algebraMap k L) c.val := by
  simpa [centralIdempotentsMapOrderIso] using
    tensorCommAlgEquivL_includeRight (k := k) (L := L) c.val

end MonoidAlgebra

/-- Scalar extension preserves irreducibility of representations when $k[G]$ is Schur-split. -/
theorem Representation.IsIrreducible.baseChange_of_isSchurSplit {V : Type w} [AddCommGroup V]
    [Module k V] {ρ : Representation k G V} (hρ : ρ.IsIrreducible) :
    (ρ.baseChange L).IsIrreducible := by
  have : IsSimpleModule k[G] ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  have : IsSimpleModule L[G] (L ⊗[k] ρ.asModule) :=
    MonoidAlgebra.isSimpleModule_baseChange (k := k) (L := L) (G := G) ρ.asModule
  have : IsSimpleModule L[G] (ρ.baseChange L).asModule :=
    IsSimpleModule.congr (MonoidAlgebra.asModuleBaseChangeLinearEquiv (L := L) ρ).symm
  exact (Representation.irreducible_iff_isSimpleModule_asModule (ρ.baseChange L)).mpr ‹_›

/-- `MonoidAlgebra.mapRingHom G (algebraMap k L)` preserves and reflects block idempotents. -/
theorem Ring.isBlockIdempotent_mapRingHom_iff (b : k[G]) :
    Ring.IsBlockIdempotent (MonoidAlgebra.mapRingHom G (algebraMap k L) b) ↔
      Ring.IsBlockIdempotent b := by
  let iso := MonoidAlgebra.centralIdempotentsMapOrderIso (k := k) (L := L) (G := G)
  rw [Ring.isBlockIdempotent_iff_exists_isAtom, Ring.isBlockIdempotent_iff_exists_isAtom]
  refine ⟨fun ⟨hbL, hatomL⟩ ↦ ?_, fun ⟨hb, hatom⟩ ↦ ?_⟩
  · let c := iso.symm ⟨_, hbL⟩
    have hc_eq : c.val = b := mapRingHom_algebraMap_injective <| by
      have hval := congrArg Subtype.val (iso.apply_symm_apply ⟨_, hbL⟩)
      rwa [MonoidAlgebra.coe_centralIdempotentsMapOrderIso_apply] at hval
    refine ⟨hc_eq ▸ c.property, ?_⟩
    rw [show (⟨b, hc_eq ▸ c.property⟩ : TauCeti.centralIdempotents k[G]) =
        c from Subtype.ext hc_eq.symm]
    exact (iso.symm.isAtom_iff ⟨_, hbL⟩).mpr hatomL
  · have hcoe : (iso ⟨b, hb⟩ : L[G]) = MonoidAlgebra.mapRingHom G (algebraMap k L) b :=
      MonoidAlgebra.coe_centralIdempotentsMapOrderIso_apply ⟨b, hb⟩
    refine ⟨hcoe ▸ (iso ⟨b, hb⟩).property, ?_⟩
    rw [show (⟨MonoidAlgebra.mapRingHom G (algebraMap k L) b, hcoe ▸ (iso ⟨b, hb⟩).property⟩ :
      TauCeti.centralIdempotents L[G]) = iso ⟨b, hb⟩ from Subtype.ext hcoe.symm]
    exact (iso.isAtom_iff ⟨b, hb⟩).mpr hatom

end GroupAlgebraFieldExtension
/-! ### 2. Split Character Orthonormality, Degree-Square Sum, and Split Block Idempotents -/

namespace TauCeti.ClassFunction

/-- **Split character orthonormality.** Over any field $K$ in which $|G|$ is a unit and $K[G]$ is
Schur-split, irreducible characters are Kronecker orthonormal under `characterPairing`. -/
theorem characterPairing_ofCharacter_orthonormal_of_isSchurSplit {K : Type u} {G : Type v}
    [Field K] [Group G] [Fintype G] (hG : IsUnit (Nat.card G : K)) [Algebra.IsSchurSplit K K[G]]
    {V : Type w} {W : Type w'} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : _root_.Representation K G V) (σ : _root_.Representation K G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] [Decidable (Nonempty (_root_.Representation.Equiv σ ρ))] :
    characterPairing (ofCharacter ρ) (ofCharacter σ) =
      if Nonempty (_root_.Representation.Equiv σ ρ) then (1 : K) else 0 := by
  classical
  have hGL : IsUnit (Nat.card G : AlgebraicClosure K) := by
    simpa only [map_natCast] using hG.map (algebraMap K (AlgebraicClosure K))
  let _ : Invertible (Nat.card G : AlgebraicClosure K) := hGL.invertible
  have : (ρ.baseChange (AlgebraicClosure K)).IsIrreducible :=
    _root_.Representation.IsIrreducible.baseChange_of_isSchurSplit (L := AlgebraicClosure K) ‹_›
  have : (σ.baseChange (AlgebraicClosure K)).IsIrreducible :=
    _root_.Representation.IsIrreducible.baseChange_of_isSchurSplit (L := AlgebraicClosure K) ‹_›
  have hρ : map (algebraMap K (AlgebraicClosure K)) (ofCharacter ρ) =
      ofCharacter (ρ.baseChange (AlgebraicClosure K)) := Subtype.ext <| funext fun g ↦ by
    simp [_root_.Representation.character_baseChange]
  have hσ : map (algebraMap K (AlgebraicClosure K)) (ofCharacter σ) =
      ofCharacter (σ.baseChange (AlgebraicClosure K)) := Subtype.ext <| funext fun g ↦ by
    simp [_root_.Representation.character_baseChange]
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [← characterPairing_map (algebraMap K (AlgebraicClosure K)), hρ, hσ,
    characterPairing_ofCharacter_orthonormal
      (ρ.baseChange (AlgebraicClosure K)) (σ.baseChange (AlgebraicClosure K))]
  have hiff := _root_.PaperLib.RepresentationTheory.BrauerBlock.nonempty_equiv_baseChange_iff
    (k := K) (L := AlgebraicClosure K) σ ρ
  by_cases h : Nonempty (_root_.Representation.Equiv σ ρ)
  · have hL := hiff.mpr h; simp [h, hL]
  · have hL := mt hiff.mp h; simp [h, hL]

/-- Characteristic-zero specialization of split character orthonormality over a splitting field. -/
theorem characterPairing_ofCharacter_orthonormal_of_charZero {K : Type u} {G : Type v}
    [Field K] [CharZero K] [Group G] [Fintype G] [Algebra.IsSchurSplit K K[G]]
    {V : Type w} {W : Type w'} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : _root_.Representation K G V) (σ : _root_.Representation K G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] [Decidable (Nonempty (_root_.Representation.Equiv σ ρ))] :
    characterPairing (ofCharacter ρ) (ofCharacter σ) =
      if Nonempty (_root_.Representation.Equiv σ ρ) then (1 : K) else 0 :=
  characterPairing_ofCharacter_orthonormal_of_isSchurSplit
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit ρ σ

end TauCeti.ClassFunction
namespace TauCeti.Representation

private theorem finiteDimensional_of_isIrreducible {K : Type u} {G : Type v} {V : Type w}
    [Field K] [Group G] [Finite G] [AddCommGroup V] [Module K V]
    (ρ : _root_.Representation K G V) [ρ.IsIrreducible] : FiniteDimensional K V := by
  have : IsSimpleModule K[G] ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp ‹_›
  have : FiniteDimensional K ρ.asModule :=
    Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := K) (A := K[G]) ρ.asModule
  exact Module.Finite.equiv ρ.asModuleEquiv

section DegreeSquareSum
variable {K : Type u} {G : Type v} [Field K] [Group G] [Finite G] [Algebra.IsSchurSplit K K[G]]
  {ι : Type*} {V : ι → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  (ρ : ∀ i, _root_.Representation K G (V i)) [∀ i, (ρ i).IsIrreducible]

private theorem exists_wedderburn_bijection [Finite ι] (hG : IsUnit (Nat.card G : K))
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : _root_.Representation K G W),
      σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    ∃ (P : SplitWedderburnAlgebraPresentation K K[G]) (e : Fin P.blockCount ≃ ι),
      ∀ j, Module.finrank K (V (e j)) = P.degree j := by
  let _ := Fintype.ofFinite ι
  have : NeZero (Nat.card G : K) := ⟨hG.ne_zero⟩
  obtain ⟨P⟩ :=
    (MonoidAlgebra.isSchurSplit_iff_nonempty_splitWedderburnAlgebraPresentation hG).mp inferInstance
  choose f hf using fun j : Fin P.blockCount ↦
    hexh (blockRepresentation P.equiv j) (isIrreducible_blockRepresentation P.equiv j)
  have hfinj : Function.Injective f := fun j₁ j₂ hEq ↦ by
    by_contra hne
    exact (isEmpty_equiv_blockRepresentation P.equiv hne).elim
      ((hf j₁).some.trans (hEq ▸ (hf j₂).some.symm))
  have hle1 : P.blockCount ≤ Nat.card ι := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f hfinj
  have hsim : ∀ i, IsSimpleModule K[G] (ρ i).asModule := fun i ↦
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule (ρ i)).mp inferInstance
  let toClass : ι → SimpleSubmoduleClasses K[G] K[G] := fun i ↦
    have := hsim i; simpleModuleClass K[G] (ρ i).asModule
  have hcinj : Function.Injective toClass := fun i₁ i₂ hEq ↦ by
    by_contra hne
    have := hsim i₁; have := hsim i₂
    have hlin := (simpleModuleClass_eq_iff (M := (ρ i₁).asModule) (N := (ρ i₂).asModule)).mp hEq
    exact (hind hne).elim (TauCeti.Representation.nonempty_equiv_iff.mpr hlin).some
  have hle2 : Nat.card ι ≤ Nat.card (ConjClasses G) :=
    (Nat.card_le_card_of_injective toClass hcinj).trans
      (card_simpleSubmoduleClasses_le_card_conjClasses K G)
  have hPcard : P.blockCount = Nat.card (ConjClasses G) := by
    simpa only [Nat.card_fin] using P.equiv.card_eq_card_conjClasses_of_pi_matrix
  have hcard : Fintype.card (Fin P.blockCount) = Fintype.card ι := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
  refine ⟨P, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩),
    fun j ↦ ?_⟩
  have hfr := (hf j).some.toLinearEquiv.finrank_eq
  rwa [Module.finrank_fin_fun, eq_comm] at hfr

/-- An exhaustive pairwise-inequivalent irreducible family over a splitting field with
$|G| \in K^\times$ has cardinality `Nat.card (ConjClasses G)`. -/
theorem card_eq_card_conjClasses_of_isSchurSplit [Finite ι] (hG : IsUnit (Nat.card G : K))
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : _root_.Representation K G W),
      σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    Nat.card ι = Nat.card (ConjClasses G) := by
  obtain ⟨P, e, -⟩ := exists_wedderburn_bijection ρ hG hind hexh
  exact (Nat.card_congr e.symm).trans P.equiv.card_eq_card_conjClasses_of_pi_matrix

/-- **Sum of squared degrees over a splitting field:** $\sum_i (\dim_K V_i)^2 = |G|$. -/
theorem sum_finrank_sq_eq_card_of_isSchurSplit [Fintype ι] (hG : IsUnit (Nat.card G : K))
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : _root_.Representation K G W),
      σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    ∑ i, Module.finrank K (V i) ^ 2 = Nat.card G := by
  obtain ⟨P, e, hdeg⟩ := exists_wedderburn_bijection ρ hG hind hexh
  rw [← Equiv.sum_comp e]; simp only [hdeg]; exact P.equiv.sum_sq_eq_card_of_pi_matrix

/-- Characteristic-zero specialization of `sum_finrank_sq_eq_card_of_isSchurSplit`. -/
theorem sum_finrank_sq_eq_card_of_charZero [Fintype ι] [CharZero K]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : _root_.Representation K G W),
      σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    ∑ i, Module.finrank K (V i) ^ 2 = Nat.card G :=
  sum_finrank_sq_eq_card_of_isSchurSplit ρ (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit hind hexh

/-- Character-value form $\sum_i \chi_i(1)^2 = |G|$ over a splitting field ($|G| \in K^\times$). -/
theorem sum_char_one_sq_eq_card_of_isSchurSplit [Fintype ι] (hG : IsUnit (Nat.card G : K))
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : _root_.Representation K G W),
      σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    ∑ i, (ρ i).character 1 ^ 2 = (Nat.card G : K) := by
  have hchar : ∀ i, (ρ i).character 1 = (Module.finrank K (V i) : K) := fun i ↦ by
    have : FiniteDimensional K (V i) := finiteDimensional_of_isIrreducible (ρ i)
    exact (ρ i).char_one
  simp only [hchar, ← Nat.cast_pow, ← Nat.cast_sum,
    sum_finrank_sq_eq_card_of_isSchurSplit ρ hG hind hexh]

/-- Characteristic-zero specialization of `sum_char_one_sq_eq_card_of_isSchurSplit`. -/
theorem sum_char_one_sq_eq_card_of_charZero [Fintype ι] [CharZero K]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : _root_.Representation K G W),
      σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    ∑ i, (ρ i).character 1 ^ 2 = (Nat.card G : K) :=
  sum_char_one_sq_eq_card_of_isSchurSplit ρ (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit hind hexh

end DegreeSquareSum
/-! ### Explicit Split Central Block Idempotents -/

section SplitCentralIdempotent
variable {K : Type u} {G : Type v} {V : Type w} {W : Type w'} [Field K] [Group G] [Fintype G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

private theorem mapRingHom_primitiveCentralIdempotent {L : Type u'} [Field L] [Algebra K L]
    (ρ : _root_.Representation K G V) :
    MonoidAlgebra.mapRingHom G (algebraMap K L) (primitiveCentralIdempotent ρ) =
      primitiveCentralIdempotent (ρ.baseChange L) := by
  ext g; simp [MonoidAlgebra.coeff_mapRingHom, _root_.Representation.character_baseChange]

/-- **Selective action on irreducible modules ($e_\chi \cdot V_\psi = \delta_{\chi, \psi} V_\psi$)**
over a Schur-split group algebra $K[G]$ with $|G| \in K^\times$. -/
theorem asAlgebraHom_primitiveCentralIdempotent_of_isSchurSplit (hG : IsUnit (Nat.card G : K))
    [Algebra.IsSchurSplit K K[G]] (ρ : _root_.Representation K G V)
    (σ : _root_.Representation K G W) [ρ.IsIrreducible] [σ.IsIrreducible]
    [Decidable (Nonempty (ρ.Equiv σ))] :
    σ.asAlgebraHom (primitiveCentralIdempotent ρ) =
      if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  classical
  have hGL : IsUnit (Nat.card G : AlgebraicClosure K) := by
    simpa only [map_natCast] using hG.map (algebraMap K (AlgebraicClosure K))
  let _ : Invertible (Nat.card G : AlgebraicClosure K) := hGL.invertible
  have : (ρ.baseChange (AlgebraicClosure K)).IsIrreducible :=
    _root_.Representation.IsIrreducible.baseChange_of_isSchurSplit (L := AlgebraicClosure K) ‹_›
  have : (σ.baseChange (AlgebraicClosure K)).IsIrreducible :=
    _root_.Representation.IsIrreducible.baseChange_of_isSchurSplit (L := AlgebraicClosure K) ‹_›
  have hcompat : ∀ a : K[G],
      (σ.baseChange (AlgebraicClosure K)).asAlgebraHom
        (MonoidAlgebra.mapRingHom G (algebraMap K (AlgebraicClosure K)) a) =
        (σ.asAlgebraHom a).baseChange (AlgebraicClosure K) := fun a ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, LinearMap.baseChange_add, hx, hy]
    | single g c =>
      ext w; simp [MonoidAlgebra.mapRingHom_single, _root_.Representation.asAlgebraHom_single]
  have hinj : Function.Injective (LinearMap.baseChange (AlgebraicClosure K) :
      Module.End K W → Module.End (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] W)) :=
    fun T₁ T₂ hEq ↦ LinearMap.ext fun w ↦
      ((Module.Flat.rTensor_preserves_injective_linearMap (M := W)
        (Algebra.linearMap K (AlgebraicClosure K))
        (RingHom.injective (algebraMap K (AlgebraicClosure K)))).comp
        (TensorProduct.lid K W).symm.injective)
        (by simpa using LinearMap.congr_fun hEq ((1 : AlgebraicClosure K) ⊗ₜ[K] w))
  apply hinj
  rw [← hcompat, mapRingHom_primitiveCentralIdempotent,
    asAlgebraHom_primitiveCentralIdempotent
      (ρ.baseChange (AlgebraicClosure K)) (σ.baseChange (AlgebraicClosure K))]
  have hiff := _root_.PaperLib.RepresentationTheory.BrauerBlock.nonempty_equiv_baseChange_iff
    (k := K) (L := AlgebraicClosure K) ρ σ
  by_cases h : Nonempty (ρ.Equiv σ)
  · have hL := hiff.mpr h; simp [h, hL, Module.End.one_eq_id]
  · have hL := mt hiff.mp h; simp [h, hL]

/-- For irreducible $\rho$ over Schur-split $K[G]$ ($|G| \in K^\times$),
`primitiveCentralIdempotent ρ` is a block idempotent. -/
theorem isBlockIdempotent_primitiveCentralIdempotent_of_isSchurSplit (hG : IsUnit (Nat.card G : K))
    [Algebra.IsSchurSplit K K[G]] (ρ : _root_.Representation K G V) [ρ.IsIrreducible] :
    Ring.IsBlockIdempotent (primitiveCentralIdempotent ρ) := by
  classical
  have hGL : IsUnit (Nat.card G : AlgebraicClosure K) := by
    simpa only [map_natCast] using hG.map (algebraMap K (AlgebraicClosure K))
  let _ : Invertible (Nat.card G : AlgebraicClosure K) := hGL.invertible
  have : NeZero (Nat.card G : AlgebraicClosure K) := ⟨Invertible.ne_zero _⟩
  have : (ρ.baseChange (AlgebraicClosure K)).IsIrreducible :=
    _root_.Representation.IsIrreducible.baseChange_of_isSchurSplit (L := AlgebraicClosure K) ‹_›
  rw [← Ring.isBlockIdempotent_mapRingHom_iff (k := K) (L := AlgebraicClosure K) (G := G),
    mapRingHom_primitiveCentralIdempotent]
  obtain ⟨d, fam, hfam_irr, hfam_ind, -⟩ :=
    exists_irreducible_family_conjClasses (AlgebraicClosure K) G
  have := hfam_irr
  obtain ⟨C₀, hC₀⟩ :=
    exists_eq_primitiveCentralIdempotent fam hfam_ind rfl (ρ.baseChange (AlgebraicClosure K))
  rw [hC₀]
  have he₀_cent : primitiveCentralIdempotent (fam C₀) ∈
      TauCeti.centralIdempotents (AlgebraicClosure K)[G] :=
    TauCeti.mem_centralIdempotents.mpr ⟨isIdempotentElem_primitiveCentralIdempotent (fam C₀),
      Subring.mem_center_iff.mpr (Subalgebra.mem_center_iff.mp
        (primitiveCentralIdempotent_mem_center (fam C₀)))⟩
  rw [Ring.isBlockIdempotent_iff_exists_isAtom]
  refine ⟨he₀_cent, isAtom_iff_le_of_ge.mpr ⟨fun hbot ↦
    primitiveCentralIdempotent_ne_zero (fam C₀) (congrArg Subtype.val hbot), fun c hc0 hce₀ ↦ ?_⟩⟩
  let z : Subalgebra.center (AlgebraicClosure K) (AlgebraicClosure K)[G] :=
    ⟨c.val, Subalgebra.mem_center_iff.mpr
      (Subring.mem_center_iff.mp (TauCeti.mem_centralIdempotents.mp c.property).2)⟩
  have hz_eq : z * primitiveCentralIdempotentCenter (fam C₀) = z := Subtype.ext <| by
    simpa using (hce₀ : (c : (AlgebraicClosure K)[G]) * primitiveCentralIdempotent (fam C₀) = c)
  have hchar_other : ∀ C ≠ C₀, centralCharacter (fam C) z = 0 := fun C hC ↦ by
    rw [← hz_eq, map_mul,
      centralCharacter_primitiveCentralIdempotentCenter_eq_zero fam hfam_ind hC.symm, mul_zero]
  have hz_single : z = centralCharacter (fam C₀) z • primitiveCentralIdempotentCenter (fam C₀) := by
    conv_lhs => rw [← sum_centralCharacter_smul_primitiveCentralIdempotentCenter fam hfam_ind rfl z]
    exact Finset.sum_eq_single C₀ (fun C _ hC ↦ by rw [hchar_other C hC, zero_smul]) (by simp)
  let α : AlgebraicClosure K := centralCharacter (fam C₀) z
  have hα_idem : α * α = α := (map_mul _ z z).symm.trans (congrArg _
    (Subtype.ext (TauCeti.isIdempotentElem_of_mem_centralIdempotents c.property).eq))
  have hα_ne : α ≠ 0 := fun h0 ↦ hc0 <| Subtype.ext <| by
    change (z : (AlgebraicClosure K)[G]) = 0
    rw [hz_single, show centralCharacter (fam C₀) z = 0 from h0, zero_smul, ZeroMemClass.coe_zero]
  have hα1 : α = 1 := mul_left_cancel₀ hα_ne (hα_idem.trans (mul_one α).symm)
  have hceq : (c : (AlgebraicClosure K)[G]) = primitiveCentralIdempotent (fam C₀) := by
    change (z : (AlgebraicClosure K)[G]) = primitiveCentralIdempotent (fam C₀)
    rw [hz_single, show centralCharacter (fam C₀) z = 1 from hα1, one_smul,
      primitiveCentralIdempotentCenter_coe]
  exact (Subtype.ext hceq).ge

/-- Over a Schur-split group algebra $K[G]$ with $|G| \in K^\times$,
`primitiveCentralIdempotent (ρ i)` of an exhaustive pairwise-inequivalent irreducible family forms
`CompleteOrthogonalIdempotents`. -/
theorem completeOrthogonalIdempotents_primitiveCentralIdempotent_of_isSchurSplit {ι : Type*}
    [Fintype ι] {U : ι → Type w} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (ρ : ∀ i, _root_.Representation K G (U i)) [∀ i, (ρ i).IsIrreducible]
    (hG : IsUnit (Nat.card G : K)) [Algebra.IsSchurSplit K K[G]]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : _root_.Representation K G W),
      σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    CompleteOrthogonalIdempotents fun i ↦ primitiveCentralIdempotent (ρ i) := by
  have hGL : IsUnit (Nat.card G : AlgebraicClosure K) := by
    simpa only [map_natCast] using hG.map (algebraMap K (AlgebraicClosure K))
  let _ : Invertible (Nat.card G : AlgebraicClosure K) := hGL.invertible
  let ρL : ∀ i, _root_.Representation (AlgebraicClosure K) G (AlgebraicClosure K ⊗[K] U i) :=
    fun i ↦ (ρ i).baseChange (AlgebraicClosure K)
  have : ∀ i, (ρL i).IsIrreducible := fun i ↦
    _root_.Representation.IsIrreducible.baseChange_of_isSchurSplit (L := AlgebraicClosure K)
      (inferInstance : (ρ i).IsIrreducible)
  have hindL : Pairwise fun i j ↦ IsEmpty ((ρL i).Equiv (ρL j)) := fun i j hij ↦
    not_nonempty_iff.mp
      ((_root_.PaperLib.RepresentationTheory.BrauerBlock.nonempty_equiv_baseChange_iff
      (k := K) (L := AlgebraicClosure K) (ρ i) (ρ j)).not.mpr (not_nonempty_iff.mpr (hind hij)))
  have hcompL := completeOrthogonalIdempotents_primitiveCentralIdempotent ρL hindL
    (card_eq_card_conjClasses_of_isSchurSplit ρ hG hind hexh)
  have hmap : ∀ i, MonoidAlgebra.mapRingHom G (algebraMap K (AlgebraicClosure K))
      (primitiveCentralIdempotent (ρ i)) = primitiveCentralIdempotent (ρL i) := fun i ↦
    mapRingHom_primitiveCentralIdempotent (L := AlgebraicClosure K) (ρ i)
  refine
    { idem := fun i ↦ mapRingHom_algebraMap_injective (L := AlgebraicClosure K)
        (by rw [map_mul, hmap i]; exact hcompL.idem i)
      ortho := fun i j hij ↦ mapRingHom_algebraMap_injective (L := AlgebraicClosure K) <| by
        rw [map_mul, map_zero, hmap i, hmap j]; exact hcompL.ortho hij
      complete := mapRingHom_algebraMap_injective (L := AlgebraicClosure K) <| by
        rw [map_sum, map_one]; simpa only [hmap] using hcompL.complete }

/-- Characteristic-zero specialization of
`completeOrthogonalIdempotents_primitiveCentralIdempotent_of_isSchurSplit`. -/
theorem completeOrthogonalIdempotents_primitiveCentralIdempotent_of_charZero {ι : Type*}
    [Fintype ι] {U : ι → Type w} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    (ρ : ∀ i, _root_.Representation K G (U i)) [∀ i, (ρ i).IsIrreducible]
    [CharZero K] [Algebra.IsSchurSplit K K[G]]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hexh : ∀ {W : Type u} [AddCommGroup W] [Module K W] (σ : _root_.Representation K G W),
      σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    CompleteOrthogonalIdempotents fun i ↦ primitiveCentralIdempotent (ρ i) :=
  completeOrthogonalIdempotents_primitiveCentralIdempotent_of_isSchurSplit ρ
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit hind hexh

end SplitCentralIdempotent
end TauCeti.Representation

/-! ### 3. Nontrivial Non-Vacuity Witness on $\mathbb{Q}[S_3]$ -/

namespace MonoidAlgebra

/-- Non-vacuity witness on $\mathbb{Q}[S_3]$ via `MonoidAlgebra.isSchurSplit_rat_perm_fin_three`:
Specht modules for partitions of $3$ satisfy $\sum_\mu (\dim_\mathbb{Q} S^\mu)^2 = 6$ and yield a
complete orthogonal family of block idempotents in $\mathbb{Q}[S_3]$. -/
theorem completeOrthogonalIdempotents_specht_fin_three_rat :
    Nontrivial ℚ[Equiv.Perm (Fin 3)] ∧
      (∑ μ : (3 : ℕ).Partition, Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) ^ 2 = 6) ∧
      (∀ μ : (3 : ℕ).Partition, Ring.IsBlockIdempotent
        (TauCeti.Representation.primitiveCentralIdempotent (TauCeti.spechtModule (R := ℚ) μ).ρ)) ∧
      CompleteOrthogonalIdempotents (fun μ : (3 : ℕ).Partition ↦
        TauCeti.Representation.primitiveCentralIdempotent (TauCeti.spechtModule (R := ℚ) μ).ρ) := by
  have : Algebra.IsSchurSplit ℚ ℚ[Equiv.Perm (Fin 3)] := isSchurSplit_rat_perm_fin_three
  let fam : ∀ μ : (3 : ℕ).Partition,
      Representation ℚ (Equiv.Perm (Fin 3)) (TauCeti.spechtModule (R := ℚ) μ) :=
    fun μ ↦ (TauCeti.spechtModule (R := ℚ) μ).ρ
  have : ∀ μ, (fam μ).IsIrreducible := fun μ ↦ TauCeti.isIrreducible_spechtModule μ
  have hind : Pairwise fun μ ν : (3 : ℕ).Partition ↦ IsEmpty ((fam μ).Equiv (fam ν)) :=
    fun μ ν hne ↦ ⟨fun e ↦ hne ((TauCeti.nonempty_linearEquiv_spechtModule_asModule_iff μ ν).mp
      (TauCeti.Representation.nonempty_equiv_iff.mp ⟨e⟩))⟩
  have hexh : ∀ {W : Type} [AddCommGroup W] [Module ℚ W]
      (σ : Representation ℚ (Equiv.Perm (Fin 3)) W),
      σ.IsIrreducible → ∃ μ, Nonempty (σ.Equiv (fam μ)) := fun σ hσ ↦ by
    have := hσ; exact (TauCeti.existsUnique_nonempty_equiv_spechtModule (n := 3) σ).exists
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  refine ⟨inferInstance, hcard ▸ TauCeti.Representation.sum_finrank_sq_eq_card_of_charZero
      fam hind hexh,
    fun μ ↦ TauCeti.Representation.isBlockIdempotent_primitiveCentralIdempotent_of_isSchurSplit
      (by rw [hcard]; norm_num) (fam μ),
    TauCeti.Representation.completeOrthogonalIdempotents_primitiveCentralIdempotent_of_charZero
      fam hind hexh⟩

end MonoidAlgebra
end
