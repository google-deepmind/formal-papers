module

public import PaperLib.RingTheory.Azumaya.Separable
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.Algebra.TensorProduct.BaseChange

import PaperLib.RingTheory.SimpleModule.ExactAlgebra
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.CentralSimple.Opposite

/-!
# Associative Separability, Geometric Semisimplicity, and Base Change over Fields

Auslander--Goldman associative separability (`Algebra.IsAssociativeSeparable`), geometric
semisimplicity (`Algebra.IsGeometricallySemisimple`), and base change of semisimple algebras over
fields: Villamayor--Zelinsky automatic finiteness, relative Maschke tensor semisimplicity, explicit
`R`-linear enveloping retraction descent (`Algebra.envelopingRetract`), the five-way
Bourbaki--Chevalley--Auslander--Goldman equivalence, perfection equivalence and Chevalley's tensor
product theorem over perfect fields, and the purely inseparable quadratic counterexample
`K[X] / (X ^ 2 - T)` over `K = RatFunc (ZMod 2)`.

## Main declarations

* `Algebra.IsAssociativeSeparable.finite_of_projective`,
  `Algebra.IsAssociativeSeparable.finiteDimensional`,
  `Algebra.IsAssociativeSeparable.isSemisimpleRing_tensorProduct`,
  `Algebra.IsAssociativeSeparable.isSemisimpleRing`,
  `Algebra.isAssociativeSeparable_iff_isSemisimpleRing_enveloping`
* `Algebra.IsGeometricallySemisimple`, `Algebra.envelopingRetract`,
  `Algebra.isAssociativeSeparable_iff_baseChange_of_retract`,
  `Algebra.isAssociativeSeparable_baseChange_iff`
* `Algebra.instIsAssociativeSeparablePi`,
  `Algebra.isAssociativeSeparable_iff_isSemisimpleRing_of_isAlgClosed`,
  `Algebra.tfae_isAssociativeSeparable_of_finiteDimensional`,
  `Algebra.isAssociativeSeparable_iff_isSemisimpleRing_of_perfectField`,
  `IsSemisimpleRing.tensorProduct_of_perfectField`, `IsSemisimpleRing.tensorProduct_of_charZero`
* `Algebra.inseparableQuadraticPoly`, `Algebra.InseparableQuadraticField`,
  `Algebra.irreducible_inseparableQuadraticPoly`, `Algebra.inseparableTensorNilpotent`,
  `Algebra.not_isSemisimpleRing_tensor_inseparableQuadraticField`,
  `Algebra.not_isGeometricallySemisimple_inseparableQuadraticField`,
  `Algebra.not_isAssociativeSeparable_inseparableQuadraticField`
-/

public section

open MulOpposite Matrix Polynomial
open scoped TensorProduct

universe u v w

/-! ### 1. Villamayor--Zelinsky Automatic Finiteness and Relative Maschke Semisimplicity -/

namespace Algebra

section VillamayorZelinsky

/-- **Villamayor--Zelinsky automatic finiteness**: every `R`-projective associative separable
`R`-algebra `A` is finitely generated as an `R`-module. -/
theorem IsAssociativeSeparable.finite_of_projective (R A : Type*) [CommSemiring R] [Semiring A]
    [Algebra R A] [Module.Projective R A] [IsAssociativeSeparable R A] : Module.Finite R A := by
  classical
  have he := isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A
  obtain ⟨n, u, v, he_eq⟩ :=
    TensorProduct.exists_sum_tmul_eq (envelopingSeparabilityIdempotent R A)
  rw [he_eq, isEnvelopingSeparabilityIdempotent_iff] at he
  obtain ⟨he1, he2⟩ := he
  obtain ⟨σ, hσ⟩ := Module.projective_def.mp ‹Module.Projective R A›
  let f (x : A) : A →ₗ[R] R := (FunLike.evalLinearMap R (A →₀ R) x).comp σ
  have hintertwine (φ : A →ₗ[R] R) (a : A) :
      ∑ k : Fin n, φ (a * u k) • (v k).unop = (∑ k : Fin n, φ (u k) • (v k).unop) * a := by
    let g : A ⊗[R] Aᵐᵒᵖ →ₗ[R] A :=
      (opLinearEquiv R).symm.toLinearMap ∘ₗ
        (_root_.TensorProduct.lid R Aᵐᵒᵖ).toLinearMap ∘ₗ φ.rTensor Aᵐᵒᵖ
    have hg₁ : g ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * ∑ k : Fin n, u k ⊗ₜ[R] v k) =
        ∑ k : Fin n, φ (a * u k) • (v k).unop := by
      rw [Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [g]
    have hg₂ : g (((1 : A) ⊗ₜ[R] op a) * ∑ k : Fin n, u k ⊗ₜ[R] v k) =
        (∑ k : Fin n, φ (u k) • (v k).unop) * a := by
      rw [Finset.mul_sum, map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [g, Algebra.TensorProduct.tmul_mul_tmul]
    rw [← hg₁, he2 a, hg₂]
  let J : Finset A := Finset.univ.biUnion fun k : Fin n ↦ (σ (u k)).support
  have hsum_J (k : Fin n) : ∑ x ∈ J, f x (u k) • x = u k := by
    conv_rhs => rw [← show (σ (u k)).sum (fun x r ↦ r • x) = u k by
      simpa [Finsupp.linearCombination_apply] using hσ (u k)]
    rw [Finsupp.sum]
    exact (Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun k ↦ (σ (u k)).support) (Finset.mem_univ k))
      fun x _ hx ↦ by simp [f, Finsupp.notMem_support_iff.mp hx]).symm
  have hone : ∑ x ∈ J, x * ∑ k : Fin n, f x (u k) • (v k).unop = 1 := by
    calc ∑ x ∈ J, x * ∑ k : Fin n, f x (u k) • (v k).unop
          = ∑ k : Fin n, (∑ x ∈ J, f x (u k) • x) * (v k).unop := by
              simp_rw [Finset.mul_sum, mul_smul_comm]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ (smul_mul_assoc _ _ _).symm
      _ = mulOpLinear R A (∑ k : Fin n, u k ⊗ₜ[R] v k) := by
            simp_rw [hsum_J]; rw [map_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ (mulOpLinear_tmul R A _ _).symm
      _ = 1 := he1
  refine ⟨⟨Finset.univ.biUnion fun k : Fin n ↦ J.image (fun x ↦ x * (v k).unop), ?_⟩⟩
  rw [← top_le_iff]; rintro a -
  have ha : a = ∑ x ∈ J, ∑ k : Fin n, f x (a * u k) • (x * (v k).unop) := by
    calc a = ∑ x ∈ J, x * ((∑ k : Fin n, f x (u k) • (v k).unop) * a) := by
            conv_lhs => rw [← one_mul a, ← hone, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = ∑ x ∈ J, ∑ k : Fin n, f x (a * u k) • (x * (v k).unop) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [← hintertwine (f x) a, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ mul_smul_comm _ _ _
  rw [ha]
  refine Submodule.sum_mem _ fun x hx ↦ Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (by
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.biUnion_univ, Finset.coe_image,
      Set.mem_iUnion, Set.mem_image]
    exact ⟨k, x, hx, rfl⟩)

/-- Every associative separable algebra `A` over a field `K` is finite-dimensional over `K`. -/
theorem IsAssociativeSeparable.finiteDimensional (K A : Type*) [Field K] [Ring A] [Algebra K A]
    [IsAssociativeSeparable K A] : FiniteDimensional K A :=
  IsAssociativeSeparable.finite_of_projective K A

end VillamayorZelinsky

section RelativeMaschke

private theorem projective_tensorPair_self_left (R A B N : Type*) [CommRing R] [Ring A]
    [Algebra R A] [Ring B] [Algebra R B] [AddCommGroup N] [Module R N] [Module B N]
    [IsScalarTower R B N] [Module.Projective B N] :
    let _ : Module (A ⊗[R] B) (A ⊗[R] N) :=
      Module.compHom (A ⊗[R] N) (TauCeti.BialgebraModule.tensorPairAction R A N).toRingHom
    Module.Projective (A ⊗[R] B) (A ⊗[R] N) := by
  classical
  let mAN : Module (A ⊗[R] B) (A ⊗[R] N) :=
    Module.compHom (A ⊗[R] N) (TauCeti.BialgebraModule.tensorPairAction R A N).toRingHom
  let _ : Module (A ⊗[R] B) (A ⊗[R] N) := mAN
  obtain ⟨σ, hσ⟩ := Module.projective_def.mp ‹Module.Projective B N›
  let pB : (N →₀ B) →ₗ[B] N := Finsupp.linearCombination B _root_.id
  let e : A ⊗[R] (N →₀ B) ≃ₗ[R] (N →₀ A ⊗[R] B) := TensorProduct.finsuppRight R R A B N
  have he_smul (z : A ⊗[R] B) (w : A ⊗[R] (N →₀ B)) :
      e (TauCeti.BialgebraModule.tensorPairAction R A (N →₀ B) z w) = z • e w := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      induction w using TensorProduct.inductionOn with
      | tmul x f => ext i; simp [e, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul]
      | add u v hu hv => simp [hu, hv]
    | add z₁ z₂ hz₁ hz₂ => simp [add_smul, hz₁, hz₂]
  have hs_intertwine (z : A ⊗[R] B) (w : A ⊗[R] N) :
      e (_root_.TensorProduct.map LinearMap.id (σ.restrictScalars R)
        (TauCeti.BialgebraModule.tensorPairAction R A N z w)) =
        z • e (_root_.TensorProduct.map LinearMap.id (σ.restrictScalars R) w) := by
    have hnat := TauCeti.BialgebraModule.tensorPairAction_natural R (LinearMap.id : A →ₗ[A] A)
      σ z w
    rw [LinearMap.restrictScalars_id] at hnat
    rw [hnat, he_smul]
  have hp_intertwine (z : A ⊗[R] B) (f : N →₀ A ⊗[R] B) :
      _root_.TensorProduct.map LinearMap.id (pB.restrictScalars R) (e.symm (z • f)) =
        TauCeti.BialgebraModule.tensorPairAction R A N z
          (_root_.TensorProduct.map LinearMap.id (pB.restrictScalars R) (e.symm f)) := by
    have hsymm : e.symm (z • f) =
        TauCeti.BialgebraModule.tensorPairAction R A (N →₀ B) z (e.symm f) :=
      e.injective (by rw [e.apply_symm_apply, he_smul, e.apply_symm_apply])
    have hnat := TauCeti.BialgebraModule.tensorPairAction_natural R (LinearMap.id : A →ₗ[A] A)
      pB z (e.symm f)
    rw [LinearMap.restrictScalars_id] at hnat
    rw [hsymm, hnat]
  let sR : A ⊗[R] N →ₗ[R] (N →₀ A ⊗[R] B) :=
    e.toLinearMap.comp (_root_.TensorProduct.map LinearMap.id (σ.restrictScalars R))
  let sAB : A ⊗[R] N →ₗ[A ⊗[R] B] (N →₀ A ⊗[R] B) :=
    TauCeti.Algebra.TensorProduct.linearMapOfFactors (A ⊗[R] N) sR
      (fun a w ↦ hs_intertwine (a ⊗ₜ[R] 1) w) (fun b w ↦ hs_intertwine (1 ⊗ₜ[R] b) w)
  let pR : (N →₀ A ⊗[R] B) →ₗ[R] A ⊗[R] N :=
    (_root_.TensorProduct.map LinearMap.id (pB.restrictScalars R)).comp e.symm.toLinearMap
  let pAB : (N →₀ A ⊗[R] B) →ₗ[A ⊗[R] B] A ⊗[R] N :=
    TauCeti.Algebra.TensorProduct.linearMapOfFactors (N →₀ A ⊗[R] B) pR
      (fun a f ↦ hp_intertwine (a ⊗ₜ[R] 1) f) (fun b f ↦ hp_intertwine (1 ⊗ₜ[R] b) f)
  refine Module.Projective.of_split sAB pAB ?_
  ext w
  rw [LinearMap.comp_apply, TauCeti.Algebra.TensorProduct.linearMapOfFactors_apply,
    TauCeti.Algebra.TensorProduct.linearMapOfFactors_apply, LinearMap.id_apply]
  dsimp [pR, sR]; rw [e.symm_apply_apply]
  induction w using TensorProduct.inductionOn with
  | tmul x n =>
    simp only [_root_.TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.coe_restrictScalars,
      pB, hσ n]
  | add u v hu hv => simp [hu, hv]

private theorem isProjective_over_tensor_of_actions (R A B : Type*) [CommRing R] [Ring A]
    [Algebra R A] [Ring B] [Algebra R B] [IsAssociativeSeparable R A] [IsSemisimpleRing B]
    (M : Type*) [AddCommGroup M] [Module R M] [Module (A ⊗[R] B) M]
    [Module A M] [IsScalarTower R A M] [Module B M] [IsScalarTower R B M]
    (hA : ∀ (a : A) (m : M), a • m = (a ⊗ₜ[R] (1 : B)) • m)
    (hB : ∀ (b : B) (m : M), b • m = ((1 : A) ⊗ₜ[R] b) • m) :
    Module.Projective (A ⊗[R] B) M := by
  have : Module.Projective B M := Module.projective_of_isSemisimpleRing B M
  have hcomm : SMulCommClass A B M := ⟨fun a b m ↦ by
    rw [hA, hB, hA, hB, ← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul, mul_one]⟩
  have hproj_AM := projective_tensorPair_self_left R A B M
  let _ : Module (A ⊗[R] B) (A ⊗[R] M) :=
    Module.compHom (A ⊗[R] M) (TauCeti.BialgebraModule.tensorPairAction R A M).toRingHom
  have hsmul_AM (a : A) (b : B) (x : A) (m : M) :
      (a ⊗ₜ[R] b) • (x ⊗ₜ[R] m) = (a * x) ⊗ₜ[R] (b • m) :=
    TauCeti.BialgebraModule.tensorPairAction_tmul R A M a b x m
  let πR : A ⊗[R] M →ₗ[R] M := (tensorSMul R A M).restrictScalars R
  have hπR_tmul (x : A) (m : M) : πR (x ⊗ₜ[R] m) = x • m := tensorSMul_tmul R A M x m
  let π : A ⊗[R] M →ₗ[A ⊗[R] B] M :=
    TauCeti.Algebra.TensorProduct.linearMapOfFactors (A ⊗[R] M) πR
      (fun a w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul x m => rw [hsmul_AM, one_smul, hπR_tmul, hπR_tmul, mul_smul, hA]
        | add u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv])
      (fun b w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul x m => rw [hsmul_AM, one_mul, hπR_tmul, hπR_tmul, smul_comm x b m, hB]
        | add u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv])
  obtain ⟨he1, he2⟩ := (isEnvelopingSeparabilityIdempotent_iff R
    (envelopingSeparabilityIdempotent R A)).mp
    (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R A)
  let actBilin : (A ⊗[R] Aᵐᵒᵖ) →ₗ[R] M →ₗ[R] A ⊗[R] M :=
    _root_.TensorProduct.lift
      { toFun := fun u ↦
          { toFun := fun v ↦
              { toFun := fun m ↦ u ⊗ₜ[R] (v.unop • m)
                map_add' := fun m₁ m₂ ↦ by rw [smul_add, TensorProduct.tmul_add]
                map_smul' := fun r m ↦ by
                  rw [RingHom.id_apply, smul_comm v.unop r m, TensorProduct.tmul_smul] }
            map_add' := fun v₁ v₂ ↦ by ext m; simp [add_smul, TensorProduct.tmul_add]
            map_smul' := fun r v ↦ by ext m; simp [smul_assoc, TensorProduct.tmul_smul] }
        map_add' := fun u₁ u₂ ↦ by ext v m; exact TensorProduct.add_tmul u₁ u₂ _
        map_smul' := fun r u ↦ by ext v m; exact TensorProduct.smul_tmul' r u _ }
  have hact_tmul (u : A) (v : Aᵐᵒᵖ) (m : M) : actBilin (u ⊗ₜ[R] v) m = u ⊗ₜ[R] (v.unop • m) := rfl
  have hact_A (a : A) (z : A ⊗[R] Aᵐᵒᵖ) (m : M) :
      actBilin (((1 : A) ⊗ₜ[R] op a) * z) m = actBilin z (a • m) := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hact_tmul, hact_tmul, unop_mul, unop_op,
        mul_smul]
    | add x y hx hy => rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        hx, hy]
  have hact_A_left (a : A) (z : A ⊗[R] Aᵐᵒᵖ) (m : M) :
      actBilin ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * z) m = (a ⊗ₜ[R] (1 : B)) • actBilin z m := by
    induction z using TensorProduct.inductionOn with
    | tmul u v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hact_tmul, hact_tmul, hsmul_AM, one_smul]
    | add x y hx hy => rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        smul_add, hx, hy]
  have hact_B (b : B) (z : A ⊗[R] Aᵐᵒᵖ) (m : M) :
      actBilin z (b • m) = ((1 : A) ⊗ₜ[R] b) • actBilin z m := by
    induction z using TensorProduct.inductionOn with
    | tmul u v => rw [hact_tmul, hact_tmul, hsmul_AM, one_mul, smul_comm v.unop b m]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, smul_add, hx, hy]
  have hπ_act (z : A ⊗[R] Aᵐᵒᵖ) (m : M) : πR (actBilin z m) = mulOpLinear R A z • m := by
    induction z using TensorProduct.inductionOn with
    | tmul u v => rw [hact_tmul, hπR_tmul, mulOpLinear_tmul, mul_smul]
    | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, map_add, add_smul, hx, hy]
  let eSep := envelopingSeparabilityIdempotent R A
  let τ : M →ₗ[A ⊗[R] B] A ⊗[R] M :=
    TauCeti.Algebra.TensorProduct.linearMapOfFactors M (actBilin eSep)
      (fun a m ↦ by rw [← hA a m, ← hact_A a eSep m, ← he2 a, hact_A_left])
      (fun b m ↦ by rw [← hB b m, hact_B])
  refine Module.Projective.of_split τ π ?_
  ext m
  rw [LinearMap.comp_apply, TauCeti.Algebra.TensorProduct.linearMapOfFactors_apply,
    TauCeti.Algebra.TensorProduct.linearMapOfFactors_apply, LinearMap.id_apply, hπ_act, he1,
    one_smul]

/-- **Relative Maschke tensor semisimplicity**: for an associative separable `R`-algebra `A` and
any semisimple `R`-algebra `B` over a commutative ring `R`, `A ⊗[R] B` is semisimple. -/
theorem IsAssociativeSeparable.isSemisimpleRing_tensorProduct (R A B : Type*) [CommRing R]
    [Ring A] [Algebra R A] [Ring B] [Algebra R B] [IsAssociativeSeparable R A]
    [IsSemisimpleRing B] : IsSemisimpleRing (A ⊗[R] B) := by
  rw [isSemisimpleRing_iff_forall_projective]
  intro M _ _
  let _ : Module R M := Module.compHom M (algebraMap R (A ⊗[R] B))
  have : IsScalarTower R (A ⊗[R] B) M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let mAM : Module A M := TauCeti.Algebra.TensorProduct.moduleLeft (k := R) (A := A) (B := B) M
  let mBM : Module B M := TauCeti.Algebra.TensorProduct.moduleRight (k := R) (A := A) (B := B) M
  have hstAM := TauCeti.Algebra.TensorProduct.moduleLeftIsScalarTower (k := R) (A := A) (B := B) M
  have hstBM := TauCeti.Algebra.TensorProduct.moduleRightIsScalarTower (k := R) (A := A) (B := B) M
  exact @isProjective_over_tensor_of_actions R A B _ _ _ _ _ _ _ M _ _ _ mAM hstAM mBM hstBM
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Symmetric relative Maschke tensor semisimplicity: `B ⊗[R] A` is semisimple when `B` is
semisimple and `A` is associative separable over `R`. -/
theorem IsAssociativeSeparable.isSemisimpleRing_tensorProduct_right (R B A : Type*) [CommRing R]
    [Ring B] [Algebra R B] [Ring A] [Algebra R A] [IsSemisimpleRing B]
    [IsAssociativeSeparable R A] : IsSemisimpleRing (B ⊗[R] A) :=
  have := IsAssociativeSeparable.isSemisimpleRing_tensorProduct R A B
  (Algebra.TensorProduct.comm R A B).toRingEquiv.isSemisimpleRing

/-- Over a commutative semisimple ring `R`, every associative separable `R`-algebra `A` is a
semisimple ring. -/
theorem IsAssociativeSeparable.isSemisimpleRing (R A : Type*) [CommRing R] [IsSemisimpleRing R]
    [Ring A] [Algebra R A] [IsAssociativeSeparable R A] : IsSemisimpleRing A :=
  have := IsAssociativeSeparable.isSemisimpleRing_tensorProduct R A R
  (Algebra.TensorProduct.rid R R A).toRingEquiv.isSemisimpleRing

/-- Over a field `K`, an associative `K`-algebra `A` is associative separable over `K` if and only
if its enveloping algebra `A ⊗[K] Aᵐᵒᵖ` is a semisimple ring. -/
theorem isAssociativeSeparable_iff_isSemisimpleRing_enveloping (K A : Type*) [Field K] [Ring A]
    [Algebra K A] : IsAssociativeSeparable K A ↔ IsSemisimpleRing (A ⊗[K] Aᵐᵒᵖ) := by
  refine ⟨fun _ ↦ IsAssociativeSeparable.isSemisimpleRing K (A ⊗[K] Aᵐᵒᵖ), fun _ ↦ ?_⟩
  exact ((tfae_isAssociativeSeparable K A).out 3 1).mp
    (Module.projective_of_isSemisimpleRing (A ⊗[K] Aᵐᵒᵖ) (TauCeti.Bimodule (AlgHom.id K A)))

end RelativeMaschke

/-! ### 2. Geometric Semisimplicity and Linear Retraction Descent -/

section GeometricallySemisimple

/-- An associative `K`-algebra `A` is *geometrically semisimple* over `K` if `L ⊗[K] A` is
semisimple for every field extension `L / K` in universe `u`. -/
class IsGeometricallySemisimple (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A] :
    Prop where
  /-- Semisimplicity of `L ⊗[K] A` for every field extension `L / K` in universe `u`. -/
  out : ∀ (L : Type u) [Field L] [Algebra K L], IsSemisimpleRing (L ⊗[K] A)

/-- Characterization of `Algebra.IsGeometricallySemisimple K A` via semisimplicity of `L ⊗[K] A`
for every field extension `L / K` in universe `u`. -/
@[simp, grind =]
theorem isGeometricallySemisimple_iff (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A] :
    IsGeometricallySemisimple K A ↔
      ∀ (L : Type u) [Field L] [Algebra K L], IsSemisimpleRing (L ⊗[K] A) :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- Base change `L ⊗[K] A` along any field extension `L / K` in universe `u` is semisimple. -/
theorem IsGeometricallySemisimple.isSemisimpleRing_baseChange (K L : Type u) (A : Type v)
    [Field K] [Field L] [Algebra K L] [Ring A] [Algebra K A] [IsGeometricallySemisimple K A] :
    IsSemisimpleRing (L ⊗[K] A) := IsGeometricallySemisimple.out L

/-- Every geometrically semisimple `K`-algebra `A` is semisimple (specializing `L = K`). -/
theorem IsGeometricallySemisimple.isSemisimpleRing (K : Type u) (A : Type v) [Field K] [Ring A]
    [Algebra K A] [IsGeometricallySemisimple K A] : IsSemisimpleRing A :=
  have := IsGeometricallySemisimple.isSemisimpleRing_baseChange K K A
  (Algebra.TensorProduct.lid K A).toRingEquiv.isSemisimpleRing

/-- Base change `L ⊗[K] A` of an associative separable `K`-algebra to any field `L : Type w` is
semisimple. -/
theorem IsAssociativeSeparable.isSemisimpleRing_fieldBaseChange (K : Type u) (L : Type w)
    (A : Type v) [Field K] [Field L] [Algebra K L] [Ring A] [Algebra K A]
    [IsAssociativeSeparable K A] : IsSemisimpleRing (L ⊗[K] A) :=
  IsAssociativeSeparable.isSemisimpleRing_tensorProduct_right K L A

/-- Every associative separable `K`-algebra is geometrically semisimple over `K`. -/
theorem IsAssociativeSeparable.isGeometricallySemisimple (K : Type u) (A : Type v) [Field K]
    [Ring A] [Algebra K A] [IsAssociativeSeparable K A] : IsGeometricallySemisimple K A :=
  ⟨fun L _ _ ↦ IsAssociativeSeparable.isSemisimpleRing_fieldBaseChange K L A⟩

/-- Every field `K` is geometrically semisimple over itself. -/
instance instIsGeometricallySemisimpleSelf (K : Type u) [Field K] :
    IsGeometricallySemisimple K K := IsAssociativeSeparable.isGeometricallySemisimple K K

end GeometricallySemisimple

end Algebra

namespace AlgEquiv

/-- `K`-algebra equivalences preserve `Algebra.IsGeometricallySemisimple`. -/
theorem isGeometricallySemisimple_iff {K : Type u} {A : Type v} {B : Type w} [Field K]
    [Ring A] [Ring B] [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) :
    Algebra.IsGeometricallySemisimple K A ↔ Algebra.IsGeometricallySemisimple K B := by
  rw [Algebra.isGeometricallySemisimple_iff, Algebra.isGeometricallySemisimple_iff]
  refine ⟨fun h L _ _ ↦ ?_, fun h L _ _ ↦ ?_⟩
  · have := h L
    exact (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[K] L) e).toRingEquiv.isSemisimpleRing
  · have := h L
    exact (Algebra.TensorProduct.congr
      (AlgEquiv.refl : L ≃ₐ[K] L) e.symm).toRingEquiv.isSemisimpleRing

end AlgEquiv

namespace Algebra

section GeometricallySemisimplePermanence

variable {K : Type u} [Field K]

/-- Binary products of geometrically semisimple `K`-algebras are geometrically semisimple. -/
instance instIsGeometricallySemisimpleProd {A : Type v} {B : Type w} [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] [IsGeometricallySemisimple K A] [IsGeometricallySemisimple K B] :
    IsGeometricallySemisimple K (A × B) := by
  refine ⟨fun L _ _ ↦ ?_⟩
  have := IsGeometricallySemisimple.isSemisimpleRing_baseChange K L A
  have := IsGeometricallySemisimple.isSemisimpleRing_baseChange K L B
  exact (Algebra.TensorProduct.prodRight K L L A B).symm.toRingEquiv.isSemisimpleRing

/-- Finite products of geometrically semisimple `K`-algebras are geometrically semisimple. -/
instance instIsGeometricallySemisimplePi {ι : Type*} [Finite ι] (A : ι → Type v)
    [∀ i, Ring (A i)] [∀ i, Algebra K (A i)] [∀ i, IsGeometricallySemisimple K (A i)] :
    IsGeometricallySemisimple K (∀ i, A i) := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun L _ _ ↦ ?_⟩
  have (i : ι) : IsSemisimpleRing (L ⊗[K] A i) :=
    IsGeometricallySemisimple.isSemisimpleRing_baseChange K L (A i)
  exact (Algebra.TensorProduct.piRight K L L A).symm.toRingEquiv.isSemisimpleRing

/-- The opposite algebra `Aᵐᵒᵖ` of a geometrically semisimple `K`-algebra `A` is geometrically
semisimple over `K`. -/
instance instIsGeometricallySemisimpleMulOpposite {A : Type v} [Ring A] [Algebra K A]
    [IsGeometricallySemisimple K A] : IsGeometricallySemisimple K Aᵐᵒᵖ := by
  refine ⟨fun L _ _ ↦ ?_⟩
  have := IsGeometricallySemisimple.isSemisimpleRing_baseChange K L A
  exact (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv K L A).symm.toRingEquiv.isSemisimpleRing

variable (K) in
/-- `Aᵐᵒᵖ` is geometrically semisimple over `K` iff `A` is geometrically semisimple over `K`. -/
theorem isGeometricallySemisimple_mulOpposite_iff (A : Type v) [Ring A] [Algebra K A] :
    IsGeometricallySemisimple K Aᵐᵒᵖ ↔ IsGeometricallySemisimple K A :=
  ⟨fun _ ↦ (AlgEquiv.isGeometricallySemisimple_iff (AlgEquiv.opOp K A)).symm.mp inferInstance,
    fun _ ↦ inferInstance⟩

/-- Every matrix algebra `Matrix n n A` over a finite decidable index type `n` and a geometrically
semisimple `K`-algebra `A` is geometrically semisimple over `K`. -/
instance instIsGeometricallySemisimpleMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Type v} [Ring A] [Algebra K A] [IsGeometricallySemisimple K A] :
    IsGeometricallySemisimple K (Matrix n n A) := by
  refine ⟨fun L _ _ ↦ ?_⟩
  have := IsGeometricallySemisimple.isSemisimpleRing_baseChange K L A
  let e₁ : Matrix n n (L ⊗[K] A) ≃ₐ[K] (L ⊗[K] A) ⊗[K] Matrix n n K :=
    matrixEquivTensor n K (L ⊗[K] A)
  let e₂ : (L ⊗[K] A) ⊗[K] Matrix n n K ≃ₐ[K] L ⊗[K] (A ⊗[K] Matrix n n K) :=
    (Algebra.TensorProduct.assoc K K K L A (Matrix n n K)).restrictScalars K
  let e₃ : L ⊗[K] (A ⊗[K] Matrix n n K) ≃ₐ[K] L ⊗[K] Matrix n n A :=
    Algebra.TensorProduct.congr AlgEquiv.refl (matrixEquivTensor n K A).symm
  exact ((e₁.trans e₂).trans e₃).toRingEquiv.isSemisimpleRing

end GeometricallySemisimplePermanence

section EnvelopingRetract

section SemiringRetract

variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [Semiring A] [Algebra R A]

/-- Explicit `R`-linear enveloping retraction map
`(S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ →ₗ[R] A ⊗[R] Aᵐᵒᵖ` induced by an `R`-linear map `π : S →ₗ[R] R`,
sending `(s₁ ⊗ₜ a) ⊗ₜ op (s₂ ⊗ₜ b)` to `π (s₁ * s₂) • (a ⊗ₜ op b)`. -/
noncomputable def envelopingRetract (π : S →ₗ[R] R) :
    (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ →ₗ[R] A ⊗[R] Aᵐᵒᵖ :=
  (_root_.TensorProduct.lid R (A ⊗[R] Aᵐᵒᵖ)).toLinearMap ∘ₗ
    π.rTensor (A ⊗[R] Aᵐᵒᵖ) ∘ₗ
      ((TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv R S A Aᵐᵒᵖ).symm.toLinearMap.comp
        (Algebra.TensorProduct.congr (AlgEquiv.refl : S ⊗[R] A ≃ₐ[S] S ⊗[R] A)
          (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv
            R S A).symm).toLinearMap).restrictScalars R

/-- Definitional unfolding of `Algebra.envelopingRetract π`. -/
theorem envelopingRetract_def (π : S →ₗ[R] R) :
    envelopingRetract (A := A) π =
      (_root_.TensorProduct.lid R (A ⊗[R] Aᵐᵒᵖ)).toLinearMap ∘ₗ
        π.rTensor (A ⊗[R] Aᵐᵒᵖ) ∘ₗ
          ((TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv
              R S A Aᵐᵒᵖ).symm.toLinearMap.comp
            (Algebra.TensorProduct.congr (AlgEquiv.refl : S ⊗[R] A ≃ₐ[S] S ⊗[R] A)
              (TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv
                R S A).symm).toLinearMap).restrictScalars R :=
  (rfl)

/-- Pure-tensor evaluation of `Algebra.envelopingRetract π`:
`(s₁ ⊗ₜ a) ⊗ₜ op (s₂ ⊗ₜ b)` maps to `π (s₁ * s₂) • (a ⊗ₜ op b)`. -/
@[simp, grind =] theorem envelopingRetract_tmul (π : S →ₗ[R] R) (s₁ s₂ : S) (a b : A) :
    envelopingRetract π ((s₁ ⊗ₜ[R] a) ⊗ₜ[S] op (s₂ ⊗ₜ[R] b)) =
      π (s₁ * s₂) • (a ⊗ₜ[R] op b) := by
  simp [envelopingRetract_def]

@[elab_as_elim]
private theorem envelopingRetract_induction
    {P : (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ → Prop}
    (w : (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ)
    (htmul : ∀ (s₁ s₂ : S) (x y : A), P ((s₁ ⊗ₜ[R] x) ⊗ₜ[S] op (s₂ ⊗ₜ[R] y)))
    (hadd : ∀ w₁ w₂, P w₁ → P w₂ → P (w₁ + w₂)) : P w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v =>
    induction u using TensorProduct.inductionOn with
    | tmul s₁ x =>
      obtain ⟨v', rfl⟩ := op_surjective v
      induction v' using TensorProduct.inductionOn with
      | tmul s₂ y => exact htmul s₁ s₂ x y
      | add p q hp hq => rw [op_add, TensorProduct.tmul_add]; exact hadd _ _ hp hq
    | add p q hp hq => rw [TensorProduct.add_tmul]; exact hadd _ _ hp hq
  | add x y hx hy => exact hadd x y hx hy

/-- Enveloping multiplication commutes with `envelopingRetract π` and scalar contraction
`s ⊗ₜ a ↦ π s • a`. -/
theorem mulOpLinear_envelopingRetract (π : S →ₗ[R] R) (w : (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ) :
    mulOpLinear R A (envelopingRetract π w) =
      _root_.TensorProduct.lid R A (π.rTensor A (mulOpLinear S (S ⊗[R] A) w)) :=
  envelopingRetract_induction w
    (fun s₁ s₂ x y ↦ by simp [envelopingRetract_tmul, Algebra.TensorProduct.tmul_mul_tmul])
    (fun x y hx hy ↦ by rw [map_add, map_add, map_add, map_add, map_add, hx, hy])

/-- Left outer multiplication by `(1 ⊗ₜ a) ⊗ₜ 1` intertwines with `a ⊗ₜ 1` under
`envelopingRetract π`. -/
theorem envelopingRetract_tmul_one_mul (π : S →ₗ[R] R) (a : A)
    (w : (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ) :
    envelopingRetract π ((((1 : S) ⊗ₜ[R] a) ⊗ₜ[S] (1 : (S ⊗[R] A)ᵐᵒᵖ)) * w) =
      (a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) * envelopingRetract π w :=
  envelopingRetract_induction w
    (fun s₁ s₂ x y ↦ by
      simp [Algebra.TensorProduct.tmul_mul_tmul, envelopingRetract_tmul])
    (fun x y hx hy ↦ by rw [mul_add, map_add, map_add, mul_add, hx, hy])

/-- Left outer multiplication by `1 ⊗ₜ op (1 ⊗ₜ a)` intertwines with `1 ⊗ₜ op a` under
`envelopingRetract π`. -/
theorem envelopingRetract_one_tmul_op_mul (π : S →ₗ[R] R) (a : A)
    (w : (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ) :
    envelopingRetract π (((1 : S ⊗[R] A) ⊗ₜ[S] op ((1 : S) ⊗ₜ[R] a)) * w) =
      ((1 : A) ⊗ₜ[R] op a) * envelopingRetract π w :=
  envelopingRetract_induction w
    (fun s₁ s₂ x y ↦ by
      simp [Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, envelopingRetract_tmul])
    (fun x y hx hy ↦ by rw [mul_add, map_add, map_add, mul_add, hx, hy])

/-- Any enveloping separability idempotent of `S ⊗[R] A` over `S` retracts along an `R`-linear map
`π : S →ₗ[R] R` with `π 1 = 1` to an enveloping separability idempotent of `A` over `R`. -/
theorem IsEnvelopingSeparabilityIdempotent.envelopingRetract {π : S →ₗ[R] R} (hπ : π 1 = 1)
    {e : (S ⊗[R] A) ⊗[S] (S ⊗[R] A)ᵐᵒᵖ} (he : IsEnvelopingSeparabilityIdempotent S e) :
    IsEnvelopingSeparabilityIdempotent R (Algebra.envelopingRetract π e) := by
  obtain ⟨he1, he2⟩ := (isEnvelopingSeparabilityIdempotent_iff S e).mp he
  rw [isEnvelopingSeparabilityIdempotent_iff]
  refine ⟨?_, fun a ↦ ?_⟩
  · rw [mulOpLinear_envelopingRetract, he1, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
      _root_.TensorProduct.lid_tmul, hπ, one_smul]
  · rw [← envelopingRetract_tmul_one_mul, ← envelopingRetract_one_tmul_op_mul, he2 ((1 : S) ⊗ₜ a)]

/-- **Linear retraction descent**: if `S ⊗[R] A` is associative separable over `S` and
`π : S →ₗ[R] R` satisfies `π 1 = 1`, then `A` is associative separable over `R`. -/
theorem isAssociativeSeparable_of_retract_baseChange (π : S →ₗ[R] R) (hπ : π 1 = 1)
    [IsAssociativeSeparable S (S ⊗[R] A)] : IsAssociativeSeparable R A :=
  ⟨⟨envelopingRetract π (envelopingSeparabilityIdempotent S (S ⊗[R] A)),
    (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent
      S (S ⊗[R] A)).envelopingRetract hπ⟩⟩

/-- When `S` admits an `R`-linear map `π : S →ₗ[R] R` with `π 1 = 1`, `A` is associative separable
over `R` if and only if `S ⊗[R] A` is associative separable over `S`. -/
theorem isAssociativeSeparable_iff_baseChange_of_retract (π : S →ₗ[R] R) (hπ : π 1 = 1) :
    IsAssociativeSeparable R A ↔ IsAssociativeSeparable S (S ⊗[R] A) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ isAssociativeSeparable_of_retract_baseChange π hπ⟩

end SemiringRetract
/-- Over a field `K`, for every nontrivial commutative `K`-algebra `L`, `L ⊗[K] A` is associative
separable over `L` if and only if `A` is associative separable over `K`. -/
theorem isAssociativeSeparable_baseChange_iff (K L A : Type*) [Field K] [CommRing L] [Algebra K L]
    [Nontrivial L] [Ring A] [Algebra K A] :
    IsAssociativeSeparable L (L ⊗[K] A) ↔ IsAssociativeSeparable K A := by
  have hinj : LinearMap.ker (Algebra.linearMap K L) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K L))
  obtain ⟨π, hπ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective hinj
  have hπ1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ (1 : K)
  exact (isAssociativeSeparable_iff_baseChange_of_retract (A := A) π hπ1).symm

end EnvelopingRetract

/-! ### 3. Bourbaki--Chevalley--Auslander--Goldman Theorem and Perfect-Field Corollaries -/

section BourbakiChevalley

/-- Finite products `∀ i : ι, A i` of associative separable `R`-algebras are associative separable
over `R`. -/
instance instIsAssociativeSeparablePi {R : Type*} [CommSemiring R] {ι : Type*} [Finite ι]
    (A : ι → Type*) [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, IsAssociativeSeparable R (A i)] : IsAssociativeSeparable R (∀ i, A i) := by
  classical
  cases nonempty_fintype ι
  let ιMap (i : ι) : A i →ₗ[R] ∀ j, A j := LinearMap.single R A i
  let ιOp (i : ι) : (A i)ᵐᵒᵖ →ₗ[R] (∀ j, A j)ᵐᵒᵖ :=
    (opLinearEquiv R).toLinearMap.comp ((ιMap i).comp (opLinearEquiv R).symm.toLinearMap)
  have hlmul (i : ι) (z : A i ⊗[R] (A i)ᵐᵒᵖ) :
      mulOpLinear R (∀ j, A j) (_root_.TensorProduct.map (ιMap i) (ιOp i) z) =
        ιMap i (mulOpLinear R (A i) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x c => simp [ιMap, ιOp, Pi.single_mul]
    | add u v hu hv => simp [hu, hv]
  have hact (i : ι) (u : ∀ j, A j) (v : (∀ j, A j)ᵐᵒᵖ) (z : A i ⊗[R] (A i)ᵐᵒᵖ) :
      (u ⊗ₜ[R] v) * _root_.TensorProduct.map (ιMap i) (ιOp i) z =
        _root_.TensorProduct.map (ιMap i) (ιOp i)
          ((Pi.evalAlgHom R A i u ⊗ₜ[R] (Pi.evalAlgHom R A i).op v) * z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x c =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, _root_.TensorProduct.map_tmul]
      refine congrArg₂ _ ?_ (unop_injective ?_)
      · ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [ιMap, Pi.single_eq_of_ne, *]
      · ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [ιMap, ιOp, Pi.single_eq_of_ne, *]
    | add p q hp hq => simp [mul_add, hp, hq]
  have hi (i : ι) := (isEnvelopingSeparabilityIdempotent_iff R
    (envelopingSeparabilityIdempotent R (A i))).mp
    (isEnvelopingSeparabilityIdempotent_envelopingSeparabilityIdempotent R (A i))
  refine ⟨⟨∑ i : ι, _root_.TensorProduct.map (ιMap i) (ιOp i)
      (envelopingSeparabilityIdempotent R (A i)),
    (isEnvelopingSeparabilityIdempotent_iff R _).mpr ⟨?_, fun b ↦ ?_⟩⟩⟩
  · rw [map_sum]; simp_rw [hlmul, (hi _).1]; ext j; simp [ιMap, Finset.sum_apply]
  · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hact, hact, show (Pi.evalAlgHom R A i).op (1 : (∀ j, A j)ᵐᵒᵖ) = 1 from map_one _, map_one,
      Pi.evalAlgHom_apply, show (Pi.evalAlgHom R A i).op (op b) = op (b i) from rfl, (hi i).2 (b i)]

/-- Over an algebraically closed field `K`, a finite-dimensional associative `K`-algebra `A` is
associative separable over `K` if and only if `A` is a semisimple ring. -/
theorem isAssociativeSeparable_iff_isSemisimpleRing_of_isAlgClosed (K A : Type*) [Field K]
    [IsAlgClosed K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    IsAssociativeSeparable K A ↔ IsSemisimpleRing A := by
  refine ⟨fun _ ↦ IsAssociativeSeparable.isSemisimpleRing K A, fun _ ↦ ?_⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K A
  have (i : Fin n) : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (hd i).out⟩⟩
  have (i : Fin n) : IsAssociativeSeparable K (Matrix (Fin (d i)) (Fin (d i)) K) :=
    IsAssociativeSeparable.matrix K (Fin (d i))
  exact (AlgEquiv.isAssociativeSeparable_iff e).mpr inferInstance

/-- **Bourbaki--Chevalley--Auslander--Goldman theorem**: for a finite-dimensional associative
`K`-algebra `A` over a field `K`, associative separability, geometric semisimplicity,
semisimplicity of `AlgebraicClosure K ⊗[K] A`, semisimplicity of `B ⊗[K] A` for all commutative
semisimple `K`-algebras `B`, and semisimplicity of `A ⊗[K] Aᵐᵒᵖ` are equivalent. -/
theorem tfae_isAssociativeSeparable_of_finiteDimensional (K : Type u) (A : Type v) [Field K]
    [Ring A] [Algebra K A] [FiniteDimensional K A] :
    List.TFAE
      [IsAssociativeSeparable K A,
        IsGeometricallySemisimple K A,
        IsSemisimpleRing (AlgebraicClosure K ⊗[K] A),
        ∀ (B : Type u) [CommRing B] [Algebra K B] [IsSemisimpleRing B],
          IsSemisimpleRing (B ⊗[K] A),
        IsSemisimpleRing (A ⊗[K] Aᵐᵒᵖ)] := by
  tfae_have 1 ↔ 5 := isAssociativeSeparable_iff_isSemisimpleRing_enveloping K A
  tfae_have 1 → 4 := fun _ B _ _ _ ↦ IsAssociativeSeparable.isSemisimpleRing_tensorProduct_right
    K B A
  tfae_have 4 → 2 := fun h ↦ ⟨fun L _ _ ↦ h L⟩
  tfae_have 2 → 3 := fun _ ↦
    IsGeometricallySemisimple.isSemisimpleRing_baseChange K (AlgebraicClosure K) A
  tfae_have 3 → 1 := fun _ ↦ by
    have : IsAssociativeSeparable (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] A) :=
      (isAssociativeSeparable_iff_isSemisimpleRing_of_isAlgClosed
        (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] A)).mpr inferInstance
    exact (isAssociativeSeparable_baseChange_iff K (AlgebraicClosure K) A).mp inferInstance
  tfae_finish

/-- For a finite-dimensional associative `K`-algebra `A`, geometric semisimplicity over `K` is
equivalent to associative separability over `K`. -/
theorem isGeometricallySemisimple_iff_isAssociativeSeparable (K : Type u) (A : Type v) [Field K]
    [Ring A] [Algebra K A] [FiniteDimensional K A] :
    IsGeometricallySemisimple K A ↔ IsAssociativeSeparable K A :=
  (tfae_isAssociativeSeparable_of_finiteDimensional K A).out 2 1

/-- A finite-dimensional `K`-algebra `A` is associative separable over `K` if and only if
`AlgebraicClosure K ⊗[K] A` is semisimple. -/
theorem isAssociativeSeparable_iff_isSemisimpleRing_algebraicClosure_baseChange (K : Type u)
    (A : Type v) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    IsAssociativeSeparable K A ↔ IsSemisimpleRing (AlgebraicClosure K ⊗[K] A) :=
  (tfae_isAssociativeSeparable_of_finiteDimensional K A).out 1 3

/-- A finite-dimensional `K`-algebra `A` is associative separable over `K` if and only if
`B ⊗[K] A` is semisimple for every commutative semisimple `K`-algebra `B` in universe `u`. -/
theorem isAssociativeSeparable_iff_forall_isSemisimpleRing_baseChange (K : Type u) (A : Type v)
    [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    IsAssociativeSeparable K A ↔
      ∀ (B : Type u) [CommRing B] [Algebra K B] [IsSemisimpleRing B],
        IsSemisimpleRing (B ⊗[K] A) :=
  (tfae_isAssociativeSeparable_of_finiteDimensional K A).out 1 4

end BourbakiChevalley

section PerfectFieldChevalley

@[instance_reducible]
private noncomputable def centerFieldOfDivisionRing (K D : Type*) [CommSemiring K]
    [DivisionRing D] [Algebra K D] : Field (Subalgebra.center K D) where
  inv a := ⟨a⁻¹, Set.inv_mem_center a.prop⟩
  mul_inv_cancel _ ha := Subtype.ext <| mul_inv_cancel₀ <| Subtype.coe_injective.ne ha
  div a b := ⟨a / b, Set.div_mem_center a.prop b.prop⟩
  div_eq_mul_inv _ _ := Subtype.ext <| div_eq_mul_inv _ _
  inv_zero := Subtype.ext inv_zero
  nnqsmul := _; nnqsmul_def := fun _ _ ↦ rfl; qsmul := _; qsmul_def := fun _ _ ↦ rfl

/-- Over a perfect field `K`, every finite-dimensional division `K`-algebra `D` is associative
separable over `K`. -/
theorem IsAssociativeSeparable.of_divisionRing_of_perfectField (K D : Type*) [Field K]
    [PerfectField K] [DivisionRing D] [Algebra K D] [FiniteDimensional K D] :
    IsAssociativeSeparable K D := by
  let Z := Subalgebra.center K D
  have : Module.Finite K Z := inferInstance
  let _ : Field Z := centerFieldOfDivisionRing K D
  have : Algebra.IsAlgebraic K Z := Algebra.IsAlgebraic.of_finite K Z
  have : Algebra.IsSeparable K Z := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified K Z := Algebra.FormallyUnramified.of_isSeparable K Z
  have : Module.FinitePresentation K Z := Module.finitePresentation_of_projective K Z
  have : IsAssociativeSeparable K Z :=
    (isAssociativeSeparable_iff_isSeparableAlgebra K Z).mpr
      ((isSeparableAlgebra_iff_formallyUnramified K Z).mpr inferInstance)
  have : FiniteDimensional Z D := Subalgebra.finite_centerAlgebra_of_finite
  have : IsAzumaya Z D := IsSimpleRing.isAzumaya Z D
  have : Nonempty (Fin (Module.finrank Z D)) := Fin.pos_iff_nonempty.mp Module.finrank_pos
  have : IsSemisimpleRing Z := IsAssociativeSeparable.isSemisimpleRing Z Z
  have : IsSemisimpleRing (D ⊗[Z] Dᵐᵒᵖ) :=
    (TauCeti.Algebra.tensorOpAlgEquivMatrix Z D rfl).symm.toRingEquiv.isSemisimpleRing
  have : IsAssociativeSeparable Z D :=
    (isAssociativeSeparable_iff_isSemisimpleRing_enveloping Z D).mpr inferInstance
  exact IsAssociativeSeparable.trans K Z D

/-- Over a perfect field `K`, a finite-dimensional associative `K`-algebra `A` is associative
separable over `K` if and only if `A` is a semisimple ring. -/
theorem isAssociativeSeparable_iff_isSemisimpleRing_of_perfectField (K A : Type*) [Field K]
    [PerfectField K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    IsAssociativeSeparable K A ↔ IsSemisimpleRing A := by
  refine ⟨fun _ ↦ IsAssociativeSeparable.isSemisimpleRing K A, fun _ ↦ ?_⟩
  obtain ⟨n, D, d, hD_div, hD_alg, hD_fin, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite K A
  let _ := hD_div; let _ := hD_alg; have := hD_fin
  have (i : Fin n) : IsAssociativeSeparable K (D i) :=
    IsAssociativeSeparable.of_divisionRing_of_perfectField K (D i)
  have (i : Fin n) : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (hd i).out⟩⟩
  have (i : Fin n) : IsAssociativeSeparable K (Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
    have : IsAssociativeSeparable K (Matrix (Fin (d i)) (Fin (d i)) K) :=
      IsAssociativeSeparable.matrix K (Fin (d i))
    exact IsAssociativeSeparable.of_algEquiv (matrixEquivTensor (Fin (d i)) K (D i)).symm
  exact (AlgEquiv.isAssociativeSeparable_iff e).mpr inferInstance

/-- Over a perfect field `K`, a finite-dimensional associative `K`-algebra `A` is geometrically
semisimple over `K` if and only if `A` is a semisimple ring. -/
theorem isGeometricallySemisimple_iff_isSemisimpleRing_of_perfectField (K : Type u) (A : Type v)
    [Field K] [PerfectField K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    IsGeometricallySemisimple K A ↔ IsSemisimpleRing A :=
  (isGeometricallySemisimple_iff_isAssociativeSeparable K A).trans
    (isAssociativeSeparable_iff_isSemisimpleRing_of_perfectField K A)

/-- Over a field `K` of characteristic zero, a finite-dimensional associative `K`-algebra `A` is
associative separable over `K` if and only if `A` is a semisimple ring. -/
theorem isAssociativeSeparable_iff_isSemisimpleRing_of_charZero (K A : Type*) [Field K]
    [CharZero K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    IsAssociativeSeparable K A ↔ IsSemisimpleRing A :=
  isAssociativeSeparable_iff_isSemisimpleRing_of_perfectField K A

end PerfectFieldChevalley

end Algebra

namespace IsSemisimpleRing

/-- **Chevalley's tensor product theorem**: over a perfect field `K`, `A ⊗[K] B` is semisimple
whenever `A` is finite-dimensional semisimple over `K` and `B` is semisimple over `K`. -/
theorem tensorProduct_of_perfectField (K A B : Type*) [Field K] [PerfectField K] [Ring A]
    [Algebra K A] [FiniteDimensional K A] [Ring B] [Algebra K B] [IsSemisimpleRing A]
    [IsSemisimpleRing B] : IsSemisimpleRing (A ⊗[K] B) := by
  have : Algebra.IsAssociativeSeparable K A :=
    (Algebra.isAssociativeSeparable_iff_isSemisimpleRing_of_perfectField K A).mpr inferInstance
  exact Algebra.IsAssociativeSeparable.isSemisimpleRing_tensorProduct K A B

/-- **Chevalley's theorem in characteristic zero**: over a characteristic-zero field `K`,
`A ⊗[K] B` is semisimple for finite-dimensional semisimple `A` and semisimple `B`. -/
theorem tensorProduct_of_charZero (K A B : Type*) [Field K] [CharZero K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [Ring B] [Algebra K B] [IsSemisimpleRing A] [IsSemisimpleRing B] :
    IsSemisimpleRing (A ⊗[K] B) :=
  tensorProduct_of_perfectField K A B

end IsSemisimpleRing

/-! ### 4. Purely Inseparable Quadratic Field Counterexample over `RatFunc (ZMod 2)` -/

namespace Algebra

section InseparableCounterexample

/-- The purely inseparable monic quadratic polynomial `X ^ 2 - C RatFunc.X` over
`RatFunc (ZMod 2)`. -/
noncomputable def inseparableQuadraticPoly : (RatFunc (ZMod 2))[X] :=
  X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2))

/-- Definitional unfolding of `Algebra.inseparableQuadraticPoly`. -/
theorem inseparableQuadraticPoly_def :
    inseparableQuadraticPoly = (X ^ 2 - C (RatFunc.X : RatFunc (ZMod 2))) := (rfl)

/-- `inseparableQuadraticPoly` is monic. -/
theorem monic_inseparableQuadraticPoly : inseparableQuadraticPoly.Monic :=
  inseparableQuadraticPoly_def ▸ monic_X_pow_sub_C (RatFunc.X : RatFunc (ZMod 2)) (by decide)

/-- `inseparableQuadraticPoly` has polynomial `degree` equal to `2`. -/
@[simp, grind =] theorem degree_inseparableQuadraticPoly : inseparableQuadraticPoly.degree = 2 := by
  rw [inseparableQuadraticPoly_def, degree_X_pow_sub_C (by decide) (RatFunc.X : RatFunc (ZMod 2))]
  rfl

private theorem natDegree_inseparableQuadraticPoly : inseparableQuadraticPoly.natDegree = 2 :=
  natDegree_eq_of_degree_eq_some degree_inseparableQuadraticPoly

/-- `inseparableQuadraticPoly` has no root in `RatFunc (ZMod 2)`. -/
theorem not_isRoot_inseparableQuadraticPoly (r : RatFunc (ZMod 2)) :
    ¬ inseparableQuadraticPoly.IsRoot r := by
  rw [inseparableQuadraticPoly_def, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
  intro hr
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [zero_pow (by decide)] at hr; exact RatFunc.X_ne_zero hr.symm
  have hdeg := congrArg RatFunc.intDegree hr
  rw [sq, RatFunc.intDegree_mul hr0 hr0, RatFunc.intDegree_X] at hdeg
  omega

/-- `inseparableQuadraticPoly` (`X ^ 2 - T`) is irreducible over `RatFunc (ZMod 2)`. -/
theorem irreducible_inseparableQuadraticPoly : Irreducible inseparableQuadraticPoly :=
  irreducible_of_degree_le_three_of_not_isRoot
    (by rw [natDegree_inseparableQuadraticPoly]; decide) not_isRoot_inseparableQuadraticPoly

/-- The purely inseparable quadratic field extension `K[X] / (X ^ 2 - T)` over
`K = RatFunc (ZMod 2)`. -/
abbrev InseparableQuadraticField : Type := AdjoinRoot inseparableQuadraticPoly

/-- Fact instance recording irreducibility of `inseparableQuadraticPoly`, endowing
`InseparableQuadraticField` with its canonical `AdjoinRoot.instField` field structure. -/
instance instFactIrreducibleInseparableQuadraticPoly :
    Fact (Irreducible inseparableQuadraticPoly) :=
  ⟨irreducible_inseparableQuadraticPoly⟩

/-- `InseparableQuadraticField` is a field. -/
theorem isField_inseparableQuadraticField : IsField InseparableQuadraticField :=
  Field.toIsField _

/-- `InseparableQuadraticField` is a semisimple ring. -/
instance instIsSemisimpleRingInseparableQuadraticField :
    IsSemisimpleRing InseparableQuadraticField := inferInstance

/-- `InseparableQuadraticField` is finite-dimensional over `RatFunc (ZMod 2)`. -/
instance instFiniteDimensionalInseparableQuadraticField :
    FiniteDimensional (RatFunc (ZMod 2)) InseparableQuadraticField :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis' monic_inseparableQuadraticPoly).basis

/-- `InseparableQuadraticField` has dimension `2` over `RatFunc (ZMod 2)`. -/
theorem finrank_inseparableQuadraticField :
    Module.finrank (RatFunc (ZMod 2)) InseparableQuadraticField = 2 := by
  rw [(AdjoinRoot.powerBasis' monic_inseparableQuadraticPoly).finrank,
    AdjoinRoot.powerBasis'_dim, natDegree_inseparableQuadraticPoly]

/-- The nonzero square-zero element `root ⊗ₜ 1 - 1 ⊗ₜ root` inside the self-tensor product
`InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField`. -/
noncomputable def inseparableTensorNilpotent :
    InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField :=
  AdjoinRoot.root inseparableQuadraticPoly ⊗ₜ[RatFunc (ZMod 2)] 1 -
    1 ⊗ₜ[RatFunc (ZMod 2)] AdjoinRoot.root inseparableQuadraticPoly

/-- Definitional unfolding of `Algebra.inseparableTensorNilpotent`. -/
theorem inseparableTensorNilpotent_def :
    inseparableTensorNilpotent =
      AdjoinRoot.root inseparableQuadraticPoly ⊗ₜ[RatFunc (ZMod 2)] 1 -
        1 ⊗ₜ[RatFunc (ZMod 2)] AdjoinRoot.root inseparableQuadraticPoly := (rfl)

/-- `inseparableTensorNilpotent` is nonzero in
`InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField`. -/
theorem inseparableTensorNilpotent_ne_zero : inseparableTensorNilpotent ≠ 0 := by
  intro h
  let hm := monic_inseparableQuadraticPoly
  let l0 : InseparableQuadraticField →ₗ[RatFunc (ZMod 2)] RatFunc (ZMod 2) :=
    (Polynomial.lcoeff (RatFunc (ZMod 2)) 0).comp (AdjoinRoot.modByMonicHom hm)
  let l1 : InseparableQuadraticField →ₗ[RatFunc (ZMod 2)] RatFunc (ZMod 2) :=
    (Polynomial.lcoeff (RatFunc (ZMod 2)) 1).comp (AdjoinRoot.modByMonicHom hm)
  let φ := TensorProduct.dualDistrib (RatFunc (ZMod 2))
    InseparableQuadraticField InseparableQuadraticField (l1 ⊗ₜ l0)
  have h0 := congrArg φ h
  have hd1 : (1 : (RatFunc (ZMod 2))[X]) %ₘ inseparableQuadraticPoly = 1 :=
    (modByMonic_eq_self_iff hm).mpr (by rw [degree_one, degree_inseparableQuadraticPoly]; decide)
  have hdX : (X : (RatFunc (ZMod 2))[X]) %ₘ inseparableQuadraticPoly = X :=
    (modByMonic_eq_self_iff hm).mpr (by rw [degree_X, degree_inseparableQuadraticPoly]; decide)
  have hl0_1 : l0 1 = 1 := by
    change ((AdjoinRoot.modByMonicHom hm) (AdjoinRoot.mk inseparableQuadraticPoly 1)).coeff 0 = 1
    rw [AdjoinRoot.modByMonicHom_mk, hd1]; simp
  have hl1_1 : l1 1 = 0 := by
    change ((AdjoinRoot.modByMonicHom hm) (AdjoinRoot.mk inseparableQuadraticPoly 1)).coeff 1 = 0
    rw [AdjoinRoot.modByMonicHom_mk, hd1, ← C_1]; exact coeff_C_of_ne_zero (by decide)
  have hl1_x : l1 (AdjoinRoot.root inseparableQuadraticPoly) = 1 := by
    change ((AdjoinRoot.modByMonicHom hm) (AdjoinRoot.mk inseparableQuadraticPoly X)).coeff 1 = 1
    rw [AdjoinRoot.modByMonicHom_mk, hdX, coeff_X_one]
  rw [inseparableTensorNilpotent_def, map_sub, map_zero] at h0
  change l1 (AdjoinRoot.root inseparableQuadraticPoly) * l0 1 -
      l1 1 * l0 (AdjoinRoot.root inseparableQuadraticPoly) = 0 at h0
  rw [hl1_x, hl0_1, hl1_1, mul_one, zero_mul, sub_zero] at h0
  exact one_ne_zero h0

/-- `inseparableTensorNilpotent` squares to `0` in characteristic `2`. -/
@[simp, grind =] theorem inseparableTensorNilpotent_sq : inseparableTensorNilpotent ^ 2 = 0 := by
  let x : InseparableQuadraticField := AdjoinRoot.root inseparableQuadraticPoly
  let u : InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField := x ⊗ₜ 1
  let v : InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField := 1 ⊗ₜ x
  have hx2 : x ^ 2 = (RatFunc.X : RatFunc (ZMod 2)) • (1 : InseparableQuadraticField) := by
    have hroot := AdjoinRoot.eval₂_root inseparableQuadraticPoly
    rw [inseparableQuadraticPoly_def, eval₂_sub, eval₂_X_pow, eval₂_C] at hroot
    rw [Algebra.smul_def, mul_one]; exact sub_eq_zero.mp hroot
  have huv2 : u ^ 2 = v ^ 2 := by
    have hu : u ^ 2 = (x ^ 2) ⊗ₜ 1 := by simp [u, sq, Algebra.TensorProduct.tmul_mul_tmul]
    have hv : v ^ 2 = 1 ⊗ₜ (x ^ 2) := by simp [v, sq, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hu, hv, hx2, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  have h2 : (2 : InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField) = 0 := by
    let f : ZMod 2 →+* InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField :=
      (algebraMap (RatFunc (ZMod 2)) _).comp (algebraMap (ZMod 2) (RatFunc (ZMod 2)))
    have hf : f (2 : ZMod 2) = f 0 := congrArg f (by decide : (2 : ZMod 2) = 0)
    rwa [map_ofNat, map_zero] at hf
  calc inseparableTensorNilpotent ^ 2 = (u - v) ^ 2 := rfl
    _ = (u ^ 2 - v ^ 2) + 2 * v * (v - u) := by ring
    _ = 0 := by rw [huv2, sub_self, h2, zero_mul, zero_mul, add_zero]

/-- The tensor square `InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField`
is NOT reduced. -/
theorem not_isReduced_tensor_inseparableQuadraticField :
    ¬ IsReduced (InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField) := by
  intro hred
  have : IsReduced (InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField) := hred
  exact inseparableTensorNilpotent_ne_zero
    (IsNilpotent.eq_zero ⟨2, inseparableTensorNilpotent_sq⟩)

/-- `InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField` is NOT semisimple. -/
theorem not_isSemisimpleRing_tensor_inseparableQuadraticField :
    ¬ IsSemisimpleRing
        (InseparableQuadraticField ⊗[RatFunc (ZMod 2)] InseparableQuadraticField) :=
  fun _ ↦ not_isReduced_tensor_inseparableQuadraticField inferInstance

/-- `InseparableQuadraticField` is NOT geometrically semisimple over `RatFunc (ZMod 2)`. -/
theorem not_isGeometricallySemisimple_inseparableQuadraticField :
    ¬ IsGeometricallySemisimple (RatFunc (ZMod 2)) InseparableQuadraticField := fun _ ↦
  not_isSemisimpleRing_tensor_inseparableQuadraticField
    (IsGeometricallySemisimple.isSemisimpleRing_baseChange
      (RatFunc (ZMod 2)) InseparableQuadraticField InseparableQuadraticField)

/-- `InseparableQuadraticField` is NOT associative separable over `RatFunc (ZMod 2)`. -/
theorem not_isAssociativeSeparable_inseparableQuadraticField :
    ¬ IsAssociativeSeparable (RatFunc (ZMod 2)) InseparableQuadraticField := fun _ ↦
  not_isGeometricallySemisimple_inseparableQuadraticField
    (IsAssociativeSeparable.isGeometricallySemisimple
      (RatFunc (ZMod 2)) InseparableQuadraticField)

end InseparableCounterexample
end Algebra
end
