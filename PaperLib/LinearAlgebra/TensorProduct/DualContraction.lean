module

public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.TensorProduct.Basic

import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.LinearAlgebra.TensorProduct.Dual
import TauCeti.LinearAlgebra.TensorProduct.Intersection

/-!
# Dual-Tensor Contractions, Transposes, and Slice Submodules

This module develops bilinear pairing contractions, fiber contractions with quotient descent,
dual-tensor transposes, four-way subspace-tensor membership criteria, and pure-tensor slice
submodules on top of `Mathlib.LinearAlgebra.Contraction` and
`TauCeti.LinearAlgebra.TensorProduct.Basic`:

1. **Reflexive transpose equivalence and right-factor contraction naturality**:
   `LinearMap.dualMapEquiv` giving `(M →ₗ[k] N) ≃ₗ[k] (Dual k N →ₗ[k] Dual k M)` for reflexive
   modules over a commutative semiring, together with `LinearMap.tensorComponent_lTensor` and
   `LinearMap.tensorComponent_flip_injective`.
2. **Pairing contractions and fiber contractions**:
   `TensorProduct.contractRightPairing` along an arbitrary bilinear pairing `ev`, and
   `TensorProduct.fiberContract` / `TensorProduct.fiberContractEquiv` with quotient descent along
   `Submodule.liftQ`.
3. **Dual-tensor transposes and global primal-to-dual equivalences**:
   `TensorProduct.dualTranspose`, `TensorProduct.dualTransposeEquiv`,
   `TensorProduct.inducedDualTensorEquiv`, and `TensorProduct.globalPrimalEquivDualMap` over
   finite projective modules, together with field surjectivity-injectivity duality and the
   four-way `List.TFAE` contraction-annihilator criterion `TensorProduct.tfae_mem_range_mapIncl`.
4. **Pure-tensor slice submodules and concrete examples**:
   `TensorProduct.sliceSubmodule` and `TensorProduct.sliceSubmoduleEquiv`, dimension identity
   `TensorProduct.finrank_sliceSubmodule_eq`, non-vanishing shear contraction examples over
   nontrivial commutative semirings, and a proper nontrivial slice-submodule example on
   `(k × k) ⊗[k] (k × k)` over a field.

## Main declarations

* `LinearMap.dualMapEquiv`: reflexive transpose linear equivalence
  `(M →ₗ[k] N) ≃ₗ[k] (Dual k N →ₗ[k] Dual k M)`.
* `TensorProduct.contractRightPairing`: contraction `(N ⊗[R] Ω) →ₗ[R] T →ₗ[R] N` along `ev`.
* `TensorProduct.fiberContract`, `TensorProduct.fiberContractEquiv`: fiber contraction and its
  finite-projective linear equivalence, with `Submodule.liftQ` descent lemmas.
* `TensorProduct.dualTranspose`, `TensorProduct.dualTransposeEquiv`,
  `TensorProduct.inducedDualTensorEquiv`, `TensorProduct.globalPrimalEquivDualMap`: dual-tensor
  transposes and finite-projective linear equivalences.
* `TensorProduct.tfae_mem_range_mapIncl`: four-way `List.TFAE` criterion for membership in
  `LinearMap.range (TensorProduct.mapIncl U₀ V₀)` over a field.
* `TensorProduct.sliceSubmodule`, `TensorProduct.sliceSubmoduleEquiv`: pure-tensor slice submodule
  and its field intersection equivalence.
-/

public section

open scoped TensorProduct

namespace LinearMap

section DualMapEquiv

variable {k M N P : Type*} [CommSemiring k] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module k M] [Module k N] [Module k P] [Module.IsReflexive k M] [Module.IsReflexive k N]

variable (k M N) in
/-- For reflexive `k`-modules `M` and `N`, taking `LinearMap.dualMap` defines a `k`-linear
equivalence `(M →ₗ[k] N) ≃ₗ[k] (Dual k N →ₗ[k] Dual k M)`. -/
noncomputable def dualMapEquiv : (M →ₗ[k] N) ≃ₗ[k] (Module.Dual k N →ₗ[k] Module.Dual k M) :=
  LinearEquiv.ofLinearMap Module.Dual.transpose
    (((Module.evalEquiv k M).arrowCongr (Module.evalEquiv k N)).symm.toLinearMap ∘ₗ
      Module.Dual.transpose)
    (by
      ext g φ m
      exact DFunLike.congr_fun
        ((Module.evalEquiv k N).apply_symm_apply (g.dualMap (Module.evalEquiv k M m))) φ)
    (by
      ext f m
      apply (Module.evalEquiv k N).injective
      ext φ
      simp only [coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        LinearEquiv.arrowCongr_symm_apply, LinearEquiv.apply_symm_apply]
      rfl)

/-- The underlying `k`-linear map of `LinearMap.dualMapEquiv` is `Module.Dual.transpose`. -/
theorem dualMapEquiv_def : (dualMapEquiv k M N).toLinearMap = Module.Dual.transpose := by rfl

/-- Evaluating `LinearMap.dualMapEquiv` at `f : M →ₗ[k] N` gives `f.dualMap`. -/
@[simp, grind =]
theorem dualMapEquiv_apply (f : M →ₗ[k] N) : dualMapEquiv k M N f = f.dualMap := by rfl

/-- Inverse evaluation of `LinearMap.dualMapEquiv` on `g` and `m` via `Module.evalEquiv`. -/
@[simp, grind =]
theorem dualMapEquiv_symm_apply (g : Module.Dual k N →ₗ[k] Module.Dual k M) (m : M) :
    (dualMapEquiv k M N).symm g m =
      (Module.evalEquiv k N).symm (g.dualMap (Module.evalEquiv k M m)) := by rfl

/-- `LinearMap.dualMapEquiv` maps `LinearMap.id` on `M` to `LinearMap.id` on `Dual k M`. -/
@[grind =]
theorem dualMapEquiv_id : dualMapEquiv k M M (LinearMap.id : M →ₗ[k] M) = LinearMap.id :=
  dualMap_id

/-- Contravariant composition law for `LinearMap.dualMapEquiv` across reflexive `k`-modules. -/
theorem dualMapEquiv_comp [Module.IsReflexive k P] (g : N →ₗ[k] P) (f : M →ₗ[k] N) :
    dualMapEquiv k M P (g ∘ₗ f) = dualMapEquiv k M N f ∘ₗ dualMapEquiv k N P g := by rfl

end DualMapEquiv

section TensorComponentNaturality

variable {R M N₁ N₂ : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N₁]
  [AddCommMonoid N₂] [Module R M] [Module R N₁] [Module R N₂]

/-- Right-factor contraction `LinearMap.tensorComponent` is contravariantly natural under
`LinearMap.lTensor` on the right factor. -/
@[simp, grind =]
theorem tensorComponent_lTensor (ξ : Module.Dual R N₂) (f : N₁ →ₗ[R] N₂) (z : M ⊗[R] N₁) :
    tensorComponent ξ (f.lTensor M z) = tensorComponent (ξ ∘ₗ f) z := by
  simpa only [lTensor_def, id_apply] using tensorComponent_map ξ LinearMap.id f z

/-- When `N` is projective over `R`, `LinearMap.tensorComponent.flip` is injective. -/
theorem tensorComponent_flip_injective {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Projective R N] :
    Function.Injective (tensorComponent (R := R) (M := M) (N := N)).flip :=
  fun _ _ h ↦ TensorProduct.tensor_eq_of_forall_tensorComponent_eq (DFunLike.congr_fun h)

end TensorComponentNaturality

end LinearMap

namespace TensorProduct

section ContractRightPairing

variable {R Ω T : Type*} [CommSemiring R] [AddCommMonoid Ω] [AddCommMonoid T]
  [Module R Ω] [Module R T]

/-- Contraction `(N ⊗[R] Ω) →ₗ[R] T →ₗ[R] N` along a bilinear pairing `ev : Ω →ₗ[R] T →ₗ[R] R`,
sending `n ⊗ₜ ω` to `X ↦ ev ω X • n`. -/
def contractRightPairing (ev : Ω →ₗ[R] T →ₗ[R] R) (N : Type*) [AddCommMonoid N] [Module R N] :
    (N ⊗[R] Ω) →ₗ[R] T →ₗ[R] N :=
  TensorProduct.lift
    (LinearMap.lcomp R (T →ₗ[R] N) ev ∘ₗ LinearMap.llcomp R T R N ∘ₗ (LinearMap.lsmul R N).flip)

/-- Definitional unfolding of `TensorProduct.contractRightPairing` via `TensorProduct.lift`. -/
theorem contractRightPairing_def (ev : Ω →ₗ[R] T →ₗ[R] R) (N : Type*)
    [AddCommMonoid N] [Module R N] :
    contractRightPairing ev N =
      TensorProduct.lift (LinearMap.lcomp R (T →ₗ[R] N) ev ∘ₗ
        LinearMap.llcomp R T R N ∘ₗ (LinearMap.lsmul R N).flip) := by rfl

/-- Evaluating `TensorProduct.contractRightPairing` on `n ⊗ₜ ω` at `X` gives `ev ω X • n`. -/
@[simp, grind =]
theorem contractRightPairing_tmul (ev : Ω →ₗ[R] T →ₗ[R] R) (N : Type*)
    [AddCommMonoid N] [Module R N] (n : N) (ω : Ω) (X : T) :
    contractRightPairing ev N (n ⊗ₜ[R] ω) X = ev ω X • n := by rfl

/-- `TensorProduct.contractRightPairing` along the zero pairing `0` is `0`. -/
@[simp, grind =]
theorem contractRightPairing_zero (N : Type*) [AddCommMonoid N] [Module R N] :
    contractRightPairing (0 : Ω →ₗ[R] T →ₗ[R] R) N = 0 := by
  ext n ω X; simp

/-- Naturality of `TensorProduct.contractRightPairing` under `R`-linear maps on the left factor. -/
@[simp, grind =]
theorem contractRightPairing_rTensor {N₁ N₂ : Type*} [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R N₁] [Module R N₂] (ev : Ω →ₗ[R] T →ₗ[R] R) (f : N₁ →ₗ[R] N₂)
    (z : N₁ ⊗[R] Ω) (X : T) :
    contractRightPairing ev N₂ (f.rTensor Ω z) X = f (contractRightPairing ev N₁ z X) := by
  induction z using TensorProduct.inductionOn with
  | tmul n ω => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

end ContractRightPairing

section FiberContract

variable {k U W V : Type*} [CommSemiring k] [AddCommMonoid U] [AddCommMonoid W] [AddCommMonoid V]
  [Module k U] [Module k W] [Module k V]

/-- Given `φ : U →ₗ[k] W ⊗[k] V`, `TensorProduct.fiberContract φ` is the induced fiber contraction
`U ⊗[k] Dual k V →ₗ[k] W` sending `u ⊗ₜ ξ` to `LinearMap.tensorComponent ξ (φ u)`. -/
noncomputable def fiberContract (φ : U →ₗ[k] W ⊗[k] V) : U ⊗[k] Module.Dual k V →ₗ[k] W :=
  TensorProduct.lift (LinearMap.tensorComponent.flip ∘ₗ φ)

/-- Definitional unfolding of `TensorProduct.fiberContract` via `TensorProduct.lift`. -/
theorem fiberContract_def (φ : U →ₗ[k] W ⊗[k] V) :
    fiberContract φ = TensorProduct.lift (LinearMap.tensorComponent.flip ∘ₗ φ) := by rfl

/-- Evaluating `TensorProduct.fiberContract φ` on `u ⊗ₜ ξ` gives `tensorComponent ξ (φ u)`. -/
@[simp, grind =]
theorem fiberContract_tmul (φ : U →ₗ[k] W ⊗[k] V) (u : U) (ξ : Module.Dual k V) :
    fiberContract φ (u ⊗ₜ[k] ξ) = LinearMap.tensorComponent ξ (φ u) := by rfl

/-- `TensorProduct.fiberContract` maps `0 : U →ₗ[k] W ⊗[k] V` to `0`. -/
@[simp, grind =]
theorem fiberContract_zero : fiberContract (0 : U →ₗ[k] W ⊗[k] V) = 0 := by
  ext u ξ; simp

/-- Precomposition naturality of `TensorProduct.fiberContract` along `q : U₁ →ₗ[k] U`. -/
theorem fiberContract_comp {U₁ : Type*} [AddCommMonoid U₁] [Module k U₁]
    (φ : U →ₗ[k] W ⊗[k] V) (q : U₁ →ₗ[k] U) :
    fiberContract (φ ∘ₗ q) = fiberContract φ ∘ₗ q.rTensor (Module.Dual k V) := by
  ext u ξ; rfl

variable (k U W V) in
/-- When `V` is finite projective over `k`, `TensorProduct.fiberContract` upgrades to a `k`-linear
equivalence `(U →ₗ[k] W ⊗[k] V) ≃ₗ[k] (U ⊗[k] Dual k V →ₗ[k] W)`. -/
noncomputable def fiberContractEquiv [Module.Finite k V] [Module.Projective k V] :
    (U →ₗ[k] W ⊗[k] V) ≃ₗ[k] (U ⊗[k] Module.Dual k V →ₗ[k] W) :=
  (LinearEquiv.refl k U).arrowCongr
      (LinearMap.tensorComponentEquiv (R := k) (M := W) (N := V)) ≪≫ₗ
    TensorProduct.lift.equiv (.id k) U (Module.Dual k V) W

/-- Definitional unfolding of `TensorProduct.fiberContractEquiv` via `tensorComponentEquiv`. -/
theorem fiberContractEquiv_def [Module.Finite k V] [Module.Projective k V] :
    fiberContractEquiv k U W V =
      ((LinearEquiv.refl k U).arrowCongr
          (LinearMap.tensorComponentEquiv (R := k) (M := W) (N := V)) ≪≫ₗ
        TensorProduct.lift.equiv (.id k) U (Module.Dual k V) W) := by rfl

/-- Forward evaluation of `TensorProduct.fiberContractEquiv` agrees with `fiberContract`. -/
@[simp, grind =]
theorem fiberContractEquiv_apply [Module.Finite k V] [Module.Projective k V]
    (φ : U →ₗ[k] W ⊗[k] V) : fiberContractEquiv k U W V φ = fiberContract φ := by
  ext u ξ; simp [fiberContractEquiv]

/-- Inverse evaluation of `TensorProduct.fiberContractEquiv` via `TensorProduct.curry`. -/
@[simp, grind =]
theorem fiberContractEquiv_symm_apply [Module.Finite k V] [Module.Projective k V]
    (ψ : U ⊗[k] Module.Dual k V →ₗ[k] W) (u : U) :
    (fiberContractEquiv k U W V).symm ψ u =
      LinearMap.tensorComponentEquiv.symm (TensorProduct.curry ψ u) := by
  simp only [fiberContractEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.arrowCongr_symm_apply, LinearEquiv.refl_apply]
  exact congrArg LinearMap.tensorComponentEquiv.symm (by ext ξ; simp)

end FiberContract

section FiberContractRing

variable {k U W V : Type*} [CommRing k] [AddCommGroup U] [AddCommGroup W] [AddCommGroup V]
  [Module k U] [Module k W] [Module k V]

/-- Quotient descent for `TensorProduct.fiberContract` along `K ≤ ker φ` via `Submodule.liftQ`. -/
@[simp, grind =]
theorem fiberContract_liftQ (K : Submodule k U) (φ : U →ₗ[k] W ⊗[k] V) (hK : K ≤ LinearMap.ker φ) :
    fiberContract (K.liftQ φ hK) ∘ₗ K.mkQ.rTensor (Module.Dual k V) = fiberContract φ := by
  rw [← fiberContract_comp, Submodule.liftQ_mkQ]

/-- Descending `φ` to `U ⧸ K` preserves the range of `TensorProduct.fiberContract`. -/
@[simp, grind =]
theorem range_fiberContract_liftQ (K : Submodule k U) (φ : U →ₗ[k] W ⊗[k] V)
    (hK : K ≤ LinearMap.ker φ) :
    LinearMap.range (fiberContract (K.liftQ φ hK)) = LinearMap.range (fiberContract φ) := by
  have hsurj : Function.Surjective (K.mkQ.rTensor (Module.Dual k V)) :=
    LinearMap.rTensor_surjective (Module.Dual k V) K.mkQ_surjective
  rw [← fiberContract_liftQ K φ hK,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]

/-- Descending `φ` to `U ⧸ K` preserves surjectivity of `TensorProduct.fiberContract`. -/
@[simp, grind =]
theorem surjective_fiberContract_liftQ_iff (K : Submodule k U) (φ : U →ₗ[k] W ⊗[k] V)
    (hK : K ≤ LinearMap.ker φ) :
    Function.Surjective (fiberContract (K.liftQ φ hK)) ↔ Function.Surjective (fiberContract φ) := by
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, range_fiberContract_liftQ]

end FiberContractRing

section DualTranspose

variable {k : Type*} [CommSemiring k]

section MapAndEquiv

variable {S W T : Type*} [AddCommMonoid S] [AddCommMonoid W] [AddCommMonoid T]
  [Module k S] [Module k W] [Module k T]
  [Module.Finite k S] [Module.Projective k S] [Module.Finite k W] [Module.Projective k W]

/-- For finite projective `S` and `W`, `TensorProduct.dualTranspose μ` is the dual-tensor transpose
`(dualDistribEquiv k S W).symm.toLinearMap ∘ₗ μ.dualMap : Dual k T →ₗ[k] Dual k S ⊗[k] Dual k W`.
-/
noncomputable def dualTranspose (μ : S ⊗[k] W →ₗ[k] T) :
    Module.Dual k T →ₗ[k] Module.Dual k S ⊗[k] Module.Dual k W :=
  (dualDistribEquiv k S W).symm.toLinearMap ∘ₗ μ.dualMap

/-- Definitional unfolding of `TensorProduct.dualTranspose` via `dualDistribEquiv`. -/
theorem dualTranspose_def (μ : S ⊗[k] W →ₗ[k] T) :
    dualTranspose μ = (dualDistribEquiv k S W).symm.toLinearMap ∘ₗ μ.dualMap := by rfl

/-- Applying `TensorProduct.dualDistrib` to `dualTranspose μ τ` recovers `μ.dualMap τ`. -/
@[simp, grind =]
theorem dualDistrib_dualTranspose (μ : S ⊗[k] W →ₗ[k] T) (τ : Module.Dual k T) :
    dualDistrib k S W (dualTranspose μ τ) = μ.dualMap τ := by
  simp [dualTranspose, ← toLinearMap_dualDistribEquiv]

/-- `TensorProduct.dualTranspose` maps `0 : S ⊗[k] W →ₗ[k] T` to `0`. -/
@[simp, grind =]
theorem dualTranspose_zero : dualTranspose (0 : S ⊗[k] W →ₗ[k] T) = 0 := by
  have h0 : (0 : S ⊗[k] W →ₗ[k] T).dualMap = 0 := map_zero Module.Dual.transpose
  simp [dualTranspose, h0]

/-- Contravariant naturality of `TensorProduct.dualTranspose` in the codomain module `T`. -/
theorem dualTranspose_comp {T' : Type*} [AddCommMonoid T'] [Module k T']
    (μ : S ⊗[k] W →ₗ[k] T) (h : T →ₗ[k] T') :
    dualTranspose (h ∘ₗ μ) = dualTranspose μ ∘ₗ h.dualMap := by rfl

variable (k S W T) in
/-- When `S`, `W`, and `T` are finite projective `k`-modules, `TensorProduct.dualTranspose` upgrades
to `(S ⊗[k] W →ₗ[k] T) ≃ₗ[k] (Dual k T →ₗ[k] Dual k S ⊗[k] Dual k W)`. -/
noncomputable def dualTransposeEquiv [Module.Finite k T] [Module.Projective k T] :
    (S ⊗[k] W →ₗ[k] T) ≃ₗ[k] (Module.Dual k T →ₗ[k] Module.Dual k S ⊗[k] Module.Dual k W) :=
  LinearMap.dualMapEquiv k (S ⊗[k] W) T ≪≫ₗ
    (LinearEquiv.refl k (Module.Dual k T)).arrowCongr (dualDistribEquiv k S W).symm

/-- Definitional unfolding of `TensorProduct.dualTransposeEquiv` via `dualMapEquiv`. -/
theorem dualTransposeEquiv_def [Module.Finite k T] [Module.Projective k T] :
    dualTransposeEquiv k S W T =
      (LinearMap.dualMapEquiv k (S ⊗[k] W) T ≪≫ₗ
        (LinearEquiv.refl k (Module.Dual k T)).arrowCongr (dualDistribEquiv k S W).symm) := by rfl

/-- Forward evaluation of `TensorProduct.dualTransposeEquiv` agrees with `dualTranspose`. -/
@[simp, grind =]
theorem dualTransposeEquiv_apply [Module.Finite k T] [Module.Projective k T]
    (μ : S ⊗[k] W →ₗ[k] T) : dualTransposeEquiv k S W T μ = dualTranspose μ := by rfl

/-- Inverse evaluation formula for `TensorProduct.dualTransposeEquiv` via `Module.evalEquiv`. -/
@[simp, grind =]
theorem dualTransposeEquiv_symm_apply [Module.Finite k T] [Module.Projective k T]
    (φ : Module.Dual k T →ₗ[k] Module.Dual k S ⊗[k] Module.Dual k W) (z : S ⊗[k] W) :
    (dualTransposeEquiv k S W T).symm φ z =
      (Module.evalEquiv k T).symm
        (((dualDistribEquiv k S W).toLinearMap ∘ₗ φ).dualMap
          (Module.evalEquiv k (S ⊗[k] W) z)) := by rfl

end MapAndEquiv

section Trifunctoriality

/-- Contravariant naturality of `TensorProduct.dualTranspose` under `TensorProduct.map`. -/
theorem dualTranspose_comp_map {S₁ S₂ W₁ W₂ T : Type*}
    [AddCommMonoid S₁] [AddCommMonoid S₂] [AddCommMonoid W₁] [AddCommMonoid W₂] [AddCommMonoid T]
    [Module k S₁] [Module k S₂] [Module k W₁] [Module k W₂] [Module k T]
    [Module.Finite k S₁] [Module.Projective k S₁] [Module.Finite k S₂] [Module.Projective k S₂]
    [Module.Finite k W₁] [Module.Projective k W₁] [Module.Finite k W₂] [Module.Projective k W₂]
    (μ : S₂ ⊗[k] W₂ →ₗ[k] T) (f : S₁ →ₗ[k] S₂) (g : W₁ →ₗ[k] W₂) :
    dualTranspose (μ ∘ₗ TensorProduct.map f g) =
      TensorProduct.map f.dualMap g.dualMap ∘ₗ dualTranspose μ := by
  ext τ
  apply (dualDistribEquiv k S₁ W₁).injective
  simpa only [← LinearEquiv.coe_toLinearMap, toLinearMap_dualDistribEquiv, LinearMap.comp_apply,
    dualDistrib_dualTranspose, ← LinearMap.dualMap_comp_dualMap] using
    (LinearMap.congr_fun (LinearMap.dualDistrib_comp_map_dualMap f g) (dualTranspose μ τ)).symm

/-- Right-factor contravariant naturality of `TensorProduct.dualTranspose` under `lTensor`. -/
theorem dualTranspose_comp_lTensor {S W₁ W₂ T : Type*}
    [AddCommMonoid S] [AddCommMonoid W₁] [AddCommMonoid W₂] [AddCommMonoid T]
    [Module k S] [Module k W₁] [Module k W₂] [Module k T]
    [Module.Finite k S] [Module.Projective k S] [Module.Finite k W₁] [Module.Projective k W₁]
    [Module.Finite k W₂] [Module.Projective k W₂] (μ : S ⊗[k] W₂ →ₗ[k] T) (g : W₁ →ₗ[k] W₂) :
    dualTranspose (μ ∘ₗ g.lTensor S) = g.dualMap.lTensor (Module.Dual k S) ∘ₗ dualTranspose μ :=
  dualTranspose_comp_map μ LinearMap.id g

/-- Left-factor contravariant naturality of `TensorProduct.dualTranspose` under `rTensor`. -/
theorem dualTranspose_comp_rTensor {S₁ S₂ W T : Type*}
    [AddCommMonoid S₁] [AddCommMonoid S₂] [AddCommMonoid W] [AddCommMonoid T]
    [Module k S₁] [Module k S₂] [Module k W] [Module k T]
    [Module.Finite k S₁] [Module.Projective k S₁] [Module.Finite k S₂] [Module.Projective k S₂]
    [Module.Finite k W] [Module.Projective k W] (μ : S₂ ⊗[k] W →ₗ[k] T) (f : S₁ →ₗ[k] S₂) :
    dualTranspose (μ ∘ₗ f.rTensor W) = f.dualMap.rTensor (Module.Dual k W) ∘ₗ dualTranspose μ :=
  dualTranspose_comp_map μ f LinearMap.id

/-- Dual-tensor transpose of `TensorProduct.map f g` between finite projective `k`-modules. -/
theorem dualTranspose_map {L P W₁ W₂ : Type*}
    [AddCommMonoid L] [AddCommMonoid P] [AddCommMonoid W₁] [AddCommMonoid W₂]
    [Module k L] [Module k P] [Module k W₁] [Module k W₂]
    [Module.Finite k L] [Module.Projective k L] [Module.Finite k P] [Module.Projective k P]
    [Module.Finite k W₁] [Module.Projective k W₁] [Module.Finite k W₂] [Module.Projective k W₂]
    (f : L →ₗ[k] W₁) (g : P →ₗ[k] W₂) :
    dualTranspose (TensorProduct.map f g) =
      TensorProduct.map f.dualMap g.dualMap ∘ₗ (dualDistribEquiv k W₁ W₂).symm.toLinearMap :=
  dualTranspose_comp_map LinearMap.id f g

/-- Precomposing `μ : S ⊗[k] W →ₗ[k] T` with `TensorProduct.comm` swaps the dual tensor factors. -/
theorem dualTranspose_comp_comm {S W T : Type*}
    [AddCommMonoid S] [AddCommMonoid W] [AddCommMonoid T]
    [Module k S] [Module k W] [Module k T]
    [Module.Finite k S] [Module.Projective k S] [Module.Finite k W] [Module.Projective k W]
    (μ : S ⊗[k] W →ₗ[k] T) :
    dualTranspose (μ ∘ₗ (TensorProduct.comm k W S).toLinearMap) =
      (TensorProduct.comm k (Module.Dual k S) (Module.Dual k W)).toLinearMap ∘ₗ
        dualTranspose μ := by
  ext τ
  have hinj : Function.Injective (dualDistrib k W S) :=
    toLinearMap_dualDistribEquiv (R := k) (M := W) (N := S) ▸ (dualDistribEquiv k W S).injective
  apply hinj
  refine LinearMap.ext fun z ↦ ?_
  simpa only [LinearMap.comp_apply, dualDistrib_dualTranspose, LinearMap.dualMap_apply,
    LinearEquiv.coe_toLinearMap] using
    dualDistrib_apply_comm (dualTranspose μ τ) z

end Trifunctoriality

section InducedAndGlobalEquivs

variable {S T F₀ F₁ H : Type*}
  [AddCommMonoid S] [AddCommMonoid T] [AddCommMonoid F₀] [AddCommMonoid F₁] [AddCommMonoid H]
  [Module k S] [Module k T] [Module k F₀] [Module k F₁] [Module k H]
  [Module.Finite k S] [Module.Projective k S]

private theorem hom_tensor_induction {P : (S →ₗ[k] T ⊗[k] H) → Prop}
    (hsmul : ∀ (f : Module.Dual k S) (t : T) (h : H), P (LinearMap.smulRight f (t ⊗ₜ[k] h)))
    (hadd : ∀ φ₁ φ₂, P φ₁ → P φ₂ → P (φ₁ + φ₂)) (φ : S →ₗ[k] T ⊗[k] H) : P φ := by
  obtain ⟨z, rfl⟩ := (dualTensorHomEquiv k S (T ⊗[k] H)).surjective φ
  induction z using TensorProduct.inductionOn with
  | tmul f th =>
    induction th using TensorProduct.inductionOn with
    | tmul t h => exact hsmul f t h
    | add x y hx hy => simpa only [tmul_add, map_add] using hadd _ _ hx hy
  | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy

variable [Module.Finite k T] [Module.Projective k T]

section InducedEquiv

variable [Module.Finite k F₀] [Module.Projective k F₀]
  [Module.Finite k F₁] [Module.Projective k F₁]

variable (k S T F₀ F₁) in
/-- Four-factor induced dual-tensor linear equivalence
`(S ⊗[k] F₀ →ₗ[k] T ⊗[k] F₁) ≃ₗ[k] (Dual k T ⊗[k] Dual k F₁ →ₗ[k] Dual k S ⊗[k] Dual k F₀)`. -/
noncomputable def inducedDualTensorEquiv :
    (S ⊗[k] F₀ →ₗ[k] T ⊗[k] F₁) ≃ₗ[k]
      (Module.Dual k T ⊗[k] Module.Dual k F₁ →ₗ[k] Module.Dual k S ⊗[k] Module.Dual k F₀) :=
  dualTransposeEquiv k S F₀ (T ⊗[k] F₁) ≪≫ₗ
    (dualDistribEquiv k T F₁).symm.arrowCongr
      (LinearEquiv.refl k (Module.Dual k S ⊗[k] Module.Dual k F₀))

/-- Definitional unfolding of `TensorProduct.inducedDualTensorEquiv` via `dualTransposeEquiv`. -/
theorem inducedDualTensorEquiv_def :
    inducedDualTensorEquiv k S T F₀ F₁ =
      (dualTransposeEquiv k S F₀ (T ⊗[k] F₁) ≪≫ₗ
        (dualDistribEquiv k T F₁).symm.arrowCongr
          (LinearEquiv.refl k (Module.Dual k S ⊗[k] Module.Dual k F₀))) := by rfl

/-- Forward evaluation of `inducedDualTensorEquiv` composes `dualTranspose` and `dualDistrib`. -/
@[simp, grind =]
theorem inducedDualTensorEquiv_apply (α : S ⊗[k] F₀ →ₗ[k] T ⊗[k] F₁) :
    inducedDualTensorEquiv k S T F₀ F₁ α = dualTranspose α ∘ₗ dualDistrib k T F₁ := by
  refine LinearMap.ext fun x ↦ ?_
  simp [inducedDualTensorEquiv, ← toLinearMap_dualDistribEquiv]

/-- Inverse evaluation formula for `TensorProduct.inducedDualTensorEquiv`. -/
@[simp, grind =]
theorem inducedDualTensorEquiv_symm_apply
    (ψ : Module.Dual k T ⊗[k] Module.Dual k F₁ →ₗ[k] Module.Dual k S ⊗[k] Module.Dual k F₀)
    (x : S ⊗[k] F₀) :
    (inducedDualTensorEquiv k S T F₀ F₁).symm ψ x =
      (Module.evalEquiv k (T ⊗[k] F₁)).symm
        (((dualDistribEquiv k S F₀).toLinearMap ∘ₗ
          ψ ∘ₗ (dualDistribEquiv k T F₁).symm.toLinearMap).dualMap
            (Module.evalEquiv k (S ⊗[k] F₀) x)) := by rfl

/-- `TensorProduct.inducedDualTensorEquiv` maps `LinearMap.id` to `LinearMap.id`. -/
@[grind =]
theorem inducedDualTensorEquiv_id :
    inducedDualTensorEquiv k S S F₀ F₀ LinearMap.id = LinearMap.id := by
  ext x
  simp [dualTranspose_def, ← toLinearMap_dualDistribEquiv]

/-- Contravariant composition law for `TensorProduct.inducedDualTensorEquiv`. -/
theorem inducedDualTensorEquiv_comp {U F₂ : Type*}
    [AddCommMonoid U] [AddCommMonoid F₂] [Module k U] [Module k F₂]
    [Module.Finite k U] [Module.Projective k U] [Module.Finite k F₂] [Module.Projective k F₂]
    (β : T ⊗[k] F₁ →ₗ[k] U ⊗[k] F₂) (α : S ⊗[k] F₀ →ₗ[k] T ⊗[k] F₁) :
    inducedDualTensorEquiv k S U F₀ F₂ (β ∘ₗ α) =
      inducedDualTensorEquiv k S T F₀ F₁ α ∘ₗ inducedDualTensorEquiv k T U F₁ F₂ β := by
  ext x
  simp [dualTranspose_comp]

end InducedEquiv

variable (k S T H) in
/-- Global primal-to-dual `k`-linear equivalence
`(S →ₗ[k] T ⊗[k] H) ≃ₗ[k] (Dual k T →ₗ[k] Dual k S ⊗[k] H)` for finite projective `S` and `T`. -/
noncomputable def globalPrimalEquivDualMap :
    (S →ₗ[k] T ⊗[k] H) ≃ₗ[k] (Module.Dual k T →ₗ[k] Module.Dual k S ⊗[k] H) :=
  (dualTensorHomEquiv k S (T ⊗[k] H)).symm ≪≫ₗ
    TensorProduct.leftComm k (Module.Dual k S) T H ≪≫ₗ
    (Module.evalEquiv k T).rTensor (Module.Dual k S ⊗[k] H) ≪≫ₗ
    dualTensorHomEquiv k (Module.Dual k T) (Module.Dual k S ⊗[k] H)

/-- Definitional unfolding of `TensorProduct.globalPrimalEquivDualMap` via `dualTensorHomEquiv`. -/
theorem globalPrimalEquivDualMap_def :
    globalPrimalEquivDualMap k S T H =
      ((dualTensorHomEquiv k S (T ⊗[k] H)).symm ≪≫ₗ
        TensorProduct.leftComm k (Module.Dual k S) T H ≪≫ₗ
        (Module.evalEquiv k T).rTensor (Module.Dual k S ⊗[k] H) ≪≫ₗ
        dualTensorHomEquiv k (Module.Dual k T) (Module.Dual k S ⊗[k] H)) := by rfl

/-- Evaluating `globalPrimalEquivDualMap` on `LinearMap.smulRight f (t ⊗ₜ h)` at `τ`. -/
@[simp, grind =]
theorem globalPrimalEquivDualMap_smulRight_tmul
    (f : Module.Dual k S) (t : T) (h : H) (τ : Module.Dual k T) :
    globalPrimalEquivDualMap k S T H (LinearMap.smulRight f (t ⊗ₜ[k] h)) τ =
      τ t • (f ⊗ₜ[k] h) := by
  have hsymm : (dualTensorHomEquiv k S (T ⊗[k] H)).symm (LinearMap.smulRight f (t ⊗ₜ[k] h)) =
      f ⊗ₜ[k] (t ⊗ₜ[k] h) :=
    (dualTensorHomEquiv k S (T ⊗[k] H)).symm_apply_apply (f ⊗ₜ[k] (t ⊗ₜ[k] h))
  simp [globalPrimalEquivDualMap, hsymm]

/-- Explicit forward evaluation formula for `TensorProduct.globalPrimalEquivDualMap`. -/
theorem globalPrimalEquivDualMap_apply (φ : S →ₗ[k] T ⊗[k] H) (τ : Module.Dual k T) :
    globalPrimalEquivDualMap k S T H φ τ =
      (dualTensorHomEquiv k S H).symm
        ((TensorProduct.lid k H).toLinearMap ∘ₗ τ.rTensor H ∘ₗ φ) := by
  induction φ using hom_tensor_induction with
  | hsmul f t h =>
    apply (dualTensorHomEquiv k S H).injective
    ext s; simpa using smul_comm (τ t) (f s) h
  | hadd _ _ hx hy => simp only [map_add, LinearMap.add_apply, LinearMap.comp_add, hx, hy]

/-- Explicit inverse evaluation formula for `(TensorProduct.globalPrimalEquivDualMap k S T H).symm`.
-/
theorem globalPrimalEquivDualMap_symm_apply
    (ψ : Module.Dual k T →ₗ[k] Module.Dual k S ⊗[k] H) (s : S) :
    (globalPrimalEquivDualMap k S T H).symm ψ s =
      TensorProduct.comm k H T
        (LinearMap.tensorComponentEquiv.symm
          ((TensorProduct.lid k H).toLinearMap ∘ₗ (Module.Dual.eval k S s).rTensor H ∘ₗ ψ)) := by
  obtain ⟨φ, rfl⟩ := (globalPrimalEquivDualMap k S T H).surjective ψ
  rw [LinearEquiv.symm_apply_apply]
  induction φ using hom_tensor_induction with
  | hsmul f t h =>
    apply (TensorProduct.comm k T H).injective
    rw [TensorProduct.comm_comm]
    apply (LinearMap.tensorComponentEquiv (R := k) (M := H) (N := T)).injective
    rw [LinearEquiv.apply_symm_apply]
    ext τ; simpa using smul_comm (f s) (τ t) h
  | hadd _ _ hx hy => simp only [map_add, LinearMap.add_apply, LinearMap.comp_add, hx, hy]

end InducedAndGlobalEquivs

end DualTranspose

section FieldTransposeAndTFAE

variable {k : Type*} [Field k]

section TransposeDuality

variable {S W T F₀ F₁ : Type*}
  [AddCommGroup S] [AddCommGroup W] [AddCommGroup T] [AddCommGroup F₀] [AddCommGroup F₁]
  [Module k S] [Module k W] [Module k T] [Module k F₀] [Module k F₁] [FiniteDimensional k S]

/-- Over a field `k`, for finite-dimensional `S` and `W`, `TensorProduct.dualTranspose μ` is
surjective if and only if `μ` is injective. -/
@[simp, grind =]
theorem surjective_dualTranspose_iff_injective [FiniteDimensional k W] (μ : S ⊗[k] W →ₗ[k] T) :
    Function.Surjective (dualTranspose μ) ↔ Function.Injective μ := by
  rw [dualTranspose_def, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.comp_surjective, LinearMap.dualMap_surjective_iff]

/-- Over a field `k`, `inducedDualTensorEquiv k S T F₀ F₁ α` is surjective iff `α` is injective. -/
theorem surjective_inducedDualTensorEquiv_iff_injective
    [FiniteDimensional k T] [FiniteDimensional k F₀] [FiniteDimensional k F₁]
    (α : S ⊗[k] F₀ →ₗ[k] T ⊗[k] F₁) :
    Function.Surjective (inducedDualTensorEquiv k S T F₀ F₁ α) ↔ Function.Injective α := by
  rw [inducedDualTensorEquiv_apply, ← toLinearMap_dualDistribEquiv, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, EquivLike.surjective_comp, surjective_dualTranspose_iff_injective]

end TransposeDuality

section ContractionAnnihilatorTFAE

variable {M V : Type*} [AddCommGroup M] [AddCommGroup V] [Module k M] [Module k V]

private theorem mem_range_rTensor_subtype_iff_coord {κ : Type*}
    (U₀ : Submodule k M) (b : Module.Basis κ k V) (z : M ⊗[k] V) :
    z ∈ LinearMap.range (U₀.subtype.rTensor V) ↔
      ∀ j : κ, LinearMap.tensorComponent (b.coord j) z ∈ U₀ := by
  classical
  refine ⟨fun ⟨w, hw⟩ j ↦ hw ▸ (LinearMap.tensorComponent_rTensor (b.coord j) U₀.subtype w).symm ▸
    (LinearMap.tensorComponent (b.coord j) w).property, fun h ↦ ?_⟩
  rw [← (equivFinsuppOfBasisRight b).symm_apply_apply z, equivFinsuppOfBasisRight_symm_apply,
    Finsupp.sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hj : equivFinsuppOfBasisRight b z j ∈ U₀ := by
    simpa only [equivFinsuppOfBasisRight_apply, LinearMap.tensorComponent_def,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using h j
  exact ⟨⟨_, hj⟩ ⊗ₜ[k] b j, rfl⟩

private theorem range_tensorComponent_flip_le_iff (U₀ : Submodule k M) (z : M ⊗[k] V) :
    LinearMap.range ((LinearMap.tensorComponent (R := k) (M := M) (N := V)).flip z) ≤ U₀ ↔
      z ∈ LinearMap.range (U₀.subtype.rTensor V) := by
  rw [LinearMap.rTensor_def, Submodule.tensor_mem_range_iff_forall_tensorComponent_mem U₀ z]
  exact ⟨fun h f ↦ h (LinearMap.mem_range_self _ f), by rintro h _ ⟨f, rfl⟩; exact h f⟩

private theorem dualAnnihilator_le_ker_tensorComponent_flip_iff
    (V₀ : Submodule k V) (z : M ⊗[k] V) :
    V₀.dualAnnihilator ≤
        LinearMap.ker ((LinearMap.tensorComponent (R := k) (M := M) (N := V)).flip z) ↔
      z ∈ LinearMap.ker (V₀.mkQ.lTensor M) := by
  rw [LinearMap.mem_ker,
    ← map_eq_zero_iff _ (LinearMap.tensorComponent_flip_injective (R := k) (M := M) (N := V ⧸ V₀)),
    LinearMap.ext_iff]
  refine ⟨fun h ψ ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · rw [LinearMap.zero_apply, LinearMap.flip_apply, LinearMap.tensorComponent_lTensor]
    have hmem : ψ ∘ₗ V₀.mkQ ∈ V₀.dualAnnihilator :=
      (Submodule.mem_dualAnnihilator (ψ ∘ₗ V₀.mkQ)).mpr fun v hv ↦ by
        rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V₀).mpr hv,
          map_zero]
    exact LinearMap.mem_ker.mp (h hmem)
  · rw [LinearMap.mem_ker, LinearMap.flip_apply]
    have hker : V₀ ≤ LinearMap.ker ξ := fun v hv ↦ (Submodule.mem_dualAnnihilator ξ).mp hξ v hv
    simpa only [LinearMap.zero_apply, LinearMap.flip_apply, LinearMap.tensorComponent_lTensor,
      V₀.liftQ_mkQ] using h (V₀.liftQ ξ hker)

/-- Four-way `List.TFAE` contraction-annihilator characterization of membership in
`LinearMap.range (TensorProduct.mapIncl U₀ V₀)` over a field `k`, for subspaces `U₀ ≤ M`, `V₀ ≤ V`
and bases `bM` of `M`, `bV` of `V`. -/
theorem tfae_mem_range_mapIncl {ι κ : Type*} (U₀ : Submodule k M) (V₀ : Submodule k V)
    (bM : Module.Basis ι k M) (bV : Module.Basis κ k V) (z : M ⊗[k] V) :
    List.TFAE
      [z ∈ LinearMap.range (TensorProduct.mapIncl U₀ V₀),
       LinearMap.range ((LinearMap.tensorComponent (R := k) (M := M) (N := V)).flip z) ≤ U₀ ∧
         V₀.dualAnnihilator ≤
           LinearMap.ker ((LinearMap.tensorComponent (R := k) (M := M) (N := V)).flip z),
       z ∈ LinearMap.ker (U₀.mkQ.rTensor V) ∧ z ∈ LinearMap.ker (V₀.mkQ.lTensor M),
       (∀ j : κ, LinearMap.tensorComponent (bV.coord j) z ∈ U₀) ∧
         (∀ i : ι, LinearMap.tensorComponent (bM.coord i) (TensorProduct.comm k M V z) ∈ V₀)] := by
  tfae_have 1 ↔ 2 := by
    have hinj : Function.Injective (V₀.subtype.lTensor (M ⧸ U₀)) :=
      Module.Flat.lTensor_preserves_injective_linearMap V₀.subtype V₀.injective_subtype
    rw [TensorProduct.mapIncl, Submodule.range_map_subtype_subtype U₀ V₀ hinj, Submodule.mem_inf,
      and_comm, range_tensorComponent_flip_le_iff, dualAnnihilator_le_ker_tensorComponent_flip_iff,
      lTensor_mkQ]
  tfae_have 2 ↔ 3 := by
    rw [range_tensorComponent_flip_le_iff, rTensor_mkQ,
      dualAnnihilator_le_ker_tensorComponent_flip_iff]
  tfae_have 3 ↔ 4 := by
    have hswapL : V₀.subtype.rTensor M ∘ₗ (TensorProduct.comm k M V₀).toLinearMap =
        (TensorProduct.comm k M V).toLinearMap ∘ₗ V₀.subtype.lTensor M := by ext; rfl
    have hswapR : (TensorProduct.comm k M V).toLinearMap ∘ₗ
        V₀.subtype.lTensor M ∘ₗ (TensorProduct.comm k V₀ M).toLinearMap =
        V₀.subtype.rTensor M := by ext; rfl
    have hcomm : z ∈ LinearMap.range (V₀.subtype.lTensor M) ↔
        TensorProduct.comm k M V z ∈ LinearMap.range (V₀.subtype.rTensor M) :=
      ⟨fun ⟨w, hw⟩ ↦ ⟨TensorProduct.comm k M V₀ w,
        (LinearMap.congr_fun hswapL w).trans (congrArg _ hw)⟩,
       fun ⟨w, hw⟩ ↦ ⟨TensorProduct.comm k V₀ M w,
        (TensorProduct.comm k M V).injective ((LinearMap.congr_fun hswapR w).trans hw)⟩⟩
    rw [rTensor_mkQ, lTensor_mkQ, mem_range_rTensor_subtype_iff_coord U₀ bV, hcomm,
      mem_range_rTensor_subtype_iff_coord V₀ bM]
  tfae_finish

end ContractionAnnihilatorTFAE

end FieldTransposeAndTFAE

section SliceSubmodule

variable {k M V P : Type*}

/-- For `φ : P →ₗ[k] M ⊗[k] V` and `m₀ : M`, `TensorProduct.sliceSubmodule φ m₀` is the preimage
`{v ∈ V | m₀ ⊗ₜ v ∈ LinearMap.range φ} ≤ V` along `TensorProduct.mk k M V m₀`. -/
def sliceSubmodule [CommSemiring k] [AddCommMonoid M] [AddCommMonoid V] [AddCommMonoid P]
    [Module k M] [Module k V] [Module k P] (φ : P →ₗ[k] M ⊗[k] V) (m₀ : M) : Submodule k V :=
  (LinearMap.range φ).comap (TensorProduct.mk k M V m₀)

/-- Definitional unfolding of `TensorProduct.sliceSubmodule` as a `Submodule.comap`. -/
theorem sliceSubmodule_def [CommSemiring k] [AddCommMonoid M] [AddCommMonoid V] [AddCommMonoid P]
    [Module k M] [Module k V] [Module k P] (φ : P →ₗ[k] M ⊗[k] V) (m₀ : M) :
    sliceSubmodule φ m₀ = (LinearMap.range φ).comap (TensorProduct.mk k M V m₀) := by rfl

/-- Membership in `TensorProduct.sliceSubmodule φ m₀` iff `m₀ ⊗ₜ v ∈ LinearMap.range φ`. -/
@[simp, grind =]
theorem mem_sliceSubmodule_iff [CommSemiring k] [AddCommMonoid M] [AddCommMonoid V]
    [AddCommMonoid P] [Module k M] [Module k V] [Module k P]
    {φ : P →ₗ[k] M ⊗[k] V} {m₀ : M} {v : V} :
    v ∈ sliceSubmodule φ m₀ ↔ m₀ ⊗ₜ[k] v ∈ LinearMap.range φ := Iff.rfl

/-- At anchor `0`, `TensorProduct.sliceSubmodule φ 0` is the whole module `⊤`. -/
@[simp, grind =]
theorem sliceSubmodule_zero_right [CommSemiring k] [AddCommMonoid M] [AddCommMonoid V]
    [AddCommMonoid P] [Module k M] [Module k V] [Module k P] (φ : P →ₗ[k] M ⊗[k] V) :
    sliceSubmodule φ 0 = ⊤ := by ext v; simp

/-- Mapping `TensorProduct.sliceSubmodule φ m₀` along `TensorProduct.mk k M V m₀` yields
`LinearMap.range (TensorProduct.mapIncl (Submodule.span k {m₀}) ⊤) ⊓ LinearMap.range φ`. -/
theorem map_sliceSubmodule_eq_inf_range [CommSemiring k] [AddCommMonoid M] [AddCommMonoid V]
    [AddCommMonoid P] [Module k M] [Module k V] [Module k P] (φ : P →ₗ[k] M ⊗[k] V) (m₀ : M) :
    (sliceSubmodule φ m₀).map (TensorProduct.mk k M V m₀) =
      LinearMap.range (TensorProduct.mapIncl (Submodule.span k {m₀}) ⊤) ⊓ LinearMap.range φ := by
  have hmk : LinearMap.range (TensorProduct.mk k M V m₀) =
      LinearMap.range (TensorProduct.mapIncl (Submodule.span k {m₀}) ⊤) := by
    rw [TensorProduct.range_mapIncl,
      congr_fun (Submodule.map₂_span_singleton_eq_map (TensorProduct.mk k M V) m₀) ⊤,
      Submodule.map_top]
  rw [sliceSubmodule_def, Submodule.map_comap_eq, hmk]

/-- `LinearMap.range (TensorProduct.mapIncl (Submodule.span k {m₀}) B) ≤ range φ` holds iff
`B ≤ TensorProduct.sliceSubmodule φ m₀`. -/
theorem range_mapIncl_span_singleton_le_range_iff [CommSemiring k] [AddCommMonoid M]
    [AddCommMonoid V] [AddCommMonoid P] [Module k M] [Module k V] [Module k P]
    (φ : P →ₗ[k] M ⊗[k] V) (m₀ : M) (B : Submodule k V) :
    LinearMap.range (TensorProduct.mapIncl (Submodule.span k {m₀}) B) ≤ LinearMap.range φ ↔
      B ≤ sliceSubmodule φ m₀ := by
  rw [TensorProduct.range_mapIncl,
    congr_fun (Submodule.map₂_span_singleton_eq_map (TensorProduct.mk k M V) m₀) B,
    Submodule.map_le_iff_le_comap, sliceSubmodule_def]

/-- Over a field `k`, for any nonzero `m₀ : M`, `TensorProduct.mk k M V m₀` is injective. -/
theorem injective_mk_of_ne_zero [Field k] [AddCommGroup M] [AddCommGroup V]
    [Module k M] [Module k V] {m₀ : M} (hm₀ : m₀ ≠ 0) :
    Function.Injective (TensorProduct.mk k M V m₀) := by
  obtain ⟨ξ, hξ⟩ := Module.Projective.exists_dual_eq_one k hm₀
  intro v₁ v₂ hv
  simpa [hξ] using congrArg ((TensorProduct.lid k V).toLinearMap ∘ₗ ξ.rTensor V) hv

/-- Over a field `k`, for `m₀ ≠ 0`, `TensorProduct.mk k M V m₀` restricts to a `k`-linear
equivalence from `TensorProduct.sliceSubmodule φ m₀` onto
`↥(LinearMap.range (TensorProduct.mapIncl (Submodule.span k {m₀}) ⊤) ⊓ LinearMap.range φ)`. -/
noncomputable def sliceSubmoduleEquiv [Field k] [AddCommGroup M] [AddCommGroup V] [AddCommGroup P]
    [Module k M] [Module k V] [Module k P] (φ : P →ₗ[k] M ⊗[k] V) {m₀ : M} (hm₀ : m₀ ≠ 0) :
    sliceSubmodule φ m₀ ≃ₗ[k]
      ↥(LinearMap.range (TensorProduct.mapIncl (Submodule.span k {m₀}) ⊤) ⊓ LinearMap.range φ) :=
  (sliceSubmodule φ m₀).equivMapOfInjective (TensorProduct.mk k M V m₀)
      (injective_mk_of_ne_zero hm₀) ≪≫ₗ
    LinearEquiv.ofEq _ _ (map_sliceSubmodule_eq_inf_range φ m₀)

/-- Definitional unfolding of `TensorProduct.sliceSubmoduleEquiv` via `equivMapOfInjective`. -/
theorem sliceSubmoduleEquiv_def [Field k] [AddCommGroup M] [AddCommGroup V] [AddCommGroup P]
    [Module k M] [Module k V] [Module k P] (φ : P →ₗ[k] M ⊗[k] V) {m₀ : M} (hm₀ : m₀ ≠ 0) :
    sliceSubmoduleEquiv φ hm₀ =
      ((sliceSubmodule φ m₀).equivMapOfInjective (TensorProduct.mk k M V m₀)
          (injective_mk_of_ne_zero hm₀) ≪≫ₗ
        LinearEquiv.ofEq _ _ (map_sliceSubmodule_eq_inf_range φ m₀)) := by rfl

/-- Coercing `TensorProduct.sliceSubmoduleEquiv φ hm₀ v` to `M ⊗[k] V` gives `m₀ ⊗ₜ v.1`. -/
@[simp, grind =]
theorem coe_sliceSubmoduleEquiv_apply [Field k] [AddCommGroup M] [AddCommGroup V] [AddCommGroup P]
    [Module k M] [Module k V] [Module k P] (φ : P →ₗ[k] M ⊗[k] V) {m₀ : M} (hm₀ : m₀ ≠ 0)
    (v : sliceSubmodule φ m₀) :
    (sliceSubmoduleEquiv φ hm₀ v : M ⊗[k] V) = m₀ ⊗ₜ[k] v.val := by rfl

/-- Inverse of `TensorProduct.sliceSubmoduleEquiv` sends `m₀ ⊗ₜ v.1` back to `v`. -/
@[simp, grind =]
theorem sliceSubmoduleEquiv_symm_apply_tmul [Field k] [AddCommGroup M] [AddCommGroup V]
    [AddCommGroup P] [Module k M] [Module k V] [Module k P] (φ : P →ₗ[k] M ⊗[k] V)
    {m₀ : M} (hm₀ : m₀ ≠ 0) (v : sliceSubmodule φ m₀) :
    (sliceSubmoduleEquiv φ hm₀).symm
        ⟨m₀ ⊗ₜ[k] v.val, ⟨⟨⟨m₀, Submodule.mem_span_singleton_self m₀⟩ ⊗ₜ[k] ⟨v.val, trivial⟩, rfl⟩,
          mem_sliceSubmodule_iff.mp v.property⟩⟩ = v :=
  (sliceSubmoduleEquiv φ hm₀).symm_apply_apply v

/-- Finite dimension equality for `TensorProduct.sliceSubmodule` over a field `k` when `m₀ ≠ 0`
(both sides evaluate to `0` when infinite-dimensional). -/
theorem finrank_sliceSubmodule_eq [Field k] [AddCommGroup M] [AddCommGroup V] [AddCommGroup P]
    [Module k M] [Module k V] [Module k P] (φ : P →ₗ[k] M ⊗[k] V) {m₀ : M} (hm₀ : m₀ ≠ 0) :
    Module.finrank k (sliceSubmodule φ m₀) =
      Module.finrank k
        ↥(LinearMap.range (TensorProduct.mapIncl (Submodule.span k {m₀}) ⊤) ⊓ LinearMap.range φ) :=
  (sliceSubmoduleEquiv φ hm₀).finrank_eq

end SliceSubmodule

section Examples

/-- Concrete evaluation of `TensorProduct.contractRightPairing` on the shear tensor
`e₀ ⊗ₜ π₁ ∈ (Fin 2 → R) ⊗[R] Dual R (Fin 2 → R)` at `e₁`. -/
theorem contractRightPairing_fin_two_shear_apply (R : Type*) [CommSemiring R] :
    contractRightPairing LinearMap.id (Fin 2 → R)
      ((Pi.single 0 (1 : R) : Fin 2 → R) ⊗ₜ[R]
        LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 1)
      (Pi.single 1 1) = Pi.single 0 1 := by simp

/-- Non-vanishing example for `TensorProduct.contractRightPairing` on `Fin 2 → R` over any
nontrivial commutative semiring `R`. -/
theorem contractRightPairing_fin_two_shear_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] :
    contractRightPairing LinearMap.id (Fin 2 → R)
      ((Pi.single 0 (1 : R) : Fin 2 → R) ⊗ₜ[R]
        LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 1) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : (Fin 2 → R) →ₗ[R] (Fin 2 → R) ↦ f (Pi.single 1 1) 0) h
  rw [contractRightPairing_fin_two_shear_apply] at h0
  simp at h0

/-- Over any field `k`, the slice submodule at `(1, 0)` of the one-dimensional map
`LinearMap.toSpanSingleton k ((k × k) ⊗[k] (k × k)) ((1, 0) ⊗ₜ (1, 0))` on `(k × k) ⊗[k] (k × k)` is
proper and nontrivial (neither `⊥` nor `⊤`). -/
theorem sliceSubmodule_toSpanSingleton_prod_ne_bot_and_ne_top (k : Type*) [Field k] :
    sliceSubmodule
        (LinearMap.toSpanSingleton k ((k × k) ⊗[k] (k × k))
          (((1 : k), (0 : k)) ⊗ₜ[k] ((1 : k), (0 : k))))
        ((1 : k), (0 : k)) ≠ ⊥ ∧
      sliceSubmodule
        (LinearMap.toSpanSingleton k ((k × k) ⊗[k] (k × k))
          (((1 : k), (0 : k)) ⊗ₜ[k] ((1 : k), (0 : k))))
        ((1 : k), (0 : k)) ≠ ⊤ := by
  have hm₀ : ((1 : k), (0 : k)) ≠ 0 := by simp
  refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hmem : ((1 : k), (0 : k)) ∈ sliceSubmodule
        (LinearMap.toSpanSingleton k ((k × k) ⊗[k] (k × k))
          (((1 : k), (0 : k)) ⊗ₜ[k] ((1 : k), (0 : k))))
        ((1 : k), (0 : k)) := ⟨1, by simp⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hm₀ hmem
  · have hmem : ((0 : k), (1 : k)) ∈ sliceSubmodule
        (LinearMap.toSpanSingleton k ((k × k) ⊗[k] (k × k))
          (((1 : k), (0 : k)) ⊗ₜ[k] ((1 : k), (0 : k))))
        ((1 : k), (0 : k)) := htop ▸ Submodule.mem_top
    rcases hmem with ⟨c, hc⟩
    rw [LinearMap.toSpanSingleton_apply, ← tmul_smul] at hc
    have hpair := congrArg Prod.snd (injective_mk_of_ne_zero hm₀ hc)
    simp at hpair

end Examples

end TensorProduct
