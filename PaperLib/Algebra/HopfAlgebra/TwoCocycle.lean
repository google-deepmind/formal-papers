module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Hopf $2$-Cocycles and Bialgebra $2$-Cocycle Deformations

Over a commutative semiring $R$ and an $R$-bialgebra $K$, this module develops the Doi–Takeuchi
theory of normalized convolution-invertible Hopf $2$-cocycles and two-sided bialgebra deformations
$K^\sigma$:

1. **Normalized Hopf $2$-cocycles**: `HopfAlgebra.twoCocycleLHS`, `HopfAlgebra.twoCocycleRHS`,
   `HopfAlgebra.IsTwoCocycle`, and bundled `HopfAlgebra.TwoCocycle` carrying an explicit
   convolution inverse `σ.inv` in `WithConv (K ⊗[R] K →ₗ[R] R)`, together with `FunLike`,
   `LinearMapClass`, `@[ext]`, trivial and group-$2$-cocycle constructors, `[Nontrivial]` positive
   and negative witnesses, normalization of `σ.inv`, and the inverse cocycle identity.
2. **Bialgebra $2$-cocycle deformation $K^\sigma$**: carrier `HopfAlgebra.CocycleDeform σ` keeping
   the underlying $R$-coalgebra of $K$ via `coalgEquiv` and equipping it with the two-sided product
   $x \star_\sigma y = \sum \sigma(x_1, y_1)\, x_2 y_2\, \sigma^{-1}(x_3, y_3)$, `Semiring`, `Ring`,
   `Algebra R`, and `Bialgebra R`, plus the inverse $2$-cocycle `TwoCocycle.invCocycle` on
   $K^\sigma$ and the canonical bialgebra isomorphism `(CocycleDeform σ.invCocycle) ≃ₐc[R] K`.

The Doi–Takeuchi deformed antipode and `HopfAlgebra R (CocycleDeform σ)` instance live in the
companion module `PaperLib.Algebra.HopfAlgebra.TwoCocycleHopf`; right comodule-algebra
deformations $A_\sigma$ live in `PaperLib.Algebra.HopfAlgebra.CocycleComodule`.

## Main declarations

- `HopfAlgebra.twoCocycleLHS`, `HopfAlgebra.twoCocycleRHS`, `HopfAlgebra.IsTwoCocycle`,
  `HopfAlgebra.TwoCocycle`, `HopfAlgebra.TwoCocycle.ofIsTwoCocycle`,
  `HopfAlgebra.TwoCocycle.trivial`, `HopfAlgebra.TwoCocycle.ofGroupTwoCocycle`.
- `HopfAlgebra.CocycleDeform`, `HopfAlgebra.CocycleDeform.coalgEquiv`,
  `HopfAlgebra.CocycleDeform.instSemiring`, `HopfAlgebra.CocycleDeform.instRing`,
  `HopfAlgebra.CocycleDeform.instAlgebra`, `HopfAlgebra.CocycleDeform.instBialgebra`,
  `HopfAlgebra.TwoCocycle.invCocycle`, `HopfAlgebra.CocycleDeform.invCocycleBialgEquiv`.
-/

@[expose] public section

open scoped Coalgebra TensorProduct
open Coalgebra WithConv

/-! ### 1. Normalized Hopf $2$-cocycles -/

namespace HopfAlgebra

section TwoCocycleDefs

variable {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]

private lemma sum_right_counit_smul {ι : Type*} {x : K} (rx : Coalgebra.Repr R x ι) :
    ∑ i ∈ rx.index, Coalgebra.counit (R := R) (rx.right i) • rx.left i = x := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congrArg (TensorProduct.rid R K) (Coalgebra.sum_tmul_counit_eq (R := R) rx)

private noncomputable def reprOne : Coalgebra.Repr R (1 : K) Unit :=
  ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩

/-- Basis-free left-hand side of the Hopf $2$-cocycle condition on `(K ⊗[R] K) ⊗[R] K`:
on pure tensors, `((x ⊗ₜ y) ⊗ₜ z) ↦ ∑ σ(x₁ ⊗ₜ y₁) * σ(x₂ * y₂ ⊗ₜ z)`. -/
noncomputable def twoCocycleLHS (σ : K ⊗[R] K →ₗ[R] R) : (K ⊗[R] K) ⊗[R] K →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map σ (σ ∘ₗ (LinearMap.mul' R K).rTensor K) ∘ₗ
    (TensorProduct.assoc R (K ⊗[R] K) (K ⊗[R] K) K).toLinearMap ∘ₗ
    (Coalgebra.comul (R := R) (A := K ⊗[R] K)).rTensor K

/-- Basis-free right-hand side of the Hopf $2$-cocycle condition on `(K ⊗[R] K) ⊗[R] K`:
on pure tensors, `((x ⊗ₜ y) ⊗ₜ z) ↦ ∑ σ(y₁ ⊗ₜ z₁) * σ(x ⊗ₜ y₂ * z₂)`. -/
noncomputable def twoCocycleRHS (σ : K ⊗[R] K →ₗ[R] R) : (K ⊗[R] K) ⊗[R] K →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map σ (σ ∘ₗ (LinearMap.mul' R K).lTensor K) ∘ₗ
    (TensorProduct.leftComm R K (K ⊗[R] K) (K ⊗[R] K)).toLinearMap ∘ₗ
    (Coalgebra.comul (R := R) (A := K ⊗[R] K)).lTensor K ∘ₗ
    (TensorProduct.assoc R K K K).toLinearMap

/-- Definitional unfolding of `HopfAlgebra.twoCocycleLHS`. -/
theorem twoCocycleLHS_def (σ : K ⊗[R] K →ₗ[R] R) :
    twoCocycleLHS σ =
      LinearMap.mul' R R ∘ₗ TensorProduct.map σ (σ ∘ₗ (LinearMap.mul' R K).rTensor K) ∘ₗ
        (TensorProduct.assoc R (K ⊗[R] K) (K ⊗[R] K) K).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := K ⊗[R] K)).rTensor K := rfl

/-- Definitional unfolding of `HopfAlgebra.twoCocycleRHS`. -/
theorem twoCocycleRHS_def (σ : K ⊗[R] K →ₗ[R] R) :
    twoCocycleRHS σ =
      LinearMap.mul' R R ∘ₗ TensorProduct.map σ (σ ∘ₗ (LinearMap.mul' R K).lTensor K) ∘ₗ
        (TensorProduct.leftComm R K (K ⊗[R] K) (K ⊗[R] K)).toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := K ⊗[R] K)).lTensor K ∘ₗ
        (TensorProduct.assoc R K K K).toLinearMap := rfl

/-- Sweedler sum evaluation of `HopfAlgebra.twoCocycleLHS` on `(x ⊗ₜ y) ⊗ₜ z`. -/
theorem twoCocycleLHS_tmul {ι κ : Type*} (σ : K ⊗[R] K →ₗ[R] R) {x y : K}
    (rx : Coalgebra.Repr R x ι) (ry : Coalgebra.Repr R y κ) (z : K) :
    twoCocycleLHS σ ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      ∑ i ∈ rx.index, ∑ j ∈ ry.index,
        σ (rx.left i ⊗ₜ[R] ry.left j) * σ ((rx.right i * ry.right j) ⊗ₜ[R] z) := by
  rw [twoCocycleLHS_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, ← (rx.tmul ry).eq]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_toLinearMap, TensorProduct.assoc_tmul,
    TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    Finset.sum_product]

/-- Sweedler sum evaluation of `HopfAlgebra.twoCocycleRHS` on `(x ⊗ₜ y) ⊗ₜ z`. -/
theorem twoCocycleRHS_tmul {ι κ : Type*} (σ : K ⊗[R] K →ₗ[R] R) (x : K) {y z : K}
    (ry : Coalgebra.Repr R y ι) (rz : Coalgebra.Repr R z κ) :
    twoCocycleRHS σ ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      ∑ i ∈ ry.index, ∑ j ∈ rz.index,
        σ (ry.left i ⊗ₜ[R] rz.left j) * σ (x ⊗ₜ[R] (ry.right i * rz.right j)) := by
  rw [twoCocycleRHS_def]
  change LinearMap.mul' R R (TensorProduct.map σ (σ ∘ₗ (LinearMap.mul' R K).lTensor K)
    (TensorProduct.leftComm R K (K ⊗[R] K) (K ⊗[R] K)
      ((Coalgebra.comul (R := R) (A := K ⊗[R] K)).lTensor K (x ⊗ₜ[R] (y ⊗ₜ[R] z))))) = _
  rw [LinearMap.lTensor_tmul, ← (ry.tmul rz).eq]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    TensorProduct.tmul_sum, map_sum, TensorProduct.leftComm_tmul, TensorProduct.map_tmul,
    LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply, Finset.sum_product]

/-- Normalized convolution-invertible Hopf $2$-cocycle predicate on an $R$-bialgebra $K$:
$\sigma : K \otimes_R K \to_R R$ is convolution-invertible, satisfies the $2$-cocycle identity,
and is normalized by $\sigma(1 \otimes x) = \varepsilon(x) = \sigma(x \otimes 1)$. -/
def IsTwoCocycle (σ : K ⊗[R] K →ₗ[R] R) : Prop :=
  IsUnit (WithConv.toConv σ) ∧ twoCocycleLHS σ = twoCocycleRHS σ ∧
    (∀ x : K, σ (1 ⊗ₜ[R] x) = Coalgebra.counit (R := R) x) ∧
    (∀ x : K, σ (x ⊗ₜ[R] 1) = Coalgebra.counit (R := R) x)

/-- Definitional unfolding of `HopfAlgebra.IsTwoCocycle`. -/
theorem isTwoCocycle_def (σ : K ⊗[R] K →ₗ[R] R) :
    IsTwoCocycle σ =
      (IsUnit (WithConv.toConv σ) ∧ twoCocycleLHS σ = twoCocycleRHS σ ∧
        (∀ x : K, σ (1 ⊗ₜ[R] x) = Coalgebra.counit (R := R) x) ∧
        (∀ x : K, σ (x ⊗ₜ[R] 1) = Coalgebra.counit (R := R) x)) := rfl

/-- Equational characterization of `HopfAlgebra.IsTwoCocycle`. -/
@[grind =]
theorem isTwoCocycle_iff (σ : K ⊗[R] K →ₗ[R] R) :
    IsTwoCocycle σ ↔
      IsUnit (WithConv.toConv σ) ∧
      (∀ x y z : K,
        ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
          σ ((ℛ R x).left i ⊗ₜ[R] (ℛ R y).left j) *
            σ (((ℛ R x).right i * (ℛ R y).right j) ⊗ₜ[R] z) =
        ∑ i ∈ (ℛ R y).index, ∑ j ∈ (ℛ R z).index,
          σ ((ℛ R y).left i ⊗ₜ[R] (ℛ R z).left j) *
            σ (x ⊗ₜ[R] ((ℛ R y).right i * (ℛ R z).right j))) ∧
      (∀ x : K, σ (1 ⊗ₜ[R] x) = Coalgebra.counit (R := R) x) ∧
      (∀ x : K, σ (x ⊗ₜ[R] 1) = Coalgebra.counit (R := R) x) := by
  rw [isTwoCocycle_def]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · have h' := LinearMap.congr_fun h ((x ⊗ₜ[R] y) ⊗ₜ[R] z)
    rwa [twoCocycleLHS_tmul σ (ℛ R x) (ℛ R y) z, twoCocycleRHS_tmul σ x (ℛ R y) (ℛ R z)] at h'
  · refine TensorProduct.ext_threefold fun x y z ↦ ?_
    rw [twoCocycleLHS_tmul σ (ℛ R x) (ℛ R y) z, twoCocycleRHS_tmul σ x (ℛ R y) (ℛ R z)]
    exact h x y z

end TwoCocycleDefs

/-- A bundled normalized Hopf $2$-cocycle on an $R$-bialgebra $K$, carrying its explicit
convolution inverse `inv : K ⊗[R] K →ₗ[R] R`. -/
structure TwoCocycle (R : Type*) (K : Type*) [CommSemiring R] [Semiring K] [Bialgebra R K] where
  /-- Underlying $R$-linear map $\sigma : K \otimes_R K \to_R R$. -/
  toLinearMap : K ⊗[R] K →ₗ[R] R
  /-- Explicit convolution inverse $\sigma^{-1} : K \otimes_R K \to_R R$. -/
  inv : K ⊗[R] K →ₗ[R] R
  /-- Right convolution inverse law $\sigma * \sigma^{-1} = \varepsilon \otimes \varepsilon$. -/
  convMul_inv : WithConv.toConv toLinearMap * WithConv.toConv inv = 1
  /-- Left convolution inverse law $\sigma^{-1} * \sigma = \varepsilon \otimes \varepsilon$. -/
  inv_convMul : WithConv.toConv inv * WithConv.toConv toLinearMap = 1
  /-- The $2$-cocycle identity on $(K \otimes_R K) \otimes_R K$. -/
  cocycle : twoCocycleLHS toLinearMap = twoCocycleRHS toLinearMap
  /-- Left normalization $\sigma(1 \otimes x) = \varepsilon(x)$. -/
  one_left (x : K) : toLinearMap (1 ⊗ₜ[R] x) = Coalgebra.counit (R := R) x
  /-- Right normalization $\sigma(x \otimes 1) = \varepsilon(x)$. -/
  one_right (x : K) : toLinearMap (x ⊗ₜ[R] 1) = Coalgebra.counit (R := R) x

namespace TwoCocycle

section Basic

variable {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]

/-- `FunLike` instance coercing a `TwoCocycle R K` to a function `K ⊗[R] K → R`. -/
instance instFunLike : FunLike (TwoCocycle R K) (K ⊗[R] K) R where
  coe σ := σ.toLinearMap
  coe_injective σ τ h := by
    have hlin : σ.toLinearMap = τ.toLinearMap := LinearMap.ext (congr_fun h)
    have hinv : σ.inv = τ.inv := WithConv.toConv_injective <|
      left_inv_eq_right_inv (hlin ▸ σ.inv_convMul) τ.convMul_inv
    cases σ; cases τ; simp only at hlin hinv; subst hlin; subst hinv; rfl

/-- `LinearMapClass` instance on `TwoCocycle R K`. -/
instance instLinearMapClass : LinearMapClass (TwoCocycle R K) R (K ⊗[R] K) R where
  map_add σ := σ.toLinearMap.map_add
  map_smulₛₗ σ := σ.toLinearMap.map_smul

/-- Two Hopf $2$-cocycles are equal iff their underlying linear maps agree pointwise. -/
@[ext]
theorem ext {σ τ : TwoCocycle R K} (h : ∀ t : K ⊗[R] K, σ t = τ t) : σ = τ :=
  DFunLike.ext σ τ h

/-- Two Hopf $2$-cocycles are equal iff they agree on all pure tensors `x ⊗ₜ[R] y`. -/
theorem ext_tmul {σ τ : TwoCocycle R K} (h : ∀ x y : K, σ (x ⊗ₜ[R] y) = τ (x ⊗ₜ[R] y)) :
    σ = τ :=
  ext fun t ↦ LinearMap.congr_fun (TensorProduct.ext' h) t

@[simp, grind =] theorem coe_toLinearMap (σ : TwoCocycle R K) : ⇑σ.toLinearMap = σ := rfl

@[simp, grind =] theorem toLinearMap_apply (σ : TwoCocycle R K) (t : K ⊗[R] K) :
    σ.toLinearMap t = σ t := rfl

@[simp, grind =] theorem one_left_apply (σ : TwoCocycle R K) (x : K) :
    σ (1 ⊗ₜ[R] x) = Coalgebra.counit (R := R) x := σ.one_left x

@[simp, grind =] theorem one_right_apply (σ : TwoCocycle R K) (x : K) :
    σ (x ⊗ₜ[R] 1) = Coalgebra.counit (R := R) x := σ.one_right x

/-- Every bundled `TwoCocycle` satisfies `IsTwoCocycle`. -/
theorem isTwoCocycle (σ : TwoCocycle R K) : IsTwoCocycle σ.toLinearMap :=
  ⟨⟨⟨WithConv.toConv σ.toLinearMap, WithConv.toConv σ.inv, σ.convMul_inv, σ.inv_convMul⟩, rfl⟩,
    σ.cocycle, σ.one_left, σ.one_right⟩

private lemma convMul_eq_one_tmul {ι κ : Type*} {f g : K ⊗[R] K →ₗ[R] R}
    (hfg : toConv f * toConv g = 1) {x y : K}
    (rx : Coalgebra.Repr R x ι) (ry : Coalgebra.Repr R y κ) :
    ∑ i ∈ rx.index, ∑ j ∈ ry.index,
      f (rx.left i ⊗ₜ[R] ry.left j) * g (rx.right i ⊗ₜ[R] ry.right j) =
      Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y := by
  have h := congrArg (fun u : WithConv (K ⊗[R] K →ₗ[R] R) ↦ u (x ⊗ₜ[R] y)) hfg
  rw [(rx.tmul ry).convMul_apply, LinearMap.convOne_apply] at h
  simpa only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.counit_tmul,
    smul_eq_mul, mul_comm (Coalgebra.counit (R := R) y)] using h

/-- Pointwise right convolution-inverse sum identity:
$\sum \sigma(x_1 \otimes y_1)\sigma^{-1}(x_2 \otimes y_2) = \varepsilon(x)\varepsilon(y)$. -/
theorem sum_mul_inv {ι κ : Type*} (σ : TwoCocycle R K) {x y : K}
    (rx : Coalgebra.Repr R x ι) (ry : Coalgebra.Repr R y κ) :
    ∑ i ∈ rx.index, ∑ j ∈ ry.index,
      σ (rx.left i ⊗ₜ[R] ry.left j) * σ.inv (rx.right i ⊗ₜ[R] ry.right j) =
      Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y :=
  convMul_eq_one_tmul σ.convMul_inv rx ry

/-- Pointwise left convolution-inverse sum identity:
$\sum \sigma^{-1}(x_1 \otimes y_1)\sigma(x_2 \otimes y_2) = \varepsilon(x)\varepsilon(y)$. -/
theorem sum_inv_mul {ι κ : Type*} (σ : TwoCocycle R K) {x y : K}
    (rx : Coalgebra.Repr R x ι) (ry : Coalgebra.Repr R y κ) :
    ∑ i ∈ rx.index, ∑ j ∈ ry.index,
      σ.inv (rx.left i ⊗ₜ[R] ry.left j) * σ (rx.right i ⊗ₜ[R] ry.right j) =
      Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y :=
  convMul_eq_one_tmul σ.inv_convMul rx ry

/-- Pointwise Sweedler $2$-cocycle identity for `σ : TwoCocycle R K`. -/
theorem cocycle_apply {ι κ μ : Type*} (σ : TwoCocycle R K) {x y z : K}
    (rx : Coalgebra.Repr R x ι) (ry : Coalgebra.Repr R y κ) (rz : Coalgebra.Repr R z μ) :
    ∑ i ∈ rx.index, ∑ j ∈ ry.index,
      σ (rx.left i ⊗ₜ[R] ry.left j) * σ ((rx.right i * ry.right j) ⊗ₜ[R] z) =
    ∑ i ∈ ry.index, ∑ j ∈ rz.index,
      σ (ry.left i ⊗ₜ[R] rz.left j) * σ (x ⊗ₜ[R] (ry.right i * rz.right j)) := by
  have h := LinearMap.congr_fun σ.cocycle ((x ⊗ₜ[R] y) ⊗ₜ[R] z)
  rwa [twoCocycleLHS_tmul σ.toLinearMap rx ry z, twoCocycleRHS_tmul σ.toLinearMap x ry rz] at h

/-- Left normalization `σ.inv (1 ⊗ₜ x) = ε(x)` for the convolution inverse. -/
@[simp, grind =]
theorem inv_one_left (σ : TwoCocycle R K) (x : K) :
    σ.inv (1 ⊗ₜ[R] x) = Coalgebra.counit (R := R) x := by
  have h := σ.sum_inv_mul reprOne (ℛ R x)
  simp only [reprOne, Finset.sum_singleton, Bialgebra.counit_one, one_mul, one_left_apply] at h
  refine Eq.trans ?_ h
  conv_lhs => rw [← sum_right_counit_smul (ℛ R x), TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul, mul_comm]

/-- Right normalization `σ.inv (x ⊗ₜ 1) = ε(x)` for the convolution inverse. -/
@[simp, grind =]
theorem inv_one_right (σ : TwoCocycle R K) (x : K) :
    σ.inv (x ⊗ₜ[R] 1) = Coalgebra.counit (R := R) x := by
  have h := σ.sum_inv_mul (ℛ R x) reprOne
  simp only [reprOne, Finset.sum_singleton, Bialgebra.counit_one, mul_one, one_right_apply] at h
  refine Eq.trans ?_ h
  conv_lhs => rw [← sum_right_counit_smul (ℛ R x), TensorProduct.sum_tmul, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul, mul_comm]

/-- Bundle a linear map satisfying `IsTwoCocycle` into a `TwoCocycle R K`. -/
noncomputable def ofIsTwoCocycle {σ : K ⊗[R] K →ₗ[R] R} (h : IsTwoCocycle σ) : TwoCocycle R K :=
  let u := h.1.unit
  have hu : (u : WithConv (K ⊗[R] K →ₗ[R] R)) = WithConv.toConv σ := h.1.unit_spec
  { toLinearMap := σ
    inv := (↑u⁻¹ : WithConv (K ⊗[R] K →ₗ[R] R)).ofConv
    convMul_inv := by rw [WithConv.toConv_ofConv, ← hu, Units.mul_inv]
    inv_convMul := by rw [WithConv.toConv_ofConv, ← hu, Units.inv_mul]
    cocycle := h.2.1, one_left := h.2.2.1, one_right := h.2.2.2 }

@[simp, grind =] theorem toLinearMap_ofIsTwoCocycle {σ : K ⊗[R] K →ₗ[R] R} (h : IsTwoCocycle σ) :
    (ofIsTwoCocycle h).toLinearMap = σ := rfl

/-! #### Internal 3-fold coalgebra projections for convolution cocycle identities -/

variable (R K) in
private noncomputable def projL : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K :=
  (Coalgebra.TensorProduct.rid R R (K ⊗[R] K)).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id R (K ⊗[R] K))
      (Bialgebra.counitBialgHom R K).toCoalgHom)

variable (R K) in
private noncomputable def projM : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K :=
  Coalgebra.TensorProduct.map (Bialgebra.mulCoalgHom R K) (CoalgHom.id R K)

variable (R K) in
private noncomputable def projR : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K :=
  ((Coalgebra.TensorProduct.lid R (K ⊗[R] K)).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (Bialgebra.counitBialgHom R K).toCoalgHom
      (CoalgHom.id R (K ⊗[R] K)))).comp (Coalgebra.TensorProduct.assoc R R K K K).toCoalgHom

variable (R K) in
private noncomputable def projN : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K :=
  (Coalgebra.TensorProduct.map (CoalgHom.id R K) (Bialgebra.mulCoalgHom R K)).comp
    (Coalgebra.TensorProduct.assoc R R K K K).toCoalgHom

private lemma projL_tmul (a b c : K) :
    projL R K ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = Coalgebra.counit (R := R) c • (a ⊗ₜ[R] b) := rfl

private lemma projM_tmul (a b c : K) : projM R K ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = (a * b) ⊗ₜ[R] c := rfl

private lemma projR_tmul (a b c : K) :
    projR R K ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = Coalgebra.counit (R := R) a • (b ⊗ₜ[R] c) := rfl

private lemma projN_tmul (a b c : K) : projN R K ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = a ⊗ₜ[R] (b * c) := rfl

private lemma convPrecomp_twoCocycleLHS (σ : K ⊗[R] K →ₗ[R] R) :
    (projL R K).convPrecomp (toConv σ) * (projM R K).convPrecomp (toConv σ) =
      toConv (twoCocycleLHS σ) := by
  apply WithConv.ext; refine TensorProduct.ext_threefold fun a b c ↦ ?_
  rw [(((ℛ R a).tmul (ℛ R b)).tmul (ℛ R c)).convMul_apply,
    twoCocycleLHS_tmul σ (ℛ R a) (ℛ R b) c]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply,
    CoalgHom.coe_linearMapOfClass, projL_tmul, projM_tmul, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R c), TensorProduct.tmul_sum, map_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul]; ring

private lemma convPrecomp_twoCocycleRHS (σ : K ⊗[R] K →ₗ[R] R) :
    (projR R K).convPrecomp (toConv σ) * (projN R K).convPrecomp (toConv σ) =
      toConv (twoCocycleRHS σ) := by
  apply WithConv.ext; refine TensorProduct.ext_threefold fun a b c ↦ ?_
  rw [(((ℛ R a).tmul (ℛ R b)).tmul (ℛ R c)).convMul_apply,
    twoCocycleRHS_tmul σ a (ℛ R b) (ℛ R c)]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply,
    CoalgHom.coe_linearMapOfClass, projR_tmul, projN_tmul, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R a), TensorProduct.sum_tmul, map_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]; ring

private lemma convPrecomp_cocycle (σ : TwoCocycle R K) :
    (projL R K).convPrecomp (toConv σ.toLinearMap) *
        (projM R K).convPrecomp (toConv σ.toLinearMap) =
      (projR R K).convPrecomp (toConv σ.toLinearMap) *
        (projN R K).convPrecomp (toConv σ.toLinearMap) := by
  rw [convPrecomp_twoCocycleLHS, convPrecomp_twoCocycleRHS, σ.cocycle]

private lemma convPrecomp_inv_cocycle (σ : TwoCocycle R K) :
    (projM R K).convPrecomp (toConv σ.inv) * (projL R K).convPrecomp (toConv σ.inv) =
      (projN R K).convPrecomp (toConv σ.inv) * (projR R K).convPrecomp (toConv σ.inv) := by
  apply left_inv_eq_right_inv
    (a := (projL R K).convPrecomp (toConv σ.toLinearMap) *
      (projM R K).convPrecomp (toConv σ.toLinearMap))
  · rw [mul_assoc, ← mul_assoc ((projL R K).convPrecomp _), ← map_mul, σ.inv_convMul, map_one,
      one_mul, ← map_mul, σ.inv_convMul, map_one]
  · rw [convPrecomp_cocycle σ, mul_assoc, ← mul_assoc ((projN R K).convPrecomp _), ← map_mul,
      σ.convMul_inv, map_one, one_mul, ← map_mul, σ.convMul_inv, map_one]

/-- The inverse $2$-cocycle identity for `σ.inv`:
$\sum \sigma^{-1}(x_1 y_1 \otimes z)\sigma^{-1}(x_2 \otimes y_2) =
\sum \sigma^{-1}(x \otimes y_1 z_1)\sigma^{-1}(y_2 \otimes z_2)$. -/
theorem inv_cocycle_apply {ι κ μ : Type*} (σ : TwoCocycle R K) {x y z : K}
    (rx : Coalgebra.Repr R x ι) (ry : Coalgebra.Repr R y κ) (rz : Coalgebra.Repr R z μ) :
    ∑ i ∈ rx.index, ∑ j ∈ ry.index,
      σ.inv ((rx.left i * ry.left j) ⊗ₜ[R] z) * σ.inv (rx.right i ⊗ₜ[R] ry.right j) =
    ∑ i ∈ ry.index, ∑ j ∈ rz.index,
      σ.inv (x ⊗ₜ[R] (ry.left i * rz.left j)) * σ.inv (ry.right i ⊗ₜ[R] rz.right j) := by
  have heval := congrArg (fun f : WithConv ((K ⊗[R] K) ⊗[R] K →ₗ[R] R) ↦
    f ((x ⊗ₜ[R] y) ⊗ₜ[R] z)) (convPrecomp_inv_cocycle σ)
  rw [((rx.tmul ry).tmul rz).convMul_apply, ((rx.tmul ry).tmul rz).convMul_apply] at heval
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply,
    CoalgHom.coe_linearMapOfClass, projL_tmul, projM_tmul, projR_tmul, projN_tmul,
    map_smul, smul_eq_mul] at heval
  refine Eq.trans ?_ (heval.trans ?_)
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [← sum_right_counit_smul rz, TensorProduct.tmul_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul]; ring
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_rhs => rw [← sum_right_counit_smul rx, TensorProduct.sum_tmul, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]; ring

/-- Twisted $2$-cocycle cancellation identity: convolving `σ.inv` on the second and third factors
against `twoCocycleLHS σ` recovers `σ (a ⊗ₜ (b * c))`. -/
theorem sum_inv_mul_twoCocycleLHS {ι κ : Type*} (σ : TwoCocycle R K) (a : K) {b c : K}
    (rb : Coalgebra.Repr R b ι) (rc : Coalgebra.Repr R c κ) :
    ∑ j ∈ rb.index, ∑ k ∈ rc.index,
      σ.inv (rb.left j ⊗ₜ[R] rc.left k) *
        twoCocycleLHS σ.toLinearMap ((a ⊗ₜ[R] rb.right j) ⊗ₜ[R] rc.right k) =
      σ (a ⊗ₜ[R] (b * c)) := by
  have hconv : (projR R K).convPrecomp (toConv σ.inv) *
      ((projL R K).convPrecomp (toConv σ.toLinearMap) *
        (projM R K).convPrecomp (toConv σ.toLinearMap)) =
      (projN R K).convPrecomp (toConv σ.toLinearMap) := by
    rw [convPrecomp_cocycle σ, ← mul_assoc, ← map_mul, σ.inv_convMul, map_one, one_mul]
  have hev := congrArg (fun f : WithConv ((K ⊗[R] K) ⊗[R] K →ₗ[R] R) ↦
    f ((a ⊗ₜ[R] b) ⊗ₜ[R] c)) hconv
  rw [convPrecomp_twoCocycleLHS, (((ℛ R a).tmul rb).tmul rc).convMul_apply] at hev
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply,
    CoalgHom.coe_linearMapOfClass, projR_tmul, projN_tmul, map_smul, smul_eq_mul,
    toLinearMap_apply] at hev
  rw [← hev]; symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [← Coalgebra.sum_counit_smul (ℛ R a), TensorProduct.sum_tmul,
    TensorProduct.sum_tmul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_smul, smul_eq_mul]; ring

variable (R K) in
/-- The trivial Hopf $2$-cocycle $\varepsilon \otimes \varepsilon$ on any $R$-bialgebra $K$. -/
noncomputable def trivial : TwoCocycle R K :=
  have h1 : toConv (Coalgebra.counit (R := R) (A := K ⊗[R] K)) = 1 := by ext; simp
  { toLinearMap := Coalgebra.counit (R := R) (A := K ⊗[R] K)
    inv := Coalgebra.counit (R := R) (A := K ⊗[R] K)
    convMul_inv := by rw [h1, one_mul]
    inv_convMul := by rw [h1, one_mul]
    cocycle := WithConv.toConv_injective <| by
      rw [← convPrecomp_twoCocycleLHS, ← convPrecomp_twoCocycleRHS, h1, map_one, map_one, map_one,
        map_one]
    one_left x := by simp [TensorProduct.counit_tmul]
    one_right x := by simp [TensorProduct.counit_tmul] }

@[simp, grind =] theorem trivial_tmul (x y : K) :
    trivial R K (x ⊗ₜ[R] y) = Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y := by
  change Coalgebra.counit (R := R) (x ⊗ₜ[R] y) = _
  rw [TensorProduct.counit_tmul, smul_eq_mul, mul_comm]

@[simp, grind =] theorem trivial_inv_tmul (x y : K) :
    (trivial R K).inv (x ⊗ₜ[R] y) = Coalgebra.counit (R := R) x * Coalgebra.counit (R := R) y :=
  trivial_tmul x y

/-- Canonical `Inhabited` instance on `TwoCocycle R K`, given by `TwoCocycle.trivial`. -/
noncomputable instance instInhabited : Inhabited (TwoCocycle R K) := ⟨trivial R K⟩

end Basic

section GroupCocycle

variable {R : Type*} [CommSemiring R]

private noncomputable def reprSingle {G : Type*} (g : G) (r : R) :
    Coalgebra.Repr R (MonoidAlgebra.single g r) Unit :=
  ⟨{()}, fun _ ↦ MonoidAlgebra.single g 1, fun _ ↦ MonoidAlgebra.single g r, by
    simp [MonoidAlgebra.comul_single]⟩

/-- Auxiliary bilinear map on `MonoidAlgebra R G ⊗[R] MonoidAlgebra R G →ₗ[R] R` sending
`single g r ⊗ₜ single h s ↦ r * s * β g h`. -/
noncomputable def monoidAlgebraBilin {G : Type*} (β : G → G → R) :
    MonoidAlgebra R G ⊗[R] MonoidAlgebra R G →ₗ[R] R :=
  TensorProduct.lift <|
    (Finsupp.lsum R fun g ↦
      LinearMap.toSpanSingleton R (MonoidAlgebra R G →ₗ[R] R)
        ((Finsupp.lsum R fun h ↦ LinearMap.toSpanSingleton R R (β g h)) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv R).toLinearMap)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp, grind =] theorem monoidAlgebraBilin_single_tmul {G : Type*} (β : G → G → R) (g h : G)
    (r s : R) :
    monoidAlgebraBilin (R := R) β (MonoidAlgebra.single g r ⊗ₜ[R] MonoidAlgebra.single h s) =
      r * s * β g h := by
  change (((Finsupp.lsum R fun g' ↦
      LinearMap.toSpanSingleton R (MonoidAlgebra R G →ₗ[R] R)
        ((Finsupp.lsum R fun h' ↦ LinearMap.toSpanSingleton R R (β g' h')) ∘ₗ
          (MonoidAlgebra.coeffLinearEquiv R).toLinearMap))
      (Finsupp.single g r)) (MonoidAlgebra.single h s)) = r * s * β g h
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
  change r • ((Finsupp.lsum R fun h' ↦ LinearMap.toSpanSingleton R R (β g h'))
      (Finsupp.single h s)) = r * s * β g h
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Convolution of two basis-defined bilinear maps on `MonoidAlgebra R G` equals `1` when their
coefficients are pointwise multiplicative inverses. -/
theorem convMul_monoidAlgebraBilin_eq_one {G : Type*} [Monoid G] (β γ : G → G → R)
    (hβγ : ∀ g h : G, β g h * γ g h = 1) :
    toConv (monoidAlgebraBilin (R := R) β) * toConv (monoidAlgebraBilin (R := R) γ) = 1 := by
  apply WithConv.ofConv_injective; refine TensorProduct.ext' fun x y ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | single g r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | single h s =>
      change (toConv (monoidAlgebraBilin (R := R) β) * toConv (monoidAlgebraBilin (R := R) γ))
          (MonoidAlgebra.single g r ⊗ₜ[R] MonoidAlgebra.single h s) =
        (1 : WithConv (MonoidAlgebra R G ⊗[R] MonoidAlgebra R G →ₗ[R] R))
          (MonoidAlgebra.single g r ⊗ₜ[R] MonoidAlgebra.single h s)
      rw [((reprSingle g r).tmul (reprSingle h s)).convMul_apply, LinearMap.convOne_apply]
      simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
        reprSingle, Finset.sum_product, Finset.sum_singleton, monoidAlgebraBilin_single_tmul,
        one_mul, Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.counit_tmul,
        MonoidAlgebra.counit_single, CommSemiring.counit_apply, smul_eq_mul]
      calc β g h * (r * s * γ g h) = r * s * (β g h * γ g h) := by ring
        _ = s * r := by rw [hβγ g h]; ring

/-- A normalized group $2$-cocycle $\alpha : G \times G \to R^\times$ induces a Hopf $2$-cocycle
on the monoid algebra `MonoidAlgebra R G`. -/
noncomputable def ofGroupTwoCocycle {G : Type*} [Monoid G] (α : G → G → Rˣ)
    (hcocycle : ∀ g h k : G, (α g h : R) * (α (g * h) k : R) = (α h k : R) * (α g (h * k) : R))
    (hone_left : ∀ g : G, (α 1 g : R) = 1) (hone_right : ∀ g : G, (α g 1 : R) = 1) :
    TwoCocycle R (MonoidAlgebra R G) where
  toLinearMap := monoidAlgebraBilin fun g h ↦ (α g h : R)
  inv := monoidAlgebraBilin fun g h ↦ (↑(α g h)⁻¹ : R)
  convMul_inv := convMul_monoidAlgebraBilin_eq_one _ _ fun g h ↦ Units.mul_inv (α g h)
  inv_convMul := convMul_monoidAlgebraBilin_eq_one _ _ fun g h ↦ Units.inv_mul (α g h)
  cocycle := TensorProduct.ext_threefold fun x y z ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
          h₁, h₂]
      | single h s =>
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | single k t =>
          rw [twoCocycleLHS_tmul _ (reprSingle g r) (reprSingle h s),
            twoCocycleRHS_tmul _ _ (reprSingle h s) (reprSingle k t)]
          simp only [reprSingle, Finset.sum_singleton, MonoidAlgebra.single_mul_single,
            monoidAlgebraBilin_single_tmul, one_mul]
          calc (α g h : R) * (r * s * t * (α (g * h) k : R))
              = r * s * t * ((α g h : R) * (α (g * h) k : R)) := by ring
            _ = r * s * t * ((α h k : R) * (α g (h * k) : R)) := by rw [hcocycle g h k]
            _ = (α h k : R) * (r * (s * t) * (α g (h * k) : R)) := by ring
  one_left x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | single g r =>
      rw [MonoidAlgebra.one_def, monoidAlgebraBilin_single_tmul, one_mul, hone_left g, mul_one,
        MonoidAlgebra.counit_single, CommSemiring.counit_apply]
  one_right x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
    | single g r =>
      rw [MonoidAlgebra.one_def, monoidAlgebraBilin_single_tmul, mul_one, hone_right g, mul_one,
        MonoidAlgebra.counit_single, CommSemiring.counit_apply]

@[simp, grind =] theorem ofGroupTwoCocycle_single_tmul {G : Type*} [Monoid G] (α : G → G → Rˣ)
    (hcocycle : ∀ g h k : G, (α g h : R) * (α (g * h) k : R) = (α h k : R) * (α g (h * k) : R))
    (hone_left : ∀ g : G, (α 1 g : R) = 1) (hone_right : ∀ g : G, (α g 1 : R) = 1)
    (g h : G) (r s : R) :
    ofGroupTwoCocycle α hcocycle hone_left hone_right
      (MonoidAlgebra.single g r ⊗ₜ[R] MonoidAlgebra.single h s) = r * s * (α g h : R) :=
  monoidAlgebraBilin_single_tmul (fun a b ↦ (α a b : R)) g h r s

@[simp, grind =] theorem ofGroupTwoCocycle_inv_single_tmul {G : Type*} [Monoid G] (α : G → G → Rˣ)
    (hcocycle : ∀ g h k : G, (α g h : R) * (α (g * h) k : R) = (α h k : R) * (α g (h * k) : R))
    (hone_left : ∀ g : G, (α 1 g : R) = 1) (hone_right : ∀ g : G, (α g 1 : R) = 1)
    (g h : G) (r s : R) :
    (ofGroupTwoCocycle α hcocycle hone_left hone_right).inv
      (MonoidAlgebra.single g r ⊗ₜ[R] MonoidAlgebra.single h s) = r * s * (↑(α g h)⁻¹ : R) :=
  monoidAlgebraBilin_single_tmul (fun a b ↦ (↑(α a b)⁻¹ : R)) g h r s

end GroupCocycle

end TwoCocycle

/-! ### Non-vacuity and negative witnesses for `IsTwoCocycle` -/

section TwoCocycleWitnesses

/-- Positive `[Nontrivial]` witness: `TwoCocycle.trivial ℚ ℚ` satisfies `IsTwoCocycle`. -/
theorem isTwoCocycle_trivial_rat : IsTwoCocycle (TwoCocycle.trivial ℚ ℚ).toLinearMap :=
  (TwoCocycle.trivial ℚ ℚ).isTwoCocycle

/-- Over any nontrivial commutative semiring `R` and $R$-bialgebra $K$, the zero linear map
`0 : K ⊗[R] K →ₗ[R] R` is not a Hopf $2$-cocycle. -/
theorem not_isTwoCocycle_zero {R K : Type*} [CommSemiring R] [Nontrivial R]
    [Semiring K] [Bialgebra R K] : ¬ IsTwoCocycle (0 : K ⊗[R] K →ₗ[R] R) := fun h ↦ by
  have h1 := h.2.2.1 (1 : K)
  simp only [LinearMap.zero_apply, Bialgebra.counit_one] at h1
  exact zero_ne_one h1

/-- Negative `[Nontrivial]` witness: `0 : ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ` is not a Hopf $2$-cocycle. -/
theorem not_isTwoCocycle_zero_rat : ¬ IsTwoCocycle (0 : ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ) :=
  not_isTwoCocycle_zero

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Positive `[Nontrivial]` non-trivial group-cocycle witness on
`MonoidAlgebra ℚ (Multiplicative (ZMod 2))` with the sign $2$-cocycle $\alpha(g, h) = (-1)^{gh}$. -/
noncomputable def zmod2SignTwoCocycle :
    TwoCocycle ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  TwoCocycle.ofGroupTwoCocycle
    (fun g h : Multiplicative (ZMod 2) ↦
      if Multiplicative.toAdd g = 1 ∧ Multiplicative.toAdd h = 1 then (-1 : ℚˣ) else 1)
    (fun g h k ↦ by
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with hg | hg <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd h) with hh | hh <;>
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd k) with hk | hk <;>
      simp only [toAdd_mul, hg, hh, hk, h01, h11, zero_add, add_zero,
        and_false, and_true, ↓reduceIte, Units.val_one, Units.val_neg, mul_one, one_mul])
    (fun g ↦ by
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with hg | hg <;>
      simp only [toAdd_one, hg, h01, false_and, ↓reduceIte, Units.val_one])
    (fun g ↦ by
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g) with hg | hg <;>
      simp only [toAdd_one, hg, h01, and_false, ↓reduceIte, Units.val_one])

@[simp, grind =] theorem zmod2SignTwoCocycle_single_tmul (g h : Multiplicative (ZMod 2))
    (r s : ℚ) :
    zmod2SignTwoCocycle (MonoidAlgebra.single g r ⊗ₜ[ℚ] MonoidAlgebra.single h s) =
      r * s *
        (if Multiplicative.toAdd g = 1 ∧ Multiplicative.toAdd h = 1 then (-1 : ℚ) else 1) := by
  rw [zmod2SignTwoCocycle, TwoCocycle.ofGroupTwoCocycle_single_tmul]
  split_ifs <;> simp

@[simp, grind =] theorem zmod2SignTwoCocycle_inv_single_tmul (g h : Multiplicative (ZMod 2))
    (r s : ℚ) :
    zmod2SignTwoCocycle.inv (MonoidAlgebra.single g r ⊗ₜ[ℚ] MonoidAlgebra.single h s) =
      r * s *
        (if Multiplicative.toAdd g = 1 ∧ Multiplicative.toAdd h = 1 then (-1 : ℚ) else 1) := by
  rw [zmod2SignTwoCocycle, TwoCocycle.ofGroupTwoCocycle_inv_single_tmul]
  split_ifs <;> simp

/-- The sign $2$-cocycle on `MonoidAlgebra ℚ (Multiplicative (ZMod 2))` is distinct from the
trivial $2$-cocycle. -/
theorem zmod2SignTwoCocycle_ne_trivial :
    zmod2SignTwoCocycle ≠ TwoCocycle.trivial ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  intro h
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hv := DFunLike.congr_fun h (MonoidAlgebra.single g (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single g 1)
  rw [zmod2SignTwoCocycle_single_tmul, TwoCocycle.trivial_tmul] at hv
  simp [g] at hv
  norm_num at hv

end TwoCocycleWitnesses

/-! ### 2. Hopf $2$-cocycle deformation $K^\sigma$ -/

/-- Carrier wrapper for the Hopf $2$-cocycle deformation $K^\sigma$ of an $R$-bialgebra (or
$R$-Hopf algebra) $K$ by a normalized Hopf $2$-cocycle `σ : TwoCocycle R K`. It keeps the
underlying $R$-coalgebra of $K$ and deforms multiplication via
$x \star_\sigma y = \sum \sigma(x_1, y_1)\, x_2 y_2\, \sigma^{-1}(x_3, y_3)$. -/
structure CocycleDeform {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]
    (σ : TwoCocycle R K) where
  /-- Wrap an element of `K` into `CocycleDeform σ`. -/
  toDeform ::
  /-- Unwrap an element of `CocycleDeform σ` back into `K`. -/
  ofDeform : K

namespace CocycleDeform

section Carrier

variable {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K] {σ : TwoCocycle R K}

/-- Two elements of `CocycleDeform σ` are equal iff their unwrapped values in `K` agree. -/
@[ext]
theorem ext {x y : CocycleDeform σ} (h : x.ofDeform = y.ofDeform) : x = y := by
  cases x; cases y; congr

/-- Canonical bijection `CocycleDeform σ ≃ K`. -/
def equiv (σ : TwoCocycle R K) : CocycleDeform σ ≃ K :=
  ⟨ofDeform, toDeform, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : CocycleDeform σ) : equiv σ x = x.ofDeform := rfl

@[simp, grind =] theorem equiv_symm_apply (x : K) : (equiv σ).symm x = toDeform x := rfl

@[simp] theorem ofDeform_toDeform (x : K) : (toDeform (σ := σ) x).ofDeform = x := rfl

@[simp] theorem toDeform_ofDeform (x : CocycleDeform σ) : toDeform x.ofDeform = x := rfl

@[simp, grind =] theorem ofDeform_inj {x y : CocycleDeform σ} : x.ofDeform = y.ofDeform ↔ x = y :=
  (equiv σ).injective.eq_iff

instance instNontrivial [Nontrivial K] : Nontrivial (CocycleDeform σ) := (equiv σ).nontrivial

instance instSubsingleton [Subsingleton K] : Subsingleton (CocycleDeform σ) :=
  (equiv σ).subsingleton

instance instUnique [Unique K] : Unique (CocycleDeform σ) := (equiv σ).unique

instance instDecidableEq [DecidableEq K] : DecidableEq (CocycleDeform σ) := (equiv σ).decidableEq

/-- Unchanged `AddCommMonoid` structure on `CocycleDeform σ`. -/
instance instAddCommMonoid : AddCommMonoid (CocycleDeform σ) where
  zero := toDeform 0; add a b := toDeform (a.ofDeform + b.ofDeform)
  nsmul n a := toDeform (n • a.ofDeform)
  add_assoc a b c := ext (add_assoc a.ofDeform b.ofDeform c.ofDeform)
  zero_add a := ext (zero_add a.ofDeform); add_zero a := ext (add_zero a.ofDeform)
  nsmul_zero a := ext (zero_nsmul a.ofDeform); nsmul_succ n a := ext (succ_nsmul a.ofDeform n)
  add_comm a b := ext (add_comm a.ofDeform b.ofDeform)

/-- Unchanged `Module R` structure on `CocycleDeform σ`. -/
instance instModule : Module R (CocycleDeform σ) where
  smul r a := toDeform (r • a.ofDeform)
  one_smul x := ext (one_smul R x.ofDeform); mul_smul r s x := ext (mul_smul r s x.ofDeform)
  smul_zero r := ext (smul_zero r); smul_add r x y := ext (smul_add r x.ofDeform y.ofDeform)
  add_smul r s x := ext (add_smul r s x.ofDeform); zero_smul x := ext (zero_smul R x.ofDeform)

@[simp, grind =] theorem toDeform_zero : toDeform (σ := σ) 0 = 0 := rfl

@[simp, grind =] theorem ofDeform_zero : (0 : CocycleDeform σ).ofDeform = 0 := rfl

@[simp, grind =] theorem toDeform_add (a b : K) :
    toDeform (σ := σ) (a + b) = toDeform a + toDeform b := rfl

@[simp, grind =] theorem ofDeform_add (a b : CocycleDeform σ) :
    (a + b).ofDeform = a.ofDeform + b.ofDeform := rfl

@[simp, grind =] theorem toDeform_smul (r : R) (a : K) :
    toDeform (σ := σ) (r • a) = r • toDeform a := rfl

@[simp, grind =] theorem ofDeform_smul (r : R) (a : CocycleDeform σ) :
    (r • a).ofDeform = r • a.ofDeform := rfl

@[simp, grind =] theorem ofDeform_sum {ι : Type*} (s : Finset ι) (f : ι → CocycleDeform σ) :
    (∑ i ∈ s, f i).ofDeform = ∑ i ∈ s, (f i).ofDeform :=
  map_sum ({ toFun := ofDeform, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    CocycleDeform σ →+ K) f s

@[simp, grind =] theorem toDeform_sum {ι : Type*} (s : Finset ι) (f : ι → K) :
    toDeform (σ := σ) (∑ i ∈ s, f i) = ∑ i ∈ s, toDeform (f i) := ext (by simp)

/-- Canonical `R`-linear equivalence `CocycleDeform σ ≃ₗ[R] K`. -/
def linearEquiv (σ : TwoCocycle R K) : CocycleDeform σ ≃ₗ[R] K :=
  { equiv σ with map_add' _ _ := rfl, map_smul' _ _ := rfl }

@[simp, grind =] theorem linearEquiv_apply (x : CocycleDeform σ) :
    linearEquiv σ x = x.ofDeform := rfl

@[simp, grind =] theorem linearEquiv_symm_apply (x : K) :
    (linearEquiv σ).symm x = toDeform x := rfl

/-- Unchanged $R$-coalgebra structure on `CocycleDeform σ`, transported along `linearEquiv σ`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (CocycleDeform σ) where
  comul := TensorProduct.map (linearEquiv σ).symm.toLinearMap (linearEquiv σ).symm.toLinearMap ∘ₗ
    Coalgebra.comul ∘ₗ (linearEquiv σ).toLinearMap
  counit := Coalgebra.counit ∘ₗ (linearEquiv σ).toLinearMap

/-- Canonical $R$-coalgebra isomorphism `CocycleDeform σ ≃ₗc[R] K`. -/
noncomputable def coalgEquiv (σ : TwoCocycle R K) : CocycleDeform σ ≃ₗc[R] K where
  __ := linearEquiv σ
  counit_comp := rfl
  map_comp_comul := by
    have hcomp : (linearEquiv σ).toLinearMap ∘ₗ (linearEquiv σ).symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun _ ↦ rfl
    change TensorProduct.map (linearEquiv σ).toLinearMap (linearEquiv σ).toLinearMap ∘ₗ
      (TensorProduct.map (linearEquiv σ).symm.toLinearMap (linearEquiv σ).symm.toLinearMap ∘ₗ
        (Coalgebra.comul ∘ₗ (linearEquiv σ).toLinearMap)) =
      Coalgebra.comul ∘ₗ (linearEquiv σ).toLinearMap
    rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, hcomp, TensorProduct.map_id,
      LinearMap.id_comp]

/-- Unchanged coassociative $R$-coalgebra instance on `CocycleDeform σ`. -/
noncomputable instance instCoalgebra : Coalgebra R (CocycleDeform σ) :=
  (coalgEquiv σ).symm.toCoalgebra

@[simp, grind =] theorem coalgEquiv_apply (x : CocycleDeform σ) :
    coalgEquiv σ x = x.ofDeform := rfl

@[simp, grind =] theorem coalgEquiv_symm_apply (x : K) :
    (coalgEquiv σ).symm x = toDeform x := rfl

@[simp, grind =] theorem counit_toDeform (x : K) :
    Coalgebra.counit (R := R) (toDeform (σ := σ) x) = Coalgebra.counit (R := R) x := rfl

@[simp, grind =] theorem counit_eq (x : CocycleDeform σ) :
    Coalgebra.counit (R := R) x = Coalgebra.counit (R := R) x.ofDeform := rfl

private noncomputable def reprToDeform {ι : Type*} {x : K} (rx : Coalgebra.Repr R x ι) :
    Coalgebra.Repr R (toDeform (σ := σ) x) ι :=
  ⟨rx.index, fun i ↦ toDeform (rx.left i), fun i ↦ toDeform (rx.right i), by
    symm
    change TensorProduct.map (linearEquiv σ).symm.toLinearMap (linearEquiv σ).symm.toLinearMap
      (Coalgebra.comul x) = _
    rw [← rx.eq, map_sum]; rfl⟩

/-! #### Deformed multiplication on `CocycleDeform σ` via convolution -/

/-- Underlying bilinear map of the deformed multiplication $\star_\sigma$ on $K$:
$\mu_\sigma = (\eta \circ \sigma) * \mu * (\eta \circ \sigma^{-1})$ in
`WithConv (K ⊗[R] K →ₗ[R] K)`. -/
noncomputable def deformedMulMap (σ : TwoCocycle R K) : K ⊗[R] K →ₗ[R] K :=
  (toConv (Algebra.linearMap R K ∘ₗ σ.toLinearMap) * toConv (LinearMap.mul' R K) *
    toConv (Algebra.linearMap R K ∘ₗ σ.inv)).ofConv

/-- Definitional unfolding of `deformedMulMap`. -/
theorem deformedMulMap_def (σ : TwoCocycle R K) :
    deformedMulMap σ =
      (toConv (Algebra.linearMap R K ∘ₗ σ.toLinearMap) * toConv (LinearMap.mul' R K) *
        toConv (Algebra.linearMap R K ∘ₗ σ.inv)).ofConv := rfl

private lemma conv_deformedMulMap (σ : TwoCocycle R K) :
    toConv (deformedMulMap σ) =
      toConv (Algebra.linearMap R K ∘ₗ σ.toLinearMap) * toConv (LinearMap.mul' R K) *
        toConv (Algebra.linearMap R K ∘ₗ σ.inv) := rfl

/-- Sweedler expansion of `deformedMulMap σ` on pure tensors `x ⊗ₜ y`. -/
theorem deformedMulMap_tmul_repr {ι₁ ι₂ κ₁ κ₂ : Type*} (σ : TwoCocycle R K) {x y : K}
    (rx : Coalgebra.Repr R x ι₁) (rx' : ∀ i, Coalgebra.Repr R (rx.right i) ι₂)
    (ry : Coalgebra.Repr R y κ₁) (ry' : ∀ j, Coalgebra.Repr R (ry.right j) κ₂) :
    deformedMulMap σ (x ⊗ₜ[R] y) =
      ∑ i ∈ rx.index, ∑ j ∈ ry.index, ∑ i' ∈ (rx' i).index, ∑ j' ∈ (ry' j).index,
        σ (rx.left i ⊗ₜ[R] ry.left j) •
          (((rx' i).left i' * (ry' j).left j') *
            algebraMap R K (σ.inv ((rx' i).right i' ⊗ₜ[R] (ry' j).right j'))) := by
  rw [deformedMulMap_def, mul_assoc]
  change (toConv (Algebra.linearMap R K ∘ₗ σ.toLinearMap) *
      (toConv (LinearMap.mul' R K) * toConv (Algebra.linearMap R K ∘ₗ σ.inv))) (x ⊗ₜ[R] y) = _
  rw [(rx.tmul ry).convMul_apply]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [((rx' i).tmul (ry' j)).convMul_apply]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, LinearMap.comp_apply, Algebra.linearMap_apply, TwoCocycle.toLinearMap_apply,
    LinearMap.mul'_apply, Finset.mul_sum, Algebra.smul_def]

private lemma sum_counit_right_counit_smul (x : K) :
    ∑ i ∈ (ℛ R x).index, Coalgebra.counit (R := R) ((ℛ R x).left i) •
      (∑ i' ∈ (ℛ R ((ℛ R x).right i)).index,
        Coalgebra.counit (R := R) ((ℛ R ((ℛ R x).right i)).right i') •
          (ℛ R ((ℛ R x).right i)).left i') = x := by
  simp_rw [sum_right_counit_smul]; exact Coalgebra.sum_counit_smul (ℛ R x)

@[simp, grind =] theorem deformedMulMap_one_tmul (σ : TwoCocycle R K) (x : K) :
    deformedMulMap σ (1 ⊗ₜ[R] x) = x := by
  rw [deformedMulMap_tmul_repr σ reprOne (fun _ ↦ reprOne) (ℛ R x) (fun j ↦ ℛ R ((ℛ R x).right j))]
  simp only [reprOne, Finset.sum_singleton, TwoCocycle.one_left_apply, TwoCocycle.inv_one_left,
    one_mul]
  conv_rhs => rw [← sum_counit_right_counit_smul (R := R) x]
  refine Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j' _ ↦ by
      rw [← Algebra.commutes _ ((ℛ R ((ℛ R x).right j)).left j'), ← Algebra.smul_def]

@[simp, grind =] theorem deformedMulMap_tmul_one (σ : TwoCocycle R K) (x : K) :
    deformedMulMap σ (x ⊗ₜ[R] 1) = x := by
  rw [deformedMulMap_tmul_repr σ (ℛ R x) (fun i ↦ ℛ R ((ℛ R x).right i)) reprOne (fun _ ↦ reprOne)]
  simp only [reprOne, Finset.sum_singleton, TwoCocycle.one_right_apply, TwoCocycle.inv_one_right,
    mul_one]
  conv_rhs => rw [← sum_counit_right_counit_smul (R := R) x]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i' _ ↦ by
      rw [← Algebra.commutes _ ((ℛ R ((ℛ R x).right i)).left i'), ← Algebra.smul_def]

private lemma counit_deformedMulMap (σ : TwoCocycle R K) :
    Coalgebra.counit (R := R) ∘ₗ deformedMulMap σ =
      Coalgebra.counit (R := R) (A := K ⊗[R] K) := by
  apply WithConv.toConv_injective
  change (Bialgebra.counitAlgHom R K).convPostcomp (toConv (deformedMulMap σ)) = _
  rw [conv_deformedMulMap, map_mul, map_mul]
  have h1 : ∀ f : K ⊗[R] K →ₗ[R] R,
      (Bialgebra.counitAlgHom R K).convPostcomp (toConv (Algebra.linearMap R K ∘ₗ f)) =
        toConv f := fun f ↦ WithConv.ext <| TensorProduct.ext' fun x y ↦ by simp
  have hM : (Bialgebra.counitAlgHom R K).convPostcomp (toConv (LinearMap.mul' R K)) = 1 :=
    WithConv.ext <| TensorProduct.ext' fun x y ↦ by simp [TensorProduct.counit_tmul, mul_comm]
  rw [h1, hM, h1, mul_one, σ.convMul_inv]
  exact WithConv.ext <| TensorProduct.ext' fun x y ↦ by simp

private lemma comul_deformedMulMap (σ : TwoCocycle R K) :
    Coalgebra.comul ∘ₗ deformedMulMap σ =
      TensorProduct.map (deformedMulMap σ) (deformedMulMap σ) ∘ₗ
        Coalgebra.comul (R := R) (A := K ⊗[R] K) := by
  apply WithConv.toConv_injective
  let incL := Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := K) (B := K)
  let incR := Algebra.TensorProduct.includeRight (R := R) (A := K) (B := K)
  have hRHS : toConv (TensorProduct.map (deformedMulMap σ) (deformedMulMap σ) ∘ₗ
        Coalgebra.comul (R := R) (A := K ⊗[R] K)) =
      incL.convPostcomp (toConv (deformedMulMap σ)) *
      incR.convPostcomp (toConv (deformedMulMap σ)) := by
    apply WithConv.ext; refine TensorProduct.ext' fun x y ↦ ?_
    rw [((ℛ R x).tmul (ℛ R y)).convMul_apply]
    change (TensorProduct.map (deformedMulMap σ) (deformedMulMap σ)) (Coalgebra.comul (x ⊗ₜ[R] y)) =
      _
    rw [← ((ℛ R x).tmul (ℛ R y)).eq, map_sum]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      Finset.sum_product, TensorProduct.map_tmul, AlgHom.convPostcomp_apply_ofConv,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, incL, incR,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change (Bialgebra.comulAlgHom R K).convPostcomp (toConv (deformedMulMap σ)) = _
  rw [hRHS, conv_deformedMulMap, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
  have hηL : ∀ f : K ⊗[R] K →ₗ[R] R, incL.convPostcomp (toConv (Algebra.linearMap R K ∘ₗ f)) =
      (Algebra.ofId R (K ⊗[R] K)).convPostcomp (toConv f) := fun f ↦
    WithConv.ext <| TensorProduct.ext' fun x y ↦ by
      simp [incL, Algebra.TensorProduct.algebraMap_apply]
  have hηR : ∀ f : K ⊗[R] K →ₗ[R] R, incR.convPostcomp (toConv (Algebra.linearMap R K ∘ₗ f)) =
      (Algebra.ofId R (K ⊗[R] K)).convPostcomp (toConv f) := fun f ↦
    WithConv.ext <| TensorProduct.ext' fun x y ↦ by
      simp only [incR, AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, Algebra.TensorProduct.includeRight_apply, Algebra.linearMap_apply,
        Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
        Algebra.TensorProduct.one_def]
  have hηΔ : ∀ f : K ⊗[R] K →ₗ[R] R,
      (Bialgebra.comulAlgHom R K).convPostcomp (toConv (Algebra.linearMap R K ∘ₗ f)) =
      (Algebra.ofId R (K ⊗[R] K)).convPostcomp (toConv f) := fun f ↦
    WithConv.ext <| TensorProduct.ext' fun x y ↦ by simp
  have hμΔ : (Bialgebra.comulAlgHom R K).convPostcomp (toConv (LinearMap.mul' R K)) =
      incL.convPostcomp (toConv (LinearMap.mul' R K)) *
      incR.convPostcomp (toConv (LinearMap.mul' R K)) := by
    apply WithConv.ext; refine TensorProduct.ext' fun x y ↦ ?_
    rw [((ℛ R x).tmul (ℛ R y)).convMul_apply]
    simp only [incL, incR, AlgHom.convPostcomp_apply_ofConv, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, Bialgebra.comulAlgHom_apply, LinearMap.mul'_apply,
      Bialgebra.comul_mul, Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
      Coalgebra.Repr.tmul_right, Finset.sum_product, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
    rw [← (ℛ R x).eq, ← (ℛ R y).eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Algebra.TensorProduct.tmul_mul_tmul ..
  rw [hηL, hηL, hηR, hηR, hηΔ, hηΔ, hμΔ]
  set σ' := (Algebra.ofId R (K ⊗[R] K)).convPostcomp (toConv σ.toLinearMap)
  set σi' := (Algebra.ofId R (K ⊗[R] K)).convPostcomp (toConv σ.inv)
  set mL := incL.convPostcomp (toConv (LinearMap.mul' R K))
  set mR := incR.convPostcomp (toConv (LinearMap.mul' R K))
  have hcancel : σi' * σ' = 1 := by simp only [σi', σ', ← map_mul, σ.inv_convMul, map_one]
  calc σ' * (mL * mR) * σi' = σ' * mL * (1 * mR) * σi' := by simp only [one_mul, mul_assoc]
    _ = σ' * mL * (σi' * σ' * mR) * σi' := by rw [hcancel]
    _ = (σ' * mL * σi') * (σ' * mR * σi') := by simp only [mul_assoc]

private noncomputable def deformedMulCoalgHom (σ : TwoCocycle R K) : K ⊗[R] K →ₗc[R] K where
  toLinearMap := deformedMulMap σ
  counit_comp := counit_deformedMulMap σ
  map_comp_comul := (comul_deformedMulMap σ).symm

private lemma algebraMap_mul_right_smul (a b c d : R) (w : K) :
    (a * b) • (w * algebraMap R K (c * d)) = a • c • b • d • w := by
  rw [← Algebra.commutes _ w, ← Algebra.smul_def, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1; ring

private lemma convPrecomp_deformedMul_left (σ : TwoCocycle R K) (g : K ⊗[R] K →ₗ[R] K) :
    (Coalgebra.TensorProduct.map (deformedMulCoalgHom σ) (CoalgHom.id R K)).convPrecomp (toConv g) =
      (Algebra.ofId R K).convPostcomp ((TwoCocycle.projL R K).convPrecomp (toConv σ.toLinearMap)) *
        (TwoCocycle.projM R K).convPrecomp (toConv g) *
        (Algebra.ofId R K).convPostcomp ((TwoCocycle.projL R K).convPrecomp (toConv σ.inv)) := by
  apply WithConv.ext; refine TensorProduct.ext_threefold fun a b c ↦ ?_
  change g (deformedMulMap σ (a ⊗ₜ[R] b) ⊗ₜ[R] c) = _
  rw [deformedMulMap_tmul_repr σ (ℛ R a) (fun i ↦ ℛ R ((ℛ R a).right i))
    (ℛ R b) (fun j ↦ ℛ R ((ℛ R b).right j)),
    mul_assoc, (((ℛ R a).tmul (ℛ R b)).tmul (ℛ R c)).convMul_apply]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, TensorProduct.sum_tmul, map_sum, AlgHom.convPostcomp_apply_ofConv,
    CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    CoalgHom.coe_linearMapOfClass, TwoCocycle.projL_tmul, Algebra.ofId_apply,
    TwoCocycle.toLinearMap_apply, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  symm
  conv_lhs =>
    arg 2; ext k
    rw [(((ℛ R ((ℛ R a).right i)).tmul (ℛ R ((ℛ R b).right j))).tmul
      (ℛ R ((ℛ R c).right k))).convMul_apply, Finset.mul_sum]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      Finset.sum_product, AlgHom.convPostcomp_apply_ofConv, CoalgHom.convPrecomp_apply_ofConv,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, CoalgHom.coe_linearMapOfClass,
      TwoCocycle.projM_tmul, TwoCocycle.projL_tmul, Algebra.ofId_apply, map_smul, smul_eq_mul,
      ← Algebra.smul_def]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
  conv_rhs => rw [← sum_counit_right_counit_smul (R := R) c, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TensorProduct.tmul_smul, TensorProduct.tmul_sum, map_smul, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k' _ ↦ by
    conv_rhs =>
      rw [TensorProduct.tmul_smul, map_smul, ← TensorProduct.smul_tmul', map_smul,
        ← Algebra.commutes (σ.inv _), ← Algebra.smul_def, ← TensorProduct.smul_tmul', map_smul]
    exact algebraMap_mul_right_smul ..

private lemma convPrecomp_deformedMul_right (σ : TwoCocycle R K) (g : K ⊗[R] K →ₗ[R] K) :
    ((Coalgebra.TensorProduct.map (CoalgHom.id R K) (deformedMulCoalgHom σ)).comp
      (Coalgebra.TensorProduct.assoc R R K K K).toCoalgHom).convPrecomp (toConv g) =
      (Algebra.ofId R K).convPostcomp ((TwoCocycle.projR R K).convPrecomp (toConv σ.toLinearMap)) *
        (TwoCocycle.projN R K).convPrecomp (toConv g) *
        (Algebra.ofId R K).convPostcomp ((TwoCocycle.projR R K).convPrecomp (toConv σ.inv)) := by
  apply WithConv.ext; refine TensorProduct.ext_threefold fun a b c ↦ ?_
  change g (a ⊗ₜ[R] deformedMulMap σ (b ⊗ₜ[R] c)) = _
  rw [deformedMulMap_tmul_repr σ (ℛ R b) (fun j ↦ ℛ R ((ℛ R b).right j))
    (ℛ R c) (fun k ↦ ℛ R ((ℛ R c).right k)),
    mul_assoc, (((ℛ R a).tmul (ℛ R b)).tmul (ℛ R c)).convMul_apply]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    Finset.sum_product, TensorProduct.tmul_sum, map_sum, AlgHom.convPostcomp_apply_ofConv,
    CoalgHom.convPrecomp_apply_ofConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    CoalgHom.coe_linearMapOfClass, TwoCocycle.projR_tmul, Algebra.ofId_apply,
    TwoCocycle.toLinearMap_apply, map_smul, smul_eq_mul]
  symm
  conv_lhs =>
    arg 2; ext i; arg 2; ext j; arg 2; ext k
    rw [(((ℛ R ((ℛ R a).right i)).tmul (ℛ R ((ℛ R b).right j))).tmul
      (ℛ R ((ℛ R c).right k))).convMul_apply, Finset.mul_sum]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      Finset.sum_product, AlgHom.convPostcomp_apply_ofConv, CoalgHom.convPrecomp_apply_ofConv,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, CoalgHom.coe_linearMapOfClass,
      TwoCocycle.projN_tmul, TwoCocycle.projR_tmul, Algebra.ofId_apply, map_smul, smul_eq_mul,
      ← Algebra.smul_def]
    rw [Finset.sum_comm]
    arg 2; ext j'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
  conv_rhs => rw [← sum_counit_right_counit_smul (R := R) a, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.smul_tmul', TensorProduct.sum_tmul, map_smul, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i' _ ↦ by
    conv_rhs =>
      rw [← TensorProduct.smul_tmul', map_smul, TensorProduct.tmul_smul, map_smul,
        ← Algebra.commutes (σ.inv _), ← Algebra.smul_def, TensorProduct.tmul_smul, map_smul]
    exact algebraMap_mul_right_smul ..

private lemma counitPostcomp_precomp_algebraMap (p : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K)
    (u : K ⊗[R] K →ₗ[R] R) :
    (Bialgebra.counitAlgHom R K).convPostcomp
      (p.convPrecomp (toConv (Algebra.linearMap R K ∘ₗ u))) = p.convPrecomp (toConv u) :=
  WithConv.ext <| TensorProduct.ext_threefold fun _ _ _ ↦ by simp

private lemma counitPostcomp_ofId (u : WithConv ((K ⊗[R] K) ⊗[R] K →ₗ[R] R)) :
    (Bialgebra.counitAlgHom R K).convPostcomp ((Algebra.ofId R K).convPostcomp u) = u :=
  WithConv.ext <| TensorProduct.ext_threefold fun _ _ _ ↦ by simp

private lemma convPrecomp_deformedMul_left_scalar (σ : TwoCocycle R K) (f : K ⊗[R] K →ₗ[R] R) :
    (Coalgebra.TensorProduct.map (deformedMulCoalgHom σ) (CoalgHom.id R K)).convPrecomp (toConv f) =
      (TwoCocycle.projL R K).convPrecomp (toConv σ.toLinearMap) *
        (TwoCocycle.projM R K).convPrecomp (toConv f) *
        (TwoCocycle.projL R K).convPrecomp (toConv σ.inv) := by
  have h := congrArg (Bialgebra.counitAlgHom R K).convPostcomp
    (convPrecomp_deformedMul_left σ (Algebra.linearMap R K ∘ₗ f))
  rwa [map_mul, map_mul, counitPostcomp_precomp_algebraMap, counitPostcomp_precomp_algebraMap,
    counitPostcomp_ofId, counitPostcomp_ofId] at h

private lemma convPrecomp_deformedMul_right_scalar (σ : TwoCocycle R K) (f : K ⊗[R] K →ₗ[R] R) :
    ((Coalgebra.TensorProduct.map (CoalgHom.id R K) (deformedMulCoalgHom σ)).comp
      (Coalgebra.TensorProduct.assoc R R K K K).toCoalgHom).convPrecomp (toConv f) =
      (TwoCocycle.projR R K).convPrecomp (toConv σ.toLinearMap) *
        (TwoCocycle.projN R K).convPrecomp (toConv f) *
        (TwoCocycle.projR R K).convPrecomp (toConv σ.inv) := by
  have h := congrArg (Bialgebra.counitAlgHom R K).convPostcomp
    (convPrecomp_deformedMul_right σ (Algebra.linearMap R K ∘ₗ f))
  rwa [map_mul, map_mul, counitPostcomp_precomp_algebraMap, counitPostcomp_precomp_algebraMap,
    counitPostcomp_ofId, counitPostcomp_ofId] at h

/-- Associativity of the deformed multiplication `deformedMulMap σ`. -/
theorem deformedMulMap_assoc (σ : TwoCocycle R K) (x y z : K) :
    deformedMulMap σ (deformedMulMap σ (x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      deformedMulMap σ (x ⊗ₜ[R] deformedMulMap σ (y ⊗ₜ[R] z)) := by
  let qL : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K :=
    Coalgebra.TensorProduct.map (deformedMulCoalgHom σ) (CoalgHom.id R K)
  let qR : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K :=
    (Coalgebra.TensorProduct.map (CoalgHom.id R K) (deformedMulCoalgHom σ)).comp
      (Coalgebra.TensorProduct.assoc R R K K K).toCoalgHom
  suffices h : qL.convPrecomp (toConv (deformedMulMap σ)) =
      qR.convPrecomp (toConv (deformedMulMap σ)) from
    congrArg (fun f : WithConv ((K ⊗[R] K) ⊗[R] K →ₗ[R] K) ↦ f ((x ⊗ₜ[R] y) ⊗ₜ[R] z)) h
  let ηK := (Algebra.ofId R K).convPostcomp (C := (K ⊗[R] K) ⊗[R] K)
  rw [conv_deformedMulMap, map_mul, map_mul, map_mul, map_mul,
    convPrecomp_deformedMul_left, convPrecomp_deformedMul_left, convPrecomp_deformedMul_left,
    convPrecomp_deformedMul_right, convPrecomp_deformedMul_right, convPrecomp_deformedMul_right]
  have hη_eq : ∀ (p : (K ⊗[R] K) ⊗[R] K →ₗc[R] K ⊗[R] K) (f : K ⊗[R] K →ₗ[R] R),
      p.convPrecomp (toConv (Algebra.linearMap R K ∘ₗ f)) = ηK (p.convPrecomp (toConv f)) :=
    fun _ _ ↦ WithConv.ext <| TensorProduct.ext_threefold fun _ _ _ ↦ rfl
  rw [hη_eq, hη_eq, hη_eq, hη_eq]
  have hM_eq : (TwoCocycle.projM R K).convPrecomp (toConv (LinearMap.mul' R K)) =
      (TwoCocycle.projN R K).convPrecomp (toConv (LinearMap.mul' R K)) :=
    WithConv.ext <| TensorProduct.ext_threefold fun a b c ↦ by
      simp [CoalgHom.convPrecomp_apply_ofConv, TwoCocycle.projM_tmul, TwoCocycle.projN_tmul,
        mul_assoc]
  have hLC : ηK ((TwoCocycle.projL R K).convPrecomp (toConv σ.inv)) *
      ηK ((TwoCocycle.projL R K).convPrecomp (toConv σ.toLinearMap)) = 1 := by
    rw [← map_mul, ← map_mul, σ.inv_convMul, map_one, map_one]
  have hRC : ηK ((TwoCocycle.projR R K).convPrecomp (toConv σ.inv)) *
      ηK ((TwoCocycle.projR R K).convPrecomp (toConv σ.toLinearMap)) = 1 := by
    rw [← map_mul, ← map_mul, σ.inv_convMul, map_one, map_one]
  have hcoc : ηK ((TwoCocycle.projL R K).convPrecomp (toConv σ.toLinearMap)) *
        ηK ((TwoCocycle.projM R K).convPrecomp (toConv σ.toLinearMap)) =
      ηK ((TwoCocycle.projR R K).convPrecomp (toConv σ.toLinearMap)) *
        ηK ((TwoCocycle.projN R K).convPrecomp (toConv σ.toLinearMap)) := by
    rw [← map_mul, ← map_mul, TwoCocycle.convPrecomp_cocycle σ]
  have hinv : ηK ((TwoCocycle.projM R K).convPrecomp (toConv σ.inv)) *
        ηK ((TwoCocycle.projL R K).convPrecomp (toConv σ.inv)) =
      ηK ((TwoCocycle.projN R K).convPrecomp (toConv σ.inv)) *
        ηK ((TwoCocycle.projR R K).convPrecomp (toConv σ.inv)) := by
    rw [← map_mul, ← map_mul, TwoCocycle.convPrecomp_inv_cocycle σ]
  set AL := ηK ((TwoCocycle.projL R K).convPrecomp (toConv σ.toLinearMap))
  set ALi := ηK ((TwoCocycle.projL R K).convPrecomp (toConv σ.inv))
  set BM := ηK ((TwoCocycle.projM R K).convPrecomp (toConv σ.toLinearMap))
  set BMi := ηK ((TwoCocycle.projM R K).convPrecomp (toConv σ.inv))
  set CR := ηK ((TwoCocycle.projR R K).convPrecomp (toConv σ.toLinearMap))
  set CRi := ηK ((TwoCocycle.projR R K).convPrecomp (toConv σ.inv))
  set DN := ηK ((TwoCocycle.projN R K).convPrecomp (toConv σ.toLinearMap))
  set DNi := ηK ((TwoCocycle.projN R K).convPrecomp (toConv σ.inv))
  set ML := (TwoCocycle.projM R K).convPrecomp (toConv (LinearMap.mul' R K))
  set MR := (TwoCocycle.projN R K).convPrecomp (toConv (LinearMap.mul' R K))
  calc (AL * BM * ALi) * (AL * ML * ALi) * (AL * BMi * ALi)
      = (AL * BM) * (ALi * AL) * ML * (ALi * AL) * (BMi * ALi) := by simp only [mul_assoc]
    _ = (AL * BM) * ML * (BMi * ALi) := by rw [hLC, mul_one, mul_one]
    _ = (CR * DN) * MR * (DNi * CRi) := by rw [hcoc, hM_eq, hinv]
    _ = (CR * DN) * (CRi * CR) * MR * (CRi * CR) * (DNi * CRi) := by rw [hRC, mul_one, mul_one]
    _ = (CR * DN * CRi) * (CR * MR * CRi) * (CR * DNi * CRi) := by simp only [mul_assoc]

/-- `Semiring` structure on `CocycleDeform σ` with unit `toDeform 1` and two-sided deformed
product $x \star_\sigma y = \sum \sigma(x_1, y_1)\, x_2 y_2\, \sigma^{-1}(x_3, y_3)$. -/
noncomputable instance instSemiring : Semiring (CocycleDeform σ) where
  __ := instAddCommMonoid
  one := toDeform 1
  mul a b := toDeform (deformedMulMap σ (a.ofDeform ⊗ₜ[R] b.ofDeform))
  mul_assoc a b c := ext (deformedMulMap_assoc σ a.ofDeform b.ofDeform c.ofDeform)
  one_mul a := ext (deformedMulMap_one_tmul σ a.ofDeform)
  mul_one a := ext (deformedMulMap_tmul_one σ a.ofDeform)
  zero_mul a := ext (by change deformedMulMap σ (0 ⊗ₜ[R] a.ofDeform) = 0; simp)
  mul_zero a := ext (by change deformedMulMap σ (a.ofDeform ⊗ₜ[R] 0) = 0; simp)
  left_distrib a b c := ext (by
    change deformedMulMap σ (a.ofDeform ⊗ₜ[R] (b.ofDeform + c.ofDeform)) = _
    rw [TensorProduct.tmul_add, map_add]; rfl)
  right_distrib a b c := ext (by
    change deformedMulMap σ ((a.ofDeform + b.ofDeform) ⊗ₜ[R] c.ofDeform) = _
    rw [TensorProduct.add_tmul, map_add]; rfl)

@[simp, grind =] theorem toDeform_one : toDeform (σ := σ) 1 = 1 := rfl

@[simp, grind =] theorem ofDeform_one : (1 : CocycleDeform σ).ofDeform = 1 := rfl

@[simp, grind =] theorem ofDeform_mul (a b : CocycleDeform σ) :
    (a * b).ofDeform = deformedMulMap σ (a.ofDeform ⊗ₜ[R] b.ofDeform) := rfl

/-- Pointwise Sweedler expansion of the product in `CocycleDeform σ`. -/
theorem ofDeform_mul_repr {ι₁ ι₂ κ₁ κ₂ : Type*} (a b : CocycleDeform σ)
    (rx : Coalgebra.Repr R a.ofDeform ι₁) (rx' : ∀ i, Coalgebra.Repr R (rx.right i) ι₂)
    (ry : Coalgebra.Repr R b.ofDeform κ₁) (ry' : ∀ j, Coalgebra.Repr R (ry.right j) κ₂) :
    (a * b).ofDeform =
      ∑ i ∈ rx.index, ∑ j ∈ ry.index, ∑ i' ∈ (rx' i).index, ∑ j' ∈ (ry' j).index,
        σ (rx.left i ⊗ₜ[R] ry.left j) •
          (((rx' i).left i' * (ry' j).left j') *
            algebraMap R K (σ.inv ((rx' i).right i' ⊗ₜ[R] (ry' j).right j'))) :=
  deformedMulMap_tmul_repr σ rx rx' ry ry'

/-- `Algebra R` structure on `CocycleDeform σ` compatible definitionally with `instModule`. -/
noncomputable instance instAlgebra : Algebra R (CocycleDeform σ) where
  smul r x := r • x
  algebraMap :=
    { toFun := fun r ↦ toDeform (algebraMap R K r)
      map_one' := ext (map_one (algebraMap R K))
      map_mul' := fun r s ↦ ext (by
        rw [ofDeform_toDeform, ofDeform_mul, ofDeform_toDeform, ofDeform_toDeform,
          Algebra.algebraMap_eq_smul_one r, ← TensorProduct.smul_tmul', map_smul,
          deformedMulMap_one_tmul, Algebra.smul_def, map_mul])
      map_zero' := ext (map_zero (algebraMap R K))
      map_add' := fun r s ↦ ext (map_add (algebraMap R K) r s) }
  commutes' r x := ext (by
    change deformedMulMap σ (algebraMap R K r ⊗ₜ[R] x.ofDeform) =
      deformedMulMap σ (x.ofDeform ⊗ₜ[R] algebraMap R K r)
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      map_smul, map_smul, deformedMulMap_one_tmul, deformedMulMap_tmul_one])
  smul_def' r x := ext (by
    change r • x.ofDeform = deformedMulMap σ (algebraMap R K r ⊗ₜ[R] x.ofDeform)
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
      deformedMulMap_one_tmul])

@[simp, grind =] theorem ofDeform_algebraMap (r : R) :
    (algebraMap R (CocycleDeform σ) r).ofDeform = algebraMap R K r := rfl

/-- `Bialgebra R` structure on `CocycleDeform σ`. -/
noncomputable instance instBialgebra : Bialgebra R (CocycleDeform σ) where
  __ := instCoalgebra
  counit_one := by exact Bialgebra.counit_one (R := R) (A := K)
  mul_compr₂_counit := LinearMap.ext₂ fun x y ↦ by
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      counit_eq, ofDeform_mul]
    have h := LinearMap.congr_fun (counit_deformedMulMap σ) (x.ofDeform ⊗ₜ[R] y.ofDeform)
    simpa only [LinearMap.comp_apply, TensorProduct.counit_tmul, smul_eq_mul, mul_comm] using h
  comul_one := by
    change TensorProduct.map (linearEquiv σ).symm.toLinearMap (linearEquiv σ).symm.toLinearMap
      (Coalgebra.comul (1 : K)) = 1
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul]; rfl
  mul_compr₂_comul := LinearMap.ext₂ fun x y ↦ by
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    have h' := congrArg
      (TensorProduct.map (linearEquiv σ).symm.toLinearMap (linearEquiv σ).symm.toLinearMap)
      (LinearMap.congr_fun (comul_deformedMulMap σ) (x.ofDeform ⊗ₜ[R] y.ofDeform))
    simp only [LinearMap.comp_apply] at h'
    change TensorProduct.map (linearEquiv σ).symm.toLinearMap (linearEquiv σ).symm.toLinearMap
        (Coalgebra.comul (deformedMulMap σ (x.ofDeform ⊗ₜ[R] y.ofDeform))) =
      Coalgebra.comul (R := R) x * Coalgebra.comul (R := R) y
    rw [h', ← ((ℛ R x.ofDeform).tmul (ℛ R y.ofDeform)).eq, map_sum, map_sum,
      ← (reprToDeform (σ := σ) (ℛ R x.ofDeform)).eq, ← (reprToDeform (σ := σ) (ℛ R y.ofDeform)).eq,
      Finset.sum_mul]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      reprToDeform, Finset.sum_product, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, linearEquiv_symm_apply]; rfl

end Carrier

section Ring

variable {R K : Type*} [CommRing R] [Ring K] [Bialgebra R K] {σ : TwoCocycle R K}

/-- `AddCommGroup` structure on `CocycleDeform σ` when `K` is a ring. -/
instance instAddCommGroup : AddCommGroup (CocycleDeform σ) where
  __ := instAddCommMonoid
  neg a := toDeform (-a.ofDeform); sub a b := toDeform (a.ofDeform - b.ofDeform)
  zsmul z a := toDeform (z • a.ofDeform)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.ofDeform b.ofDeform)
  zsmul_zero' a := ext (zero_zsmul a.ofDeform)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.ofDeform)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.ofDeform)
  neg_add_cancel a := ext (neg_add_cancel a.ofDeform)

/-- `Ring` structure on `CocycleDeform σ` when `K` is a ring. -/
noncomputable instance instRing : Ring (CocycleDeform σ) where
  __ := instSemiring
  __ := instAddCommGroup

@[simp, grind =] theorem ofDeform_neg (a : CocycleDeform σ) : (-a).ofDeform = -a.ofDeform := rfl

@[simp, grind =] theorem ofDeform_sub (a b : CocycleDeform σ) :
    (a - b).ofDeform = a.ofDeform - b.ofDeform := rfl

end Ring

end CocycleDeform

/-! #### Inverse $2$-cocycle on $K^\sigma$ and bialgebra involution -/

namespace TwoCocycle

section InvCocycle

variable {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]

/-- Transporting a $2$-cocycle's inverse $\sigma^{-1}$ across `CocycleDeform.coalgEquiv σ`
produces a normalized Hopf $2$-cocycle on $K^\sigma$ with convolution inverse $\sigma$. -/
noncomputable def invCocycle (σ : TwoCocycle R K) : TwoCocycle R (CocycleDeform σ) :=
  let e : CocycleDeform σ ⊗[R] CocycleDeform σ →ₗc[R] K ⊗[R] K :=
    Coalgebra.TensorProduct.map (CocycleDeform.coalgEquiv σ).toCoalgHom
      (CocycleDeform.coalgEquiv σ).toCoalgHom
  { toLinearMap := σ.inv ∘ₗ e.toLinearMap
    inv := σ.toLinearMap ∘ₗ e.toLinearMap
    convMul_inv := by
      change e.convPrecomp (toConv σ.inv) * e.convPrecomp (toConv σ.toLinearMap) = 1
      rw [← map_mul, σ.inv_convMul, map_one]
    inv_convMul := by
      change e.convPrecomp (toConv σ.toLinearMap) * e.convPrecomp (toConv σ.inv) = 1
      rw [← map_mul, σ.convMul_inv, map_one]
    cocycle := by
      apply WithConv.toConv_injective
      rw [← convPrecomp_twoCocycleLHS, ← convPrecomp_twoCocycleRHS]
      let e3s : (K ⊗[R] K) ⊗[R] K →ₗc[R]
          (CocycleDeform σ ⊗[R] CocycleDeform σ) ⊗[R] CocycleDeform σ :=
        Coalgebra.TensorProduct.map
          (Coalgebra.TensorProduct.map (CocycleDeform.coalgEquiv σ).symm.toCoalgHom
            (CocycleDeform.coalgEquiv σ).symm.toCoalgHom)
          (CocycleDeform.coalgEquiv σ).symm.toCoalgHom
      have he3s_left : e3s.toLinearMap ∘ₗ
          (Coalgebra.TensorProduct.map e (CocycleDeform.coalgEquiv σ).toCoalgHom).toLinearMap =
          LinearMap.id :=
        TensorProduct.ext_threefold fun _ _ _ ↦ rfl
      have he3s_surj : Function.Surjective e3s := fun t ↦
        ⟨Coalgebra.TensorProduct.map e (CocycleDeform.coalgEquiv σ).toCoalgHom t,
          LinearMap.congr_fun he3s_left t⟩
      apply e3s.convPrecomp_injective he3s_surj
      rw [map_mul, map_mul]
      have hL : e3s.convPrecomp
          ((projL R (CocycleDeform σ)).convPrecomp (toConv (σ.inv ∘ₗ e.toLinearMap))) =
          (projL R K).convPrecomp (toConv σ.inv) :=
        WithConv.ext <| TensorProduct.ext_threefold fun _ _ _ ↦ by
          simp [CoalgHom.convPrecomp_apply_ofConv, projL_tmul, e3s, e]
      have hR : e3s.convPrecomp
          ((projR R (CocycleDeform σ)).convPrecomp (toConv (σ.inv ∘ₗ e.toLinearMap))) =
          (projR R K).convPrecomp (toConv σ.inv) :=
        WithConv.ext <| TensorProduct.ext_threefold fun _ _ _ ↦ by
          simp [CoalgHom.convPrecomp_apply_ofConv, projR_tmul, e3s, e]
      have hM : e3s.convPrecomp
          ((projM R (CocycleDeform σ)).convPrecomp (toConv (σ.inv ∘ₗ e.toLinearMap))) =
          (projL R K).convPrecomp (toConv σ.toLinearMap) * (projM R K).convPrecomp (toConv σ.inv) *
            (projL R K).convPrecomp (toConv σ.inv) := by
        rw [← CocycleDeform.convPrecomp_deformedMul_left_scalar σ σ.inv]
        exact WithConv.ext <| TensorProduct.ext_threefold fun _ _ _ ↦ rfl
      have hN : e3s.convPrecomp
          ((projN R (CocycleDeform σ)).convPrecomp (toConv (σ.inv ∘ₗ e.toLinearMap))) =
          (projR R K).convPrecomp (toConv σ.toLinearMap) * (projN R K).convPrecomp (toConv σ.inv) *
            (projR R K).convPrecomp (toConv σ.inv) := by
        rw [← CocycleDeform.convPrecomp_deformedMul_right_scalar σ σ.inv]
        exact WithConv.ext <| TensorProduct.ext_threefold fun _ _ _ ↦ rfl
      rw [hL, hR, hM, hN]
      have hLC : (projL R K).convPrecomp (toConv σ.inv) *
          (projL R K).convPrecomp (toConv σ.toLinearMap) = 1 := by
        rw [← map_mul, σ.inv_convMul, map_one]
      have hRC : (projR R K).convPrecomp (toConv σ.inv) *
          (projR R K).convPrecomp (toConv σ.toLinearMap) = 1 := by
        rw [← map_mul, σ.inv_convMul, map_one]
      rw [← mul_assoc, ← mul_assoc, hLC, one_mul, convPrecomp_inv_cocycle σ, ← one_mul (_ * _),
        ← hRC, mul_assoc, mul_assoc]
    one_left x := σ.inv_one_left x.ofDeform
    one_right x := σ.inv_one_right x.ofDeform }

@[simp, grind =] theorem invCocycle_tmul (σ : TwoCocycle R K) (x y : CocycleDeform σ) :
    σ.invCocycle (x ⊗ₜ[R] y) = σ.inv (x.ofDeform ⊗ₜ[R] y.ofDeform) := rfl

@[simp, grind =] theorem invCocycle_inv_tmul (σ : TwoCocycle R K) (x y : CocycleDeform σ) :
    σ.invCocycle.inv (x ⊗ₜ[R] y) = σ (x.ofDeform ⊗ₜ[R] y.ofDeform) := rfl

end InvCocycle

end TwoCocycle

namespace CocycleDeform

section InvBialgEquiv

variable {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]

/-- Canonical bialgebra isomorphism `(CocycleDeform σ.invCocycle) ≃ₐc[R] K` witnessing that
deforming $K^\sigma$ by $\sigma^{-1}$ recovers the original $R$-bialgebra $K$. -/
noncomputable def invCocycleBialgEquiv (σ : TwoCocycle R K) :
    CocycleDeform σ.invCocycle ≃ₐc[R] K where
  __ := (coalgEquiv σ.invCocycle).trans (coalgEquiv σ)
  map_mul' a b := by
    change (a * b).ofDeform.ofDeform = a.ofDeform.ofDeform * b.ofDeform.ofDeform
    let e : CocycleDeform σ ⊗[R] CocycleDeform σ →ₗc[R] K ⊗[R] K :=
      Coalgebra.TensorProduct.map (coalgEquiv σ).toCoalgHom (coalgEquiv σ).toCoalgHom
    have hmul : (toConv (deformedMulMap σ.invCocycle) :
        WithConv (CocycleDeform σ ⊗[R] CocycleDeform σ →ₗ[R] CocycleDeform σ)) =
        toConv ((linearEquiv σ).symm.toLinearMap ∘ₗ LinearMap.mul' R K ∘ₗ e.toLinearMap) := by
      have hmid : (toConv (LinearMap.mul' R (CocycleDeform σ)) :
          WithConv (CocycleDeform σ ⊗[R] CocycleDeform σ →ₗ[R] CocycleDeform σ)) =
          toConv (Algebra.linearMap R (CocycleDeform σ) ∘ₗ σ.invCocycle.inv) *
            toConv ((linearEquiv σ).symm.toLinearMap ∘ₗ LinearMap.mul' R K ∘ₗ e.toLinearMap) *
            toConv (Algebra.linearMap R (CocycleDeform σ) ∘ₗ σ.invCocycle.toLinearMap) := by
        apply WithConv.ext; refine TensorProduct.ext' fun x y ↦ ?_
        have hstep := congrArg (toDeform (σ := σ)) (deformedMulMap_tmul_repr σ (ℛ R x.ofDeform)
          (fun i ↦ ℛ R ((ℛ R x.ofDeform).right i)) (ℛ R y.ofDeform)
          (fun j ↦ ℛ R ((ℛ R y.ofDeform).right j)))
        change toDeform (σ := σ) (deformedMulMap σ (x.ofDeform ⊗ₜ[R] y.ofDeform)) = _
        rw [hstep, mul_assoc, ((reprToDeform (σ := σ) (ℛ R x.ofDeform)).tmul
          (reprToDeform (σ := σ) (ℛ R y.ofDeform))).convMul_apply]
        simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
          reprToDeform, Finset.sum_product, toDeform_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [((reprToDeform (σ := σ) (ℛ R ((ℛ R x.ofDeform).right i))).tmul
          (reprToDeform (σ := σ) (ℛ R ((ℛ R y.ofDeform).right j)))).convMul_apply]
        simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
          Finset.sum_product, reprToDeform, LinearMap.comp_apply, Algebra.linearMap_apply,
          LinearEquiv.coe_toLinearMap, linearEquiv_symm_apply, Finset.mul_sum,
          TwoCocycle.invCocycle_inv_tmul, TwoCocycle.toLinearMap_apply, TwoCocycle.invCocycle_tmul]
        refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ext ?_
        rw [ofDeform_mul, ofDeform_mul, ofDeform_algebraMap, ofDeform_algebraMap,
          ofDeform_toDeform, ofDeform_toDeform,
          Algebra.algebraMap_eq_smul_one (σ.inv _), TensorProduct.tmul_smul, map_smul,
          deformedMulMap_tmul_one, Algebra.algebraMap_eq_smul_one (σ _), ← TensorProduct.smul_tmul',
          map_smul, deformedMulMap_one_tmul, mul_smul_comm, mul_one]; rfl
      rw [conv_deformedMulMap, hmid]
      have hL : (toConv (Algebra.linearMap R (CocycleDeform σ) ∘ₗ σ.invCocycle.toLinearMap) :
            WithConv (CocycleDeform σ ⊗[R] CocycleDeform σ →ₗ[R] CocycleDeform σ)) *
          toConv (Algebra.linearMap R (CocycleDeform σ) ∘ₗ σ.invCocycle.inv) = 1 := by
        change (Algebra.ofId R (CocycleDeform σ)).convPostcomp (toConv σ.invCocycle.toLinearMap) *
          (Algebra.ofId R (CocycleDeform σ)).convPostcomp (toConv σ.invCocycle.inv) = 1
        rw [← map_mul, σ.invCocycle.convMul_inv, map_one]
      set A := toConv (Algebra.linearMap R (CocycleDeform σ) ∘ₗ σ.invCocycle.toLinearMap)
      set B := toConv (Algebra.linearMap R (CocycleDeform σ) ∘ₗ σ.invCocycle.inv)
      set M := toConv ((linearEquiv σ).symm.toLinearMap ∘ₗ LinearMap.mul' R K ∘ₗ e.toLinearMap)
      calc _ = (A * B) * M * (A * B) := by simp only [mul_assoc]
        _ = M := by rw [hL, one_mul, mul_one]
    exact congrArg (fun f : WithConv (CocycleDeform σ ⊗[R] CocycleDeform σ →ₗ[R]
      CocycleDeform σ) ↦ (f (a.ofDeform ⊗ₜ[R] b.ofDeform)).ofDeform) hmul

@[simp, grind =] theorem invCocycleBialgEquiv_apply (σ : TwoCocycle R K)
    (x : CocycleDeform σ.invCocycle) : invCocycleBialgEquiv σ x = x.ofDeform.ofDeform := rfl

@[simp, grind =] theorem invCocycleBialgEquiv_symm_apply (σ : TwoCocycle R K) (x : K) :
    (invCocycleBialgEquiv σ).symm x = toDeform (toDeform x) := rfl

end InvBialgEquiv

end CocycleDeform

end HopfAlgebra
