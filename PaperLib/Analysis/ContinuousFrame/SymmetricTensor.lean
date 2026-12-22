module

public import PaperLib.LinearAlgebra.SymmetricPower.Polarization
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# Hilbert Tensor Powers and Symmetric Tensor Subspaces for Continuous Frames

This module constructs the canonical `InnerProductSpace 𝕜` infrastructure on finite-fold tensor
powers and permutation-invariant symmetric tensors over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`),
establishes exact dimension formulas, and proves measurability and Bessel integrability lifting for
pure symmetric tensor powers:

1. **Iterated Hilbert tensor powers (`TensorPower.IteratedHilbertTensor`)**: recursive binary
   Hilbert tensor products (`0 ↦ EuclideanSpace 𝕜 PUnit` and
   `m + 1 ↦ H ⊗[𝕜] IteratedHilbertTensor 𝕜 m H`) carrying diamond-free `NormedAddCommGroup`,
   `InnerProductSpace 𝕜`, and (when `[FiniteDimensional 𝕜 H]`) `FiniteDimensional 𝕜` and
   `CompleteSpace` instances, together with the canonical linear equivalence
   `TensorPower.iteratedHilbertTensorEquivPiTensor : IteratedHilbertTensor 𝕜 m H ≃ₗ[𝕜] ⨂[𝕜]^m H`.
2. **Wrapped Hilbert tensor powers and symmetric Hilbert subspace**: transfers the inner product
   and norm cleanly onto the wrapper `TensorPower.HilbertTensorPower 𝕜 H m` of `⨂[𝕜]^m H` (leaving
   `PiTensorProduct` free of orphan instances), defines the permutation-invariant submodule
   `TensorPower.symmetricHilbertSubmodule 𝕜 H m` and subtype
   `TensorPower.SymmetricHilbertTensor 𝕜 H m`, and provides canonical `𝕜`-linear equivalences to
   `TensorPower.symmetricTensors 𝕜 H m` and `Sym[𝕜]^m H`.
3. **Exact dimension formulas**: proves
   `Module.finrank K (TensorPower.symmetricTensors K V m) = (Module.finrank K V + m - 1).choose m`
   in characteristic zero and
   `Module.finrank 𝕜 (TensorPower.SymmetricHilbertTensor 𝕜 H m) =
   (Module.finrank 𝕜 H + m - 1).choose m` (building on `TauCeti`'s
   `SymmetricPower.finrank_eq` / `SymmetricPower.finrank_eq_choose`).
4. **Pure symmetric power map, spanning, measurability, and Bessel lifting**: defines
   `TensorPower.pureSymHilbertTensor 𝕜 m v`, proves inner product (`⟪u, v⟫_𝕜 ^ m`), norm
   (`‖v‖ ^ m`), homogeneity (`c ^ m • ...`), and pure-power spanning, lifts weak measurability of
   `α ↦ ⟪τ α, h⟫_𝕜` to every `W : SymmetricHilbertTensor 𝕜 H m`, and proves Bessel integrability
   and the Cauchy--Schwarz integral bound for `∫ α, ‖⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜‖ ^ 2 ∂μ`.
5. **Concrete witnesses**: verifies the dimension `3` and explicit inner products on
   `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)` at degree `m = 2`, together with
   zero-dimensional edge cases.

## Main declarations

- `TensorPower.IteratedHilbertTensor`, `TensorPower.iteratedHilbertTensorEquivPiTensor`
- `TensorPower.HilbertTensorPower`, `TensorPower.symmetricHilbertSubmodule`,
  `TensorPower.SymmetricHilbertTensor`, `TensorPower.symmetricHilbertTensorEquivSymmetricTensors`,
  `TensorPower.symmetricHilbertTensorEquivSymmetricPower`
- `TensorPower.finrank_symmetricTensors`, `TensorPower.finrank_symmetricHilbertTensor`
- `TensorPower.pureSymHilbertTensor`, `TensorPower.inner_pureSymHilbertTensor`,
  `TensorPower.norm_pureSymHilbertTensor`, `TensorPower.norm_inner_pureSymHilbertTensor`,
  `TensorPower.pureSymHilbertTensor_smul`, `TensorPower.span_range_pureSymHilbertTensor_eq_top`
- `TensorPower.measurable_inner_pureSymHilbertTensor_right`,
  `TensorPower.measurable_inner_pureSymHilbertTensor_left`,
  `TensorPower.integrable_norm_inner_pureSymHilbertTensor_sq`,
  `TensorPower.integral_norm_inner_pureSymHilbertTensor_sq_le`

## References

* K. Mahesh Krishna, *Continuous Welch bounds with Applications*, arXiv:2109.09296 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace TensorProduct

universe v

namespace TensorPower

/-! ### 1. Iterated Hilbert Tensor Powers -/

section IteratedHilbertTensor

/-- Recursive bundle packaging the underlying type, `NormedAddCommGroup`, and
`InnerProductSpace 𝕜` instances of the `m`-fold iterated Hilbert tensor power of `H`. -/
def iteratedHilbertTensorBundle (𝕜 : Type) [RCLike 𝕜] (H : Type v)
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] :
    ℕ → Σ (E : Type v), Σ' (_ : NormedAddCommGroup E), InnerProductSpace 𝕜 E
  | 0 => ⟨EuclideanSpace 𝕜 PUnit.{v + 1}, inferInstance, inferInstance⟩
  | m + 1 =>
    let ⟨E, hN, hI⟩ := iteratedHilbertTensorBundle 𝕜 H m
    let _ := hN
    let _ := hI
    ⟨H ⊗[𝕜] E, inferInstance, inferInstance⟩

/-- The `m`-fold iterated Hilbert tensor power of an inner product space `H` over `𝕜`, defined
recursively by `EuclideanSpace 𝕜 PUnit` at degree `0` and `H ⊗[𝕜] IteratedHilbertTensor 𝕜 m H` at
degree `m + 1`. -/
def IteratedHilbertTensor (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (H : Type v)
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : Type v :=
  (iteratedHilbertTensorBundle 𝕜 H m).1

namespace IteratedHilbertTensor

variable {𝕜 : Type} [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Canonical `NormedAddCommGroup` instance on `IteratedHilbertTensor 𝕜 m H`. -/
instance instNormedAddCommGroup (m : ℕ) : NormedAddCommGroup (IteratedHilbertTensor 𝕜 m H) :=
  (iteratedHilbertTensorBundle 𝕜 H m).2.1

/-- Canonical `InnerProductSpace 𝕜` instance on `IteratedHilbertTensor 𝕜 m H`. -/
instance instInnerProductSpace (m : ℕ) : InnerProductSpace 𝕜 (IteratedHilbertTensor 𝕜 m H) :=
  (iteratedHilbertTensorBundle 𝕜 H m).2.2

/-- Canonical linear isometric equivalence identifying `IteratedHilbertTensor 𝕜 0 H` with `𝕜`. -/
def zeroEquiv : IteratedHilbertTensor 𝕜 0 H ≃ₗᵢ[𝕜] 𝕜 where
  toFun x := (x : EuclideanSpace 𝕜 PUnit.{v + 1}).ofLp PUnit.unit
  invFun c := (WithLp.toLp 2 (fun _ : PUnit.{v + 1} ↦ c) : EuclideanSpace 𝕜 PUnit.{v + 1})
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    let w : EuclideanSpace 𝕜 PUnit.{v + 1} := x
    change (WithLp.toLp 2 (fun _ : PUnit.{v + 1} ↦ w.ofLp PUnit.unit) :
      EuclideanSpace 𝕜 PUnit.{v + 1}) = w
    ext ⟨⟩
    rfl
  right_inv _ := rfl
  norm_map' x := by
    let w : EuclideanSpace 𝕜 PUnit.{v + 1} := x
    change ‖w.ofLp PUnit.unit‖ = ‖w‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp

/-- Evaluating `IteratedHilbertTensor.zeroEquiv.symm` on `c : 𝕜` produces the constant vector
with value `c`. -/
@[simp]
theorem zeroEquiv_symm_apply (c : 𝕜) :
    (zeroEquiv (𝕜 := 𝕜) (H := H)).symm c =
      (WithLp.toLp 2 (fun _ : PUnit.{v + 1} ↦ c) : EuclideanSpace 𝕜 PUnit.{v + 1}) := rfl

/-- Canonical linear isometric equivalence identifying `H ⊗[𝕜] IteratedHilbertTensor 𝕜 m H` with
`IteratedHilbertTensor 𝕜 (m + 1) H`. -/
def succEquiv (m : ℕ) :
    H ⊗[𝕜] IteratedHilbertTensor 𝕜 m H ≃ₗᵢ[𝕜] IteratedHilbertTensor 𝕜 (m + 1) H where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

/-- Applying `IteratedHilbertTensor.succEquiv m` is the identity on underlying tensor elements. -/
@[simp]
theorem succEquiv_apply (m : ℕ) (x : H ⊗[𝕜] IteratedHilbertTensor 𝕜 m H) :
    (succEquiv m x : IteratedHilbertTensor 𝕜 (m + 1) H) = x := rfl

/-- Applying `(IteratedHilbertTensor.succEquiv m).symm` is the identity on underlying tensor
elements. -/
@[simp]
theorem succEquiv_symm_apply (m : ℕ) (x : IteratedHilbertTensor 𝕜 (m + 1) H) :
    ((succEquiv m).symm x : H ⊗[𝕜] IteratedHilbertTensor 𝕜 m H) = x := rfl

/-- Finite dimensionality of `IteratedHilbertTensor 𝕜 m H` when `H` is finite-dimensional over `𝕜`.
-/
instance instFiniteDimensional [FiniteDimensional 𝕜 H] :
    ∀ m : ℕ, FiniteDimensional 𝕜 (IteratedHilbertTensor 𝕜 m H)
  | 0 => zeroEquiv.toLinearEquiv.symm.finiteDimensional
  | m + 1 =>
    have : FiniteDimensional 𝕜 (IteratedHilbertTensor 𝕜 m H) := instFiniteDimensional m
    (succEquiv m).toLinearEquiv.finiteDimensional

/-- Completeness of `IteratedHilbertTensor 𝕜 m H` when `H` is finite-dimensional over `𝕜`. -/
instance instCompleteSpace [FiniteDimensional 𝕜 H] (m : ℕ) :
    CompleteSpace (IteratedHilbertTensor 𝕜 m H) :=
  FiniteDimensional.completeSpace 𝕜 _

/-- Pure `m`-fold iterated tensor constructed from `f : Fin m → H`. -/
def pureTensor : ∀ m : ℕ, (Fin m → H) → IteratedHilbertTensor 𝕜 m H
  | 0, _ => zeroEquiv.symm 1
  | m + 1, f => succEquiv m (f 0 ⊗ₜ[𝕜] pureTensor m (Fin.tail f))

/-- At degree `0`, `IteratedHilbertTensor.pureTensor` equals `zeroEquiv.symm 1`. -/
@[simp]
theorem pureTensor_zero (f : Fin 0 → H) :
    pureTensor (𝕜 := 𝕜) 0 f = zeroEquiv.symm 1 := rfl

/-- At degree `m + 1`, `IteratedHilbertTensor.pureTensor` prepends `f 0` to the pure tensor of
`Fin.tail f`. -/
@[simp]
theorem pureTensor_succ (m : ℕ) (f : Fin (m + 1) → H) :
    pureTensor (𝕜 := 𝕜) (m + 1) f =
      succEquiv m (f 0 ⊗ₜ[𝕜] pureTensor m (Fin.tail f)) := rfl

/-- The inner product of two pure iterated tensors equals the product of the slotwise inner
products. -/
@[simp]
theorem inner_pureTensor :
    ∀ (m : ℕ) (f g : Fin m → H),
      ⟪pureTensor (𝕜 := 𝕜) m f, pureTensor (𝕜 := 𝕜) m g⟫_𝕜 = ∏ i : Fin m, ⟪f i, g i⟫_𝕜
  | 0, _, _ => by
    rw [pureTensor_zero, pureTensor_zero, LinearIsometryEquiv.inner_map_map]
    simp
  | m + 1, f, g => by
    rw [pureTensor_succ, pureTensor_succ, LinearIsometryEquiv.inner_map_map,
      TensorProduct.inner_tmul, inner_pureTensor m (Fin.tail f) (Fin.tail g), Fin.prod_univ_succ]
    rfl

/-- The norm of a pure iterated tensor equals the product of the slotwise norms. -/
@[simp]
theorem norm_pureTensor :
    ∀ (m : ℕ) (f : Fin m → H),
      ‖pureTensor (𝕜 := 𝕜) m f‖ = ∏ i : Fin m, ‖f i‖
  | 0, _ => by
    rw [pureTensor_zero, LinearIsometryEquiv.norm_map]
    simp
  | m + 1, f => by
    rw [pureTensor_succ, LinearIsometryEquiv.norm_map, TensorProduct.norm_tmul,
      norm_pureTensor m (Fin.tail f), Fin.prod_univ_succ]
    rfl

end IteratedHilbertTensor

variable (𝕜 : Type) [RCLike 𝕜] (H : Type v) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Canonical `𝕜`-linear equivalence identifying the `m`-fold iterated Hilbert tensor power
`IteratedHilbertTensor 𝕜 m H` with Mathlib's `m`-fold tensor power `⨂[𝕜]^m H`. -/
def iteratedHilbertTensorEquivPiTensor :
    ∀ m : ℕ, IteratedHilbertTensor 𝕜 m H ≃ₗ[𝕜] ⨂[𝕜]^m H
  | 0 =>
    (IteratedHilbertTensor.zeroEquiv (𝕜 := 𝕜) (H := H)).toLinearEquiv.trans
      (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
  | m + 1 =>
    (IteratedHilbertTensor.succEquiv m).symm.toLinearEquiv.trans
      ((TensorProduct.congr (LinearEquiv.refl 𝕜 H) (iteratedHilbertTensorEquivPiTensor m)).trans
        (PiTensorProduct.finConsEquiv 𝕜 (fun _ : Fin (m + 1) ↦ H)))

/-- Base-case formula for `iteratedHilbertTensorEquivPiTensor` at `m = 0`. -/
theorem iteratedHilbertTensorEquivPiTensor_zero :
    iteratedHilbertTensorEquivPiTensor 𝕜 H 0 =
      (IteratedHilbertTensor.zeroEquiv (𝕜 := 𝕜) (H := H)).toLinearEquiv.trans
        (PiTensorProduct.isEmptyEquiv (Fin 0)).symm :=
  rfl

/-- Inductive step formula for `iteratedHilbertTensorEquivPiTensor` at `m + 1`. -/
theorem iteratedHilbertTensorEquivPiTensor_succ (m : ℕ) :
    iteratedHilbertTensorEquivPiTensor 𝕜 H (m + 1) =
      (IteratedHilbertTensor.succEquiv m).symm.toLinearEquiv.trans
        ((TensorProduct.congr (LinearEquiv.refl 𝕜 H)
          (iteratedHilbertTensorEquivPiTensor 𝕜 H m)).trans
          (PiTensorProduct.finConsEquiv 𝕜 (fun _ : Fin (m + 1) ↦ H))) :=
  rfl

variable {𝕜 H}

/-- `iteratedHilbertTensorEquivPiTensor` carries `IteratedHilbertTensor.pureTensor` to the
corresponding pure tensor in `⨂[𝕜]^m H`. -/
@[simp]
theorem iteratedHilbertTensorEquivPiTensor_pureTensor :
    ∀ (m : ℕ) (f : Fin m → H),
      iteratedHilbertTensorEquivPiTensor 𝕜 H m (IteratedHilbertTensor.pureTensor m f) =
        ⨂ₜ[𝕜] i, f i
  | 0, f => by
    rw [iteratedHilbertTensorEquivPiTensor_zero, IteratedHilbertTensor.pureTensor_zero]
    simp only [LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.apply_symm_apply, PiTensorProduct.isEmptyEquiv_symm_apply, one_smul]
    exact congrArg (PiTensorProduct.tprod 𝕜) (Subsingleton.elim isEmptyElim f)
  | m + 1, f => by
    rw [iteratedHilbertTensorEquivPiTensor_succ, IteratedHilbertTensor.pureTensor_succ]
    simp only [LinearEquiv.trans_apply, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      iteratedHilbertTensorEquivPiTensor_pureTensor m (Fin.tail f),
      PiTensorProduct.finConsEquiv_tmul]
    exact congrArg (PiTensorProduct.tprod 𝕜) (Fin.cons_self_tail f)

/-- `(iteratedHilbertTensorEquivPiTensor 𝕜 H m).symm` sends each pure tensor `⨂ₜ[𝕜] i, f i` to
`IteratedHilbertTensor.pureTensor m f`. -/
@[simp]
theorem iteratedHilbertTensorEquivPiTensor_symm_tprod (m : ℕ) (f : Fin m → H) :
    (iteratedHilbertTensorEquivPiTensor 𝕜 H m).symm (⨂ₜ[𝕜] i, f i) =
      IteratedHilbertTensor.pureTensor m f := by
  apply (iteratedHilbertTensorEquivPiTensor 𝕜 H m).injective
  simp

end IteratedHilbertTensor

/-! ### 2. Wrapped Hilbert Tensor Power `HilbertTensorPower` -/

/-- Wrapper around `⨂[𝕜]^m H` equipped with the canonical `NormedAddCommGroup` and
`InnerProductSpace 𝕜` structures transported from `IteratedHilbertTensor 𝕜 m H`, keeping
`PiTensorProduct` free of orphan or diamond instances. -/
@[ext]
structure HilbertTensorPower (𝕜 : Type) (H : Type v) (m : ℕ)
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] where
  /-- Construct an element of `HilbertTensorPower 𝕜 H m` from `⨂[𝕜]^m H`. -/
  ofTensor ::
  /-- Underlying algebraic tensor in `⨂[𝕜]^m H`. -/
  toTensor : ⨂[𝕜]^m H

namespace HilbertTensorPower

variable {𝕜 : Type} [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {m : ℕ}

/-- Unwrapping then rewrapping an element of `HilbertTensorPower 𝕜 H m` is the identity. -/
@[simp]
theorem ofTensor_toTensor (x : HilbertTensorPower 𝕜 H m) : ofTensor x.toTensor = x := rfl

/-- Rewrapping then unwrapping an element of `⨂[𝕜]^m H` is the identity. -/
@[simp]
theorem toTensor_ofTensor (t : ⨂[𝕜]^m H) :
    (ofTensor (𝕜 := 𝕜) (H := H) (m := m) t).toTensor = t := rfl

variable (𝕜 H m) in
/-- Underlying type equivalence `HilbertTensorPower 𝕜 H m ≃ ⨂[𝕜]^m H`. -/
def equiv : HilbertTensorPower 𝕜 H m ≃ ⨂[𝕜]^m H where
  toFun := toTensor
  invFun := ofTensor
  left_inv := ofTensor_toTensor
  right_inv := toTensor_ofTensor

/-- Canonical `AddCommGroup` instance on `HilbertTensorPower 𝕜 H m` transported from `⨂[𝕜]^m H`.
-/
instance instAddCommGroup : AddCommGroup (HilbertTensorPower 𝕜 H m) :=
  fast_instance% (equiv 𝕜 H m).addCommGroup

/-- Canonical scalar multiplication on `HilbertTensorPower 𝕜 H m` transported from `⨂[𝕜]^m H`. -/
instance instSMul : SMul 𝕜 (HilbertTensorPower 𝕜 H m) :=
  (equiv 𝕜 H m).smul 𝕜

variable (𝕜 H m) in
/-- Underlying additive group isomorphism `HilbertTensorPower 𝕜 H m ≃+ ⨂[𝕜]^m H`. -/
def addEquiv : HilbertTensorPower 𝕜 H m ≃+ ⨂[𝕜]^m H where
  toFun := toTensor
  invFun := ofTensor
  map_add' _ _ := rfl
  left_inv := ofTensor_toTensor
  right_inv := toTensor_ofTensor

/-- Canonical `Module 𝕜` instance on `HilbertTensorPower 𝕜 H m` transported from `⨂[𝕜]^m H`. -/
instance instModule : Module 𝕜 (HilbertTensorPower 𝕜 H m) :=
  fast_instance% (addEquiv 𝕜 H m).module 𝕜

@[simp] theorem toTensor_zero : (0 : HilbertTensorPower 𝕜 H m).toTensor = 0 := rfl

@[simp] theorem toTensor_add (x y : HilbertTensorPower 𝕜 H m) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp] theorem toTensor_neg (x : HilbertTensorPower 𝕜 H m) : (-x).toTensor = -x.toTensor := rfl

@[simp] theorem toTensor_sub (x y : HilbertTensorPower 𝕜 H m) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

@[simp] theorem toTensor_smul (c : 𝕜) (x : HilbertTensorPower 𝕜 H m) :
    (c • x).toTensor = c • x.toTensor := rfl

@[simp] theorem ofTensor_zero :
    ofTensor (𝕜 := 𝕜) (H := H) (m := m) (0 : ⨂[𝕜]^m H) = 0 := rfl

@[simp] theorem ofTensor_add (x y : ⨂[𝕜]^m H) :
    ofTensor (𝕜 := 𝕜) (H := H) (m := m) (x + y) = ofTensor x + ofTensor y := rfl

@[simp] theorem ofTensor_neg (x : ⨂[𝕜]^m H) :
    ofTensor (𝕜 := 𝕜) (H := H) (m := m) (-x) = -ofTensor x := rfl

@[simp] theorem ofTensor_sub (x y : ⨂[𝕜]^m H) :
    ofTensor (𝕜 := 𝕜) (H := H) (m := m) (x - y) = ofTensor x - ofTensor y := rfl

@[simp] theorem ofTensor_smul (c : 𝕜) (x : ⨂[𝕜]^m H) :
    ofTensor (𝕜 := 𝕜) (H := H) (m := m) (c • x) = c • ofTensor x := rfl

variable (𝕜 H m) in
/-- Canonical `𝕜`-linear equivalence identifying `HilbertTensorPower 𝕜 H m` with `⨂[𝕜]^m H`. -/
def linearEquiv : HilbertTensorPower 𝕜 H m ≃ₗ[𝕜] ⨂[𝕜]^m H where
  __ := addEquiv 𝕜 H m
  map_smul' _ _ := rfl

/-- Applying `HilbertTensorPower.linearEquiv 𝕜 H m` returns `.toTensor`. -/
@[simp]
theorem linearEquiv_apply (x : HilbertTensorPower 𝕜 H m) :
    linearEquiv 𝕜 H m x = x.toTensor := rfl

/-- Applying `(HilbertTensorPower.linearEquiv 𝕜 H m).symm` wraps via `ofTensor`. -/
@[simp]
theorem linearEquiv_symm_apply (t : ⨂[𝕜]^m H) :
    (linearEquiv 𝕜 H m).symm t = ofTensor t := rfl

variable (𝕜 H m) in
/-- Canonical `𝕜`-linear equivalence identifying `HilbertTensorPower 𝕜 H m` with
`IteratedHilbertTensor 𝕜 m H`. -/
def toIteratedLinear : HilbertTensorPower 𝕜 H m ≃ₗ[𝕜] IteratedHilbertTensor 𝕜 m H :=
  (linearEquiv 𝕜 H m).trans (iteratedHilbertTensorEquivPiTensor 𝕜 H m).symm

/-- Definitional formula for `HilbertTensorPower.toIteratedLinear`. -/
theorem toIteratedLinear_def :
    toIteratedLinear 𝕜 H m =
      (linearEquiv 𝕜 H m).trans (iteratedHilbertTensorEquivPiTensor 𝕜 H m).symm := rfl

/-- Canonical `NormedAddCommGroup` structure on `HilbertTensorPower 𝕜 H m` induced from
`IteratedHilbertTensor 𝕜 m H`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (HilbertTensorPower 𝕜 H m) :=
  fast_instance% NormedAddCommGroup.induced (HilbertTensorPower 𝕜 H m)
    (IteratedHilbertTensor 𝕜 m H)
    (toIteratedLinear 𝕜 H m).toLinearMap
    (toIteratedLinear 𝕜 H m).injective

/-- Canonical `InnerProductSpace 𝕜` structure on `HilbertTensorPower 𝕜 H m` induced from
`IteratedHilbertTensor 𝕜 m H`. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (HilbertTensorPower 𝕜 H m) :=
  fast_instance% InnerProductSpace.induced (𝕜 := 𝕜) (toIteratedLinear 𝕜 H m).toLinearMap

/-- Finite dimensionality of `HilbertTensorPower 𝕜 H m` when `H` is finite-dimensional over `𝕜`. -/
instance instFiniteDimensional [FiniteDimensional 𝕜 H] :
    FiniteDimensional 𝕜 (HilbertTensorPower 𝕜 H m) :=
  (toIteratedLinear 𝕜 H m).symm.finiteDimensional

/-- Completeness of `HilbertTensorPower 𝕜 H m` when `H` is finite-dimensional over `𝕜`. -/
instance instCompleteSpace [FiniteDimensional 𝕜 H] :
    CompleteSpace (HilbertTensorPower 𝕜 H m) :=
  FiniteDimensional.completeSpace 𝕜 _

variable (𝕜 H m) in
/-- Canonical linear isometric equivalence `HilbertTensorPower 𝕜 H m ≃ₗᵢ[𝕜]
IteratedHilbertTensor 𝕜 m H`. -/
def toIteratedIsometry : HilbertTensorPower 𝕜 H m ≃ₗᵢ[𝕜] IteratedHilbertTensor 𝕜 m H where
  __ := toIteratedLinear 𝕜 H m
  norm_map' _ := rfl

/-- Applying `HilbertTensorPower.toIteratedIsometry` agrees with `toIteratedLinear`. -/
@[simp]
theorem toIteratedIsometry_apply (x : HilbertTensorPower 𝕜 H m) :
    toIteratedIsometry 𝕜 H m x = toIteratedLinear 𝕜 H m x := rfl

variable (𝕜) in
/-- Pure `m`-fold elementary tensor `⨂ₜ[𝕜] i, f i` viewed in `HilbertTensorPower 𝕜 H m`. -/
def tprod (f : Fin m → H) : HilbertTensorPower 𝕜 H m :=
  ofTensor (⨂ₜ[𝕜] i, f i)

/-- Unfolding formula for `HilbertTensorPower.tprod`. -/
theorem tprod_def (f : Fin m → H) : tprod 𝕜 f = ofTensor (⨂ₜ[𝕜] i, f i) := rfl

@[simp]
theorem toTensor_tprod (f : Fin m → H) : (tprod 𝕜 f).toTensor = ⨂ₜ[𝕜] i, f i := rfl

@[simp]
theorem toIteratedLinear_tprod (f : Fin m → H) :
    toIteratedLinear 𝕜 H m (tprod 𝕜 f) = IteratedHilbertTensor.pureTensor m f := by
  simp [toIteratedLinear_def]

/-- Inner product of two pure tensors in `HilbertTensorPower 𝕜 H m`. -/
@[simp]
theorem inner_tprod (f g : Fin m → H) :
    ⟪tprod 𝕜 f, tprod 𝕜 g⟫_𝕜 = ∏ i : Fin m, ⟪f i, g i⟫_𝕜 := by
  change ⟪toIteratedLinear 𝕜 H m (tprod 𝕜 f), toIteratedLinear 𝕜 H m (tprod 𝕜 g)⟫_𝕜 = _
  simp

/-- Norm of a pure tensor in `HilbertTensorPower 𝕜 H m`. -/
@[simp]
theorem norm_tprod (f : Fin m → H) :
    ‖tprod 𝕜 f‖ = ∏ i : Fin m, ‖f i‖ := by
  change ‖toIteratedLinear 𝕜 H m (tprod 𝕜 f)‖ = _
  simp

end HilbertTensorPower

/-! ### 3. Permutation-Invariant Symmetric Hilbert Tensor Subspace -/

variable (𝕜 : Type) (H : Type v) (m : ℕ)
  [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The submodule of `HilbertTensorPower 𝕜 H m` corresponding to
`TensorPower.symmetricTensors 𝕜 H m` under `HilbertTensorPower.linearEquiv`. -/
def symmetricHilbertSubmodule : Submodule 𝕜 (HilbertTensorPower 𝕜 H m) :=
  (TensorPower.symmetricTensors 𝕜 H m).comap (HilbertTensorPower.linearEquiv 𝕜 H m).toLinearMap

/-- Definitional formula for `TensorPower.symmetricHilbertSubmodule`. -/
theorem symmetricHilbertSubmodule_def :
    symmetricHilbertSubmodule 𝕜 H m =
      (TensorPower.symmetricTensors 𝕜 H m).comap
        (HilbertTensorPower.linearEquiv 𝕜 H m).toLinearMap :=
  rfl

variable {𝕜 H m} in
/-- Membership characterization of `TensorPower.symmetricHilbertSubmodule`. -/
@[simp]
theorem mem_symmetricHilbertSubmodule {x : HilbertTensorPower 𝕜 H m} :
    x ∈ symmetricHilbertSubmodule 𝕜 H m ↔ x.toTensor ∈ TensorPower.symmetricTensors 𝕜 H m :=
  Iff.rfl

/-- The symmetric `m`-fold Hilbert tensor space over `H`, realized as the inner product submodule
`TensorPower.symmetricHilbertSubmodule 𝕜 H m` of `HilbertTensorPower 𝕜 H m`. -/
def SymmetricHilbertTensor : Type v :=
  symmetricHilbertSubmodule 𝕜 H m

namespace SymmetricHilbertTensor

/-- Canonical `NormedAddCommGroup` structure on `SymmetricHilbertTensor 𝕜 H m`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SymmetricHilbertTensor 𝕜 H m) :=
  inferInstanceAs (NormedAddCommGroup (symmetricHilbertSubmodule 𝕜 H m))

/-- Canonical `InnerProductSpace 𝕜` structure on `SymmetricHilbertTensor 𝕜 H m`. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (SymmetricHilbertTensor 𝕜 H m) :=
  inferInstanceAs (InnerProductSpace 𝕜 (symmetricHilbertSubmodule 𝕜 H m))

/-- Finite dimensionality of `SymmetricHilbertTensor 𝕜 H m` when `H` is finite-dimensional over
`𝕜`. -/
instance instFiniteDimensional [FiniteDimensional 𝕜 H] :
    FiniteDimensional 𝕜 (SymmetricHilbertTensor 𝕜 H m) :=
  inferInstanceAs (FiniteDimensional 𝕜 (symmetricHilbertSubmodule 𝕜 H m))

/-- Completeness of `SymmetricHilbertTensor 𝕜 H m` when `H` is finite-dimensional over `𝕜`. -/
instance instCompleteSpace [FiniteDimensional 𝕜 H] :
    CompleteSpace (SymmetricHilbertTensor 𝕜 H m) :=
  inferInstanceAs (CompleteSpace (symmetricHilbertSubmodule 𝕜 H m))

/-- Canonical linear isometric inclusion of `SymmetricHilbertTensor 𝕜 H m` into
`HilbertTensorPower 𝕜 H m`. -/
def toHilbertTensorPower : SymmetricHilbertTensor 𝕜 H m →ₗᵢ[𝕜] HilbertTensorPower 𝕜 H m :=
  (symmetricHilbertSubmodule 𝕜 H m).subtypeₗᵢ

/-- Two elements of `SymmetricHilbertTensor 𝕜 H m` are equal if their images under
`toHilbertTensorPower` coincide. -/
@[ext]
theorem ext {x y : SymmetricHilbertTensor 𝕜 H m}
    (h : toHilbertTensorPower 𝕜 H m x = toHilbertTensorPower 𝕜 H m y) : x = y :=
  Subtype.ext h

/-- `toHilbertTensorPower` preserves inner products. -/
theorem inner_toHilbertTensorPower (x y : SymmetricHilbertTensor 𝕜 H m) :
    ⟪toHilbertTensorPower 𝕜 H m x, toHilbertTensorPower 𝕜 H m y⟫_𝕜 = ⟪x, y⟫_𝕜 := rfl

/-- `toHilbertTensorPower` preserves norms. -/
theorem norm_toHilbertTensorPower (x : SymmetricHilbertTensor 𝕜 H m) :
    ‖toHilbertTensorPower 𝕜 H m x‖ = ‖x‖ := rfl

end SymmetricHilbertTensor

/-- Canonical `𝕜`-linear equivalence between `SymmetricHilbertTensor 𝕜 H m` and
`TensorPower.symmetricTensors 𝕜 H m`. -/
def symmetricHilbertTensorEquivSymmetricTensors :
    SymmetricHilbertTensor 𝕜 H m ≃ₗ[𝕜] TensorPower.symmetricTensors 𝕜 H m where
  toFun x := ⟨x.val.toTensor, x.property⟩
  invFun y := ⟨HilbertTensorPower.ofTensor y.val, y.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `symmetricHilbertTensorEquivSymmetricTensors` on coercion to
`⨂[𝕜]^m H`. -/
@[simp]
theorem coe_symmetricHilbertTensorEquivSymmetricTensors_apply
    (x : SymmetricHilbertTensor 𝕜 H m) :
    ((symmetricHilbertTensorEquivSymmetricTensors 𝕜 H m x : TensorPower.symmetricTensors 𝕜 H m) :
      ⨂[𝕜]^m H) = (SymmetricHilbertTensor.toHilbertTensorPower 𝕜 H m x).toTensor := rfl

/-- Applying `(symmetricHilbertTensorEquivSymmetricTensors 𝕜 H m).symm` wraps via
`HilbertTensorPower.ofTensor`. -/
@[simp]
theorem toHilbertTensorPower_symmetricHilbertTensorEquivSymmetricTensors_symm_apply
    (y : TensorPower.symmetricTensors 𝕜 H m) :
    SymmetricHilbertTensor.toHilbertTensorPower 𝕜 H m
        ((symmetricHilbertTensorEquivSymmetricTensors 𝕜 H m).symm y) =
      HilbertTensorPower.ofTensor (y : ⨂[𝕜]^m H) := rfl

/-- Canonical `𝕜`-linear equivalence between `SymmetricHilbertTensor 𝕜 H m` and Mathlib's
symmetric coinvariant power `Sym[𝕜]^m H` (using invertibility of `m!` in characteristic zero). -/
def symmetricHilbertTensorEquivSymmetricPower :
    SymmetricHilbertTensor 𝕜 H m ≃ₗ[𝕜] Sym[𝕜]^m H :=
  (symmetricHilbertTensorEquivSymmetricTensors 𝕜 H m).trans
    (SymmetricPower.equivSymmetricTensors 𝕜 H m
      (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))).symm

/-- Definitional formula for `symmetricHilbertTensorEquivSymmetricPower`. -/
theorem symmetricHilbertTensorEquivSymmetricPower_def :
    symmetricHilbertTensorEquivSymmetricPower 𝕜 H m =
      (symmetricHilbertTensorEquivSymmetricTensors 𝕜 H m).trans
        (SymmetricPower.equivSymmetricTensors 𝕜 H m
          (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))).symm := rfl

end TensorPower

/-! ### 4. Exact Dimension Formulas -/

namespace TensorPower

/-- Over any characteristic-zero field `K`, the dimension of the permutation-invariant symmetric
tensor subspace `TensorPower.symmetricTensors K V m` equals
`Nat.multichoose (Module.finrank K V) m`. -/
theorem finrank_symmetricTensors_eq_multichoose {K : Type} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (m : ℕ) :
    Module.finrank K (TensorPower.symmetricTensors K V m) =
      Nat.multichoose (Module.finrank K V) m := by
  have hm : IsUnit (m.factorial : K) :=
    IsUnit.mk0 _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  rw [← (SymmetricPower.equivSymmetricTensors K V m hm).finrank_eq, SymmetricPower.finrank_eq]

/-- Over any characteristic-zero field `K`, the dimension of the permutation-invariant symmetric
tensor subspace `TensorPower.symmetricTensors K V m` equals `(Module.finrank K V + m - 1).choose m`.
-/
theorem finrank_symmetricTensors {K : Type} {V : Type v} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (m : ℕ) :
    Module.finrank K (TensorPower.symmetricTensors K V m) =
      (Module.finrank K V + m - 1).choose m := by
  rw [finrank_symmetricTensors_eq_multichoose, Nat.multichoose_eq]

/-- Over any `[RCLike 𝕜]`, the dimension of `SymmetricHilbertTensor 𝕜 H m` equals
`Nat.multichoose (Module.finrank 𝕜 H) m`. -/
theorem finrank_symmetricHilbertTensor_eq_multichoose (𝕜 : Type) [RCLike 𝕜] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (m : ℕ) :
    Module.finrank 𝕜 (SymmetricHilbertTensor 𝕜 H m) =
      Nat.multichoose (Module.finrank 𝕜 H) m := by
  rw [(symmetricHilbertTensorEquivSymmetricPower 𝕜 H m).finrank_eq, SymmetricPower.finrank_eq]

/-- Over any `[RCLike 𝕜]`, the dimension of `SymmetricHilbertTensor 𝕜 H m` equals
`(Module.finrank 𝕜 H + m - 1).choose m`. -/
theorem finrank_symmetricHilbertTensor (𝕜 : Type) [RCLike 𝕜] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (m : ℕ) :
    Module.finrank 𝕜 (SymmetricHilbertTensor 𝕜 H m) =
      (Module.finrank 𝕜 H + m - 1).choose m := by
  rw [finrank_symmetricHilbertTensor_eq_multichoose, Nat.multichoose_eq]

/-! ### 5. Pure Symmetric Power Map, Spanning, Measurability, and Bessel Lifting -/

section PureSymHilbertTensor

variable (𝕜 : Type) [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The pure `m`-fold symmetric Hilbert tensor `v^{\otimes m}` inside
`SymmetricHilbertTensor 𝕜 H m`. -/
def pureSymHilbertTensor (m : ℕ) (v : H) : SymmetricHilbertTensor 𝕜 H m :=
  ⟨HilbertTensorPower.tprod 𝕜 (fun _ : Fin m ↦ v),
    TensorPower.tprod_const_mem_symmetricTensors v⟩

/-- Definitional formula for `TensorPower.pureSymHilbertTensor`. -/
theorem pureSymHilbertTensor_def (m : ℕ) (v : H) :
    pureSymHilbertTensor 𝕜 m v =
      ⟨HilbertTensorPower.tprod 𝕜 (fun _ : Fin m ↦ v),
        TensorPower.tprod_const_mem_symmetricTensors v⟩ := rfl

/-- Image of `pureSymHilbertTensor 𝕜 m v` under `SymmetricHilbertTensor.toHilbertTensorPower` is
`HilbertTensorPower.tprod 𝕜 (fun _ ↦ v)`. -/
@[simp, grind =]
theorem toHilbertTensorPower_pureSymHilbertTensor (m : ℕ) (v : H) :
    SymmetricHilbertTensor.toHilbertTensorPower 𝕜 H m (pureSymHilbertTensor 𝕜 m v) =
      HilbertTensorPower.tprod 𝕜 (fun _ : Fin m ↦ v) := rfl

/-- Inner product of two pure symmetric Hilbert tensors: `⟪u^{\otimes m}, v^{\otimes m}⟫_𝕜 =
⟪u, v⟫_𝕜 ^ m`. -/
@[simp, grind =]
theorem inner_pureSymHilbertTensor (m : ℕ) (u v : H) :
    ⟪pureSymHilbertTensor 𝕜 m u, pureSymHilbertTensor 𝕜 m v⟫_𝕜 = ⟪u, v⟫_𝕜 ^ m := by
  rw [← SymmetricHilbertTensor.inner_toHilbertTensorPower,
    toHilbertTensorPower_pureSymHilbertTensor, toHilbertTensorPower_pureSymHilbertTensor,
    HilbertTensorPower.inner_tprod]
  simp

/-- Norm of a pure symmetric Hilbert tensor: `‖v^{\otimes m}‖ = ‖v‖ ^ m`. -/
@[simp, grind =]
theorem norm_pureSymHilbertTensor (m : ℕ) (v : H) :
    ‖pureSymHilbertTensor 𝕜 m v‖ = ‖v‖ ^ m := by
  rw [← SymmetricHilbertTensor.norm_toHilbertTensorPower,
    toHilbertTensorPower_pureSymHilbertTensor, HilbertTensorPower.norm_tprod]
  simp

/-- Norm of the inner product of two pure symmetric Hilbert tensors:
`‖⟪u^{\otimes m}, v^{\otimes m}⟫_𝕜‖ = ‖⟪u, v⟫_𝕜‖ ^ m`. -/
theorem norm_inner_pureSymHilbertTensor (m : ℕ) (u v : H) :
    ‖⟪pureSymHilbertTensor 𝕜 m u, pureSymHilbertTensor 𝕜 m v⟫_𝕜‖ = ‖⟪u, v⟫_𝕜‖ ^ m := by
  rw [inner_pureSymHilbertTensor, norm_pow]

/-- Degree-`m` homogeneity of `pureSymHilbertTensor`: `(c • v)^{\otimes m} = c ^ m • v^{\otimes m}`.
-/
@[simp, grind =]
theorem pureSymHilbertTensor_smul (m : ℕ) (c : 𝕜) (v : H) :
    pureSymHilbertTensor 𝕜 m (c • v) = (c ^ m) • pureSymHilbertTensor 𝕜 m v := by
  apply SymmetricHilbertTensor.ext
  apply HilbertTensorPower.ext
  simp only [map_smul, toHilbertTensorPower_pureSymHilbertTensor,
    HilbertTensorPower.toTensor_smul, HilbertTensorPower.toTensor_tprod]
  have hsmul : (⨂ₜ[𝕜] (_ : Fin m), c • v) = (∏ _ : Fin m, c) • ⨂ₜ[𝕜] (_ : Fin m), v :=
    (PiTensorProduct.tprod 𝕜 (s := fun _ : Fin m ↦ H)).map_smul_univ
      (fun _ : Fin m ↦ c) (fun _ : Fin m ↦ v)
  rw [hsmul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For any positive degree `m` (`[NeZero m]`), `pureSymHilbertTensor 𝕜 m 0 = 0`. -/
@[simp]
theorem pureSymHilbertTensor_zero (m : ℕ) [NeZero m] :
    pureSymHilbertTensor 𝕜 m (0 : H) = 0 := by
  apply SymmetricHilbertTensor.ext
  apply HilbertTensorPower.ext
  change (⨂ₜ[𝕜] (_ : Fin m), (0 : H)) = 0
  exact (PiTensorProduct.tprod 𝕜).map_coord_zero ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ rfl

/-- At degree `0`, `pureSymHilbertTensor 𝕜 0` is constant. -/
theorem pureSymHilbertTensor_zero_deg (u v : H) :
    pureSymHilbertTensor 𝕜 0 u = pureSymHilbertTensor 𝕜 0 v := by
  apply SymmetricHilbertTensor.ext
  apply HilbertTensorPower.ext
  change (⨂ₜ[𝕜] (_ : Fin 0), u) = ⨂ₜ[𝕜] (_ : Fin 0), v
  exact congrArg (PiTensorProduct.tprod 𝕜) (Subsingleton.elim _ _)

/-- Image of `pureSymHilbertTensor 𝕜 m v` under `symmetricHilbertTensorEquivSymmetricTensors`. -/
@[simp]
theorem symmetricHilbertTensorEquivSymmetricTensors_pureSymHilbertTensor (m : ℕ) (v : H) :
    symmetricHilbertTensorEquivSymmetricTensors 𝕜 H m (pureSymHilbertTensor 𝕜 m v) =
      ⟨⨂ₜ[𝕜] (_ : Fin m), v, TensorPower.tprod_const_mem_symmetricTensors v⟩ :=
  rfl

/-- Under `(symmetricHilbertTensorEquivSymmetricPower 𝕜 H m).symm`, the pure symmetric power
`SymmetricPower.purePower 𝕜 (Fin m) H v` corresponds to `(m! : 𝕜) • pureSymHilbertTensor 𝕜 m v`. -/
@[simp]
theorem symmetricHilbertTensorEquivSymmetricPower_symm_purePower (m : ℕ) (v : H) :
    (symmetricHilbertTensorEquivSymmetricPower 𝕜 H m).symm
        (SymmetricPower.purePower 𝕜 (Fin m) H v) =
      (m.factorial : 𝕜) • pureSymHilbertTensor 𝕜 m v := by
  apply SymmetricHilbertTensor.ext
  apply HilbertTensorPower.ext
  rw [symmetricHilbertTensorEquivSymmetricPower_def, LinearEquiv.trans_symm,
    LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  simp only [SymmetricPower.equivSymmetricTensors_apply,
    toHilbertTensorPower_symmetricHilbertTensorEquivSymmetricTensors_symm_apply,
    HilbertTensorPower.toTensor_ofTensor, map_smul, toHilbertTensorPower_pureSymHilbertTensor,
    HilbertTensorPower.toTensor_smul, HilbertTensorPower.toTensor_tprod]
  rw [SymmetricPower.coe_toSymmetricTensors_apply, SymmetricPower.toTensorPower_purePower,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- Under `symmetricHilbertTensorEquivSymmetricPower 𝕜 H m`, the pure symmetric Hilbert tensor
`pureSymHilbertTensor 𝕜 m v` maps to `(m! : 𝕜)⁻¹ • SymmetricPower.purePower 𝕜 (Fin m) H v`. -/
@[simp]
theorem symmetricHilbertTensorEquivSymmetricPower_pureSymHilbertTensor (m : ℕ) (v : H) :
    symmetricHilbertTensorEquivSymmetricPower 𝕜 H m (pureSymHilbertTensor 𝕜 m v) =
      (m.factorial : 𝕜)⁻¹ • SymmetricPower.purePower 𝕜 (Fin m) H v := by
  apply (symmetricHilbertTensorEquivSymmetricPower 𝕜 H m).symm.injective
  have hm : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [LinearEquiv.symm_apply_apply, map_smul,
    symmetricHilbertTensorEquivSymmetricPower_symm_purePower, smul_smul, inv_mul_cancel₀ hm,
    one_smul]

/-- **Pure-power spanning**: the `𝕜`-linear span of `{pureSymHilbertTensor 𝕜 m v | v ∈ H}` equals
the entire space `SymmetricHilbertTensor 𝕜 H m`. -/
theorem span_range_pureSymHilbertTensor_eq_top (m : ℕ) :
    Submodule.span 𝕜 (Set.range (pureSymHilbertTensor 𝕜 m (H := H))) = ⊤ := by
  let e := (symmetricHilbertTensorEquivSymmetricPower 𝕜 H m).symm
  have hmap : Submodule.map e.toLinearMap
      (Submodule.span 𝕜 (Set.range (SymmetricPower.purePower 𝕜 (Fin m) H))) = ⊤ := by
    rw [SymmetricPower.span_range_purePower_eq_top_of_charZero (K := 𝕜) (V := H) m,
      Submodule.map_top, LinearEquiv.range]
  rw [← top_le_iff, ← hmap, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  change e (SymmetricPower.purePower 𝕜 (Fin m) H v) ∈
    Submodule.span 𝕜 (Set.range (pureSymHilbertTensor 𝕜 m (H := H)))
  rw [show e (SymmetricPower.purePower 𝕜 (Fin m) H v) =
      (m.factorial : 𝕜) • pureSymHilbertTensor 𝕜 m v from
    symmetricHilbertTensorEquivSymmetricPower_symm_purePower 𝕜 m v]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- Vectors in `SymmetricHilbertTensor 𝕜 H m` are determined by their inner products with all pure
symmetric Hilbert tensors `pureSymHilbertTensor 𝕜 m v` on the right. -/
theorem eq_of_inner_pureSymHilbertTensor_right {m : ℕ} {W₁ W₂ : SymmetricHilbertTensor 𝕜 H m}
    (h : ∀ v : H,
      ⟪W₁, pureSymHilbertTensor 𝕜 m v⟫_𝕜 = ⟪W₂, pureSymHilbertTensor 𝕜 m v⟫_𝕜) :
    W₁ = W₂ := by
  let S : Submodule 𝕜 (SymmetricHilbertTensor 𝕜 H m) :=
    { carrier := {U | ⟪W₁, U⟫_𝕜 = ⟪W₂, U⟫_𝕜}
      zero_mem' := by simp
      add_mem' := fun {U₁ U₂} h₁ h₂ ↦ by
        change ⟪W₁, U₁ + U₂⟫_𝕜 = ⟪W₂, U₁ + U₂⟫_𝕜
        rw [inner_add_right, inner_add_right, h₁, h₂]
      smul_mem' := fun c {U} hU ↦ by
        change ⟪W₁, c • U⟫_𝕜 = ⟪W₂, c • U⟫_𝕜
        rw [inner_smul_right, inner_smul_right, hU] }
  have htop : S = ⊤ := by
    rw [← top_le_iff, ← span_range_pureSymHilbertTensor_eq_top 𝕜 (H := H) m, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact h v
  have hmem : W₁ - W₂ ∈ S := htop ▸ Submodule.mem_top
  change ⟪W₁, W₁ - W₂⟫_𝕜 = ⟪W₂, W₁ - W₂⟫_𝕜 at hmem
  have hzero : ⟪W₁ - W₂, W₁ - W₂⟫_𝕜 = 0 := by
    rw [inner_sub_left, hmem, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Vectors in `SymmetricHilbertTensor 𝕜 H m` are determined by their inner products with all pure
symmetric Hilbert tensors `pureSymHilbertTensor 𝕜 m v` on the left. -/
theorem eq_of_inner_pureSymHilbertTensor_left {m : ℕ} {W₁ W₂ : SymmetricHilbertTensor 𝕜 H m}
    (h : ∀ v : H,
      ⟪pureSymHilbertTensor 𝕜 m v, W₁⟫_𝕜 = ⟪pureSymHilbertTensor 𝕜 m v, W₂⟫_𝕜) :
    W₁ = W₂ :=
  eq_of_inner_pureSymHilbertTensor_right 𝕜 fun v ↦ by
    rw [← inner_conj_symm (𝕜 := 𝕜) W₁ (pureSymHilbertTensor 𝕜 m v),
      ← inner_conj_symm (𝕜 := 𝕜) W₂ (pureSymHilbertTensor 𝕜 m v), h v]

end PureSymHilbertTensor

section MeasurabilityAndBessel

open MeasureTheory

variable {𝕜 : Type} [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Measurability lifting (right argument)**: if `α ↦ ⟪τ α, h⟫_𝕜` is measurable for every
`h : H`, then `α ↦ ⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜` is measurable for every
`W : SymmetricHilbertTensor 𝕜 H m`. -/
theorem measurable_inner_pureSymHilbertTensor_right {m : ℕ} {τ : Ω → H}
    (hτ : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) (W : SymmetricHilbertTensor 𝕜 H m) :
    Measurable fun α ↦ ⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜 := by
  let S : Submodule 𝕜 (SymmetricHilbertTensor 𝕜 H m) :=
    { carrier := {U | Measurable fun α ↦ ⟪pureSymHilbertTensor 𝕜 m (τ α), U⟫_𝕜}
      zero_mem' := by
        simpa only [Set.mem_ofPred_eq, inner_zero_right] using measurable_const
      add_mem' := fun {U₁ U₂} h₁ h₂ ↦ by
        change Measurable fun α ↦ ⟪pureSymHilbertTensor 𝕜 m (τ α), U₁ + U₂⟫_𝕜
        simp_rw [inner_add_right]
        exact h₁.add h₂
      smul_mem' := fun c {U} hU ↦ by
        change Measurable fun α ↦ ⟪pureSymHilbertTensor 𝕜 m (τ α), c • U⟫_𝕜
        simp_rw [inner_smul_right]
        exact hU.const_mul c }
  have htop : S = ⊤ := by
    rw [← top_le_iff, ← span_range_pureSymHilbertTensor_eq_top 𝕜 (H := H) m, Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    change Measurable fun α ↦ ⟪pureSymHilbertTensor 𝕜 m (τ α), pureSymHilbertTensor 𝕜 m v⟫_𝕜
    simp_rw [inner_pureSymHilbertTensor]
    exact (hτ v).pow_const m
  exact (htop ▸ Submodule.mem_top : W ∈ S)

/-- **Measurability lifting (left argument)**: if `α ↦ ⟪τ α, h⟫_𝕜` is measurable for every
`h : H`, then `α ↦ ⟪W, pureSymHilbertTensor 𝕜 m (τ α)⟫_𝕜` is measurable for every
`W : SymmetricHilbertTensor 𝕜 H m`. -/
theorem measurable_inner_pureSymHilbertTensor_left {m : ℕ} {τ : Ω → H}
    (hτ : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜) (W : SymmetricHilbertTensor 𝕜 H m) :
    Measurable fun α ↦ ⟪W, pureSymHilbertTensor 𝕜 m (τ α)⟫_𝕜 := by
  have hconj : (fun α ↦ ⟪W, pureSymHilbertTensor 𝕜 m (τ α)⟫_𝕜) =
      fun α ↦ conj ⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜 := by
    ext α
    exact (inner_conj_symm (𝕜 := 𝕜) W (pureSymHilbertTensor 𝕜 m (τ α))).symm
  rw [hconj]
  exact (RCLike.continuous_conj (K := 𝕜)).measurable.comp
    (measurable_inner_pureSymHilbertTensor_right hτ W)

/-- **Measurability lifting from frame-convention inner products**: if `α ↦ ⟪h, τ α⟫_𝕜` is
measurable for every `h : H`, then `α ↦ ⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜` and
`α ↦ ⟪W, pureSymHilbertTensor 𝕜 m (τ α)⟫_𝕜` are measurable for every
`W : SymmetricHilbertTensor 𝕜 H m`. -/
theorem measurable_inner_pureSymHilbertTensor_of_const_inner {m : ℕ} {τ : Ω → H}
    (hτ : ∀ h : H, Measurable fun α ↦ ⟪h, τ α⟫_𝕜) (W : SymmetricHilbertTensor 𝕜 H m) :
    (Measurable fun α ↦ ⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜) ∧
      (Measurable fun α ↦ ⟪W, pureSymHilbertTensor 𝕜 m (τ α)⟫_𝕜) := by
  have hτ' : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜 := fun h ↦ by
    have hEq : (fun α ↦ ⟪τ α, h⟫_𝕜) = fun α ↦ conj ⟪h, τ α⟫_𝕜 := by
      ext α
      exact (inner_conj_symm (𝕜 := 𝕜) (τ α) h).symm
    rw [hEq]
    exact (RCLike.continuous_conj (K := 𝕜)).measurable.comp (hτ h)
  exact ⟨measurable_inner_pureSymHilbertTensor_right hτ' W,
    measurable_inner_pureSymHilbertTensor_left hτ' W⟩

private theorem norm_inner_pureSymHilbertTensor_sq_le (m : ℕ) (v : H)
    (W : SymmetricHilbertTensor 𝕜 H m) :
    ‖⟪pureSymHilbertTensor 𝕜 m v, W⟫_𝕜‖ ^ 2 ≤ ‖v‖ ^ (2 * m) * ‖W‖ ^ 2 := by
  have hcs : ‖⟪pureSymHilbertTensor 𝕜 m v, W⟫_𝕜‖ ≤ ‖v‖ ^ m * ‖W‖ := by
    simpa only [norm_pureSymHilbertTensor] using
      norm_inner_le_norm (𝕜 := 𝕜) (pureSymHilbertTensor 𝕜 m v) W
  calc
    ‖⟪pureSymHilbertTensor 𝕜 m v, W⟫_𝕜‖ ^ 2 ≤ (‖v‖ ^ m * ‖W‖) ^ 2 := by gcongr
    _ = ‖v‖ ^ (2 * m) * ‖W‖ ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm m 2]

/-- **Bessel integrability lifting**: if `α ↦ ⟪τ α, h⟫_𝕜` is measurable for all `h : H` and
`α ↦ ‖τ α‖ ^ (2 * m)` is `μ`-integrable, then `α ↦ ‖⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜‖ ^ 2`
is `μ`-integrable for every `W : SymmetricHilbertTensor 𝕜 H m`. -/
theorem integrable_norm_inner_pureSymHilbertTensor_sq (μ : Measure Ω) {m : ℕ} {τ : Ω → H}
    (hτ : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜)
    (hint : Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ) (W : SymmetricHilbertTensor 𝕜 H m) :
    Integrable (fun α ↦ ‖⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜‖ ^ 2) μ := by
  have hmeas : Measurable fun α ↦ ‖⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜‖ ^ 2 :=
    ((measurable_inner_pureSymHilbertTensor_right hτ W).norm).pow_const 2
  refine (hint.mul_const (‖W‖ ^ 2)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_inner_pureSymHilbertTensor_sq_le m (τ α) W

/-- **Symmetric-tensor Bessel inequality**: under weak measurability of `τ` and `μ`-integrability
of `α ↦ ‖τ α‖ ^ (2 * m)`, every `W : SymmetricHilbertTensor 𝕜 H m` satisfies
`∫ α, ‖⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜‖ ^ 2 ∂μ ≤ (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) * ‖W‖ ^ 2`. -/
theorem integral_norm_inner_pureSymHilbertTensor_sq_le (μ : Measure Ω) {m : ℕ} {τ : Ω → H}
    (hτ : ∀ h : H, Measurable fun α ↦ ⟪τ α, h⟫_𝕜)
    (hint : Integrable (fun α ↦ ‖τ α‖ ^ (2 * m)) μ) (W : SymmetricHilbertTensor 𝕜 H m) :
    ∫ α, ‖⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜‖ ^ 2 ∂μ ≤
      (∫ α, ‖τ α‖ ^ (2 * m) ∂μ) * ‖W‖ ^ 2 := by
  have h1 : Integrable (fun α ↦ ‖⟪pureSymHilbertTensor 𝕜 m (τ α), W⟫_𝕜‖ ^ 2) μ :=
    integrable_norm_inner_pureSymHilbertTensor_sq μ hτ hint W
  have h2 : Integrable (fun α ↦ ‖τ α‖ ^ (2 * m) * ‖W‖ ^ 2) μ :=
    hint.mul_const (‖W‖ ^ 2)
  exact (integral_mono h1 h2 fun α ↦ norm_inner_pureSymHilbertTensor_sq_le m (τ α) W).trans_eq
    (integral_mul_const _ _)

end MeasurabilityAndBessel

/-! ### 6. Concrete `[Nontrivial]` Sanity Witnesses -/

section ConcreteWitnesses

/-- On `EuclideanSpace ℝ (Fin 2)` in degree `2`, `SymmetricHilbertTensor` has dimension `3`. -/
theorem finrank_symmetricHilbertTensor_euclideanSpace_real_finTwo :
    Module.finrank ℝ (SymmetricHilbertTensor ℝ (EuclideanSpace ℝ (Fin 2)) 2) = 3 := by
  rw [finrank_symmetricHilbertTensor, finrank_euclideanSpace_fin]
  decide

/-- `SymmetricHilbertTensor ℝ (EuclideanSpace ℝ (Fin 2)) 2` is nontrivial. -/
theorem nontrivial_symmetricHilbertTensor_euclideanSpace_real_finTwo :
    Nontrivial (SymmetricHilbertTensor ℝ (EuclideanSpace ℝ (Fin 2)) 2) :=
  Module.nontrivial_of_finrank_pos
    (by rw [finrank_symmetricHilbertTensor_euclideanSpace_real_finTwo]; decide)

/-- Explicit inner product and norm evaluation on
`SymmetricHilbertTensor ℝ (EuclideanSpace ℝ (Fin 2)) 2` for non-orthogonal and orthogonal vectors.
-/
theorem inner_pureSymHilbertTensor_euclideanSpace_real_finTwo :
    ⟪pureSymHilbertTensor ℝ 2 !₂[(1 : ℝ), 2], pureSymHilbertTensor ℝ 2 !₂[(3 : ℝ), -1]⟫_ℝ = 1 ∧
      ⟪pureSymHilbertTensor ℝ 2 !₂[(1 : ℝ), 0], pureSymHilbertTensor ℝ 2 !₂[(0 : ℝ), 1]⟫_ℝ = 0 ∧
      ‖pureSymHilbertTensor ℝ 2 !₂[(1 : ℝ), 2]‖ = 5 := by
  have h1 : ⟪!₂[(1 : ℝ), 2], !₂[(3 : ℝ), -1]⟫_ℝ = 1 := by
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_trivial]; norm_num
  have h2 : ⟪!₂[(1 : ℝ), 0], !₂[(0 : ℝ), 1]⟫_ℝ = 0 := by
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_trivial]; norm_num
  have hnorm : ‖!₂[(1 : ℝ), 2]‖ ^ 2 = 5 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  exact ⟨by rw [inner_pureSymHilbertTensor, h1, one_pow],
    by rw [inner_pureSymHilbertTensor, h2, zero_pow (by decide)],
    by rw [norm_pureSymHilbertTensor, hnorm]⟩

/-- On `EuclideanSpace ℂ (Fin 2)` in degree `2`, `SymmetricHilbertTensor` has dimension `3`. -/
theorem finrank_symmetricHilbertTensor_euclideanSpace_complex_finTwo :
    Module.finrank ℂ (SymmetricHilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) 2) = 3 := by
  rw [finrank_symmetricHilbertTensor, finrank_euclideanSpace_fin]
  decide

/-- `SymmetricHilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) 2` is nontrivial. -/
theorem nontrivial_symmetricHilbertTensor_euclideanSpace_complex_finTwo :
    Nontrivial (SymmetricHilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) 2) :=
  Module.nontrivial_of_finrank_pos
    (by rw [finrank_symmetricHilbertTensor_euclideanSpace_complex_finTwo]; decide)

/-- Explicit complex inner product and norm evaluation on
`SymmetricHilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) 2`, exercising conjugate-linearity in the
first argument. -/
theorem inner_pureSymHilbertTensor_euclideanSpace_complex_finTwo :
    ⟪pureSymHilbertTensor ℂ 2 !₂[(1 : ℂ), Complex.I],
        pureSymHilbertTensor ℂ 2 !₂[(1 : ℂ), 1]⟫_ℂ = -2 * Complex.I ∧
      ⟪pureSymHilbertTensor ℂ 2 !₂[(1 : ℂ), Complex.I],
        pureSymHilbertTensor ℂ 2 !₂[(1 : ℂ), -Complex.I]⟫_ℂ = 0 ∧
      ‖pureSymHilbertTensor ℂ 2 !₂[(1 : ℂ), Complex.I]‖ = 2 := by
  have h1 : ⟪!₂[(1 : ℂ), Complex.I], !₂[(1 : ℂ), 1]⟫_ℂ = 1 - Complex.I := by
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, Complex.star_def, Complex.conj_I]; ring
  have h2 : ⟪!₂[(1 : ℂ), Complex.I], !₂[(1 : ℂ), -Complex.I]⟫_ℂ = 0 := by
    simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, Complex.star_def, Complex.conj_I]
    linear_combination Complex.I_sq
  have hnorm : ‖!₂[(1 : ℂ), Complex.I]‖ ^ 2 = 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_one, Complex.norm_I]; norm_num
  exact ⟨by rw [inner_pureSymHilbertTensor, h1, sub_sq, Complex.I_sq]; ring,
    by rw [inner_pureSymHilbertTensor, h2, zero_pow (by decide)],
    by rw [norm_pureSymHilbertTensor, hnorm]⟩

/-- Zero-dimensional edge case (`d = 0`): `SymmetricHilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 0)) m`
has dimension `1` for `m = 0` and dimension `0` for `m ≥ 1`. -/
theorem finrank_symmetricHilbertTensor_finZero (𝕜 : Type) [RCLike 𝕜] (m : ℕ) :
    Module.finrank 𝕜 (SymmetricHilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 0)) 0) = 1 ∧
      Module.finrank 𝕜 (SymmetricHilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 0)) (m + 1)) = 0 := by
  simp [finrank_symmetricHilbertTensor]

end ConcreteWitnesses

end TensorPower

end
