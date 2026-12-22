module

public import PaperLib.Algebra.NonAssociative.Novikov.Bimodule
public import PaperLib.Algebra.NonAssociative.PermAlgebra.YangBaxter
public import Mathlib.LinearAlgebra.Contraction

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Novikov Yang–Baxter Theory, Tensor–Hom Duality, and Coboundary GNYBES

This module develops the tensor-leg calculus, tensor–hom duality, Novikov Yang–Baxter equation
(NYBE), coboundary dual multiplication, and generalized Novikov Yang–Baxter equations (GNYBES) for
left Novikov algebras over arbitrary commutative rings:

1. **Tensor flips, symmetry, dual pairings, and separation**:
   - `LeftNovikovAlgebra.tensorSwap`, `LeftNovikovAlgebra.IsSymmTensor` (a transparent
     compatibility alias for `PermAlgebra.IsSymmTensor`),
     `LeftNovikovAlgebra.IsSkewSymmTensor`: the canonical flip $\tau_{V,W} : V \otimes_R W \to
     W \otimes_R V$, symmetric/skew-symmetric $2$-tensors, and 3-tensor leg flips `tensorSwap12`
     and `tensorSwap23`.
   - `LeftNovikovAlgebra.pairDualEval`, `LeftNovikovAlgebra.tripleDualEval`: factorized pairings
     $\langle \alpha \otimes \beta, r \rangle$ and $\langle \alpha \otimes \beta \otimes \gamma,
     \Omega \rangle$, with basis-free vector-space separation over any field `K` (without finite
     dimensionality).
2. **Tensor–hom contractions $\hat{r}, \hat{r}^t$ and finite-dimensional equivalences**:
   - `LeftNovikovAlgebra.tensorToHom` ($\hat{r}$), `LeftNovikovAlgebra.tensorToHomTranspose`
     ($\hat{r}^t$), `LeftNovikovAlgebra.homToDualTensor` ($\vee$), and
     `LeftNovikovAlgebra.tensorEquivDualHom` ($\wedge$), together with Bai–Guo–Ni's transpose
     duality $(\mathrm{ev}_V)^{-1} \circ \hat{r}^* = \hat{r}^t$.
3. **Seven $3$-leg products and Novikov Yang–Baxter equation (NYBE)**:
   - `LeftNovikovAlgebra.legMul1213`, `legMul1223`, `legMul1323`, `legMul1312`, `legMul2313`,
     `legSymm1223`, `legSymm1323`, `LeftNovikovAlgebra.nybeTensor` ($r \diamond r$), and
     `LeftNovikovAlgebra.IsNYBESolution` with its operator characterization via `tensorToHom`.
4. **Invariant $2$-tensors, coboundary $\Delta_r$, dual product $\circ_\Delta$, and GNYBES**:
   - `LeftNovikovAlgebra.novikovCoboundary`, `LeftNovikovAlgebra.IsInvariantTensor`,
     `LeftNovikovAlgebra.coboundaryDualMul`, `LeftNovikovAlgebra.CoboundaryDualAlg`,
     `LeftNovikovAlgebra.gnybeTensor1`, `LeftNovikovAlgebra.gnybeTensor2`, and
     `LeftNovikovAlgebra.IsGNYBESolution`.

## Main declarations

- `LeftNovikovAlgebra.tensorSwap`, `LeftNovikovAlgebra.tensorSwap12`,
  `LeftNovikovAlgebra.tensorSwap23`, `LeftNovikovAlgebra.IsSymmTensor` (compatibility alias for
  `PermAlgebra.IsSymmTensor`),
  `LeftNovikovAlgebra.IsSkewSymmTensor`, `LeftNovikovAlgebra.pairDualEval`,
  `LeftNovikovAlgebra.tripleDualEval`, `LeftNovikovAlgebra.eq_zero_of_forall_pairDualEval_eq_zero`,
  `LeftNovikovAlgebra.eq_of_forall_pairDualEval_eq`,
  `LeftNovikovAlgebra.eq_zero_of_forall_tripleDualEval_eq_zero`,
  `LeftNovikovAlgebra.eq_of_forall_tripleDualEval_eq`.
- `LeftNovikovAlgebra.tensorToHom`, `LeftNovikovAlgebra.tensorToHomTranspose`,
  `LeftNovikovAlgebra.tensorToHom_injective`,
  `LeftNovikovAlgebra.isSymmTensor_iff_tensorToHom_eq_transpose`,
  `LeftNovikovAlgebra.isSkewSymmTensor_iff_tensorToHom_eq_neg_transpose`,
  `LeftNovikovAlgebra.homToDualTensor`, `LeftNovikovAlgebra.homToDualTensor_eq_sum_basis`,
  `LeftNovikovAlgebra.tensorEquivDualHom`,
  `LeftNovikovAlgebra.tensorEquivDualHom_symm_eq_map_homToDualTensor`,
  `LeftNovikovAlgebra.evalEquiv_symm_comp_dualMap_tensorToHom`.
- `LeftNovikovAlgebra.legMul1213`, `LeftNovikovAlgebra.legMul1223`,
  `LeftNovikovAlgebra.legMul1323`, `LeftNovikovAlgebra.legMul1312`,
  `LeftNovikovAlgebra.legMul2313`, `LeftNovikovAlgebra.legSymm1223`,
  `LeftNovikovAlgebra.legSymm1323`, `LeftNovikovAlgebra.nybeTensor`,
  `LeftNovikovAlgebra.IsNYBESolution`, `LeftNovikovAlgebra.isNYBESolution_iff_tensorToHom`,
  `LeftNovikovAlgebra.isNYBESolution_iff_isBimoduleOOperator`.
- `LeftNovikovAlgebra.novikovCoboundary`, `LeftNovikovAlgebra.IsInvariantTensor`,
  `LeftNovikovAlgebra.coboundaryDualMul`, `LeftNovikovAlgebra.coboundaryDualMul_eq`,
  `LeftNovikovAlgebra.CoboundaryDualAlg`, `LeftNovikovAlgebra.gnybeTensor1`,
  `LeftNovikovAlgebra.gnybeTensor2`, `LeftNovikovAlgebra.IsGNYBESolution`.

## References

* Jianfeng Yu, Yanyong Hong, *Extended $\mathcal{O}$-operators, Novikov Yang-Baxter equations
  and post-Novikov algebras*, arXiv:2505.20735 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace LeftNovikovAlgebra

/-! ### 1. Tensor flips, symmetry, dual pairings, and vector-space separation -/

section SwapAndSymmetry

variable (R V W : Type*) [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The canonical tensor-factor swap `R`-linear map `v ⊗ₜ w ↦ w ⊗ₜ v` from `V ⊗[R] W` to
`W ⊗[R] V`. -/
def tensorSwap : (V ⊗[R] W) →ₗ[R] (W ⊗[R] V) :=
  (TensorProduct.comm R V W).toLinearMap

/-- Definitional unfolding of `LeftNovikovAlgebra.tensorSwap`. -/
theorem tensorSwap_def : tensorSwap R V W = (TensorProduct.comm R V W).toLinearMap := rfl

variable {R V W}

/-- Evaluation of `LeftNovikovAlgebra.tensorSwap` on a pure tensor `v ⊗ₜ w`. -/
@[simp, grind =]
theorem tensorSwap_tmul (v : V) (w : W) : tensorSwap R V W (v ⊗ₜ[R] w) = w ⊗ₜ[R] v := rfl

/-- Applying `LeftNovikovAlgebra.tensorSwap` twice returns the original $2$-tensor. -/
@[simp, grind =]
theorem tensorSwap_tensorSwap (r : V ⊗[R] W) :
    tensorSwap R W V (tensorSwap R V W r) = r := by
  induction r using TensorProduct.inductionOn with
  | tmul v w => rfl
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

/-- Composition of `tensorSwap R W V` and `tensorSwap R V W` is the identity map. -/
theorem tensorSwap_comp_self :
    (tensorSwap R W V).comp (tensorSwap R V W) = LinearMap.id := by
  ext v w; simp

variable {A : Type*} [AddCommGroup A] [Module R A]

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- A $2$-tensor `r : A ⊗[R] A` is *symmetric* if `TensorProduct.comm R A A r = r` (equivalently
`tensorSwap R A A r = r`). Transparent compatibility alias for `PermAlgebra.IsSymmTensor`. -/
abbrev IsSymmTensor (r : A ⊗[R] A) : Prop :=
  PermAlgebra.IsSymmTensor r

/-- Definitional unfolding of `LeftNovikovAlgebra.IsSymmTensor`. -/
theorem isSymmTensor_def (r : A ⊗[R] A) : IsSymmTensor r = (tensorSwap R A A r = r) :=
  PermAlgebra.isSymmTensor_def r

/-- Characterization of `LeftNovikovAlgebra.IsSymmTensor` via `tensorSwap R A A r = r`. -/
theorem isSymmTensor_iff {r : A ⊗[R] A} : IsSymmTensor r ↔ tensorSwap R A A r = r :=
  PermAlgebra.isSymmTensor_iff

/-- The zero $2$-tensor is symmetric. -/
theorem isSymmTensor_zero : IsSymmTensor (0 : A ⊗[R] A) :=
  PermAlgebra.isSymmTensor_zero

/-- Sums of symmetric $2$-tensors are symmetric. -/
theorem IsSymmTensor.add {r s : A ⊗[R] A} (hr : IsSymmTensor r) (hs : IsSymmTensor s) :
    IsSymmTensor (r + s) := by
  rw [isSymmTensor_iff, map_add, isSymmTensor_iff.mp hr, isSymmTensor_iff.mp hs]

/-- Negation preserves symmetric $2$-tensors. -/
theorem IsSymmTensor.neg {r : A ⊗[R] A} (hr : IsSymmTensor r) : IsSymmTensor (-r) := by
  rw [isSymmTensor_iff, map_neg, isSymmTensor_iff.mp hr]

/-- Scalar multiplication preserves symmetric $2$-tensors. -/
theorem IsSymmTensor.smul (c : R) {r : A ⊗[R] A} (hr : IsSymmTensor r) :
    IsSymmTensor (c • r) := by
  rw [isSymmTensor_iff, map_smul, isSymmTensor_iff.mp hr]

/-- Every symmetrized tensor `t + tensorSwap R A A t` is symmetric. -/
theorem isSymmTensor_add_swap (t : A ⊗[R] A) : IsSymmTensor (t + tensorSwap R A A t) :=
  PermAlgebra.isSymmTensor_add_comm t

/-- A $2$-tensor `r : A ⊗[R] A` is *skew-symmetric* if `tensorSwap R A A r = -r`. -/
def IsSkewSymmTensor (r : A ⊗[R] A) : Prop :=
  tensorSwap R A A r = -r

/-- Definitional unfolding of `LeftNovikovAlgebra.IsSkewSymmTensor`. -/
theorem isSkewSymmTensor_def (r : A ⊗[R] A) :
    IsSkewSymmTensor r = (tensorSwap R A A r = -r) := rfl

/-- Characterization of `LeftNovikovAlgebra.IsSkewSymmTensor` via `tensorSwap R A A r = -r`. -/
@[simp, grind =]
theorem isSkewSymmTensor_iff {r : A ⊗[R] A} :
    IsSkewSymmTensor r ↔ tensorSwap R A A r = -r := Iff.rfl

/-- Sum-to-zero characterization `r + tensorSwap R A A r = 0` of skew-symmetry. -/
theorem isSkewSymmTensor_iff_add_swap_eq_zero {r : A ⊗[R] A} :
    IsSkewSymmTensor r ↔ r + tensorSwap R A A r = 0 := by
  rw [isSkewSymmTensor_iff, add_comm, add_eq_zero_iff_eq_neg]

/-- The zero $2$-tensor is skew-symmetric. -/
theorem isSkewSymmTensor_zero : IsSkewSymmTensor (0 : A ⊗[R] A) := by simp

/-- Sums of skew-symmetric $2$-tensors are skew-symmetric. -/
theorem IsSkewSymmTensor.add {r s : A ⊗[R] A} (hr : IsSkewSymmTensor r)
    (hs : IsSkewSymmTensor s) : IsSkewSymmTensor (r + s) := by
  rw [isSkewSymmTensor_iff, map_add, hr, hs, neg_add]

/-- Negation preserves skew-symmetric $2$-tensors. -/
theorem IsSkewSymmTensor.neg {r : A ⊗[R] A} (hr : IsSkewSymmTensor r) :
    IsSkewSymmTensor (-r) := by
  rw [isSkewSymmTensor_iff, map_neg, hr, neg_neg]

/-- Scalar multiplication preserves skew-symmetric $2$-tensors. -/
theorem IsSkewSymmTensor.smul (c : R) {r : A ⊗[R] A} (hr : IsSkewSymmTensor r) :
    IsSkewSymmTensor (c • r) := by
  rw [isSkewSymmTensor_iff, map_smul, hr, smul_neg]

/-- Every antisymmetrized tensor `t - tensorSwap R A A t` is skew-symmetric. -/
theorem isSkewSymmTensor_sub_swap (t : A ⊗[R] A) : IsSkewSymmTensor (t - tensorSwap R A A t) := by
  rw [isSkewSymmTensor_iff, map_sub, tensorSwap_tensorSwap, neg_sub]

end SwapAndSymmetry

section DualPairings

variable {R V W A : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup A] [Module R A]

/-- Factorized scalar pairing `⟨α ⊗ β, r⟩` of two linear functionals with a $2$-tensor
`r : V ⊗[R] W`. -/
def pairDualEval (α : Module.Dual R V) (β : Module.Dual R W) : (V ⊗[R] W) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.ringLmapEquivSelf R R _).symm β ∘ₗ α)

/-- Definitional unfolding of `LeftNovikovAlgebra.pairDualEval`. -/
theorem pairDualEval_def (α : Module.Dual R V) (β : Module.Dual R W) :
    pairDualEval α β = TensorProduct.lift ((LinearMap.ringLmapEquivSelf R R _).symm β ∘ₗ α) := rfl

/-- Evaluation of `LeftNovikovAlgebra.pairDualEval` on a pure tensor `v ⊗ₜ w`. -/
@[simp, grind =]
theorem pairDualEval_tmul (α : Module.Dual R V) (β : Module.Dual R W) (v : V) (w : W) :
    pairDualEval α β (v ⊗ₜ[R] w) = α v * β w := by
  simp [pairDualEval]

/-- Pairing `α ⊗ β` with `tensorSwap R V W r` equals pairing `β ⊗ α` with `r`. -/
theorem pairDualEval_tensorSwap (α : Module.Dual R W) (β : Module.Dual R V) (r : V ⊗[R] W) :
    pairDualEval α β (tensorSwap R V W r) = pairDualEval β α r := by
  induction r using TensorProduct.inductionOn with
  | tmul v w => simp [mul_comm]
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

/-- Factorized scalar pairing `⟨α ⊗ β ⊗ γ, Ω⟩` of three linear functionals with a right-associated
$3$-tensor `Ω : A ⊗[R] (A ⊗[R] A)`. -/
def tripleDualEval (α β γ : Module.Dual R A) : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.ringLmapEquivSelf R R _).symm (pairDualEval β γ) ∘ₗ α)

/-- Definitional unfolding of `LeftNovikovAlgebra.tripleDualEval`. -/
theorem tripleDualEval_def (α β γ : Module.Dual R A) :
    tripleDualEval α β γ =
      TensorProduct.lift ((LinearMap.ringLmapEquivSelf R R _).symm (pairDualEval β γ) ∘ₗ α) := rfl

/-- Evaluation of `LeftNovikovAlgebra.tripleDualEval` on a pure $3$-tensor `x ⊗ₜ (y ⊗ₜ z)`. -/
@[simp, grind =]
theorem tripleDualEval_tmul (α β γ : Module.Dual R A) (x y z : A) :
    tripleDualEval α β γ (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = α x * (β y * γ z) := by
  simp [tripleDualEval]

variable (R A) in
/-- First-and-second leg swap `x ⊗ₜ (y ⊗ₜ z) ↦ y ⊗ₜ (x ⊗ₜ z)` on `A ⊗[R] (A ⊗[R] A)`. -/
def tensorSwap12 : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
    TensorProduct.map (tensorSwap R A A) LinearMap.id ∘ₗ
    (TensorProduct.assoc R A A A).symm.toLinearMap

/-- Definitional unfolding of `LeftNovikovAlgebra.tensorSwap12`. -/
theorem tensorSwap12_def :
    tensorSwap12 R A =
      (TensorProduct.assoc R A A A).toLinearMap ∘ₗ
        TensorProduct.map (tensorSwap R A A) LinearMap.id ∘ₗ
        (TensorProduct.assoc R A A A).symm.toLinearMap := rfl

/-- Action of `LeftNovikovAlgebra.tensorSwap12` on a pure $3$-tensor `x ⊗ₜ (y ⊗ₜ z)`. -/
@[simp, grind =]
theorem tensorSwap12_tmul (x y z : A) :
    tensorSwap12 R A (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = y ⊗ₜ[R] (x ⊗ₜ[R] z) := rfl

/-- Applying `LeftNovikovAlgebra.tensorSwap12` twice is the identity. -/
@[simp, grind =]
theorem tensorSwap12_tensorSwap12 (Ω : A ⊗[R] (A ⊗[R] A)) :
    tensorSwap12 R A (tensorSwap12 R A Ω) = Ω := by
  induction Ω using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z => simp
    | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  | add Ω₁ Ω₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Pairing `α ⊗ β ⊗ γ` with `tensorSwap12 R A Ω` swaps `α` and `β`. -/
theorem tripleDualEval_tensorSwap12 (α β γ : Module.Dual R A) (Ω : A ⊗[R] (A ⊗[R] A)) :
    tripleDualEval α β γ (tensorSwap12 R A Ω) = tripleDualEval β α γ Ω := by
  induction Ω using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z => simp; ring
    | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  | add Ω₁ Ω₂ h₁ h₂ => simp [map_add, h₁, h₂]

variable (R A) in
/-- Second-and-third leg swap `x ⊗ₜ (y ⊗ₜ z) ↦ x ⊗ₜ (z ⊗ₜ y)` on `A ⊗[R] (A ⊗[R] A)`. -/
def tensorSwap23 : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.map LinearMap.id (tensorSwap R A A)

/-- Definitional unfolding of `LeftNovikovAlgebra.tensorSwap23`. -/
theorem tensorSwap23_def :
    tensorSwap23 R A = TensorProduct.map LinearMap.id (tensorSwap R A A) := rfl

/-- Action of `LeftNovikovAlgebra.tensorSwap23` on a pure $3$-tensor `x ⊗ₜ (y ⊗ₜ z)`. -/
@[simp, grind =]
theorem tensorSwap23_tmul (x y z : A) :
    tensorSwap23 R A (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = x ⊗ₜ[R] (z ⊗ₜ[R] y) := rfl

/-- Applying `LeftNovikovAlgebra.tensorSwap23` twice is the identity. -/
@[simp, grind =]
theorem tensorSwap23_tensorSwap23 (Ω : A ⊗[R] (A ⊗[R] A)) :
    tensorSwap23 R A (tensorSwap23 R A Ω) = Ω := by
  induction Ω using TensorProduct.inductionOn with
  | tmul x yz => simp [tensorSwap23]
  | add Ω₁ Ω₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Pairing `α ⊗ β ⊗ γ` with `tensorSwap23 R A Ω` swaps `β` and `γ`. -/
theorem tripleDualEval_tensorSwap23 (α β γ : Module.Dual R A) (Ω : A ⊗[R] (A ⊗[R] A)) :
    tripleDualEval α β γ (tensorSwap23 R A Ω) = tripleDualEval α γ β Ω := by
  induction Ω using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z => simp; ring
    | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  | add Ω₁ Ω₂ h₁ h₂ => simp [map_add, h₁, h₂]

private lemma pairDualEval_coord_eq_repr {ι κ : Type*}
    (bV : Module.Basis ι R V) (bW : Module.Basis κ R W)
    (i : ι) (j : κ) (t : V ⊗[R] W) :
    pairDualEval (bV.coord i) (bW.coord j) t = (bV.tensorProduct bW).repr t (i, j) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => simp [mul_comm]
  | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]

private lemma tripleDualEval_coord_eq_repr {ι : Type*}
    (b : Module.Basis ι R A) (i j k : ι) (Ω : A ⊗[R] (A ⊗[R] A)) :
    tripleDualEval (b.coord i) (b.coord j) (b.coord k) Ω =
      (b.tensorProduct (b.tensorProduct b)).repr Ω (i, (j, k)) := by
  induction Ω using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z => simp [mul_comm]
    | add u v hu hv => simp [TensorProduct.tmul_add, map_add, hu, hv]
  | add Ω₁ Ω₂ h₁ h₂ => simp [h₁, h₂]

end DualPairings

section Separation

variable {K V W A : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup A] [Module K A]

/-- Factorized dual pairings `pairDualEval α β` separate $2$-tensors in `V ⊗[K] W` over any
field `K`, without finite-dimensionality hypotheses. -/
theorem eq_zero_of_forall_pairDualEval_eq_zero {t : V ⊗[K] W}
    (h : ∀ α : Module.Dual K V, ∀ β : Module.Dual K W, pairDualEval α β t = 0) :
    t = 0 := by
  let bV := Module.Basis.ofVectorSpace K V
  let bW := Module.Basis.ofVectorSpace K W
  apply (bV.tensorProduct bW).repr.injective
  rw [map_zero]
  ext ⟨i, j⟩
  rw [← pairDualEval_coord_eq_repr bV bW i j t, h, zero_apply]

/-- Two $2$-tensors in `V ⊗[K] W` with identical factorized dual pairings are equal. -/
theorem eq_of_forall_pairDualEval_eq {t₁ t₂ : V ⊗[K] W}
    (h : ∀ α : Module.Dual K V, ∀ β : Module.Dual K W,
      pairDualEval α β t₁ = pairDualEval α β t₂) :
    t₁ = t₂ := by
  rw [← sub_eq_zero]
  exact eq_zero_of_forall_pairDualEval_eq_zero fun α β ↦ by
    rw [map_sub, h α β, sub_self]

/-- Factorized triple dual pairings `tripleDualEval α β γ` separate $3$-tensors in
`A ⊗[K] (A ⊗[K] A)` over any field `K`, without finite-dimensionality hypotheses. -/
theorem eq_zero_of_forall_tripleDualEval_eq_zero {Ω : A ⊗[K] (A ⊗[K] A)}
    (h : ∀ α β γ : Module.Dual K A, tripleDualEval α β γ Ω = 0) :
    Ω = 0 := by
  let b := Module.Basis.ofVectorSpace K A
  apply (b.tensorProduct (b.tensorProduct b)).repr.injective
  rw [map_zero]
  ext ⟨i, j, k⟩
  rw [← tripleDualEval_coord_eq_repr b i j k Ω, h, zero_apply]

/-- Two $3$-tensors in `A ⊗[K] (A ⊗[K] A)` with identical factorized triple dual pairings are
equal. -/
theorem eq_of_forall_tripleDualEval_eq {Ω₁ Ω₂ : A ⊗[K] (A ⊗[K] A)}
    (h : ∀ α β γ : Module.Dual K A,
      tripleDualEval α β γ Ω₁ = tripleDualEval α β γ Ω₂) :
    Ω₁ = Ω₂ := by
  rw [← sub_eq_zero]
  exact eq_zero_of_forall_tripleDualEval_eq_zero fun α β γ ↦ by
    rw [map_sub, h α β γ, sub_self]

end Separation

/-! ### 2. Tensor–hom contractions and finite-dimensional equivalences -/

section TensorHom

variable {R V W A : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup A] [Module R A]

/-- Canonical `R`-linear contraction `r ↦ r̂` from `V ⊗[R] W` to `Module.Dual R V →ₗ[R] W`,
sending `v ⊗ₜ w` to `f ↦ f v • w`. -/
def tensorToHom : (V ⊗[R] W) →ₗ[R] (Module.Dual R V →ₗ[R] W) :=
  (dualTensorHom R (Module.Dual R V) W).comp ((Module.Dual.eval R V).rTensor W)

/-- Definitional unfolding of `LeftNovikovAlgebra.tensorToHom`. -/
theorem tensorToHom_def :
    (tensorToHom : (V ⊗[R] W) →ₗ[R] (Module.Dual R V →ₗ[R] W)) =
      (dualTensorHom R (Module.Dual R V) W).comp ((Module.Dual.eval R V).rTensor W) := rfl

/-- Evaluation of `tensorToHom (v ⊗ₜ w)` at a functional `f : Module.Dual R V`. -/
@[simp, grind =]
theorem tensorToHom_tmul_apply (v : V) (w : W) (f : Module.Dual R V) :
    tensorToHom (v ⊗ₜ[R] w) f = f v • w := rfl

/-- Adjoint pairing law `w' (tensorToHom r v') = pairDualEval v' w' r` for any `r : V ⊗[R] W`. -/
@[simp, grind =]
theorem dual_tensorToHom_apply (r : V ⊗[R] W) (v' : Module.Dual R V) (w' : Module.Dual R W) :
    w' (tensorToHom r v') = pairDualEval v' w' r := by
  induction r using TensorProduct.inductionOn with
  | tmul v w => simp
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

/-- Transposed contraction `r ↦ r̂^t := tensorToHom (tensorSwap R V W r)` mapping
`Module.Dual R W →ₗ[R] V`. -/
def tensorToHomTranspose (r : V ⊗[R] W) : Module.Dual R W →ₗ[R] V :=
  tensorToHom (tensorSwap R V W r)

/-- Definitional unfolding of `LeftNovikovAlgebra.tensorToHomTranspose`. -/
theorem tensorToHomTranspose_def (r : V ⊗[R] W) :
    tensorToHomTranspose r = tensorToHom (tensorSwap R V W r) := rfl

/-- Evaluation of `tensorToHomTranspose (v ⊗ₜ w)` at a functional `g : Module.Dual R W`. -/
@[simp, grind =]
theorem tensorToHomTranspose_tmul_apply (v : V) (w : W) (g : Module.Dual R W) :
    tensorToHomTranspose (v ⊗ₜ[R] w) g = g w • v := rfl

/-- Adjoint pairing law `v' (tensorToHomTranspose r w') = pairDualEval v' w' r`. -/
@[simp, grind =]
theorem dual_tensorToHomTranspose_apply (r : V ⊗[R] W) (v' : Module.Dual R V)
    (w' : Module.Dual R W) :
    v' (tensorToHomTranspose r w') = pairDualEval v' w' r := by
  rw [tensorToHomTranspose_def, dual_tensorToHom_apply, pairDualEval_tensorSwap]

@[simp]
theorem tensorToHomTranspose_zero : tensorToHomTranspose (0 : V ⊗[R] W) = 0 := by
  simp [tensorToHomTranspose_def]

@[simp]
theorem tensorToHomTranspose_add (r s : V ⊗[R] W) :
    tensorToHomTranspose (r + s) = tensorToHomTranspose r + tensorToHomTranspose s := by
  simp [tensorToHomTranspose_def]

@[simp]
theorem tensorToHomTranspose_neg (r : V ⊗[R] W) :
    tensorToHomTranspose (-r) = -tensorToHomTranspose r := by
  simp [tensorToHomTranspose_def]

@[simp]
theorem tensorToHomTranspose_sub (r s : V ⊗[R] W) :
    tensorToHomTranspose (r - s) = tensorToHomTranspose r - tensorToHomTranspose s := by
  simp [tensorToHomTranspose_def]

@[simp]
theorem tensorToHomTranspose_smul (c : R) (r : V ⊗[R] W) :
    tensorToHomTranspose (c • r) = c • tensorToHomTranspose r := by
  simp [tensorToHomTranspose_def]

end TensorHom

section TensorHomField

variable {K V W A : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup A] [Module K A]

/-- Over any field `K`, the contraction map
`tensorToHom : (V ⊗[K] W) →ₗ[K] (Module.Dual K V →ₗ[K] W)` is injective without
finite-dimensionality assumptions. -/
theorem tensorToHom_injective :
    Function.Injective (tensorToHom : (V ⊗[K] W) →ₗ[K] (Module.Dual K V →ₗ[K] W)) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  refine eq_zero_of_forall_pairDualEval_eq_zero fun α β ↦ ?_
  rw [← dual_tensorToHom_apply, hr, LinearMap.zero_apply, map_zero]

/-- Over any field `K`, `r : A ⊗[K] A` is symmetric if and only if
`tensorToHom r = tensorToHomTranspose r`. -/
theorem isSymmTensor_iff_tensorToHom_eq_transpose (r : A ⊗[K] A) :
    IsSymmTensor r ↔ tensorToHom r = tensorToHomTranspose r := by
  rw [isSymmTensor_iff, tensorToHomTranspose_def]
  exact ⟨fun h ↦ by rw [h], fun h ↦ tensorToHom_injective h.symm⟩

/-- Over any field `K`, `r : A ⊗[K] A` is skew-symmetric if and only if
`tensorToHom r = -tensorToHomTranspose r`. -/
theorem isSkewSymmTensor_iff_tensorToHom_eq_neg_transpose (r : A ⊗[K] A) :
    IsSkewSymmTensor r ↔ tensorToHom r = -tensorToHomTranspose r := by
  rw [isSkewSymmTensor_iff, tensorToHomTranspose_def]
  refine ⟨fun h ↦ ?_, fun h ↦ tensorToHom_injective ?_⟩
  · rw [h, map_neg, neg_neg]
  · rw [map_neg]
    exact (neg_eq_iff_eq_neg.mpr h).symm

end TensorHomField

section TensorHomEquiv

variable (R V W : Type*) [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Canonical `R`-linear isomorphism `∨ : (V →ₗ[R] W) ≃ₗ[R] (Module.Dual R V ⊗[R] W)` for a
finitely generated projective `R`-module `V`. -/
noncomputable def homToDualTensor [Module.Finite R V] [Module.Projective R V] :
    (V →ₗ[R] W) ≃ₗ[R] (Module.Dual R V ⊗[R] W) :=
  (dualTensorHomEquiv R V W).symm

/-- Definitional unfolding of `LeftNovikovAlgebra.homToDualTensor`. -/
theorem homToDualTensor_def [Module.Finite R V] [Module.Projective R V] :
    homToDualTensor R V W = (dualTensorHomEquiv R V W).symm := rfl

variable {R V W}

/-- Dual-basis expansion `homToDualTensor R V W α = ∑ i, b.coord i ⊗ₜ[R] α (b i)` for any finite
basis `b` of `V`. -/
theorem homToDualTensor_eq_sum_basis {ι : Type*} [Fintype ι]
    [Module.Finite R V] [Module.Projective R V]
    (b : Module.Basis ι R V) (α : V →ₗ[R] W) :
    homToDualTensor R V W α = ∑ i : ι, b.coord i ⊗ₜ[R] α (b i) := by
  classical
  apply (dualTensorHomEquiv R V W).injective
  rw [homToDualTensor_def, LinearEquiv.apply_symm_apply]
  refine b.ext fun j ↦ ?_
  simp only [map_sum, dualTensorHomEquiv_tmul, LinearMap.sum_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma tensorToHom_dual_eval_eq_dualTensorHom (t : Module.Dual R V ⊗[R] W) (v : V) :
    tensorToHom t (Module.Dual.eval R V v) = dualTensorHom R V W t v := by
  induction t using TensorProduct.inductionOn with
  | tmul f w => simp
  | add t₁ t₂ ht₁ ht₂ => simp [ht₁, ht₂]

/-- Evaluating `tensorToHom (homToDualTensor R V W α)` at `Module.Dual.eval R V v` recovers
`α v`. -/
@[simp, grind =]
theorem tensorToHom_homToDualTensor_eval [Module.Finite R V] [Module.Projective R V]
    (α : V →ₗ[R] W) (v : V) :
    tensorToHom (homToDualTensor R V W α) (Module.Dual.eval R V v) = α v := by
  rw [tensorToHom_dual_eval_eq_dualTensorHom, homToDualTensor_def]
  exact LinearMap.congr_fun (dualTensorHom_dualTensorHomEquiv_symm α) v

/-- Pairing `homToDualTensor R V W α` with `Module.Dual.eval R V v` and `w'` yields `w' (α v)`. -/
@[simp, grind =]
theorem pairDualEval_eval_homToDualTensor [Module.Finite R V] [Module.Projective R V]
    (α : V →ₗ[R] W) (v : V) (w' : Module.Dual R W) :
    pairDualEval (Module.Dual.eval R V v) w' (homToDualTensor R V W α) = w' (α v) := by
  rw [← dual_tensorToHom_apply, tensorToHom_homToDualTensor_eval]

variable (R V W)

/-- Canonical `R`-linear equivalence `∧ : (V ⊗[R] W) ≃ₗ[R] (Module.Dual R V →ₗ[R] W)` for a
finite free `R`-module `V`, bundling `tensorToHom`. -/
noncomputable def tensorEquivDualHom [Module.Finite R V] [Module.Free R V] :
    (V ⊗[R] W) ≃ₗ[R] (Module.Dual R V →ₗ[R] W) :=
  (TensorProduct.congr (Module.evalEquiv R V) (LinearEquiv.refl R W)).trans
    (dualTensorHomEquiv R (Module.Dual R V) W)

/-- Definitional unfolding of `LeftNovikovAlgebra.tensorEquivDualHom`. -/
theorem tensorEquivDualHom_def [Module.Finite R V] [Module.Free R V] :
    tensorEquivDualHom R V W =
      (TensorProduct.congr (Module.evalEquiv R V) (LinearEquiv.refl R W)).trans
        (dualTensorHomEquiv R (Module.Dual R V) W) := rfl

variable {R V W}

/-- The underlying `R`-linear map of `tensorEquivDualHom R V W` equals `tensorToHom`. -/
@[simp]
theorem tensorEquivDualHom_toLinearMap [Module.Finite R V] [Module.Free R V] :
    (tensorEquivDualHom R V W).toLinearMap = tensorToHom := by
  ext v w f
  simp [tensorEquivDualHom_def]

/-- Pointwise evaluation of `tensorEquivDualHom R V W` coincides with `tensorToHom`. -/
@[simp]
theorem tensorEquivDualHom_apply [Module.Finite R V] [Module.Free R V] (r : V ⊗[R] W) :
    tensorEquivDualHom R V W r = tensorToHom r := by
  rw [← LinearEquiv.coe_toLinearMap, tensorEquivDualHom_toLinearMap]

/-- Inverse relation between `(tensorEquivDualHom R V W).symm` and
`homToDualTensor R (Module.Dual R V) W` via `(Module.evalEquiv R V).symm ⊗ id`. -/
theorem tensorEquivDualHom_symm_eq_map_homToDualTensor [Module.Finite R V] [Module.Free R V]
    (α : Module.Dual R V →ₗ[R] W) :
    (tensorEquivDualHom R V W).symm α =
      TensorProduct.map (Module.evalEquiv R V).symm.toLinearMap LinearMap.id
        (homToDualTensor R (Module.Dual R V) W α) := rfl

/-- **Bai–Guo–Ni transpose duality**: for a finite free `R`-module `V` and `r : V ⊗[R] W`, the
algebraic transpose `(tensorToHom r).dualMap` identified via `(Module.evalEquiv R V).symm` equals
`tensorToHomTranspose r`. -/
theorem evalEquiv_symm_comp_dualMap_tensorToHom [Module.Finite R V] [Module.Free R V]
    (r : V ⊗[R] W) :
    (Module.evalEquiv R V).symm.toLinearMap ∘ₗ (tensorToHom r).dualMap =
      tensorToHomTranspose r := by
  ext w'
  apply (Module.evalEquiv R V).injective
  ext v'
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.evalEquiv_apply,
    Module.Dual.eval_apply, Module.apply_evalEquiv_symm_apply, LinearMap.dualMap_apply,
    dual_tensorToHom_apply, dual_tensorToHomTranspose_apply]

end TensorHomEquiv

/-! ### 3. Seven $3$-tensor leg products and the Novikov Yang–Baxter equation -/

section LegProductsAndNYBE

section LegHelpers

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma tensor_bilin_eq_of_tmul {M : Type*} [AddCommMonoid M]
    (f g : (A ⊗[R] A) → (A ⊗[R] A) → M)
    (hf₁ : ∀ r₁ r₂ s, f (r₁ + r₂) s = f r₁ s + f r₂ s)
    (hf₂ : ∀ r s₁ s₂, f r (s₁ + s₂) = f r s₁ + f r s₂)
    (hg₁ : ∀ r₁ r₂ s, g (r₁ + r₂) s = g r₁ s + g r₂ s)
    (hg₂ : ∀ r s₁ s₂, g r (s₁ + s₂) = g r s₁ + g r s₂)
    (htmul : ∀ x y u v : A, f (x ⊗ₜ[R] y) (u ⊗ₜ[R] v) = g (x ⊗ₜ[R] y) (u ⊗ₜ[R] v))
    (r s : A ⊗[R] A) : f r s = g r s := by
  induction r using TensorProduct.inductionOn with
  | tmul x y =>
    induction s using TensorProduct.inductionOn with
    | tmul u v => exact htmul x y u v
    | add s₁ s₂ h₁ h₂ => rw [hf₂, hg₂, h₁, h₂]
  | add r₁ r₂ h₁ h₂ => rw [hf₁, hg₁, h₁, h₂]

private lemma tripleDualEval_leg_eq (a' b' c' : Module.Dual R A)
    (op : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)))
    (g : (A ⊗[R] A) → (A ⊗[R] A) → R)
    (hg₁ : ∀ r₁ r₂ s, g (r₁ + r₂) s = g r₁ s + g r₂ s)
    (hg₂ : ∀ r s₁ s₂, g r (s₁ + s₂) = g r s₁ + g r s₂)
    (htmul : ∀ x y u v : A,
      tripleDualEval a' b' c' (op (x ⊗ₜ[R] y) (u ⊗ₜ[R] v)) = g (x ⊗ₜ[R] y) (u ⊗ₜ[R] v))
    (r r' : A ⊗[R] A) :
    tripleDualEval a' b' c' (op r r') = g r r' :=
  tensor_bilin_eq_of_tmul (fun x y ↦ tripleDualEval a' b' c' (op x y)) g
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) hg₁ hg₂ htmul r r'

/-- Construct an `R`-bilinear 3-leg tensor operator `(A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] A⊗A⊗A`
from a four-argument multilinear map on `A`. -/
def mkTensorLegOp (F : A → A → A → A → A ⊗[R] (A ⊗[R] A))
    (h1a : ∀ x₁ x₂ y u v, F (x₁ + x₂) y u v = F x₁ y u v + F x₂ y u v)
    (h1s : ∀ (c : R) x y u v, F (c • x) y u v = c • F x y u v)
    (h2a : ∀ x y₁ y₂ u v, F x (y₁ + y₂) u v = F x y₁ u v + F x y₂ u v)
    (h2s : ∀ (c : R) x y u v, F x (c • y) u v = c • F x y u v)
    (h3a : ∀ x y u₁ u₂ v, F x y (u₁ + u₂) v = F x y u₁ v + F x y u₂ v)
    (h3s : ∀ (c : R) x y u v, F x y (c • u) v = c • F x y u v)
    (h4a : ∀ x y u v₁ v₂, F x y u (v₁ + v₂) = F x y u v₁ + F x y u v₂)
    (h4s : ∀ (c : R) x y u v, F x y u (c • v) = c • F x y u v) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y ↦ TensorProduct.lift <| LinearMap.mk₂ R (F x y)
      (h3a x y) (fun c ↦ h3s c x y) (h4a x y) (fun c ↦ h4s c x y))
    (fun x₁ x₂ y ↦ by ext u v; exact h1a x₁ x₂ y u v)
    (fun c x y ↦ by ext u v; exact h1s c x y u v)
    (fun x y₁ y₂ ↦ by ext u v; exact h2a x y₁ y₂ u v)
    (fun c x y ↦ by ext u v; exact h2s c x y u v)

end LegHelpers

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Bilinear $3$-leg product `r₁₂ ∘ r'₁₃` sending `(x ⊗ₜ y, x' ⊗ₜ y')` to
`(x * x') ⊗ₜ (y ⊗ₜ y')`. -/
def legMul1213 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  mkTensorLegOp (fun x y x' y' ↦ (x * x') ⊗ₜ[R] (y ⊗ₜ[R] y'))
    (fun _ _ _ _ _ ↦ by simp [add_mul, TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [smul_mul_assoc, TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul])

/-- Definitional unfolding of `LeftNovikovAlgebra.legMul1213` on pure tensors. -/
theorem legMul1213_def (x y x' y' : A) :
    legMul1213 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = (x * x') ⊗ₜ[R] (y ⊗ₜ[R] y') := rfl

/-- Evaluation of `LeftNovikovAlgebra.legMul1213` on pure tensors. -/
@[simp, grind =]
theorem legMul1213_tmul (x y x' y' : A) :
    legMul1213 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = (x * x') ⊗ₜ[R] (y ⊗ₜ[R] y') := rfl

/-- Dual evaluation of `legMul1213 r r'` via `tensorToHomTranspose`. -/
theorem tripleDualEval_legMul1213 (a' b' c' : Module.Dual R A) (r r' : A ⊗[R] A) :
    tripleDualEval a' b' c' (legMul1213 r r') =
      a' (tensorToHomTranspose r b' * tensorToHomTranspose r' c') :=
  tripleDualEval_leg_eq a' b' c' legMul1213
    (fun s t ↦ a' (tensorToHomTranspose s b' * tensorToHomTranspose t c'))
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_add])
    (fun x y x' y' ↦ by simp [smul_mul_assoc, mul_smul_comm]; ring) r r'

/-- Bilinear $3$-leg product `r₁₂ ∘ r'₂₃` sending `(x ⊗ₜ y, x' ⊗ₜ y')` to
`x ⊗ₜ ((y * x') ⊗ₜ y')`. -/
def legMul1223 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  mkTensorLegOp (fun x y x' y' ↦ x ⊗ₜ[R] ((y * x') ⊗ₜ[R] y'))
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [add_mul, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [smul_mul_assoc, TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul])

/-- Definitional unfolding of `LeftNovikovAlgebra.legMul1223` on pure tensors. -/
theorem legMul1223_def (x y x' y' : A) :
    legMul1223 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = x ⊗ₜ[R] ((y * x') ⊗ₜ[R] y') := rfl

/-- Evaluation of `LeftNovikovAlgebra.legMul1223` on pure tensors. -/
@[simp, grind =]
theorem legMul1223_tmul (x y x' y' : A) :
    legMul1223 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = x ⊗ₜ[R] ((y * x') ⊗ₜ[R] y') := rfl

/-- Dual evaluation of `legMul1223 r r'` via `tensorToHom` and `tensorToHomTranspose`. -/
theorem tripleDualEval_legMul1223 (a' b' c' : Module.Dual R A) (r r' : A ⊗[R] A) :
    tripleDualEval a' b' c' (legMul1223 r r') =
      b' (tensorToHom r a' * tensorToHomTranspose r' c') :=
  tripleDualEval_leg_eq a' b' c' legMul1223
    (fun s t ↦ b' (tensorToHom s a' * tensorToHomTranspose t c'))
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_add])
    (fun x y x' y' ↦ by simp [smul_mul_assoc, mul_smul_comm]; ring) r r'

/-- Bilinear $3$-leg product `r₁₃ ∘ r'₂₃` sending `(x ⊗ₜ y, x' ⊗ₜ y')` to
`x ⊗ₜ (x' ⊗ₜ (y * y'))`. -/
def legMul1323 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  mkTensorLegOp (fun x y x' y' ↦ x ⊗ₜ[R] (x' ⊗ₜ[R] (y * y')))
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [add_mul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [smul_mul_assoc, TensorProduct.tmul_smul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.tmul_smul])

/-- Definitional unfolding of `LeftNovikovAlgebra.legMul1323` on pure tensors. -/
theorem legMul1323_def (x y x' y' : A) :
    legMul1323 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = x ⊗ₜ[R] (x' ⊗ₜ[R] (y * y')) := rfl

/-- Evaluation of `LeftNovikovAlgebra.legMul1323` on pure tensors. -/
@[simp, grind =]
theorem legMul1323_tmul (x y x' y' : A) :
    legMul1323 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = x ⊗ₜ[R] (x' ⊗ₜ[R] (y * y')) := rfl

/-- Dual evaluation of `legMul1323 r r'` via `tensorToHom`. -/
theorem tripleDualEval_legMul1323 (a' b' c' : Module.Dual R A) (r r' : A ⊗[R] A) :
    tripleDualEval a' b' c' (legMul1323 r r') = c' (tensorToHom r a' * tensorToHom r' b') :=
  tripleDualEval_leg_eq a' b' c' legMul1323
    (fun s t ↦ c' (tensorToHom s a' * tensorToHom t b'))
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_add])
    (fun x y x' y' ↦ by simp [smul_mul_assoc, mul_smul_comm]; ring) r r'

/-- Bilinear $3$-leg product `r₁₃ ∘ r'₁₂` sending `(x ⊗ₜ y, x' ⊗ₜ y')` to
`(x * x') ⊗ₜ (y' ⊗ₜ y)`. -/
def legMul1312 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  mkTensorLegOp (fun x y x' y' ↦ (x * x') ⊗ₜ[R] (y' ⊗ₜ[R] y))
    (fun _ _ _ _ _ ↦ by simp [add_mul, TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [smul_mul_assoc, TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul])
    (fun _ _ _ _ _ ↦ by simp [mul_add, TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])

/-- Definitional unfolding of `LeftNovikovAlgebra.legMul1312` on pure tensors. -/
theorem legMul1312_def (x y x' y' : A) :
    legMul1312 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = (x * x') ⊗ₜ[R] (y' ⊗ₜ[R] y) := rfl

/-- Evaluation of `LeftNovikovAlgebra.legMul1312` on pure tensors. -/
@[simp, grind =]
theorem legMul1312_tmul (x y x' y' : A) :
    legMul1312 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = (x * x') ⊗ₜ[R] (y' ⊗ₜ[R] y) := rfl

/-- Dual evaluation of `legMul1312 r r'` via `dualRep (mulRight R)`. -/
theorem tripleDualEval_legMul1312 (a' b' c' : Module.Dual R A) (r r' : A ⊗[R] A) :
    tripleDualEval a' b' c' (legMul1312 r r') =
      -c' (tensorToHom r (dualRep (mulRight R) (tensorToHomTranspose r' b') a')) :=
  tripleDualEval_leg_eq a' b' c' legMul1312
    (fun s t ↦ -c' (tensorToHom s (dualRep (mulRight R) (tensorToHomTranspose t b') a')))
    (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp [map_add]; abel)
    (fun x y x' y' ↦ by simp [LinearMap.flip_apply]; ring) r r'

/-- Bilinear $3$-leg product `r₂₃ ∘ r'₁₃` sending `(x ⊗ₜ y, x' ⊗ₜ y')` to
`x' ⊗ₜ (x ⊗ₜ (y * y'))`. -/
def legMul2313 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  mkTensorLegOp (fun x y x' y' ↦ x' ⊗ₜ[R] (x ⊗ₜ[R] (y * y')))
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [add_mul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [smul_mul_assoc, TensorProduct.tmul_smul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [mul_add, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [mul_smul_comm, TensorProduct.tmul_smul])

/-- Definitional unfolding of `LeftNovikovAlgebra.legMul2313` on pure tensors. -/
theorem legMul2313_def (x y x' y' : A) :
    legMul2313 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = x' ⊗ₜ[R] (x ⊗ₜ[R] (y * y')) := rfl

/-- Evaluation of `LeftNovikovAlgebra.legMul2313` on pure tensors. -/
@[simp, grind =]
theorem legMul2313_tmul (x y x' y' : A) :
    legMul2313 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') = x' ⊗ₜ[R] (x ⊗ₜ[R] (y * y')) := rfl

/-- Dual evaluation of `legMul2313 r r'` via `tensorToHom`. -/
theorem tripleDualEval_legMul2313 (a' b' c' : Module.Dual R A) (r r' : A ⊗[R] A) :
    tripleDualEval a' b' c' (legMul2313 r r') = c' (tensorToHom r b' * tensorToHom r' a') :=
  tripleDualEval_leg_eq a' b' c' legMul2313
    (fun s t ↦ c' (tensorToHom s b' * tensorToHom t a'))
    (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_add])
    (fun x y x' y' ↦ by simp [smul_mul_assoc, mul_smul_comm]) r r'

/-- Bilinear symmetrized $3$-leg product `r₁₂ ⋆ r'₂₃` sending `(x ⊗ₜ y, x' ⊗ₜ y')` to
`x ⊗ₜ (LeftNovikovRing.symmMul y x' ⊗ₜ y')`. -/
def legSymm1223 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  mkTensorLegOp (fun x y x' y' ↦ x ⊗ₜ[R] (LeftNovikovRing.symmMul y x' ⊗ₜ[R] y'))
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by
      simp [LeftNovikovRing.symmMul_add_left, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by
      simp [LeftNovikovRing.symmMul_add_right, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul])

/-- Definitional unfolding of `LeftNovikovAlgebra.legSymm1223` on pure tensors. -/
theorem legSymm1223_def (x y x' y' : A) :
    legSymm1223 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') =
      x ⊗ₜ[R] (LeftNovikovRing.symmMul y x' ⊗ₜ[R] y') := rfl

/-- Evaluation of `LeftNovikovAlgebra.legSymm1223` on pure tensors. -/
@[simp, grind =]
theorem legSymm1223_tmul (x y x' y' : A) :
    legSymm1223 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') =
      x ⊗ₜ[R] (LeftNovikovRing.symmMul y x' ⊗ₜ[R] y') := rfl

/-- Dual evaluation of `legSymm1223 r r'` via `dualRep (mulSymm R)`. -/
theorem tripleDualEval_legSymm1223 (a' b' c' : Module.Dual R A) (r r' : A ⊗[R] A) :
    tripleDualEval a' b' c' (legSymm1223 r r') =
      -c' (tensorToHom r' (dualRep (mulSymm R) (tensorToHom r a') b')) :=
  tripleDualEval_leg_eq a' b' c' legSymm1223
    (fun s t ↦ -c' (tensorToHom t (dualRep (mulSymm R) (tensorToHom s a') b')))
    (fun _ _ _ ↦ by simp [map_add]; abel)
    (fun _ _ _ ↦ by simp; ring)
    (fun x y x' y' ↦ by simp [LeftNovikovRing.symmMul_def]; ring) r r'

/-- Bilinear symmetrized $3$-leg product `r₁₃ ⋆ r'₂₃` sending `(x ⊗ₜ y, x' ⊗ₜ y')` to
`x ⊗ₜ (x' ⊗ₜ LeftNovikovRing.symmMul y y')`. -/
def legSymm1323 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  mkTensorLegOp (fun x y x' y' ↦ x ⊗ₜ[R] (x' ⊗ₜ[R] LeftNovikovRing.symmMul y y'))
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [LeftNovikovRing.symmMul_add_left, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.smul_tmul])
    (fun _ _ _ _ _ ↦ by simp [LeftNovikovRing.symmMul_add_right, TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by simp [TensorProduct.tmul_smul])

/-- Definitional unfolding of `LeftNovikovAlgebra.legSymm1323` on pure tensors. -/
theorem legSymm1323_def (x y x' y' : A) :
    legSymm1323 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') =
      x ⊗ₜ[R] (x' ⊗ₜ[R] LeftNovikovRing.symmMul y y') := rfl

/-- Evaluation of `LeftNovikovAlgebra.legSymm1323` on pure tensors. -/
@[simp, grind =]
theorem legSymm1323_tmul (x y x' y' : A) :
    legSymm1323 (x ⊗ₜ[R] y) (x' ⊗ₜ[R] y') =
      x ⊗ₜ[R] (x' ⊗ₜ[R] LeftNovikovRing.symmMul y y') := rfl

/-- Dual evaluation of `legSymm1323 r r'` via `LeftNovikovRing.symmMul`. -/
theorem tripleDualEval_legSymm1323 (a' b' c' : Module.Dual R A) (r r' : A ⊗[R] A) :
    tripleDualEval a' b' c' (legSymm1323 r r') =
      c' (LeftNovikovRing.symmMul (tensorToHom r a') (tensorToHom r' b')) :=
  tripleDualEval_leg_eq a' b' c' legSymm1323
    (fun s t ↦ c' (LeftNovikovRing.symmMul (tensorToHom s a') (tensorToHom t b')))
    (fun _ _ _ ↦ by simp [LeftNovikovRing.symmMul_add_left])
    (fun _ _ _ ↦ by simp [LeftNovikovRing.symmMul_add_right])
    (fun x y x' y' ↦ by simp; ring) r r'

/-- Leg-flip relation `legMul1312 r r' = tensorSwap23 R A (legMul1213 r r')`. -/
theorem legMul1312_eq_tensorSwap23_legMul1213 (r r' : A ⊗[R] A) :
    legMul1312 r r' = tensorSwap23 R A (legMul1213 r r') :=
  tensor_bilin_eq_of_tmul (fun s t ↦ legMul1312 s t)
    (fun s t ↦ tensorSwap23 R A (legMul1213 s t))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) r r'

/-- Leg-flip relation `legMul2313 r r' = tensorSwap12 R A (legMul1323 r r')`. -/
theorem legMul2313_eq_tensorSwap12_legMul1323 (r r' : A ⊗[R] A) :
    legMul2313 r r' = tensorSwap12 R A (legMul1323 r r') :=
  tensor_bilin_eq_of_tmul (fun s t ↦ legMul2313 s t)
    (fun s t ↦ tensorSwap12 R A (legMul1323 s t))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) r r'

/-- Decomposition `legSymm1323 r r = legMul1323 r r + legMul2313 r r`. -/
theorem legSymm1323_self_eq_add (r : A ⊗[R] A) :
    legSymm1323 r r = legMul1323 r r + legMul2313 r r := by
  have h : ∀ s t : A ⊗[R] A, legSymm1323 s t = legMul1323 s t + legMul2313 t s :=
    tensor_bilin_eq_of_tmul (fun s t ↦ legSymm1323 s t)
      (fun s t ↦ legMul1323 s t + legMul2313 t s)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp; abel)
      (fun x y x' y' ↦ by
        simp [LeftNovikovRing.symmMul_def, TensorProduct.tmul_add])
  exact h r r

/-- **Novikov Yang–Baxter $3$-tensor** `r ⋄ r = r₁₃ ∘ r₂₃ + r₁₂ ⋆ r₂₃ + r₁₃ ∘ r₁₂`. -/
def nybeTensor (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  legMul1323 r r + legSymm1223 r r + legMul1312 r r

/-- Definitional unfolding of `LeftNovikovAlgebra.nybeTensor`. -/
theorem nybeTensor_def (r : A ⊗[R] A) :
    nybeTensor r = legMul1323 r r + legSymm1223 r r + legMul1312 r r := rfl

/-- The Novikov Yang–Baxter $3$-tensor of `0` vanishes. -/
@[simp, grind =]
theorem nybeTensor_zero : nybeTensor (0 : A ⊗[R] A) = 0 := by
  simp [nybeTensor_def]

/-- Quadratic scaling `nybeTensor (c • r) = (c * c) • nybeTensor r`. -/
theorem nybeTensor_smul (c : R) (r : A ⊗[R] A) :
    nybeTensor (c • r) = (c * c) • nybeTensor r := by
  simp [nybeTensor_def, smul_add, mul_smul]

/-- Negating `r` leaves `nybeTensor` unchanged. -/
@[simp, grind =]
theorem nybeTensor_neg (r : A ⊗[R] A) : nybeTensor (-r) = nybeTensor r := by
  simp [nybeTensor_def]

/-- Factorized dual pairing of `nybeTensor r` against `a'`, `b'`, `c'` in terms of `tensorToHom`
and `tensorToHomTranspose`. -/
theorem tripleDualEval_nybeTensor (a' b' c' : Module.Dual R A) (r : A ⊗[R] A) :
    tripleDualEval a' b' c' (nybeTensor r) =
      c' (tensorToHom r a' * tensorToHom r b' -
        tensorToHom r (dualRep (mulSymm R) (tensorToHom r a') b' +
          dualRep (mulRight R) (tensorToHomTranspose r b') a')) := by
  rw [nybeTensor_def, map_add, map_add, tripleDualEval_legMul1323, tripleDualEval_legSymm1223,
    tripleDualEval_legMul1312]
  simp only [map_sub, map_add]
  ring

private lemma pairLeft_nybeTensor_eq (a' b' : Module.Dual R A) (r : A ⊗[R] A) :
    ((TensorProduct.lid R A).toLinearMap ∘ₗ
        TensorProduct.map (pairDualEval a' b') LinearMap.id ∘ₗ
        (TensorProduct.assoc R A A A).symm.toLinearMap) (nybeTensor r) =
      tensorToHom r a' * tensorToHom r b' -
        tensorToHom r (dualRep (mulSymm R) (tensorToHom r a') b' +
          dualRep (mulRight R) (tensorToHomTranspose r b') a') := by
  let L : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] A :=
    (TensorProduct.lid R A).toLinearMap ∘ₗ
      TensorProduct.map (pairDualEval a' b') LinearMap.id ∘ₗ
      (TensorProduct.assoc R A A A).symm.toLinearMap
  have h1323 : ∀ s t : A ⊗[R] A, L (legMul1323 s t) = tensorToHom s a' * tensorToHom t b' :=
    tensor_bilin_eq_of_tmul (fun s t ↦ L (legMul1323 s t))
      (fun s t ↦ tensorToHom s a' * tensorToHom t b')
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_add])
      (fun x y x' y' ↦ by
        simp [L, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm])
  have h1223 : ∀ s t : A ⊗[R] A,
      L (legSymm1223 s t) = -tensorToHom t (dualRep (mulSymm R) (tensorToHom s a') b') :=
    tensor_bilin_eq_of_tmul (fun s t ↦ L (legSymm1223 s t))
      (fun s t ↦ -tensorToHom t (dualRep (mulSymm R) (tensorToHom s a') b'))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp [map_add]; abel) (fun _ _ _ ↦ by simp; abel)
      (fun x y x' y' ↦ by
        simp only [L, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
          TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, pairDualEval_tmul,
          LinearMap.id_coe, id_eq, TensorProduct.lid_tmul, legSymm1223_tmul,
          LeftNovikovRing.symmMul_def, map_add, tensorToHom_tmul_apply, map_smul,
          LinearMap.smul_apply, dualRep_apply, mulSymm_apply, smul_smul]
        rw [← neg_smul]
        exact congrArg (· • y') (by ring))
  have h1312 : ∀ s t : A ⊗[R] A,
      L (legMul1312 s t) =
        -tensorToHom s (dualRep (mulRight R) (tensorToHomTranspose t b') a') :=
    tensor_bilin_eq_of_tmul (fun s t ↦ L (legMul1312 s t))
      (fun s t ↦ -tensorToHom s (dualRep (mulRight R) (tensorToHomTranspose t b') a'))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [map_add]; abel)
      (fun x y x' y' ↦ by
        simp [L, LinearMap.flip_apply, smul_smul, mul_comm])
  change L (nybeTensor r) = _
  rw [nybeTensor_def, map_add, map_add, h1323 r r, h1223 r r, h1312 r r, map_add]
  abel

/-- Predicate asserting that `r : A ⊗[R] A` solves the **Novikov Yang–Baxter equation (NYBE)**
`nybeTensor r = 0`. -/
def IsNYBESolution (r : A ⊗[R] A) : Prop :=
  nybeTensor r = 0

/-- Definitional unfolding of `LeftNovikovAlgebra.IsNYBESolution`. -/
theorem isNYBESolution_def (r : A ⊗[R] A) : IsNYBESolution r = (nybeTensor r = 0) := rfl

/-- Characterization of `LeftNovikovAlgebra.IsNYBESolution` via vanishing of `nybeTensor r`. -/
@[simp, grind =]
theorem isNYBESolution_iff {r : A ⊗[R] A} : IsNYBESolution r ↔ nybeTensor r = 0 := Iff.rfl

/-- The zero $2$-tensor solves NYBE. -/
theorem isNYBESolution_zero : IsNYBESolution (0 : A ⊗[R] A) := by simp

/-- Scalar multiples of a NYBE solution are NYBE solutions. -/
theorem IsNYBESolution.smul (c : R) {r : A ⊗[R] A} (hr : IsNYBESolution r) :
    IsNYBESolution (c • r) := by
  rw [isNYBESolution_iff, nybeTensor_smul, hr, smul_zero]

/-- Negation preserves and reflects NYBE solutions. -/
@[grind =]
theorem isNYBESolution_neg_iff {r : A ⊗[R] A} : IsNYBESolution (-r) ↔ IsNYBESolution r := by
  simp [isNYBESolution_iff]

/-- Over a field, nonzero scalar multiplication preserves and reflects NYBE solutions. -/
theorem isNYBESolution_smul_iff {K M : Type*} [Field K] [NonUnitalNonAssocRing M] [Module K M]
    [SMulCommClass K M M] [IsScalarTower K M M] {c : K} (hc : c ≠ 0) (r : M ⊗[K] M) :
    IsNYBESolution (c • r) ↔ IsNYBESolution r := by
  rw [isNYBESolution_iff, isNYBESolution_iff, nybeTensor_smul, smul_eq_zero]
  simp [mul_ne_zero hc hc]

/-- Every NYBE solution `r` satisfies the contraction identity
`tensorToHom r a' * tensorToHom r b' = tensorToHom r (dualRep (mulSymm R) (tensorToHom r a') b' +
dualRep (mulRight R) (tensorToHomTranspose r b') a')`. -/
theorem IsNYBESolution.tensorToHom_mul_eq {r : A ⊗[R] A} (hr : IsNYBESolution r)
    (a' b' : Module.Dual R A) :
    tensorToHom r a' * tensorToHom r b' =
      tensorToHom r (dualRep (mulSymm R) (tensorToHom r a') b' +
        dualRep (mulRight R) (tensorToHomTranspose r b') a') := by
  have h0 := pairLeft_nybeTensor_eq a' b' r
  rw [isNYBESolution_iff.mp hr, map_zero] at h0
  exact sub_eq_zero.mp h0.symm

/-- **Hong–Bai–Guo NYBE–operator equivalence (general $r$-matrix)**: over any field `K` (without
finite-dimensionality assumptions), `r : M ⊗[K] M` solves NYBE if and only if
`tensorToHom r a' * tensorToHom r b' = tensorToHom r (dualRep (mulSymm K) (tensorToHom r a') b' +
dualRep (mulRight K) (tensorToHomTranspose r b') a')` for all `a', b' : Module.Dual K M`. -/
theorem isNYBESolution_iff_tensorToHom {K M : Type*} [Field K] [NonUnitalNonAssocRing M]
    [Module K M] [SMulCommClass K M M] [IsScalarTower K M M] (r : M ⊗[K] M) :
    IsNYBESolution r ↔
      ∀ a' b' : Module.Dual K M,
        tensorToHom r a' * tensorToHom r b' =
          tensorToHom r (dualRep (mulSymm K) (tensorToHom r a') b' +
            dualRep (mulRight K) (tensorToHomTranspose r b') a') := by
  refine ⟨fun hr ↦ hr.tensorToHom_mul_eq, fun h ↦ ?_⟩
  rw [isNYBESolution_iff]
  refine eq_zero_of_forall_tripleDualEval_eq_zero fun a' b' c' ↦ ?_
  rw [tripleDualEval_nybeTensor, h a' b', sub_self, map_zero]

/-- **Hong–Bai–Guo NYBE–$\mathcal{O}$-operator equivalence (skew-symmetric case)**: over any
field `K` (without finite-dimensionality assumptions), a skew-symmetric $2$-tensor `r : M ⊗[K] M`
solves NYBE if and only if `tensorToHom r : Module.Dual K M →ₗ[K] M` is a pure bimodule
$\mathcal{O}$-operator associated to `(dualRep (mulSymm K), -dualRep (mulRight K))`. -/
theorem isNYBESolution_iff_isBimoduleOOperator {K M : Type*} [Field K] [NonUnitalNonAssocRing M]
    [Module K M] [SMulCommClass K M M] [IsScalarTower K M M] {r : M ⊗[K] M}
    (hskew : IsSkewSymmTensor r) :
    IsNYBESolution r ↔
      IsBimoduleOOperator (dualRep (mulSymm K (A := M))) (-dualRep (mulRight K (A := M)))
        (tensorToHom r) := by
  have ht : tensorToHomTranspose r = -tensorToHom r := by
    have h := (isSkewSymmTensor_iff_tensorToHom_eq_neg_transpose r).mp hskew
    exact neg_eq_iff_eq_neg.mp h.symm
  rw [isNYBESolution_iff_tensorToHom, isBimoduleOOperator_iff]
  refine forall₂_congr fun a' b' ↦ ?_
  simp [ht]

end LegProductsAndNYBE

/-! ### 4. Invariant $2$-tensors, coboundary $\Delta_r$, dual product, and GNYBES -/

section CoboundaryAndDualMul

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- Coboundary $1$-cochain map `Δ_r : A →ₗ[R] (A ⊗[R] A)` defined by
`Δ_r(a) = (L_A(a) ⊗ id + id ⊗ L_{A, ⋆}(a)) r`. -/
def novikovCoboundary (r : A ⊗[R] A) : A →ₗ[R] (A ⊗[R] A) where
  toFun a :=
    TensorProduct.map (mulLeft R a) LinearMap.id r +
      TensorProduct.map LinearMap.id (mulSymm R a) r
  map_add' a b := by
    simp only [map_add, TensorProduct.map_add_left, TensorProduct.map_add_right,
      LinearMap.add_apply]
    abel
  map_smul' c a := by
    simp only [map_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
      LinearMap.smul_apply, smul_add, RingHom.id_apply]

/-- Definitional unfolding of `LeftNovikovAlgebra.novikovCoboundary`. -/
theorem novikovCoboundary_def (r : A ⊗[R] A) (a : A) :
    novikovCoboundary r a =
      TensorProduct.map (mulLeft R a) LinearMap.id r +
        TensorProduct.map LinearMap.id (mulSymm R a) r := rfl

/-- Evaluation of `LeftNovikovAlgebra.novikovCoboundary` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =]
theorem novikovCoboundary_tmul (x y a : A) :
    novikovCoboundary (x ⊗ₜ[R] y) a =
      (a * x) ⊗ₜ[R] y + x ⊗ₜ[R] LeftNovikovRing.symmMul a y := rfl

/-- Pairing `novikovCoboundary r x` against `a' ⊗ b'` in terms of `tensorToHom` and
`tensorToHomTranspose`. -/
theorem pairDualEval_novikovCoboundary (a' b' : Module.Dual R A) (r : A ⊗[R] A) (x : A) :
    pairDualEval a' b' (novikovCoboundary r x) =
      a' (x * tensorToHomTranspose r b') + b' (LeftNovikovRing.symmMul x (tensorToHom r a')) := by
  induction r using TensorProduct.inductionOn with
  | tmul u v =>
    simp [mul_smul_comm]
    ring
  | add r₁ r₂ hr₁ hr₂ =>
    have hadd : novikovCoboundary (r₁ + r₂) x =
        novikovCoboundary r₁ x + novikovCoboundary r₂ x := by
      simp only [novikovCoboundary_def, map_add]; abel
    rw [hadd, map_add, hr₁, hr₂, tensorToHomTranspose_add, LinearMap.add_apply, mul_add, map_add]
    have hsum : (tensorToHom (r₁ + r₂)) a' = (tensorToHom r₁) a' + (tensorToHom r₂) a' := by
      simp
    rw [hsum, LeftNovikovRing.symmMul_add_right, map_add]
    ring

/-- A $2$-tensor `s : A ⊗[R] A` is *invariant* if `novikovCoboundary s x = 0` for all `x : A`. -/
def IsInvariantTensor (s : A ⊗[R] A) : Prop :=
  ∀ x : A, novikovCoboundary s x = 0

/-- Definitional unfolding of `LeftNovikovAlgebra.IsInvariantTensor`. -/
theorem isInvariantTensor_def (s : A ⊗[R] A) :
    IsInvariantTensor s = ∀ x : A, novikovCoboundary s x = 0 := rfl

/-- Characterization of `LeftNovikovAlgebra.IsInvariantTensor` via vanishing of
`novikovCoboundary s x`. -/
@[simp, grind =]
theorem isInvariantTensor_iff {s : A ⊗[R] A} :
    IsInvariantTensor s ↔ ∀ x : A, novikovCoboundary s x = 0 := Iff.rfl

/-- The zero $2$-tensor is invariant. -/
theorem isInvariantTensor_zero : IsInvariantTensor (0 : A ⊗[R] A) := fun x ↦ by
  simp [novikovCoboundary_def]

/-- Sums of invariant $2$-tensors are invariant. -/
theorem IsInvariantTensor.add {s₁ s₂ : A ⊗[R] A} (h₁ : IsInvariantTensor s₁)
    (h₂ : IsInvariantTensor s₂) : IsInvariantTensor (s₁ + s₂) := fun x ↦ by
  have hx1 := h₁ x; have hx2 := h₂ x
  simp only [novikovCoboundary_def, map_add] at hx1 hx2 ⊢
  rw [add_add_add_comm, hx1, hx2, add_zero]

/-- Negation preserves invariant $2$-tensors. -/
theorem IsInvariantTensor.neg {s : A ⊗[R] A} (h : IsInvariantTensor s) :
    IsInvariantTensor (-s) := fun x ↦ by
  have hx := h x
  simp only [novikovCoboundary_def, map_neg] at hx ⊢
  rw [← neg_add, hx, neg_zero]

/-- Scalar multiplication preserves invariant $2$-tensors. -/
theorem IsInvariantTensor.smul (c : R) {s : A ⊗[R] A} (h : IsInvariantTensor s) :
    IsInvariantTensor (c • s) := fun x ↦ by
  have hx := h x
  simp only [novikovCoboundary_def, map_smul] at hx ⊢
  rw [← smul_add, hx, smul_zero]

/-- Dual multiplication `a' ∘_Δ b'` on `Module.Dual R A` induced by `novikovCoboundary r`. -/
noncomputable def coboundaryDualMul (r : A ⊗[R] A) (a' b' : Module.Dual R A) :
    Module.Dual R A where
  toFun x := pairDualEval a' b' (novikovCoboundary r x)
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, RingHom.id_apply]

/-- Definitional unfolding of `LeftNovikovAlgebra.coboundaryDualMul`. -/
theorem coboundaryDualMul_def (r : A ⊗[R] A) (a' b' : Module.Dual R A) (x : A) :
    coboundaryDualMul r a' b' x = pairDualEval a' b' (novikovCoboundary r x) := rfl

/-- Evaluation of `LeftNovikovAlgebra.coboundaryDualMul r a' b'` at `x : A`. -/
@[simp, grind =]
theorem coboundaryDualMul_apply (r : A ⊗[R] A) (a' b' : Module.Dual R A) (x : A) :
    coboundaryDualMul r a' b' x = pairDualEval a' b' (novikovCoboundary r x) := rfl

/-- Universal operator identity for the coboundary dual product over any commutative ring `R`:
`coboundaryDualMul r a' b' = -(dualRep (mulSymm R) (tensorToHom r a') b' +
dualRep (mulRight R) (tensorToHomTranspose r b') a')`. -/
theorem coboundaryDualMul_eq (r : A ⊗[R] A) (a' b' : Module.Dual R A) :
    coboundaryDualMul r a' b' =
      -(dualRep (mulSymm R) (tensorToHom r a') b' +
        dualRep (mulRight R) (tensorToHomTranspose r b') a') := by
  ext x
  rw [coboundaryDualMul_apply, pairDualEval_novikovCoboundary]
  simp [LeftNovikovRing.symmMul_comm x (tensorToHom r a'), LeftNovikovRing.symmMul_def]

/-- Over any field `K`, an invariant symmetric $2$-tensor `s : M ⊗[K] M` induces a
coadjoint-to-adjoint `M`-bimodule homomorphism `tensorToHom s : Module.Dual K M →ₗ[K] M`. -/
theorem isInvariantTensor_iff_isBimoduleHom {K M : Type*} [Field K] [NonUnitalNonAssocRing M]
    [Module K M] [SMulCommClass K M M] [IsScalarTower K M M] {s : M ⊗[K] M}
    (hsymm : IsSymmTensor s) :
    IsInvariantTensor s ↔
      IsBimoduleHom (dualRep (mulSymm K (A := M))) (-dualRep (mulRight K (A := M)))
        (mulLeft K (A := M)) (mulRight K (A := M)) (tensorToHom s) := by
  have hsym : ∀ a' b' : Module.Dual K M, a' (tensorToHom s b') = b' (tensorToHom s a') := by
    intro a' b'
    rw [dual_tensorToHom_apply, dual_tensorToHom_apply, ← pairDualEval_tensorSwap,
      isSymmTensor_iff.mp hsymm]
  have hs : tensorToHomTranspose s = tensorToHom s :=
    ((isSymmTensor_iff_tensorToHom_eq_transpose s).mp hsymm).symm
  have hp : ∀ x : M, ∀ a' b' : Module.Dual K M,
      pairDualEval a' b' (novikovCoboundary s x) =
        a' (x * tensorToHom s b') - a' (tensorToHom s (dualRep (mulSymm K) x b')) := by
    intro x a' b'
    rw [pairDualEval_novikovCoboundary, hs, LeftNovikovRing.symmMul_comm x]
    have h1 : a' (tensorToHom s (dualRep (mulSymm K) x b')) =
        -b' (LeftNovikovRing.symmMul (tensorToHom s a') x) := by
      rw [hsym, dualRep_apply, mulSymm_apply_eq_symmMul, LeftNovikovRing.symmMul_comm]
    rw [h1, sub_neg_eq_add]
  rw [isInvariantTensor_iff, isBimoduleHom_iff]
  constructor
  · intro hinv
    have hL : ∀ x b',
        tensorToHom s (dualRep (mulSymm K) x b') = mulLeft K x (tensorToHom s b') := by
      intro x b'
      rw [← sub_eq_zero]
      refine (Module.forall_dual_apply_eq_zero_iff K (V := M) _).mp fun a' ↦ ?_
      have h0 := congrArg (pairDualEval a' b') (hinv x)
      rw [hp, map_zero, sub_eq_zero] at h0
      rw [map_sub, LinearMap.mul_apply', h0, sub_self]
    refine ⟨hL, fun x a' ↦ ?_⟩
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff K (V := M) _).mp fun b' ↦ ?_
    have h0 := congrArg (pairDualEval a' b') (hinv x)
    rw [pairDualEval_novikovCoboundary, hs, map_zero, LeftNovikovRing.symmMul_def, map_add] at h0
    have hLA : b' (tensorToHom s (dualRep (mulLeft K) x a')) = -a' (x * tensorToHom s b') := by
      rw [hsym, dualRep_apply, LinearMap.mul_apply']
    have hL_a := congrArg b' (hL x a')
    simp only [LinearMap.mul_apply'] at hL_a
    have hop : (-dualRep (mulRight K)) x a' =
        dualRep (mulLeft K) x a' - dualRep (mulSymm K) x a' := by
      rw [mulSymm_def, dualRep_add]
      simp [sub_eq_add_neg, add_comm]
    rw [map_sub, hop, map_sub, map_sub, hLA, hL_a]
    change -a' (x * tensorToHom s b') - b' (x * tensorToHom s a') - b' (tensorToHom s a' * x) = 0
    have h0neg : -(a' (x * tensorToHom s b') + (b' (x * tensorToHom s a') +
        b' (tensorToHom s a' * x))) = 0 := neg_eq_zero.mpr h0
    rw [← h0neg]; ring
  · intro hhom x
    refine eq_zero_of_forall_pairDualEval_eq_zero fun a' b' ↦ ?_
    rw [hp, hhom.1 x b', LinearMap.mul_apply', sub_self]

end CoboundaryAndDualMul

/-- **Coboundary dual algebra `(A^*, ∘_Δ)`**: data-only carrier wrapping `Module.Dual R A` with
product `x * y = ⟨coboundaryDualMul r x.val y.val⟩`. -/
@[ext]
structure CoboundaryDualAlg {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (r : A ⊗[R] A) where
  /-- Underlying dual functional in `Module.Dual R A`. -/
  val : Module.Dual R A

namespace CoboundaryDualAlg

section Basic

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] {r : A ⊗[R] A}

/-- Zero element of `CoboundaryDualAlg r`. -/
instance instZero : Zero (CoboundaryDualAlg r) := ⟨⟨0⟩⟩

/-- Inhabited instance on `CoboundaryDualAlg r` given by `0`. -/
instance instInhabited : Inhabited (CoboundaryDualAlg r) := ⟨0⟩

/-- Addition on `CoboundaryDualAlg r` inherited from `Module.Dual R A`. -/
instance instAdd : Add (CoboundaryDualAlg r) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `CoboundaryDualAlg r` inherited from `Module.Dual R A`. -/
instance instNeg : Neg (CoboundaryDualAlg r) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `CoboundaryDualAlg r` inherited from `Module.Dual R A`. -/
instance instSub : Sub (CoboundaryDualAlg r) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar action on `CoboundaryDualAlg r` inherited from `Module.Dual R A`. -/
instance instSMul {S : Type*} [SMul S (Module.Dual R A)] : SMul S (CoboundaryDualAlg r) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Coboundary dual multiplication `x * y = ⟨coboundaryDualMul r x.val y.val⟩`. -/
noncomputable instance instMul : Mul (CoboundaryDualAlg r) :=
  ⟨fun x y ↦ ⟨coboundaryDualMul r x.val y.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : CoboundaryDualAlg r).val = 0 := rfl

@[simp, grind =] theorem add_val (x y : CoboundaryDualAlg r) :
    (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem neg_val (x : CoboundaryDualAlg r) : (-x).val = -x.val := rfl

@[simp, grind =] theorem sub_val (x y : CoboundaryDualAlg r) :
    (x - y).val = x.val - y.val := rfl

@[simp, grind =] theorem smul_val {S : Type*} [SMul S (Module.Dual R A)] (s : S)
    (x : CoboundaryDualAlg r) : (s • x).val = s • x.val := rfl

@[simp, grind =] theorem mul_val (x y : CoboundaryDualAlg r) :
    (x * y).val = coboundaryDualMul r x.val y.val := rfl

/-- Additive commutative group structure on `CoboundaryDualAlg r`. -/
instance instAddCommGroup : AddCommGroup (CoboundaryDualAlg r) :=
  Function.Injective.addCommGroup val (fun _ _ ↦ CoboundaryDualAlg.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `CoboundaryDualAlg r`. -/
instance instModule : Module R (CoboundaryDualAlg r) :=
  Function.Injective.module R ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ CoboundaryDualAlg.ext) (fun _ _ ↦ rfl)

/-- Distributive non-unital nonassociative ring structure on `CoboundaryDualAlg r`. -/
noncomputable instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (CoboundaryDualAlg r) where
  left_distrib x y z := CoboundaryDualAlg.ext <| by
    ext a
    simp only [mul_val, add_val, coboundaryDualMul_apply]
    have h : pairDualEval x.val (y.val + z.val) =
        pairDualEval x.val y.val + pairDualEval x.val z.val := by
      ext u v; simp [mul_add]
    exact congrArg (· (novikovCoboundary r a)) h
  right_distrib x y z := CoboundaryDualAlg.ext <| by
    ext a
    simp only [mul_val, add_val, coboundaryDualMul_apply]
    have h : pairDualEval (x.val + y.val) z.val =
        pairDualEval x.val z.val + pairDualEval y.val z.val := by
      ext u v; simp [add_mul]
    exact congrArg (· (novikovCoboundary r a)) h
  zero_mul x := CoboundaryDualAlg.ext <| by
    ext a
    simp only [mul_val, zero_val, coboundaryDualMul_apply, LinearMap.zero_apply]
    have h : pairDualEval (0 : Module.Dual R A) x.val = 0 := by ext u v; simp
    exact congrArg (· (novikovCoboundary r a)) h
  mul_zero x := CoboundaryDualAlg.ext <| by
    ext a
    simp only [mul_val, zero_val, coboundaryDualMul_apply, LinearMap.zero_apply]
    have h : pairDualEval x.val (0 : Module.Dual R A) = 0 := by ext u v; simp
    exact congrArg (· (novikovCoboundary r a)) h

/-- Scalar-tower compatibility `(c • x) * y = c • (x * y)` on `CoboundaryDualAlg r`. -/
instance instIsScalarTower : IsScalarTower R (CoboundaryDualAlg r) (CoboundaryDualAlg r) where
  smul_assoc c x y := CoboundaryDualAlg.ext <| by
    ext a
    simp only [mul_val, smul_val, coboundaryDualMul_apply, LinearMap.smul_apply, smul_eq_mul]
    have h : pairDualEval (c • x.val) y.val = c • pairDualEval x.val y.val := by
      ext u v; simp [mul_assoc]
    exact congrArg (· (novikovCoboundary r a)) h

/-- Scalar-commutativity `c • (x * y) = x * (c • y)` on `CoboundaryDualAlg r`. -/
instance instSMulCommClass : SMulCommClass R (CoboundaryDualAlg r) (CoboundaryDualAlg r) where
  smul_comm c x y := CoboundaryDualAlg.ext <| by
    ext a
    simp only [mul_val, smul_val, coboundaryDualMul_apply, LinearMap.smul_apply, smul_eq_mul]
    have h : pairDualEval x.val (c • y.val) = c • pairDualEval x.val y.val := by
      ext u v; simp; ring
    exact (congrArg (· (novikovCoboundary r a)) h).symm

end Basic

end CoboundaryDualAlg

section GNYBES

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A]

/-- First generalized Novikov Yang–Baxter $3$-tensor `G₁(r; a)` from `[HBG]`. -/
def gnybeTensor1 (r : A ⊗[R] A) (a : A) : A ⊗[R] (A ⊗[R] A) :=
  let rTau := tensorSwap R A A r
  let rSym := r + rTau
  let inner12 := legMul1213 rTau r + legMul1223 r r + legSymm1323 r r
  let t1 := TensorProduct.map (mulLeft R a) LinearMap.id inner12 -
    TensorProduct.map LinearMap.id (TensorProduct.map (mulLeft R a) LinearMap.id) inner12
  let t2 := legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) rSym) r
  let t3 := legMul1312 (TensorProduct.map (mulLeft R a) LinearMap.id r) rSym
  let s12 := legMul1312 r r + legSymm1223 r r
  let inner3 := legMul2313 r r - legMul1323 r r - (s12 - tensorSwap12 R A s12)
  let t4 := TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (mulSymm R a)) inner3
  t1 + (t2 - t3) + t4

/-- Definitional unfolding of `LeftNovikovAlgebra.gnybeTensor1`. -/
theorem gnybeTensor1_def (r : A ⊗[R] A) (a : A) :
    gnybeTensor1 r a =
      (TensorProduct.map (mulLeft R a) LinearMap.id
          (legMul1213 (tensorSwap R A A r) r + legMul1223 r r + legSymm1323 r r) -
        TensorProduct.map LinearMap.id (TensorProduct.map (mulLeft R a) LinearMap.id)
          (legMul1213 (tensorSwap R A A r) r + legMul1223 r r + legSymm1323 r r)) +
        (legMul1223 (TensorProduct.map LinearMap.id (mulLeft R a) (r + tensorSwap R A A r)) r -
          legMul1312 (TensorProduct.map (mulLeft R a) LinearMap.id r) (r + tensorSwap R A A r)) +
        TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (mulSymm R a))
          (legMul2313 r r - legMul1323 r r -
            ((legMul1312 r r + legSymm1223 r r) -
              tensorSwap12 R A (legMul1312 r r + legSymm1223 r r))) := rfl

/-- Second generalized Novikov Yang–Baxter $3$-tensor `G₂(r; a)` from `[HBG]`. -/
def gnybeTensor2 (r : A ⊗[R] A) (a : A) : A ⊗[R] (A ⊗[R] A) :=
  let u := TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (mulSymm R a))
    (legMul1323 r (tensorSwap R A A r) - legSymm1223 r r - legMul1312 r r)
  u - tensorSwap23 R A u

/-- Definitional unfolding of `LeftNovikovAlgebra.gnybeTensor2`. -/
theorem gnybeTensor2_def (r : A ⊗[R] A) (a : A) :
    gnybeTensor2 r a =
      let u := TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (mulSymm R a))
        (legMul1323 r (tensorSwap R A A r) - legSymm1223 r r - legMul1312 r r)
      u - tensorSwap23 R A u := rfl

/-- Predicate asserting that `r : A ⊗[R] A` solves the **generalized Novikov Yang–Baxter
equations (GNYBES)**: `G₁(r; a) = 0` and `G₂(r; a) = 0` for all `a : A`. -/
def IsGNYBESolution (r : A ⊗[R] A) : Prop :=
  (∀ a : A, gnybeTensor1 r a = 0) ∧ (∀ a : A, gnybeTensor2 r a = 0)

/-- Definitional unfolding of `LeftNovikovAlgebra.IsGNYBESolution`. -/
theorem isGNYBESolution_def (r : A ⊗[R] A) :
    IsGNYBESolution r = ((∀ a : A, gnybeTensor1 r a = 0) ∧ (∀ a : A, gnybeTensor2 r a = 0)) := rfl

/-- Characterization of `LeftNovikovAlgebra.IsGNYBESolution`. -/
@[simp, grind =]
theorem isGNYBESolution_iff {r : A ⊗[R] A} :
    IsGNYBESolution r ↔ (∀ a : A, gnybeTensor1 r a = 0) ∧ (∀ a : A, gnybeTensor2 r a = 0) :=
  Iff.rfl

/-- The zero $2$-tensor is a solution of GNYBES. -/
theorem isGNYBESolution_zero : IsGNYBESolution (0 : A ⊗[R] A) := by
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · simp [gnybeTensor1_def]
  · simp [gnybeTensor2_def]

end GNYBES

end LeftNovikovAlgebra


