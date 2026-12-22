module

public import Mathlib.RingTheory.AdjoinRoot

/-!
# External Tensor Products and Structure-Constant Multiplications on `Finsupp`

This module develops the bundled $R$-bilinear external tensor product
`Finsupp.externalTensor : (I →₀ R) →ₗ[R] (J →₀ R) →ₗ[R] (I × J →₀ R)` wrapping Mathlib's canonical
linear isomorphism `finsuppTensorFinsupp'`, together with arbitrary-index basis-table bilinear
multiplications `Finsupp.basisTableMul` and finite-index scalar structure-constant multiplications
`Finsupp.structureConstMul` over any commutative semiring $R$.

We prove full tensor-product intertwining identities with `finsuppTensorFinsupp'`,
`TensorProduct.map₂`, and `TensorProduct.map`, deduce preservation of commutativity, associativity,
and two-sided multiplicative identity elements (`Finsupp.IsTwoSidedUnit`) under Cartesian products,
establish coordinate realization (`Finsupp.basisStructureConst`) for arbitrary non-unital
non-associative $R$-algebras equipped with a `Module.Basis`, bridge the $2$-dimensional quadratic
structure-constant tensor `Finsupp.quadraticStructureConst q` to the power basis of
`AdjoinRoot (X ^ 2 - C q)` over a nontrivial commutative ring, and verify non-existence of two-sided
units for the zero multiplication over `[Nontrivial R] [Nonempty I]`.

## Main declarations

- `Finsupp.externalTensor`, `Finsupp.externalTensor_apply`, `Finsupp.externalTensor_single`,
  `Finsupp.finsuppTensorFinsupp'_symm_externalTensor`:
  bundled $R$-bilinear external tensor product on `(I →₀ R) × (J →₀ R) → (I × J →₀ R)` and its
  coordinate, singleton, and inverse-tensor laws.
- `Finsupp.basisTableMul`, `Finsupp.prodBasisTable`, `Finsupp.structureConstMul`,
  `Finsupp.prodStructureConst`:
  $R$-bilinear multiplications on `I →₀ R` from arbitrary-index basis tables and finite-index
  three-point structure-constant tensors, together with their Cartesian product operations.
- `Finsupp.finsuppTensorFinsupp'_map₂_basisTableMul`,
  `Finsupp.finsuppTensorFinsupp'_map_basisTableMul`,
  `Finsupp.prodBasisTable_basisTableMul_externalTensor`,
  `Finsupp.finsuppTensorFinsupp'_map₂_structureConstMul`,
  `Finsupp.finsuppTensorFinsupp'_map_structureConstMul`,
  `Finsupp.prodStructureConst_structureConstMul_externalTensor`,
  `Finsupp.prodBasisTable_basisTableMul_comm`, `Finsupp.prodBasisTable_basisTableMul_assoc`,
  `Finsupp.prodStructureConst_structureConstMul_comm`,
  `Finsupp.prodStructureConst_structureConstMul_assoc`:
  bilinear and one-sided `TensorProduct.map` intertwining and Cartesian transfer of commutativity
  and associativity.
- `Finsupp.IsTwoSidedUnit`, `Finsupp.isTwoSidedUnit_iff`, `Finsupp.isTwoSidedUnit_map_iff`,
  `Finsupp.IsTwoSidedUnit.externalTensor_prodBasisTable`,
  `Finsupp.IsTwoSidedUnit.externalTensor_prodStructureConst`,
  `Finsupp.not_exists_isTwoSidedUnit_zero`:
  two-sided multiplicative unit predicate, uniqueness, linear-equivalence transfer, Cartesian
  preservation, and non-existence on `0` over `[Nontrivial R] [Nonempty I]`.
- `Finsupp.basisStructureConst`, `Finsupp.repr_mul_eq_basisTableMul`,
  `Finsupp.repr_mul_eq_structureConstMul`, `Finsupp.quadraticStructureConst`,
  `Finsupp.quadraticQuotBasis`, `Finsupp.basisStructureConst_quadraticQuotBasis`,
  `Finsupp.repr_quadraticQuotBasis_mul`:
  coordinate realization of `Module.Basis` algebra multiplications and explicit $2$-dimensional
  realization on `AdjoinRoot (X ^ 2 - C q)`.
-/

public section

open scoped TensorProduct

namespace Finsupp

/-! ### External tensor product and arbitrary-index basis-table multiplication -/

section ExternalTensorAndBasisTable

variable {R : Type*} [CommSemiring R] {I J : Type*}

/-- The bundled $R$-bilinear external tensor product
$(x, y) \mapsto \Phi_{I, J}(x \otimes_R y) \in (I \times J \to_0 R)$ on finitely supported free
$R$-modules over a commutative semiring $R$, wrapping `finsuppTensorFinsupp'`. -/
noncomputable def externalTensor :
    (I →₀ R) →ₗ[R] (J →₀ R) →ₗ[R] (I × J →₀ R) :=
  (TensorProduct.mk R (I →₀ R) (J →₀ R)).compr₂ (finsuppTensorFinsupp' R I J).toLinearMap

/-- Definitional unfolding of `Finsupp.externalTensor` via `finsuppTensorFinsupp'`. -/
theorem externalTensor_def :
    externalTensor (R := R) (I := I) (J := J) =
      (TensorProduct.mk R (I →₀ R) (J →₀ R)).compr₂ (finsuppTensorFinsupp' R I J).toLinearMap := by
  rfl

/-- Forward evaluation of `finsuppTensorFinsupp'` on pure tensors $x \otimes_R y$ agrees with
`Finsupp.externalTensor x y`. -/
theorem finsuppTensorFinsupp'_tmul (x : I →₀ R) (y : J →₀ R) :
    finsuppTensorFinsupp' R I J (x ⊗ₜ[R] y) = externalTensor x y := by
  rfl

/-- Coordinatewise evaluation of `Finsupp.externalTensor` at $p = (i, j) \in I \times J$ gives
$x(p_1) y(p_2)$. -/
@[simp, grind =]
theorem externalTensor_apply (x : I →₀ R) (y : J →₀ R) (p : I × J) :
    externalTensor x y p = x p.1 * y p.2 := by
  exact finsuppTensorFinsupp'_apply_apply R I J x y p.1 p.2

/-- On finitely supported singletons, `Finsupp.externalTensor` multiplies scalar values at the
paired index $(i, j) \in I \times J$. -/
@[simp, grind =]
theorem externalTensor_single (i : I) (j : J) (a b : R) :
    externalTensor (Finsupp.single i a) (Finsupp.single j b) = Finsupp.single (i, j) (a * b) := by
  exact finsuppTensorFinsupp'_single_tmul_single R I J i j a b

/-- On standard basis elements $e_i$ and $e_j$, `Finsupp.externalTensor` produces $e_{(i, j)}$. -/
theorem externalTensor_single_one (i : I) (j : J) :
    externalTensor (Finsupp.single i (1 : R)) (Finsupp.single j (1 : R)) =
      Finsupp.single (i, j) 1 := by
  rw [externalTensor_single, one_mul]

/-- Inverse evaluation of `finsuppTensorFinsupp'` on `Finsupp.externalTensor x y` recovers the pure
tensor $x \otimes_R y$. -/
@[simp, grind =]
theorem finsuppTensorFinsupp'_symm_externalTensor (x : I →₀ R) (y : J →₀ R) :
    (finsuppTensorFinsupp' R I J).symm (externalTensor x y) = x ⊗ₜ[R] y := by
  exact (finsuppTensorFinsupp' R I J).symm_apply_apply (x ⊗ₜ[R] y)

/-- Naturality of `Finsupp.externalTensor` under `finsuppTensorFinsupp'` and `TensorProduct.map` of
component $R$-linear maps. -/
theorem finsuppTensorFinsupp'_map {I₂ J₂ : Type*}
    (f : (I →₀ R) →ₗ[R] (I₂ →₀ R)) (g : (J →₀ R) →ₗ[R] (J₂ →₀ R))
    (x : I →₀ R) (y : J →₀ R) :
    finsuppTensorFinsupp' R I₂ J₂
        (TensorProduct.map f g ((finsuppTensorFinsupp' R I J).symm (externalTensor x y))) =
      externalTensor (f x) (g y) := by
  rw [finsuppTensorFinsupp'_symm_externalTensor, TensorProduct.map_tmul,
    finsuppTensorFinsupp'_tmul]

/-- Bundled $R$-bilinear multiplication on $I \to_0 R$ determined on an arbitrary index type $I$ by
a basis multiplication table $m : I \to I \to (I \to_0 R)$. -/
noncomputable def basisTableMul (m : I → I → (I →₀ R)) :
    (I →₀ R) →ₗ[R] (I →₀ R) →ₗ[R] (I →₀ R) :=
  Finsupp.linearCombination R fun i ↦ Finsupp.linearCombination R (m i)

/-- Definitional unfolding of `Finsupp.basisTableMul` via nested `Finsupp.linearCombination`. -/
theorem basisTableMul_def (m : I → I → (I →₀ R)) :
    basisTableMul m = Finsupp.linearCombination R fun i ↦ Finsupp.linearCombination R (m i) := by
  rfl

/-- Evaluating `Finsupp.basisTableMul` on singletons scales the table entry $m(i, j)$ by $a b$. -/
@[simp, grind =]
theorem basisTableMul_single (m : I → I → (I →₀ R)) (i j : I) (a b : R) :
    basisTableMul m (Finsupp.single i a) (Finsupp.single j b) = (a * b) • m i j := by
  simp [basisTableMul, mul_smul]

/-- Evaluating `Finsupp.basisTableMul` on standard basis elements $e_i$ and $e_j$ returns
$m(i, j)$. -/
theorem basisTableMul_single_one (m : I → I → (I →₀ R)) (i j : I) :
    basisTableMul m (Finsupp.single i 1) (Finsupp.single j 1) = m i j := by
  rw [basisTableMul_single, one_mul, one_smul]

/-- Support-sum expansion of `Finsupp.basisTableMul` at arbitrary finitely supported vectors
$x, y \in I \to_0 R$. -/
theorem basisTableMul_apply (m : I → I → (I →₀ R)) (x y : I →₀ R) :
    basisTableMul m x y = x.sum fun i a ↦ y.sum fun j b ↦ (a * b) • m i j := by
  rw [basisTableMul, Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply]
  refine Finsupp.sum_congr fun i _ ↦ ?_
  rw [LinearMap.smul_apply, Finsupp.linearCombination_apply, Finsupp.smul_sum]
  exact Finsupp.sum_congr fun j _ ↦ by rw [smul_smul]

/-- `Finsupp.basisTableMul` on the zero basis table `0` is `0`. -/
@[simp]
theorem basisTableMul_zero :
    basisTableMul (0 : I → I → (I →₀ R)) = 0 := by
  ext i j
  simp

/-- Cartesian product of basis multiplication tables $m_1$ on $I$ and $m_2$ on $J$ via
`Finsupp.externalTensor`. -/
noncomputable def prodBasisTable (m₁ : I → I → (I →₀ R)) (m₂ : J → J → (J →₀ R)) :
    I × J → I × J → (I × J →₀ R) :=
  fun p q ↦ externalTensor (m₁ p.1 q.1) (m₂ p.2 q.2)

/-- Definitional unfolding of `Finsupp.prodBasisTable` via `Finsupp.externalTensor`. -/
theorem prodBasisTable_def (m₁ : I → I → (I →₀ R)) (m₂ : J → J → (J →₀ R)) :
    prodBasisTable m₁ m₂ = fun p q ↦ externalTensor (m₁ p.1 q.1) (m₂ p.2 q.2) := by
  rfl

/-- Coordinatewise evaluation of `Finsupp.prodBasisTable m₁ m₂ p q` at `r : I × J`. -/
@[simp, grind =]
theorem prodBasisTable_apply (m₁ : I → I → (I →₀ R)) (m₂ : J → J → (J →₀ R))
    (p q r : I × J) :
    prodBasisTable m₁ m₂ p q r = m₁ p.1 q.1 r.1 * m₂ p.2 q.2 r.2 := by
  exact externalTensor_apply (m₁ p.1 q.1) (m₂ p.2 q.2) r

/-- Full bilinear intertwining on arbitrary index types: `finsuppTensorFinsupp'` carries the
`TensorProduct.map₂` product of factor `Finsupp.basisTableMul` maps to `Finsupp.basisTableMul` on
`Finsupp.prodBasisTable` for all tensors $w_1, w_2 \in (I \to_0 R) \otimes_R (J \to_0 R)$. -/
theorem finsuppTensorFinsupp'_map₂_basisTableMul
    (m₁ : I → I → (I →₀ R)) (m₂ : J → J → (J →₀ R))
    (w₁ w₂ : (I →₀ R) ⊗[R] (J →₀ R)) :
    finsuppTensorFinsupp' R I J
        (TensorProduct.map₂ (basisTableMul m₁) (basisTableMul m₂) w₁ w₂) =
      basisTableMul (prodBasisTable m₁ m₂)
        (finsuppTensorFinsupp' R I J w₁) (finsuppTensorFinsupp' R I J w₂) := by
  let bI : Module.Basis I R (I →₀ R) := Finsupp.basisSingleOne
  let bJ : Module.Basis J R (J →₀ R) := Finsupp.basisSingleOne
  let bIJ : Module.Basis (I × J) R ((I →₀ R) ⊗[R] (J →₀ R)) := bI.tensorProduct bJ
  let lhs : ((I →₀ R) ⊗[R] (J →₀ R)) →ₗ[R] ((I →₀ R) ⊗[R] (J →₀ R)) →ₗ[R] (I × J →₀ R) :=
    (TensorProduct.map₂ (basisTableMul m₁) (basisTableMul m₂)).compr₂
      (finsuppTensorFinsupp' R I J).toLinearMap
  let rhs : ((I →₀ R) ⊗[R] (J →₀ R)) →ₗ[R] ((I →₀ R) ⊗[R] (J →₀ R)) →ₗ[R] (I × J →₀ R) :=
    ((basisTableMul (prodBasisTable m₁ m₂)).comp
      (finsuppTensorFinsupp' R I J).toLinearMap).compl₂
        (finsuppTensorFinsupp' R I J).toLinearMap
  have heq : lhs = rhs := by
    refine bIJ.ext fun p ↦ bIJ.ext fun q ↦ ?_
    rcases p with ⟨i₁, j₁⟩
    rcases q with ⟨i₂, j₂⟩
    simp [lhs, rhs, bIJ, bI, bJ, TensorProduct.map₂_apply_tmul, prodBasisTable, externalTensor]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq w₁) w₂

/-- Left-multiplication intertwining with `TensorProduct.map` for `Finsupp.basisTableMul` across
`finsuppTensorFinsupp'`. -/
theorem finsuppTensorFinsupp'_map_basisTableMul
    (m₁ : I → I → (I →₀ R)) (m₂ : J → J → (J →₀ R))
    (x₁ : I →₀ R) (y₁ : J →₀ R) (w : (I →₀ R) ⊗[R] (J →₀ R)) :
    finsuppTensorFinsupp' R I J
        (TensorProduct.map (basisTableMul m₁ x₁) (basisTableMul m₂ y₁) w) =
      basisTableMul (prodBasisTable m₁ m₂)
        (externalTensor x₁ y₁) (finsuppTensorFinsupp' R I J w) :=
  finsuppTensorFinsupp'_map₂_basisTableMul m₁ m₂ (x₁ ⊗ₜ[R] y₁) w

/-- Multiplicativity of `Finsupp.basisTableMul` on `Finsupp.prodBasisTable` across
`Finsupp.externalTensor` for arbitrary index types $I, J$. -/
@[simp, grind =]
theorem prodBasisTable_basisTableMul_externalTensor
    (m₁ : I → I → (I →₀ R)) (m₂ : J → J → (J →₀ R))
    (x₁ x₂ : I →₀ R) (y₁ y₂ : J →₀ R) :
    basisTableMul (prodBasisTable m₁ m₂)
        (externalTensor x₁ y₁) (externalTensor x₂ y₂) =
      externalTensor (basisTableMul m₁ x₁ x₂) (basisTableMul m₂ y₁ y₂) := by
  simpa only [finsuppTensorFinsupp'_tmul, TensorProduct.map_tmul] using
    (finsuppTensorFinsupp'_map_basisTableMul m₁ m₂ x₁ y₁ (x₂ ⊗ₜ[R] y₂)).symm

/-- Commutativity of factor `Finsupp.basisTableMul` multiplications transfers to
`Finsupp.prodBasisTable` on arbitrary index types $I, J$. -/
theorem prodBasisTable_basisTableMul_comm
    (m₁ : I → I → (I →₀ R)) (m₂ : J → J → (J →₀ R))
    (h₁ : ∀ x₁ x₂ : I →₀ R, basisTableMul m₁ x₁ x₂ = basisTableMul m₁ x₂ x₁)
    (h₂ : ∀ y₁ y₂ : J →₀ R, basisTableMul m₂ y₁ y₂ = basisTableMul m₂ y₂ y₁)
    (z₁ z₂ : I × J →₀ R) :
    basisTableMul (prodBasisTable m₁ m₂) z₁ z₂ =
      basisTableMul (prodBasisTable m₁ m₂) z₂ z₁ := by
  obtain ⟨w₁, rfl⟩ := (finsuppTensorFinsupp' R I J).surjective z₁
  obtain ⟨w₂, rfl⟩ := (finsuppTensorFinsupp' R I J).surjective z₂
  induction w₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
      induction w₂ using TensorProduct.inductionOn with
      | tmul x₂ y₂ =>
          simp only [finsuppTensorFinsupp'_tmul, prodBasisTable_basisTableMul_externalTensor,
            h₁ x₁ x₂, h₂ y₁ y₂]
      | add u v hu hv => rw [map_add, map_add, LinearMap.map_add₂, hu, hv]
  | add u v hu hv => rw [map_add, LinearMap.map_add₂, map_add, hu, hv]

/-- Associativity of factor `Finsupp.basisTableMul` multiplications transfers to
`Finsupp.prodBasisTable` on arbitrary index types $I, J$. -/
theorem prodBasisTable_basisTableMul_assoc
    (m₁ : I → I → (I →₀ R)) (m₂ : J → J → (J →₀ R))
    (h₁ : ∀ x₁ x₂ x₃ : I →₀ R,
      basisTableMul m₁ (basisTableMul m₁ x₁ x₂) x₃ =
        basisTableMul m₁ x₁ (basisTableMul m₁ x₂ x₃))
    (h₂ : ∀ y₁ y₂ y₃ : J →₀ R,
      basisTableMul m₂ (basisTableMul m₂ y₁ y₂) y₃ =
        basisTableMul m₂ y₁ (basisTableMul m₂ y₂ y₃))
    (z₁ z₂ z₃ : I × J →₀ R) :
    basisTableMul (prodBasisTable m₁ m₂)
        (basisTableMul (prodBasisTable m₁ m₂) z₁ z₂) z₃ =
      basisTableMul (prodBasisTable m₁ m₂) z₁
        (basisTableMul (prodBasisTable m₁ m₂) z₂ z₃) := by
  obtain ⟨w₁, rfl⟩ := (finsuppTensorFinsupp' R I J).surjective z₁
  obtain ⟨w₂, rfl⟩ := (finsuppTensorFinsupp' R I J).surjective z₂
  obtain ⟨w₃, rfl⟩ := (finsuppTensorFinsupp' R I J).surjective z₃
  induction w₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
      induction w₂ using TensorProduct.inductionOn with
      | tmul x₂ y₂ =>
          induction w₃ using TensorProduct.inductionOn with
          | tmul x₃ y₃ =>
              simp only [finsuppTensorFinsupp'_tmul, prodBasisTable_basisTableMul_externalTensor,
                h₁ x₁ x₂ x₃, h₂ y₁ y₂ y₃]
          | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
      | add u v hu hv =>
          rw [map_add, map_add, LinearMap.map_add₂, LinearMap.map_add₂, map_add, hu, hv]
  | add u v hu hv =>
      rw [map_add, LinearMap.map_add₂, LinearMap.map_add₂, LinearMap.map_add₂, hu, hv]

end ExternalTensorAndBasisTable

/-! ### Finite structure-constant multiplications and two-sided units -/

section FiniteStructureConstantsAndUnitality

variable {R : Type*} [CommSemiring R]

/-- Bundled $R$-bilinear multiplication on $I \to_0 R$ over a finite index type $I$ induced by a
three-point scalar structure-constant tensor $c : I \to I \to I \to R$. -/
noncomputable def structureConstMul {I : Type*} [Fintype I] (c : I → I → I → R) :
    (I →₀ R) →ₗ[R] (I →₀ R) →ₗ[R] (I →₀ R) :=
  basisTableMul fun i j ↦ Finsupp.equivFunOnFinite.symm (c i j)

/-- Definitional unfolding of `Finsupp.structureConstMul` via `Finsupp.basisTableMul`. -/
theorem structureConstMul_def {I : Type*} [Fintype I] (c : I → I → I → R) :
    structureConstMul c = basisTableMul fun i j ↦ Finsupp.equivFunOnFinite.symm (c i j) := by
  rfl

/-- Coordinatewise double-sum formula for `Finsupp.structureConstMul` at $k \in I$. -/
@[simp, grind =]
theorem structureConstMul_apply {I : Type*} [Fintype I] (c : I → I → I → R) (x y : I →₀ R)
    (k : I) :
    structureConstMul c x y k = ∑ i : I, ∑ j : I, x i * y j * c i j k := by
  rw [structureConstMul, basisTableMul_apply,
    Finsupp.sum_fintype x _ (fun _ ↦ by simp), sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype y _ (fun _ ↦ by simp), sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_assoc]

/-- Evaluating `Finsupp.structureConstMul` on singletons scales the $(i, j)$-structure-constant
vector by $a b$. -/
theorem structureConstMul_single {I : Type*} [Fintype I] (c : I → I → I → R) (i j : I)
    (a b : R) :
    structureConstMul c (Finsupp.single i a) (Finsupp.single j b) =
      (a * b) • Finsupp.equivFunOnFinite.symm (c i j) := by
  exact basisTableMul_single _ i j a b

/-- Evaluating `Finsupp.structureConstMul` on standard basis elements $e_i, e_j$ at $k \in I$
recovers $c(i, j, k)$. -/
@[grind =]
theorem structureConstMul_single_one_apply {I : Type*} [Fintype I] (c : I → I → I → R)
    (i j k : I) :
    structureConstMul c (Finsupp.single i 1) (Finsupp.single j 1) k = c i j k := by
  rw [structureConstMul_single, one_mul, one_smul]
  rfl

/-- `Finsupp.structureConstMul` on the zero structure-constant tensor `0` is `0`. -/
@[simp]
theorem structureConstMul_zero {I : Type*} [Fintype I] :
    structureConstMul (0 : I → I → I → R) = 0 := by
  ext i j k
  simp

/-- Cartesian product of three-point structure-constant tensors $c_1$ on $I$ and $c_2$ on $J$. -/
def prodStructureConst {I J : Type*} (c₁ : I → I → I → R) (c₂ : J → J → J → R) :
    I × J → I × J → I × J → R :=
  fun p q r ↦ c₁ p.1 q.1 r.1 * c₂ p.2 q.2 r.2

/-- Definitional unfolding of `Finsupp.prodStructureConst` as the pointwise product. -/
theorem prodStructureConst_def {I J : Type*} (c₁ : I → I → I → R) (c₂ : J → J → J → R) :
    prodStructureConst c₁ c₂ = fun p q r ↦ c₁ p.1 q.1 r.1 * c₂ p.2 q.2 r.2 := by
  rfl

/-- Entrywise evaluation of `Finsupp.prodStructureConst c₁ c₂` at `(p, q, r)`. -/
@[simp, grind =]
theorem prodStructureConst_apply {I J : Type*} (c₁ : I → I → I → R) (c₂ : J → J → J → R)
    (p q r : I × J) :
    prodStructureConst c₁ c₂ p q r = c₁ p.1 q.1 r.1 * c₂ p.2 q.2 r.2 := by
  rfl

/-- On finite index types $I, J$, `Finsupp.structureConstMul` of `Finsupp.prodStructureConst`
coincides with `Finsupp.basisTableMul` of `Finsupp.prodBasisTable` of the component tables. -/
theorem prodStructureConst_structureConstMul_eq_basisTableMul {I J : Type*} [Fintype I] [Fintype J]
    (c₁ : I → I → I → R) (c₂ : J → J → J → R) :
    structureConstMul (prodStructureConst c₁ c₂) =
      basisTableMul (prodBasisTable (fun i₁ i₂ ↦ Finsupp.equivFunOnFinite.symm (c₁ i₁ i₂))
        (fun j₁ j₂ ↦ Finsupp.equivFunOnFinite.symm (c₂ j₁ j₂))) := by
  rw [structureConstMul]
  congr 1
  funext p q
  ext r
  simp [prodBasisTable, prodStructureConst]

/-- Full bilinear intertwining for finite structure constants across `finsuppTensorFinsupp'` and
`TensorProduct.map₂`. -/
theorem finsuppTensorFinsupp'_map₂_structureConstMul {I J : Type*} [Fintype I] [Fintype J]
    (c₁ : I → I → I → R) (c₂ : J → J → J → R)
    (w₁ w₂ : (I →₀ R) ⊗[R] (J →₀ R)) :
    finsuppTensorFinsupp' R I J
        (TensorProduct.map₂ (structureConstMul c₁) (structureConstMul c₂) w₁ w₂) =
      structureConstMul (prodStructureConst c₁ c₂)
        (finsuppTensorFinsupp' R I J w₁) (finsuppTensorFinsupp' R I J w₂) := by
  rw [prodStructureConst_structureConstMul_eq_basisTableMul, structureConstMul, structureConstMul]
  exact finsuppTensorFinsupp'_map₂_basisTableMul _ _ w₁ w₂

/-- Left-multiplication intertwining with `TensorProduct.map` for `Finsupp.structureConstMul`
across `finsuppTensorFinsupp'`. -/
theorem finsuppTensorFinsupp'_map_structureConstMul {I J : Type*} [Fintype I] [Fintype J]
    (c₁ : I → I → I → R) (c₂ : J → J → J → R)
    (x₁ : I →₀ R) (y₁ : J →₀ R) (w : (I →₀ R) ⊗[R] (J →₀ R)) :
    finsuppTensorFinsupp' R I J
        (TensorProduct.map (structureConstMul c₁ x₁) (structureConstMul c₂ y₁) w) =
      structureConstMul (prodStructureConst c₁ c₂)
        (externalTensor x₁ y₁) (finsuppTensorFinsupp' R I J w) :=
  finsuppTensorFinsupp'_map₂_structureConstMul c₁ c₂ (x₁ ⊗ₜ[R] y₁) w

/-- Multiplicativity of `Finsupp.structureConstMul` on `Finsupp.prodStructureConst` across
`Finsupp.externalTensor` on finite index types $I, J$. -/
@[simp, grind =]
theorem prodStructureConst_structureConstMul_externalTensor {I J : Type*} [Fintype I] [Fintype J]
    (c₁ : I → I → I → R) (c₂ : J → J → J → R)
    (x₁ x₂ : I →₀ R) (y₁ y₂ : J →₀ R) :
    structureConstMul (prodStructureConst c₁ c₂)
        (externalTensor x₁ y₁) (externalTensor x₂ y₂) =
      externalTensor (structureConstMul c₁ x₁ x₂) (structureConstMul c₂ y₁ y₂) := by
  rw [prodStructureConst_structureConstMul_eq_basisTableMul,
    prodBasisTable_basisTableMul_externalTensor, ← structureConstMul, ← structureConstMul]

/-- Commutativity of factor `Finsupp.structureConstMul` maps transfers to
`Finsupp.prodStructureConst`. -/
theorem prodStructureConst_structureConstMul_comm {I J : Type*} [Fintype I] [Fintype J]
    (c₁ : I → I → I → R) (c₂ : J → J → J → R)
    (h₁ : ∀ x₁ x₂ : I →₀ R, structureConstMul c₁ x₁ x₂ = structureConstMul c₁ x₂ x₁)
    (h₂ : ∀ y₁ y₂ : J →₀ R, structureConstMul c₂ y₁ y₂ = structureConstMul c₂ y₂ y₁)
    (z₁ z₂ : I × J →₀ R) :
    structureConstMul (prodStructureConst c₁ c₂) z₁ z₂ =
      structureConstMul (prodStructureConst c₁ c₂) z₂ z₁ := by
  rw [prodStructureConst_structureConstMul_eq_basisTableMul]
  exact prodBasisTable_basisTableMul_comm _ _ h₁ h₂ z₁ z₂

/-- Associativity of factor `Finsupp.structureConstMul` maps transfers to
`Finsupp.prodStructureConst`. -/
theorem prodStructureConst_structureConstMul_assoc {I J : Type*} [Fintype I] [Fintype J]
    (c₁ : I → I → I → R) (c₂ : J → J → J → R)
    (h₁ : ∀ x₁ x₂ x₃ : I →₀ R,
      structureConstMul c₁ (structureConstMul c₁ x₁ x₂) x₃ =
        structureConstMul c₁ x₁ (structureConstMul c₁ x₂ x₃))
    (h₂ : ∀ y₁ y₂ y₃ : J →₀ R,
      structureConstMul c₂ (structureConstMul c₂ y₁ y₂) y₃ =
        structureConstMul c₂ y₁ (structureConstMul c₂ y₂ y₃))
    (z₁ z₂ z₃ : I × J →₀ R) :
    structureConstMul (prodStructureConst c₁ c₂)
        (structureConstMul (prodStructureConst c₁ c₂) z₁ z₂) z₃ =
      structureConstMul (prodStructureConst c₁ c₂) z₁
        (structureConstMul (prodStructureConst c₁ c₂) z₂ z₃) := by
  rw [prodStructureConst_structureConstMul_eq_basisTableMul]
  exact prodBasisTable_basisTableMul_assoc _ _ h₁ h₂ z₁ z₂ z₃

/-- Predicate asserting that $u \in M$ is a two-sided multiplicative identity element for an
$R$-bilinear multiplication $\mu : M \to_R M \to_R M$. -/
def IsTwoSidedUnit {M : Type*} [AddCommMonoid M] [Module R M]
    (μ : M →ₗ[R] M →ₗ[R] M) (u : M) : Prop :=
  (∀ x : M, μ u x = x) ∧ ∀ x : M, μ x u = x

/-- `Finsupp.IsTwoSidedUnit μ u` holds iff `u` is a left and right identity for `μ`. -/
@[simp, grind =]
theorem isTwoSidedUnit_iff {M : Type*} [AddCommMonoid M] [Module R M]
    (μ : M →ₗ[R] M →ₗ[R] M) (u : M) :
    IsTwoSidedUnit μ u ↔ (∀ x : M, μ u x = x) ∧ ∀ x : M, μ x u = x := by
  rfl

/-- Left-identity law `μ u x = x` for a two-sided unit `u` of `μ`. -/
theorem IsTwoSidedUnit.mul_left {M : Type*} [AddCommMonoid M] [Module R M]
    {μ : M →ₗ[R] M →ₗ[R] M} {u : M} (hu : IsTwoSidedUnit μ u) (x : M) :
    μ u x = x := by
  exact hu.1 x

/-- Right-identity law `μ x u = x` for a two-sided unit `u` of `μ`. -/
theorem IsTwoSidedUnit.mul_right {M : Type*} [AddCommMonoid M] [Module R M]
    {μ : M →ₗ[R] M →ₗ[R] M} {u : M} (hu : IsTwoSidedUnit μ u) (x : M) :
    μ x u = x := by
  exact hu.2 x

/-- Any two elements satisfying `Finsupp.IsTwoSidedUnit` for the same $R$-bilinear multiplication
coincide. -/
theorem IsTwoSidedUnit.eq_of_isTwoSidedUnit {M : Type*} [AddCommMonoid M] [Module R M]
    {μ : M →ₗ[R] M →ₗ[R] M} {u₁ u₂ : M}
    (h₁ : IsTwoSidedUnit μ u₁) (h₂ : IsTwoSidedUnit μ u₂) :
    u₁ = u₂ :=
  (h₂.mul_right u₁).symm.trans (h₁.mul_left u₂)

/-- An $R$-linear equivalence intertwining two bilinear multiplications preserves and reflects
`Finsupp.IsTwoSidedUnit`. -/
theorem isTwoSidedUnit_map_iff {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {μM : M →ₗ[R] M →ₗ[R] M} {μN : N →ₗ[R] N →ₗ[R] N}
    (e : M ≃ₗ[R] N) (he : ∀ x y : M, e (μM x y) = μN (e x) (e y)) (u : M) :
    IsTwoSidedUnit μN (e u) ↔ IsTwoSidedUnit μM u := by
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨fun x ↦ e.injective ((he u x).trans (hL (e x))),
      fun x ↦ e.injective ((he x u).trans (hR (e x)))⟩
  · rintro ⟨hL, hR⟩
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := e.surjective y
      rw [← he, hL]
    · obtain ⟨x, rfl⟩ := e.surjective y
      rw [← he, hR]

/-- Preservation of two-sided multiplicative units under `Finsupp.prodBasisTable` on arbitrary
index types $I, J$. -/
theorem IsTwoSidedUnit.externalTensor_prodBasisTable {I J : Type*}
    {m₁ : I → I → (I →₀ R)} {m₂ : J → J → (J →₀ R)} {u₁ : I →₀ R} {u₂ : J →₀ R}
    (h₁ : IsTwoSidedUnit (basisTableMul m₁) u₁)
    (h₂ : IsTwoSidedUnit (basisTableMul m₂) u₂) :
    IsTwoSidedUnit (basisTableMul (prodBasisTable m₁ m₂)) (externalTensor u₁ u₂) := by
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (finsuppTensorFinsupp' R I J).surjective z
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
        rw [finsuppTensorFinsupp'_tmul, prodBasisTable_basisTableMul_externalTensor,
          h₁.mul_left, h₂.mul_left]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  · obtain ⟨w, rfl⟩ := (finsuppTensorFinsupp' R I J).surjective z
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
        rw [finsuppTensorFinsupp'_tmul, prodBasisTable_basisTableMul_externalTensor,
          h₁.mul_right, h₂.mul_right]
    | add a b ha hb => rw [map_add, LinearMap.map_add₂, ha, hb]

/-- Preservation of two-sided multiplicative units under `Finsupp.prodStructureConst` on finite
index types $I, J$. -/
theorem IsTwoSidedUnit.externalTensor_prodStructureConst {I J : Type*} [Fintype I] [Fintype J]
    {c₁ : I → I → I → R} {c₂ : J → J → J → R} {u₁ : I →₀ R} {u₂ : J →₀ R}
    (h₁ : IsTwoSidedUnit (structureConstMul c₁) u₁)
    (h₂ : IsTwoSidedUnit (structureConstMul c₂) u₂) :
    IsTwoSidedUnit (structureConstMul (prodStructureConst c₁ c₂)) (externalTensor u₁ u₂) := by
  rw [prodStructureConst_structureConstMul_eq_basisTableMul]
  exact h₁.externalTensor_prodBasisTable h₂

/-- Three-point structure constants $c_b(i, j, k) = \mathrm{repr}_b(b_i b_j)(k) \in R$ of a
(not necessarily associative or unital) $R$-algebra $A$ with respect to a `Module.Basis` $b$. -/
noncomputable def basisStructureConst {A I : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    (b : Module.Basis I R A) (i j k : I) : R :=
  b.repr (b i * b j) k

/-- Definitional unfolding of `Finsupp.basisStructureConst` via `b.repr`. -/
theorem basisStructureConst_def {A I : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    (b : Module.Basis I R A) :
    basisStructureConst b = fun i j k ↦ b.repr (b i * b j) k := by
  rfl

/-- Evaluating `Finsupp.basisStructureConst b` at `(i, j, k)` gives `b.repr (b i * b j) k`. -/
@[simp, grind =]
theorem basisStructureConst_apply {A I : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    (b : Module.Basis I R A) (i j k : I) :
    basisStructureConst b i j k = b.repr (b i * b j) k := by
  rfl

/-- For any non-unital non-associative $R$-algebra $A$ with `Module.Basis` $b$, the coordinate
equivalence `b.repr` intertwines multiplication on $A$ with `Finsupp.basisTableMul` on
$(i, j) \mapsto \mathrm{repr}_b(b_i b_j)$. -/
theorem repr_mul_eq_basisTableMul {A I : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (b : Module.Basis I R A) (x y : A) :
    b.repr (x * y) = basisTableMul (fun i j ↦ b.repr (b i * b j)) (b.repr x) (b.repr y) := by
  have hl : (LinearMap.mul R A).compr₂ b.repr.toLinearMap =
      ((basisTableMul fun i j ↦ b.repr (b i * b j)).comp b.repr.toLinearMap).compl₂
        b.repr.toLinearMap := by
    refine b.ext fun i ↦ b.ext fun j ↦ ?_
    simp [LinearMap.compr₂_apply, LinearMap.compl₂_apply, b.repr_self]
  exact DFunLike.congr_fun (DFunLike.congr_fun hl x) y

/-- For any non-unital non-associative $R$-algebra $A$ with a finite `Module.Basis` $b$, `b.repr`
intertwines multiplication on $A$ with `Finsupp.structureConstMul` of
`Finsupp.basisStructureConst b`. -/
theorem repr_mul_eq_structureConstMul {A I : Type*} [Fintype I] [NonUnitalNonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (b : Module.Basis I R A)
    (x y : A) :
    b.repr (x * y) =
      structureConstMul (basisStructureConst b) (b.repr x) (b.repr y) := by
  have htab : (fun i j ↦ b.repr (b i * b j)) =
      fun i j ↦ Finsupp.equivFunOnFinite.symm (basisStructureConst b i j) := by
    funext i j
    ext k
    rfl
  rw [repr_mul_eq_basisTableMul, htab, ← structureConstMul]

/-- For any unital non-associative $R$-algebra $A$ with `Module.Basis` $b$, `b.repr 1` is a
two-sided multiplicative unit for `Finsupp.basisTableMul` on
$(i, j) \mapsto \mathrm{repr}_b(b_i b_j)$. -/
theorem isTwoSidedUnit_repr_one_basisTableMul {A I : Type*} [NonAssocSemiring A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] (b : Module.Basis I R A) :
    IsTwoSidedUnit (basisTableMul fun i j ↦ b.repr (b i * b j)) (b.repr 1) :=
  (isTwoSidedUnit_map_iff (μM := LinearMap.mul R A) b.repr (repr_mul_eq_basisTableMul b) 1).mpr
    ⟨one_mul, mul_one⟩

/-- For any unital non-associative $R$-algebra $A$ with a finite `Module.Basis` $b$, `b.repr 1` is
a two-sided multiplicative unit for `Finsupp.structureConstMul` of `Finsupp.basisStructureConst b`.
-/
theorem isTwoSidedUnit_repr_one_structureConstMul {A I : Type*} [Fintype I] [NonAssocSemiring A]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] (b : Module.Basis I R A) :
    IsTwoSidedUnit (structureConstMul (basisStructureConst b)) (b.repr 1) :=
  (isTwoSidedUnit_map_iff (μM := LinearMap.mul R A) b.repr (repr_mul_eq_structureConstMul b) 1).mpr
    ⟨one_mul, mul_one⟩

/-- Two-dimensional quadratic structure-constant tensor on `Fin 2` over $R$ with parameter
$q \in R$, encoding the multiplication $e_0 * e_i = e_i * e_0 = e_i$ and $e_1 * e_1 = q e_0$. -/
def quadraticStructureConst (q : R) (i j k : Fin 2) : R :=
  match i, j, k with
  | 0, 0, 0 => 1
  | 0, 1, 1 => 1
  | 1, 0, 1 => 1
  | 1, 1, 0 => q
  | _, _, _ => 0

/-- Definitional unfolding of `Finsupp.quadraticStructureConst q` on `Fin 2`. -/
theorem quadraticStructureConst_def (q : R) :
    quadraticStructureConst q = fun i j k : Fin 2 ↦
      match i, j, k with
      | 0, 0, 0 => 1
      | 0, 1, 1 => 1
      | 1, 0, 1 => 1
      | 1, 1, 0 => q
      | _, _, _ => 0 := by
  rfl

/-- Entrywise pattern-match evaluation of `Finsupp.quadraticStructureConst q` at `(i, j, k)`. -/
@[simp, grind =]
theorem quadraticStructureConst_apply (q : R) (i j k : Fin 2) :
    quadraticStructureConst q i j k =
      match i, j, k with
      | 0, 0, 0 => 1
      | 0, 1, 1 => 1
      | 1, 0, 1 => 1
      | 1, 1, 0 => q
      | _, _, _ => 0 := by
  rfl

/-- Standard basis element $e_0 = \mathrm{Finsupp.single}\,0\,1$ is a two-sided multiplicative unit
for `Finsupp.structureConstMul (quadraticStructureConst q)` over any commutative semiring $R$. -/
theorem isTwoSidedUnit_quadraticStructureConst (q : R) :
    IsTwoSidedUnit (structureConstMul (quadraticStructureConst q)) (Finsupp.single 0 1) := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;>
  · ext k
    rw [structureConstMul_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, quadraticStructureConst_apply, Finsupp.single_eq_same,
      Fin.isValue]
    have h10 : (Finsupp.single (0 : Fin 2) (1 : R)) 1 = 0 :=
      Finsupp.single_eq_of_ne (by decide)
    fin_cases k <;> simp [h10]

/-- Quadratic generator relation $e_1 * e_1 = q \cdot e_0$ for `Finsupp.quadraticStructureConst`
over any commutative semiring $R$. -/
theorem quadraticStructureConst_structureConstMul_gen (q : R) :
    structureConstMul (quadraticStructureConst q) (Finsupp.single 1 1) (Finsupp.single 1 1) =
      q • Finsupp.single 0 1 := by
  ext k
  rw [structureConstMul_apply, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, quadraticStructureConst_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Fin.isValue]
  have h01 : (Finsupp.single (1 : Fin 2) (1 : R)) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  fin_cases k <;> simp [h01]

/-- Commutativity of `Finsupp.structureConstMul (quadraticStructureConst q)` over any commutative
semiring $R$. -/
theorem quadraticStructureConst_structureConstMul_comm (q : R) (x y : Fin 2 →₀ R) :
    structureConstMul (quadraticStructureConst q) x y =
      structureConstMul (quadraticStructureConst q) y x := by
  ext k
  simp only [structureConstMul_apply, Fin.sum_univ_two, quadraticStructureConst_apply, Fin.isValue]
  fin_cases k <;> simp <;> ring

/-- Associativity of `Finsupp.structureConstMul (quadraticStructureConst q)` over any commutative
semiring $R$. -/
theorem quadraticStructureConst_structureConstMul_assoc (q : R) (x y z : Fin 2 →₀ R) :
    structureConstMul (quadraticStructureConst q)
        (structureConstMul (quadraticStructureConst q) x y) z =
      structureConstMul (quadraticStructureConst q) x
        (structureConstMul (quadraticStructureConst q) y z) := by
  ext k
  simp only [structureConstMul_apply, Fin.sum_univ_two, quadraticStructureConst_apply, Fin.isValue]
  fin_cases k <;> simp <;> ring

/-- On any nontrivial $R$-module $M$, the zero $R$-bilinear multiplication admits no two-sided
multiplicative identity element. -/
theorem not_exists_isTwoSidedUnit_zero_module {M : Type*} [AddCommMonoid M] [Module R M]
    [Nontrivial M] :
    ¬ ∃ u : M, IsTwoSidedUnit (0 : M →ₗ[R] M →ₗ[R] M) u := by
  rintro ⟨u, hu⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne M
  have hx : (0 : M) = x := by simpa using hu.mul_left x
  have hy : (0 : M) = y := by simpa using hu.mul_left y
  exact hxy (hx.symm.trans hy)

/-- Over any nontrivial commutative semiring $R$ and nonempty index type $I$, the zero $R$-bilinear
multiplication on `I →₀ R` admits no two-sided multiplicative identity element. -/
theorem not_exists_isTwoSidedUnit_zero {I : Type*} [Nontrivial R] [Nonempty I] :
    ¬ ∃ u : I →₀ R, IsTwoSidedUnit (0 : (I →₀ R) →ₗ[R] (I →₀ R) →ₗ[R] (I →₀ R)) u :=
  not_exists_isTwoSidedUnit_zero_module

/-- Over any nontrivial commutative semiring $R$ and nonempty index type $I$, no element
`u : I →₀ R` is a two-sided multiplicative identity element for the zero $R$-bilinear
multiplication on `I →₀ R`. -/
theorem not_isTwoSidedUnit_zero {I : Type*} [Nontrivial R] [Nonempty I] (u : I →₀ R) :
    ¬ IsTwoSidedUnit (0 : (I →₀ R) →ₗ[R] (I →₀ R) →ₗ[R] (I →₀ R)) u :=
  fun hu ↦ not_exists_isTwoSidedUnit_zero ⟨u, hu⟩

/-- Over `[Nontrivial R] [Nonempty I]`, `Finsupp.basisTableMul 0` admits no two-sided multiplicative
identity element. -/
theorem not_exists_isTwoSidedUnit_basisTableMul_zero {I : Type*} [Nontrivial R] [Nonempty I] :
    ¬ ∃ u : I →₀ R, IsTwoSidedUnit (basisTableMul (0 : I → I → (I →₀ R))) u := by
  rw [basisTableMul_zero]
  exact not_exists_isTwoSidedUnit_zero

/-- Over `[Nontrivial R] [Fintype I] [Nonempty I]`, `Finsupp.structureConstMul 0` admits no
two-sided multiplicative identity element. -/
theorem not_exists_isTwoSidedUnit_structureConstMul_zero {I : Type*} [Nontrivial R] [Fintype I]
    [Nonempty I] :
    ¬ ∃ u : I →₀ R, IsTwoSidedUnit (structureConstMul (0 : I → I → I → R)) u := by
  rw [structureConstMul_zero]
  exact not_exists_isTwoSidedUnit_zero

end FiniteStructureConstantsAndUnitality

/-! ### Realization of `quadraticStructureConst` on `AdjoinRoot (X ^ 2 - C q)` -/

section QuadraticQuotientNontrivial

open Polynomial

variable {R : Type*} [CommRing R]

private theorem root_sq_X_sq_sub_C (q : R) :
    AdjoinRoot.root (X ^ 2 - C q) * AdjoinRoot.root (X ^ 2 - C q) =
      q • (1 : AdjoinRoot (X ^ 2 - C q)) := by
  have h0 : AdjoinRoot.mk (X ^ 2 - C q) (X ^ 2 - C q) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
  rw [← sq, h0, ← Algebra.algebraMap_eq_smul_one]
  rfl

variable [Nontrivial R]

/-- Canonical `Fin 2`-indexed $R$-module power basis $(1, \bar{X})$ of the monic quadratic quotient
algebra `AdjoinRoot (X ^ 2 - C q)` over a nontrivial commutative ring $R$. -/
noncomputable def quadraticQuotBasis (q : R) :
    Module.Basis (Fin 2) R (AdjoinRoot (X ^ 2 - C q)) :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C q (Nat.succ_ne_zero 1))).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis'_dim (monic_X_pow_sub_C q (Nat.succ_ne_zero 1))).trans
      (natDegree_X_pow_sub_C (R := R) (n := 2) (a := q))))

/-- Definitional unfolding of `Finsupp.quadraticQuotBasis q` via `AdjoinRoot.powerBasis'`. -/
theorem quadraticQuotBasis_def (q : R) :
    quadraticQuotBasis q =
      (AdjoinRoot.powerBasis' (monic_X_pow_sub_C q (Nat.succ_ne_zero 1))).basis.reindex
        (finCongr ((AdjoinRoot.powerBasis'_dim (monic_X_pow_sub_C q (Nat.succ_ne_zero 1))).trans
      (natDegree_X_pow_sub_C (R := R) (n := 2) (a := q)))) := by
  rfl

/-- The `0`-th basis element of `Finsupp.quadraticQuotBasis q` is `1`. -/
@[simp]
theorem quadraticQuotBasis_zero (q : R) :
    quadraticQuotBasis q 0 = 1 := by
  rw [quadraticQuotBasis, Module.Basis.reindex_apply,
    (AdjoinRoot.powerBasis' (monic_X_pow_sub_C q (Nat.succ_ne_zero 1))).basis_eq_pow]
  simp

/-- Index `1` of `Finsupp.quadraticQuotBasis q` is `AdjoinRoot.root (X ^ 2 - C q)`. -/
@[simp]
theorem quadraticQuotBasis_one (q : R) :
    quadraticQuotBasis q 1 = AdjoinRoot.root (X ^ 2 - C q) := by
  rw [quadraticQuotBasis, Module.Basis.reindex_apply,
    (AdjoinRoot.powerBasis' (monic_X_pow_sub_C q (Nat.succ_ne_zero 1))).basis_eq_pow]
  simp

/-- Coordinates of `1` in `Finsupp.quadraticQuotBasis q` equal `Finsupp.single 0 1`. -/
@[simp, grind =]
theorem repr_quadraticQuotBasis_one (q : R) :
    (quadraticQuotBasis q).repr 1 = Finsupp.single 0 1 := by
  rw [← quadraticQuotBasis_zero q, Module.Basis.repr_self]

/-- Coordinates of `AdjoinRoot.root (X ^ 2 - C q)` under `quadraticQuotBasis q`. -/
@[simp, grind =]
theorem repr_quadraticQuotBasis_root (q : R) :
    (quadraticQuotBasis q).repr (AdjoinRoot.root (X ^ 2 - C q)) = Finsupp.single 1 1 := by
  rw [← quadraticQuotBasis_one q, Module.Basis.repr_self]

/-- Bridge theorem: the basis structure constants of `AdjoinRoot (X ^ 2 - C q)` in the canonical
power basis `Finsupp.quadraticQuotBasis q` agree entrywise with
`Finsupp.quadraticStructureConst q`. -/
theorem basisStructureConst_quadraticQuotBasis (q : R) (i j k : Fin 2) :
    basisStructureConst (quadraticQuotBasis q) i j k = quadraticStructureConst q i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [basisStructureConst, quadraticQuotBasis_zero, quadraticQuotBasis_one,
      root_sq_X_sq_sub_C]

/-- Coordinate multiplication in `AdjoinRoot (X ^ 2 - C q)` under `Finsupp.quadraticQuotBasis q`
coincides with `Finsupp.structureConstMul (quadraticStructureConst q)`. -/
theorem repr_quadraticQuotBasis_mul (q : R) (a b : AdjoinRoot (X ^ 2 - C q)) :
    (quadraticQuotBasis q).repr (a * b) =
      structureConstMul (quadraticStructureConst q)
        ((quadraticQuotBasis q).repr a) ((quadraticQuotBasis q).repr b) := by
  have hconst : basisStructureConst (quadraticQuotBasis q) = quadraticStructureConst q := by
    funext i j k
    exact basisStructureConst_quadraticQuotBasis q i j k
  rw [repr_mul_eq_structureConstMul, hconst]

end QuadraticQuotientNontrivial

end Finsupp
