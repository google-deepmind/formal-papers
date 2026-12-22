module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Tensor-Tensor Product (T-Product) Algebra and Geometry

Algebraic and metric foundations for the Kilmer–Martin tensor-tensor product (`tMul`) on
third-order tensors represented directly on the canonical frontal-slice carrier
`Fin p → Matrix m n R`:

1. **Mode-3 unfolding, folding, and block-circulant embedding**: vertical block-column unfolding
   `Matrix.tUnfold`, inverse folding `Matrix.tFold`, the `R`-linear equivalence
   `Matrix.tUnfoldLinearEquiv`, and the injective block-circulant operator `Matrix.tCirc`.
2. **T-product algebra and involutions**: circular slice convolution `Matrix.tMul`, block-circulant
   multiplicativity `tCirc (tMul X Y) = tCirc X * tCirc Y`, rectangular associativity and
   bilinearity over semirings, the identity tensor `Matrix.tIdentity`, and the mode-3 reversed
   transpose `Matrix.tTranspose` and conjugate transpose `Matrix.tConjTranspose`.
3. **Structural tensor predicates**: t-symmetry (`Matrix.IsTSymmetric`), orthonormal and unitary
   lateral slices (`Matrix.IsTOrthonormalCols`, `Matrix.IsTUnitaryCols`), square t-orthogonality
   and t-unitarity (`Matrix.IsTOrthogonal`, `Matrix.IsTUnitary`), and rectangular frontal-slice
   diagonality (`Matrix.IsFDiagonal`) with algebraic closure properties.
4. **Concatenations, Hadamard product, and Frobenius / entrywise norms**: mode-1 row concatenation
   `Matrix.tConcat1` and mode-2 column concatenation `Matrix.tConcat2` with partitioned `tMul` and
   orthonormality laws, entrywise Hadamard multiplication `Matrix.tHadamard` with identity
   `Matrix.tOnes`, and the real Frobenius inner product `Matrix.tFrobInner`, squared norm
   `Matrix.tFrobNormSq`, norm `Matrix.tFrobNorm`, and entrywise infinity norm `Matrix.tInfNorm`,
   including adjointness of `tMul`, first-slice trace identities, isometric invariance under
   `IsTOrthonormalCols`, and Pythagorean projection splitting.
5. **Concrete `Fin 2` / `Fin 3` witnesses (`p = 2`)**: positive and negative witnesses for
   `IsTOrthogonal`, `IsTSymmetric`, and `IsFDiagonal`, non-commutativity of `tMul` on `2 × 2 × 2`
   real tensors, and partitioned outer-product summation `tConcat2_tMul_tConcat1`.

## Main declarations

- `Matrix.tUnfold`, `Matrix.tFold`, `Matrix.tFold_tUnfold`, `Matrix.tUnfold_tFold`,
  `Matrix.tUnfoldLinearEquiv`, `Matrix.tCirc`, `Matrix.tCirc_injective`, `Matrix.tCirc_inj`.
- `Matrix.tMul`, `Matrix.tMul_eq_tFold_tCirc_tUnfold`, `Matrix.tCirc_tMul`, `Matrix.tMul_assoc`,
  `Matrix.tIdentity`, `Matrix.tIdentity_tMul`, `Matrix.tMul_tIdentity`, `Matrix.tCirc_tIdentity`,
  `Matrix.tTranspose`, `Matrix.tConjTranspose`, `Matrix.tTranspose_tMul`,
  `Matrix.tConjTranspose_tMul`, `Matrix.tCirc_tTranspose`, `Matrix.tCirc_tConjTranspose`.
- `Matrix.IsTSymmetric`, `Matrix.IsTOrthonormalCols`, `Matrix.IsTUnitaryCols`,
  `Matrix.IsTOrthonormalCols.tTranspose_tMul_of_eq_tMul`, `Matrix.IsTOrthogonal`,
  `Matrix.IsTUnitary`, `Matrix.IsFDiagonal`, `Matrix.IsFDiagonal.tMul`.
- `Matrix.tConcat1`, `Matrix.tConcat2`, `Matrix.tConcat1_tMul`, `Matrix.tMul_tConcat2`,
  `Matrix.tConcat2_tMul_tConcat1`, `Matrix.tConcat2_isTOrthonormalCols_iff`, `Matrix.tOnes`,
  `Matrix.tHadamard`, `Matrix.tFrobInner`, `Matrix.tFrobNormSq`, `Matrix.tFrobNorm`,
  `Matrix.tInfNorm`, `Matrix.tFrobNormSq_eq_sum_frobenius_norm_sq`,
  `Matrix.tFrobInner_tMul_left`, `Matrix.tFrobInner_tMul_right`,
  `Matrix.trace_firstSlice_tMul_comm`,
  `Matrix.tFrobNormSq_eq_trace_firstSlice_tTranspose_tMul`,
  `Matrix.tFrobNormSq_eq_trace_firstSlice_tMul_tTranspose`,
  `Matrix.IsTOrthonormalCols.tFrobNormSq_tMul`,
  `Matrix.IsTOrthonormalCols.tFrobNormSq_sub_proj`,
  `Matrix.tFrobNormSq_tConcat1`, `Matrix.tFrobNormSq_tConcat2`.
- `Matrix.exists_isTOrthogonal_fin_two`, `Matrix.exists_not_isTOrthogonal_fin_two`,
  `Matrix.exists_isTSymmetric_fin_two`, `Matrix.exists_not_isTSymmetric_fin_two`,
  `Matrix.exists_isFDiagonal_fin_three_two`, `Matrix.exists_not_isFDiagonal_fin_three_two`,
  `Matrix.exists_tMul_ne_comm_fin_two`, `Matrix.exists_tConcat2_tMul_tConcat1_fin_three`.

## References

* Salman Ahmadi-Asl, Naeim Rezaeian, Cesar F. Caiafa, Andre L. F. de Almeidad, *Efficient
  Techniques for Low-Rank Tensor Approximation and Applications in Robust Object Detection*,
  arXiv:2412.02598 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Mode-3 unfolding, folding, and block-circulant operators -/

section UnfoldFold

variable {m n : Type*} {p : ℕ} {R : Type*}

/-- Mode-3 block-column unfolding `unfold(X)` of a third-order tensor
`X : Fin p → Matrix m n R`, stacking its frontal slices vertically into `Matrix (Fin p × m) n R`. -/
def tUnfold (X : Fin p → Matrix m n R) : Matrix (Fin p × m) n R :=
  Matrix.of fun (k, i) j ↦ X k i j

/-- Definitional expansion of `Matrix.tUnfold`. -/
theorem tUnfold_def (X : Fin p → Matrix m n R) :
    tUnfold X = Matrix.of fun (k, i) j ↦ X k i j := rfl

@[simp, grind =]
theorem tUnfold_apply (X : Fin p → Matrix m n R) (x : Fin p × m) (j : n) :
    tUnfold X x j = X x.1 x.2 j := by cases x; rfl

/-- Mode-3 folding `fold(M)` recovering `Fin p → Matrix m n R` from `M : Matrix (Fin p × m) n R`. -/
def tFold (M : Matrix (Fin p × m) n R) : Fin p → Matrix m n R :=
  fun k ↦ Matrix.of fun i j ↦ M (k, i) j

/-- Definitional expansion of `Matrix.tFold`. -/
theorem tFold_def (M : Matrix (Fin p × m) n R) :
    tFold M = fun k ↦ Matrix.of fun i j ↦ M (k, i) j := rfl

@[simp, grind =]
theorem tFold_apply (M : Matrix (Fin p × m) n R) (k : Fin p) (i : m) (j : n) :
    tFold M k i j = M (k, i) j := rfl

/-- Folding is a left inverse to mode-3 unfolding. -/
@[simp, grind =]
theorem tFold_tUnfold (X : Fin p → Matrix m n R) : tFold (tUnfold X) = X := by ext k i j; simp

/-- Mode-3 unfolding is a right inverse to folding. -/
@[simp, grind =]
theorem tUnfold_tFold (M : Matrix (Fin p × m) n R) : tUnfold (tFold M) = M := by
  ext ⟨k, i⟩ j; simp

@[simp, grind =]
theorem tUnfold_zero [Zero R] : tUnfold (0 : Fin p → Matrix m n R) = 0 := by ext ⟨k, i⟩ j; simp

@[simp, grind =]
theorem tUnfold_add [Add R] (X Y : Fin p → Matrix m n R) :
    tUnfold (X + Y) = tUnfold X + tUnfold Y := by ext ⟨k, i⟩ j; simp

@[simp, grind =]
theorem tUnfold_sub [Sub R] (X Y : Fin p → Matrix m n R) :
    tUnfold (X - Y) = tUnfold X - tUnfold Y := by ext ⟨k, i⟩ j; simp

@[simp, grind =]
theorem tUnfold_smul {S : Type*} [SMul S R] (c : S) (X : Fin p → Matrix m n R) :
    tUnfold (c • X) = c • tUnfold X := by ext ⟨k, i⟩ j; simp

@[simp, grind =]
theorem tFold_zero [Zero R] : tFold (0 : Matrix (Fin p × m) n R) = 0 := by ext k i j; simp

@[simp, grind =]
theorem tFold_add [Add R] (M N : Matrix (Fin p × m) n R) :
    tFold (M + N) = tFold M + tFold N := by ext k i j; simp

@[simp, grind =]
theorem tFold_sub [Sub R] (M N : Matrix (Fin p × m) n R) :
    tFold (M - N) = tFold M - tFold N := by ext k i j; simp

@[simp, grind =]
theorem tFold_smul {S : Type*} [SMul S R] (c : S) (M : Matrix (Fin p × m) n R) :
    tFold (c • M) = c • tFold M := by ext k i j; simp

end UnfoldFold

/-- Mode-3 unfolding `Matrix.tUnfold` bundled as an `R`-linear equivalence
`(Fin p → Matrix m n R) ≃ₗ[R] Matrix (Fin p × m) n R`, with inverse `Matrix.tFold`. -/
def tUnfoldLinearEquiv (m n : Type*) (p : ℕ) (R : Type*) [Semiring R] :
    (Fin p → Matrix m n R) ≃ₗ[R] Matrix (Fin p × m) n R where
  toFun := tUnfold
  invFun := tFold
  left_inv := tFold_tUnfold
  right_inv := tUnfold_tFold
  map_add' := tUnfold_add
  map_smul' := tUnfold_smul

section UnfoldLinearEquivLemmas

variable {m n : Type*} {p : ℕ} {R : Type*} [Semiring R]

/-- Definitional expansion of `Matrix.tUnfoldLinearEquiv`. -/
theorem tUnfoldLinearEquiv_def :
    tUnfoldLinearEquiv m n p R =
      { toFun := tUnfold, invFun := tFold, left_inv := tFold_tUnfold, right_inv := tUnfold_tFold,
        map_add' := tUnfold_add, map_smul' := tUnfold_smul } := rfl

@[simp, grind =]
theorem tUnfoldLinearEquiv_apply (X : Fin p → Matrix m n R) :
    tUnfoldLinearEquiv m n p R X = tUnfold X := rfl

@[simp, grind =]
theorem tUnfoldLinearEquiv_symm_apply (M : Matrix (Fin p × m) n R) :
    (tUnfoldLinearEquiv m n p R).symm M = tFold M := rfl

end UnfoldLinearEquivLemmas

section BlockCirculant

variable {m n : Type*} {p : ℕ} {R : Type*}

/-- Block-circulant matrix `bcirc(X)` associated to `X : Fin p → Matrix m n R`, whose `(k, l)`
block is the frontal slice `X (k - l)` with index subtraction modulo `p` in `Fin p`. -/
def tCirc (X : Fin p → Matrix m n R) : Matrix (Fin p × m) (Fin p × n) R :=
  Matrix.of fun (k, i) (l, j) ↦ X (k - l) i j

/-- Definitional expansion of `Matrix.tCirc`. -/
theorem tCirc_def (X : Fin p → Matrix m n R) :
    tCirc X = Matrix.of fun (k, i) (l, j) ↦ X (k - l) i j := rfl

@[simp, grind =]
theorem tCirc_apply (X : Fin p → Matrix m n R) (x : Fin p × m) (y : Fin p × n) :
    tCirc X x y = X (x.1 - y.1) x.2 y.2 := by cases x; cases y; rfl

@[simp, grind =]
theorem tCirc_zero [Zero R] : tCirc (0 : Fin p → Matrix m n R) = 0 := by
  ext ⟨k, i⟩ ⟨l, j⟩; simp

@[simp, grind =]
theorem tCirc_add [Add R] (X Y : Fin p → Matrix m n R) :
    tCirc (X + Y) = tCirc X + tCirc Y := by ext ⟨k, i⟩ ⟨l, j⟩; simp

@[simp, grind =]
theorem tCirc_sub [Sub R] (X Y : Fin p → Matrix m n R) :
    tCirc (X - Y) = tCirc X - tCirc Y := by ext ⟨k, i⟩ ⟨l, j⟩; simp

@[simp, grind =]
theorem tCirc_smul {S : Type*} [SMul S R] (c : S) (X : Fin p → Matrix m n R) :
    tCirc (c • X) = c • tCirc X := by ext ⟨k, i⟩ ⟨l, j⟩; simp

variable [NeZero p] in
/-- The block-circulant embedding `Matrix.tCirc` is injective, as its zeroth block column
recovers `X`. -/
theorem tCirc_injective : Function.Injective (tCirc (m := m) (n := n) (p := p) (R := R)) := by
  intro X Y hXY; ext k i j; simpa using congrFun (congrFun hXY (k, i)) (0, j)

variable [NeZero p] in
/-- Equality of block-circulant matrices is equivalent to equality of the underlying tensors. -/
@[simp, grind =]
theorem tCirc_inj {X Y : Fin p → Matrix m n R} : tCirc X = tCirc Y ↔ X = Y :=
  tCirc_injective.eq_iff

end BlockCirculant

/-! ### 2. T-product (`tMul`), identity tensor (`tIdentity`), and transpose involutions -/

section TMulSemiring

variable {m n q r : Type*} {p : ℕ} {R : Type*}

/-- The Kilmer–Martin tensor-tensor product (`tMul`) of `X : Fin p → Matrix m n R` and
`Y : Fin p → Matrix n q R`, defined slicewise by circular matrix convolution
`(tMul X Y) k = ∑ j : Fin p, X (k - j) * Y j`. -/
def tMul [Fintype n] [Semiring R] (X : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) : Fin p → Matrix m q R :=
  fun k ↦ ∑ j : Fin p, X (k - j) * Y j

/-- Definitional expansion of `Matrix.tMul`. -/
theorem tMul_def [Fintype n] [Semiring R] (X : Fin p → Matrix m n R) (Y : Fin p → Matrix n q R) :
    tMul X Y = fun k ↦ ∑ j : Fin p, X (k - j) * Y j := rfl

@[simp, grind =]
theorem tMul_apply [Fintype n] [Semiring R] (X : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) (k : Fin p) :
    tMul X Y k = ∑ j : Fin p, X (k - j) * Y j := rfl

/-- Entrywise expansion of `Matrix.tMul`. -/
theorem tMul_entry [Fintype n] [Semiring R] (X : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) (k : Fin p) (a : m) (b : q) :
    tMul X Y k a b = ∑ j : Fin p, ∑ c : n, X (k - j) a c * Y j c b := by
  simp [Matrix.sum_apply, Matrix.mul_apply]

/-- **Block-circulant action formula**: `tMul X Y = tFold (tCirc X * tUnfold Y)`. -/
theorem tMul_eq_tFold_tCirc_tUnfold [Fintype n] [Semiring R] (X : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) :
    tMul X Y = tFold (tCirc X * tUnfold Y) := by
  ext k a b; rw [tMul_entry, tFold_apply, Matrix.mul_apply, Fintype.sum_prod_type]; rfl

variable [NeZero p]

/-- **Block-circulant homomorphism property**: `tCirc` intertwines `tMul` with ordinary matrix
multiplication. -/
@[simp, grind =]
theorem tCirc_tMul [Fintype n] [Semiring R] (X : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) :
    tCirc (tMul X Y) = tCirc X * tCirc Y := by
  ext ⟨k, a⟩ ⟨l, b⟩
  rw [tCirc_apply, tMul_entry, Matrix.mul_apply, Fintype.sum_prod_type]
  let e : Fin p ≃ Fin p :=
    { toFun := (· + l), invFun := (· - l),
      left_inv := fun j ↦ add_sub_cancel_right j l, right_inv := fun j ↦ sub_add_cancel j l }
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  have hsub : k - l - j = k - (j + l) := by abel
  have hadd : j + l - l = j := add_sub_cancel_right j l
  simp only [e, Equiv.coe_fn_mk, tCirc_apply, hsub, hadd]

/-- **Rectangular associativity of `Matrix.tMul`** over any semiring `R`. -/
theorem tMul_assoc [Fintype n] [Fintype q] [Semiring R] (X : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) (Z : Fin p → Matrix q r R) :
    tMul (tMul X Y) Z = tMul X (tMul Y Z) :=
  tCirc_injective (by simp [Matrix.mul_assoc])

@[simp, grind =]
theorem tMul_zero [Fintype n] [Semiring R] (X : Fin p → Matrix m n R) :
    tMul X (0 : Fin p → Matrix n q R) = 0 := tCirc_injective (by simp)

@[simp, grind =]
theorem zero_tMul [Fintype n] [Semiring R] (Y : Fin p → Matrix n q R) :
    tMul (0 : Fin p → Matrix m n R) Y = 0 := tCirc_injective (by simp)

/-- Right distributivity of `Matrix.tMul` over addition. -/
theorem tMul_add [Fintype n] [Semiring R] (X : Fin p → Matrix m n R)
    (Y₁ Y₂ : Fin p → Matrix n q R) :
    tMul X (Y₁ + Y₂) = tMul X Y₁ + tMul X Y₂ :=
  tCirc_injective (by simp [Matrix.mul_add])

/-- Left distributivity of `Matrix.tMul` over addition. -/
theorem add_tMul [Fintype n] [Semiring R] (X₁ X₂ : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) :
    tMul (X₁ + X₂) Y = tMul X₁ Y + tMul X₂ Y :=
  tCirc_injective (by simp [Matrix.add_mul])

/-- Left scalar compatibility `tMul (c • X) Y = c • tMul X Y`. -/
@[simp, grind =]
theorem smul_tMul {S : Type*} [Fintype n] [Semiring R] [Monoid S] [DistribMulAction S R]
    [IsScalarTower S R R] (c : S) (X : Fin p → Matrix m n R) (Y : Fin p → Matrix n q R) :
    tMul (c • X) Y = c • tMul X Y :=
  tCirc_injective (by simp)

/-- Right scalar compatibility `tMul X (c • Y) = c • tMul X Y`. -/
@[simp, grind =]
theorem tMul_smul {S : Type*} [Fintype n] [Semiring R] [Monoid S] [DistribMulAction S R]
    [SMulCommClass S R R] (X : Fin p → Matrix m n R) (c : S) (Y : Fin p → Matrix n q R) :
    tMul X (c • Y) = c • tMul X Y :=
  tCirc_injective (by simp)

/-- `Matrix.tMul` distributes on the left over finite sums in its second argument. -/
theorem tMul_sum {ι : Type*} [Fintype n] [Semiring R] (s : Finset ι) (X : Fin p → Matrix m n R)
    (f : ι → Fin p → Matrix n q R) :
    tMul X (∑ i ∈ s, f i) = ∑ i ∈ s, tMul X (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, tMul_add, ih, Finset.sum_insert hi]

/-- `Matrix.tMul` distributes on the right over finite sums in its first argument. -/
theorem sum_tMul {ι : Type*} [Fintype n] [Semiring R] (s : Finset ι)
    (f : ι → Fin p → Matrix m n R) (Y : Fin p → Matrix n q R) :
    tMul (∑ i ∈ s, f i) Y = ∑ i ∈ s, tMul (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, add_tMul, ih, Finset.sum_insert hi]

/-- Right distributivity of `Matrix.tMul` over subtraction. -/
theorem tMul_sub [Fintype n] [Ring R] (X : Fin p → Matrix m n R)
    (Y₁ Y₂ : Fin p → Matrix n q R) :
    tMul X (Y₁ - Y₂) = tMul X Y₁ - tMul X Y₂ :=
  tCirc_injective (by simp [Matrix.mul_sub])

/-- Left distributivity of `Matrix.tMul` over subtraction. -/
theorem sub_tMul [Fintype n] [Ring R] (X₁ X₂ : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) :
    tMul (X₁ - X₂) Y = tMul X₁ Y - tMul X₂ Y :=
  tCirc_injective (by simp [Matrix.sub_mul])

end TMulSemiring

/-- The `m × m × p` identity tensor `I_{m × m × p}` whose zeroth frontal slice is `1` and whose
remaining frontal slices are `0`. -/
def tIdentity (m : Type*) (p : ℕ) [NeZero p] (R : Type*) [DecidableEq m] [Zero R] [One R] :
    Fin p → Matrix m m R :=
  fun k ↦ if k = 0 then 1 else 0

section TIdentityLemmas

variable {m n : Type*} {p : ℕ} [NeZero p] {R : Type*}

/-- Definitional expansion of `Matrix.tIdentity`. -/
theorem tIdentity_def [DecidableEq m] [Zero R] [One R] :
    tIdentity m p R = fun k ↦ if k = 0 then 1 else 0 := rfl

@[simp, grind =]
theorem tIdentity_apply [DecidableEq m] [Zero R] [One R] (k : Fin p) :
    tIdentity m p R k = if k = 0 then 1 else 0 := rfl

/-- The block-circulant matrix of `Matrix.tIdentity m p R` is the identity matrix. -/
@[simp, grind =]
theorem tCirc_tIdentity [DecidableEq m] [Zero R] [One R] :
    tCirc (tIdentity m p R) = 1 := by
  ext ⟨k, i⟩ ⟨l, j⟩
  by_cases hkl : k = l
  · subst hkl; simp [Matrix.one_apply]
  · simp [hkl, sub_ne_zero.mpr hkl]

/-- Left multiplicative identity law for `Matrix.tIdentity` under `Matrix.tMul`. -/
@[simp, grind =]
theorem tIdentity_tMul [Fintype m] [DecidableEq m] [Semiring R] (X : Fin p → Matrix m n R) :
    tMul (tIdentity m p R) X = X := tCirc_injective (by simp)

/-- Right multiplicative identity law for `Matrix.tIdentity` under `Matrix.tMul`. -/
@[simp, grind =]
theorem tMul_tIdentity [Fintype n] [DecidableEq n] [Semiring R] (X : Fin p → Matrix m n R) :
    tMul X (tIdentity n p R) = X := tCirc_injective (by simp)

end TIdentityLemmas

section TTranspose

variable {m n q : Type*} {p : ℕ} {R : Type*}

/-- Mode-3 reversed tensor transpose `Xᵀ`: frontal slice `k` is `(X (-k))ᵀ`. -/
def tTranspose (X : Fin p → Matrix m n R) : Fin p → Matrix n m R :=
  fun k ↦ (X (-k))ᵀ

/-- Mode-3 reversed conjugate transpose `Xᴴ`: frontal slice `k` is `(X (-k))ᴴ`. -/
def tConjTranspose [Star R] (X : Fin p → Matrix m n R) : Fin p → Matrix n m R :=
  fun k ↦ (X (-k))ᴴ

/-- Definitional expansion of `Matrix.tTranspose`. -/
theorem tTranspose_def (X : Fin p → Matrix m n R) : tTranspose X = fun k ↦ (X (-k))ᵀ := rfl

@[simp, grind =]
theorem tTranspose_apply (X : Fin p → Matrix m n R) (k : Fin p) :
    tTranspose X k = (X (-k))ᵀ := rfl

/-- Definitional expansion of `Matrix.tConjTranspose`. -/
theorem tConjTranspose_def [Star R] (X : Fin p → Matrix m n R) :
    tConjTranspose X = fun k ↦ (X (-k))ᴴ := rfl

@[simp, grind =]
theorem tConjTranspose_apply [Star R] (X : Fin p → Matrix m n R) (k : Fin p) :
    tConjTranspose X k = (X (-k))ᴴ := rfl

/-- `Matrix.tTranspose` is an involution. -/
@[simp, grind =]
theorem tTranspose_tTranspose (X : Fin p → Matrix m n R) :
    tTranspose (tTranspose X) = X := by ext k i j; simp

/-- `Matrix.tConjTranspose` is an involution over any `InvolutiveStar` type. -/
@[simp, grind =]
theorem tConjTranspose_tConjTranspose [InvolutiveStar R] (X : Fin p → Matrix m n R) :
    tConjTranspose (tConjTranspose X) = X := by ext k i j; simp

/-- Over a type with `TrivialStar` (such as `ℝ`), `tConjTranspose` coincides with `tTranspose`. -/
theorem tConjTranspose_eq_tTranspose_of_trivial [Star R] [TrivialStar R]
    (X : Fin p → Matrix m n R) :
    tConjTranspose X = tTranspose X := by ext k i j; simp

@[simp, grind =]
theorem tTranspose_zero [Zero R] : tTranspose (0 : Fin p → Matrix m n R) = 0 := by ext k i j; simp

@[simp, grind =]
theorem tTranspose_add [Add R] (X Y : Fin p → Matrix m n R) :
    tTranspose (X + Y) = tTranspose X + tTranspose Y := by ext k i j; simp

@[simp, grind =]
theorem tTranspose_sub [Sub R] (X Y : Fin p → Matrix m n R) :
    tTranspose (X - Y) = tTranspose X - tTranspose Y := by ext k i j; simp

@[simp, grind =]
theorem tTranspose_smul {S : Type*} [SMul S R] (c : S) (X : Fin p → Matrix m n R) :
    tTranspose (c • X) = c • tTranspose X := by ext k i j; simp

@[simp, grind =]
theorem tConjTranspose_zero [AddMonoid R] [StarAddMonoid R] :
    tConjTranspose (0 : Fin p → Matrix m n R) = 0 := by ext k i j; simp

@[simp, grind =]
theorem tConjTranspose_add [AddMonoid R] [StarAddMonoid R] (X Y : Fin p → Matrix m n R) :
    tConjTranspose (X + Y) = tConjTranspose X + tConjTranspose Y := by ext k i j; simp

@[simp, grind =]
theorem tConjTranspose_sub [AddGroup R] [StarAddMonoid R] (X Y : Fin p → Matrix m n R) :
    tConjTranspose (X - Y) = tConjTranspose X - tConjTranspose Y := by ext k i j; simp

@[simp, grind =]
theorem tConjTranspose_smul {S : Type*} [Star S] [Star R] [SMul S R] [StarModule S R]
    (c : S) (X : Fin p → Matrix m n R) :
    tConjTranspose (c • X) = star c • tConjTranspose X := by ext k i j; simp

variable [NeZero p]

/-- `Matrix.tCirc` intertwines `Matrix.tTranspose` with matrix transposition. -/
@[simp, grind =]
theorem tCirc_tTranspose (X : Fin p → Matrix m n R) :
    tCirc (tTranspose X) = (tCirc X)ᵀ := by ext ⟨k, i⟩ ⟨l, j⟩; simp [neg_sub]

/-- `Matrix.tCirc` intertwines `Matrix.tConjTranspose` with matrix conjugate transposition. -/
@[simp, grind =]
theorem tCirc_tConjTranspose [Star R] (X : Fin p → Matrix m n R) :
    tCirc (tConjTranspose X) = (tCirc X)ᴴ := by ext ⟨k, i⟩ ⟨l, j⟩; simp [neg_sub]

/-- Reverse-order multiplicativity of `Matrix.tTranspose` with respect to `Matrix.tMul` over a
commutative semiring. -/
theorem tTranspose_tMul [Fintype n] [CommSemiring R] (X : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) :
    tTranspose (tMul X Y) = tMul (tTranspose Y) (tTranspose X) :=
  tCirc_injective (by simp [Matrix.transpose_mul])

/-- Reverse-order multiplicativity of `Matrix.tConjTranspose` with respect to `Matrix.tMul` over a
star semiring. -/
theorem tConjTranspose_tMul [Fintype n] [Semiring R] [StarRing R] (X : Fin p → Matrix m n R)
    (Y : Fin p → Matrix n q R) :
    tConjTranspose (tMul X Y) = tMul (tConjTranspose Y) (tConjTranspose X) :=
  tCirc_injective (by simp [Matrix.conjTranspose_mul])

/-- The identity tensor `Matrix.tIdentity` is fixed by `Matrix.tTranspose`. -/
@[simp, grind =]
theorem tTranspose_tIdentity [DecidableEq m] [Zero R] [One R] :
    tTranspose (tIdentity m p R) = tIdentity m p R := by
  ext k : 1
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, neg_eq_zero.not.mpr hk]

/-- The identity tensor `Matrix.tIdentity` is fixed by `Matrix.tConjTranspose`. -/
@[simp, grind =]
theorem tConjTranspose_tIdentity [DecidableEq m] [Semiring R] [StarRing R] :
    tConjTranspose (tIdentity m p R) = tIdentity m p R :=
  tCirc_injective (by simp)

end TTranspose

/-! ### 3. Structural tensor predicates (`IsTSymmetric`, `IsTOrthonormalCols`, `IsFDiagonal`) -/

section TensorPredicates

variable {m n q : Type*} {p : ℕ} {R : Type*}

/-- A square third-order tensor `X : Fin p → Matrix m m R` is *t-symmetric* if `tTranspose X = X`.
-/
def IsTSymmetric (X : Fin p → Matrix m m R) : Prop :=
  tTranspose X = X

/-- Definitional characterization of `Matrix.IsTSymmetric`. -/
theorem isTSymmetric_def (X : Fin p → Matrix m m R) :
    IsTSymmetric X ↔ tTranspose X = X := Iff.rfl

@[simp, grind =]
theorem isTSymmetric_iff {X : Fin p → Matrix m m R} :
    IsTSymmetric X ↔ tTranspose X = X := Iff.rfl

/-- The zero tensor is t-symmetric. -/
theorem isTSymmetric_zero [Zero R] : IsTSymmetric (0 : Fin p → Matrix m m R) := by simp

/-- Sums of t-symmetric tensors are t-symmetric. -/
theorem IsTSymmetric.add [Add R] {X Y : Fin p → Matrix m m R} (hX : IsTSymmetric X)
    (hY : IsTSymmetric Y) : IsTSymmetric (X + Y) := by
  rw [isTSymmetric_iff] at hX hY ⊢; rw [tTranspose_add, hX, hY]

/-- Scalar multiples of t-symmetric tensors are t-symmetric. -/
theorem IsTSymmetric.smul {S : Type*} [SMul S R] (c : S) {X : Fin p → Matrix m m R}
    (hX : IsTSymmetric X) : IsTSymmetric (c • X) := by
  rw [isTSymmetric_iff] at hX ⊢; rw [tTranspose_smul, hX]

variable [NeZero p]

/-- The identity tensor `Matrix.tIdentity` is t-symmetric. -/
theorem isTSymmetric_tIdentity [DecidableEq m] [Zero R] [One R] :
    IsTSymmetric (tIdentity m p R) := by simp

/-- A tensor `Q : Fin p → Matrix m n R` has *t-orthonormal lateral slices* (`IsTOrthonormalCols`)
if `tMul (tTranspose Q) Q = tIdentity n p R`. -/
def IsTOrthonormalCols [Fintype m] [DecidableEq n] [Semiring R] (Q : Fin p → Matrix m n R) : Prop :=
  Matrix.tMul (tTranspose Q) Q = tIdentity n p R

/-- Definitional characterization of `Matrix.IsTOrthonormalCols`. -/
theorem isTOrthonormalCols_def [Fintype m] [DecidableEq n] [Semiring R]
    (Q : Fin p → Matrix m n R) :
    IsTOrthonormalCols Q ↔ Matrix.tMul (tTranspose Q) Q = tIdentity n p R := Iff.rfl

@[simp, grind =]
theorem isTOrthonormalCols_iff [Fintype m] [DecidableEq n] [Semiring R]
    {Q : Fin p → Matrix m n R} :
    IsTOrthonormalCols Q ↔ Matrix.tMul (tTranspose Q) Q = tIdentity n p R := Iff.rfl

/-- The identity tensor has t-orthonormal lateral slices. -/
theorem isTOrthonormalCols_tIdentity [Fintype m] [DecidableEq m] [Semiring R] :
    IsTOrthonormalCols (tIdentity m p R) := by simp

/-- Closure of `Matrix.IsTOrthonormalCols` under `Matrix.tMul` over a commutative semiring. -/
theorem IsTOrthonormalCols.tMul [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq q]
    [CommSemiring R] {Q₁ : Fin p → Matrix m n R} {Q₂ : Fin p → Matrix n q R}
    (hQ₁ : IsTOrthonormalCols Q₁) (hQ₂ : IsTOrthonormalCols Q₂) :
    IsTOrthonormalCols (Matrix.tMul Q₁ Q₂) := by
  rw [isTOrthonormalCols_iff] at hQ₁ hQ₂ ⊢
  rw [tTranspose_tMul, tMul_assoc, ← tMul_assoc (tTranspose Q₁), hQ₁, tIdentity_tMul, hQ₂]

/-- Left recovery of the right factor `R₀` from `M = tMul Q R₀` when `IsTOrthonormalCols Q`. -/
theorem IsTOrthonormalCols.tTranspose_tMul_of_eq_tMul [Fintype m] [Fintype n] [DecidableEq n]
    [Semiring R] {Q : Fin p → Matrix m n R} {M : Fin p → Matrix m q R} {R₀ : Fin p → Matrix n q R}
    (hQ : IsTOrthonormalCols Q) (hM : M = Matrix.tMul Q R₀) :
    Matrix.tMul (tTranspose Q) M = R₀ := by
  rw [hM, ← tMul_assoc, isTOrthonormalCols_iff.mp hQ, tIdentity_tMul]

/-- A tensor `U : Fin p → Matrix m n R` has *t-unitary lateral slices* (`IsTUnitaryCols`) if
`tMul (tConjTranspose U) U = tIdentity n p R`. -/
def IsTUnitaryCols [Fintype m] [DecidableEq n] [Semiring R] [Star R]
    (U : Fin p → Matrix m n R) : Prop :=
  Matrix.tMul (tConjTranspose U) U = tIdentity n p R

/-- Definitional characterization of `Matrix.IsTUnitaryCols`. -/
theorem isTUnitaryCols_def [Fintype m] [DecidableEq n] [Semiring R] [Star R]
    (U : Fin p → Matrix m n R) :
    IsTUnitaryCols U ↔ Matrix.tMul (tConjTranspose U) U = tIdentity n p R := Iff.rfl

@[simp, grind =]
theorem isTUnitaryCols_iff [Fintype m] [DecidableEq n] [Semiring R] [Star R]
    {U : Fin p → Matrix m n R} :
    IsTUnitaryCols U ↔ Matrix.tMul (tConjTranspose U) U = tIdentity n p R := Iff.rfl

/-- The identity tensor has t-unitary lateral slices. -/
theorem isTUnitaryCols_tIdentity [Fintype m] [DecidableEq m] [Semiring R] [StarRing R] :
    IsTUnitaryCols (tIdentity m p R) := by simp

/-- Closure of `Matrix.IsTUnitaryCols` under `Matrix.tMul` over a star semiring. -/
theorem IsTUnitaryCols.tMul [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq q]
    [Semiring R] [StarRing R] {U₁ : Fin p → Matrix m n R} {U₂ : Fin p → Matrix n q R}
    (hU₁ : IsTUnitaryCols U₁) (hU₂ : IsTUnitaryCols U₂) :
    IsTUnitaryCols (Matrix.tMul U₁ U₂) := by
  rw [isTUnitaryCols_iff] at hU₁ hU₂ ⊢
  rw [tConjTranspose_tMul, tMul_assoc, ← tMul_assoc (tConjTranspose U₁), hU₁, tIdentity_tMul, hU₂]

/-- Left recovery of `R₀` from `M = tMul U R₀` when `IsTUnitaryCols U`. -/
theorem IsTUnitaryCols.tConjTranspose_tMul_of_eq_tMul [Fintype m] [Fintype n] [DecidableEq n]
    [Semiring R] [Star R] {U : Fin p → Matrix m n R} {M : Fin p → Matrix m q R}
    {R₀ : Fin p → Matrix n q R} (hU : IsTUnitaryCols U) (hM : M = Matrix.tMul U R₀) :
    Matrix.tMul (tConjTranspose U) M = R₀ := by
  rw [hM, ← tMul_assoc, isTUnitaryCols_iff.mp hU, tIdentity_tMul]

/-- A square tensor `Q : Fin p → Matrix m m R` is *t-orthogonal* (`IsTOrthogonal`) if both
`tMul (tTranspose Q) Q = tIdentity m p R` and `tMul Q (tTranspose Q) = tIdentity m p R`. -/
def IsTOrthogonal [Fintype m] [DecidableEq m] [Semiring R] (Q : Fin p → Matrix m m R) : Prop :=
  Matrix.tMul (tTranspose Q) Q = tIdentity m p R ∧ Matrix.tMul Q (tTranspose Q) = tIdentity m p R

/-- Definitional characterization of `Matrix.IsTOrthogonal`. -/
theorem isTOrthogonal_def [Fintype m] [DecidableEq m] [Semiring R] (Q : Fin p → Matrix m m R) :
    IsTOrthogonal Q ↔
      Matrix.tMul (tTranspose Q) Q = tIdentity m p R ∧
        Matrix.tMul Q (tTranspose Q) = tIdentity m p R := Iff.rfl

@[simp, grind =]
theorem isTOrthogonal_iff [Fintype m] [DecidableEq m] [Semiring R] {Q : Fin p → Matrix m m R} :
    IsTOrthogonal Q ↔
      Matrix.tMul (tTranspose Q) Q = tIdentity m p R ∧
        Matrix.tMul Q (tTranspose Q) = tIdentity m p R := Iff.rfl

/-- Every t-orthogonal tensor has t-orthonormal lateral slices. -/
theorem IsTOrthogonal.isTOrthonormalCols [Fintype m] [DecidableEq m] [Semiring R]
    {Q : Fin p → Matrix m m R} (hQ : IsTOrthogonal Q) : IsTOrthonormalCols Q := hQ.1

/-- The identity tensor is t-orthogonal. -/
theorem isTOrthogonal_tIdentity [Fintype m] [DecidableEq m] [Semiring R] :
    IsTOrthogonal (tIdentity m p R) := by simp

/-- `Matrix.IsTOrthogonal` is preserved by `Matrix.tTranspose`. -/
theorem IsTOrthogonal.tTranspose [Fintype m] [DecidableEq m] [Semiring R]
    {Q : Fin p → Matrix m m R} (hQ : IsTOrthogonal Q) : IsTOrthogonal (Matrix.tTranspose Q) :=
  ⟨by simpa using hQ.2, by simpa using hQ.1⟩

/-- Closure of `Matrix.IsTOrthogonal` under `Matrix.tMul` over a commutative semiring. -/
theorem IsTOrthogonal.tMul [Fintype m] [DecidableEq m] [CommSemiring R]
    {Q₁ Q₂ : Fin p → Matrix m m R} (hQ₁ : IsTOrthogonal Q₁) (hQ₂ : IsTOrthogonal Q₂) :
    IsTOrthogonal (Matrix.tMul Q₁ Q₂) :=
  ⟨hQ₁.isTOrthonormalCols.tMul hQ₂.isTOrthonormalCols, by
    rw [tTranspose_tMul, tMul_assoc, ← tMul_assoc Q₂, hQ₂.2, tIdentity_tMul, hQ₁.2]⟩

/-- Over a commutative ring, left t-orthonormality of a square tensor suffices for two-sided
t-orthogonality (`IsTOrthogonal Q ↔ IsTOrthonormalCols Q`). -/
theorem isTOrthogonal_iff_isTOrthonormalCols [Fintype m] [DecidableEq m] [CommRing R]
    {Q : Fin p → Matrix m m R} :
    IsTOrthogonal Q ↔ IsTOrthonormalCols Q := by
  refine ⟨IsTOrthogonal.isTOrthonormalCols, fun hQ ↦ ⟨hQ, tCirc_injective ?_⟩⟩
  have hcirc : (tCirc Q)ᵀ * tCirc Q = 1 := by
    simpa using congrArg tCirc (isTOrthonormalCols_iff.mp hQ)
  simpa using mul_eq_one_comm.mp hcirc

/-- A square tensor `U : Fin p → Matrix m m R` is *t-unitary* (`IsTUnitary`) if both
`tMul (tConjTranspose U) U = tIdentity m p R` and `tMul U (tConjTranspose U) = tIdentity m p R`. -/
def IsTUnitary [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    (U : Fin p → Matrix m m R) : Prop :=
  Matrix.tMul (tConjTranspose U) U = tIdentity m p R ∧
    Matrix.tMul U (tConjTranspose U) = tIdentity m p R

/-- Definitional characterization of `Matrix.IsTUnitary`. -/
theorem isTUnitary_def [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    (U : Fin p → Matrix m m R) :
    IsTUnitary U ↔
      Matrix.tMul (tConjTranspose U) U = tIdentity m p R ∧
        Matrix.tMul U (tConjTranspose U) = tIdentity m p R := Iff.rfl

@[simp, grind =]
theorem isTUnitary_iff [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    {U : Fin p → Matrix m m R} :
    IsTUnitary U ↔
      Matrix.tMul (tConjTranspose U) U = tIdentity m p R ∧
        Matrix.tMul U (tConjTranspose U) = tIdentity m p R := Iff.rfl

/-- Every t-unitary tensor has t-unitary lateral slices. -/
theorem IsTUnitary.isTUnitaryCols [Fintype m] [DecidableEq m] [Semiring R] [Star R]
    {U : Fin p → Matrix m m R} (hU : IsTUnitary U) : IsTUnitaryCols U := hU.1

/-- The identity tensor is t-unitary over any star semiring. -/
theorem isTUnitary_tIdentity [Fintype m] [DecidableEq m] [Semiring R] [StarRing R] :
    IsTUnitary (tIdentity m p R) := by simp

/-- `Matrix.IsTUnitary` is preserved by `Matrix.tConjTranspose` over an `InvolutiveStar`
semiring. -/
theorem IsTUnitary.tConjTranspose [Fintype m] [DecidableEq m] [Semiring R] [InvolutiveStar R]
    {U : Fin p → Matrix m m R} (hU : IsTUnitary U) : IsTUnitary (Matrix.tConjTranspose U) :=
  ⟨by simpa using hU.2, by simpa using hU.1⟩

/-- Closure of `Matrix.IsTUnitary` under `Matrix.tMul` over a star semiring. -/
theorem IsTUnitary.tMul [Fintype m] [DecidableEq m] [Semiring R] [StarRing R]
    {U₁ U₂ : Fin p → Matrix m m R} (hU₁ : IsTUnitary U₁) (hU₂ : IsTUnitary U₂) :
    IsTUnitary (Matrix.tMul U₁ U₂) :=
  ⟨hU₁.isTUnitaryCols.tMul hU₂.isTUnitaryCols, by
    rw [tConjTranspose_tMul, tMul_assoc, ← tMul_assoc U₂, hU₂.2, tIdentity_tMul, hU₁.2]⟩

end TensorPredicates

section FDiagonal

/-- A third-order tensor `S : Fin p → Matrix (Fin m) (Fin n) R` is *f-diagonal* (`IsFDiagonal`)
if every frontal slice `S k` vanishes off the main diagonal (`(i : ℕ) ≠ (j : ℕ)`). -/
def IsFDiagonal {m n p : ℕ} {R : Type*} [Zero R] (S : Fin p → Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ k : Fin p, ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) ≠ (j : ℕ) → S k i j = 0

/-- Definitional characterization of `Matrix.IsFDiagonal`. -/
theorem isFDiagonal_def {m n p : ℕ} {R : Type*} [Zero R]
    (S : Fin p → Matrix (Fin m) (Fin n) R) :
    IsFDiagonal S ↔ ∀ k : Fin p, ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) ≠ (j : ℕ) → S k i j = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isFDiagonal_iff {m n p : ℕ} {R : Type*} [Zero R]
    {S : Fin p → Matrix (Fin m) (Fin n) R} :
    IsFDiagonal S ↔ ∀ k : Fin p, ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) ≠ (j : ℕ) → S k i j = 0 :=
  Iff.rfl

/-- The zero tensor is f-diagonal. -/
theorem isFDiagonal_zero {m n p : ℕ} {R : Type*} [Zero R] :
    IsFDiagonal (0 : Fin p → Matrix (Fin m) (Fin n) R) := by simp

/-- The identity tensor `Matrix.tIdentity (Fin m) p R` is f-diagonal. -/
theorem isFDiagonal_tIdentity {m p : ℕ} [NeZero p] {R : Type*} [Zero R] [One R] :
    IsFDiagonal (tIdentity (Fin m) p R) := by
  intro k i j hij
  have hne : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
  by_cases hk : k = 0 <;> simp [hk, hne]

/-- Sums of f-diagonal tensors are f-diagonal. -/
theorem IsFDiagonal.add {m n p : ℕ} {R : Type*} [AddZeroClass R]
    {S₁ S₂ : Fin p → Matrix (Fin m) (Fin n) R} (h₁ : IsFDiagonal S₁) (h₂ : IsFDiagonal S₂) :
    IsFDiagonal (S₁ + S₂) := fun k i j hij ↦ by simp [h₁ k i j hij, h₂ k i j hij]

/-- Scalar multiples of f-diagonal tensors are f-diagonal. -/
theorem IsFDiagonal.smul {m n p : ℕ} {M R : Type*} [Zero R] [SMulZeroClass M R] (c : M)
    {S : Fin p → Matrix (Fin m) (Fin n) R} (hS : IsFDiagonal S) :
    IsFDiagonal (c • S) := fun k i j hij ↦ by simp [hS k i j hij]

/-- Rectangular products of f-diagonal tensors under `Matrix.tMul` remain f-diagonal. -/
theorem IsFDiagonal.tMul {m n q p : ℕ} {R : Type*} [Semiring R]
    {S₁ : Fin p → Matrix (Fin m) (Fin n) R} {S₂ : Fin p → Matrix (Fin n) (Fin q) R}
    (h₁ : IsFDiagonal S₁) (h₂ : IsFDiagonal S₂) :
    IsFDiagonal (Matrix.tMul S₁ S₂) := by
  intro k i l hil
  rw [tMul_entry]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hic : (i : ℕ) = (c : ℕ)
  · rw [h₂ j c l (hic ▸ hil), mul_zero]
  · rw [h₁ (k - j) i c hic, zero_mul]

/-- The tensor transpose of an f-diagonal tensor is f-diagonal. -/
theorem IsFDiagonal.tTranspose {m n p : ℕ} {R : Type*} [Zero R]
    {S : Fin p → Matrix (Fin m) (Fin n) R} (hS : IsFDiagonal S) :
    IsFDiagonal (Matrix.tTranspose S) := fun k i j hij ↦ hS (-k) j i hij.symm

end FDiagonal

/-! ### 4. Mode-1 / mode-2 concatenations, Hadamard product, and Frobenius / infinity norms -/

section Concatenation

variable {m n q : Type*} {m₁ m₂ n₁ n₂ q₁ q₂ p : ℕ} {R : Type*}

/-- Mode-1 (row / horizontal-slice) concatenation of `A : Fin p → Matrix (Fin m₁) n R` and
`B : Fin p → Matrix (Fin m₂) n R` into `Fin p → Matrix (Fin (m₁ + m₂)) n R` by reindexing
`Matrix.fromRows (A k) (B k)` along `finSumFinEquiv.symm`. -/
def tConcat1 (A : Fin p → Matrix (Fin m₁) n R) (B : Fin p → Matrix (Fin m₂) n R) :
    Fin p → Matrix (Fin (m₁ + m₂)) n R :=
  fun k ↦ (fromRows (A k) (B k)).submatrix finSumFinEquiv.symm id

/-- Definitional expansion of `Matrix.tConcat1`. -/
theorem tConcat1_def (A : Fin p → Matrix (Fin m₁) n R) (B : Fin p → Matrix (Fin m₂) n R) :
    tConcat1 A B = fun k ↦ (fromRows (A k) (B k)).submatrix finSumFinEquiv.symm id := rfl

@[simp, grind =]
theorem tConcat1_apply (A : Fin p → Matrix (Fin m₁) n R) (B : Fin p → Matrix (Fin m₂) n R)
    (k : Fin p) :
    tConcat1 A B k = (fromRows (A k) (B k)).submatrix finSumFinEquiv.symm id := rfl

/-- Evaluation of `Matrix.tConcat1` on the top `Fin m₁` block (`Fin.castAdd m₂ i`). -/
theorem tConcat1_castAdd (A : Fin p → Matrix (Fin m₁) n R) (B : Fin p → Matrix (Fin m₂) n R)
    (k : Fin p) (i : Fin m₁) (j : n) :
    tConcat1 A B k (Fin.castAdd m₂ i) j = A k i j := by simp

/-- Evaluation of `Matrix.tConcat1` on the bottom `Fin m₂` block (`Fin.natAdd m₁ i`). -/
theorem tConcat1_natAdd (A : Fin p → Matrix (Fin m₁) n R) (B : Fin p → Matrix (Fin m₂) n R)
    (k : Fin p) (i : Fin m₂) (j : n) :
    tConcat1 A B k (Fin.natAdd m₁ i) j = B k i j := by simp

@[simp, grind =]
theorem tConcat1_zero [Zero R] :
    tConcat1 (0 : Fin p → Matrix (Fin m₁) n R) (0 : Fin p → Matrix (Fin m₂) n R) = 0 := by
  ext k i j; obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;> simp

/-- Mode-2 (column / lateral-slice) concatenation of `A : Fin p → Matrix m (Fin n₁) R` and
`B : Fin p → Matrix m (Fin n₂) R` into `Fin p → Matrix m (Fin (n₁ + n₂)) R` by reindexing
`Matrix.fromCols (A k) (B k)` along `finSumFinEquiv.symm`. -/
def tConcat2 (A : Fin p → Matrix m (Fin n₁) R) (B : Fin p → Matrix m (Fin n₂) R) :
    Fin p → Matrix m (Fin (n₁ + n₂)) R :=
  fun k ↦ (fromCols (A k) (B k)).submatrix id finSumFinEquiv.symm

/-- Definitional expansion of `Matrix.tConcat2`. -/
theorem tConcat2_def (A : Fin p → Matrix m (Fin n₁) R) (B : Fin p → Matrix m (Fin n₂) R) :
    tConcat2 A B = fun k ↦ (fromCols (A k) (B k)).submatrix id finSumFinEquiv.symm := rfl

@[simp, grind =]
theorem tConcat2_apply (A : Fin p → Matrix m (Fin n₁) R) (B : Fin p → Matrix m (Fin n₂) R)
    (k : Fin p) :
    tConcat2 A B k = (fromCols (A k) (B k)).submatrix id finSumFinEquiv.symm := rfl

/-- Evaluation of `Matrix.tConcat2` on the left `Fin n₁` block (`Fin.castAdd n₂ j`). -/
theorem tConcat2_castAdd (A : Fin p → Matrix m (Fin n₁) R) (B : Fin p → Matrix m (Fin n₂) R)
    (k : Fin p) (i : m) (j : Fin n₁) :
    tConcat2 A B k i (Fin.castAdd n₂ j) = A k i j := by simp

/-- Evaluation of `Matrix.tConcat2` on the right `Fin n₂` block (`Fin.natAdd n₁ j`). -/
theorem tConcat2_natAdd (A : Fin p → Matrix m (Fin n₁) R) (B : Fin p → Matrix m (Fin n₂) R)
    (k : Fin p) (i : m) (j : Fin n₂) :
    tConcat2 A B k i (Fin.natAdd n₁ j) = B k i j := by simp

@[simp, grind =]
theorem tConcat2_zero [Zero R] :
    tConcat2 (0 : Fin p → Matrix m (Fin n₁) R) (0 : Fin p → Matrix m (Fin n₂) R) = 0 := by
  ext k i j; obtain ⟨j' | j', rfl⟩ := finSumFinEquiv.surjective j <;> simp

/-- `Matrix.tTranspose` converts mode-1 concatenation `tConcat1` into mode-2 concatenation
`tConcat2`. -/
theorem tTranspose_tConcat1 (A : Fin p → Matrix (Fin m₁) n R)
    (B : Fin p → Matrix (Fin m₂) n R) :
    tTranspose (tConcat1 A B) = tConcat2 (tTranspose A) (tTranspose B) := by
  ext k : 1
  rw [tTranspose_apply, tConcat1_apply, transpose_submatrix, transpose_fromRows, tConcat2_apply,
    tTranspose_apply, tTranspose_apply]

/-- `Matrix.tTranspose` converts mode-2 concatenation `tConcat2` into mode-1 concatenation
`tConcat1`. -/
theorem tTranspose_tConcat2 (A : Fin p → Matrix m (Fin n₁) R)
    (B : Fin p → Matrix m (Fin n₂) R) :
    tTranspose (tConcat2 A B) = tConcat1 (tTranspose A) (tTranspose B) := by
  ext k : 1
  rw [tTranspose_apply, tConcat2_apply, transpose_submatrix, transpose_fromCols, tConcat1_apply,
    tTranspose_apply, tTranspose_apply]

/-- Left mode-1 partitioned product law:
`tMul (tConcat1 A B) C = tConcat1 (tMul A C) (tMul B C)`. -/
theorem tConcat1_tMul [Fintype n] [Semiring R] (A : Fin p → Matrix (Fin m₁) n R)
    (B : Fin p → Matrix (Fin m₂) n R) (C : Fin p → Matrix n q R) :
    tMul (tConcat1 A B) C = tConcat1 (tMul A C) (tMul B C) := by
  ext k i c
  obtain ⟨i' | i', rfl⟩ := finSumFinEquiv.surjective i <;> simp [Matrix.sum_apply, Matrix.mul_apply]

/-- Right mode-2 partitioned product law:
`tMul A (tConcat2 B C) = tConcat2 (tMul A B) (tMul A C)`. -/
theorem tMul_tConcat2 [Fintype n] [Semiring R] (A : Fin p → Matrix m n R)
    (B : Fin p → Matrix n (Fin q₁) R) (C : Fin p → Matrix n (Fin q₂) R) :
    tMul A (tConcat2 B C) = tConcat2 (tMul A B) (tMul A C) := by
  ext k a j
  obtain ⟨j' | j', rfl⟩ := finSumFinEquiv.surjective j <;> simp [Matrix.sum_apply, Matrix.mul_apply]

/-- **Partitioned outer-product summation**: multiplying a mode-2 concatenated tensor by a
conformally mode-1 concatenated tensor sums the two block t-products:
`tMul (tConcat2 A B) (tConcat1 C D) = tMul A C + tMul B D`. -/
theorem tConcat2_tMul_tConcat1 [Semiring R] (A : Fin p → Matrix m (Fin n₁) R)
    (B : Fin p → Matrix m (Fin n₂) R) (C : Fin p → Matrix (Fin n₁) q R)
    (D : Fin p → Matrix (Fin n₂) q R) :
    tMul (tConcat2 A B) (tConcat1 C D) = tMul A C + tMul B D := by
  ext k : 1
  have hslice (j : Fin p) :
      tConcat2 A B (k - j) * tConcat1 C D j = A (k - j) * C j + B (k - j) * D j := by
    rw [tConcat2_apply, tConcat1_apply, submatrix_mul_equiv, fromCols_mul_fromRows, submatrix_id_id]
  simp only [tMul_apply, Pi.add_apply, hslice, Finset.sum_add_distrib]

/-- **Block characterization of `Matrix.IsTOrthonormalCols` for mode-2 concatenation**: over a
commutative semiring, `tConcat2 A B` has t-orthonormal lateral slices if and only if `A` and `B`
each have t-orthonormal lateral slices and are mutually t-orthogonal (`tMul (tTranspose A) B = 0`).
-/
theorem tConcat2_isTOrthonormalCols_iff [NeZero p] [Fintype m] [CommSemiring R]
    (A : Fin p → Matrix m (Fin n₁) R) (B : Fin p → Matrix m (Fin n₂) R) :
    IsTOrthonormalCols (tConcat2 A B) ↔
      IsTOrthonormalCols A ∧ IsTOrthonormalCols B ∧ tMul (tTranspose A) B = 0 := by
  rw [isTOrthonormalCols_iff, isTOrthonormalCols_iff, isTOrthonormalCols_iff,
    tTranspose_tConcat2, tConcat1_tMul, tMul_tConcat2, tMul_tConcat2]
  have hne_lr (i : Fin n₁) (j : Fin n₂) : Fin.castAdd n₂ i ≠ Fin.natAdd n₁ j :=
    show finSumFinEquiv (Sum.inl i) ≠ finSumFinEquiv (Sum.inr j) from
      finSumFinEquiv.injective.ne Sum.inl_ne_inr
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext k i j
      have hij := congrFun (congrFun (congrFun h k) (Fin.castAdd n₂ i)) (Fin.castAdd n₂ j)
      by_cases hk : k = 0 <;>
        simpa [hk, tIdentity_apply, Matrix.one_apply, Fin.castAdd_inj] using hij
    · ext k i j
      have hij := congrFun (congrFun (congrFun h k) (Fin.natAdd n₁ i)) (Fin.natAdd n₁ j)
      by_cases hk : k = 0 <;>
        simpa [hk, tIdentity_apply, Matrix.one_apply, Fin.natAdd_inj] using hij
    · ext k i j
      have hij := congrFun (congrFun (congrFun h k) (Fin.castAdd n₂ i)) (Fin.natAdd n₁ j)
      by_cases hk : k = 0 <;>
        simpa [hk, tIdentity_apply, Matrix.one_apply, hne_lr i j] using hij
  · rintro ⟨hA, hB, hAB⟩
    have hBA : tMul (tTranspose B) A = 0 := by
      calc tMul (tTranspose B) A
          = tTranspose (tMul (tTranspose A) B) := by simp [tTranspose_tMul]
        _ = 0 := by rw [hAB, tTranspose_zero]
    ext k i j
    obtain ⟨i₁ | i₂, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨j₁ | j₂, rfl⟩ := finSumFinEquiv.surjective j
    · by_cases hk : k = 0 <;>
        simpa [hk, tIdentity_apply, Matrix.one_apply, Fin.castAdd_inj] using
          congrFun (congrFun (congrFun hA k) i₁) j₁
    · by_cases hk : k = 0 <;>
        simpa [hk, tIdentity_apply, Matrix.one_apply, hne_lr i₁ j₂] using
          congrFun (congrFun (congrFun hAB k) i₁) j₂
    · by_cases hk : k = 0 <;>
        simpa [hk, tIdentity_apply, Matrix.one_apply, (hne_lr j₁ i₂).symm] using
          congrFun (congrFun (congrFun hBA k) i₂) j₁
    · by_cases hk : k = 0 <;>
        simpa [hk, tIdentity_apply, Matrix.one_apply, Fin.natAdd_inj] using
          congrFun (congrFun (congrFun hB k) i₂) j₂

end Concatenation

section Hadamard

variable {m n : Type*} {p : ℕ} {R : Type*}

/-- The all-ones third-order tensor `1_{m × n × p}` with every entry equal to `1 : R`. -/
def tOnes [One R] : Fin p → Matrix m n R := fun _ ↦ Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `Matrix.tOnes`. -/
theorem tOnes_def [One R] :
    (tOnes : Fin p → Matrix m n R) = fun _ ↦ Matrix.of fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem tOnes_apply [One R] (k : Fin p) (i : m) (j : n) :
    (tOnes : Fin p → Matrix m n R) k i j = 1 := rfl

/-- Entrywise (Hadamard / Schur) product of two third-order tensors `A, B : Fin p → Matrix m n R`.
-/
def tHadamard [Mul R] (A B : Fin p → Matrix m n R) : Fin p → Matrix m n R :=
  fun k ↦ Matrix.of fun i j ↦ A k i j * B k i j

/-- Definitional expansion of `Matrix.tHadamard`. -/
theorem tHadamard_def [Mul R] (A B : Fin p → Matrix m n R) :
    tHadamard A B = fun k ↦ Matrix.of fun i j ↦ A k i j * B k i j := rfl

@[simp, grind =]
theorem tHadamard_apply [Mul R] (A B : Fin p → Matrix m n R) (k : Fin p) (i : m) (j : n) :
    tHadamard A B k i j = A k i j * B k i j := rfl

/-- Commutativity of `Matrix.tHadamard` over a commutative magma. -/
theorem tHadamard_comm [CommMagma R] (A B : Fin p → Matrix m n R) :
    tHadamard A B = tHadamard B A := by ext k i j; exact mul_comm _ _

/-- Associativity of `Matrix.tHadamard` over a semigroup. -/
theorem tHadamard_assoc [Semigroup R] (A B C : Fin p → Matrix m n R) :
    tHadamard (tHadamard A B) C = tHadamard A (tHadamard B C) := by
  ext k i j; exact mul_assoc _ _ _

/-- Right Hadamard identity law `tHadamard A tOnes = A`. -/
@[simp, grind =]
theorem tHadamard_ones [MulOneClass R] (A : Fin p → Matrix m n R) :
    tHadamard A tOnes = A := by ext k i j; simp

/-- Left Hadamard identity law `tHadamard tOnes A = A`. -/
@[simp, grind =]
theorem ones_tHadamard [MulOneClass R] (A : Fin p → Matrix m n R) :
    tHadamard tOnes A = A := by ext k i j; simp

/-- Right annihilation `tHadamard A 0 = 0`. -/
@[simp, grind =]
theorem tHadamard_zero [MulZeroClass R] (A : Fin p → Matrix m n R) :
    tHadamard A 0 = 0 := by ext k i j; simp

/-- Left annihilation `tHadamard 0 A = 0`. -/
@[simp, grind =]
theorem zero_tHadamard [MulZeroClass R] (A : Fin p → Matrix m n R) :
    tHadamard 0 A = 0 := by ext k i j; simp

/-- Left distributivity of `Matrix.tHadamard` over addition. -/
theorem tHadamard_add_left [Distrib R] (A₁ A₂ B : Fin p → Matrix m n R) :
    tHadamard (A₁ + A₂) B = tHadamard A₁ B + tHadamard A₂ B := by
  ext k i j; exact right_distrib _ _ _

/-- Right distributivity of `Matrix.tHadamard` over addition. -/
theorem tHadamard_add_right [Distrib R] (A B₁ B₂ : Fin p → Matrix m n R) :
    tHadamard A (B₁ + B₂) = tHadamard A B₁ + tHadamard A B₂ := by
  ext k i j; exact left_distrib _ _ _

end Hadamard

section FrobeniusAndInfNorms

variable {m n q : Type*} {p : ℕ}

/-- Real Frobenius inner product `⟪X, Y⟫_F = ∑ k, ∑ i, ∑ j, X k i j * Y k i j` on third-order real
tensors `Fin p → Matrix m n ℝ`. -/
def tFrobInner [Fintype m] [Fintype n] (X Y : Fin p → Matrix m n ℝ) : ℝ :=
  ∑ k : Fin p, ∑ i : m, ∑ j : n, X k i j * Y k i j

/-- Definitional expansion of `Matrix.tFrobInner`. -/
theorem tFrobInner_def [Fintype m] [Fintype n] (X Y : Fin p → Matrix m n ℝ) :
    tFrobInner X Y = ∑ k : Fin p, ∑ i : m, ∑ j : n, X k i j * Y k i j := rfl

/-- Squared tensor Frobenius norm `‖X‖_F^2 = tFrobInner X X`. -/
def tFrobNormSq [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℝ) : ℝ :=
  tFrobInner X X

/-- Definitional expansion of `Matrix.tFrobNormSq`. -/
theorem tFrobNormSq_def [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℝ) :
    tFrobNormSq X = tFrobInner X X := rfl

/-- Tensor Frobenius norm `‖X‖_F = √(tFrobNormSq X)`. -/
noncomputable def tFrobNorm [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℝ) : ℝ :=
  Real.sqrt (tFrobNormSq X)

/-- Definitional expansion of `Matrix.tFrobNorm`. -/
theorem tFrobNorm_def [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℝ) :
    tFrobNorm X = Real.sqrt (tFrobNormSq X) := rfl

open scoped NNReal in
/-- Entrywise `ℓ_∞` supremum norm `‖X‖_∞ = sup_{k, i, j} ‖X k i j‖` on a third-order tensor over a
seminormed group, valued in `ℝ≥0` before coercion so empty index types take the exact bottom value
`0`. -/
noncomputable def tInfNorm {R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
    (X : Fin p → Matrix m n R) : ℝ :=
  ↑(Finset.univ.sup fun x : Fin p × m × n ↦ ‖X x.1 x.2.1 x.2.2‖₊)

open scoped NNReal in
/-- Definitional expansion of `Matrix.tInfNorm`. -/
theorem tInfNorm_def {R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
    (X : Fin p → Matrix m n R) :
    tInfNorm X = ↑(Finset.univ.sup fun x : Fin p × m × n ↦ ‖X x.1 x.2.1 x.2.2‖₊) := rfl

/-- Nonnegativity of `Matrix.tInfNorm`. -/
theorem tInfNorm_nonneg {R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
    (X : Fin p → Matrix m n R) : 0 ≤ tInfNorm X := NNReal.coe_nonneg _

@[simp, grind =]
theorem tInfNorm_zero {R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R] :
    tInfNorm (0 : Fin p → Matrix m n R) = 0 := by simp [tInfNorm_def]

/-- Every entry norm is bounded above by `Matrix.tInfNorm`. -/
theorem norm_entry_le_tInfNorm {R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
    (X : Fin p → Matrix m n R) (k : Fin p) (i : m) (j : n) :
    ‖X k i j‖ ≤ tInfNorm X := by
  rw [tInfNorm_def, ← coe_nnNorm, NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun x : Fin p × m × n ↦ ‖X x.1 x.2.1 x.2.2‖₊)
    (Finset.mem_univ (k, i, j))

/-- Universal upper-bound characterization of `Matrix.tInfNorm`. -/
theorem tInfNorm_le_iff {R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
    {X : Fin p → Matrix m n R} {r : ℝ} (hr : 0 ≤ r) :
    tInfNorm X ≤ r ↔ ∀ k i j, ‖X k i j‖ ≤ r := by
  lift r to NNReal using hr
  rw [tInfNorm_def, NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h k i j ↦ ?_,
    fun h ⟨k, i, j⟩ _ ↦ NNReal.coe_le_coe.mp (by simpa [coe_nnNorm] using h k i j)⟩
  rw [← coe_nnNorm, NNReal.coe_le_coe]
  exact h (k, i, j) (Finset.mem_univ _)

@[simp, grind =]
theorem tInfNorm_eq_zero_iff {R : Type*} [Fintype m] [Fintype n] [NormedAddCommGroup R]
    {X : Fin p → Matrix m n R} :
    tInfNorm X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  ext k i j
  exact norm_eq_zero.mp (le_antisymm ((tInfNorm_le_iff le_rfl).mp h.le k i j) (norm_nonneg _))

/-- Triangle inequality for `Matrix.tInfNorm`. -/
theorem tInfNorm_add_le {R : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup R]
    (X Y : Fin p → Matrix m n R) :
    tInfNorm (X + Y) ≤ tInfNorm X + tInfNorm Y := by
  rw [tInfNorm_le_iff (add_nonneg (tInfNorm_nonneg X) (tInfNorm_nonneg Y))]
  intro k i j
  exact (norm_add_le _ _).trans
    (add_le_add (norm_entry_le_tInfNorm X k i j) (norm_entry_le_tInfNorm Y k i j))

@[simp, grind =]
theorem tInfNorm_tTranspose {R : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R] (X : Fin p → Matrix m n R) :
    tInfNorm (tTranspose X) = tInfNorm X := by
  refine le_antisymm ?_ ?_
  · rw [tInfNorm_le_iff (tInfNorm_nonneg X)]
    intro k i j; exact norm_entry_le_tInfNorm X (-k) j i
  · rw [tInfNorm_le_iff (tInfNorm_nonneg (tTranspose X))]
    intro k i j; simpa using norm_entry_le_tInfNorm (tTranspose X) (-k) j i

/-- Symmetry of `Matrix.tFrobInner`. -/
theorem tFrobInner_comm [Fintype m] [Fintype n] (X Y : Fin p → Matrix m n ℝ) :
    tFrobInner X Y = tFrobInner Y X := by simp only [tFrobInner_def, mul_comm]

@[simp, grind =]
theorem tFrobInner_zero_left [Fintype m] [Fintype n] (Y : Fin p → Matrix m n ℝ) :
    tFrobInner 0 Y = 0 := by simp [tFrobInner_def]

@[simp, grind =]
theorem tFrobInner_zero_right [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℝ) :
    tFrobInner X 0 = 0 := by simp [tFrobInner_def]

/-- Left additivity of `Matrix.tFrobInner`. -/
theorem tFrobInner_add_left [Fintype m] [Fintype n] (X₁ X₂ Y : Fin p → Matrix m n ℝ) :
    tFrobInner (X₁ + X₂) Y = tFrobInner X₁ Y + tFrobInner X₂ Y := by
  simp only [tFrobInner_def, Pi.add_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Matrix.tFrobInner`. -/
theorem tFrobInner_add_right [Fintype m] [Fintype n] (X Y₁ Y₂ : Fin p → Matrix m n ℝ) :
    tFrobInner X (Y₁ + Y₂) = tFrobInner X Y₁ + tFrobInner X Y₂ := by
  rw [tFrobInner_comm, tFrobInner_add_left, tFrobInner_comm Y₁, tFrobInner_comm Y₂]

/-- Left subtraction linearity of `Matrix.tFrobInner`. -/
theorem tFrobInner_sub_left [Fintype m] [Fintype n] (X₁ X₂ Y : Fin p → Matrix m n ℝ) :
    tFrobInner (X₁ - X₂) Y = tFrobInner X₁ Y - tFrobInner X₂ Y := by
  simp only [tFrobInner_def, Pi.sub_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction linearity of `Matrix.tFrobInner`. -/
theorem tFrobInner_sub_right [Fintype m] [Fintype n] (X Y₁ Y₂ : Fin p → Matrix m n ℝ) :
    tFrobInner X (Y₁ - Y₂) = tFrobInner X Y₁ - tFrobInner X Y₂ := by
  rw [tFrobInner_comm, tFrobInner_sub_left, tFrobInner_comm Y₁, tFrobInner_comm Y₂]

@[simp, grind =]
theorem tFrobNormSq_zero [Fintype m] [Fintype n] :
    tFrobNormSq (0 : Fin p → Matrix m n ℝ) = 0 := by simp [tFrobNormSq_def]

open scoped Matrix.Norms.Frobenius in
/-- **Slicewise decomposition of `Matrix.tFrobNormSq`**: the squared tensor Frobenius norm equals
the sum of squared matrix Frobenius norms (`Matrix.Norms.Frobenius`) of its frontal slices. -/
theorem tFrobNormSq_eq_sum_frobenius_norm_sq [Fintype m] [Fintype n]
    (X : Fin p → Matrix m n ℝ) :
    tFrobNormSq X = ∑ k : Fin p, ‖X k‖ ^ 2 := by
  open scoped InnerProductSpace in
  rw [tFrobNormSq_def, tFrobInner_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← frobenius_real_inner_eq_sum_mul, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `Matrix.tFrobNormSq`. -/
theorem tFrobNormSq_nonneg [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℝ) :
    0 ≤ tFrobNormSq X := by
  rw [tFrobNormSq_eq_sum_frobenius_norm_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Positive definiteness of `Matrix.tFrobNormSq`: `tFrobNormSq X = 0 ↔ X = 0`. -/
@[simp, grind =]
theorem tFrobNormSq_eq_zero_iff [Fintype m] [Fintype n] {X : Fin p → Matrix m n ℝ} :
    tFrobNormSq X = 0 ↔ X = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [tFrobNormSq_eq_sum_frobenius_norm_sq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- Nonnegativity of `Matrix.tFrobNorm`. -/
theorem tFrobNorm_nonneg [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℝ) :
    0 ≤ tFrobNorm X := Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_tFrobNorm [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℝ) :
    tFrobNorm X ^ 2 = tFrobNormSq X := Real.sq_sqrt (tFrobNormSq_nonneg X)

@[simp, grind =]
theorem tFrobNorm_zero [Fintype m] [Fintype n] :
    tFrobNorm (0 : Fin p → Matrix m n ℝ) = 0 := by simp [tFrobNorm_def]

@[simp, grind =]
theorem tFrobNorm_eq_zero_iff [Fintype m] [Fintype n] {X : Fin p → Matrix m n ℝ} :
    tFrobNorm X = 0 ↔ X = 0 := by
  rw [tFrobNorm_def, Real.sqrt_eq_zero (tFrobNormSq_nonneg X), tFrobNormSq_eq_zero_iff]

/-- `Matrix.tTranspose` preserves `Matrix.tFrobInner`. -/
@[simp, grind =]
theorem tFrobInner_tTranspose [Fintype m] [Fintype n]
    (X Y : Fin p → Matrix m n ℝ) :
    tFrobInner (tTranspose X) (tTranspose Y) = tFrobInner X Y := by
  simp only [tFrobInner_def, tTranspose_apply, transpose_apply]
  exact Fintype.sum_equiv (Equiv.neg (Fin p))
    (fun k ↦ ∑ i : n, ∑ j : m, X (-k) j i * Y (-k) j i)
    (fun k ↦ ∑ i : m, ∑ j : n, X k i j * Y k i j)
    fun k ↦ by simp only [Equiv.neg_apply]; exact Finset.sum_comm

/-- `Matrix.tTranspose` preserves `Matrix.tFrobNormSq`. -/
@[simp, grind =]
theorem tFrobNormSq_tTranspose [Fintype m] [Fintype n] (X : Fin p → Matrix m n ℝ) :
    tFrobNormSq (tTranspose X) = tFrobNormSq X :=
  tFrobInner_tTranspose X X

/-- **Cyclic commutativity of the zeroth frontal-slice trace** `(tMul A B 0).trace` over any
commutative semiring. -/
theorem trace_firstSlice_tMul_comm {R : Type*} [NeZero p] [Fintype m] [Fintype n]
    [CommSemiring R] (A : Fin p → Matrix m n R) (B : Fin p → Matrix n m R) :
    (tMul A B 0).trace = (tMul B A 0).trace := by
  simp only [tMul_apply, zero_sub, trace_sum]
  exact Fintype.sum_equiv (Equiv.neg (Fin p))
    (fun j ↦ (A (-j) * B j).trace) (fun j ↦ (B (-j) * A j).trace)
    fun j ↦ by simp only [Equiv.neg_apply, neg_neg]; exact trace_mul_comm _ _

/-- `Matrix.tFrobInner X Y` equals the trace of the zeroth frontal slice of `tMul (tTranspose X) Y`.
-/
theorem tFrobInner_eq_trace_firstSlice_tTranspose_tMul [NeZero p] [Fintype m] [Fintype n]
    (X Y : Fin p → Matrix m n ℝ) :
    tFrobInner X Y = (tMul (tTranspose X) Y 0).trace := by
  rw [tFrobInner_def, tMul_apply, trace_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zero_sub, tTranspose_apply, neg_neg, trace]
  simp_rw [diag_apply, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

/-- **Left adjointness of `Matrix.tMul` with respect to `Matrix.tFrobInner`**:
`tFrobInner (tMul A X) Y = tFrobInner X (tMul (tTranspose A) Y)`. -/
theorem tFrobInner_tMul_left [NeZero p] [Fintype m] [Fintype n] [Fintype q]
    (A : Fin p → Matrix m n ℝ) (X : Fin p → Matrix n q ℝ) (Y : Fin p → Matrix m q ℝ) :
    tFrobInner (tMul A X) Y = tFrobInner X (tMul (tTranspose A) Y) := by
  rw [tFrobInner_eq_trace_firstSlice_tTranspose_tMul, tTranspose_tMul, tMul_assoc,
    ← tFrobInner_eq_trace_firstSlice_tTranspose_tMul]

/-- **Right adjointness of `Matrix.tMul` with respect to `Matrix.tFrobInner`**:
`tFrobInner (tMul X B) Y = tFrobInner X (tMul Y (tTranspose B))`. -/
theorem tFrobInner_tMul_right [NeZero p] [Fintype m] [Fintype n] [Fintype q]
    (X : Fin p → Matrix m n ℝ) (B : Fin p → Matrix n q ℝ) (Y : Fin p → Matrix m q ℝ) :
    tFrobInner (tMul X B) Y = tFrobInner X (tMul Y (tTranspose B)) := by
  calc
    tFrobInner (tMul X B) Y
      = tFrobInner (tMul (tTranspose B) (tTranspose X)) (tTranspose Y) := by
          rw [← tTranspose_tMul, tFrobInner_tTranspose]
    _ = tFrobInner (tTranspose X) (tTranspose (tMul Y (tTranspose B))) := by
          rw [tFrobInner_tMul_left, tTranspose_tMul, tTranspose_tTranspose]
    _ = tFrobInner X (tMul Y (tTranspose B)) := tFrobInner_tTranspose _ _

/-- **First-slice Gram trace identity (left transpose)**:
`tFrobNormSq X = (tMul (tTranspose X) X 0).trace`. -/
theorem tFrobNormSq_eq_trace_firstSlice_tTranspose_tMul [NeZero p] [Fintype m] [Fintype n]
    (X : Fin p → Matrix m n ℝ) :
    tFrobNormSq X = (tMul (tTranspose X) X 0).trace :=
  tFrobInner_eq_trace_firstSlice_tTranspose_tMul X X

/-- **First-slice Gram trace identity (right transpose)**:
`tFrobNormSq X = (tMul X (tTranspose X) 0).trace`. -/
theorem tFrobNormSq_eq_trace_firstSlice_tMul_tTranspose [NeZero p] [Fintype m] [Fintype n]
    (X : Fin p → Matrix m n ℝ) :
    tFrobNormSq X = (tMul X (tTranspose X) 0).trace :=
  (tFrobNormSq_eq_trace_firstSlice_tTranspose_tMul X).trans
    (trace_firstSlice_tMul_comm (tTranspose X) X)

/-- **Left isometric invariance of `Matrix.tFrobNormSq`** under t-orthonormal lateral slices
`IsTOrthonormalCols Q`. -/
theorem IsTOrthonormalCols.tFrobNormSq_tMul [NeZero p] [Fintype m] [Fintype n] [Fintype q]
    [DecidableEq n] {Q : Fin p → Matrix m n ℝ} (hQ : IsTOrthonormalCols Q)
    (B : Fin p → Matrix n q ℝ) :
    tFrobNormSq (Matrix.tMul Q B) = tFrobNormSq B := by
  rw [tFrobNormSq_def, tFrobInner_tMul_left, ← tMul_assoc, isTOrthonormalCols_iff.mp hQ,
    tIdentity_tMul, ← tFrobNormSq_def]

/-- **Pythagorean t-projection residual identity**: for `IsTOrthonormalCols Q`,
`tFrobNormSq (X - tMul Q (tMul (tTranspose Q) X)) =
  tFrobNormSq X - tFrobNormSq (tMul (tTranspose Q) X)`. -/
theorem IsTOrthonormalCols.tFrobNormSq_sub_proj [NeZero p] [Fintype m] [Fintype n] [Fintype q]
    [DecidableEq n] {Q : Fin p → Matrix m n ℝ} (hQ : IsTOrthonormalCols Q)
    (X : Fin p → Matrix m q ℝ) :
    tFrobNormSq (X - Matrix.tMul Q (Matrix.tMul (tTranspose Q) X)) =
      tFrobNormSq X - tFrobNormSq (Matrix.tMul (tTranspose Q) X) := by
  set C : Fin p → Matrix n q ℝ := Matrix.tMul (tTranspose Q) X
  have hinner : tFrobInner (Matrix.tMul Q C) X = tFrobNormSq C := by
    rw [tFrobInner_tMul_left, ← tFrobNormSq_def]
  have hnormP : tFrobNormSq (Matrix.tMul Q C) = tFrobNormSq C := hQ.tFrobNormSq_tMul C
  calc
    tFrobNormSq (X - Matrix.tMul Q C)
      = tFrobInner X X - tFrobInner X (Matrix.tMul Q C) -
          (tFrobInner (Matrix.tMul Q C) X - tFrobInner (Matrix.tMul Q C) (Matrix.tMul Q C)) := by
          rw [tFrobNormSq_def, tFrobInner_sub_left, tFrobInner_sub_right, tFrobInner_sub_right]
    _ = tFrobNormSq X - tFrobNormSq C := by
          rw [tFrobInner_comm X (Matrix.tMul Q C), hinner, ← tFrobNormSq_def, ← tFrobNormSq_def,
            hnormP]
          ring

/-- Additivity of `Matrix.tFrobNormSq` across mode-1 concatenation `Matrix.tConcat1`. -/
theorem tFrobNormSq_tConcat1 {m₁ m₂ : ℕ} [Fintype n] (A : Fin p → Matrix (Fin m₁) n ℝ)
    (B : Fin p → Matrix (Fin m₂) n ℝ) :
    tFrobNormSq (tConcat1 A B) = tFrobNormSq A + tFrobNormSq B := by
  simp only [tFrobNormSq_def, tFrobInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp

/-- Additivity of `Matrix.tFrobNormSq` across mode-2 concatenation `Matrix.tConcat2`. -/
theorem tFrobNormSq_tConcat2 {n₁ n₂ : ℕ} [Fintype m] (A : Fin p → Matrix m (Fin n₁) ℝ)
    (B : Fin p → Matrix m (Fin n₂) ℝ) :
    tFrobNormSq (tConcat2 A B) = tFrobNormSq A + tFrobNormSq B := by
  simp only [tFrobNormSq_def, tFrobInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> simp

end FrobeniusAndInfNorms

/-! ### 5. Non-trivial `Fin 2` and `Fin 3` witnesses (`p = 2`) -/

section Witnesses

/-- **Positive `IsTOrthogonal` witness on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` (`p = 2`)**: the
projector-splitting tensor with `Q 0 = [[1/2, 1/2], [1/2, 1/2]]` and
`Q 1 = [[1/2, -1/2], [-1/2, 1/2]]` has both frontal slices nonzero and singular, differs from
`tIdentity (Fin 2) 2 ℝ`, is not f-diagonal, and satisfies `IsTOrthogonal Q`. -/
theorem exists_isTOrthogonal_fin_two :
    ∃ Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      Q 0 ≠ 0 ∧ Q 1 ≠ 0 ∧ Q ≠ tIdentity (Fin 2) 2 ℝ ∧ ¬ IsFDiagonal Q ∧ IsTOrthogonal Q := by
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    else Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else (-1 / 2 : ℝ)
  refine ⟨Q,
    fun h0 ↦ by have h := congrFun (congrFun h0 0) 0; norm_num [Q] at h,
    fun h1 ↦ by have h := congrFun (congrFun h1 0) 0; norm_num [Q] at h,
    fun hI ↦ by have h := congrFun (congrFun (congrFun hI 1) 0) 0; norm_num [Q] at h,
    fun hF ↦ by have h := hF 0 0 1 (by decide); norm_num [Q] at h, ?_⟩
  rw [isTOrthogonal_iff_isTOrthonormalCols, isTOrthonormalCols_iff]
  ext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Q, tMul_entry, Fin.sum_univ_two] <;> norm_num

/-- **Negative `IsTOrthogonal` witness on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` (`p = 2`)**: the
tensor whose frontal slices are both equal to the orthogonal identity matrix `1` fails to be
t-orthogonal. -/
theorem exists_not_isTOrthogonal_fin_two :
    ∃ Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (Q 0)ᵀ * Q 0 = 1 ∧ (Q 1)ᵀ * Q 1 = 1 ∧ ¬ IsTOrthogonal Q := by
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  refine ⟨Q, by simp [Q], by simp [Q], fun h ↦ ?_⟩
  have h00 := congrFun (congrFun (congrFun h.1 0) 0) 0
  simp [Q, tMul_entry, Fin.sum_univ_two] at h00

/-- **Positive `IsTSymmetric` witness on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` (`p = 2`)** with both
frontal slices nonzero, distinct, and non-diagonal. -/
theorem exists_isTSymmetric_fin_two :
    ∃ X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 0 ≠ X 1 ∧ ¬ IsFDiagonal X ∧ IsTSymmetric X := by
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦ if i = j then 2 else 1
    else Matrix.of fun i j ↦ if i = j then 0 else 3
  refine ⟨X,
    fun h0 ↦ by have h := congrFun (congrFun h0 0) 0; norm_num [X] at h,
    fun h1 ↦ by have h := congrFun (congrFun h1 0) 1; norm_num [X] at h,
    fun h01 ↦ by have h := congrFun (congrFun h01 0) 0; norm_num [X] at h,
    fun hF ↦ by have h := hF 0 0 1 (by decide); norm_num [X] at h, ?_⟩
  rw [isTSymmetric_iff]
  ext k i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [X]

/-- **Negative `IsTSymmetric` witness on `Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` (`p = 2`)**. -/
theorem exists_not_isTSymmetric_fin_two :
    ∃ X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, ¬ IsTSymmetric X := by
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 else 0
  refine ⟨X, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun (congrFun (isTSymmetric_iff.mp h) 0) 0) 1
  simp [X] at h01

/-- **Positive rectangular `IsFDiagonal` witness on `Fin 2 → Matrix (Fin 3) (Fin 2) ℝ` (`p = 2`)**
with both frontal slices nonzero and distinct. -/
theorem exists_isFDiagonal_fin_three_two :
    ∃ S : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ,
      S 0 ≠ 0 ∧ S 1 ≠ 0 ∧ S 0 ≠ S 1 ∧ IsFDiagonal S := by
  let S : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := fun k ↦
    Matrix.of fun i j ↦
      if (i : ℕ) = (j : ℕ) then (if k = 0 then ((i : ℕ) + 1 : ℝ) else -((i : ℕ) + 1 : ℝ)) else 0
  refine ⟨S,
    fun h0 ↦ by have h := congrFun (congrFun h0 0) 0; norm_num [S] at h,
    fun h1 ↦ by have h := congrFun (congrFun h1 0) 0; norm_num [S] at h,
    fun h01 ↦ by have h := congrFun (congrFun h01 0) 0; norm_num [S] at h,
    fun k i j hij ↦ by simp [S, hij]⟩

/-- **Negative rectangular `IsFDiagonal` witness on `Fin 2 → Matrix (Fin 3) (Fin 2) ℝ` (`p = 2`)**.
-/
theorem exists_not_isFDiagonal_fin_three_two :
    ∃ S : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ, ¬ IsFDiagonal S := by
  let S : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦
    Matrix.of fun i j ↦ if i = 2 ∧ j = 1 then 1 else 0
  refine ⟨S, fun h ↦ ?_⟩
  have h21 := h 0 2 1 (by decide)
  norm_num [S] at h21

/-- **Non-commutativity of `Matrix.tMul` on `2 × 2 × 2` real tensors**: there exist
`A, B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ` such that `tMul A B ≠ tMul B A`. -/
theorem exists_tMul_ne_comm_fin_two :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ, tMul A B ≠ tMul B A := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 else 0
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 1 then Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 else 0
  refine ⟨A, B, fun h ↦ ?_⟩
  have h101 := congrFun (congrFun (congrFun h 1) 0) 1
  simp [A, B, tMul_entry, Fin.sum_univ_two] at h101

/-- **Non-trivial `Fin 3` (`2 + 1`) partitioned multiplication witness (`p = 2`)**: mode-2 and
mode-1 concatenations of `2 × 2 × 2` and `2 × 1 × 2` / `1 × 2 × 2` real tensors with both block
products nonzero satisfy `tMul (tConcat2 A B) (tConcat1 C D) = tMul A C + tMul B D` and differ
strictly from either summand alone. -/
theorem exists_tConcat2_tMul_tConcat1_fin_three :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ)
      (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (D : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ),
      tMul A C ≠ 0 ∧ tMul B D ≠ 0 ∧
        tMul (tConcat2 A B) (tConcat1 C D) = tMul A C + tMul B D ∧
        tMul (tConcat2 A B) (tConcat1 C D) ≠ tMul A C := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := tIdentity (Fin 2) 2 ℝ
  let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦
    if k = 0 then Matrix.of fun _ _ ↦ 1 else 0
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := tIdentity (Fin 2) 2 ℝ
  let D : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := fun k ↦
    if k = 0 then Matrix.of fun _ _ ↦ 1 else 0
  have hAC : tMul A C ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrFun h0 0) 0) 0; simp [A, C] at h
  have hBD : tMul B D ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [B, D, tMul_entry, Fin.sum_univ_two] at h
  refine ⟨A, B, C, D, hAC, hBD, tConcat2_tMul_tConcat1 A B C D, fun heq ↦ hBD ?_⟩
  rw [tConcat2_tMul_tConcat1] at heq
  exact add_eq_left.mp heq

end Witnesses

end Matrix
