module

public import PaperLib.Optimization.Complementarity.Copositive
public import PaperLib.Optimization.Complementarity.QMatrix
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Tensor Complementarity Problems, Structured Tensors, and Global Error Bounds

Foundations for real Tensor Complementarity Problems `TCP(A, q)` over finite index
types `ι`, structured tensor classes (`S`-, `P`-, and `R₀`-tensors), Song–Yu (2016) and
Bai–Huang–Wang (2016) existence and compactness, level boundedness and error bounds, signed power
maps, and Zheng–Zhang–Huang's (2019) global error bound for `P`-tensor complementarity problems.

## Main declarations

- **Tensors, contractions, Shao product, and `m = 2` bridge**: `Complementarity.rowSubtensor`,
  `Complementarity.tensorMulVec`, `Complementarity.tensorForm`, `Complementarity.tensorOfMatrix`,
  `Complementarity.matrixOfTensor`, `Complementarity.shaoProd`,
  `Complementarity.shaoProd_vec_eq_tensorMulVec`.
- **TCP solutions, structured classes, Song–Yu (2016), Bai–Huang–Wang (2016)**:
  `Complementarity.IsTCPSolution`, `Complementarity.tcpFeasibleSet`,
  `Complementarity.tcpSolutionSet`, `Complementarity.IsSTensor`, `Complementarity.IsPTensor`,
  `Complementarity.IsR0Tensor`, `Complementarity.IsR0Tensor.isBounded_tcpSolutionSet`,
  `Complementarity.IsR0Tensor.isCompact_tcpSolutionSet`,
  `Complementarity.IsPTensor.nonempty_and_isCompact_tcpSolutionSet`.
- **Level boundedness, error bounds, signed powers, Zheng–Zhang–Huang (2019)**:
  `Complementarity.IsLevelBounded`, `Complementarity.isLevelBounded_iff_tendsto_cocompact`,
  `Complementarity.isLevelBounded_iff_forall_seq`, `Complementarity.HasErrorBound`,
  `Complementarity.HasLocalErrorBound`, `Complementarity.HasEpsErrorBound`,
  `Complementarity.hasEpsErrorBound_zero_iff`, `Complementarity.signedRpow`,
  `Complementarity.pTensorResidual`,
  `Complementarity.IsPTensor.exists_norm_sub_le_pTensorResidual`,
  `Complementarity.IsPTensor.exists_infDist_le_pTensorResidual`.
- **Concrete witnesses**: `Complementarity.idTensor`, `Complementarity.isSTensor_idTensor`,
  `Complementarity.isPTensor_idTensor`, `Complementarity.isR0Tensor_idTensor`,
  `Complementarity.not_isPTensor_fin_one_of_odd`, `Complementarity.swapTensor2`,
  `Complementarity.negIdTensor2`, `Complementarity.nonDiagPTensor4`,
  `Complementarity.isPTensor_nonDiagPTensor4`.

## References

* R. Deb, A. K. Das, *On the solution set of semi-infinite tensor complementarity problem*,
  arXiv:2401.00189 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace Complementarity

/-! ### Part 1: Real square tensors, row subtensors, contractions, Shao product, and `m = 2` -/

section RowSubtensor
variable {m : ℕ} {ι R : Type*} [Zero R]

/-- The `i`-th row subtensor of `A : (Fin m → ι) → R`, fixing the first mode to `i` when
`1 ≤ m` (and `0` when `m = 0`). -/
def rowSubtensor (A : (Fin m → ι) → R) (i : ι) : (Fin (m - 1) → ι) → R :=
  if hm : 1 ≤ m then fun α ↦ A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) else 0

theorem rowSubtensor_def (A : (Fin m → ι) → R) (i : ι) :
    rowSubtensor A i =
      if hm : 1 ≤ m then fun α ↦ A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm)
      else 0 := rfl

@[simp, grind =] theorem rowSubtensor_apply (hm : 1 ≤ m) (A : (Fin m → ι) → R) (i : ι)
    (α : Fin (m - 1) → ι) :
    rowSubtensor A i α = A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) := by
  simp [rowSubtensor, hm]

/-- The row subtensor of an order-`0` tensor is `0`. -/
@[simp] theorem rowSubtensor_zero (A : (Fin 0 → ι) → R) (i : ι) : rowSubtensor A i = 0 := by
  simp [rowSubtensor]

/-- Continuity of the `i`-th row subtensor map `A ↦ rowSubtensor A i`. -/
@[fun_prop] theorem continuous_rowSubtensor [TopologicalSpace R] (i : ι) :
    Continuous (fun A : (Fin m → ι) → R ↦ rowSubtensor A i) := by
  by_cases hm : 1 ≤ m
  · simp only [rowSubtensor_def, hm, ↓reduceDIte]; exact continuous_pi fun α ↦ continuous_apply _
  · simp only [rowSubtensor_def, hm, ↓reduceDIte]; exact continuous_const
end RowSubtensor

section TensorMulVecAndForm
variable {m : ℕ} {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- The `(m - 1)`-fold tensor contraction `A x^{m - 1} : ι → R` (`0` when `m = 0`). -/
def tensorMulVec (A : (Fin m → ι) → R) (x : ι → R) : ι → R :=
  if hm : 1 ≤ m then
    fun i ↦ ∑ α : Fin (m - 1) → ι,
      A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) * ∏ j : Fin (m - 1), x (α j)
  else 0

theorem tensorMulVec_def (A : (Fin m → ι) → R) (x : ι → R) :
    tensorMulVec A x =
      if hm : 1 ≤ m then
        fun i ↦ ∑ α : Fin (m - 1) → ι,
          A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) * ∏ j : Fin (m - 1), x (α j)
      else 0 := rfl

/-- Coordinate formula for `tensorMulVec A x` when `1 ≤ m`. -/
theorem tensorMulVec_apply (hm : 1 ≤ m) (A : (Fin m → ι) → R) (x : ι → R) (i : ι) :
    tensorMulVec A x i = ∑ α : Fin (m - 1) → ι,
      A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) * ∏ j : Fin (m - 1), x (α j) := by
  simp [tensorMulVec, hm]

@[simp] theorem tensorMulVec_zero_order (A : (Fin 0 → ι) → R) (x : ι → R) :
    tensorMulVec A x = 0 := by simp [tensorMulVec]

/-- Expressing `tensorMulVec` via `rowSubtensor`. -/
theorem tensorMulVec_apply_rowSubtensor (A : (Fin m → ι) → R) (x : ι → R) (i : ι) :
    tensorMulVec A x i =
      ∑ α : Fin (m - 1) → ι, rowSubtensor A i α * ∏ j : Fin (m - 1), x (α j) := by
  by_cases hm : 1 ≤ m
  · simp [tensorMulVec_apply hm, rowSubtensor_apply hm]
  · have hm0 : m = 0 := by omega
    subst hm0; simp

/-- When `2 ≤ m`, `tensorMulVec A 0 = 0`. -/
theorem tensorMulVec_zero_right (hm : 2 ≤ m) (A : (Fin m → ι) → R) :
    tensorMulVec A (0 : ι → R) = 0 := by
  ext i; rw [tensorMulVec_apply (by omega)]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp), mul_zero]

/-- Homogeneity of `tensorMulVec A` in the vector argument of degree `m - 1` when `1 ≤ m`. -/
theorem tensorMulVec_smul (hm : 1 ≤ m) (A : (Fin m → ι) → R) (c : R) (x : ι → R) :
    tensorMulVec A (c • x) = c ^ (m - 1) • tensorMulVec A x := by
  ext i; simp only [tensorMulVec_apply hm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Additivity of `tensorMulVec A x` in the tensor argument `A`. -/
theorem tensorMulVec_add_left (A B : (Fin m → ι) → R) (x : ι → R) :
    tensorMulVec (A + B) x = tensorMulVec A x + tensorMulVec B x := by
  by_cases hm : 1 ≤ m
  · ext i; simp [tensorMulVec_apply hm, add_mul, Finset.sum_add_distrib]
  · have hm0 : m = 0 := by omega
    subst hm0; simp

/-- Scalar linearity of `tensorMulVec A x` in the tensor argument `A`. -/
theorem tensorMulVec_smul_left (c : R) (A : (Fin m → ι) → R) (x : ι → R) :
    tensorMulVec (c • A) x = c • tensorMulVec A x := by
  by_cases hm : 1 ≤ m
  · ext i; simp only [tensorMulVec_apply hm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  · have hm0 : m = 0 := by omega
    subst hm0; simp

/-- Over `ℝ`, `tensorMulVec A` is positively homogeneous of degree `(m : ℝ) - 1` when `1 ≤ m`. -/
theorem isPosHomogeneousOfDeg_tensorMulVec (hm : 1 ≤ m) (A : (Fin m → ι) → ℝ) :
    IsPosHomogeneousOfDeg (tensorMulVec A) ((m : ℝ) - 1) := by
  rw [isPosHomogeneousOfDeg_iff]; intro t _ x _
  rw [tensorMulVec_smul hm, ← Real.rpow_natCast t (m - 1), Nat.cast_sub hm, Nat.cast_one]

/-- Joint continuity of `(A, x) ↦ tensorMulVec A x`. -/
@[fun_prop] theorem continuous_tensorMulVec [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousMul R] :
    Continuous (fun p : ((Fin m → ι) → R) × (ι → R) ↦ tensorMulVec p.1 p.2) := by
  by_cases hm : 1 ≤ m
  · refine continuous_pi fun i ↦ ?_; simp_rw [tensorMulVec_apply hm]
    refine continuous_finsetSum Finset.univ fun α _ ↦
      ((continuous_apply _).comp continuous_fst).mul
        (continuous_finsetProd Finset.univ fun j _ ↦ (continuous_apply _).comp continuous_snd)
  · have hm0 : m = 0 := by omega
    subst hm0; simpa only [tensorMulVec_zero_order] using
      (continuous_const : Continuous fun _ ↦ (0 : ι → R))

/-- Continuity of `x ↦ tensorMulVec A x`. -/
@[fun_prop] theorem continuous_tensorMulVec_right [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousMul R] (A : (Fin m → ι) → R) : Continuous (tensorMulVec A) :=
  continuous_tensorMulVec.comp (continuous_const.prodMk continuous_id)

/-- Entrywise monotonicity of `tensorMulVec A x` in `A` for nonnegative `x`. -/
theorem tensorMulVec_le_tensorMulVec [PartialOrder R] [IsOrderedRing R]
    {A B : (Fin m → ι) → R} (hAB : A ≤ B) {x : ι → R} (hx : 0 ≤ x) :
    tensorMulVec A x ≤ tensorMulVec B x := fun i ↦ by
  by_cases hm : 1 ≤ m
  · simp only [tensorMulVec_apply hm]
    exact Finset.sum_le_sum fun α _ ↦
      mul_le_mul_of_nonneg_right (hAB _) (Finset.prod_nonneg fun j _ ↦ hx (α j))
  · have hm0 : m = 0 := by omega
    subst hm0; simp

/-- The degree-`m` homogeneous tensor form `x ⬝ᵥ tensorMulVec A x`. -/
def tensorForm (A : (Fin m → ι) → R) (x : ι → R) : R := x ⬝ᵥ tensorMulVec A x

theorem tensorForm_def (A : (Fin m → ι) → R) (x : ι → R) :
    tensorForm A x = x ⬝ᵥ tensorMulVec A x := rfl

private def equivConsSub {m : ℕ} (hm : 1 ≤ m) : (ι × (Fin (m - 1) → ι)) ≃ (Fin m → ι) where
  toFun p := Fin.cons p.1 p.2 ∘ Fin.cast (Nat.sub_add_cancel hm).symm
  invFun α := let α' := α ∘ Fin.cast (Nat.sub_add_cancel hm); (α' 0, Fin.tail α')
  left_inv p := by
    rcases p with ⟨i, β⟩
    exact Prod.ext rfl (funext fun j ↦ by simp [Function.comp_apply, Fin.tail])
  right_inv α := funext fun j ↦ by
    simpa [Function.comp_apply] using congrFun
      (Fin.cons_self_tail (α ∘ Fin.cast (Nat.sub_add_cancel hm)))
      (j.cast (Nat.sub_add_cancel hm).symm)

omit [Fintype ι] in
private lemma prod_cons_cast {m : ℕ} (hm : 1 ≤ m) {S : Type*} [CommMonoid S]
    (x : ι → S) (i : ι) (α : Fin (m - 1) → ι) :
    (∏ j : Fin m, x ((Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) j)) =
      x i * ∏ j : Fin (m - 1), x (α j) := by
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
  rw [← e.prod_comp]
  have heq : ∀ j : Fin (m - 1 + 1), Fin.cast (Nat.sub_add_cancel hm).symm (e j) = j := fun j ↦
    Fin.ext rfl
  simp only [Function.comp_apply, heq, Fin.prod_univ_succ]; rfl

/-- Unfolded multi-index sum formula for `tensorForm` when `1 ≤ m`. -/
theorem tensorForm_apply (hm : 1 ≤ m) (A : (Fin m → ι) → R) (x : ι → R) :
    tensorForm A x = ∑ α : Fin m → ι, A α * ∏ j : Fin m, x (α j) := by
  rw [tensorForm_def, ← Equiv.sum_comp (equivConsSub hm)]
  simp only [dotProduct, tensorMulVec_apply hm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  change x i * (A (equivConsSub hm (i, α)) * ∏ j, x (α j)) =
    A (equivConsSub hm (i, α)) * ∏ j, x (equivConsSub hm (i, α) j)
  rw [show ∏ j : Fin m, x (equivConsSub hm (i, α) j) = x i * ∏ j : Fin (m - 1), x (α j) from
    prod_cons_cast hm x i α]; ring

/-- Scaling homogeneity of degree `m` for `tensorForm`. -/
theorem tensorForm_smul (A : (Fin m → ι) → R) (c : R) (x : ι → R) :
    tensorForm A (c • x) = c ^ m * tensorForm A x := by
  by_cases hm : 1 ≤ m
  · rw [tensorForm_def, smul_dotProduct, smul_eq_mul, tensorMulVec_smul hm, dotProduct_smul,
      smul_eq_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, tensorForm_def]
  · have hm0 : m = 0 := by omega
    subst hm0; simp [tensorForm_def]

/-- Continuity of the homogeneous tensor form `x ↦ tensorForm A x`. -/
@[fun_prop] theorem continuous_tensorForm [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousMul R] (A : (Fin m → ι) → R) : Continuous (tensorForm A) := by
  unfold tensorForm dotProduct
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).mul ((continuous_apply i).comp (continuous_tensorMulVec_right A))
end TensorMulVecAndForm

section TensorMulVecRing
/-- Coordinatewise absolute-value triangle bound for `tensorMulVec`. -/
theorem abs_tensorMulVec_le {m : ℕ} {ι R : Type*} [Fintype ι] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (A : (Fin m → ι) → R) (x : ι → R) (i : ι) :
    |tensorMulVec A x i| ≤ tensorMulVec (fun α ↦ |A α|) (fun j ↦ |x j|) i := by
  by_cases hm : 1 ≤ m
  · simp only [tensorMulVec_apply hm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    rw [abs_mul, Finset.abs_prod]
  · have hm0 : m = 0 := by omega
    subst hm0; simp
end TensorMulVecRing

section MatrixBridgeAndShao
variable {ι R : Type*}

/-- View a square matrix `M : Matrix ι ι R` as an order-`2` tensor `(Fin 2 → ι) → R`. -/
def tensorOfMatrix (M : Matrix ι ι R) : (Fin 2 → ι) → R := fun α ↦ M (α 0) (α 1)

theorem tensorOfMatrix_def (M : Matrix ι ι R) :
    tensorOfMatrix M = fun α ↦ M (α 0) (α 1) := rfl

@[simp, grind =] theorem tensorOfMatrix_apply (M : Matrix ι ι R) (α : Fin 2 → ι) :
    tensorOfMatrix M α = M (α 0) (α 1) := rfl

/-- View an order-`2` tensor `A : (Fin 2 → ι) → R` as a square matrix `Matrix ι ι R`. -/
def matrixOfTensor (A : (Fin 2 → ι) → R) : Matrix ι ι R := Matrix.of fun i j ↦ A ![i, j]

theorem matrixOfTensor_def (A : (Fin 2 → ι) → R) :
    matrixOfTensor A = Matrix.of fun i j ↦ A ![i, j] := rfl

@[simp, grind =] theorem matrixOfTensor_apply (A : (Fin 2 → ι) → R) (i j : ι) :
    matrixOfTensor A i j = A ![i, j] := rfl

@[simp, grind =] theorem matrixOfTensor_tensorOfMatrix (M : Matrix ι ι R) :
    matrixOfTensor (tensorOfMatrix M) = M := by ext i j; rfl

@[simp, grind =] theorem tensorOfMatrix_matrixOfTensor (A : (Fin 2 → ι) → R) :
    tensorOfMatrix (matrixOfTensor A) = A := by
  funext α; simpa only [tensorOfMatrix_apply, matrixOfTensor_apply] using
    congrArg A (funext fun k ↦ by fin_cases k <;> rfl)

@[simp, grind =] theorem tensorMulVec_tensorOfMatrix [Fintype ι] [CommSemiring R]
    (M : Matrix ι ι R) (x : ι → R) : tensorMulVec (tensorOfMatrix M) x = M *ᵥ x := by
  ext i; rw [tensorMulVec_apply (by decide : 1 ≤ 2)]
  let e : ι ≃ (Fin 1 → ι) := ⟨fun j _ ↦ j, fun α ↦ α 0, fun _ ↦ rfl,
    fun α ↦ funext fun k ↦ by fin_cases k; rfl⟩
  rw [← Equiv.sum_comp e]; simp [mulVec, dotProduct, e]

/-- For an order-`2` tensor `A`, `tensorMulVec A x` coincides with matrix multiplication
`matrixOfTensor A *ᵥ x`. -/
theorem tensorMulVec_two [Fintype ι] [CommSemiring R] (A : (Fin 2 → ι) → R) (x : ι → R) :
    tensorMulVec A x = matrixOfTensor A *ᵥ x := by
  rw [← tensorMulVec_tensorOfMatrix (matrixOfTensor A) x, tensorOfMatrix_matrixOfTensor]

/-- Evaluating `tensorForm (tensorOfMatrix M) x` yields the quadratic form `x ⬝ᵥ (M *ᵥ x)`. -/
theorem tensorForm_tensorOfMatrix [Fintype ι] [CommSemiring R] (M : Matrix ι ι R) (x : ι → R) :
    tensorForm (tensorOfMatrix M) x = x ⬝ᵥ (M *ᵥ x) := by
  rw [tensorForm_def, tensorMulVec_tensorOfMatrix]

/-- **Shao's (2013) general tensor product** of `A : (Fin q → ι) → R` and `B : (Fin k → ι) → R`,
yielding a tensor of order `(q - 1) * (k - 1) + 1` (and `0` when `q = 0` or `k = 0`). -/
def shaoProd {q k : ℕ} [Fintype ι] [CommSemiring R] (A : (Fin q → ι) → R) (B : (Fin k → ι) → R) :
    (Fin ((q - 1) * (k - 1) + 1) → ι) → R :=
  if hq : 1 ≤ q then if hk : 1 ≤ k then
    fun α ↦ ∑ γ : Fin (q - 1) → ι,
      A (Fin.cons (α 0) γ ∘ Fin.cast (Nat.sub_add_cancel hq).symm) *
        ∏ j : Fin (q - 1),
          B (Fin.cons (γ j) (fun l : Fin (k - 1) ↦ α (finProdFinEquiv (j, l)).succ) ∘
            Fin.cast (Nat.sub_add_cancel hk).symm)
  else 0 else 0

theorem shaoProd_def {q k : ℕ} [Fintype ι] [CommSemiring R]
    (A : (Fin q → ι) → R) (B : (Fin k → ι) → R) :
    shaoProd A B = if hq : 1 ≤ q then if hk : 1 ≤ k then
      fun α ↦ ∑ γ : Fin (q - 1) → ι,
        A (Fin.cons (α 0) γ ∘ Fin.cast (Nat.sub_add_cancel hq).symm) *
          ∏ j : Fin (q - 1),
            B (Fin.cons (γ j) (fun l : Fin (k - 1) ↦ α (finProdFinEquiv (j, l)).succ) ∘
              Fin.cast (Nat.sub_add_cancel hk).symm)
    else (0 : (Fin ((q - 1) * (k - 1) + 1) → ι) → R)
    else (0 : (Fin ((q - 1) * (k - 1) + 1) → ι) → R) := rfl

theorem shaoProd_apply {q k : ℕ} [Fintype ι] [CommSemiring R] (hq : 1 ≤ q) (hk : 1 ≤ k)
    (A : (Fin q → ι) → R) (B : (Fin k → ι) → R) (α : Fin ((q - 1) * (k - 1) + 1) → ι) :
    shaoProd A B α = ∑ γ : Fin (q - 1) → ι,
      A (Fin.cons (α 0) γ ∘ Fin.cast (Nat.sub_add_cancel hq).symm) *
        ∏ j : Fin (q - 1),
          B (Fin.cons (γ j) (fun l : Fin (k - 1) ↦ α (finProdFinEquiv (j, l)).succ) ∘
            Fin.cast (Nat.sub_add_cancel hk).symm) := by simp [shaoProd, hq, hk]

/-- Shao's general product of `A` with the 1-tensor `fun β ↦ x (β 0)` recovers `tensorMulVec A x`.
-/
theorem shaoProd_vec_eq_tensorMulVec {q : ℕ} [Fintype ι] [CommSemiring R]
    (A : (Fin q → ι) → R) (x : ι → R) (α : Fin ((q - 1) * (1 - 1) + 1) → ι) :
    shaoProd A (fun β : Fin 1 → ι ↦ x (β 0)) α = tensorMulVec A x (α 0) := by
  by_cases hq : 1 ≤ q
  · rw [shaoProd_apply hq (le_rfl : 1 ≤ 1), tensorMulVec_apply hq]
    exact Finset.sum_congr rfl fun γ _ ↦ by simp
  · have hq0 : q = 0 := by omega
    subst hq0; simp [shaoProd]

/-- Shao's product of two order-`2` matrix tensors `tensorOfMatrix M` and `tensorOfMatrix N`
recovers `tensorOfMatrix (M * N)`. -/
theorem shaoProd_tensorOfMatrix [Fintype ι] [CommSemiring R] (M N : Matrix ι ι R) :
    shaoProd (tensorOfMatrix M) (tensorOfMatrix N) = tensorOfMatrix (M * N) := by
  funext α; rw [shaoProd_apply (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)]
  let e : ι ≃ (Fin 1 → ι) := ⟨fun j _ ↦ j, fun γ ↦ γ 0, fun _ ↦ rfl,
    fun γ ↦ funext fun k ↦ by fin_cases k; rfl⟩
  rw [← Equiv.sum_comp e]
  have hidx : (finProdFinEquiv (0, 0) : Fin ((2 - 1) * (2 - 1))).succ = 1 := rfl
  simp [tensorOfMatrix_apply, Matrix.mul_apply, e, hidx]
end MatrixBridgeAndShao

/-! ### Part 2: TCP solutions, structured tensor classes, Song–Yu (2016), and Bai–Huang–Wang (2016)
-/

section TCPAndStructuredClasses
variable {m : ℕ} {ι : Type*} [Fintype ι]

/-- A vector `x : ι → ℝ` solves the **tensor complementarity problem** `TCP(A, q)`. -/
def IsTCPSolution (A : (Fin m → ι) → ℝ) (q x : ι → ℝ) : Prop :=
  IsNCPSolution (fun v ↦ tensorMulVec A v + q) x

theorem isTCPSolution_def (A : (Fin m → ι) → ℝ) (q x : ι → ℝ) :
    IsTCPSolution A q x ↔ IsNCPSolution (fun v ↦ tensorMulVec A v + q) x := Iff.rfl

@[simp, grind =] theorem isTCPSolution_iff {A : (Fin m → ι) → ℝ} {q x : ι → ℝ} :
    IsTCPSolution A q x ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (tensorMulVec A x + q) i) ∧
      ∀ i, x i * (tensorMulVec A x + q) i = 0 := isNCPSolution_iff

/-- Dot-product characterization of `IsTCPSolution A q x` under nonnegativity of `x` and
`tensorMulVec A x + q`. -/
theorem isTCPSolution_iff_dotProduct_eq_zero {A : (Fin m → ι) → ℝ} {q x : ι → ℝ} :
    IsTCPSolution A q x ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (tensorMulVec A x + q) i) ∧
      x ⬝ᵥ (tensorMulVec A x + q) = 0 := isNCPSolution_iff_dotProduct_eq_zero

/-- `TCP(tensorOfMatrix M, q)` coincides with `LCP(M, q)`. -/
theorem isTCPSolution_tensorOfMatrix_iff_isLCPSolution {M : Matrix ι ι ℝ} {q x : ι → ℝ} :
    IsTCPSolution (tensorOfMatrix M) q x ↔ IsLCPSolution M q x := by
  simp [isTCPSolution_iff, isLCPSolution_iff]

/-- The feasible set `{x : ι → ℝ | 0 ≤ x ∧ 0 ≤ tensorMulVec A x + q}` of `TCP(A, q)`. -/
def tcpFeasibleSet (A : (Fin m → ι) → ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (tensorMulVec A x + q) i}

theorem tcpFeasibleSet_def (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    tcpFeasibleSet A q = {x | (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (tensorMulVec A x + q) i} := rfl

@[simp, grind =] theorem mem_tcpFeasibleSet {A : (Fin m → ι) → ℝ} {q x : ι → ℝ} :
    x ∈ tcpFeasibleSet A q ↔ (∀ i, 0 ≤ x i) ∧ ∀ i, 0 ≤ (tensorMulVec A x + q) i := Iff.rfl

/-- The feasible set `tcpFeasibleSet A q` is closed in `ι → ℝ`. -/
theorem isClosed_tcpFeasibleSet (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    IsClosed (tcpFeasibleSet A q) := by
  rw [show tcpFeasibleSet A q = nonnegOrthant ι ∩ (fun v ↦ tensorMulVec A v + q) ⁻¹' nonnegOrthant ι
    by ext x; simp [mem_nonnegOrthant]]
  exact isClosed_nonnegOrthant.inter
    (isClosed_nonnegOrthant.preimage ((continuous_tensorMulVec_right A).add continuous_const))

/-- The solution set `{x : ι → ℝ | IsTCPSolution A q x}` of `TCP(A, q)`. -/
def tcpSolutionSet (A : (Fin m → ι) → ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  ncpSolutionSet (fun v ↦ tensorMulVec A v + q)

theorem tcpSolutionSet_def (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    tcpSolutionSet A q = ncpSolutionSet (fun v ↦ tensorMulVec A v + q) := rfl

@[simp, grind =] theorem mem_tcpSolutionSet {A : (Fin m → ι) → ℝ} {q x : ι → ℝ} :
    x ∈ tcpSolutionSet A q ↔ IsTCPSolution A q x := mem_ncpSolutionSet

/-- Every solution of `TCP(A, q)` belongs to the feasible set `tcpFeasibleSet A q`. -/
theorem tcpSolutionSet_subset_tcpFeasibleSet (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    tcpSolutionSet A q ⊆ tcpFeasibleSet A q := fun _ hx ↦ by
  rw [mem_tcpSolutionSet, isTCPSolution_iff] at hx; exact ⟨hx.1, hx.2.1⟩

/-- The solution set `tcpSolutionSet A q` is closed in `ι → ℝ`. -/
theorem isClosed_tcpSolutionSet (A : (Fin m → ι) → ℝ) (q : ι → ℝ) :
    IsClosed (tcpSolutionSet A q) :=
  isClosed_ncpSolutionSet ((continuous_tensorMulVec_right A).add continuous_const).continuousOn

/-- `A` is an **S-tensor** if `∃ x ∈ posOrthant ι, tensorMulVec A x ∈ posOrthant ι`. -/
def IsSTensor (A : (Fin m → ι) → ℝ) : Prop :=
  ∃ x : ι → ℝ, x ∈ posOrthant ι ∧ tensorMulVec A x ∈ posOrthant ι

theorem isSTensor_def (A : (Fin m → ι) → ℝ) :
    IsSTensor A ↔ ∃ x : ι → ℝ, x ∈ posOrthant ι ∧ tensorMulVec A x ∈ posOrthant ι := Iff.rfl

@[simp, grind =] theorem isSTensor_iff {A : (Fin m → ι) → ℝ} :
    IsSTensor A ↔ ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < tensorMulVec A x i := Iff.rfl

/-- `A` is a **P-tensor** if every nonzero `x : ι → ℝ` has `0 < x i * tensorMulVec A x i`. -/
def IsPTensor (A : (Fin m → ι) → ℝ) : Prop :=
  ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, 0 < x i * tensorMulVec A x i

theorem isPTensor_def (A : (Fin m → ι) → ℝ) :
    IsPTensor A ↔ ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, 0 < x i * tensorMulVec A x i := Iff.rfl

@[simp, grind =] theorem isPTensor_iff {A : (Fin m → ι) → ℝ} :
    IsPTensor A ↔ ∀ x : ι → ℝ, x ≠ 0 → ∃ i : ι, 0 < x i * tensorMulVec A x i := Iff.rfl

/-- `A` is an **R₀-tensor** if `0` is the only solution to `TCP(A, 0)`. -/
def IsR0Tensor (A : (Fin m → ι) → ℝ) : Prop := ∀ x : ι → ℝ, IsTCPSolution A 0 x → x = 0

theorem isR0Tensor_def (A : (Fin m → ι) → ℝ) :
    IsR0Tensor A ↔ ∀ x : ι → ℝ, IsTCPSolution A 0 x → x = 0 := Iff.rfl

@[simp, grind =] theorem isR0Tensor_iff {A : (Fin m → ι) → ℝ} :
    IsR0Tensor A ↔ ∀ x : ι → ℝ, IsTCPSolution A 0 x → x = 0 := Iff.rfl

/-- When `2 ≤ m`, `A` is an `R₀`-tensor if and only if `{0}` is the exact solution set of
`TCP(A, 0)`. -/
theorem isR0Tensor_iff_tcpSolutionSet_eq_singleton_zero (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} :
    IsR0Tensor A ↔ tcpSolutionSet A 0 = {0} := by
  have hzero : IsTCPSolution A 0 0 := by rw [isTCPSolution_iff, tensorMulVec_zero_right hm]; simp
  rw [isR0Tensor_iff, Set.eq_singleton_iff_unique_mem]
  exact ⟨fun h ↦ ⟨mem_tcpSolutionSet.mpr hzero, fun x hx ↦ h x (mem_tcpSolutionSet.mp hx)⟩,
    fun h x hx ↦ h.2 x (mem_tcpSolutionSet.mpr hx)⟩

/-- Every `P`-tensor is an `R₀`-tensor. -/
theorem IsPTensor.isR0Tensor {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) : IsR0Tensor A := by
  intro x hx; by_contra hne; obtain ⟨i, hi⟩ := hA x hne; rw [isTCPSolution_iff] at hx
  have hzi := hx.2.2 i; simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hzi; linarith

/-- Every `P`-tensor makes `tensorMulVec A` `d`-regular for every `d ∈ posOrthant ι`. -/
theorem IsPTensor.isDRegular {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) {d : ι → ℝ}
    (hd : d ∈ posOrthant ι) : IsDRegular (tensorMulVec A) d := by
  rw [isDRegular_iff]; rintro x t ⟨hx_nn, hne, ht, hpos, -⟩; obtain ⟨i, hi⟩ := hA x hne
  have hxi_pos : 0 < x i :=
    lt_of_le_of_ne (hx_nn i) fun h0 ↦ by rw [← h0, zero_mul] at hi; exact lt_irrefl 0 hi
  have hAi_pos : 0 < tensorMulVec A x i := pos_of_mul_pos_right hi (hx_nn i)
  have heq := hpos i hxi_pos; have htd_nn : 0 ≤ t * d i := mul_nonneg ht (hd i).le; linarith

/-- An order-`2` tensor `tensorOfMatrix M` is a `P`-tensor iff `M` is a `P`-matrix. -/
theorem isPTensor_tensorOfMatrix_iff_isPMatrix [DecidableEq ι] {M : Matrix ι ι ℝ} :
    IsPTensor (tensorOfMatrix M) ↔ M.IsPMatrix := by
  rw [isPTensor_iff, Matrix.isPMatrix_iff_forall_exists_mul_mulVec_pos]
  simp only [tensorMulVec_tensorOfMatrix]

/-- An order-`2` tensor `tensorOfMatrix M` is an `R₀`-tensor iff `M` is an `R₀`-matrix. -/
theorem isR0Tensor_tensorOfMatrix_iff_isR0Matrix {M : Matrix ι ι ℝ} :
    IsR0Tensor (tensorOfMatrix M) ↔ M.IsR0Matrix := by
  rw [isR0Tensor_iff, Matrix.isR0Matrix_iff]
  simp only [isTCPSolution_tensorOfMatrix_iff_isLCPSolution]

private lemma inv_rpow_nat_tendsto_zero {r : ℕ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hr : ∀ n : ℕ, (n : ℝ) + 1 ≤ r n) : Tendsto (fun n ↦ (r n ^ k)⁻¹) atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, (n : ℝ) + 1 ≤ r n ^ k := fun n ↦
    (hr n).trans ((pow_one (r n)).symm.le.trans <| pow_le_pow_right₀
      (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hr n)) hk)
  exact (tendsto_atTop_mono hle
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).inv_tendsto_atTop

/-- **Song–Yu (2016) boundedness theorem**: if `2 ≤ m` and `A` is an `R₀`-tensor, then
`tcpSolutionSet A q` is bounded for every `q : ι → ℝ`. -/
theorem IsR0Tensor.isBounded_tcpSolutionSet (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ}
    (hA : IsR0Tensor A) (q : ι → ℝ) : Bornology.IsBounded (tcpSolutionSet A q) := by
  classical
  by_cases hemp : IsEmpty ι
  · exact (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mpr
      ⟨0, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩
  · rw [not_isEmpty_iff] at hemp
    by_contra hunb; rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)] at hunb
    push Not at hunb; simp only [Set.not_subset] at hunb
    choose x hx using fun n : ℕ ↦ hunb ((n : ℝ) + 1)
    let r : ℕ → ℝ := fun n ↦ ‖x n‖
    have hr_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ r n := fun n ↦ by
      have hgt := (hx n).2; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hgt; exact hgt.le
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ lt_of_lt_of_le (by positivity) (hr_ge n)
    let u : ℕ → ι → ℝ := fun n ↦ (r n)⁻¹ • x n
    have hu_sph : ∀ n : ℕ, u n ∈ Metric.sphere (0 : ι → ℝ) 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hr_pos n)), inv_mul_cancel₀ (hr_pos n).ne']
    obtain ⟨uStar, huStar_sph, φ, hφ_mono, hu_lim⟩ :=
      (isCompact_sphere (0 : ι → ℝ) 1).tendsto_subseq hu_sph
    have huStar_ne : uStar ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at huStar_sph; norm_num at huStar_sph
    have hm1 : 1 ≤ m := by omega
    have hr_inv : Tendsto (fun k ↦ (r (φ k) ^ (m - 1))⁻¹) atTop (𝓝 0) :=
      (inv_rpow_nat_tendsto_zero (by omega) hr_ge).comp hφ_mono.tendsto_atTop
    have hscale : ∀ n i, tensorMulVec A (u n) i + (r n ^ (m - 1))⁻¹ * q i =
        (r n ^ (m - 1))⁻¹ * (tensorMulVec A (x n) + q) i := fun n i ↦ by
      have hmul := congrFun (tensorMulVec_smul hm1 A (r n) (u n)) i
      rw [smul_inv_smul₀ (hr_pos n).ne'] at hmul
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hmul ⊢
      rw [hmul, mul_add, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (m - 1) (hr_pos n).ne'),
        one_mul]
    have hu_c : ∀ i, Tendsto (fun k ↦ u (φ k) i) atTop (𝓝 (uStar i)) := fun i ↦
      ((continuous_apply i).tendsto uStar).comp hu_lim
    have hpert_c : ∀ i, Tendsto
        (fun k ↦ tensorMulVec A (u (φ k)) i + (r (φ k) ^ (m - 1))⁻¹ * q i)
        atTop (𝓝 (tensorMulVec A uStar i)) := fun i ↦ by
      simpa using (((continuous_apply i).comp
        (continuous_tensorMulVec_right A)).continuousAt.tendsto.comp hu_lim).add
        (hr_inv.mul tendsto_const_nhds)
    have hsol_star : IsTCPSolution A 0 uStar := by
      rw [isTCPSolution_iff]
      refine ⟨fun i ↦ ge_of_tendsto' (hu_c i) fun k ↦ mul_nonneg
          (inv_nonneg.mpr (hr_pos (φ k)).le) ((mem_tcpSolutionSet.mp (hx (φ k)).1).1 i),
        fun i ↦ by
          simpa only [Pi.add_apply, Pi.zero_apply, add_zero] using
            ge_of_tendsto' (hpert_c i) fun k ↦ by
              rw [hscale (φ k) i]
              exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (hr_pos (φ k)).le (m - 1)))
                ((mem_tcpSolutionSet.mp (hx (φ k)).1).2.1 i),
        fun i ↦ tendsto_nhds_unique (by
          have hlim : Tendsto
              (fun k ↦ u (φ k) i * (tensorMulVec A (u (φ k)) i + (r (φ k) ^ (m - 1))⁻¹ * q i))
              atTop (𝓝 (uStar i * (tensorMulVec A uStar + 0) i)) := by
            simpa only [Pi.add_apply, Pi.zero_apply, add_zero] using (hu_c i).mul (hpert_c i)
          exact hlim.congr fun k ↦ by
            rw [hscale (φ k) i]; simp only [u, Pi.smul_apply, smul_eq_mul]
            rw [show (r (φ k))⁻¹ * x (φ k) i * ((r (φ k) ^ (m - 1))⁻¹ *
                (tensorMulVec A (x (φ k)) + q) i) = ((r (φ k))⁻¹ * (r (φ k) ^ (m - 1))⁻¹) *
                (x (φ k) i * (tensorMulVec A (x (φ k)) + q) i) by ring,
              (mem_tcpSolutionSet.mp (hx (φ k)).1).2.2 i, mul_zero]) tendsto_const_nhds⟩
    exact huStar_ne (hA uStar hsol_star)

/-- **Song–Yu (2016) compactness theorem**: if `2 ≤ m` and `A` is an `R₀`-tensor, then
`tcpSolutionSet A q` is compact for every `q : ι → ℝ`. -/
theorem IsR0Tensor.isCompact_tcpSolutionSet (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ}
    (hA : IsR0Tensor A) (q : ι → ℝ) : IsCompact (tcpSolutionSet A q) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_tcpSolutionSet A q)
    (hA.isBounded_tcpSolutionSet hm q)

/-- **Bai–Huang–Wang (2016) existence and compactness theorem**: if `2 ≤ m` and `A` is a
`P`-tensor, then `tcpSolutionSet A q` is nonempty and compact for every `q : ι → ℝ`. -/
theorem IsPTensor.nonempty_and_isCompact_tcpSolutionSet (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ}
    (hA : IsPTensor A) (q : ι → ℝ) :
    (tcpSolutionSet A q).Nonempty ∧ IsCompact (tcpSolutionSet A q) := by
  let f : (ι → ℝ) → (ι → ℝ) := fun v ↦ tensorMulVec A v + q
  have hf : ContinuousOn f (nonnegOrthant ι) :=
    ((continuous_tensorMulVec_right A).add continuous_const).continuousOn
  have hm_pos : 0 < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  have hshift : shiftedMap f = tensorMulVec A := by
    ext v i; simp [shiftedMap_apply, f, tensorMulVec_zero_right hm]
  have hhom : IsPosHomogeneousOfDeg (shiftedMap f) ((m : ℝ) - 1) := by
    rw [hshift]; exact isPosHomogeneousOfDeg_tensorMulVec (by omega) A
  have hreg : IsDRegular (shiftedMap f) (fun _ ↦ 1) := by
    rw [hshift]; exact hA.isDRegular (fun _ ↦ one_pos)
  simpa [tcpSolutionSet_def, f] using nonempty_and_isCompact_ncpSolutionSet_of_isDRegular
    hf hm_pos hhom (fun _ ↦ one_pos) hreg

/-- Nonemptiness of `tcpSolutionSet A q` for a `P`-tensor `A` of order `m ≥ 2`. -/
theorem IsPTensor.nonempty_tcpSolutionSet (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    (q : ι → ℝ) : (tcpSolutionSet A q).Nonempty :=
  (hA.nonempty_and_isCompact_tcpSolutionSet hm q).1

/-- Compactness of `tcpSolutionSet A q` for a `P`-tensor `A` of order `m ≥ 2`. -/
theorem IsPTensor.isCompact_tcpSolutionSet (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A)
    (q : ι → ℝ) : IsCompact (tcpSolutionSet A q) :=
  (hA.nonempty_and_isCompact_tcpSolutionSet hm q).2
end TCPAndStructuredClasses

/-! ### Part 3: Level boundedness, error bounds, signed powers, and Zheng–Zhang–Huang (2019) -/

section LevelBoundedness
variable {E : Type*}

/-- A real-valued function `f : E → ℝ` is **level-bounded** if every nonnegative sublevel set
`{x : E | f x ≤ α}` (`0 ≤ α`) is bounded in `E`. -/
def IsLevelBounded [Bornology E] (f : E → ℝ) : Prop :=
  ∀ α : ℝ, 0 ≤ α → Bornology.IsBounded {x : E | f x ≤ α}

theorem isLevelBounded_def [Bornology E] (f : E → ℝ) :
    IsLevelBounded f ↔ ∀ α : ℝ, 0 ≤ α → Bornology.IsBounded {x : E | f x ≤ α} := Iff.rfl

@[simp, grind =] theorem isLevelBounded_iff [Bornology E] {f : E → ℝ} :
    IsLevelBounded f ↔ ∀ α : ℝ, 0 ≤ α → Bornology.IsBounded {x : E | f x ≤ α} := Iff.rfl

/-- Level boundedness for nonnegative levels is equivalent to boundedness of all sublevel sets. -/
theorem isLevelBounded_iff_forall_real [Bornology E] {f : E → ℝ} :
    IsLevelBounded f ↔ ∀ α : ℝ, Bornology.IsBounded {x : E | f x ≤ α} :=
  ⟨fun h α ↦ (h (max α 0) (le_max_right α 0)).subset fun _ hx ↦ le_trans hx (le_max_left α 0),
    fun h α _ ↦ h α⟩

/-- In a finite-dimensional real normed space, `IsLevelBounded f` is equivalent to
`Tendsto f (cocompact E) atTop`. -/
theorem isLevelBounded_iff_tendsto_cocompact [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} :
    IsLevelBounded f ↔ Tendsto f (cocompact E) atTop := by
  rw [isLevelBounded_iff_forall_real]; constructor
  · intro h; rw [tendsto_atTop]; intro α
    obtain ⟨R, hR⟩ := (h α).subset_closedBall (0 : E)
    filter_upwards [(isCompact_closedBall (0 : E) R).compl_mem_cocompact] with x hx
    by_contra hlt; push Not at hlt; exact hx (hR (by linarith : f x ≤ α))
  · intro h α; rw [tendsto_atTop] at h
    obtain ⟨K, hK, hsub⟩ := mem_cocompact.mp (h (α + 1))
    exact hK.isBounded.subset fun x hx ↦ by
      by_contra hxK; have hfx : f x ≤ α := hx; have hge : α + 1 ≤ f x := hsub hxK; linarith

/-- Sequential coercivity characterization of `IsLevelBounded`: `‖x_k‖ → ∞` forces `f(x_k) → ∞`.
-/
theorem isLevelBounded_iff_forall_seq [SeminormedAddCommGroup E] {f : E → ℝ} :
    IsLevelBounded f ↔
      ∀ x : ℕ → E, Tendsto (fun k ↦ ‖x k‖) atTop atTop →
        Tendsto (fun k ↦ f (x k)) atTop atTop := by
  rw [isLevelBounded_iff_forall_real]; constructor
  · intro h x hx; rw [tendsto_atTop]; intro α
    obtain ⟨R, hR⟩ := (h α).subset_closedBall (0 : E)
    filter_upwards [hx.eventually_gt_atTop R] with k hk
    by_contra hlt; push Not at hlt
    have hmem := hR (by linarith : f (x k) ≤ α)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
  · intro h α; by_contra hunb
    rw [Metric.isBounded_iff_subset_closedBall (0 : E)] at hunb
    push Not at hunb; simp only [Set.not_subset] at hunb
    choose x hx using fun k : ℕ ↦ hunb (k : ℝ)
    have hx_top : Tendsto (fun k : ℕ ↦ ‖x k‖) atTop atTop := tendsto_atTop_mono (fun k ↦ by
      have hgt := (hx k).2; rw [Metric.mem_closedBall, dist_zero_right, not_le] at hgt
      exact hgt.le) tendsto_natCast_atTop_atTop
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((h x hx_top).eventually_gt_atTop α)
    have hfx : f (x K) ≤ α := (hx K).1; linarith [hfx, hK K le_rfl]
end LevelBoundedness

section ErrorBounds
variable {E : Type*} [PseudoMetricSpace E]

/-- Global error bound for a set `S : Set E` with residual `r : E → ℝ`. -/
def HasErrorBound (S : Set E) (r : E → ℝ) : Prop :=
  ∃ c > 0, ∀ x : E, Metric.infDist x S ≤ c * r x

theorem hasErrorBound_def (S : Set E) (r : E → ℝ) :
    HasErrorBound S r ↔ ∃ c > 0, ∀ x : E, Metric.infDist x S ≤ c * r x := Iff.rfl

@[simp, grind =] theorem hasErrorBound_iff {S : Set E} {r : E → ℝ} :
    HasErrorBound S r ↔ ∃ c > 0, ∀ x : E, Metric.infDist x S ≤ c * r x := Iff.rfl

/-- Local error bound for `S` with residual `r`: `infDist x S ≤ c * r x` whenever `r x ≤ δ`. -/
def HasLocalErrorBound (S : Set E) (r : E → ℝ) : Prop :=
  ∃ c > 0, ∃ δ > 0, ∀ x : E, r x ≤ δ → Metric.infDist x S ≤ c * r x

theorem hasLocalErrorBound_def (S : Set E) (r : E → ℝ) :
    HasLocalErrorBound S r ↔ ∃ c > 0, ∃ δ > 0, ∀ x : E, r x ≤ δ → Metric.infDist x S ≤ c * r x :=
  Iff.rfl

@[simp, grind =] theorem hasLocalErrorBound_iff {S : Set E} {r : E → ℝ} :
    HasLocalErrorBound S r ↔ ∃ c > 0, ∃ δ > 0, ∀ x : E, r x ≤ δ → Metric.infDist x S ≤ c * r x :=
  Iff.rfl

/-- Global `ε`-error bound for `S` with residual `r`: `infDist x S ≤ c * r x + ε` for all `x`. -/
def HasEpsErrorBound (S : Set E) (r : E → ℝ) (ε : ℝ) : Prop :=
  ∃ c > 0, ∀ x : E, Metric.infDist x S ≤ c * r x + ε

theorem hasEpsErrorBound_def (S : Set E) (r : E → ℝ) (ε : ℝ) :
    HasEpsErrorBound S r ε ↔ ∃ c > 0, ∀ x : E, Metric.infDist x S ≤ c * r x + ε := Iff.rfl

@[simp, grind =] theorem hasEpsErrorBound_iff {S : Set E} {r : E → ℝ} {ε : ℝ} :
    HasEpsErrorBound S r ε ↔ ∃ c > 0, ∀ x : E, Metric.infDist x S ≤ c * r x + ε := Iff.rfl

theorem hasEpsErrorBound_zero_iff {S : Set E} {r : E → ℝ} :
    HasEpsErrorBound S r 0 ↔ HasErrorBound S r := by
  simp only [hasEpsErrorBound_iff, hasErrorBound_iff, add_zero]

/-- Every global error bound induces a local error bound with `δ = 1`. -/
theorem HasErrorBound.hasLocalErrorBound {S : Set E} {r : E → ℝ} (h : HasErrorBound S r) :
    HasLocalErrorBound S r :=
  let ⟨c, hc, hbd⟩ := h; ⟨c, hc, 1, one_pos, fun x _ ↦ hbd x⟩

/-- Every global error bound induces a global `ε`-error bound for any `ε ≥ 0`. -/
theorem HasErrorBound.hasEpsErrorBound {S : Set E} {r : E → ℝ} (h : HasErrorBound S r)
    {ε : ℝ} (hε : 0 ≤ ε) : HasEpsErrorBound S r ε :=
  let ⟨c, hc, hbd⟩ := h; ⟨c, hc, fun x ↦ le_add_of_le_of_nonneg (hbd x) hε⟩

/-- Combining a local error bound and a global `ε`-error bound yields a global error bound. -/
theorem HasErrorBound.of_hasLocalErrorBound_of_hasEpsErrorBound {S : Set E} {r : E → ℝ} {ε : ℝ}
    (hloc : HasLocalErrorBound S r) (heps : HasEpsErrorBound S r ε) : HasErrorBound S r := by
  rcases hloc with ⟨c₁, hc₁, δ, hδ, hloc⟩; rcases heps with ⟨c₂, _, heps⟩
  refine ⟨max c₁ (c₂ + max ε 0 / δ), lt_of_lt_of_le hc₁ (le_max_left _ _), fun x ↦ ?_⟩
  by_cases hx : r x ≤ δ
  · exact (hloc x hx).trans <| mul_le_mul_of_nonneg_right (le_max_left _ _)
      (nonneg_of_mul_nonneg_right (Metric.infDist_nonneg.trans (hloc x hx)) hc₁)
  · push Not at hx
    have hε_le : ε ≤ (max ε 0 / δ) * r x := (le_max_left ε 0).trans <|
      (div_mul_cancel₀ _ hδ.ne').symm.trans_le <|
        mul_le_mul_of_nonneg_left hx.le (div_nonneg (le_max_right _ _) hδ.le)
    calc Metric.infDist x S ≤ c₂ * r x + ε := heps x
      _ ≤ (c₂ + max ε 0 / δ) * r x := by rw [add_mul]; linarith
      _ ≤ max c₁ (c₂ + max ε 0 / δ) * r x :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (hδ.trans hx).le

/-- Any nonempty bounded set admitting a global `ε`-error bound forces `r` to be level-bounded. -/
theorem IsLevelBounded.of_hasEpsErrorBound {S : Set E} {r : E → ℝ} {ε : ℝ}
    (heps : HasEpsErrorBound S r ε) (hne : S.Nonempty) (hb : Bornology.IsBounded S) :
    IsLevelBounded r := by
  obtain ⟨y, hy⟩ := hne; obtain ⟨R, hR⟩ := hb.subset_closedBall y; obtain ⟨c, hc, hbd⟩ := heps
  intro α _; rw [Metric.isBounded_iff_subset_closedBall y]
  refine ⟨c * α + ε + max R 0 + 1, fun x hx ↦ ?_⟩
  have hrx : r x ≤ α := hx
  have hinf : Metric.infDist x S ≤ c * α + ε :=
    (hbd x).trans (add_le_add_left (mul_le_mul_of_nonneg_left hrx hc.le) ε)
  obtain ⟨z, hzS, hzx⟩ :=
    (Metric.infDist_lt_iff ⟨y, hy⟩).mp (by linarith : Metric.infDist x S < c * α + ε + 1)
  have hzy : dist z y ≤ max R 0 := by
    have hmem := hR hzS; rw [Metric.mem_closedBall] at hmem; exact hmem.trans (le_max_left _ _)
  rw [Metric.mem_closedBall]
  calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
    _ ≤ (c * α + ε + 1) + max R 0 := add_le_add hzx.le hzy
    _ = c * α + ε + max R 0 + 1 := by ring
end ErrorBounds

section SignedRpow

/-- Signed real power `x ↦ Real.sign x * |x| ^ p`. -/
noncomputable def signedRpow (p x : ℝ) : ℝ := Real.sign x * |x| ^ p

theorem signedRpow_def (p x : ℝ) : signedRpow p x = Real.sign x * |x| ^ p := rfl

@[simp] theorem signedRpow_zero (p : ℝ) : signedRpow p 0 = 0 := by simp [signedRpow]

@[simp] theorem signedRpow_neg (p x : ℝ) : signedRpow p (-x) = -signedRpow p x := by
  simp [signedRpow, Real.sign_neg]

@[simp] theorem abs_signedRpow {p : ℝ} (hp : p ≠ 0) (x : ℝ) : |signedRpow p x| = |x| ^ p := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [signedRpow, Real.sign_of_neg hx, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) p)]
  · simp [Real.zero_rpow hp]
  · simp [signedRpow, Real.sign_of_pos hx, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') p)]

@[simp] theorem signedRpow_pos_iff (p x : ℝ) : 0 < signedRpow p x ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [signedRpow, Real.sign_of_neg hx, hx.not_gt, Real.rpow_nonneg (abs_nonneg x) p]
  · simp
  · simp [signedRpow, Real.sign_of_pos hx, Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') p, hx]

@[simp] theorem signedRpow_neg_iff (p x : ℝ) : signedRpow p x < 0 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [signedRpow, Real.sign_of_neg hx, Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) p, hx]
  · simp
  · simp [signedRpow, Real.sign_of_pos hx, hx.not_gt, Real.rpow_nonneg (abs_nonneg x) p]

@[simp] theorem signedRpow_nonneg_iff (p x : ℝ) : 0 ≤ signedRpow p x ↔ 0 ≤ x := by
  simp only [← not_lt, signedRpow_neg_iff]

@[simp] theorem signedRpow_nonpos_iff (p x : ℝ) : signedRpow p x ≤ 0 ↔ x ≤ 0 := by
  simp only [← not_lt, signedRpow_pos_iff]

@[simp] theorem signedRpow_eq_zero_iff (p x : ℝ) : signedRpow p x = 0 ↔ x = 0 := by
  simp only [le_antisymm_iff, signedRpow_nonpos_iff, signedRpow_nonneg_iff]

/-- On `0 ≤ x` with `p ≠ 0`, `signedRpow p x` reduces to `x ^ p`. -/
theorem signedRpow_of_nonneg {p : ℝ} (hp : p ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    signedRpow p x = x ^ p := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hp]
  · simp [signedRpow, Real.sign_of_pos hpos, abs_of_pos hpos]

/-- On `x ≤ 0` with `p ≠ 0`, `signedRpow p x` equals `-((-x) ^ p)`. -/
theorem signedRpow_of_nonpos {p : ℝ} (hp : p ≠ 0) {x : ℝ} (hx : x ≤ 0) :
    signedRpow p x = -((-x) ^ p) := by
  have h := signedRpow_of_nonneg hp (neg_nonneg.mpr hx); rw [signedRpow_neg] at h; linarith

/-- Positive homogeneity of `signedRpow p` for positive scalar factors `0 < t`. -/
theorem signedRpow_mul_of_pos {p t : ℝ} (ht : 0 < t) (x : ℝ) :
    signedRpow p (t * x) = t ^ p * signedRpow p x := by
  have hsgn : Real.sign (t * x) = Real.sign x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ht hx), Real.sign_of_neg hx]
    · simp
    · rw [Real.sign_of_pos (mul_pos ht hx), Real.sign_of_pos hx]
  rw [signedRpow_def, signedRpow_def, hsgn, abs_mul, abs_of_pos ht,
    Real.mul_rpow ht.le (abs_nonneg x)]; ring

/-- For `0 < p`, `signedRpow p` is strictly monotone on `ℝ`. -/
theorem strictMono_signedRpow {p : ℝ} (hp : 0 < p) : StrictMono (signedRpow p) := by
  intro x y hxy; rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases le_or_gt 0 y with hy | hy
    · exact ((signedRpow_neg_iff p x).mpr hx).trans_le ((signedRpow_nonneg_iff p y).mpr hy)
    · rw [signedRpow_of_nonpos hp.ne' hx.le, signedRpow_of_nonpos hp.ne' hy.le, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_pos.mpr hy).le (neg_lt_neg hxy) hp
  · simpa using (signedRpow_pos_iff p y).mpr hxy
  · rw [signedRpow_of_nonneg hp.ne' hx.le, signedRpow_of_nonneg hp.ne' (hx.trans hxy).le]
    exact Real.rpow_lt_rpow hx.le hxy hp

/-- For `0 < p`, `signedRpow p` is continuous on `ℝ`. -/
theorem continuous_signedRpow {p : ℝ} (hp : 0 < p) : Continuous (signedRpow p) := by
  rw [continuous_iff_continuousAt]; intro x; rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : signedRpow p =ᶠ[𝓝 x] fun t ↦ -((-t) ^ p) := by
      filter_upwards [Iio_mem_nhds hx] with t ht; exact signedRpow_of_nonpos hp.ne' ht.le
    exact ((continuousAt_id.neg.rpow continuousAt_const (Or.inl (neg_ne_zero.mpr hx.ne))).neg).congr
      hev.symm
  · rw [ContinuousAt, signedRpow_zero, Metric.tendsto_nhds_nhds]; intro ε hε
    have hcont : ContinuousAt (fun t : ℝ ↦ |t| ^ p) 0 :=
      (continuous_abs.rpow continuous_const fun _ ↦ Or.inr hp).continuousAt
    rw [ContinuousAt, abs_zero, Real.zero_rpow hp.ne', Metric.tendsto_nhds_nhds] at hcont
    obtain ⟨δ, hδ, hbd⟩ := hcont ε hε
    refine ⟨δ, hδ, fun {t} ht ↦ ?_⟩
    have h1 := hbd ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p)] at h1
    simpa [Real.dist_eq, abs_signedRpow hp.ne'] using h1
  · have hev : signedRpow p =ᶠ[𝓝 x] fun t ↦ t ^ p := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; exact signedRpow_of_nonneg hp.ne' ht.le
    exact (continuousAt_id.rpow continuousAt_const (Or.inl hx.ne')).congr hev.symm
end SignedRpow

section ZhengZhangHuang

/-- The Zheng–Zhang–Huang (2019) residual function for `TCP(A, q)` anchored at a solution `y`,
measured in the Euclidean `ℓ₂` norm on `EuclideanSpace ℝ ι`. -/
noncomputable def pTensorResidual (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q y x : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 fun i ↦
    min (x i)
      (signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A (x - y) i) +
        signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A y i + q i))‖

theorem pTensorResidual_def (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q y x : ι → ℝ) :
    pTensorResidual m A q y x = ‖WithLp.toLp 2 fun i ↦ min (x i)
      (signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A (x - y) i) +
        signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A y i + q i))‖ := rfl

/-- Nonnegativity of `pTensorResidual m A q y x`. -/
theorem pTensorResidual_nonneg (m : ℕ) {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ)
    (q y x : ι → ℝ) : 0 ≤ pTensorResidual m A q y x := norm_nonneg _

/-- When `2 ≤ m` and `y ∈ tcpSolutionSet A q`, the anchored residual `pTensorResidual m A q y y`
vanishes. -/
theorem pTensorResidual_self {m : ℕ} {ι : Type*} [Fintype ι] (hm : 2 ≤ m)
    {A : (Fin m → ι) → ℝ} {q y : ι → ℝ} (hy : y ∈ tcpSolutionSet A q) :
    pTensorResidual m A q y y = 0 := by
  rw [pTensorResidual_def, norm_eq_zero]; ext i
  rw [mem_tcpSolutionSet, isTCPSolution_iff] at hy
  change min (y i) (signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A (y - y) i) +
    signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A y i + q i)) = 0
  simp only [sub_self, tensorMulVec_zero_right hm, Pi.zero_apply, signedRpow_zero, zero_add]
  rcases (hy.1 i).eq_or_lt with hy0 | hy_pos
  · rw [← hy0]; exact min_eq_left ((signedRpow_nonneg_iff _ _).mpr (hy.2.1 i))
  · have hw0 : (tensorMulVec A y + q) i = 0 :=
      (mul_eq_zero.mp (hy.2.2 i)).resolve_left hy_pos.ne'
    simp only [Pi.add_apply] at hw0; rw [hw0, signedRpow_zero]; exact min_eq_right hy_pos.le

private lemma min_mul_eq_zero_imp {a b : ℝ} (hmin : min a b = 0) :
    0 ≤ a ∧ 0 ≤ b ∧ (a = 0 ∨ b = 0) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin; exact ⟨hmin.ge, hmin ▸ hab, Or.inl hmin⟩
  · rw [min_eq_right hba] at hmin; exact ⟨hmin ▸ hba, hmin.ge, Or.inr hmin⟩

private lemma mul_nonpos_of_min_eq_zero {p y w x a : ℝ} (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hyw : y * w = 0) (hmin : min x (signedRpow p a + signedRpow p w) = 0) :
    (x - y) * a ≤ 0 := by
  rcases min_mul_eq_zero_imp hmin with ⟨hx0, hsum0, hx_eq | hsum_eq⟩
  · rw [hx_eq, zero_sub]; rcases hy.eq_or_lt with rfl | hy_pos
    · simp
    · have hw0 : w = 0 := (mul_eq_zero.mp hyw).resolve_left hy_pos.ne'
      rw [hw0, signedRpow_zero, add_zero, signedRpow_nonneg_iff] at hsum0
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy_pos.le) hsum0
  · have ha_le : a ≤ 0 := by
      rw [← signedRpow_nonpos_iff p]; linarith [(signedRpow_nonneg_iff p w).mpr hw]
    rcases hw.eq_or_lt with rfl | hw_pos
    · rw [signedRpow_zero, add_zero, signedRpow_eq_zero_iff] at hsum_eq; rw [hsum_eq, mul_zero]
    · have hy0 : y = 0 := (mul_eq_zero.mp hyw).resolve_right hw_pos.ne'
      rw [hy0, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos hx0 ha_le

private lemma min_div_pos {a b t : ℝ} (ht : 0 < t) : min a b / t = min (a / t) (b / t) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, min_eq_left (div_le_div_of_nonneg_right hab ht.le)]
  · rw [min_eq_right hba, min_eq_right (div_le_div_of_nonneg_right hba ht.le)]

private lemma tendsto_add_atTop_of_tendsto_nhds {u v : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop atTop) :
    Tendsto (fun j ↦ u j + v j) atTop atTop := by
  rw [tendsto_atTop]; intro M
  filter_upwards [hu (Ioi_mem_nhds (by linarith : a - 1 < a)),
    hv.eventually_ge_atTop (M - (a - 1))] with j hj1 hj2
  have hj1' : a - 1 < u j := hj1; linarith

private lemma signedRpow_tensorMulVec_scale {m : ℕ} {ι : Type*} [Fintype ι] (hm : 2 ≤ m)
    (A : (Fin m → ι) → ℝ) {t : ℝ} (ht : 0 < t) (d : ι → ℝ) (i : ι) :
    signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A (t • d) i) =
      t * signedRpow (1 / ((m : ℝ) - 1)) (tensorMulVec A d i) := by
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (m : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith
  rw [tensorMulVec_smul hm1, Pi.smul_apply, smul_eq_mul,
    signedRpow_mul_of_pos (pow_pos ht (m - 1))]
  congr 1
  rw [← Real.rpow_natCast t (m - 1), ← Real.rpow_mul ht.le, Nat.cast_sub hm1, Nat.cast_one,
    mul_one_div_cancel hm_pos, Real.rpow_one]

private lemma zzh_case_three_contradiction {m : ℕ} {ι : Type*} [Fintype ι]
    {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) {y w : ι → ℝ}
    (hy_nn : ∀ i, 0 ≤ y i) (hw_nn : ∀ i, 0 ≤ w i) (hyw : ∀ i, y i * w i = 0)
    {d : ℕ → ι → ℝ} {dStar : ι → ℝ} (hdStar_ne : dStar ≠ 0) {t : ℕ → ℝ}
    (ht_inv_top : Tendsto (fun j ↦ (t j)⁻¹) atTop atTop)
    {rVec : ℕ → ι → ℝ} {p : ℝ}
    (hrVec_div_eq : ∀ j i, rVec j i / t j = min (y i / t j + d j i)
      (signedRpow p (tensorMulVec A (d j) i) + signedRpow p (w i) / t j))
    (hrVec_lim : ∀ i, Tendsto (fun j ↦ rVec j i / t j) atTop (𝓝 0))
    (hd_c : ∀ i, Tendsto (fun j ↦ d j i) atTop (𝓝 (dStar i)))
    (hψ_Ad : ∀ i, Tendsto (fun j ↦ signedRpow p (tensorMulVec A (d j) i)) atTop
      (𝓝 (signedRpow p (tensorMulVec A dStar i)))) : False := by
  have hle_all : ∀ i : ι, dStar i * tensorMulVec A dStar i ≤ 0 := fun i ↦ by
    rcases (hy_nn i).eq_or_lt with hy0 | hy_pos
    · rcases (hw_nn i).eq_or_lt with hw0 | hw_pos
      · have hmin_lim : min (dStar i) (signedRpow p (tensorMulVec A dStar i)) = 0 :=
          tendsto_nhds_unique (by
            simp_rw [hrVec_div_eq, ← hy0, ← hw0, signedRpow_zero, zero_div, zero_add,
              add_zero]; exact (hd_c i).min (hψ_Ad i)) (hrVec_lim i)
        simpa using mul_nonpos_of_min_eq_zero (le_refl 0) (le_refl 0) (mul_zero 0)
          (by simpa using hmin_lim)
      · have hy_zero : y i = 0 := (mul_eq_zero.mp (hyw i)).resolve_right hw_pos.ne'
        have hterm2_top : Tendsto (fun j ↦ signedRpow p (tensorMulVec A (d j) i) +
            signedRpow p (w i) / t j) atTop atTop := by
          simpa only [div_eq_mul_inv] using tendsto_add_atTop_of_tendsto_nhds (hψ_Ad i)
            (Tendsto.const_mul_atTop ((signedRpow_pos_iff p (w i)).mpr hw_pos) ht_inv_top)
        have hev_eq : ∀ᶠ j in atTop, rVec j i / t j = d j i := by
          filter_upwards [(hrVec_lim i).eventually (gt_mem_nhds one_pos),
            hterm2_top.eventually_gt_atTop 1] with j hj1 hj2
          rw [hrVec_div_eq, hy_zero, zero_div, zero_add] at hj1 ⊢
          rcases le_total (d j i) (signedRpow p (tensorMulVec A (d j) i) +
              signedRpow p (w i) / t j) with hle | hge
          · exact min_eq_left hle
          · rw [min_eq_right hge] at hj1; linarith
        rw [tendsto_nhds_unique (hd_c i) ((hrVec_lim i).congr' hev_eq), zero_mul]
    · have hw_zero : w i = 0 := (mul_eq_zero.mp (hyw i)).resolve_left hy_pos.ne'
      have hterm1_top : Tendsto (fun j ↦ y i / t j + d j i) atTop atTop := by
        simpa only [div_eq_mul_inv, add_comm] using tendsto_add_atTop_of_tendsto_nhds (hd_c i)
          (Tendsto.const_mul_atTop hy_pos ht_inv_top)
      have hev_eq : ∀ᶠ j in atTop,
          rVec j i / t j = signedRpow p (tensorMulVec A (d j) i) := by
        filter_upwards [(hrVec_lim i).eventually (gt_mem_nhds one_pos),
          hterm1_top.eventually_gt_atTop 1] with j hj1 hj2
        rw [hrVec_div_eq, hw_zero, signedRpow_zero, zero_div, add_zero] at hj1 ⊢
        rcases le_total (y i / t j + d j i)
            (signedRpow p (tensorMulVec A (d j) i)) with hle | hge
        · rw [min_eq_left hle] at hj1; linarith
        · exact min_eq_right hge
      have hψ0 : signedRpow p (tensorMulVec A dStar i) = 0 :=
        tendsto_nhds_unique (hψ_Ad i) ((hrVec_lim i).congr' hev_eq)
      rw [signedRpow_eq_zero_iff] at hψ0; rw [hψ0, mul_zero]
  obtain ⟨i, hi⟩ := hA dStar hdStar_ne; linarith [hle_all i]

/-- **Zheng–Zhang–Huang (2019) global norm error bound**: if `2 ≤ m`, `IsPTensor A`, and
`y ∈ tcpSolutionSet A q`, then there exists `c > 0` such that
`‖x - y‖ ≤ c * pTensorResidual m A q y x` for all `x : ι → ℝ`. -/
theorem IsPTensor.exists_norm_sub_le_pTensorResidual {m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) {q y : ι → ℝ}
    (hy : y ∈ tcpSolutionSet A q) :
    ∃ c > 0, ∀ x : ι → ℝ, ‖x - y‖ ≤ c * pTensorResidual m A q y x := by
  classical
  by_cases hemp : IsEmpty ι
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [show x - y = 0 from Subsingleton.elim _ _, norm_zero, one_mul]
    exact pTensorResidual_nonneg m A q y x
  · rw [not_isEmpty_iff] at hemp; by_contra hno; push Not at hno
    choose x hx_lt using fun k : ℕ ↦ hno ((k : ℝ) + 1) (by positivity)
    let t : ℕ → ℝ := fun k ↦ ‖x k - y‖
    have ht_pos : ∀ k, 0 < t k := fun k ↦
      lt_of_le_of_lt (mul_nonneg (by positivity) (pTensorResidual_nonneg m A q y (x k))) (hx_lt k)
    let d : ℕ → ι → ℝ := fun k ↦ (t k)⁻¹ • (x k - y)
    have hd_sph : ∀ k, d k ∈ Metric.sphere (0 : ι → ℝ) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (ht_pos k)), inv_mul_cancel₀ (ht_pos k).ne']
    obtain ⟨dStar, hdStar_sph, φ, hφ_mono, hd_lim⟩ :=
      (isCompact_sphere (0 : ι → ℝ) 1).tendsto_subseq hd_sph
    have hdStar_ne : dStar ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hdStar_sph; norm_num at hdStar_sph
    let s : ℕ → ℝ := fun k ↦ (1 + t (φ k))⁻¹
    obtain ⟨sStar, hsStar_mem, ψ, hψ_mono, hs_lim⟩ := isCompact_Icc.tendsto_subseq
      (fun k ↦ ⟨inv_nonneg.mpr (by linarith [ht_pos (φ k)]),
        inv_le_one_of_one_le₀ (by linarith [ht_pos (φ k)])⟩ : ∀ k, s k ∈ Set.Icc (0 : ℝ) 1)
    let η : ℕ → ℕ := φ ∘ ψ
    have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
    have hd_η : Tendsto (fun j ↦ d (η j)) atTop (𝓝 dStar) := hd_lim.comp hψ_mono.tendsto_atTop
    have hd_c : ∀ i, Tendsto (fun j ↦ d (η j) i) atTop (𝓝 (dStar i)) := fun i ↦
      ((continuous_apply i).tendsto dStar).comp hd_η
    set p : ℝ := 1 / ((m : ℝ) - 1)
    have hp_pos : 0 < p := one_div_pos.mpr (by
      have hm_cast : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm; linarith)
    let w : ι → ℝ := fun i ↦ tensorMulVec A y i + q i
    have hy_nn : ∀ i, 0 ≤ y i := (mem_tcpSolutionSet.mp hy).1
    have hw_nn : ∀ i, 0 ≤ w i := (mem_tcpSolutionSet.mp hy).2.1
    have hyw : ∀ i, y i * w i = 0 := (mem_tcpSolutionSet.mp hy).2.2
    let rVec : ℕ → ι → ℝ := fun k i ↦
      min (x k i) (signedRpow p (tensorMulVec A (x k - y) i) + signedRpow p (w i))
    have hrVec_div_eq : ∀ k i, rVec k i / t k = min (y i / t k + d k i)
        (signedRpow p (tensorMulVec A (d k) i) + signedRpow p (w i) / t k) := fun k i ↦ by
      rw [min_div_pos (ht_pos k)]
      have hx_eq : x k = y + t k • d k := by
        ext j; simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
        rw [mul_inv_cancel_left₀ (ht_pos k).ne']; ring
      have hrpow := signedRpow_tensorMulVec_scale hm A (ht_pos k) (d k) i
      rw [← show x k - y = t k • d k from by rw [hx_eq, add_sub_cancel_left]] at hrpow; congr 1
      · rw [hx_eq]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div,
          mul_div_cancel_left₀ _ (ht_pos k).ne']
      · rw [hrpow, add_div, mul_div_cancel_left₀ _ (ht_pos k).ne']
    have hrVec_lim : ∀ i, Tendsto (fun j ↦ rVec (η j) i / t (η j)) atTop (𝓝 0) := fun i ↦
      squeeze_zero_norm (fun j ↦ by
        have hcoord : |rVec (η j) i| ≤ pTensorResidual m A q y (x (η j)) := by
          simpa [pTensorResidual_def, rVec, p, Real.norm_eq_abs] using
            PiLp.norm_apply_le (WithLp.toLp 2 (rVec (η j))) i
        have hlt := hx_lt (η j); have hpos_j : 0 < (η j : ℝ) + 1 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos (η j)), div_le_iff₀ (ht_pos (η j))]
        calc |rVec (η j) i| ≤ pTensorResidual m A q y (x (η j)) := hcoord
          _ ≤ t (η j) / ((η j : ℝ) + 1) := (le_div_iff₀ hpos_j).mpr (by linarith)
          _ = 1 / ((η j : ℝ) + 1) * t (η j) := by ring) <| tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hη_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hψ_Ad : ∀ i, Tendsto (fun j ↦ signedRpow p (tensorMulVec A (d (η j)) i)) atTop
        (𝓝 (signedRpow p (tensorMulVec A dStar i))) := fun i ↦
      ((continuous_signedRpow hp_pos).continuousAt.comp
        (((continuous_apply i).comp (continuous_tensorMulVec_right A)).continuousAt)).tendsto.comp
        hd_η
    have hs_eq : ∀ j, (t (η j))⁻¹ = s (ψ j) / (1 - s (ψ j)) := fun j ↦ by
      have hspos : (1 + t (φ (ψ j))) ≠ 0 := by linarith [ht_pos (φ (ψ j))]
      simp only [s, η, Function.comp_apply]; field_simp [hspos, (ht_pos (φ (ψ j))).ne']; ring
    have ht_eq : ∀ j, t (η j) = (1 - s (ψ j)) / s (ψ j) := fun j ↦ by
      have hspos : (1 + t (φ (ψ j))) ≠ 0 := by linarith [ht_pos (φ (ψ j))]
      simp only [s, η, Function.comp_apply]; field_simp [hspos]; ring
    rcases hsStar_mem.1.eq_or_lt with hs0 | hs_pos
    · have ht_inv_lim : Tendsto (fun j ↦ (t (η j))⁻¹) atTop (𝓝 0) := by
        rw [show (fun j ↦ (t (η j))⁻¹) = fun j ↦ s (ψ j) / (1 - s (ψ j)) from funext hs_eq]
        have hlim : Tendsto (fun j ↦ s (ψ j) / (1 - s (ψ j))) atTop (𝓝 (sStar / (1 - sStar))) :=
          hs_lim.div (tendsto_const_nhds.sub hs_lim) (by linarith : 1 - sStar ≠ 0)
        simpa [← hs0] using hlim
      have hmin_lim : ∀ i, min (dStar i) (signedRpow p (tensorMulVec A dStar i)) = 0 := fun i ↦ by
        have h1 : Tendsto (fun j ↦ y i * (t (η j))⁻¹ + d (η j) i) atTop (𝓝 (dStar i)) := by
          simpa using ((tendsto_const_nhds (x := y i)).mul ht_inv_lim).add (hd_c i)
        have h2 : Tendsto (fun j ↦ signedRpow p (tensorMulVec A (d (η j)) i) +
            signedRpow p (w i) * (t (η j))⁻¹) atTop
            (𝓝 (signedRpow p (tensorMulVec A dStar i))) := by
          simpa using (hψ_Ad i).add
            ((tendsto_const_nhds (x := signedRpow p (w i))).mul ht_inv_lim)
        exact tendsto_nhds_unique (by simp_rw [hrVec_div_eq, div_eq_mul_inv]; exact h1.min h2)
          (hrVec_lim i)
      obtain ⟨i, hi⟩ := hA dStar hdStar_ne
      have hle := mul_nonpos_of_min_eq_zero (le_refl 0) (le_refl 0) (mul_zero 0)
        (by simpa using hmin_lim i)
      simp at hle; linarith
    · rcases hsStar_mem.2.lt_or_eq with hs_lt | hs1
      · set tStar : ℝ := (1 - sStar) / sStar
        have htStar_pos : 0 < tStar := div_pos (by linarith) hs_pos
        have ht_inv_lim : Tendsto (fun j ↦ (t (η j))⁻¹) atTop (𝓝 tStar⁻¹) :=
          (show Tendsto (fun j ↦ t (η j)) atTop (𝓝 tStar) from by
            rw [show (fun j ↦ t (η j)) = fun j ↦ (1 - s (ψ j)) / s (ψ j) from funext ht_eq]
            exact (tendsto_const_nhds.sub hs_lim).div hs_lim hs_pos.ne').inv₀ htStar_pos.ne'
        let xStar : ι → ℝ := y + tStar • dStar
        have hxStar_ne : xStar - y ≠ 0 := by
          rw [add_sub_cancel_left]; exact smul_ne_zero htStar_pos.ne' hdStar_ne
        have hmin_lim : ∀ i,
            min (xStar i) (signedRpow p (tensorMulVec A (xStar - y) i) + signedRpow p (w i)) =
              0 := fun i ↦ by
          have hlim_div : min (y i * tStar⁻¹ + dStar i)
              (signedRpow p (tensorMulVec A dStar i) + signedRpow p (w i) * tStar⁻¹) = 0 :=
            tendsto_nhds_unique (by
              simp_rw [hrVec_div_eq, div_eq_mul_inv]
              exact ((tendsto_const_nhds.mul ht_inv_lim).add (hd_c i)).min
                ((hψ_Ad i).add (tendsto_const_nhds.mul ht_inv_lim))) (hrVec_lim i)
          have hmul_min := congrArg (· * tStar) hlim_div
          rw [zero_mul, min_mul_of_nonneg _ _ htStar_pos.le] at hmul_min
          have h1 : (y i * tStar⁻¹ + dStar i) * tStar = xStar i := by
            simp only [xStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [add_mul, mul_assoc, inv_mul_cancel₀ htStar_pos.ne', mul_one, mul_comm (dStar i)]
          have h2 : (signedRpow p (tensorMulVec A dStar i) + signedRpow p (w i) * tStar⁻¹) * tStar =
              signedRpow p (tensorMulVec A (xStar - y) i) + signedRpow p (w i) := by
            have hrpow := signedRpow_tensorMulVec_scale hm A htStar_pos dStar i
            rw [show tStar • dStar = xStar - y from (add_sub_cancel_left y _).symm] at hrpow
            rw [add_mul, mul_assoc, inv_mul_cancel₀ htStar_pos.ne', mul_one, hrpow, mul_comm tStar]
          rwa [h1, h2] at hmul_min
        obtain ⟨i, hi⟩ := hA (xStar - y) hxStar_ne; rw [Pi.sub_apply] at hi
        linarith [mul_nonpos_of_min_eq_zero (hy_nn i) (hw_nn i) (hyw i) (hmin_lim i)]
      · have ht_gt0 : Tendsto (fun j ↦ t (η j)) atTop (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun j ↦ ht_pos (η j))
          rw [show (fun j ↦ t (η j)) = fun j ↦ (1 - s (ψ j)) / s (ψ j) from funext ht_eq]
          have hlim : Tendsto (fun j ↦ (1 - s (ψ j)) / s (ψ j)) atTop
              (𝓝 ((1 - sStar) / sStar)) :=
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim).div hs_lim (hs1 ▸ one_ne_zero)
          simpa [hs1] using hlim
        exact zzh_case_three_contradiction hA hy_nn hw_nn hyw hdStar_ne
          (tendsto_inv_nhdsGT_zero.comp ht_gt0) (fun j i ↦ hrVec_div_eq (η j) i) hrVec_lim hd_c
          hψ_Ad

/-- **Zheng–Zhang–Huang (2019) global distance error bound**: for `2 ≤ m`, `IsPTensor A`, and
`y ∈ tcpSolutionSet A q`, `Metric.infDist x (tcpSolutionSet A q) ≤ c * pTensorResidual m A q y x`.
-/
theorem IsPTensor.exists_infDist_le_pTensorResidual {m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) {q y : ι → ℝ}
    (hy : y ∈ tcpSolutionSet A q) :
    ∃ c > 0, ∀ x : ι → ℝ,
      Metric.infDist x (tcpSolutionSet A q) ≤ c * pTensorResidual m A q y x := by
  obtain ⟨c, hc, hbd⟩ := hA.exists_norm_sub_le_pTensorResidual hm hy
  exact ⟨c, hc, fun x ↦ (Metric.infDist_le_dist_of_mem hy).trans (by
    simpa [dist_eq_norm] using hbd x)⟩

/-- **Zheng–Zhang–Huang (2019) Euclidean `ℓ₂` norm error bound**: for `2 ≤ m`, `IsPTensor A`, and
`y ∈ tcpSolutionSet A q`, `‖WithLp.toLp 2 (x - y)‖ ≤ c * pTensorResidual m A q y x`. -/
theorem IsPTensor.exists_euclidean_norm_sub_le_pTensorResidual {m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) {q y : ι → ℝ}
    (hy : y ∈ tcpSolutionSet A q) :
    ∃ c > 0, ∀ x : ι → ℝ, ‖WithLp.toLp 2 (x - y)‖ ≤ c * pTensorResidual m A q y x := by
  by_cases hemp : IsEmpty ι
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [show x - y = 0 from Subsingleton.elim _ _, WithLp.toLp_zero, norm_zero, one_mul]
    exact pTensorResidual_nonneg m A q y x
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨c, hc, hbd⟩ := hA.exists_norm_sub_le_pTensorResidual hm hy
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨Real.sqrt (Fintype.card ι) * c, mul_pos (Real.sqrt_pos.mpr hcard_pos) hc, fun x ↦ ?_⟩
    have hnorm_le : ‖WithLp.toLp 2 (x - y)‖ ≤ Real.sqrt (Fintype.card ι) * ‖x - y‖ := by
      have hsq : ‖WithLp.toLp 2 (x - y)‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ‖x - y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc
          ∑ i : ι, (WithLp.toLp 2 (x - y)).ofLp i ^ 2 ≤ ∑ _i : ι, ‖x - y‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa [Real.norm_eq_abs, sq_abs] using
                pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (x - y) i) 2
          _ = (Fintype.card ι : ℝ) * ‖x - y‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      calc
        ‖WithLp.toLp 2 (x - y)‖ = Real.sqrt (‖WithLp.toLp 2 (x - y)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((Fintype.card ι : ℝ) * ‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (Fintype.card ι) * ‖x - y‖ := by
          rw [Real.sqrt_mul hcard_pos.le, Real.sqrt_sq (norm_nonneg _)]
    calc
      ‖WithLp.toLp 2 (x - y)‖ ≤ Real.sqrt (Fintype.card ι) * ‖x - y‖ := hnorm_le
      _ ≤ Real.sqrt (Fintype.card ι) * (c * pTensorResidual m A q y x) :=
        mul_le_mul_of_nonneg_left (hbd x) (Real.sqrt_nonneg _)
      _ = (Real.sqrt (Fintype.card ι) * c) * pTensorResidual m A q y x := by ring

/-- **Zheng–Zhang–Huang (2019) Euclidean `ℓ₂` distance error bound** in `EuclideanSpace ℝ ι`. -/
theorem IsPTensor.exists_euclidean_infDist_le_pTensorResidual {m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) {q y : ι → ℝ}
    (hy : y ∈ tcpSolutionSet A q) :
    ∃ c > 0, ∀ x : ι → ℝ,
      Metric.infDist (WithLp.toLp 2 x) (WithLp.toLp 2 '' tcpSolutionSet A q) ≤
        c * pTensorResidual m A q y x := by
  obtain ⟨c, hc, hbd⟩ := hA.exists_euclidean_norm_sub_le_pTensorResidual hm hy
  refine ⟨c, hc, fun x ↦ ?_⟩
  refine (Metric.infDist_le_dist_of_mem (x := WithLp.toLp 2 x) (Set.mem_image_of_mem _ hy)).trans ?_
  simpa [dist_eq_norm, WithLp.toLp_sub] using hbd x

/-- Global error bound predicate for `pTensorResidual` in the `ℓ∞` metric. -/
theorem IsPTensor.hasErrorBound_pTensorResidual {m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) {q y : ι → ℝ}
    (hy : y ∈ tcpSolutionSet A q) :
    HasErrorBound (tcpSolutionSet A q) (pTensorResidual m A q y) :=
  hA.exists_infDist_le_pTensorResidual hm hy

/-- Global error bound predicate for `pTensorResidual` in `EuclideanSpace ℝ ι`. -/
theorem IsPTensor.hasErrorBound_euclidean_pTensorResidual {m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) {q y : ι → ℝ}
    (hy : y ∈ tcpSolutionSet A q) :
    HasErrorBound (WithLp.toLp 2 '' tcpSolutionSet A q)
      (fun x : EuclideanSpace ℝ ι ↦ pTensorResidual m A q y x.ofLp) := by
  obtain ⟨c, hc, hbd⟩ := hA.exists_euclidean_infDist_le_pTensorResidual hm hy
  exact ⟨c, hc, fun x ↦ by simpa using hbd x.ofLp⟩

/-- Level-boundedness of `pTensorResidual` for any `P`-tensor `A`. -/
theorem IsPTensor.isLevelBounded_pTensorResidual {m : ℕ} {ι : Type*} [Fintype ι]
    (hm : 2 ≤ m) {A : (Fin m → ι) → ℝ} (hA : IsPTensor A) {q y : ι → ℝ}
    (hy : y ∈ tcpSolutionSet A q) :
    IsLevelBounded (pTensorResidual m A q y) :=
  IsLevelBounded.of_hasEpsErrorBound
    ((hA.hasErrorBound_pTensorResidual hm hy).hasEpsErrorBound le_rfl)
    ⟨y, hy⟩ (hA.isR0Tensor.isBounded_tcpSolutionSet hm q)
end ZhengZhangHuang

/-! ### Part 4: Concrete witnesses -/

section Witnesses

/-- The order-`m` identity tensor on `ι`, equal to `1` on the main diagonal `∀ j, α j = α 0`
when `0 < m` (and `0` when `m = 0`). -/
def idTensor (m : ℕ) (ι : Type*) [DecidableEq ι] : (Fin m → ι) → ℝ :=
  fun α ↦ if hm : 0 < m then if ∀ j : Fin m, α j = α ⟨0, hm⟩ then 1 else 0 else 0

theorem idTensor_def (m : ℕ) (ι : Type*) [DecidableEq ι] :
    idTensor m ι =
      fun α ↦ if hm : 0 < m then if ∀ j : Fin m, α j = α ⟨0, hm⟩ then 1 else 0 else 0 := rfl

@[simp, grind =] theorem idTensor_apply (m : ℕ) {ι : Type*} [DecidableEq ι] (α : Fin m → ι) :
    idTensor m ι α =
      if hm : 0 < m then if ∀ j : Fin m, α j = α ⟨0, hm⟩ then 1 else 0 else 0 := rfl

theorem idTensor_apply_of_pos {m : ℕ} (hm : 0 < m) {ι : Type*} [DecidableEq ι] (α : Fin m → ι) :
    idTensor m ι α = if ∀ j : Fin m, α j = α ⟨0, hm⟩ then 1 else 0 := by simp [hm]

/-- Contraction of `idTensor m ι` against `x` raises each coordinate to `m - 1` when `1 ≤ m`. -/
theorem tensorMulVec_idTensor {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (hm : 1 ≤ m)
    (x : ι → ℝ) (i : ι) : tensorMulVec (idTensor m ι) x i = x i ^ (m - 1) := by
  have h0_idx : Fin.cast (Nat.sub_add_cancel hm).symm ⟨0, hm⟩ = (0 : Fin (m - 1 + 1)) :=
    Fin.ext rfl
  rw [tensorMulVec_apply hm, Finset.sum_eq_single (fun _ : Fin (m - 1) ↦ i)]
  · have hdiag : ∀ j : Fin m,
        (Fin.cons i (fun _ : Fin (m - 1) ↦ i) ∘ Fin.cast (Nat.sub_add_cancel hm).symm) j =
          (Fin.cons i (fun _ : Fin (m - 1) ↦ i) ∘ Fin.cast (Nat.sub_add_cancel hm).symm)
            ⟨0, hm⟩ := fun j ↦ by
      simp only [Function.comp_apply, h0_idx, Fin.cons_zero]
      cases Fin.cast (Nat.sub_add_cancel hm).symm j using Fin.cases with
      | zero => rfl | succ _ => rfl
    rw [idTensor_apply_of_pos hm]; split_ifs; simp
  · intro α _ hne
    have hnot : ¬ ∀ j : Fin m,
        (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) j =
          (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) ⟨0, hm⟩ := fun hall ↦ by
      apply hne; ext k
      have hk := hall (Fin.cast (Nat.sub_add_cancel hm) k.succ)
      have hk' : Fin.cast (Nat.sub_add_cancel hm).symm (Fin.cast (Nat.sub_add_cancel hm) k.succ) =
          k.succ := Fin.ext rfl
      simp only [Function.comp_apply, h0_idx, hk', Fin.cons_zero, Fin.cons_succ] at hk; exact hk
    rw [idTensor_apply_of_pos hm]; split_ifs; rw [zero_mul]
  · intro hi; exact absurd (Finset.mem_univ _) hi

/-- For `1 ≤ m`, `idTensor m ι` is an `S`-tensor. -/
theorem isSTensor_idTensor {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (hm : 1 ≤ m) :
    IsSTensor (idTensor m ι) :=
  ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ by simp [tensorMulVec_idTensor hm]⟩

/-- For even `m ≥ 2`, `idTensor m ι` is a `P`-tensor. -/
theorem isPTensor_idTensor {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (he : Even m)
    (hm : 2 ≤ m) : IsPTensor (idTensor m ι) := by
  intro x hx; obtain ⟨i, hi⟩ := Function.ne_iff.mp hx; refine ⟨i, ?_⟩
  rw [tensorMulVec_idTensor (by omega : 1 ≤ m),
    show x i * x i ^ (m - 1) = x i ^ m by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']]
  rcases he with ⟨k, rfl⟩; rw [← two_mul, pow_mul]; exact pow_pos (sq_pos_of_ne_zero hi) k

/-- For `2 ≤ m`, `idTensor m ι` is an `R₀`-tensor. -/
theorem isR0Tensor_idTensor {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (hm : 2 ≤ m) :
    IsR0Tensor (idTensor m ι) := by
  intro x hx; rw [isTCPSolution_iff] at hx; ext i
  have hcomp := hx.2.2 i
  simp only [Pi.add_apply, Pi.zero_apply, add_zero, tensorMulVec_idTensor (by omega : 1 ≤ m)]
    at hcomp
  rw [show x i * x i ^ (m - 1) = x i ^ m by
    conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']] at hcomp
  exact eq_zero_of_pow_eq_zero hcomp

/-- No odd-order tensor on `Fin 1` is a `P`-tensor. -/
theorem not_isPTensor_fin_one_of_odd {m : ℕ} (ho : Odd m) (hm : 1 ≤ m)
    (A : (Fin m → Fin 1) → ℝ) : ¬ IsPTensor A := by
  intro hP; let e : Fin 1 → ℝ := fun _ ↦ 1
  have he_ne : e ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [e] at h0
  obtain ⟨i, hi⟩ := hP e he_ne; obtain ⟨j, hj⟩ := hP (-e) (neg_ne_zero.mpr he_ne)
  have hi0 : i = 0 := Fin.eq_zero i; have hj0 : j = 0 := Fin.eq_zero j; subst hi0; subst hj0
  have heven : Even (m - 1) := by rcases ho with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hneg : tensorMulVec A (-e) = tensorMulVec A e := by
    rw [show (-e : Fin 1 → ℝ) = (-1 : ℝ) • e by simp, tensorMulVec_smul hm,
      heven.neg_one_pow, one_smul]
  rw [hneg, Pi.neg_apply] at hj; linarith

/-- Symmetric `Fin 2` order-2 swap tensor: an `S`-tensor that is not an `R₀`-tensor. -/
def swapTensor2 : (Fin 2 → Fin 2) → ℝ := tensorOfMatrix (Matrix.of ![![0, 1], ![1, 0]])

theorem swapTensor2_def : swapTensor2 = tensorOfMatrix (Matrix.of ![![0, 1], ![1, 0]]) := rfl

/-- `swapTensor2` is an `S`-tensor. -/
theorem isSTensor_swapTensor2 : IsSTensor swapTensor2 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ ?_⟩
  rw [swapTensor2_def, tensorMulVec_tensorOfMatrix]
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- `swapTensor2` is not an `R₀`-tensor. -/
theorem not_isR0Tensor_swapTensor2 : ¬ IsR0Tensor swapTensor2 := by
  intro hR0
  have hsol : IsTCPSolution swapTensor2 0 ![1, 0] := by
    rw [swapTensor2_def, isTCPSolution_tensorOfMatrix_iff_isLCPSolution, isLCPSolution_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> simp,
      fun i ↦ by fin_cases i <;> simp⟩
  have h0 := congrFun (hR0 ![1, 0] hsol) 0; norm_num at h0

/-- Negated identity order-2 tensor on `Fin 2`: an `R₀`-tensor that is not an `S`-tensor. -/
def negIdTensor2 : (Fin 2 → Fin 2) → ℝ := tensorOfMatrix (-1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem negIdTensor2_def : negIdTensor2 = tensorOfMatrix (-1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- `negIdTensor2` is an `R₀`-tensor. -/
theorem isR0Tensor_negIdTensor2 : IsR0Tensor negIdTensor2 := by
  rw [negIdTensor2_def, isR0Tensor_tensorOfMatrix_iff_isR0Matrix]; exact Matrix.isR0Matrix_neg_one

/-- `negIdTensor2` is not an `S`-tensor. -/
theorem not_isSTensor_negIdTensor2 : ¬ IsSTensor negIdTensor2 := by
  rintro ⟨x, hx, hAx⟩; have h0 := hAx 0
  rw [negIdTensor2_def, tensorMulVec_tensorOfMatrix, Matrix.neg_mulVec, Matrix.one_mulVec,
    Pi.neg_apply] at h0
  linarith [hx 0]

/-- Existence of an order-2 `Fin 2` `S`-tensor that is not an `R₀`-tensor. -/
theorem exists_isSTensor_not_isR0Tensor_fin_two :
    ∃ A : (Fin 2 → Fin 2) → ℝ, IsSTensor A ∧ ¬ IsR0Tensor A :=
  ⟨swapTensor2, isSTensor_swapTensor2, not_isR0Tensor_swapTensor2⟩

/-- Existence of an order-2 `Fin 2` `R₀`-tensor that is not an `S`-tensor. -/
theorem exists_isR0Tensor_not_isSTensor_fin_two :
    ∃ A : (Fin 2 → Fin 2) → ℝ, IsR0Tensor A ∧ ¬ IsSTensor A :=
  ⟨negIdTensor2, isR0Tensor_negIdTensor2, not_isSTensor_negIdTensor2⟩

/-- Explicit order-4, dimension-2 non-diagonal `P`-tensor witness (which is not copositive). -/
def nonDiagPTensor4 : (Fin 4 → Fin 2) → ℝ :=
  fun α ↦ idTensor 4 (Fin 2) α + if α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∧ α 3 = 1 then -3 else 0

theorem nonDiagPTensor4_def :
    nonDiagPTensor4 = fun α ↦ idTensor 4 (Fin 2) α +
      if α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∧ α 3 = 1 then -3 else 0 := rfl

@[simp, grind =] theorem nonDiagPTensor4_apply (α : Fin 4 → Fin 2) :
    nonDiagPTensor4 α = idTensor 4 (Fin 2) α +
      if α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∧ α 3 = 1 then -3 else 0 := rfl

/-- `nonDiagPTensor4` has nonzero off-diagonal entry at `![0, 1, 1, 1]`. -/
theorem nonDiagPTensor4_not_diag : nonDiagPTensor4 ![0, 1, 1, 1] ≠ 0 := by
  have hid : idTensor 4 (Fin 2) ![0, 1, 1, 1] = 0 := by
    simp only [idTensor_apply, show (0 : ℕ) < 4 by decide, ↓reduceDIte, ite_eq_right_iff]
    intro h; have h1 := h 1; simp at h1
  rw [nonDiagPTensor4_apply, hid]; norm_num

private lemma tensorMulVec_nonDiagPTensor4_apply (x : Fin 2 → ℝ) :
    tensorMulVec nonDiagPTensor4 x 0 = x 0 ^ 3 - 3 * x 1 ^ 3 ∧
      tensorMulVec nonDiagPTensor4 x 1 = x 1 ^ 3 := by
  let P : (Fin 4 → Fin 2) → ℝ :=
    fun α ↦ if α 0 = 0 ∧ α 1 = 1 ∧ α 2 = 1 ∧ α 3 = 1 then -3 else 0
  have hsplit : nonDiagPTensor4 = idTensor 4 (Fin 2) + P := funext fun α ↦ rfl
  have hid0 := tensorMulVec_idTensor (by decide : 1 ≤ 4) x 0
  have hid1 := tensorMulVec_idTensor (by decide : 1 ≤ 4) x 1
  have hP0 : tensorMulVec P x 0 = -3 * x 1 ^ 3 := by
    rw [tensorMulVec_apply (by decide : 1 ≤ 4), Finset.sum_eq_single (fun _ : Fin 3 ↦ (1 : Fin 2))]
    · rw [show (Fin.cons (0 : Fin 2) (fun _ : Fin 3 ↦ (1 : Fin 2)) ∘
          Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 4)).symm) = ![0, 1, 1, 1] from
        funext fun j ↦ by fin_cases j <;> rfl]
      simp [P]
    · intro α _ hne
      have hnot : ¬ (α 0 = 1 ∧ α 1 = 1 ∧ α 2 = 1) := fun ⟨h0, h1, h2⟩ ↦ hne <| funext fun j ↦ by
        fin_cases j <;> assumption
      rw [show (Fin.cons (0 : Fin 2) α ∘
          Fin.cast (Nat.sub_add_cancel (by decide : 1 ≤ 4)).symm) = ![0, α 0, α 1, α 2] from
        funext fun j ↦ by fin_cases j <;> rfl]
      simp [P, hnot]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have hP1 : tensorMulVec P x 1 = 0 := by
    rw [tensorMulVec_apply (by decide : 1 ≤ 4)]
    exact Finset.sum_eq_zero fun α _ ↦ by simp [P]
  rw [hsplit, tensorMulVec_add_left]
  exact ⟨by simp [hid0, hP0]; ring, by simp [hid1, hP1]⟩

/-- `nonDiagPTensor4` is a `P`-tensor. -/
theorem isPTensor_nonDiagPTensor4 : IsPTensor nonDiagPTensor4 := by
  intro x hx; by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    refine ⟨0, ?_⟩
    rw [(tensorMulVec_nonDiagPTensor4_apply x).1, h1]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    rw [show x 0 * x 0 ^ 3 = (x 0 * x 0) ^ 2 by ring]
    exact sq_pos_of_ne_zero (mul_ne_zero h0 h0)
  · refine ⟨1, ?_⟩
    rw [(tensorMulVec_nonDiagPTensor4_apply x).2, show x 1 * x 1 ^ 3 = (x 1 * x 1) ^ 2 by ring]
    exact sq_pos_of_ne_zero (mul_ne_zero h1 h1)

/-- `nonDiagPTensor4` takes negative form value at `![1, 1]`. -/
theorem tensorForm_nonDiagPTensor4_ones_neg : tensorForm nonDiagPTensor4 ![1, 1] < 0 := by
  rw [tensorForm_def, dotProduct, Fin.sum_univ_two,
    (tensorMulVec_nonDiagPTensor4_apply ![1, 1]).1,
    (tensorMulVec_nonDiagPTensor4_apply ![1, 1]).2]
  norm_num

/-- Existence of a non-diagonal `Fin 4 → Fin 2` `P`-tensor. -/
theorem exists_isPTensor_nonDiag_fin_four_fin_two :
    ∃ A : (Fin 4 → Fin 2) → ℝ, IsPTensor A ∧ A ![0, 1, 1, 1] ≠ 0 :=
  ⟨nonDiagPTensor4, isPTensor_nonDiagPTensor4, nonDiagPTensor4_not_diag⟩

end Witnesses

end Complementarity
