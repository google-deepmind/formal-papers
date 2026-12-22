module

public import PaperLib.Optimization.Complementarity.Tensor
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Tensor-Matrix Contraction, Partial Symmetrization, and Jacobian Calculus

Reusable foundations for higher-order tensor-matrix contractions `A x^{m - 2}`, partial
symmetrization over the trailing `m - 1` modes, contraction-invariance identities, and the exact
Fréchet derivative `D(A x^{m - 1})(x) = (m - 1) \hat{A} x^{m - 2}` of homogeneous tensor-vector
maps (Qi–Luo 2017, *Tensor Analysis: Spectral Theory and Special Tensors*; Han 2017,
*Applied Mathematics Letters* 69:49–54).

## Main declarations

- **Tensor-matrix contraction**: `Complementarity.tensorMulMat`,
  `Complementarity.tensorMulMat_def`, `Complementarity.tensorMulMat_apply`,
  `Complementarity.tensorMulMat_lt_two`, `Complementarity.tensorMulMat_two`,
  `Complementarity.tensorMulMat_add_left`, `Complementarity.tensorMulMat_smul_left`,
  `Complementarity.tensorMulMat_smul`, `Complementarity.tensorMulMat_zero_right`,
  `Complementarity.tensorMulMat_mulVec_eq_tensorMulVec`,
  `Complementarity.continuous_tensorMulMat`, `Complementarity.continuous_tensorMulMat_right`,
  `Complementarity.contDiff_tensorMulMat_apply`, `Complementarity.contDiff_tensorMulMat`.
- **Partial symmetrization**: `Complementarity.partialSymmetrize`,
  `Complementarity.partialSymmetrize_def`, `Complementarity.partialSymmetrize_apply`,
  `Complementarity.partialSymmetrize_zero_order`, `Complementarity.partialSymmetrize_one_order`,
  `Complementarity.partialSymmetrize_perm_tail`, `Complementarity.partialSymmetrize_idempotent`,
  `Complementarity.partialSymmetrize_of_perm_invariant`,
  `Complementarity.tensorMulVec_partialSymmetrize`,
  `Complementarity.tensorForm_partialSymmetrize`,
  `Complementarity.tensorMulMat_partialSymmetrize_mulVec`,
  `Complementarity.isSymm_tensorMulMat_partialSymmetrize`,
  `Complementarity.transpose_tensorMulMat_partialSymmetrize_mulVec`.
- **Fréchet derivative and smoothness of tensor-vector contractions**:
  `Complementarity.hasFDerivAt_tensorMulVec`, `Complementarity.fderiv_tensorMulVec`,
  `Complementarity.fderiv_tensorMulVec_apply`, `Complementarity.contDiff_tensorMulVec`.

## References

* A. Dutta, Bharat Kumar, Deepmala, A. K. Das, *Solution of Tensor Complementarity Problem Using
  Homotopy Function*, arXiv:2205.02042 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix
open scoped ContDiff Topology

namespace Complementarity

/-! ### Part 1: Tensor-matrix contraction `A x^{m - 2}` -/

section TensorMulMat

variable {m : ℕ} {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- The `(m - 2)`-fold tensor-matrix contraction `A x^{m - 2} : Matrix ι ι R`, whose `(i, j)`-th
entry is `∑ α : Fin (m - 2) → ι, A (i, j, α) * ∏ k : Fin (m - 2), x (α k)` when `2 ≤ m`, and `0`
when `m < 2`. -/
@[expose] def tensorMulMat (A : (Fin m → ι) → R) (x : ι → R) : Matrix ι ι R :=
  if hm : 2 ≤ m then
    Matrix.of fun i j ↦ ∑ α : Fin (m - 2) → ι,
      A (Fin.cons i (Fin.cons j α) ∘ Fin.cast (by omega)) * ∏ k : Fin (m - 2), x (α k)
  else 0

/-- Definitional expansion of `Complementarity.tensorMulMat`. -/
theorem tensorMulMat_def (A : (Fin m → ι) → R) (x : ι → R) :
    tensorMulMat A x =
      if hm : 2 ≤ m then
        Matrix.of fun i j ↦ ∑ α : Fin (m - 2) → ι,
          A (Fin.cons i (Fin.cons j α) ∘ Fin.cast (by omega)) * ∏ k : Fin (m - 2), x (α k)
      else 0 := rfl

/-- Entrywise formula for `Complementarity.tensorMulMat` when `2 ≤ m`. -/
@[simp, grind =]
theorem tensorMulMat_apply (hm : 2 ≤ m) (A : (Fin m → ι) → R) (x : ι → R) (i j : ι) :
    tensorMulMat A x i j = ∑ α : Fin (m - 2) → ι,
      A (Fin.cons i (Fin.cons j α) ∘ Fin.cast (by omega)) * ∏ k : Fin (m - 2), x (α k) := by
  simp [tensorMulMat, hm]

/-- When `m < 2`, `Complementarity.tensorMulMat A x` vanishes identically. -/
@[simp]
theorem tensorMulMat_lt_two (hm : m < 2) (A : (Fin m → ι) → R) (x : ι → R) :
    tensorMulMat A x = 0 := by
  simp [tensorMulMat, Nat.not_le.mpr hm]

/-- For an order-`2` tensor `A`, `tensorMulMat A x` is independent of `x` and coincides with
`matrixOfTensor A`. -/
theorem tensorMulMat_two (A : (Fin 2 → ι) → R) (x : ι → R) :
    tensorMulMat A x = matrixOfTensor A := by
  ext i j
  rw [tensorMulMat_apply (le_rfl : 2 ≤ 2), matrixOfTensor_apply,
    Finset.sum_eq_single (fun _ : Fin 0 ↦ i)]
  · rw [Finset.prod_eq_one fun k _ ↦ Fin.elim0 k, mul_one]
    congr 1
    ext k
    fin_cases k <;> rfl
  · intro α _ hne
    exact absurd (funext fun k ↦ Fin.elim0 k) hne
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Additivity of `tensorMulMat A x` in the tensor argument `A`. -/
theorem tensorMulMat_add_left (A B : (Fin m → ι) → R) (x : ι → R) :
    tensorMulMat (A + B) x = tensorMulMat A x + tensorMulMat B x := by
  by_cases hm : 2 ≤ m
  · ext i j
    simp [tensorMulMat_apply hm, add_mul, Finset.sum_add_distrib]
  · simp [tensorMulMat_lt_two (Nat.not_le.mp hm)]

/-- Scalar linearity of `tensorMulMat A x` in the tensor argument `A`. -/
theorem tensorMulMat_smul_left (c : R) (A : (Fin m → ι) → R) (x : ι → R) :
    tensorMulMat (c • A) x = c • tensorMulMat A x := by
  by_cases hm : 2 ≤ m
  · ext i j
    simp only [tensorMulMat_apply hm, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  · simp [tensorMulMat_lt_two (Nat.not_le.mp hm)]

/-- Homogeneity of `tensorMulMat A` in the vector argument of degree `m - 2` when `2 ≤ m`. -/
theorem tensorMulMat_smul (hm : 2 ≤ m) (A : (Fin m → ι) → R) (c : R) (x : ι → R) :
    tensorMulMat A (c • x) = c ^ (m - 2) • tensorMulMat A x := by
  ext i j
  simp only [tensorMulMat_apply hm, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- When `3 ≤ m`, `tensorMulMat A 0 = 0`. -/
theorem tensorMulMat_zero_right (hm : 3 ≤ m) (A : (Fin m → ι) → R) :
    tensorMulMat A (0 : ι → R) = 0 := by
  ext i j
  rw [tensorMulMat_apply (by omega)]
  simp only [Matrix.zero_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (by simp), mul_zero]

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

omit [Fintype ι] [CommSemiring R] in
private lemma prod_cons_cast {m : ℕ} (hm : 1 ≤ m) {S : Type*} [CommMonoid S]
    (x : ι → S) (j : ι) (α : Fin (m - 1) → ι) :
    (∏ k : Fin m, x ((Fin.cons j α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) k)) =
      x j * ∏ k : Fin (m - 1), x (α k) := by
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
  rw [← e.prod_comp]
  have heq : ∀ k : Fin (m - 1 + 1), Fin.cast (Nat.sub_add_cancel hm).symm (e k) = k := fun _ ↦
    Fin.ext rfl
  simp only [Function.comp_apply, heq, Fin.prod_univ_succ]; rfl

omit [Fintype ι] [CommSemiring R] in
private lemma cons_cons_cast_eq {m : ℕ} (hm : 2 ≤ m) (i j : ι) (α : Fin (m - 2) → ι) :
    (Fin.cons i (Fin.cons j α) ∘ Fin.cast (by omega : m = m - 2 + 1 + 1)) =
      Fin.cons i (Fin.cons j α ∘ Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ m - 1)).symm) ∘
        Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm := by
  ext k
  simp only [Function.comp_apply]
  rcases k with ⟨kv, hkv⟩
  rcases Nat.eq_zero_or_pos kv with rfl | hkv1
  · rfl
  · rcases eq_or_ne kv 1 with rfl | hkv2
    · rfl
    · have hk2 : 2 ≤ kv := by omega
      have hL : Fin.cast (by omega : m = m - 2 + 1 + 1) ⟨kv, hkv⟩ =
          (Fin.succ (Fin.succ ⟨kv - 2, by omega⟩) : Fin (m - 2 + 1 + 1)) := by
        ext; simp; omega
      have hR1 : Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm ⟨kv, hkv⟩ =
          (Fin.succ ⟨kv - 1, by omega⟩ : Fin (m - 1 + 1)) := by
        ext; simp; omega
      have hR2 : Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ m - 1)).symm ⟨kv - 1, by omega⟩ =
          (Fin.succ ⟨kv - 2, by omega⟩ : Fin (m - 2 + 1)) := by
        ext; simp; omega
      rw [hL, hR1, Fin.cons_succ, Fin.cons_succ]
      simp only [Function.comp_apply, hR2, Fin.cons_succ]

/-- Multiplying the tensor-matrix contraction `tensorMulMat A x` by `x` recovers `tensorMulVec A x`
whenever `2 ≤ m`. -/
theorem tensorMulMat_mulVec_eq_tensorMulVec (hm : 2 ≤ m) (A : (Fin m → ι) → R) (x : ι → R) :
    tensorMulMat A x *ᵥ x = tensorMulVec A x := by
  ext i
  rw [tensorMulVec_apply (by omega : 1 ≤ m), ← Equiv.sum_comp (equivConsSub (by omega : 1 ≤ m - 1))]
  simp only [mulVec, dotProduct, tensorMulMat_apply hm, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hprod : (∏ k : Fin (m - 1), x ((equivConsSub (by omega : 1 ≤ m - 1) (j, α)) k)) =
      x j * ∏ k : Fin (m - 2), x (α k) :=
    prod_cons_cast (by omega : 1 ≤ m - 1) x j α
  rw [cons_cons_cast_eq hm i j α, hprod]
  dsimp [equivConsSub]
  ring

/-- Joint continuity of `(A, x) ↦ tensorMulMat A x`. -/
@[fun_prop]
theorem continuous_tensorMulMat [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R] :
    Continuous (fun p : ((Fin m → ι) → R) × (ι → R) ↦ tensorMulMat p.1 p.2) := by
  by_cases hm : 2 ≤ m
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp_rw [tensorMulMat_apply hm]
    refine continuous_finsetSum Finset.univ fun α _ ↦
      ((continuous_apply _).comp continuous_fst).mul
        (continuous_finsetProd Finset.univ fun k _ ↦ (continuous_apply _).comp continuous_snd)
  · simpa only [tensorMulMat_lt_two (Nat.not_le.mp hm)] using
      (continuous_const : Continuous fun _ ↦ (0 : Matrix ι ι R))

/-- Continuity of `x ↦ tensorMulMat A x`. -/
@[fun_prop]
theorem continuous_tensorMulMat_right [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
    (A : (Fin m → ι) → R) : Continuous (tensorMulMat A) :=
  continuous_tensorMulMat.comp (continuous_const.prodMk continuous_id)

end TensorMulMat

section TensorMulMatSmooth

private lemma contDiff_finset_prod {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} (s : Finset κ) (f : κ → E → ℝ) (hf : ∀ k ∈ s, ContDiff ℝ n (f k)) :
    ContDiff ℝ n (fun x ↦ ∏ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ n fun _ : E ↦ (1 : ℝ))
  | @insert a s ha ih =>
    have hmul : (fun x ↦ ∏ k ∈ insert a s, f k x) = fun x ↦ f a x * ∏ k ∈ s, f k x :=
      funext fun x ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Entrywise smoothness (`C^∞`) of `x ↦ tensorMulMat A x i j` over `ℝ`. -/
theorem contDiff_tensorMulMat_apply {m : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (i j : ι) :
    ContDiff ℝ ∞ (fun x : ι → ℝ ↦ tensorMulMat A x i j) := by
  by_cases hm : 2 ≤ m
  · simp_rw [tensorMulMat_apply hm]
    refine ContDiff.sum fun α _ ↦ ?_
    exact (contDiff_finset_prod Finset.univ (fun k (x : ι → ℝ) ↦ x (α k))
      fun k _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) (α k)).contDiff
        (𝕜 := ℝ) (n := ∞)).const_smul (R := ℝ) _
  · simp only [tensorMulMat_lt_two (Nat.not_le.mp hm), Matrix.zero_apply]
    exact contDiff_const

/-- Smoothness (`C^∞`) of `x ↦ (fun i j ↦ tensorMulMat A x i j)` over `ℝ`. -/
theorem contDiff_tensorMulMat {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) :
    ContDiff ℝ ∞ (fun x : ι → ℝ ↦ fun i j : ι ↦ tensorMulMat A x i j) :=
  contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ contDiff_tensorMulMat_apply A i j

end TensorMulMatSmooth

/-! ### Part 2: Partial symmetrization over trailing modes -/

section PartialSymmetrizeBasic

variable {m : ℕ} {ι R : Type*} [Field R]

private def precompPerm {α β : Type*} (σ : Equiv.Perm α) : (α → β) ≃ (α → β) where
  toFun f := f ∘ σ
  invFun f := f ∘ σ.symm
  left_inv f := funext fun x ↦ by simp
  right_inv f := funext fun x ↦ by simp

private def permuteTail {m : ℕ} (hm : 1 ≤ m) {ι : Type*}
    (σ : Equiv.Perm (Fin (m - 1))) (α : Fin m → ι) : Fin m → ι :=
  Fin.cons (α (Fin.cast (Nat.sub_add_cancel hm) 0))
      (fun k ↦ α (Fin.cast (Nat.sub_add_cancel hm) (σ k).succ)) ∘
    Fin.cast (Nat.sub_add_cancel hm).symm

private lemma permuteTail_one {m : ℕ} (hm : 1 ≤ m) {ι : Type*} (α : Fin m → ι) :
    permuteTail hm 1 α = α := by
  ext j
  dsimp [permuteTail]
  cases h : Fin.cast (Nat.sub_add_cancel hm).symm j using Fin.cases with
  | zero =>
    have hj : j = Fin.cast (Nat.sub_add_cancel hm) 0 := by
      ext; simpa using congrArg Fin.val h
    simp [hj]
  | succ k =>
    have hj : j = Fin.cast (Nat.sub_add_cancel hm) k.succ := by
      ext; simpa using congrArg Fin.val h
    simp [hj]

private lemma permuteTail_comp {m : ℕ} (hm : 1 ≤ m) {ι : Type*}
    (σ τ : Equiv.Perm (Fin (m - 1))) (α : Fin m → ι) :
    permuteTail hm σ (permuteTail hm τ α) = permuteTail hm (τ * σ) α := by
  ext j
  dsimp [permuteTail]
  cases Fin.cast (Nat.sub_add_cancel hm).symm j using Fin.cases with
  | zero => rfl
  | succ k => rfl

private noncomputable def tailPermOfFinPerm {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (m - 1))) :
    Equiv.Perm (Fin m) :=
  (finCongr (Nat.sub_add_cancel hm)).symm.trans
    ((Equiv.Perm.extendDomain σ
        (Equiv.ofInjective Fin.succ (Fin.succ_injective _))).trans
      (finCongr (Nat.sub_add_cancel hm)))

private lemma permuteTail_eq_comp_perm {m : ℕ} (hm : 1 ≤ m) {ι : Type*}
    (σ : Equiv.Perm (Fin (m - 1))) (α : Fin m → ι) :
    permuteTail hm σ α = α ∘ tailPermOfFinPerm hm σ := by
  ext j
  dsimp [permuteTail, tailPermOfFinPerm, finCongr]
  cases Fin.cast (Nat.sub_add_cancel hm).symm j using Fin.cases with
  | zero =>
    have hnot : (0 : Fin (m - 1 + 1)) ∉ Set.range Fin.succ := by
      rintro ⟨k, hk⟩; exact Fin.succ_ne_zero k hk
    rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot]
    rfl
  | succ k =>
    rw [Equiv.Perm.extendDomain_apply_subtype _ _ ⟨k, rfl⟩]
    have hsym : (Equiv.ofInjective Fin.succ (Fin.succ_injective _)).symm
        ⟨k.succ, ⟨k, rfl⟩⟩ = k := by
      apply (Equiv.ofInjective Fin.succ (Fin.succ_injective _)).injective
      simp
    simp [hsym]

private lemma permuteTail_cons_cast {m : ℕ} (hm : 1 ≤ m) {ι : Type*}
    (σ : Equiv.Perm (Fin (m - 1))) (i : ι) (β : Fin (m - 1) → ι) :
    permuteTail hm σ (Fin.cons i β ∘ Fin.cast (Nat.sub_add_cancel hm).symm) =
      Fin.cons i (β ∘ σ) ∘ Fin.cast (Nat.sub_add_cancel hm).symm := by
  ext j
  dsimp [permuteTail]
  cases Fin.cast (Nat.sub_add_cancel hm).symm j using Fin.cases with
  | zero => rfl
  | succ k => rfl

/-- Partial symmetrization of a tensor `A : (Fin m → ι) → R` over the last `m - 1` modes: when
`1 ≤ m`, averages `A` over all permutations of indices `1, …, m - 1` while keeping mode `0` fixed;
when `m = 0`, returns `A`. -/
@[expose] def partialSymmetrize (A : (Fin m → ι) → R) : (Fin m → ι) → R :=
  if hm : 1 ≤ m then
    fun α ↦ ((Nat.factorial (m - 1) : R))⁻¹ *
      ∑ σ : Equiv.Perm (Fin (m - 1)),
        A (Fin.cons (α (Fin.cast (Nat.sub_add_cancel hm) 0))
            (fun k ↦ α (Fin.cast (Nat.sub_add_cancel hm) (σ k).succ)) ∘
          Fin.cast (Nat.sub_add_cancel hm).symm)
  else A

/-- Definitional expansion of `Complementarity.partialSymmetrize`. -/
theorem partialSymmetrize_def (A : (Fin m → ι) → R) :
    partialSymmetrize A =
      if hm : 1 ≤ m then
        fun α ↦ ((Nat.factorial (m - 1) : R))⁻¹ *
          ∑ σ : Equiv.Perm (Fin (m - 1)),
            A (Fin.cons (α (Fin.cast (Nat.sub_add_cancel hm) 0))
                (fun k ↦ α (Fin.cast (Nat.sub_add_cancel hm) (σ k).succ)) ∘
              Fin.cast (Nat.sub_add_cancel hm).symm)
      else A := rfl

/-- Entrywise formula for `Complementarity.partialSymmetrize` when `1 ≤ m`. -/
@[simp, grind =]
theorem partialSymmetrize_apply (hm : 1 ≤ m) (A : (Fin m → ι) → R) (α : Fin m → ι) :
    partialSymmetrize A α = ((Nat.factorial (m - 1) : R))⁻¹ *
      ∑ σ : Equiv.Perm (Fin (m - 1)),
        A (Fin.cons (α (Fin.cast (Nat.sub_add_cancel hm) 0))
            (fun k ↦ α (Fin.cast (Nat.sub_add_cancel hm) (σ k).succ)) ∘
          Fin.cast (Nat.sub_add_cancel hm).symm) := by
  simp [partialSymmetrize, hm]

/-- Partial symmetrization of an order-`0` tensor is the identity. -/
@[simp]
theorem partialSymmetrize_zero_order (A : (Fin 0 → ι) → R) : partialSymmetrize A = A := by
  simp [partialSymmetrize]

/-- Partial symmetrization of an order-`1` tensor is the identity. -/
@[simp]
theorem partialSymmetrize_one_order (A : (Fin 1 → ι) → R) : partialSymmetrize A = A := by
  funext α
  rw [partialSymmetrize_apply (le_rfl : 1 ≤ 1)]
  norm_num
  change ∑ σ : Equiv.Perm (Fin 0), A (permuteTail (le_rfl : 1 ≤ 1) σ α) = A α
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
  · exact congrArg A (permuteTail_one (le_rfl : 1 ≤ 1) α)
  · intro σ _ hne
    exact absurd (Equiv.ext fun x ↦ Fin.elim0 x) hne
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Invariance of `partialSymmetrize A` under arbitrary permutations of the trailing `m - 1`
indices when `1 ≤ m`. -/
theorem partialSymmetrize_perm_tail (hm : 1 ≤ m) (A : (Fin m → ι) → R)
    (τ : Equiv.Perm (Fin (m - 1))) (α : Fin m → ι) :
    partialSymmetrize A
        (Fin.cons (α (Fin.cast (Nat.sub_add_cancel hm) 0))
            (fun k ↦ α (Fin.cast (Nat.sub_add_cancel hm) (τ k).succ)) ∘
          Fin.cast (Nat.sub_add_cancel hm).symm) =
      partialSymmetrize A α := by
  rw [partialSymmetrize_apply hm, partialSymmetrize_apply hm]
  congr 1
  change ∑ σ : Equiv.Perm (Fin (m - 1)), A (permuteTail hm σ (permuteTail hm τ α)) =
    ∑ σ : Equiv.Perm (Fin (m - 1)), A (permuteTail hm σ α)
  simp_rw [permuteTail_comp hm]
  exact Equiv.sum_comp (Equiv.mulLeft τ) fun σ ↦ A (permuteTail hm σ α)

end PartialSymmetrizeBasic

section PartialSymmetrizeCharZero

variable {m : ℕ} {ι R : Type*} [Field R] [CharZero R]

/-- Idempotence of partial symmetrization: `partialSymmetrize (partialSymmetrize A) =
partialSymmetrize A`. -/
theorem partialSymmetrize_idempotent (A : (Fin m → ι) → R) :
    partialSymmetrize (partialSymmetrize A) = partialSymmetrize A := by
  by_cases hm : 1 ≤ m
  · funext α
    rw [partialSymmetrize_apply hm]
    have hconst : ∀ σ : Equiv.Perm (Fin (m - 1)),
        partialSymmetrize A
            (Fin.cons (α (Fin.cast (Nat.sub_add_cancel hm) 0))
                (fun k ↦ α (Fin.cast (Nat.sub_add_cancel hm) (σ k).succ)) ∘
              Fin.cast (Nat.sub_add_cancel hm).symm) =
          partialSymmetrize A α := fun σ ↦ partialSymmetrize_perm_tail hm A σ α
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))),
      one_mul]
  · have hm0 : m = 0 := by omega
    subst hm0; simp

/-- A fully permutation-invariant tensor is fixed by `partialSymmetrize`. -/
theorem partialSymmetrize_of_perm_invariant {A : (Fin m → ι) → R}
    (hSym : ∀ (σ : Equiv.Perm (Fin m)) (α : Fin m → ι), A (α ∘ σ) = A α) :
    partialSymmetrize A = A := by
  by_cases hm : 1 ≤ m
  · funext α
    rw [partialSymmetrize_apply hm]
    have hterm : ∀ σ : Equiv.Perm (Fin (m - 1)),
        A (Fin.cons (α (Fin.cast (Nat.sub_add_cancel hm) 0))
            (fun k ↦ α (Fin.cast (Nat.sub_add_cancel hm) (σ k).succ)) ∘
          Fin.cast (Nat.sub_add_cancel hm).symm) = A α := fun σ ↦ by
      change A (permuteTail hm σ α) = A α
      rw [permuteTail_eq_comp_perm hm σ α]
      exact hSym (tailPermOfFinPerm hm σ) α
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))),
      one_mul]
  · have hm0 : m = 0 := by omega
    subst hm0; simp

/-- Contraction invariance: `tensorMulVec (partialSymmetrize A) x = tensorMulVec A x`. -/
theorem tensorMulVec_partialSymmetrize [Fintype ι] (A : (Fin m → ι) → R) (x : ι → R) :
    tensorMulVec (partialSymmetrize A) x = tensorMulVec A x := by
  by_cases hm : 1 ≤ m
  · ext i
    rw [tensorMulVec_apply hm, tensorMulVec_apply hm]
    simp_rw [partialSymmetrize_apply hm, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hperm : ∀ σ : Equiv.Perm (Fin (m - 1)),
        ∑ β : Fin (m - 1) → ι,
            ((Nat.factorial (m - 1) : R))⁻¹ *
              (A (permuteTail hm σ (Fin.cons i β ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) *
                ∏ j : Fin (m - 1), x (β j)) =
          ((Nat.factorial (m - 1) : R))⁻¹ *
            ∑ β : Fin (m - 1) → ι,
              A (Fin.cons i β ∘ Fin.cast (Nat.sub_add_cancel hm).symm) *
                ∏ j : Fin (m - 1), x (β j) := fun σ ↦ by
      rw [← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp (precompPerm (β := ι) σ.symm)]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      change A (permuteTail hm σ
            (Fin.cons i (β ∘ σ.symm) ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) *
          (∏ j : Fin (m - 1), x ((β ∘ σ.symm) j)) =
        A (Fin.cons i β ∘ Fin.cast (Nat.sub_add_cancel hm).symm) * ∏ j : Fin (m - 1), x (β j)
      rw [permuteTail_cons_cast hm σ i (β ∘ σ.symm),
        show (β ∘ σ.symm) ∘ σ = β from funext fun k ↦ by simp]
      simp only [Function.comp_apply]
      rw [Equiv.prod_comp σ.symm (fun k ↦ x (β k))]
    change ∑ σ : Equiv.Perm (Fin (m - 1)),
        ∑ β : Fin (m - 1) → ι,
          ((Nat.factorial (m - 1) : R))⁻¹ *
            (A (permuteTail hm σ (Fin.cons i β ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) *
              ∏ j : Fin (m - 1), x (β j)) =
      ∑ β : Fin (m - 1) → ι,
        A (Fin.cons i β ∘ Fin.cast (Nat.sub_add_cancel hm).symm) * ∏ j : Fin (m - 1), x (β j)
    simp_rw [hperm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))),
      one_mul]
  · have hm0 : m = 0 := by omega
    subst hm0; simp

/-- Homogeneous tensor form invariance: `tensorForm (partialSymmetrize A) x = tensorForm A x`. -/
theorem tensorForm_partialSymmetrize [Fintype ι] (A : (Fin m → ι) → R) (x : ι → R) :
    tensorForm (partialSymmetrize A) x = tensorForm A x := by
  rw [tensorForm_def, tensorMulVec_partialSymmetrize, tensorForm_def]

/-- Multiplying `tensorMulMat (partialSymmetrize A) x` by `x` recovers `tensorMulVec A x` for
`2 ≤ m`. -/
theorem tensorMulMat_partialSymmetrize_mulVec [Fintype ι] (hm : 2 ≤ m)
    (A : (Fin m → ι) → R) (x : ι → R) :
    tensorMulMat (partialSymmetrize A) x *ᵥ x = tensorMulVec A x := by
  rw [tensorMulMat_mulVec_eq_tensorMulVec hm, tensorMulVec_partialSymmetrize]

/-- When `A` is symmetric (invariant under all index permutations), `tensorMulMat
(partialSymmetrize A) x` is a symmetric matrix. -/
theorem isSymm_tensorMulMat_partialSymmetrize [Fintype ι] (A : (Fin m → ι) → R)
    (hSym : ∀ (σ : Equiv.Perm (Fin m)) (α : Fin m → ι), A (α ∘ σ) = A α) (x : ι → R) :
    (tensorMulMat (partialSymmetrize A) x).IsSymm := by
  rw [partialSymmetrize_of_perm_invariant hSym]
  by_cases hm : 2 ≤ m
  · ext i j
    rw [Matrix.transpose_apply, tensorMulMat_apply hm, tensorMulMat_apply hm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    let idx0 : Fin m := ⟨0, by omega⟩
    let idx1 : Fin m := ⟨1, by omega⟩
    have hcomp : (Fin.cons i (Fin.cons j α) ∘ Fin.cast (by omega : m = m - 2 + 1 + 1)) =
        (Fin.cons j (Fin.cons i α) ∘ Fin.cast (by omega : m = m - 2 + 1 + 1)) ∘
          Equiv.swap idx0 idx1 := by
      ext k
      simp only [Function.comp_apply]
      rcases eq_or_ne k idx0 with rfl | hk0
      · have h0 : Fin.cast (by omega : m = m - 2 + 1 + 1) idx0 = 0 := Fin.ext rfl
        have h1 : Fin.cast (by omega : m = m - 2 + 1 + 1) idx1 = (0 : Fin (m - 2 + 1)).succ :=
          Fin.ext rfl
        simp [Equiv.swap_apply_left, h0, h1]
      · rcases eq_or_ne k idx1 with rfl | hk1
        · have h0 : Fin.cast (by omega : m = m - 2 + 1 + 1) idx0 = 0 := Fin.ext rfl
          have h1 : Fin.cast (by omega : m = m - 2 + 1 + 1) idx1 = (0 : Fin (m - 2 + 1)).succ :=
            Fin.ext rfl
          rw [Equiv.swap_apply_right, h0, h1, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero]
        · rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1]
          have hk2 : 2 ≤ (k : ℕ) := by
            have hne0 : (k : ℕ) ≠ 0 := fun h0 ↦ hk0 (Fin.ext h0)
            have hne1 : (k : ℕ) ≠ 1 := fun h1 ↦ hk1 (Fin.ext h1)
            omega
          have hcast : Fin.cast (by omega : m = m - 2 + 1 + 1) k =
              (Fin.succ (Fin.succ ⟨(k : ℕ) - 2, by omega⟩) : Fin (m - 2 + 1 + 1)) := by
            ext; simp; omega
          rw [hcast, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
    rw [hcomp]
    exact (hSym (Equiv.swap idx0 idx1)
      (Fin.cons j (Fin.cons i α) ∘ Fin.cast (by omega))).symm
  · simp [tensorMulMat_lt_two (Nat.not_le.mp hm)]

/-- When `2 ≤ m` and `A` is symmetric, `(tensorMulMat (partialSymmetrize A) x)ᵀ *ᵥ x =
tensorMulVec A x`. -/
theorem transpose_tensorMulMat_partialSymmetrize_mulVec [Fintype ι] (hm : 2 ≤ m)
    (A : (Fin m → ι) → R)
    (hSym : ∀ (σ : Equiv.Perm (Fin m)) (α : Fin m → ι), A (α ∘ σ) = A α) (x : ι → R) :
    (tensorMulMat (partialSymmetrize A) x)ᵀ *ᵥ x = tensorMulVec A x := by
  rw [(isSymm_tensorMulMat_partialSymmetrize A hSym x).eq,
    tensorMulMat_partialSymmetrize_mulVec hm A x]

end PartialSymmetrizeCharZero

/-! ### Part 3: Fréchet derivative and smoothness of `tensorMulVec` over `ℝ` -/

section TensorMulVecFDeriv

private lemma hasFDerivAt_finset_prod_eval {κ ι : Type*} [DecidableEq κ] [Finite ι]
    (s : Finset κ) (α : κ → ι) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ ∏ j ∈ s, y (α j))
      (∑ k ∈ s, (∏ j ∈ s.erase k, x (α j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) (α k)) x := by
  rcases nonempty_fintype ι with ⟨_⟩
  induction s using Finset.induction_on with
  | empty =>
    simpa using (hasFDerivAt_const (1 : ℝ) x)
  | @insert a s ha ih =>
    have hfun : (fun y : ι → ℝ ↦ ∏ j ∈ insert a s, y (α j)) =
        (fun y : ι → ℝ ↦ y (α a)) * (fun y : ι → ℝ ↦ ∏ j ∈ s, y (α j)) :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfun]
    have ha_deriv : HasFDerivAt (fun y : ι → ℝ ↦ y (α a))
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) (α a)) x := by
      simpa using hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι ↦ ℝ) (α a) x
    refine (ha_deriv.mul' (a := fun y : ι → ℝ ↦ y (α a))
      (b := fun y : ι → ℝ ↦ ∏ j ∈ s, y (α j)) ih).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, sum_apply,
      smul_eq_mul, Finset.sum_insert ha, Finset.erase_insert ha]
    rw [add_comm]
    congr 1
    · rw [MulOpposite.smul_eq_mul_unop (MulOpposite.op (∏ j ∈ s, x (α j))) (v (α a)),
        MulOpposite.unop_op, mul_comm]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ a := ne_of_mem_of_not_mem hk ha
      rw [Finset.erase_insert_of_ne hne.symm,
        Finset.prod_insert (mt Finset.mem_of_mem_erase ha)]
      ring

private lemma sum_perm_invariant_mul {m : ℕ} (hm : 1 ≤ m) {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (i : ι)
    (G : (Fin (m - 1) → ι) → ℝ)
    (hG : ∀ (σ : Equiv.Perm (Fin (m - 1))) (α : Fin (m - 1) → ι), G (α ∘ σ) = G α) :
    (∑ α : Fin (m - 1) → ι,
        A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) * G α) =
      ∑ α : Fin (m - 1) → ι,
        partialSymmetrize A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) * G α := by
  have hsym_sum : ∀ σ : Equiv.Perm (Fin (m - 1)),
      (∑ α : Fin (m - 1) → ι,
        A (permuteTail hm σ (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) * G α) =
      ∑ α : Fin (m - 1) → ι,
        A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) * G α := fun σ ↦ by
    rw [← Equiv.sum_comp (precompPerm (β := ι) σ.symm)]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    change A (permuteTail hm σ (Fin.cons i (α ∘ σ.symm) ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) *
        G (α ∘ σ.symm) =
      A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm) * G α
    rw [permuteTail_cons_cast hm σ i (α ∘ σ.symm),
      show (α ∘ σ.symm) ∘ σ = α from funext fun k ↦ by simp, hG σ.symm α]
  simp_rw [partialSymmetrize_apply hm, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hrhs : (∑ σ : Equiv.Perm (Fin (m - 1)), ∑ α : Fin (m - 1) → ι,
        ((Nat.factorial (m - 1) : ℝ))⁻¹ *
          (A (Fin.cons ((Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm)
                (Fin.cast (Nat.sub_add_cancel hm) 0))
              (fun k ↦ (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm)
                (Fin.cast (Nat.sub_add_cancel hm) (σ k).succ)) ∘
            Fin.cast (Nat.sub_add_cancel hm).symm) * G α)) =
      ∑ σ : Equiv.Perm (Fin (m - 1)), ∑ α : Fin (m - 1) → ι,
        ((Nat.factorial (m - 1) : ℝ))⁻¹ *
          (A (permuteTail hm σ (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm).symm)) * G α) :=
    rfl
  rw [hrhs]
  simp_rw [← Finset.mul_sum, hsym_sum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))),
    one_mul]

private lemma prod_erase_zero_cons_cast {m : ℕ} (hm : 2 ≤ m) {ι : Type*}
    (x : ι → ℝ) (j : ι) (β : Fin (m - 2) → ι) :
    (∏ l ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (m - 1)),
        x ((Fin.cons j β ∘ Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ m - 1)).symm) l)) =
      ∏ r : Fin (m - 2), x (β r) := by
  let e : Fin (m - 2 + 1) ≃ Fin (m - 1) :=
    finCongr (Nat.sub_add_cancel (by omega : 1 ≤ m - 1))
  have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin (m - 1)) =
      Finset.univ.map ⟨fun r : Fin (m - 2) ↦ e r.succ,
        e.injective.comp (Fin.succ_injective _)⟩ := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hl
      cases hs : e.symm l using Fin.cases with
      | zero =>
        exfalso; apply hl
        have h1 := congrArg e hs
        rw [Equiv.apply_symm_apply] at h1
        rw [h1]; exact Fin.ext rfl
      | succ r =>
        exact ⟨r, by rw [← hs, Equiv.apply_symm_apply]⟩
    · rintro ⟨r, rfl⟩ h0
      have h0' : (e r.succ : ℕ) = 0 := congrArg Fin.val h0
      simp [e, finCongr] at h0'
  rw [herase, Finset.prod_map]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hcast : Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ m - 1)).symm (e r.succ) = r.succ :=
    Fin.ext rfl
  simp [Function.comp_apply, hcast]

/-- Exact Fréchet derivative of `tensorMulVec A : (ι → ℝ) → (ι → ℝ)` at `x`:
`D(tensorMulVec A)(x) = ((m : ℝ) - 1) • tensorMulMat (partialSymmetrize A) x`. -/
theorem hasFDerivAt_tensorMulVec {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (x : ι → ℝ) :
    HasFDerivAt (tensorMulVec A)
      (((m : ℝ) - 1) •
        (Matrix.toLin' (tensorMulMat (partialSymmetrize A) x)).toContinuousLinearMap) x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hzero : tensorMulVec A = fun _ : ι → ℝ ↦ (0 : ι → ℝ) :=
      funext fun y ↦ tensorMulVec_zero_order A y
    rw [hzero, tensorMulMat_lt_two (by decide : 0 < 2), map_zero, map_zero, smul_zero]
    exact hasFDerivAt_const (0 : ι → ℝ) x
  · by_cases hm2 : 2 ≤ m
    · rw [hasFDerivAt_pi']; intro i
      have hm1 : 1 ≤ m := by omega
      have hcoord : (fun y : ι → ℝ ↦ tensorMulVec A y i) =
          ∑ α : Fin (m - 1) → ι, fun y : ι → ℝ ↦
            A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm1).symm) *
              ∏ j : Fin (m - 1), y (α j) :=
        funext fun y ↦ by simp [tensorMulVec_apply hm1]
      rw [hcoord]
      have hsum := HasFDerivAt.sum fun α (_ : α ∈ Finset.univ) ↦
        (hasFDerivAt_finset_prod_eval Finset.univ α x).const_mul
          (A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm1).symm))
      convert hsum using 1
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        smul_apply, Pi.smul_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply', Matrix.mulVecLin_apply,
        sum_apply]
      let G : (Fin (m - 1) → ι) → ℝ := fun α ↦
        ∑ k : Fin (m - 1), (∏ j ∈ Finset.univ.erase k, x (α j)) * v (α k)
      have hG_inv : ∀ (σ : Equiv.Perm (Fin (m - 1))) (α : Fin (m - 1) → ι),
          G (α ∘ σ) = G α := fun σ α ↦ by
        dsimp [G]
        rw [← Equiv.sum_comp σ.symm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Equiv.apply_symm_apply]
        congr 1
        have herase : Finset.univ.erase k =
            (Finset.univ.erase (σ.symm k)).map σ.toEmbedding := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Equiv.coe_toEmbedding]
          constructor
          · intro hj
            refine ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
            intro hEq
            apply hj
            have := congrArg σ hEq
            simpa using this
          · rintro ⟨r, hr, rfl⟩ h0
            apply hr
            have := congrArg σ.symm h0
            simpa using this
        rw [herase, Finset.prod_map]
        rfl
      have hreplace : (∑ α : Fin (m - 1) → ι,
            A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm1).symm) * G α) =
          ∑ α : Fin (m - 1) → ι,
            partialSymmetrize A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm1).symm) * G α :=
        sum_perm_invariant_mul hm1 A i G hG_inv
      rw [hreplace]
      dsimp [G]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      let z0 : Fin (m - 1) := ⟨0, by omega⟩
      have hk_term : ∀ k : Fin (m - 1),
          (∑ α : Fin (m - 1) → ι,
              partialSymmetrize A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm1).symm) *
                ((∏ j ∈ Finset.univ.erase k, x (α j)) * v (α k))) =
            ∑ α : Fin (m - 1) → ι,
              partialSymmetrize A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm1).symm) *
                ((∏ j ∈ Finset.univ.erase z0, x (α j)) * v (α z0)) := fun k ↦ by
        let τ : Equiv.Perm (Fin (m - 1)) := Equiv.swap z0 k
        have hswap_prod : ∀ α : Fin (m - 1) → ι,
            (∏ j ∈ Finset.univ.erase k, x ((α ∘ τ) j)) * v ((α ∘ τ) k) =
              (∏ j ∈ Finset.univ.erase z0, x (α j)) * v (α z0) := fun α ↦ by
          simp only [Function.comp_apply, τ, Equiv.swap_apply_right]
          congr 1
          have herase : Finset.univ.erase z0 =
              (Finset.univ.erase k).map τ.toEmbedding := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
              Equiv.coe_toEmbedding]
            constructor
            · intro hj
              refine ⟨τ j, ?_, Equiv.swap_apply_self z0 k j⟩
              intro hEq
              apply hj
              have := congrArg τ hEq
              simpa [τ] using this
            · rintro ⟨r, hr, rfl⟩ h0
              apply hr
              have := congrArg τ h0
              simpa [τ] using this
          rw [herase, Finset.prod_map]
          rfl
        rw [← Equiv.sum_comp (precompPerm (β := ι) τ.symm)]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hτsym : τ.symm = τ := Equiv.symm_swap z0 k
        change partialSymmetrize A
              (Fin.cons i (α ∘ τ.symm) ∘ Fin.cast (Nat.sub_add_cancel hm1).symm) *
            ((∏ j ∈ Finset.univ.erase k, x ((α ∘ τ.symm) j)) * v ((α ∘ τ.symm) k)) =
          partialSymmetrize A (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm1).symm) *
            ((∏ j ∈ Finset.univ.erase z0, x (α j)) * v (α z0))
        rw [hτsym, ← permuteTail_cons_cast hm1 τ i α, hswap_prod α]
        congr 1
        exact partialSymmetrize_perm_tail hm1 A τ
          (Fin.cons i α ∘ Fin.cast (Nat.sub_add_cancel hm1).symm)
      simp_rw [hk_term]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hm1, Nat.cast_one]
      congr 1
      rw [← Equiv.sum_comp (equivConsSub (by omega : 1 ≤ m - 1))]
      simp only [mulVec, dotProduct, tensorMulMat_apply hm2, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      have h0 : equivConsSub (by omega : 1 ≤ m - 1) (j, β) z0 = j := by
        dsimp [equivConsSub]
        have h0' : Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ m - 1)).symm z0 =
            (0 : Fin (m - 2 + 1)) := Fin.ext rfl
        simp [h0']
      have herase_prod : (∏ l ∈ Finset.univ.erase z0,
          x (equivConsSub (by omega : 1 ≤ m - 1) (j, β) l)) = ∏ r : Fin (m - 2), x (β r) :=
        prod_erase_zero_cons_cast hm2 x j β
      have hidx : (Fin.cons i (equivConsSub (by omega : 1 ≤ m - 1) (j, β)) ∘
          Fin.cast (Nat.sub_add_cancel hm1).symm) =
          (Fin.cons i (Fin.cons j β) ∘ Fin.cast (by omega)) :=
        (cons_cons_cast_eq hm2 i j β).symm
      rw [hidx, herase_prod, h0]
      ring
    · have hm1 : m = 1 := by omega
      subst hm1
      have hconst : tensorMulVec A = fun _ : ι → ℝ ↦ fun i : ι ↦ A (fun _ ↦ i) := by
        funext y i
        rw [tensorMulVec_apply (le_rfl : 1 ≤ 1), Finset.sum_eq_single (fun _ : Fin 0 ↦ i)]
        · rw [Finset.prod_eq_one fun j _ ↦ Fin.elim0 j, mul_one]
          congr 1
          ext k
          fin_cases k; rfl
        · intro α _ hne
          exact absurd (funext fun k ↦ Fin.elim0 k) hne
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hconst]
      simp only [Nat.cast_one, sub_self]
      rw [zero_smul]
      exact hasFDerivAt_const _ x

/-- Formula for `fderiv ℝ (tensorMulVec A) x` as a continuous linear map on `ι → ℝ`. -/
theorem fderiv_tensorMulVec {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Fin m → ι) → ℝ) (x : ι → ℝ) :
    fderiv ℝ (tensorMulVec A) x =
      ((m : ℝ) - 1) •
        (Matrix.toLin' (tensorMulMat (partialSymmetrize A) x)).toContinuousLinearMap :=
  (hasFDerivAt_tensorMulVec A x).fderiv

/-- Directional derivative formula `fderiv ℝ (tensorMulVec A) x v = ((m : ℝ) - 1) •
(tensorMulMat (partialSymmetrize A) x *ᵥ v)`. -/
theorem fderiv_tensorMulVec_apply {m : ℕ} {ι : Type*} [Fintype ι]
    (A : (Fin m → ι) → ℝ) (x v : ι → ℝ) :
    fderiv ℝ (tensorMulVec A) x v =
      ((m : ℝ) - 1) • (tensorMulMat (partialSymmetrize A) x *ᵥ v) := by
  classical
  rw [fderiv_tensorMulVec]
  rfl

/-- Smoothness (`C^∞`) of the tensor-vector contraction `x ↦ tensorMulVec A x` over `ℝ`. -/
theorem contDiff_tensorMulVec {m : ℕ} {ι : Type*} [Fintype ι] (A : (Fin m → ι) → ℝ) :
    ContDiff ℝ ∞ (tensorMulVec A) := by
  rw [contDiff_pi]; intro i
  by_cases hm : 1 ≤ m
  · simp_rw [tensorMulVec_apply hm]
    refine ContDiff.sum fun α _ ↦ ?_
    exact (contDiff_finset_prod Finset.univ (fun j (x : ι → ℝ) ↦ x (α j))
      fun j _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) (α j)).contDiff
        (𝕜 := ℝ) (n := ∞)).const_smul (R := ℝ) _
  · have hm0 : m = 0 := by omega
    subst hm0
    simp only [tensorMulVec_zero_order, Pi.zero_apply]
    exact contDiff_const

end TensorMulVecFDeriv

end Complementarity
