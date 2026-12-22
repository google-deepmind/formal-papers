module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Outer-Product, Frobenius `mulVec`, and Unitary Product Perturbation Bounds

This module develops `[RCLike 𝕜]`-general and index-polymorphic matrix norm identities and
perturbation inequalities under `Matrix.Norms.Frobenius` and `Matrix.Norms.L2Operator`:

1. **Rank-one outer products and Frobenius `mulVec` bounds**:
   `Matrix.frobenius_norm_vecMulVec` and `Matrix.frobenius_norm_mulVec_le`.
2. **Unitary matrix product perturbation bounds in `Matrix.Norms.L2Operator`**:
   `Matrix.l2_opNorm_list_prod_add_sub_prod_le`, `Matrix.l2_opNorm_prod_add_sub_prod_le`, and
   `Matrix.l2_opNorm_reverse_prod_add_sub_prod_le`
   (Higham, *Accuracy and Stability of Numerical Algorithms*, Section 3.5 and Section 19.3).
3. **Nontrivial `Fin 2` sharpness and separation witnesses**:
   `Matrix.l2_opNorm_prod_add_sub_prod_sharp_fin_two` and
   `Matrix.frobenius_norm_mulVec_vecMulVec_witness_fin_two`.

## Main declarations

- `Matrix.frobenius_norm_vecMulVec`, `Matrix.frobenius_norm_mulVec_le`.
- `Matrix.l2_opNorm_list_prod_add_sub_prod_le`, `Matrix.l2_opNorm_prod_add_sub_prod_le`,
  `Matrix.l2_opNorm_reverse_prod_add_sub_prod_le`.
- `Matrix.l2_opNorm_prod_add_sub_prod_sharp_fin_two`,
  `Matrix.frobenius_norm_mulVec_vecMulVec_witness_fin_two`.

## References

* Peter Benner, Martin Köhler, Xiaobo Liu, Eda Oktay, *Reduced and Mixed-Precision Block
  Householder QR Factorization*, arXiv:2610.38537 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Outer-product and matrix-vector Frobenius inequalities -/

section FrobeniusVectorBounds

open scoped Matrix.Norms.Frobenius

/-- Exact Frobenius norm of a rank-at-most-one outer product `Matrix.vecMulVec u v` over
`[RCLike 𝕜]`: `‖Matrix.vecMulVec u v‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖`. -/
theorem frobenius_norm_vecMulVec {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (u : m → 𝕜) (v : n → 𝕜) :
    ‖Matrix.vecMulVec u v‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sq_eq_sum_norm_sq, mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [vecMulVec_apply, norm_mul, mul_pow]
  exact (Finset.sum_mul_sum _ _ _ _).symm

/-- Matrix-vector Euclidean bound in terms of the Frobenius norm over `[RCLike 𝕜]`:
`‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ ‖A‖ * ‖x‖`. -/
theorem frobenius_norm_mulVec_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ≤ ‖A‖ * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, frobenius_norm_sq_eq_sum_norm_sq,
    EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : ‖(A *ᵥ x.ofLp) i‖ ^ 2 ≤ (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Matrix.mulVec, dotProduct]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
  exact hrow.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖))

end FrobeniusVectorBounds

/-! ### 2. Unitary matrix product perturbation bounds in `Matrix.Norms.L2Operator` -/

section UnitaryProductPerturbation

open scoped Matrix.Norms.L2Operator

/-- **Perturbation bound for a list product of unitary matrices**: for a finite list `l` of pairs
`(P, ΔP)` with `P ∈ unitaryGroup n 𝕜` and `‖ΔP‖ ≤ ε` (`0 ≤ ε`) in `Matrix.Norms.L2Operator`,
`‖(l.map fun p ↦ p.1 + p.2).prod - (l.map Prod.fst).prod‖ ≤ (1 + ε) ^ l.length - 1`. -/
theorem l2_opNorm_list_prod_add_sub_prod_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ l : List (Matrix n n 𝕜 × Matrix n n 𝕜),
      (∀ p ∈ l, p.1 ∈ unitaryGroup n 𝕜) → (∀ p ∈ l, ‖p.2‖ ≤ ε) →
      ‖(l.map fun p ↦ p.1 + p.2).prod - (l.map Prod.fst).prod‖ ≤ (1 + ε) ^ l.length - 1
  | [], _, _ => by simp
  | p :: t, hU, hΔ => by
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hU0 : p.1 ∈ unitaryGroup n 𝕜 := hU p (by simp)
      have hΔ0 : ‖p.2‖ ≤ ε := hΔ p (by simp)
      have ih := l2_opNorm_list_prod_add_sub_prod_le hε t
        (fun q hq ↦ hU q (by simp [hq])) (fun q hq ↦ hΔ q (by simp [hq]))
      have hQ_mem : (t.map Prod.fst).prod ∈ unitaryGroup n 𝕜 := by
        refine list_prod_mem_unitaryGroup fun M hM ↦ ?_
        rcases List.mem_map.mp hM with ⟨q, hqt, rfl⟩
        exact mem_unitaryGroup_iff'.mp (hU q (by simp [hqt]))
      have hQ_norm : ‖(t.map Prod.fst).prod‖ ≤ 1 := l2_opNorm_unitary_le_one ⟨_, hQ_mem⟩
      have hP0_add : ‖p.1 + p.2‖ ≤ 1 + ε :=
        (norm_add_le p.1 p.2).trans (add_le_add (l2_opNorm_unitary_le_one ⟨_, hU0⟩) hΔ0)
      have htel : (p.1 + p.2) * (t.map fun q ↦ q.1 + q.2).prod - p.1 * (t.map Prod.fst).prod =
          (p.1 + p.2) * ((t.map fun q ↦ q.1 + q.2).prod - (t.map Prod.fst).prod) +
            p.2 * (t.map Prod.fst).prod := by noncomm_ring
      calc ‖(p.1 + p.2) * (t.map fun q ↦ q.1 + q.2).prod - p.1 * (t.map Prod.fst).prod‖
          = ‖(p.1 + p.2) * ((t.map fun q ↦ q.1 + q.2).prod - (t.map Prod.fst).prod) +
              p.2 * (t.map Prod.fst).prod‖ := by rw [htel]
        _ ≤ ‖(p.1 + p.2) * ((t.map fun q ↦ q.1 + q.2).prod - (t.map Prod.fst).prod)‖ +
              ‖p.2 * (t.map Prod.fst).prod‖ := norm_add_le _ _
        _ ≤ ‖p.1 + p.2‖ * ‖(t.map fun q ↦ q.1 + q.2).prod - (t.map Prod.fst).prod‖ +
              ‖p.2‖ * ‖(t.map Prod.fst).prod‖ :=
            add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
        _ ≤ (1 + ε) * ((1 + ε) ^ t.length - 1) + ε * 1 :=
            add_le_add (mul_le_mul hP0_add ih (norm_nonneg _) (by positivity))
              (mul_le_mul hΔ0 hQ_norm (norm_nonneg _) hε)
        _ = (1 + ε) ^ (t.length + 1) - 1 := by rw [pow_succ]; ring

/-- **Perturbation bound for an indexed product of unitary matrices**: if
`P k ∈ unitaryGroup n 𝕜` and `‖ΔP k‖ ≤ ε` for all `k : Fin r` (`0 ≤ ε`), then
`‖(List.ofFn fun k ↦ P k + ΔP k).prod - (List.ofFn P).prod‖ ≤ (1 + ε) ^ r - 1`. -/
theorem l2_opNorm_prod_add_sub_prod_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {r : ℕ} (P ΔP : Fin r → Matrix n n 𝕜) {ε : ℝ}
    (hP : ∀ k, P k ∈ unitaryGroup n 𝕜) (hε : 0 ≤ ε) (hΔP : ∀ k, ‖ΔP k‖ ≤ ε) :
    ‖(List.ofFn fun k ↦ P k + ΔP k).prod - (List.ofFn P).prod‖ ≤ (1 + ε) ^ r - 1 := by
  let l : List (Matrix n n 𝕜 × Matrix n n 𝕜) := List.ofFn fun k ↦ (P k, ΔP k)
  have h1 : (List.ofFn fun k ↦ P k + ΔP k) = l.map fun p ↦ p.1 + p.2 := by
    dsimp only [l]; rw [List.map_ofFn]; rfl
  have h2 : List.ofFn P = l.map Prod.fst := by
    dsimp only [l]; rw [List.map_ofFn]; rfl
  have hlen : r = l.length := by simp [l]
  rw [h1, h2, hlen]
  refine l2_opNorm_list_prod_add_sub_prod_le hε l (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
    exact hP k
  · rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
    exact hΔP k

/-- **Perturbation bound for a reversed indexed product of unitary matrices**: if
`P k ∈ unitaryGroup n 𝕜` and `‖ΔP k‖ ≤ ε` for all `k : Fin r` (`0 ≤ ε`), then
`‖(List.ofFn fun k ↦ P k + ΔP k).reverse.prod - (List.ofFn P).reverse.prod‖ ≤ (1 + ε) ^ r - 1`. -/
theorem l2_opNorm_reverse_prod_add_sub_prod_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {r : ℕ} (P ΔP : Fin r → Matrix n n 𝕜) {ε : ℝ}
    (hP : ∀ k, P k ∈ unitaryGroup n 𝕜) (hε : 0 ≤ ε) (hΔP : ∀ k, ‖ΔP k‖ ≤ ε) :
    ‖(List.ofFn fun k ↦ P k + ΔP k).reverse.prod - (List.ofFn P).reverse.prod‖ ≤
      (1 + ε) ^ r - 1 := by
  let l : List (Matrix n n 𝕜 × Matrix n n 𝕜) := (List.ofFn fun k ↦ (P k, ΔP k)).reverse
  have h1 : (List.ofFn fun k ↦ P k + ΔP k).reverse = l.map fun p ↦ p.1 + p.2 := by
    dsimp only [l]; rw [List.map_reverse, List.map_ofFn]; rfl
  have h2 : (List.ofFn P).reverse = l.map Prod.fst := by
    dsimp only [l]; rw [List.map_reverse, List.map_ofFn]; rfl
  have hlen : r = l.length := by simp [l]
  rw [h1, h2, hlen]
  refine l2_opNorm_list_prod_add_sub_prod_le hε l (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · rw [List.mem_reverse] at hp
    rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
    exact hP k
  · rw [List.mem_reverse] at hp
    rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
    exact hΔP k

end UnitaryProductPerturbation

/-! ### 3. Nontrivial `Fin 2` sharpness and separation witnesses -/

section Witnesses

/-- **Sharpness witness on `Fin 2` over `[RCLike 𝕜]`**: for any `ε ≥ 0`, choosing
`P k = 1` and `ΔP k = (ε : 𝕜) • 1` attains equality `(1 + ε) ^ 2 - 1` in
`Matrix.l2_opNorm_prod_add_sub_prod_le`. -/
theorem l2_opNorm_prod_add_sub_prod_sharp_fin_two {𝕜 : Type*} [RCLike 𝕜] {ε : ℝ} (hε : 0 ≤ ε) :
    let P : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜 := fun _ ↦ 1
    let ΔP : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜 := fun _ ↦ (ε : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)
    (∀ k, P k ∈ unitaryGroup (Fin 2) 𝕜) ∧
      (∀ k, @Norm.norm (Matrix (Fin 2) (Fin 2) 𝕜) instL2OpNormedAddCommGroup.toNorm (ΔP k) = ε) ∧
      @Norm.norm (Matrix (Fin 2) (Fin 2) 𝕜) instL2OpNormedAddCommGroup.toNorm
          ((List.ofFn fun k ↦ P k + ΔP k).prod - (List.ofFn P).prod) =
        (1 + ε) ^ 2 - 1 := by
  open scoped Matrix.Norms.L2Operator in
  intro P ΔP
  have hΔ_norm (k : Fin 2) : ‖ΔP k‖ = ε := by
    dsimp only [ΔP]
    rw [l2_opNorm_smul_one (ε : 𝕜), RCLike.norm_ofReal, abs_of_nonneg hε]
  refine ⟨fun _ ↦ (unitaryGroup (Fin 2) 𝕜).one_mem, hΔ_norm, ?_⟩
  have hprod_eq : (List.ofFn fun k ↦ P k + ΔP k).prod - (List.ofFn P).prod =
      (((1 + ε) ^ 2 - 1 : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, P, ΔP,
      Matrix.mul_one]
    have hfactor : (1 : Matrix (Fin 2) (Fin 2) 𝕜) + (ε : 𝕜) • 1 =
        (1 + (ε : 𝕜)) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
      rw [add_smul, one_smul]
    rw [hfactor, smul_mul_smul_comm, Matrix.mul_one]
    conv_lhs => rhs; rw [← one_smul 𝕜 (1 : Matrix (Fin 2) (Fin 2) 𝕜)]
    rw [← sub_smul]
    congr 1
    push_cast
    ring
  rw [hprod_eq, l2_opNorm_smul_one, RCLike.norm_ofReal, abs_of_nonneg]
  nlinarith

/-- **Complex outer-product and `mulVec` separation witness on `Fin 2`**: for
`u = ![1, Complex.I]`, `v = ![1, 1]`, and `x = WithLp.toLp 2 ![1, -1]`, the rank-one outer product
`A = Matrix.vecMulVec u v` satisfies `‖A‖_F = 2` and strictly separates
`0 = ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ < ‖A‖_F * ‖x‖ = 2 * √2`. -/
theorem frobenius_norm_mulVec_vecMulVec_witness_fin_two :
    let u : Fin 2 → ℂ := ![1, Complex.I]
    let v : Fin 2 → ℂ := ![1, 1]
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec u v
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    @Norm.norm (Matrix (Fin 2) (Fin 2) ℂ) frobeniusSeminormedAddCommGroup.toNorm A = 2 ∧
      ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ = 0 ∧
      ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ <
        @Norm.norm (Matrix (Fin 2) (Fin 2) ℂ) frobeniusSeminormedAddCommGroup.toNorm A * ‖x‖ := by
  open scoped Matrix.Norms.Frobenius in
  intro u v A x
  have hu : ‖WithLp.toLp 2 u‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num)]
    simp only [Fin.sum_univ_two, u, Matrix.cons_val_zero, Matrix.cons_val_one, norm_one,
      Complex.norm_I]
    norm_num
  have hv : ‖WithLp.toLp 2 v‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num)]
    simp only [Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_one]
    norm_num
  have hx : ‖x‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt (by norm_num)]
    simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one, norm_one, norm_neg]
    norm_num
  have hA : ‖A‖ = 2 := by
    calc ‖A‖ = ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := frobenius_norm_vecMulVec u v
      _ = Real.sqrt 2 * Real.sqrt 2 := by rw [hu, hv]
      _ = 2 := Real.mul_self_sqrt (by norm_num)
  have hAx0 : A *ᵥ x.ofLp = 0 := by
    ext i
    rw [show A = Matrix.vecMulVec u v from rfl, vecMulVec_mulVec]
    have hvx : v ⬝ᵥ x.ofLp = 0 := by
      simp [v, x, dotProduct, Fin.sum_univ_two]
    rw [hvx, MulOpposite.op_zero, zero_smul, Pi.zero_apply]
  have hAx_norm : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ = 0 := by
    rw [hAx0]
    exact norm_zero
  refine ⟨hA, hAx_norm, ?_⟩
  rw [hAx_norm, hA, hx]
  positivity

end Witnesses

end Matrix
