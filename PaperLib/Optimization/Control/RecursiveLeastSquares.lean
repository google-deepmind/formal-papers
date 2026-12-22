module

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.Order.Filter.Extr

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Recursive Least Squares and Exact Quadratic Minimization

This module formalizes weighted recursive least squares (RLS) over $\mathbb{R}$ on canonical
`Matrix` carriers for arbitrary finite index types $n$ and $m$ (including empty index types,
requiring no `[Nonempty]` assumptions), building on the positive-definite Sherman–Morrison–Woodbury
theory in `PaperLib.LinearAlgebra.Matrix.Woodbury`.

## Main declarations

* **Block-diagonal helpers**: `Matrix.PosDef.fromBlocks_diag` and `Matrix.fromBlocks_diag_inv`.
* **Core RLS functionals and sequences**:
  * `Matrix.rlsCost` (with `Matrix.rlsCost_def`, `Matrix.rlsCost_zero`, `Matrix.rlsCost_succ`).
  * `Matrix.rlsCovSeq` (with `Matrix.rlsCovSeq_def`, `Matrix.rlsCovSeq_zero`,
    `Matrix.rlsCovSeq_succ`).
  * `Matrix.rlsThetaSeq` (with `Matrix.rlsThetaSeq_def`, `Matrix.rlsThetaSeq_zero`,
    `Matrix.rlsThetaSeq_succ`).
* **Covariance positivity, information-matrix identity, and Kalman gain**:
  `Matrix.rlsCovSeq_posDef_and_inv`, `Matrix.rlsCovSeq_posDef`, `Matrix.rlsCovSeq_inv_eq`,
  `Matrix.rlsCovSeq_capacitance_posDef`, `Matrix.rlsCovSeq_succ_mul_transpose_mul`.
* **Completion of squares and exact global minimization**:
  `Matrix.rlsCost_eq_quad_add_min`, `Matrix.rlsCost_rlsThetaSeq_le`, `Matrix.rlsCost_eq_min_iff`,
  `Matrix.isMinOn_rlsCost_iff`, `Matrix.existsUnique_isMinOn_rlsCost`.
* **Sharpness counterexample**: `Matrix.exists_rlsCost_unbounded_below_of_indefinite_prior`.

## References

* Parham Oveissi, Mohammad Mirtaba, Ankit Goel, *Learning-based Attitude Estimation with Noisy
  Measurements and Unknown Gyro Bias*, arXiv:2401.13092 (2024) (source licensed under CC BY
  4.0).
-/

namespace Matrix

/-! ### 1. Block-diagonal positive-definiteness and inverse helpers -/

section BlockDiag

/-- The $2 \times 2$ block-diagonal matrix `Matrix.fromBlocks A 0 0 B` is positive definite
whenever `A` and `B` are positive definite over $\mathbb{R}$. -/
public theorem PosDef.fromBlocks_diag {m₁ m₂ : Type*} [Finite m₁] [Finite m₂]
    {A : Matrix m₁ m₁ ℝ} {B : Matrix m₂ m₂ ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  classical
  have _ : Fintype m₁ := Fintype.ofFinite m₁
  have _ : Fintype m₂ := Fintype.ofFinite m₂
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, hA.1.eq, hB.1.eq]
    rfl
  · have hquad : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ x) =
        (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
      rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
      simp [Matrix.zero_mulVec]
    rw [hquad]
    have h1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
      simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    by_cases hL : x ∘ Sum.inl = 0
    · have hR : x ∘ Sum.inr ≠ 0 := by
        intro hR
        apply hx
        ext (i | j)
        · exact congrFun hL i
        · exact congrFun hR j
      have hpos : 0 < (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
        simpa only [star_trivial] using hB.dotProduct_mulVec_pos hR
      linarith
    · have hpos : 0 < (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hL
      linarith

/-- The inverse of a block-diagonal matrix `Matrix.fromBlocks A 0 0 B` over a commutative ring
equals `Matrix.fromBlocks A⁻¹ 0 0 B⁻¹` whenever `A` and `B` are invertible. -/
public theorem fromBlocks_diag_inv {m₁ m₂ R : Type*} [CommRing R] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] {A : Matrix m₁ m₁ R} {B : Matrix m₂ m₂ R}
    (hA : IsUnit A) (hB : IsUnit B) :
    (Matrix.fromBlocks A 0 0 B)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ := by
  simpa [Matrix.mul_zero, Matrix.zero_mul, neg_zero] using
    inv_fromBlocks_zero₂₁_of_isUnit_iff A (0 : Matrix m₁ m₂ R) B (iff_of_true hA hB)

end BlockDiag

/-! ### 2. Core weighted RLS definitions -/

section RLSDefinitions

section CostDefs

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Weighted recursive least-squares objective functional at horizon `k`:
$$J_k(\theta) = (\theta - \theta_0)^\top P_0^{-1} (\theta - \theta_0)
  + \sum_{i = 0}^{k - 1} (H_i \theta - y_i)^\top W_i (H_i \theta - y_i).$$ -/
@[expose]
public noncomputable def rlsCost (P₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (H : ℕ → Matrix m n ℝ)
    (W : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) (k : ℕ) (θ : n → ℝ) : ℝ :=
  (θ - θ₀) ⬝ᵥ (P₀⁻¹ *ᵥ (θ - θ₀)) +
    ∑ i ∈ Finset.range k, (H i *ᵥ θ - y i) ⬝ᵥ (W i *ᵥ (H i *ᵥ θ - y i))

/-- Definitional formula for `Matrix.rlsCost`. -/
public theorem rlsCost_def (P₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (H : ℕ → Matrix m n ℝ)
    (W : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) (k : ℕ) (θ : n → ℝ) :
    rlsCost P₀ θ₀ H W y k θ =
      (θ - θ₀) ⬝ᵥ (P₀⁻¹ *ᵥ (θ - θ₀)) +
        ∑ i ∈ Finset.range k, (H i *ᵥ θ - y i) ⬝ᵥ (W i *ᵥ (H i *ᵥ θ - y i)) := rfl

/-- At horizon `0`, `Matrix.rlsCost` reduces to the prior quadratic penalty. -/
@[simp, grind =]
public theorem rlsCost_zero (P₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (H : ℕ → Matrix m n ℝ)
    (W : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) (θ : n → ℝ) :
    rlsCost P₀ θ₀ H W y 0 θ = (θ - θ₀) ⬝ᵥ (P₀⁻¹ *ᵥ (θ - θ₀)) := by
  simp [rlsCost_def]

/-- One-step horizon extension for `Matrix.rlsCost`. -/
public theorem rlsCost_succ (P₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (H : ℕ → Matrix m n ℝ)
    (W : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) (k : ℕ) (θ : n → ℝ) :
    rlsCost P₀ θ₀ H W y (k + 1) θ =
      rlsCost P₀ θ₀ H W y k θ + (H k *ᵥ θ - y k) ⬝ᵥ (W k *ᵥ (H k *ᵥ θ - y k)) := by
  rw [rlsCost_def, Finset.sum_range_succ, ← add_assoc, ← rlsCost_def]

end CostDefs

section SeqDefs

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Sequential RLS covariance update starting at `P₀`:
$$P_{k+1} = P_k - P_k H_k^\top (W_k^{-1} + H_k P_k H_k^\top)^{-1} H_k P_k.$$ -/
@[expose]
public noncomputable def rlsCovSeq (P₀ : Matrix n n ℝ) (H : ℕ → Matrix m n ℝ)
    (W : ℕ → Matrix m m ℝ) : ℕ → Matrix n n ℝ
  | 0 => P₀
  | k + 1 =>
    let P := rlsCovSeq P₀ H W k
    P - P * (H k)ᵀ * ((W k)⁻¹ + H k * P * (H k)ᵀ)⁻¹ * H k * P

/-- Structural recursion characterization of `Matrix.rlsCovSeq`. -/
public theorem rlsCovSeq_def (P₀ : Matrix n n ℝ) (H : ℕ → Matrix m n ℝ) (W : ℕ → Matrix m m ℝ) :
    rlsCovSeq P₀ H W =
      Nat.rec P₀ (fun k P ↦ P - P * (H k)ᵀ * ((W k)⁻¹ + H k * P * (H k)ᵀ)⁻¹ * H k * P) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change rlsCovSeq P₀ H W k -
        rlsCovSeq P₀ H W k * (H k)ᵀ * ((W k)⁻¹ + H k * rlsCovSeq P₀ H W k * (H k)ᵀ)⁻¹ *
          H k * rlsCovSeq P₀ H W k = _
    rw [ih]

/-- At step `0`, `Matrix.rlsCovSeq` equals the prior covariance `P₀`. -/
@[simp]
public theorem rlsCovSeq_zero (P₀ : Matrix n n ℝ) (H : ℕ → Matrix m n ℝ) (W : ℕ → Matrix m m ℝ) :
    rlsCovSeq P₀ H W 0 = P₀ := rfl

/-- One-step recursion for `Matrix.rlsCovSeq`. -/
public theorem rlsCovSeq_succ (P₀ : Matrix n n ℝ) (H : ℕ → Matrix m n ℝ) (W : ℕ → Matrix m m ℝ)
    (k : ℕ) :
    rlsCovSeq P₀ H W (k + 1) =
      let P := rlsCovSeq P₀ H W k
      P - P * (H k)ᵀ * ((W k)⁻¹ + H k * P * (H k)ᵀ)⁻¹ * H k * P := rfl

/-- Sequential RLS parameter estimate update starting at `θ₀`:
$$\theta_{k+1} = \theta_k - P_{k+1} H_k^\top W_k (H_k \theta_k - y_k).$$ -/
@[expose]
public noncomputable def rlsThetaSeq (P₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (H : ℕ → Matrix m n ℝ)
    (W : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) : ℕ → (n → ℝ)
  | 0 => θ₀
  | k + 1 =>
    let θ := rlsThetaSeq P₀ θ₀ H W y k
    let P' := rlsCovSeq P₀ H W (k + 1)
    θ - P' *ᵥ ((H k)ᵀ *ᵥ (W k *ᵥ (H k *ᵥ θ - y k)))

/-- Structural recursion characterization of `Matrix.rlsThetaSeq`. -/
public theorem rlsThetaSeq_def (P₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (H : ℕ → Matrix m n ℝ)
    (W : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) :
    rlsThetaSeq P₀ θ₀ H W y =
      Nat.rec θ₀ (fun k θ ↦
        θ - rlsCovSeq P₀ H W (k + 1) *ᵥ ((H k)ᵀ *ᵥ (W k *ᵥ (H k *ᵥ θ - y k)))) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change rlsThetaSeq P₀ θ₀ H W y k -
        rlsCovSeq P₀ H W (k + 1) *ᵥ
          ((H k)ᵀ *ᵥ (W k *ᵥ (H k *ᵥ rlsThetaSeq P₀ θ₀ H W y k - y k))) = _
    rw [ih]

/-- At step `0`, `Matrix.rlsThetaSeq` equals the prior estimate `θ₀`. -/
@[simp]
public theorem rlsThetaSeq_zero (P₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (H : ℕ → Matrix m n ℝ)
    (W : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) :
    rlsThetaSeq P₀ θ₀ H W y 0 = θ₀ := rfl

/-- One-step recursion for `Matrix.rlsThetaSeq`. -/
public theorem rlsThetaSeq_succ (P₀ : Matrix n n ℝ) (θ₀ : n → ℝ) (H : ℕ → Matrix m n ℝ)
    (W : ℕ → Matrix m m ℝ) (y : ℕ → m → ℝ) (k : ℕ) :
    rlsThetaSeq P₀ θ₀ H W y (k + 1) =
      let θ := rlsThetaSeq P₀ θ₀ H W y k
      let P' := rlsCovSeq P₀ H W (k + 1)
      θ - P' *ᵥ ((H k)ᵀ *ᵥ (W k *ᵥ (H k *ᵥ θ - y k))) := rfl

end SeqDefs

end RLSDefinitions

/-! ### 3. Main RLS theorems: positivity, Woodbury identity, and exact minimization -/

section RLSTheorems

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private lemma inv_inv_of_posDef {k : Type*} [Fintype k] [DecidableEq k]
    {A : Matrix k k ℝ} (hA : A.PosDef) : (A⁻¹)⁻¹ = A := by
  let _ : Invertible A := hA.isUnit.invertible
  simp

private lemma posDef_quad_eq_zero_iff {k : Type*} [Fintype k] {S : Matrix k k ℝ}
    (hS : S.PosDef) (v : k → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma isSymm_add_dotProduct_mulVec_add {k : Type*} [Fintype k] {A : Matrix k k ℝ}
    (hA : A.IsSymm) (x y : k → ℝ) :
    (x + y) ⬝ᵥ (A *ᵥ (x + y)) = x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) + 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hA.dotProduct_mulVec_comm (x := y) (y := x)]
  ring

/-- Combined covariance positivity and information-matrix identity: if `P₀.PosDef` and
`∀ i, (W i).PosDef`, then at every horizon `k`, `rlsCovSeq P₀ H W k` is positive definite and its
inverse equals `P₀⁻¹ + ∑ i ∈ Finset.range k, (H i)ᵀ * W i * H i`. -/
public theorem rlsCovSeq_posDef_and_inv {P₀ : Matrix n n ℝ} {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef) (k : ℕ) :
    (rlsCovSeq P₀ H W k).PosDef ∧
      (rlsCovSeq P₀ H W k)⁻¹ = P₀⁻¹ + ∑ i ∈ Finset.range k, (H i)ᵀ * W i * H i := by
  induction k with
  | zero => simp [hP₀]
  | succ k ih =>
    rcases ih with ⟨hPk, hPkinv⟩
    set P := rlsCovSeq P₀ H W k
    have hPkinv_pos : (P⁻¹).PosDef := hPk.inv
    have hPP : (P⁻¹)⁻¹ = P := inv_inv_of_posDef hPk
    have hsum_pos : (P⁻¹ + (H k)ᵀ * W k * H k).PosDef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hPkinv_pos.woodbury_posDef (hW k) (H k)
    have hWwood : (P⁻¹ + (H k)ᵀ * W k * H k)⁻¹ = rlsCovSeq P₀ H W (k + 1) := by
      have hw := hPkinv_pos.woodbury_inv_eq_sub (hW k) (H k)
      rw [rlsCovSeq_succ]
      simpa only [conjTranspose_eq_transpose_of_trivial, hPP] using hw
    refine ⟨?_, ?_⟩
    · rw [← hWwood]
      exact hsum_pos.inv
    · rw [← hWwood, inv_inv_of_posDef hsum_pos, hPkinv, Finset.sum_range_succ, add_assoc]

omit [DecidableEq n] in
/-- Every RLS covariance iterate `rlsCovSeq P₀ H W k` is positive definite when `P₀.PosDef` and
`∀ i, (W i).PosDef`. -/
public theorem rlsCovSeq_posDef {P₀ : Matrix n n ℝ} {H : ℕ → Matrix m n ℝ} {W : ℕ → Matrix m m ℝ}
    (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef) (k : ℕ) :
    (rlsCovSeq P₀ H W k).PosDef := by
  classical
  exact (rlsCovSeq_posDef_and_inv hP₀ hW k).1

/-- Information-matrix identity for `rlsCovSeq`:
`(rlsCovSeq P₀ H W k)⁻¹ = P₀⁻¹ + ∑ i ∈ Finset.range k, (H i)ᵀ * W i * H i`. -/
public theorem rlsCovSeq_inv_eq {P₀ : Matrix n n ℝ} {H : ℕ → Matrix m n ℝ} {W : ℕ → Matrix m m ℝ}
    (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef) (k : ℕ) :
    (rlsCovSeq P₀ H W k)⁻¹ = P₀⁻¹ + ∑ i ∈ Finset.range k, (H i)ᵀ * W i * H i :=
  (rlsCovSeq_posDef_and_inv hP₀ hW k).2

omit [DecidableEq n] in
/-- The innovation capacitance matrix `(W k)⁻¹ + H k * rlsCovSeq P₀ H W k * (H k)ᵀ` is positive
definite (and hence invertible) at every step `k`. -/
public theorem rlsCovSeq_capacitance_posDef {P₀ : Matrix n n ℝ} {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef) (k : ℕ) :
    ((W k)⁻¹ + H k * rlsCovSeq P₀ H W k * (H k)ᵀ).PosDef := by
  classical
  have hPk := rlsCovSeq_posDef (H := H) hP₀ hW k
  have hcap := hPk.inv.woodbury_capacitance_posDef (hW k) (H k)
  simpa only [conjTranspose_eq_transpose_of_trivial, inv_inv_of_posDef hPk] using hcap

omit [DecidableEq n] in
/-- Kalman gain identity:
`P_{k+1} * (H k)ᵀ * W k = P_k * (H k)ᵀ * ((W k)⁻¹ + H k * P_k * (H k)ᵀ)⁻¹`. -/
public theorem rlsCovSeq_succ_mul_transpose_mul {P₀ : Matrix n n ℝ} {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef) (k : ℕ) :
    rlsCovSeq P₀ H W (k + 1) * (H k)ᵀ * W k =
      rlsCovSeq P₀ H W k * (H k)ᵀ * ((W k)⁻¹ + H k * rlsCovSeq P₀ H W k * (H k)ᵀ)⁻¹ := by
  classical
  have hPk := rlsCovSeq_posDef (H := H) hP₀ hW k
  have hPk1 := rlsCovSeq_posDef (H := H) hP₀ hW (k + 1)
  have hC := rlsCovSeq_capacitance_posDef (H := H) hP₀ hW k
  have hinv : (rlsCovSeq P₀ H W (k + 1))⁻¹ = (rlsCovSeq P₀ H W k)⁻¹ + (H k)ᵀ * W k * H k := by
    rw [rlsCovSeq_inv_eq hP₀ hW (k + 1), rlsCovSeq_inv_eq hP₀ hW k, Finset.sum_range_succ,
      add_assoc]
  have hP1eq : rlsCovSeq P₀ H W (k + 1) =
      ((rlsCovSeq P₀ H W k)⁻¹ + (H k)ᵀ * W k * H k)⁻¹ := by
    rw [← hinv, inv_inv_of_posDef hPk1]
  have hpush := woodbury_inv_mul_eq (A₁ := (rlsCovSeq P₀ H W k)⁻¹) (A₂ := (H k)ᵀ)
    (A₃ := W k) (A₄ := H k) hPk.inv.isUnit (hW k).isUnit
    (by simpa [inv_inv_of_posDef hPk] using hC.isUnit)
  rw [inv_inv_of_posDef hPk, ← hP1eq] at hpush
  calc rlsCovSeq P₀ H W (k + 1) * (H k)ᵀ * W k
      = rlsCovSeq P₀ H W k * (H k)ᵀ * ((W k)⁻¹ + H k * rlsCovSeq P₀ H W k * (H k)ᵀ)⁻¹ *
          ((W k)⁻¹ * W k) := by
        rw [hpush]; simp only [Matrix.mul_assoc]
    _ = rlsCovSeq P₀ H W k * (H k)ᵀ * ((W k)⁻¹ + H k * rlsCovSeq P₀ H W k * (H k)ᵀ)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hW k).isUnit),
          Matrix.mul_one]

/-- **Exact completion of squares for weighted RLS**: for every horizon `k` and parameter `θ`,
`rlsCost P₀ θ₀ H W y k θ` splits into the minimum cost at `rlsThetaSeq P₀ θ₀ H W y k` plus the
quadratic discrepancy `(θ - θ_k) ⬝ᵥ ((rlsCovSeq P₀ H W k)⁻¹ *ᵥ (θ - θ_k))`. -/
public theorem rlsCost_eq_quad_add_min {P₀ : Matrix n n ℝ} (θ₀ : n → ℝ) {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (y : ℕ → m → ℝ) (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef)
    (k : ℕ) (θ : n → ℝ) :
    rlsCost P₀ θ₀ H W y k θ =
      rlsCost P₀ θ₀ H W y k (rlsThetaSeq P₀ θ₀ H W y k) +
        (θ - rlsThetaSeq P₀ θ₀ H W y k) ⬝ᵥ
          ((rlsCovSeq P₀ H W k)⁻¹ *ᵥ (θ - rlsThetaSeq P₀ θ₀ H W y k)) := by
  induction k generalizing θ with
  | zero => simp
  | succ k ih =>
    set θk := rlsThetaSeq P₀ θ₀ H W y k
    set θk1 := rlsThetaSeq P₀ θ₀ H W y (k + 1)
    set Pk1 := rlsCovSeq P₀ H W (k + 1)
    set Λk := (rlsCovSeq P₀ H W k)⁻¹
    set Λk1 := Pk1⁻¹
    set r := H k *ᵥ θk - y k
    set g := (H k)ᵀ *ᵥ (W k *ᵥ r)
    have hPk1 : Pk1.PosDef := rlsCovSeq_posDef hP₀ hW (k + 1)
    have hΛk1_symm : Λk1.IsSymm := hPk1.inv.isHermitian.isSymm
    have hWk_symm : (W k).IsSymm := (hW k).isHermitian.isSymm
    have hΛk1_eq : Λk1 = Λk + (H k)ᵀ * W k * H k := by
      dsimp only [Λk1, Λk, Pk1]
      rw [rlsCovSeq_inv_eq hP₀ hW (k + 1), rlsCovSeq_inv_eq hP₀ hW k, Finset.sum_range_succ,
        add_assoc]
    have hΛk1_Pk1 : Λk1 * Pk1 = 1 :=
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hPk1.isUnit)
    have hΔ : θk1 - θk = -(Pk1 *ᵥ g) := by
      dsimp only [θk1, θk, g, r, Pk1]
      rw [rlsThetaSeq_succ]
      simp [sub_sub_cancel_left]
    have hΛΔ : Λk1 *ᵥ (θk1 - θk) = -g := by
      rw [hΔ, mulVec_neg, mulVec_mulVec, hΛk1_Pk1, one_mulVec]
    have hstage (v : n → ℝ) :
        (H k *ᵥ v - y k) ⬝ᵥ (W k *ᵥ (H k *ᵥ v - y k)) =
          r ⬝ᵥ (W k *ᵥ r) + 2 * ((v - θk) ⬝ᵥ g) +
            (v - θk) ⬝ᵥ (((H k)ᵀ * W k * H k) *ᵥ (v - θk)) := by
      have hres : H k *ᵥ v - y k = r + H k *ᵥ (v - θk) := by
        rw [mulVec_sub]; dsimp only [r]; abel
      have hcross : (H k *ᵥ (v - θk)) ⬝ᵥ (W k *ᵥ r) = (v - θk) ⬝ᵥ g := by
        dsimp only [g]
        rw [dotProduct_mulVec (v - θk) (H k)ᵀ (W k *ᵥ r), vecMul_transpose]
      have hquad : (H k *ᵥ (v - θk)) ⬝ᵥ (W k *ᵥ (H k *ᵥ (v - θk))) =
          (v - θk) ⬝ᵥ (((H k)ᵀ * W k * H k) *ᵥ (v - θk)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
          dotProduct_mulVec (v - θk) (H k)ᵀ, vecMul_transpose]
      rw [hres, isSymm_add_dotProduct_mulVec_add hWk_symm,
        hWk_symm.dotProduct_mulVec_comm (x := r) (y := H k *ᵥ (v - θk)), hcross, hquad]
      ring
    have hJ (v : n → ℝ) :
        rlsCost P₀ θ₀ H W y (k + 1) v =
          rlsCost P₀ θ₀ H W y (k + 1) θk + 2 * ((v - θk) ⬝ᵥ g) +
            (v - θk) ⬝ᵥ (Λk1 *ᵥ (v - θk)) := by
      rw [rlsCost_succ P₀ θ₀ H W y k v, ih v, rlsCost_succ P₀ θ₀ H W y k θk, hstage v,
        hΛk1_eq, add_mulVec, dotProduct_add]
      dsimp only [Λk]
      ring
    have hmin_at_k1 :
        rlsCost P₀ θ₀ H W y (k + 1) θk1 =
          rlsCost P₀ θ₀ H W y (k + 1) θk - (θk1 - θk) ⬝ᵥ (Λk1 *ᵥ (θk1 - θk)) := by
      have hJk1 := hJ θk1
      have hdot : (θk1 - θk) ⬝ᵥ g = -((θk1 - θk) ⬝ᵥ (Λk1 *ᵥ (θk1 - θk))) := by
        rw [← neg_neg g, ← hΛΔ, dotProduct_neg]
      rw [hdot] at hJk1
      linarith
    have hdiff : θ - θk1 = (θ - θk) + -(θk1 - θk) := by abel
    have hquad_split :
        (θ - θk1) ⬝ᵥ (Λk1 *ᵥ (θ - θk1)) =
          (θ - θk) ⬝ᵥ (Λk1 *ᵥ (θ - θk)) + 2 * ((θ - θk) ⬝ᵥ g) +
            (θk1 - θk) ⬝ᵥ (Λk1 *ᵥ (θk1 - θk)) := by
      rw [hdiff, isSymm_add_dotProduct_mulVec_add hΛk1_symm]
      have hneg : (θ - θk) ⬝ᵥ (Λk1 *ᵥ -(θk1 - θk)) = (θ - θk) ⬝ᵥ g := by
        rw [mulVec_neg, hΛΔ, neg_neg]
      rw [hneg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      ring
    change rlsCost P₀ θ₀ H W y (k + 1) θ =
      rlsCost P₀ θ₀ H W y (k + 1) θk1 + (θ - θk1) ⬝ᵥ (Λk1 *ᵥ (θ - θk1))
    rw [hJ θ, hmin_at_k1, hquad_split]
    ring

/-- **Global minimality of `Matrix.rlsThetaSeq`**: at every horizon `k`, `rlsThetaSeq P₀ θ₀ H W y k`
minimizes `rlsCost P₀ θ₀ H W y k` over all `θ : n → ℝ`. -/
theorem rlsCost_rlsThetaSeq_le {P₀ : Matrix n n ℝ} (θ₀ : n → ℝ) {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (y : ℕ → m → ℝ) (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef)
    (k : ℕ) (θ : n → ℝ) :
    rlsCost P₀ θ₀ H W y k (rlsThetaSeq P₀ θ₀ H W y k) ≤ rlsCost P₀ θ₀ H W y k θ := by
  rw [rlsCost_eq_quad_add_min θ₀ y hP₀ hW k θ]
  refine le_add_of_nonneg_right ?_
  simpa only [star_trivial] using
    (rlsCovSeq_posDef hP₀ hW k).inv.posSemidef.dotProduct_mulVec_nonneg
      (θ - rlsThetaSeq P₀ θ₀ H W y k)

/-- Equality `rlsCost P₀ θ₀ H W y k θ = rlsCost P₀ θ₀ H W y k (rlsThetaSeq P₀ θ₀ H W y k)` holds
if and only if `θ = rlsThetaSeq P₀ θ₀ H W y k`. -/
theorem rlsCost_eq_min_iff {P₀ : Matrix n n ℝ} (θ₀ : n → ℝ) {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (y : ℕ → m → ℝ) (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef)
    (k : ℕ) (θ : n → ℝ) :
    rlsCost P₀ θ₀ H W y k θ = rlsCost P₀ θ₀ H W y k (rlsThetaSeq P₀ θ₀ H W y k) ↔
      θ = rlsThetaSeq P₀ θ₀ H W y k := by
  rw [rlsCost_eq_quad_add_min θ₀ y hP₀ hW k θ, add_eq_left,
    posDef_quad_eq_zero_iff (rlsCovSeq_posDef hP₀ hW k).inv, sub_eq_zero]

/-- Characterization of global minimizers of `Matrix.rlsCost`: `θ` minimizes
`rlsCost P₀ θ₀ H W y k` on `Set.univ` if and only if `θ = rlsThetaSeq P₀ θ₀ H W y k`. -/
theorem isMinOn_rlsCost_iff {P₀ : Matrix n n ℝ} (θ₀ : n → ℝ) {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (y : ℕ → m → ℝ) (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef)
    (k : ℕ) (θ : n → ℝ) :
    IsMinOn (rlsCost P₀ θ₀ H W y k) Set.univ θ ↔ θ = rlsThetaSeq P₀ θ₀ H W y k := by
  constructor
  · intro hmin
    have hle : rlsCost P₀ θ₀ H W y k θ ≤ rlsCost P₀ θ₀ H W y k (rlsThetaSeq P₀ θ₀ H W y k) :=
      hmin (Set.mem_univ _)
    have hge : rlsCost P₀ θ₀ H W y k (rlsThetaSeq P₀ θ₀ H W y k) ≤ rlsCost P₀ θ₀ H W y k θ :=
      rlsCost_rlsThetaSeq_le θ₀ y hP₀ hW k θ
    exact (rlsCost_eq_min_iff θ₀ y hP₀ hW k θ).mp (le_antisymm hle hge)
  · rintro rfl x _
    exact rlsCost_rlsThetaSeq_le θ₀ y hP₀ hW k x

end RLSTheorems

section RLSUniqueMin

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Existence and uniqueness of the global minimizer** of `Matrix.rlsCost P₀ θ₀ H W y k` on
`Set.univ` when `P₀.PosDef` and `∀ i, (W i).PosDef`. -/
theorem existsUnique_isMinOn_rlsCost {P₀ : Matrix n n ℝ} (θ₀ : n → ℝ) {H : ℕ → Matrix m n ℝ}
    {W : ℕ → Matrix m m ℝ} (y : ℕ → m → ℝ) (hP₀ : P₀.PosDef) (hW : ∀ i, (W i).PosDef)
    (k : ℕ) :
    ∃! θ' : n → ℝ, IsMinOn (rlsCost P₀ θ₀ H W y k) Set.univ θ' := by
  classical
  exact ⟨rlsThetaSeq P₀ θ₀ H W y k, (isMinOn_rlsCost_iff θ₀ y hP₀ hW k _).mpr rfl,
    fun _ h ↦ (isMinOn_rlsCost_iff θ₀ y hP₀ hW k _).mp h⟩

end RLSUniqueMin

/-! ### 4. Concrete positive and negative sharpness witnesses -/

section Witnesses

/-- **Concrete `Fin 2` parameter / `Fin 1` observation RLS witness**: taking `P₀ = 1`, `θ₀ = 0`,
`H _ = ![![1, 1]]`, `W _ = 1`, and `y _ = ![3]` gives `rlsCovSeq P₀ H W 1 = ![![2/3, -1/3],
![-1/3, 2/3]]`, `rlsThetaSeq P₀ θ₀ H W y 1 = ![1, 1]`, and strict cost reduction `3 < 9` with
unique global optimality. -/
theorem rls_fin2_witness :
    Nontrivial (Fin 2) ∧
      let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
      let θ₀ : Fin 2 → ℝ := 0
      let H : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 1]]
      let W : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
      let y : ℕ → Fin 1 → ℝ := fun _ ↦ ![3]
      P₀.PosDef ∧
        (∀ i, (W i).PosDef) ∧
        rlsCovSeq P₀ H W 1 =
          Matrix.of ![![(2 / 3 : ℝ), -(1 / 3 : ℝ)], ![-(1 / 3 : ℝ), (2 / 3 : ℝ)]] ∧
        rlsThetaSeq P₀ θ₀ H W y 1 = ![1, 1] ∧
        rlsCost P₀ θ₀ H W y 1 (rlsThetaSeq P₀ θ₀ H W y 1) = 3 ∧
        rlsCost P₀ θ₀ H W y 1 θ₀ = 9 ∧
        rlsCost P₀ θ₀ H W y 1 (rlsThetaSeq P₀ θ₀ H W y 1) < rlsCost P₀ θ₀ H W y 1 θ₀ ∧
        IsMinOn (rlsCost P₀ θ₀ H W y 1) Set.univ ![1, 1] ∧
        (∀ θ : Fin 2 → ℝ, IsMinOn (rlsCost P₀ θ₀ H W y 1) Set.univ θ → θ = ![1, 1]) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set θ₀ : Fin 2 → ℝ := 0
  set H : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 1]]
  set W : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set y : ℕ → Fin 1 → ℝ := fun _ ↦ ![3]
  have hP₀ : P₀.PosDef := PosDef.one
  have hW : ∀ i, (W i).PosDef := fun _ ↦ PosDef.one
  have hCap : (W 0)⁻¹ + H 0 * P₀ * (H 0)ᵀ = Matrix.of ![![(3 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [W, H, P₀, inv_one, Matrix.mul_one, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two]
    norm_num
  have hCapInv : ((W 0)⁻¹ + H 0 * P₀ * (H 0)ᵀ)⁻¹ = Matrix.of ![![(1 / 3 : ℝ)]] := by
    rw [hCap]
    apply inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have hP₁ : rlsCovSeq P₀ H W 1 =
      Matrix.of ![![(2 / 3 : ℝ), -(1 / 3 : ℝ)], ![-(1 / 3 : ℝ), (2 / 3 : ℝ)]] := by
    rw [rlsCovSeq_succ, rlsCovSeq_zero]
    dsimp only
    rw [hCapInv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [P₀, H, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_apply_eq, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one] <;>
      norm_num
  have hθ₁ : rlsThetaSeq P₀ θ₀ H W y 1 = ![1, 1] := by
    rw [rlsThetaSeq_succ, rlsThetaSeq_zero]
    dsimp only
    rw [hP₁]
    ext i; fin_cases i <;>
      simp [θ₀, H, W, y, Matrix.vecHead, Matrix.vecTail, Function.swap] <;> norm_num
  have hcost₁ : rlsCost P₀ θ₀ H W y 1 (rlsThetaSeq P₀ θ₀ H W y 1) = 3 := by
    rw [hθ₁, rlsCost_succ, rlsCost_zero]
    simp [P₀, θ₀, H, W, y, Matrix.mulVec, dotProduct]
    norm_num
  have hcost₀ : rlsCost P₀ θ₀ H W y 1 θ₀ = 9 := by
    rw [rlsCost_succ, rlsCost_zero]
    simp [P₀, θ₀, H, W, y, Matrix.mulVec, dotProduct]
    norm_num
  refine ⟨hP₀, hW, hP₁, hθ₁, hcost₁, hcost₀, by linarith, ?_, ?_⟩
  · rw [← hθ₁]
    exact (isMinOn_rlsCost_iff θ₀ y hP₀ hW 1 _).mpr rfl
  · intro θ hmin
    rw [← hθ₁]
    exact (isMinOn_rlsCost_iff θ₀ y hP₀ hW 1 θ).mp hmin

/-- **Negative sharpness witness for prior positive definiteness**: dropping `P₀.PosDef` to an
invertible symmetric indefinite matrix `P₀ = diagonal ![1, -1]` makes `rlsCost` unbounded below
on `Set.univ` and destroys the existence of any global minimizer. -/
theorem exists_rlsCost_unbounded_below_of_indefinite_prior :
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    let θ₀ : Fin 2 → ℝ := 0
    let H : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0]]
    let W : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let y : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    P₀.IsSymm ∧ IsUnit P₀ ∧ ¬ P₀.PosDef ∧ (∀ i, (W i).PosDef) ∧
      (∀ B : ℝ, ∃ θ : Fin 2 → ℝ, rlsCost P₀ θ₀ H W y 1 θ < B) ∧
      ¬ BddBelow (Set.range (rlsCost P₀ θ₀ H W y 1)) ∧
      ¬ (∃ θ' : Fin 2 → ℝ, IsMinOn (rlsCost P₀ θ₀ H W y 1) Set.univ θ') := by
  set P₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  set θ₀ : Fin 2 → ℝ := 0
  set H : ℕ → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![1, 0]]
  set W : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  set y : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  have hsymm : P₀.IsSymm := isSymm_diagonal ![1, -1]
  have hP₀inv : P₀⁻¹ = P₀ := inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hunit : IsUnit P₀ := ⟨⟨P₀, P₀, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [P₀, Matrix.mul_apply, Fin.sum_univ_two]⟩, rfl⟩
  have hnotPos : ¬ P₀.PosDef := by
    intro h
    have h0 : (0 : ℝ) < star (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (P₀ *ᵥ ![0, 1]) :=
      h.dotProduct_mulVec_pos (by intro he; have := congrFun he 1; simp at this)
    simp [P₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    linarith
  have hcost_t (t : ℝ) : rlsCost P₀ θ₀ H W y 1 ![0, t] = -(t ^ 2) := by
    rw [rlsCost_succ, rlsCost_zero, hP₀inv]
    simp [P₀, θ₀, H, W, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hunbounded : ∀ B : ℝ, ∃ θ : Fin 2 → ℝ, rlsCost P₀ θ₀ H W y 1 θ < B := by
    intro B
    refine ⟨![0, |B| + 1], ?_⟩
    rw [hcost_t]
    have hnonneg : 0 ≤ |B| := abs_nonneg B
    nlinarith [le_abs_self (-B), neg_abs_le B]
  have hnotBdd : ¬ BddBelow (Set.range (rlsCost P₀ θ₀ H W y 1)) := by
    rintro ⟨B, hB⟩
    obtain ⟨θ, hθ⟩ := hunbounded B
    exact not_lt_of_ge (hB ⟨θ, rfl⟩) hθ
  have hnotMin : ¬ (∃ θ' : Fin 2 → ℝ, IsMinOn (rlsCost P₀ θ₀ H W y 1) Set.univ θ') := by
    rintro ⟨θ', hθ'⟩
    obtain ⟨θ, hθ⟩ := hunbounded (rlsCost P₀ θ₀ H W y 1 θ')
    exact not_lt_of_ge (hθ' (Set.mem_univ θ)) hθ
  exact ⟨hsymm, hunit, hnotPos, fun _ ↦ PosDef.one, hunbounded, hnotBdd, hnotMin⟩

end Witnesses

end Matrix
