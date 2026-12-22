module

public import PaperLib.Optimization.Control.Passivity.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Kalman-Yakubovich-Popov Block Matrices

This module defines the block matrix formulation of the linear Kalman-Yakubovich-Popov (KYP)
linear matrix inequality (LMI) for quadratic supply rates `(Q, S, R)` and establishes symmetry
and the block quadratic form identity relating `kypMatrix` to the Lyapunov derivative of a
quadratic storage function `x ↦ xᵀ M x`.

## References

* S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan, *Linear Matrix Inequalities in System
  and Control Theory* (SIAM, 1994).
* H. K. Khalil, *Nonlinear Systems* (3rd ed., Prentice Hall, 2002).
-/

@[expose] public section

open Matrix Set

namespace PaperLib.Dynamics

section AffineLTI

variable {n : Type*} [Fintype n]

end AffineLTI

section KYPSupplyBlock

variable {n : Type*} (C : n → ℝ) (d Q S R : ℝ)

/-- Supply-rate block matrix associated with output vector `C`, feedthrough `d`,
and quadratic supply-rate parameters `(Q, S, R)`. -/
def kypSupplyBlock : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-(R • Matrix.vecMulVec C C))
    (Matrix.of fun i (_ : Unit) ↦ -((S + R * d) * C i))
    (Matrix.of fun (_ : Unit) j ↦ -((S + R * d) * C j))
    (Matrix.of fun (_ _ : Unit) ↦ -(Q + 2 * S * d + R * d ^ 2))

end KYPSupplyBlock

section KYPBlockMatrices

variable {n : Type*} [Fintype n]

section Defs

variable (A : Matrix n n ℝ) (B : n → ℝ) (M : Matrix n n ℝ)

/-- Lyapunov derivative block matrix for state matrix `A`, input vector `B`,
and storage matrix `M`. -/
def kypLyapunovBlock : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Aᵀ * M + M * A) (Matrix.of fun i (_ : Unit) ↦ (M *ᵥ B) i)
    (Matrix.of fun (_ : Unit) j ↦ (B ᵥ* M) j) 0

@[simp, grind =] theorem kypLyapunovBlock_inl_inl (i j : n) :
    kypLyapunovBlock A B M (Sum.inl i) (Sum.inl j) = (Aᵀ * M + M * A) i j := by
  simp [kypLyapunovBlock]

@[simp, grind =] theorem kypLyapunovBlock_inl_inr (i : n) (u : Unit) :
    kypLyapunovBlock A B M (Sum.inl i) (Sum.inr u) = (M *ᵥ B) i := by
  simp [kypLyapunovBlock]

@[simp, grind =] theorem kypLyapunovBlock_inr_inl (u : Unit) (j : n) :
    kypLyapunovBlock A B M (Sum.inr u) (Sum.inl j) = (B ᵥ* M) j := by
  simp [kypLyapunovBlock]

@[simp, grind =] theorem kypLyapunovBlock_inr_inr (u v : Unit) :
    kypLyapunovBlock A B M (Sum.inr u) (Sum.inr v) = 0 := by
  simp [kypLyapunovBlock]

end Defs

section MatrixAPI

variable (A : Matrix n n ℝ) (B C : n → ℝ) (d : ℝ) (M : Matrix n n ℝ) (Q S R : ℝ)

/-- Full linear KYP block matrix `kypLyapunovBlock A B M + kypSupplyBlock C d Q S R`. -/
def kypMatrix : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  kypLyapunovBlock A B M + kypSupplyBlock C d Q S R

@[simp, grind =] theorem kypMatrix_inl_inl (i j : n) :
    kypMatrix A B C d M Q S R (Sum.inl i) (Sum.inl j) =
      (Aᵀ * M + M * A) i j + -(R * (C i * C j)) := by
  simp [kypMatrix, kypSupplyBlock, Matrix.vecMulVec]

@[simp, grind =] theorem kypMatrix_inl_inr (i : n) (u : Unit) :
    kypMatrix A B C d M Q S R (Sum.inl i) (Sum.inr u) = (M *ᵥ B) i + -((S + R * d) * C i) := by
  simp [kypMatrix, kypSupplyBlock]

@[simp, grind =] theorem kypMatrix_inr_inl (u : Unit) (j : n) :
    kypMatrix A B C d M Q S R (Sum.inr u) (Sum.inl j) = (B ᵥ* M) j + -((S + R * d) * C j) := by
  simp [kypMatrix, kypSupplyBlock]

@[simp, grind =] theorem kypMatrix_inr_inr (u v : Unit) :
    kypMatrix A B C d M Q S R (Sum.inr u) (Sum.inr v) = -(Q + 2 * S * d + R * d ^ 2) := by
  simp [kypMatrix, kypSupplyBlock]

end MatrixAPI

theorem kypLyapunovBlock_isSymm (A : Matrix n n ℝ) (B : n → ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) : (kypLyapunovBlock A B M).IsSymm := by
  have hM' : Mᵀ = M := hM
  have hMij : ∀ i j, M i j = M j i := fun i j ↦ congr_fun (congr_fun hM' j) i
  have h1 : (Aᵀ * M + M * A)ᵀ = Aᵀ * M + M * A := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hM', add_comm]
  change (kypLyapunovBlock A B M)ᵀ = kypLyapunovBlock A B M
  ext x y
  rcases x with i | u <;> rcases y with j | v
  · rw [Matrix.transpose_apply, kypLyapunovBlock_inl_inl, kypLyapunovBlock_inl_inl]
    exact congr_fun (congr_fun h1 i) j
  · rw [Matrix.transpose_apply, kypLyapunovBlock_inr_inl, kypLyapunovBlock_inl_inr]
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, hMij k i]
  · rw [Matrix.transpose_apply, kypLyapunovBlock_inl_inr, kypLyapunovBlock_inr_inl]
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, hMij j k]
  · rw [Matrix.transpose_apply, kypLyapunovBlock_inr_inr]

theorem kypMatrix_isSymm (A : Matrix n n ℝ) (B C : n → ℝ) (d : ℝ) {M : Matrix n n ℝ}
    (hM : M.IsSymm) (Q S R : ℝ) : (kypMatrix A B C d M Q S R).IsSymm := by
  have hSup : (kypSupplyBlock C d Q S R)ᵀ = kypSupplyBlock C d Q S R := by
    ext x y
    rcases x with i | u <;> rcases y with j | v
    · rw [Matrix.transpose_apply]
      have h1 : kypSupplyBlock C d Q S R (Sum.inl j) (Sum.inl i) = -(R * (C j * C i)) := by
        simp [kypSupplyBlock, Matrix.vecMulVec]
      have h2 : kypSupplyBlock C d Q S R (Sum.inl i) (Sum.inl j) = -(R * (C i * C j)) := by
        simp [kypSupplyBlock, Matrix.vecMulVec]
      rw [h1, h2]
      ring
    · simp [kypSupplyBlock, Matrix.transpose_apply]
    · simp [kypSupplyBlock, Matrix.transpose_apply]
    · simp [kypSupplyBlock, Matrix.transpose_apply]
  have hL : (kypLyapunovBlock A B M)ᵀ = kypLyapunovBlock A B M :=
    kypLyapunovBlock_isSymm A B hM
  change (kypLyapunovBlock A B M + kypSupplyBlock C d Q S R)ᵀ =
    kypLyapunovBlock A B M + kypSupplyBlock C d Q S R
  rw [Matrix.transpose_add, hL, hSup]

section QuadForm

variable (A : Matrix n n ℝ) (B C : n → ℝ) (d : ℝ) {M : Matrix n n ℝ}

theorem dotProduct_kypMatrix_mulVec (hM : M.IsSymm) (Q S R : ℝ) (e : n → ℝ) (δ : ℝ) :
    dotProduct (Sum.elim e (fun _ ↦ δ)) (kypMatrix A B C d M Q S R *ᵥ Sum.elim e (fun _ ↦ δ)) =
      2 * dotProduct e (M *ᵥ (A *ᵥ e + δ • B)) -
        (Q * δ ^ 2 + 2 * S * δ * (dotProduct C e + d * δ) + R * (dotProduct C e + d * δ) ^ 2) := by
  let z : n ⊕ Unit → ℝ := Sum.elim e (fun _ ↦ δ)
  have hM' : Mᵀ = M := hM
  have hMij : ∀ i j, M i j = M j i := fun i j ↦ congr_fun (congr_fun hM' j) i
  have h_unit : ∀ f : Unit → ℝ, (∑ u : Unit, f u) = f () := fun f ↦ Fintype.sum_unique f
  have h_quad (K : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ) :
      dotProduct z (K *ᵥ z) =
        (∑ i : n, e i * ((∑ j : n, K (Sum.inl i) (Sum.inl j) * e j) +
          K (Sum.inl i) (Sum.inr ()) * δ)) +
        δ * ((∑ j : n, K (Sum.inr ()) (Sum.inl j) * e j) +
          K (Sum.inr ()) (Sum.inr ()) * δ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, h_unit, z,
      Sum.elim_inl, Sum.elim_inr]
  have h_split :
      dotProduct z (kypMatrix A B C d M Q S R *ᵥ z) =
        dotProduct z (kypLyapunovBlock A B M *ᵥ z) +
          dotProduct z (kypSupplyBlock C d Q S R *ᵥ z) := by
    simp only [kypMatrix, dotProduct, Matrix.mulVec, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib, mul_add]
  have hL :
      dotProduct z (kypLyapunovBlock A B M *ᵥ z) =
        2 * dotProduct e (M *ᵥ (A *ᵥ e + δ • B)) := by
    rw [h_quad]
    simp only [kypLyapunovBlock_inl_inl, kypLyapunovBlock_inl_inr, kypLyapunovBlock_inr_inl,
      kypLyapunovBlock_inr_inr]
    have h_AtM :
        (∑ i : n, e i * (∑ j : n, (Aᵀ * M) i j * e j)) = dotProduct e (M *ᵥ (A *ᵥ e)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hMij k j]
      ring
    have h_MA :
        (∑ i : n, e i * (∑ j : n, (M * A) i j * e j)) = dotProduct e (M *ᵥ (A *ᵥ e)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h_vecMul : (∑ j : n, (B ᵥ* M) j * e j) = dotProduct e (M *ᵥ B) := by
      simp only [dotProduct, Matrix.vecMul, Matrix.mulVec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hMij k j]
      ring
    have h_rhs :
        dotProduct e (M *ᵥ (A *ᵥ e + δ • B)) =
          dotProduct e (M *ᵥ (A *ᵥ e)) + δ * dotProduct e (M *ᵥ B) := by
      simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h_inner : ∀ i,
          e i * (∑ k : n, M i k * ((∑ j : n, A k j * e j) + δ * B k)) =
            e i * (∑ k : n, M i k * (∑ j : n, A k j * e j)) +
              δ * (e i * (∑ k : n, M i k * B k)) := by
        intro i
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      simp_rw [h_inner]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h_inl :
        (∑ i : n, e i * ((∑ j : n, (Aᵀ * M + M * A) i j * e j) + (M *ᵥ B) i * δ)) =
          (∑ i : n, e i * (∑ j : n, (Aᵀ * M) i j * e j)) +
            (∑ i : n, e i * (∑ j : n, (M * A) i j * e j)) +
            δ * dotProduct e (M *ᵥ B) := by
      have h_term : ∀ i,
          e i * ((∑ j : n, (Aᵀ * M + M * A) i j * e j) + (M *ᵥ B) i * δ) =
            e i * (∑ j : n, (Aᵀ * M) i j * e j) +
              e i * (∑ j : n, (M * A) i j * e j) +
              δ * (e i * (M *ᵥ B) i) := by
        intro i
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      simp_rw [h_term, Finset.sum_add_distrib]
      simp only [dotProduct]
      rw [Finset.mul_sum]
    rw [h_inl, h_AtM, h_MA, h_vecMul, h_rhs]
    ring
  have hP :
      dotProduct z (kypSupplyBlock C d Q S R *ᵥ z) =
        -(Q * δ ^ 2 + 2 * S * δ * (dotProduct C e + d * δ) +
          R * (dotProduct C e + d * δ) ^ 2) := by
    rw [h_quad]
    have h1 : ∀ i j, kypSupplyBlock C d Q S R (Sum.inl i) (Sum.inl j) = -(R * (C i * C j)) := by
      intro i j; simp [kypSupplyBlock, Matrix.vecMulVec]
    have h2 : ∀ i u, kypSupplyBlock C d Q S R (Sum.inl i) (Sum.inr u) = -((S + R * d) * C i) := by
      intro i u; simp [kypSupplyBlock]
    have h3 : ∀ u j, kypSupplyBlock C d Q S R (Sum.inr u) (Sum.inl j) = -((S + R * d) * C j) := by
      intro u j; simp [kypSupplyBlock]
    have h4 : ∀ u v, kypSupplyBlock C d Q S R (Sum.inr u) (Sum.inr v) =
        -(Q + 2 * S * d + R * d ^ 2) := by
      intro u v; simp [kypSupplyBlock]
    simp_rw [h1, h2, h3, h4]
    have h_inl_j : ∀ i,
        (∑ j : n, -(R * (C i * C j)) * e j) = -(R * C i) * dotProduct C e := by
      intro i
      calc
        (∑ j : n, -(R * (C i * C j)) * e j)
            = ∑ j : n, -(R * C i) * (C j * e j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = -(R * C i) * dotProduct C e := by rw [← Finset.mul_sum]; rfl
    have h_inl_i :
        (∑ i : n, e i * (-(R * C i) * dotProduct C e + -((S + R * d) * C i) * δ)) =
          (-(R * dotProduct C e) - (S + R * d) * δ) * dotProduct C e := by
      calc
        (∑ i : n, e i * (-(R * C i) * dotProduct C e + -((S + R * d) * C i) * δ))
            = ∑ i : n, (-(R * dotProduct C e) - (S + R * d) * δ) * (C i * e i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = (-(R * dotProduct C e) - (S + R * d) * δ) * dotProduct C e := by
          rw [← Finset.mul_sum]; rfl
    have h_inr_j :
        (∑ j : n, -((S + R * d) * C j) * e j) = -(S + R * d) * dotProduct C e := by
      calc
        (∑ j : n, -((S + R * d) * C j) * e j)
            = ∑ j : n, -(S + R * d) * (C j * e j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = -(S + R * d) * dotProduct C e := by rw [← Finset.mul_sum]; rfl
    simp_rw [h_inl_j, h_inl_i, h_inr_j]
    ring
  rw [h_split, hL, hP]
  ring

end QuadForm

section LMISufficiency

variable {A : Matrix n n ℝ} {B C b₀ : n → ℝ} {d d₀ : ℝ} {M : Matrix n n ℝ}
  {xStar : n → ℝ} {uStar : ℝ}

end LMISufficiency

end KYPBlockMatrices

section FinIndexBridge

end FinIndexBridge

section FeedthroughObstruction

variable {n : Type*} [Fintype n] (A : Matrix n n ℝ)

end FeedthroughObstruction

section LeadLagTransfer

variable (K T₁ T₂ T₃ : ℝ)

variable {K T₁ T₂ T₃}

end LeadLagTransfer

section LeadLagRealization

section DriftOutput

variable (K T₁ T₂ T₃ : ℝ)

end DriftOutput

section StorageMatrix

variable (T₁ T₂ T₃ : ℝ)

end StorageMatrix

section StorageFn

variable (K T₁ T₂ T₃ vStar : ℝ)

end StorageFn

end LeadLagRealization

section BoxInvariance

end BoxInvariance

section Witnesses

end Witnesses

end PaperLib.Dynamics

end
