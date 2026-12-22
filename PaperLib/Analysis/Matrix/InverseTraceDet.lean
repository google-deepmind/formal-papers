module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.InnerProductSpace.SchurHorn
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Inverse-Trace and Inverse-Determinant Operators on Positive-Definite Matrices

Spectral and matrix theory for $f_b(\lambda) = \sum_i \lambda_i^{-1} + b / \prod_i \lambda_i$,
$F_b(A) = \mathrm{Re}\,\mathrm{tr}(A^{-1}) + b / \mathrm{Re}\,\det(A)$, and relative operators
$Q_G(H), F_{G, b}(H), P_G(H)$ on positive-definite Hermitian matrices.

## Source correspondence
- `TauCeti.invTrace`, `invTraceDetOp`, `maxPartialInvTrace`.
- `Matrix.invTraceDetOp`, `relMetricEndo`, `relInvTraceDetOp`.
- `PosDef.invTraceDetOp_eq_spectral`.
- `PosDef.relInvTrace_conjTranspose_mul_mul_le`.
- `invTraceDetSecondDeriv_diagonal`.
- `Matrix.convexOn_invTraceDetOp_neg`.
- `Matrix.collinsSzekelyhidi_nonneg_of_neg_eps`.
- `Matrix.convexOn_invTraceDetOp_of_nonneg`.
- `invTrace_lt_along_continuous_path`.
- `abs_relInvTraceDetOp_sub_le_of_loewner`.
- `Matrix.relMaxPartialInvTrace_le_relInvTraceDetOp`.
-/

public section
noncomputable section

open Finset
open Set (Icc Ioo)
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace

/-! ### Section 1: Spectral Inverse-Trace and Inverse-Determinant Operators -/
namespace TauCeti
variable {n : ℕ}

/-- Spectral inverse trace $f_0(\lambda) = \sum_{i=1}^n \lambda_i^{-1}$. -/
def invTrace (lam : Fin n → ℝ) : ℝ := ∑ i, (lam i)⁻¹
/-- Elementary symmetric product $S_n(\lambda) = \prod_{i=1}^n \lambda_i$. -/
def eigenProd (lam : Fin n → ℝ) : ℝ := ∏ i, lam i
/-- Cofactor product $S_{n-1; i}(\lambda) = \prod_{j \neq i} \lambda_j$. -/
def eigenCofactor (lam : Fin n → ℝ) (i : Fin n) : ℝ := ∏ j ∈ univ.erase i, lam j
/-- $(n - 1)$-st elementary symmetric sum $S_{n-1}(\lambda) = \sum_i S_{n-1; i}(\lambda)$. -/
def elemSymmSubOne (lam : Fin n → ℝ) : ℝ := ∑ i, eigenCofactor lam i
/-- Spectral operator $f_b(\lambda) = \sum_i \lambda_i^{-1} + b / \prod_i \lambda_i$. -/
def invTraceDetOp (b : ℝ) (lam : Fin n → ℝ) : ℝ := invTrace lam + b / eigenProd lam
/-- Partial inverse trace omitting coordinate $k$: $\sum_{i \neq k} \lambda_i^{-1}$. -/
def partialInvTrace (lam : Fin n → ℝ) (k : Fin n) : ℝ := ∑ i ∈ univ.erase k, (lam i)⁻¹
/-- Maximal partial inverse trace $P(\lambda) = \max_k \sum_{i \neq k} \lambda_i^{-1}$. -/
def maxPartialInvTrace [NeZero n] (lam : Fin n → ℝ) : ℝ :=
  univ.sup' univ_nonempty (partialInvTrace lam)
lemma invTrace_def (lam : Fin n → ℝ) : invTrace lam = ∑ i, (lam i)⁻¹ := by rfl
lemma eigenProd_def (lam : Fin n → ℝ) : eigenProd lam = ∏ i, lam i := by rfl
lemma eigenCofactor_def (lam : Fin n → ℝ) (i : Fin n) :
    eigenCofactor lam i = ∏ j ∈ univ.erase i, lam j := by rfl
lemma elemSymmSubOne_def (lam : Fin n → ℝ) : elemSymmSubOne lam = ∑ i, eigenCofactor lam i := by rfl
lemma invTraceDetOp_def (b : ℝ) (lam : Fin n → ℝ) :
    invTraceDetOp b lam = invTrace lam + b / eigenProd lam := by rfl
lemma partialInvTrace_def (lam : Fin n → ℝ) (k : Fin n) :
    partialInvTrace lam k = ∑ i ∈ univ.erase k, (lam i)⁻¹ := by rfl
lemma maxPartialInvTrace_def [NeZero n] (lam : Fin n → ℝ) :
    maxPartialInvTrace lam = univ.sup' univ_nonempty (partialInvTrace lam) := by rfl
@[simp, grind =] lemma invTraceDetOp_zero (lam : Fin n → ℝ) :
    invTraceDetOp 0 lam = invTrace lam := by simp [invTraceDetOp_def]
@[simp, grind =] lemma invTrace_comp_perm (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    invTrace (lam ∘ σ) = invTrace lam := Equiv.sum_comp σ fun i ↦ (lam i)⁻¹
@[simp, grind =] lemma eigenProd_comp_perm (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    eigenProd (lam ∘ σ) = eigenProd lam := Equiv.prod_comp σ lam
lemma eigenCofactor_comp_perm (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    eigenCofactor (lam ∘ σ) i = eigenCofactor lam (σ i) :=
  prod_equiv σ (fun j ↦ by simp [σ.injective.eq_iff]) (fun _ _ ↦ rfl)
@[simp, grind =] lemma elemSymmSubOne_comp_perm (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    elemSymmSubOne (lam ∘ σ) = elemSymmSubOne lam := by
  simpa only [elemSymmSubOne_def, eigenCofactor_comp_perm] using Equiv.sum_comp σ _
@[simp, grind =] lemma invTraceDetOp_comp_perm (b : ℝ) (lam : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : invTraceDetOp b (lam ∘ σ) = invTraceDetOp b lam := by
  simp [invTraceDetOp_def]
lemma partialInvTrace_comp_perm (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    partialInvTrace (lam ∘ σ) k = partialInvTrace lam (σ k) :=
  sum_equiv σ (fun j ↦ by simp [σ.injective.eq_iff]) (fun _ _ ↦ rfl)
@[simp, grind =] lemma maxPartialInvTrace_comp_perm [NeZero n] (lam : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : maxPartialInvTrace (lam ∘ σ) = maxPartialInvTrace lam :=
  le_antisymm (sup'_le _ _ fun k _ ↦ by
      rw [partialInvTrace_comp_perm]; exact le_sup' (partialInvTrace lam) (mem_univ _))
    (sup'_le _ _ fun k _ ↦ by
      rw [show partialInvTrace lam k = partialInvTrace (lam ∘ σ) (σ.symm k) by
        rw [partialInvTrace_comp_perm, σ.apply_symm_apply]]
      exact le_sup' (partialInvTrace (lam ∘ σ)) (mem_univ _))
lemma partialInvTrace_add_inv (lam : Fin n → ℝ) (k : Fin n) :
    partialInvTrace lam k + (lam k)⁻¹ = invTrace lam := sum_erase_add _ _ (mem_univ k)
lemma partialInvTrace_le_maxPartialInvTrace [NeZero n] (lam : Fin n → ℝ) (k : Fin n) :
    partialInvTrace lam k ≤ maxPartialInvTrace lam := le_sup' _ (mem_univ k)
lemma eigenCofactor_mul_self (lam : Fin n → ℝ) (i : Fin n) :
    eigenCofactor lam i * lam i = eigenProd lam := prod_erase_mul _ _ (mem_univ i)
lemma eigenProd_pos {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) : 0 < eigenProd lam :=
  prod_pos fun i _ ↦ hlam i
lemma eigenCofactor_pos {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (i : Fin n) :
    0 < eigenCofactor lam i := prod_pos fun j _ ↦ hlam j
lemma invTrace_nonneg {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) : 0 ≤ invTrace lam :=
  sum_nonneg fun i _ ↦ inv_nonneg.mpr (hlam i).le
lemma invTrace_pos [NeZero n] {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) : 0 < invTrace lam :=
  sum_pos (fun i _ ↦ inv_pos.mpr (hlam i)) univ_nonempty

/-- On $\Gamma$, $f_b(\lambda) = (S_{n-1}(\lambda) + b) / S_n(\lambda)$. -/
theorem invTraceDetOp_eq_div (b : ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    invTraceDetOp b lam = (elemSymmSubOne lam + b) / eigenProd lam := by
  rw [invTraceDetOp_def, add_div]; congr 1; rw [invTrace_def, elemSymmSubOne_def, sum_div]
  exact sum_congr rfl fun i _ ↦ by
    rw [← eigenCofactor_mul_self lam i, div_mul_eq_div_div,
      div_self (eigenCofactor_pos hlam i).ne', one_div]
/-- Coordinatewise lower bound $\lambda_i > K^{-1}$ on $\Gamma_K$. -/
theorem inv_lt_of_invTrace_lt {lam : Fin n → ℝ} {K : ℝ} (hlam : ∀ j, 0 < lam j)
    (hK : invTrace lam < K) (i : Fin n) : K⁻¹ < lam i :=
  have hlt := (single_le_sum (f := fun j ↦ (lam j)⁻¹)
    (fun j _ ↦ inv_nonneg.mpr (hlam j).le) (mem_univ i)).trans_lt hK
  (inv_lt_comm₀ ((inv_pos.mpr (hlam i)).trans hlt) (hlam i)).mpr hlt
/-- Coordinatewise lower bound $\lambda_i \ge K^{-1}$ when $f_0(\lambda) \le K$. -/
theorem inv_le_of_invTrace_le {lam : Fin n → ℝ} {K : ℝ} (hlam : ∀ j, 0 < lam j)
    (hK : invTrace lam ≤ K) (i : Fin n) : K⁻¹ ≤ lam i :=
  have hle := (single_le_sum (f := fun j ↦ (lam j)⁻¹)
    (fun j _ ↦ inv_nonneg.mpr (hlam j).le) (mem_univ i)).trans hK
  (inv_le_comm₀ ((inv_pos.mpr (hlam i)).trans_le hle) (hlam i)).mpr hle
/-- Uniform cofactor lower bound $S_{n-1; i}(\lambda) \ge (1/K)^{n-1}$ when $f_0(\lambda) \le K$. -/
theorem inv_pow_le_eigenCofactor {lam : Fin n → ℝ} {K : ℝ} (hlam : ∀ j, 0 < lam j)
    (hK : invTrace lam ≤ K) (i : Fin n) : (1 / K) ^ (n - 1) ≤ eigenCofactor lam i := by
  have hKpos : 0 < K := (inv_pos.mpr (hlam i)).trans_le
    ((single_le_sum (f := fun j ↦ (lam j)⁻¹)
      (fun j _ ↦ inv_nonneg.mpr (hlam j).le) (mem_univ i)).trans hK)
  rw [eigenCofactor_def, show n - 1 = (univ.erase i).card by simp, ← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
    one_div K ▸ inv_le_of_invTrace_le hlam hK j
/-- Uniform lower bound $S_{n-1}(\lambda) \ge n (1/K)^{n-1}$ when $f_0(\lambda) \le K$. -/
theorem nat_mul_inv_pow_le_elemSymmSubOne {lam : Fin n → ℝ} {K : ℝ} (hlam : ∀ j, 0 < lam j)
    (hK : invTrace lam ≤ K) : (n : ℝ) * (1 / K) ^ (n - 1) ≤ elemSymmSubOne lam :=
  (by simp : (n : ℝ) * (1 / K) ^ (n - 1) = ∑ _i : Fin n, (1 / K) ^ (n - 1)).trans_le
    (sum_le_sum fun i _ ↦ inv_pow_le_eigenCofactor hlam hK i)
/-- AM--GM upper bound $(\prod_i \lambda_i)^{-1} \le (f_0(\lambda) / n)^n$ for `n ≥ 1`. -/
theorem inv_eigenProd_le_amgm [NeZero n] {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    (eigenProd lam)⁻¹ ≤ (invTrace lam / (n : ℝ)) ^ n := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hpn : 0 ≤ ∏ i : Fin n, (lam i)⁻¹ := prod_nonneg fun i _ ↦ inv_nonneg.mpr (hlam i).le
  have hamgm := Real.geom_mean_le_arith_mean (univ : Finset (Fin n)) (fun _ ↦ (1 : ℝ))
    (fun i ↦ (lam i)⁻¹) (fun _ _ ↦ zero_le_one) (by simp [hn])
    (fun i _ ↦ inv_nonneg.mpr (hlam i).le)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hamgm
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hpn _) hamgm hn.le
  rw [← Real.rpow_mul hpn, inv_mul_cancel₀ hn.ne', Real.rpow_one, Real.rpow_natCast,
    prod_inv_distrib] at hpow
  simpa [eigenProd_def, invTrace_def] using hpow

/-- First coordinate partial derivative $\partial_i f_b(\lambda)$. -/
def invTraceDetPartial (b : ℝ) (lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(lam i)⁻¹ ^ 2 - b / (lam i * eigenProd lam)
/-- Second coordinate partial derivative $\partial_i \partial_r f_b(\lambda)$. -/
def invTraceDetHessian (b : ℝ) (lam : Fin n → ℝ) (i r : Fin n) : ℝ :=
  (if i = r then 2 / (lam i) ^ 3 else 0) +
    b * (if i = r then 2 else 1) / (lam i * lam r * eigenProd lam)
/-- Off-diagonal Andrews--Gerhardt divided difference. -/
def invTraceDetDivDiff (b : ℝ) (lam : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (eigenCofactor lam i + eigenCofactor lam j + b) / (lam i * lam j * eigenProd lam)
lemma invTraceDetPartial_def (b : ℝ) (lam : Fin n → ℝ) (i : Fin n) :
    invTraceDetPartial b lam i = -(lam i)⁻¹ ^ 2 - b / (lam i * eigenProd lam) := by rfl
lemma invTraceDetHessian_def (b : ℝ) (lam : Fin n → ℝ) (i r : Fin n) :
    invTraceDetHessian b lam i r = (if i = r then 2 / (lam i) ^ 3 else 0) +
      b * (if i = r then 2 else 1) / (lam i * lam r * eigenProd lam) := by rfl
lemma invTraceDetDivDiff_def (b : ℝ) (lam : Fin n → ℝ) (i j : Fin n) :
    invTraceDetDivDiff b lam i j =
      (eigenCofactor lam i + eigenCofactor lam j + b) / (lam i * lam j * eigenProd lam) := by rfl
/-- Partial derivative quotient formula $\partial_i f_b = -(S_{n-1; i} + b) / (\lambda_i S_n)$. -/
theorem invTraceDetPartial_eq_div (b : ℝ) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k) (i : Fin n) :
    invTraceDetPartial b lam i = -(eigenCofactor lam i + b) / (lam i * eigenProd lam) := by
  rw [invTraceDetPartial_def]; field_simp [(hlam i).ne', (eigenProd_pos hlam).ne']
  linear_combination eigenCofactor_mul_self lam i
/-- Divided-difference identity for $\lambda_i \neq \lambda_j$ in $\Gamma$. -/
theorem invTraceDetDivDiff_eq_div (b : ℝ) {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    {i j : Fin n} (hne : lam i ≠ lam j) :
    invTraceDetDivDiff b lam i j =
      (invTraceDetPartial b lam i - invTraceDetPartial b lam j) / (lam i - lam j) := by
  rw [invTraceDetDivDiff_def, invTraceDetPartial_def, invTraceDetPartial_def]
  field_simp [(hlam i).ne', (hlam j).ne', (eigenProd_pos hlam).ne', sub_ne_zero.mpr hne]
  linear_combination (lam j * (lam i - lam j)) * eigenCofactor_mul_self lam i +
    (lam i * (lam i - lam j)) * eigenCofactor_mul_self lam j
/-- Threshold $\varepsilon_1(n, K) = (1 / K)^{n - 1} / (n + 1)$ for convexity on $\Gamma_K$. -/
abbrev invTraceDetConvexThreshold (n : ℕ) (K : ℝ) : ℝ := (1 / K) ^ (n - 1) / ((n : ℝ) + 1)
/-- Threshold $\varepsilon_2(n, K) = (1 / K)^{n - 1} / n$ for strong convexity. -/
abbrev invTraceDetStrongConvexThreshold (n : ℕ) (K : ℝ) : ℝ := (1 / K) ^ (n - 1) / (n : ℝ)
/-- Path AM--GM threshold $\varepsilon_3(n, K, C_\theta) = n^n C_\theta / (2(K + 3C_\theta)^n)$. -/
abbrev invTraceDetPathThreshold (n : ℕ) (K Cθ : ℝ) : ℝ := (n : ℝ) ^ n * Cθ / (2 * (K + 3 * Cθ) ^ n)
/-- Perturbation constant $C(n, K, \sigma_0) = K / (1 - \sigma_0) + n K^n / (1 - \sigma_0)^n$. -/
abbrev metricPerturbationConst (n : ℕ) (K σ₀ : ℝ) : ℝ :=
  K / (1 - σ₀) + K ^ n * (n : ℝ) / (1 - σ₀) ^ n
/-- Reversed-comparison perturbation constant $C'(n, K) = K + K^n (2^n - 1)$. -/
abbrev metricPerturbationConstReversed (n : ℕ) (K : ℝ) : ℝ := K + K ^ n * ((2 : ℝ) ^ n - 1)
end TauCeti

/-! ### Section 2: Hermitian Positive-Definite Matrix Operators -/
namespace Matrix
variable {n : ℕ}

/-- Matrix inverse trace $F_0(A) = \mathrm{Re}\,\mathrm{tr}(A^{-1})$. -/
def invTrace (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := Complex.re A⁻¹.trace
/-- Matrix operator $F_b(A) = \mathrm{Re}\,\mathrm{tr}(A^{-1}) + b / \mathrm{Re}\,\det(A)$. -/
def invTraceDetOp (b : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Complex.re A⁻¹.trace + b / Complex.re A.det
/-- Hermitian relative metric endomorphism $G^{-1/2} H G^{-1/2}$. -/
def relMetricEndo (G H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (CFC.sqrt G)⁻¹ * H * (CFC.sqrt G)⁻¹
/-- Relative inverse trace $Q_G(H) = \mathrm{Re}\,\mathrm{tr}(H^{-1} G)$. -/
def relInvTrace (G H : Matrix (Fin n) (Fin n) ℂ) : ℝ := Complex.re (H⁻¹ * G).trace
/-- Relative operator $F_{G, b}(H) = F_b(G^{-1/2} H G^{-1/2})$. -/
def relInvTraceDetOp (b : ℝ) (G H : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (relMetricEndo G H).invTraceDetOp b
lemma invTrace_def (A : Matrix (Fin n) (Fin n) ℂ) : A.invTrace = Complex.re A⁻¹.trace := by rfl
lemma invTraceDetOp_def (b : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    A.invTraceDetOp b = Complex.re A⁻¹.trace + b / Complex.re A.det := by rfl
@[simp, grind =] lemma invTraceDetOp_zero (A : Matrix (Fin n) (Fin n) ℂ) :
    A.invTraceDetOp 0 = A.invTrace := by simp [invTraceDetOp_def, invTrace_def]
lemma relMetricEndo_def (G H : Matrix (Fin n) (Fin n) ℂ) :
    relMetricEndo G H = (CFC.sqrt G)⁻¹ * H * (CFC.sqrt G)⁻¹ := by rfl
lemma relInvTrace_def (G H : Matrix (Fin n) (Fin n) ℂ) :
    relInvTrace G H = Complex.re (H⁻¹ * G).trace := by rfl
lemma relInvTraceDetOp_def (b : ℝ) (G H : Matrix (Fin n) (Fin n) ℂ) :
    relInvTraceDetOp b G H = (relMetricEndo G H).invTraceDetOp b := by rfl
variable {A B G H G₁ G₂ H₁ H₂ M M₁ M₂ U : Matrix (Fin n) (Fin n) ℂ}
/-- For positive-definite `G` and `H`, `Matrix.relMetricEndo G H` is positive definite. -/
theorem PosDef.posDef_relMetricEndo (hG : G.PosDef) (hH : H.PosDef) :
    (Matrix.relMetricEndo G H).PosDef := by
  have hS := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  let _ : Invertible (CFC.sqrt G) := (hG.isStrictlyPositive.isUnit_cfcSqrt G).invertible
  rw [relMetricEndo_def, show (CFC.sqrt G)⁻¹ * H * (CFC.sqrt G)⁻¹ =
    ((CFC.sqrt G)⁻¹)ᴴ * H * (CFC.sqrt G)⁻¹ by rw [hS.inv.eq]]
  refine hH.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  have h := congrArg (CFC.sqrt G *ᵥ ·) hxy
  rwa [mulVec_mulVec, mulVec_mulVec, Matrix.mul_inv_of_invertible, one_mulVec, one_mulVec] at h
/-- Relative maximal partial inverse trace $P_G(H) = \max_k \sum_{i \neq k} \lambda_i^{-1}$. -/
def relMaxPartialInvTrace [NeZero n] (hG : G.PosDef) (hH : H.PosDef) : ℝ :=
  TauCeti.maxPartialInvTrace (hG.posDef_relMetricEndo hH).isHermitian.eigenvalues
lemma relMaxPartialInvTrace_def [NeZero n] (hG : G.PosDef) (hH : H.PosDef) :
    relMaxPartialInvTrace hG hH =
      TauCeti.maxPartialInvTrace (hG.posDef_relMetricEndo hH).isHermitian.eigenvalues := by rfl
private lemma PosDef.re_det_eq_prod (hA : A.PosDef) :
    Complex.re A.det = TauCeti.eigenProd hA.isHermitian.eigenvalues := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, TauCeti.eigenProd_def]; simp [← Complex.ofReal_prod]
private lemma PosDef.re_det_pos (hA : A.PosDef) : 0 < Complex.re A.det :=
  hA.re_det_eq_prod ▸ TauCeti.eigenProd_pos hA.eigenvalues_pos
private lemma IsHermitian.im_det_eq_zero (hA : A.IsHermitian) : Complex.im A.det = 0 := by
  rw [hA.det_eq_prod_eigenvalues]; simp [← Complex.ofReal_prod]
private lemma re_det_diagonal (lam : Fin n → ℝ) :
    Complex.re (diagonal (fun i ↦ (lam i : ℂ))).det = TauCeti.eigenProd lam := by
  simp [det_diagonal, ← Complex.ofReal_prod, TauCeti.eigenProd_def]
private lemma diag_inv_eq {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    (diagonal (fun i ↦ (lam i : ℂ)))⁻¹ = diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) := by
  apply Matrix.inv_eq_right_inv; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
  exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hlam i).ne')
private lemma unitary_conj_det (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : (Uᴴ * A * U).det = A.det := by
  have hU1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).1
  rw [det_mul, det_mul, mul_comm _ A.det, mul_assoc, ← det_mul, hU1, det_one, mul_one]
private lemma unitary_conj_inv (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) (hu : IsUnit A.det) :
    (Uᴴ * A * U)⁻¹ = Uᴴ * A⁻¹ * U := by
  have hU1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).1
  have hU2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2
  apply Matrix.inv_eq_right_inv
  rw [show Uᴴ * A * U * (Uᴴ * A⁻¹ * U) = Uᴴ * (A * ((U * Uᴴ) * A⁻¹)) * U by
    simp [Matrix.mul_assoc], hU2, Matrix.one_mul, Matrix.mul_nonsing_inv A hu, Matrix.mul_one, hU1]
private lemma PosDef.unitary_conj_diagonal (hA : A.PosDef) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U ∈ unitary (Matrix (Fin n) (Fin n) ℂ) ∧
      Uᴴ * A * U = diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) := by
  refine ⟨hA.isHermitian.eigenvectorUnitary, hA.isHermitian.eigenvectorUnitary.prop, ?_⟩
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  conv_lhs => rw [show A = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * Uᴴ by
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.isHermitian.spectral_theorem]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, Matrix.mul_one]
/-- Unitary conjugation invariance of `Matrix.invTrace`. -/
theorem invTrace_conj_unitary (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : (Uᴴ * A * U).invTrace = A.invTrace := by
  have hU2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2
  by_cases hu : IsUnit A.det
  · rw [invTrace_def, invTrace_def, unitary_conj_inv hU hu, trace_mul_comm, ← Matrix.mul_assoc,
      hU2, Matrix.one_mul]
  · rw [invTrace_def, invTrace_def, Matrix.nonsing_inv_apply_not_isUnit _ hu,
      Matrix.nonsing_inv_apply_not_isUnit _ (by rwa [unitary_conj_det hU A])]
/-- Unitary conjugation invariance of `Matrix.invTraceDetOp`. -/
theorem invTraceDetOp_conj_unitary (b : ℝ) (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) : (Uᴴ * A * U).invTraceDetOp b = A.invTraceDetOp b := by
  rw [invTraceDetOp_def, invTraceDetOp_def, ← invTrace_def, ← invTrace_def,
    invTrace_conj_unitary hU A, unitary_conj_det hU A]
/-- Exact formula for `invTrace` of a positive real diagonal matrix. -/
theorem invTrace_diagonal {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    (diagonal (fun i ↦ (lam i : ℂ))).invTrace = TauCeti.invTrace lam := by
  rw [invTrace_def, diag_inv_eq hlam, trace_diagonal, Complex.re_sum, TauCeti.invTrace_def]
  exact sum_congr rfl fun i _ ↦ by rw [← Complex.ofReal_inv, Complex.ofReal_re]
/-- Exact formula for `invTraceDetOp` of a positive real diagonal matrix. -/
theorem invTraceDetOp_diagonal (b : ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    (diagonal (fun i ↦ (lam i : ℂ))).invTraceDetOp b = TauCeti.invTraceDetOp b lam := by
  rw [invTraceDetOp_def, ← invTrace_def, invTrace_diagonal hlam, re_det_diagonal,
    TauCeti.invTraceDetOp_def]
/-- Spectral representation of `Matrix.invTrace` on positive-definite matrices. -/
theorem PosDef.invTrace_eq_spectral (hA : A.PosDef) :
    A.invTrace = TauCeti.invTrace hA.isHermitian.eigenvalues := by
  obtain ⟨U, hU, hdiag⟩ := hA.unitary_conj_diagonal
  rw [← invTrace_conj_unitary hU A, hdiag, invTrace_diagonal hA.eigenvalues_pos]
/-- Spectral representation of `Matrix.invTraceDetOp` on positive-definite matrices. -/
theorem PosDef.invTraceDetOp_eq_spectral (b : ℝ) (hA : A.PosDef) :
    A.invTraceDetOp b = TauCeti.invTraceDetOp b hA.isHermitian.eigenvalues := by
  rw [invTraceDetOp_def, TauCeti.invTraceDetOp_def, ← invTrace_def, hA.invTrace_eq_spectral,
    hA.re_det_eq_prod]
/-- Relative inverse trace equals `invTrace` of the relative metric endomorphism. -/
theorem PosDef.relInvTrace_eq_invTrace_relMetricEndo (hG : G.PosDef) (hH : H.PosDef) :
    Matrix.relInvTrace G H = (Matrix.relMetricEndo G H).invTrace := by
  let _ : Invertible (CFC.sqrt G) := (hG.isStrictlyPositive.isUnit_cfcSqrt G).invertible
  let _ : Invertible H := hH.isUnit.invertible
  have hinv : (Matrix.relMetricEndo G H)⁻¹ = CFC.sqrt G * H⁻¹ * CFC.sqrt G := by
    apply Matrix.inv_eq_right_inv; rw [relMetricEndo_def]
    rw [show (CFC.sqrt G)⁻¹ * H * (CFC.sqrt G)⁻¹ * (CFC.sqrt G * H⁻¹ * CFC.sqrt G) =
      (CFC.sqrt G)⁻¹ * (H * (((CFC.sqrt G)⁻¹ * CFC.sqrt G) * H⁻¹)) * CFC.sqrt G by
        simp only [Matrix.mul_assoc], Matrix.inv_mul_of_invertible, Matrix.one_mul,
      Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.inv_mul_of_invertible]
  rw [invTrace_def, hinv, trace_mul_comm, ← Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg, relInvTrace_def, trace_mul_comm]
/-- Explicit trace-plus-determinant-ratio formula for `Matrix.relInvTraceDetOp`. -/
theorem PosDef.relInvTraceDetOp_eq (b : ℝ) (hG : G.PosDef) (hH : H.PosDef) :
    Matrix.relInvTraceDetOp b G H =
      Complex.re (H⁻¹ * G).trace + b * (Complex.re G.det / Complex.re H.det) := by
  have hSdet : (CFC.sqrt G).det * (CFC.sqrt G).det = G.det := by
    rw [← det_mul, CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg]
  have hSdet_ne : (CFC.sqrt G).det ≠ 0 := fun h0 ↦
    hG.re_det_pos.ne' (by rw [← hSdet, h0, mul_zero, Complex.zero_re])
  have hre_det : Complex.re (Matrix.relMetricEndo G H).det =
      Complex.re H.det / Complex.re G.det := by
    rw [show (Matrix.relMetricEndo G H).det = H.det / G.det by
        rw [relMetricEndo_def, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', ← hSdet]
        field_simp [hSdet_ne], Complex.div_re, Complex.normSq_apply, hG.isHermitian.im_det_eq_zero,
      hH.isHermitian.im_det_eq_zero]
    have hG0 := hG.re_det_pos.ne'; field_simp [hG0]; ring
  rw [relInvTraceDetOp_def, invTraceDetOp_def, ← invTrace_def,
    ← hG.relInvTrace_eq_invTrace_relMetricEndo hH, relInvTrace_def, hre_det, div_div_eq_mul_div,
    mul_div_assoc]
private lemma posSemidef_re_trace_nonneg (hM : M.PosSemidef) : 0 ≤ Complex.re M.trace := by
  rw [hM.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact sum_nonneg fun i _ ↦ by simpa using hM.eigenvalues_nonneg i
private lemma re_trace_le_of_le (h : A ≤ B) : Complex.re A.trace ≤ Complex.re B.trace := by
  have h0 := posSemidef_re_trace_nonneg (Matrix.le_iff.mp h)
  rwa [trace_sub, Complex.sub_re, sub_nonneg] at h0
private lemma relMetricEndo_mono (G : Matrix (Fin n) (Fin n) ℂ) (hle : H₁ ≤ H₂) :
    relMetricEndo G H₁ ≤ relMetricEndo G H₂ := by
  have hS := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  rw [Matrix.le_iff, relMetricEndo_def, relMetricEndo_def,
    show (CFC.sqrt G)⁻¹ * H₂ * (CFC.sqrt G)⁻¹ - (CFC.sqrt G)⁻¹ * H₁ * (CFC.sqrt G)⁻¹ =
      ((CFC.sqrt G)⁻¹)ᴴ * (H₂ - H₁) * (CFC.sqrt G)⁻¹ by
      rw [hS.inv.eq, Matrix.mul_sub, Matrix.sub_mul]]
  exact (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same _
private lemma relMetricEndo_add_smul (G H₁ H₂ : Matrix (Fin n) (Fin n) ℂ) (a b : ℝ) :
    relMetricEndo G (a • H₁ + b • H₂) = a • relMetricEndo G H₁ + b • relMetricEndo G H₂ := by
  simp only [relMetricEndo_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
/-- Antitonicity of `Matrix.invTrace` on `{A | A.PosDef}`. -/
theorem PosDef.invTrace_anti (hA : A.PosDef) (hAB : A ≤ B) : B.invTrace ≤ A.invTrace :=
  re_trace_le_of_le (hA.inv_le_inv hAB)
/-- Convexity of `Matrix.invTrace` on `{A | A.PosDef}`. -/
theorem convexOn_invTrace : ConvexOn ℝ {A : Matrix (Fin n) (Fin n) ℂ | A.PosDef} Matrix.invTrace :=
  ⟨TauCeti.convex_setOfPred_posDef, fun _ hA _ hB _ _ ha hb hab ↦ by
    simpa only [invTrace_def, trace_add, trace_smul, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul, smul_eq_mul] using
      re_trace_le_of_le (convexOn_posDef_inv.2 hA hB ha hb hab)⟩
/-- Antitonicity of `H ↦ Matrix.relInvTrace G H` on `{H | H.PosDef}`. -/
theorem antitoneOn_relInvTrace (hG : G.PosDef) :
    AntitoneOn (Matrix.relInvTrace G) {H | H.PosDef} := fun _ hH₁ _ hH₂ hle ↦ by
  rw [hG.relInvTrace_eq_invTrace_relMetricEndo hH₁, hG.relInvTrace_eq_invTrace_relMetricEndo hH₂]
  exact (hG.posDef_relMetricEndo hH₁).invTrace_anti (relMetricEndo_mono G hle)
/-- Convexity of `H ↦ Matrix.relInvTrace G H` on `{H | H.PosDef}`. -/
theorem convexOn_relInvTrace (hG : G.PosDef) : ConvexOn ℝ {H | H.PosDef} (Matrix.relInvTrace G) :=
  ⟨TauCeti.convex_setOfPred_posDef, fun H₁ hH₁ H₂ hH₂ a b ha hb hab ↦ by
    rw [hG.relInvTrace_eq_invTrace_relMetricEndo
        (TauCeti.convex_setOfPred_posDef hH₁ hH₂ ha hb hab),
      hG.relInvTrace_eq_invTrace_relMetricEndo hH₁,
      hG.relInvTrace_eq_invTrace_relMetricEndo hH₂, relMetricEndo_add_smul]
    exact convexOn_invTrace.2 (hG.posDef_relMetricEndo hH₁) (hG.posDef_relMetricEndo hH₂)
      ha hb hab⟩

/-! ### Section 3: Subspace Restriction, Variational Formula, and Schur--Horn Inequalities -/
section SubspaceAndSchurHorn
variable {k : ℕ}
private lemma re_trace_conj_le_re_trace (hM : M.PosSemidef) {W : Matrix (Fin n) (Fin k) ℂ}
    (hW : Wᴴ * W = 1) : Complex.re (Wᴴ * M * W).trace ≤ Complex.re M.trace := by
  have hWW : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by
    rw [show W * Wᴴ * (W * Wᴴ) = W * (Wᴴ * W) * Wᴴ by simp only [Matrix.mul_assoc], hW,
      Matrix.mul_one]
  have hid : (1 - W * Wᴴ)ᴴ * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_one, hWW]; abel
  have hSM := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have htr := posSemidef_re_trace_nonneg
    ((hid ▸ posSemidef_conjTranspose_mul_self (1 - W * Wᴴ)).conjTranspose_mul_mul_same
      (CFC.sqrt M))
  have htr_eq : ((CFC.sqrt M)ᴴ * (1 - W * Wᴴ) * CFC.sqrt M).trace =
      M.trace - (Wᴴ * M * W).trace := by
    rw [hSM.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self M hM.nonneg, trace_sub]; congr 1
    rw [trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self M hM.nonneg,
      ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  rwa [htr_eq, Complex.sub_re, sub_nonneg] at htr
/-- Subspace restriction: isometric compression (`Vᴴ * V = 1`) does not increase `relInvTrace`. -/
theorem PosDef.relInvTrace_conjTranspose_mul_mul_le (hG : G.PosDef) (hH : H.PosDef)
    {V : Matrix (Fin n) (Fin k) ℂ} (hV : Vᴴ * V = 1) :
    Matrix.relInvTrace (Vᴴ * G * V) (Vᴴ * H * V) ≤ Matrix.relInvTrace G H := by
  have hGV := posDef_conjTranspose_mul_mul_of_isometry hG hV
  have hHV := posDef_conjTranspose_mul_mul_of_isometry hH hV
  have hA := hG.posDef_relMetricEndo hH; set SG := CFC.sqrt G; set SGV := CFC.sqrt (Vᴴ * G * V)
  have hSG : SG.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hSGV : SGV.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Vᴴ * G * V))).isHermitian
  let _ : Invertible SG := (hG.isStrictlyPositive.isUnit_cfcSqrt G).invertible
  let _ : Invertible SGV := (hGV.isStrictlyPositive.isUnit_cfcSqrt (Vᴴ * G * V)).invertible
  let W : Matrix (Fin n) (Fin k) ℂ := SG * V * SGV⁻¹
  have hW : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_mul, hSG.eq, hSGV.inv.eq]
    rw [show SGV⁻¹ * (Vᴴ * SG) * (SG * V * SGV⁻¹) = SGV⁻¹ * (Vᴴ * (SG * SG) * V) * SGV⁻¹ by
        simp only [Matrix.mul_assoc], CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg,
      show Vᴴ * G * V = SGV * SGV from (CFC.sqrt_mul_sqrt_self _ hGV.posSemidef.nonneg).symm,
      show SGV⁻¹ * (SGV * SGV) * SGV⁻¹ = (SGV⁻¹ * SGV) * (SGV * SGV⁻¹) by
        simp only [Matrix.mul_assoc],
      Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  have hrelV : relMetricEndo (Vᴴ * G * V) (Vᴴ * H * V) = Wᴴ * relMetricEndo G H * W := by
    simp only [W, relMetricEndo_def, conjTranspose_mul, hSG.eq, hSGV.inv.eq]
    rw [show SGV⁻¹ * (Vᴴ * SG) * ((CFC.sqrt G)⁻¹ * H * (CFC.sqrt G)⁻¹) * (SG * V * SGV⁻¹) =
        SGV⁻¹ * (Vᴴ * ((SG * SG⁻¹) * H * (SG⁻¹ * SG)) * V) * SGV⁻¹ by
        simp only [SG, Matrix.mul_assoc],
      Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul, Matrix.mul_one]
  rw [hGV.relInvTrace_eq_invTrace_relMetricEndo hHV,
    hG.relInvTrace_eq_invTrace_relMetricEndo hH, invTrace_def, invTrace_def, hrelV]
  exact (re_trace_le_of_le (conjTranspose_mul_mul_inv_le hA hW)).trans
    (re_trace_conj_le_re_trace hA.inv.posSemidef hW)

private lemma re_inner_inv_eq_sum (hA : A.PosDef) (u : EuclideanSpace ℂ (Fin n)) :
    Complex.re ⟪u, A⁻¹.toEuclideanLin u⟫_ℂ =
      ∑ i : Fin n, ‖⟪hA.isHermitian.eigenvectorBasis i, u⟫_ℂ‖ ^ 2 *
        (hA.isHermitian.eigenvalues i)⁻¹ := by
  let b := hA.isHermitian.eigenvectorBasis; let _ : Invertible A := hA.isUnit.invertible
  have hMb : ∀ i, A⁻¹.toEuclideanLin (b i) =
      ((hA.isHermitian.eigenvalues i)⁻¹ : ℂ) • b i := fun i ↦ by
    have h1 := congrArg ((hA.isHermitian.eigenvalues i : ℂ)⁻¹ • A⁻¹ *ᵥ ·)
      (hA.isHermitian.mulVec_eigenvectorBasis i)
    rw [mulVec_mulVec, Matrix.inv_mul_of_invertible, one_mulVec, Matrix.mulVec_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hA.eigenvalues_pos i).ne'), one_smul] at h1
    ext j; simpa [b, Complex.ofReal_inv] using congrFun h1.symm j
  have hMu : A⁻¹.toEuclideanLin u =
      ∑ i : Fin n, (⟪b i, u⟫_ℂ * ((hA.isHermitian.eigenvalues i)⁻¹ : ℂ)) • b i := by
    conv_lhs => rw [← b.sum_repr' u]
    rw [map_sum]; exact sum_congr rfl fun i _ ↦ by rw [map_smul, hMb i, smul_smul]
  rw [hMu, inner_sum, Complex.re_sum]; exact sum_congr rfl fun i _ ↦ by
    rw [inner_smul_right, ← inner_conj_symm u (b i),
      show ⟪b i, u⟫_ℂ * ((hA.isHermitian.eigenvalues i)⁻¹ : ℂ) * (starRingEnd ℂ) ⟪b i, u⟫_ℂ =
          ((‖⟪b i, u⟫_ℂ‖ ^ 2 * (hA.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ) by
        rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, mul_right_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow], Complex.ofReal_re]

private lemma variational_maxPartialInvTrace [NeZero n] (hA : A.PosDef) :
    (∀ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 →
      A.invTrace - Complex.re ⟪u, A⁻¹.toEuclideanLin u⟫_ℂ ≤
        TauCeti.maxPartialInvTrace hA.isHermitian.eigenvalues) ∧
    (∃ u : EuclideanSpace ℂ (Fin n), ‖u‖ = 1 ∧
      A.invTrace - Complex.re ⟪u, A⁻¹.toEuclideanLin u⟫_ℂ =
        TauCeti.maxPartialInvTrace hA.isHermitian.eigenvalues) := by
  let b := hA.isHermitian.eigenvectorBasis; refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hw : ∑ i : Fin n, ‖⟪b i, u⟫_ℂ‖ ^ 2 = 1 := by
      simpa only [hu, one_pow] using b.sum_sq_norm_inner_right u
    rw [re_inner_inv_eq_sum hA u, show A.invTrace = ∑ i : Fin n, ‖⟪b i, u⟫_ℂ‖ ^ 2 * A.invTrace by
      rw [← sum_mul, hw, one_mul], ← sum_sub_distrib]
    exact (sum_le_sum (g := fun i ↦ ‖⟪b i, u⟫_ℂ‖ ^ 2 *
        TauCeti.maxPartialInvTrace hA.isHermitian.eigenvalues) fun i _ ↦ by
      rw [← mul_sub, hA.invTrace_eq_spectral,
        ← TauCeti.partialInvTrace_add_inv hA.isHermitian.eigenvalues i, add_sub_cancel_right]
      exact mul_le_mul_of_nonneg_left (TauCeti.partialInvTrace_le_maxPartialInvTrace _ i)
        (sq_nonneg _)).trans_eq (by rw [← sum_mul, hw, one_mul])
  · obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' univ_nonempty
      (TauCeti.partialInvTrace hA.isHermitian.eigenvalues)
    refine ⟨b k, b.orthonormal.1 k, ?_⟩
    rw [re_inner_inv_eq_sum hA (b k), sum_eq_single k (fun i _ hik ↦ by
        rw [b.orthonormal.2 hik, norm_zero, zero_pow two_ne_zero, zero_mul])
      (fun h ↦ absurd (mem_univ k) h), inner_self_eq_norm_sq_to_K, b.orthonormal.1 k]
    simp [hA.invTrace_eq_spectral, ← TauCeti.partialInvTrace_add_inv hA.isHermitian.eigenvalues k,
      TauCeti.maxPartialInvTrace_def, hk]

private lemma re_trace_sub_re_inner_mono (h : M₁ ≤ M₂) {u : EuclideanSpace ℂ (Fin n)}
    (hu : ‖u‖ = 1) :
    Complex.re M₁.trace - Complex.re ⟪u, M₁.toEuclideanLin u⟫_ℂ ≤
      Complex.re M₂.trace - Complex.re ⟪u, M₂.toEuclideanLin u⟫_ℂ := by
  let W : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ u.ofLp i
  have hW : Wᴴ * W = 1 := by
    ext i j; fin_cases i; fin_cases j
    simpa only [W, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm] using
      (by rw [inner_self_eq_norm_sq_to_K, hu]; simp : ⟪u, u⟫_ℂ = 1)
  have hle := re_trace_conj_le_re_trace (Matrix.le_iff.mp h) hW
  rw [show (Wᴴ * (M₂ - M₁) * W).trace = ⟪u, (M₂ - M₁).toEuclideanLin u⟫_ℂ by
      simp only [W, Matrix.trace, Matrix.diag_apply, univ_unique, Fin.default_eq_zero,
        sum_singleton, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, PiLp.inner_apply,
        toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply, RCLike.star_def, sum_mul]
      rw [sum_comm]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring,
    trace_sub, show (M₂ - M₁).toEuclideanLin u = M₂.toEuclideanLin u - M₁.toEuclideanLin u by
      ext i; simp [toLpLin_apply], inner_sub_right, Complex.sub_re, Complex.sub_re] at hle
  linarith
/-- Antitonicity of `Matrix.relMaxPartialInvTrace` in its second argument `H`. -/
theorem relMaxPartialInvTrace_anti [NeZero n] (hG : G.PosDef) (hH₁ : H₁.PosDef)
    (hH₂ : H₂.PosDef) (hle : H₁ ≤ H₂) :
    relMaxPartialInvTrace hG hH₂ ≤ relMaxPartialInvTrace hG hH₁ := by
  obtain ⟨u, hu, heq⟩ := (variational_maxPartialInvTrace (hG.posDef_relMetricEndo hH₂)).2
  rw [relMaxPartialInvTrace_def, relMaxPartialInvTrace_def, ← heq]
  exact (re_trace_sub_re_inner_mono
      ((hG.posDef_relMetricEndo hH₁).inv_le_inv (relMetricEndo_mono G hle)) hu).trans
    ((variational_maxPartialInvTrace (hG.posDef_relMetricEndo hH₁)).1 u hu)
/-- Convexity of `Matrix.relMaxPartialInvTrace` in its second argument `H`. -/
theorem relMaxPartialInvTrace_convex_comb [NeZero n] (hG : G.PosDef) (hH₁ : H₁.PosDef)
    (hH₂ : H₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    relMaxPartialInvTrace hG (TauCeti.convex_setOfPred_posDef hH₁ hH₂ ha hb hab) ≤
      a * relMaxPartialInvTrace hG hH₁ + b * relMaxPartialInvTrace hG hH₂ := by
  obtain ⟨u, hu, heq⟩ := (variational_maxPartialInvTrace
    (hG.posDef_relMetricEndo (TauCeti.convex_setOfPred_posDef hH₁ hH₂ ha hb hab))).2
  rw [relMaxPartialInvTrace_def, relMaxPartialInvTrace_def, relMaxPartialInvTrace_def, ← heq]
  have hmono := re_trace_sub_re_inner_mono (relMetricEndo_add_smul G H₁ H₂ a b ▸
    convexOn_posDef_inv.2 (hG.posDef_relMetricEndo hH₁) (hG.posDef_relMetricEndo hH₂) ha hb hab) hu
  rw [trace_add, trace_smul, trace_smul,
    show (a • (relMetricEndo G H₁)⁻¹ + b • (relMetricEndo G H₂)⁻¹).toEuclideanLin u =
      (a : ℂ) • (relMetricEndo G H₁)⁻¹.toEuclideanLin u +
        (b : ℂ) • (relMetricEndo G H₂)⁻¹.toEuclideanLin u by
      ext i; simp only [toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, Complex.real_smul]; rfl,
    inner_add_right, inner_smul_right, inner_smul_right, Complex.add_re, Complex.add_re,
    Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hmono
  have h1 := (variational_maxPartialInvTrace (hG.posDef_relMetricEndo hH₁)).1 u hu
  have h2 := (variational_maxPartialInvTrace (hG.posDef_relMetricEndo hH₂)).1 u hu
  rw [invTrace_def] at h1 h2 ⊢; nlinarith

private lemma symm_eigenvalues_eq_comp (hA : A.IsHermitian) :
    ∃ σ : Equiv.Perm (Fin n),
      (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin =
        hA.eigenvalues ∘ σ := by
  let hsymm := isSymmetric_toEuclideanLin_iff.mpr hA
  have hcast : ∀ {m : ℕ} (hm : m = n) (h₁ : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n)
      (h₂ : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = m) (i : Fin n),
      hsymm.eigenvalues h₁ i = hsymm.eigenvalues h₂ (finCongr hm.symm i) := by
    rintro _ rfl _ _ _; rfl
  refine ⟨(finCongr (Fintype.card_fin n).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin _)), funext fun i ↦ ?_⟩
  simp only [Function.comp_apply, Equiv.trans_apply, hA.eigenvalues_apply_equivOfCardEq]
  exact hcast (Fintype.card_fin n) finrank_euclideanSpace_fin finrank_euclideanSpace i
/-- Schur--Horn inverse-trace inequality for positive-definite matrices. -/
theorem PosDef.sum_inv_re_inner_le_invTrace (hA : A.PosDef)
    (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    ∑ k : Fin n, (Complex.re ⟪A.toEuclideanLin (e k), e k⟫_ℂ)⁻¹ ≤ A.invTrace := by
  have hsymm := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  obtain ⟨σ, hσ⟩ := symm_eigenvalues_eq_comp hA.isHermitian
  have hsum_eq : ∑ i : Fin n, (hsymm.eigenvalues finrank_euclideanSpace_fin i)⁻¹ = A.invTrace := by
    rw [hA.invTrace_eq_spectral, ← TauCeti.invTrace_comp_perm _ σ, TauCeti.invTrace_def, hσ]
  simpa [hsum_eq] using hsymm.sum_map_re_inner_apply_self_le_sum_map_eigenvalues
    finrank_euclideanSpace_fin e (convexOn_zpow (-1))
    fun i ↦ by rw [hσ]; exact hA.eigenvalues_pos (σ i)
/-- Schur--Horn partial inverse-trace inequality for positive-definite matrices. -/
theorem PosDef.partialInvTrace_re_inner_le_maxPartialInvTrace [NeZero n] (hA : A.PosDef)
    (e : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (k : Fin n) :
    TauCeti.partialInvTrace (fun j ↦ Complex.re ⟪A.toEuclideanLin (e j), e j⟫_ℂ) k ≤
      TauCeti.maxPartialInvTrace hA.isHermitian.eigenvalues := by
  have hsymm := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  obtain ⟨σ₀, hσ₀⟩ := symm_eigenvalues_eq_comp hA.isHermitian
  refine (convexHull_min (s := Set.range fun σ : Equiv.Perm (Fin n) ↦
      hsymm.eigenvalues finrank_euclideanSpace_fin ∘ σ)
    (t := {x : Fin n → ℝ | (∀ i, 0 < x i) ∧
      TauCeti.partialInvTrace x k ≤ TauCeti.maxPartialInvTrace hA.isHermitian.eigenvalues})
    (by rintro _ ⟨σ, rfl⟩; dsimp only; rw [hσ₀]; refine ⟨fun i ↦ hA.eigenvalues_pos _, ?_⟩
        rw [show (hA.isHermitian.eigenvalues ∘ σ₀) ∘ σ =
          hA.isHermitian.eigenvalues ∘ (σ.trans σ₀) from rfl, TauCeti.partialInvTrace_comp_perm]
        exact TauCeti.partialInvTrace_le_maxPartialInvTrace _ _)
    (fun x hx y hy a b ha hb hab ↦ ⟨fun i ↦ by
        rcases eq_or_lt_of_le ha with rfl | ha0
        · simpa [show b = 1 by linarith] using hy.1 i
        · exact add_pos_of_pos_of_nonneg (mul_pos ha0 (hx.1 i)) (mul_nonneg hb (hy.1 i).le), by
      refine ((?_) : TauCeti.partialInvTrace (a • x + b • y) k ≤
          a * TauCeti.partialInvTrace x k + b * TauCeti.partialInvTrace y k).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)).trans_eq (by rw [← add_mul, hab, one_mul]))
      simp only [TauCeti.partialInvTrace_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
        ← sum_add_distrib]
      exact sum_le_sum fun i _ ↦ by
        simpa [zpow_neg_one, smul_eq_mul] using (convexOn_zpow (-1)).2 (hx.1 i) (hy.1 i) ha hb hab⟩)
    (hsymm.re_inner_apply_self_mem_convexHull_eigenvalues_comp_perm
      finrank_euclideanSpace_fin e)).2

end SubspaceAndSchurHorn

/-! ### Section 4: First and Second Directional Derivatives (Andrews--Gerhardt Formulas) -/

section DirectionalDerivatives

/-- First directional derivative of `Matrix.invTraceDetOp b` at `M` in direction `B`. -/
def invTraceDetFirstDeriv (b : ℝ) (M B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  -Complex.re (M⁻¹ * B * M⁻¹).trace - b / Complex.re M.det * Complex.re (M⁻¹ * B).trace
/-- Second directional derivative of `Matrix.invTraceDetOp b` at `M` in direction `B`. -/
def invTraceDetSecondDeriv (b : ℝ) (M B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  2 * Complex.re (M⁻¹ * B * M⁻¹ * B * M⁻¹).trace + b / Complex.re M.det *
    ((Complex.re (M⁻¹ * B).trace) ^ 2 + Complex.re (M⁻¹ * B * M⁻¹ * B).trace)
lemma invTraceDetFirstDeriv_def (b : ℝ) (M B : Matrix (Fin n) (Fin n) ℂ) :
    invTraceDetFirstDeriv b M B = -Complex.re (M⁻¹ * B * M⁻¹).trace -
      b / Complex.re M.det * Complex.re (M⁻¹ * B).trace := by rfl
lemma invTraceDetSecondDeriv_def (b : ℝ) (M B : Matrix (Fin n) (Fin n) ℂ) :
    invTraceDetSecondDeriv b M B = 2 * Complex.re (M⁻¹ * B * M⁻¹ * B * M⁻¹).trace +
      b / Complex.re M.det * ((Complex.re (M⁻¹ * B).trace) ^ 2 +
        Complex.re (M⁻¹ * B * M⁻¹ * B).trace) := by rfl

private lemma isHermitian_add_real_smul (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    (A + (t : ℂ) • B).IsHermitian := by
  rw [show (t : ℂ) • B = t • B by ext i j; simp [Complex.real_smul]]
  exact hA.add (hB.smul (by simp [IsSelfAdjoint]))
private lemma hasDerivAt_div_re_det (b : ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) {t : ℝ}
    (hM : (A + (t : ℂ) • B).PosDef) :
    HasDerivAt (fun s : ℝ ↦ b / Complex.re (A + (s : ℂ) • B).det)
      (-(b / Complex.re (A + (t : ℂ) • B).det *
        Complex.re ((A + (t : ℂ) • B)⁻¹ * B).trace)) t := by
  let _ : Invertible (A + (t : ℂ) • B) := hM.isUnit.invertible
  have hfac : ∀ s : ℝ, (A + (s : ℂ) • B).det = (A + (t : ℂ) • B).det *
      (1 + ((s - t : ℝ) : ℂ) • ((A + (t : ℂ) • B)⁻¹ * B)).det := fun s ↦ by
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, Matrix.one_mul, Complex.ofReal_sub, sub_smul]; congr 1; abel
  have h2 : HasDerivAt (fun s : ℝ ↦ ((s - t : ℝ) : ℂ)) 1 t := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, id] using!
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).sub_const t)
  have hdet : HasDerivAt (fun s : ℝ ↦ (A + (s : ℂ) • B).det)
      ((A + (t : ℂ) • B).det * ((A + (t : ℂ) • B)⁻¹ * B).trace) t := by
    simpa only [Function.comp_def, ← hfac, smul_eq_mul, one_mul] using!
      ((hasDerivAt_det_one_add_smul ((A + (t : ℂ) • B)⁻¹ * B)).scomp_of_eq t h2
        (by simp)).const_mul (A + (t : ℂ) • B).det
  have hdet_re : HasDerivAt (fun s : ℝ ↦ Complex.re (A + (s : ℂ) • B).det)
      (Complex.re (A + (t : ℂ) • B).det * Complex.re ((A + (t : ℂ) • B)⁻¹ * B).trace) t := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.mul_re,
      (isHermitian_add_real_smul hA hB t).im_det_eq_zero, zero_mul, sub_zero] using!
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdet
  simpa only [div_eq_mul_inv] using! ((hdet_re.inv hM.re_det_pos.ne').const_mul b).congr_deriv (by
    have hne := hM.re_det_pos.ne'; field_simp [hne])

section L2DerivHelpers
open scoped Matrix.Norms.L2Operator
private local instance : NormedAlgebra ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private lemma hasDerivAt_inv_add_smul {t : ℝ} (hM : (A + (t : ℂ) • B).PosDef) :
    HasDerivAt (fun s : ℝ ↦ (A + (s : ℂ) • B)⁻¹)
      (-((A + (t : ℂ) • B)⁻¹ * B * (A + (t : ℂ) • B)⁻¹)) t := by
  obtain ⟨u, hu⟩ := hM.isUnit
  have hd : HasDerivAt (fun s : ℝ ↦ A + (s : ℂ) • B) B t := by
    rw [show (fun s : ℝ ↦ A + (s : ℂ) • B) = fun s : ℝ ↦ A + s • B from
      funext fun s ↦ by ext i j; simp [Complex.real_smul]]
    simpa only [one_smul] using! ((hasDerivAt_id t).smul_const B).const_add A
  simpa [Matrix.nonsing_inv_eq_ringInverse, hu, ContinuousLinearMap.mulLeftRight_apply] using!
    (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hd hu
private lemma hasDerivAt_re_trace_mul {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' C : Matrix (Fin n) (Fin n) ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ Complex.re (f s * C).trace) (Complex.re (f' * C).trace) t :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix (Fin n) (Fin n) ℂ ↦ Complex.re (M * C).trace
      map_add' := fun X Y ↦ by rw [Matrix.add_mul, trace_add, Complex.add_re]
      map_smul' := fun r X ↦ by
        rw [Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
          RingHom.id_apply, smul_eq_mul] } |>.hasFDerivAt.comp_hasDerivAt t hf
/-- Exact first directional derivative of `t ↦ (A + t • B).invTraceDetOp b`. -/
theorem PosDef.hasDerivAt_invTraceDetOp_add_smul (b : ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {t : ℝ} (hM : (A + (t : ℂ) • B).PosDef) :
    HasDerivAt (fun s : ℝ ↦ (A + (s : ℂ) • B).invTraceDetOp b)
      (invTraceDetFirstDeriv b (A + (t : ℂ) • B) B) t := by
  have htr : HasDerivAt (fun s : ℝ ↦ Complex.re (A + (s : ℂ) • B)⁻¹.trace)
      (-Complex.re ((A + (t : ℂ) • B)⁻¹ * B * (A + (t : ℂ) • B)⁻¹).trace) t := by
    simpa only [Matrix.mul_one, Matrix.neg_mul, trace_neg, Complex.neg_re] using!
      hasDerivAt_re_trace_mul (C := 1) (hasDerivAt_inv_add_smul hM)
  simpa only [Pi.add_apply, invTraceDetOp_def, invTraceDetFirstDeriv_def, sub_eq_add_neg] using!
    htr.add (hasDerivAt_div_re_det b hA hB hM)
/-- Exact derivative of `invTraceDetFirstDeriv` along `t ↦ A + t • B`. -/
theorem PosDef.hasDerivAt_invTraceDetFirstDeriv_add_smul (b : ℝ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {t : ℝ} (hM : (A + (t : ℂ) • B).PosDef) :
    HasDerivAt (fun s : ℝ ↦ invTraceDetFirstDeriv b (A + (s : ℂ) • B) B)
      (invTraceDetSecondDeriv b (A + (t : ℂ) • B) B) t := by
  have hR := hasDerivAt_inv_add_smul hM
  have htr1 : HasDerivAt (fun s : ℝ ↦ -Complex.re ((A + (s : ℂ) • B)⁻¹ * B *
        (A + (s : ℂ) • B)⁻¹).trace)
      (2 * Complex.re ((A + (t : ℂ) • B)⁻¹ * B * (A + (t : ℂ) • B)⁻¹ * B *
        (A + (t : ℂ) • B)⁻¹).trace) t := by
    have h := (hasDerivAt_re_trace_mul (C := 1) ((hR.mul_const B).mul hR)).neg
    simpa only [Pi.neg_apply, Pi.mul_apply, Matrix.mul_one] using! h.congr_deriv (by
      simp only [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, trace_add, trace_neg,
        Complex.add_re, Complex.neg_re, Matrix.mul_assoc]; ring)
  have htrRB : HasDerivAt (fun s : ℝ ↦ Complex.re ((A + (s : ℂ) • B)⁻¹ * B).trace)
      (-Complex.re ((A + (t : ℂ) • B)⁻¹ * B * (A + (t : ℂ) • B)⁻¹ * B).trace) t := by
    simpa only [Matrix.neg_mul, trace_neg, Complex.neg_re] using!
      hasDerivAt_re_trace_mul (C := B) hR
  simpa only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, invTraceDetFirstDeriv_def,
    sub_eq_add_neg] using!
    (htr1.add (((hasDerivAt_div_re_det b hA hB hM).mul htrRB).neg)).congr_deriv
      (by rw [invTraceDetSecondDeriv_def]; ring)
/-- Genuine second derivative of `t ↦ (A + t • B).invTraceDetOp b` at `t = 0`. -/
theorem PosDef.hasDerivAt_deriv_invTraceDetOp_add_smul (b : ℝ) (hA : A.PosDef)
    (hB : B.IsHermitian) :
    HasDerivAt (deriv (fun s : ℝ ↦ (A + (s : ℂ) • B).invTraceDetOp b))
      (invTraceDetSecondDeriv b A B) 0 := by
  have h0 : (A + ((0 : ℝ) : ℂ) • B).PosDef := by simpa using hA
  have hcont : Continuous (fun s : ℝ ↦ (⟨A + (s : ℂ) • B,
      isHermitian_iff_isSelfAdjoint.mp (isHermitian_add_real_smul hA.isHermitian hB s)⟩ :
      selfAdjoint (Matrix (Fin n) (Fin n) ℂ))) :=
    Continuous.subtype_mk (by
      rw [show (fun s : ℝ ↦ A + (s : ℂ) • B) = fun s : ℝ ↦ A + s • B from
        funext fun s ↦ by ext i j; simp [Complex.real_smul]]; fun_prop) _
  have hev : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ (A + (u : ℂ) • B).invTraceDetOp b) s) =ᶠ[nhds 0]
      (fun s : ℝ ↦ invTraceDetFirstDeriv b (A + (s : ℂ) • B) B) := by
    filter_upwards [(Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hcont).mem_nhds h0]
      with s hs
    exact (PosDef.hasDerivAt_invTraceDetOp_add_smul b hA.isHermitian hB hs).deriv
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using
    (PosDef.hasDerivAt_invTraceDetFirstDeriv_add_smul b hA.isHermitian hB h0).congr_of_eventuallyEq
      hev
end L2DerivHelpers

private lemma isHermitian_diag_norm_sq (hB : B.IsHermitian) (i : Fin n) :
    ‖B i i‖ ^ 2 = (B i i).re ^ 2 := by
  have him : (B i i).im = 0 := by
    simpa [conjTranspose_apply] using Complex.conj_eq_iff_im.mp (congrFun (congrFun hB.eq i) i)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, mul_zero, add_zero, sq]
/-- Andrews--Gerhardt first directional derivative identity at a positive diagonal matrix. -/
theorem invTraceDetFirstDeriv_diagonal (b : ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    invTraceDetFirstDeriv b (diagonal (fun i ↦ (lam i : ℂ))) B =
      ∑ i : Fin n, (B i i).re * TauCeti.invTraceDetPartial b lam i := by
  have hDinv := diag_inv_eq hlam
  rw [invTraceDetFirstDeriv_def, re_det_diagonal,
    show Complex.re ((diagonal (fun i ↦ (lam i : ℂ)))⁻¹ * B *
        (diagonal (fun i ↦ (lam i : ℂ)))⁻¹).trace =
        ∑ i : Fin n, (B i i).re * (lam i)⁻¹ ^ 2 by
      simp only [hDinv, Matrix.trace, Matrix.diag_apply, mul_diagonal, diagonal_mul, Complex.re_sum]
      exact sum_congr rfl fun i _ ↦ by
        rw [show ((lam i)⁻¹ : ℂ) * B i i * ((lam i)⁻¹ : ℂ) = (((lam i)⁻¹ ^ 2 : ℝ) : ℂ) * B i i by
          push_cast; ring, Complex.re_ofReal_mul, mul_comm],
    show Complex.re ((diagonal (fun i ↦ (lam i : ℂ)))⁻¹ * B).trace =
        ∑ i : Fin n, (B i i).re / lam i by
      simp only [hDinv, Matrix.trace, Matrix.diag_apply, diagonal_mul, Complex.re_sum]
      exact sum_congr rfl fun i _ ↦ by
        rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm],
    mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [TauCeti.invTraceDetPartial_def]; ring

private lemma diag_second_traces {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hB : B.IsHermitian) :
    let D : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (lam i : ℂ))
    Complex.re (D⁻¹ * B * D⁻¹ * B * D⁻¹).trace =
        ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 / ((lam i) ^ 2 * lam j) ∧
      Complex.re (D⁻¹ * B * D⁻¹ * B).trace =
        ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 / (lam i * lam j) ∧
      Complex.re (D⁻¹ * B).trace = ∑ i : Fin n, (B i i).re / lam i := by
  intro D; have hDinv : D⁻¹ = diagonal (fun i ↦ ((lam i)⁻¹ : ℂ)) := diag_inv_eq hlam
  have hDB2 : ∀ i, (D⁻¹ * B * D⁻¹ * B) i i =
      ∑ j : Fin n, ((‖B i j‖ ^ 2 / (lam i * lam j) : ℝ) : ℂ) := fun i ↦ by
    rw [Matrix.mul_assoc (D⁻¹ * B), Matrix.mul_apply]; refine sum_congr rfl fun j _ ↦ ?_
    rw [hDinv, diagonal_mul, diagonal_mul, show ((lam i)⁻¹ : ℂ) * B i j *
        (((lam j)⁻¹ : ℂ) * B j i) = (B i j * B j i) * (((lam i)⁻¹ : ℂ) * ((lam j)⁻¹ : ℂ)) by ring,
      show B i j * B j i = ((‖B i j‖ ^ 2 : ℝ) : ℂ) by
        rw [show B j i = (starRingEnd ℂ) (B i j) by
          simpa [conjTranspose_apply] using (congrFun (congrFun hB.eq j) i).symm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]; refine sum_congr rfl fun i _ ↦ ?_
    rw [hDinv, mul_diagonal, ← hDinv, hDB2 i, sum_mul, Complex.re_sum]
    exact sum_congr rfl fun j _ ↦ by
      rw [show ((‖B i j‖ ^ 2 / (lam i * lam j) : ℝ) : ℂ) * ((lam i)⁻¹ : ℂ) =
        ((‖B i j‖ ^ 2 / ((lam i) ^ 2 * lam j) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  · simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact sum_congr rfl fun i _ ↦ by
      rw [hDB2 i, Complex.re_sum]; exact sum_congr rfl fun j _ ↦ Complex.ofReal_re _
  · simp only [Matrix.trace, Matrix.diag_apply, hDinv, diagonal_mul, Complex.re_sum]
    exact sum_congr rfl fun i _ ↦ by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, div_eq_mul_inv, mul_comm]
/-- Andrews--Gerhardt second directional derivative expansion at a positive diagonal matrix. -/
theorem invTraceDetSecondDeriv_diagonal (b : ℝ) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (hB : B.IsHermitian) :
    invTraceDetSecondDeriv b (diagonal (fun i ↦ (lam i : ℂ))) B =
      (∑ i : Fin n, ∑ r : Fin n,
          (B i i).re * (B r r).re * TauCeti.invTraceDetHessian b lam i r) +
        ∑ i : Fin n, ∑ j ∈ univ.erase i,
          ‖B i j‖ ^ 2 * TauCeti.invTraceDetDivDiff b lam i j := by
  obtain ⟨h1, h2, h3⟩ := diag_second_traces hlam hB
  have hsplit : ∀ f : Fin n → Fin n → ℝ, ∑ i : Fin n, ∑ j ∈ univ.erase i, f i j =
      (∑ i : Fin n, ∑ j : Fin n, f i j) - ∑ i : Fin n, f i i := fun f ↦ by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ sum_erase_eq_sub (mem_univ i)
  have hswap : ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 / (lam i * (lam j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 / ((lam i) ^ 2 * lam j) := by
    rw [sum_comm]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
      rw [show B j i = (starRingEnd ℂ) (B i j) by
        simpa [conjTranspose_apply] using (congrFun (congrFun hB.eq j) i).symm,
        Complex.norm_conj, mul_comm]
  have hhess : ∑ i : Fin n, ∑ r : Fin n,
        (B i i).re * (B r r).re * TauCeti.invTraceDetHessian b lam i r =
      2 * (∑ i : Fin n, (B i i).re ^ 2 / (lam i) ^ 3) + b / TauCeti.eigenProd lam *
        ((∑ i : Fin n, (B i i).re / lam i) ^ 2 + ∑ i : Fin n, (B i i).re ^ 2 / (lam i) ^ 2) := by
    have hterm : ∀ i r : Fin n, (B i i).re * (B r r).re * TauCeti.invTraceDetHessian b lam i r =
        2 * (if i = r then (B i i).re ^ 2 / (lam i) ^ 3 else 0) +
        b / TauCeti.eigenProd lam * ((B i i).re / lam i * ((B r r).re / lam r)) +
        b / TauCeti.eigenProd lam * (if i = r then (B i i).re ^ 2 / (lam i) ^ 2 else 0) :=
      fun i r ↦ by
        rw [TauCeti.invTraceDetHessian_def]; split_ifs with h <;> [subst h; skip] <;> ring
    simp_rw [hterm, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq, mem_univ, ite_true, ← sum_mul, ← sq]; ring
  have hoff : ∑ i : Fin n, ∑ j ∈ univ.erase i,
        ‖B i j‖ ^ 2 * TauCeti.invTraceDetDivDiff b lam i j =
      (∑ i : Fin n, ∑ j ∈ univ.erase i, ‖B i j‖ ^ 2 / ((lam i) ^ 2 * lam j)) +
      (∑ i : Fin n, ∑ j ∈ univ.erase i, ‖B i j‖ ^ 2 / (lam i * (lam j) ^ 2)) +
      b / TauCeti.eigenProd lam *
        ∑ i : Fin n, ∑ j ∈ univ.erase i, ‖B i j‖ ^ 2 / (lam i * lam j) := by
    simp_rw [show ∀ i j : Fin n, ‖B i j‖ ^ 2 * TauCeti.invTraceDetDivDiff b lam i j =
        ‖B i j‖ ^ 2 / ((lam i) ^ 2 * lam j) + ‖B i j‖ ^ 2 / (lam i * (lam j) ^ 2) +
          b / TauCeti.eigenProd lam * (‖B i j‖ ^ 2 / (lam i * lam j)) from fun i j ↦ by
        rw [TauCeti.invTraceDetDivDiff_def]
        field_simp [(hlam i).ne', (hlam j).ne', (TauCeti.eigenProd_pos hlam).ne']
        linear_combination (‖B i j‖ ^ 2 * lam j) * TauCeti.eigenCofactor_mul_self lam i +
          (‖B i j‖ ^ 2 * lam i) * TauCeti.eigenCofactor_mul_self lam j,
      sum_add_distrib, ← mul_sum]
  rw [invTraceDetSecondDeriv_def, h1, h2, h3, re_det_diagonal, hhess, hoff, hsplit, hsplit,
    hsplit, hswap]
  simp_rw [isHermitian_diag_norm_sq hB, show ∀ x : ℝ, x ^ 2 * x = x ^ 3 from fun _ ↦ by ring,
    show ∀ x : ℝ, x * x ^ 2 = x ^ 3 from fun _ ↦ by ring, ← sq]; ring
/-- Collins--Sz\'ekelyhidi strong-convexity identity at a positive diagonal matrix. -/
theorem collinsSzekelyhidi_quadForm_diagonal_eq (b : ℝ) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hB : B.IsHermitian) :
    invTraceDetSecondDeriv b (diagonal (fun i ↦ (lam i : ℂ))) B +
        ∑ i : Fin n, ∑ j : Fin n,
          ‖B i j‖ ^ 2 * (TauCeti.invTraceDetPartial b lam i / lam j) =
      (∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 / ((lam i) ^ 2 * lam j)) +
        b / TauCeti.eigenProd lam * (∑ i : Fin n, (B i i).re / lam i) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := diag_second_traces hlam hB
  rw [invTraceDetSecondDeriv_def, h1, h2, h3, re_det_diagonal]
  simp_rw [show ∀ i j : Fin n, ‖B i j‖ ^ 2 * (TauCeti.invTraceDetPartial b lam i / lam j) =
      -(‖B i j‖ ^ 2 / ((lam i) ^ 2 * lam j)) -
        b / TauCeti.eigenProd lam * (‖B i j‖ ^ 2 / (lam i * lam j)) from fun i j ↦ by
      rw [TauCeti.invTraceDetPartial_def]; ring, sum_sub_distrib, sum_neg_distrib, ← mul_sum]; ring
end DirectionalDerivatives
end Matrix

/-! ### Section 5: Positivity, Monotonicity, Convexity, Strong Convexity, and Sharpness -/
namespace TauCeti
variable {n : ℕ}
private lemma cofactor_weighted_sum_ge {K : ℝ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (hK : invTrace lam ≤ K) (v : Fin n → ℝ) :
    (1 / K) ^ (n - 1) * ∑ i : Fin n, (v i) ^ 2 ≤
      ∑ i : Fin n, (v i) ^ 2 * eigenCofactor lam i := by
  rw [mul_sum]; exact sum_le_sum fun i _ ↦ by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (inv_pow_le_eigenCofactor hlam hK i) (sq_nonneg _)
private lemma partial_mono_of_divDiff_pos {b : ℝ} {lam : Fin n → ℝ} (hlam : ∀ k, 0 < lam k)
    {i j : Fin n} (hij : lam j ≤ lam i) (hd : lam i ≠ lam j → 0 < invTraceDetDivDiff b lam i j) :
    invTraceDetPartial b lam j ≤ invTraceDetPartial b lam i := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · rw [invTraceDetPartial_def, invTraceDetPartial_def, heq]
  · have hpos := hd hlt.ne'; rw [invTraceDetDivDiff_eq_div b hlam hlt.ne'] at hpos
    have hmul := mul_pos hpos (sub_pos.mpr hlt)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hmul; linarith
/-- Positivity of $f_{-\varepsilon}(\lambda)$ on $\Gamma_K$ when
$\varepsilon < \varepsilon_1(n, K)$. -/
theorem invTraceDetOp_neg_pos [NeZero n] {K ε : ℝ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hK : invTrace lam < K)
    (hε : ε < invTraceDetConvexThreshold n K) : 0 < invTraceDetOp (-ε) lam := by
  have hKpos : 0 < K := (invTrace_pos hlam).trans hK
  have hdiv : invTraceDetConvexThreshold n K ≤ (1 / K) ^ (n - 1) :=
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpow : (1 / K) ^ (n - 1) ≤ (n : ℝ) * (1 / K) ^ (n - 1) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast NeZero.one_le)
  rw [invTraceDetOp_eq_div (-ε) hlam]
  exact div_pos (by linarith [nat_mul_inv_pow_le_elemSymmSubOne hlam hK.le]) (eigenProd_pos hlam)
/-- Negativity of first partial derivatives $\partial_i f_{-\varepsilon} < 0$ on $\Gamma_K$. -/
theorem invTraceDetPartial_neg_lt_zero [NeZero n] {K ε : ℝ} {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (hK : invTrace lam < K)
    (hε : ε < invTraceDetConvexThreshold n K) (i : Fin n) :
    invTraceDetPartial (-ε) lam i < 0 := by
  have hKpos : 0 < K := (invTrace_pos hlam).trans hK
  have hlt := hε.trans_le (div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  rw [invTraceDetPartial_eq_div (-ε) hlam i]
  exact div_neg_of_neg_of_pos (by linarith [inv_pow_le_eigenCofactor hlam hK.le i])
    (mul_pos (hlam i) (eigenProd_pos hlam))
/-- Positive off-diagonal divided difference for $b = -\varepsilon \le 0$ on $\Gamma_K$. -/
theorem invTraceDetDivDiff_neg_pos [NeZero n] {K ε : ℝ} {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 < lam k) (hK : invTrace lam < K)
    (hε : ε < invTraceDetConvexThreshold n K) (i j : Fin n) :
    0 < invTraceDetDivDiff (-ε) lam i j := by
  have hKpos : 0 < K := (invTrace_pos hlam).trans hK
  have hpow : 0 < (1 / K) ^ (n - 1) := by positivity
  have hlt := hε.trans_le (div_le_self hpow.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  rw [invTraceDetDivDiff_def]
  exact div_pos (by linarith [inv_pow_le_eigenCofactor hlam hK.le i,
    inv_pow_le_eigenCofactor hlam hK.le j])
    (mul_pos (mul_pos (hlam i) (hlam j)) (eigenProd_pos hlam))
/-- Monotonicity of first partial derivatives $\partial_i f_{-\varepsilon}$ on $\Gamma_K$. -/
theorem invTraceDetPartial_neg_mono [NeZero n] {K ε : ℝ} {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 < lam k) (hK : invTrace lam < K)
    (hε : ε < invTraceDetConvexThreshold n K) {i j : Fin n} (hij : lam j ≤ lam i) :
    invTraceDetPartial (-ε) lam j ≤ invTraceDetPartial (-ε) lam i :=
  partial_mono_of_divDiff_pos hlam hij fun _ ↦ invTraceDetDivDiff_neg_pos hlam hK hε i j
/-- Nonnegativity of the spectral Hessian quadratic form of $f_{-\varepsilon}$ on $\Gamma_K$. -/
theorem invTraceDetHessian_neg_quadForm_nonneg {K ε : ℝ} (hε0 : 0 ≤ ε)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hK : invTrace lam < K)
    (hε : ε < invTraceDetConvexThreshold n K) (w : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ r : Fin n, w i * w r * invTraceDetHessian (-ε) lam i r := by
  have hcs : (∑ i : Fin n, w i / lam i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (w i / lam i) ^ 2 := by
    simpa [card_univ, Fintype.card_fin] using
      _root_.sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin n ↦ w i / lam i)
  have hterm : ∀ i r : Fin n, w i * w r * invTraceDetHessian (-ε) lam i r =
      (if i = r then 2 * ((w i / lam i) ^ 2 * eigenCofactor lam i) / eigenProd lam else 0) +
      ((-ε * (w i / lam i * (w r / lam r))) / eigenProd lam +
        if i = r then (-ε * (w i / lam i) ^ 2) / eigenProd lam else 0) := fun i r ↦ by
    rw [invTraceDetHessian_def]; split_ifs with h
    · subst h; field_simp [(hlam i).ne', (eigenProd_pos hlam).ne']
      linear_combination (2 * w i ^ 2) * (eigenCofactor_mul_self lam i).symm
    · ring
  simp_rw [hterm, sum_add_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true, ← sum_div, ← mul_sum, ← sum_mul, ← sq]
  rw [show (2 * ∑ x : Fin n, (w x / lam x) ^ 2 * eigenCofactor lam x) / eigenProd lam +
      ((-ε * (∑ x : Fin n, w x / lam x) ^ 2) / eigenProd lam +
        (-ε * ∑ x : Fin n, (w x / lam x) ^ 2) / eigenProd lam) =
      (2 * ∑ i : Fin n, (w i / lam i) ^ 2 * eigenCofactor lam i -
        ε * (∑ i : Fin n, w i / lam i) ^ 2 -
        ε * ∑ i : Fin n, (w i / lam i) ^ 2) / eigenProd lam by ring]
  refine div_nonneg ?_ (eigenProd_pos hlam).le
  have hεmul : ε * ((n : ℝ) + 1) ≤ (1 / K) ^ (n - 1) :=
    ((lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hε).le
  have hsn : 0 ≤ ∑ i : Fin n, (w i / lam i) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith [cofactor_weighted_sum_ge hlam hK.le (fun i ↦ w i / lam i),
    mul_le_mul_of_nonneg_left hcs hε0, mul_le_mul_of_nonneg_right hεmul hsn]
private lemma neg_eps_small_delta {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (n : ℝ) * δ ^ (n - 1) ≤ ε / 2 ∧ δ ^ n = δ * δ ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let δ : ℝ := min 1 (ε / (2 * (n : ℝ))); have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ_pow := (pow_le_pow_of_le_one hδ.le (min_le_left _ _) (by omega : 1 ≤ n - 1)).trans_eq
    (pow_one δ)
  have hle : (n : ℝ) * δ ≤ ε / 2 := (mul_le_mul_of_nonneg_left
    (min_le_right 1 (ε / (2 * (n : ℝ)))) hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
  exact ⟨δ, hδ, (mul_le_mul_of_nonneg_left hδ_pow hn_pos.le).trans hle, by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]⟩
/-- Sharpness on unrestricted $\Gamma$: for $n \ge 2$ and $\varepsilon > 0$, $f_{-\varepsilon} < 0$
occurs at small positive eigenvalues. -/
theorem exists_invTraceDetOp_neg_lt_zero {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧ invTraceDetOp (-ε) lam < 0 := by
  obtain ⟨δ, hδ, hle, hsplit⟩ := neg_eps_small_delta hn hε; refine ⟨fun _ ↦ δ, fun _ ↦ hδ, ?_⟩
  simp only [invTraceDetOp_def, invTrace_def, eigenProd_def, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, prod_const]
  rw [show (n : ℝ) * δ⁻¹ + -ε / δ ^ n = ((n : ℝ) * δ ^ (n - 1) - ε) / δ ^ n by
    rw [hsplit]; field_simp [hδ.ne', (pow_pos hδ (n - 1)).ne']; ring]
  exact div_neg_of_neg_of_pos (by linarith) (pow_pos hδ n)
/-- Sharpness on unrestricted $\Gamma$: for $n \ge 2$ and $\varepsilon > 0$, $f_{-\varepsilon}$ is
not convex on the full positive orthant. -/
theorem not_convexOn_invTraceDetOp_neg {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ¬ ConvexOn ℝ {lam : Fin n → ℝ | ∀ i, 0 < lam i} (invTraceDetOp (-ε)) := by
  intro hconv; obtain ⟨δ, hδ, hle, hsplit⟩ := neg_eps_small_delta hn hε
  have hmid := @hconv.2 (fun _ ↦ δ) (fun _ ↦ hδ) (fun _ ↦ 2 * δ) (fun _ ↦ by positivity)
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) • (fun _ : Fin n ↦ δ) + (1 / 2 : ℝ) • (fun _ : Fin n ↦ 2 * δ) =
    fun _ ↦ (3 / 2 : ℝ) * δ by ext _; simp; ring] at hmid
  have heval : ∀ c : ℝ, invTraceDetOp (-ε) (fun _ : Fin n ↦ c) = (n : ℝ) / c - ε / c ^ n :=
    fun c ↦ by simp [invTraceDetOp_def, invTrace_def, eigenProd_def, div_eq_mul_inv, sub_eq_add_neg]
  rw [heval, heval, heval] at hmid; simp only [smul_eq_mul] at hmid
  have hgap : (1 / 9 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ n - 2 * (2 / 3 : ℝ) ^ n := by
    linarith [(pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_eq
      (by norm_num : (2 / 3 : ℝ) ^ 2 = 4 / 9), (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)]
  have halg : (1 / 2 : ℝ) * ((n : ℝ) / δ - ε / δ ^ n) +
      (1 / 2 : ℝ) * ((n : ℝ) / (2 * δ) - ε / (2 * δ) ^ n) -
      ((n : ℝ) / ((3 / 2 : ℝ) * δ) - ε / ((3 / 2 : ℝ) * δ) ^ n) =
      ((n : ℝ) * δ ^ (n - 1) / 12 -
        ε / 2 * (1 + (1 / 2 : ℝ) ^ n - 2 * (2 / 3 : ℝ) ^ n)) / δ ^ n := by
    rw [mul_pow, mul_pow, div_pow, div_pow, div_pow, one_pow]
    field_simp [hδ.ne', (pow_pos hδ (n - 1)).ne',
      (by positivity : (2 : ℝ) ^ n ≠ 0), (by positivity : (3 : ℝ) ^ n ≠ 0)]; rw [hsplit]; ring
  linarith [div_neg_of_neg_of_pos (by nlinarith : (n : ℝ) * δ ^ (n - 1) / 12 -
    ε / 2 * (1 + (1 / 2 : ℝ) ^ n - 2 * (2 / 3 : ℝ) ^ n) < 0) (pow_pos hδ n)]
/-- Positivity of $f_b$ on $\Gamma$ when $b \ge 0$ and $n \ge 1$. -/
theorem invTraceDetOp_pos_of_nonneg [NeZero n] {b : ℝ} (hb : 0 ≤ b) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) : 0 < invTraceDetOp b lam :=
  add_pos_of_pos_of_nonneg (invTrace_pos hlam) (div_nonneg hb (eigenProd_pos hlam).le)
/-- Negative partial derivatives of $f_b$ on $\Gamma$ when $b \ge 0$. -/
theorem invTraceDetPartial_lt_zero_of_nonneg {b : ℝ} (hb : 0 ≤ b) {lam : Fin n → ℝ}
    (hlam : ∀ j, 0 < lam j) (i : Fin n) : invTraceDetPartial b lam i < 0 := by
  rw [invTraceDetPartial_eq_div b hlam i]
  exact div_neg_of_neg_of_pos (by linarith [eigenCofactor_pos hlam i])
    (mul_pos (hlam i) (eigenProd_pos hlam))
/-- Ordered partial derivatives of $f_b$ on $\Gamma$ when $b \ge 0$. -/
theorem invTraceDetPartial_mono_of_nonneg {b : ℝ} (hb : 0 ≤ b) {lam : Fin n → ℝ}
    (hlam : ∀ k, 0 < lam k) {i j : Fin n} (hij : lam j ≤ lam i) :
    invTraceDetPartial b lam j ≤ invTraceDetPartial b lam i :=
  partial_mono_of_divDiff_pos hlam hij fun _ ↦
    div_pos (by linarith [eigenCofactor_pos hlam i, eigenCofactor_pos hlam j])
      (mul_pos (mul_pos (hlam i) (hlam j)) (eigenProd_pos hlam))

end TauCeti

namespace Matrix

variable {n : ℕ} {A B G H G₁ G₂ U : Matrix (Fin n) (Fin n) ℂ}

private lemma secondDeriv_unitary_conj (b : ℝ) (hA : A.PosDef)
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) :
    invTraceDetSecondDeriv b A B = invTraceDetSecondDeriv b (Uᴴ * A * U) (Uᴴ * B * U) := by
  have hU2 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using (Unitary.mem_iff.mp hU).2
  have hcmul : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      (Uᴴ * X * U) * (Uᴴ * Y * U) = Uᴴ * (X * Y) * U := fun X Y ↦ by
    rw [show Uᴴ * X * U * (Uᴴ * Y * U) = Uᴴ * (X * ((U * Uᴴ) * Y)) * U by
      simp [Matrix.mul_assoc], hU2, Matrix.one_mul]
  have htr : ∀ M : Matrix (Fin n) (Fin n) ℂ, (Uᴴ * M * U).trace = M.trace := fun M ↦ by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  rw [invTraceDetSecondDeriv_def, invTraceDetSecondDeriv_def, unitary_conj_det hU A,
    unitary_conj_inv hU ((isUnit_iff_isUnit_det A).mp hA.isUnit),
    hcmul, hcmul, hcmul, hcmul, htr, htr, htr]
private lemma convexOn_invTraceDetOp_of_secondDeriv_nonneg (b : ℝ)
    {S : Set (Matrix (Fin n) (Fin n) ℂ)} (hS_conv : Convex ℝ S) (hS_pos : ∀ A ∈ S, A.PosDef)
    (hS_d2 : ∀ A ∈ S, ∀ B : Matrix (Fin n) (Fin n) ℂ, B.IsHermitian →
      0 ≤ invTraceDetSecondDeriv b A B) : ConvexOn ℝ S (invTraceDetOp b) := by
  refine ⟨hS_conv, fun A₀ hA₀ A₁ hA₁ a c ha hc hac ↦ ?_⟩; obtain rfl : a = 1 - c := by linarith
  let B : Matrix (Fin n) (Fin n) ℂ := A₁ - A₀
  have hB : B.IsHermitian := (hS_pos A₁ hA₁).isHermitian.sub (hS_pos A₀ hA₀).isHermitian
  have hpath : ∀ s : ℝ, A₀ + (s : ℂ) • B = (1 - s) • A₀ + s • A₁ := fun s ↦ by
    rw [show (s : ℂ) • B = s • B by ext i j; simp [Complex.real_smul]]
    simp only [B, smul_sub, sub_smul, one_smul]; abel
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, A₀ + (s : ℂ) • B ∈ S := fun s hs ↦
    hpath s ▸ hS_conv hA₀ hA₁ (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hf' : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ (A₀ + (u : ℂ) • B).invTraceDetOp b)
        (invTraceDetFirstDeriv b (A₀ + (s : ℂ) • B) B) s := fun s hs ↦
    PosDef.hasDerivAt_invTraceDetOp_add_smul b (hS_pos A₀ hA₀).isHermitian hB (hS_pos _ (hmem s hs))
  have hconv_f := convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1)
    (fun s hs ↦ (hf' s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf' s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ (PosDef.hasDerivAt_invTraceDetFirstDeriv_add_smul b (hS_pos A₀ hA₀).isHermitian
      hB (hS_pos _ (hmem s (interior_subset hs)))).hasDerivWithinAt)
    (fun s hs ↦ hS_d2 _ (hmem s (interior_subset hs)) B hB)
  simpa only [hpath, smul_eq_mul, mul_zero, zero_add, mul_one, sub_zero, zero_smul, one_smul,
    add_zero, sub_self] using
    hconv_f.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) ha hc hac
private lemma convexOn_spectral_of_matrix (b : ℝ) {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hS : ConvexOn ℝ S (invTraceDetOp b)) {T : Set (Fin n → ℝ)}
    (hT_pos : ∀ x ∈ T, ∀ i, 0 < x i) (hmap : ∀ x, x ∈ T ↔ diagonal (fun i ↦ (x i : ℂ)) ∈ S) :
    ConvexOn ℝ T (TauCeti.invTraceDetOp b) := by
  have hcomb : ∀ (a c : ℝ) (x y : Fin n → ℝ),
      a • diagonal (fun i ↦ (x i : ℂ)) + c • diagonal (fun i ↦ (y i : ℂ)) =
        diagonal (fun i ↦ (((a • x + c • y) i : ℝ) : ℂ)) := fun a c x y ↦ by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, Complex.real_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring
  refine ⟨fun x hx y hy a c ha hc hac ↦ by
      rw [hmap, ← hcomb]; exact hS.1 ((hmap x).mp hx) ((hmap y).mp hy) ha hc hac,
    fun x hx y hy a c ha hc hac ↦ ?_⟩
  have hxy : a • x + c • y ∈ T := by
    rw [hmap, ← hcomb]; exact hS.1 ((hmap x).mp hx) ((hmap y).mp hy) ha hc hac
  have hstep := hS.2 ((hmap x).mp hx) ((hmap y).mp hy) ha hc hac
  rwa [hcomb, invTraceDetOp_diagonal b (hT_pos _ hxy), invTraceDetOp_diagonal b (hT_pos x hx),
    invTraceDetOp_diagonal b (hT_pos y hy)] at hstep

/-- Matrix convexity of $F_{-\varepsilon}$ on $\mathcal{M}_K$ for $\varepsilon < \varepsilon_1$. -/
theorem convexOn_invTraceDetOp_neg [NeZero n] {K ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < TauCeti.invTraceDetConvexThreshold n K) :
    ConvexOn ℝ {A : Matrix (Fin n) (Fin n) ℂ | A.PosDef ∧ A.invTrace < K}
      (invTraceDetOp (-ε)) := by
  refine convexOn_invTraceDetOp_of_secondDeriv_nonneg (-ε)
    (fun A hA B hB a c ha hc hac ↦ ⟨TauCeti.convex_setOfPred_posDef hA.1 hB.1 ha hc hac,
      (convexOn_invTrace.2 hA.1 hB.1 ha hc hac).trans_lt (by
        simp only [smul_eq_mul]; rcases eq_or_lt_of_le ha with rfl | ha0
        · rw [zero_mul, zero_add, show c = 1 by linarith, one_mul]; exact hB.2
        · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hA.2 ha0)
            (mul_le_mul_of_nonneg_left hB.2.le hc)).trans_eq (by rw [← add_mul, hac, one_mul]))⟩)
    (fun _ h ↦ h.1) fun A ⟨hA, hAK⟩ B hB ↦ ?_
  obtain ⟨U, hU, hdiag⟩ := hA.unitary_conj_diagonal
  rw [secondDeriv_unitary_conj (-ε) hA hU, hdiag, invTraceDetSecondDeriv_diagonal (-ε)
    hA.eigenvalues_pos (isHermitian_conjTranspose_mul_mul U hB)]
  have hAK' : TauCeti.invTrace hA.isHermitian.eigenvalues < K := hA.invTrace_eq_spectral ▸ hAK
  exact add_nonneg
    (TauCeti.invTraceDetHessian_neg_quadForm_nonneg hε0 hA.eigenvalues_pos hAK' hε _)
    (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _)
      (TauCeti.invTraceDetDivDiff_neg_pos hA.eigenvalues_pos hAK' hε i j).le)
/-- Spectral convexity of $f_{-\varepsilon}$ on $\Gamma_K$ for $\varepsilon < \varepsilon_1$. -/
theorem _root_.TauCeti.convexOn_invTraceDetOp_neg [NeZero n] {K ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < TauCeti.invTraceDetConvexThreshold n K) :
    ConvexOn ℝ {lam : Fin n → ℝ | (∀ i, 0 < lam i) ∧ TauCeti.invTrace lam < K}
      (TauCeti.invTraceDetOp (-ε)) :=
  convexOn_spectral_of_matrix (-ε) (Matrix.convexOn_invTraceDetOp_neg hε0 hε) (fun _ h ↦ h.1)
    fun x ↦ ⟨fun ⟨hx, hK⟩ ↦ ⟨posDef_diagonal_iff.mpr fun i ↦ by simpa using hx i, by
        rwa [invTrace_diagonal hx]⟩,
      fun ⟨hD, hK⟩ ↦
        have hx : ∀ i, 0 < x i := fun i ↦ by simpa using posDef_diagonal_iff.mp hD i
        ⟨hx, by rwa [invTrace_diagonal hx] at hK⟩⟩
/-- Collins--Sz\'ekelyhidi strong-convexity quadratic form inequality for $b = -\varepsilon \le 0$
on $\Gamma_K$ when $\varepsilon < \varepsilon_2(n, K)$. -/
theorem collinsSzekelyhidi_nonneg_of_neg_eps [NeZero n] {K ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < TauCeti.invTraceDetStrongConvexThreshold n K) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hK : TauCeti.invTrace lam < K) (hB : B.IsHermitian) :
    0 ≤ invTraceDetSecondDeriv (-ε) (diagonal (fun i ↦ (lam i : ℂ))) B +
      ∑ i : Fin n, ∑ j : Fin n,
        ‖B i j‖ ^ 2 * (TauCeti.invTraceDetPartial (-ε) lam i / lam j) := by
  rw [collinsSzekelyhidi_quadForm_diagonal_eq (-ε) hlam hB]
  have hdiag : ∑ i : Fin n, (B i i).re ^ 2 / (lam i) ^ 3 ≤
      ∑ i : Fin n, ∑ j : Fin n, ‖B i j‖ ^ 2 / ((lam i) ^ 2 * lam j) :=
    sum_le_sum fun i _ ↦ by
      rw [show (B i i).re ^ 2 / (lam i) ^ 3 = ‖B i i‖ ^ 2 / ((lam i) ^ 2 * lam i) by
        rw [isHermitian_diag_norm_sq hB i]; ring]
      exact single_le_sum (f := fun j ↦ ‖B i j‖ ^ 2 / ((lam i) ^ 2 * lam j))
        (fun j _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hlam j).le)) (mem_univ i)
  have hcs : (∑ i : Fin n, (B i i).re / lam i) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, ((B i i).re / lam i) ^ 2 := by
    simpa [card_univ, Fintype.card_fin] using
      _root_.sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin n ↦ (B i i).re / lam i)
  have hrew : ∑ i : Fin n, (B i i).re ^ 2 / (lam i) ^ 3 =
      (∑ i : Fin n, ((B i i).re / lam i) ^ 2 * TauCeti.eigenCofactor lam i) /
        TauCeti.eigenProd lam := by
    rw [sum_div]; exact sum_congr rfl fun i _ ↦ by
      field_simp [(hlam i).ne', (TauCeti.eigenProd_pos hlam).ne']
      linear_combination ((B i i).re ^ 2) * (TauCeti.eigenCofactor_mul_self lam i).symm
  have hεmul : ε * (n : ℝ) ≤ (1 / K) ^ (n - 1) :=
    ((lt_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos n))).mp hε).le
  have hdiv := div_nonneg (by
    nlinarith [TauCeti.cofactor_weighted_sum_ge hlam hK.le (fun i ↦ (B i i).re / lam i),
      mul_le_mul_of_nonneg_left hcs hε0, mul_le_mul_of_nonneg_right hεmul
        (sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg ((B i i).re / lam i))] :
    0 ≤ (∑ i : Fin n, ((B i i).re / lam i) ^ 2 * TauCeti.eigenCofactor lam i) -
      ε * (∑ i : Fin n, (B i i).re / lam i) ^ 2) (TauCeti.eigenProd_pos hlam).le
  rw [sub_div, ← hrew] at hdiv
  linarith [show -ε / TauCeti.eigenProd lam * (∑ i : Fin n, (B i i).re / lam i) ^ 2 =
    -(ε * (∑ i : Fin n, (B i i).re / lam i) ^ 2 / TauCeti.eigenProd lam) by ring]
/-- Positivity of `Matrix.invTraceDetOp b` on `{A | A.PosDef}` for `b ≥ 0` and `n ≥ 1`. -/
theorem PosDef.invTraceDetOp_pos_of_nonneg [NeZero n] {b : ℝ} (hb : 0 ≤ b) (hA : A.PosDef) :
    0 < A.invTraceDetOp b :=
  hA.invTraceDetOp_eq_spectral b ▸ TauCeti.invTraceDetOp_pos_of_nonneg hb hA.eigenvalues_pos
/-- Antitonicity of `Matrix.invTraceDetOp b` on `{A | A.PosDef}` for `b ≥ 0`. -/
theorem antitoneOn_invTraceDetOp_of_nonneg {b : ℝ} (hb : 0 ≤ b) :
    AntitoneOn (invTraceDetOp b) {A : Matrix (Fin n) (Fin n) ℂ | A.PosDef} :=
  fun _ hA _ _ hAB ↦ add_le_add (hA.invTrace_anti hAB)
    (div_le_div_of_nonneg_left hb hA.re_det_pos
      (Complex.le_def.mp (hA.posSemidef.det_le_det hAB)).1)
/-- Convexity of `Matrix.invTraceDetOp b` on `{A | A.PosDef}` for all `b ≥ 0`. -/
theorem convexOn_invTraceDetOp_of_nonneg {b : ℝ} (hb : 0 ≤ b) :
    ConvexOn ℝ {A : Matrix (Fin n) (Fin n) ℂ | A.PosDef} (invTraceDetOp b) := by
  refine convexOn_invTraceDetOp_of_secondDeriv_nonneg b TauCeti.convex_setOfPred_posDef
    (fun _ h ↦ h) fun A hA B hB ↦ ?_
  obtain ⟨U, hU, hdiag⟩ := hA.unitary_conj_diagonal
  obtain ⟨h1, h2, h3⟩ :=
    diag_second_traces hA.eigenvalues_pos (isHermitian_conjTranspose_mul_mul U hB)
  rw [secondDeriv_unitary_conj b hA hU, hdiag, invTraceDetSecondDeriv_def, h1, h2, h3,
    re_det_diagonal]
  exact add_nonneg (mul_nonneg zero_le_two (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hA.eigenvalues_pos j).le)))
    (mul_nonneg (div_nonneg hb (TauCeti.eigenProd_pos hA.eigenvalues_pos).le)
      (add_nonneg (sq_nonneg _) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
        div_nonneg (sq_nonneg _)
          (mul_nonneg (hA.eigenvalues_pos i).le (hA.eigenvalues_pos j).le))))
/-- Spectral convexity of `TauCeti.invTraceDetOp b` on $\Gamma$ for $b \ge 0$. -/
theorem _root_.TauCeti.convexOn_invTraceDetOp_of_nonneg {b : ℝ} (hb : 0 ≤ b) :
    ConvexOn ℝ {lam : Fin n → ℝ | ∀ i, 0 < lam i} (TauCeti.invTraceDetOp b) :=
  convexOn_spectral_of_matrix b (Matrix.convexOn_invTraceDetOp_of_nonneg hb) (fun _ h ↦ h)
    fun x ↦ by simp [posDef_diagonal_iff]
/-- Collins--Sz\'ekelyhidi strong-convexity quadratic form inequality for all $b \ge 0$ on
$\mathcal{M}$. -/
theorem collinsSzekelyhidi_nonneg_of_nonneg {b : ℝ} (hb : 0 ≤ b) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (hB : B.IsHermitian) :
    0 ≤ invTraceDetSecondDeriv b (diagonal (fun i ↦ (lam i : ℂ))) B +
      ∑ i : Fin n, ∑ j : Fin n,
        ‖B i j‖ ^ 2 * (TauCeti.invTraceDetPartial b lam i / lam j) := by
  rw [collinsSzekelyhidi_quadForm_diagonal_eq b hlam hB]
  exact add_nonneg (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hlam j).le))
    (mul_nonneg (div_nonneg hb (TauCeti.eigenProd_pos hlam).le) (sq_nonneg _))

/-! ### Section 6: Continuous-Path AM--GM Propagation, Loewner Perturbation, and $F \ge P$ Bound -/
/-- Matrix AM--GM inequality: $(\mathrm{Re}\,\det A)^{-1} \le (F_0(A) / n)^n$ for `n ≥ 1`. -/
theorem PosDef.inv_re_det_le_amgm [NeZero n] (hA : A.PosDef) :
    (Complex.re A.det)⁻¹ ≤ (A.invTrace / (n : ℝ)) ^ n :=
  hA.re_det_eq_prod ▸ hA.invTrace_eq_spectral ▸ TauCeti.inv_eigenProd_le_amgm hA.eigenvalues_pos
/-- Continuous-path AM--GM propagation: along a continuous positive-definite path starting with
$F_0(A(0)) < K$ and satisfying $F_{-\varepsilon}(A(t)) < K + 2 C_\theta$, one retains
$F_0(A(t)) < K + 3 C_\theta$ whenever $\varepsilon < \varepsilon_3(n, K, C_\theta)$. -/
theorem invTrace_lt_along_continuous_path [NeZero n] {K Cθ ε : ℝ} (hK : 0 < K) (hCθ : 0 < Cθ)
    (hε0 : 0 ≤ ε) (hε : ε < TauCeti.invTraceDetPathThreshold n K Cθ)
    {A : ℝ → Matrix (Fin n) (Fin n) ℂ} (hcont : ContinuousOn A (Icc 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, (A t).PosDef) (h0 : (A 0).invTrace < K)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, (A t).invTraceDetOp (-ε) < K + 2 * Cθ) :
    ∀ t ∈ Icc (0 : ℝ) 1, (A t).invTrace < K + 3 * Cθ := by
  intro t ht_mem; by_contra! hge
  have hcont_tr : ContinuousOn (fun s : ℝ ↦ (A s).invTrace) (Icc 0 1) := fun s hs ↦
    (Complex.continuous_re.continuousAt.comp
      continuous_id.matrix_trace.continuousAt).comp_continuousWithinAt
      ((continuousAt_matrix_inv (A s) (by
        simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ fun h0 ↦
          (hpos s hs).re_det_pos.ne' (by rw [h0, Complex.zero_re]))).comp_continuousWithinAt
        (hcont s hs))
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht_mem.1
    (hcont_tr.mono (Set.Icc_subset_Icc_right ht_mem.2)) ⟨by linarith, hge⟩
  have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs_mem.1, hs_mem.2.trans ht_mem.2⟩
  have hamgm := (hpos s hs_Icc).inv_re_det_le_amgm
  dsimp only at hs_eq; rw [hs_eq, div_pow] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm hε0; rw [← div_eq_mul_inv] at hmul
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) n
  have herr : ε * ((K + 3 * Cθ) ^ n / (n : ℝ) ^ n) ≤ Cθ / 2 :=
    (mul_le_mul_of_nonneg_right hε.le (by positivity)).trans_eq (by
      field_simp [hn_pos.ne', (by positivity : (0 : ℝ) < (K + 3 * Cθ) ^ n).ne'])
  have hts := ht s hs_Icc; rw [invTraceDetOp_def, ← invTrace_def, neg_div] at hts; linarith
private lemma loewner_tr_and_det_bounds {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hA : A.PosDef) (hB : B.PosDef) (hH : H.PosDef) (hlo : c₁ • A ≤ B) (hhi : B ≤ c₂ • A) :
    c₁ * relInvTrace A H ≤ relInvTrace B H ∧ relInvTrace B H ≤ c₂ * relInvTrace A H ∧
      c₁ ^ n * (Complex.re A.det / Complex.re H.det) ≤ Complex.re B.det / Complex.re H.det ∧
      Complex.re B.det / Complex.re H.det ≤ c₂ ^ n * (Complex.re A.det / Complex.re H.det) := by
  have hSH := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H⁻¹)).isHermitian
  have hmono : ∀ {X Y : Matrix (Fin n) (Fin n) ℂ},
      X ≤ Y → relInvTrace X H ≤ relInvTrace Y H := fun {X Y} hle ↦ by
    have htr_eq : ∀ G, (H⁻¹ * G).trace = ((CFC.sqrt H⁻¹)ᴴ * G * CFC.sqrt H⁻¹).trace := fun G ↦ by
      symm; rw [hSH.eq, trace_mul_comm, ← Matrix.mul_assoc,
        CFC.sqrt_mul_sqrt_self H⁻¹ hH.inv.posSemidef.nonneg]
    rw [relInvTrace_def, relInvTrace_def, htr_eq X, htr_eq Y]
    exact re_trace_le_of_le (Matrix.le_iff.mpr (by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      exact (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same _))
  have hsmul : ∀ (c : ℝ) (G : Matrix (Fin n) (Fin n) ℂ),
      relInvTrace (c • G) H = c * relInvTrace G H := fun c G ↦ by
    rw [relInvTrace_def, relInvTrace_def, Matrix.mul_smul, trace_smul, Complex.real_smul,
      Complex.re_ofReal_mul]
  have hd_lo := (Complex.le_def.mp ((hA.posSemidef.smul hc₁).det_le_det hlo)).1
  have hd_hi := (Complex.le_def.mp (hB.posSemidef.det_le_det hhi)).1
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), det_smul, Fintype.card_fin,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.re_ofReal_mul] at hd_lo hd_hi
  exact ⟨by simpa [hsmul] using hmono hlo, by simpa [hsmul] using hmono hhi,
    by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hd_lo hH.re_det_pos.le,
    by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hd_hi hH.re_det_pos.le⟩
private lemma det_ratio_le_pow_relInvTrace (hG : G.PosDef) (hH : H.PosDef) {K : ℝ}
    (hK : relInvTrace G H ≤ K) : Complex.re G.det / Complex.re H.det ≤ K ^ n := by
  have hrel := hG.posDef_relMetricEndo hH
  have htr : TauCeti.invTrace hrel.isHermitian.eigenvalues ≤ K := by
    rwa [← hrel.invTrace_eq_spectral, ← hG.relInvTrace_eq_invTrace_relMetricEndo hH]
  have h1 := hG.relInvTraceDetOp_eq 1 hH
  rw [relInvTraceDetOp_def, hrel.invTraceDetOp_eq_spectral 1, TauCeti.invTraceDetOp_def,
    ← hrel.invTrace_eq_spectral, ← hG.relInvTrace_eq_invTrace_relMetricEndo hH, relInvTrace_def,
    one_mul, one_div] at h1
  rw [show Complex.re G.det / Complex.re H.det =
      (TauCeti.eigenProd hrel.isHermitian.eigenvalues)⁻¹ by linarith,
    TauCeti.eigenProd_def, ← prod_inv_distrib]
  exact (prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (hrel.eigenvalues_pos i).le)
    fun i _ ↦ (single_le_sum (f := fun j ↦ (hrel.isHermitian.eigenvalues j)⁻¹)
      (fun j _ ↦ inv_nonneg.mpr (hrel.eigenvalues_pos j).le) (mem_univ i)).trans htr).trans
    (by simp)
private lemma relInvTraceDetOp_sub_le (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef) (hH : H.PosDef)
    {ε A₁ A₂ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hQ : |relInvTrace G₁ H - relInvTrace G₂ H| ≤ A₁)
    (hR : |Complex.re G₁.det / Complex.re H.det -
      Complex.re G₂.det / Complex.re H.det| ≤ A₂) :
    |relInvTraceDetOp (-ε) G₁ H - relInvTraceDetOp (-ε) G₂ H| ≤ A₁ + A₂ := by
  rw [hG₁.relInvTraceDetOp_eq (-ε) hH, hG₂.relInvTraceDetOp_eq (-ε) hH, ← relInvTrace_def,
    ← relInvTrace_def]
  set R₁ := Complex.re G₁.det / Complex.re H.det; set R₂ := Complex.re G₂.det / Complex.re H.det
  have htri : |(relInvTrace G₁ H + -ε * R₁) - (relInvTrace G₂ H + -ε * R₂)| ≤
      |relInvTrace G₁ H - relInvTrace G₂ H| + ε * |R₁ - R₂| := by
    rw [show (relInvTrace G₁ H + -ε * R₁) - (relInvTrace G₂ H + -ε * R₂) =
      (relInvTrace G₁ H - relInvTrace G₂ H) + -(ε * (R₁ - R₂)) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_mul, abs_of_nonneg hε0])
  linarith [mul_le_of_le_one_left (abs_nonneg (R₁ - R₂)) hε1]
/-- Lipschitz Loewner perturbation bound for `relInvTraceDetOp (-ε)` under
`(1 - σ) • G₁ ≤ G₂ ≤ (1 + σ) • G₁` with `σ ≤ σ₀ < 1`. -/
theorem abs_relInvTraceDetOp_sub_le_of_loewner (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef)
    (hH : H.PosDef) {K σ σ₀ ε : ℝ} (hK : relInvTrace G₂ H ≤ K) (hσ0 : 0 < σ) (hσσ₀ : σ ≤ σ₀)
    (hσ₀1 : σ₀ < 1) (hlo : (1 - σ) • G₁ ≤ G₂) (hhi : G₂ ≤ (1 + σ) • G₁)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |relInvTraceDetOp (-ε) G₁ H - relInvTraceDetOp (-ε) G₂ H| ≤
      TauCeti.metricPerturbationConst n K σ₀ * σ := by
  have h1σ : 0 < 1 - σ := by linarith
  have h1σ₀ : 0 < 1 - σ₀ := by linarith
  have h1pσ : 0 < 1 + σ := by linarith
  have hQ2_nn : 0 ≤ relInvTrace G₂ H := by
    rw [hG₂.relInvTrace_eq_invTrace_relMetricEndo hH,
      (hG₂.posDef_relMetricEndo hH).invTrace_eq_spectral]
    exact TauCeti.invTrace_nonneg (hG₂.posDef_relMetricEndo hH).eigenvalues_pos
  have hK_nn : 0 ≤ K := hQ2_nn.trans hK
  obtain ⟨htr_lo, htr_hi, hdet_lo, hdet_hi⟩ :=
    loewner_tr_and_det_bounds h1σ.le hG₁ hG₂ hH hlo hhi
  have htr_abs : |relInvTrace G₁ H - relInvTrace G₂ H| ≤ K / (1 - σ₀) * σ :=
    abs_sub_le_iff.mpr ⟨((by rw [div_mul_eq_mul_div, le_div_iff₀ h1σ]; linarith :
        relInvTrace G₁ H - relInvTrace G₂ H ≤ relInvTrace G₂ H / (1 - σ) * σ).trans
        (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hK h1σ.le).trans
          (div_le_div_of_nonneg_left hK_nn h1σ₀ (by linarith))) hσ0.le)),
      (le_of_mul_le_mul_left (by nlinarith [mul_nonneg hQ2_nn (sq_nonneg σ)]) h1pσ :
        relInvTrace G₂ H - relInvTrace G₁ H ≤ relInvTrace G₂ H * σ).trans
        ((mul_le_mul_of_nonneg_right hK hσ0.le).trans
          (mul_le_mul_of_nonneg_right (le_div_self hK_nn h1σ₀ (by linarith)) hσ0.le))⟩
  set R₁ := Complex.re G₁.det / Complex.re H.det; set R₂ := Complex.re G₂.det / Complex.re H.det
  have hR₂_nn : 0 ≤ R₂ := div_nonneg hG₂.re_det_pos.le hH.re_det_pos.le
  have hR₂_le : R₂ ≤ K ^ n := det_ratio_le_pow_relInvTrace hG₂ hH hK
  have hbern : 1 - (n : ℝ) * σ ≤ (1 - σ) ^ n := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -σ) n
  have hR_abs : |R₁ - R₂| ≤ K ^ n * (n : ℝ) / (1 - σ₀) ^ n * σ := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have h2 := (by linarith : (1 - σ) ^ n * (R₁ - R₂) ≤ (1 - (1 - σ) ^ n) * R₂).trans
        (mul_le_mul (by linarith) hR₂_le hR₂_nn (by positivity : 0 ≤ (n : ℝ) * σ))
      exact (by rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos h1σ n)]; linarith :
        R₁ - R₂ ≤ K ^ n * (n : ℝ) / (1 - σ) ^ n * σ).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
          (pow_pos h1σ₀ n) (pow_le_pow_left₀ h1σ₀.le (by linarith) n)) hσ0.le)
    · have h1 : ((1 + σ)⁻¹) ^ n * R₂ ≤ R₁ := by
        rw [inv_pow, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h1pσ n)]; linarith
      have hR1_ge := (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ h1σ.le (by rw [← one_div, le_div_iff₀ h1pσ]; nlinarith) n) hR₂_nn).trans
        h1
      have hp := mul_le_mul (by linarith : 1 - (1 - σ) ^ n ≤ (n : ℝ) * σ) hR₂_le hR₂_nn
        (by positivity)
      exact (by linarith : R₂ - R₁ ≤ K ^ n * (n : ℝ) * σ).trans (mul_le_mul_of_nonneg_right
        (le_div_self (by positivity) (pow_pos h1σ₀ n) (pow_le_one₀ h1σ₀.le (by linarith))) hσ0.le)
  rw [add_mul]; exact relInvTraceDetOp_sub_le hG₁ hG₂ hH hε0 hε1 htr_abs hR_abs
/-- Uniform Lipschitz Loewner perturbation bound for `relInvTraceDetOp (-ε)` under the reversed
comparison `(1 - σ) • G₂ ≤ G₁ ≤ (1 + σ) • G₂` on `σ ∈ (0, 1)`. -/
theorem abs_relInvTraceDetOp_sub_le_of_loewner_rev (hG₁ : G₁.PosDef) (hG₂ : G₂.PosDef)
    (hH : H.PosDef) {K σ ε : ℝ} (hK : relInvTrace G₂ H ≤ K) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hlo : (1 - σ) • G₂ ≤ G₁) (hhi : G₁ ≤ (1 + σ) • G₂) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |relInvTraceDetOp (-ε) G₁ H - relInvTraceDetOp (-ε) G₂ H| ≤
      TauCeti.metricPerturbationConstReversed n K * σ := by
  obtain ⟨htr_lo, htr_hi, hdet_lo, hdet_hi⟩ :=
    loewner_tr_and_det_bounds (by linarith : 0 ≤ 1 - σ) hG₂ hG₁ hH hlo hhi
  have htr_abs : |relInvTrace G₁ H - relInvTrace G₂ H| ≤ K * σ :=
    (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩ :
      |relInvTrace G₁ H - relInvTrace G₂ H| ≤ relInvTrace G₂ H * σ).trans
      (mul_le_mul_of_nonneg_right hK hσ0.le)
  have hR₂_nn := div_nonneg hG₂.re_det_pos.le hH.re_det_pos.le
  have hR₂_le := det_ratio_le_pow_relInvTrace hG₂ hH hK
  have hbern : 1 - (n : ℝ) * σ ≤ (1 - σ) ^ n := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -σ) n
  have hind : ∀ m : ℕ, (1 + σ) ^ m - 1 ≤ ((2 : ℝ) ^ m - 1) * σ ∧ (m : ℝ) ≤ (2 : ℝ) ^ m - 1 := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      have h2 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)
      have hstep := mul_le_mul_of_nonneg_left (by linarith : 1 + σ ≤ 2)
        (mul_nonneg (sub_nonneg.mpr h2) hσ0.le)
      push_cast; rw [pow_succ, pow_succ]
      exact ⟨by nlinarith [mul_le_mul_of_nonneg_right ih.1 (by linarith : 0 ≤ 1 + σ)], by linarith⟩
  have h2n_nn := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)))
    hσ0.le
  rw [add_mul]; exact relInvTraceDetOp_sub_le hG₁ hG₂ hH hε0 hε1 htr_abs
    (abs_sub_le_iff.mpr ⟨by linarith [mul_le_mul (hind n).1 hR₂_le hR₂_nn h2n_nn],
      by linarith [mul_le_mul (by linarith [mul_le_mul_of_nonneg_right (hind n).2 hσ0.le] :
        1 - (1 - σ) ^ n ≤ ((2 : ℝ) ^ n - 1) * σ) hR₂_le hR₂_nn h2n_nn]⟩)
/-- Sharpness counterexample for Loewner perturbation: under `(1 - σ) • G₁ ≤ G₂ ≤ (1 + σ) • G₁`
with `relInvTrace G₂ H ≤ K`, no `σ`-uniform Lipschitz constant exists across all `σ ∈ (0, 1)`. -/
theorem not_exists_uniform_perturbation_const_fin_one {K : ℝ} (hK : 0 < K) :
    ¬ ∃ C : ℝ, ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ G₁ G₂ H : Matrix (Fin 1) (Fin 1) ℂ,
      G₁.PosDef → G₂.PosDef → H.PosDef → (1 - σ) • G₁ ≤ G₂ →
      G₂ ≤ (1 + σ) • G₁ → relInvTrace G₂ H ≤ K →
      |relInvTraceDetOp 0 G₁ H - relInvTraceDetOp 0 G₂ H| ≤ C * σ := by
  rintro ⟨C, hC⟩; let M : ℝ := max C 0 + 1; have hM : 0 < M := by positivity
  let σ : ℝ := 1 - K / (2 * M + K)
  have h1σ : 0 < 1 - σ := by simp only [σ, sub_sub_cancel]; positivity
  have hσ_pos : 0 < σ := by
    simp only [σ, sub_pos, div_lt_one (by positivity : (0 : ℝ) < 2 * M + K)]; linarith
  let H : Matrix (Fin 1) (Fin 1) ℂ := ((1 - σ) / K) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hHinv : H⁻¹ = (K / (1 - σ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    apply Matrix.inv_eq_right_inv; simp only [H, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [show K / (1 - σ) * ((1 - σ) / K) = 1 by field_simp [hK.ne', h1σ.ne'], one_smul]
  have hQ : ∀ c : ℝ, relInvTrace (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) H = K / (1 - σ) * c :=
    fun c ↦ by
      rw [relInvTrace_def, hHinv]; simp only [Matrix.mul_smul, smul_smul, trace_smul, trace_one,
        Fintype.card_fin, Nat.cast_one, Complex.real_smul, mul_one, Complex.ofReal_re]; ring
  have hQ₂ : relInvTrace ((1 - σ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) H = K := by
    rw [hQ]; field_simp [h1σ.ne']
  have hbound := hC σ ⟨hσ_pos, by linarith⟩ 1 ((1 - σ) • 1) H PosDef.one (PosDef.one.smul h1σ)
    (PosDef.one.smul (div_pos h1σ hK)) le_rfl (Matrix.le_iff.mpr (by
      rw [← sub_smul, show 1 + σ - (1 - σ) = 2 * σ by ring]
      exact PosSemidef.one.smul (by linarith))) hQ₂.le
  have hQ₁ : relInvTrace (1 : Matrix (Fin 1) (Fin 1) ℂ) H = K / (1 - σ) := by
    simpa using hQ 1
  rw [PosDef.one.relInvTraceDetOp_eq 0 (PosDef.one.smul (div_pos h1σ hK)),
    (PosDef.one.smul h1σ).relInvTraceDetOp_eq 0 (PosDef.one.smul (div_pos h1σ hK)), zero_mul,
    add_zero, zero_mul, add_zero, ← relInvTrace_def, ← relInvTrace_def, hQ₁, hQ₂,
    show K / (1 - σ) - K = K / (1 - σ) * σ by field_simp [h1σ.ne']; ring,
    abs_of_pos (mul_pos (div_pos hK h1σ) hσ_pos)] at hbound
  have hKdiv := le_of_mul_le_mul_right hbound hσ_pos
  have hKeq : K / (1 - σ) = 2 * M + K := by
    simp only [σ, sub_sub_cancel]; field_simp [hK.ne', (by positivity : (2 * M + K) ≠ 0)]
  linarith [le_max_left C 0]
/-- Spectral dominance: `maxPartialInvTrace lam ≤ invTraceDetOp (-ε) lam` whenever
`invTrace lam ≤ K` and `ε ≤ (1 / K) ^ (n - 1)`. -/
theorem _root_.TauCeti.maxPartialInvTrace_le_invTraceDetOp [NeZero n] {K ε : ℝ}
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) (hK : TauCeti.invTrace lam ≤ K)
    (hε : ε ≤ (1 / K) ^ (n - 1)) :
    TauCeti.maxPartialInvTrace lam ≤ TauCeti.invTraceDetOp (-ε) lam := by
  rw [TauCeti.maxPartialInvTrace_def, sup'_le_iff]; intro k _
  have hdiff : TauCeti.invTraceDetOp (-ε) lam - TauCeti.partialInvTrace lam k =
      (TauCeti.eigenCofactor lam k - ε) / TauCeti.eigenProd lam := by
    rw [TauCeti.invTraceDetOp_def, ← TauCeti.partialInvTrace_add_inv lam k]
    field_simp [(hlam k).ne', (TauCeti.eigenProd_pos hlam).ne']
    linear_combination (TauCeti.eigenCofactor_mul_self lam k).symm
  linarith [div_nonneg (sub_nonneg.mpr (hε.trans (TauCeti.inv_pow_le_eigenCofactor hlam hK k)))
    (TauCeti.eigenProd_pos hlam).le]
/-- Matrix dominance: `relMaxPartialInvTrace hG hH ≤ relInvTraceDetOp (-ε) G H` whenever
`relInvTrace G H ≤ K` and `ε ≤ (1 / K) ^ (n - 1)`. -/
theorem relMaxPartialInvTrace_le_relInvTraceDetOp [NeZero n] (hG : G.PosDef) (hH : H.PosDef)
    {K ε : ℝ} (hK : relInvTrace G H ≤ K) (hε : ε ≤ (1 / K) ^ (n - 1)) :
    relMaxPartialInvTrace hG hH ≤ relInvTraceDetOp (-ε) G H := by
  have hrel := hG.posDef_relMetricEndo hH
  rw [relMaxPartialInvTrace_def, relInvTraceDetOp_def, hrel.invTraceDetOp_eq_spectral]
  refine TauCeti.maxPartialInvTrace_le_invTraceDetOp hrel.eigenvalues_pos ?_ hε
  rwa [← hrel.invTrace_eq_spectral, ← hG.relInvTrace_eq_invTrace_relMetricEndo hH]

/-! ### Section 7: Concrete `[Nontrivial]` `2 × 2` Positive-Definite Hermitian Witnesses -/
/-- Concrete non-diagonal `2 × 2` Hermitian positive-definite witness `A = [[2, 1], [1, 2]]`. -/
theorem invTraceDetOp_fin_two_nondiag_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then (2 : ℂ) else 1
    A.PosDef ∧ A.invTrace = 4 / 3 ∧ A.invTraceDetOp 3 = 7 / 3 := by
  intro A
  have hpos : A.PosDef := PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]) fun x hx ↦ by
    rw [show star x ⬝ᵥ A *ᵥ x = ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) by
        simp only [A, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Pi.star_apply,
          RCLike.star_def, ← Complex.normSq_eq_norm_sq, Complex.ofReal_add, ← Complex.mul_conj,
          map_add, ite_true, Fin.zero_ne_one, Fin.zero_ne_one.symm, ite_false]; ring,
      Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    rcases (by by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h]) :
      x 0 ≠ 0 ∨ x 1 ≠ 0) with h0 | h1 <;> positivity
  have hAinv : A⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = j then ((2 / 3 : ℝ) : ℂ) else ((-1 / 3 : ℝ) : ℂ) := by
    apply Matrix.inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have htr : A.invTrace = 4 / 3 := by
    rw [invTrace_def, hAinv, Matrix.trace, Fin.sum_univ_two]; simp; norm_num
  exact ⟨hpos, htr, by rw [invTraceDetOp_def, ← invTrace_def, htr, det_fin_two]; simp [A]; norm_num⟩
/-- Concrete `2 × 2` positive-definite witness for relative inverse-trace operators. -/
theorem relInvTraceDetOp_fin_two_witness :
    let G : Matrix (Fin 2) (Fin 2) ℂ := 1
    let H : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), (4 : ℂ)]
    ∃ (hG : G.PosDef) (hH : H.PosDef), relInvTrace G H = 3 / 4 ∧ relInvTraceDetOp 2 G H = 1 ∧
      relMaxPartialInvTrace hG hH = 1 / 2 := by
  intro G H; have hG : G.PosDef := PosDef.one
  have hH : H.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
  have hrel_eq : relMetricEndo G H = H := by rw [relMetricEndo_def]; simp [G]
  have hQ : relInvTrace G H = 3 / 4 := by
    rw [hG.relInvTrace_eq_invTrace_relMetricEndo hH, hrel_eq,
      show H = diagonal (fun i : Fin 2 ↦ ((![(2 : ℝ), 4] i) : ℂ)) by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H],
      invTrace_diagonal (fun i ↦ by fin_cases i <;> norm_num), TauCeti.invTrace_def,
      Fin.sum_univ_two]; norm_num
  refine ⟨hG, hH, hQ, by
      rw [hG.relInvTraceDetOp_eq 2 hH, ← relInvTrace_def, hQ, det_one, det_diagonal,
        Fin.prod_univ_two]; simp; norm_num, ?_⟩
  have hrel := hG.posDef_relMetricEndo hH; set ev := hrel.isHermitian.eigenvalues
  have hsum : ev 0 + ev 1 = 6 := by
    have h := congrArg Complex.re hrel.isHermitian.trace_eq_sum_eigenvalues
    rw [show (relMetricEndo G H).trace.re = 6 by
      rw [hrel_eq, trace_diagonal, Fin.sum_univ_two]; simp; norm_num, Fin.sum_univ_two] at h
    simp at h; linarith
  have hprod : ev 0 * ev 1 = 8 := by
    have h := hrel.re_det_eq_prod
    rw [show (relMetricEndo G H).det.re = 8 by
      rw [hrel_eq, det_diagonal, Fin.prod_univ_two]; simp; norm_num,
      TauCeti.eigenProd_def, Fin.prod_univ_two] at h; exact h.symm
  have hev : (ev 0 = 2 ∧ ev 1 = 4) ∨ (ev 0 = 4 ∧ ev 1 = 2) := by
    rcases mul_eq_zero.mp (by linear_combination ev 0 * hsum - hprod :
      (ev 0 - 2) * (ev 0 - 4) = 0) with h0 | h0
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  rw [relMaxPartialInvTrace_def, TauCeti.maxPartialInvTrace_def]
  rcases hev with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact le_antisymm (sup'_le _ _ fun k _ ↦ by
        fin_cases k <;> simp [TauCeti.partialInvTrace_def, ev, h0, h1]; norm_num)
      ((show (1 / 2 : ℝ) ≤ TauCeti.partialInvTrace ev 1 by
        simp [TauCeti.partialInvTrace_def, ev, h0]).trans (le_sup' _ (mem_univ 1)))
  · exact le_antisymm (sup'_le _ _ fun k _ ↦ by
        fin_cases k <;> simp [TauCeti.partialInvTrace_def, ev, h0, h1]; norm_num)
      ((show (1 / 2 : ℝ) ≤ TauCeti.partialInvTrace ev 0 by
        simp [TauCeti.partialInvTrace_def, ev, h1]).trans (le_sup' _ (mem_univ 0)))
end Matrix
