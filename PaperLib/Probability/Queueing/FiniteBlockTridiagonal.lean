module

public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
public import PaperLib.LinearAlgebra.Matrix.KolmogorovMatrix
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius

/-!
# Finite-Level Block-Tridiagonal CTMC Generators and Backward RG-Measures

Finite-level inhomogeneous block-tridiagonal continuous-time Markov generators
$Q$ on the graded finite state space $\Sigma_{k : \mathrm{Fin}\,(n + 1)} \Phi(k)$:
nonsingular $M$-matrix reachability criteria, backward UL-type $U$-, $R$-, and
$G$-measures, nonsingular $M$-matrix invertibility and entrywise nonnegativity of
$(-U_k)^{-1}$, row-sum stochasticity $G_k \mathbf{1} = \mathbf{1}$, and
irreducibility of the censored generator $U_0$ on level $0$.

## Main declarations

* `Matrix.IsZMatrix.isNonsingularMMatrix_of_reachable`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_of_rowSum_pos`,
  `Matrix.IsNonsingularMMatrix.inv_pos_of_reachable`.
* `ProbabilityTheory.blockTridiagGen`,
  `ProbabilityTheory.isMarkovGenerator_blockTridiagGen_iff`.
* `ProbabilityTheory.rgU`, `ProbabilityTheory.rgR`, `ProbabilityTheory.rgG`,
  `ProbabilityTheory.rgUpperR`, `ProbabilityTheory.rgDiagU`,
  `ProbabilityTheory.rgLowerG`.
* `ProbabilityTheory.isNonsingularMMatrix_neg_rgU_succ`,
  `ProbabilityTheory.isUnit_neg_rgU_succ`,
  `ProbabilityTheory.neg_rgU_succ_inv_nonneg`,
  `ProbabilityTheory.neg_rgU_succ_mulVec_one`,
  `ProbabilityTheory.rgR_nonneg`, `ProbabilityTheory.rgG_nonneg`,
  `ProbabilityTheory.rgG_mulVec_one`,
  `ProbabilityTheory.isMarkovGenerator_rgU_zero`,
  `ProbabilityTheory.isBlockIrreducible_rgU_zero`.

## References

* Yan-Xia Chang, Quan-Lin Li, Qing Wang, Xing-Shuo Song, *Dynamic Practical Byzantine Fault
  Tolerance and Its Blockchain System: A Large-Scale Markov Modeling*, arXiv:2210.14003 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix

namespace Matrix

section MMatrixHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma reflTransGen_offDiagAdj_pow_pos {M P : Matrix ι ι ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hP_adj : ∀ {a b : ι}, M.OffDiagAdj a b → 0 < P a b) {i k : ι}
    (hp : Relation.ReflTransGen M.OffDiagAdj i k) :
    ∃ m : ℕ, 0 < (P ^ m) i k := by
  induction hp with
  | refl =>
    exact ⟨0, by simp only [pow_zero, Matrix.one_apply_eq, zero_lt_one]⟩
  | tail _ hab ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + 1, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    refine lt_of_lt_of_le (mul_pos hm (hP_adj hab)) ?_
    exact Finset.single_le_sum (fun l _ ↦ mul_nonneg (pow_apply_nonneg hP_nn m i l) (hP_nn l _))
      (Finset.mem_univ _)

/-- A real Z-matrix with nonnegative row sums where every index reaches a row with
strictly positive row sum along `OffDiagAdj` is a nonsingular M-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_of_reachable {M : Matrix ι ι ℝ} (hZ : M.IsZMatrix)
    (hrow : ∀ i : ι, 0 ≤ (M *ᵥ 1) i)
    (hreach : ∀ i : ι, ∃ k : ι, Relation.ReflTransGen M.OffDiagAdj i k ∧ 0 < (M *ᵥ 1) k) :
    M.IsNonsingularMMatrix := by
  let α : ℝ := 1 + ∑ i : ι, max (M i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : ι, max (M i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : ι, M i i < α := fun i ↦ by
    have hle : M i i ≤ ∑ j : ι, max (M j j) 0 :=
      (le_max_left (M i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (M j j) 0) (Finset.mem_univ i)
    linarith
  let P : Matrix ι ι ℝ := (1 : Matrix ι ι ℝ) - α⁻¹ • M
  have hP_diag : ∀ i : ι, 0 < P i i := fun i ↦ by
    simp only [P, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rw [sub_pos, inv_mul_lt_iff₀ hα_pos, mul_one]
    exact hα_gt i
  have hP_off : ∀ {i j : ι}, i ≠ j → P i j = α⁻¹ * (-M i j) := fun hij ↦ by
    simp only [P, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul,
      zero_sub, mul_neg]
  have hP_nn : ∀ i j : ι, 0 ≤ P i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact (hP_diag i).le
    · rw [hP_off hij]
      exact mul_nonneg (_root_.inv_nonneg.mpr hα_pos.le) (neg_nonneg.mpr (hZ.offDiag_nonpos hij))
  have hP_row : ∀ i : ι, ∑ j : ι, P i j = 1 - α⁻¹ * (M *ᵥ 1) i := fun i ↦ by
    simp only [P, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h]
    simp [Matrix.mulVec, dotProduct]
  have hP_sub : P.IsRowSubstochastic := by
    rw [isRowSubstochastic_iff]
    refine ⟨hP_nn, fun i ↦ ?_⟩
    rw [hP_row i, sub_le_self_iff]
    exact mul_nonneg (_root_.inv_nonneg.mpr hα_pos.le) (hrow i)
  have hP_adj : ∀ {a b : ι}, M.OffDiagAdj a b → 0 < P a b := fun {a b} hab ↦ by
    rw [hP_off hab.1]
    have hlt : M a b < 0 := lt_of_le_of_ne (hZ.offDiag_nonpos hab.1) hab.2
    exact mul_pos (inv_pos.mpr hα_pos) (neg_pos.mpr hlt)
  have hpow_lt : ∀ i : ι, ∃ p : ℕ, 0 < p ∧ ∑ j : ι, (P ^ p) i j < 1 := fun i ↦ by
    obtain ⟨k, hp, hk⟩ := hreach i
    obtain ⟨m, hm⟩ := reflTransGen_offDiagAdj_pow_pos hP_nn hP_adj hp
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    have hmul : ∑ j : ι, (P ^ (m + 1)) i j = ∑ l : ι, (P ^ m) i l * ∑ j : ι, P l j := by
      simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hmul]
    have hm_sub := hP_sub.pow m
    have hlt_k : (P ^ m) i k * ∑ j : ι, P k j < (P ^ m) i k * 1 := by
      refine mul_lt_mul_of_pos_left ?_ hm
      rw [hP_row k, sub_lt_self_iff]
      exact mul_pos (inv_pos.mpr hα_pos) hk
    have hsum_lt : ∑ l : ι, (P ^ m) i l * ∑ j : ι, P l j < ∑ l : ι, (P ^ m) i l * 1 :=
      Finset.sum_lt_sum (fun l _ ↦ mul_le_mul_of_nonneg_left (hP_sub.rowSum_le_one l)
        (hm_sub.nonneg i l)) ⟨k, Finset.mem_univ k, hlt_k⟩
    simp_rw [mul_one] at hsum_lt
    exact hsum_lt.trans_le (hm_sub.rowSum_le_one i)
  have hρ_lt : perronRoot P < 1 :=
    perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hP_sub hpow_lt
  let N : Matrix ι ι ℝ := α • P
  have hN_nn : N.IsEntrywiseNonneg :=
    isEntrywiseNonneg_iff.mpr fun i j ↦ mul_nonneg hα_pos.le (hP_nn i j)
  have hρN : perronRoot N < α := by
    rw [show N = α • P from rfl, perronRoot_smul, abs_of_pos hα_pos]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hρ_lt hα_pos
  have hM_eq : M = α • (1 : Matrix ι ι ℝ) - N := by
    ext i j
    simp only [N, P, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub]
    rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]
    ring
  exact ⟨α, N, hα_pos.le, hN_nn, hρN, hM_eq⟩

/-- A real Z-matrix with strictly positive row sums everywhere is a nonsingular M-matrix. -/
private theorem IsZMatrix.isNonsingularMMatrix_of_rowSum_pos {M : Matrix ι ι ℝ} (hZ : M.IsZMatrix)
    (hrow : ∀ i : ι, 0 < (M *ᵥ 1) i) : M.IsNonsingularMMatrix :=
  hZ.isNonsingularMMatrix_of_reachable (fun i ↦ (hrow i).le)
    fun i ↦ ⟨i, Relation.ReflTransGen.refl, hrow i⟩

/-- If `M` is a nonsingular M-matrix and `j` is reachable from `i` along `M.OffDiagAdj`,
then `(M⁻¹) i j > 0`. -/
theorem IsNonsingularMMatrix.inv_pos_of_reachable {M : Matrix ι ι ℝ}
    (hM : M.IsNonsingularMMatrix) {i j : ι} (hp : Relation.ReflTransGen M.OffDiagAdj i j) :
    0 < M⁻¹ i j := by
  obtain ⟨α, N, hα_nn, hN_nn, hρ, rfl⟩ := hM
  have hN : ∀ a b : ι, 0 ≤ N a b := fun a b ↦ hN_nn.apply a b
  have hα_pos : 0 < α := lt_of_le_of_lt (perronRoot_nonneg N) hρ
  have hN_adj : ∀ {a b : ι}, (α • (1 : Matrix ι ι ℝ) - N).OffDiagAdj a b → 0 < N a b := by
    intro a b hab
    have hne : a ≠ b := hab.1
    have hne0 : (α • (1 : Matrix ι ι ℝ) - N) a b ≠ 0 := hab.2
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hne,
      mul_zero, zero_sub, neg_ne_zero] at hne0
    exact lt_of_le_of_ne (hN a b) hne0.symm
  obtain ⟨m, hm⟩ := reflTransGen_offDiagAdj_pow_pos hN hN_adj hp
  have hsum := hasSum_inv_smul_one_sub_apply hρ i j
  rw [← hsum.tsum_eq]
  refine lt_of_lt_of_le (mul_pos (pow_pos (inv_pos.mpr hα_pos) (m + 1)) hm) ?_
  exact hsum.summable.le_tsum m fun k _ ↦
    mul_nonneg (pow_nonneg (_root_.inv_nonneg.mpr hα_pos.le) (k + 1)) (pow_apply_nonneg hN k i j)

end MMatrixHelpers

end Matrix

namespace ProbabilityTheory

universe u

section GeneratorAndRecursion

variable {n : ℕ} {Φ : Fin (n + 1) → Type u}

/-- Finite-level inhomogeneous block-tridiagonal continuous-time generator matrix
on `(k : Fin (n + 1)) × Φ k`, with diagonal blocks `Q₁`, superdiagonal blocks
`Q₀`, and subdiagonal blocks `Q₂`. -/
@[expose] def blockTridiagGen (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) :
    Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ :=
  fun x y ↦
    if h : x.1 = y.1 then Q₁ x.1 x.2 (h.symm ▸ y.2)
    else if h1 : x.1.val + 1 = y.1.val then
      let k : Fin n := ⟨x.1.val, by omega⟩
      have hx : x.1 = k.castSucc := Fin.ext rfl
      have hy : y.1 = k.succ := Fin.ext (by simp [k, h1])
      Q₀ k (hx ▸ x.2) (hy ▸ y.2)
    else if h2 : y.1.val + 1 = x.1.val then
      let k : Fin n := ⟨y.1.val, by omega⟩
      have hx : x.1 = k.succ := Fin.ext (by simp [k, h2])
      have hy : y.1 = k.castSucc := Fin.ext rfl
      Q₂ k (hx ▸ x.2) (hy ▸ y.2)
    else 0

/-- Definitional equation for `ProbabilityTheory.blockTridiagGen`. -/
lemma blockTridiagGen_def (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (x y : (k : Fin (n + 1)) × Φ k) :
    blockTridiagGen Q₁ Q₀ Q₂ x y =
      if h : x.1 = y.1 then Q₁ x.1 x.2 (h.symm ▸ y.2)
      else if h1 : x.1.val + 1 = y.1.val then
        let k : Fin n := ⟨x.1.val, by omega⟩
        have hx : x.1 = k.castSucc := Fin.ext rfl
        have hy : y.1 = k.succ := Fin.ext (by simp [k, h1])
        Q₀ k (hx ▸ x.2) (hy ▸ y.2)
      else if h2 : y.1.val + 1 = x.1.val then
        let k : Fin n := ⟨y.1.val, by omega⟩
        have hx : x.1 = k.succ := Fin.ext (by simp [k, h2])
        have hy : y.1 = k.castSucc := Fin.ext rfl
        Q₂ k (hx ▸ x.2) (hy ▸ y.2)
      else 0 := rfl

/-- Intra-level diagonal block evaluation of `ProbabilityTheory.blockTridiagGen`. -/
@[simp, grind =]
lemma blockTridiagGen_diag (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin (n + 1)) (a b : Φ k) :
    blockTridiagGen Q₁ Q₀ Q₂ ⟨k, a⟩ ⟨k, b⟩ = Q₁ k a b := by
  simp only [blockTridiagGen_def, ↓reduceDIte]

/-- Superdiagonal upward block evaluation of `ProbabilityTheory.blockTridiagGen`. -/
@[simp, grind =]
lemma blockTridiagGen_up (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin n) (a : Φ k.castSucc) (b : Φ k.succ) :
    blockTridiagGen Q₁ Q₀ Q₂ ⟨k.castSucc, a⟩ ⟨k.succ, b⟩ = Q₀ k a b := by
  have hne : k.castSucc ≠ k.succ := Fin.ext_iff.not.mpr (by simp)
  have h1 : k.castSucc.val + 1 = k.succ.val := by simp
  rw [blockTridiagGen_def, dite_eq_right hne, dite_eq_left h1]
  rfl

/-- Subdiagonal downward block evaluation of `ProbabilityTheory.blockTridiagGen`. -/
@[simp, grind =]
lemma blockTridiagGen_down (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin n) (a : Φ k.succ) (b : Φ k.castSucc) :
    blockTridiagGen Q₁ Q₀ Q₂ ⟨k.succ, a⟩ ⟨k.castSucc, b⟩ = Q₂ k a b := by
  have hne : k.succ ≠ k.castSucc := Fin.ext_iff.not.mpr (by simp)
  have hn1 : ¬ (k.succ.val + 1 = k.castSucc.val) := by
    simp only [Fin.val_succ, Fin.val_castSucc]; omega
  have h2 : k.castSucc.val + 1 = k.succ.val := by simp
  rw [blockTridiagGen_def, dite_eq_right hne, dite_eq_right hn1, dite_eq_left h2]
  rfl

/-- Off-tridiagonal entries of `ProbabilityTheory.blockTridiagGen` vanish whenever `|i - j| > 1`. -/
@[grind =]
lemma blockTridiagGen_zero_of_abs_gt_one (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    {x y : (k : Fin (n + 1)) × Φ k} (h : 1 < |(x.1.val : ℤ) - y.1.val|) :
    blockTridiagGen Q₁ Q₀ Q₂ x y = 0 := by
  rw [lt_abs] at h
  have hne : x.1 ≠ y.1 := Fin.ext_iff.not.mpr (by omega)
  have hn1 : ¬ (x.1.val + 1 = y.1.val) := by omega
  have hn2 : ¬ (y.1.val + 1 = x.1.val) := by omega
  rw [blockTridiagGen_def, dite_eq_right hne, dite_eq_right hn1, dite_eq_right hn2]

private lemma sum_sigma_block {M : (k : Fin (n + 1)) × Φ k → ℝ}
    [∀ k, Fintype (Φ k)] (k : Fin (n + 1))
    (hz : ∀ y : (j : Fin (n + 1)) × Φ j,
      y.1 ≠ k → y.1.val ≠ k.val + 1 → k.val ≠ y.1.val + 1 → M y = 0) :
    ∑ y : (j : Fin (n + 1)) × Φ j, M y =
      (∑ b : Φ k, M ⟨k, b⟩) +
      (if hk : k.val < n then ∑ b : Φ ⟨k.val + 1, by omega⟩, M ⟨⟨k.val + 1, by omega⟩, b⟩ else 0) +
      (if hk0 : 0 < k.val then ∑ b : Φ ⟨k.val - 1, by omega⟩, M ⟨⟨k.val - 1, by omega⟩, b⟩
        else 0) := by
  rw [Fintype.sum_sigma]
  let f : Fin (n + 1) → ℝ := fun j ↦ ∑ b : Φ j, M ⟨j, b⟩
  have hpoint : ∀ j : Fin (n + 1), f j =
      (if j = k then f k else 0) +
      (if j.val = k.val + 1 then f j else 0) +
      (if k.val = j.val + 1 then f j else 0) := by
    intro j
    by_cases h0 : j = k
    · subst h0; simp
    · by_cases h1 : j.val = k.val + 1
      · have h2 : k.val ≠ j.val + 1 := by omega
        rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h2, zero_add, add_zero]
      · by_cases h2 : k.val = j.val + 1
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, zero_add, zero_add]
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, add_zero, add_zero]
          exact Finset.sum_eq_zero fun b _ ↦ hz ⟨j, b⟩ h0 h1 h2
  have hsum : ∑ j : Fin (n + 1), f j =
      (∑ j : Fin (n + 1), if j = k then f k else 0) +
      (∑ j : Fin (n + 1), if j.val = k.val + 1 then f j else 0) +
      (∑ j : Fin (n + 1), if k.val = j.val + 1 then f j else 0) := by
    rw [Finset.sum_congr rfl fun j _ ↦ hpoint j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  change (∑ j : Fin (n + 1), f j) = _
  rw [hsum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by simp [f]) ?_) ?_
  · by_cases hk : k.val < n
    · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k.val + 1, by omega⟩]
      · simp [f]
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h1 ↦ absurd (Fin.ext h1) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hk]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h1 ↦ by omega
  · by_cases hk0 : 0 < k.val
    · rw [dite_eq_left hk0, Finset.sum_eq_single ⟨k.val - 1, by omega⟩]
      · simp [f, Nat.sub_add_cancel hk0]
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h2 ↦ absurd (Fin.ext (by dsimp only; omega)) hj
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hk0]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h2 ↦ by omega

/-- Row sum of `ProbabilityTheory.blockTridiagGen` at level `k = 0`. -/
lemma blockTridiagGen_rowSum_zero [∀ k, Fintype (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) (a : Φ 0) :
    ∑ y : (j : Fin (n + 1)) × Φ j, blockTridiagGen Q₁ Q₀ Q₂ ⟨0, a⟩ y =
      ∑ b : Φ 0, Q₁ 0 a b +
        if hn : 0 < n then ∑ b : Φ (⟨0, hn⟩ : Fin n).succ, Q₀ ⟨0, hn⟩ a b else 0 := by
  have hz : ∀ y : (j : Fin (n + 1)) × Φ j,
      y.1 ≠ 0 → y.1.val ≠ (0 : Fin (n + 1)).val + 1 → (0 : Fin (n + 1)).val ≠ y.1.val + 1 →
      blockTridiagGen Q₁ Q₀ Q₂ ⟨0, a⟩ y = 0 := by
    intro ⟨j, b⟩ hj h1 h2
    dsimp only at hj h1 h2
    have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp only [Fin.val_zero] at h1 h2
    apply blockTridiagGen_zero_of_abs_gt_one Q₁ Q₀ Q₂
    dsimp only; simp only [Fin.val_zero]; rw [lt_abs]; omega
  rw [sum_sigma_block (0 : Fin (n + 1)) hz]
  simp only [Fin.val_zero, blockTridiagGen_diag, lt_self_iff_false, ↓reduceDIte, add_zero]
  congr 1

/-- Row sum of `ProbabilityTheory.blockTridiagGen` at level `k = m.succ`. -/
lemma blockTridiagGen_rowSum_succ [∀ k, Fintype (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) (m : Fin n) (a : Φ m.succ) :
    ∑ y : (j : Fin (n + 1)) × Φ j, blockTridiagGen Q₁ Q₀ Q₂ ⟨m.succ, a⟩ y =
      (∑ b : Φ m.succ, Q₁ m.succ a b) +
        (if hm : m.val + 1 < n then
          ∑ b : Φ (⟨m.val + 1, hm⟩ : Fin n).succ, Q₀ ⟨m.val + 1, hm⟩ a b
        else 0) +
        ∑ b : Φ m.castSucc, Q₂ m a b := by
  have hz : ∀ y : (j : Fin (n + 1)) × Φ j,
      y.1 ≠ m.succ → y.1.val ≠ m.succ.val + 1 → m.succ.val ≠ y.1.val + 1 →
      blockTridiagGen Q₁ Q₀ Q₂ ⟨m.succ, a⟩ y = 0 := by
    intro ⟨j, b⟩ hj h1 h2
    dsimp only at hj h1 h2
    apply blockTridiagGen_zero_of_abs_gt_one Q₁ Q₀ Q₂
    dsimp only; rw [lt_abs]; omega
  rw [sum_sigma_block m.succ hz]
  have hm0 : 0 < m.succ.val := by simp
  rw [dite_eq_left hm0]
  simp only [blockTridiagGen_diag]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · by_cases hm : m.val + 1 < n
    · have hm' : m.succ.val < n := by simpa using hm
      rw [dite_eq_left hm', dite_eq_left hm]
      let k : Fin n := ⟨m.val + 1, hm⟩
      have hk_c : k.castSucc = m.succ := Fin.ext (by simp [k])
      have hk_s : k.succ = ⟨m.succ.val + 1, by omega⟩ := Fin.ext (by simp [k])
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hx : (⟨m.succ, a⟩ : (j : Fin (n + 1)) × Φ j) = ⟨k.castSucc, hk_c.symm ▸ a⟩ := by
        cases hk_c; rfl
      have hy : (⟨⟨m.succ.val + 1, by omega⟩, b⟩ : (j : Fin (n + 1)) × Φ j) =
          ⟨k.succ, hk_s.symm ▸ b⟩ := by
        cases hk_s; rfl
      rw [hx, hy, blockTridiagGen_up]
    · have hm' : ¬ m.succ.val < n := by simpa using hm
      rw [dite_eq_right hm', dite_eq_right hm]
  · have hm_c : m.castSucc = ⟨m.succ.val - 1, by omega⟩ := Fin.ext (by simp)
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hy : (⟨⟨m.succ.val - 1, by omega⟩, b⟩ : (j : Fin (n + 1)) × Φ j) =
        ⟨m.castSucc, hm_c ▸ b⟩ := by
      cases hm_c; rfl
    rw [hy, blockTridiagGen_down]

/-- Block characterization of `Matrix.IsMarkovGenerator` for `ProbabilityTheory.blockTridiagGen`. -/
theorem isMarkovGenerator_blockTridiagGen_iff [∀ k, Fintype (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) :
    (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator ↔
      (∀ k : Fin (n + 1), (Q₁ k).IsMetzler) ∧
      (∀ (k : Fin n) (i : Φ k.castSucc) (j : Φ k.succ), 0 ≤ Q₀ k i j) ∧
      (∀ (k : Fin n) (i : Φ k.succ) (j : Φ k.castSucc), 0 ≤ Q₂ k i j) ∧
      (∀ a : Φ 0, ∑ b : Φ 0, Q₁ 0 a b +
        (if hn : 0 < n then ∑ b : Φ (⟨0, hn⟩ : Fin n).succ, Q₀ ⟨0, hn⟩ a b else 0) = 0) ∧
      (∀ (m : Fin n) (a : Φ m.succ),
        (∑ b : Φ m.succ, Q₁ m.succ a b) +
        (if hm : m.val + 1 < n then
          ∑ b : Φ (⟨m.val + 1, hm⟩ : Fin n).succ, Q₀ ⟨m.val + 1, hm⟩ a b
        else 0) +
        ∑ b : Φ m.castSucc, Q₂ m a b = 0) := by
  classical
  constructor
  · intro hQ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [Matrix.isMetzler_iff]
      intro i j hij
      simpa only [blockTridiagGen_diag] using
        hQ.offDiag (i := ⟨k, i⟩) (j := ⟨k, j⟩) fun h ↦ hij (eq_of_heq (Sigma.mk.inj h).2)
    · intro k i j
      simpa only [blockTridiagGen_up] using
        hQ.offDiag (i := ⟨k.castSucc, i⟩) (j := ⟨k.succ, j⟩)
          (fun h ↦ absurd (Sigma.mk.inj h).1 (Fin.ext_iff.not.mpr (by simp)))
    · intro k i j
      simpa only [blockTridiagGen_down] using
        hQ.offDiag (i := ⟨k.succ, i⟩) (j := ⟨k.castSucc, j⟩)
          (fun h ↦ absurd (Sigma.mk.inj h).1 (Fin.ext_iff.not.mpr (by simp)))
    · intro a
      simpa only [blockTridiagGen_rowSum_zero] using hQ.row_sum ⟨0, a⟩
    · intro m a
      simpa only [blockTridiagGen_rowSum_succ] using hQ.row_sum ⟨m.succ, a⟩
  · rintro ⟨hM, h0, h2, hr0, hrs⟩
    rw [Matrix.isMarkovGenerator_iff]
    refine ⟨Matrix.isMetzler_iff.mpr fun ⟨i, a⟩ ⟨j, b⟩ hxy ↦ ?_, fun ⟨k, a⟩ ↦ ?_⟩
    · rw [blockTridiagGen_def]
      split_ifs with h1 h2' h3
      · dsimp only at h1; subst h1
        exact (hM i).offDiag fun hab ↦ hxy (by subst hab; rfl)
      · exact h0 _ _ _
      · exact h2 _ _ _
      · exact le_rfl
    · refine Fin.cases ?_ (fun m ↦ ?_) k a
      · intro b; rw [blockTridiagGen_rowSum_zero]; exact hr0 b
      · intro b; rw [blockTridiagGen_rowSum_succ]; exact hrs m b

section RgRecursion

variable [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]

/-- Auxiliary recursion defining the backward UL-type `U`-measure blocks. -/
@[expose] noncomputable def rgUAux (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) :
    ∀ (d : ℕ) (k : Fin (n + 1)), n - k.val = d → Matrix (Φ k) (Φ k) ℝ
  | 0, k, _ => Q₁ k
  | d + 1, k, hk =>
      let m : Fin n := ⟨k.val, by omega⟩
      have hm0 : m.castSucc = k := Fin.ext rfl
      have hm1 : n - m.succ.val = d := by simp only [m, Fin.val_succ]; omega
      let Unext := rgUAux Q₁ Q₀ Q₂ d m.succ hm1
      hm0 ▸ (Q₁ m.castSucc + Q₀ m * (-Unext)⁻¹ * Q₂ m)

private lemma rgUAux_proof_irrel (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (k : Fin (n + 1)) (h₁ : n - k.val = d₁) (h₂ : n - k.val = d₂) :
    rgUAux Q₁ Q₀ Q₂ d₁ k h₁ = rgUAux Q₁ Q₀ Q₂ d₂ k h₂ := by
  subst hd; rfl

/-- Backward UL-type `U`-measure block `U_k` for level `k : Fin (n + 1)`. -/
@[expose] noncomputable def rgU (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin (n + 1)) : Matrix (Φ k) (Φ k) ℝ :=
  rgUAux Q₁ Q₀ Q₂ (n - k.val) k rfl

/-- Boundary equality `U_n = Q₁ n` at the top level. -/
@[simp, grind =]
theorem rgU_last (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) :
    rgU Q₁ Q₀ Q₂ (Fin.last n) = Q₁ (Fin.last n) :=
  rgUAux_proof_irrel Q₁ Q₀ Q₂ (Nat.sub_self n) (Fin.last n) rfl (Nat.sub_self n)

private lemma rgUAux_succ (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (d : ℕ) (k : Fin n) (hk : n - k.castSucc.val = d + 1)
    (hk1 : n - k.succ.val = d) :
    rgUAux Q₁ Q₀ Q₂ (d + 1) k.castSucc hk =
      Q₁ k.castSucc + Q₀ k * (-rgUAux Q₁ Q₀ Q₂ d k.succ hk1)⁻¹ * Q₂ k := by
  dsimp only [rgUAux]
  have hsub : ∀ h' : n - k.succ.val = d,
      rgUAux Q₁ Q₀ Q₂ d k.succ h' = rgUAux Q₁ Q₀ Q₂ d k.succ hk1 :=
    fun h' ↦ rgUAux_proof_irrel Q₁ Q₀ Q₂ rfl k.succ h' hk1
  rw [hsub]
  rfl

/-- Backward recursion `U_k = Q₁ k + Q₀ k (-U_{k+1})⁻¹ Q₂ k` for `k : Fin n`. -/
@[simp, grind =]
theorem rgU_castSucc (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) (k : Fin n) :
    rgU Q₁ Q₀ Q₂ k.castSucc = Q₁ k.castSucc + Q₀ k * (-rgU Q₁ Q₀ Q₂ k.succ)⁻¹ * Q₂ k := by
  have hk : n - k.castSucc.val = (n - k.val - 1) + 1 := by simp only [Fin.val_castSucc]; omega
  have hk1 : n - k.succ.val = n - k.val - 1 := by simp only [Fin.val_succ]; omega
  rw [rgU, rgUAux_proof_irrel Q₁ Q₀ Q₂ hk k.castSucc rfl hk, rgUAux_succ Q₁ Q₀ Q₂ _ k hk hk1]
  rw [rgU, rgUAux_proof_irrel Q₁ Q₀ Q₂ hk1 k.succ rfl hk1]

/-- UL-type `R`-measure block `R_k = Q₀ k (-U_{k+1})⁻¹` for `k : Fin n`. -/
@[expose] noncomputable def rgR (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin n) : Matrix (Φ k.castSucc) (Φ k.succ) ℝ :=
  Q₀ k * (-rgU Q₁ Q₀ Q₂ k.succ)⁻¹

/-- Definitional equation for `ProbabilityTheory.rgR`. -/
lemma rgR_def (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) (k : Fin n) :
    rgR Q₁ Q₀ Q₂ k = Q₀ k * (-rgU Q₁ Q₀ Q₂ k.succ)⁻¹ := rfl

/-- UL-type `G`-measure block `G_k = (-U_{k+1})⁻¹ Q₂ k` for `k : Fin n`. -/
@[expose] noncomputable def rgG (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin n) : Matrix (Φ k.succ) (Φ k.castSucc) ℝ :=
  (-rgU Q₁ Q₀ Q₂ k.succ)⁻¹ * Q₂ k

/-- Definitional equation for `ProbabilityTheory.rgG`. -/
lemma rgG_def (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) (k : Fin n) :
    rgG Q₁ Q₀ Q₂ k = (-rgU Q₁ Q₀ Q₂ k.succ)⁻¹ * Q₂ k := rfl

/-- Upper triangular `R`-factor matrix `R_U` on `(k : Fin (n + 1)) × Φ k`. -/
@[expose] noncomputable def rgUpperR (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) :
    Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ :=
  fun x y ↦
    if h : x.1.val + 1 = y.1.val then
      let k : Fin n := ⟨x.1.val, by omega⟩
      have hx : x.1 = k.castSucc := Fin.ext rfl
      have hy : y.1 = k.succ := Fin.ext (by simp [k, h])
      rgR Q₁ Q₀ Q₂ k (hx ▸ x.2) (hy ▸ y.2)
    else 0

/-- Block-diagonal `U`-factor matrix `U_D` on `(k : Fin (n + 1)) × Φ k`. -/
@[expose] noncomputable def rgDiagU (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) :
    Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ :=
  fun x y ↦
    if h : x.1 = y.1 then rgU Q₁ Q₀ Q₂ x.1 x.2 (h.symm ▸ y.2) else 0

/-- Lower triangular `G`-factor matrix `G_L` on `(k : Fin (n + 1)) × Φ k`. -/
@[expose] noncomputable def rgLowerG (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ) :
    Matrix ((k : Fin (n + 1)) × Φ k) ((k : Fin (n + 1)) × Φ k) ℝ :=
  fun x y ↦
    if h : y.1.val + 1 = x.1.val then
      let k : Fin n := ⟨y.1.val, by omega⟩
      have hx : x.1 = k.succ := Fin.ext (by simp [k, h])
      have hy : y.1 = k.castSucc := Fin.ext rfl
      rgG Q₁ Q₀ Q₂ k (hx ▸ x.2) (hy ▸ y.2)
    else 0

/-- Superdiagonal upward block evaluation of `ProbabilityTheory.rgUpperR`. -/
@[simp, grind =]
theorem rgUpperR_up (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin n) (a : Φ k.castSucc) (b : Φ k.succ) :
    rgUpperR Q₁ Q₀ Q₂ ⟨k.castSucc, a⟩ ⟨k.succ, b⟩ = rgR Q₁ Q₀ Q₂ k a b := by
  have h1 : k.castSucc.val + 1 = k.succ.val := by simp
  rw [rgUpperR, dite_eq_left h1]; rfl

/-- Off-superdiagonal entries of `ProbabilityTheory.rgUpperR` vanish. -/
theorem rgUpperR_eq_zero (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    {x y : (k : Fin (n + 1)) × Φ k} (h : x.1.val + 1 ≠ y.1.val) :
    rgUpperR Q₁ Q₀ Q₂ x y = 0 := by
  rw [rgUpperR, dite_eq_right h]

/-- Diagonal block evaluation of `ProbabilityTheory.rgDiagU`. -/
@[simp, grind =]
theorem rgDiagU_diag (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin (n + 1)) (a b : Φ k) :
    rgDiagU Q₁ Q₀ Q₂ ⟨k, a⟩ ⟨k, b⟩ = rgU Q₁ Q₀ Q₂ k a b := by
  simp only [rgDiagU, ↓reduceDIte]

/-- Off-diagonal block entries of `ProbabilityTheory.rgDiagU` vanish. -/
theorem rgDiagU_eq_zero (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    {x y : (k : Fin (n + 1)) × Φ k} (h : x.1 ≠ y.1) :
    rgDiagU Q₁ Q₀ Q₂ x y = 0 := by
  rw [rgDiagU, dite_eq_right h]

/-- Subdiagonal downward block evaluation of `ProbabilityTheory.rgLowerG`. -/
@[simp, grind =]
theorem rgLowerG_down (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin n) (a : Φ k.succ) (b : Φ k.castSucc) :
    rgLowerG Q₁ Q₀ Q₂ ⟨k.succ, a⟩ ⟨k.castSucc, b⟩ = rgG Q₁ Q₀ Q₂ k a b := by
  have h2 : k.castSucc.val + 1 = k.succ.val := by simp
  rw [rgLowerG, dite_eq_left h2]; rfl

/-- Off-subdiagonal entries of `ProbabilityTheory.rgLowerG` vanish. -/
theorem rgLowerG_eq_zero (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    {x y : (k : Fin (n + 1)) × Φ k} (h : y.1.val + 1 ≠ x.1.val) :
    rgLowerG Q₁ Q₀ Q₂ x y = 0 := by
  rw [rgLowerG, dite_eq_right h]

end RgRecursion

section BackwardInduction

variable {n : ℕ} {Φ : Fin (n + 1) → Type u}
  {Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ}
  {Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ}
  {Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ}

private def UpperStep (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin (n + 1)) (x y : (j : Fin (n + 1)) × Φ j) : Prop :=
  k.val ≤ x.1.val ∧ k.val ≤ y.1.val ∧ x ≠ y ∧ 0 < blockTridiagGen Q₁ Q₀ Q₂ x y

private def UpperReaches (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (k : Fin (n + 1)) (u v : Φ k) : Prop :=
  Relation.ReflTransGen (UpperStep Q₁ Q₀ Q₂ k) ⟨k, u⟩ ⟨k, v⟩

private lemma exists_list_chain_of_reflTransGen {α : Type*} {r : α → α → Prop} {x y : α}
    (h : Relation.ReflTransGen r x y) :
    ∃ l : List α, l.IsChain r ∧ l.head? = some x ∧ l.getLast? = some y := by
  induction h with
  | refl => exact ⟨[x], List.IsChain.singleton x, rfl, rfl⟩
  | @tail b c _ hbc ih =>
    rcases ih with ⟨l, hc, hh, hl⟩
    refine ⟨l ++ [c], ?_, ?_, ?_⟩
    · refine List.IsChain.append hc (List.IsChain.singleton c) fun a ha b' hb' ↦ ?_
      rw [hl, Option.mem_some_iff] at ha; rw [List.head?_cons, Option.mem_some_iff] at hb'
      subst ha hb'; exact hbc
    · cases l with
      | nil => simp at hl
      | cons a t => simpa using hh
    · simp

private lemma reflTransGen_of_list_chain {α : Type*} {r : α → α → Prop} :
    ∀ (l : List α), l.IsChain r → ∀ {x y : α},
      l.head? = some x → l.getLast? = some y → Relation.ReflTransGen r x y
  | [], _, _, _, hh, _ => by simp at hh
  | [a], _, x, y, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    subst hh hl; exact Relation.ReflTransGen.refl
  | a :: b :: t, hc, x, y, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    rw [List.isChain_cons_cons] at hc
    exact Relation.ReflTransGen.head hc.1
      (reflTransGen_of_list_chain (b :: t) hc.2 rfl
        (by simpa only [List.getLast?_cons_cons] using hl))

private lemma upperStep_abs_diff_le_one {k : Fin (n + 1)} {x y : (j : Fin (n + 1)) × Φ j}
    (h : UpperStep Q₁ Q₀ Q₂ k x y) :
    x.1 = y.1 ∨ x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val := by
  by_contra hnot
  push Not at hnot
  have hgt : 1 < |(x.1.val : ℤ) - y.1.val| := by
    rw [lt_abs]; have := Fin.ext_iff.not.mp hnot.1; omega
  have h0 := blockTridiagGen_zero_of_abs_gt_one Q₁ Q₀ Q₂ hgt
  linarith [h.2.2.2]

private lemma mem_of_getLast?_eq {α : Type*} :
    ∀ {l : List α} {x : α}, l.getLast? = some x → x ∈ l
  | [], _, h => by simp at h
  | [a], x, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h; exact List.mem_cons_self
  | a :: b :: t, x, h => by
    rw [List.getLast?_cons_cons] at h
    exact List.mem_cons_of_mem a (mem_of_getLast?_eq h)

private lemma pred_of_mem_takeWhile {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: t, x, h => by
    rw [List.takeWhile_cons] at h
    split_ifs at h with hp
    · rcases List.mem_cons.mp h with rfl | hx
      · exact hp
      · exact pred_of_mem_takeWhile p hx
    · simp at h

private lemma not_pred_head_dropWhile {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (h : l.dropWhile p ≠ []), p ((l.dropWhile p).head h) = false
  | [], h => absurd rfl h
  | a :: t, h => by
    by_cases hp : p a = true
    · have hdrop : (a :: t).dropWhile p = t.dropWhile p := by
        rw [List.dropWhile_cons, ite_eq_left_iff.mpr fun h' ↦ absurd hp h']
      have ht : t.dropWhile p ≠ [] := fun hemp ↦ h (hdrop.trans hemp)
      simp only [hdrop]
      exact not_pred_head_dropWhile p t ht
    · have hdrop : (a :: t).dropWhile p = a :: t := by
        rw [List.dropWhile_cons, ite_eq_right_iff.mpr fun h' ↦ absurd h' hp]
      simp only [hdrop, List.head_cons]
      exact Bool.eq_false_iff.mpr hp

private lemma block_diag_congr {n : ℕ} {Φ : Fin (n + 1) → Type u}
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    {j k : Fin (n + 1)} (h : j = k) (a b : Φ k) :
    Q₁ k a b = Q₁ j (h ▸ a) (h ▸ b) := by subst h; rfl

private lemma sum_fin_congr {n : ℕ} {Φ : Fin (n + 1) → Type u} [∀ k, Fintype (Φ k)]
    {j k : Fin (n + 1)} (h : j = k) (f : Φ j → ℝ) :
    (∑ b : Φ k, f (h ▸ b)) = ∑ b : Φ j, f b := by subst h; rfl

private lemma vec_eq_of_fin_eq {n : ℕ} {Φ : Fin (n + 1) → Type u}
    {j k : Fin (n + 1)} (h : j = k) (v : Φ j → ℝ) (a : Φ k) :
    (h ▸ v) a = v (h ▸ a) := by subst h; rfl

private lemma reflTransGen_mono {α : Type*} {r q : α → α → Prop}
    (hp : ∀ a b, r a b → q a b) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen q a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (hp _ _ hbc)

private lemma rgU_zero_succ_apply [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ)
    (Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ)
    (Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ)
    (hn : 0 < n) (a c : Φ 0) :
    let r : Fin n := ⟨0, hn⟩
    rgU Q₁ Q₀ Q₂ 0 a c =
      Q₁ 0 a c + (Q₀ r * (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ * Q₂ r) a c := by
  intro r
  exact congrFun (congrFun (rgU_castSucc Q₁ Q₀ Q₂ r) a) c

private lemma prod_neg_rgU_inv_nonneg [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    {Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ}
    {Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ}
    {Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ}
    (h0 : ∀ (k : Fin n) (i : Φ k.castSucc) (j : Φ k.succ), 0 ≤ Q₀ k i j)
    (h2 : ∀ (k : Fin n) (i : Φ k.succ) (j : Φ k.castSucc), 0 ≤ Q₂ k i j)
    (r : Fin n) (hinv : ∀ v u : Φ r.succ, 0 ≤ (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ v u)
    (a c : Φ r.castSucc) :
    0 ≤ (Q₀ r * (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ * Q₂ r) a c := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_nonneg fun u _ ↦ mul_nonneg
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg (h0 r a v) (hinv v u)) (h2 r u c)

private lemma prod_neg_rgU_inv_pos [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    {Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ}
    {Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ}
    {Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ}
    (h0 : ∀ (k : Fin n) (i : Φ k.castSucc) (j : Φ k.succ), 0 ≤ Q₀ k i j)
    (h2 : ∀ (k : Fin n) (i : Φ k.succ) (j : Φ k.castSucc), 0 ≤ Q₂ k i j)
    (r : Fin n) (hinv : ∀ v u : Φ r.succ, 0 ≤ (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ v u)
    {a : Φ r.castSucc} {u' v' : Φ r.succ} {c : Φ r.castSucc}
    (hQ0 : 0 < Q₀ r a u') (hinv_pos : 0 < (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ u' v')
    (hQ2 : 0 < Q₂ r v' c) :
    0 < (Q₀ r * (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ * Q₂ r) a c := by
  simp only [Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos (mul_pos hQ0 hinv_pos) hQ2) ?_
  have hinner : Q₀ r a u' * (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ u' v' ≤
      ∑ d : Φ r.succ, Q₀ r a d * (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ d v' :=
    Finset.single_le_sum (fun d _ ↦ mul_nonneg (h0 r a d) (hinv d v')) (Finset.mem_univ u')
  refine le_trans (mul_le_mul_of_nonneg_right hinner (h2 r v' c)) ?_
  exact Finset.single_le_sum (fun u _ ↦ mul_nonneg
    (Finset.sum_nonneg fun d _ ↦ mul_nonneg (h0 r a d) (hinv d u)) (h2 r u c))
    (Finset.mem_univ v')

private lemma rgG_mulVec_one_of_eq [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    {Q₁ : ∀ k : Fin (n + 1), Matrix (Φ k) (Φ k) ℝ}
    {Q₀ : ∀ k : Fin n, Matrix (Φ k.castSucc) (Φ k.succ) ℝ}
    {Q₂ : ∀ k : Fin n, Matrix (Φ k.succ) (Φ k.castSucc) ℝ} (k : Fin n)
    (hU : IsUnit (-rgU Q₁ Q₀ Q₂ k.succ))
    (hrow : (-rgU Q₁ Q₀ Q₂ k.succ) *ᵥ 1 = Q₂ k *ᵥ 1) :
    rgG Q₁ Q₀ Q₂ k *ᵥ 1 = 1 := by
  rw [rgG_def, ← Matrix.mulVec_mulVec, ← hrow]
  have h1 := congrArg (· *ᵥ (1 : Φ k.succ → ℝ))
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU))
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h1
  exact h1

private lemma exists_takeWhile_bridge {α : Type*} {r : α → α → Prop}
    (p : α → Bool) {x₀ y₀ : α} {rest : List α}
    (hc : (x₀ :: rest).IsChain r) (hp0 : p x₀ = true)
    (hl : (x₀ :: rest).getLast? = some y₀) (hpy : p y₀ = false) :
    ∃ (above after : List α) (z_last z_head : α),
      above.IsChain r ∧ after.IsChain r ∧
      above.head? = some x₀ ∧ above.getLast? = some z_last ∧
      after.head? = some z_head ∧ after.getLast? = some y₀ ∧
      (∀ z ∈ above, p z = true) ∧ p z_last = true ∧ p z_head = false ∧
      r z_last z_head ∧ after.length ≤ rest.length := by
  let l := x₀ :: rest
  let above := l.takeWhile p
  let after := l.dropWhile p
  have habove_eq : above = x₀ :: rest.takeWhile p := by
    simp only [above, l, List.takeWhile_cons, hp0, ↓reduceIte]
  have hdecomp : l = above ++ after := (List.takeWhile_append_dropWhile).symm
  have hafter_ne : after ≠ [] := by
    intro hemp
    have hmem_last : y₀ ∈ l := mem_of_getLast?_eq hl
    rw [hdecomp, hemp, List.append_nil] at hmem_last
    have hp_last := pred_of_mem_takeWhile p hmem_last
    rw [hp_last] at hpy; cases hpy
  have habove_ne : above ≠ [] := by rw [habove_eq]; simp
  have hchain_split : (above ++ after).IsChain r := by rw [← hdecomp]; exact hc
  refine ⟨above, after, above.getLast habove_ne, after.head hafter_ne,
    hchain_split.left_of_append, hchain_split.right_of_append,
    by rw [habove_eq]; rfl, List.getLast?_eq_some_getLast habove_ne,
    List.head?_eq_some_head hafter_ne, ?_,
    fun z hz ↦ pred_of_mem_takeWhile p hz,
    pred_of_mem_takeWhile p (List.getLast_mem habove_ne),
    not_pred_head_dropWhile p l hafter_ne,
    List.IsChain.rel_getLast_head_of_append hchain_split habove_ne hafter_ne, ?_⟩
  · have hl' : l.getLast? = some y₀ := hl
    rw [hdecomp, List.getLast?_append_of_ne_nil _ hafter_ne] at hl'
    exact hl'
  · have hlen_sum : l.length = above.length + after.length := by rw [hdecomp, List.length_append]
    have hab_pos : 0 < above.length := List.length_pos_of_ne_nil habove_ne
    simp only [l, List.length_cons] at hlen_sum
    omega

private lemma upperReaches_of_chain_last [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    {u v : Φ (Fin.last n)} (hu : UpperReaches Q₁ Q₀ Q₂ (Fin.last n) u v) :
    Relation.ReflTransGen
      (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ (Fin.last n) a b) u v := by
  obtain ⟨l, hc, hh, hl⟩ := exists_list_chain_of_reflTransGen hu
  clear hu
  induction l generalizing u v with
  | nil => simp at hh
  | cons a t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      have huv : u = v := eq_of_heq (Sigma.mk.inj hl).2
      subst huv; exact Relation.ReflTransGen.refl
    | cons y rest =>
      rw [List.isChain_cons_cons] at hc
      have hyle : y.1.val ≤ n := Nat.lt_succ_iff.mp y.1.isLt
      have hy1 : y.1 = Fin.last n := Fin.ext (by
        have := hc.1.2.1; simp only [Fin.val_last] at this ⊢; omega)
      rcases y with ⟨j, w⟩
      dsimp only at hy1; subst hy1
      have huw_ne : u ≠ w := fun h ↦ hc.1.2.2.1 (by subst h; rfl)
      have huw_pos : 0 < rgU Q₁ Q₀ Q₂ (Fin.last n) u w := by
        rw [rgU_last]
        simpa only [blockTridiagGen_diag] using hc.1.2.2.2
      exact Relation.ReflTransGen.head ⟨huw_ne, huw_pos⟩
        (ih hc.2 rfl (by simpa only [List.getLast?_cons_cons] using hl))

private lemma upperReaches_of_chain_castSucc [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (h0 : ∀ (k : Fin n) (i : Φ k.castSucc) (j : Φ k.succ), 0 ≤ Q₀ k i j)
    (h2 : ∀ (k : Fin n) (i : Φ k.succ) (j : Φ k.castSucc), 0 ≤ Q₂ k i j)
    (m : Fin n)
    (hMetz : (Q₁ m.castSucc).IsMetzler)
    (hM_succ : (-rgU Q₁ Q₀ Q₂ m.succ).IsNonsingularMMatrix)
    (hIH_succ : ∀ u' v' : Φ m.succ, UpperReaches Q₁ Q₀ Q₂ m.succ u' v' →
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ m.succ a b) u' v')
    {u v : Φ m.castSucc} (hu : UpperReaches Q₁ Q₀ Q₂ m.castSucc u v) :
    Relation.ReflTransGen
      (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ m.castSucc a b) u v := by
  obtain ⟨l, hc, hh, hl⟩ := exists_list_chain_of_reflTransGen hu
  have hstrong : ∀ (len : ℕ) (l : List ((j : Fin (n + 1)) × Φ j)),
      l.length = len →
      l.IsChain (UpperStep Q₁ Q₀ Q₂ m.castSucc) →
      ∀ u v : Φ m.castSucc, l.head? = some ⟨m.castSucc, u⟩ → l.getLast? = some ⟨m.castSucc, v⟩ →
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ m.castSucc a b) u v := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro l hlen hc u v hh hl
      cases l with
      | nil => simp at hh
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        cases t with
        | nil =>
          simp only [List.getLast?_singleton, Option.some.injEq] at hl
          have huv : u = v := eq_of_heq (Sigma.mk.inj hl).2
          subst huv; exact Relation.ReflTransGen.refl
        | cons y rest =>
          rw [List.isChain_cons_cons] at hc
          by_cases hy0 : y.1 = m.castSucc
          · rcases y with ⟨j, w⟩
            dsimp only at hy0; subst hy0
            have huw_ne : u ≠ w := fun h ↦ hc.1.2.2.1 (by subst h; rfl)
            have huw_pos : 0 < rgU Q₁ Q₀ Q₂ m.castSucc u w := by
              rw [rgU_castSucc, Matrix.add_apply]
              have hQ1 : 0 < Q₁ m.castSucc u w := by
                simpa only [blockTridiagGen_diag] using hc.1.2.2.2
              linarith [prod_neg_rgU_inv_nonneg h0 h2 m hM_succ.inv_nonneg u w]
            exact Relation.ReflTransGen.head ⟨huw_ne, huw_pos⟩
              (ih (⟨m.castSucc, w⟩ :: rest).length (by simp [← hlen])
                (⟨m.castSucc, w⟩ :: rest) rfl hc.2 w v rfl
                (by simpa only [List.getLast?_cons_cons] using hl))
          · have hdiff := upperStep_abs_diff_le_one hc.1
            have hy1_val : y.1.val = m.succ.val := by
              have hle := hc.1.2.1
              have hne_val : m.castSucc.val ≠ y.1.val := fun h ↦ hy0 (Fin.ext h.symm)
              simp only [Fin.val_castSucc, Fin.val_succ] at hle hne_val hdiff ⊢
              omega
            have hy1 : y.1 = m.succ := Fin.ext hy1_val
            rcases y with ⟨jy, u'⟩
            dsimp only at hy1; subst hy1
            let p : (j : Fin (n + 1)) × Φ j → Bool := fun z ↦ decide (m.castSucc.val < z.1.val)
            obtain ⟨above, after, z_last, z_head, habove_chain0, hafter_chain, habove_head0,
              habove_last0, hafter_head0, hafter_last, habove_p, hz_last_p, hz_head_p, hbridge,
              hafter_le⟩ := exists_takeWhile_bridge p hc.2 (by simp [p])
                (by simpa only [List.getLast?_cons_cons] using hl) (by simp [p])
            have hz_last_gt : m.castSucc.val < z_last.1.val :=
              of_decide_eq_true (by simpa [p] using hz_last_p)
            have hz_head_not_gt : ¬ (m.castSucc.val < z_head.1.val) :=
              of_decide_eq_false (by simpa [p] using hz_head_p)
            have hz_head_1 : z_head.1 = m.castSucc := Fin.ext (by
              have hle := hbridge.2.1
              simp only [Fin.val_castSucc] at hle hz_head_not_gt ⊢; omega)
            have hz_last_1 : z_last.1 = m.succ := Fin.ext (by
              have hd := upperStep_abs_diff_le_one hbridge
              have : z_head.1.val = m.castSucc.val := by rw [hz_head_1]
              simp only [Fin.val_succ, Fin.val_castSucc] at *; omega)
            rcases hz_last_eq : z_last with ⟨jl, v'⟩
            have hjl : jl = m.succ := (congrArg Sigma.fst hz_last_eq).symm.trans hz_last_1
            subst hjl
            rcases hz_head_eq : z_head with ⟨jh, w⟩
            have hjh : jh = m.castSucc := (congrArg Sigma.fst hz_head_eq).symm.trans hz_head_1
            subst hjh
            have hbridge' : UpperStep Q₁ Q₀ Q₂ m.castSucc ⟨m.succ, v'⟩ ⟨m.castSucc, w⟩ := by
              simpa only [hz_last_eq, hz_head_eq] using hbridge
            have hafter_len : after.length < len := by
              simp only [List.length_cons] at hlen; omega
            have hwv : Relation.ReflTransGen
                (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ m.castSucc a b) w v :=
              ih after.length hafter_len after rfl hafter_chain w v
                (by simpa only [hz_head_eq] using hafter_head0) hafter_last
            by_cases huw : u = w
            · subst huw; exact hwv
            · have habove_chain : above.IsChain (UpperStep Q₁ Q₀ Q₂ m.succ) := by
                refine habove_chain0.imp_of_mem_imp fun x1 x2 hx1 hx2 hstep ↦ ?_
                have hx1_gt : m.castSucc.val < x1.1.val :=
                  of_decide_eq_true (by simpa [p] using habove_p x1 hx1)
                have hx2_gt : m.castSucc.val < x2.1.val :=
                  of_decide_eq_true (by simpa [p] using habove_p x2 hx2)
                refine ⟨?_, ?_, hstep.2.2⟩
                · simp only [Fin.val_castSucc, Fin.val_succ] at hx1_gt ⊢; omega
                · simp only [Fin.val_castSucc, Fin.val_succ] at hx2_gt ⊢; omega
              have hupper_succ : UpperReaches Q₁ Q₀ Q₂ m.succ u' v' :=
                reflTransGen_of_list_chain above habove_chain habove_head0
                  (by simpa only [hz_last_eq] using habove_last0)
              have hpath_adj : Relation.ReflTransGen (-rgU Q₁ Q₀ Q₂ m.succ).OffDiagAdj u' v' := by
                refine reflTransGen_mono (fun a b hab ↦ ⟨hab.1, ?_⟩)
                  (hIH_succ u' v' hupper_succ)
                simp only [Matrix.neg_apply, neg_ne_zero]; exact hab.2.ne'
              have hinv_pos : 0 < (-rgU Q₁ Q₀ Q₂ m.succ)⁻¹ u' v' :=
                hM_succ.inv_pos_of_reachable hpath_adj
              have hQ0_pos : 0 < Q₀ m u u' := by
                simpa only [blockTridiagGen_up] using hc.1.2.2.2
              have hQ2_pos : 0 < Q₂ m v' w := by
                simpa only [blockTridiagGen_down] using hbridge'.2.2.2
              have hprod_pos := prod_neg_rgU_inv_pos h0 h2 m hM_succ.inv_nonneg
                hQ0_pos hinv_pos hQ2_pos
              have huw_pos : 0 < rgU Q₁ Q₀ Q₂ m.castSucc u w := by
                rw [rgU_castSucc, Matrix.add_apply]
                linarith [hMetz.offDiag huw]
              exact Relation.ReflTransGen.head ⟨huw, huw_pos⟩ hwv
  exact hstrong l.length l rfl hc u v hh hl

private lemma isChain_upperStep_of_ge {k : Fin (n + 1)} :
    ∀ (l : List ((j : Fin (n + 1)) × Φ j)),
      l.IsChain (fun x y ↦ x ≠ y ∧ 0 < blockTridiagGen Q₁ Q₀ Q₂ x y) →
      (∀ z ∈ l, k.val ≤ z.1.val) →
      ∀ {x y : (j : Fin (n + 1)) × Φ j},
      l.head? = some x → l.getLast? = some y →
      Relation.ReflTransGen (UpperStep Q₁ Q₀ Q₂ k) x y
  | [], _, _, _, _, hh, _ => by simp at hh
  | [a], _, _, x, y, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    subst hh hl; exact Relation.ReflTransGen.refl
  | a :: b :: t, hc, hge, x, y, hh, hl => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    rw [List.isChain_cons_cons] at hc
    have hstep : UpperStep Q₁ Q₀ Q₂ k a b :=
      ⟨hge a (List.mem_cons_self), hge b (List.mem_cons_of_mem a (List.mem_cons_self)), hc.1⟩
    have hrest := isChain_upperStep_of_ge (b :: t) hc.2
      (fun z hz ↦ hge z (List.mem_cons_of_mem a hz)) rfl
      (by simpa only [List.getLast?_cons_cons] using hl)
    exact Relation.ReflTransGen.head hstep hrest

private lemma neg_rgU_succ_mmatrix_of_step [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0))
    (h2 : ∀ (k : Fin n) (i : Φ k.succ) (j : Φ k.castSucc), 0 ≤ Q₂ k i j)
    (m : Fin n)
    (hMetz : (rgU Q₁ Q₀ Q₂ m.succ).IsMetzler)
    (hrow_eq : (-rgU Q₁ Q₀ Q₂ m.succ) *ᵥ 1 = Q₂ m *ᵥ 1)
    (hreach_u : ∀ u v : Φ m.succ, UpperReaches Q₁ Q₀ Q₂ m.succ u v →
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ m.succ a b) u v) :
    (-rgU Q₁ Q₀ Q₂ m.succ).IsNonsingularMMatrix := by
  have hZ : (-rgU Q₁ Q₀ Q₂ m.succ).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    simp only [Matrix.neg_apply, neg_nonpos]; exact hMetz.offDiag hij
  have hrow_nn : ∀ u : Φ m.succ, 0 ≤ ((-rgU Q₁ Q₀ Q₂ m.succ) *ᵥ 1) u := by
    intro u
    rw [hrow_eq]
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun c _ ↦ h2 m u c
  refine hZ.isNonsingularMMatrix_of_reachable hrow_nn fun u ↦ ?_
  obtain ⟨w0⟩ := hne0
  have hQ_reach := hirr.forall_reflTransGen_ne_and_pos
    (fun _ _ hxy ↦ hQ.offDiag hxy) ⟨m.succ, u⟩ ⟨0, w0⟩
  obtain ⟨l, hc, hh, hl⟩ := exists_list_chain_of_reflTransGen hQ_reach
  cases l with
  | nil => simp at hh
  | cons x₀ rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    let p : (j : Fin (n + 1)) × Φ j → Bool := fun z ↦ decide (m.succ.val ≤ z.1.val)
    obtain ⟨pref, _, z_last, z_head, hpref_chain, _, hpref_head, hpref_last0, _, _,
      hpref_p, hz_last_p, hz_head_p, hbridge, _⟩ :=
      exists_takeWhile_bridge p hc (by simp [p]) hl (by simp [p])
    have hz_last_ge : m.succ.val ≤ z_last.1.val :=
      of_decide_eq_true (by simpa [p] using hz_last_p)
    have hz_head_lt : z_head.1.val < m.succ.val :=
      Nat.lt_of_not_ge (of_decide_eq_false (by simpa [p] using hz_head_p))
    have hz_last_1 : z_last.1 = m.succ := Fin.ext (by
      have hstep : UpperStep Q₁ Q₀ Q₂ 0 z_last z_head :=
        ⟨Nat.zero_le z_last.1.val, Nat.zero_le z_head.1.val, hbridge⟩
      have hd := upperStep_abs_diff_le_one hstep
      omega)
    have hz_head_1 : z_head.1 = m.castSucc := Fin.ext (by
      have hstep : UpperStep Q₁ Q₀ Q₂ 0 z_last z_head :=
        ⟨Nat.zero_le z_last.1.val, Nat.zero_le z_head.1.val, hbridge⟩
      have hd := upperStep_abs_diff_le_one hstep
      have : z_last.1.val = m.succ.val := by rw [hz_last_1]
      simp only [Fin.val_succ, Fin.val_castSucc] at *; omega)
    rcases hz_last_eq : z_last with ⟨jl, b⟩
    have hjl : jl = m.succ := (congrArg Sigma.fst hz_last_eq).symm.trans hz_last_1
    subst hjl
    rcases hz_head_eq : z_head with ⟨jh, c⟩
    have hjh : jh = m.castSucc := (congrArg Sigma.fst hz_head_eq).symm.trans hz_head_1
    subst hjh
    have hreach_mb : UpperReaches Q₁ Q₀ Q₂ m.succ u b :=
      isChain_upperStep_of_ge pref hpref_chain
        (fun z hz ↦ of_decide_eq_true (by simpa [p] using hpref_p z hz))
        hpref_head (by simpa only [hz_last_eq] using hpref_last0)
    refine ⟨b, ?_, ?_⟩
    · refine reflTransGen_mono (fun x y hxy ↦ ⟨hxy.1, ?_⟩) (hreach_u u b hreach_mb)
      simp only [Matrix.neg_apply, neg_ne_zero]; exact hxy.2.ne'
    · rw [hrow_eq]
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      have hQ2_bc : 0 < Q₂ m b c := by
        have hb' : 0 < blockTridiagGen Q₁ Q₀ Q₂ ⟨m.succ, b⟩ ⟨m.castSucc, c⟩ := by
          simpa only [hz_last_eq, hz_head_eq] using hbridge.2
        simpa only [blockTridiagGen_down] using hb'
      exact lt_of_lt_of_le hQ2_bc (Finset.single_le_sum (fun d _ ↦ h2 m b d) (Finset.mem_univ c))

private lemma neg_rgU_succ_mmatrix_of_eq [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0))
    (h2 : ∀ (k : Fin n) (i : Φ k.succ) (j : Φ k.castSucc), 0 ≤ Q₂ k i j)
    (m : Fin n) {k : Fin (n + 1)} (hk : m.succ = k)
    (hMetz : (rgU Q₁ Q₀ Q₂ k).IsMetzler)
    (hrow_eq : (-rgU Q₁ Q₀ Q₂ k) *ᵥ 1 = hk ▸ (Q₂ m *ᵥ 1))
    (hreach_u : ∀ u v : Φ k, UpperReaches Q₁ Q₀ Q₂ k u v →
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ k a b) u v) :
    (-rgU Q₁ Q₀ Q₂ k).IsNonsingularMMatrix := by
  subst hk
  exact neg_rgU_succ_mmatrix_of_step hQ hirr hne0 h2 m hMetz hrow_eq hreach_u

private lemma no_escape_from_compl_zero [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hMetz0 : (Q₁ 0).IsMetzler)
    (h0 : ∀ (k : Fin n) (i : Φ k.castSucc) (j : Φ k.succ), 0 ≤ Q₀ k i j)
    (h2 : ∀ (k : Fin n) (i : Φ k.succ) (j : Φ k.castSucc), 0 ≤ Q₂ k i j)
    (hM_succ : ∀ m : Fin n, (-rgU Q₁ Q₀ Q₂ m.succ).IsNonsingularMMatrix)
    (hreach_succ : ∀ m : Fin n, ∀ u' v' : Φ m.succ, UpperReaches Q₁ Q₀ Q₂ m.succ u' v' →
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ m.succ a b) u' v')
    {s : Finset (Φ 0)} (hs0 : ∀ a ∉ s, ∀ b ∈ s, rgU Q₁ Q₀ Q₂ 0 a b = 0) :
    ∀ (len : ℕ) (l : List ((j : Fin (n + 1)) × Φ j)),
      l.length = len →
      l.IsChain (fun x y ↦ x ≠ y ∧ 0 < blockTridiagGen Q₁ Q₀ Q₂ x y) →
      ∀ (a b : Φ 0), a ∉ s → l.head? = some ⟨0, a⟩ → l.getLast? = some ⟨0, b⟩ → b ∉ s := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro l hlen hc a b ha hh hl
    cases l with
    | nil => simp at hh
    | cons x t =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases t with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        have hab : a = b := eq_of_heq (Sigma.mk.inj hl).2
        subst hab; exact ha
      | cons y rest =>
        rw [List.isChain_cons_cons] at hc
        by_cases hy0 : y.1 = 0
        · rcases y with ⟨jy, c⟩
          dsimp only at hy0; subst hy0
          have hc_not : c ∉ s := by
            intro hcs
            have hQ1 : 0 < Q₁ 0 a c := by simpa only [blockTridiagGen_diag] using hc.1.2
            cases n with
            | zero =>
              have hU0 : rgU Q₁ Q₀ Q₂ 0 a c = Q₁ 0 a c := rgU_last Q₁ Q₀ Q₂ ▸ rfl
              linarith [hs0 a ha c hcs]
            | succ m =>
              let r : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
              have hU0 := rgU_zero_succ_apply Q₁ Q₀ Q₂ (Nat.succ_pos m) a c
              linarith [hs0 a ha c hcs, prod_neg_rgU_inv_nonneg h0 h2 r (hM_succ r).inv_nonneg a c]
          exact ih (⟨0, c⟩ :: rest).length (by simp [← hlen])
            (⟨0, c⟩ :: rest) rfl hc.2 c b hc_not rfl
            (by simpa only [List.getLast?_cons_cons] using hl)
        · have hstep0 : UpperStep Q₁ Q₀ Q₂ 0 ⟨0, a⟩ y := ⟨Nat.zero_le _, Nat.zero_le _, hc.1⟩
          have hd0 := upperStep_abs_diff_le_one hstep0
          have hy1_val : y.1.val = 1 := by
            have hne : (0 : Fin (n + 1)).val ≠ y.1.val := fun h ↦ hy0 (Fin.ext h.symm)
            simp only [Fin.val_zero] at hd0 hne; omega
          have hn_pos : 0 < n := by have := y.1.isLt; omega
          let r : Fin n := ⟨0, hn_pos⟩
          have hy1 : y.1 = r.succ := Fin.ext (by simp [r, hy1_val])
          rcases y with ⟨jy, u'⟩
          dsimp only at hy1; subst hy1
          let p : (j : Fin (n + 1)) × Φ j → Bool := fun z ↦ decide (0 < z.1.val)
          obtain ⟨above, after, z_last, z_head, habove_chain0, hafter_chain, habove_head,
            habove_last0, hafter_head0, hafter_last, habove_p, hz_last_p, hz_head_p, hbridge,
            hafter_le⟩ := exists_takeWhile_bridge p hc.2 (by simp [p])
              (by simpa only [List.getLast?_cons_cons] using hl) (by simp [p])
          have hz_last_gt : 0 < z_last.1.val := of_decide_eq_true (by simpa [p] using hz_last_p)
          have hz_head_0 : z_head.1 = 0 := by simpa [p] using hz_head_p
          have hz_last_1 : z_last.1 = r.succ := Fin.ext (by
            have hstep : UpperStep Q₁ Q₀ Q₂ 0 z_last z_head :=
              ⟨Nat.zero_le z_last.1.val, Nat.zero_le z_head.1.val, hbridge⟩
            have hd := upperStep_abs_diff_le_one hstep
            have hz0 : z_head.1.val = 0 := by rw [hz_head_0]; rfl
            simp only [r, Fin.val_succ] at hd hz0 ⊢; omega)
          rcases hz_last_eq : z_last with ⟨jl, v'⟩
          have hjl : jl = r.succ := (congrArg Sigma.fst hz_last_eq).symm.trans hz_last_1
          subst hjl
          rcases hz_head_eq : z_head with ⟨jh, c⟩
          have hjh : jh = 0 := (congrArg Sigma.fst hz_head_eq).symm.trans hz_head_0
          subst hjh
          have hupper_succ : UpperReaches Q₁ Q₀ Q₂ r.succ u' v' :=
            isChain_upperStep_of_ge above habove_chain0
              (fun z hz ↦ by
                have hpz : 0 < z.1.val := of_decide_eq_true (by simpa [p] using habove_p z hz)
                simp only [r, Fin.val_succ]; omega)
              habove_head (by simpa only [hz_last_eq] using habove_last0)
          have hpath_adj : Relation.ReflTransGen (-rgU Q₁ Q₀ Q₂ r.succ).OffDiagAdj u' v' := by
            refine reflTransGen_mono (fun p1 p2 hp12 ↦ ⟨hp12.1, ?_⟩)
              (hreach_succ r u' v' hupper_succ)
            simp only [Matrix.neg_apply, neg_ne_zero]; exact hp12.2.ne'
          have hinv_pos : 0 < (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ u' v' :=
            (hM_succ r).inv_pos_of_reachable hpath_adj
          have hQ0_pos : 0 < Q₀ r a u' := by
            rw [← blockTridiagGen_up Q₁ Q₀ Q₂ r a u']
            exact hc.1.2
          have hQ2_pos : 0 < Q₂ r v' c := by
            rw [← blockTridiagGen_down Q₁ Q₀ Q₂ r v' c]
            have hb0 : 0 < blockTridiagGen Q₁ Q₀ Q₂ z_last z_head := hbridge.2
            rw [hz_last_eq, hz_head_eq] at hb0
            exact hb0
          have hc_not : c ∉ s := by
            intro hcs
            have hprod_pos : 0 < (Q₀ r * (-rgU Q₁ Q₀ Q₂ r.succ)⁻¹ * Q₂ r) a c :=
              prod_neg_rgU_inv_pos h0 h2 r (hM_succ r).inv_nonneg
                (a := a) (c := c) hQ0_pos hinv_pos hQ2_pos
            have hU0 := rgU_zero_succ_apply Q₁ Q₀ Q₂ hn_pos a c
            have hac : a ≠ c := fun h ↦ ha (h ▸ hcs)
            linarith [hs0 a ha c hcs, hMetz0.offDiag hac]
          have hafter_len : after.length < len := by
            simp only [List.length_cons] at hlen; omega
          exact ih after.length hafter_len after rfl hafter_chain
            c b hc_not (by simpa only [hz_head_eq] using hafter_head0) hafter_last

private lemma backward_rg_induction [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    ∀ (d : ℕ) (k : Fin (n + 1)), n - k.val = d →
      (rgU Q₁ Q₀ Q₂ k).IsMetzler ∧
      (∀ u v : Φ k, UpperReaches Q₁ Q₀ Q₂ k u v →
        Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ k a b) u v) ∧
      (∀ (m : Fin n) (hk : m.succ = k),
        (-rgU Q₁ Q₀ Q₂ k).IsNonsingularMMatrix ∧ (-rgU Q₁ Q₀ Q₂ k) *ᵥ 1 = hk ▸ (Q₂ m *ᵥ 1)) := by
  have hblocks := (isMarkovGenerator_blockTridiagGen_iff Q₁ Q₀ Q₂).mp hQ
  rcases hblocks with ⟨hM, h0, h2, hr0, hrs⟩
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk_last : k = Fin.last n := Fin.ext (by
      have := k.isLt; simp only [Fin.val_last]; omega)
    subst hk_last
    have hMetz : (rgU Q₁ Q₀ Q₂ (Fin.last n)).IsMetzler := by
      rw [rgU_last]; exact hM (Fin.last n)
    have hreach : ∀ u v : Φ (Fin.last n), UpperReaches Q₁ Q₀ Q₂ (Fin.last n) u v →
        Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ (Fin.last n) a b) u v :=
      fun _ _ hu ↦ upperReaches_of_chain_last hu
    refine ⟨hMetz, hreach, fun m hm ↦ ?_⟩
    have hrow_eq : (-rgU Q₁ Q₀ Q₂ (Fin.last n)) *ᵥ 1 = hm ▸ (Q₂ m *ᵥ 1) := by
      ext a
      have hm_not_lt : ¬ (m.val + 1 < n) := by
        have := congrArg Fin.val hm
        simp only [Fin.val_succ, Fin.val_last] at this
        omega
      have hrow_m := hrs m (hm ▸ a)
      rw [dite_eq_right hm_not_lt, add_zero] at hrow_m
      rw [Matrix.neg_mulVec, Pi.neg_apply]
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      have hsum_eq : ∑ b : Φ (Fin.last n), rgU Q₁ Q₀ Q₂ (Fin.last n) a b =
          ∑ b : Φ m.succ, Q₁ m.succ (hm ▸ a) b := by
        rw [rgU_last]
        simp_rw [block_diag_congr Q₁ hm a]
        exact sum_fin_congr hm (Q₁ m.succ (hm ▸ a))
      have hQ2_eq : (hm ▸ (Q₂ m *ᵥ 1)) a = ∑ b : Φ m.castSucc, Q₂ m (hm ▸ a) b := by
        rw [vec_eq_of_fin_eq hm (Q₂ m *ᵥ 1) a]
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      rw [hsum_eq, hQ2_eq]
      linarith
    exact ⟨neg_rgU_succ_mmatrix_of_eq hQ hirr hne0 h2 m hm hMetz hrow_eq hreach, hrow_eq⟩
  | succ d ih =>
    intro k hk
    have hk_lt : k.val < n := by omega
    let r : Fin n := ⟨k.val, hk_lt⟩
    have hr_s_d : n - r.succ.val = d := by simp only [r, Fin.val_succ]; omega
    obtain ⟨hMetz_s, hreach_s, hsucc_props⟩ := ih r.succ hr_s_d
    obtain ⟨hM_s, _⟩ := hsucc_props r rfl
    have hMetz : (rgU Q₁ Q₀ Q₂ k).IsMetzler := by
      rw [show k = r.castSucc from rfl, rgU_castSucc, Matrix.isMetzler_iff]
      intro i j hij
      rw [Matrix.add_apply]
      linarith [(hM r.castSucc).offDiag hij, prod_neg_rgU_inv_nonneg h0 h2 r hM_s.inv_nonneg i j]
    have hreach : ∀ u v : Φ k, UpperReaches Q₁ Q₀ Q₂ k u v →
        Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < rgU Q₁ Q₀ Q₂ k a b) u v :=
      fun _ _ hu ↦ upperReaches_of_chain_castSucc h0 h2 r (hM r.castSucc) hM_s hreach_s hu
    refine ⟨hMetz, hreach, fun m hm ↦ ?_⟩
    subst hm
    have hm_lt : m.val + 1 < n := by simp only [Fin.val_succ] at hk; omega
    let r' : Fin n := ⟨m.val + 1, hm_lt⟩
    have hr'_s_d : n - r'.succ.val = d := by
      simp only [Fin.val_succ] at hk; simp only [r', Fin.val_succ]; omega
    obtain ⟨_, _, hsucc_props'⟩ := ih r'.succ hr'_s_d
    obtain ⟨hM_s', hrow_s'⟩ := hsucc_props' r' rfl
    have hG_one : rgG Q₁ Q₀ Q₂ r' *ᵥ 1 = 1 :=
      rgG_mulVec_one_of_eq r' hM_s'.isUnit hrow_s'
    have hrow_eq : (-rgU Q₁ Q₀ Q₂ m.succ) *ᵥ 1 = Q₂ m *ᵥ 1 := by
      ext a
      have hrow_m := hrs m a
      rw [dite_eq_left hm_lt] at hrow_m
      have hU_row : (rgU Q₁ Q₀ Q₂ m.succ *ᵥ 1) a = (Q₁ m.succ *ᵥ 1) a + (Q₀ r' *ᵥ 1) a := by
        have hU_cast : rgU Q₁ Q₀ Q₂ r'.castSucc *ᵥ 1 =
            Q₁ r'.castSucc *ᵥ 1 + Q₀ r' *ᵥ (rgG Q₁ Q₀ Q₂ r' *ᵥ 1) := by
          rw [rgU_castSucc, Matrix.add_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec, ← rgG_def]
        rw [hG_one] at hU_cast
        exact congrFun hU_cast a
      rw [Matrix.neg_mulVec, Pi.neg_apply, hU_row]
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
      linarith
    exact ⟨neg_rgU_succ_mmatrix_of_step hQ hirr hne0 h2 m hMetz hrow_eq hreach, hrow_eq⟩

/-- Every matrix `-U_{m+1}` (`m : Fin n`) in the backward UL-type RG recursion of an
irreducible finite block-tridiagonal Markov generator is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_neg_rgU_succ [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (m : Fin n) :
    (-rgU Q₁ Q₀ Q₂ m.succ).IsNonsingularMMatrix :=
  ((backward_rg_induction hQ hirr hne0 (n - m.succ.val) m.succ rfl).2.2 m rfl).1

/-- Every matrix `-U_{m+1}` (`m : Fin n`) is invertible. -/
theorem isUnit_neg_rgU_succ [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (m : Fin n) :
    IsUnit (-rgU Q₁ Q₀ Q₂ m.succ) :=
  (isNonsingularMMatrix_neg_rgU_succ hQ hirr hne0 m).isUnit

/-- Every inverse `(-U_{m+1})⁻¹` (`m : Fin n`) is entrywise nonnegative. -/
theorem neg_rgU_succ_inv_nonneg [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (m : Fin n) (i j : Φ m.succ) :
    0 ≤ (-rgU Q₁ Q₀ Q₂ m.succ)⁻¹ i j :=
  (isNonsingularMMatrix_neg_rgU_succ hQ hirr hne0 m).inv_nonneg i j

/-- Row-sum identity `(-U_{m+1}) 1 = Q₂ m 1` for every `m : Fin n`. -/
theorem neg_rgU_succ_mulVec_one [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (m : Fin n) :
    (-rgU Q₁ Q₀ Q₂ m.succ) *ᵥ 1 = Q₂ m *ᵥ 1 :=
  ((backward_rg_induction hQ hirr hne0 (n - m.succ.val) m.succ rfl).2.2 m rfl).2

/-- Entrywise nonnegativity of the UL-type `R`-measure blocks `R_k`. -/
theorem rgR_nonneg [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (k : Fin n) (i : Φ k.castSucc) (j : Φ k.succ) :
    0 ≤ rgR Q₁ Q₀ Q₂ k i j := by
  have h0 := ((isMarkovGenerator_blockTridiagGen_iff Q₁ Q₀ Q₂).mp hQ).2.1
  rw [rgR_def, Matrix.mul_apply]
  exact Finset.sum_nonneg fun c _ ↦
    mul_nonneg (h0 k i c) (neg_rgU_succ_inv_nonneg hQ hirr hne0 k c j)

/-- Entrywise nonnegativity of the UL-type `G`-measure blocks `G_k`. -/
theorem rgG_nonneg [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (k : Fin n) (i : Φ k.succ) (j : Φ k.castSucc) :
    0 ≤ rgG Q₁ Q₀ Q₂ k i j := by
  have h2 := ((isMarkovGenerator_blockTridiagGen_iff Q₁ Q₀ Q₂).mp hQ).2.2.1
  rw [rgG_def, Matrix.mul_apply]
  exact Finset.sum_nonneg fun c _ ↦
    mul_nonneg (neg_rgU_succ_inv_nonneg hQ hirr hne0 k i c) (h2 k c j)

/-- Stochasticity identity `G_k 1 = 1` for every `k : Fin n`. -/
theorem rgG_mulVec_one [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) (k : Fin n) :
    rgG Q₁ Q₀ Q₂ k *ᵥ 1 = 1 :=
  rgG_mulVec_one_of_eq k (isUnit_neg_rgU_succ hQ hirr hne0 k)
    (neg_rgU_succ_mulVec_one hQ hirr hne0 k)

/-- The censored generator `U_0` on level `0` is a finite-state Markov generator. -/
theorem isMarkovGenerator_rgU_zero [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    (rgU Q₁ Q₀ Q₂ 0).IsMarkovGenerator := by
  have hMetz := (backward_rg_induction hQ hirr hne0 (n - (0 : Fin (n + 1)).val) 0 rfl).1
  have hr0 := ((isMarkovGenerator_blockTridiagGen_iff Q₁ Q₀ Q₂).mp hQ).2.2.2.1
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨hMetz, fun a ↦ ?_⟩
  cases n with
  | zero =>
    have hU0 : rgU Q₁ Q₀ Q₂ 0 = Q₁ 0 := rgU_last Q₁ Q₀ Q₂
    rw [hU0]
    simpa only [lt_self_iff_false, ↓reduceDIte, add_zero] using hr0 a
  | succ m =>
    let r : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    have hG1 := rgG_mulVec_one hQ hirr hne0 r
    have hrow_a := hr0 a
    rw [dite_eq_left (Nat.succ_pos m)] at hrow_a
    have hU_row : (rgU Q₁ Q₀ Q₂ 0 *ᵥ 1) a = (Q₁ 0 *ᵥ 1) a + (Q₀ r *ᵥ 1) a := by
      have hU_cast : rgU Q₁ Q₀ Q₂ r.castSucc *ᵥ 1 =
          Q₁ r.castSucc *ᵥ 1 + Q₀ r *ᵥ (rgG Q₁ Q₀ Q₂ r *ᵥ 1) := by
        rw [rgU_castSucc, Matrix.add_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec, ← rgG_def]
      rw [hG1] at hU_cast
      exact congrFun hU_cast a
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at hU_row ⊢
    rw [hU_row]
    exact hrow_a

/-- The censored generator `U_0` on level `0` is block-irreducible. -/
theorem isBlockIrreducible_rgU_zero [∀ k, Fintype (Φ k)] [∀ k, DecidableEq (Φ k)]
    (hQ : (blockTridiagGen Q₁ Q₀ Q₂).IsMarkovGenerator)
    (hirr : (blockTridiagGen Q₁ Q₀ Q₂).IsBlockIrreducible)
    (hne0 : Nonempty (Φ 0)) :
    (rgU Q₁ Q₀ Q₂ 0).IsBlockIrreducible := by
  classical
  rw [Matrix.isBlockIrreducible_iff]
  refine ⟨hne0, ?_⟩
  rintro ⟨s, hs_ne, hs_univ, hs0⟩
  obtain ⟨b₀, hb₀⟩ := hs_ne
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Φ 0, a₀ ∉ s := by
    by_contra hall; push Not at hall; exact hs_univ (Finset.eq_univ_iff_forall.mpr hall)
  let S : Finset ((j : Fin (n + 1)) × Φ j) :=
    Finset.univ.filter fun z ↦ (∃ h : z.1 = 0, h ▸ z.2 ∈ s) ∨
      ∃ b' ∈ s, Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ 0 < blockTridiagGen Q₁ Q₀ Q₂ x y) z ⟨0, b'⟩
  have hS_ne : S.Nonempty := ⟨⟨0, b₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, hb₀⟩⟩⟩
  have hblocks := (isMarkovGenerator_blockTridiagGen_iff Q₁ Q₀ Q₂).mp hQ
  have ha₀_not_S : ⟨0, a₀⟩ ∉ S := by
    rw [Finset.mem_filter]
    rintro ⟨_, ⟨_, ha₀s⟩ | ⟨b', hb's, hreach⟩⟩
    · exact ha₀ ha₀s
    · obtain ⟨l, hc, hh, hl⟩ := exists_list_chain_of_reflTransGen hreach
      exact no_escape_from_compl_zero (hblocks.1 0) hblocks.2.1 hblocks.2.2.1
        (fun m ↦ isNonsingularMMatrix_neg_rgU_succ hQ hirr hne0 m)
        (fun m ↦ (backward_rg_induction hQ hirr hne0 (n - m.succ.val) m.succ rfl).2.1)
        hs0 l.length l rfl hc a₀ b' ha₀ hh hl hb's
  have hS_univ : S ≠ Finset.univ := fun h ↦ ha₀_not_S (h ▸ Finset.mem_univ _)
  obtain ⟨x, hxS, y, hyS, hQxy⟩ := hirr.exists_apply_ne_zero_of_nonempty_of_ne_univ hS_ne hS_univ
  have hxy_ne : x ≠ y := fun h ↦ hxS (h ▸ hyS)
  have hQxy_pos : 0 < blockTridiagGen Q₁ Q₀ Q₂ x y :=
    lt_of_le_of_ne (hQ.offDiag hxy_ne) hQxy.symm
  rw [Finset.mem_filter] at hyS
  rcases hyS.2 with ⟨hy1, hy2⟩ | ⟨b', hb's, hy_reach⟩
  · rcases y with ⟨jy, b⟩; dsimp only at hy1; subst hy1; dsimp only at hy2
    by_cases hx0 : x.1 = 0
    · rcases x with ⟨jx, a⟩; dsimp only at hx0; subst hx0
      have has : a ∉ s :=
        fun has' ↦ hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, has'⟩⟩)
      have hQ1_pos : 0 < Q₁ 0 a b := by simpa only [blockTridiagGen_diag] using hQxy_pos
      cases n with
      | zero =>
        have hU0 : rgU Q₁ Q₀ Q₂ 0 a b = Q₁ 0 a b := rgU_last Q₁ Q₀ Q₂ ▸ rfl
        linarith [hs0 a has b hy2]
      | succ m =>
        let r : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
        have hU0 := rgU_zero_succ_apply Q₁ Q₀ Q₂ (Nat.succ_pos m) a b
        linarith [hs0 a has b hy2, prod_neg_rgU_inv_nonneg hblocks.2.1 hblocks.2.2.1 r
          (neg_rgU_succ_inv_nonneg hQ hirr hne0 r) a b]
    · exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr ⟨b, hy2, Relation.ReflTransGen.single (b := (⟨0, b⟩ : (j : Fin (n + 1)) × Φ j))
          ⟨hxy_ne, hQxy_pos⟩⟩⟩)
  · exact hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Or.inr ⟨b', hb's, Relation.ReflTransGen.head ⟨hxy_ne, hQxy_pos⟩ hy_reach⟩⟩)

end BackwardInduction

end GeneratorAndRecursion

end ProbabilityTheory
