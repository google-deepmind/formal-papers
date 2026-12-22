module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef

/-!
# Uniform Covariance Boundedness of Discrete-Time Kalman Filters under UCO and UCC

Uniform positive-definite covariance bounds for discrete-time linear time-varying Kalman filters
under uniform complete observability (UCO) and uniform complete controllability (UCC).

## Main declarations

- `ProbabilityTheory.kalmanForwardTransition`, `ProbabilityTheory.kalmanTransition`: discrete-time
  state-transition matrix product and its bidirectional invertible extension.
- `ProbabilityTheory.kalmanInfoMatrix`, `ProbabilityTheory.kalmanControlMatrix`,
  `ProbabilityTheory.IsUniformlyCompletelyObservable`,
  `ProbabilityTheory.IsUniformlyCompletelyControllable`: finite-horizon observability information
  and controllability Gramian matrices and uniform observability/controllability predicates.
- `ProbabilityTheory.posDef_filteredCov`, `ProbabilityTheory.posDef_predictedCov`,
  `ProbabilityTheory.kalmanMeasUpdateCov_mono`, `ProbabilityTheory.filteredCov_mono`:
  positive-definiteness propagation and Loewner monotonicity of the Kalman covariance recursion.
- `ProbabilityTheory.filteredCov_le_of_uco_ucc`, `ProbabilityTheory.le_filteredCov_of_uco_ucc`,
  `ProbabilityTheory.exists_posDef_bounds_filteredCov`: Jazwinski's uniform upper and lower
  Loewner covariance bounds under UCO and UCC.

## References

* Isambi S. Mbalawata, Simo Särkkä, Matti Vihola, Heikki Haario, *Adaptive Metropolis Algorithm
  Using Variational Bayesian Adaptive Kalman Filter*, arXiv:1308.5875 (2013) (source licensed
  under CC BY 3.0).
-/

public section

open Matrix

namespace ProbabilityTheory

section TransitionMatrix

variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Forward state-transition matrix $\Phi_{\mathrm{fwd}}(m, k) = F_{m-1} \cdots F_k$ for $k \le m$,
equal to `1` when $m \le k$. -/
def kalmanForwardTransition (F : ℕ → Matrix nx nx ℝ) (m k : ℕ) : Matrix nx nx ℝ :=
  Nat.rec (1 : Matrix nx nx ℝ) (fun d acc ↦ F (k + d) * acc) (m - k)

/-- Definitional unfolding of `kalmanForwardTransition`. -/
lemma kalmanForwardTransition_def (F : ℕ → Matrix nx nx ℝ) (m k : ℕ) :
    kalmanForwardTransition F m k =
      Nat.rec (1 : Matrix nx nx ℝ) (fun d acc ↦ F (k + d) * acc) (m - k) := by rfl

/-- At equal time indices, `kalmanForwardTransition F m m = 1`. -/
@[simp] lemma kalmanForwardTransition_self (F : ℕ → Matrix nx nx ℝ) (m : ℕ) :
    kalmanForwardTransition F m m = 1 := by
  rw [kalmanForwardTransition_def, Nat.sub_self]; rfl

/-- Left successor recursion for `kalmanForwardTransition` when `k ≤ m`. -/
lemma kalmanForwardTransition_succ_left (F : ℕ → Matrix nx nx ℝ) {m k : ℕ} (hkm : k ≤ m) :
    kalmanForwardTransition F (m + 1) k = F m * kalmanForwardTransition F m k := by
  rw [kalmanForwardTransition_def, Nat.succ_sub hkm]
  dsimp only; rw [Nat.add_sub_cancel' hkm, kalmanForwardTransition_def]

private lemma kalmanForwardTransition_succ_right (F : ℕ → Matrix nx nx ℝ) {m k : ℕ}
    (hkm : k < m) :
    kalmanForwardTransition F m k = kalmanForwardTransition F m (k + 1) * F k := by
  induction m with
  | zero => exact absurd hkm (Nat.not_lt_zero k)
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkm) with hlt | rfl
    · rw [kalmanForwardTransition_succ_left F hlt.le,
        kalmanForwardTransition_succ_left F hlt, ih hlt, Matrix.mul_assoc]
    · rw [kalmanForwardTransition_succ_left F le_rfl, kalmanForwardTransition_self,
        kalmanForwardTransition_self, Matrix.mul_one, Matrix.one_mul]

/-- Semigroup composition of `kalmanForwardTransition` for ordered indices `n ≤ k ≤ m`. -/
lemma kalmanForwardTransition_comp (F : ℕ → Matrix nx nx ℝ) {m k n : ℕ} (hnk : n ≤ k)
    (hkm : k ≤ m) :
    kalmanForwardTransition F m k * kalmanForwardTransition F k n =
      kalmanForwardTransition F m n := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hkm; obtain rfl : n = 0 := Nat.le_zero.mp hnk
    rw [kalmanForwardTransition_self, Matrix.one_mul]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
    · have hkm' : k ≤ m := Nat.lt_succ_iff.mp hlt
      rw [kalmanForwardTransition_succ_left F hkm',
        kalmanForwardTransition_succ_left F (hnk.trans hkm'), Matrix.mul_assoc, ih hkm']
    · rw [kalmanForwardTransition_self, Matrix.one_mul]

/-- Invertibility of `kalmanForwardTransition F m k` when every $F_j$ is a unit. -/
lemma isUnit_kalmanForwardTransition {F : ℕ → Matrix nx nx ℝ} (hF : ∀ j, IsUnit (F j))
    (m k : ℕ) : IsUnit (kalmanForwardTransition F m k) := by
  rw [kalmanForwardTransition_def]
  induction m - k with
  | zero => exact isUnit_one
  | succ d ih => exact (hF (k + d)).mul ih

/-- Bidirectional state-transition matrix $\Phi(m, k)$, equal to `kalmanForwardTransition F m k`
for $k \le m$ and to `kalmanForwardTransition F k m` inverse for $m < k$. -/
noncomputable def kalmanTransition (F : ℕ → Matrix nx nx ℝ) (m k : ℕ) : Matrix nx nx ℝ :=
  if k ≤ m then kalmanForwardTransition F m k else (kalmanForwardTransition F k m)⁻¹

/-- Definitional unfolding of `kalmanTransition`. -/
lemma kalmanTransition_def (F : ℕ → Matrix nx nx ℝ) (m k : ℕ) :
    kalmanTransition F m k =
      if k ≤ m then kalmanForwardTransition F m k else (kalmanForwardTransition F k m)⁻¹ := by rfl

/-- Entry `(i, j)` of `kalmanTransition F m k`. -/
@[simp] lemma kalmanTransition_apply (F : ℕ → Matrix nx nx ℝ) (m k : ℕ) (i j : nx) :
    kalmanTransition F m k i j =
      if k ≤ m then kalmanForwardTransition F m k i j
      else (kalmanForwardTransition F k m)⁻¹ i j := by
  rw [kalmanTransition_def]; split_ifs <;> rfl

/-- At equal time indices, `kalmanTransition F m m = 1`. -/
@[simp] theorem kalmanTransition_self (F : ℕ → Matrix nx nx ℝ) (m : ℕ) :
    kalmanTransition F m m = 1 := by
  rw [kalmanTransition_def, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
    kalmanForwardTransition_self]

/-- Invertibility of `kalmanTransition F m k` when every $F_j$ is a unit. -/
theorem isUnit_kalmanTransition {F : ℕ → Matrix nx nx ℝ} (hF : ∀ j, IsUnit (F j)) (m k : ℕ) :
    IsUnit (kalmanTransition F m k) := by
  rw [kalmanTransition_def]; split_ifs
  · exact isUnit_kalmanForwardTransition hF m k
  · exact isUnit_nonsing_inv_iff.mpr (isUnit_kalmanForwardTransition hF k m)

/-- Inversion reverses time arguments of `kalmanTransition` when every $F_j$ is a unit. -/
theorem kalmanTransition_inv {F : ℕ → Matrix nx nx ℝ} (hF : ∀ j, IsUnit (F j)) (m k : ℕ) :
    (kalmanTransition F m k)⁻¹ = kalmanTransition F k m := by
  rw [kalmanTransition_def, kalmanTransition_def]
  split_ifs with h1 h2 h2
  · obtain rfl : m = k := le_antisymm h2 h1
    rw [kalmanForwardTransition_self, inv_one]
  · rfl
  · let _ := (isUnit_kalmanForwardTransition hF k m).invertible
    exact Matrix.inv_inv_of_invertible _
  · omega

/-- Left-step recursion `kalmanTransition F (m + 1) k = F m * kalmanTransition F m k`. -/
theorem kalmanTransition_succ_left {F : ℕ → Matrix nx nx ℝ} (hF : ∀ j, IsUnit (F j))
    (m k : ℕ) : kalmanTransition F (m + 1) k = F m * kalmanTransition F m k := by
  rw [kalmanTransition_def, kalmanTransition_def]
  split_ifs with h1 h2 h2
  · exact kalmanForwardTransition_succ_left F h2
  · obtain rfl : k = m + 1 := by omega
    rw [kalmanForwardTransition_self, kalmanForwardTransition_succ_left F le_rfl,
      kalmanForwardTransition_self, Matrix.mul_one]
    let _ := (hF m).invertible; rw [Matrix.mul_inv_of_invertible]
  · omega
  · have hfac := kalmanForwardTransition_succ_right F (by omega : m < k)
    let _ := (hF m).invertible
    rw [hfac, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
      Matrix.one_mul]

/-- Cocycle composition identity for `kalmanTransition` when every $F_j$ is a unit. -/
theorem kalmanTransition_comp {F : ℕ → Matrix nx nx ℝ} (hF : ∀ j, IsUnit (F j)) (m k n : ℕ) :
    kalmanTransition F m k * kalmanTransition F k n = kalmanTransition F m n := by
  have hup : ∀ d : ℕ, kalmanTransition F (k + d) k * kalmanTransition F k n =
      kalmanTransition F (k + d) n := fun d ↦ by
    induction d with
    | zero => rw [Nat.add_zero, kalmanTransition_self, Matrix.one_mul]
    | succ d ih =>
      rw [← Nat.add_assoc, kalmanTransition_succ_left hF, kalmanTransition_succ_left hF,
        Matrix.mul_assoc, ih]
  have hdn : ∀ d : ℕ, d ≤ k → kalmanTransition F (k - d) k * kalmanTransition F k n =
      kalmanTransition F (k - d) n := fun d hd ↦ by
    induction d with
    | zero => rw [Nat.sub_zero, kalmanTransition_self, Matrix.one_mul]
    | succ d ih =>
      have hsub : k - (d + 1) + 1 = k - d := by omega
      have heq : F (k - (d + 1)) * (kalmanTransition F (k - (d + 1)) k * kalmanTransition F k n) =
          F (k - (d + 1)) * kalmanTransition F (k - (d + 1)) n := by
        rw [← Matrix.mul_assoc, ← kalmanTransition_succ_left hF,
          ← kalmanTransition_succ_left hF, hsub, ih (Nat.le_of_succ_le hd)]
      let _ := (hF (k - (d + 1))).invertible
      simpa only [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul] using
        congr_arg (fun X ↦ (F (k - (d + 1)))⁻¹ * X) heq
  rcases le_or_gt k m with hkm | hmk
  · simpa [Nat.add_sub_cancel' hkm] using hup (m - k)
  · simpa [Nat.sub_sub_self hmk.le] using hdn (k - m) (Nat.sub_le k m)

/-- Right-step recursion `kalmanTransition F m (k + 1) = kalmanTransition F m k * (F k)⁻¹`. -/
theorem kalmanTransition_succ_right {F : ℕ → Matrix nx nx ℝ} (hF : ∀ j, IsUnit (F j))
    (m k : ℕ) : kalmanTransition F m (k + 1) = kalmanTransition F m k * (F k)⁻¹ := by
  have hstep : kalmanTransition F k (k + 1) = (F k)⁻¹ := by
    rw [← kalmanTransition_inv hF (k + 1) k, kalmanTransition_succ_left hF,
      kalmanTransition_self, Matrix.mul_one]
  rw [← hstep, kalmanTransition_comp hF m k (k + 1)]

end TransitionMatrix

section GramiansAndUCO

variable {nx nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

omit [DecidableEq nx] in
private lemma posSemidef_infoTerm (Φ : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    (hR : R.PosSemidef) : (Φᵀ * Hᵀ * R⁻¹ * H * Φ).PosSemidef := by
  have h : Φᵀ * Hᵀ * R⁻¹ * H * Φ = (H * Φ)ᴴ * R⁻¹ * (H * Φ) := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h]; exact hR.inv.conjTranspose_mul_mul_same _

omit [DecidableEq nx] in
private lemma posSemidef_ctrlTerm (Φ : Matrix nx nx ℝ) (G : Matrix nx nw ℝ) {Θ : Matrix nw nw ℝ}
    (hΘ : Θ.PosSemidef) : (Φ * G * Θ * Gᵀ * Φᵀ).PosSemidef := by
  have h : Φ * G * Θ * Gᵀ * Φᵀ = (Φ * G) * Θ * (Φ * G)ᴴ := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h]; exact hΘ.mul_mul_conjTranspose_same _

/-- Finite-horizon Kalman information matrix $\mathcal{I}(M_0, M)$ over $[M_0, M)$. -/
noncomputable def kalmanInfoMatrix (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (M₀ M : ℕ) : Matrix nx nx ℝ :=
  ∑ j ∈ Finset.Ico M₀ M,
    (kalmanTransition F (j + 1) M)ᵀ * (H j)ᵀ * (R j)⁻¹ * H j * kalmanTransition F (j + 1) M

/-- Definitional unfolding of `kalmanInfoMatrix`. -/
lemma kalmanInfoMatrix_def (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (M₀ M : ℕ) : kalmanInfoMatrix F H R M₀ M =
      ∑ j ∈ Finset.Ico M₀ M,
        (kalmanTransition F (j + 1) M)ᵀ * (H j)ᵀ * (R j)⁻¹ * H j *
          kalmanTransition F (j + 1) M := by rfl

/-- Entry `(i, k)` of `kalmanInfoMatrix F H R M₀ M`. -/
@[simp] lemma kalmanInfoMatrix_apply (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (M₀ M : ℕ) (i k : nx) : kalmanInfoMatrix F H R M₀ M i k =
      ∑ j ∈ Finset.Ico M₀ M,
        ((kalmanTransition F (j + 1) M)ᵀ * (H j)ᵀ * (R j)⁻¹ * H j *
          kalmanTransition F (j + 1) M) i k := by
  rw [kalmanInfoMatrix_def]; simp only [Matrix.sum_apply]

/-- Positive semidefiniteness of `kalmanInfoMatrix F H R M₀ M` when every `R j` is PSD. -/
theorem posSemidef_kalmanInfoMatrix (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hR : ∀ j, (R j).PosSemidef) (M₀ M : ℕ) :
    (kalmanInfoMatrix F H R M₀ M).PosSemidef :=
  kalmanInfoMatrix_def F H R M₀ M ▸
    posSemidef_sum (Finset.Ico M₀ M) fun j _ ↦ posSemidef_infoTerm _ _ (hR j)

/-- Symmetry of `kalmanInfoMatrix F H R M₀ M` when every `R j` is symmetric. -/
theorem isSymm_kalmanInfoMatrix (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hR : ∀ j, (R j).IsSymm) (M₀ M : ℕ) :
    (kalmanInfoMatrix F H R M₀ M).IsSymm := by
  rw [kalmanInfoMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hRinv : ((R j)⁻¹).IsSymm :=
    isHermitian_iff_isSymm.mp (isHermitian_iff_isSymm.mpr (hR j)).inv
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hRinv.eq, Matrix.mul_assoc]

/-- Finite-horizon Kalman controllability Gramian $\mathcal{C}(M_0, M)$ over $[M_0, M)$. -/
noncomputable def kalmanControlMatrix (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (M₀ M : ℕ) : Matrix nx nx ℝ :=
  ∑ j ∈ Finset.Ico M₀ M,
    kalmanTransition F M (j + 1) * G j * Θ j * (G j)ᵀ * (kalmanTransition F M (j + 1))ᵀ

/-- Definitional unfolding of `kalmanControlMatrix`. -/
lemma kalmanControlMatrix_def (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (M₀ M : ℕ) : kalmanControlMatrix F G Θ M₀ M =
      ∑ j ∈ Finset.Ico M₀ M,
        kalmanTransition F M (j + 1) * G j * Θ j * (G j)ᵀ *
          (kalmanTransition F M (j + 1))ᵀ := by rfl

/-- Entry `(i, k)` of `kalmanControlMatrix F G Θ M₀ M`. -/
@[simp] lemma kalmanControlMatrix_apply (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (M₀ M : ℕ) (i k : nx) : kalmanControlMatrix F G Θ M₀ M i k =
      ∑ j ∈ Finset.Ico M₀ M,
        (kalmanTransition F M (j + 1) * G j * Θ j * (G j)ᵀ *
          (kalmanTransition F M (j + 1))ᵀ) i k := by
  rw [kalmanControlMatrix_def]; simp only [Matrix.sum_apply]

/-- Positive semidefiniteness of `kalmanControlMatrix F G Θ M₀ M` when every `Θ j` is PSD. -/
theorem posSemidef_kalmanControlMatrix (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} (hΘ : ∀ j, (Θ j).PosSemidef) (M₀ M : ℕ) :
    (kalmanControlMatrix F G Θ M₀ M).PosSemidef :=
  kalmanControlMatrix_def F G Θ M₀ M ▸
    posSemidef_sum (Finset.Ico M₀ M) fun j _ ↦ posSemidef_ctrlTerm _ _ (hΘ j)

/-- Symmetry of `kalmanControlMatrix F G Θ M₀ M` when every `Θ j` is symmetric. -/
theorem isSymm_kalmanControlMatrix (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} (hΘ : ∀ j, (Θ j).IsSymm) (M₀ M : ℕ) :
    (kalmanControlMatrix F G Θ M₀ M).IsSymm := by
  rw [kalmanControlMatrix_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, (hΘ j).eq, Matrix.mul_assoc]

/-- Uniform complete observability (UCO) on horizon $L > 0$ with $0 < \beta_1 \le \beta_2$. -/
def IsUniformlyCompletelyObservable (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (L : ℕ) (β₁ β₂ : ℝ) : Prop :=
  0 < L ∧ 0 < β₁ ∧ β₁ ≤ β₂ ∧ ∀ M, L ≤ M →
    (kalmanInfoMatrix F H R (M - L) M - β₁ • 1).PosSemidef ∧
      (β₂ • 1 - kalmanInfoMatrix F H R (M - L) M).PosSemidef

/-- Characterization of `IsUniformlyCompletelyObservable`. -/
lemma isUniformlyCompletelyObservable_iff (F : ℕ → Matrix nx nx ℝ)
    (H : ℕ → Matrix nz nx ℝ) (R : ℕ → Matrix nz nz ℝ) (L : ℕ) (β₁ β₂ : ℝ) :
    IsUniformlyCompletelyObservable F H R L β₁ β₂ ↔
      0 < L ∧ 0 < β₁ ∧ β₁ ≤ β₂ ∧ ∀ M, L ≤ M →
        (kalmanInfoMatrix F H R (M - L) M - β₁ • 1).PosSemidef ∧
          (β₂ • 1 - kalmanInfoMatrix F H R (M - L) M).PosSemidef := Iff.rfl

/-- Uniform complete controllability (UCC) on horizon $L > 0$ with bounds
$0 < \gamma_1 \le \gamma_2$. -/
def IsUniformlyCompletelyControllable (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (L : ℕ) (γ₁ γ₂ : ℝ) : Prop :=
  0 < L ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ M, L ≤ M →
    (kalmanControlMatrix F G Θ (M - L) M - γ₁ • 1).PosSemidef ∧
      (γ₂ • 1 - kalmanControlMatrix F G Θ (M - L) M).PosSemidef

/-- Characterization of `IsUniformlyCompletelyControllable`. -/
lemma isUniformlyCompletelyControllable_iff (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) (Θ : ℕ → Matrix nw nw ℝ) (L : ℕ) (γ₁ γ₂ : ℝ) :
    IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂ ↔
      0 < L ∧ 0 < γ₁ ∧ γ₁ ≤ γ₂ ∧ ∀ M, L ≤ M →
        (kalmanControlMatrix F G Θ (M - L) M - γ₁ • 1).PosSemidef ∧
          (γ₂ • 1 - kalmanControlMatrix F G Θ (M - L) M).PosSemidef := Iff.rfl

/-- Under UCO, $\mathcal{I}(M - L, M)$ is positive definite for all $M \ge L$. -/
theorem posDef_kalmanInfoMatrix_of_uco {F : ℕ → Matrix nx nx ℝ} {H : ℕ → Matrix nz nx ℝ}
    {R : ℕ → Matrix nz nz ℝ} {L : ℕ} {β₁ β₂ : ℝ}
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂) {M : ℕ} (hM : L ≤ M) :
    (kalmanInfoMatrix F H R (M - L) M).PosDef := by
  simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hUCO.2.1).add_posSemidef
    (hUCO.2.2.2 M hM).1

/-- Under UCC, $\mathcal{C}(M - L, M)$ is positive definite for all $M \ge L$. -/
theorem posDef_kalmanControlMatrix_of_ucc {F : ℕ → Matrix nx nx ℝ} {G : ℕ → Matrix nx nw ℝ}
    {Θ : ℕ → Matrix nw nw ℝ} {L : ℕ} {γ₁ γ₂ : ℝ}
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂) {M : ℕ} (hM : L ≤ M) :
    (kalmanControlMatrix F G Θ (M - L) M).PosDef := by
  simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hUCC.2.1).add_posSemidef
    (hUCC.2.2.2 M hM).1

end GramiansAndUCO

section PosDefAndMonotonicity

variable {nx nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

/-- If $P_0 \succ 0$, covariances are well-posed, and every $F_k$ is invertible, then
`filteredCov` stays strictly positive definite for all $k$. -/
theorem posDef_filteredCov {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hP₀ : P₀.PosDef) (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hF : ∀ k, IsUnit (F k)) (k : ℕ) : (filteredCov P₀ F G Θ H R k).PosDef := by
  induction k with
  | zero => rw [filteredCov_zero]; exact hP₀
  | succ k ih =>
    exact posDef_filteredCov_succ_of_posDef_predictedCov hCov
      (posDef_predictedCov_of_isUnit_transition G H hCov ih (hF k))

/-- If $P_0 \succ 0$, covariances are well-posed, and every $F_k$ is invertible, then
`predictedCov` stays strictly positive definite for all $k$. -/
theorem posDef_predictedCov {P₀ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hP₀ : P₀.PosDef) (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hF : ∀ k, IsUnit (F k)) (k : ℕ) : (predictedCov P₀ F G Θ H R k).PosDef :=
  posDef_predictedCov_of_isUnit_transition G H hCov
    (posDef_filteredCov F G H hP₀ hCov hF k) (hF k)

/-- Loewner monotonicity of the single-step Kalman measurement update operator
`kalmanMeasUpdateCov`. -/
theorem kalmanMeasUpdateCov_mono (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P₁ P₂ : Matrix nx nx ℝ} (hP₁ : P₁.PosSemidef) (hP₂ : P₂.PosSemidef)
    (hP : (P₂ - P₁).PosSemidef) (hR : R.PosDef) :
    (kalmanMeasUpdateCov H R P₂ - kalmanMeasUpdateCov H R P₁).PosSemidef := by
  set K₂ := kalmanFilterGain H R P₂
  have h1 : kalmanMeasUpdateCov H R P₁ =
      (1 - K₂ * H) * P₁ * (1 - K₂ * H)ᵀ + K₂ * R * K₂ᵀ -
        (K₂ - kalmanFilterGain H R P₁) * kalmanInnovCov H R P₁ *
          (K₂ - kalmanFilterGain H R P₁)ᵀ :=
    eq_sub_of_add_eq (joseph_completion_of_squares H hP₁ hR K₂).symm
  have hdiff : kalmanMeasUpdateCov H R P₂ - kalmanMeasUpdateCov H R P₁ =
      (1 - K₂ * H) * (P₂ - P₁) * (1 - K₂ * H)ᴴ +
        (K₂ - kalmanFilterGain H R P₁) * kalmanInnovCov H R P₁ *
          (K₂ - kalmanFilterGain H R P₁)ᴴ := by
    rw [kalmanMeasUpdateCov_eq_joseph H hP₂ hR, h1]
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hdiff]
  exact (hP.mul_mul_conjTranspose_same _).add
    ((posDef_kalmanInnovCov H hP₁ hR).posSemidef.mul_mul_conjTranspose_same _)

/-- Loewner monotonicity of `filteredCov` with respect to initial covariance $P_1 \preceq P_2$. -/
theorem filteredCov_mono {P₁ P₂ : Matrix nx nx ℝ} (F : ℕ → Matrix nx nx ℝ)
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₁ Θ R)
    (hP : (P₂ - P₁).PosSemidef) (k : ℕ) :
    (filteredCov P₂ F G Θ H R k - filteredCov P₁ F G Θ H R k).PosSemidef := by
  have hP₂ : P₂.PosSemidef := by simpa only [add_sub_cancel] using hCov.1.add hP
  have hCov₂ : IsWellPosedStateSpaceCov P₂ Θ R := ⟨hP₂, hCov.2.1, hCov.2.2⟩
  induction k with
  | zero => simpa only [filteredCov_zero] using hP
  | succ k ih =>
    rw [filteredCov_succ, filteredCov_succ]
    refine kalmanMeasUpdateCov_mono (H k) (posSemidef_predictedCov F G H hCov k)
      (posSemidef_predictedCov F G H hCov₂ k) ?_ (hCov.2.2 k)
    have hpred : predictedCov P₂ F G Θ H R k - predictedCov P₁ F G Θ H R k =
        F k * (filteredCov P₂ F G Θ H R k - filteredCov P₁ F G Θ H R k) * (F k)ᴴ := by
      simp only [predictedCov_apply, kalmanTimeUpdateCov_def,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hpred]; exact ih.mul_mul_conjTranspose_same (F k)

end PosDefAndMonotonicity

section LoewnerHelpers

private lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (v : n → ℝ) (w : m → ℝ) : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ Aᵀ *ᵥ w :=
  (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec A v w).symm

private lemma posSemidef_of_isSymm_nonneg {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hAs : A.IsSymm) (hA : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x) : A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hAs)
    fun x ↦ by simpa only [star_trivial] using hA x

private lemma posSemidef_sub_dotProduct {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : (B - A).PosSemidef) (x : n → ℝ) : x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] using
    h.dotProduct_mulVec_nonneg x

private lemma posSemidef_smul_one_iff {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    {c : ℝ} (hA : A.IsSymm) :
    (c • (1 : Matrix n n ℝ) - A).PosSemidef ↔ ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x ≤ c * (x ⬝ᵥ x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ posSemidef_of_isSymm_nonneg
    ((isSymm_one.smul c).sub hA) fun x ↦ ?_⟩
  · simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
      posSemidef_sub_dotProduct h x
  · simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg] using h x

private lemma posDef_inv_sub_inv {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hAB
  let _ := hA.isUnit.invertible; let _ := hB.isUnit.invertible
  have hblockA : (fromBlocks A (1 : Matrix n n ℝ) (1 : Matrix n n ℝ)ᴴ A⁻¹).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ _ _ hA).mpr (by simpa using Matrix.PosSemidef.zero)
  have hpad : (fromBlocks (B - A) (0 : Matrix n n ℝ) (0 : Matrix n n ℝ) 0).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext (i | i) (j | j) <;>
        simp [hAB.isHermitian.isSymm.apply]
    · have hmv : fromBlocks (B - A) (0 : Matrix n n ℝ) (0 : Matrix n n ℝ) 0 *ᵥ x =
          Sum.elim ((B - A) *ᵥ (x ∘ Sum.inl)) 0 := by
        ext (i | i) <;> simp [Matrix.fromBlocks_mulVec]
      rw [hmv]
      simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simpa [star_trivial, dotProduct] using hAB.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hblockB : (fromBlocks B (1 : Matrix n n ℝ) (1 : Matrix n n ℝ)ᴴ A⁻¹).PosSemidef := by
    convert hblockA.add hpad using 1; ext (i | i) (j | j) <;> simp
  simpa using (Matrix.PosDef.fromBlocks₁₁ _ _ hB).mp hblockB

private lemma inv_smul_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma posSemidef_inv_le_smul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) (h : (A - c • (1 : Matrix n n ℝ)).PosSemidef) :
    (c⁻¹ • (1 : Matrix n n ℝ) - A⁻¹).PosSemidef := by
  have hinv := posDef_inv_sub_inv (Matrix.PosDef.one.smul hc) h
  rwa [inv_smul_one hc.ne'] at hinv

private lemma posSemidef_smul_inv_le_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {c : ℝ} (hc : 0 < c) (hA : A.PosDef)
    (h : (c • (1 : Matrix n n ℝ) - A).PosSemidef) :
    (A⁻¹ - c⁻¹ • (1 : Matrix n n ℝ)).PosSemidef := by
  have hinv := posDef_inv_sub_inv hA h
  rwa [inv_smul_one hc.ne'] at hinv

private lemma spectral_quad_sum {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (x : n → ℝ) :
    ∃ y : n → ℝ, x ⬝ᵥ x = ∑ i, y i ^ 2 ∧ x ⬝ᵥ A *ᵥ x = ∑ i, hA.eigenvalues i * y i ^ 2 ∧
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ∑ i, hA.eigenvalues i ^ 2 * y i ^ 2 := by
  let U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hUU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_def] using hA.spectral_theorem
  let y : n → ℝ := Uᵀ *ᵥ x
  have hAx : A *ᵥ x = U *ᵥ (diagonal hA.eigenvalues *ᵥ y) := by
    nth_rw 1 [hspec]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  refine ⟨y, ?_, ?_, ?_⟩
  · have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
      calc y ⬝ᵥ y = x ⬝ᵥ ((Uᵀ)ᵀ *ᵥ (Uᵀ *ᵥ x)) := dotProduct_mulVec_left Uᵀ x (Uᵀ *ᵥ x)
        _ = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [Matrix.transpose_transpose, Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
    rw [← hyy]; simp [dotProduct, sq]
  · rw [hAx, dotProduct_comm x, dotProduct_mulVec_left]
    simp [y, dotProduct, Matrix.mulVec_diagonal, sq, mul_comm, mul_left_comm]
  · rw [hAx, dotProduct_mulVec_left, Matrix.mulVec_mulVec _ Uᵀ U, hUtU, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotProduct_mulVec_le_trace_mul_dotProduct {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (v : n → ℝ) :
    v ⬝ᵥ Q *ᵥ v ≤ Q.trace * (v ⬝ᵥ v) := by
  classical
  obtain ⟨y, hy1, hy2, _⟩ := spectral_quad_sum hQ.isHermitian v
  rw [hy2, hQ.isHermitian.trace_eq_sum_eigenvalues, hy1, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i))
    (hQ.eigenvalues_nonneg i)

private lemma dotProduct_mulVec_self_le_of_posSemidef_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {c : ℝ} (hA : A.PosSemidef)
    (hc : (c • (1 : Matrix n n ℝ) - A).PosSemidef) (hc0 : 0 ≤ c) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c ^ 2 * (x ⬝ᵥ x) := by
  let U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have heig : ∀ i, hA.isHermitian.eigenvalues i ≤ c := fun i ↦ by
    let u : n → ℝ := ⇑(hA.isHermitian.eigenvectorBasis i)
    have hu_eq : U *ᵥ Pi.single i 1 = u := hA.isHermitian.eigenvectorUnitary_mulVec i
    have hu1 : u ⬝ᵥ u = 1 := by
      rw [← hu_eq, dotProduct_mulVec_left, Matrix.mulVec_mulVec _ Uᵀ U, hUtU, Matrix.one_mulVec]
      simp [dotProduct_single]
    have huA : u ⬝ᵥ A *ᵥ u = hA.isHermitian.eigenvalues i := by
      simpa only [RCLike.re_to_real, star_trivial] using (hA.isHermitian.eigenvalues_eq i).symm
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hu1, huA] using
      posSemidef_sub_dotProduct hc u
  obtain ⟨y, hy1, _, hy3⟩ := spectral_quad_sum hA.isHermitian x
  rw [hy3, hy1, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (by nlinarith [hA.eigenvalues_nonneg i, heig i]) (sq_nonneg (y i))

private lemma exists_posDef_loewner_bounds {n : Type*} [Finite n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      (A - a • (1 : Matrix n n ℝ)).PosSemidef ∧ (b • (1 : Matrix n n ℝ) - A).PosSemidef := by
  have := Fintype.ofFinite n
  rcases isEmpty_or_nonempty n with hE | hNE
  · refine ⟨1, 1, zero_lt_one, le_rfl, ?_, ?_⟩ <;>
      exact posSemidef_of_isSymm_nonneg (by ext i; exact hE.elim i) (fun x ↦ by simp)
  · set a := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    set b := Finset.univ.sup' Finset.univ_nonempty hA.isHermitian.eigenvalues
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    refine ⟨a, b, by dsimp only [a]; rw [hi₀]; exact hA.eigenvalues_pos i₀,
      (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (Finset.le_sup' _ (Finset.mem_univ i₀)),
      posSemidef_of_isSymm_nonneg (hA.isHermitian.isSymm.sub (isSymm_one.smul a)) fun x ↦ ?_,
      posSemidef_of_isSymm_nonneg ((isSymm_one.smul b).sub hA.isHermitian.isSymm) fun x ↦ ?_⟩
    · obtain ⟨y, hy1, hy2, _⟩ := spectral_quad_sum hA.isHermitian x
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, hy1, hy2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg (y i))
    · obtain ⟨y, hy1, hy2, _⟩ := spectral_quad_sum hA.isHermitian x
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg, hy1, hy2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i)) (sq_nonneg (y i))

private lemma quad_sub {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : n → ℝ) :
    (x - y) ⬝ᵥ A *ᵥ (x - y) = x ⬝ᵥ A *ᵥ x - 2 * (y ⬝ᵥ A *ᵥ x) + y ⬝ᵥ A *ᵥ y := by
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    hA.dotProduct_mulVec_comm (x := x) (y := y)]
  ring

private lemma quad_add {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : n → ℝ) :
    (x + y) ⬝ᵥ A *ᵥ (x + y) = x ⬝ᵥ A *ᵥ x + 2 * (y ⬝ᵥ A *ᵥ x) + y ⬝ᵥ A *ᵥ y := by
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    hA.dotProduct_mulVec_comm (x := x) (y := y)]
  ring

private lemma sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

private lemma partial_sum_mulVec_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℕ → Matrix n n ℝ} (hf : ∀ i, (f i).PosSemidef) {N M : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.Ico N M) {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₁₂ : b₁ ≤ b₂)
    (hlo : (∑ i ∈ Finset.Ico N M, f i - b₁ • (1 : Matrix n n ℝ)).PosSemidef)
    (hhi : (b₂ • (1 : Matrix n n ℝ) - ∑ i ∈ Finset.Ico N M, f i).PosSemidef) (a : n → ℝ) :
    ((∑ i ∈ s, f i) *ᵥ ((∑ i ∈ Finset.Ico N M, f i)⁻¹ *ᵥ a)) ⬝ᵥ
        ((∑ i ∈ s, f i) *ᵥ ((∑ i ∈ Finset.Ico N M, f i)⁻¹ *ᵥ a)) ≤ (b₂ / b₁) ^ 2 * (a ⬝ᵥ a) := by
  set T := ∑ i ∈ Finset.Ico N M, f i
  set S := ∑ i ∈ s, f i
  have hT_pd : T.PosDef := by
    simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hb₁).add_posSemidef hlo
  have hS_psd : S.PosSemidef := posSemidef_sum s fun i _ ↦ hf i
  have hdiff : (T - S).PosSemidef := by
    have heq : T - S = ∑ i ∈ Finset.Ico N M \ s, f i := by
      simp only [T, S, ← Finset.sum_sdiff hs, add_sub_cancel_right]
    rw [heq]; exact posSemidef_sum _ fun i _ ↦ hf i
  have hS_ub : (b₂ • (1 : Matrix n n ℝ) - S).PosSemidef := by
    simpa only [sub_add_sub_cancel] using hhi.add hdiff
  have h1 := dotProduct_mulVec_self_le_of_posSemidef_le hS_psd hS_ub (hb₁.trans_le hb₁₂).le
    (T⁻¹ *ᵥ a)
  have h2 := dotProduct_mulVec_self_le_of_posSemidef_le hT_pd.inv.posSemidef
    (posSemidef_inv_le_smul_inv hb₁ hlo) (inv_nonneg.mpr hb₁.le) a
  calc (S *ᵥ (T⁻¹ *ᵥ a)) ⬝ᵥ (S *ᵥ (T⁻¹ *ᵥ a)) ≤ b₂ ^ 2 * ((T⁻¹ *ᵥ a) ⬝ᵥ (T⁻¹ *ᵥ a)) := h1
    _ ≤ b₂ ^ 2 * (b₁⁻¹ ^ 2 * (a ⬝ᵥ a)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg b₂)
    _ = (b₂ / b₁) ^ 2 * (a ⬝ᵥ a) := by rw [div_eq_mul_inv, mul_pow]; ring

private lemma sum_quad_le_card_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Q : ℕ → Matrix n n ℝ} (hQ : ∀ i, (Q i).PosSemidef) {N M : ℕ} {g : ℝ}
    (hg : (g • (1 : Matrix n n ℝ) - ∑ i ∈ Finset.Ico N M, Q i).PosSemidef)
    {x : ℕ → n → ℝ} {K : ℝ} (hK : 0 ≤ K) (hx : ∀ j ∈ Finset.Ico N M, x j ⬝ᵥ x j ≤ K) :
    ∑ j ∈ Finset.Ico N M, x j ⬝ᵥ Q j *ᵥ x j ≤ (Fintype.card n : ℝ) * g * K := by
  have htr : ∑ j ∈ Finset.Ico N M, (Q j).trace ≤ (Fintype.card n : ℝ) * g := by
    have h0 : 0 ≤ (g • (1 : Matrix n n ℝ) - ∑ j ∈ Finset.Ico N M, Q j).trace := hg.trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, Matrix.trace_sum] at h0
    linarith only [h0]
  calc ∑ j ∈ Finset.Ico N M, x j ⬝ᵥ Q j *ᵥ x j
      ≤ ∑ j ∈ Finset.Ico N M, (Q j).trace * K := Finset.sum_le_sum fun j hj ↦
        (dotProduct_mulVec_le_trace_mul_dotProduct (hQ j) (x j)).trans
          (mul_le_mul_of_nonneg_left (hx j hj) (hQ j).trace_nonneg)
    _ = (∑ j ∈ Finset.Ico N M, (Q j).trace) * K := (Finset.sum_mul _ _ _).symm
    _ ≤ ((Fintype.card n : ℝ) * g) * K := mul_le_mul_of_nonneg_right htr hK

private lemma quad_inv_conj {n : Type*} [Fintype n] [DecidableEq n] {A P : Matrix n n ℝ}
    (hA : IsUnit A) (hP : P.PosDef) (x : n → ℝ) :
    (A *ᵥ x) ⬝ᵥ (A * P * Aᵀ)⁻¹ *ᵥ (A *ᵥ x) = x ⬝ᵥ P⁻¹ *ᵥ x := by
  have hS : (A * P * Aᵀ).PosDef := by
    simpa [Matrix.star_eq_conjTranspose] using hA.posDef_star_right_conjugate_iff.mpr hP
  have hAT : IsUnit Aᵀ := (Aᵀ).isUnit_iff_isUnit_det.mpr
    (by rw [Matrix.det_transpose]; exact A.isUnit_iff_isUnit_det.mp hA)
  let _ := hAT.invertible; let _ := hP.isUnit.invertible; let _ := hS.isUnit.invertible
  let z : n → ℝ := (Aᵀ)⁻¹ *ᵥ (P⁻¹ *ᵥ x)
  have hSz : (A * P * Aᵀ) *ᵥ z = A *ᵥ x := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (A * P), Matrix.mul_inv_of_invertible,
      Matrix.mul_one, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
      Matrix.mul_one]
  have hz : (A * P * Aᵀ)⁻¹ *ᵥ (A *ᵥ x) = z := by
    rw [← hSz, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  rw [hz, dotProduct_mulVec_left]; dsimp only [z]
  rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]

end LoewnerHelpers

section JazwinskiCovarianceBounds

variable {nx nw nz : Type*} [Fintype nx] [Fintype nw] [Fintype nz]
  [DecidableEq nx] [DecidableEq nz]

private lemma quad_kalmanMeasUpdateCov_le (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hP : P.PosSemidef) (hR : R.PosDef) (u : nx → ℝ) (v : nz → ℝ) :
    u ⬝ᵥ kalmanMeasUpdateCov H R P *ᵥ u ≤
      (u - Hᵀ *ᵥ v) ⬝ᵥ P *ᵥ (u - Hᵀ *ᵥ v) + v ⬝ᵥ R *ᵥ v := by
  set K := kalmanFilterGain H R P
  set S := kalmanInnovCov H R P
  have hSKT : S * Kᵀ = H * P :=
    kalmanInnovCov_mul_transpose_kalmanFilterGain H hP.isHermitian.isSymm hR.isHermitian.isSymm
      (isUnit_kalmanInnovCov H hP hR)
  set a₀ : nx → ℝ := (1 - K * H)ᵀ *ᵥ u
  set b₀ : nz → ℝ := Kᵀ *ᵥ u
  set d : nz → ℝ := v - b₀
  have ha₀_def : a₀ = u - Hᵀ *ᵥ b₀ := by
    simp only [a₀, b₀, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hbase : a₀ ⬝ᵥ P *ᵥ a₀ + b₀ ⬝ᵥ R *ᵥ b₀ = u ⬝ᵥ kalmanMeasUpdateCov H R P *ᵥ u := by
    have h1 : a₀ ⬝ᵥ P *ᵥ a₀ = u ⬝ᵥ ((1 - K * H) * P * (1 - K * H)ᵀ) *ᵥ u := by
      rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : b₀ ⬝ᵥ R *ᵥ b₀ = u ⬝ᵥ (K * R * Kᵀ) *ᵥ u := by
      rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec, ← kalmanMeasUpdateCov_eq_joseph H hP hR]
  have hcross : d ⬝ᵥ R *ᵥ b₀ - (Hᵀ *ᵥ d) ⬝ᵥ P *ᵥ a₀ = 0 := by
    have h1 : (Hᵀ *ᵥ d) ⬝ᵥ P *ᵥ a₀ = d ⬝ᵥ (H * P) *ᵥ a₀ := by
      rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    have h2 : (H * P) *ᵥ a₀ = S *ᵥ b₀ - (H * P * Hᵀ) *ᵥ b₀ := by
      rw [ha₀_def, Matrix.mulVec_sub]
      nth_rw 1 [← hSKT]
      rw [← Matrix.mulVec_mulVec u S Kᵀ, Matrix.mulVec_mulVec b₀ (H * P) Hᵀ]
    have hSdef : S *ᵥ b₀ = (H * P * Hᵀ) *ᵥ b₀ + R *ᵥ b₀ := by
      simp only [S, kalmanInnovCov_def, Matrix.add_mulVec]
    rw [h1, h2, hSdef, dotProduct_sub, dotProduct_add]; ring
  have hS_quad : d ⬝ᵥ S *ᵥ d = (Hᵀ *ᵥ d) ⬝ᵥ P *ᵥ (Hᵀ *ᵥ d) + d ⬝ᵥ R *ᵥ d := by
    have h1 : (Hᵀ *ᵥ d) ⬝ᵥ P *ᵥ (Hᵀ *ᵥ d) = d ⬝ᵥ (H * P * Hᵀ) *ᵥ d := by
      rw [dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    rw [h1, ← dotProduct_add, ← Matrix.add_mulVec, ← kalmanInnovCov_def]
  have hu : u - Hᵀ *ᵥ v = a₀ - Hᵀ *ᵥ d := by
    rw [ha₀_def]; simp only [d, Matrix.mulVec_sub]; abel
  have hv : v = b₀ + d := by simp [d]
  have hexp1 := quad_sub hP.isHermitian.isSymm a₀ (Hᵀ *ᵥ d)
  have hexp2 := quad_add hR.isHermitian.isSymm b₀ d
  rw [← hu] at hexp1; rw [← hv] at hexp2
  have hSd0 : 0 ≤ d ⬝ᵥ S *ᵥ d := by
    simpa only [star_trivial] using
      (posDef_kalmanInnovCov H hP hR).posSemidef.dotProduct_mulVec_nonneg d
  linarith only [hbase, hcross, hS_quad, hexp1, hexp2, hSd0]

private noncomputable def kbInfoTerm (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (M i : ℕ) : Matrix nx nx ℝ :=
  (kalmanTransition F (i + 1) M)ᵀ * (H i)ᵀ * (R i)⁻¹ * H i * kalmanTransition F (i + 1) M

private noncomputable def kbCtrlTerm (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (M j : ℕ) : Matrix nx nx ℝ :=
  kalmanTransition F M (j + 1) * G j * Θ j * (G j)ᵀ * (kalmanTransition F M (j + 1))ᵀ

private noncomputable def kbInfoPartial (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (M N j : ℕ) : Matrix nx nx ℝ :=
  ∑ i ∈ Finset.Ico N j, kbInfoTerm F H R M i

private noncomputable def kbCtrlPartial (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (M N j : ℕ) : Matrix nx nx ℝ :=
  ∑ i ∈ Finset.Ico N j, kbCtrlTerm F G Θ M i

private noncomputable def kbUpperW (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (M N : ℕ) (c : nx → ℝ) (j : ℕ) : nx → ℝ :=
  (kalmanTransition F M j)ᵀ *ᵥ (kbInfoPartial F H R M N j *ᵥ c)

private noncomputable def kbUpperB (F : ℕ → Matrix nx nx ℝ) (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (M : ℕ) (c : nx → ℝ) (j : ℕ) : nz → ℝ :=
  (R j)⁻¹ *ᵥ (H j *ᵥ (kalmanTransition F (j + 1) M *ᵥ c))

private lemma kbUpperW_sub_step {F : ℕ → Matrix nx nx ℝ} (H : ℕ → Matrix nz nx ℝ)
    (R : ℕ → Matrix nz nz ℝ) (hF : ∀ k, IsUnit (F k)) (M N : ℕ) (c : nx → ℝ) {j : ℕ}
    (hj : N ≤ j) :
    kbUpperW F H R M N c (j + 1) - (H j)ᵀ *ᵥ kbUpperB F H R M c j =
      (kalmanTransition F M (j + 1))ᵀ *ᵥ (kbInfoPartial F H R M N j *ᵥ c) := by
  have hSj : kbInfoPartial F H R M N (j + 1) =
      kbInfoPartial F H R M N j + kbInfoTerm F H R M j :=
    Finset.sum_Ico_succ_top hj (kbInfoTerm F H R M)
  have hcompT : (kalmanTransition F M (j + 1))ᵀ * (kalmanTransition F (j + 1) M)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, kalmanTransition_comp hF, kalmanTransition_self,
      Matrix.transpose_one]
  have hw_eq : kbUpperW F H R M N c (j + 1) =
      (kalmanTransition F M (j + 1))ᵀ *ᵥ (kbInfoPartial F H R M N j *ᵥ c) +
        (H j)ᵀ *ᵥ kbUpperB F H R M c j := by
    dsimp only [kbUpperW, kbUpperB]
    rw [hSj, Matrix.add_mulVec, Matrix.mulVec_add]; congr 1
    have hm : (kalmanTransition F M (j + 1))ᵀ * kbInfoTerm F H R M j =
        (H j)ᵀ * (R j)⁻¹ * H j * kalmanTransition F (j + 1) M := by
      dsimp only [kbInfoTerm]
      simp only [← Matrix.mul_assoc, hcompT, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hw_eq, add_sub_cancel_right]

private lemma filteredCov_upper_step {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R)
    (hF : ∀ k, IsUnit (F k)) (M N : ℕ) (c : nx → ℝ) {j : ℕ} (hj : N ≤ j) :
    kbUpperW F H R M N c (j + 1) ⬝ᵥ filteredCov P₀ F G Θ H R (j + 1) *ᵥ
        kbUpperW F H R M N c (j + 1) -
      kbUpperW F H R M N c j ⬝ᵥ filteredCov P₀ F G Θ H R j *ᵥ kbUpperW F H R M N c j ≤
      (kbInfoPartial F H R M N j *ᵥ c) ⬝ᵥ kbCtrlTerm F G Θ M j *ᵥ
          (kbInfoPartial F H R M N j *ᵥ c) +
        kbUpperB F H R M c j ⬝ᵥ R j *ᵥ kbUpperB F H R M c j := by
  have hsub := kbUpperW_sub_step H R hF M N c hj
  have hw_rec : (F j)ᵀ *ᵥ (kbUpperW F H R M N c (j + 1) - (H j)ᵀ *ᵥ kbUpperB F H R M c j) =
      kbUpperW F H R M N c j := by
    rw [hsub, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, kalmanTransition_succ_right hF]
    let _ := (hF j).invertible
    rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]; rfl
  have hq := quad_kalmanMeasUpdateCov_le (H j) (posSemidef_predictedCov F G H hCov j)
    (hCov.2.2 j) (kbUpperW F H R M N c (j + 1)) (kbUpperB F H R M c j)
  rw [← filteredCov_succ] at hq
  have hsplit : (kbUpperW F H R M N c (j + 1) - (H j)ᵀ *ᵥ kbUpperB F H R M c j) ⬝ᵥ
      predictedCov P₀ F G Θ H R j *ᵥ
        (kbUpperW F H R M N c (j + 1) - (H j)ᵀ *ᵥ kbUpperB F H R M c j) =
      kbUpperW F H R M N c j ⬝ᵥ filteredCov P₀ F G Θ H R j *ᵥ kbUpperW F H R M N c j +
        (kbInfoPartial F H R M N j *ᵥ c) ⬝ᵥ kbCtrlTerm F G Θ M j *ᵥ
          (kbInfoPartial F H R M N j *ᵥ c) := by
    rw [predictedCov_apply, kalmanTimeUpdateCov_def, Matrix.add_mulVec, dotProduct_add]; congr 1
    · rw [← hw_rec, dotProduct_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    · rw [hsub, dotProduct_mulVec_left, Matrix.transpose_transpose]
      simp only [kbCtrlTerm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  linarith only [hq, hsplit]

private lemma filteredCov_upper_sum_b {F : ℕ → Matrix nx nx ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hR : ∀ j, (R j).PosDef) {L : ℕ} {β₁ β₂ : ℝ}
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂) {M : ℕ} (hM : L ≤ M)
    (a : nx → ℝ) :
    ∑ j ∈ Finset.Ico (M - L) M,
        kbUpperB F H R M ((kalmanInfoMatrix F H R (M - L) M)⁻¹ *ᵥ a) j ⬝ᵥ
          R j *ᵥ kbUpperB F H R M ((kalmanInfoMatrix F H R (M - L) M)⁻¹ *ᵥ a) j ≤
      β₁⁻¹ * (a ⬝ᵥ a) := by
  set N := M - L
  set ℐ := kalmanInfoMatrix F H R N M
  set c : nx → ℝ := ℐ⁻¹ *ᵥ a
  have hℐ_pd : ℐ.PosDef := posDef_kalmanInfoMatrix_of_uco hUCO hM
  have hIc : ℐ *ᵥ c = a := by
    let _ := hℐ_pd.isUnit.invertible
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hterm : ∀ j, kbUpperB F H R M c j ⬝ᵥ R j *ᵥ kbUpperB F H R M c j =
      c ⬝ᵥ kbInfoTerm F H R M j *ᵥ c := fun j ↦ by
    let _ := (hR j).isUnit.invertible
    have hRinv : ((R j)⁻¹).IsSymm := isHermitian_iff_isSymm.mp (hR j).isHermitian.inv
    have hRb : R j *ᵥ kbUpperB F H R M c j = H j *ᵥ (kalmanTransition F (j + 1) M *ᵥ c) := by
      dsimp only [kbUpperB]
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    rw [hRb]; dsimp only [kbUpperB]
    rw [dotProduct_mulVec_left, hRinv.eq, dotProduct_mulVec_left, dotProduct_mulVec_left]
    dsimp only [kbInfoTerm]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have heq : ∑ j ∈ Finset.Ico N M, kbUpperB F H R M c j ⬝ᵥ R j *ᵥ kbUpperB F H R M c j =
      a ⬝ᵥ ℐ⁻¹ *ᵥ a := by
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← dotProduct_sum, ← Matrix.sum_mulVec]
    have hℐsum : ∑ j ∈ Finset.Ico N M, kbInfoTerm F H R M j = ℐ :=
      (kalmanInfoMatrix_def F H R N M).symm
    rw [hℐsum, hIc, dotProduct_comm c a]
  rw [heq]
  simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
    posSemidef_sub_dotProduct (posSemidef_inv_le_smul_inv hUCO.2.1 (hUCO.2.2.2 M hM).1) a

private lemma filteredCov_upper_sum_ctrl {F : ℕ → Matrix nx nx ℝ} (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    (hΘ : ∀ j, (Θ j).PosSemidef) (hR : ∀ j, (R j).PosDef) {L : ℕ} {β₁ β₂ γ₁ γ₂ : ℝ}
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂)
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂) {M : ℕ} (hM : L ≤ M)
    (a : nx → ℝ) :
    ∑ j ∈ Finset.Ico (M - L) M,
        (kbInfoPartial F H R M (M - L) j *ᵥ ((kalmanInfoMatrix F H R (M - L) M)⁻¹ *ᵥ a)) ⬝ᵥ
          kbCtrlTerm F G Θ M j *ᵥ
            (kbInfoPartial F H R M (M - L) j *ᵥ ((kalmanInfoMatrix F H R (M - L) M)⁻¹ *ᵥ a)) ≤
      (Fintype.card nx : ℝ) * γ₂ * ((β₂ / β₁) ^ 2 * (a ⬝ᵥ a)) := by
  set N := M - L
  have hℐ_eq : ∑ i ∈ Finset.Ico N M, kbInfoTerm F H R M i = kalmanInfoMatrix F H R N M :=
    (kalmanInfoMatrix_def F H R N M).symm
  have h𝒞_eq : ∑ j ∈ Finset.Ico N M, kbCtrlTerm F G Θ M j = kalmanControlMatrix F G Θ N M :=
    (kalmanControlMatrix_def F G Θ N M).symm
  have hℐ_lu := hUCO.2.2.2 M hM
  refine sum_quad_le_card_mul (Q := kbCtrlTerm F G Θ M)
    (fun j ↦ posSemidef_ctrlTerm _ _ (hΘ j))
    (h𝒞_eq ▸ (hUCC.2.2.2 M hM).2)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    fun j hj ↦ ?_
  dsimp only [kbInfoPartial]
  rw [← hℐ_eq]
  exact partial_sum_mulVec_sq_le (f := kbInfoTerm F H R M)
    (fun i ↦ posSemidef_infoTerm _ _ (hR i).posSemidef)
    (Finset.Ico_subset_Ico_right (Finset.mem_Ico.mp hj).2.le) hUCO.2.1 hUCO.2.2.1
    (hℐ_eq ▸ hℐ_lu.1) (hℐ_eq ▸ hℐ_lu.2) a

/-- Jazwinski Lemma 7.1: under UCO and UCC, for all $M \ge L$, the filtered covariance satisfies
$P_{M|M} \preceq \bigl(\beta_1^{-1} + n_x \gamma_2 (\beta_2 / \beta_1)^2\bigr) I$. -/
theorem filteredCov_le_of_uco_ucc {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ} {H : ℕ → Matrix nz nx ℝ}
    {R : ℕ → Matrix nz nz ℝ} {L : ℕ} {β₁ β₂ γ₁ γ₂ : ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hP₀ : P₀.PosDef) (hF : ∀ k, IsUnit (F k))
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂)
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂) (M : ℕ) (hM : L ≤ M) :
    (((β₁⁻¹ + (Fintype.card nx : ℝ) * γ₂ * (β₂ / β₁) ^ 2) • (1 : Matrix nx nx ℝ)) -
      filteredCov P₀ F G Θ H R M).PosSemidef := by
  have hP_symm : (filteredCov P₀ F G Θ H R M).IsSymm :=
    (posDef_filteredCov F G H hP₀ hCov hF M).isHermitian.isSymm
  rw [posSemidef_smul_one_iff hP_symm]; intro a
  set N := M - L
  set c : nx → ℝ := (kalmanInfoMatrix F H R N M)⁻¹ *ᵥ a
  have hℐ_pd : (kalmanInfoMatrix F H R N M).PosDef := posDef_kalmanInfoMatrix_of_uco hUCO hM
  have hIc : kalmanInfoMatrix F H R N M *ᵥ c = a := by
    let _ := hℐ_pd.isUnit.invertible
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hwM : kbUpperW F H R M N c M = a := by
    dsimp only [kbUpperW, kbInfoPartial, kbInfoTerm]
    rw [kalmanTransition_self, Matrix.transpose_one, Matrix.one_mulVec,
      ← kalmanInfoMatrix_def F H R N M, hIc]
  have hwN : kbUpperW F H R M N c N = 0 := by
    dsimp only [kbUpperW, kbInfoPartial]
    rw [Finset.Ico_self, Finset.sum_empty, Matrix.zero_mulVec, Matrix.mulVec_zero]
  have htel := sum_Ico_sub
    (fun k ↦ kbUpperW F H R M N c k ⬝ᵥ filteredCov P₀ F G Θ H R k *ᵥ kbUpperW F H R M N c k)
    (Nat.sub_le M L)
  rw [hwM, hwN, zero_dotProduct, sub_zero] at htel
  have hsum : a ⬝ᵥ filteredCov P₀ F G Θ H R M *ᵥ a ≤
      (∑ j ∈ Finset.Ico N M, (kbInfoPartial F H R M N j *ᵥ c) ⬝ᵥ kbCtrlTerm F G Θ M j *ᵥ
        (kbInfoPartial F H R M N j *ᵥ c)) +
        ∑ j ∈ Finset.Ico N M, kbUpperB F H R M c j ⬝ᵥ R j *ᵥ kbUpperB F H R M c j := by
    have hle := Finset.sum_le_sum (s := Finset.Ico N M) fun j hj ↦
      filteredCov_upper_step G H hCov hF M N c (Finset.mem_Ico.mp hj).1
    rwa [htel, Finset.sum_add_distrib] at hle
  have hb_sum : ∑ j ∈ Finset.Ico N M, kbUpperB F H R M c j ⬝ᵥ R j *ᵥ kbUpperB F H R M c j ≤
      β₁⁻¹ * (a ⬝ᵥ a) := filteredCov_upper_sum_b H hCov.2.2 hUCO hM a
  have hQ_sum : ∑ j ∈ Finset.Ico N M, (kbInfoPartial F H R M N j *ᵥ c) ⬝ᵥ
      kbCtrlTerm F G Θ M j *ᵥ (kbInfoPartial F H R M N j *ᵥ c) ≤
      (Fintype.card nx : ℝ) * γ₂ * ((β₂ / β₁) ^ 2 * (a ⬝ᵥ a)) :=
    filteredCov_upper_sum_ctrl G H hCov.2.1 hCov.2.2 hUCO hUCC hM a
  linarith only [hsum, hb_sum, hQ_sum]

private lemma quad_inv_add_mul_mul_transpose_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {S : Matrix n n ℝ} {Θ : Matrix m m ℝ} (hS : S.PosDef) (hΘ : Θ.PosSemidef)
    (B : Matrix n m ℝ) (v : n → ℝ) (u : m → ℝ) :
    v ⬝ᵥ (S + B * Θ * Bᵀ)⁻¹ *ᵥ v ≤
      (v - B *ᵥ (Θ *ᵥ u)) ⬝ᵥ S⁻¹ *ᵥ (v - B *ᵥ (Θ *ᵥ u)) + u ⬝ᵥ (Θ *ᵥ u) := by
  set M := S + B * Θ * Bᵀ
  have hBΘB : (B * Θ * Bᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΘ.mul_mul_conjTranspose_same B
  have hM_pd : M.PosDef := hS.add_posSemidef hBΘB
  let _ := hS.isUnit.invertible; let _ := hM_pd.isUnit.invertible
  set u₀ : m → ℝ := Bᵀ *ᵥ (M⁻¹ *ᵥ v)
  set d : m → ℝ := u - u₀
  set a₀ : n → ℝ := v - B *ᵥ (Θ *ᵥ u₀)
  have ha₀ : a₀ = S *ᵥ (M⁻¹ *ᵥ v) := by
    have hMmv : M *ᵥ (M⁻¹ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    calc a₀ = M *ᵥ (M⁻¹ *ᵥ v) - (B * Θ * Bᵀ) *ᵥ (M⁻¹ *ᵥ v) := by
          simp only [a₀, u₀, hMmv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = S *ᵥ (M⁻¹ *ᵥ v) := by simp only [M, Matrix.add_mulVec, add_sub_cancel_right]
  have hSa₀ : S⁻¹ *ᵥ a₀ = M⁻¹ *ᵥ v := by
    rw [ha₀, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  have hbase : a₀ ⬝ᵥ S⁻¹ *ᵥ a₀ + u₀ ⬝ᵥ Θ *ᵥ u₀ = v ⬝ᵥ M⁻¹ *ᵥ v := by
    have h1 : a₀ ⬝ᵥ S⁻¹ *ᵥ a₀ = (M⁻¹ *ᵥ v) ⬝ᵥ S *ᵥ (M⁻¹ *ᵥ v) := by
      rw [hSa₀, ha₀, dotProduct_comm (S *ᵥ (M⁻¹ *ᵥ v))]
    have h2 : u₀ ⬝ᵥ Θ *ᵥ u₀ = (M⁻¹ *ᵥ v) ⬝ᵥ (B * Θ * Bᵀ) *ᵥ (M⁻¹ *ᵥ v) := by
      nth_rw 1 [show u₀ = Bᵀ *ᵥ (M⁻¹ *ᵥ v) from rfl]
      rw [dotProduct_mulVec_left, Matrix.transpose_transpose]
      simp only [u₀, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, h2, ← dotProduct_add, ← Matrix.add_mulVec]
    change (M⁻¹ *ᵥ v) ⬝ᵥ M *ᵥ (M⁻¹ *ᵥ v) = v ⬝ᵥ M⁻¹ *ᵥ v
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec, dotProduct_comm]
  have hcross : d ⬝ᵥ Θ *ᵥ u₀ - (B *ᵥ (Θ *ᵥ d)) ⬝ᵥ S⁻¹ *ᵥ a₀ = 0 := by
    rw [hSa₀, dotProduct_mulVec_left]
    change d ⬝ᵥ Θ *ᵥ u₀ - (Θ *ᵥ d) ⬝ᵥ u₀ = 0
    rw [hΘ.isHermitian.isSymm.dotProduct_mulVec_comm (x := d) (y := u₀), dotProduct_comm u₀,
      sub_self]
  have hv : v - B *ᵥ (Θ *ᵥ u) = a₀ - B *ᵥ (Θ *ᵥ d) := by
    simp only [a₀, d, Matrix.mulVec_sub]; abel
  have hu : u = u₀ + d := by simp [d]
  have hexp1 := quad_sub hS.inv.isHermitian.isSymm a₀ (B *ᵥ (Θ *ᵥ d))
  have hexp2 := quad_add hΘ.isHermitian.isSymm u₀ d
  rw [← hv] at hexp1; rw [← hu] at hexp2
  have hq1 : 0 ≤ (B *ᵥ (Θ *ᵥ d)) ⬝ᵥ S⁻¹ *ᵥ (B *ᵥ (Θ *ᵥ d)) := by
    simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg (B *ᵥ (Θ *ᵥ d))
  have hq2 : 0 ≤ d ⬝ᵥ Θ *ᵥ d := by
    simpa only [star_trivial] using hΘ.dotProduct_mulVec_nonneg d
  linarith only [hbase, hcross, hexp1, hexp2, hq1, hq2]

private noncomputable def kbLowerX (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (M N : ℕ) (c : nx → ℝ) (j : ℕ) : nx → ℝ :=
  kalmanTransition F j M *ᵥ (kbCtrlPartial F G Θ M N j *ᵥ c)

private noncomputable def kbLowerU (F : ℕ → Matrix nx nx ℝ) (G : ℕ → Matrix nx nw ℝ)
    (M : ℕ) (c : nx → ℝ) (j : ℕ) : nw → ℝ :=
  (G j)ᵀ *ᵥ ((kalmanTransition F M (j + 1))ᵀ *ᵥ c)

private lemma kbLowerX_sub_step {F : ℕ → Matrix nx nx ℝ} (G : ℕ → Matrix nx nw ℝ)
    (Θ : ℕ → Matrix nw nw ℝ) (hF : ∀ k, IsUnit (F k)) (M N : ℕ) (c : nx → ℝ) {j : ℕ}
    (hj : N ≤ j) :
    kbLowerX F G Θ M N c (j + 1) - G j *ᵥ (Θ j *ᵥ kbLowerU F G M c j) =
      F j *ᵥ kbLowerX F G Θ M N c j := by
  have hTj : kbCtrlPartial F G Θ M N (j + 1) =
      kbCtrlPartial F G Θ M N j + kbCtrlTerm F G Θ M j :=
    Finset.sum_Ico_succ_top hj (kbCtrlTerm F G Θ M)
  have hcomp : kalmanTransition F (j + 1) M * kalmanTransition F M (j + 1) = 1 := by
    rw [kalmanTransition_comp hF, kalmanTransition_self]
  have hx_eq : kbLowerX F G Θ M N c (j + 1) =
      kalmanTransition F (j + 1) M *ᵥ (kbCtrlPartial F G Θ M N j *ᵥ c) +
        G j *ᵥ (Θ j *ᵥ kbLowerU F G M c j) := by
    dsimp only [kbLowerX, kbLowerU]
    rw [hTj, Matrix.add_mulVec, Matrix.mulVec_add]; congr 1
    have hm : kalmanTransition F (j + 1) M * kbCtrlTerm F G Θ M j =
        G j * Θ j * (G j)ᵀ * (kalmanTransition F M (j + 1))ᵀ := by
      dsimp only [kbCtrlTerm]
      simp only [← Matrix.mul_assoc, hcomp, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, hm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hx_eq, add_sub_cancel_right, kalmanTransition_succ_left hF]
  dsimp only [kbLowerX]
  rw [← Matrix.mulVec_mulVec]

private lemma filteredCov_lower_step {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    (G : ℕ → Matrix nx nw ℝ) {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ)
    {R : ℕ → Matrix nz nz ℝ} (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hP₀ : P₀.PosDef)
    (hF : ∀ k, IsUnit (F k)) (M N : ℕ) (c : nx → ℝ) {j : ℕ} (hj : N ≤ j) :
    kbLowerX F G Θ M N c (j + 1) ⬝ᵥ (filteredCov P₀ F G Θ H R (j + 1))⁻¹ *ᵥ
        kbLowerX F G Θ M N c (j + 1) -
      kbLowerX F G Θ M N c j ⬝ᵥ (filteredCov P₀ F G Θ H R j)⁻¹ *ᵥ kbLowerX F G Θ M N c j ≤
      kbLowerU F G M c j ⬝ᵥ Θ j *ᵥ kbLowerU F G M c j +
        (kbCtrlPartial F G Θ M N (j + 1) *ᵥ c) ⬝ᵥ kbInfoTerm F H R M j *ᵥ
          (kbCtrlPartial F G Θ M N (j + 1) *ᵥ c) := by
  have hPj_pd := posDef_filteredCov F G H hP₀ hCov hF j
  have hPpred_pd := posDef_predictedCov F G H hP₀ hCov hF j
  have hprec : (filteredCov P₀ F G Θ H R (j + 1))⁻¹ =
      (predictedCov P₀ F G Θ H R j)⁻¹ + (H j)ᵀ * (R j)⁻¹ * H j := by
    rw [filteredCov_succ, inv_kalmanMeasUpdateCov_eq_precision (H j) hPpred_pd (hCov.2.2 j)]
  have hS_pd : (F j * filteredCov P₀ F G Θ H R j * (F j)ᵀ).PosDef := by
    simpa [Matrix.star_eq_conjTranspose] using
      (hF j).posDef_star_right_conjugate_iff.mpr hPj_pd
  have hq := quad_inv_add_mul_mul_transpose_le hS_pd (hCov.2.1 j) (G j)
    (kbLowerX F G Θ M N c (j + 1)) (kbLowerU F G M c j)
  have hpred_eq : F j * filteredCov P₀ F G Θ H R j * (F j)ᵀ + G j * Θ j * (G j)ᵀ =
      predictedCov P₀ F G Θ H R j := (predictedCov_apply _ _ _ _ _ _ j).symm
  rw [hpred_eq, kbLowerX_sub_step G Θ hF M N c hj, quad_inv_conj (hF j) hPj_pd] at hq
  have hinfo_eq : kbLowerX F G Θ M N c (j + 1) ⬝ᵥ ((H j)ᵀ * (R j)⁻¹ * H j) *ᵥ
        kbLowerX F G Θ M N c (j + 1) =
      (kbCtrlPartial F G Θ M N (j + 1) *ᵥ c) ⬝ᵥ kbInfoTerm F H R M j *ᵥ
        (kbCtrlPartial F G Θ M N (j + 1) *ᵥ c) := by
    dsimp only [kbLowerX]
    rw [dotProduct_mulVec_left]
    simp only [kbInfoTerm, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hprec, Matrix.add_mulVec, dotProduct_add, hinfo_eq]
  linarith only [hq]

private lemma filteredCov_lower_sum_u {F : ℕ → Matrix nx nx ℝ} (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} {L : ℕ} {γ₁ γ₂ : ℝ}
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂) {M : ℕ} (hM : L ≤ M)
    (a : nx → ℝ) :
    ∑ j ∈ Finset.Ico (M - L) M,
        kbLowerU F G M ((kalmanControlMatrix F G Θ (M - L) M)⁻¹ *ᵥ a) j ⬝ᵥ
          Θ j *ᵥ kbLowerU F G M ((kalmanControlMatrix F G Θ (M - L) M)⁻¹ *ᵥ a) j ≤
      γ₁⁻¹ * (a ⬝ᵥ a) := by
  set N := M - L
  set 𝒞 := kalmanControlMatrix F G Θ N M
  set c : nx → ℝ := 𝒞⁻¹ *ᵥ a
  have h𝒞_pd : 𝒞.PosDef := posDef_kalmanControlMatrix_of_ucc hUCC hM
  have hCc : 𝒞 *ᵥ c = a := by
    let _ := h𝒞_pd.isUnit.invertible
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hterm : ∀ j, kbLowerU F G M c j ⬝ᵥ Θ j *ᵥ kbLowerU F G M c j =
      c ⬝ᵥ kbCtrlTerm F G Θ M j *ᵥ c := fun j ↦ by
    dsimp only [kbLowerU]
    rw [dotProduct_mulVec_left, dotProduct_mulVec_left, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
    dsimp only [kbCtrlTerm]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have heq : ∑ j ∈ Finset.Ico N M, kbLowerU F G M c j ⬝ᵥ Θ j *ᵥ kbLowerU F G M c j =
      a ⬝ᵥ 𝒞⁻¹ *ᵥ a := by
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← dotProduct_sum, ← Matrix.sum_mulVec]
    have h𝒞sum : ∑ j ∈ Finset.Ico N M, kbCtrlTerm F G Θ M j = 𝒞 :=
      (kalmanControlMatrix_def F G Θ N M).symm
    rw [h𝒞sum, hCc, dotProduct_comm c a]
  rw [heq]
  simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
    posSemidef_sub_dotProduct (posSemidef_inv_le_smul_inv hUCC.2.1 (hUCC.2.2.2 M hM).1) a

private lemma filteredCov_lower_sum_info {F : ℕ → Matrix nx nx ℝ} (G : ℕ → Matrix nx nw ℝ)
    {Θ : ℕ → Matrix nw nw ℝ} (H : ℕ → Matrix nz nx ℝ) {R : ℕ → Matrix nz nz ℝ}
    (hΘ : ∀ j, (Θ j).PosSemidef) (hR : ∀ j, (R j).PosDef) {L : ℕ} {β₁ β₂ γ₁ γ₂ : ℝ}
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂)
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂) {M : ℕ} (hM : L ≤ M)
    (a : nx → ℝ) :
    ∑ j ∈ Finset.Ico (M - L) M,
        (kbCtrlPartial F G Θ M (M - L) (j + 1) *ᵥ
            ((kalmanControlMatrix F G Θ (M - L) M)⁻¹ *ᵥ a)) ⬝ᵥ
          kbInfoTerm F H R M j *ᵥ
            (kbCtrlPartial F G Θ M (M - L) (j + 1) *ᵥ
              ((kalmanControlMatrix F G Θ (M - L) M)⁻¹ *ᵥ a)) ≤
      (Fintype.card nx : ℝ) * β₂ * ((γ₂ / γ₁) ^ 2 * (a ⬝ᵥ a)) := by
  set N := M - L
  have h𝒞_eq : ∑ i ∈ Finset.Ico N M, kbCtrlTerm F G Θ M i = kalmanControlMatrix F G Θ N M :=
    (kalmanControlMatrix_def F G Θ N M).symm
  have hℐ_eq : ∑ j ∈ Finset.Ico N M, kbInfoTerm F H R M j = kalmanInfoMatrix F H R N M :=
    (kalmanInfoMatrix_def F H R N M).symm
  have h𝒞_lu := hUCC.2.2.2 M hM
  refine sum_quad_le_card_mul (Q := kbInfoTerm F H R M)
    (fun j ↦ posSemidef_infoTerm _ _ (hR j).posSemidef)
    (hℐ_eq ▸ (hUCO.2.2.2 M hM).2)
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    fun j hj ↦ ?_
  dsimp only [kbCtrlPartial]
  rw [← h𝒞_eq]
  exact partial_sum_mulVec_sq_le (f := kbCtrlTerm F G Θ M)
    (fun i ↦ posSemidef_ctrlTerm _ _ (hΘ i))
    (Finset.Ico_subset_Ico_right (Finset.mem_Ico.mp hj).2) hUCC.2.1 hUCC.2.2.1
    (h𝒞_eq ▸ h𝒞_lu.1) (h𝒞_eq ▸ h𝒞_lu.2) a

/-- Jazwinski Lemma 7.2: under UCO and UCC, for all $M \ge L$, the filtered covariance satisfies
$P_{M|M} \succeq \bigl(\gamma_1^{-1} + n_x \beta_2 (\gamma_2 / \gamma_1)^2\bigr)^{-1} I$. -/
theorem le_filteredCov_of_uco_ucc {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ} {H : ℕ → Matrix nz nx ℝ}
    {R : ℕ → Matrix nz nz ℝ} {L : ℕ} {β₁ β₂ γ₁ γ₂ : ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hP₀ : P₀.PosDef) (hF : ∀ k, IsUnit (F k))
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂)
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂) (M : ℕ) (hM : L ≤ M) :
    (filteredCov P₀ F G Θ H R M -
      (γ₁⁻¹ + (Fintype.card nx : ℝ) * β₂ * (γ₂ / γ₁) ^ 2)⁻¹ • (1 : Matrix nx nx ℝ)).PosSemidef := by
  set κ : ℝ := γ₁⁻¹ + (Fintype.card nx : ℝ) * β₂ * (γ₂ / γ₁) ^ 2
  have hβ₂0 : 0 ≤ β₂ := (hUCO.2.1.trans_le hUCO.2.2.1).le
  have hκ_pos : 0 < κ := add_pos_of_pos_of_nonneg (inv_pos.mpr hUCC.2.1) (by positivity)
  have hPM_pd : (filteredCov P₀ F G Θ H R M).PosDef := posDef_filteredCov F G H hP₀ hCov hF M
  suffices hinv : (κ • (1 : Matrix nx nx ℝ) - (filteredCov P₀ F G Θ H R M)⁻¹).PosSemidef by
    let _ := hPM_pd.isUnit.invertible
    simpa only [Matrix.inv_inv_of_invertible, inv_smul_one hκ_pos.ne'] using
      posDef_inv_sub_inv hPM_pd.inv hinv
  rw [posSemidef_smul_one_iff hPM_pd.inv.isHermitian.isSymm]; intro a
  set N := M - L
  set c : nx → ℝ := (kalmanControlMatrix F G Θ N M)⁻¹ *ᵥ a
  have h𝒞_pd : (kalmanControlMatrix F G Θ N M).PosDef := posDef_kalmanControlMatrix_of_ucc hUCC hM
  have hCc : kalmanControlMatrix F G Θ N M *ᵥ c = a := by
    let _ := h𝒞_pd.isUnit.invertible
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  have hxM : kbLowerX F G Θ M N c M = a := by
    dsimp only [kbLowerX, kbCtrlPartial, kbCtrlTerm]
    rw [kalmanTransition_self, Matrix.one_mulVec, ← kalmanControlMatrix_def F G Θ N M, hCc]
  have hxN : kbLowerX F G Θ M N c N = 0 := by
    dsimp only [kbLowerX, kbCtrlPartial]
    rw [Finset.Ico_self, Finset.sum_empty, Matrix.zero_mulVec, Matrix.mulVec_zero]
  have htel := sum_Ico_sub
    (fun k ↦ kbLowerX F G Θ M N c k ⬝ᵥ (filteredCov P₀ F G Θ H R k)⁻¹ *ᵥ
      kbLowerX F G Θ M N c k)
    (Nat.sub_le M L)
  rw [hxM, hxN, zero_dotProduct, sub_zero] at htel
  have hsum : a ⬝ᵥ (filteredCov P₀ F G Θ H R M)⁻¹ *ᵥ a ≤
      (∑ j ∈ Finset.Ico N M, kbLowerU F G M c j ⬝ᵥ Θ j *ᵥ kbLowerU F G M c j) +
        ∑ j ∈ Finset.Ico N M, (kbCtrlPartial F G Θ M N (j + 1) *ᵥ c) ⬝ᵥ kbInfoTerm F H R M j *ᵥ
          (kbCtrlPartial F G Θ M N (j + 1) *ᵥ c) := by
    have hle := Finset.sum_le_sum (s := Finset.Ico N M) fun j hj ↦
      filteredCov_lower_step G H hCov hP₀ hF M N c (Finset.mem_Ico.mp hj).1
    rwa [htel, Finset.sum_add_distrib] at hle
  have hu_sum : ∑ j ∈ Finset.Ico N M, kbLowerU F G M c j ⬝ᵥ Θ j *ᵥ kbLowerU F G M c j ≤
      γ₁⁻¹ * (a ⬝ᵥ a) := filteredCov_lower_sum_u G hUCC hM a
  have hI_sum : ∑ j ∈ Finset.Ico N M, (kbCtrlPartial F G Θ M N (j + 1) *ᵥ c) ⬝ᵥ
      kbInfoTerm F H R M j *ᵥ (kbCtrlPartial F G Θ M N (j + 1) *ᵥ c) ≤
      (Fintype.card nx : ℝ) * β₂ * ((γ₂ / γ₁) ^ 2 * (a ⬝ᵥ a)) :=
    filteredCov_lower_sum_info G H hCov.2.1 hCov.2.2 hUCO hUCC hM a
  linarith only [hsum, hu_sum, hI_sum]

/-- Under UCO and UCC, the entire filtered covariance sequence $\{P_{k|k}\}_{k \ge 0}$ is uniformly
bounded above and away from zero in the Loewner order. -/
theorem exists_posDef_bounds_filteredCov {P₀ : Matrix nx nx ℝ} {F : ℕ → Matrix nx nx ℝ}
    {G : ℕ → Matrix nx nw ℝ} {Θ : ℕ → Matrix nw nw ℝ} {H : ℕ → Matrix nz nx ℝ}
    {R : ℕ → Matrix nz nz ℝ} {L : ℕ} {β₁ β₂ γ₁ γ₂ : ℝ}
    (hCov : IsWellPosedStateSpaceCov P₀ Θ R) (hP₀ : P₀.PosDef) (hF : ∀ k, IsUnit (F k))
    (hUCO : IsUniformlyCompletelyObservable F H R L β₁ β₂)
    (hUCC : IsUniformlyCompletelyControllable F G Θ L γ₁ γ₂) :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧ ∀ k : ℕ,
      (filteredCov P₀ F G Θ H R k - c_lo • (1 : Matrix nx nx ℝ)).PosSemidef ∧
        (c_hi • (1 : Matrix nx nx ℝ) - filteredCov P₀ F G Θ H R k).PosSemidef := by
  have hbnd : ∀ k : ℕ, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      (filteredCov P₀ F G Θ H R k - a • (1 : Matrix nx nx ℝ)).PosSemidef ∧
        (b • (1 : Matrix nx nx ℝ) - filteredCov P₀ F G Θ H R k).PosSemidef :=
    fun k ↦ exists_posDef_loewner_bounds (posDef_filteredCov F G H hP₀ hCov hF k)
  choose a b ha hab ha_lo hb_hi using hbnd
  have hne : (Finset.range L).Nonempty := Finset.nonempty_range_iff.mpr hUCO.1.ne'
  set c_lo_tail : ℝ := (γ₁⁻¹ + (Fintype.card nx : ℝ) * β₂ * (γ₂ / γ₁) ^ 2)⁻¹
  set c_hi_tail : ℝ := β₁⁻¹ + (Fintype.card nx : ℝ) * γ₂ * (β₂ / β₁) ^ 2
  set c_lo : ℝ := min c_lo_tail ((Finset.range L).inf' hne a)
  set c_hi : ℝ := max c_lo (max c_hi_tail ((Finset.range L).sup' hne b))
  have hc_lo_tail : 0 < c_lo_tail := by
    have h1 : 0 < γ₁⁻¹ := inv_pos.mpr hUCC.2.1
    have h2 : 0 ≤ (Fintype.card nx : ℝ) * β₂ * (γ₂ / γ₁) ^ 2 := by
      have := (hUCO.2.1.trans_le hUCO.2.2.1).le; positivity
    exact inv_pos.mpr (by linarith only [h1, h2])
  have hc_lo : 0 < c_lo := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' hne a
    exact lt_min hc_lo_tail (hk₀ ▸ ha k₀)
  refine ⟨c_lo, c_hi, hc_lo, le_max_left _ _, fun k ↦ ?_⟩
  have hps : ∀ {M : Matrix nx nx ℝ} {u v : ℝ},
      (M - v • (1 : Matrix nx nx ℝ)).PosSemidef → u ≤ v →
        (M - u • (1 : Matrix nx nx ℝ)).PosSemidef := fun hMv huv ↦ by
    simpa only [sub_smul, sub_add_sub_cancel] using
      hMv.add ((Matrix.PosSemidef.one).smul (sub_nonneg.mpr huv))
  have hps2 : ∀ {M : Matrix nx nx ℝ} {u v : ℝ},
      (u • (1 : Matrix nx nx ℝ) - M).PosSemidef → u ≤ v →
        (v • (1 : Matrix nx nx ℝ) - M).PosSemidef := fun hMu huv ↦ by
    simpa only [sub_smul, sub_add_sub_cancel] using
      ((Matrix.PosSemidef.one).smul (sub_nonneg.mpr huv)).add hMu
  rcases le_or_gt L k with hLk | hkL
  · exact ⟨hps (le_filteredCov_of_uco_ucc hCov hP₀ hF hUCO hUCC k hLk) (min_le_left _ _),
      hps2 (filteredCov_le_of_uco_ucc hCov hP₀ hF hUCO hUCC k hLk)
        ((le_max_left _ _).trans (le_max_right _ _))⟩
  · have hkmem := Finset.mem_range.mpr hkL
    exact ⟨hps (ha_lo k) ((min_le_right _ _).trans (Finset.inf'_le a hkmem)),
      hps2 (hb_hi k) ((Finset.le_sup' b hkmem).trans
        ((le_max_right _ _).trans (le_max_right _ _)))⟩

end JazwinskiCovarianceBounds

end ProbabilityTheory
