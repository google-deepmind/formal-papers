module

public import PaperLib.Probability.LinearQuadraticGaussian.Basic

import Mathlib.Probability.Independence.Integration

/-!
# Coupled Multiplicative-Noise Sensorimotor LQG Control and Estimation

Reusable Layer 3 foundations for Todorov's (2005) generalized linear-quadratic sensorimotor (LQS)
optimal control and estimation framework with control-dependent and state-dependent multiplicative
noise on canonical `Matrix` carriers over $\mathbb{R}$, built directly on
`PaperLib.Probability.LinearQuadraticGaussian.Basic`, `Matrix.lqrControlHessian`,
`Matrix.lqrGain`, `Matrix.riccatiStep`, `ProbabilityTheory.kalmanInnovCov`,
`ProbabilityTheory.predictorKalmanGain`, `ProbabilityTheory.predictorKalmanCovTV`, and
`ProbabilityTheory.vecSecondMoment`:

1. **Multiplicative-noise covariance and Hessian operators**:
   `ProbabilityTheory.multiplicativeNoiseCov`, `ProbabilityTheory.sensoControlNoiseHessian`, and
   `ProbabilityTheory.sensoStateNoiseCov`, with symmetry, positive semidefiniteness, scalar-scaling,
   and zero-noise identities.
2. **Coupled sensorimotor gains and invertibility**: augmented control Hessian
   `ProbabilityTheory.sensoControlHessian`, sensorimotor control gain
   `ProbabilityTheory.sensoControlGain` (with nonzero scalar scaling invariance and exact reduction
   to `Matrix.lqrGain` at zero control-dependent noise), augmented innovation covariance
   `ProbabilityTheory.sensoInnovCov`, and sensorimotor estimator gain
   `ProbabilityTheory.sensoEstimatorGain` (reducing identically to `predictorKalmanGain` at zero
   state-dependent noise).
3. **Coupled backward cost-to-go recursion $(Z_t^x, Z_t^e)$**: single-step operators
   `ProbabilityTheory.sensoCostToGoXStep` and `ProbabilityTheory.sensoCostToGoEStep`, stabilized
   Joseph identity `ProbabilityTheory.sensoCostToGoXStep_eq_joseph`, symmetry and positive
   semidefiniteness preservation, finite-horizon backward recursion
   `ProbabilityTheory.sensoCostToGoTV`, uniform scalar homogeneity and gain invariance, and exact
   zero-noise reduction of $Z_t^x$ to `ProbabilityTheory.lqrCostToGoTV`.
4. **Coupled forward error-moment recursion $(P_t^e, P_t^{\hat{x}}, P_t^{\hat{x} e})$**:
   single-step operators `ProbabilityTheory.sensoErrorCovStep`,
   `ProbabilityTheory.sensoEstSecondMomentStep`, and `ProbabilityTheory.sensoCrossCovStep`,
   stabilized Joseph identity `ProbabilityTheory.sensoErrorCovStep_eq_joseph`, total state
   second-moment conservation, forward trajectory recursion `ProbabilityTheory.sensoCovTrajTV`,
   cross-moment vanishing under zero internal noise, and exact zero-noise reduction of $P_t^e$ to
   `ProbabilityTheory.predictorKalmanCovTV`.
5. **Measure-theoretic multiplicative-noise second-moment collapse**: Kronecker-delta collapse
   `ProbabilityTheory.vecSecondMoment_sum_smul_mulVec`, feedback specialization
   `ProbabilityTheory.vecSecondMoment_sum_smul_neg_mulVec_eq_multiplicativeNoiseCov`, and
   cross-moment vanishing lemmas under independence.

## Main declarations

- `ProbabilityTheory.multiplicativeNoiseCov`, `ProbabilityTheory.sensoControlNoiseHessian`,
  `ProbabilityTheory.sensoStateNoiseCov`.
- `ProbabilityTheory.sensoControlHessian`, `ProbabilityTheory.sensoControlGain`,
  `ProbabilityTheory.sensoInnovCov`, `ProbabilityTheory.sensoEstimatorGain`,
  `ProbabilityTheory.sensoControlGain_smul`, `ProbabilityTheory.sensoControlGain_zero`,
  `ProbabilityTheory.sensoEstimatorGain_zero`.
- `ProbabilityTheory.sensoCostToGoXStep`, `ProbabilityTheory.sensoCostToGoEStep`,
  `ProbabilityTheory.sensoCostToGoXStep_eq_joseph`,
  `ProbabilityTheory.posSemidef_sensoCostToGoXStep`,
  `ProbabilityTheory.posSemidef_sensoCostToGoEStep`, `ProbabilityTheory.sensoCostToGoTV`,
  `ProbabilityTheory.isSymm_sensoCostToGoTV`, `ProbabilityTheory.posSemidef_sensoCostToGoTV`,
  `ProbabilityTheory.sensoCostToGoTV_smul`,
  `ProbabilityTheory.sensoControlGain_sensoCostToGoTV_smul`,
  `ProbabilityTheory.sensoCostToGoTV_fst_zero_noise`.
- `ProbabilityTheory.sensoErrorCovStep`, `ProbabilityTheory.sensoEstSecondMomentStep`,
  `ProbabilityTheory.sensoCrossCovStep`, `ProbabilityTheory.sensoErrorCovStep_eq_joseph`,
  `ProbabilityTheory.posSemidef_sensoErrorCovStep_of_sensoEstimatorGain`,
  `ProbabilityTheory.sensoErrorCovStep_add_estSecondMomentStep_add_crossCovStep`,
  `ProbabilityTheory.sensoCovTrajTV`,
  `ProbabilityTheory.sensoCovTrajTV_snd_snd_eq_zero_of_zero_internalNoise`,
  `ProbabilityTheory.sensoCovTrajTV_fst_zero_noise`.
- `ProbabilityTheory.vecSecondMoment_sum_smul_mulVec`,
  `ProbabilityTheory.vecSecondMoment_sum_smul_neg_mulVec_eq_multiplicativeNoiseCov`,
  `ProbabilityTheory.integral_sum_smul_mulVec_cross_eq_zero`,
  `ProbabilityTheory.integral_sum_smul_mulVec_cross_eq_zero_of_indepFun`,
  `ProbabilityTheory.integral_sum_smul_mulVec_mul_eq_zero`.
- Non-vacuity and separation witnesses on `Fin 2`:
  `ProbabilityTheory.exists_sensoControlGain_ne_lqrGain_fin_two`,
  `ProbabilityTheory.exists_sensoEstimatorGain_ne_predictorKalmanGain_fin_two`,
  `ProbabilityTheory.exists_vecSecondMoment_sum_smul_mulVec_fin_two`.
-/

@[expose] public section

open scoped Matrix

namespace ProbabilityTheory

/-! ### Private matrix and induction helpers -/

section PrivateHelpers

private lemma senso_backward_ind {N : ℕ} {P : ℕ → Prop} (hge : ∀ t, N ≤ t → P t)
    (hstep : ∀ t, t < N → P (t + 1) → P t) : ∀ t, P t := by
  suffices ∀ d t, N - t = d → P t from fun t ↦ this (N - t) t rfl
  intro d; induction d with
  | zero => intro t ht; exact hge t (Nat.sub_eq_zero_iff_le.mp ht)
  | succ d ih => intro t ht; exact hstep t (by omega) (ih (t + 1) (by omega))

private lemma isSymm_finset_sum {ι n : Type*} (s : Finset ι) {f : ι → Matrix n n ℝ}
    (hf : ∀ i ∈ s, (f i).IsSymm) : (∑ i ∈ s, f i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).eq

private lemma posSemidef_finset_sum {ι n : Type*} (s : Finset ι) {f : ι → Matrix n n ℝ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix n n ℝ).PosSemidef)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isSymm_mul_mul_transpose {n m : Type*} [Fintype m] (M : Matrix n m ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (M * S * Mᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
    Matrix.mul_assoc]

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS.eq,
    Matrix.mul_assoc]

private lemma posSemidef_mul_mul_transpose {n m : Type*} [Fintype m] (M : Matrix n m ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same M

end PrivateHelpers

/-! ### Section 1: Multiplicative-noise covariance and Hessian operators -/

section MultiplicativeNoiseOperators

variable {ι nx nu ny : Type*} [Fintype ι] [Fintype nx]

/-- Control-dependent multiplicative-noise state covariance operator
$\sum_i C_i L M L^\top C_i^\top \in M_{n_x}(\mathbb{R})$. -/
def multiplicativeNoiseCov [Fintype nu] (C : ι → Matrix nx nu ℝ) (L : Matrix nu nx ℝ)
    (M : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  ∑ i : ι, C i * L * M * Lᵀ * (C i)ᵀ

/-- Definitional formula for `multiplicativeNoiseCov`. -/
lemma multiplicativeNoiseCov_def [Fintype nu] (C : ι → Matrix nx nu ℝ) (L : Matrix nu nx ℝ)
    (M : Matrix nx nx ℝ) :
    multiplicativeNoiseCov C L M = ∑ i : ι, C i * L * M * Lᵀ * (C i)ᵀ := rfl

/-- Entry `(r, s)` of `multiplicativeNoiseCov C L M`. -/
@[simp, grind =] lemma multiplicativeNoiseCov_apply [Fintype nu] (C : ι → Matrix nx nu ℝ)
    (L : Matrix nu nx ℝ) (M : Matrix nx nx ℝ) (r s : nx) :
    multiplicativeNoiseCov C L M r s = (∑ i : ι, C i * L * M * Lᵀ * (C i)ᵀ) r s := rfl

/-- Symmetry of `multiplicativeNoiseCov C L M` whenever `M` is symmetric. -/
theorem isSymm_multiplicativeNoiseCov [Fintype nu] (C : ι → Matrix nx nu ℝ) (L : Matrix nu nx ℝ)
    {M : Matrix nx nx ℝ} (hM : M.IsSymm) : (multiplicativeNoiseCov C L M).IsSymm := by
  rw [multiplicativeNoiseCov_def]
  refine isSymm_finset_sum Finset.univ fun i _ ↦ ?_
  have hrew : C i * L * M * Lᵀ * (C i)ᵀ = (C i * L) * M * (C i * L)ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hrew]
  exact isSymm_mul_mul_transpose (C i * L) hM

/-- Positive semidefiniteness of `multiplicativeNoiseCov C L M` whenever `M` is positive
semidefinite. -/
theorem posSemidef_multiplicativeNoiseCov [Fintype nu] (C : ι → Matrix nx nu ℝ)
    (L : Matrix nu nx ℝ) {M : Matrix nx nx ℝ} (hM : M.PosSemidef) :
    (multiplicativeNoiseCov C L M).PosSemidef := by
  rw [multiplicativeNoiseCov_def]
  refine posSemidef_finset_sum Finset.univ fun i _ ↦ ?_
  have hrew : C i * L * M * Lᵀ * (C i)ᵀ = (C i * L) * M * (C i * L)ᵀ := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hrew]
  exact posSemidef_mul_mul_transpose (C i * L) hM

/-- Linearity of `multiplicativeNoiseCov C L M` in scalar rescaling of `M`. -/
theorem multiplicativeNoiseCov_smul [Fintype nu] (C : ι → Matrix nx nu ℝ) (L : Matrix nu nx ℝ)
    (M : Matrix nx nx ℝ) (α : ℝ) :
    multiplicativeNoiseCov C L (α • M) = α • multiplicativeNoiseCov C L M := by
  simp only [multiplicativeNoiseCov_def, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Vanishing of `multiplicativeNoiseCov` when all control-noise matrices vanish. -/
@[simp] lemma multiplicativeNoiseCov_zero [Fintype nu] (L : Matrix nu nx ℝ) (M : Matrix nx nx ℝ) :
    multiplicativeNoiseCov (0 : ι → Matrix nx nu ℝ) L M = 0 := by
  simp [multiplicativeNoiseCov_def]

/-- Control-dependent multiplicative-noise contribution to the control Hessian:
$\sum_i C_i^\top (Z^x + Z^e) C_i \in M_{n_u}(\mathbb{R})$. -/
def sensoControlNoiseHessian (C : ι → Matrix nx nu ℝ) (Zx Ze : Matrix nx nx ℝ) :
    Matrix nu nu ℝ :=
  ∑ i : ι, (C i)ᵀ * (Zx + Ze) * C i

/-- Definitional formula for `sensoControlNoiseHessian`. -/
lemma sensoControlNoiseHessian_def (C : ι → Matrix nx nu ℝ) (Zx Ze : Matrix nx nx ℝ) :
    sensoControlNoiseHessian C Zx Ze = ∑ i : ι, (C i)ᵀ * (Zx + Ze) * C i := rfl

/-- Entry `(r, s)` of `sensoControlNoiseHessian C Zx Ze`. -/
@[simp, grind =] lemma sensoControlNoiseHessian_apply (C : ι → Matrix nx nu ℝ)
    (Zx Ze : Matrix nx nx ℝ) (r s : nu) :
    sensoControlNoiseHessian C Zx Ze r s = (∑ i : ι, (C i)ᵀ * (Zx + Ze) * C i) r s := rfl

/-- Symmetry of `sensoControlNoiseHessian C Zx Ze` whenever `Zx` and `Ze` are symmetric. -/
theorem isSymm_sensoControlNoiseHessian (C : ι → Matrix nx nu ℝ) {Zx Ze : Matrix nx nx ℝ}
    (hZx : Zx.IsSymm) (hZe : Ze.IsSymm) : (sensoControlNoiseHessian C Zx Ze).IsSymm := by
  rw [sensoControlNoiseHessian_def]
  exact isSymm_finset_sum Finset.univ fun i _ ↦ isSymm_transpose_mul_mul (C i) (hZx.add hZe)

/-- Positive semidefiniteness of `sensoControlNoiseHessian C Zx Ze` whenever `Zx` and `Ze` are
positive semidefinite. -/
theorem posSemidef_sensoControlNoiseHessian (C : ι → Matrix nx nu ℝ)
    {Zx Ze : Matrix nx nx ℝ} (hZx : Zx.PosSemidef) (hZe : Ze.PosSemidef) :
    (sensoControlNoiseHessian C Zx Ze).PosSemidef := by
  rw [sensoControlNoiseHessian_def]
  exact posSemidef_finset_sum Finset.univ fun i _ ↦ posSemidef_transpose_mul_mul (C i) (hZx.add hZe)

/-- Homogeneity of `sensoControlNoiseHessian` under joint scalar rescaling of `(Zx, Ze)`. -/
theorem sensoControlNoiseHessian_smul (C : ι → Matrix nx nu ℝ) (Zx Ze : Matrix nx nx ℝ) (α : ℝ) :
    sensoControlNoiseHessian C (α • Zx) (α • Ze) = α • sensoControlNoiseHessian C Zx Ze := by
  simp only [sensoControlNoiseHessian_def, ← smul_add, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum]

/-- Vanishing of `sensoControlNoiseHessian` when all control-noise matrices vanish. -/
@[simp] lemma sensoControlNoiseHessian_zero (Zx Ze : Matrix nx nx ℝ) :
    sensoControlNoiseHessian (0 : ι → Matrix nx nu ℝ) Zx Ze = 0 := by
  simp [sensoControlNoiseHessian_def]

/-- State-dependent multiplicative observation-noise covariance operator
$\sum_j D_j (P^e + P^{\hat{x}} + P^{\hat{x} e} + (P^{\hat{x} e})^\top) D_j^\top \in
M_{n_y}(\mathbb{R})$. -/
def sensoStateNoiseCov (D : ι → Matrix ny nx ℝ) (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    Matrix ny ny ℝ :=
  ∑ j : ι, D j * (Pe + Pxhat + Pxe + Pxeᵀ) * (D j)ᵀ

/-- Definitional formula for `sensoStateNoiseCov`. -/
lemma sensoStateNoiseCov_def (D : ι → Matrix ny nx ℝ) (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    sensoStateNoiseCov D Pe Pxhat Pxe = ∑ j : ι, D j * (Pe + Pxhat + Pxe + Pxeᵀ) * (D j)ᵀ := rfl

/-- Entry `(r, s)` of `sensoStateNoiseCov D Pe Pxhat Pxe`. -/
@[simp, grind =] lemma sensoStateNoiseCov_apply (D : ι → Matrix ny nx ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) (r s : ny) :
    sensoStateNoiseCov D Pe Pxhat Pxe r s =
      (∑ j : ι, D j * (Pe + Pxhat + Pxe + Pxeᵀ) * (D j)ᵀ) r s := rfl

/-- Symmetry of `sensoStateNoiseCov D Pe Pxhat Pxe` whenever `Pe` and `Pxhat` are symmetric. -/
theorem isSymm_sensoStateNoiseCov (D : ι → Matrix ny nx ℝ) {Pe Pxhat : Matrix nx nx ℝ}
    (Pxe : Matrix nx nx ℝ) (hPe : Pe.IsSymm) (hPxhat : Pxhat.IsSymm) :
    (sensoStateNoiseCov D Pe Pxhat Pxe).IsSymm := by
  have hPx : (Pe + Pxhat + Pxe + Pxeᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_transpose, hPe.eq, hPxhat.eq]
    abel
  rw [sensoStateNoiseCov_def]
  exact isSymm_finset_sum Finset.univ fun j _ ↦ isSymm_mul_mul_transpose (D j) hPx

/-- Positive semidefiniteness of `sensoStateNoiseCov D Pe Pxhat Pxe` whenever the total state
second-moment matrix $P^e + P^{\hat{x}} + P^{\hat{x} e} + (P^{\hat{x} e})^\top$ is positive
semidefinite. -/
theorem posSemidef_sensoStateNoiseCov (D : ι → Matrix ny nx ℝ)
    {Pe Pxhat Pxe : Matrix nx nx ℝ} (hPx : (Pe + Pxhat + Pxe + Pxeᵀ).PosSemidef) :
    (sensoStateNoiseCov D Pe Pxhat Pxe).PosSemidef := by
  rw [sensoStateNoiseCov_def]
  exact posSemidef_finset_sum Finset.univ fun j _ ↦ posSemidef_mul_mul_transpose (D j) hPx

/-- Vanishing of `sensoStateNoiseCov` when all state-dependent noise matrices vanish. -/
@[simp] lemma sensoStateNoiseCov_zero (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    sensoStateNoiseCov (0 : ι → Matrix ny nx ℝ) Pe Pxhat Pxe = 0 := by
  simp [sensoStateNoiseCov_def]

end MultiplicativeNoiseOperators

/-! ### Section 2: Coupled sensorimotor gains and invertibility -/

section SensorimotorGains

variable {ι nx nu ny : Type*} [Fintype ι] [Fintype nx]

/-- Augmented sensorimotor control Hessian
$S_{\mathrm{LQS}}(B, R, C, Z^x, Z^e) = R + B^\top Z^x B + \sum_i C_i^\top (Z^x + Z^e) C_i$. -/
def sensoControlHessian (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ) (C : ι → Matrix nx nu ℝ)
    (Zx Ze : Matrix nx nx ℝ) : Matrix nu nu ℝ :=
  Matrix.lqrControlHessian B R Zx + sensoControlNoiseHessian C Zx Ze

/-- Definitional formula for `sensoControlHessian`. -/
lemma sensoControlHessian_def (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ) (C : ι → Matrix nx nu ℝ)
    (Zx Ze : Matrix nx nx ℝ) :
    sensoControlHessian B R C Zx Ze =
      Matrix.lqrControlHessian B R Zx + sensoControlNoiseHessian C Zx Ze := rfl

/-- Entry `(r, s)` of `sensoControlHessian B R C Zx Ze`. -/
@[simp, grind =] lemma sensoControlHessian_apply (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ)
    (C : ι → Matrix nx nu ℝ) (Zx Ze : Matrix nx nx ℝ) (r s : nu) :
    sensoControlHessian B R C Zx Ze r s =
      (Matrix.lqrControlHessian B R Zx + sensoControlNoiseHessian C Zx Ze) r s := rfl

/-- Symmetry of `sensoControlHessian B R C Zx Ze` whenever `R`, `Zx`, and `Ze` are symmetric. -/
theorem isSymm_sensoControlHessian (B : Matrix nx nu ℝ) {R : Matrix nu nu ℝ}
    (C : ι → Matrix nx nu ℝ) {Zx Ze : Matrix nx nx ℝ}
    (hR : R.IsSymm) (hZx : Zx.IsSymm) (hZe : Ze.IsSymm) :
    (sensoControlHessian B R C Zx Ze).IsSymm :=
  (Matrix.isSymm_lqrControlHessian B hR hZx).add (isSymm_sensoControlNoiseHessian C hZx hZe)

/-- Positive definiteness of `sensoControlHessian B R C Zx Ze` when `R.PosDef`, `Zx.PosSemidef`,
and `Ze.PosSemidef`. -/
theorem posDef_sensoControlHessian [Finite nu] (B : Matrix nx nu ℝ) {R : Matrix nu nu ℝ}
    (C : ι → Matrix nx nu ℝ) {Zx Ze : Matrix nx nx ℝ}
    (hR : R.PosDef) (hZx : Zx.PosSemidef) (hZe : Ze.PosSemidef) :
    (sensoControlHessian B R C Zx Ze).PosDef :=
  (Matrix.posDef_lqrControlHessian B hR hZx).add_posSemidef
    (posSemidef_sensoControlNoiseHessian C hZx hZe)

/-- Invertibility of `sensoControlHessian B R C Zx Ze` when `R.PosDef`, `Zx.PosSemidef`, and
`Ze.PosSemidef`. -/
theorem isUnit_sensoControlHessian [Fintype nu] [DecidableEq nu] (B : Matrix nx nu ℝ)
    {R : Matrix nu nu ℝ} (C : ι → Matrix nx nu ℝ) {Zx Ze : Matrix nx nx ℝ}
    (hR : R.PosDef) (hZx : Zx.PosSemidef) (hZe : Ze.PosSemidef) :
    IsUnit (sensoControlHessian B R C Zx Ze) :=
  (posDef_sensoControlHessian B C hR hZx hZe).isUnit

/-- Homogeneity of `sensoControlHessian` under joint scalar rescaling of `(R, Zx, Ze)`. -/
theorem sensoControlHessian_smul (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ)
    (C : ι → Matrix nx nu ℝ) (Zx Ze : Matrix nx nx ℝ) (α : ℝ) :
    sensoControlHessian B (α • R) C (α • Zx) (α • Ze) = α • sensoControlHessian B R C Zx Ze := by
  rw [sensoControlHessian_def, sensoControlHessian_def, lqrControlHessian_smul,
    sensoControlNoiseHessian_smul, smul_add]

/-- Reduction of `sensoControlHessian` to `Matrix.lqrControlHessian` at zero control noise. -/
@[simp] lemma sensoControlHessian_zero (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ)
    (Zx Ze : Matrix nx nx ℝ) :
    sensoControlHessian B R (0 : ι → Matrix nx nu ℝ) Zx Ze = Matrix.lqrControlHessian B R Zx := by
  rw [sensoControlHessian_def, sensoControlNoiseHessian_zero, add_zero]

/-- Coupled sensorimotor control feedback gain
$L_{\mathrm{LQS}}(A, B, R, C, Z^x, Z^e) = (R + B^\top Z^x B + \sum_i C_i^\top (Z^x + Z^e)
C_i)^{-1} B^\top Z^x A$. -/
noncomputable def sensoControlGain [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ) (C : ι → Matrix nx nu ℝ)
    (Zx Ze : Matrix nx nx ℝ) : Matrix nu nx ℝ :=
  (sensoControlHessian B R C Zx Ze)⁻¹ * (Bᵀ * Zx * A)

/-- Definitional formula for `sensoControlGain`. -/
lemma sensoControlGain_def [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (R : Matrix nu nu ℝ) (C : ι → Matrix nx nu ℝ) (Zx Ze : Matrix nx nx ℝ) :
    sensoControlGain A B R C Zx Ze = (sensoControlHessian B R C Zx Ze)⁻¹ * (Bᵀ * Zx * A) := rfl

/-- Entry `(r, s)` of `sensoControlGain A B R C Zx Ze`. -/
@[simp, grind =] lemma sensoControlGain_apply [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ) (C : ι → Matrix nx nu ℝ)
    (Zx Ze : Matrix nx nx ℝ) (r : nu) (s : nx) :
    sensoControlGain A B R C Zx Ze r s =
      ((sensoControlHessian B R C Zx Ze)⁻¹ * (Bᵀ * Zx * A)) r s := rfl

/-- Left multiplication identity $S_{\mathrm{LQS}} L_{\mathrm{LQS}} = B^\top Z^x A$ when
`sensoControlHessian B R C Zx Ze` is invertible. -/
theorem sensoControlHessian_mul_sensoControlGain [Fintype nu] [DecidableEq nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) {R : Matrix nu nu ℝ} (C : ι → Matrix nx nu ℝ)
    {Zx Ze : Matrix nx nx ℝ} (hS : IsUnit (sensoControlHessian B R C Zx Ze)) :
    sensoControlHessian B R C Zx Ze * sensoControlGain A B R C Zx Ze = Bᵀ * Zx * A := by
  rw [sensoControlGain_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS), Matrix.one_mul]

/-- Right multiplication identity $L_{\mathrm{LQS}}^\top S_{\mathrm{LQS}} = A^\top Z^x B$ when
`R`, `Zx`, and `Ze` are symmetric and `sensoControlHessian B R C Zx Ze` is invertible. -/
theorem transpose_sensoControlGain_mul_sensoControlHessian [Fintype nu] [DecidableEq nu]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) {R : Matrix nu nu ℝ} (C : ι → Matrix nx nu ℝ)
    {Zx Ze : Matrix nx nx ℝ} (hR : R.IsSymm) (hZx : Zx.IsSymm) (hZe : Ze.IsSymm)
    (hS : IsUnit (sensoControlHessian B R C Zx Ze)) :
    (sensoControlGain A B R C Zx Ze)ᵀ * sensoControlHessian B R C Zx Ze = Aᵀ * Zx * B := by
  have htr := congrArg Matrix.transpose (sensoControlHessian_mul_sensoControlGain A B C hS)
  rwa [Matrix.transpose_mul, (isSymm_sensoControlHessian B C hR hZx hZe).eq, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hZx.eq, ← Matrix.mul_assoc] at htr

/-- Strict invariance of `sensoControlGain` under nonzero scalar rescaling of `(R, Zx, Ze)`. -/
theorem sensoControlGain_smul [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ) (C : ι → Matrix nx nu ℝ)
    (Zx Ze : Matrix nx nx ℝ) {α : ℝ} (hα : α ≠ 0) :
    sensoControlGain A B (α • R) C (α • Zx) (α • Ze) = sensoControlGain A B R C Zx Ze := by
  rw [sensoControlGain_def, sensoControlGain_def, sensoControlHessian_smul,
    matrix_inv_smul_real hα, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Reduction of `sensoControlGain` to `Matrix.lqrGain` when all control-noise matrices vanish. -/
@[simp] lemma sensoControlGain_zero [Fintype nu] [DecidableEq nu] (A : Matrix nx nx ℝ)
    (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ) (Zx Ze : Matrix nx nx ℝ) :
    sensoControlGain A B R (0 : ι → Matrix nx nu ℝ) Zx Ze = Matrix.lqrGain A B R Zx := by
  rw [sensoControlGain_def, sensoControlHessian_zero, Matrix.lqrGain_def]

/-- Augmented sensorimotor innovation covariance
$S_{\mathrm{innov}}(H, \Omega_\omega, D, P^e, P^{\hat{x}}, P^{\hat{x} e}) = H P^e H^\top +
\Omega_\omega + \sum_j D_j (P^e + P^{\hat{x}} + P^{\hat{x} e} + (P^{\hat{x} e})^\top) D_j^\top$. -/
def sensoInnovCov (H : Matrix ny nx ℝ) (Ωω : Matrix ny ny ℝ) (D : ι → Matrix ny nx ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) : Matrix ny ny ℝ :=
  kalmanInnovCov H Ωω Pe + sensoStateNoiseCov D Pe Pxhat Pxe

/-- Definitional formula for `sensoInnovCov`. -/
lemma sensoInnovCov_def (H : Matrix ny nx ℝ) (Ωω : Matrix ny ny ℝ) (D : ι → Matrix ny nx ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    sensoInnovCov H Ωω D Pe Pxhat Pxe =
      kalmanInnovCov H Ωω Pe + sensoStateNoiseCov D Pe Pxhat Pxe := rfl

/-- Entry `(r, s)` of `sensoInnovCov H Ωω D Pe Pxhat Pxe`. -/
@[simp, grind =] lemma sensoInnovCov_apply (H : Matrix ny nx ℝ) (Ωω : Matrix ny ny ℝ)
    (D : ι → Matrix ny nx ℝ) (Pe Pxhat Pxe : Matrix nx nx ℝ) (r s : ny) :
    sensoInnovCov H Ωω D Pe Pxhat Pxe r s =
      (kalmanInnovCov H Ωω Pe + sensoStateNoiseCov D Pe Pxhat Pxe) r s := rfl

/-- Symmetry of `sensoInnovCov H Ωω D Pe Pxhat Pxe` whenever `Ωω`, `Pe`, and `Pxhat` are
symmetric. -/
theorem isSymm_sensoInnovCov (H : Matrix ny nx ℝ) {Ωω : Matrix ny ny ℝ} (D : ι → Matrix ny nx ℝ)
    {Pe Pxhat : Matrix nx nx ℝ} (Pxe : Matrix nx nx ℝ)
    (hΩω : Ωω.IsSymm) (hPe : Pe.IsSymm) (hPxhat : Pxhat.IsSymm) :
    (sensoInnovCov H Ωω D Pe Pxhat Pxe).IsSymm := by
  rw [sensoInnovCov_def, kalmanInnovCov_def]
  exact ((isSymm_mul_mul_transpose H hPe).add hΩω).add
    (isSymm_sensoStateNoiseCov D Pxe hPe hPxhat)

/-- Positive definiteness of `sensoInnovCov` when `Pe.PosSemidef`, `Ωω.PosDef`, and the total
state second-moment matrix $P^e + P^{\hat{x}} + P^{\hat{x} e} + (P^{\hat{x} e})^\top$ is positive
semidefinite. -/
theorem posDef_sensoInnovCov [Finite ny] (H : Matrix ny nx ℝ) {Ωω : Matrix ny ny ℝ}
    (D : ι → Matrix ny nx ℝ) {Pe Pxhat Pxe : Matrix nx nx ℝ}
    (hPe : Pe.PosSemidef) (hΩω : Ωω.PosDef) (hPx : (Pe + Pxhat + Pxe + Pxeᵀ).PosSemidef) :
    (sensoInnovCov H Ωω D Pe Pxhat Pxe).PosDef :=
  (posDef_kalmanInnovCov H hPe hΩω).add_posSemidef (posSemidef_sensoStateNoiseCov D hPx)

/-- Invertibility of `sensoInnovCov` under `Pe.PosSemidef`, `Ωω.PosDef`, and positive
semidefiniteness of $P^e + P^{\hat{x}} + P^{\hat{x} e} + (P^{\hat{x} e})^\top$. -/
theorem isUnit_sensoInnovCov [Fintype ny] [DecidableEq ny] (H : Matrix ny nx ℝ)
    {Ωω : Matrix ny ny ℝ} (D : ι → Matrix ny nx ℝ) {Pe Pxhat Pxe : Matrix nx nx ℝ}
    (hPe : Pe.PosSemidef) (hΩω : Ωω.PosDef) (hPx : (Pe + Pxhat + Pxe + Pxeᵀ).PosSemidef) :
    IsUnit (sensoInnovCov H Ωω D Pe Pxhat Pxe) :=
  (posDef_sensoInnovCov H D hPe hΩω hPx).isUnit

/-- Reduction of `sensoInnovCov` to `kalmanInnovCov` when all state-dependent noise matrices
vanish. -/
@[simp] lemma sensoInnovCov_zero (H : Matrix ny nx ℝ) (Ωω : Matrix ny ny ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    sensoInnovCov H Ωω (0 : ι → Matrix ny nx ℝ) Pe Pxhat Pxe = kalmanInnovCov H Ωω Pe := by
  rw [sensoInnovCov_def, sensoStateNoiseCov_zero, add_zero]

/-- Coupled sensorimotor predictor estimator gain
$K_{\mathrm{LQS}}(A, H, \Omega_\omega, D, P^e, P^{\hat{x}}, P^{\hat{x} e}) =
A P^e H^\top S_{\mathrm{innov}}^{-1}$. -/
noncomputable def sensoEstimatorGain [Fintype ny] [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Ωω : Matrix ny ny ℝ) (D : ι → Matrix ny nx ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) : Matrix nx ny ℝ :=
  A * Pe * Hᵀ * (sensoInnovCov H Ωω D Pe Pxhat Pxe)⁻¹

/-- Definitional formula for `sensoEstimatorGain`. -/
lemma sensoEstimatorGain_def [Fintype ny] [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Ωω : Matrix ny ny ℝ) (D : ι → Matrix ny nx ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    sensoEstimatorGain A H Ωω D Pe Pxhat Pxe =
      A * Pe * Hᵀ * (sensoInnovCov H Ωω D Pe Pxhat Pxe)⁻¹ := rfl

/-- Entry `(r, s)` of `sensoEstimatorGain A H Ωω D Pe Pxhat Pxe`. -/
@[simp, grind =] lemma sensoEstimatorGain_apply [Fintype ny] [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Ωω : Matrix ny ny ℝ) (D : ι → Matrix ny nx ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) (r : nx) (s : ny) :
    sensoEstimatorGain A H Ωω D Pe Pxhat Pxe r s =
      (A * Pe * Hᵀ * (sensoInnovCov H Ωω D Pe Pxhat Pxe)⁻¹) r s := rfl

/-- Right multiplication identity $K_{\mathrm{LQS}} S_{\mathrm{innov}} = A P^e H^\top$ when
`sensoInnovCov H Ωω D Pe Pxhat Pxe` is invertible. -/
theorem sensoEstimatorGain_mul_sensoInnovCov [Fintype ny] [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) {Ωω : Matrix ny ny ℝ} (D : ι → Matrix ny nx ℝ)
    {Pe Pxhat Pxe : Matrix nx nx ℝ} (hS : IsUnit (sensoInnovCov H Ωω D Pe Pxhat Pxe)) :
    sensoEstimatorGain A H Ωω D Pe Pxhat Pxe * sensoInnovCov H Ωω D Pe Pxhat Pxe =
      A * Pe * Hᵀ := by
  rw [sensoEstimatorGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS), Matrix.mul_one]

/-- Left multiplication identity $S_{\mathrm{innov}} K_{\mathrm{LQS}}^\top = H P^e A^\top$ when
`Ωω`, `Pe`, `Pxhat` are symmetric and `sensoInnovCov H Ωω D Pe Pxhat Pxe` is invertible. -/
theorem sensoInnovCov_mul_transpose_sensoEstimatorGain [Fintype ny] [DecidableEq ny]
    (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ) {Ωω : Matrix ny ny ℝ} (D : ι → Matrix ny nx ℝ)
    {Pe Pxhat : Matrix nx nx ℝ} (Pxe : Matrix nx nx ℝ)
    (hΩω : Ωω.IsSymm) (hPe : Pe.IsSymm) (hPxhat : Pxhat.IsSymm)
    (hS : IsUnit (sensoInnovCov H Ωω D Pe Pxhat Pxe)) :
    sensoInnovCov H Ωω D Pe Pxhat Pxe * (sensoEstimatorGain A H Ωω D Pe Pxhat Pxe)ᵀ =
      H * Pe * Aᵀ := by
  have htr := congrArg Matrix.transpose (sensoEstimatorGain_mul_sensoInnovCov A H D hS)
  rwa [Matrix.transpose_mul, (isSymm_sensoInnovCov H D Pxe hΩω hPe hPxhat).eq,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPe.eq,
    ← Matrix.mul_assoc] at htr

/-- Reduction of `sensoEstimatorGain` to `predictorKalmanGain` when all state-dependent noise
matrices vanish. -/
@[simp] lemma sensoEstimatorGain_zero [Fintype ny] [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) (Ωω : Matrix ny ny ℝ) (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    sensoEstimatorGain A H Ωω (0 : ι → Matrix ny nx ℝ) Pe Pxhat Pxe =
      predictorKalmanGain A H Ωω Pe := by
  rw [sensoEstimatorGain_def, sensoInnovCov_zero, predictorKalmanGain_def,
    kalmanFilterGain_eq_mul_inv_kalmanInnovCov]
  simp only [Matrix.mul_assoc]

end SensorimotorGains

/-! ### Section 3: Coupled backward cost-to-go recursion $(Z_t^x, Z_t^e)$ -/

section BackwardCostToGo

variable {ιC ιD nx nu ny : Type*} [Fintype ιC] [Fintype ιD] [Fintype nx] [Fintype nu]
  [DecidableEq nu] [Fintype ny]

/-- Single-step backward update of the state cost-to-go matrix $Z^x$:
$Q + A^\top Z^x (A - B L) + \sum_j D_j^\top K^\top Z^e K D_j$, where
$L = \mathrm{sensoControlGain}(A, B, R, C, Z^x, Z^e)$. -/
noncomputable def sensoCostToGoXStep (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (C : ιC → Matrix nx nu ℝ)
    (D : ιD → Matrix ny nx ℝ) (K : Matrix nx ny ℝ) (Zx Ze : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  Q + Aᵀ * Zx * (A - B * sensoControlGain A B R C Zx Ze) +
    ∑ j : ιD, (D j)ᵀ * Kᵀ * Ze * K * D j

/-- Definitional formula for `sensoCostToGoXStep`. -/
lemma sensoCostToGoXStep_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (Q : Matrix nx nx ℝ)
    (R : Matrix nu nu ℝ) (C : ιC → Matrix nx nu ℝ) (D : ιD → Matrix ny nx ℝ)
    (K : Matrix nx ny ℝ) (Zx Ze : Matrix nx nx ℝ) :
    sensoCostToGoXStep A B Q R C D K Zx Ze =
      Q + Aᵀ * Zx * (A - B * sensoControlGain A B R C Zx Ze) +
        ∑ j : ιD, (D j)ᵀ * Kᵀ * Ze * K * D j := rfl

/-- Entry `(r, s)` of `sensoCostToGoXStep A B Q R C D K Zx Ze`. -/
@[simp, grind =] lemma sensoCostToGoXStep_apply (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (C : ιC → Matrix nx nu ℝ)
    (D : ιD → Matrix ny nx ℝ) (K : Matrix nx ny ℝ) (Zx Ze : Matrix nx nx ℝ) (r s : nx) :
    sensoCostToGoXStep A B Q R C D K Zx Ze r s =
      (Q + Aᵀ * Zx * (A - B * sensoControlGain A B R C Zx Ze) +
        ∑ j : ιD, (D j)ᵀ * Kᵀ * Ze * K * D j) r s := rfl

/-- Single-step backward update of the estimation-error cost-to-go matrix $Z^e$:
$A^\top Z^x B L + (A - K H)^\top Z^e (A - K H)$, where
$L = \mathrm{sensoControlGain}(A, B, R, C, Z^x, Z^e)$. -/
noncomputable def sensoCostToGoEStep (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (R : Matrix nu nu ℝ) (C : ιC → Matrix nx nu ℝ) (H : Matrix ny nx ℝ)
    (K : Matrix nx ny ℝ) (Zx Ze : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  Aᵀ * Zx * B * sensoControlGain A B R C Zx Ze + (A - K * H)ᵀ * Ze * (A - K * H)

/-- Definitional formula for `sensoCostToGoEStep`. -/
lemma sensoCostToGoEStep_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (R : Matrix nu nu ℝ)
    (C : ιC → Matrix nx nu ℝ) (H : Matrix ny nx ℝ) (K : Matrix nx ny ℝ)
    (Zx Ze : Matrix nx nx ℝ) :
    sensoCostToGoEStep A B R C H K Zx Ze =
      Aᵀ * Zx * B * sensoControlGain A B R C Zx Ze + (A - K * H)ᵀ * Ze * (A - K * H) := rfl

/-- Entry `(r, s)` of `sensoCostToGoEStep A B R C H K Zx Ze`. -/
@[simp, grind =] lemma sensoCostToGoEStep_apply (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (R : Matrix nu nu ℝ) (C : ιC → Matrix nx nu ℝ) (H : Matrix ny nx ℝ)
    (K : Matrix nx ny ℝ) (Zx Ze : Matrix nx nx ℝ) (r s : nx) :
    sensoCostToGoEStep A B R C H K Zx Ze r s =
      (Aᵀ * Zx * B * sensoControlGain A B R C Zx Ze + (A - K * H)ᵀ * Ze * (A - K * H)) r s := rfl

/-- Symmetry preservation of `sensoCostToGoXStep` whenever `Q`, `R`, `Zx`, and `Ze` are
symmetric. -/
theorem isSymm_sensoCostToGoXStep (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (C : ιC → Matrix nx nu ℝ)
    (D : ιD → Matrix ny nx ℝ) (K : Matrix nx ny ℝ) {Zx Ze : Matrix nx nx ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hZx : Zx.IsSymm) (hZe : Ze.IsSymm) :
    (sensoCostToGoXStep A B Q R C D K Zx Ze).IsSymm := by
  have hSinv : ((sensoControlHessian B R C Zx Ze)⁻¹).IsSymm :=
    (isSymm_sensoControlHessian B C hR hZx hZe).inv
  have htr : (Bᵀ * Zx * A)ᵀ = Aᵀ * Zx * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hZx.eq,
      ← Matrix.mul_assoc]
  have hquad : (Aᵀ * Zx * B * sensoControlGain A B R C Zx Ze).IsSymm := by
    have hqeq : Aᵀ * Zx * B * sensoControlGain A B R C Zx Ze =
        (Bᵀ * Zx * A)ᵀ * (sensoControlHessian B R C Zx Ze)⁻¹ * (Bᵀ * Zx * A) := by
      rw [sensoControlGain_def, htr, ← Matrix.mul_assoc]
    rw [hqeq]
    exact isSymm_transpose_mul_mul (Bᵀ * Zx * A) hSinv
  have hmid : (Aᵀ * Zx * (A - B * sensoControlGain A B R C Zx Ze)).IsSymm := by
    have heq : Aᵀ * Zx * (A - B * sensoControlGain A B R C Zx Ze) =
        Aᵀ * Zx * A - Aᵀ * Zx * B * sensoControlGain A B R C Zx Ze := by
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
    rw [heq]
    exact (isSymm_transpose_mul_mul A hZx).sub hquad
  have hsum : (∑ j : ιD, (D j)ᵀ * Kᵀ * Ze * K * D j).IsSymm := by
    refine isSymm_finset_sum Finset.univ fun j _ ↦ ?_
    have hrew : (D j)ᵀ * Kᵀ * Ze * K * D j = (K * D j)ᵀ * Ze * (K * D j) := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hrew]
    exact isSymm_transpose_mul_mul (K * D j) hZe
  rw [sensoCostToGoXStep_def]
  exact (hQ.add hmid).add hsum

/-- Stabilized Joseph representation of `sensoCostToGoXStep` when `sensoControlHessian B R C Zx Ze`
is invertible:
$Q + (A - B L)^\top Z^x (A - B L) + L^\top R L + \sum_i (C_i L)^\top (Z^x + Z^e) (C_i L) +
\sum_j (K D_j)^\top Z^e (K D_j)$. -/
theorem sensoCostToGoXStep_eq_joseph (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) {R : Matrix nu nu ℝ} (C : ιC → Matrix nx nu ℝ)
    (D : ιD → Matrix ny nx ℝ) (K : Matrix nx ny ℝ) {Zx Ze : Matrix nx nx ℝ}
    (hS : IsUnit (sensoControlHessian B R C Zx Ze)) :
    sensoCostToGoXStep A B Q R C D K Zx Ze =
      Q + (A - B * sensoControlGain A B R C Zx Ze)ᵀ * Zx *
            (A - B * sensoControlGain A B R C Zx Ze) +
        (sensoControlGain A B R C Zx Ze)ᵀ * R * sensoControlGain A B R C Zx Ze +
        (∑ i : ιC, (C i * sensoControlGain A B R C Zx Ze)ᵀ * (Zx + Ze) *
          (C i * sensoControlGain A B R C Zx Ze)) +
        ∑ j : ιD, (K * D j)ᵀ * Ze * (K * D j) := by
  set L := sensoControlGain A B R C Zx Ze
  set S := sensoControlHessian B R C Zx Ze
  have hSL : S * L = Bᵀ * Zx * A := sensoControlHessian_mul_sensoControlGain A B C hS
  have hCsum : ∑ i : ιC, (C i * L)ᵀ * (Zx + Ze) * (C i * L) =
      Lᵀ * sensoControlNoiseHessian C Zx Ze * L := by
    rw [sensoControlNoiseHessian_def, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hDsum : ∑ j : ιD, (D j)ᵀ * Kᵀ * Ze * K * D j = ∑ j : ιD, (K * D j)ᵀ * Ze * (K * D j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hLSL : Lᵀ * Bᵀ * Zx * B * L + Lᵀ * R * L + Lᵀ * sensoControlNoiseHessian C Zx Ze * L =
      Lᵀ * Bᵀ * Zx * A := by
    have hSdef : R + Bᵀ * Zx * B + sensoControlNoiseHessian C Zx Ze = S := by
      dsimp only [S]; rw [sensoControlHessian_def, Matrix.lqrControlHessian_def]
    calc Lᵀ * Bᵀ * Zx * B * L + Lᵀ * R * L + Lᵀ * sensoControlNoiseHessian C Zx Ze * L
        = Lᵀ * (R + Bᵀ * Zx * B + sensoControlNoiseHessian C Zx Ze) * L := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = Lᵀ * (S * L) := by rw [hSdef, Matrix.mul_assoc]
      _ = Lᵀ * Bᵀ * Zx * A := by rw [hSL]; simp only [Matrix.mul_assoc]
  have hmain : (A - B * L)ᵀ * Zx * (A - B * L) + Lᵀ * R * L +
      Lᵀ * sensoControlNoiseHessian C Zx Ze * L = Aᵀ * Zx * (A - B * L) := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul]
    have hexp : (Aᵀ - Lᵀ * Bᵀ) * Zx * (A - B * L) =
        Aᵀ * Zx * A - Aᵀ * Zx * B * L - Lᵀ * Bᵀ * Zx * A + Lᵀ * Bᵀ * Zx * B * L := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [hexp, show Aᵀ * Zx * (A - B * L) = Aᵀ * Zx * A - Aᵀ * Zx * B * L by
      simp only [Matrix.mul_sub, Matrix.mul_assoc]]
    rw [show Aᵀ * Zx * A - Aᵀ * Zx * B * L - Lᵀ * Bᵀ * Zx * A + Lᵀ * Bᵀ * Zx * B * L +
          Lᵀ * R * L + Lᵀ * sensoControlNoiseHessian C Zx Ze * L =
        Aᵀ * Zx * A - Aᵀ * Zx * B * L - Lᵀ * Bᵀ * Zx * A +
          (Lᵀ * Bᵀ * Zx * B * L + Lᵀ * R * L + Lᵀ * sensoControlNoiseHessian C Zx Ze * L) by abel,
      hLSL]
    abel
  rw [sensoCostToGoXStep_def, hCsum, hDsum, ← hmain]
  abel

/-- Positive semidefiniteness of `sensoCostToGoXStep` whenever `Q, Zx, Ze` are positive
semidefinite and `R` is positive definite. -/
theorem posSemidef_sensoCostToGoXStep (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {Q : Matrix nx nx ℝ} {R : Matrix nu nu ℝ} (C : ιC → Matrix nx nu ℝ)
    (D : ιD → Matrix ny nx ℝ) (K : Matrix nx ny ℝ) {Zx Ze : Matrix nx nx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hZx : Zx.PosSemidef) (hZe : Ze.PosSemidef) :
    (sensoCostToGoXStep A B Q R C D K Zx Ze).PosSemidef := by
  rw [sensoCostToGoXStep_eq_joseph A B Q C D K (isUnit_sensoControlHessian B C hR hZx hZe)]
  refine (((hQ.add (posSemidef_transpose_mul_mul _ hZx)).add
    (posSemidef_transpose_mul_mul _ hR.posSemidef)).add ?_).add ?_
  · exact posSemidef_finset_sum Finset.univ fun i _ ↦
      posSemidef_transpose_mul_mul _ (hZx.add hZe)
  · exact posSemidef_finset_sum Finset.univ fun j _ ↦ posSemidef_transpose_mul_mul _ hZe

/-- Symmetry preservation of `sensoCostToGoEStep` whenever `R`, `Zx`, and `Ze` are symmetric. -/
theorem isSymm_sensoCostToGoEStep (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {R : Matrix nu nu ℝ} (C : ιC → Matrix nx nu ℝ) (H : Matrix ny nx ℝ) (K : Matrix nx ny ℝ)
    {Zx Ze : Matrix nx nx ℝ} (hR : R.IsSymm) (hZx : Zx.IsSymm) (hZe : Ze.IsSymm) :
    (sensoCostToGoEStep A B R C H K Zx Ze).IsSymm := by
  have hSinv : ((sensoControlHessian B R C Zx Ze)⁻¹).IsSymm :=
    (isSymm_sensoControlHessian B C hR hZx hZe).inv
  have htr : (Bᵀ * Zx * A)ᵀ = Aᵀ * Zx * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hZx.eq,
      ← Matrix.mul_assoc]
  have hqeq : Aᵀ * Zx * B * sensoControlGain A B R C Zx Ze =
      (Bᵀ * Zx * A)ᵀ * (sensoControlHessian B R C Zx Ze)⁻¹ * (Bᵀ * Zx * A) := by
    rw [sensoControlGain_def, htr, ← Matrix.mul_assoc]
  rw [sensoCostToGoEStep_def, hqeq]
  exact (isSymm_transpose_mul_mul (Bᵀ * Zx * A) hSinv).add
    (isSymm_transpose_mul_mul (A - K * H) hZe)

/-- Positive semidefiniteness of `sensoCostToGoEStep` whenever `R` is positive definite and
`Zx, Ze` are positive semidefinite. -/
theorem posSemidef_sensoCostToGoEStep (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    {R : Matrix nu nu ℝ} (C : ιC → Matrix nx nu ℝ) (H : Matrix ny nx ℝ) (K : Matrix nx ny ℝ)
    {Zx Ze : Matrix nx nx ℝ} (hR : R.PosDef) (hZx : Zx.PosSemidef) (hZe : Ze.PosSemidef) :
    (sensoCostToGoEStep A B R C H K Zx Ze).PosSemidef := by
  have hSinv : ((sensoControlHessian B R C Zx Ze)⁻¹).PosSemidef :=
    (posDef_sensoControlHessian B C hR hZx hZe).inv.posSemidef
  have htr : (Bᵀ * Zx * A)ᵀ = Aᵀ * Zx * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hZx.isHermitian.isSymm.eq, ← Matrix.mul_assoc]
  have hqeq : Aᵀ * Zx * B * sensoControlGain A B R C Zx Ze =
      (Bᵀ * Zx * A)ᵀ * (sensoControlHessian B R C Zx Ze)⁻¹ * (Bᵀ * Zx * A) := by
    rw [sensoControlGain_def, htr, ← Matrix.mul_assoc]
  rw [sensoCostToGoEStep_def, hqeq]
  exact (posSemidef_transpose_mul_mul (Bᵀ * Zx * A) hSinv).add
    (posSemidef_transpose_mul_mul (A - K * H) hZe)

/-- Homogeneity of `sensoCostToGoXStep` under nonzero scalar rescaling of `(Q, R, Zx, Ze)`. -/
theorem sensoCostToGoXStep_smul (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (C : ιC → Matrix nx nu ℝ)
    (D : ιD → Matrix ny nx ℝ) (K : Matrix nx ny ℝ) (Zx Ze : Matrix nx nx ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    sensoCostToGoXStep A B (α • Q) (α • R) C D K (α • Zx) (α • Ze) =
      α • sensoCostToGoXStep A B Q R C D K Zx Ze := by
  rw [sensoCostToGoXStep_def, sensoCostToGoXStep_def, sensoControlGain_smul _ _ _ _ _ _ hα]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, Finset.smul_sum]

/-- Homogeneity of `sensoCostToGoEStep` under nonzero scalar rescaling of `(R, Zx, Ze)`. -/
theorem sensoCostToGoEStep_smul (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (R : Matrix nu nu ℝ) (C : ιC → Matrix nx nu ℝ) (H : Matrix ny nx ℝ) (K : Matrix nx ny ℝ)
    (Zx Ze : Matrix nx nx ℝ) {α : ℝ} (hα : α ≠ 0) :
    sensoCostToGoEStep A B (α • R) C H K (α • Zx) (α • Ze) =
      α • sensoCostToGoEStep A B R C H K Zx Ze := by
  rw [sensoCostToGoEStep_def, sensoCostToGoEStep_def, sensoControlGain_smul _ _ _ _ _ _ hα]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Reduction of `sensoCostToGoXStep` to `Matrix.riccatiStep` when both multiplicative noise
families vanish (`C = 0`, `D = 0`), independently of `K` and `Ze`. -/
@[simp] lemma sensoCostToGoXStep_zero_noise (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nu nu ℝ) (K : Matrix nx ny ℝ) (Zx Ze : Matrix nx nx ℝ) :
    sensoCostToGoXStep A B Q R (0 : ιC → Matrix nx nu ℝ) (0 : ιD → Matrix ny nx ℝ) K Zx Ze =
      Matrix.riccatiStep A B Q R Zx := by
  rw [sensoCostToGoXStep_def, sensoControlGain_zero, Matrix.lqrGain_def, Matrix.riccatiStep_def]
  simp only [Pi.zero_apply, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
    Finset.sum_const_zero, add_zero, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Backward time-varying coupled sensorimotor cost-to-go recursion $(Z_t^x, Z_t^e)$: equals
`(QN, 0)` for $t \ge N$, and applies `(sensoCostToGoXStep, sensoCostToGoEStep)` backward for
$t < N$. -/
noncomputable def sensoCostToGoTV (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) (QN : Matrix nx nx ℝ) (N t : ℕ) :
    Matrix nx nx ℝ × Matrix nx nx ℝ :=
  if _ : t < N then
    let next := sensoCostToGoTV A B Q R C D H K QN N (t + 1)
    (sensoCostToGoXStep (A t) (B t) (Q t) (R t) (C t) (D t) (K t) next.1 next.2,
     sensoCostToGoEStep (A t) (B t) (R t) (C t) (H t) (K t) next.1 next.2)
  else (QN, 0)
termination_by N - t

/-- Definitional piecewise formula for `sensoCostToGoTV`. -/
lemma sensoCostToGoTV_def (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) (QN : Matrix nx nx ℝ) (N t : ℕ) :
    sensoCostToGoTV A B Q R C D H K QN N t =
      if t < N then
        let next := sensoCostToGoTV A B Q R C D H K QN N (t + 1)
        (sensoCostToGoXStep (A t) (B t) (Q t) (R t) (C t) (D t) (K t) next.1 next.2,
         sensoCostToGoEStep (A t) (B t) (R t) (C t) (H t) (K t) next.1 next.2)
      else (QN, 0) := by
  rw [sensoCostToGoTV]; split_ifs <;> rfl

/-- Boundary evaluation of `sensoCostToGoTV` at any time $t \ge N$. -/
lemma sensoCostToGoTV_of_ge (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) (QN : Matrix nx nx ℝ) {N t : ℕ}
    (ht : N ≤ t) : sensoCostToGoTV A B Q R C D H K QN N t = (QN, 0) := by
  rw [sensoCostToGoTV_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_lt.mpr ht)

/-- Terminal evaluation `sensoCostToGoTV ... N N = (QN, 0)`. -/
@[simp, grind =] lemma sensoCostToGoTV_self (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) (QN : Matrix nx nx ℝ) (N : ℕ) :
    sensoCostToGoTV A B Q R C D H K QN N N = (QN, 0) :=
  sensoCostToGoTV_of_ge A B Q R C D H K QN le_rfl

/-- One-step backward recursion of `sensoCostToGoTV` for $t < N$. -/
lemma sensoCostToGoTV_of_lt (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) (QN : Matrix nx nx ℝ) {N t : ℕ}
    (ht : t < N) :
    sensoCostToGoTV A B Q R C D H K QN N t =
      let next := sensoCostToGoTV A B Q R C D H K QN N (t + 1)
      (sensoCostToGoXStep (A t) (B t) (Q t) (R t) (C t) (D t) (K t) next.1 next.2,
       sensoCostToGoEStep (A t) (B t) (R t) (C t) (H t) (K t) next.1 next.2) := by
  rw [sensoCostToGoTV_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Symmetry of both cost-to-go components $(Z_t^x, Z_t^e)$ along `sensoCostToGoTV`. -/
theorem isSymm_sensoCostToGoTV (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    {Q : ℕ → Matrix nx nx ℝ} {R : ℕ → Matrix nu nu ℝ}
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) {QN : Matrix nx nx ℝ} {N : ℕ}
    (hQ : ∀ t < N, (Q t).IsSymm) (hR : ∀ t < N, (R t).IsSymm) (hQN : QN.IsSymm) (t : ℕ) :
    (sensoCostToGoTV A B Q R C D H K QN N t).1.IsSymm ∧
      (sensoCostToGoTV A B Q R C D H K QN N t).2.IsSymm := by
  revert t
  refine senso_backward_ind (N := N) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [sensoCostToGoTV_of_ge A B Q R C D H K QN hs]
    exact ⟨hQN, Matrix.isSymm_zero⟩
  · rw [sensoCostToGoTV_of_lt A B Q R C D H K QN hs]
    exact ⟨isSymm_sensoCostToGoXStep (A s) (B s) (C s) (D s) (K s) (hQ s hs) (hR s hs) ih.1 ih.2,
      isSymm_sensoCostToGoEStep (A s) (B s) (C s) (H s) (K s) (hR s hs) ih.1 ih.2⟩

/-- Positive semidefiniteness of both cost-to-go components $(Z_t^x, Z_t^e)$ along
`sensoCostToGoTV`. -/
theorem posSemidef_sensoCostToGoTV (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    {Q : ℕ → Matrix nx nx ℝ} {R : ℕ → Matrix nu nu ℝ}
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) {QN : Matrix nx nx ℝ} {N : ℕ}
    (hQ : ∀ t < N, (Q t).PosSemidef) (hR : ∀ t < N, (R t).PosDef) (hQN : QN.PosSemidef) (t : ℕ) :
    (sensoCostToGoTV A B Q R C D H K QN N t).1.PosSemidef ∧
      (sensoCostToGoTV A B Q R C D H K QN N t).2.PosSemidef := by
  revert t
  refine senso_backward_ind (N := N) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [sensoCostToGoTV_of_ge A B Q R C D H K QN hs]
    exact ⟨hQN, Matrix.PosSemidef.zero⟩
  · rw [sensoCostToGoTV_of_lt A B Q R C D H K QN hs]
    exact ⟨posSemidef_sensoCostToGoXStep (A s) (B s) (C s) (D s) (K s) (hQ s hs) (hR s hs)
        ih.1 ih.2,
      posSemidef_sensoCostToGoEStep (A s) (B s) (C s) (H s) (K s) (hR s hs) ih.1 ih.2⟩

/-- Uniform nonzero scalar rescaling of `(Q, R, QN)` scales both components of `sensoCostToGoTV`
by `α`. -/
theorem sensoCostToGoTV_smul (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) (QN : Matrix nx nx ℝ)
    {α : ℝ} (hα : α ≠ 0) (N t : ℕ) :
    sensoCostToGoTV A B (fun s ↦ α • Q s) (fun s ↦ α • R s) C D H K (α • QN) N t =
      (α • (sensoCostToGoTV A B Q R C D H K QN N t).1,
       α • (sensoCostToGoTV A B Q R C D H K QN N t).2) := by
  revert t
  refine senso_backward_ind (N := N) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [sensoCostToGoTV_of_ge _ _ _ _ _ _ _ _ _ hs, sensoCostToGoTV_of_ge _ _ _ _ _ _ _ _ _ hs,
      smul_zero]
  · rw [sensoCostToGoTV_of_lt _ _ _ _ _ _ _ _ _ hs, sensoCostToGoTV_of_lt _ _ _ _ _ _ _ _ _ hs, ih]
    exact Prod.ext (sensoCostToGoXStep_smul _ _ _ _ _ _ _ _ _ hα)
      (sensoCostToGoEStep_smul _ _ _ _ _ _ _ _ hα)

/-- Strict invariance of the sensorimotor control gain sequence along `sensoCostToGoTV` under
uniform nonzero scalar rescaling of `(Q, R, QN)`. -/
theorem sensoControlGain_sensoCostToGoTV_smul (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) (QN : Matrix nx nx ℝ)
    {α : ℝ} (hα : α ≠ 0) (N t : ℕ) :
    sensoControlGain (A t) (B t) (α • R t) (C t)
        (sensoCostToGoTV A B (fun s ↦ α • Q s) (fun s ↦ α • R s) C D H K (α • QN) N (t + 1)).1
        (sensoCostToGoTV A B (fun s ↦ α • Q s) (fun s ↦ α • R s) C D H K (α • QN) N (t + 1)).2 =
      sensoControlGain (A t) (B t) (R t) (C t)
        (sensoCostToGoTV A B Q R C D H K QN N (t + 1)).1
        (sensoCostToGoTV A B Q R C D H K QN N (t + 1)).2 := by
  rw [sensoCostToGoTV_smul A B Q R C D H K QN hα N (t + 1)]
  exact sensoControlGain_smul (A t) (B t) (R t) (C t) _ _ hα

/-- Zero-noise reduction of the state cost-to-go component: when `C = 0` and `D = 0`, the first
component of `sensoCostToGoTV` reduces identically to `lqrCostToGoTV`, independently of `H` and
`K`. -/
theorem sensoCostToGoTV_fst_zero_noise (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ)
    (Q : ℕ → Matrix nx nx ℝ) (R : ℕ → Matrix nu nu ℝ)
    (H : ℕ → Matrix ny nx ℝ) (K : ℕ → Matrix nx ny ℝ) (QN : Matrix nx nx ℝ) (N t : ℕ) :
    (sensoCostToGoTV A B Q R (fun _ ↦ (0 : ιC → Matrix nx nu ℝ))
        (fun _ ↦ (0 : ιD → Matrix ny nx ℝ)) H K QN N t).1 =
      lqrCostToGoTV A B Q R QN N t := by
  revert t
  refine senso_backward_ind (N := N) (fun s hs ↦ ?_) (fun s hs ih ↦ ?_)
  · rw [sensoCostToGoTV_of_ge _ _ _ _ _ _ _ _ _ hs, lqrCostToGoTV_of_ge _ _ _ _ _ hs]
  · rw [sensoCostToGoTV_of_lt _ _ _ _ _ _ _ _ _ hs, lqrCostToGoTV_of_lt _ _ _ _ _ hs]
    dsimp only
    rw [sensoCostToGoXStep_zero_noise, ih]

end BackwardCostToGo

/-! ### Section 4: Coupled forward error-moment recursion -/

section ForwardMomentRecursion

variable {ιC ιD nx nu ny : Type*} [Fintype ιC] [Fintype ιD] [Fintype nx] [Fintype nu] [Fintype ny]

/-- Single-step forward update of the estimation-error covariance $P^e$:
$\Omega_\xi + \Omega_\eta + (A - K H) P^e A^\top + \sum_i C_i L P^{\hat{x}} L^\top C_i^\top$. -/
def sensoErrorCovStep (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωξ Ωη : Matrix nx nx ℝ) (C : ιC → Matrix nx nu ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (Pe Pxhat : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  Ωξ + Ωη + (A - K * H) * Pe * Aᵀ + multiplicativeNoiseCov C L Pxhat

/-- Definitional formula for `sensoErrorCovStep`. -/
lemma sensoErrorCovStep_def (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωξ Ωη : Matrix nx nx ℝ) (C : ιC → Matrix nx nu ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (Pe Pxhat : Matrix nx nx ℝ) :
    sensoErrorCovStep A H Ωξ Ωη C L K Pe Pxhat =
      Ωξ + Ωη + (A - K * H) * Pe * Aᵀ + multiplicativeNoiseCov C L Pxhat := rfl

/-- Entry `(r, s)` of `sensoErrorCovStep A H Ωξ Ωη C L K Pe Pxhat`. -/
@[simp, grind =] lemma sensoErrorCovStep_apply (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωξ Ωη : Matrix nx nx ℝ) (C : ιC → Matrix nx nu ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (Pe Pxhat : Matrix nx nx ℝ) (r s : nx) :
    sensoErrorCovStep A H Ωξ Ωη C L K Pe Pxhat r s =
      (Ωξ + Ωη + (A - K * H) * Pe * Aᵀ + multiplicativeNoiseCov C L Pxhat) r s := rfl

/-- Single-step forward update of the estimate second-moment matrix $P^{\hat{x}}$:
$\Omega_\eta + K H P^e A^\top + (A - B L) P^{\hat{x}} (A - B L)^\top +
(A - B L) P^{\hat{x} e} H^\top K^\top + K H (P^{\hat{x} e})^\top (A - B L)^\top$. -/
def sensoEstSecondMomentStep (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix ny nx ℝ)
    (Ωη : Matrix nx nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  Ωη + K * H * Pe * Aᵀ + (A - B * L) * Pxhat * (A - B * L)ᵀ +
    (A - B * L) * Pxe * Hᵀ * Kᵀ + K * H * Pxeᵀ * (A - B * L)ᵀ

/-- Definitional formula for `sensoEstSecondMomentStep`. -/
lemma sensoEstSecondMomentStep_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix ny nx ℝ)
    (Ωη : Matrix nx nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    sensoEstSecondMomentStep A B H Ωη L K Pe Pxhat Pxe =
      Ωη + K * H * Pe * Aᵀ + (A - B * L) * Pxhat * (A - B * L)ᵀ +
        (A - B * L) * Pxe * Hᵀ * Kᵀ + K * H * Pxeᵀ * (A - B * L)ᵀ := rfl

/-- Entry `(r, s)` of `sensoEstSecondMomentStep A B H Ωη L K Pe Pxhat Pxe`. -/
@[simp, grind =] lemma sensoEstSecondMomentStep_apply (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix ny nx ℝ) (Ωη : Matrix nx nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) (r s : nx) :
    sensoEstSecondMomentStep A B H Ωη L K Pe Pxhat Pxe r s =
      (Ωη + K * H * Pe * Aᵀ + (A - B * L) * Pxhat * (A - B * L)ᵀ +
        (A - B * L) * Pxe * Hᵀ * Kᵀ + K * H * Pxeᵀ * (A - B * L)ᵀ) r s := rfl

/-- Single-step forward update of the estimate-error cross-moment matrix $P^{\hat{x} e}$:
$(A - B L) P^{\hat{x} e} (A - K H)^\top - \Omega_\eta$. -/
def sensoCrossCovStep (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix ny nx ℝ)
    (Ωη : Matrix nx nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (Pxe : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  (A - B * L) * Pxe * (A - K * H)ᵀ - Ωη

/-- Definitional formula for `sensoCrossCovStep`. -/
lemma sensoCrossCovStep_def (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix ny nx ℝ)
    (Ωη : Matrix nx nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ) (Pxe : Matrix nx nx ℝ) :
    sensoCrossCovStep A B H Ωη L K Pxe = (A - B * L) * Pxe * (A - K * H)ᵀ - Ωη := rfl

/-- Entry `(r, s)` of `sensoCrossCovStep A B H Ωη L K Pxe`. -/
@[simp, grind =] lemma sensoCrossCovStep_apply (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ)
    (H : Matrix ny nx ℝ) (Ωη : Matrix nx nx ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (Pxe : Matrix nx nx ℝ) (r s : nx) :
    sensoCrossCovStep A B H Ωη L K Pxe r s =
      ((A - B * L) * Pxe * (A - K * H)ᵀ - Ωη) r s := rfl

/-- **Conservation of total state second moment across one forward update**: whenever $\Omega_\eta$
is symmetric, the sum $P^e_{\mathrm{new}} + P^{\hat{x}}_{\mathrm{new}} +
P^{\hat{x} e}_{\mathrm{new}} + (P^{\hat{x} e}_{\mathrm{new}})^\top$ is independent of the
observation operator $H$, estimator gain $K$, and internal noise $\Omega_\eta$. -/
theorem sensoErrorCovStep_add_estSecondMomentStep_add_crossCovStep
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix ny nx ℝ)
    (Ωξ : Matrix nx nx ℝ) {Ωη : Matrix nx nx ℝ} (hΩη : Ωη.IsSymm)
    (C : ιC → Matrix nx nu ℝ) (L : Matrix nu nx ℝ) (K : Matrix nx ny ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    sensoErrorCovStep A H Ωξ Ωη C L K Pe Pxhat +
        sensoEstSecondMomentStep A B H Ωη L K Pe Pxhat Pxe +
        sensoCrossCovStep A B H Ωη L K Pxe +
        (sensoCrossCovStep A B H Ωη L K Pxe)ᵀ =
      Ωξ + multiplicativeNoiseCov C L Pxhat + A * Pe * Aᵀ +
        (A - B * L) * Pxhat * (A - B * L)ᵀ +
        (A - B * L) * Pxe * Aᵀ + A * Pxeᵀ * (A - B * L)ᵀ := by
  rw [sensoErrorCovStep_def, sensoEstSecondMomentStep_def, sensoCrossCovStep_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hΩη.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Stabilized Joseph form of `sensoErrorCovStep` at the coupled estimator gain
$K = \mathrm{sensoEstimatorGain}(A, H, \Omega_\omega, D, P^e, P^{\hat{x}}, P^{\hat{x} e})$ when
`sensoInnovCov` is invertible. -/
theorem sensoErrorCovStep_eq_joseph [DecidableEq ny] (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωξ : Matrix nx nx ℝ) {Ωω : Matrix ny ny ℝ} (Ωη : Matrix nx nx ℝ)
    (C : ιC → Matrix nx nu ℝ) (D : ιD → Matrix ny nx ℝ) (L : Matrix nu nx ℝ)
    {Pe Pxhat Pxe : Matrix nx nx ℝ} (hS : IsUnit (sensoInnovCov H Ωω D Pe Pxhat Pxe)) :
    sensoErrorCovStep A H Ωξ Ωη C L (sensoEstimatorGain A H Ωω D Pe Pxhat Pxe) Pe Pxhat =
      Ωξ + Ωη +
        (A - sensoEstimatorGain A H Ωω D Pe Pxhat Pxe * H) * Pe *
          (A - sensoEstimatorGain A H Ωω D Pe Pxhat Pxe * H)ᵀ +
        sensoEstimatorGain A H Ωω D Pe Pxhat Pxe *
          (Ωω + sensoStateNoiseCov D Pe Pxhat Pxe) *
          (sensoEstimatorGain A H Ωω D Pe Pxhat Pxe)ᵀ +
        multiplicativeNoiseCov C L Pxhat := by
  set K := sensoEstimatorGain A H Ωω D Pe Pxhat Pxe
  set S := sensoInnovCov H Ωω D Pe Pxhat Pxe
  have hKS : K * S = A * Pe * Hᵀ := sensoEstimatorGain_mul_sensoInnovCov A H D hS
  have hKSKT : K * (H * Pe * Hᵀ) * Kᵀ + K * (Ωω + sensoStateNoiseCov D Pe Pxhat Pxe) * Kᵀ =
      A * Pe * Hᵀ * Kᵀ := by
    have hSdef : H * Pe * Hᵀ + (Ωω + sensoStateNoiseCov D Pe Pxhat Pxe) = S := by
      dsimp only [S]; rw [sensoInnovCov_def, kalmanInnovCov_def, add_assoc]
    calc K * (H * Pe * Hᵀ) * Kᵀ + K * (Ωω + sensoStateNoiseCov D Pe Pxhat Pxe) * Kᵀ
        = K * (H * Pe * Hᵀ + (Ωω + sensoStateNoiseCov D Pe Pxhat Pxe)) * Kᵀ := by
            simp only [Matrix.mul_add, Matrix.add_mul]
      _ = (K * S) * Kᵀ := by rw [hSdef]
      _ = A * Pe * Hᵀ * Kᵀ := by rw [hKS]
  have hmid : (A - K * H) * Pe * (A - K * H)ᵀ +
      K * (Ωω + sensoStateNoiseCov D Pe Pxhat Pxe) * Kᵀ = (A - K * H) * Pe * Aᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul]
    have hexp : (A - K * H) * Pe * (Aᵀ - Hᵀ * Kᵀ) =
        A * Pe * Aᵀ - K * H * Pe * Aᵀ - A * Pe * Hᵀ * Kᵀ + K * (H * Pe * Hᵀ) * Kᵀ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [hexp, show (A - K * H) * Pe * Aᵀ = A * Pe * Aᵀ - K * H * Pe * Aᵀ by
      simp only [Matrix.sub_mul, Matrix.mul_assoc]]
    rw [show A * Pe * Aᵀ - K * H * Pe * Aᵀ - A * Pe * Hᵀ * Kᵀ + K * (H * Pe * Hᵀ) * Kᵀ +
          K * (Ωω + sensoStateNoiseCov D Pe Pxhat Pxe) * Kᵀ =
        A * Pe * Aᵀ - K * H * Pe * Aᵀ - A * Pe * Hᵀ * Kᵀ +
          (K * (H * Pe * Hᵀ) * Kᵀ + K * (Ωω + sensoStateNoiseCov D Pe Pxhat Pxe) * Kᵀ) by abel,
      hKSKT]
    abel
  rw [sensoErrorCovStep_def, ← hmid]
  abel

/-- Symmetry of `sensoErrorCovStep` at `sensoEstimatorGain` when `Ωξ, Ωω, Ωη, Pe, Pxhat` are
symmetric and `sensoInnovCov` is invertible. -/
theorem isSymm_sensoErrorCovStep_of_sensoEstimatorGain [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) {Ωξ : Matrix nx nx ℝ} {Ωω : Matrix ny ny ℝ} {Ωη : Matrix nx nx ℝ}
    (C : ιC → Matrix nx nu ℝ) (D : ιD → Matrix ny nx ℝ) (L : Matrix nu nx ℝ)
    {Pe Pxhat : Matrix nx nx ℝ} (Pxe : Matrix nx nx ℝ)
    (hΩξ : Ωξ.IsSymm) (hΩω : Ωω.IsSymm) (hΩη : Ωη.IsSymm) (hPe : Pe.IsSymm)
    (hPxhat : Pxhat.IsSymm) (hS : IsUnit (sensoInnovCov H Ωω D Pe Pxhat Pxe)) :
    (sensoErrorCovStep A H Ωξ Ωη C L
      (sensoEstimatorGain A H Ωω D Pe Pxhat Pxe) Pe Pxhat).IsSymm := by
  rw [sensoErrorCovStep_eq_joseph A H Ωξ Ωη C D L hS]
  exact (((hΩξ.add hΩη).add (isSymm_mul_mul_transpose _ hPe)).add
    (isSymm_mul_mul_transpose _ (hΩω.add (isSymm_sensoStateNoiseCov D Pxe hPe hPxhat)))).add
    (isSymm_multiplicativeNoiseCov C L hPxhat)

/-- Positive semidefiniteness of `sensoErrorCovStep` at `sensoEstimatorGain` when `Ωξ, Ωη, Pe,
Pxhat` and the total state second moment $P^e + P^{\hat{x}} + P^{\hat{x} e} + (P^{\hat{x} e})^\top$
are positive semidefinite and `Ωω` is positive definite. -/
theorem posSemidef_sensoErrorCovStep_of_sensoEstimatorGain [DecidableEq ny] (A : Matrix nx nx ℝ)
    (H : Matrix ny nx ℝ) {Ωξ : Matrix nx nx ℝ} {Ωω : Matrix ny ny ℝ} {Ωη : Matrix nx nx ℝ}
    (C : ιC → Matrix nx nu ℝ) (D : ιD → Matrix ny nx ℝ) (L : Matrix nu nx ℝ)
    {Pe Pxhat Pxe : Matrix nx nx ℝ}
    (hΩξ : Ωξ.PosSemidef) (hΩω : Ωω.PosDef) (hΩη : Ωη.PosSemidef)
    (hPe : Pe.PosSemidef) (hPxhat : Pxhat.PosSemidef)
    (hPx : (Pe + Pxhat + Pxe + Pxeᵀ).PosSemidef) :
    (sensoErrorCovStep A H Ωξ Ωη C L
      (sensoEstimatorGain A H Ωω D Pe Pxhat Pxe) Pe Pxhat).PosSemidef := by
  rw [sensoErrorCovStep_eq_joseph A H Ωξ Ωη C D L (isUnit_sensoInnovCov H D hPe hΩω hPx)]
  exact (((hΩξ.add hΩη).add (posSemidef_mul_mul_transpose _ hPe)).add
    (posSemidef_mul_mul_transpose _
      (hΩω.posSemidef.add (posSemidef_sensoStateNoiseCov D hPx)))).add
    (posSemidef_multiplicativeNoiseCov C L hPxhat)

/-- Symmetry of `sensoEstSecondMomentStep` at `sensoEstimatorGain` when `Ωω, Ωη, Pe, Pxhat` are
symmetric and `sensoInnovCov` is invertible. -/
theorem isSymm_sensoEstSecondMomentStep_of_sensoEstimatorGain [DecidableEq ny]
    (A : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix ny nx ℝ)
    {Ωω : Matrix ny ny ℝ} {Ωη : Matrix nx nx ℝ} (D : ιD → Matrix ny nx ℝ) (L : Matrix nu nx ℝ)
    {Pe Pxhat : Matrix nx nx ℝ} (Pxe : Matrix nx nx ℝ)
    (hΩω : Ωω.IsSymm) (hΩη : Ωη.IsSymm) (hPe : Pe.IsSymm) (hPxhat : Pxhat.IsSymm)
    (hS : IsUnit (sensoInnovCov H Ωω D Pe Pxhat Pxe)) :
    (sensoEstSecondMomentStep A B H Ωη L
      (sensoEstimatorGain A H Ωω D Pe Pxhat Pxe) Pe Pxhat Pxe).IsSymm := by
  set K := sensoEstimatorGain A H Ωω D Pe Pxhat Pxe
  have hKHPeAT : (K * H * Pe * Aᵀ).IsSymm := by
    have hSKT := sensoInnovCov_mul_transpose_sensoEstimatorGain A H D Pxe hΩω hPe hPxhat hS
    have hrew : K * H * Pe * Aᵀ = K * sensoInnovCov H Ωω D Pe Pxhat Pxe * Kᵀ := by
      calc K * H * Pe * Aᵀ = K * (H * Pe * Aᵀ) := by simp only [Matrix.mul_assoc]
        _ = K * (sensoInnovCov H Ωω D Pe Pxhat Pxe * Kᵀ) := by rw [← hSKT]
        _ = K * sensoInnovCov H Ωω D Pe Pxhat Pxe * Kᵀ := by rw [Matrix.mul_assoc]
    rw [hrew]
    exact isSymm_mul_mul_transpose K (isSymm_sensoInnovCov H D Pxe hΩω hPe hPxhat)
  have hcross : ((A - B * L) * Pxe * Hᵀ * Kᵀ + K * H * Pxeᵀ * (A - B * L)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    abel
  rw [sensoEstSecondMomentStep_def, add_assoc (_ + _ + _)]
  exact ((hΩη.add hKHPeAT).add (isSymm_mul_mul_transpose (A - B * L) hPxhat)).add hcross

/-- Zero-noise reduction of `sensoErrorCovStep` to `kalmanCovarianceStep` when `Ωη = 0`, `C = 0`,
and `D = 0` at `sensoEstimatorGain`. -/
lemma sensoErrorCovStep_zero_noise [DecidableEq ny] (A : Matrix nx nx ℝ) (H : Matrix ny nx ℝ)
    (Ωξ : Matrix nx nx ℝ) (Ωω : Matrix ny ny ℝ) (L : Matrix nu nx ℝ)
    (Pe Pxhat Pxe : Matrix nx nx ℝ) :
    sensoErrorCovStep A H Ωξ 0 (0 : ιC → Matrix nx nu ℝ) L
        (sensoEstimatorGain A H Ωω (0 : ιD → Matrix ny nx ℝ) Pe Pxhat Pxe) Pe Pxhat =
      kalmanCovarianceStep A H Ωξ Ωω Pe := by
  rw [sensoErrorCovStep_def, sensoEstimatorGain_zero, multiplicativeNoiseCov_zero, add_zero,
    add_zero, kalmanCovarianceStep_eq_sub_predictorKalmanGain]
  simp only [Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- Forward time-varying coupled sensorimotor moment recursion $(P_t^e, P_t^{\hat{x}},
P_t^{\hat{x} e})$ initialized at $(P_0, m_0 m_0^\top, 0)$ using the coupled estimator gain
`sensoEstimatorGain` at each step. -/
noncomputable def sensoCovTrajTV [DecidableEq ny]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (H : ℕ → Matrix ny nx ℝ)
    (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ) (Ωη : ℕ → Matrix nx nx ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (L : ℕ → Matrix nu nx ℝ) (P₀ : Matrix nx nx ℝ) (m₀ : nx → ℝ) :
    ℕ → Matrix nx nx ℝ × Matrix nx nx ℝ × Matrix nx nx ℝ
  | 0 => (P₀, Matrix.vecMulVec m₀ m₀, 0)
  | t + 1 =>
      let cur := sensoCovTrajTV A B H Ωξ Ωω Ωη C D L P₀ m₀ t
      let K := sensoEstimatorGain (A t) (H t) (Ωω t) (D t) cur.1 cur.2.1 cur.2.2
      (sensoErrorCovStep (A t) (H t) (Ωξ t) (Ωη t) (C t) (L t) K cur.1 cur.2.1,
       sensoEstSecondMomentStep (A t) (B t) (H t) (Ωη t) (L t) K cur.1 cur.2.1 cur.2.2,
       sensoCrossCovStep (A t) (B t) (H t) (Ωη t) (L t) K cur.2.2)

/-- Structural recursion characterization of `sensoCovTrajTV`. -/
lemma sensoCovTrajTV_def [DecidableEq ny]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (H : ℕ → Matrix ny nx ℝ)
    (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ) (Ωη : ℕ → Matrix nx nx ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (L : ℕ → Matrix nu nx ℝ) (P₀ : Matrix nx nx ℝ) (m₀ : nx → ℝ) :
    sensoCovTrajTV A B H Ωξ Ωω Ωη C D L P₀ m₀ =
      Nat.rec (P₀, Matrix.vecMulVec m₀ m₀, 0) (fun t cur ↦
        let K := sensoEstimatorGain (A t) (H t) (Ωω t) (D t) cur.1 cur.2.1 cur.2.2
        (sensoErrorCovStep (A t) (H t) (Ωξ t) (Ωη t) (C t) (L t) K cur.1 cur.2.1,
         sensoEstSecondMomentStep (A t) (B t) (H t) (Ωη t) (L t) K cur.1 cur.2.1 cur.2.2,
         sensoCrossCovStep (A t) (B t) (H t) (Ωη t) (L t) K cur.2.2)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
      simp only [sensoCovTrajTV]
      rw [ih]

/-- Initial state of `sensoCovTrajTV` at `t = 0`. -/
@[simp, grind =] lemma sensoCovTrajTV_zero [DecidableEq ny]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (H : ℕ → Matrix ny nx ℝ)
    (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ) (Ωη : ℕ → Matrix nx nx ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (L : ℕ → Matrix nu nx ℝ) (P₀ : Matrix nx nx ℝ) (m₀ : nx → ℝ) :
    sensoCovTrajTV A B H Ωξ Ωω Ωη C D L P₀ m₀ 0 = (P₀, Matrix.vecMulVec m₀ m₀, 0) := rfl

/-- One-step forward update of `sensoCovTrajTV`. -/
@[simp, grind =] lemma sensoCovTrajTV_succ [DecidableEq ny]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (H : ℕ → Matrix ny nx ℝ)
    (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ) (Ωη : ℕ → Matrix nx nx ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (L : ℕ → Matrix nu nx ℝ) (P₀ : Matrix nx nx ℝ) (m₀ : nx → ℝ) (t : ℕ) :
    sensoCovTrajTV A B H Ωξ Ωω Ωη C D L P₀ m₀ (t + 1) =
      let cur := sensoCovTrajTV A B H Ωξ Ωω Ωη C D L P₀ m₀ t
      let K := sensoEstimatorGain (A t) (H t) (Ωω t) (D t) cur.1 cur.2.1 cur.2.2
      (sensoErrorCovStep (A t) (H t) (Ωξ t) (Ωη t) (C t) (L t) K cur.1 cur.2.1,
       sensoEstSecondMomentStep (A t) (B t) (H t) (Ωη t) (L t) K cur.1 cur.2.1 cur.2.2,
       sensoCrossCovStep (A t) (B t) (H t) (Ωη t) (L t) K cur.2.2) := rfl

/-- Vanishing of the estimate-error cross-moment $P_t^{\hat{x} e}$ along `sensoCovTrajTV` for all
$t$ whenever internal estimation noise $\Omega_\eta = 0$. -/
theorem sensoCovTrajTV_snd_snd_eq_zero_of_zero_internalNoise [DecidableEq ny]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (H : ℕ → Matrix ny nx ℝ)
    (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ)
    (C : ℕ → ιC → Matrix nx nu ℝ) (D : ℕ → ιD → Matrix ny nx ℝ)
    (L : ℕ → Matrix nu nx ℝ) (P₀ : Matrix nx nx ℝ) (m₀ : nx → ℝ) (t : ℕ) :
    (sensoCovTrajTV A B H Ωξ Ωω (fun _ ↦ 0) C D L P₀ m₀ t).2.2 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [sensoCovTrajTV_succ]
      dsimp only
      rw [sensoCrossCovStep_def, ih, Matrix.mul_zero, Matrix.zero_mul, sub_zero]

/-- Zero-noise reduction of the error-covariance component: when `C = 0`, `D = 0`, and `Ωη = 0`,
the first component $P_t^e$ of `sensoCovTrajTV` reduces identically to `predictorKalmanCovTV`,
independently of `B`, `L`, and `m₀`. -/
theorem sensoCovTrajTV_fst_zero_noise [DecidableEq ny]
    (A : ℕ → Matrix nx nx ℝ) (B : ℕ → Matrix nx nu ℝ) (H : ℕ → Matrix ny nx ℝ)
    (Ωξ : ℕ → Matrix nx nx ℝ) (Ωω : ℕ → Matrix ny ny ℝ)
    (L : ℕ → Matrix nu nx ℝ) (P₀ : Matrix nx nx ℝ) (m₀ : nx → ℝ) (t : ℕ) :
    (sensoCovTrajTV A B H Ωξ Ωω (fun _ ↦ 0)
        (fun _ ↦ (0 : ιC → Matrix nx nu ℝ)) (fun _ ↦ (0 : ιD → Matrix ny nx ℝ))
        L P₀ m₀ t).1 =
      predictorKalmanCovTV A H Ωξ Ωω P₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [sensoCovTrajTV_succ, predictorKalmanCovTV_succ]
      dsimp only
      rw [sensoErrorCovStep_zero_noise, ih]

end ForwardMomentRecursion

/-! ### Section 5: Measure-theoretic multiplicative-noise second-moment collapse -/

section MultiplicativeNoiseMoments

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_mulVec_apply {nx ny : Type*} [Fintype nx] (M : Matrix ny nx ℝ) (r : ny) :
    Measurable (fun x : nx → ℝ ↦ (M *ᵥ x) r) := by
  change Measurable (fun x : nx → ℝ ↦ ∑ a : nx, M r a * x a)
  exact Finset.measurable_sum Finset.univ fun a _ ↦ measurable_const.mul (measurable_pi_apply a)

private lemma memLp_mulVec_apply {nx ny : Type*} [Fintype nx] {P : Measure Ω}
    (M : Matrix ny nx ℝ) {X : Ω → nx → ℝ} (hX : ∀ a, MemLp (fun ω ↦ X ω a) 2 P) (r : ny) :
    MemLp (fun ω ↦ (M *ᵥ X ω) r) 2 P := by
  change MemLp (fun ω ↦ ∑ a : nx, M r a * X ω a) 2 P
  exact memLp_finsetSum Finset.univ fun a _ ↦ (hX a).const_mul (M r a)

/-- **Kronecker-delta collapse for multiplicative-noise second moments**: for a coordinatewise
$L^2(P)$ noise vector $\varepsilon : \Omega \to \iota \to \mathbb{R}$ with orthonormal second
moments $\mathbb{E}[\varepsilon_i \varepsilon_j] = \delta_{ij}$, independent of a coordinatewise
$L^2(P)$ random vector $X : \Omega \to n_x \to \mathbb{R}$,
$\mathbb{E}\bigl[(\sum_i \varepsilon_i M_i X)(\sum_i \varepsilon_i M_i X)^\top\bigr] =
\sum_i M_i\,\mathbb{E}[X X^\top]\,M_i^\top$. -/
theorem vecSecondMoment_sum_smul_mulVec {ι nx ny : Type*} [Fintype ι] [DecidableEq ι] [Fintype nx]
    {P : Measure Ω} (M : ι → Matrix ny nx ℝ) {ε : Ω → ι → ℝ} {X : Ω → nx → ℝ}
    (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P) (hX : ∀ a, MemLp (fun ω ↦ X ω a) 2 P)
    (hIndep : ε ⟂ᵢ[P] X) (hOrtho : ∀ i j, ∫ ω, ε ω i * ε ω j ∂P = if i = j then 1 else 0) :
    vecSecondMoment P (fun ω ↦ ∑ i : ι, ε ω i • (M i *ᵥ X ω)) =
      ∑ i : ι, M i * vecSecondMoment P X * (M i)ᵀ := by
  ext r s
  have hεInt : ∀ i j : ι, Integrable (fun ω ↦ ε ω i * ε ω j) P :=
    fun i j ↦ (hε i).integrable_mul (hε j)
  have hMXInt : ∀ i j : ι, Integrable (fun ω ↦ (M i *ᵥ X ω) r * (M j *ᵥ X ω) s) P :=
    fun i j ↦ (memLp_mulVec_apply (M i) hX r).integrable_mul (memLp_mulVec_apply (M j) hX s)
  have hIndepPair : ∀ i j : ι,
      (fun ω ↦ ε ω i * ε ω j) ⟂ᵢ[P] (fun ω ↦ (M i *ᵥ X ω) r * (M j *ᵥ X ω) s) := by
    intro i j
    exact hIndep.comp ((measurable_pi_apply i).mul (measurable_pi_apply j))
      ((measurable_mulVec_apply (M i) r).mul (measurable_mulVec_apply (M j) s))
  have hProdInt : ∀ i j : ι,
      Integrable (fun ω ↦ (ε ω i * ε ω j) * ((M i *ᵥ X ω) r * (M j *ᵥ X ω) s)) P :=
    fun i j ↦ (hIndepPair i j).integrable_mul (hεInt i j) (hMXInt i j)
  have hpt : (fun ω ↦ (∑ i : ι, ε ω i • (M i *ᵥ X ω)) r * (∑ j : ι, ε ω j • (M j *ᵥ X ω)) s) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, (ε ω i * ε ω j) * ((M i *ᵥ X ω) r * (M j *ᵥ X ω) s) := by
    ext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [vecSecondMoment_apply, hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hProdInt i j]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hProdInt i j]
  have hfactor : ∀ j : ι,
      ∫ ω, (ε ω i * ε ω j) * ((M i *ᵥ X ω) r * (M j *ᵥ X ω) s) ∂P =
        (if i = j then 1 else 0) * ∫ ω, (M i *ᵥ X ω) r * (M j *ᵥ X ω) s ∂P := by
    intro j
    rw [(hIndepPair i j).integral_fun_mul_eq_mul_integral
      (hεInt i j).aestronglyMeasurable (hMXInt i j).aestronglyMeasurable, hOrtho i j]
  simp_rw [hfactor]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← vecSecondMoment_apply P (fun ω ↦ M i *ᵥ X ω) r s, vecSecondMoment_mulVec (M i) hX]

/-- Feedback specialization of `vecSecondMoment_sum_smul_mulVec`: under linear feedback
$u(\omega) = -L X(\omega)$, the second-moment matrix of the control-dependent multiplicative noise
$\sum_i \varepsilon_i C_i (-L X)$ equals `multiplicativeNoiseCov C L (vecSecondMoment P X)`. -/
theorem vecSecondMoment_sum_smul_neg_mulVec_eq_multiplicativeNoiseCov {ι nx nu : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype nx] [Fintype nu] {P : Measure Ω}
    (C : ι → Matrix nx nu ℝ) (L : Matrix nu nx ℝ) {ε : Ω → ι → ℝ} {X : Ω → nx → ℝ}
    (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P) (hX : ∀ a, MemLp (fun ω ↦ X ω a) 2 P)
    (hIndep : ε ⟂ᵢ[P] X) (hOrtho : ∀ i j, ∫ ω, ε ω i * ε ω j ∂P = if i = j then 1 else 0) :
    vecSecondMoment P (fun ω ↦ ∑ i : ι, ε ω i • (C i *ᵥ (-(L *ᵥ X ω)))) =
      multiplicativeNoiseCov C L (vecSecondMoment P X) := by
  have hfun : (fun ω ↦ ∑ i : ι, ε ω i • (C i *ᵥ (-(L *ᵥ X ω)))) =
      fun ω ↦ ∑ i : ι, ε ω i • ((-(C i * L)) *ᵥ X ω) := by
    ext ω r
    simp only [Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
  rw [hfun, vecSecondMoment_sum_smul_mulVec (fun i ↦ -(C i * L)) hε hX hIndep hOrtho,
    multiplicativeNoiseCov_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg]
  simp only [Matrix.mul_assoc]

/-- Vanishing of cross second moments between two multiplicative-noise terms whose noise channels
are orthogonal ($\mathbb{E}[\varepsilon_i \eta_j] = 0$) and jointly independent of $(X, Y)$. -/
theorem integral_sum_smul_mulVec_cross_eq_zero {ι₁ ι₂ nx₁ nx₂ ny₁ ny₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype nx₁] [Fintype nx₂] {P : Measure Ω}
    (M : ι₁ → Matrix ny₁ nx₁ ℝ) (N : ι₂ → Matrix ny₂ nx₂ ℝ)
    {ε : Ω → ι₁ → ℝ} {η : Ω → ι₂ → ℝ} {X : Ω → nx₁ → ℝ} {Y : Ω → nx₂ → ℝ}
    (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P) (hη : ∀ j, MemLp (fun ω ↦ η ω j) 2 P)
    (hX : ∀ a, MemLp (fun ω ↦ X ω a) 2 P) (hY : ∀ b, MemLp (fun ω ↦ Y ω b) 2 P)
    (hIndep : (fun ω ↦ (ε ω, η ω)) ⟂ᵢ[P] (fun ω ↦ (X ω, Y ω)))
    (hCross : ∀ i j, ∫ ω, ε ω i * η ω j ∂P = 0) (r : ny₁) (s : ny₂) :
    ∫ ω, (∑ i : ι₁, ε ω i • (M i *ᵥ X ω)) r * (∑ j : ι₂, η ω j • (N j *ᵥ Y ω)) s ∂P = 0 := by
  have hεηInt : ∀ i j, Integrable (fun ω ↦ ε ω i * η ω j) P :=
    fun i j ↦ (hε i).integrable_mul (hη j)
  have hXYInt : ∀ i j, Integrable (fun ω ↦ (M i *ᵥ X ω) r * (N j *ᵥ Y ω) s) P :=
    fun i j ↦ (memLp_mulVec_apply (M i) hX r).integrable_mul (memLp_mulVec_apply (N j) hY s)
  have hIndepPair : ∀ i j,
      (fun ω ↦ ε ω i * η ω j) ⟂ᵢ[P] (fun ω ↦ (M i *ᵥ X ω) r * (N j *ᵥ Y ω) s) := by
    intro i j
    have hf : Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ p.1 i * p.2 j) :=
      ((measurable_pi_apply i).comp measurable_fst).mul
        ((measurable_pi_apply j).comp measurable_snd)
    have hg : Measurable (fun p : (nx₁ → ℝ) × (nx₂ → ℝ) ↦ (M i *ᵥ p.1) r * (N j *ᵥ p.2) s) :=
      ((measurable_mulVec_apply (M i) r).comp measurable_fst).mul
        ((measurable_mulVec_apply (N j) s).comp measurable_snd)
    exact hIndep.comp hf hg
  have hProdInt : ∀ i j,
      Integrable (fun ω ↦ (ε ω i * η ω j) * ((M i *ᵥ X ω) r * (N j *ᵥ Y ω) s)) P :=
    fun i j ↦ (hIndepPair i j).integrable_mul (hεηInt i j) (hXYInt i j)
  have hpt : (fun ω ↦ (∑ i : ι₁, ε ω i • (M i *ᵥ X ω)) r *
        (∑ j : ι₂, η ω j • (N j *ᵥ Y ω)) s) =
      fun ω ↦ ∑ i : ι₁, ∑ j : ι₂, (ε ω i * η ω j) * ((M i *ᵥ X ω) r * (N j *ᵥ Y ω) s) := by
    ext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hProdInt i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hProdInt i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(hIndepPair i j).integral_fun_mul_eq_mul_integral
    (hεηInt i j).aestronglyMeasurable (hXYInt i j).aestronglyMeasurable, hCross i j, zero_mul]

/-- Specialization of `integral_sum_smul_mulVec_cross_eq_zero` when $\varepsilon \perp\!\!\!\perp
\eta$ and $\mathbb{E}[\varepsilon_i] = 0$. -/
theorem integral_sum_smul_mulVec_cross_eq_zero_of_indepFun {ι₁ ι₂ nx₁ nx₂ ny₁ ny₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype nx₁] [Fintype nx₂] {P : Measure Ω}
    (M : ι₁ → Matrix ny₁ nx₁ ℝ) (N : ι₂ → Matrix ny₂ nx₂ ℝ)
    {ε : Ω → ι₁ → ℝ} {η : Ω → ι₂ → ℝ} {X : Ω → nx₁ → ℝ} {Y : Ω → nx₂ → ℝ}
    (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P) (hη : ∀ j, MemLp (fun ω ↦ η ω j) 2 P)
    (hX : ∀ a, MemLp (fun ω ↦ X ω a) 2 P) (hY : ∀ b, MemLp (fun ω ↦ Y ω b) 2 P)
    (hIndep : (fun ω ↦ (ε ω, η ω)) ⟂ᵢ[P] (fun ω ↦ (X ω, Y ω)))
    (hεη : ε ⟂ᵢ[P] η) (hMeanε : ∀ i, ∫ ω, ε ω i ∂P = 0) (r : ny₁) (s : ny₂) :
    ∫ ω, (∑ i : ι₁, ε ω i • (M i *ᵥ X ω)) r * (∑ j : ι₂, η ω j • (N j *ᵥ Y ω)) s ∂P = 0 := by
  refine integral_sum_smul_mulVec_cross_eq_zero M N hε hη hX hY hIndep (fun i j ↦ ?_) r s
  have hij : (fun ω ↦ ε ω i) ⟂ᵢ[P] (fun ω ↦ η ω j) :=
    hεη.comp (measurable_pi_apply i) (measurable_pi_apply j)
  rw [hij.integral_fun_mul_eq_mul_integral (hε i).aestronglyMeasurable (hη j).aestronglyMeasurable,
    hMeanε i, zero_mul]

/-- Vanishing of the cross expectation between a zero-mean multiplicative-noise term and any
coordinatewise $L^2(P)$ random vector $Y$ jointly independent of $\varepsilon$ with $X$. -/
theorem integral_sum_smul_mulVec_mul_eq_zero {ι nx ny₁ ny₂ : Type*} [Fintype ι] [Fintype nx]
    {P : Measure Ω} (M : ι → Matrix ny₁ nx ℝ) {ε : Ω → ι → ℝ} {X : Ω → nx → ℝ} {Y : Ω → ny₂ → ℝ}
    (hε : ∀ i, Integrable (fun ω ↦ ε ω i) P) (hX : ∀ a, MemLp (fun ω ↦ X ω a) 2 P)
    (hY : ∀ s, MemLp (fun ω ↦ Y ω s) 2 P) (hIndep : ε ⟂ᵢ[P] (fun ω ↦ (X ω, Y ω)))
    (hMeanε : ∀ i, ∫ ω, ε ω i ∂P = 0) (r : ny₁) (s : ny₂) :
    ∫ ω, (∑ i : ι, ε ω i • (M i *ᵥ X ω)) r * Y ω s ∂P = 0 := by
  have hXYInt : ∀ i, Integrable (fun ω ↦ (M i *ᵥ X ω) r * Y ω s) P :=
    fun i ↦ (memLp_mulVec_apply (M i) hX r).integrable_mul (hY s)
  have hIndepPair : ∀ i, (fun ω ↦ ε ω i) ⟂ᵢ[P] (fun ω ↦ (M i *ᵥ X ω) r * Y ω s) := by
    intro i
    have hg : Measurable (fun p : (nx → ℝ) × (ny₂ → ℝ) ↦ (M i *ᵥ p.1) r * p.2 s) :=
      ((measurable_mulVec_apply (M i) r).comp measurable_fst).mul
        ((measurable_pi_apply s).comp measurable_snd)
    exact hIndep.comp (measurable_pi_apply i) hg
  have hProdInt : ∀ i, Integrable (fun ω ↦ ε ω i * ((M i *ᵥ X ω) r * Y ω s)) P :=
    fun i ↦ (hIndepPair i).integrable_mul (hε i) (hXYInt i)
  have hpt : (fun ω ↦ (∑ i : ι, ε ω i • (M i *ᵥ X ω)) r * Y ω s) =
      fun ω ↦ ∑ i : ι, ε ω i * ((M i *ᵥ X ω) r * Y ω s) := by
    ext ω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hpt, integral_finsetSum Finset.univ fun i _ ↦ hProdInt i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [(hIndepPair i).integral_fun_mul_eq_mul_integral
    (hε i).aestronglyMeasurable (hXYInt i).aestronglyMeasurable, hMeanε i, zero_mul]

end MultiplicativeNoiseMoments

/-! ### Section 6: Nontrivial witnesses on `Fin 2` -/

section NontrivialWitnesses

open MeasureTheory

/-- Separation witness on `Fin 2`: nonzero control-dependent noise `C` strictly changes
`sensoControlGain` relative to the additive-noise LQR gain `Matrix.lqrGain`. -/
theorem exists_sensoControlGain_ne_lqrGain_fin_two :
    ∃ (A B R Zx Ze : Matrix (Fin 2) (Fin 2) ℝ) (C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      R.PosDef ∧ Zx.PosSemidef ∧ Ze.PosSemidef ∧
        sensoControlGain A B R C Zx Ze ≠ Matrix.lqrGain A B R Zx := by
  refine ⟨1, 1, 1, 1, 0, fun _ ↦ 1, Matrix.PosDef.one, Matrix.PosDef.one.posSemidef,
    Matrix.PosSemidef.zero, ?_⟩
  have hH_lqr : Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (2 : ℝ) • 1 := by
    rw [Matrix.lqrControlHessian_def]
    simp only [Matrix.transpose_one, Matrix.mul_one, two_smul]
  have hH_senso : sensoControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 = (4 : ℝ) • 1 := by
    rw [sensoControlHessian_def, hH_lqr, sensoControlNoiseHessian_def, Fin.sum_univ_two]
    ext i j
    simp only [add_zero, Matrix.transpose_one, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  rw [sensoControlGain_def, Matrix.lqrGain_def, hH_senso, hH_lqr,
    matrix_inv_smul_real (by norm_num), matrix_inv_smul_real (by norm_num), inv_one] at h00
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul] at h00
  norm_num at h00

/-- Separation witness on `Fin 2`: nonzero state-dependent observation noise `D` strictly changes
`sensoEstimatorGain` relative to `predictorKalmanGain`. -/
theorem exists_sensoEstimatorGain_ne_predictorKalmanGain_fin_two :
    ∃ (A H Ωω Pe Pxhat Pxe : Matrix (Fin 2) (Fin 2) ℝ) (D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      Pe.PosSemidef ∧ Ωω.PosDef ∧ (Pe + Pxhat + Pxe + Pxeᵀ).PosSemidef ∧
        sensoEstimatorGain A H Ωω D Pe Pxhat Pxe ≠ predictorKalmanGain A H Ωω Pe := by
  refine ⟨1, 1, 1, 1, 1, 0, fun _ ↦ 1, Matrix.PosDef.one.posSemidef, Matrix.PosDef.one, ?_, ?_⟩
  · simpa only [Matrix.transpose_zero, add_zero] using
      Matrix.PosDef.one.posSemidef.add Matrix.PosDef.one.posSemidef
  · have hS_kal : kalmanInnovCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (2 : ℝ) • 1 := by
      rw [kalmanInnovCov_def]
      simp only [Matrix.transpose_one, Matrix.mul_one, two_smul]
    have hS_senso : sensoInnovCov (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
        (fun _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 0 = (6 : ℝ) • 1 := by
      rw [sensoInnovCov_def, hS_kal, sensoStateNoiseCov_def, Fin.sum_univ_two]
      ext i j
      simp only [Matrix.transpose_zero, add_zero, Matrix.transpose_one, Matrix.one_mul,
        Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    rw [sensoEstimatorGain_def, predictorKalmanGain_def,
      kalmanFilterGain_eq_mul_inv_kalmanInnovCov, hS_senso, hS_kal,
      matrix_inv_smul_real (by norm_num), matrix_inv_smul_real (by norm_num), inv_one] at h00
    simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
    norm_num at h00

/-- Non-vacuity witness on `Fin 2`: two independent Rademacher noise channels on
`(Bool × Bool) × Bool` and a nontrivial random vector `X` realize
`vecSecondMoment_sum_smul_mulVec` with nonzero second-moment output. -/
theorem exists_vecSecondMoment_sum_smul_mulVec_fin_two :
    ∃ (P : Measure ((Bool × Bool) × Bool)) (_ : IsProbabilityMeasure P)
      (ε : (Bool × Bool) × Bool → Fin 2 → ℝ) (X : (Bool × Bool) × Bool → Fin 2 → ℝ)
      (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      ε ⟂ᵢ[P] X ∧
        (∀ i j, ∫ ω, ε ω i * ε ω j ∂P = if i = j then 1 else 0) ∧
        vecSecondMoment P (fun ω ↦ ∑ i : Fin 2, ε ω i • (M i *ᵥ X ω)) ≠ 0 ∧
        vecSecondMoment P (fun ω ↦ ∑ i : Fin 2, ε ω i • (M i *ᵥ X ω)) =
          ∑ i : Fin 2, M i * vecSecondMoment P X * (M i)ᵀ := by
  let μ : Measure Bool := (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 = 2 by norm_num]
    exact ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  let P : Measure ((Bool × Bool) × Bool) := (μ.prod μ).prod μ
  have hP : IsProbabilityMeasure P := inferInstance
  let rademacher : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ε₀ : Bool × Bool → Fin 2 → ℝ := fun p i ↦
    if i = 0 then rademacher p.1 else rademacher p.2
  let X₀ : Bool → Fin 2 → ℝ := fun b _ ↦ if b then 2 else 0
  let ε : (Bool × Bool) × Bool → Fin 2 → ℝ := fun ω ↦ ε₀ ω.1
  let X : (Bool × Bool) × Bool → Fin 2 → ℝ := fun ω ↦ X₀ ω.2
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hμ_eval : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = (1 / 2 : ℝ) * (f true + f false) := by
    intro f
    simp only [μ, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
  have hIndep : ε ⟂ᵢ[P] X :=
    indepFun_prod (measurable_of_countable ε₀) (measurable_of_countable X₀)
  have hOrtho : ∀ i j : Fin 2, ∫ ω, ε ω i * ε ω j ∂P = if i = j then 1 else 0 := by
    intro i j
    have hprod : ∫ ω, ε ω i * ε ω j ∂P = ∫ p, ε₀ p i * ε₀ p j ∂(μ.prod μ) := by
      dsimp only [P, ε]
      rw [integral_prod (fun ω : (Bool × Bool) × Bool ↦ ε₀ ω.1 i * ε₀ ω.1 j)
        Integrable.of_finite]
      simp only [integral_const, probReal_univ, one_smul]
    rw [hprod, integral_prod (fun p : Bool × Bool ↦ ε₀ p i * ε₀ p j) Integrable.of_finite]
    fin_cases i <;> fin_cases j <;>
      simp only [ε₀, rademacher, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte,
        one_ne_zero, zero_ne_one, hμ_eval] <;> norm_num
  have hEq := vecSecondMoment_sum_smul_mulVec M (fun _ ↦ MemLp.of_discrete)
    (fun _ ↦ MemLp.of_discrete) hIndep hOrtho
  refine ⟨P, hP, ε, X, M, hIndep, hOrtho, ?_, hEq⟩
  intro hzero
  rw [hEq] at hzero
  have h00 := congrFun (congrFun hzero 0) 0
  simp only [M, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Matrix.smul_apply, nsmul_eq_mul, vecSecondMoment_apply,
    Matrix.zero_apply] at h00
  have hXint : ∫ ω, X ω 0 * X ω 0 ∂P = 2 := by
    dsimp only [P, X]
    rw [integral_prod (fun ω : (Bool × Bool) × Bool ↦ X₀ ω.2 0 * X₀ ω.2 0) Integrable.of_finite]
    simp only [integral_const, probReal_univ, one_smul, hμ_eval, X₀]
    norm_num
  rw [hXint] at h00
  norm_num at h00

end NontrivialWitnesses

end ProbabilityTheory
