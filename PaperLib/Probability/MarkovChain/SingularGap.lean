module

public import PaperLib.Probability.MarkovChain.WeightedLp

/-!
# Mean-Zero $L^2(\pi)$ Singular Gap, Adjoint Invariance, Reid's Inequality, and Non-Reversible
# Mixing

Mean-zero $\ell^2(\pi)$ operator norm (`meanZeroL2OpNorm`) and singular gap (`singularGap`) for
finite-state Markov transition matrices (including non-reversible chains and stationary measures
$\pi \ge 0$ with possible zero entries), adjoint invariance of the singular gap under
`weightedAdjoint`, Reid's inequality for positive-semidefinite self-adjoint operators on
$\ell^2(\pi)$, the non-reversible $L^2(\pi)$-to-TV mixing bound, the telescoping perturbation
inequality, and concrete `[Nontrivial]` witnesses on `Fin 2` and `Fin 3`.

## Main declarations

* `ProbabilityTheory.meanZeroL2OpNorm`, `ProbabilityTheory.singularGap`,
  `ProbabilityTheory.meanZeroL2OpNorm_nonneg`, `ProbabilityTheory.meanZeroL2OpNorm_le_one`,
  `ProbabilityTheory.singularGap_nonneg`, `ProbabilityTheory.singularGap_le_one`,
  `ProbabilityTheory.singularGap_mem_Icc`,
  `ProbabilityTheory.weightedL2Norm_mulVec_le_meanZeroL2OpNorm`,
  `ProbabilityTheory.weightedL2Norm_mulVec_le_one_sub_singularGap`,
  `ProbabilityTheory.l2Inner_mulVec_one_eq_zero`,
  `ProbabilityTheory.weightedL2Norm_pow_mulVec_le`,
  `ProbabilityTheory.meanZeroL2OpNorm_le_of_mulVec_le`,
  `ProbabilityTheory.le_singularGap_of_mulVec_le`: mean-zero $\ell^2(\pi)$ operator norm, singular
  gap, invariance of mean-zero vectors, and exponential $\ell^2(\pi)$ contraction.
* `ProbabilityTheory.meanZeroL2OpNorm_weightedAdjoint`,
  `ProbabilityTheory.singularGap_weightedAdjoint`: adjoint invariance of `meanZeroL2OpNorm` and
  `singularGap` under `weightedAdjoint π P` when $\pi > 0$.
* `ProbabilityTheory.weightedL2Norm_mulVec_le_of_selfAdjoint_nonneg`,
  `ProbabilityTheory.le_singularGap_of_selfAdjoint_nonneg`: Reid's inequality bounding the
  mean-zero $\ell^2(\pi)$ operator norm and singular gap of a self-adjoint positive-semidefinite
  operator via its Rayleigh quotient.
* `ProbabilityTheory.sum_abs_sub_vecMul_pow_le_of_singularGap`,
  `ProbabilityTheory.tvDistVec_vecMul_pow_le_of_singularGap`: non-reversible $L^2(\pi)$-to-TV
  mixing inequality without assuming strict positivity $\pi > 0$.
* `ProbabilityTheory.sum_abs_sub_le_pow_add_mul_step`,
  `ProbabilityTheory.tvDistVec_le_pow_add_mul_step`: telescoping coupling/perturbation bound
  relating distance to $\pi$ to $t$-step mixing and one-step nonstationarity.
* `ProbabilityTheory.singularGap_flipChainFinTwo`,
  `ProbabilityTheory.singularGap_swapMatrixFinTwo`,
  `ProbabilityTheory.singularGap_biasedCycleFinThree_pos`,
  `ProbabilityTheory.biasedCycleFinThree_singularGap_witness`: concrete `[Nontrivial]` reversible,
  periodic, and non-reversible witnesses on `Fin 2` and `Fin 3`.

## References

* Jason Gaitonde, Elchanan Mossel, *On Algorithmic Robustness of Corrupted Markov Chains*,
  arXiv:2507.15176 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix

namespace ProbabilityTheory

/-! ### 1. Mean-zero $L^2(\pi)$ operator norm and singular gap -/

section SingularGapDef

variable {S : Type*} [Fintype S]

private lemma l2Inner_eq_weightedL2Inner (π f g : S → ℝ) :
    l2Inner π f g = weightedL2Inner π f g := by
  rw [l2Inner_def, weightedL2Inner_def]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma weightedL2Norm_sq_eq_l2Inner {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) :
    weightedL2Norm π f ^ 2 = l2Inner π f f := by
  rw [weightedL2Norm_sq hπ, l2Inner_def]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma l2Inner_add_right (π f g₁ g₂ : S → ℝ) :
    l2Inner π f (g₁ + g₂) = l2Inner π f g₁ + l2Inner π f g₂ := by
  rw [l2Inner_comm, l2Inner_add_left, l2Inner_comm π g₁ f, l2Inner_comm π g₂ f]

private lemma l2Inner_smul_right (π : S → ℝ) (c : ℝ) (f g : S → ℝ) :
    l2Inner π f (c • g) = c * l2Inner π f g := by
  rw [l2Inner_comm, l2Inner_smul_left, l2Inner_comm]

/-- Mean-zero $\ell^2(\pi) \to \ell^2(\pi)$ operator norm of a matrix $P$:
$\sup\{\|P f\|_{2,\pi} / \|f\|_{2,\pi} : \langle f, \mathbf{1} \rangle_\pi = 0,\,
\|f\|_{2,\pi} > 0\}$
(with $0$ inserted so the empty/constant-only case evaluates to $0$). -/
noncomputable def meanZeroL2OpNorm (P : Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  sSup (insert 0 {r : ℝ | ∃ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 ∧
    0 < weightedL2Norm π f ∧ r = weightedL2Norm π (P *ᵥ f) / weightedL2Norm π f})

/-- Definitional equality for `ProbabilityTheory.meanZeroL2OpNorm`. -/
lemma meanZeroL2OpNorm_def (P : Matrix S S ℝ) (π : S → ℝ) :
    meanZeroL2OpNorm P π = sSup (insert 0 {r : ℝ | ∃ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 ∧
      0 < weightedL2Norm π f ∧ r = weightedL2Norm π (P *ᵥ f) / weightedL2Norm π f}) := rfl

/-- Singular gap $\gamma(P, \pi) = 1 - \|P\|_{\ell^2_0(\pi) \to \ell^2(\pi)}$ of a matrix $P$
with respect to weights $\pi$. -/
noncomputable def singularGap (P : Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  1 - meanZeroL2OpNorm P π

/-- Definitional equality for `ProbabilityTheory.singularGap`. -/
lemma singularGap_def (P : Matrix S S ℝ) (π : S → ℝ) :
    singularGap P π = 1 - meanZeroL2OpNorm P π := rfl

/-- The mean-zero $\ell^2(\pi)$ operator norm is nonnegative. -/
lemma meanZeroL2OpNorm_nonneg (P : Matrix S S ℝ) (π : S → ℝ) :
    0 ≤ meanZeroL2OpNorm P π := by
  rw [meanZeroL2OpNorm_def]
  by_cases h : BddAbove (insert (0 : ℝ) {r : ℝ | ∃ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 ∧
      0 < weightedL2Norm π f ∧ r = weightedL2Norm π (P *ᵥ f) / weightedL2Norm π f})
  · exact le_csSup h (Set.mem_insert 0 _)
  · rw [Real.sSup_of_not_bddAbove h]

/-- The singular gap of any matrix is at most $1$. -/
lemma singularGap_le_one (P : Matrix S S ℝ) (π : S → ℝ) : singularGap P π ≤ 1 := by
  rw [singularGap_def]
  linarith [meanZeroL2OpNorm_nonneg P π]

/-- Upper bound on `meanZeroL2OpNorm` from a uniform contraction bound on mean-zero vectors. -/
lemma meanZeroL2OpNorm_le_of_mulVec_le {P : Matrix S S ℝ} {π : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 →
      weightedL2Norm π (P *ᵥ f) ≤ c * weightedL2Norm π f) :
    meanZeroL2OpNorm P π ≤ c := by
  rw [meanZeroL2OpNorm_def]
  refine Real.sSup_le ?_ hc
  rintro r (rfl | ⟨f, hf, hpos, rfl⟩)
  · exact hc
  · exact (div_le_iff₀ hpos).mpr (hbound f hf)

/-- Lower bound on `singularGap` from a contraction bound `1 - γ` on mean-zero vectors. -/
lemma le_singularGap_of_mulVec_le {P : Matrix S S ℝ} {π : S → ℝ} {γ : ℝ} (hγ : γ ≤ 1)
    (hbound : ∀ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 →
      weightedL2Norm π (P *ᵥ f) ≤ (1 - γ) * weightedL2Norm π f) :
    γ ≤ singularGap P π := by
  rw [singularGap_def]
  linarith [meanZeroL2OpNorm_le_of_mulVec_le (sub_nonneg.mpr hγ) hbound]

/-- If $\pi$ is stationary for $P$, then $P$ preserves the $\pi$-mean-zero subspace. -/
theorem l2Inner_mulVec_one_eq_zero {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : IsStationaryMeasure P π) {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    l2Inner π (P *ᵥ f) (fun _ ↦ 1) = 0 := by
  rw [l2Inner_def] at hf ⊢
  calc ∑ x : S, π x * ((P *ᵥ f) x * 1)
      = ∑ x : S, ∑ y : S, π x * P x y * f y := by
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [Matrix.mulVec, dotProduct, mul_one, mul_sum]
        exact sum_congr rfl fun y _ ↦ by ring
    _ = ∑ y : S, (∑ x : S, π x * P x y) * f y := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ ↦ by rw [sum_mul]
    _ = ∑ y : S, π y * (f y * 1) := sum_congr rfl fun y _ ↦ by
        have hy := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
        simp only [Matrix.vecMul, dotProduct] at hy
        rw [hy, mul_one]
    _ = 0 := hf

private lemma weightedL2Norm_mulVec_le_self {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (f : S → ℝ) : weightedL2Norm π (P *ᵥ f) ≤ weightedL2Norm π f := by
  rw [← weightedLpNorm_two, ← weightedLpNorm_two]
  exact hP.weightedLpNorm_mulVec_le hstat hπ f (by norm_num)

private lemma bddAbove_meanZeroL2OpNorm_set {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) :
    BddAbove (insert (0 : ℝ) {r : ℝ | ∃ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 ∧
      0 < weightedL2Norm π f ∧ r = weightedL2Norm π (P *ᵥ f) / weightedL2Norm π f}) :=
  ⟨1, by
    rintro r (rfl | ⟨f, _, hpos, rfl⟩)
    · exact zero_le_one
    · exact (div_le_one hpos).mpr (weightedL2Norm_mulVec_le_self hP hstat hπ f)⟩

/-- A row-stochastic matrix with stationary weight $\pi \ge 0$ has mean-zero $\ell^2(\pi)$
operator norm at most $1$. -/
theorem meanZeroL2OpNorm_le_one {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) :
    meanZeroL2OpNorm P π ≤ 1 :=
  meanZeroL2OpNorm_le_of_mulVec_le zero_le_one fun f _ ↦ by
    rw [one_mul]; exact weightedL2Norm_mulVec_le_self hP hstat hπ f

/-- A row-stochastic matrix with stationary weight $\pi \ge 0$ has nonnegative singular gap. -/
theorem singularGap_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) :
    0 ≤ singularGap P π := by
  rw [singularGap_def]
  linarith [meanZeroL2OpNorm_le_one hP hstat hπ]

/-- The singular gap of a row-stochastic matrix with stationary weight $\pi \ge 0$ lies in
$[0, 1]$. -/
theorem singularGap_mem_Icc {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) :
    singularGap P π ∈ Set.Icc 0 1 :=
  ⟨singularGap_nonneg hP hstat hπ, singularGap_le_one P π⟩

/-- Mean-zero $\ell^2(\pi)$ norm contraction by `meanZeroL2OpNorm`. -/
theorem weightedL2Norm_mulVec_le_meanZeroL2OpNorm {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    weightedL2Norm π (P *ᵥ f) ≤ meanZeroL2OpNorm P π * weightedL2Norm π f := by
  rcases eq_or_lt_of_le (weightedL2Norm_nonneg π f) with hf0 | hfpos
  · have hle : weightedL2Norm π (P *ᵥ f) ≤ 0 :=
      (weightedL2Norm_mulVec_le_self hP hstat hπ f).trans_eq hf0.symm
    rw [← hf0, mul_zero]
    exact hle
  · rw [← div_le_iff₀ hfpos, meanZeroL2OpNorm_def]
    exact le_csSup (bddAbove_meanZeroL2OpNorm_set hP hstat hπ)
      (Set.mem_insert_of_mem 0 ⟨f, hf, hfpos, rfl⟩)

/-- One-step mean-zero $\ell^2(\pi)$ contraction in terms of `singularGap`:
$\|P f\|_{2,\pi} \le (1 - \gamma(P, \pi))\,\|f\|_{2,\pi}$. -/
theorem weightedL2Norm_mulVec_le_one_sub_singularGap {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    weightedL2Norm π (P *ᵥ f) ≤ (1 - singularGap P π) * weightedL2Norm π f := by
  rw [singularGap_def, sub_sub_cancel]
  exact weightedL2Norm_mulVec_le_meanZeroL2OpNorm hP hstat hπ hf

/-- Multi-step mean-zero $\ell^2(\pi)$ contraction for any lower bound $\gamma \le \gamma(P, \pi)$:
$\|P^t f\|_{2,\pi} \le (1 - \gamma)^t \|f\|_{2,\pi}$. -/
theorem weightedL2Norm_pow_mulVec_le [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {γ : ℝ} (hγ : γ ≤ singularGap P π) {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0)
    (t : ℕ) :
    weightedL2Norm π (P ^ t *ᵥ f) ≤ (1 - γ) ^ t * weightedL2Norm π f := by
  have hgap_nn : 0 ≤ 1 - singularGap P π := by linarith [singularGap_le_one P π]
  have h1γ : 0 ≤ 1 - γ := by linarith
  have hpow_mean (k : ℕ) : l2Inner π (P ^ k *ᵥ f) (fun _ ↦ 1) = 0 :=
    l2Inner_mulVec_one_eq_zero (hstat.pow k) hf
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc weightedL2Norm π (P *ᵥ (P ^ t *ᵥ f))
        ≤ (1 - singularGap P π) * weightedL2Norm π (P ^ t *ᵥ f) :=
          weightedL2Norm_mulVec_le_one_sub_singularGap hP hstat hπ (hpow_mean t)
      _ ≤ (1 - γ) * weightedL2Norm π (P ^ t *ᵥ f) :=
          mul_le_mul_of_nonneg_right (by linarith) (weightedL2Norm_nonneg π _)
      _ ≤ (1 - γ) * ((1 - γ) ^ t * weightedL2Norm π f) :=
          mul_le_mul_of_nonneg_left ih h1γ
      _ = (1 - γ) ^ (t + 1) * weightedL2Norm π f := by rw [pow_succ']; ring

end SingularGapDef

/-! ### 2. Adjoint invariance of the singular gap -/

section AdjointInvariance

variable {S : Type*} [Fintype S]

private lemma meanZeroL2OpNorm_weightedAdjoint_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x) :
    meanZeroL2OpNorm (weightedAdjoint π P) π ≤ meanZeroL2OpNorm P π := by
  refine meanZeroL2OpNorm_le_of_mulVec_le (meanZeroL2OpNorm_nonneg P π) fun f hf ↦ ?_
  set g := weightedAdjoint π P *ᵥ f
  have hstat_adj := isStationaryMeasure_weightedAdjoint hP (fun x ↦ (hπ x).ne')
  have hg : l2Inner π g (fun _ ↦ 1) = 0 := l2Inner_mulVec_one_eq_zero hstat_adj hf
  have hsq : weightedL2Norm π g ^ 2 ≤
      meanZeroL2OpNorm P π * weightedL2Norm π g * weightedL2Norm π f := by
    calc weightedL2Norm π g ^ 2
        = l2Inner π g g := weightedL2Norm_sq_eq_l2Inner (fun x ↦ (hπ x).le) g
      _ = l2Inner π (P *ᵥ g) f :=
          (l2Inner_mulVec_eq_weightedAdjoint (fun x ↦ (hπ x).ne') P g f).symm
      _ = weightedL2Inner π (P *ᵥ g) f := l2Inner_eq_weightedL2Inner π (P *ᵥ g) f
      _ ≤ |weightedL2Inner π (P *ᵥ g) f| := le_abs_self _
      _ ≤ weightedL2Norm π (P *ᵥ g) * weightedL2Norm π f :=
          abs_weightedL2Inner_le (fun x ↦ (hπ x).le) (P *ᵥ g) f
      _ ≤ (meanZeroL2OpNorm P π * weightedL2Norm π g) * weightedL2Norm π f :=
          mul_le_mul_of_nonneg_right
            (weightedL2Norm_mulVec_le_meanZeroL2OpNorm hP hstat (fun x ↦ (hπ x).le) hg)
            (weightedL2Norm_nonneg π f)
  rcases eq_or_lt_of_le (weightedL2Norm_nonneg π g) with hg0 | hgpos
  · rw [← hg0]
    exact mul_nonneg (meanZeroL2OpNorm_nonneg P π) (weightedL2Norm_nonneg π f)
  · refine le_of_mul_le_mul_right ?_ hgpos
    nlinarith

/-- Adjoint invariance of `meanZeroL2OpNorm`: when $\pi > 0$ is stationary for a row-stochastic
matrix $P$, the $\ell^2(\pi)$-adjoint `weightedAdjoint π P` has the same mean-zero $\ell^2(\pi)$
operator norm as $P$. -/
theorem meanZeroL2OpNorm_weightedAdjoint {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x) :
    meanZeroL2OpNorm (weightedAdjoint π P) π = meanZeroL2OpNorm P π := by
  refine le_antisymm (meanZeroL2OpNorm_weightedAdjoint_le hP hstat hπ) ?_
  have hP_adj := isStochasticMatrix_weightedAdjoint hP hstat hπ
  have hstat_adj := isStationaryMeasure_weightedAdjoint hP (fun x ↦ (hπ x).ne')
  have hle := meanZeroL2OpNorm_weightedAdjoint_le hP_adj hstat_adj hπ
  rwa [weightedAdjoint_involutive (fun x ↦ (hπ x).ne') P] at hle

/-- Adjoint invariance of `singularGap`: when $\pi > 0$ is stationary for a row-stochastic matrix
$P$, `weightedAdjoint π P` has the same singular gap as $P$. -/
theorem singularGap_weightedAdjoint {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x) :
    singularGap (weightedAdjoint π P) π = singularGap P π := by
  rw [singularGap_def, singularGap_def, meanZeroL2OpNorm_weightedAdjoint hP hstat hπ]

end AdjointInvariance

/-! ### 3. Self-adjoint positive-semidefinite bound (Reid's inequality) -/

section ReidInequality

variable {S : Type*} [Fintype S]

private lemma l2Inner_mulVec_sq_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hsymm : ∀ u v, l2Inner π (P *ᵥ u) v = l2Inner π u (P *ᵥ v))
    (hpsd : ∀ u, 0 ≤ l2Inner π u (P *ᵥ u)) (u v : S → ℝ) :
    l2Inner π u (P *ᵥ v) ^ 2 ≤ l2Inner π u (P *ᵥ u) * l2Inner π v (P *ᵥ v) := by
  set a := l2Inner π v (P *ᵥ v)
  set b := l2Inner π u (P *ᵥ v)
  set d := l2Inner π u (P *ᵥ u)
  have hvu : l2Inner π v (P *ᵥ u) = b := by
    rw [l2Inner_comm, hsymm u v]
  have hpoly (t : ℝ) : 0 ≤ d + 2 * t * b + t ^ 2 * a := by
    have hnonneg := hpsd (u + t • v)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, l2Inner_add_left, l2Inner_add_right,
      l2Inner_add_right, l2Inner_smul_left, l2Inner_smul_right, l2Inner_smul_left,
      l2Inner_smul_right, hvu] at hnonneg
    linarith [hnonneg]
  rcases eq_or_lt_of_le (show 0 ≤ a from hpsd v) with ha0 | hapos
  · rw [← ha0, mul_zero]
    by_contra hb
    have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
    have ht := hpoly (-(d + 1) / (2 * b))
    rw [← ha0, mul_zero, add_zero] at ht
    have hcalc : d + 2 * (-(d + 1) / (2 * b)) * b = -1 := by
      field_simp [hb0]
      ring
    linarith
  · have ht := hpoly (-b / a)
    have hmul : 0 ≤ a * (d + 2 * (-b / a) * b + (-b / a) ^ 2 * a) := mul_nonneg hapos.le ht
    have hcalc : a * (d + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = d * a - b ^ 2 := by
      have ha_ne : a ≠ 0 := hapos.ne'
      field_simp [ha_ne]
      ring
    linarith

/-- Reid's inequality on the $\pi$-mean-zero subspace: if $P$ is self-adjoint and positive
semidefinite in $\ell^2(\pi)$ ($\pi \ge 0$), preserves `l2Inner π · 1 = 0` at $f$, and satisfies
the quadratic bound $\langle g, P g \rangle_\pi \le c \langle g, g \rangle_\pi$ on all mean-zero
$g$ with $c \ge 0$, then $\|P f\|_{2,\pi} \le c \|f\|_{2,\pi}$. -/
theorem weightedL2Norm_mulVec_le_of_selfAdjoint_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hsymm : ∀ u v, l2Inner π (P *ᵥ u) v = l2Inner π u (P *ᵥ v))
    (hpsd : ∀ u, 0 ≤ l2Inner π u (P *ᵥ u)) {c : ℝ} (hc : 0 ≤ c)
    {f : S → ℝ} (hmean : l2Inner π f (fun _ ↦ 1) = 0 → l2Inner π (P *ᵥ f) (fun _ ↦ 1) = 0)
    (hquad : ∀ g : S → ℝ, l2Inner π g (fun _ ↦ 1) = 0 →
      l2Inner π g (P *ᵥ g) ≤ c * l2Inner π g g)
    (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    weightedL2Norm π (P *ᵥ f) ≤ c * weightedL2Norm π f := by
  rcases eq_or_lt_of_le (weightedL2Norm_nonneg π (P *ᵥ f)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hc (weightedL2Norm_nonneg π f)
  · have hcs := l2Inner_mulVec_sq_le hsymm hpsd f (P *ᵥ f)
    have hnorm4 : l2Inner π f (P *ᵥ (P *ᵥ f)) = weightedL2Norm π (P *ᵥ f) ^ 2 := by
      rw [← hsymm f (P *ᵥ f), weightedL2Norm_sq_eq_l2Inner hπ]
    have hf_le := hquad f hf
    have hPf_le := hquad (P *ᵥ f) (hmean hf)
    rw [← weightedL2Norm_sq_eq_l2Inner hπ f] at hf_le
    rw [← weightedL2Norm_sq_eq_l2Inner hπ (P *ᵥ f)] at hPf_le
    rw [hnorm4] at hcs
    have h1 : (weightedL2Norm π (P *ᵥ f) ^ 2) ^ 2 ≤
        (c * weightedL2Norm π f ^ 2) * (c * weightedL2Norm π (P *ᵥ f) ^ 2) :=
      hcs.trans (mul_le_mul hf_le hPf_le (hpsd (P *ᵥ f)) (mul_nonneg hc (sq_nonneg _)))
    have hsq_pos : 0 < weightedL2Norm π (P *ᵥ f) ^ 2 := sq_pos_of_pos hpos
    have hsq_le : weightedL2Norm π (P *ᵥ f) ^ 2 ≤ (c * weightedL2Norm π f) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ hsq_pos
      nlinarith
    exact (sq_le_sq₀ (weightedL2Norm_nonneg π (P *ᵥ f))
      (mul_nonneg hc (weightedL2Norm_nonneg π f))).mp hsq_le

/-- Reid's singular-gap lower bound: a self-adjoint positive-semidefinite operator on $\ell^2(\pi)$
($\pi \ge 0$) preserving the mean-zero subspace with Rayleigh quotient at most $c \ge 0$ on
mean-zero functions has singular gap at least $1 - c$. -/
theorem le_singularGap_of_selfAdjoint_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (hsymm : ∀ u v, l2Inner π (P *ᵥ u) v = l2Inner π u (P *ᵥ v))
    (hpsd : ∀ u, 0 ≤ l2Inner π u (P *ᵥ u)) {c : ℝ} (hc : 0 ≤ c)
    (hmean : ∀ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 → l2Inner π (P *ᵥ f) (fun _ ↦ 1) = 0)
    (hquad : ∀ g : S → ℝ, l2Inner π g (fun _ ↦ 1) = 0 →
      l2Inner π g (P *ᵥ g) ≤ c * l2Inner π g g) :
    1 - c ≤ singularGap P π := by
  rw [singularGap_def]
  have hle : meanZeroL2OpNorm P π ≤ c := meanZeroL2OpNorm_le_of_mulVec_le hc fun f hf ↦
    weightedL2Norm_mulVec_le_of_selfAdjoint_nonneg hπ hsymm hpsd hc (hmean f) hquad hf
  linarith

end ReidInequality

/-! ### 4. Non-reversible $L^2(\pi)$-to-TV mixing inequality -/

section MixingInequality

variable {S : Type*} [Fintype S]

private lemma pos_of_pos_of_isStationaryMeasure {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    {x y : S} (hx : 0 < π x) (hxy : 0 < P x y) : 0 < π y := by
  have hy := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
  simp only [Matrix.vecMul, dotProduct] at hy
  exact lt_of_lt_of_le (mul_pos hx hxy)
    ((single_le_sum (fun z _ ↦ mul_nonneg (hπ z) (hP.nonneg z y)) (mem_univ x)).trans_eq hy)

private lemma sum_subtype_pos (p : S → Prop) [DecidablePred p] (g : S → ℝ)
    (hg : ∀ x, ¬ p x → g x = 0) :
    ∑ x : {x : S // p x}, g x.val = ∑ x : S, g x := by
  have hsub : ∑ x : {x : S // p x}, g x.val = ∑ x ∈ univ.filter p, g x := by
    symm; exact Finset.sum_subtype (univ.filter p) (p := p) (fun x ↦ by simp) g
  rw [hsub, sum_filter]
  exact sum_congr rfl fun x _ ↦ by by_cases hx : p x <;> simp [hx, hg x]

private lemma weightedLpNorm_top_subtype_pos {π : S → ℝ} (f : S → ℝ) :
    weightedLpNorm π f ⊤ =
      weightedLpNorm (fun x : {x : S // 0 < π x} ↦ π x.val)
        (fun x : {x : S // 0 < π x} ↦ f x.val) ⊤ := by
  simp only [weightedLpNorm_top]
  congr 1; ext r
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Subtype.exists]
  exact or_congr_right ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, hx, h⟩, fun ⟨x, hx, _, h⟩ ↦ ⟨x, hx, h⟩⟩

private lemma sum_abs_sub_vecMul_pow_le_of_singularGap_pos [DecidableEq S]
    {P : Matrix S S ℝ} {π μ : S → ℝ} {γ : ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    (hstat : IsStationaryMeasure P π) (hμ : IsProbDist μ)
    (hγ : γ ≤ singularGap P π) (t : ℕ) :
    ∑ x : S, |π x - (μ ᵥ* P ^ t) x| ≤
      (1 - γ) ^ t * Real.sqrt (2 * weightedLpNorm π (fun x ↦ μ x / π x) ⊤) := by
  have habs : ∀ x, π x = 0 → μ x = 0 := fun x hx ↦ absurd hx (hπ_pos x).ne'
  have habs_t : ∀ x, π x = 0 → (μ ᵥ* P ^ t) x = 0 := fun x hx ↦ absurd hx (hπ_pos x).ne'
  have hP_adj := isStochasticMatrix_weightedAdjoint hP hstat hπ_pos
  have hstat_adj := isStationaryMeasure_weightedAdjoint hP (fun x ↦ (hπ_pos x).ne')
  have hγ_adj : γ ≤ singularGap (weightedAdjoint π P) π := by
    rwa [singularGap_weightedAdjoint hP hstat hπ_pos]
  let f₀ : S → ℝ := fun x ↦ μ x / π x - 1
  have hf₀_mean : l2Inner π f₀ (fun _ ↦ 1) = 0 := l2Inner_div_sub_one_eq_zero hπ hμ habs
  have hpow_one : (weightedAdjoint π P) ^ t *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext x
    simp [Matrix.mulVec, dotProduct, (hP_adj.pow t).row_sum x]
  have hpow_f₀ : (weightedAdjoint π P) ^ t *ᵥ f₀ = fun x ↦ (μ ᵥ* P ^ t) x / π x - 1 := by
    rw [show f₀ = (fun x ↦ μ x / π x) - fun _ ↦ 1 from rfl, Matrix.mulVec_sub,
      weightedAdjoint_pow_mulVec_div (fun x ↦ (hπ_pos x).ne') P μ t, hpow_one]
    rfl
  have hl1_le_2 : ∑ x : S, |π x - μ x| ≤ 2 := by
    have hsum : ∑ x : S, |π x - μ x| ≤ ∑ x : S, (π x + μ x) := sum_le_sum fun x _ ↦
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hπ.nonneg x), abs_of_nonneg (hμ.nonneg x)])
    rw [sum_add_distrib, hπ.sum_eq_one, hμ.sum_eq_one] at hsum
    linarith
  have hM_ge_one : 1 ≤ weightedLpNorm π (fun x ↦ μ x / π x) ⊤ :=
    one_le_weightedLpNorm_div hπ hμ habs le_top
  have hM_nn : 0 ≤ weightedLpNorm π (fun x ↦ μ x / π x) ⊤ :=
    weightedLpNorm_nonneg hπ.nonneg _ ⊤
  have hpt_le (x : S) : |f₀ x| ≤ weightedLpNorm π (fun y ↦ μ y / π y) ⊤ := by
    dsimp only [f₀]
    have hnn : 0 ≤ μ x / π x := div_nonneg (hμ.nonneg x) (hπ_pos x).le
    rcases le_or_gt 1 (μ x / π x) with hge | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      calc μ x / π x - 1 ≤ μ x / π x := by linarith
        _ = |μ x / π x| := (abs_of_nonneg hnn).symm
        _ ≤ weightedLpNorm π (fun y ↦ μ y / π y) ⊤ :=
            abs_apply_le_weightedLpNorm_top (hπ_pos x) (fun y ↦ μ y / π y)
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      linarith
  have hf₀_norm_le :
      weightedL2Norm π f₀ ≤ Real.sqrt (2 * weightedLpNorm π (fun x ↦ μ x / π x) ⊤) := by
    rw [← Real.sqrt_sq (weightedL2Norm_nonneg π f₀)]
    refine Real.sqrt_le_sqrt ?_
    rw [weightedL2Norm_sq hπ.nonneg]
    calc ∑ x : S, π x * (f₀ x) ^ 2
        = ∑ x : S, (π x * |f₀ x|) * |f₀ x| := sum_congr rfl fun x _ ↦ by
          rw [← sq_abs (f₀ x)]; ring
      _ ≤ ∑ x : S, (π x * |f₀ x|) * weightedLpNorm π (fun y ↦ μ y / π y) ⊤ :=
          sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hpt_le x)
            (mul_nonneg (hπ.nonneg x) (abs_nonneg _))
      _ = (∑ x : S, π x * |f₀ x|) * weightedLpNorm π (fun y ↦ μ y / π y) ⊤ :=
          (sum_mul ..).symm
      _ = (∑ x : S, |π x - μ x|) * weightedLpNorm π (fun y ↦ μ y / π y) ⊤ := by
          rw [← weightedLpNorm_one, weightedLpNorm_one_sub_div_one hπ.nonneg habs]
      _ ≤ 2 * weightedLpNorm π (fun y ↦ μ y / π y) ⊤ :=
          mul_le_mul_of_nonneg_right hl1_le_2 hM_nn
  have h1γ : 0 ≤ 1 - γ := by linarith [singularGap_le_one P π]
  calc ∑ x : S, |π x - (μ ᵥ* P ^ t) x|
      = weightedLpNorm π (fun x ↦ (μ ᵥ* P ^ t) x / π x - 1) 1 :=
        (weightedLpNorm_one_sub_div_one hπ.nonneg habs_t).symm
    _ ≤ weightedLpNorm π (fun x ↦ (μ ᵥ* P ^ t) x / π x - 1) 2 :=
        weightedLpNorm_mono_exponent hπ _ le_rfl (by norm_num)
    _ = weightedL2Norm π ((weightedAdjoint π P) ^ t *ᵥ f₀) := by
        rw [weightedLpNorm_two, hpow_f₀]
    _ ≤ (1 - γ) ^ t * weightedL2Norm π f₀ :=
        weightedL2Norm_pow_mulVec_le hP_adj hstat_adj (fun x ↦ (hπ_pos x).le) hγ_adj hf₀_mean t
    _ ≤ (1 - γ) ^ t * Real.sqrt (2 * weightedLpNorm π (fun x ↦ μ x / π x) ⊤) :=
        mul_le_mul_of_nonneg_left hf₀_norm_le (pow_nonneg h1γ t)

/-- Non-reversible $L^2(\pi)$-to-TV $\ell_1$ mixing inequality: if $\pi$ is a stationary
probability distribution for a row-stochastic matrix $P$ with $\gamma \le \gamma(P, \pi)$ and
$\mu \ll \pi$ is a probability distribution, then
$\sum_x |\pi(x) - (\mu P^t)(x)| \le (1 - \gamma)^t \sqrt{2 \|\mu / \pi\|_{L^\infty(\pi)}}$. -/
theorem sum_abs_sub_vecMul_pow_le_of_singularGap [DecidableEq S]
    {P : Matrix S S ℝ} {π μ : S → ℝ} {γ : ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    (hμ : IsProbDist μ) (habs : ∀ x, π x = 0 → μ x = 0)
    (hγ : γ ≤ singularGap P π) (t : ℕ) :
    ∑ x : S, |π x - (μ ᵥ* P ^ t) x| ≤
      (1 - γ) ^ t * Real.sqrt (2 * weightedLpNorm π (fun x ↦ μ x / π x) ⊤) := by
  classical
  let Spos := {x : S // 0 < π x}
  let π_sub : Spos → ℝ := fun x ↦ π x.val
  let P_sub : Matrix Spos Spos ℝ := fun x y ↦ P x.val y.val
  let μ_sub : Spos → ℝ := fun x ↦ μ x.val
  have hπ_sub_pos : ∀ x : Spos, 0 < π_sub x := fun x ↦ x.property
  have hclosed (m : ℕ) {x y : S} (hx : 0 < π x) (hy : π y = 0) : (P ^ m) x y = 0 := by
    by_contra hne
    have hpos : 0 < (P ^ m) x y := lt_of_le_of_ne ((hP.pow m).nonneg x y) (Ne.symm hne)
    linarith [pos_of_pos_of_isStationaryMeasure (hP.pow m) (hstat.pow m) hπ.nonneg hx hpos]
  have hP_sub : IsStochasticMatrix P_sub := by
    refine ⟨fun x y ↦ hP.nonneg x.val y.val, fun x ↦ ?_⟩
    exact (sum_subtype_pos (fun z ↦ 0 < π z) (fun y ↦ P x.val y) fun y hy ↦ by
      simpa using hclosed 1 x.property (le_antisymm (not_lt.mp hy) (hπ.nonneg y))).trans
          (hP.row_sum x.val)
  have hπ_sub : IsProbDist π_sub := by
    refine ⟨fun x ↦ x.property.le, ?_⟩
    exact (sum_subtype_pos (fun z ↦ 0 < π z) π fun x hx ↦
      le_antisymm (not_lt.mp hx) (hπ.nonneg x)).trans hπ.sum_eq_one
  have hstat_sub : IsStationaryMeasure P_sub π_sub := by
    rw [isStationaryMeasure_iff]; ext y; simp only [Matrix.vecMul, dotProduct]
    refine (sum_subtype_pos (fun z ↦ 0 < π z) (fun x ↦ π x * P x y.val) fun x hx ↦ by
      simp [le_antisymm (not_lt.mp hx) (hπ.nonneg x)]).trans ?_
    have hy := congrFun ((isStationaryMeasure_iff P π).mp hstat) y.val
    simpa [Matrix.vecMul, dotProduct] using hy
  have hμ_sub : IsProbDist μ_sub := by
    refine ⟨fun x ↦ hμ.nonneg x.val, ?_⟩
    exact (sum_subtype_pos (fun z ↦ 0 < π z) μ fun x hx ↦
      habs x (le_antisymm (not_lt.mp hx) (hπ.nonneg x))).trans hμ.sum_eq_one
  have hpow_sub (m : ℕ) (x y : Spos) : (P_sub ^ m) x y = (P ^ m) x.val y.val := by
    induction m generalizing x y with
    | zero =>
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Subtype.ext_iff.not.mp hxy]
    | succ m ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      simp_rw [show ∀ z : Spos, (P_sub ^ m) x z * P_sub z y =
          (P ^ m) x.val z.val * P z.val y.val from
        fun z ↦ by rw [ih x z]]
      exact sum_subtype_pos (fun w ↦ 0 < π w) (fun z ↦ (P ^ m) x.val z * P z y.val) fun z hz ↦ by
        simp [hclosed m x.property (le_antisymm (not_lt.mp hz) (hπ.nonneg z))]
  have hvec_sub (y : Spos) : (μ_sub ᵥ* P_sub ^ t) y = (μ ᵥ* P ^ t) y.val := by
    simp only [Matrix.vecMul, dotProduct]
    simp_rw [show ∀ x : Spos, μ_sub x * (P_sub ^ t) x y = μ x.val * (P ^ t) x.val y.val from
      fun x ↦ by rw [hpow_sub t x y]]
    exact sum_subtype_pos (fun z ↦ 0 < π z) (fun x ↦ μ x * (P ^ t) x y.val) fun x hx ↦ by
      simp [habs x (le_antisymm (not_lt.mp hx) (hπ.nonneg x))]
  have hvec_zero (y : S) (hy : π y = 0) : (μ ᵥ* P ^ t) y = 0 := by
    simp only [Matrix.vecMul, dotProduct]
    refine sum_eq_zero fun x _ ↦ ?_
    rcases eq_or_lt_of_le (hπ.nonneg x) with hx0 | hxpos
    · simp [habs x hx0.symm]
    · simp [hclosed t hxpos hy]
  have hop_sub : meanZeroL2OpNorm P_sub π_sub ≤ meanZeroL2OpNorm P π := by
    rw [meanZeroL2OpNorm_def]
    refine Real.sSup_le ?_ (meanZeroL2OpNorm_nonneg P π)
    rintro r (rfl | ⟨g, hg_mean, hg_pos, rfl⟩)
    · exact meanZeroL2OpNorm_nonneg P π
    · let f : S → ℝ := fun x ↦ if hx : 0 < π x then g ⟨x, hx⟩ else 0
      have hf_sub (x : Spos) : f x.val = g x := by simp [f, x.property]
      have hf_mean : l2Inner π f (fun _ ↦ 1) = 0 := by
        rw [l2Inner_def, ← sum_subtype_pos (fun z ↦ 0 < π z) (fun x ↦ π x * (f x * 1))
          fun x hx ↦ by simp [le_antisymm (not_lt.mp hx) (hπ.nonneg x)]]
        simp_rw [hf_sub]
        simpa [l2Inner_def] using hg_mean
      have hf_norm : weightedL2Norm π f = weightedL2Norm π_sub g := by
        rw [weightedL2Norm_def, weightedL2Norm_def]
        congr 1
        rw [← sum_subtype_pos (fun z ↦ 0 < π z) (fun x ↦ π x * (f x) ^ 2) fun x hx ↦ by
          simp [le_antisymm (not_lt.mp hx) (hπ.nonneg x)]]
        exact sum_congr rfl fun x _ ↦ by rw [hf_sub]
      have hPf_sub (x : Spos) : (P *ᵥ f) x.val = (P_sub *ᵥ g) x := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← sum_subtype_pos (fun z ↦ 0 < π z) (fun y ↦ P x.val y * f y) fun y hy ↦ by
          simp [f, hy]]
        exact sum_congr rfl fun y _ ↦ by rw [hf_sub]
      have hPf_norm : weightedL2Norm π (P *ᵥ f) = weightedL2Norm π_sub (P_sub *ᵥ g) := by
        rw [weightedL2Norm_def, weightedL2Norm_def]
        congr 1
        rw [← sum_subtype_pos (fun z ↦ 0 < π z) (fun x ↦ π x * ((P *ᵥ f) x) ^ 2) fun x hx ↦ by
          simp [le_antisymm (not_lt.mp hx) (hπ.nonneg x)]]
        exact sum_congr rfl fun x _ ↦ by rw [hPf_sub]
      rw [← hf_norm, ← hPf_norm, meanZeroL2OpNorm_def]
      exact le_csSup (bddAbove_meanZeroL2OpNorm_set hP hstat hπ.nonneg)
        (Set.mem_insert_of_mem 0 ⟨f, hf_mean, hf_norm ▸ hg_pos, rfl⟩)
  have hγ_sub : γ ≤ singularGap P_sub π_sub := by
    have : singularGap P π ≤ singularGap P_sub π_sub := by
      rw [singularGap_def, singularGap_def]; linarith
    exact hγ.trans this
  have hpos_res := sum_abs_sub_vecMul_pow_le_of_singularGap_pos
    hP_sub hπ_sub hπ_sub_pos hstat_sub hμ_sub hγ_sub t
  have hsum_eq : ∑ x : S, |π x - (μ ᵥ* P ^ t) x| =
      ∑ x : Spos, |π_sub x - (μ_sub ᵥ* P_sub ^ t) x| := by
    rw [← sum_subtype_pos (fun z ↦ 0 < π z) (fun x ↦ |π x - (μ ᵥ* P ^ t) x|) fun x hx ↦ by
      have hx0 : π x = 0 := le_antisymm (not_lt.mp hx) (hπ.nonneg x)
      simp [hx0, hvec_zero x hx0]]
    exact sum_congr rfl fun x _ ↦ by rw [hvec_sub]
  rw [hsum_eq, weightedLpNorm_top_subtype_pos (fun x ↦ μ x / π x)]
  exact hpos_res

/-- Non-reversible $L^2(\pi)$-to-TV mixing inequality:
$d_{\mathrm{TV}}(\mu P^t, \pi) \le \frac{1}{2}(1 - \gamma)^t
\sqrt{2 \|\mu / \pi\|_{L^\infty(\pi)}}$. -/
theorem tvDistVec_vecMul_pow_le_of_singularGap [DecidableEq S]
    {P : Matrix S S ℝ} {π μ : S → ℝ} {γ : ℝ}
    (hP : IsStochasticMatrix P) (hπ : IsProbDist π) (hstat : IsStationaryMeasure P π)
    (hμ : IsProbDist μ) (habs : ∀ x, π x = 0 → μ x = 0)
    (hγ : γ ≤ singularGap P π) (t : ℕ) :
    tvDistVec (μ ᵥ* P ^ t) π ≤
      (1 / 2) * (1 - γ) ^ t * Real.sqrt (2 * weightedLpNorm π (fun x ↦ μ x / π x) ⊤) := by
  rw [tvDistVec_comm, tvDistVec_apply, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (sum_abs_sub_vecMul_pow_le_of_singularGap hP hπ hstat hμ habs hγ t) (by norm_num)

end MixingInequality

/-! ### 5. Telescoping coupling / perturbation lemma -/

section TelescopingCoupling

variable {S : Type*} [Fintype S]

/-- Telescoping total-variation perturbation bound: for any row-stochastic matrix $P$ and any
vectors $\pi, \nu : S \to \mathbb{R}$,
$d_{\mathrm{TV}}(\pi, \nu) \le d_{\mathrm{TV}}(\pi, \nu P^t) + t\,d_{\mathrm{TV}}(\nu, \nu P)$. -/
theorem tvDistVec_le_pow_add_mul_step [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (π ν : S → ℝ) (t : ℕ) :
    tvDistVec π ν ≤ tvDistVec π (ν ᵥ* P ^ t) + (t : ℝ) * tvDistVec ν (ν ᵥ* P) := by
  have hstep (k : ℕ) : tvDistVec ν (ν ᵥ* P ^ k) ≤ (k : ℝ) * tvDistVec ν (ν ᵥ* P) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc tvDistVec ν (ν ᵥ* P ^ (k + 1))
          ≤ tvDistVec ν (ν ᵥ* P ^ k) + tvDistVec (ν ᵥ* P ^ k) (ν ᵥ* P ^ (k + 1)) :=
            tvDistVec_triangle _ _ _
        _ ≤ (k : ℝ) * tvDistVec ν (ν ᵥ* P) + tvDistVec (ν ᵥ* P ^ k) ((ν ᵥ* P) ᵥ* P ^ k) := by
            rw [pow_succ', Matrix.vecMul_vecMul]
            exact add_le_add ih le_rfl
        _ ≤ (k : ℝ) * tvDistVec ν (ν ᵥ* P) + tvDistVec ν (ν ᵥ* P) :=
            add_le_add le_rfl ((hP.pow k).tvDistVec_vecMul_le _ _)
        _ = ((k + 1 : ℕ) : ℝ) * tvDistVec ν (ν ᵥ* P) := by push_cast; ring
  calc tvDistVec π ν
      ≤ tvDistVec π (ν ᵥ* P ^ t) + tvDistVec (ν ᵥ* P ^ t) ν := tvDistVec_triangle _ _ _
    _ = tvDistVec π (ν ᵥ* P ^ t) + tvDistVec ν (ν ᵥ* P ^ t) := by rw [tvDistVec_comm (ν ᵥ* P ^ t) ν]
    _ ≤ tvDistVec π (ν ᵥ* P ^ t) + (t : ℝ) * tvDistVec ν (ν ᵥ* P) :=
        add_le_add le_rfl (hstep t)

/-- Telescoping $\ell_1$ perturbation bound: for any row-stochastic matrix $P$ and any vectors
$\pi, \nu : S \to \mathbb{R}$,
$\sum_x |\pi(x) - \nu(x)| \le \sum_x |\pi(x) - (\nu P^t)(x)| + t \sum_x |\nu(x) - (\nu P)(x)|$. -/
theorem sum_abs_sub_le_pow_add_mul_step [DecidableEq S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (π ν : S → ℝ) (t : ℕ) :
    ∑ x : S, |π x - ν x| ≤
      ∑ x : S, |π x - (ν ᵥ* P ^ t) x| + (t : ℝ) * ∑ x : S, |ν x - (ν ᵥ* P) x| := by
  have h := tvDistVec_le_pow_add_mul_step hP π ν t
  simp only [tvDistVec_apply] at h
  linarith

end TelescopingCoupling

/-! ### 6. Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma meanZeroL2OpNorm_eq_of_exact {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    {π : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 →
      weightedL2Norm π (P *ᵥ f) ≤ c * weightedL2Norm π f)
    {f₀ : S → ℝ} (hf₀_mean : l2Inner π f₀ (fun _ ↦ 1) = 0)
    (hf₀_pos : 0 < weightedL2Norm π f₀)
    (hf₀_eq : weightedL2Norm π (P *ᵥ f₀) = c * weightedL2Norm π f₀) :
    meanZeroL2OpNorm P π = c := by
  have hbdd : BddAbove (insert (0 : ℝ) {r : ℝ | ∃ f : S → ℝ, l2Inner π f (fun _ ↦ 1) = 0 ∧
      0 < weightedL2Norm π f ∧ r = weightedL2Norm π (P *ᵥ f) / weightedL2Norm π f}) :=
    ⟨c, by
      rintro r (rfl | ⟨f, hf, hpos, rfl⟩)
      · exact hc
      · exact (div_le_iff₀ hpos).mpr (hbound f hf)⟩
  refine le_antisymm (meanZeroL2OpNorm_le_of_mulVec_le hc hbound) ?_
  rw [meanZeroL2OpNorm_def, show c = weightedL2Norm π (P *ᵥ f₀) / weightedL2Norm π f₀ by
    rw [hf₀_eq, mul_div_cancel_right₀ _ hf₀_pos.ne']]
  exact le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨f₀, hf₀_mean, hf₀_pos, rfl⟩)

/-- Exact singular gap of `Matrix.flipChainFinTwo` with respect to the uniform distribution:
$\gamma(P_{\mathrm{flip}}, \mathrm{unif}_2) = 1 / 2$. -/
theorem singularGap_flipChainFinTwo :
    singularGap Matrix.flipChainFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 / 2 := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let f₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hmul (f : Fin 2 → ℝ) (hf : l2Inner π f (fun _ ↦ 1) = 0) :
      Matrix.flipChainFinTwo *ᵥ f = (1 / 2 : ℝ) • f := by
    have hsum : f 0 + f 1 = 0 := by
      simp only [l2Inner_def, Fin.sum_univ_two, π] at hf
      linarith
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.flipChainFinTwo_apply] <;>
      linarith
  have hnorm (f : Fin 2 → ℝ) (hf : l2Inner π f (fun _ ↦ 1) = 0) :
      weightedL2Norm π (Matrix.flipChainFinTwo *ᵥ f) = (1 / 2 : ℝ) * weightedL2Norm π f := by
    rw [hmul f hf, weightedL2Norm_smul, abs_of_pos (by norm_num)]
  have hf₀_mean : l2Inner π f₀ (fun _ ↦ 1) = 0 := by
    norm_num [l2Inner_def, Fin.sum_univ_two, π, f₀]
  have hf₀_pos : 0 < weightedL2Norm π f₀ := by
    rw [weightedL2Norm_def, Real.sqrt_pos]
    norm_num [Fin.sum_univ_two, π, f₀]
  have hop : meanZeroL2OpNorm Matrix.flipChainFinTwo π = 1 / 2 :=
    meanZeroL2OpNorm_eq_of_exact (by norm_num) (fun f hf ↦ (hnorm f hf).le)
      hf₀_mean hf₀_pos (hnorm f₀ hf₀_mean)
  rw [singularGap_def, hop]
  norm_num

/-- Negative mixing witness: the periodic 2-cycle `swapMatrixFinTwo` has singular gap $0$ with
respect to `(1/2, 1/2)`. -/
theorem singularGap_swapMatrixFinTwo :
    singularGap swapMatrixFinTwo (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 0 := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let f₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hmul (f : Fin 2 → ℝ) (hf : l2Inner π f (fun _ ↦ 1) = 0) :
      swapMatrixFinTwo *ᵥ f = -f := by
    have hsum : f 0 + f 1 = 0 := by
      simp only [l2Inner_def, Fin.sum_univ_two, π] at hf
      linarith
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, swapMatrixFinTwo_apply] <;>
      linarith
  have hnorm (f : Fin 2 → ℝ) (hf : l2Inner π f (fun _ ↦ 1) = 0) :
      weightedL2Norm π (swapMatrixFinTwo *ᵥ f) = 1 * weightedL2Norm π f := by
    rw [hmul f hf, weightedL2Norm_neg, one_mul]
  have hf₀_mean : l2Inner π f₀ (fun _ ↦ 1) = 0 := by
    norm_num [l2Inner_def, Fin.sum_univ_two, π, f₀]
  have hf₀_pos : 0 < weightedL2Norm π f₀ := by
    rw [weightedL2Norm_def, Real.sqrt_pos]
    norm_num [Fin.sum_univ_two, π, f₀]
  have hop : meanZeroL2OpNorm swapMatrixFinTwo π = 1 :=
    meanZeroL2OpNorm_eq_of_exact zero_le_one (fun f hf ↦ (hnorm f hf).le)
      hf₀_mean hf₀_pos (hnorm f₀ hf₀_mean)
  rw [singularGap_def, hop, sub_self]

/-- Exact mean-zero $\ell^2(\pi)$ operator norm of the non-reversible `biasedCycleFinThree`
with respect to `(1/3, 1/3, 1/3)`: $\|P\|_{\ell^2_0 \to \ell^2} = 1 / \sqrt{3}$. -/
theorem meanZeroL2OpNorm_biasedCycleFinThree :
    meanZeroL2OpNorm biasedCycleFinThree (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) = 1 / Real.sqrt 3 := by
  let π : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let f₀ : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  have hπ_nn : ∀ x : Fin 3, 0 ≤ π x := fun _ ↦ by norm_num
  have hnorm (f : Fin 3 → ℝ) (hf : l2Inner π f (fun _ ↦ 1) = 0) :
      weightedL2Norm π (biasedCycleFinThree *ᵥ f) =
        (1 / Real.sqrt 3) * weightedL2Norm π f := by
    have hsum : f 0 + f 1 + f 2 = 0 := by
      simp only [l2Inner_def, Fin.sum_univ_three, π] at hf
      linarith
    have hsq : weightedL2Norm π (biasedCycleFinThree *ᵥ f) ^ 2 =
        ((1 / Real.sqrt 3) * weightedL2Norm π f) ^ 2 := by
      rw [weightedL2Norm_sq hπ_nn, mul_pow, weightedL2Norm_sq hπ_nn, div_pow, one_pow,
        Real.sq_sqrt (by norm_num)]
      have hmul0 : (biasedCycleFinThree *ᵥ f) 0 = (1 / 3 : ℝ) * f 0 + (2 / 3 : ℝ) * f 1 := by
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, biasedCycleFinThree_apply]
      have hmul1 : (biasedCycleFinThree *ᵥ f) 1 = (1 / 3 : ℝ) * f 1 + (2 / 3 : ℝ) * f 2 := by
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, biasedCycleFinThree_apply]
      have hmul2 : (biasedCycleFinThree *ᵥ f) 2 = (1 / 3 : ℝ) * f 2 + (2 / 3 : ℝ) * f 0 := by
        norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, biasedCycleFinThree_apply]; ring
      simp only [Fin.sum_univ_three, hmul0, hmul1, hmul2, π]
      linear_combination (2 / 27 : ℝ) * (f 0 + f 1 + f 2) * hsum
    rw [← Real.sqrt_sq (weightedL2Norm_nonneg π _), hsq,
      Real.sqrt_sq (mul_nonneg (by positivity) (weightedL2Norm_nonneg π _))]
  have hf₀_mean : l2Inner π f₀ (fun _ ↦ 1) = 0 := by
    norm_num [l2Inner_def, Fin.sum_univ_three, π, f₀]
  have hf₀_pos : 0 < weightedL2Norm π f₀ := by
    rw [weightedL2Norm_def, Real.sqrt_pos]
    norm_num [Fin.sum_univ_three, π, f₀]
  exact meanZeroL2OpNorm_eq_of_exact (by positivity) (fun f hf ↦ (hnorm f hf).le)
    hf₀_mean hf₀_pos (hnorm f₀ hf₀_mean)

/-- Exact singular gap of `biasedCycleFinThree` with respect to `(1/3, 1/3, 1/3)`:
$\gamma = 1 - 1 / \sqrt{3}$. -/
theorem singularGap_biasedCycleFinThree :
    singularGap biasedCycleFinThree (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) = 1 - 1 / Real.sqrt 3 := by
  rw [singularGap_def, meanZeroL2OpNorm_biasedCycleFinThree]

/-- Positive non-reversible witness: `biasedCycleFinThree` has strictly positive singular gap
with respect to `(1/3, 1/3, 1/3)`. -/
theorem singularGap_biasedCycleFinThree_pos :
    0 < singularGap biasedCycleFinThree (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
  rw [singularGap_biasedCycleFinThree]
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hdiv : 1 / Real.sqrt 3 < 1 := (div_lt_one (by positivity)).mpr hsqrt
  linarith

/-- Bundled `[Nontrivial (Fin 3)]` witness for a non-reversible row-stochastic Markov chain with
strictly positive singular gap. -/
theorem biasedCycleFinThree_singularGap_witness :
    Nontrivial (Fin 3) ∧
      IsStochasticMatrix biasedCycleFinThree ∧
      IsStationaryMeasure biasedCycleFinThree (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
      ¬ IsReversibleMeasure biasedCycleFinThree (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∧
      0 < singularGap biasedCycleFinThree (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) :=
  ⟨inferInstance, isStochasticMatrix_biasedCycleFinThree, isStationaryMeasure_biasedCycleFinThree,
    not_isReversibleMeasure_biasedCycleFinThree (fun _ ↦ (1 / 3 : ℝ)) (fun _ ↦ by norm_num),
    singularGap_biasedCycleFinThree_pos⟩

end Witnesses

end ProbabilityTheory
