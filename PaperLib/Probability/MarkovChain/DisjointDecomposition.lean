module

public import PaperLib.Probability.MarkovChain.GibbsAveraging
public import PaperLib.Probability.MarkovChain.RelaxationTime

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Disjoint Decomposition, Restriction Chains, and Variational Spectral Gaps

Finite-state stationary variance, matrix Dirichlet forms and energies, the variational
Rayleigh–Poincaré theory of the algebraic spectral gap $\gamma(P) = 1 - \lambda_2(P)$, the discrete
ceiling mixing-time bound, projection-chain linearity, block restriction chains, and the
Martin–Randall disjoint state-space decomposition theorem.

## Main declarations

* `ProbabilityTheory`: `l2Var`, `l2Var_eq_l2Inner_sub_mean`, `l2Var_nonneg`, `l2Var_const`,
  `l2Var_indicator`, `l2Var_indicator_finset`, `l2Var_eq_zero_iff_const`, `projChain_add`,
  `projChain_smul`, `projChain_one`, `projChain_gibbsKernel`, `projChain_half_add_gibbsKernel`,
  `l2Var_blockMass`, `dirichletEnergy_projChain`, `spectralGap_le_spectralGap_projChain`,
  `restrictDist`, `restrictChain`, `sum_blockMass_mul_dirichletEnergy_restrictChain`,
  `half_mul_spectralGap_projChain_mul_inf_restrictChain_le`, `hypercubeFinFour`,
  `spectralGap_hypercubeFinFour`, `bottleneckPathFinFour`, `exists_finFour_spectralGap_lt_mul`.
* `Matrix`: `dirichletForm`, `dirichletEnergy`, `dirichletForm_symm`,
  `dirichletForm_eq_half_sum_mul_sub`, `dirichletEnergy_eq_half_sum_sq_sub`,
  `dirichletEnergy_nonneg`, `dirichletEnergy_indicator`, `mul_l2Inner_le_l2Inner_mulVec_of_le_diag`,
  `l2Inner_mulVec_nonneg_of_half_le_diag`, `le_of_mem_spectrum_of_le_diag`,
  `min_spectralGap_le_absSpectralGap_of_le_diag`,
  `spectralGap`, `spectralGap_of_subsingleton`, `spectralGap_le_two`,
  `nonneg_of_mem_spectrum_of_l2Inner_nonneg`, `absSpectralGap_eq_spectralGap_of_l2Inner_nonneg`,
  `spectralGap_mul_l2Var_le_dirichletEnergy`, `le_spectralGap_iff_forall_mul_l2Var_le`,
  `spectralGap_eq_sInf_div`, `mul_spectralGap_le_of_dirichletEnergy_le`,
  `mul_spectralGap_le_of_offDiag_le`, `spectralGap_lazyChain`, `spectralGap_half_smul_add_one`,
  `mixingTime_le_ceil_relaxationTime_mul_log`, `spectralGap_two_state`.

## References

* Michael C. H. Choi, *From torpid to rapid mixing: group averaging for a weakly interacting
  Ising star*, arXiv:2609.15023 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix RealInnerProductSpace
open Finset Matrix

namespace ProbabilityTheory

/-! ### 1. Finite-state stationary variance -/

section L2Var
variable {S : Type*} [Fintype S]
/-- Stationary variance $\mathrm{Var}_\pi(f) = \langle f, f \rangle_\pi -
\langle f, \mathbf{1} \rangle_\pi^2$ of $f : S \to \mathbb{R}$. -/
def l2Var (π f : S → ℝ) : ℝ := l2Inner π f f - l2Inner π f (fun _ ↦ 1) ^ 2

lemma l2Var_def (π f : S → ℝ) : l2Var π f = l2Inner π f f - l2Inner π f (fun _ ↦ 1) ^ 2 := rfl

@[simp, grind =] lemma l2Var_zero (π : S → ℝ) : l2Var π 0 = 0 := by simp [l2Var_def, l2Inner_def]

/-- Centering identity $\mathrm{Var}_\pi(f) = \langle f - \mu, f - \mu \rangle_\pi$ with
$\mu = \langle f, \mathbf{1} \rangle_\pi$ for a probability distribution $\pi$. -/
theorem l2Var_eq_l2Inner_sub_mean {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    l2Var π f = l2Inner π (fun x ↦ f x - l2Inner π f (fun _ ↦ 1))
      (fun x ↦ f x - l2Inner π f (fun _ ↦ 1)) := by
  set μ : ℝ := l2Inner π f (fun _ ↦ 1)
  have hsum : ∑ x : S, π x * f x = μ := by simp [l2Inner_def, μ]
  have hexp : ∑ x : S, π x * ((f x - μ) * (f x - μ)) =
      ∑ x : S, π x * (f x * f x) - 2 * μ * ∑ x : S, π x * f x + μ ^ 2 * ∑ x : S, π x := by
    have hpt (x : S) : π x * ((f x - μ) * (f x - μ)) =
        π x * (f x * f x) - 2 * μ * (π x * f x) + μ ^ 2 * π x := by ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [l2Var_def]; change l2Inner π f f - μ ^ 2 = l2Inner π (fun x ↦ f x - μ) (fun x ↦ f x - μ)
  rw [l2Inner_def π (fun x ↦ f x - μ), hexp, ← l2Inner_def π f f, hsum, hπ.sum_eq_one]; ring

/-- Nonnegativity of `l2Var π f` when $\pi$ is a probability distribution. -/
theorem l2Var_nonneg {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) : 0 ≤ l2Var π f := by
  rw [l2Var_eq_l2Inner_sub_mean hπ]; exact l2Inner_self_nonneg hπ.nonneg _

/-- Every constant function has zero stationary variance under a probability distribution $\pi$. -/
theorem l2Var_const {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) : l2Var π (fun _ ↦ c) = 0 := by
  rw [l2Var_def, l2Inner_def, l2Inner_def]; simp_rw [mul_one, ← sum_mul, hπ.sum_eq_one]; ring

/-- Subtracting a constant leaves `l2Var π` unchanged when $\pi$ is a probability distribution. -/
theorem l2Var_sub_const {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) (c : ℝ) :
    l2Var π (fun x ↦ f x - c) = l2Var π f := by
  have hmean : l2Inner π (fun x ↦ f x - c) (fun _ ↦ 1) = l2Inner π f (fun _ ↦ 1) - c := by
    simp only [l2Inner_def, mul_one, mul_sub, sum_sub_distrib, ← sum_mul, hπ.sum_eq_one, one_mul]
  rw [l2Var_eq_l2Inner_sub_mean hπ (fun x ↦ f x - c), l2Var_eq_l2Inner_sub_mean hπ f, hmean]
  congr 1 <;> ext x <;> ring

/-- Quadratic homogeneity $\mathrm{Var}_\pi(c f) = c^2\,\mathrm{Var}_\pi(f)$. -/
theorem l2Var_smul (π : S → ℝ) (c : ℝ) (f : S → ℝ) : l2Var π (c • f) = c ^ 2 * l2Var π f := by
  rw [l2Var_def, l2Var_def, l2Inner_smul_left, l2Inner_comm π f (c • f), l2Inner_smul_left,
    l2Inner_comm π f f, l2Inner_smul_left]; ring

/-- On a subsingleton state space, `l2Var π f = 0` for every probability distribution $\pi$. -/
theorem l2Var_of_subsingleton [Subsingleton S] {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    l2Var π f = 0 := by
  obtain ⟨x₀⟩ := hπ.nonempty
  rw [show f = fun _ ↦ f x₀ from funext fun x ↦ congrArg f (Subsingleton.elim x x₀),
    l2Var_const hπ]

/-- Variance of a set indicator $\mathbf{1}_D$: equals $m(1 - m)$ where
$m = \sum_{x \in S} \mathbf{1}_D(x)\,\pi(x)$. -/
theorem l2Var_indicator (π : S → ℝ) (D : Set S) :
    l2Var π (Set.indicator D 1) =
      (∑ x : S, D.indicator π x) * (1 - ∑ x : S, D.indicator π x) := by
  classical
  have h1 : l2Inner π (Set.indicator D 1) (Set.indicator D 1) = ∑ x : S, D.indicator π x := by
    rw [l2Inner_def]; exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ D <;> simp [hx]
  have h2 : l2Inner π (Set.indicator D 1) (fun _ ↦ 1) = ∑ x : S, D.indicator π x := by
    rw [l2Inner_def]; exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ D <;> simp [hx]
  rw [l2Var_def, h1, h2]; ring

/-- Variance of a `Finset` indicator $\mathbf{1}_D$: equals $m(1 - m)$ with
$m = \sum_{x \in D} \pi(x)$. -/
theorem l2Var_indicator_finset (π : S → ℝ) (D : Finset S) :
    l2Var π (Set.indicator (D : Set S) 1) = (∑ x ∈ D, π x) * (1 - ∑ x ∈ D, π x) := by
  classical
  rw [l2Var_indicator, show (fun x : S ↦ (D : Set S).indicator π x) =
    fun x : S ↦ if x ∈ D then π x else 0 from funext fun x ↦ by by_cases hx : x ∈ D <;> simp [hx],
    sum_ite_mem, univ_inter]

/-- For a strictly positive probability distribution $\pi$, `l2Var π f = 0` iff $f$ is constant. -/
theorem l2Var_eq_zero_iff_const {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (f : S → ℝ) : l2Var π f = 0 ↔ ∃ c : ℝ, f = fun _ ↦ c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ l2Var_const hπ_prob c⟩
  set μ : ℝ := l2Inner π f (fun _ ↦ 1)
  rw [l2Var_eq_l2Inner_sub_mean hπ_prob, l2Inner_def] at h0
  have hall := (sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg (hπ x).le (mul_self_nonneg (f x - μ))).mp h0
  exact ⟨μ, funext fun x ↦ sub_eq_zero.mp ((mul_eq_zero.mp (hall x (mem_univ x))).elim
    (fun h ↦ absurd h (hπ x).ne') mul_self_eq_zero.mp)⟩

private lemma sum_mul_col_eq_l2Inner {P : Matrix S S ℝ} {π : S → ℝ}
    (hstat : IsStationaryMeasure P π) (f g : S → ℝ) :
    ∑ x : S, ∑ y : S, π x * P x y * (f y * g y) = l2Inner π f g := by
  rw [sum_comm, l2Inner_def]; refine sum_congr rfl fun y _ ↦ ?_
  have hy := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
  simp only [vecMul, dotProduct] at hy; rw [← sum_mul, hy]

private lemma sum_mul_row_eq_l2Inner {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (π f g : S → ℝ) : ∑ x : S, ∑ y : S, π x * P x y * (f x * g x) = l2Inner π f g := by
  rw [l2Inner_def]; exact sum_congr rfl fun x _ ↦ by
    rw [show ∑ y : S, π x * P x y * (f x * g x) = (∑ y : S, P x y) * (π x * (f x * g x)) by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring, hP.row_sum x, one_mul]

private lemma sum_mul_cross_eq_l2Inner_mulVec (P : Matrix S S ℝ) (π f g : S → ℝ) :
    ∑ x : S, ∑ y : S, π x * P x y * (f x * g y) = l2Inner π f (P *ᵥ g) := by
  simp only [l2Inner_def, mulVec, dotProduct]
  exact sum_congr rfl fun x _ ↦ by rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
end L2Var
end ProbabilityTheory

namespace Matrix
open ProbabilityTheory

/-! ### 2. Matrix Dirichlet form and Dirichlet energy -/

section DirichletForm
variable {S : Type*} [Fintype S]
/-- Bilinear discrete Dirichlet form $\mathcal{E}_{P,\pi}(f, g) = \langle f, (I - P) g \rangle_\pi$
for weights $\pi : S \to \mathbb{R}$ and matrix $P \in M_S(\mathbb{R})$. -/
def dirichletForm (π : S → ℝ) (P : Matrix S S ℝ) (f g : S → ℝ) : ℝ := l2Inner π f (g - P *ᵥ g)

lemma dirichletForm_def (π : S → ℝ) (P : Matrix S S ℝ) (f g : S → ℝ) :
    P.dirichletForm π f g = l2Inner π f (g - P *ᵥ g) := rfl

/-- Quadratic discrete Dirichlet energy $\mathcal{E}_{P,\pi}(f) = \mathcal{E}_{P,\pi}(f, f)$. -/
def dirichletEnergy (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) : ℝ := P.dirichletForm π f f

lemma dirichletEnergy_def (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) :
    P.dirichletEnergy π f = P.dirichletForm π f f := rfl

private lemma l2Inner_add_right (π f g₁ g₂ : S → ℝ) :
    l2Inner π f (g₁ + g₂) = l2Inner π f g₁ + l2Inner π f g₂ := by
  simp only [l2Inner_def, Pi.add_apply, mul_add, sum_add_distrib]

private lemma l2Inner_sub_right (π f g₁ g₂ : S → ℝ) :
    l2Inner π f (g₁ - g₂) = l2Inner π f g₁ - l2Inner π f g₂ := by
  simp only [l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib]

@[simp, grind =] lemma dirichletForm_zero_left (π : S → ℝ) (P : Matrix S S ℝ) (g : S → ℝ) :
    P.dirichletForm π 0 g = 0 := by simp [dirichletForm_def, l2Inner_def]

@[simp, grind =] lemma dirichletForm_zero_right (π : S → ℝ) (P : Matrix S S ℝ) (f : S → ℝ) :
    P.dirichletForm π f 0 = 0 := by simp [dirichletForm_def, l2Inner_def]

lemma dirichletForm_add_left (π : S → ℝ) (P : Matrix S S ℝ) (f₁ f₂ g : S → ℝ) :
    P.dirichletForm π (f₁ + f₂) g = P.dirichletForm π f₁ g + P.dirichletForm π f₂ g :=
  l2Inner_add_left π f₁ f₂ _

lemma dirichletForm_add_right (π : S → ℝ) (P : Matrix S S ℝ) (f g₁ g₂ : S → ℝ) :
    P.dirichletForm π f (g₁ + g₂) = P.dirichletForm π f g₁ + P.dirichletForm π f g₂ := by
  rw [dirichletForm_def, mulVec_add,
    show g₁ + g₂ - (P *ᵥ g₁ + P *ᵥ g₂) = (g₁ - P *ᵥ g₁) + (g₂ - P *ᵥ g₂) by abel,
    l2Inner_add_right]; rfl

lemma dirichletForm_smul_left (π : S → ℝ) (P : Matrix S S ℝ) (c : ℝ) (f g : S → ℝ) :
    P.dirichletForm π (c • f) g = c * P.dirichletForm π f g := l2Inner_smul_left π c f _

lemma dirichletForm_smul_right (π : S → ℝ) (P : Matrix S S ℝ) (c : ℝ) (f g : S → ℝ) :
    P.dirichletForm π f (c • g) = c * P.dirichletForm π f g := by
  rw [dirichletForm_def, dirichletForm_def, mulVec_smul, ← smul_sub, l2Inner_comm,
    l2Inner_smul_left, l2Inner_comm]

/-- Symmetry of `P.dirichletForm π` when $P$ satisfies detailed balance with respect to $\pi$. -/
theorem dirichletForm_symm {P : Matrix S S ℝ} {π : S → ℝ} (hrev : IsReversibleMeasure P π)
    (f g : S → ℝ) : P.dirichletForm π f g = P.dirichletForm π g f := by
  rw [dirichletForm_def, dirichletForm_def, l2Inner_sub_right, l2Inner_sub_right,
    l2Inner_comm π f g, ← l2Inner_mulVec_eq hrev, l2Inner_comm π (P *ᵥ f) g]

@[simp, grind =] lemma dirichletEnergy_zero (π : S → ℝ) (P : Matrix S S ℝ) :
    P.dirichletEnergy π 0 = 0 := by simp [dirichletEnergy_def]

/-- Every constant function has zero Dirichlet energy for a row-stochastic matrix $P$. -/
theorem dirichletEnergy_const {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (π : S → ℝ)
    (c : ℝ) : P.dirichletEnergy π (fun _ ↦ c) = 0 := by
  have hmul : P *ᵥ (fun _ : S ↦ c) = fun _ ↦ c := by
    ext x; simp [mulVec, dotProduct, ← sum_mul, hP.row_sum x]
  rw [dirichletEnergy_def, dirichletForm_def, hmul, sub_self, l2Inner_def]; simp

/-- Quadratic homogeneity $\mathcal{E}_{P,\pi}(c f) = c^2\,\mathcal{E}_{P,\pi}(f)$. -/
theorem dirichletEnergy_smul (π : S → ℝ) (P : Matrix S S ℝ) (c : ℝ) (f : S → ℝ) :
    P.dirichletEnergy π (c • f) = c ^ 2 * P.dirichletEnergy π f := by
  rw [dirichletEnergy_def, dirichletForm_smul_left, dirichletForm_smul_right, ← mul_assoc, ← sq]
  rfl

/-- Pairwise difference formula for `dirichletForm` under row-stochastic $\pi$-reversibility:
$\mathcal{E}_{P,\pi}(f, g) = \frac{1}{2} \sum_{x, y} \pi(x)\,P(x, y)\,(f(x) - f(y))\,(g(x) -
g(y))$. -/
theorem dirichletForm_eq_half_sum_mul_sub {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (f g : S → ℝ) :
    P.dirichletForm π f g =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * P x y * ((f x - f y) * (g x - g y)) := by
  have h4 : ∑ x : S, ∑ y : S, π x * P x y * (f y * g x) = l2Inner π f (P *ᵥ g) := by
    rw [sum_comm, show (∑ y : S, ∑ x : S, π x * P x y * (f y * g x)) =
      ∑ y : S, ∑ x : S, π y * P y x * (f y * g x) from
      sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [hrev x y]]
    exact ProbabilityTheory.sum_mul_cross_eq_l2Inner_mulVec P π f g
  have hpt (x y : S) : π x * P x y * ((f x - f y) * (g x - g y)) =
      (π x * P x y * (f x * g x) + π x * P x y * (f y * g y)) -
        (π x * P x y * (f x * g y) + π x * P x y * (f y * g x)) := by ring
  simp_rw [hpt, sum_sub_distrib, sum_add_distrib]
  rw [ProbabilityTheory.sum_mul_row_eq_l2Inner hP,
    ProbabilityTheory.sum_mul_col_eq_l2Inner (hrev.isStationaryMeasure hP),
    ProbabilityTheory.sum_mul_cross_eq_l2Inner_mulVec, h4, dirichletForm_def, l2Inner_sub_right]
  ring

/-- Pairwise squared-difference formula for `dirichletEnergy` under row-stochasticity and
stationarity: $\mathcal{E}_{P,\pi}(f) = \frac{1}{2} \sum_{x, y} \pi(x)\,P(x, y)\,(f(x) -
f(y))^2$. -/
theorem dirichletEnergy_eq_half_sum_sq_sub {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (f : S → ℝ) :
    P.dirichletEnergy π f =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * P x y * (f x - f y) ^ 2 := by
  have hpt (x y : S) : π x * P x y * (f x - f y) ^ 2 =
      (π x * P x y * (f x * f x) + π x * P x y * (f y * f y)) -
        2 * (π x * P x y * (f x * f y)) := by ring
  simp_rw [hpt, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [ProbabilityTheory.sum_mul_row_eq_l2Inner hP,
    ProbabilityTheory.sum_mul_col_eq_l2Inner hstat,
    ProbabilityTheory.sum_mul_cross_eq_l2Inner_mulVec,
    dirichletEnergy_def, dirichletForm_def, l2Inner_sub_right]; ring

/-- Nonnegativity of `P.dirichletEnergy π f` for row-stochastic $P$ and stationary $\pi \ge 0$. -/
theorem dirichletEnergy_nonneg {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) :
    0 ≤ P.dirichletEnergy π f := by
  rw [dirichletEnergy_eq_half_sum_sq_sub hP hstat]
  exact mul_nonneg (by norm_num) (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (hπ x) (hP.nonneg x y)) (sq_nonneg _))

/-- Subtracting a constant leaves `P.dirichletEnergy π` unchanged under stationarity. -/
theorem dirichletEnergy_sub_const {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (f : S → ℝ) (c : ℝ) :
    P.dirichletEnergy π (fun x ↦ f x - c) = P.dirichletEnergy π f := by
  rw [dirichletEnergy_eq_half_sum_sq_sub hP hstat, dirichletEnergy_eq_half_sum_sq_sub hP hstat]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)

/-- Indicator cut-flow identity for reversible row-stochastic matrices:
$\mathcal{E}_{P,\pi}(\mathbf{1}_D) = \sum_{x \in D,\, y \notin D} \pi(x)\,P(x, y)$. -/
theorem dirichletEnergy_indicator {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (D : Set S) [DecidablePred (· ∈ D)] :
    P.dirichletEnergy π (Set.indicator D 1) =
      ∑ x : S, ∑ y : S, if x ∈ D ∧ y ∉ D then π x * P x y else 0 := by
  rw [dirichletEnergy_eq_half_sum_sq_sub hP (hrev.isStationaryMeasure hP)]
  have hpt (x y : S) :
      π x * P x y * (Set.indicator D (1 : S → ℝ) x - Set.indicator D (1 : S → ℝ) y) ^ 2 =
        (if x ∈ D ∧ y ∉ D then π x * P x y else 0) +
          (if x ∉ D ∧ y ∈ D then π x * P x y else 0) := by
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp [hx, hy]
  simp_rw [hpt, sum_add_distrib]
  have hsym : (∑ x : S, ∑ y : S, if x ∉ D ∧ y ∈ D then π x * P x y else 0) =
      ∑ y : S, ∑ x : S, if y ∈ D ∧ x ∉ D then π y * P y x else 0 := by
    rw [sum_comm]; exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by
      by_cases hy : y ∈ D <;> by_cases hx : x ∈ D <;> simp [hx, hy, hrev x y]
  linarith

/-- Off-diagonal comparison for Dirichlet energies under stationary nonnegative $\pi$. -/
theorem dirichletEnergy_le_of_offDiag_le {P Q : Matrix S S ℝ} {π : S → ℝ} {c : ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : IsStochasticMatrix Q) (hQstat : IsStationaryMeasure Q π)
    (hπ : ∀ x, 0 ≤ π x) (hoff : ∀ x y : S, x ≠ y → c * Q x y ≤ P x y) (f : S → ℝ) :
    c * Q.dirichletEnergy π f ≤ P.dirichletEnergy π f := by
  rw [dirichletEnergy_eq_half_sum_sq_sub hQ hQstat, dirichletEnergy_eq_half_sum_sq_sub hP hPstat,
    mul_left_comm c (1 / 2 : ℝ), mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by norm_num)
  rw [mul_sum]; refine sum_le_sum fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · exact (show c * (π x * Q x y * (f x - f y) ^ 2) = π x * (c * Q x y) * (f x - f y) ^ 2 by
      ring).trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hoff x y hxy) (hπ x)) (sq_nonneg _))

/-- Pointwise bound behind `mul_l2Inner_le_l2Inner_mulVec_of_le_diag`: off the diagonal,
$(a - b)^2 \le 2 a^2 + 2 b^2$; on the diagonal both sides vanish. -/
private lemma mul_sq_sub_le_of_le_diag [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) (x y : S) :
    π x * P x y * (f x - f y) ^ 2 ≤
      2 * (π x * P x y * (f x * f x)) + 2 * (π x * P x y * (f y * f y)) -
        if x = y then 4 * (π x * P x y * (f x * f x)) else 0 := by
  split_ifs with hxy
  · subst hxy
    exact le_of_eq (by ring)
  · have hsq := mul_nonneg (mul_nonneg (hπ x) (hP.nonneg x y)) (sq_nonneg (f x + f y))
    have hid : 2 * (π x * P x y * (f x * f x)) + 2 * (π x * P x y * (f y * f y)) - 0 -
        π x * P x y * (f x - f y) ^ 2 = π x * P x y * (f x + f y) ^ 2 := by ring
    linarith

/-- If `P(x, x) ≥ d` for every `x`, then
$\langle f, P f \rangle_\pi \ge (2 d - 1) \langle f, f \rangle_\pi$. -/
theorem mul_l2Inner_le_l2Inner_mulVec_of_le_diag {P : Matrix S S ℝ} {π : S → ℝ} {d : ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (hdiag : ∀ x, d ≤ P x x) (f : S → ℝ) :
    (2 * d - 1) * l2Inner π f f ≤ l2Inner π f (P *ᵥ f) := by
  classical
  have hsplit : P.dirichletEnergy π f = l2Inner π f f - l2Inner π f (P *ᵥ f) := by
    rw [dirichletEnergy_def, dirichletForm_def, l2Inner_def, l2Inner_def, l2Inner_def,
      ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by rw [Pi.sub_apply]; ring
  have hrow := ProbabilityTheory.sum_mul_row_eq_l2Inner hP π f f
  have hcol := ProbabilityTheory.sum_mul_col_eq_l2Inner hstat f f
  have hdiagsum : 4 * (d * l2Inner π f f) ≤ ∑ x, ∑ y,
      (if x = y then 4 * (π x * P x y * (f x * f x)) else 0) := by
    rw [l2Inner_def, mul_sum, mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    have hfx := mul_nonneg (hπ x) (mul_self_nonneg (f x))
    nlinarith [hdiag x]
  have hsum := sum_le_sum fun x (_ : x ∈ univ) ↦ sum_le_sum fun y (_ : y ∈ univ) ↦
    mul_sq_sub_le_of_le_diag hP hπ f x y
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at hsum
  rw [hrow, hcol] at hsum
  have hE := dirichletEnergy_eq_half_sum_sq_sub hP hstat f
  linarith

/-- Positive-semidefinite quadratic form criterion from diagonal dominance $P(x, x) \ge 1 / 2$,
the case $d = 1 / 2$ of `Matrix.mul_l2Inner_le_l2Inner_mulVec_of_le_diag`. -/
theorem l2Inner_mulVec_nonneg_of_half_le_diag {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 ≤ π x)
    (hdiag : ∀ x, 1 / 2 ≤ P x x) (f : S → ℝ) : 0 ≤ l2Inner π f (P *ᵥ f) := by
  have h := mul_l2Inner_le_l2Inner_mulVec_of_le_diag hP hstat hπ hdiag f
  rwa [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, zero_mul] at h
end DirichletForm

/-! ### 3. Algebraic spectral gap, variational theory, and ceiling mixing-time bound -/

section SpectralGap
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- Algebraic spectral gap $\gamma(P) = 1 - \lambda_2(P)$. -/
noncomputable def spectralGap (P : Matrix S S ℝ) : ℝ := 1 - P.secondEigenvalue

lemma spectralGap_def (P : Matrix S S ℝ) : P.spectralGap = 1 - P.secondEigenvalue := rfl

lemma absSpectralGap_le_spectralGap (P : Matrix S S ℝ) : P.absSpectralGap ≤ P.spectralGap := by
  rw [absSpectralGap_def, spectralGap_def]; linarith [secondEigenvalue_le_secondEigenvalueAbs P]

/-- Every row-stochastic matrix has nonnegative algebraic spectral gap. -/
theorem spectralGap_nonneg {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) :
    0 ≤ P.spectralGap := by rw [spectralGap_def]; linarith [secondEigenvalue_le_one hP]

/-- Every primitive row-stochastic matrix has strictly positive algebraic spectral gap. -/
theorem spectralGap_pos_of_isPrimitive {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) : 0 < P.spectralGap := by
  rw [spectralGap_def]; linarith [secondEigenvalue_lt_one_of_isPrimitive hP hPrim]

/-- Reindexing invariance of `secondEigenvalue`. -/
theorem secondEigenvalue_reindex {T : Type*} [Fintype T] [DecidableEq T] (e : S ≃ T)
    (P : Matrix S S ℝ) : (reindex e e P).secondEigenvalue = P.secondEigenvalue := by
  simp only [secondEigenvalue_def, charpoly_reindex]

/-- Reindexing invariance of `spectralGap`. -/
theorem spectralGap_reindex {T : Type*} [Fintype T] [DecidableEq T] (e : S ≃ T)
    (P : Matrix S S ℝ) : (reindex e e P).spectralGap = P.spectralGap := by
  rw [spectralGap_def, spectralGap_def, secondEigenvalue_reindex]

/-- On a nonempty subsingleton state space, every row-stochastic matrix has `spectralGap = 1`. -/
theorem spectralGap_of_subsingleton [Subsingleton S] [Nonempty S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) : P.spectralGap = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have hcard : Fintype.card S = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨x₀, fun x ↦ Subsingleton.elim x x₀⟩
  have hP1 : P = 1 := by
    ext x y; rw [Subsingleton.elim x x₀, Subsingleton.elim y x₀, one_apply_eq]
    have hrow := hP.row_sum x₀
    rwa [show (univ : Finset S) = {x₀} by ext z; simp [Subsingleton.elim z x₀], sum_singleton]
      at hrow
  have hcp : P.charpoly = Polynomial.X - 1 := by rw [hP1, charpoly_one, hcard, pow_one]
  have hempty : {r : ℝ | (r ≠ 1 ∧ P.charpoly.IsRoot r) ∨
      (r = 1 ∧ 2 ≤ P.charpoly.rootMultiplicity 1)} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_or, not_and]
    refine ⟨fun hne hr ↦ hne ?_, fun _ hm ↦ ?_⟩
    · rwa [hcp, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        sub_eq_zero] at hr
    · rw [hcp, show (1 : Polynomial ℝ) = Polynomial.C 1 from rfl,
        Polynomial.rootMultiplicity_X_sub_C] at hm; simp at hm
  rw [spectralGap_def, secondEigenvalue_def, hempty, Real.sSup_empty, sub_zero]

/-- For a reversible row-stochastic matrix with strictly positive probability distribution $\pi$,
`P.spectralGap ≤ 2`. -/
theorem spectralGap_le_two {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    P.spectralGap ≤ 2 := by
  by_cases hsub : Subsingleton S
  · have : Nonempty S := hπ_prob.nonempty
    rw [spectralGap_of_subsingleton hP]; norm_num
  · have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨j₀, hj₀⟩ := meanZeroFin_nonempty hπ_prob
    have hge : -1 ≤ P.secondEigenvalue := by
      rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
      exact (abs_le.mp (abs_meanZeroEigenvalues_le_one hP hrev hπ_prob hπ j₀)).1.trans
        (le_sup' (meanZeroEigenvalues hP hrev hπ) hj₀)
    rw [spectralGap_def]; linarith

/-- If $\langle f, P f \rangle_\pi \ge 0$ for all $f$ under $\pi > 0$, then every real eigenvalue
of $P$ is nonnegative. -/
theorem nonneg_of_mem_spectrum_of_l2Inner_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hpsd : ∀ f : S → ℝ, 0 ≤ l2Inner π f (P *ᵥ f))
    {r : ℝ} (hr : r ∈ spectrum ℝ P) : 0 ≤ r := by
  obtain ⟨f, hf_ne, hPf⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
  have h0 : 0 ≤ r * l2Inner π f f := by
    have h := hpsd f; rwa [hPf, l2Inner_comm, l2Inner_smul_left, l2Inner_comm] at h
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf_ne
  exact nonneg_of_mul_nonneg_left h0 (by
    rw [l2Inner_def]
    exact lt_of_lt_of_le (mul_pos (hπ x₀) (mul_self_pos.mpr hx₀))
      (single_le_sum (fun x _ ↦ mul_nonneg (hπ x).le (mul_self_nonneg (f x))) (mem_univ x₀)))

/-- Positive-semidefinite spectral-gap bridge: when $P$ is reversible row-stochastic with $\pi > 0$
and $\langle f, P f \rangle_\pi \ge 0$ for all $f$, `P.absSpectralGap = P.spectralGap`. -/
theorem absSpectralGap_eq_spectralGap_of_l2Inner_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hpsd : ∀ f : S → ℝ, 0 ≤ l2Inner π f (P *ᵥ f)) :
    P.absSpectralGap = P.spectralGap := by
  by_cases hsub : Subsingleton S
  · have : Nonempty S := hπ_prob.nonempty
    rw [absSpectralGap_def, secondEigenvalueAbs_eq_zero_of_subsingleton hP hrev hπ_prob hπ,
      sub_zero, spectralGap_of_subsingleton hP]
  · have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    rw [absSpectralGap_def, spectralGap_def,
      secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg hP hrev hπ_prob hπ
        (fun r hr ↦ nonneg_of_mem_spectrum_of_l2Inner_nonneg hπ hpsd hr)]

/-- Diagonal-dominance corollary: if $P(x, x) \ge 1 / 2$ everywhere, then
`P.absSpectralGap = P.spectralGap`. -/
theorem absSpectralGap_eq_spectralGap_of_half_le_diag {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hdiag : ∀ x, 1 / 2 ≤ P x x) : P.absSpectralGap = P.spectralGap :=
  absSpectralGap_eq_spectralGap_of_l2Inner_nonneg hP hrev hπ_prob hπ
    (l2Inner_mulVec_nonneg_of_half_le_diag hP (hrev.isStationaryMeasure hP) hπ_prob.nonneg hdiag)

/-- If `P(x, x) ≥ d` for every `x` and `π > 0` is stationary, every real eigenvalue of `P` is at
least `2 d - 1`. -/
theorem le_of_mem_spectrum_of_le_diag {P : Matrix S S ℝ} {π : S → ℝ} {d : ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hπ : ∀ x, 0 < π x)
    (hdiag : ∀ x, d ≤ P x x) {r : ℝ} (hr : r ∈ spectrum ℝ P) : 2 * d - 1 ≤ r := by
  obtain ⟨f, hf_ne, hPf⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hr
  have hlow := mul_l2Inner_le_l2Inner_mulVec_of_le_diag hP hstat (fun x ↦ (hπ x).le) hdiag f
  have hrf : l2Inner π f (P *ᵥ f) = r * l2Inner π f f := by
    rw [hPf, l2Inner_def, l2Inner_def, mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf_ne
  have hpos : 0 < l2Inner π f f := by
    rw [l2Inner_def]
    exact lt_of_lt_of_le (mul_pos (hπ x₀) (mul_self_pos.mpr hx₀))
      (single_le_sum (fun x _ ↦ mul_nonneg (hπ x).le (mul_self_nonneg (f x))) (mem_univ x₀))
  rw [hrf] at hlow
  exact le_of_mul_le_mul_right hlow hpos

/-- Diagonal lower bound on the absolute spectral gap: if `P(x, x) ≥ d` for every `x`, then
`min (γ(P), 2 d) ≤ 1 - λ_*(P)`. -/
theorem min_spectralGap_le_absSpectralGap_of_le_diag {P : Matrix S S ℝ} {π : S → ℝ} {d : ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (hdiag : ∀ x, d ≤ P x x) :
    min P.spectralGap (2 * d) ≤ P.absSpectralGap := by
  by_cases hsub : Subsingleton S
  · have : Nonempty S := hπ_prob.nonempty
    rw [absSpectralGap_def, secondEigenvalueAbs_eq_zero_of_subsingleton hP hrev hπ_prob hπ,
      sub_zero, ← spectralGap_of_subsingleton hP]
    exact min_le_left _ _
  · have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    have hle : P.secondEigenvalueAbs ≤ max P.secondEigenvalue (1 - 2 * d) := by
      rw [secondEigenvalueAbs_eq_sup'_abs_meanZeroEigenvalues hP hrev hπ_prob hπ]
      refine sup'_le _ _ fun j _ ↦ abs_le.mpr ⟨?_, ?_⟩
      · have hlo := le_of_mem_spectrum_of_le_diag hP (hrev.isStationaryMeasure hP) hπ hdiag
          (meanZeroEigenvalues_mem_spectrum_real hP hrev hπ_prob hπ j)
        linarith [le_max_right P.secondEigenvalue (1 - 2 * d)]
      · rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
        exact (le_sup' (meanZeroEigenvalues hP hrev hπ) (mem_univ j)).trans (le_max_left _ _)
    rw [absSpectralGap_def, spectralGap_def]
    rcases le_max_iff.mp hle with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

private lemma spectral_expansion_meanZero {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {f : S → ℝ} (hf : l2Inner π f (fun _ ↦ 1) = 0) :
    let w : meanZeroSubmodule π := ⟨WithLp.toLp 2 (fun x ↦ √(π x) * f x),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg f).mpr hf⟩
    let b := meanZeroEigenvectorBasis hP hrev hπ
    l2Inner π f f = (∑ j, ⟪b j, w⟫ ^ 2) ∧
      P.dirichletEnergy π f =
        ∑ j, (1 - meanZeroEigenvalues hP hrev hπ j) * ⟪b j, w⟫ ^ 2 := by
  intro w b
  have hnorm : l2Inner π f f = ∑ j, ⟪b j, w⟫ ^ 2 := by
    rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg f f, real_inner_self_eq_norm_sq,
      show ‖(WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S)‖ = ‖w‖ from rfl,
      ← b.sum_sq_norm_inner_right w]
    exact sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hPf : l2Inner π f (P *ᵥ f) =
      ∑ j, meanZeroEigenvalues hP hrev hπ j * ⟪b j, w⟫ ^ 2 := by
    have hact : (symmetrizedMarkov P π).toEuclideanLin (w : EuclideanSpace ℝ S) =
        WithLp.toLp 2 (fun x ↦ √(π x) * (P *ᵥ f) x) := by
      ext x; simp only [toLpLin_apply, mulVec, dotProduct, symmetrizedMarkov_apply,
        PiLp.toLp_apply, mul_sum, w]
      exact sum_congr rfl fun y _ ↦ by
        have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'; field_simp [hsy]
    let T := symmetrizedMarkovRestrict hP hrev hπ
    have hTw : l2Inner π f (P *ᵥ f) = ⟪w, T w⟫ := by
      rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg f (P *ᵥ f), ← hact]; rfl
    rw [hTw, ← b.sum_inner_mul_inner w (T w)]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ) (b j) w,
      apply_meanZeroEigenvectorBasis hP hrev hπ j]
    change ⟪(w : EuclideanSpace ℝ S), (b j : EuclideanSpace ℝ S)⟫ *
        ⟪meanZeroEigenvalues hP hrev hπ j • (b j : EuclideanSpace ℝ S),
          (w : EuclideanSpace ℝ S)⟫ =
      meanZeroEigenvalues hP hrev hπ j *
        ⟪(b j : EuclideanSpace ℝ S), (w : EuclideanSpace ℝ S)⟫ ^ 2
    rw [real_inner_smul_left, real_inner_comm (w : EuclideanSpace ℝ S)]; ring
  refine ⟨hnorm, ?_⟩
  rw [dirichletEnergy_def, dirichletForm_def, l2Inner_sub_right, hnorm, hPf, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Attainment of `spectralGap` on `[Nontrivial S]`: some $f$ has $\mathrm{Var}_\pi(f) = 1$ and
$\mathcal{E}_{P,\pi}(f) = \gamma(P)$. -/
theorem exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) :
    ∃ f : S → ℝ, l2Var π f = 1 ∧ P.dirichletEnergy π f = P.spectralGap := by
  obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ_prob)
    (meanZeroEigenvalues hP hrev hπ)
  set u : EuclideanSpace ℝ S := (meanZeroEigenvectorBasis hP hrev hπ j₀ : EuclideanSpace ℝ S)
  let f : S → ℝ := fun x ↦ u x / √(π x)
  have hmul (x : S) : √(π x) * f x = u x := mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
  have hlp : (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S) = u := by
    ext x; exact hmul x
  have hmean : l2Inner π f (fun _ ↦ 1) = 0 :=
    (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg f).mp
      (hlp ▸ (meanZeroEigenvectorBasis hP hrev hπ j₀).property)
  have hnorm : l2Inner π f f = 1 := by
    rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg f f, hlp, real_inner_self_eq_norm_sq,
      show ‖u‖ = 1 from (meanZeroEigenvectorBasis hP hrev hπ).orthonormal.norm_eq_one j₀, one_pow]
  have heig : P *ᵥ f = meanZeroEigenvalues hP hrev hπ j₀ • f := by
    rw [mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]
    exact mulVec_meanZeroEigenvectorBasis hP hrev hπ j₀
  refine ⟨f, by rw [l2Var_def, hnorm, hmean]; ring, ?_⟩
  rw [dirichletEnergy_def, dirichletForm_def, heig,
    show f - meanZeroEigenvalues hP hrev hπ j₀ • f =
      (1 - meanZeroEigenvalues hP hrev hπ j₀) • f by ext x; simp; ring,
    l2Inner_comm, l2Inner_smul_left, l2Inner_comm, hnorm, mul_one, spectralGap_def,
    secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ, hj₀]

/-- Variational Poincaré inequality $\gamma(P)\,\mathrm{Var}_\pi(f) \le \mathcal{E}_{P,\pi}(f)$
(valid without `[Nontrivial S]`). -/
theorem spectralGap_mul_l2Var_le_dirichletEnergy {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) (f : S → ℝ) :
    P.spectralGap * l2Var π f ≤ P.dirichletEnergy π f := by
  by_cases hsub : Subsingleton S
  · rw [l2Var_of_subsingleton hπ_prob f, mul_zero]
    exact dirichletEnergy_nonneg hP (hrev.isStationaryMeasure hP) hπ_prob.nonneg f
  · have : Nontrivial S := not_subsingleton_iff_nontrivial.mp hsub
    set μ : ℝ := l2Inner π f (fun _ ↦ 1)
    have hf₀_mean : l2Inner π (fun x ↦ f x - μ) (fun _ ↦ 1) = 0 := by
      simp only [μ, l2Inner_def, mul_one, mul_sub, sum_sub_distrib, ← sum_mul,
        hπ_prob.sum_eq_one, one_mul, sub_self]
    obtain ⟨hnorm, hdir⟩ := spectral_expansion_meanZero hP hrev hπ_prob hπ hf₀_mean
    rw [l2Var_eq_l2Inner_sub_mean hπ_prob f,
      ← dirichletEnergy_sub_const hP (hrev.isStationaryMeasure hP) f μ, hnorm, hdir, mul_sum]
    refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [spectralGap_def, secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
    linarith [le_sup' (meanZeroEigenvalues hP hrev hπ) (mem_univ j)]

/-- Variational characterization of `P.spectralGap` on `[Nontrivial S]`:
$\gamma \le \gamma(P) \iff \forall f,\; \gamma\,\mathrm{Var}_\pi(f) \le \mathcal{E}_{P,\pi}(f)$. -/
theorem le_spectralGap_iff_forall_mul_l2Var_le [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {γ : ℝ} :
    γ ≤ P.spectralGap ↔ ∀ f : S → ℝ, γ * l2Var π f ≤ P.dirichletEnergy π f := by
  refine ⟨fun hγ f ↦ (mul_le_mul_of_nonneg_right hγ (l2Var_nonneg hπ_prob f)).trans
    (spectralGap_mul_l2Var_le_dirichletEnergy hP hrev hπ_prob hπ f), fun hall ↦ ?_⟩
  obtain ⟨f, hvar, hdir⟩ :=
    exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap hP hrev hπ_prob hπ
  have hf := hall f; rwa [hvar, mul_one, hdir] at hf

/-- Rayleigh-quotient infimum formula for `P.spectralGap` on `[Nontrivial S]`. -/
theorem spectralGap_eq_sInf_div [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) :
    P.spectralGap =
      sInf ((fun f ↦ P.dirichletEnergy π f / l2Var π f) '' {f : S → ℝ | 0 < l2Var π f}) := by
  obtain ⟨f₀, hvar₀, hdir₀⟩ :=
    exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap hP hrev hπ_prob hπ
  have hlb : ∀ r ∈ (fun f ↦ P.dirichletEnergy π f / l2Var π f) '' {f : S → ℝ | 0 < l2Var π f},
      P.spectralGap ≤ r := by
    rintro _ ⟨f, hf_pos, rfl⟩
    exact (le_div_iff₀ hf_pos).mpr (spectralGap_mul_l2Var_le_dirichletEnergy hP hrev hπ_prob hπ f)
  have hmem : P.spectralGap ∈
      (fun f ↦ P.dirichletEnergy π f / l2Var π f) '' {f : S → ℝ | 0 < l2Var π f} :=
    ⟨f₀, by simp [hvar₀], by dsimp only; rw [hdir₀, hvar₀, div_one]⟩
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨P.spectralGap, hlb⟩ hmem)

/-- Dirichlet-form comparison theorem for reversible spectral gaps (`c ≥ 0`). -/
theorem mul_spectralGap_le_of_dirichletEnergy_le [Nontrivial S] {P Q : Matrix S S ℝ}
    {π : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (hP : IsStochasticMatrix P)
    (hPrev : IsReversibleMeasure P π) (hQ : IsStochasticMatrix Q)
    (hQrev : IsReversibleMeasure Q π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hcomp : ∀ f : S → ℝ, c * Q.dirichletEnergy π f ≤ P.dirichletEnergy π f) :
    c * Q.spectralGap ≤ P.spectralGap := by
  rw [le_spectralGap_iff_forall_mul_l2Var_le hP hPrev hπ_prob hπ]
  exact fun f ↦ (mul_assoc c Q.spectralGap (l2Var π f)).trans_le
    ((mul_le_mul_of_nonneg_left
      (spectralGap_mul_l2Var_le_dirichletEnergy hQ hQrev hπ_prob hπ f) hc).trans (hcomp f))

/-- Off-diagonal entrywise comparison theorem for reversible spectral gaps (`c ≥ 0`). -/
theorem mul_spectralGap_le_of_offDiag_le [Nontrivial S] {P Q : Matrix S S ℝ}
    {π : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (hP : IsStochasticMatrix P)
    (hPrev : IsReversibleMeasure P π) (hQ : IsStochasticMatrix Q)
    (hQrev : IsReversibleMeasure Q π) (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (hoff : ∀ x y : S, x ≠ y → c * Q x y ≤ P x y) : c * Q.spectralGap ≤ P.spectralGap :=
  mul_spectralGap_le_of_dirichletEnergy_le hc hP hPrev hQ hQrev hπ_prob hπ
    (dirichletEnergy_le_of_offDiag_le hP (hPrev.isStationaryMeasure hP)
      hQ (hQrev.isStationaryMeasure hQ) hπ_prob.nonneg hoff)

/-- Lazy-chain spectral gap halving: $\gamma(P_{\mathrm{lazy}}) = \frac{1}{2}\gamma(P)$. -/
theorem spectralGap_lazyChain [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) : P.lazyChain.spectralGap = (1 / 2 : ℝ) * P.spectralGap := by
  rw [spectralGap_def, secondEigenvalue_lazyChain hP hrev hπ_prob hπ, spectralGap_def]; ring

/-- Lazy-shift scaling: $\gamma(\frac{1}{2}(P + I)) = \frac{1}{2}\gamma(P)$ on `[Nontrivial S]`. -/
theorem spectralGap_half_smul_add_one [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) : ((1 / 2 : ℝ) • (P + 1)).spectralGap = (1 / 2 : ℝ) * P.spectralGap := by
  rw [add_comm P 1, ← lazyChain_def, spectralGap_lazyChain hP hrev hπ_prob hπ]

/-- Discrete ceiling mixing-time upper bound for a primitive reversible row-stochastic matrix:
$t_{\mathrm{mix}}(\varepsilon) \le \lceil \tau_{\mathrm{rel}}(P) (\log((2\varepsilon)^{-1}) +
\frac{1}{2}\log(\pi_{\min}^{-1})) \rceil_+$ for every $\varepsilon > 0$. -/
theorem mixingTime_le_ceil_relaxationTime_mul_log [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    P.mixingTime π ε ≤
      ⌈P.relaxationTime * (Real.log (2 * ε)⁻¹ +
        (1 / 2 : ℝ) * Real.log (univ.inf' univ_nonempty π)⁻¹)⌉₊ := by
  have hπ : ∀ y, 0 < π y :=
    hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hPrim.isIrreducible
      (hrev.isStationaryMeasure hP)
  set m : ℝ := univ.inf' univ_nonempty π
  have hm_pos : 0 < m := (lt_inf'_iff univ_nonempty).mpr fun y _ ↦ hπ y
  have hgap_pos : 0 < P.absSpectralGap := absSpectralGap_pos_of_isPrimitive hP hPrim
  set t : ℕ := ⌈P.relaxationTime * (Real.log (2 * ε)⁻¹ + (1 / 2 : ℝ) * Real.log m⁻¹)⌉₊
  have hceil : P.relaxationTime * (Real.log (2 * ε)⁻¹ + (1 / 2 : ℝ) * Real.log m⁻¹) ≤ (t : ℝ) :=
    Nat.le_ceil _
  rw [relaxationTime_def, one_div_mul_eq_div, div_le_iff₀ hgap_pos, Real.log_inv] at hceil
  have hexp : Real.exp ((1 / 2 : ℝ) * Real.log m⁻¹ + -((t : ℝ) * P.absSpectralGap)) ≤
      Real.exp (Real.log (2 * ε)) := Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add, Real.exp_log (by positivity : 0 < 2 * ε)] at hexp
  have hsqrt : √(1 / m) = Real.exp ((1 / 2 : ℝ) * Real.log m⁻¹) := by
    have hsq : 1 / m = (Real.exp ((1 / 2 : ℝ) * Real.log m⁻¹)) ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) * Real.log m⁻¹ + (1 / 2 : ℝ) * Real.log m⁻¹ =
        Real.log m⁻¹ by ring, Real.exp_log (inv_pos.mpr hm_pos), one_div]
    rw [hsq, Real.sqrt_sq (Real.exp_pos _).le]
  refine mixingTime_le_of_le
    ((maxTvDist_le_half_sqrt_inv_inf'_mul_exp hP hrev hπ_prob hπ t).trans ?_)
  rw [show univ.inf' univ_nonempty π = m from rfl, hsqrt]; linarith

/-- Exact second real eigenvalue of any row-stochastic matrix $M$ on a two-element type $\alpha$:
$\lambda_2(M) = 1 - M(x_0, x_1) - M(x_1, x_0)$ for $x_0 \ne x_1$. -/
theorem secondEigenvalue_two_state {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsStochasticMatrix M) (hcard : Fintype.card α = 2)
    {x₀ x₁ : α} (hne : x₀ ≠ x₁) : M.secondEigenvalue = 1 - M x₀ x₁ - M x₁ x₀ := by
  have huniv : (univ : Finset α) = {x₀, x₁} :=
    (eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hcard, card_pair hne])).symm
  let e : Fin 2 ≃ α :=
    { toFun := fun k ↦ if k = 0 then x₀ else x₁
      invFun := fun x ↦ if x = x₀ then 0 else 1
      left_inv := fun k ↦ by fin_cases k <;> simp [hne.symm]
      right_inv := fun x ↦ by
        rcases (by simpa [huniv] using mem_univ x : x = x₀ ∨ x = x₁) with rfl | rfl <;>
          simp [hne.symm] }
  let N : Matrix (Fin 2) (Fin 2) ℝ := reindex e.symm e.symm M
  have hN00 : N 0 0 = 1 - M x₀ x₁ := by
    have h0 := hM.row_sum x₀; rw [huniv, sum_pair hne] at h0
    change M (e 0) (e 0) = 1 - M x₀ x₁; simp only [e, Equiv.coe_fn_mk, ↓reduceIte]; linarith
  have hN11 : N 1 1 = 1 - M x₁ x₀ := by
    have h1 := hM.row_sum x₁; rw [huniv, sum_pair hne] at h1
    change M (e 1) (e 1) = 1 - M x₁ x₀
    simp only [e, Equiv.coe_fn_mk, one_ne_zero, ↓reduceIte]; linarith
  set r₀ : ℝ := 1 - M x₀ x₁ - M x₁ x₀
  open Polynomial in
  have hcp : N.charpoly = (X - C (1 : ℝ)) * (X - C r₀) := by
    rw [charpoly, det_fin_two]
    simp only [charmatrix_apply, hN00, hN11,
      show N 0 1 = M x₀ x₁ by change M (e 0) (e 1) = _; simp [e],
      show N 1 0 = M x₁ x₀ by change M (e 1) (e 0) = _; simp [e], diagonal_apply_eq,
      diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub, r₀, map_sub, map_one]; ring
  have hset : {r : ℝ | (r ≠ 1 ∧ N.charpoly.IsRoot r) ∨
      (r = 1 ∧ 2 ≤ N.charpoly.rootMultiplicity 1)} = {r₀} := by
    ext r; rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨hr1, hroot⟩ | ⟨rfl, hm⟩)
      · rw [hcp, Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X,
          eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hroot
        exact hroot.resolve_left hr1
      · rw [hcp, Polynomial.rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _)
            (X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C,
          Polynomial.rootMultiplicity_X_sub_C] at hm
        by_cases h1 : r₀ = 1 <;> [exact h1.symm; simp [Ne.symm h1] at hm]
    · rintro rfl; by_cases h1 : r₀ = 1
      · refine Or.inr ⟨h1, ?_⟩
        rw [hcp, h1, Polynomial.rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _)
            (X_sub_C_ne_zero _)), Polynomial.rootMultiplicity_X_sub_C]; simp
      · exact Or.inl ⟨h1, by rw [hcp]; simp⟩
  rw [← secondEigenvalue_reindex e.symm M, secondEigenvalue_def, hset, csSup_singleton]

/-- Exact spectral gap of any row-stochastic matrix $M$ on a two-element type $\alpha$:
$\gamma(M) = M(x_0, x_1) + M(x_1, x_0)$ for distinct states $x_0 \ne x_1$. -/
theorem spectralGap_two_state {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : IsStochasticMatrix M) (hcard : Fintype.card α = 2)
    {x₀ x₁ : α} (hne : x₀ ≠ x₁) : M.spectralGap = M x₀ x₁ + M x₁ x₀ := by
  rw [spectralGap_def, secondEigenvalue_two_state hM hcard hne]; ring
end SpectralGap
end Matrix

namespace ProbabilityTheory

/-! ### 4. Projection-chain linearity and block restriction chains -/

section ProjChainLinearity
variable {S I : Type*} [Fintype S] [DecidableEq I]
/-- Additivity of `projChain π b` in the transition matrix argument. -/
theorem projChain_add (π : S → ℝ) (b : S → I) (P Q : Matrix S S ℝ) :
    projChain π b (P + Q) = projChain π b P + projChain π b Q := by
  ext i j; simp only [projChain_apply, Matrix.add_apply, ← mul_add, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)

/-- Scalar-multiplication homogeneity of `projChain π b`. -/
theorem projChain_smul (π : S → ℝ) (b : S → I) (c : ℝ) (P : Matrix S S ℝ) :
    projChain π b (c • P) = c • projChain π b P := by
  ext i j; simp only [projChain_apply, Matrix.smul_apply, smul_eq_mul]; rw [mul_left_comm c]
  congr 1; rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

@[simp, grind =] lemma projChain_zero (π : S → ℝ) (b : S → I) : projChain π b 0 = 0 := by
  ext i j; simp [projChain_apply]

/-- For surjective $b : S \to I$ and $\pi > 0$, `projChain π b 1 = 1`. -/
theorem projChain_one [DecidableEq S] {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I}
    (hb : Function.Surjective b) : projChain π b 1 = 1 := by
  ext i j; simp only [projChain_apply, Matrix.one_apply]
  have hinner (x : S) :
      (∑ y : S, if b x = i ∧ b y = j then π x * (if x = y then 1 else 0) else 0) =
        if i = j then (if b x = i then π x else 0) else 0 := by
    have hterm (y : S) :
        (if b x = i ∧ b y = j then π x * (if x = y then (1 : ℝ) else 0) else 0) =
          if y = x then (if b x = i ∧ b x = j then π x else 0) else 0 := by
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [Ne.symm hyx, hyx]
    simp_rw [hterm]; simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hbx : b x = i <;> simp [hbx, hij]
  simp_rw [hinner]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ← blockMass_def, inv_mul_cancel₀ (blockMass_pos hπ hb i).ne']
  · simp [hij]

/-- For surjective $b : S \to I$ and $\pi > 0$, `projChain π b (gibbsKernel π b) = 1`. -/
theorem projChain_gibbsKernel {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I}
    (hb : Function.Surjective b) : projChain π b (gibbsKernel π b) = 1 := by
  ext i j; simp only [projChain_apply, gibbsKernel_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hterm (x y : S) :
        (if b x = i ∧ b y = i then π x * (if b y = b x then π y / blockMass π b (b x) else 0)
          else 0) =
          (if b x = i then π x else 0) * ((if b y = i then π y else 0) / blockMass π b i) := by
      by_cases hx : b x = i <;> by_cases hy : b y = i <;> simp [hx, hy]
    simp_rw [hterm, ← mul_sum, ← sum_div, ← sum_mul, ← blockMass_def]
    rw [div_self (blockMass_pos hπ hb i).ne', mul_one, inv_mul_cancel₀ (blockMass_pos hπ hb i).ne']
  · simp only [hij, ↓reduceIte]
    rw [sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ by
      by_cases h : b x = i ∧ b y = j
      · simp only [h.1, h.2, and_self, Ne.symm hij, ↓reduceIte, mul_zero]
      · simp [h], mul_zero]

/-- Projection identity $\overline{\frac{1}{2}(P + G)} = \frac{1}{2}(\overline{P} + I)$. -/
theorem projChain_half_add_gibbsKernel {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I}
    (hb : Function.Surjective b) (P : Matrix S S ℝ) :
    projChain π b ((1 / 2 : ℝ) • (P + gibbsKernel π b)) = (1 / 2 : ℝ) • (projChain π b P + 1) := by
  rw [projChain_smul, projChain_add, projChain_gibbsKernel hπ hb]

/-- Block-constant variance identity $\mathrm{Var}_{\overline{\pi}}(q) = \mathrm{Var}_\pi(q \circ
b)$. -/
theorem l2Var_blockMass [Fintype I] (π : S → ℝ) (b : S → I) (q : I → ℝ) :
    l2Var (blockMass π b) q = l2Var π (fun x ↦ q (b x)) := by
  have hinner (p r : I → ℝ) :
      l2Inner (blockMass π b) p r = l2Inner π (fun x ↦ p (b x)) (fun x ↦ r (b x)) := by
    rw [l2Inner_def, l2Inner_def]; simp_rw [blockMass_def, sum_mul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ by simp [ite_mul, sum_ite_eq]
  rw [l2Var_def, l2Var_def, hinner q q, hinner q (fun _ ↦ 1)]

/-- Block-constant Dirichlet energy identity $\mathcal{E}_{\overline{P},\overline{\pi}}(q) =
\mathcal{E}_{P,\pi}(q \circ b)$. -/
theorem dirichletEnergy_projChain [Fintype I] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    {b : S → I} (hb : Function.Surjective b) (q : I → ℝ) :
    (projChain π b P).dirichletEnergy (blockMass π b) q =
      P.dirichletEnergy π (fun x ↦ q (b x)) := by
  have hP_bar := isStochasticMatrix_projChain hP hπ hb
  rw [dirichletEnergy_eq_half_sum_sq_sub hP_bar
      ((isReversibleMeasure_projChain hrev hπ hb).isStationaryMeasure hP_bar),
    dirichletEnergy_eq_half_sum_sq_sub hP (hrev.isStationaryMeasure hP)]; congr 1
  have hcancel (i j : I) :
      blockMass π b i * projChain π b P i j * (q i - q j) ^ 2 =
        ∑ x : S, ∑ y : S, if b x = i ∧ b y = j then π x * P x y * (q (b x) - q (b y)) ^ 2
          else 0 := by
    rw [projChain_apply, ← mul_assoc, mul_inv_cancel₀ (blockMass_pos hπ hb i).ne', one_mul, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_; rw [sum_mul]
    exact sum_congr rfl fun y _ ↦ by
      rcases eq_or_ne (b x) i with hxi | hxi <;> rcases eq_or_ne (b y) j with hyj | hyj <;>
        simp [hxi, hyj]
  simp_rw [hcancel]
  calc (∑ i : I, ∑ j : I, ∑ x : S, ∑ y : S,
          if b x = i ∧ b y = j then π x * P x y * (q (b x) - q (b y)) ^ 2 else 0)
      = ∑ i : I, ∑ x : S, ∑ y : S, ∑ j : I,
          if b x = i ∧ b y = j then π x * P x y * (q (b x) - q (b y)) ^ 2 else 0 :=
        sum_congr rfl fun _ _ ↦ by rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ x : S, ∑ y : S, ∑ i : I, ∑ j : I,
          if b x = i ∧ b y = j then π x * P x y * (q (b x) - q (b y)) ^ 2 else 0 := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
    _ = ∑ x : S, ∑ y : S, π x * P x y * (q (b x) - q (b y)) ^ 2 :=
        sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
          have hi (i : I) : (∑ j : I,
              if b x = i ∧ b y = j then π x * P x y * (q (b x) - q (b y)) ^ 2 else 0) =
              if b x = i then π x * P x y * (q (b x) - q (b y)) ^ 2 else 0 := by
            by_cases hx : b x = i <;> simp [hx]
          simp only [hi, sum_ite_eq, mem_univ, ↓reduceIte]

/-- Coarse-projection upper bound: when $|I| \ge 2$, $\gamma(P) \le \gamma(\overline{P})$. -/
theorem spectralGap_le_spectralGap_projChain [DecidableEq S] [Fintype I] [Nontrivial I]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) {b : S → I} (hb : Function.Surjective b) :
    P.spectralGap ≤ (projChain π b P).spectralGap := by
  obtain ⟨q, hvar, hdir⟩ := exists_l2Var_eq_one_and_dirichletEnergy_eq_spectralGap
    (isStochasticMatrix_projChain hP hπ hb) (isReversibleMeasure_projChain hrev hπ hb)
    (isProbDist_blockMass hπ_prob b) (blockMass_pos hπ hb)
  have hle := spectralGap_mul_l2Var_le_dirichletEnergy hP hrev hπ_prob hπ (fun x ↦ q (b x))
  rwa [← l2Var_blockMass, hvar, mul_one, ← dirichletEnergy_projChain hP hrev hπ hb q, hdir] at hle
end ProjChainLinearity

section RestrictChain
private lemma sum_subtype_fiber {S I : Type*} [Fintype S] [DecidableEq I]
    (b : S → I) (i : I) (F : S → ℝ) :
    (∑ x : {x : S // b x = i}, F x.val) = ∑ x : S, if b x = i then F x else 0 := by
  rw [← sum_filter]
  exact sum_bij (fun x _ ↦ x.val) (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, x.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, (mem_filter.mp hx).2⟩, mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

section RestrictDist
variable {S I : Type*} [Fintype S] [DecidableEq I]
/-- Conditional block probability distribution $\pi_i(x) = \pi(x) / \overline{\pi}(i)$ on
$\{x : S \mid b(x) = i\}$. -/
noncomputable def restrictDist (π : S → ℝ) (b : S → I) (i : I) (x : {x : S // b x = i}) : ℝ :=
  π x.val / blockMass π b i

lemma restrictDist_def (π : S → ℝ) (b : S → I) (i : I) (x : {x : S // b x = i}) :
    restrictDist π b i x = π x.val / blockMass π b i := rfl

@[simp, grind =]
lemma restrictDist_apply (π : S → ℝ) (b : S → I) (i : I) (x : {x : S // b x = i}) :
    restrictDist π b i x = π x.val / blockMass π b i := rfl

/-- Strict positivity of `restrictDist π b i` when $\pi > 0$. -/
theorem restrictDist_pos {π : S → ℝ} (hπ : ∀ x, 0 < π x) (b : S → I) (i : I)
    (x : {x : S // b x = i}) : 0 < restrictDist π b i x := by
  rw [restrictDist_apply, show blockMass π b i = blockMass π b (b x.val) from
    congrArg (blockMass π b) x.property.symm]
  exact div_pos (hπ x.val) (blockMass_apply_pos hπ b x.val)

/-- For surjective $b : S \to I$ and $\pi > 0$, `restrictDist π b i` is a probability law. -/
theorem isProbDist_restrictDist {π : S → ℝ} (hπ : ∀ x, 0 < π x) {b : S → I}
    (hb : Function.Surjective b) (i : I) : IsProbDist (restrictDist π b i) := by
  refine ⟨fun x ↦ (restrictDist_pos hπ b i x).le, ?_⟩
  simp only [restrictDist_apply]
  rw [← sum_div, sum_subtype_fiber, ← blockMass_def, div_self (blockMass_pos hπ hb i).ne']
end RestrictDist

section RestrictMatrix
variable {S I : Type*} [Fintype S] [DecidableEq S] [DecidableEq I]
/-- Censoring restriction chain $P_i$ on $\{x : S \mid b(x) = i\}$: off-diagonal moves keep
$P(x, y)$ while moves leaving the block are rejected back into $x$. -/
noncomputable def restrictChain (b : S → I) (P : Matrix S S ℝ) (i : I) :
    Matrix {x : S // b x = i} {x : S // b x = i} ℝ :=
  Matrix.of fun x y ↦ if x = y then 1 - ∑ z ∈ univ.erase x, P x.val z.val else P x.val y.val

lemma restrictChain_def (b : S → I) (P : Matrix S S ℝ) (i : I) :
    restrictChain b P i =
      Matrix.of fun x y ↦ if x =
          y then 1 - ∑ z ∈ univ.erase x, P x.val z.val else P x.val y.val := rfl

lemma restrictChain_apply (b : S → I) (P : Matrix S S ℝ) (i : I)
    (x y : {x : S // b x = i}) :
    restrictChain b P i x y =
      if x = y then 1 - ∑ z ∈ univ.erase x, P x.val z.val else P x.val y.val := rfl

@[simp, grind =] lemma restrictChain_apply_self (b : S → I) (P : Matrix S S ℝ) (i : I)
    (x : {x : S // b x = i}) : restrictChain b P i x x = 1 - ∑ z ∈ univ.erase x, P x.val z.val := by
  simp [restrictChain_apply]

@[simp, grind =] lemma restrictChain_apply_of_ne (b : S → I) (P : Matrix S S ℝ) (i : I)
    {x y : {x : S // b x = i}} (hxy : x ≠ y) : restrictChain b P i x y = P x.val y.val := by
  simp [restrictChain_apply, hxy]

/-- Every restriction chain of a row-stochastic matrix $P$ is row-stochastic. -/
theorem isStochasticMatrix_restrictChain {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (b : S → I) (i : I) : IsStochasticMatrix (restrictChain b P i) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [restrictChain_apply]
    split_ifs with hxy
    · have hle : ∑ z ∈ univ.erase x, P x.val z.val ≤ ∑ w : S, P x.val w :=
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ ↦ hP.nonneg x.val z.val).trans
          ((sum_subtype_fiber b i fun w ↦ P x.val w).trans_le
            (sum_le_sum fun w _ ↦ by split_ifs <;> [exact le_rfl; exact hP.nonneg x.val w]))
      rw [hP.row_sum x.val] at hle; linarith
    · exact hP.nonneg x.val y.val
  · rw [← add_sum_erase univ (fun y ↦ restrictChain b P i x y) (mem_univ x),
      restrictChain_apply_self,
      sum_congr rfl fun y hy ↦ restrictChain_apply_of_ne b P i (ne_of_mem_erase hy).symm]; ring

/-- Detailed balance of $P$ with respect to $\pi$ descends to `restrictChain b P i` under
`restrictDist π b i`. -/
theorem isReversibleMeasure_restrictChain {P : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) (b : S → I) (i : I) :
    IsReversibleMeasure (restrictChain b P i) (restrictDist π b i) := fun x y ↦ by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [restrictChain_apply_of_ne b P i hxy, restrictChain_apply_of_ne b P i (Ne.symm hxy),
      restrictDist_apply, restrictDist_apply, div_mul_eq_mul_div, div_mul_eq_mul_div, hrev x.val
          y.val]

/-- Within-block Dirichlet energy decomposition:
$\sum_{i \in I} \overline{\pi}(i)\,\mathcal{E}_{P_i, \pi_i}(h|_{B_i}) =
\frac{1}{2} \sum_{b(x) = b(y)} \pi(x)\,P(x, y)\,(h(x) - h(y))^2$. -/
theorem sum_blockMass_mul_dirichletEnergy_restrictChain [Fintype I] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    {b : S → I} (hb : Function.Surjective b) (h : S → ℝ) :
    (∑ i : I, blockMass π b i *
        (restrictChain b P i).dirichletEnergy (restrictDist π b i) (fun x ↦ h x.val)) =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, if b x = b y then π x * P x y * (h x - h y) ^ 2 else 0 := by
  have hblock (i : I) : blockMass π b i *
      (restrictChain b P i).dirichletEnergy (restrictDist π b i) (fun x ↦ h x.val) =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
        if b x = i ∧ b y = i then π x * P x y * (h x - h y) ^ 2 else 0 := by
    have hPi := isStochasticMatrix_restrictChain hP b i
    rw [dirichletEnergy_eq_half_sum_sq_sub hPi
        ((isReversibleMeasure_restrictChain hrev b i).isStationaryMeasure hPi),
      mul_left_comm (blockMass π b i) (1 / 2 : ℝ), mul_sum]; congr 1
    have hpt (x y : {x : S // b x = i}) : blockMass π b i *
        (restrictDist π b i x * restrictChain b P i x y * (h x.val - h y.val) ^ 2) =
        π x.val * P x.val y.val * (h x.val - h y.val) ^ 2 := by
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [restrictChain_apply_of_ne b P i hxy, restrictDist_apply]
        have hbi : blockMass π b i ≠ 0 := (blockMass_pos hπ hb i).ne'; field_simp [hbi]
    rw [show (∑ x : {x : S // b x = i}, blockMass π b i * ∑ y : {x : S // b x = i},
        restrictDist π b i x * restrictChain b P i x y * (h x.val - h y.val) ^ 2) =
      ∑ x : {x : S // b x = i}, ∑ y : {x : S // b x =
          i}, π x.val * P x.val y.val * (h x.val - h y.val) ^ 2
      from sum_congr rfl fun x _ ↦ by rw [mul_sum]; exact sum_congr rfl fun y _ ↦ hpt x y,
      show (∑ x : {x : S // b x = i}, ∑ y : {x : S // b x = i},
        π x.val * P x.val y.val * (h x.val - h y.val) ^ 2) = ∑ x : {x : S // b x = i}, ∑ y : S,
          if b y = i then π x.val * P x.val y * (h x.val - h y) ^ 2 else 0 from
        sum_congr rfl fun x _ ↦ sum_subtype_fiber b i (fun y ↦ π x.val * P x.val y * (h x.val -
            h y) ^ 2),
      sum_subtype_fiber b i (fun x ↦ ∑ y : S, if b y = i then π x * P x y * (h x - h y) ^ 2 else 0)]
    exact sum_congr rfl fun x _ ↦ by by_cases hx : b x = i <;> simp [hx]
  simp_rw [hblock, ← mul_sum]; congr 1
  rw [sum_comm]; refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm]; refine sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : b x = b y
  · have h1 (i : I) : (if b x = i ∧ b y = i then π x * P x y * (h x - h y) ^ 2 else 0) =
        if b x = i then π x * P x y * (h x - h y) ^ 2 else 0 := by rw [← hxy]; simp
    simp_rw [h1]; simp [sum_ite_eq, hxy]
  · simp only [hxy, ↓reduceIte]
    exact sum_eq_zero fun i _ ↦ by
      have hn : ¬ (b x = i ∧ b y = i) := fun ⟨h1, h2⟩ ↦ hxy (h1.trans h2.symm); simp [hn]
end RestrictMatrix
end RestrictChain

/-! ### 5. Martin–Randall disjoint decomposition theorem -/

section DisjointDecomposition
private lemma double_weighted_cs {S : Type*} [Fintype S] {w : S → S → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) (p q : S → S → ℝ) :
    ((1 / 2 : ℝ) * ∑ x : S, ∑ y : S, w x y * (p x y * q x y)) ^ 2 ≤
      ((1 / 2 : ℝ) * ∑ x : S, ∑ y : S, w x y * p x y ^ 2) *
        ((1 / 2 : ℝ) * ∑ x : S, ∑ y : S, w x y * q x y ^ 2) := by
  simpa only [Fintype.sum_prod_type, mul_sum, mul_assoc] using
    sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (S × S))
      (r := fun z ↦ (1 / 2 : ℝ) * w z.1 z.2 * (p z.1 z.2 * q z.1 z.2))
      (f := fun z ↦ (1 / 2 : ℝ) * w z.1 z.2 * p z.1 z.2 ^ 2)
      (g := fun z ↦ (1 / 2 : ℝ) * w z.1 z.2 * q z.1 z.2 ^ 2)
      (fun z _ ↦ mul_nonneg (mul_nonneg (by norm_num) (hw z.1 z.2)) (sq_nonneg _))
      (fun z _ ↦ mul_nonneg (mul_nonneg (by norm_num) (hw z.1 z.2)) (sq_nonneg _))
      (fun _ _ ↦ le_of_eq (by ring))

private lemma martin_randall_real_ineq {γ_bar γ_res U V E2u E1v E2v B : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hγ_bar0 : 0 ≤ γ_bar) (hγ_bar2 : γ_bar ≤ 2)
    (hγ_res0 : 0 ≤ γ_res) (hγ_res2 : γ_res ≤ 2)
    (hE2u_lo : γ_bar * U ≤ E2u) (hE2u_hi : E2u ≤ 2 * U)
    (hE1v_lo : γ_res * V ≤ E1v) (hE2v_nn : 0 ≤ E2v) (hEv_hi : E1v + E2v ≤ 2 * V)
    (hcs1 : B ^ 2 ≤ E2u * E2v) (hcs2 : B ^ 2 ≤ (2 * U - E2u) * (2 * V - E1v - E2v)) :
    ((1 / 2 : ℝ) * γ_bar * γ_res) * (U + V) ≤ E1v + E2u + 2 * B + E2v := by
  set lam : ℝ := (1 / 2 : ℝ) * γ_bar * γ_res
  have hX : 0 ≤ E2u - lam * U := by
    nlinarith [mul_le_mul_of_nonneg_right (show lam ≤ γ_bar by dsimp only [lam]; nlinarith) hU]
  have hY : 0 ≤ E1v + E2v - lam * V := by
    nlinarith [mul_le_mul_of_nonneg_right (show lam ≤ γ_res by dsimp only [lam]; nlinarith) hV]
  have hB_sq : B ^ 2 ≤ (E2u - lam * U) * (E1v + E2v - lam * V) := by
    rcases hU.eq_or_lt with rfl | hU_pos
    · nlinarith [sq_nonneg B, show E2u = 0 by linarith]
    · rcases hV.eq_or_lt with rfl | hV_pos
      · nlinarith [sq_nonneg B, show E2v = 0 by linarith]
      · have hE2u_nn : 0 ≤ E2u := le_trans (mul_nonneg hγ_bar0 hU) hE2u_lo
        have hE1v_nn : 0 ≤ E1v := le_trans (mul_nonneg hγ_res0 hV) hE1v_lo
        have hcomb : 4 * U * V * B ^ 2 ≤
            (2 * V * E2u - E2u * E1v) * (2 * U * (E1v + E2v) - E2u * E1v) := calc
          4 * U * V * B ^ 2 = (4 * U * V - E2u * E1v) * B ^ 2 + (E2u * E1v) * B ^ 2 := by ring
          _ ≤ (4 * U * V - E2u * E1v) * (E2u * E2v) +
                (E2u * E1v) * ((2 * U - E2u) * (2 * V - E1v - E2v)) :=
              add_le_add (mul_le_mul_of_nonneg_left hcs1 (by nlinarith))
                (mul_le_mul_of_nonneg_left hcs2 (mul_nonneg hE2u_nn hE1v_nn))
          _ = (2 * V * E2u - E2u * E1v) * (2 * U * (E1v + E2v) - E2u * E1v) := by ring
        have hlam_uv : 2 * lam * U * V ≤ E2u * E1v := by
          have hprod := mul_le_mul hE2u_lo hE1v_lo (mul_nonneg hγ_res0 hV) hE2u_nn
          dsimp only [lam]; linarith
        have hstep : (2 * V * E2u - E2u * E1v) * (2 * U * (E1v + E2v) - E2u * E1v) ≤
            4 * U * V * ((E2u - lam * U) * (E1v + E2v - lam * V)) := by
          calc (2 * V * E2u - E2u * E1v) * (2 * U * (E1v + E2v) - E2u * E1v)
              ≤ (2 * V * (E2u - lam * U)) * (2 * U * (E1v + E2v - lam * V)) :=
                mul_le_mul (by linarith) (by linarith) (by nlinarith) (by nlinarith)
            _ = 4 * U * V * ((E2u - lam * U) * (E1v + E2v - lam * V)) := by ring
        exact le_of_mul_le_mul_left (hcomb.trans hstep) (by positivity : 0 < 4 * U * V)
  rcases hX.eq_or_lt with hX0 | hXpos
  · linarith [show B = 0 by nlinarith [sq_nonneg B]]
  · have hmul : 0 ≤ (E2u - lam * U) * ((E2u - lam * U) + 2 * B + (E1v + E2v - lam * V)) :=
      (show (0 : ℝ) ≤ ((E2u - lam * U) + B) ^ 2 +
        ((E2u - lam * U) * (E1v + E2v - lam * V) - B ^ 2) by
        nlinarith [sq_nonneg ((E2u - lam * U) + B)]).trans_eq (by ring)
    linarith [nonneg_of_mul_nonneg_right hmul hXpos]

private lemma half_mul_spectralGap_le_of_subsingleton
    {S I : Type*} [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] [Nonempty I]
    [Subsingleton I] {P : Matrix S S ℝ} {π : S → ℝ} {b : S → I}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 < π x) (hb : Function.Surjective b) :
    (1 / 2 : ℝ) * (projChain π b P).spectralGap *
        (univ.inf' univ_nonempty fun i ↦ (restrictChain b P i).spectralGap) ≤ P.spectralGap := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let e : {x : S // b x = i₀} ≃ S :=
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, Subsingleton.elim (b x) i₀⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hres_eq : restrictChain b P i₀ = reindex e.symm e.symm P := by
    ext x y; by_cases hxy : x = y
    · subst hxy; rw [restrictChain_apply_self, reindex_apply, submatrix_apply, Equiv.symm_symm]
      have herase : ∑ z ∈ univ.erase x, P x.val z.val = ∑ w ∈ univ.erase x.val, P x.val w :=
        sum_bij (fun z _ ↦ z.val)
          (fun z hz ↦ mem_erase.mpr ⟨fun h1 ↦ (mem_erase.mp hz).1 (Subtype.ext h1), mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ⟨⟨w, Subsingleton.elim (b w) i₀⟩,
            mem_erase.mpr ⟨fun h1 ↦ (mem_erase.mp hw).1 (congrArg Subtype.val h1), mem_univ _⟩,
            rfl⟩) (fun _ _ ↦ rfl)
      have hrow := hP.row_sum x.val
      rw [← add_sum_erase univ (fun w ↦ P x.val w) (mem_univ x.val)] at hrow
      simp only [herase, e, Equiv.coe_fn_mk]; linarith
    · rw [restrictChain_apply_of_ne b P i₀ hxy, reindex_apply, submatrix_apply, Equiv.symm_symm]
      rfl
  have hconst (i : I) : (restrictChain b P i).spectralGap = P.spectralGap := by
    rcases Subsingleton.elim i i₀ with rfl; rw [hres_eq, spectralGap_reindex]
  simp_rw [spectralGap_of_subsingleton (isStochasticMatrix_projChain hP hπ hb), hconst, inf'_const]
  linarith [spectralGap_nonneg hP]

/-- **Martin–Randall Disjoint Decomposition Theorem**: for any reversible row-stochastic matrix $P$
on a nontrivial finite state space $S$ with strictly positive stationary probability distribution
$\pi$ and any surjective block partition $b : S \to I$ onto a nonempty finite index type $I$,
$\frac{1}{2}\,\gamma(\overline{P})\,\min_{i \in I} \gamma(P_i) \le \gamma(P)$. -/
theorem half_mul_spectralGap_projChain_mul_inf_restrictChain_le
    {S I : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    [Fintype I] [DecidableEq I] [Nonempty I]
    {P : Matrix S S ℝ} {π : S → ℝ} {b : S → I}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (hb : Function.Surjective b) :
    (1 / 2 : ℝ) * (projChain π b P).spectralGap *
        (univ.inf' univ_nonempty fun i ↦ (restrictChain b P i).spectralGap) ≤
      P.spectralGap := by
  by_cases hsubI : Subsingleton I
  · exact half_mul_spectralGap_le_of_subsingleton hP hπ hb
  · have : Nontrivial I := not_subsingleton_iff_nontrivial.mp hsubI
    have hP_bar := isStochasticMatrix_projChain hP hπ hb
    have hrev_bar := isReversibleMeasure_projChain hrev hπ hb
    have hπ_bar_prob := isProbDist_blockMass hπ_prob b
    have hπ_bar_pos := blockMass_pos hπ hb
    set γ_bar : ℝ := (projChain π b P).spectralGap
    set γ_res : ℝ := univ.inf' univ_nonempty fun i ↦ (restrictChain b P i).spectralGap
    have hγ_res_nn : 0 ≤ γ_res := le_inf' univ_nonempty _ fun i _ ↦
      spectralGap_nonneg (isStochasticMatrix_restrictChain hP b i)
    have hγ_res_le2 : γ_res ≤ 2 := by
      obtain ⟨i₀⟩ := ‹Nonempty I›
      exact (inf'_le (fun i ↦ (restrictChain b P i).spectralGap) (mem_univ i₀)).trans
        (spectralGap_le_two (isStochasticMatrix_restrictChain hP b i₀)
          (isReversibleMeasure_restrictChain hrev b i₀) (isProbDist_restrictDist hπ hb i₀)
          (restrictDist_pos hπ b i₀))
    rw [le_spectralGap_iff_forall_mul_l2Var_le hP hrev hπ_prob hπ]
    intro f₀
    let f : S → ℝ := fun x ↦ f₀ x - l2Inner π f₀ (fun _ ↦ 1)
    have hf_mean : l2Inner π f (fun _ ↦ 1) = 0 := by
      simp only [f, l2Inner_def, mul_one, mul_sub, sum_sub_distrib, ← sum_mul,
        hπ_prob.sum_eq_one, one_mul, sub_self]
    rw [l2Var_eq_l2Inner_sub_mean hπ_prob f₀,
      ← dirichletEnergy_sub_const hP (hrev.isStationaryMeasure hP) f₀ (l2Inner π f₀ (fun _ ↦ 1))]
    change ((1 / 2 : ℝ) * γ_bar * γ_res) * l2Inner π f f ≤ P.dirichletEnergy π f
    let u : S → ℝ := gibbsKernel π b *ᵥ f
    let v : S → ℝ := f - u
    let g : I → ℝ := fun i ↦ (blockMass π b i)⁻¹ * ∑ y : S, if b y = i then π y * f y else 0
    have hu_eq (x : S) : u x = g (b x) := gibbsKernel_mulVec π b f x
    have hGv : gibbsKernel π b *ᵥ v = 0 := by
      dsimp only [v, u]; rw [mulVec_sub, mulVec_mulVec, gibbsKernel_mul_self hπ b, sub_self]
    have huv_orth : l2Inner π u v = 0 := by
      dsimp only [u]; rw [l2Inner_gibbsKernel_mulVec, hGv, l2Inner_def]; simp
    have hpyth : l2Inner π f f = l2Inner π u u + l2Inner π v v := by
      rw [show f = u + v by dsimp only [v]; abel, l2Inner_add_left, l2Inner_comm π u (u + v),
        l2Inner_add_left, l2Inner_comm π v (u + v), l2Inner_add_left, l2Inner_comm π v u, huv_orth]
      ring
    have hg_var : l2Var (blockMass π b) g = l2Inner π u u := by
      have hu_mean : l2Inner π u (fun _ ↦ 1) = 0 := by
        dsimp only [u]
        rw [l2Inner_gibbsKernel_mulVec,
          gibbsKernel_mulVec_of_block_const hπ b (fun _ _ _ ↦ rfl), hf_mean]
      rw [l2Var_blockMass, ← funext hu_eq, l2Var_def, hu_mean]; ring
    let B₁ : (S → ℝ) → (S → ℝ) → ℝ := fun h₁ h₂ ↦ (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
      (if b x = b y then π x * P x y else 0) * ((h₁ x - h₁ y) * (h₂ x - h₂ y))
    let B₂ : (S → ℝ) → (S → ℝ) → ℝ := fun h₁ h₂ ↦ (1 / 2 : ℝ) * ∑ x : S, ∑ y : S,
      (if b x ≠ b y then π x * P x y else 0) * ((h₁ x - h₁ y) * (h₂ x - h₂ y))
    let Bp : (S → ℝ) → (S → ℝ) → ℝ := fun h₁ h₂ ↦
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, (π x * P x y) * ((h₁ x + h₁ y) * (h₂ x + h₂ y))
    have hdir_split (h₁ h₂ : S → ℝ) : P.dirichletForm π h₁ h₂ = B₁ h₁ h₂ + B₂ h₁ h₂ := by
      rw [dirichletForm_eq_half_sum_mul_sub hP hrev]; dsimp only [B₁, B₂]
      rw [← mul_add, ← sum_add_distrib]; congr 1
      exact sum_congr rfl fun x _ ↦ by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ ↦ by by_cases hxy : b x = b y <;> simp [hxy]
    have hsum_plus (h₁ h₂ : S → ℝ) :
        B₁ h₁ h₂ + B₂ h₁ h₂ + Bp h₁ h₂ = 2 * l2Inner π h₁ h₂ := by
      rw [← hdir_split h₁ h₂, dirichletForm_eq_half_sum_mul_sub hP hrev]; dsimp only [Bp]
      have hcomb : (1 / 2 : ℝ) * (∑ x : S, ∑ y : S, π x * P x y * ((h₁ x - h₁ y) * (h₂ x - h₂ y))) +
            (1 / 2 : ℝ) * (∑ x : S, ∑ y : S, π x * P x y * ((h₁ x + h₁ y) * (h₂ x + h₂ y))) =
          (∑ x : S, ∑ y : S, π x * P x y * (h₁ x * h₂ x)) +
            ∑ x : S, ∑ y : S, π x * P x y * (h₁ y * h₂ y) := by
        rw [← mul_add, ← sum_add_distrib, ← sum_add_distrib]
        simp_rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      rw [hcomb, sum_mul_row_eq_l2Inner hP, sum_mul_col_eq_l2Inner (hrev.isStationaryMeasure hP)]
      ring
    have hB1_u (h : S → ℝ) : B₁ u h = 0 := by
      dsimp only [B₁]
      rw [sum_eq_zero fun x _ ↦ sum_eq_zero fun y _ ↦ by
        by_cases hxy : b x = b y <;> simp [hxy, hu_eq], mul_zero]
    have hB2_u : γ_bar * l2Inner π u u ≤ B₂ u u := by
      have hs := hdir_split u u
      rw [← dirichletEnergy_def, hB1_u u, zero_add] at hs
      rw [← hs, ← hg_var, show u = fun x ↦ g (b x) from funext hu_eq,
        ← dirichletEnergy_projChain hP hrev hπ hb g]
      exact spectralGap_mul_l2Var_le_dirichletEnergy hP_bar hrev_bar hπ_bar_prob hπ_bar_pos g
    have hB1_v : γ_res * l2Inner π v v ≤ B₁ v v := by
      have hB1_eq : B₁ v v = ∑ i : I, blockMass π b i *
          (restrictChain b P i).dirichletEnergy (restrictDist π b i) (fun x ↦ v x.val) := by
        rw [sum_blockMass_mul_dirichletEnergy_restrictChain hP hrev hπ hb v]; dsimp only [B₁]
        congr 1; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      have hv_mean (i : I) : l2Inner (restrictDist π b i) (fun x ↦ v x.val) (fun _ ↦ 1) = 0 := by
        obtain ⟨x₀, hx₀⟩ := hb i
        have h0 := congrFun hGv x₀; rw [gibbsKernel_mulVec, Pi.zero_apply, hx₀] at h0
        rw [l2Inner_def, show (∑ x : {x : S // b x = i}, restrictDist π b i x * (v x.val * 1)) =
          (blockMass π b i)⁻¹ * ∑ x : {x : S // b x = i}, π x.val * v x.val by
          rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by rw [restrictDist_apply]; ring,
          sum_subtype_fiber b i (fun z ↦ π z * v z)]; exact h0
      have hv_sum : (∑ i : I, blockMass π b i * l2Var (restrictDist π b i) (fun x ↦ v x.val)) =
          l2Inner π v v := by
        have hvi (i : I) : blockMass π b i * l2Var (restrictDist π b i) (fun x ↦ v x.val) =
            ∑ x : S, if b x = i then π x * (v x * v x) else 0 := by
          rw [l2Var_def, hv_mean i, sq, mul_zero, sub_zero, l2Inner_def, mul_sum,
            show (∑ x : {x : S // b x = i},
              blockMass π b i * (restrictDist π b i x * (v x.val * v x.val))) =
              ∑ x : {x : S // b x = i}, π x.val * (v x.val * v x.val) from
              sum_congr rfl fun x _ ↦ by
                rw [restrictDist_apply]; have hbi := (hπ_bar_pos i).ne'; field_simp [hbi]]
          exact sum_subtype_fiber b i (fun z ↦ π z * (v z * v z))
        simp_rw [hvi]; rw [sum_comm, l2Inner_def]
        exact sum_congr rfl fun _ _ ↦ by simp [sum_ite_eq]
      rw [hB1_eq, ← hv_sum, mul_sum]; refine sum_le_sum fun i _ ↦ ?_
      rw [mul_left_comm γ_res (blockMass π b i)]
      refine mul_le_mul_of_nonneg_left ?_ (hπ_bar_pos i).le
      exact (mul_le_mul_of_nonneg_right
        (inf'_le (fun j ↦ (restrictChain b P j).spectralGap) (mem_univ i))
        (l2Var_nonneg (isProbDist_restrictDist hπ hb i) _)).trans
        (spectralGap_mul_l2Var_le_dirichletEnergy (isStochasticMatrix_restrictChain hP b i)
          (isReversibleMeasure_restrictChain hrev b i) (isProbDist_restrictDist hπ hb i)
          (restrictDist_pos hπ b i) _)
    have hw2 (x y : S) : 0 ≤ if b x ≠ b y then π x * P x y else 0 := by
      split_ifs <;> [exact mul_nonneg (hπ x).le (hP.nonneg x y); exact le_rfl]
    have hcs_B2 : (B₂ u v) ^ 2 ≤ B₂ u u * B₂ v v := by
      simpa only [B₂, sq] using double_weighted_cs hw2 (fun x y ↦ u x - u y) (fun x y ↦ v x - v y)
    have hcs_Bp : (Bp u v) ^ 2 ≤ Bp u u * Bp v v := by
      simpa only [Bp, sq] using double_weighted_cs
        (fun x y ↦ mul_nonneg (hπ x).le (hP.nonneg x y)) (fun x y ↦ u x + u y) (fun x y ↦ v x + v y)
    have hBp_nn (h : S → ℝ) : 0 ≤ Bp h h :=
      mul_nonneg (by norm_num) (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
        mul_nonneg (mul_nonneg (hπ x).le (hP.nonneg x y)) (mul_self_nonneg _))
    have hB2_v_nn : 0 ≤ B₂ v v :=
      mul_nonneg (by norm_num) (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
        mul_nonneg (hw2 x y) (mul_self_nonneg _))
    have hBp_uu : Bp u u = 2 * l2Inner π u u - B₂ u u := by
      have hs := hsum_plus u u; rw [hB1_u u, zero_add] at hs; linarith
    have hBp_vv : Bp v v = 2 * l2Inner π v v - B₁ v v - B₂ v v := by linarith [hsum_plus v v]
    have hBp_uv : Bp u v = -B₂ u v := by
      have hs := hsum_plus u v; rw [hB1_u v, zero_add, huv_orth] at hs; linarith
    have hf_energy : P.dirichletEnergy π f = B₁ v v + B₂ u u + 2 * B₂ u v + B₂ v v := by
      rw [show f = u + v by dsimp only [v]; abel, dirichletEnergy_def, dirichletForm_add_left,
        dirichletForm_add_right, dirichletForm_add_right, dirichletForm_symm hrev v u,
        hdir_split u u, hdir_split u v, hdir_split v v, hB1_u u, hB1_u v]; ring
    rw [hpyth, hf_energy]
    exact martin_randall_real_ineq (l2Inner_self_nonneg hπ_prob.nonneg u)
      (l2Inner_self_nonneg hπ_prob.nonneg v) (spectralGap_nonneg hP_bar)
      (spectralGap_le_two hP_bar hrev_bar hπ_bar_prob hπ_bar_pos) hγ_res_nn hγ_res_le2 hB2_u
      (by linarith [hBp_nn u, hBp_uu]) hB1_v hB2_v_nn (by linarith [hBp_nn v, hBp_vv]) hcs_B2
      (by rwa [hBp_uv, neg_sq, hBp_uu, hBp_vv] at hcs_Bp)
end DisjointDecomposition

/-! ### 6. Concrete `Fin 4` witnesses: hypercube product walk and 4-path sharpness -/

section FinFourWitnesses
/-- Two-block partition of `Fin 4` into `{0, 1}` (block `0`) and `{2, 3}` (block `1`). -/
def halfBlockFinFour (x : Fin 4) : Fin 2 := if x.val < 2 then 0 else 1

private lemma surjective_halfBlockFinFour : Function.Surjective halfBlockFinFour := fun i ↦ by
  fin_cases i <;> [exact ⟨0, by decide⟩; exact ⟨2, by decide⟩]

private lemma isProbDist_unifFinFour : IsProbDist (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) :=
  ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_four]⟩

private lemma card_fiber_halfBlockFinFour (i : Fin 2) :
    Fintype.card {x : Fin 4 // halfBlockFinFour x = i} = 2 := by
  rw [Fintype.card_subtype]; fin_cases i <;> decide

private lemma blockMass_halfBlockFinFour (i : Fin 2) :
    blockMass (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) halfBlockFinFour i = 1 / 2 := by
  rw [blockMass_def, Fin.sum_univ_four]; fin_cases i <;> norm_num [halfBlockFinFour]

private lemma spectralGap_restrictChain_halfBlockFinFour {P : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : IsStochasticMatrix P) :
    (restrictChain halfBlockFinFour P 0).spectralGap = P 0 1 + P 1 0 ∧
      (restrictChain halfBlockFinFour P 1).spectralGap = P 2 3 + P 3 2 := by
  refine ⟨?_, ?_⟩
  · let x₀ : {x : Fin 4 // halfBlockFinFour x = 0} := ⟨0, by decide⟩
    let x₁ : {x : Fin 4 // halfBlockFinFour x = 0} := ⟨1, by decide⟩
    have hne : x₀ ≠ x₁ := by decide
    rw [spectralGap_two_state (isStochasticMatrix_restrictChain hP halfBlockFinFour 0)
      (card_fiber_halfBlockFinFour 0) hne, restrictChain_apply_of_ne _ _ _ hne,
      restrictChain_apply_of_ne _ _ _ hne.symm]
  · let x₀ : {x : Fin 4 // halfBlockFinFour x = 1} := ⟨2, by decide⟩
    let x₁ : {x : Fin 4 // halfBlockFinFour x = 1} := ⟨3, by decide⟩
    have hne : x₀ ≠ x₁ := by decide
    rw [spectralGap_two_state (isStochasticMatrix_restrictChain hP halfBlockFinFour 1)
      (card_fiber_halfBlockFinFour 1) hne, restrictChain_apply_of_ne _ _ _ hne,
      restrictChain_apply_of_ne _ _ _ hne.symm]

/-- Nearest-neighbor random walk on the two-dimensional hypercube $Q_2$ indexed by `Fin 4`
($0 \sim 1, 2$ and $3 \sim 1, 2$, each with probability $1/2$). -/
noncomputable def hypercubeFinFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun x y ↦
    if (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ (y = 0 ∨ y = 3)) ∨
        (x = 2 ∧ (y = 0 ∨ y = 3)) ∨ (x = 3 ∧ (y = 1 ∨ y = 2)) then (1 / 2 : ℝ) else 0

@[simp, grind =] lemma hypercubeFinFour_apply (x y : Fin 4) :
    hypercubeFinFour x y =
      if (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ (y = 0 ∨ y = 3)) ∨
          (x = 2 ∧ (y = 0 ∨ y = 3)) ∨ (x = 3 ∧ (y = 1 ∨ y = 2)) then (1 / 2 : ℝ) else 0 := rfl

lemma isStochasticMatrix_hypercubeFinFour : IsStochasticMatrix hypercubeFinFour := by
  refine ⟨fun x y ↦ by rw [hypercubeFinFour_apply]; split_ifs <;> norm_num, fun x ↦ ?_⟩
  rw [Fin.sum_univ_four]; fin_cases x <;> norm_num [hypercubeFinFour_apply]

lemma isReversibleMeasure_hypercubeFinFour :
    IsReversibleMeasure hypercubeFinFour (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) := fun x y ↦ by
  fin_cases x <;> fin_cases y <;> norm_num [hypercubeFinFour_apply]

/-- Concrete `Fin 4` hypercube witness: the projection chain, both block restriction chains, and
`hypercubeFinFour` itself all have exact spectral gap $1$, instantiating $\frac{1}{2} \cdot 1 \cdot
1 \le 1$. -/
theorem spectralGap_hypercubeFinFour :
    (projChain (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) halfBlockFinFour hypercubeFinFour).spectralGap = 1 ∧
      (∀ i : Fin 2, (restrictChain halfBlockFinFour hypercubeFinFour i).spectralGap = 1) ∧
      hypercubeFinFour.spectralGap = 1 := by
  have hP := isStochasticMatrix_hypercubeFinFour
  have hrev := isReversibleMeasure_hypercubeFinFour
  have hπ₄ : ∀ _x : Fin 4, 0 < (1 / 4 : ℝ) := fun _ ↦ by norm_num
  have hbar : (projChain (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) halfBlockFinFour
      hypercubeFinFour).spectralGap = 1 := by
    rw [spectralGap_two_state (isStochasticMatrix_projChain hP hπ₄ surjective_halfBlockFinFour)
      (by simp) (by decide : (0 : Fin 2) ≠ 1)]
    simp only [projChain_apply, blockMass_halfBlockFinFour, Fin.sum_univ_four]
    norm_num [halfBlockFinFour, hypercubeFinFour_apply]
  obtain ⟨hr0, hr1⟩ := spectralGap_restrictChain_halfBlockFinFour hP
  have hres (i : Fin 2) : (restrictChain halfBlockFinFour hypercubeFinFour i).spectralGap = 1 := by
    fin_cases i
    · change (restrictChain halfBlockFinFour hypercubeFinFour 0).spectralGap = 1
      rw [hr0]; norm_num [hypercubeFinFour_apply]
    · change (restrictChain halfBlockFinFour hypercubeFinFour 1).spectralGap = 1
      rw [hr1]; norm_num [hypercubeFinFour_apply]
  refine ⟨hbar, hres, le_antisymm ((spectralGap_le_spectralGap_projChain hP hrev
      isProbDist_unifFinFour hπ₄ surjective_halfBlockFinFour).trans_eq hbar) ?_⟩
  rw [le_spectralGap_iff_forall_mul_l2Var_le hP hrev isProbDist_unifFinFour hπ₄]
  intro f
  rw [dirichletEnergy_eq_half_sum_sq_sub hP (hrev.isStationaryMeasure hP), l2Var_def,
    l2Inner_def, l2Inner_def]
  simp only [Fin.sum_univ_four, hypercubeFinFour_apply]; norm_num
  nlinarith [sq_nonneg (f 0 + f 3 - f 1 - f 2)]

/-- Parameterized symmetric 4-path transition matrix on `Fin 4` with within-block weight $1 - p$ on
$\{0, 1\}$ and $\{2, 3\}$ and bridge weight $p$ across $(1, 2)$. -/
noncomputable def bottleneckPathFinFour (p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun x y ↦
    if (x = 0 ∧ y = 0) ∨ (x = 3 ∧ y = 3) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then p
    else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 1 - p
    else 0

@[simp, grind =] lemma bottleneckPathFinFour_apply (p : ℝ) (x y : Fin 4) :
    bottleneckPathFinFour p x y =
      if (x = 0 ∧ y = 0) ∨ (x = 3 ∧ y = 3) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) then p
      else if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then 1 - p
      else 0 := rfl

lemma isStochasticMatrix_bottleneckPathFinFour {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStochasticMatrix (bottleneckPathFinFour p) := by
  refine ⟨fun x y ↦ by rw [bottleneckPathFinFour_apply]; split_ifs <;> linarith, fun x ↦ ?_⟩
  rw [Fin.sum_univ_four]; fin_cases x <;> simp [bottleneckPathFinFour_apply]

lemma isReversibleMeasure_bottleneckPathFinFour (p : ℝ) :
    IsReversibleMeasure (bottleneckPathFinFour p) (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) := fun x y ↦ by
  fin_cases x <;> fin_cases y <;> simp [bottleneckPathFinFour_apply]

/-- Asymptotic sharpness of the factor $1 / 2$ in Martin–Randall's disjoint decomposition theorem:
for every constant $c > 1 / 2$, there exists a reversible row-stochastic matrix $P$ on `Fin 4`
satisfying $\gamma(P) < c\,\gamma(\overline{P})\,\min_{i \in \mathrm{Fin}\,2} \gamma(P_i)$. -/
theorem exists_finFour_spectralGap_lt_mul {c : ℝ} (hc : 1 / 2 < c) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℝ,
      IsStochasticMatrix P ∧
        IsReversibleMeasure P (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) ∧
        P.spectralGap <
          c * (projChain (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) halfBlockFinFour P).spectralGap *
            (univ.inf' univ_nonempty fun i ↦ (restrictChain halfBlockFinFour P i).spectralGap) := by
  set p : ℝ := min (1 / 2) ((2 * c - 1) / (4 * c))
  have hc_pos : 0 < c := by linarith
  have hp_pos : 0 < p := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hp_bound : p ≤ (2 * c - 1) / (4 * c) := min_le_right _ _
  set P := bottleneckPathFinFour p
  have hP : IsStochasticMatrix P :=
    isStochasticMatrix_bottleneckPathFinFour hp_pos.le ((min_le_left _ _).trans (by norm_num))
  have hrev : IsReversibleMeasure P (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) :=
    isReversibleMeasure_bottleneckPathFinFour p
  have hπ₄ : ∀ _x : Fin 4, 0 < (1 / 4 : ℝ) := fun _ ↦ by norm_num
  have hbar : (projChain (fun _ : Fin 4 ↦ (1 / 4 : ℝ)) halfBlockFinFour P).spectralGap = p := by
    rw [spectralGap_two_state (isStochasticMatrix_projChain hP hπ₄ surjective_halfBlockFinFour)
      (by simp) (by decide : (0 : Fin 2) ≠ 1)]
    simp only [projChain_apply, blockMass_halfBlockFinFour, Fin.sum_univ_four]
    dsimp only [P, halfBlockFinFour]; simp only [bottleneckPathFinFour_apply]; norm_num; ring
  obtain ⟨hr0, hr1⟩ := spectralGap_restrictChain_halfBlockFinFour hP
  have hres (i : Fin 2) : (restrictChain halfBlockFinFour P i).spectralGap = 2 * (1 - p) := by
    fin_cases i
    · change (restrictChain halfBlockFinFour P 0).spectralGap = 2 * (1 - p)
      rw [hr0]; dsimp only [P]; simp only [bottleneckPathFinFour_apply]; norm_num; ring
    · change (restrictChain halfBlockFinFour P 1).spectralGap = 2 * (1 - p)
      rw [hr1]; dsimp only [P]; simp only [bottleneckPathFinFour_apply]; norm_num; ring
  have hgap_le : P.spectralGap ≤ p := (spectralGap_le_spectralGap_projChain hP hrev
    isProbDist_unifFinFour hπ₄ surjective_halfBlockFinFour).trans_eq hbar
  refine ⟨P, hP, hrev, ?_⟩
  rw [hbar, show (univ.inf' univ_nonempty fun i ↦ (restrictChain halfBlockFinFour P i).spectralGap)
    = 2 * (1 - p) by simp_rw [hres, inf'_const]]
  have hcp : 4 * c * p ≤ 2 * c - 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * c)).mp hp_bound; linarith
  nlinarith [mul_lt_mul_of_pos_left (show 1 < 2 * c * (1 - p) by linarith) hp_pos]
end FinFourWitnesses
end ProbabilityTheory
