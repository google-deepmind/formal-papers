module

public import PaperLib.Analysis.DiscreteFractional.CesaroKernel
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Causal Discrete Convolution, Cesàro Fractional Sums, and Caputo Fractional Differences

Develops the causal discrete fractional calculus on sequences `f : ℕ → E` taking values in any
real module `E` (and any real vector space with negation for differences):

* `DiscreteFractional.discreteConv`: causal discrete convolution
  $(k * f)(n) = \sum_{j=0}^{n} k(n - j) \bullet f(j)$ with bilinearity, prefix congruence,
  Kronecker-delta identity, associativity, and scalar commutativity.
* `DiscreteFractional.cesaroFracSum`: Cesàro discrete fractional sum of arbitrary real order
  $\nu \in \mathbb{R}$,
  $$(I^\nu f)(n) = \sum_{j=0}^{n} k^\nu(n - j) \bullet f(j),$$
  satisfying the exact semigroup law $I^\alpha(I^\beta f) = I^{\alpha + \beta} f$ for all
  $\alpha, \beta \in \mathbb{R}$, unconditional two-sided invertibility $I^{-\nu} \circ I^\nu =
  \mathrm{id} = I^\nu \circ I^{-\nu}$, Gamma-quotient reduction away from nonpositive integer
  poles, and continuous dependence on $\nu$ in topological vector spaces.
* `DiscreteFractional.caputoFracDiff`: left Caputo discrete fractional difference of real order
  $\nu \in \mathbb{R}$,
  $$(\Delta_C^\nu x)(n) = \bigl(I^{1 - \nu} (\Delta x)\bigr)(n)
    = \sum_{j=0}^{n} k^{1 - \nu}(n - j) \bullet (x(j + 1) - x(j)),$$
  annihilating constants, reducing to the forward difference $\Delta x(n)$ at $\nu = 1$, to the
  telescoping increment $x(n + 1) - x(0)$ at $\nu = 0$, and to the classical Gamma-quotient formula
  for $\nu < 1$.
* `DiscreteFractional.shiftedFracSum`: the shifted Volterra sum $(J^\nu f)(0) = 0$,
  $(J^\nu f)(n + 1) = (I^\nu f)(n) = \sum_{j=1}^{n+1} k^\nu(n + 1 - j) \bullet f(j - 1)$, matching
  the Wu–Baleanu discrete fractional Volterra form, together with the forward-difference identity
  $\Delta(J^\nu f) = I^{\nu - 1} f$, the discrete fractional Fundamental Theorem of Calculus
  $J^\nu(\Delta_C^\nu x)(n) = x(n) - x(0)$, and the exact finite-horizon and global
  Caputo–Volterra equivalence theorems.

## Main declarations

* `DiscreteFractional.discreteConv`, `DiscreteFractional.discreteConv_def`,
  `DiscreteFractional.discreteConv_eq_sum_antidiagonal`, `DiscreteFractional.discreteConv_zero`,
  `DiscreteFractional.discreteConv_zero_kernel`, `DiscreteFractional.discreteConv_zero_fun`,
  `DiscreteFractional.discreteConv_add_right`, `DiscreteFractional.discreteConv_add_left`,
  `DiscreteFractional.discreteConv_smul_right`, `DiscreteFractional.discreteConv_smul_left`,
  `DiscreteFractional.discreteConv_congr`, `DiscreteFractional.discreteConv_delta`,
  `DiscreteFractional.discreteConv_assoc`, `DiscreteFractional.discreteConv_comm_scalar`.
* `DiscreteFractional.cesaroFracSum`, `DiscreteFractional.cesaroFracSum_def`,
  `DiscreteFractional.cesaroFracSum_eq_discreteConv`, `DiscreteFractional.cesaroFracSum_at_zero`,
  `DiscreteFractional.cesaroFracSum_zero_order`, `DiscreteFractional.cesaroFracSum_one_order`,
  `DiscreteFractional.cesaroFracSum_zero_fun`, `DiscreteFractional.cesaroFracSum_add`,
  `DiscreteFractional.cesaroFracSum_smul`, `DiscreteFractional.cesaroFracSum_sub`,
  `DiscreteFractional.cesaroFracSum_neg`, `DiscreteFractional.cesaroFracSum_congr`,
  `DiscreteFractional.cesaroFracSum_eq_gamma_sum`,
  `DiscreteFractional.cesaroFracSum_eq_gamma_sum_of_pos`,
  `DiscreteFractional.cesaroFracSum_cesaroFracSum`,
  `DiscreteFractional.cesaroFracSum_succ_order`,
  `DiscreteFractional.cesaroFracSum_neg_leftInverse`,
  `DiscreteFractional.cesaroFracSum_neg_rightInverse`,
  `DiscreteFractional.cesaroFracSum_injective`,
  `DiscreteFractional.continuous_cesaroFracSum`.
* `DiscreteFractional.caputoFracDiff`, `DiscreteFractional.caputoFracDiff_def`,
  `DiscreteFractional.caputoFracDiff_eq_sum`, `DiscreteFractional.caputoFracDiff_const`,
  `DiscreteFractional.caputoFracDiff_zero_fun`, `DiscreteFractional.caputoFracDiff_at_zero`,
  `DiscreteFractional.caputoFracDiff_one`, `DiscreteFractional.caputoFracDiff_zero_order`,
  `DiscreteFractional.caputoFracDiff_add`, `DiscreteFractional.caputoFracDiff_sub`,
  `DiscreteFractional.caputoFracDiff_neg`, `DiscreteFractional.caputoFracDiff_smul`,
  `DiscreteFractional.caputoFracDiff_const_add`, `DiscreteFractional.caputoFracDiff_congr`,
  `DiscreteFractional.caputoFracDiff_eq_gamma_sum`,
  `DiscreteFractional.caputoFracDiff_eq_gamma_sum_of_lt_one`,
  `DiscreteFractional.continuous_caputoFracDiff`.
* `DiscreteFractional.shiftedFracSum`, `DiscreteFractional.shiftedFracSum_zero`,
  `DiscreteFractional.shiftedFracSum_succ`, `DiscreteFractional.shiftedFracSum_one`,
  `DiscreteFractional.shiftedFracSum_one_order`,
  `DiscreteFractional.shiftedFracSum_eq_sum_Icc`,
  `DiscreteFractional.shiftedFracSum_eq_gamma_sum`,
  `DiscreteFractional.shiftedFracSum_eq_gamma_sum_of_pos`,
  `DiscreteFractional.shiftedFracSum_zero_fun`, `DiscreteFractional.shiftedFracSum_add`,
  `DiscreteFractional.shiftedFracSum_smul`, `DiscreteFractional.shiftedFracSum_sub`,
  `DiscreteFractional.shiftedFracSum_neg`, `DiscreteFractional.shiftedFracSum_congr`,
  `DiscreteFractional.fwdDiff_shiftedFracSum`,
  `DiscreteFractional.caputoFracDiff_shiftedFracSum`,
  `DiscreteFractional.shiftedFracSum_caputoFracDiff`,
  `DiscreteFractional.caputoFracDiff_eq_iff_lt`,
  `DiscreteFractional.caputoFracDiff_eq_iff`,
  `DiscreteFractional.continuous_shiftedFracSum`.
* `DiscreteFractional.caputoFracDiff_natCast`,
  `DiscreteFractional.caputoFracDiff_half_sq_one`,
  `DiscreteFractional.caputoFracDiff_zero_sq_two`,
  `DiscreteFractional.shiftedFracSum_half_const_two`,
  `DiscreteFractional.caputoFracDiff_half_const_solution_witness`,
  `DiscreteFractional.gamma_caputo_at_one_ne_caputoFracDiff`:
  explicit evaluations, Volterra solution witness, and $\nu = 1$ pole-contrast witness.

## References

* J. Alberto Conejero, Òscar Garibo-i-Orts, Carlos Lizama, *Recovering discrete delayed
  fractional equations from trajectories*, arXiv:2309.03830 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Finset

namespace DiscreteFractional

/-! ### Causal Discrete Convolution -/

section DiscreteConvMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Causal discrete convolution `(k * f)(n) = ∑ j ∈ Finset.range (n + 1), k (n - j) • f j`
of a scalar kernel `k : ℕ → ℝ` with a sequence `f : ℕ → E` in a real module `E`. -/
def discreteConv (k : ℕ → ℝ) (f : ℕ → E) (n : ℕ) : E :=
  ∑ j ∈ Finset.range (n + 1), k (n - j) • f j

/-- Definitional unfolding of `DiscreteFractional.discreteConv`. -/
theorem discreteConv_def (k : ℕ → ℝ) (f : ℕ → E) (n : ℕ) :
    discreteConv k f n = ∑ j ∈ Finset.range (n + 1), k (n - j) • f j := by
  rfl

/-- Antidiagonal representation of `DiscreteFractional.discreteConv`:
`discreteConv k f n = ∑ ij ∈ Finset.antidiagonal n, k ij.1 • f ij.2`. -/
theorem discreteConv_eq_sum_antidiagonal (k : ℕ → ℝ) (f : ℕ → E) (n : ℕ) :
    discreteConv k f n = ∑ ij ∈ Finset.antidiagonal n, k ij.1 • f ij.2 := by
  rw [discreteConv_def,
    ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ k y • f x),
    ← Finset.Nat.sum_antidiagonal_swap]
  rfl

/-- Evaluation of causal discrete convolution at index `n = 0`. -/
@[simp, grind =] theorem discreteConv_zero (k : ℕ → ℝ) (f : ℕ → E) :
    discreteConv k f 0 = k 0 • f 0 := by
  simp [discreteConv_def]

/-- Causal discrete convolution with the zero kernel vanishes identically. -/
@[simp, grind =] theorem discreteConv_zero_kernel (f : ℕ → E) (n : ℕ) :
    discreteConv 0 f n = 0 := by
  simp [discreteConv_def]

/-- Causal discrete convolution with the zero sequence vanishes identically. -/
@[simp, grind =] theorem discreteConv_zero_fun (k : ℕ → ℝ) (n : ℕ) :
    discreteConv k (0 : ℕ → E) n = 0 := by
  simp [discreteConv_def]

/-- Right additivity of causal discrete convolution. -/
theorem discreteConv_add_right (k : ℕ → ℝ) (f g : ℕ → E) (n : ℕ) :
    discreteConv k (f + g) n = discreteConv k f n + discreteConv k g n := by
  simp [discreteConv_def, smul_add, Finset.sum_add_distrib]

/-- Left additivity of causal discrete convolution in the scalar kernel. -/
theorem discreteConv_add_left (k₁ k₂ : ℕ → ℝ) (f : ℕ → E) (n : ℕ) :
    discreteConv (k₁ + k₂) f n = discreteConv k₁ f n + discreteConv k₂ f n := by
  simp [discreteConv_def, add_smul, Finset.sum_add_distrib]

/-- Right scalar homogeneity of causal discrete convolution. -/
theorem discreteConv_smul_right (k : ℕ → ℝ) (c : ℝ) (f : ℕ → E) (n : ℕ) :
    discreteConv k (c • f) n = c • discreteConv k f n := by
  simp only [discreteConv_def, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

/-- Left scalar homogeneity of causal discrete convolution. -/
theorem discreteConv_smul_left (c : ℝ) (k : ℕ → ℝ) (f : ℕ → E) (n : ℕ) :
    discreteConv (c • k) f n = c • discreteConv k f n := by
  simp only [discreteConv_def, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_smul _ _ _

/-- Causal prefix congruence for `DiscreteFractional.discreteConv`: `discreteConv k f n` depends
only on the values of `k` and `f` on `{0, ..., n}`. -/
theorem discreteConv_congr {k₁ k₂ : ℕ → ℝ} {f₁ f₂ : ℕ → E} {n : ℕ}
    (hk : ∀ j ≤ n, k₁ j = k₂ j) (hf : ∀ j ≤ n, f₁ j = f₂ j) :
    discreteConv k₁ f₁ n = discreteConv k₂ f₂ n := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hk (n - j) (Nat.sub_le n j), hf j hjle]

/-- Identity property of the Kronecker delta kernel `j ↦ if j = 0 then 1 else 0` under causal
discrete convolution. -/
@[simp, grind =] theorem discreteConv_delta (f : ℕ → E) (n : ℕ) :
    discreteConv (fun j ↦ if j = 0 then (1 : ℝ) else 0) f n = f n := by
  rw [discreteConv_def, Finset.sum_range_succ]
  have hzero : ∑ j ∈ Finset.range n, (if n - j = 0 then (1 : ℝ) else 0) • f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hlt : j < n := Finset.mem_range.mp hj
      simp [Nat.sub_ne_zero_of_lt hlt]
  rw [hzero, zero_add]
  simp

/-- Associativity of causal discrete convolution for scalar kernels `k₁, k₂ : ℕ → ℝ` and
vector sequence `f : ℕ → E`:
`discreteConv k₁ (discreteConv k₂ f) n = discreteConv (discreteConv k₁ k₂) f n`. -/
theorem discreteConv_assoc (k₁ k₂ : ℕ → ℝ) (f : ℕ → E) (n : ℕ) :
    discreteConv k₁ (discreteConv k₂ f) n = discreteConv (discreteConv k₁ k₂) f n := by
  simp only [discreteConv_def, Finset.smul_sum, smul_eq_mul, Finset.sum_smul]
  have hL :
      (∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1), k₁ (n - m) • (k₂ (m - j) • f j)) =
        ∑ p ∈ (Finset.range (n + 1)).sigma (fun m ↦ Finset.range (m + 1)),
          (k₁ (n - p.1) * k₂ (p.1 - p.2)) • f p.2 := by
    simp_rw [smul_smul]
    rw [Finset.sum_sigma']
  have hR :
      (∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - j + 1),
          (k₁ (n - j - i) * k₂ i) • f j) =
        ∑ q ∈ (Finset.range (n + 1)).sigma (fun j ↦ Finset.range (n - j + 1)),
          (k₁ (n - q.1 - q.2) * k₂ q.2) • f q.1 := by
    rw [Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) (fun q _ ↦ ⟨q.1 + q.2, q.1⟩)
    (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp only; omega) (by simp)
  · exact Sigma.ext rfl (by simp)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : n - p.1 = n - p.2 - (p.1 - p.2) := by omega
    rw [hsub]

/-- Commutativity of scalar causal discrete convolution
`discreteConv k₁ k₂ n = discreteConv k₂ k₁ n`. -/
theorem discreteConv_comm_scalar (k₁ k₂ : ℕ → ℝ) (n : ℕ) :
    discreteConv k₁ k₂ n = discreteConv k₂ k₁ n := by
  simp only [discreteConv_def, smul_eq_mul]
  rw [← Finset.sum_range_reflect (fun j ↦ k₁ (n - j) * k₂ j) (n + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hjle]
  rw [mul_comm]

end DiscreteConvMonoid

section DiscreteConvGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation linearity of causal discrete convolution in the sequence argument. -/
theorem discreteConv_neg_right (k : ℕ → ℝ) (f : ℕ → E) (n : ℕ) :
    discreteConv k (-f) n = -discreteConv k f n := by
  simp [discreteConv_def, Finset.sum_neg_distrib]

/-- Right subtraction linearity of causal discrete convolution. -/
theorem discreteConv_sub_right (k : ℕ → ℝ) (f g : ℕ → E) (n : ℕ) :
    discreteConv k (f - g) n = discreteConv k f n - discreteConv k g n := by
  simp [discreteConv_def, smul_sub, Finset.sum_sub_distrib]

end DiscreteConvGroup

/-! ### Cesàro Discrete Fractional Sum -/

section CesaroFracSumMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Cesàro discrete fractional sum of arbitrary real order `ν : ℝ`:
`(I^ν f)(n) = ∑ j ∈ Finset.range (n + 1), cesaroKernel ν (n - j) • f j`. -/
noncomputable def cesaroFracSum (ν : ℝ) (f : ℕ → E) (n : ℕ) : E :=
  discreteConv (cesaroKernel ν) f n

/-- Explicit sum representation of `DiscreteFractional.cesaroFracSum`. -/
theorem cesaroFracSum_def (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum ν f n = ∑ j ∈ Finset.range (n + 1), cesaroKernel ν (n - j) • f j := by
  rfl

/-- Bridge between `DiscreteFractional.cesaroFracSum` and `DiscreteFractional.discreteConv`. -/
theorem cesaroFracSum_eq_discreteConv (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum ν f n = discreteConv (cesaroKernel ν) f n := by
  rfl

/-- At `n = 0`, `cesaroFracSum ν f 0 = f 0` for every real order `ν`. -/
@[simp, grind =] theorem cesaroFracSum_at_zero (ν : ℝ) (f : ℕ → E) :
    cesaroFracSum ν f 0 = f 0 := by
  rw [cesaroFracSum_eq_discreteConv, discreteConv_zero, cesaroKernel_zero_right, one_smul]

/-- At order `ν = 0`, `cesaroFracSum 0` is the identity operator on sequences. -/
@[simp, grind =] theorem cesaroFracSum_zero_order (f : ℕ → E) (n : ℕ) :
    cesaroFracSum 0 f n = f n := by
  have hker : cesaroKernel 0 = fun j ↦ if j = 0 then (1 : ℝ) else 0 :=
    funext cesaroKernel_zero_left
  rw [cesaroFracSum_eq_discreteConv, hker, discreteConv_delta]

/-- At order `ν = 1`, `cesaroFracSum 1` is the cumulative partial sum `∑ j ≤ n, f j`. -/
@[simp, grind =] theorem cesaroFracSum_one_order (f : ℕ → E) (n : ℕ) :
    cesaroFracSum 1 f n = ∑ j ∈ Finset.range (n + 1), f j := by
  rw [cesaroFracSum_def]
  simp

/-- `cesaroFracSum` sends the zero sequence to zero. -/
@[simp, grind =] theorem cesaroFracSum_zero_fun (ν : ℝ) (n : ℕ) :
    cesaroFracSum ν (0 : ℕ → E) n = 0 := by
  rw [cesaroFracSum_eq_discreteConv, discreteConv_zero_fun]

/-- Additivity of `DiscreteFractional.cesaroFracSum`. -/
theorem cesaroFracSum_add (ν : ℝ) (f g : ℕ → E) (n : ℕ) :
    cesaroFracSum ν (f + g) n = cesaroFracSum ν f n + cesaroFracSum ν g n :=
  discreteConv_add_right (cesaroKernel ν) f g n

/-- Real scalar homogeneity of `DiscreteFractional.cesaroFracSum`. -/
theorem cesaroFracSum_smul (ν c : ℝ) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum ν (c • f) n = c • cesaroFracSum ν f n :=
  discreteConv_smul_right (cesaroKernel ν) c f n

/-- Causal prefix congruence for `DiscreteFractional.cesaroFracSum`: `cesaroFracSum ν f n`
depends only on `f j` for `j ≤ n`. -/
theorem cesaroFracSum_congr (ν : ℝ) {f₁ f₂ : ℕ → E} {n : ℕ}
    (hf : ∀ j ≤ n, f₁ j = f₂ j) :
    cesaroFracSum ν f₁ n = cesaroFracSum ν f₂ n :=
  discreteConv_congr (fun _ _ ↦ rfl) hf

/-- Exact Euler Gamma-quotient representation of `cesaroFracSum ν f n` whenever
`Real.Gamma ν ≠ 0`. -/
theorem cesaroFracSum_eq_gamma_sum {ν : ℝ} (hν : Real.Gamma ν ≠ 0) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum ν f n =
      (Real.Gamma ν)⁻¹ •
        ∑ j ∈ Finset.range (n + 1),
          (Real.Gamma (ν + (n - j : ℕ)) / Real.Gamma ((n - j : ℕ) + 1)) • f j := by
  rw [cesaroFracSum_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cesaroKernel_eq_gamma_div hν (n - j), smul_smul, div_eq_mul_inv, mul_inv]
  congr 1
  ring

/-- Positive-order Gamma-quotient representation of `cesaroFracSum ν f n` for `ν > 0`. -/
theorem cesaroFracSum_eq_gamma_sum_of_pos {ν : ℝ} (hν : 0 < ν) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum ν f n =
      (Real.Gamma ν)⁻¹ •
        ∑ j ∈ Finset.range (n + 1),
          (Real.Gamma (ν + (n - j : ℕ)) / Real.Gamma ((n - j : ℕ) + 1)) • f j :=
  cesaroFracSum_eq_gamma_sum (Real.Gamma_pos_of_pos hν).ne' f n

/-- **Discrete fractional semigroup law**: for all real orders `α, β : ℝ`,
`cesaroFracSum α (cesaroFracSum β f) n = cesaroFracSum (α + β) f n`. -/
theorem cesaroFracSum_cesaroFracSum (α β : ℝ) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum α (cesaroFracSum β f) n = cesaroFracSum (α + β) f n := by
  have hL : cesaroFracSum α (cesaroFracSum β f) n =
      discreteConv (cesaroKernel α) (discreteConv (cesaroKernel β) f) n := rfl
  rw [hL, discreteConv_assoc]
  refine discreteConv_congr (fun m _ ↦ ?_) (fun _ _ ↦ rfl)
  rw [discreteConv_def]
  simpa only [smul_eq_mul] using sum_range_cesaroKernel_mul α β m

/-- Order-shift recurrence `cesaroFracSum (ν + 1) f n = ∑ j ∈ Finset.range (n + 1),
cesaroFracSum ν f j`. -/
theorem cesaroFracSum_succ_order (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum (ν + 1) f n = ∑ j ∈ Finset.range (n + 1), cesaroFracSum ν f j := by
  rw [add_comm ν 1, ← cesaroFracSum_cesaroFracSum 1 ν f n, cesaroFracSum_one_order]

/-- Left inversion of `cesaroFracSum ν` by `cesaroFracSum (-ν)` for every `ν : ℝ`. -/
@[simp, grind =] theorem cesaroFracSum_neg_leftInverse (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum (-ν) (cesaroFracSum ν f) n = f n := by
  rw [cesaroFracSum_cesaroFracSum, neg_add_cancel, cesaroFracSum_zero_order]

/-- Right inversion of `cesaroFracSum ν` by `cesaroFracSum (-ν)` for every `ν : ℝ`. -/
@[simp, grind =] theorem cesaroFracSum_neg_rightInverse (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum ν (cesaroFracSum (-ν) f) n = f n := by
  rw [cesaroFracSum_cesaroFracSum, add_neg_cancel, cesaroFracSum_zero_order]

/-- For every real order `ν : ℝ`, `cesaroFracSum ν` is injective on `ℕ → E`. -/
theorem cesaroFracSum_injective (ν : ℝ) :
    Function.Injective (cesaroFracSum (E := E) ν) := by
  intro f g hfg
  ext n
  have h := congrArg (fun u ↦ cesaroFracSum (-ν) u n) hfg
  simpa using h

/-- Continuous dependence of `ν ↦ cesaroFracSum ν f n` in any real topological vector space. -/
theorem continuous_cesaroFracSum [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (f : ℕ → E) (n : ℕ) : Continuous (fun ν : ℝ ↦ cesaroFracSum ν f n) := by
  simp_rw [cesaroFracSum_def]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_cesaroKernel (n - j)).smul continuous_const

end CesaroFracSumMonoid

section CesaroFracSumGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation linearity of `DiscreteFractional.cesaroFracSum`. -/
theorem cesaroFracSum_neg (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    cesaroFracSum ν (-f) n = -cesaroFracSum ν f n :=
  discreteConv_neg_right (cesaroKernel ν) f n

/-- Subtraction linearity of `DiscreteFractional.cesaroFracSum`. -/
theorem cesaroFracSum_sub (ν : ℝ) (f g : ℕ → E) (n : ℕ) :
    cesaroFracSum ν (f - g) n = cesaroFracSum ν f n - cesaroFracSum ν g n :=
  discreteConv_sub_right (cesaroKernel ν) f g n

end CesaroFracSumGroup

/-! ### Left Caputo Discrete Fractional Difference -/

section CaputoFracDiff

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Left Caputo discrete fractional difference of real order `ν : ℝ`:
`caputoFracDiff ν x n = cesaroFracSum (1 - ν) (fwdDiff 1 x) n`.
For `ν < 1`, this equals `(Γ(1 - ν))⁻¹ • ∑ j = 0..n, (Γ(n - j + 1 - ν) / Γ(n - j + 1)) • Δx(j)`,
while at `ν = 1` it reduces cleanly to `fwdDiff 1 x n = x (n + 1) - x n`. -/
noncomputable def caputoFracDiff (ν : ℝ) (x : ℕ → E) (n : ℕ) : E :=
  cesaroFracSum (1 - ν) (fwdDiff 1 x) n

/-- Definitional unfolding of `DiscreteFractional.caputoFracDiff`. -/
theorem caputoFracDiff_def (ν : ℝ) (x : ℕ → E) (n : ℕ) :
    caputoFracDiff ν x n = cesaroFracSum (1 - ν) (fwdDiff 1 x) n := by
  rfl

/-- Explicit sum representation of `DiscreteFractional.caputoFracDiff`. -/
theorem caputoFracDiff_eq_sum (ν : ℝ) (x : ℕ → E) (n : ℕ) :
    caputoFracDiff ν x n =
      ∑ j ∈ Finset.range (n + 1), cesaroKernel (1 - ν) (n - j) • (x (j + 1) - x j) := by
  rw [caputoFracDiff_def, cesaroFracSum_def]
  rfl

/-- Constant sequences are annihilated by `DiscreteFractional.caputoFracDiff` for every order `ν`.
-/
@[simp] theorem caputoFracDiff_const (ν : ℝ) (c : E) (n : ℕ) :
    caputoFracDiff ν (fun _ ↦ c) n = 0 := by
  have hfwd : fwdDiff 1 (fun _ : ℕ ↦ c) = 0 := by
    ext j
    simp [fwdDiff]
  rw [caputoFracDiff_def, hfwd, cesaroFracSum_zero_fun]

/-- `DiscreteFractional.caputoFracDiff` annihilates the zero sequence. -/
@[simp, grind =] theorem caputoFracDiff_zero_fun (ν : ℝ) (n : ℕ) :
    caputoFracDiff ν (0 : ℕ → E) n = 0 := by
  change caputoFracDiff ν (fun _ ↦ (0 : E)) n = 0
  exact caputoFracDiff_const ν 0 n

/-- At `n = 0`, `caputoFracDiff ν x 0 = x 1 - x 0` independently of `ν`. -/
@[simp, grind =] theorem caputoFracDiff_at_zero (ν : ℝ) (x : ℕ → E) :
    caputoFracDiff ν x 0 = x 1 - x 0 := by
  rw [caputoFracDiff_def, cesaroFracSum_at_zero, fwdDiff]

/-- At order `ν = 1`, `caputoFracDiff 1` reduces to the unit forward difference `fwdDiff 1`. -/
@[simp, grind =] theorem caputoFracDiff_one (x : ℕ → E) (n : ℕ) :
    caputoFracDiff 1 x n = fwdDiff 1 x n := by
  rw [caputoFracDiff_def, sub_self, cesaroFracSum_zero_order]

/-- At order `ν = 0`, `caputoFracDiff 0 x n = x (n + 1) - x 0`. -/
@[simp, grind =] theorem caputoFracDiff_zero_order (x : ℕ → E) (n : ℕ) :
    caputoFracDiff 0 x n = x (n + 1) - x 0 := by
  rw [caputoFracDiff_def, sub_zero, cesaroFracSum_one_order]
  simpa only [fwdDiff] using Finset.sum_range_sub x (n + 1)

/-- Additivity of `DiscreteFractional.caputoFracDiff`. -/
theorem caputoFracDiff_add (ν : ℝ) (x y : ℕ → E) (n : ℕ) :
    caputoFracDiff ν (x + y) n = caputoFracDiff ν x n + caputoFracDiff ν y n := by
  rw [caputoFracDiff_def, fwdDiff_add, cesaroFracSum_add, ← caputoFracDiff_def,
    ← caputoFracDiff_def]

/-- Negation linearity of `DiscreteFractional.caputoFracDiff`. -/
theorem caputoFracDiff_neg (ν : ℝ) (x : ℕ → E) (n : ℕ) :
    caputoFracDiff ν (-x) n = -caputoFracDiff ν x n := by
  have hfwd : fwdDiff 1 (-x) = -fwdDiff 1 x := by
    ext j
    simp [fwdDiff, sub_eq_add_neg, add_comm]
  rw [caputoFracDiff_def, hfwd, cesaroFracSum_neg, ← caputoFracDiff_def]

/-- Subtraction linearity of `DiscreteFractional.caputoFracDiff`. -/
theorem caputoFracDiff_sub (ν : ℝ) (x y : ℕ → E) (n : ℕ) :
    caputoFracDiff ν (x - y) n = caputoFracDiff ν x n - caputoFracDiff ν y n := by
  rw [sub_eq_add_neg, caputoFracDiff_add, caputoFracDiff_neg, ← sub_eq_add_neg]

/-- Real scalar homogeneity of `DiscreteFractional.caputoFracDiff`. -/
theorem caputoFracDiff_smul (ν c : ℝ) (x : ℕ → E) (n : ℕ) :
    caputoFracDiff ν (c • x) n = c • caputoFracDiff ν x n := by
  rw [caputoFracDiff_def, fwdDiff_const_smul, cesaroFracSum_smul, ← caputoFracDiff_def]

/-- Invariance of `DiscreteFractional.caputoFracDiff` under adding a constant vector. -/
theorem caputoFracDiff_const_add (ν : ℝ) (c : E) (x : ℕ → E) (n : ℕ) :
    caputoFracDiff ν (fun j ↦ c + x j) n = caputoFracDiff ν x n := by
  have heq : (fun j ↦ c + x j) = (fun _ ↦ c) + x := rfl
  rw [heq, caputoFracDiff_add, caputoFracDiff_const, zero_add]

/-- Causal prefix congruence for `DiscreteFractional.caputoFracDiff`: `caputoFracDiff ν x n`
depends only on `x j` for `j ≤ n + 1`. -/
theorem caputoFracDiff_congr (ν : ℝ) {x₁ x₂ : ℕ → E} {n : ℕ}
    (hx : ∀ j ≤ n + 1, x₁ j = x₂ j) :
    caputoFracDiff ν x₁ n = caputoFracDiff ν x₂ n := by
  rw [caputoFracDiff_def, caputoFracDiff_def]
  refine cesaroFracSum_congr (1 - ν) fun j hj ↦ ?_
  simp only [fwdDiff, hx (j + 1) (Nat.add_le_add_right hj 1),
    hx j (Nat.le_trans hj (Nat.le_succ n))]

/-- Gamma-quotient representation of `caputoFracDiff ν x n` whenever `Real.Gamma (1 - ν) ≠ 0`. -/
theorem caputoFracDiff_eq_gamma_sum {ν : ℝ} (hν : Real.Gamma (1 - ν) ≠ 0) (x : ℕ → E) (n : ℕ) :
    caputoFracDiff ν x n =
      (Real.Gamma (1 - ν))⁻¹ •
        ∑ j ∈ Finset.range (n + 1),
          (Real.Gamma ((1 - ν) + (n - j : ℕ)) / Real.Gamma ((n - j : ℕ) + 1)) •
            fwdDiff 1 x j :=
  cesaroFracSum_eq_gamma_sum hν (fwdDiff 1 x) n

/-- Classical Gamma-quotient representation of `caputoFracDiff ν x n` for `ν < 1`. -/
theorem caputoFracDiff_eq_gamma_sum_of_lt_one {ν : ℝ} (hν : ν < 1) (x : ℕ → E) (n : ℕ) :
    caputoFracDiff ν x n =
      (Real.Gamma (1 - ν))⁻¹ •
        ∑ j ∈ Finset.range (n + 1),
          (Real.Gamma ((1 - ν) + (n - j : ℕ)) / Real.Gamma ((n - j : ℕ) + 1)) •
            fwdDiff 1 x j :=
  caputoFracDiff_eq_gamma_sum (Real.Gamma_pos_of_pos (sub_pos.mpr hν)).ne' x n

/-- Continuous dependence of `ν ↦ caputoFracDiff ν x n` in any real topological vector space. -/
theorem continuous_caputoFracDiff [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (x : ℕ → E) (n : ℕ) : Continuous (fun ν : ℝ ↦ caputoFracDiff ν x n) := by
  have h : (fun ν : ℝ ↦ caputoFracDiff ν x n) =
      (fun ν : ℝ ↦ cesaroFracSum ν (fwdDiff 1 x) n) ∘ (fun ν : ℝ ↦ 1 - ν) := rfl
  rw [h]
  exact (continuous_cesaroFracSum (fwdDiff 1 x) n).comp (continuous_const.sub continuous_id)

end CaputoFracDiff

/-! ### Shifted Volterra Sum and Caputo–Volterra Equivalence -/

section ShiftedFracSumMonoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Shifted discrete fractional Volterra sum matching discrete Caputo–Volterra equations:
`shiftedFracSum ν f 0 = 0` and `shiftedFracSum ν f (n + 1) = cesaroFracSum ν f n`. -/
noncomputable def shiftedFracSum (ν : ℝ) (f : ℕ → E) : ℕ → E
  | 0 => 0
  | n + 1 => cesaroFracSum ν f n

/-- At `n = 0`, `DiscreteFractional.shiftedFracSum` vanishes. -/
@[simp, grind =] theorem shiftedFracSum_zero (ν : ℝ) (f : ℕ → E) :
    shiftedFracSum ν f 0 = 0 := by
  rfl

/-- At `n + 1`, `shiftedFracSum ν f (n + 1) = cesaroFracSum ν f n`. -/
@[simp, grind =] theorem shiftedFracSum_succ (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    shiftedFracSum ν f (n + 1) = cesaroFracSum ν f n := by
  rfl

/-- At `n = 1`, `shiftedFracSum ν f 1 = f 0` for every real order `ν`. -/
theorem shiftedFracSum_one (ν : ℝ) (f : ℕ → E) :
    shiftedFracSum ν f 1 = f 0 := by
  simp

/-- At order `ν = 1`, `shiftedFracSum 1 f n = ∑ j ∈ Finset.range n, f j`. -/
@[simp, grind =] theorem shiftedFracSum_one_order (f : ℕ → E) (n : ℕ) :
    shiftedFracSum 1 f n = ∑ j ∈ Finset.range n, f j := by
  cases n with
  | zero => simp
  | succ n => simp

/-- Exact `Finset.Icc 1 n` formula for `DiscreteFractional.shiftedFracSum`:
`shiftedFracSum ν f n = ∑ j ∈ Finset.Icc 1 n, cesaroKernel ν (n - j) • f (j - 1)`. -/
theorem shiftedFracSum_eq_sum_Icc (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    shiftedFracSum ν f n =
      ∑ j ∈ Finset.Icc 1 n, cesaroKernel ν (n - j) • f (j - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [shiftedFracSum_succ, cesaroFracSum_def]
    refine Finset.sum_bij (fun j _ ↦ j + 1) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ?_) (fun j _ ↦ ?_)
    · simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

/-- Exact Euler–Wu–Baleanu Gamma-quotient formula for `shiftedFracSum ν f n` whenever
`Real.Gamma ν ≠ 0`:
`shiftedFracSum ν f n = (Γ(ν))⁻¹ • ∑ j ∈ Icc 1 n, (Γ(n - j + ν) / Γ(n - j + 1)) • f (j - 1)`. -/
theorem shiftedFracSum_eq_gamma_sum {ν : ℝ} (hν : Real.Gamma ν ≠ 0) (f : ℕ → E) (n : ℕ) :
    shiftedFracSum ν f n =
      (Real.Gamma ν)⁻¹ •
        ∑ j ∈ Finset.Icc 1 n,
          (Real.Gamma ((n : ℝ) - (j : ℝ) + ν) / Real.Gamma ((n : ℝ) - (j : ℝ) + 1)) •
            f (j - 1) := by
  rw [shiftedFracSum_eq_sum_Icc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub hjle
  rw [cesaroKernel_eq_gamma_div hν (n - j), hcast, add_comm ν ((n : ℝ) - (j : ℝ)),
    smul_smul, div_eq_mul_inv, mul_inv]
  congr 1
  ring

/-- Positive-order Wu–Baleanu Gamma-quotient formula for `shiftedFracSum ν f n` (`ν > 0`). -/
theorem shiftedFracSum_eq_gamma_sum_of_pos {ν : ℝ} (hν : 0 < ν) (f : ℕ → E) (n : ℕ) :
    shiftedFracSum ν f n =
      (Real.Gamma ν)⁻¹ •
        ∑ j ∈ Finset.Icc 1 n,
          (Real.Gamma ((n : ℝ) - (j : ℝ) + ν) / Real.Gamma ((n : ℝ) - (j : ℝ) + 1)) •
            f (j - 1) :=
  shiftedFracSum_eq_gamma_sum (Real.Gamma_pos_of_pos hν).ne' f n

/-- `DiscreteFractional.shiftedFracSum` vanishes on the zero sequence. -/
@[simp, grind =] theorem shiftedFracSum_zero_fun (ν : ℝ) (n : ℕ) :
    shiftedFracSum ν (0 : ℕ → E) n = 0 := by
  cases n with
  | zero => simp
  | succ n => simp

/-- Additivity of `DiscreteFractional.shiftedFracSum`. -/
theorem shiftedFracSum_add (ν : ℝ) (f g : ℕ → E) (n : ℕ) :
    shiftedFracSum ν (f + g) n = shiftedFracSum ν f n + shiftedFracSum ν g n := by
  cases n with
  | zero => simp
  | succ n => exact cesaroFracSum_add ν f g n

/-- Real scalar homogeneity of `DiscreteFractional.shiftedFracSum`. -/
theorem shiftedFracSum_smul (ν c : ℝ) (f : ℕ → E) (n : ℕ) :
    shiftedFracSum ν (c • f) n = c • shiftedFracSum ν f n := by
  cases n with
  | zero => simp
  | succ n => exact cesaroFracSum_smul ν c f n

/-- Strict causal prefix congruence for `DiscreteFractional.shiftedFracSum`:
`shiftedFracSum ν f n` depends only on `f j` for `j < n`. -/
theorem shiftedFracSum_congr (ν : ℝ) {f₁ f₂ : ℕ → E} {n : ℕ}
    (hf : ∀ j < n, f₁ j = f₂ j) :
    shiftedFracSum ν f₁ n = shiftedFracSum ν f₂ n := by
  cases n with
  | zero => simp
  | succ n =>
    exact cesaroFracSum_congr ν fun j hj ↦ hf j (Nat.lt_succ_of_le hj)

/-- Continuous dependence of `ν ↦ shiftedFracSum ν f n` in any real topological vector space. -/
theorem continuous_shiftedFracSum [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (f : ℕ → E) (n : ℕ) : Continuous (fun ν : ℝ ↦ shiftedFracSum ν f n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_cesaroFracSum f n

end ShiftedFracSumMonoid

section CaputoVolterraEquiv

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Negation linearity of `DiscreteFractional.shiftedFracSum`. -/
theorem shiftedFracSum_neg (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    shiftedFracSum ν (-f) n = -shiftedFracSum ν f n := by
  cases n with
  | zero => simp
  | succ n => exact cesaroFracSum_neg ν f n

/-- Subtraction linearity of `DiscreteFractional.shiftedFracSum`. -/
theorem shiftedFracSum_sub (ν : ℝ) (f g : ℕ → E) (n : ℕ) :
    shiftedFracSum ν (f - g) n = shiftedFracSum ν f n - shiftedFracSum ν g n := by
  cases n with
  | zero => simp
  | succ n => exact cesaroFracSum_sub ν f g n

/-- Fundamental forward-difference identity for the shifted Volterra sum, valid for all
`ν : ℝ` and all `n : ℕ`:
`fwdDiff 1 (shiftedFracSum ν f) n = cesaroFracSum (ν - 1) f n`. -/
theorem fwdDiff_shiftedFracSum (ν : ℝ) (f : ℕ → E) (n : ℕ) :
    fwdDiff 1 (shiftedFracSum ν f) n = cesaroFracSum (ν - 1) f n := by
  cases n with
  | zero =>
    simp [fwdDiff]
  | succ k =>
    have hsum : ∀ m : ℕ,
        cesaroFracSum ν f m = ∑ j ∈ Finset.range (m + 1), cesaroFracSum (ν - 1) f j := by
      intro m
      rw [← cesaroFracSum_one_order (cesaroFracSum (ν - 1) f) m,
        cesaroFracSum_cesaroFracSum, add_sub_cancel]
    rw [fwdDiff, shiftedFracSum_succ, shiftedFracSum_succ, hsum (k + 1), hsum k,
      Finset.sum_range_succ, add_sub_cancel_left]

/-- Exact right-inverse (Caputo-of-Volterra) identity for every `ν : ℝ`:
`caputoFracDiff ν (fun m ↦ c + shiftedFracSum ν f m) n = f n`. -/
theorem caputoFracDiff_shiftedFracSum (ν : ℝ) (c : E) (f : ℕ → E) (n : ℕ) :
    caputoFracDiff ν (fun m ↦ c + shiftedFracSum ν f m) n = f n := by
  rw [caputoFracDiff_const_add, caputoFracDiff_def]
  have hfwd : fwdDiff 1 (shiftedFracSum ν f) = cesaroFracSum (ν - 1) f :=
    funext (fwdDiff_shiftedFracSum ν f)
  rw [hfwd, cesaroFracSum_cesaroFracSum, show (1 - ν) + (ν - 1) = 0 by ring,
    cesaroFracSum_zero_order]

omit [Module ℝ E] in
private lemma eq_add_of_fwdDiff_eq_lt {x y : ℕ → E} {N : ℕ}
    (hdiff : ∀ k < N, fwdDiff 1 x k = fwdDiff 1 y k) :
    ∀ n ≤ N, x n - x 0 = y n - y 0 := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := hdiff n (Nat.lt_of_succ_le hn)
    simp only [fwdDiff] at hstep
    have ihn := ih (Nat.le_of_succ_le hn)
    calc
      x (n + 1) - x 0 = (x (n + 1) - x n) + (x n - x 0) := by abel
      _ = (y (n + 1) - y n) + (y n - y 0) := by rw [hstep, ihn]
      _ = y (n + 1) - y 0 := by abel

/-- **Finite-horizon Caputo–Volterra prefix equivalence**: for any `ν : ℝ` and horizon `N : ℕ`,
`caputoFracDiff ν x k = f k` for all `k < N` if and only if
`x n = x 0 + shiftedFracSum ν f n` for all `n ≤ N`. -/
theorem caputoFracDiff_eq_iff_lt (ν : ℝ) (x f : ℕ → E) (N : ℕ) :
    (∀ k < N, caputoFracDiff ν x k = f k) ↔
      (∀ n ≤ N, x n = x 0 + shiftedFracSum ν f n) := by
  constructor
  · intro hcap n hn
    have hdiff : ∀ k < N, fwdDiff 1 x k = fwdDiff 1 (shiftedFracSum ν f) k := by
      intro k hk
      have hcap_fun : caputoFracDiff ν x = cesaroFracSum (1 - ν) (fwdDiff 1 x) :=
        funext (caputoFracDiff_def ν x)
      have hinv : cesaroFracSum (ν - 1) (caputoFracDiff ν x) k = fwdDiff 1 x k := by
        rw [hcap_fun, cesaroFracSum_cesaroFracSum, show (ν - 1) + (1 - ν) = 0 by ring,
          cesaroFracSum_zero_order]
      have hcongr : cesaroFracSum (ν - 1) (caputoFracDiff ν x) k = cesaroFracSum (ν - 1) f k :=
        cesaroFracSum_congr (ν - 1) fun j hj ↦ hcap j (Nat.lt_of_le_of_lt hj hk)
      rw [← hinv, hcongr, fwdDiff_shiftedFracSum]
    have hsub := eq_add_of_fwdDiff_eq_lt hdiff n hn
    rw [shiftedFracSum_zero, sub_zero] at hsub
    exact eq_add_of_sub_eq' hsub
  · intro hvol k hk
    have hcongr := caputoFracDiff_congr ν (x₁ := x) (x₂ := fun m ↦ x 0 + shiftedFracSum ν f m)
      (n := k) fun j hj ↦ hvol j (Nat.le_trans hj hk)
    rw [hcongr, caputoFracDiff_shiftedFracSum]

/-- **Discrete fractional Fundamental Theorem of Calculus**:
`shiftedFracSum ν (caputoFracDiff ν x) n = x n - x 0` for all `ν : ℝ` and `n : ℕ`. -/
theorem shiftedFracSum_caputoFracDiff (ν : ℝ) (x : ℕ → E) (n : ℕ) :
    shiftedFracSum ν (caputoFracDiff ν x) n = x n - x 0 := by
  have hvol := (caputoFracDiff_eq_iff_lt ν x (caputoFracDiff ν x) n).mp (fun _ _ ↦ rfl) n le_rfl
  exact eq_sub_iff_add_eq'.mpr hvol.symm

/-- **Global Caputo–Volterra equivalence**: for every `ν : ℝ`,
`caputoFracDiff ν x = f` everywhere if and only if `x n = x 0 + shiftedFracSum ν f n`
for every `n : ℕ`. -/
theorem caputoFracDiff_eq_iff (ν : ℝ) (x f : ℕ → E) :
    (∀ k, caputoFracDiff ν x k = f k) ↔ (∀ n, x n = x 0 + shiftedFracSum ν f n) := by
  constructor
  · intro h n
    exact (caputoFracDiff_eq_iff_lt ν x f n).mp (fun k _ ↦ h k) n le_rfl
  · intro h k
    exact (caputoFracDiff_eq_iff_lt ν x f (k + 1)).mpr (fun n _ ↦ h n) k (Nat.lt_succ_self k)

end CaputoVolterraEquiv

/-! ### Explicit Evaluations, Solution Witness, and Gamma-Pole Contrast -/

/-- Exact evaluation of `caputoFracDiff ν` on the linear sequence `k ↦ (k : ℝ)`:
`caputoFracDiff ν (fun k ↦ (k : ℝ)) n = cesaroKernel (2 - ν) n`. -/
theorem caputoFracDiff_natCast (ν : ℝ) (n : ℕ) :
    caputoFracDiff ν (fun k : ℕ ↦ (k : ℝ)) n = cesaroKernel (2 - ν) n := by
  have hfwd : fwdDiff 1 (fun k : ℕ ↦ (k : ℝ)) = 1 := by
    ext k
    simp [fwdDiff]
  rw [caputoFracDiff_def, hfwd, cesaroFracSum_def,
    show (2 : ℝ) - ν = (1 - ν) + 1 by ring, cesaroKernel_succ_left,
    ← Finset.sum_range_reflect (fun j ↦ cesaroKernel (1 - ν) j) (n + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.add_sub_cancel, Pi.one_apply, smul_eq_mul, mul_one]

/-- Concrete half-order Caputo fractional difference evaluation on `k ↦ (k : ℝ) ^ 2` at `n = 1`:
`caputoFracDiff (1 / 2) (fun k : ℕ ↦ (k : ℝ) ^ 2) 1 = 7 / 2`. -/
theorem caputoFracDiff_half_sq_one :
    caputoFracDiff (1 / 2) (fun k : ℕ ↦ (k : ℝ) ^ 2) 1 = 7 / 2 := by
  rw [caputoFracDiff_eq_sum, Finset.sum_range_succ, Finset.sum_range_one]
  have hk1 : cesaroKernel (1 - 1 / 2 : ℝ) 1 = 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, cesaroKernel_one_right]
  have hk0 : cesaroKernel (1 - 1 / 2 : ℝ) 0 = 1 := cesaroKernel_zero_right _
  simp only [Nat.sub_zero, Nat.sub_self, smul_eq_mul]
  rw [hk1, hk0]
  norm_num

/-- Order-zero Caputo evaluation witness on `k ↦ (k : ℝ) ^ 2` at `n = 2`. -/
theorem caputoFracDiff_zero_sq_two :
    caputoFracDiff 0 (fun k : ℕ ↦ (k : ℝ) ^ 2) 2 = 9 := by
  rw [caputoFracDiff_zero_order]
  norm_num

/-- Concrete half-order shifted Volterra sum witness:
`shiftedFracSum (1 / 2) (fun _ ↦ (1 : ℝ)) 2 = 3 / 2`. -/
theorem shiftedFracSum_half_const_two :
    shiftedFracSum (1 / 2) (fun _ ↦ (1 : ℝ)) 2 = 3 / 2 := by
  rw [shiftedFracSum_succ, cesaroFracSum_def, Finset.sum_range_succ, Finset.sum_range_one]
  have hk1 : cesaroKernel (1 / 2) 1 = 1 / 2 := cesaroKernel_one_right (1 / 2)
  have hk0 : cesaroKernel (1 / 2) 0 = 1 := cesaroKernel_zero_right (1 / 2)
  simp only [Nat.sub_zero, Nat.sub_self, smul_eq_mul, mul_one]
  rw [hk1, hk0]
  norm_num

/-- Non-constant Caputo–Volterra solution witness: `x n = 2 + shiftedFracSum (1 / 2) (fun _ ↦ 1) n`
solves `caputoFracDiff (1 / 2) x k = 1` for all `k` with `x 0 = 2` and `x 2 = 7 / 2`. -/
theorem caputoFracDiff_half_const_solution_witness :
    let x : ℕ → ℝ := fun n ↦ 2 + shiftedFracSum (1 / 2) (fun _ ↦ (1 : ℝ)) n
    (∀ k, caputoFracDiff (1 / 2) x k = 1) ∧ x 0 = 2 ∧ x 2 = 7 / 2 := by
  dsimp only
  refine ⟨fun k ↦ caputoFracDiff_shiftedFracSum (1 / 2) 2 (fun _ ↦ (1 : ℝ)) k, ?_, ?_⟩
  · simp
  · rw [shiftedFracSum_half_const_two]; norm_num

/-- At order `ν = 1`, the naive Gamma-quotient formula for `Δ^1_C (fun k ↦ (k : ℝ)) 0` vanishes
due to `Γ(1 - 1) = Γ(0) = 0`, whereas `caputoFracDiff 1 (fun k ↦ (k : ℝ)) 0 = 1`. -/
theorem gamma_caputo_at_one_ne_caputoFracDiff :
    let x : ℕ → ℝ := fun k ↦ (k : ℝ)
    (Real.Gamma (1 - 1))⁻¹ *
        ∑ j ∈ Finset.range (0 + 1),
          (Real.Gamma ((1 - 1) + (0 - j : ℕ)) / Real.Gamma ((0 - j : ℕ) + 1)) *
            fwdDiff 1 x j ≠
      caputoFracDiff 1 x 0 := by
  dsimp only
  rw [sub_self, Real.Gamma_zero, inv_zero, zero_mul, caputoFracDiff_one]
  simp [fwdDiff]

end DiscreteFractional
