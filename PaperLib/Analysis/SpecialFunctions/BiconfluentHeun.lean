module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Biconfluent Heun Function and Series Solutions

Defines the biconfluent Heun power-series coefficients `SpecialFunctions.biconfluentHeunCoeff` over
any field `K`, the formal multilinear series `SpecialFunctions.biconfluentHeunSeries`, and the
complex biconfluent Heun function `SpecialFunctions.biconfluentHeun` solving the canonical
biconfluent Heun differential equation
$$z H''(z) + (1 + \alpha - \beta z - 2 z^2) H'(z)
  + \left((\gamma - \alpha - 2) z - \frac{\delta + (1 + \alpha)\beta}{2}\right) H(z) = 0.$$
Proves superfactorial decay of the Taylor coefficients, entire analyticity and termwise
differentiation on `ℂ`, Kummer confluent hypergeometric reduction at `β = δ = 0`, the Kummer-to-
generalized-Laguerre polynomial bridge, necessary conditions for polynomial solutions, and
super-exponential growth on `[1, ∞)` when `α ≥ 0`, `β > 0`, `δ > 0`, and `γ = α + 2`.

## Main declarations

* `SpecialFunctions.biconfluentHeunCoeff`, `SpecialFunctions.biconfluentHeunCoeff_zero`,
  `SpecialFunctions.biconfluentHeunCoeff_one`, `SpecialFunctions.biconfluentHeunCoeff_succ_succ`,
  `SpecialFunctions.biconfluentHeunCoeff_recurrence`: biconfluent Heun three-term recurrence
  coefficients and cleared-denominator recurrence over a field `K`.
* `SpecialFunctions.biconfluentHeun`, `SpecialFunctions.biconfluentHeun_def`,
  `SpecialFunctions.biconfluentHeunSeries`, `SpecialFunctions.biconfluentHeunSeries_def`,
  `SpecialFunctions.biconfluentHeun_zero`: series function, formal multilinear series, and origin
  normalization `H(α, β, γ, δ; 0) = 1`.
* `SpecialFunctions.biconfluentHeunCoeff_norm_le_div_factorial`,
  `SpecialFunctions.summable_biconfluentHeun`, `SpecialFunctions.hasSum_biconfluentHeun`,
  `SpecialFunctions.hasFPowerSeriesOnBall_biconfluentHeun`,
  `SpecialFunctions.analyticOnNhd_biconfluentHeun`,
  `SpecialFunctions.hasDerivAt_biconfluentHeun`, `SpecialFunctions.biconfluentHeun_ode`:
  superfactorial coefficient bound, entire convergence, termwise differentiation, and verification
  of the biconfluent Heun ODE on `ℂ`.
* `SpecialFunctions.biconfluentHeun_zero_zero`,
  `SpecialFunctions.ascPochhammer_mul_kummerM_neg_nat`,
  `SpecialFunctions.kummerM_neg_nat_eq_genLaguerre`: reduction to `Complex.kummerM` at `β = δ = 0`
  and bridge between terminating `Complex.kummerM` and `Polynomial.genLaguerre`.
* `SpecialFunctions.bhe_poly_deg_cond`, `SpecialFunctions.bhe_const_cond`: polynomial-solution
  degree quantization and constant-solution conditions for the biconfluent Heun ODE.
* `SpecialFunctions.biconfluentHeunCoeff_real_pos_of_pos`,
  `SpecialFunctions.biconfluentHeun_real_lower_bound`,
  `SpecialFunctions.tendsto_exp_neg_mul_biconfluentHeun_atTop`: positivity of real coefficients,
  super-exponential lower bound on `[1, ∞)`, and divergence relative to `exp(r ^ 2 / 2 + κ * r)`.

## References

* Omar Mustafa, *Confined Klein-Gordon oscillator from a (2+1)-dimensional G\"{u}rses to a
  G\"{u}rses or a pseudo-G\"{u}rses space-time backgrounds: Invariance and isospectrality*,
  arXiv:2110.13833 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

namespace SpecialFunctions

/-! ### Biconfluent Heun recurrence coefficients -/

section Coeff

variable {K : Type*} [Field K]

/-- Power-series coefficients of the canonical biconfluent Heun function `H(α, β, γ, δ; z)` over
a field `K`, defined recursively by `c 0 = 1`, `c 1 = (δ + (1 + α) * β) / (2 * (1 + α))`, and
`c (k + 2) = ((β * (k + 1) + (δ + (1 + α) * β) / 2) * c (k + 1) + (2 * k - (γ - α - 2)) * c k) /
((k + 2) * (k + 2 + α))`. -/
def biconfluentHeunCoeff (α β γ δ : K) : ℕ → K
  | 0 => 1
  | 1 => (δ + (1 + α) * β) / (2 * (1 + α))
  | k + 2 =>
    ((β * ((k : K) + 1) + (δ + (1 + α) * β) / 2) * biconfluentHeunCoeff α β γ δ (k + 1) +
        (2 * (k : K) - (γ - α - 2)) * biconfluentHeunCoeff α β γ δ k) /
      (((k : K) + 2) * ((k : K) + 2 + α))

/-- Evaluation of `biconfluentHeunCoeff` at index `0`. -/
@[simp]
theorem biconfluentHeunCoeff_zero (α β γ δ : K) : biconfluentHeunCoeff α β γ δ 0 = 1 := by
  unfold biconfluentHeunCoeff; rfl

/-- Evaluation of `biconfluentHeunCoeff` at index `1`. -/
@[simp]
theorem biconfluentHeunCoeff_one (α β γ δ : K) :
    biconfluentHeunCoeff α β γ δ 1 = (δ + (1 + α) * β) / (2 * (1 + α)) := by
  unfold biconfluentHeunCoeff; rfl

/-- Explicit three-term recurrence formula for `biconfluentHeunCoeff α β γ δ (k + 2)`. -/
theorem biconfluentHeunCoeff_succ_succ (α β γ δ : K) (k : ℕ) :
    biconfluentHeunCoeff α β γ δ (k + 2) =
      ((β * ((k : K) + 1) + (δ + (1 + α) * β) / 2) * biconfluentHeunCoeff α β γ δ (k + 1) +
          (2 * (k : K) - (γ - α - 2)) * biconfluentHeunCoeff α β γ δ k) /
        (((k : K) + 2) * ((k : K) + 2 + α)) := by
  rw [biconfluentHeunCoeff]

/-- Cleared-denominator biconfluent Heun recurrence when `[CharZero K]` and `α + n + 1 ≠ 0` for
all `n : ℕ`. -/
theorem biconfluentHeunCoeff_recurrence [CharZero K] {α : K}
    (hα : ∀ n : ℕ, α + (n : K) + 1 ≠ 0) (β γ δ : K) (k : ℕ) :
    ((k : K) + 2) * ((k : K) + 2 + α) * biconfluentHeunCoeff α β γ δ (k + 2) =
      (β * ((k : K) + 1) + (δ + (1 + α) * β) / 2) * biconfluentHeunCoeff α β γ δ (k + 1) +
        (2 * (k : K) - (γ - α - 2)) * biconfluentHeunCoeff α β γ δ k := by
  have hk2 : (k : K) + 2 ≠ 0 := by
    have : ((k + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [Nat.cast_add] using this
  have hkα : (k : K) + 2 + α ≠ 0 := by
    have h := hα (k + 1)
    intro hzero
    apply h
    push_cast
    linear_combination hzero
  rw [biconfluentHeunCoeff_succ_succ, mul_div_cancel₀ _ (mul_ne_zero hk2 hkα)]

end Coeff

/-! ### Complex Biconfluent Heun function, entire convergence, and ODE -/

section ComplexTheory

/-- The complex biconfluent Heun function `H(α, β, γ, δ; z)`, defined as the power series
`∑' k : ℕ, biconfluentHeunCoeff α β γ δ k * z ^ k`. -/
def biconfluentHeun (α β γ δ z : ℂ) : ℂ :=
  ∑' k : ℕ, biconfluentHeunCoeff α β γ δ k * z ^ k

/-- Definitional expansion of `SpecialFunctions.biconfluentHeun`. -/
theorem biconfluentHeun_def (α β γ δ z : ℂ) :
    biconfluentHeun α β γ δ z = ∑' k : ℕ, biconfluentHeunCoeff α β γ δ k * z ^ k := by
  unfold biconfluentHeun; rfl

/-- Formal multilinear series associated to `SpecialFunctions.biconfluentHeun`. -/
def biconfluentHeunSeries (α β γ δ : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (biconfluentHeunCoeff α β γ δ)

/-- Definitional expansion of `SpecialFunctions.biconfluentHeunSeries`. -/
theorem biconfluentHeunSeries_def (α β γ δ : ℂ) :
    biconfluentHeunSeries α β γ δ =
      FormalMultilinearSeries.ofScalars ℂ (biconfluentHeunCoeff α β γ δ) := by
  unfold biconfluentHeunSeries; rfl

/-- Origin evaluation `H(α, β, γ, δ; 0) = 1`. -/
@[simp]
theorem biconfluentHeun_zero (α β γ δ : ℂ) : biconfluentHeun α β γ δ 0 = 1 := by
  rw [biconfluentHeun_def, tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

private lemma complex_nat_add_norm (k m : ℕ) : ‖(k : ℂ) + (m : ℂ)‖ = (k : ℝ) + (m : ℝ) := by
  have h : (k : ℂ) + (m : ℂ) = (((k + m : ℕ) : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity), Nat.cast_add]

/-- Superfactorial bound on the biconfluent Heun Taylor coefficients: whenever `α + n + 1 ≠ 0`
for all `n : ℕ`, there exist `C > 0` and `R ≥ 1` such that
`‖biconfluentHeunCoeff α β γ δ k‖ ≤ C * R ^ k / ((k / 2)! : ℝ)` for every `k : ℕ`. -/
theorem biconfluentHeunCoeff_norm_le_div_factorial {α : ℂ}
    (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0) (β γ δ : ℂ) :
    ∃ C > (0 : ℝ), ∃ R ≥ (1 : ℝ), ∀ k : ℕ,
      ‖biconfluentHeunCoeff α β γ δ k‖ ≤ C * R ^ k / (((k / 2)! : ℕ) : ℝ) := by
  set K₀ : ℕ := ⌈2 * ‖α‖⌉₊
  set c₀ : ℝ := 1 / 2
  set a₀ : ℝ := ‖(δ + (1 + α) * β) / 2‖
  set b₀ : ℝ := ‖γ - α - 2‖
  set A₁ : ℝ := ‖β‖ + a₀
  set A₂ : ℝ := 2 + b₀
  set R : ℝ := max 1 (max (2 * A₁ / c₀) (Real.sqrt (2 * A₂ / c₀) + 1))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hc₀ : (0 : ℝ) < c₀ := by norm_num [c₀]
  have hR_A1 : A₁ ≤ (c₀ / 2) * R := by
    have h1 : 2 * A₁ / c₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 2 * A₁ ≤ R * c₀ := (div_le_iff₀ hc₀).mp h1
    dsimp only [c₀] at h2 ⊢; linarith
  have hR_A2 : A₂ ≤ (c₀ / 2) * R ^ 2 := by
    have h1 : Real.sqrt (2 * A₂ / c₀) + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hsq : Real.sqrt (2 * A₂ / c₀) ≤ R := by linarith
    have h2 : 2 * A₂ / c₀ ≤ R ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2)
    have h3 : 2 * A₂ ≤ R ^ 2 * c₀ := (div_le_iff₀ hc₀).mp h2
    dsimp only [c₀] at h3 ⊢; linarith
  let M : ℕ → ℝ := fun n ↦ ‖biconfluentHeunCoeff α β γ δ n‖ * (((n / 2)! : ℕ) : ℝ) / R ^ n
  let C : ℝ := max 1 (∑ k ∈ range (K₀ + 2), M k)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), R, hR1, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < K₀ + 2
    · have hle : M m ≤ C :=
        (Finset.single_le_sum (fun j _ ↦ by positivity) (mem_range.mpr hm)).trans (le_max_right _ _)
      dsimp only [M] at hle
      rw [div_le_iff₀ (pow_pos hRpos m)] at hle; rw [le_div_iff₀ (by positivity)]; linarith
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
      have hkK : 2 * ‖α‖ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : K₀ ≤ k))
      have hk2 : ‖(k : ℂ) + 2‖ = (k : ℝ) + 2 := by
        simpa [Nat.cast_ofNat] using complex_nat_add_norm k 2
      have hden_k : c₀ * ((k : ℝ) + 2) * ((k : ℝ) + 2) ≤ ‖((k : ℂ) + 2) * ((k : ℂ) + 2 + α)‖ := by
        have hkα : c₀ * ((k : ℝ) + 2) ≤ ‖(k : ℂ) + 2 + α‖ := by
          have htri := norm_sub_norm_le ((k : ℂ) + 2) (-α)
          rw [norm_neg, sub_neg_eq_add, hk2] at htri; dsimp only [c₀]; linarith
        rw [norm_mul, hk2]; nlinarith [show 0 ≤ (k : ℝ) + 2 by positivity]
      have hnum1 : ‖β * ((k : ℂ) + 1) + (δ + (1 + α) * β) / 2‖ ≤ A₁ * ((k : ℝ) + 2) := by
        have hk1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by simpa using complex_nat_add_norm k 1
        have htr : ‖β * ((k : ℂ) + 1) + (δ + (1 + α) * β) / 2‖ ≤ ‖β‖ * ((k : ℝ) + 1) + a₀ :=
          (norm_add_le _ _).trans (by rw [norm_mul, hk1])
        dsimp only [A₁]
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        exact htr.trans (by nlinarith [norm_nonneg β, show 0 ≤ a₀ by positivity])
      have hnum2 : ‖2 * (k : ℂ) - (γ - α - 2)‖ ≤ A₂ * ((k : ℝ) + 2) := by
        have hk_norm : ‖2 * (k : ℂ)‖ = 2 * (k : ℝ) := by
          have : 2 * (k : ℂ) = (((2 * k : ℕ) : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; push_cast; ring
        have htr : ‖2 * (k : ℂ) - (γ - α - 2)‖ ≤ 2 * (k : ℝ) + b₀ := by
          simpa [hk_norm, b₀] using norm_sub_le (2 * (k : ℂ)) (γ - α - 2)
        dsimp only [A₂]
        exact htr.trans (by nlinarith [show 0 ≤ b₀ by positivity, Nat.cast_nonneg (α := ℝ) k])
      have hnorm_rec : ‖((k : ℂ) + 2) * ((k : ℂ) + 2 + α)‖ *
          ‖biconfluentHeunCoeff α β γ δ (k + 2)‖ ≤
          A₁ * ((k : ℝ) + 2) * ‖biconfluentHeunCoeff α β γ δ (k + 1)‖ +
            A₂ * ((k : ℝ) + 2) * ‖biconfluentHeunCoeff α β γ δ k‖ := by
        rw [← norm_mul, biconfluentHeunCoeff_recurrence hα β γ δ k]
        exact ((norm_add_le _ _).trans (by rw [norm_mul, norm_mul])).trans (by gcongr)
      have hfac1 : (((k / 2)! : ℕ) : ℝ) ≤ ((((k + 1) / 2)! : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hfac2R : ((((k + 2) / 2)! : ℕ) : ℝ) =
          (((k / 2)! : ℕ) : ℝ) * (((k / 2 + 1 : ℕ) : ℝ)) := by
        exact_mod_cast (by rw [show (k + 2) / 2 = k / 2 + 1 by omega, Nat.factorial_succ]; ring :
          (((k + 2) / 2)! : ℕ) = (k / 2)! * (k / 2 + 1))
      have hhalf1 : (((k / 2 + 1 : ℕ) : ℝ)) ≤ (k : ℝ) + 2 := by
        exact_mod_cast (by omega : k / 2 + 1 ≤ k + 2)
      have hstep1 : A₁ * ((k : ℝ) + 2) * ‖biconfluentHeunCoeff α β γ δ (k + 1)‖ ≤
          A₁ * ((k : ℝ) + 2) * (C * R ^ (k + 1) / (((k / 2)! : ℕ) : ℝ)) := by
        have hinv : C * R ^ (k + 1) / ((((k + 1) / 2)! : ℕ) : ℝ) ≤
            C * R ^ (k + 1) / (((k / 2)! : ℕ) : ℝ) := by gcongr
        exact mul_le_mul_of_nonneg_left ((ih (k + 1) (by omega)).trans hinv) (by positivity)
      have hstep2 : A₂ * ((k : ℝ) + 2) * ‖biconfluentHeunCoeff α β γ δ k‖ ≤
          A₂ * ((k : ℝ) + 2) * (C * R ^ k / (((k / 2)! : ℕ) : ℝ)) := by
        have := ih k (by omega); gcongr
      have hAR1 : A₁ * R ^ (k + 1) ≤ (c₀ / 2) * R ^ (k + 2) := by
        calc A₁ * R ^ (k + 1) ≤ (c₀ / 2) * R * R ^ (k + 1) := by gcongr
          _ = (c₀ / 2) * R ^ (k + 2) := by rw [pow_succ' R (k + 1)]; ring
      have hAR2 : A₂ * R ^ k ≤ (c₀ / 2) * R ^ (k + 2) := by
        calc A₂ * R ^ k ≤ (c₀ / 2) * R ^ 2 * R ^ k := by gcongr
          _ = (c₀ / 2) * R ^ (k + 2) := by rw [pow_add R k 2]; ring
      have hcomb : (c₀ * ((k : ℝ) + 2) * (((k / 2 + 1 : ℕ) : ℝ))) *
          ‖biconfluentHeunCoeff α β γ δ (k + 2)‖ ≤
          c₀ * ((k : ℝ) + 2) * (C * R ^ (k + 2) / (((k / 2)! : ℕ) : ℝ)) := by
        have hden_mul : c₀ * ((k : ℝ) + 2) * (((k / 2 + 1 : ℕ) : ℝ)) ≤
            ‖((k : ℂ) + 2) * ((k : ℂ) + 2 + α)‖ :=
          (by gcongr : c₀ * ((k : ℝ) + 2) * (((k / 2 + 1 : ℕ) : ℝ)) ≤
            c₀ * ((k : ℝ) + 2) * ((k : ℝ) + 2)).trans hden_k
        calc (c₀ * ((k : ℝ) + 2) * (((k / 2 + 1 : ℕ) : ℝ))) *
              ‖biconfluentHeunCoeff α β γ δ (k + 2)‖
            ≤ ‖((k : ℂ) + 2) * ((k : ℂ) + 2 + α)‖ * ‖biconfluentHeunCoeff α β γ δ (k + 2)‖ := by
              gcongr
          _ ≤ A₁ * ((k : ℝ) + 2) * (C * R ^ (k + 1) / (((k / 2)! : ℕ) : ℝ)) +
                A₂ * ((k : ℝ) + 2) * (C * R ^ k / (((k / 2)! : ℕ) : ℝ)) :=
              hnorm_rec.trans (add_le_add hstep1 hstep2)
          _ = C * ((k : ℝ) + 2) / (((k / 2)! : ℕ) : ℝ) * (A₁ * R ^ (k + 1) + A₂ * R ^ k) := by
              ring
          _ ≤ C * ((k : ℝ) + 2) / (((k / 2)! : ℕ) : ℝ) *
                ((c₀ / 2) * R ^ (k + 2) + (c₀ / 2) * R ^ (k + 2)) := by gcongr
          _ = c₀ * ((k : ℝ) + 2) * (C * R ^ (k + 2) / (((k / 2)! : ℕ) : ℝ)) := by ring
      have hdiv : (((k / 2 + 1 : ℕ) : ℝ)) * ‖biconfluentHeunCoeff α β γ δ (k + 2)‖ ≤
          C * R ^ (k + 2) / (((k / 2)! : ℕ) : ℝ) :=
        (mul_le_mul_iff_right₀ (by positivity : 0 < c₀ * ((k : ℝ) + 2))).mp (by linarith)
      rw [le_div_iff₀ (by positivity), hfac2R]
      calc ‖biconfluentHeunCoeff α β γ δ (k + 2)‖ *
            ((((k / 2)! : ℕ) : ℝ) * (((k / 2 + 1 : ℕ) : ℝ)))
          = (((k / 2)! : ℕ) : ℝ) *
              ((((k / 2 + 1 : ℕ) : ℝ)) * ‖biconfluentHeunCoeff α β γ δ (k + 2)‖) := by ring
        _ ≤ (((k / 2)! : ℕ) : ℝ) * (C * R ^ (k + 2) / (((k / 2)! : ℕ) : ℝ)) := by gcongr
        _ = C * R ^ (k + 2) := by
            have hne : (((k / 2)! : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]

private lemma summable_half_factorial_pow (r : ℝ) :
    Summable fun k : ℕ ↦ r ^ k / (((k / 2)! : ℕ) : ℝ) := by
  have hev : Summable fun m : ℕ ↦ r ^ (2 * m) / ((m ! : ℕ) : ℝ) := by
    simpa [pow_mul] using Real.summable_pow_div_factorial (r ^ 2)
  refine Summable.even_add_odd
    (hev.congr fun m ↦ by simp [Nat.mul_div_right m (by norm_num : 0 < 2)])
    ((hev.mul_left r).congr fun m ↦ by rw [show (2 * m + 1) / 2 = m by omega, pow_succ']; ring)

/-- Summability of the biconfluent Heun power series for every `z : ℂ` whenever `α + n + 1 ≠ 0`
for all `n : ℕ`. -/
theorem summable_biconfluentHeun {α : ℂ} (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0)
    (β γ δ z : ℂ) :
    Summable fun k : ℕ ↦ biconfluentHeunCoeff α β γ δ k * z ^ k := by
  obtain ⟨C, _, R, _, hbound⟩ := biconfluentHeunCoeff_norm_le_div_factorial hα β γ δ
  refine Summable.of_norm_bounded ((summable_half_factorial_pow (R * ‖z‖)).mul_left C) fun k ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖biconfluentHeunCoeff α β γ δ k‖ * ‖z‖ ^ k
      ≤ (C * R ^ k / (((k / 2)! : ℕ) : ℝ)) * ‖z‖ ^ k := by gcongr; exact hbound k
    _ = C * ((R * ‖z‖) ^ k / (((k / 2)! : ℕ) : ℝ)) := by rw [mul_pow]; ring

/-- `HasSum` for the biconfluent Heun power series whenever `α + n + 1 ≠ 0` for all `n : ℕ`. -/
theorem hasSum_biconfluentHeun {α : ℂ} (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0)
    (β γ δ z : ℂ) :
    HasSum (fun k : ℕ ↦ biconfluentHeunCoeff α β γ δ k * z ^ k)
      (biconfluentHeun α β γ δ z) := by
  rw [biconfluentHeun_def]; exact (summable_biconfluentHeun hα β γ δ z).hasSum

/-- Infinite-radius formal power series representation of `SpecialFunctions.biconfluentHeun` at `0`
whenever `α + n + 1 ≠ 0` for all `n : ℕ`. -/
theorem hasFPowerSeriesOnBall_biconfluentHeun {α : ℂ}
    (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0) (β γ δ : ℂ) :
    HasFPowerSeriesOnBall (biconfluentHeun α β γ δ)
      (biconfluentHeunSeries α β γ δ) 0 ⊤ := by
  obtain ⟨C, _, R, _, hbound⟩ := biconfluentHeunCoeff_norm_le_div_factorial hα β γ δ
  have hrad : (biconfluentHeunSeries α β γ δ).radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r ↦
      ((summable_half_factorial_pow (R * (r : ℝ))).mul_left C).of_nonneg_of_le
        (fun k ↦ by positivity) fun k ↦ ?_
    rw [biconfluentHeunSeries_def, FormalMultilinearSeries.ofScalars_norm]
    calc ‖biconfluentHeunCoeff α β γ δ k‖ * (r : ℝ) ^ k
        ≤ (C * R ^ k / (((k / 2)! : ℕ) : ℝ)) * (r : ℝ) ^ k := by gcongr; exact hbound k
      _ = C * ((R * (r : ℝ)) ^ k / (((k / 2)! : ℕ) : ℝ)) := by rw [mul_pow]; ring
  have hball := hrad ▸ (biconfluentHeunSeries α β γ δ).hasFPowerSeriesOnBall
    (hrad ▸ (by simp : (0 : ENNReal) < ⊤))
  refine hball.congr fun z _ ↦ ?_
  rw [FormalMultilinearSeries.sum, biconfluentHeunSeries_def]
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, biconfluentHeun_def]

/-- `SpecialFunctions.biconfluentHeun α β γ δ` is entire on `ℂ` whenever `α + n + 1 ≠ 0` for all
`n : ℕ`. -/
theorem analyticOnNhd_biconfluentHeun {α : ℂ} (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0)
    (β γ δ : ℂ) : AnalyticOnNhd ℂ (biconfluentHeun α β γ δ) Set.univ := by
  simpa [Metric.eball_top] using (hasFPowerSeriesOnBall_biconfluentHeun hα β γ δ).analyticOnNhd

private lemma hasSum_deriv_biconfluentHeun {α : ℂ} (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0)
    (β γ δ z : ℂ) :
    HasSum (fun k : ℕ ↦ ((k : ℂ) + 1) * biconfluentHeunCoeff α β γ δ (k + 1) * z ^ k)
      (deriv (biconfluentHeun α β γ δ) z) := by
  obtain ⟨C, _, R, _, hbound⟩ := biconfluentHeunCoeff_norm_le_div_factorial hα β γ δ
  set r : ℝ := ‖z‖ + 1
  have hu : Summable fun k : ℕ ↦ C * (R * r) ^ k / (((k / 2)! : ℕ) : ℝ) := by
    simpa [mul_div_assoc] using (summable_half_factorial_pow (R * r)).mul_left C
  have hle : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖biconfluentHeunCoeff α β γ δ k * w ^ k‖ ≤ C * (R * r) ^ k / (((k / 2)! : ℕ) : ℝ) := by
    intro k w hw; have hw_lt : ‖w‖ ≤ r := (mem_ball_zero_iff.mp hw).le
    rw [norm_mul, norm_pow]
    calc ‖biconfluentHeunCoeff α β γ δ k‖ * ‖w‖ ^ k
        ≤ (C * R ^ k / (((k / 2)! : ℕ) : ℝ)) * r ^ k := by gcongr; exact hbound k
      _ = C * (R * r) ^ k / (((k / 2)! : ℕ) : ℝ) := by rw [mul_pow]; ring
  have hd := Complex.hasSum_deriv_of_summable_norm hu (fun k ↦ by fun_prop)
    Metric.isOpen_ball hle (by simp [r] : z ∈ Metric.ball (0 : ℂ) r)
  have heq : (fun w : ℂ ↦ ∑' k : ℕ, biconfluentHeunCoeff α β γ δ k * w ^ k) =
      biconfluentHeun α β γ δ := funext fun w ↦ (biconfluentHeun_def α β γ δ w).symm
  rw [heq, ← hasSum_nat_add_iff' 1] at hd
  have hd0 : deriv (fun w : ℂ ↦ biconfluentHeunCoeff α β γ δ 0 * w ^ 0) z = 0 := by
    simp [deriv_const']
  have hd' : HasSum (fun k : ℕ ↦
      deriv (fun w : ℂ ↦ biconfluentHeunCoeff α β γ δ (k + 1) * w ^ (k + 1)) z)
      (deriv (biconfluentHeun α β γ δ) z) := by simpa [hd0] using hd
  refine hd'.congr_fun fun k ↦ ?_
  have hpow := (hasDerivAt_pow (k + 1) z).const_mul (biconfluentHeunCoeff α β γ δ (k + 1))
  rw [hpow.deriv]; push_cast; ring

/-- Termwise derivative of `SpecialFunctions.biconfluentHeun` in `HasDerivAt` form whenever
`α + n + 1 ≠ 0` for all `n : ℕ`. -/
theorem hasDerivAt_biconfluentHeun {α : ℂ} (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0)
    (β γ δ z : ℂ) :
    HasDerivAt (biconfluentHeun α β γ δ)
      (∑' k : ℕ, ((k : ℂ) + 1) * biconfluentHeunCoeff α β γ δ (k + 1) * z ^ k) z := by
  have hd := (analyticOnNhd_biconfluentHeun hα β γ δ z (Set.mem_univ z)).differentiableAt.hasDerivAt
  rwa [(hasSum_deriv_biconfluentHeun hα β γ δ z).tsum_eq]

private lemma hasSum_deriv_deriv_biconfluentHeun {α : ℂ} (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0)
    (β γ δ z : ℂ) :
    HasSum (fun k : ℕ ↦ ((k : ℂ) + 2) * ((k : ℂ) + 1) *
        biconfluentHeunCoeff α β γ δ (k + 2) * z ^ k)
      (deriv (deriv (biconfluentHeun α β γ δ)) z) := by
  obtain ⟨C, _, R, hR1, hbound⟩ := biconfluentHeunCoeff_norm_le_div_factorial hα β γ δ
  set r : ℝ := ‖z‖ + 1
  have hu : Summable fun k : ℕ ↦
      C * ((((k : ℝ) + 1) * R) * (R * r) ^ k / (((k / 2)! : ℕ) : ℝ)) := by
    set R₁ : ℝ := 2 * R ^ 2 * r + 1
    refine ((summable_half_factorial_pow R₁).mul_left (C * R)).of_nonneg_of_le
      (fun k ↦ by positivity) fun k ↦ ?_
    have hk_le : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      clear * -; induction k with
      | zero => norm_num
      | succ k ih =>
        have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        push_cast; linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
    have hpow : ((k : ℝ) + 1) * (R * r) ^ k ≤ R₁ ^ k := by
      calc ((k : ℝ) + 1) * (R * r) ^ k ≤ (2 : ℝ) ^ k * (R * r) ^ k := by gcongr
        _ = (2 * (R * r)) ^ k := by rw [← mul_pow]
        _ ≤ R₁ ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ k
            have hR2 : R ≤ R ^ 2 := by nlinarith
            dsimp only [R₁]; nlinarith [show 0 ≤ r by positivity]
    calc C * ((((k : ℝ) + 1) * R) * (R * r) ^ k / (((k / 2)! : ℕ) : ℝ))
        = (C * R) * ((((k : ℝ) + 1) * (R * r) ^ k) / (((k / 2)! : ℕ) : ℝ)) := by ring
      _ ≤ (C * R) * (R₁ ^ k / (((k / 2)! : ℕ) : ℝ)) := by gcongr
  have hle : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖((k : ℂ) + 1) * biconfluentHeunCoeff α β γ δ (k + 1) * w ^ k‖ ≤
        C * ((((k : ℝ) + 1) * R) * (R * r) ^ k / (((k / 2)! : ℕ) : ℝ)) := by
    intro k w hw
    have hw_lt : ‖w‖ ≤ r := (mem_ball_zero_iff.mp hw).le
    have hk1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by simpa using complex_nat_add_norm k 1
    have hfac : (((k / 2)! : ℕ) : ℝ) ≤ ((((k + 1) / 2)! : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hbk :=
      (hbound (k + 1)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac)
    rw [norm_mul, norm_mul, norm_pow, hk1]
    calc ((k : ℝ) + 1) * ‖biconfluentHeunCoeff α β γ δ (k + 1)‖ * ‖w‖ ^ k
        ≤ ((k : ℝ) + 1) * (C * R ^ (k + 1) / (((k / 2)! : ℕ) : ℝ)) * r ^ k := by gcongr
      _ = C * ((((k : ℝ) + 1) * R) * (R * r) ^ k / (((k / 2)! : ℕ) : ℝ)) := by
          rw [pow_succ, mul_pow]; ring
  have hd := Complex.hasSum_deriv_of_summable_norm hu (fun k ↦ by fun_prop)
    Metric.isOpen_ball hle (by simp [r] : z ∈ Metric.ball (0 : ℂ) r)
  have heq : (fun w : ℂ ↦ ∑' k : ℕ,
      ((k : ℂ) + 1) * biconfluentHeunCoeff α β γ δ (k + 1) * w ^ k) =
      deriv (biconfluentHeun α β γ δ) :=
    funext fun w ↦ (hasSum_deriv_biconfluentHeun hα β γ δ w).tsum_eq
  rw [heq, ← hasSum_nat_add_iff' 1] at hd
  have hd0 :
      deriv (fun w : ℂ ↦ ((0 : ℂ) + 1) * biconfluentHeunCoeff α β γ δ (0 + 1) * w ^ 0) z = 0 := by
    simp [deriv_const']
  have hd' : HasSum (fun k : ℕ ↦
      deriv (fun w : ℂ ↦ (((k + 1 : ℕ) : ℂ) + 1) *
        biconfluentHeunCoeff α β γ δ (k + 2) * w ^ (k + 1)) z)
      (deriv (deriv (biconfluentHeun α β γ δ)) z) := by simpa [hd0] using hd
  refine hd'.congr_fun fun k ↦ ?_
  have heq_fn : (fun w : ℂ ↦ (((k + 1 : ℕ) : ℂ) + 1) *
      biconfluentHeunCoeff α β γ δ (k + 2) * w ^ (k + 1)) =
      fun w : ℂ ↦ (((k : ℂ) + 2) * biconfluentHeunCoeff α β γ δ (k + 2)) * w ^ (k + 1) := by
    ext w; push_cast; ring
  have hpow := (hasDerivAt_pow (k + 1) z).const_mul
    (((k : ℂ) + 2) * biconfluentHeunCoeff α β γ δ (k + 2))
  rw [heq_fn, hpow.deriv]; push_cast; ring

private lemma hasSum_mul_pow_shift_one {g : ℕ → ℂ} {z S : ℂ}
    (hg : HasSum (fun k : ℕ ↦ g k * z ^ k) S) :
    HasSum (fun k : ℕ ↦ if k = 0 then 0 else g (k - 1) * z ^ k) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma hasSum_mul_pow_shift_two {g : ℕ → ℂ} {z S : ℂ}
    (hg : HasSum (fun k : ℕ ↦ g k * z ^ k) S) :
    HasSum (fun k : ℕ ↦ if k < 2 then 0 else g (k - 2) * z ^ k) (z ^ 2 * S) := by
  rw [← hasSum_nat_add_iff' 2]
  simp only [sum_range_succ, range_one, sum_singleton, Nat.zero_lt_succ, ↓reduceIte,
    Nat.one_lt_two, add_zero, sub_zero, show ∀ m : ℕ, ¬ m + 2 < 2 by omega, Nat.add_sub_cancel]
  exact (hg.mul_left (z ^ 2)).congr_fun fun m ↦ by rw [pow_add]; ring

/-- **Biconfluent Heun differential equation**: whenever `α + n + 1 ≠ 0` for all `n : ℕ`,
`SpecialFunctions.biconfluentHeun α β γ δ` satisfies
`z * H''(z) + (1 + α - β * z - 2 * z ^ 2) * H'(z) +`
`((γ - α - 2) * z - (δ + (1 + α) * β) / 2) * H(z) = 0` for every `z : ℂ`. -/
theorem biconfluentHeun_ode {α : ℂ} (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0)
    (β γ δ z : ℂ) :
    z * deriv (deriv (biconfluentHeun α β γ δ)) z +
      (1 + α - β * z - 2 * z ^ 2) * deriv (biconfluentHeun α β γ δ) z +
      ((γ - α - 2) * z - (δ + (1 + α) * β) / 2) * biconfluentHeun α β γ δ z = 0 := by
  let c := biconfluentHeunCoeff α β γ δ
  let f := biconfluentHeun α β γ δ
  have hf0 := hasSum_biconfluentHeun hα β γ δ z
  have hf1 := hasSum_deriv_biconfluentHeun hα β γ δ z
  have hf2 := hasSum_deriv_deriv_biconfluentHeun hα β γ δ z
  have hzf2 : HasSum (fun k : ℕ ↦ (k : ℂ) * ((k : ℂ) + 1) * c (k + 1) * z ^ k)
      (z * deriv (deriv f) z) :=
    (hasSum_mul_pow_shift_one hf2).congr_fun fun k ↦ by
      cases k with
      | zero => simp
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hzf1 : HasSum (fun k : ℕ ↦ (k : ℂ) * c k * z ^ k) (z * deriv f z) :=
    (hasSum_mul_pow_shift_one hf1).congr_fun fun k ↦ by
      cases k with
      | zero => simp
      | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  have hz2f1 : HasSum (fun k : ℕ ↦ (if k = 0 then 0 else ((k : ℂ) - 1) * c (k - 1)) * z ^ k)
      (z ^ 2 * deriv f z) :=
    (hasSum_mul_pow_shift_two hf1).congr_fun fun k ↦ by
      rcases k with _ | _ | m
      · simp
      · simp
      · simp only [show ¬ m + 2 < 2 by omega, ↓reduceIte, Nat.add_sub_cancel, Nat.add_one_ne_zero]
        push_cast; ring
  have hzf0 : HasSum (fun k : ℕ ↦ (if k = 0 then 0 else c (k - 1)) * z ^ k) (z * f z) :=
    (hasSum_mul_pow_shift_one hf0).congr_fun fun k ↦ by
      cases k with
      | zero => simp
      | succ m => simp [c]
  have hcomb :=
    ((hzf2.add (hf1.mul_left (1 + α))).sub (hzf1.mul_left β)).sub (hz2f1.mul_left 2)
      |>.add ((hzf0.mul_left (γ - α - 2)).sub (hf0.mul_left ((δ + (1 + α) * β) / 2)))
  have heq := hcomb.unique ((hasSum_zero (α := ℂ)).congr_fun fun k ↦ by
    cases k with
    | zero =>
      have hα0 : 1 + α ≠ 0 := by simpa [add_comm] using hα 0
      simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, mul_one, ↓reduceIte,
        sub_zero, mul_zero]
      rw [biconfluentHeunCoeff_zero, biconfluentHeunCoeff_one]; field_simp [hα0]; ring
    | succ m =>
      have hrec := biconfluentHeunCoeff_recurrence hα β γ δ m
      dsimp only [c] at hrec ⊢
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; linear_combination z ^ (m + 1) * hrec)
  dsimp only [f] at heq; linear_combination heq

end ComplexTheory

/-! ### Kummer specialization and generalized Laguerre polynomial bridge -/

section KummerAndLaguerre

private lemma biconfluentHeunCoeff_zero_zero_odd {α : ℂ}
    (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0) (γ : ℂ) (m : ℕ) :
    biconfluentHeunCoeff α 0 γ 0 (2 * m + 1) = 0 := by
  induction m with
  | zero => simp [biconfluentHeunCoeff_one]
  | succ m ih =>
    have hrec := biconfluentHeunCoeff_recurrence hα 0 γ 0 (2 * m + 1)
    have hih : biconfluentHeunCoeff α 0 γ 0 (2 * m + 1) = 0 := ih
    simp only [zero_mul, zero_add, mul_zero, add_zero, zero_div] at hrec; rw [hih, mul_zero] at hrec
    have hk2 : ((2 * m + 1 : ℕ) : ℂ) + 2 ≠ 0 := by
      have : ((2 * m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      intro h0; apply this
      calc ((2 * m + 3 : ℕ) : ℂ) = ((2 * m + 1 : ℕ) : ℂ) + 2 := by push_cast; ring
        _ = 0 := h0
    have hkα : ((2 * m + 1 : ℕ) : ℂ) + 2 + α ≠ 0 := by
      have h := hα (2 * m + 2); intro h0; apply h; push_cast at h0 ⊢; linear_combination h0
    have hmul : (((2 * m + 1 : ℕ) : ℂ) + 2) * (((2 * m + 1 : ℕ) : ℂ) + 2 + α) *
        biconfluentHeunCoeff α 0 γ 0 (2 * (m + 1) + 1) = 0 := by
      simpa [Nat.mul_add, Nat.add_assoc] using hrec
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hk2 hkα)

private lemma biconfluentHeunCoeff_zero_zero_even {α : ℂ}
    (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0)
    (hα2 : ∀ n : ℕ, 1 + α / 2 + (n : ℂ) ≠ 0) (γ : ℂ) (m : ℕ) :
    biconfluentHeunCoeff α 0 γ 0 (2 * m) =
      (ascPochhammer ℂ m).eval (1 / 2 + α / 4 - γ / 4) /
        ((ascPochhammer ℂ m).eval (1 + α / 2) * (m ! : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := biconfluentHeunCoeff_recurrence hα 0 γ 0 (2 * m)
    simp only [zero_mul, zero_add, mul_zero, add_zero, zero_div] at hrec
    have hk2 : ((2 * m : ℕ) : ℂ) + 2 ≠ 0 := by
      have : ((2 * m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      intro h0; apply this
      calc ((2 * m + 2 : ℕ) : ℂ) = ((2 * m : ℕ) : ℂ) + 2 := by push_cast; ring
        _ = 0 := h0
    have hkα : ((2 * m : ℕ) : ℂ) + 2 + α ≠ 0 := by
      have h := hα (2 * m + 1); intro h0; apply h; push_cast at h0 ⊢; linear_combination h0
    have hden_bhe : (((2 * m : ℕ) : ℂ) + 2) * (((2 * m : ℕ) : ℂ) + 2 + α) ≠ 0 :=
      mul_ne_zero hk2 hkα
    have hev : biconfluentHeunCoeff α 0 γ 0 (2 * (m + 1)) =
        (2 * ((2 * m : ℕ) : ℂ) - (γ - α - 2)) * biconfluentHeunCoeff α 0 γ 0 (2 * m) /
          ((((2 * m : ℕ) : ℂ) + 2) * (((2 * m : ℕ) : ℂ) + 2 + α)) := by
      rw [eq_div_iff hden_bhe]
      linear_combination (by simpa [Nat.mul_add, Nat.add_assoc] using hrec :
        (((2 * m : ℕ) : ℂ) + 2) * (((2 * m : ℕ) : ℂ) + 2 + α) *
          biconfluentHeunCoeff α 0 γ 0 (2 * (m + 1)) =
          (2 * ((2 * m : ℕ) : ℂ) - (γ - α - 2)) * biconfluentHeunCoeff α 0 γ 0 (2 * m))
    have hfac_succ : (((m + 1)! : ℕ) : ℂ) = ((m : ℂ) + 1) * (m ! : ℂ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hcast2m : ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) := by push_cast; ring
    rw [hev, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, hfac_succ, hcast2m]
    set P : ℂ := (ascPochhammer ℂ m).eval (1 / 2 + α / 4 - γ / 4)
    set Q : ℂ := (ascPochhammer ℂ m).eval (1 + α / 2)
    have hstep :
        (2 * (2 * (m : ℂ)) - (γ - α - 2)) / ((2 * (m : ℂ) + 2) * (2 * (m : ℂ) + 2 + α)) =
        (1 / 2 + α / 4 - γ / 4 + (m : ℂ)) / ((1 + α / 2 + (m : ℂ)) * ((m : ℂ) + 1)) := by
      have hden' : (2 * (m : ℂ) + 2) * (2 * (m : ℂ) + 2 + α) ≠ 0 := hcast2m ▸ hden_bhe
      rw [div_eq_div_iff hden' (mul_ne_zero (hα2 m) (by norm_cast))]; ring
    calc (2 * (2 * (m : ℂ)) - (γ - α - 2)) * (P / (Q * (m ! : ℂ))) /
          ((2 * (m : ℂ) + 2) * (2 * (m : ℂ) + 2 + α))
        = ((2 * (2 * (m : ℂ)) - (γ - α - 2)) /
            ((2 * (m : ℂ) + 2) * (2 * (m : ℂ) + 2 + α))) * (P / (Q * (m ! : ℂ))) := by ring
      _ = ((1 / 2 + α / 4 - γ / 4 + (m : ℂ)) / ((1 + α / 2 + (m : ℂ)) * ((m : ℂ) + 1))) *
            (P / (Q * (m ! : ℂ))) := by rw [hstep]
      _ = P * (1 / 2 + α / 4 - γ / 4 + (m : ℂ)) /
            (Q * (1 + α / 2 + (m : ℂ)) * (((m : ℂ) + 1) * (m ! : ℂ))) := by
            rw [div_mul_div_comm]; congr 1 <;> ring

/-- **Kummer specialization of the biconfluent Heun function**: when `β = 0` and `δ = 0`
(assuming `α + n + 1 ≠ 0` and `1 + α / 2 + n ≠ 0` for all `n : ℕ`),
`H(α, 0, γ, 0; z) = ₁F₁(1 / 2 + α / 4 - γ / 4; 1 + α / 2; z ^ 2)`. -/
theorem biconfluentHeun_zero_zero {α : ℂ} (hα : ∀ n : ℕ, α + (n : ℂ) + 1 ≠ 0)
    (hα2 : ∀ n : ℕ, 1 + α / 2 + (n : ℂ) ≠ 0) (γ z : ℂ) :
    biconfluentHeun α 0 γ 0 z =
      Complex.kummerM (1 / 2 + α / 4 - γ / 4) (1 + α / 2) (z ^ 2) := by
  have heven : HasSum (fun m : ℕ ↦ biconfluentHeunCoeff α 0 γ 0 (2 * m) * z ^ (2 * m))
      (Complex.kummerM (1 / 2 + α / 4 - γ / 4) (1 + α / 2) (z ^ 2)) :=
    (Complex.hasSum_kummerM (1 / 2 + α / 4 - γ / 4) hα2 (z ^ 2)).congr_fun fun m ↦ by
      rw [biconfluentHeunCoeff_zero_zero_even hα hα2 γ m, pow_mul]
  have hodd : HasSum (fun m : ℕ ↦ biconfluentHeunCoeff α 0 γ 0 (2 * m + 1) * z ^ (2 * m + 1))
      (0 : ℂ) := by simp [biconfluentHeunCoeff_zero_zero_odd hα γ]
  have htot := HasSum.even_add_odd
    (f := fun k : ℕ ↦ biconfluentHeunCoeff α 0 γ 0 k * z ^ k) heven hodd
  rw [add_zero] at htot; exact (hasSum_biconfluentHeun hα 0 γ 0 z).unique htot

private lemma ring_choose_add_mul_ascPochhammer_neg_nat {K : Type*} [Field K] [CharZero K]
    {α : K} {n : ℕ} (hα : ∀ j < n, α + 1 + (j : K) ≠ 0) {k : ℕ} (hk : k ≤ n) :
    Ring.choose (α + (n : K)) n * ((ascPochhammer K k).eval (-(n : K)) /
        ((ascPochhammer K k).eval (α + 1) * (k ! : K))) =
      (-1 : K) ^ k * Ring.choose (α + (n : K)) (n - k) / (k ! : K) := by
  have hpoch_neg : (ascPochhammer K k).eval (-(n : K)) =
      (-1 : K) ^ k * ((n ! : K) / ((n - k)! : K)) := by
    clear * - hk; induction k with
    | zero => simp [div_self (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n ! : K) ≠ 0)]
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      have hfac_n : ((n - k)! : K) = (((n - k : ℕ) : K)) * ((n - (k + 1))! : K) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hcast_sub : ((n - k : ℕ) : K) = (n : K) - (k : K) := Nat.cast_sub hk_le
      have hsub_ne' : (n : K) - (k : K) ≠ 0 :=
        hcast_sub ▸ (by exact_mod_cast (by omega : n - k ≠ 0))
      have hneg : -(n : K) + (k : K) = -((n : K) - (k : K)) := by ring
      rw [ascPochhammer_succ_eval, ih hk_le, pow_succ, hneg, hfac_n, hcast_sub]
      field_simp [hsub_ne',
        (Nat.cast_ne_zero.mpr (n - (k + 1)).factorial_ne_zero : ((n - (k + 1))! : K) ≠ 0)]
  have hfac_choose : (n ! : K) * Ring.choose (α + (n : K)) n =
      (ascPochhammer K n).eval (α + 1) := by
    have h1 : (n ! : K) * Ring.multichoose (α + 1) n = (ascPochhammer ℕ n).smeval (α + 1) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1) n
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
    simpa [show α + 1 + (n : K) - 1 = α + (n : K) by ring] using h1
  have hmul_poch : (ascPochhammer K k).eval (α + 1) *
      (ascPochhammer K (n - k)).eval (α + 1 + (k : K)) =
      (ascPochhammer K n).eval (α + 1) := by
    have h := congrArg (eval (α + 1)) (ascPochhammer_mul K k (n - k))
    rwa [eval_mul, show (X + (k : K[X])) = (X + (k : ℕ[X])).map (algebraMap ℕ K) by simp,
      ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast, Nat.add_sub_of_le hk] at h
  have hshift_choose : ((n - k)! : K) * Ring.choose (α + (n : K)) (n - k) =
      (ascPochhammer K (n - k)).eval (α + 1 + (k : K)) := by
    have h1 : ((n - k)! : K) * Ring.multichoose (α + 1 + (k : K)) (n - k) =
        (ascPochhammer ℕ (n - k)).smeval (α + 1 + (k : K)) := by
      simpa [nsmul_eq_mul] using
        Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1 + (k : K)) (n - k)
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1
    have hcast : α + 1 + (k : K) + ((n - k : ℕ) : K) - 1 = α + (n : K) := by
      rw [Nat.cast_sub hk]; ring
    rwa [hcast] at h1
  have hpoch_k_ne : (ascPochhammer K k).eval (α + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, hj_lt, hj_eq⟩
    apply hα j (lt_of_lt_of_le hj_lt hk)
    calc α + 1 + (j : K) = α + 1 + -(α + 1) := by rw [hj_eq]
      _ = 0 := by ring
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hmain : Ring.choose (α + (n : K)) n * (n ! : K) =
      (ascPochhammer K k).eval (α + 1) * Ring.choose (α + (n : K)) (n - k) * ((n - k)! : K) := by
    calc Ring.choose (α + (n : K)) n * (n ! : K)
        = (ascPochhammer K n).eval (α + 1) := by linear_combination hfac_choose
      _ = (ascPochhammer K k).eval (α + 1) *
            (ascPochhammer K (n - k)).eval (α + 1 + (k : K)) := hmul_poch.symm
      _ = (ascPochhammer K k).eval (α + 1) * Ring.choose (α + (n : K)) (n - k) *
            ((n - k)! : K) := by rw [← hshift_choose]; ring
  rw [hpoch_neg, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero hpoch_k_ne hk_ne) hk_ne]
  calc Ring.choose (α + (n : K)) n * ((-1 : K) ^ k * ((n ! : K) / ((n - k)! : K))) * (k ! : K)
      = (-1 : K) ^ k * (Ring.choose (α + (n : K)) n * (n ! : K)) * (k ! : K) / ((n - k)! : K) := by
          ring
    _ = (-1 : K) ^ k *
          ((ascPochhammer K k).eval (α + 1) * Ring.choose (α + (n : K)) (n - k) * ((n - k)! : K)) *
          (k ! : K) / ((n - k)! : K) := by rw [hmain]
    _ = (-1 : K) ^ k * Ring.choose (α + (n : K)) (n - k) *
          ((ascPochhammer K k).eval (α + 1) * (k ! : K)) * (((n - k)! : K) / ((n - k)! : K)) := by
          ring
    _ = (-1 : K) ^ k * Ring.choose (α + (n : K)) (n - k) *
          ((ascPochhammer K k).eval (α + 1) * (k ! : K)) := by rw [div_self hnk_ne, mul_one]

/-- **Kummer-to-Laguerre polynomial bridge (cleared binomial factor)**: when `α + 1 + j ≠ 0`
for all `j < n`, `Ring.choose (α + n) n * ₁F₁(-n; α + 1; z) = L_n^{(α)}(z)`. -/
theorem ascPochhammer_mul_kummerM_neg_nat {α : ℂ} {n : ℕ}
    (hα : ∀ j < n, α + 1 + (j : ℂ) ≠ 0) (z : ℂ) :
    Ring.choose (α + (n : ℂ)) n * Complex.kummerM (-(n : ℂ)) (α + 1) z =
      Polynomial.aeval z (Polynomial.genLaguerre ℂ α n) := by
  have hzero_tail : ∀ k ∉ range (n + 1),
      (ascPochhammer ℂ k).eval (-(n : ℂ)) / ((ascPochhammer ℂ k).eval (α + 1) * (k ! : ℂ)) *
        z ^ k = 0 := fun k hk ↦ by
    have hgt : n < k := by have := mem_range.not.mp hk; omega
    have hzero : (ascPochhammer ℂ k).eval (-(n : ℂ)) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨n, hgt, by simp⟩
    simp [hzero]
  have hsum : HasSum (fun k : ℕ ↦
      (ascPochhammer ℂ k).eval (-(n : ℂ)) / ((ascPochhammer ℂ k).eval (α + 1) * (k ! : ℂ)) *
        z ^ k) (Complex.kummerM (-(n : ℂ)) (α + 1) z) := by
    rw [Complex.kummerM_def]; exact (summable_of_ne_finset_zero hzero_tail).hasSum
  have htrunc := hsum.unique (hasSum_sum_of_ne_finset_zero hzero_tail)
  rw [htrunc, mul_sum, Polynomial.coe_aeval_eq_eval, Polynomial.genLaguerre_def,
    Polynomial.eval_finsetSum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← ring_choose_add_mul_ascPochhammer_neg_nat hα hkn]; ring

/-- **Kummer-to-Laguerre bridge (division form)**: when `α + 1 + j ≠ 0` for all `j ≤ n` (or
equivalently `Ring.choose (α + n) n ≠ 0` and `∀ j < n, α + 1 + j ≠ 0`),
`₁F₁(-n; α + 1; z) = L_n^{(α)}(z) / Ring.choose (α + n) n`. -/
theorem kummerM_neg_nat_eq_genLaguerre {α : ℂ} {n : ℕ}
    (hα : ∀ j < n, α + 1 + (j : ℂ) ≠ 0) (hchoose : Ring.choose (α + (n : ℂ)) n ≠ 0)
    (z : ℂ) :
    Complex.kummerM (-(n : ℂ)) (α + 1) z =
      Polynomial.aeval z (Polynomial.genLaguerre ℂ α n) / Ring.choose (α + (n : ℂ)) n := by
  rw [eq_div_iff hchoose, mul_comm]; exact ascPochhammer_mul_kummerM_neg_nat hα z

end KummerAndLaguerre

/-! ### Polynomial truncation necessary conditions -/

section PolynomialConditions

/-- **Degree quantization for polynomial solutions of the biconfluent Heun ODE**: if a nonzero
polynomial `P : ℂ[X]` solves
`z * P''(z) + (1 + α - β * z - 2 * z ^ 2) * P'(z) +`
`((γ - α - 2) * z - (δ + (1 + α) * β) / 2) * P(z) = 0` for all `z : ℂ`, then
`γ - α - 2 = 2 * (P.natDegree : ℂ)`. -/
theorem bhe_poly_deg_cond {α β γ δ : ℂ} {P : ℂ[X]} (hP : P ≠ 0)
    (hODE : ∀ z : ℂ,
      z * deriv (deriv (fun w : ℂ ↦ P.eval w)) z +
        (1 + α - β * z - 2 * z ^ 2) * deriv (fun w : ℂ ↦ P.eval w) z +
        ((γ - α - 2) * z - (δ + (1 + α) * β) / 2) * P.eval z = 0) :
    γ - α - 2 = 2 * (P.natDegree : ℂ) := by
  let Q : ℂ[X] :=
    X * P.derivative.derivative + (C (1 + α) - C β * X - C 2 * X ^ 2) * P.derivative +
      (C (γ - α - 2) * X - C ((δ + (1 + α) * β) / 2)) * P
  have hQ_zero : Q = 0 := Polynomial.zero_of_eval_zero Q fun z ↦ by
    have hd1 : (fun w : ℂ ↦ deriv (fun u : ℂ ↦ P.eval u) w) =
        fun w : ℂ ↦ P.derivative.eval w := funext fun _ ↦ Polynomial.deriv P
    have hd2 : deriv (deriv (fun w : ℂ ↦ P.eval w)) z = P.derivative.derivative.eval z := by
      change deriv (fun w : ℂ ↦ deriv (fun u : ℂ ↦ P.eval u) w) z = _
      rw [hd1]; exact Polynomial.deriv P.derivative
    dsimp only [Q]
    simp only [eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_pow, ← hd2, ← Polynomial.deriv P]
    exact hODE z
  have hcoeff : Q.coeff (P.natDegree + 1) = 0 := by rw [hQ_zero, coeff_zero]
  set d : ℕ := P.natDegree
  have hc_lt1 : P.coeff (d + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hc_lt2 : P.coeff (d + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hP_lead : P.coeff d = P.leadingCoeff := coeff_natDegree
  have hQ_coeff : Q.coeff (d + 1) = (-2 * (d : ℂ) + (γ - α - 2)) * P.leadingCoeff := by
    dsimp only [Q]; simp only [coeff_add, sub_mul, coeff_sub, mul_assoc]
    have h1 : (X * P.derivative.derivative).coeff (d + 1) = 0 := by
      rw [coeff_X_mul, coeff_derivative, coeff_derivative, hc_lt2]; ring
    have h2 : (C (1 + α) * P.derivative).coeff (d + 1) = 0 := by
      rw [coeff_C_mul, coeff_derivative, hc_lt2]; ring
    have h3 : (C β * (X * P.derivative)).coeff (d + 1) = 0 := by
      rw [coeff_C_mul, coeff_X_mul, coeff_derivative, hc_lt1]; ring
    have h4 : (C 2 * (X ^ 2 * P.derivative)).coeff (d + 1) = 2 * (d : ℂ) * P.leadingCoeff := by
      cases hd : d with
      | zero =>
        rw [coeff_C_mul, show X ^ 2 * P.derivative = X * (X * P.derivative) by ring,
          coeff_X_mul, coeff_X_mul_zero]; simp
      | succ m =>
        rw [coeff_C_mul, show X ^ 2 * P.derivative = X * (X * P.derivative) by ring,
          coeff_X_mul, coeff_X_mul, coeff_derivative, show m + 1 = d from hd.symm, hP_lead]
        have hdm : ((m : ℂ) + 1) = (d : ℂ) := by
          simpa [Nat.cast_add] using congrArg (Nat.cast : ℕ → ℂ) hd.symm
        rw [hdm]; ring
    have h5 : (C (γ - α - 2) * (X * P)).coeff (d + 1) = (γ - α - 2) * P.leadingCoeff := by
      rw [coeff_C_mul, coeff_X_mul, ← hP_lead]
    have h6 : (C ((δ + (1 + α) * β) / 2) * P).coeff (d + 1) = 0 := by
      rw [coeff_C_mul, hc_lt1, mul_zero]
    rw [h1, h2, h3, h4, h5, h6]; ring
  rw [hQ_coeff, mul_eq_zero] at hcoeff
  linear_combination hcoeff.resolve_right (leadingCoeff_ne_zero.mpr hP)

/-- **Constant-solution condition for the biconfluent Heun ODE**: if a nonzero constant polynomial
`Polynomial.C c` (`c ≠ 0`) solves the biconfluent Heun ODE for all `z : ℂ`, then
`δ + (1 + α) * β = 0`. -/
theorem bhe_const_cond {α β γ δ c : ℂ} (hc : c ≠ 0)
    (hODE : ∀ z : ℂ,
      z * deriv (deriv (fun w : ℂ ↦ (C c).eval w)) z +
        (1 + α - β * z - 2 * z ^ 2) * deriv (fun w : ℂ ↦ (C c).eval w) z +
        ((γ - α - 2) * z - (δ + (1 + α) * β) / 2) * (C c).eval z = 0) :
    δ + (1 + α) * β = 0 := by
  have h0 := hODE 0
  have hd : deriv (fun w : ℂ ↦ (C c).eval w) = fun _ ↦ (0 : ℂ) :=
    funext fun _ ↦ by simp [deriv_const']
  rw [hd] at h0
  simp only [eval_C, deriv_const', mul_zero, add_zero, zero_add, sub_zero, zero_sub] at h0
  have hdiv : -((δ + (1 + α) * β) / 2) * c = 0 := by simpa using h0
  have hhalf : (δ + (1 + α) * β) / 2 = 0 := by
    linear_combination -((mul_eq_zero.mp hdiv).resolve_right hc)
  linear_combination 2 * hhalf

end PolynomialConditions

/-! ### Real coefficient positivity and super-exponential growth -/

section RealPositivityGrowth

/-- **Strict positivity of real biconfluent Heun coefficients**: when `0 ≤ α`, `0 < β`, `0 < δ`,
and `γ = α + 2`, every real coefficient `biconfluentHeunCoeff α β (α + 2) δ k` is strictly
positive. -/
theorem biconfluentHeunCoeff_real_pos_of_pos {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : 0 < δ) (k : ℕ) :
    0 < biconfluentHeunCoeff α β (α + 2) δ k := by
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · rw [biconfluentHeunCoeff_zero]; norm_num
    · rw [biconfluentHeunCoeff_one]; positivity
    · rw [biconfluentHeunCoeff_succ_succ]
      have hk1 : 0 < biconfluentHeunCoeff α β (α + 2) δ (k + 1) := ih (k + 1) (by omega)
      have hk0 : 0 < biconfluentHeunCoeff α β (α + 2) δ k := ih k (by omega)
      have h2 : 0 ≤ 2 * (k : ℝ) - (α + 2 - α - 2) := by
        rw [show α + 2 - α - 2 = 0 by ring, sub_zero]; positivity
      have h1 : 0 < β * ((k : ℝ) + 1) + (δ + (1 + α) * β) / 2 := by positivity
      have hnum : 0 < (β * ((k : ℝ) + 1) + (δ + (1 + α) * β) / 2) *
          biconfluentHeunCoeff α β (α + 2) δ (k + 1) +
          (2 * (k : ℝ) - (α + 2 - α - 2)) * biconfluentHeunCoeff α β (α + 2) δ k := by
        linarith [mul_pos h1 hk1, mul_nonneg h2 hk0.le]
      exact div_pos hnum (by positivity)

private lemma biconfluentHeunCoeff_ofReal (α β γ δ : ℝ) (k : ℕ) :
    ((biconfluentHeunCoeff α β γ δ k : ℝ) : ℂ) =
      biconfluentHeunCoeff (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) k := by
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · simp [biconfluentHeunCoeff_zero]
    · simp [biconfluentHeunCoeff_one]
    · have ih1 := ih (k + 1) (by omega); have ih0 := ih k (by omega)
      simp only [biconfluentHeunCoeff_succ_succ]; push_cast; rw [ih1, ih0]

private lemma biconfluentHeun_ofReal_re (α β γ δ : ℝ)
    (hα : ∀ n : ℕ, (α : ℂ) + (n : ℂ) + 1 ≠ 0) (r : ℝ) :
    (biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) (r : ℂ)).re =
      ∑' k : ℕ, biconfluentHeunCoeff α β γ δ k * r ^ k := by
  have hsum : HasSum (fun k : ℕ ↦ ((biconfluentHeunCoeff α β γ δ k * r ^ k : ℝ) : ℂ))
      (biconfluentHeun (α : ℂ) (β : ℂ) (γ : ℂ) (δ : ℂ) (r : ℂ)) :=
    (hasSum_biconfluentHeun hα (β : ℂ) (γ : ℂ) (δ : ℂ) (r : ℂ)).congr_fun fun k ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, biconfluentHeunCoeff_ofReal]
  exact (Complex.hasSum_re hsum).tsum_eq.symm

private lemma biconfluentHeunCoeff_even_tail_lower_bound {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∃ c₀ > (0 : ℝ), ∀ n : ℕ, N₀ ≤ n →
      c₀ * ((3 / 4 : ℝ) ^ n / ((n ! : ℕ) : ℝ)) ≤ biconfluentHeunCoeff α β (α + 2) δ (2 * n) := by
  set N₀ : ℕ := ⌈3 + 2 * α⌉₊ + 1
  have hN₀_ge : 3 + 2 * α ≤ (N₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  set c₀ : ℝ := biconfluentHeunCoeff α β (α + 2) δ (2 * N₀) * ((N₀ ! : ℕ) : ℝ) / (3 / 4 : ℝ) ^ N₀
  have hcN₀ := biconfluentHeunCoeff_real_pos_of_pos hα hβ hδ (2 * N₀)
  refine ⟨N₀, c₀, by positivity, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + N₀ := ⟨n - N₀, by omega⟩
  induction m with
  | zero =>
    rw [zero_add]; dsimp only [c₀]
    field_simp [show (((N₀ ! : ℕ) : ℝ)) ≠ 0 by positivity, show (3 / 4 : ℝ) ^ N₀ ≠ 0 by positivity]
    exact le_rfl
  | succ m ih =>
    set k : ℕ := m + N₀
    have hk_ge : 3 + 2 * α ≤ (k : ℝ) := hN₀_ge.trans (by exact_mod_cast Nat.le_add_left N₀ m)
    have hrec := biconfluentHeunCoeff_succ_succ α β (α + 2) δ (2 * k)
    have hpos1 := biconfluentHeunCoeff_real_pos_of_pos hα hβ hδ (2 * k + 1)
    have hpos0 := biconfluentHeunCoeff_real_pos_of_pos hα hβ hδ (2 * k)
    have hβterm : 0 ≤ (β * (((2 * k : ℕ) : ℝ) + 1) + (δ + (1 + α) * β) / 2) *
        biconfluentHeunCoeff α β (α + 2) δ (2 * k + 1) := by positivity
    have hden_pos : 0 < (((2 * k : ℕ) : ℝ) + 2) * (((2 * k : ℕ) : ℝ) + 2 + α) := by positivity
    have hstep : (2 * ((2 * k : ℕ) : ℝ)) * biconfluentHeunCoeff α β (α + 2) δ (2 * k) /
        ((((2 * k : ℕ) : ℝ) + 2) * (((2 * k : ℕ) : ℝ) + 2 + α)) ≤
        biconfluentHeunCoeff α β (α + 2) δ (2 * (k + 1)) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, hrec]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      rw [show α + 2 - α - 2 = 0 by ring, sub_zero]; linarith
    have hratio : (3 / 4 : ℝ) / ((k : ℝ) + 1) ≤
        2 * ((2 * k : ℕ) : ℝ) / ((((2 * k : ℕ) : ℝ) + 2) * (((2 * k : ℕ) : ℝ) + 2 + α)) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]; push_cast; nlinarith
    have hmul_step : (3 / 4 : ℝ) / ((k : ℝ) + 1) * biconfluentHeunCoeff α β (α + 2) δ (2 * k) ≤
        biconfluentHeunCoeff α β (α + 2) δ (2 * (k + 1)) := by
      calc (3 / 4 : ℝ) / ((k : ℝ) + 1) * biconfluentHeunCoeff α β (α + 2) δ (2 * k)
          ≤ (2 * ((2 * k : ℕ) : ℝ) /
              ((((2 * k : ℕ) : ℝ) + 2) * (((2 * k : ℕ) : ℝ) + 2 + α))) *
                biconfluentHeunCoeff α β (α + 2) δ (2 * k) :=
            mul_le_mul_of_nonneg_right hratio hpos0.le
        _ = 2 * ((2 * k : ℕ) : ℝ) * biconfluentHeunCoeff α β (α + 2) δ (2 * k) /
              ((((2 * k : ℕ) : ℝ) + 2) * (((2 * k : ℕ) : ℝ) + 2 + α)) := by ring
        _ ≤ biconfluentHeunCoeff α β (α + 2) δ (2 * (k + 1)) := hstep
    have hfac : (((k + 1)! : ℕ) : ℝ) = ((k : ℝ) + 1) * ((k ! : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hnext : c₀ * ((3 / 4 : ℝ) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) ≤
        biconfluentHeunCoeff α β (α + 2) δ (2 * (k + 1)) := by
      calc c₀ * ((3 / 4 : ℝ) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ))
          = ((3 / 4 : ℝ) / ((k : ℝ) + 1)) * (c₀ * ((3 / 4 : ℝ) ^ k / ((k ! : ℕ) : ℝ))) := by
              rw [hfac, pow_succ]
              field_simp [show (k : ℝ) + 1 ≠ 0 by positivity,
                show ((k ! : ℕ) : ℝ) ≠ 0 by positivity]
        _ ≤ ((3 / 4 : ℝ) / ((k : ℝ) + 1)) * biconfluentHeunCoeff α β (α + 2) δ (2 * k) := by
            have := ih (by omega); gcongr
        _ ≤ biconfluentHeunCoeff α β (α + 2) δ (2 * (k + 1)) := hmul_step
    simpa [k, Nat.succ_add] using hnext

/-- **Real super-exponential lower bound**: for real `0 ≤ α`, `0 < β`, `0 < δ`, and `γ = α + 2`,
there exist `c₀ > 0` and `N₀ : ℕ` such that for all `0 ≤ r`,
`c₀ * (Real.exp ((3 / 4) * r ^ 2) - ∑ n ∈ range N₀, ((3 / 4) * r ^ 2) ^ n / (n ! : ℝ)) ≤`
`(biconfluentHeun α β (α + 2) δ r).re`. -/
theorem biconfluentHeun_real_lower_bound {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∃ c₀ > (0 : ℝ), ∀ r : ℝ, 0 ≤ r →
      c₀ * (Real.exp (3 / 4 * r ^ 2) -
        ∑ n ∈ range N₀, (3 / 4 * r ^ 2) ^ n / ((n ! : ℕ) : ℝ)) ≤
        (biconfluentHeun (α : ℂ) (β : ℂ) ((α + 2 : ℝ) : ℂ) (δ : ℂ) (r : ℂ)).re := by
  obtain ⟨N₀, c₀, hc₀, htail⟩ := biconfluentHeunCoeff_even_tail_lower_bound hα hβ hδ
  refine ⟨N₀, c₀, hc₀, fun r hr ↦ ?_⟩
  have hαC : ∀ n : ℕ, (α : ℂ) + (n : ℂ) + 1 ≠ 0 := fun n h ↦ by
    have hre := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.one_re,
      Complex.zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [biconfluentHeun_ofReal_re α β (α + 2) δ hαC r]
  have hs_all : Summable fun k : ℕ ↦ biconfluentHeunCoeff α β (α + 2) δ k * r ^ k := by
    have hsumC := summable_biconfluentHeun hαC (β : ℂ) ((α + 2 : ℝ) : ℂ) (δ : ℂ) (r : ℂ)
    refine Summable.of_norm_bounded hsumC.norm fun k ↦ ?_
    rw [← biconfluentHeunCoeff_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.norm_real]
  have hs_even : Summable fun n : ℕ ↦ biconfluentHeunCoeff α β (α + 2) δ (2 * n) * r ^ (2 * n) :=
    hs_all.comp_injective fun a b hab ↦ by omega
  have hs_odd : Summable fun n : ℕ ↦
      biconfluentHeunCoeff α β (α + 2) δ (2 * n + 1) * r ^ (2 * n + 1) :=
    hs_all.comp_injective fun a b hab ↦ by omega
  have hsplit : (∑' n : ℕ, biconfluentHeunCoeff α β (α + 2) δ (2 * n) * r ^ (2 * n)) ≤
      ∑' k : ℕ, biconfluentHeunCoeff α β (α + 2) δ k * r ^ k := by
    have hte := tsum_even_add_odd
      (f := fun k : ℕ ↦ biconfluentHeunCoeff α β (α + 2) δ k * r ^ k) hs_even hs_odd
    have hodd_nn : 0 ≤ ∑' n : ℕ,
        biconfluentHeunCoeff α β (α + 2) δ (2 * n + 1) * r ^ (2 * n + 1) :=
      tsum_nonneg fun n ↦ mul_nonneg (biconfluentHeunCoeff_real_pos_of_pos hα hβ hδ _).le
        (pow_nonneg hr _)
    linarith
  have hexp := Real.summable_pow_div_factorial (3 / 4 * r ^ 2)
  have hshift_exp : ∑' m : ℕ, (3 / 4 * r ^ 2) ^ (m + N₀) / (((m + N₀)! : ℕ) : ℝ) =
      Real.exp (3 / 4 * r ^ 2) - ∑ n ∈ range N₀, (3 / 4 * r ^ 2) ^ n / ((n ! : ℕ) : ℝ) := by
    have h := hexp.sum_add_tsum_nat_add N₀
    have hexp_sum : (∑' n : ℕ, (3 / 4 * r ^ 2) ^ n / ((n ! : ℕ) : ℝ)) =
        Real.exp (3 / 4 * r ^ 2) := by
      rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (3 / 4 * r ^ 2)).tsum_eq
    rw [hexp_sum] at h; linarith
  have hs_even_shift : Summable fun m : ℕ ↦
      biconfluentHeunCoeff α β (α + 2) δ (2 * (m + N₀)) * r ^ (2 * (m + N₀)) :=
    hs_even.comp_injective fun a b hab ↦ by omega
  have heven_ge : (∑' m : ℕ,
      biconfluentHeunCoeff α β (α + 2) δ (2 * (m + N₀)) * r ^ (2 * (m + N₀))) ≤
      ∑' n : ℕ, biconfluentHeunCoeff α β (α + 2) δ (2 * n) * r ^ (2 * n) := by
    rw [← hs_even.sum_add_tsum_nat_add N₀]
    have hhead : 0 ≤ ∑ n ∈ range N₀, biconfluentHeunCoeff α β (α + 2) δ (2 * n) * r ^ (2 * n) :=
      sum_nonneg fun n _ ↦ mul_nonneg (biconfluentHeunCoeff_real_pos_of_pos hα hβ hδ _).le
        (pow_nonneg hr _)
    linarith
  have hterm : ∀ m : ℕ,
      c₀ * ((3 / 4 * r ^ 2) ^ (m + N₀) / (((m + N₀)! : ℕ) : ℝ)) ≤
        biconfluentHeunCoeff α β (α + 2) δ (2 * (m + N₀)) * r ^ (2 * (m + N₀)) := fun m ↦ by
    have htail_m := htail (m + N₀) (Nat.le_add_left N₀ m)
    rw [show (3 / 4 * r ^ 2) ^ (m + N₀) = (3 / 4 : ℝ) ^ (m + N₀) * r ^ (2 * (m + N₀)) by
      rw [mul_pow, pow_mul]]
    calc c₀ * ((3 / 4 : ℝ) ^ (m + N₀) * r ^ (2 * (m + N₀)) / (((m + N₀)! : ℕ) : ℝ))
        = (c₀ * ((3 / 4 : ℝ) ^ (m + N₀) / (((m + N₀)! : ℕ) : ℝ))) * r ^ (2 * (m + N₀)) := by ring
      _ ≤ biconfluentHeunCoeff α β (α + 2) δ (2 * (m + N₀)) * r ^ (2 * (m + N₀)) :=
          mul_le_mul_of_nonneg_right htail_m (pow_nonneg hr _)
  calc c₀ * (Real.exp (3 / 4 * r ^ 2) -
          ∑ n ∈ range N₀, (3 / 4 * r ^ 2) ^ n / ((n ! : ℕ) : ℝ))
      = ∑' m : ℕ, c₀ * ((3 / 4 * r ^ 2) ^ (m + N₀) / (((m + N₀)! : ℕ) : ℝ)) := by
          rw [← hshift_exp, tsum_mul_left]
    _ ≤ ∑' m : ℕ, biconfluentHeunCoeff α β (α + 2) δ (2 * (m + N₀)) * r ^ (2 * (m + N₀)) :=
          ((hexp.comp_injective fun a b hab ↦ by omega).mul_left c₀).tsum_le_tsum
            hterm hs_even_shift
    _ ≤ ∑' n : ℕ, biconfluentHeunCoeff α β (α + 2) δ (2 * n) * r ^ (2 * n) := heven_ge
    _ ≤ ∑' k : ℕ, biconfluentHeunCoeff α β (α + 2) δ k * r ^ k := hsplit

/-- **Super-exponential divergence along the positive real axis**: when `0 ≤ α`, `0 < β`,
`0 < δ`, and `γ = α + 2`, for every `κ : ℝ`,
`Real.exp (-(r ^ 2 / 2 + κ * r)) * (biconfluentHeun α β (α + 2) δ r).re → +∞` as `r → +∞`. -/
theorem tendsto_exp_neg_mul_biconfluentHeun_atTop {α β δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hδ : 0 < δ) (κ : ℝ) :
    Tendsto (fun r : ℝ ↦ Real.exp (-(r ^ 2 / 2 + κ * r)) *
      (biconfluentHeun (α : ℂ) (β : ℂ) ((α + 2 : ℝ) : ℂ) (δ : ℂ) (r : ℂ)).re)
      atTop atTop := by
  obtain ⟨N₀, c₀, hc₀, hlow⟩ := biconfluentHeun_real_lower_bound hα hβ hδ
  have heq : (fun r : ℝ ↦ Real.exp (-(r ^ 2 / 2 + κ * r)) *
      (c₀ * (Real.exp (3 / 4 * r ^ 2) -
        ∑ n ∈ range N₀, (3 / 4 * r ^ 2) ^ n / ((n ! : ℕ) : ℝ)))) =
      fun r : ℝ ↦ c₀ * (Real.exp (r ^ 2 / 4 - κ * r) -
        ∑ n ∈ range N₀, ((3 / 4 : ℝ) ^ n / ((n ! : ℕ) : ℝ)) *
          (r ^ (2 * n) * Real.exp (-(r ^ 2 / 2 + κ * r)))) := by
    ext r
    have h1 : Real.exp (-(r ^ 2 / 2 + κ * r)) * Real.exp (3 / 4 * r ^ 2) =
        Real.exp (r ^ 2 / 4 - κ * r) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(r ^ 2 / 2 + κ * r)) *
          ∑ n ∈ range N₀, (3 / 4 * r ^ 2) ^ n / ((n ! : ℕ) : ℝ) =
        ∑ n ∈ range N₀, ((3 / 4 : ℝ) ^ n / ((n ! : ℕ) : ℝ)) *
          (r ^ (2 * n) * Real.exp (-(r ^ 2 / 2 + κ * r))) := by
      rw [mul_sum]; refine sum_congr rfl fun n _ ↦ ?_; rw [mul_pow, pow_mul]; ring
    calc Real.exp (-(r ^ 2 / 2 + κ * r)) *
          (c₀ * (Real.exp (3 / 4 * r ^ 2) -
            ∑ n ∈ range N₀, (3 / 4 * r ^ 2) ^ n / ((n ! : ℕ) : ℝ)))
        = c₀ * (Real.exp (-(r ^ 2 / 2 + κ * r)) * Real.exp (3 / 4 * r ^ 2) -
            Real.exp (-(r ^ 2 / 2 + κ * r)) *
              ∑ n ∈ range N₀, (3 / 4 * r ^ 2) ^ n / ((n ! : ℕ) : ℝ)) := by ring
      _ = _ := by rw [h1, h2]
  have hexp_top : Tendsto (fun r : ℝ ↦ Real.exp (r ^ 2 / 4 - κ * r)) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦ ?_)
    refine ⟨max 1 (4 * |κ| + 4 * max b 0 + 1), fun r hr ↦ ?_⟩
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
    have hr2 : 4 * |κ| + 4 * max b 0 + 1 ≤ r := (le_max_right _ _).trans hr
    have hkr : κ * r ≤ |κ| * r := mul_le_mul_of_nonneg_right (le_abs_self κ) (by linarith)
    have hsq : (4 * |κ| + 4 * max b 0 + 1) * r ≤ r * r :=
      mul_le_mul_of_nonneg_right hr2 (by linarith)
    have hb0 : b ≤ max b 0 := le_max_left _ _; have hmax0 : 0 ≤ max b 0 := le_max_right _ _
    nlinarith [show r ^ 2 = r * r by ring]
  have hpoly_zero : Tendsto (fun r : ℝ ↦ ∑ n ∈ range N₀,
      ((3 / 4 : ℝ) ^ n / ((n ! : ℕ) : ℝ)) *
        (r ^ (2 * n) * Real.exp (-(r ^ 2 / 2 + κ * r)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _n ∈ range N₀, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun n _ ↦ ?_
    rw [show (0 : ℝ) = ((3 / 4 : ℝ) ^ n / ((n ! : ℕ) : ℝ)) * 0 by ring]
    refine Tendsto.const_mul _ ?_
    have hle : ∀ᶠ r : ℝ in atTop,
        0 ≤ r ^ (2 * n) * Real.exp (-(r ^ 2 / 2 + κ * r)) ∧
          r ^ (2 * n) * Real.exp (-(r ^ 2 / 2 + κ * r)) ≤ r ^ (2 * n) * Real.exp (-r) := by
      filter_upwards [eventually_ge_atTop (max 0 (2 * (|κ| + 1)))] with r hr
      have hr0 : 0 ≤ r := (le_max_left _ _).trans hr
      have hrk : 2 * (|κ| + 1) ≤ r := (le_max_right _ _).trans hr
      refine ⟨by positivity, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hr0 _)⟩
      have hkr : -κ * r ≤ |κ| * r := mul_le_mul_of_nonneg_right (neg_le_abs κ) hr0
      nlinarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * n))
      (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)
  have hmain : Tendsto (fun r : ℝ ↦ Real.exp (-(r ^ 2 / 2 + κ * r)) *
      (c₀ * (Real.exp (3 / 4 * r ^ 2) -
        ∑ n ∈ range N₀, (3 / 4 * r ^ 2) ^ n / ((n ! : ℕ) : ℝ)))) atTop atTop := by
    rw [heq]; exact (hexp_top.atTop_add hpoly_zero.neg).const_mul_atTop hc₀
  refine Filter.tendsto_atTop_mono' atTop ?_ hmain
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact mul_le_mul_of_nonneg_left (hlow r hr) (Real.exp_pos _).le

end RealPositivityGrowth

end SpecialFunctions
