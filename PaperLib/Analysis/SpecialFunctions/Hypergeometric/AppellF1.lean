module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Appell's First Two-Variable Hypergeometric Function `F₁`

This module develops the algebraic and analytic theory of Appell's first two-variable
hypergeometric series
`F₁(α; β, β'; γ; x, y) = ∑_{m, n ≥ 0} ((α)_{m + n} (β)_m (β')_n / ((γ)_{m + n} m! n!)) x^m y^n`
on top of `ascPochhammer` and `ordinaryHypergeometric` (`₂F₁`):

1. **Coefficients and series carrier**: universe-polymorphic coefficient `appellF1Coeff` and
   two-variable series `appellF1`, together with joint parameter-variable swap symmetry
   `appellF1_symm` and boundary specializations to `ordinaryHypergeometric`.
2. **Bidisc convergence and iterated summation**: absolute summability on the open unit bidisc
   `‖x‖ < 1`, `‖y‖ < 1` over `[RCLike 𝕂]` (`summable_norm_appellF1Term`, `hasSum_appellF1`) and
   Fubini reduction to iterated series (`appellF1_eq_tsum_tsum`).
3. **Partial derivatives and Appell's PDE system**: termwise first partial derivatives
   (`hasDerivAt_appellF1_left`, `hasDerivAt_appellF1_right`, `deriv_appellF1_left`,
   `deriv_appellF1_right`) and Appell's coupled system of linear second-order partial
   differential equations (`appellF1_pde_left`, `appellF1_pde_right`).
4. **Picard's Euler integral representation and reduction to Gauss's `₂F₁`**: single-integral
   Euler–Picard representation (`intervalIntegrable_appellF1EulerIntegrand`,
   `appellF1_eq_euler_integral`), diagonal reduction (`appellF1_diag`, `appellF1_diag_of_add`),
   Möbius change of variables (`appellF1_euler_integral_mobius`), Appell's reduction of
   `F₁(α; β, β'; β + β'; x, y)` to a single Gauss hypergeometric function
   (`appellF1_eq_ordinaryHypergeometric_of_euler`,
   `appellF1_eq_ordinaryHypergeometric_of_add_left`,
   `appellF1_eq_ordinaryHypergeometric_of_add_right`), and concrete algebraic/rational witnesses.

## Main declarations

* `Hypergeometric.appellF1Coeff`, `Hypergeometric.appellF1`, `Hypergeometric.appellF1_symm`,
  `Hypergeometric.appellF1_zero_right`, `Hypergeometric.appellF1_zero_left`.
* `Hypergeometric.summable_norm_appellF1Term`, `Hypergeometric.hasSum_appellF1`,
  `Hypergeometric.appellF1_eq_tsum_tsum`.
* `Hypergeometric.hasDerivAt_appellF1_left`, `Hypergeometric.deriv_appellF1_left`,
  `Hypergeometric.hasDerivAt_appellF1_right`, `Hypergeometric.deriv_appellF1_right`,
  `Hypergeometric.appellF1_pde_left`, `Hypergeometric.appellF1_pde_right`.
* `Hypergeometric.intervalIntegrable_appellF1EulerIntegrand`,
  `Hypergeometric.appellF1_eq_euler_integral`, `Hypergeometric.appellF1_diag`,
  `Hypergeometric.appellF1_diag_of_add`, `Hypergeometric.appellF1_euler_integral_mobius`,
  `Hypergeometric.appellF1_eq_ordinaryHypergeometric_of_euler`,
  `Hypergeometric.appellF1_eq_ordinaryHypergeometric_of_add_left`,
  `Hypergeometric.appellF1_eq_ordinaryHypergeometric_of_add_right`.
* `Hypergeometric.appellF1_half_diag_half`, `Hypergeometric.appellF1_neg_one_neg_one`,
  `Hypergeometric.appellF1_witness_rat`.

## References

* P. Appell (1880), *Sur les séries hypergéométriques de deux variables*, C. R. Acad. Sci. Paris
  90, 296–298.
* E. T. Whittaker and G. N. Watson (1969), *A Course of Modern Analysis*, 4th ed., Cambridge
  University Press, p. 300.
* T. H. Koornwinder and J. V. Stokman, eds. (2021), *Encyclopedia of Special Functions: The
  Askey–Bateman Project, Vol. 2: Multivariable Special Functions*, Cambridge University Press,
  p. 90.
* Kiyoshi Sogo, *An extension of Gauss's arithmetic-geometric mean (AGM) to three variables
  iteration scheme*, arXiv:2406.13077 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Hypergeometric

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

/-! ### 1. Coefficients and Series Carrier -/

section Carrier

/-- The `(m, n)`-th coefficient `((α)_{m + n} (β)_m (β')_n) / (m! n! (γ)_{m + n})` of Appell's
first two-variable hypergeometric series `F₁(α; β, β'; γ; x, y)`. -/
def appellF1Coeff {K : Type*} [Field K] (α β β' γ : K) (m n : ℕ) : K :=
  (m ! : K)⁻¹ * (n ! : K)⁻¹ * (ascPochhammer K (m + n)).eval α *
    (ascPochhammer K m).eval β * (ascPochhammer K n).eval β' *
    ((ascPochhammer K (m + n)).eval γ)⁻¹

/-- Unapplied defining formula for `appellF1Coeff`. -/
theorem appellF1Coeff_def {K : Type*} [Field K] (α β β' γ : K) :
    appellF1Coeff α β β' γ = fun m n ↦
      (m ! : K)⁻¹ * (n ! : K)⁻¹ * (ascPochhammer K (m + n)).eval α *
        (ascPochhammer K m).eval β * (ascPochhammer K n).eval β' *
        ((ascPochhammer K (m + n)).eval γ)⁻¹ := by
  rfl

/-- Pointwise defining formula for `appellF1Coeff`. -/
theorem appellF1Coeff_apply {K : Type*} [Field K] (α β β' γ : K) (m n : ℕ) :
    appellF1Coeff α β β' γ m n =
      (m ! : K)⁻¹ * (n ! : K)⁻¹ * (ascPochhammer K (m + n)).eval α *
        (ascPochhammer K m).eval β * (ascPochhammer K n).eval β' *
        ((ascPochhammer K (m + n)).eval γ)⁻¹ := by
  rfl

/-- Joint symmetry of `appellF1Coeff` under swapping `(β, m)` with `(β', n)`. -/
theorem appellF1Coeff_symm {K : Type*} [Field K] (α β β' γ : K) (m n : ℕ) :
    appellF1Coeff α β β' γ m n = appellF1Coeff α β' β γ n m := by
  rw [appellF1Coeff, appellF1Coeff, Nat.add_comm m n]
  ring

/-- Setting `n = 0` reduces `appellF1Coeff` to `ordinaryHypergeometricCoefficient α β γ m`. -/
@[simp]
theorem appellF1Coeff_zero_right {K : Type*} [Field K] (α β β' γ : K) (m : ℕ) :
    appellF1Coeff α β β' γ m 0 = ordinaryHypergeometricCoefficient α β γ m := by
  simp [appellF1Coeff, ordinaryHypergeometricCoefficient]

/-- Setting `m = 0` reduces `appellF1Coeff` to `ordinaryHypergeometricCoefficient α β' γ n`. -/
@[simp]
theorem appellF1Coeff_zero_left {K : Type*} [Field K] (α β β' γ : K) (n : ℕ) :
    appellF1Coeff α β β' γ 0 n = ordinaryHypergeometricCoefficient α β' γ n := by
  rw [appellF1Coeff_symm, appellF1Coeff_zero_right]

/-- Constant-term evaluation `appellF1Coeff α β β' γ 0 0 = 1`. -/
theorem appellF1Coeff_zero_zero {K : Type*} [Field K] (α β β' γ : K) :
    appellF1Coeff α β β' γ 0 0 = 1 := by
  simp [appellF1Coeff]

/-- Appell's first two-variable hypergeometric series
`F₁(α; β, β'; γ; x, y) = ∑' p : ℕ × ℕ, appellF1Coeff α β β' γ p.1 p.2 * x ^ p.1 * y ^ p.2`. -/
def appellF1 {K : Type*} [Field K] [TopologicalSpace K] (α β β' γ x y : K) : K :=
  ∑' p : ℕ × ℕ, appellF1Coeff α β β' γ p.1 p.2 * x ^ p.1 * y ^ p.2

/-- Unapplied defining formula for `appellF1`. -/
theorem appellF1_def {K : Type*} [Field K] [TopologicalSpace K] (α β β' γ : K) :
    appellF1 α β β' γ = fun x y ↦
      ∑' p : ℕ × ℕ, appellF1Coeff α β β' γ p.1 p.2 * x ^ p.1 * y ^ p.2 := by
  rfl

/-- Double-series expansion of `appellF1` over `ℕ × ℕ`. -/
theorem appellF1_eq_tsum_prod {K : Type*} [Field K] [TopologicalSpace K]
    (α β β' γ x y : K) :
    appellF1 α β β' γ x y =
      ∑' p : ℕ × ℕ, appellF1Coeff α β β' γ p.1 p.2 * x ^ p.1 * y ^ p.2 := by
  rfl

/-- Origin evaluation `appellF1 α β β' γ 0 0 = 1`. -/
@[simp]
theorem appellF1_zero_zero {K : Type*} [Field K] [TopologicalSpace K] (α β β' γ : K) :
    appellF1 α β β' γ 0 0 = 1 := by
  rw [appellF1, tsum_eq_single (0, 0)]
  · simp [ordinaryHypergeometricCoefficient]
  · rintro ⟨m, n⟩ hne
    by_cases hm : m = 0
    · subst hm
      have hn : n ≠ 0 := fun h ↦ hne (Prod.ext rfl h)
      simp [zero_pow hn]
    · simp [zero_pow hm]

/-- Parameter-variable swap symmetry `F₁(α; β, β'; γ; x, y) = F₁(α; β', β; γ; y, x)`. -/
theorem appellF1_symm {K : Type*} [Field K] [TopologicalSpace K] (α β β' γ x y : K) :
    appellF1 α β β' γ x y = appellF1 α β' β γ y x := by
  rw [appellF1, appellF1, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [appellF1Coeff_symm α β β' γ p.2 p.1]
  ring

/-- Specializing `y = 0` reduces `appellF1` to Gauss's `ordinaryHypergeometric α β γ x`. -/
@[simp]
theorem appellF1_zero_right {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (α β β' γ x : K) :
    appellF1 α β β' γ x 0 = ordinaryHypergeometric α β γ x := by
  rw [appellF1, ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  have hinj : Function.Injective (fun m : ℕ ↦ (m, (0 : ℕ))) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun m ↦ ?_
    simp [ordinaryHypergeometricCoefficient, smul_eq_mul]
  · rintro ⟨m, n⟩ hmem
    refine ⟨m, ?_⟩
    by_contra hne
    have hn : n ≠ 0 := fun hn0 ↦ hne (Prod.ext rfl hn0.symm)
    exact hmem (by simp [zero_pow hn])

/-- Specializing `x = 0` reduces `appellF1` to Gauss's `ordinaryHypergeometric α β' γ y`. -/
@[simp]
theorem appellF1_zero_left {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (α β β' γ y : K) :
    appellF1 α β β' γ 0 y = ordinaryHypergeometric α β' γ y := by
  rw [appellF1_symm, appellF1_zero_right]

end Carrier

/-! ### 2. Internal Algebraic and Analytic Helpers -/

section Helpers

private lemma eval_ascPochhammer_succ_left {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_add_nat {R : Type*} [CommSemiring R] (m n : ℕ) (a : R) :
    (ascPochhammer R (m + n)).eval a =
      (ascPochhammer R m).eval a * (ascPochhammer R n).eval (a + m) := by
  have h1 : (X + (m : R[X])) = (X + (m : ℕ[X])).map (algebraMap ℕ R) := by simp
  rw [← ascPochhammer_mul, eval_mul, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_ne_zero {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma choose_eq_factorial_mul_inv {K : Type*} [Field K] [CharZero K] {n k : ℕ}
    (hkn : k ≤ n) : (n.choose k : K) = (n ! : K) * ((k ! : K)⁻¹ * ((n - k)! : K)⁻¹) := by
  have hcast : ((n.choose k * k ! * (n - k)! : ℕ) : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  push_cast at hcast
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [← hcast]
  field_simp [hk_ne, hnk_ne]

private lemma appellF1Coeff_eq_mul_ordinaryHypergeometricCoefficient {K : Type*} [Field K]
    [CharZero K] (α β β' γ : K) (m n : ℕ) :
    appellF1Coeff α β β' γ m n =
      ordinaryHypergeometricCoefficient α 1 γ (m + n) *
        ordinaryHypergeometricCoefficient β 1 1 m *
        ordinaryHypergeometricCoefficient β' 1 1 n := by
  have hmn : ((m + n)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m + n).factorial_ne_zero
  have hm : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp only [appellF1Coeff, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  field_simp [hmn, hm, hn]

private lemma summable_norm_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a b c : 𝕂) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖ordinaryHypergeometricCoefficient a b c n‖ * r ^ n) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries 𝕂 a b c
  have hmem : (r : 𝕂) ∈ Metric.eball (0 : 𝕂) (ordinaryHypergeometricSeries 𝕂 a b c).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, RCLike.norm_ofReal, abs_of_nonneg hr0]
      exact ENNReal.ofReal_lt_one.mpr hr1)
  refine ((ordinaryHypergeometricSeries 𝕂 a b c).summable_norm_apply hmem).congr fun n ↦ ?_
  rw [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, norm_mul, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg hr0]

private lemma tsum_prod_eq_tsum_antidiagonal {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [T3Space α] [ContinuousAdd α] {F : ℕ × ℕ → α} (hF : Summable F) :
    ∑' p : ℕ × ℕ, F p = ∑' k : ℕ, ∑ ij ∈ antidiagonal k, F ij := by
  conv_rhs =>
    congr
    · ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
    · rfl
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq F]
  exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF).tsum_sigma'
    fun _ ↦ (hasSum_fintype _).summable

private lemma hasSum_antidiagonal_of_summable {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [T3Space α] [ContinuousAdd α] {F : ℕ × ℕ → α} (hF : Summable F) :
    HasSum (fun k : ℕ ↦ ∑ ij ∈ antidiagonal k, F ij) (∑' p : ℕ × ℕ, F p) := by
  have hsigma : Summable (fun x : Σ k : ℕ, antidiagonal k ↦ F x.2) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hF
  have hsum_k : Summable (fun k : ℕ ↦ ∑ ij ∈ antidiagonal k, F ij) := by
    conv =>
      congr
      · ext; rw [← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
      · rfl
    exact hsigma.sigma' fun _ ↦ (hasSum_fintype _).summable
  rw [tsum_prod_eq_tsum_antidiagonal hF]
  exact hsum_k.hasSum

end Helpers

/-! ### 3. Bidisc Convergence and Iterated Series -/

section Bidisc

variable {𝕂 : Type*} [RCLike 𝕂]

/-- Absolute summability of the Appell `F₁` double power series on the open unit bidisc
`‖x‖ < 1`, `‖y‖ < 1`. -/
theorem summable_norm_appellF1Term (α β β' γ : 𝕂) {x y : 𝕂} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ‖appellF1Coeff α β β' γ p.1 p.2 * x ^ p.1 * y ^ p.2‖) := by
  set r : ℝ := max ‖x‖ ‖y‖ with hr_def
  have hr0 : 0 ≤ r := le_trans (norm_nonneg x) (le_max_left _ _)
  have hr1 : r < 1 := max_lt hx hy
  set s : ℝ := (r + 1) / 2 with hs_def
  have hs0 : 0 < s := by rw [hs_def]; linarith
  have hs1 : s < 1 := by rw [hs_def]; linarith
  have hrs : r < s := by rw [hs_def]; linarith
  set t : ℝ := r / s with ht_def
  have ht0 : 0 ≤ t := div_nonneg hr0 hs0.le
  have ht1 : t < 1 := (div_lt_one hs0).mpr hrs
  have hts : t * s = r := div_mul_cancel₀ r hs0.ne'
  have hw : Summable (fun k : ℕ ↦ ‖ordinaryHypergeometricCoefficient α 1 γ k‖ * s ^ k) :=
    summable_norm_ordinaryHypergeometric α 1 γ hs0.le hs1
  set C : ℝ := ∑' k : ℕ, ‖ordinaryHypergeometricCoefficient α 1 γ k‖ * s ^ k
  have hC_nn : 0 ≤ C := tsum_nonneg fun k ↦ by positivity
  have hw_le : ∀ k : ℕ, ‖ordinaryHypergeometricCoefficient α 1 γ k‖ * s ^ k ≤ C :=
    fun k ↦ hw.le_tsum k fun j _ ↦ by positivity
  let u : ℕ → ℝ := fun m ↦ C * (‖ordinaryHypergeometricCoefficient β 1 1 m‖ * t ^ m)
  let v : ℕ → ℝ := fun n ↦ ‖ordinaryHypergeometricCoefficient β' 1 1 n‖ * t ^ n
  have hu : Summable u :=
    (summable_norm_ordinaryHypergeometric β 1 1 ht0 ht1).mul_left C
  have hv : Summable v := summable_norm_ordinaryHypergeometric β' 1 1 ht0 ht1
  have huv : Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.2) :=
    Summable.mul_of_nonneg hu hv (fun _ ↦ by dsimp only [u]; positivity)
      (fun _ ↦ by dsimp only [v]; positivity)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) huv
  rcases p with ⟨m, n⟩
  dsimp only [u, v]
  rw [appellF1Coeff_eq_mul_ordinaryHypergeometricCoefficient, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_pow]
  have hx_le : ‖x‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) m
  have hy_le : ‖y‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg y) (le_max_right _ _) n
  have hxy_le : ‖x‖ ^ m * ‖y‖ ^ n ≤ (s ^ (m + n)) * (t ^ m * t ^ n) := by
    calc ‖x‖ ^ m * ‖y‖ ^ n
        ≤ r ^ m * r ^ n := mul_le_mul hx_le hy_le (by positivity) (by positivity)
      _ = (t * s) ^ m * (t * s) ^ n := by rw [hts]
      _ = s ^ (m + n) * (t ^ m * t ^ n) := by rw [pow_add, mul_pow, mul_pow]; ring
  calc ‖ordinaryHypergeometricCoefficient α 1 γ (m + n)‖ *
          ‖ordinaryHypergeometricCoefficient β 1 1 m‖ *
          ‖ordinaryHypergeometricCoefficient β' 1 1 n‖ * ‖x‖ ^ m * ‖y‖ ^ n
      = (‖ordinaryHypergeometricCoefficient α 1 γ (m + n)‖ *
          ‖ordinaryHypergeometricCoefficient β 1 1 m‖ *
          ‖ordinaryHypergeometricCoefficient β' 1 1 n‖) * (‖x‖ ^ m * ‖y‖ ^ n) := by ring
    _ ≤ (‖ordinaryHypergeometricCoefficient α 1 γ (m + n)‖ *
          ‖ordinaryHypergeometricCoefficient β 1 1 m‖ *
          ‖ordinaryHypergeometricCoefficient β' 1 1 n‖) *
          (s ^ (m + n) * (t ^ m * t ^ n)) := by gcongr
    _ = (‖ordinaryHypergeometricCoefficient α 1 γ (m + n)‖ * s ^ (m + n)) *
          (‖ordinaryHypergeometricCoefficient β 1 1 m‖ * t ^ m *
            (‖ordinaryHypergeometricCoefficient β' 1 1 n‖ * t ^ n)) := by ring
    _ ≤ C * (‖ordinaryHypergeometricCoefficient β 1 1 m‖ * t ^ m *
          (‖ordinaryHypergeometricCoefficient β' 1 1 n‖ * t ^ n)) :=
        mul_le_mul_of_nonneg_right (hw_le (m + n)) (by positivity)
    _ = C * (‖ordinaryHypergeometricCoefficient β 1 1 m‖ * t ^ m) *
          (‖ordinaryHypergeometricCoefficient β' 1 1 n‖ * t ^ n) := by ring

/-- Unconditional convergence `HasSum` of the Appell `F₁` series on the open unit bidisc
`‖x‖ < 1`, `‖y‖ < 1`. -/
theorem hasSum_appellF1 (α β β' γ : 𝕂) {x y : 𝕂} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ appellF1Coeff α β β' γ p.1 p.2 * x ^ p.1 * y ^ p.2)
      (appellF1 α β β' γ x y) :=
  (summable_norm_appellF1Term α β β' γ hx hy).of_norm.hasSum

/-- Iterated power-series expansion of `appellF1` on the open unit bidisc `‖x‖ < 1`, `‖y‖ < 1`. -/
theorem appellF1_eq_tsum_tsum (α β β' γ : 𝕂) {x y : 𝕂} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    appellF1 α β β' γ x y = ∑' m : ℕ, ∑' n : ℕ, appellF1Coeff α β β' γ m n * x ^ m * y ^ n :=
  (summable_norm_appellF1Term α β β' γ hx hy).of_norm.tsum_prod

end Bidisc

/-! ### 4. Partial Derivatives and Appell's System of Second-Order PDEs -/

section Calculus

variable {𝕂 : Type*} [RCLike 𝕂]

private lemma mul_succ_appellF1Coeff_left (α β β' : 𝕂) {γ : 𝕂} (hγ0 : γ ≠ 0) (m n : ℕ) :
    ((m : 𝕂) + 1) * appellF1Coeff α β β' γ (m + 1) n =
      α * β / γ * appellF1Coeff (α + 1) (β + 1) β' (γ + 1) m n := by
  have hm1 : ((m : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [appellF1Coeff, appellF1Coeff, show m + 1 + n = (m + n) + 1 by omega,
    eval_ascPochhammer_succ_left (m + n) α, eval_ascPochhammer_succ_left m β,
    eval_ascPochhammer_succ_left (m + n) γ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv, mul_inv]
  field_simp [hγ0, hm1]

private lemma mul_succ_appellF1Coeff_right (α β β' : 𝕂) {γ : 𝕂} (hγ0 : γ ≠ 0) (m n : ℕ) :
    ((n : 𝕂) + 1) * appellF1Coeff α β β' γ m (n + 1) =
      α * β' / γ * appellF1Coeff (α + 1) β (β' + 1) (γ + 1) m n := by
  rw [appellF1Coeff_symm α β β' γ m (n + 1), mul_succ_appellF1Coeff_left α β' β hγ0 n m,
    appellF1Coeff_symm (α + 1) (β' + 1) β (γ + 1) n m]

private lemma appellF1Coeff_recurrence_left (α β β' : 𝕂) {γ : 𝕂}
    (hγ : ∀ k : ℕ, γ + k ≠ 0) (m n : ℕ) :
    (γ + (m : 𝕂) + (n : 𝕂)) * (((m : 𝕂) + 1) * appellF1Coeff α β β' γ (m + 1) n) =
      (α + (m : 𝕂) + (n : 𝕂)) * (β + (m : 𝕂)) * appellF1Coeff α β β' γ m n := by
  have hm1 : ((m : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hγmn : γ + ((m + n : ℕ) : 𝕂) ≠ 0 := hγ (m + n)
  rw [appellF1Coeff, appellF1Coeff, show m + 1 + n = (m + n) + 1 by omega,
    ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, mul_inv]
  calc (γ + (m : 𝕂) + (n : 𝕂)) *
        (((m : 𝕂) + 1) *
          ((((m : 𝕂) + 1)⁻¹ * (m ! : 𝕂)⁻¹) * (n ! : 𝕂)⁻¹ *
            ((ascPochhammer 𝕂 (m + n)).eval α * (α + ↑(m + n))) *
            ((ascPochhammer 𝕂 m).eval β * (β + (m : 𝕂))) *
            (ascPochhammer 𝕂 n).eval β' *
            (((ascPochhammer 𝕂 (m + n)).eval γ)⁻¹ * (γ + ↑(m + n))⁻¹)))
      = (((m : 𝕂) + 1) * ((m : 𝕂) + 1)⁻¹) *
          ((γ + (m : 𝕂) + (n : 𝕂)) * (γ + ↑(m + n))⁻¹) *
          ((α + ↑(m + n)) * (β + (m : 𝕂)) *
            ((m ! : 𝕂)⁻¹ * (n ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 (m + n)).eval α *
              (ascPochhammer 𝕂 m).eval β * (ascPochhammer 𝕂 n).eval β' *
              ((ascPochhammer 𝕂 (m + n)).eval γ)⁻¹)) := by ring
    _ = (α + (m : 𝕂) + (n : 𝕂)) * (β + (m : 𝕂)) *
          ((m ! : 𝕂)⁻¹ * (n ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 (m + n)).eval α *
            (ascPochhammer 𝕂 m).eval β * (ascPochhammer 𝕂 n).eval β' *
            ((ascPochhammer 𝕂 (m + n)).eval γ)⁻¹) := by
      have hcast : (γ + (m : 𝕂) + (n : 𝕂)) = γ + ↑(m + n) := by push_cast; ring
      rw [hcast, mul_inv_cancel₀ hm1, mul_inv_cancel₀ hγmn, one_mul, one_mul]
      push_cast
      ring

private lemma summable_norm_appellF1_slice (α β β' γ : 𝕂) {y : 𝕂} (hy : ‖y‖ < 1) (m : ℕ) :
    Summable (fun n : ℕ ↦ ‖appellF1Coeff α β β' γ m n * y ^ n‖) := by
  have hhalf : ‖(2⁻¹ : 𝕂)‖ < 1 := by norm_num
  have hprod := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦
    ‖appellF1Coeff α β β' γ p.1 p.2 * (2⁻¹ : 𝕂) ^ p.1 * y ^ p.2‖)
    (fun _ ↦ norm_nonneg _)).mp (summable_norm_appellF1Term α β β' γ hhalf hy)
  refine ((hprod.1 m).mul_left ((2 : ℝ) ^ m)).congr fun n ↦ ?_
  simp only [norm_mul, norm_pow, norm_inv, RCLike.norm_ofNat]
  rw [inv_pow]
  have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  field_simp [h2m]

private lemma hasSum_prod_shift_fst (G : ℕ → ℕ → 𝕂) (x y S : 𝕂) (h0 : ∀ n, G 0 n = 0)
    (hG : HasSum (fun p : ℕ × ℕ ↦ G (p.1 + 1) p.2 * x ^ p.1 * y ^ p.2) S) :
    HasSum (fun p : ℕ × ℕ ↦ G p.1 p.2 * x ^ p.1 * y ^ p.2) (x * S) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h; cases h; rfl
  rw [← hinj.hasSum_iff]
  · exact (hG.mul_left x).congr_fun fun p ↦ by dsimp only [Function.comp_def]; rw [pow_succ]; ring
  · rintro ⟨_ | k, n⟩ hmem
    · simp [h0]
    · exact False.elim (hmem ⟨(k, n), rfl⟩)

private lemma hasSum_prod_shift_snd (G : ℕ → ℕ → 𝕂) (x y S : 𝕂) (h0 : ∀ m, G m 0 = 0)
    (hG : HasSum (fun p : ℕ × ℕ ↦ G p.1 (p.2 + 1) * x ^ p.1 * y ^ p.2) S) :
    HasSum (fun p : ℕ × ℕ ↦ G p.1 p.2 * x ^ p.1 * y ^ p.2) (y * S) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h; cases h; rfl
  rw [← hinj.hasSum_iff]
  · exact (hG.mul_left y).congr_fun fun p ↦ by dsimp only [Function.comp_def]; rw [pow_succ]; ring
  · rintro ⟨m, _ | k⟩ hmem
    · simp [h0]
    · exact False.elim (hmem ⟨(m, k), rfl⟩)

/-- **First partial derivative of `appellF1` with respect to `x`** on the open unit bidisc
`‖x‖ < 1`, `‖y‖ < 1` when `γ + k ≠ 0` for all `k : ℕ`:
`∂ₓ F₁(α; β, β'; γ; x, y) = (α * β / γ) * F₁(α + 1; β + 1, β'; γ + 1; x, y)`. -/
theorem hasDerivAt_appellF1_left (α β β' : 𝕂) {γ : 𝕂} (hγ : ∀ k : ℕ, γ + k ≠ 0) {x y : 𝕂}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasDerivAt (fun u ↦ appellF1 α β β' γ u y)
      (α * β / γ * appellF1 (α + 1) (β + 1) β' (γ + 1) x y) x := by
  have hγ0 : γ ≠ 0 := by simpa using hγ 0
  set R : ℝ := (‖x‖ + 1) / 2 with hR_def
  have hR0 : 0 < R := by rw [hR_def]; positivity
  have hR1 : R < 1 := by rw [hR_def]; linarith
  have hxR : x ∈ Metric.ball (0 : 𝕂) R := by
    rw [Metric.mem_ball, dist_zero_right, hR_def]; linarith
  let A : ℕ → 𝕂 := fun m ↦ ∑' n : ℕ, appellF1Coeff α β β' γ m n * y ^ n
  let A₁ : ℕ → 𝕂 := fun m ↦ ∑' n : ℕ, appellF1Coeff (α + 1) (β + 1) β' (γ + 1) m n * y ^ n
  have hA_shift : ∀ m : ℕ, ((m : 𝕂) + 1) * A (m + 1) = (α * β / γ) * A₁ m := fun m ↦ by
    dsimp only [A, A₁]
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_assoc, mul_succ_appellF1Coeff_left α β β' hγ0 m n, mul_assoc]
  let g : ℕ → 𝕂 → 𝕂 := fun m w ↦ A m * w ^ m
  let g' : ℕ → 𝕂 → 𝕂 := fun m w ↦ (m : 𝕂) * A m * w ^ (m - 1)
  have hR_norm : ‖(R : 𝕂)‖ < 1 := by
    rw [RCLike.norm_ofReal, abs_of_pos hR0]; exact hR1
  have hprod_R := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦
    ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) p.1 p.2 * (R : 𝕂) ^ p.1 * y ^ p.2‖)
    (fun _ ↦ norm_nonneg _)).mp
    (summable_norm_appellF1Term (α + 1) (β + 1) β' (γ + 1) hR_norm hy)
  let B : ℕ → ℝ := fun m ↦ match m with
    | 0 => 0
    | k + 1 => ‖α * β / γ‖ *
        ∑' n : ℕ, ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) k n * (R : 𝕂) ^ k * y ^ n‖
  have hB : Summable B := by
    rw [← summable_nat_add_iff 1]
    exact hprod_R.2.mul_left ‖α * β / γ‖
  have hg_deriv : ∀ m w, w ∈ Metric.ball (0 : 𝕂) R → HasDerivAt (g m) (g' m w) w := fun m w _ ↦
    ((hasDerivAt_pow m w).const_mul (A m)).congr_deriv (by dsimp only [g']; ring)
  have hg_bound : ∀ m w, w ∈ Metric.ball (0 : 𝕂) R → ‖g' m w‖ ≤ B m := by
    intro m w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    cases m with
    | zero => simp [g', B]
    | succ k =>
      dsimp only [g', B]
      rw [Nat.add_sub_cancel, Nat.cast_succ, hA_shift k, mul_assoc, norm_mul, norm_mul, norm_pow]
      have hA₁_le : ‖A₁ k‖ * R ^ k ≤
          ∑' n : ℕ, ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) k n * (R : 𝕂) ^ k * y ^ n‖ := by
        have hslice := summable_norm_appellF1_slice (α + 1) (β + 1) β' (γ + 1) hy k
        calc ‖A₁ k‖ * R ^ k
            ≤ (∑' n : ℕ, ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) k n * y ^ n‖) * R ^ k :=
              mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hslice) (by positivity)
          _ = ∑' n : ℕ, ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) k n * y ^ n‖ * R ^ k :=
              tsum_mul_right.symm
          _ = ∑' n : ℕ,
                ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) k n * (R : 𝕂) ^ k * y ^ n‖ := by
              refine tsum_congr fun n ↦ ?_
              simp only [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos hR0]
              ring
      calc ‖α * β / γ‖ * (‖A₁ k‖ * ‖w‖ ^ k)
          ≤ ‖α * β / γ‖ * (‖A₁ k‖ * R ^ k) := by gcongr
        _ ≤ ‖α * β / γ‖ *
              ∑' n : ℕ,
                ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) k n * (R : 𝕂) ^ k * y ^ n‖ :=
            mul_le_mul_of_nonneg_left hA₁_le (norm_nonneg _)
  have hg0 : Summable (fun m ↦ g m 0) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
      rw [mem_singleton] at hm
      simp [g, zero_pow hm]
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : 𝕂) R) (y₀ := 0) hB
    Metric.isOpen_ball (convex_ball (0 : 𝕂) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) hg0 hxR
  have hev : (fun u ↦ ∑' m : ℕ, g m u) =ᶠ[𝓝 x] (fun u ↦ appellF1 α β β' γ u y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxR] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [appellF1_eq_tsum_tsum α β β' γ (hu.trans hR1) hy]
    refine tsum_congr fun m ↦ ?_
    dsimp only [g, A]
    rw [← tsum_mul_right]
    exact tsum_congr fun n ↦ by ring
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hA₁_eq : ∀ u : 𝕂, ‖u‖ < 1 →
      appellF1 (α + 1) (β + 1) β' (γ + 1) u y = ∑' k : ℕ, A₁ k * u ^ k := fun u hu ↦ by
    rw [appellF1_eq_tsum_tsum (α + 1) (β + 1) β' (γ + 1) hu hy]
    refine tsum_congr fun k ↦ ?_
    dsimp only [A₁]
    rw [← tsum_mul_right]
    exact tsum_congr fun n ↦ by ring
  have hA₁_sum : Summable (fun k : ℕ ↦ A₁ k * x ^ k) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦
        ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) p.1 p.2 * x ^ p.1 * y ^ p.2‖)
        (fun _ ↦ norm_nonneg _)).mp
        (summable_norm_appellF1Term (α + 1) (β + 1) β' (γ + 1) hx hy)).2)
    have hslice := summable_norm_appellF1_slice (α + 1) (β + 1) β' (γ + 1) hy k
    rw [norm_mul, norm_pow]
    calc ‖A₁ k‖ * ‖x‖ ^ k
        ≤ (∑' n : ℕ, ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) k n * y ^ n‖) * ‖x‖ ^ k :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hslice) (by positivity)
      _ = ∑' n : ℕ, ‖appellF1Coeff (α + 1) (β + 1) β' (γ + 1) k n * x ^ k * y ^ n‖ := by
          rw [← tsum_mul_right]
          refine tsum_congr fun n ↦ ?_
          simp only [norm_mul, norm_pow]
          ring
  have hsum_rhs : HasSum (fun m : ℕ ↦ g' m x)
      (α * β / γ * appellF1 (α + 1) (β + 1) β' (γ + 1) x y) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ∑ i ∈ range 1, g' i x = 0 := by simp [g']
    rw [h0, sub_zero, hA₁_eq x hx]
    refine (hA₁_sum.hasSum.mul_left (α * β / γ)).congr_fun fun k ↦ ?_
    dsimp only [g']
    rw [Nat.add_sub_cancel, Nat.cast_succ, hA_shift k, mul_assoc]
  exact hsum_rhs.tsum_eq

/-- Partial derivative formula with respect to `x` on the open unit bidisc `‖x‖ < 1`, `‖y‖ < 1`
when `γ + k ≠ 0` for all `k : ℕ`. -/
theorem deriv_appellF1_left (α β β' : 𝕂) {γ : 𝕂} (hγ : ∀ k : ℕ, γ + k ≠ 0) {x y : 𝕂}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    deriv (fun u ↦ appellF1 α β β' γ u y) x =
      α * β / γ * appellF1 (α + 1) (β + 1) β' (γ + 1) x y :=
  (hasDerivAt_appellF1_left α β β' hγ hx hy).deriv

/-- **First partial derivative of `appellF1` with respect to `y`** on the open unit bidisc
`‖x‖ < 1`, `‖y‖ < 1` when `γ + k ≠ 0` for all `k : ℕ`:
`∂_y F₁(α; β, β'; γ; x, y) = (α * β' / γ) * F₁(α + 1; β, β' + 1; γ + 1; x, y)`. -/
theorem hasDerivAt_appellF1_right (α β β' : 𝕂) {γ : 𝕂} (hγ : ∀ k : ℕ, γ + k ≠ 0) {x y : 𝕂}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    HasDerivAt (fun v ↦ appellF1 α β β' γ x v)
      (α * β' / γ * appellF1 (α + 1) β (β' + 1) (γ + 1) x y) y := by
  have h := hasDerivAt_appellF1_left α β' β hγ hy hx
  simp_rw [appellF1_symm α β' β γ _ x, appellF1_symm (α + 1) (β' + 1) β (γ + 1) y x] at h
  exact h

/-- Partial derivative formula with respect to `y` on the open unit bidisc `‖x‖ < 1`, `‖y‖ < 1`
when `γ + k ≠ 0` for all `k : ℕ`. -/
theorem deriv_appellF1_right (α β β' : 𝕂) {γ : 𝕂} (hγ : ∀ k : ℕ, γ + k ≠ 0) {x y : 𝕂}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    deriv (fun v ↦ appellF1 α β β' γ x v) y =
      α * β' / γ * appellF1 (α + 1) β (β' + 1) (γ + 1) x y :=
  (hasDerivAt_appellF1_right α β β' hγ hx hy).deriv

/-- **Appell's first second-order partial differential equation for `F₁`** on `‖x‖ < 1`,
`‖y‖ < 1` when `γ + k ≠ 0` for all `k : ℕ`:
`x(1 - x) F_{xx} + y(1 - x) F_{xy} + (γ - (α + β + 1)x) F_x - β y F_y - α β F = 0`. -/
theorem appellF1_pde_left (α β β' : 𝕂) {γ : 𝕂} (hγ : ∀ k : ℕ, γ + k ≠ 0) {x y : 𝕂}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    x * (1 - x) * deriv (fun u ↦ deriv (fun u' ↦ appellF1 α β β' γ u' y) u) x +
      y * (1 - x) * deriv (fun u ↦ deriv (fun v ↦ appellF1 α β β' γ u v) y) x +
      (γ - (α + β + 1) * x) * deriv (fun u ↦ appellF1 α β β' γ u y) x -
      β * y * deriv (fun v ↦ appellF1 α β β' γ x v) y -
      α * β * appellF1 α β β' γ x y = 0 := by
  let C : ℕ → ℕ → 𝕂 := appellF1Coeff α β β' γ
  have hγ0 : γ ≠ 0 := by simpa using hγ 0
  have hγ1 : ∀ k : ℕ, (γ + 1) + k ≠ 0 := fun k ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : 𝕂)] using hγ (k + 1)
  have hγ1_0 : γ + 1 ≠ 0 := by simpa using hγ1 0
  have hx_ball : x ∈ Metric.ball (0 : 𝕂) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hx
  have hF : HasSum (fun p : ℕ × ℕ ↦ C p.1 p.2 * x ^ p.1 * y ^ p.2) (appellF1 α β β' γ x y) :=
    hasSum_appellF1 α β β' γ hx hy
  have hFx : HasSum (fun p : ℕ × ℕ ↦ ((p.1 : 𝕂) + 1) * C (p.1 + 1) p.2 * x ^ p.1 * y ^ p.2)
      (deriv (fun u ↦ appellF1 α β β' γ u y) x) := by
    rw [deriv_appellF1_left α β β' hγ hx hy]
    refine ((hasSum_appellF1 (α + 1) (β + 1) β' (γ + 1) hx hy).mul_left
      (α * β / γ)).congr_fun fun p ↦ ?_
    dsimp only [C]
    rw [mul_succ_appellF1Coeff_left α β β' hγ0 p.1 p.2]
    ring
  have hFy : HasSum (fun p : ℕ × ℕ ↦ ((p.2 : 𝕂) + 1) * C p.1 (p.2 + 1) * x ^ p.1 * y ^ p.2)
      (deriv (fun v ↦ appellF1 α β β' γ x v) y) := by
    rw [deriv_appellF1_right α β β' hγ hx hy]
    refine ((hasSum_appellF1 (α + 1) β (β' + 1) (γ + 1) hx hy).mul_left
      (α * β' / γ)).congr_fun fun p ↦ ?_
    dsimp only [C]
    rw [mul_succ_appellF1Coeff_right α β β' hγ0 p.1 p.2]
    ring
  have hd_left_nhd : (fun u ↦ deriv (fun u' ↦ appellF1 α β β' γ u' y) u) =ᶠ[𝓝 x]
      fun u ↦ α * β / γ * appellF1 (α + 1) (β + 1) β' (γ + 1) u y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact deriv_appellF1_left α β β' hγ hu hy
  have hd_xx : deriv (fun u ↦ deriv (fun u' ↦ appellF1 α β β' γ u' y) u) x =
      (α * β / γ) * (((α + 1) * (β + 1) / (γ + 1)) *
        appellF1 (α + 2) (β + 2) β' (γ + 2) x y) := by
    rw [EventuallyEq.deriv_eq hd_left_nhd,
      ((hasDerivAt_appellF1_left (α + 1) (β + 1) β' hγ1 hx hy).const_mul (α * β / γ)).deriv]
    simp [add_assoc, one_add_one_eq_two]
  have hd_right_nhd : (fun u ↦ deriv (fun v ↦ appellF1 α β β' γ u v) y) =ᶠ[𝓝 x]
      fun u ↦ α * β' / γ * appellF1 (α + 1) β (β' + 1) (γ + 1) u y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx_ball] with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    exact deriv_appellF1_right α β β' hγ hu hy
  have hd_yx : deriv (fun u ↦ deriv (fun v ↦ appellF1 α β β' γ u v) y) x =
      (α * β' / γ) * (((α + 1) * β / (γ + 1)) *
        appellF1 (α + 2) (β + 1) (β' + 1) (γ + 2) x y) := by
    rw [EventuallyEq.deriv_eq hd_right_nhd,
      ((hasDerivAt_appellF1_left (α + 1) β (β' + 1) hγ1 hx hy).const_mul (α * β' / γ)).deriv]
    simp [add_assoc, one_add_one_eq_two]
  have hFxx : HasSum
      (fun p : ℕ × ℕ ↦ ((p.1 : 𝕂) + 2) * ((p.1 : 𝕂) + 1) * C (p.1 + 2) p.2 * x ^ p.1 * y ^ p.2)
      (deriv (fun u ↦ deriv (fun u' ↦ appellF1 α β β' γ u' y) u) x) := by
    rw [hd_xx]
    refine (((hasSum_appellF1 (α + 2) (β + 2) β' (γ + 2) hx hy).mul_left
      ((α + 1) * (β + 1) / (γ + 1))).mul_left (α * β / γ)).congr_fun fun p ↦ ?_
    have h1 := mul_succ_appellF1Coeff_left α β β' hγ0 (p.1 + 1) p.2
    have h2 := mul_succ_appellF1Coeff_left (α + 1) (β + 1) β' hγ1_0 p.1 p.2
    simp only [add_assoc, one_add_one_eq_two] at h2
    dsimp only [C]
    push_cast at h1 ⊢
    linear_combination ((p.1 : 𝕂) + 1) * x ^ p.1 * y ^ p.2 * h1 +
      (α * β / γ) * x ^ p.1 * y ^ p.2 * h2
  have hFyx : HasSum
      (fun p : ℕ × ℕ ↦
        ((p.1 : 𝕂) + 1) * ((p.2 : 𝕂) + 1) * C (p.1 + 1) (p.2 + 1) * x ^ p.1 * y ^ p.2)
      (deriv (fun u ↦ deriv (fun v ↦ appellF1 α β β' γ u v) y) x) := by
    rw [hd_yx]
    refine (((hasSum_appellF1 (α + 2) (β + 1) (β' + 1) (γ + 2) hx hy).mul_left
      ((α + 1) * β / (γ + 1))).mul_left (α * β' / γ)).congr_fun fun p ↦ ?_
    have h1 := mul_succ_appellF1Coeff_right α β β' hγ0 (p.1 + 1) p.2
    have h2 := mul_succ_appellF1Coeff_left (α + 1) β (β' + 1) hγ1_0 p.1 p.2
    simp only [add_assoc, one_add_one_eq_two] at h2
    dsimp only [C]
    linear_combination ((p.1 : 𝕂) + 1) * x ^ p.1 * y ^ p.2 * h1 +
      (α * β' / γ) * x ^ p.1 * y ^ p.2 * h2
  have hxFx : HasSum (fun p : ℕ × ℕ ↦ (p.1 : 𝕂) * C p.1 p.2 * x ^ p.1 * y ^ p.2)
      (x * deriv (fun u ↦ appellF1 α β β' γ u y) x) :=
    hasSum_prod_shift_fst (fun m n ↦ (m : 𝕂) * C m n) x y _ (by simp)
      (hFx.congr_fun fun p ↦ by push_cast; ring)
  have hyFy : HasSum (fun p : ℕ × ℕ ↦ (p.2 : 𝕂) * C p.1 p.2 * x ^ p.1 * y ^ p.2)
      (y * deriv (fun v ↦ appellF1 α β β' γ x v) y) :=
    hasSum_prod_shift_snd (fun m n ↦ (n : 𝕂) * C m n) x y _ (by simp)
      (hFy.congr_fun fun p ↦ by push_cast; ring)
  have hxFxx : HasSum
      (fun p : ℕ × ℕ ↦ (p.1 : 𝕂) * ((p.1 : 𝕂) + 1) * C (p.1 + 1) p.2 * x ^ p.1 * y ^ p.2)
      (x * deriv (fun u ↦ deriv (fun u' ↦ appellF1 α β β' γ u' y) u) x) :=
    hasSum_prod_shift_fst (fun m n ↦ (m : 𝕂) * ((m : 𝕂) + 1) * C (m + 1) n) x y _ (by simp)
      (hFxx.congr_fun fun p ↦ by push_cast; ring)
  have hx2Fxx : HasSum
      (fun p : ℕ × ℕ ↦ (p.1 : 𝕂) * ((p.1 : 𝕂) - 1) * C p.1 p.2 * x ^ p.1 * y ^ p.2)
      (x * (x * deriv (fun u ↦ deriv (fun u' ↦ appellF1 α β β' γ u' y) u) x)) :=
    hasSum_prod_shift_fst (fun m n ↦ (m : 𝕂) * ((m : 𝕂) - 1) * C m n) x y _ (by simp)
      (hxFxx.congr_fun fun p ↦ by push_cast; ring)
  have hyFyx : HasSum
      (fun p : ℕ × ℕ ↦ ((p.1 : 𝕂) + 1) * (p.2 : 𝕂) * C (p.1 + 1) p.2 * x ^ p.1 * y ^ p.2)
      (y * deriv (fun u ↦ deriv (fun v ↦ appellF1 α β β' γ u v) y) x) :=
    hasSum_prod_shift_snd (fun m n ↦ ((m : 𝕂) + 1) * (n : 𝕂) * C (m + 1) n) x y _ (by simp)
      (hFyx.congr_fun fun p ↦ by push_cast; ring)
  have hxyFyx : HasSum
      (fun p : ℕ × ℕ ↦ (p.1 : 𝕂) * (p.2 : 𝕂) * C p.1 p.2 * x ^ p.1 * y ^ p.2)
      (x * (y * deriv (fun u ↦ deriv (fun v ↦ appellF1 α β β' γ u v) y) x)) :=
    hasSum_prod_shift_fst (fun m n ↦ (m : 𝕂) * (n : 𝕂) * C m n) x y _ (by simp)
      (hyFyx.congr_fun fun p ↦ by push_cast; ring)
  have hpos := (hxFxx.add hyFyx).add (hFx.mul_left γ)
  have hneg := (((hx2Fxx.add hxyFyx).add (hxFx.mul_left (α + β + 1))).add
    (hyFy.mul_left β)).add (hF.mul_left (α * β))
  have heq := (hpos.sub hneg).unique ((hasSum_zero (α := 𝕂)).congr_fun fun ⟨m, n⟩ ↦ calc
    ((m : 𝕂) * ((m : 𝕂) + 1) * C (m + 1) n * x ^ m * y ^ n +
        ((m : 𝕂) + 1) * (n : 𝕂) * C (m + 1) n * x ^ m * y ^ n +
        γ * (((m : 𝕂) + 1) * C (m + 1) n * x ^ m * y ^ n)) -
      (((m : 𝕂) * ((m : 𝕂) - 1) * C m n * x ^ m * y ^ n +
        (m : 𝕂) * (n : 𝕂) * C m n * x ^ m * y ^ n +
        (α + β + 1) * ((m : 𝕂) * C m n * x ^ m * y ^ n) +
        β * ((n : 𝕂) * C m n * x ^ m * y ^ n)) +
        α * β * (C m n * x ^ m * y ^ n))
      = ((γ + (m : 𝕂) + (n : 𝕂)) * (((m : 𝕂) + 1) * C (m + 1) n) -
          (α + (m : 𝕂) + (n : 𝕂)) * (β + (m : 𝕂)) * C m n) * x ^ m * y ^ n := by ring
    _ = 0 := by
      dsimp only [C]
      rw [appellF1Coeff_recurrence_left α β β' hγ m n, sub_self, zero_mul, zero_mul])
  linear_combination heq

/-- **Appell's second second-order partial differential equation for `F₁`** on `‖x‖ < 1`,
`‖y‖ < 1` when `γ + k ≠ 0` for all `k : ℕ`:
`y(1 - y) F_{yy} + x(1 - y) F_{yx} + (γ - (α + β' + 1)y) F_y - β' x F_x - α β' F = 0`. -/
theorem appellF1_pde_right (α β β' : 𝕂) {γ : 𝕂} (hγ : ∀ k : ℕ, γ + k ≠ 0) {x y : 𝕂}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    y * (1 - y) * deriv (fun v ↦ deriv (fun v' ↦ appellF1 α β β' γ x v') v) y +
      x * (1 - y) * deriv (fun v ↦ deriv (fun u ↦ appellF1 α β β' γ u v) x) y +
      (γ - (α + β' + 1) * y) * deriv (fun v ↦ appellF1 α β β' γ x v) y -
      β' * x * deriv (fun u ↦ appellF1 α β β' γ u y) x -
      α * β' * appellF1 α β β' γ x y = 0 := by
  have h := appellF1_pde_left α β' β hγ hy hx
  simp_rw [appellF1_symm α β' β γ _ _] at h
  exact h

end Calculus

/-! ### 5. Picard's Euler Integral Representation and Reduction to Gauss's `₂F₁` -/

section EulerAndReduction

private lemma neg_one_pow_mul_ringChoose_neg (b : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-b) n = (ascPochhammer ℝ n).eval b / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-b) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval b :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (b + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg (b : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval b / (n ! : ℝ) * y ^ n) ((1 - y) ^ (-b)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg]

private lemma summable_norm_ascPochhammer_div_factorial_mul_pow (b : ℝ) {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ ↦ ‖(ascPochhammer ℝ n).eval b / (n ! : ℝ) * x ^ n‖) := by
  refine (summable_norm_ordinaryHypergeometric b (1 : ℝ) (1 : ℝ) (abs_nonneg x) hx).congr
    fun n ↦ ?_
  have hn_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  simp only [Real.norm_eq_abs, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one, abs_mul,
    abs_inv, abs_div, abs_pow, abs_of_pos hn_pos]
  field_simp [hn_pos.ne']

private lemma ordinaryHypergeometric_zero_second {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] (a c x : K) :
    ordinaryHypergeometric a 0 c x = 1 := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [ascPochhammer_ne_zero_eval_zero K hn]

/-- Interval integrability of the Picard–Euler integrand
`u ↦ u ^ (α - 1) * (1 - u) ^ (γ - α - 1) * (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β')` on `0..1`
for `0 < α < γ`, `x < 1`, and `y < 1`. -/
theorem intervalIntegrable_appellF1EulerIntegrand {α : ℝ} (β β' : ℝ) {γ x y : ℝ}
    (hα : 0 < α) (hαγ : α < γ) (hx : x < 1) (hy : y < 1) :
    IntervalIntegrable
      (fun u : ℝ ↦
        u ^ (α - 1) * (1 - u) ^ (γ - α - 1) * (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β'))
      volume 0 1 := by
  have hw : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1) * (1 - u) ^ (γ - α - 1)) volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hα (sub_pos.mpr hαγ)
  have hlin_pos : ∀ z : ℝ, z < 1 → ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - z * u := by
    intro z hz u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h1 : 1 - z * u = (1 - u) + u * (1 - z) := by ring
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · norm_num
    · rw [h1]; linarith [mul_pos hu_pos (sub_pos.mpr hz), hu.2]
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β'))
      (Set.uIcc (0 : ℝ) 1) :=
    (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (hlin_pos x hx u hu).ne').mul
      (ContinuousOn.rpow_const (by fun_prop) fun u hu ↦ Or.inl (hlin_pos y hy u hu).ne')
  exact (hw.mul_continuousOn hcont).congr fun u _ ↦ by ring

/-- **Picard's single-integral Euler representation for Appell's `F₁`**: for real `0 < α < γ`,
`|x| < 1`, and `|y| < 1`,
`appellF1 α β β' γ x y = Γ(γ) / (Γ(α) * Γ(γ - α)) *`
`  ∫ u in 0..1, u ^ (α - 1) * (1 - u) ^ (γ - α - 1) * (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β')`. -/
theorem appellF1_eq_euler_integral {α : ℝ} (β β' : ℝ) {γ x y : ℝ}
    (hα : 0 < α) (hαγ : α < γ) (hx : |x| < 1) (hy : |y| < 1) :
    appellF1 α β β' γ x y =
      Real.Gamma γ / (Real.Gamma α * Real.Gamma (γ - α)) *
        ∫ u in (0 : ℝ)..1,
          u ^ (α - 1) * (1 - u) ^ (γ - α - 1) * (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β') := by
  have hγα : 0 < γ - α := sub_pos.mpr hαγ
  have hγ_pos : 0 < γ := hα.trans hαγ
  let f₁ : ℕ → ℝ := fun m ↦ (ascPochhammer ℝ m).eval β / (m ! : ℝ) * x ^ m
  let f₂ : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval β' / (n ! : ℝ) * y ^ n
  let c : ℕ → ℝ := fun k ↦ ∑ ij ∈ antidiagonal k, f₁ ij.1 * f₂ ij.2
  have hf₁_norm : Summable (fun m ↦ ‖f₁ m‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow β hx
  have hf₂_norm : Summable (fun n ↦ ‖f₂ n‖) :=
    summable_norm_ascPochhammer_div_factorial_mul_pow β' hy
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖f₁ p.1‖ * ‖f₂ p.2‖) :=
    Summable.mul_of_nonneg hf₁_norm hf₂_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hc_dom : Summable (fun k : ℕ ↦ ∑ ij ∈ antidiagonal k, ‖f₁ ij.1‖ * ‖f₂ ij.2‖) :=
    summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun m ↦ ‖f₁ m‖) (g := fun n ↦ ‖f₂ n‖) hprod_norm
  have hc_norm : Summable (fun k ↦ ‖c k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦
      (norm_sum_le (antidiagonal k) _).trans_eq
        (sum_congr rfl fun ij _ ↦ norm_mul (f₁ ij.1) (f₂ ij.2))) hc_dom
  have hbeta := hasSum_beta_power_series hα hγα hc_norm
    (f := fun u ↦ u ^ (α - 1) * (1 - u) ^ (γ - α - 1) * (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β'))
    fun u ⟨hu0, hu1⟩ ↦ by
      have hxu : |x * u| < 1 := by
        rw [abs_mul, abs_of_pos hu0]
        exact (mul_le_of_le_one_right (abs_nonneg x) hu1.le).trans_lt hx
      have hyu : |y * u| < 1 := by
        rw [abs_mul, abs_of_pos hu0]
        exact (mul_le_of_le_one_right (abs_nonneg y) hu1.le).trans_lt hy
      have hcu_sum : Summable (fun k : ℕ ↦ c k * u ^ k) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
          rw [norm_mul, Real.norm_eq_abs (u ^ k), abs_pow, abs_of_pos hu0]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hu0.le hu1.le)) hc_norm)
      have hcu_eq : ∑' k : ℕ, c k * u ^ k = (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β') := by
        have hs₁ := hasSum_one_sub_rpow_neg β hxu
        have hs₂ := hasSum_one_sub_rpow_neg β' hyu
        have hn₁ := summable_norm_ascPochhammer_div_factorial_mul_pow β hxu
        have hn₂ := summable_norm_ascPochhammer_div_factorial_mul_pow β' hyu
        rw [← hs₁.tsum_eq, ← hs₂.tsum_eq,
          tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn₁ hn₂]
        refine tsum_congr fun k ↦ ?_
        dsimp only [c, f₁, f₂]
        rw [sum_mul]
        refine sum_congr rfl fun ij hij ↦ ?_
        rw [← mem_antidiagonal.mp hij, pow_add, mul_pow, mul_pow]
        ring
      have hcu_hasSum : HasSum (fun k : ℕ ↦ c k * u ^ k)
          ((1 - x * u) ^ (-β) * (1 - y * u) ^ (-β')) :=
        hcu_eq ▸ hcu_sum.hasSum
      rw [mul_assoc (u ^ (α - 1) * (1 - u) ^ (γ - α - 1))]
      refine (hcu_hasSum.mul_left (u ^ (α - 1) * (1 - u) ^ (γ - α - 1))).congr_fun fun k ↦ ?_
      simp only [smul_eq_mul]
      ring
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hy_norm : ‖y‖ < 1 := by simpa [Real.norm_eq_abs] using hy
  have hlhs : HasSum
      (fun k : ℕ ↦ ∑ ij ∈ antidiagonal k, appellF1Coeff α β β' γ ij.1 ij.2 * x ^ ij.1 * y ^ ij.2)
      (appellF1 α β β' γ x y) :=
    hasSum_antidiagonal_of_summable (summable_norm_appellF1Term α β β' γ hx_norm hy_norm).of_norm
  refine hlhs.unique
    ((hbeta.mul_left (Real.Gamma γ / (Real.Gamma α * Real.Gamma (γ - α)))).congr_fun fun k ↦ ?_)
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hGγα : Real.Gamma (γ - α) ≠ 0 := (Real.Gamma_pos_of_pos hγα).ne'
  have hGγ : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ_pos).ne'
  have hGαk : Real.Gamma (α + k) = (ascPochhammer ℝ k).eval α * Real.Gamma α :=
    (div_eq_iff hGα).mp
      (Real.Gamma_add_nat_div_Gamma_eq α fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hGγk : Real.Gamma (γ + k) = (ascPochhammer ℝ k).eval γ * Real.Gamma γ :=
    (div_eq_iff hGγ).mp
      (Real.Gamma_add_nat_div_Gamma_eq γ fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hpoch_γ : (ascPochhammer ℝ k).eval γ ≠ 0 :=
    ascPochhammer_eval_ne_zero fun j _ ↦ by positivity
  have hpref : Real.Gamma γ / (Real.Gamma α * Real.Gamma (γ - α)) *
      ProbabilityTheory.beta (α + k) (γ - α) =
      (ascPochhammer ℝ k).eval α * ((ascPochhammer ℝ k).eval γ)⁻¹ := by
    simp only [ProbabilityTheory.beta]
    rw [show α + (k : ℝ) + (γ - α) = γ + k by ring, hGαk, hGγk]
    field_simp [hGα, hGγα, hGγ, hpoch_γ]
  dsimp only [c]
  rw [smul_eq_mul, ← mul_assoc, hpref, mul_sum]
  refine sum_congr rfl fun ij hij ↦ ?_
  have hm_ne : (ij.1 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ij.1.factorial_ne_zero
  have hn_ne : (ij.2 ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ij.2.factorial_ne_zero
  dsimp only [f₁, f₂]
  rw [appellF1Coeff, mem_antidiagonal.mp hij]
  field_simp [hm_ne, hn_ne]

/-- **Diagonal reduction of Appell's `F₁` to Gauss's `₂F₁`**: on `‖x‖ < 1` over `[RCLike 𝕂]`,
`F₁(α; β, β'; γ; x, x) = ₂F₁(α, β + β'; γ; x)`. -/
theorem appellF1_diag {𝕂 : Type*} [RCLike 𝕂] (α β β' γ : 𝕂) {x : 𝕂} (hx : ‖x‖ < 1) :
    appellF1 α β β' γ x x = ordinaryHypergeometric α (β + β') γ x := by
  rw [appellF1, tsum_prod_eq_tsum_antidiagonal
    (summable_norm_appellF1Term α β β' γ hx hx).of_norm,
    ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun m n ↦ appellF1Coeff α β β' γ m n * x ^ m * x ^ n)]
  have hk_ne : (k ! : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hterm : ∀ m ∈ range (k + 1),
      appellF1Coeff α β β' γ m (k - m) * x ^ m * x ^ (k - m) =
        ((k ! : 𝕂)⁻¹ * (ascPochhammer 𝕂 k).eval α * ((ascPochhammer 𝕂 k).eval γ)⁻¹ * x ^ k) *
          ((k.choose m : 𝕂) * (ascPochhammer 𝕂 m).eval β *
            (ascPochhammer 𝕂 (k - m)).eval β') := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hpow : x ^ m * x ^ (k - m) = x ^ k := by rw [← pow_add, Nat.add_sub_of_le hmk]
    have hchoose := choose_eq_factorial_mul_inv (K := 𝕂) hmk
    rw [mul_assoc (appellF1Coeff _ _ _ _ _ _), hpow, appellF1Coeff, Nat.add_sub_of_le hmk, hchoose]
    field_simp [hk_ne]
  rw [sum_congr rfl hterm, ← mul_sum, ← ascPochhammer_eval_add_eq_sum β β' k, smul_eq_mul]
  ring

/-- **Elementary diagonal reduction when `γ = β + β'`**: for `|x| < 1` and `γ + k ≠ 0` (`∀ k`),
`F₁(α; β, β'; β + β'; x, x) = (1 - x) ^ (-α)`. -/
theorem appellF1_diag_of_add {α β β' γ x : ℝ} (hγ : ∀ k : ℕ, γ + k ≠ 0) (hγβ : γ = β + β')
    (hx : |x| < 1) :
    appellF1 α β β' γ x x = (1 - x) ^ (-α) := by
  rw [appellF1_diag α β β' γ (by simpa [Real.norm_eq_abs] using hx), ← hγβ,
    Real.ordinaryHypergeometric_euler_transform α γ hγ hx, sub_self,
    ordinaryHypergeometric_zero_second, show γ - α - γ = -α by ring, mul_one]

/-- **Möbius change of variables in Picard's Euler integral when `γ = β + β'`**: for `γ = β + β'`,
`x < 1`, and `y < 1`, substituting `v = (1 - y) * u / (1 - y * u)` transforms the Appell `F₁`
Euler integral into `(1 - y) ^ (-α)` times Gauss's `₂F₁` Euler integral at `(x - y) / (1 - y)`. -/
theorem appellF1_euler_integral_mobius {α β β' γ x y : ℝ}
    (hγβ : γ = β + β') (hx : x < 1) (hy : y < 1) :
    ∫ u in (0 : ℝ)..1,
        u ^ (α - 1) * (1 - u) ^ (γ - α - 1) * (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β') =
      (1 - y) ^ (-α) *
        ∫ v in (0 : ℝ)..1,
          v ^ (α - 1) * (1 - v) ^ (γ - α - 1) * (1 - ((x - y) / (1 - y)) * v) ^ (-β) := by
  have hy_pos : 0 < 1 - y := sub_pos.mpr hy
  let θ : ℝ → ℝ := fun u ↦ (1 - y) * u / (1 - y * u)
  let θ' : ℝ → ℝ := fun u ↦ (1 - y) / (1 - y * u) ^ 2
  let g : ℝ → ℝ := fun v ↦
    v ^ (α - 1) * (1 - v) ^ (γ - α - 1) * (1 - ((x - y) / (1 - y)) * v) ^ (-β)
  have hden_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - y * u := fun u ⟨hu0, _⟩ ↦ by
    have h1 : 1 - y * u = (1 - u) + u * (1 - y) := by ring
    rcases eq_or_lt_of_le hu0 with rfl | hu_pos
    · norm_num
    · rw [h1]; linarith [mul_pos hu_pos hy_pos]
  have hθ_cont : ContinuousOn θ (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ (hden_pos u hu).ne'
  have hθ_deriv : ∀ u ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt θ (θ' u) u := by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one]; intro u hu
    have hdu : 1 - y * u ≠ 0 := (hden_pos u ⟨hu.1.le, hu.2.le⟩).ne'
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - y) * t) ((1 - y) * 1) u :=
      (hasDerivAt_id u).const_mul (1 - y)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 - y * t) (0 - y * 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul y)
    exact (hd1.div hd2 hdu).congr_deriv (by dsimp only [θ']; ring)
  have hθ'_nn : ∀ u ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ θ' u := by
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one]; intro u _; dsimp only [θ']; positivity
  have hθ0 : θ 0 = 0 := by simp [θ]
  have hθ1 : θ 1 = 1 := by simp [θ, hy_pos.ne']
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (g := g) hθ_cont hθ_deriv hθ'_nn
  rw [hθ0, hθ1] at hsub
  rw [show (∫ v in (0 : ℝ)..1,
      v ^ (α - 1) * (1 - v) ^ (γ - α - 1) * (1 - ((x - y) / (1 - y)) * v) ^ (-β)) =
      ∫ v in (0 : ℝ)..1, g v from rfl, ← hsub, ← intervalIntegral.integral_const_mul]
  have h_ae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_iff.mpr (show volume {u : ℝ | ¬ u ≠ 1} = 0 by simp)] with u hu1 hu
    exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [h_ae] with u hu hmem
  obtain ⟨hu0, hu1⟩ := hu hmem
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hD : 0 < 1 - y * u := hden_pos u ⟨hu0.le, hu1.le⟩
  have hxu : 0 < 1 - x * u := by
    have : 1 - x * u = (1 - u) + u * (1 - x) := by ring
    rw [this]; linarith [mul_pos hu0 (sub_pos.mpr hx)]
  dsimp only [Function.comp_def, g, θ, θ']
  have h_one_sub_θ : 1 - (1 - y) * u / (1 - y * u) = (1 - u) / (1 - y * u) := by
    field_simp [hD.ne']; ring
  have h_lin_θ : 1 - (x - y) / (1 - y) * ((1 - y) * u / (1 - y * u)) =
      (1 - x * u) / (1 - y * u) := by
    field_simp [hy_pos.ne', hD.ne']; ring
  rw [h_one_sub_θ, h_lin_θ,
    Real.div_rpow (mul_pos hy_pos hu0).le hD.le, Real.mul_rpow hy_pos.le hu0.le,
    Real.div_rpow h1u.le hD.le, Real.div_rpow hxu.le hD.le]
  have hE_cancel : (1 - y) ^ (-α) * (1 - y) ^ (α - 1) * (1 - y) = 1 := by
    rw [← Real.rpow_add hy_pos, show -α + (α - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one,
      inv_mul_cancel₀ hy_pos.ne']
  have hD_sq : ((1 - y * u) ^ 2)⁻¹ = (1 - y * u) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast (1 - y * u) 2, ← Real.rpow_neg hD.le]; norm_num
  have hD_combine :
      ((1 - y * u) ^ (α - 1))⁻¹ * ((1 - y * u) ^ (γ - α - 1))⁻¹ *
        ((1 - y * u) ^ (-β))⁻¹ * ((1 - y * u) ^ 2)⁻¹ = (1 - y * u) ^ (-β') := by
    rw [← Real.rpow_neg hD.le, ← Real.rpow_neg hD.le, ← Real.rpow_neg hD.le, hD_sq,
      ← Real.rpow_add hD, ← Real.rpow_add hD, ← Real.rpow_add hD]
    congr 1; linarith [hγβ]
  simp only [div_eq_mul_inv]
  refine Eq.symm ?_
  calc (1 - y) ^ (-α) *
        ((1 - y) ^ (α - 1) * u ^ (α - 1) * ((1 - y * u) ^ (α - 1))⁻¹ *
          ((1 - u) ^ (γ - α - 1) * ((1 - y * u) ^ (γ - α - 1))⁻¹) *
          ((1 - x * u) ^ (-β) * ((1 - y * u) ^ (-β))⁻¹) *
          ((1 - y) * ((1 - y * u) ^ 2)⁻¹))
      = ((1 - y) ^ (-α) * (1 - y) ^ (α - 1) * (1 - y)) *
          (u ^ (α - 1) * (1 - u) ^ (γ - α - 1) * (1 - x * u) ^ (-β)) *
          (((1 - y * u) ^ (α - 1))⁻¹ * ((1 - y * u) ^ (γ - α - 1))⁻¹ *
            ((1 - y * u) ^ (-β))⁻¹ * ((1 - y * u) ^ 2)⁻¹) := by ring
    _ = u ^ (α - 1) * (1 - u) ^ (γ - α - 1) * (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β') := by
      rw [hE_cancel, hD_combine, one_mul]

/-- **Integral-regime reduction of `F₁(α; β, β'; β + β'; x, y)` to Gauss's `₂F₁`**: for
`0 < α < γ`, `γ = β + β'`, `|x| < 1`, `|y| < 1`, and `|(x - y) / (1 - y)| < 1`,
`appellF1 α β β' γ x y = (1 - y) ^ (-α) * ordinaryHypergeometric α β γ ((x - y) / (1 - y))`. -/
theorem appellF1_eq_ordinaryHypergeometric_of_euler {α β β' γ x y : ℝ}
    (hα : 0 < α) (hαγ : α < γ) (hγβ : γ = β + β')
    (hx : |x| < 1) (hy : |y| < 1) (hxy : |(x - y) / (1 - y)| < 1) :
    appellF1 α β β' γ x y =
      (1 - y) ^ (-α) * ordinaryHypergeometric α β γ ((x - y) / (1 - y)) := by
  rw [appellF1_eq_euler_integral β β' hα hαγ hx hy,
    appellF1_euler_integral_mobius hγβ (abs_lt.mp hx).2 (abs_lt.mp hy).2,
    Real.ordinaryHypergeometric_eq_euler_integral β hα hαγ hxy]
  ring

private lemma sum_antidiagonal_appellF1_shift {α β β' γ : ℝ} (hγ : ∀ k : ℕ, γ + k ≠ 0)
    (hγβ : γ = β + β') (d y : ℝ) (j s : ℕ) :
    ∑ rn ∈ antidiagonal s,
        appellF1Coeff α β β' γ (j + rn.1) rn.2 *
          (((j + rn.1).choose j : ℝ) * d ^ j * y ^ rn.1) * y ^ rn.2 =
      ordinaryHypergeometricCoefficient α β γ j * d ^ j *
        ((ascPochhammer ℝ s).eval (α + j) / (s ! : ℝ) * y ^ s) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun r n ↦
    appellF1Coeff α β β' γ (j + r) n * (((j + r).choose j : ℝ) * d ^ j * y ^ r) * y ^ n)]
  have hj_ne : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hs_ne : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hγj_ne : (ascPochhammer ℝ j).eval γ ≠ 0 := ascPochhammer_eval_ne_zero fun i _ ↦ hγ i
  have hγjs_ne : (ascPochhammer ℝ s).eval (γ + j) ≠ 0 :=
    ascPochhammer_eval_ne_zero fun i _ ↦ by simpa [add_assoc, ← Nat.cast_add] using hγ (j + i)
  have hterm : ∀ r ∈ range (s + 1),
      appellF1Coeff α β β' γ (j + r) (s - r) *
        (((j + r).choose j : ℝ) * d ^ j * y ^ r) * y ^ (s - r) =
      (ordinaryHypergeometricCoefficient α β γ j * d ^ j *
        ((ascPochhammer ℝ s).eval (α + j) / (s ! : ℝ) * y ^ s) *
        ((ascPochhammer ℝ s).eval (γ + j))⁻¹) *
      ((s.choose r : ℝ) * (ascPochhammer ℝ r).eval (β + j) *
        (ascPochhammer ℝ (s - r)).eval β') := by
    intro r hr
    have hrs : r ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hsum_jrs : (j + r) + (s - r) = j + s := by omega
    have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hsr_ne : ((s - r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (s - r).factorial_ne_zero
    have hchoose_jr := choose_eq_factorial_mul_inv (K := ℝ) (Nat.le_add_right j r)
    rw [Nat.add_sub_cancel_left] at hchoose_jr
    have hjr_ne : ((j + r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + r).factorial_ne_zero
    have hchoose_sr := choose_eq_factorial_mul_inv (K := ℝ) hrs
    have hypow : d ^ j * y ^ r * y ^ (s - r) = d ^ j * y ^ s := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hrs]
    rw [appellF1Coeff, hsum_jrs, ascPochhammer_eval_add_nat j s α,
      ascPochhammer_eval_add_nat j r β, ascPochhammer_eval_add_nat j s γ,
      hchoose_jr, hchoose_sr, ordinaryHypergeometricCoefficient]
    field_simp [hj_ne, hs_ne, hr_ne, hsr_ne, hjr_ne, hγj_ne, hγjs_ne]
    linear_combination
      (ascPochhammer ℝ j).eval α * (ascPochhammer ℝ s).eval (α + j) *
        (ascPochhammer ℝ j).eval β * (ascPochhammer ℝ r).eval (β + j) *
        (ascPochhammer ℝ (s - r)).eval β' * hypow
  rw [sum_congr rfl hterm, ← mul_sum, ← ascPochhammer_eval_add_eq_sum (β + j) β' s,
    show (β + (j : ℝ)) + β' = γ + j by linarith [hγβ]]
  field_simp [hγjs_ne]

/-- **Appell's reduction of `F₁(α; β, β'; β + β'; x, y)` to Gauss's `₂F₁` (`y ≤ x`)**: for arbitrary
real parameters with `γ + k ≠ 0` (`∀ k : ℕ`) and `γ = β + β'`, and `0 ≤ y ≤ x < 1`,
`appellF1 α β β' γ x y = (1 - y) ^ (-α) * ordinaryHypergeometric α β γ ((x - y) / (1 - y))`. -/
theorem appellF1_eq_ordinaryHypergeometric_of_add_left {α β β' γ x y : ℝ}
    (hγ : ∀ k : ℕ, γ + k ≠ 0) (hγβ : γ = β + β') (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x < 1) :
    appellF1 α β β' γ x y =
      (1 - y) ^ (-α) * ordinaryHypergeometric α β γ ((x - y) / (1 - y)) := by
  set d : ℝ := x - y with hd_def
  have hd0 : 0 ≤ d := sub_nonneg.mpr hyx
  have hdy : d + y = x := sub_add_cancel x y
  have hx0 : 0 ≤ x := hy0.trans hyx
  have hy1 : y < 1 := hyx.trans_lt hx1
  have hy_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hx_abs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hy_abs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx_abs
  have hy_norm : ‖y‖ < 1 := by simpa [Real.norm_eq_abs] using hy_abs
  have hd_div_nn : 0 ≤ d / (1 - y) := div_nonneg hd0 hy_pos.le
  have hd_div_lt : d / (1 - y) < 1 := (div_lt_one hy_pos).mpr (by linarith)
  have hd_div_norm : ‖d / (1 - y)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hd_div_nn]; exact hd_div_lt
  let T : (ℕ × ℕ) × ℕ → ℝ := fun p ↦
    appellF1Coeff α β β' γ (p.1.1 + p.1.2) p.2 *
      (((p.1.1 + p.1.2).choose p.1.1 : ℝ) * d ^ p.1.1 * y ^ p.1.2) * y ^ p.2
  have hpow_m : ∀ m : ℕ, ∑ j ∈ range (m + 1), (m.choose j : ℝ) * d ^ j * y ^ (m - j) = x ^ m :=
    fun m ↦ by rw [← hdy, add_pow]; exact sum_congr rfl fun j _ ↦ by ring
  have h_binom_norm : ∀ m n : ℕ,
      ∑ jr ∈ antidiagonal m, ‖T (jr, n)‖ =
        ‖appellF1Coeff α β β' γ m n * x ^ m * y ^ n‖ := fun m n ↦ by
    have hnonneg_jr : ∀ jr ∈ antidiagonal m,
        ‖T (jr, n)‖ =
          ‖appellF1Coeff α β β' γ m n‖ *
            ((m.choose jr.1 : ℝ) * d ^ jr.1 * y ^ jr.2) * y ^ n := fun jr hjr ↦ by
      dsimp only [T]
      rw [mem_antidiagonal.mp hjr, Real.norm_eq_abs, abs_mul, abs_mul, ← Real.norm_eq_abs,
        abs_of_nonneg (by positivity), abs_of_nonneg (pow_nonneg hy0 n)]
    rw [sum_congr rfl hnonneg_jr, ← sum_mul, ← mul_sum,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun j r ↦ (m.choose j : ℝ) * d ^ j * y ^ r),
      hpow_m m, Real.norm_eq_abs (appellF1Coeff _ _ _ _ _ _ * _ * _), abs_mul, abs_mul,
      ← Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 m), abs_of_nonneg (pow_nonneg hy0 n)]
  have h_binom_val : ∀ m n : ℕ,
      ∑ jr ∈ antidiagonal m, T (jr, n) = appellF1Coeff α β β' γ m n * x ^ m * y ^ n := fun m n ↦ by
    have hterm : ∀ jr ∈ antidiagonal m,
        T (jr, n) =
          appellF1Coeff α β β' γ m n *
            ((m.choose jr.1 : ℝ) * d ^ jr.1 * y ^ jr.2) * y ^ n := fun jr hjr ↦ by
      dsimp only [T]; rw [mem_antidiagonal.mp hjr]
    rw [sum_congr rfl hterm, ← sum_mul, ← mul_sum,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun j r ↦ (m.choose j : ℝ) * d ^ j * y ^ r),
      hpow_m m]
  have hF_swap_norm : Summable (fun q : ℕ × ℕ ↦
      ‖appellF1Coeff α β β' γ q.2 q.1 * x ^ q.2 * y ^ q.1‖) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr (summable_norm_appellF1Term α β β' γ hx_norm hy_norm)
  have hF_swap_iter := (summable_prod_of_nonneg
    (f := fun q : ℕ × ℕ ↦ ‖appellF1Coeff α β β' γ q.2 q.1 * x ^ q.2 * y ^ q.1‖)
    (fun _ ↦ norm_nonneg _)).mp hF_swap_norm
  have hT_swap_norm : Summable (fun q : ℕ × (ℕ × ℕ) ↦ ‖T (q.2, q.1)‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have h1 : ∀ n : ℕ, Summable (fun jr : ℕ × ℕ ↦ ‖T (jr, n)‖) := fun n ↦ by
      rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff]
      dsimp only [Function.comp_def]
      rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
      refine ⟨fun _ ↦ (hasSum_fintype _).summable, (hF_swap_iter.1 n).congr fun m ↦ ?_⟩
      rw [← h_binom_norm m n, ← Finset.sum_finset_coe, ← tsum_fintype (L := .unconditional _)]
      rfl
    refine ⟨h1, hF_swap_iter.2.congr fun n ↦ ?_⟩
    rw [tsum_prod_eq_tsum_antidiagonal (h1 n)]
    exact (tsum_congr fun m ↦ h_binom_norm m n).symm
  have hT_norm : Summable (fun p : (ℕ × ℕ) × ℕ ↦ ‖T p‖) :=
    (Equiv.prodComm (ℕ × ℕ) ℕ).summable_iff.mpr hT_swap_norm
  have hWay1 : ∑' p : (ℕ × ℕ) × ℕ, T p = appellF1 α β β' γ x y := by
    have hT_swap : Summable (fun q : ℕ × (ℕ × ℕ) ↦ T (q.2, q.1)) := hT_swap_norm.of_norm
    rw [← (Equiv.prodComm ℕ (ℕ × ℕ)).tsum_eq T]
    dsimp only [Equiv.prodComm_apply, Prod.swap]
    rw [hT_swap.tsum_prod]
    have hinner : ∀ n : ℕ, ∑' jr : ℕ × ℕ, T (jr, n) =
        ∑' m : ℕ, appellF1Coeff α β β' γ m n * x ^ m * y ^ n := fun n ↦ by
      have hjr : Summable (fun jr : ℕ × ℕ ↦ T (jr, n)) :=
        ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hT_swap_norm).1 n |>.of_norm
      rw [tsum_prod_eq_tsum_antidiagonal hjr]
      exact tsum_congr fun m ↦ h_binom_val m n
    simp_rw [hinner]
    rw [← hF_swap_norm.of_norm.tsum_prod, appellF1]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq
      (fun p : ℕ × ℕ ↦ appellF1Coeff α β β' γ p.1 p.2 * x ^ p.1 * y ^ p.2)
  have hT_assoc_norm : Summable (fun q : ℕ × (ℕ × ℕ) ↦ ‖T ((q.1, q.2.1), q.2.2)‖) :=
    (Equiv.prodAssoc ℕ ℕ ℕ).symm.summable_iff.mpr hT_norm
  have hWay2 : ∑' p : (ℕ × ℕ) × ℕ, T p =
      (1 - y) ^ (-α) * ordinaryHypergeometric α β γ (d / (1 - y)) := by
    rw [← (Equiv.prodAssoc ℕ ℕ ℕ).symm.tsum_eq T]
    change (∑' q : ℕ × (ℕ × ℕ), T ((q.1, q.2.1), q.2.2)) = _
    rw [hT_assoc_norm.of_norm.tsum_prod]
    have hinner_j : ∀ j : ℕ, ∑' rn : ℕ × ℕ, T ((j, rn.1), rn.2) =
        (1 - y) ^ (-α) * (ordinaryHypergeometricCoefficient α β γ j * (d / (1 - y)) ^ j) :=
      fun j ↦ by
        have hrn : Summable (fun rn : ℕ × ℕ ↦ T ((j, rn.1), rn.2)) :=
          ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hT_assoc_norm).1 j |>.of_norm
        rw [tsum_prod_eq_tsum_antidiagonal hrn]
        dsimp only [T]
        simp_rw [sum_antidiagonal_appellF1_shift hγ hγβ d y j]
        rw [tsum_mul_left, (hasSum_one_sub_rpow_neg (α + j) hy_abs).tsum_eq]
        have hy_pow : (1 - y) ^ (-(α + (j : ℝ))) = (1 - y) ^ (-α) * ((1 - y) ^ j)⁻¹ := by
          rw [show -(α + (j : ℝ)) = -α + -(j : ℝ) by ring, Real.rpow_add hy_pos,
            Real.rpow_neg hy_pos.le (j : ℝ), Real.rpow_natCast]
        rw [hy_pow, div_pow, div_eq_mul_inv]
        ring
    simp_rw [hinner_j]
    rw [tsum_mul_left, (hasSum_ordinaryHypergeometric α β γ hd_div_norm).tsum_eq]
  rw [← hWay1, hWay2]

/-- **Appell's reduction of `F₁(α; β, β'; β + β'; x, y)` to Gauss's `₂F₁` (`x ≤ y`)**: for arbitrary
real parameters with `γ + k ≠ 0` (`∀ k : ℕ`) and `γ = β + β'`, and `0 ≤ x ≤ y < 1`,
`appellF1 α β β' γ x y = (1 - x) ^ (-α) * ordinaryHypergeometric α β' γ ((y - x) / (1 - x))`. -/
theorem appellF1_eq_ordinaryHypergeometric_of_add_right {α β β' γ x y : ℝ}
    (hγ : ∀ k : ℕ, γ + k ≠ 0) (hγβ : γ = β + β') (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    appellF1 α β β' γ x y =
      (1 - x) ^ (-α) * ordinaryHypergeometric α β' γ ((y - x) / (1 - x)) := by
  rw [appellF1_symm]
  exact appellF1_eq_ordinaryHypergeometric_of_add_left hγ (by linarith) hx0 hxy hy1

/-! ### 6. Concrete Non-Degenerate Evaluations and Terminating Witnesses -/

/-- Irrational midpoint evaluation `F₁(1/2; 1/2, 1/2; 1; 1/2, 1/2) = √2`. -/
theorem appellF1_half_diag_half :
    appellF1 (1 / 2 : ℝ) (1 / 2) (1 / 2) 1 (1 / 2) (1 / 2) = √2 := by
  have hγ : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  rw [appellF1_diag_of_add hγ (by norm_num) (by norm_num),
    show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), inv_inv, ← Real.sqrt_eq_rpow]

/-- Exact bilinear polynomial evaluation of `F₁(α; -1, -1; γ; x, y)` over any topological field
when `γ ≠ 0` and `γ + 1 ≠ 0`, exhibiting the coupled `(1, 1)` Pochhammer term. -/
theorem appellF1_neg_one_neg_one {K : Type*} [Field K] [TopologicalSpace K] (α : K) {γ : K}
    (hγ0 : γ ≠ 0) (hγ1 : γ + 1 ≠ 0) (x y : K) :
    appellF1 α (-1) (-1) γ x y =
      1 - α / γ * x - α / γ * y + α * (α + 1) / (γ * (γ + 1)) * x * y := by
  classical
  let S : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  rw [appellF1, tsum_eq_sum (s := S)]
  · have h01 : ((0 : ℕ), (0 : ℕ)) ∉ ({(1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) := by decide
    have h10 : ((1 : ℕ), (0 : ℕ)) ∉ ({(0, 1), (1, 1)} : Finset (ℕ × ℕ)) := by decide
    have h01' : ((0 : ℕ), (1 : ℕ)) ∉ ({(1, 1)} : Finset (ℕ × ℕ)) := by decide
    dsimp only [S]
    rw [sum_insert h01, sum_insert h10, sum_insert h01', sum_singleton]
    simp only [appellF1Coeff, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
      one_mul, Nat.add_zero, Nat.zero_add, ascPochhammer_zero, eval_one, pow_zero, pow_one,
      mul_one]
    have hp1 : ∀ u : K, (ascPochhammer K 1).eval u = u := fun u ↦ by
      rw [eval_ascPochhammer_succ_left 0 u]; simp
    have hp2 : ∀ u : K, (ascPochhammer K 2).eval u = u * (u + 1) := fun u ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, eval_ascPochhammer_succ_left 1 u, hp1]
    rw [hp1, hp1, hp1, hp2, hp2]
    field_simp [hγ0, hγ1]
    ring
  · rintro ⟨m, n⟩ hmem
    by_cases hm : 2 ≤ m
    · have h0 : (ascPochhammer K m).eval (-(1 : K)) = 0 := by
        simpa using ascPochhammer_eval_neg_natCast_of_lt (R := K) (k := 1) (n := m) (by omega)
      simp [appellF1Coeff, h0]
    · by_cases hn : 2 ≤ n
      · have h0 : (ascPochhammer K n).eval (-(1 : K)) = 0 := by
          simpa using ascPochhammer_eval_neg_natCast_of_lt (R := K) (k := 1) (n := n) (by omega)
        simp [appellF1Coeff, h0]
      · exfalso
        apply hmem
        interval_cases m <;> interval_cases n <;> simp [S]

/-- Concrete rational witness `F₁(1; -1, -1; 3; 1/2, 1/4) = 37/48` over `ℚ`. -/
theorem appellF1_witness_rat :
    appellF1 (1 : ℚ) (-1) (-1) 3 (1 / 2) (1 / 4) = 37 / 48 := by
  rw [appellF1_neg_one_neg_one (1 : ℚ) (by norm_num) (by norm_num) (1 / 2) (1 / 4)]
  norm_num

end EulerAndReduction

end Hypergeometric

end
