module

public import PaperLib.Analysis.Complex.LogarithmicPotential.JoukowskyOuterInv
public import PaperLib.Analysis.Complex.LogarithmicPotential.NodalAsymptotics
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.MonicJacobi
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.Analysis.SpecialFunctions.GammaRatio
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Exterior Darboux–Szegő Asymptotics of Jacobi Polynomials

Proves the exterior Darboux–Szegő asymptotics (with explicit $O(n^{-1})$ rates) for monic and
classical complex-parameter Jacobi polynomials on compact subsets of $\mathbb{C} \setminus [-1, 1]$
using the conformal outer Joukowsky inverse `Complex.joukowskyOuterInv`, together with the Szegő
outer factor, two-sided exterior bounds, and a maximum-modulus upper bound on $[-1, 1]$.

## Main declarations

* `Polynomial.jacobiOuterFactor`, `Polynomial.jacobiOuterFactor_ne_zero`,
  `Polynomial.differentiableOn_jacobiOuterFactor`, `Polynomial.tendsto_jacobiOuterFactor_atTop`.
* `Polynomial.monicJacobiPoly_outer_asymptotic`,
  `Polynomial.tendstoUniformlyOn_monicJacobiPoly_div_outer`,
  `Polynomial.norm_monicJacobiPoly_outer_bounds`, `Polynomial.norm_monicJacobiPoly_Icc_le`,
  `Polynomial.jacobiPoly_outer_asymptotic_rate`, `Polynomial.jacobiPoly_outer_asymptotic`.
* `Polynomial.monicJacobiPoly_chebyshev_outer_witness`,
  `Polynomial.jacobiPoly_chebyshev_outer_witness`.

* Following G. Szegő, *Orthogonal Polynomials*, 4th ed.,
  AMS Colloquium Publications 23 (1975), Ch. VIII (§8.21), and Darboux's method:
  -:
    `Polynomial.jacobiOuterFactor` and its nonvanishing, holomorphicity, and limit at $+\infty$.
  -
:
    exterior asymptotics with $O(n^{-1})$ rates, bound on $[-1, 1]$, and Chebyshev witnesses.

## References

* Roberto S. Costas-Santos, *On Polar Jacobi Polynomials*, arXiv:2409.04502 (2024) (source
  licensed under CC0 1.0).
-/

public section

open Filter Topology

namespace Polynomial

/-! ### Szegő outer factor for Jacobi polynomials -/

/-- The Szegő outer factor
$F_{\alpha, \beta}(z) = (1 - \varphi(z)^{-1})^{\alpha + 1/2}(1 + \varphi(z)^{-1})^{\beta + 1/2}$
for complex Jacobi parameters $\alpha, \beta \in \mathbb{C}$. -/
noncomputable def jacobiOuterFactor (α β z : ℂ) : ℂ :=
  (1 - (Complex.joukowskyOuterInv z)⁻¹) ^ (α + 1 / 2) *
    (1 + (Complex.joukowskyOuterInv z)⁻¹) ^ (β + 1 / 2)

/-- Explicit formula for `Polynomial.jacobiOuterFactor`. -/
theorem jacobiOuterFactor_def (α β z : ℂ) :
    jacobiOuterFactor α β z =
      (1 - (Complex.joukowskyOuterInv z)⁻¹) ^ (α + 1 / 2) *
        (1 + (Complex.joukowskyOuterInv z)⁻¹) ^ (β + 1 / 2) := by
  unfold jacobiOuterFactor; rfl

/-- At $\alpha = \beta = -1/2$, `Polynomial.jacobiOuterFactor` is identically $1$. -/
@[simp, grind =]
theorem jacobiOuterFactor_chebyshev (z : ℂ) : jacobiOuterFactor (-1 / 2) (-1 / 2) z = 1 := by
  rw [jacobiOuterFactor_def]; norm_num

private lemma one_sub_and_add_inv_mem_slitPlane {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    1 - (Complex.joukowskyOuterInv z)⁻¹ ∈ Complex.slitPlane ∧
      1 + (Complex.joukowskyOuterInv z)⁻¹ ∈ Complex.slitPlane := by
  set u := (Complex.joukowskyOuterInv z)⁻¹
  have hinv : ‖u‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ ((Complex.one_lt_norm_joukowskyOuterInv_iff z).mpr hz)
  have habs := Complex.abs_re_le_norm u; refine ⟨Or.inl ?_, Or.inl ?_⟩
  · simp only [Complex.sub_re, Complex.one_re]; linarith [le_abs_self u.re]
  · simp only [Complex.add_re, Complex.one_re]; linarith [neg_abs_le u.re]

/-- The Szegő outer factor never vanishes on $\mathbb{C} \setminus [-1, 1]$. -/
theorem jacobiOuterFactor_ne_zero (α β : ℂ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) : jacobiOuterFactor α β z ≠ 0 := by
  rw [jacobiOuterFactor_def]; obtain ⟨h1, h2⟩ := one_sub_and_add_inv_mem_slitPlane hz
  exact mul_ne_zero ((Complex.cpow_ne_zero_iff).mpr (Or.inl (Complex.slitPlane_ne_zero h1)))
    ((Complex.cpow_ne_zero_iff).mpr (Or.inl (Complex.slitPlane_ne_zero h2)))

private lemma hasDerivAt_jacobiOuterFactor (α β : ℂ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (jacobiOuterFactor α β)
      (jacobiOuterFactor α β z *
        (deriv Complex.joukowskyOuterInv z / Complex.joukowskyOuterInv z ^ 2 *
          ((α + 1 / 2) / (1 - (Complex.joukowskyOuterInv z)⁻¹) -
            (β + 1 / 2) / (1 + (Complex.joukowskyOuterInv z)⁻¹)))) z := by
  set w := Complex.joukowskyOuterInv z; set w' := deriv Complex.joukowskyOuterInv z
  obtain ⟨hs1, hs2⟩ := one_sub_and_add_inv_mem_slitPlane hz
  have h1ne : 1 - w⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hs1
  have h2ne : 1 + w⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hs2
  have hinv : HasDerivAt (fun ζ ↦ (Complex.joukowskyOuterInv ζ)⁻¹) (-w' / w ^ 2) z := by
    simpa [div_eq_mul_inv] using
      ((Complex.differentiableAt_joukowskyOuterInv hz).hasDerivAt).fun_inv
        (Complex.joukowskyOuterInv_ne_zero z)
  have hsub : HasDerivAt (fun ζ ↦ 1 - (Complex.joukowskyOuterInv ζ)⁻¹) (w' / w ^ 2) z := by
    simpa [neg_div] using (hasDerivAt_const z (1 : ℂ)).fun_sub hinv
  have hadd : HasDerivAt (fun ζ ↦ 1 + (Complex.joukowskyOuterInv ζ)⁻¹) (-w' / w ^ 2) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_add hinv
  rw [show jacobiOuterFactor α β = fun ζ ↦
      (1 - (Complex.joukowskyOuterInv ζ)⁻¹) ^ (α + 1 / 2) *
        (1 + (Complex.joukowskyOuterInv ζ)⁻¹) ^ (β + 1 / 2) by
    ext ζ; exact jacobiOuterFactor_def α β ζ]
  refine ((hsub.cpow_const hs1 (c := α + 1 / 2)).fun_mul
    (hadd.cpow_const hs2 (c := β + 1 / 2))).congr_deriv ?_
  have hc1 : (1 - w⁻¹) ^ (α + 1 / 2 - 1) = (1 - w⁻¹) ^ (α + 1 / 2) / (1 - w⁻¹) := by
    rw [Complex.cpow_sub _ _ h1ne, Complex.cpow_one]
  have hc2 : (1 + w⁻¹) ^ (β + 1 / 2 - 1) = (1 + w⁻¹) ^ (β + 1 / 2) / (1 + w⁻¹) := by
    rw [Complex.cpow_sub _ _ h2ne, Complex.cpow_one]
  dsimp only
  change (α + 1 / 2) * (1 - w⁻¹) ^ (α + 1 / 2 - 1) * (w' / w ^ 2) * (1 + w⁻¹) ^ (β + 1 / 2) +
    (1 - w⁻¹) ^ (α + 1 / 2) * ((β + 1 / 2) * (1 + w⁻¹) ^ (β + 1 / 2 - 1) * (-w' / w ^ 2)) =
    (1 - w⁻¹) ^ (α + 1 / 2) * (1 + w⁻¹) ^ (β + 1 / 2) *
      (w' / w ^ 2 * ((α + 1 / 2) / (1 - w⁻¹) - (β + 1 / 2) / (1 + w⁻¹)))
  rw [hc1, hc2]; ring

/-- `Polynomial.jacobiOuterFactor α β` is complex differentiable at every point outside
$[-1, 1]$. -/
theorem differentiableAt_jacobiOuterFactor (α β : ℂ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    DifferentiableAt ℂ (jacobiOuterFactor α β) z :=
  (hasDerivAt_jacobiOuterFactor α β hz).differentiableAt

/-- `Polynomial.jacobiOuterFactor α β` is holomorphic on $\mathbb{C} \setminus [-1, 1]$. -/
theorem differentiableOn_jacobiOuterFactor (α β : ℂ) :
    DifferentiableOn ℂ (jacobiOuterFactor α β) (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
  fun _ hz ↦ (differentiableAt_jacobiOuterFactor α β hz).differentiableWithinAt

/-- Behavior at infinity: $F_{\alpha, \beta}(R) \to 1$ as $R \to +\infty$ along $\mathbb{R}$. -/
theorem tendsto_jacobiOuterFactor_atTop (α β : ℂ) :
    Tendsto (fun R : ℝ ↦ jacobiOuterFactor α β (R : ℂ)) atTop (𝓝 1) := by
  have h2R : Tendsto (fun R : ℝ ↦ (2 * (R : ℂ))⁻¹) atTop (𝓝 0) := by
    have hinvR : Tendsto (fun R : ℝ ↦ ((R : ℂ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, Complex.ofReal_inv] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [mul_inv, mul_comm] using (tendsto_const_nhds (x := (2 : ℂ)⁻¹)).mul hinvR
  have hphi_inv : Tendsto (fun R : ℝ ↦ (Complex.joukowskyOuterInv (R : ℂ))⁻¹) atTop (𝓝 0) := by
    have hq := (Complex.tendsto_joukowskyOuterInv_div_two_mul.inv₀ one_ne_zero).mul h2R
    rw [inv_one, one_mul] at hq; refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hR), Complex.joukowskyOuterInv_ne_zero _]
  have hp : ∀ c : ℂ, ∀ s : ℝ → ℂ, Tendsto s atTop (𝓝 1) →
      Tendsto (fun R : ℝ ↦ s R ^ c) atTop (𝓝 1) := fun c s hs ↦ by
    have hc := ((hasDerivAt_id (1 : ℂ)).cpow_const (c := c) (Or.inl (by norm_num))).continuousAt
    simpa [Function.comp_def, Complex.one_cpow] using hc.tendsto.comp hs
  simpa [jacobiOuterFactor_def] using
    (hp (α + 1 / 2) _ (by simpa using tendsto_const_nhds.sub hphi_inv)).mul
      (hp (β + 1 / 2) _ (by simpa using tendsto_const_nhds.add hphi_inv))

/-! ### Discrete variation of constants and holomorphic ODE limit -/

private noncomputable def jacobiScaled (α β : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (2 / Complex.joukowskyOuterInv z) ^ n * (monicJacobiPoly ℂ α β n).eval z

private noncomputable def jacobiDelta (α β : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  jacobiScaled α β n z - (Complex.joukowskyOuterInv z)⁻¹ ^ 2 * jacobiScaled α β (n - 1) z

private noncomputable def jacobiScaledLim (α β z : ℂ) : ℂ :=
  limUnder atTop (fun n ↦ jacobiScaled α β n z)

private lemma jacobi_rec_bounds (α β : ℂ) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ (∀ n ≥ N₀, ∀ m, n ≤ m → α + β + (m : ℂ) ≠ 0) ∧
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n ≥ N₀,
        ‖monicJacobiRecBeta α β n‖ ≤ C₁ / (n : ℝ) ^ 2 ∧
        ‖4 * monicJacobiRecGamma α β n - 1‖ ≤ C₁ / (n : ℝ) ^ 2 := by
  let N₀ : ℕ := Nat.ceil ‖α + β‖ + 3
  have hN₀ : ‖α + β‖ + 3 ≤ (N₀ : ℝ) := by have := Nat.le_ceil ‖α + β‖; push_cast [N₀]; linarith
  have hreg : ∀ n ≥ N₀, ∀ m, n ≤ m → α + β + (m : ℂ) ≠ 0 := fun n hn m hnm h0 ↦ by
    have hm : ‖α + β‖ + 3 ≤ (m : ℝ) := le_trans hN₀ (by exact_mod_cast hn.trans hnm)
    have ht := norm_add_le (α + β + (m : ℂ)) (-(α + β))
    rw [show α + β + (m : ℂ) + -(α + β) = (m : ℂ) by ring, h0, norm_zero, zero_add, norm_neg,
      Complex.norm_natCast] at ht; linarith
  let c₂ : ℂ := 4 - 8 * α ^ 2 - 8 * β ^ 2
  let c₁ : ℂ := (α + β) * (4 - 8 * α ^ 2 - 8 * β ^ 2)
  let c₀ : ℂ := -((α + β) ^ 4 - (α + β) ^ 2)
  refine ⟨N₀, by omega, hreg, max ‖β ^ 2 - α ^ 2‖ (‖c₂‖ + ‖c₁‖ + ‖c₀‖),
    le_trans (norm_nonneg _) (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_norm : ‖α + β‖ + 3 ≤ (n : ℝ) := le_trans hN₀ (by exact_mod_cast hn)
  set s : ℂ := α + β + 2 * (n : ℂ)
  have hshift : ∀ t : ℝ, -1 ≤ t → (n : ℝ) ≤ ‖s + (t : ℂ)‖ := fun t ht ↦ by
    have ht' := norm_add_le (s + (t : ℂ)) (-(α + β))
    rw [show s + (t : ℂ) + -(α + β) = ((2 * (n : ℝ) + t : ℝ) : ℂ) by push_cast [s]; ring,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at ht'; linarith
  have hs0 : (n : ℝ) ≤ ‖s‖ := by simpa using hshift 0 (by norm_num)
  have hs_m1 : (n : ℝ) ≤ ‖s - 1‖ := by simpa [sub_eq_add_neg] using hshift (-1) le_rfl
  have hs_p1 : (n : ℝ) ≤ ‖s + 1‖ := by simpa using hshift 1 (by norm_num)
  have hs_p2 : (n : ℝ) ≤ ‖s + 2‖ := by simpa using hshift 2 (by norm_num)
  constructor
  · rw [monicJacobiRecBeta_def, norm_div, norm_mul]
    exact le_trans (div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hn_pos 2)
        (by change (n : ℝ) ^ 2 ≤ ‖s‖ * ‖s + 2‖; nlinarith))
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hden_ne : (s - 1) * s ^ 2 * (s + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le hn_pos hs_m1))
        (pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le hn_pos hs0))))
        (norm_pos_iff.mp (lt_of_lt_of_le hn_pos hs_p1))
    rw [show 4 * monicJacobiRecGamma α β n - 1 =
        (c₂ * (n : ℂ) ^ 2 + c₁ * (n : ℂ) + c₀) / ((s - 1) * s ^ 2 * (s + 1)) by
      rw [monicJacobiRecGamma_def]; change 4 * (4 * (n : ℂ) * (α + n) * (β + n) * (α + β + n) /
        ((s - 1) * s ^ 2 * (s + 1))) - 1 = _
      rw [mul_div_assoc', div_sub_one hden_ne]; congr 1; dsimp only [c₂, c₁, c₀, s]; ring, norm_div]
    have hnum_le : ‖c₂ * (n : ℂ) ^ 2 + c₁ * (n : ℂ) + c₀‖ ≤
        (‖c₂‖ + ‖c₁‖ + ‖c₀‖) * (n : ℝ) ^ 2 := by
      have h1 := norm_add_le (c₂ * (n : ℂ) ^ 2 + c₁ * (n : ℂ)) c₀
      have h2 := norm_add_le (c₂ * (n : ℂ) ^ 2) (c₁ * (n : ℂ))
      simp only [norm_mul, norm_pow, Complex.norm_natCast] at h2
      have hnn1 : ‖c₁‖ * (n : ℝ) ≤ ‖c₁‖ * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
      have hnn0 : ‖c₀‖ ≤ ‖c₀‖ * (n : ℝ) ^ 2 := le_mul_of_one_le_right (norm_nonneg _) (by nlinarith)
      linarith
    have hden_ge : (n : ℝ) ^ 4 ≤ ‖(s - 1) * s ^ 2 * (s + 1)‖ := by
      simp only [norm_mul, norm_pow]; nlinarith [show (n : ℝ) ^ 2 ≤ ‖s‖ ^ 2 by nlinarith,
        show (n : ℝ) ^ 2 ≤ ‖s - 1‖ * ‖s + 1‖ by nlinarith]
    have hfrac : (‖c₂‖ + ‖c₁‖ + ‖c₀‖) * (n : ℝ) ^ 2 / (n : ℝ) ^ 4 =
        (‖c₂‖ + ‖c₁‖ + ‖c₀‖) / (n : ℝ) ^ 2 := by field_simp [ne_of_gt hn_pos]
    exact le_trans (div_le_div₀ (by positivity) hnum_le (pow_pos hn_pos 4) hden_ge)
      (by rw [hfrac]; exact div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

private lemma jacobiDelta_succ_sub (α β : ℂ) {n : ℕ} (hn : 1 ≤ n)
    (hreg : ∀ m, n ≤ m → m ≤ 2 * n + 2 → α + β + (m : ℂ) ≠ 0) (z : ℂ) :
    jacobiDelta α β (n + 1) z - jacobiDelta α β n z =
      -(2 * monicJacobiRecBeta α β n / Complex.joukowskyOuterInv z) * jacobiScaled α β n z -
        ((4 * monicJacobiRecGamma α β n - 1) / Complex.joukowskyOuterInv z ^ 2) *
          jacobiScaled α β (n - 1) z := by
  set w := Complex.joukowskyOuterInv z; have hw0 : w ≠ 0 := Complex.joukowskyOuterInv_ne_zero z
  have hrec := congrArg (eval z) (monicJacobiPoly_three_term (K := ℂ) α β n hreg)
  simp only [eval_sub, eval_mul, eval_X, eval_C] at hrec
  have hz_eq : 2 * z / w = 1 + w⁻¹ ^ 2 := by
    rw [show z = (w + w⁻¹) / 2 by rw [← Complex.joukowsky_def, Complex.joukowsky_joukowskyOuterInv]]
    field_simp [hw0]
  have hpow_prev : (2 / w) ^ (n + 1) = (4 / w ^ 2) * (2 / w) ^ (n - 1) := by
    conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega, pow_add]
    field_simp [hw0]; norm_num
  have hu_succ : jacobiScaled α β (n + 1) z =
      (1 + w⁻¹ ^ 2 - 2 * monicJacobiRecBeta α β n / w) * jacobiScaled α β n z -
        (4 * monicJacobiRecGamma α β n / w ^ 2) * jacobiScaled α β (n - 1) z := by
    unfold jacobiScaled; rw [hrec, mul_sub,
      show (2 / w) ^ (n + 1) * ((z - monicJacobiRecBeta α β n) *
          (monicJacobiPoly ℂ α β n).eval z) = (2 * z / w - 2 * monicJacobiRecBeta α β n / w) *
          ((2 / w) ^ n * (monicJacobiPoly ℂ α β n).eval z) by rw [pow_succ]; field_simp [hw0],
      show (2 / w) ^ (n + 1) * (monicJacobiRecGamma α β n *
          (monicJacobiPoly ℂ α β (n - 1)).eval z) = (4 * monicJacobiRecGamma α β n / w ^ 2) *
          ((2 / w) ^ (n - 1) * (monicJacobiPoly ℂ α β (n - 1)).eval z) by
        rw [hpow_prev]; ring, hz_eq]
  unfold jacobiDelta; rw [Nat.add_sub_cancel, hu_succ]
  rw [show w⁻¹ ^ 2 = 1 / w ^ 2 by rw [inv_pow, one_div]]; ring

private lemma exists_norm_jacobiScaled_le (α β : ℂ) (m : ℕ)
    (hdeg : (monicJacobiPoly ℂ α β m).natDegree ≤ m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖jacobiScaled α β m z‖ ≤ M := by
  let P := monicJacobiPoly ℂ α β m
  refine ⟨∑ k ∈ Finset.range (m + 1), ‖P.coeff k‖ * (2 : ℝ) ^ m,
    Finset.sum_nonneg fun _ _ ↦ by positivity, fun z ↦ ?_⟩
  set w := Complex.joukowskyOuterInv z; have hw0 : w ≠ 0 := Complex.joukowskyOuterInv_ne_zero z
  have hw1 : 1 ≤ ‖w‖ := Complex.one_le_norm_joukowskyOuterInv z
  have h2z : ‖2 * z / w‖ ≤ 2 := by
    rw [show z = (w + w⁻¹) / 2 by rw [← Complex.joukowsky_def, Complex.joukowsky_joukowskyOuterInv],
      show 2 * ((w + w⁻¹) / 2) / w = 1 + w⁻¹ ^ 2 by field_simp [hw0]]
    have hinv : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw1
    have ht := norm_add_le (1 : ℂ) (w⁻¹ ^ 2); rw [norm_one, norm_pow] at ht
    nlinarith [norm_nonneg w⁻¹]
  have h2w : ‖2 / w‖ ≤ 2 := by
    rw [norm_div, Complex.norm_ofNat]; exact div_le_self (by norm_num) hw1
  rw [show jacobiScaled α β m z =
      ∑ k ∈ Finset.range (m + 1), P.coeff k * (2 * z / w) ^ k * (2 / w) ^ (m - k) by
    unfold jacobiScaled; change (2 / w) ^ m * P.eval z = _
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show (2 / w) ^ m = (2 / w) ^ k * (2 / w) ^ (m - k) by rw [← pow_add, Nat.add_sub_of_le hkm],
      show (2 * z / w) ^ k = (2 / w) ^ k * z ^ k by rw [← mul_pow]; ring]; ring]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk ↦ ?_)
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [norm_mul, norm_pow]
  calc ‖P.coeff k‖ * ‖2 * z / w‖ ^ k * ‖2 / w‖ ^ (m - k)
        ≤ ‖P.coeff k‖ * (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) := by gcongr
    _ = ‖P.coeff k‖ * (2 : ℝ) ^ m := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hkm]

private lemma eventually_div_nat_lt (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C / (n : ℝ) < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (max M 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM_le : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left M 1).trans hn
  exact (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hε).mp (lt_of_lt_of_le hM hM_le)])

private lemma sum_inv_sq_Ico_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]; have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast ha.trans hm
    have hstep : (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
      rw [div_sub_div _ _ (by linarith) (by linarith), show (1 : ℝ) * m - (m - 1) * 1 = 1 by ring]
      exact div_le_div_of_nonneg_left zero_le_one
        (mul_pos (by linarith) (by linarith)) (by nlinarith)
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring]; linarith

private lemma exists_uniform_rate_jacobiScaled (α β : ℂ) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ C > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ z : ℂ, ρ ≤ ‖Complex.joukowskyOuterInv z‖ →
      ‖jacobiScaled α β n z - jacobiScaledLim α β z‖ ≤ C / (n : ℝ) := by
  obtain ⟨N₀, hN₀3, hreg, C₁, _, hrecB⟩ := jacobi_rec_bounds α β
  have hdeg_ge : ∀ m, N₀ - 1 ≤ m → (monicJacobiPoly ℂ α β m).natDegree ≤ m := fun m _ ↦ by
    rw [natDegree_monicJacobiPoly α β m]
    intro k hk; convert hreg N₀ le_rfl (k + m + 1) (by omega) using 1; push_cast; ring
  obtain ⟨M_curr, hM_curr0, hM_curr⟩ := exists_norm_jacobiScaled_le α β N₀ (hdeg_ge N₀ (by omega))
  obtain ⟨M_prev, _, hM_prev⟩ := exists_norm_jacobiScaled_le α β (N₀ - 1) (hdeg_ge _ le_rfl)
  set r : ℝ := ρ⁻¹ ^ 2; have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by have := inv_lt_one_of_one_lt₀ hρ; nlinarith [inv_pos.mpr hρ0]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  let B : ℝ := 3 * C₁; let A : ℝ := B / (1 - r)
  let M0 : ℝ := max (max M_curr M_prev) ((1 - r)⁻¹ * (M_curr + r * M_prev))
  have hM0_nn : 0 ≤ M0 := le_trans (le_trans hM_curr0 (le_max_left _ _)) (le_max_left _ _)
  let U₀ : ℝ := max 1 (M0 * Real.exp A)
  have hU₀_nn : 0 ≤ U₀ := le_trans zero_le_one (le_max_left _ _)
  have hdiff_of_le : ∀ z : ℂ, ∀ k ≥ N₀, ∀ M : ℝ,
      ‖jacobiScaled α β k z‖ ≤ M → ‖jacobiScaled α β (k - 1) z‖ ≤ M →
      ‖jacobiDelta α β (k + 1) z - jacobiDelta α β k z‖ ≤ B / (k : ℝ) ^ 2 * M := by
    intro z k hk M hu_k hu_km1; have hβγ := hrecB k hk; set w := Complex.joukowskyOuterInv z
    have hw1 : 1 ≤ ‖w‖ := Complex.one_le_norm_joukowskyOuterInv z
    rw [jacobiDelta_succ_sub α β (by omega) (fun m hm _ ↦ hreg k hk m hm) z]
    have h1 : ‖-(2 * monicJacobiRecBeta α β k / w) * jacobiScaled α β k z‖ ≤
        2 * C₁ / (k : ℝ) ^ 2 * M := by
      rw [norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul ((div_le_self (by positivity) hw1).trans (by
        rw [show 2 * C₁ / (k : ℝ) ^ 2 = 2 * (C₁ / (k : ℝ) ^ 2) by ring]; gcongr; exact hβγ.1))
        hu_k (norm_nonneg _) (by positivity)
    have h2 : ‖((4 * monicJacobiRecGamma α β k - 1) / w ^ 2) *
        jacobiScaled α β (k - 1) z‖ ≤ C₁ / (k : ℝ) ^ 2 * M := by
      rw [norm_mul, norm_div, norm_pow]
      exact mul_le_mul (le_trans (div_le_self (norm_nonneg _) (by nlinarith)) hβγ.2)
        hu_km1 (norm_nonneg _) (by positivity)
    have hsum_eq : 2 * C₁ / (k : ℝ) ^ 2 * M + C₁ / (k : ℝ) ^ 2 * M = B / (k : ℝ) ^ 2 * M := by
      dsimp only [B]; ring
    linarith [norm_sub_le (-(2 * monicJacobiRecBeta α β k / w) * jacobiScaled α β k z)
      (((4 * monicJacobiRecGamma α β k - 1) / w ^ 2) * jacobiScaled α β (k - 1) z)]
  have hbound : ∀ z : ℂ, ρ ≤ ‖Complex.joukowskyOuterInv z‖ → ∀ n ≥ N₀,
      max (max ‖jacobiScaled α β n z‖ ‖jacobiScaled α β (n - 1) z‖)
        ((1 - r)⁻¹ * ‖jacobiDelta α β n z‖) ≤ U₀ := by
    intro z hz n hn; set w := Complex.joukowskyOuterInv z
    have hw_inv2 : ‖w⁻¹ ^ 2‖ ≤ r := by
      rw [norm_pow, norm_inv]; have := inv_anti₀ hρ0 hz; nlinarith [inv_nonneg.mpr (norm_nonneg w)]
    let Lyap : ℕ → ℝ := fun k ↦ max (max ‖jacobiScaled α β k z‖ ‖jacobiScaled α β (k - 1) z‖)
      ((1 - r)⁻¹ * ‖jacobiDelta α β k z‖)
    have hLyap0 : Lyap N₀ ≤ M0 := by
      have h3 : ‖jacobiDelta α β N₀ z‖ ≤ M_curr + r * M_prev := by
        unfold jacobiDelta
        have ht := norm_sub_le (jacobiScaled α β N₀ z) (w⁻¹ ^ 2 * jacobiScaled α β (N₀ - 1) z)
        rw [norm_mul] at ht
        linarith [hM_curr z, mul_le_mul hw_inv2 (hM_prev z) (norm_nonneg _) hr0.le]
      exact max_le (max_le (le_trans (le_trans (hM_curr z) (le_max_left _ _)) (le_max_left _ _))
        (le_trans (le_trans (hM_prev z) (le_max_right _ _)) (le_max_left _ _)))
        (le_trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr h1mr.le)) (le_max_right _ _))
    have hstep : ∀ k ≥ N₀, Lyap (k + 1) ≤ (1 + A / (k : ℝ) ^ 2) * Lyap k := fun k hk ↦ by
      have hu_k : ‖jacobiScaled α β k z‖ ≤ Lyap k := le_trans (le_max_left _ _) (le_max_left _ _)
      have hdiff_le := hdiff_of_le z k hk (Lyap k) hu_k
        (le_trans (le_max_right _ _) (le_max_left _ _))
      have hd_succ : (1 - r)⁻¹ * ‖jacobiDelta α β (k + 1) z‖ ≤ (1 + A / (k : ℝ) ^ 2) * Lyap k := by
        have ht : ‖jacobiDelta α β (k + 1) z‖ ≤ ‖jacobiDelta α β k z‖ +
            ‖jacobiDelta α β (k + 1) z - jacobiDelta α β k z‖ := by
          simpa using norm_le_insert' (jacobiDelta α β (k + 1) z) (jacobiDelta α β k z)
        have hm := mul_le_mul_of_nonneg_left (by linarith : ‖jacobiDelta α β (k + 1) z‖ ≤
            ‖jacobiDelta α β k z‖ + B / (k : ℝ) ^ 2 * Lyap k) (inv_nonneg.mpr h1mr.le)
        rw [mul_add, show (1 - r)⁻¹ * (B / (k : ℝ) ^ 2 * Lyap k) = A / (k : ℝ) ^ 2 * Lyap k by
          dsimp only [A]; ring] at hm
        linarith [show (1 - r)⁻¹ * ‖jacobiDelta α β k z‖ ≤ Lyap k from le_max_right _ _]
      have hL_le := le_mul_of_one_le_left (le_trans (norm_nonneg _) hu_k)
        (le_add_of_nonneg_right (by positivity : 0 ≤ A / (k : ℝ) ^ 2))
      have hu_succ : ‖jacobiScaled α β (k + 1) z‖ ≤ (1 + A / (k : ℝ) ^ 2) * Lyap k := by
        have ht : ‖jacobiScaled α β (k + 1) z‖ ≤
            ‖jacobiDelta α β (k + 1) z‖ + r * ‖jacobiScaled α β k z‖ := by
          rw [show jacobiScaled α β (k + 1) z =
              jacobiDelta α β (k + 1) z + w⁻¹ ^ 2 * jacobiScaled α β k z by
            unfold jacobiDelta; rw [Nat.add_sub_cancel]; ring]
          have h1 := norm_add_le (jacobiDelta α β (k + 1) z) (w⁻¹ ^ 2 * jacobiScaled α β k z)
          rw [norm_mul] at h1
          linarith [mul_le_mul_of_nonneg_right hw_inv2 (norm_nonneg (jacobiScaled α β k z))]
        have hd_raw := mul_le_mul_of_nonneg_left hd_succ h1mr.le
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1mr), one_mul] at hd_raw; nlinarith
      exact max_le (max_le hu_succ (by simpa [Lyap] using le_trans hu_k hL_le)) hd_succ
    have hprod : Lyap n ≤
        Lyap N₀ * Real.exp (A * ∑ k ∈ Finset.Ico N₀ n, (1 : ℝ) / (k : ℝ) ^ 2) := by
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, mul_add, Real.exp_add, ← mul_assoc]
        have hexp : 1 + A / (m : ℝ) ^ 2 ≤ Real.exp (A * ((1 : ℝ) / (m : ℝ) ^ 2)) := by
          rw [mul_one_div]; linarith [Real.add_one_le_exp (A / (m : ℝ) ^ 2)]
        have hnn : 0 ≤ Lyap m :=
          le_trans (le_trans (norm_nonneg _) (le_max_left _ _)) (le_max_left _ _)
        calc Lyap (m + 1) ≤ (1 + A / (m : ℝ) ^ 2) * Lyap m := hstep m hm
          _ ≤ Real.exp (A * ((1 : ℝ) / (m : ℝ) ^ 2)) *
              (Lyap N₀ * Real.exp (A * ∑ k ∈ Finset.Ico N₀ m, (1 : ℝ) / (k : ℝ) ^ 2)) :=
            mul_le_mul hexp ih hnn (Real.exp_pos _).le
          _ = _ := by ring
    have hsum_le : ∑ k ∈ Finset.Ico N₀ n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
      have h1 := sum_inv_sq_Ico_le (show 2 ≤ N₀ by omega) hn
      have hN₀' : (3 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀3
      have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀3.trans hn
      have hbn : (0 : ℝ) ≤ 1 / ((n : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
      have hinv1 : 1 / ((N₀ : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
    have hA_nn : 0 ≤ A := by positivity
    exact le_trans hprod (le_trans (mul_le_mul hLyap0 (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le hM0_nn) (le_max_right _ _))
  let C_del : ℝ := 2 * B * U₀; let N₁ : ℕ := max N₀ (Nat.ceil (2 * r / (1 - r)) + 1)
  have hN₁_ge : N₀ ≤ N₁ := le_max_left _ _
  let C : ℝ := max 1 (max ((N₁ : ℝ) * (U₀ + 2 * U₀ / (1 - r))) (2 * C_del / (1 - r)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), N₁, fun n hn z hz ↦ ?_⟩
  set w := Complex.joukowskyOuterInv z
  have hw_inv2 : ‖w⁻¹ ^ 2‖ ≤ r := by
    rw [norm_pow, norm_inv]; have := inv_anti₀ hρ0 hz; nlinarith [inv_nonneg.mpr (norm_nonneg w)]
  have hdelta_cauchy : ∀ p q, N₀ ≤ p → p ≤ q →
      ‖jacobiDelta α β q z - jacobiDelta α β p z‖ ≤ C_del / (p : ℝ) := fun p q hp hpq ↦ by
    rw [show jacobiDelta α β q z - jacobiDelta α β p z =
        ∑ k ∈ Finset.Ico p q, (jacobiDelta α β (k + 1) z - jacobiDelta α β k z) by
      induction q, hpq using Nat.le_induction with
      | base => simp | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ← ih]; ring]
    have hsum := sum_inv_sq_Ico_le (show 2 ≤ p by omega) hpq
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
    have hinv_le : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hq_nn : (0 : ℝ) ≤ 1 / ((q : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    calc ‖∑ k ∈ Finset.Ico p q, (jacobiDelta α β (k + 1) z - jacobiDelta α β k z)‖
          ≤ ∑ k ∈ Finset.Ico p q, ‖jacobiDelta α β (k + 1) z - jacobiDelta α β k z‖ :=
        norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico p q, B / (k : ℝ) ^ 2 * U₀ := Finset.sum_le_sum fun k hk ↦ by
        have hkN : N₀ ≤ k := hp.trans (Finset.mem_Ico.mp hk).1
        exact hdiff_of_le z k hkN U₀
          (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hbound z hz k hkN))
          (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hbound z hz k hkN))
      _ = B * U₀ * ∑ k ∈ Finset.Ico p q, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ B * U₀ * (2 / (p : ℝ)) := by gcongr; linarith
      _ = C_del / (p : ℝ) := by dsimp only [C_del]; ring
  have hcauchy : CauchySeq (fun k ↦ jacobiDelta α β k z) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (eventually_div_nat_lt C_del hε)
    refine ⟨max N₀ K, fun p hp q hq ↦ ?_⟩; rcases le_total p q with hpq | hqp
    · rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt
        (hdelta_cauchy p q ((le_max_left _ _).trans hp) hpq) (hK p ((le_max_right _ _).trans hp))
    · rw [dist_eq_norm]; exact lt_of_le_of_lt
        (hdelta_cauchy q p ((le_max_left _ _).trans hq) hqp) (hK q ((le_max_right _ _).trans hq))
  obtain ⟨Δ_inf, hΔ_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hΔ_rate : ∀ p ≥ N₀, ‖jacobiDelta α β p z - Δ_inf‖ ≤ C_del / (p : ℝ) := fun p hp ↦ by
    have hle := le_of_tendsto (hΔ_tend.sub tendsto_const_nhds).norm (by
      filter_upwards [eventually_ge_atTop p] with q hq; exact hdelta_cauchy p q hp hq)
    rwa [norm_sub_rev]
  have h1mw_ge : 1 - r ≤ ‖1 - w⁻¹ ^ 2‖ := by
    have := norm_sub_norm_le (1 : ℂ) (w⁻¹ ^ 2); rw [norm_one] at this; linarith
  let u_inf : ℂ := Δ_inf / (1 - w⁻¹ ^ 2)
  have hu_inf_norm : ‖u_inf‖ ≤ 2 * U₀ / (1 - r) := by
    have hΔ_norm : ‖Δ_inf‖ ≤ 2 * U₀ := by
      refine le_of_tendsto hΔ_tend.norm ?_; filter_upwards [eventually_ge_atTop N₀] with k hk
      have h1 := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (hbound z hz k hk)) h1mr.le
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h1mr), one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hU₀_nn)
    rw [norm_div]; exact div_le_div₀ (by positivity) hΔ_norm h1mr h1mw_ge
  have hv_rate : ∀ m ≥ N₁, ‖jacobiScaled α β m z - u_inf‖ ≤ C / (m : ℝ) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base =>
      have huN₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hbound z hz N₁ hN₁_ge)
      have hb := le_trans (norm_sub_le (jacobiScaled α β N₁ z) u_inf) (add_le_add huN₁ hu_inf_norm)
      have hC_ge : (N₁ : ℝ) * (U₀ + 2 * U₀ / (1 - r)) ≤ C :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < N₁ by omega))]; nlinarith
    | succ k hk ih =>
      have hstep_eq : jacobiScaled α β (k + 1) z - u_inf =
          w⁻¹ ^ 2 * (jacobiScaled α β k z - u_inf) + (jacobiDelta α β (k + 1) z - Δ_inf) := by
        have hm := mul_div_cancel₀ Δ_inf (norm_pos_iff.mp (lt_of_lt_of_le h1mr h1mw_ge))
        unfold jacobiDelta; rw [Nat.add_sub_cancel]; linear_combination -hm
      have ht : ‖jacobiScaled α β (k + 1) z - u_inf‖ ≤
          r * (C / (k : ℝ)) + C_del / ((k + 1 : ℕ) : ℝ) := by
        rw [hstep_eq]; exact le_trans (norm_add_le _ _) (add_le_add
          (by rw [norm_mul]; exact mul_le_mul hw_inv2 ih (norm_nonneg _) hr0.le)
          (hΔ_rate (k + 1) ((hN₁_ge.trans hk).trans (Nat.le_succ k))))
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk_gt : 2 * r / (1 - r) < (k : ℝ) := by
        have h1 := Nat.le_ceil (2 * r / (1 - r))
        have h2 : (Nat.ceil (2 * r / (1 - r)) : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans hk
        linarith
      have hrk : r / (k : ℝ) ≤ (1 - r) / 2 := by
        rw [div_le_div_iff₀ hk_pos two_pos]; linarith [(div_lt_iff₀ h1mr).mp hk_gt]
      have hC_del_le : C_del ≤ (1 - r) / 2 * C := by
        have hC2 : 2 * C_del / (1 - r) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
        linarith [(div_le_iff₀ h1mr).mp hC2]
      have hC_nn : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
      have hfactor : r * ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (1 + r) / 2 := by
        rw [show r * ((k + 1 : ℕ) : ℝ) / (k : ℝ) = r + r / (k : ℝ) by
          push_cast; field_simp [ne_of_gt hk_pos]]; linarith
      calc ‖jacobiScaled α β (k + 1) z - u_inf‖
            ≤ r * (C / (k : ℝ)) + C_del / ((k + 1 : ℕ) : ℝ) := ht
        _ = (r * ((k + 1 : ℕ) : ℝ) / (k : ℝ) * C + C_del) / ((k + 1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
        _ ≤ ((1 + r) / 2 * C + (1 - r) / 2 * C) / ((k + 1 : ℕ) : ℝ) := by gcongr
        _ = C / ((k + 1 : ℕ) : ℝ) := by ring
  have hu_tend : Tendsto (fun m ↦ jacobiScaled α β m z) atTop (𝓝 u_inf) := by
    have hinvN : Tendsto (fun m : ℕ ↦ C * ((m : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (tendsto_const_nhds (x := C)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [tendsto_iff_norm_sub_tendsto_zero]; refine squeeze_zero_norm' ?_ hinvN
    filter_upwards [eventually_ge_atTop N₁] with m hm; simpa [div_eq_mul_inv] using hv_rate m hm
  unfold jacobiScaledLim; rw [hu_tend.limUnder_eq]; exact hv_rate n hn

private lemma tendstoLocallyUniformlyOn_jacobiScaled (α β : ℂ) :
    TendstoLocallyUniformlyOn (jacobiScaled α β) (jacobiScaledLim α β) atTop
      (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Complex.isOpen_compl_ofReal_Icc]
  intro K hKU hK; rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [tendstoUniformlyOn_empty]
  · obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne
      Complex.continuous_joukowskyOuterRadius.continuousOn
    set ρ : ℝ := Complex.joukowskyOuterRadius z₀
    have hρ : 1 < ρ := by
      dsimp only [ρ]; rw [← Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius]
      exact (Complex.one_lt_norm_joukowskyOuterInv_iff z₀).mpr (hKU hz₀K)
    obtain ⟨C, _, N₁, hrate⟩ := exists_uniform_rate_jacobiScaled α β hρ
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [eventually_ge_atTop N₁, eventually_div_nat_lt C hε] with n hn hlt z hz
    have hz_ge : ρ ≤ ‖Complex.joukowskyOuterInv z‖ := by
      rw [Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius]; exact hz₀min hz
    rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt (hrate n hn z hz_ge) hlt

private lemma differentiableOn_jacobiScaled (α β : ℂ) (n : ℕ) :
    DifferentiableOn ℂ (jacobiScaled α β n) (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ :=
  fun z hz ↦ ((((differentiableAt_const (2 : ℂ)).div
    (Complex.differentiableAt_joukowskyOuterInv hz)
      (Complex.joukowskyOuterInv_ne_zero z)).pow n).mul
    (monicJacobiPoly ℂ α β n).differentiableAt).differentiableWithinAt

private lemma isPreconnected_compl_ofReal_Icc :
    IsPreconnected (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := by
  have hconv : ∀ (f : ℂ →ₗ[ℝ] ℝ) (c : ℝ), IsPreconnected {z : ℂ | c < f z} := fun f c ↦
    Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
      have hpos : 0 < a * (f x - c) + b * (f y - c) := by
        rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
      linarith [show a * f x + b * f y - c = a * (f x - c) + b * (f y - c) by
        linear_combination c * hab]
  let H₁ : Set ℂ := {z : ℂ | (0 : ℝ) < Complex.imLm z}
  let H₂ : Set ℂ := {z : ℂ | (1 : ℝ) < Complex.reLm z}
  let H₃ : Set ℂ := {z : ℂ | (0 : ℝ) < (-Complex.imLm) z}
  let H₄ : Set ℂ := {z : ℂ | (1 : ℝ) < (-Complex.reLm) z}
  have h1234 : IsPreconnected (((H₁ ∪ H₂) ∪ H₃) ∪ H₄) :=
    (((hconv _ 0).union (2 + Complex.I) (by simp) (by simp) (hconv _ 1)).union
      (2 - Complex.I) (Or.inr (by simp)) (by simp) (hconv _ 0)).union
      (-2 + Complex.I) (Or.inl (Or.inl (by simp [H₁]))) (by simp [H₄]) (hconv _ 1)
  rw [show (((H₁ ∪ H₂) ∪ H₃) ∪ H₄) = (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ by
    ext z; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image,
      Set.mem_Icc, H₁, H₂, H₃, H₄, LinearMap.neg_apply, Complex.imLm_coe, Complex.reLm_coe]
    constructor
    · rintro (((h | h) | h) | h) ⟨x, hx, rfl⟩
      · simp at h
      · simp at h; linarith [hx.2]
      · simp at h
      · simp at h; linarith [hx.1]
    · intro hnot; by_cases him : z.im = 0
      · by_cases hgt : 1 < z.re
        · exact Or.inl (Or.inl (Or.inr hgt))
        · by_cases hlt : 1 < -z.re
          · exact Or.inr hlt
          · exact (hnot ⟨z.re, ⟨by linarith, by linarith⟩, Complex.ext rfl him.symm⟩).elim
      · rcases lt_or_gt_of_ne him with hneg | hpos
        · exact Or.inl (Or.inr (by linarith))
        · exact Or.inl (Or.inl (Or.inl hpos))] at h1234
  exact h1234

private lemma second_deriv_joukowskyOuterInv_rel {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    (1 - z ^ 2) * (deriv (deriv Complex.joukowskyOuterInv) z / Complex.joukowskyOuterInv z) =
      z * (deriv Complex.joukowskyOuterInv z / Complex.joukowskyOuterInv z) - 1 := by
  set U := (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ
  have hU : IsOpen U := Complex.isOpen_compl_ofReal_Icc
  have hphi_at := (Complex.differentiableAt_joukowskyOuterInv hz).hasDerivAt
  have hphi'_at := ((Complex.differentiableOn_joukowskyOuterInv.deriv hU).differentiableAt
    (hU.mem_nhds hz)).hasDerivAt
  set w := Complex.joukowskyOuterInv z; set w' := deriv Complex.joukowskyOuterInv z
  set w'' := deriv (deriv Complex.joukowskyOuterInv) z
  have hw0 : w ≠ 0 := Complex.joukowskyOuterInv_ne_zero z
  have hpoly : HasDerivAt (fun ζ : ℂ ↦ ζ ^ 2 - 1) (2 * z ^ (2 - 1)) z := by
    simpa using ((hasDerivAt_id z).pow 2).fun_sub (hasDerivAt_const z (1 : ℂ))
  have hev : (fun _ ↦ (1 : ℂ)) =ᶠ[𝓝 z] fun ζ : ℂ ↦ (ζ ^ 2 - 1) *
      (deriv Complex.joukowskyOuterInv ζ / Complex.joukowskyOuterInv ζ) ^ 2 :=
    eventually_of_mem (hU.mem_nhds hz) fun ζ hζ ↦ (Complex.deriv_joukowskyOuterInv_div_sq hζ).symm
  have hzero : 2 * z ^ (2 - 1) * (w' / w) ^ 2 +
      (z ^ 2 - 1) * (2 * (w' / w) ^ (2 - 1) * ((w'' * w - w' * w') / w ^ 2)) = 0 :=
    ((hpoly.fun_mul ((hphi'_at.fun_div hphi_at hw0).pow 2)).congr_of_eventuallyEq hev).unique
      (hasDerivAt_const z (1 : ℂ))
  have hrel1 : (z ^ 2 - 1) * (w' / w) ^ 2 = 1 := Complex.deriv_joukowskyOuterInv_div_sq hz
  have hratio_ne : w' / w ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero, mul_zero] at hrel1; exact zero_ne_one hrel1
  have hfac : 2 * (w' / w) * (z * (w' / w) + (z ^ 2 - 1) * (w'' / w - (w' / w) ^ 2)) = 0 := by
    rw [show (w'' * w - w' * w') / w ^ 2 = w'' / w - (w' / w) ^ 2 by field_simp [hw0]] at hzero
    linear_combination hzero
  linear_combination -((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero hratio_ne)) -
    hrel1

private lemma jacobiScaledLim_ode (α β : ℂ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    2 * (1 - z ^ 2) * (deriv Complex.joukowskyOuterInv z / Complex.joukowskyOuterInv z) *
        deriv (jacobiScaledLim α β) z +
      (((β - α) - (α + β + 1) * z) *
        (deriv Complex.joukowskyOuterInv z / Complex.joukowskyOuterInv z) + (α + β + 1)) *
        jacobiScaledLim α β z = 0 := by
  set U := (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ
  have hU : IsOpen U := Complex.isOpen_compl_ofReal_Icc
  have hloc := tendstoLocallyUniformlyOn_jacobiScaled α β
  have hdiff_n := differentiableOn_jacobiScaled α β
  have hloc' := hloc.deriv (Eventually.of_forall hdiff_n) hU
  have hdiff_n' : ∀ n, DifferentiableOn ℂ (deriv (jacobiScaled α β n)) U :=
    fun n ↦ (hdiff_n n).deriv hU
  have hloc'' := hloc'.deriv (Eventually.of_forall hdiff_n') hU; have ht0 := hloc.tendsto_at hz
  have ht1 : Tendsto (fun n ↦ deriv (jacobiScaled α β n) z) atTop
      (𝓝 (deriv (jacobiScaledLim α β) z)) := by simpa [Function.comp_def] using hloc'.tendsto_at hz
  have ht2 : Tendsto (fun n ↦ deriv (deriv (jacobiScaled α β n)) z) atTop
      (𝓝 (deriv (deriv (jacobiScaledLim α β)) z)) := by
    simpa [Function.comp_def] using hloc''.tendsto_at hz
  set w := Complex.joukowskyOuterInv z; set w' := deriv Complex.joukowskyOuterInv z
  set w'' := deriv (deriv Complex.joukowskyOuterInv) z
  have hw0 : w ≠ 0 := Complex.joukowskyOuterInv_ne_zero z
  have hA2 : (1 - z ^ 2) * (w' / w) ^ 2 = -1 := by
    linear_combination -Complex.deriv_joukowskyOuterInv_div_sq hz
  have hB := second_deriv_joukowskyOuterInv_rel hz
  have hode_n : ∀ n : ℕ, 1 ≤ n →
      ((1 - z ^ 2) * deriv (deriv (jacobiScaled α β n)) z +
        ((β - α) - (α + β + 2) * z) * deriv (jacobiScaled α β n) z) / (n : ℂ) +
      2 * (1 - z ^ 2) * (w' / w) * deriv (jacobiScaled α β n) z +
      (((β - α) - (α + β + 1) * z) * (w' / w) + (α + β + 1)) * jacobiScaled α β n z = 0 := by
    intro n hn; let P := monicJacobiPoly ℂ α β n
    have hP_eq : ∀ ζ ∈ U, P.eval ζ = (Complex.joukowskyOuterInv ζ / 2) ^ n *
        jacobiScaled α β n ζ := fun ζ _ ↦ by
      unfold jacobiScaled; rw [← mul_assoc, ← mul_pow, show Complex.joukowskyOuterInv ζ / 2 *
          (2 / Complex.joukowskyOuterInv ζ) = 1 by
        field_simp [Complex.joukowskyOuterInv_ne_zero ζ], one_pow, one_mul]
    have hP'_eq : ∀ ζ ∈ U, deriv (fun ξ ↦ P.eval ξ) ζ =
        (Complex.joukowskyOuterInv ζ / 2) ^ n * (deriv (jacobiScaled α β n) ζ +
          (n : ℂ) * (deriv Complex.joukowskyOuterInv ζ / Complex.joukowskyOuterInv ζ) *
            jacobiScaled α β n ζ) := fun ζ hζ ↦ by
      have hpow : HasDerivAt (fun ξ ↦ (Complex.joukowskyOuterInv ξ / 2) ^ n)
          ((n : ℂ) * (Complex.joukowskyOuterInv ζ / 2) ^ (n - 1) *
            (deriv Complex.joukowskyOuterInv ζ / 2)) ζ :=
        (((Complex.differentiableAt_joukowskyOuterInv hζ).hasDerivAt).div_const 2).pow n
      have hu_at := ((hdiff_n n).differentiableAt (hU.mem_nhds hζ)).hasDerivAt
      rw [((hpow.fun_mul hu_at).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hζ) hP_eq)).deriv]
      change (n : ℂ) * (Complex.joukowskyOuterInv ζ / 2) ^ (n - 1) *
          (deriv Complex.joukowskyOuterInv ζ / 2) * jacobiScaled α β n ζ +
        (Complex.joukowskyOuterInv ζ / 2) ^ n * deriv (jacobiScaled α β n) ζ = _
      rw [show (Complex.joukowskyOuterInv ζ / 2) ^ n =
          (Complex.joukowskyOuterInv ζ / 2) ^ (n - 1) * (Complex.joukowskyOuterInv ζ / 2) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]]
      field_simp [Complex.joukowskyOuterInv_ne_zero ζ]; ring
    have hP''_eq : deriv (deriv (fun ξ ↦ P.eval ξ)) z = (w / 2) ^ n *
        (deriv (deriv (jacobiScaled α β n)) z +
          2 * (n : ℂ) * (w' / w) * deriv (jacobiScaled α β n) z +
          ((n : ℂ) * ((n : ℂ) - 1) * (w' / w) ^ 2 + (n : ℂ) * (w'' / w)) *
            jacobiScaled α β n z) := by
      have hphi_at := (Complex.differentiableAt_joukowskyOuterInv hz).hasDerivAt
      have hphi'_at := ((Complex.differentiableOn_joukowskyOuterInv.deriv hU).differentiableAt
        (hU.mem_nhds hz)).hasDerivAt
      have hpow : HasDerivAt (fun ξ ↦ (Complex.joukowskyOuterInv ξ / 2) ^ n)
          ((n : ℂ) * (w / 2) ^ (n - 1) * (w' / 2)) z := (hphi_at.div_const 2).pow n
      have hu_at := ((hdiff_n n).differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have hu'_at := ((hdiff_n' n).differentiableAt (hU.mem_nhds hz)).hasDerivAt
      have hd_eq := ((hpow.fun_mul (hu'_at.fun_add (((hphi'_at.fun_div hphi_at hw0).const_mul
        (n : ℂ)).fun_mul hu_at))).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hz) hP'_eq)).deriv
      change deriv (deriv (fun ξ ↦ P.eval ξ)) z = (n : ℂ) * (w / 2) ^ (n - 1) * (w' / 2) *
          (deriv (jacobiScaled α β n) z + (n : ℂ) * (w' / w) * jacobiScaled α β n z) +
        (w / 2) ^ n * (deriv (deriv (jacobiScaled α β n)) z +
          ((n : ℂ) * ((w'' * w - w' * w') / w ^ 2) * jacobiScaled α β n z +
            (n : ℂ) * (w' / w) * deriv (jacobiScaled α β n) z)) at hd_eq
      rw [hd_eq, show (w / 2) ^ n = (w / 2) ^ (n - 1) * (w / 2) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]]; field_simp [hw0]; ring
    have hP_ode := congrArg (eval z) (monicJacobiPoly_ode (K := ℂ) α β n)
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_neg] at hP_ode
    have hd1 : P.derivative.eval z = deriv (fun ξ ↦ P.eval ξ) z := (P.hasDerivAt z).deriv.symm
    have hd2 : P.derivative.derivative.eval z = deriv (deriv (fun ξ ↦ P.eval ξ)) z := by
      rw [show deriv (fun ξ ↦ P.eval ξ) = fun ξ ↦ P.derivative.eval ξ by
        ext ξ; exact (P.hasDerivAt ξ).deriv]; exact (P.derivative.hasDerivAt z).deriv.symm
    rw [hd1, hd2, hP_eq z hz, hP'_eq z hz, hP''_eq] at hP_ode
    have hscaled_zero : (w / 2) ^ n * (((1 - z ^ 2) * deriv (deriv (jacobiScaled α β n)) z +
            ((β - α) - (α + β + 2) * z) * deriv (jacobiScaled α β n) z) +
          (n : ℂ) * (2 * (1 - z ^ 2) * (w' / w) * deriv (jacobiScaled α β n) z +
            (((β - α) - (α + β + 1) * z) * (w' / w) + (α + β + 1)) *
              jacobiScaled α β n z)) = 0 := by
      linear_combination hP_ode - (w / 2) ^ n * ((n : ℂ) * ((n : ℂ) - 1) *
        jacobiScaled α β n z) * hA2 - (w / 2) ^ n * ((n : ℂ) * jacobiScaled α β n z) * hB
    have hdiv := congrArg (· / (n : ℂ)) ((mul_eq_zero.mp hscaled_zero).resolve_left
      (pow_ne_zero n (div_ne_zero hw0 two_ne_zero)))
    rw [zero_div, add_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))] at hdiv
    linear_combination hdiv
  have hinv_n : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hfirst : Tendsto (fun n : ℕ ↦ ((1 - z ^ 2) * deriv (deriv (jacobiScaled α β n)) z +
        ((β - α) - (α + β + 2) * z) * deriv (jacobiScaled α β n) z) / (n : ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((((tendsto_const_nhds (x := 1 - z ^ 2)).mul ht2).add
      ((tendsto_const_nhds (x := (β - α) - (α + β + 2) * z)).mul ht1))).mul hinv_n
  have hfull := (hfirst.add ((tendsto_const_nhds (x := 2 * (1 - z ^ 2) * (w' / w))).mul ht1)).add
    ((tendsto_const_nhds (x := ((β - α) - (α + β + 1) * z) * (w' / w) + (α + β + 1))).mul ht0)
  rw [zero_add] at hfull; exact tendsto_nhds_unique hfull (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn; exact (hode_n n hn).symm))

private lemma jacobiScaledLim_eq_inv_outerFactor (α β : ℂ) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1) :
    jacobiScaledLim α β z = (jacobiOuterFactor α β z)⁻¹ := by
  set U := (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ
  have hU : IsOpen U := Complex.isOpen_compl_ofReal_Icc
  have hdiff_lim : DifferentiableOn ℂ (jacobiScaledLim α β) U :=
    (tendstoLocallyUniformlyOn_jacobiScaled α β).differentiableOn
      (Eventually.of_forall (differentiableOn_jacobiScaled α β)) hU
  have hderiv_zero : U.EqOn
      (deriv (fun ζ ↦ jacobiScaledLim α β ζ * jacobiOuterFactor α β ζ)) 0 := by
    intro ζ hζ; set w := Complex.joukowskyOuterInv ζ; set w' := deriv Complex.joukowskyOuterInv ζ
    have hw0 : w ≠ 0 := Complex.joukowskyOuterInv_ne_zero ζ
    obtain ⟨hs1, hs2⟩ := one_sub_and_add_inv_mem_slitPlane hζ
    have hw_m1 : w - 1 ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hs1
      (by change 1 - w⁻¹ = 0; rw [sub_eq_zero.mp h, inv_one, sub_self])
    have hw_p1 : w + 1 ≠ 0 := fun h ↦ Complex.slitPlane_ne_zero hs2
      (by change 1 + w⁻¹ = 0; rw [show w = -1 by linear_combination h, inv_neg, inv_one]; ring)
    change deriv (fun ξ ↦ jacobiScaledLim α β ξ * jacobiOuterFactor α β ξ) ζ = 0
    rw [(((hdiff_lim.differentiableAt (hU.mem_nhds hζ)).hasDerivAt).fun_mul
      (hasDerivAt_jacobiOuterFactor α β hζ)).deriv]
    have hcoeff_ne : 2 * (1 - ζ ^ 2) * (w' / w) ≠ 0 := fun h0 ↦ by
      have hsq : (1 - ζ ^ 2) * (w' / w) ^ 2 = -1 := by
        linear_combination -Complex.deriv_joukowskyOuterInv_div_sq hζ
      have : 2 * ((1 - ζ ^ 2) * (w' / w) ^ 2) = (2 * (1 - ζ ^ 2) * (w' / w)) * (w' / w) := by ring
      rw [h0, zero_mul, hsq] at this; norm_num at this
    have halg : 2 * (1 - ζ ^ 2) * (w' / w) *
          (w' / w ^ 2 * ((α + 1 / 2) / (1 - w⁻¹) - (β + 1 / 2) / (1 + w⁻¹))) =
        ((β - α) - (α + β + 1) * ζ) * (w' / w) + (α + β + 1) := by
      rw [show ζ = (w + w⁻¹) / 2 by
          rw [← Complex.joukowsky_def, Complex.joukowsky_joukowskyOuterInv],
        show w' = 2 * w / (w - w⁻¹) from (Complex.hasDerivAt_joukowskyOuterInv hζ).deriv,
        show w - w⁻¹ = (w - 1) * (w + 1) / w by field_simp [hw0]; ring,
        show 1 - w⁻¹ = (w - 1) / w by field_simp [hw0],
        show 1 + w⁻¹ = (w + 1) / w by field_simp [hw0]]
      field_simp [hw0, hw_m1, hw_p1]; ring
    have hmul0 : (2 * (1 - ζ ^ 2) * (w' / w)) *
        (deriv (jacobiScaledLim α β) ζ * jacobiOuterFactor α β ζ + jacobiScaledLim α β ζ *
          (jacobiOuterFactor α β ζ *
            (w' / w ^ 2 * ((α + 1 / 2) / (1 - w⁻¹) - (β + 1 / 2) / (1 + w⁻¹))))) = 0 := by
      calc _ = jacobiOuterFactor α β ζ *
              (2 * (1 - ζ ^ 2) * (w' / w) * deriv (jacobiScaledLim α β) ζ +
                (2 * (1 - ζ ^ 2) * (w' / w) *
                  (w' / w ^ 2 * ((α + 1 / 2) / (1 - w⁻¹) - (β + 1 / 2) / (1 + w⁻¹)))) *
                  jacobiScaledLim α β ζ) := by ring
        _ = 0 := by rw [halg, jacobiScaledLim_ode α β hζ, mul_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left hcoeff_ne
  obtain ⟨c, hc⟩ := hU.exists_is_const_of_deriv_eq_zero isPreconnected_compl_ofReal_Icc
    (hdiff_lim.mul (differentiableOn_jacobiOuterFactor α β)) hderiv_zero
  obtain ⟨N₀, _, hreg, _, _, _⟩ := jacobi_rec_bounds α β
  obtain ⟨C, _, N₁, hrate⟩ := exists_uniform_rate_jacobiScaled α β (by norm_num : (1 : ℝ) < 2)
  have hc_bound : ∀ n ≥ max N₀ N₁, ‖(1 : ℂ) - c‖ ≤ C / (n : ℝ) := fun n hn ↦ by
    have hreg_n : ∀ k < n, (k : ℂ) + n + α + β + 1 ≠ 0 := fun k _ ↦ by
      convert hreg n ((le_max_left _ _).trans hn) (k + n + 1) (by omega) using 1; push_cast; ring
    have hP_deg := natDegree_monicJacobiPoly α β n hreg_n
    have hinvR : Tendsto (fun R : ℝ ↦ ((R : ℂ))⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, Complex.ofReal_inv] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    have hfin := tendsto_finsetSum (Finset.range (n + 1)) (x := atTop)
      (f := fun k (R : ℝ) ↦ (monicJacobiPoly ℂ α β n).coeff k * ((R : ℂ)⁻¹) ^ (n - k))
      (a := fun k ↦ if k = n then (1 : ℂ) else 0) fun k hk ↦ by
        by_cases hkn : k = n
        · have hc1 : (monicJacobiPoly ℂ α β n).coeff n = 1 := by
            simpa [hP_deg] using (monicJacobiPoly_monic α β n hreg_n).coeff_natDegree
          simp [hkn, hc1]
        · have hpos : 0 < n - k := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); omega
          simpa [hkn, zero_pow (ne_of_gt hpos)] using tendsto_const_nhds.mul (hinvR.pow (n - k))
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) n] at hfin
    simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at hfin
    have hP_tend : Tendsto (fun R : ℝ ↦ (monicJacobiPoly ℂ α β n).eval (R : ℂ) / (R : ℂ) ^ n)
        atTop (𝓝 1) := by
      refine hfin.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
      rw [(monicJacobiPoly ℂ α β n).eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg.le) (R : ℂ),
        Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show (R : ℂ) ^ n = (R : ℂ) ^ k * (R : ℂ) ^ (n - k) by
        rw [← pow_add, Nat.add_sub_of_le hkn], inv_pow]
      field_simp [pow_ne_zero k hR0, pow_ne_zero (n - k) hR0]
    have hu_n_tend : Tendsto (fun R : ℝ ↦ jacobiScaled α β n (R : ℂ)) atTop (𝓝 1) := by
      have hrat := ((Complex.tendsto_joukowskyOuterInv_div_two_mul.inv₀ one_ne_zero).pow n).mul
        hP_tend
      simp only [inv_one, one_pow, one_mul] at hrat; refine hrat.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      unfold jacobiScaled; rw [inv_div, div_pow, div_pow, mul_pow]
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hR), Complex.joukowskyOuterInv_ne_zero _]
    have hu_inf_tend : Tendsto (fun R : ℝ ↦ jacobiScaledLim α β (R : ℂ)) atTop (𝓝 c) := by
      have hq := (tendsto_const_nhds (x := c)).div (tendsto_jacobiOuterFactor_atTop α β) one_ne_zero
      rw [div_one] at hq; refine hq.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
      have hRU : (R : ℂ) ∈ U := fun ⟨x, hx, heq⟩ ↦ by linarith [Complex.ofReal_injective heq, hx.2]
      exact (div_eq_iff (jacobiOuterFactor_ne_zero α β hRU)).mpr (hc (R : ℂ) hRU).symm
    refine le_of_tendsto (hu_n_tend.sub hu_inf_tend).norm ?_
    have hnorm := Complex.tendsto_joukowskyOuterInv_div_two_mul.norm; rw [norm_one] at hnorm
    filter_upwards [hnorm.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop (2 : ℝ)] with R hR1 hR2
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)] at hR1
    exact hrate n ((le_max_right _ _).trans hn) (R : ℂ)
      (by linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * R)).mp hR1])
  have hc_eq1 : c = 1 := by
    have hinvN : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def, div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hle0 : ‖(1 : ℂ) - c‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hinvN ?_
      filter_upwards [eventually_ge_atTop (max N₀ N₁)] with n hn; exact hc_bound n hn
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))).symm
  have hF0 := jacobiOuterFactor_ne_zero α β hz
  rw [← mul_left_inj' hF0, inv_mul_cancel₀ hF0, ← hc_eq1]; exact hc z hz

/-! ### Main exterior Darboux–Szegő asymptotics and maximum-modulus bounds -/

/-- Exterior Darboux–Szegő asymptotic with explicit $O(n^{-1})$ rate for monic Jacobi polynomials
on every compact $K \subseteq \mathbb{C} \setminus [-1, 1]$. -/
theorem monicJacobiPoly_outer_asymptotic (α β : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z ∈ K,
      ‖(monicJacobiPoly ℂ α β n).eval z / (Complex.joukowskyOuterInv z / 2) ^ n -
        (jacobiOuterFactor α β z)⁻¹‖ ≤ C / (n : ℝ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 0, fun _ _ _ h ↦ h.elim⟩
  · obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne
      Complex.continuous_joukowskyOuterRadius.continuousOn
    set ρ : ℝ := Complex.joukowskyOuterRadius z₀
    have hρ : 1 < ρ := by
      dsimp only [ρ]; rw [← Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius]
      exact (Complex.one_lt_norm_joukowskyOuterInv_iff z₀).mpr (hKU hz₀K)
    obtain ⟨C, hC0, N₁, hrate⟩ := exists_uniform_rate_jacobiScaled α β hρ
    refine ⟨C, hC0, N₁, fun n hn z hz ↦ ?_⟩
    have hz_ge : ρ ≤ ‖Complex.joukowskyOuterInv z‖ := by
      rw [Complex.norm_joukowskyOuterInv_eq_joukowskyOuterRadius]; exact hz₀min hz
    rw [show (monicJacobiPoly ℂ α β n).eval z / (Complex.joukowskyOuterInv z / 2) ^ n =
        jacobiScaled α β n z by
      unfold jacobiScaled; rw [div_pow, div_pow, div_eq_mul_inv, inv_div]; ring,
      ← jacobiScaledLim_eq_inv_outerFactor α β (hKU hz)]
    exact hrate n hn z hz_ge

/-- Uniform convergence of $\widehat{P}_n^{(\alpha, \beta)}(z) / (\varphi(z)/2)^n$ to
$F_{\alpha, \beta}(z)^{-1}$ on every compact subset $K \subseteq \mathbb{C} \setminus [-1, 1]$. -/
theorem tendstoUniformlyOn_monicJacobiPoly_div_outer (α β : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ) :
    TendstoUniformlyOn
      (fun n z ↦ (monicJacobiPoly ℂ α β n).eval z / (Complex.joukowskyOuterInv z / 2) ^ n)
      (fun z ↦ (jacobiOuterFactor α β z)⁻¹) atTop K := by
  obtain ⟨C, _, N₀, hrate⟩ := monicJacobiPoly_outer_asymptotic α β hK hKU
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop N₀, eventually_div_nat_lt C hε] with n hn hlt z hz
  rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt (hrate n hn z hz) hlt

/-- Uniform two-sided exterior magnitude bounds on every compact
$K \subseteq \mathbb{C} \setminus [-1, 1]$. -/
theorem norm_monicJacobiPoly_outer_bounds (α β : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z ∈ K,
      c₁ * (‖Complex.joukowskyOuterInv z‖ / 2) ^ n ≤ ‖(monicJacobiPoly ℂ α β n).eval z‖ ∧
      ‖(monicJacobiPoly ℂ α β n).eval z‖ ≤ c₂ * (‖Complex.joukowskyOuterInv z‖ / 2) ^ n := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 1, one_pos, le_rfl, 0, fun _ _ _ h ↦ h.elim⟩
  · have hcont : ContinuousOn (fun z ↦ ‖(jacobiOuterFactor α β z)⁻¹‖) K :=
      (((differentiableOn_jacobiOuterFactor α β).continuousOn.mono hKU).inv₀
        fun z hz ↦ jacobiOuterFactor_ne_zero α β (hKU hz)).norm
    obtain ⟨z_min, hz_minK, hz_min⟩ := hK.exists_isMinOn hKne hcont
    obtain ⟨z_max, _, hz_max⟩ := hK.exists_isMaxOn hKne hcont
    set m : ℝ := ‖(jacobiOuterFactor α β z_min)⁻¹‖; set M : ℝ := ‖(jacobiOuterFactor α β z_max)⁻¹‖
    have hm_pos : 0 < m :=
      norm_pos_iff.mpr (inv_ne_zero (jacobiOuterFactor_ne_zero α β (hKU hz_minK)))
    obtain ⟨C, _, N₁, hrate⟩ := monicJacobiPoly_outer_asymptotic α β hK hKU
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (eventually_div_nat_lt C (half_pos hm_pos))
    have hmM : m ≤ M := hz_max hz_minK
    refine ⟨m / 2, M + m / 2, half_pos hm_pos, by linarith, max N₁ N₂, fun n hn z hz ↦ ?_⟩
    set q : ℂ := (monicJacobiPoly ℂ α β n).eval z / (Complex.joukowskyOuterInv z / 2) ^ n
    have herr : ‖q - (jacobiOuterFactor α β z)⁻¹‖ ≤ m / 2 :=
      le_trans (hrate n ((le_max_left _ _).trans hn) z hz) (hN₂ n ((le_max_right _ _).trans hn)).le
    have hlow : m / 2 ≤ ‖q‖ := by
      have h1 := norm_sub_norm_le ((jacobiOuterFactor α β z)⁻¹) q; rw [norm_sub_rev] at h1
      linarith [show m ≤ ‖(jacobiOuterFactor α β z)⁻¹‖ from hz_min hz]
    have hhigh : ‖q‖ ≤ M + m / 2 := by linarith [norm_sub_norm_le q ((jacobiOuterFactor α β z)⁻¹),
      show ‖(jacobiOuterFactor α β z)⁻¹‖ ≤ M from hz_max hz]
    have hbase_ne : (Complex.joukowskyOuterInv z / 2) ^ n ≠ 0 :=
      pow_ne_zero n (div_ne_zero (Complex.joukowskyOuterInv_ne_zero z) two_ne_zero)
    rw [show ‖(monicJacobiPoly ℂ α β n).eval z‖ = ‖q‖ * (‖Complex.joukowskyOuterInv z‖ / 2) ^ n by
      rw [← Complex.norm_ofNat, ← norm_div, ← norm_pow, ← norm_mul, div_mul_cancel₀ _ hbase_ne]]
    exact ⟨mul_le_mul_of_nonneg_right hlow (by positivity),
      mul_le_mul_of_nonneg_right hhigh (by positivity)⟩

/-- Maximum-modulus upper bound on $[-1, 1]$ for monic Jacobi polynomials: for all
$\alpha, \beta \in \mathbb{C}$ and every $\rho > 1$, there exist $M > 0$ and $N_0$ such that
$\|\widehat{P}_n^{(\alpha, \beta)}(x)\| \le M (\rho^2 / 2)^n$ for all $n \ge N_0$ and
$x \in [-1, 1]$. -/
theorem norm_monicJacobiPoly_Icc_le (α β : ℂ) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ M > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ‖(monicJacobiPoly ℂ α β n).eval (x : ℂ)‖ ≤ M * (ρ ^ 2 / 2) ^ n := by
  have hρ0 : 0 < ρ := by linarith
  let S : Set ℂ := Metric.sphere (0 : ℂ) ρ; let K : Set ℂ := Complex.joukowsky '' S
  have hK_comp : IsCompact K := (isCompact_sphere 0 ρ).image_of_continuousOn
    (Complex.differentiableOn_joukowsky fun h0 ↦ by simp at h0; linarith).continuousOn
  have hKU : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ := by
    rintro z ⟨w, hw, rfl⟩
    have hw1 : 1 < ‖w‖ := (by simpa [S, Metric.mem_sphere] using hw : ‖w‖ = ρ).symm ▸ hρ
    rw [Set.mem_compl_iff, ← Complex.one_lt_norm_joukowskyOuterInv_iff,
      Complex.joukowskyOuterInv_joukowsky_of_one_lt_norm hw1]; exact hw1
  obtain ⟨c₁, c₂, hc₁, hc₁₂, N₁, hbounds⟩ := norm_monicJacobiPoly_outer_bounds α β hK_comp hKU
  obtain ⟨N₂, _, hreg, _, _, _⟩ := jacobi_rec_bounds α β
  refine ⟨c₂, lt_of_lt_of_le hc₁ hc₁₂, max N₁ N₂, fun n hn x hx ↦ ?_⟩
  have hdeg : (monicJacobiPoly ℂ α β n).natDegree ≤ n := by
    rw [natDegree_monicJacobiPoly α β n]; intro k hk
    convert hreg n ((le_max_right _ _).trans hn) (k + n + 1) (by omega) using 1; push_cast; ring
  let P := monicJacobiPoly ℂ α β n
  let Q : ℂ[X] := ∑ k ∈ Finset.range (n + 1),
    C (P.coeff k / (2 : ℂ) ^ k) * X ^ (n - k) * (X ^ 2 + 1) ^ k
  have hQ_eval : ∀ w : ℂ, w ≠ 0 → Q.eval w = w ^ n * P.eval (Complex.joukowsky w) := fun w hw0 ↦ by
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (Complex.joukowsky w), Finset.mul_sum]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Complex.joukowsky_def, show w ^ n = w ^ (n - k) * w ^ k by
        rw [← pow_add, Nat.sub_add_cancel hkn],
      show (w + w⁻¹) / 2 = (w ^ 2 + 1) / (2 * w) by field_simp [hw0], div_pow, mul_pow]
    field_simp [pow_ne_zero k hw0, pow_ne_zero k (two_ne_zero (α := ℂ))]
  have hfrontier : ∀ w ∈ frontier (Metric.ball (0 : ℂ) ρ), ‖Q.eval w‖ ≤ c₂ * (ρ ^ 2 / 2) ^ n := by
    intro w hw; have hwS : w ∈ S := Metric.frontier_ball_subset_sphere hw
    have hwnorm : ‖w‖ = ρ := by simpa [S, Metric.mem_sphere] using hwS
    rw [hQ_eval w (norm_pos_iff.mp (by linarith)), norm_mul, norm_pow, hwnorm]
    have hup := (hbounds n ((le_max_left _ _).trans hn) (Complex.joukowsky w) ⟨w, hwS, rfl⟩).2
    rw [Complex.joukowskyOuterInv_joukowsky_of_one_lt_norm (by linarith), hwnorm] at hup
    calc ρ ^ n * ‖P.eval (Complex.joukowsky w)‖ ≤ ρ ^ n * (c₂ * (ρ / 2) ^ n) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ = c₂ * (ρ ^ 2 / 2) ^ n := by
          rw [div_pow, div_pow, ← pow_mul, mul_comm 2 n, pow_mul, sq]; ring
  obtain ⟨w, hw_sph, hwJ⟩ : (x : ℂ) ∈ Complex.joukowsky '' Metric.sphere (0 : ℂ) 1 := by
    rw [Complex.image_joukowsky_sphere_one]; exact ⟨x, hx, rfl⟩
  have hwnorm : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw_sph
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    Q.differentiable.diffContOnCl hfrontier (by
      rw [closure_ball (0 : ℂ) (ne_of_gt hρ0), Metric.mem_closedBall, dist_zero_right, hwnorm]
      exact hρ.le)
  rwa [hQ_eval w (norm_pos_iff.mp (by linarith)), hwJ, norm_mul, norm_pow, hwnorm,
    one_pow, one_mul] at hmax

private lemma ring_choose_eq_prod_div_factorial (a : ℂ) (m : ℕ) :
    Ring.choose a m = (∏ j ∈ Finset.range m, (a - (j : ℂ))) / (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hstep : ((k : ℂ) + 1) * Ring.choose a (k + 1) = (a - (k : ℂ)) * Ring.choose a k := by
      have h := Ring.choose_smul_choose a (Nat.le_succ k)
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, show k.succ - k = 1 by omega,
        Ring.choose_one_right] at h; push_cast at h; linear_combination h
    have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [Finset.prod_range_succ, Nat.factorial_succ]; apply mul_left_cancel₀ hk1
    rw [hstep, ih]; push_cast; field_simp [hk1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

private lemma gamma_add_one_eq_prod_mul_gamma (a : ℂ) (m : ℕ)
    (hre : ∀ j < m, 0 < (a - (j : ℂ)).re) :
    Complex.Gamma (a + 1) = (∏ j ∈ Finset.range m, (a - (j : ℂ))) *
      Complex.Gamma (a + 1 - (m : ℂ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [ih (fun j hj ↦ hre j (Nat.lt_succ_of_lt hj)), Finset.prod_range_succ, mul_assoc]; congr 1
    have hne : a - (k : ℂ) ≠ 0 := fun h ↦ by
      have := hre k (Nat.lt_succ_self k); rw [h, Complex.zero_re] at this; exact lt_irrefl _ this
    rw [show a + 1 - (k : ℂ) = (a - (k : ℂ)) + 1 by ring, Complex.Gamma_add_one _ hne,
      show a - (k : ℂ) = a + 1 - ((k + 1 : ℕ) : ℂ) by push_cast; ring]

private lemma exists_norm_ring_choose_div_central_binom_sub_le (s : ℂ) :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N,
      ‖Ring.choose (s + 2 * (n : ℂ)) n / ((Nat.choose (2 * n) n : ℕ) : ℂ) -
        (2 : ℂ) ^ s‖ ≤ C / (n : ℝ) := by
  obtain ⟨R, _, Cg, hCg0, hGR⟩ := Complex.exists_norm_Gamma_add_div_Gamma_add_mul_cpow_sub_one_le
    (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)
    (s + 1) 1
  set C : ℝ := 3 * Cg * ‖(2 : ℂ) ^ s‖ + 1
  set N : ℕ := max (max (Nat.ceil R) (Nat.ceil ‖s‖ + 2)) (Nat.ceil (2 * Cg) + 1)
  refine ⟨C, by positivity, N, fun n hn ↦ ?_⟩
  have hRm : ∀ m : ℕ, n ≤ m →
      ‖Complex.Gamma ((m : ℂ) + (s + 1)) / (Complex.Gamma ((m : ℂ) + 1) * (m : ℂ) ^ s) - 1‖ ≤
        Cg / (m : ℝ) := fun m hm ↦ by
    have harg : |(m : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast,
        Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg m), abs_zero]; linarith [Real.pi_pos]
    have hRle : R ≤ ‖(m : ℂ)‖ := by
      rw [Complex.norm_natCast]
      exact (Nat.le_ceil R).trans (by exact_mod_cast ((le_max_left _ _).trans
        ((le_max_left _ _).trans hn)).trans hm)
    simpa [add_sub_cancel_right, Complex.norm_natCast, div_eq_mul_inv] using hGR (m : ℂ) harg hRle
  have hsn : ‖s‖ + 2 ≤ (n : ℝ) := by
    have := Nat.le_ceil ‖s‖
    have : (Nat.ceil ‖s‖ + 2 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hn)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [norm_nonneg s]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; simp at hn_pos)
  have hsre : -‖s‖ ≤ s.re := by linarith [neg_abs_le s.re, Complex.abs_re_le_norm s]
  have hG1 := gamma_add_one_eq_prod_mul_gamma (s + 2 * (n : ℂ)) n fun j hj ↦ by
    have hj' : (j : ℝ) < (n : ℝ) := by exact_mod_cast hj
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]; linarith
  have hGs_ne : Complex.Gamma ((n : ℂ) + (s + 1)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]; linarith)
  have hGn_ne : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := by
    rw [Complex.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hG2n_ne : Complex.Gamma (((2 * n : ℕ) : ℂ) + 1) ≠ 0 := by
    rw [Complex.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  have hcpow : ((2 * n : ℕ) : ℂ) ^ s = (2 : ℂ) ^ s * (n : ℂ) ^ s := by
    rw [show ((2 * n : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * (n : ℂ) by push_cast; ring,
      Complex.ofReal_mul_cpow (by norm_num)]; norm_cast
  have hfac0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hns0 : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)
  have h2s0 : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  set qn : ℂ := Complex.Gamma ((n : ℂ) + (s + 1)) / (Complex.Gamma ((n : ℂ) + 1) * (n : ℂ) ^ s)
  set q2n : ℂ := Complex.Gamma (((2 * n : ℕ) : ℂ) + (s + 1)) /
    (Complex.Gamma (((2 * n : ℕ) : ℂ) + 1) * ((2 * n : ℕ) : ℂ) ^ s)
  have hrat : Ring.choose (s + 2 * (n : ℂ)) n / ((Nat.choose (2 * n) n : ℕ) : ℂ) =
      (q2n / qn) * (2 : ℂ) ^ s := by
    dsimp only [q2n, qn]
    rw [show Ring.choose (s + 2 * (n : ℂ)) n = Complex.Gamma (((2 * n : ℕ) : ℂ) + (s + 1)) /
        (Complex.Gamma ((n : ℂ) + (s + 1)) * (n.factorial : ℂ)) by
      rw [ring_choose_eq_prod_div_factorial,
        show ((2 * n : ℕ) : ℂ) + (s + 1) = s + 2 * (n : ℂ) + 1 by push_cast; ring, hG1,
        show s + 2 * (n : ℂ) + 1 - (n : ℂ) = (n : ℂ) + (s + 1) by ring,
        mul_comm (Complex.Gamma _) (n.factorial : ℂ), mul_div_mul_right _ _ hGs_ne],
      show ((Nat.choose (2 * n) n : ℕ) : ℂ) = Complex.Gamma (((2 * n : ℕ) : ℂ) + 1) /
        (Complex.Gamma ((n : ℂ) + 1) * (n.factorial : ℂ)) by
      rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
        eq_div_iff (mul_ne_zero hfac0 hfac0)]
      have hm := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      rw [show 2 * n - n = n by omega] at hm
      have hmC : ((Nat.choose (2 * n) n : ℕ) : ℂ) * (n.factorial : ℂ) * (n.factorial : ℂ) =
          ((2 * n).factorial : ℂ) := by exact_mod_cast hm
      simpa [mul_assoc] using hmC, hcpow]
    field_simp [hGs_ne, hGn_ne, hG2n_ne, hfac0, hns0, h2s0]
  have hqn_b : ‖qn - 1‖ ≤ Cg / (n : ℝ) := hRm n le_rfl
  have hq2n_b : ‖q2n - 1‖ ≤ Cg / (2 * (n : ℝ)) := by
    have h := hRm (2 * n) (by omega); dsimp only [q2n]; push_cast at h ⊢; exact h
  have hCgn : 2 * Cg ≤ (n : ℝ) := by
    have := Nat.le_ceil (2 * Cg)
    have : (Nat.ceil (2 * Cg) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
    linarith
  have hqn_low : 1 / 2 ≤ ‖qn‖ := by
    have := (div_le_iff₀ hn_pos).mpr (by linarith : Cg ≤ (1 / 2 : ℝ) * (n : ℝ))
    linarith [norm_sub_norm_le 1 qn, (norm_one : ‖(1 : ℂ)‖ = 1), norm_sub_rev 1 qn]
  have hqn_ne : qn ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [hrat, show (q2n / qn) * (2 : ℂ) ^ s - (2 : ℂ) ^ s =
    ((q2n - 1) - (qn - 1)) / qn * (2 : ℂ) ^ s by field_simp [hqn_ne]; ring, norm_mul, norm_div]
  calc ‖(q2n - 1) - (qn - 1)‖ / ‖qn‖ * ‖(2 : ℂ) ^ s‖
      ≤ (‖q2n - 1‖ + ‖qn - 1‖) / (1 / 2) * ‖(2 : ℂ) ^ s‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (Cg / (2 * (n : ℝ)) + Cg / (n : ℝ)) * 2 * ‖(2 : ℂ) ^ s‖ := by
        rw [div_div_eq_mul_div, div_one]; gcongr
    _ ≤ C / (n : ℝ) := by
        rw [show (Cg / (2 * (n : ℝ)) + Cg / (n : ℝ)) * 2 * ‖(2 : ℂ) ^ s‖ =
          (3 * Cg * ‖(2 : ℂ) ^ s‖) / (n : ℝ) by ring]; gcongr; dsimp only [C]; linarith

private lemma log_stirlingSeq_sub_log_sqrt_pi_le {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ∧
      Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  refine ⟨sub_nonneg.mpr (Real.log_le_log hsp (Stirling.sqrt_pi_le_stirlingSeq (by omega))), ?_⟩
  have hfin : ∀ m : ℕ, Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (n + m)) ≤ 1 / (12 * (n : ℝ)) := fun m ↦ by
    have hlhs := (Finset.sum_range_sub' (fun k ↦ Real.log (Stirling.stirlingSeq (n + k))) m).symm
    have hrhs := (Finset.sum_range_sub' (fun k ↦ (1 : ℝ) / (12 * ((n + k : ℕ) : ℝ))) m).symm
    simp only [add_zero] at hlhs hrhs
    have hsum : ∑ k ∈ Finset.range m, (Real.log (Stirling.stirlingSeq (n + k)) -
          Real.log (Stirling.stirlingSeq (n + (k + 1)))) ≤
        ∑ k ∈ Finset.range m, (1 / (12 * ((n + k : ℕ) : ℝ)) -
          1 / (12 * ((n + (k + 1) : ℕ) : ℝ))) := Finset.sum_le_sum fun k _ ↦ by
      have hsd := Stirling.log_stirlingSeq_sdiff_le (n + k)
      rw [show n + (k + 1) = n + k + 1 by omega]; refine hsd.trans_eq ?_; push_cast
      have h0 : ((n : ℝ) + k) ≠ 0 := by positivity
      have h1 : ((n : ℝ) + k + 1) ≠ 0 := by positivity
      field_simp [h0, h1]; ring
    rw [hlhs]; exact hsum.trans (hrhs ▸ sub_le_self _ (by positivity))
  have hlim : Tendsto (fun m : ℕ ↦
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + m))) atTop
      (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub ((Real.continuousAt_log hsp.ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
        (show Tendsto (fun m ↦ n + m) atTop atTop by
          simpa [add_comm] using tendsto_add_atTop_nat n)))
  exact le_of_tendsto hlim (Eventually.of_forall hfin)

private lemma exists_abs_central_binom_mul_sqrt_div_four_pow_sub_le :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N,
      |((Nat.choose (2 * n) n : ℕ) : ℝ) * Real.sqrt n / (4 : ℝ) ^ n - 1 / Real.sqrt Real.pi| ≤
        C / (n : ℝ) := by
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  set S1 : ℝ := Stirling.stirlingSeq 1
  have hS1_ge : Real.sqrt Real.pi ≤ S1 := Stirling.sqrt_pi_le_stirlingSeq one_ne_zero
  have hS1_pos : 0 < S1 := hsp.trans_le hS1_ge
  set C : ℝ := (Real.pi / 12 + Real.sqrt Real.pi * (S1 + Real.sqrt Real.pi) / 6) /
    (Real.sqrt Real.pi) ^ 3 + 1
  refine ⟨C, by positivity, 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrate : ∀ m : ℕ, 1 ≤ m →
      0 ≤ Stirling.stirlingSeq m - Real.sqrt Real.pi ∧
      Stirling.stirlingSeq m - Real.sqrt Real.pi ≤ Real.sqrt Real.pi / (6 * (m : ℝ)) ∧
      Stirling.stirlingSeq m ≤ S1 := fun m hm ↦ by
    obtain ⟨hd0, hd_le⟩ := log_stirlingSeq_sub_log_sqrt_pi_le hm
    set d : ℝ := Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hd_half : d ≤ 1 / 2 := hd_le.trans (by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith)
    have hexp_le : Real.exp d - 1 ≤ 2 * d := by
      calc Real.exp d - 1 ≤ 1 / (1 - d) - 1 :=
            sub_le_sub_right (Real.exp_bound_div_one_sub_of_interval hd0 (by linarith)) 1
        _ = d / (1 - d) := by field_simp [show 1 - d ≠ 0 by linarith]; ring
        _ ≤ d / (1 / 2) := div_le_div_of_nonneg_left hd0 (by norm_num) (by linarith)
        _ = 2 * d := by ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hSm_eq : Stirling.stirlingSeq (k + 1) = Real.sqrt Real.pi * Real.exp d := by
      dsimp only [d]
      rw [Real.exp_sub, Real.exp_log (Stirling.stirlingSeq'_pos k), Real.exp_log hsp]
      field_simp [hsp.ne']
    refine ⟨sub_nonneg.mpr (Stirling.sqrt_pi_le_stirlingSeq (by omega)), ?_,
      Stirling.stirlingSeq'_antitone (Nat.zero_le k)⟩
    rw [hSm_eq, show Real.sqrt Real.pi * Real.exp d - Real.sqrt Real.pi =
      Real.sqrt Real.pi * (Real.exp d - 1) by ring]
    calc Real.sqrt Real.pi * (Real.exp d - 1) ≤ Real.sqrt Real.pi * (2 * d) :=
          mul_le_mul_of_nonneg_left hexp_le hsp.le
      _ ≤ Real.sqrt Real.pi * (2 * (1 / (12 * ((k + 1 : ℕ) : ℝ)))) := by gcongr
      _ = Real.sqrt Real.pi / (6 * ((k + 1 : ℕ) : ℝ)) := by ring
  have hbin_pos : (0 : ℝ) < ((Nat.choose (2 * n) n : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show n ≤ 2 * n by omega)
  have hfn_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs1 : 0 < Stirling.stirlingSeq n := hk ▸ Stirling.stirlingSeq'_pos k
  obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * n ≠ 0)
  have hs2 : 0 < Stirling.stirlingSeq (2 * n) := hk2 ▸ Stirling.stirlingSeq'_pos k2
  have hm := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at hm
  have hfac2n : ((2 * n).factorial : ℝ) =
      ((Nat.choose (2 * n) n : ℕ) : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast hm.symm
  have hRHS : Real.log (((Nat.choose (2 * n) n : ℕ) : ℝ) * Real.sqrt n / (4 : ℝ) ^ n) =
      Real.log ((Nat.choose (2 * n) n : ℕ) : ℝ) + Real.log (n : ℝ) / 2 -
        2 * (n : ℝ) * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (ne_of_gt hbin_pos) (ne_of_gt (Real.sqrt_pos.mpr hn_pos)),
      Real.log_sqrt hn_pos.le, Real.log_pow,
      show Real.log (4 : ℝ) = 2 * Real.log 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]; ring
  have hseq_eq : Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 =
      ((Nat.choose (2 * n) n : ℕ) : ℝ) * Real.sqrt n / (4 : ℝ) ^ n := by
    refine Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
    rw [Real.log_div (ne_of_gt hs2) (ne_of_gt (pow_pos hs1 2)), Real.log_pow,
      Stirling.log_stirlingSeq_formula (2 * n), Stirling.log_stirlingSeq_formula n, hfac2n,
      Real.log_mul (by positivity) (ne_of_gt hfn_pos),
      Real.log_mul (ne_of_gt hbin_pos) (ne_of_gt hfn_pos), hRHS,
      show Real.log (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.log 2 + Real.log (n : ℝ) by
        push_cast; rw [show (2 : ℝ) * (2 * (n : ℝ)) = (2 : ℝ) ^ 2 * (n : ℝ) by ring,
          Real.log_mul (by norm_num) (ne_of_gt hn_pos), Real.log_pow]; ring,
      show Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) from
        Real.log_mul (by norm_num) (ne_of_gt hn_pos),
      show Real.log (((2 * n : ℕ) : ℝ) / Real.exp 1) =
          Real.log 2 + Real.log ((n : ℝ) / Real.exp 1) by
        push_cast; rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]]
    push_cast; ring
  obtain ⟨hSn_0, hSn_le, _⟩ := hrate n hn
  obtain ⟨hS2_0, hS2_le, _⟩ := hrate (2 * n) (by omega)
  have hden : (Real.sqrt Real.pi) ^ 3 ≤ Real.sqrt Real.pi * Stirling.stirlingSeq n ^ 2 := by
    have hsq : Real.pi ≤ Stirling.stirlingSeq n ^ 2 := by
      simpa [Real.sq_sqrt hpi.le] using pow_le_pow_left₀ hsp.le (by linarith) 2
    rw [pow_succ', Real.sq_sqrt hpi.le]; gcongr
  rw [← hseq_eq, show Stirling.stirlingSeq (2 * n) / Stirling.stirlingSeq n ^ 2 -
      1 / Real.sqrt Real.pi =
      (Real.sqrt Real.pi * (Stirling.stirlingSeq (2 * n) - Real.sqrt Real.pi) -
        (Stirling.stirlingSeq n - Real.sqrt Real.pi) *
          (Stirling.stirlingSeq n + Real.sqrt Real.pi)) /
      (Real.sqrt Real.pi * Stirling.stirlingSeq n ^ 2) by field_simp [hsp.ne', hs1.ne']; ring,
    abs_div, abs_of_pos (mul_pos hsp (pow_pos hs1 2))]
  calc |Real.sqrt Real.pi * (Stirling.stirlingSeq (2 * n) - Real.sqrt Real.pi) -
        (Stirling.stirlingSeq n - Real.sqrt Real.pi) *
          (Stirling.stirlingSeq n + Real.sqrt Real.pi)| /
        (Real.sqrt Real.pi * Stirling.stirlingSeq n ^ 2)
      ≤ (Real.sqrt Real.pi * (Stirling.stirlingSeq (2 * n) - Real.sqrt Real.pi) +
          (Stirling.stirlingSeq n - Real.sqrt Real.pi) *
            (Stirling.stirlingSeq n + Real.sqrt Real.pi)) / (Real.sqrt Real.pi) ^ 3 := by
        refine div_le_div₀ (by positivity) ((abs_sub _ _).trans ?_) (pow_pos hsp 3) hden
        rw [abs_of_nonneg (mul_nonneg hsp.le hS2_0),
          abs_of_nonneg (mul_nonneg hSn_0 (by linarith))]
    _ ≤ (Real.sqrt Real.pi * (Real.sqrt Real.pi / (6 * ((2 * n : ℕ) : ℝ))) +
          (Real.sqrt Real.pi / (6 * (n : ℝ))) * (S1 + Real.sqrt Real.pi)) /
          (Real.sqrt Real.pi) ^ 3 := by gcongr
    _ = ((Real.pi / 12 + Real.sqrt Real.pi * (S1 + Real.sqrt Real.pi) / 6) /
          (Real.sqrt Real.pi) ^ 3) / (n : ℝ) := by
        rw [show Real.sqrt Real.pi * (Real.sqrt Real.pi / (6 * ((2 * n : ℕ) : ℝ))) =
          Real.pi / 12 / (n : ℝ) by
            push_cast; rw [mul_div_assoc', ← sq, Real.sq_sqrt hpi.le]; ring]; ring
    _ ≤ C / (n : ℝ) := by gcongr; dsimp only [C]; linarith

/-- Explicit $O(n^{-1})$ exterior Darboux--Szegő asymptotic for classical Jacobi polynomials on
every compact $K \subseteq \mathbb{C} \setminus [-1, 1]$. -/
theorem jacobiPoly_outer_asymptotic_rate (α β : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ z ∈ K,
      ‖(jacobiPoly ℂ α β n).eval z /
          ((Complex.joukowskyOuterInv z) ^ n / (Real.sqrt n : ℂ)) -
        (2 : ℂ) ^ (α + β) / (Real.sqrt Real.pi : ℂ) * (jacobiOuterFactor α β z)⁻¹‖ ≤
        C / (n : ℝ) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, 0, fun _ _ _ h ↦ h.elim⟩
  · have hcont : ContinuousOn (fun z ↦ ‖(jacobiOuterFactor α β z)⁻¹‖) K :=
      (((differentiableOn_jacobiOuterFactor α β).continuousOn.mono hKU).inv₀
        fun z hz ↦ jacobiOuterFactor_ne_zero α β (hKU hz)).norm
    obtain ⟨z_max, _, hz_max⟩ := hK.exists_isMaxOn hKne hcont
    set M : ℝ := max 1 ‖(jacobiOuterFactor α β z_max)⁻¹‖
    set c₁ : ℂ := (2 : ℂ) ^ (α + β); set c₂ : ℝ := 1 / Real.sqrt Real.pi; set c : ℂ := c₁ * (c₂ : ℂ)
    obtain ⟨Cg, _, Ng, hG⟩ := exists_norm_ring_choose_div_central_binom_sub_le (α + β)
    obtain ⟨Cs, hCs0, Ns, hS⟩ := exists_abs_central_binom_mul_sqrt_div_four_pow_sub_le
    obtain ⟨Cm, _, Nm, hm⟩ := monicJacobiPoly_outer_asymptotic α β hK hKU
    obtain ⟨N₀, _, hreg, _, _, _⟩ := jacobi_rec_bounds α β
    set C : ℝ := (Cg * (c₂ + Cs) + ‖c₁‖ * Cs) * M + (‖c‖ + Cg * (c₂ + Cs) + ‖c₁‖ * Cs) * Cm + 1
    set N : ℕ := max (max (max N₀ 1) (max Ng Ns)) Nm
    refine ⟨C, by positivity, N, fun n hn z hz ↦ ?_⟩
    have hnN₀ : N₀ ≤ n :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    have hn1 : 1 ≤ n :=
      (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    have hnNg : Ng ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    have hnNs : Ns ≤ n :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    have hnNm : Nm ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hchoose_ne : Ring.choose (α + β + 2 * (n : ℂ)) n ≠ 0 :=
      ring_choose_jacobi_ne_zero_of_reg α β n fun k _ ↦ by
        convert hreg n hnN₀ (k + n + 1) (by omega) using 1; push_cast; ring
    set A_n : ℂ := Ring.choose (α + β + 2 * (n : ℂ)) n / ((Nat.choose (2 * n) n : ℕ) : ℂ)
    set B_n : ℝ := ((Nat.choose (2 * n) n : ℕ) : ℝ) * Real.sqrt n / (4 : ℝ) ^ n
    set a_n : ℂ := A_n * (B_n : ℂ)
    set f_n : ℂ := (monicJacobiPoly ℂ α β n).eval z / (Complex.joukowskyOuterInv z / 2) ^ n
    set f_z : ℂ := (jacobiOuterFactor α β z)⁻¹
    have hP_rel : (jacobiPoly ℂ α β n).eval z /
        ((Complex.joukowskyOuterInv z) ^ n / (Real.sqrt n : ℂ)) = a_n * f_n := by
      have hm_ev := congrArg (eval z) (monicJacobiPoly_def (K := ℂ) α β n)
      simp only [eval_mul, eval_C] at hm_ev
      have hJ_ev : (jacobiPoly ℂ α β n).eval z =
          Ring.choose (α + β + 2 * (n : ℂ)) n / (2 : ℂ) ^ n *
            (monicJacobiPoly ℂ α β n).eval z := by
        rw [hm_ev]; field_simp [hchoose_ne, pow_ne_zero n (two_ne_zero (α := ℂ))]
      have hsq0 : (Real.sqrt n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne'
      have hbin0 : ((Nat.choose (2 * n) n : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (show n ≤ 2 * n by omega)).ne'
      dsimp only [a_n, A_n, B_n, f_n]; rw [hJ_ev, div_pow]; push_cast
      rw [show (4 : ℂ) ^ n = (2 : ℂ) ^ n * (2 : ℂ) ^ n by rw [← mul_pow]; norm_num]
      field_simp [hchoose_ne, hbin0, pow_ne_zero n (Complex.joukowskyOuterInv_ne_zero z), hsq0,
        pow_ne_zero n (two_ne_zero (α := ℂ))]
    have hA_b : ‖A_n - c₁‖ ≤ Cg / (n : ℝ) := hG n hnNg
    have hB_b : |B_n - c₂| ≤ Cs / (n : ℝ) := hS n hnNs
    have hB_norm : |B_n| ≤ c₂ + Cs := by
      have := abs_sub_abs_le_abs_sub B_n c₂
      have := div_le_self hCs0.le hn_ge1
      have : |c₂| = c₂ := abs_of_nonneg (by positivity); linarith
    have ha_diff : ‖a_n - c‖ ≤ (Cg * (c₂ + Cs) + ‖c₁‖ * Cs) / (n : ℝ) := by
      rw [show a_n - c = (A_n - c₁) * (B_n : ℂ) + c₁ * ((B_n - c₂ : ℝ) : ℂ) by
        dsimp only [a_n, c]; push_cast; ring]
      calc ‖(A_n - c₁) * (B_n : ℂ) + c₁ * ((B_n - c₂ : ℝ) : ℂ)‖
          ≤ ‖A_n - c₁‖ * ‖(B_n : ℂ)‖ + ‖c₁‖ * ‖((B_n - c₂ : ℝ) : ℂ)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (Cg / (n : ℝ)) * (c₂ + Cs) + ‖c₁‖ * (Cs / (n : ℝ)) := by
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; gcongr
        _ = (Cg * (c₂ + Cs) + ‖c₁‖ * Cs) / (n : ℝ) := by ring
    have ha_norm : ‖a_n‖ ≤ ‖c‖ + Cg * (c₂ + Cs) + ‖c₁‖ * Cs := by
      have := norm_sub_norm_le a_n c
      have := div_le_self (by positivity : 0 ≤ Cg * (c₂ + Cs) + ‖c₁‖ * Cs) hn_ge1; linarith
    have hf_b : ‖f_n - f_z‖ ≤ Cm / (n : ℝ) := hm n hnNm z hz
    have hc_eq : (2 : ℂ) ^ (α + β) / (Real.sqrt Real.pi : ℂ) = c := by
      dsimp only [c, c₁, c₂]; push_cast; rw [div_eq_mul_inv, one_div]
    rw [hP_rel, hc_eq, show a_n * f_n - c * f_z = a_n * (f_n - f_z) + (a_n - c) * f_z by ring]
    calc ‖a_n * (f_n - f_z) + (a_n - c) * f_z‖
        ≤ ‖a_n‖ * ‖f_n - f_z‖ + ‖a_n - c‖ * ‖f_z‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ (‖c‖ + Cg * (c₂ + Cs) + ‖c₁‖ * Cs) * (Cm / (n : ℝ)) +
            ((Cg * (c₂ + Cs) + ‖c₁‖ * Cs) / (n : ℝ)) * M := by
          gcongr; exact le_trans (hz_max hz) (le_max_right _ _)
      _ ≤ C / (n : ℝ) := by
          rw [show (‖c‖ + Cg * (c₂ + Cs) + ‖c₁‖ * Cs) * (Cm / (n : ℝ)) +
            ((Cg * (c₂ + Cs) + ‖c₁‖ * Cs) / (n : ℝ)) * M =
            ((Cg * (c₂ + Cs) + ‖c₁‖ * Cs) * M +
              (‖c‖ + Cg * (c₂ + Cs) + ‖c₁‖ * Cs) * Cm) / (n : ℝ) by ring]
          gcongr; dsimp only [C]; linarith

/-- Exterior Darboux–Szegő asymptotic for classical Jacobi polynomials on every compact
$K \subseteq \mathbb{C} \setminus [-1, 1]$. -/
theorem jacobiPoly_outer_asymptotic (α β : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ (Complex.ofReal '' Set.Icc (-1 : ℝ) 1)ᶜ) :
    TendstoUniformlyOn
      (fun n z ↦ (jacobiPoly ℂ α β n).eval z /
        ((Complex.joukowskyOuterInv z) ^ n / (Real.sqrt n : ℂ)))
      (fun z ↦ (2 : ℂ) ^ (α + β) / (Real.sqrt Real.pi : ℂ) * (jacobiOuterFactor α β z)⁻¹)
      atTop K := by
  obtain ⟨C, _, N₀, hrate⟩ := jacobiPoly_outer_asymptotic_rate α β hK hKU
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop N₀, eventually_div_nat_lt C hε] with n hn hlt z hz
  rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt (hrate n hn z hz) hlt

/-! ### Concrete witnesses at $\alpha = \beta = -1/2$, $z = 2$ -/

/-- Concrete exterior asymptotic witness for monic Chebyshev-type Jacobi polynomials
($\alpha = \beta = -1/2$) at $z = 2$. -/
theorem monicJacobiPoly_chebyshev_outer_witness :
    Tendsto (fun n : ℕ ↦ (monicJacobiPoly ℂ (-1 / 2) (-1 / 2) n).eval 2 /
      (((2 + Real.sqrt 3 : ℝ) : ℂ) / 2) ^ n) atTop (𝓝 1) := by
  have h2U : (2 : ℂ) ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := fun ⟨x, hx, h⟩ ↦ by
    linarith [Complex.ofReal_injective (by simpa using h : (x : ℂ) = ((2 : ℝ) : ℂ)), hx.2]
  simpa [Complex.joukowskyOuterInv_two, jacobiOuterFactor_chebyshev] using
    (tendstoUniformlyOn_monicJacobiPoly_div_outer (-1 / 2) (-1 / 2) isCompact_singleton
      (Set.singleton_subset_iff.mpr h2U)).tendsto_at (Set.mem_singleton (2 : ℂ))

/-- Concrete exterior asymptotic witness for classical Chebyshev-type Jacobi polynomials
($\alpha = \beta = -1/2$) at $z = 2$. -/
theorem jacobiPoly_chebyshev_outer_witness :
    Tendsto (fun n : ℕ ↦ (jacobiPoly ℂ (-1 / 2) (-1 / 2) n).eval 2 /
      (((2 + Real.sqrt 3 : ℝ) : ℂ) ^ n / (Real.sqrt n : ℂ)))
      atTop (𝓝 ((2 * (Real.sqrt Real.pi : ℂ))⁻¹)) := by
  have h2U : (2 : ℂ) ∉ Complex.ofReal '' Set.Icc (-1 : ℝ) 1 := fun ⟨x, hx, h⟩ ↦ by
    linarith [Complex.ofReal_injective (by simpa using h : (x : ℂ) = ((2 : ℝ) : ℂ)), hx.2]
  have ht := (jacobiPoly_outer_asymptotic (-1 / 2) (-1 / 2) isCompact_singleton
    (Set.singleton_subset_iff.mpr h2U)).tendsto_at (Set.mem_singleton (2 : ℂ))
  have hconst : (2 : ℂ) ^ ((-1 / 2 : ℂ) + (-1 / 2 : ℂ)) / (Real.sqrt Real.pi : ℂ) *
      (jacobiOuterFactor (-1 / 2) (-1 / 2) 2)⁻¹ = (2 * (Real.sqrt Real.pi : ℂ))⁻¹ := by
    rw [jacobiOuterFactor_chebyshev, inv_one, mul_one,
      show (-1 / 2 : ℂ) + (-1 / 2 : ℂ) = (-1 : ℂ) by ring, Complex.cpow_neg_one,
      div_eq_mul_inv, mul_inv]
  rwa [Complex.joukowskyOuterInv_two, hconst] at ht

end Polynomial
