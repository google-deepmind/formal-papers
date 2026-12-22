module

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Spherical Harmonic Addition Theorem, Coulomb Eigenvalues, and Modal $L^2$ Completeness

Proves the Legendre derivative and Bonnet three-term recurrences, the zonal Coulomb integral
$\int_{-1}^1 P_\ell(x) / \sqrt{2(1 - x)}\,dx = 2 / (2\ell + 1)$, the Legendre generating series
$\sum_{\ell=0}^\infty r^\ell P_\ell(x) = (1 - 2rx + r^2)^{-1/2}$ for $|r| < 1$ and $x \in [-1, 1]$,
the spherical harmonic addition theorem and its azimuthal Fourier projection, the unconditional 2D
surface and 1D modal Coulomb single-layer eigenfunction equations on $\mathbb{S}^2$ with eigenvalues
$2 / (2\ell + 1)$, and modal $L^2((-1, 1))$ completeness yielding an explicit `HilbertBasis` of
normalized associated Legendre functions for every order $m \in \mathbb{Z}$.

## Main declarations

* `Polynomial.one_sub_X_mul_derivative_legendre_add`, `Polynomial.legendre_three_term_recurrence`,
  `Polynomial.integral_legendre_div_sqrt_two_mul_one_sub`, `Polynomial.tsum_pow_mul_legendre`.
* `SphericalHarmonic.sphericalCos`, `SphericalHarmonic.legendre_sphericalCos`,
  `SphericalHarmonic.fourier_legendre_sphericalCos`, `SphericalHarmonic.coulombModalKernel`,
  `SphericalHarmonic.coulombSingleLayer_sphericalHarmonic`,
  `SphericalHarmonic.integral_coulombModalKernel_mul_sphericalHarmonic`,
  `SphericalHarmonic.integral_coulombModalKernel_mul_assocLegendre`.
* `SphericalHarmonic.assocLegendreOrthonormal`, `SphericalHarmonic.assocLegendreModeLp`,
  `SphericalHarmonic.ae_eq_zero_of_forall_integral_assocLegendre_eq_zero`,
  `SphericalHarmonic.assocLegendreHilbertBasis`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology ENNReal

namespace Polynomial

-- ## Legendre derivative identity, Bonnet recurrence, zonal Coulomb integral, and generating series

private lemma coeff_shiftedLegendre_step_add (n k : ℕ) :
    ((n + 1 : ℤ) - k) * (shiftedLegendre (n + 1)).coeff k =
      ((n + 1 : ℤ) + k) * (shiftedLegendre n).coeff k := by
  rw [coeff_shiftedLegendre, coeff_shiftedLegendre]
  by_cases hkn : k ≤ n
  · have h1 : (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
      apply Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))
      have hf3 : (n + 1 - k).factorial = (n + 1 - k) * (n - k).factorial := by
        rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
      calc (n + 1 - k) * (n + 1).choose k * (k.factorial * (n - k).factorial)
          = (n + 1).choose k * k.factorial * (n + 1 - k).factorial := by rw [hf3]; ring
        _ = (n + 1).factorial := Nat.choose_mul_factorial_mul_factorial (by omega)
        _ = (n + 1) * n.choose k * (k.factorial * (n - k).factorial) := by
            rw [Nat.factorial_succ, ← Nat.choose_mul_factorial_mul_factorial hkn]; ring
    have h2 : (n + 1) * (n + 1 + k).choose (n + 1) = (n + 1 + k) * (n + k).choose n := by
      rw [mul_comm (n + 1)]; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.add_one_mul_choose_eq (n + k) n).symm
    have hZ := congr_arg (Nat.cast : ℕ → ℤ) (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) <| by
      calc (n + 1) * ((n + 1 - k) * ((n + 1).choose k * (n + 1 + k).choose (n + 1)))
          = ((n + 1 - k) * (n + 1).choose k) * ((n + 1) * (n + 1 + k).choose (n + 1)) := by ring
        _ = (n + 1) * ((n + 1 + k) * (n.choose k * (n + k).choose n)) := by rw [h1, h2]; ring)
    push_cast [show k ≤ n + 1 by omega] at hZ; linear_combination (-1 : ℤ) ^ k * hZ
  · rcases eq_or_lt_of_le (show n + 1 ≤ k by omega) with rfl | hlt
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (show n < k by omega)]; simp
private lemma X_mul_derivative_shiftedLegendre_add (n : ℕ) :
    X * (derivative (shiftedLegendre (n + 1)) + derivative (shiftedLegendre n)) =
      C ((n + 1 : ℕ) : ℤ) * (shiftedLegendre (n + 1) - shiftedLegendre n) := by
  ext k; rw [← pow_one (X : ℤ[X]), coeff_X_pow_mul', coeff_C_mul, coeff_sub]
  have hstep := coeff_shiftedLegendre_step_add n k
  rcases k with _ | k
  · simp only [Nat.cast_zero, sub_zero, add_zero] at hstep
    simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    linear_combination -hstep
  · simp only [show 1 ≤ k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, coeff_add, coeff_derivative]
    push_cast at hstep ⊢; linear_combination -hstep

/-- First-order Legendre derivative relation
$(1 - X)(P_{n+1}' + P_n') = (n + 1)(P_n - P_{n+1})$. -/
theorem one_sub_X_mul_derivative_legendre_add (n : ℕ) :
    (1 - X) * (derivative (legendre (n + 1)) + derivative (legendre n)) =
      C ((n : ℝ) + 1) * (legendre n - legendre (n + 1)) := by
  set q : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)
  have hq : derivative q = C (-1 / 2 : ℝ) := by
    rw [derivative_C_mul, derivative_sub, derivative_one, derivative_X]; simp [neg_div]
  have hd (m : ℕ) (t : ℝ) : aeval ((1 - t) / 2) (derivative (shiftedLegendre m)) =
      -2 * (derivative (legendre m)).eval t := by
    have ht := congr_arg (eval t) (show derivative (legendre m) =
        C (-1 / 2 : ℝ) * (derivative ((shiftedLegendre m).map (algebraMap ℤ ℝ))).comp q by
      rw [legendre_def, derivative_comp, hq])
    rw [eval_mul, eval_C, eval_comp, show q.eval t = (1 - t) / 2 by simp [q]; ring,
      derivative_map, ← eval₂_eq_eval_map, ← aeval_def] at ht; linarith
  refine Polynomial.funext fun t ↦ ?_
  have h := congr_arg (aeval ((1 - t) / 2)) (X_mul_derivative_shiftedLegendre_add n)
  simp only [map_mul, map_add, map_sub, map_one, map_natCast, aeval_X, Nat.cast_add, Nat.cast_one]
    at h
  rw [← legendre_eval (n + 1) t, ← legendre_eval n t, hd (n + 1) t, hd n t] at h
  simp only [eval_mul, eval_sub, eval_add, eval_one, eval_X, eval_C]; linear_combination -h
private lemma one_add_X_mul_derivative_legendre_sub (n : ℕ) :
    (1 + X) * (derivative (legendre (n + 1)) - derivative (legendre n)) =
      C ((n : ℝ) + 1) * (legendre n + legendre (n + 1)) := by
  refine Polynomial.funext fun t ↦ ?_
  have h := congr_arg (eval (-t)) (one_sub_X_mul_derivative_legendre_add n)
  have hd_neg (m : ℕ) : (derivative (legendre m)).eval (-t) =
      (-1 : ℝ) ^ (m + 1) * (derivative (legendre m)).eval t := by
    simpa [Function.iterate_one, eval_comp] using
      congr_arg (eval t) (iterate_derivative_legendre_comp_neg m 1)
  simp only [eval_mul, eval_sub, eval_add, eval_one, eval_X, eval_C,
    legendre_eval_neg, hd_neg, pow_succ] at h ⊢
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-1 : ℝ) ^ n * h +
    (((n : ℝ) + 1) * ((legendre n).eval t + (legendre (n + 1)).eval t) -
      (1 + t) * ((derivative (legendre (n + 1))).eval t - (derivative (legendre n)).eval t)) * hsign
/-- Bonnet's three-term recurrence:
$(n + 2) P_{n+2} - (2n + 3) X P_{n+1} + (n + 1) P_n = 0$. -/
theorem legendre_three_term_recurrence (n : ℕ) :
    C ((n : ℝ) + 2) * legendre (n + 2) - C (2 * (n : ℝ) + 3) * X * legendre (n + 1) +
      C ((n : ℝ) + 1) * legendre n = 0 := by
  refine Polynomial.funext fun t ↦ ?_
  have h1a := congr_arg (eval t) (one_sub_X_mul_derivative_legendre_add n)
  have h1b := congr_arg (eval t) (one_add_X_mul_derivative_legendre_sub n)
  have h2a := congr_arg (eval t) (one_sub_X_mul_derivative_legendre_add (n + 1))
  have h2b := congr_arg (eval t) (one_add_X_mul_derivative_legendre_sub (n + 1))
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_X, eval_C, eval_zero,
    Nat.cast_add, Nat.cast_one] at h1a h1b h2a h2b ⊢
  linear_combination -((1 + t) * h1a + (1 - t) * h1b - (1 + t) * h2a + (1 - t) * h2b) / 2
/-- Zonal Coulomb integral in quadratic form:
$\int_0^1 P_\ell(1 - 2t^2)\,dt = \frac{1}{2\ell + 1}$. -/
theorem integral_legendre_one_sub_two_sq (ℓ : ℕ) :
    ∫ t in (0 : ℝ)..1, (legendre ℓ).eval (1 - 2 * t ^ 2) = 1 / (2 * (ℓ : ℝ) + 1) := by
  rw [eq_div_iff (by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0), mul_comm]
  induction ℓ with
  | zero => simp
  | succ n ih =>
    let F (t : ℝ) : ℝ :=
      t * ((legendre (n + 1)).eval (1 - 2 * t ^ 2) + (legendre n).eval (1 - 2 * t ^ 2))
    have hF_deriv (t : ℝ) : HasDerivAt F
        ((2 * (n : ℝ) + 3) * (legendre (n + 1)).eval (1 - 2 * t ^ 2) -
          (2 * (n : ℝ) + 1) * (legendre n).eval (1 - 2 * t ^ 2)) t := by
      have hq : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s ^ 2) (-4 * t) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 2)).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
      refine ((hasDerivAt_id t).mul (((legendre (n + 1)).hasDerivAt _).comp t hq
          |>.add (((legendre n).hasDerivAt _).comp t hq))).congr_deriv ?_
      have hrel := congr_arg (eval (1 - 2 * t ^ 2)) (one_sub_X_mul_derivative_legendre_add n)
      simp only [eval_mul, eval_sub, eval_add, eval_one, eval_X, eval_C] at hrel
      dsimp only [Pi.add_apply, Function.comp_apply, id_eq]; linear_combination -2 * hrel
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun t _ ↦ hF_deriv t) ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable 0 1)
    rw [show F 1 = 0 by dsimp only [F]; rw [show (1 : ℝ) - 2 * 1 ^ 2 = -1 by ring,
          legendre_eval_neg_one, legendre_eval_neg_one, pow_succ]; ring,
      show F 0 = 0 by simp [F], sub_self, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih] at hftc
    push_cast; linarith

private lemma quadSub_image_Ioo :
    (fun t : ℝ ↦ 1 - 2 * t ^ 2) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 1 := by
  ext x; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨Real.sqrt ((1 - x) / 2), ⟨Real.sqrt_pos.mpr (by linarith),
      (Real.sqrt_lt' (by positivity)).mpr (by norm_num; linarith)⟩, ?_⟩
    dsimp only; rw [Real.sq_sqrt (by linarith)]; ring
private lemma quadSub_hasDerivWithinAt :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ 1 - 2 * s ^ 2) (-4 * t) (Set.Ioo 0 1) t := fun t _ ↦
  (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).const_mul 2)).congr_deriv
    (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)).hasDerivWithinAt
private lemma quadSub_integrand_eq (ℓ : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |-4 * t| • ((legendre ℓ).eval (1 - 2 * t ^ 2) / Real.sqrt (2 * (1 - (1 - 2 * t ^ 2)))) =
      2 * (legendre ℓ).eval (1 - 2 * t ^ 2) := by
  rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos ht.1,
    show 2 * (1 - (1 - 2 * t ^ 2)) = (2 * t) ^ 2 by ring, Real.sqrt_sq (by linarith [ht.1])]
  field_simp [ht.1.ne']; ring
/-- Integrability of $x \mapsto P_\ell(x) / \sqrt{2(1 - x)}$ on $[-1, 1]$. -/
theorem intervalIntegrable_legendre_div_sqrt_two_mul_one_sub (ℓ : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ (legendre ℓ).eval x / Real.sqrt (2 * (1 - x)))
      volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← quadSub_image_Ioo, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      quadSub_hasDerivWithinAt (fun _ ht₁ _ ht₂ h ↦ by nlinarith [ht₁.1, ht₂.1])]
  exact ((by fun_prop : Continuous fun t : ℝ ↦ 2 * (legendre ℓ).eval (1 - 2 * t ^ 2)).continuousOn
    |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun t ht ↦ (quadSub_integrand_eq ℓ ht).symm) measurableSet_Ioo
/-- Exact zonal Coulomb integral:
$\int_{-1}^1 \frac{P_\ell(x)}{\sqrt{2(1 - x)}}\,dx = \frac{2}{2\ell + 1}$. -/
theorem integral_legendre_div_sqrt_two_mul_one_sub (ℓ : ℕ) :
    ∫ x in (-1 : ℝ)..1, (legendre ℓ).eval x / Real.sqrt (2 * (1 - x)) =
      2 / (2 * (ℓ : ℝ) + 1) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo,
    ← quadSub_image_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      quadSub_hasDerivWithinAt (fun _ ht₁ _ ht₂ h ↦ by nlinarith [ht₁.1, ht₂.1]),
    setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ quadSub_integrand_eq ℓ ht),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_legendre_one_sub_two_sq]; ring
/-- Absolute summability of $\sum_{\ell=0}^\infty r^\ell P_\ell(x)$ for $|r| < 1$,
$x \in [-1, 1]$. -/
theorem summable_pow_mul_legendre {r x : ℝ} (hr : |r| < 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable fun ℓ : ℕ ↦ r ^ ℓ * (legendre ℓ).eval x :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg r) hr) fun ℓ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left (abs_legendre_eval_le_one ℓ hx) (by positivity)).trans_eq
      (mul_one _)
private lemma summable_nat_mul_pow_of_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * ρ ^ n :=
  ((summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])).add
    (summable_geometric_of_lt_one hρ0 hρ1)).congr fun n ↦ by simpa [pow_one] using by ring
private lemma summable_deriv_legendre_gen {r x : ℝ} (hr : |r| < 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n * (legendre (n + 1)).eval x :=
  Summable.of_norm_bounded (summable_nat_mul_pow_of_lt_one (abs_nonneg r) hr) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1),
      abs_pow]
    exact (mul_le_mul_of_nonneg_left (abs_legendre_eval_le_one (n + 1) hx) (by positivity)).trans_eq
      (mul_one _)
private lemma hasDerivAt_tsum_pow_mul_legendre {r x : ℝ} (hr : |r| < 1)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ ∑' ℓ : ℕ, s ^ ℓ * (legendre ℓ).eval x)
      (∑' n : ℕ, ((n : ℝ) + 1) * r ^ n * (legendre (n + 1)).eval x) r := by
  obtain ⟨ρ, hrρ, hρ1⟩ := exists_between hr; have hρ0 : 0 < ρ := (abs_nonneg r).trans_lt hrρ
  refine (hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-ρ) ρ)
    (g := fun ℓ (s : ℝ) ↦ s ^ ℓ * (legendre ℓ).eval x)
    (g' := fun ℓ (s : ℝ) ↦ (ℓ : ℝ) * s ^ (ℓ - 1) * (legendre ℓ).eval x)
    (u := fun ℓ : ℕ ↦ (ℓ : ℝ) * ρ ^ (ℓ - 1)) (y₀ := (0 : ℝ))
    ((summable_nat_add_iff 1).mp <| by
      simpa [Nat.add_sub_cancel] using summable_nat_mul_pow_of_lt_one hρ0.le hρ1)
    isOpen_Ioo isPreconnected_Ioo (fun ℓ s _ ↦ (hasDerivAt_pow ℓ s).mul_const _)
    (fun ℓ s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg ℓ), abs_pow]
      have h1 := pow_le_pow_left₀ (abs_nonneg s) (abs_lt.mpr hs).le (ℓ - 1)
      have := mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg ℓ))
        (abs_legendre_eval_le_one ℓ hx) (abs_nonneg _) (by positivity)
      linarith)
    ⟨neg_lt_zero.mpr hρ0, hρ0⟩
    (by simpa using summable_pow_mul_legendre (r := 0) (by simp) hx) (abs_lt.mp hrρ)).congr_deriv ?_
  have hsum : Summable fun ℓ : ℕ ↦ (ℓ : ℝ) * r ^ (ℓ - 1) * (legendre ℓ).eval x :=
    (summable_nat_add_iff 1).mp <| by
      simpa [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using summable_deriv_legendre_gen hr hx
  rw [hsum.tsum_eq_zero_add]; simp [Nat.cast_add, Nat.cast_one]

/-- Legendre generating series for $|r| < 1$ and $x \in [-1, 1]$:
$\sum_{\ell=0}^\infty r^\ell P_\ell(x) = (1 - 2rx + r^2)^{-1/2}$. -/
theorem tsum_pow_mul_legendre {r x : ℝ} (hr : |r| < 1) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑' ℓ : ℕ, r ^ ℓ * (legendre ℓ).eval x = (Real.sqrt (1 - 2 * r * x + r ^ 2))⁻¹ := by
  let P (n : ℕ) : ℝ := (legendre n).eval x
  let f (s : ℝ) : ℝ := ∑' ℓ : ℕ, s ^ ℓ * P ℓ
  let g (s : ℝ) : ℝ := Real.sqrt (1 - 2 * s * x + s ^ 2) * f s
  have hg_deriv (s : ℝ) (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : HasDerivAt g 0 s := by
    have habs : |s| < 1 := abs_lt.mpr hs
    have hpos : 0 < 1 - 2 * s * x + s ^ 2 := by
      have hsx : s * x ≤ |s| := (le_abs_self _).trans <| by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg s)).trans_eq
          (mul_one _)
      nlinarith [sq_abs s, sq_pos_of_pos (show 0 < 1 - |s| by linarith)]
    have hsq_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - 2 * t * x + t ^ 2))
        ((s - x) / Real.sqrt (1 - 2 * s * x + s ^ 2)) s := by
      have hq : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t * x + t ^ 2) (2 * (s - x)) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub (((hasDerivAt_id s).const_mul 2).mul_const x)).add
          (hasDerivAt_pow 2 s)).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring)
      exact (hq.sqrt hpos.ne').congr_deriv (by field_simp [(Real.sqrt_pos.mpr hpos).ne'])
    refine (hsq_deriv.mul (hasDerivAt_tsum_pow_mul_legendre habs hx)).congr_deriv ?_
    set f' : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * s ^ n * P (n + 1)
    have hode : (s - x) * f s + (1 - 2 * s * x + s ^ 2) * f' = 0 := by
      have hf0 := (summable_pow_mul_legendre habs hx).hasSum
      have hf1 := (summable_deriv_legendre_gen habs hx).hasSum
      have h1 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 2) * s ^ (n + 1) * P (n + 2)) (f' - x) := by
        simpa [f', P, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          (hasSum_nat_add_iff' 1).mpr hf1
      have h2 : HasSum (fun n : ℕ ↦ (-x) * (s ^ (n + 1) * P (n + 1))) ((-x) * (f s - 1)) := by
        simpa [f, P] using ((hasSum_nat_add_iff' 1).mpr hf0).mul_left (-x)
      have h3 : HasSum (fun n : ℕ ↦ (-2 * x) * (((n : ℝ) + 1) * s ^ (n + 1) * P (n + 1)))
          ((-2 * s * x) * f') := by
        simpa [f', P, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hf1.mul_left (-2 * s * x)
      have h4 : HasSum (fun n : ℕ ↦ s ^ (n + 1) * P n) (s * f s) := by
        simpa [f, P, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hf0.mul_left s
      have h5 : HasSum (fun n : ℕ ↦ (n : ℝ) * s ^ (n + 1) * P n) (s ^ 2 * f') :=
        (hasSum_nat_add_iff' 1).mp <| by
          simpa [f', P] using (hf1.mul_left (s ^ 2)).congr_fun fun n ↦
            show ((n + 1 : ℕ) : ℝ) * s ^ (n + 1 + 1) * P (n + 1) =
                s ^ 2 * (((n : ℝ) + 1) * s ^ n * (legendre (n + 1)).eval x) by
              dsimp only [P]; rw [Nat.cast_add, Nat.cast_one]; ring
      have hsum := (((h1.add h2).add h3).add h4).add h5
      rw [show (fun n : ℕ ↦ ((n : ℝ) + 2) * s ^ (n + 1) * P (n + 2) +
            (-x) * (s ^ (n + 1) * P (n + 1)) +
            (-2 * x) * (((n : ℝ) + 1) * s ^ (n + 1) * P (n + 1)) +
            s ^ (n + 1) * P n + (n : ℝ) * s ^ (n + 1) * P n) = 0 by
          ext n; have hrec := congr_arg (eval x) (legendre_three_term_recurrence n)
          simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] at hrec
          dsimp only [P, Pi.zero_apply]; linear_combination s ^ (n + 1) * hrec] at hsum
      linear_combination hsum.unique hasSum_zero
    rw [div_mul_eq_mul_div, show Real.sqrt (1 - 2 * s * x + s ^ 2) * f' =
        ((1 - 2 * s * x + s ^ 2) * f') / Real.sqrt (1 - 2 * s * x + s ^ 2) by
      rw [eq_div_iff (Real.sqrt_pos.mpr hpos).ne', mul_comm _ (Real.sqrt _), ← mul_assoc,
        Real.mul_self_sqrt hpos.le], ← add_div, hode, zero_div]
  have hconst : g r = g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hg_deriv s hs).deriv) (abs_lt.mp hr) (by norm_num)
  have h0 : f 0 = 1 := by
    rw [show f 0 = ∑' ℓ : ℕ, (0 : ℝ) ^ ℓ * P ℓ from rfl,
      (summable_pow_mul_legendre (by simp) hx).tsum_eq_zero_add]; simp
  rw [show g 0 = 1 by simp [g, h0]] at hconst; exact eq_inv_of_mul_eq_one_right hconst

end Polynomial

namespace SphericalHarmonic

-- ## Spherical cosine and spherical harmonic addition theorem

/-- Cosine of the geodesic angle between spherical directions $(\theta, \phi)$ and
$(\theta', \phi')$: $\cos\gamma = \cos\phi\cos\phi' + \sin\phi\sin\phi'\cos(\theta - \theta')$. -/
def sphericalCos (θ φ θ' φ' : ℝ) : ℝ :=
  Real.cos φ * Real.cos φ' + Real.sin φ * Real.sin φ' * Real.cos (θ - θ')
lemma sphericalCos_def (θ φ θ' φ' : ℝ) : sphericalCos θ φ θ' φ' =
    Real.cos φ * Real.cos φ' + Real.sin φ * Real.sin φ' * Real.cos (θ - θ') := rfl
/-- Symmetry of `SphericalHarmonic.sphericalCos` under swapping the two directions. -/
theorem sphericalCos_comm (θ φ θ' φ' : ℝ) : sphericalCos θ φ θ' φ' = sphericalCos θ' φ' θ φ := by
  rw [sphericalCos_def, sphericalCos_def, ← Real.cos_neg (θ - θ'), neg_sub]; ring
/-- Diagonal evaluation `sphericalCos θ φ θ φ = 1`. -/
@[simp, grind =] theorem sphericalCos_self (θ φ : ℝ) : sphericalCos θ φ θ φ = 1 := by
  rw [sphericalCos_def, sub_self, Real.cos_zero, mul_one, ← sq, ← sq,
    add_comm (Real.cos φ ^ 2), Real.sin_sq_add_cos_sq]
/-- Chord-length identity on the unit sphere:
$2(1 - \cos\gamma) = (\sin\phi\cos\theta - \sin\phi'\cos\theta')^2 +
(\sin\phi\sin\theta - \sin\phi'\sin\theta')^2 + (\cos\phi - \cos\phi')^2$. -/
theorem two_mul_one_sub_sphericalCos_eq (θ φ θ' φ' : ℝ) :
    2 * (1 - sphericalCos θ φ θ' φ') =
      (Real.sin φ * Real.cos θ - Real.sin φ' * Real.cos θ') ^ 2 +
      (Real.sin φ * Real.sin θ - Real.sin φ' * Real.sin θ') ^ 2 +
      (Real.cos φ - Real.cos φ') ^ 2 := by
  rw [sphericalCos_def, Real.cos_sub]
  linear_combination -(Real.sin_sq_add_cos_sq φ) - (Real.sin_sq_add_cos_sq φ') -
    Real.sin φ ^ 2 * (Real.sin_sq_add_cos_sq θ) - Real.sin φ' ^ 2 * (Real.sin_sq_add_cos_sq θ')
/-- Nonnegativity of the squared chord length $2(1 - \cos\gamma)$. -/
theorem two_mul_one_sub_sphericalCos_nonneg (θ φ θ' φ' : ℝ) :
    0 ≤ 2 * (1 - sphericalCos θ φ θ' φ') := by rw [two_mul_one_sub_sphericalCos_eq]; positivity
/-- Every spherical cosine lies in `[-1, 1]`. -/
theorem sphericalCos_mem_Icc (θ φ θ' φ' : ℝ) : sphericalCos θ φ θ' φ' ∈ Set.Icc (-1 : ℝ) 1 := by
  have h1 := two_mul_one_sub_sphericalCos_nonneg θ φ θ' φ'
  have h2 : 0 ≤ 2 * (1 + sphericalCos θ φ θ' φ') := by
    rw [show 2 * (1 + sphericalCos θ φ θ' φ') =
        (Real.sin φ * Real.cos θ + Real.sin φ' * Real.cos θ') ^ 2 +
        (Real.sin φ * Real.sin θ + Real.sin φ' * Real.sin θ') ^ 2 +
        (Real.cos φ + Real.cos φ') ^ 2 by
      rw [sphericalCos_def, Real.cos_sub]
      linear_combination -(Real.sin_sq_add_cos_sq φ) - (Real.sin_sq_add_cos_sq φ') -
        Real.sin φ ^ 2 * (Real.sin_sq_add_cos_sq θ) -
        Real.sin φ' ^ 2 * (Real.sin_sq_add_cos_sq θ')]; positivity
  exact ⟨by linarith, by linarith⟩
/-- Uniform bound `|sphericalCos θ φ θ' φ'| ≤ 1`. -/
theorem abs_sphericalCos_le_one (θ φ θ' φ' : ℝ) : |sphericalCos θ φ θ' φ'| ≤ 1 :=
  abs_le.mpr (sphericalCos_mem_Icc θ φ θ' φ')
/-- Strictly positive lower bound $1 - \cos\gamma \ge 1 - \cos(\phi - \phi')$ on $[0, \pi]^2$. -/
theorem one_sub_cos_sub_le_one_sub_sphericalCos (θ θ' : ℝ) {φ φ' : ℝ}
    (hφ : φ ∈ Set.Icc 0 π) (hφ' : φ' ∈ Set.Icc 0 π) :
    1 - Real.cos (φ - φ') ≤ 1 - sphericalCos θ φ θ' φ' := by
  rw [sphericalCos_def, Real.cos_sub]
  nlinarith [mul_nonneg (Real.sin_nonneg_of_mem_Icc hφ) (Real.sin_nonneg_of_mem_Icc hφ'),
    Real.cos_le_one (θ - θ')]

private def harmonicPoly (ℓ : ℕ) (m : ℤ) (r : ℝ × ℝ × ℝ) : ℂ :=
  if |m| ≤ (ℓ : ℤ) then
    let pv := ((Polynomial.derivative^[m.natAbs]) (Polynomial.legendre ℓ)).eval r.2.2
    if 0 ≤ m then (((-1 : ℝ) ^ m.natAbs * normFactor ℓ m * pv : ℝ) : ℂ) *
      ((r.1 : ℂ) + Complex.I * (r.2.1 : ℂ)) ^ m.natAbs
    else ((normFactor ℓ (m.natAbs : ℤ) * pv : ℝ) : ℂ) *
      ((r.1 : ℂ) - Complex.I * (r.2.1 : ℂ)) ^ m.natAbs
  else 0
private lemma harmonicPoly_eq_zero_of_abs_gt {ℓ : ℕ} {m : ℤ} (hm : (ℓ : ℤ) < |m|) (r : ℝ × ℝ × ℝ) :
    harmonicPoly ℓ m r = 0 := by simp only [harmonicPoly, not_le_of_gt hm, ↓reduceIte]
private lemma harmonicPoly_natCast (ℓ k : ℕ) (r : ℝ × ℝ × ℝ) :
    harmonicPoly ℓ (k : ℤ) r = (((-1 : ℝ) ^ k * normFactor ℓ (k : ℤ) *
      ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval r.2.2 : ℝ) : ℂ) *
      ((r.1 : ℂ) + Complex.I * (r.2.1 : ℂ)) ^ k := by
  rw [harmonicPoly]; split_ifs with hk h0
  · simp [Int.natAbs_natCast]
  · exact absurd (Int.natCast_nonneg k) h0
  · rw [normFactor_eq_zero_of_gt (by simp at hk; omega)]; simp
private lemma harmonicPoly_neg (ℓ : ℕ) (m : ℤ) (r : ℝ × ℝ × ℝ) :
    harmonicPoly ℓ (-m) r = (-1 : ℂ) ^ m * star (harmonicPoly ℓ m r) := by
  have hpos_case (k : ℕ) : harmonicPoly ℓ (-((k + 1 : ℕ) : ℤ)) r =
      (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) * star (harmonicPoly ℓ ((k + 1 : ℕ) : ℤ) r) := by
    by_cases hm : |((k + 1 : ℕ) : ℤ)| ≤ (ℓ : ℤ)
    · have hm' : |-((k + 1 : ℕ) : ℤ)| ≤ (ℓ : ℤ) := by rwa [abs_neg]
      simp only [harmonicPoly, hm, hm', Int.natCast_nonneg,
        show ¬(0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) by omega, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast,
        star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, map_add, map_mul,
        Complex.conj_I, neg_mul, zpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_one, map_neg, map_one]
      have hsq : (-1 : ℂ) ^ (k + 1) * (-1 : ℂ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination (normFactor ℓ ((k + 1 : ℕ) : ℤ) : ℂ) *
        ((((Polynomial.derivative^[k + 1]) (Polynomial.legendre ℓ)).eval r.2.2 : ℝ) : ℂ) *
        ((r.1 : ℂ) + -(Complex.I * (r.2.1 : ℂ))) ^ (k + 1) * hsq.symm
    · have hm' : ¬|-((k + 1 : ℕ) : ℤ)| ≤ (ℓ : ℤ) := by rwa [abs_neg]
      rw [harmonicPoly, harmonicPoly, ite_eq_right hm', ite_eq_right hm]; simp
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
    have h := congr_arg (fun z : ℂ ↦ (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * star z) (hpos_case k)
    have hsq : (-1 : ℂ) ^ (-((k + 1 : ℕ) : ℤ)) * (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
    simp only [star_mul', star_star, star_zpow₀, star_neg, star_one, ← mul_assoc, hsq, one_mul] at h
    simpa only [neg_neg] using h.symm
  · simp [harmonicPoly]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨m.toNat - 1, by omega⟩; exact hpos_case k
private lemma harmonicPoly_zero_right (ℓ : ℕ) (r : ℝ × ℝ × ℝ) : harmonicPoly ℓ 0 r =
    ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) * (Polynomial.legendre ℓ).eval r.2.2 : ℝ) : ℂ) := by
  simpa [normFactor_zero_right] using harmonicPoly_natCast ℓ 0 r
private lemma harmonicPoly_northPole (ℓ : ℕ) (m : ℤ) : harmonicPoly ℓ m (0, 0, 1) =
    if m = 0 then ((Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; rw [ite_eq_left rfl, harmonicPoly_zero_right, Polynomial.legendre_eval_one, mul_one]
  · simp only [hm, ↓reduceIte, harmonicPoly]
    split_ifs <;> simp [zero_pow (Int.natAbs_ne_zero.mpr hm)]
private lemma harmonicPoly_sphere (ℓ : ℕ) (m : ℤ) (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    harmonicPoly ℓ m (Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ) =
      sphericalHarmonic ℓ m θ φ := by
  have hnat (k : ℕ) : harmonicPoly ℓ (k : ℤ)
      (Real.sin φ * Real.cos θ, Real.sin φ * Real.sin θ, Real.cos φ) =
      sphericalHarmonic ℓ (k : ℤ) θ φ := by
    have hexp : (((Real.sin φ * Real.cos θ : ℝ) : ℂ) +
          Complex.I * ((Real.sin φ * Real.sin θ : ℝ) : ℂ)) ^ k =
        ((Real.sin φ ^ k : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      rw [show ((Real.sin φ * Real.cos θ : ℝ) : ℂ) +
            Complex.I * ((Real.sin φ * Real.sin θ : ℝ) : ℂ) =
          (Real.sin φ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) by
            rw [Complex.exp_mul_I]; push_cast; ring, mul_pow, ← Complex.exp_natCast_mul]
      push_cast; congr 2; ring
    rw [harmonicPoly_natCast, hexp, sphericalHarmonic_def, Real.assocLegendre_cos ℓ (k : ℤ) hφ]
    simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast, Int.cast_natCast]; push_cast; ring
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm; exact hnat k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
    rw [harmonicPoly_neg, hnat (k + 1)]
    have hconj := congr_arg star (star_sphericalHarmonic_neg ℓ ((k + 1 : ℕ) : ℤ) θ φ)
    simp only [star_star, star_mul', star_zpow₀, star_neg, star_one] at hconj; rw [hconj]
private def rotY (α : ℝ) (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (r.1 * Real.cos α - r.2.2 * Real.sin α, r.2.1, r.1 * Real.sin α + r.2.2 * Real.cos α)
private def rotYCoeff (ℓ : ℕ) (m : ℤ) : ℝ :=
  if -(ℓ : ℤ) ≤ m ∧ m < (ℓ : ℤ) then
    Real.sqrt (((ℓ : ℝ) - (m : ℝ)) * ((ℓ : ℝ) + (m : ℝ) + 1)) / 2 else 0
private lemma rotYCoeff_neg_sub_one (ℓ : ℕ) (m : ℤ) : rotYCoeff ℓ (-m - 1) = rotYCoeff ℓ m := by
  rw [rotYCoeff, rotYCoeff]
  have hiff : (-(ℓ : ℤ) ≤ -m - 1 ∧ -m - 1 < (ℓ : ℤ)) ↔ (-(ℓ : ℤ) ≤ m ∧ m < (ℓ : ℤ)) := by omega
  simp only [hiff]; split_ifs <;> [ (congr 2; push_cast; ring); rfl]
private lemma hasDerivAt_harmonicPoly_rotY_natCast (ℓ k : ℕ) {r : ℝ × ℝ × ℝ}
    (hr : r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2 = 1) (α : ℝ) :
    HasDerivAt (fun t ↦ harmonicPoly ℓ (k : ℤ) (rotY t r))
      ((rotYCoeff ℓ ((k : ℤ) - 1) : ℂ) * harmonicPoly ℓ ((k : ℤ) - 1) (rotY α r) -
        (rotYCoeff ℓ (k : ℤ) : ℂ) * harmonicPoly ℓ ((k : ℤ) + 1) (rotY α r)) α := by
  set p := rotY α r; set x := p.1; set y := p.2.1; set z := p.2.2
  let P (j : ℕ) : ℂ := (((Polynomial.derivative^[j]) (Polynomial.legendre ℓ)).eval z : ℝ)
  have hunit : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    dsimp only [x, y, z, p, rotY]
    linear_combination (r.1 ^ 2 + r.2.2 ^ 2) * Real.sin_sq_add_cos_sq α + hr
  have hx_d : HasDerivAt (fun t ↦ (rotY t r).1) (-z) α :=
    (((Real.hasDerivAt_cos α).const_mul r.1).sub
      ((Real.hasDerivAt_sin α).const_mul r.2.2)).congr_deriv (by dsimp only [z, p, rotY]; ring)
  have hz_d : HasDerivAt (fun t ↦ (rotY t r).2.2) x α :=
    (((Real.hasDerivAt_sin α).const_mul r.1).add
      ((Real.hasDerivAt_cos α).const_mul r.2.2)).congr_deriv (by dsimp only [x, p, rotY]; ring)
  have hpow_d : HasDerivAt (fun t ↦ (((rotY t r).1 : ℂ) + Complex.I * ((rotY t r).2.1 : ℂ)) ^ k)
      ((k : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (k - 1) * (-(z : ℂ))) α :=
    (hasDerivAt_pow k _).comp α
      (by simpa [rotY] using (hx_d.ofReal_comp).add_const (Complex.I * (r.2.1 : ℂ)))
  have hpoly_d : HasDerivAt (fun t ↦ ((((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval
      (rotY t r).2.2 : ℝ) : ℂ)) (P (k + 1) * (x : ℂ)) α := by
    have hp := (((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).hasDerivAt z).comp α hz_d
    rw [← Function.iterate_succ_apply' Polynomial.derivative k] at hp
    simpa only [Function.comp_apply, P, Complex.ofReal_mul] using hp.ofReal_comp
  rw [show (fun t ↦ harmonicPoly ℓ (k : ℤ) (rotY t r)) =
      fun t ↦ (((-1 : ℝ) ^ k * normFactor ℓ (k : ℤ) : ℝ) : ℂ) *
        (((((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval (rotY t r).2.2 : ℝ) : ℂ) *
          (((rotY t r).1 : ℂ) + Complex.I * ((rotY t r).2.1 : ℂ)) ^ k) by
    ext t; rw [harmonicPoly_natCast]; push_cast; ring]
  refine ((hpoly_d.mul hpow_d).const_mul _).congr_deriv ?_
  by_cases hkl : k ≤ ℓ
  · set ζ : ℂ := (x : ℂ) + Complex.I * (y : ℂ); set ζb : ℂ := (x : ℂ) - Complex.I * (y : ℂ)
    have hx_split : (x : ℂ) = (ζ + ζb) / 2 := by dsimp only [ζ, ζb]; ring
    have hzzb : ζ * ζb = ((1 - z ^ 2 : ℝ) : ℂ) := by
      have hxy : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = ((1 - z ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast (show x ^ 2 + y ^ 2 = 1 - z ^ 2 by linarith)
      dsimp only [ζ, ζb]; linear_combination hxy - (y : ℂ) ^ 2 * Complex.I_sq
    have hup : (((-1 : ℝ) ^ k * normFactor ℓ (k : ℤ) : ℝ) : ℂ) * (P (k + 1) * (ζ ^ (k + 1) / 2)) =
        -((rotYCoeff ℓ (k : ℤ) : ℂ) * harmonicPoly ℓ ((k : ℤ) + 1) p) := by
      rw [show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, harmonicPoly_natCast]
      rcases eq_or_lt_of_le hkl with rfl | hlt
      · have hzero := Polynomial.iterate_derivative_eq_zero (p := Polynomial.legendre k)
          (x := k + 1) (by rw [Polynomial.natDegree_legendre]; exact Nat.lt_succ_self _)
        rw [show rotYCoeff k (k : ℤ) = 0 by simp [rotYCoeff],
          normFactor_eq_zero_of_gt (Nat.cast_lt.mpr (Nat.lt_succ_self _))]; simp [P, hzero]
      · have hlad := normFactor_ladder (n := ℓ) (m := (k : ℤ)) (by omega) (by omega)
        rw [show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl] at hlad
        rw [rotYCoeff, ite_eq_left (by omega), hlad, pow_succ (-1 : ℝ) k]
        dsimp only [P, ζ, x, y, z]; push_cast; ring
    rcases k with _ | k
    · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_sub, zero_add, pow_zero, one_mul]
      have hdn0 : ((normFactor ℓ 0 : ℝ) : ℂ) * (P 1 * (ζb / 2)) =
          (rotYCoeff ℓ (-1) : ℂ) * harmonicPoly ℓ (-1) p := by
        rcases ℓ with _ | ℓ
        · simp [P, rotYCoeff, harmonicPoly]
        · have hneg1 := harmonicPoly_neg (ℓ + 1) ((1 : ℕ) : ℤ) p
          rw [harmonicPoly_natCast, Nat.cast_one] at hneg1
          have hlad := normFactor_ladder (n := ℓ + 1) (m := 0) (by omega) (by omega)
          simp only [zero_add, Int.cast_zero, sub_zero] at hlad
          rw [show rotYCoeff (ℓ + 1) (-1) = rotYCoeff (ℓ + 1) 0 by
                simpa using rotYCoeff_neg_sub_one (ℓ + 1) 0,
            rotYCoeff, ite_eq_left (by omega), hneg1, hlad]
          simp only [zpow_one, pow_one, Int.cast_zero, sub_zero, add_zero, star_mul',
            Complex.star_def, Complex.conj_ofReal, map_add, map_mul, Complex.conj_I, neg_mul]
          dsimp only [P, ζb, x, y, z]; push_cast; ring
      have hup0 : ((normFactor ℓ 0 : ℝ) : ℂ) * (P 1 * (ζ / 2)) =
          -((rotYCoeff ℓ 0 : ℂ) * harmonicPoly ℓ 1 p) := by simpa [pow_zero, pow_one] using hup
      rw [hx_split]; linear_combination hup0 + hdn0
    · have hodeC : (((1 - z ^ 2 : ℝ) : ℂ)) * P (k + 2) - 2 * ((k : ℂ) + 1) * (z : ℂ) * P (k + 1) +
          (((ℓ : ℂ) - k) * ((ℓ : ℂ) + k + 1)) * P k = 0 := by
        dsimp only [P]; exact_mod_cast Polynomial.iterate_derivative_legendre_eval_ode ℓ k z
      have hdn : (((-1 : ℝ) ^ (k + 1) * normFactor ℓ ((k + 1 : ℕ) : ℤ) : ℝ) : ℂ) *
          (-(((ℓ : ℂ) - k) * ((ℓ : ℂ) + k + 1)) / 2 * P k * ζ ^ k) =
          (rotYCoeff ℓ (((k + 1 : ℕ) : ℤ) - 1) : ℂ) *
            harmonicPoly ℓ (((k + 1 : ℕ) : ℤ) - 1) p := by
        rw [show (((k + 1 : ℕ) : ℤ) - 1 : ℤ) = (k : ℤ) by omega, harmonicPoly_natCast,
          rotYCoeff, ite_eq_left (by omega)]
        have hlad := normFactor_ladder (n := ℓ) (m := (k : ℤ)) (by omega) (by omega)
        rw [show ((k : ℤ) + 1 : ℤ) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl] at hlad
        have hsqC : (Real.sqrt (((ℓ : ℝ) - k) * ((ℓ : ℝ) + k + 1)) : ℂ) *
            (Real.sqrt (((ℓ : ℝ) - k) * ((ℓ : ℝ) + k + 1)) : ℂ) =
            (((ℓ : ℂ) - k) * ((ℓ : ℂ) + k + 1)) := by
          exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ ((ℓ : ℝ) - k) * ((ℓ : ℝ) + k + 1) by
            have : (k : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show k ≤ ℓ by omega)
            nlinarith)
        rw [hlad, pow_succ (-1 : ℝ) k]; dsimp only [P, ζ, x, y, z]
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, Int.cast_natCast]
        linear_combination -(1 / 2 : ℂ) * (-1 : ℂ) ^ k * (normFactor ℓ ((k + 1 : ℕ) : ℤ) : ℂ) *
          P k * ζ ^ k * hsqC
      have halg : P (k + 2) * (x : ℂ) * ζ ^ (k + 1) +
            P (k + 1) * (((k + 1 : ℕ) : ℂ) * ζ ^ k * (-(z : ℂ))) =
          P (k + 2) * (ζ ^ (k + 2) / 2) +
            (-(((ℓ : ℂ) - k) * ((ℓ : ℂ) + k + 1)) / 2 * P k * ζ ^ k) := by
        push_cast; rw [hx_split, pow_succ ζ (k + 1), pow_succ ζ k]
        linear_combination (1 / 2 : ℂ) * ζ ^ k * (hodeC + P (k + 2) * hzzb)
      simp only [Nat.add_sub_cancel]; change _ = _
      linear_combination (((-1 : ℝ) ^ (k + 1) * normFactor ℓ ((k + 1 : ℕ) : ℤ) : ℝ) : ℂ) * halg +
        hup + hdn
  · rw [normFactor_eq_zero_of_gt (by omega), rotYCoeff, ite_eq_right (by omega),
      harmonicPoly_eq_zero_of_abs_gt (m := (k : ℤ) + 1) (by rw [abs_of_nonneg (by omega)]; omega)]
    simp
private lemma hasDerivAt_harmonicPoly_rotY (ℓ : ℕ) (m : ℤ) {r : ℝ × ℝ × ℝ}
    (hr : r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2 = 1) (α : ℝ) :
    HasDerivAt (fun t ↦ harmonicPoly ℓ m (rotY t r))
      ((rotYCoeff ℓ (m - 1) : ℂ) * harmonicPoly ℓ (m - 1) (rotY α r) -
        (rotYCoeff ℓ m : ℂ) * harmonicPoly ℓ (m + 1) (rotY α r)) α := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact hasDerivAt_harmonicPoly_rotY_natCast ℓ k hr α
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
    rw [show (fun t ↦ harmonicPoly ℓ (-((k + 1 : ℕ) : ℤ)) (rotY t r)) = fun t ↦
        (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) * star (harmonicPoly ℓ ((k + 1 : ℕ) : ℤ) (rotY t r)) from
      funext fun _ ↦ harmonicPoly_neg ℓ ((k + 1 : ℕ) : ℤ) _]
    refine ((Complex.conjCLE.hasFDerivAt.comp_hasDerivAt α
      (hasDerivAt_harmonicPoly_rotY_natCast ℓ (k + 1) hr α)).const_mul _).congr_deriv ?_
    have hneg1 := harmonicPoly_neg ℓ (((k + 1 : ℕ) : ℤ) - 1) (rotY α r)
    have hneg2 := harmonicPoly_neg ℓ (((k + 1 : ℕ) : ℤ) + 1) (rotY α r)
    rw [show -(((k + 1 : ℕ) : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) + 1 by omega] at hneg1
    rw [show -(((k + 1 : ℕ) : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) - 1 by omega] at hneg2
    have hrc2 := rotYCoeff_neg_sub_one ℓ (((k + 1 : ℕ) : ℤ) - 1)
    rw [show -(((k + 1 : ℕ) : ℤ) - 1) - 1 = -((k + 1 : ℕ) : ℤ) by omega] at hrc2
    rw [rotYCoeff_neg_sub_one, hrc2, hneg1, hneg2]; change (-1 : ℂ) ^ ((k + 1 : ℕ) : ℤ) * star _ = _
    simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
      show (((k + 1 : ℕ) : ℤ) - 1 : ℤ) = (k : ℤ) by omega,
      show (((k + 1 : ℕ) : ℤ) + 1 : ℤ) = ((k + 2 : ℕ) : ℤ) by omega, zpow_natCast,
      pow_succ (-1 : ℂ) (k + 1), pow_succ (-1 : ℂ) k]; ring
private lemma sum_harmonicPoly_rotY_const (ℓ : ℕ) {r r' : ℝ × ℝ × ℝ}
    (hr : r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2 = 1) (hr' : r'.1 ^ 2 + r'.2.1 ^ 2 + r'.2.2 ^ 2 = 1)
    (α : ℝ) :
    ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
        harmonicPoly ℓ m (rotY α r) * star (harmonicPoly ℓ m (rotY α r')) =
      ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, harmonicPoly ℓ m r * star (harmonicPoly ℓ m r') := by
  let S (t : ℝ) : ℂ := ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
    harmonicPoly ℓ m (rotY t r) * star (harmonicPoly ℓ m (rotY t r'))
  have hS_deriv (t : ℝ) : HasDerivAt S 0 t := by
    let u (m : ℤ) : ℂ := harmonicPoly ℓ m (rotY t r)
    let v (m : ℤ) : ℂ := harmonicPoly ℓ m (rotY t r')
    have hterm (m : ℤ) : HasDerivAt
        (fun s ↦ harmonicPoly ℓ m (rotY s r) * star (harmonicPoly ℓ m (rotY s r')))
        (((rotYCoeff ℓ (m - 1) : ℂ) * u (m - 1) * star (v m) -
            (rotYCoeff ℓ m : ℂ) * u m * star (v (m + 1))) +
          ((rotYCoeff ℓ (m - 1) : ℂ) * u m * star (v (m - 1)) -
            (rotYCoeff ℓ m : ℂ) * u (m + 1) * star (v m))) t := by
      have hv : HasDerivAt (fun s ↦ star (harmonicPoly ℓ m (rotY s r')))
          ((rotYCoeff ℓ (m - 1) : ℂ) * star (v (m - 1)) -
            (rotYCoeff ℓ m : ℂ) * star (v (m + 1))) t :=
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_harmonicPoly_rotY ℓ m hr' t)).congr_deriv (by
          change (starRingEnd ℂ) (_ - _) = _
          simp only [map_sub, map_mul, Complex.conj_ofReal]; rfl)
      exact ((hasDerivAt_harmonicPoly_rotY ℓ m hr t).mul hv).congr_deriv
        (by dsimp only [u, v]; ring)
    refine (HasDerivAt.fun_sum fun m _ ↦ hterm m).congr_deriv ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hshift (F : ℤ → ℂ) (hlo : F (-(ℓ : ℤ) - 1) = 0) (hhi : F (ℓ : ℤ) = 0) :
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, F (m - 1) = ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ, F m :=
      (Finset.sum_bij (t := Finset.Icc (-(ℓ : ℤ) - 1) ((ℓ : ℤ) - 1)) (fun m _ ↦ m - 1)
        (fun _ hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k + 1, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩) (fun _ _ ↦ rfl)).trans
      ((Finset.sum_subset (s₂ := Finset.Icc (-(ℓ : ℤ) - 1) ℓ)
          (Finset.Icc_subset_Icc_right (by omega)) fun k hk1 hk2 ↦ by
          rw [Finset.mem_Icc] at hk1 hk2; rw [show k = (ℓ : ℤ) by omega, hhi]).trans
        (Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun k hk1 hk2 ↦ by
          rw [Finset.mem_Icc] at hk1 hk2; rw [show k = -(ℓ : ℤ) - 1 by omega, hlo]).symm)
    have hlo : rotYCoeff ℓ (-(ℓ : ℤ) - 1) = 0 := by rw [rotYCoeff_neg_sub_one]; simp [rotYCoeff]
    have hhi : rotYCoeff ℓ (ℓ : ℤ) = 0 := by simp [rotYCoeff]
    have hs1 := hshift (fun k ↦ (rotYCoeff ℓ k : ℂ) * u k * star (v (k + 1)))
      (by simp [hlo]) (by simp [hhi])
    have hs2 := hshift (fun k ↦ (rotYCoeff ℓ k : ℂ) * u (k + 1) * star (v k))
      (by simp [hlo]) (by simp [hhi])
    simp only [sub_add_cancel] at hs1 hs2; rw [hs1, hs2, sub_self, sub_self, add_zero]
  simpa [S, rotY] using is_const_of_deriv_eq_zero
    (fun t ↦ (hS_deriv t).differentiableAt) (fun t ↦ (hS_deriv t).deriv) α 0

/-- **Spherical Harmonic Addition Theorem**: for every $\ell \in \mathbb{N}$,
$\theta, \theta' \in \mathbb{R}$, and $\phi, \phi' \in [0, \pi]$,
$P_\ell(\cos\gamma) = \frac{4\pi}{2\ell + 1} \sum_{m = -\ell}^\ell Y_\ell^m(\theta, \phi)
\overline{Y_\ell^m(\theta', \phi')}$. -/
theorem legendre_sphericalCos (ℓ : ℕ) (θ θ' : ℝ) {φ φ' : ℝ}
    (hφ : φ ∈ Set.Icc 0 π) (hφ' : φ' ∈ Set.Icc 0 π) :
    (((Polynomial.legendre ℓ).eval (sphericalCos θ φ θ' φ') : ℝ) : ℂ) =
      ((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
          sphericalHarmonic ℓ m θ φ * star (sphericalHarmonic ℓ m θ' φ') := by
  let r : ℝ × ℝ × ℝ :=
    (Real.sin φ * Real.cos (θ - θ'), Real.sin φ * Real.sin (θ - θ'), Real.cos φ)
  let r' : ℝ × ℝ × ℝ := (Real.sin φ', 0, Real.cos φ')
  have hconst := sum_harmonicPoly_rotY_const ℓ (r := r) (r' := r')
    (by dsimp only [r]; linear_combination Real.sin φ ^ 2 * Real.sin_sq_add_cos_sq (θ - θ') +
      Real.sin_sq_add_cos_sq φ)
    (by dsimp only [r']; linear_combination Real.sin_sq_add_cos_sq φ') φ'
  rw [Finset.sum_congr rfl fun m _ ↦ show harmonicPoly ℓ m r * star (harmonicPoly ℓ m r') =
        sphericalHarmonic ℓ m θ φ * star (sphericalHarmonic ℓ m θ' φ') by
      rw [harmonicPoly_sphere ℓ m (θ - θ') hφ,
        show harmonicPoly ℓ m r' = sphericalHarmonic ℓ m 0 φ' by
          simpa [r'] using harmonicPoly_sphere ℓ m 0 hφ',
        sphericalHarmonic_def, sphericalHarmonic_def, sphericalHarmonic_def, sphericalHarmonic_def]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, star_mul',
        Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
        map_intCast]
      rw [show Complex.exp (Complex.I * (m : ℂ) * ((θ - θ' : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (-Complex.I * (m : ℂ) * (θ' : ℂ)) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring,
    show rotY φ' r' = (0, 0, 1) by
      dsimp only [rotY, r']; refine Prod.ext (by ring) (Prod.ext rfl ?_)
      linear_combination Real.sin_sq_add_cos_sq φ',
    Finset.sum_eq_single (0 : ℤ)
      (fun m _ hm0 ↦ by rw [harmonicPoly_northPole, ite_eq_right hm0, star_zero, mul_zero])
      (fun h0 ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0),
    harmonicPoly_zero_right, harmonicPoly_northPole, ite_eq_left rfl,
    show (rotY φ' r).2.2 = sphericalCos θ φ θ' φ' by
      dsimp only [rotY, r]; rw [sphericalCos_def]; ring,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    show Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) *
          (Polynomial.legendre ℓ).eval (sphericalCos θ φ θ' φ') *
          Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * π)) =
        (2 * (ℓ : ℝ) + 1) / (4 * π) * (Polynomial.legendre ℓ).eval (sphericalCos θ φ θ' φ') by
      linear_combination (Polynomial.legendre ℓ).eval (sphericalCos θ φ θ' φ') *
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 * (ℓ : ℝ) + 1) / (4 * π))] at hconst
  rw [Complex.star_def, ← hconst, ← Complex.ofReal_mul]; congr 1
  field_simp [(by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0), (by positivity : (4 * π : ℝ) ≠ 0)]
private lemma integral_exp_I_int_mul_two_pi_add (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [ite_eq_right hk, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦
          Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) / (Complex.I * (k : ℂ)))
        (fun θ _ ↦ (((Complex.ofRealCLM.hasDerivAt).const_mul (Complex.I * (k : ℂ))).cexp).div_const
          _ |>.congr_deriv (by
            simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
            rw [mul_comm, mul_div_cancel_left₀ _ hc]))
        ((by fun_prop : Continuous fun θ : ℝ ↦ _).intervalIntegrable _ _),
      show Complex.I * (k : ℂ) * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * ↑π * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self]
/-- Azimuthal Fourier projection of the Spherical Harmonic Addition Theorem: for all
$\ell \in \mathbb{N}$, $m \in \mathbb{Z}$, and $\phi, \phi' \in [0, \pi]$,
$\frac{1}{2\pi} \int_0^{2\pi} P_\ell(\cos\phi\cos\phi' + \sin\phi\sin\phi'\cos\theta)
e^{-i m \theta}\,d\theta = \frac{4\pi}{2\ell + 1}
Y_\ell^m(0, \phi)\overline{Y_\ell^m(0, \phi')}$. -/
theorem fourier_legendre_sphericalCos (ℓ : ℕ) (m : ℤ) {φ φ' : ℝ}
    (hφ : φ ∈ Set.Icc 0 π) (hφ' : φ' ∈ Set.Icc 0 π) :
    (1 / (2 * (π : ℂ))) * ∫ θ in (0 : ℝ)..(2 * π),
        (((Polynomial.legendre ℓ).eval (sphericalCos θ φ 0 φ') : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
      ((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) *
        (sphericalHarmonic ℓ m 0 φ * star (sphericalHarmonic ℓ m 0 φ')) := by
  rw [show (fun θ : ℝ ↦ (((Polynomial.legendre ℓ).eval (sphericalCos θ φ 0 φ') : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ ((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc (-(ℓ : ℤ)) ℓ,
          (sphericalHarmonic ℓ k 0 φ * star (sphericalHarmonic ℓ k 0 φ')) *
            Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ)) by
      ext θ; rw [legendre_sphericalCos ℓ θ 0 hφ hφ', mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sphericalHarmonic_def, sphericalHarmonic_def, sphericalHarmonic_def]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      have hexp : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * ((k - m : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination ((normFactor ℓ k * Real.assocLegendre ℓ k (Real.cos φ) : ℝ) : ℂ) *
        star ((normFactor ℓ k * Real.assocLegendre ℓ k (Real.cos φ') : ℝ) : ℂ) * hexp,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous fun θ : ℝ ↦ _).intervalIntegrable _ _]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_I_int_mul_two_pi_add, sub_eq_zero]
  by_cases hm : m ∈ Finset.Icc (-(ℓ : ℤ)) ℓ
  · rw [Finset.sum_eq_single m (fun _ _ hkm ↦ by simp [hkm]) (fun h ↦ absurd hm h), ite_eq_left rfl]
    field_simp [(by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0) : (2 * (π : ℂ)) ≠ 0)]
  · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ m from fun h ↦ hm (h ▸ hk)]]
    rw [Finset.mem_Icc] at hm; rcases lt_or_ge m (-(ℓ : ℤ)) with hlt | _
    · simp [sphericalHarmonic_eq_zero_of_lt hlt]
    · simp [sphericalHarmonic_eq_zero_of_gt (show (ℓ : ℤ) < m by omega)]

-- ## Coulomb single-layer eigenvalues on S² (2D surface and 1D modal)

private lemma continuous_assocLegendre (ℓ : ℕ) (m : ℤ) : Continuous (Real.assocLegendre ℓ m) := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [show Real.assocLegendre ℓ (k : ℤ) = fun x ↦ (-1 : ℝ) ^ k * (1 - x ^ 2) ^ ((k : ℝ) / 2) *
        ((Polynomial.derivative^[k]) (Polynomial.legendre ℓ)).eval x from
      funext (Real.assocLegendre_natCast ℓ k)]; fun_prop
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
    rw [show Real.assocLegendre ℓ (-((k + 1 : ℕ) : ℤ)) = fun x ↦
        (((ℓ - (k + 1)).factorial : ℝ) / ((ℓ + (k + 1)).factorial : ℝ)) *
          (1 - x ^ 2) ^ (((k + 1 : ℕ) : ℝ) / 2) *
          ((Polynomial.derivative^[k + 1]) (Polynomial.legendre ℓ)).eval x from
      funext (Real.assocLegendre_neg_natCast ℓ (k + 1))]; fun_prop
private lemma continuous_sphericalCos (θ φ : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ sphericalCos θ φ p.2 p.1 := by
  simp only [sphericalCos_def]; fun_prop
private lemma continuous_sphericalHarmonic (ℓ : ℕ) (m : ℤ) :
    Continuous fun p : ℝ × ℝ ↦ sphericalHarmonic ℓ m p.2 p.1 := by
  simp only [sphericalHarmonic_def]
  exact (Complex.continuous_ofReal.comp (continuous_const.mul
    ((continuous_assocLegendre ℓ m).comp (Real.continuous_cos.comp continuous_fst)))).mul
    (by fun_prop)
private lemma sphericalHarmonic_norm_bound (ℓ : ℕ) (m : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ θ : ℝ, ∀ φ ∈ Set.Icc 0 π, ‖sphericalHarmonic ℓ m θ φ‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_const.mul ((continuous_assocLegendre ℓ m).comp Real.continuous_cos)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun θ φ hφ ↦ ?_⟩
  rw [sphericalHarmonic_def, norm_mul, Complex.norm_real,
    show Complex.I * (m : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  exact (hM φ hφ).trans (le_max_left _ _)
private def coulombRad (r θ φ θ' φ' : ℝ) : ℝ :=
  (Real.sqrt (1 - 2 * r * sphericalCos θ φ θ' φ' + r ^ 2))⁻¹
private lemma coulombRad_one (θ φ θ' φ' : ℝ) :
    coulombRad 1 θ φ θ' φ' = (Real.sqrt (2 * (1 - sphericalCos θ φ θ' φ')))⁻¹ := by
  dsimp only [coulombRad]; congr 2; ring
private lemma coulombReg_sphericalHarmonic {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (ℓ : ℕ) (m : ℤ) (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    ∫ φ' in (0 : ℝ)..π, (∫ θ' in (0 : ℝ)..(2 * π), (coulombRad r θ φ θ' φ' : ℂ) *
        sphericalHarmonic ℓ m θ' φ') * (Real.sin φ' : ℂ) =
      ((4 * π * r ^ ℓ / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) * sphericalHarmonic ℓ m θ φ := by
  obtain ⟨M, hM0, hM⟩ := sphericalHarmonic_norm_bound ℓ m
  have hr_abs : |r| < 1 := by rw [abs_of_nonneg hr.1]; exact hr.2
  have hsh := continuous_sphericalHarmonic ℓ m
  let F (n : ℕ) (φ' θ' : ℝ) : ℂ :=
    ((r ^ n * (Polynomial.legendre n).eval (sphericalCos θ φ θ' φ') : ℝ) : ℂ) *
      sphericalHarmonic ℓ m θ' φ'
  have hF_cont (n : ℕ) : Continuous fun p : ℝ × ℝ ↦ F n p.1 p.2 :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      ((Polynomial.legendre n).continuous.comp (continuous_sphericalCos θ φ)))).mul hsh
  have hinner_bd (n : ℕ) {φ' : ℝ} (hφ' : φ' ∈ Set.Icc 0 π) :
      ∫ θ' in Set.Ioc (0 : ℝ) (2 * π), ‖F n φ' θ'‖ ≤ (2 * π) * (M * r ^ n) :=
    (integral_mono_of_nonneg (g := fun _ ↦ M * r ^ n) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrableOn_const measure_Ioc_lt_top.ne) (Eventually.of_forall fun θ' ↦ by
        dsimp only [F]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr.1]
        have hrn : 0 ≤ r ^ n := pow_nonneg hr.1 n
        have := mul_le_mul (mul_le_mul_of_nonneg_left
          (Polynomial.abs_legendre_eval_le_one n (sphericalCos_mem_Icc θ φ θ' φ')) hrn)
          (hM θ' φ' hφ') (norm_nonneg _) (mul_nonneg hrn zero_le_one)
        linarith)).trans_eq (by rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π), smul_eq_mul])
  have hinner (φ' : ℝ) (hφ' : φ' ∈ Set.Icc 0 π) :
      ∫ θ' in (0 : ℝ)..(2 * π), (coulombRad r θ φ θ' φ' : ℂ) * sphericalHarmonic ℓ m θ' φ' =
        ∑' n : ℕ, ∫ θ' in (0 : ℝ)..(2 * π), F n φ' θ' := by
    simp_rw [show ∀ θ', (coulombRad r θ φ θ' φ' : ℂ) * sphericalHarmonic ℓ m θ' φ' =
        ∑' n : ℕ, F n φ' θ' from fun θ' ↦ by
      dsimp only [coulombRad]
      rw [← Polynomial.tsum_pow_mul_legendre hr_abs (sphericalCos_mem_Icc θ φ θ' φ'),
        Complex.ofReal_tsum, ← tsum_mul_right],
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun n ↦ (((hF_cont n).comp (continuous_const.prodMk continuous_id)).continuousOn
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self))
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ hinner_bd n hφ')
        (((summable_geometric_of_lt_one hr.1 hr.2).mul_left M).mul_left (2 * π)))).symm
  let G (n : ℕ) (φ' : ℝ) : ℂ := (∫ θ' in (0 : ℝ)..(2 * π), F n φ' θ') * (Real.sin φ' : ℂ)
  have houter_tsum : ∫ φ' in Set.Ioc (0 : ℝ) π, ∑' n : ℕ, G n φ' =
      ∑' n : ℕ, ∫ φ' in Set.Ioc (0 : ℝ) π, G n φ' :=
    (MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun n ↦ ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hF_cont n) 0 (2 * π)).mul (by fun_prop)).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self)
      (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
        (integral_mono_of_nonneg (g := fun _ ↦ (2 * π) * (M * r ^ n))
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrableOn_const measure_Ioc_lt_top.ne)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun φ' hφ' ↦ by
            dsimp only [G, Pi.mul_apply]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
            have hnn : 0 ≤ (2 * π) * (M * r ^ n) := by have := pow_nonneg hr.1 n; positivity
            exact (mul_le_mul ((norm_integral_le_integral_norm _).trans
              (hinner_bd n (Ioc_subset_Icc_self hφ'))) (Real.abs_sin_le_one φ')
              (abs_nonneg _) hnn).trans_eq (mul_one _))).trans_eq <| by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul])
        ((((summable_geometric_of_lt_one hr.1 hr.2).mul_left M).mul_left (2 * π)).mul_left π))).symm
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    setIntegral_congr_fun measurableSet_Ioc (g := fun φ' ↦ ∑' n : ℕ, G n φ') (fun φ' hφ' ↦ by
      dsimp only [G]; rw [hinner φ' (Ioc_subset_Icc_self hφ'), tsum_mul_right]), houter_tsum]
  have hterm (n : ℕ) : ∫ φ' in Set.Ioc (0 : ℝ) π, G n φ' =
      if n = ℓ then ((4 * π * r ^ ℓ / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) *
        sphericalHarmonic ℓ m θ φ else 0 := by
    let c : ℂ := ((r ^ n * (4 * π / (2 * (n : ℝ) + 1)) : ℝ) : ℂ)
    let I (k : ℤ) (φ' : ℝ) : ℂ :=
      ∫ θ' in (0 : ℝ)..(2 * π), sphericalHarmonic ℓ m θ' φ' * star (sphericalHarmonic n k θ' φ')
    have hinner_add {φ' : ℝ} (hφ' : φ' ∈ Set.Icc 0 π) :
        ∫ θ' in (0 : ℝ)..(2 * π), F n φ' θ' =
          c * ∑ k ∈ Finset.Icc (-(n : ℤ)) n, sphericalHarmonic n k θ φ * I k φ' := by
      rw [show (fun θ' : ℝ ↦ F n φ' θ') = fun θ' ↦ c * ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            sphericalHarmonic n k θ φ *
              (sphericalHarmonic ℓ m θ' φ' * star (sphericalHarmonic n k θ' φ')) by
        ext θ'; dsimp only [F, c]
        rw [Complex.ofReal_mul, legendre_sphericalCos n θ θ' hφ hφ',
          Complex.ofReal_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun k _ ↦ ?_]
      · congr 1; exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
      · exact (continuous_const.mul ((hsh.comp (continuous_const.prodMk continuous_id)).mul
          ((continuous_sphericalHarmonic n k).comp
            (continuous_const.prodMk continuous_id)).star)).intervalIntegrable _ _
    have hcont_k (k : ℤ) : Continuous fun φ' : ℝ ↦
        sphericalHarmonic n k θ φ * (I k φ' * (Real.sin φ' : ℂ)) :=
      continuous_const.mul ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (hsh.mul (continuous_sphericalHarmonic n k).star) 0 (2 * π)).mul (by fun_prop))
    rw [show ∫ φ' in Set.Ioc (0 : ℝ) π, G n φ' = ∫ φ' in (0 : ℝ)..π,
          c * ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
            sphericalHarmonic n k θ φ * (I k φ' * (Real.sin φ' : ℂ)) by
        rw [intervalIntegral.integral_of_le Real.pi_pos.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun φ' hφ' ↦ ?_
        dsimp only [G]; rw [hinner_add (Ioc_subset_Icc_self hφ'), mul_assoc, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun k _ ↦ (hcont_k k).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul, show ∀ k, ∫ φ' in (0 : ℝ)..π,
      I k φ' * (Real.sin φ' : ℂ) = sphericalInner (sphericalHarmonic ℓ m) (sphericalHarmonic n k)
      from fun _ ↦ rfl]
    split_ifs with hn
    · subst hn
      by_cases hm : |m| ≤ (n : ℤ)
      · rw [Finset.sum_eq_single m (fun k _ hkm ↦ by
            rw [sphericalInner_sphericalHarmonic_eq_zero_of_ne (by simp [Ne.symm hkm]), mul_zero])
            (fun h ↦ absurd (Finset.mem_Icc.mpr (abs_le.mp hm)) h),
          sphericalInner_sphericalHarmonic_self hm, mul_one]
        dsimp only [c]; congr 1; push_cast; ring
      · rw [Finset.sum_eq_zero fun k hk ↦ by
            rw [sphericalInner_sphericalHarmonic_eq_zero_of_ne
              (by simp [show m ≠ k from fun h ↦ hm (h ▸ abs_le.mpr (Finset.mem_Icc.mp hk))]),
              mul_zero], mul_zero]
        rcases lt_abs.mp (not_le.mp hm) with hgt | hlt
        · rw [sphericalHarmonic_eq_zero_of_gt hgt, mul_zero]
        · rw [sphericalHarmonic_eq_zero_of_lt (by omega), mul_zero]
    · rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [sphericalInner_sphericalHarmonic_eq_zero_of_ne (by simp [Ne.symm hn]), mul_zero],
        mul_zero]
  simp_rw [hterm, tsum_ite_eq]
private def coulombSeq (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)
private lemma coulombSeq_mem (k : ℕ) : coulombSeq k ∈ Set.Ico (1 / 2 : ℝ) 1 := by
  have h1 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
  exact ⟨by dsimp only [coulombSeq]; linarith, by dsimp only [coulombSeq]; linarith⟩
private lemma tendsto_coulombSeq : Tendsto coulombSeq atTop (𝓝 (1 : ℝ)) := by
  have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at hsub; exact hsub
private lemma one_sub_cos_sub_pos {φ φ' : ℝ} (hφ : φ ∈ Set.Icc 0 π) (hφ' : φ' ∈ Set.Icc 0 π)
    (hne : φ' ≠ φ) : 0 < 1 - Real.cos (φ - φ') := by
  have hpos : 0 < |φ - φ'| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  have hle : |φ - φ'| ≤ π := abs_le.mpr ⟨by linarith [hφ.1, hφ'.2], by linarith [hφ.2, hφ'.1]⟩
  have hcos : Real.cos (φ - φ') < 1 := by
    rw [← Real.cos_abs, ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos
  linarith
private lemma continuous_coulombRad (θ φ : ℝ) {r : ℝ} (hr : r ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Continuous fun p : ℝ × ℝ ↦ coulombRad r θ φ p.2 p.1 := by
  have hrad : Continuous fun p : ℝ × ℝ ↦ 1 - 2 * r * sphericalCos θ φ p.2 p.1 + r ^ 2 :=
    (continuous_const.sub (continuous_const.mul (continuous_sphericalCos θ φ))).add continuous_const
  exact (Real.continuous_sqrt.comp hrad).inv₀ fun p ↦ (Real.sqrt_pos.mpr
    (by nlinarith [hr.1, hr.2, (sphericalCos_mem_Icc θ φ p.2 p.1).2, sq_nonneg (1 - r)])).ne'
private lemma tendsto_coulombReg_inner_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : ℝ) {φ φ' : ℝ} (hφ : φ ∈ Set.Icc 0 π) (hφ' : φ' ∈ Set.Icc 0 π) (hne : φ' ≠ φ)
    {g : ℝ → E} (hg_cont : Continuous g) {M : ℝ} (hM : ∀ θ', ‖g θ'‖ ≤ M) :
    Tendsto (fun k ↦ ∫ θ' in (0 : ℝ)..(2 * π), coulombRad (coulombSeq k) θ φ θ' φ' • g θ')
      atTop (𝓝 (∫ θ' in (0 : ℝ)..(2 * π), coulombRad 1 θ φ θ' φ' • g θ')) := by
  have hδ := one_sub_cos_sub_pos hφ hφ' hne
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ ↦ (Real.sqrt (1 - Real.cos (φ - φ')))⁻¹ * M)
    (fun k ↦ (((continuous_coulombRad θ φ (coulombSeq_mem k)).comp
      (continuous_const.prodMk continuous_id)).smul hg_cont).aestronglyMeasurable)
    (integrableOn_const measure_Ioc_lt_top.ne) (fun k ↦ Eventually.of_forall fun θ' ↦ ?_)
    (Eventually.of_forall fun θ' ↦ ?_)
  · have hu := one_sub_cos_sub_le_one_sub_sphericalCos θ θ' hφ hφ'
    rw [norm_smul, Real.norm_eq_abs, coulombRad,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt (by
      nlinarith [(coulombSeq_mem k).1, (coulombSeq_mem k).2, sq_nonneg (1 - coulombSeq k)])))
      (hM θ') (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · have hu := one_sub_cos_sub_le_one_sub_sphericalCos θ θ' hφ hφ'
    exact ((Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul tendsto_coulombSeq).mul tendsto_const_nhds)).add
        (tendsto_coulombSeq.pow 2))).inv₀
      (Real.sqrt_pos.mpr (by linarith)).ne').smul tendsto_const_nhds
private lemma norm_coulomb_inner_le (ℓ : ℕ) (m : ℤ) (θ : ℝ) {φ φ' : ℝ}
    (hφ : φ ∈ Set.Icc 0 π) (hφ' : φ' ∈ Set.Icc 0 π) (hne : φ' ≠ φ) {r c M : ℝ}
    (hM : ∀ θ', ‖sphericalHarmonic ℓ m θ' φ'‖ ≤ M)
    (hcr : ∀ θ', coulombRad r θ φ θ' φ' ≤ c * coulombRad 1 θ φ θ' φ') (hc : 0 ≤ c) :
    ‖(∫ θ' in (0 : ℝ)..(2 * π),
        (coulombRad r θ φ θ' φ' : ℂ) * sphericalHarmonic ℓ m θ' φ') * (Real.sin φ' : ℂ)‖ ≤
      (M * c) * ((∫ θ' in (0 : ℝ)..(2 * π), coulombRad 1 θ φ θ' φ') * Real.sin φ') := by
  have hsin := Real.sin_nonneg_of_mem_Icc hφ'
  have hcont1 : Continuous fun θ' : ℝ ↦ coulombRad 1 θ φ θ' φ' := by
    have hδ := one_sub_cos_sub_pos hφ hφ' hne
    rw [show (fun θ' ↦ coulombRad 1 θ φ θ' φ') = fun θ' ↦
        (Real.sqrt (2 * (1 - sphericalCos θ φ θ' φ')))⁻¹ from funext (coulombRad_one θ φ · φ')]
    have hrad : Continuous fun θ' : ℝ ↦ 2 * (1 - sphericalCos θ φ θ' φ') :=
      continuous_const.mul (continuous_const.sub
        ((continuous_sphericalCos θ φ).comp (continuous_const.prodMk continuous_id)))
    exact (Real.continuous_sqrt.comp hrad).inv₀ fun θ' ↦ (Real.sqrt_pos.mpr
      (by linarith [one_sub_cos_sub_le_one_sub_sphericalCos θ θ' hφ hφ'])).ne'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hsin,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hcont1.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul (M * c))
      (Eventually.of_forall fun θ' ↦ by
        dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (show 0 ≤ coulombRad r θ φ θ' φ' from inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have := mul_le_mul (hcr θ') (hM θ') (norm_nonneg _)
          (mul_nonneg hc (inv_nonneg.mpr (Real.sqrt_nonneg _)))
        linarith)).trans_eq (integral_const_mul _ _))) hsin
private lemma integrableOn_coulombSingleLayer_weight (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    IntegrableOn (fun φ' : ℝ ↦ (∫ θ' in (0 : ℝ)..(2 * π), coulombRad 1 θ φ θ' φ') * Real.sin φ')
      (Set.Ioc 0 π) volume := by
  let H (r φ' : ℝ) : ℝ := ∫ θ' in (0 : ℝ)..(2 * π), coulombRad r θ φ θ' φ'
  have hH_cont (k : ℕ) : Continuous (fun φ' : ℝ ↦ H (coulombSeq k) φ' * Real.sin φ') :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_coulombRad θ φ (coulombSeq_mem k)) 0 (2 * π)).mul Real.continuous_sin
  let μ := volume.restrict (Set.Ioc (0 : ℝ) π)
  have hlim_ae : ∀ᵐ φ' ∂μ,
      Tendsto (fun k ↦ H (coulombSeq k) φ' * Real.sin φ') atTop (𝓝 (H 1 φ' * Real.sin φ')) :=
    ((ae_restrict_mem measurableSet_Ioc).and
      (ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton φ)))).mono fun φ' ⟨hφ', hne⟩ ↦ by
      have h1 := tendsto_coulombReg_inner_mul (E := ℝ) θ hφ (Ioc_subset_Icc_self hφ') hne
        (g := fun _ ↦ (1 : ℝ)) continuous_const (M := 1) (fun _ ↦ by simp)
      exact (by simpa [H] using h1 : Tendsto _ atTop (𝓝 (H 1 φ'))).mul tendsto_const_nhds
  have hnn (r : ℝ) : ∀ᵐ φ' ∂μ, 0 ≤ H r φ' * Real.sin φ' :=
    (ae_restrict_mem measurableSet_Ioc).mono fun φ' hφ' ↦
      mul_nonneg (intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
        inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.sin_nonneg_of_mem_Icc (Ioc_subset_Icc_self hφ'))
  have hzero (k : ℕ) : ∫ φ' in (0 : ℝ)..π, H (coulombSeq k) φ' * Real.sin φ' = 4 * π := by
    have h := coulombReg_sphericalHarmonic
      ⟨by linarith [(coulombSeq_mem k).1], (coulombSeq_mem k).2⟩ 0 0 θ hφ
    have hY (a b : ℝ) : sphericalHarmonic 0 0 a b = ((Real.sqrt (1 / (4 * π)) : ℝ) : ℂ) := by
      rw [sphericalHarmonic_def, normFactor_of_abs_le (by simp)]
      simp [Real.assocLegendre_zero_right]
    simp_rw [hY, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal] at h
    rw [show (fun φ' : ℝ ↦ (((H (coulombSeq k) φ') : ℝ) : ℂ) *
          ((Real.sqrt (1 / (4 * π)) : ℝ) : ℂ) * (Real.sin φ' : ℂ)) =
        fun φ' ↦ ((H (coulombSeq k) φ' * Real.sin φ' : ℝ) : ℂ) *
          ((Real.sqrt (1 / (4 * π)) : ℝ) : ℂ) by ext φ'; push_cast; ring,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal] at h
    simpa using Complex.ofReal_injective (mul_right_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne') h)
  have hfatou : ∫⁻ φ', ENNReal.ofReal (H 1 φ' * Real.sin φ') ∂μ ≤ ENNReal.ofReal (4 * π) := by
    rw [lintegral_congr_ae (hlim_ae.mono fun φ' h ↦
      ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).liminf_eq).symm)]
    refine (lintegral_liminf_le' fun k ↦
      (ENNReal.continuous_ofReal.comp (hH_cont k)).aemeasurable).trans ?_
    dsimp only [Function.comp_apply]
    rw [show (fun k ↦ ∫⁻ φ', ENNReal.ofReal (H (coulombSeq k) φ' * Real.sin φ') ∂μ) =
        fun _ ↦ ENNReal.ofReal (4 * π) by
      ext k; rw [← ofReal_integral_eq_lintegral_ofReal
        ((hH_cont k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hnn (coulombSeq k)), ← intervalIntegral.integral_of_le Real.pi_pos.le, hzero k],
      liminf_const]
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ (hH_cont k).aestronglyMeasurable) hlim_ae, ?_⟩
  change ∫⁻ φ', ‖H 1 φ' * Real.sin φ'‖ₑ ∂μ < ∞
  rw [lintegral_congr_ae ((hnn 1).mono fun _ h ↦ Real.eNorm_eq_ofReal h)]
  exact hfatou.trans_lt ENNReal.ofReal_lt_top
private lemma coulombSingleLayer_integrable_and_eq (ℓ : ℕ) (m : ℤ) (θ : ℝ)
    {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    IntervalIntegrable (fun φ' : ℝ ↦ (∫ θ' in (0 : ℝ)..(2 * π),
        (((Real.sqrt (2 * (1 - sphericalCos θ φ θ' φ')))⁻¹ : ℝ) : ℂ) *
          sphericalHarmonic ℓ m θ' φ') * (Real.sin φ' : ℂ)) volume 0 π ∧
      (1 / (2 * (π : ℂ))) * ∫ φ' in (0 : ℝ)..π, (∫ θ' in (0 : ℝ)..(2 * π),
          (((Real.sqrt (2 * (1 - sphericalCos θ φ θ' φ')))⁻¹ : ℝ) : ℂ) *
            sphericalHarmonic ℓ m θ' φ') * (Real.sin φ' : ℂ) =
        ((2 / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) * sphericalHarmonic ℓ m θ φ := by
  obtain ⟨M, _, hM⟩ := sphericalHarmonic_norm_bound ℓ m
  let μ := volume.restrict (Set.Ioc (0 : ℝ) π)
  let J (r φ' : ℝ) : ℂ := (∫ θ' in (0 : ℝ)..(2 * π),
    (coulombRad r θ φ θ' φ' : ℂ) * sphericalHarmonic ℓ m θ' φ') * (Real.sin φ' : ℂ)
  have hae : ∀ᵐ φ' ∂μ, φ' ∈ Set.Ioc 0 π ∧ φ' ≠ φ := (ae_restrict_mem measurableSet_Ioc).and
    (ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton φ)))
  have hmeas (k : ℕ) : AEStronglyMeasurable (J (coulombSeq k)) μ :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((Complex.continuous_ofReal.comp (continuous_coulombRad θ φ (coulombSeq_mem k))).mul
        (continuous_sphericalHarmonic ℓ m)) 0 (2 * π)).mul (by fun_prop)).aestronglyMeasurable
  have hlim_ae : ∀ᵐ φ' ∂μ, Tendsto (fun k ↦ J (coulombSeq k) φ') atTop (𝓝 (J 1 φ')) :=
    hae.mono fun φ' ⟨hφ', hne⟩ ↦ by
      have h1 := tendsto_coulombReg_inner_mul (E := ℂ) θ hφ (Ioc_subset_Icc_self hφ') hne
        ((continuous_sphericalHarmonic ℓ m).comp (continuous_const.prodMk continuous_id))
        (fun θ' ↦ hM θ' φ' (Ioc_subset_Icc_self hφ'))
      simp only [Complex.real_smul] at h1; exact h1.mul tendsto_const_nhds
  simp_rw [← coulombRad_one]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
    (((integrableOn_coulombSingleLayer_weight θ hφ).const_mul (M * 1)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim_ae)
      (hae.mono fun φ' ⟨hφ', hne⟩ ↦ norm_coulomb_inner_le ℓ m θ hφ (Ioc_subset_Icc_self hφ') hne
        (fun θ' ↦ hM θ' φ' (Ioc_subset_Icc_self hφ')) (fun _ ↦ by simp) zero_le_one)), ?_⟩
  have hlim_int : Tendsto (fun k ↦ ∫ φ' in (0 : ℝ)..π, J (coulombSeq k) φ') atTop
      (𝓝 (∫ φ' in (0 : ℝ)..π, J 1 φ')) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun φ' ↦ (M * Real.sqrt 2) * ((∫ θ' in (0 : ℝ)..(2 * π), coulombRad 1 θ φ θ' φ') *
        Real.sin φ')) hmeas
      ((integrableOn_coulombSingleLayer_weight θ hφ).const_mul (M * Real.sqrt 2))
      (fun k ↦ hae.mono fun φ' ⟨hφ', hne⟩ ↦ norm_coulomb_inner_le ℓ m θ hφ (Ioc_subset_Icc_self hφ')
        hne (fun θ' ↦ hM θ' φ' (Ioc_subset_Icc_self hφ')) (fun θ' ↦ by
          have hδ := one_sub_cos_sub_pos hφ (Ioc_subset_Icc_self hφ') hne
          have hu : sphericalCos θ φ θ' φ' < 1 := by
            linarith [one_sub_cos_sub_le_one_sub_sphericalCos θ θ' hφ (Ioc_subset_Icc_self hφ')]
          rw [coulombRad_one, coulombRad, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), mul_inv,
            mul_inv_cancel_left₀ (by positivity : Real.sqrt 2 ≠ 0)]
          exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt
            (by nlinarith [(coulombSeq_mem k).1, (coulombSeq_mem k).2,
              sq_nonneg (1 - coulombSeq k)]))) (Real.sqrt_nonneg 2)) hlim_ae
  have hlim_rhs : Tendsto (fun k ↦
        ((4 * π * coulombSeq k ^ ℓ / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) * sphericalHarmonic ℓ m θ φ) atTop
      (𝓝 (((4 * π / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) * sphericalHarmonic ℓ m θ φ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (by simpa using ((tendsto_const_nhds.mul
      (tendsto_coulombSeq.pow ℓ)).div_const (2 * (ℓ : ℝ) + 1)))).mul tendsto_const_nhds
  rw [tendsto_nhds_unique (hlim_int.congr fun k ↦ coulombReg_sphericalHarmonic
      ⟨by linarith [(coulombSeq_mem k).1], (coulombSeq_mem k).2⟩ ℓ m θ hφ) hlim_rhs, ← mul_assoc]
  congr 1; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    (by exact_mod_cast (by positivity : (2 * (ℓ : ℝ) + 1) ≠ 0) : (2 * (ℓ : ℂ) + 1) ≠ 0)]; ring

/-- Integrability of the iterated Coulomb single-layer integral against any $Y_\ell^m$. -/
theorem intervalIntegrable_coulombKernel_sphericalHarmonic (ℓ : ℕ) (m : ℤ)
    (θ : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    IntervalIntegrable (fun φ' : ℝ ↦ (∫ θ' in (0 : ℝ)..(2 * π),
        (((Real.sqrt (2 * (1 - sphericalCos θ φ θ' φ')))⁻¹ : ℝ) : ℂ) *
          sphericalHarmonic ℓ m θ' φ') * (Real.sin φ' : ℂ)) volume 0 π :=
  (coulombSingleLayer_integrable_and_eq ℓ m θ hφ).1

/-- **Coulomb Single-Layer Eigenvalue Equation on $\mathbb{S}^2$**: for every $\ell \in \mathbb{N}$,
$m \in \mathbb{Z}$, $\theta \in \mathbb{R}$, and $\phi \in [0, \pi]$,
$\frac{1}{2\pi} \int_0^\pi \left(\int_0^{2\pi}
\frac{Y_\ell^m(\theta', \phi')}{\sqrt{2(1 - \cos\gamma)}}\,d\theta'\right) \sin\phi'\,d\phi'
= \frac{2}{2\ell + 1} Y_\ell^m(\theta, \phi)$. -/
theorem coulombSingleLayer_sphericalHarmonic (ℓ : ℕ) (m : ℤ) (θ : ℝ)
    {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    (1 / (2 * (π : ℂ))) * ∫ φ' in (0 : ℝ)..π,
        (∫ θ' in (0 : ℝ)..(2 * π),
          (((Real.sqrt (2 * (1 - sphericalCos θ φ θ' φ')))⁻¹ : ℝ) : ℂ) *
            sphericalHarmonic ℓ m θ' φ') * (Real.sin φ' : ℂ) =
      ((2 / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) * sphericalHarmonic ℓ m θ φ :=
  (coulombSingleLayer_integrable_and_eq ℓ m θ hφ).2

/-- Azimuthal Fourier mode $m \in \mathbb{Z}$ of the 3D Coulomb single-layer kernel on
$\mathbb{S}^2$: $S^m(\phi, \phi') = \frac{1}{2\pi} \int_0^{2\pi}
\frac{e^{-i m \theta}}{\sqrt{2(1 - \cos\phi\cos\phi' - \sin\phi\sin\phi'\cos\theta)}}\,d\theta$.
-/
def coulombModalKernel (m : ℤ) (φ φ' : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) * ∫ θ in (0 : ℝ)..(2 * π),
    (((Real.sqrt (2 * (1 - sphericalCos θ φ 0 φ')))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
lemma coulombModalKernel_def (m : ℤ) (φ φ' : ℝ) :
    coulombModalKernel m φ φ' =
      (1 / (2 * (π : ℂ))) * ∫ θ in (0 : ℝ)..(2 * π),
        (((Real.sqrt (2 * (1 - sphericalCos θ φ 0 φ')))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := rfl
/-- Symmetry of the modal Coulomb kernel: $S^m(\phi, \phi') = S^m(\phi', \phi)$. -/
theorem coulombModalKernel_comm (m : ℤ) (φ φ' : ℝ) :
    coulombModalKernel m φ φ' = coulombModalKernel m φ' φ := by
  simp only [coulombModalKernel_def, sphericalCos_def, sub_zero]
  congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by congr 4; ring
/-- Evenness of the modal Coulomb kernel in the azimuthal order:
$S^{-m}(\phi, \phi') = S^m(\phi, \phi')$. -/
theorem coulombModalKernel_neg (m : ℤ) (φ φ' : ℝ) :
    coulombModalKernel (-m) φ φ' = coulombModalKernel m φ φ' := by
  rw [coulombModalKernel_def, coulombModalKernel_def]; congr 1
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * π)
    (fun θ ↦ (((Real.sqrt (2 * (1 - sphericalCos θ φ 0 φ')))⁻¹ : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) (2 * π)
  rw [sub_self, sub_zero] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show sphericalCos (2 * π - θ) φ 0 φ' = sphericalCos θ φ 0 φ' by
        simp [sphericalCos_def, Real.cos_two_pi_sub],
    show -Complex.I * (m : ℂ) * ((2 * π - θ : ℝ) : ℂ) =
      -Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ) + ((-m : ℤ) : ℂ) * (2 * ↑π * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
/-- **1D Modal Coulomb Single-Layer Eigenvalue Equation**: for every degree $\ell \in \mathbb{N}$,
order $m \in \mathbb{Z}$, and colatitude $\phi \in [0, \pi]$,
$\int_0^\pi S^m(\phi, \phi') Y_\ell^m(0, \phi') \sin\phi'\,d\phi'
= \frac{2}{2\ell + 1} Y_\ell^m(0, \phi)$. -/
theorem integral_coulombModalKernel_mul_sphericalHarmonic (ℓ : ℕ) (m : ℤ)
    {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    ∫ φ' in (0 : ℝ)..π,
        coulombModalKernel m φ φ' * sphericalHarmonic ℓ m 0 φ' * (Real.sin φ' : ℂ) =
      ((2 / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) * sphericalHarmonic ℓ m 0 φ := by
  have h := coulombSingleLayer_sphericalHarmonic ℓ m 0 hφ
  rw [← intervalIntegral.integral_const_mul] at h; rw [← h]
  refine intervalIntegral.integral_congr fun φ' _ ↦ ?_
  rw [← coulombModalKernel_neg, coulombModalKernel_def, show ∫ θ' in (0 : ℝ)..(2 * π),
        (((Real.sqrt (2 * (1 - sphericalCos 0 φ θ' φ')))⁻¹ : ℝ) : ℂ) *
          sphericalHarmonic ℓ m θ' φ' =
      (∫ θ in (0 : ℝ)..(2 * π),
        (((Real.sqrt (2 * (1 - sphericalCos θ φ 0 φ')))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ))) * sphericalHarmonic ℓ m 0 φ' by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun θ' _ ↦ ?_
    rw [show sphericalCos 0 φ θ' φ' = sphericalCos θ' φ 0 φ' by
        simp [sphericalCos_def, Real.cos_neg], sphericalHarmonic_def, sphericalHarmonic_def]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Int.cast_neg]; ring_nf]
  ring
/-- Associated Legendre form of the 1D modal Coulomb eigenvalue equation for all
$\ell \in \mathbb{N}$, $m \in \mathbb{Z}$, and $\phi \in [0, \pi]$. -/
theorem integral_coulombModalKernel_mul_assocLegendre (ℓ : ℕ) (m : ℤ)
    {φ : ℝ} (hφ : φ ∈ Set.Icc 0 π) :
    ∫ φ' in (0 : ℝ)..π,
        coulombModalKernel m φ φ' * ((Real.assocLegendre ℓ m (Real.cos φ') : ℝ) : ℂ) *
          (Real.sin φ' : ℂ) =
      ((2 / (2 * (ℓ : ℝ) + 1) : ℝ) : ℂ) * ((Real.assocLegendre ℓ m (Real.cos φ) : ℝ) : ℂ) := by
  by_cases hm : |m| ≤ (ℓ : ℤ)
  · have h := integral_coulombModalKernel_mul_sphericalHarmonic ℓ m hφ
    simp_rw [show ∀ a, sphericalHarmonic ℓ m 0 a =
        ((normFactor ℓ m : ℝ) : ℂ) * ((Real.assocLegendre ℓ m (Real.cos a) : ℝ) : ℂ) from
      fun a ↦ by rw [sphericalHarmonic_def]; simp] at h
    rw [show (fun φ' : ℝ ↦ coulombModalKernel m φ φ' *
            (((normFactor ℓ m : ℝ) : ℂ) * ((Real.assocLegendre ℓ m (Real.cos φ') : ℝ) : ℂ)) *
            (Real.sin φ' : ℂ)) =
          fun φ' ↦ ((normFactor ℓ m : ℝ) : ℂ) * (coulombModalKernel m φ φ' *
            ((Real.assocLegendre ℓ m (Real.cos φ') : ℝ) : ℂ) * (Real.sin φ' : ℂ)) by ext φ'; ring,
      intervalIntegral.integral_const_mul] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (normFactor_pos hm).ne')
      (by linear_combination h)
  · rcases lt_abs.mp (not_le.mp hm) with hgt | hlt
    · simp [Real.assocLegendre_eq_zero_of_gt hgt]
    · simp [Real.assocLegendre_eq_zero_of_lt (show m < -(ℓ : ℤ) by omega)]

-- ## Modal L²((-1, 1)) completeness and associated Legendre HilbertBasis

/-- The $n$-th $L^2((-1, 1))$-orthonormal associated Legendre function of azimuthal order
$m \in \mathbb{Z}$ (degree $\ell = |m| + n$):
$\psi_n^m(x) = \sqrt{2\pi}\, N_{|m|+n, m}\, P_{|m|+n}^m(x)$. -/
def assocLegendreOrthonormal (m : ℤ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * π) * normFactor (m.natAbs + n) m * Real.assocLegendre (m.natAbs + n) m x
lemma assocLegendreOrthonormal_def (m : ℤ) (n : ℕ) (x : ℝ) : assocLegendreOrthonormal m n x =
    Real.sqrt (2 * π) * normFactor (m.natAbs + n) m * Real.assocLegendre (m.natAbs + n) m x := rfl
/-- Meridian identification $\psi_n^m(\cos\phi) = \sqrt{2\pi}\, Y_{|m|+n}^m(0, \phi)$. -/
theorem assocLegendreOrthonormal_cos_eq (m : ℤ) (n : ℕ) (φ : ℝ) :
    ((assocLegendreOrthonormal m n (Real.cos φ) : ℝ) : ℂ) =
      ((Real.sqrt (2 * π) : ℝ) : ℂ) * sphericalHarmonic (m.natAbs + n) m 0 φ := by
  rw [assocLegendreOrthonormal_def, sphericalHarmonic_def]; simp [mul_assoc]
/-- $L^2([-1, 1])$-orthonormality of `SphericalHarmonic.assocLegendreOrthonormal m`. -/
theorem integral_assocLegendreOrthonormal_mul (m : ℤ) (n₁ n₂ : ℕ) :
    ∫ x in (-1 : ℝ)..1, assocLegendreOrthonormal m n₁ x * assocLegendreOrthonormal m n₂ x =
      if n₁ = n₂ then 1 else 0 := by
  rw [show (fun x : ℝ ↦ assocLegendreOrthonormal m n₁ x * assocLegendreOrthonormal m n₂ x) =
      fun x ↦ (2 * π * normFactor (m.natAbs + n₁) m * normFactor (m.natAbs + n₂) m) *
        (Real.assocLegendre (m.natAbs + n₁) m x * Real.assocLegendre (m.natAbs + n₂) m x) by
      ext x; simp only [assocLegendreOrthonormal_def]
      linear_combination normFactor (m.natAbs + n₁) m * normFactor (m.natAbs + n₂) m *
        Real.assocLegendre (m.natAbs + n₁) m x * Real.assocLegendre (m.natAbs + n₂) m x *
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * π),
    intervalIntegral.integral_const_mul]
  split_ifs with hne
  · subst hne
    have hm : |m| ≤ ((m.natAbs + n₁ : ℕ) : ℤ) := by rw [← Int.natCast_natAbs, Nat.cast_add]; omega
    rw [integral_assocLegendre_mul_assocLegendre_self hm, normFactor_of_abs_le hm,
      mul_assoc (2 * π), Real.mul_self_sqrt (by positivity)]
    field_simp [(by positivity : (2 * ((m.natAbs + n₁ : ℕ) : ℝ) + 1) ≠ 0), Real.pi_ne_zero,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]; ring
  · rw [integral_assocLegendre_mul_assocLegendre_eq_zero_of_ne m (by omega), mul_zero]
private lemma iterDeriv_legendre_coeff_ne_zero (k n : ℕ) :
    ((Polynomial.derivative^[k]) (Polynomial.legendre (k + n))).coeff n ≠ 0 := by
  rw [Polynomial.coeff_iterate_derivative, show n + k = k + n by omega, nsmul_eq_mul]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne') ?_
  rw [show (Polynomial.legendre (k + n)).coeff (k + n) = (Polynomial.legendre (k + n)).leadingCoeff
    by rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre]]
  exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero _)
private lemma natDegree_iterate_derivative_legendre (k n : ℕ) :
    ((Polynomial.derivative^[k]) (Polynomial.legendre (k + n))).natDegree = n := by
  have hstep (j : ℕ) : ∀ p : Polynomial ℝ,
      ((Polynomial.derivative^[j]) p).natDegree ≤ p.natDegree - j := by
    induction j with
    | zero => intro p; simp
    | succ j ih =>
      intro p; rw [Function.iterate_succ_apply']
      have := (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le_sub_right (ih p) 1); omega
  have h1 := hstep k (Polynomial.legendre (k + n)); rw [Polynomial.natDegree_legendre] at h1
  exact le_antisymm (by omega)
    (Polynomial.le_natDegree_of_ne_zero (iterDeriv_legendre_coeff_ne_zero k n))
private lemma exists_eq_sum_iterDeriv_legendre (k : ℕ) {p : Polynomial ℝ} {N : ℕ}
    (hp : p.degree < (N : WithBot ℕ)) :
    ∃ c : ℕ → ℝ, p = ∑ n ∈ Finset.range N,
      Polynomial.C (c n) * (Polynomial.derivative^[k]) (Polynomial.legendre (k + n)) := by
  induction N generalizing p with
  | zero =>
    refine ⟨fun _ ↦ 0, ?_⟩; by_contra hne
    rw [Finset.range_zero, Finset.sum_empty] at hne
    rw [Polynomial.degree_eq_natDegree hne, Nat.cast_lt] at hp; omega
  | succ N ih =>
    by_cases hlt : p.degree < (N : WithBot ℕ)
    · obtain ⟨c, hc⟩ := ih hlt; refine ⟨fun n ↦ if n < N then c n else 0, ?_⟩
      rw [Finset.sum_range_succ]; simp only [lt_irrefl, ↓reduceIte, map_zero, zero_mul, add_zero]
      rw [hc]; exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
    · have hp_ne : p ≠ 0 := by rintro rfl; exact hlt (by simp)
      have hdeg : p.natDegree = N := by
        rw [Polynomial.degree_eq_natDegree hp_ne] at hp hlt
        have := Nat.cast_lt.mp hp; have : ¬ p.natDegree < N := fun h ↦ hlt (Nat.cast_lt.mpr h)
        omega
      let Q := (Polynomial.derivative^[k]) (Polynomial.legendre (k + N))
      have hQ_deg : Q.natDegree = N := natDegree_iterate_derivative_legendre k N
      have hQ_ne : Q ≠ 0 := fun h0 ↦
        iterDeriv_legendre_coeff_ne_zero k N (by simp [Q] at h0; simp [h0])
      let α : ℝ := p.leadingCoeff / Q.leadingCoeff; let q : Polynomial ℝ := p - Polynomial.C α * Q
      have hq_deg : q.degree < (N : WithBot ℕ) := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]
          refine lt_of_le_of_ne ((Polynomial.natDegree_sub_le _ _).trans
            (max_le hdeg.le ((Polynomial.natDegree_C_mul_le _ _).trans hQ_deg.le))) fun hq_eq ↦
            Polynomial.leadingCoeff_ne_zero.mpr hq0 ?_
          rw [Polynomial.leadingCoeff, hq_eq, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
            show p.coeff N = p.leadingCoeff by rw [← hdeg, Polynomial.coeff_natDegree],
            show Q.coeff N = Q.leadingCoeff by rw [← hQ_deg, Polynomial.coeff_natDegree]]
          dsimp only [α]; field_simp [Polynomial.leadingCoeff_ne_zero.mpr hQ_ne]; ring
      obtain ⟨c, hc⟩ := ih hq_deg; refine ⟨fun n ↦ if n < N then c n else α, ?_⟩
      rw [Finset.sum_range_succ]; simp only [lt_irrefl, ↓reduceIte]
      rw [show ∑ n ∈ Finset.range N, Polynomial.C (if n < N then c n else α) *
            (Polynomial.derivative^[k]) (Polynomial.legendre (k + n)) = q by
          rw [hc]; exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]]
      dsimp only [q, Q]; abel
/-- **Modal $L^2((-1, 1))$ Completeness**: if $f \in L^2((-1, 1); \mathbb{C})$ is orthogonal to
every associated Legendre function $P_{|m|+n}^m$ ($n \in \mathbb{N}$), then $f = 0$ almost
everywhere on $(-1, 1)$. -/
theorem ae_eq_zero_of_forall_integral_assocLegendre_eq_zero (m : ℤ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
    (horth : ∀ n : ℕ, ∫ x in Set.Ioo (-1 : ℝ) 1,
        f x * ((Real.assocLegendre (m.natAbs + n) m x : ℝ) : ℂ) = 0) :
    f =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] 0 := by
  let μ := volume.restrict (Set.Ioo (-1 : ℝ) 1); have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let k : ℕ := m.natAbs; let w (x : ℝ) : ℝ := (1 - x ^ 2) ^ ((k : ℝ) / 2)
  let g (x : ℝ) : ℂ := ((w x : ℝ) : ℂ) * f x
  let P (n : ℕ) := (Polynomial.derivative^[k]) (Polynomial.legendre (k + n))
  have hg_memLp : MemLp g 2 μ := (memLp_top_of_bound (Complex.continuous_ofReal.comp
      (by dsimp only [w]; fun_prop)).aestronglyMeasurable 1
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        dsimp only [Function.comp_apply]
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)]
        exact Real.rpow_le_one (by nlinarith [hx.1, hx.2])
          (by nlinarith [sq_nonneg x]) (by positivity))).mul hf
  have hg_mul_cont (h : ℝ → ℂ) (hh : Continuous h) : Integrable (fun x ↦ g x * h x) μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn
    exact (hg_memLp.mul (memLp_top_of_bound hh.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        hC x (Ioo_subset_Icc_self hx)))).integrable one_le_two
  have horth_iter (n : ℕ) : ∫ x, g x * (((P n).eval x : ℝ) : ℂ) ∂μ = 0 := by
    have h0 : ∫ x, f x * ((Real.assocLegendre (k + n) m x : ℝ) : ℂ) ∂μ = 0 := horth n
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [show (fun x : ℝ ↦ f x * ((Real.assocLegendre (k + n) (j : ℤ) x : ℝ) : ℂ)) =
            fun x ↦ (-1 : ℂ) ^ j * (g x * (((P n).eval x : ℝ) : ℂ)) by
          ext x; rw [Real.assocLegendre_natCast]; dsimp only [g, w, P]
          rw [show k = j from Int.natAbs_natCast j]; push_cast; ring, integral_const_mul] at h0
      exact mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℂ) ≠ 0)) (by rw [h0, mul_zero])
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -((j + 1 : ℕ) : ℤ) := ⟨(-m).toNat - 1, by omega⟩
      have hk : k = j + 1 := by dsimp only [k]; rw [Int.natAbs_neg, Int.natAbs_natCast]
      set c : ℂ := ((((k + n - k).factorial : ℝ) / ((k + n + k).factorial : ℝ) : ℝ) : ℂ)
      rw [show (fun x : ℝ ↦ f x * ((Real.assocLegendre (k + n) (-((j + 1 : ℕ) : ℤ)) x : ℝ) : ℂ)) =
            fun x ↦ c * (g x * (((P n).eval x : ℝ) : ℂ)) by
          ext x; rw [Real.assocLegendre_neg_natCast]; dsimp only [g, w, c, P]; rw [← hk]
          push_cast; ring, integral_const_mul] at h0
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (div_ne_zero
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))) (by rw [h0, mul_zero])
  have horth_poly (p : Polynomial ℝ) : ∫ x, g x * ((p.eval x : ℝ) : ℂ) ∂μ = 0 := by
    obtain ⟨c, hc⟩ := exists_eq_sum_iterDeriv_legendre k (p := p) (N := p.natDegree + 1) <| by
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]; omega
    rw [show (fun x : ℝ ↦ g x * ((p.eval x : ℝ) : ℂ)) = fun x ↦
          ∑ n ∈ Finset.range (p.natDegree + 1), (c n : ℂ) * (g x * (((P n).eval x : ℝ) : ℂ)) by
        ext x; have h1 := congrArg (Polynomial.evalRingHom x) hc; rw [map_sum] at h1
        rw [show p.eval x = ∑ n ∈ Finset.range (p.natDegree + 1), c n * (P n).eval x by
          simpa [P, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using h1,
          Complex.ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring,
      integral_finsetSum _ fun _ _ ↦ (hg_mul_cont _ (by fun_prop)).const_mul _]
    simp_rw [integral_const_mul, horth_iter, mul_zero, Finset.sum_const_zero]
  have horth_cont (h : ℝ → ℂ) (hh : Continuous h) : ∫ x, g x * h x ∂μ = 0 := by
    refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _))
    rw [zero_add]; set I := ∫ x, ‖g x‖ ∂μ; have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
    set δ : ℝ := ε / (2 * (I + 1)); have hδ : 0 < δ := by positivity
    obtain ⟨pR, hpR⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x ↦ (h x).re)
      (Complex.continuous_re.comp hh).continuousOn δ hδ
    obtain ⟨pI, hpI⟩ := exists_polynomial_near_of_continuousOn (-1) 1 (fun x ↦ (h x).im)
      (Complex.continuous_im.comp hh).continuousOn δ hδ
    let q (x : ℝ) : ℂ := ((pR.eval x : ℝ) : ℂ) + Complex.I * ((pI.eval x : ℝ) : ℂ)
    rw [show ∫ x, g x * h x ∂μ = ∫ x, g x * (h x - q x) ∂μ by
      rw [show (fun x ↦ g x * (h x - q x)) = fun x ↦ g x * h x - g x * q x by ext x; ring,
        integral_sub (hg_mul_cont h hh) (hg_mul_cont q (by dsimp only [q]; fun_prop)),
        show ∫ x, g x * q x ∂μ = 0 by
          rw [show (fun x ↦ g x * q x) = fun x ↦
              g x * ((pR.eval x : ℝ) : ℂ) + Complex.I * (g x * ((pI.eval x : ℝ) : ℂ)) by
            ext x; dsimp only [q]; ring,
            integral_add (hg_mul_cont _ (by fun_prop)) ((hg_mul_cont _ (by fun_prop)).const_mul _),
            integral_const_mul, horth_poly pR, horth_poly pI]; simp, sub_zero]]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hg_memLp.integrable one_le_two).norm.const_mul (2 * δ))
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        have hre : |(h x - q x).re| < δ := by
          simpa [q, abs_sub_comm] using hpR x (Ioo_subset_Icc_self hx)
        have him : |(h x - q x).im| < δ := by
          simpa [q, abs_sub_comm] using hpI x (Ioo_subset_Icc_self hx)
        dsimp only; rw [norm_mul, mul_comm (2 * δ)]
        exact mul_le_mul_of_nonneg_left
          (by linarith [Complex.norm_le_abs_re_add_abs_im (h x - q x)]) (norm_nonneg _))).trans
      (by rw [integral_const_mul,
            show (2 * δ) * I = ε * (I / (I + 1)) by dsimp only [δ]; field_simp]
          exact (mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
            hε.le).trans_eq (mul_one ε)))
  have hg_zero : g =ᵐ[μ] 0 := by
    let gL2 : Lp ℂ 2 μ := hg_memLp.toLp g
    have hgL2_zero : gL2 = 0 := norm_eq_zero.mp (le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by
        rw [zero_add]
        obtain ⟨c, _, hc_err, hc_cont, hc_memLp⟩ := hg_memLp.exists_hasCompactSupport_eLpNorm_sub_le
          ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
        let cL2 : Lp ℂ 2 μ := hc_memLp.toLp c
        have hinner_c : @inner ℂ _ _ cL2 gL2 = 0 := by
          rw [L2.inner_def, integral_congr_ae ((hc_memLp.coeFn_toLp.and hg_memLp.coeFn_toLp).mono
            fun x ⟨h1, h2⟩ ↦ show @inner ℂ _ _ (cL2 x) (gL2 x) = g x * star (c x) by
              rw [h1, h2, RCLike.inner_apply]; rfl)]
          exact horth_cont (fun x ↦ star (c x)) hc_cont.star
        have hnorm_sub : ‖gL2 - cL2‖ ≤ ε := by
          rw [show gL2 - cL2 = (hg_memLp.sub hc_memLp).toLp (g - c) from
            (MemLp.toLp_sub hg_memLp hc_memLp).symm, Lp.norm_toLp]
          exact ENNReal.toReal_le_of_le_ofReal hε.le hc_err
        have hsq : ‖gL2‖ ^ 2 ≤ ‖gL2‖ * ‖gL2 - cL2‖ := by
          rw [show ‖gL2‖ ^ 2 = ‖@inner ℂ _ _ gL2 gL2‖ by rw [inner_self_eq_norm_sq_to_K]; simp,
            show @inner ℂ _ _ gL2 gL2 = @inner ℂ _ _ (gL2 - cL2) gL2 by
              rw [inner_sub_left, hinner_c, sub_zero]]
          exact (norm_inner_le_norm (gL2 - cL2) gL2).trans_eq (mul_comm _ _)
        by_cases hg0 : ‖gL2‖ = 0 <;>
          [linarith; (have : 0 < ‖gL2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0); nlinarith)])
      (norm_nonneg _))
    exact hg_memLp.coeFn_toLp.symm.trans (show (gL2 : ℝ → ℂ) =ᵐ[μ] 0 by
      rw [hgL2_zero]; exact Lp.coeFn_zero ℂ 2 μ)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hg_zero] with x hx hgx
  have hw_pos : 0 < (1 - x ^ 2) ^ ((k : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by nlinarith [hx.1, hx.2]) _
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne') (by simpa [g, w] using hgx)
/-- Membership of the $n$-th normalized associated Legendre mode in $L^2((-1, 1); \mathbb{C})$. -/
theorem memLp_assocLegendreOrthonormal (m : ℤ) (n : ℕ) :
    MemLp (fun x : ℝ ↦ ((assocLegendreOrthonormal m n x : ℝ) : ℂ)) 2
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := ⟨by simp⟩
  have hcont : Continuous fun x : ℝ ↦ ((assocLegendreOrthonormal m n x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_assocLegendre (m.natAbs + n) m))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  exact (memLp_top_of_bound hcont.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
      hC x (Ioo_subset_Icc_self hx))).mono_exponent le_top
/-- The $n$-th normalized associated Legendre mode in $L^2((-1, 1); \mathbb{C})$. -/
def assocLegendreModeLp (m : ℤ) (n : ℕ) : Lp ℂ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
  (memLp_assocLegendreOrthonormal m n).toLp _
/-- Almost-everywhere evaluation of `assocLegendreModeLp m n`. -/
theorem coeFn_assocLegendreModeLp (m : ℤ) (n : ℕ) :
    (assocLegendreModeLp m n : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)]
      fun x ↦ ((assocLegendreOrthonormal m n x : ℝ) : ℂ) :=
  (memLp_assocLegendreOrthonormal m n).coeFn_toLp
/-- Orthonormality of `assocLegendreModeLp m` in $L^2((-1, 1); \mathbb{C})$. -/
theorem orthonormal_assocLegendreModeLp (m : ℤ) : Orthonormal ℂ (assocLegendreModeLp m) := by
  rw [orthonormal_iff_ite]; intro n₁ n₂; rw [L2.inner_def]
  have hreal : ∫ x in Set.Ioo (-1 : ℝ) 1,
      ((assocLegendreOrthonormal m n₁ x * assocLegendreOrthonormal m n₂ x : ℝ) : ℂ) =
      ((∫ x in Set.Ioo (-1 : ℝ) 1,
        assocLegendreOrthonormal m n₁ x * assocLegendreOrthonormal m n₂ x : ℝ) : ℂ) :=
    integral_ofReal
  rw [integral_congr_ae (((coeFn_assocLegendreModeLp m n₁).and
        (coeFn_assocLegendreModeLp m n₂)).mono fun x ⟨h1, h2⟩ ↦
      show @inner ℂ _ _ (assocLegendreModeLp m n₁ x) (assocLegendreModeLp m n₂ x) =
        ((assocLegendreOrthonormal m n₁ x * assocLegendreOrthonormal m n₂ x : ℝ) : ℂ) by
          rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]),
    hreal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_assocLegendreOrthonormal_mul]
  split_ifs <;> simp
/-- Explicit `HilbertBasis` of $L^2((-1, 1); \mathbb{C})$ formed by the normalized associated
Legendre modes $\{\sqrt{2\pi}\, N_{|m|+n, m}\, P_{|m|+n}^m : n \in \mathbb{N}\}$ for any
azimuthal order $m \in \mathbb{Z}$. -/
def assocLegendreHilbertBasis (m : ℤ) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_assocLegendreModeLp m) <| by
    rw [Submodule.eq_bot_iff]; intro f hf
    refine Lp.ext ((ae_eq_zero_of_forall_integral_assocLegendre_eq_zero m (Lp.memLp f) fun n ↦ ?_)
      |>.trans (Lp.coeFn_zero ℂ 2 _).symm)
    have hi : @inner ℂ _ _ (assocLegendreModeLp m n) f = 0 :=
      hf (assocLegendreModeLp m n) (Submodule.subset_span ⟨n, rfl⟩)
    rw [L2.inner_def, integral_congr_ae ((coeFn_assocLegendreModeLp m n).mono fun x hx ↦
        show @inner ℂ _ _ (assocLegendreModeLp m n x) (f x) =
          ((Real.sqrt (2 * π) * normFactor (m.natAbs + n) m : ℝ) : ℂ) *
            ((f : ℝ → ℂ) x * ((Real.assocLegendre (m.natAbs + n) m x : ℝ) : ℂ)) by
          rw [hx, RCLike.inner_apply, Complex.conj_ofReal, assocLegendreOrthonormal_def]
          push_cast; ring),
      integral_const_mul] at hi
    have hm : |m| ≤ ((m.natAbs + n : ℕ) : ℤ) := by rw [← Int.natCast_natAbs, Nat.cast_add]; omega
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)).ne' (normFactor_pos hm).ne'))
      (by rw [hi, mul_zero])
/-- Coercion of `assocLegendreHilbertBasis m` recovers `assocLegendreModeLp m`. -/
@[simp] theorem coe_assocLegendreHilbertBasis (m : ℤ) :
    ⇑(assocLegendreHilbertBasis m) = assocLegendreModeLp m :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

-- ## Non-vacuity witnesses

/-- Concrete witness: the zonal Coulomb integral at $\ell = 0$ equals $2$ and is nonzero. -/
theorem integral_legendre_zero_div_sqrt_eq_two :
    ∫ x in (-1 : ℝ)..1, (Polynomial.legendre 0).eval x / Real.sqrt (2 * (1 - x)) = 2 := by
  simpa using Polynomial.integral_legendre_div_sqrt_two_mul_one_sub 0
/-- Concrete witness: the $\ell = 0, m = 0$ modal Coulomb eigenvalue equation at
$\phi = \pi / 2$. -/
theorem integral_coulombModalKernel_zero_equator :
    ∫ φ' in (0 : ℝ)..π, coulombModalKernel 0 (π / 2) φ' *
        ((Real.assocLegendre 0 0 (Real.cos φ') : ℝ) : ℂ) * (Real.sin φ' : ℂ) = 2 := by
  simpa using integral_coulombModalKernel_mul_assocLegendre (ℓ := 0) (m := 0) (φ := π / 2)
    ⟨by positivity, by linarith [Real.pi_pos]⟩
/-- Concrete witness: the $0$-th basis vector of `assocLegendreHilbertBasis 0` has unit norm. -/
theorem norm_assocLegendreHilbertBasis_zero_zero : ‖assocLegendreHilbertBasis 0 0‖ = 1 :=
  (assocLegendreHilbertBasis 0).orthonormal.1 0

end SphericalHarmonic
