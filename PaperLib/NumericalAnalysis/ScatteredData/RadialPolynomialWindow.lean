module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.Polynomial

/-!
# Radial Polynomial Frequency Windows, Iterated Laplacians, and Separated-Set Packing Sums

This module develops self-contained analytic estimates for compactly supported radial polynomial
windows $(1 - \|u\|^2)_+^{2m}$ on the Euclidean unit ball $\overline{B(0, 1)} \subset \mathbb{R}^d$
together with inverse-power sums over separated scattered point sets:

1. **Univariate radial Laplacian operator (`RadialBasis.radialLaplacianPoly`)**: the polynomial
   differential operator $\mathcal{L}_d(P) = 2 d P' + 4 X P''$ representing the Euclidean Laplacian
   of $x \mapsto P(\|x\|^2)$, with linearity, $(1 - X)^2$-divisibility preservation, degree drop,
   and the exact top-order constant $\mathcal{L}_d^{[2m]}((1 - X)^{2m})$.
2. **Exact unit-ball polynomial integral (`RadialBasis.integral_closedBall_one_sub_norm_sq_pow`)**:
   explicit evaluation of $\int_{\overline{B(0, 1)}} (1 - \|u\|^2)^k\,\mathrm{d}u$ for all $d \ge 1$
   and $k \in \mathbb{N}$ via layer-cake Fubini and elementary one-dimensional integration by parts.
3. **Unit-ball radial Green identity and Fourier cosine decay
   (`RadialBasis.integral_closedBall_radialLaplacian_mul`,
   `RadialBasis.abs_integral_closedBall_one_sub_norm_sq_mul_cos_le`)**: coordinatewise Fubini
   integration by parts on the closed unit ball yields exact iterated Laplacian transfer against
   smooth test functions and an $O(\|v\|^{-2m})$ upper bound on the Fourier cosine transform of
   $(1 - \|u\|^2)^{2m}$ without Bessel asymptotics.
4. **Separated-set inverse-power packing bound (`RadialBasis.separated_inv_pow_sum_le`)**: volume
   ball packing combined with tail integration bounds $\sum_{j \ne i} \|x_j - x_i\|^{-p}$ for any
   finite $\delta$-separated configuration in $\mathbb{R}^d$ and integer $p > d$.

## Main declarations

* `RadialBasis.radialLaplacianPoly`, `RadialBasis.radialLaplacianPoly_def`,
  `RadialBasis.dvd_radialLaplacianPoly`, `RadialBasis.dvd_radialLaplacianPoly_iterate`,
  `RadialBasis.radialLaplacianPoly_iterate_one_sub_X_pow`.
* `RadialBasis.integral_closedBall_one_sub_norm_sq_pow`.
* `RadialBasis.integral_closedBall_radialLaplacian_mul`,
  `RadialBasis.abs_integral_closedBall_one_sub_norm_sq_mul_cos_le`.
* `RadialBasis.separated_inv_pow_sum_le`.

## References

* Andreas Oslandsbotn, Zeljko Kereta, Valeriya Naumova, Yoav Freund, Alexander Cloninger,
  *StreaMRAK a Streaming Multi-Resolution Adaptive Kernel Algorithm*, arXiv:2108.10411 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set Filter Polynomial
open scoped InnerProductSpace

namespace RadialBasis

/-! ### 1. Univariate Radial Laplacian Operator on Polynomials -/

section RadialLaplacianPoly

/-- The univariate polynomial differential operator
$\mathcal{L}_d(P) = 2 d P' + 4 X P''$, representing the Euclidean Laplacian $\Delta(x \mapsto
P(\|x\|^2)) = (\mathcal{L}_d P)(\|x\|^2)$ in dimension $d$. -/
noncomputable def radialLaplacianPoly (d : ℕ) (P : ℝ[X]) : ℝ[X] :=
  Polynomial.C (2 * (d : ℝ)) * Polynomial.derivative P +
    Polynomial.C 4 * Polynomial.X * Polynomial.derivative (Polynomial.derivative P)

/-- Definitional formula for `RadialBasis.radialLaplacianPoly`. -/
theorem radialLaplacianPoly_def (d : ℕ) (P : ℝ[X]) :
    radialLaplacianPoly d P =
      Polynomial.C (2 * (d : ℝ)) * Polynomial.derivative P +
        Polynomial.C 4 * Polynomial.X * Polynomial.derivative (Polynomial.derivative P) := rfl

private lemma radialLaplacianPoly_add (d : ℕ) (P Q : ℝ[X]) :
    radialLaplacianPoly d (P + Q) = radialLaplacianPoly d P + radialLaplacianPoly d Q := by
  simp only [radialLaplacianPoly_def, derivative_add]
  ring

private lemma radialLaplacianPoly_smul (d : ℕ) (c : ℝ) (P : ℝ[X]) :
    radialLaplacianPoly d (Polynomial.C c * P) = Polynomial.C c * radialLaplacianPoly d P := by
  simp only [radialLaplacianPoly_def, derivative_C_mul]
  ring

private lemma radialLaplacianPoly_zero (d : ℕ) : radialLaplacianPoly d 0 = 0 := by
  simp [radialLaplacianPoly_def]

private lemma radialLaplacianPoly_C (d : ℕ) (c : ℝ) :
    radialLaplacianPoly d (Polynomial.C c) = 0 := by
  simp [radialLaplacianPoly_def]

private lemma radialLaplacianPoly_X_pow (d k : ℕ) :
    radialLaplacianPoly d (Polynomial.X ^ (k + 1)) =
      Polynomial.C (4 * ((k + 1 : ℕ) : ℝ) * ((d : ℝ) / 2 + (k : ℝ))) * Polynomial.X ^ k := by
  rw [radialLaplacianPoly_def, derivative_X_pow]
  rcases k with _ | k
  · simp only [zero_add, Nat.sub_self, Nat.cast_one, Nat.cast_zero, pow_zero, mul_one, add_zero,
      C_1, derivative_one, mul_zero]
    congr 1
    ring
  · rw [Nat.add_sub_cancel, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel]
    have h1 : Polynomial.C (2 * (d : ℝ)) * (Polynomial.C (((k + 1 + 1 : ℕ) : ℝ)) *
        Polynomial.X ^ (k + 1)) =
        Polynomial.C (2 * (d : ℝ) * ((k + 2 : ℕ) : ℝ)) * Polynomial.X ^ (k + 1) := by
      rw [← mul_assoc, ← C_mul]
    have h2 : Polynomial.C 4 * Polynomial.X *
        (Polynomial.C (((k + 1 + 1 : ℕ) : ℝ)) *
          (Polynomial.C (((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k)) =
        Polynomial.C (4 * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ (k + 1) := by
      have hx : (Polynomial.X : ℝ[X]) * Polynomial.X ^ k = Polynomial.X ^ (k + 1) :=
        (pow_succ' _ _).symm
      calc Polynomial.C 4 * Polynomial.X *
              (Polynomial.C (((k + 1 + 1 : ℕ) : ℝ)) *
                (Polynomial.C (((k + 1 : ℕ) : ℝ)) * Polynomial.X ^ k))
          = (Polynomial.C 4 * Polynomial.C (((k + 2 : ℕ) : ℝ)) *
              Polynomial.C (((k + 1 : ℕ) : ℝ))) * (Polynomial.X * Polynomial.X ^ k) := by ring
        _ = Polynomial.C (4 * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
              Polynomial.X ^ (k + 1) := by rw [hx, ← C_mul, ← C_mul]
    rw [h1, h2, ← add_mul, ← C_add]
    congr 2
    push_cast
    ring

private lemma radialLaplacianPoly_iterate_add (d r : ℕ) (P Q : ℝ[X]) :
    (radialLaplacianPoly d)^[r] (P + Q) =
      (radialLaplacianPoly d)^[r] P + (radialLaplacianPoly d)^[r] Q := by
  induction r generalizing P Q with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply, radialLaplacianPoly_add, ih]

private lemma radialLaplacianPoly_iterate_C_mul (d r : ℕ) (c : ℝ) (P : ℝ[X]) :
    (radialLaplacianPoly d)^[r] (Polynomial.C c * P) =
      Polynomial.C c * (radialLaplacianPoly d)^[r] P := by
  induction r generalizing P with
  | zero => rfl
  | succ r ih =>
    simp only [Function.iterate_succ_apply, radialLaplacianPoly_smul, ih]

private lemma radialLaplacianPoly_iterate_zero (d r : ℕ) :
    (radialLaplacianPoly d)^[r] 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply, radialLaplacianPoly_zero, ih]

private lemma radialLaplacianPoly_iterate_X_pow_eq_zero (d : ℕ) :
    ∀ {r k : ℕ}, k < r → (radialLaplacianPoly d)^[r] (Polynomial.X ^ k) = 0 := by
  intro r
  induction r with
  | zero => intro k hk; omega
  | succ r ih =>
    intro k hk
    rcases k with _ | k
    · simp only [pow_zero, Function.iterate_succ_apply,
        show (1 : ℝ[X]) = Polynomial.C 1 from C_1.symm, radialLaplacianPoly_C,
        radialLaplacianPoly_iterate_zero]
    · have hkr : k < r := Nat.lt_of_succ_lt_succ hk
      simp only [Function.iterate_succ_apply, radialLaplacianPoly_X_pow,
        radialLaplacianPoly_iterate_C_mul, ih hkr, mul_zero]

private lemma radialLaplacianPoly_iterate_X_pow_self (d r : ℕ) :
    (radialLaplacianPoly d)^[r] (Polynomial.X ^ r) =
      Polynomial.C (4 ^ r * (r.factorial : ℝ) *
        ∏ j ∈ Finset.range r, ((d : ℝ) / 2 + (j : ℝ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply, radialLaplacianPoly_X_pow,
      radialLaplacianPoly_iterate_C_mul, ih, ← C_mul]
    congr 1
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    ring

private lemma dvd_derivative_of_one_sub_X_pow_dvd {p : ℕ} {P : ℝ[X]}
    (h : (1 - Polynomial.X) ^ (p + 1) ∣ P) :
    (1 - Polynomial.X) ^ p ∣ Polynomial.derivative P := by
  rcases h with ⟨Q, rfl⟩
  rw [derivative_mul, derivative_pow, Nat.add_sub_cancel]
  have hd : Polynomial.derivative (1 - Polynomial.X : ℝ[X]) = -1 := by simp
  rw [hd]
  refine dvd_add ?_ ?_
  · exact ⟨-(Polynomial.C ((p + 1 : ℕ) : ℝ) * Q), by ring⟩
  · exact ⟨(1 - Polynomial.X) * Polynomial.derivative Q, by rw [pow_succ]; ring⟩

/-- **Divisibility preservation under `radialLaplacianPoly`**: if $(1 - X)^{p + 2} \mid P$, then
$(1 - X)^p \mid \mathcal{L}_d(P)$. -/
theorem dvd_radialLaplacianPoly (d p : ℕ) {P : ℝ[X]}
    (h : (1 - Polynomial.X) ^ (p + 2) ∣ P) :
    (1 - Polynomial.X) ^ p ∣ radialLaplacianPoly d P := by
  have h1 : (1 - Polynomial.X) ^ (p + 1) ∣ Polynomial.derivative P :=
    dvd_derivative_of_one_sub_X_pow_dvd h
  have h2 : (1 - Polynomial.X) ^ p ∣ Polynomial.derivative (Polynomial.derivative P) :=
    dvd_derivative_of_one_sub_X_pow_dvd h1
  have h1' : (1 - Polynomial.X) ^ p ∣ Polynomial.derivative P :=
    (pow_dvd_pow _ (Nat.le_succ p)).trans h1
  rw [radialLaplacianPoly_def]
  exact dvd_add (dvd_mul_of_dvd_right h1' _) (dvd_mul_of_dvd_right h2 _)

/-- **Iterated divisibility for the window polynomial**: for every $r \le m$,
$(1 - X)^{2 m - 2 r}$ divides $\mathcal{L}_d^{[r]}((1 - X)^{2 m})$. -/
theorem dvd_radialLaplacianPoly_iterate (d m : ℕ) :
    ∀ {r : ℕ}, r ≤ m →
      (1 - Polynomial.X) ^ (2 * m - 2 * r) ∣
        (radialLaplacianPoly d)^[r] ((1 - Polynomial.X) ^ (2 * m)) := by
  intro r
  induction r with
  | zero =>
    intro _
    simp
  | succ r ih =>
    intro hr
    rw [Function.iterate_succ_apply']
    have hprev := ih (by omega)
    have hsub : 2 * m - 2 * r = (2 * m - 2 * (r + 1)) + 2 := by omega
    rw [hsub] at hprev
    exact dvd_radialLaplacianPoly d (2 * m - 2 * (r + 1)) hprev

/-- **Exact top-order iterated radial Laplacian of $(1 - X)^{2m}$**:
$$\mathcal{L}_d^{[2 m]}\bigl((1 - X)^{2 m}\bigr)
  = 4^{2 m} (2 m)! \prod_{j = 0}^{2 m - 1} \left(\frac{d}{2} + j\right)$$
as a constant polynomial. -/
theorem radialLaplacianPoly_iterate_one_sub_X_pow (d m : ℕ) :
    (radialLaplacianPoly d)^[2 * m] ((1 - Polynomial.X) ^ (2 * m)) =
      Polynomial.C (4 ^ (2 * m) * ((2 * m).factorial : ℝ) *
        ∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + (j : ℝ))) := by
  have hexp : (1 - Polynomial.X : ℝ[X]) ^ (2 * m) =
      ∑ k ∈ Finset.range (2 * m + 1),
        Polynomial.C (((-1 : ℝ) ^ k) * ((2 * m).choose k : ℝ)) * Polynomial.X ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow,
      show (-1 : ℝ[X]) = Polynomial.C (-1 : ℝ) by simp, ← C_pow, ← C_eq_natCast,
      mul_right_comm, ← C_mul]
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]),
      (radialLaplacianPoly d)^[2 * m] (∑ k ∈ s, f k) =
        ∑ k ∈ s, (radialLaplacianPoly d)^[2 * m] (f k) := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [radialLaplacianPoly_iterate_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, radialLaplacianPoly_iterate_add, ih, Finset.sum_insert ha]
  rw [hexp, hsum, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range (2 * m),
      (radialLaplacianPoly d)^[2 * m]
        (Polynomial.C (((-1 : ℝ) ^ k) * ((2 * m).choose k : ℝ)) * Polynomial.X ^ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [radialLaplacianPoly_iterate_C_mul,
      radialLaplacianPoly_iterate_X_pow_eq_zero d (Finset.mem_range.mp hk), mul_zero]
  rw [hlow, zero_add, radialLaplacianPoly_iterate_C_mul,
    radialLaplacianPoly_iterate_X_pow_self]
  have hsign : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow (even_two_mul m)
  rw [hsign, Nat.choose_self, Nat.cast_one, mul_one, C_1, one_mul]

end RadialLaplacianPoly

/-! ### 2. Exact Unit-Ball Integral of `(1 - ‖u‖ ^ 2) ^ k` -/

section UnitBallIntegral

private lemma intervalIntegral_one_sub_pow_mul_rpow (k : ℕ) :
    ∀ {a : ℝ}, 1 < a →
      ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ (a - 1) =
        (k.factorial : ℝ) / ∏ j ∈ Finset.range (k + 1), (a + (j : ℝ)) := by
  induction k with
  | zero =>
    intro a ha
    have ha1 : (-1 : ℝ) < a - 1 := by linarith
    have ha0 : a ≠ 0 := by linarith
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add,
      Finset.prod_range_one, Nat.cast_zero, add_zero]
    rw [integral_rpow (Or.inl ha1), sub_add_cancel, Real.one_rpow, Real.zero_rpow ha0, sub_zero]
  | succ k ih =>
    intro a ha
    have ha_pos : 0 < a := by linarith
    have ha1_pos : 0 < a - 1 := by linarith
    let u : ℝ → ℝ := fun t ↦ (1 - t) ^ (k + 1)
    let u' : ℝ → ℝ := fun t ↦ -((k + 1 : ℕ) : ℝ) * (1 - t) ^ k
    let v : ℝ → ℝ := fun t ↦ t ^ a / a
    let v' : ℝ → ℝ := fun t ↦ t ^ (a - 1)
    have hu_cont : ContinuousOn u (uIcc 0 1) := by dsimp only [u]; fun_prop
    have hv_cont : ContinuousOn v (uIcc 0 1) :=
      (Continuous.continuousOn (Real.continuous_rpow_const ha_pos.le)).div_const a
    have hu_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      convert h1.pow (k + 1) using 1
      dsimp only [u']
      push_cast
      ring
    have hv_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' x) x := by
      intro x hx
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * x ^ (a - 1)) x := by
        simpa using Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
      convert h1.div_const a using 1
      dsimp only [v']
      field_simp [ha_pos.ne']
    have hu'_int : IntervalIntegrable u' volume 0 1 :=
      (Continuous.intervalIntegrable (by dsimp only [u']; fun_prop) 0 1)
    have hv'_int : IntervalIntegrable v' volume 0 1 :=
      (Real.continuous_rpow_const ha1_pos.le).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
    have hu1 : u 1 = 0 := by simp [u]
    have hv0 : v 0 = 0 := by simp [v, Real.zero_rpow ha_pos.ne']
    rw [hu1, hv0, zero_mul, mul_zero, sub_self, zero_sub] at hibp
    have hrhs : ∫ x in (0 : ℝ)..1, u' x * v x =
        -(((k + 1 : ℕ) : ℝ) / a) * ∫ x in (0 : ℝ)..1, (1 - x) ^ k * x ^ ((a + 1) - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [u', v]
      rw [add_sub_cancel_right]
      ring
    rw [hrhs, neg_mul, neg_neg, ih (by linarith)] at hibp
    have hprod : ∏ j ∈ Finset.range (k + 2), (a + (j : ℝ)) =
        a * ∏ j ∈ Finset.range (k + 1), (a + 1 + (j : ℝ)) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hibp, hprod, Nat.factorial_succ]
    push_cast
    ring

/-- **Exact unit-ball integral of $(1 - \|u\|^2)^k$**: for every dimension $d \ge 1$ and integer
$k \in \mathbb{N}$,
$$\int_{\overline{B(0, 1)} \subset \mathbb{R}^d} (1 - \|u\|^2)^k\,\mathrm{d}u
  = \frac{\pi^{d / 2}}{\Gamma(d / 2 + 1)} \cdot
    \frac{k!}{\prod_{j = 1}^k (d / 2 + j)}.$$ -/
theorem integral_closedBall_one_sub_norm_sq_pow {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, (1 - ‖u‖ ^ 2) ^ k =
      (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
        ((k.factorial : ℝ) / ∏ j ∈ Finset.range k, ((d : ℝ) / 2 + 1 + (j : ℝ))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hVd_nn : 0 ≤ Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  have hvol_ball : ∀ r : ℝ, 0 ≤ r →
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
        r ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by
    intro r hr
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hVd_nn]
  have hvol_closed :
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal =
        Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal hVd_nn]
  rcases k with _ | k
  · simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_range_zero, div_one, Measure.real_def, hvol_closed]
  · let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
    let g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun u t ↦
      if ‖u‖ ^ 2 < t then ((k + 1 : ℕ) : ℝ) * (1 - t) ^ k else 0
    have hlayer : ∀ u ∈ B, (1 - ‖u‖ ^ 2) ^ (k + 1) = ∫ t in Ioo (0 : ℝ) 1, g u t := by
      intro u hu
      have hu_le : ‖u‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hu
      have hu2_le : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      have hu2_nn : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
      have hset : ∫ t in Ioo (0 : ℝ) 1, g u t =
          ∫ t in Ioo (‖u‖ ^ 2) 1, ((k + 1 : ℕ) : ℝ) * (1 - t) ^ k := by
        have hsub : Ioo (‖u‖ ^ 2) 1 ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨lt_of_le_of_lt hu2_nn ht.1, ht.2⟩
        have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1,
            g u t = (Ioo (‖u‖ ^ 2) 1).indicator
              (fun s : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (1 - s) ^ k) t := by
          intro t ht
          by_cases hlt : ‖u‖ ^ 2 < t
          · simp [g, hlt, Set.mem_Ioo.mpr ⟨hlt, ht.2⟩]
          · simp [g, hlt, show t ∉ Ioo (‖u‖ ^ 2) 1 from fun h ↦ hlt h.1]
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
          setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
      have hderiv : ∀ t ∈ uIcc (‖u‖ ^ 2) 1,
          HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * (1 - t) ^ k) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        convert (h1.pow (k + 1)).neg using 1
        push_cast
        ring
      have hint : IntervalIntegrable (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (1 - t) ^ k)
          volume (‖u‖ ^ 2) 1 := (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [hset, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hu2_le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    have hmeas_set : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ^ 2 < p.2} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have hg_meas : Measurable (Function.uncurry g) :=
      Measurable.ite hmeas_set (by fun_prop) measurable_const
    have hg_int : Integrable (Function.uncurry g)
        ((volume.restrict B).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      have : IsFiniteMeasure (volume.restrict B) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      have : IsFiniteMeasure ((volume.prod volume).restrict (B ×ˢ Ioo (0 : ℝ) 1)) := by
        rw [← Measure.prod_restrict]; infer_instance
      rw [Measure.prod_restrict]
      refine Integrable.of_bound hg_meas.aestronglyMeasurable (((k + 1 : ℕ) : ℝ)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_closedBall.prod measurableSet_Ioo)] with p hp
      dsimp only [Function.uncurry, g]
      split_ifs with hlt
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow,
          abs_of_nonneg (by linarith [hp.2.2])]
        have hle1 : (1 - p.2) ^ k ≤ 1 := pow_le_one₀ (by linarith [hp.2.2]) (by linarith [hp.2.1])
        calc ((k + 1 : ℕ) : ℝ) * (1 - p.2) ^ k ≤ ((k + 1 : ℕ) : ℝ) * 1 := by gcongr
          _ = ((k + 1 : ℕ) : ℝ) := mul_one _
      · rw [norm_zero]; positivity
    have hswap := MeasureTheory.integral_integral_swap hg_int
    have hinner : ∀ t ∈ Ioo (0 : ℝ) 1,
        ∫ u in B, g u t =
          ((k + 1 : ℕ) : ℝ) * (1 - t) ^ k *
            (t ^ ((d : ℝ) / 2) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) := by
      intro t ht
      have ht_pos : 0 < t := ht.1
      have ht_le1 : t ≤ 1 := ht.2.le
      have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t) ⊆ B := by
        intro u hu
        simp only [Metric.mem_ball, dist_zero_right] at hu
        simp only [B, Metric.mem_closedBall, dist_zero_right]
        exact hu.le.trans (Real.sqrt_le_one.mpr ht_le1)
      have hcongr : ∀ u ∈ B,
          g u t = (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t)).indicator
            (fun _ ↦ ((k + 1 : ℕ) : ℝ) * (1 - t) ^ k) u := by
        intro u _
        have hiff : ‖u‖ ^ 2 < t ↔ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t) := by
          rw [Metric.mem_ball, dist_zero_right]
          constructor
          · intro h
            calc ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u)).symm
              _ < Real.sqrt t := Real.sqrt_lt_sqrt (sq_nonneg _) h
          · intro h
            have hsq := sq_lt_sq' (by linarith [norm_nonneg u, Real.sqrt_nonneg t]) h
            rwa [Real.sq_sqrt ht_pos.le] at hsq
        by_cases h : ‖u‖ ^ 2 < t
        · simp [g, h, hiff.mp h]
        · simp [g, h, show u ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t) from
            fun hm ↦ h (hiff.mpr hm)]
      rw [setIntegral_congr_fun measurableSet_closedBall hcongr,
        setIntegral_indicator measurableSet_ball, inter_eq_right.mpr hsub,
        setIntegral_const, smul_eq_mul, Measure.real_def, hvol_ball _ (Real.sqrt_nonneg t)]
      have hsqrt_pow : Real.sqrt t ^ d = t ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) d,
          ← Real.rpow_mul ht_pos.le]
        congr 1; ring
      rw [hsqrt_pow]
      ring
    calc ∫ u in B, (1 - ‖u‖ ^ 2) ^ (k + 1)
        = ∫ u in B, ∫ t in Ioo (0 : ℝ) 1, g u t :=
          setIntegral_congr_fun measurableSet_closedBall hlayer
      _ = ∫ t in Ioo (0 : ℝ) 1, ∫ u in B, g u t := hswap
      _ = ∫ t in Ioo (0 : ℝ) 1,
            ((k + 1 : ℕ) : ℝ) * (1 - t) ^ k *
              (t ^ ((d : ℝ) / 2) * (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) :=
          setIntegral_congr_fun measurableSet_Ioo hinner
      _ = (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * ((k + 1 : ℕ) : ℝ) *
            ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ k * t ^ (((d : ℝ) / 2 + 1) - 1) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
          rw [add_sub_cancel_right]; ring
      _ = (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) * ((k + 1 : ℕ) : ℝ) *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ k * t ^ (((d : ℝ) / 2 + 1) - 1) := by
          rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            intervalIntegral.integral_of_le zero_le_one]
      _ = (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
            (((k + 1).factorial : ℝ) /
              ∏ j ∈ Finset.range (k + 1), ((d : ℝ) / 2 + 1 + (j : ℝ))) := by
          have ha : (1 : ℝ) < (d : ℝ) / 2 + 1 := by
            have hd' : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
            linarith
          rw [intervalIntegral_one_sub_pow_mul_rpow k ha, Nat.factorial_succ]
          push_cast
          ring

end UnitBallIntegral

/-! ### 3. Unit-Ball Radial Green Identity and Fourier Cosine Decay -/

section RadialGreenAndDecay

private lemma isCompact_unitBall_pi (d : ℕ) :
    IsCompact {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 ≤ 1} := by
  have hclosed : IsClosed {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have hsub : {x : Fin d → ℝ | ∑ i : Fin d, x i ^ 2 ≤ 1} ⊆
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1 := by
    intro x hx i _
    have hi : x i ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
    exact abs_le.mp (by nlinarith [sq_abs (x i), abs_nonneg (x i)])
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma hasDerivAt_sum_sq_update {d : ℕ} (i : Fin d) (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ j : Fin d, (Function.update x i s j) ^ 2) (2 * t) t := by
  have heq : (fun s : ℝ ↦ ∑ j : Fin d, (Function.update x i s j) ^ 2) =
      fun s : ℝ ↦ s ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
    ext s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [heq]
  simpa using (hasDerivAt_pow 2 t).add_const (∑ j ∈ Finset.univ.erase i, (x j) ^ 2)

private lemma hasDerivAt_radialPoly_update {d : ℕ} (P : ℝ[X]) (i : Fin d) (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ P.eval (∑ j : Fin d, (Function.update x i s j) ^ 2))
      (2 * t * P.derivative.eval (∑ j : Fin d, (Function.update x i t j) ^ 2)) t :=
  ((P.hasDerivAt _).comp t (hasDerivAt_sum_sq_update i x t)).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_radialPoly_first_update {d : ℕ} (P : ℝ[X]) (i : Fin d)
    (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ 2 * s * P.derivative.eval (∑ j : Fin d, (Function.update x i s j) ^ 2))
      (2 * P.derivative.eval (∑ j : Fin d, (Function.update x i t j) ^ 2) +
        4 * t ^ 2 * P.derivative.derivative.eval (∑ j : Fin d, (Function.update x i t j) ^ 2))
      t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have h2 := hasDerivAt_radialPoly_update P.derivative i x t
  exact (h1.mul h2).congr_deriv (by ring)

private lemma integral_unitBall_coord_ibp {d' : ℕ} (i : Fin (d' + 1))
    (P : ℝ[X]) (hP : (1 - Polynomial.X) ^ 2 ∣ P)
    (h : (Fin (d' + 1) → ℝ) → ℝ) (h₁ h₂ : (Fin (d' + 1) → ℝ) → ℝ)
    (hh_cont : Continuous h) (hh₁_cont : Continuous h₁) (hh₂_cont : Continuous h₂)
    (hh₁ : ∀ x t, HasDerivAt (fun s ↦ h (Function.update x i s)) (h₁ (Function.update x i t)) t)
    (hh₂ : ∀ x t, HasDerivAt (fun s ↦ h₁ (Function.update x i s)) (h₂ (Function.update x i t)) t) :
    ∫ x in {x : Fin (d' + 1) → ℝ | ∑ j, x j ^ 2 ≤ 1},
        (2 * P.derivative.eval (∑ j, x j ^ 2) +
          4 * x i ^ 2 * P.derivative.derivative.eval (∑ j, x j ^ 2)) * h x =
      ∫ x in {x : Fin (d' + 1) → ℝ | ∑ j, x j ^ 2 ≤ 1},
        P.eval (∑ j, x j ^ 2) * h₂ x := by
  have hP1 : P.eval 1 = 0 := by rcases hP with ⟨Q, rfl⟩; simp
  have hP'1 : P.derivative.eval 1 = 0 := by
    rcases dvd_derivative_of_one_sub_X_pow_dvd hP with ⟨Q, hQ⟩
    rw [hQ]; simp
  let B : Set (Fin (d' + 1) → ℝ) := {x | ∑ j, x j ^ 2 ≤ 1}
  have hB_meas : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hB_compact : IsCompact B := isCompact_unitBall_pi (d' + 1)
  let F : (Fin (d' + 1) → ℝ) → ℝ := fun x ↦
    (2 * P.derivative.eval (∑ j, x j ^ 2) +
      4 * x i ^ 2 * P.derivative.derivative.eval (∑ j, x j ^ 2)) * h x
  let G : (Fin (d' + 1) → ℝ) → ℝ := fun x ↦ P.eval (∑ j, x j ^ 2) * h₂ x
  have hF_cont : Continuous F := by
    dsimp only [F]
    exact ((continuous_const.mul (P.derivative.continuous.comp (by fun_prop))).add
      ((continuous_const.mul ((continuous_apply i).pow 2)).mul
        (P.derivative.derivative.continuous.comp (by fun_prop)))).mul hh_cont
  have hG_cont : Continuous G := (P.continuous.comp (by fun_prop)).mul hh₂_cont
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) ↦ ℝ) i
  have hF_int : Integrable (B.indicator F) :=
    (hF_cont.continuousOn.integrableOn_compact hB_compact).integrable_indicator hB_meas
  have hG_int : Integrable (B.indicator G) :=
    (hG_cont.continuousOn.integrableOn_compact hB_compact).integrable_indicator hB_meas
  have hF_pull : ∫ x in B, F x = ∫ p : ℝ × (Fin d' → ℝ), B.indicator F (e.symm p) := by
    rw [← MeasureTheory.integral_indicator hB_meas]
    exact (hmp.symm.integral_comp' (B.indicator F)).symm
  have hG_pull : ∫ x in B, G x = ∫ p : ℝ × (Fin d' → ℝ), B.indicator G (e.symm p) := by
    rw [← MeasureTheory.integral_indicator hB_meas]
    exact (hmp.symm.integral_comp' (B.indicator G)).symm
  have hF_prod : Integrable (fun p : ℝ × (Fin d' → ℝ) ↦ B.indicator F (e.symm p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
  have hG_prod : Integrable (fun p : ℝ × (Fin d' → ℝ) ↦ B.indicator G (e.symm p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG_int
  rw [hF_pull, hG_pull, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hF_prod,
    MeasureTheory.integral_prod_symm _ hG_prod]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  let r2 : ℝ := ∑ k : Fin d', y k ^ 2
  have hsum_ins : ∀ t : ℝ, ∑ j : Fin (d' + 1), (e.symm (t, y) j) ^ 2 = t ^ 2 + r2 := by
    intro t
    change ∑ j : Fin (d' + 1), (Fin.insertNth (α := fun _ ↦ ℝ) i t y j) ^ 2 =
      t ^ 2 + ∑ k : Fin d', y k ^ 2
    rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.insertNth_apply_succAbove]
  have hupd : ∀ t : ℝ, Function.update (e.symm (0, y)) i t = e.symm (t, y) := by
    intro t
    ext j
    change Function.update (Fin.insertNth (α := fun _ ↦ ℝ) i 0 y) i t j =
      Fin.insertNth (α := fun _ ↦ ℝ) i t y j
    by_cases hj : j = i
    · subst hj; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp
  by_cases hr : 1 ≤ r2
  · have hzero : ∀ (H : (Fin (d' + 1) → ℝ) → ℝ),
        ∫ t : ℝ, B.indicator H (e.symm (t, y)) = 0 := by
      intro H
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with t ht
      have hnotmem : e.symm (t, y) ∉ B := by
        simp only [B, Set.mem_ofPred_eq, hsum_ins, not_le]
        have : 0 < t ^ 2 := sq_pos_of_ne_zero ht
        linarith
      simp [hnotmem]
    rw [hzero F, hzero G]
  · push Not at hr
    let s : ℝ := Real.sqrt (1 - r2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = 1 - r2 := Real.sq_sqrt (by linarith)
    have hmem_iff : ∀ t : ℝ, e.symm (t, y) ∈ B ↔ t ∈ Icc (-s) s := by
      intro t
      simp only [B, Set.mem_ofPred_eq, hsum_ins, mem_Icc]
      constructor
      · intro hle
        have ht2 : t ^ 2 ≤ s ^ 2 := by linarith
        exact abs_le.mp (by nlinarith [sq_abs t, abs_nonneg t, hs_pos.le])
      · intro ⟨h1, h2⟩
        have ht2 : t ^ 2 ≤ s ^ 2 := by nlinarith
        linarith
    have hslice : ∀ (H : (Fin (d' + 1) → ℝ) → ℝ),
        ∫ t : ℝ, B.indicator H (e.symm (t, y)) = ∫ t in (-s)..s, H (e.symm (t, y)) := by
      intro H
      have hind : (fun t : ℝ ↦ B.indicator H (e.symm (t, y))) =
          (Icc (-s) s).indicator (fun t : ℝ ↦ H (e.symm (t, y))) := by
        ext t
        by_cases ht : t ∈ Icc (-s) s
        · simp [Set.indicator, ht, (hmem_iff t).mpr ht]
        · simp [Set.indicator, ht, show e.symm (t, y) ∉ B from fun hm ↦ ht ((hmem_iff t).mp hm)]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith)]
    rw [hslice F, hslice G]
    let x0 : Fin (d' + 1) → ℝ := e.symm (0, y)
    let u0 : ℝ → ℝ := fun t ↦ P.eval (t ^ 2 + r2)
    let u1 : ℝ → ℝ := fun t ↦ 2 * t * P.derivative.eval (t ^ 2 + r2)
    let u2 : ℝ → ℝ := fun t ↦
      2 * P.derivative.eval (t ^ 2 + r2) + 4 * t ^ 2 * P.derivative.derivative.eval (t ^ 2 + r2)
    let v0 : ℝ → ℝ := fun t ↦ h (e.symm (t, y))
    let v1 : ℝ → ℝ := fun t ↦ h₁ (e.symm (t, y))
    let v2 : ℝ → ℝ := fun t ↦ h₂ (e.symm (t, y))
    have hu0_d : ∀ t ∈ uIcc (-s) s, HasDerivAt u0 (u1 t) t := by
      intro t _
      have hd := hasDerivAt_radialPoly_update P i x0 t
      have hfun : (fun s : ℝ ↦ P.eval (∑ j, (Function.update x0 i s j) ^ 2)) = u0 := by
        ext s; simp only [x0, hupd, hsum_ins, u0]
      rw [hfun, hupd, hsum_ins] at hd; exact hd
    have hu1_d : ∀ t ∈ uIcc (-s) s, HasDerivAt u1 (u2 t) t := by
      intro t _
      have hd := hasDerivAt_radialPoly_first_update P i x0 t
      have hfun : (fun s : ℝ ↦ 2 * s * P.derivative.eval (∑ j, (Function.update x0 i s j) ^ 2)) =
          u1 := by ext s; simp only [x0, hupd, hsum_ins, u1]
      rw [hfun, hupd, hsum_ins] at hd; exact hd
    have hv0_d : ∀ t ∈ uIcc (-s) s, HasDerivAt v0 (v1 t) t := by
      intro t _
      have hd := hh₁ x0 t
      have hfun : (fun s : ℝ ↦ h (Function.update x0 i s)) = v0 := by
        ext s; simp only [x0, hupd, v0]
      rw [hfun, hupd] at hd; exact hd
    have hv1_d : ∀ t ∈ uIcc (-s) s, HasDerivAt v1 (v2 t) t := by
      intro t _
      have hd := hh₂ x0 t
      have hfun : (fun s : ℝ ↦ h₁ (Function.update x0 i s)) = v1 := by
        ext s; simp only [x0, hupd, v1]
      rw [hfun, hupd] at hd; exact hd
    have hins_cont : Continuous (fun t : ℝ ↦ e.symm (t, y)) := by
      change Continuous (fun t : ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i t y)
      rw [continuous_pi_iff]
      intro j
      by_cases hj : j = i
      · subst hj; simp only [Fin.insertNth_apply_same]; exact continuous_id
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simpa [Fin.insertNth_apply_succAbove] using continuous_const
    have hu1_int : IntervalIntegrable u1 volume (-s) s :=
      ((continuous_const.mul continuous_id).mul
        (P.derivative.continuous.comp (by fun_prop))).intervalIntegrable _ _
    have hu2_int : IntervalIntegrable u2 volume (-s) s :=
      (((continuous_const.mul (P.derivative.continuous.comp (by fun_prop))).add
        ((continuous_const.mul (continuous_pow 2)).mul
          (P.derivative.derivative.continuous.comp (by fun_prop))))).intervalIntegrable _ _
    have hv1_int : IntervalIntegrable v1 volume (-s) s :=
      (hh₁_cont.comp hins_cont).intervalIntegrable _ _
    have hv2_int : IntervalIntegrable v2 volume (-s) s :=
      (hh₂_cont.comp hins_cont).intervalIntegrable _ _
    have hu0_pos : u0 s = 0 := by simp [u0, hs_sq, hP1]
    have hu0_neg : u0 (-s) = 0 := by simp [u0, hs_sq, hP1]
    have hu1_pos : u1 s = 0 := by simp [u1, hs_sq, hP'1]
    have hu1_neg : u1 (-s) = 0 := by simp [u1, hs_sq, hP'1]
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv0_d hu1_d hv1_int hu2_int
    have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu0_d hv1_d hu1_int hv2_int
    have hF_eq : (∫ t in (-s)..s, F (e.symm (t, y))) = ∫ t in (-s)..s, v0 t * u2 t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have heval : e.symm (t, y) i = t := by
        change Fin.insertNth (α := fun _ ↦ ℝ) i t y i = t; simp
      dsimp only [F, v0, u2]; rw [hsum_ins, heval]; ring
    have hG_eq : (∫ t in (-s)..s, G (e.symm (t, y))) = ∫ t in (-s)..s, u0 t * v2 t := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [G, u0, v2]; rw [hsum_ins]
    have hmid : (∫ t in (-s)..s, v1 t * u1 t) = ∫ t in (-s)..s, u1 t * v1 t :=
      intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
    rw [hF_eq, hG_eq, hibp1, hu1_pos, hu1_neg, mul_zero, mul_zero, sub_self, zero_sub, hmid]
    rw [hu0_pos, hu0_neg, zero_mul, zero_mul, sub_self, zero_sub] at hibp2
    linarith

/-- **Unit-ball radial Green identity**: for $d \ge 1$, any polynomial $P \in \mathbb{R}[X]$
divisible by $(1 - X)^2$, and any function $h : (\mathrm{Fin}\ d \to \mathbb{R}) \to \mathbb{R}$
with continuous coordinate first and second partial derivatives $h_1, h_2$,
$$\int_{\|x\| \le 1} (\mathcal{L}_d P)(\|x\|^2)\,h(x)\,\mathrm{d}x
  = \int_{\|x\| \le 1} P(\|x\|^2) \left(\sum_{i = 1}^d \partial_i^2 h(x)\right) \mathrm{d}x.$$ -/
theorem integral_closedBall_radialLaplacian_mul {d : ℕ} (hd : 1 ≤ d)
    (P : ℝ[X]) (hP : (1 - Polynomial.X) ^ 2 ∣ P)
    (h : (Fin d → ℝ) → ℝ) (h₁ h₂ : Fin d → (Fin d → ℝ) → ℝ)
    (hh_cont : Continuous h) (hh₁_cont : ∀ i, Continuous (h₁ i))
    (hh₂_cont : ∀ i, Continuous (h₂ i))
    (hh₁ : ∀ i x t,
      HasDerivAt (fun s ↦ h (Function.update x i s)) (h₁ i (Function.update x i t)) t)
    (hh₂ : ∀ i x t,
      HasDerivAt (fun s ↦ h₁ i (Function.update x i s)) (h₂ i (Function.update x i t)) t) :
    ∫ x in {x : Fin d → ℝ | ∑ i, x i ^ 2 ≤ 1},
        (radialLaplacianPoly d P).eval (∑ i, x i ^ 2) * h x =
      ∫ x in {x : Fin d → ℝ | ∑ i, x i ^ 2 ≤ 1},
        P.eval (∑ i, x i ^ 2) * ∑ i, h₂ i x := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let B : Set (Fin (d' + 1) → ℝ) := {x | ∑ i, x i ^ 2 ≤ 1}
  have hB_compact : IsCompact B := isCompact_unitBall_pi (d' + 1)
  have hB_meas : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hlhs_decomp : ∀ x : Fin (d' + 1) → ℝ,
      (radialLaplacianPoly (d' + 1) P).eval (∑ j, x j ^ 2) * h x =
        ∑ i : Fin (d' + 1),
          (2 * P.derivative.eval (∑ j, x j ^ 2) +
            4 * x i ^ 2 * P.derivative.derivative.eval (∑ j, x j ^ 2)) * h x := by
    intro x
    simp only [radialLaplacianPoly_def, eval_add, eval_mul, eval_C, eval_X]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hsum4 : ∑ i : Fin (d' + 1),
        4 * x i ^ 2 * P.derivative.derivative.eval (∑ j, x j ^ 2) =
        4 * (∑ j : Fin (d' + 1), x j ^ 2) * P.derivative.derivative.eval (∑ j, x j ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsum4]
    ring
  have hrhs_decomp : ∀ x : Fin (d' + 1) → ℝ,
      P.eval (∑ j, x j ^ 2) * ∑ i : Fin (d' + 1), h₂ i x =
        ∑ i : Fin (d' + 1), P.eval (∑ j, x j ^ 2) * h₂ i x :=
    fun x ↦ Finset.mul_sum _ _ _
  have hint_lhs : ∀ i : Fin (d' + 1),
      IntegrableOn (fun x : Fin (d' + 1) → ℝ ↦
        (2 * P.derivative.eval (∑ j, x j ^ 2) +
          4 * x i ^ 2 * P.derivative.derivative.eval (∑ j, x j ^ 2)) * h x) B := fun i ↦
    (((continuous_const.mul (P.derivative.continuous.comp (by fun_prop))).add
      ((continuous_const.mul ((continuous_apply i).pow 2)).mul
        (P.derivative.derivative.continuous.comp (by fun_prop)))).mul
      hh_cont).continuousOn.integrableOn_compact hB_compact
  have hint_rhs : ∀ i : Fin (d' + 1),
      IntegrableOn (fun x : Fin (d' + 1) → ℝ ↦ P.eval (∑ j, x j ^ 2) * h₂ i x) B := fun i ↦
    ((P.continuous.comp (by fun_prop)).mul (hh₂_cont i)).continuousOn.integrableOn_compact
      hB_compact
  calc ∫ x in B, (radialLaplacianPoly (d' + 1) P).eval (∑ j, x j ^ 2) * h x
      = ∫ x in B, ∑ i : Fin (d' + 1),
          (2 * P.derivative.eval (∑ j, x j ^ 2) +
            4 * x i ^ 2 * P.derivative.derivative.eval (∑ j, x j ^ 2)) * h x :=
        setIntegral_congr_fun hB_meas fun x _ ↦ hlhs_decomp x
    _ = ∑ i : Fin (d' + 1), ∫ x in B,
          (2 * P.derivative.eval (∑ j, x j ^ 2) +
            4 * x i ^ 2 * P.derivative.derivative.eval (∑ j, x j ^ 2)) * h x :=
        MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_lhs i
    _ = ∑ i : Fin (d' + 1), ∫ x in B, P.eval (∑ j, x j ^ 2) * h₂ i x :=
        Finset.sum_congr rfl fun i _ ↦
          integral_unitBall_coord_ibp i P hP h (h₁ i) (h₂ i) hh_cont (hh₁_cont i) (hh₂_cont i)
            (hh₁ i) (hh₂ i)
    _ = ∫ x in B, ∑ i : Fin (d' + 1), P.eval (∑ j, x j ^ 2) * h₂ i x :=
        (MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_rhs i).symm
    _ = ∫ x in B, P.eval (∑ j, x j ^ 2) * ∑ i : Fin (d' + 1), h₂ i x :=
        setIntegral_congr_fun hB_meas fun x _ ↦ (hrhs_decomp x).symm

private lemma integral_unitBall_radialPoly_mul_cos_step {d : ℕ} (hd : 1 ≤ d)
    (P : ℝ[X]) (hP : (1 - Polynomial.X) ^ 2 ∣ P) (v : Fin d → ℝ) :
    ∫ x in {x : Fin d → ℝ | ∑ i, x i ^ 2 ≤ 1},
        (radialLaplacianPoly d P).eval (∑ i, x i ^ 2) * Real.cos (∑ i, v i * x i) =
      -(∑ i, v i ^ 2) *
        ∫ x in {x : Fin d → ℝ | ∑ i, x i ^ 2 ≤ 1},
          P.eval (∑ i, x i ^ 2) * Real.cos (∑ i, v i * x i) := by
  let h : (Fin d → ℝ) → ℝ := fun x ↦ Real.cos (∑ i, v i * x i)
  let h₁ : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ -(v i) * Real.sin (∑ j, v j * x j)
  let h₂ : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦ -(v i ^ 2) * Real.cos (∑ j, v j * x j)
  have hdot_d : ∀ i x t,
      HasDerivAt (fun s : ℝ ↦ ∑ j : Fin d, v j * Function.update x i s j) (v i) t := by
    intro i x t
    have heq : (fun s : ℝ ↦ ∑ j : Fin d, v j * Function.update x i s j) =
        fun s : ℝ ↦ v i * s + ∑ j ∈ Finset.univ.erase i, v j * x j := by
      ext s
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [heq]
    simpa using ((hasDerivAt_id t).const_mul (v i)).add_const (∑ j ∈ Finset.univ.erase i, v j * x j)
  have hh₁ : ∀ i x t,
      HasDerivAt (fun s ↦ h (Function.update x i s)) (h₁ i (Function.update x i t)) t := by
    intro i x t
    exact ((Real.hasDerivAt_cos _).comp t (hdot_d i x t)).congr_deriv (by simp only [h₁]; ring)
  have hh₂ : ∀ i x t,
      HasDerivAt (fun s ↦ h₁ i (Function.update x i s)) (h₂ i (Function.update x i t)) t := by
    intro i x t
    exact (((Real.hasDerivAt_sin _).comp t (hdot_d i x t)).const_mul (-(v i))).congr_deriv
      (by simp only [h₂]; ring)
  have hgreen := integral_closedBall_radialLaplacian_mul hd P hP h h₁ h₂
    (by dsimp only [h]; fun_prop) (fun i ↦ by dsimp only [h₁]; fun_prop)
    (fun i ↦ by dsimp only [h₂]; fun_prop) hh₁ hh₂
  rw [hgreen, ← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_le (by fun_prop) measurable_const) fun x _ ↦ ?_
  dsimp only [h₂]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

private lemma integral_unitBall_radialPoly_mul_radialPoly_step {d : ℕ} (hd : 1 ≤ d)
    (P Q : ℝ[X]) (hP : (1 - Polynomial.X) ^ 2 ∣ P) :
    ∫ x in {x : Fin d → ℝ | ∑ i, x i ^ 2 ≤ 1},
        (radialLaplacianPoly d P).eval (∑ i, x i ^ 2) * Q.eval (∑ i, x i ^ 2) =
      ∫ x in {x : Fin d → ℝ | ∑ i, x i ^ 2 ≤ 1},
        P.eval (∑ i, x i ^ 2) * (radialLaplacianPoly d Q).eval (∑ i, x i ^ 2) := by
  let h : (Fin d → ℝ) → ℝ := fun x ↦ Q.eval (∑ j, x j ^ 2)
  let h₁ : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
    2 * x i * Q.derivative.eval (∑ j, x j ^ 2)
  let h₂ : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
    2 * Q.derivative.eval (∑ j, x j ^ 2) +
      4 * x i ^ 2 * Q.derivative.derivative.eval (∑ j, x j ^ 2)
  have hh₁ : ∀ i x t,
      HasDerivAt (fun s ↦ h (Function.update x i s)) (h₁ i (Function.update x i t)) t := by
    intro i x t
    simpa only [h, h₁, Function.update_self] using hasDerivAt_radialPoly_update Q i x t
  have hh₂ : ∀ i x t,
      HasDerivAt (fun s ↦ h₁ i (Function.update x i s)) (h₂ i (Function.update x i t)) t := by
    intro i x t
    have hfun : (fun s : ℝ ↦ h₁ i (Function.update x i s)) =
        fun s : ℝ ↦ 2 * s * Q.derivative.eval (∑ j, (Function.update x i s j) ^ 2) := by
      ext s; simp only [h₁, Function.update_self]
    rw [hfun]
    simpa only [h₂, Function.update_self] using hasDerivAt_radialPoly_first_update Q i x t
  have hgreen := integral_closedBall_radialLaplacian_mul hd P hP h h₁ h₂
    (Q.continuous.comp (by fun_prop))
    (fun i ↦ (continuous_const.mul (continuous_apply i)).mul
      (Q.derivative.continuous.comp (by fun_prop)))
    (fun i ↦ (continuous_const.mul (Q.derivative.continuous.comp (by fun_prop))).add
      ((continuous_const.mul ((continuous_apply i).pow 2)).mul
        (Q.derivative.derivative.continuous.comp (by fun_prop))))
    hh₁ hh₂
  rw [hgreen]
  refine setIntegral_congr_fun (measurableSet_le (by fun_prop) measurable_const) fun x _ ↦ ?_
  congr 1
  dsimp only [h₂]
  simp only [radialLaplacianPoly_def, eval_add, eval_mul, eval_C, eval_X]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum4 : ∑ i : Fin d, 4 * x i ^ 2 * Q.derivative.derivative.eval (∑ j, x j ^ 2) =
      4 * (∑ j : Fin d, x j ^ 2) * Q.derivative.derivative.eval (∑ j, x j ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hsum4]
  ring

private lemma sq_integral_abs_le_volume_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs_fin : μ s ≠ ⊤)
    {g : α → ℝ} (hg : IntegrableOn g s μ) (hg2 : IntegrableOn (fun x ↦ g x ^ 2) s μ) :
    (∫ x in s, |g x| ∂μ) ^ 2 ≤ (μ s).toReal * ∫ x in s, g x ^ 2 ∂μ := by
  by_cases hμ0 : μ s = 0
  · simp [hμ0]
  · have hA_pos : 0 < (μ s).toReal := ENNReal.toReal_pos hμ0 hs_fin
    let A : ℝ := (μ s).toReal
    let B : ℝ := ∫ x in s, |g x| ∂μ
    let C : ℝ := ∫ x in s, g x ^ 2 ∂μ
    let t : ℝ := B / A
    have hquad : 0 ≤ ∫ x in s, (|g x| - t) ^ 2 ∂μ :=
      setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hconst_int : IntegrableOn (fun _ : α ↦ t ^ 2) s μ := integrableOn_const hs_fin
    have hmid_int : IntegrableOn (fun x : α ↦ 2 * t * |g x|) s μ := hg.norm.const_mul (2 * t)
    have h1 := integral_add (hg2.sub hmid_int) hconst_int
    have h2 := integral_sub hg2 hmid_int
    simp only [Pi.sub_apply] at h1 h2
    have hexpand : ∫ x in s, (|g x| - t) ^ 2 ∂μ = C - 2 * t * B + t ^ 2 * A := by
      have hfun : (fun x : α ↦ (|g x| - t) ^ 2) =
          fun x : α ↦ g x ^ 2 - 2 * t * |g x| + t ^ 2 := by
        ext x; rw [sub_sq, sq_abs]; ring
      rw [hfun, h1, h2, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
      dsimp only [A, B, C]
      ring
    rw [hexpand] at hquad
    have hsub : C - 2 * t * B + t ^ 2 * A = C - B ^ 2 / A := by
      dsimp only [t]
      field_simp [hA_pos.ne']
      ring
    rw [hsub] at hquad
    have hle : B ^ 2 / A ≤ C := by linarith
    exact (div_le_iff₀ hA_pos).mp hle |>.trans_eq (mul_comm C A)

/-- **Fourier cosine decay of the radial polynomial window**: for every $d \ge 1$,
$m \in \mathbb{N}$, and nonzero frequency vector $v \in \mathbb{R}^d$,
$$\left|\int_{\overline{B(0, 1)}} (1 - \|u\|^2)^{2 m} \cos\langle v, u \rangle\,\mathrm{d}u\right|
  \le \frac{\pi^{d / 2}}{\Gamma(d / 2 + 1)} \cdot \frac{4^m (2 m)!}{\|v\|^{2 m}}.$$ -/
theorem abs_integral_closedBall_one_sub_norm_sq_mul_cos_le {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    |∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        (1 - ‖u‖ ^ 2) ^ (2 * m) * Real.cos ⟪v, u⟫_ℝ| ≤
      (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
        (4 ^ m * ((2 * m).factorial : ℝ)) / ‖v‖ ^ (2 * m) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let B : Set (Fin d → ℝ) := {x | ∑ i, x i ^ 2 ≤ 1}
  let v' : Fin d → ℝ := WithLp.ofLp v
  have hv_sq : ∑ i : Fin d, v' i ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v']
  have hB_pre : (WithLp.toLp 2 (V := Fin d → ℝ)) ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 = B := by
    ext x
    simp only [B, mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      EuclideanSpace.norm_eq, Real.sqrt_le_one, Real.norm_eq_abs, sq_abs]
  have hB_meas : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hB_compact : IsCompact B := isCompact_unitBall_pi d
  have htransfer : ∀ (F : EuclideanSpace ℝ (Fin d) → ℝ),
      ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, F u =
        ∫ x in B, F (WithLp.toLp 2 x) := by
    intro F
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    rw [← hB_pre]
    exact (hmp.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      F (Metric.closedBall 0 1)).symm
  have hnorm_toLp : ∀ x : Fin d → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, x i ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hinner_toLp : ∀ x : Fin d → ℝ, ⟪v, WithLp.toLp 2 x⟫_ℝ = ∑ i : Fin d, v' i * x i := by
    intro x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [v', mul_comm]
  let P0 : ℝ[X] := (1 - Polynomial.X) ^ (2 * m)
  let Q : ℕ → ℝ[X] := fun r ↦ (radialLaplacianPoly d)^[r] P0
  have hcos_iter : ∀ r ≤ m,
      ∫ x in B, (Q r).eval (∑ i, x i ^ 2) * Real.cos (∑ i, v' i * x i) =
        (-(‖v‖ ^ 2)) ^ r *
          ∫ x in B, P0.eval (∑ i, x i ^ 2) * Real.cos (∑ i, v' i * x i) := by
    intro r
    induction r with
    | zero => intro _; simp [Q]
    | succ r ih =>
      intro hr
      have hdvd_prev : (1 - Polynomial.X) ^ 2 ∣ Q r := by
        have h1 := dvd_radialLaplacianPoly_iterate d m (r := r) (by omega)
        exact (pow_dvd_pow _ (by omega : 2 ≤ 2 * m - 2 * r)).trans h1
      have hstep := integral_unitBall_radialPoly_mul_cos_step hd (Q r) hdvd_prev v'
      have hQr : Q (r + 1) = radialLaplacianPoly d (Q r) := Function.iterate_succ_apply' _ r P0
      rw [hQr, hstep, hv_sq, ih (by omega), pow_succ']
      ring
  have hcos_m := hcos_iter m le_rfl
  have hL2_iter : ∀ r ≤ m,
      ∫ x in B, (Q (m - r)).eval (∑ i, x i ^ 2) * (Q (m + r)).eval (∑ i, x i ^ 2) =
        ∫ x in B, (Q m).eval (∑ i, x i ^ 2) ^ 2 := by
    intro r
    induction r with
    | zero => intro _; simp only [Nat.sub_zero, add_zero, sq]
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      have hsub : m - r = (m - (r + 1)) + 1 := by omega
      have hadd : m + (r + 1) = (m + r) + 1 := by omega
      have hdvd : (1 - Polynomial.X) ^ 2 ∣ Q (m - (r + 1)) := by
        have h1 := dvd_radialLaplacianPoly_iterate d m (r := m - (r + 1)) (by omega)
        exact (pow_dvd_pow _ (by omega : 2 ≤ 2 * m - 2 * (m - (r + 1)))).trans h1
      have hstep := integral_unitBall_radialPoly_mul_radialPoly_step hd (Q (m - (r + 1)))
        (Q (m + r)) hdvd
      have hQ1 : radialLaplacianPoly d (Q (m - (r + 1))) = Q (m - r) := by
        dsimp only [Q]
        rw [hsub]
        exact (Function.iterate_succ_apply' (radialLaplacianPoly d) (m - (r + 1)) P0).symm
      have hQ2 : radialLaplacianPoly d (Q (m + r)) = Q (m + (r + 1)) := by
        dsimp only [Q]
        rw [hadd]
        exact (Function.iterate_succ_apply' (radialLaplacianPoly d) (m + r) P0).symm
      rw [hQ1, hQ2] at hstep
      rw [← hstep, hprev]
  have hL2_eq : ∫ x in B, (Q m).eval (∑ i, x i ^ 2) ^ 2 =
      ∫ x in B, P0.eval (∑ i, x i ^ 2) * (Q (2 * m)).eval (∑ i, x i ^ 2) := by
    have h := (hL2_iter m le_rfl).symm
    simpa [Nat.sub_self, two_mul, Q] using h
  let Vd : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hVd_nn : 0 ≤ Vd := by positivity
  have hvolB : (volume B).toReal = Vd := by
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    have hvol : volume B = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [← hB_pre]
      exact hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet
    rw [hvol, EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal hVd_nn]
  have hvolB_ne_top : volume B ≠ ⊤ := by
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    rw [← hB_pre, hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet]
    exact measure_closedBall_lt_top.ne
  have hI0 : ∫ x in B, P0.eval (∑ i, x i ^ 2) =
      Vd * (((2 * m).factorial : ℝ) /
        ∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + 1 + (j : ℝ))) := by
    have h1 := integral_closedBall_one_sub_norm_sq_pow hd (2 * m)
    rw [htransfer] at h1
    rw [← h1]
    refine setIntegral_congr_fun hB_meas fun x _ ↦ ?_
    simp [P0, hnorm_toLp]
  have hL2_le : ∫ x in B, (Q m).eval (∑ i, x i ^ 2) ^ 2 ≤
      Vd * (4 ^ m * ((2 * m).factorial : ℝ)) ^ 2 := by
    rw [hL2_eq]
    have hQ2m : Q (2 * m) =
        Polynomial.C (4 ^ (2 * m) * ((2 * m).factorial : ℝ) *
          ∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + (j : ℝ))) :=
      radialLaplacianPoly_iterate_one_sub_X_pow d m
    rw [hQ2m]
    simp only [eval_C]
    rw [integral_mul_const, hI0]
    have hprod_pos : 0 < ∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + 1 + (j : ℝ)) :=
      Finset.prod_pos fun j _ ↦ by positivity
    have hprod_le : ∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + (j : ℝ)) ≤
        ∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + 1 + (j : ℝ)) := by
      gcongr; linarith
    have hfrac_le : (∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + (j : ℝ))) /
        (∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + 1 + (j : ℝ))) ≤ 1 :=
      (div_le_one hprod_pos).mpr hprod_le
    calc Vd * (((2 * m).factorial : ℝ) / ∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + 1 + (j : ℝ))) *
            (4 ^ (2 * m) * ((2 * m).factorial : ℝ) *
              ∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + (j : ℝ)))
        = Vd * (4 ^ m * ((2 * m).factorial : ℝ)) ^ 2 *
            ((∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + (j : ℝ))) /
              (∏ j ∈ Finset.range (2 * m), ((d : ℝ) / 2 + 1 + (j : ℝ)))) := by
          rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
      _ ≤ Vd * (4 ^ m * ((2 * m).factorial : ℝ)) ^ 2 * 1 := by gcongr
      _ = Vd * (4 ^ m * ((2 * m).factorial : ℝ)) ^ 2 := mul_one _
  have hQm_int : IntegrableOn (fun x : Fin d → ℝ ↦ (Q m).eval (∑ i, x i ^ 2)) B :=
    ((Q m).continuous.comp (by fun_prop)).continuousOn.integrableOn_compact hB_compact
  have hQm2_int : IntegrableOn (fun x : Fin d → ℝ ↦ (Q m).eval (∑ i, x i ^ 2) ^ 2) B :=
    (((Q m).continuous.comp (by fun_prop)).pow 2).continuousOn.integrableOn_compact hB_compact
  have hL1_le : ∫ x in B, |(Q m).eval (∑ i, x i ^ 2)| ≤ Vd * (4 ^ m * ((2 * m).factorial : ℝ)) := by
    have hcs := sq_integral_abs_le_volume_mul_integral_sq hvolB_ne_top hQm_int hQm2_int
    rw [hvolB] at hcs
    have hsq_le : (∫ x in B, |(Q m).eval (∑ i, x i ^ 2)|) ^ 2 ≤
        (Vd * (4 ^ m * ((2 * m).factorial : ℝ))) ^ 2 := by
      calc (∫ x in B, |(Q m).eval (∑ i, x i ^ 2)|) ^ 2
          ≤ Vd * ∫ x in B, (Q m).eval (∑ i, x i ^ 2) ^ 2 := hcs
        _ ≤ Vd * (Vd * (4 ^ m * ((2 * m).factorial : ℝ)) ^ 2) := by gcongr
        _ = (Vd * (4 ^ m * ((2 * m).factorial : ℝ))) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (by positivity)
  have htarget_eq :
      ∫ u in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          (1 - ‖u‖ ^ 2) ^ (2 * m) * Real.cos ⟪v, u⟫_ℝ =
        ∫ x in B, P0.eval (∑ i, x i ^ 2) * Real.cos (∑ i, v' i * x i) := by
    rw [htransfer]
    refine setIntegral_congr_fun hB_meas fun x _ ↦ ?_
    simp [P0, hnorm_toLp, hinner_toLp]
  rw [htarget_eq]
  have hpow_pos : 0 < ‖v‖ ^ (2 * m) := pow_pos hnorm_pos _
  rw [le_div_iff₀ hpow_pos]
  have hmul_abs :
      |∫ x in B, P0.eval (∑ i, x i ^ 2) * Real.cos (∑ i, v' i * x i)| * ‖v‖ ^ (2 * m) =
        |∫ x in B, (Q m).eval (∑ i, x i ^ 2) * Real.cos (∑ i, v' i * x i)| := by
    rw [hcos_m, abs_mul, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg ‖v‖), ← pow_mul, mul_comm]
  rw [hmul_abs]
  calc |∫ x in B, (Q m).eval (∑ i, x i ^ 2) * Real.cos (∑ i, v' i * x i)|
      ≤ ∫ x in B, |(Q m).eval (∑ i, x i ^ 2) * Real.cos (∑ i, v' i * x i)| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ x in B, |(Q m).eval (∑ i, x i ^ 2)| := by
        refine setIntegral_mono_on ?_ hQm_int.abs hB_meas fun x _ ↦ ?_
        · exact ((((Q m).continuous.comp (by fun_prop)).mul
            (Real.continuous_cos.comp (by fun_prop))).abs).continuousOn.integrableOn_compact
            hB_compact
        · rw [abs_mul]
          calc |(Q m).eval (∑ i, x i ^ 2)| * |Real.cos (∑ i, v' i * x i)|
              ≤ |(Q m).eval (∑ i, x i ^ 2)| * 1 := by gcongr; exact Real.abs_cos_le_one _
            _ = |(Q m).eval (∑ i, x i ^ 2)| := mul_one _
    _ ≤ Vd * (4 ^ m * ((2 * m).factorial : ℝ)) := hL1_le

end RadialGreenAndDecay

/-! ### 4. Separated-Set Inverse-Power Packing Bound -/

section SeparatedPackingSum

private lemma card_separated_closedBall_le {d : ℕ} (hd : 1 ≤ d) {ι : Type*} [Fintype ι]
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (x : ι → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ i j : ι, i ≠ j → δ ≤ ‖x i - x j‖) (center : EuclideanSpace ℝ (Fin d)) :
    ((Finset.univ.filter fun j : ι ↦ ‖x j - center‖ ≤ t).card : ℝ) ≤
      (2 * t / δ + 1) ^ d := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let S : Finset ι := Finset.univ.filter fun j : ι ↦ ‖x j - center‖ ≤ t
  have hdisj : Set.PairwiseDisjoint (↑S : Set ι)
      (fun j ↦ Metric.ball (x j) (δ / 2)) := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro y hyj hyk
    rw [Metric.mem_ball] at hyj hyk
    have htri : dist (x j) (x k) < δ := by
      calc dist (x j) (x k) ≤ dist (x j) y + dist y (x k) := dist_triangle _ _ _
        _ = dist y (x j) + dist y (x k) := by rw [dist_comm]
        _ < δ / 2 + δ / 2 := add_lt_add hyj hyk
        _ = δ := add_halves δ
    have hge : δ ≤ dist (x j) (x k) := by rw [dist_eq_norm]; exact hsep j k hjk
    linarith
  have hsub : ⋃ j ∈ S, Metric.ball (x j) (δ / 2) ⊆ Metric.ball center (t + δ / 2) := by
    intro y hy
    simp only [Set.mem_iUnion, Metric.mem_ball] at hy ⊢
    rcases hy with ⟨j, hjS, hyj⟩
    have hj : ‖x j - center‖ ≤ t := (Finset.mem_filter.mp hjS).2
    have htri := dist_triangle y (x j) center
    rw [dist_eq_norm (x j) center] at htri
    linarith
  have hvol_le : volume (⋃ j ∈ S, Metric.ball (x j) (δ / 2)) ≤
      volume (Metric.ball center (t + δ / 2)) := measure_mono hsub
  rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)] at hvol_le
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hVd_pos : 0 < Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by positivity
  have hsum_eq : ∑ j ∈ S, volume (Metric.ball (x j) (δ / 2)) =
      (S.card : ENNReal) * (ENNReal.ofReal (δ / 2) ^ d *
        ENNReal.ofReal (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))) := by
    simp [EuclideanSpace.volume_ball, Fintype.card_fin]
  rw [hsum_eq, EuclideanSpace.volume_ball, Fintype.card_fin] at hvol_le
  have htoReal := ENNReal.toReal_mono (by finiteness) hvol_le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ δ / 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ t + δ / 2),
    ENNReal.toReal_ofReal hVd_pos.le] at htoReal
  have hcancel : (S.card : ℝ) * (δ / 2) ^ d ≤ (t + δ / 2) ^ d := by nlinarith [hVd_pos]
  have hdiv : (t + δ / 2) / (δ / 2) = 2 * t / δ + 1 := by field_simp [hδ.ne']
  calc (S.card : ℝ) ≤ (t + δ / 2) ^ d / (δ / 2) ^ d :=
        (le_div_iff₀ (pow_pos (by positivity) d)).mpr hcancel
    _ = ((t + δ / 2) / (δ / 2)) ^ d := (div_pow _ _ d).symm
    _ = (2 * t / δ + 1) ^ d := by rw [hdiv]

/-- **Separated-set inverse-power sum bound**: for any dimension $d \ge 1$, integer exponent
$p > d$, finite $\delta$-separated configuration $x : \iota \to \mathbb{R}^d$ ($\delta > 0$),
and any base index $i \in \iota$,
$$\sum_{j \ne i} \|x_j - x_i\|^{-p}
  \le \frac{p}{p - d}\,3^d\,\delta^{-p}.$$ -/
theorem separated_inv_pow_sum_le {d p : ℕ} (hd : 1 ≤ d) (hp : d < p)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ} (hδ : 0 < δ) (x : ι → EuclideanSpace ℝ (Fin d))
    (hsep : ∀ i j : ι, i ≠ j → δ ≤ ‖x i - x j‖) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, (‖x j - x i‖ ^ p)⁻¹ ≤
      ((p : ℝ) / ((p : ℝ) - (d : ℝ))) * (3 : ℝ) ^ d * (δ ^ p)⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpd_pos : (0 : ℝ) < (p : ℝ) - (d : ℝ) := by
    have : (d : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hp
    linarith
  let f : ι → ℝ → ℝ := fun j t ↦
    if ‖x j - x i‖ ≤ t then (p : ℝ) * t ^ (-(p : ℝ) - 1) else 0
  have hbase_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(p : ℝ) - 1)) (Ioi δ) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hδ
  have hf_int : ∀ j ∈ Finset.univ.erase i, IntegrableOn (f j) (Ioi δ) := by
    intro j _
    refine (hbase_int.const_mul (p : ℝ)).mono' ?_ ?_
    · exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (measurable_const.mul (measurable_id.pow_const _)) measurable_const).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : δ < t)
      have ht_pos : 0 < t := lt_trans hδ ht
      dsimp only [f]
      split_ifs
      · rw [Real.norm_of_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg ht_pos.le _))]
      · rw [norm_zero]
        exact mul_nonneg hp_pos.le (Real.rpow_nonneg ht_pos.le _)
  have hf_val : ∀ j ∈ Finset.univ.erase i,
      (‖x j - x i‖ ^ p)⁻¹ = ∫ t in Ioi δ, f j t := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hr_ge : δ ≤ ‖x j - x i‖ := hsep j i hji
    have hr_pos : 0 < ‖x j - x i‖ := lt_of_lt_of_le hδ hr_ge
    let r : ℝ := ‖x j - x i‖
    have hcongr_ae : ∀ᵐ t ∂volume.restrict (Ioi δ),
        f j t = (Ioi r).indicator (fun s : ℝ ↦ (p : ℝ) * s ^ (-(p : ℝ) - 1)) t := by
      have hne : ∀ᵐ t : ℝ, t ≠ r := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne] with t ht
      by_cases hlt : r < t
      · simp [f, r, hlt.le, hlt]
      · have hnotle : ¬ r ≤ t := fun hle ↦ hlt (lt_of_le_of_ne hle ht.symm)
        simp [f, r, hnotle, hlt]
    rw [integral_congr_ae hcongr_ae, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hr_ge), integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hr_pos]
    have hexp : -(p : ℝ) - 1 + 1 = -(p : ℝ) := by ring
    rw [hexp, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    field_simp [hp_pos.ne']
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, (‖x j - x i‖ ^ p)⁻¹ =
      ∫ t in Ioi δ, ∑ j ∈ Finset.univ.erase i, f j t := by
    rw [Finset.sum_congr rfl hf_val, ← MeasureTheory.integral_finsetSum _ hf_int]
  rw [hsum_eq]
  let g : ℝ → ℝ := fun t ↦ (p : ℝ) * (3 : ℝ) ^ d * (δ ^ d)⁻¹ * t ^ ((d : ℝ) - (p : ℝ) - 1)
  have hg_int : IntegrableOn g (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hδ).const_mul _
  have hpoint : ∀ t ∈ Ioi δ, ∑ j ∈ Finset.univ.erase i, f j t ≤ g t := by
    intro t (ht : δ < t)
    have ht_pos : 0 < t := lt_trans hδ ht
    have hsum_card : ∑ j ∈ Finset.univ.erase i, f j t =
        (((Finset.univ.erase i).filter fun j ↦ ‖x j - x i‖ ≤ t).card : ℝ) *
          ((p : ℝ) * t ^ (-(p : ℝ) - 1)) := by
      simp only [f, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_card]
    have hcard_le :
        (((Finset.univ.erase i).filter fun j ↦ ‖x j - x i‖ ≤ t).card : ℝ) ≤
          (3 * t / δ) ^ d := by
      have hsub : (Finset.univ.erase i).filter (fun j ↦ ‖x j - x i‖ ≤ t) ⊆
          Finset.univ.filter (fun j ↦ ‖x j - x i‖ ≤ t) :=
        Finset.filter_subset_filter _ (Finset.erase_subset _ _)
      have h1 : (((Finset.univ.erase i).filter fun j ↦ ‖x j - x i‖ ≤ t).card : ℝ) ≤
          ((Finset.univ.filter fun j ↦ ‖x j - x i‖ ≤ t).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      have h2 := card_separated_closedBall_le hd hδ ht_pos.le x hsep (x i)
      have h3 : 2 * t / δ + 1 ≤ 3 * t / δ := by
        have h1_le : (1 : ℝ) ≤ t / δ := (one_le_div hδ).mpr ht.le
        linarith [show 3 * t / δ = 2 * t / δ + t / δ by ring]
      exact (h1.trans h2).trans (pow_le_pow_left₀ (by positivity) h3 d)
    have hpow_comb : (3 * t / δ) ^ d * ((p : ℝ) * t ^ (-(p : ℝ) - 1)) = g t := by
      rw [div_pow, mul_pow, div_eq_mul_inv, ← Real.rpow_natCast t d]
      dsimp only [g]
      have hmul_rpow : t ^ (d : ℝ) * t ^ (-(p : ℝ) - 1) = t ^ ((d : ℝ) - (p : ℝ) - 1) := by
        rw [← Real.rpow_add ht_pos]; congr 1; ring
      calc (3 : ℝ) ^ d * t ^ (d : ℝ) * (δ ^ d)⁻¹ * ((p : ℝ) * t ^ (-(p : ℝ) - 1))
          = (p : ℝ) * (3 : ℝ) ^ d * (δ ^ d)⁻¹ * (t ^ (d : ℝ) * t ^ (-(p : ℝ) - 1)) := by ring
        _ = (p : ℝ) * (3 : ℝ) ^ d * (δ ^ d)⁻¹ * t ^ ((d : ℝ) - (p : ℝ) - 1) := by rw [hmul_rpow]
    calc (((Finset.univ.erase i).filter fun j ↦ ‖x j - x i‖ ≤ t).card : ℝ) *
            ((p : ℝ) * t ^ (-(p : ℝ) - 1))
        ≤ (3 * t / δ) ^ d * ((p : ℝ) * t ^ (-(p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hp_pos.le (Real.rpow_nonneg ht_pos.le _))
      _ = g t := hpow_comb
  calc ∫ t in Ioi δ, ∑ j ∈ Finset.univ.erase i, f j t
      ≤ ∫ t in Ioi δ, g t :=
        setIntegral_mono_on (integrable_finsetSum _ hf_int) hg_int measurableSet_Ioi hpoint
    _ = (p : ℝ) * (3 : ℝ) ^ d * (δ ^ d)⁻¹ * ∫ t in Ioi δ, t ^ ((d : ℝ) - (p : ℝ) - 1) :=
        integral_const_mul _ _
    _ = (p : ℝ) * (3 : ℝ) ^ d * (δ ^ d)⁻¹ *
          (-δ ^ ((d : ℝ) - (p : ℝ)) / ((d : ℝ) - (p : ℝ))) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hδ,
          show (d : ℝ) - (p : ℝ) - 1 + 1 = (d : ℝ) - (p : ℝ) by ring]
    _ = ((p : ℝ) / ((p : ℝ) - (d : ℝ))) * (3 : ℝ) ^ d * (δ ^ p)⁻¹ := by
        have hδ_pow : (δ ^ d)⁻¹ * δ ^ ((d : ℝ) - (p : ℝ)) = (δ ^ p)⁻¹ := by
          rw [← Real.rpow_natCast δ d, ← Real.rpow_neg hδ.le, ← Real.rpow_add hδ,
            show -(d : ℝ) + ((d : ℝ) - (p : ℝ)) = -(p : ℝ) by ring,
            Real.rpow_neg hδ.le, Real.rpow_natCast]
        have hneg : -(δ ^ ((d : ℝ) - (p : ℝ))) / ((d : ℝ) - (p : ℝ)) =
            δ ^ ((d : ℝ) - (p : ℝ)) / ((p : ℝ) - (d : ℝ)) := by
          rw [← neg_div_neg_eq, neg_neg, neg_sub]
        rw [hneg]
        calc (p : ℝ) * (3 : ℝ) ^ d * (δ ^ d)⁻¹ * (δ ^ ((d : ℝ) - (p : ℝ)) / ((p : ℝ) - (d : ℝ)))
            = ((p : ℝ) / ((p : ℝ) - (d : ℝ))) * (3 : ℝ) ^ d *
                ((δ ^ d)⁻¹ * δ ^ ((d : ℝ) - (p : ℝ))) := by ring
          _ = ((p : ℝ) / ((p : ℝ) - (d : ℝ))) * (3 : ℝ) ^ d * (δ ^ p)⁻¹ := by rw [hδ_pow]

end SeparatedPackingSum

end RadialBasis
