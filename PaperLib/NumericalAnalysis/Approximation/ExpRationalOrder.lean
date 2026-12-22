module

public import PaperLib.NumericalAnalysis.Approximation.PadeExp
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Order Barriers for Rational Exponential Approximations and the Nørsett–Wolfbrandt Theorem

Algebraic and analytic order theory of rational approximations $N(z) / D(z)$ to the exponential
function $e^z$ at the origin, establishing both the general Padé degree barrier
$p \le \deg N + \deg D$ over arbitrary characteristic-zero fields and the Nørsett–Wolfbrandt
real-pole order barrier $p \le \deg N + 1$ over $\mathbb{R}$, together with degree-constrained
Runge–Kutta corollaries and sharpness witnesses.

## Main declarations

* `Polynomial.IsExpRationalOrder`: canonical order-$p$ rational exponential approximation predicate
  $D(0) \neq 0 \wedge \forall n \le p,\,[X^n](D(X) e^X - N(X)) = 0$ over `[Field K] [CharZero K]`,
  with `Polynomial.isExpRationalOrder_iff`, `Polynomial.IsExpRationalOrder.eval_zero_eq`,
  `Polynomial.IsExpRationalOrder.num_ne_zero`, `Polynomial.IsExpRationalOrder.denom_ne_zero`,
  `Polynomial.isExpRationalOrder_mul_left`, `Polynomial.isExpRationalOrder_map`,
  `Polynomial.isExpRationalOrder_iff_isBigO_complex`, and
  `Polynomial.isExpRationalOrder_iff_isBigO_real`.
* `Polynomial.IsExpRationalOrder.le_add_natDegree`: Padé order barrier $p \le \deg N + \deg D$ over
  any characteristic-zero field.
* `Polynomial.Splits.add_derivative`: closure of real-rooted polynomials $P \in \mathbb{R}[X]$
  under $P \mapsto P + P'$.
* `Polynomial.IsExpRationalOrder.le_natDegree_add_one_of_splits`,
  `Polynomial.IsExpRationalOrder.le_div_gcd_natDegree_add_one_of_im_eq_zero`,
  `Polynomial.IsExpRationalOrder.le_natDegree_add_one_of_im_eq_zero`: Nørsett–Wolfbrandt real-pole
  order barrier $p \le \deg N + 1$ in both `Splits` and reduced complex-pole forms.
* `Polynomial.tendsto_aeval_div_cobounded_zero_iff`,
  `Polynomial.IsExpRationalOrder.add_one_add_div_two_le`,
  `Polynomial.IsExpRationalOrder.le_add_one_sub_of_splits`: decay-at-infinity characterization and
  degree-constrained order bounds $\lfloor (p + 1 + \sigma) / 2 \rfloor \le d$ and
  $p \le d + 1 - \sigma$.
* `Polynomial.isExpRationalOrder_padeExp`, `Polynomial.isExpRationalOrder_padeExp_diag`,
  `Polynomial.isExpRationalOrder_linear_pade`, `Polynomial.isExpRationalOrder_repeated_real_pole`,
  `Polynomial.not_isExpRationalOrder_one_one_one`: sharpness and separation witnesses.

## References

* Abhijit Biswas, David Ketcheson, Benjamin Seibold, David Shirokoff, *Algebraic Structure of
  the Weak Stage Order Conditions for Runge-Kutta Methods*, arXiv:2204.03603 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Polynomial

open PaperLib.NumericalAnalysis.Approximation
open scoped Nat Topology

section Field

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

/-- A pair of polynomials $(N, D) \in K[X]^2$ over a characteristic-zero field $K$ is a rational
approximation to $e^X$ of order $p \in \mathbb{N}$ at the origin if $D(0) \neq 0$ and the formal
power series residual $D(X) e^X - N(X) \in K\llbracket X \rrbracket$ has vanishing coefficients
through degree $p$. -/
def IsExpRationalOrder (N D : K[X]) (p : ℕ) : Prop :=
  D.eval 0 ≠ 0 ∧ ∀ n ≤ p,
    PowerSeries.coeff n ((D : PowerSeries K) * PowerSeries.exp K - (N : PowerSeries K)) = 0

theorem isExpRationalOrder_def (N D : K[X]) (p : ℕ) :
    IsExpRationalOrder N D p =
      (D.eval 0 ≠ 0 ∧ ∀ n ≤ p,
        PowerSeries.coeff n
          ((D : PowerSeries K) * PowerSeries.exp K - (N : PowerSeries K)) = 0) := by rfl

@[simp, grind =]
theorem isExpRationalOrder_iff (N D : K[X]) (p : ℕ) :
    IsExpRationalOrder N D p ↔
      D.eval 0 ≠ 0 ∧ ∀ n ≤ p,
        PowerSeries.coeff n
          ((D : PowerSeries K) * PowerSeries.exp K - (N : PowerSeries K)) = 0 := by rfl

/-- Explicit finite-sum coefficient characterization of `Polynomial.IsExpRationalOrder` directly in
terms of polynomial coefficients. -/
theorem isExpRationalOrder_iff_sum_coeff (N D : K[X]) (p : ℕ) :
    IsExpRationalOrder N D p ↔
      D.eval 0 ≠ 0 ∧ ∀ n ≤ p,
        (∑ j ∈ Finset.range (n + 1), D.coeff j / ((n - j)! : K)) = N.coeff n := by
  refine and_congr_right fun _ ↦ forall₂_congr fun n _ ↦ ?_
  rw [map_sub, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (D : PowerSeries K) * PowerSeries.coeff j (PowerSeries.exp K)),
    Polynomial.coeff_coe, sub_eq_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]]

/-- At the origin, any rational exponential approximation satisfies $N(0) = D(0)$. -/
theorem IsExpRationalOrder.eval_zero_eq {N D : K[X]} {p : ℕ} (h : IsExpRationalOrder N D p) :
    N.eval 0 = D.eval 0 := by
  have h0 := ((isExpRationalOrder_iff_sum_coeff N D p).mp h).2 0 (Nat.zero_le p)
  rw [Finset.sum_range_one] at h0
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one, coeff_zero_eq_eval_zero] at h0
  exact h0.symm

/-- The numerator $N$ of a rational exponential approximation is nonzero at $0$. -/
theorem IsExpRationalOrder.num_eval_zero_ne_zero {N D : K[X]} {p : ℕ}
    (h : IsExpRationalOrder N D p) : N.eval 0 ≠ 0 :=
  h.eval_zero_eq.symm ▸ h.1

/-- The numerator $N$ of a rational exponential approximation is a nonzero polynomial. -/
theorem IsExpRationalOrder.num_ne_zero {N D : K[X]} {p : ℕ} (h : IsExpRationalOrder N D p) :
    N ≠ 0 := fun hN ↦ h.num_eval_zero_ne_zero (by simp [hN])

/-- The denominator $D$ of a rational exponential approximation is a nonzero polynomial. -/
theorem IsExpRationalOrder.denom_ne_zero {N D : K[X]} {p : ℕ} (h : IsExpRationalOrder N D p) :
    D ≠ 0 := fun hD ↦ h.1 (by simp [hD])

/-- Monotonicity of `Polynomial.IsExpRationalOrder` in the order parameter $q \le p$. -/
theorem IsExpRationalOrder.mono {N D : K[X]} {p q : ℕ} (h : IsExpRationalOrder N D p)
    (hqp : q ≤ p) : IsExpRationalOrder N D q :=
  ⟨h.1, fun n hn ↦ h.2 n (hn.trans hqp)⟩

private lemma coeff_eq_zero_of_mul_eq_zero_through {R : Type*} [Field R] {g f : PowerSeries R}
    {p : ℕ} (hg : PowerSeries.constantCoeff g ≠ 0)
    (hmul : ∀ n ≤ p, PowerSeries.coeff n (g * f) = 0) :
    ∀ n ≤ p, PowerSeries.coeff n f = 0 := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h := hmul n hn
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i g * PowerSeries.coeff j f), Finset.sum_range_succ'] at h
    have hrest : ∑ k ∈ Finset.range n,
        PowerSeries.coeff (k + 1) g * PowerSeries.coeff (n - (k + 1)) f = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have := Finset.mem_range.mp hk
        rw [ih (n - (k + 1)) (by omega) (by omega), mul_zero]
    rw [hrest, zero_add, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff] at h
    exact (mul_eq_zero.mp h).resolve_left hg

/-- Multiplying numerator and denominator by $G \in K[X]$ preserves order-$p$ exponential
approximation if and only if $G(0) \neq 0$. -/
theorem isExpRationalOrder_mul_left (G N D : K[X]) (p : ℕ) :
    IsExpRationalOrder (G * N) (G * D) p ↔ G.eval 0 ≠ 0 ∧ IsExpRationalOrder N D p := by
  have hcast : ∀ A B : K[X], ((A * B : K[X]) : PowerSeries K) =
      (A : PowerSeries K) * (B : PowerSeries K) := fun A B ↦ by ext n; simp [PowerSeries.coeff_mul]
  have hfactor : ((G * D : K[X]) : PowerSeries K) * PowerSeries.exp K -
      ((G * N : K[X]) : PowerSeries K) =
      (G : PowerSeries K) * ((D : PowerSeries K) * PowerSeries.exp K - (N : PowerSeries K)) := by
    rw [hcast, hcast]; ring
  constructor
  · rintro ⟨hGD0, hcoeff⟩
    rw [eval_mul] at hGD0
    have hGc : PowerSeries.constantCoeff (G : PowerSeries K) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, coeff_zero_eq_eval_zero]
      exact left_ne_zero_of_mul hGD0
    refine ⟨left_ne_zero_of_mul hGD0, right_ne_zero_of_mul hGD0,
      coeff_eq_zero_of_mul_eq_zero_through hGc fun n hn ↦ hfactor ▸ hcoeff n hn⟩
  · rintro ⟨hG0, hD0, hcoeff⟩
    refine ⟨by rw [eval_mul]; exact mul_ne_zero hG0 hD0, fun n hn ↦ ?_⟩
    rw [hfactor, PowerSeries.coeff_mul]
    exact Finset.sum_eq_zero fun ij hij ↦ by
      rw [hcoeff ij.2 ((Nat.le_add_left ij.2 ij.1).trans
        ((Finset.mem_antidiagonal.mp hij).le.trans hn)), mul_zero]

/-- Nonzero scalar rescaling $(c \cdot N, c \cdot D)$ preserves `Polynomial.IsExpRationalOrder`. -/
theorem isExpRationalOrder_C_mul {c : K} (hc : c ≠ 0) (N D : K[X]) (p : ℕ) :
    IsExpRationalOrder (C c * N) (C c * D) p ↔ IsExpRationalOrder N D p := by
  rw [isExpRationalOrder_mul_left, eval_C, and_iff_right hc]

/-- Cancelling any common divisor $G \in K[X]$ of $N$ and $D$ preserves
`Polynomial.IsExpRationalOrder`. -/
theorem IsExpRationalOrder.div_of_dvd {G N D : K[X]} {p : ℕ}
    (h : IsExpRationalOrder N D p) (hGN : G ∣ N) (hGD : G ∣ D) :
    IsExpRationalOrder (N / G) (D / G) p := by
  have hG0 : G ≠ 0 := fun h0 ↦ h.denom_ne_zero (zero_dvd_iff.mp (h0 ▸ hGD))
  rw [← EuclideanDomain.mul_div_cancel' hG0 hGN, ← EuclideanDomain.mul_div_cancel' hG0 hGD,
    isExpRationalOrder_mul_left] at h
  exact h.2

/-- Cancelling the greatest common divisor $\gcd(N, D)$ preserves
`Polynomial.IsExpRationalOrder`. -/
theorem isExpRationalOrder_div_gcd [DecidableEq K] {N D : K[X]} {p : ℕ}
    (h : IsExpRationalOrder N D p) :
    IsExpRationalOrder (N / EuclideanDomain.gcd N D) (D / EuclideanDomain.gcd N D) p :=
  h.div_of_dvd (EuclideanDomain.gcd_dvd_left N D) (EuclideanDomain.gcd_dvd_right N D)

/-- Invariance of `Polynomial.IsExpRationalOrder` along any ring homomorphism $f : K \to+* L$
between characteristic-zero fields. -/
theorem isExpRationalOrder_map (f : K →+* L) (N D : K[X]) (p : ℕ) :
    IsExpRationalOrder (N.map f) (D.map f) p ↔ IsExpRationalOrder N D p := by
  rw [isExpRationalOrder_iff_sum_coeff, isExpRationalOrder_iff_sum_coeff]
  have heval : (D.map f).eval 0 ≠ 0 ↔ D.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map,
      map_ne_zero_iff f f.injective]
  refine and_congr heval (forall₂_congr fun n _ ↦ ?_)
  have hsum : (∑ j ∈ Finset.range (n + 1), (D.map f).coeff j / ((n - j)! : L)) =
      f (∑ j ∈ Finset.range (n + 1), D.coeff j / ((n - j)! : K)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_map, map_div₀, map_natCast]
  rw [hsum, coeff_map, f.injective.eq_iff]

/-- The $[k/m]$ Padé approximant $(p_{k,m}, q_{k,m})$ mapped into any characteristic-zero field $K$
is a rational exponential approximation of order $k + m$. -/
theorem isExpRationalOrder_padeExp (k m : ℕ) :
    IsExpRationalOrder ((padeExpNum k m).map (algebraMap ℚ K))
      ((padeExpDenom k m).map (algebraMap ℚ K)) (k + m) := by
  rw [isExpRationalOrder_map]
  exact ⟨by simp, fun n hn ↦ coeff_padeExpDenom_mul_exp_sub_padeExpNum k m n hn⟩

/-! ### Padé degree barrier $p \le \deg N + \deg D$ -/

/-- **Padé Order Barrier**: For any polynomials $N, D \in K[X]$ over a characteristic-zero field
$K$, if $N / D$ approximates $e^X$ to order $p$ at $0$, then $p \le \deg N + \deg D$. -/
theorem IsExpRationalOrder.le_add_natDegree {N D : K[X]} {p : ℕ} (h : IsExpRationalOrder N D p) :
    p ≤ N.natDegree + D.natDegree := by
  by_contra! hlt
  set k := N.natDegree
  set m := D.natDegree
  let P' : K[X] := (padeExpNum (k + 1) m).map (algebraMap ℚ K)
  let Q' : K[X] := (padeExpDenom (k + 1) m).map (algebraMap ℚ K)
  have hP'deg : P'.natDegree = k + 1 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_padeExpNum]
  have hQ'deg : Q'.natDegree = m := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_padeExpDenom]
  have hP'0 : P' ≠ 0 := Polynomial.map_ne_zero (padeExpNum_ne_zero (k + 1) m)
  have hQ'0 : Q' ≠ 0 := Polynomial.map_ne_zero (padeExpDenom_ne_zero (k + 1) m)
  have hpade : IsExpRationalOrder P' Q' (k + 1 + m) := isExpRationalOrder_padeExp (k + 1) m
  have hcast : ∀ A B : K[X], ((A * B : K[X]) : PowerSeries K) =
      (A : PowerSeries K) * (B : PowerSeries K) := fun A B ↦ by ext n; simp [PowerSeries.coeff_mul]
  have hident : ((D * P' - N * Q' : K[X]) : PowerSeries K) =
      (Q' : PowerSeries K) * ((D : PowerSeries K) * PowerSeries.exp K - (N : PowerSeries K)) -
        (D : PowerSeries K) *
          ((Q' : PowerSeries K) * PowerSeries.exp K - (P' : PowerSeries K)) := by
    rw [Polynomial.coe_sub, hcast, hcast]; ring
  have hdiff_deg : (D * P' - N * Q').natDegree ≤ k + m + 1 :=
    (natDegree_sub_le _ _).trans (max_le
      (by rw [natDegree_mul h.denom_ne_zero hP'0, hP'deg]; omega)
      (by rw [natDegree_mul h.num_ne_zero hQ'0, hQ'deg]; omega))
  have hdiff_zero : D * P' - N * Q' = 0 := by
    ext n; rw [coeff_zero]
    by_cases hn : n ≤ k + m + 1
    · rw [← Polynomial.coeff_coe, hident, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.sum_eq_zero fun ij hij ↦ by
          have := Finset.mem_antidiagonal.mp hij
          rw [h.2 ij.2 (by omega), mul_zero],
        Finset.sum_eq_zero fun ij hij ↦ by
          have := Finset.mem_antidiagonal.mp hij
          rw [hpade.2 ij.2 (by omega), mul_zero], sub_zero]
    · exact coeff_eq_zero_of_natDegree_lt (hdiff_deg.trans_lt (lt_of_not_ge hn))
  have heq_deg := congrArg natDegree (sub_eq_zero.mp hdiff_zero)
  rw [natDegree_mul h.denom_ne_zero hP'0, natDegree_mul h.num_ne_zero hQ'0, hP'deg, hQ'deg]
    at heq_deg
  omega

/-- Sharpness witness for the unrestricted Padé bound $p \le \deg N + \deg D$: the $[d/d]$ diagonal
Padé approximant over $K$ has $\deg N = d$, $\deg D = d$, and achieves exact order $p = 2 d =
\deg N + \deg D$ while failing order $2 d + 1$. -/
theorem isExpRationalOrder_padeExp_diag (d : ℕ) :
    let N : K[X] := (padeExpNum d d).map (algebraMap ℚ K)
    let D : K[X] := (padeExpDenom d d).map (algebraMap ℚ K)
    IsExpRationalOrder N D (2 * d) ∧ ¬ IsExpRationalOrder N D (2 * d + 1) ∧
      N.natDegree = d ∧ D.natDegree = d := by
  intro N D
  have hN : N.natDegree = d := by
    dsimp [N]; rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_padeExpNum]
  have hD : D.natDegree = d := by
    dsimp [D]; rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_padeExpDenom]
  refine ⟨by rw [two_mul]; exact isExpRationalOrder_padeExp d d, fun hsucc ↦ ?_, hN, hD⟩
  have := hsucc.le_add_natDegree; omega

end Field

/-! ### Analytic asymptotic bridges over $\mathbb{C}$ and $\mathbb{R}$ -/

private lemma isBigO_exp_tail_rclike {𝕜 : Type*} [RCLike 𝕜] (fexp : 𝕜 → 𝕜)
    (hfexp : fexp = NormedSpace.exp) (q M : ℕ) (hqM : q ≤ M) :
    (fun z : 𝕜 ↦ fexp z - ∑ n ∈ Finset.range M, z ^ n / (n ! : 𝕜)) =O[𝓝 0]
      (fun z : 𝕜 ↦ z ^ q) := by
  have hexp :=
    (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := 𝕜) (𝔸 := 𝕜)).isBigO_sub_partialSum_pow M
  have hpart : ∀ z : 𝕜, (NormedSpace.expSeries 𝕜 𝕜).partialSum M z =
      ∑ n ∈ Finset.range M, z ^ n / (n ! : 𝕜) := fun z ↦
    Finset.sum_congr rfl fun n _ ↦ NormedSpace.expSeries_apply_eq_div z n
  have hexp' : (fun z : 𝕜 ↦ fexp z - ∑ n ∈ Finset.range M, z ^ n / (n ! : 𝕜)) =O[𝓝 0]
      (fun z : 𝕜 ↦ ‖z ^ M‖) := by
    simpa only [zero_add, ← hfexp, hpart, norm_pow] using hexp
  refine hexp'.of_norm_right.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : 𝕜) one_pos] with z hz
  rw [mem_ball_zero_iff] at hz; rw [one_mul, norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg z) hz.le hqM

private lemma eq_zero_of_poly_isBigO_pow_rclike {𝕜 : Type*} [RCLike 𝕜] {R : 𝕜[X]} {M : ℕ}
    (hdeg : R.natDegree < M)
    (hO : (fun z : 𝕜 ↦ R.eval z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ M)) : R = 0 := by
  induction M generalizing R with
  | zero => omega
  | succ M ih =>
    have ht0 : Filter.Tendsto (fun z : 𝕜 ↦ z ^ (M + 1)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_pow (M + 1)).continuousAt (x := (0 : 𝕜)).tendsto
    have hR0 : R.eval 0 = 0 :=
      tendsto_nhds_unique R.continuous.continuousAt.tendsto (hO.trans_tendsto ht0)
    obtain ⟨Q, rfl⟩ := X_dvd_iff.mpr (coeff_zero_eq_eval_zero R ▸ hR0)
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simp
    have hQdeg : Q.natDegree < M := by rw [natDegree_X_mul hQ0] at hdeg; omega
    obtain ⟨c, hc⟩ := hO.bound
    have hQ_O : (fun z : 𝕜 ↦ Q.eval z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ M) := by
      refine Asymptotics.IsBigO.of_bound (max c 0) ?_
      have hc' : ∀ᶠ z : 𝕜 in 𝓝 0, ‖(X * Q).eval z‖ ≤ max c 0 * ‖z ^ (M + 1)‖ :=
        hc.mono fun z hz ↦ hz.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg _))
      by_cases hM0 : M = 0
      · subst hM0; omega
      · filter_upwards [hc'] with z hz
        rcases eq_or_ne z 0 with rfl | hz0
        · rw [zero_pow hM0, norm_zero, mul_zero]
          by_contra! hpos
          have hlim : Filter.Tendsto (fun w : 𝕜 ↦ ‖Q.eval w‖) (𝓝[≠] 0) (𝓝 ‖Q.eval 0‖) :=
            Q.continuous.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hle0 : ∀ᶠ w : 𝕜 in 𝓝[≠] 0, ‖Q.eval w‖ ≤ max c 0 * ‖w ^ M‖ := by
            filter_upwards [hc'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw0
            simp only [eval_mul, eval_X, pow_succ', norm_mul] at hw
            exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr hw0)
          have ht0' : Filter.Tendsto (fun w : 𝕜 ↦ max c 0 * ‖w ^ M‖) (𝓝[≠] 0) (𝓝 0) := by
            have h0 : Filter.Tendsto (fun w : 𝕜 ↦ max c 0 * ‖w ^ M‖) (𝓝 0) (𝓝 0) := by
              simpa [zero_pow hM0] using
                (((continuous_pow M).norm.const_mul (max c 0)).continuousAt (x := (0 : 𝕜))).tendsto
            exact h0.mono_left nhdsWithin_le_nhds
          linarith [le_of_tendsto_of_tendsto hlim ht0' hle0]
        · simp only [eval_mul, eval_X, pow_succ', norm_mul] at hz
          exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr hz0)
    rw [ih hQdeg hQ_O, mul_zero]

private lemma isExpRationalOrder_iff_isBigO_rclike {𝕜 : Type*} [RCLike 𝕜]
    (fexp : 𝕜 → 𝕜) (hfexp : fexp = NormedSpace.exp) {N D : 𝕜[X]} (hD0 : D.eval 0 ≠ 0) (p : ℕ) :
    IsExpRationalOrder N D p ↔
      (fun z : 𝕜 ↦ N.eval z / D.eval z - fexp z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ (p + 1)) := by
  set M := max (p + 1) (max (N.natDegree + 1) (D.natDegree + 1))
  have hpM : p + 1 ≤ M := le_max_left _ _
  let E_M : 𝕜[X] := ∑ j ∈ Finset.range M, C (1 / (j ! : 𝕜)) * X ^ j
  have hEM_eval : ∀ z : 𝕜, E_M.eval z = ∑ j ∈ Finset.range M, z ^ j / (j ! : 𝕜) := fun z ↦ by
    rw [eval_finsetSum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [div_eq_inv_mul]
  have hD_O : (fun z : 𝕜 ↦ D.eval z) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) :=
    D.continuous.continuousAt.norm.isBoundedUnder_le.isBigO_const (one_ne_zero' 𝕜)
  have hD_inv_O : (fun z : 𝕜 ↦ (D.eval z)⁻¹) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) :=
    (D.continuous.continuousAt.inv₀ hD0).norm.isBoundedUnder_le.isBigO_const (one_ne_zero' 𝕜)
  have htail_M : (fun z : 𝕜 ↦ D.eval z * (fexp z - E_M.eval z)) =O[𝓝 0]
      (fun z : 𝕜 ↦ z ^ (p + 1)) := by
    have hexp_M : (fun z : 𝕜 ↦ fexp z - E_M.eval z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ (p + 1)) := by
      simp_rw [hEM_eval]; exact isBigO_exp_tail_rclike fexp hfexp (p + 1) M hpM
    simpa only [one_mul] using hD_O.mul hexp_M
  have hcoeff_prod : ∀ n < M, (D * E_M - N).coeff n =
      PowerSeries.coeff n ((D : PowerSeries 𝕜) * PowerSeries.exp 𝕜 - (N : PowerSeries 𝕜)) := by
    intro n hn
    rw [coeff_sub, map_sub, Polynomial.coeff_coe, coeff_mul, PowerSeries.coeff_mul]
    congr 1; refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have hjM : ij.2 < M :=
      lt_of_le_of_lt ((Nat.le_add_left ij.2 ij.1).trans (Finset.mem_antidiagonal.mp hij).le) hn
    have hEM_c : E_M.coeff ij.2 = 1 / (ij.2 ! : 𝕜) := by
      rw [finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hjM)]
    rw [Polynomial.coeff_coe, hEM_c, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
  have hdvd_isBigO : ∀ R : 𝕜[X], X ^ (p + 1) ∣ R →
      (fun z : 𝕜 ↦ R.eval z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ (p + 1)) := by
    rintro R ⟨Q, rfl⟩
    have hQ_O : (fun z : 𝕜 ↦ Q.eval z) =O[𝓝 0] (fun _ : 𝕜 ↦ (1 : 𝕜)) :=
      Q.continuous.continuousAt.norm.isBoundedUnder_le.isBigO_const (one_ne_zero' 𝕜)
    have hmul : (fun z : 𝕜 ↦ z ^ (p + 1) * Q.eval z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ (p + 1)) := by
      simpa only [mul_one] using (Asymptotics.isBigO_refl (fun z : 𝕜 ↦ z ^ (p + 1)) (𝓝 0)).mul hQ_O
    exact hmul.congr' (Filter.Eventually.of_forall fun z ↦ by simp) Filter.EventuallyEq.rfl
  have hev_ne : ∀ᶠ z : 𝕜 in 𝓝 0, D.eval z ≠ 0 := D.continuous.continuousAt.eventually_ne hD0
  constructor
  · rintro ⟨_, hzero⟩
    have hpoly_O : (fun z : 𝕜 ↦ (D * E_M - N).eval z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ (p + 1)) :=
      hdvd_isBigO _ (X_pow_dvd_iff.mpr fun n hn ↦ by
        rw [hcoeff_prod n (lt_of_lt_of_le hn hpM)]; exact hzero n (Nat.lt_succ_iff.mp hn))
    have hnum_O : (fun z : 𝕜 ↦ N.eval z - D.eval z * fexp z) =O[𝓝 0]
        (fun z : 𝕜 ↦ z ^ (p + 1)) :=
      (htail_M.add hpoly_O).neg_left.congr'
        (Filter.Eventually.of_forall fun z ↦ by simp only [eval_sub, eval_mul]; ring)
        Filter.EventuallyEq.rfl
    have hquot : (fun z : 𝕜 ↦ (D.eval z)⁻¹ * (N.eval z - D.eval z * fexp z)) =O[𝓝 0]
        (fun z : 𝕜 ↦ z ^ (p + 1)) := by simpa only [one_mul] using hD_inv_O.mul hnum_O
    refine hquot.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [hev_ne] with z hz; field_simp [hz]
  · intro hO
    refine ⟨hD0, fun n hn ↦ ?_⟩
    have hnum_O : (fun z : 𝕜 ↦ N.eval z - D.eval z * fexp z) =O[𝓝 0]
        (fun z : 𝕜 ↦ z ^ (p + 1)) := by
      have hmul : (fun z : 𝕜 ↦ D.eval z * (N.eval z / D.eval z - fexp z)) =O[𝓝 0]
          (fun z : 𝕜 ↦ z ^ (p + 1)) := by simpa only [one_mul] using hD_O.mul hO
      refine hmul.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [hev_ne] with z hz; field_simp [hz]
    have hpoly_O : (fun z : 𝕜 ↦ (D * E_M - N).eval z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ (p + 1)) :=
      (hnum_O.add htail_M).neg_left.congr'
        (Filter.Eventually.of_forall fun z ↦ by simp only [eval_sub, eval_mul]; ring)
        Filter.EventuallyEq.rfl
    set F : 𝕜[X] := D * E_M - N
    let T : 𝕜[X] := ∑ j ∈ Finset.range (p + 1), C (F.coeff j) * X ^ j
    have hrem_O : (fun z : 𝕜 ↦ (F - T).eval z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ (p + 1)) :=
      hdvd_isBigO _ (X_pow_dvd_iff.mpr fun j hj ↦ by
        rw [coeff_sub, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hj), sub_self])
    have hT_O : (fun z : 𝕜 ↦ T.eval z) =O[𝓝 0] (fun z : 𝕜 ↦ z ^ (p + 1)) :=
      (hpoly_O.sub hrem_O).congr' (Filter.Eventually.of_forall fun z ↦ by simp [eval_sub])
        Filter.EventuallyEq.rfl
    have hT_deg : T.natDegree < p + 1 := by
      refine (natDegree_sum_le (Finset.range (p + 1)) (fun j ↦ C (F.coeff j) * X ^ j)).trans_lt ?_
      rw [Finset.fold_max_lt]
      exact ⟨Nat.succ_pos p, fun j hj ↦
        (natDegree_C_mul_X_pow_le _ j).trans_lt (Finset.mem_range.mp hj)⟩
    have hcn : T.coeff n = 0 := by
      rw [eq_zero_of_poly_isBigO_pow_rclike hT_deg hT_O, coeff_zero]
    rw [finsetSum_coeff] at hcn; simp_rw [coeff_C_mul_X_pow] at hcn
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hn))] at hcn
    rw [← hcoeff_prod n (lt_of_lt_of_le (Nat.lt_succ_iff.mpr hn) hpM), hcn]

/-- Complex analytic characterization of `Polynomial.IsExpRationalOrder` for $N, D \in
\mathbb{R}[X]$ with $D(0) \neq 0$: formal order $p$ is equivalent to the asymptotic remainder bound
$N(z) / D(z) - e^z = O(z^{p+1})$ as $z \to 0$ in $\mathbb{C}$. -/
theorem isExpRationalOrder_iff_isBigO_complex {N D : ℝ[X]} (hD0 : D.eval 0 ≠ 0) (p : ℕ) :
    IsExpRationalOrder N D p ↔
      (fun z : ℂ ↦ aeval z N / aeval z D - Complex.exp z) =O[𝓝 0] (fun z : ℂ ↦ z ^ (p + 1)) := by
  have hDc0 : (D.map (algebraMap ℝ ℂ)).eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero]
    exact (map_ne_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective).mpr hD0
  rw [← isExpRationalOrder_map (algebraMap ℝ ℂ) N D p,
    isExpRationalOrder_iff_isBigO_rclike Complex.exp Complex.exp_eq_exp_ℂ hDc0 p]
  simp only [aeval_def, eval_map]

/-- Real analytic characterization of `Polynomial.IsExpRationalOrder` for $N, D \in \mathbb{R}[X]$
with $D(0) \neq 0$: formal order $p$ is equivalent to the asymptotic remainder bound
$N(x) / D(x) - e^x = O(x^{p+1})$ as $x \to 0$ in $\mathbb{R}$. -/
theorem isExpRationalOrder_iff_isBigO_real {N D : ℝ[X]} (hD0 : D.eval 0 ≠ 0) (p : ℕ) :
    IsExpRationalOrder N D p ↔
      (fun x : ℝ ↦ N.eval x / D.eval x - Real.exp x) =O[𝓝 0] (fun x : ℝ ↦ x ^ (p + 1)) :=
  isExpRationalOrder_iff_isBigO_rclike Real.exp Real.exp_eq_exp_ℝ hD0 p

/-! ### Nørsett–Wolfbrandt real-pole order barrier $p \le \deg N + 1$ -/

private lemma tendsto_exp_mul_eval_atBot_zero (P : ℝ[X]) :
    Filter.Tendsto (fun x : ℝ ↦ Real.exp x * P.eval x) Filter.atBot (𝓝 0) :=
  ((P.comp (-X)).tendsto_div_exp_atTop.comp Filter.tendsto_neg_atBot_atTop).congr fun x ↦ by
    simp only [Function.comp_apply, eval_comp, eval_neg, eval_X, neg_neg, Real.exp_neg,
      div_inv_eq_mul, mul_comm]

private lemma exists_isRoot_add_derivative_lt {P : ℝ[X]} (hP0 : P ≠ 0) {x_min : ℝ}
    (hx_root : P.IsRoot x_min) (hx_min : ∀ z ∈ P.roots.toFinset, x_min ≤ z) :
    ∃ y₀ < x_min, (P + P.derivative).IsRoot y₀ := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t * P.eval t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp t * (P + P.derivative).eval t) t := fun t ↦ by
    convert (Real.hasDerivAt_exp t).mul (P.hasDerivAt t) using 1; simp only [eval_add]; ring
  have hf_cont : Continuous f := Real.continuous_exp.mul P.continuous
  set t₀ := x_min - 1
  have ht₀_lt : t₀ < x_min := by linarith
  have ht₀_ne : P.eval t₀ ≠ 0 := fun hev ↦
    by linarith [hx_min t₀ (Multiset.mem_toFinset.mpr ((mem_roots hP0).mpr hev))]
  have hft₀_pos : 0 < |f t₀| := abs_pos.mpr (mul_ne_zero (Real.exp_ne_zero t₀) ht₀_ne)
  have htend : Filter.Tendsto (fun t ↦ |f t|) Filter.atBot (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero] using
      continuous_abs.continuousAt.tendsto.comp (tendsto_exp_mul_eval_atBot_zero P)
  obtain ⟨B, hB⟩ := Filter.eventually_atBot.mp (htend.eventually (gt_mem_nhds hft₀_pos))
  set M := min B (t₀ - 1)
  have hMt₀ : M < t₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hfM_lt : |f M| < |f t₀| := hB M (min_le_left _ _)
  have hfx_zero : |f x_min| = 0 := by simp [f, hx_root.eq_zero]
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨t₀, ⟨hMt₀.le, ht₀_lt.le⟩⟩ hf_cont.abs.continuousOn
  have hy₀_ge : |f t₀| ≤ |f y₀| := hy₀_max ⟨hMt₀.le, ht₀_lt.le⟩
  have hy₀_ne_M : y₀ ≠ M := fun h ↦ by subst h; linarith
  have hy₀_ne_x : y₀ ≠ x_min := fun h ↦ by subst h; linarith
  have hy₀_Ioo : y₀ ∈ Set.Ioo M x_min :=
    ⟨lt_of_le_of_ne hy₀_mem.1 hy₀_ne_M.symm, lt_of_le_of_ne hy₀_mem.2 hy₀_ne_x⟩
  have hfy₀_ne : f y₀ ≠ 0 := fun h ↦ by rw [h, abs_zero] at hy₀_ge; linarith
  have hderiv_zero : deriv f y₀ = 0 := by
    have hnhds : Set.Ioo M x_min ∈ 𝓝 y₀ := Ioo_mem_nhds hy₀_Ioo.1 hy₀_Ioo.2
    rcases lt_or_gt_of_ne hfy₀_ne with hneg | hpos
    · refine IsLocalMin.deriv_eq_zero ?_
      filter_upwards [hnhds, hf_cont.continuousAt.eventually (gt_mem_nhds hneg)] with t ht hts
      have habs : |f t| ≤ |f y₀| := hy₀_max ⟨ht.1.le, ht.2.le⟩
      rw [abs_of_neg hts, abs_of_neg hneg] at habs; linarith
    · refine IsLocalMax.deriv_eq_zero ?_
      filter_upwards [hnhds, hf_cont.continuousAt.eventually (lt_mem_nhds hpos)] with t ht hts
      have habs : |f t| ≤ |f y₀| := hy₀_max ⟨ht.1.le, ht.2.le⟩
      rwa [abs_of_pos hts, abs_of_pos hpos] at habs
  rw [(hf_deriv y₀).deriv] at hderiv_zero
  exact ⟨y₀, hy₀_Ioo.2, (mul_eq_zero.mp hderiv_zero).resolve_left (Real.exp_ne_zero y₀)⟩

/-- Closure of real-rooted polynomials under $P \mapsto P + P'$: if $P \in \mathbb{R}[X]$ splits
into linear factors over $\mathbb{R}$, then $P + P'$ also splits over $\mathbb{R}$. -/
theorem Splits.add_derivative {P : ℝ[X]} (hP : P.Splits) : (P + P.derivative).Splits := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp [Splits.zero]
  by_cases hd0 : P.natDegree = 0
  · rw [derivative_of_natDegree_zero hd0, add_zero]; exact hP
  set Q := P + P.derivative
  have hQdeg : Q.natDegree = P.natDegree :=
    natDegree_add_eq_left_of_natDegree_lt (natDegree_derivative_lt hd0)
  have hQ0 : Q ≠ 0 := fun h ↦ by rw [h, natDegree_zero] at hQdeg; omega
  let S : Finset ℝ := P.roots.toFinset
  have hS_card_roots : P.roots.card = P.natDegree := hP.natDegree_eq_card_roots.symm
  have hS_nonempty : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro hemp
    have : P.roots = 0 := Multiset.toFinset_eq_empty.mp hemp
    rw [this, Multiset.card_zero] at hS_card_roots; omega
  set r := S.card
  have hr_pos : 0 < r := Finset.card_pos.mpr hS_nonempty
  let x : Fin r ≃o S := S.orderIsoOfFin rfl
  let f : ℝ → ℝ := fun t ↦ Real.exp t * P.eval t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp t * Q.eval t) t := fun t ↦ by
    convert (Real.hasDerivAt_exp t).mul (P.hasDerivAt t) using 1
    simp only [Q, eval_add]; ring
  have hf_cont : Continuous f := Real.continuous_exp.mul P.continuous
  have hmult_S : ∀ z ∈ S, P.rootMultiplicity z - 1 ≤ Q.rootMultiplicity z := fun z _ ↦ by
    rw [le_rootMultiplicity_iff hQ0]
    have hdvdP : (X - C z) ^ P.rootMultiplicity z ∣ P := P.pow_rootMultiplicity_dvd z
    exact dvd_add ((pow_dvd_pow _ (Nat.sub_le _ 1)).trans hdvdP)
      (pow_sub_one_dvd_derivative_of_pow_dvd hdvdP)
  let zeroFin : Fin r := ⟨0, hr_pos⟩
  let x_min : ℝ := (x zeroFin : ℝ)
  have hx_min_le : ∀ z ∈ S, x_min ≤ z := fun z hz ↦
    Subtype.coe_le_coe.mpr
      ((x.monotone (Nat.zero_le (x.symm ⟨z, hz⟩))).trans_eq (x.apply_symm_apply ⟨z, hz⟩))
  obtain ⟨y₀, hy₀_lt, hy₀_root⟩ := exists_isRoot_add_derivative_lt hP0
    ((mem_roots hP0).mp (Multiset.mem_toFinset.mp (x zeroFin).property)) hx_min_le
  have hex_mid : ∀ i : Fin (r - 1),
      ∃ y ∈ Set.Ioo (x ⟨i.val, by omega⟩ : ℝ) (x ⟨i.val + 1, by omega⟩ : ℝ), Q.IsRoot y :=
    fun i ↦ by
      set a := (x ⟨i.val, by omega⟩ : ℝ)
      set b := (x ⟨i.val + 1, by omega⟩ : ℝ)
      have hlt_idx : (⟨i.val, by omega⟩ : Fin r) < ⟨i.val + 1, by omega⟩ := Nat.lt_succ_self i.val
      have hab : a < b := Subtype.coe_lt_coe.mpr (x.strictMono hlt_idx)
      have ha : P.eval a = 0 :=
        (mem_roots hP0).mp (Multiset.mem_toFinset.mp (x ⟨i.val, by omega⟩).property)
      have hb : P.eval b = 0 :=
        (mem_roots hP0).mp (Multiset.mem_toFinset.mp (x ⟨i.val + 1, by omega⟩).property)
      obtain ⟨y, hyIoo, hyderiv⟩ :=
        exists_deriv_eq_zero hab hf_cont.continuousOn (by simp [f, ha, hb])
      rw [(hf_deriv y).deriv] at hyderiv
      exact ⟨y, hyIoo, (mul_eq_zero.mp hyderiv).resolve_left (Real.exp_ne_zero y)⟩
  choose y_mid hy_mid_Ioo hy_mid_root using hex_mid
  let y : Fin r → ℝ := fun j ↦ if hj : j.val = 0 then y₀ else y_mid ⟨j.val - 1, by omega⟩
  have hy_root : ∀ j : Fin r, y j ∈ Q.roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, mem_roots hQ0]; dsimp only [y]
    split_ifs with hj
    · exact hy₀_root
    · exact hy_mid_root ⟨j.val - 1, by omega⟩
  have hy_notMem_S : ∀ j : Fin r, y j ∉ S := fun j hjS ↦ by
    dsimp only [y] at hjS; split_ifs at hjS with hj
    · linarith [hx_min_le y₀ hjS]
    · set k : Fin (r - 1) := ⟨j.val - 1, by omega⟩
      have hIoo := hy_mid_Ioo k
      let idx := x.symm ⟨y_mid k, hjS⟩
      have h1 : k.val < idx.val := by
        by_contra! hle
        have hval : y_mid k ≤ (x ⟨k.val, by omega⟩ : ℝ) := Subtype.coe_le_coe.mpr
          ((x.apply_symm_apply ⟨y_mid k, hjS⟩).symm.trans_le (x.monotone hle))
        linarith [hIoo.1]
      have h2 : idx.val < k.val + 1 := by
        by_contra! hge
        have hval : (x ⟨k.val + 1, by omega⟩ : ℝ) ≤ y_mid k := Subtype.coe_le_coe.mpr
          ((x.monotone (show (⟨k.val + 1, by omega⟩ : Fin r) ≤ idx from hge)).trans_eq
            (x.apply_symm_apply ⟨y_mid k, hjS⟩))
        linarith [hIoo.2]
      omega
  have hy_strictMono : StrictMono y := fun i j hij ↦ by
    dsimp only [y]; split_ifs with hi hj hj
    · omega
    · have hle : x_min ≤ (x ⟨j.val - 1, by omega⟩ : ℝ) :=
        Subtype.coe_le_coe.mpr (x.monotone (Nat.zero_le (j.val - 1)))
      linarith [(hy_mid_Ioo ⟨j.val - 1, by omega⟩).1]
    · omega
    · have h1 := (hy_mid_Ioo ⟨i.val - 1, by omega⟩).2
      have hidx : (⟨(i.val - 1) + 1, by omega⟩ : Fin r) ≤ ⟨j.val - 1, by omega⟩ := by
        change (i.val - 1) + 1 ≤ j.val - 1; have : i.val < j.val := hij; omega
      have h2 : (x ⟨(i.val - 1) + 1, by omega⟩ : ℝ) ≤ (x ⟨j.val - 1, by omega⟩ : ℝ) :=
        Subtype.coe_le_coe.mpr (x.monotone hidx)
      linarith [(hy_mid_Ioo ⟨j.val - 1, by omega⟩).1]
  let Y : Finset ℝ := Finset.univ.image y
  have hY_card : Y.card = r := by
    rw [Finset.card_image_of_injective _ hy_strictMono.injective, Finset.card_fin]
  have hY_sub : Y ⊆ Q.roots.toFinset \ S := fun z hz ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_sdiff.mpr ⟨hy_root j, hy_notMem_S j⟩
  have hsum_S : (∑ z ∈ S, (P.rootMultiplicity z - 1)) + r = P.natDegree := by
    calc (∑ z ∈ S, (P.rootMultiplicity z - 1)) + r
        = ∑ z ∈ S, (P.rootMultiplicity z - 1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ z ∈ S, P.rootMultiplicity z := Finset.sum_congr rfl fun z hz ↦
            Nat.sub_add_cancel (Nat.succ_le_iff.mpr ((rootMultiplicity_pos hP0).mpr
              ((mem_roots hP0).mp (Multiset.mem_toFinset.mp hz))))
      _ = P.roots.card := by simp_rw [← count_roots]; exact Multiset.toFinset_sum_count_eq P.roots
      _ = P.natDegree := hS_card_roots
  have hQ_roots_ge : Q.natDegree ≤ Q.roots.card := by
    calc Q.natDegree = P.natDegree := hQdeg
      _ = (∑ z ∈ S, (P.rootMultiplicity z - 1)) + r := hsum_S.symm
      _ ≤ (∑ z ∈ S, Q.rootMultiplicity z) + (Q.roots.toFinset \ S).card :=
          add_le_add (Finset.sum_le_sum hmult_S) (hY_card ▸ Finset.card_le_card hY_sub)
      _ ≤ (∑ z ∈ S, Q.roots.count z) + ∑ z ∈ Q.roots.toFinset \ S, Q.roots.count z := by
          simp_rw [count_roots, Finset.card_eq_sum_ones]
          refine add_le_add le_rfl (Finset.sum_le_sum fun z hz ↦ ?_)
          rw [← count_roots, Nat.succ_le_iff, Multiset.count_pos, ← Multiset.mem_toFinset]
          exact (Finset.mem_sdiff.mp hz).1
      _ = ∑ z ∈ S ∪ (Q.roots.toFinset \ S), Q.roots.count z :=
          (Finset.sum_union Finset.disjoint_sdiff).symm
      _ = Q.roots.card := by
          rw [Finset.union_sdiff_self_eq_union,
            ← Finset.sum_subset Finset.subset_union_right fun z _ hz ↦
              Multiset.count_eq_zero.mpr (fun hmem ↦ hz (Multiset.mem_toFinset.mpr hmem)),
            Multiset.toFinset_sum_count_eq]
  exact splits_iff_card_roots.mpr (le_antisymm (card_roots' Q) hQ_roots_ge)

private lemma derivative_mul_exp_sub (D N : ℝ[X]) :
    PowerSeries.derivative ((D : PowerSeries ℝ) * PowerSeries.exp ℝ - (N : PowerSeries ℝ)) =
      (((D + D.derivative : ℝ[X]) : PowerSeries ℝ) * PowerSeries.exp ℝ -
        (N.derivative : PowerSeries ℝ)) := by
  rw [map_sub, Derivation.leibniz, PowerSeries.derivative_coe, PowerSeries.derivative_coe,
    PowerSeries.derivative_exp, Polynomial.coe_add, smul_eq_mul, smul_eq_mul]; ring

private lemma iterate_add_derivative_splits {D : ℝ[X]} (hD : D.Splits) (k : ℕ) :
    ((fun P : ℝ[X] ↦ P + P.derivative)^[k] D).Splits := by
  induction k generalizing D with
  | zero => exact hD
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (Splits.add_derivative hD)

private lemma iterate_derivative_mul_exp_sub (D N : ℝ[X]) (k : ℕ) :
    (PowerSeries.derivative^[k])
        ((D : PowerSeries ℝ) * PowerSeries.exp ℝ - (N : PowerSeries ℝ)) =
      ((((fun P : ℝ[X] ↦ P + P.derivative)^[k] D : ℝ[X]) : PowerSeries ℝ) * PowerSeries.exp ℝ -
        ((Polynomial.derivative^[k] N : ℝ[X]) : PowerSeries ℝ)) := by
  induction k generalizing D N with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      derivative_mul_exp_sub, ih]

private lemma coeff_prod_one_sub_C_mul_X {d : ℕ} (γ : Fin d → ℝ) :
    (∏ i : Fin d, (1 - C (γ i) * X)).coeff 1 = -∑ i : Fin d, γ i ∧
      2 * (∏ i : Fin d, (1 - C (γ i) * X)).coeff 2 =
        (∑ i : Fin d, γ i) ^ 2 - ∑ i : Fin d, (γ i) ^ 2 := by
  induction d with
  | zero => simp [coeff_one]
  | succ d ih =>
    let γ' : Fin d → ℝ := fun i ↦ γ i.castSucc
    let P' : ℝ[X] := ∏ i : Fin d, (1 - C (γ' i) * X)
    have hP'0 : P'.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero]; simp [P', eval_prod]
    obtain ⟨ih1, ih2⟩ := ih γ'
    change P'.coeff 1 = -∑ i : Fin d, γ' i at ih1
    change 2 * P'.coeff 2 = (∑ i : Fin d, γ' i) ^ 2 - ∑ i : Fin d, γ' i ^ 2 at ih2
    have hexp : P' * (1 - C (γ (Fin.last d)) * X) = P' - C (γ (Fin.last d)) * (P' * X) := by ring
    have hc1 : (P' * (1 - C (γ (Fin.last d)) * X)).coeff 1 = P'.coeff 1 - γ (Fin.last d) := by
      rw [hexp, coeff_sub, coeff_C_mul, coeff_mul_X, hP'0, mul_one]
    have hc2 : (P' * (1 - C (γ (Fin.last d)) * X)).coeff 2 =
        P'.coeff 2 - γ (Fin.last d) * P'.coeff 1 := by
      rw [hexp, coeff_sub, coeff_C_mul, show (2 : ℕ) = 1 + 1 from rfl, coeff_mul_X]
    rw [Fin.prod_univ_castSucc, hc1, hc2, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    refine ⟨by change P'.coeff 1 - _ = -(∑ i, γ' i + _); linarith, ?_⟩
    change 2 * (P'.coeff 2 - γ (Fin.last d) * P'.coeff 1) =
      (∑ i, γ' i + γ (Fin.last d)) ^ 2 - (∑ i, γ' i ^ 2 + γ (Fin.last d) ^ 2)
    rw [ih1]; linear_combination ih2

private lemma exists_prod_one_sub_C_mul_X_of_splits {P : ℝ[X]} (hP : P.Splits)
    (hP0 : P.eval 0 = 1) :
    ∃ γ : Fin P.natDegree → ℝ, P = ∏ i : Fin P.natDegree, (1 - C (γ i) * X) := by
  have hP_ne : P ≠ 0 := fun h ↦ by simp [h] at hP0
  have hlen : P.roots.toList.length = P.natDegree := by
    rw [Multiset.length_toList, hP.natDegree_eq_card_roots]
  let v : Fin P.natDegree → ℝ := fun i ↦ P.roots.toList.get (i.cast hlen.symm)
  have hno_zero : ∀ i : Fin P.natDegree, v i ≠ 0 := fun i hvi ↦ by
    have hmem : (0 : ℝ) ∈ P.roots := hvi ▸ Multiset.mem_toList.mp (List.get_mem _ _)
    exact one_ne_zero (hP0.symm.trans ((mem_roots hP_ne).mp hmem))
  have hprod_roots : P = C P.leadingCoeff * ∏ i : Fin P.natDegree, (X - C (v i)) := by
    conv_lhs => rw [hP.eq_prod_roots, ← Multiset.coe_toList P.roots]
    rw [Multiset.map_coe, Multiset.prod_coe, ← List.ofFn_get P.roots.toList, List.map_ofFn,
      List.prod_ofFn]
    exact congrArg _
      (Equiv.prod_comp (finCongr hlen.symm) (fun i ↦ X - C (P.roots.toList.get i))).symm
  have heval0 : (1 : ℝ) = P.leadingCoeff * ∏ i : Fin P.natDegree, (-v i) := by
    simpa [hP0, eval_prod] using congrArg (eval 0) hprod_roots
  refine ⟨fun i ↦ (v i)⁻¹, ?_⟩
  have hfactor : ∀ i : Fin P.natDegree, X - C (v i) = C (-v i) * (1 - C (v i)⁻¹ * X) := fun i ↦ by
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hno_zero i),
      C_neg, C_neg, C_1]; ring
  conv_lhs => rw [hprod_roots]
  simp_rw [hfactor, Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, ← C_mul, ← heval0, C_1,
    one_mul]

/-- **Nørsett–Wolfbrandt Real-Pole Order Barrier (`Splits` form)**: If $N, D \in \mathbb{R}[X]$
give an order-$p$ rational approximation to $e^X$ at $0$ and $D$ splits over $\mathbb{R}$, then
$p \le \deg N + 1$. -/
theorem IsExpRationalOrder.le_natDegree_add_one_of_splits {N D : ℝ[X]} {p : ℕ}
    (h : IsExpRationalOrder N D p) (hD : D.Splits) : p ≤ N.natDegree + 1 := by
  by_contra! hlt
  set k := N.natDegree
  set Q₀ : ℝ[X] := (fun P : ℝ[X] ↦ P + P.derivative)^[k] D
  have hNk : Polynomial.derivative^[k] N = C ((k ! : ℝ) * N.leadingCoeff) := by
    ext m; rw [coeff_iterate_derivative, coeff_C]
    split_ifs with hm
    · subst hm; rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul, leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
  set c : ℝ := (k ! : ℝ) * N.leadingCoeff
  have hc_ne : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    (leadingCoeff_ne_zero.mpr h.num_ne_zero)
  have hvanish : ∀ j ≤ 2, PowerSeries.coeff j
      ((Q₀ : PowerSeries ℝ) * PowerSeries.exp ℝ - (C c : PowerSeries ℝ)) = 0 := fun j hj ↦ by
    have hiter := congrArg (PowerSeries.coeff j) (iterate_derivative_mul_exp_sub D N k)
    rw [hNk] at hiter
    rw [← hiter, PowerSeries.coeff_iterate_derivative, h.2 (j + k) (by omega), mul_zero]
  let P : ℝ[X] := C c⁻¹ * Q₀
  have hP_splits : P.Splits := (iterate_add_derivative_splits hD k).C_mul c⁻¹
  have hP_order : IsExpRationalOrder (1 : ℝ[X]) P 2 := by
    have hQ_order : IsExpRationalOrder (C c) Q₀ 2 := ⟨?_, hvanish⟩
    · have hmul := (isExpRationalOrder_C_mul (inv_ne_zero hc_ne) (C c) Q₀ 2).mpr hQ_order
      rwa [← C_mul, inv_mul_cancel₀ hc_ne, C_1] at hmul
    · have h0 := hvanish 0 (by decide)
      rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_exp,
        mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
        coeff_zero_eq_eval_zero, Polynomial.coeff_coe, coeff_C_zero, sub_eq_zero] at h0
      exact h0.symm ▸ hc_ne
  have hP0 : P.eval 0 = 1 := by simpa using hP_order.eval_zero_eq.symm
  have hsum_P := ((isExpRationalOrder_iff_sum_coeff (1 : ℝ[X]) P 2).mp hP_order).2
  have hPc0 : P.coeff 0 = 1 := by rwa [coeff_zero_eq_eval_zero]
  have hPc1 : P.coeff 1 = -1 := by
    have h1 := hsum_P 1 (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
      div_one, hPc0, coeff_one, one_ne_zero, ↓reduceIte] at h1
    linarith
  have hPc2 : P.coeff 2 = 1 / 2 := by
    have h2 := hsum_P 2 (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
    have hfac2 : ((2 - 0)! : ℝ) = 2 := by norm_num
    simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, div_one, hfac2, hPc0, hPc1, coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte] at h2
    linarith
  obtain ⟨γ, hγ⟩ := exists_prod_one_sub_C_mul_X_of_splits hP_splits hP0
  obtain ⟨hc1_eq, hc2_eq⟩ := coeff_prod_one_sub_C_mul_X γ
  have hc1_P : P.coeff 1 = -∑ i : Fin P.natDegree, γ i :=
    (congrArg (fun R : ℝ[X] ↦ R.coeff 1) hγ).trans hc1_eq
  have hc2_P : 2 * P.coeff 2 = (∑ i : Fin P.natDegree, γ i) ^ 2 -
      ∑ i : Fin P.natDegree, (γ i) ^ 2 :=
    (congrArg (fun R : ℝ[X] ↦ 2 * R.coeff 2) hγ).trans hc2_eq
  rw [hPc1] at hc1_P; rw [hPc2] at hc2_P
  have hsum1 : ∑ i : Fin P.natDegree, γ i = 1 := by linarith
  have hsum2 : ∑ i : Fin P.natDegree, (γ i) ^ 2 = 0 := by nlinarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (γ i)).mp hsum2
  have hγ_zero : ∀ i : Fin P.natDegree, γ i = 0 := fun i ↦
    sq_eq_zero_iff.mp (hall_zero i (Finset.mem_univ i))
  simp [hγ_zero] at hsum1

private lemma splits_of_forall_aeval_complex_im_eq_zero {P : ℝ[X]}
    (hroots : ∀ z : ℂ, aeval z P = 0 → z.im = 0) : P.Splits :=
  Splits.of_splits_algebraMap (IsAlgClosed.splits (P.map (algebraMap ℝ ℂ))) fun z hz ↦
    ⟨z.re, Complex.ext rfl (hroots z (mem_rootSet.mp hz).2).symm⟩

/-- **Nørsett–Wolfbrandt Real-Pole Order Barrier (Reduced Complex-Pole Form)**: For $N, D \in
\mathbb{R}[X]$, if $N / D$ approximates $e^X$ to order $p$ at $0$ and every complex root of the
reduced denominator $D / \gcd(N, D)$ is real, then
$p \le \deg(N / \gcd(N, D)) + 1 \le \deg N + 1$. -/
theorem IsExpRationalOrder.le_div_gcd_natDegree_add_one_of_im_eq_zero [DecidableEq ℝ]
    {N D : ℝ[X]} {p : ℕ} (h : IsExpRationalOrder N D p)
    (hpoles : ∀ z : ℂ, aeval z (D / EuclideanDomain.gcd N D) = 0 → z.im = 0) :
    p ≤ (N / EuclideanDomain.gcd N D).natDegree + 1 :=
  (isExpRationalOrder_div_gcd h).le_natDegree_add_one_of_splits
    (splits_of_forall_aeval_complex_im_eq_zero hpoles)

/-- **Nørsett–Wolfbrandt Real-Pole Order Barrier (Complex-Pole Form)**: For $N, D \in
\mathbb{R}[X]$, if $N / D$ approximates $e^X$ to order $p$ at $0$ and every complex root of the
reduced denominator $D / \gcd(N, D)$ is real, then $p \le \deg N + 1$. -/
theorem IsExpRationalOrder.le_natDegree_add_one_of_im_eq_zero [DecidableEq ℝ]
    {N D : ℝ[X]} {p : ℕ} (h : IsExpRationalOrder N D p)
    (hpoles : ∀ z : ℂ, aeval z (D / EuclideanDomain.gcd N D) = 0 → z.im = 0) :
    p ≤ N.natDegree + 1 :=
  (h.le_div_gcd_natDegree_add_one_of_im_eq_zero hpoles).trans (Nat.add_le_add_right
    (natDegree_le_of_dvd (EuclideanDomain.div_dvd_of_dvd (EuclideanDomain.gcd_dvd_left N D))
      h.num_ne_zero) 1)

/-- Unreduced complex-root specialization: if $N / D$ approximates $e^X$ to order $p$ at $0$ and
every complex root of $D$ is real, then $p \le \deg N + 1$. -/
theorem IsExpRationalOrder.le_natDegree_add_one_of_aeval_im_eq_zero {N D : ℝ[X]} {p : ℕ}
    (h : IsExpRationalOrder N D p) (hroots : ∀ z : ℂ, aeval z D = 0 → z.im = 0) :
    p ≤ N.natDegree + 1 :=
  h.le_natDegree_add_one_of_splits (splits_of_forall_aeval_complex_im_eq_zero hroots)

/-! ### Decay-at-infinity characterization and degree-constrained Runge–Kutta bounds -/

private lemma eventually_eval_ne_zero_cobounded {P : ℂ[X]} (hP : P ≠ 0) :
    ∀ᶠ z : ℂ in Bornology.cobounded ℂ, P.eval z ≠ 0 := by
  obtain ⟨c, hc⟩ := (isEquivalent_cobounded_leading_monomial (P := P)).symm.isBigO.bound
  filter_upwards [hc, tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with z hzc hz1 hzero
  rw [hzero, norm_zero, mul_zero, norm_mul, norm_pow] at hzc
  linarith [mul_pos (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP))
    (pow_pos (lt_of_lt_of_le zero_lt_one hz1) P.natDegree)]

/-- For a nonzero numerator $N \in \mathbb{R}[X]$ and nonzero denominator $D \in \mathbb{R}[X]$,
the complex rational function $z \mapsto N(z) / D(z)$ decays to $0$ as $|z| \to \infty$ if and
only if $\deg N < \deg D$. -/
theorem tendsto_aeval_div_cobounded_zero_iff {N D : ℝ[X]} (hN : N ≠ 0) (hD : D ≠ 0) :
    Filter.Tendsto (fun z : ℂ ↦ aeval z N / aeval z D) (Bornology.cobounded ℂ) (𝓝 0) ↔
      N.natDegree < D.natDegree := by
  let Nc : ℂ[X] := N.map (algebraMap ℝ ℂ)
  let Dc : ℂ[X] := D.map (algebraMap ℝ ℂ)
  have hNc : Nc ≠ 0 := Polynomial.map_ne_zero hN
  have hDc : Dc ≠ 0 := Polynomial.map_ne_zero hD
  have hNdeg : Nc.natDegree = N.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective N
  have hDdeg : Dc.natDegree = D.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective D
  have haeval : (fun z : ℂ ↦ aeval z N / aeval z D) = fun z : ℂ ↦ Nc.eval z / Dc.eval z := by
    ext z; simp [Nc, Dc, aeval_def, eval_map]
  rw [haeval, ← hNdeg, ← hDdeg]
  refine ⟨fun htend ↦ ?_, fun hlt ↦
    (isLittleO_cobounded_of_degree_lt (degree_lt_degree hlt)).tendsto_div_nhds_zero⟩
  by_contra! hle
  have hdeg_le : Dc.degree ≤ Nc.degree := by
    rw [degree_eq_natDegree hDc, degree_eq_natDegree hNc]; exact Nat.cast_le.mpr hle
  obtain ⟨C, hC⟩ := (isBigO_cobounded_of_degree_le hdeg_le).bound
  set C' := max C 1
  have hC'_pos : 0 < C' := by positivity
  have hlt : ∀ᶠ z : ℂ in Bornology.cobounded ℂ,
      Nc.eval z / Dc.eval z ∈ Metric.ball (0 : ℂ) (2 * C')⁻¹ :=
    htend.eventually (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (mul_pos two_pos hC'_pos)))
  obtain ⟨z, ⟨⟨hzC, hzN⟩, hzD⟩, hzlt⟩ := (((hC.and (eventually_eval_ne_zero_cobounded hNc)).and
    (eventually_eval_ne_zero_cobounded hDc)).and hlt).exists
  rw [Metric.mem_ball, dist_zero_right, norm_div] at hzlt
  have hDc_pos : 0 < ‖Dc.eval z‖ := norm_pos_iff.mpr hzD
  have hNc_pos : 0 < ‖Nc.eval z‖ := norm_pos_iff.mpr hzN
  have h1 : ‖Nc.eval z‖ < (2 * C')⁻¹ * ‖Dc.eval z‖ := (div_lt_iff₀ hDc_pos).mp hzlt
  have h2 : ‖Dc.eval z‖ ≤ C' * ‖Nc.eval z‖ :=
    hzC.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hNc_pos.le)
  have h3 : ‖Nc.eval z‖ < (2 * C')⁻¹ * (C' * ‖Nc.eval z‖) :=
    lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : (2 * C')⁻¹ * (C' * ‖Nc.eval z‖) = ‖Nc.eval z‖ / 2 := by field_simp [hC'_pos.ne']
  linarith

/-- General degree-constrained Padé bound (covering both standard $\sigma = 0$ and stiffly accurate
$\sigma = 1$ Runge–Kutta stability functions): if $N / D$ has exponential order $p$ over a
characteristic-zero field $K$, $\deg D \le d$, and either $(\sigma = 0 \wedge \deg N \le d)$ or
$(\sigma = 1 \wedge \deg N + 1 \le d)$, then $\lfloor (p + 1 + \sigma) / 2 \rfloor \le d$. -/
theorem IsExpRationalOrder.add_one_add_div_two_le {K : Type*} [Field K] [CharZero K]
    {N D : K[X]} {p d σ : ℕ} (h : IsExpRationalOrder N D p) (hD : D.natDegree ≤ d)
    (hσ : (σ = 0 ∧ N.natDegree ≤ d) ∨ (σ = 1 ∧ N.natDegree + 1 ≤ d)) :
    (p + 1 + σ) / 2 ≤ d := by
  have hp := h.le_add_natDegree
  rcases hσ with ⟨rfl, hN⟩ | ⟨rfl, hN⟩ <;> omega

/-- Real-pole degree-constrained Nørsett–Wolfbrandt bound (covering both $\sigma = 0$ and stiffly
accurate $\sigma = 1$ diagonally implicit Runge–Kutta stability functions): if $N / D$ has
exponential order $p$ over $\mathbb{R}$, $D$ splits over $\mathbb{R}$, and either
$(\sigma = 0 \wedge \deg N \le d)$ or $(\sigma = 1 \wedge \deg N + 1 \le d)$, then
$p \le d + 1 - \sigma$. -/
theorem IsExpRationalOrder.le_add_one_sub_of_splits {N D : ℝ[X]} {p d σ : ℕ}
    (h : IsExpRationalOrder N D p) (hD : D.Splits)
    (hσ : (σ = 0 ∧ N.natDegree ≤ d) ∨ (σ = 1 ∧ N.natDegree + 1 ≤ d)) :
    p ≤ d + 1 - σ := by
  have hp := h.le_natDegree_add_one_of_splits hD
  rcases hσ with ⟨rfl, hN⟩ | ⟨rfl, hN⟩ <;> omega

/-! ### Sharpness, separation, and non-vacuity witnesses -/

/-- The trivial rational function $1 / 1$ over $\mathbb{R}$ approximates $e^X$ to order $0$. -/
theorem isExpRationalOrder_one_one_zero : IsExpRationalOrder (1 : ℝ[X]) 1 0 := by
  rw [isExpRationalOrder_iff_sum_coeff]
  refine ⟨by simp, fun n hn ↦ ?_⟩
  obtain rfl : n = 0 := by omega
  rw [Finset.sum_range_one]; simp

/-- Negative witness: the constant rational function $1 / 1$ over $\mathbb{R}$ fails order-$1$
exponential approximation. -/
theorem not_isExpRationalOrder_one_one_one : ¬ IsExpRationalOrder (1 : ℝ[X]) 1 1 := by
  rw [isExpRationalOrder_iff_sum_coeff]; rintro ⟨-, h⟩
  have h1 := h 1 le_rfl
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    div_one, coeff_one, one_ne_zero, ↓reduceIte] at h1
  norm_num at h1

/-- Non-vacuity witness for `Polynomial.IsExpRationalOrder` over $\mathbb{R}$ at positive order. -/
theorem exists_isExpRationalOrder : ∃ N D : ℝ[X], IsExpRationalOrder N D 2 :=
  ⟨(padeExpNum 1 1).map (algebraMap ℚ ℝ), (padeExpDenom 1 1).map (algebraMap ℚ ℝ),
    isExpRationalOrder_padeExp 1 1⟩

/-- Non-tautology witness for `Polynomial.IsExpRationalOrder` over $\mathbb{R}$. -/
theorem exists_not_isExpRationalOrder : ∃ N D : ℝ[X], ¬ IsExpRationalOrder N D 1 :=
  ⟨1, 1, not_isExpRationalOrder_one_one_one⟩

/-- Sharpness witness for $p = \deg N + 1$ with a simple real pole: the $[1/1]$ Padé pair
$(1 + \frac{1}{2} X,\, 1 - \frac{1}{2} X) \in \mathbb{R}[X]^2$ splits over $\mathbb{R}$ and
achieves order $p = 2 = \deg N + 1 = \deg N + \deg D$. -/
theorem isExpRationalOrder_linear_pade :
    IsExpRationalOrder (1 + C (1 / 2 : ℝ) * X) (1 - C (1 / 2 : ℝ) * X) 2 ∧
      (1 - C (1 / 2 : ℝ) * X : ℝ[X]).Splits ∧
      (1 + C (1 / 2 : ℝ) * X : ℝ[X]).natDegree = 1 ∧
      (1 - C (1 / 2 : ℝ) * X : ℝ[X]).natDegree = 1 := by
  have hnum_eq : ((padeExpNum 1 1).map (algebraMap ℚ ℝ)) = 1 + C (1 / 2 : ℝ) * X := by
    ext k; rcases k with _ | _ | k
    · simp
    · simp [coeff_one, padeExpOmega_one]; norm_num
    · rw [coeff_map, coeff_padeExpNum, padeExpOmega_of_gt (by omega), map_zero]; simp [coeff_one]
  have hden_eq : ((padeExpDenom 1 1).map (algebraMap ℚ ℝ)) = 1 - C (1 / 2 : ℝ) * X := by
    rw [padeExpDenom_one_right]
    simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, map_C, Polynomial.map_X,
      map_div₀, map_one, map_natCast]; norm_num
  have hdeg : (1 - C (1 / 2 : ℝ) * X).natDegree = 1 := by compute_degree!
  refine ⟨by have hp := isExpRationalOrder_padeExp (K := ℝ) 1 1; rwa [hnum_eq, hden_eq] at hp,
    Splits.of_natDegree_le_one_of_invertible hdeg.le (invertibleOfNonzero
      (leadingCoeff_ne_zero.mpr fun h ↦ by rw [h, natDegree_zero] at hdeg; omega)),
    by compute_degree!, hdeg⟩

/-- Strict separation witness between the Nørsett–Wolfbrandt real-pole bound $\deg N + 1 = 2$ and
the unrestricted Padé bound $\deg N + \deg D = 3$: the SDIRK stability pair
$N(X) = 1 + (\sqrt{2} - 1) X$, $D(X) = (1 - (1 - \frac{\sqrt{2}}{2}) X)^2$ has a repeated real pole,
$\deg N = 1$, $\deg D = 2$, achieves exact order $p = 2 = \deg N + 1 < 3 = \deg N + \deg D$, and
fails order $3$. -/
theorem isExpRationalOrder_repeated_real_pole :
    let γ : ℝ := 1 - Real.sqrt 2 / 2
    let N : ℝ[X] := 1 + C (Real.sqrt 2 - 1) * X
    let D : ℝ[X] := (1 - C γ * X) ^ 2
    IsExpRationalOrder N D 2 ∧ ¬ IsExpRationalOrder N D 3 ∧
      D.Splits ∧ N.natDegree = 1 ∧ D.natDegree = 2 := by
  intro γ N D
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hγ_ne : γ ≠ 0 := fun h0 ↦ by
    have : Real.sqrt 2 = 2 := by dsimp [γ] at h0; linarith
    nlinarith [hsq2]
  have hlin_deg : (1 - C γ * X).natDegree = 1 := by compute_degree!
  have hD_deg : D.natDegree = 2 := by dsimp [D]; rw [natDegree_pow, hlin_deg]
  have hN_deg : N.natDegree = 1 := by
    have : Real.sqrt 2 - 1 ≠ 0 := fun h0 ↦ by nlinarith [hsq2, show Real.sqrt 2 = 1 by linarith]
    dsimp [N]; compute_degree!
  have hD_splits : D.Splits := Splits.pow (Splits.of_natDegree_le_one_of_invertible hlin_deg.le
    (invertibleOfNonzero (leadingCoeff_ne_zero.mpr fun h ↦ by
      rw [h, natDegree_zero] at hlin_deg; omega))) 2
  have hD_eq : D = 1 - C (2 * γ) * X + C (γ ^ 2) * X ^ 2 := by
    dsimp [D]; rw [C_pow, show (2 : ℝ) * γ = γ + γ from two_mul γ, C_add]; ring
  have hDc0 : D.coeff 0 = 1 := by
    rw [hD_eq, coeff_add, coeff_sub, AddMonoidAlgebra.coeff_one_zero (M := ℕ), coeff_C_mul,
      coeff_C_mul_X_pow]; simp
  have hDc1 : D.coeff 1 = -(2 * γ) := by
    rw [hD_eq, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul_X_pow]; simp [coeff_one]
  have hDc2 : D.coeff 2 = γ ^ 2 := by
    rw [hD_eq, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul_X_pow]; simp [coeff_one, coeff_X]
  have hNc1 : N.coeff 1 = Real.sqrt 2 - 1 := by dsimp [N]; simp [coeff_one]
  have hord2 : IsExpRationalOrder N D 2 := by
    rw [isExpRationalOrder_iff_sum_coeff]
    refine ⟨by rw [← coeff_zero_eq_eval_zero, hDc0]; exact one_ne_zero, fun n hn ↦ ?_⟩
    interval_cases n
    · rw [Finset.sum_range_one]; dsimp [N]; simp [hDc0]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
        div_one, hDc0, hDc1, hNc1]
      dsimp [γ]; ring
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hfac2 : ((2 - 0)! : ℝ) = 2 := by norm_num
      have hNc2 : N.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [Nat.sub_self, show 2 - 1 = 1 from rfl, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, div_one, hfac2, hDc0, hDc1, hDc2, hNc2]
      dsimp [γ]; nlinarith [hsq2]
  exact ⟨hord2, fun h3 ↦ by have := h3.le_natDegree_add_one_of_splits hD_splits; omega,
    hD_splits, hN_deg, hD_deg⟩

end Polynomial
