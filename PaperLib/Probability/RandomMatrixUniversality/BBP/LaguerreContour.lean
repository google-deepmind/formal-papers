module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerrePoly
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Laguerre Integral Christoffel--Darboux, Wallis Recursion, and Circular Contour Integrals

This module builds on `LaguerrePoly` to establish:
* `ProbabilityTheory.laguerreCDKernel_eq_integral_Ioi`: exact integral Christoffel--Darboux
  representation valid both on and off the diagonal `x = y`.
* `ProbabilityTheory.integral_laguerrePsi_step`,
  `ProbabilityTheory.integral_laguerrePsi_odd_eq_zero`,
  `ProbabilityTheory.integral_laguerrePsi_even_sq_of_odd_d`,
  `ProbabilityTheory.tendsto_recCoeff_rpow_mul_integral_laguerrePsi`: exact Wallis recursion,
  closed form, and Stirling limit `a_{2m-1}^{1/2} ∫_0^∞ ψ_{2m-2} → 2`.
* `ProbabilityTheory.ofReal_neg_one_pow_mul_laguerrePoly_eq_circle_integral`,
  `ProbabilityTheory.ofReal_laguerrePoly_eq_circle_integral`: circular Cauchy contour integrals
  for `(-1)^k L_k^{(d)}(x)` and `L_k^{(d)}(x)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

private lemma mul_rpow_self {x p : ℝ} (hx : 0 < x) : x * x ^ p = x ^ (p + 1) := by
  calc x * x ^ p = x ^ (1 : ℝ) * x ^ p := by rw [Real.rpow_one]
    _ = x ^ (1 + p) := (Real.rpow_add hx 1 p).symm
    _ = x ^ (p + 1) := by congr 1; ring

private lemma integral_Ioi_rpow_mul_exp_neg_div_two {p : ℝ} (hp : -1 < p) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ p * Real.exp (-x / 2) = 2 ^ (p + 1) * Real.Gamma (p + 1) := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (g := fun u : ℝ ↦ u ^ p * Real.exp (-u)) (a := (0 : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num)
  have heq : ∫ u in Set.Ioi (0 : ℝ), u ^ p * Real.exp (-u) = Real.Gamma (p + 1) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [add_sub_cancel_right, mul_comm]
  rw [mul_zero, inv_inv, smul_eq_mul, heq] at hcomp
  have hmul : ∫ x in Set.Ioi (0 : ℝ), x ^ p * Real.exp (-x / 2) =
      2 ^ p * ∫ x in Set.Ioi (0 : ℝ), (2⁻¹ * x) ^ p * Real.exp (-(2⁻¹ * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    have hpow : (2 : ℝ) ^ p * (2⁻¹ * x) ^ p = x ^ p := by
      rw [Real.mul_rpow (by norm_num) hx0.le, ← mul_assoc,
        ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [← mul_assoc, hpow]; congr 2; ring
  rw [hmul, hcomp, ← mul_assoc, Real.rpow_add two_pos, Real.rpow_one]


/-- Exact integral representation of the Laguerre Christoffel--Darboux kernel (valid on and off
the diagonal `x = y` for all `x > 0, y > 0`):
`K_N(x, y) = -(a_N / 2) ∫_1^∞ (φ_N(t x) φ_{N-1}(t y) + φ_{N-1}(t x) φ_N(t y)) dt`. -/
theorem laguerreCDKernel_eq_integral_Ioi (d : ℕ) {N : ℕ} (hN : 1 ≤ N)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    laguerreCDKernel d N x y =
      -(laguerreRecCoeff d N / 2) *
        ∫ t in Set.Ioi (1 : ℝ),
          (laguerrePhi d N (t * x) * laguerrePhi d (N - 1) (t * y) +
            laguerrePhi d (N - 1) (t * x) * laguerrePhi d N (t * y)) := by
  let F : ℝ → ℝ := fun t ↦ t * laguerreCDKernel d N (t * x) (t * y)
  let G : ℝ → ℝ := fun t ↦ (laguerreRecCoeff d N / 2) *
    (laguerrePhi d N (t * x) * laguerrePhi d (N - 1) (t * y) +
      laguerrePhi d (N - 1) (t * x) * laguerrePhi d N (t * y))
  have hphi_eq_mul_psi (k : ℕ) {u : ℝ} (hu : 0 < u) :
      u * laguerrePsi d k u = Real.sqrt u * laguerrePhi d k u := by
    rw [laguerrePsi_def, laguerrePhi_def, Real.sqrt_eq_rpow u]
    have h1 : u * u ^ (((d : ℝ) - 1) / 2) = u ^ ((1 : ℝ) / 2) * u ^ ((d : ℝ) / 2) := by
      rw [mul_rpow_self hu, ← Real.rpow_add hu]; congr 1; ring
    linear_combination
      (Real.sqrt ((k.factorial : ℝ) / ((k + d).factorial : ℝ)) *
        Real.exp (-u / 2) * laguerrePoly d k u) * h1
  have hF_rep {s : ℝ} (hs : 0 < s) : F s =
      (Real.sqrt (x * y))⁻¹ * ∑ k ∈ Finset.range N,
        ((s * x) * laguerrePsi d k (s * x)) * ((s * y) * laguerrePsi d k (s * y)) := by
    dsimp only [F]
    rw [laguerreCDKernel_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hphi_eq_mul_psi k (mul_pos hs hx), hphi_eq_mul_psi k (mul_pos hs hy),
      Real.sqrt_mul hs.le, Real.sqrt_mul hs.le, Real.sqrt_mul hx.le]
    have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsqy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    field_simp [hsqx, hsqy]
    rw [Real.sq_sqrt hs.le]; ring
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt F (G t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have htx : 0 < t * x := mul_pos ht0 hx
    have hty : 0 < t * y := mul_pos ht0 hy
    have hev : F =ᶠ[nhds t] fun s ↦ (Real.sqrt (x * y))⁻¹ * ∑ k ∈ Finset.range N,
        ((s * x) * laguerrePsi d k (s * x)) * ((s * y) * laguerrePsi d k (s * y)) := by
      filter_upwards [Ioi_mem_nhds ht0] with s hs
      exact hF_rep hs
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_sum : HasDerivAt (fun s ↦ (Real.sqrt (x * y))⁻¹ * ∑ k ∈ Finset.range N,
          ((s * x) * laguerrePsi d k (s * x)) * ((s * y) * laguerrePsi d k (s * y)))
        ((Real.sqrt (x * y))⁻¹ * ∑ k ∈ Finset.range N,
          (((1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) (t * x) -
              laguerreRecCoeff d k * laguerrePsi d (k - 1) (t * x))) * (1 * x) *
            ((t * y) * laguerrePsi d k (t * y)) +
           ((t * x) * laguerrePsi d k (t * x)) *
            (((1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) (t * y) -
              laguerreRecCoeff d k * laguerrePsi d (k - 1) (t * y))) * (1 * y)))) t := by
      refine HasDerivAt.const_mul (Real.sqrt (x * y))⁻¹
        (HasDerivAt.fun_sum (u := Finset.range N) fun k _ ↦ ?_)
      have hdx : HasDerivAt (fun s ↦ (s * x) * laguerrePsi d k (s * x))
          ((1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) (t * x) -
            laguerreRecCoeff d k * laguerrePsi d (k - 1) (t * x)) * (1 * x)) t := by
        simpa [Function.comp_def] using
          (hasDerivAt_mul_laguerrePsi d k htx).comp t ((hasDerivAt_id t).mul_const x)
      have hdy : HasDerivAt (fun s ↦ (s * y) * laguerrePsi d k (s * y))
          ((1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) (t * y) -
            laguerreRecCoeff d k * laguerrePsi d (k - 1) (t * y)) * (1 * y)) t := by
        simpa [Function.comp_def] using
          (hasDerivAt_mul_laguerrePsi d k hty).comp t ((hasDerivAt_id t).mul_const y)
      exact hdx.mul hdy
    convert hd_sum using 1
    have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range n,
          (((1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) (t * x) -
              laguerreRecCoeff d k * laguerrePsi d (k - 1) (t * x))) * (1 * x) *
            ((t * y) * laguerrePsi d k (t * y)) +
           ((t * x) * laguerrePsi d k (t * x)) *
            (((1 / 2 : ℝ) * (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) (t * y) -
              laguerreRecCoeff d k * laguerrePsi d (k - 1) (t * y))) * (1 * y))) =
        (1 / 2 : ℝ) * (x * y) * t * laguerreRecCoeff d n *
          (laguerrePsi d n (t * x) * laguerrePsi d (n - 1) (t * y) +
            laguerrePsi d (n - 1) (t * x) * laguerrePsi d n (t * y)) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        rw [Finset.sum_range_succ]
        cases m with
        | zero => simp [laguerreRecCoeff_zero]; ring
        | succ m =>
          have hprev := ih (Nat.succ_pos m)
          simp only [Nat.add_sub_cancel] at hprev ⊢
          linarith
    rw [htele N hN]
    have hpsi_to_phi (k : ℕ) {u : ℝ} (hu : 0 < u) :
        laguerrePsi d k u = (Real.sqrt u)⁻¹ * laguerrePhi d k u := by
      have h := hphi_eq_mul_psi k hu
      have hsq : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
      have h' : Real.sqrt u * (Real.sqrt u * laguerrePsi d k u) =
          Real.sqrt u * laguerrePhi d k u := by
        linear_combination h + laguerrePsi d k u * Real.mul_self_sqrt hu.le
      rw [← mul_left_cancel₀ hsq h', ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
    rw [hpsi_to_phi N htx, hpsi_to_phi (N - 1) hty, hpsi_to_phi (N - 1) htx,
      hpsi_to_phi N hty, Real.sqrt_mul ht0.le, Real.sqrt_mul ht0.le, Real.sqrt_mul hx.le]
    dsimp only [G]
    have hne1 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hne2 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hne3 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    field_simp [hne1, hne2, hne3]
    rw [Real.sq_sqrt ht0.le, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]; ring
  have hint_pair (j k : ℕ) : IntegrableOn
      (fun t : ℝ ↦ laguerrePhi d j (t * x) * laguerrePhi d k (t * y)) (Set.Ioi (1 : ℝ)) volume := by
    have h := (integrableOn_pow_mul_laguerrePhi_mul_scaled_Ioi d j k 0 hx hy).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)
    simpa using h
  have hintG : IntegrableOn G (Set.Ioi (1 : ℝ)) volume :=
    ((hint_pair N (N - 1)).add (hint_pair (N - 1) N)).const_mul _
  have hF_lim : Tendsto F atTop (nhds 0) := by
    refine Tendsto.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ (hF_rep ht).symm) ?_
    have hsum : Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range N,
          ((t * x) * laguerrePsi d k (t * x)) * ((t * y) * laguerrePsi d k (t * y)))
        atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑ _k ∈ Finset.range N, (0 : ℝ) by simp]
      refine tendsto_finsetSum _ fun k _ ↦ ?_
      have h1 := (tendsto_mul_laguerrePsi_atTop d k).comp
        (Filter.Tendsto.atTop_mul_const hx tendsto_id)
      have h2 := (tendsto_mul_laguerrePsi_atTop d k).comp
        (Filter.Tendsto.atTop_mul_const hy tendsto_id)
      simpa using h1.mul h2
    simpa using hsum.const_mul (Real.sqrt (x * y))⁻¹
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintG hF_lim
  simp only [G, F, one_mul, zero_sub] at hftc
  rw [integral_const_mul] at hftc
  linarith

/-! ### Wallis Recursion and Asymptotics for `∫_0^∞ laguerrePsi` -/

/-- Exact two-step Wallis recursion for `∫_0^∞ laguerrePsi d k x` (`d ≥ 1`). -/
theorem integral_laguerrePsi_step {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    laguerreRecCoeff d (k + 1) * ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d (k + 1) x =
      laguerreRecCoeff d k * ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d (k - 1) x := by
  let f : ℝ → ℝ := fun x ↦ x * laguerrePsi d k x
  let f' : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) *
    (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) x -
      laguerreRecCoeff d k * laguerrePsi d (k - 1) x)
  have hcont : ContinuousWithinAt f (Set.Ici (0 : ℝ)) 0 := by
    rw [ContinuousWithinAt, show f 0 = 0 by simp [f], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hmem⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (tendsto_mul_laguerrePsi_zero hd k) ε hε
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩
    rcases (show 0 ≤ x from hx).eq_or_lt with rfl | hpos
    · simpa [f] using hε
    · exact hmem hpos hdist
  have hint' : IntegrableOn f' (Set.Ioi (0 : ℝ)) volume :=
    (((integrableOn_laguerrePsi_Ioi hd (k + 1)).const_mul _).sub
      ((integrableOn_laguerrePsi_Ioi hd (k - 1)).const_mul _)).const_mul _
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun x hx ↦ hasDerivAt_mul_laguerrePsi d k hx) hint' (tendsto_mul_laguerrePsi_atTop d k)
  change ∫ x in Set.Ioi (0 : ℝ), (1 / 2 : ℝ) *
      (laguerreRecCoeff d (k + 1) * laguerrePsi d (k + 1) x -
        laguerreRecCoeff d k * laguerrePsi d (k - 1) x) = 0 - 0 * laguerrePsi d k 0 at hftc
  simp only [zero_mul, sub_self] at hftc
  rw [integral_const_mul,
    integral_sub ((integrableOn_laguerrePsi_Ioi hd (k + 1)).const_mul _)
      ((integrableOn_laguerrePsi_Ioi hd (k - 1)).const_mul _),
    integral_const_mul, integral_const_mul] at hftc
  linarith

/-- Odd-index `laguerrePsi` functions have zero total integral on `(0, ∞)`. -/
theorem integral_laguerrePsi_odd_eq_zero {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d (2 * m + 1) x = 0 := by
  induction m with
  | zero =>
    have h := integral_laguerrePsi_step hd 0
    simp only [Nat.zero_add, laguerreRecCoeff_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (laguerreRecCoeff_pos le_rfl).ne'
  | succ m ih =>
    have h := integral_laguerrePsi_step hd (2 * m + 2)
    rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega, ih, mul_zero,
      show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega] at h
    exact (mul_eq_zero.mp h).resolve_left (laguerreRecCoeff_pos (by omega)).ne'

/-- Exact value of `∫_0^∞ laguerrePsi d 0 x` in terms of `Real.Gamma`. -/
theorem integral_laguerrePsi_zero {d : ℕ} (hd : 1 ≤ d) :
    ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d 0 x =
      (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * Real.Gamma (((d : ℝ) + 1) / 2) /
        Real.sqrt (d.factorial : ℝ) := by
  have heq : ∀ x ∈ Set.Ioi (0 : ℝ), laguerrePsi d 0 x =
      (1 / Real.sqrt (d.factorial : ℝ)) * (x ^ (((d : ℝ) - 1) / 2) * Real.exp (-x / 2)) := by
    intro x _
    simp only [laguerrePsi_def, laguerrePoly_zero, Nat.factorial_zero, Nat.cast_one, Nat.zero_add,
      mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_rpow_mul_exp_neg_div_two (p := ((d : ℝ) - 1) / 2) (by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith),
    show ((d : ℝ) - 1) / 2 + 1 = ((d : ℝ) + 1) / 2 by ring]; ring

/-- Positivity of `∫_0^∞ laguerrePsi d (2 * m) x` for `d ≥ 1`. -/
theorem integral_laguerrePsi_even_pos {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    0 < ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d (2 * m) x := by
  induction m with
  | zero =>
    rw [mul_zero, integral_laguerrePsi_zero hd]
    have h1 : 0 < (2 : ℝ) ^ (((d : ℝ) + 1) / 2) := Real.rpow_pos_of_pos two_pos _
    have h2 : 0 < Real.Gamma (((d : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : 0 < Real.sqrt (d.factorial : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d)
    positivity
  | succ m ih =>
    have h := integral_laguerrePsi_step hd (2 * m + 1)
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, show 2 * m + 1 - 1 = 2 * m by omega] at h
    have hmul : 0 < laguerreRecCoeff d (2 * (m + 1)) *
        ∫ x in Set.Ioi (0 : ℝ), laguerrePsi d (2 * (m + 1)) x := by
      rw [h]; exact mul_pos (laguerreRecCoeff_pos (by omega)) ih
    exact pos_of_mul_pos_right hmul (laguerreRecCoeff_pos (by omega)).le

private def wallisRatio (n : ℕ) : ℝ :=
  ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)

private lemma wallisRatio_pos (n : ℕ) : 0 < wallisRatio n := by
  dsimp only [wallisRatio]
  have h1 : (0 : ℝ) < ((2 * n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  positivity

private lemma wallisRatio_succ (n : ℕ) :
    wallisRatio (n + 1) = ((2 * n + 1 : ℕ) : ℝ) / ((2 * n + 2 : ℕ) : ℝ) * wallisRatio n := by
  dsimp only [wallisRatio]
  rw [show 2 * (n + 1) = (2 * n + 1).succ by omega, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, pow_succ, mul_pow]
  have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hne3 : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hne4 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3, hne4]; push_cast; ring

/-- Closed-form Wallis identity for `(∫_0^∞ laguerrePsi (2*α+1) (2*m-2) x)^2` (`m ≥ 1`). -/
theorem integral_laguerrePsi_even_sq_of_odd_d (α : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in Set.Ioi (0 : ℝ), laguerrePsi (2 * α + 1) (2 * m - 2) x) ^ 2 =
      (4 / ((2 * m + (2 * α + 1) - 2 : ℕ) : ℝ)) *
        ((((2 * (m - 1)).factorial : ℝ) /
            ((4 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) ^ 2)) /
          (((2 * (m - 1 + α)).factorial : ℝ) /
            ((4 : ℝ) ^ (m - 1 + α) * ((m - 1 + α).factorial : ℝ) ^ 2))) := by
  suffices h : ∀ r : ℕ,
      (∫ x in Set.Ioi (0 : ℝ), laguerrePsi (2 * α + 1) (2 * r) x) ^ 2 =
        (4 / ((2 * r + 2 * α + 1 : ℕ) : ℝ)) * (wallisRatio r / wallisRatio (r + α)) by
    rw [show 2 * m - 2 = 2 * (m - 1) by omega,
      show 2 * m + (2 * α + 1) - 2 = 2 * (m - 1) + 2 * α + 1 by omega]
    exact h (m - 1)
  intro r
  induction r with
  | zero =>
    rw [mul_zero, zero_add, zero_add, integral_laguerrePsi_zero (by omega),
      show (((2 * α + 1 : ℕ) : ℝ) + 1) / 2 = (α : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial, show wallisRatio 0 = 1 by simp [wallisRatio],
      wallisRatio, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((2 : ℝ) ^ ((α : ℝ) + 1)) 2, ← Real.rpow_mul two_pos.le,
      show ((α : ℝ) + 1) * (2 : ℕ) = ((2 * α + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, Nat.factorial_succ, Nat.cast_mul,
      show (2 : ℝ) ^ (2 * α + 2) = 4 * (4 : ℝ) ^ α by rw [pow_add, pow_mul]; norm_num; ring]
    have hne1 : ((2 * α + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((2 * α).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (4 : ℝ) ^ α ≠ 0 := by positivity
    have hne4 : (α.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hne1, hne2, hne3, hne4]
  | succ r ih =>
    have hstep := integral_laguerrePsi_step (d := 2 * α + 1) (by omega) (2 * r + 1)
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, show 2 * r + 1 - 1 = 2 * r by omega] at hstep
    have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hstep
    simp only [mul_pow, laguerreRecCoeff_def,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hsq
    have hpos : (0 : ℝ) < ((2 * (r + 1) : ℕ) : ℝ) * ((2 * (r + 1) + (2 * α + 1) : ℕ) : ℝ) := by
      positivity
    apply mul_left_cancel₀ hpos.ne'
    rw [hsq, ih, wallisRatio_succ r, show r + 1 + α = (r + α) + 1 by omega,
      wallisRatio_succ (r + α)]
    have hwr : wallisRatio r ≠ 0 := (wallisRatio_pos r).ne'
    have hwra : wallisRatio (r + α) ≠ 0 := (wallisRatio_pos (r + α)).ne'
    have hne1 : ((2 * (r + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((2 * (r + 1) + (2 * α + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hne3 : ((2 * r + 2 * α + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne4 : ((2 * r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne5 : ((2 * (r + α) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne6 : ((2 * (r + α) + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hwr, hwra, hne1, hne2, hne3, hne4, hne5, hne6]; push_cast; ring

private lemma tendsto_sqrt_mul_wallisRatio :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * wallisRatio n)
      atTop (nhds (1 / Real.sqrt Real.pi)) := by
  have heq : (fun n : ℕ ↦ Real.sqrt (n : ℝ) * wallisRatio n) =ᶠ[atTop]
      fun n ↦ Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow2 : ((2 * n : ℕ) : ℝ) ^ (2 * n) = (4 : ℝ) ^ n * (n : ℝ) ^ (2 * n) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, pow_mul]; norm_num
    have hsq4 : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    rw [Stirling.stirlingSeq, Stirling.stirlingSeq, wallisRatio, div_pow, div_pow, mul_pow,
      Real.sq_sqrt (by positivity), div_pow, hsq4, hpow2,
      show (Real.exp 1) ^ (2 * n) = ((Real.exp 1) ^ n) ^ 2 by rw [← pow_mul, mul_comm],
      show (n : ℝ) ^ (2 * n) = ((n : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm]]
    have hne1 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
    have hne2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hne3 : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hn0.ne'
    have hne4 : (Real.exp 1) ^ n ≠ 0 := pow_ne_zero n (Real.exp_ne_zero 1)
    have hne5 : (4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hne1, hn0.ne', hne2, hne3, hne4, hne5]
    exact Real.sq_sqrt hn0.le
  refine Tendsto.congr' heq.symm ?_
  have h1 : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n)) atTop (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hpi : (Real.sqrt Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne'
  convert h1.div (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2) hpi using 1
  rw [sq, div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- **Asymptotic Wallis limit**: for odd `d n = 2 * α n + 1` with `m n → ∞` and
`2 * m n / (2 * m n + d n) → γ ∈ (0, 1]`,
`a_{2m-1}^{1/2} * ∫_0^∞ laguerrePsi (d n) (2 * m n - 2) x dx → 2`. -/
theorem tendsto_recCoeff_rpow_mul_integral_laguerrePsi
    {m α : ℕ → ℕ} {γ : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1)
    (hm : Tendsto m atTop atTop)
    (hratio : Tendsto (fun n ↦ (2 * (m n : ℝ)) / ((2 * m n + (2 * α n + 1) : ℕ) : ℝ))
      atTop (nhds γ)) :
    Tendsto (fun n ↦ laguerreRecCoeff (2 * α n + 1) (2 * m n - 1) ^ (1 / 2 : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (2 * α n + 1) (2 * m n - 2) x)
      atTop (nhds 2) := by
  have hm_sub : Tendsto (fun n ↦ m n - 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hm (b + 1)
      exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  have hma_top : Tendsto (fun n ↦ m n - 1 + α n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hm_sub b
      exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  have hinv : Tendsto (fun n ↦ (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ by
        obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hm b
        exact ⟨N, fun n hn ↦ by have := hN n hn; omega⟩))
  have hsq_lim : Tendsto (fun n ↦ laguerreRecCoeff (2 * α n + 1) (2 * m n - 1) *
        (∫ x in Set.Ioi (0 : ℝ), laguerrePsi (2 * α n + 1) (2 * m n - 2) x) ^ 2)
      atTop (nhds 4) := by
    have hfac1 : Tendsto (fun n ↦
        Real.sqrt (((2 * m n - 1 : ℕ) : ℝ) * ((2 * m n - 1 + (2 * α n + 1) : ℕ) : ℝ)) /
          ((2 * m n + (2 * α n + 1) - 2 : ℕ) : ℝ)) atTop (nhds (Real.sqrt γ)) := by
      have h0 : Tendsto (fun n ↦ (2 * (m n : ℝ) / ((2 * m n + (2 * α n + 1) : ℕ) : ℝ) -
            (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹) *
            (1 - (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹)) atTop (nhds γ) := by
        have h := (hratio.sub hinv).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
        simpa only [sub_zero, mul_one] using h
      have hnum : Tendsto (fun n ↦ Real.sqrt ((2 * (m n : ℝ) / ((2 * m n + (2 * α n + 1) : ℕ) : ℝ) -
            (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹) *
            (1 - (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹))) atTop (nhds (Real.sqrt γ)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp h0
      have hden : Tendsto (fun n ↦ 1 - 2 * (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹)
          atTop (nhds 1) := by
        simpa only [mul_zero, sub_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 2)
      have hq : Tendsto (fun n ↦ Real.sqrt ((2 * (m n : ℝ) / ((2 * m n + (2 * α n + 1) : ℕ) : ℝ) -
            (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹) *
            (1 - (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹)) /
            (1 - 2 * (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹)) atTop (nhds (Real.sqrt γ)) := by
        convert hnum.div hden one_ne_zero using 1; rw [div_one]
      refine hq.congr' ?_
      filter_upwards [hm.eventually (eventually_ge_atTop 2)] with n hn
      set D : ℝ := ((2 * m n + (2 * α n + 1) : ℕ) : ℝ)
      have hD : 0 < D := by dsimp only [D]; positivity
      have h1 : ((2 * m n - 1 : ℕ) : ℝ) = 2 * (m n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have h2 : ((2 * m n - 1 + (2 * α n + 1) : ℕ) : ℝ) = D - 1 := by
        dsimp only [D]
        rw [show 2 * m n - 1 + (2 * α n + 1) = 2 * m n + (2 * α n + 1) - 1 by omega,
          Nat.cast_sub (by omega)]; push_cast; ring
      have h3 : ((2 * m n + (2 * α n + 1) - 2 : ℕ) : ℝ) = D - 2 := by
        dsimp only [D]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1, h2, h3]
      have hrat : (2 * (m n : ℝ) / D - D⁻¹) * (1 - D⁻¹) =
          ((2 * (m n : ℝ) - 1) * (D - 1)) / D ^ 2 := by field_simp [hD.ne']
      rw [hrat, Real.sqrt_div (by nlinarith [show (2 : ℝ) ≤ (m n : ℝ) by exact_mod_cast hn]),
        Real.sqrt_sq hD.le]
      have hD2 : D - 2 ≠ 0 := by
        have : (5 : ℝ) ≤ D := by
          dsimp only [D]; exact_mod_cast (show 5 ≤ 2 * m n + (2 * α n + 1) by omega)
        linarith
      field_simp [hD.ne', hD2]
    have hfac2 : Tendsto (fun n ↦
        Real.sqrt ((m n - 1 + α n : ℕ) : ℝ) / Real.sqrt ((m n - 1 : ℕ) : ℝ))
        atTop (nhds (1 / Real.sqrt γ)) := by
      have hnum : Tendsto (fun n ↦ 1 - 3 * (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹)
          atTop (nhds 1) := by
        simpa only [mul_zero, sub_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul 3)
      have hden : Tendsto (fun n ↦ 2 * (m n : ℝ) / ((2 * m n + (2 * α n + 1) : ℕ) : ℝ) -
          2 * (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹) atTop (nhds γ) := by
        simpa only [mul_zero, sub_zero] using hratio.sub (hinv.const_mul 2)
      have hq : Tendsto (fun n ↦ Real.sqrt ((1 - 3 * (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹) /
          (2 * (m n : ℝ) / ((2 * m n + (2 * α n + 1) : ℕ) : ℝ) -
            2 * (((2 * m n + (2 * α n + 1) : ℕ) : ℝ))⁻¹))) atTop (nhds (1 / Real.sqrt γ)) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hnum.div hden hγ0.ne')
        simpa only [Function.comp_def, Pi.div_apply, Real.sqrt_div zero_le_one, Real.sqrt_one]
          using h
      refine hq.congr' ?_
      filter_upwards [hm.eventually (eventually_ge_atTop 2)] with n hn
      set D : ℝ := ((2 * m n + (2 * α n + 1) : ℕ) : ℝ)
      have hD : 0 < D := by dsimp only [D]; positivity
      have h1 : ((m n - 1 + α n : ℕ) : ℝ) = (D - 3) / 2 := by
        have hnat : 2 * (m n - 1 + α n) + 3 = 2 * m n + (2 * α n + 1) := by omega
        have h' : (2 : ℝ) * ((m n - 1 + α n : ℕ) : ℝ) + 3 = D := by
          dsimp only [D]; exact_mod_cast hnat
        linarith
      have h2 : ((m n - 1 : ℕ) : ℝ) = (2 * (m n : ℝ) - 2) / 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← Real.sqrt_div (by positivity), h1, h2]
      congr 1
      have h2m : 2 * (m n : ℝ) - 2 ≠ 0 := by
        have : (2 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hD.ne', h2m]
    have hfac3 : Tendsto (fun n ↦
        (Real.sqrt ((m n - 1 : ℕ) : ℝ) * wallisRatio (m n - 1)) /
        (Real.sqrt ((m n - 1 + α n : ℕ) : ℝ) * wallisRatio (m n - 1 + α n)))
        atTop (nhds 1) := by
      have h1 : Tendsto (fun n ↦ Real.sqrt ((m n - 1 : ℕ) : ℝ) * wallisRatio (m n - 1))
          atTop (nhds (1 / Real.sqrt Real.pi)) := tendsto_sqrt_mul_wallisRatio.comp hm_sub
      have h2 : Tendsto (fun n ↦ Real.sqrt ((m n - 1 + α n : ℕ) : ℝ) *
            wallisRatio (m n - 1 + α n))
          atTop (nhds (1 / Real.sqrt Real.pi)) := tendsto_sqrt_mul_wallisRatio.comp hma_top
      have hne : (1 / Real.sqrt Real.pi) ≠ 0 := by positivity
      have hq := h1.div h2 hne
      rw [div_self hne] at hq
      exact hq
    have hprod : Tendsto (fun n ↦
        4 * (Real.sqrt (((2 * m n - 1 : ℕ) : ℝ) * ((2 * m n - 1 + (2 * α n + 1) : ℕ) : ℝ)) /
          ((2 * m n + (2 * α n + 1) - 2 : ℕ) : ℝ)) *
        (Real.sqrt ((m n - 1 + α n : ℕ) : ℝ) / Real.sqrt ((m n - 1 : ℕ) : ℝ)) *
        ((Real.sqrt ((m n - 1 : ℕ) : ℝ) * wallisRatio (m n - 1)) /
          (Real.sqrt ((m n - 1 + α n : ℕ) : ℝ) * wallisRatio (m n - 1 + α n))))
        atTop (nhds 4) := by
      convert (((hfac1.const_mul 4).mul hfac2).mul hfac3) using 1
      have hsq : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
      field_simp [hsq]
    refine hprod.congr' ?_
    filter_upwards [hm.eventually (eventually_ge_atTop 2)] with n hn
    rw [integral_laguerrePsi_even_sq_of_odd_d (α n) (by omega), laguerreRecCoeff_def]
    have h1 : Real.sqrt ((m n - 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m n - 1 by omega))).ne'
    have h2 : Real.sqrt ((m n - 1 + α n : ℕ) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < m n - 1 + α n by omega))).ne'
    have h3 : wallisRatio (m n - 1 + α n) ≠ 0 := (wallisRatio_pos _).ne'
    dsimp only [wallisRatio] at h3 ⊢
    field_simp [h1, h2, h3]
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
  rw [h4] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
  dsimp only [Function.comp_apply]
  have hpos_rec : 0 ≤ laguerreRecCoeff (2 * α n + 1) (2 * m n - 1) := by
    rw [laguerreRecCoeff_def]; exact Real.sqrt_nonneg _
  have hpos_int : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), laguerrePsi (2 * α n + 1) (2 * m n - 2) x := by
    rw [show 2 * m n - 2 = 2 * (m n - 1) by omega]
    exact (integral_laguerrePsi_even_pos (by omega) (m n - 1)).le
  rw [Real.sqrt_mul hpos_rec, Real.sqrt_sq hpos_int, Real.sqrt_eq_rpow]

/-! ### Circular Cauchy Contour Integral for `laguerrePoly` -/

private lemma integral_exp_I_mul_int (m : ℤ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp ((m : ℂ) * Complex.I * θ) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, ↓reduceIte, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  · simp only [hm, ↓reduceIte]
    have hne : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne (a := -Real.pi) (b := Real.pi), Complex.ofReal_neg]
    have hexp : Complex.exp ((m : ℂ) * Complex.I * Real.pi) =
        Complex.exp ((m : ℂ) * Complex.I * (-(Real.pi : ℂ))) := by
      rw [show (m : ℂ) * Complex.I * Real.pi =
          (m : ℂ) * Complex.I * (-(Real.pi : ℂ)) + (m : ℤ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp, sub_self, zero_div, mul_zero]

/-- **Circular Cauchy contour integral for `(-1)^k L_k^{(d)}(x)`**: for every `r > 0`, `x : ℝ`,
and `d, k : ℕ`, `(-1)^k L_k^{(d)}(x)` equals
`(1 / (2 π)) ∫_{-π}^π (1 - r e^{iθ})^{k+d} (r e^{iθ})^{-k} e^{x r e^{iθ}} dθ`. -/
theorem ofReal_neg_one_pow_mul_laguerrePoly_eq_circle_integral
    (d k : ℕ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (((-1 : ℝ) ^ k * laguerrePoly d k x : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi,
        (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + d) *
          ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) *
          Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ)) := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let F : ℕ → ℝ → ℂ := fun j θ ↦
    (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + d) *
      ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) *
      (((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ)) ^ j / (j.factorial : ℂ))
  have hsum_pt (θ : ℝ) :
      HasSum (fun j ↦ F j θ)
        ((1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + d) *
          ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) *
          Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))) := by
    simpa only [F, Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp
        ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))).mul_left _
  have hbound (j : ℕ) (θ : ℝ) :
      ‖F j θ‖ ≤ (1 + r) ^ (k + d) * r ^ (-(k : ℤ)) * ((|x| * r) ^ j / (j.factorial : ℝ)) := by
    dsimp only [F]
    have hnorm_e : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h1 : ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖ ≤ 1 + r := by
      calc ‖1 - (r : ℂ) * Complex.exp (Complex.I * θ)‖
          ≤ ‖(1 : ℂ)‖ + ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ := norm_sub_le _ _
        _ = 1 + r := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
            hnorm_e, mul_one]
    have h2 : ‖((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ))‖ = r ^ (-(k : ℤ)) := by
      rw [norm_zpow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hnorm_e, mul_one]
    have h3 : ‖((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ)) ^ j / (j.factorial : ℂ)‖ =
        (|x| * r) ^ j / (j.factorial : ℝ) := by
      rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hr.le, hnorm_e, mul_one, Complex.norm_natCast]
    rw [norm_mul, norm_mul, norm_pow, h2, h3]; gcongr
  have hcont_F (j : ℕ) : Continuous (F j) := by
    have hne : ∀ θ : ℝ, (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 :=
      fun θ ↦ mul_ne_zero hrc (Complex.exp_ne_zero _)
    have hzpow : Continuous fun θ : ℝ ↦ ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) := by
      simp only [zpow_neg, zpow_natCast]
      exact ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).pow k).inv₀ fun θ ↦
          pow_ne_zero k (hne θ)
    exact ((((continuous_const.sub (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))).pow (k + d)).mul hzpow).mul
      (((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).pow j).div_const _))
  have htsum_int :
      ∫ θ in (-Real.pi)..Real.pi,
          (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + d) *
            ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) *
            Complex.exp ((x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ)) =
        ∑' j : ℕ, ∫ θ in (-Real.pi)..Real.pi, F j θ := by
    have hhs := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := -Real.pi) (b := Real.pi) (F := F)
      (bound := fun j _ ↦ (1 + r) ^ (k + d) * r ^ (-(k : ℤ)) *
        ((|x| * r) ^ j / (j.factorial : ℝ)))
      (fun j ↦ (hcont_F j).aestronglyMeasurable)
      (fun j ↦ .of_forall fun θ _ ↦ hbound j θ)
      (.of_forall fun _ _ ↦ (Real.summable_pow_div_factorial (|x| * r)).mul_left _)
      intervalIntegrable_const
      (.of_forall fun θ _ ↦ hsum_pt θ)
    exact hhs.tsum_eq.symm
  rw [htsum_int, ← tsum_mul_left]
  have hterm (j : ℕ) :
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi, F j θ =
        if j ≤ k then
          ((-1 : ℂ) ^ (k - j) * (Nat.choose (k + d) (k - j) : ℂ) * (x : ℂ) ^ j / (j.factorial : ℂ))
        else 0 := by
    have hF_bin (θ : ℝ) : F j θ =
        ∑ m ∈ Finset.range (k + d + 1),
          ((-1 : ℂ) ^ m * (Nat.choose (k + d) m : ℂ) * (x : ℂ) ^ j / (j.factorial : ℂ) *
            (r : ℂ) ^ (((m : ℤ) + (j : ℤ) - (k : ℤ)))) *
            Complex.exp ((((m : ℤ) + (j : ℤ) - (k : ℤ)) : ℤ) * Complex.I * θ) := by
      dsimp only [F]
      rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_pow, mul_pow, mul_pow,
        zpow_neg, zpow_natCast, mul_pow, mul_inv,
        show (Complex.exp (Complex.I * θ)) ^ m = Complex.exp ((m : ℂ) * Complex.I * θ) by
          rw [← exp_natCast_mul]; congr 1; ring,
        show (Complex.exp (Complex.I * θ)) ^ j = Complex.exp ((j : ℂ) * Complex.I * θ) by
          rw [← exp_natCast_mul]; congr 1; ring,
        show ((Complex.exp (Complex.I * θ)) ^ k)⁻¹ = Complex.exp ((-(k : ℂ)) * Complex.I * θ) by
          rw [← exp_natCast_mul, ← Complex.exp_neg]; congr 1; ring,
        show (r : ℂ) ^ ((m : ℤ) + (j : ℤ) - (k : ℤ)) =
          (r : ℂ) ^ m * (r : ℂ) ^ j * ((r : ℂ) ^ k)⁻¹ by
          rw [zpow_sub₀ hrc, zpow_add₀ hrc, zpow_natCast, zpow_natCast, zpow_natCast,
            div_eq_mul_inv]]
      have hexp_comb :
          Complex.exp ((m : ℂ) * Complex.I * θ) * Complex.exp ((-(k : ℂ)) * Complex.I * θ) *
            Complex.exp ((j : ℂ) * Complex.I * θ) =
          Complex.exp (((((m : ℤ) + (j : ℤ) - (k : ℤ)) : ℤ) : ℂ) * Complex.I * θ) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination
        ((-1 : ℂ) ^ m * (Nat.choose (k + d) m : ℂ) * (x : ℂ) ^ j / (j.factorial : ℂ) *
          ((r : ℂ) ^ m * (r : ℂ) ^ j * ((r : ℂ) ^ k)⁻¹)) * hexp_comb
    simp_rw [hF_bin]
    rw [intervalIntegral.integral_finsetSum
      (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    have heach (m : ℕ) :
        (1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi,
          ((-1 : ℂ) ^ m * (Nat.choose (k + d) m : ℂ) * (x : ℂ) ^ j / (j.factorial : ℂ) *
            (r : ℂ) ^ ((m : ℤ) + (j : ℤ) - (k : ℤ))) *
            Complex.exp (((((m : ℤ) + (j : ℤ) - (k : ℤ)) : ℤ) : ℂ) * Complex.I * θ) =
        if (m : ℤ) + (j : ℤ) - (k : ℤ) = 0 then
          (-1 : ℂ) ^ m * (Nat.choose (k + d) m : ℂ) * (x : ℂ) ^ j / (j.factorial : ℂ)
        else 0 := by
      rw [intervalIntegral.integral_const_mul, mul_left_comm,
        integral_exp_I_mul_int ((m : ℤ) + (j : ℤ) - (k : ℤ))]
      split_ifs with h0
      · rw [h0, zpow_zero, mul_one, mul_one]
      · rw [mul_zero]
    simp_rw [heach]
    by_cases hj : j ≤ k
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single (k - j)]
      · simp [show ((k - j : ℕ) : ℤ) + (j : ℤ) - (k : ℤ) = 0 by omega]
      · intro m _ hm; simp [show (m : ℤ) + (j : ℤ) - (k : ℤ) ≠ 0 by omega]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun m _ ↦ by simp [show (m : ℤ) + (j : ℤ) - (k : ℤ) ≠ 0 by omega]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj ↦ by
    have hnot : ¬ (j ≤ k) := by rw [Finset.mem_range, Nat.lt_succ_iff] at hj; exact hj
    simp [hnot]]
  rw [laguerrePoly_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [hj', ↓reduceIte]; push_cast
  have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ j = (-1 : ℂ) ^ (k - j) := by
    rw [← pow_add, show k + j = (k - j) + 2 * j by omega, pow_add, pow_mul]; norm_num
  linear_combination
    ((Nat.choose (k + d) (k - j) : ℂ) * (x : ℂ) ^ j / (j.factorial : ℂ)) * hpow

/-- Circular Cauchy contour integral directly for `L_k^{(d)}(x)` (for any `r > 0`). -/
theorem ofReal_laguerrePoly_eq_circle_integral (d k : ℕ) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ((laguerrePoly d k x : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) * ∫ θ in (-Real.pi)..Real.pi,
        (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + d) *
          ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) *
          Complex.exp (-(x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ)) := by
  have h := ofReal_neg_one_pow_mul_laguerrePoly_eq_circle_integral d k x hr
  have h1 : ((laguerrePoly d k x : ℝ) : ℂ) =
      (-1 : ℂ) ^ k * (((-1 : ℝ) ^ k * laguerrePoly d k x : ℝ) : ℂ) := by
    push_cast; rw [← mul_assoc, ← mul_pow]; norm_num
  rw [h1, h, mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 1
  let g : ℝ → ℂ := fun θ ↦
    (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + d) *
      ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) *
      Complex.exp (-(x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ))
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp only [g]
    have he : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [he]
  have hshift : ∫ θ in (-Real.pi)..Real.pi, g (θ + Real.pi) = ∫ θ in (-Real.pi)..Real.pi, g θ := by
    rw [intervalIntegral.integral_comp_add_right g Real.pi (a := -Real.pi) (b := Real.pi),
      neg_add_cancel, show Real.pi + Real.pi = 0 + 2 * Real.pi by ring]
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      hper.intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
  rw [show ∫ θ in (-Real.pi)..Real.pi,
      (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) ^ (k + d) *
        ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ (-(k : ℤ)) *
        Complex.exp (-(x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ)) =
      ∫ θ in (-Real.pi)..Real.pi, g (θ + Real.pi) from hshift.symm]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [g]
  have he : Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I, mul_neg_one]
  rw [he, mul_neg, sub_eq_add_neg,
    show -(x : ℂ) * (r : ℂ) * -Complex.exp (Complex.I * θ) =
      (x : ℂ) * (r : ℂ) * Complex.exp (Complex.I * θ) by ring,
    zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
    show (-((r : ℂ) * Complex.exp (Complex.I * θ))) ^ k =
      (-1 : ℂ) ^ k * ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ k by
        rw [neg_eq_neg_one_mul, mul_pow],
    mul_inv,
    show ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k by
      exact inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)]
  ring

end ProbabilityTheory
