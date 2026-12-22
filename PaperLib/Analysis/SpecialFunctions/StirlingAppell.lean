module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial

/-!
# Shifted Appell Stirling Expansion and Uniform Asymptotic Exponentiation

This module establishes uniform real Taylor remainder bounds on `|u| ≤ 1 / 2` for `log (1 + u)` and
`((1 + u) ^ m)⁻¹`, derives the shifted and scaled Appell forms of Stirling's asymptotic expansion
for `Real.log (Real.Gamma (x + t))` and `Real.log (Real.Gamma (lam * x + t))` uniformly on compact
shift sets, and proves a uniform asymptotic exponentiation theorem for inverse-power series via the
exponential Bell recurrence `Real.expSeriesCoeff`.

Starting from `Real.abs_log_Gamma_sub_stirling_sum_le` at `w = x + t`, re-expanding
`log (1 + t / x)` and `(1 + t / x) ^ (-(2j + 1))` in powers of `x⁻¹` transforms the Bernoulli
numbers `B_{2j}` into the Bernoulli polynomials `bernoulliFun (n + 1) t` via
`bernoulliFun_eq_sum_bernoulli`.

## Main declarations

* `Real.logTaylorPoly`, `Real.abs_log_one_add_sub_logTaylorPoly_le`:
  truncated Mercator polynomial for `log (1 + u)` and its uniform remainder bound on `|u| ≤ 1 / 2`.
* `Real.invPowTaylorPoly`, `Real.exists_abs_one_add_inv_pow_sub_invPowTaylorPoly_le`:
  truncated negative-binomial polynomial for `((1 + u) ^ m)⁻¹` and its uniform bound.
* `Real.stirlingAppellApprox`, `Real.stirlingScaledAppellApprox`,
  `Real.stirlingScaledAppellApprox_eq_stirlingAppellApprox`:
  shifted and scaled-shift Appell Stirling approximations for `log (Gamma (x + t))` and
  `log (Gamma (lam * x + t))`.
* `Real.exists_abs_log_Gamma_add_sub_stirlingAppellApprox_le`,
  `Real.exists_abs_log_Gamma_mul_add_sub_stirlingScaledAppellApprox_le`:
  uniform shifted and scaled-shift Appell Stirling truncation bounds on compact shift sets.
* `Real.expSeriesCoeff`, `Real.expSeriesCoeff_congr`,
  `Real.exists_abs_exp_sub_sum_expSeriesCoeff_le`:
  recursive exponential series composition coefficients and uniform asymptotic exponentiation.
-/

public section

open Finset Polynomial
open scoped Nat

namespace Real

/-! ### Auxiliary finite-sum and binomial identities -/

private theorem sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (M : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 M, f k = ∑ i ∈ Finset.range M, f (i + 1) :=
  Finset.sum_bij (fun k _ ↦ k - 1)
    (fun _ hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
    (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩,
      by omega⟩)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)

private theorem hockey_stick_choose (m n : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (n + 1), (m + j - 1).choose j = (m + n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show m + (n + 1) - 1 = m + n by omega,
      show m + (n + 1) = (m + n) + 1 by omega, Nat.choose_succ_succ]

private theorem abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  linarith [abs_add_le (a + b) c, abs_add_le a b]

/-! ### Uniform Taylor remainder bounds on `|u| ≤ 1 / 2` -/

/-- The `M`-th truncated Mercator Taylor polynomial of `log (1 + u)` at `0`:
`∑ k ∈ Finset.Icc 1 M, (-1) ^ (k + 1) * u ^ k / k`. -/
noncomputable def logTaylorPoly (M : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * u ^ k / (k : ℝ)

/-- Definitional unfolding of `Real.logTaylorPoly`. -/
theorem logTaylorPoly_def (M : ℕ) (u : ℝ) :
    logTaylorPoly M u = ∑ k ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (k + 1) * u ^ k / (k : ℝ) := by rfl

@[simp, grind =]
theorem logTaylorPoly_zero (u : ℝ) : logTaylorPoly 0 u = 0 := by simp [logTaylorPoly_def]

/-- Successor recurrence for the truncated Mercator polynomial `Real.logTaylorPoly`. -/
theorem logTaylorPoly_succ (M : ℕ) (u : ℝ) :
    logTaylorPoly (M + 1) u =
      logTaylorPoly M u + (-1 : ℝ) ^ (M + 2) * u ^ (M + 1) / (M + 1 : ℝ) := by
  rw [logTaylorPoly_def, logTaylorPoly_def, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range,
    Finset.sum_range_succ]; push_cast; rfl

/-- Uniform Taylor remainder bound for `log (1 + u)` on `|u| ≤ 1 / 2`:
`|log (1 + u) - logTaylorPoly M u| ≤ 2 * |u| ^ (M + 1) / (M + 1)`. -/
theorem abs_log_one_add_sub_logTaylorPoly_le (M : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |log (1 + u) - logTaylorPoly M u| ≤ 2 * |u| ^ (M + 1) / ((M : ℝ) + 1) := by
  have hsum := hasSum_pow_div_log_of_abs_lt_one (x := -u) (by rw [abs_neg]; linarith)
  rw [sub_neg_eq_add] at hsum
  have hsplit := hsum.summable.sum_add_tsum_nat_add M; rw [hsum.tsum_eq] at hsplit
  have hpoly : ∑ i ∈ Finset.range M, (-u) ^ (i + 1) / ((i : ℝ) + 1) = -logTaylorPoly M u := by
    rw [logTaylorPoly_def, sum_Icc_one_eq_sum_range, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [neg_eq_neg_one_mul u, mul_pow, pow_succ (-1 : ℝ) (i + 1)]; push_cast; ring
  have hdiff : log (1 + u) - logTaylorPoly M u =
      -(∑' j : ℕ, (-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ)) := by
    have hEq : -log (1 + u) =
        -logTaylorPoly M u + ∑' j : ℕ, (-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ) := by
      simpa only [hpoly, Nat.cast_add] using hsplit.symm
    linarith
  have hgeom : Summable (fun j : ℕ ↦ |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm_le (j : ℕ) :
      ‖(-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ)‖ ≤
        |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
    have hden_ge : ((M : ℝ) + 1) ≤ ((j + M : ℕ) + 1 : ℝ) := by push_cast; linarith
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < ((j + M : ℕ) + 1 : ℝ)),
      show j + M + 1 = (M + 1) + j by omega, pow_add]
    calc |u| ^ (M + 1) * |u| ^ j / ((j + M : ℕ) + 1 : ℝ)
        ≤ |u| ^ (M + 1) * |u| ^ j / ((M : ℝ) + 1) := by gcongr
      _ = |u| ^ (M + 1) / ((M : ℝ) + 1) * |u| ^ j := by ring
      _ ≤ |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by gcongr
  have hnorm_sum := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  rw [hdiff, abs_neg]
  calc |∑' j : ℕ, (-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ)|
      ≤ ∑' j : ℕ, ‖(-u) ^ (j + M + 1) / ((j + M : ℕ) + 1 : ℝ)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 / 2 : ℝ) ^ j :=
        hnorm_sum.tsum_le_tsum hterm_le hgeom
    _ = |u| ^ (M + 1) / ((M : ℝ) + 1) * (1 - 1 / 2 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 2 * |u| ^ (M + 1) / ((M : ℝ) + 1) := by norm_num; ring

/-- The `M`-th truncated negative-binomial Taylor polynomial of `((1 + u) ^ m)⁻¹` at `0`:
`∑ k ∈ Finset.range (M + 1), (-1) ^ k * Nat.choose (m + k - 1) k * u ^ k`. -/
noncomputable def invPowTaylorPoly (m M : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * ((m + k - 1).choose k : ℝ) * u ^ k

/-- Definitional unfolding of `Real.invPowTaylorPoly`. -/
theorem invPowTaylorPoly_def (m M : ℕ) (u : ℝ) :
    invPowTaylorPoly m M u =
      ∑ k ∈ Finset.range (M + 1), (-1 : ℝ) ^ k * ((m + k - 1).choose k : ℝ) * u ^ k := by rfl

@[simp, grind =]
theorem invPowTaylorPoly_zero_left (M : ℕ) (u : ℝ) : invPowTaylorPoly 0 M u = 1 := by
  rw [invPowTaylorPoly_def, Finset.sum_range_succ',
    Finset.sum_eq_zero (fun k _ ↦ by simp), zero_add]; simp

@[simp, grind =]
theorem invPowTaylorPoly_zero_right (m : ℕ) (u : ℝ) : invPowTaylorPoly m 0 u = 1 := by
  simp [invPowTaylorPoly_def]

/-- Successor recurrence in the truncation degree `M` for `Real.invPowTaylorPoly`. -/
theorem invPowTaylorPoly_succ_right (m M : ℕ) (u : ℝ) :
    invPowTaylorPoly m (M + 1) u =
      invPowTaylorPoly m M u +
        (-1 : ℝ) ^ (M + 1) * ((m + M).choose (M + 1) : ℝ) * u ^ (M + 1) := by
  rw [invPowTaylorPoly_def, invPowTaylorPoly_def, Finset.sum_range_succ,
    show m + (M + 1) - 1 = m + M by omega]

private theorem invPowTaylorPoly_one_eq (M : ℕ) (u : ℝ) :
    invPowTaylorPoly 1 M u = ∑ k ∈ Finset.range (M + 1), (-u) ^ k := by
  rw [invPowTaylorPoly_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show 1 + k - 1 = k by omega, Nat.choose_self, Nat.cast_one, mul_one,
      neg_eq_neg_one_mul u, mul_pow]

private theorem abs_inv_one_add_sub_invPowTaylorPoly_one_le (M : ℕ) {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u)⁻¹ - invPowTaylorPoly 1 M u| ≤ 2 * |u| ^ (M + 1) := by
  have hpos : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  have hgeom : (1 + u) * invPowTaylorPoly 1 M u = 1 - (-u) ^ (M + 1) := by
    rw [invPowTaylorPoly_one_eq]
    have h := geom_sum_mul_neg (-u) (M + 1)
    simpa only [sub_neg_eq_add] using
      (show (1 - (-u)) * ∑ k ∈ Finset.range (M + 1), (-u) ^ k = 1 - (-u) ^ (M + 1) by linarith)
  have hdiff : (1 + u)⁻¹ - invPowTaylorPoly 1 M u = (-u) ^ (M + 1) / (1 + u) := by
    field_simp [h1u_pos.ne']; linarith [hgeom]
  rw [hdiff, abs_div, abs_pow, abs_neg, abs_of_pos h1u_pos]
  exact (div_le_div_of_nonneg_left (by positivity) (by norm_num) hpos).trans_eq (by ring)

private theorem abs_invPowTaylorPoly_mul_one_sub_succ_le (m M : ℕ) (hm : 1 ≤ m) {u : ℝ}
    (hu : |u| ≤ 1 / 2) :
    |invPowTaylorPoly m M u * invPowTaylorPoly 1 M u - invPowTaylorPoly (m + 1) M u| ≤
      (∑ j ∈ Finset.range (M + 1), ((m + j - 1).choose j : ℝ)) * ((M : ℝ) + 1) *
        |u| ^ (M + 1) := by
  let S := Finset.range (M + 1) ×ˢ Finset.range (M + 1)
  let f : ℕ × ℕ → ℝ := fun p ↦
    (-1 : ℝ) ^ (p.1 + p.2) * ((m + p.1 - 1).choose p.1 : ℝ) * u ^ (p.1 + p.2)
  have hprod : invPowTaylorPoly m M u * invPowTaylorPoly 1 M u = ∑ p ∈ S, f p := by
    rw [invPowTaylorPoly_def, invPowTaylorPoly_one_eq, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by
      simp only [f, neg_eq_neg_one_mul u, mul_pow, pow_add]; ring
  have hlow : ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 ≤ M), f p = invPowTaylorPoly (m + 1) M u := by
    rw [invPowTaylorPoly_def]
    have hbij : ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 ≤ M), f p =
        ∑ n ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ n * ((m + j - 1).choose j : ℝ) * u ^ n := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
        (fun p hp ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_sigma, Finset.mem_range]; omega)
        (fun _ _ _ _ h ↦ by simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; ext <;> omega)
        (fun q hq ↦ by
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨(q.2, q.1 - q.2), ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
          · ext
            · simp; omega
            · simp)
        (fun _ _ ↦ rfl)
    rw [hbij]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [show ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ n * ((m + j - 1).choose j : ℝ) * u ^ n =
          (-1 : ℝ) ^ n * (∑ j ∈ Finset.range (n + 1), ((m + j - 1).choose j : ℝ)) * u ^ n by
          rw [Finset.mul_sum, Finset.sum_mul],
        show (m + 1) + n - 1 = m + n by omega, ← Nat.cast_sum, hockey_stick_choose m n hm]
  rw [hprod, ← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 + p.2 ≤ M) f, hlow,
    add_sub_cancel_left]
  calc |∑ p ∈ S.filter (fun p ↦ ¬ p.1 + p.2 ≤ M), f p|
      ≤ ∑ p ∈ S.filter (fun p ↦ ¬ p.1 + p.2 ≤ M), |f p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S.filter (fun p ↦ ¬ p.1 + p.2 ≤ M),
          ((m + p.1 - 1).choose p.1 : ℝ) * |u| ^ (M + 1) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        simp only [Finset.mem_filter] at hp
        rw [show |f p| = ((m + p.1 - 1).choose p.1 : ℝ) * |u| ^ (p.1 + p.2) by
          simp only [f, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (abs_nonneg u) (by linarith) (by omega)) (Nat.cast_nonneg _)
    _ ≤ ∑ p ∈ S, ((m + p.1 - 1).choose p.1 : ℝ) * |u| ^ (M + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = (∑ j ∈ Finset.range (M + 1), ((m + j - 1).choose j : ℝ)) * ((M : ℝ) + 1) *
          |u| ^ (M + 1) := by
        dsimp only [S]; rw [Finset.sum_product]
        simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.sum_mul]; push_cast; ring

/-- Uniform Taylor remainder bound for `((1 + u) ^ m)⁻¹` on `|u| ≤ 1 / 2`: for every `m M : ℕ`,
there exists `C ≥ 0` such that `|((1 + u) ^ m)⁻¹ - invPowTaylorPoly m M u| ≤ C * |u| ^ (M + 1)`
for all `u` with `|u| ≤ 1 / 2`. -/
theorem exists_abs_one_add_inv_pow_sub_invPowTaylorPoly_le (m M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : ℝ, |u| ≤ 1 / 2 → |((1 + u) ^ m)⁻¹ - invPowTaylorPoly m M u| ≤ C * |u| ^ (M + 1) := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun u _ ↦ by simp⟩
  | succ m ih =>
    rcases m with _ | m
    · exact ⟨2, by norm_num, fun u hu ↦ by
        simpa [pow_one] using abs_inv_one_add_sub_invPowTaylorPoly_one_le M hu⟩
    · rcases ih with ⟨C₀, hC₀, hih⟩
      let S_ch : ℝ := ∑ j ∈ Finset.range (M + 1), ((m + 1 + j - 1).choose j : ℝ)
      have hS_nn : 0 ≤ S_ch := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      let C : ℝ := (2 : ℝ) ^ (m + 1) * 2 + C₀ * ((M : ℝ) + 1) + S_ch * ((M : ℝ) + 1)
      refine ⟨C, by positivity, fun u hu ↦ ?_⟩
      have h1u : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
      have hinv_m : |((1 + u) ^ (m + 1))⁻¹| ≤ (2 : ℝ) ^ (m + 1) := by
        rw [abs_inv, abs_pow, abs_of_pos (by linarith)]
        exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h1u _)).trans_eq
          (by rw [← inv_pow]; norm_num)
      have hpoly1 : |invPowTaylorPoly 1 M u| ≤ (M : ℝ) + 1 := by
        rw [invPowTaylorPoly_one_eq]
        calc |∑ k ∈ Finset.range (M + 1), (-u) ^ k|
            ≤ ∑ k ∈ Finset.range (M + 1), |(-u) ^ k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range (M + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
                rw [abs_pow, abs_neg]; exact pow_le_one₀ (abs_nonneg u) (by linarith)
          _ = (M : ℝ) + 1 := by simp
      set am := ((1 + u) ^ (m + 1))⁻¹
      set q₁ := invPowTaylorPoly 1 M u
      set qm := invPowTaylorPoly (m + 1) M u
      have hm1 := mul_le_mul hinv_m (abs_inv_one_add_sub_invPowTaylorPoly_one_le M hu)
        (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul (hih u hu) hpoly1 (abs_nonneg _) (by positivity)
      have h3 := abs_invPowTaylorPoly_mul_one_sub_succ_le (m + 1) M (by omega) hu
      rw [show ((1 + u) ^ (m + 1 + 1))⁻¹ - invPowTaylorPoly (m + 1 + 1) M u =
        am * ((1 + u)⁻¹ - q₁) + (am - qm) * q₁ + (qm * q₁ - invPowTaylorPoly (m + 1 + 1) M u) by
        dsimp only [am]; rw [pow_succ, mul_inv]; ring]
      have htri := abs_add_three_le (am * ((1 + u)⁻¹ - q₁)) ((am - qm) * q₁)
        (qm * q₁ - invPowTaylorPoly (m + 1 + 1) M u)
      rw [abs_mul, abs_mul] at htri
      linarith [show (2 : ℝ) ^ (m + 1) * (2 * |u| ^ (M + 1)) +
          (C₀ * |u| ^ (M + 1)) * ((M : ℝ) + 1) +
          S_ch * ((M : ℝ) + 1) * |u| ^ (M + 1) = C * |u| ^ (M + 1) by dsimp only [C]; ring]

/-! ### Shifted and scaled Appell Stirling approximations -/

/-- The `M`-th shifted Appell Stirling approximation to `Real.log (Real.Gamma (x + t))`:
`(x + t - 1 / 2) * log x - x + log (2 * π) / 2 +
  ∑ n ∈ Finset.Icc 1 M, (-1) ^ (n + 1) * B_{n+1}(t) / (n * (n + 1) * x ^ n)`. -/
noncomputable def stirlingAppellApprox (M : ℕ) (x t : ℝ) : ℝ :=
  (x + t - 1 / 2) * log x - x + log (2 * Real.pi) / 2 +
    ∑ n ∈ Finset.Icc 1 M,
      (-1 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) t / ((n : ℝ) * (n + 1) * x ^ n)

/-- Definitional unfolding of `Real.stirlingAppellApprox`. -/
theorem stirlingAppellApprox_def (M : ℕ) (x t : ℝ) :
    stirlingAppellApprox M x t =
      (x + t - 1 / 2) * log x - x + log (2 * Real.pi) / 2 +
        ∑ n ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) t / ((n : ℝ) * (n + 1) * x ^ n) := by rfl

@[simp, grind =]
theorem stirlingAppellApprox_zero (x t : ℝ) :
    stirlingAppellApprox 0 x t = (x + t - 1 / 2) * log x - x + log (2 * Real.pi) / 2 := by
  simp [stirlingAppellApprox_def]

/-- Successor recurrence for `Real.stirlingAppellApprox`. -/
theorem stirlingAppellApprox_succ (M : ℕ) (x t : ℝ) :
    stirlingAppellApprox (M + 1) x t =
      stirlingAppellApprox M x t +
        (-1 : ℝ) ^ (M + 2) * bernoulliFun (M + 2) t /
          (((M : ℝ) + 1) * ((M : ℝ) + 2) * x ^ (M + 1)) := by
  rw [stirlingAppellApprox_def, stirlingAppellApprox_def, sum_Icc_one_eq_sum_range,
    sum_Icc_one_eq_sum_range, Finset.sum_range_succ]; push_cast; ring

/-- The `M`-th scaled-shift Appell Stirling approximation to `Real.log (Real.Gamma (lam * x + t))`,
written explicitly with `log x` and `log lam` separated. -/
noncomputable def stirlingScaledAppellApprox (M : ℕ) (lam t x : ℝ) : ℝ :=
  lam * x * log x + lam * (log lam - 1) * x + (t - 1 / 2) * log x +
    (t - 1 / 2) * log lam + log (2 * Real.pi) / 2 +
    ∑ n ∈ Finset.Icc 1 M,
      (-1 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) t / ((n : ℝ) * (n + 1) * lam ^ n * x ^ n)

/-- Definitional unfolding of `Real.stirlingScaledAppellApprox`. -/
theorem stirlingScaledAppellApprox_def (M : ℕ) (lam t x : ℝ) :
    stirlingScaledAppellApprox M lam t x =
      lam * x * log x + lam * (log lam - 1) * x + (t - 1 / 2) * log x +
        (t - 1 / 2) * log lam + log (2 * Real.pi) / 2 +
        ∑ n ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) t /
            ((n : ℝ) * (n + 1) * lam ^ n * x ^ n) := by rfl

@[simp, grind =]
theorem stirlingScaledAppellApprox_zero (lam t x : ℝ) :
    stirlingScaledAppellApprox 0 lam t x =
      lam * x * log x + lam * (log lam - 1) * x + (t - 1 / 2) * log x +
        (t - 1 / 2) * log lam + log (2 * Real.pi) / 2 := by
  simp [stirlingScaledAppellApprox_def]

/-- Successor recurrence for `Real.stirlingScaledAppellApprox`. -/
theorem stirlingScaledAppellApprox_succ (M : ℕ) (lam t x : ℝ) :
    stirlingScaledAppellApprox (M + 1) lam t x =
      stirlingScaledAppellApprox M lam t x +
        (-1 : ℝ) ^ (M + 2) * bernoulliFun (M + 2) t /
          (((M : ℝ) + 1) * ((M : ℝ) + 2) * lam ^ (M + 1) * x ^ (M + 1)) := by
  rw [stirlingScaledAppellApprox_def, stirlingScaledAppellApprox_def, sum_Icc_one_eq_sum_range,
    sum_Icc_one_eq_sum_range, Finset.sum_range_succ]; push_cast; ring

/-- For `0 < lam` and `0 < x`, the scaled-shift Appell Stirling approximation coincides with
`Real.stirlingAppellApprox M (lam * x) t`. -/
theorem stirlingScaledAppellApprox_eq_stirlingAppellApprox {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : 0 < x) (M : ℕ) (t : ℝ) :
    stirlingScaledAppellApprox M lam t x = stirlingAppellApprox M (lam * x) t := by
  rw [stirlingScaledAppellApprox_def, stirlingAppellApprox_def, log_mul hlam.ne' hx.ne']
  simp_rw [mul_pow, mul_assoc]; ring

private theorem choose_absorption_stirling (n j : ℕ) (hj : 2 * j + 1 ≤ n) :
    n * (n + 1) * (n - 1).choose (n - (2 * j + 1)) =
      (2 * (j + 1)) * (2 * j + 1) * (n + 1).choose (2 * (j + 1)) := by
  rw [show n - (2 * j + 1) = (n - 1) - 2 * j by omega, Nat.choose_symm (by omega),
    show 2 * (j + 1) = 2 * j + 2 by omega]
  have h1 : (n + 1).choose (2 * j + 2) * (2 * j + 2) = (n + 1) * n.choose (2 * j + 1) := by
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n (2 * j + 1)).symm
  have h2 : n.choose (2 * j + 1) * (2 * j + 1) = n * (n - 1).choose (2 * j) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m (2 * j)).symm
  calc n * (n + 1) * (n - 1).choose (2 * j)
      = (n + 1) * (n * (n - 1).choose (2 * j)) := by ring
    _ = ((n + 1) * n.choose (2 * j + 1)) * (2 * j + 1) := by rw [← h2]; ring
    _ = (2 * j + 2) * (2 * j + 1) * (n + 1).choose (2 * j + 2) := by rw [← h1]; ring

private theorem bernoulliFun_succ_eq_even_sum (n : ℕ) (t : ℝ) :
    bernoulliFun (n + 1) t =
      t ^ (n + 1) - ((n : ℝ) + 1) / 2 * t ^ n +
        ∑ j ∈ Finset.range ((n + 1) / 2),
          ((n + 1).choose (2 * (j + 1)) : ℝ) * (_root_.bernoulli (2 * (j + 1)) : ℝ) *
            t ^ (n + 1 - 2 * (j + 1)) := by
  rw [bernoulliFun_eq_sum_bernoulli, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, _root_.bernoulli_zero, Rat.cast_one, one_mul,
    Nat.sub_zero, zero_add, Nat.choose_one_right, _root_.bernoulli_one, Rat.cast_neg,
    Nat.add_sub_cancel]
  have heven : ∑ m ∈ Finset.range n,
      ((n + 1).choose (m + 2) : ℝ) * (_root_.bernoulli (m + 2) : ℝ) * t ^ (n + 1 - (m + 2)) =
      ∑ j ∈ Finset.range ((n + 1) / 2),
        ((n + 1).choose (2 * (j + 1)) : ℝ) * (_root_.bernoulli (2 * (j + 1)) : ℝ) *
          t ^ (n + 1 - 2 * (j + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun m ↦ Even m), add_comm,
      Finset.sum_eq_zero fun m hm ↦ by
        rcases Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hm).2 with ⟨k, rfl⟩
        rw [bernoulli_eq_zero_of_odd ⟨k + 1, by omega⟩ (by omega)]; simp,
      zero_add]
    refine Finset.sum_bij (fun m _ ↦ m / 2)
      (fun _ hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_filter, Finset.mem_range] at hm; omega))
      (fun _ hm₁ _ hm₂ h ↦ by
        rcases (Finset.mem_filter.mp hm₁).2 with ⟨k₁, rfl⟩
        rcases (Finset.mem_filter.mp hm₂).2 with ⟨k₂, rfl⟩; omega)
      (fun j hj ↦ ⟨2 * j, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega), ⟨j, by omega⟩⟩, by omega⟩)
      (fun _ hm ↦ by
        rcases (Finset.mem_filter.mp hm).2 with ⟨k, rfl⟩
        rw [show (k + k) / 2 = k by omega, show k + k + 2 = 2 * (k + 1) by omega])
  rw [heven]; push_cast; ring

private theorem log_part_stirling_appell_eq (M : ℕ) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    x * logTaylorPoly (M + 1) (t / x) - t + (t - 1 / 2) * logTaylorPoly M (t / x) =
      ∑ n ∈ Finset.Icc 1 M,
        (-1 : ℝ) ^ (n + 1) * (t ^ (n + 1) - ((n : ℝ) + 1) / 2 * t ^ n) /
          ((n : ℝ) * (n + 1) * x ^ n) := by
  have h1 : x * logTaylorPoly (M + 1) (t / x) - t =
      ∑ n ∈ Finset.Icc 1 M, (-1 : ℝ) ^ n * t ^ (n + 1) / (((n : ℝ) + 1) * x ^ n) := by
    rw [logTaylorPoly_def, sum_Icc_one_eq_sum_range, Finset.sum_range_succ',
      sum_Icc_one_eq_sum_range]
    simp only [zero_add, pow_one, Nat.cast_one, div_one]
    rw [mul_add, add_sub_assoc, show x * ((-1 : ℝ) ^ 2 * (t / x)) - t = 0 by field_simp [hx]; ring,
      add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : x * (t / x) ^ (i + 1 + 1) = t ^ (i + 1 + 1) / x ^ (i + 1) := by
      rw [div_pow, pow_succ x (i + 1)]; field_simp [hx, pow_ne_zero (i + 1) hx]
    have hsign : (-1 : ℝ) ^ (i + 1 + 1 + 1) = (-1 : ℝ) ^ (i + 1) := by rw [pow_add, pow_add]; ring
    rw [show x * ((-1 : ℝ) ^ (i + 1 + 1 + 1) * (t / x) ^ (i + 1 + 1) / ((i + 1 + 1 : ℕ) : ℝ)) =
      (-1 : ℝ) ^ (i + 1 + 1 + 1) * (x * (t / x) ^ (i + 1 + 1)) / ((i + 1 + 1 : ℕ) : ℝ) by ring,
      hpow, hsign, mul_div_assoc, div_div]; push_cast; ring
  have h2 : (t - 1 / 2) * logTaylorPoly M (t / x) =
      ∑ n ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (n + 1) * (t - 1 / 2) * t ^ n / ((n : ℝ) * x ^ n) := by
    rw [logTaylorPoly_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [div_pow]; ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn; rw [pow_succ (-1 : ℝ) n]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0, (by positivity : (n : ℝ) + 1 ≠ 0), pow_ne_zero n hx]; ring

private theorem bernoulli_term_stirling_appell_eq {x : ℝ} (hx : x ≠ 0) (t : ℝ) (j k : ℕ) :
    (_root_.bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * x ^ (2 * j + 1)) *
        ((-1 : ℝ) ^ k * (((2 * j + 1) + k - 1).choose k : ℝ) * (t / x) ^ k) =
      (-1 : ℝ) ^ (2 * j + 1 + k + 1) * ((2 * j + 1 + k + 1).choose (2 * (j + 1)) : ℝ) *
        (_root_.bernoulli (2 * (j + 1)) : ℝ) * t ^ (2 * j + 1 + k + 1 - 2 * (j + 1)) /
        (((2 * j + 1 + k : ℕ) : ℝ) * ((2 * j + 1 + k : ℕ) + 1) * x ^ (2 * j + 1 + k)) := by
  generalize hn : 2 * j + 1 + k = n
  have hch_real : ((n : ℝ) * ((n : ℝ) + 1)) * ((n - 1).choose k : ℝ) =
      (2 * ((j : ℝ) + 1)) * (2 * (j : ℝ) + 1) * ((n + 1).choose (2 * (j + 1)) : ℝ) := by
    have hnat := choose_absorption_stirling n j (by omega)
    rw [show n - (2 * j + 1) = k by omega] at hnat; exact_mod_cast hnat
  have hsign : (-1 : ℝ) ^ k = (-1 : ℝ) ^ (n + 1) := by
    rw [show n + 1 = k + 2 * (j + 1) by omega, pow_add, pow_mul]; norm_num
  have hpowx : x ^ (2 * j + 1) * x ^ k = x ^ n := by rw [← pow_add, hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show n + 1 - 2 * (j + 1) = k by omega, hsign, div_pow, ← hpowx]
  field_simp [hn0, (by positivity : (n : ℝ) + 1 ≠ 0), (by positivity : (2 * (j : ℝ) + 1) ≠ 0),
    (by positivity : (2 * ((j : ℝ) + 1)) ≠ 0), pow_ne_zero (2 * j + 1) hx, pow_ne_zero k hx]
  linear_combination (_root_.bernoulli (2 * (j + 1)) : ℝ) * t ^ k * hch_real

private theorem bernoulli_part_stirling_appell_eq (M : ℕ) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    ∑ j ∈ Finset.range ((M + 1) / 2),
        (_root_.bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * x ^ (2 * j + 1)) *
          invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) (t / x) =
      ∑ n ∈ Finset.Icc 1 M,
        (-1 : ℝ) ^ (n + 1) *
          (∑ j ∈ Finset.range ((n + 1) / 2),
            ((n + 1).choose (2 * (j + 1)) : ℝ) * (_root_.bernoulli (2 * (j + 1)) : ℝ) *
              t ^ (n + 1 - 2 * (j + 1))) /
          ((n : ℝ) * (n + 1) * x ^ n) := by
  let F : ℕ → ℕ → ℝ := fun j n ↦
    (-1 : ℝ) ^ (n + 1) * ((n + 1).choose (2 * (j + 1)) : ℝ) * (_root_.bernoulli (2 * (j + 1)) : ℝ) *
      t ^ (n + 1 - 2 * (j + 1)) / ((n : ℝ) * (n + 1) * x ^ n)
  have hterm_j (j : ℕ) (hj : j ∈ Finset.range ((M + 1) / 2)) :
      (_root_.bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * x ^ (2 * j + 1)) *
          invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) (t / x) =
        ∑ n ∈ (Finset.Icc 1 M).filter (fun n ↦ 2 * j + 1 ≤ n), F j n := by
    rw [Finset.mem_range] at hj; rw [invPowTaylorPoly_def, Finset.mul_sum]
    exact Finset.sum_bij (fun k _ ↦ 2 * j + 1 + k)
      (fun _ hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun n hn ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        exact ⟨n - (2 * j + 1), Finset.mem_range.mpr (by omega), by omega⟩)
      (fun k _ ↦ bernoulli_term_stirling_appell_eq hx t j k)
  calc ∑ j ∈ Finset.range ((M + 1) / 2),
        (_root_.bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * x ^ (2 * j + 1)) *
          invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) (t / x)
      = ∑ j ∈ Finset.range ((M + 1) / 2),
          ∑ n ∈ Finset.Icc 1 M, if 2 * j + 1 ≤ n then F j n else 0 :=
        Finset.sum_congr rfl fun j hj ↦ (hterm_j j hj).trans (Finset.sum_filter _ _)
    _ = ∑ n ∈ Finset.Icc 1 M,
          ∑ j ∈ (Finset.range ((M + 1) / 2)).filter (fun j ↦ 2 * j + 1 ≤ n), F j n :=
        Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm)
    _ = ∑ n ∈ Finset.Icc 1 M,
          (-1 : ℝ) ^ (n + 1) *
            (∑ j ∈ Finset.range ((n + 1) / 2),
              ((n + 1).choose (2 * (j + 1)) : ℝ) * (_root_.bernoulli (2 * (j + 1)) : ℝ) *
                t ^ (n + 1 - 2 * (j + 1))) /
            ((n : ℝ) * (n + 1) * x ^ n) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_Icc] at hn
        rw [show (Finset.range ((M + 1) / 2)).filter (fun j ↦ 2 * j + 1 ≤ n) =
            Finset.range ((n + 1) / 2) by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
          Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [F]; ring

private theorem stirling_appell_algebra_eq (M : ℕ) {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    x * logTaylorPoly (M + 1) (t / x) - t + (t - 1 / 2) * logTaylorPoly M (t / x) +
        ∑ j ∈ Finset.range ((M + 1) / 2),
          (_root_.bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * x ^ (2 * j + 1)) *
            invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) (t / x) =
      ∑ n ∈ Finset.Icc 1 M,
        (-1 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) t / ((n : ℝ) * (n + 1) * x ^ n) := by
  rw [log_part_stirling_appell_eq M hx t, bernoulli_part_stirling_appell_eq M hx t,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [bernoulliFun_succ_eq_even_sum n t]; ring

private theorem abs_log_rem_stirling_appell_le (M : ℕ) {x t R : ℝ} (hx : 0 < x)
    (htR : |t| ≤ R) (hu : |t / x| ≤ 1 / 2) :
    |x * (log (1 + t / x) - logTaylorPoly (M + 1) (t / x)) +
        (t - 1 / 2) * (log (1 + t / x) - logTaylorPoly M (t / x))| ≤
      (2 * R ^ (M + 2) / ((M : ℝ) + 2) +
        (R + 1 / 2) * (2 * R ^ (M + 1) / ((M : ℝ) + 1))) / x ^ (M + 1) := by
  have hR_nn : 0 ≤ R := (abs_nonneg t).trans htR
  have hpart1 : |x * (log (1 + t / x) - logTaylorPoly (M + 1) (t / x))| ≤
      (2 * R ^ (M + 2) / ((M : ℝ) + 2)) / x ^ (M + 1) := by
    rw [abs_mul, abs_of_pos hx]
    calc x * |log (1 + t / x) - logTaylorPoly (M + 1) (t / x)|
        ≤ x * (2 * |t / x| ^ (M + 1 + 1) / (((M + 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (abs_log_one_add_sub_logTaylorPoly_le (M + 1) hu) hx.le
      _ ≤ x * (2 * (R / x) ^ (M + 2) / ((M : ℝ) + 2)) := by
          push_cast; rw [abs_div, abs_of_pos hx, show (M : ℝ) + 1 + 1 = (M : ℝ) + 2 by ring]; gcongr
      _ = (2 * R ^ (M + 2) / ((M : ℝ) + 2)) / x ^ (M + 1) := by
          rw [div_pow, pow_succ x (M + 1)]
          field_simp [hx.ne', pow_ne_zero (M + 1) hx.ne', (by positivity : (M : ℝ) + 2 ≠ 0)]
  have hpart2 : |(t - 1 / 2) * (log (1 + t / x) - logTaylorPoly M (t / x))| ≤
      ((R + 1 / 2) * (2 * R ^ (M + 1) / ((M : ℝ) + 1))) / x ^ (M + 1) := by
    have ht_half : |t - 1 / 2| ≤ R + 1 / 2 := by
      have h := abs_sub t (1 / 2); norm_num at h; linarith
    rw [abs_mul]
    calc |t - 1 / 2| * |log (1 + t / x) - logTaylorPoly M (t / x)|
        ≤ (R + 1 / 2) * (2 * |t / x| ^ (M + 1) / ((M : ℝ) + 1)) :=
          mul_le_mul ht_half (abs_log_one_add_sub_logTaylorPoly_le M hu) (abs_nonneg _)
            (by positivity)
      _ ≤ (R + 1 / 2) * (2 * (R / x) ^ (M + 1) / ((M : ℝ) + 1)) := by
          rw [abs_div, abs_of_pos hx]; gcongr
      _ = ((R + 1 / 2) * (2 * R ^ (M + 1) / ((M : ℝ) + 1))) / x ^ (M + 1) := by rw [div_pow]; ring
  exact (abs_add_le _ _).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))

private theorem abs_bern_rem_stirling_appell_le (M : ℕ) {Cj : ℕ → ℝ} (hCj_nn : ∀ j, 0 ≤ Cj j)
    (hCj_bd : ∀ j u, |u| ≤ 1 / 2 →
      |((1 + u) ^ (2 * j + 1))⁻¹ - invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) u| ≤
        Cj j * |u| ^ (M - (2 * j + 1) + 1))
    {x t R : ℝ} (hx : 0 < x) (htR : |t| ≤ R) (hu : |t / x| ≤ 1 / 2) :
    |∑ j ∈ Finset.range ((M + 1) / 2),
        ((_root_.bernoulli (2 * (j + 1)) : ℝ) /
            ((2 * (j + 1)) * (2 * j + 1) * (x + t) ^ (2 * j + 1)) -
          (_root_.bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * x ^ (2 * j + 1)) *
            invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) (t / x))| ≤
      (∑ j ∈ Finset.range ((M + 1) / 2),
        |(_root_.bernoulli (2 * (j + 1)) : ℝ)| / ((2 * (j + 1) : ℝ) * (2 * j + 1)) *
          Cj j * R ^ (M - (2 * j + 1) + 1)) / x ^ (M + 1) := by
  have hR_nn : 0 ≤ R := (abs_nonneg t).trans htR
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  have hexp : (2 * j + 1) + (M - (2 * j + 1) + 1) = M + 1 := by omega
  set bj : ℝ := (_root_.bernoulli (2 * (j + 1)) : ℝ)
  set dj : ℝ := (2 * (j + 1) : ℝ) * (2 * j + 1)
  have hdj : 0 < dj := by positivity
  have hfac_w : (x + t) ^ (2 * j + 1) = x ^ (2 * j + 1) * (1 + t / x) ^ (2 * j + 1) := by
    rw [← mul_pow]; congr 1; field_simp [hx.ne']
  rw [show bj / (dj * (x + t) ^ (2 * j + 1)) -
        bj / (dj * x ^ (2 * j + 1)) * invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) (t / x) =
      bj / (dj * x ^ (2 * j + 1)) *
        (((1 + t / x) ^ (2 * j + 1))⁻¹ - invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) (t / x)) by
      rw [hfac_w, ← mul_assoc, div_mul_eq_div_div, div_eq_mul_inv (_ / _)]; ring,
    abs_mul, abs_div, abs_of_pos (by positivity : 0 < dj * x ^ (2 * j + 1))]
  have hCj_pos := hCj_nn j
  calc |bj| / (dj * x ^ (2 * j + 1)) *
        |((1 + t / x) ^ (2 * j + 1))⁻¹ - invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) (t / x)|
      ≤ |bj| / (dj * x ^ (2 * j + 1)) * (Cj j * |t / x| ^ (M - (2 * j + 1) + 1)) := by
          gcongr; exact hCj_bd j (t / x) hu
    _ ≤ |bj| / (dj * x ^ (2 * j + 1)) * (Cj j * (R / x) ^ (M - (2 * j + 1) + 1)) := by
          rw [abs_div, abs_of_pos hx]; gcongr
    _ = (|bj| / dj * Cj j * R ^ (M - (2 * j + 1) + 1)) / x ^ (M + 1) := by
          rw [div_pow, ← hexp, pow_add]
          field_simp [hdj.ne', pow_ne_zero (2 * j + 1) hx.ne',
            pow_ne_zero (M - (2 * j + 1) + 1) hx.ne']
          rw [pow_add]; ring

/-- **Uniform shifted Appell Stirling expansion**: for every truncation order `M : ℕ` and every
compact shift set `H ⊆ ℝ`, there exist `x₀ > 0` and `C ≥ 0` such that for all `x ≥ x₀` and `t ∈ H`,
`0 < x + t` and `|log (Gamma (x + t)) - stirlingAppellApprox M x t| ≤ C / x ^ (M + 1)`. -/
theorem exists_abs_log_Gamma_add_sub_stirlingAppellApprox_le (M : ℕ) {H : Set ℝ}
    (hH : IsCompact H) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ t ∈ H,
        0 < x + t ∧ |log (Gamma (x + t)) - stirlingAppellApprox M x t| ≤ C / x ^ (M + 1) := by
  obtain ⟨R₀, hR₀⟩ := hH.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have ht_le : ∀ t ∈ H, |t| ≤ R := fun t ht ↦
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ ht : |t| ≤ R₀).trans
      (le_max_left R₀ 0)
  set K : ℕ := (M + 1) / 2
  choose Cj hCj_nn hCj_bd using fun j : ℕ ↦
    exists_abs_one_add_inv_pow_sub_invPowTaylorPoly_le (2 * j + 1) (M - (2 * j + 1))
  let C_st : ℝ := |(_root_.bernoulli (2 * (K + 1)) : ℝ)| /
    ((2 * (K + 1) : ℝ) * (2 * K + 1)) * (2 : ℝ) ^ (2 * K + 1)
  let C_log : ℝ := 2 * R ^ (M + 2) / ((M : ℝ) + 2) +
    (R + 1 / 2) * (2 * R ^ (M + 1) / ((M : ℝ) + 1))
  let C_bern : ℝ := ∑ j ∈ Finset.range K,
    |(_root_.bernoulli (2 * (j + 1)) : ℝ)| / ((2 * (j + 1) : ℝ) * (2 * j + 1)) *
      Cj j * R ^ (M - (2 * j + 1) + 1)
  have hC_nn : 0 ≤ C_st + C_log + C_bern :=
    add_nonneg (add_nonneg (by positivity) (by positivity))
      (Finset.sum_nonneg fun j _ ↦ by have := hCj_nn j; positivity)
  refine ⟨max 1 (2 * R + 1), C_st + C_log + C_bern, lt_of_lt_of_le one_pos (le_max_left _ _),
    hC_nn, fun x hx t ht ↦ ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hxR : 2 * R + 1 ≤ x := (le_max_right _ _).trans hx
  have htR : |t| ≤ R := ht_le t ht
  have hu : |t / x| ≤ 1 / 2 := by rw [abs_div, abs_of_pos hx_pos, div_le_iff₀ hx_pos]; linarith
  have hw_ge : x / 2 ≤ x + t := by linarith [(abs_le.mp htR).1]
  have hw_pos : 0 < x + t := by linarith
  refine ⟨hw_pos, ?_⟩
  have hst_bd : |(_root_.bernoulli (2 * (K + 1)) : ℝ)| /
      ((2 * (K + 1)) * (2 * K + 1) * (x + t) ^ (2 * K + 1)) ≤ C_st / x ^ (M + 1) := by
    have hpow_w : (x / 2) ^ (2 * K + 1) ≤ (x + t) ^ (2 * K + 1) := by gcongr
    have hpow_x : x ^ (M + 1) ≤ x ^ (2 * K + 1) := pow_le_pow_right₀ hx1 (by omega)
    calc |(_root_.bernoulli (2 * (K + 1)) : ℝ)| /
          ((2 * (K + 1)) * (2 * K + 1) * (x + t) ^ (2 * K + 1))
        ≤ |(_root_.bernoulli (2 * (K + 1)) : ℝ)| /
            ((2 * (K + 1)) * (2 * K + 1) * (x / 2) ^ (2 * K + 1)) := by gcongr
      _ = C_st / x ^ (2 * K + 1) := by
          dsimp only [C_st]; rw [div_pow]
          field_simp [hx_pos.ne', (by positivity : (2 * (K + 1) : ℝ) * (2 * K + 1) ≠ 0)]
      _ ≤ C_st / x ^ (M + 1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_x
  have hlog_eq : log (x + t) = log x + log (1 + t / x) := by
    rw [show x + t = x * (1 + t / x) by field_simp [hx_pos.ne'],
      log_mul hx_pos.ne' (by linarith [(abs_le.mp hu).1])]
  let T (j : ℕ) (w : ℝ) : ℝ :=
    (_root_.bernoulli (2 * (j + 1)) : ℝ) / ((2 * (j + 1)) * (2 * j + 1) * w ^ (2 * j + 1))
  let R_st : ℝ := log (Gamma (x + t)) - ((x + t - 1 / 2) * log (x + t) - (x + t) +
    log (2 * Real.pi) / 2 + ∑ j ∈ Finset.range K, T j (x + t))
  let R_log : ℝ := x * (log (1 + t / x) - logTaylorPoly (M + 1) (t / x)) +
    (t - 1 / 2) * (log (1 + t / x) - logTaylorPoly M (t / x))
  let R_bern : ℝ := ∑ j ∈ Finset.range K,
    (T j (x + t) - T j x * invPowTaylorPoly (2 * j + 1) (M - (2 * j + 1)) (t / x))
  have hst : |R_st| ≤ C_st / x ^ (M + 1) :=
    (abs_log_Gamma_sub_stirling_sum_le hw_pos K).trans hst_bd
  have hlog_bd : |R_log| ≤ C_log / x ^ (M + 1) := abs_log_rem_stirling_appell_le M hx_pos htR hu
  have hbern_bd : |R_bern| ≤ C_bern / x ^ (M + 1) :=
    abs_bern_rem_stirling_appell_le M hCj_nn hCj_bd hx_pos htR hu
  rw [show log (Gamma (x + t)) - stirlingAppellApprox M x t = R_st + R_log + R_bern by
    dsimp only [R_st, R_log, R_bern, T]
    rw [stirlingAppellApprox_def, Finset.sum_sub_distrib, hlog_eq,
      ← stirling_appell_algebra_eq M hx_pos.ne' t]; ring]
  linarith [abs_add_three_le R_st R_log R_bern,
    show C_st / x ^ (M + 1) + C_log / x ^ (M + 1) + C_bern / x ^ (M + 1) =
      (C_st + C_log + C_bern) / x ^ (M + 1) by ring]

/-- **Uniform scaled-shift Appell Stirling expansion**: for every truncation order `M : ℕ`,
compact shift set `H ⊆ ℝ`, and positive lower scaling bound `c > 0`, there exist `x₀ > 0` and
`K ≥ 0` such that for all `x ≥ x₀`, all `lam ≥ c`, and all `t ∈ H`, `0 < lam * x + t` and
`|log (Gamma (lam * x + t)) - stirlingScaledAppellApprox M lam t x| ≤ K / x ^ (M + 1)`. -/
theorem exists_abs_log_Gamma_mul_add_sub_stirlingScaledAppellApprox_le (M : ℕ) {H : Set ℝ}
    (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 ≤ K ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ lam : ℝ, c ≤ lam → ∀ t ∈ H,
        0 < lam * x + t ∧
          |log (Gamma (lam * x + t)) - stirlingScaledAppellApprox M lam t x| ≤
            K / x ^ (M + 1) := by
  obtain ⟨w₀, C₀, hw₀, hC₀, hbd⟩ := exists_abs_log_Gamma_add_sub_stirlingAppellApprox_le M hH
  refine ⟨w₀ / c, C₀ / c ^ (M + 1), by positivity, by positivity, fun x hx lam hlam t ht ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le hc hlam
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hwx : w₀ ≤ lam * x :=
    (show w₀ = c * (w₀ / c) by field_simp [hc.ne']).trans_le
      (mul_le_mul hlam hx (by positivity) hlam_pos.le)
  obtain ⟨hpos, herr⟩ := hbd (lam * x) hwx t ht
  refine ⟨hpos, ?_⟩
  rw [stirlingScaledAppellApprox_eq_stirlingAppellApprox hlam_pos hx_pos M t]
  calc |log (Gamma (lam * x + t)) - stirlingAppellApprox M (lam * x) t|
      ≤ C₀ / (lam * x) ^ (M + 1) := herr
    _ ≤ C₀ / (c * x) ^ (M + 1) := by gcongr
    _ = (C₀ / c ^ (M + 1)) / x ^ (M + 1) := by rw [mul_pow, div_div]

/-! ### Recursive exponential series composition and uniform asymptotic exponentiation -/

/-- Recursive coefficients `P_n` of the formal exponential power series
`exp (∑_{k ≥ 1} a_k y ^ k) = ∑_{n ≥ 0} P_n y ^ n`, defined by `P_0 = 1` and
`P_{n+1} = (n + 1)⁻¹ * ∑_{k=0}^n (k + 1) * a_{k+1} * P_{n-k}`. -/
noncomputable def expSeriesCoeff (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    ((n : ℝ) + 1)⁻¹ *
      ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) * a (k + 1)) * expSeriesCoeff a (n - k)

@[simp, grind =]
theorem expSeriesCoeff_zero (a : ℕ → ℝ) : expSeriesCoeff a 0 = 1 := by rw [expSeriesCoeff]

/-- Successor recurrence for `Real.expSeriesCoeff`. -/
theorem expSeriesCoeff_succ (a : ℕ → ℝ) (n : ℕ) :
    expSeriesCoeff a (n + 1) =
      ((n : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) * a (k + 1)) * expSeriesCoeff a (n - k) := by
  rw [expSeriesCoeff]

/-- Index-shifted recurrence for `Real.expSeriesCoeff` over `Finset.Icc 1 n` (`1 ≤ n`):
`expSeriesCoeff a n = n⁻¹ * ∑ k ∈ Finset.Icc 1 n, k * a k * expSeriesCoeff a (n - k)`. -/
theorem expSeriesCoeff_eq_sum_Icc (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    expSeriesCoeff a n =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * a k * expSeriesCoeff a (n - k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [expSeriesCoeff_succ, sum_Icc_one_eq_sum_range]; push_cast; rfl

/-- `Real.expSeriesCoeff a n` depends only on the values `a k` for `1 ≤ k ≤ n`. -/
theorem expSeriesCoeff_congr {a b : ℕ → ℝ} {n : ℕ} (h : ∀ k ∈ Finset.Icc 1 n, a k = b k) :
    expSeriesCoeff a n = expSeriesCoeff b n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · simp
    · rw [expSeriesCoeff_succ, expSeriesCoeff_succ]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [h (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        ih (m - k) (by omega) fun j hj ↦
          h j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
            have := (Finset.mem_Icc.mp hj).2; omega⟩)]

/-- First-order exponential composition coefficient: `expSeriesCoeff a 1 = a 1`. -/
theorem expSeriesCoeff_one (a : ℕ → ℝ) : expSeriesCoeff a 1 = a 1 := by simp [expSeriesCoeff_succ]

/-- Second-order exponential composition coefficient:
`expSeriesCoeff a 2 = a 2 + a 1 ^ 2 / 2`. -/
theorem expSeriesCoeff_two (a : ℕ → ℝ) : expSeriesCoeff a 2 = a 2 + a 1 ^ 2 / 2 := by
  rw [expSeriesCoeff_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
    expSeriesCoeff_zero, expSeriesCoeff_one]; ring

/-- Third-order exponential composition coefficient:
`expSeriesCoeff a 3 = a 3 + a 1 * a 2 + a 1 ^ 3 / 6`. -/
theorem expSeriesCoeff_three (a : ℕ → ℝ) :
    expSeriesCoeff a 3 = a 3 + a 1 * a 2 + a 1 ^ 3 / 6 := by
  rw [expSeriesCoeff_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 by rfl, expSeriesCoeff_zero, expSeriesCoeff_one, expSeriesCoeff_two]; ring

private theorem coeff_pow_eq_zero_of_lt {p : ℝ[X]} (hp0 : p.coeff 0 = 0) :
    ∀ k n : ℕ, n < k → (p ^ k).coeff n = 0 := by
  intro k
  induction k with
  | zero => intro _ hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.2 with hx2 | hx2
    · rw [hx2, hp0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private noncomputable def expArgPoly (M : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.Icc 1 M, Polynomial.C (a k) * Polynomial.X ^ k

private noncomputable def expTruncPoly (M : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (M + 1), Polynomial.C ((k.factorial : ℝ)⁻¹) * expArgPoly M a ^ k

private theorem expArgPoly_coeff (M : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (expArgPoly M a).coeff k = if k ∈ Finset.Icc 1 M then a k else 0 := by
  simp only [expArgPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

private theorem expTruncPoly_coeff_eq (M : ℕ) (a : ℕ → ℝ) :
    ∀ n ≤ M, (expTruncPoly M a).coeff n = expSeriesCoeff a n := by
  set A := expArgPoly M a
  set E := expTruncPoly M a
  have hA0 : A.coeff 0 = 0 := by rw [expArgPoly_coeff]; simp
  have hderiv :
      Polynomial.derivative E =
        (E - Polynomial.C ((M.factorial : ℝ)⁻¹) * A ^ M) * Polynomial.derivative A := by
    rw [show E - Polynomial.C ((M.factorial : ℝ)⁻¹) * A ^ M =
        ∑ k ∈ Finset.range M, Polynomial.C ((k.factorial : ℝ)⁻¹) * A ^ k by
      dsimp only [E, expTruncPoly]; rw [Finset.sum_range_succ, add_sub_cancel_right]]
    dsimp only [E, expTruncPoly]
    rw [map_sum, Finset.sum_range_succ', Finset.sum_mul,
      show Polynomial.derivative (Polynomial.C (((0 : ℕ).factorial : ℝ)⁻¹) * A ^ 0) = 0 by simp,
      add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
    have hfac : (((k + 1).factorial : ℝ))⁻¹ * ((k : ℝ) + 1) = ((k.factorial : ℝ))⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, Nat.cast_add, Nat.cast_one, hfac,
      Nat.add_sub_cancel]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | m
    · rw [expSeriesCoeff_zero]; dsimp only [E, expTruncPoly]
      rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ',
        Finset.sum_eq_zero fun k _ ↦ by
          rw [Polynomial.coeff_C_mul, coeff_pow_eq_zero_of_lt hA0 (k + 1) 0 (by omega), mul_zero],
        zero_add]; simp
    · have hcd := congrArg (fun p : ℝ[X] ↦ p.coeff m) hderiv
      rw [Polynomial.coeff_derivative, sub_mul, Polynomial.coeff_sub] at hcd
      have hvan :
          (Polynomial.C ((M.factorial : ℝ)⁻¹) * A ^ M * Polynomial.derivative A).coeff m = 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_mul,
          Finset.sum_eq_zero fun p hp ↦ by
            rw [Finset.mem_antidiagonal] at hp
            rw [coeff_pow_eq_zero_of_lt hA0 M p.1 (by omega), zero_mul], mul_zero]
      rw [hvan, sub_zero, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        at hcd
      have hrev :
          ∑ k ∈ Finset.range (m + 1), E.coeff k * (Polynomial.derivative A).coeff (m - k) =
            ∑ k ∈ Finset.range (m + 1), E.coeff (m - k) * (Polynomial.derivative A).coeff k :=
        Finset.sum_bij (fun k _ ↦ m - k)
          (fun _ hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
          (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
          (fun k hk ↦ ⟨m - k, Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega),
            by rw [Finset.mem_range] at hk; omega⟩)
          (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [show m - (m - k) = k by omega])
      have hsum_eq :
          ∑ k ∈ Finset.range (m + 1), E.coeff (m - k) * (Polynomial.derivative A).coeff k =
            ∑ k ∈ Finset.range (m + 1),
              (((k : ℝ) + 1) * a (k + 1)) * expSeriesCoeff a (m - k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_range] at hk
          rw [Polynomial.coeff_derivative, expArgPoly_coeff,
            ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), ih (m - k) (by omega) (by omega)]
          ring
      rw [hrev, hsum_eq] at hcd
      rw [expSeriesCoeff_succ, ← hcd]
      field_simp [(by positivity : ((m : ℝ) + 1) ≠ 0)]

private theorem abs_coeff_mul_le {p₁ p₂ q₁ q₂ : ℝ[X]}
    (h₁ : ∀ n, |p₁.coeff n| ≤ q₁.coeff n) (h₂ : ∀ n, |p₂.coeff n| ≤ q₂.coeff n) (n : ℕ) :
    |(p₁ * p₂).coeff n| ≤ (q₁ * q₂).coeff n := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (h₁ x.1) (h₂ x.2) (abs_nonneg _) ((abs_nonneg _).trans (h₁ x.1))

private theorem abs_coeff_pow_le {p q : ℝ[X]} (h : ∀ n, |p.coeff n| ≤ q.coeff n) (k n : ℕ) :
    |(p ^ k).coeff n| ≤ (q ^ k).coeff n := by
  induction k generalizing n with
  | zero => simp only [pow_zero, Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ k ih => rw [pow_succ, pow_succ]; exact abs_coeff_mul_le ih h n

private theorem natDegree_expTruncPoly_le (M : ℕ) (a : ℕ → ℝ) :
    (expTruncPoly M a).natDegree ≤ M * M := by
  have hdegA : (expArgPoly M a).natDegree ≤ M :=
    (Polynomial.natDegree_sum_le _ _).trans <| (Finset.fold_max_le M).mpr
      ⟨Nat.zero_le M, fun k hk ↦ (Polynomial.natDegree_C_mul_X_pow_le (a k) k).trans
        (Finset.mem_Icc.mp hk).2⟩
  refine (Polynomial.natDegree_sum_le _ _).trans
    ((Finset.fold_max_le (M * M)).mpr ⟨Nat.zero_le _, fun k hk ↦ ?_⟩)
  rw [Finset.mem_range] at hk
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul (by omega) hdegA))

private theorem abs_expTruncPoly_eval_sub_sum_le (M : ℕ) {B : ℝ}
    {a : ℕ → ℝ} (ha : ∀ k ∈ Finset.Icc 1 M, |a k| ≤ B) {x : ℝ} (hx1 : 1 ≤ x) :
    |(∑ k ∈ Finset.range (M + 1),
        (∑ j ∈ Finset.Icc 1 M, a j / x ^ j) ^ k / (k.factorial : ℝ)) -
      ∑ n ∈ Finset.range (M + 1), expSeriesCoeff a n / x ^ n| ≤
      (expTruncPoly M fun _ ↦ B).eval 1 / x ^ (M + 1) := by
  set y : ℝ := x⁻¹
  have hy_pos : 0 < y := inv_pos.mpr (by linarith)
  have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ hx1
  have hA_eval : (expArgPoly M a).eval y = ∑ j ∈ Finset.Icc 1 M, a j / x ^ j := by
    simp only [expArgPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, y, inv_pow, div_eq_mul_inv]
  have hE_eval : (expTruncPoly M a).eval y = ∑ k ∈ Finset.range (M + 1),
      (∑ j ∈ Finset.Icc 1 M, a j / x ^ j) ^ k / (k.factorial : ℝ) := by
    simp only [expTruncPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, hA_eval, div_eq_inv_mul]
  have hA_maj : ∀ n, |(expArgPoly M a).coeff n| ≤ (expArgPoly M fun _ ↦ B).coeff n := fun n ↦ by
    rw [expArgPoly_coeff, expArgPoly_coeff]; split_ifs with h
    · exact ha n h
    · simp
  have hE_maj : ∀ n, |(expTruncPoly M a).coeff n| ≤ (expTruncPoly M fun _ ↦ B).coeff n := fun n ↦ by
    simp only [expTruncPoly, Polynomial.finsetSum_coeff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (abs_coeff_pow_le hA_maj k n) (by positivity)
  have hEmaj_nn : ∀ n, 0 ≤ (expTruncPoly M fun _ ↦ B).coeff n := fun n ↦
    (abs_nonneg _).trans (hE_maj n)
  set N : ℕ := max (M * M + 1) (M + 1)
  have hN_lt (b : ℕ → ℝ) : (expTruncPoly M b).natDegree < N :=
    lt_of_le_of_lt (natDegree_expTruncPoly_le M b)
      (lt_of_lt_of_le (Nat.lt_succ_self (M * M)) (le_max_left (M * M + 1) (M + 1)))
  have hEmaj_sum : (expTruncPoly M fun _ ↦ B).eval 1 =
      ∑ n ∈ Finset.range N, (expTruncPoly M fun _ ↦ B).coeff n := by
    rw [Polynomial.eval_eq_sum_range' (hN_lt fun _ ↦ B) 1]; simp only [one_pow, mul_one]
  have hP_sum : ∑ n ∈ Finset.range (M + 1), expSeriesCoeff a n / x ^ n =
      ∑ n ∈ Finset.range (M + 1), (expTruncPoly M a).coeff n * y ^ n :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [expTruncPoly_coeff_eq M a n (by rw [Finset.mem_range] at hn; omega)]
      simp only [y, inv_pow, div_eq_mul_inv]
  have hdiff : (expTruncPoly M a).eval y - ∑ n ∈ Finset.range (M + 1), expSeriesCoeff a n / x ^ n =
      ∑ n ∈ (Finset.range N).filter (fun n ↦ M + 1 ≤ n), (expTruncPoly M a).coeff n * y ^ n := by
    rw [Polynomial.eval_eq_sum_range' (hN_lt a) y, hP_sum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n ↦ M + 1 ≤ n)
      (fun n ↦ (expTruncPoly M a).coeff n * y ^ n)).symm
    rw [show (Finset.range N).filter (fun n ↦ ¬ M + 1 ≤ n) = Finset.range (M + 1) by
      ext n; simp only [Finset.mem_filter, Finset.mem_range]; omega] at hsplit; linarith
  rw [← hE_eval, hdiff]
  calc |∑ n ∈ (Finset.range N).filter (fun n ↦ M + 1 ≤ n), (expTruncPoly M a).coeff n * y ^ n|
      ≤ ∑ n ∈ (Finset.range N).filter (fun n ↦ M + 1 ≤ n), |(expTruncPoly M a).coeff n * y ^ n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ (Finset.range N).filter (fun n ↦ M + 1 ≤ n),
          (expTruncPoly M fun _ ↦ B).coeff n * y ^ (M + 1) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [Finset.mem_filter] at hn; rw [abs_mul, abs_pow, abs_of_pos hy_pos]
        exact mul_le_mul (hE_maj n) (pow_le_pow_of_le_one hy_pos.le hy1 hn.2)
          (by positivity) (hEmaj_nn n)
    _ ≤ ∑ n ∈ Finset.range N, (expTruncPoly M fun _ ↦ B).coeff n * y ^ (M + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ ↦
          mul_nonneg (hEmaj_nn n) (by positivity)
    _ = (expTruncPoly M fun _ ↦ B).eval 1 / x ^ (M + 1) := by
        rw [← Finset.sum_mul, ← hEmaj_sum, inv_pow, div_eq_mul_inv]

/-- **Uniform asymptotic exponentiation**: for every truncation order `M : ℕ` and coefficient bound
`B ≥ 0`, there exist `x₀ > 0` and `C ≥ 0` such that for every coefficient sequence `a : ℕ → ℝ`
with `|a k| ≤ B` for `1 ≤ k ≤ M`, every `x ≥ x₀`, and every remainder `r` with
`|r| ≤ B / x ^ (M + 1)`,
`|exp ((∑ k ∈ Finset.Icc 1 M, a k / x ^ k) + r) -
  ∑ n ∈ Finset.range (M + 1), expSeriesCoeff a n / x ^ n| ≤ C / x ^ (M + 1)`. -/
theorem exists_abs_exp_sub_sum_expSeriesCoeff_le (M : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧
      ∀ (a : ℕ → ℝ), (∀ k ∈ Finset.Icc 1 M, |a k| ≤ B) →
        ∀ x : ℝ, x₀ ≤ x → ∀ r : ℝ, |r| ≤ B / x ^ (M + 1) →
          |exp ((∑ k ∈ Finset.Icc 1 M, a k / x ^ k) + r) -
              ∑ n ∈ Finset.range (M + 1), expSeriesCoeff a n / x ^ n| ≤
            C / x ^ (M + 1) := by
  let C_poly : ℝ := (expTruncPoly M fun _ ↦ B).eval 1
  let C_exp : ℝ := 2 * ((M : ℝ) * B) ^ (M + 1)
  let C : ℝ := 2 * B * exp 1 + C_exp + C_poly
  let x₀ : ℝ := ((M : ℝ) + 1) * B + 1
  have hCpoly_nn : 0 ≤ C_poly := by
    simpa [C_poly] using (abs_nonneg _).trans
      (abs_expTruncPoly_eval_sub_sum_le M (a := fun _ ↦ 0) (fun _ _ ↦ by simpa using hB) le_rfl)
  refine ⟨x₀, C, by positivity, by positivity, fun a ha x hx r hr ↦ ?_⟩
  have hx1 : 1 ≤ x := by dsimp only [x₀] at hx; nlinarith
  have hx_pos : 0 < x := by linarith
  let S : ℝ := ∑ k ∈ Finset.Icc 1 M, a k / x ^ k
  let E_val : ℝ := ∑ k ∈ Finset.range (M + 1), S ^ k / (k.factorial : ℝ)
  let P : ℝ := ∑ n ∈ Finset.range (M + 1), expSeriesCoeff a n / x ^ n
  have hS_bd : |S| ≤ (M : ℝ) * B / x := by
    calc |S| ≤ ∑ k ∈ Finset.Icc 1 M, |a k / x ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 M, B / x := Finset.sum_le_sum fun k hk ↦ by
            rw [Finset.mem_Icc] at hk; rw [abs_div, abs_pow, abs_of_pos hx_pos]
            exact (div_le_div_of_nonneg_right (ha k (Finset.mem_Icc.mpr hk)) (by positivity)).trans
              (div_le_div_of_nonneg_left hB hx_pos
                (by simpa only [pow_one] using pow_le_pow_right₀ hx1 hk.1))
      _ = (M : ℝ) * B / x := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hS1 : |S| ≤ 1 := hS_bd.trans ((div_le_one hx_pos).mpr (by dsimp only [x₀] at hx; nlinarith))
  have hexp_S : |exp S - E_val| ≤ C_exp / x ^ (M + 1) := by
    have hfac_le :
        (((M + 1).succ : ℕ) : ℝ) / (((M + 1).factorial : ℝ) * ((M + 1 : ℕ) : ℝ)) ≤ 2 := by
      have : (1 : ℝ) ≤ ((M + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (M + 1)
      rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
    calc |exp S - E_val|
        ≤ |S| ^ (M + 1) * ((((M + 1).succ : ℕ) : ℝ) /
            (((M + 1).factorial : ℝ) * ((M + 1 : ℕ) : ℝ))) := Real.exp_bound hS1 (Nat.succ_pos M)
      _ ≤ ((M : ℝ) * B / x) ^ (M + 1) * 2 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg S) hS_bd _) hfac_le
            (by positivity) (by positivity)
      _ = C_exp / x ^ (M + 1) := by dsimp only [C_exp]; rw [div_pow]; ring
  have hr1 : |r| ≤ 1 := hr.trans <|
    (div_le_div_of_nonneg_left hB hx_pos
      (by simpa only [pow_one] using pow_le_pow_right₀ hx1 (Nat.succ_pos M))).trans
    ((div_le_one hx_pos).mpr (by dsimp only [x₀] at hx; nlinarith))
  have hterm1 : |exp S * (exp r - 1)| ≤ (2 * B * exp 1) / x ^ (M + 1) := by
    have hexp_r : |exp r - 1| ≤ 2 * B / x ^ (M + 1) :=
      (abs_exp_sub_one_le hr1).trans
        ((mul_le_mul_of_nonneg_left hr (by norm_num)).trans_eq (by ring))
    rw [abs_mul, abs_of_pos (exp_pos S)]
    exact (mul_le_mul (exp_le_exp.mpr ((le_abs_self S).trans hS1)) hexp_r (abs_nonneg _)
      (exp_nonneg 1)).trans_eq (by ring)
  rw [show exp (S + r) - P = exp S * (exp r - 1) + (exp S - E_val) + (E_val - P) by
    rw [exp_add]; ring]
  linarith [abs_add_three_le (exp S * (exp r - 1)) (exp S - E_val) (E_val - P),
    abs_expTruncPoly_eval_sub_sum_le M ha hx1,
    show (2 * B * exp 1) / x ^ (M + 1) + C_exp / x ^ (M + 1) + C_poly / x ^ (M + 1) =
      C / x ^ (M + 1) by dsimp only [C]; ring]

end Real
