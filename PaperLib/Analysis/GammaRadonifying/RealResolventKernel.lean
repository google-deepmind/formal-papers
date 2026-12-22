/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.ResolventKhintchine
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

/-!
# Balakrishnan Resolvent Kernel and Spectral Trace Bounds

This module develops the Balakrishnan fractional-power resolvent integral representation and its
deterministic spectral cancellation and Young inequality bounds on finite-dimensional complex
Hilbert spaces, supporting the real-exponent (`2 ≤ p < ∞`) noncommutative Khintchine inequality in
`PaperLib.Analysis.GammaRadonifying.RealKhintchine`.

For non-even exponents `p = 2 * (k + 1 + α)` (`k : ℕ`, `α ∈ (0, 1)`), integrating the resolvent
integration-by-parts operator trace against `c_α⁻¹ s^{α - 1} ds` over `(0, ∞)` produces an exact
spectral cancellation between the top positive term `(λ_u + s)⁻¹ μ_v^{k+1}` and the negative
resolvent term `-(λ_u + s)⁻¹ μ_v^{k+2} (μ_v + s)⁻¹`:
`(λ_u + s)⁻¹ μ_v^{k+1} - (λ_u + s)⁻¹ μ_v^{k+2} (μ_v + s)⁻¹ = (s / (λ_u + s)) μ_v^{k+1} (μ_v + s)⁻¹`
`≤ μ_v^{k+1} (μ_v + s)⁻¹`, which integrates against `c_α⁻¹ s^{α - 1} ds` to `μ_v^{k + α}` even when
`λ_u = 0` or `μ_v = 0`. Combining this cancellation with spectral Young inequalities on the strict
lower terms `0 ≤ r < k` and diagonal Jensen convexity in `S^{p/2}` bounds the integrated trace by
`((k : ℝ) + 2) * ‖T‖_{S^p}^{p - 2} * max(‖colSquare x‖_{S^p}, ‖rowSquare x‖_{S^p})^2`.

## Main declarations

* `TauCeti.balakrishnanConst`, `TauCeti.balakrishnanConst_def`,
  `TauCeti.balakrishnanConst_pos`,
  `TauCeti.rpow_add_eq_inv_balakrishnanConst_mul_integral`: Balakrishnan normalization constant and
  shifted scalar fractional-power integral identity `x ^ (m + α) = c_α⁻¹ ∫_{s > 0} s^{α-1} x^{m+1}
  (x + s)⁻¹ ds` for `m : ℕ`, `α ∈ (0, 1)`, and `x ≥ 0`.
* `TauCeti.resolventRHS`, `TauCeti.resolventRHS_def`,
  `TauCeti.integrableOn_and_integral_resolventRHS_le`: deterministic Balakrishnan–Young trace bound
  for the right-hand side of Gaussian resolvent integration by parts.
* `TauCeti.norm_schatten_rpow_eq_inv_balakrishnanConst_mul_integral`: left-hand side Balakrishnan
  resolvent trace representation of `‖T‖_{S^p}^p`.
* `TauCeti.continuousOn_posResolvent_uncurry`: joint continuity of `(g, s) ↦ (f(g) + s I)⁻¹` on
  `X ×ˢ (0, ∞)` for a continuous family of positive operators.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Section 1: Balakrishnan Shifted Fractional-Power Integral Identities -/

section BalakrishnanKernel

/-- Normalization constant `c_α = ∫_{t > 0} t^{α - 1} / (t + 1) dt` in the Balakrishnan integral
representation of `x ^ α` for `α ∈ (0, 1)`. -/
def balakrishnanConst (α : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), rpowIntegrand₀₁ α t 1

theorem balakrishnanConst_def (α : ℝ) :
    balakrishnanConst α = ∫ t in Ioi (0 : ℝ), rpowIntegrand₀₁ α t 1 := (rfl)

/-- `balakrishnanConst α` is strictly positive for `α ∈ (0, 1)`. -/
theorem balakrishnanConst_pos {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : 0 < balakrishnanConst α :=
  integral_rpowIntegrand₀₁_one_pos hα

private lemma shifted_resolvent_eq_pow_mul_rpowIntegrand₀₁ {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    s ^ (α - 1) * (x ^ (m + 1) * (x + s)⁻¹) = x ^ m * rpowIntegrand₀₁ α s x := by
  rw [rpowIntegrand₀₁_eq_pow_div hα hs.le hx]
  rw [pow_succ, div_eq_mul_inv, add_comm s x]
  ring

private lemma integrableOn_shifted_resolvent_Ioi {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (x ^ (m + 1) * (x + s)⁻¹)) (Ioi 0) := by
  have heq : EqOn (fun s : ℝ ↦ s ^ (α - 1) * (x ^ (m + 1) * (x + s)⁻¹))
      (fun s : ℝ ↦ x ^ m * rpowIntegrand₀₁ α s x) (Ioi 0) :=
    fun s hs ↦ shifted_resolvent_eq_pow_mul_rpowIntegrand₀₁ hα m hx hs
  rw [integrableOn_congr_fun heq measurableSet_Ioi]
  exact (integrableOn_rpowIntegrand₀₁_Ioi hα hx).const_mul (x ^ m)

/-- **Shifted Balakrishnan integral identity:** for `α ∈ (0, 1)`, `m : ℕ`, and `x ≥ 0`
(including `x = 0`),
`x ^ ((m : ℝ) + α) = (balakrishnanConst α)⁻¹ * ∫_{s > 0} s ^ (α - 1) * (x ^ (m + 1) * (x + s)⁻¹)`.
-/
theorem rpow_add_eq_inv_balakrishnanConst_mul_integral {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((m : ℝ) + α) =
      (balakrishnanConst α)⁻¹ *
        ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (x ^ (m + 1) * (x + s)⁻¹) := by
  have heq : EqOn (fun s : ℝ ↦ s ^ (α - 1) * (x ^ (m + 1) * (x + s)⁻¹))
      (fun s : ℝ ↦ x ^ m * rpowIntegrand₀₁ α s x) (Ioi 0) :=
    fun s hs ↦ shifted_resolvent_eq_pow_mul_rpowIntegrand₀₁ hα m hx hs
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
  have hmα_ne : (m : ℝ) + α ≠ 0 := by
    have : 0 < α := hα.1
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  rw [Real.rpow_add' hx hmα_ne, Real.rpow_natCast,
    rpow_eq_const_mul_integral hα hx, balakrishnanConst_def]
  ring

/-- Key algebraic cancellation for the top positive term and the negative resolvent term:
for `lam ≥ 0`, `mu ≥ 0`, and `s > 0`,
`(lam + s)⁻¹ * mu ^ (k + 1) - (lam + s)⁻¹ * (mu ^ (k + 2) * (mu + s)⁻¹)`
`= (s * (lam + s)⁻¹) * (mu ^ (k + 1) * (mu + s)⁻¹)`, which is bounded above by
`mu ^ (k + 1) * (mu + s)⁻¹`. -/
private lemma top_resolvent_diff_eq_and_le (k : ℕ) {lam mu s : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hs : 0 < s) :
    (lam + s)⁻¹ * mu ^ (k + 1) - (lam + s)⁻¹ * (mu ^ (k + 2) * (mu + s)⁻¹) =
      (s * (lam + s)⁻¹) * (mu ^ (k + 1) * (mu + s)⁻¹) ∧
    (lam + s)⁻¹ * mu ^ (k + 1) - (lam + s)⁻¹ * (mu ^ (k + 2) * (mu + s)⁻¹) ≤
      mu ^ (k + 1) * (mu + s)⁻¹ := by
  have hls : 0 < lam + s := by linarith
  have hms : 0 < mu + s := by linarith
  have hid : (lam + s)⁻¹ * mu ^ (k + 1) - (lam + s)⁻¹ * (mu ^ (k + 2) * (mu + s)⁻¹) =
      (s * (lam + s)⁻¹) * (mu ^ (k + 1) * (mu + s)⁻¹) := by
    have h1 : mu ^ (k + 1) = (mu ^ (k + 1) * (mu + s)) * (mu + s)⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hms.ne', mul_one]
    conv_lhs => rw [h1]
    rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
    ring
  refine ⟨hid, hid.le.trans ?_⟩
  have hsl : s * (lam + s)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hls]
    linarith
  exact mul_le_of_le_one_left (by positivity) hsl

end BalakrishnanKernel

/-! ### Section 2: Finite-Dimensional Real Schatten Spectral Decomposition and Diagonal Convexity -/

section RealSpectralYoung

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
private lemma gauge_schatten_congr_real {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (h : p = q)
    (T : V →L[ℂ] V) :
    (OperatorIdealFamily.schatten ℂ p hp).gauge T =
      (OperatorIdealFamily.schatten ℂ q hq).gauge T := by
  subst h; rfl

/-- Finite-dimensional positive eigenbasis with real-exponent Schatten `r`-moment identity for
every `r ≥ 1`. -/
private lemma exists_finDim_pos_eigenbasis {P : V →L[ℂ] V} (hP : P.IsPositive) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
      (lam : Fin (Module.finrank ℂ V) → ℝ),
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, P (b i) = (lam i : ℂ) • b i) ∧
      ∀ (r : ℝ) (hr : 1 ≤ r),
        ((OperatorIdealFamily.schatten ℂ r hr).gauge P).toReal ^ r = ∑ i, lam i ^ r := by
  let b_onb : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V :=
    hP.isSymmetric.eigenvectorBasis rfl
  let lam : Fin (Module.finrank ℂ V) → ℝ :=
    hP.isSymmetric.eigenvalues rfl
  have hPb (i : Fin (Module.finrank ℂ V)) : P (b_onb i) = (lam i : ℂ) • b_onb i := by
    have h := hP.isSymmetric.apply_eigenvectorBasis rfl i
    simpa only [b_onb, lam, ContinuousLinearMap.coe_coe, RCLike.ofReal_eq_complex_ofReal] using h
  have hlam_nn (i : Fin (Module.finrank ℂ V)) : 0 ≤ lam i := by
    have hinner : ⟪b_onb i, P (b_onb i)⟫_ℂ = (lam i : ℂ) := by
      rw [hPb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b_onb.orthonormal.1 i]; simp
    have hre := hP.re_inner_nonneg_right (b_onb i)
    rwa [hinner, RCLike.re_eq_complex_re, Complex.ofReal_re] at hre
  refine ⟨b_onb, lam, hlam_nn, hPb, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let hb : HilbertBasis (Fin (Module.finrank ℂ V)) ℂ V := b_onb.toHilbertBasis
  have hhb (i : Fin (Module.finrank ℂ V)) : hb i = b_onb i :=
    OrthonormalBasis.coe_toHilbertBasis b_onb ▸ rfl
  have hnull : Tendsto (fun i : Fin (Module.finrank ℂ V) ↦ ‖P (hb i)‖) cofinite (𝓝 0) := by
    simp [Filter.cofinite_eq_bot]
  have hgauge := gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero r hr hb
    (fun i j hij ↦ by
      dsimp only
      rw [hhb i, hhb j, hPb i, hPb j, inner_smul_left, inner_smul_right, b_onb.orthonormal.2 hij,
        mul_zero, mul_zero]) hnull
  have hsum_enn : (∑' i : Fin (Module.finrank ℂ V), ‖P (hb i)‖ₑ ^ r) =
      ENNReal.ofReal (∑ i, lam i ^ r) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hlam_nn i) r]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ofReal_norm, hhb i, hPb i, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (hlam_nn i), b_onb.orthonormal.1 i, mul_one,
      ENNReal.ofReal_rpow_of_nonneg (hlam_nn i) hr0.le]
  have hnn : 0 ≤ ∑ i, lam i ^ r := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam_nn i) r
  rw [hgauge, hsum_enn, ENNReal.ofReal_rpow_of_nonneg hnn (one_div_nonneg.2 hr0.le),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
    one_div_mul_cancel hr0.ne', Real.rpow_one]

/-- Trace of any operator on finite-dimensional `V` equals its diagonal sum in any orthonormal
basis. -/
theorem operatorTrace_eq_sum_onb {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℂ V) (T : V →L[ℂ] V) :
    T.operatorTrace = ∑ i : κ, ⟪b i, T (b i)⟫_ℂ := by
  have htc : T ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge V V).finiteSubmodule := by
    rw [← OperatorIdealFamily.schatten_one]
    exact mem_schatten_of_finiteRank 1 le_rfl inferInstance
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc
    b.toHilbertBasis, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hi : b.toHilbertBasis i = b i := congrFun (OrthonormalBasis.coe_toHilbertBasis b) i
    rw [hi]

/-- Real-exponent diagonal convexity: for a positive operator `P : V →L[ℂ] V`, an orthonormal
basis `u` of `V`, and any `q ≥ 1`, `∑ i, (re ⟪u i, P (u i)⟫)^q ≤ ‖P‖_{S^q}^q`. -/
private lemma sum_re_inner_rpow_le_gauge_rpow {P : V →L[ℂ] V} (hP : P.IsPositive)
    {κ : Type*} [Fintype κ] (u : OrthonormalBasis κ ℂ V) {q : ℝ} (hq : 1 ≤ q) :
    ∑ i : κ, (⟪u i, P (u i)⟫_ℂ).re ^ q ≤
      ((OperatorIdealFamily.schatten ℂ q hq).gauge P).toReal ^ q := by
  obtain ⟨b, lam, hlam_nn, hPb, hspec⟩ := exists_finDim_pos_eigenbasis hP
  rw [hspec q hq]
  have hdiag (i : κ) : (⟪u i, P (u i)⟫_ℂ).re = ∑ a, ‖⟪b a, u i⟫_ℂ‖ ^ 2 * lam a := by
    have hparseval := b.toHilbertBasis.tsum_inner_mul_inner (u i) (P (u i))
    rw [tsum_fintype] at hparseval
    have hhb (a : Fin (Module.finrank ℂ V)) : b.toHilbertBasis a = b a :=
      congrFun (OrthonormalBasis.coe_toHilbertBasis b) a
    have hterm (a : Fin (Module.finrank ℂ V)) :
        ⟪u i, b a⟫_ℂ * ⟪b a, P (u i)⟫_ℂ = ((‖⟪b a, u i⟫_ℂ‖ ^ 2 * lam a : ℝ) : ℂ) := by
      have hs : ⟪b a, P (u i)⟫_ℂ = ⟪P (b a), u i⟫_ℂ := (hP.isSymmetric (b a) (u i)).symm
      have hc : ⟪u i, b a⟫_ℂ = conj ⟪b a, u i⟫_ℂ := (inner_conj_symm (u i) (b a)).symm
      rw [hs, hPb a, inner_smul_left, hc, Complex.conj_ofReal]
      have hsq : ⟪b a, u i⟫_ℂ * conj ⟪b a, u i⟫_ℂ = ((‖⟪b a, u i⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
      calc (starRingEnd ℂ) ⟪b a, u i⟫_ℂ * ((lam a : ℂ) * ⟪b a, u i⟫_ℂ)
          = (⟪b a, u i⟫_ℂ * conj ⟪b a, u i⟫_ℂ) * (lam a : ℂ) := by ring
        _ = ((‖⟪b a, u i⟫_ℂ‖ ^ 2 * lam a : ℝ) : ℂ) := by rw [hsq, Complex.ofReal_mul]
    simp_rw [hhb, hterm] at hparseval
    rw [← Complex.ofReal_sum] at hparseval
    exact (congrArg Complex.re hparseval).symm.trans (Complex.ofReal_re _)
  have hw_sum (i : κ) : ∑ a, ‖⟪b a, u i⟫_ℂ‖ ^ 2 = 1 := by
    simpa [u.orthonormal.1 i] using b.sum_sq_norm_inner_right (u i)
  have hjensen (i : κ) : (⟪u i, P (u i)⟫_ℂ).re ^ q ≤
      ∑ a, ‖⟪b a, u i⟫_ℂ‖ ^ 2 * lam a ^ q := by
    have hj := (convexOn_rpow hq).map_sum_le
      (t := Finset.univ) (w := fun a ↦ ‖⟪b a, u i⟫_ℂ‖ ^ 2) (p := lam)
      (fun a _ ↦ sq_nonneg _) (hw_sum i) (fun a _ ↦ hlam_nn a)
    simpa only [hdiag i, smul_eq_mul] using hj
  calc ∑ i : κ, (⟪u i, P (u i)⟫_ℂ).re ^ q
      ≤ ∑ i : κ, ∑ a, ‖⟪b a, u i⟫_ℂ‖ ^ 2 * lam a ^ q :=
        Finset.sum_le_sum fun i _ ↦ hjensen i
    _ = ∑ a, (∑ i : κ, ‖⟪b a, u i⟫_ℂ‖ ^ 2) * lam a ^ q := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ a, 1 * lam a ^ q := by
        refine Finset.sum_congr rfl fun a _ ↦ congrArg (· * lam a ^ q) ?_
        have hp := u.sum_sq_norm_inner_right (b a)
        rw [b.orthonormal.1 a, one_pow] at hp
        exact (Finset.sum_congr rfl fun i _ ↦ by rw [norm_inner_symm]).trans hp
    _ = ∑ a, lam a ^ q := by simp

/-- Real-exponent Hölder + diagonal convexity bound: if `(lam_i)` are nonnegative with
`∑ i, lam_i ^ q = N_A ^ q`, `P` is positive, and `q > 1`, then
`∑ i, lam_i ^ (q - 1) * re ⟪u i, P (u i)⟫ ≤ N_A ^ (q - 1) * ‖P‖_{S^q}`. -/
private lemma sum_rpow_sub_one_mul_diag_le {κ : Type*} [Fintype κ]
    (u : OrthonormalBasis κ ℂ V) {lam : κ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    {P : V →L[ℂ] V} (hP : P.IsPositive) {q N_A : ℝ} (hq : 1 < q) (hNA : 0 ≤ N_A)
    (hsum_lam : ∑ i : κ, lam i ^ q = N_A ^ q) :
    ∑ i : κ, lam i ^ (q - 1) * (⟪u i, P (u i)⟫_ℂ).re ≤
      N_A ^ (q - 1) * ((OperatorIdealFamily.schatten ℂ q hq.le).gauge P).toReal := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1_pos : 0 < q - 1 := sub_pos.2 hq
  have hpq : (q / (q - 1)).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hq1_pos).2 (by linarith), ?_⟩
    field_simp [hq_pos.ne', hq1_pos.ne']
    ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun i _ ↦ Real.rpow_nonneg (hlam i) (q - 1))
    (fun i _ ↦ by simpa [RCLike.re_eq_complex_re] using hP.re_inner_nonneg_right (u i))
  have hterm1 :
      (∑ i : κ, (lam i ^ (q - 1)) ^ (q / (q - 1))) ^ (1 / (q / (q - 1))) = N_A ^ (q - 1) := by
    have hexp (i : κ) : (lam i ^ (q - 1)) ^ (q / (q - 1)) = lam i ^ q := by
      rw [← Real.rpow_mul (hlam i), mul_div_cancel₀ _ hq1_pos.ne']
    simp_rw [hexp]
    rw [hsum_lam, ← Real.rpow_mul hNA]
    congr 1
    field_simp [hq_pos.ne', hq1_pos.ne']
  have hterm2 :
      (∑ i : κ, (⟪u i, P (u i)⟫_ℂ).re ^ q) ^ (1 / q) ≤
        ((OperatorIdealFamily.schatten ℂ q hq.le).gauge P).toReal := by
    have hconv := sum_re_inner_rpow_le_gauge_rpow hP u hq.le
    have hrp := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg
        (by simpa [RCLike.re_eq_complex_re] using hP.re_inner_nonneg_right (u i)) q)
      hconv (one_div_nonneg.2 hq_pos.le)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hq_pos.ne',
      Real.rpow_one] at hrp
  calc ∑ i : κ, lam i ^ (q - 1) * (⟪u i, P (u i)⟫_ℂ).re
      ≤ N_A ^ (q - 1) * (∑ i : κ, (⟪u i, P (u i)⟫_ℂ).re ^ q) ^ (1 / q) := by
          rwa [hterm1] at hholder
    _ ≤ N_A ^ (q - 1) * ((OperatorIdealFamily.schatten ℂ q hq.le).gauge P).toReal :=
          mul_le_mul_of_nonneg_left hterm2 (Real.rpow_nonneg hNA _)

end RealSpectralYoung

/-! ### Section 3: Deterministic Spectral Resolvent Cancellation and Young Inequality -/

section DeterministicResolventBound

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- Deterministic operator-trace expression appearing on the right-hand side of
`TauCeti.integral_resolvent_pow_trace_eq` at fixed `s > 0`. -/
def resolventRHS {ι : Type*} [Fintype ι] (x : ι → V →L[ℂ] V) (T : V →L[ℂ] V) (k : ℕ)
    (s : ℝ) : V →L[ℂ] V :=
  let A := (adjoint T).comp T
  let B := T.comp (adjoint T)
  (∑ r ∈ Finset.range (k + 1),
      ((A ^ (k - r)).comp
        (∑ j, ((adjoint (x j)).comp (B ^ (r + 1))).comp (x j))).comp (posResolvent A s)) +
    (((A ^ (k + 1)).comp (posResolvent A s)).comp
      (∑ j, (adjoint (x j)).comp (x j))) -
    ((posResolvent A s).comp
      (∑ j, ((adjoint (x j)).comp ((B ^ (k + 2)).comp (posResolvent B s))).comp (x j)))

theorem resolventRHS_def {ι : Type*} [Fintype ι] (x : ι → V →L[ℂ] V) (T : V →L[ℂ] V) (k : ℕ)
    (s : ℝ) :
    resolventRHS x T k s =
      let A := (adjoint T).comp T
      let B := T.comp (adjoint T)
      (∑ r ∈ Finset.range (k + 1),
          ((A ^ (k - r)).comp
            (∑ j, ((adjoint (x j)).comp (B ^ (r + 1))).comp (x j))).comp (posResolvent A s)) +
        (((A ^ (k + 1)).comp (posResolvent A s)).comp
          (∑ j, (adjoint (x j)).comp (x j))) -
        ((posResolvent A s).comp
          (∑ j, ((adjoint (x j)).comp ((B ^ (k + 2)).comp (posResolvent B s))).comp (x j))) :=
  (rfl)

omit [FiniteDimensional ℂ V] in
/-- Self-adjointness of `P ^ n` for a positive operator `P`. -/
theorem adjoint_pow_pos {P : V →L[ℂ] V} (hP : P.IsPositive) (n : ℕ) :
    adjoint (P ^ n) = P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.adjoint_id
  | succ n ih =>
    have hcomm : (P ^ n).comp P = P.comp (P ^ n) := by
      rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, Commute.pow_self P n]
    rw [pow_succ', ContinuousLinearMap.mul_def, adjoint_comp, ih, hP.isSelfAdjoint.adjoint_eq,
      hcomm]

/-- Joint continuity of `(g, s) ↦ posResolvent (f g) s` on `X ×ˢ Set.Ioi (0 : ℝ)` for a continuous
family `f : X → V →L[ℂ] V` of positive operators on a pseudometric space `X`. -/
theorem continuousOn_posResolvent_uncurry {X : Type*} [PseudoMetricSpace X]
    {f : X → V →L[ℂ] V} (hf_cont : Continuous f) (hf_pos : ∀ g, (f g).IsPositive) :
    ContinuousOn (fun z : X × ℝ ↦ posResolvent (f z.1) z.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  refine Metric.continuousOn_iff.2 fun ⟨g₀, s₀⟩ h₀ ε hε ↦ ?_
  have hs₀_pos : 0 < s₀ := h₀.2
  have hc0 : 0 < ((s₀ / 2) ^ 2)⁻¹ := by positivity
  set η : ℝ := ε / (2 * ((s₀ / 2) ^ 2)⁻¹)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ_g, hδg_pos, hfg_near⟩ :=
    Metric.continuousAt_iff.1 hf_cont.continuousAt (η / 2) (half_pos hη_pos)
  set δ : ℝ := min δ_g (min (s₀ / 2) (η / (2 * (‖ContinuousLinearMap.id ℂ V‖ + 1))))
  have hδ_pos : 0 < δ :=
    lt_min hδg_pos (lt_min (half_pos hs₀_pos) (by positivity))
  refine ⟨δ, hδ_pos, fun ⟨g, s⟩ hgs hdist ↦ ?_⟩
  have hs_pos : 0 < s := hgs.2
  have hprod_dist : dist (g, s) (g₀, s₀) = max (dist g g₀) (dist s s₀) := Prod.dist_eq
  have hdist_g : dist g g₀ < δ :=
    (le_max_left (dist g g₀) (dist s s₀)).trans_lt (hprod_dist ▸ hdist)
  have hdist_s : dist s s₀ < δ :=
    (le_max_right (dist g g₀) (dist s s₀)).trans_lt (hprod_dist ▸ hdist)
  have hs_ge : s₀ / 2 ≤ s := by
    have hd1 : dist s s₀ < s₀ / 2 :=
      hdist_s.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [Real.dist_eq] at hd1
    linarith [(abs_sub_lt_iff.1 hd1).2]
  have hres_diff : posResolvent (f g) s - posResolvent (f g₀) s₀ =
      -((posResolvent (f g) s).comp
          ((f g - f g₀) + ((s - s₀ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)).comp
          (posResolvent (f g₀) s₀) := by
    have hL := posResolvent_comp_left (hf_pos g) hs_pos
    have hR := posResolvent_comp_right (hf_pos g₀) hs₀_pos
    have hmid :
        (f g₀ + (s₀ : ℂ) • ContinuousLinearMap.id ℂ V) -
          (f g + (s : ℂ) • ContinuousLinearMap.id ℂ V) =
          -((f g - f g₀) + ((s - s₀ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V) := by
      ext u; simp [sub_smul]; abel
    calc posResolvent (f g) s - posResolvent (f g₀) s₀
        = ((posResolvent (f g) s).comp
            ((f g₀ + (s₀ : ℂ) • ContinuousLinearMap.id ℂ V) -
              (f g + (s : ℂ) • ContinuousLinearMap.id ℂ V))).comp
            (posResolvent (f g₀) s₀) := by
          rw [comp_sub, sub_comp, comp_assoc, hR, comp_id, hL, id_comp]
      _ = _ := by rw [hmid, comp_neg, neg_comp]
  rw [dist_eq_norm, hres_diff, norm_neg]
  have hfg_lt : ‖f g - f g₀‖ < η / 2 := by
    simpa [dist_eq_norm] using hfg_near (hdist_g.trans_le (min_le_left _ _))
  have hs_lt : |s - s₀| * ‖ContinuousLinearMap.id ℂ V‖ < η / 2 := by
    have h1 : |s - s₀| < η / (2 * (‖ContinuousLinearMap.id ℂ V‖ + 1)) := by
      simpa [Real.dist_eq] using
        hdist_s.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc |s - s₀| * ‖ContinuousLinearMap.id ℂ V‖
        ≤ |s - s₀| * (‖ContinuousLinearMap.id ℂ V‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ < (η / (2 * (‖ContinuousLinearMap.id ℂ V‖ + 1))) *
            (‖ContinuousLinearMap.id ℂ V‖ + 1) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
      _ = η / 2 := by
          have hpos : 0 < ‖ContinuousLinearMap.id ℂ V‖ + 1 := by positivity
          field_simp [hpos.ne']
  have hmid_lt : ‖(f g - f g₀) + ((s - s₀ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V‖ < η := by
    calc ‖(f g - f g₀) + ((s - s₀ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V‖
        ≤ ‖f g - f g₀‖ + ‖((s - s₀ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V‖ := norm_add_le _ _
      _ = ‖f g - f g₀‖ + |s - s₀| * ‖ContinuousLinearMap.id ℂ V‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ < η / 2 + η / 2 := add_lt_add hfg_lt hs_lt
      _ = η := add_halves η
  have hRA_prod : ‖posResolvent (f g) s‖ * ‖posResolvent (f g₀) s₀‖ ≤ ((s₀ / 2) ^ 2)⁻¹ := by
    calc ‖posResolvent (f g) s‖ * ‖posResolvent (f g₀) s₀‖
        ≤ s⁻¹ * s₀⁻¹ := mul_le_mul (norm_posResolvent_le (hf_pos g) hs_pos)
            (norm_posResolvent_le (hf_pos g₀) hs₀_pos) (norm_nonneg _) (by positivity)
      _ ≤ (s₀ / 2)⁻¹ * (s₀ / 2)⁻¹ := mul_le_mul
            (inv_anti₀ (half_pos hs₀_pos) hs_ge)
            (inv_anti₀ (half_pos hs₀_pos) (half_le_self hs₀_pos.le))
            (by positivity) (by positivity)
      _ = ((s₀ / 2) ^ 2)⁻¹ := by rw [sq, mul_inv]
  calc ‖((posResolvent (f g) s).comp
          ((f g - f g₀) + ((s - s₀ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V)).comp
          (posResolvent (f g₀) s₀)‖
      ≤ (‖posResolvent (f g) s‖ *
          ‖(f g - f g₀) + ((s - s₀ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V‖) *
          ‖posResolvent (f g₀) s₀‖ :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (norm_nonneg _))
    _ = (‖posResolvent (f g) s‖ * ‖posResolvent (f g₀) s₀‖) *
          ‖(f g - f g₀) + ((s - s₀ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ V‖ := by ring
    _ ≤ ((s₀ / 2) ^ 2)⁻¹ * η :=
        mul_le_mul hRA_prod hmid_lt.le (norm_nonneg _) hc0.le
    _ = ε / 2 := by dsimp only [η]; field_simp [hc0.ne']
    _ < ε := half_lt_self hε

omit [CompleteSpace V] [FiniteDimensional ℂ V] in
/-- Eigenvalue action of `P ^ n` on an eigenvector `P u = (lam : ℂ) • u`. -/
private lemma pow_apply_eigen {P : V →L[ℂ] V} {lam : ℝ} {u : V}
    (hu : P u = (lam : ℂ) • u) (n : ℕ) :
    (P ^ n) u = ((lam ^ n : ℝ) : ℂ) • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, map_smul, hu, smul_smul,
      ← Complex.ofReal_mul, mul_comm, pow_succ']

/-- Spectral expansion of `re (resolventRHS x T k s).operatorTrace` in orthonormal eigenbases
`(bA, lamA)` of `A = T† T` and `(bB, lamB)` of `B = T T†` at `s > 0`, together with the exact
nonnegative pointwise bound after combining the `r = k` term with the negative resolvent term. -/
private lemma re_operatorTrace_resolventRHS_eq_and_le {ι : Type*} [Fintype ι]
    (x : ι → V →L[ℂ] V) (T : V →L[ℂ] V) (k : ℕ) {s : ℝ} (hs : 0 < s)
    {κ : Type*} [Fintype κ]
    (bA bB : OrthonormalBasis κ ℂ V) {lamA lamB : κ → ℝ}
    (hlamA : ∀ a, 0 ≤ lamA a) (hlamB : ∀ b, 0 ≤ lamB b)
    (hAb : ∀ a, ((adjoint T).comp T) (bA a) = (lamA a : ℂ) • bA a)
    (hBb : ∀ b, (T.comp (adjoint T)) (bB b) = (lamB b : ℂ) • bB b) :
    let W : κ → κ → ℝ := fun a b ↦ ∑ j : ι, ‖⟪bB b, x j (bA a)⟫_ℂ‖ ^ 2
    0 ≤ (resolventRHS x T k s).operatorTrace.re ∧
    (resolventRHS x T k s).operatorTrace.re ≤
      (∑ r ∈ Finset.range k,
        ∑ a : κ, ∑ b : κ, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b) +
      (∑ a : κ, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b : κ, W a b) +
      (∑ b : κ, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * ∑ a : κ, W a b) := by
  intro W
  set A : V →L[ℂ] V := (adjoint T).comp T
  set B : V →L[ℂ] V := T.comp (adjoint T)
  have hA_pos : A.IsPositive := isPositive_adjoint_comp_self T
  have hB_pos : B.IsPositive := by
    simp [B]
  have hRA_adj : adjoint (posResolvent A s) = posResolvent A s := adjoint_posResolvent hA_pos hs
  have hRB_adj : adjoint (posResolvent B s) = posResolvent B s := adjoint_posResolvent hB_pos hs
  have hRA_eigen (a : κ) : posResolvent A s (bA a) = (((lamA a + s)⁻¹ : ℝ) : ℂ) • bA a :=
    posResolvent_apply_eigen hA_pos hs (hlamA a) (hAb a)
  have hRB_eigen (b : κ) : posResolvent B s (bB b) = (((lamB b + s)⁻¹ : ℝ) : ℂ) • bB b :=
    posResolvent_apply_eigen hB_pos hs (hlamB b) (hBb b)
  -- Quadratic form of `∑ j, x_j† M x_j` in basis `bB` when `M† = M` is diagonal on `bB`.
  have hquad_B (M : V →L[ℂ] V) (hM_adj : adjoint M = M) (m : κ → ℝ)
      (hMb : ∀ b, M (bB b) = (m b : ℂ) • bB b) (u : V) :
      (⟪u, (∑ j : ι, ((adjoint (x j)).comp M).comp (x j)) u⟫_ℂ).re =
        ∑ b : κ, m b * ∑ j : ι, ‖⟪bB b, x j u⟫_ℂ‖ ^ 2 := by
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    trans ∑ j : ι, ∑ b : κ, m b * ‖⟪bB b, x j u⟫_ℂ‖ ^ 2
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [comp_apply, comp_apply, adjoint_inner_right]
      have hp := bB.toHilbertBasis.tsum_inner_mul_inner (x j u) (M (x j u))
      rw [tsum_fintype] at hp
      have hhb (b : κ) : bB.toHilbertBasis b = bB b :=
        congrFun (OrthonormalBasis.coe_toHilbertBasis bB) b
      have hterm (b : κ) :
          ⟪x j u, bB b⟫_ℂ * ⟪bB b, M (x j u)⟫_ℂ = ((m b * ‖⟪bB b, x j u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        have hc : ⟪x j u, bB b⟫_ℂ = conj ⟪bB b, x j u⟫_ℂ := (inner_conj_symm (x j u) (bB b)).symm
        rw [← adjoint_inner_left, hM_adj, hMb b, inner_smul_left, hc, Complex.conj_ofReal]
        have hsq : ⟪bB b, x j u⟫_ℂ * conj ⟪bB b, x j u⟫_ℂ = ((‖⟪bB b, x j u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
        calc (starRingEnd ℂ) ⟪bB b, x j u⟫_ℂ * ((m b : ℂ) * ⟪bB b, x j u⟫_ℂ)
            = (m b : ℂ) * (⟪bB b, x j u⟫_ℂ * conj ⟪bB b, x j u⟫_ℂ) := by ring
          _ = ((m b * ‖⟪bB b, x j u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hsq, Complex.ofReal_mul]
      simp_rw [hhb, hterm] at hp
      rw [← Complex.ofReal_sum] at hp
      exact (congrArg Complex.re hp).symm.trans (Complex.ofReal_re _)
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
  -- Helper: Parseval identity for `∑ b, W a b = re ⟪bA a, (∑ j, x_j† x_j) (bA a)⟫`.
  have hsum_W_B (a : κ) :
      (⟪bA a, (∑ j : ι, (adjoint (x j)).comp (x j)) (bA a)⟫_ℂ).re = ∑ b : κ, W a b := by
    have h := hquad_B (ContinuousLinearMap.id ℂ V) ContinuousLinearMap.adjoint_id (fun _ ↦ 1)
      (fun b ↦ by simp) (bA a)
    simpa [W, comp_id] using h
  -- Evaluate each trace piece in basis `bA`.
  have htr_r (r : ℕ) :
      ((((A ^ (k - r)).comp
        (∑ j, ((adjoint (x j)).comp (B ^ (r + 1))).comp (x j))).comp
          (posResolvent A s)).operatorTrace).re =
        ∑ a : κ, ∑ b : κ, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b := by
    rw [operatorTrace_eq_sum_onb bA, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [comp_apply, comp_apply, hRA_eigen a, map_smul, map_smul, inner_smul_right,
      ← adjoint_inner_left, adjoint_pow_pos hA_pos, pow_apply_eigen (hAb a), inner_smul_left,
      Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
      hquad_B (B ^ (r + 1)) (adjoint_pow_pos hB_pos _) (fun b ↦ lamB b ^ (r + 1))
        (fun b ↦ pow_apply_eigen (hBb b) (r + 1)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [W]; ring
  have htr_bdy :
      (((((A ^ (k + 1)).comp (posResolvent A s)).comp
        (∑ j, (adjoint (x j)).comp (x j)))).operatorTrace).re =
        ∑ a : κ, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b : κ, W a b := by
    rw [operatorTrace_eq_sum_onb bA, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [comp_apply, ← adjoint_inner_left, adjoint_comp, hRA_adj,
      adjoint_pow_pos hA_pos, comp_apply, pow_apply_eigen (hAb a), map_smul, hRA_eigen a,
      smul_smul, ← Complex.ofReal_mul, inner_smul_left, Complex.conj_ofReal,
      Complex.re_ofReal_mul, hsum_W_B a]
  have htr_neg :
      (((posResolvent A s).comp
        (∑ j, ((adjoint (x j)).comp ((B ^ (k + 2)).comp (posResolvent B s))).comp
          (x j))).operatorTrace).re =
        ∑ a : κ, ∑ b : κ, (lamA a + s)⁻¹ * (lamB b ^ (k + 2) * (lamB b + s)⁻¹) * W a b := by
    have hMB_adj : adjoint ((B ^ (k + 2)).comp (posResolvent B s)) =
        (B ^ (k + 2)).comp (posResolvent B s) := by
      rw [adjoint_comp, hRB_adj, adjoint_pow_pos hB_pos, posResolvent_comm_pow hB_pos hs]
    have hMB_eigen (b : κ) :
        ((B ^ (k + 2)).comp (posResolvent B s)) (bB b) =
          ((lamB b ^ (k + 2) * (lamB b + s)⁻¹ : ℝ) : ℂ) • bB b := by
      rw [comp_apply, hRB_eigen b, map_smul, pow_apply_eigen (hBb b), smul_smul,
        ← Complex.ofReal_mul, mul_comm]
    rw [operatorTrace_eq_sum_onb bA, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [comp_apply, ← adjoint_inner_left, hRA_adj, hRA_eigen a, inner_smul_left,
      Complex.conj_ofReal, Complex.re_ofReal_mul,
      hquad_B _ hMB_adj _ hMB_eigen, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [W]; ring
  -- Combine linearity of operatorTrace on finite-dimensional V.
  have hlin (P₁ P₂ : V →L[ℂ] V) :
      (P₁ + P₂).operatorTrace = P₁.operatorTrace + P₂.operatorTrace ∧
      (P₁ - P₂).operatorTrace = P₁.operatorTrace - P₂.operatorTrace := by
    simp [operatorTrace_eq_sum_onb bA, inner_add_right, inner_sub_right,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsum_tr (n : ℕ) (f : ℕ → V →L[ℂ] V) :
      (∑ r ∈ Finset.range n, f r).operatorTrace = ∑ r ∈ Finset.range n, (f r).operatorTrace := by
    induction n with
    | zero => simp [operatorTrace_eq_sum_onb bA]
    | succ n ih => rw [Finset.sum_range_succ, (hlin _ _).1, ih, Finset.sum_range_succ]
  have hRHS_re :
      (resolventRHS x T k s).operatorTrace.re =
        (∑ r ∈ Finset.range k,
          ∑ a : κ, ∑ b : κ, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b) +
        (∑ a : κ, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b : κ, W a b) +
        (∑ a : κ, ∑ b : κ,
          ((lamA a + s)⁻¹ * lamB b ^ (k + 1) -
            (lamA a + s)⁻¹ * (lamB b ^ (k + 2) * (lamB b + s)⁻¹)) * W a b) := by
    dsimp only [resolventRHS]
    rw [(hlin _ _).2, (hlin _ _).1, hsum_tr, Finset.sum_range_succ, Complex.sub_re,
      Complex.add_re, Complex.add_re, Complex.re_sum]
    change (∑ r ∈ Finset.range k,
        ((((A ^ (k - r)).comp
          (∑ j, ((adjoint (x j)).comp (B ^ (r + 1))).comp (x j))).comp
            (posResolvent A s)).operatorTrace).re +
      ((((A ^ (k - k)).comp
          (∑ j, ((adjoint (x j)).comp (B ^ (k + 1))).comp (x j))).comp
            (posResolvent A s)).operatorTrace).re) +
      (((((A ^ (k + 1)).comp (posResolvent A s)).comp
        (∑ j, (adjoint (x j)).comp (x j)))).operatorTrace).re -
      (((posResolvent A s).comp
        (∑ j, ((adjoint (x j)).comp ((B ^ (k + 2)).comp (posResolvent B s))).comp
          (x j))).operatorTrace).re = _
    simp_rw [htr_r, Nat.sub_self, pow_zero, one_mul, htr_bdy, htr_neg]
    have hcomb_top :
        (∑ a : κ, ∑ b : κ, (lamA a + s)⁻¹ * lamB b ^ (k + 1) * W a b) -
          (∑ a : κ, ∑ b : κ, (lamA a + s)⁻¹ * (lamB b ^ (k + 2) * (lamB b + s)⁻¹) * W a b) =
        ∑ a : κ, ∑ b : κ,
          ((lamA a + s)⁻¹ * lamB b ^ (k + 1) -
            (lamA a + s)⁻¹ * (lamB b ^ (k + 2) * (lamB b + s)⁻¹)) * W a b := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    linarith
  have hW_nn (a b : κ) : 0 ≤ W a b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hRHS_re]
  refine ⟨?_, ?_⟩
  · refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hlamA a) _)
          (inv_nonneg.2 (by linarith [hlamA a]))) (pow_nonneg (hlamB b) _)) (hW_nn a b)
    · exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (pow_nonneg (hlamA a) _)
        (inv_nonneg.2 (by linarith [hlamA a]))) (Finset.sum_nonneg fun b _ ↦ hW_nn a b)
    · refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg ?_ (hW_nn a b)
      rw [(top_resolvent_diff_eq_and_le k (hlamA a) (hlamB b) hs).1]
      exact mul_nonneg (mul_nonneg hs.le (inv_nonneg.2 (by linarith [hlamA a])))
        (mul_nonneg (pow_nonneg (hlamB b) _) (inv_nonneg.2 (by linarith [hlamB b])))
  · refine add_le_add_right ?_ _
    calc ∑ a : κ, ∑ b : κ,
            ((lamA a + s)⁻¹ * lamB b ^ (k + 1) -
              (lamA a + s)⁻¹ * (lamB b ^ (k + 2) * (lamB b + s)⁻¹)) * W a b
        ≤ ∑ a : κ, ∑ b : κ, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * W a b :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_right (top_resolvent_diff_eq_and_le k (hlamA a) (hlamB b) hs).2
              (hW_nn a b)
      _ = ∑ b : κ, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * ∑ a : κ, W a b := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Deterministic Balakrishnan–Young trace inequality:**
for `α ∈ (0, 1)`, `k : ℕ`, `p = 2 * ((k : ℝ) + 1 + α)`, and any `T : V →L[ℂ] V`,
integrating `s ^ (α - 1) * re tr(resolventRHS x T k s)` over `s ∈ (0, ∞)` and multiplying by
`(balakrishnanConst α)⁻¹` is integrable and bounded above by
`((k : ℝ) + 2) * ‖T‖_{S^p}^{p - 2} * max(‖colSquare x‖_{S^p}, ‖rowSquare x‖_{S^p})^2`. -/
theorem integrableOn_and_integral_resolventRHS_le {ι : Type*} [Fintype ι]
    (x : ι → V →L[ℂ] V) (T : V →L[ℂ] V) (k : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let p : ℝ := 2 * ((k : ℝ) + 1 + α)
    let hp1 : 1 ≤ p := by
      have : 0 < α := hα.1
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    let M : ℝ := max ((OperatorIdealFamily.schatten ℂ p hp1).gauge (colSquare x)).toReal
      ((OperatorIdealFamily.schatten ℂ p hp1).gauge (rowSquare x)).toReal
    (∀ s : ℝ, 0 < s → 0 ≤ (resolventRHS x T k s).operatorTrace.re) ∧
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) * (resolventRHS x T k s).operatorTrace.re)
      (Set.Ioi (0 : ℝ)) ∧
    (balakrishnanConst α)⁻¹ *
        (∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) * (resolventRHS x T k s).operatorTrace.re) ≤
      ((k : ℝ) + 2) *
        ((OperatorIdealFamily.schatten ℂ p hp1).gauge T).toReal ^ (p - 2) * M ^ 2 := by
  intro p hp1 M
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set q : ℝ := (k : ℝ) + 1 + α
  have hq_gt1 : 1 < q := by dsimp [q]; linarith
  have hp_eq : p = 2 * q := rfl
  have hp_ge2 : 2 ≤ p := by dsimp [p, q]; linarith
  have hq_eq_p2 : q = p / 2 := by dsimp [p, q]; ring
  set A : V →L[ℂ] V := (adjoint T).comp T
  set B : V →L[ℂ] V := T.comp (adjoint T)
  set C2 : V →L[ℂ] V := ∑ j : ι, (adjoint (x j)).comp (x j)
  set R2 : V →L[ℂ] V := ∑ j : ι, (x j).comp (adjoint (x j))
  have hA_pos : A.IsPositive := isPositive_adjoint_comp_self T
  have hB_pos : B.IsPositive := by
    simp [B]
  have hC2_pos : C2.IsPositive :=
    nonneg_iff_isPositive.1 (Finset.sum_nonneg fun j _ ↦
      nonneg_iff_isPositive.2 (isPositive_adjoint_comp_self (x j)))
  have hR2_pos : R2.IsPositive :=
    nonneg_iff_isPositive.1 (Finset.sum_nonneg fun j _ ↦
      nonneg_iff_isPositive.2 (by simp))
  obtain ⟨bA, lamA, hlamA, hAb, hspecA⟩ := exists_finDim_pos_eigenbasis hA_pos
  obtain ⟨bB, lamB, hlamB, hBb, hspecB⟩ := exists_finDim_pos_eigenbasis hB_pos
  set NT : ℝ := ((OperatorIdealFamily.schatten ℂ p hp1).gauge T).toReal
  have hNT_nn : 0 ≤ NT := ENNReal.toReal_nonneg
  have hA_gauge : ((OperatorIdealFamily.schatten ℂ q hq_gt1.le).gauge A).toReal = NT ^ 2 := by
    rw [gauge_schatten_adjoint_comp_self q hq_gt1.le T, ENNReal.toReal_pow]
  have hB_gauge : ((OperatorIdealFamily.schatten ℂ q hq_gt1.le).gauge B).toReal = NT ^ 2 := by
    have h := gauge_schatten_adjoint_comp_self q hq_gt1.le (adjoint T)
    rw [adjoint_adjoint] at h
    rw [h, gauge_schatten_adjoint, ENNReal.toReal_pow]
  have hC2_gauge : ((OperatorIdealFamily.schatten ℂ q hq_gt1.le).gauge C2).toReal ≤ M ^ 2 := by
    have hc := gauge_schatten_colSquare_sq hp_ge2 x
    rw [gauge_schatten_congr_real hq_gt1.le (by linarith) hq_eq_p2, ← hc, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_left _ _) 2
  have hR2_gauge : ((OperatorIdealFamily.schatten ℂ q hq_gt1.le).gauge R2).toReal ≤ M ^ 2 := by
    have hr := gauge_schatten_rowSquare_sq hp_ge2 x
    rw [gauge_schatten_congr_real hq_gt1.le (by linarith) hq_eq_p2, ← hr, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (le_max_right _ _) 2
  have hsum_lamA : ∑ a, lamA a ^ q = (NT ^ 2) ^ q := by
    rw [← hspecA q hq_gt1.le, hA_gauge]
  have hsum_lamB : ∑ b, lamB b ^ q = (NT ^ 2) ^ q := by
    rw [← hspecB q hq_gt1.le, hB_gauge]
  have hNT_exp : (NT ^ 2) ^ (q - 1) = NT ^ (p - 2) := by
    rw [← Real.rpow_natCast NT 2, ← Real.rpow_mul hNT_nn, Nat.cast_ofNat]
    congr 1; dsimp [p, q]; ring
  let W : Fin (Module.finrank ℂ V) → Fin (Module.finrank ℂ V) → ℝ :=
    fun a b ↦ ∑ j : ι, ‖⟪bB b, x j (bA a)⟫_ℂ‖ ^ 2
  have hW_nn (a b) : 0 ≤ W a b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hW_sum_B (a) : ∑ b, W a b = (⟪bA a, C2 (bA a)⟫_ℂ).re := by
    dsimp only [W, C2]
    rw [Finset.sum_comm]
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bB.sum_sq_norm_inner_right (x j (bA a)), comp_apply, adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hW_sum_A (b) : ∑ a, W a b = (⟪bB b, R2 (bB b)⟫_ℂ).re := by
    dsimp only [W, R2]
    rw [Finset.sum_comm]
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp := bA.sum_sq_norm_inner_right (adjoint (x j) (bB b))
    have hcongr : ∑ a, ‖⟪bB b, x j (bA a)⟫_ℂ‖ ^ 2 = ∑ a, ‖⟪bA a, adjoint (x j) (bB b)⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [adjoint_inner_right, norm_inner_symm]
    rw [hcongr, hp, comp_apply, ← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have hcol_bound :
      ∑ a, lamA a ^ ((k : ℝ) + α) * (∑ b, W a b) ≤ NT ^ (p - 2) * M ^ 2 := by
    have hq1 : (k : ℝ) + α = q - 1 := by dsimp [q]; ring
    simp_rw [hq1, hW_sum_B]
    calc ∑ a, lamA a ^ (q - 1) * (⟪bA a, C2 (bA a)⟫_ℂ).re
        ≤ (NT ^ 2) ^ (q - 1) * ((OperatorIdealFamily.schatten ℂ q hq_gt1.le).gauge C2).toReal :=
          sum_rpow_sub_one_mul_diag_le bA hlamA hC2_pos hq_gt1 (sq_nonneg NT) hsum_lamA
      _ ≤ NT ^ (p - 2) * M ^ 2 := by
          rw [hNT_exp]
          exact mul_le_mul_of_nonneg_left hC2_gauge (Real.rpow_nonneg hNT_nn _)
  have hrow_bound :
      ∑ b, lamB b ^ ((k : ℝ) + α) * (∑ a, W a b) ≤ NT ^ (p - 2) * M ^ 2 := by
    have hq1 : (k : ℝ) + α = q - 1 := by dsimp [q]; ring
    simp_rw [hq1, hW_sum_A]
    calc ∑ b, lamB b ^ (q - 1) * (⟪bB b, R2 (bB b)⟫_ℂ).re
        ≤ (NT ^ 2) ^ (q - 1) * ((OperatorIdealFamily.schatten ℂ q hq_gt1.le).gauge R2).toReal :=
          sum_rpow_sub_one_mul_diag_le bB hlamB hR2_pos hq_gt1 (sq_nonneg NT) hsum_lamB
      _ ≤ NT ^ (p - 2) * M ^ 2 := by
          rw [hNT_exp]
          exact mul_le_mul_of_nonneg_left hR2_gauge (Real.rpow_nonneg hNT_nn _)
  -- Define the dominating scalar function `G(s)` on `(0, ∞)`.
  let G (s : ℝ) : ℝ :=
    s ^ (α - 1) *
      ((∑ r ∈ Finset.range k,
          ∑ a, ∑ b, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b) +
        (∑ a, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b, W a b) +
        (∑ b, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * ∑ a, W a b))
  have hpt_spec (s : ℝ) (hs : 0 < s) :=
    re_operatorTrace_resolventRHS_eq_and_le x T k hs bA bB hlamA hlamB hAb hBb
  -- Prove `IntegrableOn G (Ioi 0)` and compute `(balakrishnanConst α)⁻¹ * ∫_{s > 0} G(s) ds`.
  have hint_r (r : ℕ) (hr : r ∈ Finset.range k) :
      IntegrableOn (fun s : ℝ ↦
        s ^ (α - 1) * ∑ a, ∑ b, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b)
        (Ioi 0) ∧
      (balakrishnanConst α)⁻¹ *
        (∫ s in Ioi (0 : ℝ),
          s ^ (α - 1) *
            ∑ a, ∑ b, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b) =
        ∑ a, ∑ b, lamA a ^ (((k - 1 - r : ℕ) : ℝ) + α) * lamB b ^ (r + 1) * W a b := by
    have hr_lt : r < k := Finset.mem_range.1 hr
    have hkr : k - r = (k - 1 - r) + 1 := by omega
    have hrew (s : ℝ) :
        s ^ (α - 1) * ∑ a, ∑ b, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b =
          ∑ a, ∑ b, (lamB b ^ (r + 1) * W a b) *
            (s ^ (α - 1) * (lamA a ^ ((k - 1 - r) + 1) * (lamA a + s)⁻¹)) := by
      rw [hkr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hrew]
    have hint_ab (a b) :
        IntegrableOn (fun s : ℝ ↦
          (lamB b ^ (r + 1) * W a b) *
            (s ^ (α - 1) * (lamA a ^ ((k - 1 - r) + 1) * (lamA a + s)⁻¹))) (Ioi 0) :=
      (integrableOn_shifted_resolvent_Ioi hα (k - 1 - r) (hlamA a)).const_mul _
    refine ⟨integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b, ?_⟩
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint_ab a b,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hint_ab a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul,
      show (balakrishnanConst α)⁻¹ *
          ((lamB b ^ (r + 1) * W a b) *
            ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (lamA a ^ ((k - 1 - r) + 1) * (lamA a + s)⁻¹)) =
        ((balakrishnanConst α)⁻¹ *
          ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (lamA a ^ ((k - 1 - r) + 1) * (lamA a + s)⁻¹)) *
          (lamB b ^ (r + 1) * W a b) by ring,
      ← rpow_add_eq_inv_balakrishnanConst_mul_integral hα (k - 1 - r) (hlamA a)]
    ring
  have hint_bdyA :
      IntegrableOn (fun s : ℝ ↦
        s ^ (α - 1) * ∑ a, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b, W a b) (Ioi 0) ∧
      (balakrishnanConst α)⁻¹ *
        (∫ s in Ioi (0 : ℝ),
          s ^ (α - 1) * ∑ a, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b, W a b) =
        ∑ a, lamA a ^ ((k : ℝ) + α) * ∑ b, W a b := by
    have hrew (s : ℝ) :
        s ^ (α - 1) * ∑ a, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b, W a b =
          ∑ a, (∑ b, W a b) * (s ^ (α - 1) * (lamA a ^ (k + 1) * (lamA a + s)⁻¹)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hrew]
    have hint_a (a) :
        IntegrableOn (fun s : ℝ ↦
          (∑ b, W a b) * (s ^ (α - 1) * (lamA a ^ (k + 1) * (lamA a + s)⁻¹))) (Ioi 0) :=
      (integrableOn_shifted_resolvent_Ioi hα k (hlamA a)).const_mul _
    refine ⟨integrable_finsetSum _ fun a _ ↦ hint_a a, ?_⟩
    rw [integral_finsetSum _ fun a _ ↦ hint_a a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul,
      show (balakrishnanConst α)⁻¹ *
          ((∑ b, W a b) * ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (lamA a ^ (k + 1) * (lamA a + s)⁻¹)) =
        ((balakrishnanConst α)⁻¹ *
          ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (lamA a ^ (k + 1) * (lamA a + s)⁻¹)) * (∑ b, W a b) by
        ring,
      ← rpow_add_eq_inv_balakrishnanConst_mul_integral hα k (hlamA a)]
  have hint_topB :
      IntegrableOn (fun s : ℝ ↦
        s ^ (α - 1) * ∑ b, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * ∑ a, W a b) (Ioi 0) ∧
      (balakrishnanConst α)⁻¹ *
        (∫ s in Ioi (0 : ℝ),
          s ^ (α - 1) * ∑ b, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * ∑ a, W a b) =
        ∑ b, lamB b ^ ((k : ℝ) + α) * ∑ a, W a b := by
    have hrew (s : ℝ) :
        s ^ (α - 1) * ∑ b, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * ∑ a, W a b =
          ∑ b, (∑ a, W a b) * (s ^ (α - 1) * (lamB b ^ (k + 1) * (lamB b + s)⁻¹)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hrew]
    have hint_b (b) :
        IntegrableOn (fun s : ℝ ↦
          (∑ a, W a b) * (s ^ (α - 1) * (lamB b ^ (k + 1) * (lamB b + s)⁻¹))) (Ioi 0) :=
      (integrableOn_shifted_resolvent_Ioi hα k (hlamB b)).const_mul _
    refine ⟨integrable_finsetSum _ fun b _ ↦ hint_b b, ?_⟩
    rw [integral_finsetSum _ fun b _ ↦ hint_b b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul,
      show (balakrishnanConst α)⁻¹ *
          ((∑ a, W a b) * ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (lamB b ^ (k + 1) * (lamB b + s)⁻¹)) =
        ((balakrishnanConst α)⁻¹ *
          ∫ s in Ioi (0 : ℝ), s ^ (α - 1) * (lamB b ^ (k + 1) * (lamB b + s)⁻¹)) * (∑ a, W a b) by
        ring,
      ← rpow_add_eq_inv_balakrishnanConst_mul_integral hα k (hlamB b)]
  have hG_eq (s : ℝ) :
      G s =
        (∑ r ∈ Finset.range k,
          s ^ (α - 1) *
            ∑ a, ∑ b, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b) +
        (s ^ (α - 1) * ∑ a, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b, W a b) +
        (s ^ (α - 1) * ∑ b, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * ∑ a, W a b) := by
    dsimp only [G]
    rw [mul_add, mul_add, Finset.mul_sum]
  have hG_int : IntegrableOn G (Ioi 0) := by
    have hG_fun : G = fun s ↦
        (∑ r ∈ Finset.range k,
          s ^ (α - 1) *
            ∑ a, ∑ b, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b) +
        (s ^ (α - 1) * ∑ a, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b, W a b) +
        (s ^ (α - 1) * ∑ b, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * ∑ a, W a b) :=
      funext hG_eq
    rw [hG_fun]
    exact ((integrable_finsetSum _ fun r hr ↦ (hint_r r hr).1).add hint_bdyA.1).add hint_topB.1
  -- Continuity of `s ↦ s^(α-1) * re tr(resolventRHS x T k s)` on `Ioi 0` gives AE measurability.
  have hRHS_contOn : ContinuousOn
      (fun s : ℝ ↦ s ^ (α - 1) * (resolventRHS x T k s).operatorTrace.re) (Set.Ioi (0 : ℝ)) := by
    have hres_cont {P : V →L[ℂ] V} (hP : P.IsPositive) :
        ContinuousOn (fun s : ℝ ↦ posResolvent P s) (Set.Ioi (0 : ℝ)) := by
      have hu := continuousOn_posResolvent_uncurry (f := fun _ : ℝ ↦ P)
        continuous_const (fun _ ↦ hP)
      exact hu.comp ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
        fun s hs ↦ ⟨trivial, hs⟩
    have hRA_cont : ContinuousOn (fun s : ℝ ↦ posResolvent A s) (Set.Ioi (0 : ℝ)) :=
      hres_cont hA_pos
    have hRB_cont : ContinuousOn (fun s : ℝ ↦ posResolvent B s) (Set.Ioi (0 : ℝ)) :=
      hres_cont hB_pos
    have hcomp := (ContinuousLinearMap.compL ℂ V V V).continuous₂
    have htr_cont : Continuous (fun P : V →L[ℂ] V ↦ P.operatorTrace.re) := by
      simp_rw [operatorTrace_eq_sum_onb bA, Complex.re_sum]
      refine continuous_finsetSum _ fun a _ ↦ Complex.continuous_re.comp ?_
      exact (innerSL ℂ (bA a)).continuous.comp ((ContinuousLinearMap.apply ℂ V (bA a)).continuous)
    have hRHS_op_cont : ContinuousOn (fun s : ℝ ↦ resolventRHS x T k s) (Set.Ioi (0 : ℝ)) := by
      dsimp only [resolventRHS]
      have hc1 : ContinuousOn (fun s : ℝ ↦ ∑ r ∈ Finset.range (k + 1),
          ((A ^ (k - r)).comp
            (∑ j, ((adjoint (x j)).comp (B ^ (r + 1))).comp (x j))).comp (posResolvent A s))
          (Set.Ioi (0 : ℝ)) :=
        continuousOn_finsetSum _ fun r _ ↦
          hcomp.comp_continuousOn (continuousOn_const.prodMk hRA_cont)
      have hc2 : ContinuousOn (fun s : ℝ ↦
          (((A ^ (k + 1)).comp (posResolvent A s)).comp (∑ j, (adjoint (x j)).comp (x j))))
          (Set.Ioi (0 : ℝ)) :=
        hcomp.comp_continuousOn
          ((hcomp.comp_continuousOn (continuousOn_const.prodMk hRA_cont)).prodMk
            continuousOn_const)
      have hc3 : ContinuousOn (fun s : ℝ ↦
          (posResolvent A s).comp
            (∑ j, ((adjoint (x j)).comp ((B ^ (k + 2)).comp (posResolvent B s))).comp (x j)))
          (Set.Ioi (0 : ℝ)) :=
        hcomp.comp_continuousOn (hRA_cont.prodMk (continuousOn_finsetSum _ fun j _ ↦
          hcomp.comp_continuousOn ((hcomp.comp_continuousOn (continuousOn_const.prodMk
            (hcomp.comp_continuousOn (continuousOn_const.prodMk hRB_cont)))).prodMk
            continuousOn_const)))
      exact (hc1.add hc2).sub hc3
    exact (ContinuousOn.rpow_const continuousOn_id fun s (hs : 0 < s) ↦ Or.inl hs.ne').mul
      (htr_cont.comp_continuousOn hRHS_op_cont)
  have hRHS_int : IntegrableOn
      (fun s : ℝ ↦ s ^ (α - 1) * (resolventRHS x T k s).operatorTrace.re) (Set.Ioi (0 : ℝ)) := by
    refine hG_int.mono' (hRHS_contOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have h0 := (hpt_spec s hs).1
    have hle := (hpt_spec s hs).2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) h0)]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hs.le _)
  refine ⟨fun s hs ↦ (hpt_spec s hs).1, hRHS_int, ?_⟩
  have hmono_int :
      ∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) * (resolventRHS x T k s).operatorTrace.re ≤
        ∫ s in Set.Ioi (0 : ℝ), G s :=
    setIntegral_mono_on hRHS_int hG_int measurableSet_Ioi fun s hs ↦
      mul_le_mul_of_nonneg_left (hpt_spec s hs).2 (Real.rpow_nonneg hs.le _)
  have hc_inv_nn : 0 ≤ (balakrishnanConst α)⁻¹ :=
    inv_nonneg.2 (balakrishnanConst_pos hα).le
  have hG_val :
      (balakrishnanConst α)⁻¹ * (∫ s in Set.Ioi (0 : ℝ), G s) =
        (∑ r ∈ Finset.range k,
          ∑ a, ∑ b, lamA a ^ (((k - 1 - r : ℕ) : ℝ) + α) * lamB b ^ (r + 1) * W a b) +
        (∑ a, lamA a ^ ((k : ℝ) + α) * ∑ b, W a b) +
        (∑ b, lamB b ^ ((k : ℝ) + α) * ∑ a, W a b) := by
    let g1 : ℝ → ℝ := fun s ↦ ∑ r ∈ Finset.range k,
      s ^ (α - 1) * ∑ a, ∑ b, (lamA a ^ (k - r) * (lamA a + s)⁻¹) * lamB b ^ (r + 1) * W a b
    let g2 : ℝ → ℝ := fun s ↦ s ^ (α - 1) * ∑ a, (lamA a ^ (k + 1) * (lamA a + s)⁻¹) * ∑ b, W a b
    let g3 : ℝ → ℝ := fun s ↦ s ^ (α - 1) * ∑ b, (lamB b ^ (k + 1) * (lamB b + s)⁻¹) * ∑ a, W a b
    have hg1 : IntegrableOn g1 (Set.Ioi (0 : ℝ)) :=
      integrable_finsetSum _ fun r hr ↦ (hint_r r hr).1
    have hg12 : IntegrableOn (fun s ↦ g1 s + g2 s) (Set.Ioi (0 : ℝ)) := hg1.add hint_bdyA.1
    have hG_sum : ∫ s in Set.Ioi (0 : ℝ), G s =
        (∫ s in Set.Ioi (0 : ℝ), g1 s) + (∫ s in Set.Ioi (0 : ℝ), g2 s) +
          (∫ s in Set.Ioi (0 : ℝ), g3 s) := by
      have hcongr : ∫ s in Set.Ioi (0 : ℝ), G s = ∫ s in Set.Ioi (0 : ℝ), (g1 s + g2 s) + g3 s :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ hG_eq s
      rw [hcongr, integral_add hg12 hint_topB.1, integral_add hg1 hint_bdyA.1]
    rw [hG_sum, integral_finsetSum _ fun r hr ↦ (hint_r r hr).1, mul_add, mul_add, Finset.mul_sum]
    rw [hint_bdyA.2, hint_topB.2]
    congr 2
    exact Finset.sum_congr rfl fun r hr ↦ (hint_r r hr).2
  -- Bound each `r < k` term by Young's inequality with exponents `(k + α)/((k - 1 - r) + α)` and
  -- `(k + α)/(r + 1)`.
  have hyoung_r (r : ℕ) (hr : r ∈ Finset.range k) :
      ∑ a, ∑ b, lamA a ^ (((k - 1 - r : ℕ) : ℝ) + α) * lamB b ^ (r + 1) * W a b ≤
        NT ^ (p - 2) * M ^ 2 := by
    have hr_lt : r < k := Finset.mem_range.1 hr
    set u_exp : ℝ := ((k - 1 - r : ℕ) : ℝ) + α
    set v_exp : ℝ := ((r + 1 : ℕ) : ℝ)
    have hu_pos : 0 < u_exp := by
      dsimp [u_exp]; have : (0 : ℝ) ≤ (k - 1 - r : ℕ) := Nat.cast_nonneg _; linarith
    have hv_pos : 0 < v_exp := by dsimp [v_exp]; positivity
    have huv_sum : u_exp + v_exp = (k : ℝ) + α := by
      dsimp [u_exp, v_exp]
      have hnat : (k - 1 - r) + (r + 1) = k := by omega
      have hcast : ((k - 1 - r : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hnat
      linarith
    have hkα_pos : 0 < (k : ℝ) + α := by linarith
    set pY : ℝ := ((k : ℝ) + α) / u_exp
    set qY : ℝ := ((k : ℝ) + α) / v_exp
    have hpqY : pY.HolderConjugate qY := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp [pY]; rw [one_lt_div hu_pos]; linarith, ?_⟩
      dsimp [pY, qY]
      field_simp [hkα_pos.ne', hu_pos.ne', hv_pos.ne']
      linarith
    set θ₁ : ℝ := u_exp / ((k : ℝ) + α)
    set θ₂ : ℝ := v_exp / ((k : ℝ) + α)
    have hθ₁_nn : 0 ≤ θ₁ := div_nonneg hu_pos.le hkα_pos.le
    have hθ₂_nn : 0 ≤ θ₂ := div_nonneg hv_pos.le hkα_pos.le
    have hθ_sum : θ₁ + θ₂ = 1 := by
      dsimp [θ₁, θ₂]; rw [← add_div, huv_sum, div_self hkα_pos.ne']
    have hyoung_pt (a b) :
        lamA a ^ u_exp * lamB b ^ (r + 1) ≤
          θ₁ * lamA a ^ ((k : ℝ) + α) + θ₂ * lamB b ^ ((k : ℝ) + α) := by
      have hy := Real.young_inequality_of_nonneg
        (Real.rpow_nonneg (hlamA a) u_exp) (pow_nonneg (hlamB b) (r + 1)) hpqY
      have h1 : (lamA a ^ u_exp) ^ pY / pY = θ₁ * lamA a ^ ((k : ℝ) + α) := by
        dsimp [pY, θ₁]
        rw [← Real.rpow_mul (hlamA a), mul_div_cancel₀ _ hu_pos.ne']
        field_simp [hkα_pos.ne', hu_pos.ne']
      have h2 : (lamB b ^ (r + 1)) ^ qY / qY = θ₂ * lamB b ^ ((k : ℝ) + α) := by
        dsimp [qY, θ₂]
        rw [← Real.rpow_natCast (lamB b) (r + 1), ← Real.rpow_mul (hlamB b),
          show ((r + 1 : ℕ) : ℝ) = v_exp from rfl, mul_div_cancel₀ _ hv_pos.ne']
        field_simp [hkα_pos.ne', hv_pos.ne']
      linarith
    calc ∑ a, ∑ b, lamA a ^ u_exp * lamB b ^ (r + 1) * W a b
        ≤ ∑ a, ∑ b, (θ₁ * lamA a ^ ((k : ℝ) + α) + θ₂ * lamB b ^ ((k : ℝ) + α)) * W a b :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
            mul_le_mul_of_nonneg_right (hyoung_pt a b) (hW_nn a b)
      _ = θ₁ * (∑ a, lamA a ^ ((k : ℝ) + α) * ∑ b, W a b) +
            θ₂ * (∑ b, lamB b ^ ((k : ℝ) + α) * ∑ a, W a b) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
          · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ ≤ θ₁ * (NT ^ (p - 2) * M ^ 2) + θ₂ * (NT ^ (p - 2) * M ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hcol_bound hθ₁_nn)
            (mul_le_mul_of_nonneg_left hrow_bound hθ₂_nn)
      _ = NT ^ (p - 2) * M ^ 2 := by rw [← add_mul, hθ_sum, one_mul]
  calc (balakrishnanConst α)⁻¹ *
          (∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) * (resolventRHS x T k s).operatorTrace.re)
      ≤ (balakrishnanConst α)⁻¹ * (∫ s in Set.Ioi (0 : ℝ), G s) :=
        mul_le_mul_of_nonneg_left hmono_int hc_inv_nn
    _ = (∑ r ∈ Finset.range k,
          ∑ a, ∑ b, lamA a ^ (((k - 1 - r : ℕ) : ℝ) + α) * lamB b ^ (r + 1) * W a b) +
        (∑ a, lamA a ^ ((k : ℝ) + α) * ∑ b, W a b) +
        (∑ b, lamB b ^ ((k : ℝ) + α) * ∑ a, W a b) := hG_val
    _ ≤ (∑ _r ∈ Finset.range k, (NT ^ (p - 2) * M ^ 2)) +
          (NT ^ (p - 2) * M ^ 2) + (NT ^ (p - 2) * M ^ 2) :=
        add_le_add (add_le_add (Finset.sum_le_sum fun r hr ↦ hyoung_r r hr) hcol_bound) hrow_bound
    _ = ((k : ℝ) + 2) * NT ^ (p - 2) * M ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- **LHS Balakrishnan trace identity:** for `T : V →L[ℂ] V`, `k : ℕ`, `α ∈ (0, 1)`, and
`p = 2 * ((k : ℝ) + 1 + α)`, `A = T† T`, and every `s > 0`, `re tr(A^{k+2} (A + s I)⁻¹) ≥ 0`,
`s ↦ s ^ (α - 1) * re tr(A^{k+2} (A + s I)⁻¹)` is integrable on `(0, ∞)`, and
`‖T‖_{S^p}^p = (balakrishnanConst α)⁻¹ * ∫_{s > 0} s ^ (α - 1) * re tr(A^{k+2} (A + s I)⁻¹)`. -/
theorem norm_schatten_rpow_eq_inv_balakrishnanConst_mul_integral
    (T : V →L[ℂ] V) (k : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    let p : ℝ := 2 * ((k : ℝ) + 1 + α)
    let hp1 : 1 ≤ p := by
      have : 0 < α := hα.1
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    let A : V →L[ℂ] V := (adjoint T).comp T
    (∀ s : ℝ, 0 < s → 0 ≤ (((A ^ (k + 2)).comp (posResolvent A s)).operatorTrace).re) ∧
    IntegrableOn
      (fun s : ℝ ↦ s ^ (α - 1) * (((A ^ (k + 2)).comp (posResolvent A s)).operatorTrace).re)
      (Set.Ioi (0 : ℝ)) ∧
    ((OperatorIdealFamily.schatten ℂ p hp1).gauge T).toReal ^ p =
      (balakrishnanConst α)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ),
          s ^ (α - 1) * (((A ^ (k + 2)).comp (posResolvent A s)).operatorTrace).re := by
  intro p hp1 A
  set q : ℝ := (k : ℝ) + 1 + α
  have hq_gt1 : 1 < q := by
    dsimp [q]; have : 0 < α := hα.1; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hA_pos : A.IsPositive := isPositive_adjoint_comp_self T
  obtain ⟨bA, lamA, hlamA, hAb, hspecA⟩ := exists_finDim_pos_eigenbasis hA_pos
  have htr_eq (s : ℝ) (hs : 0 < s) :
      (((A ^ (k + 2)).comp (posResolvent A s)).operatorTrace).re =
        ∑ a, lamA a ^ ((k + 1) + 1) * (lamA a + s)⁻¹ := by
    rw [operatorTrace_eq_sum_onb bA, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [comp_apply, posResolvent_apply_eigen hA_pos hs (hlamA a) (hAb a), map_smul,
      pow_apply_eigen (hAb a) (k + 2), smul_smul, ← Complex.ofReal_mul, inner_smul_right,
      inner_self_eq_norm_sq_to_K, bA.orthonormal.1 a]
    simp only [RCLike.ofReal_one, one_pow, mul_one, Complex.ofReal_re]
    ring
  have h0 (s : ℝ) (hs : 0 < s) :
      0 ≤ (((A ^ (k + 2)).comp (posResolvent A s)).operatorTrace).re := by
    rw [htr_eq s hs]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg (pow_nonneg (hlamA a) _) (inv_nonneg.2 (by linarith [hlamA a]))
  have heqOn : EqOn
      (fun s : ℝ ↦ s ^ (α - 1) * (((A ^ (k + 2)).comp (posResolvent A s)).operatorTrace).re)
      (fun s : ℝ ↦ ∑ a, s ^ (α - 1) * (lamA a ^ ((k + 1) + 1) * (lamA a + s)⁻¹))
      (Set.Ioi (0 : ℝ)) :=
    fun s hs ↦ by dsimp only; rw [htr_eq s hs, Finset.mul_sum]
  have hint_sum : IntegrableOn
      (fun s : ℝ ↦ ∑ a, s ^ (α - 1) * (lamA a ^ ((k + 1) + 1) * (lamA a + s)⁻¹))
      (Set.Ioi (0 : ℝ)) :=
    integrable_finsetSum _ fun a _ ↦ integrableOn_shifted_resolvent_Ioi hα (k + 1) (hlamA a)
  have hint : IntegrableOn
      (fun s : ℝ ↦ s ^ (α - 1) * (((A ^ (k + 2)).comp (posResolvent A s)).operatorTrace).re)
      (Set.Ioi (0 : ℝ)) :=
    hint_sum.congr_fun heqOn.symm measurableSet_Ioi
  refine ⟨h0, hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heqOn,
    integral_finsetSum _ fun a _ ↦ integrableOn_shifted_resolvent_Ioi hα (k + 1) (hlamA a),
    Finset.mul_sum]
  have hterm (a) :
      (balakrishnanConst α)⁻¹ *
          (∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) * (lamA a ^ ((k + 1) + 1) * (lamA a + s)⁻¹)) =
        lamA a ^ q := by
    rw [← rpow_add_eq_inv_balakrishnanConst_mul_integral hα (k + 1) (hlamA a)]
    congr 1; dsimp [q]; push_cast; ring
  simp_rw [hterm]
  rw [← hspecA q hq_gt1.le, gauge_schatten_adjoint_comp_self q hq_gt1.le T, ENNReal.toReal_pow,
    ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg, Nat.cast_ofNat]

end DeterministicResolventBound

end TauCeti
