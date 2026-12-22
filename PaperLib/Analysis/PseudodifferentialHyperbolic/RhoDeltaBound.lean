module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Pseudodifferential.Quantization

import PaperLib.Analysis.PseudodifferentialHyperbolic.QuantizationBound
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.InnerProductSpace.CotlarStein
import TauCeti.Analysis.Pseudodifferential.Frequency.Multiplier
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum

/-!
# Calderón–Vaillancourt Theorem for `S^0_{ρ, ρ}` (`0 ≤ ρ < 1`)

Proves `L²` boundedness of Kohn–Nirenberg quantizations of uniform Hörmander symbols in
`S^0_{ρ, ρ}(ℝⁿ; 𝓛(V, W))` (`0 ≤ ρ < 1`) via a dyadic frequency partition, unitary dilation scaling
back to the quantitative `S^0_{0, 0}` theorem, exact right orthogonality via enlarged Fourier
multipliers, integration-by-parts left almost-orthogonality, and the Cotlar–Stein lemma.

## Main declarations

* `TauCeti.exists_quantize_rhoRho_Lp`: `L²`-boundedness of `Op(a)` for `a ∈ S^0_{ρ, ρ}` with
  `0 ≤ ρ < 1`.
-/

public section

open scoped SchwartzMap FourierTransform RealInnerProductSpace InnerProductSpace ENNReal NNReal
  ContDiff LineDeriv
open MeasureTheory Real Finset ContinuousLinearMap Metric Filter

noncomputable section

namespace TauCeti

section DyadicCutoffs

private def dyadicBump (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩

private def dyadicPsi (n j : ℕ) : CoordinateSpace n → ℝ :=
  (dyadicBump n).inhomogeneousLittlewoodPaley j

private def dyadicEta (n j : ℕ) (r : Fin n) (ξ : CoordinateSpace n) : ℝ :=
  ξ r * dyadicPsi n j ξ

private def dyadicTheta (n k : ℕ) (r : Fin n) (ξ : CoordinateSpace n) : ℝ :=
  (ξ r / ‖ξ‖ ^ 2) * dyadicPsi n k ξ

private def dyadicXiTheta (n k : ℕ) (r : Fin n) (ξ : CoordinateSpace n) : ℝ :=
  ξ r * dyadicTheta n k r ξ

private lemma contDiff_dyadicPsi (n j : ℕ) : ContDiff ℝ ∞ (dyadicPsi n j) :=
  (dyadicBump n).contDiff_inhomogeneousLittlewoodPaley j

private lemma contDiff_dyadicEta (n j : ℕ) (r : Fin n) : ContDiff ℝ ∞ (dyadicEta n j r) :=
  (EuclideanSpace.proj r).contDiff.mul (contDiff_dyadicPsi n j)

private lemma contDiff_dyadicTheta_succ (n m : ℕ) (r : Fin n) :
    ContDiff ℝ ∞ (dyadicTheta n (m + 1) r) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ
    have hev : dyadicTheta n (m + 1) r =ᶠ[nhds 0] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : CoordinateSpace n)
        (pow_pos two_pos m)] with y hy
      have hy' : ‖y‖ ≤ 2 ^ m * (dyadicBump n).rIn := by
        rw [Metric.mem_ball, dist_zero_right] at hy
        simpa [dyadicBump] using hy.le
      simp [dyadicTheta, dyadicPsi,
        (dyadicBump n).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hy']
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · have hnorm : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
    exact (((EuclideanSpace.proj r).contDiff.contDiffAt.div
      (contDiff_norm_sq ℝ).contDiffAt hnorm).mul (contDiff_dyadicPsi n (m + 1)).contDiffAt)

private lemma contDiff_dyadicXiTheta_succ (n m : ℕ) (r : Fin n) :
    ContDiff ℝ ∞ (dyadicXiTheta n (m + 1) r) :=
  (EuclideanSpace.proj r).contDiff.mul (contDiff_dyadicTheta_succ n m r)

private lemma tsupport_mul_subset_right {n : ℕ} {f g : CoordinateSpace n → ℝ} :
    tsupport (fun ξ ↦ f ξ * g ξ) ⊆ tsupport g :=
  closure_mono fun _ hξ ↦ right_ne_zero_of_mul hξ

private lemma hasCompactSupport_of_tsupport_subset_dyadicPsi {n j : ℕ}
    {χ : CoordinateSpace n → ℝ} (hsub : tsupport χ ⊆ tsupport (dyadicPsi n j)) :
    HasCompactSupport χ :=
  ((dyadicBump n).hasCompactSupport_inhomogeneousLittlewoodPaley j).of_isClosed_subset
    (isClosed_tsupport χ) hsub

private lemma dyadicEta_succ_apply (n m : ℕ) (r : Fin n) (ξ : CoordinateSpace n) :
    dyadicEta n (m + 1) r ξ = (2 : ℝ) ^ m * dyadicEta n 1 r (((2 : ℝ) ^ m)⁻¹ • ξ) := by
  simp only [dyadicEta, dyadicPsi, PiLp.smul_apply, smul_eq_mul,
    (dyadicBump n).inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply m ξ]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

private lemma dyadicTheta_succ_apply (n m : ℕ) (r : Fin n) (ξ : CoordinateSpace n) :
    dyadicTheta n (m + 1) r ξ = ((2 : ℝ) ^ m)⁻¹ * dyadicTheta n 1 r (((2 : ℝ) ^ m)⁻¹ • ξ) := by
  simp only [dyadicTheta, dyadicPsi, PiLp.smul_apply, smul_eq_mul,
    (dyadicBump n).inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply m ξ,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg zero_le_two m))]
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  by_cases hξ : ‖ξ‖ = 0
  · simp [hξ]
  · field_simp

private lemma dyadicXiTheta_succ_apply (n m : ℕ) (r : Fin n) (ξ : CoordinateSpace n) :
    dyadicXiTheta n (m + 1) r ξ = dyadicXiTheta n 1 r (((2 : ℝ) ^ m)⁻¹ • ξ) := by
  rw [dyadicXiTheta, dyadicXiTheta, dyadicTheta_succ_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma norm_iteratedFDeriv_mul_comp_inv_two_pow_le {n N : ℕ}
    {f : CoordinateSpace n → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ}
    (hfC : ∀ i ≤ N, ∀ ζ, ‖iteratedFDeriv ℝ i f ζ‖ ≤ C)
    (a : ℝ) (ha : 0 ≤ a) (m i : ℕ) (hi : i ≤ N) (ξ : CoordinateSpace n) :
    ‖iteratedFDeriv ℝ i (fun ζ ↦ a * f (((2 : ℝ) ^ m)⁻¹ • ζ)) ξ‖ ≤
      (C * 2 ^ N) * a * ((2 : ℝ) ^ (m + 1))⁻¹ ^ i := by
  have hfc : ContDiff ℝ ∞ (fun ζ ↦ f (((2 : ℝ) ^ m)⁻¹ • ζ)) :=
    hf.comp (contDiff_const_smul ((2 : ℝ) ^ m)⁻¹)
  have h1 : iteratedFDeriv ℝ i (fun ζ ↦ a * f (((2 : ℝ) ^ m)⁻¹ • ζ)) ξ =
      a • iteratedFDeriv ℝ i (fun ζ ↦ f (((2 : ℝ) ^ m)⁻¹ • ζ)) ξ := by
    simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := a)
      (hfc.contDiffAt.of_le (mod_cast le_top))
  have h2 : iteratedFDeriv ℝ i (fun ζ ↦ f (((2 : ℝ) ^ m)⁻¹ • ζ)) ξ =
      ((2 : ℝ) ^ m)⁻¹ ^ i • iteratedFDeriv ℝ i f (((2 : ℝ) ^ m)⁻¹ • ξ) :=
    congrFun (iteratedFDeriv_comp_const_smul ((2 : ℝ) ^ m)⁻¹ (hf.of_le (mod_cast le_top))) ξ
  rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg ha, norm_pow,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹)]
  have hpow : ((2 : ℝ) ^ m)⁻¹ ^ i = 2 ^ i * ((2 : ℝ) ^ (m + 1))⁻¹ ^ i := by
    rw [pow_succ, mul_inv, mul_pow, mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow,
      mul_one]
  rw [hpow]
  calc a * (2 ^ i * ((2 : ℝ) ^ (m + 1))⁻¹ ^ i * ‖iteratedFDeriv ℝ i f (((2 : ℝ) ^ m)⁻¹ • ξ)‖)
      ≤ a * (2 ^ N * ((2 : ℝ) ^ (m + 1))⁻¹ ^ i * C) := by
        gcongr
        · exact one_le_two
        · exact hfC i hi _
    _ = (C * 2 ^ N) * a * ((2 : ℝ) ^ (m + 1))⁻¹ ^ i := by ring

private lemma exists_bound_iteratedFDeriv_dyadicPsi (n N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j i : ℕ), i ≤ N → ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (dyadicPsi n j) ξ‖ ≤ B * 1 * ((2 : ℝ) ^ j)⁻¹ ^ i := by
  choose B hB0 hB using fun i ↦
    (dyadicBump n).exists_norm_iteratedFDeriv_inhomogeneousLittlewoodPaley_le i
  refine ⟨∑ k ∈ range (N + 1), B k, sum_nonneg fun k _ ↦ hB0 k, fun j i hi ξ ↦ ?_⟩
  rw [mul_one, inv_pow, ← div_eq_mul_inv]
  exact (hB i j ξ).trans (div_le_div_of_nonneg_right
    (single_le_sum (f := B) (fun k _ ↦ hB0 k) (mem_range.2 (Nat.lt_succ_of_le hi))) (by positivity))

private lemma exists_bound_iteratedFDeriv_dyadicEta (n N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : Fin n) (j i : ℕ), i ≤ N → ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (dyadicEta n j r) ξ‖ ≤ B * (2 : ℝ) ^ j * ((2 : ℝ) ^ j)⁻¹ ^ i := by
  choose C₀ hC₀_0 hC₀ using fun r : Fin n ↦
    (hasCompactSupport_of_tsupport_subset_dyadicPsi (tsupport_mul_subset_right
      (f := fun ξ : CoordinateSpace n ↦ ξ r) (g := dyadicPsi n 0))).exists_bound_iteratedFDeriv
      (contDiff_dyadicEta n 0 r) N
  choose C₁ hC₁_0 hC₁ using fun r : Fin n ↦
    (hasCompactSupport_of_tsupport_subset_dyadicPsi (tsupport_mul_subset_right
      (f := fun ξ : CoordinateSpace n ↦ ξ r) (g := dyadicPsi n 1))).exists_bound_iteratedFDeriv
      (contDiff_dyadicEta n 1 r) N
  set M := ∑ r : Fin n, (C₀ r + C₁ r * 2 ^ N)
  have hM0 : 0 ≤ M := sum_nonneg fun r _ ↦
    add_nonneg (hC₀_0 r) (mul_nonneg (hC₁_0 r) (by positivity))
  refine ⟨M, hM0, fun r j i hi ξ ↦ ?_⟩
  have hr0 : C₀ r ≤ M := (le_add_of_nonneg_right (mul_nonneg (hC₁_0 r) (by positivity))).trans
    (single_le_sum (f := fun r ↦ C₀ r + C₁ r * 2 ^ N)
      (fun s _ ↦ add_nonneg (hC₀_0 s) (mul_nonneg (hC₁_0 s) (by positivity))) (mem_univ r))
  have hr1 : C₁ r * 2 ^ N ≤ M := (le_add_of_nonneg_left (hC₀_0 r)).trans
    (single_le_sum (f := fun r ↦ C₀ r + C₁ r * 2 ^ N)
      (fun s _ ↦ add_nonneg (hC₀_0 s) (mul_nonneg (hC₁_0 s) (by positivity))) (mem_univ r))
  rcases j with _ | m
  · rw [pow_zero, mul_one, inv_one, one_pow, mul_one]
    exact (hC₀ r i hi ξ).trans hr0
  · rw [show dyadicEta n (m + 1) r = fun ζ ↦ (2 : ℝ) ^ m * dyadicEta n 1 r (((2 : ℝ) ^ m)⁻¹ • ζ)
      from funext (dyadicEta_succ_apply n m r)]
    refine (norm_iteratedFDeriv_mul_comp_inv_two_pow_le (contDiff_dyadicEta n 1 r)
      (hC₁ r) ((2 : ℝ) ^ m) (by positivity) m i hi ξ).trans ?_
    have h2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ one_le_two (Nat.le_succ m)
    gcongr

private lemma exists_bound_iteratedFDeriv_dyadicTheta_succ (n N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : Fin n) (m i : ℕ), i ≤ N → ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (dyadicTheta n (m + 1) r) ξ‖ ≤
        B * ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1))⁻¹ ^ i := by
  choose C₁ hC₁_0 hC₁ using fun r : Fin n ↦
    (hasCompactSupport_of_tsupport_subset_dyadicPsi (tsupport_mul_subset_right
      (f := fun ξ : CoordinateSpace n ↦ ξ r / ‖ξ‖ ^ 2)
      (g := dyadicPsi n 1))).exists_bound_iteratedFDeriv (contDiff_dyadicTheta_succ n 0 r) N
  set M := ∑ r : Fin n, (2 * (C₁ r * 2 ^ N))
  have hM0 : 0 ≤ M := sum_nonneg fun r _ ↦
    mul_nonneg zero_le_two (mul_nonneg (hC₁_0 r) (by positivity))
  refine ⟨M, hM0, fun r m i hi ξ ↦ ?_⟩
  have hr : 2 * (C₁ r * 2 ^ N) ≤ M :=
    single_le_sum (f := fun r ↦ 2 * (C₁ r * 2 ^ N))
      (fun s _ ↦ mul_nonneg zero_le_two (mul_nonneg (hC₁_0 s) (by positivity))) (mem_univ r)
  rw [show dyadicTheta n (m + 1) r =
      fun ζ ↦ ((2 : ℝ) ^ m)⁻¹ * dyadicTheta n 1 r (((2 : ℝ) ^ m)⁻¹ • ζ)
    from funext (dyadicTheta_succ_apply n m r)]
  refine (norm_iteratedFDeriv_mul_comp_inv_two_pow_le (contDiff_dyadicTheta_succ n 0 r)
    (hC₁ r) ((2 : ℝ) ^ m)⁻¹ (by positivity) m i hi ξ).trans ?_
  have hinv : ((2 : ℝ) ^ m)⁻¹ = 2 * ((2 : ℝ) ^ (m + 1))⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc,
      mul_inv_cancel₀ two_ne_zero, mul_one]
  rw [hinv, show C₁ r * 2 ^ N * (2 * ((2 : ℝ) ^ (m + 1))⁻¹) * ((2 : ℝ) ^ (m + 1))⁻¹ ^ i =
    (2 * (C₁ r * 2 ^ N)) * ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1))⁻¹ ^ i by ring]
  gcongr

private lemma exists_bound_iteratedFDeriv_dyadicXiTheta_succ (n N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : Fin n) (m i : ℕ), i ≤ N → ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (dyadicXiTheta n (m + 1) r) ξ‖ ≤
        B * 1 * ((2 : ℝ) ^ (m + 1))⁻¹ ^ i := by
  choose C₁ hC₁_0 hC₁ using fun r : Fin n ↦
    (hasCompactSupport_of_tsupport_subset_dyadicPsi ((tsupport_mul_subset_right
      (f := fun ξ : CoordinateSpace n ↦ ξ r) (g := dyadicTheta n 1 r)).trans
      tsupport_mul_subset_right)).exists_bound_iteratedFDeriv
      (contDiff_dyadicXiTheta_succ n 0 r) N
  set M := ∑ r : Fin n, C₁ r * 2 ^ N
  have hM0 : 0 ≤ M := sum_nonneg fun r _ ↦ mul_nonneg (hC₁_0 r) (by positivity)
  refine ⟨M, hM0, fun r m i hi ξ ↦ ?_⟩
  have hr : C₁ r * 2 ^ N ≤ M :=
    single_le_sum (f := fun r ↦ C₁ r * 2 ^ N)
      (fun s _ ↦ mul_nonneg (hC₁_0 s) (by positivity)) (mem_univ r)
  rw [show dyadicXiTheta n (m + 1) r =
      fun ζ ↦ 1 * dyadicXiTheta n 1 r (((2 : ℝ) ^ m)⁻¹ • ζ)
    from funext fun ζ ↦ by rw [one_mul, dyadicXiTheta_succ_apply]]
  exact (norm_iteratedFDeriv_mul_comp_inv_two_pow_le (contDiff_dyadicXiTheta_succ n 0 r)
    (hC₁ r) 1 zero_le_one m i hi ξ).trans (by gcongr)

private lemma sum_mul_dyadicTheta_succ (n m : ℕ) (ξ : CoordinateSpace n) :
    ∑ r : Fin n, ξ r * dyadicTheta n (m + 1) r ξ = dyadicPsi n (m + 1) ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : dyadicPsi n (m + 1) 0 = 0 :=
      (dyadicBump n).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (by simp [dyadicBump])
    simp [dyadicTheta, h0]
  · have hnorm : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
    have hsq : ∑ r : Fin n, ξ r ^ 2 = ‖ξ‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq ξ).symm
    calc ∑ r : Fin n, ξ r * dyadicTheta n (m + 1) r ξ
        = (∑ r : Fin n, ξ r ^ 2) / ‖ξ‖ ^ 2 * dyadicPsi n (m + 1) ξ := by
          rw [sum_div, sum_mul]
          refine sum_congr rfl fun r _ ↦ ?_
          simp only [dyadicTheta]; ring
      _ = dyadicPsi n (m + 1) ξ := by rw [hsq, div_self hnorm, one_mul]

private lemma exists_sum_abs_dyadicPsi_le (n : ℕ) :
    ∃ L : ℕ, ∀ (s : Finset ℕ) (ξ : CoordinateSpace n), ∑ j ∈ s, |dyadicPsi n j ξ| ≤ L := by
  obtain ⟨L, hL⟩ := (dyadicBump n).exists_inhomogeneousLittlewoodPaley_mul_eq_zero (dyadicBump n)
  refine ⟨L, fun s ξ ↦ ?_⟩
  set t := s.filter fun j ↦ dyadicPsi n j ξ ≠ 0
  have hst : ∑ j ∈ t, |dyadicPsi n j ξ| = ∑ j ∈ s, |dyadicPsi n j ξ| :=
    sum_filter_of_ne fun j _ h ↦ by simpa using h
  have hle : ∑ j ∈ t, |dyadicPsi n j ξ| ≤ t.card := by
    calc ∑ j ∈ t, |dyadicPsi n j ξ| ≤ ∑ _j ∈ t, (1 : ℝ) :=
          sum_le_sum fun j _ ↦ (dyadicBump n).abs_inhomogeneousLittlewoodPaley_le_one j ξ
      _ = t.card := by simp
  rw [← hst]
  rcases t.eq_empty_or_nonempty with ht | ht
  · simp [ht]
  have hsub : t ⊆ Ico (t.min' ht) (t.min' ht + L) := fun j hj ↦ by
    refine mem_Ico.2 ⟨t.min'_le j hj, lt_of_not_ge fun hjL ↦ ?_⟩
    exact mul_ne_zero (mem_filter.1 (t.min'_mem ht)).2 (mem_filter.1 hj).2 (hL _ _ hjL ξ)
  exact hle.trans (by exact_mod_cast (card_le_card hsub).trans (by simp))

end DyadicCutoffs

section MasterLocalizedBound

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace V] [CompleteSpace W] in
private lemma iteratedFDeriv_bounds_of_mixedDeriv {m ρ : ℝ}
    {f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (hf_bd : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β f x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m + ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2)) (p : ℕ) :
    (∃ Cx : ℝ, 0 ≤ Cx ∧ ∀ x ξ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ p (fun y ↦ f (y, ξ)) x‖ ≤
          Cx * (1 + ‖ξ‖ ^ 2) ^ ((m + ρ * (p : ℝ)) / 2)) ∧
      (∃ Cξ : ℝ, 0 ≤ Cξ ∧ ∀ x ξ : CoordinateSpace n,
        ‖iteratedFDeriv ℝ p (fun η ↦ f (x, η)) ξ‖ ≤
          Cξ * (1 + ‖ξ‖ ^ 2) ^ ((m - ρ * (p : ℝ)) / 2)) := by
  choose B hB0 hB using hf_bd
  refine ⟨⟨∑ r : Fin p → Fin n, B (List.ofFn r) [], sum_nonneg fun _ _ ↦ hB0 _ _, fun x ξ ↦ ?_⟩,
    ⟨∑ r : Fin p → Fin n, B [] (List.ofFn r), sum_nonneg fun _ _ ↦ hB0 _ _, fun x ξ ↦ ?_⟩⟩
  · refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
      ((hf.comp (contDiff_id.prodMk contDiff_const)).of_le (mod_cast le_top)) x).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun r _ ↦ ?_
    simpa [mixedDeriv_def, Function.comp_def] using hB (List.ofFn r) [] x ξ
  · refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
      ((hf.comp (contDiff_const.prodMk contDiff_id)).of_le (mod_cast le_top)) ξ).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun r _ ↦ ?_
    simpa [mixedDeriv_def, Function.comp_def] using hB [] (List.ofFn r) x ξ

private lemma exists_quantize_localized_Lp_bound {m ρ : ℝ} (hρ1 : ρ ≤ 1)
    {f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (hf_bd : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β f x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m + ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (j : ℕ) (χ : CoordinateSpace n → ℝ) (B S : ℝ),
        ContDiff ℝ ∞ χ → tsupport χ ⊆ tsupport (dyadicPsi n j) → 0 ≤ B → 0 ≤ S →
        (∀ i ≤ 4 * n, ∀ ξ : CoordinateSpace n,
          ‖iteratedFDeriv ℝ i χ ξ‖ ≤ B * S * ((2 : ℝ) ^ j)⁻¹ ^ i) →
        ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
            Lp W 2 (volume : Measure (CoordinateSpace n)),
          ‖T‖ ≤ C * B * S * ((2 : ℝ) ^ j) ^ m ∧
            ∀ u : 𝓢(CoordinateSpace n, V),
              T (u.toLp 2 volume) =ᵐ[volume]
                quantizeSchwartzValue (fun p ↦ χ p.2 • f p) u := by
  obtain ⟨K, hK0, hScaled⟩ := exists_quantize_scaled_Lp_bound (n := n) (V := V) (W := W)
  choose Cx hCx0 hCx using fun p ↦ (iteratedFDeriv_bounds_of_mixedDeriv hf hf_bd p).1
  choose Cξ hCξ0 hCξ using fun p ↦ (iteratedFDeriv_bounds_of_mixedDeriv hf hf_bd p).2
  choose wx hwx0 hwx using fun p : ℕ ↦
    (dyadicBump n).exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley
      (m + ρ * (p : ℝ))
  choose wξ hwξ0 hwξ using fun p : ℕ ↦
    (dyadicBump n).exists_one_add_norm_sq_rpow_le_of_mem_tsupport_inhomogeneousLittlewoodPaley
      (m - ρ * (p : ℝ))
  set A : ℝ := ∑ p ∈ range (4 * n + 1), (Cx p * wx p + Cξ p * wξ p)
  have hA0 : 0 ≤ A := sum_nonneg fun p _ ↦
    add_nonneg (mul_nonneg (hCx0 p) (hwx0 p)) (mul_nonneg (hCξ0 p) (hwξ0 p))
  refine ⟨K * (2 ^ (4 * n) * A), by positivity, fun j χ B S hχ hsub hB0 hS0 hχ_bd ↦ ?_⟩
  set r : ℝ := ((2 : ℝ) ^ j) ^ ρ
  have hr : 0 < r := Real.rpow_pos_of_pos (by positivity) ρ
  set M : ℝ := 2 ^ (4 * n) * A * B * S * ((2 : ℝ) ^ j) ^ m
  have hM0 : 0 ≤ M := by positivity
  have hinv_le : ((2 : ℝ) ^ j)⁻¹ ≤ r⁻¹ := by
    refine inv_anti₀ hr ?_
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hρ1
  have hc_smooth : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦ χ p.2 • f p) :=
    (hχ.comp contDiff_snd).smul hf
  have hc_bound : ∀ p ≤ 4 * n, ∀ x ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ p (fun y ↦ χ ξ • f (y, ξ)) x‖ ≤ M * r ^ p ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ χ η • f (x, η)) ξ‖ ≤ M * r⁻¹ ^ p := fun p hp x ξ ↦ by
    refine ⟨?_, ?_⟩
    · by_cases hξ : ξ ∈ tsupport χ
      · have hψ : ξ ∈ tsupport (dyadicPsi n j) := hsub hξ
        have hfx_le : Cx p * wx p ≤ A :=
          (le_add_of_nonneg_right (mul_nonneg (hCξ0 p) (hwξ0 p))).trans
            (single_le_sum (f := fun q ↦ Cx q * wx q + Cξ q * wξ q)
              (fun q _ ↦ add_nonneg (mul_nonneg (hCx0 q) (hwx0 q)) (mul_nonneg (hCξ0 q) (hwξ0 q)))
              (mem_range.2 (Nat.lt_succ_of_le hp)))
        have h1 : iteratedFDeriv ℝ p (fun y ↦ χ ξ • f (y, ξ)) x =
            χ ξ • iteratedFDeriv ℝ p (fun y ↦ f (y, ξ)) x :=
          iteratedFDeriv_const_smul_apply' (a := χ ξ)
            ((hf.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.of_le (mod_cast le_top))
        have hχ0 : ‖χ ξ‖ ≤ B * S := by
          simpa [norm_iteratedFDeriv_zero] using hχ_bd 0 (Nat.zero_le _) ξ
        have hrpow : ((2 : ℝ) ^ j) ^ (m + ρ * (p : ℝ)) = ((2 : ℝ) ^ j) ^ m * r ^ p := by
          rw [Real.rpow_add (by positivity), Real.rpow_mul (by positivity), Real.rpow_natCast]
        rw [h1, norm_smul]
        calc ‖χ ξ‖ * ‖iteratedFDeriv ℝ p (fun y ↦ f (y, ξ)) x‖
            ≤ (B * S) * (Cx p * (1 + ‖ξ‖ ^ 2) ^ ((m + ρ * (p : ℝ)) / 2)) :=
              mul_le_mul hχ0 (hCx p x ξ) (norm_nonneg _) (mul_nonneg hB0 hS0)
          _ ≤ (B * S) * (Cx p * (wx p * ((2 : ℝ) ^ j) ^ (m + ρ * (p : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hwx p j ξ hψ) (hCx0 p)) (mul_nonneg hB0 hS0)
          _ = (Cx p * wx p) * B * S * ((2 : ℝ) ^ j) ^ m * r ^ p := by rw [hrpow]; ring
          _ ≤ (2 ^ (4 * n) * A) * B * S * ((2 : ℝ) ^ j) ^ m * r ^ p := by
              have hle1 : (1 : ℝ) ≤ 2 ^ (4 * n) := one_le_pow₀ one_le_two
              have hA1 : Cx p * wx p ≤ 2 ^ (4 * n) * A :=
                hfx_le.trans (le_mul_of_one_le_left hA0 hle1)
              gcongr
          _ = M * r ^ p := rfl
      · have h0 : χ ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
        simp only [h0, zero_smul]
        rcases p with _ | p
        · rw [norm_iteratedFDeriv_zero, norm_zero]; positivity
        · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero p), Pi.zero_apply, norm_zero]
          positivity
    · have hfξ : ContDiff ℝ p (fun η ↦ f (x, η)) :=
        (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (mod_cast le_top)
      have hle_smul :=
        norm_iteratedFDeriv_smul_le (hχ.of_le (mod_cast le_top)) hfξ ξ (n := p) le_rfl
      by_cases hξ : ξ ∈ tsupport χ
      · have hψ : ξ ∈ tsupport (dyadicPsi n j) := hsub hξ
        refine hle_smul.trans ?_
        have hterm : ∀ i ∈ range (p + 1),
            (p.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ ξ‖ *
              ‖iteratedFDeriv ℝ (p - i) (fun η ↦ f (x, η)) ξ‖ ≤
              (p.choose i : ℝ) * (A * B * S * ((2 : ℝ) ^ j) ^ m * r⁻¹ ^ p) := by
          intro i hi
          have hip : i ≤ p := Nat.lt_succ_iff.1 (mem_range.1 hi)
          have hq : p - i ≤ 4 * n := (Nat.sub_le p i).trans hp
          have hfξ_le : Cξ (p - i) * wξ (p - i) ≤ A :=
            (le_add_of_nonneg_left (mul_nonneg (hCx0 (p - i)) (hwx0 (p - i)))).trans
              (single_le_sum (f := fun q ↦ Cx q * wx q + Cξ q * wξ q)
                (fun q _ ↦ add_nonneg (mul_nonneg (hCx0 q) (hwx0 q))
                  (mul_nonneg (hCξ0 q) (hwξ0 q)))
                (mem_range.2 (Nat.lt_succ_of_le hq)))
          have hrpow : ((2 : ℝ) ^ j) ^ (m - ρ * ((p - i : ℕ) : ℝ)) =
              ((2 : ℝ) ^ j) ^ m * r⁻¹ ^ (p - i) := by
            rw [sub_eq_add_neg, Real.rpow_add (by positivity), ← neg_mul,
              Real.rpow_mul (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast]
          have h1 : ‖iteratedFDeriv ℝ i χ ξ‖ ≤ B * S * r⁻¹ ^ i :=
            (hχ_bd i (hip.trans hp) ξ).trans (by gcongr)
          have h2 : ‖iteratedFDeriv ℝ (p - i) (fun η ↦ f (x, η)) ξ‖ ≤
              A * ((2 : ℝ) ^ j) ^ m * r⁻¹ ^ (p - i) := by
            calc ‖iteratedFDeriv ℝ (p - i) (fun η ↦ f (x, η)) ξ‖
                ≤ Cξ (p - i) * (1 + ‖ξ‖ ^ 2) ^ ((m - ρ * ((p - i : ℕ) : ℝ)) / 2) :=
                  hCξ (p - i) x ξ
              _ ≤ Cξ (p - i) * (wξ (p - i) * ((2 : ℝ) ^ j) ^ (m - ρ * ((p - i : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hwξ (p - i) j ξ hψ) (hCξ0 (p - i))
              _ = (Cξ (p - i) * wξ (p - i)) * ((2 : ℝ) ^ j) ^ m * r⁻¹ ^ (p - i) := by
                  rw [hrpow]; ring
              _ ≤ A * ((2 : ℝ) ^ j) ^ m * r⁻¹ ^ (p - i) := by gcongr
          calc (p.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ ξ‖ *
                ‖iteratedFDeriv ℝ (p - i) (fun η ↦ f (x, η)) ξ‖
              ≤ (p.choose i : ℝ) * (B * S * r⁻¹ ^ i) *
                  (A * ((2 : ℝ) ^ j) ^ m * r⁻¹ ^ (p - i)) := by gcongr
            _ = (p.choose i : ℝ) * (A * B * S * ((2 : ℝ) ^ j) ^ m *
                  (r⁻¹ ^ i * r⁻¹ ^ (p - i))) := by ring
            _ = (p.choose i : ℝ) * (A * B * S * ((2 : ℝ) ^ j) ^ m * r⁻¹ ^ p) := by
                  rw [← pow_add, Nat.add_sub_of_le hip]
        refine (sum_le_sum hterm).trans ?_
        rw [← sum_mul, show (∑ i ∈ range (p + 1), (p.choose i : ℝ)) = 2 ^ p by
          exact_mod_cast Nat.sum_range_choose p]
        calc (2 : ℝ) ^ p * (A * B * S * ((2 : ℝ) ^ j) ^ m * r⁻¹ ^ p)
            ≤ 2 ^ (4 * n) * (A * B * S * ((2 : ℝ) ^ j) ^ m * r⁻¹ ^ p) := by
              gcongr; exact one_le_two
          _ = M * r⁻¹ ^ p := by dsimp only [M]; ring
      · refine hle_smul.trans ?_
        have hzero : ∑ i ∈ range (p + 1), (p.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ ξ‖ *
            ‖iteratedFDeriv ℝ (p - i) (fun η ↦ f (x, η)) ξ‖ = 0 :=
          sum_eq_zero fun i _ ↦ by
            rw [Function.notMem_support.1 (fun h ↦ hξ (support_iteratedFDeriv_subset (𝕜 := ℝ) i h)),
              norm_zero, mul_zero, zero_mul]
        rw [hzero]
        positivity
  obtain ⟨T, hT_norm, hT⟩ := hScaled hc_smooth hr hM0 hc_bound
  refine ⟨T, hT_norm.trans_eq (by dsimp only [M]; ring), hT⟩

end MasterLocalizedBound

section RightOrthogonality

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

private lemma comp_adjoint_eq_zero_of_proj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T₁ T₂ : H₁ →L[ℂ] H₂} {P₁ P₂ : H₁ →L[ℂ] H₁}
    (h₁ : T₁ ∘L P₁ = T₁) (h₂ : T₂ ∘L P₂ = T₂) (hP : P₁ ∘L adjoint P₂ = 0) :
    T₁ ∘L adjoint T₂ = 0 := by
  calc T₁ ∘L adjoint T₂ = (T₁ ∘L P₁) ∘L adjoint (T₂ ∘L P₂) := by rw [h₁, h₂]
    _ = T₁ ∘L (P₁ ∘L adjoint P₂) ∘L adjoint T₂ := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc,
          ContinuousLinearMap.comp_assoc]
    _ = 0 := by rw [hP, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

private lemma right_almost_orthogonal_dyadic
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    {T : ℕ → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))}
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hT_norm : ∀ j, ‖T j‖ ≤ M₀)
    (hT_eq : ∀ j (u : 𝓢(CoordinateSpace n, V)),
      T j (u.toLp 2 volume) =ᵐ[volume]
        quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) u) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (j : ℕ) (s : Finset ℕ), ∑ k ∈ s, √‖T j ∘L adjoint (T k)‖ ≤ A := by
  obtain ⟨L₀, hL₀⟩ := (dyadicBump n).exists_inhomogeneousLittlewoodPaley_mul_eq_zero (dyadicBump n)
  let L : ℕ := L₀ + 1
  have hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : CoordinateSpace n,
      dyadicPsi n j ξ * dyadicPsi n k ξ = 0 := fun j k hjk ξ ↦ hL₀ j k (by omega) ξ
  let g : ℕ → CoordinateSpace n → ℂ :=
    fun j ζ ↦ (((dyadicBump n).enlargedLittlewoodPaley L j ((2 * π) • ζ) : ℝ) : ℂ)
  have hg_tg (j : ℕ) : (g j).HasTemperateGrowth := by
    have h1 : ((dyadicBump n).enlargedLittlewoodPaley L j).HasTemperateGrowth :=
      ((dyadicBump n).hasCompactSupport_enlargedLittlewoodPaley L j).hasTemperateGrowth
        ((dyadicBump n).contDiff_enlargedLittlewoodPaley L j)
    have h2 : (fun ζ : CoordinateSpace n ↦
        (dyadicBump n).enlargedLittlewoodPaley L j ((2 * π) • ζ)).HasTemperateGrowth :=
      h1.comp (((2 * π : ℝ) • ContinuousLinearMap.id ℝ (CoordinateSpace n)).hasTemperateGrowth)
    exact Complex.ofRealCLM.hasTemperateGrowth.comp h2
  have hg_memLp (j : ℕ) : MemLp (g j) ∞ (volume : Measure (CoordinateSpace n)) := by
    refine memLp_top_of_bound (hg_tg j).1.continuous.aestronglyMeasurable
      ((Ico (j + 1 - L) (j + L)).card : ℝ) (.of_forall fun ζ ↦ ?_)
    simp only [g, Complex.norm_real, Real.norm_eq_abs,
      (dyadicBump n).enlargedLittlewoodPaley_apply L j]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Ico (j + 1 - L) (j + L),
          |(dyadicBump n).inhomogeneousLittlewoodPaley m ((2 * π) • ζ)|
        ≤ ∑ _m ∈ Ico (j + 1 - L) (j + L), (1 : ℝ) :=
          sum_le_sum fun m _ ↦ (dyadicBump n).abs_inhomogeneousLittlewoodPaley_le_one m _
      _ = (Ico (j + 1 - L) (j + L)).card := by simp
  let P : ℕ → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp V 2 (volume : Measure (CoordinateSpace n)) :=
    fun j ↦ Lp.fourierMultiplierCLM V ((hg_memLp j).toLp (g j))
  have hTP (j : ℕ) : T j ∘L P j = T j := by
    refine eq_of_toLp_ae_eq fun u ↦ ?_
    rw [ContinuousLinearMap.comp_apply,
      SchwartzMap.toLp_fourierMultiplierCLM_eq (hg_tg j) (hg_memLp j) u]
    filter_upwards [hT_eq j (SchwartzMap.fourierMultiplierCLM V (g j) u), hT_eq j u] with x h₁ h₂
    rw [h₁, h₂, quantizeSchwartzValue_fourierMultiplierCLM (hg_tg j)]
    refine quantizeSchwartzValue_congr_left (fun ξ ↦ ?_) u
    have h2π : (2 * π) ≠ 0 := by positivity
    simp only [g, smul_inv_smul₀ h2π, ← Complex.coe_smul, smul_smul]
    norm_cast
    rw [show (dyadicBump n).enlargedLittlewoodPaley L j ξ * dyadicPsi n j ξ = dyadicPsi n j ξ from
      (dyadicBump n).enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL j ξ]
  have hPP_zero : ∀ j k : ℕ, (j + 3 * L ≤ k ∨ k + 3 * L ≤ j) → P j ∘L adjoint (P k) = 0 := by
    intro j k hjk
    dsimp only [P]
    rw [Lp.adjoint_fourierMultiplierCLM, Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
    have hprod : ((hg_memLp j).toLp (g j) • star ((hg_memLp k).toLp (g k)) :
        Lp ℂ ∞ (volume : Measure (CoordinateSpace n))) = 0 := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_lpSMul (r := ∞) ((hg_memLp j).toLp (g j))
          (star ((hg_memLp k).toLp (g k))),
        (hg_memLp j).coeFn_toLp, Lp.coeFn_star ((hg_memLp k).toLp (g k)),
        (hg_memLp k).coeFn_toLp, Lp.coeFn_zero ℂ ∞ (volume : Measure (CoordinateSpace n))]
        with ζ h₁ h₂ h₃ h₄ h₅
      rw [h₁, Pi.smul_apply', h₂, h₃, Pi.star_apply, h₄, h₅, Pi.zero_apply, smul_eq_mul]
      simp only [g, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.ofReal_eq_zero, (dyadicBump n).enlargedLittlewoodPaley_apply]
      rw [sum_mul]
      refine sum_eq_zero fun m hm ↦ ?_
      rw [mul_sum]
      refine sum_eq_zero fun l hl ↦ ?_
      have hm' := mem_Ico.1 hm
      have hl' := mem_Ico.1 hl
      rcases hjk with hjk | hjk
      · exact hL m l (by omega) _
      · rw [mul_comm]; exact hL l m (by omega) _
    rw [hprod, Lp.fourierMultiplierCLM_zero]
  refine ⟨(6 * L : ℝ) * M₀, by positivity, fun j s ↦ ?_⟩
  let w : Finset ℕ := Ico (j + 1 - 3 * L) (j + 3 * L)
  have hzero : ∀ k ∈ s, k ∉ w → √‖T j ∘L adjoint (T k)‖ = 0 := by
    intro k _ hkw
    rw [mem_Ico, not_and_or, not_le, not_lt] at hkw
    have hjk : j + 3 * L ≤ k ∨ k + 3 * L ≤ j := by omega
    rw [comp_adjoint_eq_zero_of_proj (hTP j) (hTP k) (hPP_zero j k hjk), norm_zero, Real.sqrt_zero]
  calc ∑ k ∈ s, √‖T j ∘L adjoint (T k)‖
      = ∑ k ∈ s ∩ w, √‖T j ∘L adjoint (T k)‖ :=
        (sum_subset inter_subset_left fun k hks hkn ↦
          hzero k hks (fun hkw ↦ hkn (mem_inter.2 ⟨hks, hkw⟩))).symm
    _ ≤ ∑ _k ∈ s ∩ w, M₀ := sum_le_sum fun k _ ↦ by
        rw [Real.sqrt_le_left hM₀]
        calc ‖T j ∘L adjoint (T k)‖ ≤ ‖T j‖ * ‖adjoint (T k)‖ := opNorm_comp_le _ _
          _ = ‖T j‖ * ‖T k‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ M₀ * M₀ := mul_le_mul (hT_norm j) (hT_norm k) (norm_nonneg _) hM₀
          _ = M₀ ^ 2 := (sq M₀).symm
    _ = ((s ∩ w).card : ℝ) * M₀ := by simp
    _ ≤ (6 * L : ℝ) * M₀ := by
        gcongr
        have hc : (s ∩ w).card ≤ w.card := card_le_card inter_subset_right
        have hw : w.card ≤ 6 * L := by
          dsimp only [w]; rw [Nat.card_Ico]; omega
        exact_mod_cast hc.trans hw

end RightOrthogonality

section LeftOrthogonality

private def innerBilinR {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    W →L[ℝ] W →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun w₁ ↦
        { toFun := fun w₂ ↦ ⟪w₁, w₂⟫_ℂ
          map_add' := fun x y ↦ inner_add_right w₁ x y
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply, ← Complex.coe_smul, inner_smul_right, smul_eq_mul] }
      map_add' := fun x y ↦ by ext z; exact inner_add_left x y z
      map_smul' := fun r x ↦ by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, smul_eq_mul] }
    1 (fun w₁ w₂ ↦ by simpa using norm_inner_le_norm w₁ w₂)

private lemma quantizeSchwartzValue_lineDerivOp {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (c : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (r : Fin n)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue c (∂_{EuclideanSpace.single r (1 : ℝ)} u) x =
      Complex.I • quantizeSchwartzValue
        (fun p : CoordinateSpace n × CoordinateSpace n ↦ p.2 r • c p) u x := by
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, ← integral_smul]
  congr 1; funext ζ
  rw [SchwartzMap.fourier_lineDerivOp_apply]
  have hinner : ⟪ζ, EuclideanSpace.single r (1 : ℝ)⟫_ℝ = ζ r := by
    simpa using EuclideanSpace.inner_single_right r (1 : ℝ) ζ
  rw [hinner]
  simp only [PiLp.smul_apply, smul_eq_mul, smul_apply, map_smul, smul_comm (𝐞 ⟪ζ, x⟫),
    ← Complex.coe_smul, smul_smul]
  rw [show (2 * π * Complex.I) * (ζ r : ℂ) = Complex.I * ((2 * π * ζ r : ℝ) : ℂ) by
    push_cast; ring]

private lemma hasLineDerivAt_quantizeSchwartzValue_smul {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (ha : ContDiff ℝ ∞ a)
    {ρ C₀ C₁ : ℝ} (hρ0 : 0 ≤ ρ)
    (hC₀ : ∀ x ξ, ‖a (x, ξ)‖ ≤ C₀)
    (hC₁ : ∀ x ξ, ‖iteratedFDeriv ℝ 1 (fun y ↦ a (y, ξ)) x‖ ≤ C₁ * (1 + ‖ξ‖ ^ 2) ^ (ρ / 2))
    {χ : CoordinateSpace n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (r : Fin n) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    HasLineDerivAt ℝ (quantizeSchwartzValue (fun p ↦ χ p.2 • a p) u)
      (Complex.I • quantizeSchwartzValue
          (fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.2 r * χ p.2) • a p) u x +
        quantizeSchwartzValue
          (fun p ↦ χ p.2 • coordinateDeriv [r] (fun y ↦ a (y, p.2)) p.1) u x)
      x (EuclideanSpace.single r (1 : ℝ)) := by
  obtain ⟨B, hB0, hB⟩ := hχ_supp.exists_bound_iteratedFDeriv hχ 0
  have hχ_bd : ∀ ξ, ‖χ ξ‖ ≤ B := fun ξ ↦ by
    simpa [norm_iteratedFDeriv_zero] using hB 0 le_rfl ξ
  have hC₀_0 : 0 ≤ C₀ := (norm_nonneg (a (0, 0))).trans (hC₀ 0 0)
  have hc_smooth : ContDiff ℝ 1 (fun p : CoordinateSpace n × CoordinateSpace n ↦ χ p.2 • a p) :=
    ((hχ.comp contDiff_snd).smul ha).of_le (mod_cast le_top)
  have hC_unif : ∀ K : Set (CoordinateSpace n), IsCompact K →
      ∃ C, ∀ y ∈ K, ∀ ξ, ‖χ ξ • a (y, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (ρ / 2) := fun _ _ ↦
    ⟨B * C₀, fun y _ ξ ↦ by
      rw [norm_smul, mul_assoc]
      have h1 : (1 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (ρ / 2) :=
        Real.one_le_rpow (by nlinarith [sq_nonneg ‖ξ‖]) (by positivity)
      exact mul_le_mul (hχ_bd ξ) ((hC₀ y ξ).trans (le_mul_of_one_le_right hC₀_0 h1))
        (norm_nonneg _) hB0⟩
  have hC'_unif : ∀ K : Set (CoordinateSpace n), IsCompact K →
      ∃ C, ∀ y ∈ K, ∀ ξ,
        ‖fderiv ℝ (fun z ↦ χ ξ • a (z, ξ)) y‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (ρ / 2) := fun _ _ ↦
    ⟨B * C₁, fun y _ ξ ↦ by
      have hd : DifferentiableAt ℝ (fun z ↦ a (z, ξ)) y :=
        ((ha.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) y
      have hfd : fderiv ℝ (fun z ↦ χ ξ • a (z, ξ)) y = χ ξ • fderiv ℝ (fun z ↦ a (z, ξ)) y :=
        (hd.hasFDerivAt.const_smul (χ ξ)).fderiv
      rw [hfd, norm_smul, ← norm_iteratedFDeriv_one, mul_assoc]
      exact mul_le_mul (hχ_bd ξ) (hC₁ y ξ) (norm_nonneg _) hB0⟩
  have hdiff := (differentiable_quantizeSchwartzValue hc_smooth hC_unif hC'_unif u x).hasFDerivAt
  have hline := hdiff.hasLineDerivAt (EuclideanSpace.single r (1 : ℝ))
  rw [fderiv_quantizeSchwartzValue_apply hc_smooth hC_unif hC'_unif u x
      (EuclideanSpace.single r (1 : ℝ)), quantizeSchwartzValue_lineDerivOp] at hline
  convert hline using 1
  congr 1
  · congr 1
    exact quantizeSchwartzValue_congr_left (fun ξ ↦ by rw [mul_smul]) u
  · refine quantizeSchwartzValue_congr_left (fun ξ ↦ ?_) u
    dsimp only
    have hd : DifferentiableAt ℝ (fun z ↦ a (z, ξ)) x :=
      ((ha.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
    have hfd : fderiv ℝ (fun z ↦ χ ξ • a (z, ξ)) x = χ ξ • fderiv ℝ (fun z ↦ a (z, ξ)) x :=
      (hd.hasFDerivAt.const_smul (χ ξ)).fderiv
    rw [hfd, smul_apply, coordinateDeriv_cons, coordinateDeriv_nil]

private lemma integrable_innerBilinR_of_ae_eq {n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {f g : CoordinateSpace n → W}
    {F G : Lp W 2 (volume : Measure (CoordinateSpace n))}
    (hf : (F : CoordinateSpace n → W) =ᵐ[volume] f)
    (hg : (G : CoordinateSpace n → W) =ᵐ[volume] g) :
    Integrable (fun x ↦ innerBilinR (f x) (g x)) volume ∧
      ∫ x, ⟪f x, g x⟫_ℂ = ⟪F, G⟫_ℂ := by
  have hcongr :
      (fun x ↦ ⟪(F : CoordinateSpace n → W) x, (G : CoordinateSpace n → W) x⟫_ℂ) =ᵐ[volume]
        fun x ↦ ⟪f x, g x⟫_ℂ := by
    filter_upwards [hf, hg] with x hx hy
    rw [hx, hy]
  refine ⟨(L2.integrable_inner F G).congr hcongr, ?_⟩
  rw [L2.inner_def]
  exact (integral_congr_ae hcongr).symm

private lemma norm_inner_clm_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {A B : H₁ →L[ℂ] H₂} {C₁ C₂ : ℝ} (hA : ‖A‖ ≤ C₁) (hB : ‖B‖ ≤ C₂) (x y : H₁) :
    ‖⟪A x, B y⟫_ℂ‖ ≤ C₁ * C₂ * ‖x‖ * ‖y‖ := by
  have hC₁ : 0 ≤ C₁ := (norm_nonneg A).trans hA
  have hC₂ : 0 ≤ C₂ := (norm_nonneg B).trans hB
  calc ‖⟪A x, B y⟫_ℂ‖
      ≤ ‖A x‖ * ‖B y‖ := norm_inner_le_norm _ _
    _ ≤ (‖A‖ * ‖x‖) * (‖B‖ * ‖y‖) :=
        mul_le_mul (A.le_opNorm x) (B.le_opNorm y) (norm_nonneg _) (by positivity)
    _ ≤ (C₁ * ‖x‖) * (C₂ * ‖y‖) := by gcongr
    _ = C₁ * C₂ * ‖x‖ * ‖y‖ := by ring

private lemma sum_almost_orthogonal_geom_le {q M₀ C : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM₀ : 0 ≤ M₀) (hC : 0 ≤ C) {f : ℕ → ℕ → ℝ} (hf_diag : ∀ j, f j j ≤ M₀)
    (hf_lt : ∀ j k, j < k → f j k ≤ C * (q ^ (k - j) + q ^ k))
    (hf_gt : ∀ j k, k < j → f j k ≤ C * (q ^ (j - k) + q ^ j))
    (j : ℕ) (s : Finset ℕ) :
    ∑ k ∈ s, f j k ≤ M₀ + C * (3 * (1 - q)⁻¹ + (q⁻¹ - 1)⁻¹) := by
  have hgs : Summable fun m : ℕ ↦ q ^ m := summable_geometric_of_lt_one hq0.le hq1
  have htsum : ∑' m : ℕ, q ^ m = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0.le hq1
  have hbern : (j : ℝ) * q ^ j ≤ (q⁻¹ - 1)⁻¹ := by
    have hr : 0 < q⁻¹ - 1 := sub_pos.2 (one_lt_inv₀ hq0 |>.2 hq1)
    have hpow : 1 + (j : ℝ) * (q⁻¹ - 1) ≤ (1 + (q⁻¹ - 1)) ^ j :=
      one_add_mul_le_pow (by linarith) j
    have h1 : (j : ℝ) * (q⁻¹ - 1) ≤ (q ^ j)⁻¹ := by
      rw [add_sub_cancel, inv_pow] at hpow; linarith
    have h2 : (j : ℝ) * q ^ j * (q⁻¹ - 1) ≤ 1 := by
      calc (j : ℝ) * q ^ j * (q⁻¹ - 1) = q ^ j * ((j : ℝ) * (q⁻¹ - 1)) := by ring
        _ ≤ q ^ j * (q ^ j)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (pow_pos hq0 j).ne'
    rw [← one_div, le_div_iff₀ hr]
    exact h2
  set s_lt := s.filter (fun k ↦ j < k)
  set s_gt := s.filter (fun k ↦ k < j)
  set s_eq := s.filter (fun k ↦ k = j)
  have hpart : ∑ k ∈ s, f j k =
      ∑ k ∈ s_eq, f j k + (∑ k ∈ s_lt, f j k + ∑ k ∈ s_gt, f j k) := by
    have h1 : ∑ k ∈ s, f j k =
        ∑ k ∈ s.filter (fun k ↦ k = j), f j k + ∑ k ∈ s.filter (fun k ↦ ¬k = j), f j k :=
      (sum_filter_add_sum_filter_not s (fun k ↦ k = j) (f j)).symm
    have h2 : ∑ k ∈ s.filter (fun k ↦ ¬k = j), f j k =
        ∑ k ∈ s_lt, f j k + ∑ k ∈ s_gt, f j k := by
      rw [← sum_filter_add_sum_filter_not (s.filter (fun k ↦ ¬k = j)) (fun k ↦ j < k) (f j)]
      congr 1
      · congr 1; ext k; simp only [s_lt, mem_filter]; by_cases hks : k ∈ s <;> simp [hks]; omega
      · congr 1; ext k; simp only [s_gt, mem_filter]; by_cases hks : k ∈ s <;> simp [hks]; omega
    rw [h1, h2]
  have h_eq : ∑ k ∈ s_eq, f j k ≤ M₀ := by
    by_cases hj : j ∈ s
    · have : s_eq = {j} := by ext k; simp only [s_eq, mem_filter, mem_singleton]; aesop
      rw [this, sum_singleton]; exact hf_diag j
    · have : s_eq = ∅ := by ext k; simp only [s_eq, mem_filter, notMem_empty, iff_false]; aesop
      rw [this, sum_empty]; exact hM₀
  have h_lt1 : ∑ k ∈ s_lt, q ^ (k - j) ≤ (1 - q)⁻¹ := by
    rw [← htsum]
    have hinj : Set.InjOn (fun k : ℕ ↦ k - j) (s_lt : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ h
      have h1 := (mem_filter.1 hk₁).2
      have h2 := (mem_filter.1 hk₂).2
      dsimp only at h; omega
    rw [← sum_image (f := fun m : ℕ ↦ q ^ m) hinj]
    exact hgs.sum_le_tsum _ fun _ _ ↦ pow_nonneg hq0.le _
  have h_lt2 : ∑ k ∈ s_lt, q ^ k ≤ (1 - q)⁻¹ := by
    rw [← htsum]
    exact hgs.sum_le_tsum s_lt fun _ _ ↦ pow_nonneg hq0.le _
  have h_lt : ∑ k ∈ s_lt, f j k ≤ C * (2 * (1 - q)⁻¹) := by
    calc ∑ k ∈ s_lt, f j k
        ≤ ∑ k ∈ s_lt, C * (q ^ (k - j) + q ^ k) :=
          sum_le_sum fun k hk ↦ hf_lt j k (mem_filter.1 hk).2
      _ = C * (∑ k ∈ s_lt, q ^ (k - j) + ∑ k ∈ s_lt, q ^ k) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ C * ((1 - q)⁻¹ + (1 - q)⁻¹) := by gcongr
      _ = C * (2 * (1 - q)⁻¹) := by ring
  have h_gt1 : ∑ k ∈ s_gt, q ^ (j - k) ≤ (1 - q)⁻¹ := by
    rw [← htsum]
    have hinj : Set.InjOn (fun k : ℕ ↦ j - k) (s_gt : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ h
      have h1 := (mem_filter.1 hk₁).2
      have h2 := (mem_filter.1 hk₂).2
      dsimp only at h; omega
    rw [← sum_image (f := fun m : ℕ ↦ q ^ m) hinj]
    exact hgs.sum_le_tsum _ fun _ _ ↦ pow_nonneg hq0.le _
  have h_gt2 : ∑ k ∈ s_gt, q ^ j ≤ (q⁻¹ - 1)⁻¹ := by
    have hsub : s_gt ⊆ range j := fun k hk ↦ mem_range.2 (mem_filter.1 hk).2
    calc ∑ _k ∈ s_gt, q ^ j = (s_gt.card : ℝ) * q ^ j := by simp
      _ ≤ (j : ℝ) * q ^ j := by
          gcongr
          exact_mod_cast (card_le_card hsub).trans_eq (card_range j)
      _ ≤ (q⁻¹ - 1)⁻¹ := hbern
  have h_gt : ∑ k ∈ s_gt, f j k ≤ C * ((1 - q)⁻¹ + (q⁻¹ - 1)⁻¹) := by
    calc ∑ k ∈ s_gt, f j k
        ≤ ∑ k ∈ s_gt, C * (q ^ (j - k) + q ^ j) :=
          sum_le_sum fun k hk ↦ hf_gt j k (mem_filter.1 hk).2
      _ = C * (∑ k ∈ s_gt, q ^ (j - k) + ∑ _k ∈ s_gt, q ^ j) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ C * ((1 - q)⁻¹ + (q⁻¹ - 1)⁻¹) := by gcongr
  rw [hpart]
  linarith

end LeftOrthogonality

section CotlarSteinSum

private lemma exists_hasSum_of_dyadic_bounds {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ρ M₀ A₂ C_orth : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM₀ : 0 ≤ M₀) (hA₂0 : 0 ≤ A₂) (hC_orth0 : 0 ≤ C_orth)
    {T : ℕ → H₁ →L[ℂ] H₂} (hT_bd : ∀ j, ‖T j‖ ≤ M₀)
    (hRight : ∀ (j : ℕ) (s : Finset ℕ), ∑ k ∈ s, √‖T j ∘L adjoint (T k)‖ ≤ A₂)
    (hLeft_lt : ∀ j k : ℕ, j < k →
      ‖adjoint (T j) ∘L T k‖ ≤ C_orth * (((2 : ℝ) ^ (k - j))⁻¹ + ((2 : ℝ) ^ k) ^ (ρ - 1))) :
    ∃ S : H₁ →L[ℂ] H₂, ∀ f, HasSum (fun j ↦ T j f) (S f) := by
  set γ : ℝ := (1 - ρ) / 2
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  set q : ℝ := (2 : ℝ) ^ (-γ)
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hγ)
  have hsqrt_lt : ∀ j k : ℕ, j < k →
      √‖adjoint (T j) ∘L T k‖ ≤ √C_orth * (q ^ (k - j) + q ^ k) := by
    intro j k hjk
    have hpow_eq (d : ℕ) : ((2 : ℝ) ^ d) ^ (ρ - 1) = (q ^ d) ^ 2 := by
      rw [← pow_mul, ← Real.rpow_natCast q, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; dsimp only [γ]; ring
    have hpow_le (d : ℕ) : ((2 : ℝ) ^ d)⁻¹ ≤ (q ^ d) ^ 2 := by
      rw [← hpow_eq d, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)
    have hsq : ((2 : ℝ) ^ (k - j))⁻¹ + ((2 : ℝ) ^ k) ^ (ρ - 1) ≤ (q ^ (k - j) + q ^ k) ^ 2 := by
      have h1 := hpow_le (k - j)
      have h2 := hpow_eq k
      have h3 : 0 ≤ q ^ (k - j) * q ^ k := by positivity
      nlinarith
    calc √‖adjoint (T j) ∘L T k‖
        ≤ √(C_orth * (q ^ (k - j) + q ^ k) ^ 2) :=
          Real.sqrt_le_sqrt ((hLeft_lt j k hjk).trans (mul_le_mul_of_nonneg_left hsq hC_orth0))
      _ = √C_orth * (q ^ (k - j) + q ^ k) := by
          rw [Real.sqrt_mul hC_orth0, Real.sqrt_sq (by positivity)]
  have hsqrt_gt : ∀ j k : ℕ, k < j →
      √‖adjoint (T j) ∘L T k‖ ≤ √C_orth * (q ^ (j - k) + q ^ j) := by
    intro j k hkj
    have hsym : ‖adjoint (T j) ∘L T k‖ = ‖adjoint (T k) ∘L T j‖ := by
      rw [← LinearIsometryEquiv.norm_map adjoint (adjoint (T k) ∘L T j),
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rw [hsym]
    exact hsqrt_lt k j hkj
  have hsqrt_diag (j : ℕ) : √‖adjoint (T j) ∘L T j‖ ≤ M₀ := by
    rw [Real.sqrt_le_left hM₀]
    calc ‖adjoint (T j) ∘L T j‖ ≤ ‖adjoint (T j)‖ * ‖T j‖ := opNorm_comp_le _ _
      _ = ‖T j‖ * ‖T j‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ M₀ * M₀ := mul_le_mul (hT_bd j) (hT_bd j) (norm_nonneg _) hM₀
      _ = M₀ ^ 2 := (sq M₀).symm
  set A₁ : ℝ := M₀ + √C_orth * (3 * (1 - q)⁻¹ + (q⁻¹ - 1)⁻¹)
  have hLeft : ∀ (j : ℕ) (s : Finset ℕ), ∑ k ∈ s, √‖adjoint (T j) ∘L T k‖ ≤ A₁ := fun j s ↦
    sum_almost_orthogonal_geom_le hq0 hq1 hM₀ (Real.sqrt_nonneg _)
      hsqrt_diag hsqrt_lt hsqrt_gt j s
  set A : ℝ := max A₁ A₂
  have hA0 : 0 ≤ A := hA₂0.trans (le_max_right A₁ A₂)
  obtain ⟨S, -, hS⟩ := exists_hasSum_apply_of_almost_orthogonal T hA0
    (fun j s ↦ (hLeft j s).trans (le_max_left A₁ A₂))
    (fun j s ↦ (hRight j s).trans (le_max_right A₁ A₂))
  exact ⟨S, hS⟩

end CotlarSteinSum

section MainTheorem

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

omit [CompleteSpace V] [CompleteSpace W] in
private lemma norm_inner_dyadic_le {ρ C₀ C₁ M₀ K₁ K₂ K₃ K₄ K₅ : ℝ}
    (hρ0 : 0 ≤ ρ) (hM₀ : 0 ≤ M₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (ha_smooth : ContDiff ℝ ∞ a)
    (hC₀ : ∀ x ξ, ‖a (x, ξ)‖ ≤ C₀)
    (hC₁ : ∀ x ξ, ‖iteratedFDeriv ℝ 1 (fun y ↦ a (y, ξ)) x‖ ≤ C₁ * (1 + ‖ξ‖ ^ 2) ^ (ρ / 2))
    {T : ℕ → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))}
    {Eop Dop : ℕ → Fin n → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))}
    {Bop Pop Gop : ℕ → Fin n → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))}
    (hT_bd : ∀ j, ‖T j‖ ≤ M₀)
    (hE_bd : ∀ j r, ‖Eop j r‖ ≤ K₁ * (2 : ℝ) ^ j)
    (hB_bd : ∀ m r, ‖Bop m r‖ ≤ K₂ * ((2 : ℝ) ^ (m + 1))⁻¹)
    (hD_bd : ∀ j r, ‖Dop j r‖ ≤ K₃ * ((2 : ℝ) ^ j) ^ ρ)
    (hG_bd : ∀ m r, ‖Gop m r‖ ≤ K₄ * ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1)) ^ ρ)
    (hK_eq : K₅ = (n : ℝ) * (K₂ * K₁ + K₂ * K₃ + K₄ * M₀))
    (hT_eq : ∀ j (u : 𝓢(CoordinateSpace n, V)),
      T j (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) u)
    (hE_eq : ∀ j r (u : 𝓢(CoordinateSpace n, V)),
      Eop j r (u.toLp 2 volume) =ᵐ[volume]
        quantizeSchwartzValue (fun p ↦ dyadicEta n j r p.2 • a p) u)
    (hB_eq : ∀ m r (u : 𝓢(CoordinateSpace n, V)),
      Bop m r (u.toLp 2 volume) =ᵐ[volume]
        quantizeSchwartzValue (fun p ↦ dyadicTheta n (m + 1) r p.2 • a p) u)
    (hP_eq : ∀ m r (u : 𝓢(CoordinateSpace n, V)),
      Pop m r (u.toLp 2 volume) =ᵐ[volume]
        quantizeSchwartzValue (fun p ↦ dyadicXiTheta n (m + 1) r p.2 • a p) u)
    (hD_eq : ∀ j r (u : 𝓢(CoordinateSpace n, V)),
      Dop j r (u.toLp 2 volume) =ᵐ[volume]
        quantizeSchwartzValue
          (fun p ↦ dyadicPsi n j p.2 • coordinateDeriv [r] (fun y ↦ a (y, p.2)) p.1) u)
    (hG_eq : ∀ m r (u : 𝓢(CoordinateSpace n, V)),
      Gop m r (u.toLp 2 volume) =ᵐ[volume]
        quantizeSchwartzValue
          (fun p ↦ dyadicTheta n (m + 1) r p.2 • coordinateDeriv [r] (fun y ↦ a (y, p.2)) p.1) u)
    {j k : ℕ} (hjk : j < k) (u v : 𝓢(CoordinateSpace n, V)) :
    ‖⟪T k (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ‖ ≤
      K₅ * (((2 : ℝ) ^ (k - j))⁻¹ + ((2 : ℝ) ^ k) ^ (ρ - 1)) *
        ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (by omega : 0 < k)
  have hinner_eq : ⟪T (m + 1) (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ =
      ∫ x, ⟪quantizeSchwartzValue (fun p ↦ dyadicPsi n (m + 1) p.2 • a p) u x,
        quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) v x⟫_ℂ :=
    (integrable_innerBilinR_of_ae_eq (hT_eq (m + 1) u) (hT_eq j v)).2.symm
  have hsplit : ∀ x, quantizeSchwartzValue (fun p ↦ dyadicPsi n (m + 1) p.2 • a p) u x =
      ∑ r : Fin n, quantizeSchwartzValue (fun p ↦ dyadicXiTheta n (m + 1) r p.2 • a p) u x := by
    intro x
    simp only [quantizeSchwartzValue_def]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
      dsimp only
      rw [← sum_mul_dyadicTheta_succ n m ((2 * π) • ζ), sum_smul, sum_apply, smul_sum]
      rfl
    · intro r _
      have hχr : Continuous (dyadicXiTheta n (m + 1) r) :=
        (contDiff_dyadicXiTheta_succ n m r).continuous
      obtain ⟨Br, hBr0, hBr⟩ :=
        (hasCompactSupport_of_tsupport_subset_dyadicPsi
          (tsupport_mul_subset_right.trans tsupport_mul_subset_right)).exists_bound_iteratedFDeriv
          (contDiff_dyadicXiTheta_succ n m r) 0
      exact integrable_quantizeSchwartzValue_integrand
        (a := fun p ↦ dyadicXiTheta n (m + 1) r p.2 • a p) (x := x) (m := 0)
        ((hχr.smul (ha_smooth.continuous.comp
          (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
        (fun ξ ↦ by
          dsimp only
          rw [norm_smul]
          have h1 : ‖dyadicXiTheta n (m + 1) r ξ‖ ≤ Br := by
            simpa [norm_iteratedFDeriv_zero, dyadicXiTheta, dyadicTheta] using hBr 0 le_rfl ξ
          simpa using mul_le_mul h1 (hC₀ x ξ) (norm_nonneg _) hBr0) (𝓕 u)
  have hibp (r : Fin n) :
      Complex.I * ∫ x, ⟪quantizeSchwartzValue (fun p ↦ dyadicXiTheta n (m + 1) r p.2 • a p) u x,
          quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) v x⟫_ℂ =
        Complex.I * ⟪Bop m r (u.toLp 2 volume), Eop j r (v.toLp 2 volume)⟫_ℂ +
          ⟪Bop m r (u.toLp 2 volume), Dop j r (v.toLp 2 volume)⟫_ℂ +
          ⟪Gop m r (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ := by
    let f_r := quantizeSchwartzValue (fun p ↦ dyadicTheta n (m + 1) r p.2 • a p) u
    let P_r := quantizeSchwartzValue (fun p ↦ dyadicXiTheta n (m + 1) r p.2 • a p) u
    let Q_r := quantizeSchwartzValue
      (fun p ↦ dyadicTheta n (m + 1) r p.2 • coordinateDeriv [r] (fun y ↦ a (y, p.2)) p.1) u
    let g_j := quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) v
    let E_r := quantizeSchwartzValue (fun p ↦ dyadicEta n j r p.2 • a p) v
    let D_r := quantizeSchwartzValue
      (fun p ↦ dyadicPsi n j p.2 • coordinateDeriv [r] (fun y ↦ a (y, p.2)) p.1) v
    have hInt_fg := integrable_innerBilinR_of_ae_eq (hB_eq m r u) (hT_eq j v)
    have hInt_Pg := integrable_innerBilinR_of_ae_eq (hP_eq m r u) (hT_eq j v)
    have hInt_Qg := integrable_innerBilinR_of_ae_eq (hG_eq m r u) (hT_eq j v)
    have hInt_fE := integrable_innerBilinR_of_ae_eq (hB_eq m r u) (hE_eq j r v)
    have hInt_fD := integrable_innerBilinR_of_ae_eq (hB_eq m r u) (hD_eq j r v)
    have hf'g_eq : (fun x ↦ innerBilinR (Complex.I • P_r x + Q_r x) (g_j x)) =
        fun x ↦ (-Complex.I) * innerBilinR (P_r x) (g_j x) + innerBilinR (Q_r x) (g_j x) := by
      funext x
      simp [innerBilinR, inner_smul_left]
    have hfg'_eq : (fun x ↦ innerBilinR (f_r x) (Complex.I • E_r x + D_r x)) =
        fun x ↦ Complex.I * innerBilinR (f_r x) (E_r x) + innerBilinR (f_r x) (D_r x) := by
      funext x
      simp [innerBilinR, inner_add_right, inner_smul_right]
    have hf'g_int : Integrable (fun x ↦ innerBilinR (Complex.I • P_r x + Q_r x) (g_j x))
        volume := by
      rw [hf'g_eq]; exact (hInt_Pg.1.const_mul (-Complex.I)).add hInt_Qg.1
    have hfg'_int : Integrable (fun x ↦ innerBilinR (f_r x) (Complex.I • E_r x + D_r x))
        volume := by
      rw [hfg'_eq]; exact (hInt_fE.1.const_mul Complex.I).add hInt_fD.1
    have hEq := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := innerBilinR) hf'g_int hfg'_int hInt_fg.1
      (fun x _ ↦ hasLineDerivAt_quantizeSchwartzValue_smul ha_smooth hρ0 hC₀ hC₁
        (contDiff_dyadicTheta_succ n m r)
        (hasCompactSupport_of_tsupport_subset_dyadicPsi tsupport_mul_subset_right) r u x)
      (fun x _ ↦ hasLineDerivAt_quantizeSchwartzValue_smul ha_smooth hρ0 hC₀ hC₁
        (contDiff_dyadicPsi n j)
        ((dyadicBump n).hasCompactSupport_inhomogeneousLittlewoodPaley j) r v x)
    rw [hf'g_eq, hfg'_eq, integral_add (hInt_fE.1.const_mul Complex.I) hInt_fD.1,
      integral_add (hInt_Pg.1.const_mul (-Complex.I)) hInt_Qg.1,
      integral_const_mul, integral_const_mul] at hEq
    have hBilin (w₁ w₂ : W) : innerBilinR w₁ w₂ = ⟪w₁, w₂⟫_ℂ := rfl
    simp only [hBilin, hInt_fE.2, hInt_fD.2, hInt_Qg.2] at hEq
    linear_combination -hEq
  have hI_inner : Complex.I * ⟪T (m + 1) (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ =
      ∑ r : Fin n, (Complex.I * ⟪Bop m r (u.toLp 2 volume), Eop j r (v.toLp 2 volume)⟫_ℂ +
        ⟪Bop m r (u.toLp 2 volume), Dop j r (v.toLp 2 volume)⟫_ℂ +
        ⟪Gop m r (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ) := by
    rw [hinner_eq]
    simp_rw [hsplit, sum_inner]
    rw [integral_finsetSum, mul_sum]
    · exact sum_congr rfl fun r _ ↦ hibp r
    · exact fun r _ ↦ (integrable_innerBilinR_of_ae_eq (hP_eq m r u) (hT_eq j v)).1
  have hnorm_eq : ‖⟪T (m + 1) (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ‖ =
      ‖Complex.I * ⟪T (m + 1) (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [hnorm_eq, hI_inner]
  refine (norm_sum_le _ _).trans ?_
  have hpow1 : ((2 : ℝ) ^ (m + 1))⁻¹ * (2 : ℝ) ^ j = ((2 : ℝ) ^ (m + 1 - j))⁻¹ := by
    rw [show (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ j * (2 : ℝ) ^ (m + 1 - j) by
      rw [← pow_add, Nat.add_sub_of_le hjk.le], mul_inv, mul_comm ((2 : ℝ) ^ j)⁻¹, mul_assoc,
      inv_mul_cancel₀ (by positivity), mul_one]
  have hpow3 : ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1)) ^ ρ =
      ((2 : ℝ) ^ (m + 1)) ^ (ρ - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one, mul_comm]
  have hpow2 : ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ j) ^ ρ ≤ ((2 : ℝ) ^ (m + 1)) ^ (ρ - 1) := by
    have hle : ((2 : ℝ) ^ j) ^ ρ ≤ ((2 : ℝ) ^ (m + 1)) ^ ρ :=
      Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ one_le_two hjk.le) hρ0
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq hpow3
  have hterm : ∀ r : Fin n,
      ‖Complex.I * ⟪Bop m r (u.toLp 2 volume), Eop j r (v.toLp 2 volume)⟫_ℂ +
        ⟪Bop m r (u.toLp 2 volume), Dop j r (v.toLp 2 volume)⟫_ℂ +
        ⟪Gop m r (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ‖ ≤
      (K₂ * K₁ + K₂ * K₃ + K₄ * M₀) *
        (((2 : ℝ) ^ (m + 1 - j))⁻¹ + ((2 : ℝ) ^ (m + 1)) ^ (ρ - 1)) *
        ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ := by
    intro r
    have hb1 : ‖Complex.I * ⟪Bop m r (u.toLp 2 volume), Eop j r (v.toLp 2 volume)⟫_ℂ‖ ≤
        K₂ * K₁ * ((2 : ℝ) ^ (m + 1 - j))⁻¹ * ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_inner_clm_le (hB_bd m r) (hE_bd j r) _ _).trans_eq ?_
      rw [← hpow1]; ring
    have hb2 : ‖⟪Bop m r (u.toLp 2 volume), Dop j r (v.toLp 2 volume)⟫_ℂ‖ ≤
        K₂ * K₃ * ((2 : ℝ) ^ (m + 1)) ^ (ρ - 1) * ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ := by
      refine (norm_inner_clm_le (hB_bd m r) (hD_bd j r) _ _).trans ?_
      have heq : K₂ * ((2 : ℝ) ^ (m + 1))⁻¹ * (K₃ * ((2 : ℝ) ^ j) ^ ρ) *
          ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ =
          K₂ * K₃ * (((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ j) ^ ρ) *
          ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ := by ring
      rw [heq]; gcongr
    have hb3 : ‖⟪Gop m r (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ‖ ≤
        K₄ * M₀ * ((2 : ℝ) ^ (m + 1)) ^ (ρ - 1) * ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ := by
      refine (norm_inner_clm_le (hG_bd m r) (hT_bd j) _ _).trans_eq ?_
      rw [← hpow3]; ring
    have h123 : K₂ * K₁ * ((2 : ℝ) ^ (m + 1 - j))⁻¹ +
          K₂ * K₃ * ((2 : ℝ) ^ (m + 1)) ^ (ρ - 1) +
          K₄ * M₀ * ((2 : ℝ) ^ (m + 1)) ^ (ρ - 1) ≤
        (K₂ * K₁ + K₂ * K₃ + K₄ * M₀) *
          (((2 : ℝ) ^ (m + 1 - j))⁻¹ + ((2 : ℝ) ^ (m + 1)) ^ (ρ - 1)) := by
      have : 0 ≤ ((2 : ℝ) ^ (m + 1 - j))⁻¹ := by positivity
      have : 0 ≤ ((2 : ℝ) ^ (m + 1)) ^ (ρ - 1) := by positivity
      have : 0 ≤ K₂ * K₁ := mul_nonneg hK₂ hK₁
      have : 0 ≤ K₂ * K₃ := mul_nonneg hK₂ hK₃
      have : 0 ≤ K₄ * M₀ := mul_nonneg hK₄ hM₀
      nlinarith
    refine ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hb3)).trans ?_
    have hmul : 0 ≤ ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h123 hmul]
  refine (sum_le_sum fun r _ ↦ hterm r).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hK_eq]
  apply le_of_eq; ring

omit [CompleteSpace V] [CompleteSpace W] in
private lemma ae_eq_quantizeSchwartzValue_of_hasSum_dyadic
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (ha_cont : Continuous a)
    {C₀ : ℝ} (hC₀ : ∀ x ξ, ‖a (x, ξ)‖ ≤ C₀)
    {T : ℕ → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))}
    {S : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))}
    (hS : ∀ f, HasSum (fun j ↦ T j f) (S f))
    (hT_eq : ∀ j (u : 𝓢(CoordinateSpace n, V)),
      T j (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) u)
    (u : 𝓢(CoordinateSpace n, V)) :
    S (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue a u := by
  obtain ⟨L_abs, hL_abs⟩ := exists_sum_abs_dyadicPsi_le n
  refine Lp.ae_eq_of_hasSum_of_ae_hasSum (hS (u.toLp 2 volume)) ?_
  have hae : ∀ᵐ x ∂volume, ∀ j, (T j (u.toLp 2 volume) : CoordinateSpace n → W) x =
      quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) u x :=
    ae_all_iff.2 fun j ↦ hT_eq j u
  filter_upwards [hae] with x hx
  simp_rw [hx]
  set g : CoordinateSpace n → W := fun ζ ↦ 𝐞 ⟪ζ, x⟫ • a (x, (2 * π) • ζ) (𝓕 u ζ)
  have hg : Integrable g := integrable_quantizeSchwartzValue_integrand (m := 0)
    (ha_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (fun ξ ↦ by simpa using hC₀ x ξ) (𝓕 u)
  have hsum_abs (ζ : CoordinateSpace n) : Summable fun j ↦ |dyadicPsi n j ((2 * π) • ζ)| :=
    summable_of_sum_le (fun _ ↦ abs_nonneg _) fun s ↦ hL_abs s ((2 * π) • ζ)
  have htsum_abs_le (ζ : CoordinateSpace n) :
      ∑' j, |dyadicPsi n j ((2 * π) • ζ)| ≤ L_abs :=
    Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) fun s ↦ hL_abs s ((2 * π) • ζ)
  have hbound_meas : AEStronglyMeasurable
      (fun ζ : CoordinateSpace n ↦ ∑' j, |dyadicPsi n j ((2 * π) • ζ)| * ‖g ζ‖) volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ ?_)
      (.of_forall fun ζ ↦ ((hsum_abs ζ).mul_right ‖g ζ‖).hasSum.tendsto_sum_nat)
    exact (range N).aestronglyMeasurable_fun_sum fun j _ ↦
      (((contDiff_dyadicPsi n j).continuous.comp
        (continuous_const_smul (2 * π))).abs.aestronglyMeasurable).mul hg.norm.1
  have hbound_int : Integrable
      (fun ζ : CoordinateSpace n ↦ ∑' j, |dyadicPsi n j ((2 * π) • ζ)| * ‖g ζ‖) volume := by
    refine (hg.norm.const_mul (L_abs : ℝ)).mono' hbound_meas (.of_forall fun ζ ↦ ?_)
    rw [tsum_mul_right, Real.norm_of_nonneg
      (mul_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (htsum_abs_le ζ) (norm_nonneg _)
  rw [quantizeSchwartzValue_def]
  simp_rw [show ∀ j, quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) u x =
      ∫ ζ, dyadicPsi n j ((2 * π) • ζ) • g ζ from fun j ↦ by
    rw [quantizeSchwartzValue_def]
    congr 1; funext ζ
    simp only [g, smul_apply, smul_comm (𝐞 ⟪ζ, x⟫)]]
  exact hasSum_integral_of_dominated_convergence
    (fun j ζ ↦ |dyadicPsi n j ((2 * π) • ζ)| * ‖g ζ‖)
    (fun j ↦ ((contDiff_dyadicPsi n j).continuous.comp
      (continuous_const_smul (2 * π))).aestronglyMeasurable.smul hg.1)
    (fun j ↦ .of_forall fun ζ ↦ by rw [norm_smul, Real.norm_eq_abs])
    (.of_forall fun ζ ↦ (hsum_abs ζ).mul_right ‖g ζ‖)
    hbound_int
    (.of_forall fun ζ ↦ by
      simpa only [one_smul, dyadicPsi, g] using
        ((dyadicBump n).hasSum_inhomogeneousLittlewoodPaley ((2 * π) • ζ)).smul_const (g ζ))

private lemma exists_localized_op_family {m ρ : ℝ} (hρ1 : ρ ≤ 1)
    {f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (hf_bd : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β f x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m + ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2))
    (jIdx : ℕ → ℕ) (χ : ℕ → Fin n → CoordinateSpace n → ℝ) (B : ℝ) (S : ℕ → ℝ)
    (hχ : ∀ k r, ContDiff ℝ ∞ (χ k r))
    (hsub : ∀ k r, tsupport (χ k r) ⊆ tsupport (dyadicPsi n (jIdx k)))
    (hB0 : 0 ≤ B) (hS0 : ∀ k, 0 ≤ S k)
    (hχ_bd : ∀ k r, ∀ i ≤ 4 * n, ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (χ k r) ξ‖ ≤ B * S k * ((2 : ℝ) ^ (jIdx k))⁻¹ ^ i) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃ Op : ℕ → Fin n → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
        (∀ k r, ‖Op k r‖ ≤ K * S k * ((2 : ℝ) ^ (jIdx k)) ^ m) ∧
        (∀ k r (u : 𝓢(CoordinateSpace n, V)),
          Op k r (u.toLp 2 volume) =ᵐ[volume]
            quantizeSchwartzValue (fun p ↦ χ k r p.2 • f p) u) := by
  obtain ⟨C, hC0, hLoc⟩ := exists_quantize_localized_Lp_bound hρ1 hf hf_bd
  choose Op hnorm heq using fun k r ↦
    hLoc (jIdx k) (χ k r) B (S k) (hχ k r) (hsub k r) hB0 (hS0 k) (hχ_bd k r)
  exact ⟨C * B, mul_nonneg hC0 hB0, Op, hnorm, heq⟩

private lemma exists_localized_dx_op_family {ρ : ℝ} (hρ1 : ρ ≤ 1)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (ha_smooth : ContDiff ℝ ∞ a)
    (ha_bd : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2))
    (jIdx : ℕ → ℕ) (χ : ℕ → Fin n → CoordinateSpace n → ℝ) (B : ℝ) (S : ℕ → ℝ)
    (hχ : ∀ k r, ContDiff ℝ ∞ (χ k r))
    (hsub : ∀ k r, tsupport (χ k r) ⊆ tsupport (dyadicPsi n (jIdx k)))
    (hB0 : 0 ≤ B) (hS0 : ∀ k, 0 ≤ S k)
    (hχ_bd : ∀ k r, ∀ i ≤ 4 * n, ∀ ξ : CoordinateSpace n,
      ‖iteratedFDeriv ℝ i (χ k r) ξ‖ ≤ B * S k * ((2 : ℝ) ^ (jIdx k))⁻¹ ^ i) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∃ Op : ℕ → Fin n → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
        (∀ k r, ‖Op k r‖ ≤ K * S k * ((2 : ℝ) ^ (jIdx k)) ^ ρ) ∧
        (∀ k r (u : 𝓢(CoordinateSpace n, V)),
          Op k r (u.toLp 2 volume) =ᵐ[volume]
            quantizeSchwartzValue
              (fun p ↦ χ k r p.2 • coordinateDeriv [r] (fun y ↦ a (y, p.2)) p.1) u) := by
  have ha_dx_bd (r : Fin n) : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β (fun p ↦ coordinateDeriv [r] (fun y ↦ a (y, p.2)) p.1) x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((ρ + ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2) := by
    intro α β
    obtain ⟨C, hC0, hC⟩ := ha_bd (α ++ [r]) β
    refine ⟨C, hC0, fun x ξ ↦ ?_⟩
    rw [mixedDeriv_coordinateDeriv_fst ha_smooth α β r x ξ]
    simpa [List.length_append, mul_add, add_comm, add_left_comm, add_assoc] using hC x ξ
  choose Cdx hCdx0 hLoc_dx using fun r : Fin n ↦
    exists_quantize_localized_Lp_bound hρ1 (ha_smooth.coordinateDeriv_fst [r]) (ha_dx_bd r)
  set Cdx_max : ℝ := ∑ r : Fin n, Cdx r
  have hCdx_max0 : 0 ≤ Cdx_max := sum_nonneg fun r _ ↦ hCdx0 r
  have hCdx_le (r : Fin n) : Cdx r ≤ Cdx_max :=
    single_le_sum (f := Cdx) (fun s _ ↦ hCdx0 s) (mem_univ r)
  choose Op hnorm heq using fun k r ↦
    hLoc_dx r (jIdx k) (χ k r) B (S k) (hχ k r) (hsub k r) hB0 (hS0 k) (hχ_bd k r)
  refine ⟨Cdx_max * B, mul_nonneg hCdx_max0 hB0, Op, fun k r ↦ (hnorm k r).trans ?_, heq⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCdx_le r) hB0) (hS0 k))
    (Real.rpow_nonneg (pow_nonneg zero_le_two _) _)

private lemma exists_left_almost_orthogonal_dyadic {ρ M₀ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hM₀ : 0 ≤ M₀) {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_smooth : ContDiff ℝ ∞ a)
    (ha_bd : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2))
    {T : ℕ → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
      Lp W 2 (volume : Measure (CoordinateSpace n))}
    (hT_bd : ∀ j, ‖T j‖ ≤ M₀)
    (hT_eq : ∀ j (u : 𝓢(CoordinateSpace n, V)),
      T j (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : ℕ, j < k → ∀ (u v : 𝓢(CoordinateSpace n, V)),
      ‖⟪T k (u.toLp 2 volume), T j (v.toLp 2 volume)⟫_ℂ‖ ≤
        C * (((2 : ℝ) ^ (k - j))⁻¹ + ((2 : ℝ) ^ k) ^ (ρ - 1)) *
          ‖u.toLp 2 volume‖ * ‖v.toLp 2 volume‖ := by
  have ha_bd0 : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((0 + ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2) := by
    simpa only [zero_add] using ha_bd
  obtain ⟨Bψ, hBψ0, hBψ⟩ := exists_bound_iteratedFDeriv_dyadicPsi n (4 * n)
  obtain ⟨Bη, hBη0, hBη⟩ := exists_bound_iteratedFDeriv_dyadicEta n (4 * n)
  obtain ⟨Bθ, hBθ0, hBθ⟩ := exists_bound_iteratedFDeriv_dyadicTheta_succ n (4 * n)
  obtain ⟨Bξθ, hBξθ0, hBξθ⟩ := exists_bound_iteratedFDeriv_dyadicXiTheta_succ n (4 * n)
  obtain ⟨K₁, hK₁, Eop, hE_norm, hE_eq⟩ := exists_localized_op_family hρ1 ha_smooth ha_bd0
    (fun j ↦ j) (fun j r ↦ dyadicEta n j r) Bη (fun j ↦ (2 : ℝ) ^ j)
    (fun j r ↦ contDiff_dyadicEta n j r) (fun _ _ ↦ tsupport_mul_subset_right)
    hBη0 (fun _ ↦ pow_nonneg zero_le_two _) (fun j r ↦ hBη r j)
  obtain ⟨K₂, hK₂, Bop, hB_norm, hB_eq⟩ := exists_localized_op_family hρ1 ha_smooth ha_bd0
    (fun m ↦ m + 1) (fun m r ↦ dyadicTheta n (m + 1) r) Bθ (fun m ↦ ((2 : ℝ) ^ (m + 1))⁻¹)
    (fun m r ↦ contDiff_dyadicTheta_succ n m r) (fun _ _ ↦ tsupport_mul_subset_right)
    hBθ0 (fun _ ↦ inv_nonneg.2 (pow_nonneg zero_le_two _)) (fun m r ↦ hBθ r m)
  obtain ⟨_, _, Pop, _, hP_eq⟩ := exists_localized_op_family hρ1 ha_smooth ha_bd0
    (fun m ↦ m + 1) (fun m r ↦ dyadicXiTheta n (m + 1) r) Bξθ (fun _ ↦ 1)
    (fun m r ↦ contDiff_dyadicXiTheta_succ n m r)
    (fun _ _ ↦ tsupport_mul_subset_right.trans tsupport_mul_subset_right)
    hBξθ0 (fun _ ↦ zero_le_one) (fun m r ↦ hBξθ r m)
  obtain ⟨K₃, hK₃, Dop, hD_norm, hD_eq⟩ := exists_localized_dx_op_family hρ1 ha_smooth ha_bd
    (fun j ↦ j) (fun j _ ↦ dyadicPsi n j) Bψ (fun _ ↦ 1) (fun j _ ↦ contDiff_dyadicPsi n j)
    (fun _ _ ↦ Set.Subset.rfl) hBψ0 (fun _ ↦ zero_le_one) (fun j _ ↦ hBψ j)
  obtain ⟨K₄, hK₄, Gop, hG_norm, hG_eq⟩ := exists_localized_dx_op_family hρ1 ha_smooth ha_bd
    (fun m ↦ m + 1) (fun m r ↦ dyadicTheta n (m + 1) r) Bθ (fun m ↦ ((2 : ℝ) ^ (m + 1))⁻¹)
    (fun m r ↦ contDiff_dyadicTheta_succ n m r) (fun _ _ ↦ tsupport_mul_subset_right)
    hBθ0 (fun _ ↦ inv_nonneg.2 (pow_nonneg zero_le_two _)) (fun m r ↦ hBθ r m)
  have hE_bd (j : ℕ) (r : Fin n) : ‖Eop j r‖ ≤ K₁ * (2 : ℝ) ^ j := by
    simpa only [Real.rpow_zero, mul_one] using hE_norm j r
  have hB_bd (m : ℕ) (r : Fin n) : ‖Bop m r‖ ≤ K₂ * ((2 : ℝ) ^ (m + 1))⁻¹ := by
    simpa only [Real.rpow_zero, mul_one] using hB_norm m r
  have hD_bd (j : ℕ) (r : Fin n) : ‖Dop j r‖ ≤ K₃ * ((2 : ℝ) ^ j) ^ ρ := by
    simpa only [mul_one] using hD_norm j r
  have hG_bd (m : ℕ) (r : Fin n) :
      ‖Gop m r‖ ≤ K₄ * ((2 : ℝ) ^ (m + 1))⁻¹ * ((2 : ℝ) ^ (m + 1)) ^ ρ := hG_norm m r
  obtain ⟨C₀, -, hC₀⟩ := ha_bd [] []
  obtain ⟨C₁, -, hC₁⟩ := (iteratedFDeriv_bounds_of_mixedDeriv ha_smooth ha_bd0 1).1
  have hC₀' : ∀ x ξ, ‖a (x, ξ)‖ ≤ C₀ := fun x ξ ↦ by
    simpa only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, mul_zero, sub_self, zero_div,
      Real.rpow_zero, mul_one] using hC₀ x ξ
  have hC₁' : ∀ x ξ, ‖iteratedFDeriv ℝ 1 (fun y ↦ a (y, ξ)) x‖ ≤
      C₁ * (1 + ‖ξ‖ ^ 2) ^ (ρ / 2) := fun x ξ ↦ by
    simpa only [zero_add, Nat.cast_one, mul_one] using hC₁ x ξ
  have hK₅ : 0 ≤ (n : ℝ) * (K₂ * K₁ + K₂ * K₃ + K₄ * M₀) :=
    mul_nonneg (Nat.cast_nonneg n)
      (add_nonneg (add_nonneg (mul_nonneg hK₂ hK₁) (mul_nonneg hK₂ hK₃)) (mul_nonneg hK₄ hM₀))
  exact ⟨(n : ℝ) * (K₂ * K₁ + K₂ * K₃ + K₄ * M₀), hK₅, fun j k hjk u v ↦
    norm_inner_dyadic_le hρ0 hM₀ hK₁ hK₂ hK₃ hK₄ ha_smooth hC₀' hC₁'
      hT_bd hE_bd hB_bd hD_bd hG_bd rfl hT_eq hE_eq hB_eq hP_eq hD_eq hG_eq hjk u v⟩

private lemma exists_dyadic_quantize_family {ρ : ℝ} (hρ1 : ρ ≤ 1)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_smooth : ContDiff ℝ ∞ a)
    (ha_bd : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ∃ T : ℕ → Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
        (∀ j, ‖T j‖ ≤ M₀) ∧
        (∀ j (u : 𝓢(CoordinateSpace n, V)),
          T j (u.toLp 2 volume) =ᵐ[volume]
            quantizeSchwartzValue (fun p ↦ dyadicPsi n j p.2 • a p) u) := by
  have ha_bd0 : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((0 + ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2) := by
    simpa only [zero_add] using ha_bd
  obtain ⟨Ca, hCa0, hLoc_a⟩ := exists_quantize_localized_Lp_bound hρ1 ha_smooth ha_bd0
  obtain ⟨Bψ, hBψ0, hBψ⟩ := exists_bound_iteratedFDeriv_dyadicPsi n (4 * n)
  choose T hT_norm hT_eq using fun j : ℕ ↦
    hLoc_a j (dyadicPsi n j) Bψ 1 (contDiff_dyadicPsi n j) Set.Subset.rfl hBψ0 zero_le_one (hBψ j)
  exact ⟨Ca * Bψ, mul_nonneg hCa0 hBψ0, T,
    fun j ↦ by simpa only [mul_one, Real.rpow_zero] using hT_norm j, hT_eq⟩

/-- **Calderón–Vaillancourt theorem for `S^0_{ρ, ρ}` (`0 ≤ ρ < 1`)**. Any smooth uniform symbol
`a ∈ S^0_{ρ, ρ}(ℝⁿ; 𝓛(V, W))` extends from Schwartz space to a bounded operator
`L²(ℝⁿ; V) →L[ℂ] L²(ℝⁿ; W)`. -/
theorem exists_quantize_rhoRho_Lp {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha_smooth : ContDiff ℝ ∞ a)
    (ha_bd : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : CoordinateSpace n,
      ‖mixedDeriv α β a x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((ρ * (α.length : ℝ) - ρ * (β.length : ℝ)) / 2)) :
    ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, V),
        T (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue a u := by
  obtain ⟨M₀, hM₀, T, hT_bd, hT_eq⟩ := exists_dyadic_quantize_family hρ1.le ha_smooth ha_bd
  obtain ⟨A₂, hA₂0, hRight⟩ := right_almost_orthogonal_dyadic hM₀ hT_bd hT_eq
  obtain ⟨C_orth, hC_orth0, hLeft_inner⟩ :=
    exists_left_almost_orthogonal_dyadic hρ0 hρ1.le hM₀ ha_smooth ha_bd hT_bd hT_eq
  have hLeft_lt : ∀ j k : ℕ, j < k →
      ‖adjoint (T j) ∘L T k‖ ≤ C_orth * (((2 : ℝ) ^ (k - j))⁻¹ + ((2 : ℝ) ^ k) ^ (ρ - 1)) :=
    fun j k hjk ↦ opNorm_le_of_inner_toLp
      (mul_nonneg hC_orth0 (add_nonneg (inv_nonneg.2 (pow_nonneg zero_le_two _))
        (Real.rpow_nonneg (pow_nonneg zero_le_two _) _))) fun u v ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
      exact hLeft_inner j k hjk u v
  obtain ⟨S, hS⟩ :=
    exists_hasSum_of_dyadic_bounds hρ0 hρ1 hM₀ hA₂0 hC_orth0 hT_bd hRight hLeft_lt
  obtain ⟨C₀, -, hC₀⟩ := ha_bd [] []
  have hC₀' : ∀ x ξ, ‖a (x, ξ)‖ ≤ C₀ := fun x ξ ↦ by
    simpa only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, mul_zero, sub_self, zero_div,
      Real.rpow_zero, mul_one] using hC₀ x ξ
  exact ⟨S, fun u ↦
    ae_eq_quantizeSchwartzValue_of_hasSum_dyadic ha_smooth.continuous hC₀' hS hT_eq u⟩

end MainTheorem

end TauCeti
