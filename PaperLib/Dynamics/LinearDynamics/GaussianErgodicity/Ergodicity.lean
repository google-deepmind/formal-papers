module

public import PaperLib.Dynamics.LinearDynamics.FrequentHypercyclicity
public import PaperLib.Dynamics.LinearDynamics.GaussianErgodicity.Selection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Probability.Distributions.HilbertGaussian
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Positive

/-!
# Bayart–Grivaux Gaussian Ergodicity Theorem

This module proves the Bayart–Grivaux Gaussian ergodicity theorem: every continuous
$\mathbb{C}$-linear operator on a separable complex Hilbert space admitting a perfectly spanning
set of unimodular eigenvectors supports a full-support centered complex Gaussian invariant ergodic
Borel probability measure, and is consequently frequently hypercyclic with a full-measure set of
frequently hypercyclic vectors.

## Main declarations

- `Dynamics.measure_prod_diagonal_eq_zero`: the diagonal of `Circle × Circle` has product measure
  zero under any atomless probability measure.
- `Dynamics.tendsto_cesaro_doubleIntegral_circle`: Cesàro averages of
  $\iint (\overline{\mu}\nu)^n h(\mu, \nu) \, d(\sigma \otimes \sigma)$ converge to $0$ for
  integrable $h$ and atomless probability $\sigma$.
- `Dynamics.tendsto_cesaro_norm_sq_integral_circle`: Cesàro averages of
  $\left|\int \overline{\mu}^n \varphi(\mu) \, d\sigma(\mu)\right|^2$ converge to $0$ for
  integrable $\varphi$ and atomless probability $\sigma$.
- `Dynamics.exists_complexGaussian_ergodic_of_perfectlySpanning`: Bayart–Grivaux theorem producing
  a full-support complex Gaussian invariant ergodic Borel probability measure.
- `Dynamics.exists_complexGaussian_ae_isFrequentlyHypercyclicVector_of_perfectlySpanning`:
  full-support complex Gaussian invariant ergodic Borel probability measure whose almost every
  vector is frequently hypercyclic.
- `Dynamics.isFrequentlyHypercyclic_of_perfectlySpanning`: frequent hypercyclicity from a perfectly
  spanning set of unimodular eigenvectors.
- `Dynamics.exists_complexGaussian_ergodic_l2Nat`: positive infinite-dimensional realization on
  $\ell^2(\mathbb{N}, \mathbb{C})$.
- `Dynamics.not_exists_openPos_ergodic_id_complex`: negative witness on $\mathbb{C}$ for
  $\mathrm{id}_{\mathbb{C}}$.

## References

* Vincent Béhani, *Linear dynamics of an operator associated to the Collatz map*,
  arXiv:2303.03203 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Dynamics

/-! ### 1. Atomless Wiener Cesàro Decay on `Circle × Circle` -/

section AtomlessWienerCesaro

private lemma circle_star_mul_self (μ : Circle) : star (μ : ℂ) * (μ : ℂ) = 1 := by
  have h : Complex.normSq (μ : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  simpa [Complex.star_def, mul_comm, h] using Complex.mul_conj (μ : ℂ)

private lemma circle_star_mul_ne_one {μ ν : Circle} (hne : μ ≠ ν) :
    star (μ : ℂ) * (ν : ℂ) ≠ 1 := by
  intro h
  have h1 : (μ : ℂ) * (star (μ : ℂ) * (ν : ℂ)) = (μ : ℂ) * 1 := congrArg ((μ : ℂ) * ·) h
  rw [← mul_assoc, mul_comm (μ : ℂ) (star (μ : ℂ)), circle_star_mul_self, one_mul, mul_one] at h1
  exact hne (Circle.coe_injective h1.symm)

private lemma norm_cesaro_circle_le_one (N : ℕ) (p : Circle × Circle) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n‖ ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ n ∈ Finset.range N, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n‖ ≤ (N : ℝ) := by
      calc ‖∑ n ∈ Finset.range N, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n‖
          ≤ ∑ n ∈ Finset.range N, ‖(star (p.1 : ℂ) * (p.2 : ℂ)) ^ n‖ := norm_sum_le _ _
        _ = ∑ _n ∈ Finset.range N, (1 : ℝ) := Finset.sum_congr rfl fun n _ ↦ by
            simp [norm_pow, Circle.norm_coe]
        _ = (N : ℝ) := by simp
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n‖
        ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hNpos.ne'

private lemma tendsto_cesaro_circle_of_ne {p : Circle × Circle} (hne : p.1 ≠ p.2) :
    Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n)
      atTop (𝓝 (0 : ℂ)) := by
  set z : ℂ := star (p.1 : ℂ) * (p.2 : ℂ)
  have hz_ne : z ≠ 1 := circle_star_mul_ne_one hne
  have hz_norm : ‖z‖ = 1 := by simp [z, Circle.norm_coe]
  have hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * (2 / ‖z - 1‖)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 / ‖z - 1‖)
  refine squeeze_zero_norm (fun N ↦ ?_) hlim
  rw [geom_sum_eq hz_ne, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
  calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num

/-- Under the product measure $\sigma \otimes \sigma$ of an atomless Borel probability measure
$\sigma$ on `Circle`, the diagonal $\{(\mu, \nu) \mid \mu = \nu\}$ has measure zero. -/
theorem measure_prod_diagonal_eq_zero (σ : Measure Circle)
    [IsProbabilityMeasure σ] [NullSingletonClass σ] :
    (σ.prod σ) {p : Circle × Circle | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : Circle × Circle | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hmeas]
  have hslice (μ : Circle) : Prod.mk μ ⁻¹' {p : Circle × Circle | p.1 = p.2} = {μ} := by
    ext ν; simp [eq_comm]
  simp [hslice]

/-- **Atomless Wiener Cesàro decay (product form)**: for an atomless Borel probability measure
$\sigma$ on `Circle` and any $h \in L^1(\mathrm{Circle}^2, \sigma \otimes \sigma)$, the Cesàro
averages of $\iint (\overline{\mu}\nu)^n h(\mu, \nu)\, d(\sigma \otimes \sigma)$ converge to $0$. -/
theorem tendsto_cesaro_doubleIntegral_circle {σ : Measure Circle}
    [IsProbabilityMeasure σ] [NullSingletonClass σ] {h : Circle × Circle → ℂ}
    (hh : Integrable h (σ.prod σ)) :
    Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        ∫ p : Circle × Circle, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n * h p ∂(σ.prod σ))
      atTop (𝓝 (0 : ℂ)) := by
  let K : ℕ → Circle × Circle → ℂ := fun N p ↦
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n
  have hK_cont (N : ℕ) : Continuous (K N) := by fun_prop
  have hterm_int (n : ℕ) :
      Integrable (fun p : Circle × Circle ↦ (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n * h p) (σ.prod σ) := by
    have hcont : Continuous fun p : Circle × Circle ↦ (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n := by
      fun_prop
    refine hh.norm.mono' (hcont.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)
    simp [norm_pow, Circle.norm_coe]
  have hEq (N : ℕ) :
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          ∫ p : Circle × Circle, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n * h p ∂(σ.prod σ) =
        ∫ p : Circle × Circle, K N p * h p ∂(σ.prod σ) := by
    rw [← integral_finsetSum _ fun n _ ↦ hterm_int n, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp [K, Finset.sum_mul, mul_assoc]
  simp_rw [hEq]
  have hae_ne : ∀ᵐ p : Circle × Circle ∂(σ.prod σ), p.1 ≠ p.2 :=
    ae_iff.mpr (by simpa [Classical.not_not] using measure_prod_diagonal_eq_zero σ)
  have hdom : Tendsto (fun N : ℕ ↦ ∫ p : Circle × Circle, K N p * h p ∂(σ.prod σ))
      atTop (𝓝 (∫ _p : Circle × Circle, (0 : ℂ) ∂(σ.prod σ))) := by
    refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖h p‖)
      (fun N ↦ (hK_cont N).aestronglyMeasurable.mul hh.aestronglyMeasurable) hh.norm
      (fun N ↦ Eventually.of_forall fun p ↦ ?_) ?_
    · rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (norm_cesaro_circle_le_one N p) (norm_nonneg _)).trans_eq
        (one_mul _)
    · filter_upwards [hae_ne] with p hp
      simpa [K] using (tendsto_cesaro_circle_of_ne hp).mul_const (h p)
  simpa using hdom

/-- **Atomless Wiener Cesàro decay (squared modulus form)**: for an atomless Borel probability
measure $\sigma$ on `Circle` and any $\varphi \in L^1(\mathrm{Circle}, \sigma)$, the Cesàro
averages of $\left|\int \overline{\mu}^n \varphi(\mu)\, d\sigma(\mu)\right|^2$ converge to $0$. -/
theorem tendsto_cesaro_norm_sq_integral_circle {σ : Measure Circle}
    [IsProbabilityMeasure σ] [NullSingletonClass σ] {φ : Circle → ℂ} (hφ : Integrable φ σ) :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
        ‖∫ μ : Circle, (star (μ : ℂ)) ^ n * φ μ ∂σ‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
  let h : Circle × Circle → ℂ := fun p ↦ φ p.1 * star (φ p.2)
  have hφ_conj : Integrable (fun ν : Circle ↦ star (φ ν)) σ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ
  have hh : Integrable h (σ.prod σ) := hφ.mul_prod hφ_conj
  have hterm (n : ℕ) :
      ((‖∫ μ : Circle, (star (μ : ℂ)) ^ n * φ μ ∂σ‖ ^ 2 : ℝ) : ℂ) =
        ∫ p : Circle × Circle, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n * h p ∂(σ.prod σ) := by
    set I_n : ℂ := ∫ μ : Circle, (star (μ : ℂ)) ^ n * φ μ ∂σ
    have hconj : star I_n = ∫ ν : Circle, (ν : ℂ) ^ n * star (φ ν) ∂σ := by
      have h1 : star I_n = ∫ ν : Circle, star ((star (ν : ℂ)) ^ n * φ ν) ∂σ := by
        simpa [I_n, Complex.star_def] using (integral_conj (f := fun μ : Circle ↦
          (star (μ : ℂ)) ^ n * φ μ) (μ := σ)).symm
      rw [h1]
      refine integral_congr_ae (Eventually.of_forall fun ν ↦ ?_)
      simp [mul_comm]
    have hsq : ((‖I_n‖ ^ 2 : ℝ) : ℂ) = I_n * star I_n := by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    rw [hsq, hconj, ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only [h]; rw [mul_pow]; ring
  have hlim := (Complex.continuous_re.tendsto (0 : ℂ)).comp
    (tendsto_cesaro_doubleIntegral_circle hh)
  refine hlim.congr fun N ↦ ?_
  have hcast :
      (((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          ‖∫ μ : Circle, (star (μ : ℂ)) ^ n * φ μ ∂σ‖ ^ 2 : ℝ) : ℂ) =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          ∫ p : Circle × Circle, (star (p.1 : ℂ) * (p.2 : ℂ)) ^ n * h p ∂(σ.prod σ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ hterm n
  dsimp only [Function.comp_apply]
  rw [← hcast, Complex.ofReal_re]

end AtomlessWienerCesaro

/-! ### 2. Elementary Real Inequalities and Gaussian Ergodicity Criterion -/

section RealHelpers

private def natDist (n k : ℕ) : ℕ := (n - k) + (k - n)

private lemma natDist_comm (n k : ℕ) : natDist n k = natDist k n := by unfold natDist; omega

private lemma natDist_self (n : ℕ) : natDist n n = 0 := by unfold natDist; omega

private lemma natDist_of_le {n k : ℕ} (h : k ≤ n) : natDist n k = n - k := by unfold natDist; omega

private lemma exp_neg_mul_exp_sub_one_le_abs {C t : ℝ} (ht : t ≤ C) :
    Real.exp (-C) * (Real.exp t - 1) ≤ |t| := by
  have hpos : 0 < Real.exp (-C) := Real.exp_pos (-C)
  by_cases ht0 : t ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hpos.le
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht0))).trans (abs_nonneg t)
  · push Not at ht0
    have h1 : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    have h2 : Real.exp t - 1 ≤ t * Real.exp t := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
      have hlhs : Real.exp t * (1 - Real.exp (-t)) = Real.exp t - 1 := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have h3 : t * Real.exp t ≤ t * Real.exp C :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) ht0.le
    have h4 : Real.exp (-C) * (Real.exp t - 1) ≤ Real.exp (-C) * (t * Real.exp C) :=
      mul_le_mul_of_nonneg_left (h2.trans h3) hpos.le
    have hrhs : Real.exp (-C) * (t * Real.exp C) = t := by
      rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [abs_of_pos ht0]; linarith

private lemma sum_natDist_le_two_mul {a : ℕ → ℝ} (ha : ∀ d, 0 ≤ a d) (N : ℕ) :
    ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, a (natDist n k) ≤
      2 * (N : ℝ) * ∑ d ∈ Finset.range N, a d := by
  have hrow (k : ℕ) (hk : k ∈ Finset.range N) :
      ∑ n ∈ Finset.range N, a (natDist n k) ≤ 2 * ∑ d ∈ Finset.range N, a d := by
    have hkN : k < N := Finset.mem_range.mp hk
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (· < k)]
    have hlt : ∑ n ∈ (Finset.range N).filter (· < k), a (natDist n k) ≤
        ∑ d ∈ Finset.range N, a d := by
      have himg : ∑ n ∈ (Finset.range N).filter (· < k), a (natDist n k) =
          ∑ d ∈ ((Finset.range N).filter (· < k)).image (k - ·), a d := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [natDist_comm, natDist_of_le (Finset.mem_filter.mp hn).2.le]
        · intro x hx y hy hxy
          have hx' : x < k := (Finset.mem_filter.mp hx).2
          have hy' : y < k := (Finset.mem_filter.mp hy).2
          dsimp only at hxy; omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun d _ _ ↦ ha d)
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
      have hnk : n < k := (Finset.mem_filter.mp hn).2
      exact Finset.mem_range.mpr (by omega)
    have hge : ∑ n ∈ (Finset.range N).filter (fun n ↦ ¬ n < k), a (natDist n k) ≤
        ∑ d ∈ Finset.range N, a d := by
      have himg : ∑ n ∈ (Finset.range N).filter (fun n ↦ ¬ n < k), a (natDist n k) =
          ∑ d ∈ ((Finset.range N).filter (fun n ↦ ¬ n < k)).image (· - k), a d := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [natDist_of_le (not_lt.mp (Finset.mem_filter.mp hn).2)]
        · intro x hx y hy hxy
          have hx' : k ≤ x := not_lt.mp (Finset.mem_filter.mp hx).2
          have hy' : k ≤ y := not_lt.mp (Finset.mem_filter.mp hy).2
          dsimp only at hxy; omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) (fun d _ _ ↦ ha d)
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
      have hnN : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_range.mpr (by omega)
    linarith
  calc ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, a (natDist n k)
      ≤ ∑ _k ∈ Finset.range N, (2 * ∑ d ∈ Finset.range N, a d) := Finset.sum_le_sum hrow
    _ = 2 * (N : ℝ) * ∑ d ∈ Finset.range N, a d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma tendsto_cesaro_of_sq_tendsto {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hab : ∀ n, a n ≤ b n)
    (hlim : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, b n ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) atTop (𝓝 0) := by
  have hsq_le (N : ℕ) :
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, b n ^ 2 := by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ ↦ (1 : ℝ)) a
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one] at hcs
      have hsum_le : ∑ n ∈ Finset.range N, a n ^ 2 ≤ ∑ n ∈ Finset.range N, b n ^ 2 :=
        Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (ha n) (hab n) 2
      have h1 : (∑ n ∈ Finset.range N, a n) ^ 2 ≤ (N : ℝ) * ∑ n ∈ Finset.range N, b n ^ 2 :=
        hcs.trans (mul_le_mul_of_nonneg_left hsum_le hNpos.le)
      calc ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) ^ 2
          = (N : ℝ)⁻¹ ^ 2 * (∑ n ∈ Finset.range N, a n) ^ 2 := mul_pow _ _ _
        _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ n ∈ Finset.range N, b n ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, b n ^ 2 := by field_simp [hNpos.ne']
  have hsq_lim : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, a n) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le hlim
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun N ↦ Real.sqrt_sq (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun n _ ↦ ha n))

end RealHelpers

section RealHilbertHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma adjoint_pow_inner {A A_adj : E →L[ℝ] E}
    (hadj : ∀ z u : E, inner ℝ (A z) u = inner ℝ z (A_adj u)) (n : ℕ) (z u : E) :
    inner ℝ ((A ^ n) z) u = inner ℝ z ((A_adj ^ n) u) := by
  induction n generalizing z u with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, hadj, ih, pow_succ, mul_apply_eq_comp]

private lemma norm_cesaro_exp_le_one (A : E →L[ℝ] E) (u : E) (N : ℕ) (z : E) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
      Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I)‖ ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    calc ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
            Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I)‖
        = (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N,
            Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I)‖ := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
            ‖Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (N : ℝ)⁻¹ * (N : ℝ) := by simp [Complex.norm_exp_ofReal_mul_I]
      _ = 1 := inv_mul_cancel₀ hNpos.ne'

private lemma abs_inner_cov_pow_le {R A_adj : E →L[ℝ] E} (hR_pos : R.IsPositive)
    (hcov_shift : ∀ u n k,
      inner ℝ (R ((A_adj ^ n) u)) ((A_adj ^ k) u) =
        inner ℝ (R ((A_adj ^ (natDist n k)) u)) u)
    (u : E) (d : ℕ) :
    |inner ℝ (R ((A_adj ^ d) u)) u| ≤ inner ℝ (R u) u := by
  set x : E := (A_adj ^ d) u
  have hxx : inner ℝ (R x) x = inner ℝ (R u) u := by
    simpa [x, natDist_self] using hcov_shift u d d
  have hsym : inner ℝ (R u) x = inner ℝ (R x) u :=
    (hR_pos.isSymmetric u x).trans (real_inner_comm (R x) u)
  have h1 : 0 ≤ inner ℝ (R (x + u)) (x + u) := by simpa using hR_pos.re_inner_nonneg_left (x + u)
  have h2 : 0 ≤ inner ℝ (R (x - u)) (x - u) := by simpa using hR_pos.re_inner_nonneg_left (x - u)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    hxx, hsym] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end RealHilbertHelpers

section RealHilbertGaussianErgodicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

private lemma measurePreserving_hilbertGaussian {R A A_adj : E →L[ℝ] E}
    (hR_pos : R.IsPositive)
    (hR_tc : R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge E E).finiteSubmodule)
    (hadj : ∀ z u : E, inner ℝ (A z) u = inner ℝ z (A_adj u))
    (hinv : ∀ u : E, inner ℝ (R (A_adj u)) (A_adj u) = inner ℝ (R u) u) :
    MeasurePreserving A (hilbertGaussian (0 : E) R) (hilbertGaussian (0 : E) R) := by
  let m := hilbertGaussian (0 : E) R
  refine ⟨A.continuous.measurable, ?_⟩
  have : IsProbabilityMeasure (m.map A) :=
    (Measure.isProbabilityMeasure_map_iff A.continuous.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_apply, integral_map A.continuous.measurable.aemeasurable (by fun_prop)]
  simp_rw [hadj]
  change charFun m (A_adj u) = charFun m u
  simp [m, charFun_hilbertGaussian 0 hR_pos hR_tc, hinv u]

private lemma integral_norm_sq_cesaro_char_eq {R A A_adj : E →L[ℝ] E}
    (hR_pos : R.IsPositive)
    (hR_tc : R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge E E).finiteSubmodule)
    (hadj : ∀ z u : E, inner ℝ (A z) u = inner ℝ z (A_adj u))
    (hcov_shift : ∀ u n k,
      inner ℝ (R ((A_adj ^ n) u)) ((A_adj ^ k) u) =
        inner ℝ (R ((A_adj ^ (natDist n k)) u)) u)
    (u : E) {N : ℕ} (hN : 1 ≤ N) :
    ∫ z : E, ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N,
        Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I)) -
        charFun (hilbertGaussian (0 : E) R) u‖ ^ 2 ∂(hilbertGaussian (0 : E) R) =
      (N : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (Real.exp (-inner ℝ (R u) u) *
          (Real.exp (inner ℝ (R ((A_adj ^ (natDist n k)) u)) u) - 1)) := by
  let m := hilbertGaussian (0 : E) R
  let a : ℕ → ℝ := fun d ↦ inner ℝ (R ((A_adj ^ d) u)) u
  let C : ℝ := inner ℝ (R u) u
  let e : ℕ → E → ℂ := fun n z ↦ Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I)
  let S : E → ℂ := fun z ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, e n z
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hchar (v : E) : charFun m v = ((Real.exp (-(inner ℝ (R v) v / 2)) : ℝ) : ℂ) := by
    rw [charFun_hilbertGaussian 0 hR_pos hR_tc v]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  have he_int (n : ℕ) : Integrable (e n) m :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z ↦
      (Complex.norm_exp_ofReal_mul_I _).le)
  have hS_int : Integrable S m := (integrable_finsetSum _ fun n _ ↦ he_int n).const_mul _
  have he_eval (n : ℕ) : ∫ z : E, e n z ∂m = charFun m u := by
    have h1 : ∫ z : E, e n z ∂m = charFun m ((A_adj ^ n) u) := by
      rw [charFun_apply]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp [e, adjoint_pow_inner hadj n z u]
    rw [h1, hchar, hchar]
    have hnn : inner ℝ (R ((A_adj ^ n) u)) ((A_adj ^ n) u) = C := by
      simpa [C, natDist_self] using hcov_shift u n n
    rw [hnn]
  have hcross_int (n k : ℕ) : Integrable (fun z : E ↦ e n z * star (e k z)) m :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z ↦ by
      rw [norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
        mul_one])
  have hcross_eval (n k : ℕ) :
      ∫ z : E, e n z * star (e k z) ∂m = ((Real.exp (-C + a (natDist n k)) : ℝ) : ℂ) := by
    have hpt (z : E) : e n z * star (e k z) =
        Complex.exp ((inner ℝ z ((A_adj ^ n) u - (A_adj ^ k) u) : ℂ) * Complex.I) := by
      simp only [e, adjoint_pow_inner hadj, Complex.star_def, ← Complex.exp_conj, map_mul,
        Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, inner_sub_right]
      congr 1; push_cast; ring
    simp_rw [hpt, ← charFun_apply, hchar]
    have hnn : inner ℝ (R ((A_adj ^ n) u)) ((A_adj ^ n) u) = C := by
      simpa [C, natDist_self] using hcov_shift u n n
    have hkk : inner ℝ (R ((A_adj ^ k) u)) ((A_adj ^ k) u) = C := by
      simpa [C, natDist_self] using hcov_shift u k k
    have hkn : inner ℝ (R ((A_adj ^ k) u)) ((A_adj ^ n) u) = a (natDist n k) := by
      rw [hcov_shift u k n, natDist_comm]
    have hsub : inner ℝ (R ((A_adj ^ n) u - (A_adj ^ k) u)) ((A_adj ^ n) u - (A_adj ^ k) u) =
        2 * C - 2 * a (natDist n k) := by
      simp only [map_sub, inner_sub_left, inner_sub_right, hnn, hkk, hcov_shift u n k, hkn]; ring
    rw [hsub]; congr 2; ring
  have hS_eval : ∫ z : E, S z ∂m = charFun m u := by
    simp only [S, integral_const_mul, integral_finsetSum _ fun n _ ↦ he_int n, he_eval,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]
  have hS_sq_int : Integrable (fun z : E ↦ S z * star (S z)) m :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z ↦ by
      have hSn := norm_cesaro_exp_le_one A u N z
      rw [norm_mul, norm_star]; nlinarith [norm_nonneg (S z)])
  have hS_sq_eval : ∫ z : E, S z * star (S z) ∂m =
      ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ((Real.exp (-C + a (natDist n k)) : ℝ) : ℂ) := by
    have hpt (z : E) : S z * star (S z) =
        ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
          e n z * star (e k z) := by
      have h1 : S z * star (S z) =
          ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
            ((∑ n ∈ Finset.range N, e n z) * ∑ k ∈ Finset.range N, star (e k z)) := by
        simp only [S, map_mul, map_inv₀, Complex.star_def, Complex.conj_natCast, map_sum]; ring
      rw [h1]; congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun n _ ↦ hcross_int n k]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun n _ ↦ hcross_int n k]
    exact Finset.sum_congr rfl fun n _ ↦ hcross_eval n k
  have hexpand : ((∫ z : E, ‖S z - charFun m u‖ ^ 2 ∂m : ℝ) : ℂ) =
      (((N : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
        (Real.exp (-C) * (Real.exp (a (natDist n k)) - 1)) : ℝ) : ℂ) := by
    rw [show ((∫ z : E, ‖S z - charFun m u‖ ^ 2 ∂m : ℝ) : ℂ) =
        ∫ z : E, ((‖S z - charFun m u‖ ^ 2 : ℝ) : ℂ) ∂m from (integral_ofReal).symm]
    have hpt (z : E) : ((‖S z - charFun m u‖ ^ 2 : ℝ) : ℂ) =
        S z * star (S z) - S z * star (charFun m u) -
        charFun m u * star (S z) + charFun m u * star (charFun m u) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
      simp only [map_sub]; ring
    simp_rw [hpt]
    have hI2 : Integrable (fun z : E ↦ S z * star (charFun m u)) m := hS_int.mul_const _
    have hI3 : Integrable (fun z : E ↦ charFun m u * star (S z)) m :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp hS_int).const_mul _
    have hsub1 : Integrable (fun z : E ↦ S z * star (S z) - S z * star (charFun m u)) m :=
      hS_sq_int.sub hI2
    have hsub2 : Integrable
        (fun z : E ↦ S z * star (S z) - S z * star (charFun m u) - charFun m u * star (S z)) m :=
      hsub1.sub hI3
    have hS_conj : ∫ z : E, star (S z) ∂m = star (charFun m u) := by
      simpa [Complex.star_def] using (integral_conj (f := S) (μ := m)).trans
        (congrArg star hS_eval)
    rw [integral_add hsub2 (integrable_const _), integral_sub hsub1 hI3,
      integral_sub hS_sq_int hI2, integral_mul_const, hS_eval, integral_const_mul, hS_conj,
      integral_const, probReal_univ, one_smul, hS_sq_eval]
    have hc2 : charFun m u * star (charFun m u) = ((Real.exp (-C) : ℝ) : ℂ) := by
      rw [hchar u, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; dsimp only [C]; ring
    have hconst : ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) *
        ∑ _k ∈ Finset.range N, ∑ _n ∈ Finset.range N, ((Real.exp (-C) : ℝ) : ℂ) =
        ((Real.exp (-C) : ℝ) : ℂ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hNne]
    rw [hc2, show ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ((Real.exp (-C + a (natDist n k)) : ℝ) : ℂ) - ((Real.exp (-C) : ℝ) : ℂ) -
        ((Real.exp (-C) : ℝ) : ℂ) + ((Real.exp (-C) : ℝ) : ℂ) =
        ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) * ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
          ((Real.exp (-C + a (natDist n k)) : ℝ) : ℂ) - ((Real.exp (-C) : ℝ) : ℂ) by ring]
    rw [← hconst, ← mul_sub, ← Finset.sum_sub_distrib]
    push_cast; rw [sq]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.exp_add]; ring
  exact Complex.ofReal_injective hexpand

private lemma tendsto_integral_norm_sq_cesaro_char_hilbertGaussian {R A A_adj : E →L[ℝ] E}
    (hR_pos : R.IsPositive)
    (hR_tc : R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge E E).finiteSubmodule)
    (hadj : ∀ z u : E, inner ℝ (A z) u = inner ℝ z (A_adj u))
    (hcov_shift : ∀ u n k,
      inner ℝ (R ((A_adj ^ n) u)) ((A_adj ^ k) u) =
        inner ℝ (R ((A_adj ^ (natDist n k)) u)) u)
    (hcov_decay : ∀ u, Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |inner ℝ (R ((A_adj ^ n) u)) u|) atTop (𝓝 0))
    (u : E) :
    Tendsto (fun N : ℕ ↦
      ∫ z : E, ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N,
        Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I)) -
        charFun (hilbertGaussian (0 : E) R) u‖ ^ 2 ∂(hilbertGaussian (0 : E) R))
      atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun d ↦ inner ℝ (R ((A_adj ^ d) u)) u
  have hbound : ∀ᶠ N : ℕ in atTop,
      ∫ z : E, ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.range N,
          Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I)) -
          charFun (hilbertGaussian (0 : E) R) u‖ ^ 2 ∂(hilbertGaussian (0 : E) R) ≤
        2 * ((N : ℝ)⁻¹ * ∑ d ∈ Finset.range N, |a d|) := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [integral_norm_sq_cesaro_char_eq hR_pos hR_tc hadj hcov_shift u hN1]
    have hle1 : ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (Real.exp (-inner ℝ (R u) u) * (Real.exp (a (natDist n k)) - 1)) ≤
        ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N, |a (natDist n k)| :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦
        exp_neg_mul_exp_sub_one_le_abs ((le_abs_self _).trans
          (abs_inner_cov_pow_le hR_pos hcov_shift u (natDist n k)))
    have hle2 := hle1.trans (sum_natDist_le_two_mul (fun d ↦ abs_nonneg (a d)) N)
    calc (N : ℝ)⁻¹ ^ 2 * ∑ k ∈ Finset.range N, ∑ n ∈ Finset.range N,
            (Real.exp (-inner ℝ (R u) u) * (Real.exp (a (natDist n k)) - 1))
        ≤ (N : ℝ)⁻¹ ^ 2 * (2 * (N : ℝ) * ∑ d ∈ Finset.range N, |a d|) :=
          mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ = 2 * ((N : ℝ)⁻¹ * ∑ d ∈ Finset.range N, |a d|) := by field_simp [hNpos.ne']
  exact squeeze_zero' (Eventually.of_forall fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    hbound (by simpa using (hcov_decay u).const_mul (2 : ℝ))

private lemma ergodic_hilbertGaussian_of_cesaro_cov_decay {R A A_adj : E →L[ℝ] E}
    (hR_pos : R.IsPositive)
    (hR_tc : R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge E E).finiteSubmodule)
    (hmp : MeasurePreserving A (hilbertGaussian (0 : E) R) (hilbertGaussian (0 : E) R))
    (hadj : ∀ z u : E, inner ℝ (A z) u = inner ℝ z (A_adj u))
    (hcov_shift : ∀ u n k,
      inner ℝ (R ((A_adj ^ n) u)) ((A_adj ^ k) u) =
        inner ℝ (R ((A_adj ^ (natDist n k)) u)) u)
    (hcov_decay : ∀ u, Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |inner ℝ (R ((A_adj ^ n) u)) u|) atTop (𝓝 0)) :
    Ergodic A (hilbertGaussian (0 : E) R) := by
  let m := hilbertGaussian (0 : E) R
  refine Ergodic.of_preimage_eq hmp fun B hB_meas hB_inv ↦ ?_
  have hB_pow (n : ℕ) : (A ^ n) ⁻¹' B = B := by
    induction n with
    | zero => ext z; simp
    | succ n ih =>
      ext z; simp only [Set.mem_preimage, pow_succ', mul_apply_eq_comp]
      exact (Set.ext_iff.mp hB_inv ((A ^ n) z)).trans (Set.ext_iff.mp ih z)
  have hmp_pow (n : ℕ) : MeasurePreserving (A ^ n) m m := by
    have hiter := hmp.iterate n
    have heq : ⇑(A ^ n) = (⇑A)^[n] := by ext z; exact clm_pow_apply_eq_iterate A n z
    rwa [← heq] at hiter
  have hfin_smul : IsFiniteMeasure (m B • m) := ⟨by simp⟩
  have hrest_eq : m.restrict B = m B • m := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [show charFun (m B • m) u = (m.real B : ℂ) * charFun m u by
      simp [charFun_apply, integral_smul_measure, Complex.real_smul, Measure.real]]
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [dist_eq_norm]
    let e : ℕ → E → ℂ := fun n z ↦ Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I)
    let S : ℕ → E → ℂ := fun N z ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, e n z
    have hL2 := tendsto_integral_norm_sq_cesaro_char_hilbertGaussian hR_pos hR_tc hadj hcov_shift
      hcov_decay u
    obtain ⟨N, hN1, hN_lt⟩ := ((eventually_ge_atTop 1).and
      (hL2.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 4)))).exists
    have he_int (n : ℕ) : Integrable (fun z : E ↦ B.indicator (fun _ ↦ (1 : ℂ)) z * e n z) m :=
      Integrable.of_bound ((aestronglyMeasurable_const.indicator hB_meas).mul (by fun_prop)) 1
        (Eventually.of_forall fun z ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; by_cases hz : z ∈ B <;> simp [hz])
    have hcharB_eq (n : ℕ) :
        charFun (m.restrict B) u = ∫ z : E, B.indicator (fun _ ↦ (1 : ℂ)) z * e n z ∂m := by
      have h1 : charFun (m.restrict B) u =
          ∫ z : E, B.indicator (fun _ ↦ (1 : ℂ)) z *
            Complex.exp ((inner ℝ z u : ℂ) * Complex.I) ∂m := by
        rw [charFun_apply, ← integral_indicator hB_meas]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ B <;> simp [hz]
      have hmeas_g : AEStronglyMeasurable
          (fun z : E ↦ B.indicator (fun _ ↦ (1 : ℂ)) z *
            Complex.exp ((inner ℝ z u : ℂ) * Complex.I)) (m.map (A ^ n)) :=
        (aestronglyMeasurable_const.indicator hB_meas).mul
          (by fun_prop : Continuous fun z : E ↦
            Complex.exp ((inner ℝ z u : ℂ) * Complex.I)).aestronglyMeasurable
      calc charFun (m.restrict B) u
          = ∫ z : E, B.indicator (fun _ ↦ (1 : ℂ)) z *
              Complex.exp ((inner ℝ z u : ℂ) * Complex.I) ∂(m.map (A ^ n)) := by
            rw [(hmp_pow n).map_eq]; exact h1
        _ = ∫ z : E, B.indicator (fun _ ↦ (1 : ℂ)) ((A ^ n) z) *
              Complex.exp ((inner ℝ ((A ^ n) z) u : ℂ) * Complex.I) ∂m :=
            integral_map (A ^ n).continuous.measurable.aemeasurable hmeas_g
        _ = ∫ z : E, B.indicator (fun _ ↦ (1 : ℂ)) z * e n z ∂m := by
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            have hmem : (A ^ n) z ∈ B ↔ z ∈ B := Set.ext_iff.mp (hB_pow n) z
            by_cases hz : z ∈ B <;> simp [hz, hmem, e]
    have hBS_eq (z : E) : B.indicator (fun _ ↦ (1 : ℂ)) z * S N z =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, B.indicator (fun _ ↦ (1 : ℂ)) z * e n z := by
      simp only [S, Finset.mul_sum]; ring_nf
    have hcharB_S :
        charFun (m.restrict B) u = ∫ z : E, B.indicator (fun _ ↦ (1 : ℂ)) z * S N z ∂m := by
      simp_rw [hBS_eq]
      rw [integral_const_mul, integral_finsetSum _ fun n _ ↦ he_int n]
      simp only [← hcharB_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    have hconst_B :
        (m.real B : ℂ) * charFun m u =
          ∫ z : E, B.indicator (fun _ ↦ (1 : ℂ)) z * charFun m u ∂m := by
      have h1 : ∫ z : E, B.indicator (fun _ ↦ (1 : ℂ)) z * charFun m u ∂m =
          ∫ _z in B, charFun m u ∂m := by
        rw [← integral_indicator hB_meas]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ B <;> simp [hz]
      rw [h1, setIntegral_const, Complex.real_smul]
    have hdiff_int : Integrable (fun z : E ↦ ‖S N z - charFun m u‖ ^ 2) m :=
      Integrable.of_bound (by fun_prop) 4 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖S N z - charFun m u‖ ≤ 2 := (norm_sub_le _ _).trans
          (by linarith [norm_cesaro_exp_le_one A u N z, norm_charFun_le_one (μ := m) u])
        nlinarith [norm_nonneg (S N z - charFun m u)])
    have hBS_int : Integrable (fun z : E ↦ B.indicator (fun _ ↦ (1 : ℂ)) z * S N z) m := by
      simp_rw [hBS_eq]; exact (integrable_finsetSum _ fun n _ ↦ he_int n).const_mul _
    have hBc_int : Integrable (fun z : E ↦ B.indicator (fun _ ↦ (1 : ℂ)) z * charFun m u) m :=
      Integrable.of_bound ((aestronglyMeasurable_const.indicator hB_meas).mul
        aestronglyMeasurable_const) ‖charFun m u‖ (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ B <;> simp [hz])
    rw [hcharB_S, hconst_B, ← integral_sub hBS_int hBc_int]
    have hstep1 : ‖∫ z : E, (B.indicator (fun _ ↦ (1 : ℂ)) z * S N z -
          B.indicator (fun _ ↦ (1 : ℂ)) z * charFun m u) ∂m‖ ≤
        ∫ z : E, (ε / 2 + ‖S N z - charFun m u‖ ^ 2 / ε) ∂m := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono (hBS_int.sub hBc_int).norm
        ((integrable_const (ε / 2)).add (hdiff_int.div_const ε)) fun z ↦ ?_)
      rw [← mul_sub, norm_mul]
      have hind : ‖B.indicator (fun _ ↦ (1 : ℂ)) z‖ ≤ 1 := by by_cases hz : z ∈ B <;> simp [hz]
      have hle : ‖B.indicator (fun _ ↦ (1 : ℂ)) z‖ * ‖S N z - charFun m u‖ ≤
          ‖S N z - charFun m u‖ :=
        (mul_le_mul_of_nonneg_right hind (norm_nonneg _)).trans_eq (one_mul _)
      have ham : ‖S N z - charFun m u‖ ≤ ε / 2 + ‖S N z - charFun m u‖ ^ 2 / ε := by
        rw [← mul_le_mul_iff_right₀ hε]; field_simp [hε.ne']
        nlinarith [sq_nonneg (‖S N z - charFun m u‖ - ε / 2)]
      exact hle.trans ham
    have hstep2 : ∫ z : E, (ε / 2 + ‖S N z - charFun m u‖ ^ 2 / ε) ∂m =
        ε / 2 + (∫ z : E, ‖S N z - charFun m u‖ ^ 2 ∂m) / ε := by
      rw [integral_add (integrable_const _) (hdiff_int.div_const ε), integral_const,
        probReal_univ, one_smul, integral_div]
    have hdiv_lt : (∫ z : E, ‖S N z - charFun m u‖ ^ 2 ∂m) / ε < ε / 4 := by
      rw [div_lt_iff₀ hε]; linarith
    linarith
  have heval : m B = m B * m B := by
    simpa [Measure.restrict_apply hB_meas, smul_apply, smul_eq_mul] using
      congrArg (fun μ : Measure E ↦ μ B) hrest_eq
  have hreal : m.real B = m.real B * m.real B := by
    simpa [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal heval
  rw [eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp (show m.real B * (m.real B - 1) = 0 by linarith) with h0 | h1
  · left; exact ae_eq_empty.mpr
      ((ENNReal.toReal_eq_zero_iff (m B)).mp h0 |>.resolve_right (measure_ne_top m B))
  · right
    have hr1 : (m B).toReal = 1 := by simpa [Measure.real] using sub_eq_zero.mp h1
    have hm1 : m B = 1 := (ENNReal.toReal_eq_one_iff (m B)).mp hr1
    exact ae_eq_univ.mpr ((prob_compl_eq_zero_iff hB_meas).mpr hm1)

end RealHilbertGaussianErgodicity

/-! ### 3. Covariance Operator from Measurable Eigenvector Fields -/

section EigenvectorAdjointHelper

private lemma inner_adjoint_pow_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) {w : H} {μ : Circle}
    (hw : A w = (μ : ℂ) • w) (n : ℕ) (u : H) :
    inner ℂ ((A.adjoint ^ n) u) w = (μ : ℂ) ^ n * inner ℂ u w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left, hw,
      inner_smul_right, ih, pow_succ']; ring

private lemma norm_eigenvectorTerm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F : ℕ → Circle → H} (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) (j : ℕ) (x : H)
    (μ : Circle) : ‖inner ℂ (F j μ) x • F j μ‖ ≤ (1 / 4 : ℝ) ^ j * ‖x‖ := by
  calc ‖inner ℂ (F j μ) x • F j μ‖ = ‖inner ℂ (F j μ) x‖ * ‖F j μ‖ := norm_smul _ _
    _ ≤ (‖F j μ‖ * ‖x‖) * ‖F j μ‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = ‖F j μ‖ ^ 2 * ‖x‖ := by ring
    _ ≤ ((1 / 2 : ℝ) ^ j) ^ 2 * ‖x‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hF_norm j μ) 2)
          (norm_nonneg _)
    _ = (1 / 4 : ℝ) ^ j * ‖x‖ := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num

private lemma norm_sq_inner_eigenvector_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {F : ℕ → Circle → H} (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j)
    (j : ℕ) (x : H) (μ : Circle) : ‖inner ℂ x (F j μ)‖ ^ 2 ≤ (1 / 4 : ℝ) ^ j * ‖x‖ ^ 2 := by
  calc ‖inner ℂ x (F j μ)‖ ^ 2 ≤ (‖x‖ * ‖F j μ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ ≤ (‖x‖ * (1 / 2 : ℝ) ^ j) ^ 2 :=
        pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hF_norm j μ) (norm_nonneg _)) 2
    _ = (1 / 4 : ℝ) ^ j * ‖x‖ ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, mul_comm]; norm_num

private lemma norm_integral_eigenvectorTerm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Measure Circle) [IsProbabilityMeasure σ]
    {F : ℕ → Circle → H} (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) (j : ℕ) (x : H) :
    ‖∫ μ : Circle, inner ℂ (F j μ) x • F j μ ∂σ‖ ≤ (1 / 4 : ℝ) ^ j * ‖x‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := σ) (C := (1 / 4 : ℝ) ^ j * ‖x‖)
    (Eventually.of_forall fun μ ↦ norm_eigenvectorTerm_le hF_norm j x μ)
  rwa [probReal_univ, mul_one] at h

private lemma summable_norm_integral_eigenvectorTerm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Measure Circle) [IsProbabilityMeasure σ]
    {F : ℕ → Circle → H} (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) (x : H) :
    Summable fun j : ℕ ↦ ‖∫ μ : Circle, inner ℂ (F j μ) x • F j μ ∂σ‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ norm_integral_eigenvectorTerm_le σ hF_norm j x)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right ‖x‖)

private lemma summable_integral_norm_sq_inner_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : Measure Circle) [IsProbabilityMeasure σ] {F : ℕ → Circle → H}
    (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) (x : H) :
    Summable fun j : ℕ ↦ ∫ μ : Circle, ‖inner ℂ x (F j μ)‖ ^ 2 ∂σ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
      (‖x‖ ^ 2))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (integrable_const ((1 / 4 : ℝ) ^ j * ‖x‖ ^ 2))
    (Eventually.of_forall fun μ ↦ norm_sq_inner_eigenvector_le hF_norm j x μ)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

private lemma integrable_norm_sq_inner_eigenvector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace H] [BorelSpace H] (σ : Measure Circle)
    [IsProbabilityMeasure σ] {F : ℕ → Circle → H} (hF_meas : ∀ j, Measurable (F j))
    (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) (j : ℕ) (x : H) :
    Integrable (fun μ : Circle ↦ ‖inner ℂ x (F j μ)‖ ^ 2) σ :=
  Integrable.of_bound
    ((((continuous_const.inner continuous_id).norm.pow 2).measurable).comp
      (hF_meas j)).aestronglyMeasurable ((1 / 4 : ℝ) ^ j * ‖x‖ ^ 2)
    (Eventually.of_forall fun μ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sq_inner_eigenvector_le hF_norm j x μ)

private lemma integrable_eigenvectorTerm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (σ : Measure Circle) [IsProbabilityMeasure σ] {F : ℕ → Circle → H}
    (hF_meas : ∀ j, Measurable (F j)) (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j)
    (j : ℕ) (x : H) :
    Integrable (fun μ : Circle ↦ inner ℂ (F j μ) x • F j μ) σ :=
  Integrable.of_bound
    (((continuous_id.inner continuous_const).smul continuous_id).measurable.comp
      (hF_meas j)).aestronglyMeasurable ((1 / 4 : ℝ) ^ j * ‖x‖)
    (Eventually.of_forall fun μ ↦ norm_eigenvectorTerm_le hF_norm j x μ)

end EigenvectorAdjointHelper

section EigenvectorCovariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private noncomputable def eigenvectorCovarianceCLM (σ : Measure Circle) [IsProbabilityMeasure σ]
    {F : ℕ → Circle → H} (hF_meas : ∀ j, Measurable (F j))
    (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) : H →L[ℂ] H :=
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ ∑' j : ℕ, ∫ μ : Circle, inner ℂ (F j μ) x • F j μ ∂σ
      map_add' := fun x y ↦ by
        rw [← (summable_norm_integral_eigenvectorTerm σ hF_norm x).of_norm.tsum_add
          (summable_norm_integral_eigenvectorTerm σ hF_norm y).of_norm]
        refine tsum_congr fun j ↦ ?_
        rw [← integral_add (integrable_eigenvectorTerm σ hF_meas hF_norm j x)
          (integrable_eigenvectorTerm σ hF_meas hF_norm j y)]
        refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
        dsimp only; rw [inner_add_right, add_smul]
      map_smul' := fun c x ↦ by
        change ∑' j, ∫ μ, inner ℂ (F j μ) (c • x) • F j μ ∂σ =
          c • ∑' j, ∫ μ, inner ℂ (F j μ) x • F j μ ∂σ
        rw [← (((summable_norm_integral_eigenvectorTerm σ hF_norm x).of_norm.hasSum).const_smul
          c).tsum_eq]
        refine tsum_congr fun j ↦ ?_
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
        dsimp only; rw [inner_smul_right, mul_smul] }
  L.mkContinuous (4 / 3) fun x ↦ by
    have hsum4 : Summable fun j : ℕ ↦ (1 / 4 : ℝ) ^ j * ‖x‖ :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right ‖x‖
    calc ‖L x‖ ≤ ∑' j : ℕ, ‖∫ μ : Circle, inner ℂ (F j μ) x • F j μ ∂σ‖ :=
          norm_tsum_le_tsum_norm (summable_norm_integral_eigenvectorTerm σ hF_norm x)
      _ ≤ ∑' j : ℕ, (1 / 4 : ℝ) ^ j * ‖x‖ :=
          (summable_norm_integral_eigenvectorTerm σ hF_norm x).tsum_le_tsum
            (fun j ↦ norm_integral_eigenvectorTerm_le σ hF_norm j x) hsum4
      _ = (4 / 3 : ℝ) * ‖x‖ := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num

private lemma inner_eigenvectorCovarianceCLM (σ : Measure Circle) [IsProbabilityMeasure σ]
    {F : ℕ → Circle → H} (hF_meas : ∀ j, Measurable (F j))
    (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) (y x : H) :
    inner ℂ y (eigenvectorCovarianceCLM σ hF_meas hF_norm x) =
      ∑' j : ℕ, ∫ μ : Circle, star (inner ℂ x (F j μ)) * inner ℂ y (F j μ) ∂σ := by
  change (innerSL ℂ y) (∑' j : ℕ, ∫ μ : Circle, inner ℂ (F j μ) x • F j μ ∂σ) = _
  rw [(innerSL ℂ y).map_tsum (summable_norm_integral_eigenvectorTerm σ hF_norm x).of_norm]
  refine tsum_congr fun j ↦ ?_
  rw [← (innerSL ℂ y).integral_comp_comm (integrable_eigenvectorTerm σ hF_meas hF_norm j x)]
  refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
  simp [inner_conj_symm]

private lemma re_inner_eigenvectorCovarianceCLM_self (σ : Measure Circle) [IsProbabilityMeasure σ]
    {F : ℕ → Circle → H} (hF_meas : ∀ j, Measurable (F j))
    (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) (x : H) :
    (inner ℂ x (eigenvectorCovarianceCLM σ hF_meas hF_norm x)).re =
      ∑' j : ℕ, ∫ μ : Circle, ‖inner ℂ x (F j μ)‖ ^ 2 ∂σ := by
  rw [inner_eigenvectorCovarianceCLM σ hF_meas hF_norm x x]
  have hterm (j : ℕ) :
      ∫ μ : Circle, star (inner ℂ x (F j μ)) * inner ℂ x (F j μ) ∂σ =
        ((∫ μ : Circle, ‖inner ℂ x (F j μ)‖ ^ 2 ∂σ : ℝ) : ℂ) := by
    rw [show ((∫ μ : Circle, ‖inner ℂ x (F j μ)‖ ^ 2 ∂σ : ℝ) : ℂ) =
        ∫ μ : Circle, ((‖inner ℂ x (F j μ)‖ ^ 2 : ℝ) : ℂ) ∂σ from (integral_ofReal).symm]
    refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
    dsimp only
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma isSymmetric_eigenvectorCovarianceCLM (σ : Measure Circle) [IsProbabilityMeasure σ]
    {F : ℕ → Circle → H} (hF_meas : ∀ j, Measurable (F j))
    (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j) (x y : H) :
    inner ℂ (eigenvectorCovarianceCLM σ hF_meas hF_norm x) y =
      inner ℂ x (eigenvectorCovarianceCLM σ hF_meas hF_norm y) := by
  rw [← inner_conj_symm (eigenvectorCovarianceCLM σ hF_meas hF_norm x) y,
    inner_eigenvectorCovarianceCLM σ hF_meas hF_norm y x,
    inner_eigenvectorCovarianceCLM σ hF_meas hF_norm x y,
    ← Complex.conjCLE_apply, Complex.conjCLE.map_tsum]
  refine tsum_congr fun j ↦ ?_
  rw [Complex.conjCLE_apply, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
  simp [mul_comm]

private lemma re_inner_eigenvectorCovarianceCLM_adjoint_pow_shift (σ : Measure Circle)
    [IsProbabilityMeasure σ] (A : H →L[ℂ] H) {F : ℕ → Circle → H}
    (hF_meas : ∀ j, Measurable (F j)) (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j)
    (hF_eig : ∀ j μ, A (F j μ) = (μ : ℂ) • F j μ) (u : H) (n k : ℕ) :
    (inner ℂ (eigenvectorCovarianceCLM σ hF_meas hF_norm ((A.adjoint ^ n) u))
        ((A.adjoint ^ k) u)).re =
      (inner ℂ (eigenvectorCovarianceCLM σ hF_meas hF_norm ((A.adjoint ^ (natDist n k)) u))
        u).re := by
  let R := eigenvectorCovarianceCLM σ hF_meas hF_norm
  have hre_symm (a b : H) : (inner ℂ a b).re = (inner ℂ b a).re := by
    simpa using inner_re_symm (𝕜 := ℂ) a b
  have hle (p q : ℕ) (hpq : q ≤ p) :
      (inner ℂ (R ((A.adjoint ^ p) u)) ((A.adjoint ^ q) u)).re =
        (inner ℂ (R ((A.adjoint ^ (p - q)) u)) u).re := by
    rw [hre_symm (R ((A.adjoint ^ p) u)), hre_symm (R ((A.adjoint ^ (p - q)) u)),
      inner_eigenvectorCovarianceCLM σ hF_meas hF_norm,
      inner_eigenvectorCovarianceCLM σ hF_meas hF_norm]
    congr 1; refine tsum_congr fun j ↦ integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
    dsimp only
    rw [inner_adjoint_pow_eigenvector A (hF_eig j μ) p u,
      inner_adjoint_pow_eigenvector A (hF_eig j μ) q u,
      inner_adjoint_pow_eigenvector A (hF_eig j μ) (p - q) u]
    have hpow_cancel : (star (μ : ℂ)) ^ p * (μ : ℂ) ^ q = (star (μ : ℂ)) ^ (p - q) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpq, pow_add, mul_assoc, ← mul_pow,
        circle_star_mul_self, one_pow, mul_one]
    simp only [star_mul, star_pow]
    calc star (inner ℂ u (F j μ)) * (star (μ : ℂ)) ^ p * ((μ : ℂ) ^ q * inner ℂ u (F j μ))
        = ((star (μ : ℂ)) ^ p * (μ : ℂ) ^ q) *
            (star (inner ℂ u (F j μ)) * inner ℂ u (F j μ)) := by ring
      _ = (star (μ : ℂ)) ^ (p - q) *
            (star (inner ℂ u (F j μ)) * inner ℂ u (F j μ)) := by rw [hpow_cancel]
      _ = star (inner ℂ u (F j μ)) * (star (μ : ℂ)) ^ (p - q) * inner ℂ u (F j μ) := by ring
  rcases le_total k n with hkn | hnk
  · rw [natDist_of_le hkn]; exact hle n k hkn
  · rw [isSymmetric_eigenvectorCovarianceCLM σ hF_meas hF_norm, hre_symm,
      natDist_comm, natDist_of_le hnk]
    exact hle k n hnk

private lemma tendsto_cesaro_abs_re_inner_eigenvectorCovarianceCLM (σ : Measure Circle)
    [IsProbabilityMeasure σ] [NullSingletonClass σ] (A : H →L[ℂ] H) {F : ℕ → Circle → H}
    (hF_meas : ∀ j, Measurable (F j)) (hF_norm : ∀ j μ, ‖F j μ‖ ≤ (1 / 2 : ℝ) ^ j)
    (hF_eig : ∀ j μ, A (F j μ) = (μ : ℂ) • F j μ) (u : H) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
      |(inner ℂ (eigenvectorCovarianceCLM σ hF_meas hF_norm ((A.adjoint ^ n) u)) u).re|)
      atTop (𝓝 0) := by
  let φ : Circle → ℂ := fun μ ↦ ((∑' j : ℕ, ‖inner ℂ u (F j μ)‖ ^ 2 : ℝ) : ℂ)
  have hsum4 : Summable fun j : ℕ ↦ (1 / 4 : ℝ) ^ j * ‖u‖ ^ 2 :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_right
      (‖u‖ ^ 2)
  have hsum_μ (μ : Circle) : Summable fun j : ℕ ↦ ‖inner ℂ u (F j μ)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun j ↦ norm_sq_inner_eigenvector_le hF_norm j u μ) hsum4
  have hφ_int : Integrable φ σ := by
    have hmeas_real : Measurable (fun μ : Circle ↦ ∑' j : ℕ, ‖inner ℂ u (F j μ)‖ ^ 2) := by
      have h1 : Measurable (fun μ : Circle ↦
          (∑' j : ℕ, ENNReal.ofReal (‖inner ℂ u (F j μ)‖ ^ 2)).toReal) :=
        Measurable.ennreal_toReal (Measurable.tsum fun j ↦
          ENNReal.continuous_ofReal.measurable.comp
            ((((continuous_const.inner continuous_id).norm.pow 2).measurable).comp (hF_meas j)))
      have hfun : (fun μ : Circle ↦ ∑' j : ℕ, ‖inner ℂ u (F j μ)‖ ^ 2) =
          fun μ : Circle ↦ (∑' j : ℕ, ENNReal.ofReal (‖inner ℂ u (F j μ)‖ ^ 2)).toReal :=
        funext fun μ ↦ by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hsum_μ μ),
            ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _)]
      rw [hfun]; exact h1
    refine Integrable.of_bound (Complex.continuous_ofReal.measurable.comp
      hmeas_real).aestronglyMeasurable ((4 / 3 : ℝ) * ‖u‖ ^ 2) (Eventually.of_forall fun μ ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]
    calc ∑' j : ℕ, ‖inner ℂ u (F j μ)‖ ^ 2 ≤ ∑' j : ℕ, (1 / 4 : ℝ) ^ j * ‖u‖ ^ 2 :=
          (hsum_μ μ).tsum_le_tsum (fun j ↦ norm_sq_inner_eigenvector_le hF_norm j u μ) hsum4
      _ = (4 / 3 : ℝ) * ‖u‖ ^ 2 := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  have hterm_int (n j : ℕ) :
      Integrable (fun μ : Circle ↦ (star (μ : ℂ)) ^ n * ((‖inner ℂ u (F j μ)‖ ^ 2 : ℝ) : ℂ)) σ := by
    have hmeas : Measurable (fun μ : Circle ↦
        (star (μ : ℂ)) ^ n * ((‖inner ℂ u (F j μ)‖ ^ 2 : ℝ) : ℂ)) :=
      ((Complex.continuous_conj.comp continuous_subtypeVal).pow n).measurable.mul
        (Complex.continuous_ofReal.measurable.comp
          ((((continuous_const.inner continuous_id).norm.pow 2).measurable).comp (hF_meas j)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((1 / 4 : ℝ) ^ j * ‖u‖ ^ 2)
      (Eventually.of_forall fun μ ↦ ?_)
    rw [norm_mul, norm_pow, norm_star, Circle.norm_coe, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_sq_inner_eigenvector_le hF_norm j u μ
  have hterm_norm_sum (n : ℕ) :
      Summable fun j : ℕ ↦
        ∫ μ : Circle, ‖(star (μ : ℂ)) ^ n * ((‖inner ℂ u (F j μ)‖ ^ 2 : ℝ) : ℂ)‖ ∂σ := by
    refine (summable_integral_norm_sq_inner_eigenvector σ hF_norm u).congr fun j ↦ ?_
    refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
    dsimp only
    rw [norm_mul, norm_pow, norm_star, Circle.norm_coe, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  have hcov_eq (n : ℕ) :
      (inner ℂ (eigenvectorCovarianceCLM σ hF_meas hF_norm ((A.adjoint ^ n) u)) u).re =
        (∫ μ : Circle, (star (μ : ℂ)) ^ n * φ μ ∂σ).re := by
    have hre_symm :
        (inner ℂ (eigenvectorCovarianceCLM σ hF_meas hF_norm ((A.adjoint ^ n) u)) u).re =
          (inner ℂ u (eigenvectorCovarianceCLM σ hF_meas hF_norm ((A.adjoint ^ n) u))).re := by
      simpa using inner_re_symm (𝕜 := ℂ)
        (eigenvectorCovarianceCLM σ hF_meas hF_norm ((A.adjoint ^ n) u)) u
    rw [hre_symm, inner_eigenvectorCovarianceCLM σ hF_meas hF_norm]
    have h2 : ∑' j : ℕ, ∫ μ : Circle,
          star (inner ℂ ((A.adjoint ^ n) u) (F j μ)) * inner ℂ u (F j μ) ∂σ =
        ∑' j : ℕ, ∫ μ : Circle,
          (star (μ : ℂ)) ^ n * ((‖inner ℂ u (F j μ)‖ ^ 2 : ℝ) : ℂ) ∂σ := by
      refine tsum_congr fun j ↦ integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
      dsimp only
      have hsq : star (inner ℂ u (F j μ)) * inner ℂ u (F j μ) =
          ((‖inner ℂ u (F j μ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
      rw [inner_adjoint_pow_eigenvector A (hF_eig j μ) n u, star_mul, star_pow]
      linear_combination (star (μ : ℂ)) ^ n * hsq
    rw [h2, (hasSum_integral_of_summable_integral_norm (hterm_int n) (hterm_norm_sum n)).tsum_eq]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
    dsimp only [φ]; rw [tsum_mul_left, Complex.ofReal_tsum]
  refine tendsto_cesaro_of_sq_tendsto (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
    (tendsto_cesaro_norm_sq_integral_circle hφ_int)
  rw [hcov_eq n]; exact Complex.abs_re_le_norm _

end EigenvectorCovariance

/-! ### 4. Bayart–Grivaux Gaussian Ergodicity Theorem and Realizations -/

section BayartGrivauxTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Bayart–Grivaux Gaussian Ergodicity Theorem**: let $H$ be a separable complex Hilbert space
equipped with its Borel $\sigma$-algebra, and let $A : H \to_L H$ be a continuous
$\mathbb{C}$-linear operator admitting a perfectly spanning set of unimodular eigenvectors. Then
there exists a Borel probability measure $m$ on $H$ that is a complex Gaussian measure of full
topological support such that $A$ preserves $m$ and is ergodic with respect to $m$. -/
theorem exists_complexGaussian_ergodic_of_perfectlySpanning
    {A : H →L[ℂ] H} (hA : HasPerfectlySpanningUnimodularEigenvectors A) :
    ∃ m : Measure H, IsComplexGaussianMeasure m ∧ m.IsOpenPosMeasure ∧
      MeasurePreserving A m m ∧ Ergodic A m := by
  rcases hA with ⟨σ, hσ_prob, hσ_null, hspan⟩
  obtain ⟨F, hF_meas, hF_norm, hF_eig, hF_inj⟩ :=
    exists_measurable_eigenvectorFields_of_perfectlySpanning A σ hspan
  let R_ℂ : H →L[ℂ] H := eigenvectorCovarianceCLM σ hF_meas hF_norm
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let R : H →L[ℝ] H := R_ℂ.restrictScalars ℝ
  let A_ℝ : H →L[ℝ] H := A.restrictScalars ℝ
  let A_adj : H →L[ℝ] H := A.adjoint.restrictScalars ℝ
  have hR_inner_self (x : H) :
      inner ℝ (R x) x = ∑' j : ℕ, ∫ μ : Circle, ‖inner ℂ x (F j μ)‖ ^ 2 ∂σ := by
    calc inner ℝ (R x) x = (inner ℂ (R_ℂ x) x).re := rfl
      _ = (inner ℂ x (R_ℂ x)).re := by rw [isSymmetric_eigenvectorCovarianceCLM σ hF_meas hF_norm]
      _ = ∑' j : ℕ, ∫ μ : Circle, ‖inner ℂ x (F j μ)‖ ^ 2 ∂σ :=
          re_inner_eigenvectorCovarianceCLM_self σ hF_meas hF_norm x
  have hR_symm : (R : H →ₗ[ℝ] H).IsSymmetric := fun x y ↦ by
    change (inner ℂ (R_ℂ x) y).re = (inner ℂ x (R_ℂ y)).re
    rw [isSymmetric_eigenvectorCovarianceCLM σ hF_meas hF_norm]
  have hR_pos : R.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    exact ⟨hR_symm, fun x ↦ by
      change 0 ≤ inner ℝ (R x) x
      rw [hR_inner_self]; exact tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _⟩
  have hR_tc :
      R ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := (8 / 3 : ℝ)))
    rw [ContinuousLinearMap.nuclearENorm_eq_iSup_kyFanGauge]
    refine iSup_le fun k ↦ ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal (hR_pos.kyFanGauge_le_iff.mpr fun m _ v hv ↦ ?_)
    have hterm (r : Fin m) :
        RCLike.re (inner ℝ (v r) (R (v r))) =
          ∑' j : ℕ, ∫ μ : Circle, ‖inner ℂ (v r) (F j μ)‖ ^ 2 ∂σ := by
      rw [RCLike.re_to_real, real_inner_comm, hR_inner_self]
    simp_rw [hterm]
    rw [← Summable.tsum_finsetSum fun r _ ↦
      summable_integral_norm_sq_inner_eigenvector σ hF_norm (v r)]
    have hsum_j (j : ℕ) :
        ∑ r : Fin m, ∫ μ : Circle, ‖inner ℂ (v r) (F j μ)‖ ^ 2 ∂σ ≤ 2 * (1 / 4 : ℝ) ^ j := by
      rw [← integral_finsetSum _ fun r _ ↦
        integrable_norm_sq_inner_eigenvector σ hF_meas hF_norm j (v r)]
      refine (integral_mono (integrable_finsetSum _ fun r _ ↦
          integrable_norm_sq_inner_eigenvector σ hF_meas hF_norm j (v r))
        (integrable_const (2 * (1 / 4 : ℝ) ^ j)) fun μ ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      have hbessel : ∑ r : Fin m, ‖inner ℂ (v r) (F j μ)‖ ^ 2 ≤ 2 * ‖F j μ‖ ^ 2 := by
        have hsplit (r : Fin m) : ‖inner ℂ (v r) (F j μ)‖ ^ 2 =
            ‖inner ℝ (v r) (F j μ)‖ ^ 2 + ‖inner ℝ (v r) (Complex.I • F j μ)‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have h1 : inner ℝ (v r) (F j μ) = (inner ℂ (v r) (F j μ)).re := rfl
          have h2 : inner ℝ (v r) (Complex.I • F j μ) = -(inner ℂ (v r) (F j μ)).im := by
            change (inner ℂ (v r) (Complex.I • F j μ)).re = _; simp [inner_smul_right]
          rw [h1, h2, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hI : ‖Complex.I • F j μ‖ ^ 2 = ‖F j μ‖ ^ 2 := by simp [norm_smul]
        linarith [hv.sum_inner_products_le (s := Finset.univ) (F j μ),
          hv.sum_inner_products_le (s := Finset.univ) (Complex.I • F j μ)]
      calc ∑ r : Fin m, ‖inner ℂ (v r) (F j μ)‖ ^ 2 ≤ 2 * ‖F j μ‖ ^ 2 := hbessel
        _ ≤ 2 * ((1 / 2 : ℝ) ^ j) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF_norm j μ) 2)
              (by norm_num)
        _ = 2 * (1 / 4 : ℝ) ^ j := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
    have hsum_lhs : Summable fun j : ℕ ↦
        ∑ r : Fin m, ∫ μ : Circle, ‖inner ℂ (v r) (F j μ)‖ ^ 2 ∂σ :=
      summable_sum fun r _ ↦ summable_integral_norm_sq_inner_eigenvector σ hF_norm (v r)
    have hsum_rhs : Summable fun j : ℕ ↦ 2 * (1 / 4 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left 2
    calc ∑' j : ℕ, ∑ r : Fin m, ∫ μ : Circle, ‖inner ℂ (v r) (F j μ)‖ ^ 2 ∂σ
        ≤ ∑' j : ℕ, 2 * (1 / 4 : ℝ) ^ j := hsum_lhs.tsum_le_tsum hsum_j hsum_rhs
      _ = 8 / 3 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  have hR_ker : LinearMap.ker (R : H →ₗ[ℝ] H) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    have h0 : ∑' j : ℕ, ∫ μ : Circle, ‖inner ℂ x (F j μ)‖ ^ 2 ∂σ = 0 := by
      rw [← hR_inner_self, hx, inner_zero_left]
    refine hF_inj x fun j ↦ le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [← h0]
    exact (summable_integral_norm_sq_inner_eigenvector σ hF_norm x).le_tsum j
      fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  let m : Measure H := hilbertGaussian (0 : H) R
  have hm_open : m.IsOpenPosMeasure :=
    IsGaussian.isOpenPosMeasure_of_ker_centeredCovarianceOperator_eq_bot (by
      rwa [centeredCovarianceOperator_hilbertGaussian 0 hR_pos hR_tc])
  have hm_gauss : IsComplexGaussianMeasure m := by
    refine ⟨inferInstance, fun x ↦ ?_⟩
    have hcont : Continuous (fun z : H ↦ inner ℂ z x) := continuous_id.inner continuous_const
    let f : H → ℝ × ℝ := fun z ↦ ((inner ℂ z x).re, (inner ℂ z x).im)
    have hf_meas : Measurable f :=
      ((Complex.continuous_re.comp hcont).prodMk (Complex.continuous_im.comp hcont)).measurable
    let v : ℝ≥0 := ⟨inner ℝ (R x) x, by simpa using hR_pos.re_inner_nonneg_left x⟩
    refine ⟨hcont.measurable.aemeasurable, v, hf_meas.aemeasurable, ?_⟩
    have : IsProbabilityMeasure (m.map f) :=
      (Measure.isProbabilityMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance
    rw [← charFun_eq_prod_iff]; intro t
    let t₁ : ℝ := (WithLp.ofLp t).1; let t₂ : ℝ := (WithLp.ofLp t).2
    let c : ℂ := (t₁ : ℂ) - (t₂ : ℂ) * Complex.I
    change charFun ((m.map f).map (MeasurableEquiv.toLp 2 (ℝ × ℝ))) t = _
    rw [Measure.map_map (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable hf_meas, charFun_apply,
      integral_map ((MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.comp hf_meas).aemeasurable
        (by fun_prop)]
    have hinner_eq (z : H) : inner ℝ (WithLp.toLp 2 (f z)) t = inner ℝ z (c • x) := by
      rw [WithLp.prod_inner_apply]
      change t₁ * (inner ℂ z x).re + t₂ * (inner ℂ z x).im = (inner ℂ z (c • x)).re
      rw [inner_smul_right]; simp [c]
    have hchar_lhs : ∫ z : H, Complex.exp
        ((inner ℝ ((MeasurableEquiv.toLp 2 (ℝ × ℝ) ∘ f) z) t : ℂ) * Complex.I) ∂m =
        charFun (hilbertGaussian (0 : H) R) (c • x) := by
      rw [charFun_apply]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by
        dsimp only [Function.comp_apply, MeasurableEquiv.coe_toLp]; rw [hinner_eq z])
    rw [hchar_lhs, charFun_hilbertGaussian 0 hR_pos hR_tc]
    have hRcx : inner ℝ (R (c • x)) (c • x) = (t₁ ^ 2 + t₂ ^ 2) * (v : ℝ) := by
      change (inner ℂ (R_ℂ (c • x)) (c • x)).re = _
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
        mul_comm (starRingEnd ℂ c), Complex.mul_conj, Complex.re_ofReal_mul, Complex.normSq_apply]
      have hc_re : c.re = t₁ := by simp [c]
      have hc_im : c.im = -t₂ := by simp [c]
      rw [hc_re, hc_im]
      change (t₁ * t₁ + -t₂ * -t₂) * (v : ℝ) = (t₁ ^ 2 + t₂ ^ 2) * (v : ℝ)
      ring
    rw [hRcx, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, mul_zero]
    push_cast; ring
  have hadj (z u : H) : inner ℝ (A_ℝ z) u = inner ℝ z (A_adj u) := by
    change (inner ℂ (A z) u).re = (inner ℂ z (A.adjoint u)).re
    rw [ContinuousLinearMap.adjoint_inner_right]
  have hpow_adj (n : ℕ) (u : H) : (A_adj ^ n) u = (A.adjoint ^ n) u := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; rfl
  have hcov_shift (u : H) (n k : ℕ) :
      inner ℝ (R ((A_adj ^ n) u)) ((A_adj ^ k) u) =
        inner ℝ (R ((A_adj ^ (natDist n k)) u)) u := by
    rw [hpow_adj n, hpow_adj k, hpow_adj (natDist n k)]
    exact re_inner_eigenvectorCovarianceCLM_adjoint_pow_shift σ A hF_meas hF_norm hF_eig u n k
  have hmp_ℝ : MeasurePreserving A_ℝ m m :=
    measurePreserving_hilbertGaussian hR_pos hR_tc hadj fun u ↦ by
      simpa [natDist_self] using hcov_shift u 1 1
  have hcov_decay (u : H) :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, |inner ℝ (R ((A_adj ^ n) u)) u|)
        atTop (𝓝 0) :=
    (tendsto_cesaro_abs_re_inner_eigenvectorCovarianceCLM σ A hF_meas hF_norm hF_eig u).congr
      fun N ↦ by congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [hpow_adj n]; rfl
  have herg_ℝ : Ergodic A_ℝ m :=
    ergodic_hilbertGaussian_of_cesaro_cov_decay hR_pos hR_tc hmp_ℝ hadj hcov_shift hcov_decay
  exact ⟨m, hm_gauss, hm_open, hmp_ℝ, herg_ℝ⟩

/-- **Bayart–Grivaux Gaussian Ergodicity Theorem (frequent hypercyclicity a.e. form)**: under the
perfectly spanning unimodular eigenvector hypothesis, there exists a full-support complex Gaussian
invariant ergodic Borel probability measure $m$ such that $m$-almost every vector is frequently
hypercyclic for $A$. -/
theorem exists_complexGaussian_ae_isFrequentlyHypercyclicVector_of_perfectlySpanning
    {A : H →L[ℂ] H} (hA : HasPerfectlySpanningUnimodularEigenvectors A) :
    ∃ m : Measure H, IsComplexGaussianMeasure m ∧ m.IsOpenPosMeasure ∧
      MeasurePreserving A m m ∧ Ergodic A m ∧ ∀ᵐ x ∂m, IsFrequentlyHypercyclicVector A x := by
  obtain ⟨m, hm_gauss, hm_open, hm_mp, hm_erg⟩ :=
    exists_complexGaussian_ergodic_of_perfectlySpanning hA
  have : IsProbabilityMeasure m := hm_gauss.1
  have : m.IsOpenPosMeasure := hm_open
  exact ⟨m, hm_gauss, hm_open, hm_mp, hm_erg, ae_isFrequentlyHypercyclicVector_of_ergodic hm_erg⟩

/-- Every continuous $\mathbb{C}$-linear operator on a separable complex Hilbert space admitting a
perfectly spanning set of unimodular eigenvectors is frequently hypercyclic. -/
theorem isFrequentlyHypercyclic_of_perfectlySpanning
    {A : H →L[ℂ] H} (hA : HasPerfectlySpanningUnimodularEigenvectors A) :
    IsFrequentlyHypercyclic A := by
  obtain ⟨m, hm_gauss, hm_open, _, hm_erg⟩ :=
    exists_complexGaussian_ergodic_of_perfectlySpanning hA
  have : IsProbabilityMeasure m := hm_gauss.1
  have : m.IsOpenPosMeasure := hm_open
  exact isFrequentlyHypercyclic_of_ergodic hm_erg

end BayartGrivauxTheorem

/-! ### 5. Concrete Positive and Negative Realizations -/

section Realizations

/-- **Positive infinite-dimensional realization**: on $\ell^2(\mathbb{N}, \mathbb{C})$ equipped with
its Borel $\sigma$-algebra, there exists a continuous $\mathbb{C}$-linear operator (twice the
backward shift) admitting a full-support complex Gaussian invariant ergodic Borel probability
measure. -/
theorem exists_complexGaussian_ergodic_l2Nat :
    let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := borel (lp (fun _ : ℕ ↦ ℂ) 2)
    have : BorelSpace (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨rfl⟩
    ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (m : Measure (lp (fun _ : ℕ ↦ ℂ) 2)),
      IsComplexGaussianMeasure m ∧ m.IsOpenPosMeasure ∧
        MeasurePreserving A m m ∧ Ergodic A m := by
  let _ : MeasurableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := borel (lp (fun _ : ℕ ↦ ℂ) 2)
  have : BorelSpace (lp (fun _ : ℕ ↦ ℂ) 2) := ⟨rfl⟩
  obtain ⟨A, hA⟩ := exists_hasPerfectlySpanningUnimodularEigenvectors
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := lp.separableSpace (by norm_num)
  have : SecondCountableTopology (lp (fun _ : ℕ ↦ ℂ) 2) :=
    UniformSpace.secondCountable_of_separable _
  obtain ⟨m, hm⟩ := exists_complexGaussian_ergodic_of_perfectlySpanning hA
  exact ⟨A, m, hm⟩

/-- **Negative finite-dimensional witness**: on $\mathbb{C}$, the identity operator
$\mathrm{id}_{\mathbb{C}}$ admits no full-support Borel probability measure with respect to which
it is ergodic. -/
theorem not_exists_openPos_ergodic_id_complex :
    ¬ ∃ m : Measure ℂ, IsProbabilityMeasure m ∧ m.IsOpenPosMeasure ∧
      Ergodic (ContinuousLinearMap.id ℂ ℂ) m := by
  rintro ⟨m, hm_prob, hm_open, hm_erg⟩
  let U₁ : Set ℂ := Metric.ball (0 : ℂ) (1 / 2)
  let U₂ : Set ℂ := Metric.ball (2 : ℂ) (1 / 2)
  have hU₁_pos : m U₁ ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero m ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hU₂_pos : m U₂ ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero m ⟨2, Metric.mem_ball_self (by norm_num)⟩
  have hdisj : Disjoint U₁ U₂ := Metric.ball_disjoint_ball (by
    rw [dist_zero_left, Complex.norm_ofNat]; norm_num)
  have hU₁_ne_one : m U₁ ≠ 1 := fun h1 ↦ by
    have hcompl : m U₁ᶜ = 0 := (prob_compl_eq_zero_iff Metric.isOpen_ball.measurableSet).mpr h1
    exact hU₂_pos (measure_mono_null hdisj.subset_compl_left hcompl)
  rcases hm_erg.prob_eq_zero_or_one Metric.isOpen_ball.measurableSet.nullMeasurableSet
      (by simp) with h0 | h1
  · exact hU₁_pos h0
  · exact hU₁_ne_one h1

end Realizations

end Dynamics
