/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.TimeSeries.BartlettCLT

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import PaperLib.Statistics.TimeSeries.SampleAutocovarianceCLT
import TauCeti.Probability.Moments.Variance

/-!
# Multivariate Central Limit Theorem for Sample Autocorrelations (Bartlett's Formula)

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
Bartlett's multivariate central limit theorem for sample autocorrelations
$\hat{\rho}_N(h) = \hat{\gamma}_N(h)/\hat{\gamma}_N(0)$ ($1 \le h \le K$) of causal linear
processes $X_t = \sum_{j=0}^\infty \psi_j Z_{t-j}$ with $\sum_{j=0}^\infty |\psi_j| < \infty$,
i.i.d. zero-mean finite-fourth-moment innovations, and $\gamma_X(0) > 0$, via the multivariate
delta method applied to `ProbabilityTheory.tendstoInDistribution_sqrt_mul_linearSampleAutocov` and
the exact Bartlett Jacobian congruence identity canceling the fourth-moment kurtosis term
$(\eta - 3)$.

## Main definitions

* `ProbabilityTheory.bartlettAutocorrJac`: $K \times (K + 1)$ Jacobian matrix of the
  autocorrelation map $(\gamma_0, \dots, \gamma_K) \mapsto (\gamma_1/\gamma_0, \dots,
  \gamma_K/\gamma_0)$.

## Main results

* `ProbabilityTheory.bartlettAutocorrJac_def`, `ProbabilityTheory.bartlettAutocorrJac_apply`:
  definitional and entrywise evaluation lemmas for `ProbabilityTheory.bartlettAutocorrJac`.
* `ProbabilityTheory.bartlettAutocorrJac_mul_bartlettAutocovCovMatrix`: exact matrix congruence
  identity $\mathbf{J}\,\mathbf{V}(K, \gamma, \eta)\,\mathbf{J}^\top = \mathbf{W}(K, \rho)$
  showing kurtosis cancellation and exact recovery of Bartlett's autocorrelation covariance matrix.
* `ProbabilityTheory.tendstoInDistribution_sqrt_mul_linearSampleAutocorr`: multivariate central
  limit theorem $\sqrt{N}(\hat{\rho}_N(i) - \rho_X(i))_{i=1}^K \xrightarrow{d}
  \mathcal{N}_K(0, \mathbf{W}(K, \rho_X))$.
* `ProbabilityTheory.exists_nontrivial_bartlettAutocorrCLT_witness`,
  `ProbabilityTheory.exists_nontrivial_zero_filter_bartlettAutocorr_witness`: non-vacuity
  $\mathrm{MA}(1)$ witness and zero-filter sharpness witness on $\mathbb{Z} \to \mathrm{Bool}$.

## References

* M. S. Bartlett, *On the Theoretical Specification and Sampling Properties of Autocorrelated
  Time-Series*, Supplement to the Journal of the Royal Statistical Society 8 (1946), 27–41,
  `doi:10.2307/2983611`.
* T. W. Anderson and A. M. Walker, *On the Asymptotic Distribution of the Autocorrelations of a
  Sample from a Linear Stochastic Process*, The Annals of Mathematical Statistics 35 (1964),
  1296–1303, `doi:10.1214/aoms/1177703285`.
* P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer,
  New York, 1991, Theorem 7.2.2, `doi:10.1007/978-1-4419-0320-4`.
* Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi, *Autocovariance Estimation in the
  Presence of Changepoints*, arXiv:2102.10669 (2021) (source licensed under CC BY 4.0).

## Tags

time series, sample autocorrelation, Bartlett's formula, central limit theorem, delta method
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Private Summability, Integer-Series, and Innovation Helpers -/

section PrivateHelpers

private lemma tsum_int_eq_zero_add_nat_add_neg {f : ℤ → ℝ} (hf : Summable f) :
    ∑' r : ℤ, f r = f 0 + ∑' u : ℕ, (f ((u : ℤ) + 1) + f (-((u : ℤ) + 1))) := by
  have hnat : Summable (fun n : ℕ ↦ f (n : ℤ)) := hf.comp_injective Nat.cast_injective
  have hneg : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
    hf.comp_injective fun _ _ h ↦ by omega
  have hpos_tail : Summable (fun u : ℕ ↦ f ((u : ℤ) + 1)) :=
    ((summable_nat_add_iff 1).mpr hnat).congr fun u ↦ by push_cast; rfl
  have hcongr : ∑' u : ℕ, f (((u + 1 : ℕ) : ℤ)) = ∑' u : ℕ, f ((u : ℤ) + 1) :=
    tsum_congr fun u ↦ by push_cast; rfl
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add, Nat.cast_zero, hcongr,
    add_assoc, ← hpos_tail.tsum_add hneg]

private lemma summable_mul_of_summable_sq {ι : Type*} {f g : ι → ℝ}
    (hf : Summable (fun x ↦ f x ^ 2)) (hg : Summable (fun x ↦ g x ^ 2)) :
    Summable (fun x ↦ f x * g x) := by
  refine Summable.of_norm_bounded ((hf.add hg).mul_left (1 / 2)) fun x ↦ ?_
  rw [Real.norm_eq_abs]
  rcases le_or_gt 0 (f x * g x) with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (f x - g x)]
  · rw [abs_of_neg h]; nlinarith [sq_nonneg (f x + g x)]

private lemma summable_mul_shift_int_ac {f : ℤ → ℝ}
    (hf2 : Summable (fun r : ℤ ↦ f r ^ 2)) (a b : ℤ) :
    Summable (fun r : ℤ ↦ f (r + a) * f (r + b)) :=
  summable_mul_of_summable_sq (hf2.comp_injective fun _ _ h ↦ by omega)
    (hf2.comp_injective fun _ _ h ↦ by omega)

private lemma summable_nat_add_shift_sq {ρ : ℤ → ℝ} (hρ2 : Summable (fun r : ℤ ↦ ρ r ^ 2))
    (k : ℤ) :
    Summable (fun u : ℕ ↦ (ρ ((u : ℤ) + 1 + k) + ρ ((u : ℤ) + 1 - k)) ^ 2) := by
  have h1 : Summable (fun u : ℕ ↦ ρ ((u : ℤ) + 1 + k) ^ 2) :=
    hρ2.comp_injective fun _ _ h ↦ by omega
  have h2 : Summable (fun u : ℕ ↦ ρ ((u : ℤ) + 1 - k) ^ 2) :=
    hρ2.comp_injective fun _ _ h ↦ by omega
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun u ↦ ?_) ((h1.add h2).mul_left 2)
  nlinarith [sq_nonneg (ρ ((u : ℤ) + 1 + k) - ρ ((u : ℤ) + 1 - k))]

private lemma iid_isWhiteNoise_ac {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ) : IsWhiteNoise Z σSq μ := by
  have hmem2 (t : ℤ) : MemLp (Z t) 2 μ :=
    ((hZ_ident t).symm.memLp_snd hZ_mem4).mono_exponent (by norm_num)
  exact ⟨hmem2, fun t ↦ (hZ_ident t).integral_eq.trans hZ_mean,
    fun t ↦ (hZ_ident t).variance_eq.trans hZ_var, fun t s hts ↦
      (hZ_indep.indepFun hts).covariance_eq_zero (hmem2 t) (hmem2 s)⟩

private lemma rademacherCoordProcess_iid_ac :
    let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    iIndepFun rademacherCoordProcess μrad ∧
      (∀ t : ℤ, IdentDistrib (rademacherCoordProcess t) (rademacherCoordProcess 0) μrad μrad) ∧
      (∫ ω, rademacherCoordProcess 0 ω ∂μrad = 0) ∧
      (Var[rademacherCoordProcess 0; μrad] = 1) ∧
      MemLp (rademacherCoordProcess 0) 4 μrad ∧
      (∫ ω, (rademacherCoordProcess 0 ω) ^ 4 ∂μrad - 3 * (1 : ℝ) ^ 2 =
        ((1 : ℝ) - 3) * (1 : ℝ) ^ 2) := by
  intro μrad
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  have hrad_eq : rademacherCoordProcess = fun t (ω : ℤ → Bool) ↦ φ (ω t) := by
    ext t ω; simp [φ, rademacherCoordProcess_apply]
  have hmeas (t : ℤ) : Measurable (rademacherCoordProcess t) := by
    rw [hrad_eq]; exact hφ.comp (measurable_pi_apply t)
  have hind : iIndepFun rademacherCoordProcess μrad := by
    change iIndepFun _ (Measure.infinitePi (fun _ : ℤ ↦ fairCoinMeasure))
    rw [hrad_eq]
    exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure)
      (X := fun (_ : ℤ) (b : Bool) ↦ φ b) (fun _ ↦ hφ)
  have hident (t : ℤ) :
      IdentDistrib (rademacherCoordProcess t) (rademacherCoordProcess 0) μrad μrad := by
    refine ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, ?_⟩
    have hcomp (s : ℤ) : μrad.map (rademacherCoordProcess s) = fairCoinMeasure.map φ := by
      rw [show rademacherCoordProcess s = φ ∘ fun ω : ℤ → Bool ↦ ω s by rw [hrad_eq]; rfl,
        ← Measure.map_map hφ (measurable_pi_apply s),
        show μrad.map (fun ω : ℤ → Bool ↦ ω s) = fairCoinMeasure from
          Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairCoinMeasure) s]
    rw [hcomp t, hcomp 0]
  have hmem4 : MemLp (rademacherCoordProcess 0) 4 μrad := by
    refine MemLp.of_bound (hmeas 0).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, rademacherCoordProcess_apply]; cases ω 0 <;> norm_num
  have hη : ∫ ω, (rademacherCoordProcess 0 ω) ^ 4 ∂μrad - 3 * (1 : ℝ) ^ 2 =
      ((1 : ℝ) - 3) * (1 : ℝ) ^ 2 := by
    rw [show (fun ω : ℤ → Bool ↦ (rademacherCoordProcess 0 ω) ^ 4) = fun _ ↦ (1 : ℝ) by
        ext ω; rw [rademacherCoordProcess_apply]; cases ω 0 <;> norm_num,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have hWN := isWhiteNoise_rademacherCoordProcess
  exact ⟨hind, hident, hWN.integral_eq_zero 0, hWN.variance_eq 0, hmem4, hη⟩

end PrivateHelpers

/-! ### 2. Bartlett Autocorrelation Jacobian and Covariance Congruence Identity -/

section BartlettJacobian

/-- Jacobian matrix $J \in \mathbb{R}^{K \times (K + 1)}$ of the autocorrelation transformation
$(\gamma_0, \gamma_1, \dots, \gamma_K) \mapsto (\gamma_1/\gamma_0, \dots, \gamma_K/\gamma_0)$
evaluated at $\gamma_0$ and $\rho(h) = \gamma_h / \gamma_0$:
row $i$ ($0 \le i < K$) has $-\gamma_0^{-1}\rho(i+1)$ in column $0$, $\gamma_0^{-1}$ in column
$i + 1$, and $0$ elsewhere. -/
noncomputable def bartlettAutocorrJac (K : ℕ) (ρ : ℤ → ℝ) (γ₀ : ℝ) :
    Matrix (Fin K) (Fin (K + 1)) ℝ :=
  Matrix.of fun (i : Fin K) (j : Fin (K + 1)) ↦
    if j.val = 0 then -(γ₀⁻¹ * ρ ((i.val : ℤ) + 1))
    else if j.val = i.val + 1 then γ₀⁻¹
    else 0

/-- Definitional equality for `ProbabilityTheory.bartlettAutocorrJac`. -/
theorem bartlettAutocorrJac_def (K : ℕ) (ρ : ℤ → ℝ) (γ₀ : ℝ) :
    bartlettAutocorrJac K ρ γ₀ =
      Matrix.of fun (i : Fin K) (j : Fin (K + 1)) ↦
        if j.val = 0 then -(γ₀⁻¹ * ρ ((i.val : ℤ) + 1))
        else if j.val = i.val + 1 then γ₀⁻¹
        else 0 := by
  rfl

/-- Entrywise evaluation of `ProbabilityTheory.bartlettAutocorrJac`. -/
@[simp, grind =]
theorem bartlettAutocorrJac_apply (K : ℕ) (ρ : ℤ → ℝ) (γ₀ : ℝ) (i : Fin K) (j : Fin (K + 1)) :
    bartlettAutocorrJac K ρ γ₀ i j =
      if j.val = 0 then -(γ₀⁻¹ * ρ ((i.val : ℤ) + 1))
      else if j.val = i.val + 1 then γ₀⁻¹
      else 0 := by
  rfl

private noncomputable def bartlettAutocorrSum (ρ : ℤ → ℝ) (a b : ℤ) : ℝ :=
  ∑' r : ℤ, (ρ r * ρ (r - a + b) + ρ (r + b) * ρ (r - a))

private lemma bartlettAutocorrSum_ij_eq {ρ : ℤ → ℝ} (hρ_neg : ∀ h : ℤ, ρ (-h) = ρ h)
    (hρ2 : Summable (fun r : ℤ ↦ ρ r ^ 2)) (i₁ j₁ : ℤ) :
    bartlettAutocorrSum ρ i₁ j₁ =
      2 * ρ i₁ * ρ j₁ +
        ∑' u : ℕ, (ρ ((u : ℤ) + 1 + i₁) + ρ ((u : ℤ) + 1 - i₁)) *
          (ρ ((u : ℤ) + 1 + j₁) + ρ ((u : ℤ) + 1 - j₁)) := by
  have h1 : Summable (fun r : ℤ ↦ ρ r * ρ (r - i₁ + j₁)) := by
    simpa [sub_eq_add_neg, add_assoc] using summable_mul_shift_int_ac hρ2 0 (-i₁ + j₁)
  have h2 : Summable (fun r : ℤ ↦ ρ (r + j₁) * ρ (r - i₁)) := by
    simpa [sub_eq_add_neg] using summable_mul_shift_int_ac hρ2 j₁ (-i₁)
  have h1' : Summable (fun v : ℤ ↦ ρ (v + i₁) * ρ (v + j₁)) := by
    simpa using summable_mul_shift_int_ac hρ2 i₁ j₁
  have h2' : Summable (fun v : ℤ ↦ ρ (v + i₁) * ρ (v - j₁)) := by
    simpa [sub_eq_add_neg] using summable_mul_shift_int_ac hρ2 i₁ (-j₁)
  have heq1 : (∑' r : ℤ, ρ r * ρ (r - i₁ + j₁)) = ∑' v : ℤ, ρ (v + i₁) * ρ (v + j₁) := by
    rw [← (Equiv.addRight i₁).tsum_eq]
    exact tsum_congr fun v ↦ by simp only [Equiv.coe_addRight]; congr 2; ring
  have heq2 : (∑' r : ℤ, ρ (r + j₁) * ρ (r - i₁)) = ∑' v : ℤ, ρ (v + i₁) * ρ (v - j₁) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun v ↦ ?_
    simp only [Equiv.neg_apply]
    rw [show -v + j₁ = -(v - j₁) by ring, show -v - i₁ = -(v + i₁) by ring, hρ_neg, hρ_neg,
      mul_comm]
  rw [bartlettAutocorrSum, h1.tsum_add h2, heq1, heq2, ← h1'.tsum_add h2',
    tsum_int_eq_zero_add_nat_add_neg (h1'.add h2')]
  simp only [zero_add, zero_sub, hρ_neg j₁,
    show ρ i₁ * ρ j₁ + ρ i₁ * ρ j₁ = 2 * ρ i₁ * ρ j₁ by ring]
  congr 1
  refine tsum_congr fun u ↦ ?_
  rw [show -((u : ℤ) + 1) + i₁ = -((u : ℤ) + 1 - i₁) by ring,
    show -((u : ℤ) + 1) + j₁ = -((u : ℤ) + 1 - j₁) by ring,
    show -((u : ℤ) + 1) - j₁ = -((u : ℤ) + 1 + j₁) by ring,
    hρ_neg ((u : ℤ) + 1 - i₁), hρ_neg ((u : ℤ) + 1 - j₁), hρ_neg ((u : ℤ) + 1 + j₁)]
  ring

private lemma bartlettAutocorrSum_zero_right {ρ : ℤ → ℝ} (hρ0 : ρ 0 = 1)
    (hρ_neg : ∀ h : ℤ, ρ (-h) = ρ h) (hρ2 : Summable (fun r : ℤ ↦ ρ r ^ 2)) (i₁ j₁ : ℤ) :
    ρ j₁ * bartlettAutocorrSum ρ i₁ 0 =
      2 * ρ i₁ * ρ j₁ +
        ∑' u : ℕ, 2 * ρ j₁ * ρ ((u : ℤ) + 1) * (ρ ((u : ℤ) + 1 + i₁) + ρ ((u : ℤ) + 1 - i₁)) := by
  have hsum : Summable (fun r : ℤ ↦ ρ r * ρ (r - i₁)) := by
    simpa [sub_eq_add_neg] using summable_mul_shift_int_ac hρ2 0 (-i₁)
  have hS : bartlettAutocorrSum ρ i₁ 0 = 2 * ∑' v : ℤ, ρ v * ρ (v - i₁) := by
    simp_rw [bartlettAutocorrSum, add_zero, ← two_mul, tsum_mul_left]
  rw [hS, tsum_int_eq_zero_add_nat_add_neg hsum, zero_sub, hρ0, one_mul, hρ_neg i₁,
    show ρ j₁ * (2 * (ρ i₁ + ∑' u : ℕ, (ρ ((u : ℤ) + 1) * ρ ((u : ℤ) + 1 - i₁) +
        ρ (-((u : ℤ) + 1)) * ρ (-((u : ℤ) + 1) - i₁)))) =
      2 * ρ i₁ * ρ j₁ + (2 * ρ j₁) * ∑' u : ℕ, (ρ ((u : ℤ) + 1) * ρ ((u : ℤ) + 1 - i₁) +
        ρ (-((u : ℤ) + 1)) * ρ (-((u : ℤ) + 1) - i₁)) by ring,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun u ↦ ?_
  rw [show -((u : ℤ) + 1) - i₁ = -((u : ℤ) + 1 + i₁) by ring, hρ_neg, hρ_neg]
  ring

private lemma bartlettAutocorrSum_zero_left {ρ : ℤ → ℝ} (hρ0 : ρ 0 = 1)
    (hρ_neg : ∀ h : ℤ, ρ (-h) = ρ h) (hρ2 : Summable (fun r : ℤ ↦ ρ r ^ 2)) (i₁ j₁ : ℤ) :
    ρ i₁ * bartlettAutocorrSum ρ 0 j₁ =
      2 * ρ i₁ * ρ j₁ +
        ∑' u : ℕ, 2 * ρ i₁ * ρ ((u : ℤ) + 1) * (ρ ((u : ℤ) + 1 + j₁) + ρ ((u : ℤ) + 1 - j₁)) := by
  have hsum : Summable (fun r : ℤ ↦ ρ r * ρ (r + j₁)) := by
    simpa using summable_mul_shift_int_ac hρ2 0 j₁
  have hS : bartlettAutocorrSum ρ 0 j₁ = 2 * ∑' v : ℤ, ρ v * ρ (v + j₁) := by
    simp_rw [bartlettAutocorrSum, sub_zero, mul_comm (ρ (_ + j₁)) (ρ _), ← two_mul, tsum_mul_left]
  rw [hS, tsum_int_eq_zero_add_nat_add_neg hsum, zero_add, hρ0, one_mul,
    show ρ i₁ * (2 * (ρ j₁ + ∑' u : ℕ, (ρ ((u : ℤ) + 1) * ρ ((u : ℤ) + 1 + j₁) +
        ρ (-((u : ℤ) + 1)) * ρ (-((u : ℤ) + 1) + j₁)))) =
      2 * ρ i₁ * ρ j₁ + (2 * ρ i₁) * ∑' u : ℕ, (ρ ((u : ℤ) + 1) * ρ ((u : ℤ) + 1 + j₁) +
        ρ (-((u : ℤ) + 1)) * ρ (-((u : ℤ) + 1) + j₁)) by ring,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun u ↦ ?_
  rw [show -((u : ℤ) + 1) + j₁ = -((u : ℤ) + 1 - j₁) by ring, hρ_neg, hρ_neg]
  ring

private lemma bartlettAutocorrSum_zero_zero {ρ : ℤ → ℝ} (hρ0 : ρ 0 = 1)
    (hρ_neg : ∀ h : ℤ, ρ (-h) = ρ h) (hρ2 : Summable (fun r : ℤ ↦ ρ r ^ 2)) (i₁ j₁ : ℤ) :
    ρ i₁ * ρ j₁ * bartlettAutocorrSum ρ 0 0 =
      2 * ρ i₁ * ρ j₁ + ∑' u : ℕ, 4 * ρ i₁ * ρ j₁ * ρ ((u : ℤ) + 1) ^ 2 := by
  have hS : bartlettAutocorrSum ρ 0 0 = 2 * ∑' v : ℤ, ρ v ^ 2 := by
    simp_rw [bartlettAutocorrSum, sub_zero, add_zero, ← sq, ← two_mul, tsum_mul_left]
  rw [hS, tsum_int_eq_zero_add_nat_add_neg hρ2, hρ0, one_pow,
    show ρ i₁ * ρ j₁ * (2 * (1 + ∑' u : ℕ, (ρ ((u : ℤ) + 1) ^ 2 +
        ρ (-((u : ℤ) + 1)) ^ 2))) =
      2 * ρ i₁ * ρ j₁ + (2 * ρ i₁ * ρ j₁) * ∑' u : ℕ, (ρ ((u : ℤ) + 1) ^ 2 +
        ρ (-((u : ℤ) + 1)) ^ 2) by ring,
    ← tsum_mul_left]
  congr 1
  refine tsum_congr fun u ↦ ?_
  rw [hρ_neg]
  ring

/-- **Bartlett Jacobian congruence identity** (Brockwell and Davis, Theorem 7.2.2): for any even,
square-summable autocovariance function $\gamma : \mathbb{Z} \to \mathbb{R}$ with
$\gamma(0) \neq 0$, normalized autocorrelation $\rho(h) = \gamma(h)/\gamma(0)$, and any kurtosis
parameter $\eta \in \mathbb{R}$,
$$\mathbf{J}\,\mathbf{V}(K, \gamma, \eta)\,\mathbf{J}^\top = \mathbf{W}(K, \rho),$$
where the fourth-moment kurtosis term $(\eta - 3)$ cancels identically. -/
theorem bartlettAutocorrJac_mul_bartlettAutocovCovMatrix {γ ρ : ℤ → ℝ}
    (heven : ∀ h : ℤ, γ (-h) = γ h) (hγ₀ : γ 0 ≠ 0) (hρ : ∀ h : ℤ, ρ h = γ h / γ 0)
    (hγ2 : Summable (fun r : ℤ ↦ γ r ^ 2)) (K : ℕ) (η : ℝ) :
    bartlettAutocorrJac K ρ (γ 0) * bartlettAutocovCovMatrix K γ η *
        (bartlettAutocorrJac K ρ (γ 0)).transpose =
      bartlettAutocorrCovMatrix K ρ := by
  -- Step 1: Establish parity, unit normalization, and square-summability of `ρ`.
  have hρ0 : ρ 0 = 1 := by rw [hρ 0, div_self hγ₀]
  have hρ_neg (h : ℤ) : ρ (-h) = ρ h := by rw [hρ (-h), heven h, ← hρ h]
  have hρ2 : Summable (fun r : ℤ ↦ ρ r ^ 2) := by
    have heq : (fun r : ℤ ↦ ρ r ^ 2) = fun r ↦ (γ 0)⁻¹ ^ 2 * γ r ^ 2 := by
      ext r; rw [hρ r, div_eq_inv_mul, mul_pow]
    rw [heq]; exact hγ2.mul_left _
  let J := bartlettAutocorrJac K ρ (γ 0)
  let V := bartlettAutocovCovMatrix K γ η
  have hV_eq (a b : Fin (K + 1)) :
      V a b = (η - 3) * γ (a.val : ℤ) * γ (b.val : ℤ) +
        (γ 0) ^ 2 * bartlettAutocorrSum ρ (a.val : ℤ) (b.val : ℤ) := by
    dsimp only [V, bartlettAutocorrSum]
    rw [bartlettAutocovCovMatrix_apply]
    have heq : (fun r : ℤ ↦ γ r * γ (r - (a.val : ℤ) + (b.val : ℤ)) +
          γ (r + (b.val : ℤ)) * γ (r - (a.val : ℤ))) =
        fun r ↦ (γ 0) ^ 2 * (ρ r * ρ (r - (a.val : ℤ) + (b.val : ℤ)) +
          ρ (r + (b.val : ℤ)) * ρ (r - (a.val : ℤ))) := by
      ext r
      have hγu (u : ℤ) : γ u = γ 0 * ρ u := by rw [hρ u, mul_div_cancel₀ _ hγ₀]
      rw [hγu r, hγu (r - (a.val : ℤ) + (b.val : ℤ)),
        hγu (r + (b.val : ℤ)), hγu (r - (a.val : ℤ))]
      ring
    rw [heq, tsum_mul_left]
  -- Step 2: Expand `(J * V * Jᵀ) i j`, canceling `(η - 3)` identically.
  have hJV (i : Fin K) (b : Fin (K + 1)) :
      (J * V) i b = -(γ 0)⁻¹ * ρ ((i.val : ℤ) + 1) * V 0 b + (γ 0)⁻¹ * V i.succ b := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [J, bartlettAutocorrJac_apply, Fin.val_zero, ↓reduceIte, Fin.val_succ,
      Nat.succ_ne_zero, add_left_inj]
    have hsum : (∑ x : Fin K, (if x.val = i.val then (γ 0)⁻¹ else 0) * V x.succ b) =
        (γ 0)⁻¹ * V i.succ b := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [show x.val ≠ i.val from fun h ↦ hx (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    rw [hsum]; ring
  ext i j
  have hJVJ :
      (J * V * J.transpose) i j =
        -(γ 0)⁻¹ * ρ ((j.val : ℤ) + 1) * (J * V) i 0 + (γ 0)⁻¹ * (J * V) i j.succ := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [Matrix.transpose_apply, J, bartlettAutocorrJac_apply, Fin.val_zero, ↓reduceIte,
      Fin.val_succ, Nat.succ_ne_zero, add_left_inj]
    have hsum : (∑ x : Fin K, (J * V) i x.succ * if x.val = j.val then (γ 0)⁻¹ else 0) =
        (γ 0)⁻¹ * (J * V) i j.succ := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro x _ hx; simp [show x.val ≠ j.val from fun h ↦ hx (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    rw [hsum]; ring
  let i₁ : ℤ := (i.val : ℤ) + 1; let j₁ : ℤ := (j.val : ℤ) + 1
  have hcomb :
      (J * V * J.transpose) i j =
        ρ i₁ * ρ j₁ * bartlettAutocorrSum ρ 0 0 - ρ i₁ * bartlettAutocorrSum ρ 0 j₁ -
          ρ j₁ * bartlettAutocorrSum ρ i₁ 0 + bartlettAutocorrSum ρ i₁ j₁ := by
    rw [hJVJ, hJV i 0, hJV i j.succ, hV_eq 0 0, hV_eq 0 j.succ, hV_eq i.succ 0,
      hV_eq i.succ j.succ]
    simp only [Fin.val_zero, CharP.cast_eq_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hγi : γ i₁ = γ 0 * ρ i₁ := by rw [hρ i₁, mul_div_cancel₀ _ hγ₀]
    have hγj : γ j₁ = γ 0 * ρ j₁ := by rw [hρ j₁, mul_div_cancel₀ _ hγ₀]
    dsimp only [i₁, j₁] at hγi hγj ⊢
    rw [hγi, hγj]; field_simp [hγ₀]; ring
  -- Step 3: Fold each `ℤ`-series onto `ℕ` and combine termwise into `bartlettAutocorrCovMatrix`.
  let A (u : ℕ) : ℝ := ρ ((u : ℤ) + 1 + i₁) + ρ ((u : ℤ) + 1 - i₁)
  let B (u : ℕ) : ℝ := ρ ((u : ℤ) + 1 + j₁) + ρ ((u : ℤ) + 1 - j₁)
  have hA2 : Summable (fun u : ℕ ↦ A u ^ 2) := summable_nat_add_shift_sq hρ2 i₁
  have hB2 : Summable (fun u : ℕ ↦ B u ^ 2) := summable_nat_add_shift_sq hρ2 j₁
  have hρ_nat : Summable (fun u : ℕ ↦ ρ ((u : ℤ) + 1) ^ 2) :=
    hρ2.comp_injective fun u v h ↦ by omega
  have hs1 : Summable (fun u : ℕ ↦ 4 * ρ i₁ * ρ j₁ * ρ ((u : ℤ) + 1) ^ 2) :=
    hρ_nat.mul_left _
  have hs2 : Summable (fun u : ℕ ↦ 2 * ρ i₁ * ρ ((u : ℤ) + 1) * B u) := by
    convert (summable_mul_of_summable_sq hρ_nat hB2).mul_left (2 * ρ i₁) using 2 with u; ring
  have hs3 : Summable (fun u : ℕ ↦ 2 * ρ j₁ * ρ ((u : ℤ) + 1) * A u) := by
    convert (summable_mul_of_summable_sq hρ_nat hA2).mul_left (2 * ρ j₁) using 2 with u; ring
  have hs4 : Summable (fun u : ℕ ↦ A u * B u) := summable_mul_of_summable_sq hA2 hB2
  rw [hcomb, bartlettAutocorrSum_zero_zero hρ0 hρ_neg hρ2 i₁ j₁,
    bartlettAutocorrSum_zero_left hρ0 hρ_neg hρ2 i₁ j₁,
    bartlettAutocorrSum_zero_right hρ0 hρ_neg hρ2 i₁ j₁,
    bartlettAutocorrSum_ij_eq hρ_neg hρ2 i₁ j₁,
    show (2 * ρ i₁ * ρ j₁ + ∑' u : ℕ, 4 * ρ i₁ * ρ j₁ * ρ ((u : ℤ) + 1) ^ 2) -
        (2 * ρ i₁ * ρ j₁ + ∑' u : ℕ, 2 * ρ i₁ * ρ ((u : ℤ) + 1) * B u) -
        (2 * ρ i₁ * ρ j₁ + ∑' u : ℕ, 2 * ρ j₁ * ρ ((u : ℤ) + 1) * A u) +
        (2 * ρ i₁ * ρ j₁ + ∑' u : ℕ, A u * B u) =
      ((∑' u : ℕ, 4 * ρ i₁ * ρ j₁ * ρ ((u : ℤ) + 1) ^ 2) -
        (∑' u : ℕ, 2 * ρ i₁ * ρ ((u : ℤ) + 1) * B u) -
        (∑' u : ℕ, 2 * ρ j₁ * ρ ((u : ℤ) + 1) * A u)) +
        ∑' u : ℕ, A u * B u by ring,
    ← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub hs3, ← ((hs1.sub hs2).sub hs3).tsum_add hs4,
    bartlettAutocorrCovMatrix_apply]
  refine tsum_congr fun u ↦ ?_; dsimp only [A, B, i₁, j₁]; ring

end BartlettJacobian

/-! ### 3. Multivariate Sample Autocorrelation Central Limit Theorem -/

section SampleAutocorrelationCLT

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma aemeasurable_linearSampleAutocov {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ) {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    (N h : ℕ) :
    AEMeasurable (fun ω ↦ linearSampleAutocov (causalLinearProcess ψ Z) N h ω) μ := by
  have hWN := iid_isWhiteNoise_ac hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hm (t : ℤ) : AEMeasurable (causalLinearProcess ψ Z t) μ :=
    (hWN.memLp_causalLinearProcess hψ t).aemeasurable
  simp_rw [linearSampleAutocov_def]
  exact ((Finset.aemeasurable_fun_sum _ fun t _ ↦ (hm t).mul (hm (t + (h : ℤ)))).const_mul _)

/-- **Multivariate central limit theorem for sample autocorrelations** (Brockwell–Davis,
Theorem 7.2.2): for any $\ell^1$ causal linear process $X_t = \sum_{j=0}^\infty \psi_j Z_{t-j}$
driven by i.i.d. zero-mean finite-fourth-moment innovations with $\gamma_X(0) > 0$, the
normalized sample autocorrelation vector $\sqrt{N}(\hat{\rho}_N(i) - \rho_X(i))_{i=1}^K$
converges in distribution to any centered multivariate Gaussian vector with Bartlett covariance
matrix `ProbabilityTheory.bartlettAutocorrCovMatrix K ρ_X`. -/
theorem tendstoInDistribution_sqrt_mul_linearSampleAutocorr
    {Z : ℤ → Ω → ℝ} {σSq η : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq)
    (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hη : (∫ ω, (Z 0 ω) ^ 4 ∂μ) - 3 * σSq ^ 2 = (η - 3) * σSq ^ 2)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    (hγ₀ : 0 < autocovariance (causalLinearProcess ψ Z) μ 0)
    {K : ℕ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → EuclideanSpace ℝ (Fin K)}
    (hW : HasLaw W (multivariateGaussian 0 (bartlettAutocorrCovMatrix K
      (fun h : ℤ ↦ autocovariance (causalLinearProcess ψ Z) μ h /
        autocovariance (causalLinearProcess ψ Z) μ 0))) P') :
    TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin K ↦
        linearSampleAutocorr (causalLinearProcess ψ Z) N (i.val + 1) ω -
          autocovariance (causalLinearProcess ψ Z) μ ((i.val : ℤ) + 1) /
            autocovariance (causalLinearProcess ψ Z) μ 0)
      atTop W (fun _ ↦ μ) P' := by
  -- Step 1: Assemble the white-noise hypothesis, autocovariance CLT, and Jacobian congruence.
  let X := causalLinearProcess ψ Z
  let γ : ℤ → ℝ := autocovariance X μ
  let ρ : ℤ → ℝ := fun h ↦ γ h / γ 0
  let V := bartlettAutocovCovMatrix K γ η
  let J := bartlettAutocorrJac K ρ (γ 0)
  have hWN := iid_isWhiteNoise_ac hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hws := hWN.isWeaklyStationary_causalLinearProcess hψ
  have hV_psd : V.PosSemidef := posSemidef_bartlettAutocovCovMatrix hZ_indep hZ_ident hZ_mean
    hZ_var hZ_mem4 hη hψ K
  have hJ_cong : J * V * J.transpose = bartlettAutocorrCovMatrix K ρ :=
    bartlettAutocorrJac_mul_bartlettAutocovCovMatrix hws.autocovariance_neg hγ₀.ne'
      (fun _ ↦ rfl) (summable_sq_autocovariance_causalLinearProcess hWN hψ) K η
  have hclt_cov : TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin (K + 1) ↦
        linearSampleAutocov X N i.val ω - γ (i.val : ℤ))
      atTop (id : EuclideanSpace ℝ (Fin (K + 1)) → _) (fun _ ↦ μ) (multivariateGaussian 0 V) :=
    tendstoInDistribution_sqrt_mul_linearSampleAutocov hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hη hψ HasLaw.id
  -- Step 2: Differentiate the autocorrelation quotient map `g` at `θ` with Jacobian `J`.
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin (K + 1)) := fun N ω ↦
    WithLp.toLp 2 fun i : Fin (K + 1) ↦ linearSampleAutocov X N i.val ω
  let θ : EuclideanSpace ℝ (Fin (K + 1)) :=
    WithLp.toLp 2 fun i : Fin (K + 1) ↦ γ (i.val : ℤ)
  let g : EuclideanSpace ℝ (Fin (K + 1)) → EuclideanSpace ℝ (Fin K) := fun x ↦
    WithLp.toLp 2 fun i : Fin K ↦ x i.succ / x 0
  have hY_aem (N : ℕ) : AEMeasurable (Y N) μ :=
    (EuclideanSpace.equiv (Fin (K + 1)) ℝ).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦
        aemeasurable_linearSampleAutocov hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ N i.val)
  have hg_meas : Measurable g :=
    (EuclideanSpace.equiv (Fin K) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).continuous.measurable).div
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (K + 1))).continuous.measurable)
  have hg_fderiv :
      HasFDerivAt g (LinearMap.toContinuousLinearMap J.toEuclideanLin) θ := by
    have h0 : θ 0 = γ 0 := by simp [θ]
    have hinv :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (K + 1)) ↦ (x 0)⁻¹)
          ((-(γ 0 ^ 2)⁻¹) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (K + 1)))) θ := by
      have hcomp := (hasDerivAt_inv (by
          rw [EuclideanSpace.coe_proj]; dsimp only; rw [h0]; exact hγ₀.ne')).hasFDerivAt.comp θ
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (K + 1))).hasFDerivAt
      refine hcomp.congr_fderiv ?_
      ext u; simp [h0, mul_comm]
    have hcoord (i : Fin K) :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (K + 1)) ↦ x i.succ / x 0)
          ((γ 0)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i.succ +
            (-(γ 0)⁻¹ * ρ ((i.val : ℤ) + 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (K + 1)))
          θ := by
      have hmul := (EuclideanSpace.proj (𝕜 := ℝ) i.succ).hasFDerivAt.mul hinv
      have hdiv_eq : (fun x : EuclideanSpace ℝ (Fin (K + 1)) ↦ x i.succ / x 0) =
          fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.succ) x * (x 0)⁻¹ := by
        ext x; simp [div_eq_mul_inv]
      rw [hdiv_eq]
      refine hmul.congr_fderiv ?_
      ext u
      have hi : θ i.succ = γ ((i.val : ℤ) + 1) := by simp [θ]
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, h0, hi]
      have hρi : ρ ((i.val : ℤ) + 1) = γ ((i.val : ℤ) + 1) / γ 0 := rfl
      rw [hρi]; field_simp [hγ₀.ne']; ring
    have hpi := hasFDerivAt_pi.mpr hcoord
    have he := (EuclideanSpace.equiv (Fin K) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ hpi
    refine he.congr_fderiv ?_
    ext u i
    have hlhs :
        (((EuclideanSpace.equiv (Fin K) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun j : Fin K ↦
            (γ 0)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) j.succ +
            (-(γ 0)⁻¹ * ρ ((j.val : ℤ) + 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (K + 1))))
          u).ofLp i =
        (γ 0)⁻¹ * u.ofLp i.succ + (-(γ 0)⁻¹ * ρ ((i.val : ℤ) + 1)) * u.ofLp 0 := by
      simp [EuclideanSpace.equiv]
    have hsum : (∑ x : Fin K, J i x.succ * u.ofLp x.succ) = (γ 0)⁻¹ * u.ofLp i.succ := by
      rw [Finset.sum_eq_single i]
      · simp [J, bartlettAutocorrJac_apply]
      · intro x _ hx
        simp [J, bartlettAutocorrJac_apply, show x.val ≠ i.val from fun h ↦ hx (Fin.ext h)]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hrhs : ((LinearMap.toContinuousLinearMap J.toEuclideanLin) u).ofLp i =
        -(γ 0)⁻¹ * ρ ((i.val : ℤ) + 1) * u.ofLp 0 + (γ 0)⁻¹ * u.ofLp i.succ := by
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_succ, hsum]
      simp [J, bartlettAutocorrJac_apply]
    rw [hlhs, hrhs]; ring
  -- Step 3: Apply the multivariate Gaussian delta method and rewrite `g(Y N) - g θ`.
  have hr : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hXZ : TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • (Y N ω - θ)) atTop
      (id : EuclideanSpace ℝ (Fin (K + 1)) → _) (fun _ ↦ μ) (multivariateGaussian 0 V) := by
    have heq_sub :
        (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • (Y N ω - θ)) =
        fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin (K + 1) ↦
          linearSampleAutocov X N i.val ω - γ (i.val : ℤ) := by
      ext N ω i; simp [Y, θ]
    simpa only [heq_sub] using hclt_cov
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    hV_psd hr hXZ (HasLaw.id (μ := multivariateGaussian 0 V))
    (fun N ↦ hg_meas.comp_aemeasurable (hY_aem N)) hg_fderiv
    (show HasLaw W (multivariateGaussian 0 (J * V * J.transpose)) P' from hJ_cong ▸ hW)
  have heq_fin :
      (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin K ↦
        linearSampleAutocorr (causalLinearProcess ψ Z) N (i.val + 1) ω -
          autocovariance (causalLinearProcess ψ Z) μ ((i.val : ℤ) + 1) /
            autocovariance (causalLinearProcess ψ Z) μ 0) =
      fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • (g (Y N ω) - g θ) := by
    ext N ω i
    simp [g, Y, θ, linearSampleAutocorr_apply, X, γ]
  simpa only [heq_fin] using hdelta

end SampleAutocorrelationCLT

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for Bartlett's sample autocorrelation CLT on a nontrivial probability space:
for the $\mathrm{MA}(1)$ process ($\psi_k = \mathbf{1}_{k \le 1}$) driven by
`rademacherCoordProcess` on $\mathbb{Z} \to \mathrm{Bool}$, $\gamma_X(0) = 2 > 0$, $\rho_X(1) =
1/2$, $\rho_X(h) = 0$ for $|h| \ge 2$, the $2 \times 2$ Bartlett autocorrelation matrix
$W = \mathbf{J}\mathbf{V}\mathbf{J}^\top$ is positive semidefinite with $W_{0,0} = 1/2 \neq 0$,
and $\sqrt{N}(\hat{\rho}_N(i) - \rho_X(i))_{i=1}^2 \xrightarrow{d} \mathcal{N}_2(0, W)$. -/
theorem exists_nontrivial_bartlettAutocorrCLT_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (Z : ℤ → Ω → ℝ) (ψ : ℕ → ℝ) (W : Matrix (Fin 2) (Fin 2) ℝ),
      Nontrivial Ω ∧
        iIndepFun Z μ ∧ (∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) ∧
        (∫ ω, Z 0 ω ∂μ = 0) ∧ Var[Z 0; μ] = 1 ∧ MemLp (Z 0) 4 μ ∧
        (∫ ω, (Z 0 ω) ^ 4 ∂μ - 3 * (1 : ℝ) ^ 2 = ((1 : ℝ) - 3) * (1 : ℝ) ^ 2) ∧
        Summable (fun k : ℕ ↦ |ψ k|) ∧
        0 < autocovariance (causalLinearProcess ψ Z) μ 0 ∧
        W = bartlettAutocorrCovMatrix 2
          (fun h : ℤ ↦ autocovariance (causalLinearProcess ψ Z) μ h /
            autocovariance (causalLinearProcess ψ Z) μ 0) ∧
        W.PosSemidef ∧ W ≠ 0 ∧ W 0 0 = 1 / 2 ∧
        TendstoInDistribution
          (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin 2 ↦
            linearSampleAutocorr (causalLinearProcess ψ Z) N (i.val + 1) ω -
              autocovariance (causalLinearProcess ψ Z) μ ((i.val : ℤ) + 1) /
                autocovariance (causalLinearProcess ψ Z) μ 0)
          atTop (id : EuclideanSpace ℝ (Fin 2) → _) (fun _ ↦ μ)
          (multivariateGaussian 0 W) := by
  let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  rcases rademacherCoordProcess_iid_ac with ⟨hind, hident, hmean, hvar, hmem4, hη⟩
  let ψ : ℕ → ℝ := fun k ↦ if k ≤ 1 then 1 else 0
  have hψ : Summable (fun k : ℕ ↦ |ψ k|) := summable_of_ne_finset_zero (s := Finset.range 2)
    fun k hk ↦ by simp [ψ, show ¬ k ≤ 1 by simp only [Finset.mem_range] at hk; omega]
  have hWN := isWhiteNoise_rademacherCoordProcess
  let γ : ℤ → ℝ := autocovariance (causalLinearProcess ψ rademacherCoordProcess) μrad
  have hγ (h : ℤ) : γ h = if h = 0 then 2 else if h.natAbs = 1 then 1 else 0 := by
    dsimp only [γ]
    rw [hWN.autocovariance_causalLinearProcess_eq hψ h, one_mul, tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      rcases eq_or_ne h 0 with rfl | hh0
      · simp [ψ]; norm_num
      · rcases eq_or_ne h.natAbs 1 with h1 | h1
        · simp [ψ, hh0, h1]
        · simp [ψ, hh0, h1, show ¬ 1 + h.natAbs ≤ 1 by omega, show ¬ h.natAbs ≤ 1 by omega]
    · intro k hk; simp [ψ, show ¬ k ≤ 1 by simp only [Finset.mem_range] at hk; omega]
  have hγ0_pos : 0 < γ 0 := by rw [hγ 0]; norm_num
  let ρ : ℤ → ℝ := fun h ↦ γ h / γ 0
  have hρ (h : ℤ) : ρ h = if h = 0 then 1 else if h.natAbs = 1 then 1 / 2 else 0 := by
    simp only [ρ, hγ h, hγ 0]; split_ifs <;> norm_num
  have hρ2 : Summable (fun h : ℤ ↦ ρ h ^ 2) := by
    convert (summable_sq_autocovariance_causalLinearProcess hWN hψ).mul_left ((γ 0)⁻¹ ^ 2) using 2
      with h
    dsimp only [ρ, γ]; rw [div_eq_inv_mul, mul_pow]
  let W : Matrix (Fin 2) (Fin 2) ℝ := bartlettAutocorrCovMatrix 2 ρ
  have hW_psd : W.PosSemidef := posSemidef_bartlettAutocorrCovMatrix 2 hρ2
  have hW00 : W 0 0 = 1 / 2 := by
    simp only [W, bartlettAutocorrCovMatrix_apply, Fin.val_zero, Nat.cast_zero, zero_add]
    rw [tsum_eq_sum (s := Finset.range 2)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [hρ]; norm_num
    · intro u hu; simp only [Finset.mem_range] at hu
      have h1 : ρ ((u : ℤ) + 1 + 1) = 0 := by
        simp [hρ, show ((u : ℤ) + 1 + 1) ≠ 0 by omega, show ((u : ℤ) + 1 + 1).natAbs ≠ 1 by omega]
      have h2 : ρ ((u : ℤ) + 1 - 1) = 0 := by
        simp [hρ, show u ≠ 0 by omega, show u ≠ 1 by omega]
      have h3 : ρ ((u : ℤ) + 1) = 0 := by
        simp [hρ, show ((u : ℤ) + 1) ≠ 0 by omega, show ((u : ℤ) + 1).natAbs ≠ 1 by omega]
      rw [h1, h2, h3]; norm_num
  have hW_ne : W ≠ 0 := fun h ↦ by
    have h0 : (0 : ℝ) = 1 / 2 := (congrFun (congrFun h 0) 0).symm.trans hW00
    norm_num at h0
  exact ⟨ℤ → Bool, inferInstance, μrad, inferInstance, rademacherCoordProcess, ψ, W,
    inferInstance, hind, hident, hmean, hvar, hmem4, hη, hψ, hγ0_pos, rfl, hW_psd, hW_ne, hW00,
    tendstoInDistribution_sqrt_mul_linearSampleAutocorr (σSq := 1) (η := 1)
      hind hident hmean hvar hmem4 hη hψ hγ0_pos (K := 2) HasLaw.id⟩

/-- Sharpness witness on a nontrivial probability space: taking the zero filter $\psi = 0$ keeps
all i.i.d. finite-fourth-moment innovation hypotheses intact while violating $\gamma_X(0) > 0$
($\gamma_X(0) = 0$), yielding $\hat{\rho}_N(h) = 0$ identically and failure of
$\hat{\rho}_N(0) \to 1$ in probability. -/
theorem exists_nontrivial_zero_filter_bartlettAutocorr_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ μ)
      (Z : ℤ → Ω → ℝ) (ψ : ℕ → ℝ),
      Nontrivial Ω ∧
        iIndepFun Z μ ∧ (∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) ∧
        (∫ ω, Z 0 ω ∂μ = 0) ∧ Var[Z 0; μ] = 1 ∧ MemLp (Z 0) 4 μ ∧
        (∫ ω, (Z 0 ω) ^ 4 ∂μ - 3 * (1 : ℝ) ^ 2 = ((1 : ℝ) - 3) * (1 : ℝ) ^ 2) ∧
        Summable (fun k : ℕ ↦ |ψ k|) ∧
        autocovariance (causalLinearProcess ψ Z) μ 0 = 0 ∧
        ¬ (0 < autocovariance (causalLinearProcess ψ Z) μ 0) ∧
        (∀ (N : ℕ) (ω : Ω) (h : ℕ), linearSampleAutocorr (causalLinearProcess ψ Z) N h ω = 0) ∧
        ¬ TendstoInMeasure μ (fun N : ℕ ↦ linearSampleAutocorr (causalLinearProcess ψ Z) N 0)
            atTop (fun _ ↦ (1 : ℝ)) := by
  let μrad := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  rcases rademacherCoordProcess_iid_ac with ⟨hind, hident, hmean, hvar, hmem4, hη⟩
  let ψ : ℕ → ℝ := 0; have hψ : Summable (fun k : ℕ ↦ |ψ k|) := by simp [ψ]
  have hWN := isWhiteNoise_rademacherCoordProcess
  have hγ0 : autocovariance (causalLinearProcess ψ rademacherCoordProcess) μrad 0 = 0 := by
    rw [hWN.autocovariance_causalLinearProcess_eq hψ 0]; simp [ψ]
  have hcorr0 (N : ℕ) (ω : ℤ → Bool) (h : ℕ) :
      linearSampleAutocorr (causalLinearProcess ψ rademacherCoordProcess) N h ω = 0 := by
    simp [linearSampleAutocorr_apply, linearSampleAutocov_apply, ψ, causalLinearProcess_apply]
  have hnot_tend : ¬ TendstoInMeasure μrad
      (fun N : ℕ ↦ linearSampleAutocorr (causalLinearProcess ψ rademacherCoordProcess) N 0)
      atTop (fun _ ↦ (1 : ℝ)) := by
    intro ht; rw [tendstoInMeasure_iff_norm] at ht
    have hhalf := ht (1 / 2) (by norm_num)
    have hset (N : ℕ) : μrad {ω | (1 / 2 : ℝ) ≤
        ‖linearSampleAutocorr (causalLinearProcess ψ rademacherCoordProcess) N 0 ω - 1‖} = 1 := by
      have heq : {ω | (1 / 2 : ℝ) ≤
          ‖linearSampleAutocorr (causalLinearProcess ψ rademacherCoordProcess) N 0 ω - 1‖} =
          Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]; rw [hcorr0 N ω 0]; norm_num
      rw [heq, measure_univ]
    simp_rw [hset] at hhalf
    exact one_ne_zero (tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℝ≥0∞))
      tendsto_const_nhds hhalf)
  exact ⟨ℤ → Bool, inferInstance, μrad, inferInstance, rademacherCoordProcess, ψ,
    inferInstance, hind, hident, hmean, hvar, hmem4, hη, hψ, hγ0, by linarith [hγ0], hcorr0,
    hnot_tend⟩

end Witnesses

end ProbabilityTheory
