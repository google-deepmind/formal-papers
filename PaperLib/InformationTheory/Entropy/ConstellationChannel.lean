/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Entropy.ComplexGaussian
public import PaperLib.InformationTheory.FisherInformation.ConstellationAWGN
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite-Constellation AWGN Entropy, Jensen Approximation, and Precoder Gradient

This module develops the exact conditional entropy and mutual information of finite constellations
over circularly symmetric complex additive white Gaussian noise (AWGN) channels, the closed-form
Jensen-inequality upper-bound approximation for conditional entropy, and the exact real Fréchet
(and conjugate Wirtinger) gradient with respect to a complex linear precoding matrix:

1. **Complex Gaussian expectation and exact constellation conditional entropy**:
   `InformationTheory.complexGaussianExpect`, `InformationTheory.constellationCondEntropy`,
   `InformationTheory.constellationMutualInfo`, and `InformationTheory.constellationPosterior`,
   bridged directly to `InformationTheory.constellationAWGNMutualInfoBits`, together with the
   differential-entropy and posterior cross-entropy identities, $[0, \log_2 |X|]$ bounds and
   strictness, constant-map invariance, and product-alphabet reduction.
2. **Jensen shift approximation**:
   `InformationTheory.constellationCondEntropyApprox` and
   `InformationTheory.constellationMutualInfoApprox`, with $[0, \log_2 |X|]$ bounds, product
   reduction, exact Gaussian overlap expectation `complexGaussianExpect_exp_neg_normSq_add`, and
   the Jensen upper bound `H(s | y) ≤ (1 / log 2 - 1) + H_approx(s | y)`.
3. **Matrix precoder Fréchet gradient**:
   `InformationTheory.pairwiseExpWeight`, `InformationTheory.pairwiseExpWeightSum`,
   `InformationTheory.pairwiseSoftmaxWeight`, `InformationTheory.pairwiseRankOneTerm`,
   `InformationTheory.approxCondEntropyGrad`, and `InformationTheory.frobInnerCLM`, with column-span
   alignment `approxCondEntropyGrad_col_mem_span_channel` and exact real Fréchet derivative
   `hasFDerivAt_constellationCondEntropyApprox` (factor `2`).
4. **Non-vacuity witnesses**:
   concrete binary phase-shift keying (`Fin 2`) witnesses for strict entropy bounds, Jensen
   inequality, nonzero precoder gradient, and strict power-scaling entropy decrease.
-/

public section

open Filter MeasureTheory Real
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Topology

namespace InformationTheory

/-! ### 1. Complex Gaussian expectation and exact constellation conditional entropy -/

section ExactConstellationEntropy

/-- Expectation of `g : ℂ → ℝ` with respect to the centered circularly symmetric complex Gaussian
distribution $\mathcal{CN}(0, \sigma^2)$ on `ℂ`. -/
@[expose] noncomputable def complexGaussianExpect (σ : ℝ) (g : ℂ → ℝ) : ℝ :=
  ∫ n : ℂ, g n * complexGaussianPDF (σ ^ 2) n

/-- Definitional unfolding of `InformationTheory.complexGaussianExpect`. -/
theorem complexGaussianExpect_def (σ : ℝ) (g : ℂ → ℝ) :
    complexGaussianExpect σ g = ∫ n : ℂ, g n * complexGaussianPDF (σ ^ 2) n := rfl

/-- At `σ = 0`, `complexGaussianExpect 0 g` vanishes identically. -/
@[simp, grind =]
theorem complexGaussianExpect_zero_sigma (g : ℂ → ℝ) :
    complexGaussianExpect 0 g = 0 := by
  simp [complexGaussianExpect_def]

/-- Expectation of a constant function under `complexGaussianExpect σ` equals `c` for `0 < σ`. -/
theorem complexGaussianExpect_const {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    complexGaussianExpect σ (fun _ ↦ c) = c := by
  rw [complexGaussianExpect_def, integral_const_mul,
    integral_complexGaussianPDF_eq_one (sq_pos_of_pos hσ), mul_one]

/-- Second moment `complexGaussianExpect σ (fun n ↦ Complex.normSq n) = σ ^ 2` for `σ : ℝ`. -/
theorem complexGaussianExpect_normSq (σ : ℝ) :
    complexGaussianExpect σ (fun n : ℂ ↦ Complex.normSq n) = σ ^ 2 := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · have hv : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hfun : (fun n : ℂ ↦ Complex.normSq n * complexGaussianPDF (σ ^ 2) n) =
        fun n : ℂ ↦ σ ^ 2 * (complexGaussianPDF (σ ^ 2) n * (Complex.normSq n / σ ^ 2)) :=
      funext fun n ↦ by field_simp [hv.ne']
    rw [complexGaussianExpect_def, hfun, integral_const_mul,
      integral_complexGaussianPDF_mul_normSq_div hv, mul_one]

/-- Nonnegativity of `complexGaussianExpect σ g` for pointwise nonnegative `g`. -/
theorem complexGaussianExpect_nonneg (σ : ℝ) {g : ℂ → ℝ} (hg : ∀ n, 0 ≤ g n) :
    0 ≤ complexGaussianExpect σ g :=
  integral_nonneg fun n ↦ mul_nonneg (hg n) (complexGaussianPDF_nonneg (sq_nonneg σ) n)

/-- Linearity of `complexGaussianExpect σ` under pointwise addition of integrable functions. -/
theorem complexGaussianExpect_add {σ : ℝ} {g₁ g₂ : ℂ → ℝ}
    (hg₁ : Integrable (fun n ↦ g₁ n * complexGaussianPDF (σ ^ 2) n))
    (hg₂ : Integrable (fun n ↦ g₂ n * complexGaussianPDF (σ ^ 2) n)) :
    complexGaussianExpect σ (fun n ↦ g₁ n + g₂ n) =
      complexGaussianExpect σ g₁ + complexGaussianExpect σ g₂ := by
  simp only [complexGaussianExpect_def, add_mul]
  exact integral_add hg₁ hg₂

/-- Scalar homogeneity of `complexGaussianExpect σ`. -/
theorem complexGaussianExpect_const_mul (σ c : ℝ) (g : ℂ → ℝ) :
    complexGaussianExpect σ (fun n ↦ c * g n) = c * complexGaussianExpect σ g := by
  simp only [complexGaussianExpect_def, mul_assoc, integral_const_mul]

/-- Monotonicity of `complexGaussianExpect σ` for integrable functions. -/
theorem complexGaussianExpect_mono {σ : ℝ} {g₁ g₂ : ℂ → ℝ}
    (hg₁ : Integrable (fun n ↦ g₁ n * complexGaussianPDF (σ ^ 2) n))
    (hg₂ : Integrable (fun n ↦ g₂ n * complexGaussianPDF (σ ^ 2) n))
    (hle : ∀ n, g₁ n ≤ g₂ n) :
    complexGaussianExpect σ g₁ ≤ complexGaussianExpect σ g₂ :=
  integral_mono hg₁ hg₂ fun n ↦
    mul_le_mul_of_nonneg_right (hle n) (complexGaussianPDF_nonneg (sq_nonneg σ) n)

/-- Jensen's inequality for `Real.logb 2` under `complexGaussianExpect σ` (`0 < σ`). -/
theorem complexGaussianExpect_logb_le {σ : ℝ} (hσ : 0 < σ) {g : ℂ → ℝ}
    (hg_pos : ∀ n, 0 < g n)
    (hg_int : Integrable (fun n ↦ g n * complexGaussianPDF (σ ^ 2) n))
    (hlog_int : Integrable (fun n ↦ Real.logb 2 (g n) * complexGaussianPDF (σ ^ 2) n)) :
    complexGaussianExpect σ (fun n ↦ Real.logb 2 (g n)) ≤
      Real.logb 2 (complexGaussianExpect σ g) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set m : ℝ := complexGaussianExpect σ g
  have hm_pos : 0 < m := by
    have hpos : ∀ n : ℂ, 0 < g n * complexGaussianPDF (σ ^ 2) n :=
      fun n ↦ mul_pos (hg_pos n) (complexGaussianPDF_pos hv n)
    have hsupp : Function.support (fun n : ℂ ↦ g n * complexGaussianPDF (σ ^ 2) n) = Set.univ := by
      ext n; simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]; exact (hpos n).ne'
    change 0 < ∫ n : ℂ, g n * complexGaussianPDF (σ ^ 2) n
    rw [integral_pos_iff_support_of_nonneg (fun n ↦ (hpos n).le) hg_int, hsupp]; simp
  have hlog_eq : Integrable (fun n : ℂ ↦ Real.log (g n) * complexGaussianPDF (σ ^ 2) n) := by
    refine (hlog_int.const_mul (Real.log 2)).congr (ae_of_all _ fun n ↦ ?_)
    dsimp only; rw [Real.logb]; field_simp [hlog2.ne']
  have hrhs_int : Integrable (fun n : ℂ ↦
      (Real.log m - 1) * complexGaussianPDF (σ ^ 2) n +
        m⁻¹ * (g n * complexGaussianPDF (σ ^ 2) n)) :=
    ((integrable_complexGaussianPDF hv.le).const_mul _).add (hg_int.const_mul _)
  have hmono : ∫ n : ℂ, Real.log (g n) * complexGaussianPDF (σ ^ 2) n ≤
      ∫ n : ℂ, (Real.log m - 1) * complexGaussianPDF (σ ^ 2) n +
        m⁻¹ * (g n * complexGaussianPDF (σ ^ 2) n) := by
    refine integral_mono hlog_eq hrhs_int fun n ↦ ?_
    have hle := Real.log_le_sub_one_of_pos (div_pos (hg_pos n) hm_pos)
    rw [Real.log_div (hg_pos n).ne' hm_pos.ne', div_eq_inv_mul] at hle
    have hp := complexGaussianPDF_nonneg hv.le n
    calc Real.log (g n) * complexGaussianPDF (σ ^ 2) n
        ≤ (Real.log m - 1 + m⁻¹ * g n) * complexGaussianPDF (σ ^ 2) n :=
          mul_le_mul_of_nonneg_right (by linarith) hp
      _ = (Real.log m - 1) * complexGaussianPDF (σ ^ 2) n +
            m⁻¹ * (g n * complexGaussianPDF (σ ^ 2) n) := by ring
  rw [integral_add ((integrable_complexGaussianPDF hv.le).const_mul _) (hg_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_complexGaussianPDF_eq_one hv,
    show ∫ n : ℂ, g n * complexGaussianPDF (σ ^ 2) n = m from rfl,
    mul_one, inv_mul_cancel₀ hm_pos.ne', sub_add_cancel] at hmono
  have hdiv := div_le_div_of_nonneg_right hmono hlog2.le
  rw [← integral_div] at hdiv
  simpa only [complexGaussianExpect_def, Real.logb, div_mul_eq_mul_div] using hdiv

/-- Exact conditional entropy $H(s \mid y)$ (in bits) of a uniform finite constellation `X` with
effective complex channel image `eff : ι → ℂ` over the scalar complex AWGN channel. -/
@[expose] noncomputable def constellationCondEntropy {ι : Type*} (X : Finset ι) (eff : ι → ℂ)
    (σ : ℝ) : ℝ :=
  1 / Real.log 2 + (1 / (X.card : ℝ)) * ∑ m ∈ X,
    complexGaussianExpect σ (fun n ↦
      Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)))

/-- Definitional unfolding of `InformationTheory.constellationCondEntropy`. -/
theorem constellationCondEntropy_def {ι : Type*} (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    constellationCondEntropy X eff σ =
      1 / Real.log 2 + (1 / (X.card : ℝ)) * ∑ m ∈ X,
        complexGaussianExpect σ (fun n ↦
          Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2))) := rfl

/-- Exact mutual information $I(s; y) = \log_2 |X| - H(s \mid y)$ (in bits). -/
@[expose] noncomputable def constellationMutualInfo {ι : Type*} (X : Finset ι) (eff : ι → ℂ)
    (σ : ℝ) : ℝ :=
  Real.logb 2 (X.card : ℝ) - constellationCondEntropy X eff σ

/-- Definitional unfolding of `InformationTheory.constellationMutualInfo`. -/
theorem constellationMutualInfo_def {ι : Type*} (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    constellationMutualInfo X eff σ =
      Real.logb 2 (X.card : ℝ) - constellationCondEntropy X eff σ := rfl

/-- Posterior symbol probability $p(m \mid y)$ of symbol `m` given received scalar `y : ℂ`. -/
@[expose] noncomputable def constellationPosterior {ι : Type*} (X : Finset ι) (eff : ι → ℂ)
    (σ : ℝ) (m : ι) (y : ℂ) : ℝ :=
  Real.exp (-Complex.normSq (y - eff m) / σ ^ 2) /
    ∑ l ∈ X, Real.exp (-Complex.normSq (y - eff l) / σ ^ 2)

/-- Definitional unfolding of `InformationTheory.constellationPosterior`. -/
theorem constellationPosterior_def {ι : Type*} (X : Finset ι) (eff : ι → ℂ) (σ : ℝ)
    (m : ι) (y : ℂ) :
    constellationPosterior X eff σ m y =
      Real.exp (-Complex.normSq (y - eff m) / σ ^ 2) /
        ∑ l ∈ X, Real.exp (-Complex.normSq (y - eff l) / σ ^ 2) := rfl

private lemma integrable_logb_sum_exp_mul_complexGaussianPDF {ι : Type*} {X : Finset ι}
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) {m : ι} (hm : m ∈ X) :
    Integrable (fun n : ℂ ↦
      Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)) *
        complexGaussianPDF (σ ^ 2) n) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let S : ℂ → ℝ := fun n ↦ ∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)
  have hS_pos : ∀ n, 0 < S n := fun n ↦ Finset.sum_pos (fun l _ ↦ Real.exp_pos _) ⟨m, hm⟩
  have hS_cont : Continuous S := continuous_finsetSum _ fun l _ ↦ Real.continuous_exp.comp
    ((Complex.continuous_normSq.comp (continuous_const.add continuous_id)).neg.div_const _)
  have hae : AEStronglyMeasurable
      (fun n : ℂ ↦ Real.logb 2 (S n) * complexGaussianPDF (σ ^ 2) n) volume := by
    have hlog_cont : Continuous (fun n ↦ Real.logb 2 (S n)) := by
      simp only [Real.logb]; exact (hS_cont.log fun n ↦ (hS_pos n).ne').div_const _
    exact (hlog_cont.mul (continuous_complexGaussianPDF (σ ^ 2))).aestronglyMeasurable
  have hcard_pos : (1 : ℝ) ≤ X.card := by exact_mod_cast Finset.card_pos.mpr ⟨m, hm⟩
  have hdom : Integrable (fun n : ℂ ↦
      (Real.log 2)⁻¹ * (Real.log (X.card : ℝ) * complexGaussianPDF (σ ^ 2) n +
        complexGaussianPDF (σ ^ 2) n * (Complex.normSq n / σ ^ 2))) :=
    (((integrable_complexGaussianPDF hv.le).const_mul _).add
      (integrable_complexGaussianPDF_mul_normSq_div hv)).const_mul _
  refine hdom.mono' hae (ae_of_all _ fun n ↦ ?_)
  have h_upper : Real.log (S n) ≤ Real.log (X.card : ℝ) := by
    refine Real.log_le_log (hS_pos n) ?_
    have hle : ∀ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2) ≤ (1 : ℝ) :=
      fun l _ ↦ Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Complex.normSq_nonneg _)) hv.le)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum hle
  have h_lower : -(Complex.normSq n / σ ^ 2) ≤ Real.log (S n) := by
    have hterm : Real.exp (-(Complex.normSq n / σ ^ 2)) ≤ S n := by
      have h1 := Finset.single_le_sum (s := X)
        (fun l _ ↦ (Real.exp_pos (-Complex.normSq (eff m - eff l + n) / σ ^ 2)).le) hm
      rwa [sub_self, zero_add, neg_div] at h1
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hterm
  have habs : |Real.log (S n)| ≤ Real.log (X.card : ℝ) + Complex.normSq n / σ ^ 2 := by
    rw [abs_le]
    have hlog_nn : 0 ≤ Real.log (X.card : ℝ) := Real.log_nonneg hcard_pos
    have hns_nn : 0 ≤ Complex.normSq n / σ ^ 2 := div_nonneg (Complex.normSq_nonneg n) hv.le
    exact ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (complexGaussianPDF_nonneg hv.le n), Real.logb,
    abs_div, abs_of_pos hlog2]
  have hgp : 0 ≤ complexGaussianPDF (σ ^ 2) n := complexGaussianPDF_nonneg hv.le n
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right habs hlog2.le) hgp).trans_eq
    (by ring)

private lemma constellationCondEntropy_subtype {ι : Type*} (X : Finset ι) (eff : ι → ℂ)
    (σ : ℝ) :
    constellationCondEntropy X eff σ =
      constellationCondEntropy (Finset.univ : Finset ↥X) (fun m : ↥X ↦ eff m.val) σ := by
  simp only [constellationCondEntropy_def, Finset.card_univ, Fintype.card_coe]
  congr 2
  refine (Finset.sum_coe_sort X fun m ↦ complexGaussianExpect σ fun n ↦
    Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2))).symm.trans ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1; ext n; congr 1
  exact (Finset.sum_coe_sort X
    (fun l ↦ Real.exp (-Complex.normSq (eff m.val - eff l + n) / σ ^ 2))).symm

private lemma constellationMutualInfo_subtype {ι : Type*} (X : Finset ι) (eff : ι → ℂ)
    (σ : ℝ) :
    constellationMutualInfo X eff σ =
      constellationMutualInfo (Finset.univ : Finset ↥X) (fun m : ↥X ↦ eff m.val) σ := by
  rw [constellationMutualInfo_def, constellationMutualInfo_def, constellationCondEntropy_subtype,
    Finset.card_univ, Fintype.card_coe]

/-- **Exact bridge to `constellationAWGNMutualInfoBits`**: on `Finset.univ` over a nonempty
finite type `ι`, `constellationMutualInfo Finset.univ eff σ` equals
`constellationAWGNMutualInfoBits eff (σ ^ 2)⁻¹` for `0 < σ`. -/
theorem constellationMutualInfo_eq_constellationAWGNMutualInfoBits {ι : Type*} [Fintype ι]
    [Nonempty ι] (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationMutualInfo Finset.univ eff σ = constellationAWGNMutualInfoBits eff (σ ^ 2)⁻¹ := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hγ : 0 < (σ ^ 2)⁻¹ := inv_pos.mpr hv
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have heach : ∀ m : ι,
      complexGaussianExpect σ (fun n ↦
        Real.logb 2 (∑ l : ι, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2))) =
        -1 / Real.log 2 + (Real.log 2)⁻¹ * ∫ n : ℂ, Real.log (∑ l : ι,
          Real.exp (-(σ ^ 2)⁻¹ * (Complex.normSq (eff m - eff l + n) - Complex.normSq n)))
          ∂complexGaussian1D 0 (σ ^ 2) := fun m ↦ by
    have hfactor : ∀ n : ℂ,
        Real.logb 2 (∑ l : ι, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)) *
          complexGaussianPDF (σ ^ 2) n =
          (-(Real.log 2)⁻¹) * (complexGaussianPDF (σ ^ 2) n * (Complex.normSq n / σ ^ 2)) +
            (Real.log 2)⁻¹ * (complexAWGNKernelDensity (σ ^ 2) (n - 0) •
              Real.log (∑ l : ι, Real.exp (-(σ ^ 2)⁻¹ *
                (Complex.normSq (eff m - eff l + n) - Complex.normSq n)))) := fun n ↦ by
      set S : ℝ := ∑ l : ι,
        Real.exp (-(σ ^ 2)⁻¹ * (Complex.normSq (eff m - eff l + n) - Complex.normSq n))
      have hS_pos : 0 < S := Finset.sum_pos (fun l _ ↦ Real.exp_pos _) Finset.univ_nonempty
      have hsum_eq : ∑ l : ι, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2) =
          Real.exp (-Complex.normSq n / σ ^ 2) * S := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Real.exp_add]
        refine congrArg Real.exp (mul_right_cancel₀ hv.ne' ?_)
        field_simp [hv.ne']; ring
      have hker_eq : complexAWGNKernelDensity (σ ^ 2) (n - 0) = complexGaussianPDF (σ ^ 2) n := by
        rw [sub_zero, complexAWGNKernelDensity_apply, complexGaussianPDF_def, neg_div]
      rw [hsum_eq, Real.logb, Real.log_mul (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp,
        hker_eq, smul_eq_mul]; ring
    have hint1 : Integrable (fun n : ℂ ↦
        (-(Real.log 2)⁻¹) * (complexGaussianPDF (σ ^ 2) n * (Complex.normSq n / σ ^ 2))) :=
      (integrable_complexGaussianPDF_mul_normSq_div hv).const_mul _
    have hint2 : Integrable (fun n : ℂ ↦
        (Real.log 2)⁻¹ * (complexAWGNKernelDensity (σ ^ 2) (n - 0) •
          Real.log (∑ l : ι,
            Real.exp (-(σ ^ 2)⁻¹ * (Complex.normSq (eff m - eff l + n) - Complex.normSq n))))) :=
      ((integrable_complexGaussian1D_iff 0 hv _).mp
        (by simpa only [inv_inv] using integrable_log_ratioSum eff hγ m)).const_mul _
    rw [complexGaussianExpect_def]
    simp_rw [hfactor]
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      integral_complexGaussianPDF_mul_normSq_div hv, integral_complexGaussian1D 0 hv]
    ring
  rw [constellationMutualInfo_def, constellationCondEntropy_def,
    constellationAWGNMutualInfoBits_apply, constellationAWGNMutualInfoNat_of_pos eff hγ,
    Finset.card_univ, inv_inv]
  simp_rw [heach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc,
    show (1 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) = 1 by field_simp [hcard_pos.ne'],
    one_mul, Real.logb, ← Finset.mul_sum]
  field_simp [hcard_pos.ne', hlog2.ne']; ring

/-- Differential-entropy identity for `constellationCondEntropy` on `Finset.univ`:
`H(s | y) = log_2 |ι| - (h_2(p_{σ^2}) - log_2(π e σ^2))`. -/
theorem constellationCondEntropy_eq_diffEntropy {ι : Type*} [Fintype ι] [Nonempty ι]
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationCondEntropy Finset.univ eff σ =
      Real.logb 2 (Fintype.card ι) -
        (-(∫ z : ℂ, constellationMixtureDensity eff (σ ^ 2) z *
            Real.logb 2 (constellationMixtureDensity eff (σ ^ 2) z)) -
          Real.logb 2 (Real.pi * Real.exp 1 * σ ^ 2)) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hγ : 0 < (σ ^ 2)⁻¹ := inv_pos.mpr hv
  have hmi := constellationMutualInfo_eq_constellationAWGNMutualInfoBits eff hσ
  rw [constellationMutualInfo_def, Finset.card_univ, constellationAWGNMutualInfoBits_apply,
    constellationAWGNMutualInfoNat_eq_entropy eff hγ, inv_inv] at hmi
  have hint_eq :
      (∫ z : ℂ, constellationMixtureDensity eff (σ ^ 2) z *
          Real.log (constellationMixtureDensity eff (σ ^ 2) z)) / Real.log 2 =
        ∫ z : ℂ, constellationMixtureDensity eff (σ ^ 2) z *
          Real.logb 2 (constellationMixtureDensity eff (σ ^ 2) z) := by
    rw [← integral_div]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [Real.logb]
    ring
  have hnoise_eq : (1 + Real.log (Real.pi * σ ^ 2)) / Real.log 2 =
      Real.logb 2 (Real.pi * Real.exp 1 * σ ^ 2) := by
    rw [Real.logb, show Real.pi * Real.exp 1 * σ ^ 2 = (Real.pi * σ ^ 2) * Real.exp 1 by ring,
      Real.log_mul (mul_pos Real.pi_pos hv).ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  set A : ℝ := ∫ z : ℂ, constellationMixtureDensity eff (σ ^ 2) z *
    Real.log (constellationMixtureDensity eff (σ ^ 2) z)
  set B : ℝ := 1 + Real.log (Real.pi * σ ^ 2)
  have hsub : constellationCondEntropy Finset.univ eff σ =
      Real.logb 2 (Fintype.card ι) - (-A / Real.log 2 - B / Real.log 2) := by
    have hsplit : ((-A - B) / Real.log 2) = -A / Real.log 2 - B / Real.log 2 := by ring
    linarith [hmi, hsplit]
  have hnegA : -A / Real.log 2 = -(A / Real.log 2) := by ring
  rw [hsub, hnegA, hint_eq, hnoise_eq]

/-- **Posterior conditional entropy identity**: for any nonempty finite constellation `X` and
`0 < σ`, `constellationCondEntropy X eff σ` equals the average expected binary cross-entropy
of the Bayes posterior `constellationPosterior X eff σ m (eff m + n)`. -/
theorem constellationCondEntropy_eq_posterior {ι : Type*} {X : Finset ι} (hX : X.Nonempty)
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationCondEntropy X eff σ =
      -(1 / (X.card : ℝ)) * ∑ m ∈ X,
        complexGaussianExpect σ (fun n ↦
          Real.logb 2 (constellationPosterior X eff σ m (eff m + n))) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hcard_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have heach : ∀ m ∈ X,
      complexGaussianExpect σ (fun n ↦
        Real.logb 2 (constellationPosterior X eff σ m (eff m + n))) =
        -(1 / Real.log 2) - complexGaussianExpect σ (fun n ↦
          Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2))) := by
    intro m hm
    have hpt : ∀ n : ℂ,
        Real.logb 2 (constellationPosterior X eff σ m (eff m + n)) * complexGaussianPDF (σ ^ 2) n =
          (-(Real.log 2)⁻¹) * (complexGaussianPDF (σ ^ 2) n * (Complex.normSq n / σ ^ 2)) -
            Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)) *
              complexGaussianPDF (σ ^ 2) n := fun n ↦ by
      have hS_pos : 0 < ∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2) :=
        Finset.sum_pos (fun l _ ↦ Real.exp_pos _) ⟨m, hm⟩
      rw [constellationPosterior_def]
      have harg : ∀ l : ι, eff m + n - eff l = eff m - eff l + n := fun l ↦ by ring
      simp_rw [harg, sub_self, zero_add]
      rw [Real.logb_div (Real.exp_pos _).ne' hS_pos.ne', Real.logb, Real.log_exp]; ring
    rw [complexGaussianExpect_def]
    simp_rw [hpt]
    rw [integral_sub ((integrable_complexGaussianPDF_mul_normSq_div hv).const_mul _)
        (integrable_logb_sum_exp_mul_complexGaussianPDF eff hσ hm),
      integral_const_mul, integral_complexGaussianPDF_mul_normSq_div hv,
        ← complexGaussianExpect_def]
    ring
  rw [constellationCondEntropy_def, Finset.sum_congr rfl heach, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_pos.ne']; ring

/-- Nonnegativity of `constellationMutualInfo X eff σ` for nonempty `X` and `0 < σ`. -/
theorem constellationMutualInfo_nonneg {ι : Type*} {X : Finset ι} (hX : X.Nonempty)
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ constellationMutualInfo X eff σ := by
  let : Nonempty ↥X := hX.to_subtype
  rw [constellationMutualInfo_subtype,
    constellationMutualInfo_eq_constellationAWGNMutualInfoBits _ hσ]
  exact constellationAWGNMutualInfoBits_nonneg _ _

/-- Upper bound `constellationMutualInfo X eff σ ≤ Real.logb 2 (X.card : ℝ)`. -/
theorem constellationMutualInfo_le_logb_card {ι : Type*} {X : Finset ι} (hX : X.Nonempty)
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationMutualInfo X eff σ ≤ Real.logb 2 (X.card : ℝ) := by
  let : Nonempty ↥X := hX.to_subtype
  rw [constellationMutualInfo_subtype,
    constellationMutualInfo_eq_constellationAWGNMutualInfoBits _ hσ]
  have hle := constellationAWGNMutualInfoBits_le_logb_card (fun m : ↥X ↦ eff m.val) (σ ^ 2)⁻¹
  rwa [Fintype.card_coe] at hle

/-- Strict alphabet bound `constellationMutualInfo X eff σ < Real.logb 2 (X.card : ℝ)` when
`1 < X.card` and `0 < σ`. -/
theorem constellationMutualInfo_lt_logb_card {ι : Type*} {X : Finset ι} (hcard : 1 < X.card)
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationMutualInfo X eff σ < Real.logb 2 (X.card : ℝ) := by
  have hX : X.Nonempty := Finset.card_pos.mp (zero_lt_one.trans hcard)
  let : Nonempty ↥X := hX.to_subtype
  have hcard' : 1 < Fintype.card ↥X := by simpa only [Fintype.card_coe] using hcard
  rw [constellationMutualInfo_subtype,
    constellationMutualInfo_eq_constellationAWGNMutualInfoBits _ hσ]
  have hlt := constellationAWGNMutualInfoBits_lt_logb_card hcard' (fun m : ↥X ↦ eff m.val)
    (inv_pos.mpr (sq_pos_of_pos hσ))
  rwa [Fintype.card_coe] at hlt

/-- Nonnegativity of `constellationCondEntropy X eff σ` for nonempty `X` and `0 < σ`. -/
theorem constellationCondEntropy_nonneg {ι : Type*} {X : Finset ι} (hX : X.Nonempty)
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) : 0 ≤ constellationCondEntropy X eff σ := by
  have h := constellationMutualInfo_le_logb_card hX eff hσ
  rw [constellationMutualInfo_def] at h; linarith

/-- Upper bound `constellationCondEntropy X eff σ ≤ Real.logb 2 (X.card : ℝ)`. -/
theorem constellationCondEntropy_le_logb_card {ι : Type*} {X : Finset ι} (hX : X.Nonempty)
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationCondEntropy X eff σ ≤ Real.logb 2 (X.card : ℝ) := by
  have h := constellationMutualInfo_nonneg hX eff hσ
  rw [constellationMutualInfo_def] at h; linarith

/-- Strict positivity `0 < constellationCondEntropy X eff σ` when `1 < X.card` and `0 < σ`. -/
theorem constellationCondEntropy_pos {ι : Type*} {X : Finset ι} (hcard : 1 < X.card)
    (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) : 0 < constellationCondEntropy X eff σ := by
  have h := constellationMutualInfo_lt_logb_card hcard eff hσ
  rw [constellationMutualInfo_def] at h; linarith

/-- If `eff` is constant on `X` (`∀ m ∈ X, eff m = c`), then `constellationCondEntropy X eff σ`
equals `Real.logb 2 (X.card : ℝ)` for nonempty `X` and `0 < σ`. -/
theorem constellationCondEntropy_const_on {ι : Type*} {X : Finset ι} (hX : X.Nonempty)
    {eff : ι → ℂ} {c : ℂ} (hc : ∀ m ∈ X, eff m = c) {σ : ℝ} (hσ : 0 < σ) :
    constellationCondEntropy X eff σ = Real.logb 2 (X.card : ℝ) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hcard_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have heach : ∀ m ∈ X,
      complexGaussianExpect σ (fun n ↦
        Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2))) =
        Real.logb 2 (X.card : ℝ) - 1 / Real.log 2 := fun m hm ↦ by
    have hfun : (fun n : ℂ ↦
        Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)) *
          complexGaussianPDF (σ ^ 2) n) =
        fun n : ℂ ↦ Real.logb 2 (X.card : ℝ) * complexGaussianPDF (σ ^ 2) n -
          (Real.log 2)⁻¹ * (complexGaussianPDF (σ ^ 2) n * (Complex.normSq n / σ ^ 2)) := by
      ext n
      have hsum : ∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2) =
          (X.card : ℝ) * Real.exp (-Complex.normSq n / σ ^ 2) := by
        have hterm : ∀ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2) =
            Real.exp (-Complex.normSq n / σ ^ 2) :=
          fun l hl ↦ by rw [hc m hm, hc l hl, sub_self, zero_add]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, Real.logb_mul hcard_pos.ne' (Real.exp_pos _).ne',
        show Real.logb 2 (Real.exp (-Complex.normSq n / σ ^ 2)) =
          (-Complex.normSq n / σ ^ 2) / Real.log 2 by rw [Real.logb, Real.log_exp]]
      ring
    rw [complexGaussianExpect_def, hfun,
      integral_sub ((integrable_complexGaussianPDF hv.le).const_mul _)
        ((integrable_complexGaussianPDF_mul_normSq_div hv).const_mul _),
      integral_const_mul, integral_const_mul, integral_complexGaussianPDF_eq_one hv,
      integral_complexGaussianPDF_mul_normSq_div hv]
    ring
  rw [constellationCondEntropy_def, Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_pos.ne', hlog2.ne']; ring

/-- For a constant effective map `fun _ ↦ c`, `constellationCondEntropy X (fun _ ↦ c) σ` equals
`Real.logb 2 (X.card : ℝ)` for nonempty `X` and `0 < σ`. -/
theorem constellationCondEntropy_const {ι : Type*} {X : Finset ι} (hX : X.Nonempty) (c : ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    constellationCondEntropy X (fun _ ↦ c) σ = Real.logb 2 (X.card : ℝ) :=
  constellationCondEntropy_const_on hX (fun _ _ ↦ rfl) hσ

/-- A constant constellation carries zero mutual information (`constellationMutualInfo = 0`). -/
theorem constellationMutualInfo_const {ι : Type*} {X : Finset ι} (hX : X.Nonempty) (c : ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    constellationMutualInfo X (fun _ ↦ c) σ = 0 := by
  rw [constellationMutualInfo_def, constellationCondEntropy_const hX c hσ, sub_self]

/-- **Product-constellation conditional entropy**: when the effective channel map on `X₁ ×ˢ X₂`
depends only on the second coordinate (`p ↦ eff p.2`), the conditional entropy splits as
`log₂ |X₁| + constellationCondEntropy X₂ eff σ`. -/
theorem constellationCondEntropy_prod_snd {ι₁ ι₂ : Type*} {X₁ : Finset ι₁} {X₂ : Finset ι₂}
    (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty) (eff : ι₂ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationCondEntropy (X₁ ×ˢ X₂) (fun p ↦ eff p.2) σ =
      Real.logb 2 (X₁.card : ℝ) + constellationCondEntropy X₂ eff σ := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h1_pos : (0 : ℝ) < X₁.card := Nat.cast_pos.mpr hX₁.card_pos
  have h2_pos : (0 : ℝ) < X₂.card := Nat.cast_pos.mpr hX₂.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have heach : ∀ m₁ ∈ X₁, ∀ m₂ ∈ X₂,
      complexGaussianExpect σ (fun n ↦ Real.logb 2 (∑ q ∈ X₁ ×ˢ X₂,
        Real.exp (-Complex.normSq (eff m₂ - eff q.2 + n) / σ ^ 2))) =
        Real.logb 2 (X₁.card : ℝ) + complexGaussianExpect σ (fun n ↦ Real.logb 2 (∑ l₂ ∈ X₂,
          Real.exp (-Complex.normSq (eff m₂ - eff l₂ + n) / σ ^ 2))) := fun m₁ hm₁ m₂ hm₂ ↦ by
    have hpt : ∀ n : ℂ,
        Real.logb 2 (∑ q ∈ X₁ ×ˢ X₂,
            Real.exp (-Complex.normSq (eff m₂ - eff q.2 + n) / σ ^ 2)) *
          complexGaussianPDF (σ ^ 2) n =
          Real.logb 2 (X₁.card : ℝ) * complexGaussianPDF (σ ^ 2) n +
            Real.logb 2 (∑ l₂ ∈ X₂,
              Real.exp (-Complex.normSq (eff m₂ - eff l₂ + n) / σ ^ 2)) *
              complexGaussianPDF (σ ^ 2) n := fun n ↦ by
      have hS₂_pos : 0 < ∑ l₂ ∈ X₂, Real.exp (-Complex.normSq (eff m₂ - eff l₂ + n) / σ ^ 2) :=
        Finset.sum_pos (fun l₂ _ ↦ Real.exp_pos _) ⟨m₂, hm₂⟩
      have hprod_sum :
          ∑ q ∈ X₁ ×ˢ X₂, Real.exp (-Complex.normSq (eff m₂ - eff q.2 + n) / σ ^ 2) =
            (X₁.card : ℝ) *
              ∑ l₂ ∈ X₂, Real.exp (-Complex.normSq (eff m₂ - eff l₂ + n) / σ ^ 2) := by
        rw [Finset.sum_product (f := fun q : ι₁ × ι₂ ↦
            Real.exp (-Complex.normSq (eff m₂ - eff q.2 + n) / σ ^ 2))]
        simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hprod_sum, Real.logb_mul h1_pos.ne' hS₂_pos.ne', add_mul]
    rw [complexGaussianExpect_def]
    simp_rw [hpt]
    rw [integral_add ((integrable_complexGaussianPDF hv.le).const_mul _)
        (integrable_logb_sum_exp_mul_complexGaussianPDF eff hσ hm₂),
      integral_const_mul, integral_complexGaussianPDF_eq_one hv, mul_one,
      ← complexGaussianExpect_def]
  rw [constellationCondEntropy_def, constellationCondEntropy_def, Finset.card_product,
    Nat.cast_mul, Finset.sum_product]
  have h1 := Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ heach m₁ hm₁ m₂ hm₂
  have hinner :
      ∑ m₁ ∈ X₁, ∑ m₂ ∈ X₂, complexGaussianExpect σ (fun n ↦ Real.logb 2 (∑ q ∈ X₁ ×ˢ X₂,
        Real.exp (-Complex.normSq (eff (m₁, m₂).2 - eff q.2 + n) / σ ^ 2))) =
        (X₁.card : ℝ) * ((X₂.card : ℝ) * Real.logb 2 (X₁.card : ℝ) +
          ∑ m₂ ∈ X₂, complexGaussianExpect σ (fun n ↦ Real.logb 2 (∑ l₂ ∈ X₂,
            Real.exp (-Complex.normSq (eff m₂ - eff l₂ + n) / σ ^ 2)))) := by
    rw [h1]; simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hinner]; field_simp [h1_pos.ne', h2_pos.ne', hlog2.ne']; ring

/-- Mutual information on `X₁ ×ˢ X₂` is invariant under adding an unobserved factor `X₁`. -/
theorem constellationMutualInfo_prod_snd {ι₁ ι₂ : Type*} {X₁ : Finset ι₁} {X₂ : Finset ι₂}
    (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty) (eff : ι₂ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationMutualInfo (X₁ ×ˢ X₂) (fun p ↦ eff p.2) σ =
      constellationMutualInfo X₂ eff σ := by
  have h1_pos : (0 : ℝ) < X₁.card := Nat.cast_pos.mpr hX₁.card_pos
  have h2_pos : (0 : ℝ) < X₂.card := Nat.cast_pos.mpr hX₂.card_pos
  rw [constellationMutualInfo_def, constellationMutualInfo_def,
    constellationCondEntropy_prod_snd hX₁ hX₂ eff hσ, Finset.card_product, Nat.cast_mul,
    Real.logb_mul h1_pos.ne' h2_pos.ne']
  ring

end ExactConstellationEntropy

/-! ### 2. Jensen approximation for constellation conditional entropy and mutual information -/

section JensenApproximation

/-- Closed-form Jensen approximation to the conditional entropy $H(s \mid y)$ (in bits):
`(1 / |X|) * ∑ m ∈ X, log₂ (∑ l ∈ X, exp (-|eff m - eff l|^2 / (2 * σ^2)))`. -/
@[expose] noncomputable def constellationCondEntropyApprox {ι : Type*} (X : Finset ι)
    (eff : ι → ℂ) (σ : ℝ) : ℝ :=
  (1 / (X.card : ℝ)) * ∑ m ∈ X,
    Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2)))

/-- Definitional unfolding of `InformationTheory.constellationCondEntropyApprox`. -/
theorem constellationCondEntropyApprox_def {ι : Type*} (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    constellationCondEntropyApprox X eff σ =
      (1 / (X.card : ℝ)) * ∑ m ∈ X,
        Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2))) := rfl

/-- Closed-form Jensen approximation to the mutual information
`constellationMutualInfoApprox X eff σ = log₂ |X| - constellationCondEntropyApprox X eff σ`. -/
@[expose] noncomputable def constellationMutualInfoApprox {ι : Type*} (X : Finset ι)
    (eff : ι → ℂ) (σ : ℝ) : ℝ :=
  Real.logb 2 (X.card : ℝ) - constellationCondEntropyApprox X eff σ

/-- Definitional unfolding of `InformationTheory.constellationMutualInfoApprox`. -/
theorem constellationMutualInfoApprox_def {ι : Type*} (X : Finset ι) (eff : ι → ℂ) (σ : ℝ) :
    constellationMutualInfoApprox X eff σ =
      Real.logb 2 (X.card : ℝ) - constellationCondEntropyApprox X eff σ := rfl

/-- Nonnegativity `0 ≤ constellationCondEntropyApprox X eff σ` for all `X`, `eff`, `σ`. -/
theorem constellationCondEntropyApprox_nonneg {ι : Type*} (X : Finset ι) (eff : ι → ℂ)
    (σ : ℝ) : 0 ≤ constellationCondEntropyApprox X eff σ := by
  rw [constellationCondEntropyApprox_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m hm ↦ Real.logb_nonneg one_lt_two ?_)
  have h1 : (1 : ℝ) = Real.exp (-Complex.normSq (eff m - eff m) / (2 * σ ^ 2)) := by simp
  rw [h1]
  exact Finset.single_le_sum (f :=
    fun l ↦ Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2)))
    (fun l _ ↦ (Real.exp_pos _).le) hm

/-- Alphabet-size upper bound `constellationCondEntropyApprox X eff σ ≤ Real.logb 2 X.card`. -/
theorem constellationCondEntropyApprox_le_logb_card {ι : Type*} (X : Finset ι) (eff : ι → ℂ)
    (σ : ℝ) : constellationCondEntropyApprox X eff σ ≤ Real.logb 2 (X.card : ℝ) := by
  by_cases hX : X = ∅
  · subst hX; simp [constellationCondEntropyApprox_def]
  · have hne : X.Nonempty := Finset.ne_empty_iff_nonempty.mp hX
    have hcard_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hne.card_pos
    rw [constellationCondEntropyApprox_def]
    have hsum_le : ∑ m ∈ X, Real.logb 2
        (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2))) ≤
        ∑ _m ∈ X, Real.logb 2 (X.card : ℝ) := by
      refine Finset.sum_le_sum fun m hm ↦ Real.logb_le_logb_of_le one_lt_two
        (Finset.sum_pos (fun l _ ↦ Real.exp_pos _) ⟨m, hm⟩) ?_
      have hterm : ∀ l ∈ X,
          Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2)) ≤ (1 : ℝ) := fun l _ ↦
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Complex.normSq_nonneg _))
            (by positivity))
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    calc 1 / (X.card : ℝ) * ∑ m ∈ X, Real.logb 2
          (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2)))
        ≤ 1 / (X.card : ℝ) * ((X.card : ℝ) * Real.logb 2 (X.card : ℝ)) := by gcongr
      _ = Real.logb 2 (X.card : ℝ) := by field_simp [hcard_pos.ne']

/-- Nonnegativity `0 ≤ constellationMutualInfoApprox X eff σ` for all `X`, `eff`, `σ`. -/
theorem constellationMutualInfoApprox_nonneg {ι : Type*} (X : Finset ι) (eff : ι → ℂ)
    (σ : ℝ) : 0 ≤ constellationMutualInfoApprox X eff σ :=
  sub_nonneg.mpr (constellationCondEntropyApprox_le_logb_card X eff σ)

/-- Alphabet-size upper bound `constellationMutualInfoApprox X eff σ ≤ Real.logb 2 X.card`. -/
theorem constellationMutualInfoApprox_le_logb_card {ι : Type*} (X : Finset ι) (eff : ι → ℂ)
    (σ : ℝ) : constellationMutualInfoApprox X eff σ ≤ Real.logb 2 (X.card : ℝ) :=
  sub_le_self _ (constellationCondEntropyApprox_nonneg X eff σ)

/-- On a constant constellation, `constellationCondEntropyApprox X (fun _ ↦ c) σ = log₂ |X|`. -/
theorem constellationCondEntropyApprox_const {ι : Type*} {X : Finset ι} (hX : X.Nonempty)
    (c : ℂ) (σ : ℝ) :
    constellationCondEntropyApprox X (fun _ ↦ c) σ = Real.logb 2 (X.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  simp only [constellationCondEntropyApprox_def, sub_self, Complex.normSq_zero, neg_zero, zero_div,
    Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  field_simp [hcard_pos.ne']

/-- Product-constellation identity for `constellationCondEntropyApprox` when the channel depends
only on the second coordinate. -/
theorem constellationCondEntropyApprox_prod_snd {ι₁ ι₂ : Type*} {X₁ : Finset ι₁}
    {X₂ : Finset ι₂} (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty) (eff : ι₂ → ℂ) (σ : ℝ) :
    constellationCondEntropyApprox (X₁ ×ˢ X₂) (fun p ↦ eff p.2) σ =
      Real.logb 2 (X₁.card : ℝ) + constellationCondEntropyApprox X₂ eff σ := by
  have h1_pos : (0 : ℝ) < X₁.card := Nat.cast_pos.mpr hX₁.card_pos
  have h2_pos : (0 : ℝ) < X₂.card := Nat.cast_pos.mpr hX₂.card_pos
  rw [constellationCondEntropyApprox_def, constellationCondEntropyApprox_def, Finset.card_product,
    Nat.cast_mul, Finset.sum_product]
  have hstep : ∀ m₁ ∈ X₁, ∀ m₂ ∈ X₂,
      Real.logb 2 (∑ q ∈ X₁ ×ˢ X₂,
        Real.exp (-Complex.normSq (eff m₂ - eff q.2) / (2 * σ ^ 2))) =
        Real.logb 2 (X₁.card : ℝ) + Real.logb 2 (∑ l₂ ∈ X₂,
          Real.exp (-Complex.normSq (eff m₂ - eff l₂) / (2 * σ ^ 2))) := fun _ _ m₂ hm₂ ↦ by
    have hS₂_pos : 0 < ∑ l₂ ∈ X₂, Real.exp (-Complex.normSq (eff m₂ - eff l₂) / (2 * σ ^ 2)) :=
      Finset.sum_pos (fun l₂ _ ↦ Real.exp_pos _) ⟨m₂, hm₂⟩
    rw [Finset.sum_product (f := fun q : ι₁ × ι₂ ↦
      Real.exp (-Complex.normSq (eff m₂ - eff q.2) / (2 * σ ^ 2)))]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [Real.logb_mul h1_pos.ne' hS₂_pos.ne']
  have h1 := Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ hstep m₁ hm₁ m₂ hm₂
  have hinner :
      ∑ m₁ ∈ X₁, ∑ m₂ ∈ X₂, Real.logb 2 (∑ q ∈ X₁ ×ˢ X₂,
        Real.exp (-Complex.normSq (eff (m₁, m₂).2 - eff q.2) / (2 * σ ^ 2))) =
        (X₁.card : ℝ) * ((X₂.card : ℝ) * Real.logb 2 (X₁.card : ℝ) +
          ∑ m₂ ∈ X₂, Real.logb 2 (∑ l₂ ∈ X₂,
            Real.exp (-Complex.normSq (eff m₂ - eff l₂) / (2 * σ ^ 2)))) := by
    rw [h1]; simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hinner]; field_simp [h1_pos.ne', h2_pos.ne']

private lemma normSq_add_add_normSq (d n : ℂ) :
    Complex.normSq (d + n) + Complex.normSq n =
      2 * Complex.normSq (n + d / 2) + Complex.normSq d / 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im]; ring

private lemma exp_neg_normSq_add_mul_complexGaussianPDF (d : ℂ) {σ : ℝ} (hσ : 0 < σ) (n : ℂ) :
    Real.exp (-Complex.normSq (d + n) / σ ^ 2) * complexGaussianPDF (σ ^ 2) n =
      ((2 : ℝ)⁻¹ * Real.exp (-Complex.normSq d / (2 * σ ^ 2))) *
        complexGaussianPDF (σ ^ 2 / 2) (n + d / 2) := by
  have hv : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [complexGaussianPDF_def, complexGaussianPDF_def]
  have hexp : -Complex.normSq (d + n) / σ ^ 2 + -(Complex.normSq n / σ ^ 2) =
      -Complex.normSq d / (2 * σ ^ 2) + -(Complex.normSq (n + d / 2) / (σ ^ 2 / 2)) := by
    have hsq := normSq_add_add_normSq d n
    have h1 : Complex.normSq (n + d / 2) =
        (Complex.normSq (d + n) + Complex.normSq n - Complex.normSq d / 2) / 2 := by linarith
    rw [h1]; field_simp [hv.ne']; ring
  calc Real.exp (-Complex.normSq (d + n) / σ ^ 2) *
        ((Real.pi * σ ^ 2)⁻¹ * Real.exp (-(Complex.normSq n / σ ^ 2)))
      = (Real.pi * σ ^ 2)⁻¹ * (Real.exp (-Complex.normSq (d + n) / σ ^ 2) *
          Real.exp (-(Complex.normSq n / σ ^ 2))) := by ring
    _ = (Real.pi * σ ^ 2)⁻¹ * Real.exp (-Complex.normSq (d + n) / σ ^ 2 +
          -(Complex.normSq n / σ ^ 2)) := by rw [← Real.exp_add]
    _ = (Real.pi * σ ^ 2)⁻¹ * (Real.exp (-Complex.normSq d / (2 * σ ^ 2)) *
          Real.exp (-(Complex.normSq (n + d / 2) / (σ ^ 2 / 2)))) := by rw [hexp, Real.exp_add]
    _ = ((2 : ℝ)⁻¹ * Real.exp (-Complex.normSq d / (2 * σ ^ 2))) *
          ((Real.pi * (σ ^ 2 / 2))⁻¹ * Real.exp (-(Complex.normSq (n + d / 2) / (σ ^ 2 / 2)))) := by
        field_simp [Real.pi_pos.ne', hv.ne']

private lemma integrable_exp_neg_normSq_add_mul_complexGaussianPDF (d : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun n : ℂ ↦
      Real.exp (-Complex.normSq (d + n) / σ ^ 2) * complexGaussianPDF (σ ^ 2) n) := by
  simp_rw [exp_neg_normSq_add_mul_complexGaussianPDF d hσ]
  exact ((integrable_complexGaussianPDF (by positivity : 0 ≤ σ ^ 2 / 2)).comp_add_right
    (d / 2)).const_mul _

/-- **Exact complex Gaussian overlap expectation**: for any `d : ℂ` and `0 < σ`,
`complexGaussianExpect σ (fun n ↦ Real.exp (-Complex.normSq (d + n) / σ ^ 2)) =
  2⁻¹ * Real.exp (-Complex.normSq d / (2 * σ ^ 2))`. -/
theorem complexGaussianExpect_exp_neg_normSq_add (d : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    complexGaussianExpect σ (fun n : ℂ ↦ Real.exp (-Complex.normSq (d + n) / σ ^ 2)) =
      (2 : ℝ)⁻¹ * Real.exp (-Complex.normSq d / (2 * σ ^ 2)) := by
  rw [complexGaussianExpect_def]
  simp_rw [exp_neg_normSq_add_mul_complexGaussianPDF d hσ]
  rw [integral_const_mul, integral_add_right_eq_self (complexGaussianPDF (σ ^ 2 / 2)) (d / 2),
    integral_complexGaussianPDF_eq_one (by positivity : 0 < σ ^ 2 / 2), mul_one]

/-- **Per-symbol Jensen inequality**: for `m ∈ X` and `0 < σ`,
`complexGaussianExpect σ (fun n ↦ log₂ (∑ l ∈ X, exp (-|eff m - eff l + n|^2 / σ^2))) ≤
  -1 + log₂ (∑ l ∈ X, exp (-|eff m - eff l|^2 / (2 * σ^2)))`. -/
theorem jensen_constellationCondEntropy_aux {ι : Type*} {X : Finset ι} (eff : ι → ℂ)
    {σ : ℝ} (hσ : 0 < σ) {m : ι} (hm : m ∈ X) :
    complexGaussianExpect σ (fun n : ℂ ↦
        Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2))) ≤
      -1 + Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2))) := by
  let g : ℂ → ℝ := fun n ↦ ∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2)
  have hg_pos : ∀ n, 0 < g n := fun n ↦ Finset.sum_pos (fun l _ ↦ Real.exp_pos _) ⟨m, hm⟩
  have hsum_fn : (fun n : ℂ ↦ g n * complexGaussianPDF (σ ^ 2) n) = fun n : ℂ ↦
      ∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2) *
        complexGaussianPDF (σ ^ 2) n := funext fun n ↦ by simp only [g, Finset.sum_mul]
  have hg_int : Integrable (fun n ↦ g n * complexGaussianPDF (σ ^ 2) n) :=
    hsum_fn ▸ integrable_finsetSum X fun l _ ↦
      integrable_exp_neg_normSq_add_mul_complexGaussianPDF (eff m - eff l) hσ
  have hjensen := complexGaussianExpect_logb_le hσ hg_pos hg_int
    (integrable_logb_sum_exp_mul_complexGaussianPDF eff hσ hm)
  have hexpect : complexGaussianExpect σ g =
      (2 : ℝ)⁻¹ * ∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2)) := by
    rw [complexGaussianExpect_def, hsum_fn, integral_finsetSum X fun l _ ↦
      integrable_exp_neg_normSq_add_mul_complexGaussianPDF (eff m - eff l) hσ]
    simp_rw [← complexGaussianExpect_def, complexGaussianExpect_exp_neg_normSq_add _ hσ,
      ← Finset.mul_sum]
  have hS_pos : 0 < ∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2)) :=
    Finset.sum_pos (fun l _ ↦ Real.exp_pos _) ⟨m, hm⟩
  rw [hexpect, Real.logb_mul (by norm_num) hS_pos.ne', Real.logb_inv,
    Real.logb_self_eq_one one_lt_two] at hjensen
  exact hjensen

/-- **Jensen upper bound for constellation conditional entropy**: for nonempty `X` and `0 < σ`,
`constellationCondEntropy X eff σ ≤ (1 / Real.log 2 - 1) + constellationCondEntropyApprox X eff σ`.
-/
theorem constellationCondEntropy_le_constellationCondEntropyApprox_add {ι : Type*}
    {X : Finset ι} (hX : X.Nonempty) (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationCondEntropy X eff σ ≤
      (1 / Real.log 2 - 1) + constellationCondEntropyApprox X eff σ := by
  have hcard_pos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  have hsum :
      ∑ m ∈ X, complexGaussianExpect σ (fun n : ℂ ↦
        Real.logb 2 (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l + n) / σ ^ 2))) ≤
        ∑ m ∈ X, (-1 + Real.logb 2
          (∑ l ∈ X, Real.exp (-Complex.normSq (eff m - eff l) / (2 * σ ^ 2)))) :=
    Finset.sum_le_sum fun m hm ↦ jensen_constellationCondEntropy_aux eff hσ hm
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_neg_one] at hsum
  have hscaled := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (X.card : ℝ))
  rw [mul_add, ← constellationCondEntropyApprox_def] at hscaled
  have h1 : 1 / (X.card : ℝ) * -(X.card : ℝ) = -1 := by field_simp [hcard_pos.ne']
  rw [constellationCondEntropy_def]; linarith

/-- **Jensen lower bound for constellation mutual information**: for nonempty `X` and `0 < σ`,
`constellationMutualInfoApprox X eff σ - (1 / Real.log 2 - 1) ≤ constellationMutualInfo X eff σ`.
-/
theorem constellationMutualInfoApprox_sub_le_constellationMutualInfo {ι : Type*}
    {X : Finset ι} (hX : X.Nonempty) (eff : ι → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    constellationMutualInfoApprox X eff σ - (1 / Real.log 2 - 1) ≤
      constellationMutualInfo X eff σ := by
  have h := constellationCondEntropy_le_constellationCondEntropyApprox_add hX eff hσ
  rw [constellationMutualInfoApprox_def, constellationMutualInfo_def]; linarith

end JensenApproximation

/-! ### 3. Exact Fréchet gradient of `constellationCondEntropyApprox` w.r.t. matrix `P` -/

section MatrixGradient

section
open scoped Matrix.Norms.Frobenius

/-- Pairwise exponential distance weight `u_{m,l}(P) = exp(-|hᴴ P d_{m,l}|^2 / (2 * σSq))`. -/
@[expose] noncomputable def pairwiseExpWeight {M nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m l : M) : ℝ :=
  Real.exp (-Complex.normSq (star h ⬝ᵥ P *ᵥ d m l) / (2 * σSq))

/-- Definitional unfolding of `InformationTheory.pairwiseExpWeight`. -/
theorem pairwiseExpWeight_def {M nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m l : M) :
    pairwiseExpWeight h P d σSq m l =
      Real.exp (-Complex.normSq (star h ⬝ᵥ P *ᵥ d m l) / (2 * σSq)) := rfl

/-- Strict positivity `0 < pairwiseExpWeight h P d σSq m l`. -/
theorem pairwiseExpWeight_pos {M nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m l : M) :
    0 < pairwiseExpWeight h P d σSq m l := Real.exp_pos _

/-- Upper bound `pairwiseExpWeight h P d σSq m l ≤ 1` for `0 ≤ σSq`. -/
theorem pairwiseExpWeight_le_one {M nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) {σSq : ℝ} (hσSq : 0 ≤ σSq) (m l : M) :
    pairwiseExpWeight h P d σSq m l ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Complex.normSq_nonneg _)) (by positivity))

/-- Row-wise partition sum `∑ l : M, pairwiseExpWeight h P d σSq m l`. -/
@[expose] noncomputable def pairwiseExpWeightSum {M nT S : Type*} [Fintype M] [Fintype nT]
    [Fintype S] (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m : M) : ℝ :=
  ∑ l : M, pairwiseExpWeight h P d σSq m l

/-- Definitional unfolding of `InformationTheory.pairwiseExpWeightSum`. -/
theorem pairwiseExpWeightSum_def {M nT S : Type*} [Fintype M] [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m : M) :
    pairwiseExpWeightSum h P d σSq m = ∑ l : M, pairwiseExpWeight h P d σSq m l := rfl

/-- Strict positivity `0 < pairwiseExpWeightSum h P d σSq m`. -/
theorem pairwiseExpWeightSum_pos {M nT S : Type*} [Fintype M] [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m : M) :
    0 < pairwiseExpWeightSum h P d σSq m :=
  Finset.sum_pos (fun l _ ↦ pairwiseExpWeight_pos h P d σSq m l) ⟨m, Finset.mem_univ m⟩

/-- Normalized softmax weight `pairwiseExpWeight / pairwiseExpWeightSum`. -/
@[expose] noncomputable def pairwiseSoftmaxWeight {M nT S : Type*} [Fintype M] [Fintype nT]
    [Fintype S] (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m l : M) :
    ℝ :=
  pairwiseExpWeight h P d σSq m l / pairwiseExpWeightSum h P d σSq m

/-- Definitional unfolding of `InformationTheory.pairwiseSoftmaxWeight`. -/
theorem pairwiseSoftmaxWeight_def {M nT S : Type*} [Fintype M] [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m l : M) :
    pairwiseSoftmaxWeight h P d σSq m l =
      pairwiseExpWeight h P d σSq m l / pairwiseExpWeightSum h P d σSq m := rfl

/-- Strict positivity `0 < pairwiseSoftmaxWeight h P d σSq m l`. -/
theorem pairwiseSoftmaxWeight_pos {M nT S : Type*} [Fintype M] [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m l : M) :
    0 < pairwiseSoftmaxWeight h P d σSq m l :=
  div_pos (pairwiseExpWeight_pos h P d σSq m l) (pairwiseExpWeightSum_pos h P d σSq m)

/-- Nonnegativity `0 ≤ pairwiseSoftmaxWeight h P d σSq m l`. -/
theorem pairwiseSoftmaxWeight_nonneg {M nT S : Type*} [Fintype M] [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m l : M) :
    0 ≤ pairwiseSoftmaxWeight h P d σSq m l :=
  (pairwiseSoftmaxWeight_pos h P d σSq m l).le

/-- Row-wise normalization `∑ l : M, pairwiseSoftmaxWeight h P d σSq m l = 1`. -/
theorem sum_pairwiseSoftmaxWeight_eq_one {M nT S : Type*} [Fintype M] [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (m : M) :
    ∑ l : M, pairwiseSoftmaxWeight h P d σSq m l = 1 := by
  simp only [pairwiseSoftmaxWeight_def, ← Finset.sum_div, pairwiseExpWeightSum_def]
  exact div_self (pairwiseExpWeightSum_pos h P d σSq m).ne'

/-- Rank-one matrix term $\mathbf{h}\mathbf{h}^H \mathbf{P}\mathbf{d}_{m,l}\mathbf{d}_{m,l}^H$. -/
@[expose] noncomputable def pairwiseRankOneTerm {M nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (m l : M) : Matrix nT S ℂ :=
  (star h ⬝ᵥ P *ᵥ d m l) • Matrix.vecMulVec h (star (d m l))

/-- Definitional unfolding of `InformationTheory.pairwiseRankOneTerm`. -/
theorem pairwiseRankOneTerm_def {M nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (m l : M) :
    pairwiseRankOneTerm h P d m l =
      (star h ⬝ᵥ P *ᵥ d m l) • Matrix.vecMulVec h (star (d m l)) := rfl

/-- Entrywise evaluation of `InformationTheory.pairwiseRankOneTerm`. -/
@[simp, grind =]
theorem pairwiseRankOneTerm_apply {M nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (m l : M) (a : nT) (b : S) :
    pairwiseRankOneTerm h P d m l a b = h a * (star h ⬝ᵥ P *ᵥ d m l) * star (d m l b) := by
  rw [pairwiseRankOneTerm_def, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul]
  ring

/-- Conjugate Wirtinger matrix gradient $\nabla_{\mathbf{P}^*} H^{\mathrm{approx}}(\mathbf{P})$. -/
@[expose] noncomputable def approxCondEntropyGrad {M nT S : Type*} [Fintype M] [Fintype nT]
    [Fintype S] (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) :
    Matrix nT S ℂ :=
  -((Fintype.card M : ℝ) * Real.log 2 * (2 * σSq))⁻¹ •
    ∑ m : M, ∑ l : M,
      pairwiseSoftmaxWeight h P d σSq m l • pairwiseRankOneTerm h P d m l

/-- Definitional unfolding of `InformationTheory.approxCondEntropyGrad`. -/
theorem approxCondEntropyGrad_def {M nT S : Type*} [Fintype M] [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) :
    approxCondEntropyGrad h P d σSq =
      -((Fintype.card M : ℝ) * Real.log 2 * (2 * σSq))⁻¹ •
        ∑ m : M, ∑ l : M,
          pairwiseSoftmaxWeight h P d σSq m l • pairwiseRankOneTerm h P d m l := rfl

/-- Each column `b : S` of `approxCondEntropyGrad h P d σSq` is a scalar multiple of `h`. -/
theorem approxCondEntropyGrad_col_eq_smul {M nT S : Type*} [Fintype M] [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (b : S) :
    ∃ c : ℂ, (fun a : nT ↦ approxCondEntropyGrad h P d σSq a b) = c • h := by
  let c : ℂ := (-((Fintype.card M : ℝ) * Real.log 2 * (2 * σSq))⁻¹ : ℂ) *
    ∑ m : M, ∑ l : M, (pairwiseSoftmaxWeight h P d σSq m l : ℂ) *
      (star h ⬝ᵥ P *ᵥ d m l) * star (d m l b)
  refine ⟨c, funext fun a ↦ ?_⟩
  simp only [approxCondEntropyGrad_def, Matrix.smul_apply, Matrix.sum_apply,
    pairwiseRankOneTerm_apply, Complex.real_smul, Pi.smul_apply, smul_eq_mul, c]
  have h1 : ∀ x : M,
      ∑ l : M, (pairwiseSoftmaxWeight h P d σSq x l : ℂ) *
          (h a * (star h ⬝ᵥ P *ᵥ d x l) * star (d x l b)) =
        h a * ∑ l : M, (pairwiseSoftmaxWeight h P d σSq x l : ℂ) *
          (star h ⬝ᵥ P *ᵥ d x l) * star (d x l b) := fun x ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [h1, ← Finset.mul_sum]; push_cast; ring

/-- Every column of `approxCondEntropyGrad h P d σSq` lies in `Submodule.span ℂ {h}`. -/
theorem approxCondEntropyGrad_col_mem_span_channel {M nT S : Type*} [Fintype M] [Fintype nT]
    [Fintype S] (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) (b : S) :
    (fun a : nT ↦ approxCondEntropyGrad h P d σSq a b) ∈ Submodule.span ℂ ({h} : Set (nT → ℂ)) := by
  obtain ⟨c, hc⟩ := approxCondEntropyGrad_col_eq_smul h P d σSq b
  rw [hc]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton h))

/-- Bridge identifying `constellationCondEntropyApprox` for a linear precoded channel
`eff m = star h ⬝ᵥ P *ᵥ s m` with the `pairwiseExpWeight` sum-of-logs objective. -/
theorem constellationCondEntropyApprox_precoded_eq {M nT S : Type*} [Fintype M] [Fintype nT]
    [Fintype S] (h : nT → ℂ) (P : Matrix nT S ℂ) (s : M → S → ℂ) (σ : ℝ) :
    constellationCondEntropyApprox Finset.univ (fun m : M ↦ star h ⬝ᵥ P *ᵥ s m) σ =
      (1 / (Fintype.card M : ℝ)) *
        ∑ m : M, Real.logb 2 (∑ l : M, pairwiseExpWeight h P (fun m l ↦ s m -
          s l) (σ ^ 2) m l) := by
  rw [constellationCondEntropyApprox_def, Finset.card_univ]
  refine congrArg ((1 / (Fintype.card M : ℝ)) * ·) (Finset.sum_congr rfl fun m _ ↦
    congrArg (Real.logb 2) (Finset.sum_congr rfl fun l _ ↦ ?_))
  rw [pairwiseExpWeight_def, Matrix.mulVec_sub, dotProduct_sub]

/-- Continuous `ℝ`-linear Frobenius inner product functional
`ΔP ↦ ∑ a, ∑ b, (star (G a b) * ΔP a b).re` on `Matrix nT S ℂ` under `Matrix.Norms.Frobenius`. -/
@[expose] noncomputable def frobInnerCLM {nT S : Type*} [Fintype nT] [Fintype S]
    (G : Matrix nT S ℂ) : Matrix nT S ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun ΔP ↦ ∑ a : nT, ∑ b : S, (star (G a b) * ΔP a b).re
       map_add' := fun x y ↦ by
         simp only [Matrix.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
       map_smul' := fun (c : ℝ) ΔP ↦ by
         simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, RingHom.id_apply,
           Finset.mul_sum]
         refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
         rw [← mul_assoc, mul_comm (star (G a b)) (c : ℂ), mul_assoc, Complex.re_ofReal_mul] } :
      Matrix nT S ℂ →ₗ[ℝ] ℝ)
    (∑ a : nT, ∑ b : S, ‖G a b‖)
    (fun ΔP ↦ by
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun b _ ↦ (Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_frobenius_norm ΔP a b) (norm_nonneg _))

/-- Definitional unfolding of `InformationTheory.frobInnerCLM`. -/
theorem frobInnerCLM_def {nT S : Type*} [Fintype nT] [Fintype S] (G : Matrix nT S ℂ) :
    ⇑(frobInnerCLM G) = fun ΔP : Matrix nT S ℂ ↦ ∑ a : nT, ∑ b : S, (star (G a b) * ΔP a b).re :=
  rfl

/-- Pointwise entrywise evaluation of `InformationTheory.frobInnerCLM`. -/
@[simp, grind =]
theorem frobInnerCLM_apply {nT S : Type*} [Fintype nT] [Fintype S] (G ΔP : Matrix nT S ℂ) :
    frobInnerCLM G ΔP = ∑ a : nT, ∑ b : S, (star (G a b) * ΔP a b).re := rfl

/-- Identification of `frobInnerCLM G ΔP` with `(⟪G, ΔP⟫_ℂ).re` under `Matrix.Norms.Frobenius`. -/
theorem frobInnerCLM_eq_re_inner {nT S : Type*} [Fintype nT] [Fintype S]
    (G ΔP : Matrix nT S ℂ) :
    frobInnerCLM G ΔP = (⟪G, ΔP⟫_ℂ).re := by
  rw [frobInnerCLM_apply, Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Complex.re_sum]; rfl

private lemma dotProduct_mulVec_eq_sum {nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (v : S → ℂ) (Q : Matrix nT S ℂ) :
    star h ⬝ᵥ Q *ᵥ v = ∑ a : nT, ∑ b : S, star (h a * star (v b)) * Q a b := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_mul', star_star]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma frobInnerCLM_pairwiseRankOneTerm_eq {M nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P ΔP : Matrix nT S ℂ) (d : M → M → S → ℂ) (m l : M) :
    frobInnerCLM (pairwiseRankOneTerm h P d m l) ΔP =
      ⟪star h ⬝ᵥ P *ᵥ d m l, star h ⬝ᵥ ΔP *ᵥ d m l⟫_ℝ := by
  rw [frobInnerCLM_apply]
  have hterm : ∀ a : nT, ∑ b : S, (star (pairwiseRankOneTerm h P d m l a b) * ΔP a b).re =
      (star (star h ⬝ᵥ P *ᵥ d m l) *
        ∑ b : S, star (h a * star (d m l b)) * ΔP a b).re := fun a ↦ by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pairwiseRankOneTerm_apply]
    have hmul : star (h a * (star h ⬝ᵥ P *ᵥ d m l) * star (d m l b)) * ΔP a b =
        star (star h ⬝ᵥ P *ᵥ d m l) * (star (h a * star (d m l b)) * ΔP a b) := by
      simp only [star_mul']; ring
    rw [hmul]
  simp_rw [hterm, ← Complex.re_sum, ← Finset.mul_sum, ← dotProduct_mulVec_eq_sum]
  rw [Complex.inner, mul_comm]; rfl

private lemma hasFDerivAt_pairwiseExpWeight {M nT S : Type*} [Fintype nT] [Fintype S]
    (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) {σSq : ℝ} (hσSq : 0 < σSq) (m l : M) :
    HasFDerivAt (fun Q : Matrix nT S ℂ ↦ pairwiseExpWeight h Q d σSq m l)
      ((-(pairwiseExpWeight h P d σSq m l / σSq)) •
        frobInnerCLM (pairwiseRankOneTerm h P d m l)) P := by
  let L : Matrix nT S ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      ({ toFun := fun Q : Matrix nT S ℂ ↦ star h ⬝ᵥ Q *ᵥ d m l
         map_add' := fun Q₁ Q₂ ↦ by simp only [Matrix.add_mulVec, dotProduct_add]
         map_smul' := fun (c : ℝ) Q ↦ by
           simp only [Complex.real_smul, RingHom.id_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
             Matrix.smul_apply, Finset.mul_sum]
           exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring } :
        Matrix nT S ℂ →ₗ[ℝ] ℂ)
      (∑ a : nT, ∑ b : S, ‖h a‖ * ‖d m l b‖)
      (fun Q ↦ by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine (norm_sum_le _ _).trans ?_
        simp_rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [norm_mul, norm_star]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [norm_mul]
        exact (by ring : ‖h a‖ * (‖Q a b‖ * ‖d m l b‖) = ‖h a‖ * ‖d m l b‖ * ‖Q a b‖).le.trans
          (mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_frobenius_norm Q a b) (by positivity)))
  have hnormSq : HasFDerivAt (fun Q : Matrix nT S ℂ ↦ Complex.normSq (star h ⬝ᵥ Q *ᵥ d m l))
      ((2 : ℝ) • ((innerSL ℝ (L P)).comp L)) P := by
    have h1 : HasFDerivAt (fun x : ℂ ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ (L P)) (L P) :=
      (hasStrictFDerivAt_norm_sq (L P)).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ by
          simp only [smul_apply, nsmul_eq_mul, smul_eq_mul]; norm_cast)
    have h2 : HasFDerivAt (fun Q : Matrix nT S ℂ ↦ ‖L Q‖ ^ 2)
        (((2 : ℝ) • innerSL ℝ (L P)).comp L) P := h1.comp P L.hasFDerivAt
    have h3 : HasFDerivAt (fun Q : Matrix nT S ℂ ↦ ‖L Q‖ ^ 2)
        ((2 : ℝ) • ((innerSL ℝ (L P)).comp L)) P :=
      h2.congr_fderiv (ContinuousLinearMap.ext fun ΔP ↦ by
        simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul])
    have hfn : (fun Q : Matrix nT S ℂ ↦ ‖L Q‖ ^ 2) =
        fun Q : Matrix nT S ℂ ↦ Complex.normSq (star h ⬝ᵥ Q *ᵥ d m l) :=
      funext fun Q ↦ by rw [Complex.normSq_eq_norm_sq]; rfl
    exact hfn ▸ h3
  have harg : HasFDerivAt
      (fun Q : Matrix nT S ℂ ↦ -Complex.normSq (star h ⬝ᵥ Q *ᵥ d m l) / (2 * σSq))
      ((-(2 * σSq)⁻¹) • ((2 : ℝ) • ((innerSL ℝ (L P)).comp L))) P := by
    have h1 := hnormSq.const_smul (-(2 * σSq)⁻¹)
    have hfn : (fun Q : Matrix nT S ℂ ↦
          (-(2 * σSq)⁻¹) • Complex.normSq (star h ⬝ᵥ Q *ᵥ d m l)) =
        fun Q : Matrix nT S ℂ ↦ -Complex.normSq (star h ⬝ᵥ Q *ᵥ d m l) / (2 * σSq) :=
      funext fun Q ↦ by simp only [smul_eq_mul]; ring
    exact hfn ▸ h1
  have hexp : HasFDerivAt (fun Q : Matrix nT S ℂ ↦ pairwiseExpWeight h Q d σSq m l)
      (pairwiseExpWeight h P d σSq m l •
        ((-(2 * σSq)⁻¹) • ((2 : ℝ) • ((innerSL ℝ (L P)).comp L)))) P := harg.exp
  refine hexp.congr_fderiv ?_
  ext ΔP
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  change pairwiseExpWeight h P d σSq m l * (-(2 * σSq)⁻¹ * (2 * ⟪L P, L ΔP⟫_ℝ)) =
    -(pairwiseExpWeight h P d σSq m l / σSq) * frobInnerCLM (pairwiseRankOneTerm h P d m l) ΔP
  rw [frobInnerCLM_pairwiseRankOneTerm_eq]
  change pairwiseExpWeight h P d σSq m l * (-(2 * σSq)⁻¹ * (2 * ⟪L P, L ΔP⟫_ℝ)) =
    -(pairwiseExpWeight h P d σSq m l / σSq) * ⟪L P, L ΔP⟫_ℝ
  field_simp [hσSq.ne']

private lemma frobInnerCLM_real_smul {nT S : Type*} [Fintype nT] [Fintype S]
    (c : ℝ) (G ΔP : Matrix nT S ℂ) :
    frobInnerCLM ((c : ℂ) • G) ΔP = c * frobInnerCLM G ΔP := by
  simp only [frobInnerCLM_apply, Matrix.smul_apply, smul_eq_mul]
  have hre : ∀ a : nT, ∑ b : S, (star ((c : ℂ) * G a b) * ΔP a b).re =
      c * ∑ b : S, (star (G a b) * ΔP a b).re := fun a ↦ by
    have hb : ∀ b : S, (star ((c : ℂ) * G a b) * ΔP a b).re =
        c * (star (G a b) * ΔP a b).re := fun b ↦ by
      rw [star_mul', show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c, mul_assoc,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [hb, ← Finset.mul_sum]
  simp_rw [hre, ← Finset.mul_sum]

private lemma frobInnerCLM_add {nT S : Type*} [Fintype nT] [Fintype S]
    (G₁ G₂ ΔP : Matrix nT S ℂ) :
    frobInnerCLM (G₁ + G₂) ΔP = frobInnerCLM G₁ ΔP + frobInnerCLM G₂ ΔP := by
  simp only [frobInnerCLM_apply, Matrix.add_apply, star_add, add_mul, Complex.add_re,
    Finset.sum_add_distrib]

private lemma frobInnerCLM_sum {α nT S : Type*} [Fintype nT] [Fintype S]
    (s : Finset α) (G : α → Matrix nT S ℂ) (ΔP : Matrix nT S ℂ) :
    frobInnerCLM (∑ i ∈ s, G i) ΔP = ∑ i ∈ s, frobInnerCLM (G i) ΔP := by
  classical
  induction s using Finset.induction with
  | empty => simp [frobInnerCLM_apply]
  | @insert i s hi ih => rw [Finset.sum_insert hi, frobInnerCLM_add, ih, Finset.sum_insert hi]

/-- **Exact real Fréchet derivative of the Jensen conditional entropy approximation** with respect
to the complex precoding matrix `P : Matrix nT S ℂ` under `Matrix.Norms.Frobenius`. -/
theorem hasFDerivAt_constellationCondEntropyApprox {M nT S : Type*} [Fintype M] [Nonempty M]
    [Fintype nT] [Fintype S] (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ)
    {σSq : ℝ} (hσSq : 0 < σSq) :
    HasFDerivAt
      (fun Q : Matrix nT S ℂ ↦
        (1 / (Fintype.card M : ℝ)) *
          ∑ m : M, Real.logb 2 (∑ l : M, pairwiseExpWeight h Q d σSq m l))
      ((2 : ℝ) • frobInnerCLM (approxCondEntropyGrad h P d σSq)) P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcard_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_l : ∀ m : M,
      HasFDerivAt (fun Q : Matrix nT S ℂ ↦ ∑ l : M, pairwiseExpWeight h Q d σSq m l)
        (∑ l : M, (-(pairwiseExpWeight h P d σSq m l / σSq)) •
          frobInnerCLM (pairwiseRankOneTerm h P d m l)) P :=
    fun m ↦ HasFDerivAt.fun_sum (u := Finset.univ) fun l _ ↦
      hasFDerivAt_pairwiseExpWeight h P d hσSq m l
  have hlog_m : ∀ m : M,
      HasFDerivAt (fun Q : Matrix nT S ℂ ↦ Real.logb 2 (∑ l : M, pairwiseExpWeight h Q d σSq m l))
        ((Real.log 2)⁻¹ • ((pairwiseExpWeightSum h P d σSq m)⁻¹ •
          ∑ l : M, (-(pairwiseExpWeight h P d σSq m l / σSq)) •
            frobInnerCLM (pairwiseRankOneTerm h P d m l))) P := fun m ↦ by
    have hpos : (∑ l : M, pairwiseExpWeight h P d σSq m l) ≠ 0 :=
      (pairwiseExpWeightSum_pos h P d σSq m).ne'
    have h1 := ((hsum_l m).log hpos).const_smul (Real.log 2)⁻¹
    have hfn :
        ((Real.log 2)⁻¹ • fun Q : Matrix nT S ℂ ↦
          Real.log (∑ l : M, pairwiseExpWeight h Q d σSq m l)) =
        fun Q : Matrix nT S ℂ ↦ Real.logb 2 (∑ l : M, pairwiseExpWeight h Q d σSq m l) :=
      funext fun Q ↦ by simp only [Pi.smul_apply, Real.logb, div_eq_inv_mul, smul_eq_mul]
    exact hfn ▸ h1
  have hsum_m :
      HasFDerivAt
        (fun Q : Matrix nT S ℂ ↦
          ∑ m : M, Real.logb 2 (∑ l : M, pairwiseExpWeight h Q d σSq m l))
        (∑ m : M, (Real.log 2)⁻¹ • ((pairwiseExpWeightSum h P d σSq m)⁻¹ •
          ∑ l : M, (-(pairwiseExpWeight h P d σSq m l / σSq)) •
            frobInnerCLM (pairwiseRankOneTerm h P d m l))) P :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hlog_m m
  have havg := hsum_m.const_smul (1 / (Fintype.card M : ℝ))
  have havg_fn :
      ((1 / (Fintype.card M : ℝ)) • fun Q : Matrix nT S ℂ ↦
        ∑ m : M, Real.logb 2 (∑ l : M, pairwiseExpWeight h Q d σSq m l)) =
      fun Q : Matrix nT S ℂ ↦
        (1 / (Fintype.card M : ℝ)) *
          ∑ m : M, Real.logb 2 (∑ l : M, pairwiseExpWeight h Q d σSq m l) := rfl
  refine (havg_fn ▸ havg).congr_fderiv ?_
  ext ΔP
  have hneg_smul :
      approxCondEntropyGrad h P d σSq =
        ((-((Fintype.card M : ℝ) * Real.log 2 * (2 * σSq))⁻¹ : ℝ) : ℂ) •
          ∑ m : M, ∑ l : M,
            (pairwiseSoftmaxWeight h P d σSq m l : ℂ) • pairwiseRankOneTerm h P d m l := rfl
  have hright :
      ((2 : ℝ) • frobInnerCLM (approxCondEntropyGrad h P d σSq)) ΔP =
        2 * (-((Fintype.card M : ℝ) * Real.log 2 * (2 * σSq))⁻¹ *
          ∑ m : M, ∑ l : M, pairwiseSoftmaxWeight h P d σSq m l *
            frobInnerCLM (pairwiseRankOneTerm h P d m l) ΔP) := by
    rw [smul_apply, smul_eq_mul, hneg_smul, frobInnerCLM_real_smul, frobInnerCLM_sum]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [frobInnerCLM_sum]
    exact Finset.sum_congr rfl fun l _ ↦ frobInnerCLM_real_smul _ _ _
  have hleft :
      ((1 / (Fintype.card M : ℝ)) •
        ∑ m : M, (Real.log 2)⁻¹ • ((pairwiseExpWeightSum h P d σSq m)⁻¹ •
          ∑ l : M, (-(pairwiseExpWeight h P d σSq m l / σSq)) •
            frobInnerCLM (pairwiseRankOneTerm h P d m l))) ΔP =
        (1 / (Fintype.card M : ℝ)) * ∑ m : M, (Real.log 2)⁻¹ *
          ((pairwiseExpWeightSum h P d σSq m)⁻¹ * ∑ l : M,
            -(pairwiseExpWeight h P d σSq m l / σSq) *
              frobInnerCLM (pairwiseRankOneTerm h P d m l) ΔP) := by
    simp only [smul_apply, sum_apply, smul_eq_mul]
  calc ((1 / (Fintype.card M : ℝ)) •
        ∑ m : M, (Real.log 2)⁻¹ • ((pairwiseExpWeightSum h P d σSq m)⁻¹ •
          ∑ l : M, (-(pairwiseExpWeight h P d σSq m l / σSq)) •
            frobInnerCLM (pairwiseRankOneTerm h P d m l))) ΔP
      = (1 / (Fintype.card M : ℝ)) * ∑ m : M, (Real.log 2)⁻¹ *
          ((pairwiseExpWeightSum h P d σSq m)⁻¹ * ∑ l : M,
            -(pairwiseExpWeight h P d σSq m l / σSq) *
              frobInnerCLM (pairwiseRankOneTerm h P d m l) ΔP) := hleft
    _ = 2 * (-((Fintype.card M : ℝ) * Real.log 2 * (2 * σSq))⁻¹ *
          ∑ m : M, ∑ l : M, pairwiseSoftmaxWeight h P d σSq m l *
            frobInnerCLM (pairwiseRankOneTerm h P d m l) ΔP) := by
        simp_rw [pairwiseSoftmaxWeight_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have hS : pairwiseExpWeightSum h P d σSq m ≠ 0 := (pairwiseExpWeightSum_pos h P d σSq m).ne'
        field_simp [hcard_pos.ne', hlog2.ne', hσSq.ne', hS]
    _ = ((2 : ℝ) • frobInnerCLM (approxCondEntropyGrad h P d σSq)) ΔP := hright.symm

/-- Exact real Fréchet derivative of `constellationCondEntropyApprox` evaluated along the linear
precoded map `eff m = star h ⬝ᵥ Q *ᵥ s m` at `Q = P`. -/
theorem hasFDerivAt_constellationCondEntropyApprox_precoded {M nT S : Type*} [Fintype M]
    [Nonempty M] [Fintype nT] [Fintype S] (h : nT → ℂ) (P : Matrix nT S ℂ) (s : M → S → ℂ)
    {σ : ℝ} (hσ : 0 < σ) :
    HasFDerivAt
      (fun Q : Matrix nT S ℂ ↦
        constellationCondEntropyApprox Finset.univ (fun m : M ↦ star h ⬝ᵥ Q *ᵥ s m) σ)
      ((2 : ℝ) • frobInnerCLM (approxCondEntropyGrad h P (fun m l ↦ s m - s l) (σ ^ 2))) P := by
  have hfun :
      (fun Q : Matrix nT S ℂ ↦
        constellationCondEntropyApprox Finset.univ (fun m : M ↦ star h ⬝ᵥ Q *ᵥ s m) σ) =
      fun Q : Matrix nT S ℂ ↦
        (1 / (Fintype.card M : ℝ)) *
          ∑ m : M, Real.logb 2
            (∑ l : M, pairwiseExpWeight h Q (fun m l ↦ s m - s l) (σ ^ 2) m l) :=
    funext fun Q ↦ constellationCondEntropyApprox_precoded_eq h Q s σ
  rw [hfun]
  exact hasFDerivAt_constellationCondEntropyApprox h P (fun m l ↦ s m - s l) (sq_pos_of_pos hσ)

/-- Directional `HasDerivAt` along any real affine perturbation `t ↦ P + t • ΔP` at `t = 0`. -/
theorem hasDerivAt_constellationCondEntropyApprox_line {M nT S : Type*} [Fintype M] [Nonempty M]
    [Fintype nT] [Fintype S] (h : nT → ℂ) (P ΔP : Matrix nT S ℂ) (d : M → M → S → ℂ)
    {σSq : ℝ} (hσSq : 0 < σSq) :
    HasDerivAt
      (fun t : ℝ ↦
        (1 / (Fintype.card M : ℝ)) *
          ∑ m : M, Real.logb 2 (∑ l : M, pairwiseExpWeight h (P + t • ΔP) d σSq m l))
      (2 * ∑ a : nT, ∑ b : S, (star (approxCondEntropyGrad h P d σSq a b) * ΔP a b).re) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ P + t • ΔP) ΔP 0 := by
    have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const ΔP).const_add P
    change HasDerivAt (fun x : ℝ ↦ P + id x • ΔP) (1 • ΔP) 0 at h0
    rwa [one_smul] at h0
  have hf : HasFDerivAt
      (fun Q : Matrix nT S ℂ ↦
        (1 / (Fintype.card M : ℝ)) *
          ∑ m : M, Real.logb 2 (∑ l : M, pairwiseExpWeight h Q d σSq m l))
      ((2 : ℝ) • frobInnerCLM (approxCondEntropyGrad h P d σSq)) (P + (0 : ℝ) • ΔP) := by
    simp only [zero_smul, add_zero]
    exact hasFDerivAt_constellationCondEntropyApprox h P d hσSq
  have hcomp := hf.comp_hasDerivAt 0 hline
  have hderiv_eq :
      ((2 : ℝ) • frobInnerCLM (approxCondEntropyGrad h P d σSq)) ΔP =
        2 * ∑ a : nT, ∑ b : S, (star (approxCondEntropyGrad h P d σSq a b) * ΔP a b).re := by
    rw [smul_apply, smul_eq_mul, frobInnerCLM_apply]
  exact hcomp.congr_deriv hderiv_eq

private lemma approxCondEntropyGrad_frobInner_self_eq {M nT S : Type*} [Fintype M] [Fintype nT]
    [Fintype S] (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ) (σSq : ℝ) :
    frobInnerCLM (approxCondEntropyGrad h P d σSq) P =
      -((Fintype.card M : ℝ) * Real.log 2 * (2 * σSq))⁻¹ *
        ∑ m : M, ∑ l : M,
          pairwiseSoftmaxWeight h P d σSq m l * Complex.normSq (star h ⬝ᵥ P *ᵥ d m l) := by
  have hcast :
      approxCondEntropyGrad h P d σSq =
        ((-((Fintype.card M : ℝ) * Real.log 2 * (2 * σSq))⁻¹ : ℝ) : ℂ) •
          ∑ m : M, ∑ l : M,
            (pairwiseSoftmaxWeight h P d σSq m l : ℂ) • pairwiseRankOneTerm h P d m l := rfl
  rw [hcast, frobInnerCLM_real_smul, frobInnerCLM_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [frobInnerCLM_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [frobInnerCLM_real_smul, frobInnerCLM_pairwiseRankOneTerm_eq, Complex.normSq_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- Scaling up the precoding matrix (`ΔP = P`) is a descent direction for the approximate
conditional entropy: `frobInnerCLM (approxCondEntropyGrad h P d σSq) P ≤ 0` for `0 < σSq`. -/
theorem approxCondEntropyGrad_frobInner_self_nonpos {M nT S : Type*} [Fintype M] [Nonempty M]
    [Fintype nT] [Fintype S] (h : nT → ℂ) (P : Matrix nT S ℂ) (d : M → M → S → ℂ)
    {σSq : ℝ} (hσSq : 0 < σSq) :
    frobInnerCLM (approxCondEntropyGrad h P d σSq) P ≤ 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [approxCondEntropyGrad_frobInner_self_eq]
  have hsum_nn : 0 ≤ ∑ m : M, ∑ l : M,
      pairwiseSoftmaxWeight h P d σSq m l * Complex.normSq (star h ⬝ᵥ P *ᵥ d m l) :=
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (pairwiseSoftmaxWeight_nonneg h P d σSq m l) (Complex.normSq_nonneg _)
  have hc_nn : 0 ≤ ((Fintype.card M : ℝ) * Real.log 2 * (2 * σSq))⁻¹ := by positivity
  nlinarith

end

end MatrixGradient

/-! ### 4. Concrete binary phase-shift keying (`Fin 2`) witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

/-- Concrete BPSK (`Fin 2`, `eff = ![1, -1]`, `σ = 1`) non-vacuity witness for
`constellationCondEntropyApprox` and the Jensen inequality bound. -/
theorem bpsk_condEntropyApprox_witness :
    let eff : Fin 2 → ℂ := ![1, -1]
    0 < constellationCondEntropyApprox Finset.univ eff 1 ∧
      constellationCondEntropyApprox Finset.univ eff 1 < 1 ∧
      constellationCondEntropy Finset.univ eff 1 ≤
        (1 / Real.log 2 - 1) + constellationCondEntropyApprox Finset.univ eff 1 := by
  intro eff
  have hsum_eval : ∀ m : Fin 2,
      ∑ l : Fin 2, Real.exp (-Complex.normSq (eff m - eff l) / (2 * (1 : ℝ) ^ 2)) =
        1 + Real.exp (-2) := fun m ↦ by
    fin_cases m
    · simp only [Fin.sum_univ_two, eff, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num [Complex.normSq_ofReal]
    · simp only [Fin.sum_univ_two, eff, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num [Complex.normSq_ofReal]; rw [add_comm]
  have hval : constellationCondEntropyApprox Finset.univ eff 1 =
      Real.logb 2 (1 + Real.exp (-2)) := by
    rw [constellationCondEntropyApprox_def]; simp_rw [hsum_eval]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos : 0 < constellationCondEntropyApprox Finset.univ eff 1 := by
    rw [hval]; exact Real.logb_pos one_lt_two (by linarith)
  have hlt : constellationCondEntropyApprox Finset.univ eff 1 < 1 := by
    rw [hval]
    calc Real.logb 2 (1 + Real.exp (-2)) < Real.logb 2 2 :=
        (Real.logb_lt_logb_iff one_lt_two (by linarith) two_pos).mpr (by linarith)
      _ = 1 := Real.logb_self_eq_one one_lt_two
  exact ⟨hpos, hlt,
    constellationCondEntropy_le_constellationCondEntropyApprox_add Finset.univ_nonempty eff
      zero_lt_one⟩

/-- Concrete BPSK precoder gradient witness on `1 × 1` matrices (`nT = Unit`, `S = Unit`,
`M = Fin 2`): `frobInnerCLM (approxCondEntropyGrad h 1 d 1) 1 < 0` with exact Fréchet deriv. -/
theorem bpsk_precoder_grad_witness :
    let h : Unit → ℂ := fun _ ↦ 1
    let d : Fin 2 → Fin 2 → Unit → ℂ := fun m l _ ↦ ![1, -1] m - ![1, -1] l
    HasFDerivAt
      (fun Q : Matrix Unit Unit ℂ ↦
        (1 / (Fintype.card (Fin 2) : ℝ)) *
          ∑ m : Fin 2, Real.logb 2 (∑ l : Fin 2, pairwiseExpWeight h Q d 1 m l))
      ((2 : ℝ) • frobInnerCLM (approxCondEntropyGrad h 1 d 1)) (1 : Matrix Unit Unit ℂ) ∧
      frobInnerCLM (approxCondEntropyGrad h 1 d 1) (1 : Matrix Unit Unit ℂ) < 0 := by
  intro h d
  refine ⟨hasFDerivAt_constellationCondEntropyApprox h (1 : Matrix Unit Unit ℂ) d zero_lt_one, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [approxCondEntropyGrad_frobInner_self_eq]
  have h01 : Complex.normSq (star h ⬝ᵥ (1 : Matrix Unit Unit ℂ) *ᵥ d 0 1) = 4 := by
    simp only [h, d, dotProduct, Matrix.mulVec, Fintype.sum_unique, Matrix.one_apply_eq,
      one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num [Complex.normSq_ofReal]
  have hterm_nn : ∀ m l : Fin 2,
      0 ≤ pairwiseSoftmaxWeight h (1 : Matrix Unit Unit ℂ) d 1 m l *
        Complex.normSq (star h ⬝ᵥ (1 : Matrix Unit Unit ℂ) *ᵥ d m l) :=
    fun m l ↦ mul_nonneg (pairwiseSoftmaxWeight_nonneg h 1 d 1 m l) (Complex.normSq_nonneg _)
  have h01_pos : 0 < pairwiseSoftmaxWeight h (1 : Matrix Unit Unit ℂ) d 1 0 1 *
      Complex.normSq (star h ⬝ᵥ (1 : Matrix Unit Unit ℂ) *ᵥ d 0 1) :=
    h01 ▸ mul_pos (pairwiseSoftmaxWeight_pos h 1 d 1 0 1) (by norm_num)
  have hsum_pos : 0 < ∑ m : Fin 2, ∑ l : Fin 2,
      pairwiseSoftmaxWeight h (1 : Matrix Unit Unit ℂ) d 1 m l *
        Complex.normSq (star h ⬝ᵥ (1 : Matrix Unit Unit ℂ) *ᵥ d m l) :=
    lt_of_lt_of_le h01_pos
      ((Finset.single_le_sum (fun l _ ↦ hterm_nn 0 l) (Finset.mem_univ 1)).trans
        (Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun l _ ↦ hterm_nn m l)
          (Finset.mem_univ 0)))
  have hc_pos : 0 < ((Fintype.card (Fin 2) : ℝ) * Real.log 2 * (2 * 1))⁻¹ := by positivity
  nlinarith

end Witnesses

end InformationTheory
