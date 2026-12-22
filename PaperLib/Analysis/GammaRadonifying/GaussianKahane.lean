/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GammaRadonifying.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Circular Complex Gaussians and Gaussian Kahane–Khintchine Equivalence

This module defines standard circular complex Gaussian coordinate variables
`γ_i(g) = (g_{(i,0)} + i g_{(i,1)}) / √2` on `EuclideanSpace ℝ (ι × Fin 2)` under `stdGaussian`,
proves their `L^2` orthonormality and circular Wick fourth-moment formula, and establishes the
universal even-moment Gaussian Kahane–Khintchine comparison inequality via Lipschitz Gaussian
concentration.

## Main declarations

* `TauCeti.circGauss`, `TauCeti.circGauss_def`, `TauCeti.memLp_circGauss`: standard circular
  complex Gaussian coordinates and their `L^r` integrability.
* `TauCeti.integral_conj_circGauss_mul`: `𝔼[conj(γ_j) * γ_k] = δ_{jk}`.
* `TauCeti.integral_circGauss_wick_four`:
  `𝔼[conj(γ_j) * γ_k * conj(γ_l) * γ_m] = δ_{jk} δ_{lm} + δ_{jm} δ_{kl}`.
* `TauCeti.gaussian_kahane_even_le`, `TauCeti.gaussianKahaneConst`,
  `TauCeti.gaussianKahaneConst_pos`, `TauCeti.complexGaussian_kahane_even`: universal even-moment
  Gaussian Kahane–Khintchine moment comparison for Banach-valued Gaussian sums.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace TauCeti

/-! ### Section 1: Circular Complex Gaussian Coordinates and Wick Moments -/

section ComplexGaussianTools

/-- Standard circular complex Gaussian coordinate `γ_i(g) = (g_{(i,0)} + i g_{(i,1)}) / √2`. -/
def circGauss {ι : Type*} (g : EuclideanSpace ℝ (ι × Fin 2)) (i : ι) : ℂ :=
  ((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2

theorem circGauss_def {ι : Type*} (g : EuclideanSpace ℝ (ι × Fin 2)) (i : ι) :
    circGauss g i = ((g (i, 0) : ℂ) + Complex.I * (g (i, 1) : ℂ)) / √2 := (rfl)

variable {ι : Type*} [Fintype ι]

private lemma memLp_coord (κ : Type*) [Fintype κ] (p : κ) (r : ℝ≥0∞) (hr : r ≠ ∞) :
    MemLp (fun g : EuclideanSpace ℝ κ ↦ g p) r (stdGaussian (EuclideanSpace ℝ κ)) := by
  simpa only [EuclideanSpace.coe_proj, Function.comp_id] using
    (EuclideanSpace.proj (𝕜 := ℝ) p).comp_memLp'
      (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ κ)) r hr)

/-- Every circular complex Gaussian coordinate belongs to `L^r` for every finite `r < ∞`. -/
theorem memLp_circGauss (i : ι) (r : ℝ≥0∞) (hr : r ≠ ∞) :
    MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ circGauss g i) r
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) := by
  have h0 : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ (g (i, 0) : ℂ)) r
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) :=
    Complex.ofRealCLM.comp_memLp' (memLp_coord _ (i, 0) r hr)
  have h1 : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ (g (i, 1) : ℂ)) r
      (stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) :=
    Complex.ofRealCLM.comp_memLp' (memLp_coord _ (i, 1) r hr)
  have hsum := h0.add (h1.const_mul Complex.I)
  simpa [circGauss, div_eq_inv_mul] using hsum.const_mul ((√2 : ℂ)⁻¹)

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  have h4 : (4 : ℝ≥0∞) = (4 : ℝ≥0) := rfl
  have h2 : (2 : ℝ≥0∞) = (2 : ℝ≥0) := rfl
  rw [h4, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
    ← ENNReal.coe_add]
  congr 1; norm_num

private lemma integral_coord_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (p q : κ) :
    ∫ g : EuclideanSpace ℝ κ, g p * g q ∂stdGaussian (EuclideanSpace ℝ κ) =
      if p = q then 1 else 0 := by
  set μ := stdGaussian (EuclideanSpace ℝ κ)
  have hinner (r : κ) : (fun g : EuclideanSpace ℝ κ ↦ ⟪EuclideanSpace.basisFun κ ℝ r, g⟫_ℝ) =
      fun g ↦ g r :=
    funext fun g ↦ by simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hmean (r : κ) : ∫ g : EuclideanSpace ℝ κ, g r ∂μ = 0 := by
    simpa only [EuclideanSpace.coe_proj] using
      integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) r)
  have hcov : cov[fun g : EuclideanSpace ℝ κ ↦ g p, fun g ↦ g q; μ] =
      ⟪EuclideanSpace.basisFun κ ℝ p, EuclideanSpace.basisFun κ ℝ q⟫_ℝ := by
    have h1 := covarianceBilin_apply_eq_cov (μ := μ) IsGaussian.memLp_two_id
      (EuclideanSpace.basisFun κ ℝ p) (EuclideanSpace.basisFun κ ℝ q)
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at h1
    simpa only [hinner] using h1.symm
  rw [covariance_eq_sub (memLp_coord κ p 2 (by simp)) (memLp_coord κ q 2 (by simp)),
    hmean p, hmean q, mul_zero, sub_zero] at hcov
  exact hcov.trans (orthonormal_iff_ite.1 (EuclideanSpace.basisFun κ ℝ).orthonormal p q)

private lemma covarianceBilinDual_proj_stdGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p q : κ) :
    covarianceBilinDual (stdGaussian (EuclideanSpace ℝ κ))
      (EuclideanSpace.proj (𝕜 := ℝ) p) (EuclideanSpace.proj (𝕜 := ℝ) q) =
      if p = q then 1 else 0 := by
  rw [covarianceBilinDual_eq_covariance (IsGaussian.memLp_two_id)]
  have hmean (r : κ) : ∫ g : EuclideanSpace ℝ κ, g r ∂stdGaussian (EuclideanSpace ℝ κ) = 0 := by
    simpa only [EuclideanSpace.coe_proj] using
      integral_strongDual_stdGaussian (EuclideanSpace.proj (𝕜 := ℝ) r)
  have hcov := covariance_eq_sub (memLp_coord κ p 2 (by simp)) (memLp_coord κ q 2 (by simp))
  simp only [EuclideanSpace.coe_proj]
  rw [hcov, hmean p, hmean q, mul_zero, sub_zero]
  simpa only [Pi.mul_apply] using integral_coord_mul p q

private lemma integral_coord_four {κ : Type*} [Fintype κ] [DecidableEq κ] (p q r s : κ) :
    ∫ g : EuclideanSpace ℝ κ, g p * g q * g r * g s ∂stdGaussian (EuclideanSpace ℝ κ) =
      (if p = q then (1 : ℝ) else 0) * (if r = s then 1 else 0) +
      (if p = r then (1 : ℝ) else 0) * (if q = s then 1 else 0) +
      (if p = s then (1 : ℝ) else 0) * (if q = r then 1 else 0) := by
  have h := IsGaussian.integral_mul_mul_mul_sub_dual (stdGaussian (EuclideanSpace ℝ κ))
    (EuclideanSpace.proj (𝕜 := ℝ) p) (EuclideanSpace.proj (𝕜 := ℝ) q)
    (EuclideanSpace.proj (𝕜 := ℝ) r) (EuclideanSpace.proj (𝕜 := ℝ) s)
  simpa [integral_id_stdGaussian, covarianceBilinDual_proj_stdGaussian] using h

/-- **Orthonormality of circular complex Gaussians:** `𝔼[conj(γ_j) * γ_k] = δ_{jk}`. -/
theorem integral_conj_circGauss_mul [DecidableEq ι] (j k : ι) :
    ∫ g : EuclideanSpace ℝ (ι × Fin 2),
        conj (circGauss g j) * circGauss g k ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2)) =
      if j = k then 1 else 0 := by
  set μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  let F (a b : ι × Fin 2) : EuclideanSpace ℝ (ι × Fin 2) → ℂ := fun g ↦ ((g a * g b : ℝ) : ℂ)
  have hint (a b : ι × Fin 2) : Integrable (F a b) μ :=
    Complex.ofRealCLM.integrable_comp ((memLp_coord _ a 2 (by simp)).integrable_mul
      (memLp_coord _ b 2 (by simp)))
  have hexp (g : EuclideanSpace ℝ (ι × Fin 2)) :
      conj (circGauss g j) * circGauss g k =
        (1 / 2 : ℂ) * ((F (j, 0) (k, 0) g + F (j, 1) (k, 1) g) +
          Complex.I * (F (j, 0) (k, 1) g - F (j, 1) (k, 0) g)) := by
    simp only [F, circGauss, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_mul]
    have h2 : (√2 : ℂ) * (√2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    field_simp [show (√2 : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne']
    rw [show (√2 : ℂ) ^ 2 = 2 by rw [sq, h2]]
    ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hexp]
  rw [integral_const_mul]
  have h1 : ∫ g, ((F (j, 0) (k, 0) g + F (j, 1) (k, 1) g) +
      Complex.I * (F (j, 0) (k, 1) g - F (j, 1) (k, 0) g)) ∂μ =
      (∫ g, F (j, 0) (k, 0) g ∂μ) + (∫ g, F (j, 1) (k, 1) g ∂μ) +
        Complex.I * ((∫ g, F (j, 0) (k, 1) g ∂μ) - (∫ g, F (j, 1) (k, 0) g ∂μ)) := by
    have hA : Integrable (fun g ↦ F (j, 0) (k, 0) g + F (j, 1) (k, 1) g) μ :=
      (hint _ _).add (hint _ _)
    have hB : Integrable (fun g ↦ Complex.I * (F (j, 0) (k, 1) g - F (j, 1) (k, 0) g)) μ :=
      ((hint _ _).sub (hint _ _)).const_mul _
    rw [integral_add hA hB, integral_add (hint _ _) (hint _ _), integral_const_mul,
      integral_sub (hint _ _) (hint _ _)]
  rw [h1]
  have hof (a b : ι × Fin 2) : ∫ g, F a b g ∂μ = if a = b then 1 else 0 := by
    rw [show (∫ g, F a b g ∂μ) = ((∫ g, g a * g b ∂μ : ℝ) : ℂ) from integral_ofReal,
      integral_coord_mul]
    split_ifs <;> simp
  rw [hof, hof, hof, hof]
  by_cases hjk : j = k
  · subst hjk; norm_num
  · simp [hjk]

/-- **Circular complex Wick fourth-moment formula:**
`𝔼[conj(γ_j) * γ_k * conj(γ_l) * γ_m] = δ_{jk} δ_{lm} + δ_{jm} δ_{kl}`. -/
theorem integral_circGauss_wick_four [DecidableEq ι] (j k l m : ι) :
    ∫ g : EuclideanSpace ℝ (ι × Fin 2),
        conj (circGauss g j) * circGauss g k * conj (circGauss g l) * circGauss g m
          ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2)) =
      (if j = k then (1 : ℂ) else 0) * (if l = m then 1 else 0) +
      (if j = m then (1 : ℂ) else 0) * (if k = l then 1 else 0) := by
  set μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  let c : Bool → Fin 2 → ℂ := fun b s ↦
    if s = 0 then (1 / √2 : ℂ) else if b then -(Complex.I / √2) else Complex.I / √2
  have hterm (b : Bool) (i : ι) (g : EuclideanSpace ℝ (ι × Fin 2)) :
      (if b then conj (circGauss g i) else circGauss g i) =
        ∑ s : Fin 2, c b s * (g (i, s) : ℂ) := by
    rw [Fin.sum_univ_two]; cases b <;> simp [c, circGauss, add_div, mul_div_assoc] <;> ring
  have hprod (g : EuclideanSpace ℝ (ι × Fin 2)) :
      conj (circGauss g j) * circGauss g k * conj (circGauss g l) * circGauss g m =
        ∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2, ∑ s₄ : Fin 2,
          (c true s₁ * c false s₂ * c true s₃ * c false s₄) *
            ((g (j, s₁) * g (k, s₂) * g (l, s₃) * g (m, s₄) : ℝ) : ℂ) := by
    have h1 := hterm true j g; have h2 := hterm false k g
    have h3 := hterm true l g; have h4 := hterm false m g
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    simp_rw [Fin.sum_univ_two, Complex.ofReal_mul]; ring
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hint4 (s₁ s₂ s₃ s₄ : Fin 2) :
      Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
        (c true s₁ * c false s₂ * c true s₃ * c false s₄) *
          ((g (j, s₁) * g (k, s₂) * g (l, s₃) * g (m, s₄) : ℝ) : ℂ)) μ := by
    have hm (p : ι × Fin 2) := memLp_coord (ι × Fin 2) p 4 (by simp)
    have h12 : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ g (j, s₁) * g (k, s₂)) 2 μ :=
      (hm (j, s₁)).mul (hm (k, s₂))
    have h34 : MemLp (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦ g (l, s₃) * g (m, s₄)) 2 μ :=
      (hm (l, s₃)).mul (hm (m, s₄))
    have h1234 : Integrable (fun g : EuclideanSpace ℝ (ι × Fin 2) ↦
        g (j, s₁) * g (k, s₂) * g (l, s₃) * g (m, s₄)) μ :=
      (h12.integrable_mul h34).congr (.of_forall fun g ↦ by simp [mul_assoc])
    exact (Complex.ofRealCLM.integrable_comp h1234).const_mul _
  simp_rw [hprod]
  rw [integral_finsetSum _ fun s₁ _ ↦ integrable_finsetSum _ fun s₂ _ ↦
    integrable_finsetSum _ fun s₃ _ ↦ integrable_finsetSum _ fun s₄ _ ↦ hint4 s₁ s₂ s₃ s₄]
  have heval : ∀ s₁ s₂ s₃ s₄ : Fin 2,
      ∫ g, (c true s₁ * c false s₂ * c true s₃ * c false s₄) *
        ((g (j, s₁) * g (k, s₂) * g (l, s₃) * g (m, s₄) : ℝ) : ℂ) ∂μ =
      (c true s₁ * c false s₂ * c true s₃ * c false s₄) *
        ((if (j, s₁) = (k, s₂) then (1 : ℂ) else 0) * (if (l, s₃) = (m, s₄) then 1 else 0) +
         (if (j, s₁) = (l, s₃) then (1 : ℂ) else 0) * (if (k, s₂) = (m, s₄) then 1 else 0) +
         (if (j, s₁) = (m, s₄) then (1 : ℂ) else 0) * (if (k, s₂) = (l, s₃) then 1 else 0)) := by
    intro s₁ s₂ s₃ s₄
    rw [integral_const_mul]; congr 1
    rw [show (∫ g, ((g (j, s₁) * g (k, s₂) * g (l, s₃) * g (m, s₄) : ℝ) : ℂ) ∂μ) =
        ((∫ g, g (j, s₁) * g (k, s₂) * g (l, s₃) * g (m, s₄) ∂μ : ℝ) : ℂ) from integral_ofReal,
      integral_coord_four]
    push_cast
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  have hstep : (∑ s₁ : Fin 2, ∫ g, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2, ∑ s₄ : Fin 2,
      (c true s₁ * c false s₂ * c true s₃ * c false s₄) *
        ((g (j, s₁) * g (k, s₂) * g (l, s₃) * g (m, s₄) : ℝ) : ℂ) ∂μ) =
      ∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2, ∑ s₄ : Fin 2,
        (c true s₁ * c false s₂ * c true s₃ * c false s₄) *
        ((if (j, s₁) = (k, s₂) then (1 : ℂ) else 0) * (if (l, s₃) = (m, s₄) then 1 else 0) +
         (if (j, s₁) = (l, s₃) then (1 : ℂ) else 0) * (if (k, s₂) = (m, s₄) then 1 else 0) +
         (if (j, s₁) = (m, s₄) then (1 : ℂ) else 0) * (if (k, s₂) = (l, s₃) then 1 else 0)) := by
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [integral_finsetSum _ fun s₂ _ ↦ integrable_finsetSum _ fun s₃ _ ↦
      integrable_finsetSum _ fun s₄ _ ↦ hint4 s₁ s₂ s₃ s₄]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [integral_finsetSum _ fun s₃ _ ↦ integrable_finsetSum _ fun s₄ _ ↦ hint4 s₁ s₂ s₃ s₄]
    refine Finset.sum_congr rfl fun s₃ _ ↦ ?_
    rw [integral_finsetSum _ fun s₄ _ ↦ hint4 s₁ s₂ s₃ s₄]
    exact Finset.sum_congr rfl fun s₄ _ ↦ heval s₁ s₂ s₃ s₄
  rw [hstep]
  have hc_sum (b₁ b₂ : Bool) : ∑ s : Fin 2, c b₁ s * c b₂ s = if b₁ = b₂ then 0 else 1 := by
    have h2 : (√2 : ℂ) * (√2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [Fin.sum_univ_two]; cases b₁ <;> cases b₂ <;> simp [c]
    all_goals
      field_simp [show (√2 : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne']
      rw [show (√2 : ℂ) ^ 2 = 2 by rw [sq, h2]]
      ring_nf; rw [Complex.I_sq]; ring
  simp only [Prod.mk.injEq, ite_and, mul_add]
  simp_rw [Finset.sum_add_distrib]
  have hterm1 : (∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2, ∑ s₄ : Fin 2,
      c true s₁ * c false s₂ * c true s₃ * c false s₄ *
        ((if j = k then if s₁ = s₂ then (1 : ℂ) else 0 else 0) *
          (if l = m then if s₃ = s₄ then 1 else 0 else 0))) =
      (if j = k then (1 : ℂ) else 0) * (if l = m then 1 else 0) := by
    by_cases hjk : j = k <;> by_cases hlm : l = m
    · simp only [hjk, hlm, ↓reduceIte, one_mul]
      calc ∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2, ∑ s₄ : Fin 2,
            c true s₁ * c false s₂ * c true s₃ * c false s₄ *
              ((if s₁ = s₂ then (1 : ℂ) else 0) * (if s₃ = s₄ then 1 else 0))
          = (∑ s₁ : Fin 2, c true s₁ * c false s₁) * (∑ s₃ : Fin 2, c true s₃ * c false s₃) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
            rw [Finset.sum_eq_single s₁ (fun s₂ _ hs ↦ by simp [hs.symm]) (by simp),
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun s₃ _ ↦ ?_
            rw [Finset.sum_eq_single s₃ (fun s₄ _ hs ↦ by simp [hs.symm]) (by simp)]
            simp; ring
        _ = 1 := by rw [hc_sum]; simp
    · simp [hjk, hlm]
    · simp [hjk, hlm]
    · simp [hjk, hlm]
  have hterm2 : (∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2, ∑ s₄ : Fin 2,
      c true s₁ * c false s₂ * c true s₃ * c false s₄ *
        ((if j = l then if s₁ = s₃ then (1 : ℂ) else 0 else 0) *
          (if k = m then if s₂ = s₄ then 1 else 0 else 0))) = 0 := by
    by_cases hjl : j = l <;> by_cases hkm : k = m
    · simp only [hjl, hkm, ↓reduceIte]
      calc ∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2, ∑ s₄ : Fin 2,
            c true s₁ * c false s₂ * c true s₃ * c false s₄ *
              ((if s₁ = s₃ then (1 : ℂ) else 0) * (if s₂ = s₄ then 1 else 0))
          = (∑ s₁ : Fin 2, c true s₁ * c true s₁) * (∑ s₂ : Fin 2, c false s₂ * c false s₂) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
            rw [Finset.sum_eq_single s₁ (fun s₃ _ hs ↦ by simp [hs.symm]) (by simp),
              Finset.sum_eq_single s₂ (fun s₄ _ hs ↦ by simp [hs.symm]) (by simp)]
            simp; ring
        _ = 0 := by rw [hc_sum]; simp
    · simp [hjl, hkm]
    · simp [hjl, hkm]
    · simp [hjl, hkm]
  have hterm3 : (∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2, ∑ s₄ : Fin 2,
      c true s₁ * c false s₂ * c true s₃ * c false s₄ *
        ((if j = m then if s₁ = s₄ then (1 : ℂ) else 0 else 0) *
          (if k = l then if s₂ = s₃ then 1 else 0 else 0))) =
      (if j = m then (1 : ℂ) else 0) * (if k = l then 1 else 0) := by
    by_cases hjm : j = m <;> by_cases hkl : k = l
    · simp only [hjm, hkl, ↓reduceIte, one_mul]
      calc ∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2, ∑ s₄ : Fin 2,
            c true s₁ * c false s₂ * c true s₃ * c false s₄ *
              ((if s₁ = s₄ then (1 : ℂ) else 0) * (if s₂ = s₃ then 1 else 0))
          = (∑ s₁ : Fin 2, c true s₁ * c false s₁) * (∑ s₂ : Fin 2, c false s₂ * c true s₂) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
            rw [Finset.sum_eq_single s₂ (fun s₃ _ hs ↦ by simp [hs.symm]) (by simp),
              Finset.sum_eq_single s₁ (fun s₄ _ hs ↦ by simp [hs.symm]) (by simp)]
            simp; ring
        _ = 1 := by rw [hc_sum, hc_sum]; simp
    · simp [hjm, hkl]
    · simp [hjm, hkl]
    · simp [hjm, hkl]
  rw [hterm1, hterm2, hterm3, add_zero]

end ComplexGaussianTools

/-! ### Section 2: Gaussian Kahane–Khintchine Equivalence via Lipschitz Concentration -/

section GaussianKahane

private lemma norm_rpow_le_half_add_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {q : ℝ} (hq : 1 ≤ q) (a b : X) :
    ‖a‖ ^ q ≤ (1 / 2 : ℝ) * ‖a + b‖ ^ q + (1 / 2 : ℝ) * ‖a - b‖ ^ q := by
  have hle : ‖a‖ ≤ (1 / 2 : ℝ) * ‖a + b‖ + (1 / 2 : ℝ) * ‖a - b‖ := by
    have : 2 * ‖a‖ ≤ ‖a + b‖ + ‖a - b‖ := by
      simpa [add_add_sub_cancel, ← two_smul ℝ, norm_smul] using norm_add_le (a + b) (a - b)
    linarith
  exact (rpow_le_rpow (norm_nonneg a) hle (by linarith)).trans <|
    (convexOn_rpow hq).2 (norm_nonneg _) (norm_nonneg _) (by norm_num) (by norm_num) (by norm_num)

private lemma opNorm_le_sqrt_pi_div_two_mul_gaussianMoment {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : E →L[ℝ] X) {q : ℝ} (hq : 1 ≤ q) :
    ‖u‖ ≤ √(π / 2) * (∫ x, ‖u x‖ ^ q ∂stdGaussian E) ^ (1 / q) := by
  have huq : Integrable (fun x ↦ ‖u x‖ ^ q) (stdGaussian E) := by
    have hmem := u.comp_memLp' (IsGaussian.memLp_id (stdGaussian E) (ENNReal.ofReal q) (by simp))
    simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using
      hmem.integrable_norm_rpow (by simp; linarith) (by simp)
  have hu1 : Integrable (fun x ↦ ‖u x‖) (stdGaussian E) :=
    ((u.comp_memLp' (IsGaussian.memLp_id (stdGaussian E) 1 (by simp))).integrable le_rfl).norm
  refine (ContinuousLinearMap.opNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _)
    (rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _))).2 fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set e : E := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := norm_smul_inv_norm hv
  have habs : ∫ x, |⟪e, x⟫_ℝ| ∂stdGaussian E = √(2 / π) := by
    have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ e)
    rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, he] at h
    have h1 := TauCeti.Probability.integral_abs_gaussianReal 1
    simp only [NNReal.coe_one, mul_one] at h1
    rwa [show gaussianReal 0 1 = (stdGaussian E).map (innerSL ℝ e) by simpa using h.symm,
      integral_map (by fun_prop) (by fun_prop)] at h1
  set W : Submodule ℝ E := ℝ ∙ e
  have hmap := stdGaussian_map W.reflection
  have hr : ∫ x, ‖u (W.reflection x)‖ ∂stdGaussian E = ∫ x, ‖u x‖ ∂stdGaussian E := by
    conv_rhs => rw [← hmap]
    rw [integral_map (by fun_prop) (by fun_prop)]
  have hur : Integrable (fun x ↦ ‖u (W.reflection x)‖) (stdGaussian E) :=
    (((u.comp W.reflection.toContinuousLinearMap).comp_memLp'
      (IsGaussian.memLp_id (stdGaussian E) 1 (by simp))).integrable le_rfl).norm
  have hproj_int : Integrable (fun x ↦ ‖u (W.starProjection x)‖) (stdGaussian E) :=
    (((u.comp W.starProjection).comp_memLp'
      (IsGaussian.memLp_id (stdGaussian E) 1 (by simp))).integrable le_rfl).norm
  have hL1 : ∫ x, ‖u (W.starProjection x)‖ ∂stdGaussian E ≤ ∫ x, ‖u x‖ ∂stdGaussian E := by
    calc ∫ x, ‖u (W.starProjection x)‖ ∂stdGaussian E
        ≤ ∫ x, ((1 / 2) * ‖u x‖ + (1 / 2) * ‖u (W.reflection x)‖) ∂stdGaussian E :=
          integral_mono hproj_int ((hu1.const_mul _).add (hur.const_mul _)) fun x ↦ by
            have h := norm_rpow_le_half_add_sub le_rfl (u (W.starProjection x))
              (u (x - W.starProjection x))
            simp only [rpow_one] at h
            rwa [← map_add, add_sub_cancel, ← map_sub,
              show W.starProjection x - (x - W.starProjection x) = W.reflection x by
                rw [W.reflection_apply, two_smul]; abel] at h
      _ = ∫ x, ‖u x‖ ∂stdGaussian E := by
          rw [integral_add (hu1.const_mul _) (hur.const_mul _),
            integral_const_mul, integral_const_mul, hr]; ring
  simp only [W, Submodule.starProjection_unit_singleton ℝ he, map_smul, norm_smul,
    Real.norm_eq_abs, integral_mul_const, habs] at hL1
  have hj := rpow_le_rpow (rpow_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) _)
    ((convexOn_rpow hq).map_integral_le
      (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hu1 huq) (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [← rpow_mul (integral_nonneg fun _ ↦ norm_nonneg _),
    mul_one_div_cancel (by linarith), rpow_one] at hj
  have h1 := mul_le_mul_of_nonneg_left (hL1.trans hj) (Real.sqrt_nonneg (π / 2))
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity), show π / 2 * (2 / π) = 1 by field_simp,
    Real.sqrt_one, one_mul] at h1
  have : u v = ‖v‖ • u e := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  rw [this, norm_smul, Real.norm_of_nonneg (norm_nonneg v), mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

private lemma integral_pow_two_mul_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω, X ω ^ (2 * k) ∂μ ≤ (2 * k).factorial * (2 * (c : ℝ) / (k : ℝ)) ^ k * exp (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h2k_ne : 2 * k ≠ 0 := by omega
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun ω ↦ X ω ^ (2 * k)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hX.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      simp [hω, h2k_ne]
    rw [integral_congr_ae h0, integral_zero]; positivity
  have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  set t : ℝ := √(2 * (k : ℝ) / (c : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht_sq : (c : ℝ) * t ^ 2 / 2 = k := by
    rw [Real.sq_sqrt (by positivity)]; field_simp [hc_pos.ne']
  have hpt : ∀ ω, t ^ (2 * k) * X ω ^ (2 * k) / ((2 * k).factorial : ℝ) ≤
      exp (t * X ω) + exp (-(t * X ω)) := fun ω ↦ by
    have hle : (t * X ω) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤
        exp (t * X ω) + exp (-(t * X ω)) := by
      rcases le_total 0 (t * X ω) with h | h
      · exact (Real.pow_div_factorial_le_exp _ h (2 * k)).trans
          (le_add_of_nonneg_right (exp_pos _).le)
      · have hneg : 0 ≤ -(t * X ω) := by linarith
        have heven : (-(t * X ω)) ^ (2 * k) = (t * X ω) ^ (2 * k) := by
          rw [pow_mul, pow_mul, neg_sq]
        exact (heven ▸ Real.pow_div_factorial_le_exp _ hneg (2 * k)).trans
          (le_add_of_nonneg_left (exp_pos _).le)
    simpa [mul_pow] using hle
  have hXint : Integrable (fun ω ↦ X ω ^ (2 * k)) μ := by
    have hmem : MemLp X (2 * k : ℕ) μ := by simpa using hX.memLp ((2 * k : ℕ) : ℝ≥0)
    exact (hmem.integrable_norm_pow h2k_ne).congr (Eventually.of_forall fun ω ↦ by
      simp [Real.norm_eq_abs, pow_mul, sq_abs])
  have hint_rhs : Integrable (fun ω ↦ exp (t * X ω) + exp (-(t * X ω))) μ :=
    (hX.integrable_exp_mul t).add (by simpa [neg_mul] using hX.integrable_exp_mul (-t))
  have hint_lhs : Integrable (fun ω ↦ t ^ (2 * k) * X ω ^ (2 * k) / ((2 * k).factorial : ℝ)) μ :=
    (hXint.const_mul _).div_const _
  have hI := integral_mono hint_lhs hint_rhs hpt
  rw [integral_div, integral_const_mul, integral_add (hX.integrable_exp_mul t)
    (by simpa [neg_mul] using hX.integrable_exp_mul (-t))] at hI
  have hmgf1 : ∫ ω, exp (t * X ω) ∂μ ≤ exp (k : ℝ) := (hX.mgf_le t).trans_eq (by rw [ht_sq])
  have hmgf2 : ∫ ω, exp (-(t * X ω)) ∂μ ≤ exp (k : ℝ) := by
    have h := hX.mgf_le (-t); simp only [mgf, neg_mul, neg_sq, ht_sq] at h; exact h
  have hfact_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hI' : t ^ (2 * k) * ∫ ω, X ω ^ (2 * k) ∂μ ≤
      2 * ((2 * k).factorial : ℝ) * exp (k : ℝ) := by
    rw [div_le_iff₀ hfact_pos] at hI; nlinarith [hfact_pos]
  have ht2k : t ^ (2 * k) = (2 * (k : ℝ) / (c : ℝ)) ^ k := by
    rw [pow_mul, Real.sq_sqrt (by positivity)]
  have h1 : (2 : ℝ) ≤ (4 : ℝ) ^ k :=
    calc (2 : ℝ) ≤ 4 := by norm_num
      _ = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hbound : ∫ ω, X ω ^ (2 * k) ∂μ ≤
      2 * ((2 * k).factorial : ℝ) * ((c : ℝ) / (2 * (k : ℝ))) ^ k * exp (k : ℝ) := by
    rw [ht2k] at hI'
    rw [← le_div_iff₀' (by positivity : 0 < (2 * (k : ℝ) / (c : ℝ)) ^ k)] at hI'
    refine hI'.trans_eq ?_; rw [div_eq_mul_inv, ← inv_pow, inv_div]; ring
  refine hbound.trans ?_
  have hratio : 2 * ((c : ℝ) / (2 * (k : ℝ))) ^ k ≤ (2 * (c : ℝ) / (k : ℝ)) ^ k := by
    have h4 : (2 * (c : ℝ) / (k : ℝ)) ^ k = 4 ^ k * ((c : ℝ) / (2 * (k : ℝ))) ^ k := by
      rw [← mul_pow]; congr 1; ring
    rw [h4]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have : 2 * ((2 * k).factorial : ℝ) * ((c : ℝ) / (2 * (k : ℝ))) ^ k * exp (k : ℝ) =
      ((2 * k).factorial : ℝ) * (2 * ((c : ℝ) / (2 * (k : ℝ))) ^ k) * exp (k : ℝ) := by ring
  rw [this]; gcongr

/-- **Gaussian Kahane–Khintchine moment comparison** for arbitrary linear images of standard
Gaussian vectors: for every `m ≥ 1`,
`(𝔼 ‖u g‖^{2m})^{1/(2m)} ≤ K_{2m} * (𝔼 ‖u g‖^2)^{1/2}`
with explicit universal constant `K_{2m}` independent of `E`, `X`, and `u`. -/
theorem gaussian_kahane_even_le {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : E →L[ℝ] X) (m : ℕ) (hm : 1 ≤ m) :
    (∫ x, ‖u x‖ ^ (2 * m) ∂stdGaussian E) ^ (1 / (2 * (m : ℝ))) ≤
      (1 + ((2 * m).factorial : ℝ) ^ (1 / (2 * (m : ℝ))) * √(π ^ 3 * exp 1 / (4 * m))) *
        (∫ x, ‖u x‖ ^ 2 ∂stdGaussian E) ^ (1 / (2 : ℝ)) := by
  set μ := stdGaussian E
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have h2m_ne : 2 * m ≠ 0 := by omega
  set f : E → ℝ := fun x ↦ ‖u x‖
  set mean := ∫ y, f y ∂μ
  have hlip : LipschitzWith ‖u‖₊ f := by
    simpa [f, Function.comp_def] using lipschitzWith_one_norm.comp u.lipschitzWith
  have hsub := hlip.hasSubgaussianMGF_stdGaussian_sub_integral
  have hmean_nn : 0 ≤ mean := integral_nonneg fun _ ↦ norm_nonneg _
  have hmean_le : mean ≤ (∫ x, ‖u x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
    have hu1 : Integrable f μ :=
      ((u.comp_memLp' (IsGaussian.memLp_id μ 1 (by simp))).integrable le_rfl).norm
    have hu2 : Integrable (fun x ↦ ‖u x‖ ^ 2) μ :=
      (u.comp_memLp' (IsGaussian.memLp_id μ 2 (by simp))).integrable_norm_pow two_ne_zero
    have hj := (convexOn_pow 2).map_integral_le (continuous_pow 2).continuousOn isClosed_Ici
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hu1 hu2
    have hsq := rpow_le_rpow (sq_nonneg mean) hj (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [show (mean ^ 2) ^ (1 / (2 : ℝ)) = mean by
      rw [← rpow_natCast, ← rpow_mul hmean_nn]; norm_num] at hsq
  have hop : ‖u‖ ≤ √(π / 2) * (∫ x, ‖u x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
    simpa [rpow_two] using opNorm_le_sqrt_pi_div_two_mul_gaussianMoment u one_le_two
  have hdev := integral_pow_two_mul_le_of_hasSubgaussianMGF hsub m hm
  have hdev_root : (∫ x, (f x - mean) ^ (2 * m) ∂μ) ^ (1 / (2 * (m : ℝ))) ≤
      ((2 * m).factorial : ℝ) ^ (1 / (2 * (m : ℝ))) * √(π ^ 3 * exp 1 / (4 * m)) *
        (∫ x, ‖u x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
    have hnn : 0 ≤ ∫ x, (f x - mean) ^ (2 * m) ∂μ :=
      integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
    have h1 := rpow_le_rpow hnn hdev (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)))
    set c : ℝ := ((NNReal.pi ^ 2 / 4 * ‖u‖₊ ^ 2 : ℝ≥0) : ℝ)
    have hc_eq : c = π ^ 2 / 4 * ‖u‖ ^ 2 := by simp [c, NNReal.coe_real_pi]
    have h2 : (((2 * m).factorial : ℝ) * (2 * c / (m : ℝ)) ^ m * exp (m : ℝ)) ^
        (1 / (2 * (m : ℝ))) =
        ((2 * m).factorial : ℝ) ^ (1 / (2 * (m : ℝ))) *
          √(2 * c / (m : ℝ)) * √(exp 1) := by
      have hfac_nn : (0 : ℝ) ≤ (2 * m).factorial := Nat.cast_nonneg _
      have hc_nn : 0 ≤ 2 * c / (m : ℝ) := by positivity
      rw [mul_rpow (mul_nonneg hfac_nn (pow_nonneg hc_nn m)) (exp_pos _).le,
        mul_rpow hfac_nn (pow_nonneg hc_nn m),
        ← rpow_natCast (2 * c / (m : ℝ)) m, ← rpow_mul hc_nn,
        show (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 by field_simp [hm_pos.ne'],
        ← Real.sqrt_eq_rpow,
        show (exp (m : ℝ)) ^ (1 / (2 * (m : ℝ))) = √(exp 1) by
          rw [← Real.exp_mul, show (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 by field_simp [hm_pos.ne'],
            Real.sqrt_eq_rpow, ← Real.exp_mul, one_mul]]
    rw [h2] at h1
    refine h1.trans ?_
    have hsqrt_c : √(2 * c / (m : ℝ)) * √(exp 1) ≤
        √(π ^ 3 * exp 1 / (4 * m)) * (∫ x, ‖u x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
      rw [hc_eq, ← Real.sqrt_mul (by positivity)]
      have hrew : 2 * (π ^ 2 / 4 * ‖u‖ ^ 2) / (m : ℝ) * exp 1 =
          (π ^ 2 * exp 1 / (2 * m)) * ‖u‖ ^ 2 := by ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg u)]
      calc √(π ^ 2 * exp 1 / (2 * m)) * ‖u‖
          ≤ √(π ^ 2 * exp 1 / (2 * m)) * (√(π / 2) * (∫ x, ‖u x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
        _ = √(π ^ 3 * exp 1 / (4 * m)) * (∫ x, ‖u x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
            rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]; congr 2; ring
    calc ((2 * m).factorial : ℝ) ^ (1 / (2 * (m : ℝ))) * √(2 * c / (m : ℝ)) * √(exp 1)
        = ((2 * m).factorial : ℝ) ^ (1 / (2 * (m : ℝ))) * (√(2 * c / (m : ℝ)) * √(exp 1)) := by
          ring
      _ ≤ ((2 * m).factorial : ℝ) ^ (1 / (2 * (m : ℝ))) *
          (√(π ^ 3 * exp 1 / (4 * m)) * (∫ x, ‖u x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_c (by positivity)
      _ = _ := by ring
  have hmink : (∫ x, f x ^ (2 * m) ∂μ) ^ (1 / (2 * (m : ℝ))) ≤
      mean + (∫ x, (f x - mean) ^ (2 * m) ∂μ) ^ (1 / (2 * (m : ℝ))) := by
    have h2m_ge1 : (1 : ℝ≥0∞) ≤ (2 * m : ℕ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    have h2m_ne0 : ((2 * m : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast h2m_ne
    have h2m_ne_top : ((2 * m : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    have hf_meas : AEStronglyMeasurable f μ := hlip.continuous.aestronglyMeasurable
    have htri := eLpNorm_add_le (f := fun _ : E ↦ mean) (g := fun x ↦ f x - mean) (μ := μ) h2m_ge1
    have hsum_eq : (fun _ : E ↦ mean) + (fun x ↦ f x - mean) = f := by ext x; simp
    rw [hsum_eq] at htri
    have heLp (g : E → ℝ) (hg_m : AEStronglyMeasurable g μ)
        (hg_i : Integrable (fun x ↦ g x ^ (2 * m)) μ) :
        eLpNorm g (2 * m : ℕ) μ =
          ENNReal.ofReal ((∫ x, g x ^ (2 * m) ∂μ) ^ (1 / (2 * (m : ℝ)))) := by
      have hnn : 0 ≤ ∫ x, g x ^ (2 * m) ∂μ :=
        integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h2m_ne0 h2m_ne_top hg_m,
        ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat,
        ← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
        ofReal_integral_eq_lintegral_ofReal hg_i (Eventually.of_forall fun x ↦ by
          change 0 ≤ g x ^ (2 * m); rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m)]
      congr 1; refine lintegral_congr fun x ↦ ?_
      have hpow_eq : |g x| ^ (2 * m) = g x ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      rw [← ofReal_norm, Real.norm_eq_abs,
        show (2 : ℝ) * (m : ℝ) = ((2 * m : ℕ) : ℝ) by push_cast; rfl,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _), hpow_eq]
    have hf_int : Integrable (fun x ↦ f x ^ (2 * m)) μ := by
      have hmem := u.comp_memLp' (IsGaussian.memLp_id μ (2 * m : ℕ) h2m_ne_top)
      simpa [f] using hmem.integrable_norm_pow h2m_ne
    have hdiff_int : Integrable (fun x ↦ (f x - mean) ^ (2 * m)) μ := by
      have hmem : MemLp (fun x ↦ f x - mean) (2 * m : ℕ) μ := by
        simpa using hsub.memLp ((2 * m : ℕ) : ℝ≥0)
      exact (hmem.integrable_norm_pow h2m_ne).congr (Eventually.of_forall fun x ↦ by
        simp [f, Real.norm_eq_abs, pow_mul, sq_abs])
    rw [heLp f hf_meas hf_int, heLp (fun _ ↦ mean) aestronglyMeasurable_const (integrable_const _),
      heLp (fun x ↦ f x - mean) (hf_meas.sub aestronglyMeasurable_const) hdiff_int] at htri
    have hmean_val : (∫ _ : E, mean ^ (2 * m) ∂μ) ^ (1 / (2 * (m : ℝ))) = mean := by
      rw [integral_const, probReal_univ, one_smul, ← rpow_natCast, ← rpow_mul hmean_nn,
        Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel h2m_pos.ne', rpow_one]
    have hdev_nn : 0 ≤ (∫ x, (f x - mean) ^ (2 * m) ∂μ) ^ (1 / (2 * (m : ℝ))) :=
      rpow_nonneg (integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m) _
    rw [hmean_val, ← ENNReal.ofReal_add hmean_nn hdev_nn] at htri
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg hmean_nn hdev_nn)).1 htri
  calc (∫ x, ‖u x‖ ^ (2 * m) ∂μ) ^ (1 / (2 * (m : ℝ)))
      ≤ mean + (∫ x, (f x - mean) ^ (2 * m) ∂μ) ^ (1 / (2 * (m : ℝ))) := hmink
    _ ≤ (∫ x, ‖u x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) +
        ((2 * m).factorial : ℝ) ^ (1 / (2 * (m : ℝ))) * √(π ^ 3 * exp 1 / (4 * m)) *
          (∫ x, ‖u x‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := add_le_add hmean_le hdev_root
    _ = _ := by ring

/-- Explicit universal Gaussian Kahane constant `K_{2m}` comparing `L^{2m}` to `L^2`. -/
@[expose] def gaussianKahaneConst (m : ℕ) : ℝ :=
  1 + ((2 * m).factorial : ℝ) ^ (1 / (2 * (m : ℝ))) * √(π ^ 3 * exp 1 / (4 * m))

theorem gaussianKahaneConst_pos {m : ℕ} (hm : 1 ≤ m) : 0 < gaussianKahaneConst m := by
  unfold gaussianKahaneConst; positivity

/-- **Complex Gaussian Kahane–Khintchine inequality** for circular complex Gaussian sums:
for every `m ≥ 1` and finite family `x : ι → X` in any complex normed space,
`complexGaussianSecondMoment x ≤ (𝔼 ‖∑ i, γ_i x_i‖^{2m})^{1/(2m)} ≤
  gaussianKahaneConst m * complexGaussianSecondMoment x`. -/
theorem complexGaussian_kahane_even {ι X : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (x : ι → X) {m : ℕ} (hm : 1 ≤ m) :
    complexGaussianSecondMoment x ≤
      (∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ i : ι, circGauss g i • x i‖ ^ (2 * m)
        ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) ^ (1 / (2 * (m : ℝ))) ∧
    (∫ g : EuclideanSpace ℝ (ι × Fin 2), ‖∑ i : ι, circGauss g i • x i‖ ^ (2 * m)
        ∂stdGaussian (EuclideanSpace ℝ (ι × Fin 2))) ^ (1 / (2 * (m : ℝ))) ≤
      gaussianKahaneConst m * complexGaussianSecondMoment x := by
  set μ := stdGaussian (EuclideanSpace ℝ (ι × Fin 2))
  let v : ι × Fin 2 → X := fun p ↦
    if p.2 = 0 then ((1 / √2 : ℝ) : ℂ) • x p.1 else (Complex.I / √2) • x p.1
  let u : EuclideanSpace ℝ (ι × Fin 2) →L[ℝ] X :=
    ∑ p : ι × Fin 2, (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (v p)
  have hu_eq (g : EuclideanSpace ℝ (ι × Fin 2)) : u g = ∑ i : ι, circGauss g i • x i := by
    simp only [u, sum_apply, smulRight_apply, EuclideanSpace.coe_proj, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp only [v, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, circGauss]
    rw [← Complex.coe_smul (g (i, 0)), ← Complex.coe_smul (g (i, 1)), smul_smul, smul_smul,
      ← add_smul]
    congr 1; push_cast; ring
  have h2 : (∫ g, ‖u g‖ ^ 2 ∂μ) ^ (1 / (2 : ℝ)) = complexGaussianSecondMoment x := by
    rw [← Real.sqrt_eq_rpow]
    have hsq := complexGaussianSecondMoment_sq x
    simp_rw [← circGauss_def, ← hu_eq] at hsq
    rw [← hsq, Real.sqrt_sq (complexGaussianSecondMoment_nonneg x)]
  refine ⟨?_, ?_⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hu2 : Integrable (fun g ↦ ‖u g‖ ^ 2) μ :=
      (u.comp_memLp' (IsGaussian.memLp_id μ 2 (by simp))).integrable_norm_pow two_ne_zero
    have hu2m : Integrable (fun g ↦ (‖u g‖ ^ 2) ^ m) μ := by
      simp_rw [← pow_mul]
      have hmem := u.comp_memLp' (IsGaussian.memLp_id μ (2 * m : ℕ) (ENNReal.natCast_ne_top _))
      exact hmem.integrable_norm_pow (by omega : 2 * m ≠ 0)
    have hj := (convexOn_pow m).map_integral_le (continuous_pow m).continuousOn isClosed_Ici
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hu2 hu2m
    have hroot := rpow_le_rpow (pow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) m) hj
      (by positivity : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)))
    rw [← rpow_natCast _ m, ← rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      show (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 by field_simp [hm_pos.ne'], h2] at hroot
    simpa only [← pow_mul, hu_eq] using hroot
  · have hk := gaussian_kahane_even_le u m hm
    rw [← h2]
    simpa only [hu_eq, gaussianKahaneConst] using hk

end GaussianKahane

end TauCeti
