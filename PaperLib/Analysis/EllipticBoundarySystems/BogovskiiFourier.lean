/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BogovskiiKernel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Fourier--Sobolev Estimate for the Bogovskii Kernel Operator

Establishes the Plancherel equivalence between `W^{m,2}_0(U)` norms of test functions and weighted
Fourier `L²` norms, computes the exact Fourier transform of `bogovskiiT ϕ f`, and proves the
`H^k → H^{k+1}` weighted Fourier estimate for every `k : ℕ`.

## Main declarations

* `TauCeti.PDE.toSchwartzC`: embeds compactly supported smooth real functions into `𝓢(ℝ^d, ℂ)`.
* `TauCeti.PDE.wkp_norm_sq_le_fourier_weight` and `TauCeti.PDE.fourier_weight_le_wkp_norm_sq`:
  Plancherel--Sobolev norm equivalence on test functions.
* `TauCeti.PDE.fourier_estimate_bogovskiiT`: `H^k → H^{k+1}` Fourier-side bound for `bogovskiiT`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter FourierTransform MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Interval LineDeriv
  NNReal Real RealInnerProductSpace SchwartzMap

section FourierEstimates

variable {d : ℕ}

/-- Embed a smooth compactly supported real-valued function on `ℝ^d` into `𝓢(ℝ^d, ℂ)`. -/
def toSchwartzC {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (hf_supp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)

@[simp]
lemma toSchwartzC_apply {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin d)) :
    toSchwartzC hf hf_supp x = (f x : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

private lemma integral_norm_sq_fourier_eq (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖𝓕 φ ξ‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖φ x‖ ^ 2 := by
  have h1 : ‖(𝓕 φ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ ^ 2 =
      ‖φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ ^ 2 := by
    rw [SchwartzMap.norm_fourier_toL2_eq]
  rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq] at h1
  refine (integral_congr_ae ?_).symm.trans (h1.trans (integral_congr_ae ?_))
  · filter_upwards [(𝓕 φ).coeFn_toLp (p := 2) (by norm_num) volume] with ξ hξ; rw [hξ]
  · filter_upwards [φ.coeFn_toLp (p := 2) (by norm_num) volume] with x hx; rw [hx]

private lemma sum_prod_sq_inner_single (j : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∑ r : Fin j → Fin d, ∏ l : Fin j, ⟪ξ, EuclideanSpace.single (r l) (1 : ℝ)⟫_ℝ ^ 2 =
      ‖ξ‖ ^ (2 * j) := by
  have h := Fintype.prod_sum (fun (_ : Fin j) (i : Fin d) ↦
    ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2)
  rw [← h]
  have hinner :
      (∑ i : Fin d, ⟪ξ, EuclideanSpace.single i (1 : ℝ)⟫_ℝ ^ 2) = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]
  simp_rw [hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private lemma integral_sum_coordDeriv_sq_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (j : ℕ) :
    ∑ r : Fin j → Fin d,
        ∫ x : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ j f x (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))‖ ^ 2 =
      (2 * π) ^ (2 * j) *
        ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ (2 * j) * ‖𝓕 (toSchwartzC hf hf_supp) ξ‖ ^ 2 := by
  let fS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := toSchwartzC hf hf_supp
  have hterm (r : Fin j → Fin d) :
      (∫ x : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ j f x (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))‖ ^ 2) =
        (2 * π) ^ (2 * j) *
          ∫ ξ : EuclideanSpace ℝ (Fin d),
            (∏ l : Fin j, ⟪ξ, EuclideanSpace.single (r l) (1 : ℝ)⟫_ℝ ^ 2) *
              ‖𝓕 fS ξ‖ ^ 2 := by
    let v : Fin j → EuclideanSpace ℝ (Fin d) := fun l ↦ EuclideanSpace.single (r l) (1 : ℝ)
    have hpt (x : EuclideanSpace ℝ (Fin d)) :
        ‖(∂^{v} fS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x‖ ^ 2 = ‖iteratedFDeriv ℝ j f x v‖ ^ 2 := by
      rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      have hcoe : (fS : EuclideanSpace ℝ (Fin d) → ℂ) = Complex.ofRealCLM ∘ f := by
        funext y; exact toSchwartzC_apply hf hf_supp y
      rw [hcoe, Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
      simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]
    have hfour (ξ : EuclideanSpace ℝ (Fin d)) :
        ‖𝓕 (∂^{v} fS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ‖ ^ 2 =
          (2 * π) ^ (2 * j) * ((∏ l : Fin j, ⟪ξ, v l⟫_ℝ ^ 2) * ‖𝓕 fS ξ‖ ^ 2) := by
      rw [SchwartzMap.fourier_iteratedLineDerivOp_apply, norm_smul, mul_pow, norm_prod,
        ← Finset.prod_pow]
      have hprod : (∏ l : Fin j, ‖(2 * ↑π * Complex.I) * (⟪ξ, v l⟫_ℝ : ℂ)‖ ^ 2) =
          (2 * π) ^ (2 * j) * ∏ l : Fin j, ⟪ξ, v l⟫_ℝ ^ 2 := by
        have hfac (l : Fin j) :
            ‖(2 * ↑π * Complex.I) * (⟪ξ, v l⟫_ℝ : ℂ)‖ ^ 2 = (2 * π) ^ 2 * ⟪ξ, v l⟫_ℝ ^ 2 := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Complex.norm_I, Complex.norm_real, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos Real.pi_pos, mul_pow, sq_abs]
        rw [Finset.prod_congr rfl fun l _ ↦ hfac l, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rw [hprod, mul_assoc]
    calc ∫ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ j f x v‖ ^ 2
        = ∫ x : EuclideanSpace ℝ (Fin d), ‖(∂^{v} fS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) x‖ ^ 2 := by
          congr 1 with x; exact (hpt x).symm
      _ = ∫ ξ : EuclideanSpace ℝ (Fin d),
            ‖𝓕 (∂^{v} fS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ‖ ^ 2 :=
          (integral_norm_sq_fourier_eq (∂^{v} fS)).symm
      _ = ∫ ξ : EuclideanSpace ℝ (Fin d),
            (2 * π) ^ (2 * j) * ((∏ l : Fin j, ⟪ξ, v l⟫_ℝ ^ 2) * ‖𝓕 fS ξ‖ ^ 2) := by
          congr 1 with ξ; exact hfour ξ
      _ = (2 * π) ^ (2 * j) * ∫ ξ : EuclideanSpace ℝ (Fin d),
            (∏ l : Fin j, ⟪ξ, v l⟫_ℝ ^ 2) * ‖𝓕 fS ξ‖ ^ 2 :=
          integral_const_mul _ _
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hint (r : Fin j → Fin d) :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        (∏ l : Fin j, ⟪ξ, EuclideanSpace.single (r l) (1 : ℝ)⟫_ℝ ^ 2) * ‖𝓕 fS ξ‖ ^ 2) := by
    have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ (2 * j) * ‖𝓕 fS ξ‖ ^ 2) :=
      (𝓕 fS).integrable_norm_pow_mul_norm_sq (2 * j)
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun ξ ↦ ?_)
    have hnn : 0 ≤ (∏ l : Fin j, ⟪ξ, EuclideanSpace.single (r l) (1 : ℝ)⟫_ℝ ^ 2) * ‖𝓕 fS ξ‖ ^ 2 :=
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hle : (∏ l : Fin j, ⟪ξ, EuclideanSpace.single (r l) (1 : ℝ)⟫_ℝ ^ 2) ≤
        ∏ _l : Fin j, ‖ξ‖ ^ 2 := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun l _ ↦ ?_
      have hnorm : ‖EuclideanSpace.single (r l) (1 : ℝ)‖ = 1 :=
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 (r l)
      have habs : |⟪ξ, EuclideanSpace.single (r l) (1 : ℝ)⟫_ℝ| ≤ ‖ξ‖ := by
        simpa [hnorm] using abs_real_inner_le_norm ξ (EuclideanSpace.single (r l) (1 : ℝ))
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa [Finset.prod_const, ← pow_mul] using hle
  rw [← integral_finsetSum _ fun r _ ↦ hint r]
  congr 1 with ξ
  rw [← Finset.sum_mul, sum_prod_sq_inner_single j ξ]

private lemma one_add_norm_pow_le (m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (1 + r ^ (2 * m)) := by
  by_cases h1 : r ≤ 1
  · have : (1 + r) ^ (2 * m) ≤ 2 ^ (2 * m) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (2 * m)
    nlinarith [pow_nonneg hr (2 * m), pow_pos (by norm_num : (0 : ℝ) < 2) (2 * m)]
  · push Not at h1
    have : (1 + r) ^ (2 * m) ≤ (2 * r) ^ (2 * m) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (2 * m)
    rw [mul_pow] at this
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (2 * m)]

private lemma integrable_one_add_norm_pow_mul_norm_sq
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (m : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ‖) ^ (2 * m) * ‖φ ξ‖ ^ 2) := by
  have h0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) * ‖φ ξ‖ ^ 2) := by
    simpa using φ.integrable_norm_pow_mul_norm_sq (μ := volume) 0
  have hm : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ (2 * m) * ‖φ ξ‖ ^ 2) :=
    φ.integrable_norm_pow_mul_norm_sq (μ := volume) (2 * m)
  refine ((h0.add hm).const_mul ((2 : ℝ) ^ (2 * m))).mono' (by fun_prop)
    (Eventually.of_forall fun ξ ↦ ?_)
  have hnn : 0 ≤ (1 + ‖ξ‖) ^ (2 * m) * ‖φ ξ‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hnn]
  simp only [Pi.add_apply, one_mul]
  have hmul := mul_le_mul_of_nonneg_right (one_add_norm_pow_le m ‖ξ‖ (norm_nonneg ξ))
    (sq_nonneg ‖φ ξ‖)
  linarith

private lemma eLpNorm_two_toReal_sq_eq_integral {G : Type*} [NormedAddCommGroup G]
    {h : EuclideanSpace ℝ (Fin d) → G} (hc : Continuous h) (hsupp : HasCompactSupport h) :
    ((eLpNorm h 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toReal) ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖h x‖ ^ 2 := by
  have hm : MemLp h 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hc.memLp_of_hasCompactSupport hsupp
  rw [← Lp.norm_toLp h hm, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma norm_sq_wkp_ofTestFunctionₗ_eq_sum {U : Opens (EuclideanSpace ℝ (Fin d))}
    (m : ℕ) (u : 𝓓(U, ℝ)) :
    ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (Omega := U) (p := 2) m u‖ ^ 2 =
      ∑ j ∈ Finset.range (m + 1),
        ∫ x : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
  induction m with
  | zero =>
    rw [Finset.sum_range_one]
    have hval : ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (Omega := U) (p := 2) 0 u‖ =
        (eLpNorm (u : EuclideanSpace ℝ (Fin d) → ℝ) 2 volume).toReal := by
      rw [← Wkp.value_zero (Wkp.ofTestFunctionₗ 0 u), ← toReal_eNorm,
        Wkp.enorm_value_ofTestFunctionₗ]
    rw [hval, eLpNorm_two_toReal_sq_eq_integral u.continuous u.hasCompactSupport]
    congr 1 with x
    rw [norm_iteratedFDeriv_zero]
  | succ m ih =>
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq,
      Wkp.lowerOrder_ofTestFunctionₗ, ih]
    rw [Finset.sum_range_succ (n := m + 1)]
    congr 1
    have hgrad : ‖Wkp.iteratedGradient m
        (Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) (m + 1) u)‖ =
        (eLpNorm (iteratedFDeriv ℝ (m + 1) (u : EuclideanSpace ℝ (Fin d) → ℝ))
          2 volume).toReal := by
      rw [← toReal_eNorm, Wkp.enorm_iteratedGradient_ofTestFunctionₗ]
    rw [hgrad]
    exact eLpNorm_two_toReal_sq_eq_integral
      (u.contDiff.continuous_iteratedFDeriv (by simp))
      (u.hasCompactSupport.iteratedFDeriv (m + 1))

private lemma integrable_iteratedFDeriv_norm_sq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (j : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ j f x‖ ^ 2) := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ j f x‖ ^ 2) :=
    ((hf.continuous_iteratedFDeriv (by simp)).norm).pow 2
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hf_supp.iteratedFDeriv (𝕜 := ℝ) j)
      fun x hx ↦ ?_)
  by_contra h0
  have hzero : iteratedFDeriv ℝ j f x = 0 := image_eq_zero_of_notMem_tsupport h0
  exact hx (by simp [hzero])

private lemma integrable_iteratedFDeriv_apply_norm_sq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (j : ℕ)
    (v : Fin j → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ j f x v‖ ^ 2) := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ j f x v‖ ^ 2) :=
    (((hf.continuous_iteratedFDeriv (by simp)).eval_const v).norm).pow 2
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hf_supp.iteratedFDeriv (𝕜 := ℝ) j)
      fun x hx ↦ ?_)
  by_contra h0
  have hzero : iteratedFDeriv ℝ j f x = 0 := image_eq_zero_of_notMem_tsupport h0
  exact hx (by simp [hzero])

/-- Upper Plancherel--Sobolev bound: the squared `W^{m,2}` norm of a test function is controlled
by its `(1 + ‖ξ‖)^{2m}`-weighted Fourier `L²` norm. -/
theorem wkp_norm_sq_le_fourier_weight {U : Opens (EuclideanSpace ℝ (Fin d))}
    (m : ℕ) (u : 𝓓(U, ℝ)) :
    ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (Omega := U) (p := 2) m u‖ ^ 2 ≤
      (∑ j ∈ Finset.range (m + 1), (d : ℝ) ^ j * (2 * π) ^ (2 * j)) *
        ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖) ^ (2 * m) *
          ‖𝓕 (toSchwartzC u.contDiff u.hasCompactSupport) ξ‖ ^ 2 := by
  let uS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := toSchwartzC u.contDiff u.hasCompactSupport
  rw [norm_sq_wkp_ofTestFunctionₗ_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 ≤
        (d : ℝ) ^ j * ∑ r : Fin j → Fin d,
          ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x
            (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))‖ ^ 2 := by
    have h1 := (iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x).norm_le_sum_single
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun r : Fin j → Fin d ↦
        ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x
          (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))‖)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hcs
    exact h2.trans hcs
  have hintL := integrable_iteratedFDeriv_norm_sq u.contDiff u.hasCompactSupport j
  have hintR (r : Fin j → Fin d) := integrable_iteratedFDeriv_apply_norm_sq
    u.contDiff u.hasCompactSupport j (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))
  have hstep1 : (∫ x : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2) ≤
      (d : ℝ) ^ j * ∑ r : Fin j → Fin d,
        ∫ x : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x
            (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))‖ ^ 2 := by
    rw [← integral_finsetSum _ fun r _ ↦ hintR r, ← integral_const_mul]
    exact integral_mono hintL
      ((integrable_finsetSum _ fun r _ ↦ hintR r).const_mul _) hpt
  rw [integral_sum_coordDeriv_sq_eq u.contDiff u.hasCompactSupport j, ← mul_assoc] at hstep1
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine integral_mono ((𝓕 uS).integrable_norm_pow_mul_norm_sq (2 * j))
    (integrable_one_add_norm_pow_mul_norm_sq (𝓕 uS) m) fun ξ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc ‖ξ‖ ^ (2 * j) ≤ (1 + ‖ξ‖) ^ (2 * j) :=
        pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) (2 * j)
    _ ≤ (1 + ‖ξ‖) ^ (2 * m) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) (by omega)

/-- Lower Plancherel--Sobolev bound: the `(1 + ‖ξ‖)^{2m}`-weighted Fourier `L²` norm of a test
function is controlled by its squared `W^{m,2}` norm. -/
theorem fourier_weight_le_wkp_norm_sq {U : Opens (EuclideanSpace ℝ (Fin d))}
    (m : ℕ) (u : 𝓓(U, ℝ)) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖) ^ (2 * m) *
        ‖𝓕 (toSchwartzC u.contDiff u.hasCompactSupport) ξ‖ ^ 2 ≤
      (2 : ℝ) ^ (2 * m) * (1 + (d : ℝ) ^ m / (2 * π) ^ (2 * m)) *
        ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          (Omega := U) (p := 2) m u‖ ^ 2 := by
  let uS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := toSchwartzC u.contDiff u.hasCompactSupport
  have hpiece (j : ℕ) (hjm : j ≤ m) :
      ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ (2 * j) * ‖𝓕 uS ξ‖ ^ 2 ≤
        ((d : ℝ) ^ j / (2 * π) ^ (2 * j)) *
          ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) m u‖ ^ 2 := by
    have hpos : 0 < (2 * π) ^ (2 * j) := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm _ ((2 * π) ^ (2 * j)),
      ← integral_sum_coordDeriv_sq_eq u.contDiff u.hasCompactSupport j]
    have hsum_le : (∑ r : Fin j → Fin d,
        ∫ x : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x
            (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))‖ ^ 2) ≤
        (d : ℝ) ^ j * ∫ x : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
      have hterm (r : Fin j → Fin d) :
          (∫ x : EuclideanSpace ℝ (Fin d),
            ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x
              (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))‖ ^ 2) ≤
            ∫ x : EuclideanSpace ℝ (Fin d),
              ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
        refine integral_mono
          (integrable_iteratedFDeriv_apply_norm_sq u.contDiff u.hasCompactSupport j _)
          (integrable_iteratedFDeriv_norm_sq u.contDiff u.hasCompactSupport j) fun x ↦ ?_
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine ((iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x).le_opNorm _).trans_eq ?_
        have h1 (l : Fin j) : ‖EuclideanSpace.single (r l) (1 : ℝ)‖ = 1 :=
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 (r l)
        simp [h1]
      calc ∑ r : Fin j → Fin d,
              ∫ x : EuclideanSpace ℝ (Fin d),
                ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x
                  (fun l ↦ EuclideanSpace.single (r l) (1 : ℝ))‖ ^ 2
          ≤ ∑ _r : Fin j → Fin d, ∫ x : EuclideanSpace ℝ (Fin d),
                ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ hterm r
        _ = (d : ℝ) ^ j * ∫ x : EuclideanSpace ℝ (Fin d),
                ‖iteratedFDeriv ℝ j (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
            simp [Finset.sum_const, Fintype.card_fin]
    refine hsum_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [norm_sq_wkp_ofTestFunctionₗ_eq_sum]
    exact Finset.single_le_sum
      (f := fun i ↦ ∫ x : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ i (u : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
  have h0 := hpiece 0 (Nat.zero_le m)
  simp only [mul_zero, pow_zero, one_mul, div_one] at h0
  have hm := hpiece m le_rfl
  have hint0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖𝓕 uS ξ‖ ^ 2) :=
    ((𝓕 uS).integrable_norm_pow_mul_norm_sq (μ := volume) 0).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have hintm : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ (2 * m) * ‖𝓕 uS ξ‖ ^ 2) :=
    (𝓕 uS).integrable_norm_pow_mul_norm_sq (μ := volume) (2 * m)
  have hdom : (∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖) ^ (2 * m) * ‖𝓕 uS ξ‖ ^ 2) ≤
      (2 : ℝ) ^ (2 * m) * ((∫ ξ : EuclideanSpace ℝ (Fin d), ‖𝓕 uS ξ‖ ^ 2) +
        ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ (2 * m) * ‖𝓕 uS ξ‖ ^ 2) := by
    rw [← integral_add hint0 hintm, ← integral_const_mul]
    refine integral_mono (integrable_one_add_norm_pow_mul_norm_sq (𝓕 uS) m)
      ((hint0.add hintm).const_mul _) fun ξ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_right (one_add_norm_pow_le m ‖ξ‖ (norm_nonneg ξ))
      (sq_nonneg ‖𝓕 uS ξ‖)
    linarith
  calc ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖) ^ (2 * m) * ‖𝓕 uS ξ‖ ^ 2
      ≤ (2 : ℝ) ^ (2 * m) * ((∫ ξ : EuclideanSpace ℝ (Fin d), ‖𝓕 uS ξ‖ ^ 2) +
          ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ (2 * m) * ‖𝓕 uS ξ‖ ^ 2) := hdom
    _ ≤ (2 : ℝ) ^ (2 * m) *
          (‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
              (Omega := U) (p := 2) m u‖ ^ 2 +
            (d : ℝ) ^ m / (2 * π) ^ (2 * m) *
              ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
                (Omega := U) (p := 2) m u‖ ^ 2) := by
        gcongr
    _ = (2 : ℝ) ^ (2 * m) * (1 + (d : ℝ) ^ m / (2 * π) ^ (2 * m)) *
          ‖Wkp.ofTestFunctionₗ (mu := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            (Omega := U) (p := 2) m u‖ ^ 2 := by
        ring

private lemma fourier_bogovskiiT (hd : 0 < d) {ϕ f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ : ContDiff ℝ ∞ ϕ) (hϕ_supp : HasCompactSupport ϕ)
    (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (toSchwartzC (contDiff_bogovskiiT hϕ.continuous hϕ_supp hf)
        (HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hf_supp hϕ_supp)
          (support_bogovskiiT_subset ϕ f))) ξ =
      ∫ s in (0 : ℝ)..1, (((1 + s)⁻¹ : ℝ) : ℂ) *
        𝓕 (toSchwartzC hϕ hϕ_supp) ((s / (1 + s)) • ξ) *
        𝓕 (toSchwartzC hf hf_supp) ((1 + s)⁻¹ • ξ) := by
  let J : Set (EuclideanSpace ℝ (Fin d)) := segJoin (tsupport f) (tsupport ϕ)
  have hJ : IsCompact J := isCompact_segJoin hf_supp hϕ_supp
  let K : Set (EuclideanSpace ℝ (Fin d)) := tsupport ϕ
  have hK : IsCompact K := hϕ_supp
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  have hcoe : (fun x : EuclideanSpace ℝ (Fin d) ↦
      𝐞 (-⟪x, ξ⟫_ℝ) •
        (toSchwartzC (contDiff_bogovskiiT hϕ.continuous hϕ_supp hf)
          (HasCompactSupport.of_support_subset_isCompact hJ
            (support_bogovskiiT_subset ϕ f)) x : ℂ)) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (bogovskiiT ϕ f x : ℂ) := by
    funext x; rw [toSchwartzC_apply]
  rw [hcoe]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) (fun x hx ↦ by
    have h0 : bogovskiiT ϕ f x = 0 := by
      by_contra hne; exact hx (support_bogovskiiT_subset ϕ f hne)
    simp [h0])]
  have hinner_C (x : EuclideanSpace ℝ (Fin d)) :
      𝐞 (-⟪x, ξ⟫_ℝ) • (bogovskiiT ϕ f x : ℂ) =
        ∫ s in Ioc (0 : ℝ) 1,
          ∫ z in K, 𝐞 (-⟪x, ξ⟫_ℝ) •
            ((((1 + s) ^ (d - 1) * (ϕ z * f ((1 + s) • x - s • z))) : ℝ) : ℂ) := by
    rw [bogovskiiT_apply, intervalIntegral.integral_of_le zero_le_one]
    have hT_cont := continuous_bogovskiiT_slice hϕ.continuous hϕ_supp hf.continuous x
    change 𝐞 (-⟪x, ξ⟫_ℝ) • Complex.ofRealCLM (∫ s in Ioc (0 : ℝ) 1, _) = _
    rw [← Complex.ofRealCLM.integral_comp_comm (hT_cont.continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)]
    simp only [Circle.smul_def, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1 with s
    have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ϕ z * f ((1 + s) • x - s • z)) :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) (hϕ_supp.mul_right)
    rw [← integral_const_mul, ← Complex.ofRealCLM.integral_comp_comm (hint_z.const_mul _),
      ← integral_const_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz])]
    congr 1 with z
  simp_rw [hinner_C]
  let G : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun p ↦
    𝐞 (-⟪p.1, ξ⟫_ℝ) •
      ((((1 + p.2.1) ^ (d - 1) * (ϕ p.2.2 * f ((1 + p.2.1) • p.1 - p.2.1 • p.2.2))) : ℝ) : ℂ)
  have hG_cont : Continuous G := by
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
        𝐞 (-⟪p.1, ξ⟫_ℝ)) := by fun_prop
    have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ × EuclideanSpace ℝ (Fin d) ↦
        (((1 + p.2.1) ^ (d - 1) *
          (ϕ p.2.2 * f ((1 + p.2.1) • p.1 - p.2.1 • p.2.2))) : ℝ)) := by fun_prop
    exact hc1.smul (Complex.continuous_ofReal.comp hc2)
  have hswap1 :
      (∫ x in J, ∫ s in Ioc (0 : ℝ) 1, ∫ z in K, G (x, s, z)) =
        ∫ s in Ioc (0 : ℝ) 1, ∫ x in J, ∫ z in K, G (x, s, z) := by
    have hint_xs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ∫ z in K, G (p.1, p.2, z))
        ((volume.restrict J).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      have hG_int' : Integrable
          (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
            G (p.1.1, p.1.2, p.2))
          (((volume.restrict J).prod (volume.restrict (Ioc (0 : ℝ) 1))).prod
            (volume.restrict K)) := by
        rw [Measure.prod_restrict, Measure.prod_restrict,
          ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
        have hcont' : Continuous
            (fun p : (EuclideanSpace ℝ (Fin d) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
              G (p.1.1, p.1.2, p.2)) := hG_cont.comp (by fun_prop)
        exact (hcont'.continuousOn.integrableOn_compact
          ((hJ.prod isCompact_Icc).prod hK)).mono_set
          (Set.prod_mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self) Subset.rfl)
      exact hG_int'.integral_prod_left
    exact integral_integral_swap hint_xs
  rw [hswap1, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have h1s : 0 < 1 + s := by linarith [hs.1]
  have hint_xz : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ G (p.1, s, p.2))
      ((volume.restrict J).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hc : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ G (p.1, s, p.2)) :=
      hG_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    exact hc.continuousOn.integrableOn_compact (hJ.prod hK)
  rw [integral_integral_swap hint_xz]
  have hinner_x (z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ K) :
      (∫ x in J, G (x, s, z)) =
        (((1 + s)⁻¹ : ℝ) : ℂ) * (𝐞 (-⟪z, (s / (1 + s)) • ξ⟫_ℝ) • (ϕ z : ℂ)) *
          𝓕 (toSchwartzC hf hf_supp) ((1 + s)⁻¹ • ξ) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      have hf0 : f ((1 + s) • x - s • z) = 0 := by
        by_contra hne
        exact hx (mem_segJoin_of_affine hs (subset_tsupport f hne) hz)
      simp [G, hf0])]
    have hfactor : (fun x : EuclideanSpace ℝ (Fin d) ↦ G (x, s, z)) =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          (((1 + s) ^ (d - 1) : ℝ) : ℂ) * (ϕ z : ℂ) *
            (𝐞 (-⟪x, ξ⟫_ℝ) • (f ((1 + s) • x - s • z) : ℂ)) := by
      funext x
      simp only [G, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]
      ring
    rw [hfactor, integral_const_mul]
    rw [← integral_add_right_eq_self
      (fun x : EuclideanSpace ℝ (Fin d) ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (f ((1 + s) • x - s • z) : ℂ))
      ((s / (1 + s)) • z)]
    have hshift : (fun x : EuclideanSpace ℝ (Fin d) ↦
        𝐞 (-⟪x + (s / (1 + s)) • z, ξ⟫_ℝ) •
          (f ((1 + s) • (x + (s / (1 + s)) • z) - s • z) : ℂ)) =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          (𝐞 (-⟪z, (s / (1 + s)) • ξ⟫_ℝ) : ℂ) *
            (𝐞 (-⟪x, ξ⟫_ℝ) • (f ((1 + s) • x) : ℂ)) := by
      funext x
      have harg : (1 + s) • (x + (s / (1 + s)) • z) - s • z = (1 + s) • x := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ h1s.ne', add_sub_cancel_right]
      have hchar : 𝐞 (-⟪x + (s / (1 + s)) • z, ξ⟫_ℝ) =
          𝐞 (-⟪z, (s / (1 + s)) • ξ⟫_ℝ) * 𝐞 (-⟪x, ξ⟫_ℝ) := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_right,
          show -(⟪x, ξ⟫_ℝ + (s / (1 + s)) * ⟪z, ξ⟫_ℝ) =
            -((s / (1 + s)) * ⟪z, ξ⟫_ℝ) + (-⟪x, ξ⟫_ℝ) by ring,
          AddChar.map_add_eq_mul]
      rw [harg, hchar, mul_smul, Circle.smul_def, smul_eq_mul]
    rw [hshift, integral_const_mul]
    have hfour_dil :
        (∫ x : EuclideanSpace ℝ (Fin d), 𝐞 (-⟪x, ξ⟫_ℝ) • (f ((1 + s) • x) : ℂ)) =
          (((1 + s) ^ d)⁻¹ : ℝ) • 𝓕 (toSchwartzC hf hf_supp) ((1 + s)⁻¹ • ξ) := by
      change 𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (f ((1 + s) • x) : ℂ)) ξ = _
      rw [TauCeti.fourier_comp_smul (fun x : EuclideanSpace ℝ (Fin d) ↦ (f x : ℂ)) (1 + s) ξ,
        finrank_euclideanSpace_fin, abs_of_pos (pow_pos h1s d)]
      congr 1
    rw [hfour_dil]
    have hpow_cancel : ((1 + s) ^ (d - 1) : ℝ) * ((1 + s) ^ d)⁻¹ = (1 + s)⁻¹ := by
      have : (1 + s) ^ d = (1 + s) ^ (d - 1) * (1 + s) := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h1s.ne'), one_mul]
    simp only [Complex.real_smul, Circle.smul_def, smul_eq_mul]
    calc (((1 + s) ^ (d - 1) : ℝ) : ℂ) * (ϕ z : ℂ) *
          ((𝐞 (-⟪z, (s / (1 + s)) • ξ⟫_ℝ) : ℂ) *
            (((((1 + s) ^ d)⁻¹ : ℝ) : ℂ) * 𝓕 (toSchwartzC hf hf_supp) ((1 + s)⁻¹ • ξ)))
        = ((((1 + s) ^ (d - 1) * ((1 + s) ^ d)⁻¹ : ℝ) : ℂ)) *
            ((𝐞 (-⟪z, (s / (1 + s)) • ξ⟫_ℝ) : ℂ) * (ϕ z : ℂ)) *
            𝓕 (toSchwartzC hf hf_supp) ((1 + s)⁻¹ • ξ) := by push_cast; ring
      _ = (((1 + s)⁻¹ : ℝ) : ℂ) *
            ((𝐞 (-⟪z, (s / (1 + s)) • ξ⟫_ℝ) : ℂ) * (ϕ z : ℂ)) *
            𝓕 (toSchwartzC hf hf_supp) ((1 + s)⁻¹ • ξ) := by rw [hpow_cancel]
  rw [setIntegral_congr_fun hK.measurableSet hinner_x]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
    simp [image_eq_zero_of_notMem_tsupport hz])]
  rw [integral_mul_const, integral_const_mul]
  congr 2

private lemma continuousOn_bogovskiiWeight (r : ℝ) (hr : 0 ≤ r) :
    ContinuousOn (fun s : ℝ ↦ (1 + r) / (1 + s / 2 * r) ^ 2) (Icc 0 1) :=
  continuousOn_const.div
    ((continuousOn_const.add ((continuousOn_id.div_const 2).mul continuousOn_const)).pow 2)
    fun s hs ↦ (pow_pos (by have : 0 ≤ s := hs.1; positivity) 2).ne'

private lemma integral_weight_le_two (r : ℝ) (hr : 0 ≤ r) :
    ∫ s in (0 : ℝ)..1, (1 + r) / (1 + s / 2 * r) ^ 2 ≤ 2 := by
  have hden (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 + s / 2 * r := by
    have : 0 ≤ s := hs.1; positivity
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t / (1 + t / 2 * r)) (1 / (1 + s / 2 * r) ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + t / 2 * r) (r / 2) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
      exact ((h1.mul_const r).const_add 1).congr_deriv (by ring)
    have hq := (hasDerivAt_id s).div hd (hden s hs).ne'
    refine hq.congr_deriv ?_
    simp only [id_eq]
    ring
  have hcont : ContinuousOn (fun s : ℝ ↦ 1 / (1 + s / 2 * r) ^ 2) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div
      ((continuousOn_const.add ((continuousOn_id.div_const 2).mul continuousOn_const)).pow 2)
      fun s hs ↦ (pow_pos (hden s hs) 2).ne'
  have hint : ∫ s in (0 : ℝ)..1, (1 + r) / (1 + s / 2 * r) ^ 2 = (1 + r) / (1 + r / 2) := by
    have heq : (fun s : ℝ ↦ (1 + r) / (1 + s / 2 * r) ^ 2) =
        fun s ↦ (1 + r) * (1 / (1 + s / 2 * r) ^ 2) := by
      funext s; ring
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    ring
  rw [hint, div_le_iff₀ (by linarith)]
  linarith

private lemma intervalIntegral_mul_sq_le {w h : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc 0 1)) (hh_cont : ContinuousOn h (Icc 0 1))
    (hw_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ w s) :
    (∫ s in (0 : ℝ)..1, w s * h s) ^ 2 ≤
      (∫ s in (0 : ℝ)..1, w s) * (∫ s in (0 : ℝ)..1, w s * h s ^ 2) := by
  have hw_int : IntervalIntegrable w volume 0 1 :=
    (hw_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hwh_int : IntervalIntegrable (fun s ↦ w s * h s) volume 0 1 :=
    ((hw_cont.mul hh_cont).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hwh2_int : IntervalIntegrable (fun s ↦ w s * h s ^ 2) volume 0 1 :=
    ((hw_cont.mul (hh_cont.pow 2)).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  set A := ∫ s in (0 : ℝ)..1, w s
  set B := ∫ s in (0 : ℝ)..1, w s * h s
  set C := ∫ s in (0 : ℝ)..1, w s * h s ^ 2
  have hquad (t : ℝ) : 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, w s * (h s - t) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        mul_nonneg (hw_nn s hs) (sq_nonneg _)
    have hexp : (fun s ↦ w s * (h s - t) ^ 2) =
        fun s ↦ (t ^ 2 * w s - (2 * t) * (w s * h s)) + w s * h s ^ 2 := by
      funext s; ring
    rw [hexp, intervalIntegral.integral_add
      ((hw_int.const_mul _).sub (hwh_int.const_mul _)) hwh2_int,
      intervalIntegral.integral_sub (hw_int.const_mul _) (hwh_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    linarith
  by_cases hA : A = 0
  · have hB0 : B = 0 := by
      by_contra hB
      have hq := hquad ((C + 1) / (2 * B))
      rw [hA, zero_mul, zero_sub] at hq
      have hcancel : 2 * B * ((C + 1) / (2 * B)) = C + 1 :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hB)
      linarith
    rw [hB0, hA]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne
      (intervalIntegral.integral_nonneg zero_le_one hw_nn) (Ne.symm hA)
    have hq := hquad (B / A)
    have hsimp : A * (B / A) ^ 2 - 2 * B * (B / A) + C = C - B ^ 2 / A := by
      field_simp [hA]; ring
    rw [hsimp, sub_nonneg, div_le_iff₀ hA_pos] at hq
    linarith

/-- Key `H^k → H^{k+1}` weighted Fourier estimate for the scalar Bogovskii operator `bogovskiiT`. -/
theorem fourier_estimate_bogovskiiT (hd : 0 < d) {ϕ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hϕ : ContDiff ℝ ∞ ϕ) (hϕ_supp : HasCompactSupport ϕ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f),
        ∫ ξ : EuclideanSpace ℝ (Fin d), (1 + ‖ξ‖) ^ (2 * (k + 1)) *
            ‖𝓕 (toSchwartzC (contDiff_bogovskiiT hϕ.continuous hϕ_supp hf)
              (HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hf_supp hϕ_supp)
                (support_bogovskiiT_subset ϕ f))) ξ‖ ^ 2 ≤
          C * ∫ ζ : EuclideanSpace ℝ (Fin d), (1 + ‖ζ‖) ^ (2 * k) *
            ‖𝓕 (toSchwartzC hf hf_supp) ζ‖ ^ 2 := by
  let ϕS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := toSchwartzC hϕ hϕ_supp
  obtain ⟨C₀, hC₀⟩ := (𝓕 ϕS).decay' 0 0
  obtain ⟨C₂, hC₂⟩ := (𝓕 ϕS).decay' 2 0
  let M : ℝ := 2 * (max C₀ 0 + max C₂ 0)
  have hM_nn : 0 ≤ M := by positivity
  have hϕ_decay (η : EuclideanSpace ℝ (Fin d)) : (1 + ‖η‖) ^ 2 * ‖𝓕 ϕS η‖ ≤ M := by
    have h0 : ‖𝓕 ϕS η‖ ≤ max C₀ 0 := by
      have := hC₀ η; simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have h2 : ‖η‖ ^ 2 * ‖𝓕 ϕS η‖ ≤ max C₂ 0 := by
      have := hC₂ η; simp only [norm_iteratedFDeriv_zero] at this
      exact this.trans (le_max_left _ _)
    have hsq : (1 + ‖η‖) ^ 2 ≤ 2 * (1 + ‖η‖ ^ 2) := by nlinarith [sq_nonneg (1 - ‖η‖)]
    calc (1 + ‖η‖) ^ 2 * ‖𝓕 ϕS η‖
        ≤ 2 * (1 + ‖η‖ ^ 2) * ‖𝓕 ϕS η‖ := mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
      _ = 2 * (‖𝓕 ϕS η‖ + ‖η‖ ^ 2 * ‖𝓕 ϕS η‖) := by ring
      _ ≤ 2 * (max C₀ 0 + max C₂ 0) := by linarith
  refine ⟨(2 : ℝ) ^ (2 * k + d + 3) * M ^ 2, by positivity, fun {f} hf hf_supp ↦ ?_⟩
  let fS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := toSchwartzC hf hf_supp
  let TS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    toSchwartzC (contDiff_bogovskiiT hϕ.continuous hϕ_supp hf)
      (HasCompactSupport.of_support_subset_isCompact (isCompact_segJoin hf_supp hϕ_supp)
        (support_bogovskiiT_subset ϕ f))
  let w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun ξ s ↦ (1 + ‖ξ‖) / (1 + s / 2 * ‖ξ‖) ^ 2
  have hw_nn (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ w ξ s := by
    dsimp only [w]; positivity
  have hw_cont (ξ : EuclideanSpace ℝ (Fin d)) : ContinuousOn (w ξ) (Icc 0 1) :=
    continuousOn_bogovskiiWeight ‖ξ‖ (norm_nonneg ξ)
  have hw_int (ξ : EuclideanSpace ℝ (Fin d)) : ∫ s in (0 : ℝ)..1, w ξ s ≤ 2 :=
    integral_weight_le_two ‖ξ‖ (norm_nonneg ξ)
  have hc_inv : ContinuousOn (fun s : ℝ ↦ (1 + s)⁻¹) (Icc 0 1) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun s hs ↦
      (by linarith [hs.1] : (0 : ℝ) < 1 + s).ne'
  have hpt (ξ : EuclideanSpace ℝ (Fin d)) :
      (1 + ‖ξ‖) ^ (2 * (k + 1)) * ‖𝓕 TS ξ‖ ^ 2 ≤
        2 * ((2 : ℝ) ^ k * M) ^ 2 *
          ∫ s in (0 : ℝ)..1, w ξ s *
            ((1 + ‖(1 + s)⁻¹ • ξ‖) ^ (2 * k) * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖ ^ 2) := by
    let h : ℝ → ℝ := fun s ↦ (1 + ‖(1 + s)⁻¹ • ξ‖) ^ k * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖
    have hc_h : ContinuousOn h (Icc 0 1) :=
      ((continuousOn_const.add (hc_inv.smul continuousOn_const).norm).pow k).mul
        ((𝓕 fS).continuous.comp_continuousOn (hc_inv.smul continuousOn_const)).norm
    have hnorm_le : (1 + ‖ξ‖) ^ (k + 1) * ‖𝓕 TS ξ‖ ≤
        ((2 : ℝ) ^ k * M) * ∫ s in (0 : ℝ)..1, w ξ s * h s := by
      rw [fourier_bogovskiiT hd hϕ hϕ_supp hf hf_supp ξ, ← intervalIntegral.integral_const_mul]
      have hnorm_int : ‖∫ s in (0 : ℝ)..1, (((1 + s)⁻¹ : ℝ) : ℂ) *
            𝓕 ϕS ((s / (1 + s)) • ξ) * 𝓕 fS ((1 + s)⁻¹ • ξ)‖ ≤
          ∫ s in (0 : ℝ)..1, ‖(((1 + s)⁻¹ : ℝ) : ℂ) *
            𝓕 ϕS ((s / (1 + s)) • ξ) * 𝓕 fS ((1 + s)⁻¹ • ξ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      have h1 : (1 + ‖ξ‖) ^ (k + 1) * ‖∫ s in (0 : ℝ)..1, (((1 + s)⁻¹ : ℝ) : ℂ) *
            𝓕 ϕS ((s / (1 + s)) • ξ) * 𝓕 fS ((1 + s)⁻¹ • ξ)‖ ≤
          ∫ s in (0 : ℝ)..1, (1 + ‖ξ‖) ^ (k + 1) *
            ‖(((1 + s)⁻¹ : ℝ) : ℂ) * 𝓕 ϕS ((s / (1 + s)) • ξ) * 𝓕 fS ((1 + s)⁻¹ • ξ)‖ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      refine h1.trans (intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun s hs ↦ ?_)
      · have hc_div : ContinuousOn (fun s : ℝ ↦ s / (1 + s)) (Icc 0 1) :=
          continuousOn_id.div (continuousOn_const.add continuousOn_id)
            fun s hs ↦ (by linarith [hs.1] : (0 : ℝ) < 1 + s).ne'
        have hc : ContinuousOn (fun s : ℝ ↦ (1 + ‖ξ‖) ^ (k + 1) *
            ‖(((1 + s)⁻¹ : ℝ) : ℂ) * 𝓕 ϕS ((s / (1 + s)) • ξ) * 𝓕 fS ((1 + s)⁻¹ • ξ)‖)
            (Icc 0 1) :=
          continuousOn_const.mul
            (((Complex.continuous_ofReal.comp_continuousOn hc_inv).mul
              ((𝓕 ϕS).continuous.comp_continuousOn (hc_div.smul continuousOn_const))).mul
              ((𝓕 fS).continuous.comp_continuousOn (hc_inv.smul continuousOn_const))).norm
        exact (hc.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      · exact ((continuousOn_const.mul ((hw_cont ξ).mul hc_h)).mono
          (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
      · have h1s_pos : 0 < 1 + s := by linarith [hs.1]
        have h1s_le2 : 1 + s ≤ 2 := by linarith [hs.2]
        have hinv_le1 : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hs.1])
        have hnorm_fac : ‖(((1 + s)⁻¹ : ℝ) : ℂ) * 𝓕 ϕS ((s / (1 + s)) • ξ) *
              𝓕 fS ((1 + s)⁻¹ • ξ)‖ ≤
            (M / (1 + s / 2 * ‖ξ‖) ^ 2) * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 h1s_pos.le)]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hs_half : s / 2 ≤ s / (1 + s) := by
            rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h1s_pos]; nlinarith [hs.1, hs.2]
          have hden_pos : 0 < 1 + s / 2 * ‖ξ‖ := by
            have : 0 ≤ s := hs.1; positivity
          have hden_le : 1 + s / 2 * ‖ξ‖ ≤ 1 + ‖(s / (1 + s)) • ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.1 h1s_pos.le)]
            gcongr
          have hϕ_bd : ‖𝓕 ϕS ((s / (1 + s)) • ξ)‖ ≤ M / (1 + s / 2 * ‖ξ‖) ^ 2 := by
            rw [le_div_iff₀ (pow_pos hden_pos 2), mul_comm]
            calc (1 + s / 2 * ‖ξ‖) ^ 2 * ‖𝓕 ϕS ((s / (1 + s)) • ξ)‖
                ≤ (1 + ‖(s / (1 + s)) • ξ‖) ^ 2 * ‖𝓕 ϕS ((s / (1 + s)) • ξ)‖ :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ hden_pos.le hden_le 2) (norm_nonneg _)
              _ ≤ M := hϕ_decay _
          calc (1 + s)⁻¹ * ‖𝓕 ϕS ((s / (1 + s)) • ξ)‖
              ≤ 1 * (M / (1 + s / 2 * ‖ξ‖) ^ 2) :=
                mul_le_mul hinv_le1 hϕ_bd (norm_nonneg _) zero_le_one
            _ = M / (1 + s / 2 * ‖ξ‖) ^ 2 := one_mul _
        have hpow_k : (1 + ‖ξ‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖(1 + s)⁻¹ • ξ‖) ^ k := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ k
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1s_pos.le)]
          have hmul : (1 + s) * ((1 + s)⁻¹ * ‖ξ‖) = ‖ξ‖ := by field_simp [h1s_pos.ne']
          nlinarith [mul_nonneg (inv_nonneg.2 h1s_pos.le) (norm_nonneg ξ)]
        calc (1 + ‖ξ‖) ^ (k + 1) *
              ‖(((1 + s)⁻¹ : ℝ) : ℂ) * 𝓕 ϕS ((s / (1 + s)) • ξ) * 𝓕 fS ((1 + s)⁻¹ • ξ)‖
            ≤ (1 + ‖ξ‖) ^ (k + 1) * ((M / (1 + s / 2 * ‖ξ‖) ^ 2) * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖) :=
              mul_le_mul_of_nonneg_left hnorm_fac (by positivity)
          _ = (1 + ‖ξ‖) ^ k * (M * w ξ s * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖) := by
              dsimp only [w]; rw [pow_succ]; ring
          _ ≤ ((2 : ℝ) ^ k * (1 + ‖(1 + s)⁻¹ • ξ‖) ^ k) *
                (M * w ξ s * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖) :=
              mul_le_mul_of_nonneg_right hpow_k
                (mul_nonneg (mul_nonneg hM_nn (hw_nn ξ s hs)) (norm_nonneg _))
          _ = ((2 : ℝ) ^ k * M) * (w ξ s * h s) := by dsimp only [h]; ring
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_le 2
    have hcs : (∫ s in (0 : ℝ)..1, w ξ s * h s) ^ 2 ≤
        2 * ∫ s in (0 : ℝ)..1, w ξ s * h s ^ 2 := by
      refine (intervalIntegral_mul_sq_le (hw_cont ξ) hc_h (hw_nn ξ)).trans ?_
      refine mul_le_mul_of_nonneg_right (hw_int ξ) ?_
      exact intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        mul_nonneg (hw_nn ξ s hs) (sq_nonneg _)
    have hsq_eq : ((1 + ‖ξ‖) ^ (k + 1) * ‖𝓕 TS ξ‖) ^ 2 =
        (1 + ‖ξ‖) ^ (2 * (k + 1)) * ‖𝓕 TS ξ‖ ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm (k + 1) 2]
    have hh_sq : (fun s : ℝ ↦ w ξ s * h s ^ 2) =
        fun s ↦ w ξ s * ((1 + ‖(1 + s)⁻¹ • ξ‖) ^ (2 * k) * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖ ^ 2) := by
      funext s; dsimp only [h]; rw [mul_pow, ← pow_mul, mul_comm k 2]
    rw [hsq_eq, mul_pow] at hsq
    rw [hh_sq] at hcs
    calc (1 + ‖ξ‖) ^ (2 * (k + 1)) * ‖𝓕 TS ξ‖ ^ 2
        ≤ ((2 : ℝ) ^ k * M) ^ 2 * (∫ s in (0 : ℝ)..1, w ξ s * h s) ^ 2 := hsq
      _ ≤ ((2 : ℝ) ^ k * M) ^ 2 * (2 * ∫ s in (0 : ℝ)..1, w ξ s *
            ((1 + ‖(1 + s)⁻¹ • ξ‖) ^ (2 * k) * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = 2 * ((2 : ℝ) ^ k * M) ^ 2 * ∫ s in (0 : ℝ)..1, w ξ s *
            ((1 + ‖(1 + s)⁻¹ • ξ‖) ^ (2 * k) * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖ ^ 2) := by ring
  let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hLHS_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖ξ‖) ^ (2 * (k + 1)) * ‖𝓕 TS ξ‖ ^ 2) :=
    integrable_one_add_norm_pow_mul_norm_sq (𝓕 TS) (k + 1)
  have hRHS_int : Integrable (fun ζ : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2) :=
    integrable_one_add_norm_pow_mul_norm_sq (𝓕 fS) k
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ by positivity))]
  rw [ofReal_integral_eq_lintegral_ofReal hLHS_int (Eventually.of_forall fun _ ↦ by positivity),
    ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hRHS_int (Eventually.of_forall fun _ ↦ by positivity)]
  let Φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞ := fun ξ s ↦
    ENNReal.ofReal (w ξ s * ((1 + ‖(1 + s)⁻¹ • ξ‖) ^ (2 * k) * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖ ^ 2))
  have hstep1 :
      (∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((1 + ‖ξ‖) ^ (2 * (k + 1)) * ‖𝓕 TS ξ‖ ^ 2)) ≤
        ENNReal.ofReal (2 * ((2 : ℝ) ^ k * M) ^ 2) *
          ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ∫⁻ s, Φ ξ s ∂μI := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ ↦ ?_
    have hpt_of := ENNReal.ofReal_le_ofReal (hpt ξ)
    conv_rhs at hpt_of => rw [ENNReal.ofReal_mul (by positivity)]
    rw [intervalIntegral.integral_of_le zero_le_one] at hpt_of
    refine hpt_of.trans ?_
    gcongr
    have hc_s : ContinuousOn (fun s : ℝ ↦ w ξ s *
        ((1 + ‖(1 + s)⁻¹ • ξ‖) ^ (2 * k) * ‖𝓕 fS ((1 + s)⁻¹ • ξ)‖ ^ 2)) (Icc 0 1) :=
      (hw_cont ξ).mul (((continuousOn_const.add (hc_inv.smul continuousOn_const).norm).pow
        (2 * k)).mul (((𝓕 fS).continuous.comp_continuousOn
        (hc_inv.smul continuousOn_const)).norm.pow 2))
    rw [ofReal_integral_eq_lintegral_ofReal (hc_s.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦ ?_)
    exact mul_nonneg (hw_nn ξ s ⟨hs.1.le, hs.2⟩) (by positivity)
  have hΦ_meas : AEMeasurable (Function.uncurry Φ) (volume.prod μI) := by
    have hcont_on : ContinuousOn (Function.uncurry Φ) (univ ×ˢ Icc (0 : ℝ) 1) := by
      have h1s_ne : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, p ∈ univ ×ˢ Icc (0 : ℝ) 1 →
          (1 + p.2) ≠ 0 := fun p hp ↦ (by linarith [hp.2.1] : (0 : ℝ) < 1 + p.2).ne'
      have hden_ne : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, p ∈ univ ×ˢ Icc (0 : ℝ) 1 →
          (1 + p.2 / 2 * ‖p.1‖) ^ 2 ≠ 0 :=
        fun p hp ↦ (pow_pos (by have : 0 ≤ p.2 := hp.2.1; positivity) 2).ne'
      have hc_inv2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (1 + p.2)⁻¹)
          (univ ×ˢ Icc (0 : ℝ) 1) :=
        (continuousOn_const.add continuousOn_snd).inv₀ h1s_ne
      have hc_w2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ w p.1 p.2)
          (univ ×ˢ Icc (0 : ℝ) 1) :=
        (continuousOn_const.add continuousOn_fst.norm).div
          ((continuousOn_const.add
            ((continuousOn_snd.div_const 2).mul continuousOn_fst.norm)).pow 2)
          hden_ne
      have hc_f : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (1 + ‖(1 + p.2)⁻¹ • p.1‖) ^ (2 * k) * ‖𝓕 fS ((1 + p.2)⁻¹ • p.1)‖ ^ 2)
          (univ ×ˢ Icc (0 : ℝ) 1) :=
        ((continuousOn_const.add (hc_inv2.smul continuousOn_fst).norm).pow (2 * k)).mul
          (((𝓕 fS).continuous.comp_continuousOn (hc_inv2.smul continuousOn_fst)).norm.pow 2)
      exact ENNReal.continuous_ofReal.comp_continuousOn (hc_w2.mul hc_f)
    have hprod_eq : (volume.prod μI : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) =
        (volume.prod volume).restrict (univ ×ˢ Ioc (0 : ℝ) 1) := by
      dsimp only [μI]
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod_eq]
    exact (hcont_on.mono (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)).aemeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc)
  have hswap1 : (∫⁻ ξ : EuclideanSpace ℝ (Fin d), ∫⁻ s, Φ ξ s ∂μI) =
      ∫⁻ s, ∫⁻ ξ : EuclideanSpace ℝ (Fin d), Φ ξ s ∂volume ∂μI :=
    lintegral_lintegral_swap hΦ_meas
  have hstep2 :
      (∫⁻ s, ∫⁻ ξ : EuclideanSpace ℝ (Fin d), Φ ξ s ∂volume ∂μI) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) *
          ∫⁻ s, ∫⁻ ζ : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (w ζ s * ((1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2)) ∂volume ∂μI := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    have h1s_pos : 0 < 1 + s := by linarith [hs.1]
    have h1s_le2 : 1 + s ≤ 2 := by linarith [hs.2]
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun ζ ↦
      ENNReal.ofReal (w ((1 + s) • ζ) s * ((1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2))
    have hΦ_eq (ξ : EuclideanSpace ℝ (Fin d)) : Φ ξ s = g ((1 + s)⁻¹ • ξ) := by
      dsimp only [Φ, g]
      rw [smul_inv_smul₀ h1s_pos.ne']
    simp_rw [hΦ_eq]
    rw [Measure.lintegral_comp_inv_smul volume g h1s_pos.ne', finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos h1s_pos d)]
    have hscale : ENNReal.ofReal ((1 + s) ^ d) * ∫⁻ ζ : EuclideanSpace ℝ (Fin d), g ζ ∂volume ≤
        ENNReal.ofReal ((2 : ℝ) ^ d) *
          ∫⁻ ζ : EuclideanSpace ℝ (Fin d), ENNReal.ofReal 2 *
            ENNReal.ofReal (w ζ s * ((1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2)) ∂volume := by
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h1s_pos.le h1s_le2 d))
        (lintegral_mono fun ζ ↦ ?_)
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      conv_rhs => rw [← mul_assoc]
      have hfac_nn : 0 ≤ (1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2 := by positivity
      refine mul_le_mul_of_nonneg_right ?_ hfac_nn
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg h1s_pos.le]
      have hnum : 1 + (1 + s) * ‖ζ‖ ≤ 2 * (1 + ‖ζ‖) := by nlinarith [norm_nonneg ζ]
      have hden_pos : 0 < 1 + s / 2 * ‖ζ‖ := by
        have : 0 ≤ s := hs.1.le; positivity
      have hden_le : 1 + s / 2 * ‖ζ‖ ≤ 1 + s / 2 * ((1 + s) * ‖ζ‖) := by
        have h1 : ‖ζ‖ ≤ (1 + s) * ‖ζ‖ := by nlinarith [hs.1, norm_nonneg ζ]
        have h2 : s / 2 * ‖ζ‖ ≤ s / 2 * ((1 + s) * ‖ζ‖) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hs.1])
        linarith
      calc (1 + (1 + s) * ‖ζ‖) / (1 + s / 2 * ((1 + s) * ‖ζ‖)) ^ 2
          ≤ (2 * (1 + ‖ζ‖)) / (1 + s / 2 * ‖ζ‖) ^ 2 :=
            div_le_div₀ (by positivity) hnum (pow_pos hden_pos 2)
              (pow_le_pow_left₀ hden_pos.le hden_le 2)
        _ = 2 * ((1 + ‖ζ‖) / (1 + s / 2 * ‖ζ‖) ^ 2) := by ring
    refine hscale.trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← pow_succ]
  have hΨ_meas : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (w p.2 p.1 * ((1 + ‖p.2‖) ^ (2 * k) * ‖𝓕 fS p.2‖ ^ 2)))
      (μI.prod volume) := by
    have hcont_on : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (w p.2 p.1 * ((1 + ‖p.2‖) ^ (2 * k) * ‖𝓕 fS p.2‖ ^ 2)))
        (Icc (0 : ℝ) 1 ×ˢ univ) := by
      have hden_ne : ∀ p : ℝ × EuclideanSpace ℝ (Fin d), p ∈ Icc (0 : ℝ) 1 ×ˢ univ →
          (1 + p.1 / 2 * ‖p.2‖) ^ 2 ≠ 0 :=
        fun p hp ↦ (pow_pos (by have : 0 ≤ p.1 := hp.1.1; positivity) 2).ne'
      have hc_w2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ w p.2 p.1)
          (Icc (0 : ℝ) 1 ×ˢ univ) :=
        (continuousOn_const.add continuousOn_snd.norm).div
          ((continuousOn_const.add
            ((continuousOn_fst.div_const 2).mul continuousOn_snd.norm)).pow 2)
          hden_ne
      have hc_f : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖p.2‖) ^ (2 * k) * ‖𝓕 fS p.2‖ ^ 2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
        ((continuousOn_const.add continuousOn_snd.norm).pow (2 * k)).mul
          (((𝓕 fS).continuous.comp_continuousOn continuousOn_snd).norm.pow 2)
      exact ENNReal.continuous_ofReal.comp_continuousOn (hc_w2.mul hc_f)
    have hprod_eq : (μI.prod volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) =
        (volume.prod volume).restrict (Ioc (0 : ℝ) 1 ×ˢ univ) := by
      dsimp only [μI]
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod_eq]
    exact (hcont_on.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)).aemeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hstep3 :
      (∫⁻ s, ∫⁻ ζ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (w ζ s * ((1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2)) ∂volume ∂μI) ≤
        ENNReal.ofReal 2 *
          ∫⁻ ζ : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal ((1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2) ∂volume := by
    rw [lintegral_lintegral_swap hΨ_meas, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ζ ↦ ?_
    have hfac (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) :
        ENNReal.ofReal (w ζ s * ((1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2)) =
          ENNReal.ofReal (w ζ s) * ENNReal.ofReal ((1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2) :=
      ENNReal.ofReal_mul (hw_nn ζ s ⟨hs.1.le, hs.2⟩)
    rw [setLIntegral_congr_fun measurableSet_Ioc hfac,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    gcongr
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hw_cont ζ).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs ↦
        hw_nn ζ s ⟨hs.1.le, hs.2⟩)), ← intervalIntegral.integral_of_le zero_le_one]
    exact ENNReal.ofReal_le_ofReal (hw_int ζ)
  calc ∫⁻ ξ : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal ((1 + ‖ξ‖) ^ (2 * (k + 1)) * ‖𝓕 TS ξ‖ ^ 2)
      ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ k * M) ^ 2) *
          ∫⁻ ξ : EuclideanSpace ℝ (Fin d), ∫⁻ s, Φ ξ s ∂μI := hstep1
    _ = ENNReal.ofReal (2 * ((2 : ℝ) ^ k * M) ^ 2) *
          ∫⁻ s, ∫⁻ ξ : EuclideanSpace ℝ (Fin d), Φ ξ s ∂volume ∂μI := by rw [hswap1]
    _ ≤ ENNReal.ofReal (2 * ((2 : ℝ) ^ k * M) ^ 2) *
          (ENNReal.ofReal ((2 : ℝ) ^ (d + 1)) *
            (ENNReal.ofReal 2 *
              ∫⁻ ζ : EuclideanSpace ℝ (Fin d),
                ENNReal.ofReal ((1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2) ∂volume)) := by
        gcongr
        exact hstep2.trans (by gcongr)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * k + d + 3) * M ^ 2) *
          ∫⁻ ζ : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal ((1 + ‖ζ‖) ^ (2 * k) * ‖𝓕 fS ζ‖ ^ 2) ∂volume := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have : (2 : ℝ) ^ (2 * k + d + 3) = 2 * ((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (d + 1) * 2 := by
          rw [← pow_mul, mul_comm k 2]; ring
        rw [mul_pow, this]; ring

end FourierEstimates

end TauCeti.PDE
