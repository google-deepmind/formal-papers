/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RealLineHelmholtz.Basic
public import PaperLib.Analysis.Sobolev.RealLineH2

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Wkp.Density

/-!
# Self-Adjointness and Exact `H²(ℝ)` Resolvent Inversion for `(1 - ∂ₓ²)⁻¹`

This file proves Fubini self-adjointness of `helmholtzConv1D` on `L¹×L¹`, `L^∞×L¹`, and
`L²×L²`, mass preservation `∫ G * f = ∫ f`, and the exact operator-level `H²(ℝ)` inversion
identities `helmholtzConv1DL 2 (u - u'') = u`, `helmholtzDerivConv1DL 2 (u - u'') = u'`, and the
converse resolvent characterization for every `f ∈ L²(ℝ)`.

## Main declarations

* `RealLineHelmholtz.integral_mul_helmholtzConv1D_eq`
* `RealLineHelmholtz.integral_mul_helmholtzConv1D_eq_of_integrable`
* `RealLineHelmholtz.integral_mul_helmholtzConv1D_eq_of_memLp_top`
* `RealLineHelmholtz.integral_mul_helmholtzConv1D_eq_of_memLp_two`
* `RealLineHelmholtz.integral_helmholtzConv1D`
* `RealLineHelmholtz.helmholtzConv1DL_h2_sub_secondDeriv`
* `RealLineHelmholtz.helmholtzDerivConv1DL_h2_sub_secondDeriv`
* `RealLineHelmholtz.helmholtzConv1D_h2_sub_secondDeriv_ae`
* `RealLineHelmholtz.helmholtzDerivConv1D_h2_sub_secondDeriv_ae`
* `RealLineHelmholtz.exists_h2_sub_secondDeriv_eq`

## References

* Christian Hong, *On local energy decay for solutions to the b-family of peakon equations*,
  arXiv:2408.07043 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal Interval NNReal

namespace RealLineHelmholtz

/-! ### Self-adjointness (Fubini symmetry) and mass preservation -/

private lemma integrable_prod_helmholtz {g f : ℝ → ℝ}
    (hg_int : Integrable g volume) (hf_int : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ ↦ g p.1 * (helmholtzKernel1D (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
  have hk_m : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ helmholtzKernel1D (p.1 - p.2)) (volume.prod volume) :=
    (measurable_helmholtzKernel1D.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ g p.1 * (helmholtzKernel1D (p.1 - p.2) * f p.2)) (volume.prod volume) :=
    (hg_int.aestronglyMeasurable.comp_fst).mul (hk_m.mul hf_int.aestronglyMeasurable.comp_snd)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (|g p.1| * |f p.2|))
      (volume.prod volume) :=
    (hg_int.abs.mul_prod hf_int.abs).const_mul (1 / 2 : ℝ)
  refine hprod.mono' hm (.of_forall fun ⟨x, y⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (helmholtzKernel1D_nonneg _)]
  calc |g x| * (helmholtzKernel1D (x - y) * |f y|)
      ≤ |g x| * ((1 / 2 : ℝ) * |f y|) := by gcongr; exact helmholtzKernel1D_le_half _
    _ = (1 / 2 : ℝ) * (|g x| * |f y|) := by ring

/-- Fubini self-adjointness of `helmholtzConv1D` under product integrability of the kernel
integrand `(x, y) ↦ g x * (G (x - y) * f y)`. -/
theorem integral_mul_helmholtzConv1D_eq {g f : ℝ → ℝ}
    (hg : Integrable (fun p : ℝ × ℝ ↦ g p.1 * (helmholtzKernel1D (p.1 - p.2) * f p.2))
      (volume.prod volume)) :
    ∫ x : ℝ, g x * helmholtzConv1D f x = ∫ y : ℝ, helmholtzConv1D g y * f y := by
  calc ∫ x : ℝ, g x * helmholtzConv1D f x
      = ∫ x : ℝ, ∫ y : ℝ, g x * (helmholtzKernel1D (x - y) * f y) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [helmholtzConv1D_def, ← integral_const_mul]
    _ = ∫ y : ℝ, ∫ x : ℝ, g x * (helmholtzKernel1D (x - y) * f y) := integral_integral_swap hg
    _ = ∫ y : ℝ, helmholtzConv1D g y * f y := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [helmholtzConv1D_def, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only
        rw [← helmholtzKernel1D_neg (x - y), neg_sub, mul_assoc, mul_left_comm]

/-- Fubini self-adjointness of `helmholtzConv1D` on `L¹(ℝ) × L¹(ℝ)`. -/
theorem integral_mul_helmholtzConv1D_eq_of_integrable {g f : ℝ → ℝ}
    (hg : Integrable g volume) (hf : Integrable f volume) :
    ∫ x : ℝ, g x * helmholtzConv1D f x = ∫ y : ℝ, helmholtzConv1D g y * f y :=
  integral_mul_helmholtzConv1D_eq (integrable_prod_helmholtz hg hf)

private lemma integrable_prod_helmholtz_of_memLp_top_integrable {g f : ℝ → ℝ}
    (hg : MemLp g ⊤ volume) (hf : Integrable f volume) :
    Integrable (fun p : ℝ × ℝ ↦ g p.1 * (helmholtzKernel1D (p.1 - p.2) * f p.2))
      (volume.prod volume) := by
  have hk_m : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ helmholtzKernel1D (p.1 - p.2)) (volume.prod volume) :=
    (measurable_helmholtzKernel1D.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ g p.1 * (helmholtzKernel1D (p.1 - p.2) * f p.2)) (volume.prod volume) :=
    (hg.aestronglyMeasurable.comp_fst).mul (hk_m.mul hf.aestronglyMeasurable.comp_snd)
  set C : ℝ := (eLpNorm g ⊤ volume).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hCg : ∀ᵐ x ∂volume, |g x| ≤ C := by
    have hfin : eLpNorm g ⊤ volume ≠ ⊤ := hg.eLpNorm_ne_top
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with x hx
    have hx' : ENNReal.ofReal |g x| ≤ eLpNorm g ⊤ volume := by
      simpa only [Real.eNorm_eq_ofReal_abs, eLpNorm_exponent_top hg.aestronglyMeasurable] using hx
    have htr := ENNReal.toReal_mono hfin hx'
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _), C] using htr
  have hK_m : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ C * (helmholtzKernel1D (p.1 - p.2) * |f p.2|)) (volume.prod volume) :=
    aestronglyMeasurable_const.mul
      (hk_m.mul (continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable).comp_snd)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ C * (helmholtzKernel1D (p.1 - p.2) * |f p.2|))
      (volume.prod volume) := by
    refine (integrable_prod_iff' hK_m).mpr ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · exact ((integrable_helmholtzKernel1D.comp_sub_right y).mul_const |f y|).const_mul C
    · have hnorm : (fun y : ℝ ↦ ∫ x : ℝ, ‖C * (helmholtzKernel1D (x - y) * |f y|)‖) =
          fun y : ℝ ↦ C * |f y| := by
        ext y
        simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0,
          abs_of_nonneg (helmholtzKernel1D_nonneg _), abs_abs]
        rw [integral_const_mul, integral_mul_const,
          integral_sub_right_eq_self (μ := volume) helmholtzKernel1D y,
          integral_helmholtzKernel1D, one_mul]
      rw [hnorm]
      exact hf.abs.const_mul C
  refine hprod.mono' hm ?_
  have hfst : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), |g p.1| ≤ C :=
    (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hCg
  filter_upwards [hfst] with ⟨x, y⟩ hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (helmholtzKernel1D_nonneg _)]
  exact mul_le_mul_of_nonneg_right hx (mul_nonneg (helmholtzKernel1D_nonneg _) (abs_nonneg _))

/-- Fubini self-adjointness of `helmholtzConv1D` on `L^∞(ℝ) × L¹(ℝ)`. -/
theorem integral_mul_helmholtzConv1D_eq_of_memLp_top {g f : ℝ → ℝ}
    (hg : MemLp g ⊤ volume) (hf : Integrable f volume) :
    ∫ x : ℝ, g x * helmholtzConv1D f x = ∫ y : ℝ, helmholtzConv1D g y * f y :=
  integral_mul_helmholtzConv1D_eq (integrable_prod_helmholtz_of_memLp_top_integrable hg hf)

/-- Mass preservation of the 1D Helmholtz convolution: `∫ (G * f) = ∫ f` for `f ∈ L¹(ℝ)`. -/
theorem integral_helmholtzConv1D {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, helmholtzConv1D f x = ∫ y : ℝ, f y := by
  have hg : MemLp (fun _ : ℝ ↦ (1 : ℝ)) ⊤ volume :=
    memLp_top_of_bound aestronglyMeasurable_const 1 (.of_forall fun _ ↦ by norm_num)
  have h := integral_mul_helmholtzConv1D_eq_of_memLp_top hg hf
  have h1 : ∀ y : ℝ, helmholtzConv1D (fun _ ↦ (1 : ℝ)) y = 1 := fun y ↦ by
    rw [helmholtzConv1D_def]
    simpa only [mul_one, ← integral_sub_left_eq_self (μ := volume) helmholtzKernel1D y] using
      integral_helmholtzKernel1D
  simpa only [one_mul, h1] using h

/-- Fubini self-adjointness of `helmholtzConv1D` on `L²(ℝ) × L²(ℝ)`. -/
theorem integral_mul_helmholtzConv1D_eq_of_memLp_two {g f : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hf : MemLp f 2 volume) :
    ∫ x : ℝ, g x * helmholtzConv1D f x = ∫ y : ℝ, helmholtzConv1D g y * f y := by
  have h1m : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ helmholtzKernel1D (p.1 - p.2) * (g p.1) ^ 2) (volume.prod volume) :=
    ((measurable_helmholtzKernel1D.comp
      (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
      (hg.aestronglyMeasurable.comp_fst.pow 2)
  have h1 : Integrable (fun p : ℝ × ℝ ↦ helmholtzKernel1D (p.1 - p.2) * (g p.1) ^ 2)
      (volume.prod volume) := by
    have hK_int (x : ℝ) : Integrable (fun y : ℝ ↦ helmholtzKernel1D (x - y)) volume := by
      simpa only [sub_eq_add_neg] using integrable_helmholtzKernel1D.comp_sub_left x
    have hK_integral (x : ℝ) : ∫ y : ℝ, helmholtzKernel1D (x - y) = 1 := by
      rw [integral_sub_left_eq_self (μ := volume) helmholtzKernel1D x, integral_helmholtzKernel1D]
    refine (integrable_prod_iff h1m).mpr ⟨Eventually.of_forall fun x ↦
      (hK_int x).mul_const ((g x) ^ 2), ?_⟩
    have hnorm : (fun x : ℝ ↦ ∫ y : ℝ, ‖helmholtzKernel1D (x - y) * (g x) ^ 2‖) =
        fun x : ℝ ↦ (g x) ^ 2 := by
      ext x
      simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (helmholtzKernel1D_nonneg _), abs_sq]
      rw [integral_mul_const, hK_integral x, one_mul]
    rw [hnorm]
    exact (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have h2 : Integrable (fun p : ℝ × ℝ ↦ helmholtzKernel1D (p.1 - p.2) * (f p.2) ^ 2)
      (volume.prod volume) := by
    have h2m : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ helmholtzKernel1D (p.2 - p.1) * (f p.1) ^ 2) (volume.prod volume) :=
      ((measurable_helmholtzKernel1D.comp
        (measurable_snd.sub measurable_fst)).aestronglyMeasurable).mul
        (hf.aestronglyMeasurable.comp_fst.pow 2)
    have h2' : Integrable (fun p : ℝ × ℝ ↦ helmholtzKernel1D (p.2 - p.1) * (f p.1) ^ 2)
        (volume.prod volume) := by
      refine (integrable_prod_iff h2m).mpr ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
      · simpa using (integrable_helmholtzKernel1D.comp_sub_right y).mul_const ((f y) ^ 2)
      · have hnorm : (fun y : ℝ ↦ ∫ x : ℝ, ‖helmholtzKernel1D (x - y) * (f y) ^ 2‖) =
            fun y : ℝ ↦ (f y) ^ 2 := by
          ext y
          simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (helmholtzKernel1D_nonneg _), abs_sq]
          rw [integral_mul_const,
            integral_sub_right_eq_self (μ := volume) helmholtzKernel1D y,
            integral_helmholtzKernel1D, one_mul]
        rw [hnorm]
        exact (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    exact h2'.swap
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ g p.1 * (helmholtzKernel1D (p.1 - p.2) * f p.2)) (volume.prod volume) :=
    (hg.aestronglyMeasurable.comp_fst).mul
      ((measurable_helmholtzKernel1D.comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable.comp_snd)
  refine integral_mul_helmholtzConv1D_eq (((h1.add h2).const_mul (1 / 2 : ℝ)).mono' hm
    (.of_forall fun ⟨x, y⟩ ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (helmholtzKernel1D_nonneg _)]
  have hsq : |g x| * |f y| ≤ (1 / 2 : ℝ) * ((g x) ^ 2 + (f y) ^ 2) := by
    nlinarith [sq_nonneg (|g x| - |f y|), sq_abs (g x), sq_abs (f y)]
  calc |g x| * (helmholtzKernel1D (x - y) * |f y|)
      = helmholtzKernel1D (x - y) * (|g x| * |f y|) := by ring
    _ ≤ helmholtzKernel1D (x - y) * ((1 / 2 : ℝ) * ((g x) ^ 2 + (f y) ^ 2)) := by
        gcongr; exact helmholtzKernel1D_nonneg _
    _ = (1 / 2 : ℝ) * (helmholtzKernel1D (x - y) * (g x) ^ 2 +
          helmholtzKernel1D (x - y) * (f y) ^ 2) := by ring

/-! ### Exact `H²(ℝ)` inversion `G(u - u'') = u` and `G'(u - u'') = u'` -/

private lemma integral_eq_intervalIntegral_of_support_subset {F : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hF_supp : ∀ y, R ≤ |y| → F y = 0) :
    ∫ y : ℝ, F y = ∫ y in (-R)..R, F y := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hF_supp y ?_
  rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
  rcases hy with h1 | h2
  · exact le_trans (by linarith [neg_le_abs y]) le_rfl
  · exact le_trans h2.le (le_abs_self y)

private lemma intervalIntegrable_kernel_mul_continuous {K ψ : ℝ → ℝ}
    (hKm : Measurable K) (hKb : ∀ y, |K y| ≤ 1 / 2) (hψc : Continuous ψ) (x a b : ℝ) :
    IntervalIntegrable (fun y ↦ K (x - y) * ψ y) volume a b := by
  have hint : IntervalIntegrable ψ volume a b := hψc.intervalIntegrable a b
  have hKm' : AEStronglyMeasurable (fun y ↦ K (x - y)) volume :=
    (hKm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hbd : ∀ y, ‖K (x - y)‖ ≤ 1 / 2 := fun y ↦ by
    simpa only [Real.norm_eq_abs] using hKb (x - y)
  exact ⟨hint.1.bdd_mul hKm'.restrict (.of_forall hbd),
    hint.2.bdd_mul hKm'.restrict (.of_forall hbd)⟩

private lemma intervalIntegral_exp_left_ftc {ψ ψ' : ℝ → ℝ} (hψ'c : Continuous ψ')
    (hψd : ∀ y, HasDerivAt ψ (ψ' y) y) {R x : ℝ} (hψnegR : ψ (-R) = 0) :
    (∫ y in (-R)..x, (1 / 2 : ℝ) * Real.exp (y - x) * ψ y) +
        (∫ y in (-R)..x, (1 / 2 : ℝ) * Real.exp (y - x) * ψ' y) = (1 / 2 : ℝ) * ψ x := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun y ↦ (hψd y).continuousAt
  have h1L : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * Real.exp (y - x) * ψ y) volume (-R) x :=
    (by fun_prop : Continuous fun y ↦ (1 / 2 : ℝ) * Real.exp (y - x) * ψ y).intervalIntegrable
      (-R) x
  have h2L : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * Real.exp (y - x) * ψ' y) volume (-R) x :=
    (by fun_prop : Continuous fun y ↦ (1 / 2 : ℝ) * Real.exp (y - x) * ψ' y).intervalIntegrable
      (-R) x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y ↦ (1 / 2 : ℝ) * Real.exp (y - x) * ψ y)
    (f' := fun y ↦ (1 / 2 : ℝ) * Real.exp (y - x) * ψ y +
      (1 / 2 : ℝ) * Real.exp (y - x) * ψ' y) (a := -R) (b := x)
    (fun y _ ↦ by
      have h1 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * Real.exp (y - x))
          ((1 / 2 : ℝ) * Real.exp (y - x)) y := by
        simpa using ((hasDerivAt_id y).sub_const x).exp.const_mul (1 / 2 : ℝ)
      exact h1.mul (hψd y)) (h1L.add h2L)
  rw [intervalIntegral.integral_add h1L h2L, sub_self, Real.exp_zero, mul_one,
    hψnegR, mul_zero, sub_zero] at hftc
  exact hftc

private lemma intervalIntegral_exp_right_ftc {ψ ψ' : ℝ → ℝ} (hψ'c : Continuous ψ')
    (hψd : ∀ y, HasDerivAt ψ (ψ' y) y) {R x : ℝ} (hψR : ψ R = 0) :
    -(∫ y in x..R, (1 / 2 : ℝ) * Real.exp (x - y) * ψ y) +
        (∫ y in x..R, (1 / 2 : ℝ) * Real.exp (x - y) * ψ' y) = -(1 / 2 : ℝ) * ψ x := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun y ↦ (hψd y).continuousAt
  have h1R : IntervalIntegrable (fun y ↦ -(1 / 2 : ℝ) * Real.exp (x - y) * ψ y) volume x R :=
    (by fun_prop : Continuous fun y ↦ -(1 / 2 : ℝ) * Real.exp (x - y) * ψ y).intervalIntegrable
      x R
  have h2R : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * Real.exp (x - y) * ψ' y) volume x R :=
    (by fun_prop : Continuous fun y ↦ (1 / 2 : ℝ) * Real.exp (x - y) * ψ' y).intervalIntegrable
      x R
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y ↦ (1 / 2 : ℝ) * Real.exp (x - y) * ψ y)
    (f' := fun y ↦ (-(1 / 2 : ℝ) * Real.exp (x - y)) * ψ y +
      (1 / 2 : ℝ) * Real.exp (x - y) * ψ' y) (a := x) (b := R)
    (fun y _ ↦ by
      have h1 : HasDerivAt (fun y ↦ (1 / 2 : ℝ) * Real.exp (x - y))
          (-(1 / 2 : ℝ) * Real.exp (x - y)) y := by
        have := ((hasDerivAt_const y x).sub (hasDerivAt_id y)).exp.const_mul (1 / 2 : ℝ)
        simpa [neg_mul] using this
      exact h1.mul (hψd y)) (h1R.add h2R)
  rw [intervalIntegral.integral_add h1R h2R] at hftc
  have h1R' : ∫ y in x..R, (-(1 / 2 : ℝ) * Real.exp (x - y)) * ψ y =
      -∫ y in x..R, (1 / 2 : ℝ) * Real.exp (x - y) * ψ y := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [h1R', hψR, mul_zero, zero_sub, sub_self, Real.exp_zero, mul_one] at hftc
  linarith [hftc]

private lemma intervalIntegral_kernel_left {F : ℝ → ℝ} {R x : ℝ} (hle : -R ≤ x) :
    ∫ y in (-R)..x, helmholtzKernel1D (x - y) * F y =
      ∫ y in (-R)..x, (1 / 2 : ℝ) * Real.exp (y - x) * F y := by
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hle, mem_Icc] at hy
  rw [helmholtzKernel1D_def, abs_of_nonneg (sub_nonneg.mpr hy.2), neg_sub]

private lemma intervalIntegral_kernel_right {F : ℝ → ℝ} {R x : ℝ} (hle : x ≤ R) :
    ∫ y in x..R, helmholtzKernel1D (x - y) * F y =
      ∫ y in x..R, (1 / 2 : ℝ) * Real.exp (x - y) * F y := by
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hle, mem_Icc] at hy
  rw [helmholtzKernel1D_def, abs_of_nonpos (sub_nonpos.mpr hy.1), neg_neg]

private lemma intervalIntegral_derivKernel_left {F : ℝ → ℝ} {R x : ℝ} (hle : -R ≤ x) :
    ∫ y in (-R)..x, helmholtzDerivKernel1D (x - y) * F y =
      -∫ y in (-R)..x, (1 / 2 : ℝ) * Real.exp (y - x) * F y := by
  rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hae : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := ae_iff.mpr (by simp)
  filter_upwards [hae] with y hyx hyI
  have hpos : 0 < x - y := sub_pos.mpr (lt_of_le_of_ne hyI.2 hyx)
  rw [helmholtzDerivKernel1D_def, sign_pos hpos, SignType.coe_one, abs_of_pos hpos, neg_sub]
  ring

private lemma intervalIntegral_derivKernel_right {F : ℝ → ℝ} {R x : ℝ} (hle : x ≤ R) :
    ∫ y in x..R, helmholtzDerivKernel1D (x - y) * F y =
      ∫ y in x..R, (1 / 2 : ℝ) * Real.exp (x - y) * F y := by
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards with y hyI
  have hneg : x - y < 0 := sub_neg.mpr hyI.1
  rw [helmholtzDerivKernel1D_def, sign_neg hneg, SignType.coe_neg_one, abs_of_neg hneg, neg_neg]
  ring

private lemma helmholtzConv1D_deriv_eq_helmholtzDerivConv1D_of_compactSupport
    {ψ ψ' : ℝ → ℝ} (hψ'c : Continuous ψ') (hψd : ∀ y, HasDerivAt ψ (ψ' y) y)
    {R x : ℝ} (hx : |x| < R) (hψ0 : ∀ y, R ≤ |y| → ψ y = 0)
    (hψ'0 : ∀ y, R ≤ |y| → ψ' y = 0) :
    helmholtzConv1D ψ' x = helmholtzDerivConv1D ψ x := by
  have hR0 : 0 ≤ R := (abs_nonneg x).trans hx.le
  have hx_bounds := abs_lt.mp hx
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun y ↦ (hψd y).continuousAt
  have h1 : helmholtzConv1D ψ' x = ∫ y in (-R)..R, helmholtzKernel1D (x - y) * ψ' y := by
    rw [helmholtzConv1D_def]
    exact integral_eq_intervalIntegral_of_support_subset hR0 fun y hy ↦ by simp [hψ'0 y hy]
  have h2 : helmholtzDerivConv1D ψ x = ∫ y in (-R)..R, helmholtzDerivKernel1D (x - y) * ψ y := by
    rw [helmholtzDerivConv1D_def]
    exact integral_eq_intervalIntegral_of_support_subset hR0 fun y hy ↦ by simp [hψ0 y hy]
  have hiL := intervalIntegrable_kernel_mul_continuous measurable_helmholtzKernel1D
    (fun z ↦ by rw [abs_of_nonneg (helmholtzKernel1D_nonneg z)]; exact helmholtzKernel1D_le_half z)
    hψ'c x (-R) x
  have hiR := intervalIntegrable_kernel_mul_continuous measurable_helmholtzKernel1D
    (fun z ↦ by rw [abs_of_nonneg (helmholtzKernel1D_nonneg z)]; exact helmholtzKernel1D_le_half z)
    hψ'c x x R
  have hdL := intervalIntegrable_kernel_mul_continuous measurable_helmholtzDerivKernel1D
    (fun z ↦ (abs_helmholtzDerivKernel1D_le z).trans (helmholtzKernel1D_le_half z)) hψc x (-R) x
  have hdR := intervalIntegrable_kernel_mul_continuous measurable_helmholtzDerivKernel1D
    (fun z ↦ (abs_helmholtzDerivKernel1D_le z).trans (helmholtzKernel1D_le_half z)) hψc x x R
  have hftcL := intervalIntegral_exp_left_ftc hψ'c hψd (R := R) (x := x)
    (hψ0 (-R) (by simp [abs_of_nonneg hR0]))
  have hftcR := intervalIntegral_exp_right_ftc hψ'c hψd (R := R) (x := x)
    (hψ0 R (by simp [abs_of_nonneg hR0]))
  rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals hiL hiR,
    ← intervalIntegral.integral_add_adjacent_intervals hdL hdR,
    intervalIntegral_kernel_left hx_bounds.1.le, intervalIntegral_kernel_right hx_bounds.2.le,
    intervalIntegral_derivKernel_left hx_bounds.1.le,
    intervalIntegral_derivKernel_right hx_bounds.2.le]
  have h1s : ∫ y in (-R)..x, (1 / 2 : ℝ) * Real.exp (y - x) * ψ' y =
      (1 / 2 : ℝ) * ψ x - ∫ y in (-R)..x, (1 / 2 : ℝ) * Real.exp (y - x) * ψ y := by
    linarith [hftcL]
  have h2s : ∫ y in x..R, (1 / 2 : ℝ) * Real.exp (x - y) * ψ' y =
      (∫ y in x..R, (1 / 2 : ℝ) * Real.exp (x - y) * ψ y) - (1 / 2 : ℝ) * ψ x := by
    linarith [hftcR]
  rw [h1s, h2s]; ring

private lemma helmholtzDerivConv1D_deriv_eq_helmholtzConv1D_sub_of_compactSupport
    {ψ ψ' : ℝ → ℝ} (hψ'c : Continuous ψ') (hψd : ∀ y, HasDerivAt ψ (ψ' y) y)
    {R x : ℝ} (hx : |x| < R) (hψ0 : ∀ y, R ≤ |y| → ψ y = 0)
    (hψ'0 : ∀ y, R ≤ |y| → ψ' y = 0) :
    helmholtzDerivConv1D ψ' x = helmholtzConv1D ψ x - ψ x := by
  have hR0 : 0 ≤ R := (abs_nonneg x).trans hx.le
  have hx_bounds := abs_lt.mp hx
  have hψc : Continuous ψ := continuous_iff_continuousAt.mpr fun y ↦ (hψd y).continuousAt
  have h1 : helmholtzDerivConv1D ψ' x = ∫ y in (-R)..R, helmholtzDerivKernel1D (x - y) * ψ' y := by
    rw [helmholtzDerivConv1D_def]
    exact integral_eq_intervalIntegral_of_support_subset hR0 fun y hy ↦ by simp [hψ'0 y hy]
  have h2 : helmholtzConv1D ψ x = ∫ y in (-R)..R, helmholtzKernel1D (x - y) * ψ y := by
    rw [helmholtzConv1D_def]
    exact integral_eq_intervalIntegral_of_support_subset hR0 fun y hy ↦ by simp [hψ0 y hy]
  have hiL := intervalIntegrable_kernel_mul_continuous measurable_helmholtzKernel1D
    (fun z ↦ by rw [abs_of_nonneg (helmholtzKernel1D_nonneg z)]; exact helmholtzKernel1D_le_half z)
    hψc x (-R) x
  have hiR := intervalIntegrable_kernel_mul_continuous measurable_helmholtzKernel1D
    (fun z ↦ by rw [abs_of_nonneg (helmholtzKernel1D_nonneg z)]; exact helmholtzKernel1D_le_half z)
    hψc x x R
  have hdL := intervalIntegrable_kernel_mul_continuous measurable_helmholtzDerivKernel1D
    (fun z ↦ (abs_helmholtzDerivKernel1D_le z).trans (helmholtzKernel1D_le_half z)) hψ'c x (-R) x
  have hdR := intervalIntegrable_kernel_mul_continuous measurable_helmholtzDerivKernel1D
    (fun z ↦ (abs_helmholtzDerivKernel1D_le z).trans (helmholtzKernel1D_le_half z)) hψ'c x x R
  have hftcL := intervalIntegral_exp_left_ftc hψ'c hψd (R := R) (x := x)
    (hψ0 (-R) (by simp [abs_of_nonneg hR0]))
  have hftcR := intervalIntegral_exp_right_ftc hψ'c hψd (R := R) (x := x)
    (hψ0 R (by simp [abs_of_nonneg hR0]))
  rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals hdL hdR,
    ← intervalIntegral.integral_add_adjacent_intervals hiL hiR,
    intervalIntegral_derivKernel_left hx_bounds.1.le,
    intervalIntegral_derivKernel_right hx_bounds.2.le,
    intervalIntegral_kernel_left hx_bounds.1.le, intervalIntegral_kernel_right hx_bounds.2.le]
  have h1s : ∫ y in (-R)..x, (1 / 2 : ℝ) * Real.exp (y - x) * ψ' y =
      (1 / 2 : ℝ) * ψ x - ∫ y in (-R)..x, (1 / 2 : ℝ) * Real.exp (y - x) * ψ y := by
    linarith [hftcL]
  have h2s : ∫ y in x..R, (1 / 2 : ℝ) * Real.exp (x - y) * ψ' y =
      (∫ y in x..R, (1 / 2 : ℝ) * Real.exp (x - y) * ψ y) - (1 / 2 : ℝ) * ψ x := by
    linarith [hftcR]
  rw [h1s, h2s]; ring

private lemma exists_radius_support_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    ∃ R : ℝ, |x| < R ∧ (∀ y, R ≤ |y| → (φ : ℝ → ℝ) y = 0) ∧
      (∀ y, R ≤ |y| → deriv (φ : ℝ → ℝ) y = 0) ∧
      (∀ y, R ≤ |y| → deriv (deriv (φ : ℝ → ℝ)) y = 0) := by
  obtain ⟨r, hr⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  have hnot_out (f : ℝ → ℝ) (hf : tsupport f ⊆ tsupport (φ : ℝ → ℝ)) (y : ℝ)
      (hy : max r |x| + 1 ≤ |y|) : f y = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
    have hb := hr (hf hm)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
    linarith [le_max_left r |x|]
  refine ⟨max r |x| + 1, by linarith [le_max_right r |x|],
    hnot_out _ Subset.rfl, hnot_out _ tsupport_deriv_subset,
    hnot_out _ (tsupport_deriv_subset.trans tsupport_deriv_subset)⟩

private lemma h2ValueL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (h2ValueL (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ) : ℝ → ℝ) =ᵐ[volume]
      (φ : ℝ → ℝ) := by
  have heq : h2ValueL (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ) =
      h1ValueL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
    rw [h2ValueL_apply, h2ToH1L_eq_lowerOrder, Wkp.lowerOrder_ofTestFunctionₗ,
      Wkp.ofTestFunctionₗ_one]
    convert rfl
  rw [heq]
  filter_upwards [(W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)] with x hx
  rw [coeFn_h1ValueL, hx]

private lemma h2SecondDerivL_ofTestFunction_ae (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (h2SecondDerivL (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ) : ℝ → ℝ)
      =ᵐ[volume] deriv (deriv (φ : ℝ → ℝ)) := by
  have hsub := (iteratedGradientTestFunctionLp_apply_ae (mu := volume) 2 1 φ).filter_mono
    (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
  have hgrad := Wkp.iteratedGradient_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 1 φ
  filter_upwards [h2SecondDerivL_ae (Wkp.ofTestFunctionₗ 2 φ), hsub] with x hx1 hx2
  rw [hx1, hgrad, hx2, iteratedGradientTestFunction_succ, iteratedGradientTestFunction_zero]
  simp only [gradient_eq_deriv']
  exact fderiv_apply_one_eq_deriv

/-- Exact operator-level `H²(ℝ)` Helmholtz inversion: `G * (u - u'') = u`. -/
theorem helmholtzConv1DL_h2_sub_secondDeriv (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    helmholtzConv1DL 2 (h2ValueL u - h2SecondDerivL u) = h2ValueL u := by
  let L₁ : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (helmholtzConv1DL 2).comp (h2ValueL - h2SecondDerivL)
  change L₁ u = h2ValueL u
  refine congrFun (L₁.continuous.ext_on (Wkp.denseRange_ofTestFunctionₗ_top
    (mu := (volume : Measure ℝ)) (p := 2) ENNReal.ofNat_ne_top 2) h2ValueL.continuous ?_) u
  rintro _ ⟨φ, rfl⟩
  refine Lp.ext ?_
  have hval := h2ValueL_ofTestFunction_ae φ
  have hsec := h2SecondDerivL_ofTestFunction_ae φ
  have hdiff : ((h2ValueL (Wkp.ofTestFunctionₗ 2 φ) -
      h2SecondDerivL (Wkp.ofTestFunctionₗ 2 φ) : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
      fun y ↦ (φ : ℝ → ℝ) y - deriv (deriv (φ : ℝ → ℝ)) y := by
    filter_upwards [Lp.coeFn_sub (h2ValueL (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤)
      (p := 2) 2 φ)) (h2SecondDerivL (Wkp.ofTestFunctionₗ 2 φ)), hval, hsec] with x hsub hv hs
    rw [hsub, Pi.sub_apply, hv, hs]
  filter_upwards [coeFn_helmholtzConv1DL 2 (h2ValueL (Wkp.ofTestFunctionₗ 2 φ) -
    h2SecondDerivL (Wkp.ofTestFunctionₗ 2 φ)), hval] with x hx1 hx2
  have hx1' : (L₁ (Wkp.ofTestFunctionₗ 2 φ) : ℝ → ℝ) x =
      helmholtzConv1D ((h2ValueL (Wkp.ofTestFunctionₗ 2 φ) -
        h2SecondDerivL (Wkp.ofTestFunctionₗ 2 φ) : Lp ℝ 2 volume) : ℝ → ℝ) x := hx1
  rw [hx1', hx2, helmholtzConv1D_congr_ae hdiff x]
  obtain ⟨R, hxR, hφ0, hφ'0, hφ''0⟩ := exists_radius_support_testFunction φ x
  have hφ2 : ContDiff ℝ (1 + 1 : ℕ∞) (φ : ℝ → ℝ) := φ.contDiff.of_le (by norm_num)
  have hφ'1 : ContDiff ℝ (1 : ℕ∞) (deriv (φ : ℝ → ℝ)) := hφ2.deriv'
  have hφ''c : Continuous (deriv (deriv (φ : ℝ → ℝ))) := hφ'1.continuous_deriv_one
  have hφ'c : Continuous (deriv (φ : ℝ → ℝ)) := hφ'1.continuous
  have hφ_int : Integrable (fun y ↦ helmholtzKernel1D (x - y) * (φ : ℝ → ℝ) y) volume :=
    integrable_helmholtzKernel1D_mul_of_integrable
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) x
  have hφ''_int : Integrable
      (fun y ↦ helmholtzKernel1D (x - y) * (-deriv (deriv (φ : ℝ → ℝ)) y)) volume :=
    integrable_helmholtzKernel1D_mul_of_integrable
      (hφ''c.neg.integrable_of_hasCompactSupport φ.hasCompactSupport.deriv.deriv.neg) x
  have h1 := helmholtzConv1D_deriv_eq_helmholtzDerivConv1D_of_compactSupport hφ''c
    (fun y ↦ (hφ'1.differentiable one_ne_zero y).hasDerivAt) hxR hφ'0 hφ''0
  have h2 := helmholtzDerivConv1D_deriv_eq_helmholtzConv1D_sub_of_compactSupport hφ'c
    (fun y ↦ (hφ2.differentiable (by norm_num) y).hasDerivAt) hxR hφ0 hφ'0
  calc helmholtzConv1D (fun y ↦ (φ : ℝ → ℝ) y - deriv (deriv (φ : ℝ → ℝ)) y) x
      = helmholtzConv1D (φ : ℝ → ℝ) x +
          helmholtzConv1D (fun y ↦ -deriv (deriv (φ : ℝ → ℝ)) y) x :=
        helmholtzConv1D_add_ae x hφ_int hφ''_int
    _ = helmholtzConv1D (φ : ℝ → ℝ) x - helmholtzConv1D (deriv (deriv (φ : ℝ → ℝ))) x := by
        rw [show (fun y ↦ -deriv (deriv (φ : ℝ → ℝ)) y) =
          fun y ↦ (-1 : ℝ) * deriv (deriv (φ : ℝ → ℝ)) y by ext y; ring,
          helmholtzConv1D_smul]
        ring
    _ = (φ : ℝ → ℝ) x := by linarith

/-- Exact operator-level `H²(ℝ)` derivative inversion: `G' * (u - u'') = u'`. -/
theorem helmholtzDerivConv1DL_h2_sub_secondDeriv (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    helmholtzDerivConv1DL 2 (h2ValueL u - h2SecondDerivL u) = h2DerivL u := by
  let L₂ : Wkp (volume : Measure ℝ) ⊤ 2 2 →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (helmholtzDerivConv1DL 2).comp (h2ValueL - h2SecondDerivL)
  change L₂ u = h2DerivL u
  refine congrFun (L₂.continuous.ext_on (Wkp.denseRange_ofTestFunctionₗ_top
    (mu := (volume : Measure ℝ)) (p := 2) ENNReal.ofNat_ne_top 2) h2DerivL.continuous ?_) u
  rintro _ ⟨φ, rfl⟩
  refine Lp.ext ?_
  have hval := h2ValueL_ofTestFunction_ae φ
  have hder : (h2DerivL (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ) : ℝ → ℝ)
      =ᵐ[volume] deriv (φ : ℝ → ℝ) := by
    have heq : h2DerivL (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 2 φ) =
        h1DerivL (W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
      rw [h2DerivL_apply, h2ToH1L_eq_lowerOrder, Wkp.lowerOrder_ofTestFunctionₗ,
        Wkp.ofTestFunctionₗ_one]
      convert rfl
    rw [heq]
    filter_upwards [(W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)] with x hx
    rw [coeFn_h1DerivL, hx, gradient_eq_deriv']
  have hsec := h2SecondDerivL_ofTestFunction_ae φ
  have hdiff : ((h2ValueL (Wkp.ofTestFunctionₗ 2 φ) -
      h2SecondDerivL (Wkp.ofTestFunctionₗ 2 φ) : Lp ℝ 2 volume) : ℝ → ℝ) =ᵐ[volume]
      fun y ↦ (φ : ℝ → ℝ) y - deriv (deriv (φ : ℝ → ℝ)) y := by
    filter_upwards [Lp.coeFn_sub (h2ValueL (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤)
      (p := 2) 2 φ)) (h2SecondDerivL (Wkp.ofTestFunctionₗ 2 φ)), hval, hsec] with x hsub hv hs
    rw [hsub, Pi.sub_apply, hv, hs]
  filter_upwards [coeFn_helmholtzDerivConv1DL 2 (h2ValueL (Wkp.ofTestFunctionₗ 2 φ) -
    h2SecondDerivL (Wkp.ofTestFunctionₗ 2 φ)), hder] with x hx1 hx2
  have hx1' : (L₂ (Wkp.ofTestFunctionₗ 2 φ) : ℝ → ℝ) x =
      helmholtzDerivConv1D ((h2ValueL (Wkp.ofTestFunctionₗ 2 φ) -
        h2SecondDerivL (Wkp.ofTestFunctionₗ 2 φ) : Lp ℝ 2 volume) : ℝ → ℝ) x := hx1
  rw [hx1', hx2, helmholtzDerivConv1D_congr_ae hdiff x]
  obtain ⟨R, hxR, hφ0, hφ'0, hφ''0⟩ := exists_radius_support_testFunction φ x
  have hφ2 : ContDiff ℝ (1 + 1 : ℕ∞) (φ : ℝ → ℝ) := φ.contDiff.of_le (by norm_num)
  have hφ'1 : ContDiff ℝ (1 : ℕ∞) (deriv (φ : ℝ → ℝ)) := hφ2.deriv'
  have hφ''c : Continuous (deriv (deriv (φ : ℝ → ℝ))) := hφ'1.continuous_deriv_one
  have hφ'c : Continuous (deriv (φ : ℝ → ℝ)) := hφ'1.continuous
  have hφ_int : Integrable (fun y ↦ helmholtzDerivKernel1D (x - y) * (φ : ℝ → ℝ) y) volume :=
    integrable_helmholtzDerivKernel1D_mul_of_integrable
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) x
  have hφ''_int : Integrable
      (fun y ↦ helmholtzDerivKernel1D (x - y) * (-deriv (deriv (φ : ℝ → ℝ)) y)) volume :=
    integrable_helmholtzDerivKernel1D_mul_of_integrable
      (hφ''c.neg.integrable_of_hasCompactSupport φ.hasCompactSupport.deriv.deriv.neg) x
  have h1 := helmholtzConv1D_deriv_eq_helmholtzDerivConv1D_of_compactSupport hφ'c
    (fun y ↦ (hφ2.differentiable (by norm_num) y).hasDerivAt) hxR hφ0 hφ'0
  have h2 := helmholtzDerivConv1D_deriv_eq_helmholtzConv1D_sub_of_compactSupport hφ''c
    (fun y ↦ (hφ'1.differentiable one_ne_zero y).hasDerivAt) hxR hφ'0 hφ''0
  calc helmholtzDerivConv1D (fun y ↦ (φ : ℝ → ℝ) y - deriv (deriv (φ : ℝ → ℝ)) y) x
      = helmholtzDerivConv1D (φ : ℝ → ℝ) x +
          helmholtzDerivConv1D (fun y ↦ -deriv (deriv (φ : ℝ → ℝ)) y) x :=
        helmholtzDerivConv1D_add x hφ_int hφ''_int
    _ = helmholtzDerivConv1D (φ : ℝ → ℝ) x -
          helmholtzDerivConv1D (deriv (deriv (φ : ℝ → ℝ))) x := by
        rw [show (fun y ↦ -deriv (deriv (φ : ℝ → ℝ)) y) =
          fun y ↦ (-1 : ℝ) * deriv (deriv (φ : ℝ → ℝ)) y by ext y; ring,
          helmholtzDerivConv1D_smul]
        ring
    _ = deriv (φ : ℝ → ℝ) x := by linarith

/-- Almost-everywhere `H²(ℝ)` inversion identity: `G * (u - u'') = u` a.e. -/
theorem helmholtzConv1D_h2_sub_secondDeriv_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    helmholtzConv1D (fun y ↦ h2ValueL u y - h2SecondDerivL u y) =ᵐ[volume] h2ValueL u := by
  filter_upwards [coeFn_helmholtzConv1DL 2 (h2ValueL u - h2SecondDerivL u),
    Lp.coeFn_sub (h2ValueL u) (h2SecondDerivL u)] with x hx _
  have heq : (helmholtzConv1D (h2ValueL u - h2SecondDerivL u : Lp ℝ 2 volume) : ℝ → ℝ) x =
      helmholtzConv1D (fun y ↦ h2ValueL u y - h2SecondDerivL u y) x :=
    helmholtzConv1D_congr_ae (Lp.coeFn_sub (h2ValueL u) (h2SecondDerivL u)) x
  rw [← heq, ← hx, helmholtzConv1DL_h2_sub_secondDeriv]

/-- Almost-everywhere `H²(ℝ)` derivative inversion identity: `G' * (u - u'') = u'` a.e. -/
theorem helmholtzDerivConv1D_h2_sub_secondDeriv_ae (u : Wkp (volume : Measure ℝ) ⊤ 2 2) :
    helmholtzDerivConv1D (fun y ↦ h2ValueL u y - h2SecondDerivL u y) =ᵐ[volume] h2DerivL u := by
  filter_upwards [coeFn_helmholtzDerivConv1DL 2 (h2ValueL u - h2SecondDerivL u),
    Lp.coeFn_sub (h2ValueL u) (h2SecondDerivL u)] with x hx _
  have heq : (helmholtzDerivConv1D (h2ValueL u - h2SecondDerivL u : Lp ℝ 2 volume) : ℝ → ℝ) x =
      helmholtzDerivConv1D (fun y ↦ h2ValueL u y - h2SecondDerivL u y) x :=
    helmholtzDerivConv1D_congr_ae (Lp.coeFn_sub (h2ValueL u) (h2SecondDerivL u)) x
  rw [← heq, ← hx, helmholtzDerivConv1DL_h2_sub_secondDeriv]

/-- Converse to `helmholtzConv1DL_h2_sub_secondDeriv`: every `f ∈ L²(ℝ)` has a unique `H²(ℝ)`
preimage `w` solving `w - w'' = f`, given by `w = G * f` and `w' = G' * f`. -/
theorem exists_h2_sub_secondDeriv_eq (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ∃ w : Wkp (volume : Measure ℝ) ⊤ 2 2,
      h2ValueL w - h2SecondDerivL w = f ∧
      h2ValueL w = helmholtzConv1DL 2 f ∧
      h2DerivL w = helmholtzDerivConv1DL 2 f := by
  obtain ⟨w, hw⟩ := (bijective_realLineNegLaplacian_add_smul (c := 1) one_pos).2 f
  have hsub : h2ValueL w - h2SecondDerivL w = f := by
    calc h2ValueL w - h2SecondDerivL w
        = -h2SecondDerivL w + (1 : ℝ) • h2ValueL w := by rw [one_smul]; abel
      _ = f := hw
  refine ⟨w, hsub, ?_, ?_⟩
  · rw [← helmholtzConv1DL_h2_sub_secondDeriv w, hsub]
  · rw [← helmholtzDerivConv1DL_h2_sub_secondDeriv w, hsub]

end RealLineHelmholtz
