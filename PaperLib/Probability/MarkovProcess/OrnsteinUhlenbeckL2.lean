/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Semigroups.Constructions
public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Probability.MarkovProcess.BakryEmeryCutoff
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Ornstein–Uhlenbeck $L^2(\gamma)$ Semigroup, Generator, and Polynomial Core

One-dimensional Ornstein–Uhlenbeck / Mehler $C_0$-semigroup on $L^2(\gamma)$
($\gamma = \mathrm{gaussianReal}\ 0\ 1$), building on
`PaperLib.Probability.MarkovProcess.BakryEmeryCutoff`,
`PaperLib.Analysis.SpecialFunctions.Mehler`, and
`TauCeti.Probability.Distributions.Gaussian.Hermite.Basis`:

1. Continuous linear Mehler operators `mehlerL2Op` and the strongly continuous semigroup
   `mehlerL2Semigroup` on `Lp ℝ 2 (gaussianReal 0 1)` (`coeFn_mehlerL2Semigroup`,
   `mehlerL2Semigroup_realOperator_ae`, `isSelfAdjointSemigroup_mehlerL2Semigroup`,
   `isMarkovL2Semigroup_mehlerL2Semigroup`).
2. Hermite eigenfunctions (`mehlerL2Semigroup_gaussianHermiteHilbertBasis`), exact spectral gap
   `IsSpectralGap mehlerL2Semigroup 1` and `l2SpectralGap mehlerL2Semigroup = 1`, and $L^2(\gamma)$
   ergodicity `tendsto_mehlerL2Semigroup_atTop`.
3. Infinitesimal generator formula $(L u)(x) = u''(x) - x u'(x)$ on $C^3(\mathbb{R})$ functions of
   polynomial growth (`HasPolyGrowthC3`, `mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3`,
   `generator_mehlerL2Semigroup_of_hasPolyGrowthC3`,
   `l2CarreDuChamp_mehlerL2Semigroup_of_hasPolyGrowthC3`), together with the dense
   semigroup-invariant polynomial algebra core `gaussianPolyCore` satisfying $CD(1, \infty)$.

## Main declarations

* `ProbabilityTheory.mehlerL2Op`, `ProbabilityTheory.mehlerL2Semigroup`,
  `ProbabilityTheory.norm_mehlerL2Semigroup_le_one`,
  `ProbabilityTheory.coeFn_mehlerL2Semigroup`,
  `ProbabilityTheory.mehlerL2Semigroup_realOperator_ae`,
  `ProbabilityTheory.isSelfAdjointSemigroup_mehlerL2Semigroup`,
  `ProbabilityTheory.isMarkovL2Semigroup_mehlerL2Semigroup`.
* `ProbabilityTheory.mehlerL2Semigroup_gaussianHermiteHilbertBasis`,
  `ProbabilityTheory.gaussianHermiteHilbertBasis_repr_mehlerL2Semigroup`,
  `ProbabilityTheory.isSpectralGap_mehlerL2Semigroup`,
  `ProbabilityTheory.l2SpectralGap_mehlerL2Semigroup`,
  `ProbabilityTheory.tendsto_mehlerL2Semigroup_atTop`.
* `ProbabilityTheory.HasPolyGrowthC3`, `ProbabilityTheory.hasPolyGrowthC3_def`,
  `ProbabilityTheory.hasPolyGrowthC3_mul`, `ProbabilityTheory.hasPolyGrowthC3_eval_poly`,
  `ProbabilityTheory.memLp_of_hasPolyGrowthC3`,
  `ProbabilityTheory.memLp_generator_of_hasPolyGrowthC3`,
  `ProbabilityTheory.mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3`,
  `ProbabilityTheory.generator_mehlerL2Semigroup_of_hasPolyGrowthC3`,
  `ProbabilityTheory.l2CarreDuChamp_mehlerL2Semigroup_of_hasPolyGrowthC3`.
* `ProbabilityTheory.gaussianPolyCore`, `ProbabilityTheory.mem_gaussianPolyCore_iff`,
  `ProbabilityTheory.dense_gaussianPolyCore`, `ProbabilityTheory.mehler_eval_poly`,
  `ProbabilityTheory.mehlerL2Semigroup_mem_gaussianPolyCore`,
  `ProbabilityTheory.mem_domain_and_sq_of_mem_gaussianPolyCore`,
  `ProbabilityTheory.cd_mehlerL2Semigroup_of_mem_gaussianPolyCore`.

## References

* Justin Salez, *Cutoff for non-negatively curved diffusions*, arXiv:2501.01304 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set Polynomial
open scoped Topology ENNReal NNReal InnerProductSpace ProbabilityTheory ContDiff lp

namespace ProbabilityTheory

/-! ### 1. Spectral construction of `mehlerL2Semigroup` and Mehler identification -/

section MehlerL2Semigroup

private noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

private lemma norm_sq_eq_integral_sq_γ (u : Lp ℝ 2 γ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂γ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])

private lemma integrable_of_lp2_γ (f : Lp ℝ 2 γ) : Integrable (f : ℝ → ℝ) γ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (p := 1) one_le_two)

/-- Continuous linear Ornstein–Uhlenbeck / Mehler operator `mehlerL2Op t` on
`Lp ℝ 2 (gaussianReal 0 1)`, multiplying the `n`-th normalized Hermite mode by `exp (-n * t)`. -/
noncomputable def mehlerL2Op (t : ℝ≥0) :
    Lp ℝ 2 (gaussianReal 0 1) →L[ℝ] Lp ℝ 2 (gaussianReal 0 1) :=
  let m : ℕ → ℝ := fun n ↦ Real.exp (-(n : ℝ) * (t : ℝ))
  have hm_le : ∀ n : ℕ, |m n| ≤ 1 := fun n ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [Nat.cast_nonneg (α := ℝ) n, t.coe_nonneg]
  let mulCLM : ℓ²(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun n ↦ m n * f n, (lp.memℓp f).mono' fun n ↦ by
          change ‖m n * f n‖ ≤ ‖f n‖; rw [norm_mul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (hm_le n) (norm_nonneg _)).trans_eq (one_mul _)⟩
        map_add' := fun f g ↦ by ext n; exact mul_add (m n) (f n) (g n)
        map_smul' := fun c f ↦ by ext n; simp [mul_left_comm] }
      1 fun f ↦ by
        rw [one_mul]; refine lp.norm_mono two_ne_zero fun n ↦ ?_
        change ‖m n * f n‖ ≤ ‖f n‖; rw [norm_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (hm_le n) (norm_nonneg _)).trans_eq (one_mul _)
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (mulCLM.comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

private lemma repr_mehlerL2Op (t : ℝ≥0) (f : Lp ℝ 2 γ) (n : ℕ) :
    (TauCeti.gaussianHermiteHilbertBasis ℝ).repr (mehlerL2Op t f) n =
      Real.exp (-(n : ℝ) * (t : ℝ)) * (TauCeti.gaussianHermiteHilbertBasis ℝ).repr f n := by
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  have hsymm : ∀ g : ℓ²(ℕ, ℝ),
      b.repr (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap g) = g :=
    fun g ↦ b.repr.apply_symm_apply g
  dsimp only [mehlerL2Op, ContinuousLinearMap.comp_apply]; rw [hsymm]; rfl

private lemma mehlerL2Op_zero : mehlerL2Op 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 γ) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply (TauCeti.gaussianHermiteHilbertBasis ℝ).repr.injective; ext n
  rw [repr_mehlerL2Op]
  simp

private lemma mehlerL2Op_add (s t : ℝ≥0) :
    mehlerL2Op (s + t) = (mehlerL2Op s).comp (mehlerL2Op t) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  apply (TauCeti.gaussianHermiteHilbertBasis ℝ).repr.injective; ext n
  simp only [ContinuousLinearMap.comp_apply, repr_mehlerL2Op, NNReal.coe_add, ← mul_assoc,
    ← Real.exp_add]
  congr 2; ring

private lemma norm_mehlerL2Op_le_one (t : ℝ≥0) : ‖mehlerL2Op t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul, ← (TauCeti.gaussianHermiteHilbertBasis ℝ).repr.norm_map (mehlerL2Op t f),
    ← (TauCeti.gaussianHermiteHilbertBasis ℝ).repr.norm_map f]
  refine lp.norm_mono two_ne_zero fun n ↦ ?_
  rw [repr_mehlerL2Op, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(n : ℝ) * (t : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Nat.cast_nonneg (α := ℝ) n, t.coe_nonneg]
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)).trans_eq (one_mul _)

private lemma mehlerL2Op_basis (t : ℝ≥0) (n : ℕ) :
    mehlerL2Op t (TauCeti.gaussianHermiteHilbertBasis ℝ n) =
      Real.exp (-(n : ℝ) * (t : ℝ)) • TauCeti.gaussianHermiteHilbertBasis ℝ n := by
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  apply b.repr.injective; ext m
  rw [repr_mehlerL2Op, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal m n]
  split_ifs with hmn
  · subst hmn; ring
  · simp

private lemma dense_span_hermiteBasis :
    Dense ((Submodule.span ℝ (Set.range (TauCeti.gaussianHermiteHilbertBasis ℝ)) :
      Submodule ℝ (Lp ℝ 2 γ)) : Set (Lp ℝ 2 γ)) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    (TauCeti.gaussianHermiteHilbertBasis ℝ).dense_span]
  rfl

private lemma continuousAt_zero_mehlerL2Op_on_span :
    ∀ x ∈ ((Submodule.span ℝ (Set.range (TauCeti.gaussianHermiteHilbertBasis ℝ)) :
      Submodule ℝ (Lp ℝ 2 γ)) : Set (Lp ℝ 2 γ)),
      ContinuousAt (fun t : ℝ≥0 ↦ mehlerL2Op t x) 0 := by
  intro x hx
  change x ∈ Submodule.span ℝ (Set.range (TauCeti.gaussianHermiteHilbertBasis ℝ)) at hx
  refine Submodule.span_induction (p := fun y _ ↦ ContinuousAt (fun t : ℝ≥0 ↦ mehlerL2Op t y) 0)
    (fun y hy ↦ ?_) (by simp [ContinuousAt])
    (fun y z _ _ hy hz ↦ ?_)
    (fun c y _ hy ↦ ?_) hx
  · rcases hy with ⟨n, rfl⟩
    have hfn : (fun t : ℝ≥0 ↦ mehlerL2Op t (TauCeti.gaussianHermiteHilbertBasis ℝ n)) =
        fun t : ℝ≥0 ↦ Real.exp (-(n : ℝ) * (t : ℝ)) • TauCeti.gaussianHermiteHilbertBasis ℝ n :=
      funext fun t ↦ mehlerL2Op_basis t n
    rw [hfn]
    exact ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
      continuous_const).continuousAt
  · have hfn : (fun t : ℝ≥0 ↦ mehlerL2Op t (y + z)) =
        fun t : ℝ≥0 ↦ mehlerL2Op t y + mehlerL2Op t z := funext fun t ↦ map_add _ y z
    rw [hfn]; exact ContinuousAt.add hy hz
  · have hfn : (fun t : ℝ≥0 ↦ mehlerL2Op t (c • y)) =
        fun t : ℝ≥0 ↦ c • mehlerL2Op t y := funext fun t ↦ map_smul _ c y
    rw [hfn]; exact ContinuousAt.const_smul hy c

/-- The one-dimensional Ornstein–Uhlenbeck / Mehler $C_0$-semigroup on
`Lp ℝ 2 (gaussianReal 0 1)`. -/
noncomputable def mehlerL2Semigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup (Lp ℝ 2 (gaussianReal 0 1)) :=
  TauCeti.Semigroups.StronglyContinuousSemigroup.ofDense mehlerL2Op mehlerL2Op_zero mehlerL2Op_add
    ⟨1, zero_lt_one, 1, fun t _ ↦ norm_mehlerL2Op_le_one t⟩ dense_span_hermiteBasis
    continuousAt_zero_mehlerL2Op_on_span

/-- Operator evaluation `mehlerL2Semigroup t = mehlerL2Op t` (`t : ℝ≥0`). -/
theorem mehlerL2Semigroup_apply (t : ℝ≥0) : mehlerL2Semigroup t = mehlerL2Op t := by
  rw [mehlerL2Semigroup, TauCeti.Semigroups.StronglyContinuousSemigroup.ofDense_apply]

/-- Contraction bound `‖mehlerL2Semigroup t‖ ≤ 1` for all `t : ℝ≥0`. -/
theorem norm_mehlerL2Semigroup_le_one (t : ℝ≥0) : ‖mehlerL2Semigroup t‖ ≤ 1 := by
  rw [mehlerL2Semigroup_apply]
  exact norm_mehlerL2Op_le_one t

/-- Hermite coordinates of `mehlerL2Semigroup t f`. -/
theorem gaussianHermiteHilbertBasis_repr_mehlerL2Semigroup
    (t : ℝ≥0) (f : Lp ℝ 2 (gaussianReal 0 1)) (n : ℕ) :
    (TauCeti.gaussianHermiteHilbertBasis ℝ).repr (mehlerL2Semigroup t f) n =
      Real.exp (-(n : ℝ) * (t : ℝ)) * (TauCeti.gaussianHermiteHilbertBasis ℝ).repr f n := by
  rw [mehlerL2Semigroup_apply]; exact repr_mehlerL2Op t f n

/-- Eigenfunction action of `mehlerL2Semigroup` on `gaussianHermiteHilbertBasis ℝ n`. -/
@[simp]
theorem mehlerL2Semigroup_gaussianHermiteHilbertBasis (t : ℝ≥0) (n : ℕ) :
    mehlerL2Semigroup t (TauCeti.gaussianHermiteHilbertBasis ℝ n) =
      Real.exp (-(n : ℝ) * (t : ℝ)) • TauCeti.gaussianHermiteHilbertBasis ℝ n := by
  rw [mehlerL2Semigroup_apply]; exact mehlerL2Op_basis t n

private lemma basis_zero_eq_const_one :
    TauCeti.gaussianHermiteHilbertBasis ℝ 0 = Lp.const 2 γ (1 : ℝ) := by
  ext1
  filter_upwards [TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ 0, Lp.coeFn_const 2 γ (1 : ℝ)] with
    x hx hc
  rw [hx, hc, Function.const_apply]
  simp

private lemma repr_zero_eq_integral (f : Lp ℝ 2 γ) :
    (TauCeti.gaussianHermiteHilbertBasis ℝ).repr f 0 = ∫ x, f x ∂γ := by
  rw [TauCeti.gaussianHermiteHilbertBasis_repr_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp

private lemma mehler_congr_ae {t : ℝ} (ht : 0 ≤ t) {f₁ f₂ : ℝ → ℝ} (h : f₁ =ᵐ[γ] f₂) :
    TauCeti.Probability.mehler t f₁ =ᵐ[γ] TauCeti.Probability.mehler t f₂ := by
  let L : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-t) * p.1 + Real.sqrt (1 - Real.exp (-2 * t)) * p.2
  have hL : Measurable L := by fun_prop
  have hmap : (γ.prod γ).map L = γ := TauCeti.Probability.gaussianReal_map_mehler t ht
  have hprod : (fun p : ℝ × ℝ ↦ f₁ (L p)) =ᵐ[γ.prod γ] fun p ↦ f₂ (L p) := by
    have hpull : ∀ᵐ y ∂(γ.prod γ).map L, f₁ y = f₂ y := by rwa [hmap]
    exact ae_of_ae_map hL.aemeasurable hpull
  have hsec := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [hsec] with x hx
  rw [TauCeti.Probability.mehler_def, TauCeti.Probability.mehler_def]
  exact integral_congr_ae hx

private lemma mehler_sq_le_pt {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f γ) (hf2 : Integrable (fun y ↦ f y ^ 2) γ) (x : ℝ) :
    (TauCeti.Probability.mehler t f x) ^ 2 ≤
      TauCeti.Probability.mehler t (fun y ↦ f y ^ 2) x := by
  have hf_int : Integrable f γ := by
    have hm : MemLp f 2 γ := (memLp_two_iff_integrable_sq hf_meas).mpr hf2
    exact memLp_one_iff_integrable.mp (hm.mono_exponent (p := 1) one_le_two)
  set φ : ℝ → ℝ := fun y ↦ Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * y
  have hφ1 : Integrable (fun y ↦ f (φ y)) γ :=
    TauCeti.Probability.integrable_mehler_section_of_integrable ht x hf_int
  have hφ2 : Integrable (fun y ↦ f (φ y) ^ 2) γ :=
    TauCeti.Probability.integrable_mehler_section_of_integrable ht x hf2
  set m := ∫ y, f (φ y) ∂γ
  have hnonneg : 0 ≤ ∫ y, (f (φ y) - m) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp_sq : (fun y ↦ (f (φ y) - m) ^ 2) =
      fun y ↦ f (φ y) ^ 2 - (2 * m * f (φ y) - m ^ 2) := by ext y; ring
  have hint_lin : Integrable (fun y ↦ 2 * m * f (φ y) - m ^ 2) γ :=
    (hφ1.const_mul (2 * m)).sub (integrable_const _)
  rw [hexp_sq, integral_sub hφ2 hint_lin,
    integral_sub (hφ1.const_mul (2 * m)) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnonneg
  rw [TauCeti.Probability.mehler_def, TauCeti.Probability.mehler_def]
  change m ^ 2 ≤ ∫ y, f (φ y) ^ 2 ∂γ
  nlinarith

private lemma integral_mehler_sq_le {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 γ) :
    ∫ x, (TauCeti.Probability.mehler t f x) ^ 2 ∂γ ≤ ‖f‖ ^ 2 := by
  have hf2 : Integrable (fun y ↦ f y ^ 2) γ := (Lp.memLp f).integrable_sq
  have h_ae_meas : AEStronglyMeasurable (TauCeti.Probability.mehler t f) γ :=
    (TauCeti.Probability.integrable_mehler t ht (integrable_of_lp2_γ f)).aestronglyMeasurable
  have hle_pt : ∀ x, (TauCeti.Probability.mehler t f x) ^ 2 ≤
      TauCeti.Probability.mehler t (fun y ↦ f y ^ 2) x :=
    mehler_sq_le_pt ht (Lp.aestronglyMeasurable f) hf2
  have hm_int : Integrable (TauCeti.Probability.mehler t (fun y ↦ f y ^ 2)) γ :=
    TauCeti.Probability.integrable_mehler t ht hf2
  have hsq_int : Integrable (fun x ↦ (TauCeti.Probability.mehler t f x) ^ 2) γ :=
    hm_int.mono' (h_ae_meas.pow 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle_pt x)
  calc ∫ x, (TauCeti.Probability.mehler t f x) ^ 2 ∂γ
      ≤ ∫ x, TauCeti.Probability.mehler t (fun y ↦ f y ^ 2) x ∂γ :=
        integral_mono hsq_int hm_int hle_pt
    _ = ∫ x, f x ^ 2 ∂γ := TauCeti.Probability.integral_mehler t ht hf2
    _ = ‖f‖ ^ 2 := (norm_sq_eq_integral_sq_γ f).symm

private lemma memLp_mehler_two {t : ℝ} (ht : 0 ≤ t) (f : Lp ℝ 2 γ) :
    MemLp (TauCeti.Probability.mehler t f) 2 γ := by
  have hf2 : Integrable (fun y ↦ f y ^ 2) γ := (Lp.memLp f).integrable_sq
  have h_ae_meas : AEStronglyMeasurable (TauCeti.Probability.mehler t f) γ :=
    (TauCeti.Probability.integrable_mehler t ht (integrable_of_lp2_γ f)).aestronglyMeasurable
  have hm_int : Integrable (TauCeti.Probability.mehler t (fun y ↦ f y ^ 2)) γ :=
    TauCeti.Probability.integrable_mehler t ht hf2
  exact (memLp_two_iff_integrable_sq h_ae_meas).mpr
    (hm_int.mono' (h_ae_meas.pow 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact mehler_sq_le_pt ht (Lp.aestronglyMeasurable f) hf2 x))

private noncomputable def mehlerIntegralLM (t : ℝ≥0) : Lp ℝ 2 γ →ₗ[ℝ] Lp ℝ 2 γ where
  toFun f := (memLp_mehler_two t.coe_nonneg f).toLp (TauCeti.Probability.mehler t f)
  map_add' f g := by
    ext1
    have hadd_ae : TauCeti.Probability.mehler t (f + g : Lp ℝ 2 γ) =ᵐ[γ]
        TauCeti.Probability.mehler t (fun x ↦ f x + g x) :=
      mehler_congr_ae t.coe_nonneg (Lp.coeFn_add f g)
    filter_upwards [(memLp_mehler_two t.coe_nonneg (f + g)).coeFn_toLp, hadd_ae,
      Lp.coeFn_add ((memLp_mehler_two t.coe_nonneg f).toLp _)
        ((memLp_mehler_two t.coe_nonneg g).toLp _),
      (memLp_mehler_two t.coe_nonneg f).coeFn_toLp,
      (memLp_mehler_two t.coe_nonneg g).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, h4, h5]
    exact TauCeti.Probability.mehler_add t x
      (TauCeti.Probability.integrable_mehler_section_of_integrable t.coe_nonneg x
        (integrable_of_lp2_γ f))
      (TauCeti.Probability.integrable_mehler_section_of_integrable t.coe_nonneg x
        (integrable_of_lp2_γ g))
  map_smul' c f := by
    ext1
    have hsm_ae : TauCeti.Probability.mehler t (c • f : Lp ℝ 2 γ) =ᵐ[γ]
        TauCeti.Probability.mehler t (fun x ↦ c * f x) :=
      mehler_congr_ae t.coe_nonneg ((Lp.coeFn_smul c f).mono fun _ hx ↦ hx)
    filter_upwards [(memLp_mehler_two t.coe_nonneg (c • f)).coeFn_toLp, hsm_ae,
      Lp.coeFn_smul c ((memLp_mehler_two t.coe_nonneg f).toLp _),
      (memLp_mehler_two t.coe_nonneg f).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, smul_eq_mul, h4,
      TauCeti.Probability.mehler_const_mul]

private noncomputable def mehlerIntegralCLM (t : ℝ≥0) : Lp ℝ 2 γ →L[ℝ] Lp ℝ 2 γ :=
  (mehlerIntegralLM t).mkContinuous 1 fun f ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_integral_sq_γ]
    have hcoe : (mehlerIntegralLM t f : ℝ → ℝ) =ᵐ[γ] TauCeti.Probability.mehler t f :=
      (memLp_mehler_two t.coe_nonneg f).coeFn_toLp
    have heq : ∫ x, (mehlerIntegralLM t f x) ^ 2 ∂γ =
        ∫ x, (TauCeti.Probability.mehler t f x) ^ 2 ∂γ :=
      integral_congr_ae (hcoe.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
    rw [heq]
    exact integral_mehler_sq_le t.coe_nonneg f

private lemma mehlerL2Op_eq_mehlerIntegralCLM (t : ℝ≥0) :
    mehlerL2Op t = mehlerIntegralCLM t := by
  have h_on_basis : ∀ n : ℕ, mehlerL2Op t (TauCeti.gaussianHermiteHilbertBasis ℝ n) =
      mehlerIntegralCLM t (TauCeti.gaussianHermiteHilbertBasis ℝ n) := fun n ↦ by
    rw [mehlerL2Op_basis]
    ext1
    have hb_ae : (TauCeti.gaussianHermiteHilbertBasis ℝ n : ℝ → ℝ) =ᵐ[γ]
        fun x ↦ (Real.sqrt (n.factorial : ℝ))⁻¹ * aeval x (hermite n) :=
      (TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ n).mono fun x hx ↦ by
        rw [hx]; simp [div_eq_mul_inv, mul_comm]
    have hm_ae := mehler_congr_ae t.coe_nonneg hb_ae
    have hclm_ae : (mehlerIntegralCLM t (TauCeti.gaussianHermiteHilbertBasis ℝ n) : ℝ → ℝ) =ᵐ[γ]
        TauCeti.Probability.mehler t (TauCeti.gaussianHermiteHilbertBasis ℝ n) :=
      (memLp_mehler_two t.coe_nonneg _).coeFn_toLp
    filter_upwards [Lp.coeFn_smul (Real.exp (-(n : ℝ) * (t : ℝ)))
        (TauCeti.gaussianHermiteHilbertBasis ℝ n), hb_ae, hclm_ae, hm_ae] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, h4,
      TauCeti.Probability.mehler_const_mul,
      TauCeti.Probability.mehler_aeval_hermite n t.coe_nonneg x]
    ring
  have hclosed := isClosed_eq (mehlerL2Op t).continuous (mehlerIntegralCLM t).continuous
  have hspan : ∀ x ∈ Submodule.span ℝ (Set.range (TauCeti.gaussianHermiteHilbertBasis ℝ)),
      mehlerL2Op t x = mehlerIntegralCLM t x := fun x hx ↦
    Submodule.span_induction
      (fun y hy ↦ by rcases hy with ⟨n, rfl⟩; exact h_on_basis n)
      (by simp)
      (fun y z _ _ hy hz ↦ by rw [map_add, map_add, hy, hz])
      (fun c y _ hy ↦ by rw [map_smul, map_smul, hy]) hx
  have huniv := hclosed.closure_subset_iff.mpr hspan
  rw [dense_span_hermiteBasis.closure_eq] at huniv
  ext1 f; exact huniv (Set.mem_univ f)

/-- Almost-everywhere agreement between `mehlerL2Semigroup t f` and `TauCeti.Probability.mehler t f`
for `t : ℝ≥0`. -/
theorem coeFn_mehlerL2Semigroup (t : ℝ≥0) (f : Lp ℝ 2 (gaussianReal 0 1)) :
    (mehlerL2Semigroup t f : ℝ → ℝ) =ᵐ[gaussianReal 0 1] TauCeti.Probability.mehler t f := by
  rw [mehlerL2Semigroup_apply, mehlerL2Op_eq_mehlerIntegralCLM]
  exact (memLp_mehler_two t.coe_nonneg f).coeFn_toLp

/-- Almost-everywhere agreement between `mehlerL2Semigroup.realOperator t f` and
`TauCeti.Probability.mehler t f` for `0 ≤ t`. -/
theorem mehlerL2Semigroup_realOperator_ae {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ 2 (gaussianReal 0 1)) :
    (mehlerL2Semigroup.realOperator t f : ℝ → ℝ) =ᵐ[gaussianReal 0 1]
      TauCeti.Probability.mehler t f := by
  rw [mehlerL2Semigroup.realOperator_def]
  simpa only [Real.coe_toNNReal t ht] using coeFn_mehlerL2Semigroup t.toNNReal f

/-- Self-adjointness of `mehlerL2Semigroup` on `Lp ℝ 2 (gaussianReal 0 1)`. -/
theorem isSelfAdjointSemigroup_mehlerL2Semigroup :
    IsSelfAdjointSemigroup mehlerL2Semigroup := by
  rw [isSelfAdjointSemigroup_def]
  intro t f g
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  rw [← b.repr.inner_map_map (mehlerL2Semigroup t f) g,
    ← b.repr.inner_map_map f (mehlerL2Semigroup t g), lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (b.repr g n) * (b.repr (mehlerL2Semigroup t f) n) =
    (b.repr (mehlerL2Semigroup t g) n) * (b.repr f n)
  rw [gaussianHermiteHilbertBasis_repr_mehlerL2Semigroup,
    gaussianHermiteHilbertBasis_repr_mehlerL2Semigroup]
  ring

/-- Markov property of `mehlerL2Semigroup` on `Lp ℝ 2 (gaussianReal 0 1)`. -/
theorem isMarkovL2Semigroup_mehlerL2Semigroup :
    IsMarkovL2Semigroup mehlerL2Semigroup := by
  rw [isMarkovL2Semigroup_def]
  refine ⟨fun t f hf ↦ ?_, fun t ↦ ?_⟩
  · have hmax : (f : ℝ → ℝ) =ᵐ[γ] fun x ↦ max (f x) 0 :=
      hf.mono fun x hx ↦ (max_eq_left hx).symm
    filter_upwards [coeFn_mehlerL2Semigroup t f, mehler_congr_ae t.coe_nonneg hmax] with x h1 h2
    rw [Pi.zero_apply, h1, h2]
    exact TauCeti.Probability.mehler_nonneg t (fun z ↦ le_max_right _ _) x
  · rw [← basis_zero_eq_const_one, mehlerL2Semigroup_gaussianHermiteHilbertBasis]
    simp

/-- Spectral gap `IsSpectralGap mehlerL2Semigroup 1` on `Lp ℝ 2 (gaussianReal 0 1)`. -/
theorem isSpectralGap_mehlerL2Semigroup : IsSpectralGap mehlerL2Semigroup 1 := by
  rw [isSpectralGap_def]
  refine ⟨zero_le_one, fun f hf t ↦ ?_⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)), mul_pow]
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  have hc0 : b.repr f 0 = 0 := by rwa [repr_zero_eq_integral]
  have hsum_lhs : HasSum (fun n : ℕ ↦ ‖b.repr (mehlerL2Semigroup t f) n‖ ^ 2)
      (‖mehlerL2Semigroup t f‖ ^ 2) := by
    simpa only [b.repr_apply_apply] using b.hasSum_norm_inner_sq (mehlerL2Semigroup t f)
  have hsum_rhs : HasSum (fun n : ℕ ↦ Real.exp (-1 * (t : ℝ)) ^ 2 * ‖b.repr f n‖ ^ 2)
      (Real.exp (-1 * (t : ℝ)) ^ 2 * ‖f‖ ^ 2) := by
    have hp : HasSum (fun n : ℕ ↦ ‖b.repr f n‖ ^ 2) (‖f‖ ^ 2) := by
      simpa only [b.repr_apply_apply] using b.hasSum_norm_inner_sq f
    exact hp.mul_left _
  refine hasSum_le (fun n ↦ ?_) hsum_lhs hsum_rhs
  rw [gaussianHermiteHilbertBasis_repr_mehlerL2Semigroup, norm_mul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hc0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  · have hexp : Real.exp (-(n : ℝ) * (t : ℝ)) ^ 2 ≤ Real.exp (-1 * (t : ℝ)) ^ 2 := by
      rw [sq, sq, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith [t.coe_nonneg]
    exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)

private lemma mehlerL2Semigroup_le_one_of_isSpectralGap {lam : ℝ}
    (hlam : IsSpectralGap mehlerL2Semigroup lam) : lam ≤ 1 := by
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  let e₁ := b 1
  have he₁_int : ∫ x, e₁ x ∂γ = 0 := by
    rw [← repr_zero_eq_integral, b.repr_apply_apply e₁ 0,
      orthonormal_iff_ite.mp b.orthonormal 0 1]
    simp
  have he₁_norm : ‖e₁‖ = 1 := b.orthonormal.1 1
  have h1 := (isSpectralGap_def _ _).mp hlam |>.2 e₁ he₁_int 1
  rw [mehlerL2Semigroup_gaussianHermiteHilbertBasis, norm_smul, Real.norm_of_nonneg
    (Real.exp_nonneg _), he₁_norm, mul_one, mul_one, NNReal.coe_one, mul_one, Nat.cast_one,
    Real.exp_le_exp] at h1
  linarith

/-- Optimal spectral gap `l2SpectralGap mehlerL2Semigroup = 1`. -/
theorem l2SpectralGap_mehlerL2Semigroup : l2SpectralGap mehlerL2Semigroup = 1 := by
  rw [l2SpectralGap_def]
  exact le_antisymm
    (csSup_le ⟨1, isSpectralGap_mehlerL2Semigroup⟩ fun _ h ↦
      mehlerL2Semigroup_le_one_of_isSpectralGap h)
    (le_csSup ⟨1, fun _ h ↦ mehlerL2Semigroup_le_one_of_isSpectralGap h⟩
      isSpectralGap_mehlerL2Semigroup)

/-- $L^2(\gamma)$-ergodicity `mehlerL2Semigroup.realOperator t f → Lp.const 2 γ (∫ f ∂γ)` as
`t → ∞`. -/
theorem tendsto_mehlerL2Semigroup_atTop (f : Lp ℝ 2 (gaussianReal 0 1)) :
    Tendsto (fun t : ℝ ↦ mehlerL2Semigroup.realOperator t f) atTop
      (𝓝 (Lp.const 2 (gaussianReal 0 1) (∫ x, f x ∂gaussianReal 0 1))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c := ∫ x, f x ∂γ
  let g : Lp ℝ 2 γ := f - Lp.const 2 γ c
  have hc_ae : (Lp.const 2 γ c : ℝ → ℝ) =ᵐ[γ] fun _ ↦ c := Lp.coeFn_const 2 γ c
  have hg_int : ∫ x, g x ∂γ = 0 := by
    rw [integral_congr_ae (Lp.coeFn_sub f (Lp.const 2 γ c))]
    change ∫ x, f x - Lp.const 2 γ c x ∂γ = 0
    rw [integral_sub (integrable_of_lp2_γ f) (integrable_of_lp2_γ _),
      integral_congr_ae hc_ae, integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hbound : ∀ᶠ t : ℝ in atTop,
      ‖mehlerL2Semigroup.realOperator t f - Lp.const 2 γ c‖ ≤ Real.exp (-t) * ‖g‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hsub : mehlerL2Semigroup.realOperator t f - Lp.const 2 γ c =
        mehlerL2Semigroup.realOperator t g := by
      dsimp only [g]
      rw [map_sub, isMarkovL2Semigroup_mehlerL2Semigroup.realOperator_const t c]
    rw [hsub, mehlerL2Semigroup.realOperator_def]
    have hg_gap := (isSpectralGap_def _ _).mp isSpectralGap_mehlerL2Semigroup |>.2 g hg_int
      t.toNNReal
    simpa only [Real.coe_toNNReal t ht, neg_one_mul] using hg_gap
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t) * ‖g‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hexp0.mul_const ‖g‖
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

end MehlerL2Semigroup

/-! ### 2. Infinitesimal generator and carré du champ on `HasPolyGrowthC3` -/

section HasPolyGrowthC3

private noncomputable abbrev γ' : Measure ℝ := gaussianReal 0 1

/-- Predicate `HasPolyGrowthC3 u`: `u ∈ C^3(ℝ)` with polynomially bounded derivatives up to order
three. -/
def HasPolyGrowthC3 (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 u ∧
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ n ≤ 3, ∀ x : ℝ, |iteratedDeriv n u x| ≤ C * (1 + |x|) ^ k

/-- Definitional unfolding of `HasPolyGrowthC3`. -/
lemma hasPolyGrowthC3_def (u : ℝ → ℝ) :
    HasPolyGrowthC3 u ↔
      ContDiff ℝ 3 u ∧
        ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
          ∀ n ≤ 3, ∀ x : ℝ, |iteratedDeriv n u x| ≤ C * (1 + |x|) ^ k := by
  rfl

private lemma one_add_abs_pos (x : ℝ) : 0 < 1 + |x| := by
  linarith [abs_nonneg x]

private lemma one_le_one_add_abs (x : ℝ) : 1 ≤ 1 + |x| := by
  linarith [abs_nonneg x]

private lemma contDiff_deriv_of_succ {n : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f) : ContDiff ℝ (n : WithTop ℕ∞) (deriv f) :=
  (contDiff_succ_iff_deriv.mp hf).2.2

private lemma integrable_one_add_abs_pow (m : ℕ) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ m) γ' := by
  refine (((integrable_const (1 : ℝ)).add
    (TauCeti.integrable_pow_gaussianReal 0 1 (2 * m))).const_mul ((2 : ℝ) ^ m)).mono'
    (((continuous_const.add continuous_abs).pow m).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (one_add_abs_pos x).le _), Pi.add_apply]
  rcases le_or_gt |x| 1 with hx1 | hx1
  · have h1 : (1 + |x|) ^ m ≤ (2 : ℝ) ^ m :=
      pow_le_pow_left₀ (one_add_abs_pos x).le (by linarith) m
    have h2 : 0 ≤ x ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) m
    have h2m : 0 ≤ (2 : ℝ) ^ m := by positivity
    nlinarith
  · have h1 : (1 + |x|) ^ m ≤ (2 * |x|) ^ m :=
      pow_le_pow_left₀ (one_add_abs_pos x).le (by linarith) m
    have h2 : |x| ^ m ≤ (|x| ^ m) ^ 2 := by
      have hp : 1 ≤ |x| ^ m := one_le_pow₀ hx1.le
      nlinarith
    have h3 : (|x| ^ m) ^ 2 = x ^ (2 * m) := by
      rw [← pow_mul, mul_comm m 2, pow_mul, sq_abs, ← pow_mul]
    calc (1 + |x|) ^ m ≤ (2 : ℝ) ^ m * |x| ^ m := by rwa [mul_pow] at h1
      _ ≤ (2 : ℝ) ^ m * x ^ (2 * m) :=
          mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)
      _ ≤ (2 : ℝ) ^ m * (1 + x ^ (2 * m)) := by
          linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]

private lemma memLp_two_of_le_one_add_abs_pow {g : ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} {k : ℕ} (hb : ∀ x, |g x| ≤ C * (1 + |x|) ^ k) :
    MemLp g 2 γ' := by
  refine (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr ?_
  refine ((integrable_one_add_abs_pow (2 * k)).const_mul (C ^ 2)).mono'
    (hg.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  calc |g x| ^ 2 ≤ (C * (1 + |x|) ^ k) ^ 2 := h1
    _ = C ^ 2 * (1 + |x|) ^ (2 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 2]

/-- Every `HasPolyGrowthC3` function belongs to `MemLp _ 2 (gaussianReal 0 1)`. -/
theorem memLp_of_hasPolyGrowthC3 {u : ℝ → ℝ} (hu : HasPolyGrowthC3 u) :
    MemLp u 2 (gaussianReal 0 1) := by
  obtain ⟨hcd, C, k, _, hb⟩ := (hasPolyGrowthC3_def u).mp hu
  exact memLp_two_of_le_one_add_abs_pow hcd.continuous (C := C) (k := k) fun x ↦ by
    simpa only [iteratedDeriv_zero] using hb 0 (by omega) x

/-- For `HasPolyGrowthC3 u`, the formal generator `x ↦ deriv (deriv u) x - x * deriv u x` belongs to
`MemLp _ 2 (gaussianReal 0 1)`. -/
theorem memLp_generator_of_hasPolyGrowthC3 {u : ℝ → ℝ} (hu : HasPolyGrowthC3 u) :
    MemLp (fun x ↦ deriv (deriv u) x - x * deriv u x) 2 (gaussianReal 0 1) := by
  obtain ⟨hcd, C, k, hC, hb⟩ := (hasPolyGrowthC3_def u).mp hu
  have h1 : ContDiff ℝ 1 (deriv u) := contDiff_deriv_of_succ (n := 1) (hcd.of_le (by norm_num))
  have hcont : Continuous (fun x ↦ deriv (deriv u) x - x * deriv u x) :=
    (h1.continuous_deriv le_rfl).sub (continuous_id.mul h1.continuous)
  refine memLp_two_of_le_one_add_abs_pow hcont (C := C + C) (k := k + 1) fun x ↦ ?_
  have hd1 : |deriv u x| ≤ C * (1 + |x|) ^ k := by
    simpa only [iteratedDeriv_one] using hb 1 (by omega) x
  have hd2 : |deriv (deriv u) x| ≤ C * (1 + |x|) ^ k := by
    have h2 : iteratedDeriv 2 u x = deriv (deriv u) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [h2] using hb 2 (by omega) x
  have hk1 : (1 + |x|) ^ k ≤ (1 + |x|) ^ (k + 1) :=
    pow_le_pow_right₀ (one_le_one_add_abs x) (Nat.le_succ k)
  have hx_le : |x * deriv u x| ≤ C * (1 + |x|) ^ (k + 1) := by
    rw [abs_mul]
    calc |x| * |deriv u x| ≤ (1 + |x|) * (C * (1 + |x|) ^ k) :=
          mul_le_mul (by linarith) hd1 (abs_nonneg _) (one_add_abs_pos x).le
      _ = C * (1 + |x|) ^ (k + 1) := by ring
  calc |deriv (deriv u) x - x * deriv u x|
      ≤ |deriv (deriv u) x| + |x * deriv u x| := abs_sub _ _
    _ ≤ C * (1 + |x|) ^ (k + 1) + C * (1 + |x|) ^ (k + 1) :=
        add_le_add (hd2.trans (mul_le_mul_of_nonneg_left hk1 hC)) hx_le
    _ = (C + C) * (1 + |x|) ^ (k + 1) := by ring

/-- `HasPolyGrowthC3` is closed under pointwise multiplication (`u * v`). -/
theorem hasPolyGrowthC3_mul {u v : ℝ → ℝ} (hu : HasPolyGrowthC3 u) (hv : HasPolyGrowthC3 v) :
    HasPolyGrowthC3 (fun x ↦ u x * v x) := by
  obtain ⟨hcu, Cu, ku, hCu, hbu⟩ := (hasPolyGrowthC3_def u).mp hu
  obtain ⟨hcv, Cv, kv, hCv, hbv⟩ := (hasPolyGrowthC3_def v).mp hv
  rw [hasPolyGrowthC3_def]
  refine ⟨hcu.mul hcv, 8 * Cu * Cv, ku + kv, by positivity, fun n hn x ↦ ?_⟩
  have hleib := iteratedDeriv_mul (x := x) (n := n)
    ((hcu.of_le (by exact_mod_cast hn)).contDiffAt)
    ((hcv.of_le (by exact_mod_cast hn)).contDiffAt)
  change |iteratedDeriv n (u * v) x| ≤ 8 * Cu * Cv * (1 + |x|) ^ (ku + kv)
  rw [hleib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1),
      |(n.choose i : ℝ) * iteratedDeriv i u x * iteratedDeriv (n - i) v x| ≤
        (n.choose i : ℝ) * (Cu * Cv * (1 + |x|) ^ (ku + kv)) := fun i hi ↦ by
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc |iteratedDeriv i u x| * |iteratedDeriv (n - i) v x|
        ≤ (Cu * (1 + |x|) ^ ku) * (Cv * (1 + |x|) ^ kv) :=
          mul_le_mul (hbu i (hi_le.trans hn) x) (hbv (n - i) (by omega) x)
            (abs_nonneg _) (mul_nonneg hCu (pow_nonneg (one_add_abs_pos x).le _))
      _ = Cu * Cv * (1 + |x|) ^ (ku + kv) := by rw [pow_add]; ring
  calc ∑ i ∈ Finset.range (n + 1),
        |(n.choose i : ℝ) * iteratedDeriv i u x * iteratedDeriv (n - i) v x|
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Cu * Cv * (1 + |x|) ^ (ku + kv)) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * (Cu * Cv * (1 + |x|) ^ (ku + kv)) := by
        rw [← Finset.sum_mul]
    _ ≤ 8 * (Cu * Cv * (1 + |x|) ^ (ku + kv)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hsum]
        have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ one_le_two hn
        norm_num at h2n ⊢; exact h2n
    _ = 8 * Cu * Cv * (1 + |x|) ^ (ku + kv) := by ring

/-- Every polynomial `x ↦ p.eval x` satisfies `HasPolyGrowthC3`. -/
theorem hasPolyGrowthC3_eval_poly (p : ℝ[X]) : HasPolyGrowthC3 (fun x ↦ p.eval x) := by
  rw [hasPolyGrowthC3_def]
  have hpoly_bound : ∀ q : ℝ[X], ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |q.eval x| ≤
      C * (1 + |x|) ^ q.natDegree := fun q ↦ by
    refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|,
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |x| ^ i ≤ (1 + |x|) ^ i := pow_le_pow_left₀ (abs_nonneg x) (by linarith) i
      _ ≤ (1 + |x|) ^ q.natDegree :=
        pow_le_pow_right₀ (one_le_one_add_abs x) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  choose Cq hCq_nn hCq using fun n : ℕ ↦ hpoly_bound (Polynomial.derivative^[n] p)
  refine ⟨Polynomial.contDiff_eval p 3, Cq 0 + Cq 1 + Cq 2 + Cq 3, p.natDegree,
    by linarith [hCq_nn 0, hCq_nn 1, hCq_nn 2, hCq_nn 3], fun n hn x ↦ ?_⟩
  rw [Polynomial.iteratedDeriv_eval p n x]
  have hdeg : (Polynomial.derivative^[n] p).natDegree ≤ p.natDegree := by
    clear *-
    induction n with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ', Function.comp_apply]
      exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ 1 |>.trans ih)
  have hpow : (1 + |x|) ^ (Polynomial.derivative^[n] p).natDegree ≤ (1 + |x|) ^ p.natDegree :=
    pow_le_pow_right₀ (one_le_one_add_abs x) hdeg
  have hCn : Cq n ≤ Cq 0 + Cq 1 + Cq 2 + Cq 3 := by
    interval_cases n <;> linarith [hCq_nn 0, hCq_nn 1, hCq_nn 2, hCq_nn 3]
  exact (hCq n x).trans (mul_le_mul hCn hpow
    (pow_nonneg (one_add_abs_pos x).le _)
    (by linarith [hCq_nn 0, hCq_nn 1, hCq_nn 2, hCq_nn 3]))

private lemma one_add_abs_mehler_le {t : ℝ} (ht : 0 ≤ t) (x y : ℝ) :
    1 + |Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * y| ≤
      (1 + |x|) * (1 + |y|) := by
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs1 : Real.sqrt (1 - Real.exp (-2 * t)) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [Real.exp_pos (-2 * t)]
  have h1 : |Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * y| ≤ |x| + |y| := by
    calc |Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * y|
        ≤ |Real.exp (-t) * x| + |Real.sqrt (1 - Real.exp (-2 * t)) * y| := abs_add_le _ _
      _ = Real.exp (-t) * |x| + Real.sqrt (1 - Real.exp (-2 * t)) * |y| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * |x| + 1 * |y| := add_le_add
          (mul_le_mul_of_nonneg_right he1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _))
      _ = |x| + |y| := by ring
  nlinarith [abs_nonneg x, abs_nonneg y]

private lemma one_add_abs_uIcc_mehler_le {t : ℝ} (ht : 0 ≤ t) (x y z : ℝ)
    (hz : z ∈ Set.uIcc x (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * y)) :
    1 + |z| ≤ (1 + |x|) * (1 + |y|) := by
  set w := Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-2 * t)) * y
  have hz_abs : |z| ≤ max |x| |w| := by
    have hmx : |x| ≤ max |x| |w| := le_max_left |x| |w|
    have hmw : |w| ≤ max |x| |w| := le_max_right |x| |w|
    have hnx : -max |x| |w| ≤ x := by linarith [neg_abs_le x]
    have hnw : -max |x| |w| ≤ w := by linarith [neg_abs_le w]
    have hpx : x ≤ max |x| |w| := (le_abs_self x).trans hmx
    have hpw : w ≤ max |x| |w| := (le_abs_self w).trans hmw
    rcases Set.mem_uIcc.mp hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact abs_le.mpr ⟨hnx.trans h1, h2.trans hpw⟩
    · exact abs_le.mpr ⟨hnw.trans h1, h2.trans hpx⟩
  rcases max_choice |x| |w| with hm | hm
  · rw [hm] at hz_abs
    nlinarith [abs_nonneg x, abs_nonneg y]
  · rw [hm] at hz_abs
    linarith [one_add_abs_mehler_le ht x y]

private lemma exp_neg_sub_one_add_t_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.exp (-t) - 1 + t| ≤ t ^ 2 / 2 := by
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp (-t) - 1 + t ≤ t ^ 2 / 2 := by
    have hexp_ge : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      have hs := Real.sum_le_exp_of_nonneg ht 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hs
      linarith
    have hpos : 0 < 1 + t + t ^ 2 / 2 := by positivity
    have hinv : Real.exp (-t) ≤ 1 / (1 + t + t ^ 2 / 2) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le hpos hexp_ge
    have halg : 1 / (1 + t + t ^ 2 / 2) ≤ 1 - t + t ^ 2 / 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg (t ^ 2)]
    linarith
  rw [abs_of_nonneg (by linarith)]
  exact h2

private lemma one_sub_exp_neg_le {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t := by
  refine ⟨?_, ?_⟩
  · linarith [Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)]
  · linarith [Real.add_one_le_exp (-t)]

private lemma one_sub_exp_neg_two_le {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-2 * t) ∧ 1 - Real.exp (-2 * t) ≤ 2 * t := by
  simpa only [show -(2 * t) = -2 * t by ring] using one_sub_exp_neg_le (mul_nonneg zero_le_two ht)

private lemma abs_one_sub_exp_neg_two_sub_two_t_le {t : ℝ} (ht : 0 ≤ t) :
    |(1 - Real.exp (-2 * t)) - 2 * t| ≤ 2 * t ^ 2 := by
  have h := exp_neg_sub_one_add_t_le (mul_nonneg zero_le_two ht)
  have heq : |(1 - Real.exp (-2 * t)) - 2 * t| = |Real.exp (-(2 * t)) - 1 + 2 * t| := by
    rw [show -(2 * t) = -2 * t by ring, ← abs_neg]
    congr 1; ring
  rw [heq]
  calc |Real.exp (-(2 * t)) - 1 + 2 * t| ≤ (2 * t) ^ 2 / 2 := h
    _ = 2 * t ^ 2 := by ring

private lemma mehler_sub_sub_t_mul_generator_le {u : ℝ → ℝ}
    {C : ℝ} {k : ℕ} (hcd : ContDiff ℝ 3 u) (hC : 0 ≤ C)
    (hb : ∀ n ≤ 3, ∀ x : ℝ, |iteratedDeriv n u x| ≤ C * (1 + |x|) ^ k)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (x : ℝ) :
    |(TauCeti.Probability.mehler t u x - u x) / t -
        (deriv (deriv u) x - x * deriv u x)| ≤
      20 * C * (1 + |x|) ^ (k + 3) *
        (∫ y, (1 + |y|) ^ (k + 3) ∂γ') * Real.sqrt t := by
  set a := Real.exp (-t) - 1
  set b := Real.sqrt (1 - Real.exp (-2 * t))
  set φ : ℝ → ℝ := fun y ↦ Real.exp (-t) * x + b * y
  have hu_int : Integrable u γ' :=
    memLp_one_iff_integrable.mp ((memLp_two_of_le_one_add_abs_pow hcd.continuous fun z ↦ by
      simpa only [iteratedDeriv_zero] using hb 0 (by omega) z).mono_exponent (p := 1) one_le_two)
  have hφ_int : Integrable (fun y ↦ u (φ y)) γ' :=
    TauCeti.Probability.integrable_mehler_section_of_integrable ht0.le x hu_int
  have hy1_int : Integrable (fun y : ℝ ↦ y) γ' := by
    simpa only [pow_one] using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hy2_int : Integrable (fun y : ℝ ↦ y ^ 2) γ' :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  have hy_mean : ∫ y : ℝ, y ∂γ' = 0 := integral_id_gaussianReal
  have hy_sq : ∫ y : ℝ, y ^ 2 ∂γ' = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  let c₀ : ℝ := u x + deriv u x * (a * x) + (1 / 2 : ℝ) * deriv (deriv u) x * (a * x) ^ 2
  let c₁ : ℝ := deriv u x * b + deriv (deriv u) x * (a * x * b)
  let c₂ : ℝ := (1 / 2 : ℝ) * deriv (deriv u) x * b ^ 2
  let T : ℝ → ℝ := fun y ↦ taylorWithinEval u 2 Set.univ x (φ y)
  have hT_eq : ∀ y, T y = c₀ + c₁ * y + c₂ * y ^ 2 := fun y ↦ by
    dsimp only [T, c₀, c₁, c₂]
    rw [TauCeti.taylorWithinEval_univ_two]
    have hsub : φ y - x = a * x + b * y := by dsimp [φ, a]; ring
    rw [hsub]; ring
  have hT_int : Integrable T γ' := by
    rw [funext hT_eq]
    exact ((integrable_const c₀).add (hy1_int.const_mul c₁)).add (hy2_int.const_mul c₂)
  have hT_integral : ∫ y, T y ∂γ' = u x + deriv u x * (a * x) +
      (1 / 2 : ℝ) * deriv (deriv u) x * ((a * x) ^ 2 + b ^ 2) := by
    have hsum1 : ∫ y, (c₀ + c₁ * y + c₂ * y ^ 2) ∂γ' =
        (∫ y, (c₀ + c₁ * y) ∂γ') + ∫ y, c₂ * y ^ 2 ∂γ' :=
      integral_add ((integrable_const c₀).add (hy1_int.const_mul c₁)) (hy2_int.const_mul c₂)
    have hsum2 : ∫ y, (c₀ + c₁ * y) ∂γ' = (∫ _ : ℝ, c₀ ∂γ') + ∫ y, c₁ * y ∂γ' :=
      integral_add (integrable_const c₀) (hy1_int.const_mul c₁)
    rw [funext hT_eq, hsum1, hsum2, integral_const, probReal_univ, one_smul,
      integral_const_mul, hy_mean, mul_zero, add_zero, integral_const_mul, hy_sq, mul_one]
    dsimp only [c₀, c₂]; ring
  have hrem_pt : ∀ y : ℝ, |u (φ y) - T y| ≤
      C * (1 + |x|) ^ (k + 3) * (1 + |y|) ^ (k + 3) * (2 * t * Real.sqrt t) := fun y ↦ by
    let M : ℝ := C * ((1 + |x|) * (1 + |y|)) ^ k
    have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := u) (n := 2) (M := M) (x₀ := x)
      (x := φ y) (fun z _ ↦ hcd.contDiffAt) (fun z hz ↦ by
        have h3 := hb 3 le_rfl z
        have hpow : (1 + |z|) ^ k ≤ ((1 + |x|) * (1 + |y|)) ^ k :=
          pow_le_pow_left₀ (one_add_abs_pos z).le
            (one_add_abs_uIcc_mehler_le ht0.le x y z (Set.uIoo_subset_uIcc_self hz)) k
        exact h3.trans (mul_le_mul_of_nonneg_left hpow hC))
    have ha_abs : |a| ≤ t := by
      dsimp [a]
      rw [abs_of_nonpos (by linarith [(one_sub_exp_neg_le ht0.le).1])]
      linarith [(one_sub_exp_neg_le ht0.le).2]
    have hb_le : b ≤ Real.sqrt 2 * Real.sqrt t := by
      dsimp [b]
      rw [← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt (one_sub_exp_neg_two_le ht0.le).2
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have ht_le_sqrt : t ≤ Real.sqrt t := by
      have hsq : t ^ 2 ≤ t := by nlinarith
      exact Real.le_sqrt_of_sq_le hsq
    have hinc : |φ y - x| ≤ 2 * Real.sqrt t * ((1 + |x|) * (1 + |y|)) := by
      have hsub : φ y - x = a * x + b * y := by dsimp [φ, a]; ring
      rw [hsub]
      have hxy : |x| + |y| ≤ (1 + |x|) * (1 + |y|) := by
        nlinarith [abs_nonneg x, abs_nonneg y]
      calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| := by
            simpa only [abs_mul] using abs_add_le (a * x) (b * y)
        _ ≤ t * |x| + (2 * Real.sqrt t) * |y| := by
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            exact add_le_add (mul_le_mul_of_nonneg_right ha_abs (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (hb_le.trans (by nlinarith [Real.sqrt_nonneg t]))
                (abs_nonneg _))
        _ ≤ (2 * Real.sqrt t) * |x| + (2 * Real.sqrt t) * |y| :=
            add_le_add_left (mul_le_mul_of_nonneg_right
              (ht_le_sqrt.trans (by linarith [Real.sqrt_nonneg t])) (abs_nonneg _)) _
        _ = 2 * Real.sqrt t * (|x| + |y|) := by ring
        _ ≤ 2 * Real.sqrt t * ((1 + |x|) * (1 + |y|)) :=
            mul_le_mul_of_nonneg_left hxy (by positivity)
    have hcube : |φ y - x| ^ 3 ≤ 8 * (t * Real.sqrt t) *
        ((1 + |x|) ^ 3 * (1 + |y|) ^ 3) := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) hinc 3
      have hst3 : (Real.sqrt t) ^ 3 = t * Real.sqrt t := by
        rw [pow_succ, Real.sq_sqrt ht0.le]
      calc |φ y - x| ^ 3 ≤ (2 * Real.sqrt t * ((1 + |x|) * (1 + |y|))) ^ 3 := hp
        _ = 8 * (Real.sqrt t) ^ 3 * ((1 + |x|) ^ 3 * (1 + |y|) ^ 3) := by ring
        _ = 8 * (t * Real.sqrt t) * ((1 + |x|) ^ 3 * (1 + |y|) ^ 3) := by rw [hst3]
    dsimp only [T]
    have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num
    rw [hfac] at hrem
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    calc |u (φ y) - taylorWithinEval u 2 Set.univ x (φ y)|
        ≤ M * |φ y - x| ^ 3 / 6 := hrem
      _ ≤ M * (8 * (t * Real.sqrt t) * ((1 + |x|) ^ 3 * (1 + |y|) ^ 3)) / 6 := by
          gcongr
      _ ≤ M * (2 * (t * Real.sqrt t) * ((1 + |x|) ^ 3 * (1 + |y|) ^ 3)) := by
          have hnn : 0 ≤ M * ((t * Real.sqrt t) * ((1 + |x|) ^ 3 * (1 + |y|) ^ 3)) := by
            positivity
          linarith
      _ = C * (1 + |x|) ^ (k + 3) * (1 + |y|) ^ (k + 3) * (2 * t * Real.sqrt t) := by
          dsimp [M]; rw [mul_pow, pow_add, pow_add]; ring
  have hrem_int : |TauCeti.Probability.mehler t u x - ∫ y, T y ∂γ'| ≤
      2 * C * (1 + |x|) ^ (k + 3) * (∫ y, (1 + |y|) ^ (k + 3) ∂γ') * (t * Real.sqrt t) := by
    rw [TauCeti.Probability.mehler_def, ← integral_sub hφ_int hT_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_int : Integrable (fun y : ℝ ↦
        C * (1 + |x|) ^ (k + 3) * (1 + |y|) ^ (k + 3) * (2 * t * Real.sqrt t)) γ' :=
      ((integrable_one_add_abs_pow (k + 3)).const_mul _).mul_const _
    refine (integral_mono (hφ_int.sub hT_int).norm hdom_int fun y ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs]; exact hrem_pt y
    · rw [integral_mul_const, integral_const_mul]; ring
  have hquad_err : |(∫ y, T y ∂γ' - u x) / t - (deriv (deriv u) x - x * deriv u x)| ≤
      18 * C * (1 + |x|) ^ (k + 3) * t := by
    rw [hT_integral]
    have halg : (u x + deriv u x * (a * x) +
          (1 / 2 : ℝ) * deriv (deriv u) x * ((a * x) ^ 2 + b ^ 2) - u x) / t -
          (deriv (deriv u) x - x * deriv u x) =
        deriv u x * x * ((a + t) / t) +
          (1 / 2 : ℝ) * deriv (deriv u) x * (a ^ 2 * x ^ 2 / t + (b ^ 2 - 2 * t) / t) := by
      field_simp [ht0.ne']; ring
    rw [halg]
    have hd1 : |deriv u x| ≤ C * (1 + |x|) ^ k := by
      simpa only [iteratedDeriv_one] using hb 1 (by omega) x
    have hd2 : |deriv (deriv u) x| ≤ C * (1 + |x|) ^ k := by
      have h2 : iteratedDeriv 2 u x = deriv (deriv u) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      simpa only [h2] using hb 2 (by omega) x
    have ha_err : |(a + t) / t| ≤ t := by
      rw [abs_div, abs_of_pos ht0]
      have h1 := exp_neg_sub_one_add_t_le ht0.le
      dsimp [a]; rw [div_le_iff₀ ht0]; nlinarith [sq_nonneg t]
    have ha2_err : |a ^ 2 * x ^ 2 / t| ≤ t * x ^ 2 := by
      have ha_abs : |a| ≤ t := by
        dsimp [a]
        rw [abs_of_nonpos (by linarith [(one_sub_exp_neg_le ht0.le).1])]
        linarith [(one_sub_exp_neg_le ht0.le).2]
      have ha2 : a ^ 2 ≤ t ^ 2 := by
        rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha_abs 2
      rw [abs_of_nonneg (by positivity), div_le_iff₀ ht0]
      nlinarith [sq_nonneg x]
    have hb2_err : |(b ^ 2 - 2 * t) / t| ≤ 2 * t := by
      have hb_sq : b ^ 2 = 1 - Real.exp (-2 * t) :=
        Real.sq_sqrt (one_sub_exp_neg_two_le ht0.le).1
      rw [hb_sq, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      nlinarith [abs_one_sub_exp_neg_two_sub_two_t_le ht0.le]
    have hx_le : |x| ≤ (1 + |x|) ^ 3 := by
      calc |x| ≤ 1 + |x| := by linarith
        _ = (1 + |x|) ^ 1 := (pow_one _).symm
        _ ≤ (1 + |x|) ^ 3 := pow_le_pow_right₀ (one_le_one_add_abs x) (by omega)
    have hx2_le : x ^ 2 ≤ (1 + |x|) ^ 3 := by
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (1 + |x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) (by linarith) 2
        _ ≤ (1 + |x|) ^ 3 := pow_le_pow_right₀ (one_le_one_add_abs x) (by omega)
    have h1_le : (1 : ℝ) ≤ (1 + |x|) ^ 3 := one_le_pow₀ (one_le_one_add_abs x)
    have hterm1 : |deriv u x * x * ((a + t) / t)| ≤ C * (1 + |x|) ^ (k + 3) * t := by
      rw [abs_mul, abs_mul]
      calc |deriv u x| * |x| * |(a + t) / t|
          ≤ (C * (1 + |x|) ^ k) * (1 + |x|) ^ 3 * t :=
            mul_le_mul (mul_le_mul hd1 hx_le (abs_nonneg _) (by positivity)) ha_err
              (abs_nonneg _) (by positivity)
        _ = C * (1 + |x|) ^ (k + 3) * t := by rw [pow_add]; ring
    have hterm2 : |(1 / 2 : ℝ) * deriv (deriv u) x * (a ^ 2 * x ^ 2 / t + (b ^ 2 - 2 * t) / t)| ≤
        2 * C * (1 + |x|) ^ (k + 3) * t := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hsum_err : |a ^ 2 * x ^ 2 / t + (b ^ 2 - 2 * t) / t| ≤
          3 * (1 + |x|) ^ 3 * t := by
        calc |a ^ 2 * x ^ 2 / t + (b ^ 2 - 2 * t) / t|
            ≤ |a ^ 2 * x ^ 2 / t| + |(b ^ 2 - 2 * t) / t| := abs_add_le _ _
          _ ≤ t * x ^ 2 + 2 * t := add_le_add ha2_err hb2_err
          _ ≤ t * (1 + |x|) ^ 3 + 2 * t * (1 + |x|) ^ 3 := by nlinarith
          _ = 3 * (1 + |x|) ^ 3 * t := by ring
      calc (1 / 2 : ℝ) * |deriv (deriv u) x| * |a ^ 2 * x ^ 2 / t + (b ^ 2 - 2 * t) / t|
          ≤ (1 / 2 : ℝ) * (C * (1 + |x|) ^ k) * (3 * (1 + |x|) ^ 3 * t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hd2 (by norm_num)) hsum_err
              (abs_nonneg _) (by positivity)
        _ ≤ 2 * C * (1 + |x|) ^ (k + 3) * t := by
            rw [pow_add]
            have hnn : 0 ≤ C * (1 + |x|) ^ k * (1 + |x|) ^ 3 * t := by positivity
            linarith
    calc |deriv u x * x * ((a + t) / t) +
            (1 / 2 : ℝ) * deriv (deriv u) x * (a ^ 2 * x ^ 2 / t + (b ^ 2 - 2 * t) / t)|
        ≤ |deriv u x * x * ((a + t) / t)| +
            |(1 / 2 : ℝ) * deriv (deriv u) x * (a ^ 2 * x ^ 2 / t + (b ^ 2 - 2 * t) / t)| :=
          abs_add_le _ _
      _ ≤ 18 * C * (1 + |x|) ^ (k + 3) * t := by
          have hnn : 0 ≤ C * (1 + |x|) ^ (k + 3) * t := by positivity
          linarith
  -- Combine `hrem_int / t` and `hquad_err`, using `t ≤ √t` and `1 ≤ ∫ (1 + |y|)^(k + 3) ∂γ'`:
  have hI_ge_one : 1 ≤ ∫ y, (1 + |y|) ^ (k + 3) ∂γ' := by
    have h1 : ∫ _ : ℝ, (1 : ℝ) ∂γ' ≤ ∫ y, (1 + |y|) ^ (k + 3) ∂γ' :=
      integral_mono (integrable_const 1) (integrable_one_add_abs_pow (k + 3))
        fun y ↦ one_le_pow₀ (one_le_one_add_abs y)
    simpa using h1
  have ht_le_sqrt : t ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsplit : (TauCeti.Probability.mehler t u x - u x) / t -
        (deriv (deriv u) x - x * deriv u x) =
      (TauCeti.Probability.mehler t u x - ∫ y, T y ∂γ') / t +
        ((∫ y, T y ∂γ' - u x) / t - (deriv (deriv u) x - x * deriv u x)) := by
    field_simp [ht0.ne']; ring
  rw [hsplit]
  have hrem_div : |(TauCeti.Probability.mehler t u x - ∫ y, T y ∂γ') / t| ≤
      2 * C * (1 + |x|) ^ (k + 3) * (∫ y, (1 + |y|) ^ (k + 3) ∂γ') * Real.sqrt t := by
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    calc |TauCeti.Probability.mehler t u x - ∫ y, T y ∂γ'|
        ≤ 2 * C * (1 + |x|) ^ (k + 3) * (∫ y, (1 + |y|) ^ (k + 3) ∂γ') * (t * Real.sqrt t) :=
          hrem_int
      _ = 2 * C * (1 + |x|) ^ (k + 3) * (∫ y, (1 + |y|) ^ (k + 3) ∂γ') * Real.sqrt t * t := by
          ring
  have hquad_sqrt : 18 * C * (1 + |x|) ^ (k + 3) * t ≤
      18 * C * (1 + |x|) ^ (k + 3) * (∫ y, (1 + |y|) ^ (k + 3) ∂γ') * Real.sqrt t := by
    have hbase : 0 ≤ 18 * C * (1 + |x|) ^ (k + 3) := by positivity
    calc 18 * C * (1 + |x|) ^ (k + 3) * t
        ≤ 18 * C * (1 + |x|) ^ (k + 3) * Real.sqrt t :=
          mul_le_mul_of_nonneg_left ht_le_sqrt hbase
      _ ≤ 18 * C * (1 + |x|) ^ (k + 3) * (1 * Real.sqrt t) := by ring_nf; rfl
      _ ≤ 18 * C * (1 + |x|) ^ (k + 3) * ((∫ y, (1 + |y|) ^ (k + 3) ∂γ') * Real.sqrt t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hI_ge_one (Real.sqrt_nonneg t)) hbase
      _ = 18 * C * (1 + |x|) ^ (k + 3) * (∫ y, (1 + |y|) ^ (k + 3) ∂γ') * Real.sqrt t := by
          ring
  calc |(TauCeti.Probability.mehler t u x - ∫ y, T y ∂γ') / t +
          ((∫ y, T y ∂γ' - u x) / t - (deriv (deriv u) x - x * deriv u x))|
      ≤ |(TauCeti.Probability.mehler t u x - ∫ y, T y ∂γ') / t| +
          |(∫ y, T y ∂γ' - u x) / t - (deriv (deriv u) x - x * deriv u x)| := abs_add_le _ _
    _ ≤ 20 * C * (1 + |x|) ^ (k + 3) * (∫ y, (1 + |y|) ^ (k + 3) ∂γ') * Real.sqrt t := by
        linarith

private lemma tendsto_mehlerL2Semigroup_diffQuot_of_hasPolyGrowthC3
    {u : ℝ → ℝ} (hu : HasPolyGrowthC3 u)
    {u_lp : Lp ℝ 2 γ'} (hu_ae : (u_lp : ℝ → ℝ) =ᵐ[γ'] u) :
    Tendsto (fun t : ℝ ↦ (1 / t) • (mehlerL2Semigroup.realOperator t u_lp - u_lp))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((memLp_generator_of_hasPolyGrowthC3 hu).toLp
        (fun x ↦ deriv (deriv u) x - x * deriv u x))) := by
  obtain ⟨hcd, C, k, hC, hb⟩ := (hasPolyGrowthC3_def u).mp hu
  set Lu_lp := (memLp_generator_of_hasPolyGrowthC3 hu).toLp
    (fun x ↦ deriv (deriv u) x - x * deriv u x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set K : ℝ := 20 * C * (∫ y, (1 + |y|) ^ (k + 3) ∂γ')
  have hK_nn : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (by positivity) hC)
      (integral_nonneg fun y ↦ pow_nonneg (one_add_abs_pos y).le _)
  set M2 : ℝ := ∫ x, (1 + |x|) ^ (2 * (k + 3)) ∂γ'
  have hM2_nn : 0 ≤ M2 := integral_nonneg fun x ↦ pow_nonneg (one_add_abs_pos x).le _
  have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖(1 / t) • (mehlerL2Semigroup.realOperator t u_lp - u_lp) - Lu_lp‖ ≤
        K * Real.sqrt M2 * Real.sqrt t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_eq_integral_sq_γ]
    have hpt_ae : (fun x ↦
        (((1 / t) • (mehlerL2Semigroup.realOperator t u_lp - u_lp) - Lu_lp) x) ^ 2) ≤ᵐ[γ']
        fun x ↦ K ^ 2 * t * (1 + |x|) ^ (2 * (k + 3)) := by
      filter_upwards [Lp.coeFn_sub ((1 / t) • (mehlerL2Semigroup.realOperator t u_lp - u_lp)) Lu_lp,
        Lp.coeFn_smul (1 / t) (mehlerL2Semigroup.realOperator t u_lp - u_lp),
        Lp.coeFn_sub (mehlerL2Semigroup.realOperator t u_lp) u_lp,
        mehlerL2Semigroup_realOperator_ae ht.1.le u_lp,
        mehler_congr_ae ht.1.le hu_ae, hu_ae,
        (memLp_generator_of_hasPolyGrowthC3 hu).coeFn_toLp] with x h1 h2 h3 h4 h5 h6 h7
      dsimp only [Lu_lp] at h1 ⊢
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, h6, h7,
        show (1 / t) * (TauCeti.Probability.mehler t u x - u x) =
          (TauCeti.Probability.mehler t u x - u x) / t by ring]
      have herr := mehler_sub_sub_t_mul_generator_le hcd hC hb ht.1 ht.2.le x
      have hsq := pow_le_pow_left₀ (abs_nonneg _) herr 2
      rw [sq_abs] at hsq
      calc (((TauCeti.Probability.mehler t u x - u x) / t -
              (deriv (deriv u) x - x * deriv u x))) ^ 2
          ≤ (20 * C * (1 + |x|) ^ (k + 3) * (∫ y, (1 + |y|) ^ (k + 3) ∂γ') * Real.sqrt t) ^ 2 :=
            hsq
        _ = K ^ 2 * (Real.sqrt t) ^ 2 * ((1 + |x|) ^ (k + 3)) ^ 2 := by dsimp [K]; ring
        _ = K ^ 2 * t * (1 + |x|) ^ (2 * (k + 3)) := by
            rw [Real.sq_sqrt ht.1.le, ← pow_mul, mul_comm (k + 3) 2]
    have hint := integral_mono_ae (Lp.memLp _).integrable_sq
      ((integrable_one_add_abs_pow (2 * (k + 3))).const_mul (K ^ 2 * t)) hpt_ae
    rw [integral_const_mul] at hint
    calc ∫ x, (((1 / t) • (mehlerL2Semigroup.realOperator t u_lp - u_lp) - Lu_lp) x) ^ 2 ∂γ'
        ≤ K ^ 2 * t * M2 := hint
      _ = (K * Real.sqrt M2 * Real.sqrt t) ^ 2 := by
          have hrhs : (K * Real.sqrt M2 * Real.sqrt t) ^ 2 = K ^ 2 * t * M2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hM2_nn, Real.sq_sqrt ht.1.le]; ring
          exact hrhs.symm
  have hlim : Tendsto (fun t : ℝ ↦ K * Real.sqrt M2 * Real.sqrt t)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hs : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hs.const_mul (K * Real.sqrt M2)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim

/-- Every `u_lp : Lp ℝ 2 (gaussianReal 0 1)` with a `HasPolyGrowthC3` representative belongs to
`mehlerL2Semigroup.domain`. -/
theorem mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 {u : ℝ → ℝ} (hu : HasPolyGrowthC3 u)
    {u_lp : Lp ℝ 2 (gaussianReal 0 1)} (hu_ae : (u_lp : ℝ → ℝ) =ᵐ[gaussianReal 0 1] u) :
    u_lp ∈ mehlerL2Semigroup.domain :=
  (mehlerL2Semigroup.mem_domain_iff_tendsto u_lp).mpr
    ⟨_, tendsto_mehlerL2Semigroup_diffQuot_of_hasPolyGrowthC3 hu hu_ae⟩

/-- Infinitesimal generator formula `(L u)(x) = u''(x) - x u'(x)` almost everywhere on
`HasPolyGrowthC3`. -/
theorem generator_mehlerL2Semigroup_of_hasPolyGrowthC3 {u : ℝ → ℝ} (hu : HasPolyGrowthC3 u)
    {u_lp : Lp ℝ 2 (gaussianReal 0 1)} (hu_ae : (u_lp : ℝ → ℝ) =ᵐ[gaussianReal 0 1] u) :
    ((mehlerL2Semigroup.generator ⟨u_lp, mehlerL2Semigroup.generator_domain.symm ▸
      mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 hu hu_ae⟩ :
        Lp ℝ 2 (gaussianReal 0 1)) : ℝ → ℝ) =ᵐ[gaussianReal 0 1]
      fun x ↦ deriv (deriv u) x - x * deriv u x := by
  have hgen := mehlerL2Semigroup.generator_eq_of_tendsto
    (mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 hu hu_ae)
    (tendsto_mehlerL2Semigroup_diffQuot_of_hasPolyGrowthC3 hu hu_ae)
  rw [hgen]
  exact (memLp_generator_of_hasPolyGrowthC3 hu).coeFn_toLp

/-- Generator carré du champ formula `l2CarreDuChamp mehlerL2Semigroup u_lp v_lp =ᵐ[γ] u' * v'` on
`HasPolyGrowthC3`. -/
theorem l2CarreDuChamp_mehlerL2Semigroup_of_hasPolyGrowthC3 {u v : ℝ → ℝ}
    (hu : HasPolyGrowthC3 u) (hv : HasPolyGrowthC3 v)
    {u_lp v_lp : Lp ℝ 2 (gaussianReal 0 1)}
    (hu_ae : (u_lp : ℝ → ℝ) =ᵐ[gaussianReal 0 1] u)
    (hv_ae : (v_lp : ℝ → ℝ) =ᵐ[gaussianReal 0 1] v) :
    l2CarreDuChamp mehlerL2Semigroup u_lp v_lp =ᵐ[gaussianReal 0 1]
      fun x ↦ deriv u x * deriv v x := by
  have huv : HasPolyGrowthC3 (fun x ↦ u x * v x) := hasPolyGrowthC3_mul hu hv
  let uv_lp := (memLp_of_hasPolyGrowthC3 huv).toLp (fun x ↦ u x * v x)
  have huv_ae : (uv_lp : ℝ → ℝ) =ᵐ[γ'] fun x ↦ u x * v x :=
    (memLp_of_hasPolyGrowthC3 huv).coeFn_toLp
  have huv_prod : (uv_lp : ℝ → ℝ) =ᵐ[γ'] fun x ↦ u_lp x * v_lp x := by
    filter_upwards [huv_ae, hu_ae, hv_ae] with x h1 h2 h3
    rw [h1, h2, h3]
  have hu_dom := mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 hu hu_ae
  have hv_dom := mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 hv hv_ae
  have huv_dom := mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 huv huv_ae
  rw [l2CarreDuChamp_eq mehlerL2Semigroup hu_dom hv_dom huv_dom huv_prod]
  have hcd_u := ((hasPolyGrowthC3_def u).mp hu).1
  have hcd_v := ((hasPolyGrowthC3_def v).mp hv).1
  have hdu : Differentiable ℝ u := hcd_u.differentiable (by norm_num)
  have hdv : Differentiable ℝ v := hcd_v.differentiable (by norm_num)
  have hd2u : Differentiable ℝ (deriv u) :=
    (contDiff_deriv_of_succ (n := 1) (hcd_u.of_le (by norm_num))).differentiable one_ne_zero
  have hd2v : Differentiable ℝ (deriv v) :=
    (contDiff_deriv_of_succ (n := 1) (hcd_v.of_le (by norm_num))).differentiable one_ne_zero
  have hderiv1 : deriv (fun y ↦ u y * v y) = fun y ↦ deriv u y * v y + u y * deriv v y := by
    ext y; exact deriv_mul (hdu y) (hdv y)
  have hderiv2 : ∀ x, deriv (deriv (fun y ↦ u y * v y)) x =
      deriv (deriv u) x * v x + 2 * deriv u x * deriv v x + u x * deriv (deriv v) x := fun x ↦ by
    rw [hderiv1]
    have h1 : HasDerivAt (fun y ↦ deriv u y * v y)
        (deriv (deriv u) x * v x + deriv u x * deriv v x) x :=
      (hd2u x).hasDerivAt.mul (hdv x).hasDerivAt
    have h2 : HasDerivAt (fun y ↦ u y * deriv v y)
        (deriv u x * deriv v x + u x * deriv (deriv v) x) x :=
      (hdu x).hasDerivAt.mul (hd2v x).hasDerivAt
    have hsum : HasDerivAt (fun y ↦ deriv u y * v y + u y * deriv v y)
        ((deriv (deriv u) x * v x + deriv u x * deriv v x) +
          (deriv u x * deriv v x + u x * deriv (deriv v) x)) x := h1.add h2
    rw [hsum.deriv]; ring
  filter_upwards [hu_ae, hv_ae,
    generator_mehlerL2Semigroup_of_hasPolyGrowthC3 hu hu_ae,
    generator_mehlerL2Semigroup_of_hasPolyGrowthC3 hv hv_ae,
    generator_mehlerL2Semigroup_of_hasPolyGrowthC3 huv huv_ae] with x hux hvx hLu hLv hLuv
  rw [hux, hvx, hLu, hLv, hLuv, hderiv2 x, hderiv1]
  ring

end HasPolyGrowthC3

/-! ### 3. The dense polynomial core `gaussianPolyCore` and $CD(1, \infty)$ -/

section GaussianPolyCore

private noncomputable abbrev γ'' : Measure ℝ := gaussianReal 0 1

/-- The polynomial core `gaussianPolyCore` in `Lp ℝ 2 (gaussianReal 0 1)`, consisting of all $L^2$
classes represented almost everywhere by a real polynomial `p : ℝ[X]`. -/
def gaussianPolyCore : Set (Lp ℝ 2 (gaussianReal 0 1)) :=
  { g | ∃ p : ℝ[X], (g : ℝ → ℝ) =ᵐ[gaussianReal 0 1] fun x ↦ p.eval x }

/-- Membership characterization for `gaussianPolyCore`. -/
@[simp]
lemma mem_gaussianPolyCore_iff (g : Lp ℝ 2 (gaussianReal 0 1)) :
    g ∈ gaussianPolyCore ↔
      ∃ p : ℝ[X], (g : ℝ → ℝ) =ᵐ[gaussianReal 0 1] fun x ↦ p.eval x :=
  Iff.rfl

/-- Density of `gaussianPolyCore` in `Lp ℝ 2 (gaussianReal 0 1)`. -/
theorem dense_gaussianPolyCore : Dense gaussianPolyCore := by
  have hsub : ((Submodule.span ℝ (Set.range (TauCeti.gaussianHermiteHilbertBasis ℝ)) :
      Submodule ℝ (Lp ℝ 2 γ'')) : Set (Lp ℝ 2 γ'')) ⊆ gaussianPolyCore := by
    intro g hg
    change g ∈ Submodule.span ℝ (Set.range (TauCeti.gaussianHermiteHilbertBasis ℝ)) at hg
    refine Submodule.span_induction
      (p := fun y _ ↦ y ∈ gaussianPolyCore)
      (fun y hy ↦ ?_) ⟨0, (Lp.coeFn_zero ℝ 2 γ'').mono fun x hx ↦ by rw [hx]; simp⟩
      (fun y z _ _ hy hz ↦ ?_)
      (fun c y _ hy ↦ ?_) hg
    · rcases hy with ⟨n, rfl⟩
      refine ⟨Polynomial.C (Real.sqrt (n.factorial : ℝ))⁻¹ * TauCeti.hermiteℝ n, ?_⟩
      filter_upwards [TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ n] with x hx
      rw [hx, Polynomial.eval_mul, Polynomial.eval_C, TauCeti.eval_hermiteℝ]
      simp [div_eq_inv_mul]
    · obtain ⟨py, hpy⟩ := hy
      obtain ⟨pz, hpz⟩ := hz
      refine ⟨py + pz, ?_⟩
      filter_upwards [Lp.coeFn_add y z, hpy, hpz] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Polynomial.eval_add]
    · obtain ⟨py, hpy⟩ := hy
      refine ⟨Polynomial.C c * py, ?_⟩
      filter_upwards [Lp.coeFn_smul c y, hpy] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Polynomial.eval_mul, Polynomial.eval_C]
  exact dense_span_hermiteBasis.mono hsub

private lemma span_hermiteℝ_eq_top :
    Submodule.span ℝ (Set.range TauCeti.hermiteℝ) = ⊤ :=
  Polynomial.Sequence.span (⟨TauCeti.hermiteℝ, TauCeti.degree_hermiteℝ⟩ : Polynomial.Sequence ℝ)
    fun i ↦ isUnit_iff_ne_zero.mpr <| Polynomial.leadingCoeff_ne_zero.mpr <|
      Polynomial.Sequence.ne_zero
        (⟨TauCeti.hermiteℝ, TauCeti.degree_hermiteℝ⟩ : Polynomial.Sequence ℝ) i

/-- Mehler averaging maps every polynomial `p : ℝ[X]` to an explicit polynomial of `x`. -/
theorem mehler_eval_poly {t : ℝ} (ht : 0 ≤ t) (p : ℝ[X]) :
    ∃ q : ℝ[X], ∀ x : ℝ, TauCeti.Probability.mehler t (fun y ↦ p.eval y) x = q.eval x := by
  have hp_mem : p ∈ Submodule.span ℝ (Set.range TauCeti.hermiteℝ) := by
    rw [span_hermiteℝ_eq_top]; trivial
  refine Submodule.span_induction
    (p := fun r _ ↦ ∃ q : ℝ[X], ∀ x : ℝ,
      TauCeti.Probability.mehler t (fun y ↦ r.eval y) x = q.eval x)
    (fun r hr ↦ ?_)
    ⟨0, fun x ↦ by simp⟩
    (fun r₁ r₂ _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ + q₂, fun x ↦ by
      simp only [Polynomial.eval_add]
      rw [TauCeti.Probability.mehler_add t x
        (TauCeti.Probability.integrable_mehler_section_of_integrable ht x
          (memLp_one_iff_integrable.mp
            ((TauCeti.memLp_eval_gaussianReal 0 1 r₁ (p := 2) (by norm_num)).mono_exponent
              (p := 1) one_le_two)))
        (TauCeti.Probability.integrable_mehler_section_of_integrable ht x
          (memLp_one_iff_integrable.mp
            ((TauCeti.memLp_eval_gaussianReal 0 1 r₂ (p := 2) (by norm_num)).mono_exponent
              (p := 1) one_le_two))),
        hq₁ x, hq₂ x]⟩)
    (fun c r _ ⟨q, hq⟩ ↦ ⟨Polynomial.C c * q, fun x ↦ by
      simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
      rw [TauCeti.Probability.mehler_const_mul, hq x]⟩)
    hp_mem
  rcases hr with ⟨n, rfl⟩
  refine ⟨Polynomial.C (Real.exp (-(n : ℝ) * t)) * TauCeti.hermiteℝ n, fun x ↦ ?_⟩
  simp only [TauCeti.eval_hermiteℝ, Polynomial.eval_mul, Polynomial.eval_C]
  exact TauCeti.Probability.mehler_aeval_hermite n ht x

private lemma deriv_mehler_of_hasPolyGrowthC3 {t : ℝ} (ht : 0 ≤ t)
    {u : ℝ → ℝ} (hu : HasPolyGrowthC3 u) (x₀ : ℝ) :
    deriv (TauCeti.Probability.mehler t u) x₀ =
      Real.exp (-t) * TauCeti.Probability.mehler t (deriv u) x₀ := by
  obtain ⟨hcd, C, k, hC, hb⟩ := (hasPolyGrowthC3_def u).mp hu
  have hu_diff : Differentiable ℝ u := hcd.differentiable (by norm_num)
  have hdu_cont : Continuous (deriv u) :=
    (contDiff_deriv_of_succ (n := 1) (hcd.of_le (by norm_num))).continuous
  have hu_int : Integrable u γ'' :=
    memLp_one_iff_integrable.mp ((memLp_of_hasPolyGrowthC3 hu).mono_exponent (p := 1) one_le_two)
  set a := Real.exp (-t)
  set b := Real.sqrt (1 - Real.exp (-2 * t))
  let F : ℝ → ℝ → ℝ := fun z y ↦ u (a * z + b * y)
  let F' : ℝ → ℝ → ℝ := fun z y ↦ a * deriv u (a * z + b * y)
  let bound : ℝ → ℝ := fun y ↦ C * ((1 + (|x₀| + 1)) * (1 + |y|)) ^ k
  have hbound_int : Integrable bound γ'' := by
    dsimp [bound]
    simp_rw [mul_pow, ← mul_assoc]
    exact (integrable_one_add_abs_pow k).const_mul _
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := γ'') (F := F) (F' := F') (x₀ := x₀) (bound := bound)
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun z ↦ (hcd.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (TauCeti.Probability.integrable_mehler_section_of_integrable ht x₀ hu_int)
    ((hdu_cont.comp (by fun_prop)).const_mul a).aestronglyMeasurable
    (ae_of_all _ fun y z hz ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [F', bound]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hb1 : b ≤ 1 := by
        dsimp [b]; rw [Real.sqrt_le_one]; linarith [Real.exp_pos (-2 * t)]
      have hz_abs : |z| ≤ |x₀| + 1 := by
        have hdist : |z - x₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
        linarith [abs_sub_abs_le_abs_sub z x₀]
      have harg : 1 + |a * z + b * y| ≤ (1 + (|x₀| + 1)) * (1 + |y|) := by
        have h1 : |a * z + b * y| ≤ (|x₀| + 1) + |y| := by
          calc |a * z + b * y| ≤ |a * z| + |b * y| := abs_add_le _ _
            _ = a * |z| + b * |y| := by
                rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
                  abs_of_nonneg (Real.sqrt_nonneg _)]
            _ ≤ 1 * (|x₀| + 1) + 1 * |y| := add_le_add
                (mul_le_mul ha1 hz_abs (abs_nonneg _) zero_le_one)
                (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
            _ = (|x₀| + 1) + |y| := by ring
        nlinarith [abs_nonneg x₀, abs_nonneg y]
      have hd1 : |deriv u (a * z + b * y)| ≤ C * (1 + |a * z + b * y|) ^ k := by
        simpa only [iteratedDeriv_one] using hb 1 (by omega) (a * z + b * y)
      calc a * |deriv u (a * z + b * y)|
          ≤ 1 * (C * (1 + |a * z + b * y|) ^ k) :=
            mul_le_mul ha1 hd1 (abs_nonneg _) zero_le_one
        _ ≤ C * ((1 + (|x₀| + 1)) * (1 + |y|)) ^ k := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (one_add_abs_pos _).le harg k) hC)
    hbound_int
    (ae_of_all _ fun y z _ ↦ by
      dsimp only [F, F']
      have h_aff : HasDerivAt (fun w : ℝ ↦ a * w + b * y) a z := by
        simpa using ((hasDerivAt_id z).const_mul a).add_const (b * y)
      exact ((hu_diff _).hasDerivAt.comp z h_aff).congr_deriv (mul_comm _ _))
  have hfun : TauCeti.Probability.mehler t u = fun z ↦ ∫ y, F z y ∂γ'' := by
    ext z; exact TauCeti.Probability.mehler_def t u z
  rw [hfun, hd.2.deriv]
  dsimp only [F', a, b]
  rw [integral_const_mul, ← TauCeti.Probability.mehler_def]

/-- Semigroup invariance of `gaussianPolyCore` under `mehlerL2Semigroup`. -/
theorem mehlerL2Semigroup_mem_gaussianPolyCore (s : ℝ≥0) {g : Lp ℝ 2 (gaussianReal 0 1)}
    (hg : g ∈ gaussianPolyCore) :
    mehlerL2Semigroup s g ∈ gaussianPolyCore := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := mehler_eval_poly s.coe_nonneg p
  refine ⟨q, ?_⟩
  filter_upwards [coeFn_mehlerL2Semigroup s g, mehler_congr_ae s.coe_nonneg hp] with x h1 h2
  rw [h1, h2, hq x]

/-- Every `g ∈ gaussianPolyCore` belongs to `mehlerL2Semigroup.domain`, along with `g^2`. -/
theorem mem_domain_and_sq_of_mem_gaussianPolyCore {g : Lp ℝ 2 (gaussianReal 0 1)}
    (hg : g ∈ gaussianPolyCore) :
    g ∈ mehlerL2Semigroup.domain ∧
      ∃ h ∈ mehlerL2Semigroup.domain, (h : ℝ → ℝ) =ᵐ[gaussianReal 0 1] fun x ↦ g x ^ 2 := by
  obtain ⟨p, hp⟩ := hg
  have hg_dom := mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 (hasPolyGrowthC3_eval_poly p) hp
  have hp2_grow := hasPolyGrowthC3_eval_poly (p * p)
  let h := (memLp_of_hasPolyGrowthC3 hp2_grow).toLp (fun x ↦ (p * p).eval x)
  have hh_ae : (h : ℝ → ℝ) =ᵐ[γ''] fun x ↦ (p * p).eval x :=
    (memLp_of_hasPolyGrowthC3 hp2_grow).coeFn_toLp
  refine ⟨hg_dom, h, mem_domain_mehlerL2Semigroup_of_hasPolyGrowthC3 hp2_grow hh_ae, ?_⟩
  filter_upwards [hh_ae, hp] with x hx1 hx2
  rw [hx1, Polynomial.eval_mul, hx2, sq]

/-- Exact $CD(1, \infty)$ sub-commutation inequality on `gaussianPolyCore`: for every
`g ∈ gaussianPolyCore` and `s : ℝ≥0`,
`l2CarreDuChamp mehlerL2Semigroup (mehlerL2Semigroup s g) (mehlerL2Semigroup s g) ≤ᵐ[γ]
  exp (-2 * 1 * s) * markovL1Op mehlerL2Semigroup s (l2CarreDuChampLp mehlerL2Semigroup g g)`. -/
theorem cd_mehlerL2Semigroup_of_mem_gaussianPolyCore {g : Lp ℝ 2 (gaussianReal 0 1)}
    (hg : g ∈ gaussianPolyCore) (s : ℝ≥0) :
    l2CarreDuChamp mehlerL2Semigroup (mehlerL2Semigroup s g) (mehlerL2Semigroup s g) ≤ᵐ[
        gaussianReal 0 1]
      fun x ↦ Real.exp (-2 * 1 * (s : ℝ)) *
        markovL1Op mehlerL2Semigroup s (l2CarreDuChampLp mehlerL2Semigroup g g) x := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := mehler_eval_poly s.coe_nonneg p
  have hsg_ae : (mehlerL2Semigroup s g : ℝ → ℝ) =ᵐ[γ''] fun x ↦ q.eval x := by
    filter_upwards [coeFn_mehlerL2Semigroup s g, mehler_congr_ae s.coe_nonneg hp] with x h1 h2
    rw [h1, h2, hq x]
  have hgam_sg := l2CarreDuChamp_mehlerL2Semigroup_of_hasPolyGrowthC3
    (hasPolyGrowthC3_eval_poly q) (hasPolyGrowthC3_eval_poly q) hsg_ae hsg_ae
  have hgam_g := l2CarreDuChamp_mehlerL2Semigroup_of_hasPolyGrowthC3
    (hasPolyGrowthC3_eval_poly p) (hasPolyGrowthC3_eval_poly p) hp hp
  have hp_der : ∀ y : ℝ, deriv (fun z ↦ p.eval z) y = p.derivative.eval y := fun y ↦ by
    simpa only [iteratedDeriv_one, Function.iterate_one] using Polynomial.iteratedDeriv_eval p 1 y
  have hq_der : ∀ x : ℝ, deriv (fun z ↦ q.eval z) x =
      Real.exp (-(s : ℝ)) * TauCeti.Probability.mehler s (fun y ↦ p.derivative.eval y) x :=
    fun x ↦ by
      have hfq : (fun z ↦ q.eval z) = TauCeti.Probability.mehler s (fun y ↦ p.eval y) := by
        ext z; exact (hq z).symm
      rw [hfq, deriv_mehler_of_hasPolyGrowthC3 s.coe_nonneg (hasPolyGrowthC3_eval_poly p) x]
      congr 2; ext y; exact hp_der y
  -- Identify `l2CarreDuChampLp mehlerL2Semigroup g g` with `lp2ToLp1 γ'' dp2_lp`:
  let dp2 : ℝ[X] := p.derivative * p.derivative
  have hdp2_mem : MemLp (fun y ↦ dp2.eval y) 2 γ'' :=
    TauCeti.memLp_eval_gaussianReal 0 1 dp2 (by norm_num)
  let dp2_lp : Lp ℝ 2 γ'' := hdp2_mem.toLp (fun y ↦ dp2.eval y)
  have hgam_lp_eq : l2CarreDuChampLp mehlerL2Semigroup g g = lp2ToLp1 γ'' dp2_lp := by
    ext1
    filter_upwards [coeFn_l2CarreDuChampLp mehlerL2Semigroup g g, hgam_g,
      coeFn_lp2ToLp1 dp2_lp, hdp2_mem.coeFn_toLp] with y h1 h2 h3 h4
    rw [h1, h2, hp_der y, h3, h4]
    dsimp [dp2]; rw [Polynomial.eval_mul]
  have hmarkov_eq : markovL1Op mehlerL2Semigroup s (l2CarreDuChampLp mehlerL2Semigroup g g) =
      lp2ToLp1 γ'' (mehlerL2Semigroup.realOperator s dp2_lp) := by
    rw [hgam_lp_eq]
    exact markovL1Op_lp2ToLp1 isSelfAdjointSemigroup_mehlerL2Semigroup
      isMarkovL2Semigroup_mehlerL2Semigroup s dp2_lp
  have hmarkov_ae :
      (markovL1Op mehlerL2Semigroup s (l2CarreDuChampLp mehlerL2Semigroup g g) : ℝ → ℝ) =ᵐ[γ'']
        TauCeti.Probability.mehler s (fun y ↦ (p.derivative.eval y) ^ 2) := by
    rw [hmarkov_eq]
    filter_upwards [coeFn_lp2ToLp1 (mehlerL2Semigroup.realOperator s dp2_lp),
      mehlerL2Semigroup_realOperator_ae s.coe_nonneg dp2_lp,
      mehler_congr_ae s.coe_nonneg hdp2_mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
    congr 1; ext y; dsimp [dp2]; rw [Polynomial.eval_mul, sq]
  have hdp_meas : AEStronglyMeasurable (fun y ↦ p.derivative.eval y) γ'' :=
    (Polynomial.contDiff_eval p.derivative 0).continuous.aestronglyMeasurable
  have hdp_sq_int : Integrable (fun y ↦ (p.derivative.eval y) ^ 2) γ'' :=
    (TauCeti.memLp_eval_gaussianReal 0 1 p.derivative (p := 2) (by norm_num)).integrable_sq
  filter_upwards [hgam_sg, hmarkov_ae] with x hx1 hx2
  rw [hx1, hq_der x, hx2, ← sq]
  calc (Real.exp (-(s : ℝ)) * TauCeti.Probability.mehler s (fun y ↦ p.derivative.eval y) x) ^ 2
      = Real.exp (-(s : ℝ)) ^ 2 *
          (TauCeti.Probability.mehler s (fun y ↦ p.derivative.eval y) x) ^ 2 := mul_pow _ _ 2
    _ = Real.exp (-2 * 1 * (s : ℝ)) *
          (TauCeti.Probability.mehler s (fun y ↦ p.derivative.eval y) x) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-2 * 1 * (s : ℝ)) *
          TauCeti.Probability.mehler s (fun y ↦ (p.derivative.eval y) ^ 2) x :=
        mul_le_mul_of_nonneg_left (mehler_sq_le_pt s.coe_nonneg hdp_meas hdp_sq_int x)
          (Real.exp_nonneg _)

end GaussianPolyCore

end ProbabilityTheory
