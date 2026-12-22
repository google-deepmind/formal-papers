/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Statistics.Sequential.Ville
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Moments.Azuma

/-!
# Self-Normalized Bounds for Vector-Valued Martingales

Positive-definite Loewner resolvent bounds and the self-normalized concentration inequality of
Abbasi-Yadkori, Pál, and Szepesvári (2011) for vector-valued martingales with conditionally
sub-Gaussian scalar noise via the Laplace method of mixtures and Ville's inequality (Ville, 1939).

## Main declarations

* `Matrix.PosDef.lambdaMin_pos`, `Matrix.PosDef.inv_le_one_add_div_lambdaMin_smul`,
  `Matrix.PosDef.norm_sq_inv_sqrt_mulVec`, `Matrix.PosDef.norm_inv_sqrt_mulVec_le`.
* `MeasureTheory.selfNormalizedGram`, `MeasureTheory.selfNormalizedSumVec`,
  `MeasureTheory.selfNormalizedMixture`, `MeasureTheory.supermartingale_selfNormalizedMixture`.
* `MeasureTheory.abbasiYadkori_selfNormalized_bound`,
  `MeasureTheory.abbasiYadkori_selfNormalized_bound_compl`,
  `MeasureTheory.abbasiYadkori_selfNormalized_bound_single`,
  `MeasureTheory.abbasiYadkori_selfNormalized_bound_single_compl`.
* `MeasureTheory.exists_nontrivial_selfNormalized_fin_two`,
  `MeasureTheory.not_selfNormalized_bound_without_subgaussian_fin_two`.

## References

* Sunmook Choi, Yahya Sattar, Yassir Jedra, Maryam Fazel, Sarah Dean, *Explore-then-Commit for
  Nonstationary Linear Bandits with Latent Dynamics*, arXiv:2510.16208 (2025) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Matrix

section SmulOneAdd
variable {d : Type*} [DecidableEq d]

/-- Adding a nonnegative scalar multiple `lam • 1` on the left preserves positive definiteness. -/
theorem PosDef.posDef_smul_one_add {U : Matrix d d ℝ} (hU : U.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (lam • (1 : Matrix d d ℝ) + U).PosDef :=
  add_comm (lam • (1 : Matrix d d ℝ)) U ▸ hU.add_posSemidef (PosSemidef.one.smul hlam)

/-- Adding a nonnegative scalar multiple `lam • 1` on the right preserves positive definiteness. -/
theorem PosDef.posDef_add_smul_one {U : Matrix d d ℝ} (hU : U.PosDef) {lam : ℝ} (hlam : 0 ≤ lam) :
    (U + lam • (1 : Matrix d d ℝ)).PosDef :=
  hU.add_posSemidef (PosSemidef.one.smul hlam)
end SmulOneAdd

section LoewnerResolvent
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- On a nonempty finite index type, `U.lambdaMin > 0` for positive-definite `U : Matrix d d ℝ`. -/
theorem PosDef.lambdaMin_pos [Nonempty d] {U : Matrix d d ℝ} (hU : U.PosDef) : 0 < U.lambdaMin := by
  obtain ⟨i, hi⟩ := hU.1.exists_eigenvalues_eq_lambdaMin; exact hi ▸ hU.eigenvalues_pos i

/-- Loewner resolvent shrinkage: `(lam • 1 + U)⁻¹ ≤ U⁻¹` for `U` positive definite and `0 ≤ lam`. -/
theorem PosDef.inv_add_smul_one_le_inv {U : Matrix d d ℝ} (hU : U.PosDef) {lam : ℝ}
    (hlam : 0 ≤ lam) : (lam • (1 : Matrix d d ℝ) + U)⁻¹ ≤ U⁻¹ :=
  hU.inv_le_inv (Matrix.le_iff.mpr (by simpa [add_sub_cancel_right] using PosSemidef.one.smul hlam))

/-- Reverse Loewner resolvent bound: `U⁻¹ ≤ (1 + lam / U.lambdaMin) • (lam • 1 + U)⁻¹`. -/
theorem PosDef.inv_le_one_add_div_lambdaMin_smul [Nonempty d] {U : Matrix d d ℝ} (hU : U.PosDef)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    U⁻¹ ≤ (1 + lam / U.lambdaMin) • (lam • (1 : Matrix d d ℝ) + U)⁻¹ := by
  have hmin : 0 < U.lambdaMin := hU.lambdaMin_pos
  have hden : 0 < U.lambdaMin + lam := by linarith
  set γ : ℝ := U.lambdaMin / (U.lambdaMin + lam)
  have hγ_pos : 0 < γ := div_pos hmin hden
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr ((div_le_one hden).mpr (by linarith))
  have hU_ge := Matrix.le_iff.mp ((hU.1.le_lambdaMin_iff_smul_one_le U.lambdaMin).mp le_rfl)
  have hloew : (γ • (lam • (1 : Matrix d d ℝ) + U)) ≤ U := by
    have hcoef : (1 - γ) * U.lambdaMin = γ * lam := by simp only [γ]; field_simp [hden.ne']; ring
    rw [Matrix.le_iff]
    have heq : U - γ • (lam • (1 : Matrix d d ℝ) + U) =
        (1 - γ) • (U - U.lambdaMin • (1 : Matrix d d ℝ)) := by
      rw [smul_sub, sub_smul, one_smul, smul_smul, hcoef, smul_add, smul_smul, sub_sub,
        add_comm ((γ * lam) • (1 : Matrix d d ℝ)) (γ • U)]
    exact heq ▸ hU_ge.smul h1γ
  have hA_pos : (lam • (1 : Matrix d d ℝ) + U).PosDef := hU.posDef_smul_one_add hlam
  have hinv := (hA_pos.smul hγ_pos).inv_le_inv hloew
  have hinv_smul : (γ • (lam • (1 : Matrix d d ℝ) + U))⁻¹ =
      γ⁻¹ • (lam • (1 : Matrix d d ℝ) + U)⁻¹ := Matrix.inv_eq_right_inv (by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hγ_pos.ne',
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA_pos.det_pos.ne'), one_smul])
  have hγ_inv : γ⁻¹ = 1 + lam / U.lambdaMin := by simp only [γ, inv_div]; field_simp [hmin.ne']
  rwa [hinv_smul, hγ_inv] at hinv

/-- Quadratic-form identity `‖WithLp.toLp 2 ((CFC.sqrt U)⁻¹.mulVec x)‖ ^ 2 = x ⬝ᵥ (U⁻¹ *ᵥ x)`. -/
theorem PosDef.norm_sq_inv_sqrt_mulVec {U : Matrix d d ℝ} (hU : U.PosDef) (x : d → ℝ) :
    ‖WithLp.toLp 2 ((CFC.sqrt U)⁻¹.mulVec x)‖ ^ 2 = dotProduct x (U⁻¹.mulVec x) := by
  have hR_tr : ((CFC.sqrt U)⁻¹)ᵀ = (CFC.sqrt U)⁻¹ :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg U)).isHermitian.inv
  have hRR_inv : (CFC.sqrt U)⁻¹ * (CFC.sqrt U)⁻¹ = U⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self U hU.posSemidef.nonneg]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    show (∑ i : d, ‖(WithLp.toLp 2 ((CFC.sqrt U)⁻¹.mulVec x)) i‖ ^ 2) =
      dotProduct ((CFC.sqrt U)⁻¹.mulVec x) ((CFC.sqrt U)⁻¹.mulVec x) by
      simp [dotProduct, Real.norm_eq_abs, sq],
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_tr, Matrix.mulVec_mulVec, hRR_inv,
    dotProduct_comm]

/-- Inverse-square-root norm bound
`‖U⁻¹/² x‖₂ ≤ √(1 + lam / U.lambdaMin) * ‖(lam • 1 + U)⁻¹/² x‖₂`. -/
theorem PosDef.norm_inv_sqrt_mulVec_le [Nonempty d] {U : Matrix d d ℝ} (hU : U.PosDef)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : d → ℝ) :
    ‖WithLp.toLp 2 ((CFC.sqrt U)⁻¹.mulVec x)‖ ≤ Real.sqrt (1 + lam / U.lambdaMin) *
      ‖WithLp.toLp 2 ((CFC.sqrt (lam • (1 : Matrix d d ℝ) + U))⁻¹.mulVec x)‖ := by
  have hc : 0 ≤ 1 + lam / U.lambdaMin :=
    add_nonneg zero_le_one (div_nonneg hlam hU.lambdaMin_pos.le)
  have hquad :=
    (Matrix.le_iff.mp (hU.inv_le_one_add_div_lambdaMin_smul hlam)).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg] at hquad
  have hsq : ‖WithLp.toLp 2 ((CFC.sqrt U)⁻¹.mulVec x)‖ ^ 2 ≤ (Real.sqrt (1 + lam / U.lambdaMin) *
      ‖WithLp.toLp 2 ((CFC.sqrt (lam • (1 : Matrix d d ℝ) + U))⁻¹.mulVec x)‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc, hU.norm_sq_inv_sqrt_mulVec,
      (hU.posDef_smul_one_add hlam).norm_sq_inv_sqrt_mulVec]
    exact hquad
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (by simpa only [sq] using hsq)
end LoewnerResolvent
end Matrix

namespace MeasureTheory

section SelfNormalizedDefs
variable {Ω d : Type*}

/-- Regularized Gram matrix process `V_t(ω) = V + ∑_{s < t} X_s(ω) X_s(ω)ᵀ`. -/
def selfNormalizedGram (V : Matrix d d ℝ) (X : ℕ → Ω → d → ℝ) (t : ℕ) (ω : Ω) : Matrix d d ℝ :=
  V + ∑ s ∈ Finset.range t, Matrix.vecMulVec (X s ω) (X s ω)

theorem selfNormalizedGram_def (V : Matrix d d ℝ) (X : ℕ → Ω → d → ℝ) (t : ℕ) (ω : Ω) :
    selfNormalizedGram V X t ω = V + ∑ s ∈ Finset.range t, Matrix.vecMulVec (X s ω) (X s ω) := by
  rfl

@[simp, grind =]
theorem selfNormalizedGram_zero (V : Matrix d d ℝ) (X : ℕ → Ω → d → ℝ) (ω : Ω) :
    selfNormalizedGram V X 0 ω = V := by simp [selfNormalizedGram_def]

@[simp, grind =]
theorem selfNormalizedGram_succ (V : Matrix d d ℝ) (X : ℕ → Ω → d → ℝ) (t : ℕ) (ω : Ω) :
    selfNormalizedGram V X (t + 1) ω =
      selfNormalizedGram V X t ω + Matrix.vecMulVec (X t ω) (X t ω) := by
  rw [selfNormalizedGram_def, Finset.sum_range_succ, ← add_assoc, ← selfNormalizedGram_def]

/-- For positive-definite `V`, `selfNormalizedGram V X t ω` is positive definite everywhere. -/
theorem posDef_selfNormalizedGram {V : Matrix d d ℝ} (hV : V.PosDef)
    (X : ℕ → Ω → d → ℝ) (t : ℕ) (ω : Ω) : (selfNormalizedGram V X t ω).PosDef := by
  induction t with
  | zero => simpa using hV
  | succ t ih =>
    rw [selfNormalizedGram_succ]
    exact ih.add_posSemidef (by simpa using Matrix.posSemidef_vecMulVec_self_star (X t ω))

/-- Loewner lower bound `V ≤ selfNormalizedGram V X t ω`. -/
theorem le_selfNormalizedGram (V : Matrix d d ℝ) (X : ℕ → Ω → d → ℝ) (t : ℕ)
    (ω : Ω) : V ≤ selfNormalizedGram V X t ω := by
  rw [selfNormalizedGram_def, Matrix.le_iff, add_sub_cancel_left, ← Matrix.nonneg_iff_posSemidef]
  exact Finset.sum_nonneg fun s _ ↦
    Matrix.nonneg_iff_posSemidef.mpr (by simpa using Matrix.posSemidef_vecMulVec_self_star (X s ω))

/-- Determinant monotonicity `V.det ≤ (selfNormalizedGram V X t ω).det` for `V.PosDef`. -/
theorem det_le_det_selfNormalizedGram [Fintype d] [DecidableEq d] {V : Matrix d d ℝ}
    (hV : V.PosDef) (X : ℕ → Ω → d → ℝ) (t : ℕ) (ω : Ω) :
    V.det ≤ (selfNormalizedGram V X t ω).det :=
  hV.posSemidef.det_le_det (le_selfNormalizedGram V X t ω)

/-- Noise-weighted vector sum `S_t(ω) = ∑_{s < t} η_s(ω) • X_s(ω)`. -/
def selfNormalizedSumVec (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : d → ℝ :=
  ∑ s ∈ Finset.range t, η s ω • X s ω

theorem selfNormalizedSumVec_def (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    selfNormalizedSumVec X η t ω = ∑ s ∈ Finset.range t, η s ω • X s ω := by rfl

@[simp, grind =]
theorem selfNormalizedSumVec_zero (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (ω : Ω) :
    selfNormalizedSumVec X η 0 ω = 0 := by simp [selfNormalizedSumVec_def]

@[simp, grind =]
theorem selfNormalizedSumVec_succ (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    selfNormalizedSumVec X η (t + 1) ω = selfNormalizedSumVec X η t ω + η t ω • X t ω := by
  rw [selfNormalizedSumVec_def, Finset.sum_range_succ, ← selfNormalizedSumVec_def]

/-- Laplace-mixture process `√(det V / det V_t(ω)) * exp(S_t(ω)ᵀ V_t(ω)⁻¹ S_t(ω) / (2 R^2))`. -/
def selfNormalizedMixture [Fintype d] [DecidableEq d] (V : Matrix d d ℝ) (R : ℝ≥0)
    (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (V.det / (selfNormalizedGram V X t ω).det) *
    Real.exp (dotProduct (selfNormalizedSumVec X η t ω)
      ((selfNormalizedGram V X t ω)⁻¹.mulVec (selfNormalizedSumVec X η t ω)) / (2 * (R : ℝ) ^ 2))

theorem selfNormalizedMixture_def [Fintype d] [DecidableEq d] (V : Matrix d d ℝ) (R : ℝ≥0)
    (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    selfNormalizedMixture V R X η t ω = Real.sqrt (V.det / (selfNormalizedGram V X t ω).det) *
      Real.exp (dotProduct (selfNormalizedSumVec X η t ω)
        ((selfNormalizedGram V X t ω)⁻¹.mulVec (selfNormalizedSumVec X η t ω)) /
        (2 * (R : ℝ) ^ 2)) := by rfl

@[simp, grind =]
theorem selfNormalizedMixture_zero [Fintype d] [DecidableEq d] {V : Matrix d d ℝ}
    (hV : V.PosDef) (R : ℝ≥0) (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (ω : Ω) :
    selfNormalizedMixture V R X η 0 ω = 1 := by
  simp [selfNormalizedMixture_def, div_self hV.det_pos.ne']

/-- Nonnegativity of `selfNormalizedMixture`. -/
theorem selfNormalizedMixture_nonneg [Fintype d] [DecidableEq d] (V : Matrix d d ℝ) (R : ℝ≥0)
    (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ selfNormalizedMixture V R X η t ω :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)

/-- Strict positivity of `selfNormalizedMixture` for positive-definite `V`. -/
theorem selfNormalizedMixture_pos [Fintype d] [DecidableEq d] {V : Matrix d d ℝ}
    (hV : V.PosDef) (R : ℝ≥0) (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 < selfNormalizedMixture V R X η t ω :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hV.det_pos (posDef_selfNormalizedGram hV X t ω).det_pos))
    (Real.exp_pos _)
end SelfNormalizedDefs

section InternalHelpers

private lemma ae_condExpKernel_eq_of_measurable {Ω F : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [NormedAddCommGroup F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (hm : m ≤ mΩ) {g : Ω → F}
    (hg : Measurable[m] g) : ∀ᵐ ω ∂μ, ∀ᵐ y ∂(condExpKernel μ m ω), g y = g ω := by
  have hS : MeasurableSet[m.prod mΩ] {p : Ω × Ω | g p.2 = g p.1} := by
    rw [show {p : Ω × Ω | g p.2 = g p.1} = (fun p : Ω × Ω ↦ g p.2 - g p.1) ⁻¹' {0} by
      ext p; simp [sub_eq_zero]]
    exact (((hg.mono hm le_rfl).comp measurable_snd).sub (hg.comp measurable_fst))
      (measurableSet_singleton 0)
  have hdiag : Measurable[mΩ, m.prod mΩ] Function.diag :=
    (measurable_id.mono le_rfl hm).prodMk measurable_id
  have hzero : ((μ.trim hm) ⊗ₘ condExpKernel μ m) {p : Ω × Ω | g p.2 = g p.1}ᶜ = 0 := by
    rw [compProd_trim_condExpKernel hm, Measure.map_apply hdiag hS.compl,
      show Function.diag ⁻¹' {p : Ω × Ω | g p.2 = g p.1}ᶜ = (∅ : Set Ω) by ext ω; simp,
      measure_empty]
  exact ae_of_ae_trim hm ((Measure.ae_compProd_iff hS).mp
    (by filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with p hp; simpa using hp))

private lemma measurable_selfNormalizedSumVec_of_measurable {Ω d : Type*} {m : MeasurableSpace Ω}
    {X : ℕ → Ω → d → ℝ} {η : ℕ → Ω → ℝ} {t : ℕ} (hX : ∀ s < t, Measurable[m] (X s))
    (hη : ∀ s < t, Measurable[m] (η s)) : Measurable[m] (selfNormalizedSumVec X η t) :=
  measurable_pi_iff.mpr fun i ↦ by
    simp only [selfNormalizedSumVec_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum (Finset.range t) fun s hs ↦
      (hη s (Finset.mem_range.mp hs)).mul (measurable_pi_iff.mp (hX s (Finset.mem_range.mp hs)) i)

private lemma hasCondSubgaussianMGF_zero_const {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) (c : ℝ≥0) :
    ProbabilityTheory.HasCondSubgaussianMGF m hm (fun _ : Ω ↦ (0 : ℝ)) c μ := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  filter_upwards [(ProbabilityTheory.HasCondSubgaussianMGF.fun_zero (m := m) (hm := hm)
    (μ := μ)).mgf_le] with ω hω t
  refine (hω t).trans ?_; simp only [NNReal.coe_zero, zero_mul, zero_div]
  exact Real.exp_le_exp.mpr (div_nonneg (mul_nonneg c.coe_nonneg (sq_nonneg t)) zero_le_two)

variable {Ω d : Type*} [Fintype d] [DecidableEq d]

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix d d ℝ) (x y : EuclideanSpace ℝ d) :
    ⟪x, A.toEuclideanLin y⟫ = dotProduct x.ofLp (A.mulVec y.ofLp) := by
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
  simp [PiLp.inner_apply, dotProduct, Matrix.mulVec, mul_comm]

private lemma inv_det_rpow_neg_half {A : Matrix d d ℝ} (hA : A.PosDef) :
    (A⁻¹).det ^ (-(1 : ℝ) / 2) = Real.sqrt A.det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.inv_rpow hA.det_pos.le,
    ← Real.rpow_neg hA.det_pos.le, show -(-(1 : ℝ) / 2) = 1 / 2 by ring, Real.sqrt_eq_rpow]

private def directionalExpProcess (R : ℝ≥0) (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ d) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (dotProduct ξ.ofLp (selfNormalizedSumVec X η t ω) / (R : ℝ) -
    (1 / 2) * ∑ s ∈ Finset.range t, (dotProduct ξ.ofLp (X s ω)) ^ 2)

private lemma lintegral_directionalExpProcess_eq {V : Matrix d d ℝ} (hV : V.PosDef) {R : ℝ≥0}
    (hR : 0 < R) (X : ℕ → Ω → d → ℝ) (η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ∫⁻ ξ : EuclideanSpace ℝ d, ENNReal.ofReal (directionalExpProcess R X η ξ t ω)
        ∂(ProbabilityTheory.multivariateGaussian 0 V⁻¹) =
      ENNReal.ofReal (selfNormalizedMixture V R X η t ω) := by
  have hR_pos : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR
  set G := selfNormalizedGram V X t ω
  have hG : G.PosDef := posDef_selfNormalizedGram hV X t ω
  let b : d → ℝ := (1 / (R : ℝ)) • selfNormalizedSumVec X η t ω
  have hV_u : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hG_u : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  let m : EuclideanSpace ℝ d := WithLp.toLp 2 (G⁻¹.mulVec b)
  have hGm : G.mulVec m.ofLp = b := by
    change G.mulVec (G⁻¹.mulVec b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_u, Matrix.one_mulVec]
  have hpdf_eq : ∀ ξ : EuclideanSpace ℝ d,
      TauCeti.Probability.multivariateGaussianPDFReal 0 V⁻¹ ξ * directionalExpProcess R X η ξ t ω =
        selfNormalizedMixture V R X η t ω *
          TauCeti.Probability.multivariateGaussianPDFReal m G⁻¹ ξ := fun ξ ↦ by
    have hsum : ∑ s ∈ Finset.range t, (dotProduct ξ.ofLp (X s ω)) ^ 2 =
        dotProduct ξ.ofLp ((G - V).mulVec ξ.ofLp) := by
      simp only [G, selfNormalizedGram_def, add_sub_cancel_left, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
        mul_assoc, mul_left_comm, mul_comm]
    have hb : dotProduct ξ.ofLp (selfNormalizedSumVec X η t ω) / (R : ℝ) = dotProduct ξ.ofLp b := by
      simp [b, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
    have hbG : dotProduct b (G⁻¹.mulVec b) / 2 = dotProduct (selfNormalizedSumVec X η t ω)
        (G⁻¹.mulVec (selfNormalizedSumVec X η t ω)) / (2 * (R : ℝ) ^ 2) := by
      dsimp only [b]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]; field_simp [hR_pos.ne']
    rw [congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def 0 V⁻¹) ξ,
      congr_fun (TauCeti.Probability.multivariateGaussianPDFReal_def m G⁻¹) ξ]
    simp only [directionalExpProcess, hsum, hb, selfNormalizedMixture_def, sub_zero,
      Matrix.nonsing_inv_nonsing_inv (A := V) hV_u, Matrix.nonsing_inv_nonsing_inv (A := G) hG_u,
      inv_det_rpow_neg_half hV, inv_det_rpow_neg_half hG, inner_toEuclideanLin_eq_dotProduct,
      WithLp.ofLp_sub]
    rw [show selfNormalizedGram V X t ω = G from rfl, ← hbG]
    have hmGξ : dotProduct m.ofLp (G.mulVec ξ.ofLp) = dotProduct ξ.ofLp b := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.isHermitian_iff_isSymm.mp hG.1, hGm, dotProduct_comm]
    have hexp_arg : -dotProduct ξ.ofLp (V.mulVec ξ.ofLp) / 2 +
          (dotProduct ξ.ofLp b - (1 / 2) * dotProduct ξ.ofLp ((G - V).mulVec ξ.ofLp)) =
        dotProduct b (G⁻¹.mulVec b) / 2 +
          (-dotProduct (ξ.ofLp - m.ofLp) (G.mulVec (ξ.ofLp - m.ofLp)) / 2) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, hGm, hmGξ, dotProduct_comm m.ofLp b]; ring
    have hsqrt_div : Real.sqrt V.det = Real.sqrt (V.det / G.det) * Real.sqrt G.det := by
      rw [Real.sqrt_div hV.det_pos.le, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hG.det_pos).ne']
    rw [mul_assoc (_ * _), ← Real.exp_add, hexp_arg, Real.exp_add, hsqrt_div]; ring
  have hint_val : ∫ ξ, directionalExpProcess R X η ξ t ω
      ∂(ProbabilityTheory.multivariateGaussian 0 V⁻¹) = selfNormalizedMixture V R X η t ω := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hV.inv 0,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 V⁻¹)
        (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDF_lt_top 0 V⁻¹))]
    simp only [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, hpdf_eq]
    rw [integral_const_mul]
    have hprob : ∫ _ : EuclideanSpace ℝ d, (1 : ℝ)
        ∂(ProbabilityTheory.multivariateGaussian m G⁻¹) = 1 := by simp
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hG.inv m,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF m G⁻¹)
        (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDF_lt_top m G⁻¹))] at hprob
    have hint1 : ∫ ξ, TauCeti.Probability.multivariateGaussianPDFReal m G⁻¹ ξ = 1 := by
      simpa [TauCeti.Probability.toReal_multivariateGaussianPDF] using hprob
    rw [hint1, mul_one]
  have hint : Integrable (directionalExpProcess R X η · t ω)
      (ProbabilityTheory.multivariateGaussian 0 V⁻¹) := by
    by_contra hnot
    exact (selfNormalizedMixture_pos hV R X η t ω).ne' (hint_val.symm.trans (integral_undef hnot))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _), hint_val]

private lemma measurable_det_and_quad {m : MeasurableSpace Ω} (V : Matrix d d ℝ)
    {X : ℕ → Ω → d → ℝ} {η : ℕ → Ω → ℝ} {t : ℕ} (hX : ∀ s < t, Measurable[m] (X s))
    (hη : ∀ s < t, Measurable[m] (η s)) :
    Measurable[m] (fun ω ↦ (selfNormalizedGram V X t ω).det) ∧
      Measurable[m] (fun ω ↦ dotProduct (selfNormalizedSumVec X η t ω)
        ((selfNormalizedGram V X t ω)⁻¹.mulVec (selfNormalizedSumVec X η t ω))) := by
  have hG : Measurable[m] (selfNormalizedGram V X t) := measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun j ↦ by
      simp only [selfNormalizedGram_def, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
      exact measurable_const.add (Finset.measurable_sum (Finset.range t) fun s hs ↦
        (measurable_pi_iff.mp (hX s (Finset.mem_range.mp hs)) i).mul
          (measurable_pi_iff.mp (hX s (Finset.mem_range.mp hs)) j))
  have hinv : Measurable (fun A : Matrix d d ℝ ↦ A⁻¹) := measurable_pi_iff.mpr fun i ↦
    measurable_pi_iff.mpr fun j ↦ by
      simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul,
        Ring.inverse_eq_inv']
      refine (Continuous.matrix_det continuous_id).measurable.inv.mul (Continuous.measurable
        (Continuous.matrix_det (continuous_pi fun r ↦ continuous_pi fun c ↦ ?_)))
      simp only [Matrix.updateRow_apply]; split_ifs
      · exact continuous_const
      · exact (continuous_apply c).comp (continuous_apply r)
  have hS := measurable_selfNormalizedSumVec_of_measurable hX hη
  have hinvG := hinv.comp hG
  refine ⟨(Continuous.matrix_det continuous_id).measurable.comp hG, ?_⟩
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_iff.mp hS i).mul
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_iff.mp (measurable_pi_iff.mp hinvG i) j).mul (measurable_pi_iff.mp hS j))

private def selfNormalizedExceeds (V : Matrix d d ℝ) (R : ℝ≥0) (X : ℕ → Ω → d → ℝ)
    (η : ℕ → Ω → ℝ) (δ : ℝ) (t : ℕ) (ω : Ω) : Prop :=
  (R : ℝ) * Real.sqrt (2 * Real.log (Real.sqrt (selfNormalizedGram V X t ω).det /
    (Real.sqrt V.det * δ))) < ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram V X t ω))⁻¹.mulVec
      (selfNormalizedSumVec X η t ω))‖

private lemma measurableSet_selfNormalizedExceeds {mΩ : MeasurableSpace Ω} {V : Matrix d d ℝ}
    (hV : V.PosDef) (R : ℝ≥0) (δ : ℝ) {X : ℕ → Ω → d → ℝ} {η : ℕ → Ω → ℝ} {t : ℕ}
    (hX : ∀ s < t, Measurable (X s)) (hη : ∀ s < t, Measurable (η s)) :
    MeasurableSet {ω : Ω | selfNormalizedExceeds V R X η δ t ω} := by
  have hnorm_eq : ∀ ω : Ω, ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram V X t ω))⁻¹.mulVec
      (selfNormalizedSumVec X η t ω))‖ = Real.sqrt (dotProduct (selfNormalizedSumVec X η t ω)
        ((selfNormalizedGram V X t ω)⁻¹.mulVec (selfNormalizedSumVec X η t ω))) := fun ω ↦ by
    rw [← (posDef_selfNormalizedGram hV X t ω).norm_sq_inv_sqrt_mulVec,
      Real.sqrt_sq (norm_nonneg _)]
  simp_rw [selfNormalizedExceeds, hnorm_eq]
  obtain ⟨hdetG, hquad⟩ := measurable_det_and_quad V hX hη
  exact measurableSet_lt (measurable_const.mul (Real.continuous_sqrt.measurable.comp
    (measurable_const.mul (Real.measurable_log.comp
      ((Real.continuous_sqrt.measurable.comp hdetG).div_const _)))))
    (Real.continuous_sqrt.measurable.comp hquad)
end InternalHelpers

section SelfNormalizedBound
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {d : Type*} [Fintype d] [DecidableEq d]

/-- **Laplace-mixture supermartingale theorem** (Abbasi-Yadkori, Pál, and Szepesvári, 2011):
for positive-definite `V`, `0 < R`, `ℱ`-predictable features `X`, and `ℱ (s + 1)`-measurable
conditionally `R ^ 2`-sub-Gaussian scalar noise `η`, `selfNormalizedMixture V R X η` is an
`(ℱ, μ)`-supermartingale. -/
theorem supermartingale_selfNormalizedMixture {V : Matrix d d ℝ} (hV : V.PosDef) {R : ℝ≥0}
    (hR : 0 < R) {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → d → ℝ} (hX : ∀ s, Measurable[ℱ s] (X s))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hη : ∀ s, ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η s) (R ^ 2) μ) :
    Supermartingale (selfNormalizedMixture V R X η) ℱ μ := by
  have hR_pos : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR
  let M := selfNormalizedMixture V R X η
  let ν : Measure (EuclideanSpace ℝ d) := ProbabilityTheory.multivariateGaussian 0 V⁻¹
  have hadp : StronglyAdapted ℱ M := fun t ↦ by
    obtain ⟨hdetG, hquad⟩ := measurable_det_and_quad V
      (fun s hs ↦ (hX s).mono (ℱ.mono hs.le) le_rfl)
      (fun s hs ↦ (hη_meas s).mono (ℱ.mono (Nat.succ_le_of_lt hs)) le_rfl)
    exact ((Real.continuous_sqrt.measurable.comp (measurable_const.div hdetG)).mul
      (Real.continuous_exp.measurable.comp (hquad.div_const _))).stronglyMeasurable
  have hstep_lintegral : ∀ t : ℕ, ∀ᵐ ω ∂μ,
      ∫⁻ y, ENNReal.ofReal (M (t + 1) y) ∂(condExpKernel μ (ℱ t) ω) ≤ ENNReal.ofReal (M t ω) :=
    fun t ↦ by
      have hS_meas := measurable_selfNormalizedSumVec_of_measurable (X := X) (η := η) (t := t)
        (fun s hs ↦ (hX s).mono (ℱ.mono hs.le) le_rfl)
        (fun s hs ↦ (hη_meas s).mono (ℱ.mono (Nat.succ_le_of_lt hs)) le_rfl)
      have hXs_eq : ∀ᵐ ω ∂μ, ∀ s ∈ Finset.range t, ∀ᵐ y ∂(condExpKernel μ (ℱ t) ω),
          X s y = X s ω := (ae_ball_iff (Finset.range t).countable_toSet).mpr fun s hs ↦
        ae_condExpKernel_eq_of_measurable μ (ℱ.le t)
          ((hX s).mono (ℱ.mono (Finset.mem_range.mp hs).le) le_rfl)
      filter_upwards [ae_condExpKernel_eq_of_measurable μ (ℱ.le t) (hX t),
        ae_condExpKernel_eq_of_measurable μ (ℱ.le t) hS_meas, hXs_eq,
        ae_of_ae_trim (ℱ.le t) (hη t).mgf_le, ae_of_ae_trim (μ := μ) (ℱ.le t)
          (ProbabilityTheory.Kernel.HasSubgaussianMGF.ae_forall_integrable_exp_mul (hη t))]
        with ω hXt hSt hXs hmgf_ω hint_ω
      let κ : Measure Ω := condExpKernel μ (ℱ t) ω
      have hXs_all : ∀ᵐ y ∂κ, ∀ s ∈ Finset.range t, X s y = X s ω :=
        (ae_ball_iff (Finset.range t).countable_toSet).mpr hXs
      have hD_meas : Measurable (fun p : Ω × EuclideanSpace ℝ d ↦
          ENNReal.ofReal (directionalExpProcess R X η p.2 (t + 1) p.1)) := by
        have hS1 := measurable_selfNormalizedSumVec_of_measurable (X := X) (η := η) (t := t + 1)
          (fun s _ ↦ (hX s).mono (ℱ.le s) le_rfl)
          (fun s _ ↦ (hη_meas s).mono (ℱ.le (s + 1)) le_rfl)
        refine Measurable.ennreal_ofReal
          (Real.continuous_exp.measurable.comp (Measurable.sub ?_ ?_))
        · simp only [dotProduct]
          exact (Finset.measurable_sum Finset.univ fun i _ ↦
            ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd).mul
              ((measurable_pi_iff.mp hS1 i).comp measurable_fst)).div_const _
        · refine measurable_const.mul (Finset.measurable_sum (Finset.range (t + 1)) fun s _ ↦ ?_)
          have hXs_m := (hX s).mono (ℱ.le s) le_rfl; simp only [dotProduct]
          exact (Finset.measurable_sum Finset.univ fun i _ ↦
            ((EuclideanSpace.proj i).continuous.measurable.comp measurable_snd).mul
              ((measurable_pi_iff.mp hXs_m i).comp measurable_fst)).pow_const 2
      have htonelli : ∫⁻ y, (∫⁻ ξ, ENNReal.ofReal (directionalExpProcess R X η ξ (t + 1) y) ∂ν) ∂κ =
          ∫⁻ ξ, (∫⁻ y, ENNReal.ofReal (directionalExpProcess R X η ξ (t + 1) y) ∂κ) ∂ν :=
        (lintegral_prod _ hD_meas.aemeasurable).symm.trans (lintegral_prod_symm' _ hD_meas)
      rw [lintegral_congr fun y ↦ (lintegral_directionalExpProcess_eq hV hR X η (t + 1) y).symm,
        htonelli, ← lintegral_directionalExpProcess_eq hV hR X η t ω]
      refine lintegral_mono fun ξ ↦ ?_
      set lam : ℝ := dotProduct ξ.ofLp (X t ω) / (R : ℝ)
      have hD_nn : 0 ≤ directionalExpProcess R X η ξ t ω := Real.exp_nonneg _
      have hae_fac : (fun y ↦ ENNReal.ofReal (directionalExpProcess R X η ξ (t + 1) y)) =ᵐ[κ]
          fun y ↦ ENNReal.ofReal (directionalExpProcess R X η ξ t ω *
            Real.exp (-(1 / 2) * (dotProduct ξ.ofLp (X t ω)) ^ 2)) *
            ENNReal.ofReal (Real.exp (lam * η t y)) := by
        filter_upwards [hXt, hSt, hXs_all] with y hyX hyS hyXs
        have hsum_eq : ∑ s ∈ Finset.range t, (dotProduct ξ.ofLp (X s y)) ^ 2 =
            ∑ s ∈ Finset.range t, (dotProduct ξ.ofLp (X s ω)) ^ 2 :=
          Finset.sum_congr rfl fun s hs ↦ by rw [hyXs s hs]
        rw [← ENNReal.ofReal_mul (mul_nonneg hD_nn (Real.exp_nonneg _))]; congr 1
        simp only [directionalExpProcess, selfNormalizedSumVec_succ, Finset.sum_range_succ,
          hyS, hyX, hsum_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, lam]
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [lintegral_congr_ae hae_fac, lintegral_const_mul'' _
        (((hη_meas t).mono (ℱ.le (t + 1)) le_rfl).const_mul lam).exp.ennreal_ofReal.aemeasurable,
        ← ofReal_integral_eq_lintegral_ofReal (hint_ω lam) (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
      have hmgf_bound : ∫ y, Real.exp (lam * η t y) ∂κ ≤
          Real.exp ((1 / 2) * (dotProduct ξ.ofLp (X t ω)) ^ 2) := (hmgf_ω lam).trans_eq
        (by simp only [lam, NNReal.coe_pow]; congr 1; field_simp [hR_pos.ne'])
      refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hmgf_bound) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hD_nn (Real.exp_nonneg _)),
        mul_assoc, ← Real.exp_add]; simp
  have hint : ∀ t : ℕ, Integrable (M t) μ := fun t ↦ by
    induction t with
    | zero =>
      rw [show M 0 = fun _ ↦ (1 : ℝ) from funext (selfNormalizedMixture_zero hV R X η)]
      exact integrable_const 1
    | succ t iht =>
      have hm_meas : Measurable (M (t + 1)) := (hadp (t + 1)).measurable.mono (ℱ.le (t + 1)) le_rfl
      refine ⟨hm_meas.aestronglyMeasurable, ?_⟩
      have hnorm_eq : ∀ s y, ‖M s y‖ₑ = ENNReal.ofReal (M s y) := fun s y ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (selfNormalizedMixture_nonneg V R X η s y)]
      simp_rw [hasFiniteIntegral_def, hnorm_eq (t + 1)]
      have htrim_step : ∀ᵐ ω ∂(μ.trim (ℱ.le t)),
          ∫⁻ y, ENNReal.ofReal (M (t + 1) y) ∂(condExpKernel μ (ℱ t) ω) ≤
            ENNReal.ofReal (M t ω) := by
        have hS : MeasurableSet[ℱ t] {ω | ∫⁻ y, ENNReal.ofReal (M (t + 1) y)
            ∂(condExpKernel μ (ℱ t) ω) ≤ ENNReal.ofReal (M t ω)}ᶜ :=
          (measurableSet_le hm_meas.ennreal_ofReal.lintegral_kernel
            (hadp t).measurable.ennreal_ofReal).compl
        rw [Filter.eventually_iff, mem_ae_iff, trim_measurableSet_eq (ℱ.le t) hS]
        exact mem_ae_iff.mp (hstep_lintegral t)
      rw [← condExpKernel_comp_trim (μ := μ) (ℱ.le t), Measure.lintegral_bind
        (Kernel.measurable (condExpKernel μ (ℱ t))).aemeasurable
        hm_meas.ennreal_ofReal.aemeasurable]
      refine (lintegral_mono_ae htrim_step).trans_lt ?_
      rw [lintegral_trim (ℱ.le t) (hadp t).measurable.ennreal_ofReal]
      simpa only [hasFiniteIntegral_def, hnorm_eq t] using iht.hasFiniteIntegral
  refine supermartingale_nat hadp hint fun t ↦ ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel (ℱ.le t) (hint (t + 1)),
    (hint (t + 1)).condExpKernel_ae (m := ℱ t), hstep_lintegral t] with ω hker hint_κ hle
  rw [hker, ← ENNReal.ofReal_le_ofReal_iff (selfNormalizedMixture_nonneg V R X η t ω),
    ofReal_integral_eq_lintegral_ofReal hint_κ
      (ae_of_all _ (selfNormalizedMixture_nonneg V R X η (t + 1)))]
  exact hle

/-- **Abbasi-Yadkori, Pál, and Szepesvári (2011, Theorem 1) self-normalized bound**:
for positive-definite `V`, any `R : ℝ≥0`, predictable vector process `X`, conditionally
`R ^ 2`-sub-Gaussian scalar noise `η`, and `δ ∈ Set.Ioo 0 1`, the probability that
`‖V_t⁻¹/² S_t‖₂` ever exceeds `R * √(2 * log (√(det V_t) / (√(det V) * δ)))` is at most `δ`. -/
theorem abbasiYadkori_selfNormalized_bound {V : Matrix d d ℝ} (hV : V.PosDef) (R : ℝ≥0)
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → d → ℝ} (hX : ∀ s, Measurable[ℱ s] (X s))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hη : ∀ s, ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η s) (R ^ 2) μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | ∃ t : ℕ,
      (R : ℝ) * Real.sqrt (2 * Real.log (Real.sqrt (selfNormalizedGram V X t ω).det /
        (Real.sqrt V.det * δ))) < ‖WithLp.toLp 2
          ((CFC.sqrt (selfNormalizedGram V X t ω))⁻¹.mulVec (selfNormalizedSumVec X η t ω))‖} ≤
      δ := by
  change μ.real {ω | ∃ t : ℕ, selfNormalizedExceeds V R X η δ t ω} ≤ δ
  rcases eq_zero_or_pos R with rfl | hR
  · have hall : ∀ᵐ ω ∂μ, ∀ s : ℕ, η s ω = 0 := ae_all_iff.mpr fun s ↦ by
      have h0 : ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η s) 0 μ := by
        simpa using hη s
      have hker :=
        ProbabilityTheory.Kernel.HasSubgaussianMGF.ae_eq_zero_of_hasSubgaussianMGF_zero' h0
      rwa [condExpKernel_comp_trim (ℱ.le s)] at hker
    have hnull : μ {ω | ∃ t : ℕ, selfNormalizedExceeds V 0 X η δ t ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hall] with ω hω ⟨t, ht⟩
      have hS0 : selfNormalizedSumVec X η t ω = 0 := by simp [selfNormalizedSumVec_def, hω]
      simp [selfNormalizedExceeds, hS0] at ht
    rw [Measure.real, hnull, ENNReal.toReal_zero]; exact hδ.1.le
  · have hR_pos : 0 < (R : ℝ) := NNReal.coe_pos.mpr hR
    have hsm := supermartingale_selfNormalizedMixture hV hR hX hη_meas hη
    have hville := hsm.measureReal_exists_one_div_le_le
      (fun t ↦ ae_of_all _ (selfNormalizedMixture_nonneg V R X η t))
      (by simp [selfNormalizedMixture_zero hV]) hδ.1
    refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ?_)).trans hville
    intro ω ⟨t, ht⟩; refine ⟨t, ?_⟩
    set G := selfNormalizedGram V X t ω; set S := selfNormalizedSumVec X η t ω
    have hG : G.PosDef := posDef_selfNormalizedGram hV X t ω
    have hsqrtV_pos : 0 < Real.sqrt V.det := Real.sqrt_pos.mpr hV.det_pos
    have hsqrtG_pos : 0 < Real.sqrt G.det := Real.sqrt_pos.mpr hG.det_pos
    have hden_pos : 0 < Real.sqrt V.det * δ := mul_pos hsqrtV_pos hδ.1
    have hlog_pos : 0 < Real.log (Real.sqrt G.det / (Real.sqrt V.det * δ)) :=
      Real.log_pos ((one_lt_div hden_pos).mpr ((mul_lt_mul_of_pos_left hδ.2 hsqrtV_pos).trans_le
        ((mul_one _).le.trans (Real.sqrt_le_sqrt (det_le_det_selfNormalizedGram hV X t ω)))))
    have hsq_lt := pow_lt_pow_left₀ ht (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by positivity), hG.norm_sq_inv_sqrt_mulVec] at hsq_lt
    have hdiv_lt : Real.log (Real.sqrt G.det / (Real.sqrt V.det * δ)) <
        dotProduct S (G⁻¹.mulVec S) / (2 * (R : ℝ) ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hexp_le : Real.sqrt G.det / (Real.sqrt V.det * δ) ≤
        Real.exp (dotProduct S (G⁻¹.mulVec S) / (2 * (R : ℝ) ^ 2)) := by
      rw [← Real.exp_log (div_pos hsqrtG_pos hden_pos)]; exact (Real.exp_lt_exp.mpr hdiv_lt).le
    calc 1 / δ = Real.sqrt (V.det / G.det) * (Real.sqrt G.det / (Real.sqrt V.det * δ)) := by
          rw [Real.sqrt_div hV.det_pos.le]; field_simp [hsqrtV_pos.ne', hsqrtG_pos.ne', hδ.1.ne']
      _ ≤ selfNormalizedMixture V R X η t ω :=
          mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)

/-- Complementary anytime high-probability form of `abbasiYadkori_selfNormalized_bound`. -/
theorem abbasiYadkori_selfNormalized_bound_compl {V : Matrix d d ℝ} (hV : V.PosDef) (R : ℝ≥0)
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → d → ℝ} (hX : ∀ s, Measurable[ℱ s] (X s))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ s, Measurable[ℱ (s + 1)] (η s))
    (hη : ∀ s, ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η s) (R ^ 2) μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ μ.real {ω | ∀ t : ℕ, ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram V X t ω))⁻¹.mulVec
      (selfNormalizedSumVec X η t ω))‖ ≤ (R : ℝ) * Real.sqrt (2 * Real.log
        (Real.sqrt (selfNormalizedGram V X t ω).det / (Real.sqrt V.det * δ)))} := by
  let B : Set Ω := ⋃ t : ℕ, {ω | selfNormalizedExceeds V R X η δ t ω}
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun t ↦
    measurableSet_selfNormalizedExceeds hV R δ
      (fun s _ ↦ (hX s).mono (ℱ.le s) le_rfl) (fun s _ ↦ (hη_meas s).mono (ℱ.le (s + 1)) le_rfl)
  have hB_le : μ.real B ≤ δ := by
    simpa only [B, Set.iUnion_ofPred, selfNormalizedExceeds] using
      abbasiYadkori_selfNormalized_bound hV R hX hη_meas hη hδ
  have hle : 1 - δ ≤ μ.real Bᶜ := by rw [measureReal_compl hB_meas, probReal_univ]; linarith
  refine hle.trans_eq (congr_arg μ.real ?_); ext ω; simp [B, selfNormalizedExceeds, not_lt]

/-- Single-horizon specialization of `abbasiYadkori_selfNormalized_bound` at horizon `N : ℕ`
requiring measurability and conditional sub-Gaussianity only for steps `s < N`. -/
theorem abbasiYadkori_selfNormalized_bound_single {V : Matrix d d ℝ} (hV : V.PosDef) (R : ℝ≥0)
    {ℱ : Filtration ℕ mΩ} (N : ℕ) {X : ℕ → Ω → d → ℝ} (hX : ∀ s < N, Measurable[ℱ s] (X s))
    {η : ℕ → Ω → ℝ} (hη_meas : ∀ s < N, Measurable[ℱ (s + 1)] (η s))
    (hη : ∀ s < N, ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η s) (R ^ 2) μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | (R : ℝ) * Real.sqrt (2 * Real.log (Real.sqrt (selfNormalizedGram V X N ω).det /
      (Real.sqrt V.det * δ))) < ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram V X N ω))⁻¹.mulVec
        (selfNormalizedSumVec X η N ω))‖} ≤ δ := by
  let X' : ℕ → Ω → d → ℝ := fun s ↦ if s < N then X s else fun _ ↦ 0
  let η' : ℕ → Ω → ℝ := fun s ↦ if s < N then η s else fun _ ↦ 0
  have hX' : ∀ s, Measurable[ℱ s] (X' s) := fun s ↦ by
    by_cases hs : s < N
    · simpa [X', hs] using hX s hs
    · simp [X', hs, measurable_const]
  have hη'_meas : ∀ s, Measurable[ℱ (s + 1)] (η' s) := fun s ↦ by
    by_cases hs : s < N
    · simpa [η', hs] using hη_meas s hs
    · simp [η', hs, measurable_const]
  have hη' : ∀ s, ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η' s) (R ^ 2) μ :=
    fun s ↦ by
      by_cases hs : s < N
      · simpa [η', hs] using hη s hs
      · simpa [η', hs] using hasCondSubgaussianMGF_zero_const (ℱ.le s) (R ^ 2)
  have hG_eq : ∀ ω, selfNormalizedGram V X' N ω = selfNormalizedGram V X N ω := fun ω ↦
    congr_arg (V + ·) (Finset.sum_congr rfl fun s hs ↦ by simp [X', Finset.mem_range.mp hs])
  have hS_eq : ∀ ω, selfNormalizedSumVec X' η' N ω = selfNormalizedSumVec X η N ω := fun ω ↦
    Finset.sum_congr rfl fun s hs ↦ by simp [X', η', Finset.mem_range.mp hs]
  refine (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω ↦ ?_)).trans
    (abbasiYadkori_selfNormalized_bound hV R hX' hη'_meas hη' hδ)
  exact ⟨N, by simpa [hG_eq ω, hS_eq ω] using hω⟩

/-- Complementary high-probability form of `abbasiYadkori_selfNormalized_bound_single` at `N`. -/
theorem abbasiYadkori_selfNormalized_bound_single_compl {V : Matrix d d ℝ} (hV : V.PosDef)
    (R : ℝ≥0) {ℱ : Filtration ℕ mΩ} (N : ℕ) {X : ℕ → Ω → d → ℝ}
    (hX : ∀ s < N, Measurable[ℱ s] (X s)) {η : ℕ → Ω → ℝ}
    (hη_meas : ∀ s < N, Measurable[ℱ (s + 1)] (η s))
    (hη : ∀ s < N, ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η s) (R ^ 2) μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ μ.real {ω | ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram V X N ω))⁻¹.mulVec
      (selfNormalizedSumVec X η N ω))‖ ≤ (R : ℝ) * Real.sqrt (2 * Real.log
        (Real.sqrt (selfNormalizedGram V X N ω).det / (Real.sqrt V.det * δ)))} := by
  let B : Set Ω := {ω | selfNormalizedExceeds V R X η δ N ω}
  have hB_meas : MeasurableSet B := measurableSet_selfNormalizedExceeds hV R δ
    (fun s hs ↦ (hX s hs).mono (ℱ.le s) le_rfl)
    (fun s hs ↦ (hη_meas s hs).mono (ℱ.le (s + 1)) le_rfl)
  have hB_le : μ.real B ≤ δ := abbasiYadkori_selfNormalized_bound_single hV R N hX hη_meas hη hδ
  have hle : 1 - δ ≤ μ.real Bᶜ := by rw [measureReal_compl hB_meas, probReal_univ]; linarith
  refine hle.trans_eq (congr_arg μ.real ?_); ext ω; simp [B, selfNormalizedExceeds, not_lt]
end SelfNormalizedBound

section Witnesses

private def fairCoinFin2 : Measure (Fin 2) := (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_fairCoinFin2 : IsProbabilityMeasure fairCoinFin2 := by
  refine ⟨?_⟩; simp only [fairCoinFin2, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat,
    ENat.toENNReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def revealFiltrationFin2 : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) where
  seq | 0 => ⊥ | _ + 1 => (inferInstance : MeasurableSpace (Fin 2))
  mono' := fun i j hij ↦ by
    cases i with | zero => exact bot_le | succ _ => cases j with | zero => omega | succ _ => rfl
  le' := fun i ↦ by cases i with | zero => exact bot_le | succ _ => exact le_rfl

/-- Concrete two-dimensional (`Fin 2 → ℝ`) non-vacuity witness on `Fin 2` with Rademacher noise
and adaptive features (`selfNormalizedGram` and `selfNormalizedSumVec` both vary with `ω`). -/
theorem exists_nontrivial_selfNormalized_fin_two :
    ∃ (μ : Measure (Fin 2)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)))
      (V : Matrix (Fin 2) (Fin 2) ℝ) (X : ℕ → Fin 2 → Fin 2 → ℝ) (η : ℕ → Fin 2 → ℝ)
      (_ : IsProbabilityMeasure μ), V.PosDef ∧ (∀ s, Measurable[ℱ s] (X s)) ∧
      (∀ s, Measurable[ℱ (s + 1)] (η s)) ∧
      (∀ s, ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η s) ((1 : ℝ≥0) ^ 2) μ) ∧
      selfNormalizedSumVec X η 1 0 ≠ selfNormalizedSumVec X η 1 1 ∧
      selfNormalizedGram V X 2 0 ≠ selfNormalizedGram V X 2 1 ∧
      Supermartingale (selfNormalizedMixture V 1 X η) ℱ μ ∧
      μ.real {ω | ∃ t : ℕ, Real.sqrt (2 * Real.log (Real.sqrt (selfNormalizedGram V X t ω).det /
        (Real.sqrt V.det * (1 / 2 : ℝ)))) < ‖WithLp.toLp 2
          ((CFC.sqrt (selfNormalizedGram V X t ω))⁻¹.mulVec (selfNormalizedSumVec X η t ω))‖} ≤
        (1 / 2 : ℝ) := by
  let μ := fairCoinFin2; let _ : IsProbabilityMeasure μ := isProbabilityMeasure_fairCoinFin2
  let ℱ := revealFiltrationFin2; let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : ℕ → Fin 2 → Fin 2 → ℝ
    | 0, _ => Pi.single 0 1
    | 1, ω => if ω = 0 then Pi.single 0 1 else Pi.single 1 1
    | _ + 2, _ => 0
  let η : ℕ → Fin 2 → ℝ | 0, ω => if ω = 0 then 1 else -1 | _ + 1, _ => 0
  have hX : ∀ s, Measurable[ℱ s] (X s)
    | 0 => measurable_const
    | 1 => by change Measurable (X 1); exact measurable_of_finite _
    | _ + 2 => measurable_const
  have hη_meas : ∀ s, Measurable[ℱ (s + 1)] (η s) := fun s ↦ by
    change Measurable (η s); exact measurable_of_finite _
  have hη : ∀ s, ProbabilityTheory.HasCondSubgaussianMGF (ℱ s) (ℱ.le s) (η s) ((1 : ℝ≥0) ^ 2) μ
    | 0 => by
      have hmean : μ[η 0 | ℱ 0] =ᵐ[μ] 0 := by
        change μ[η 0 | ⊥] =ᵐ[μ] 0; rw [condExp_bot]
        have hint_zero : ∫ ω : Fin 2, η 0 ω ∂μ = 0 := by
          rw [integral_fintype Integrable.of_finite]
          simp [Fin.sum_univ_two, η, μ, fairCoinFin2, Measure.real]
        exact ae_of_all _ fun _ ↦ hint_zero
      have hbdd : ∀ᵐ ω ∂μ, η 0 ω ∈ Set.Icc (-1 : ℝ) 1 :=
        ae_of_all _ fun ω ↦ by fin_cases ω <;> simp [η]
      have hsub := TauCeti.Probability.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero
        (μ := μ) (ℱ.le 0) (measurable_of_finite _) hbdd hmean
      rwa [show ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) ^ 2 by ext; norm_num] at hsub
    | s + 1 => hasCondSubgaussianMGF_zero_const (ℱ.le (s + 1)) ((1 : ℝ≥0) ^ 2)
  have hS_ne : selfNormalizedSumVec X η 1 0 ≠ selfNormalizedSumVec X η 1 1 := fun h ↦ by
    have h0 := congr_fun h 0; simp [selfNormalizedSumVec_def, X, η] at h0; norm_num at h0
  have hG_ne : selfNormalizedGram V X 2 0 ≠ selfNormalizedGram V X 2 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [selfNormalizedGram_def, Matrix.vecMulVec_apply, V, X] at h00
  have hV : V.PosDef := Matrix.PosDef.one
  refine ⟨μ, ℱ, V, X, η, inferInstance, hV, hX, hη_meas, hη, hS_ne, hG_ne,
    supermartingale_selfNormalizedMixture hV zero_lt_one hX hη_meas hη, ?_⟩
  simpa using abbasiYadkori_selfNormalized_bound hV 1 hX hη_meas hη (by norm_num : (1 / 2 : ℝ) ∈ _)

/-- Sharpness counterexample on `Fin 2`: dropping conditional sub-Gaussianity while keeping
`[IsProbabilityMeasure μ]`, `V.PosDef`, predictable `X`, adapted bounded `η` (`|η s ω| ≤ 1`), and
`δ = 1 / 2 ∈ Set.Ioo 0 1` makes the violation probability `1 > δ`. -/
theorem not_selfNormalized_bound_without_subgaussian_fin_two :
    ∃ (μ : Measure (Fin 2)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)))
      (V : Matrix (Fin 2) (Fin 2) ℝ) (X : ℕ → Fin 2 → Fin 2 → ℝ) (η : ℕ → Fin 2 → ℝ),
      IsProbabilityMeasure μ ∧ V.PosDef ∧ (∀ s, Measurable[ℱ s] (X s)) ∧
      (∀ s, Measurable[ℱ (s + 1)] (η s)) ∧ (∀ s ω, |η s ω| ≤ 1) ∧
      (1 / 2 : ℝ) < μ.real {ω | ∃ t : ℕ, Real.sqrt (2 * Real.log
        (Real.sqrt (selfNormalizedGram V X t ω).det / (Real.sqrt V.det * (1 / 2 : ℝ)))) <
          ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram V X t ω))⁻¹.mulVec
            (selfNormalizedSumVec X η t ω))‖} := by
  let μ := fairCoinFin2; let _ : IsProbabilityMeasure μ := isProbabilityMeasure_fairCoinFin2
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : ℕ → Fin 2 → Fin 2 → ℝ := fun _ _ ↦ Pi.single 0 1
  let η : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  have hV : V.PosDef := Matrix.PosDef.one
  refine ⟨μ, revealFiltrationFin2, V, X, η, inferInstance, hV, fun _ ↦ measurable_const,
    fun _ ↦ measurable_const, fun _ _ ↦ by simp [η], ?_⟩
  have huniv : {ω : Fin 2 | ∃ t : ℕ, selfNormalizedExceeds V 1 X η (1 / 2 : ℝ) t ω} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; refine ⟨15, ?_⟩
    have hG15 : selfNormalizedGram V X 15 ω = Matrix.diagonal ![16, 1] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [selfNormalizedGram_def, Matrix.vecMulVec_apply, V, X]; norm_num
      · simp [selfNormalizedGram_def, Matrix.vecMulVec_apply, V, X]
      · simp [selfNormalizedGram_def, Matrix.vecMulVec_apply, V, X]
      · simp [selfNormalizedGram_def, Matrix.vecMulVec_apply, V, X]
    have hGdet : (selfNormalizedGram V X 15 ω).det = 16 := by
      rw [hG15, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    have hS15 : selfNormalizedSumVec X η 15 ω = ![15, 0] := by
      ext i; fin_cases i
      · simp [selfNormalizedSumVec_def, X, η]; norm_num
      · simp [selfNormalizedSumVec_def, X, η]
    have hG15_inv : (selfNormalizedGram V X 15 ω)⁻¹ = Matrix.diagonal ![1 / 16, 1] :=
      hG15 ▸ Matrix.inv_eq_right_inv (by
        rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp)
    have hnorm_sq : ‖WithLp.toLp 2 ((CFC.sqrt (selfNormalizedGram V X 15 ω))⁻¹.mulVec
        (selfNormalizedSumVec X η 15 ω))‖ ^ 2 = 225 / 16 := by
      rw [(posDef_selfNormalizedGram hV X 15 ω).norm_sq_inv_sqrt_mulVec, hG15_inv, hS15]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
    have hlog8_lt : Real.log 8 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
        _ = Real.exp 3 := by rw [← exp_natCast_mul]; norm_num
    have hsqrt16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlhs : (1 : ℝ) * Real.sqrt (2 * Real.log (Real.sqrt (selfNormalizedGram V X 15 ω).det /
        (Real.sqrt V.det * (1 / 2 : ℝ)))) < Real.sqrt (225 / 16) := by
      rw [one_mul, hGdet, Matrix.det_one, hsqrt16, Real.sqrt_one,
        show (4 : ℝ) / (1 * (1 / 2 : ℝ)) = 8 by norm_num]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    rw [selfNormalizedExceeds, NNReal.coe_one, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq]; exact hlhs
  have hgt : (1 / 2 : ℝ) < μ.real {ω | ∃ t, selfNormalizedExceeds V 1 X η (1 / 2 : ℝ) t ω} := by
    rw [huniv, probReal_univ]; norm_num
  refine hgt.trans_eq (congr_arg _ ?_); ext ω; simp [selfNormalizedExceeds]
end Witnesses
end MeasureTheory
