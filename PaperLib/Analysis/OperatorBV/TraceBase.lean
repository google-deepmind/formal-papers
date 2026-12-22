/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorBV.Hypersurface
public import PaperLib.Analysis.OperatorBV.Symbol
public import PaperLib.Analysis.OperatorBV.VariationMeasure
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Ball
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Support
import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Tangent
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# One-Dimensional Jump $\mathbb{A}$-Variation and $\bar{\partial}$ Trace Obstruction

This module proves under standard Lean axioms the exact one-dimensional jump $\mathbb{A}$-variation
formula for extending a constant by zero outside $(-R, R) \subset \mathbb{R}^1$ and the planar
$\bar{\partial}$ trace obstruction on $B(0, 1) \subset \mathbb{R}^2$.

## Main declarations

* `OperatorBV.aTotalVariationOn_top_indicator_finOne_const`:
  exact one-dimensional jump $\mathbb{A}$-variation formula
  `|A (1_{B(0, R)} c)|(ℝ¹) = 2 ‖A e₀ c‖ₑ`.
* `OperatorBV.not_exists_bvaTrace_dbarSymbol_unitBall`:
  sharpness counterexample showing `dbarSymbol` on $B(0, 1) \subset \mathbb{R}^2$ admits no
  continuous linear trace into $L^1(\partial B(0, 1))$.

## References

* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace OperatorBV

/-! ### Section 1: One-Dimensional Jump Formula & Planar $\bar{\partial}$ Trace Obstruction -/

section TraceWitnesses

/-- Canonical linear isometry `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ` sending `x ↦ x 0`. -/
def finOneIso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := !₂[t]
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    change |x 0| = √(‖x.ofLp 0‖ ^ 2)
    rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma finOneIso_preimage_Ioo (R : ℝ) :
    finOneIso ⁻¹' Ioo (-R) R = Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R := by
  ext x
  rw [Set.mem_preimage, Set.mem_Ioo, ← abs_lt, ← Real.norm_eq_abs, finOneIso.norm_map,
    Metric.mem_ball, dist_zero_right]

/-- **Unconditional 1D jump total-variation formula**: for any constant `c : V`, `R > 0`, and
symbol `A : EuclideanSpace ℝ (Fin 1) →L[ℝ] (V →L[ℝ] W)`, extending the constant `c` by zero
outside `B(0, R) ⊂ ℝ¹` yields total $\mathbb{A}$-variation `2 * ‖A (finOneIso.symm 1) c‖ₑ`
(proved under standard Lean axioms). -/
theorem aTotalVariationOn_top_indicator_finOne_const {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] (V →L[ℝ] W)) {R : ℝ} (hR : 0 < R) (c : V) :
    let E := EuclideanSpace ℝ (Fin 1)
    let Ω : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    aTotalVariationOn A volume (⊤ : Opens E) ((Ω : Set E).indicator fun _ ↦ c) =
      2 * ‖A (finOneIso.symm 1) c‖ₑ := by
  intro E Ω
  let e₀ : E := finOneIso.symm 1
  have he₀_eq : e₀ = EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    apply finOneIso.injective
    rw [finOneIso.apply_symm_apply]
    change (1 : ℝ) = (EuclideanSpace.basisFun (Fin 1) ℝ 0).ofLp 0
    simp [EuclideanSpace.basisFun_apply]
  have hmp : MeasurePreserving finOneIso volume volume :=
    finOneIso.measurePreserving
  have hpair (φ : 𝓓^{1}((⊤ : Opens E), W)) :
      ∫ x : E, ⟪(Ω : Set E).indicator (fun _ ↦ c) x,
        firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ =
      ⟪A e₀ c, φ (finOneIso.symm R) - φ (finOneIso.symm (-R))⟫_ℝ := by
    let ψ : ℝ → ℝ := fun t ↦ ⟪A e₀ c, φ (finOneIso.symm t)⟫_ℝ
    have hψ_diff (t : ℝ) : HasDerivAt ψ
        ⟪c, firstOrderApply (adjointSymbolCLM A) φ (finOneIso.symm t)⟫_ℝ t := by
      have hsymm_fd : HasFDerivAt (fun s : ℝ ↦ finOneIso.symm s)
          (ContinuousLinearMap.toSpanSingleton ℝ e₀) t := by
        have hlin : (fun s : ℝ ↦ finOneIso.symm s) =
            (ContinuousLinearMap.toSpanSingleton ℝ e₀ : ℝ → E) := by
          funext s
          apply finOneIso.injective
          rw [finOneIso.apply_symm_apply, ContinuousLinearMap.toSpanSingleton_apply, map_smul]
          dsimp only [e₀]
          rw [finOneIso.apply_symm_apply, smul_eq_mul, mul_one]
        rw [hlin]; exact (ContinuousLinearMap.toSpanSingleton ℝ e₀).hasFDerivAt
      have hcomp := (((φ.contDiff.differentiable (by simp) (finOneIso.symm t)).hasFDerivAt.comp
        t hsymm_fd)).hasDerivAt
      have hinner := (innerSL ℝ (A e₀ c)).hasFDerivAt.comp_hasDerivAt t hcomp
      refine hinner.congr_deriv ?_
      simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      rw [firstOrderApply_eq_sum (EuclideanSpace.basisFun (Fin 1) ℝ), Fin.sum_univ_one,
        ← he₀_eq, adjointSymbolCLM_apply, inner_adjointSymbol_right]
    have hψ_cont : Continuous (fun t ↦
        ⟪c, firstOrderApply (adjointSymbolCLM A) φ (finOneIso.symm t)⟫_ℝ) := by
      have hcd : Continuous (firstOrderApply (adjointSymbolCLM A) φ) := by
        have hfd := φ.contDiff.continuous_fderiv (by simp)
        simp_rw [funext (firstOrderApply_def (adjointSymbolCLM A) φ)]; fun_prop
      exact (innerSL ℝ c).continuous.comp (hcd.comp finOneIso.symm.continuous)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hψ_diff t) (hψ_cont.intervalIntegrable (-R) R)
    have hind_int : ∫ x : E, ⟪(Ω : Set E).indicator (fun _ ↦ c) x,
        firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ =
        ∫ x in (Ω : Set E), ⟪c, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ := by
      have hfn (x : E) : ⟪(Ω : Set E).indicator (fun _ ↦ c) x,
          firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ =
          (Ω : Set E).indicator (fun y ↦ ⟪c, firstOrderApply (adjointSymbolCLM A) φ y⟫_ℝ) x := by
        by_cases hx : x ∈ (Ω : Set E) <;> simp [hx]
      simp_rw [hfn, integral_indicator Ω.isOpen.measurableSet]
    have hpre_eq : ∫ x in finOneIso ⁻¹' Ioo (-R) R,
        ⟪c, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ =
        ∫ t in Ioo (-R) R,
          ⟪c, firstOrderApply (adjointSymbolCLM A) φ (finOneIso.symm t)⟫_ℝ := by
      have h1 := hmp.setIntegral_preimage_emb finOneIso.toHomeomorph.measurableEmbedding
        (fun t ↦ ⟪c, firstOrderApply (adjointSymbolCLM A) φ (finOneIso.symm t)⟫_ℝ) (Ioo (-R) R)
      simpa only [finOneIso.symm_apply_apply] using h1
    rw [hind_int]
    change ∫ x in Metric.ball (0 : E) R, ⟪c, firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ = _
    rw [← finOneIso_preimage_Ioo R, hpre_eq,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R), hftc]
    simp [ψ, inner_sub_right]
  change aTotalVariationOn A volume (⊤ : Opens E) ((Ω : Set E).indicator fun _ ↦ c) =
    2 * ‖A e₀ c‖ₑ
  apply le_antisymm
  · refine aTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
    rw [hpair φ]
    have hle : |⟪A e₀ c, φ (finOneIso.symm R) - φ (finOneIso.symm (-R))⟫_ℝ| ≤
        2 * ‖A e₀ c‖ := by
      calc |⟪A e₀ c, φ (finOneIso.symm R) - φ (finOneIso.symm (-R))⟫_ℝ|
          ≤ ‖A e₀ c‖ * ‖φ (finOneIso.symm R) - φ (finOneIso.symm (-R))‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ ‖A e₀ c‖ * (‖φ (finOneIso.symm R)‖ + ‖φ (finOneIso.symm (-R))‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ ‖A e₀ c‖ * (1 + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add (hφ _) (hφ _)) (norm_nonneg _)
        _ = 2 * ‖A e₀ c‖ := by ring
    calc ENNReal.ofReal ⟪A e₀ c, φ (finOneIso.symm R) - φ (finOneIso.symm (-R))⟫_ℝ
        ≤ ENNReal.ofReal |⟪A e₀ c, φ (finOneIso.symm R) - φ (finOneIso.symm (-R))⟫_ℝ| :=
          ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ ENNReal.ofReal (2 * ‖A e₀ c‖) := ENNReal.ofReal_le_ofReal hle
      _ = 2 * ‖A e₀ c‖ₑ := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ofReal_norm]
  · set w₀ := A e₀ c
    rcases eq_or_ne w₀ 0 with hw₀ | hw₀
    · simp [hw₀]
    · have hwnorm : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
      let bR : ContDiffBump R := ⟨R / 4, R / 2, by positivity, by linarith⟩
      let bL : ContDiffBump (-R) := ⟨R / 4, R / 2, by positivity, by linarith⟩
      let u₀ : W := ‖w₀‖⁻¹ • w₀
      have hu₀_norm : ‖u₀‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwnorm.le), inv_mul_cancel₀ hwnorm.ne']
      let η : ℝ → ℝ := fun t ↦ bR t - bL t
      have hη_bound (t : ℝ) : |η t| ≤ 1 := by
        by_cases htR : t ∈ Metric.ball R (R / 2)
        · have htL : bL.rOut ≤ dist t (-R) := by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt] at htR
            change R / 2 ≤ |t - (-R)|
            exact le_trans (by linarith : R / 2 ≤ t - (-R)) (le_abs_self _)
          have hbL0 : bL t = 0 := bL.zero_of_le_dist htL
          simp only [η, hbL0, sub_zero, abs_of_nonneg (bR.nonneg' t)]
          exact bR.le_one
        · have hbR_le : bR.rOut ≤ dist t R := not_lt.mp (mt Metric.mem_ball.mpr htR)
          have hbR0 : bR t = 0 := bR.zero_of_le_dist hbR_le
          simp only [η, hbR0, zero_sub, abs_neg, abs_of_nonneg (bL.nonneg' t)]
          exact bL.le_one
      have hη_R : η R = 1 := by
        have hdist : bL.rOut ≤ dist R (-R) := by
          change R / 2 ≤ |R - (-R)|
          exact le_trans (by linarith : R / 2 ≤ R - (-R)) (le_abs_self _)
        have hbR1 : (bR : ℝ → ℝ) R = 1 :=
          bR.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
        have hbL0 : (bL : ℝ → ℝ) R = 0 := bL.zero_of_le_dist hdist
        simp [η, hbR1, hbL0]
      have hη_negR : η (-R) = -1 := by
        have hdist : bR.rOut ≤ dist (-R) R := by
          change R / 2 ≤ |-R - R|
          exact le_trans (by linarith : R / 2 ≤ -(-R - R)) (neg_le_abs _)
        have hbL1 : (bL : ℝ → ℝ) (-R) = 1 :=
          bL.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
        have hbR0 : (bR : ℝ → ℝ) (-R) = 0 := bR.zero_of_le_dist hdist
        simp [η, hbL1, hbR0]
      have hη_cd : ContDiff ℝ (1 : ℕ∞) (fun x : E ↦ η (finOneIso x)) := by
        have h1 : ContDiff ℝ (1 : ℕ∞) η := bR.contDiff.sub bL.contDiff
        exact h1.comp finOneIso.contDiff
      let φ : 𝓓^{1}((⊤ : Opens E), W) :=
        ⟨fun x ↦ η (finOneIso x) • u₀,
          hη_cd.smul contDiff_const,
          (((bR.hasCompactSupport.sub bL.hasCompactSupport).comp_homeomorph
            finOneIso.toHomeomorph).smul_right),
          fun _ _ ↦ Opens.mem_top _⟩
      have hφ_norm (x : E) : ‖φ x‖ ≤ 1 := by
        change ‖η (finOneIso x) • u₀‖ ≤ 1
        rw [norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs]; exact hη_bound _
      have heval : ∫ x : E, ⟪(Ω : Set E).indicator (fun _ ↦ c) x,
          firstOrderApply (adjointSymbolCLM A) φ x⟫_ℝ = 2 * ‖w₀‖ := by
        rw [hpair φ]
        change ⟪w₀, (η R • u₀) - (η (-R) • u₀)⟫_ℝ = 2 * ‖w₀‖
        rw [hη_R, hη_negR, one_smul, neg_one_smul, sub_neg_eq_add, ← two_smul ℝ u₀,
          inner_smul_right]
        simp only [u₀, inner_smul_right, real_inner_self_eq_norm_sq, sq]
        field_simp [hwnorm.ne']
      calc 2 * ‖w₀‖ₑ
          = ENNReal.ofReal (2 * ‖w₀‖) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ofReal_norm]
        _ ≤ aTotalVariationOn A volume (⊤ : Opens E) ((Ω : Set E).indicator fun _ ↦ c) :=
              heval ▸ ofReal_integral_le_aTotalVariationOn φ hφ_norm

private def eC2 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  map_add' _ _ := rfl
  map_smul' r x := Complex.ext (by simp) (by simp)
  invFun z := !₂[z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change x 0 * x 0 + x 1 * x 1 = x 0 ^ 2 + x 1 ^ 2; ring

private lemma eC2_re (x : EuclideanSpace ℝ (Fin 2)) : (eC2 x).re = x 0 := rfl

private lemma eC2_im (x : EuclideanSpace ℝ (Fin 2)) : (eC2 x).im = x 1 := rfl

private lemma dbarSymbol_eC2 (ξ v : EuclideanSpace ℝ (Fin 2)) :
    eC2 (dbarSymbol ξ v) = eC2 ξ * eC2 v := by
  apply Complex.ext
  · simp only [Complex.mul_re, eC2_re, eC2_im, dbarSymbol_apply]
    simp
  · simp only [Complex.mul_im, eC2_re, eC2_im, dbarSymbol_apply]
    simp

private lemma firstOrderApply_dbar_holo_pow2 (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    firstOrderApply dbarSymbol (fun y ↦ eC2.symm ((eC2 y) ^ n)) x = 0 := by
  let eCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := eC2.toLinearIsometry.toContinuousLinearMap
  let eSymmCLM : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    eC2.symm.toLinearIsometry.toContinuousLinearMap
  let Dpow : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * eC2 x ^ (n - 1))).restrictScalars ℝ
  have hpow_base : HasFDerivAt (fun z : ℂ ↦ z ^ n) Dpow (eC2 x) :=
    (hasDerivAt_pow n (eC2 x)).hasFDerivAt.restrictScalars ℝ
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (eC2 y) ^ n) (Dpow.comp eCLM) x :=
    hpow_base.comp x eCLM.hasFDerivAt
  have hderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ eC2.symm ((eC2 y) ^ n))
      (eSymmCLM.comp (Dpow.comp eCLM)) x :=
    eSymmCLM.hasFDerivAt.comp x h1
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [firstOrderApply_eq_sum b, Fin.sum_univ_two]
  apply eC2.injective
  rw [eC2.map_add, eC2.map_zero, dbarSymbol_eC2, dbarSymbol_eC2, hderiv.fderiv]
  have hcomp_eval (v : EuclideanSpace ℝ (Fin 2)) :
      eC2 ((eSymmCLM.comp (Dpow.comp eCLM)) v) = Dpow (eC2 v) :=
    eC2.apply_symm_apply _
  rw [hcomp_eval, hcomp_eval]
  have hb0 : eC2 (b 0) = 1 := Complex.ext
    (by change (b 0).ofLp 0 = 1; simp [b]) (by change (b 0).ofLp 1 = 0; simp [b])
  have hb1 : eC2 (b 1) = Complex.I := Complex.ext
    (by change (b 1).ofLp 0 = 0; simp [b]) (by change (b 1).ofLp 1 = 1; simp [b])
  have hDpow (z : ℂ) : Dpow z = ((n : ℂ) * eC2 x ^ (n - 1)) * z := by simp [Dpow, mul_comm]
  rw [hb0, hb1, hDpow 1, hDpow Complex.I]
  calc 1 * (((n : ℂ) * eC2 x ^ (n - 1)) * 1) +
        Complex.I * (((n : ℂ) * eC2 x ^ (n - 1)) * Complex.I)
      = (n : ℂ) * eC2 x ^ (n - 1) * (1 + Complex.I ^ 2) := by ring
    _ = 0 := by rw [Complex.I_sq]; ring

/-- **Sharpness counterexample for $\mathbb{C}$-ellipticity in the boundary trace theorem**:
for the Cauchy--Riemann operator `dbarSymbol` on the open unit disk
$\Omega = B(0, 1) \subset \mathbb{R}^2$, there is no continuous linear boundary trace operator
$T : \mathrm{BV}^{\bar{\partial}}(\Omega) \to L^1(\partial \Omega, \mathcal{H}^1_{\mathrm{Euc}})$
agreeing $\mathcal{H}^1_{\mathrm{Euc}}$-a.e. with continuous boundary values on $\overline{\Omega}$
(proved under standard Lean axioms via the holomorphic monomials $z \mapsto z^n$). -/
theorem not_exists_bvaTrace_dbarSymbol_unitBall :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let σ : Measure E := (μHE[1] : Measure E).restrict (frontier (Ω : Set E))
    ¬ ∃ T : BVA dbarSymbol volume Ω →L[ℝ] Lp E 1 σ,
        ∀ (u : BVA dbarSymbol volume Ω) (f : E → E),
          ContinuousOn f (closure (Ω : Set E)) →
          (u : E → E) =ᵐ[volume.restrict (Ω : Set E)] f →
          (T u : E → E) =ᵐ[σ] f := by
  dsimp only
  rintro ⟨T, hT_cont⟩
  let E := EuclideanSpace ℝ (Fin 2)
  let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let σ : Measure E := (μHE[1] : Measure E).restrict (frontier (Ω : Set E))
  let u : ℕ → E → E := fun n x ↦ eC2.symm ((eC2 x) ^ n)
  have hu_cd (n : ℕ) : ContDiff ℝ ∞ (u n) := eC2.symm.contDiff.comp (eC2.contDiff.pow n)
  have hu_tv (n : ℕ) : aTotalVariationOn dbarSymbol volume Ω (u n) = 0 :=
    aTotalVariationOn_eq_zero_of_contDiffOn
      (((hu_cd n).of_le (by simp)).contDiffOn (s := (Ω : Set E)))
      fun x _ ↦ firstOrderApply_dbar_holo_pow2 n x
  have hu_int (n : ℕ) : IntegrableOn (u n) Ω volume :=
    ((hu_cd n).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hu_mem (n : ℕ) : MemBVA dbarSymbol volume Ω (u n) :=
    memBVA_iff.mpr ⟨hu_int n, by simp [hu_tv n]⟩
  let U : ℕ → BVA dbarSymbol volume Ω := fun n ↦ BVA.ofFunction (u n) (hu_mem n)
  have hU_norm (n : ℕ) : ‖U n‖ = ∫ x in (Ω : Set E), ‖u n x‖ := by
    dsimp only [U]
    have hae := BVA.coeFn_ofFunction (A := dbarSymbol) (μ := volume) (Ω := Ω) (u n) (hu_mem n)
    rw [BVA.norm_def, aTotalVariationOn_congr_ae hae, hu_tv n,
      ENNReal.toReal_zero, add_zero, Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      lintegral_congr_ae (hae.mono fun x hx ↦ congrArg (‖·‖ₑ) hx),
      ← integral_norm_eq_lintegral_eNorm (μ := volume.restrict (Ω : Set E))
        (hu_cd n).continuous.aestronglyMeasurable]
  have hU_tendsto : Tendsto (fun n ↦ ‖U n‖) atTop (𝓝 0) := by
    simp_rw [hU_norm]
    have hbound_int : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (Ω : Set E) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : E ↦ (1 : ℝ))
      (fun n ↦ (hu_int n).norm.aestronglyMeasurable) hbound_int
      (fun n ↦ (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hx1 : ‖eC2 x‖ < 1 := by
          rw [eC2.norm_map]; simpa [Ω, Metric.mem_ball, dist_eq_norm] using hx
        change ‖eC2.symm ((eC2 x) ^ n)‖ ≤ 1
        rw [eC2.symm.norm_map, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hx1.le)
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ by
        have hx1 : ‖eC2 x‖ < 1 := by
          rw [eC2.norm_map]; simpa [Ω, Metric.mem_ball, dist_eq_norm] using hx
        have hpow : Tendsto (fun n ↦ ‖eC2 x‖ ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx1
        simpa only [u, eC2.symm.norm_map, norm_pow, eC2.norm_map] using hpow)
    simpa using hdom
  have hTU_tendsto : Tendsto (fun n ↦ ‖T (U n)‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ U n) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hU_tendsto
    have hT0 : Tendsto (fun n ↦ T (U n)) atTop (𝓝 (T 0)) := (T.continuous.tendsto 0).comp h0
    rw [map_zero] at hT0
    exact tendsto_zero_iff_norm_tendsto_zero.mp hT0
  have hfr_eq : frontier (Ω : Set E) = Metric.sphere (0 : E) 1 := by
    change frontier (Metric.ball (0 : E) 1) = Metric.sphere (0 : E) 1
    exact frontier_ball (0 : E) one_ne_zero
  have hΓ := MeasureTheory.isLipschitzHypersurface_sphere (by norm_num : 0 < 2) (0 : E) one_pos
  have : IsFiniteMeasure σ := by
    have hfin : (μHE[1] : Measure E) (frontier (Ω : Set E)) < ⊤ := by
      rw [hfr_eq]; exact hΓ.hausdorffMeasure_lt_top_of_isBounded isBounded_sphere
    exact isFiniteMeasure_restrict.mpr hfin.ne
  have hTU_const (n : ℕ) : ‖T (U n)‖ = (σ Set.univ).toReal := by
    have hae := hT_cont (U n) (u n) (hu_cd n).continuous.continuousOn (BVA.coeFn_ofFunction _ _)
    have h1 : ∀ᵐ x ∂σ, ‖u n x‖ₑ = 1 := by
      have hmeas : MeasurableSet (frontier (Ω : Set E)) := by
        rw [hfr_eq]; exact hΓ.measurableSet
      refine (ae_restrict_mem hmeas).mono fun x hx ↦ ?_
      rw [hfr_eq, Metric.mem_sphere, dist_eq_norm, sub_zero] at hx
      change ‖eC2.symm ((eC2 x) ^ n)‖ₑ = 1
      rw [← ofReal_norm, eC2.symm.norm_map, norm_pow, eC2.norm_map, hx, one_pow, ENNReal.ofReal_one]
    rw [Lp.norm_def,
      eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
      lintegral_congr_ae (hae.mono fun x hx ↦ congrArg (‖·‖ₑ) hx),
      lintegral_congr_ae h1, lintegral_one]
  have hpos : 0 < (σ Set.univ).toReal := by
    have hlt : σ Set.univ < ⊤ := measure_lt_top σ Set.univ
    have h0 : 0 < σ Set.univ := by
      dsimp only [σ]; rw [Measure.restrict_apply_univ, hfr_eq]
      have hsub : (Metric.ball (0 : E) 2 ∩ Metric.sphere (0 : E) 1) ⊆ Metric.sphere (0 : E) 1 :=
        inter_subset_right
      have hb0 : ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = 1 :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
      have hne : (Metric.ball (0 : E) 2 ∩ Metric.sphere (0 : E) 1).Nonempty :=
        ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0,
          by rw [Metric.mem_ball, dist_eq_norm, sub_zero, hb0]; norm_num,
          by rw [Metric.mem_sphere, dist_eq_norm, sub_zero, hb0]⟩
      exact (hΓ.hausdorffMeasure_inter_open_pos Metric.isOpen_ball hne).trans_le (measure_mono hsub)
    exact ENNReal.toReal_pos h0.ne' hlt.ne
  simp_rw [hTU_const] at hTU_tendsto
  exact hpos.ne' (tendsto_nhds_unique hTU_tendsto tendsto_const_nhds).symm

end TraceWitnesses

end OperatorBV
