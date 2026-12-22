/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Counting
public import PaperLib.Analysis.Spectral.MagneticDirichletSpectrum

import PaperLib.Analysis.Spectral.DirichletMaxMin.WeylBracketing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Magnetic Dirichlet Weyl Lower Bounds for Counting Functions and Riesz Means

Establishes the embedding of the real non-magnetic Dirichlet Sobolev space `W^{1,2}_0(U; ℝ)`
into the complex magnetic Dirichlet form domain `FormDomain U B` on bounded open sets `U ⊆ ℝ²`,
compares Dirichlet and magnetic counting functions on open squares, and proves the asymptotic
Weyl lower bounds for `countingLt Ω B lam` and `rieszMean Ω B γ lam` (`γ > 0`) on arbitrary
nonempty finite-measure open domains `Ω ⊆ ℝ²`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `MagneticDirichlet.ofRealW1p0`, `MagneticDirichlet.valueCLM_ofRealW1p0`,
  `MagneticDirichlet.valueCLM_ofRealW1p0_ae`, `MagneticDirichlet.inner_valueCLM_ofRealW1p0`,
  `MagneticDirichlet.energy_ofRealW1p0_add_I_smul_le`: continuous `ℝ`-linear embedding of
  `TauCeti.W1p0 volume U 2` into `FormDomain U B` on bounded open `U ⊆ ℝ²` and Young-type
  magnetic energy upper bound on complex combinations `u + i v`.
* `MagneticDirichlet.dirichletCountingLe_openBox_le_countingLe`: comparison between non-magnetic
  and magnetic Dirichlet counting functions on centered open squares `(-r/2, r/2)²`.
* `MagneticDirichlet.countingLt_eventually_ge_weyl_lower`: asymptotic Weyl lower bound
  `N_<(Ω, B, λ) ≥ (1 - η) (|Ω| / (4π)) λ` as `λ → ∞` on nonempty finite-measure open sets.
* `MagneticDirichlet.rieszMean_eq_mul_integral_countingLt`,
  `MagneticDirichlet.rieszMean_eventually_ge_weyl_of_pos`: layer-cake representation and
  asymptotic Weyl lower bound `R_γ(Ω, B, λ) ≥ (1 - η) (|Ω| / (4π(1 + γ))) λ^{1 + γ}` for
  `γ > 0`.

## References

* Matthias Baur, Timo Weidl, *Eigenvalues of the magnetic Dirichlet Laplacian with constant
  magnetic field on disks in the strong field limit*, arXiv:2402.01474 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Real Topology

namespace MagneticDirichlet

/-! ### Section 1: Embedding `W^{1,2}_0(U; ℝ)` into `FormDomain U B` on Bounded Domains -/

section RealSobolevEmbedding

private theorem isTestFunOn_ofReal {U : Opens (EuclideanSpace ℝ (Fin 2))} (φ : 𝓓(U, ℝ)) :
    IsTestFunOn U (fun x ↦ (φ x : ℂ)) :=
  isTestFunOn_iff.mpr ⟨Complex.ofRealCLM.contDiff.comp φ.contDiff,
    φ.hasCompactSupport.comp_left Complex.ofReal_zero,
    by simpa [tsupport, Function.support] using φ.tsupport_subset⟩

private def realTestToForm {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ : 𝓓(U, ℝ)) : FormDomain U B :=
  ofTestFun B (fun x ↦ (φ x : ℂ)) (isTestFunOn_ofReal φ)

private def toW1p0 {U : Opens (EuclideanSpace ℝ (Fin 2))} (φ : 𝓓(U, ℝ)) :
    TauCeti.W1p0 volume U 2 :=
  ⟨TauCeti.W1p.ofTestFunctionₗ volume U 2 φ, TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩

private def ofRealLp (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℂ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
  Complex.ofRealCLM.compLpL (2 : ℝ≥0∞) (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))

private theorem valueCLM_realTestToForm {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ : 𝓓(U, ℝ)) :
    valueCLM U B (realTestToForm B φ) =
      ofRealLp U (TauCeti.W1p.value (toW1p0 φ : TauCeti.W1p volume U 2)) := by
  rw [realTestToForm, valueCLM_ofTestFun]
  apply Lp.ext
  have h1 := ((isTestFunOn_ofReal φ).memLp 2).coeFn_toLp
  have h2 := Complex.ofRealCLM.coeFn_compLpL (p := 2)
    (μ := volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))
    (TauCeti.W1p.value (toW1p0 φ : TauCeti.W1p volume U 2))
  have h3 := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := 2) φ
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change ((isTestFunOn_ofReal φ).memLp 2).toLp (fun y ↦ (φ y : ℂ)) x =
    ofRealLp U (TauCeti.W1p.value (toW1p0 φ : TauCeti.W1p volume U 2)) x
  dsimp only [ofRealLp]
  rw [hx1, hx2]
  dsimp only [Complex.ofRealCLM_apply, toW1p0] at hx3 ⊢
  rw [hx3]

private theorem value_w1p0_add {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (u v : TauCeti.W1p0 volume U 2) :
    TauCeti.W1p.value ((u + v : TauCeti.W1p0 volume U 2) : TauCeti.W1p volume U 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume U 2) +
        TauCeti.W1p.value (v : TauCeti.W1p volume U 2) := by
  rw [← TauCeti.W1p0.valueL_apply (u := u + v), map_add,
    TauCeti.W1p0.valueL_apply (u := u), TauCeti.W1p0.valueL_apply (u := v)]

private theorem value_w1p0_sub {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (u v : TauCeti.W1p0 volume U 2) :
    TauCeti.W1p.value ((u - v : TauCeti.W1p0 volume U 2) : TauCeti.W1p volume U 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume U 2) -
        TauCeti.W1p.value (v : TauCeti.W1p volume U 2) := by
  rw [AddSubgroupClass.coe_sub, map_sub]

private theorem value_w1p0_smul {U : Opens (EuclideanSpace ℝ (Fin 2))} (c : ℝ)
    (u : TauCeti.W1p0 volume U 2) :
    TauCeti.W1p.value ((c • u : TauCeti.W1p0 volume U 2) : TauCeti.W1p volume U 2) =
      c • TauCeti.W1p.value (u : TauCeti.W1p volume U 2) := by
  rw [← TauCeti.W1p0.valueL_apply (u := c • u), map_smul, TauCeti.W1p0.valueL_apply (u := u)]

private theorem toW1p0_add {U : Opens (EuclideanSpace ℝ (Fin 2))} (φ ψ : 𝓓(U, ℝ)) :
    toW1p0 (φ + ψ) = toW1p0 φ + toW1p0 ψ :=
  Subtype.ext (map_add _ φ ψ)

private theorem toW1p0_sub {U : Opens (EuclideanSpace ℝ (Fin 2))} (φ ψ : 𝓓(U, ℝ)) :
    toW1p0 (φ - ψ) = toW1p0 φ - toW1p0 ψ :=
  Subtype.ext (map_sub _ φ ψ)

private theorem realTestToForm_add {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ ψ : 𝓓(U, ℝ)) :
    realTestToForm B (φ + ψ) = realTestToForm B φ + realTestToForm B ψ := by
  refine valueCLM_injective U B ?_
  rw [map_add, valueCLM_realTestToForm B (φ + ψ), valueCLM_realTestToForm B φ,
    valueCLM_realTestToForm B ψ, toW1p0_add, value_w1p0_add]
  exact (ofRealLp U).map_add _ _

private theorem realTestToForm_sub {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ ψ : 𝓓(U, ℝ)) :
    realTestToForm B (φ - ψ) = realTestToForm B φ - realTestToForm B ψ := by
  refine valueCLM_injective U B ?_
  rw [map_sub, valueCLM_realTestToForm B (φ - ψ), valueCLM_realTestToForm B φ,
    valueCLM_realTestToForm B ψ, toW1p0_sub, value_w1p0_sub]
  exact (ofRealLp U).map_sub _ _

private theorem partialDeriv_ofReal {U : Opens (EuclideanSpace ℝ (Fin 2))} (j : Fin 2)
    (φ : 𝓓(U, ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv j (fun y ↦ (φ y : ℂ)) x =
      (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x j : ℂ) := by
  have hfd : HasFDerivAt (fun y ↦ (φ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [partialDeriv_def, hfd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

private theorem partialDeriv_ofReal_add_I {U : Opens (EuclideanSpace ℝ (Fin 2))} (j : Fin 2)
    (φ ψ : 𝓓(U, ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv j (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x =
      (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x j : ℂ) +
        Complex.I * (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x j : ℂ) := by
  have hdφ : HasFDerivAt (fun y ↦ (φ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hdψ : HasFDerivAt (fun y ↦ (ψ y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      (ψ.contDiff.differentiable (by simp) x).hasFDerivAt
  have hcomb := hdφ.add (hdψ.const_mul Complex.I)
  have hfun : (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) =
      (fun y ↦ (φ y : ℂ)) + fun y ↦ Complex.I * (ψ y : ℂ) := rfl
  rw [partialDeriv_def, hfun, hcomb.fderiv, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.ofRealCLM_apply, ← inner_gradient_left, ← inner_gradient_left,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp

private theorem isTestFunOn_ofReal_add_I {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ ψ : 𝓓(U, ℝ)) :
    IsTestFunOn U (fun x ↦ (φ x : ℂ) + Complex.I * (ψ x : ℂ)) :=
  (isTestFunOn_ofReal φ).add ((isTestFunOn_ofReal ψ).const_smul Complex.I)

private theorem ofTestFun_ofReal_add_I {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    (φ ψ : 𝓓(U, ℝ)) :
    ofTestFun B (fun x ↦ (φ x : ℂ) + Complex.I * (ψ x : ℂ)) (isTestFunOn_ofReal_add_I φ ψ) =
      realTestToForm B φ + Complex.I • realTestToForm B ψ := by
  refine valueCLM_injective U B ?_
  rw [map_add, map_smul, valueCLM_ofTestFun, realTestToForm, realTestToForm,
    valueCLM_ofTestFun, valueCLM_ofTestFun]
  apply Lp.ext
  have hL := ((isTestFunOn_ofReal_add_I φ ψ).memLp 2).coeFn_toLp
  have hadd := Lp.coeFn_add (((isTestFunOn_ofReal φ).memLp 2).toLp (fun x ↦ (φ x : ℂ)))
    (Complex.I • ((isTestFunOn_ofReal ψ).memLp 2).toLp (fun x ↦ (ψ x : ℂ)))
  have hsmul := Lp.coeFn_smul Complex.I
    (((isTestFunOn_ofReal ψ).memLp 2).toLp (fun x ↦ (ψ x : ℂ)))
  have hφ := ((isTestFunOn_ofReal φ).memLp 2).coeFn_toLp
  have hψ := ((isTestFunOn_ofReal ψ).memLp 2).coeFn_toLp
  filter_upwards [hL, hadd, hsmul, hφ, hψ] with x hxL hxadd hxsmul hxφ hxψ
  rw [hxL, hxadd, Pi.add_apply, hxsmul, Pi.smul_apply, smul_eq_mul, hxφ, hxψ]

private theorem norm_sq_vecPotential_le {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {M : ℝ} (hU : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 M)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖vecPotential B x‖ ^ 2 ≤ (|B| * M / 2) ^ 2 := by
  have hxnorm : ‖x‖ ≤ M := by simpa [mem_closedBall, dist_zero_right] using hU hx
  have hM : 0 ≤ M := (norm_nonneg x).trans hxnorm
  rw [norm_vecPotential]
  have hle : |B| / 2 * ‖x‖ ≤ |B| / 2 * M :=
    mul_le_mul_of_nonneg_left hxnorm (by positivity)
  have hsq : (|B| / 2 * ‖x‖) ^ 2 ≤ (|B| / 2 * M) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hle
  exact hsq.trans_eq (by ring)

private theorem norm_sq_magGrad_ofReal_add_I_le {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (B : ℝ) {M : ℝ} (hU : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 M)
    {δ : ℝ} (hδ : 0 < δ) (φ ψ : 𝓓(U, ℝ))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    ‖magGrad B (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x‖ ^ 2 ≤
      (1 + δ) * (‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 +
          ‖∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) +
        (1 + δ⁻¹) * ((|B| * M / 2) ^ 2 * ((φ x) ^ 2 + (ψ x) ^ 2)) := by
  let X : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 ↦
    -Complex.I * ((∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x j : ℂ) +
      Complex.I * (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x j : ℂ))
  let Y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 ↦
    (vecPotential B x j : ℂ) * ((φ x : ℂ) + Complex.I * (ψ x : ℂ))
  have hsplit : magGrad B (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x = X + Y := by
    ext j
    simp only [magGrad_apply, partialDeriv_ofReal_add_I j φ ψ x, PiLp.add_apply, X, Y]
  have hX_sq : ‖X‖ ^ 2 =
      ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 +
        ‖∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hpt (j : Fin 2) :
        ‖X j‖ ^ 2 = (∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x j) ^ 2 +
          (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x j) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [X, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hpt 0, hpt 1]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hY_sq : ‖Y‖ ^ 2 = ‖vecPotential B x‖ ^ 2 * ((φ x) ^ 2 + (ψ x) ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    have hpt (j : Fin 2) :
        ‖Y j‖ ^ 2 = (vecPotential B x j) ^ 2 * ((φ x) ^ 2 + (ψ x) ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Y, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hpt 0, hpt 1]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have hY_le : ‖Y‖ ^ 2 ≤ (|B| * M / 2) ^ 2 * ((φ x) ^ 2 + (ψ x) ^ 2) := by
    rw [hY_sq]
    exact mul_le_mul_of_nonneg_right (norm_sq_vecPotential_le B hU hx) (by positivity)
  have htri : ‖X + Y‖ ^ 2 ≤ (‖X‖ + ‖Y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le X Y)
  have hyoung : (‖X‖ + ‖Y‖) ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2 + (1 + δ⁻¹) * ‖Y‖ ^ 2 := by
    have hsq : 0 ≤ (δ * ‖X‖ - ‖Y‖) ^ 2 := sq_nonneg _
    have hmul : 0 ≤ δ * ((1 + δ) * ‖X‖ ^ 2 + (1 + δ⁻¹) * ‖Y‖ ^ 2 - (‖X‖ + ‖Y‖) ^ 2) := by
      calc 0 ≤ (δ * ‖X‖ - ‖Y‖) ^ 2 := hsq
        _ = δ * ((1 + δ) * ‖X‖ ^ 2 + (1 + δ⁻¹) * ‖Y‖ ^ 2 - (‖X‖ + ‖Y‖) ^ 2) := by
            field_simp [hδ.ne']; ring
    have hnn := (mul_nonneg_iff_of_pos_left hδ).mp hmul
    linarith
  rw [hsplit]
  calc ‖X + Y‖ ^ 2 ≤ (1 + δ) * ‖X‖ ^ 2 + (1 + δ⁻¹) * ‖Y‖ ^ 2 := htri.trans hyoung
    _ ≤ (1 + δ) * (‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 +
          ‖∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) +
        (1 + δ⁻¹) * ((|B| * M / 2) ^ 2 * ((φ x) ^ 2 + (ψ x) ^ 2)) := by
        rw [hX_sq]
        gcongr

private theorem setIntegral_sq_testFun {U : Opens (EuclideanSpace ℝ (Fin 2))} (φ : 𝓓(U, ℝ)) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), (φ x) ^ 2 =
      TauCeti.PDE.dirichletL2NormSq (toW1p0 φ) := by
  rw [TauCeti.PDE.dirichletL2NormSq_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := 2) φ]
    with x hx
  change (φ x) ^ 2 = (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x) ^ 2
  rw [hx]

private theorem setIntegral_norm_gradient_sq_testFun {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(U, ℝ)) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 =
      TauCeti.PDE.dirichletEnergy (toW1p0 φ) := by
  rw [TauCeti.PDE.dirichletEnergy_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ]
    with x hx
  change ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 =
    ‖TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x‖ ^ 2
  rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx]

private theorem integrableOn_sq_testFun {U : Opens (EuclideanSpace ℝ (Fin 2))} (φ : 𝓓(U, ℝ)) :
    IntegrableOn (fun x ↦ (φ x) ^ 2) (U : Set (EuclideanSpace ℝ (Fin 2))) volume :=
  ((φ.contDiff.continuous.pow 2).integrable_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left (zero_pow two_ne_zero))).integrableOn

private theorem integrableOn_norm_gradient_sq_testFun {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(U, ℝ)) :
    IntegrableOn (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2)
      (U : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  have hcont : Continuous (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) :=
    (φ.contDiff.continuous_gradient (by simp)).norm.pow 2
  have hcs : HasCompactSupport (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) :=
    HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
      have h0 : ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
        ((notMem_tsupport_iff_eventuallyEq.mp hx).gradient_eq).trans (gradient_fun_const x 0)
      simp [h0]
  exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn

private theorem energy_realTestToForm_add_I_smul_le
    {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ) {M : ℝ}
    (hU : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 M)
    {δ : ℝ} (hδ : 0 < δ) (φ ψ : 𝓓(U, ℝ)) :
    energy U B (realTestToForm B φ + Complex.I • realTestToForm B ψ) ≤
      (1 + δ) * (TauCeti.PDE.dirichletEnergy (toW1p0 φ) +
          TauCeti.PDE.dirichletEnergy (toW1p0 ψ)) +
        (1 + δ⁻¹) * ((|B| * M / 2) ^ 2 *
          (TauCeti.PDE.dirichletL2NormSq (toW1p0 φ) +
            TauCeti.PDE.dirichletL2NormSq (toW1p0 ψ))) := by
  rw [← ofTestFun_ofReal_add_I B φ ψ, energy_ofTestFun]
  have hint_L : IntegrableOn
      (fun x ↦ ‖magGrad B (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x‖ ^ 2)
      (U : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    ((isTestFunOn_ofReal_add_I φ ψ).memLp_magGrad B 2).norm.integrable_sq
  have hint_gφ := integrableOn_norm_gradient_sq_testFun φ
  have hint_gψ := integrableOn_norm_gradient_sq_testFun ψ
  have hint_φ := integrableOn_sq_testFun φ
  have hint_ψ := integrableOn_sq_testFun ψ
  have hint_g : Integrable (fun x ↦ ‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 +
      ‖∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2)
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hint_gφ.add hint_gψ
  have hint_v : Integrable (fun x ↦ (φ x) ^ 2 + (ψ x) ^ 2)
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hint_φ.add hint_ψ
  have hint_R1 : Integrable (fun x ↦ (1 + δ) *
      (‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 +
        ‖∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2))
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
    hint_g.const_mul (1 + δ)
  have hint_R2 : Integrable (fun x ↦ (1 + δ⁻¹) * ((|B| * M / 2) ^ 2 * ((φ x) ^ 2 + (ψ x) ^ 2)))
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (hint_v.const_mul ((|B| * M / 2) ^ 2)).const_mul (1 + δ⁻¹)
  have hint_R : IntegrableOn (fun x ↦
      (1 + δ) * (‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 +
          ‖∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) +
        (1 + δ⁻¹) * ((|B| * M / 2) ^ 2 * ((φ x) ^ 2 + (ψ x) ^ 2)))
      (U : Set (EuclideanSpace ℝ (Fin 2))) volume :=
    hint_R1.add hint_R2
  have hmono : ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))),
      ‖magGrad B (fun y ↦ (φ y : ℂ) + Complex.I * (ψ y : ℂ)) x‖ ^ 2 ≤
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))),
        ((1 + δ) * (‖∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 +
            ‖∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) +
          (1 + δ⁻¹) * ((|B| * M / 2) ^ 2 * ((φ x) ^ 2 + (ψ x) ^ 2))) := by
    refine integral_mono_ae hint_L hint_R ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    exact norm_sq_magGrad_ofReal_add_I_le B hU hδ φ ψ hx
  refine hmono.trans_eq ?_
  rw [integral_add hint_R1 hint_R2, integral_const_mul, integral_add hint_gφ hint_gψ,
    integral_const_mul, integral_const_mul, integral_add hint_φ hint_ψ,
    setIntegral_norm_gradient_sq_testFun φ, setIntegral_norm_gradient_sq_testFun ψ,
    setIntegral_sq_testFun φ, setIntegral_sq_testFun ψ]

private theorem norm_sq_ofRealLp (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (f : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖ofRealLp U f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← real_inner_self_eq_norm_sq f,
    L2.inner_def, L2.inner_def, RCLike.re_to_complex]
  have hcongr : ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪ofRealLp U f x, ofRealLp U f x⟫_ℂ =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), (⟪f x, f x⟫_ℝ : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2)
      (μ := volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) f] with x hx
    dsimp only [ofRealLp]
    rw [hx, Complex.ofRealCLM_apply, RCLike.inner_apply (𝕜 := ℂ),
      RCLike.inner_apply (𝕜 := ℝ), Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]
  rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]

private theorem inner_ofRealLp (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (f g : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪ofRealLp U f, ofRealLp U g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪ofRealLp U f x, ofRealLp U g x⟫_ℂ =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin 2))), (⟪f x, g x⟫_ℝ : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2)
        (μ := volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) f,
      Complex.ofRealCLM.coeFn_compLpL (p := 2)
        (μ := volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) g] with x hfx hgx
    dsimp only [ofRealLp]
    rw [hfx, hgx, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply,
      RCLike.inner_apply (𝕜 := ℂ), RCLike.inner_apply (𝕜 := ℝ),
      Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]
  rw [hcongr, integral_complex_ofReal]

private theorem norm_sq_valueCLM_realTestToForm {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (B : ℝ) (φ : 𝓓(U, ℝ)) :
    ‖valueCLM U B (realTestToForm B φ)‖ ^ 2 = TauCeti.PDE.dirichletL2NormSq (toW1p0 φ) := by
  rw [valueCLM_realTestToForm, TauCeti.PDE.dirichletL2NormSq_def (toW1p0 φ)]
  exact norm_sq_ofRealLp U _

private theorem toW1p0_zero {U : Opens (EuclideanSpace ℝ (Fin 2))} :
    toW1p0 (0 : 𝓓(U, ℝ)) = 0 := by
  ext1; simp only [toW1p0, map_zero, Submodule.coe_zero]

private theorem realTestToForm_zero {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ) :
    realTestToForm B (0 : 𝓓(U, ℝ)) = 0 := by
  refine valueCLM_injective U B ?_
  rw [map_zero, valueCLM_realTestToForm, toW1p0_zero, Submodule.coe_zero, map_zero, map_zero]

private theorem dirichletEnergy_zero {U : Opens (EuclideanSpace ℝ (Fin 2))} :
    TauCeti.PDE.dirichletEnergy (0 : TauCeti.W1p0 volume U 2) = 0 := by
  rw [TauCeti.PDE.dirichletEnergy_def, Submodule.coe_zero, map_zero, norm_zero,
    zero_pow two_ne_zero]

private theorem dirichletL2NormSq_zero {U : Opens (EuclideanSpace ℝ (Fin 2))} :
    TauCeti.PDE.dirichletL2NormSq (0 : TauCeti.W1p0 volume U 2) = 0 := by
  rw [TauCeti.PDE.dirichletL2NormSq_def, Submodule.coe_zero, map_zero, norm_zero,
    zero_pow two_ne_zero]

private theorem energy_realTestToForm_le {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {M : ℝ} (hU : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 M) (φ : 𝓓(U, ℝ)) :
    energy U B (realTestToForm B φ) ≤
      2 * TauCeti.PDE.dirichletEnergy (toW1p0 φ) +
        2 * ((|B| * M / 2) ^ 2 * TauCeti.PDE.dirichletL2NormSq (toW1p0 φ)) := by
  have hen := energy_realTestToForm_add_I_smul_le B hU one_pos φ 0
  have hL : realTestToForm B φ + Complex.I • realTestToForm B (0 : 𝓓(U, ℝ)) =
      realTestToForm B φ := by
    refine valueCLM_injective U B ?_
    rw [map_add, map_smul, realTestToForm_zero B, map_zero, smul_zero, add_zero]
  rw [hL, toW1p0_zero, dirichletEnergy_zero, dirichletL2NormSq_zero,
    add_zero, add_zero, inv_one, one_add_one_eq_two] at hen
  exact hen

private theorem norm_realTestToForm_le {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {M : ℝ} (hU : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 M) (φ : 𝓓(U, ℝ)) :
    ‖realTestToForm B φ‖ ≤
      Real.sqrt (2 + 2 * (|B| * M / 2) ^ 2) *
        ‖(toW1p0 φ : TauCeti.W1p volume U 2)‖ := by
  have hen := energy_realTestToForm_le B hU φ
  rw [TauCeti.PDE.dirichletEnergy_def (toW1p0 φ),
    TauCeti.PDE.dirichletL2NormSq_def (toW1p0 φ)] at hen
  have htot_sq : ‖realTestToForm B φ‖ ^ 2 ≤
      (2 + 2 * (|B| * M / 2) ^ 2) * ‖(toW1p0 φ : TauCeti.W1p volume U 2)‖ ^ 2 := by
    rw [norm_sq_formDomain, ← energy_def, norm_sq_valueCLM_realTestToForm B φ,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (toW1p0 φ : TauCeti.W1p volume U 2),
      TauCeti.PDE.dirichletL2NormSq_def (toW1p0 φ)]
    set a : ℝ := ‖TauCeti.W1p.value (toW1p0 φ : TauCeti.W1p volume U 2)‖ ^ 2
    set b : ℝ := ‖TauCeti.W1p.gradient (toW1p0 φ : TauCeti.W1p volume U 2)‖ ^ 2
    set c : ℝ := (|B| * M / 2) ^ 2
    have ha : 0 ≤ a := sq_nonneg _
    have hcb : 0 ≤ 2 * c * b := by positivity
    have hrhs : (2 + 2 * c) * (a + b) = a + (2 * b + 2 * (c * a)) + (a + 2 * c * b) := by ring
    linarith
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact htot_sq

private theorem exists_seq_realTestFun_tendsto {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : TauCeti.W1p0 volume U 2) :
    ∃ φ : ℕ → 𝓓(U, ℝ), Tendsto (fun k ↦ toW1p0 (φ k)) atTop (𝓝 u) := by
  have hmem : (u : TauCeti.W1p volume U 2) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume U 2)) := by
    rw [← TauCeti.coe_w1p0Submodule]
    exact u.property
  obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose φ hφ using hy_mem
  refine ⟨φ, ?_⟩
  rw [tendsto_subtype_rng]
  exact hy_lim.congr fun k ↦ (hφ k).symm

private theorem cauchySeq_realTestToForm {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {M : ℝ} (hU : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 M)
    {φ : ℕ → 𝓓(U, ℝ)}
    (hcauchy_u : CauchySeq (fun k ↦ (toW1p0 (φ k) : TauCeti.W1p volume U 2))) :
    CauchySeq (fun k ↦ realTestToForm B (φ k)) := by
  set C : ℝ := Real.sqrt (2 + 2 * (|B| * M / 2) ^ 2)
  have hCpos : 0 < C := Real.sqrt_pos.mpr (by positivity)
  rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy_u (ε / C) (div_pos hε hCpos)
  refine ⟨N, fun k hk l hl ↦ ?_⟩
  rw [dist_eq_norm, ← realTestToForm_sub]
  have hcoe_sub : (toW1p0 (φ k - φ l) : TauCeti.W1p volume U 2) =
      (toW1p0 (φ k) : TauCeti.W1p volume U 2) - (toW1p0 (φ l) : TauCeti.W1p volume U 2) :=
    map_sub (TauCeti.W1p.ofTestFunctionₗ volume U 2) (φ k) (φ l)
  calc ‖realTestToForm B (φ k - φ l)‖
      ≤ C * ‖(toW1p0 (φ k - φ l) : TauCeti.W1p volume U 2)‖ :=
        norm_realTestToForm_le B hU (φ k - φ l)
    _ = C * dist (toW1p0 (φ k) : TauCeti.W1p volume U 2)
        (toW1p0 (φ l) : TauCeti.W1p volume U 2) := by
        rw [dist_eq_norm]
        exact congrArg (C * ·) (congrArg norm hcoe_sub)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN k hk l hl) hCpos
    _ = ε := mul_div_cancel₀ ε hCpos.ne'

private theorem exists_ofRealW1p0_with_bound {U : Opens (EuclideanSpace ℝ (Fin 2))} (B : ℝ)
    {M : ℝ} (hU : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 M)
    (u : TauCeti.W1p0 volume U 2) :
    ∃ w : FormDomain U B,
      valueCLM U B w = ofRealLp U (TauCeti.W1p.value (u : TauCeti.W1p volume U 2)) ∧
      ‖w‖ ≤ Real.sqrt (2 + 2 * (|B| * M / 2) ^ 2) * ‖u‖ := by
  let hseq := exists_seq_realTestFun_tendsto u
  let φ : ℕ → 𝓓(U, ℝ) := hseq.choose
  have hlim : Tendsto (fun k ↦ toW1p0 (φ k)) atTop (𝓝 u) := hseq.choose_spec
  set C : ℝ := Real.sqrt (2 + 2 * (|B| * M / 2) ^ 2)
  have hlim_w1p : Tendsto (fun k ↦ (toW1p0 (φ k) : TauCeti.W1p volume U 2)) atTop
      (𝓝 (u : TauCeti.W1p volume U 2)) := tendsto_subtype_rng.mp hlim
  have hcauchy_w : CauchySeq (fun k ↦ realTestToForm B (φ k)) :=
    cauchySeq_realTestToForm B hU hlim_w1p.cauchySeq
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy_w
  refine ⟨w, ?_, ?_⟩
  · have hL : Tendsto (fun k ↦ valueCLM U B (realTestToForm B (φ k))) atTop
        (𝓝 (valueCLM U B w)) := ((valueCLM U B).continuous.tendsto w).comp hw
    have hR : Tendsto (fun k ↦
        ofRealLp U (TauCeti.W1p.value (toW1p0 (φ k) : TauCeti.W1p volume U 2))) atTop
        (𝓝 (ofRealLp U (TauCeti.W1p.value (u : TauCeti.W1p volume U 2)))) := by
      have hval := ((TauCeti.W1p.value (mu := volume) (Omega := U) (p := 2)).continuous.tendsto
        (u : TauCeti.W1p volume U 2)).comp hlim_w1p
      exact ((ofRealLp U).continuous.tendsto _).comp hval
    exact tendsto_nhds_unique hL (hR.congr fun k ↦ (valueCLM_realTestToForm B (φ k)).symm)
  · have hL : Tendsto (fun k ↦ ‖realTestToForm B (φ k)‖) atTop (𝓝 ‖w‖) :=
      (continuous_norm.tendsto w).comp hw
    have hR : Tendsto (fun k ↦ C * ‖(toW1p0 (φ k) : TauCeti.W1p volume U 2)‖) atTop
        (𝓝 (C * ‖(u : TauCeti.W1p volume U 2)‖)) :=
      (continuous_const.mul continuous_norm |>.tendsto (u : TauCeti.W1p volume U 2)).comp
        hlim_w1p
    have hle := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k ↦
      norm_realTestToForm_le B hU (φ k))
    exact hle.trans_eq (congrArg (C * ·) (Submodule.norm_coe u))

private def ofRealW1p0Fun {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ)
    (u : TauCeti.W1p0 volume U 2) : FormDomain U B :=
  (exists_ofRealW1p0_with_bound B
    (hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).choose_spec u).choose

private theorem valueCLM_ofRealW1p0Fun {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ)
    (u : TauCeti.W1p0 volume U 2) :
    valueCLM U B (ofRealW1p0Fun hbd B u) =
      ofRealLp U (TauCeti.W1p.value (u : TauCeti.W1p volume U 2)) :=
  (exists_ofRealW1p0_with_bound B
    (hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).choose_spec u).choose_spec.1

private theorem norm_ofRealW1p0Fun_le {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ)
    (u : TauCeti.W1p0 volume U 2) :
    ‖ofRealW1p0Fun hbd B u‖ ≤
      Real.sqrt (2 + 2 * (|B| *
        (hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).choose / 2) ^ 2) * ‖u‖ :=
  (exists_ofRealW1p0_with_bound B
    (hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).choose_spec u).choose_spec.2

/-- Continuous `ℝ`-linear embedding of `TauCeti.W1p0 volume U 2` into the magnetic form domain
`FormDomain U B` on any bounded open set `U ⊆ ℝ²`. -/
def ofRealW1p0 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ) :
    TauCeti.W1p0 volume U 2 →L[ℝ] FormDomain U B :=
  LinearMap.mkContinuous
    { toFun := ofRealW1p0Fun hbd B
      map_add' := fun u v ↦ valueCLM_injective U B <|
        (valueCLM_ofRealW1p0Fun hbd B (u + v)).trans
          ((congrArg (ofRealLp U) (value_w1p0_add u v)).trans
            (((ofRealLp U).map_add _ _).trans
              ((congrArg₂ (· + ·) (valueCLM_ofRealW1p0Fun hbd B u).symm
                (valueCLM_ofRealW1p0Fun hbd B v).symm).trans
                ((valueCLM U B).map_add _ _).symm)))
      map_smul' := fun c u ↦ by
        dsimp only [RingHom.id_apply]
        exact valueCLM_injective U B <|
          (valueCLM_ofRealW1p0Fun hbd B (c • u)).trans
            ((congrArg (ofRealLp U) (value_w1p0_smul c u)).trans
              (((ofRealLp U).map_smul _ _).trans
                ((congrArg (c • ·) (valueCLM_ofRealW1p0Fun hbd B u).symm).trans
                  ((valueCLM U B).map_smul c _).symm))) }
    (Real.sqrt (2 + 2 * (|B| *
      (hbd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).choose / 2) ^ 2))
    (norm_ofRealW1p0Fun_le hbd B)

/-- Identification of the `L²` value projection of `ofRealW1p0 hbd B u`. -/
theorem valueCLM_ofRealW1p0 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ)
    (u : TauCeti.W1p0 volume U 2) :
    valueCLM U B (ofRealW1p0 hbd B u) =
      Complex.ofRealCLM.compLpL (2 : ℝ≥0∞)
        (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))
        (TauCeti.W1p.value (u : TauCeti.W1p volume U 2)) :=
  valueCLM_ofRealW1p0Fun hbd B u

/-- Almost-everywhere `L²(U)` value of `ofRealW1p0 hbd B u`. -/
theorem valueCLM_ofRealW1p0_ae {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ)
    (u : TauCeti.W1p0 volume U 2) :
    (valueCLM U B (ofRealW1p0 hbd B u) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[
        volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ (TauCeti.W1p.value (u : TauCeti.W1p volume U 2) x : ℂ) := by
  rw [valueCLM_ofRealW1p0 hbd B u]
  exact Complex.ofRealCLM.coeFn_compLpL (p := 2)
    (μ := volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2))))
    (TauCeti.W1p.value (u : TauCeti.W1p volume U 2))

/-- The embedding `ofRealW1p0` preserves `L²(U)` inner products. -/
theorem inner_valueCLM_ofRealW1p0 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ)
    (u v : TauCeti.W1p0 volume U 2) :
    ⟪valueCLM U B (ofRealW1p0 hbd B u), valueCLM U B (ofRealW1p0 hbd B v)⟫_ℂ =
      (TauCeti.PDE.dirichletL2Inner u v : ℂ) := by
  rw [valueCLM_ofRealW1p0 hbd B u, valueCLM_ofRealW1p0 hbd B v]
  exact (inner_ofRealLp U _ _).trans
    (congrArg Complex.ofReal (TauCeti.PDE.dirichletL2Inner_def u v).symm)

private theorem ofRealW1p0_toW1p0 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ) (φ : 𝓓(U, ℝ)) :
    ofRealW1p0 hbd B (toW1p0 φ) = realTestToForm B φ :=
  valueCLM_injective U B ((valueCLM_ofRealW1p0 hbd B (toW1p0 φ)).trans
    (valueCLM_realTestToForm B φ).symm)

private theorem continuous_dirichletEnergy {U : Opens (EuclideanSpace ℝ (Fin 2))} :
    Continuous fun w : TauCeti.W1p0 volume U 2 ↦ TauCeti.PDE.dirichletEnergy w := by
  simp_rw [TauCeti.PDE.dirichletEnergy_def]
  exact ((TauCeti.W1p.gradient (mu := volume) (Omega := U) (p := 2)).continuous.comp
    continuous_subtypeVal).norm.pow 2

private theorem continuous_dirichletL2NormSq {U : Opens (EuclideanSpace ℝ (Fin 2))} :
    Continuous fun w : TauCeti.W1p0 volume U 2 ↦ TauCeti.PDE.dirichletL2NormSq w := by
  simp_rw [TauCeti.PDE.dirichletL2NormSq_def, ← TauCeti.W1p0.valueL_apply]
  exact (TauCeti.W1p0.valueL (mu := volume) (Omega := U) (p := 2)).continuous.norm.pow 2

private theorem continuous_energy_ofRealW1p0_pair {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ) :
    Continuous fun p : TauCeti.W1p0 volume U 2 × TauCeti.W1p0 volume U 2 ↦
      energy U B (ofRealW1p0 hbd B p.1 + Complex.I • ofRealW1p0 hbd B p.2) := by
  simp_rw [energy_def]
  exact ((magGradCLM U B).continuous.comp
    (((ofRealW1p0 hbd B).continuous.comp continuous_fst).add
      (continuous_const_smul Complex.I |>.comp
        ((ofRealW1p0 hbd B).continuous.comp continuous_snd)))).norm.pow 2

/-- **Magnetic energy upper bound on complexified `W^{1,2}_0(U; ℝ)` elements**: if `U ⊆ B̄(0, M)`
and `δ > 0`, then for all `u, v ∈ W^{1,2}_0(U; ℝ)`,
`energy U B (ofRealW1p0 hbd B u + i • ofRealW1p0 hbd B v) ≤`
`(1 + δ) (‖∇u‖² + ‖∇v‖²) + (1 + δ⁻¹) ((|B| M / 2)² (‖u‖² + ‖v‖²))`. -/
theorem energy_ofRealW1p0_add_I_smul_le {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ)
    {M : ℝ} (hU : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 M)
    {δ : ℝ} (hδ : 0 < δ) (u v : TauCeti.W1p0 volume U 2) :
    energy U B (ofRealW1p0 hbd B u + Complex.I • ofRealW1p0 hbd B v) ≤
      (1 + δ) * (TauCeti.PDE.dirichletEnergy u + TauCeti.PDE.dirichletEnergy v) +
        (1 + δ⁻¹) * ((|B| * M / 2) ^ 2 *
          (TauCeti.PDE.dirichletL2NormSq u + TauCeti.PDE.dirichletL2NormSq v)) := by
  let φ : ℕ → 𝓓(U, ℝ) := (exists_seq_realTestFun_tendsto u).choose
  have hφ_lim : Tendsto (fun k ↦ toW1p0 (φ k)) atTop (𝓝 u) :=
    (exists_seq_realTestFun_tendsto u).choose_spec
  let ψ : ℕ → 𝓓(U, ℝ) := (exists_seq_realTestFun_tendsto v).choose
  have hψ_lim : Tendsto (fun k ↦ toW1p0 (ψ k)) atTop (𝓝 v) :=
    (exists_seq_realTestFun_tendsto v).choose_spec
  have hcont_rhs : Continuous fun p : TauCeti.W1p0 volume U 2 × TauCeti.W1p0 volume U 2 ↦
      (1 + δ) * (TauCeti.PDE.dirichletEnergy p.1 + TauCeti.PDE.dirichletEnergy p.2) +
        (1 + δ⁻¹) * ((|B| * M / 2) ^ 2 *
          (TauCeti.PDE.dirichletL2NormSq p.1 + TauCeti.PDE.dirichletL2NormSq p.2)) :=
    (continuous_const.mul
      ((continuous_dirichletEnergy.comp continuous_fst).add
        (continuous_dirichletEnergy.comp continuous_snd))).add
      (continuous_const.mul (continuous_const.mul
        ((continuous_dirichletL2NormSq.comp continuous_fst).add
          (continuous_dirichletL2NormSq.comp continuous_snd))))
  have hpair : Tendsto (fun k ↦ (toW1p0 (φ k), toW1p0 (ψ k))) atTop (𝓝 (u, v)) :=
    hφ_lim.prodMk_nhds hψ_lim
  refine le_of_tendsto_of_tendsto (((continuous_energy_ofRealW1p0_pair hbd B).tendsto (u, v)).comp
    hpair) ((hcont_rhs.tendsto (u, v)).comp hpair) (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ofRealW1p0_toW1p0 hbd B (φ k), ofRealW1p0_toW1p0 hbd B (ψ k)]
  exact energy_realTestToForm_add_I_smul_le B hU hδ (φ k) (ψ k)

end RealSobolevEmbedding

/-! ### Section 2: Box Counting Lower Bound and Finite-Measure Weyl Lower Bounds -/

section BoxComparisonAndWeylLower

private theorem norm_sq_linearMap_sum_of_orth_rclike {𝕜 V H : Type*} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (L : V →ₗ[𝕜] H) {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → 𝕜) (Φ : ι → V)
    (d : ι → ℝ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, ⟪L (Φ i), L (Φ j)⟫_𝕜 = if i = j then (d i : 𝕜) else 0) :
    ‖L (∑ i ∈ s, c i • Φ i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 * d i := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), map_sum, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [L.map_smul, inner_smul_left, inner_sum, Finset.sum_eq_single i
    (fun j hj hji ↦ by
      rw [L.map_smul, inner_smul_right, horth i hi j hj]
      simp [hji.symm])
    (fun h ↦ (h hi).elim), L.map_smul, inner_smul_right, horth i hi i hi]
  simp only [↓reduceIte, ← mul_assoc, mul_comm (starRingEnd 𝕜 (c i)) (c i), RCLike.mul_conj]
  simp only [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

private theorem norm_sq_clm_sum_of_orth_rclike {𝕜 V H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (L : V →L[𝕜] H) {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → 𝕜) (Φ : ι → V)
    (d : ι → ℝ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, ⟪L (Φ i), L (Φ j)⟫_𝕜 = if i = j then (d i : 𝕜) else 0) :
    ‖L (∑ i ∈ s, c i • Φ i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 * d i :=
  norm_sq_linearMap_sum_of_orth_rclike L.toLinearMap s c Φ d horth

private theorem linearIndependent_of_l2_orthonormal {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {B : ℝ} {K : ℕ} {Φ : Fin K → FormDomain U B}
    (horth : ∀ i j, ⟪valueCLM U B (Φ i), valueCLM U B (Φ j)⟫_ℂ = if i = j then 1 else 0) :
    LinearIndependent ℂ Φ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hsum : ∑ i : Fin K, ‖c i‖ ^ 2 * (1 : ℝ) = 0 := by
    rw [← norm_sq_linearMap_sum_of_orth_rclike (valueCLM U B).toLinearMap Finset.univ c Φ
      (fun _ ↦ 1) (fun i _ j _ ↦ by simpa using horth i j), hc, map_zero, norm_zero, sq, zero_mul]
  have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) zero_le_one).mp hsum k (Finset.mem_univ k)
  rw [mul_one, sq_eq_zero_iff, norm_eq_zero] at hk0
  exact hk0

private theorem openBox_symm_subset_closedBall {r : ℝ} (hr : 0 < r) :
    (TauCeti.PDE.openBox ![-(r / 2), -(r / 2)] ![r / 2, r / 2] :
        Set (EuclideanSpace ℝ (Fin 2))) ⊆
      closedBall 0 (r / Real.sqrt 2) := by
  intro x hx
  rw [SetLike.mem_coe, TauCeti.PDE.mem_openBox_iff] at hx
  rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg x)]
  have hcoord (i : Fin 2) : (x i) ^ 2 ≤ (r / 2) ^ 2 := by
    have hi := hx i
    have hlt : |x i| ≤ r / 2 :=
      abs_le.mpr (by fin_cases i <;> simp at hi ⊢ <;> constructor <;> linarith)
    exact (sq_abs (x i)).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hlt)
  have hsum : ‖x‖ ^ 2 ≤ (r / Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    calc (x 0) ^ 2 + (x 1) ^ 2 ≤ (r / 2) ^ 2 + (r / 2) ^ 2 := add_le_add (hcoord 0) (hcoord 1)
      _ = r ^ 2 / 2 := by ring
      _ = (r / Real.sqrt 2) ^ 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

private theorem sum_complex_smul_realLinear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]
    (T : E →ₗ[ℝ] F) {K : ℕ} (c : Fin K → ℂ) (e : Fin K → E) :
    (∑ k : Fin K, c k • T (e k)) =
      T (∑ k : Fin K, (c k).re • e k) + Complex.I • T (∑ k : Fin K, (c k).im • e k) := by
  rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [T.map_smul, T.map_smul, ← algebraMap_smul ℂ (c k).re (T (e k)),
    ← algebraMap_smul ℂ (c k).im (T (e k)), smul_smul, ← add_smul,
    Complex.coe_algebraMap, mul_comm Complex.I]
  exact congrArg (· • T (e k)) (Complex.re_add_im (c k)).symm

private theorem sum_complex_smul_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (T : E →L[ℝ] F) {K : ℕ} (c : Fin K → ℂ) (e : Fin K → E) :
    (∑ k : Fin K, c k • T (e k)) =
      T (∑ k : Fin K, (c k).re • e k) + Complex.I • T (∑ k : Fin K, (c k).im • e k) :=
  sum_complex_smul_realLinear T.toLinearMap c e

private theorem sum_complex_smul_ofRealW1p0 {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin 2)))) (B : ℝ)
    {K : ℕ} (c : Fin K → ℂ) (e : Fin K → TauCeti.W1p0 volume U 2) :
    (∑ k : Fin K, c k • ofRealW1p0 hbd B (e k)) =
      ofRealW1p0 hbd B (∑ k : Fin K, (c k).re • e k) +
        Complex.I • ofRealW1p0 hbd B (∑ k : Fin K, (c k).im • e k) :=
  sum_complex_smul_clm (ofRealW1p0 hbd B) c e

private theorem dirichletL2NormSq_sum_smul_of_ortho {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {K : ℕ} (a : Fin K → ℝ) (e : Fin K → TauCeti.W1p0 volume U 2)
    (horth : ∀ i j : Fin K,
      TauCeti.PDE.dirichletL2Inner (e i) (e j) = if i = j then 1 else 0) :
    TauCeti.PDE.dirichletL2NormSq (∑ k : Fin K, a k • e k) = ∑ k : Fin K, a k ^ 2 := by
  let valW1p0 : TauCeti.W1p0 volume U 2 →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (TauCeti.W1p0.valueL (mu := volume) (Omega := U) (p := 2)).toLinearMap
  rw [TauCeti.PDE.dirichletL2NormSq_def, ← TauCeti.W1p0.valueL_apply]
  change ‖valW1p0 (∑ k : Fin K, a k • e k)‖ ^ 2 = _
  have hsq := norm_sq_linearMap_sum_of_orth_rclike valW1p0 Finset.univ a e (fun _ ↦ 1)
    fun i _ j _ ↦ by
      change ⟪TauCeti.W1p0.valueL (e i), TauCeti.W1p0.valueL (e j)⟫_ℝ = _
      rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply,
        ← TauCeti.PDE.dirichletL2Inner_def, horth i j]
      simp
  simpa only [mul_one, Real.norm_eq_abs, sq_abs] using hsq

private theorem dirichletEnergy_sum_smul_of_ortho {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {K : ℕ} (a : Fin K → ℝ) (e : Fin K → TauCeti.W1p0 volume U 2) (μ : Fin K → ℝ)
    (horth : ∀ i j : Fin K,
      TauCeti.PDE.dirichletBilin (e i) (e j) = if i = j then μ i else 0) :
    TauCeti.PDE.dirichletEnergy (∑ k : Fin K, a k • e k) = ∑ k : Fin K, a k ^ 2 * μ k := by
  let gradW1p0 : TauCeti.W1p0 volume U 2 →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (TauCeti.W1p.gradient (mu := volume) (Omega := U) (p := 2)).toLinearMap.comp
      (TauCeti.w1p0Submodule volume U 2).toSubmodule.subtype
  rw [TauCeti.PDE.dirichletEnergy_def]
  change ‖gradW1p0 (∑ k : Fin K, a k • e k)‖ ^ 2 = _
  have hsq := norm_sq_linearMap_sum_of_orth_rclike gradW1p0 Finset.univ a e μ fun i _ j _ ↦ by
    dsimp only [gradW1p0, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_subtype]
    rw [← TauCeti.PDE.dirichletBilin_def, horth i j]
    simp
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

/-- **Box counting comparison**: for any open square `(-r/2, r/2)²` (`r > 0`), magnetic field
`B ∈ ℝ`, and `δ > 0`, the non-magnetic Dirichlet counting function at `Λ` bounds the magnetic
counting function at `(1 + δ) Λ + (1 + δ⁻¹) B² r² / 8`. -/
theorem dirichletCountingLe_openBox_le_countingLe {r B : ℝ} (hr : 0 < r)
    {δ Λ : ℝ} (hδ : 0 < δ) :
    TauCeti.PDE.dirichletCountingLe
        (TauCeti.PDE.openBox ![-(r / 2), -(r / 2)] ![r / 2, r / 2]) Λ ≤
      countingLe (TauCeti.PDE.openBox ![-(r / 2), -(r / 2)] ![r / 2, r / 2]) B
        ((1 + δ) * Λ + (1 + δ⁻¹) * (B ^ 2 * r ^ 2 / 8)) := by
  set U : Opens (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.PDE.openBox ![-(r / 2), -(r / 2)] ![r / 2, r / 2]
  set K : ℕ := TauCeti.PDE.dirichletCountingLe U Λ
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · rw [hK0]; exact Nat.zero_le _
  have hbd : IsBounded (U : Set (EuclideanSpace ℝ (Fin 2))) := TauCeti.PDE.isBounded_openBox _ _
  have hne : (U : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    (TauCeti.PDE.nonempty_openBox_iff _ _).mpr fun i ↦ by fin_cases i <;> simp <;> linarith
  have hfin : volume (U : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := hbd.measure_lt_top.ne
  obtain ⟨basis, μ, eigvec, _, hmono, _, hval, heig, hcf, _⟩ :=
    TauCeti.PDE.exists_dirichlet_hilbertBasis_of_isBounded hbd hne
  have hμ_le (k : Fin K) : μ k.val ≤ Λ := by
    have hK_le : TauCeti.PDE.dirichletVariationalEigenvalue U K ≤ Λ :=
      (TauCeti.PDE.dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe hne
        (TauCeti.PDE.finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne Λ)
        hKpos).mpr le_rfl
    have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hKpos).symm
    have hμ_K : μ (K - 1) ≤ Λ := by rwa [← hcf (K - 1), ← hK_eq]
    exact (hmono (Nat.le_sub_one_of_lt k.isLt)).trans hμ_K
  let Φ : Fin K → FormDomain U B := fun k ↦ ofRealW1p0 hbd B (eigvec k.val)
  have hL2_eig (i j : ℕ) :
      TauCeti.PDE.dirichletL2Inner (eigvec i) (eigvec j) = if i = j then 1 else 0 := by
    rw [TauCeti.PDE.dirichletL2Inner_def, hval i, hval j]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, basis.orthonormal.1 i, one_pow]
    · rw [ite_eq_right hij, basis.orthonormal.2 hij]
  have hBi_eig (i j : ℕ) :
      TauCeti.PDE.dirichletBilin (eigvec i) (eigvec j) = if i = j then μ i else 0 := by
    rw [heig i (eigvec j), hL2_eig i j]; split_ifs <;> ring
  have hL2_fin (i j : Fin K) :
      TauCeti.PDE.dirichletL2Inner (eigvec i.val) (eigvec j.val) = if i = j then 1 else 0 := by
    rw [hL2_eig i.val j.val]; by_cases hij : i = j <;> simp [hij, Fin.val_injective.ne]
  have hBi_fin (i j : Fin K) :
      TauCeti.PDE.dirichletBilin (eigvec i.val) (eigvec j.val) = if i = j then μ i.val else 0 := by
    rw [hBi_eig i.val j.val]; by_cases hij : i = j <;> simp [hij, Fin.val_injective.ne]
  have horth_Φ (i j : Fin K) :
      ⟪valueCLM U B (Φ i), valueCLM U B (Φ j)⟫_ℂ = if i = j then 1 else 0 := by
    rw [inner_valueCLM_ofRealW1p0 hbd B (eigvec i.val) (eigvec j.val), hL2_fin i j]
    split_ifs <;> simp
  have hli := linearIndependent_of_l2_orthonormal horth_Φ
  let L : Submodule ℂ (FormDomain U B) := Submodule.span ℂ (Set.range Φ)
  have : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range Φ)
  have hrank : Module.finrank ℂ L = K := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hray_le : ∀ w ∈ L, w ≠ 0 →
      rayleighQuotient w ≤ (1 + δ) * Λ + (1 + δ⁻¹) * (B ^ 2 * r ^ 2 / 8) := by
    intro w hwL hw0
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hwL
    let f : TauCeti.W1p0 volume U 2 := ∑ k : Fin K, (c k).re • eigvec k.val
    let g : TauCeti.W1p0 volume U 2 := ∑ k : Fin K, (c k).im • eigvec k.val
    have hw_eq : ∑ k : Fin K, c k • Φ k =
        ofRealW1p0 hbd B f + Complex.I • ofRealW1p0 hbd B g :=
      sum_complex_smul_ofRealW1p0 hbd B c fun k ↦ eigvec k.val
    have hL2_w : ‖valueCLM U B (∑ k : Fin K, c k • Φ k)‖ ^ 2 = ∑ k : Fin K, ‖c k‖ ^ 2 := by
      simpa only [mul_one] using
        norm_sq_clm_sum_of_orth_rclike (valueCLM U B)
          Finset.univ c Φ (fun _ ↦ 1) (fun i _ j _ ↦ horth_Φ i j)
    have hL2_f : TauCeti.PDE.dirichletL2NormSq f = ∑ k : Fin K, ((c k).re) ^ 2 :=
      dirichletL2NormSq_sum_smul_of_ortho (fun k ↦ (c k).re) (fun k ↦ eigvec k.val) hL2_fin
    have hL2_g : TauCeti.PDE.dirichletL2NormSq g = ∑ k : Fin K, ((c k).im) ^ 2 :=
      dirichletL2NormSq_sum_smul_of_ortho (fun k ↦ (c k).im) (fun k ↦ eigvec k.val) hL2_fin
    have hEn_f : TauCeti.PDE.dirichletEnergy f = ∑ k : Fin K, ((c k).re) ^ 2 * μ k.val :=
      dirichletEnergy_sum_smul_of_ortho (fun k ↦ (c k).re) (fun k ↦ eigvec k.val)
        (fun k ↦ μ k.val) hBi_fin
    have hEn_g : TauCeti.PDE.dirichletEnergy g = ∑ k : Fin K, ((c k).im) ^ 2 * μ k.val :=
      dirichletEnergy_sum_smul_of_ortho (fun k ↦ (c k).im) (fun k ↦ eigvec k.val)
        (fun k ↦ μ k.val) hBi_fin
    have hL2_sum : TauCeti.PDE.dirichletL2NormSq f + TauCeti.PDE.dirichletL2NormSq g =
        ‖valueCLM U B (∑ k : Fin K, c k • Φ k)‖ ^ 2 := by
      rw [hL2_f, hL2_g, hL2_w, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hEn_sum : TauCeti.PDE.dirichletEnergy f + TauCeti.PDE.dirichletEnergy g ≤
        Λ * ‖valueCLM U B (∑ k : Fin K, c k • Φ k)‖ ^ 2 := by
      rw [← hL2_sum, mul_add, hL2_f, hL2_g, hEn_f, hEn_g, Finset.mul_sum, Finset.mul_sum]
      exact add_le_add
        (Finset.sum_le_sum fun k _ ↦
          (mul_le_mul_of_nonneg_left (hμ_le k) (sq_nonneg _)).trans_eq (mul_comm _ _))
        (Finset.sum_le_sum fun k _ ↦
          (mul_le_mul_of_nonneg_left (hμ_le k) (sq_nonneg _)).trans_eq (mul_comm _ _))
    have hBM_eq : (|B| * (r / Real.sqrt 2) / 2) ^ 2 = B ^ 2 * r ^ 2 / 8 := by
      rw [div_pow, mul_pow, div_pow, sq_abs, Real.sq_sqrt zero_le_two]; ring
    have hen_fg := energy_ofRealW1p0_add_I_smul_le hbd B (openBox_symm_subset_closedBall hr) hδ f g
    rw [← hw_eq, hBM_eq, hL2_sum] at hen_fg
    have hnorm_pos : 0 < ‖valueCLM U B (∑ k : Fin K, c k • Φ k)‖ ^ 2 :=
      sq_pos_iff.mpr (norm_ne_zero_iff.mpr fun h0 ↦ hw0 (valueCLM_injective U B
        (h0.trans (map_zero _).symm)))
    rw [rayleighQuotient_def, div_le_iff₀ hnorm_pos]
    refine hen_fg.trans ?_
    have h1 : (1 + δ) * (TauCeti.PDE.dirichletEnergy f + TauCeti.PDE.dirichletEnergy g) ≤
        (1 + δ) * (Λ * ‖valueCLM U B (∑ k : Fin K, c k • Φ k)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hEn_sum (by linarith)
    linarith
  have heigK := eigenvalue_le_of_finrank hKpos hrank hray_le
  exact (eigenvalue_le_iff_le_countingLe hne hfin B _ hKpos).mp heigK

private theorem scaledUnitOpenCube_eq_translateOpen {r : ℝ} (k : Fin 2 → ℤ) :
    TauCeti.PDE.scaledUnitOpenCube r k =
      translateOpen (WithLp.toLp 2 fun i : Fin 2 ↦ r * ((k i : ℝ) + 1 / 2))
        (TauCeti.PDE.openBox ![-(r / 2), -(r / 2)] ![r / 2, r / 2]) := by
  refine Opens.ext (Set.ext fun x ↦ ?_)
  change x ∈ TauCeti.PDE.scaledUnitOpenCube r k ↔
    x ∈ translateOpen (WithLp.toLp 2 fun i : Fin 2 ↦ r * ((k i : ℝ) + 1 / 2))
      (TauCeti.PDE.openBox ![-(r / 2), -(r / 2)] ![r / 2, r / 2])
  rw [TauCeti.PDE.mem_scaledUnitOpenCube_iff, mem_translateOpen_iff,
    TauCeti.PDE.mem_openBox_iff]
  refine forall_congr' fun i ↦ ?_
  rw [PiLp.sub_apply]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem countingLe_le_countingLt_add_one {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B lam : ℝ) :
    countingLe Ω B (lam - 1) ≤ countingLt Ω B lam := by
  rw [countingLe_def, countingLt_def]
  refine Set.ncard_le_ncard ?_ (finite_setOf_eigenvalue_lt hne hfin B lam)
  intro k ⟨hk1, hkle⟩
  exact ⟨hk1, by linarith⟩

/-- **Magnetic Dirichlet Weyl counting lower bound**: for any nonempty open set `Ω ⊆ ℝ²` of
finite Lebesgue measure, `B ∈ ℝ`, and `η > 0`, eventually as `λ → ∞`,
`N_<(Ω, B, λ) ≥ (1 - η) (|Ω| / (4π)) λ`. -/
theorem countingLt_eventually_ge_weyl_lower {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ lam in Filter.atTop,
      (1 - η) * (1 / (4 * Real.pi)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ≤
        (countingLt Ω B lam : ℝ) := by
  by_cases hη1 : 1 ≤ η
  · refine eventually_atTop.mpr ⟨0, fun lam hlam ↦ ?_⟩
    have h1 : 1 - η ≤ 0 := by linarith
    have h2 : 0 ≤ (1 / (4 * Real.pi)) * volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam :=
      mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) hlam
    simpa only [mul_assoc] using (mul_nonpos_of_nonpos_of_nonneg h1 h2).trans (Nat.cast_nonneg _)
  push Not at hη1
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hV_pos : 0 < V := ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
  let Ωs_n : ℕ → Opens (EuclideanSpace ℝ (Fin 2)) :=
    fun n ↦ Ω ⊓ ⟨ball 0 ((n : ℝ) + 1), isOpen_ball⟩
  have hΩn_lim : Tendsto (fun n : ℕ ↦ volume.real (Ωs_n n : Set (EuclideanSpace ℝ (Fin 2))))
      atTop (𝓝 V) := by
    have hmono : Monotone fun n : ℕ ↦ (Ωs_n n : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun m n hmn x hx ↦ ⟨hx.1, ball_subset_ball (by gcongr) hx.2⟩
    have hunion : (⋃ n : ℕ, (Ωs_n n : Set (EuclideanSpace ℝ (Fin 2)))) =
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x; simp only [mem_iUnion, Ωs_n, Opens.coe_inf, mem_inter_iff, Opens.coe_mk,
        mem_ball_zero_iff]
      refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨n, hx, by linarith⟩
    have hm := MeasureTheory.tendsto_measure_iUnion_atTop (μ := volume) hmono
    rw [hunion] at hm
    exact (ENNReal.continuousAt_toReal hfin).tendsto.comp hm
  obtain ⟨x₀, hx₀⟩ := id hne
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ‖x₀‖
  have hthresh₁ : (1 - η / 5) * V < V := by nlinarith
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hΩn_lim.eventually (eventually_ge_nhds hthresh₁))
  set m := max N₀ n₀
  let ΩR : Opens (EuclideanSpace ℝ (Fin 2)) := Ωs_n m
  have hΩR_le : ΩR ≤ Ω := inf_le_left
  have hne_R : (ΩR : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    ⟨x₀, hx₀, mem_ball_zero_iff.mpr (by
      have hm : (n₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith)⟩
  have hbd_R : IsBounded (ΩR : Set (EuclideanSpace ℝ (Fin 2))) :=
    isBounded_ball.subset Set.inter_subset_right
  set VR : ℝ := volume.real (ΩR : Set (EuclideanSpace ℝ (Fin 2)))
  have hVR_ge : (1 - η / 5) * V ≤ VR := hN₀ m (le_max_left _ _)
  have hVR_pos : 0 < VR := lt_of_lt_of_le (mul_pos (by linarith) hV_pos) hVR_ge
  have hgrid_lim := TauCeti.PDE.tendsto_card_innerCubeGrid_mul_pow hbd_R
  have hthresh₂ : (1 - η / 5) * VR < VR := by nlinarith
  obtain ⟨N₁, hN₁⟩ :=
    Filter.eventually_atTop.mp (hgrid_lim.eventually (eventually_ge_nhds hthresh₂))
  set r : ℝ := 1 / ((N₁ : ℝ) + 1)
  have hr : 0 < r := by positivity
  set G : Finset (Fin 2 → ℤ) := TauCeti.PDE.innerCubeGrid ΩR hbd_R r
  have hG_vol : (1 - η / 5) * VR ≤ (G.card : ℝ) * r ^ 2 := by simpa [G, r] using hN₁ N₁ le_rfl
  have hG_pos : 0 < G.card := by
    by_contra h0
    have hcard0 : G.card = 0 := Nat.eq_zero_of_not_pos h0
    rw [hcard0, Nat.cast_zero, zero_mul] at hG_vol
    linarith [mul_pos (by linarith : 0 < 1 - η / 5) hVR_pos]
  let _ : NeZero G.card := ⟨hG_pos.ne'⟩
  let e : Fin G.card ≃ G := G.equivFin.symm
  let Qs : Fin G.card → Opens (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ TauCeti.PDE.scaledUnitOpenCube r (e i).val
  have hne_Qs (i : Fin G.card) : (Qs i : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    dsimp only [Qs]; rw [TauCeti.PDE.scaledUnitOpenCube_def, TauCeti.PDE.nonempty_openBox_iff]
    intro j; linarith
  have hfin_Qs (i : Fin G.card) : volume (Qs i : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
    dsimp only [Qs]; rw [TauCeti.PDE.scaledUnitOpenCube_def]
    exact (TauCeti.PDE.isBounded_openBox _ _).measure_lt_top.ne
  have hdisj_Qs : Pairwise (Disjoint on fun i ↦ (Qs i : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun i j hij ↦ TauCeti.PDE.pairwise_disjoint_scaledUnitOpenCube hr
      (fun h ↦ hij (e.injective (Subtype.ext h)))
  have hiSup_le : ⨆ i, Qs i ≤ Ω :=
    (iSup_le fun i ↦ (TauCeti.PDE.mem_innerCubeGrid_iff hr).mp (e i).property).trans hΩR_le
  have hne_iSup : ((⨆ i, Qs i : Opens (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    obtain ⟨x, hx⟩ := hne_Qs ⟨0, hG_pos⟩
    exact ⟨x, Opens.mem_iSup.mpr ⟨⟨0, hG_pos⟩, hx⟩⟩
  set Q₀ : Opens (EuclideanSpace ℝ (Fin 2)) :=
    TauCeti.PDE.openBox ![-(r / 2), -(r / 2)] ![r / 2, r / 2]
  have hpack_le (μ : ℝ) : G.card * countingLe Q₀ B μ ≤ countingLe Ω B μ := by
    have h1 := countingLe_mono_domain hiSup_le hne_iSup hfin B μ
    rw [countingLe_iSup_of_pairwiseDisjoint hne_Qs hfin_Qs hdisj_Qs B μ] at h1
    have h2 : ∑ i : Fin G.card, countingLe (Qs i) B μ = G.card * countingLe Q₀ B μ := by
      have hterm (i : Fin G.card) : countingLe (Qs i) B μ = countingLe Q₀ B μ := by
        dsimp only [Qs, Q₀]; rw [scaledUnitOpenCube_eq_translateOpen, countingLe_translateOpen]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    exact h2 ▸ h1
  set δ : ℝ := η / 5
  have hδ : 0 < δ := by positivity
  have hδ_lt : δ < 1 := by dsimp only [δ]; linarith
  set shift : ℝ := 1 + (1 + δ⁻¹) * (B ^ 2 * r ^ 2 / 8)
  have hshift_pos : 0 < shift := by positivity
  set lam₀ : ℝ := max (shift / δ) ((1 + δ) / (1 - δ) * (8 / (δ * r)) ^ 2)
  refine eventually_atTop.mpr ⟨lam₀, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (lt_of_lt_of_le (div_pos hshift_pos hδ)
    (le_max_left _ _)) hlam
  set Λ : ℝ := (1 - δ) * lam / (1 + δ)
  have hΛ_pos : 0 < Λ := div_pos (mul_pos (by linarith) hlam_pos) (by linarith)
  have hΛ_bound : (8 / (δ * r)) ^ 2 ≤ Λ := by
    have h1 : (1 + δ) / (1 - δ) * (8 / (δ * r)) ^ 2 ≤ lam := (le_max_right _ _).trans hlam
    have h2 := mul_le_mul_of_nonneg_left h1
      (div_nonneg (by linarith : 0 ≤ 1 - δ) (by linarith : 0 ≤ 1 + δ))
    have h3 : (1 - δ) / (1 + δ) * ((1 + δ) / (1 - δ) * (8 / (δ * r)) ^ 2) =
        (8 / (δ * r)) ^ 2 := by
      have hne1 : 1 - δ ≠ 0 := by linarith
      have hne2 : 1 + δ ≠ 0 := by linarith
      field_simp
    rwa [h3, show (1 - δ) / (1 + δ) * lam = Λ by dsimp only [Λ]; ring] at h2
  have hbox_tail : (2 * r / Real.pi) * Real.sqrt Λ ≤ δ * (r ^ 2 / (4 * Real.pi) * Λ) := by
    have hsqrt : 8 / (δ * r) ≤ Real.sqrt Λ := Real.le_sqrt_of_sq_le hΛ_bound
    have hmul : 8 ≤ δ * r * Real.sqrt Λ := by
      have hdr : 0 < δ * r := mul_pos hδ hr
      calc 8 = (δ * r) * (8 / (δ * r)) := by field_simp
        _ ≤ (δ * r) * Real.sqrt Λ := mul_le_mul_of_nonneg_left hsqrt hdr.le
    have hlam_rt : Λ = Real.sqrt Λ * Real.sqrt Λ := (Real.mul_self_sqrt hΛ_pos.le).symm
    have hpi : 0 < 4 * Real.pi := by positivity
    refine le_of_mul_le_mul_left ?_ hpi
    have hLHS : 4 * Real.pi * (2 * r / Real.pi * Real.sqrt Λ) = 8 * r * Real.sqrt Λ := by
      field_simp; ring
    have hRHS : 4 * Real.pi * (δ * (r ^ 2 / (4 * Real.pi) * Λ)) =
        (δ * r * Real.sqrt Λ) * (r * Real.sqrt Λ) := by
      calc 4 * Real.pi * (δ * (r ^ 2 / (4 * Real.pi) * Λ))
          = δ * r ^ 2 * Λ := by field_simp
        _ = δ * r ^ 2 * (Real.sqrt Λ * Real.sqrt Λ) := by rw [← hlam_rt]
        _ = (δ * r * Real.sqrt Λ) * (r * Real.sqrt Λ) := by ring
    rw [hLHS, hRHS]
    nlinarith [mul_nonneg hr.le (Real.sqrt_nonneg Λ)]
  have hbox_dir : (1 - δ) * (r ^ 2 / (4 * Real.pi)) * Λ ≤
      (TauCeti.PDE.dirichletCountingLe Q₀ Λ : ℝ) := by
    have hsub_box := TauCeti.PDE.sub_sqrt_le_dirichletCountingLe_openBox_two
      (a := ![-(r / 2), -(r / 2)]) (b := ![r / 2, r / 2])
      (fun i ↦ by fin_cases i <;> simp <;> linarith) hΛ_pos.le
    have hba0 : (![r / 2, r / 2] : Fin 2 → ℝ) 0 - ![-(r / 2), -(r / 2)] 0 = r := by simp
    have hba1 : (![r / 2, r / 2] : Fin 2 → ℝ) 1 - ![-(r / 2), -(r / 2)] 1 = r := by simp
    rw [hba0, hba1] at hsub_box
    have hadd : r + r = 2 * r := by ring
    have hmul : r * r = r ^ 2 := (sq r).symm
    rw [hadd, hmul] at hsub_box
    change r ^ 2 / (4 * Real.pi) * Λ - 2 * r / Real.pi * Real.sqrt Λ ≤
      (TauCeti.PDE.dirichletCountingLe Q₀ Λ : ℝ) at hsub_box
    linarith
  have hbox_cmp : TauCeti.PDE.dirichletCountingLe Q₀ Λ ≤
      countingLe Q₀ B ((1 + δ) * Λ + (1 + δ⁻¹) * (B ^ 2 * r ^ 2 / 8)) :=
    dirichletCountingLe_openBox_le_countingLe hr hδ
  have hshift_le : (1 + δ) * Λ + (1 + δ⁻¹) * (B ^ 2 * r ^ 2 / 8) ≤ lam - 1 := by
    have h1 : (1 + δ) * Λ = (1 - δ) * lam := by
      dsimp only [Λ]
      have hδne : 1 + δ ≠ 0 := by linarith
      field_simp
    have h2 : shift / δ ≤ lam := (le_max_left _ _).trans hlam
    have h3 : shift ≤ δ * lam := ((div_le_iff₀ hδ).mp h2).trans_eq (mul_comm lam δ)
    dsimp only [shift] at h3
    linarith
  have hcnt_chain : G.card * TauCeti.PDE.dirichletCountingLe Q₀ Λ ≤ countingLt Ω B lam := by
    refine (Nat.mul_le_mul_left G.card hbox_cmp).trans ?_
    refine (hpack_le _).trans ?_
    exact (countingLe_mono hne hfin B hshift_le).trans
      (countingLe_le_countingLt_add_one hne hfin B lam)
  have hcnt_real : (G.card : ℝ) * (TauCeti.PDE.dirichletCountingLe Q₀ Λ : ℝ) ≤
      (countingLt Ω B lam : ℝ) := by exact_mod_cast hcnt_chain
  have hchain_real : (1 - δ) ^ 4 / (1 + δ) * (1 / (4 * Real.pi)) * V * lam ≤
      (G.card : ℝ) * (TauCeti.PDE.dirichletCountingLe Q₀ Λ : ℝ) := by
    have h1 : (G.card : ℝ) * ((1 - δ) * (r ^ 2 / (4 * Real.pi)) * Λ) ≤
        (G.card : ℝ) * (TauCeti.PDE.dirichletCountingLe Q₀ Λ : ℝ) :=
      mul_le_mul_of_nonneg_left hbox_dir (Nat.cast_nonneg _)
    have h2 : (1 - δ) ^ 2 * V ≤ (G.card : ℝ) * r ^ 2 := by
      have h1_δ : 0 ≤ 1 - δ := by linarith
      have hmul_VR := mul_le_mul_of_nonneg_left hVR_ge h1_δ
      dsimp only [δ] at hmul_VR hG_vol ⊢
      linarith
    have h3 : (1 - δ) ^ 4 / (1 + δ) * (1 / (4 * Real.pi)) * V * lam =
        ((1 - δ) ^ 2 * V) * ((1 - δ) * (1 / (4 * Real.pi)) * Λ) := by
      dsimp only [Λ]; ring
    have h4 : ((G.card : ℝ) * r ^ 2) * ((1 - δ) * (1 / (4 * Real.pi)) * Λ) =
        (G.card : ℝ) * ((1 - δ) * (r ^ 2 / (4 * Real.pi)) * Λ) := by ring
    calc (1 - δ) ^ 4 / (1 + δ) * (1 / (4 * Real.pi)) * V * lam
        = ((1 - δ) ^ 2 * V) * ((1 - δ) * (1 / (4 * Real.pi)) * Λ) := h3
      _ ≤ ((G.card : ℝ) * r ^ 2) * ((1 - δ) * (1 / (4 * Real.pi)) * Λ) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (G.card : ℝ) * ((1 - δ) * (r ^ 2 / (4 * Real.pi)) * Λ) := h4
      _ ≤ (G.card : ℝ) * (TauCeti.PDE.dirichletCountingLe Q₀ Λ : ℝ) := h1
  have hpoly : (1 - η) ≤ (1 - δ) ^ 4 / (1 + δ) := by
    rw [le_div_iff₀ (by linarith)]
    have hη_eq : η = 5 * δ := by dsimp only [δ]; ring
    rw [hη_eq]
    have hdiff : (1 - δ) ^ 4 - (1 - 5 * δ) * (1 + δ) = δ ^ 2 * (11 - 4 * δ + δ ^ 2) := by ring
    have hpos_poly : 0 ≤ δ ^ 2 * (11 - 4 * δ + δ ^ 2) := by
      have : 0 ≤ 11 - 4 * δ + δ ^ 2 := by nlinarith
      exact mul_nonneg (sq_nonneg _) this
    linarith
  have hfin_ineq : (1 - η) * (1 / (4 * Real.pi)) * V * lam ≤
      (1 - δ) ^ 4 / (1 + δ) * (1 / (4 * Real.pi)) * V * lam := by
    rw [mul_assoc (1 - η), mul_assoc (1 - η), mul_assoc ((1 - δ) ^ 4 / (1 + δ)),
      mul_assoc ((1 - δ) ^ 4 / (1 + δ))]
    exact mul_le_mul_of_nonneg_right hpoly (by positivity)
  exact hfin_ineq.trans (hchain_real.trans hcnt_real)

private theorem intervalIntegral_sub_rpow_indicator {γ lam lamk : ℝ} (hγ : 0 < γ)
    (hlamk0 : 0 ≤ lamk) (hlamkl : lamk ≤ lam) :
    IntervalIntegrable (fun t ↦ (lam - t) ^ (γ - 1) * (if lamk < t then (1 : ℝ) else 0))
        volume 0 lam ∧
      γ * ∫ t in (0 : ℝ)..lam,
          (lam - t) ^ (γ - 1) * (if lamk < t then (1 : ℝ) else 0) =
        (lam - lamk) ^ γ := by
  have hint_left : IntervalIntegrable
      (fun t ↦ (lam - t) ^ (γ - 1) * (if lamk < t then (1 : ℝ) else 0)) volume 0 lamk := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hlamk0] at ht
    simp [not_lt.mpr ht.2]
  have hint_pow : IntervalIntegrable (fun t ↦ (lam - t) ^ (γ - 1)) volume lamk lam := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume (lam - lam) (lam - lamk) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (by simpa [sub_sub_cancel] using h0.comp_sub_left lam :
      IntervalIntegrable _ volume lam lamk).symm
  have hint_right : IntervalIntegrable
      (fun t ↦ (lam - t) ^ (γ - 1) * (if lamk < t then (1 : ℝ) else 0)) volume lamk lam := by
    refine hint_pow.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hlamkl] at ht
    simp [ht.1]
  refine ⟨hint_left.trans hint_right, ?_⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hzero : ∫ t in (0 : ℝ)..lamk,
      (lam - t) ^ (γ - 1) * (if lamk < t then (1 : ℝ) else 0) = 0 := by
    rw [intervalIntegral.integral_of_le hlamk0]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    simp [not_lt.mpr ht.2]
  have hright : ∫ t in lamk..lam,
      (lam - t) ^ (γ - 1) * (if lamk < t then (1 : ℝ) else 0) =
      (lam - lamk) ^ γ / γ := by
    have hcongr : ∫ t in lamk..lam,
        (lam - t) ^ (γ - 1) * (if lamk < t then (1 : ℝ) else 0) =
        ∫ t in lamk..lam, (lam - t) ^ (γ - 1) := by
      rw [intervalIntegral.integral_of_le hlamkl, intervalIntegral.integral_of_le hlamkl]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [ht.1]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (γ - 1)) lam,
      sub_self, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hγ.ne',
      sub_zero]
  rw [← hadd, hzero, zero_add, hright, mul_div_cancel₀ _ hγ.ne']

/-- **Layer-cake identity for magnetic spectral Riesz means**: for `γ > 0` and `λ ≥ 0` on a
nonempty finite-measure open set `Ω ⊆ ℝ²`,
`R_γ(Ω, B, λ) = γ ∫_0^λ (λ - t)^{γ - 1} N_<(Ω, B, t) dt`. -/
theorem rieszMean_eq_mul_integral_countingLt {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    rieszMean Ω B γ lam =
      γ * ∫ t in (0 : ℝ)..lam, (lam - t) ^ (γ - 1) * (countingLt Ω B t : ℝ) := by
  let N := countingLt Ω B lam
  have hfin_lam := finite_setOf_eigenvalue_lt hne hfin B lam
  rw [rieszMean_eq_finsetSum Ω B hγ hfin_lam]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
      IntervalIntegrable
          (fun t ↦ (lam - t) ^ (γ - 1) * (if eigenvalue Ω B k < t then (1 : ℝ) else 0))
          volume 0 lam ∧
        γ * ∫ t in (0 : ℝ)..lam,
            (lam - t) ^ (γ - 1) * (if eigenvalue Ω B k < t then (1 : ℝ) else 0) =
          (lam - eigenvalue Ω B k) ^ γ := by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hlt : eigenvalue Ω B k < lam :=
      (eigenvalue_lt_iff_le_countingLt hne hfin B lam hk1).mpr hkN
    exact intervalIntegral_sub_rpow_indicator hγ (eigenvalue_nonneg Ω B k) hlt.le
  have hsum_eq : ∑ k ∈ Finset.Icc 1 N, (lam - eigenvalue Ω B k) ^ γ =
      γ * ∫ t in (0 : ℝ)..lam, ∑ k ∈ Finset.Icc 1 N,
        (lam - t) ^ (γ - 1) * (if eigenvalue Ω B k < t then (1 : ℝ) else 0) := by
    rw [intervalIntegral.integral_finsetSum fun k hk ↦ (hterm k hk).1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ (hterm k hk).2.symm
  rw [hsum_eq]; congr 1
  rw [intervalIntegral.integral_of_le hlam, intervalIntegral.integral_of_le hlam]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  have hfilter : (Finset.Icc 1 N).filter (fun k ↦ eigenvalue Ω B k < t) =
      Finset.Icc 1 (countingLt Ω B t) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hk1, _⟩, hkt⟩ ↦ ⟨hk1,
      (eigenvalue_lt_iff_le_countingLt hne hfin B t hk1).mp hkt⟩,
      fun ⟨hk1, hkt⟩ ↦ ⟨⟨hk1, hkt.trans (countingLt_mono hne hfin B ht.2)⟩,
        (eigenvalue_lt_iff_le_countingLt hne hfin B t hk1).mpr hkt⟩⟩
  simp only [Finset.sum_boole, hfilter, Nat.card_Icc, add_tsub_cancel_right]

/-- **Magnetic Dirichlet Weyl Riesz-mean lower bound**: for any nonempty open set `Ω ⊆ ℝ²` of
finite Lebesgue measure, `B ∈ ℝ`, `γ > 0`, and `η > 0`, eventually as `λ → ∞`,
`R_γ(Ω, B, λ) ≥ (1 - η) (|Ω| / (4π(1 + γ))) λ^{1 + γ}`. -/
theorem rieszMean_eventually_ge_weyl_of_pos {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) (B : ℝ)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) :
    ∀ᶠ lam in Filter.atTop,
      (1 - η) * (1 / (4 * Real.pi * (1 + γ))) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ) ≤
        rieszMean Ω B γ lam := by
  by_cases hη1 : 1 ≤ η
  · refine eventually_atTop.mpr ⟨0, fun lam hlam ↦ ?_⟩
    have h1 : 1 - η ≤ 0 := by linarith
    have h2 : 0 ≤ (1 / (4 * Real.pi * (1 + γ))) *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ) :=
      mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) (Real.rpow_nonneg hlam _)
    simpa only [mul_assoc] using
      (mul_nonpos_of_nonpos_of_nonneg h1 h2).trans (rieszMean_nonneg Ω B γ lam)
  push Not at hη1
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hV_pos : 0 < V := ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
  obtain ⟨T₀', hT₀'⟩ := eventually_atTop.mp
    (countingLt_eventually_ge_weyl_lower hne hfin B (half_pos hη))
  set T₀ : ℝ := max T₀' 1
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hratio_lim : Tendsto (fun lam : ℝ ↦ (1 - T₀ / lam) ^ γ) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun lam : ℝ ↦ 1 - T₀ / lam) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hdiv
    simpa using hdiv.rpow_const (Or.inl one_ne_zero)
  have hratio_lt : (1 - η) / (1 - η / 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨T₁, hT₁⟩ :=
    Filter.eventually_atTop.mp (hratio_lim.eventually (eventually_ge_nhds hratio_lt))
  refine eventually_atTop.mpr ⟨max T₀ T₁, fun lam hlam ↦ ?_⟩
  have hT₀_le : T₀ ≤ lam := (le_max_left _ _).trans hlam
  have hT₁_le : T₁ ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le hT₀_pos hT₀_le
  rw [rieszMean_eq_mul_integral_countingLt hne hfin B hγ hlam_pos.le]
  let N := countingLt Ω B lam
  have hint_full : IntervalIntegrable (fun t ↦ (lam - t) ^ (γ - 1) * (countingLt Ω B t : ℝ))
      volume 0 lam := by
    have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
        IntervalIntegrable
          (fun t ↦ (lam - t) ^ (γ - 1) * (if eigenvalue Ω B k < t then (1 : ℝ) else 0))
          volume 0 lam := by
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hlt := (eigenvalue_lt_iff_le_countingLt hne hfin B lam hk1).mpr
        (Finset.mem_Icc.mp hk).2
      exact (intervalIntegral_sub_rpow_indicator hγ (eigenvalue_nonneg Ω B k) hlt.le).1
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ k ∈ Finset.Icc 1 N,
        (lam - t) ^ (γ - 1) * (if eigenvalue Ω B k < t then (1 : ℝ) else 0)) volume 0 lam :=
      (IntervalIntegrable.sum (Finset.Icc 1 N) hterm).congr_ae
        (Eventually.of_forall fun t ↦ Finset.sum_apply t (Finset.Icc 1 N) _)
    refine hsum_int.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hlam_pos.le] at ht
    rw [← Finset.mul_sum]; congr 1
    have hfilter : (Finset.Icc 1 N).filter (fun k ↦ eigenvalue Ω B k < t) =
        Finset.Icc 1 (countingLt Ω B t) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hk1, _⟩, hkt⟩ ↦ ⟨hk1,
        (eigenvalue_lt_iff_le_countingLt hne hfin B t hk1).mp hkt⟩,
        fun ⟨hk1, hkt⟩ ↦ ⟨⟨hk1, hkt.trans (countingLt_mono hne hfin B ht.2)⟩,
          (eigenvalue_lt_iff_le_countingLt hne hfin B t hk1).mpr hkt⟩⟩
    simp only [Finset.sum_boole, hfilter, Nat.card_Icc, add_tsub_cancel_right]
  have hint_0T : IntervalIntegrable (fun t ↦ (lam - t) ^ (γ - 1) * (countingLt Ω B t : ℝ))
      volume 0 T₀ :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le hlam_pos.le]; exact ⟨hT₀_pos.le, hT₀_le⟩))
  have hint_Tlam : IntervalIntegrable (fun t ↦ (lam - t) ^ (γ - 1) * (countingLt Ω B t : ℝ))
      volume T₀ lam :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le hlam_pos.le]; exact ⟨hT₀_pos.le, hT₀_le⟩))
  have h0T_nn : 0 ≤ ∫ t in (0 : ℝ)..T₀, (lam - t) ^ (γ - 1) * (countingLt Ω B t : ℝ) := by
    refine intervalIntegral.integral_nonneg hT₀_pos.le fun t ht ↦ ?_
    exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.2, hT₀_le]) _) (Nat.cast_nonneg _)
  have hsplit_int : ∫ t in T₀..lam, (lam - t) ^ (γ - 1) * (countingLt Ω B t : ℝ) ≤
      ∫ t in (0 : ℝ)..lam, (lam - t) ^ (γ - 1) * (countingLt Ω B t : ℝ) := by
    have := (intervalIntegral.integral_add_adjacent_intervals hint_0T hint_Tlam).symm
    linarith
  set c := (1 - η / 2) * (1 / (4 * Real.pi)) * V
  have h1_η2 : 0 < 1 - η / 2 := by linarith
  have hc_pos : 0 < c := by positivity
  have hint_pow1 : IntervalIntegrable (fun t ↦ (lam - t) ^ (γ - 1)) volume T₀ lam := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume (lam - lam) (lam - T₀) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    exact (by simpa [sub_sub_cancel] using h0.comp_sub_left lam :
      IntervalIntegrable _ volume lam T₀).symm
  have hint_lin : IntervalIntegrable (fun t ↦ (lam - t) ^ (γ - 1) * t) volume T₀ lam :=
    hint_pow1.mul_continuousOn continuousOn_id
  have hint_rhs : IntervalIntegrable (fun t ↦ (lam - t) ^ (γ - 1) * (c * t)) volume T₀ lam := by
    simpa [mul_left_comm, mul_assoc] using hint_lin.const_mul c
  have hlower_int : ∫ t in T₀..lam, (lam - t) ^ (γ - 1) * (c * t) ≤
      ∫ t in T₀..lam, (lam - t) ^ (γ - 1) * (countingLt Ω B t : ℝ) := by
    refine intervalIntegral.integral_mono_on hT₀_le hint_rhs hint_Tlam fun t ht ↦ ?_
    refine mul_le_mul_of_nonneg_left (hT₀' t ((le_max_left T₀' 1).trans ht.1))
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
  have heval_lin : ∫ t in T₀..lam, (lam - t) ^ (γ - 1) * t =
      lam * ((lam - T₀) ^ γ / γ) - (lam - T₀) ^ (γ + 1) / (γ + 1) := by
    have hint_pow2 : IntervalIntegrable (fun t ↦ (lam - t) ^ γ) volume T₀ lam := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ γ) volume (lam - lam) (lam - T₀) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (by simpa [sub_sub_cancel] using h0.comp_sub_left lam :
        IntervalIntegrable _ volume lam T₀).symm
    have hIoo : ∫ t in T₀..lam, (lam - t) ^ (γ - 1) * t =
        ∫ t in T₀..lam, (lam * (lam - t) ^ (γ - 1) - (lam - t) ^ γ) := by
      rw [intervalIntegral.integral_of_le hT₀_le, intervalIntegral.integral_of_le hT₀_le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hpos : 0 < lam - t := sub_pos.mpr ht.2
      have h1 : (lam - t) ^ (γ - 1) * (lam - t) = (lam - t) ^ γ := by
        rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
      calc (lam - t) ^ (γ - 1) * t
          = lam * (lam - t) ^ (γ - 1) - (lam - t) ^ (γ - 1) * (lam - t) := by ring
        _ = lam * (lam - t) ^ (γ - 1) - (lam - t) ^ γ := by rw [h1]
    rw [hIoo, intervalIntegral.integral_sub (hint_pow1.const_mul lam) hint_pow2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (γ - 1)) lam, sub_self,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hγ.ne', sub_zero,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ γ) lam, sub_self,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : γ + 1 ≠ 0), sub_zero]
  have heval_rhs : ∫ t in T₀..lam, (lam - t) ^ (γ - 1) * (c * t) =
      c * (lam * ((lam - T₀) ^ γ / γ) - (lam - T₀) ^ (γ + 1) / (γ + 1)) := by
    have hfun : (fun t ↦ (lam - t) ^ (γ - 1) * (c * t)) =
        fun t ↦ c * ((lam - t) ^ (γ - 1) * t) := funext fun t ↦ by ring
    rw [hfun, intervalIntegral.integral_const_mul, heval_lin]
  have hdrop : (lam - T₀) ^ γ * lam / (γ * (γ + 1)) ≤
      lam * ((lam - T₀) ^ γ / γ) - (lam - T₀) ^ (γ + 1) / (γ + 1) := by
    have hrpow : (lam - T₀) ^ (γ + 1) = (lam - T₀) ^ γ * (lam - T₀) :=
      Real.rpow_add_one' (sub_nonneg.mpr hT₀_le) (by linarith)
    rw [hrpow]
    have hdiff : lam * ((lam - T₀) ^ γ / γ) - (lam - T₀) ^ γ * (lam - T₀) / (γ + 1) -
        (lam - T₀) ^ γ * lam / (γ * (γ + 1)) =
        (lam - T₀) ^ γ * (T₀ * γ) / (γ * (γ + 1)) := by field_simp; ring
    have hnn : 0 ≤ (lam - T₀) ^ γ * (T₀ * γ) / (γ * (γ + 1)) :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hT₀_le) _)
        (mul_nonneg hT₀_pos.le hγ.le)) (by positivity)
    linarith
  have hpow_fact : (1 - T₀ / lam) ^ γ * lam ^ (1 + γ) = (lam - T₀) ^ γ * lam := by
    have hsub_eq : (1 - T₀ / lam) * lam = lam - T₀ := by field_simp
    have h1 : 0 ≤ 1 - T₀ / lam := sub_nonneg.mpr ((div_le_one hlam_pos).mpr hT₀_le)
    rw [add_comm 1 γ, Real.rpow_add_one hlam_pos.ne', ← mul_assoc,
      ← Real.mul_rpow h1 hlam_pos.le, hsub_eq]
  have hratio_ge := hT₁ lam hT₁_le
  have hchain : (1 - η) * (1 / (4 * Real.pi * (1 + γ))) * V * lam ^ (1 + γ) ≤
      γ * (c * ((lam - T₀) ^ γ * lam / (γ * (γ + 1)))) := by
    have hlhs : (1 - η) * (1 / (4 * Real.pi * (1 + γ))) * V * lam ^ (1 + γ) =
        ((1 - η) / (1 - η / 2)) *
          ((1 - η / 2) * (1 / (4 * Real.pi * (1 + γ))) * V * lam ^ (1 + γ)) := by
      have hne1 : 1 - η / 2 ≠ 0 := h1_η2.ne'
      have hne2 : 2 - η ≠ 0 := by linarith
      field_simp
    have hrhs : γ * (c * ((lam - T₀) ^ γ * lam / (γ * (γ + 1)))) =
        (1 - T₀ / lam) ^ γ *
          ((1 - η / 2) * (1 / (4 * Real.pi * (1 + γ))) * V * lam ^ (1 + γ)) := by
      dsimp only [c]; rw [← hpow_fact]; field_simp; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hratio_ge (by positivity)
  refine hchain.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hγ.le
  refine (mul_le_mul_of_nonneg_left hdrop hc_pos.le).trans ?_
  rw [← heval_rhs]
  exact hlower_int.trans hsplit_int

end BoxComparisonAndWeylLower

end MagneticDirichlet
