/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.EllipticBootstrap
public import PaperLib.Geometry.ComplexGeometricAnalysis.YauThirdOrder

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Wirtinger Hessian, Real Hessian Bridge, and Jacobi Linearization of `log det`

This module provides the complex-to-real Hessian algebra and linear algebra needed for both the
smooth nonlinear elliptic bootstrap (`YauBootstrap`) and the continuity method (`YauContinuity`):

1. **Wirtinger Hessian and holomorphic pullback** (`wirtHess`, `wirtHess_isHermitian`,
   `wirtHess_comp_holo`): expresses `2 ∂_{ā} ∂_b f` in terms of `fderiv ℝ (fderiv ℝ f)` and proves
   that `wirtHess (f ∘ Φ) z = Jᴴ * wirtHess f (Φ z) * J` for `C²` real `f` and `C²` holomorphic `Φ`.
2. **Real Euclidean Hessian bridge** (`euclidToComplex`, `hermOfRealHess`, `hermOfRealHessCLM`,
   `hermOfRealHess_hessMat_eq_wirtHess`, `hermOfRealHess_outerProd`): identifies `wirtHess f`
   with a symmetrized real-linear image of the real `2n × 2n` Hessian `hessMat`.
3. **PosDef openness, Jacobi formula, and ellipticity** (`exists_posDef_of_norm_sub_lt`,
   `contDiff_matrix_det`, `hasDerivAt_det_one_add_smul`, `fderiv_matrix_det_apply`, `traceReCLM`,
   `hasFDerivAt_log_det_re_one`, `posDef_linearization_logDet`): proves openness of Hermitian
   positive definite matrices, `D(det)_A(B) = det(A) tr(A⁻¹ B)`, and strict ellipticity of
   `M ↦ log det(H + hermOfRealHess M)`.
-/

@[expose] public section
noncomputable section

open ContinuousLinearMap Finset Matrix Metric Set TopologicalSpace Topology
open scoped ComplexOrder ContDiff Manifold Matrix Matrix.Norms.Elementwise NNReal
  TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Wirtinger Hessian and holomorphic pullback -/

section WirtingerHessian

variable {n : ℕ}

/-- The Wirtinger Hessian matrix `(wirtHess f z)_{a b} = 2 ∂_{ā} ∂_b f(z)` of a real-valued
function `f : (Fin n → ℂ) → ℝ`. -/
def wirtHess (f : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦ 2 * wirtDelBar (fun w ↦ wirtDel (fun u ↦ (f u : ℂ)) w b) z a

@[simp]
theorem wirtHess_apply (f : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (a b : Fin n) :
    wirtHess f z a b = 2 * wirtDelBar (fun w ↦ wirtDel (fun u ↦ (f u : ℂ)) w b) z a :=
  rfl

theorem wirtHess_congr_of_eventuallyEq {f g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (h : f =ᶠ[𝓝 z] g) : wirtHess f z = wirtHess g z := by
  ext a b
  rw [wirtHess_apply, wirtHess_apply]
  congr 1
  refine wirtDelBar_congr_of_eventuallyEq ?_ a
  filter_upwards [h.eventually_nhds] with w hw
  exact wirtDel_congr_of_eventuallyEq (hw.mono fun u hu ↦ congrArg Complex.ofReal hu) b

theorem wirtHess_eq_hermMat_realIDelDelBar {U : Opens (Fin n → ℂ)}
    (φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) (z : U) :
    wirtHess (extZero (F := ℝ) (φ : U → ℝ)) z.val = hermMat (realIDelDelBar (Fin n → ℂ) φ) z := by
  ext a b
  rw [wirtHess_apply, hermMat_realIDelDelBar]

/-- Express `wirtHess f z` directly in terms of the second Fréchet derivative `D² f(z)`. -/
theorem wirtHess_eq_fderiv_fderiv {f : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (a b : Fin n) :
    wirtHess f z a b =
      ((2⁻¹ : ℝ) * (fderiv ℝ (fderiv ℝ f) z (stdReVec a) (stdReVec b) +
          fderiv ℝ (fderiv ℝ f) z (stdImVec a) (stdImVec b)) : ℂ) +
        Complex.I * ((2⁻¹ : ℝ) * (fderiv ℝ (fderiv ℝ f) z (stdImVec a) (stdReVec b) -
          fderiv ℝ (fderiv ℝ f) z (stdReVec a) (stdImVec b)) : ℂ) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 (u v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v :=
    congrArg (fun L ↦ L u)
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hD.hasFDerivAt).fderiv
  rw [wirtHess_apply, two_mul_wirtDelBar_wirtDel_ofReal hf a b,
    h2 (stdReVec a) (stdReVec b), h2 (stdImVec a) (stdImVec b),
    h2 (stdImVec a) (stdReVec b), h2 (stdReVec a) (stdImVec b)]

/-- The Wirtinger Hessian of a `C²` real function is Hermitian. -/
theorem wirtHess_isHermitian {f : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) : (wirtHess f z).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, wirtHess_eq_fderiv_fderiv hf b a,
    wirtHess_eq_fderiv_fderiv hf a b]
  have hsymm := (hf.isSymmSndFDerivAt (by simp)).eq
  rw [hsymm (stdReVec b) (stdReVec a), hsymm (stdImVec b) (stdImVec a),
    hsymm (stdImVec b) (stdReVec a), hsymm (stdReVec b) (stdImVec a)]
  apply Complex.ext
  · simp
  · simp; ring

theorem wirtHess_zero (z : Fin n → ℂ) : wirtHess (fun _ : Fin n → ℂ ↦ (0 : ℝ)) z = 0 := by
  ext a b
  rw [wirtHess_eq_fderiv_fderiv contDiffAt_const a b]
  have h1 : fderiv ℝ (fun _ : Fin n → ℂ ↦ (0 : ℝ)) = 0 := by
    ext w v; simp
  rw [h1]
  have h2 : fderiv ℝ (0 : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ) z = 0 := by
    change fderiv ℝ (fun _ : Fin n → ℂ ↦ (0 : (Fin n → ℂ) →L[ℝ] ℝ)) z = 0
    exact fderiv_const_apply 0
  rw [h2]
  simp

theorem wirtHess_add {f g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) :
    wirtHess (fun w ↦ f w + g w) z = wirtHess f z + wirtHess g z := by
  have hf1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
    (hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun w hw ↦ hw.differentiableAt (by simp)
  have hg1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ g w :=
    (hg.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun w hw ↦ hw.differentiableAt (by simp)
  have hfd_ev : fderiv ℝ (fun w ↦ f w + g w) =ᶠ[𝓝 z] fun w ↦ fderiv ℝ f w + fderiv ℝ g w := by
    filter_upwards [hf1, hg1] with w hfw hgw
    exact fderiv_fun_add hfw hgw
  have hD2 : fderiv ℝ (fderiv ℝ (fun w ↦ f w + g w)) z =
      fderiv ℝ (fderiv ℝ f) z + fderiv ℝ (fderiv ℝ g) z := by
    rw [hfd_ev.fderiv_eq]
    exact fderiv_fun_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  ext a b
  rw [Matrix.add_apply, wirtHess_eq_fderiv_fderiv (hf.add hg) a b,
    wirtHess_eq_fderiv_fderiv hf a b, wirtHess_eq_fderiv_fderiv hg a b, hD2]
  simp only [add_apply, Complex.ofReal_add]
  ring

theorem wirtHess_const_smul (c : ℝ) {f : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    wirtHess (fun w ↦ c * f w) z = (c : ℂ) • wirtHess f z := by
  have hf1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w :=
    (hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun w hw ↦ hw.differentiableAt (by simp)
  have hfd_ev : fderiv ℝ (fun w ↦ c * f w) =ᶠ[𝓝 z] fun w ↦ c • fderiv ℝ f w := by
    filter_upwards [hf1] with w hfw
    exact fderiv_const_mul hfw c
  have hD2 : fderiv ℝ (fderiv ℝ (fun w ↦ c * f w)) z = c • fderiv ℝ (fderiv ℝ f) z := by
    rw [hfd_ev.fderiv_eq]
    exact fderiv_const_smul
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) c
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, wirtHess_eq_fderiv_fderiv (contDiffAt_const.mul hf) a b,
    wirtHess_eq_fderiv_fderiv hf a b, hD2]
  simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- Sesquilinear Hermitian form associated to a continuous `ℝ`-bilinear form `Q` on `ℂ^n`. -/
private def sesqOfBilin (Q : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ)
    (u v : Fin n → ℂ) : ℂ :=
  ((2⁻¹ : ℝ) * (Q u v + Q (Complex.I • u) (Complex.I • v)) : ℂ) +
    Complex.I * ((2⁻¹ : ℝ) * (Q (Complex.I • u) v - Q u (Complex.I • v)) : ℂ)

private lemma sesqOfBilin_add_left (Q : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ)
    (u₁ u₂ v : Fin n → ℂ) :
    sesqOfBilin Q (u₁ + u₂) v = sesqOfBilin Q u₁ v + sesqOfBilin Q u₂ v := by
  simp only [sesqOfBilin, smul_add, map_add, add_apply, Complex.ofReal_add]
  ring

private lemma sesqOfBilin_add_right (Q : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ)
    (u v₁ v₂ : Fin n → ℂ) :
    sesqOfBilin Q u (v₁ + v₂) = sesqOfBilin Q u v₁ + sesqOfBilin Q u v₂ := by
  simp only [sesqOfBilin, smul_add, map_add, Complex.ofReal_add]
  ring

private lemma sesqOfBilin_smul_left (Q : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ)
    (c : ℂ) (u v : Fin n → ℂ) :
    sesqOfBilin Q (c • u) v = star c * sesqOfBilin Q u v := by
  have hc : c • u = c.re • u + c.im • (Complex.I • u) := by
    ext k
    simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
    apply Complex.ext <;> simp; ring
  have hIc : Complex.I • (c • u) = (-c.im) • u + c.re • (Complex.I • u) := by
    ext k
    simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
    apply Complex.ext <;> simp; ring
  dsimp only [sesqOfBilin]
  rw [hIc, hc]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  apply Complex.ext
  · simp; ring
  · simp; ring

private lemma sesqOfBilin_smul_right (Q : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ)
    (c : ℂ) (u v : Fin n → ℂ) :
    sesqOfBilin Q u (c • v) = c * sesqOfBilin Q u v := by
  have hc : c • v = c.re • v + c.im • (Complex.I • v) := by
    ext k
    simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
    apply Complex.ext <;> simp; ring
  have hIc : Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
    ext k
    simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_neg]
    apply Complex.ext <;> simp; ring
  dsimp only [sesqOfBilin]
  rw [hIc, hc]
  simp only [map_add, map_smul, smul_eq_mul]
  apply Complex.ext
  · simp; ring
  · simp; ring

private lemma sesqOfBilin_sum_left {ι : Type*} (s : Finset ι)
    (Q : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) (u : ι → Fin n → ℂ) (v : Fin n → ℂ) :
    sesqOfBilin Q (∑ i ∈ s, u i) v = ∑ i ∈ s, sesqOfBilin Q (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sesqOfBilin]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sesqOfBilin_add_left, ih]

private lemma sesqOfBilin_sum_right {ι : Type*} (s : Finset ι)
    (Q : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) →L[ℝ] ℝ) (u : Fin n → ℂ) (v : ι → Fin n → ℂ) :
    sesqOfBilin Q u (∑ i ∈ s, v i) = ∑ i ∈ s, sesqOfBilin Q u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sesqOfBilin]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sesqOfBilin_add_right, ih]

/-- **Holomorphic pullback law for the Wirtinger Hessian**: for any `C²` real function `f` and
`C²` holomorphic map `Φ`, `wirtHess (f ∘ Φ) z = Jᴴ * wirtHess f (Φ z) * J`, where `J` is the
complex Jacobian matrix `J_{r a} = (DΦ(z) e_a)_r`. -/
theorem wirtHess_comp_holo {f : (Fin n → ℂ) → ℝ} {Φ : (Fin n → ℂ) → (Fin n → ℂ)}
    {z : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f (Φ z)) (hΦ : ContDiffAt ℂ 2 Φ z) :
    let J : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun r a ↦ fderiv ℝ Φ z (stdReVec a) r
    wirtHess (f ∘ Φ) z = Jᴴ * wirtHess f (Φ z) * J := by
  intro J
  have hΦR : ContDiffAt ℝ 2 Φ z := hΦ.restrict_scalars ℝ
  have hfΦ : ContDiffAt ℝ 2 (f ∘ Φ) z := hf.comp z hΦR
  have hf1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f (Φ w) :=
    hΦR.continuousAt.eventually
      ((hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun y hy ↦ hy.differentiableAt (by simp))
  have hΦ1C : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ Φ w :=
    (hΦ.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun w hw ↦ hw.differentiableAt (by simp)
  have hDΦ_C : DifferentiableAt ℂ (fderiv ℂ Φ) z :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD2f : DifferentiableAt ℝ (fderiv ℝ f) (Φ z) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := fderiv ℂ Φ z
  let B : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) := fderiv ℂ (fderiv ℂ Φ) z
  have hL_eq : fderiv ℝ Φ z = L.restrictScalars ℝ :=
    ((hΦ.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv
  have hD2_apply (u v : Fin n → ℂ) :
      fderiv ℝ (fderiv ℝ (f ∘ Φ)) z u v =
        fderiv ℝ (fderiv ℝ f) (Φ z) (L u) (L v) + fderiv ℝ f (Φ z) (B u v) := by
    have hD2_ev : (fun w ↦ fderiv ℝ (f ∘ Φ) w v) =ᶠ[𝓝 z]
        fun w ↦ fderiv ℝ f (Φ w) (fderiv ℂ Φ w v) := by
      filter_upwards [hf1, hΦ1C] with w hfw hΦw
      have hfd := (hfw.hasFDerivAt.comp w (hΦw.hasFDerivAt.restrictScalars ℝ)).fderiv
      rw [hfd]
      rfl
    have hlhs : fderiv ℝ (fderiv ℝ (f ∘ Φ)) z u v =
        fderiv ℝ (fun w ↦ fderiv ℝ (f ∘ Φ) w v) z u := by
      have hDfΦ : DifferentiableAt ℝ (fderiv ℝ (f ∘ Φ)) z :=
        (hfΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      exact (congrArg (fun M ↦ M u)
        ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hDfΦ.hasFDerivAt).fderiv).symm
    have h1 : HasFDerivAt (fun w ↦ fderiv ℝ f (Φ w))
        ((fderiv ℝ (fderiv ℝ f) (Φ z)).comp (L.restrictScalars ℝ)) z :=
      hD2f.hasFDerivAt.comp z ((hΦ.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ)
    have h2 : HasFDerivAt (fun w ↦ fderiv ℂ Φ w v)
        (((ContinuousLinearMap.apply ℂ (Fin n → ℂ) v).comp B).restrictScalars ℝ) z :=
      ((ContinuousLinearMap.apply ℂ (Fin n → ℂ) v).hasFDerivAt.comp z
        hDΦ_C.hasFDerivAt).restrictScalars ℝ
    have hclm := h1.clm_apply h2
    rw [hlhs, hD2_ev.fderiv_eq, hclm.fderiv]
    exact add_comm _ _
  have hB_cancel1 (u v : Fin n → ℂ) :
      B u v + B (Complex.I • u) (Complex.I • v) = 0 := by
    have h1 : B (Complex.I • u) (Complex.I • v) = Complex.I • (Complex.I • B u v) := by
      rw [map_smul, map_smul, smul_apply]
    rw [h1, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]
  have hB_cancel2 (u v : Fin n → ℂ) :
      B (Complex.I • u) v - B u (Complex.I • v) = 0 := by
    have h1 : B (Complex.I • u) v = Complex.I • B u v := by
      rw [map_smul, smul_apply]
    rw [h1, map_smul, sub_self]
  have hL_expand (a : Fin n) : L (stdReVec a) = ∑ r : Fin n, J r a • stdReVec r := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, J, Matrix.of_apply, hL_eq]
    change L (stdReVec a) k = ∑ r : Fin n, L (stdReVec a) r * stdReVec r k
    rw [Finset.sum_eq_single k]
    · simp [stdReVec_apply]
    · intro r _ hr; simp [stdReVec_apply, Ne.symm hr]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  ext a b
  rw [wirtHess_eq_fderiv_fderiv hfΦ a b,
    show stdImVec a = Complex.I • stdReVec a from (I_smul_stdReVec a).symm,
    show stdImVec b = Complex.I • stdReVec b from (I_smul_stdReVec b).symm,
    hD2_apply, hD2_apply, hD2_apply, hD2_apply]
  have hre_B : fderiv ℝ f (Φ z) (B (stdReVec a) (stdReVec b)) +
      fderiv ℝ f (Φ z) (B (Complex.I • stdReVec a) (Complex.I • stdReVec b)) = 0 := by
    rw [← map_add, hB_cancel1, map_zero]
  have him_B : fderiv ℝ f (Φ z) (B (Complex.I • stdReVec a) (stdReVec b)) -
      fderiv ℝ f (Φ z) (B (stdReVec a) (Complex.I • stdReVec b)) = 0 := by
    rw [← map_sub, hB_cancel2, map_zero]
  have hLa : L (Complex.I • stdReVec a) = Complex.I • L (stdReVec a) := map_smul L _ _
  have hLb : L (Complex.I • stdReVec b) = Complex.I • L (stdReVec b) := map_smul L _ _
  have hlhs_eq :
      ((2⁻¹ : ℝ) * (fderiv ℝ (fderiv ℝ f) (Φ z) (L (stdReVec a)) (L (stdReVec b)) +
          fderiv ℝ f (Φ z) (B (stdReVec a) (stdReVec b)) +
        (fderiv ℝ (fderiv ℝ f) (Φ z) (L (Complex.I • stdReVec a)) (L (Complex.I • stdReVec b)) +
          fderiv ℝ f (Φ z) (B (Complex.I • stdReVec a) (Complex.I • stdReVec b)))) : ℂ) +
      Complex.I * ((2⁻¹ : ℝ) * (
          fderiv ℝ (fderiv ℝ f) (Φ z) (L (Complex.I • stdReVec a)) (L (stdReVec b)) +
            fderiv ℝ f (Φ z) (B (Complex.I • stdReVec a) (stdReVec b)) -
          (fderiv ℝ (fderiv ℝ f) (Φ z) (L (stdReVec a)) (L (Complex.I • stdReVec b)) +
            fderiv ℝ f (Φ z) (B (stdReVec a) (Complex.I • stdReVec b)))) : ℂ) =
      sesqOfBilin (fderiv ℝ (fderiv ℝ f) (Φ z)) (L (stdReVec a)) (L (stdReVec b)) := by
    have h1 : fderiv ℝ (fderiv ℝ f) (Φ z) (L (stdReVec a)) (L (stdReVec b)) +
        fderiv ℝ f (Φ z) (B (stdReVec a) (stdReVec b)) +
        (fderiv ℝ (fderiv ℝ f) (Φ z) (L (Complex.I • stdReVec a)) (L (Complex.I • stdReVec b)) +
          fderiv ℝ f (Φ z) (B (Complex.I • stdReVec a) (Complex.I • stdReVec b))) =
        fderiv ℝ (fderiv ℝ f) (Φ z) (L (stdReVec a)) (L (stdReVec b)) +
        fderiv ℝ (fderiv ℝ f) (Φ z) (Complex.I • L (stdReVec a)) (Complex.I • L (stdReVec b)) := by
      rw [hLa, hLb]; linarith
    have h2 : fderiv ℝ (fderiv ℝ f) (Φ z) (L (Complex.I • stdReVec a)) (L (stdReVec b)) +
        fderiv ℝ f (Φ z) (B (Complex.I • stdReVec a) (stdReVec b)) -
        (fderiv ℝ (fderiv ℝ f) (Φ z) (L (stdReVec a)) (L (Complex.I • stdReVec b)) +
          fderiv ℝ f (Φ z) (B (stdReVec a) (Complex.I • stdReVec b))) =
        fderiv ℝ (fderiv ℝ f) (Φ z) (Complex.I • L (stdReVec a)) (L (stdReVec b)) -
        fderiv ℝ (fderiv ℝ f) (Φ z) (L (stdReVec a)) (Complex.I • L (stdReVec b)) := by
      rw [hLa, hLb]; linarith
    have h1c := congrArg Complex.ofReal h1
    have h2c := congrArg Complex.ofReal h2
    push_cast at h1c h2c
    dsimp only [sesqOfBilin]
    rw [h1c, h2c]
  simp only [Complex.ofReal_add] at hlhs_eq ⊢
  rw [hlhs_eq, hL_expand a, hL_expand b, sesqOfBilin_sum_left]
  simp_rw [sesqOfBilin_sum_right, sesqOfBilin_smul_left, sesqOfBilin_smul_right]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hws : sesqOfBilin (fderiv ℝ (fderiv ℝ f) (Φ z)) (stdReVec r) (stdReVec s) =
      wirtHess f (Φ z) r s := by
    rw [wirtHess_eq_fderiv_fderiv hf r s, sesqOfBilin, I_smul_stdReVec r, I_smul_stdReVec s]
  rw [hws]
  ring

end WirtingerHessian

/-! ### Part 2: Real Euclidean Hessian bridge -/

section RealEuclideanBridge

/-- Interleaved `ℝ`-linear equivalence `ℝ^{2n} ≃L[ℝ] ℂ^n` mapping `(x_0, y_0, …, x_{n-1}, y_{n-1})`
to `(x_0 + i y_0, …, x_{n-1} + i y_{n-1})`. -/
def euclidToComplex (n : ℕ) : EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x a ↦ ⟨x ⟨2 * a.val, by omega⟩, x ⟨2 * a.val + 1, by omega⟩⟩
      invFun := fun z ↦ WithLp.toLp 2 fun i : Fin (2 * n) ↦
        if i.val % 2 = 0 then (z ⟨i.val / 2, by omega⟩).re else (z ⟨i.val / 2, by omega⟩).im
      map_add' := fun x y ↦ by funext a; apply Complex.ext <;> rfl
      map_smul' := fun c x ↦ by funext a; apply Complex.ext <;> simp
      left_inv := fun x ↦ by
        ext i
        dsimp only
        by_cases h : i.val % 2 = 0
        · simp only [h, ↓reduceIte]
          exact congrArg x (Fin.ext (by dsimp only; omega))
        · simp only [h, ↓reduceIte]
          exact congrArg x (Fin.ext (by dsimp only; omega))
      right_inv := fun z ↦ by
        funext a
        apply Complex.ext
        · simp [Nat.mul_div_right _ (by omega : 0 < 2)]
        · have hdiv : (2 * a.val + 1) / 2 = a.val := by omega
          simp [hdiv] }

@[simp]
theorem euclidToComplex_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) (a : Fin n) :
    euclidToComplex n x a = ⟨x ⟨2 * a.val, by omega⟩, x ⟨2 * a.val + 1, by omega⟩⟩ :=
  rfl

@[simp]
theorem euclidToComplex_single_even {n : ℕ} (a : Fin n) :
    euclidToComplex n (EuclideanSpace.single (⟨2 * a.val, by omega⟩ : Fin (2 * n)) (1 : ℝ)) =
      stdReVec a := by
  ext k
  apply Complex.ext
  · simp only [euclidToComplex_apply, EuclideanSpace.single, PiLp.single_apply, stdReVec_apply]
    by_cases hka : k = a
    · subst hka; simp
    · have hne : (⟨2 * k.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * a.val, by omega⟩ := by
        intro h; apply hka; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [hka, hne]
  · simp only [euclidToComplex_apply, EuclideanSpace.single, PiLp.single_apply, stdReVec_apply]
    have hne : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * a.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    by_cases hka : k = a <;> simp [hka, hne]

@[simp]
theorem euclidToComplex_single_odd {n : ℕ} (a : Fin n) :
    euclidToComplex n (EuclideanSpace.single (⟨2 * a.val + 1, by omega⟩ : Fin (2 * n)) (1 : ℝ)) =
      stdImVec a := by
  ext k
  apply Complex.ext
  · simp only [euclidToComplex_apply, EuclideanSpace.single, PiLp.single_apply, stdImVec_apply]
    have hne : (⟨2 * k.val, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * a.val + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    by_cases hka : k = a <;> simp [hka, hne]
  · simp only [euclidToComplex_apply, EuclideanSpace.single, PiLp.single_apply, stdImVec_apply]
    by_cases hka : k = a
    · subst hka; simp
    · have hne : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * a.val + 1, by omega⟩ := by
        intro h; apply hka; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
      simp [hka, hne]

/-- Symmetrized Hermitian complex `n × n` matrix extracted from a real `2n × 2n` Hessian table.
Symmetrization guarantees that `hermOfRealHess M` is Hermitian for every `M`, not only symmetric
ones, so its linearization is automatically symmetric in `(i, j)`. -/
def hermOfRealHess {n : ℕ} (M : Fin (2 * n) → Fin (2 * n) → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦
    ((4⁻¹ : ℝ) * (M ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩ +
        M ⟨2 * b.val, by omega⟩ ⟨2 * a.val, by omega⟩ +
        M ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val + 1, by omega⟩ +
        M ⟨2 * b.val + 1, by omega⟩ ⟨2 * a.val + 1, by omega⟩) : ℂ) +
      Complex.I * ((4⁻¹ : ℝ) * (M ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val, by omega⟩ +
        M ⟨2 * b.val, by omega⟩ ⟨2 * a.val + 1, by omega⟩ -
        M ⟨2 * a.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩ -
        M ⟨2 * b.val + 1, by omega⟩ ⟨2 * a.val, by omega⟩) : ℂ)

@[simp]
theorem hermOfRealHess_apply {n : ℕ} (M : Fin (2 * n) → Fin (2 * n) → ℝ) (a b : Fin n) :
    hermOfRealHess M a b =
      ((4⁻¹ : ℝ) * (M ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩ +
          M ⟨2 * b.val, by omega⟩ ⟨2 * a.val, by omega⟩ +
          M ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val + 1, by omega⟩ +
          M ⟨2 * b.val + 1, by omega⟩ ⟨2 * a.val + 1, by omega⟩) : ℂ) +
        Complex.I * ((4⁻¹ : ℝ) * (M ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val, by omega⟩ +
          M ⟨2 * b.val, by omega⟩ ⟨2 * a.val + 1, by omega⟩ -
          M ⟨2 * a.val, by omega⟩ ⟨2 * b.val + 1, by omega⟩ -
          M ⟨2 * b.val + 1, by omega⟩ ⟨2 * a.val, by omega⟩) : ℂ) :=
  rfl

/-- `hermOfRealHess` as a continuous `ℝ`-linear map. -/
def hermOfRealHessCLM (n : ℕ) :
    (Fin (2 * n) → Fin (2 * n) → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := hermOfRealHess
      map_add' := fun M N ↦ by
        ext a b
        simp only [hermOfRealHess_apply, Matrix.add_apply, Pi.add_apply, Complex.ofReal_add]
        ring
      map_smul' := fun c M ↦ by
        ext a b
        simp only [hermOfRealHess_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
        ring }

@[simp]
theorem hermOfRealHessCLM_apply (n : ℕ) (M : Fin (2 * n) → Fin (2 * n) → ℝ) :
    hermOfRealHessCLM n M = hermOfRealHess M :=
  rfl

theorem hermOfRealHess_isHermitian {n : ℕ} (M : Fin (2 * n) → Fin (2 * n) → ℝ) :
    (hermOfRealHess M).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, hermOfRealHess_apply, hermOfRealHess_apply]
  apply Complex.ext
  · simp; ring
  · simp; ring

theorem hermOfRealHess_transpose {n : ℕ} (M : Fin (2 * n) → Fin (2 * n) → ℝ) :
    hermOfRealHess (fun i j ↦ M j i) = hermOfRealHess M := by
  ext a b
  rw [hermOfRealHess_apply, hermOfRealHess_apply]
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- On the real Hessian `hessMat (f ∘ euclidToComplex n) x` of a `C²` function, `hermOfRealHess`
recovers `wirtHess f (euclidToComplex n x)` verbatim. -/
theorem hermOfRealHess_hessMat_eq_wirtHess {n : ℕ} {f : (Fin n → ℂ) → ℝ}
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hf : ContDiffAt ℝ 2 f (euclidToComplex n x)) :
    hermOfRealHess (TauCeti.PDE.hessMat (f ∘ euclidToComplex n) x) =
      wirtHess f (euclidToComplex n x) := by
  let L := euclidToComplex n
  have hD2_comp (u v : EuclideanSpace ℝ (Fin (2 * n))) :
      fderiv ℝ (fderiv ℝ (f ∘ L)) x u v = fderiv ℝ (fderiv ℝ f) (L x) (L u) (L v) := by
    have hf1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (L y) :=
      L.continuous.continuousAt.eventually
        ((hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun w hw ↦ hw.differentiableAt (by simp))
    have hfd_ev : fderiv ℝ (f ∘ L) =ᶠ[𝓝 x]
        fun y ↦ (fderiv ℝ f (L y)).comp L.toContinuousLinearMap := by
      filter_upwards [hf1] with y hfy
      exact (hfy.hasFDerivAt.comp y L.hasFDerivAt).fderiv
    have hD2f : DifferentiableAt ℝ (fderiv ℝ f) (L x) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hcompL := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (2 * n)))
      (Fin n → ℂ) ℝ).flip L.toContinuousLinearMap).hasFDerivAt.comp x
        (hD2f.hasFDerivAt.comp x L.hasFDerivAt)
    have hfd_eq : (fun y ↦ (fderiv ℝ f (L y)).comp L.toContinuousLinearMap) =
        ⇑((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (2 * n)))
          (Fin n → ℂ) ℝ).flip L.toContinuousLinearMap) ∘ fderiv ℝ f ∘ ⇑L := rfl
    rw [hfd_ev.fderiv_eq, hfd_eq, hcompL.fderiv]
    rfl
  have hsymm := (hf.isSymmSndFDerivAt (by simp)).eq
  dsimp only [L] at hD2_comp
  ext a b
  rw [hermOfRealHess_apply, wirtHess_eq_fderiv_fderiv hf a b]
  simp only [TauCeti.PDE.hessMat_apply, hD2_comp, euclidToComplex_single_even,
    euclidToComplex_single_odd]
  rw [hsymm (stdReVec b) (stdReVec a), hsymm (stdImVec b) (stdImVec a),
    hsymm (stdReVec b) (stdImVec a), hsymm (stdImVec b) (stdReVec a)]
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- Action of `hermOfRealHess` on a rank-one real outer product `v ⊗ v`. -/
theorem hermOfRealHess_outerProd {n : ℕ} (v : Fin (2 * n) → ℝ) (a b : Fin n) :
    hermOfRealHess (fun i j ↦ v i * v j) a b =
      ((2⁻¹ : ℝ) : ℂ) *
        (euclidToComplex n (WithLp.toLp 2 v) a *
          star (euclidToComplex n (WithLp.toLp 2 v) b)) := by
  rw [hermOfRealHess_apply, euclidToComplex_apply, euclidToComplex_apply]
  apply Complex.ext
  · simp; ring
  · simp; ring

end RealEuclideanBridge

/-! ### Part 3: PosDef openness, Jacobi derivative, and ellipticity of `log det` -/

section JacobiAndEllipticity

/-- Hermitian positive definite matrices are open in the Hermitian subspace: every `A.PosDef`
admits `δ > 0` such that every Hermitian `B` with `‖B - A‖ < δ` is still `PosDef`. -/
theorem exists_posDef_of_norm_sub_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosDef) :
    ∃ δ > 0, ∀ B : Matrix (Fin n) (Fin n) ℂ, B.IsHermitian → ‖B - A‖ < δ → B.PosDef := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun B hB _ ↦
      Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hB, fun v hv ↦ ?_⟩⟩
    exact absurd (Subsingleton.elim v 0) hv
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let hHerm := hA.isHermitian
  let c : ℝ := Finset.univ.inf' hne hHerm.eigenvalues
  have hc_pos : 0 < c := (Finset.lt_inf'_iff hne).2 fun j _ ↦ hA.eigenvalues_pos j
  have hA_ge (v : Fin n → ℂ) : c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
    let U : Matrix (Fin n) (Fin n) ℂ := hHerm.eigenvectorUnitary
    have hspec : A = U * Matrix.diagonal (fun j ↦ (hHerm.eigenvalues j : ℂ)) * star U := by
      have hs := hHerm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [U, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hs
    let w : Fin n → ℂ := star U *ᵥ v
    have hnorm : (star w ⬝ᵥ w).re = (star v ⬝ᵥ v).re := by
      have h1 : star w ⬝ᵥ w = star v ⬝ᵥ v := by
        change star (star U *ᵥ v) ⬝ᵥ (star U *ᵥ v) = star v ⬝ᵥ v
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
          ← Matrix.star_eq_conjTranspose, show U * star U = 1 from
            Unitary.mul_star_self_of_mem hHerm.eigenvectorUnitary.property, Matrix.vecMul_one]
      exact congrArg Complex.re h1
    have hquad : (star v ⬝ᵥ (A *ᵥ v)).re =
        ∑ j : Fin n, hHerm.eigenvalues j * (star (w j) * w j).re := by
      have hsw : star w = star v ᵥ* U := by
        dsimp only [w]
        rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      have h1 : star v ⬝ᵥ (A *ᵥ v) =
          star w ⬝ᵥ (Matrix.diagonal (fun j ↦ (hHerm.eigenvalues j : ℂ)) *ᵥ w) := by
        conv_lhs => rw [hspec]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← hsw]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hquad, ← hnorm]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hnn : 0 ≤ (star (w j) * w j).re := by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      positivity
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le hHerm.eigenvalues (Finset.mem_univ j)) hnn
  refine ⟨c / ((n : ℝ) + 1), by positivity, fun B hB hBA ↦ ?_⟩
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hB, fun v hv ↦ ?_⟩
  have hv_pos : 0 < (star v ⬝ᵥ v).re := by
    have hsum : (star v ⬝ᵥ v).re = ∑ a : Fin n, ‖v a‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum]
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin n, v a₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have h1 : 0 < ‖v a₀‖ ^ 2 := by positivity
    exact h1.trans_le (Finset.single_le_sum (f := fun a ↦ ‖v a‖ ^ 2)
      (fun a _ ↦ by positivity) (Finset.mem_univ a₀))
  have hpert : |(star v ⬝ᵥ ((B - A) *ᵥ v)).re| ≤ (n : ℝ) * ‖B - A‖ * (star v ⬝ᵥ v).re := by
    have hre_le : |(star v ⬝ᵥ ((B - A) *ᵥ v)).re| ≤ ‖star v ⬝ᵥ ((B - A) *ᵥ v)‖ :=
      Complex.abs_re_le_norm _
    have hsum_v : (star v ⬝ᵥ v).re = ∑ a : Fin n, ‖v a‖ ^ 2 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hcs : (∑ a : Fin n, ‖v a‖) ^ 2 ≤ (n : ℝ) * ∑ a : Fin n, ‖v a‖ ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun a ↦ ‖v a‖)
      simpa using h1
    have hbound : ‖star v ⬝ᵥ ((B - A) *ᵥ v)‖ ≤ ‖B - A‖ * (∑ a : Fin n, ‖v a‖) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      calc ‖∑ a : Fin n, ∑ b : Fin n, star (v a) * ((B - A) a b * v b)‖
          ≤ ∑ a : Fin n, ‖∑ b : Fin n, star (v a) * ((B - A) a b * v b)‖ := norm_sum_le _ _
        _ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖star (v a) * ((B - A) a b * v b)‖ :=
            Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _
        _ ≤ ∑ a : Fin n, ∑ b : Fin n, ‖B - A‖ * (‖v a‖ * ‖v b‖) := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
            rw [norm_mul, norm_mul, norm_star]
            have hentry : ‖(B - A) a b‖ ≤ ‖B - A‖ := Matrix.norm_apply_le_norm (B - A)
            have hnn : 0 ≤ ‖v a‖ * ‖v b‖ := by positivity
            calc ‖v a‖ * (‖(B - A) a b‖ * ‖v b‖)
                = ‖(B - A) a b‖ * (‖v a‖ * ‖v b‖) := by ring
              _ ≤ ‖B - A‖ * (‖v a‖ * ‖v b‖) := mul_le_mul_of_nonneg_right hentry hnn
        _ = ‖B - A‖ * (∑ a : Fin n, ‖v a‖) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
    calc |(star v ⬝ᵥ ((B - A) *ᵥ v)).re|
        ≤ ‖B - A‖ * (∑ a : Fin n, ‖v a‖) ^ 2 := hre_le.trans hbound
      _ ≤ ‖B - A‖ * ((n : ℝ) * ∑ a : Fin n, ‖v a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
      _ = (n : ℝ) * ‖B - A‖ * (star v ⬝ᵥ v).re := by rw [hsum_v]; ring
  have hB_im : (star v ⬝ᵥ (B *ᵥ v)).im = 0 := by
    have hstar : star (star v ⬝ᵥ (B *ᵥ v)) = star v ⬝ᵥ (B *ᵥ v) := by
      conv_lhs =>
        rw [star_dotProduct, star_star, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hB.eq]
    exact Complex.conj_eq_iff_im.mp hstar
  have hB_re : 0 < (star v ⬝ᵥ (B *ᵥ v)).re := by
    have hdiff : star v ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ (A *ᵥ v) + star v ⬝ᵥ ((B - A) *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    have hdiff_re : (star v ⬝ᵥ (B *ᵥ v)).re =
        (star v ⬝ᵥ (A *ᵥ v)).re + (star v ⬝ᵥ ((B - A) *ᵥ v)).re := by
      rw [hdiff, Complex.add_re]
    have hlt : (n : ℝ) * ‖B - A‖ < c := by
      have h1 : ‖B - A‖ * ((n : ℝ) + 1) < c := (lt_div_iff₀ (by positivity)).mp hBA
      nlinarith [norm_nonneg (B - A)]
    have hpert_lt : -(star v ⬝ᵥ ((B - A) *ᵥ v)).re < c * (star v ⬝ᵥ v).re := by
      have hneg := (abs_le.mp hpert).1
      nlinarith [mul_lt_mul_of_pos_right hlt hv_pos]
    linarith [hA_ge v]
  exact RCLike.pos_iff.mpr ⟨hB_re, hB_im⟩

/-- The complex determinant `Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ` is `ℝ`-smooth. -/
theorem contDiff_matrix_det (n : ℕ) :
    ContDiff ℝ ∞ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
  have hfun : (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, A (σ i) i :=
    funext fun A ↦ by rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ Fin n → ℂ) (σ i))).contDiff

/-- Derivative of `t ↦ det(1 + t X)` at `t = 0` is `tr(X)`. -/
theorem hasDerivAt_det_one_add_smul {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ ↦ (1 + (t : ℂ) • X).det) X.trace 0 := by
  have hfun : (fun t : ℝ ↦ (1 + (t : ℂ) • X).det) =
      fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i +
          (t : ℂ) * X (σ i) i) :=
    funext fun t ↦ by
      rw [Matrix.det_apply]
      simp [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  have hterm (σ : Equiv.Perm (Fin n)) :
      HasDerivAt (fun t : ℝ ↦ (Equiv.Perm.sign σ : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + (t : ℂ) * X (σ i) i))
        ((Equiv.Perm.sign σ : ℂ) * ∑ j : Fin n,
          (∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) * X (σ j) j) 0 := by
    have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n)))
      (f := fun i (t : ℝ) ↦ (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + (t : ℂ) * X (σ i) i)
      (f' := fun i ↦ X (σ i) i) (x := (0 : ℝ)) fun i _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * X (σ i) i) (1 * X (σ i) i) 0 :=
          Complex.ofRealCLM.hasDerivAt.mul_const (X (σ i) i)
        simpa using h1.const_add ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i)
    have hmul := hprod.const_mul (Equiv.Perm.sign σ : ℂ)
    simpa only [Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul] using hmul
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun σ _ ↦ hterm σ
  convert hsum using 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
      Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hprod1 : ∏ i ∈ Finset.univ.erase j,
        (1 : Matrix (Fin n) (Fin n) ℂ) ((1 : Equiv.Perm (Fin n)) i) i = 1 :=
      Finset.prod_eq_one fun i _ ↦ Matrix.one_apply_eq i
    rw [hprod1, one_mul]
  · intro σ _ hσ
    suffices h0 : ∀ j : Fin n,
        ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i = 0 by
      simp [h0]
    intro j
    have hex : ∃ i ∈ Finset.univ.erase j, σ i ≠ i := by
      by_contra hall
      push Not at hall
      have hfix : ∀ i : Fin n, σ i = i := fun i ↦ by
        by_cases hij : i = j
        · subst hij
          by_contra hne
          have h1 := hall (σ i) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          exact hne (σ.injective h1)
        · exact hall i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
      exact hσ (Equiv.ext hfix)
    obtain ⟨i, hi_mem, hi_ne⟩ := hex
    exact Finset.prod_eq_zero hi_mem (Matrix.one_apply_ne hi_ne)
  · intro h1; exact absurd (Finset.mem_univ 1) h1

/-- **Jacobi's derivative formula** over `ℝ`: for an invertible complex matrix `A`,
`fderiv ℝ Matrix.det A B = A.det * (A⁻¹ * B).trace`. -/
theorem fderiv_matrix_det_apply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A.det)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) A B = A.det * (A⁻¹ * B).trace := by
  have hdiff : DifferentiableAt ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) A :=
    (contDiff_matrix_det n).differentiable (by simp) A
  have hline : HasFDerivAt (fun t : ℝ ↦ A + (t : ℂ) • B)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight B) 0 := by
    have h1 : HasFDerivAt (fun t : ℝ ↦ t • B) ((ContinuousLinearMap.id ℝ ℝ).smulRight B) 0 :=
      (hasFDerivAt_id (0 : ℝ)).smul_const B
    have h2 : (fun t : ℝ ↦ A + (t : ℂ) • B) = fun t : ℝ ↦ A + t • B :=
      funext fun t ↦ by ext a b; simp [Complex.real_smul]
    rw [h2]
    exact h1.const_add A
  have hcomp : HasDerivAt (fun t : ℝ ↦ (A + (t : ℂ) • B).det)
      (fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) A B) 0 := by
    have hdiff' : HasFDerivAt (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ)
        (fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) A) (A + ((0 : ℝ) : ℂ) • B) := by
      simpa [zero_smul, add_zero] using hdiff.hasFDerivAt
    have hf : HasFDerivAt (fun t : ℝ ↦ (A + (t : ℂ) • B).det)
        ((fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) A).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight B)) 0 :=
      hdiff'.comp (0 : ℝ) hline
    simpa using hf.hasDerivAt
  have hfac : (fun t : ℝ ↦ (A + (t : ℂ) • B).det) =
      fun t : ℝ ↦ A.det * (1 + (t : ℂ) • (A⁻¹ * B)).det := funext fun t ↦ by
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.one_mul]
  have hjac : HasDerivAt (fun t : ℝ ↦ (A + (t : ℂ) • B).det) (A.det * (A⁻¹ * B).trace) 0 := by
    rw [hfac]
    exact (hasDerivAt_det_one_add_smul (A⁻¹ * B)).const_mul A.det
  exact hcomp.unique hjac

/-- Continuous `ℝ`-linear functional `X ↦ X.trace.re` on complex `n × n` matrices. -/
def traceReCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.trace.re
      map_add' := fun X Y ↦ by simp [Matrix.trace_add]
      map_smul' := fun c X ↦ by simp [Matrix.trace_smul, Complex.real_smul] }

@[simp]
theorem traceReCLM_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    traceReCLM n X = X.trace.re :=
  rfl

/-- Derivative of `X ↦ log (det (1 + X)).re` at `0` is `X ↦ (tr X).re`. -/
theorem hasFDerivAt_log_det_re_one (n : ℕ) :
    HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦ Real.log ((1 + X).det.re))
      (traceReCLM n) 0 := by
  have h1 : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) + X)
      (ContinuousLinearMap.id ℝ _) 0 :=
    (hasFDerivAt_id (0 : Matrix (Fin n) (Fin n) ℂ)).const_add 1
  have hdet_d : DifferentiableAt ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) 1 :=
    (contDiff_matrix_det n).differentiable (by simp) 1
  have hdet_d' : HasFDerivAt (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ)
      (fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) 1)
      ((1 : Matrix (Fin n) (Fin n) ℂ) + 0) := by
    simpa [add_zero] using hdet_d.hasFDerivAt
  have hdet := hdet_d'.comp 0 h1
  have hre := Complex.reCLM.hasFDerivAt.comp 0 hdet
  have hlog_d : HasDerivAt Real.log (1 : ℝ)⁻¹
      ((Complex.reCLM ∘ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) ∘
        fun X : Matrix (Fin n) (Fin n) ℂ ↦ 1 + X) 0) := by
    simpa [Function.comp_def, Matrix.det_one] using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hlog := hlog_d.comp_hasFDerivAt (0 : Matrix (Fin n) (Fin n) ℂ) hre
  have hlog' : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦ Real.log ((1 + X).det.re))
      ((1 : ℝ)⁻¹ • (Complex.reCLM.comp
        ((fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) 1).comp
          (ContinuousLinearMap.id ℝ _)))) 0 := hlog
  suffices h : (1 : ℝ)⁻¹ • (Complex.reCLM.comp
      ((fderiv ℝ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) 1).comp
        (ContinuousLinearMap.id ℝ _))) = traceReCLM n by
    exact h ▸ hlog'
  ext X
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Complex.reCLM_apply,
    traceReCLM_apply, inv_one, one_smul]
  have h1unit : IsUnit (1 : Matrix (Fin n) (Fin n) ℂ).det := by
    rw [Matrix.det_one]; exact isUnit_one
  rw [fderiv_matrix_det_apply h1unit X, Matrix.det_one, one_mul,
    Matrix.inv_eq_right_inv (Matrix.mul_one 1), Matrix.one_mul]

/-- **Strict ellipticity of the complex Monge–Ampère Hessian linearization**: for any positive
definite Hermitian matrix `H`, the `2n × 2n` real matrix
`A_{ij} = tr(H⁻¹ * hermOfRealHess E_{ij}).re` is symmetric positive definite. -/
theorem posDef_linearization_logDet {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) :
    (Matrix.of fun i j : Fin (2 * n) ↦
      (H⁻¹ * hermOfRealHess (Pi.single i (Pi.single j (1 : ℝ)))).trace.re).PosDef := by
  have hH_inv_pos : H⁻¹.PosDef := by
    have hHerm := hH.isHermitian
    have hunit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
    have hinv_herm : H⁻¹.IsHermitian := by
      rw [Matrix.IsHermitian]
      have h1 : H * (H⁻¹)ᴴ = 1 := by
        calc H * (H⁻¹)ᴴ = Hᴴ * (H⁻¹)ᴴ := by rw [hHerm.eq]
          _ = (H⁻¹ * H)ᴴ := (Matrix.conjTranspose_mul H⁻¹ H).symm
          _ = (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ := by rw [Matrix.nonsing_inv_mul H hunit]
          _ = 1 := Matrix.conjTranspose_one
      exact (Matrix.inv_eq_right_inv h1).symm
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hinv_herm, fun v hv ↦ ?_⟩
    let u : Fin n → ℂ := H⁻¹ *ᵥ v
    have hu_ne : u ≠ 0 := by
      intro h0
      have hv0 : v = 0 := by
        calc v = (H * H⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv H hunit, Matrix.one_mulVec]
          _ = H *ᵥ u := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      exact hv hv0
    have hHu : H *ᵥ u = v := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit, Matrix.one_mulVec]
    have heq : star v ⬝ᵥ (H⁻¹ *ᵥ v) = star u ⬝ᵥ (H *ᵥ u) := by
      change star v ⬝ᵥ u = star u ⬝ᵥ (H *ᵥ u)
      have h1 : star v ⬝ᵥ u = star (H *ᵥ u) ⬝ᵥ u := congrArg (fun x ↦ star x ⬝ᵥ u) hHu.symm
      rw [h1, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hHerm.eq]
    rw [heq]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hu_ne
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    Matrix.of fun i j ↦ (H⁻¹ * hermOfRealHess (Pi.single i (Pi.single j (1 : ℝ)))).trace.re
  have hA_herm : A.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, A, Matrix.of_apply]
    have htr : (fun a b : Fin (2 * n) ↦
          (Pi.single j (Pi.single i (1 : ℝ)) : Fin (2 * n) → Fin (2 * n) → ℝ) b a) =
        (Pi.single i (Pi.single j (1 : ℝ)) : Fin (2 * n) → Fin (2 * n) → ℝ) := by
      ext a b
      by_cases hia : a = i <;> by_cases hjb : b = j
      · subst hia hjb; simp
      · subst hia; simp [Pi.single_eq_of_ne hjb]
      · subst hjb; simp [Pi.single_eq_of_ne hia]
      · simp [Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hjb]
    rw [← hermOfRealHess_transpose, htr]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hA_herm, fun v hv ↦ ?_⟩
  let w : Fin n → ℂ := euclidToComplex n (WithLp.toLp 2 v)
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hv
    have hlp : WithLp.toLp 2 v = 0 := (euclidToComplex n).injective (by simpa [w] using h0)
    exact funext fun i ↦ congrArg (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦ x i) hlp
  have houter : (fun i j : Fin (2 * n) ↦ v i * v j) =
      ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
        (v i * v j) • (Pi.single i (Pi.single j (1 : ℝ)) : Fin (2 * n) → Fin (2 * n) → ℝ) := by
    ext a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [Pi.single_eq_of_ne (Ne.symm hjb)]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Pi.single_eq_of_ne (Ne.symm hia)]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hquad : star v ⬝ᵥ (A *ᵥ v) = (2⁻¹ : ℝ) * (star w ⬝ᵥ (H⁻¹ *ᵥ w)).re := by
    let φ : (Fin (2 * n) → Fin (2 * n) → ℝ) →L[ℝ] ℝ :=
      (traceReCLM n).comp ((LinearMap.toContinuousLinearMap
        { toFun := fun B ↦ H⁻¹ * B
          map_add' := fun B₁ B₂ ↦ Matrix.mul_add _ _ _
          map_smul' := fun c B ↦ by
            ext a b
            simp only [Matrix.mul_apply, Matrix.smul_apply, RingHom.id_apply, Complex.real_smul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring }).comp
        (hermOfRealHessCLM n))
    have hsum_eq : φ (fun i j ↦ v i * v j) = star v ⬝ᵥ (A *ᵥ v) := by
      conv_lhs => rw [houter]
      simp only [map_sum, map_smul, smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec,
        Finset.mul_sum, A, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change v i * v j * (H⁻¹ * hermOfRealHess (Pi.single i (Pi.single j (1 : ℝ)))).trace.re =
        v i * ((H⁻¹ * hermOfRealHess (Pi.single i (Pi.single j (1 : ℝ)))).trace.re * v j)
      ring
    rw [← hsum_eq]
    change (H⁻¹ * hermOfRealHess (fun i j ↦ v i * v j)).trace.re = _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hermOfRealHess_outerProd,
      Complex.re_sum, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change (H⁻¹ a b * (((2⁻¹ : ℝ) : ℂ) * (w b * star (w a)))).re = _
    have halg : H⁻¹ a b * (((2⁻¹ : ℝ) : ℂ) * (w b * star (w a))) =
        ((2⁻¹ : ℝ) : ℂ) * (star (w a) * (H⁻¹ a b * w b)) := by ring
    rw [halg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hquad]
  have hpos := (RCLike.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hH_inv_pos).2 hw_ne)).1
  exact mul_pos (by norm_num) hpos

end JacobiAndEllipticity

end TauCeti

end
