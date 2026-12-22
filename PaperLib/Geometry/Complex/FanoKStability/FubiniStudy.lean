/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerPotential
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Chern
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Clutching
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Principal
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Class
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Contracted
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Homotopic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Incidence
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Map
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.SphereModuli
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Tangent
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.ThreePointed
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Unitary

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Fubini–Study Kähler Form and Hyperplane Class on Complex Projective Space

Construction (under standard Lean axioms) of the canonical Fubini–Study Kähler two-form
$\omega_{\mathrm{FS}} = \frac{i}{2\pi}\partial\bar{\partial}\log\lVert Z\rVert^2$ on
`ComplexProjectiveSpace N` in `PaperLib.Geometry.Complex.FanoKStability.FubiniStudy`, together
with its smoothness, $J$-invariance, taming, $d$-closedness, Kählerity, and de Rham hyperplane
class $H = [\omega_{\mathrm{FS}}]$.

## Main definitions

- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.fubiniStudyForm`: the canonical Fubini–Study
  smooth two-form on `ComplexProjectiveSpace N`, normalized so that $\int_{\mathbb{CP}^1}
  \omega_{\mathrm{FS}} = 1$.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.hyperplaneClass`: the degree-$2$ de Rham
  cohomology hyperplane class $H = [\omega_{\mathrm{FS}}] \in H^2_{\mathrm{dR}}(\mathbb{CP}^N,
  \mathbb{R})$.

## Main results

- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.invariant_fubiniStudyForm`: $J$-invariance of
  the Fubini–Study form under the standard complex structure on `ComplexProjectiveSpace N`.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.tames_fubiniStudyForm`: positivity (taming) of
  the Fubini–Study form via the Hermitian Lagrange identity.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.contMDiff_real_affineChart_symm`: real
  smoothness of the inverse standard affine charts on `ComplexProjectiveSpace N`.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.contMDiff_fubiniStudyAffinePotential`:
  smoothness of the affine Fubini–Study Kähler potential.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.mpullback_affineChart_symm_fubiniStudyForm`:
  pullback of the Fubini–Study form along each standard affine chart equals `dd^c_ℝ` of the affine
  potential.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.isClosed_fubiniStudyForm`: $d$-closedness of
  the Fubini–Study form via local pullback to the affine Kähler potential.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.isKahler_fubiniStudyForm`: the Fubini–Study
  form is a Kähler form on `ComplexProjectiveSpace N`.
- `PaperLib.Geometry.Complex.ComplexProjectiveSpace.hyperplaneClass_def`: definitional unfolding
  of the hyperplane de Rham class.

## References

- P. Griffiths and J. Harris, *Principles of Algebraic Geometry*,
  John Wiley & Sons, 1994, doi:10.1002/9781118032527.
- T. Bouche, *Convergence de la métrique de Fubini–Study d'un fibré linéaire positif*,
  Ann. Inst. Fourier 40 (1990), 117–130, doi:10.5802/aif.1206.
- S. K. Donaldson, *Scalar curvature and stability of toric varieties*,
  J. Differential Geom. 62 (2002), 289–349, doi:10.4310/jdg/1090950195.
- G. Székelyhidi, *An Introduction to Extremal Kähler Metrics*,
  Graduate Studies in Mathematics 152, AMS, 2014, doi:10.1090/gsm/152.
-/

public section
noncomputable section

open Bundle ComplexConjugate Set
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Complex.ComplexProjectiveSpace

open TauCeti TauCeti.ComplexProjectiveSpace

/-! ### Fubini–Study Kähler form on `ComplexProjectiveSpace N` -/

section FubiniStudy

variable (N : ℕ)

/-- The canonical **Fubini–Study Kähler two-form** `ω_FS = (i / 2π) ∂∂bar log ‖Z‖²` on
`ComplexProjectiveSpace N`, normalized so that `∫_{ℂP¹} ω_FS = 1`. -/
def fubiniStudyForm : SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (ComplexProjectiveSpace N) :=
  TauCeti.ComplexProjectiveSpace.fubiniStudyForm N

/-- `fubiniStudyForm N` is `J`-invariant for the standard complex structure on `ℂP^N`. -/
theorem invariant_fubiniStudyForm :
    (fubiniStudyForm N).Invariant
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (ComplexProjectiveSpace N)) :=
  TauCeti.ComplexProjectiveSpace.compatible_fubiniStudyForm.invariant

/-- `fubiniStudyForm N` tames the standard complex structure on `ℂP^N`. -/
theorem tames_fubiniStudyForm :
    (fubiniStudyForm N).Tames
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (ComplexProjectiveSpace N)) :=
  TauCeti.ComplexProjectiveSpace.compatible_fubiniStudyForm.tames

/-- Smoothness over `ℝ` of the inverse standard affine chart `(affineChart k).symm` on
`ComplexProjectiveSpace N`. -/
theorem contMDiff_real_affineChart_symm (k : Fin (N + 1)) :
    ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℂ) ∞ (affineChart k).symm := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    (contMDiff_affineChart_symm k ∞).restrictScalars ℝ

/-- Smoothness of the standard affine Fubini–Study Kähler potential
`z ↦ (2π)⁻¹ log (1 + ∑ j, ‖z j‖²)` on `Fin N → ℂ`. -/
theorem contMDiff_fubiniStudyAffinePotential :
    ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, ℝ) ∞
      (fun z : Fin N → ℂ ↦ (2 * Real.pi)⁻¹ * Real.log (1 + ∑ j : Fin N, ‖z j‖ ^ 2)) :=
  (contDiff_const.mul ((contDiff_const.add (ContDiff.sum fun j _ ↦
      (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ (fun _ : Fin N ↦ ℂ) j))).log fun z ↦ by
    have : (0 : ℝ) ≤ ∑ j : Fin N, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change 1 + ∑ j : Fin N, ‖z j‖ ^ 2 ≠ 0; linarith)).contMDiff

/-- Local affine pullback characterization of `fubiniStudyForm N`: on each standard affine chart
`(affineChart k).symm : (Fin N → ℂ) → ℂP^N`, the pullback of `ω_FS` equals
`dd^c_ℝ ((2π)⁻¹ log (1 + ∑ j, ‖z j‖²))`. -/
theorem mpullback_affineChart_symm_fubiniStudyForm (k : Fin (N + 1)) :
    SmoothForm.mpullback (affineChart k).symm
        (contMDiff_real_affineChart_symm N k) (fubiniStudyForm N) =
      realIDelDelBar (Fin N → ℂ)
        ⟨fun z : Fin N → ℂ ↦ (2 * Real.pi)⁻¹ * Real.log (1 + ∑ j : Fin N, ‖z j‖ ^ 2),
          contMDiff_fubiniStudyAffinePotential N⟩ := by
  let S : (Fin N → ℂ) → ℝ := fun z ↦ 1 + ∑ j : Fin N, ‖z j‖ ^ 2
  have hS_pos (z : Fin N → ℂ) : 0 < S z := by
    have : (0 : ℝ) ≤ ∑ j : Fin N, ‖z j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [S]; linarith
  let φ : C^∞⟮𝓘(ℝ, Fin N → ℂ), Fin N → ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun z ↦ (2 * Real.pi)⁻¹ * Real.log (S z), contMDiff_fubiniStudyAffinePotential N⟩
  let dS (z : Fin N → ℂ) : (Fin N → ℂ) →L[ℝ] ℝ :=
    ∑ j : Fin N, (((2 * (z j).re) • Complex.reCLM + (2 * (z j).im) • Complex.imCLM).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j))
  have hdS_apply (z u : Fin N → ℂ) : dS z u = 2 * ∑ j : Fin N, (conj (z j) * u j).re := by
    simp only [dS, sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hS_deriv (z : Fin N → ℂ) : HasFDerivAt S (dS z) z := by
    have hnormsq (x : ℂ) : HasFDerivAt (fun y : ℂ ↦ ‖y‖ ^ 2)
        ((2 * x.re) • Complex.reCLM + (2 * x.im) • Complex.imCLM) x := by
      rw [show (fun y : ℂ ↦ ‖y‖ ^ 2) = fun y : ℂ ↦ y.re ^ 2 + y.im ^ 2 by
          ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
        show (2 * x.re) • Complex.reCLM + (2 * x.im) • Complex.imCLM =
          ((2 : ℕ) • Complex.reCLM x ^ (2 - 1)) • Complex.reCLM +
          ((2 : ℕ) • Complex.imCLM x ^ (2 - 1)) • Complex.imCLM by ext y; simp [nsmul_eq_mul]]
      exact (Complex.reCLM.hasFDerivAt (x := x) |>.pow 2).add
        (Complex.imCLM.hasFDerivAt (x := x) |>.pow 2)
    have hsum : HasFDerivAt (fun w : Fin N → ℂ ↦ ∑ j : Fin N, ‖w j‖ ^ 2) (dS z) z := by
      simpa [dS] using HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hnormsq (z j)).comp z (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℂ) j z)
    simpa [S] using (hasFDerivAt_const (1 : ℝ) z).fun_add hsum
  have hα (z : Fin N → ℂ) (v : TangentSpace 𝓘(ℝ, Fin N → ℂ) z) :
      (realHalfDC (Fin N → ℂ) φ).val z ![v] =
        (2 * Real.pi)⁻¹ * (∑ j : Fin N, (conj (z j) * (v : Fin N → ℂ) j).im) / S z := by
    let v' : Fin N → ℂ := v
    rw [realHalfDC_apply, mvfderiv_eq_fderiv_apply,
      show (SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (Fin N → ℂ) z v :
        Fin N → ℂ) = Complex.I • v' from SmoothAlmostComplexStructure.ofComplexManifold_apply z v',
      (show HasFDerivAt (φ : (Fin N → ℂ) → ℝ) ((2 * Real.pi)⁻¹ • ((S z)⁻¹ • dS z)) z by
        simpa [φ] using ((hS_deriv z).log (hS_pos z).ne').const_mul (2 * Real.pi)⁻¹).fderiv]
    simp only [smul_apply, smul_eq_mul, hdS_apply]
    have him : ∑ j : Fin N, (conj (z j) * (Complex.I • v') j).re =
        -(∑ j : Fin N, (conj (z j) * v' j).im) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show conj (z j) * (Complex.I * v' j) = Complex.I * (conj (z j) * v' j) by ring,
          Complex.I_mul_re]
    rw [him]; ring
  refine SmoothBundleForm.ext_eval₂ fun z u v ↦ ?_
  let u' : Fin N → ℂ := u; let v' : Fin N → ℂ := v
  have hLHS : (SmoothForm.mpullback (affineChart k).symm
      (contMDiff_real_affineChart_symm N k) (fubiniStudyForm N)).eval₂ z u v =
      ((((1 + ∑ j : Fin N, ‖z j‖ ^ 2 : ℝ) : ℂ) * ∑ j : Fin N, conj (u' j) * v' j -
          (∑ j : Fin N, conj (u' j) * z j) * ∑ j : Fin N, conj (z j) * v' j) /
        ((Real.pi * (1 + ∑ j : Fin N, ‖z j‖ ^ 2) ^ 2 : ℝ) : ℂ)).im := by
    rw [show SmoothForm.mpullback (affineChart k).symm (contMDiff_real_affineChart_symm N k)
        (fubiniStudyForm N) =
        SmoothForm.mpullback (affineParam k) (contMDiff_affineParam_real k ∞)
          (TauCeti.ComplexProjectiveSpace.fubiniStudyForm N) from
      SmoothForm.mpullback_congr _ _ (funext (affineChart_symm_apply k)) _,
      eval₂_mpullback_affineParam_fubiniStudyForm k z u v]
    exact congrArg Complex.im (fubiniStudyHermitian_affineVector_insertZeroL k z u' v')
  have hRHS : (realIDelDelBar (Fin N → ℂ) φ).eval₂ z u v =
      ((((1 + ∑ j : Fin N, ‖z j‖ ^ 2 : ℝ) : ℂ) * ∑ j : Fin N, conj (u' j) * v' j -
          (∑ j : Fin N, conj (u' j) * z j) * ∑ j : Fin N, conj (z j) * v' j) /
        ((Real.pi * (1 + ∑ j : Fin N, ‖z j‖ ^ 2) ^ 2 : ℝ) : ℂ)).im := by
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
    let Θ : (Fin N → ℂ) → (Fin N → ℂ) [⋀^Fin 1]→L[ℝ] ℝ := (realHalfDC (Fin N → ℂ) φ).val
    have hdΘ : Differentiable ℝ Θ :=
      (isSmoothForm_modelSpace_iff.1 (realHalfDC (Fin N → ℂ) φ).isSmoothForm).differentiable
        (by simp)
    have hcoord (a w : Fin N → ℂ) :
        Θ w (fun _ ↦ a) = (2 * Real.pi)⁻¹ * (∑ j : Fin N, (conj (w j) * a j).im) / S w := by
      let a_t : TangentSpace 𝓘(ℝ, Fin N → ℂ) w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm a
      have hv : (fun _ : Fin 1 ↦ (a : TangentSpace 𝓘(ℝ, Fin N → ℂ) w)) = ![a_t] := by
        funext i; fin_cases i; exact (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) w a).symm
      change (realHalfDC (Fin N → ℂ) φ).val w (fun _ ↦ a) = _; rw [hv, hα w a_t]; rfl
    have hstep : mextDeriv (realHalfDC (Fin N → ℂ) φ).val z ![u, v] =
        fderiv ℝ (fun w ↦ Θ w fun _ ↦ v) z u - fderiv ℝ (fun w ↦ Θ w fun _ ↦ u) z v :=
      (congrArg (fun A : (Fin N → ℂ) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![u, v])
        (mextDeriv_eq_extDeriv (realHalfDC (Fin N → ℂ) φ).val z)).trans
        (extDeriv_apply_pair_of_differentiableAt (hdΘ z) u v)
    rw [hstep]
    have hd_α (a b : Fin N → ℂ) : fderiv ℝ (fun w ↦ Θ w fun _ ↦ a) z b =
        (2 * Real.pi)⁻¹ * ((∑ j, (conj (b j) * a j).im) * S z -
          (∑ j, (conj (z j) * a j).im) * (2 * ∑ j, (conj (z j) * b j).re)) / (S z) ^ 2 := by
      let L : (Fin N → ℂ) →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • ∑ j : Fin N,
        ((Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (a j))).comp
          (Complex.conjCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) j)))
      have hL_apply (w : Fin N → ℂ) :
          L w = (2 * Real.pi)⁻¹ * ∑ j : Fin N, (conj (w j) * a j).im := by
        simp only [L, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, Complex.imCLM_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul]
      have hinvS : HasFDerivAt (fun w ↦ (S w)⁻¹) ((-(S z ^ 2)⁻¹) • dS z) z := by
        rw [show ((-(S z ^ 2)⁻¹) • dS z) =
            (ContinuousLinearMap.toSpanSingleton ℝ (-(S z ^ 2)⁻¹)).comp (dS z) by
          ext w; simp [mul_comm]]
        exact ((hasDerivAt_inv (hS_pos z).ne').hasFDerivAt).comp z (hS_deriv z)
      rw [show (fun w ↦ Θ w fun _ ↦ a) = fun w ↦ L w * (S w)⁻¹ from
          funext fun w ↦ by rw [hcoord a w, hL_apply w, div_eq_mul_inv],
        ((show HasFDerivAt L L z from L.hasFDerivAt).fun_mul hinvS).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, hL_apply, hdS_apply]
      have hS0 : S z ≠ 0 := (hS_pos z).ne'; field_simp; ring
    rw [hd_α v' u', hd_α u' v']
    have hHvu_im : ∑ j, (conj (v' j) * u' j).im = -(∑ j, (conj (u' j) * v' j).im) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← show conj (conj (u' j) * v' j) = conj (v' j) * u' j by simp [mul_comm],
          Complex.conj_im]
    have hHuz_conj : conj (∑ j, conj (z j) * u' j) = ∑ j, conj (u' j) * z j := by
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [hHvu_im]
    simp only [Complex.div_ofReal_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, ← hHuz_conj, Complex.conj_re, Complex.conj_im, Complex.re_sum,
      Complex.im_sum]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hS0 : S z ≠ 0 := (hS_pos z).ne'
    dsimp only [S] at hS0 ⊢; field_simp; ring
  rw [hLHS, hRHS]

/-- `fubiniStudyForm N` is `d`-closed on `ComplexProjectiveSpace N`. -/
theorem isClosed_fubiniStudyForm : (fubiniStudyForm N).IsClosed :=
  (TauCeti.ComplexProjectiveSpace.isSymplectic_fubiniStudyForm (n := N)).isClosed

/-- **The Fubini–Study form on `ℂP^N` is a Kähler form.** -/
theorem isKahler_fubiniStudyForm : (fubiniStudyForm N).IsKahlerForm (Fin N → ℂ) :=
  TauCeti.ComplexProjectiveSpace.isKahler_fubiniStudyForm N

/-- The **hyperplane class** `H = [ω_FS] ∈ H²_dR(ℂP^N, ℝ)` represented by the Fubini–Study form. -/
def hyperplaneClass : deRhamCohomology 𝓘(ℝ, Fin N → ℂ) (ComplexProjectiveSpace N) 2 :=
  deRhamCohomology.mk 𝓘(ℝ, Fin N → ℂ) 2 ⟨fubiniStudyForm N,
    (mem_closedForms 𝓘(ℝ, Fin N → ℂ) _).mpr
      ((SmoothForm.isClosed_def _).mp (isClosed_fubiniStudyForm N))⟩

/-- Definitional unfolding of
`PaperLib.Geometry.Complex.ComplexProjectiveSpace.hyperplaneClass`. -/
theorem hyperplaneClass_def : hyperplaneClass N = deRhamCohomology.mk 𝓘(ℝ, Fin N → ℂ) 2
    ⟨fubiniStudyForm N, (mem_closedForms 𝓘(ℝ, Fin N → ℂ) _).mpr
      ((SmoothForm.isClosed_def _).mp (isClosed_fubiniStudyForm N))⟩ := (rfl)

end FubiniStudy

end PaperLib.Geometry.Complex.ComplexProjectiveSpace

end
