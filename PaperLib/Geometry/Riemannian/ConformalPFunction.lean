/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import PaperLib.Geometry.Riemannian.PLaplaceBochner
public import PaperLib.Geometry.Riemannian.SpectralCurvature

import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Traceless Hessian, Closed Conformal Gradients, and Conformal P-Function Identities

Develops (under standard Lean axioms) Riemannian calculus on finite-dimensional manifolds with or
without boundary (`I : ModelWithCorners ℝ E H`, `N = Module.finrank ℝ E`):

1. **Traceless Hessian & Bochner**: bilinear Hessian `hessianBilin`, traceless Hessian
   `tracelessHessian`, squared Hilbert–Schmidt norm `tracelessHessianSqNorm`, Pythagorean
   decomposition `hessianSqNorm_eq_tracelessHessianSqNorm_add`, umbilic characterization, and
   traceless Bochner formula `laplaceBeltrami_norm_sq_mgradient_traceless`.
2. **Closed conformal gradients & curvature**: `IsClosedConformalGradient`, linear closure,
   `riemannCurvature_mgradient_of_isClosedConformalGradient`, and
   `ricciTensor_mgradient_of_isClosedConformalGradient`.
3. **General gradient power & divergence identities**: `divergence_rpow_smul_mgradient`,
   `leviCivitaConnection_mgradient_self_eq_half_mgradient_norm_sq`, `laplaceBeltrami_rpow_const`,
   `divergence_half_mgradient_norm_sq_mgradient`, `divergence_leviCivita_mgradient_self`,
   `divergence_leviCivita_mgradient_self_sub_smul`,
   `divergence_leviCivita_mgradient_self_sub_div_smul`,
   `divergence_leviCivita_mgradient_mgradient_of_isClosedConformalGradient`,
   `divergence_leviCivita_mgradient_sub_smul_of_isClosedConformalGradient`,
   `divergence_leviCivita_mgradient_sub_div_smul_of_isClosedConformalGradient`,
   `laplaceBeltrami_rpow_of_laplaceBeltrami_eq_zero`,
   `divergence_rpow_smul_half_mgradient_norm_sq`,
   `divergence_rpow_mul_laplaceBeltrami_smul_mgradient`,
   `divergence_rpow_leviCivita_mgradient_sub_smul`,
   `divergence_rpow_leviCivita_mgradient_sub_div_smul`.
4. **Conformal P-function completed-square tensor & PDE identities**:
   `conformalPFunctionCompletedTensor`, `hilbertSchmidtNormSq_conformalPFunctionCompletedTensor`,
   `mgradient_laplaceBeltrami_of_pFunctionPDE`, `divergence_rpow_smul_mgradient_of_pFunctionPDE`,
   `divergence_rpow_one_sub_leviCivita_mgradient_of_pFunctionPDE`,
   `half_divergence_rpow_two_sub_mgradient_inv_mul_norm_sq`,
   `divergence_rpow_two_sub_leviCivita_mgradient_of_isClosedConformalGradient`,
   `mul_rpow_one_sub_pFunction_eq_divergence_sub_conformal`,
   `divergence_rpow_one_sub_leviCivita_mgradient_of_isClosedConformalGradient`,
   `divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_eq`,
   `divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_nonneg`,
   `divergence_mul_rpow_one_sub_completed_eq`, `divergence_mul_rpow_one_sub_completed_ge`,
   `neg_divergence_rpow_one_sub_inner_mgradient_smul_eq`,
   `neg_divergence_rpow_one_sub_inner_mgradient_smul_ge`.
5. **Euclidean witnesses**: `isClosedConformalGradient_half_norm_sq`,
   `laplaceBeltrami_half_norm_sq`, `not_isClosedConformalGradient_inner_sq`.

## References

* M. Obata, *Certain conditions for a Riemannian manifold to be isometric with a sphere*,
  J. Math. Soc. Japan 14 (1962), 333–340.
* Y. Tashiro, *Complete Riemannian manifolds and some vector fields*,
  Trans. Amer. Math. Soc. 117 (1965), 251–275.
* H. F. Weinberger, *Remark on the preceding paper of Serrin*,
  Arch. Ration. Mech. Anal. 43 (1971), 319–320.
* A. L. Besse, *Einstein Manifolds*, Springer, 1987.
* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer, 1998.
* Xiaohan Cai, *Uniqueness results for positive harmonic functions on manifolds with nonnegative
  Ricci curvature and strictly convex boundary*, arXiv:2511.09994 (2025) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Module Set TauCeti TauCeti.Manifold
open LinearMap (BilinForm)
open scoped ContDiff InnerProductSpace Manifold

namespace PaperLib.Geometry.Riemannian

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-! ### 1. Bilinear Hessian, traceless Hessian, and traceless Bochner formula -/

section TracelessHessian

variable (I) [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The Riemannian Hessian of `v` at `x` packaged as a bilinear form on `TangentSpace I x`. -/
@[expose] def hessianBilin (v : M → ℝ) (x : M) : BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (hessian I v x)
    (fun v₁ v₂ w ↦ hessian_add_left I v x v₁ v₂ w) (fun r v₁ w ↦ hessian_smul_left I v x r v₁ w)
    (fun v₁ w₁ w₂ ↦ hessian_add_right I v x v₁ w₁ w₂) (fun r v₁ w ↦ hessian_smul_right I v x r v₁ w)

/-- Definitional expansion of `hessianBilin`. -/
theorem hessianBilin_def (v : M → ℝ) (x : M) :
    hessianBilin I v x = LinearMap.mk₂ ℝ (hessian I v x)
      (fun v₁ v₂ w ↦ hessian_add_left I v x v₁ v₂ w) (fun r v₁ w ↦ hessian_smul_left I v x r v₁ w)
      (fun v₁ w₁ w₂ ↦ hessian_add_right I v x v₁ w₁ w₂)
      (fun r v₁ w ↦ hessian_smul_right I v x r v₁ w) := rfl

@[simp, grind =] theorem hessianBilin_apply (v : M → ℝ) (x : M) (X Y : TangentSpace I x) :
    hessianBilin I v x X Y = hessian I v x X Y := rfl

/-- The bilinear Hessian of a `C²` function at `x` is symmetric. -/
theorem hessianBilin_isSymm {v : M → ℝ} {x : M} (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) :
    (hessianBilin I v x).IsSymm := ⟨fun X Y ↦ hessian_symm x hv X Y⟩

@[simp, grind =] theorem bilinFormTrace_hessianBilin (v : M → ℝ) (x : M) :
    LinearMap.BilinMap.metricTrace (hessianBilin I v x) = laplaceBeltrami I v x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.BilinMap.metricTrace_eq_sum _ b, laplaceBeltrami_eq_sum_hessian I v x b]
  simp only [hessianBilin_apply]

@[simp, grind =] theorem hilbertSchmidtNormSq_hessianBilin (v : M → ℝ) (x : M) :
    BilinForm.hilbertSchmidtNormSq (hessianBilin I v x) = hessianSqNorm I v x := by
  rw [BilinForm.hilbertSchmidtNormSq_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I x)),
    hessianSqNorm_def]; simp only [hessianBilin_apply]

/-- The **traceless Hessian** `Hess v - (Δv / N) g` at `x` (`N = Module.finrank ℝ E`). -/
@[expose] def tracelessHessian (v : M → ℝ) (x : M) : BilinForm ℝ (TangentSpace I x) :=
  hessianBilin I v x -
    (laplaceBeltrami I v x / (Module.finrank ℝ E : ℝ)) • innerₗ (TangentSpace I x)

/-- Definitional expansion of `tracelessHessian`. -/
theorem tracelessHessian_def (v : M → ℝ) (x : M) :
    tracelessHessian I v x = hessianBilin I v x -
      (laplaceBeltrami I v x / (Module.finrank ℝ E : ℝ)) • innerₗ (TangentSpace I x) := rfl

@[simp, grind =] theorem tracelessHessian_apply (v : M → ℝ) (x : M) (X Y : TangentSpace I x) :
    tracelessHessian I v x X Y = hessian I v x X Y -
      (laplaceBeltrami I v x / (Module.finrank ℝ E : ℝ)) * inner ℝ X Y := by simp [tracelessHessian]

/-- The traceless Hessian of a `C²` function at `x` is symmetric. -/
theorem tracelessHessian_isSymm {v : M → ℝ} {x : M} (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) :
    (tracelessHessian I v x).IsSymm :=
  ⟨fun X Y ↦ by simp only [tracelessHessian_apply, hessian_symm x hv X Y, real_inner_comm X Y]⟩

@[simp, grind =] theorem bilinFormTrace_tracelessHessian (v : M → ℝ) (x : M) :
    LinearMap.BilinMap.metricTrace (tracelessHessian I v x) = 0 := by
  have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [tracelessHessian_def, sub_eq_add_neg, map_add, map_neg, map_smul,
    bilinFormTrace_hessianBilin, LinearMap.BilinMap.metricTrace_inner, hfin, smul_eq_mul]
  by_cases hN : Module.finrank ℝ E = 0
  · have hΔ : laplaceBeltrami I v x = 0 := by
      rw [laplaceBeltrami_eq_sum_hessian I v x (stdOrthonormalBasis ℝ (TangentSpace I x))]
      exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hN ▸ i)
    simp [hN, hΔ]
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN), add_neg_cancel]

/-- The squared Hilbert–Schmidt norm `|∇²v - (Δv / N) g|²` of `tracelessHessian I v x`. -/
@[expose] def tracelessHessianSqNorm (v : M → ℝ) (x : M) : ℝ :=
  BilinForm.hilbertSchmidtNormSq (tracelessHessian I v x)

/-- Definitional expansion of `tracelessHessianSqNorm`. -/
theorem tracelessHessianSqNorm_def (v : M → ℝ) (x : M) :
    tracelessHessianSqNorm I v x = BilinForm.hilbertSchmidtNormSq (tracelessHessian I v x) := rfl

/-- Orthonormal-basis formula for `tracelessHessianSqNorm`. -/
theorem tracelessHessianSqNorm_eq_sum {ι : Type*} [Fintype ι] (v : M → ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    tracelessHessianSqNorm I v x = ∑ i, ∑ j, (hessian I v x (b i) (b j) -
      (laplaceBeltrami I v x / (Module.finrank ℝ E : ℝ)) * inner ℝ (b i) (b j)) ^ 2 := by
  rw [tracelessHessianSqNorm_def, BilinForm.hilbertSchmidtNormSq_eq_sum _ b]
  simp only [tracelessHessian_apply]

/-- The squared Hilbert–Schmidt norm of the traceless Hessian is nonnegative. -/
theorem tracelessHessianSqNorm_nonneg (v : M → ℝ) (x : M) :
    0 ≤ tracelessHessianSqNorm I v x := BilinForm.hilbertSchmidtNormSq_nonneg _

/-- **Pythagorean decomposition**: `|∇²v|² = |∇²v - (Δv / N) g|² + (Δv)² / N`. -/
theorem hessianSqNorm_eq_tracelessHessianSqNorm_add (v : M → ℝ) (x : M) :
    hessianSqNorm I v x =
      tracelessHessianSqNorm I v x + laplaceBeltrami I v x ^ 2 / (Module.finrank ℝ E : ℝ) := by
  have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hdec : hessianBilin I v x = tracelessHessian I v x +
      (laplaceBeltrami I v x / (Module.finrank ℝ E : ℝ)) • innerₗ (TangentSpace I x) := by
    ext X Y; simp [tracelessHessian_apply]
  rw [← hilbertSchmidtNormSq_hessianBilin, hdec, tracelessHessianSqNorm_def,
    BilinForm.hilbertSchmidtNormSq_def, BilinForm.hilbertSchmidtInner_add_left,
    BilinForm.hilbertSchmidtInner_add_right, BilinForm.hilbertSchmidtInner_add_right,
    BilinForm.hilbertSchmidtInner_smul_left, BilinForm.hilbertSchmidtInner_smul_right,
    BilinForm.hilbertSchmidtInner_innerₗ_right, BilinForm.hilbertSchmidtInner_innerₗ_left,
    bilinFormTrace_tracelessHessian, ← BilinForm.hilbertSchmidtNormSq_def,
    ← BilinForm.hilbertSchmidtNormSq_def, BilinForm.hilbertSchmidtNormSq_smul,
    BilinForm.hilbertSchmidtNormSq_innerₗ, hfin]
  by_cases hN : Module.finrank ℝ E = 0
  · simp [hN]
  · have hN' : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN; field_simp [hN']; ring

/-- The traceless Hessian norm never exceeds the full Hessian norm. -/
theorem tracelessHessianSqNorm_le_hessianSqNorm (v : M → ℝ) (x : M) :
    tracelessHessianSqNorm I v x ≤ hessianSqNorm I v x := by
  rw [hessianSqNorm_eq_tracelessHessianSqNorm_add]
  linarith [show 0 ≤ laplaceBeltrami I v x ^ 2 / (Module.finrank ℝ E : ℝ) by positivity]

/-- Sharp Cauchy–Schwarz lower bound `(Δv)² / N ≤ |∇²v|²`. -/
theorem laplaceBeltrami_sq_div_finrank_le_hessianSqNorm (v : M → ℝ) (x : M) :
    laplaceBeltrami I v x ^ 2 / (Module.finrank ℝ E : ℝ) ≤ hessianSqNorm I v x := by
  rw [hessianSqNorm_eq_tracelessHessianSqNorm_add]; linarith [tracelessHessianSqNorm_nonneg I v x]

/-- **Umbilic Hessian characterization**: `|∇²v - (Δv / N) g|² = 0 ↔ Hess v = (Δv / N) g`. -/
theorem tracelessHessianSqNorm_eq_zero_iff (v : M → ℝ) (x : M) :
    tracelessHessianSqNorm I v x = 0 ↔ ∀ X Y : TangentSpace I x,
      hessian I v x X Y = (laplaceBeltrami I v x / (Module.finrank ℝ E : ℝ)) * inner ℝ X Y := by
  rw [tracelessHessianSqNorm_def, BilinForm.hilbertSchmidtNormSq_eq_zero_iff]
  simp only [LinearMap.ext_iff, tracelessHessian_apply, LinearMap.zero_apply, sub_eq_zero]

end TracelessHessian

section TracelessBochner

variable (I) [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Traceless Bochner formula** for `(1 / 2) Δ ‖∇v‖²`. -/
theorem laplaceBeltrami_norm_sq_mgradient_traceless {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (x : M) :
    (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖mgradient I v y‖ ^ 2) x =
      tracelessHessianSqNorm I v x + laplaceBeltrami I v x ^ 2 / (Module.finrank ℝ E : ℝ) +
        inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I v x) +
        (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x) := by
  have hboch := laplaceBeltrami_norm_sq_mgradient hv x (stdOrthonormalBasis ℝ (TangentSpace I x))
  rw [← hessianSqNorm_def, hessianSqNorm_eq_tracelessHessianSqNorm_add, ← inner_mgradient] at hboch
  linarith

end TracelessBochner

/-! ### 2. Closed conformal gradients and curvature identities -/

section ClosedConformalGradient

variable (I) [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A function `w : M → ℝ` has a **closed conformal gradient** if `w` is `C^∞` and
`Hess w(X, Y) = (Δw / N) ⟪X, Y⟫` (`N = Module.finrank ℝ E`), i.e. `∇_X (∇w) = (Δw / N) X`. -/
def IsClosedConformalGradient (w : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ w ∧ ∀ x (X Y : TangentSpace I x),
    hessian I w x X Y = (laplaceBeltrami I w x / (Module.finrank ℝ E : ℝ)) * inner ℝ X Y

/-- Definitional unfolding of `IsClosedConformalGradient`. -/
theorem isClosedConformalGradient_def (w : M → ℝ) :
    IsClosedConformalGradient I w ↔ ContMDiff I 𝓘(ℝ) ∞ w ∧ ∀ x (X Y : TangentSpace I x),
      hessian I w x X Y =
        (laplaceBeltrami I w x / (Module.finrank ℝ E : ℝ)) * inner ℝ X Y := Iff.rfl

variable {I}

/-- Smoothness extracted from `IsClosedConformalGradient`. -/
theorem IsClosedConformalGradient.contMDiff {w : M → ℝ} (hw : IsClosedConformalGradient I w) :
    ContMDiff I 𝓘(ℝ) ∞ w := hw.1

/-- Pointwise Hessian formula for a closed conformal gradient. -/
theorem IsClosedConformalGradient.hessian_eq {w : M → ℝ} (hw : IsClosedConformalGradient I w)
    (x : M) (X Y : TangentSpace I x) :
    hessian I w x X Y = (laplaceBeltrami I w x / (Module.finrank ℝ E : ℝ)) * inner ℝ X Y :=
  hw.2 x X Y

variable (I)

/-- A smooth function has a closed conformal gradient iff its traceless Hessian vanishes
everywhere. -/
theorem isClosedConformalGradient_iff_tracelessHessianSqNorm (w : M → ℝ) :
    IsClosedConformalGradient I w ↔
      ContMDiff I 𝓘(ℝ) ∞ w ∧ ∀ x, tracelessHessianSqNorm I w x = 0 := by
  simp only [isClosedConformalGradient_def, tracelessHessianSqNorm_eq_zero_iff]

/-- A smooth function has a closed conformal gradient iff `Hess w_x = φ x • g_x` everywhere. -/
theorem isClosedConformalGradient_iff_exists_hessian_eq_mul_inner (w : M → ℝ) :
    IsClosedConformalGradient I w ↔ ContMDiff I 𝓘(ℝ) ∞ w ∧
      ∃ φ : M → ℝ, ∀ x (X Y : TangentSpace I x), hessian I w x X Y = φ x * inner ℝ X Y := by
  refine ⟨fun hw ↦ ⟨hw.1, _, hw.2⟩, fun ⟨hw, φ, hφ⟩ ↦ ⟨hw, fun x X Y ↦ ?_⟩⟩
  have hΔ := laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (I := I) (hφ x)
  by_cases hN : Module.finrank ℝ E = 0
  · have hsub : Subsingleton (TangentSpace I x) := by
      rw [← Module.finrank_zero_iff (R := ℝ)]; exact hN
    rw [Subsingleton.elim X 0, hessian_zero_left, inner_zero_left, mul_zero]
  · rw [hφ x X Y, hΔ, mul_comm (Module.finrank ℝ E : ℝ) (φ x),
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN)]

/-- Constant functions have closed conformal gradient. -/
theorem isClosedConformalGradient_const (c : ℝ) : IsClosedConformalGradient I (fun _ : M ↦ c) :=
  ⟨contMDiff_const, fun _ _ _ ↦ by simp⟩

variable {I}

/-- Sums of closed conformal gradients are closed conformal gradients. -/
theorem IsClosedConformalGradient.add {w₁ w₂ : M → ℝ}
    (hw₁ : IsClosedConformalGradient I w₁) (hw₂ : IsClosedConformalGradient I w₂) :
    IsClosedConformalGradient I (w₁ + w₂) := by
  refine ⟨hw₁.1.add hw₂.1, fun x X Y ↦ ?_⟩
  have hw₁2 : ContMDiff I 𝓘(ℝ) 2 w₁ := hw₁.1.of_le (by simp)
  have hw₂2 : ContMDiff I 𝓘(ℝ) 2 w₂ := hw₂.1.of_le (by simp)
  rw [hessian_add I hw₁2 hw₂2 x X Y, laplaceBeltrami_add I hw₁2 hw₂2 x,
    hw₁.2 x X Y, hw₂.2 x X Y]; ring

/-- Real scalar multiples of closed conformal gradients are closed conformal gradients. -/
theorem IsClosedConformalGradient.smul (c : ℝ) {w : M → ℝ}
    (hw : IsClosedConformalGradient I w) : IsClosedConformalGradient I (c • w) := by
  refine ⟨(contDiff_const_smul c).contMDiff.comp hw.1, fun x X Y ↦ ?_⟩
  have hw2 : ContMDiff I 𝓘(ℝ) 2 w := hw.1.of_le (by simp)
  rw [hessian_smul I c hw2 x X Y, laplaceBeltrami_smul I c hw2 x, hw.2 x X Y]; ring

/-- Negations of closed conformal gradients are closed conformal gradients. -/
theorem IsClosedConformalGradient.neg {w : M → ℝ} (hw : IsClosedConformalGradient I w) :
    IsClosedConformalGradient I (-w) := by simpa using hw.smul (-1 : ℝ)

/-- Differences of closed conformal gradients are closed conformal gradients. -/
theorem IsClosedConformalGradient.sub {w₁ w₂ : M → ℝ}
    (hw₁ : IsClosedConformalGradient I w₁) (hw₂ : IsClosedConformalGradient I w₂) :
    IsClosedConformalGradient I (w₁ - w₂) := by rw [sub_eq_add_neg]; exact hw₁.add hw₂.neg

/-- For a closed conformal gradient `w`, `∇_X (∇w) = (Δw / N) • X`. -/
theorem IsClosedConformalGradient.leviCivitaConnection_mgradient_eq {w : M → ℝ}
    (hw : IsClosedConformalGradient I w) (x : M) (X : TangentSpace I x) :
    leviCivitaConnection I M (mgradient I w) x X =
      (laplaceBeltrami I w x / (Module.finrank ℝ E : ℝ)) • X := by
  apply ext_inner_right ℝ; intro Y
  rw [← I.hessian_eq_inner_leviCivitaConnection_mgradient, hw.2 x X Y, real_inner_smul_left]

end ClosedConformalGradient

section ClosedConformalCurvature

variable [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Curvature identity for a closed conformal gradient**:
`R(X, Y)(∇w) = (1 / N) (⟪X, ∇(Δw)⟫ Y - ⟪Y, ∇(Δw)⟫ X)`. -/
theorem riemannCurvature_mgradient_of_isClosedConformalGradient {w : M → ℝ}
    (hw : IsClosedConformalGradient I w) (x : M) (X Y : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x X Y (mgradient I w x) =
      (1 / (Module.finrank ℝ E : ℝ)) •
        (inner ℝ X (mgradient I (laplaceBeltrami I w) x) • Y -
          inner ℝ Y (mgradient I (laplaceBeltrami I w) x) • X) := by
  have hΔ := contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl hw.1
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  set cov := leviCivitaConnection I M
  have hG : CMDiff ∞ (T% (mgradient I w)) := contMDiff_mgradient hw.1
  have ht := (isTorsionFree_iff_torsion_eq_zero cov).2 (torsion_leviCivitaConnection_eq_zero I)
  have hsec (u v : TangentSpace I x) :
      cov.secondCovariantDerivative cov (mgradient I w) x u v =
        (mvfderiv I (laplaceBeltrami I w) x u / (Module.finrank ℝ E : ℝ)) • v := by
    obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
    have hmv : mvfderiv I (fun y ↦ laplaceBeltrami I w y / (Module.finrank ℝ E : ℝ)) x u =
        mvfderiv I (laplaceBeltrami I w) x u / (Module.finrank ℝ E : ℝ) := by
      rw [show (fun y ↦ laplaceBeltrami I w y / (Module.finrank ℝ E : ℝ)) =
          ((Module.finrank ℝ E : ℝ)⁻¹) • laplaceBeltrami I w by ext y; simp [div_eq_inv_mul],
        mvfderiv_const_smul_field, smul_apply, smul_eq_mul, inv_mul_eq_div]
    rw [cov.secondCovariantDerivative_apply cov hG x hV,
      show (fun y ↦ cov (mgradient I w) y (V y)) =
        (fun y ↦ laplaceBeltrami I w y / (Module.finrank ℝ E : ℝ)) • V from
        funext fun y ↦ hw.leviCivitaConnection_mgradient_eq y (V y),
      cov.isCovariantDerivativeOnUniv.leibniz (hV.mdifferentiableAt (by simp))
        ((hΔ.div_const _).mdifferentiableAt (by simp)),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      hw.leviCivitaConnection_mgradient_eq x (cov V x u), hmv]; abel
  rw [← cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hG x X Y,
    hsec X Y, hsec Y X, inner_mgradient_right, inner_mgradient_right]
  simp only [smul_sub, smul_smul, div_eq_inv_mul, mul_one]

/-- **Ricci curvature identity for a closed conformal gradient**:
`Ric(∇w, X) = -((N - 1) / N) ⟪∇(Δw), X⟫`. -/
theorem ricciTensor_mgradient_of_isClosedConformalGradient {w : M → ℝ}
    (hw : IsClosedConformalGradient I w) (x : M) (X : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (mgradient I w x) X =
      -(((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) *
        inner ℝ (mgradient I (laplaceBeltrami I w) x) X := by
  by_cases hN : Module.finrank ℝ E = 0
  · have hsub : Subsingleton (TangentSpace I x) := by
      rw [← Module.finrank_zero_iff (R := ℝ)]; exact hN
    rw [Subsingleton.elim X 0, LinearMap.map_zero, inner_zero_right, mul_zero]
  · let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    rw [(isMetricCompatible_leviCivitaConnection I).ricciTensor_comm
        (cov := leviCivitaConnection I M) (torsion_leviCivitaConnection_eq_zero I) x
        (mgradient I w x) X,
      (leviCivitaConnection I M).ricciTensor_eq_sum_inner x b X (mgradient I w x)]
    simp_rw [riemannCurvature_mgradient_of_isClosedConformalGradient hw x _ X,
      real_inner_smul_right, inner_sub_right, real_inner_smul_right]
    have hsum_self : (∑ i, inner ℝ (b i) (b i)) = (Module.finrank ℝ E : ℝ) := by
      simp [b.orthonormal.norm_eq_one]; rfl
    have hsum_one : (∑ i, (1 / (Module.finrank ℝ E : ℝ)) *
          (inner ℝ (b i) (mgradient I (laplaceBeltrami I w) x) * inner ℝ (b i) X -
            inner ℝ X (mgradient I (laplaceBeltrami I w) x) * inner ℝ (b i) (b i))) =
        (1 / (Module.finrank ℝ E : ℝ)) *
          (∑ i, inner ℝ (mgradient I (laplaceBeltrami I w) x) (b i) * inner ℝ (b i) X -
            inner ℝ X (mgradient I (laplaceBeltrami I w) x) * ∑ i, inner ℝ (b i) (b i)) := by
      simp_rw [real_inner_comm (b _) (mgradient I (laplaceBeltrami I w) x)]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_one, b.sum_inner_mul_inner, hsum_self,
      real_inner_comm X (mgradient I (laplaceBeltrami I w) x)]
    have hN' : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN; field_simp [hN']; ring

/-- Symmetric form `Ric(X, ∇w) = -((N - 1) / N) ⟪∇(Δw), X⟫`. -/
theorem ricciTensor_right_mgradient_of_isClosedConformalGradient {w : M → ℝ}
    (hw : IsClosedConformalGradient I w) (x : M) (X : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x X (mgradient I w x) =
      -(((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) *
        inner ℝ (mgradient I (laplaceBeltrami I w) x) X := by
  rw [(isMetricCompatible_leviCivitaConnection I).ricciTensor_comm (cov := leviCivitaConnection I M)
    (torsion_leviCivitaConnection_eq_zero I) x X (mgradient I w x)]
  exact ricciTensor_mgradient_of_isClosedConformalGradient hw x X

end ClosedConformalCurvature

/-! ### 3. Divergence identities for gradient vector fields -/

section GradientSelfC2

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- For any `C²` function `v` at `x`, `∇_{∇v} (∇v) x = (1 / 2) ∇(‖∇v‖²) x`. -/
theorem leviCivitaConnection_mgradient_self_eq_half_mgradient_norm_sq {v : M → ℝ} {x : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) :
    leviCivitaConnection I M (mgradient I v) x (mgradient I v x) =
      (1 / 2 : ℝ) • mgradient I (fun y ↦ ‖mgradient I v y‖ ^ 2) x := by
  let _ : IsManifold I (1 + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hG : MDiffAt (T% (mgradient I v)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hv)).mdifferentiableAt
      (by simp)
  apply ext_inner_right ℝ; intro X
  have hderiv := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E X) hG hG
  simp only [FiberBundle.extend_apply_self] at hderiv
  have hsym_in : inner ℝ (mgradient I v x) (leviCivitaConnection I M (mgradient I v) x X) =
      inner ℝ (leviCivitaConnection I M (mgradient I v) x X) (mgradient I v x) := real_inner_comm ..
  rw [real_inner_smul_left, inner_mgradient,
    show (fun y ↦ ‖mgradient I v y‖ ^ 2) = fun y ↦ inner ℝ (mgradient I v y) (mgradient I v y) from
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm,
    hderiv, hsym_in, ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    hessian_symm x hv (mgradient I v x) X]; ring

end GradientSelfC2

section DivergenceIdentities

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma divergence_sub_const_mul_laplaceBeltrami_smul {v u : M → ℝ}
    {X : (y : M) → TangentSpace I y} (hX : CMDiff ∞ (T% X))
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (c : ℝ) (x : M) :
    divergence I (fun y ↦ X y - (c * laplaceBeltrami I v y) • mgradient I u y) x =
      divergence I X x - c * laplaceBeltrami I v x * laplaceBeltrami I u x -
        c * inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I u x) := by
  have hΔ := contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl hv
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hGu : CMDiff ∞ (T% (mgradient I u)) := contMDiff_mgradient hu
  let B : (y : M) → TangentSpace I y := laplaceBeltrami I v • mgradient I u
  have hB_md : MDiffAt (T% B) x :=
    (hΔ.mdifferentiableAt (by simp)).smul_section (hGu.mdifferentiableAt (by simp))
  have heq : (fun y ↦ X y - (c * laplaceBeltrami I v y) • mgradient I u y) = X + (-c) • B := by
    ext y; change X y - (c * laplaceBeltrami I v y) • mgradient I u y =
      X y + (-c) • (laplaceBeltrami I v y • mgradient I u y)
    rw [smul_smul, neg_mul, neg_smul, ← sub_eq_add_neg]
  rw [heq, divergence_add I X ((-c) • B) x (hX.mdifferentiableAt (by simp))
      (mdifferentiableAt_const.smul_section hB_md), divergence_smul I (-c) B x hB_md,
    divergence_smul_function I (laplaceBeltrami I v) (mgradient I u) x
      (hΔ.mdifferentiableAt (by simp)) (hGu.mdifferentiableAt (by simp)),
    ← laplaceBeltrami_def, ← inner_mgradient]; ring

variable [T2Space M]

/-- **Divergence of `(1 / 2) ∇(‖∇v‖²)`** (traceless Bochner divergence identity). -/
theorem divergence_half_mgradient_norm_sq_mgradient {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (x : M) :
    divergence I (fun y ↦ (1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I v z‖ ^ 2) y) x =
      tracelessHessianSqNorm I v x + laplaceBeltrami I v x ^ 2 / (Module.finrank ℝ E : ℝ) +
        inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I v x) +
        (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hGnorm : CMDiff ∞ (T% (mgradient I (fun z ↦ ‖mgradient I v z‖ ^ 2))) :=
    contMDiff_mgradient (contMDiff_norm_sq_mgradient (n := ∞) hv)
  rw [show (fun y ↦ (1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I v z‖ ^ 2) y) =
      (1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I v z‖ ^ 2) from rfl,
    divergence_smul I (1 / 2 : ℝ) _ x (hGnorm.mdifferentiableAt (by simp)),
    ← laplaceBeltrami_def, laplaceBeltrami_norm_sq_mgradient_traceless I hv x]

/-- **Divergence of `∇_{∇v} ∇v`** (`d = 2` special case of the gradient-self identity). -/
theorem divergence_leviCivita_mgradient_self {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) (x : M) :
    divergence I (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I v y)) x =
      tracelessHessianSqNorm I v x + laplaceBeltrami I v x ^ 2 / (Module.finrank ℝ E : ℝ) +
        inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I v x) +
        (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x) := by
  rw [show (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I v y)) =
      fun y ↦ (1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I v z‖ ^ 2) y from
    funext fun y ↦ leviCivitaConnection_mgradient_self_eq_half_mgradient_norm_sq
      ((hv.of_le (by simp)).contMDiffAt), divergence_half_mgradient_norm_sq_mgradient hv x]

/-- **Gradient-self divergence identity** for `∇_{∇v} ∇v - (c Δv) ∇v` (`c : ℝ`). -/
theorem divergence_leviCivita_mgradient_self_sub_smul {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (c : ℝ) (x : M) :
    divergence I (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
        (c * laplaceBeltrami I v y) • mgradient I v y) x =
      tracelessHessianSqNorm I v x +
        (1 / (Module.finrank ℝ E : ℝ) - c) * laplaceBeltrami I v x ^ 2 +
        (1 - c) * inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I v x) +
        (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I v)) := contMDiff_mgradient hv
  rw [divergence_sub_const_mul_laplaceBeltrami_smul
    ((leviCivitaConnection I M).contMDiff_apply hG hG) hv hv c x,
    divergence_leviCivita_mgradient_self hv x]; ring

/-- **Gradient-self divergence identity** for `∇_{∇v} ∇v - (Δv / d) ∇v`. -/
theorem divergence_leviCivita_mgradient_self_sub_div_smul {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (d : ℝ) (x : M) :
    divergence I (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
        (laplaceBeltrami I v y / d) • mgradient I v y) x =
      tracelessHessianSqNorm I v x +
        (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I v x ^ 2 +
        (1 - 1 / d) * inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I v x) +
        (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x) := by
  simpa [one_div, div_eq_inv_mul] using
    divergence_leviCivita_mgradient_self_sub_smul hv d⁻¹ x

/-- **Divergence of `∇_{∇w} ∇v` for a closed conformal gradient `w`**. -/
theorem divergence_leviCivita_mgradient_mgradient_of_isClosedConformalGradient
    {w v : M → ℝ} (hw : IsClosedConformalGradient I w) (hv : ContMDiff I 𝓘(ℝ) ∞ v) (x : M) :
    divergence I (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I w y)) x =
      (1 / (Module.finrank ℝ E : ℝ)) * laplaceBeltrami I v x * laplaceBeltrami I w x +
        inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I w x) -
        (1 - 1 / (Module.finrank ℝ E : ℝ)) *
          inner ℝ (mgradient I (laplaceBeltrami I w) x) (mgradient I v x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  by_cases hN : Module.finrank ℝ E = 0
  · have hsub : Subsingleton (TangentSpace I x) := by
      rw [← Module.finrank_zero_iff (R := ℝ)]; exact hN
    rw [divergence_eq_sum_inner I _ x b,
      show (∑ i, inner ℝ (leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M
        (mgradient I v) y (mgradient I w y)) x (b i)) (b i)) = 0 from
        Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hN ▸ i),
      Subsingleton.elim (mgradient I w x) 0, Subsingleton.elim (mgradient I v x) 0]; simp [hN]
  · let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hGv : CMDiff ∞ (T% (mgradient I v)) := contMDiff_mgradient hv
    have hGw : CMDiff ∞ (T% (mgradient I w)) := contMDiff_mgradient hw.1
    rw [divergence_eq_sum_inner I _ x b]
    have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        inner ℝ (leviCivitaConnection I M (fun y ↦ leviCivitaConnection I M (mgradient I v) y
            (mgradient I w y)) x (b i)) (b i) =
          inner ℝ ((leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
              (mgradient I v) x (b i) (b i)) (mgradient I w x) +
            (laplaceBeltrami I w x / (Module.finrank ℝ E : ℝ)) * hessian I v x (b i) (b i) := by
      have hsec := (leviCivitaConnection I M).secondCovariantDerivative_apply
        (leviCivitaConnection I M) hGv x hGw (b i)
      have heq : leviCivitaConnection I M
            (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I w y)) x (b i) =
          (leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
              (mgradient I v) x (b i) (mgradient I w x) +
            leviCivitaConnection I M (mgradient I v) x
              (leviCivitaConnection I M (mgradient I w) x (b i)) := by rw [hsec]; abel
      rw [heq, inner_add_left,
        inner_secondCovariantDerivative_mgradient_comm hv x (b i) (mgradient I w x) (b i),
        hw.leviCivitaConnection_mgradient_eq x (b i), map_smul, real_inner_smul_left,
        ← I.hessian_eq_inner_leviCivitaConnection_mgradient]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_inner_secondCovariantDerivative_mgradient_self hv x b,
      ← laplaceBeltrami_eq_sum_hessian I v x b,
      ricciTensor_mgradient_of_isClosedConformalGradient hw x (mgradient I v x), inner_mgradient]
    have hN' : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN; field_simp [hN']; ring

/-- **Conformal-gradient divergence identity** (`IsClosedConformalGradient I w`, `c : ℝ`). -/
theorem divergence_leviCivita_mgradient_sub_smul_of_isClosedConformalGradient
    {w v : M → ℝ} (hw : IsClosedConformalGradient I w) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (c : ℝ) (x : M) :
    divergence I (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I w y) -
        (c * laplaceBeltrami I v y) • mgradient I w y) x =
      (1 / (Module.finrank ℝ E : ℝ) - c) * laplaceBeltrami I v x * laplaceBeltrami I w x -
        (1 - 1 / (Module.finrank ℝ E : ℝ)) *
          inner ℝ (mgradient I (laplaceBeltrami I w) x) (mgradient I v x) +
        (1 - c) * inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I w x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hGv : CMDiff ∞ (T% (mgradient I v)) := contMDiff_mgradient hv
  have hGw : CMDiff ∞ (T% (mgradient I w)) := contMDiff_mgradient hw.1
  rw [divergence_sub_const_mul_laplaceBeltrami_smul
    ((leviCivitaConnection I M).contMDiff_apply hGw hGv) hv hw.1 c x,
    divergence_leviCivita_mgradient_mgradient_of_isClosedConformalGradient hw hv x]; ring

/-- **Conformal-gradient divergence identity** (`IsClosedConformalGradient I w`, `d : ℝ`). -/
theorem divergence_leviCivita_mgradient_sub_div_smul_of_isClosedConformalGradient
    {w v : M → ℝ} (hw : IsClosedConformalGradient I w) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (d : ℝ) (x : M) :
    divergence I (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I w y) -
        (laplaceBeltrami I v y / d) • mgradient I w y) x =
      (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I v x * laplaceBeltrami I w x -
        (1 - 1 / (Module.finrank ℝ E : ℝ)) *
          inner ℝ (mgradient I (laplaceBeltrami I w) x) (mgradient I v x) +
        (1 - 1 / d) * inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I w x) := by
  simpa [one_div, div_eq_inv_mul] using
    divergence_leviCivita_mgradient_sub_smul_of_isClosedConformalGradient hw hv d⁻¹ x

end DivergenceIdentities

section PowerCalculus

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma divergence_mul_smul_eq {w : M → ℝ} {X : (y : M) → TangentSpace I y}
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hX : CMDiff ∞ (T% X)) (x : M) :
    divergence I (fun y ↦ w y • X y) x =
      w x * divergence I X x + inner ℝ (X x) (mgradient I w x) := by
  rw [show (fun y ↦ w y • X y) = w • X from rfl,
    divergence_smul_function I w X x (hw.mdifferentiableAt (by simp))
      (hX.mdifferentiableAt (by simp)), ← inner_mgradient_right]

private lemma divergence_rpow_smul_eq {v : M → ℝ} {X : (y : M) → TangentSpace I y}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) (hX : CMDiff ∞ (T% X)) (p : ℝ) (x : M) :
    divergence I (fun y ↦ v y ^ p • X y) x =
      v x ^ p * divergence I X x + p * v x ^ (p - 1) * inner ℝ (X x) (mgradient I v x) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [divergence_mul_smul_eq (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') p) hX x,
    mgradient_rpow_const (hv.mdifferentiableAt (by simp)) (hv_pos x).ne' p, real_inner_smul_right]

private lemma cmdiff_leviCivita_sub_const_mul {v w : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (c : ℝ) :
    CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I w y) -
      (c * laplaceBeltrami I v y) • mgradient I w y)) := by
  have hΔ := contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl hv
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hGv : CMDiff ∞ (T% (mgradient I v)) := contMDiff_mgradient hv
  have hGw : CMDiff ∞ (T% (mgradient I w)) := contMDiff_mgradient hw
  exact ((leviCivitaConnection I M).contMDiff_apply hGw hGv).sub_section
    ((contMDiff_const.mul hΔ).smul_section hGw)

private lemma cmdiff_leviCivita_sub_div {v w : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (d : ℝ) :
    CMDiff ∞ (T% (fun y ↦ leviCivitaConnection I M (mgradient I v) y (mgradient I w y) -
      (laplaceBeltrami I v y / d) • mgradient I w y)) := by
  simpa only [div_eq_inv_mul] using cmdiff_leviCivita_sub_const_mul hv hw d⁻¹

/-- **Power-weighted gradient divergence**: `div (v ^ p • ∇v) = v ^ p Δv + p v ^ (p - 1) ‖∇v‖²`. -/
theorem divergence_rpow_smul_mgradient {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hv_pos : ∀ y, 0 < v y) (p : ℝ) (x : M) :
    divergence I (fun y ↦ v y ^ p • mgradient I v y) x =
      v x ^ p * laplaceBeltrami I v x + p * v x ^ (p - 1) * ‖mgradient I v x‖ ^ 2 := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  rw [divergence_rpow_smul_eq hv hv_pos (contMDiff_mgradient hv) p x,
    ← laplaceBeltrami_def, real_inner_self_eq_norm_sq]

/-- **Laplace–Beltrami of a real power** `u ^ r` (`u > 0`). -/
theorem laplaceBeltrami_rpow_const {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hu_pos : ∀ y, 0 < u y) (r : ℝ) (x : M) :
    laplaceBeltrami I (fun y ↦ u y ^ r) x =
      r * u x ^ (r - 1) * laplaceBeltrami I u x +
        r * (r - 1) * u x ^ (r - 2) * ‖mgradient I u x‖ ^ 2 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let Y : (y : M) → TangentSpace I y := fun y ↦ u y ^ (r - 1) • mgradient I u y
  have hY : CMDiff ∞ (T% Y) :=
    (hu.rpow_const_of_ne (fun y ↦ (hu_pos y).ne') (r - 1)).smul_section (contMDiff_mgradient hu)
  have hgrad : mgradient I (fun y ↦ u y ^ r) = r • Y := funext fun y ↦ by
    rw [mgradient_rpow_const (hu.mdifferentiableAt (by simp)) (hu_pos y).ne' r,
      Pi.smul_apply, smul_smul]
  rw [laplaceBeltrami_def, hgrad, divergence_smul I r Y x (hY.mdifferentiableAt (by simp)),
    divergence_rpow_smul_mgradient hu hu_pos (r - 1) x, show r - 1 - 1 = r - 2 by ring]; ring

/-- **P-function PDE for powers of positive harmonic functions**: if `u > 0` and `Δu = 0`, then
`Δ(u ^ r) = ((r - 1) / r) (u ^ r)⁻¹ ‖∇(u ^ r)‖²` for `r ≠ 0`. -/
theorem laplaceBeltrami_rpow_of_laplaceBeltrami_eq_zero {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ y, 0 < u y)
    (hu_harm : ∀ y, laplaceBeltrami I u y = 0) {r : ℝ} (hr : r ≠ 0) (x : M) :
    laplaceBeltrami I (fun y ↦ u y ^ r) x =
      ((r - 1) / r) * (u x ^ r)⁻¹ * ‖mgradient I (fun y ↦ u y ^ r) x‖ ^ 2 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hexp : (u x ^ r)⁻¹ * (u x ^ (r - 1)) ^ 2 = u x ^ (r - 2) := by
    rw [← Real.rpow_neg (hu_pos x).le r, sq, ← Real.rpow_add (hu_pos x),
      ← Real.rpow_add (hu_pos x)]; congr 1; ring
  rw [laplaceBeltrami_rpow_const hu hu_pos r x, hu_harm x, mul_zero, zero_add,
    mgradient_rpow_const (hu.mdifferentiableAt (by simp)) (hu_pos x).ne' r, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
    show (r - 1) / r * (u x ^ r)⁻¹ * (r ^ 2 * (u x ^ (r - 1)) ^ 2 * ‖mgradient I u x‖ ^ 2) =
      ((r - 1) / r * r ^ 2) * ((u x ^ r)⁻¹ * (u x ^ (r - 1)) ^ 2) * ‖mgradient I u x‖ ^ 2 by ring,
    hexp]; field_simp [hr]

/-- **Power-Laplacian gradient divergence** for `(v ^ b Δv) • ∇v`. -/
theorem divergence_rpow_mul_laplaceBeltrami_smul_mgradient {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) (b : ℝ) (x : M) :
    divergence I (fun y ↦ (v y ^ b * laplaceBeltrami I v y) • mgradient I v y) x =
      v x ^ b * laplaceBeltrami I v x ^ 2 +
        b * v x ^ (b - 1) * laplaceBeltrami I v x * ‖mgradient I v x‖ ^ 2 +
        v x ^ b * inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I v x) := by
  have hΔ := contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl le_rfl hv
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let Y : (y : M) → TangentSpace I y := fun y ↦ v y ^ b • mgradient I v y
  have hY : CMDiff ∞ (T% Y) :=
    (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') b).smul_section (contMDiff_mgradient hv)
  rw [show (fun y ↦ (v y ^ b * laplaceBeltrami I v y) • mgradient I v y) =
      fun y ↦ laplaceBeltrami I v y • Y y by
        ext y; change (v y ^ b * _) • _ = _ • (v y ^ b • _); rw [smul_smul, mul_comm],
    divergence_mul_smul_eq hΔ hY x, divergence_rpow_smul_mgradient hv hv_pos b x]
  simp only [Y, real_inner_smul_left, real_inner_comm (mgradient I v x)]; ring

variable [T2Space M]

/-- **Power-weighted Bochner divergence** for `v ^ b • ((1 / 2) • ∇(‖∇v‖²))`. -/
theorem divergence_rpow_smul_half_mgradient_norm_sq {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) (b : ℝ) (x : M) :
    divergence I (fun y ↦ v y ^ b •
        ((1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I v z‖ ^ 2) y)) x =
      v x ^ b * (tracelessHessianSqNorm I v x +
          laplaceBeltrami I v x ^ 2 / (Module.finrank ℝ E : ℝ) +
          inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I v x) +
          (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x)) +
        b * v x ^ (b - 1) * inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x))
          (mgradient I v x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hG : CMDiff ∞ (T% (mgradient I v)) := contMDiff_mgradient hv
  rw [show (fun y ↦ v y ^ b • ((1 / 2 : ℝ) • mgradient I (fun z ↦ ‖mgradient I v z‖ ^ 2) y)) =
      fun y ↦ v y ^ b • leviCivitaConnection I M (mgradient I v) y (mgradient I v y) from
    funext fun y ↦ by rw [leviCivitaConnection_mgradient_self_eq_half_mgradient_norm_sq
      ((hv.of_le (by simp)).contMDiffAt)],
    divergence_rpow_smul_eq hv hv_pos ((leviCivitaConnection I M).contMDiff_apply hG hG) b x,
    divergence_leviCivita_mgradient_self hv x]

/-- **General power-weighted divergence identity** (`v > 0`, `m c : ℝ`). -/
theorem divergence_rpow_leviCivita_mgradient_sub_smul {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) (m c : ℝ) (x : M) :
    divergence I (fun y ↦ v y ^ (1 - m) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (c * laplaceBeltrami I v y) • mgradient I v y)) x =
      v x ^ (1 - m) *
        (tracelessHessianSqNorm I v x +
          (1 / (Module.finrank ℝ E : ℝ) - c) * laplaceBeltrami I v x ^ 2 +
          (1 - c) * inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I v x) +
          (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x) +
          (1 - m) * (v x)⁻¹ *
            inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
              (c * laplaceBeltrami I v x) • mgradient I v x) (mgradient I v x)) := by
  rw [divergence_rpow_smul_eq hv hv_pos (cmdiff_leviCivita_sub_const_mul hv hv c) (1 - m) x,
    divergence_leviCivita_mgradient_self_sub_smul hv c x,
    show v x ^ (1 - m - 1) = v x ^ (1 - m) * (v x)⁻¹ by
      rw [← Real.rpow_neg_one (v x), ← Real.rpow_add (hv_pos x)]; congr 1]; ring

/-- **General power-weighted divergence identity** (`v > 0`, `m d : ℝ`). -/
theorem divergence_rpow_leviCivita_mgradient_sub_div_smul {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) (m d : ℝ) (x : M) :
    divergence I (fun y ↦ v y ^ (1 - m) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (laplaceBeltrami I v y / d) • mgradient I v y)) x =
      v x ^ (1 - m) *
        (tracelessHessianSqNorm I v x +
          (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I v x ^ 2 +
          (1 - 1 / d) * inner ℝ (mgradient I (laplaceBeltrami I v) x) (mgradient I v x) +
          (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x) +
          (1 - m) * (v x)⁻¹ *
            inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
              (laplaceBeltrami I v x / d) • mgradient I v x) (mgradient I v x)) := by
  simpa [one_div, div_eq_inv_mul] using
    divergence_rpow_leviCivita_mgradient_sub_smul hv hv_pos m d⁻¹ x

end PowerCalculus

/-! ### 4. Conformal P-function completed-square tensor, PDE identities, and positivity -/

section ConformalPFunctionTensor

variable (I) [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **completed-square traceless bilinear tensor**
`T_c = (∇²v - (Δv / N) g) + c (dv ⊗ dv - (‖∇v‖² / N) g)` at `x` (`N = Module.finrank ℝ E`). -/
@[expose] def conformalPFunctionCompletedTensor (c : ℝ) (v : M → ℝ) (x : M) :
    BilinForm ℝ (TangentSpace I x) :=
  tracelessHessian I v x + c •
    ((mvfderiv I v x).toLinearMap.smulRight (mvfderiv I v x).toLinearMap -
      (‖mgradient I v x‖ ^ 2 / (Module.finrank ℝ E : ℝ)) • innerₗ (TangentSpace I x))

/-- Definitional expansion of `conformalPFunctionCompletedTensor`. -/
theorem conformalPFunctionCompletedTensor_def (c : ℝ) (v : M → ℝ) (x : M) :
    conformalPFunctionCompletedTensor I c v x = tracelessHessian I v x +
      c • ((mvfderiv I v x).toLinearMap.smulRight (mvfderiv I v x).toLinearMap -
        (‖mgradient I v x‖ ^ 2 / (Module.finrank ℝ E : ℝ)) • innerₗ (TangentSpace I x)) := rfl

@[simp, grind =] theorem conformalPFunctionCompletedTensor_apply (c : ℝ) (v : M → ℝ) (x : M)
    (X Y : TangentSpace I x) :
    conformalPFunctionCompletedTensor I c v x X Y = tracelessHessian I v x X Y +
      c * (mvfderiv I v x X * mvfderiv I v x Y -
        (‖mgradient I v x‖ ^ 2 / (Module.finrank ℝ E : ℝ)) * inner ℝ X Y) := by
  simp only [conformalPFunctionCompletedTensor, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
    innerₗ_apply_apply, smul_eq_mul]

/-- The completed-square traceless tensor of a `C²` function at `x` is symmetric. -/
theorem conformalPFunctionCompletedTensor_isSymm {v : M → ℝ} {x : M}
    (hv : ContMDiffAt I 𝓘(ℝ) 2 v x) (c : ℝ) :
    (conformalPFunctionCompletedTensor I c v x).IsSymm :=
  ⟨fun X Y ↦ by
    simp only [conformalPFunctionCompletedTensor_apply, tracelessHessian_apply,
      hessian_symm x hv X Y, real_inner_comm X Y, mul_comm (mvfderiv I v x X)]⟩

@[simp, grind =] theorem bilinFormTrace_conformalPFunctionCompletedTensor (c : ℝ) (v : M → ℝ)
    (x : M) :
    LinearMap.BilinMap.metricTrace (conformalPFunctionCompletedTensor I c v x) = 0 := by
  have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  let Q := (mvfderiv I v x).toLinearMap.smulRight (mvfderiv I v x).toLinearMap
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have htrQ : LinearMap.BilinMap.metricTrace Q = ‖mgradient I v x‖ ^ 2 := by
    rw [LinearMap.BilinMap.metricTrace_eq_sum _ b]
    have hsum : (∑ i, Q (b i) (b i)) =
        ∑ i, inner ℝ (mgradient I v x) (b i) * inner ℝ (b i) (mgradient I v x) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Q, LinearMap.smulRight_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        smul_eq_mul, ← inner_mgradient_right, real_inner_comm (b i)]
    rw [hsum, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq]
  rw [conformalPFunctionCompletedTensor_def, map_add, bilinFormTrace_tracelessHessian, zero_add,
    map_smul, sub_eq_add_neg, map_add, map_neg, map_smul, htrQ,
    LinearMap.BilinMap.metricTrace_inner, hfin]
  simp only [smul_eq_mul]
  by_cases hN : Module.finrank ℝ E = 0
  · have hsub : Subsingleton (TangentSpace I x) := by
      rw [← Module.finrank_zero_iff (R := ℝ)]; exact hN
    rw [Subsingleton.elim (mgradient I v x) 0]; simp [hN]
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]; ring

/-- **Squared Hilbert–Schmidt norm of `conformalPFunctionCompletedTensor`** for arbitrary scalar
weight `c : ℝ` (`0 < N`). -/
theorem hilbertSchmidtNormSq_conformalPFunctionCompletedTensor {v : M → ℝ}
    (hN : 0 < Module.finrank ℝ E) (c : ℝ) (x : M) :
    BilinForm.hilbertSchmidtNormSq (conformalPFunctionCompletedTensor I c v x) =
      tracelessHessianSqNorm I v x +
        2 * c * (inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x))
            (mgradient I v x) -
          (laplaceBeltrami I v x / (Module.finrank ℝ E : ℝ)) * ‖mgradient I v x‖ ^ 2) +
        c ^ 2 * (((Module.finrank ℝ E : ℝ) - 1) / (Module.finrank ℝ E : ℝ)) *
          ‖mgradient I v x‖ ^ 4 := by
  have hN' : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  let A : BilinForm ℝ (TangentSpace I x) := tracelessHessian I v x
  let Q := (mvfderiv I v x).toLinearMap.smulRight (mvfderiv I v x).toLinearMap
  let B₀ : BilinForm ℝ (TangentSpace I x) := Q - (‖mgradient I v x‖ ^ 2 / N) • innerₗ _
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hQ_inner (k : BilinForm ℝ (TangentSpace I x)) :
      BilinForm.hilbertSchmidtInner k Q = k (mgradient I v x) (mgradient I v x) := by
    rw [BilinForm.hilbertSchmidtInner_eq_sum _ _ b]
    have hrow (i) : (∑ j, k (b i) (b j) * Q (b i) (b j)) =
        inner ℝ (b i) (mgradient I v x) * k (b i) (mgradient I v x) := by
      calc ∑ j, k (b i) (b j) * Q (b i) (b j)
          = inner ℝ (b i) (mgradient I v x) *
              ∑ j, inner ℝ (b j) (mgradient I v x) * k (b i) (b j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Q, LinearMap.smulRight_apply, LinearMap.smul_apply,
              ContinuousLinearMap.coe_coe, smul_eq_mul, ← inner_mgradient_right]; ring
        _ = inner ℝ (b i) (mgradient I v x) * k (b i) (mgradient I v x) := by
            congr 1; simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, b.sum_repr']
    calc ∑ i, ∑ j, k (b i) (b j) * Q (b i) (b j)
        = ∑ i, inner ℝ (b i) (mgradient I v x) * k (b i) (mgradient I v x) := by simp_rw [hrow]
      _ = (∑ i, inner ℝ (b i) (mgradient I v x) • k (b i)) (mgradient I v x) := by
          simp only [← smul_eq_mul, LinearMap.sum_apply, LinearMap.smul_apply]
      _ = k (mgradient I v x) (mgradient I v x) := by simp_rw [← map_smul, ← map_sum, b.sum_repr']
  have htrB₀ : LinearMap.BilinMap.metricTrace B₀ = 0 := by
    have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
    have htrQ : LinearMap.BilinMap.metricTrace Q = ‖mgradient I v x‖ ^ 2 := by
      rw [← BilinForm.hilbertSchmidtInner_innerₗ_left, hQ_inner, innerₗ_apply_apply,
        real_inner_self_eq_norm_sq]
    rw [show B₀ = Q - (‖mgradient I v x‖ ^ 2 / N) • innerₗ (TangentSpace I x) from rfl,
      sub_eq_add_neg, map_add, map_neg, map_smul, htrQ, LinearMap.BilinMap.metricTrace_inner, hfin,
      smul_eq_mul, div_mul_cancel₀ _ hN', add_neg_cancel]
  have hB₀_eq : B₀ = Q + (-1 : ℝ) • ((‖mgradient I v x‖ ^ 2 / N) • innerₗ (TangentSpace I x)) := by
    ext X Y; simp [B₀, sub_eq_add_neg]
  have hAB₀ : BilinForm.hilbertSchmidtInner A B₀ =
      inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x)) (mgradient I v x) -
        (laplaceBeltrami I v x / N) * ‖mgradient I v x‖ ^ 2 := by
    rw [hB₀_eq, BilinForm.hilbertSchmidtInner_add_right, BilinForm.hilbertSchmidtInner_smul_right,
      BilinForm.hilbertSchmidtInner_smul_right, BilinForm.hilbertSchmidtInner_innerₗ_right,
      bilinFormTrace_tracelessHessian, mul_zero, mul_zero, add_zero, hQ_inner,
      tracelessHessian_apply, I.hessian_eq_inner_leviCivitaConnection_mgradient,
      real_inner_self_eq_norm_sq]
  have hB₀_sq : BilinForm.hilbertSchmidtNormSq B₀ = ((N - 1) / N) * ‖mgradient I v x‖ ^ 4 := by
    rw [BilinForm.hilbertSchmidtNormSq_def]; conv_lhs => arg 1; rw [hB₀_eq]
    rw [BilinForm.hilbertSchmidtInner_add_left, BilinForm.hilbertSchmidtInner_smul_left,
      BilinForm.hilbertSchmidtInner_smul_left, BilinForm.hilbertSchmidtInner_innerₗ_left,
      htrB₀, mul_zero, mul_zero, add_zero, BilinForm.hilbertSchmidtInner_comm, hQ_inner,
      show B₀ = Q - (‖mgradient I v x‖ ^ 2 / N) • innerₗ (TangentSpace I x) from rfl,
      LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    simp only [Q, LinearMap.smulRight_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      innerₗ_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul, ← inner_mgradient_right]
    field_simp [hN']
  rw [show conformalPFunctionCompletedTensor I c v x = A + c • B₀ from rfl,
    BilinForm.hilbertSchmidtNormSq_def, BilinForm.hilbertSchmidtInner_add_left,
    BilinForm.hilbertSchmidtInner_add_right, BilinForm.hilbertSchmidtInner_add_right,
    BilinForm.hilbertSchmidtInner_smul_left, BilinForm.hilbertSchmidtInner_smul_right,
    BilinForm.hilbertSchmidtInner_smul_left, BilinForm.hilbertSchmidtInner_smul_right,
    BilinForm.hilbertSchmidtInner_comm B₀ A, hAB₀, ← BilinForm.hilbertSchmidtNormSq_def,
    ← BilinForm.hilbertSchmidtNormSq_def, hB₀_sq, tracelessHessianSqNorm_def]; ring

end ConformalPFunctionTensor

section ConformalPFunctionPDE

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Under `Δv = (d / 2) v⁻¹ ‖∇v‖²` (`v > 0`, `d ≠ 0`),
`div (v ^ p • ∇v) = ((d + 2 p) / d) v ^ p Δv`. -/
theorem divergence_rpow_smul_mgradient_of_pFunctionPDE {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2)
    (p : ℝ) (x : M) :
    divergence I (fun y ↦ v y ^ p • mgradient I v y) x =
      ((d + 2 * p) / d) * v x ^ p * laplaceBeltrami I v x := by
  have hrpow : v x ^ (p - 1) = v x ^ p * (v x)⁻¹ := by
    rw [← Real.rpow_neg_one (v x), ← Real.rpow_add (hv_pos x)]; congr 1
  rw [divergence_rpow_smul_mgradient hv hv_pos p x, hrpow,
    show p * (v x ^ p * (v x)⁻¹) * ‖mgradient I v x‖ ^ 2 =
      p * v x ^ p * ((v x)⁻¹ * ‖mgradient I v x‖ ^ 2) by ring,
    show (v x)⁻¹ * ‖mgradient I v x‖ ^ 2 = (2 / d) * laplaceBeltrami I v x by
      rw [hpde x]; field_simp [hd]]; field_simp [hd]

/-- **Gradient of the P-function PDE**: `∇(Δv) = d v⁻¹ • (∇_{∇v} ∇v - (Δv / d) ∇v)`. -/
theorem mgradient_laplaceBeltrami_of_pFunctionPDE {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hv_pos : ∀ y, 0 < v y) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M) :
    mgradient I (laplaceBeltrami I v) x =
      (d * (v x)⁻¹) • (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
        (laplaceBeltrami I v x / d) • mgradient I v x) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hv_md : MDifferentiable I 𝓘(ℝ) v := fun y ↦ (hv y).mdifferentiableAt (by simp)
  have hinv_md : MDifferentiable I 𝓘(ℝ) (fun y ↦ (v y)⁻¹) :=
    fun y ↦ ((hv.inv₀ fun y ↦ (hv_pos y).ne') y).mdifferentiableAt (by simp)
  have hnorm_md : MDifferentiable I 𝓘(ℝ) (fun y ↦ ‖mgradient I v y‖ ^ 2) :=
    fun y ↦ (contMDiff_norm_sq_mgradient (n := ∞) hv y).mdifferentiableAt (by simp)
  have hΔ_eq : laplaceBeltrami I v =
      (d / 2) • ((fun y ↦ (v y)⁻¹) * fun y ↦ ‖mgradient I v y‖ ^ 2) := by
    ext y; simp [hpde y, mul_assoc]
  have hm_inv : mgradient I (fun y ↦ (v y)⁻¹) x = -((v x) ^ 2)⁻¹ • mgradient I v x := by
    simpa only [Function.comp_def, neg_smul] using
      mgradient_comp_hasDerivAt (hasDerivAt_inv (hv_pos x).ne') (hv_md x)
  have hgrad_norm : mgradient I (fun y ↦ ‖mgradient I v y‖ ^ 2) x =
      (2 : ℝ) • leviCivitaConnection I M (mgradient I v) x (mgradient I v x) := by
    rw [leviCivitaConnection_mgradient_self_eq_half_mgradient_norm_sq
      ((hv.of_le (by simp)).contMDiffAt), smul_smul]; norm_num
  have hc₁ : (d / 2) * ((v x)⁻¹ * (2 : ℝ)) = d * (v x)⁻¹ := by ring
  have hc₂ : (d / 2) * (‖mgradient I v x‖ ^ 2 * -((v x) ^ 2)⁻¹) =
      -((d * (v x)⁻¹) * (laplaceBeltrami I v x / d)) := by
    rw [hpde x]; have hv0 := (hv_pos x).ne'; field_simp [hd, hv0]
  conv_lhs =>
    rw [hΔ_eq, mgradient_smul, Pi.smul_apply, mgradient_mul hinv_md hnorm_md]
    dsimp only; rw [hm_inv, hgrad_norm, smul_add]
  simp only [smul_smul, smul_sub]; rw [hc₁, hc₂, neg_smul, ← sub_eq_add_neg]

/-- **Closed-conformal divergence identity for `-div ((v^(1 - d) ⟪∇v, ∇w⟫) • ∇v)`.** -/
theorem neg_divergence_rpow_one_sub_inner_mgradient_smul_eq {w v : M → ℝ}
    (hw : IsClosedConformalGradient I w) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hv_pos : ∀ y, 0 < v y) (hN : 0 < Module.finrank ℝ E) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M) :
    -divergence I (fun y ↦
        (v y ^ (1 - d) * inner ℝ (mgradient I v y) (mgradient I w y)) • mgradient I v y) x =
      w x * divergence I (fun y ↦ v y ^ (1 - d) •
          (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
            (((d - 2) / d) * laplaceBeltrami I v y) • mgradient I v y)) x -
        divergence I (fun y ↦ (w y * v y ^ (1 - d)) •
          (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
            (((d - 2) / d) * laplaceBeltrami I v y) • mgradient I v y)) x -
        (2 / ((Module.finrank ℝ E : ℝ) * d)) * laplaceBeltrami I w x * v x ^ (2 - d) *
          laplaceBeltrami I v x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hN' : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hGv : CMDiff ∞ (T% (mgradient I v)) := contMDiff_mgradient hv
  have hGw : CMDiff ∞ (T% (mgradient I w)) := contMDiff_mgradient hw.1
  let Z : (y : M) → TangentSpace I y := fun y ↦ v y ^ (1 - d) •
    (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
      (((d - 2) / d) * laplaceBeltrami I v y) • mgradient I v y)
  have hZ : CMDiff ∞ (T% Z) :=
    (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).smul_section
      (cmdiff_leviCivita_sub_const_mul hv hv ((d - 2) / d))
  let φ : M → ℝ := fun y ↦ inner ℝ (mgradient I v y) (mgradient I w y)
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_inner_mgradient (n := ∞) hv hw.1
  let V : (y : M) → TangentSpace I y := fun y ↦ v y ^ (1 - d) • mgradient I v y
  have hV : CMDiff ∞ (T% V) :=
    (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).smul_section hGv
  have hVφ : inner ℝ (V x) (mgradient I φ x) = v x ^ (1 - d) *
      (inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x)) (mgradient I w x) +
        (laplaceBeltrami I w x / (Module.finrank ℝ E : ℝ)) * ‖mgradient I v x‖ ^ 2) := by
    have hmet := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (x := x)
      (mgradient I v) (hGv.mdifferentiableAt (by simp)) (hGw.mdifferentiableAt (by simp))
    dsimp only at hmet; rw [inner_mgradient_right]
    change mvfderiv I φ x (v x ^ (1 - d) • mgradient I v x) = _
    rw [map_smul, smul_eq_mul, hmet, hw.leviCivitaConnection_mgradient_eq x (mgradient I v x),
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hrp_norm : v x ^ (1 - d) * ‖mgradient I v x‖ ^ 2 =
      v x ^ (2 - d) * ((2 / d) * laplaceBeltrami I v x) := by
    have hrp_inv : v x ^ (1 - d) = v x ^ (2 - d) * (v x)⁻¹ := by
      rw [← Real.rpow_neg_one (v x), ← Real.rpow_add (hv_pos x)]; congr 1; ring
    rw [hrp_inv, mul_assoc, hpde x]; congr 1; field_simp [hd]
  rw [show (fun y ↦ (v y ^ (1 - d) * inner ℝ (mgradient I v y) (mgradient I w y)) •
        mgradient I v y) = fun y ↦ φ y • V y by
      ext y; change (v y ^ (1 - d) * φ y) • _ = φ y • (_ • _); rw [smul_smul, mul_comm],
    divergence_mul_smul_eq hφ hV x,
    show divergence I V x = ((d + 2 * (1 - d)) / d) * v x ^ (1 - d) * laplaceBeltrami I v x from
      divergence_rpow_smul_mgradient_of_pFunctionPDE hv hv_pos hd hpde (1 - d) x, hVφ,
    show (fun y ↦ v y ^ (1 - d) • (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
        (((d - 2) / d) * laplaceBeltrami I v y) • mgradient I v y)) = Z from rfl,
    show (fun y ↦ (w y * v y ^ (1 - d)) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (((d - 2) / d) * laplaceBeltrami I v y) • mgradient I v y)) = fun y ↦ w y • Z y by
      ext y; simp [Z, mul_smul],
    divergence_mul_smul_eq hw.1 hZ x,
    show inner ℝ (Z x) (mgradient I w x) = v x ^ (1 - d) *
      (inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x)) (mgradient I w x) -
        ((d - 2) / d) * laplaceBeltrami I v x * φ x) by
      simp only [Z, φ, real_inner_smul_left, inner_sub_left]]
  rw [show v x ^ (1 - d) * (inner ℝ (leviCivitaConnection I M (mgradient I v) x
          (mgradient I v x)) (mgradient I w x) +
        laplaceBeltrami I w x / (Module.finrank ℝ E : ℝ) * ‖mgradient I v x‖ ^ 2) =
      v x ^ (1 - d) * inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x))
        (mgradient I w x) + (laplaceBeltrami I w x / (Module.finrank ℝ E : ℝ)) *
        (v x ^ (1 - d) * ‖mgradient I v x‖ ^ 2) by ring, hrp_norm]; field_simp [hN', hd]; ring

variable [T2Space M]

/-- **Conformal P-function `v^(1 - d)` divergence identity** under `Δv = (d / 2) v⁻¹ ‖∇v‖²`. -/
theorem divergence_rpow_one_sub_leviCivita_mgradient_of_pFunctionPDE {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M) :
    divergence I (fun y ↦ v y ^ (1 - d) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (laplaceBeltrami I v y / d) • mgradient I v y)) x =
      v x ^ (1 - d) * (tracelessHessianSqNorm I v x +
          (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I v x ^ 2 +
          (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x)) := by
  rw [divergence_rpow_leviCivita_mgradient_sub_div_smul hv hv_pos d d x,
    mgradient_laplaceBeltrami_of_pFunctionPDE hv hv_pos hd hpde x, real_inner_smul_left]
  field_simp [hd]; ring

/-- **Divergence equation for `P = v⁻¹ ‖∇v‖²`** under `Δv = (d / 2) v⁻¹ ‖∇v‖²`. -/
theorem half_divergence_rpow_two_sub_mgradient_inv_mul_norm_sq {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M) :
    (1 / 2 : ℝ) * divergence I (fun y ↦ v y ^ (2 - d) •
        mgradient I (fun z ↦ (v z)⁻¹ * ‖mgradient I v z‖ ^ 2) y) x =
      v x ^ (1 - d) * (tracelessHessianSqNorm I v x +
          (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I v x ^ 2 +
          (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let Y : (y : M) → TangentSpace I y := fun y ↦ v y ^ (1 - d) •
    (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
      (laplaceBeltrami I v y / d) • mgradient I v y)
  have hY : CMDiff ∞ (T% Y) :=
    (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).smul_section
      (cmdiff_leviCivita_sub_div hv hv d)
  have hP : (fun z ↦ (v z)⁻¹ * ‖mgradient I v z‖ ^ 2) = (2 / d) • laplaceBeltrami I v := by
    ext z; simp only [Pi.smul_apply, smul_eq_mul, hpde z]; field_simp [hd]
  have hX : (fun y ↦ v y ^ (2 - d) • mgradient I (fun z ↦ (v z)⁻¹ * ‖mgradient I v z‖ ^ 2) y) =
      (2 : ℝ) • Y := funext fun y ↦ by
    have hrp_y : v y ^ (2 - d) * (v y)⁻¹ = v y ^ (1 - d) := by
      rw [← Real.rpow_neg_one (v y), ← Real.rpow_add (hv_pos y)]; congr 1; ring
    have hsc : v y ^ (2 - d) * ((2 / d) * (d * (v y)⁻¹)) = 2 * v y ^ (1 - d) := by
      rw [show v y ^ (2 - d) * ((2 / d) * (d * (v y)⁻¹)) =
        (2 / d * d) * (v y ^ (2 - d) * (v y)⁻¹) by ring, hrp_y]; field_simp [hd]
    rw [hP, mgradient_smul, Pi.smul_apply, mgradient_laplaceBeltrami_of_pFunctionPDE hv hv_pos
      hd hpde y, Pi.smul_apply]; simp only [Y, smul_smul]; rw [hsc]
  rw [hX, divergence_smul I (2 : ℝ) Y x (hY.mdifferentiableAt (by simp)),
    divergence_rpow_one_sub_leviCivita_mgradient_of_pFunctionPDE hv hv_pos hd hpde x]; ring

private lemma divergence_rpow_conformal_aux {w v : M → ℝ}
    (hw : IsClosedConformalGradient I w) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hv_pos : ∀ y, 0 < v y) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2)
    (p : ℝ) (x : M) :
    divergence I (fun y ↦ v y ^ p •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I w y) -
          (laplaceBeltrami I v y / d) • mgradient I w y)) x =
      (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I w x * v x ^ p *
          laplaceBeltrami I v x -
        (1 - 1 / (Module.finrank ℝ E : ℝ)) * v x ^ p *
          inner ℝ (mgradient I (laplaceBeltrami I w) x) (mgradient I v x) +
        (p + d - 1) * v x ^ (p - 1) *
          inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
            (laplaceBeltrami I v x / d) • mgradient I v x) (mgradient I w x) := by
  have hsym : inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I w x) -
        (laplaceBeltrami I v x / d) • mgradient I w x) (mgradient I v x) =
      inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
        (laplaceBeltrami I v x / d) • mgradient I v x) (mgradient I w x) := by
    have hv2 : ContMDiffAt I 𝓘(ℝ) 2 v x := (hv.of_le (by simp)).contMDiffAt
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      hessian_symm x hv2 (mgradient I w x) (mgradient I v x),
      real_inner_comm (mgradient I w x), real_inner_comm _ (mgradient I w x)]
  have hp_inv : v x ^ p * (v x)⁻¹ = v x ^ (p - 1) := by
    rw [← Real.rpow_neg_one (v x), ← Real.rpow_add (hv_pos x)]; congr 1
  rw [divergence_rpow_smul_eq hv hv_pos (cmdiff_leviCivita_sub_div hv hw.1 d) p x,
    divergence_leviCivita_mgradient_sub_div_smul_of_isClosedConformalGradient hw hv d x, hsym,
    mgradient_laplaceBeltrami_of_pFunctionPDE hv hv_pos hd hpde x, real_inner_smul_left,
    mul_add, show v x ^ p * ((1 - 1 / d) * (d * (v x)⁻¹ *
      inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
        (laplaceBeltrami I v x / d) • mgradient I v x) (mgradient I w x))) =
    (1 - 1 / d) * d * (v x ^ p * (v x)⁻¹) *
      inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
        (laplaceBeltrami I v x / d) • mgradient I v x) (mgradient I w x) by ring, hp_inv]
  field_simp [hd]; ring

/-- **Weighted Pohozaev-type identity at exponent `2 - d`.** -/
theorem divergence_rpow_two_sub_leviCivita_mgradient_of_isClosedConformalGradient
    {w v : M → ℝ} (hw : IsClosedConformalGradient I w) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hv_pos : ∀ y, 0 < v y) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M) :
    divergence I (fun y ↦ v y ^ (2 - d) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I w y) -
          (laplaceBeltrami I v y / d) • mgradient I w y)) x =
      (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I w x * v x ^ (2 - d) *
          laplaceBeltrami I v x -
        (1 - 1 / (Module.finrank ℝ E : ℝ)) * v x ^ (2 - d) *
          inner ℝ (mgradient I (laplaceBeltrami I w) x) (mgradient I v x) +
        v x ^ (1 - d) * inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
          (laplaceBeltrami I v x / d) • mgradient I v x) (mgradient I w x) := by
  rw [divergence_rpow_conformal_aux hw hv hv_pos hd hpde (2 - d) x,
    show (2 - d) + d - 1 = 1 by ring, show (2 - d) - 1 = 1 - d by ring, one_mul]

/-- **Conformal-weight `w v^(1 - d)` P-function combination** under `Δv = (d / 2) v⁻¹ ‖∇v‖²`. -/
theorem mul_rpow_one_sub_pFunction_eq_divergence_sub_conformal
    {w v : M → ℝ} (hw : IsClosedConformalGradient I w) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hv_pos : ∀ y, 0 < v y) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M) :
    w x * (v x ^ (1 - d) * (tracelessHessianSqNorm I v x +
          (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I v x ^ 2 +
          (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x))) =
      divergence I (fun y ↦ (w y * v y ^ (1 - d)) •
          (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
            (laplaceBeltrami I v y / d) • mgradient I v y)) x -
        divergence I (fun y ↦ v y ^ (2 - d) •
          (leviCivitaConnection I M (mgradient I v) y (mgradient I w y) -
            (laplaceBeltrami I v y / d) • mgradient I w y)) x +
        (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I w x * v x ^ (2 - d) *
          laplaceBeltrami I v x -
        (1 - 1 / (Module.finrank ℝ E : ℝ)) * v x ^ (2 - d) *
          inner ℝ (mgradient I (laplaceBeltrami I w) x) (mgradient I v x) := by
  let Y : (y : M) → TangentSpace I y := fun y ↦ v y ^ (1 - d) •
    (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
      (laplaceBeltrami I v y / d) • mgradient I v y)
  have hY : CMDiff ∞ (T% Y) :=
    (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).smul_section
      (cmdiff_leviCivita_sub_div hv hv d)
  rw [show (fun y ↦ (w y * v y ^ (1 - d)) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (laplaceBeltrami I v y / d) • mgradient I v y)) = fun y ↦ w y • Y y by
        ext y; simp [Y, mul_smul],
    divergence_mul_smul_eq hw.1 hY x,
    show divergence I Y x = _ from
      divergence_rpow_one_sub_leviCivita_mgradient_of_pFunctionPDE hv hv_pos hd hpde x,
    divergence_rpow_two_sub_leviCivita_mgradient_of_isClosedConformalGradient hw hv hv_pos hd
      hpde x]
  simp only [Y, real_inner_smul_left]; ring

/-- **Weighted Pohozaev-type identity at exponent `1 - d`.** -/
theorem divergence_rpow_one_sub_leviCivita_mgradient_of_isClosedConformalGradient
    {w v : M → ℝ} (hw : IsClosedConformalGradient I w) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hv_pos : ∀ y, 0 < v y) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M) :
    divergence I (fun y ↦ v y ^ (1 - d) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I w y) -
          (laplaceBeltrami I v y / d) • mgradient I w y)) x =
      (1 / (Module.finrank ℝ E : ℝ) - 1 / d) * laplaceBeltrami I w x * v x ^ (1 - d) *
          laplaceBeltrami I v x -
        (1 - 1 / (Module.finrank ℝ E : ℝ)) * v x ^ (1 - d) *
          inner ℝ (mgradient I (laplaceBeltrami I w) x) (mgradient I v x) := by
  rw [divergence_rpow_conformal_aux hw hv hv_pos hd hpde (1 - d) x,
    show (1 - d) + d - 1 = 0 by ring, zero_mul, zero_mul, add_zero]

/-- **Completed-square P-function divergence identity** (`0 < N`, `d ≠ 0`, `v > 0`). -/
theorem divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_eq {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) (hN : 0 < Module.finrank ℝ E)
    {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M) :
    divergence I (fun y ↦ v y ^ (1 - d) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (((d - 2) / d) * laplaceBeltrami I v y) • mgradient I v y)) x =
      v x ^ (1 - d) *
        (BilinForm.hilbertSchmidtNormSq
            (conformalPFunctionCompletedTensor I (((3 - d) / 2) * (v x)⁻¹) v x) +
          ((2 * (Module.finrank ℝ E : ℝ) * (d - (Module.finrank ℝ E : ℝ)) +
            ((Module.finrank ℝ E : ℝ) - 3) * (2 * (Module.finrank ℝ E : ℝ) - 3)) /
            ((Module.finrank ℝ E : ℝ) * d ^ 2)) * laplaceBeltrami I v x ^ 2 +
          (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x)) := by
  have hN0 : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrpow : v x ^ (1 - d - 1) = v x ^ (1 - d) * (v x)⁻¹ := by
    rw [← Real.rpow_neg_one (v x), ← Real.rpow_add (hv_pos x)]; congr 1
  have hv0 : v x ≠ 0 := (hv_pos x).ne'
  have hnorm_eq : ‖mgradient I v x‖ ^ 2 = (2 / d) * v x * laplaceBeltrami I v x := by
    rw [hpde x]; field_simp [hd, hv0]
  have hT_sq := hilbertSchmidtNormSq_conformalPFunctionCompletedTensor I hN
    (((3 - d) / 2) * (v x)⁻¹) x (v := v)
  rw [divergence_rpow_smul_eq hv hv_pos (cmdiff_leviCivita_sub_const_mul hv hv ((d - 2) / d))
      (1 - d) x, divergence_leviCivita_mgradient_self_sub_smul hv ((d - 2) / d) x,
    show 1 - (d - 2) / d = 2 / d by field_simp [hd]; ring, hrpow,
    mgradient_laplaceBeltrami_of_pFunctionPDE hv hv_pos hd hpde x, real_inner_smul_left, hT_sq]
  simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [show ‖mgradient I v x‖ ^ 4 = (‖mgradient I v x‖ ^ 2) ^ 2 by ring, hnorm_eq]
  field_simp [hN0, hd, hv0]; ring

/-- **Completed-square P-function nonnegativity** (`3 ≤ N ≤ d`, `0 < v`, `0 ≤ Ric(∇v, ∇v)`). -/
theorem divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_nonneg {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y) (hN : 3 ≤ Module.finrank ℝ E)
    {d : ℝ} (hdN : (Module.finrank ℝ E : ℝ) ≤ d)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M)
    (hric : 0 ≤ (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x)) :
    0 ≤ divergence I (fun y ↦ v y ^ (1 - d) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (((d - 2) / d) * laplaceBeltrami I v y) • mgradient I v y)) x := by
  have hN3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hN
  have hN_pos : 0 < Module.finrank ℝ E := by omega
  have hd_pos : 0 < d := by linarith
  rw [divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_eq hv hv_pos hN_pos hd_pos.ne'
    hpde x]
  have hnum : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) * (d - (Module.finrank ℝ E : ℝ)) +
      ((Module.finrank ℝ E : ℝ) - 3) * (2 * (Module.finrank ℝ E : ℝ) - 3) :=
    add_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hdN))
      (mul_nonneg (by linarith) (by linarith))
  have hΔ : 0 ≤ (2 * (Module.finrank ℝ E : ℝ) * (d - (Module.finrank ℝ E : ℝ)) +
      ((Module.finrank ℝ E : ℝ) - 3) * (2 * (Module.finrank ℝ E : ℝ) - 3)) /
      ((Module.finrank ℝ E : ℝ) * d ^ 2) * laplaceBeltrami I v x ^ 2 :=
    mul_nonneg (div_nonneg hnum (by positivity)) (sq_nonneg _)
  have hT := BilinForm.hilbertSchmidtNormSq_nonneg
    (conformalPFunctionCompletedTensor I (((3 - d) / 2) * (v x)⁻¹) v x)
  exact mul_nonneg (Real.rpow_nonneg (hv_pos x).le _) (by linarith)

/-- **Weighted `w v^(1 - d)` completed-square divergence identity.** -/
theorem divergence_mul_rpow_one_sub_completed_eq {w v : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hN : 0 < Module.finrank ℝ E) {d : ℝ} (hd : d ≠ 0)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) (x : M) :
    divergence I (fun y ↦ (w y * v y ^ (1 - d)) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (((d - 2) / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) • mgradient I v y)) x =
      w x * (v x ^ (1 - d) *
          (BilinForm.hilbertSchmidtNormSq
              (conformalPFunctionCompletedTensor I (((3 - d) / 2) * (v x)⁻¹) v x) +
            ((2 * (Module.finrank ℝ E : ℝ) * (d - (Module.finrank ℝ E : ℝ)) +
              ((Module.finrank ℝ E : ℝ) - 3) * (2 * (Module.finrank ℝ E : ℝ) - 3)) /
              ((Module.finrank ℝ E : ℝ) * d ^ 2)) * laplaceBeltrami I v x ^ 2 +
            (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x))) +
        v x ^ (1 - d) * inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
          (((d - 2) / 2) * (v x)⁻¹ * ‖mgradient I v x‖ ^ 2) • mgradient I v x)
          (mgradient I w x) := by
  have hsc (y : M) : ((d - 2) / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2 =
      ((d - 2) / d) * laplaceBeltrami I v y := by rw [hpde y]; field_simp [hd]
  let Z : (y : M) → TangentSpace I y := fun y ↦ v y ^ (1 - d) •
    (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
      (((d - 2) / d) * laplaceBeltrami I v y) • mgradient I v y)
  have hZ : CMDiff ∞ (T% Z) :=
    (hv.rpow_const_of_ne (fun y ↦ (hv_pos y).ne') (1 - d)).smul_section
      (cmdiff_leviCivita_sub_const_mul hv hv ((d - 2) / d))
  rw [show (fun y ↦ (w y * v y ^ (1 - d)) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (((d - 2) / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) • mgradient I v y)) =
      fun y ↦ w y • Z y by ext y; simp [Z, hsc y, mul_smul],
    divergence_mul_smul_eq hw hZ x, show divergence I Z x = _ from
      divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_eq hv hv_pos hN hd hpde x,
    show Z x = v x ^ (1 - d) • (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
        (((d - 2) / 2) * (v x)⁻¹ * ‖mgradient I v x‖ ^ 2) • mgradient I v x) by simp [Z, hsc x],
    real_inner_smul_left]

/-- **Lower bound for `div ((w v^(1 - d)) • (∇_{∇v} ∇v - ((d - 2)/2) v⁻¹ ‖∇v‖² ∇v))`.** -/
theorem divergence_mul_rpow_one_sub_completed_ge {w v : M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hv_pos : ∀ y, 0 < v y)
    (hN : 3 ≤ Module.finrank ℝ E) {d : ℝ} (hdN : (Module.finrank ℝ E : ℝ) ≤ d)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2)
    (x : M) (hw_nonneg : 0 ≤ w x)
    (hric : 0 ≤ (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x)) :
    v x ^ (1 - d) * inner ℝ (leviCivitaConnection I M (mgradient I v) x (mgradient I v x) -
          (((d - 2) / 2) * (v x)⁻¹ * ‖mgradient I v x‖ ^ 2) • mgradient I v x)
          (mgradient I w x) ≤
      divergence I (fun y ↦ (w y * v y ^ (1 - d)) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (((d - 2) / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2) • mgradient I v y)) x := by
  have hN3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hN
  have hN_pos : 0 < Module.finrank ℝ E := by omega
  have hd_pos : 0 < d := by linarith
  have hdiv_nn := divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_nonneg hv hv_pos hN
    hdN hpde x hric
  rw [divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_eq hv hv_pos hN_pos hd_pos.ne'
    hpde x] at hdiv_nn
  rw [divergence_mul_rpow_one_sub_completed_eq hw hv hv_pos hN_pos hd_pos.ne' hpde x]
  linarith [mul_nonneg hw_nonneg hdiv_nn]

/-- **Closed-conformal lower bound for `-div ((v^(1 - d) ⟪∇v, ∇w⟫) • ∇v)`.** -/
theorem neg_divergence_rpow_one_sub_inner_mgradient_smul_ge {w v : M → ℝ}
    (hw : IsClosedConformalGradient I w) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hv_pos : ∀ y, 0 < v y) (hN : 3 ≤ Module.finrank ℝ E)
    {d : ℝ} (hdN : (Module.finrank ℝ E : ℝ) ≤ d)
    (hpde : ∀ y, laplaceBeltrami I v y = (d / 2) * (v y)⁻¹ * ‖mgradient I v y‖ ^ 2)
    (x : M) (hw_nonneg : 0 ≤ w x)
    (hric : 0 ≤ (leviCivitaConnection I M).ricciTensor x (mgradient I v x) (mgradient I v x)) :
    -divergence I (fun y ↦ (w y * v y ^ (1 - d)) •
        (leviCivitaConnection I M (mgradient I v) y (mgradient I v y) -
          (((d - 2) / d) * laplaceBeltrami I v y) • mgradient I v y)) x -
      (2 / ((Module.finrank ℝ E : ℝ) * d)) * laplaceBeltrami I w x * v x ^ (2 - d) *
        laplaceBeltrami I v x ≤
      -divergence I (fun y ↦
        (v y ^ (1 - d) * inner ℝ (mgradient I v y) (mgradient I w y)) • mgradient I v y) x := by
  have hN3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hN
  have hN_pos : 0 < Module.finrank ℝ E := by omega
  have hd_pos : 0 < d := by linarith
  rw [neg_divergence_rpow_one_sub_inner_mgradient_smul_eq hw hv hv_pos hN_pos hd_pos.ne' hpde x]
  have hdiv := divergence_rpow_one_sub_leviCivita_mgradient_sub_completed_nonneg hv hv_pos hN hdN
    hpde x hric
  linarith [mul_nonneg hw_nonneg hdiv]

end ConformalPFunctionPDE

end Ambient

/-! ### 5. Euclidean witnesses on arbitrary finite-dimensional inner product spaces -/

section Witnesses

/-- On any finite-dimensional real inner product space `E`, `w(x) = (1 / 2) ‖x‖²` satisfies
`IsClosedConformalGradient`. -/
theorem isClosedConformalGradient_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    let _ : RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨(riemannianMetricVectorSpace E).toRiemannianMetric⟩
    IsClosedConformalGradient 𝓘(ℝ, E) (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  intro _
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  rw [isClosedConformalGradient_iff_exists_hessian_eq_mul_inner]
  refine ⟨contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_norm_sq ℝ)),
    fun _ ↦ 1, fun x u v ↦ ?_⟩
  have hgrad : mgradient 𝓘(ℝ, E) (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, E) y).symm y := funext fun y ↦ by
    apply (NormedSpace.fromTangentSpace y).injective
    rw [show (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
        (1 / 2 : ℝ) • fun z : E ↦ ‖z‖ ^ 2 from rfl,
      mgradient_smul, Pi.smul_apply, map_smul, fromTangentSpace_mgradient_norm_sq_model_space y,
      show NormedSpace.fromTangentSpace y ((tangentSpaceCastModel 𝓘(ℝ, E) y).symm y) = y from
        ContinuousLinearEquiv.apply_symm_apply _ _,
      smul_smul]; norm_num
  have hcov : leviCivitaConnection 𝓘(ℝ, E) E
      (fun y : E ↦ (tangentSpaceCastModel 𝓘(ℝ, E) y).symm y) x u = u := by
    apply (tangentSpaceCastModel 𝓘(ℝ, E) x).injective
    have hd : HasFDerivAt (fun y : E ↦ (tangentSpaceCastModel 𝓘(ℝ, E) y).symm y)
        (ContinuousLinearMap.id ℝ E) x := hasFDerivAt_id x
    conv_lhs => rw [((tangentSpaceCastModel 𝓘(ℝ, E) x).symm_apply_apply u).symm]
    rw [leviCivitaConnection_eq_fderiv_model_space hd.differentiableAt, hd.fderiv,
      ContinuousLinearMap.id_apply]
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad, hcov, one_mul]

/-- On any finite-dimensional real inner product space `E`, `w(x) = (1 / 2) ‖x‖²` satisfies
`Δw = Module.finrank ℝ E`. -/
theorem laplaceBeltrami_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x : E) :
    let _ : RiemannianBundle (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨(riemannianMetricVectorSpace E).toRiemannianMetric⟩
    laplaceBeltrami 𝓘(ℝ, E) (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x =
      (Module.finrank ℝ E : ℝ) := by
  intro _
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  rw [show (fun y : E ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) =
      (1 / 2 : ℝ) • fun y : E ↦ ‖y‖ ^ 2 from rfl,
    laplaceBeltrami_smul 𝓘(ℝ, E) (1 / 2 : ℝ)
      (contMDiff_iff_contDiff.mpr (contDiff_norm_sq ℝ)) x,
    laplaceBeltrami_norm_sq x]; ring

/-- On any finite-dimensional real inner product space `E` with `2 ≤ Module.finrank ℝ E`,
the squared linear functional `w(x) = ⟪e, x⟫²` along any unit vector `e : E` (`‖e‖ = 1`) fails
`IsClosedConformalGradient`. -/
theorem not_isClosedConformalGradient_inner_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) :
    let _ : RiemannianBundle (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
      ⟨(riemannianMetricVectorSpace E).toRiemannianMetric⟩
    ¬ IsClosedConformalGradient 𝓘(ℝ, E) (fun x : E ↦ inner ℝ e x ^ 2) := by
  intro _ hw
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hspan_ne : Submodule.span ℝ ({e} : Set E) ≠ ⊤ := by
    intro htop
    have hle := finrank_span_singleton (K := ℝ) (v := e) (by intro h0; simp [h0] at he)
    rw [htop, finrank_top] at hle
    omega
  have horth_ne : (Submodule.span ℝ ({e} : Set E))ᗮ ≠ ⊥ := by
    intro hbot
    exact hspan_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨y₁, hy₁_mem, hy₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let e₁ : E := ‖y₁‖⁻¹ • y₁
  have he₁_norm : ‖e₁‖ = 1 := norm_smul_inv_norm hy₁_ne
  have he_orth : inner ℝ e e₁ = 0 := by
    have h0 : inner ℝ e y₁ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy₁_mem)
    simp [e₁, inner_smul_right, h0]
  let L : E →L[ℝ] ℝ := innerSL ℝ e
  let v₀ := (tangentSpaceCastModel 𝓘(ℝ, E) (0 : E)).symm e
  let v₁ := (tangentSpaceCastModel 𝓘(ℝ, E) (0 : E)).symm e₁
  have hgrad : mgradient 𝓘(ℝ, E) (fun y : E ↦ inner ℝ e y ^ 2) =
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, E) y).symm ((2 * inner ℝ e y) • e) := funext fun y ↦ by
    apply (tangentSpaceCastModel 𝓘(ℝ, E) y).injective; apply ext_inner_right ℝ; intro w
    have hL : HasFDerivAt (fun z : E ↦ inner ℝ e z ^ 2) ((2 * inner ℝ e y) • L) y := by
      simpa [L, smul_eq_mul] using (L.hasFDerivAt (x := y)).pow 2
    rw [ContinuousLinearEquiv.apply_symm_apply, inner_smul_left]
    have h1 := inner_mgradient_model_space (fun z : E ↦ inner ℝ e z ^ 2) y w
    rw [hL.fderiv] at h1
    have hid : inner ℝ (tangentSpaceCastModel 𝓘(ℝ, E) y
          (mgradient 𝓘(ℝ, E) (fun z ↦ inner ℝ e z ^ 2) y)) w =
        inner ℝ (mgradient 𝓘(ℝ, E) (fun z ↦ inner ℝ e z ^ 2) y)
          ((tangentSpaceCastModel 𝓘(ℝ, E) y).symm w) := rfl
    rw [hid, h1, smul_apply, smul_eq_mul]
    simp [L]
  have hcov (u : TangentSpace 𝓘(ℝ, E) (0 : E)) :
      leviCivitaConnection 𝓘(ℝ, E) E
        (fun y : E ↦ (tangentSpaceCastModel 𝓘(ℝ, E) y).symm ((2 * inner ℝ e y) • e)) 0 u =
        (tangentSpaceCastModel 𝓘(ℝ, E) 0).symm
          ((2 * inner ℝ e (tangentSpaceCastModel 𝓘(ℝ, E) 0 u)) • e) := by
    apply (tangentSpaceCastModel 𝓘(ℝ, E) (0 : E)).injective
    have hd0 : HasFDerivAt (fun y : E ↦ 2 * inner ℝ e y) ((2 : ℝ) • L) 0 := by
      simpa [L] using L.hasFDerivAt.const_mul 2
    have hd : HasFDerivAt (fun y : E ↦
        (tangentSpaceCastModel 𝓘(ℝ, E) y).symm ((2 * inner ℝ e y) • e))
        (((2 : ℝ) • L).smulRight e) 0 := hd0.smul_const e
    conv_lhs => rw [((tangentSpaceCastModel 𝓘(ℝ, E) 0).symm_apply_apply u).symm]
    rw [leviCivitaConnection_eq_fderiv_model_space hd.differentiableAt, hd.fderiv,
      ContinuousLinearEquiv.apply_symm_apply]; simp [L]
  have h00 : hessian 𝓘(ℝ, E) (fun y : E ↦ inner ℝ e y ^ 2) 0 v₀ v₀ = 2 := by
    rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad, hcov]
    change inner ℝ ((2 * inner ℝ e (tangentSpaceCastModel 𝓘(ℝ, E) 0 v₀)) • e)
      (tangentSpaceCastModel 𝓘(ℝ, E) 0 v₀) = 2
    rw [real_inner_smul_left]; simp [v₀, he]
  have h11 : hessian 𝓘(ℝ, E) (fun y : E ↦ inner ℝ e y ^ 2) 0 v₁ v₁ = 0 := by
    rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, hgrad, hcov]
    change inner ℝ ((2 * inner ℝ e (tangentSpaceCastModel 𝓘(ℝ, E) 0 v₁)) • e)
      (tangentSpaceCastModel 𝓘(ℝ, E) 0 v₁) = 0
    rw [real_inner_smul_left]; simp [v₁, he_orth]
  have heq0 := hw.2 0 v₀ v₀; have heq1 := hw.2 0 v₁ v₁
  have hnorm0 : inner ℝ v₀ v₀ = 1 := by
    change inner ℝ e e = 1; rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hnorm1 : inner ℝ v₁ v₁ = 1 := by
    change inner ℝ e₁ e₁ = 1; rw [real_inner_self_eq_norm_sq, he₁_norm, one_pow]
  rw [h00, hnorm0, mul_one] at heq0; rw [h11, hnorm1, mul_one] at heq1; linarith

end Witnesses

end PaperLib.Geometry.Riemannian

end
