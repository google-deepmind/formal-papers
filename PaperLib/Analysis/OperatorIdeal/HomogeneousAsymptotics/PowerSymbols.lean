/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.Asymptotics
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.Constants
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.GradientAsymptotics
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.PrincipalSymbol
public import PaperLib.Analysis.OperatorIdeal.HomogeneousFourier.WeylCounting
public import PaperLib.MeasureTheory.Integral.SphereSlice

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Power and Gradient Homogeneous Principal Symbols and Spherical Beta Marginals

Develops the explicit distributional principal Fourier symbols, spherical marginals, and
singular-value rank-one collapse lemmas for scalar and gradient power kernels on
$\mathbb{R}^d \setminus \{0\}$ ($d \ge 1$, $\alpha > -d$, $p = d / (d + \alpha) > 0$):

1. **Rank-one singular-value identities on $\mathbb{C} \toL[\mathbb{C}] V$**:
   `ContinuousLinearMap.singularValues_zero_domain_complex` and
   `ContinuousLinearMap.sum_singularValues_rpow_domain_complex` collapse the singular-value sum
   to $\|T(1)\|^p$.
2. **Principal symbols of $\|z\|^\alpha$ and $\nabla \|z\|^{\alpha + 1}$**:
   `MeasureTheory.homogPrincipalSymbol_norm_rpow`,
   `MeasureTheory.homogPrincipalSymbol_gradNormRpowKernel_apply`, and
   `MeasureTheory.norm_homogPrincipalSymbol_gradNormRpowKernel` identify `homogPrincipalSymbol`
   for $z \mapsto \|z\|^\alpha$ and $z \mapsto (\alpha + 1)\|z\|^{\alpha - 1} z$.
3. **Spherical marginal Beta integral and $(d, \alpha) = (3, -2)$ sign-sharpness witness**:
   `MeasureTheory.integral_toSphere_abs_inner_rpow` evaluates
   $\int_{\mathbb{S}^{d-1}} |\langle v, \theta\rangle|^p \,d\sigma(\theta)$ via Householder
   reflection invariance and Euler Beta integrals, yielding
   `MeasureTheory.gradHomogConst_toSphere_real_vec_eq` and
   `MeasureTheory.gradHomogConst_erratum_three_neg_two`.

## Main declarations

- `ContinuousLinearMap.singularValues_zero_domain_complex`
- `ContinuousLinearMap.sum_singularValues_rpow_domain_complex`
- `MeasureTheory.contDiffOn_norm_rpow_complex`, `MeasureTheory.norm_rpow_complex_smul`
- `MeasureTheory.homogPrincipalSymbol_norm_rpow`
- `MeasureTheory.gradNormRpowKernel`, `MeasureTheory.gradNormRpowKernel_apply`,
  `MeasureTheory.contDiffOn_gradNormRpowKernel`, `MeasureTheory.gradNormRpowKernel_smul`
- `MeasureTheory.homogPrincipalSymbol_gradNormRpowKernel_apply`,
  `MeasureTheory.norm_homogPrincipalSymbol_gradNormRpowKernel`
- `MeasureTheory.integral_toSphere_abs_inner_rpow`
- `MeasureTheory.gradHomogConst_toSphere_real_vec_eq`
- `MeasureTheory.gradHomogConst_erratum_three_neg_two`

## References

* Alexander V. Sobolev, *Eigenvalue asymptotics for the one-particle density matrix*,
  arXiv:2103.11896 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped BigOperators ComplexInnerProductSpace ContDiff ENNReal InnerProductSpace NNReal
  RealInnerProductSpace

namespace ContinuousLinearMap

/-- On $\mathbb{C} \toL[\mathbb{C}] V$, the top singular value $\sigma_0(T)$ equals $\|T(1)\|$. -/
theorem singularValues_zero_domain_complex {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : ℂ →L[ℂ] V) :
    (T : ℂ →ₗ[ℂ] V).singularValues 0 = ‖T 1‖ := by
  have hnorm : ‖T‖ = ‖T 1‖ := le_antisymm (T.opNorm_le_bound (norm_nonneg _) fun z ↦ by
      conv_lhs => rw [show z = z • (1 : ℂ) by rw [smul_eq_mul, mul_one]]
      rw [T.map_smul, norm_smul, mul_comm]) (by simpa using T.le_opNorm 1)
  rw [← T.singularValue_eq_linearMap_singularValues 0, singularValue_zero, coe_nnNorm, hnorm]

/-- On $\mathbb{C} \toL[\mathbb{C}] V$, the singular-value $p$-th power sum equals $\|T(1)\|^p$. -/
theorem sum_singularValues_rpow_domain_complex {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : ℂ →L[ℂ] V) (p : ℝ) :
    (∑ j : Fin (Module.finrank ℂ ℂ), ((T : ℂ →ₗ[ℂ] V).singularValues j) ^ p) =
      ‖T 1‖ ^ p := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((T : ℂ →ₗ[ℂ] V).singularValues k) ^ p)
    (Module.finrank ℂ ℂ), Module.finrank_self, Finset.sum_range_one,
    T.singularValues_zero_domain_complex]

end ContinuousLinearMap

namespace MeasureTheory

section PowerAndGradientSymbols

private lemma stdUnitBump_props (d : ℕ) :
    let χ : EuclideanSpace ℝ (Fin d) → ℝ :=
      (⟨1, 2, zero_lt_one, one_lt_two⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)))
    HasCompactSupport χ ∧ ContDiff ℝ ∞ χ ∧ χ =ᶠ[𝓝 0] 1 :=
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  ⟨b.hasCompactSupport, b.contDiff, b.eventuallyEq_one⟩

/-- Smoothness on $\mathbb{R}^d \setminus \{0\}$ of $z \mapsto (\|z\|^\alpha : \mathbb{C})$. -/
theorem contDiffOn_norm_rpow_complex {d : ℕ} (α : ℝ) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin d) ↦ ((‖z‖ ^ α : ℝ) : ℂ))
      {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := by
  have hsq : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y y) :=
    contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  refine Complex.ofRealCLM.contDiff.comp_contDiffOn
    (ContDiffOn.congr (f := fun y : EuclideanSpace ℝ (Fin d) ↦ (inner ℝ y y) ^ (α / 2))
      (fun z hz ↦ (hsq.contDiffAt.rpow_const_of_ne (by
        rw [real_inner_self_eq_norm_sq]
        exact (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne')).contDiffWithinAt)
      fun y _ ↦ ?_)
  rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖y‖ 2,
    ← Real.rpow_mul (norm_nonneg y)]
  congr 1; push_cast; ring

/-- Positive $\alpha$-homogeneity of $z \mapsto (\|z\|^\alpha : \mathbb{C})$ off $0$. -/
theorem norm_rpow_complex_smul {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ((‖t • z‖ ^ α : ℝ) : ℂ) = (t ^ α) • ((‖z‖ ^ α : ℝ) : ℂ) := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_pos_iff.mpr hz).le,
    Complex.real_smul, Complex.ofReal_mul]

/-- Principal Fourier symbol of $z \mapsto \|z\|^\alpha$ ($\alpha > -d$, $\xi \neq 0$). -/
theorem homogPrincipalSymbol_norm_rpow {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    homogPrincipalSymbol (fun z : EuclideanSpace ℝ (Fin d) ↦ ((‖z‖ ^ α : ℝ) : ℂ)) ξ =
      ((homogFourierConst d α * ‖ξ‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ) := by
  let Y : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun η ↦ ((homogFourierConst d α * ‖η‖ ^ (-(d : ℝ) - α) : ℝ) : ℂ)
  have hY_hom : ∀ (t : ℝ), 0 < t → ∀ η ≠ (0 : EuclideanSpace ℝ (Fin d)),
      Y (t • η) = (t ^ (-(d : ℝ) - α)) • Y η := fun t ht η hη ↦ by
    simp only [Y, norm_smul, Real.norm_of_nonneg ht.le,
      Real.mul_rpow ht.le (norm_pos_iff.mpr hη).le, Complex.real_smul]; push_cast; ring
  obtain ⟨hχ_supp, hχ_cd, hχ_one⟩ := stdUnitBump_props d
  let M : ℕ := ⌈(d : ℝ) + α⌉₊ + 1
  have hτ' : (d : ℝ) + α < (M : ℝ) := by
    have := Nat.le_ceil ((d : ℝ) + α); dsimp [M]; push_cast; linarith
  obtain ⟨C, _, hbd⟩ :=
    exists_bound_norm_fourier_cutoff_norm_rpow_sub hα hχ_supp hχ_cd hχ_one M
  refine homogPrincipalSymbol_eq_of_bound (C := C) hα (contDiffOn_norm_rpow_complex α)
    (fun _ ht _ hz ↦ norm_rpow_complex_smul α ht hz) hχ_supp hχ_cd hχ_one hY_hom hτ'
    (fun η hη ↦ ?_) hξ
  simpa only [Y, smul_eq_mul, Complex.real_smul, ← Complex.ofReal_mul, mul_assoc] using hbd η hη

/-- Smooth $\alpha$-homogeneous gradient power kernel
$\Phi_{\nabla, \alpha}(z) = (\alpha + 1) \|z\|^{\alpha - 1} z \in \mathbb{C}^d$. -/
def gradNormRpowKernel (d : ℕ) (α : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (((α + 1) * ‖z‖ ^ (α - 1) * z j : ℝ) : ℂ)

theorem gradNormRpowKernel_def (d : ℕ) (α : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    gradNormRpowKernel d α z =
      WithLp.toLp 2 fun j : Fin d ↦ (((α + 1) * ‖z‖ ^ (α - 1) * z j : ℝ) : ℂ) := by
  rw [gradNormRpowKernel]

@[simp]
theorem gradNormRpowKernel_apply (d : ℕ) (α : ℝ) (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    gradNormRpowKernel d α z j = (((α + 1) * ‖z‖ ^ (α - 1) * z j : ℝ) : ℂ) := by
  rw [gradNormRpowKernel]

/-- Smoothness of `gradNormRpowKernel d α` on $\mathbb{R}^d \setminus \{0\}$. -/
theorem contDiffOn_gradNormRpowKernel (d : ℕ) (α : ℝ) :
    ContDiffOn ℝ ∞ (gradNormRpowKernel d α) {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := by
  have hcoord : ∀ j : Fin d, ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (((α + 1) * ‖z‖ ^ (α - 1) * z j : ℝ) : ℂ))
      {(0 : EuclideanSpace ℝ (Fin d))}ᶜ := fun j ↦
    (((contDiffOn_const (c := ((α + 1 : ℝ) : ℂ))).mul
      (contDiffOn_norm_rpow_complex (d := d) (α - 1))).mul
      (Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj j :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff).contDiffOn).congr
      fun z _ ↦ by
        have hp : (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) z = z j := rfl
        simp only [Function.comp_apply, Complex.ofRealCLM_apply, hp]; push_cast; ring
  rw [show gradNormRpowKernel d α =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ ℂ)).symm ∘
        fun z (j : Fin d) ↦ (((α + 1) * ‖z‖ ^ (α - 1) * z j : ℝ) : ℂ) from
    funext fun z ↦ by ext j; simp]
  exact ((PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Fin d ↦ ℂ)).symm.toContinuousLinearMap.restrictScalars
    ℝ).contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcoord)

/-- Positive $\alpha$-homogeneity of `gradNormRpowKernel d α` off $0$. -/
theorem gradNormRpowKernel_smul {d : ℕ} (α : ℝ) {t : ℝ} (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    gradNormRpowKernel d α (t • z) = (t ^ α) • gradNormRpowKernel d α z := by
  ext j
  simp only [gradNormRpowKernel_apply, PiLp.smul_apply, smul_eq_mul, Complex.real_smul,
    norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_pos_iff.mpr hz).le]
  rw [← Complex.ofReal_mul (t ^ α), show t ^ α = t ^ (α - 1) * t by
    rw [← Real.rpow_add_one ht.ne', sub_add_cancel]]; push_cast; ring

/-- Principal Fourier symbol of `gradNormRpowKernel d α` ($\alpha > -d$, $\xi \neq 0$). -/
theorem homogPrincipalSymbol_gradNormRpowKernel_apply {d : ℕ} [NeZero d] {α : ℝ}
    (hα : -(d : ℝ) < α) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) (j : Fin d) :
    homogPrincipalSymbol (gradNormRpowKernel d α) ξ j =
      -Complex.I * (gradHomogFourierConst d α : ℂ) *
        ((‖ξ‖ ^ (-(d : ℝ) - α - 1) * ξ j : ℝ) : ℂ) := by
  let L : EuclideanSpace ℂ (Fin d) →L[ℂ] ℂ := EuclideanSpace.proj j
  have hcomp_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ L (gradNormRpowKernel d α x)) =
      fun z ↦ (((α + 1) * ‖z‖ ^ (α - 1) * z j : ℝ) : ℂ) := by ext x; simp [L]
  have hcomp_cd : ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (((α + 1) * ‖z‖ ^ (α - 1) * z j : ℝ) : ℂ))
      {(0 : EuclideanSpace ℝ (Fin d))}ᶜ :=
    hcomp_eq ▸ (L.restrictScalars ℝ).contDiff.comp_contDiffOn
      (contDiffOn_gradNormRpowKernel d α)
  have hcomp_hom : ∀ (t : ℝ), 0 < t → ∀ z ≠ (0 : EuclideanSpace ℝ (Fin d)),
      (((α + 1) * ‖t • z‖ ^ (α - 1) * (t • z) j : ℝ) : ℂ) =
        (t ^ α) • (((α + 1) * ‖z‖ ^ (α - 1) * z j : ℝ) : ℂ) := fun _ ht _ hz ↦ by
    simpa [L] using congrArg L (gradNormRpowKernel_smul α ht hz)
  let Y : EuclideanSpace ℝ (Fin d) → ℂ := fun η ↦
    -Complex.I * (gradHomogFourierConst d α : ℂ) *
      ((‖η‖ ^ (-(d : ℝ) - α - 1) * η j : ℝ) : ℂ)
  have hY_hom : ∀ (t : ℝ), 0 < t → ∀ η ≠ (0 : EuclideanSpace ℝ (Fin d)),
      Y (t • η) = (t ^ (-(d : ℝ) - α)) • Y η := fun t ht η hη ↦ by
    simp only [Y, norm_smul, Real.norm_of_nonneg ht.le,
      Real.mul_rpow ht.le (norm_pos_iff.mpr hη).le, PiLp.smul_apply, smul_eq_mul,
      Complex.real_smul, show t ^ (-(d : ℝ) - α) = t ^ (-(d : ℝ) - α - 1) * t by
        rw [← Real.rpow_add_one ht.ne', sub_add_cancel]]; push_cast; ring
  obtain ⟨hχ_supp, hχ_cd, hχ_one⟩ := stdUnitBump_props d
  let M : ℕ := ⌈(d : ℝ) + α⌉₊ + 1
  have hτ' : (d : ℝ) + α < (M : ℝ) := by
    have := Nat.le_ceil ((d : ℝ) + α); dsimp [M]; push_cast; linarith
  obtain ⟨C, _, hbd⟩ :=
    exists_bound_norm_fourier_cutoff_grad_norm_rpow_sub hα hχ_supp hχ_cd hχ_one j M
  change L (homogPrincipalSymbol (gradNormRpowKernel d α) ξ) = Y ξ
  rw [L.map_homogPrincipalSymbol hα (contDiffOn_gradNormRpowKernel d α)
    (fun _ ht _ hz ↦ gradNormRpowKernel_smul α ht hz) ξ, hcomp_eq]
  refine homogPrincipalSymbol_eq_of_bound (C := C) hα hcomp_cd hcomp_hom hχ_supp hχ_cd hχ_one
    hY_hom hτ' (fun η hη ↦ ?_) hξ
  let b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  rw [show (∫ x : EuclideanSpace ℝ (Fin d),
      Complex.exp (-Complex.I * (inner ℝ x η : ℂ)) •
        ((b₀ x) • (((α + 1) * ‖x‖ ^ (α - 1) * x j : ℝ) : ℂ))) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x η : ℂ)) *
          (((b₀ x) * (α + 1) * ‖x‖ ^ (α - 1) * x j : ℝ) : ℂ) from
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul, Complex.real_smul]; push_cast; ring)]
  exact hbd η hη

/-- Euclidean norm of the gradient principal symbol on $\mathbb{R}^d \setminus \{0\}$. -/
theorem norm_homogPrincipalSymbol_gradNormRpowKernel {d : ℕ} [NeZero d] {α : ℝ}
    (hα : -(d : ℝ) < α) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    ‖homogPrincipalSymbol (gradNormRpowKernel d α) ξ‖ =
      |gradHomogFourierConst d α| * ‖ξ‖ ^ (-(d : ℝ) - α) := by
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖homogPrincipalSymbol (gradNormRpowKernel d α) ξ j‖ ^ 2 =
      (|gradHomogFourierConst d α| * ‖ξ‖ ^ (-(d : ℝ) - α)) ^ 2 := by
    have hterm : ∀ j : Fin d, ‖homogPrincipalSymbol (gradNormRpowKernel d α) ξ j‖ ^ 2 =
        (|gradHomogFourierConst d α| * ‖ξ‖ ^ (-(d : ℝ) - α - 1)) ^ 2 *
          ‖ξ j‖ ^ 2 := fun j ↦ by
      simp only [homogPrincipalSymbol_gradNormRpowKernel_apply hα hξ j, norm_mul, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; ring
    simp_rw [hterm, ← Finset.mul_sum, show ∑ j : Fin d, ‖ξ j‖ ^ 2 = ‖ξ‖ ^ 2 by
      simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq ξ).symm]
    rw [mul_pow, mul_pow, mul_assoc, ← Real.rpow_natCast ‖ξ‖ 2,
      ← Real.rpow_natCast (‖ξ‖ ^ (-(d : ℝ) - α - 1)) 2, ← Real.rpow_mul hξ_pos.le,
      ← Real.rpow_add hξ_pos, ← Real.rpow_natCast (‖ξ‖ ^ (-(d : ℝ) - α)) 2,
      ← Real.rpow_mul hξ_pos.le, sq_abs]; congr 2; ring
  rw [hsum, Real.sqrt_sq (by positivity)]

/-- One-dimensional spherical marginal Beta formula on $\mathbb{S}^{d-1}$ ($d \ge 1$, $p > 0$). -/
theorem integral_toSphere_abs_inner_rpow {d : ℕ} [NeZero d] {p : ℝ} (hp : 0 < p)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |inner ℝ v u.val| ^ p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      (2 * Real.pi ^ (((d : ℝ) - 1) / 2) * Real.Gamma ((p + 1) / 2) /
        Real.Gamma (((d : ℝ) + p) / 2)) * ‖v‖ ^ p := by
  by_cases hv : v = 0
  · subst hv; simp [Real.zero_rpow hp.ne']
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u₀ : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let e_last : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (Fin.last m) 1
  let R : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (ℝ ∙ (u₀ - e_last))ᗮ.reflection
  have hR_u₀ : R u₀ = e_last := Submodule.reflection_sub_of_inner_comm
    (hu₀_norm.trans (by simp [e_last])) (real_inner_comm _ _)
  let gR : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    Subtype.map R fun _ hx ↦ by simpa using hx
  have hmap : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere.map gR =
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
    rw [LinearIsometryEquiv.map_toSphere R volume, R.measurePreserving.map_eq]
  have hrot : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        |inner ℝ u₀ u.val| ^ p ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        |u.val (Fin.last m)| ^ p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
    conv_rhs => rw [← hmap]
    have hg_cont0 : Continuous (fun y : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
        |y.val (Fin.last m)| ^ p) :=
      (Continuous.abs ((EuclideanSpace.proj (Fin.last m)).continuous.comp
        continuous_subtypeVal)).rpow_const fun _ ↦ Or.inr hp.le
    rw [integral_map (R.continuous.measurable.subtype_map _).aemeasurable
      hg_cont0.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    have hcoe : (gR u : EuclideanSpace ℝ (Fin (m + 1))) = R u.val := rfl
    dsimp only
    rw [hcoe, ← show inner ℝ e_last (R u.val) = (R u.val) (Fin.last m) by
      simp [e_last, EuclideanSpace.inner_single_left], ← hR_u₀, R.inner_map_map]
  have hsc : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        |inner ℝ v u.val| ^ p ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere =
      ‖v‖ ^ p * ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        |u.val (Fin.last m)| ^ p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
    conv_lhs =>
      rw [show v = ‖v‖ • u₀ by simp [u₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']]
    simp_rw [real_inner_smul_left, abs_mul, abs_of_pos hv_pos,
      Real.mul_rpow hv_pos.le (abs_nonneg _), integral_const_mul, hrot]
  rw [hsc, mul_comm (‖v‖ ^ p)]; congr 1
  cases m with
  | zero =>
    have h1 : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, |u.val (Fin.last 0)| ^ p = 1 :=
      fun u ↦ by
        have hnorm := norm_eq_of_mem_sphere u
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs,
          abs_abs] at hnorm
        have hlast : Fin.last 0 = (0 : Fin 1) := rfl
        rw [hlast, hnorm, Real.one_rpow]
    simp_rw [h1]
    rw [integral_const, smul_eq_mul, mul_one, toSphere_real_univ_fin_one,
      show (((0 + 1 : ℕ) : ℝ) - 1) / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
      show ((0 + 1 : ℕ) : ℝ) + p = p + 1 by push_cast; ring]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (p + 1) / 2)).ne']
  | succ k =>
    have hg_cont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ↦
        |u.val (Fin.last (k + 1))| ^ p) :=
      (Continuous.abs ((EuclideanSpace.proj (Fin.last (k + 1))).continuous.comp
        continuous_subtypeVal)).rpow_const fun _ ↦ Or.inr hp.le
    rw [integral_toSphere_fin_succ_comp k (g := fun u ↦ |u.val (Fin.last (k + 1))| ^ p)
      (f := fun _ ↦ 1) (φ := fun s ↦ |Real.sin s| ^ p) hg_cont.aestronglyMeasurable
      (integrable_const 1)
      (((by fun_prop : Continuous fun s : ℝ ↦ Real.cos s ^ k * |Real.sin s| ^ p
        )).intervalIntegrable _ _)
      (fun η s _ ↦ by rw [sphereSlice_last, one_mul]),
      integral_const, smul_eq_mul, mul_one, Measure.real,
      TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (by positivity)]
    have hlat : (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ k * |Real.sin s| ^ p) =
        ProbabilityTheory.beta ((p + 1) / 2) (((k : ℝ) + 1) / 2) := by
      have hinj : InjOn Real.sin (Ioo (-Real.pi / 2) (Real.pi / 2)) := by
        rw [neg_div]; exact Real.strictMonoOn_sin.injOn.mono Ioo_subset_Icc_self
      have himg : Real.sin '' Ioo (-Real.pi / 2) (Real.pi / 2) = Ioo (-1 : ℝ) 1 := by
        ext y; simp only [mem_image, mem_Ioo]
        refine ⟨fun ⟨s, ⟨hs1, hs2⟩, hsy⟩ ↦ ?_, fun ⟨hy1, hy2⟩ ↦
          ⟨Real.arcsin y, ⟨?_, ?_⟩, Real.sin_arcsin hy1.le hy2.le⟩⟩
        · subst hsy
          refine ⟨?_, ?_⟩
          · simpa [Real.sin_neg, Real.sin_pi_div_two] using Real.strictMonoOn_sin
              ⟨le_refl _, by linarith [Real.pi_pos]⟩ ⟨by linarith, hs2.le⟩ (by linarith)
          · simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin
              ⟨by linarith, hs2.le⟩ ⟨by linarith [Real.pi_pos], le_refl _⟩ hs2
        · simpa [neg_div, Real.arcsin_neg_one] using Real.arcsin_lt_arcsin (le_refl _) hy1 hy2.le
        · simpa [Real.arcsin_one] using Real.arcsin_lt_arcsin hy1.le hy2 (le_refl _)
      have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun s _ ↦ (Real.hasDerivAt_sin s).hasDerivWithinAt) hinj
        (fun t : ℝ ↦ |t| ^ p * (1 - t ^ 2) ^ (((k : ℝ) - 1) / 2))
      have hcongr_s : EqOn (fun s : ℝ ↦ |Real.cos s| • (|Real.sin s| ^ p *
            (1 - Real.sin s ^ 2) ^ (((k : ℝ) - 1) / 2)))
          (fun s : ℝ ↦ Real.cos s ^ k * |Real.sin s| ^ p)
          (Ioo (-Real.pi / 2) (Real.pi / 2)) := fun s hs ↦ by
        dsimp only
        have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
        rw [smul_eq_mul, abs_of_pos hcos, show 1 - Real.sin s ^ 2 = Real.cos s ^ (2 : ℝ) by
          rw [Real.rpow_two, Real.cos_sq'], ← Real.rpow_mul hcos.le,
          show (2 : ℝ) * (((k : ℝ) - 1) / 2) = (k : ℝ) - 1 by ring,
          ← mul_assoc, mul_comm (Real.cos s) (|Real.sin s| ^ p), mul_assoc,
          mul_comm (Real.cos s) _, ← Real.rpow_add_one hcos.ne', sub_add_cancel,
          Real.rpow_natCast, mul_comm]
      rw [himg, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        setIntegral_congr_fun measurableSet_Ioo hcongr_s,
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hchg
      rw [← hchg]
      let hfun : ℝ → ℝ := fun t ↦ |t| ^ p * (1 - t ^ 2) ^ (((k : ℝ) - 1) / 2)
      let gbeta : ℝ → ℝ := fun u ↦
        (2 : ℝ)⁻¹ * (u ^ ((p + 1) / 2 - 1) * (1 - u) ^ (((k : ℝ) + 1) / 2 - 1))
      have hinj_sq : InjOn (fun t : ℝ ↦ t ^ (2 : ℝ)) (Ioo (0 : ℝ) 1) :=
        (Real.rpow_left_injOn (two_ne_zero : (2 : ℝ) ≠ 0)).mono fun _ ht ↦ ht.1.le
      have himg_sq : (fun t : ℝ ↦ t ^ (2 : ℝ)) '' Ioo (0 : ℝ) 1 = Ioo 0 1 :=
        Real.image_rpow_Ioo_zero_one two_pos
      have hcongr_sq : EqOn
          (fun t : ℝ ↦ |(2 : ℝ) * t ^ ((2 : ℝ) - 1)| • gbeta (t ^ (2 : ℝ)))
          hfun (Ioo 0 1) := fun t ht ↦ by
        dsimp only [hfun, gbeta]
        rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
          abs_of_pos (mul_pos two_pos ht.1), abs_of_pos ht.1, ← Real.rpow_mul ht.1.le,
          Real.rpow_two, show ((k : ℝ) + 1) / 2 - 1 = ((k : ℝ) - 1) / 2 by ring]
        calc 2 * t * (2⁻¹ * (t ^ (2 * ((p + 1) / 2 - 1)) * (1 - t ^ 2) ^ (((k : ℝ) - 1) / 2)))
            = (t ^ (2 * ((p + 1) / 2 - 1)) * t) * (1 - t ^ 2) ^ (((k : ℝ) - 1) / 2) := by ring
          _ = t ^ p * (1 - t ^ 2) ^ (((k : ℝ) - 1) / 2) := by
              rw [← Real.rpow_add_one ht.1.ne']; congr 2; ring
      have hI_right : IntervalIntegrable hfun volume 0 1 := by
        have hsub0 : IntegrableOn gbeta (Ioo 0 1) volume :=
          ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := (p + 1) / 2)
            (b := ((k : ℝ) + 1) / 2)).2 ⟨by positivity, by positivity⟩).const_mul
            (2⁻¹ : ℝ)
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        refine ((integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
          (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := (2 : ℝ))
            (Or.inl ht.1.ne')).hasDerivWithinAt) hinj_sq gbeta).1 ?_).congr_fun
          hcongr_sq measurableSet_Ioo
        rwa [himg_sq]
      have hval_right : (∫ t in (0 : ℝ)..1, hfun t) =
          ProbabilityTheory.beta ((p + 1) / 2) (((k : ℝ) + 1) / 2) / 2 := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        have hchg2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun t ht ↦ (Real.hasDerivAt_rpow_const (p := (2 : ℝ))
            (Or.inl ht.1.ne')).hasDerivWithinAt) hinj_sq gbeta
        rw [himg_sq, setIntegral_congr_fun measurableSet_Ioo hcongr_sq, integral_const_mul,
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by positivity)] at hchg2
        linarith
      change (∫ t in (-1 : ℝ)..1, hfun t) = _
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (by simpa [hfun] using (hI_right.comp_sub_left 0).symm) hI_right,
        show (∫ t in (-1 : ℝ)..0, hfun t) = ∫ t in (0 : ℝ)..1, hfun t by
          simpa [hfun] using
            (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) hfun).symm,
        hval_right]; ring
    rw [hlat, ProbabilityTheory.beta]
    have hGk : Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hGsum : Real.Gamma ((((k + 1 + 1 : ℕ) : ℝ) + p) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    push_cast at hGk hGsum ⊢
    rw [show (p + 1) / 2 + ((k : ℝ) + 1) / 2 = ((k : ℝ) + 1 + 1 + p) / 2 by ring,
      show ((k : ℝ) + 1 + 1 - 1) / 2 = ((k : ℝ) + 1) / 2 by ring]
    field_simp [hGk, hGsum]

/-- Normalized gradient constant identity for real amplitude vectors $v \in \mathbb{R}^d$. -/
theorem gradHomogConst_toSphere_real_vec_eq {d : ℕ} [NeZero d] {α : ℝ} (hα : -(d : ℝ) < α)
    (v : EuclideanSpace ℝ (Fin d)) :
    let p := (d : ℝ) / ((d : ℝ) + α)
    ((d : ℝ) * (2 * Real.pi) ^ d)⁻¹ * |gradHomogFourierConst d α| ^ p *
        (∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |inner ℝ v u.val| ^ p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) =
      gradHomogConst d α *
        (Real.Gamma ((p + 1) / 2) * Real.Gamma ((d : ℝ) / 2) /
          (√Real.pi * Real.Gamma (((d : ℝ) + p) / 2))) * ‖v‖ ^ p := by
  intro p
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hτ : 0 < (d : ℝ) + α := by linarith
  have hp_pos : 0 < p := div_pos hd_pos hτ
  rw [integral_toSphere_abs_inner_rpow hp_pos v]
  have hcp : ((2 * Real.pi) ^ d)⁻¹ * |gradHomogFourierConst d α| ^ p =
      gradHomogConst d α * (Real.Gamma ((d : ℝ) / 2 + 1) / Real.pi ^ ((d : ℝ) / 2)) := by
    have hvol := gradHomogConst_eq_volume_div_two_pi_pow (d := d) hα
    let c := |gradHomogFourierConst d α|
    rcases eq_or_lt_of_le (abs_nonneg (gradHomogFourierConst d α)) with hc0 | hc_pos
    · have h0_set :
          {ξ : EuclideanSpace ℝ (Fin d) | c * ‖ξ‖ ^ (-(d : ℝ) - α) > 1} = ∅ := by
        ext ξ; simp [c, ← hc0]
      rw [hvol, h0_set, measure_empty, ENNReal.toReal_zero, zero_div, ← hc0,
        Real.zero_rpow hp_pos.ne', mul_zero, zero_mul]
    · rw [hvol, show -(d : ℝ) - α = -((d : ℝ) + α) by ring,
        volume_rpow_neg_gt_one hc_pos hτ]
      have hG1 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      rw [ENNReal.toReal_ofReal (by positivity)]; dsimp only [p, c]
      field_simp [hG1.ne', (Real.rpow_pos_of_pos Real.pi_pos ((d : ℝ) / 2)).ne',
        pow_ne_zero d Real.two_pi_pos.ne']
  rw [mul_inv, mul_assoc ((d : ℝ))⁻¹, hcp,
    Real.Gamma_add_one (by positivity : (d : ℝ) / 2 ≠ 0),
    show Real.pi ^ ((d : ℝ) / 2) = Real.pi ^ (((d : ℝ) - 1) / 2) * √Real.pi by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring]
  field_simp [hd_pos.ne', (Real.rpow_pos_of_pos Real.pi_pos (((d : ℝ) - 1) / 2)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < ((d : ℝ) + p) / 2)).ne']

/-- Sign-sharpness witness for $|\alpha + 1|$ in `gradHomogConst` at $(d, \alpha) = (3, -2)$. -/
theorem gradHomogConst_erratum_three_neg_two :
    let d : ℕ := 3
    let α : ℝ := -2
    let p : ℝ := (d : ℝ) / ((d : ℝ) + α)
    (-(d : ℝ) < α) ∧ (∀ k : ℕ, α ≠ 2 * (k : ℝ) + 1) ∧ p = 3 ∧
      ((((α + 1) * Real.Gamma (((d : ℝ) + α + 1) / 2)) /
        (Real.pi ^ (α / 2) * |Real.Gamma ((-α + 1) / 2)|)) ^ p /
          Real.Gamma ((d : ℝ) / 2 + 1) < 0) ∧
      0 < gradHomogConst d α := by
  intro d α p
  have hp : p = 3 := by dsimp [p, d, α]; norm_num
  have hΓ1 : 0 < Real.Gamma (((d : ℝ) + α + 1) / 2) :=
    Real.Gamma_pos_of_pos (by norm_num [d, α])
  have hΓ3 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num [d])
  have hden : 0 < Real.pi ^ (α / 2) * |Real.Gamma ((-α + 1) / 2)| :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (abs_pos.mpr (Real.Gamma_pos_of_pos (by dsimp [α]; norm_num)).ne')
  refine ⟨by dsimp [d, α]; norm_num, fun k hk ↦ by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; dsimp [α] at hk; linarith,
    hp, ?_, ?_⟩
  · rw [hp, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact div_neg_of_neg_of_pos (Odd.pow_neg (by decide)
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by dsimp [α]; norm_num) hΓ1) hden)) hΓ3
  · rw [gradHomogConst_def]
    exact div_pos (Real.rpow_pos_of_pos (div_pos (mul_pos
      (abs_pos.mpr (by dsimp [α]; norm_num)) hΓ1) hden) _) hΓ3

end PowerAndGradientSymbols

end MeasureTheory

end
