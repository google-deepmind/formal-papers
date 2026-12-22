module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.ChartSobolevMap
public import TauCeti.Analysis.PDE.Regularity.Basic
public import TauCeti.Analysis.PDE.Regularity.FlatBoundary
public import TauCeti.Analysis.PDE.Regularity.HalfSpace.Basic
public import TauCeti.Analysis.PDE.Regularity.HalfSpace.HigherOrder.Basic
public import TauCeti.Analysis.PDE.Regularity.HalfSpace.HigherOrder.Estimate
public import TauCeti.Analysis.PDE.Regularity.Interior.Basic
public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
public import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
public import TauCeti.Analysis.PDE.Regularity.Interior.Families
public import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
public import TauCeti.Analysis.PDE.Regularity.Interior.Localization
public import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
public import TauCeti.Analysis.PDE.Regularity.Interior.ThirdOrder

import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.PDE.Ellipticity.Extension
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Quantitative Elliptic $H^2$ Regularity: Normal Recovery, Interior, and Flat Boundary

This module upgrades the qualitative $H^2$ regularity theorems of `TauCeti.Analysis.PDE.Regularity`
to explicit quantitative `W^{2,2}` norm estimates whose constants depend only on the domain
geometry, ellipticity bounds, and coefficient Lipschitz constants — never on the solution `u` or
forcing `f`.

## Main declarations

* `MeasureTheory.exists_norm_le_hasWeakLineDerivOn_normal`: quantitative normal second-derivative
  recovery from the divergence-form equation `-div(a ∇u) = f` and quantitative tangential
  second-derivative bounds (reusable on half-spaces and on each side of a flat interface).
* `MeasureTheory.exists_wkp_two_of_tangential_bounds`: assembles a full `W^{2,2}(Ω)` element with
  quantitative norm bound from the PDE and tangential second-derivative bounds.
* `MeasureTheory.exists_norm_localizedForcing_le`: uniform $L^2$ norm bound for the localized
  forcing `TauCeti.PDE.localizedForcing a ψ f u` in terms of `‖f‖ + ‖u‖`.
* `MeasureTheory.exists_interior_wkp_two_shift`,
  `MeasureTheory.exists_flatBoundary_wkp_two_shift`: local quantitative interior and flat-boundary
  $H^2$ shifts with constants independent of `(f, u)`.
-/

@[expose] public section

namespace MeasureTheory

open Filter InnerProductSpace Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

section NormalRecovery

private lemma starProjection_orthogonal_singleton_eq (ν z : Euclid3) :
    (ℝ ∙ ν)ᗮ.starProjection z = z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν := by
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    RCLike.ofReal_real_eq_id, id_eq, real_inner_comm]

private lemma setIntegral_energyFormH1_split {Ω : Opens Euclid3}
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {ν : Euclid3}
    {P : Euclid3 → Euclid3} (hP : ∀ z, P z = z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν)
    {U : TauCeti.W1p volume Ω 2} {f : Lp ℝ 2 (volume.restrict Ω)}
    (hloc : ∀ p j, LocallyIntegrableOn (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x) p
      (EuclideanSpace.basisFun (Fin 3) ℝ j) •
        ⟪TauCeti.W1p.gradient U x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ) Ω volume)
    (hU : ∀ φ : 𝓓(Ω, ℝ), TauCeti.PDE.energyFormH1 a 0 0 U
      (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, f x * φ x)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x ν •
      ∑ j : Fin 3, TauCeti.PDE.matrixBilinearForm (a x) ((‖ν‖ ^ 2)⁻¹ • ν)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) •
        ⟪TauCeti.W1p.gradient U x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ ∂volume +
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x
        (P (EuclideanSpace.basisFun (Fin 3) ℝ i)) •
        (TauCeti.PDE.matrixBilinearForm (a x) (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) •
          ⟪TauCeti.W1p.gradient U x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ) ∂volume =
      ∫ x in Ω, f x * φ x ∂volume := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let ν' : Euclid3 := (‖ν‖ ^ 2)⁻¹ • ν
  have hφ : Differentiable ℝ (φ : Euclid3 → ℝ) := φ.contDiff.differentiable (by simp)
  have hW := locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ hloc ν' j
  have hI : ∀ (v p : Euclid3) (j : Fin 3), Integrable (fun x ↦
      lineDeriv ℝ (φ : Euclid3 → ℝ) x v •
        (TauCeti.PDE.matrixBilinearForm (a x) p (b j) •
          ⟪TauCeti.W1p.gradient U x, b j⟫_ℝ)) volume :=
    fun v p j ↦ TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc p j) φ v
  have hIW : Integrable (fun x ↦ lineDeriv ℝ (φ : Euclid3 → ℝ) x ν •
      ∑ j : Fin 3, TauCeti.PDE.matrixBilinearForm (a x) ν' (b j) •
        ⟪TauCeti.W1p.gradient U x, b j⟫_ℝ) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hW φ ν
  have hpt : ∫ x in Ω, TauCeti.PDE.matrixBilinearForm (a x)
        (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x)
        (TauCeti.W1p.gradient U x) =
      ∫ x in Ω, (lineDeriv ℝ (φ : Euclid3 → ℝ) x ν •
        ∑ j : Fin 3, TauCeti.PDE.matrixBilinearForm (a x) ν' (b j) •
          ⟪TauCeti.W1p.gradient U x, b j⟫_ℝ +
        ∑ i : Fin 3, ∑ j : Fin 3, lineDeriv ℝ (φ : Euclid3 → ℝ) x (P (b i)) •
          (TauCeti.PDE.matrixBilinearForm (a x) (b i) (b j) •
            ⟪TauCeti.W1p.gradient U x, b j⟫_ℝ)) := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx,
      ← ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      b.bilin_eq_inner_mul_sum_add_sum_sum_inner_starProjection b _ ν]
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, RCLike.ofReal_real_eq_id,
      id_eq, starProjection_orthogonal_singleton_eq,
      real_inner_comm (gradient (φ : Euclid3 → ℝ) x),
      real_inner_comm (TauCeti.W1p.gradient U x),
      inner_gradient_left, (hφ x).lineDeriv_eq_fderiv, smul_eq_mul, Finset.mul_sum, hP, ν']
  rw [← hU φ, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral, hpt,
    integral_add hIW.integrableOn (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hI (P (b i)) (b i) j).integrableOn),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hI (P (b i)) (b i) j).integrableOn,
    TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ ν]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hI (P (b i)) (b i) j).integrableOn]
  exact Finset.sum_congr rfl fun j _ ↦
    (TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (P (b i))).symm

private lemma hasWeakLineDerivOn_sum_smul_inner_gradient {Ω : Opens Euclid3}
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {ν : Euclid3}
    (ha : ∀ p q, ContinuousOn (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x) p q) Ω)
    {f : Lp ℝ 2 (volume.restrict Ω)} {U : TauCeti.W1p volume Ω 2}
    (hU : ∀ φ : 𝓓(Ω, ℝ), TauCeti.PDE.energyFormH1 a 0 0 U
      (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, f x * φ x)
    {G : Fin 3 → Fin 3 → Euclid3 → ℝ}
    (hG : ∀ i j : Fin 3, TauCeti.HasWeakLineDerivOn volume Ω
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x) (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) •
        ⟪TauCeti.W1p.gradient U x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ)
      (G i j) (EuclideanSpace.basisFun (Fin 3) ℝ i -
        (⟪EuclideanSpace.basisFun (Fin 3) ℝ i, ν⟫_ℝ / ‖ν‖ ^ 2) • ν)) :
    TauCeti.HasWeakLineDerivOn volume Ω (fun x ↦ ∑ j : Fin 3,
      TauCeti.PDE.matrixBilinearForm (a x) ((‖ν‖ ^ 2)⁻¹ • ν)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) •
        ⟪TauCeti.W1p.gradient U x, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ)
      (fun x ↦ -(f x + ∑ i : Fin 3, ∑ j : Fin 3, G i j x)) ν := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let ν' : Euclid3 := (‖ν‖ ^ 2)⁻¹ • ν
  let P : Euclid3 → Euclid3 := fun z ↦ z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν
  have hΩ : IsLocallyClosed (Ω : Set Euclid3) := Ω.isOpen.isLocallyClosed
  have hloc : ∀ p (j : Fin 3), LocallyIntegrableOn (fun x ↦
      TauCeti.PDE.matrixBilinearForm (a x) p (b j) •
        ⟪TauCeti.W1p.gradient U x, b j⟫_ℝ) Ω volume := fun p j ↦ by
    have h := ((TauCeti.W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv
    simp only [innerSL_apply_apply] at h
    exact h.continuousOn_smul hΩ (ha p (b j))
  have hW := locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ hloc ν' j
  have hGloc : LocallyIntegrableOn (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, G i j x) Ω volume :=
    locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦
      locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ (hG i j).locallyIntegrableOn_deriv
  have hfloc : LocallyIntegrableOn (f : Euclid3 → ℝ) Ω volume :=
    Lp.locallyIntegrableOn f (by norm_num)
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hW, (hfloc.add hGloc).neg,
    fun φ ↦ ?_⟩
  have heq := setIntegral_energyFormH1_split (P := P) (fun _ ↦ rfl) hloc hU φ
  have htan : ∀ i j : Fin 3, ∫ x, lineDeriv ℝ (φ : Euclid3 → ℝ) x (P (b i)) •
      (TauCeti.PDE.matrixBilinearForm (a x) (b i) (b j) •
        ⟪TauCeti.W1p.gradient U x, b j⟫_ℝ) =
      -∫ x, (φ : Euclid3 → ℝ) x • G i j x := fun i j ↦
    (hG i j).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hIG : ∀ i j : Fin 3, Integrable (fun x ↦ (φ : Euclid3 → ℝ) x • G i j x) volume :=
    fun i j ↦ φ.integrable_smul (hG i j).locallyIntegrableOn_deriv
  have hR : -∫ x, (φ : Euclid3 → ℝ) x • -(f x + ∑ i : Fin 3, ∑ j : Fin 3, G i j x) =
      (∫ x in Ω, f x * φ x) +
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, (φ : Euclid3 → ℝ) x • G i j x := by
    have hIf : Integrable (fun x ↦ (φ : Euclid3 → ℝ) x • (f : Euclid3 → ℝ) x) volume :=
      φ.integrable_smul hfloc
    have hIGsum : Integrable (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, (φ : Euclid3 → ℝ) x • G i j x)
        volume :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hIG i j
    have hpt : (fun x ↦ (φ : Euclid3 → ℝ) x • -(f x + ∑ i : Fin 3, ∑ j : Fin 3, G i j x)) =
        fun x ↦ -((φ : Euclid3 → ℝ) x • f x +
          ∑ i : Fin 3, ∑ j : Fin 3, (φ : Euclid3 → ℝ) x • G i j x) := by
      ext x
      simp only [smul_neg, smul_add, Finset.smul_sum]
    rw [hpt, integral_neg, neg_neg, integral_add hIf hIGsum,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hIG i j]
    congr 1
    · rw [← TauCeti.setIntegral_smul_eq_integral_smul φ]
      simp only [smul_eq_mul, mul_comm]
    · exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hIG i j
  simp only [b] at htan ⊢
  rw [hR, ← heq]
  simp only [htan, Finset.sum_neg_distrib]
  ring

private lemma coeFn_finset_sum_lp {ι : Type} (μ : Measure Euclid3) (s : Finset ι)
    (u : ι → Lp ℝ 2 μ) :
    (∑ i ∈ s, u i : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hx1, Pi.add_apply, hx2]

private lemma norm_proj_le_two_mul {ν : Euclid3} (hν : ν ≠ 0) (z : Euclid3) :
    ‖z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν‖ ≤ 2 * ‖z‖ := by
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.2 hν
  calc ‖z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν‖
      ≤ ‖z‖ + ‖(⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν‖ := norm_sub_le _ _
    _ = ‖z‖ + |⟪z, ν⟫_ℝ| / ‖ν‖ ^ 2 * ‖ν‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖ν‖)]
    _ ≤ ‖z‖ + (‖z‖ * ‖ν‖) / ‖ν‖ ^ 2 * ‖ν‖ := by
        gcongr; exact abs_real_inner_le_norm z ν
    _ = 2 * ‖z‖ := by field_simp [hν_pos.ne']; ring

/-- **Quantitative normal second-derivative recovery.** On an open set `Ω ⊆ ℝ³` with uniformly
elliptic Lipschitz principal coefficient `a` and normal direction `ν ≠ 0`, there exists `C ≥ 0`
depending only on `(Ω, ν, a, lam, Lam, K)` such that every weak solution `U ∈ H¹(Ω)` of
`-div(a ∇U) = f` admitting quantitative tangential second-derivative bounds `B_tan` also has
`∂_ν ∂_ν U ∈ L²(Ω)` with norm `≤ C * (‖f‖ + ‖∇U‖ + B_tan)`. -/
theorem exists_norm_le_hasWeakLineDerivOn_normal {Ω : Opens Euclid3} {ν : Euclid3}
    (hν : ν ≠ 0)
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : TauCeti.PDE.UniformlyEllipticOn (Ω : Set Euclid3) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) Ω) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
        (U : TauCeti.W1p (volume : Measure Euclid3) Ω 2) (B_tan : ℝ),
        0 ≤ B_tan →
        (∀ φ : 𝓓(Ω, ℝ), TauCeti.PDE.energyFormH1 a 0 0 U
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, f x * φ x) →
        (∀ y τ : Euclid3, ⟪τ, ν⟫_ℝ = 0 →
          ∃ G : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω),
            TauCeti.HasWeakLineDerivOn volume Ω
              (fun x ↦ ⟪TauCeti.W1p.gradient U x, y⟫_ℝ) G τ ∧
            ‖G‖ ≤ B_tan * ‖y‖ * ‖τ‖) →
        ∃ G : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω),
          TauCeti.HasWeakLineDerivOn volume Ω
            (fun x ↦ ⟪TauCeti.W1p.gradient U x, ν⟫_ℝ) G ν ∧
          ‖G‖ ≤ C * (‖f‖ + ‖TauCeti.W1p.gradient U‖ + B_tan) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let ν' : Euclid3 := (‖ν‖ ^ 2)⁻¹ • ν
  let P : Euclid3 → Euclid3 := fun z ↦ z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν
  have hN : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.2 hν) 2
  have hΩm : MeasurableSet (Ω : Set Euclid3) := Ω.isOpen.measurableSet
  have hP : ∀ z, ⟪P z, ν⟫_ℝ = 0 :=
    fun z ↦ by simpa only [sub_zero] using TauCeti.real_inner_sub_div_norm_sq_smul_self_eq hν z 0
  have hβL := TauCeti.PDE.lipschitzOnWith_matrixBilinearForm_apply_apply hK
  let L_inv : ℝ≥0 := K * ‖ν'‖₊ * ‖ν'‖₊ / (lam * ‖ν'‖ ^ 2).toNNReal ^ 2
  let B_inv : ℝ := (lam * ‖ν'‖ ^ 2)⁻¹
  have hν' : ν' ≠ 0 := smul_ne_zero (inv_ne_zero hN.ne') hν
  have hrL : LipschitzOnWith L_inv
      (fun x ↦ (TauCeti.PDE.matrixBilinearForm (a x) ν' ν')⁻¹) Ω :=
    TauCeti.PDE.lipschitzOnWith_inv_matrixBilinearForm_self ha hK hν'
  have hrb : ∀ x ∈ (Ω : Set Euclid3),
      ‖(TauCeti.PDE.matrixBilinearForm (a x) ν' ν')⁻¹‖ ≤ B_inv :=
    fun x hx ↦ TauCeti.PDE.norm_inv_matrixBilinearForm_self_le ha hx ν'
  have hne : ∀ x ∈ (Ω : Set Euclid3), TauCeti.PDE.matrixBilinearForm (a x) ν' ν' ≠ 0 :=
    fun x hx ↦ ((mul_pos ha.pos (pow_pos (norm_pos_iff.2 hν') 2)).trans_le
      (by simpa only [TauCeti.PDE.matrixBilinearForm_self] using ha.lower_bound hx ν')).ne'
  let Lam' : ℝ := max 0 Lam
  let B_inv' : ℝ := max 0 B_inv
  have hLam' : 0 ≤ Lam' := le_max_left 0 Lam
  have hBinv' : 0 ≤ B_inv' := le_max_left 0 B_inv
  let C_G : ℝ := 18 * (Lam' + (K : ℝ))
  let C_T : ℝ := 6 * (Lam' + (K : ℝ)) * ‖ν'‖ * ‖ν‖
  let C_tot : ℝ := B_inv' * (1 + C_G + C_T) + (L_inv : ℝ) * Lam' * ‖ν'‖ ^ 2 * ‖ν‖ ^ 2
  refine ⟨C_tot, by positivity, fun f U B_tan hB hU htan ↦ ?_⟩
  have hgrad : ∀ z : Euclid3, MemLp (fun x ↦ ⟪TauCeti.W1p.gradient U x, z⟫_ℝ) 2
      (volume.restrict Ω) := fun z ↦ (Lp.memLp (TauCeti.W1p.gradient U)).inner_const z
  have hgrad_norm : ∀ z : Euclid3,
      ‖(hgrad z).toLp _‖ ≤ ‖z‖ * ‖TauCeti.W1p.gradient U‖ := fun z ↦ by
    have hae : ∀ᵐ x ∂volume.restrict Ω,
        ‖(hgrad z).toLp _ x‖ ≤ ‖z‖ * ‖TauCeti.W1p.gradient U x‖ := by
      filter_upwards [(hgrad z).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, mul_comm]
      exact abs_real_inner_le_norm (TauCeti.W1p.gradient U x) z
    have hlp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2
    rw [Lp.norm_def, Lp.norm_def]
    calc (eLpNorm ((hgrad z).toLp _) 2 (volume.restrict Ω)).toReal
        ≤ (ENNReal.ofReal ‖z‖ *
            eLpNorm (TauCeti.W1p.gradient U) 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hlp
      _ = ‖z‖ * (eLpNorm (TauCeti.W1p.gradient U) 2 (volume.restrict Ω)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg z)]
  have hswap : ∀ τ : Euclid3, ⟪τ, ν⟫_ℝ = 0 →
      ∃ G : Lp ℝ 2 (volume.restrict Ω),
        TauCeti.HasWeakLineDerivOn volume Ω
          (fun x ↦ ⟪TauCeti.W1p.gradient U x, τ⟫_ℝ) G ν ∧
        ‖G‖ ≤ B_tan * ‖ν‖ * ‖τ‖ := fun τ hτ ↦ by
    obtain ⟨G, hG, hGn⟩ := htan ν τ hτ
    exact ⟨G, TauCeti.W1p.hasWeakLineDerivOn_inner_gradient_comm hG, hGn⟩
  let β : Euclid3 → Euclid3 → Euclid3 → ℝ :=
    fun p q x ↦ TauCeti.PDE.matrixBilinearForm (a x) p q
  have hβ_bd : ∀ p q : Euclid3, ∀ x ∈ (Ω : Set Euclid3),
      |β p q x| ≤ Lam' * ‖p‖ * ‖q‖ := fun p q x hx ↦ by
    have h := ha.norm_point_matrixBilinearForm_le hx p q
    rw [Real.norm_eq_abs] at h
    exact h.trans (by gcongr; exact le_max_right 0 Lam)
  have hprod : ∀ (p q z v : Euclid3) (G₀ : Lp ℝ 2 (volume.restrict Ω)),
      TauCeti.HasWeakLineDerivOn volume Ω
        (fun x ↦ ⟪TauCeti.W1p.gradient U x, z⟫_ℝ) G₀ v →
      ∃ G : Lp ℝ 2 (volume.restrict Ω),
        TauCeti.HasWeakLineDerivOn volume Ω
          (fun x ↦ β p q x • ⟪TauCeti.W1p.gradient U x, z⟫_ℝ) G v ∧
        ‖G‖ ≤ Lam' * ‖p‖ * ‖q‖ * ‖G₀‖ +
          (K : ℝ) * ‖p‖ * ‖q‖ * ‖v‖ * ‖z‖ * ‖TauCeti.W1p.gradient U‖ := by
    intro p q z v G₀ hG₀
    obtain ⟨G, hG_wd, hG_norm⟩ := exists_lp_lipschitzOnWith_smul_norm_le
      (by positivity : 0 ≤ Lam' * ‖p‖ * ‖q‖) hG₀ (hβL p q) (hβ_bd p q)
      (hgrad z) (Lp.memLp G₀)
    have hG0_eq : ‖(Lp.memLp G₀).toLp _‖ = ‖G₀‖ := by
      congr 1; exact Lp.ext (Lp.memLp G₀).coeFn_toLp
    refine ⟨G, by simpa only [smul_eq_mul] using hG_wd, hG_norm.trans ?_⟩
    rw [hG0_eq]
    have hKcoe :
        ((K * ‖p‖₊ * ‖q‖₊ : ℝ≥0) : ℝ) = (K : ℝ) * ‖p‖ * ‖q‖ := by
      simp [NNReal.coe_mul]
    rw [hKcoe]
    have h2 : (K : ℝ) * ‖p‖ * ‖q‖ * ‖v‖ * ‖(hgrad z).toLp _‖ ≤
        (K : ℝ) * ‖p‖ * ‖q‖ * ‖v‖ * (‖z‖ * ‖TauCeti.W1p.gradient U‖) :=
      mul_le_mul_of_nonneg_left (hgrad_norm z) (by positivity)
    linarith
  have hG_ex : ∀ i j : Fin 3, ∃ G : Lp ℝ 2 (volume.restrict Ω),
      TauCeti.HasWeakLineDerivOn volume Ω
        (fun x ↦ β (b i) (b j) x • ⟪TauCeti.W1p.gradient U x, b j⟫_ℝ) G (P (b i)) ∧
      ‖G‖ ≤ 2 * (Lam' + (K : ℝ)) * (‖TauCeti.W1p.gradient U‖ + B_tan) := fun i j ↦ by
    obtain ⟨G₀, hG₀, hG₀n⟩ := htan (b j) (P (b i)) (hP (b i))
    obtain ⟨G, hG, hGn⟩ := hprod (b i) (b j) (b j) (P (b i)) G₀ hG₀
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
    have hPbi : ‖P (b i)‖ ≤ 2 := by simpa [hbi] using norm_proj_le_two_mul hν (b i)
    refine ⟨G, hG, hGn.trans ?_⟩
    rw [hbi, hbj, mul_one, mul_one, mul_one, mul_one]
    have h1 : Lam' * ‖G₀‖ ≤ Lam' * (2 * B_tan) := by
      refine mul_le_mul_of_nonneg_left ?_ hLam'
      calc ‖G₀‖ ≤ B_tan * 1 * ‖P (b i)‖ := by simpa [hbj] using hG₀n
        _ ≤ B_tan * 1 * 2 := by gcongr
        _ = 2 * B_tan := by ring
    have h2 : (K : ℝ) * ‖P (b i)‖ * ‖TauCeti.W1p.gradient U‖ ≤
        (K : ℝ) * 2 * ‖TauCeti.W1p.gradient U‖ := by
      gcongr
    nlinarith [norm_nonneg (TauCeti.W1p.gradient U), hB, hLam', K.coe_nonneg]
  choose G hG hGn using hG_ex
  have hW := hasWeakLineDerivOn_sum_smul_inner_gradient (fun p q ↦ (hβL p q).continuousOn)
    hU (G := fun i j ↦ G i j) hG
  have hT_ex : ∀ j : Fin 3, ∃ T : Lp ℝ 2 (volume.restrict Ω),
      TauCeti.HasWeakLineDerivOn volume Ω
        (fun x ↦ β ν' (b j) x • ⟪TauCeti.W1p.gradient U x, P (b j)⟫_ℝ) T ν ∧
      ‖T‖ ≤ 2 * (Lam' + (K : ℝ)) * ‖ν'‖ * ‖ν‖ *
        (‖TauCeti.W1p.gradient U‖ + B_tan) := by
    intro j
    obtain ⟨T₀, hT₀, hT₀n⟩ := hswap (P (b j)) (hP (b j))
    obtain ⟨T, hT, hTn⟩ := hprod ν' (b j) (P (b j)) ν T₀ hT₀
    have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
    have hPbj : ‖P (b j)‖ ≤ 2 := by simpa [hbj] using norm_proj_le_two_mul hν (b j)
    refine ⟨T, hT, hTn.trans ?_⟩
    rw [hbj, mul_one, mul_one]
    have h1 : Lam' * ‖ν'‖ * ‖T₀‖ ≤ 2 * Lam' * ‖ν'‖ * ‖ν‖ * B_tan := by
      calc Lam' * ‖ν'‖ * ‖T₀‖ ≤ Lam' * ‖ν'‖ * (B_tan * ‖ν‖ * 2) :=
            mul_le_mul_of_nonneg_left (hT₀n.trans (by gcongr)) (by positivity)
        _ = 2 * Lam' * ‖ν'‖ * ‖ν‖ * B_tan := by ring
    have h2 : (K : ℝ) * ‖ν'‖ * ‖ν‖ * ‖P (b j)‖ * ‖TauCeti.W1p.gradient U‖ ≤
        2 * (K : ℝ) * ‖ν'‖ * ‖ν‖ * ‖TauCeti.W1p.gradient U‖ := by
      calc (K : ℝ) * ‖ν'‖ * ‖ν‖ * ‖P (b j)‖ * ‖TauCeti.W1p.gradient U‖
          ≤ (K : ℝ) * ‖ν'‖ * ‖ν‖ * 2 * ‖TauCeti.W1p.gradient U‖ := by gcongr
        _ = 2 * (K : ℝ) * ‖ν'‖ * ‖ν‖ * ‖TauCeti.W1p.gradient U‖ := by ring
    have h3 : 0 ≤ 2 * Lam' * ‖ν'‖ * ‖ν‖ * ‖TauCeti.W1p.gradient U‖ := by positivity
    have h4 : 0 ≤ 2 * (K : ℝ) * ‖ν'‖ * ‖ν‖ * B_tan := by positivity
    linarith
  choose T hT hTn using hT_ex
  have hR := hW.sub (TauCeti.HasWeakLineDerivOn.sum Finset.univ fun j _ ↦ hT j)
  have hRc : ∀ x, (∑ j : Fin 3, β ν' (b j) x • ⟪TauCeti.W1p.gradient U x, b j⟫_ℝ) -
      ∑ j : Fin 3, β ν' (b j) x • ⟪TauCeti.W1p.gradient U x, P (b j)⟫_ℝ =
        β ν' ν' x * ⟪TauCeti.W1p.gradient U x, ν⟫_ℝ := fun x ↦ by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, starProjection_orthogonal_singleton_eq,
      real_inner_comm (TauCeti.W1p.gradient U x), smul_eq_mul, P] using
      b.sum_apply_mul_inner_sub_sum_apply_mul_inner_starProjection
        (TauCeti.PDE.matrixBilinearForm (a x) ν') ν (TauCeti.W1p.gradient U x)
  have hRm : MemLp (fun x ↦
      (∑ j : Fin 3, β ν' (b j) x • ⟪TauCeti.W1p.gradient U x, b j⟫_ℝ) -
      ∑ j : Fin 3, β ν' (b j) x • ⟪TauCeti.W1p.gradient U x, P (b j)⟫_ℝ) 2
      (volume.restrict Ω) := by
    simp only [hRc]
    exact (memLp_top_of_bound ((hβL ν' ν').continuousOn.aestronglyMeasurable hΩm)
      (Lam' * ‖ν'‖ * ‖ν'‖) ((ae_restrict_mem hΩm).mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using hβ_bd ν' ν' x hx)).mul (hgrad ν)
  have hR'm : MemLp (fun x ↦ -(f x + ∑ i : Fin 3, ∑ j : Fin 3, G i j x) -
      ∑ j : Fin 3, T j x) 2 (volume.restrict Ω) :=
    ((Lp.memLp f).add (memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
      Lp.memLp (G i j))).neg.sub (memLp_finsetSum _ fun j _ ↦ Lp.memLp (T j))
  have hrb' : ∀ x ∈ (Ω : Set Euclid3), |(β ν' ν' x)⁻¹| ≤ B_inv' := fun x hx ↦
    (by simpa only [Real.norm_eq_abs] using hrb x hx : |(β ν' ν' x)⁻¹| ≤ B_inv).trans
      (le_max_right 0 B_inv)
  obtain ⟨G', hG'_wd, hG'_norm⟩ := exists_lp_lipschitzOnWith_smul_norm_le hBinv' hR hrL hrb'
    hRm hR'm
  have hRm_le :
      ‖hRm.toLp _‖ ≤ Lam' * ‖ν'‖ ^ 2 * ‖ν‖ * ‖TauCeti.W1p.gradient U‖ := by
    have hae : ∀ᵐ x ∂volume.restrict Ω,
        ‖hRm.toLp _ x‖ ≤
          (Lam' * ‖ν'‖ ^ 2 * ‖ν‖) * ‖TauCeti.W1p.gradient U x‖ := by
      filter_upwards [hRm.coeFn_toLp, ae_restrict_mem hΩm] with x hx hxΩ
      rw [hx, hRc x, Real.norm_eq_abs, abs_mul]
      calc |β ν' ν' x| * |⟪TauCeti.W1p.gradient U x, ν⟫_ℝ|
          ≤ (Lam' * ‖ν'‖ * ‖ν'‖) * (‖TauCeti.W1p.gradient U x‖ * ‖ν‖) :=
            mul_le_mul (hβ_bd ν' ν' x hxΩ) (abs_real_inner_le_norm _ _) (abs_nonneg _)
              (by positivity)
        _ = (Lam' * ‖ν'‖ ^ 2 * ‖ν‖) * ‖TauCeti.W1p.gradient U x‖ := by ring
    have hlp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2
    rw [Lp.norm_def, Lp.norm_def]
    calc (eLpNorm (hRm.toLp _) 2 (volume.restrict Ω)).toReal
        ≤ (ENNReal.ofReal (Lam' * ‖ν'‖ ^ 2 * ‖ν‖) *
            eLpNorm (TauCeti.W1p.gradient U) 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hlp
      _ = Lam' * ‖ν'‖ ^ 2 * ‖ν‖ *
            (eLpNorm (TauCeti.W1p.gradient U) 2 (volume.restrict Ω)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hR'm_le :
      ‖hR'm.toLp _‖ ≤ ‖f‖ + (C_G + C_T) * (‖TauCeti.W1p.gradient U‖ + B_tan) := by
    let μΩ : Measure Euclid3 := (volume : Measure Euclid3).restrict Ω
    let sumG : Lp ℝ 2 μΩ := ∑ i : Fin 3, ∑ j : Fin 3, G i j
    let sumT : Lp ℝ 2 μΩ := ∑ j : Fin 3, T j
    have hsumG_ae : sumG =ᵐ[μΩ] fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, G i j x := by
      have houter := coeFn_finset_sum_lp μΩ Finset.univ (fun i : Fin 3 ↦ ∑ j : Fin 3, G i j)
      have h0 := coeFn_finset_sum_lp μΩ Finset.univ (G 0)
      have h1 := coeFn_finset_sum_lp μΩ Finset.univ (G 1)
      have h2 := coeFn_finset_sum_lp μΩ Finset.univ (G 2)
      filter_upwards [houter, h0, h1, h2] with x hx hx0 hx1 hx2
      refine hx.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
    have hlp_eq : hR'm.toLp _ = -(f + sumG) - sumT := by
      apply Lp.ext
      filter_upwards [hR'm.coeFn_toLp, Lp.coeFn_sub (-(f + sumG)) sumT,
        Lp.coeFn_neg (f + sumG), Lp.coeFn_add f sumG, hsumG_ae,
        coeFn_finset_sum_lp μΩ Finset.univ T] with x hx hsub hneg hadd hGae hTae
      rw [hx, hsub, Pi.sub_apply, hneg, Pi.neg_apply, hadd, Pi.add_apply, hGae, hTae]
    rw [hlp_eq]
    have hsumG_le : ‖sumG‖ ≤ C_G * (‖TauCeti.W1p.gradient U‖ + B_tan) := by
      calc ‖sumG‖ ≤ ∑ i : Fin 3, ‖∑ j : Fin 3, G i j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
              (2 * (Lam' + (K : ℝ)) * (‖TauCeti.W1p.gradient U‖ + B_tan)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hGn i j
        _ = C_G * (‖TauCeti.W1p.gradient U‖ + B_tan) := by simp [C_G]; ring
    have hsumT_le : ‖sumT‖ ≤ C_T * (‖TauCeti.W1p.gradient U‖ + B_tan) := by
      calc ‖sumT‖ ≤ ∑ j : Fin 3, ‖T j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3,
              (2 * (Lam' + (K : ℝ)) * ‖ν'‖ * ‖ν‖ *
                (‖TauCeti.W1p.gradient U‖ + B_tan)) :=
            Finset.sum_le_sum fun j _ ↦ hTn j
        _ = C_T * (‖TauCeti.W1p.gradient U‖ + B_tan) := by simp [C_T]; ring
    have htri : ‖-(f + sumG) - sumT‖ ≤ ‖f‖ + ‖sumG‖ + ‖sumT‖ := by
      calc ‖-(f + sumG) - sumT‖ ≤ ‖-(f + sumG)‖ + ‖sumT‖ := norm_sub_le _ _
        _ = ‖f + sumG‖ + ‖sumT‖ := by rw [norm_neg]
        _ ≤ ‖f‖ + ‖sumG‖ + ‖sumT‖ := add_le_add (norm_add_le _ _) le_rfl
    linarith
  refine ⟨G', hG'_wd.congr_ae ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hΩm] with x hx
    refine (congrArg (fun t ↦ (β ν' ν' x)⁻¹ * t) (hRc x)).trans ?_
    rw [← mul_assoc, inv_mul_cancel₀ (hne x hx), one_mul]
  · refine hG'_norm.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hR'm_le hBinv'
    have h2 := mul_le_mul_of_nonneg_left hRm_le (by positivity : 0 ≤ (L_inv : ℝ) * ‖ν‖)
    have h3 :
        (L_inv : ℝ) * ‖ν‖ *
          (Lam' * ‖ν'‖ ^ 2 * ‖ν‖ * ‖TauCeti.W1p.gradient U‖) =
        ((L_inv : ℝ) * Lam' * ‖ν'‖ ^ 2 * ‖ν‖ ^ 2) *
          ‖TauCeti.W1p.gradient U‖ := by ring
    have h4 : B_inv' * (‖f‖ + (C_G + C_T) * (‖TauCeti.W1p.gradient U‖ + B_tan)) ≤
        B_inv' * (1 + C_G + C_T) * (‖f‖ + ‖TauCeti.W1p.gradient U‖ + B_tan) := by
      have ha : 0 ≤ B_inv' * (C_G + C_T) * ‖f‖ := by positivity
      have hb : 0 ≤ B_inv' * (‖TauCeti.W1p.gradient U‖ + B_tan) := by positivity
      linarith
    have h5 :
        ((L_inv : ℝ) * Lam' * ‖ν'‖ ^ 2 * ‖ν‖ ^ 2) * ‖TauCeti.W1p.gradient U‖ ≤
        ((L_inv : ℝ) * Lam' * ‖ν'‖ ^ 2 * ‖ν‖ ^ 2) *
          (‖f‖ + ‖TauCeti.W1p.gradient U‖ + B_tan) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg f, hB]) (by positivity)
    refine (add_le_add h1 h2).trans ?_
    linarith [h3, h4, h5]

/-- **Quantitative $W^{2,2}$ assembly from the PDE and tangential second-derivative bounds.**
Combines `exists_norm_le_hasWeakLineDerivOn_normal` with `exists_wkp_two_of_entry_weakLineDeriv`
to assemble `W ∈ W^{2,2}(Ω)` with `lowerOrder 1 W = U` and
`‖W‖ ≤ C * (‖f‖ + ‖U‖ + B_tan)`. -/
theorem exists_wkp_two_of_tangential_bounds {Ω : Opens Euclid3} {ν : Euclid3} (hν : ν ≠ 0)
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : TauCeti.PDE.UniformlyEllipticOn (Ω : Set Euclid3) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) Ω) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
        (U : TauCeti.W1p (volume : Measure Euclid3) Ω 2)
        (B_tan : ℝ), 0 ≤ B_tan →
        (∀ φ : 𝓓(Ω, ℝ), TauCeti.PDE.energyFormH1 a 0 0 U
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, f x * φ x) →
        (∀ y τ : Euclid3, ⟪τ, ν⟫_ℝ = 0 →
          ∃ G : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω),
            TauCeti.HasWeakLineDerivOn volume Ω
              (fun x ↦ ⟪TauCeti.W1p.gradient U x, y⟫_ℝ) G τ ∧
            ‖G‖ ≤ B_tan * ‖y‖ * ‖τ‖) →
        ∃ W : TauCeti.Wkp (volume : Measure Euclid3) Ω 2 2,
          TauCeti.Wkp.lowerOrder 1 W = U ∧
          ‖W‖ ≤ C * (‖f‖ + ‖U‖ + B_tan) := by
  obtain ⟨C_n, hCn, hnorm_rec⟩ := exists_norm_le_hasWeakLineDerivOn_normal hν ha hK
  let P : Euclid3 → Euclid3 := fun z ↦ z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν
  have hP : ∀ z, ⟪P z, ν⟫_ℝ = 0 :=
    fun z ↦ by simpa only [sub_zero] using TauCeti.real_inner_sub_div_norm_sq_smul_self_eq hν z 0
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.2 hν
  let C_entry : ℝ := ‖ν‖⁻¹ ^ 2 * C_n + 4
  refine ⟨1 + 9 * C_entry, by positivity, fun f U B_tan hB hU htan ↦ ?_⟩
  obtain ⟨G_νν, hG_νν_wd, hG_νν_norm⟩ := hnorm_rec f U B_tan hB hU htan
  have hG_νν_le : ‖G_νν‖ ≤ C_n * (‖f‖ + ‖U‖ + B_tan) :=
    hG_νν_norm.trans (mul_le_mul_of_nonneg_left
      (by linarith [TauCeti.W1p.norm_gradient_le U]) hCn)
  have h_coeff : ∀ z : Euclid3, ‖z‖ = 1 →
      |⟪z, ν⟫_ℝ / ‖ν‖ ^ 2| ≤ ‖ν‖⁻¹ := by
    intro z hz
    rw [abs_div, abs_of_nonneg (sq_nonneg ‖ν‖)]
    calc |⟪z, ν⟫_ℝ| / ‖ν‖ ^ 2 ≤ (‖z‖ * ‖ν‖) / ‖ν‖ ^ 2 := by
          gcongr; exact abs_real_inner_le_norm z ν
      _ = ‖ν‖⁻¹ := by rw [hz, one_mul]; field_simp [hν_pos.ne']
  have hentry : ∀ i j : Fin 3, ∃ G : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω),
      TauCeti.HasWeakLineDerivOn volume Ω
        (fun x ↦ ⟪TauCeti.W1p.gradient U x, EuclideanSpace.single j 1⟫_ℝ) G
        (EuclideanSpace.single i 1) ∧
      ‖G‖ ≤ C_entry * (‖f‖ + ‖U‖ + B_tan) := fun i j ↦ by
    let ei : Euclid3 := EuclideanSpace.single i 1
    let ej : Euclid3 := EuclideanSpace.single j 1
    have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
    have hej : ‖ej‖ = 1 := by simp [ej, PiLp.norm_single]
    let α : ℝ := ⟪ej, ν⟫_ℝ / ‖ν‖ ^ 2
    let β : ℝ := ⟪ei, ν⟫_ℝ / ‖ν‖ ^ 2
    have hα : |α| ≤ ‖ν‖⁻¹ := h_coeff ej hej
    have hβ : |β| ≤ ‖ν‖⁻¹ := h_coeff ei hei
    obtain ⟨G_tan1, hG_tan1_wd, hG_tan1_n⟩ := htan ν (P ej) (hP ej)
    have hG_swap : TauCeti.HasWeakLineDerivOn volume Ω
        (fun x ↦ ⟪TauCeti.W1p.gradient U x, P ej⟫_ℝ) G_tan1 ν :=
      TauCeti.W1p.hasWeakLineDerivOn_inner_gradient_comm hG_tan1_wd
    let G_jν : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω) := α • G_νν + G_tan1
    have hG_jν_wd : TauCeti.HasWeakLineDerivOn volume Ω
        (fun x ↦ ⟪TauCeti.W1p.gradient U x, ej⟫_ℝ) G_jν ν := by
      have h1 := ((hG_νν_wd.const_smul α).add hG_swap).congr_ae
        (Eventually.of_forall fun x ↦ by
          change α * ⟪TauCeti.W1p.gradient U x, ν⟫_ℝ +
            ⟪TauCeti.W1p.gradient U x, P ej⟫_ℝ = ⟪TauCeti.W1p.gradient U x, ej⟫_ℝ
          rw [← real_inner_smul_right, ← inner_add_right]
          simp [P, α])
      refine h1.congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_add (α • G_νν) G_tan1, Lp.coeFn_smul α G_νν] with x hadd hsm
      simp only [G_jν, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm ⊢
      rw [hadd, hsm]
    obtain ⟨G_tan2, hG_tan2_wd, hG_tan2_n⟩ := htan ej (P ei) (hP ei)
    let G_ij : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω) := β • G_jν + G_tan2
    have hG_ij_wd : TauCeti.HasWeakLineDerivOn volume Ω
        (fun x ↦ ⟪TauCeti.W1p.gradient U x, ej⟫_ℝ) G_ij ei := by
      have h2 := (hG_jν_wd.smul_direction β).add_direction hG_tan2_wd
      have hdir : β • ν + P ei = ei := by simp [P, β]
      rw [hdir] at h2
      refine h2.congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_add (β • G_jν) G_tan2, Lp.coeFn_smul β G_jν] with x hadd hsm
      simp only [G_ij, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm ⊢
      rw [hadd, hsm]
    have hPej : ‖P ej‖ ≤ 2 := by simpa [hej] using norm_proj_le_two_mul hν ej
    have hPei : ‖P ei‖ ≤ 2 := by simpa [hei] using norm_proj_le_two_mul hν ei
    have hG_tan1_le : ‖G_tan1‖ ≤ 2 * ‖ν‖ * B_tan := by
      calc ‖G_tan1‖ ≤ B_tan * ‖ν‖ * ‖P ej‖ := hG_tan1_n
        _ ≤ B_tan * ‖ν‖ * 2 := by gcongr
        _ = 2 * ‖ν‖ * B_tan := by ring
    have hG_tan2_le : ‖G_tan2‖ ≤ 2 * B_tan := by
      calc ‖G_tan2‖ ≤ B_tan * ‖ej‖ * ‖P ei‖ := hG_tan2_n
        _ ≤ B_tan * 1 * 2 := by rw [hej]; gcongr
        _ = 2 * B_tan := by ring
    have hG_jν_norm : ‖G_jν‖ ≤ ‖ν‖⁻¹ * ‖G_νν‖ + 2 * ‖ν‖ * B_tan := by
      calc ‖G_jν‖ ≤ ‖α • G_νν‖ + ‖G_tan1‖ := norm_add_le _ _
        _ = |α| * ‖G_νν‖ + ‖G_tan1‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖ν‖⁻¹ * ‖G_νν‖ + 2 * ‖ν‖ * B_tan :=
            add_le_add (mul_le_mul_of_nonneg_right hα (norm_nonneg _)) hG_tan1_le
    have hG_ij_norm : ‖G_ij‖ ≤ ‖ν‖⁻¹ ^ 2 * ‖G_νν‖ + 4 * B_tan := by
      calc ‖G_ij‖ ≤ ‖β • G_jν‖ + ‖G_tan2‖ := norm_add_le _ _
        _ = |β| * ‖G_jν‖ + ‖G_tan2‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖ν‖⁻¹ * (‖ν‖⁻¹ * ‖G_νν‖ + 2 * ‖ν‖ * B_tan) + 2 * B_tan :=
            add_le_add (mul_le_mul hβ hG_jν_norm (norm_nonneg _) (by positivity)) hG_tan2_le
        _ = ‖ν‖⁻¹ ^ 2 * ‖G_νν‖ + 4 * B_tan := by field_simp [hν_pos.ne']; ring
    refine ⟨G_ij, hG_ij_wd, hG_ij_norm.trans ?_⟩
    have h1 := mul_le_mul_of_nonneg_left hG_νν_le (sq_nonneg (‖ν‖⁻¹))
    have h2 : 4 * B_tan ≤ 4 * (‖f‖ + ‖U‖ + B_tan) := by
      linarith [norm_nonneg f, norm_nonneg U]
    have h3 :
        ‖ν‖⁻¹ ^ 2 * (C_n * (‖f‖ + ‖U‖ + B_tan)) + 4 * (‖f‖ + ‖U‖ + B_tan) =
        C_entry * (‖f‖ + ‖U‖ + B_tan) := by simp [C_entry]; ring
    linarith
  choose G hG_wd hG_norm using hentry
  obtain ⟨W, hW_lo, -, hW_norm⟩ := exists_wkp_two_of_entry_weakLineDeriv U G hG_wd
  refine ⟨W, hW_lo, hW_norm.trans ?_⟩
  have hsum :
      ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖ ≤
        9 * (C_entry * (‖f‖ + ‖U‖ + B_tan)) := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ‖G i j‖
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (C_entry * (‖f‖ + ‖U‖ + B_tan)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hG_norm i j
      _ = 9 * (C_entry * (‖f‖ + ‖U‖ + B_tan)) := by simp; ring
  have hU_le : ‖U‖ ≤ ‖f‖ + ‖U‖ + B_tan := by linarith [norm_nonneg f, hB]
  linarith

end NormalRecovery

section LocalizedForcingBound

private lemma norm_eq_of_ae_eq_indicator {Ω H : Opens Euclid3} (hΩH : Ω ≤ H)
    {F : Euclid3 → ℝ} (hF : MemLp F 2 (volume.restrict Ω))
    {g : Lp ℝ 2 (volume.restrict H)}
    (hg : ∀ᵐ x ∂volume.restrict H, g x = (Ω : Set Euclid3).indicator F x) :
    ‖g‖ = ‖hF.toLp F‖ := by
  have hΩm : MeasurableSet (Ω : Set Euclid3) := Ω.isOpen.measurableSet
  have hsub : (Ω : Set Euclid3) ⊆ (H : Set Euclid3) := SetLike.coe_subset_coe.mpr hΩH
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  calc eLpNorm g 2 (volume.restrict H)
      = eLpNorm ((Ω : Set Euclid3).indicator F) 2 (volume.restrict H) :=
        eLpNorm_congr_ae hg
    _ = eLpNorm F 2 ((volume.restrict H).restrict Ω) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet
    _ = eLpNorm F 2 (volume.restrict Ω) := by
        rw [Measure.restrict_restrict hΩm, inter_eq_left.2 hsub]
    _ = eLpNorm (hF.toLp F) 2 (volume.restrict Ω) :=
        (eLpNorm_congr_ae hF.coeFn_toLp).symm

/-- **Uniform $L^2$ norm bound for the localized forcing.** For a bounded Lipschitz coefficient
field `a` on `ℝ³` and a smooth compactly supported cutoff `ψ`, there exists `C ≥ 0`
independent of `(f, u)` with `‖localizedForcing a ψ f u‖_{L²(Ω)} ≤ C * (‖f‖ + ‖u‖)`
(and hence the same bound holds for its extension by zero to any open `H ≥ Ω`). -/
theorem exists_norm_localizedForcing_le {Ω H : Opens Euclid3} (hΩH : Ω ≤ H)
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {M : ℝ} {K : ℝ≥0}
    (hM : ∀ x, ‖TauCeti.PDE.matrixBilinearForm (a x)‖ ≤ M)
    (hK : LipschitzWith K fun x ↦ TauCeti.PDE.matrixBilinearForm (a x))
    {ψ : Euclid3 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω)) (u : TauCeti.W1p volume Ω 2)
        (g : Lp ℝ 2 ((volume : Measure Euclid3).restrict H)),
        (∀ᵐ x ∂(volume : Measure Euclid3).restrict H,
          g x = (Ω : Set Euclid3).indicator (TauCeti.PDE.localizedForcing a ψ f u) x) →
        ‖g‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨N, hN, hψN, hgradN⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  obtain ⟨Cdiv, hCdiv⟩ := TauCeti.PDE.exists_norm_divMatrixGradient_le hK hψ hψc
  have hM0 : 0 ≤ M := (norm_nonneg (TauCeti.PDE.matrixBilinearForm (a 0))).trans (hM 0)
  have hCdiv0 : 0 ≤ Cdiv := (norm_nonneg _).trans (hCdiv 0)
  let C_tot : ℝ := max N (2 * M * N + Cdiv)
  refine ⟨C_tot, by positivity, fun f u g hg ↦ ?_⟩
  have hloc := TauCeti.PDE.memLp_localizedForcing hK hψ hψc f u
  rw [norm_eq_of_ae_eq_indicator hΩH hloc hg]
  have hB : ∀ x (η ξ : Euclid3),
      ‖TauCeti.PDE.matrixBilinearForm (a x) η ξ‖ ≤ M * ‖η‖ * ‖ξ‖ :=
    fun x η ξ ↦ ((TauCeti.PDE.matrixBilinearForm (a x)).le_opNorm₂ η ξ).trans
      (by gcongr; exact hM x)
  have hbound : ∀ᵐ x ∂volume.restrict Ω,
      ‖hloc.toLp (TauCeti.PDE.localizedForcing a ψ f u) x‖ ≤
        N * ‖f x‖ + (2 * M * N) * ‖TauCeti.W1p.gradient u x‖ +
          Cdiv * ‖TauCeti.W1p.value u x‖ := by
    filter_upwards [hloc.coeFn_toLp] with x hx
    rw [hx, TauCeti.PDE.localizedForcing_def]
    have h1 : ‖ψ x * f x‖ ≤ N * ‖f x‖ := by
      rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hψN x) (norm_nonneg _)
    have h2 : ‖TauCeti.PDE.matrixBilinearForm (a x) (TauCeti.W1p.gradient u x) (∇ ψ x)‖ ≤
        M * N * ‖TauCeti.W1p.gradient u x‖ := by
      calc ‖TauCeti.PDE.matrixBilinearForm (a x) (TauCeti.W1p.gradient u x) (∇ ψ x)‖
          ≤ M * ‖TauCeti.W1p.gradient u x‖ * ‖∇ ψ x‖ := hB x _ _
        _ ≤ M * ‖TauCeti.W1p.gradient u x‖ * N := by gcongr; exact hgradN x
        _ = M * N * ‖TauCeti.W1p.gradient u x‖ := by ring
    have h3 : ‖TauCeti.PDE.matrixBilinearForm (a x) (∇ ψ x) (TauCeti.W1p.gradient u x)‖ ≤
        M * N * ‖TauCeti.W1p.gradient u x‖ := by
      calc ‖TauCeti.PDE.matrixBilinearForm (a x) (∇ ψ x) (TauCeti.W1p.gradient u x)‖
          ≤ M * ‖∇ ψ x‖ * ‖TauCeti.W1p.gradient u x‖ := hB x _ _
        _ ≤ M * N * ‖TauCeti.W1p.gradient u x‖ := by gcongr; exact hgradN x
    have h4 : ‖TauCeti.W1p.value u x * TauCeti.PDE.divMatrixGradient a ψ x‖ ≤
        Cdiv * ‖TauCeti.W1p.value u x‖ := by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCdiv x) (norm_nonneg _)
    have htri1 := norm_sub_le
      (ψ x * f x - TauCeti.PDE.matrixBilinearForm (a x) (TauCeti.W1p.gradient u x) (∇ ψ x) -
        TauCeti.PDE.matrixBilinearForm (a x) (∇ ψ x) (TauCeti.W1p.gradient u x))
      (TauCeti.W1p.value u x * TauCeti.PDE.divMatrixGradient a ψ x)
    have htri2 := norm_sub_le
      (ψ x * f x - TauCeti.PDE.matrixBilinearForm (a x) (TauCeti.W1p.gradient u x) (∇ ψ x))
      (TauCeti.PDE.matrixBilinearForm (a x) (∇ ψ x) (TauCeti.W1p.gradient u x))
    have htri3 := norm_sub_le
      (ψ x * f x) (TauCeti.PDE.matrixBilinearForm (a x) (TauCeti.W1p.gradient u x) (∇ ψ x))
    linarith
  have hm1 : MemLp (fun x ↦ N * ‖f x‖) 2 ((volume : Measure Euclid3).restrict Ω) :=
    (Lp.memLp f).norm.const_mul N
  have hm2 : MemLp (fun x ↦ (2 * M * N) * ‖TauCeti.W1p.gradient u x‖) 2
      ((volume : Measure Euclid3).restrict Ω) :=
    (Lp.memLp (TauCeti.W1p.gradient u)).norm.const_mul (2 * M * N)
  have hm3 : MemLp (fun x ↦ Cdiv * ‖TauCeti.W1p.value u x‖) 2
      ((volume : Measure Euclid3).restrict Ω) :=
    (Lp.memLp (TauCeti.W1p.value u)).norm.const_mul Cdiv
  have hsum_lp : MemLp (fun x ↦ N * ‖f x‖ + (2 * M * N) * ‖TauCeti.W1p.gradient u x‖ +
      Cdiv * ‖TauCeti.W1p.value u x‖) 2 ((volume : Measure Euclid3).restrict Ω) :=
    (hm1.add hm2).add hm3
  have hle_sum : ‖hloc.toLp _‖ ≤ ‖hsum_lp.toLp _‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [hbound, hsum_lp.coeFn_toLp] with x hx1 hx2
    rw [hx2]
    exact hx1.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have hsplit : hsum_lp.toLp _ = hm1.toLp _ + hm2.toLp _ + hm3.toLp _ := by
    apply Lp.ext
    filter_upwards [hsum_lp.coeFn_toLp, Lp.coeFn_add (hm1.toLp _ + hm2.toLp _) (hm3.toLp _),
      Lp.coeFn_add (hm1.toLp _) (hm2.toLp _), hm1.coeFn_toLp, hm2.coeFn_toLp, hm3.coeFn_toLp]
      with x h0 ha1 ha2 h1 h2 h3
    simp only [Pi.add_apply] at ha1 ha2
    rw [h0, ha1, ha2, h1, h2, h3]
  have hnorm_scale : ∀ {E : Type} [NormedAddCommGroup E] (c : ℝ) (hc : 0 ≤ c)
      (v : Lp E 2 ((volume : Measure Euclid3).restrict Ω)),
      ‖((Lp.memLp v).norm.const_mul c).toLp _‖ ≤ c * ‖v‖ := fun c hc v ↦ by
    have hm := (Lp.memLp v).norm.const_mul c
    have hae : ∀ᵐ x ∂(volume : Measure Euclid3).restrict Ω,
        ‖hm.toLp _ x‖ ≤ c * ‖v x‖ := by
      filter_upwards [hm.coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hlp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2
    rw [Lp.norm_def, Lp.norm_def]
    calc (eLpNorm (hm.toLp _) 2 ((volume : Measure Euclid3).restrict Ω)).toReal
        ≤ (ENNReal.ofReal c * eLpNorm v 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) hlp
      _ = c * (eLpNorm v 2 (volume.restrict Ω)).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  have h1 := hnorm_scale N hN f
  have h2 := hnorm_scale (2 * M * N) (by positivity) (TauCeti.W1p.gradient u)
  have h3 := hnorm_scale Cdiv hCdiv0 (TauCeti.W1p.value u)
  have htri : ‖hsum_lp.toLp _‖ ≤ ‖hm1.toLp _‖ + ‖hm2.toLp _‖ + ‖hm3.toLp _‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hgu := TauCeti.W1p.norm_gradient_le u
  have hvu := TauCeti.W1p.norm_value_le u
  have hC1 : N * ‖f‖ ≤ C_tot * ‖f‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)
  have h2u : (2 * M * N) * ‖TauCeti.W1p.gradient u‖ ≤ (2 * M * N) * ‖u‖ :=
    mul_le_mul_of_nonneg_left hgu (by positivity)
  have h3u : Cdiv * ‖TauCeti.W1p.value u‖ ≤ Cdiv * ‖u‖ :=
    mul_le_mul_of_nonneg_left hvu hCdiv0
  have hC2 : (2 * M * N + Cdiv) * ‖u‖ ≤ C_tot * ‖u‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)
  linarith

end LocalizedForcingBound

section GlobalAndLocalShifts

private lemma norm_w1p_le_of_ae_indicator_smul {Ω H : Opens Euclid3} (hΩH : Ω ≤ H)
    {ψ : Euclid3 → ℝ} {N : ℝ} (hN : 0 ≤ N)
    (hψN : ∀ x ∈ (Ω : Set Euclid3), |ψ x| ≤ N)
    (hgradN : ∀ x ∈ (Ω : Set Euclid3), ‖∇ ψ x‖ ≤ N)
    (u : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume H 2)
    (hwv : ∀ᵐ x ∂volume.restrict H,
      TauCeti.W1p.value w x =
        (Ω : Set Euclid3).indicator (fun y ↦ ψ y * TauCeti.W1p.value u y) x)
    (hwg : ∀ᵐ x ∂volume.restrict H,
      TauCeti.W1p.gradient w x = (Ω : Set Euclid3).indicator
        (fun y ↦ ψ y • TauCeti.W1p.gradient u y + TauCeti.W1p.value u y • ∇ ψ y) x) :
    ‖w‖ ≤ 3 * N * ‖u‖ := by
  have hΩm : MeasurableSet (Ω : Set Euclid3) := Ω.isOpen.measurableSet
  have hsub : (Ω : Set Euclid3) ⊆ (H : Set Euclid3) := SetLike.coe_subset_coe.mpr hΩH
  have hval_le : ‖TauCeti.W1p.value w‖ ≤ N * ‖u‖ := by
    have h1 : eLpNorm (TauCeti.W1p.value w) 2 (volume.restrict H) ≤
        ENNReal.ofReal N * eLpNorm (TauCeti.W1p.value u) 2 (volume.restrict Ω) := by
      rw [eLpNorm_congr_ae hwv, eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet,
        Measure.restrict_restrict hΩm, inter_eq_left.2 hsub]
      have hmeas : AEStronglyMeasurable (fun y ↦ ψ y * TauCeti.W1p.value u y)
          (volume.restrict Ω) := by
        have h := (Lp.aestronglyMeasurable (TauCeti.W1p.value w)).restrict (s := (Ω : Set Euclid3))
        rw [Measure.restrict_restrict hΩm, inter_eq_left.2 hsub] at h
        refine h.congr ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hwv, ae_restrict_mem hΩm]
          with x hx hxΩ
        rw [hx, indicator_of_mem hxΩ]
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas ?_ 2
      filter_upwards [ae_restrict_mem hΩm] with x hxΩ
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hψN x hxΩ) (norm_nonneg _)
    rw [Lp.norm_def]
    calc (eLpNorm (TauCeti.W1p.value w) 2 (volume.restrict H)).toReal
        ≤ (ENNReal.ofReal N * eLpNorm (TauCeti.W1p.value u) 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) h1
      _ = N * ‖TauCeti.W1p.value u‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN, Lp.norm_def]
      _ ≤ N * ‖u‖ := mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) hN
  have hgrad_le : ‖TauCeti.W1p.gradient w‖ ≤ 2 * N * ‖u‖ := by
    have hmeas : AEStronglyMeasurable
        (fun y ↦ ψ y • TauCeti.W1p.gradient u y + TauCeti.W1p.value u y • ∇ ψ y)
        (volume.restrict Ω) := by
      have h := (Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)).restrict
        (s := (Ω : Set Euclid3))
      rw [Measure.restrict_restrict hΩm, inter_eq_left.2 hsub] at h
      refine h.congr ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hwg, ae_restrict_mem hΩm]
        with x hx hxΩ
      rw [hx, indicator_of_mem hxΩ]
    have hmaj :
        MemLp (fun y ↦ N * ‖TauCeti.W1p.gradient u y‖ + N * ‖TauCeti.W1p.value u y‖) 2
          (volume.restrict Ω) :=
      ((Lp.memLp (TauCeti.W1p.gradient u)).norm.const_mul N).add
        ((Lp.memLp (TauCeti.W1p.value u)).norm.const_mul N)
    have h1 : eLpNorm (TauCeti.W1p.gradient w) 2 (volume.restrict H) ≤
        eLpNorm (fun y ↦ N * ‖TauCeti.W1p.gradient u y‖ + N * ‖TauCeti.W1p.value u y‖) 2
          (volume.restrict Ω) := by
      rw [eLpNorm_congr_ae hwg, eLpNorm_indicator_eq_eLpNorm_restrict hΩm.nullMeasurableSet,
        Measure.restrict_restrict hΩm, inter_eq_left.2 hsub]
      refine eLpNorm_mono_ae hmeas ?_
      filter_upwards [ae_restrict_mem hΩm] with x hxΩ
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc ‖ψ x • TauCeti.W1p.gradient u x + TauCeti.W1p.value u x • ∇ ψ x‖
          ≤ ‖ψ x • TauCeti.W1p.gradient u x‖ + ‖TauCeti.W1p.value u x • ∇ ψ x‖ :=
            norm_add_le _ _
        _ = |ψ x| * ‖TauCeti.W1p.gradient u x‖ +
              ‖TauCeti.W1p.value u x‖ * ‖∇ ψ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ N * ‖TauCeti.W1p.gradient u x‖ + ‖TauCeti.W1p.value u x‖ * N :=
            add_le_add (mul_le_mul_of_nonneg_right (hψN x hxΩ) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hgradN x hxΩ) (norm_nonneg _))
        _ = N * ‖TauCeti.W1p.gradient u x‖ + N * ‖TauCeti.W1p.value u x‖ := by ring
    have htri :
        eLpNorm (fun y ↦ N * ‖TauCeti.W1p.gradient u y‖ + N * ‖TauCeti.W1p.value u y‖) 2
          (volume.restrict Ω) ≤
        eLpNorm (fun y ↦ N * ‖TauCeti.W1p.gradient u y‖) 2 (volume.restrict Ω) +
          eLpNorm (fun y ↦ N * ‖TauCeti.W1p.value u y‖) 2 (volume.restrict Ω) :=
      eLpNorm_add_le one_le_two
    have ha : eLpNorm (fun y ↦ N * ‖TauCeti.W1p.gradient u y‖) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal N * eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict Ω) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((Lp.memLp (TauCeti.W1p.gradient u)).norm.const_mul N).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]) 2
    have hb : eLpNorm (fun y ↦ N * ‖TauCeti.W1p.value u y‖) 2 (volume.restrict Ω) ≤
        ENNReal.ofReal N * eLpNorm (TauCeti.W1p.value u) 2 (volume.restrict Ω) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((Lp.memLp (TauCeti.W1p.value u)).norm.const_mul N).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]) 2
    rw [Lp.norm_def]
    calc (eLpNorm (TauCeti.W1p.gradient w) 2 (volume.restrict H)).toReal
        ≤ (ENNReal.ofReal N * eLpNorm (TauCeti.W1p.gradient u) 2 (volume.restrict Ω) +
            ENNReal.ofReal N * eLpNorm (TauCeti.W1p.value u) 2 (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _),
               ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)⟩)
            ((h1.trans htri).trans (add_le_add ha hb))
      _ = N * ‖TauCeti.W1p.gradient u‖ + N * ‖TauCeti.W1p.value u‖ := by
          rw [ENNReal.toReal_add
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)),
            ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hN,
            Lp.norm_def, Lp.norm_def]
      _ ≤ N * ‖u‖ + N * ‖u‖ := add_le_add
          (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le u) hN)
          (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le u) hN)
      _ = 2 * N * ‖u‖ := by ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w]
  nlinarith [norm_nonneg (TauCeti.W1p.value w), norm_nonneg (TauCeti.W1p.gradient w),
    norm_nonneg u]

private lemma energyFormH1_restrictL_eq_of_eqOn {Ω U : Opens Euclid3} (hUΩ : U ≤ Ω)
    {a a' : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (haa' : ∀ x ∈ (U : Set Euclid3), a' x = a x)
    {f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω)}
    {fU : Lp ℝ 2 ((volume : Measure Euclid3).restrict U)}
    (hfU : fU =ᵐ[(volume : Measure Euclid3).restrict U] f)
    {u : TauCeti.W1p (volume : Measure Euclid3) Ω 2}
    (hu : ∀ v : TauCeti.W1p0 (volume : Measure Euclid3) Ω 2,
      TauCeti.PDE.energyFormH1 a 0 0 u (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2) =
        ∫ x in Ω, f x *
          TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2) x)
    (v : TauCeti.W1p0 (volume : Measure Euclid3) U 2) :
    TauCeti.PDE.energyFormH1 a' 0 0 (TauCeti.W1p.restrictL hUΩ u)
        (v : TauCeti.W1p (volume : Measure Euclid3) U 2) =
      ∫ x in U, fU x *
        TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) U 2) x := by
  have h1 := TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral a'
    (TauCeti.W1p.restrictL hUΩ u) (v : TauCeti.W1p (volume : Measure Euclid3) U 2)
  have h2 := TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral a
    (TauCeti.W1p.restrictL hUΩ u) (v : TauCeti.W1p (volume : Measure Euclid3) U 2)
  have h3 := TauCeti.PDE.energyFormH1_restrictL_eq_setIntegral hUΩ hu v
  have hcongr :
      (∫ x in U,
        TauCeti.PDE.matrixBilinearForm (a' x)
          (TauCeti.W1p.gradient (v : TauCeti.W1p (volume : Measure Euclid3) U 2) x)
          (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hUΩ u) x)) =
      ∫ x in U,
        TauCeti.PDE.matrixBilinearForm (a x)
          (TauCeti.W1p.gradient (v : TauCeti.W1p (volume : Measure Euclid3) U 2) x)
          (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hUΩ u) x) :=
    setIntegral_congr_fun U.isOpen.measurableSet fun x hx ↦ by rw [haa' x hx]
  have h4 :
      (∫ x in U, f x *
          TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) U 2) x) =
      ∫ x in U, fU x *
        TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) U 2) x := by
    refine integral_congr_ae ?_
    filter_upwards [hfU] with x hx
    rw [hx]
  exact h1.trans (hcongr.trans (h2.symm.trans (h3.trans h4)))

/-- **Quantitative local interior $H^2$ shift.** On open `Ω ⊆ ℝ³` with uniformly elliptic
locally Lipschitz principal coefficient `a` and compactly contained open `V`
(`closure V ⊆ Ω`), there exists `C ≥ 0` independent of `(f, u)` such that every weak solution
`u ∈ H¹(Ω)` of `-div(a ∇u) = f` restricts to `W ∈ W^{2,2}(V)` with
`‖W‖ ≤ C * (‖f‖ + ‖u‖)`. -/
theorem exists_interior_wkp_two_shift {Ω V : Opens Euclid3}
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ}
    (ha : TauCeti.PDE.UniformlyEllipticOn (Ω : Set Euclid3) a lam Lam)
    (hK : LocallyLipschitzOn (Ω : Set Euclid3) fun x ↦ TauCeti.PDE.matrixBilinearForm (a x))
    (hV : IsCompact (closure (V : Set Euclid3)))
    (hVΩ : closure (V : Set Euclid3) ⊆ (Ω : Set Euclid3)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
        (u : TauCeti.W1p (volume : Measure Euclid3) Ω 2),
        (∀ v : TauCeti.W1p0 (volume : Measure Euclid3) Ω 2,
          TauCeti.PDE.energyFormH1 a 0 0 u
              (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2) =
            ∫ x in Ω, f x *
              TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2) x) →
        ∃ W : TauCeti.Wkp (volume : Measure Euclid3) V 2 2,
          TauCeti.Wkp.lowerOrder 1 W =
            TauCeti.W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u ∧
          ‖W‖ ≤ C * (‖f‖ + ‖u‖) := by
  choose a' K' U hVU hUΩ ha' hK' haa' using ha.exists_lipschitzWith_eqOn hK hV hVΩ
  have hM' : ∀ x : Euclid3, ‖TauCeti.PDE.matrixBilinearForm (a' x)‖ ≤ Lam :=
    fun x ↦ ha'.opNorm_matrixBilinearForm_le (mem_univ x)
  choose ψ N hψ _ hψ1 hψc hψs hN hψN hgradN using
    hV.exists_contDiff_cutoff_with_bounds U.isOpen hVU
  choose C_loc hCloc hloc_bd using
    exists_norm_localizedForcing_le (le_top : U ≤ ⊤) hM' hK' hψ hψc
  have hlam : 0 < lam := ha'.pos
  have hLam : 0 ≤ Lam := ha'.upper_nonneg
  let e₀ : Euclid3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he₀ : e₀ ≠ 0 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero 0
  have hmaps_univ : ∀ τ : Euclid3, ⟪τ, e₀⟫_ℝ = 0 → ∀ t : ℝ,
      MapsTo (· + t • τ) ((⊤ : Opens Euclid3) : Set Euclid3) ⊤ :=
    fun _ _ _ ↦ mapsTo_univ _ _
  let C_top : ℝ := 1 + 225 * (1 + Lam / lam) * ((1 + (K' : ℝ)) / lam)
  have hCtop : 0 ≤ C_top := by positivity
  let C_tot : ℝ := C_top * (C_loc + 3 * N)
  refine ⟨C_tot, by positivity, fun f u hu ↦ ?_⟩
  have hle_m : (volume : Measure Euclid3).restrict (U : Set Euclid3) ≤
      (volume : Measure Euclid3).restrict (Ω : Set Euclid3) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hUΩ) le_rfl
  have hfU_lp : MemLp f 2 ((volume : Measure Euclid3).restrict U) :=
    (Lp.memLp f).mono_measure hle_m
  let fU : Lp ℝ 2 ((volume : Measure Euclid3).restrict U) := hfU_lp.toLp f
  have hfU_norm : ‖fU‖ ≤ ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfU_lp.coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hle_m)
  let uU : TauCeti.W1p (volume : Measure Euclid3) U 2 := TauCeti.W1p.restrictL hUΩ u
  have huU_norm : ‖uU‖ ≤ ‖u‖ := TauCeti.W1p.norm_restrictL_le hUΩ u
  have huU_eq : ∀ v : TauCeti.W1p0 (volume : Measure Euclid3) U 2,
      TauCeti.PDE.energyFormH1 a' 0 0 uU
          (v : TauCeti.W1p (volume : Measure Euclid3) U 2) =
        ∫ x in U, fU x *
          TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) U 2) x :=
    energyFormH1_restrictL_eq_of_eqOn hUΩ (fun x hx ↦ haa' hx) hfU_lp.coeFn_toLp hu
  obtain ⟨w, g, hw, hg_ae, hwv_ae, hwg_ae⟩ :=
    TauCeti.PDE.exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul
      hM' hK' huU_eq hψ hψc hψs
  have hg_ae' :
      ∀ᵐ x ∂(volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3),
      g x = (U : Set Euclid3).indicator (TauCeti.PDE.localizedForcing a' ψ fU uU) x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hg_ae
  have hwv_ae' :
      ∀ᵐ x ∂(volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3),
      TauCeti.W1p.value (w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) x =
        (U : Set Euclid3).indicator (fun y ↦ ψ y * TauCeti.W1p.value uU y) x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hwv_ae
  have hwg_ae' :
      ∀ᵐ x ∂(volume : Measure Euclid3).restrict ((⊤ : Opens Euclid3) : Set Euclid3),
      TauCeti.W1p.gradient (w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) x =
        (U : Set Euclid3).indicator
          (fun y ↦
            ψ y • TauCeti.W1p.gradient uU y + TauCeti.W1p.value uU y • ∇ ψ y) x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hwg_ae
  have hg_norm : ‖g‖ ≤ C_loc * (‖f‖ + ‖u‖) :=
    (hloc_bd fU uU g hg_ae').trans
      (mul_le_mul_of_nonneg_left (add_le_add hfU_norm huU_norm) hCloc)
  have hw_norm : ‖(w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)‖ ≤ 3 * N * ‖u‖ :=
    (norm_w1p_le_of_ae_indicator_smul le_top hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) uU
      (w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) hwv_ae' hwg_ae').trans
      (mul_le_mul_of_nonneg_left huU_norm (by positivity))
  obtain ⟨W_top, hW_top_lo, hW_top_norm_raw⟩ :=
    ha'.exists_lowerOrder_eq_and_norm_le_of_mapsTo he₀ hmaps_univ hK'.lipschitzOnWith hw
  have hW_top_norm : ‖W_top‖ ≤
      C_top * (‖g‖ + ‖(w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)‖) := by
    set nw : ℝ := ‖(w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)‖
    have hcoeff : (Fintype.card (Fin 3) : ℝ) ^ 2 * (Fintype.card (Fin 3) + 2) ^ 2 = 225 := by
      norm_num
    rw [hcoeff] at hW_top_norm_raw
    have hng : 0 ≤ ‖g‖ := norm_nonneg g
    have hnw : 0 ≤ nw := norm_nonneg _
    have hA : 0 ≤ 225 * (1 + Lam / lam) / lam := by positivity
    have h1 : nw ≤ 1 * (‖g‖ + nw) := by linarith
    have h2 : (‖g‖ + (K' : ℝ) * nw) / lam ≤ ((1 + (K' : ℝ)) / lam) * (‖g‖ + nw) := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hlam.le
      nlinarith [K'.coe_nonneg]
    have h3 : 225 * (1 + Lam / lam) * ((‖g‖ + (K' : ℝ) * nw) / lam) ≤
        225 * (1 + Lam / lam) * (((1 + (K' : ℝ)) / lam) * (‖g‖ + nw)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    exact hW_top_norm_raw.trans (by
      calc nw + 225 * (1 + Lam / lam) * ((‖g‖ + (K' : ℝ) * nw) / lam)
          ≤ 1 * (‖g‖ + nw) + 225 * (1 + Lam / lam) * (((1 + (K' : ℝ)) / lam) * (‖g‖ + nw)) :=
            add_le_add h1 h3
        _ = C_top * (‖g‖ + nw) := by simp only [C_top]; ring)
  let W : TauCeti.Wkp (volume : Measure Euclid3) V 2 2 :=
    TauCeti.Wkp.restrictL (le_top : V ≤ ⊤) 2 W_top
  have hW_lo : TauCeti.Wkp.lowerOrder 1 W =
      TauCeti.W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have hVU' : (V : Set Euclid3) ⊆ (U : Set Euclid3) := subset_closure.trans hVU
    filter_upwards [
      show TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 W) =ᵐ[volume.restrict V]
          TauCeti.Wkp.value 2 W from by
        rw [TauCeti.Wkp.value_lowerOrder_one],
      TauCeti.Wkp.value_restrictL_ae (le_top : V ≤ ⊤) 2 W_top,
      ae_restrict_of_ae_restrict_of_subset (subset_univ (V : Set Euclid3)) hwv_ae',
      ae_restrict_of_ae_restrict_of_subset hVU' (TauCeti.W1p.value_restrictL_ae hUΩ u),
      TauCeti.W1p.value_restrictL_ae (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u,
      ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 h3 h4 h5 hxV
    have hψx : ψ x = 1 := interior_subset (hψ1 (subset_closure hxV))
    have hwval : TauCeti.Wkp.value 2 W_top x =
        TauCeti.W1p.value (w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2) x := by
      rw [← TauCeti.Wkp.value_lowerOrder_one W_top, hW_top_lo]
    rw [h1, h2, hwval, h3, indicator_of_mem (hVU' hxV), hψx, one_mul, h4, h5]
  refine ⟨W, hW_lo, (TauCeti.Wkp.norm_restrictL_le (le_top : V ≤ ⊤) 2 W_top).trans ?_⟩
  refine hW_top_norm.trans ?_
  have hinner : ‖g‖ + ‖(w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)‖ ≤
      (C_loc + 3 * N) * (‖f‖ + ‖u‖) := by
    have h3N : 3 * N * ‖u‖ ≤ 3 * N * (‖f‖ + ‖u‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg f]) (by positivity)
    linarith
  calc C_top * (‖g‖ + ‖(w : TauCeti.W1p (volume : Measure Euclid3) ⊤ 2)‖)
      ≤ C_top * ((C_loc + 3 * N) * (‖f‖ + ‖u‖)) := mul_le_mul_of_nonneg_left hinner hCtop
    _ = C_tot * (‖f‖ + ‖u‖) := by ring

private lemma lowerOrder_restrictL_eq_of_ae_indicator_one {Ω Ω₁ H D : Opens Euclid3}
    (hΩ₁ : Ω₁ ≤ Ω) (hDΩ : D ≤ Ω)
    (hDΩ₁ : (D : Set Euclid3) ⊆ (Ω₁ : Set Euclid3)) (hDH : D ≤ H)
    {ψ : Euclid3 → ℝ} (hψ1 : ∀ x ∈ (D : Set Euclid3), ψ x = 1)
    {u : TauCeti.W1p (volume : Measure Euclid3) Ω 2}
    {w : TauCeti.W1p (volume : Measure Euclid3) H 2}
    {W_H : TauCeti.Wkp (volume : Measure Euclid3) H 2 2}
    (hWH_lo : TauCeti.Wkp.lowerOrder 1 W_H = w)
    (hwv_ae : ∀ᵐ x ∂(volume : Measure Euclid3).restrict H,
      TauCeti.W1p.value w x =
        (Ω₁ : Set Euclid3).indicator
          (fun y ↦ ψ y * TauCeti.W1p.value (TauCeti.W1p.restrictL hΩ₁ u) y) x) :
    TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.restrictL hDH 2 W_H) =
      TauCeti.W1p.restrictL hDΩ u := by
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  have hlo_val : TauCeti.W1p.value
      (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.restrictL hDH 2 W_H)) =
      TauCeti.Wkp.value 2 (TauCeti.Wkp.restrictL hDH 2 W_H) :=
    TauCeti.Wkp.value_lowerOrder_one _
  have hWH_val : TauCeti.Wkp.value 2 W_H = TauCeti.W1p.value w := by
    rw [← TauCeti.Wkp.value_lowerOrder_one W_H, hWH_lo]
  filter_upwards [
    TauCeti.Wkp.value_restrictL_ae hDH 2 W_H,
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hDH) hwv_ae,
    ae_restrict_of_ae_restrict_of_subset hDΩ₁ (TauCeti.W1p.value_restrictL_ae hΩ₁ u),
    TauCeti.W1p.value_restrictL_ae hDΩ u,
    ae_restrict_mem D.isOpen.measurableSet] with x h2 h3 h4 h5 hx
  rw [hlo_val, h2, hWH_val, h3, indicator_of_mem (hDΩ₁ hx), hψ1 x hx, one_mul, h4, h5]

private lemma norm_wkp_le_of_halfSpace_bound {lam Lam : ℝ} {K : ℝ≥0}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) {ng nw nwkp : ℝ} (hng : 0 ≤ ng) (hnw : 0 ≤ nw)
    (hraw : nwkp ≤ nw + (Fintype.card (Fin 3) : ℝ) ^ 2 * (Fintype.card (Fin 3) + 2) ^ 2 *
      (1 + Lam / lam) * ((ng + (K : ℝ) * nw) / lam)) :
    nwkp ≤ (1 + 225 * (1 + Lam / lam) * ((1 + (K : ℝ)) / lam)) * (ng + nw) := by
  have hcoeff : (Fintype.card (Fin 3) : ℝ) ^ 2 * (Fintype.card (Fin 3) + 2) ^ 2 = 225 := by
    norm_num
  rw [hcoeff] at hraw
  have h1 : nw ≤ 1 * (ng + nw) := by linarith
  have h2 : (ng + (K : ℝ) * nw) / lam ≤ ((1 + (K : ℝ)) / lam) * (ng + nw) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hlam.le
    nlinarith [K.coe_nonneg]
  have h3 : 225 * (1 + Lam / lam) * ((ng + (K : ℝ) * nw) / lam) ≤
      225 * (1 + Lam / lam) * (((1 + (K : ℝ)) / lam) * (ng + nw)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  exact hraw.trans (by
    calc nw + 225 * (1 + Lam / lam) * ((ng + (K : ℝ) * nw) / lam)
        ≤ 1 * (ng + nw) + 225 * (1 + Lam / lam) * (((1 + (K : ℝ)) / lam) * (ng + nw)) :=
          add_le_add h1 h3
      _ = (1 + 225 * (1 + Lam / lam) * ((1 + (K : ℝ)) / lam)) * (ng + nw) := by ring)

/-- **Quantitative local flat-boundary $H^2$ shift.** Mirroring
`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_mapsTo` with a uniform
constant `C ≥ 0` independent of `(f, u)`: if `Ω ∩ U = H ∩ U` for a translation-invariant
domain `H` orthogonal to `ν ≠ 0`, `a` is uniformly elliptic and `K`-Lipschitz on `Ω ∩ U`,
and `closure V ⊆ U` is compact, then every weak solution `u ∈ H¹(Ω)` of `-div(a ∇u) = f`
vanishing on `∂Ω ∩ U` restricts to `W ∈ W^{2,2}(Ω ∩ V)` with
`‖W‖ ≤ C * (‖f‖ + ‖u‖)`. -/
theorem exists_flatBoundary_wkp_two_shift {Ω H U V : Opens Euclid3} {ν : Euclid3} (hν : ν ≠ 0)
    (hH : ∀ τ : Euclid3, ⟪τ, ν⟫_ℝ = 0 → ∀ t : ℝ, MapsTo (· + t • τ) H H)
    (hΩU : (Ω : Set Euclid3) ∩ U = (H : Set Euclid3) ∩ U)
    {a : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : TauCeti.PDE.UniformlyEllipticOn ((Ω : Set Euclid3) ∩ U) a lam Lam)
    (hK : LipschitzOnWith K
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (a x)) ((Ω : Set Euclid3) ∩ U))
    (hV : IsCompact (closure (V : Set Euclid3)))
    (hVU : closure (V : Set Euclid3) ⊆ (U : Set Euclid3)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω))
        (u : TauCeti.W1p (volume : Measure Euclid3) Ω 2),
        (∀ v : TauCeti.W1p0 (volume : Measure Euclid3) Ω 2,
          TauCeti.PDE.energyFormH1 a 0 0 u
              (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2) =
            ∫ x in Ω, f x *
              TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2) x) →
        (∀ ψ : Euclid3 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ (U : Set Euclid3) →
          ∃ v : TauCeti.W1p0 (volume : Measure Euclid3) Ω 2,
            TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2)
              =ᵐ[(volume : Measure Euclid3).restrict Ω]
              fun x ↦ ψ x * TauCeti.W1p.value u x) →
        ∃ W : TauCeti.Wkp (volume : Measure Euclid3) (Ω ⊓ V) 2 2,
          TauCeti.Wkp.lowerOrder 1 W = TauCeti.W1p.restrictL (inf_le_left : Ω ⊓ V ≤ Ω) u ∧
          ‖W‖ ≤ C * (‖f‖ + ‖u‖) := by
  choose a' K' M Wopen hVW hWU ha' hK' hM' haa' using
    ha.exists_lipschitzWith_eqOn_inter (T := (H : Set Euclid3)) hK (hΩU ▸ subset_rfl) hV hVU
  let Ω₁ : Opens Euclid3 := Ω ⊓ Wopen
  have hΩ₁ : Ω₁ ≤ Ω := inf_le_left
  have hWU' : (Wopen : Set Euclid3) ⊆ (U : Set Euclid3) := SetLike.coe_subset_coe.mpr hWU
  have hΩ₁H : Ω₁ ≤ H := fun x hx ↦ by
    have hxU : x ∈ (Ω : Set Euclid3) ∩ U := ⟨hx.1, hWU' hx.2⟩
    rw [hΩU] at hxU
    exact hxU.1
  choose ψ N hψ _ hψ1 hψc hψs hN hψN hgradN using
    hV.exists_contDiff_cutoff_with_bounds Wopen.isOpen hVW
  have hts : tsupport ψ ∩ (H : Set Euclid3) ⊆ (Ω₁ : Set Euclid3) := fun x hx ↦ by
    have hxU : x ∈ (H : Set Euclid3) ∩ U := ⟨hx.2, hWU' (hψs hx.1)⟩
    rw [← hΩU] at hxU
    exact ⟨hxU.1, hψs hx.1⟩
  choose C_loc hCloc hloc_bd using exists_norm_localizedForcing_le hΩ₁H hM' hK' hψ hψc
  have hlam : 0 < lam := ha'.pos
  have hLam : 0 ≤ Lam := ha'.upper_nonneg
  let C_H : ℝ := 1 + 225 * (1 + Lam / lam) * ((1 + (K' : ℝ)) / lam)
  have hCH : 0 ≤ C_H := by positivity
  let C_tot : ℝ := C_H * (C_loc + 3 * N)
  refine ⟨C_tot, by positivity, fun f u hu hu0 ↦ ?_⟩
  have hle_m : (volume : Measure Euclid3).restrict (Ω₁ : Set Euclid3) ≤
      (volume : Measure Euclid3).restrict (Ω : Set Euclid3) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hΩ₁) le_rfl
  have hf1_lp : MemLp f 2 ((volume : Measure Euclid3).restrict Ω₁) :=
    (Lp.memLp f).mono_measure hle_m
  let f₁ : Lp ℝ 2 ((volume : Measure Euclid3).restrict Ω₁) := hf1_lp.toLp f
  have hf1_norm : ‖f₁‖ ≤ ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf1_lp.coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ hle_m)
  let u₁ : TauCeti.W1p (volume : Measure Euclid3) Ω₁ 2 := TauCeti.W1p.restrictL hΩ₁ u
  have hu1_norm : ‖u₁‖ ≤ ‖u‖ := TauCeti.W1p.norm_restrictL_le hΩ₁ u
  have hu1_eq : ∀ v : TauCeti.W1p0 (volume : Measure Euclid3) Ω₁ 2,
      TauCeti.PDE.energyFormH1 a' 0 0 u₁
          (v : TauCeti.W1p (volume : Measure Euclid3) Ω₁ 2) =
        ∫ x in Ω₁, f₁ x *
          TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) Ω₁ 2) x :=
    energyFormH1_restrictL_eq_of_eqOn hΩ₁ (fun x hx ↦ haa' ⟨⟨hx.1, hWU' hx.2⟩, hx.2⟩)
      hf1_lp.coeFn_toLp hu
  choose v hv using hu0 ψ hψ hψc (hψs.trans hWU')
  have hv0 : ∀ᵐ x ∂(volume : Measure Euclid3).restrict Ω,
      x ∉ tsupport ψ →
        TauCeti.W1p.value (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2) x = 0 := by
    filter_upwards [hv] with x hx hxψ
    rw [hx, image_eq_zero_of_notMem_tsupport hxψ, zero_mul]
  have hmem := TauCeti.W1p.restrictL_mem_w1p0Submodule_of_isCompact hψc hψs v.property hv0
  have hψu : TauCeti.W1p.contDiffSMul ψ hψ hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) u₁ =
      TauCeti.W1p.restrictL hΩ₁ (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2) := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hψ hN (fun x _ ↦ hψN x)
        (fun x _ ↦ hgradN x) u₁,
      TauCeti.W1p.value_restrictL_ae hΩ₁ u,
      TauCeti.W1p.value_restrictL_ae hΩ₁ (v : TauCeti.W1p (volume : Measure Euclid3) Ω 2),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩ₁) hv]
      with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, smul_eq_mul]
  choose w g hw hg_ae hwv_ae hwg_ae using
    TauCeti.PDE.exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem
      hM' hK' hΩ₁H hu1_eq hψ hψc hts hN (fun x _ ↦ hψN x)
      (fun x _ ↦ hgradN x) (hψu ▸ hmem)
  have hg_norm : ‖g‖ ≤ C_loc * (‖f‖ + ‖u‖) :=
    (hloc_bd f₁ u₁ g hg_ae).trans
      (mul_le_mul_of_nonneg_left (add_le_add hf1_norm hu1_norm) hCloc)
  have hw_norm : ‖(w : TauCeti.W1p (volume : Measure Euclid3) H 2)‖ ≤ 3 * N * ‖u‖ :=
    (norm_w1p_le_of_ae_indicator_smul hΩ₁H hN (fun x _ ↦ hψN x) (fun x _ ↦ hgradN x) u₁
      (w : TauCeti.W1p (volume : Measure Euclid3) H 2) hwv_ae hwg_ae).trans
      (mul_le_mul_of_nonneg_left hu1_norm (by positivity))
  obtain ⟨W_H, hWH_lo, hWH_norm_raw⟩ :=
    ha'.exists_lowerOrder_eq_and_norm_le_of_mapsTo hν hH hK'.lipschitzOnWith hw
  have hWH_norm : ‖W_H‖ ≤
      C_H * (‖g‖ + ‖(w : TauCeti.W1p (volume : Measure Euclid3) H 2)‖) :=
    norm_wkp_le_of_halfSpace_bound hlam hLam (norm_nonneg _) (norm_nonneg _) hWH_norm_raw
  have hVW' : (V : Set Euclid3) ⊆ (Wopen : Set Euclid3) := subset_closure.trans hVW
  have hΩVΩ₁ : ((Ω ⊓ V : Opens Euclid3) : Set Euclid3) ⊆ (Ω₁ : Set Euclid3) :=
    fun x hx ↦ ⟨hx.1, hVW' hx.2⟩
  have hΩVH : Ω ⊓ V ≤ H := fun x hx ↦ hΩ₁H (hΩVΩ₁ hx)
  refine ⟨TauCeti.Wkp.restrictL hΩVH 2 W_H,
    lowerOrder_restrictL_eq_of_ae_indicator_one hΩ₁ inf_le_left hΩVΩ₁ hΩVH
      (fun x hx ↦ interior_subset (hψ1 (subset_closure hx.2))) hWH_lo hwv_ae,
    (TauCeti.Wkp.norm_restrictL_le hΩVH 2 W_H).trans (hWH_norm.trans ?_)⟩
  have hinner : ‖g‖ + ‖(w : TauCeti.W1p (volume : Measure Euclid3) H 2)‖ ≤
      (C_loc + 3 * N) * (‖f‖ + ‖u‖) := by
    have h3N : 3 * N * ‖u‖ ≤ 3 * N * (‖f‖ + ‖u‖) :=
      mul_le_mul_of_nonneg_left (by linarith [norm_nonneg f]) (by positivity)
    linarith
  calc C_H * (‖g‖ + ‖(w : TauCeti.W1p (volume : Measure Euclid3) H 2)‖)
      ≤ C_H * ((C_loc + 3 * N) * (‖f‖ + ‖u‖)) := mul_le_mul_of_nonneg_left hinner hCH
    _ = C_tot * (‖f‖ + ‖u‖) := by ring

end GlobalAndLocalShifts

end MeasureTheory
