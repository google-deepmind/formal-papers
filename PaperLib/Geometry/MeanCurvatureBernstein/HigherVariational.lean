/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.HigherWeakSol
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Variational minimization and comparison principles for truncated area on `ℝⁿ`

This module provides the functional-analytic and PDE building blocks for solving Dirichlet
problems for the `M`-truncated area functional `J_M(u) = ∫_Ω Φ_M(‖∇ u‖²) dx` on bounded open
domains `Ω ⊆ ℝⁿ`:

* **Direct method by strong convexity**
  (`PaperLib.Geometry.MeanCurvatureBernstein.exists_unique_minimizer_truncAreaEnergy`): every
  boundary datum `u₀ ∈ H¹(Ω)` admits a unique minimizer of `J_M` on `u₀ + H¹₀(Ω)`, obtained as the
  strong `H¹`-limit of any minimizing sequence via the uniform midpoint convexity of `Φ_M` and
  the Poincaré inequality.
* **Euler–Lagrange equation**
  (`PaperLib.Geometry.MeanCurvatureBernstein.isTruncAreaWeakSol_of_isMinimizer`): every minimizer
  satisfies `IsTruncAreaWeakSol M u`.
* **Weak `H¹` comparison principle**
  (`PaperLib.Geometry.MeanCurvatureBernstein.ae_le_of_isTruncAreaWeakSol_of_posPart_mem_w1p0`,
  `PaperLib.Geometry.MeanCurvatureBernstein.posPart_sub_mem_w1p0_of_ae_le`) and invariance under
  affine isometries, constants, and negation.
* **Classical interior maximum principle for minimal graphs**
  (`PaperLib.Geometry.MeanCurvatureBernstein.le_of_graphMeanCurvature_lt`).
-/

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace PaperLib.Geometry.MeanCurvatureBernstein

open TauCeti

variable {n : ℕ}

/-! ### Part 1: Direct method for the `M`-truncated area functional -/

/-- The `M`-truncated area energy functional `∫_Ω truncAreaIntegrand M (∇ u x) dx` on `H¹(Ω)`. -/
@[expose] public def truncAreaEnergy (M : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p volume Omega 2) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), truncAreaIntegrand M (W1p.gradient u x)

/-- Unfolding lemma for `truncAreaEnergy`. -/
public theorem truncAreaEnergy_def (M : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p volume Omega 2) :
    truncAreaEnergy M u =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        truncAreaIntegrand M (W1p.gradient u x) := rfl

private theorem integrable_inner_truncAreaGrad_gradient (M : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} (u w : W1p volume Omega 2) :
    Integrable (fun x ↦ ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient w x⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
  have h1 := (memLp_truncAreaGrad_gradient M u).norm
  have h2 := (Lp.memLp (W1p.gradient w)).norm
  refine (h1.integrable_mul h2).mono'
    ((memLp_truncAreaGrad_gradient M u).aestronglyMeasurable.inner
      (Lp.aestronglyMeasurable (W1p.gradient w))) ?_
  exact Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _

private theorem truncAreaGrad_comp_linearIsometryEquiv (M : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    truncAreaGrad M (T p) = T (truncAreaGrad M p) := by
  have heq : (fun q ↦ truncAreaIntegrand M (T q)) = truncAreaIntegrand M :=
    funext fun q ↦ truncAreaIntegrand_comp_linearIsometry M T.toLinearIsometry q
  have h1 : HasFDerivAt (fun q ↦ truncAreaIntegrand M (T q))
      ((innerSL ℝ (truncAreaGrad M (T p))).comp T.toContinuousLinearMap) p :=
    (hasFDerivAt_truncAreaIntegrand M (T p)).comp p T.toContinuousLinearMap.hasFDerivAt
  rw [heq] at h1
  have hfd := h1.unique (hasFDerivAt_truncAreaIntegrand M p)
  refine ext_inner_right ℝ fun v ↦ ?_
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (T.symm v)) hfd
  have hTv : T.toContinuousLinearMap (T.symm v) = v := T.apply_symm_apply v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, hTv] at hv
  rw [hv, LinearIsometryEquiv.inner_map_eq_flip]

private theorem truncAreaGrad_neg (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    truncAreaGrad M (-p) = -truncAreaGrad M p := by
  simpa using truncAreaGrad_comp_linearIsometryEquiv M
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))) p

private theorem norm_toLp_norm_eq {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (f : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖(Lp.memLp f).norm.toLp _‖ = ‖f‖ := by
  have hsq : ‖(Lp.memLp f).norm.toLp _‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq]
  nlinarith [norm_nonneg ((Lp.memLp f).norm.toLp _), norm_nonneg f]

private theorem midpoint_sub_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (v₁ v₂ u₀ : V) :
    (1 / 2 : ℝ) • (v₁ + v₂) - u₀ = (1 / 2 : ℝ) • (v₁ - u₀) + (1 / 2 : ℝ) • (v₂ - u₀) := by
  module

private theorem truncAreaIntegrand_add_smul_sub_le (M : ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    truncAreaIntegrand M (p + t • q) - truncAreaIntegrand M p ≤
      t * (⟪truncAreaGrad M p, q⟫_ℝ + t * ‖q‖ ^ 2) := by
  have htay := truncAreaIntegrand_sub_taylor M (p + t • q) p
  have hsub_eq : p - (p + t • q) = -(t • q) := by abel
  rw [hsub_eq, inner_neg_right, inner_smul_right] at htay
  have hlam : 0 ≤ (truncEllipticityConst M / 2) * ‖-(t • q)‖ ^ 2 := by
    have := truncEllipticityConst_pos M; positivity
  have hlip : ⟪truncAreaGrad M (p + t • q) - truncAreaGrad M p, q⟫_ℝ ≤ t * ‖q‖ ^ 2 := by
    calc ⟪truncAreaGrad M (p + t • q) - truncAreaGrad M p, q⟫_ℝ
        ≤ ‖truncAreaGrad M (p + t • q) - truncAreaGrad M p‖ * ‖q‖ := real_inner_le_norm _ _
      _ ≤ ‖(p + t • q) - p‖ * ‖q‖ :=
          mul_le_mul_of_nonneg_right (truncAreaGrad_lipschitz M _ _) (norm_nonneg _)
      _ = t * ‖q‖ ^ 2 := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]; ring
  rw [inner_sub_left] at hlip
  nlinarith

private theorem integrableOn_truncAreaIntegrand_gradient (M : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p volume Omega 2) :
    IntegrableOn (fun x ↦ truncAreaIntegrand M (W1p.gradient u x))
      (Omega : Set (EuclideanSpace ℝ (Fin n))) volume := by
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.2 hB.measure_lt_top.ne
  have hsq : Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_sq
  have hdom : Integrable (fun x ↦ 1 + (1 / 2 : ℝ) * ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    (integrable_const (1 : ℝ)).add (hsq.const_mul (1 / 2))
  refine hdom.mono'
    ((truncAreaIntegrand_contDiff M).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient u))) ?_
  refine Eventually.of_forall fun x ↦ ?_
  have hb := truncAreaIntegrand_quadratic_bounds M (W1p.gradient u x)
  have hnonneg : 0 ≤ truncAreaIntegrand M (W1p.gradient u x) := by
    have hlam : 0 < truncEllipticityConst M := truncEllipticityConst_pos M
    nlinarith [sq_nonneg ‖W1p.gradient u x‖]
  rw [Real.norm_of_nonneg hnonneg]
  exact hb.2

private theorem truncAreaEnergy_nonneg (M : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (u : W1p volume Omega 2) : 0 ≤ truncAreaEnergy M u := by
  refine setIntegral_nonneg Omega.isOpen.measurableSet fun x _ ↦ ?_
  have hb := (truncAreaIntegrand_quadratic_bounds M (W1p.gradient u x)).1
  have hlam : 0 < truncEllipticityConst M := truncEllipticityConst_pos M
  nlinarith [sq_nonneg ‖W1p.gradient u x‖]

private theorem norm_lp_two_sq_eq_setIntegral {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (f : Lp (EuclideanSpace ℝ (Fin n)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖f‖ ^ 2 = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))), ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

private theorem truncAreaEnergy_midpoint_le (M : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (u w : W1p volume Omega 2) :
    truncAreaEnergy M ((1 / 2 : ℝ) • (u + w)) +
        (truncEllipticityConst M / 8) * ‖W1p.gradient (u - w)‖ ^ 2 ≤
      (truncAreaEnergy M u + truncAreaEnergy M w) / 2 := by
  have hmid_ae : (W1p.gradient ((1 / 2 : ℝ) • (u + w)) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ (1 / 2 : ℝ) • (W1p.gradient u x + W1p.gradient w x) := by
    have h1 : W1p.gradient ((1 / 2 : ℝ) • (u + w)) =
        (1 / 2 : ℝ) • (W1p.gradient u + W1p.gradient w) := by
      simp only [map_smul, map_add]
    rw [h1]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (W1p.gradient u + W1p.gradient w),
      Lp.coeFn_add (W1p.gradient u) (W1p.gradient w)] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2, Pi.add_apply]
  have hsub_ae : (W1p.gradient (u - w) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ W1p.gradient u x - W1p.gradient w x := by
    have h1 : W1p.gradient (u - w) = W1p.gradient u - W1p.gradient w := by
      rw [map_sub]
    rw [h1]
    exact Lp.coeFn_sub (W1p.gradient u) (W1p.gradient w)
  have hint_m := integrableOn_truncAreaIntegrand_gradient M hB ((1 / 2 : ℝ) • (u + w))
  have hint_u := integrableOn_truncAreaIntegrand_gradient M hB u
  have hint_w := integrableOn_truncAreaIntegrand_gradient M hB w
  have hint_sq : Integrable (fun x ↦ (truncEllipticityConst M / 8) *
      ‖W1p.gradient (u - w) x‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient (u - w))).norm.integrable_sq.const_mul _
  have hL : truncAreaEnergy M ((1 / 2 : ℝ) • (u + w)) +
      (truncEllipticityConst M / 8) * ‖W1p.gradient (u - w)‖ ^ 2 =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        (truncAreaIntegrand M ((1 / 2 : ℝ) • (W1p.gradient u x + W1p.gradient w x)) +
          (truncEllipticityConst M / 8) * ‖W1p.gradient u x - W1p.gradient w x‖ ^ 2) := by
    rw [norm_lp_two_sq_eq_setIntegral, ← integral_const_mul]
    unfold truncAreaEnergy
    rw [← integral_add hint_m hint_sq]
    refine integral_congr_ae ?_
    filter_upwards [hmid_ae, hsub_ae] with x hx1 hx2
    rw [hx1, hx2]
  have hR : (truncAreaEnergy M u + truncAreaEnergy M w) / 2 =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        (truncAreaIntegrand M (W1p.gradient u x) +
          truncAreaIntegrand M (W1p.gradient w x)) / 2 := by
    unfold truncAreaEnergy
    rw [← integral_add hint_u hint_w, ← integral_div]
  rw [hL, hR]
  refine integral_mono_ae ?_ ((hint_u.add hint_w).div_const 2) ?_
  · refine (hint_m.add hint_sq).congr ?_
    filter_upwards [hmid_ae, hsub_ae] with x hx1 hx2
    rw [Pi.add_apply, hx1, hx2]
  · exact Eventually.of_forall fun x ↦
      truncAreaIntegrand_midpoint_strong_convex M (W1p.gradient u x) (W1p.gradient w x)

private theorem abs_truncAreaIntegrand_sub_le (M : ℝ) (p q : EuclideanSpace ℝ (Fin n)) :
    |truncAreaIntegrand M p - truncAreaIntegrand M q| ≤ (‖p‖ + ‖q‖) * ‖p - q‖ := by
  have h1 := truncAreaIntegrand_sub_taylor M p q
  have h2 := truncAreaIntegrand_sub_taylor M q p
  have hlam : 0 < truncEllipticityConst M := truncEllipticityConst_pos M
  have hsq1 : 0 ≤ (truncEllipticityConst M / 2) * ‖q - p‖ ^ 2 := by positivity
  have hsq2 : 0 ≤ (truncEllipticityConst M / 2) * ‖p - q‖ ^ 2 := by positivity
  have hi1 : |⟪truncAreaGrad M p, q - p⟫_ℝ| ≤ ‖p‖ * ‖p - q‖ := by
    calc |⟪truncAreaGrad M p, q - p⟫_ℝ|
        ≤ ‖truncAreaGrad M p‖ * ‖q - p‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p‖ * ‖q - p‖ := mul_le_mul_of_nonneg_right (truncAreaGrad_norm_le M p) (norm_nonneg _)
      _ = ‖p‖ * ‖p - q‖ := by rw [norm_sub_rev]
  have hi2 : |⟪truncAreaGrad M q, p - q⟫_ℝ| ≤ ‖q‖ * ‖p - q‖ := by
    calc |⟪truncAreaGrad M q, p - q⟫_ℝ|
        ≤ ‖truncAreaGrad M q‖ * ‖p - q‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖q‖ * ‖p - q‖ := mul_le_mul_of_nonneg_right (truncAreaGrad_norm_le M q) (norm_nonneg _)
  rw [abs_le]
  constructor
  · have h2lo := (abs_le.1 hi2).1
    nlinarith [norm_nonneg p, norm_nonneg (p - q)]
  · have h1lo := (abs_le.1 hi1).1
    nlinarith [norm_nonneg q, norm_nonneg (p - q)]

private theorem abs_truncAreaEnergy_sub_le (M : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (u w : W1p volume Omega 2) :
    |truncAreaEnergy M u - truncAreaEnergy M w| ≤
      (‖W1p.gradient u‖ + ‖W1p.gradient w‖) * ‖W1p.gradient (u - w)‖ := by
  have hint_u := integrableOn_truncAreaIntegrand_gradient M hB u
  have hint_w := integrableOn_truncAreaIntegrand_gradient M hB w
  have hsub_ae : (W1p.gradient (u - w) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ W1p.gradient u x - W1p.gradient w x := by
    have h1 : W1p.gradient (u - w) = W1p.gradient u - W1p.gradient w := by
      rw [map_sub]
    rw [h1]; exact Lp.coeFn_sub (W1p.gradient u) (W1p.gradient w)
  have hmem_s : MemLp (fun x ↦ ‖W1p.gradient u x‖ + ‖W1p.gradient w x‖) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient u)).norm.add (Lp.memLp (W1p.gradient w)).norm
  have hmem_d : MemLp (fun x ↦ ‖W1p.gradient (u - w) x‖) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient (u - w))).norm
  have hint_prod : Integrable (fun x ↦ (‖W1p.gradient u x‖ + ‖W1p.gradient w x‖) *
      ‖W1p.gradient (u - w) x‖)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    hmem_s.integrable_mul hmem_d
  have hcs : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
      (‖W1p.gradient u x‖ + ‖W1p.gradient w x‖) * ‖W1p.gradient (u - w) x‖ ≤
      ‖hmem_s.toLp _‖ * ‖hmem_d.toLp _‖ := by
    have h1 := abs_real_inner_le_norm (hmem_s.toLp _) (hmem_d.toLp _)
    have h2 : ⟪hmem_s.toLp _, hmem_d.toLp _⟫_ℝ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          (‖W1p.gradient u x‖ + ‖W1p.gradient w x‖) * ‖W1p.gradient (u - w) x‖ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_s.coeFn_toLp, hmem_d.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [← h2]
    exact (le_abs_self _).trans h1
  have hns : ‖hmem_s.toLp _‖ ≤ ‖W1p.gradient u‖ + ‖W1p.gradient w‖ := by
    have h_eq : hmem_s.toLp _ =
        (Lp.memLp (W1p.gradient u)).norm.toLp _ + (Lp.memLp (W1p.gradient w)).norm.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [hmem_s.coeFn_toLp,
        Lp.coeFn_add ((Lp.memLp (W1p.gradient u)).norm.toLp _)
          ((Lp.memLp (W1p.gradient w)).norm.toLp _),
        (Lp.memLp (W1p.gradient u)).norm.coeFn_toLp,
        (Lp.memLp (W1p.gradient w)).norm.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
    rw [h_eq]
    calc ‖(Lp.memLp (W1p.gradient u)).norm.toLp _ + (Lp.memLp (W1p.gradient w)).norm.toLp _‖
        ≤ ‖(Lp.memLp (W1p.gradient u)).norm.toLp _‖ +
            ‖(Lp.memLp (W1p.gradient w)).norm.toLp _‖ := norm_add_le _ _
      _ = ‖W1p.gradient u‖ + ‖W1p.gradient w‖ := by
          rw [norm_toLp_norm_eq, norm_toLp_norm_eq]
  have hnd : ‖hmem_d.toLp _‖ = ‖W1p.gradient (u - w)‖ := norm_toLp_norm_eq _
  unfold truncAreaEnergy
  rw [← integral_sub hint_u hint_w]
  calc |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          (truncAreaIntegrand M (W1p.gradient u x) -
            truncAreaIntegrand M (W1p.gradient w x))|
      ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          |truncAreaIntegrand M (W1p.gradient u x) -
            truncAreaIntegrand M (W1p.gradient w x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          (‖W1p.gradient u x‖ + ‖W1p.gradient w x‖) * ‖W1p.gradient (u - w) x‖ := by
        refine integral_mono_ae (hint_u.sub hint_w).norm hint_prod ?_
        filter_upwards [hsub_ae] with x hx
        rw [hx]
        exact abs_truncAreaIntegrand_sub_le M (W1p.gradient u x) (W1p.gradient w x)
    _ ≤ ‖hmem_s.toLp _‖ * ‖hmem_d.toLp _‖ := hcs
    _ ≤ (‖W1p.gradient u‖ + ‖W1p.gradient w‖) * ‖W1p.gradient (u - w)‖ := by
        rw [hnd]
        exact mul_le_mul_of_nonneg_right hns (norm_nonneg _)

private theorem continuous_truncAreaEnergy (M : ℝ) {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    Continuous (truncAreaEnergy M (Omega := Omega)) := by
  refine Metric.continuous_iff.2 fun u ε hε ↦ ?_
  let K : ℝ := 2 * ‖W1p.gradient u‖ + 2
  have hK : 0 < K := by positivity
  refine ⟨min 1 (ε / K), lt_min one_pos (div_pos hε hK), fun w hw ↦ ?_⟩
  have hdist : ‖u - w‖ < min 1 (ε / K) := by rwa [dist_comm, dist_eq_norm] at hw
  have h1 : ‖W1p.gradient (u - w)‖ ≤ ‖u - w‖ := W1p.norm_gradient_le (u - w)
  have h2 : ‖W1p.gradient w‖ ≤ ‖W1p.gradient u‖ + 1 := by
    have : W1p.gradient w = W1p.gradient u - W1p.gradient (u - w) := by
      rw [map_sub]; abel
    rw [this]
    calc ‖W1p.gradient u - W1p.gradient (u - w)‖
        ≤ ‖W1p.gradient u‖ + ‖W1p.gradient (u - w)‖ := norm_sub_le _ _
      _ ≤ ‖W1p.gradient u‖ + 1 := by linarith [h1, hdist, min_le_left 1 (ε / K)]
  rw [Real.dist_eq, abs_sub_comm]
  calc |truncAreaEnergy M u - truncAreaEnergy M w|
      ≤ (‖W1p.gradient u‖ + ‖W1p.gradient w‖) * ‖W1p.gradient (u - w)‖ :=
        abs_truncAreaEnergy_sub_le M hB u w
    _ ≤ K * ‖u - w‖ :=
        mul_le_mul (by dsimp only [K]; linarith) h1 (norm_nonneg _) (by positivity)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

private theorem midpoint_mem_affine_w1p0 {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {u₀ v₁ v₂ : W1p volume Omega 2}
    (hv₁ : v₁ - u₀ ∈ w1p0Submodule volume Omega 2)
    (hv₂ : v₂ - u₀ ∈ w1p0Submodule volume Omega 2) :
    (1 / 2 : ℝ) • (v₁ + v₂) - u₀ ∈ w1p0Submodule volume Omega 2 := by
  rw [midpoint_sub_eq]
  exact (w1p0Submodule volume Omega 2).add_mem
    ((w1p0Submodule volume Omega 2).smul_mem _ hv₁)
    ((w1p0Submodule volume Omega 2).smul_mem _ hv₂)

private theorem norm_value_le_mul_norm_gradient_of_subset_ball_neZero [NeZero n]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hsub : (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball c R)
    {u : W1p volume Omega 2} (hu : u ∈ w1p0Submodule volume Omega 2) :
    ‖W1p.value u‖ ≤ 2 * R * ‖W1p.gradient u‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact W1p.norm_value_le_mul_norm_gradient_of_subset_ball hsub hu

private theorem cauchySeq_minimizing_truncAreaEnergy [NeZero n] (M : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hsub : (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball c R)
    (u₀ : W1p volume Omega 2) (m : ℝ)
    (hm_le : ∀ w : W1p volume Omega 2, w - u₀ ∈ w1p0Submodule volume Omega 2 →
      m ≤ truncAreaEnergy M w)
    (u : ℕ → W1p volume Omega 2)
    (huS : ∀ k, u k - u₀ ∈ w1p0Submodule volume Omega 2)
    (hu_lt : ∀ k, truncAreaEnergy M (u k) < m + 1 / ((k : ℝ) + 1)) :
    CauchySeq u := by
  have hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    isBounded_ball.subset hsub
  have hlam_pos : 0 < truncEllipticityConst M := truncEllipticityConst_pos M
  refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
  let C : ℝ := (2 * R + 1) ^ 2 * (8 / truncEllipticityConst M)
  have hC : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε ^ 2)
  refine ⟨N, fun k hk l hl ↦ ?_⟩
  have hmid := truncAreaEnergy_midpoint_le M hB (u k) (u l)
  have hm_mid : m ≤ truncAreaEnergy M ((1 / 2 : ℝ) • (u k + u l)) :=
    hm_le _ (midpoint_mem_affine_w1p0 (huS k) (huS l))
  have hgrad_sq : (truncEllipticityConst M / 8) * ‖W1p.gradient (u k - u l)‖ ^ 2 <
      (1 / ((k : ℝ) + 1) + 1 / ((l : ℝ) + 1)) / 2 := by
    linarith [hu_lt k, hu_lt l]
  have hinv_k : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  have hinv_l : 1 / ((l : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  have hgrad_sq2 : ‖W1p.gradient (u k - u l)‖ ^ 2 <
      (8 / truncEllipticityConst M) * (1 / ((N : ℝ) + 1)) := by
    have h1 : (truncEllipticityConst M / 8) * ‖W1p.gradient (u k - u l)‖ ^ 2 <
        1 / ((N : ℝ) + 1) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (show 0 < 8 / truncEllipticityConst M by positivity)
    convert h2 using 1
    field_simp [hlam_pos.ne']
  have hdiff_mem : u k - u l ∈ w1p0Submodule volume Omega 2 := by
    rw [← sub_sub_sub_cancel_right (u k) (u l) u₀]
    exact (w1p0Submodule volume Omega 2).sub_mem (huS k) (huS l)
  have hpoinc := norm_value_le_mul_norm_gradient_of_subset_ball_neZero hsub hdiff_mem
  have hnorm_le : ‖u k - u l‖ ≤ (2 * R + 1) * ‖W1p.gradient (u k - u l)‖ := by
    have htri := W1p.norm_le_norm_value_add_norm_gradient (u k - u l)
    linarith
  have hsq_lt : ‖u k - u l‖ ^ 2 < ε ^ 2 := by
    calc ‖u k - u l‖ ^ 2
        ≤ ((2 * R + 1) * ‖W1p.gradient (u k - u l)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = (2 * R + 1) ^ 2 * ‖W1p.gradient (u k - u l)‖ ^ 2 := by ring
      _ < (2 * R + 1) ^ 2 * ((8 / truncEllipticityConst M) * (1 / ((N : ℝ) + 1))) :=
          mul_lt_mul_of_pos_left hgrad_sq2 (by positivity)
      _ = C / ((N : ℝ) + 1) := by dsimp only [C]; ring
      _ < C / (C / ε ^ 2) := div_lt_div_of_pos_left hC (by positivity) (by linarith)
      _ = ε ^ 2 := by field_simp [hC.ne', hε.ne']
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (u k - u l)]

private theorem unique_minimizer_truncAreaEnergy [NeZero n] (M : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hsub : (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball c R)
    {u₀ uStar w : W1p volume Omega 2}
    (huStarS : uStar - u₀ ∈ w1p0Submodule volume Omega 2)
    (hwS : w - u₀ ∈ w1p0Submodule volume Omega 2)
    (huStar_min : ∀ v : W1p volume Omega 2, v - u₀ ∈ w1p0Submodule volume Omega 2 →
      truncAreaEnergy M uStar ≤ truncAreaEnergy M v)
    (hw_min : ∀ v : W1p volume Omega 2, v - u₀ ∈ w1p0Submodule volume Omega 2 →
      truncAreaEnergy M w ≤ truncAreaEnergy M v) :
    w = uStar := by
  have hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    isBounded_ball.subset hsub
  have hlam_pos : 0 < truncEllipticityConst M := truncEllipticityConst_pos M
  have hmid := truncAreaEnergy_midpoint_le M hB uStar w
  have heq : truncAreaEnergy M uStar = truncAreaEnergy M w :=
    le_antisymm (huStar_min w hwS) (hw_min uStar huStarS)
  have hmin_mid : truncAreaEnergy M uStar ≤ truncAreaEnergy M ((1 / 2 : ℝ) • (uStar + w)) :=
    huStar_min _ (midpoint_mem_affine_w1p0 huStarS hwS)
  have hgrad0 : ‖W1p.gradient (uStar - w)‖ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
  have hdiffS : uStar - w ∈ w1p0Submodule volume Omega 2 := by
    rw [← sub_sub_sub_cancel_right uStar w u₀]
    exact (w1p0Submodule volume Omega 2).sub_mem huStarS hwS
  have hval0 : ‖W1p.value (uStar - w)‖ = 0 := by
    have h1 := norm_value_le_mul_norm_gradient_of_subset_ball_neZero hsub hdiffS
    rw [hgrad0, mul_zero] at h1
    exact le_antisymm h1 (norm_nonneg _)
  have hnorm0 : ‖uStar - w‖ = 0 := by
    have h1 := W1p.norm_le_norm_value_add_norm_gradient (uStar - w)
    rw [hval0, hgrad0, add_zero] at h1
    exact le_antisymm h1 (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm

/-- **Existence and uniqueness of the variational minimizer** of the `M`-truncated area functional
`truncAreaEnergy M` on `u₀ + H¹₀(Ω)` for any bounded open set `Ω ⊆ ball c R ⊆ ℝⁿ` (`n ≥ 1`). -/
public theorem exists_unique_minimizer_truncAreaEnergy [NeZero n] (M : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R)
    (hsub : (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball c R)
    (u₀ : W1p volume Omega 2) :
    ∃! u : W1p volume Omega 2,
      u - u₀ ∈ w1p0Submodule volume Omega 2 ∧
      ∀ w : W1p volume Omega 2, w - u₀ ∈ w1p0Submodule volume Omega 2 →
        truncAreaEnergy M u ≤ truncAreaEnergy M w := by
  have hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    isBounded_ball.subset hsub
  let S : Set (W1p volume Omega 2) := {u | u - u₀ ∈ w1p0Submodule volume Omega 2}
  have hu₀S : u₀ ∈ S := by simp [S]
  have hbdd : BddBelow (truncAreaEnergy M '' S) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact truncAreaEnergy_nonneg M u⟩
  let m : ℝ := sInf (truncAreaEnergy M '' S)
  have hm_le : ∀ w : W1p volume Omega 2, w - u₀ ∈ w1p0Submodule volume Omega 2 →
      m ≤ truncAreaEnergy M w := fun w hw ↦ csInf_le hbdd ⟨w, hw, rfl⟩
  have hne : (truncAreaEnergy M '' S).Nonempty := ⟨truncAreaEnergy M u₀, ⟨u₀, hu₀S, rfl⟩⟩
  have hseq_ex (k : ℕ) : ∃ u ∈ S, truncAreaEnergy M u < m + 1 / ((k : ℝ) + 1) := by
    have hlt : m < m + 1 / ((k : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨u, huS, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨u, huS, hu_lt⟩
  choose u huS hu_lt using hseq_ex
  have hcauchy : CauchySeq u :=
    cauchySeq_minimizing_truncAreaEnergy M hR hsub u₀ m hm_le u huS hu_lt
  obtain ⟨uStar, huStar_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hS_closed : IsClosed S :=
    (w1p0Submodule volume Omega 2).isClosed.preimage (continuous_id.sub continuous_const)
  have huStarS : uStar ∈ S := hS_closed.mem_of_tendsto huStar_lim (Eventually.of_forall huS)
  have hJ_lim : Tendsto (fun k ↦ truncAreaEnergy M (u k)) atTop (𝓝 (truncAreaEnergy M uStar)) :=
    (continuous_truncAreaEnergy M hB).continuousAt.tendsto.comp huStar_lim
  have hJ_le_m : truncAreaEnergy M uStar ≤ m := by
    have hupper : Tendsto (fun k : ℕ ↦ m + 1 / ((k : ℝ) + 1)) atTop (𝓝 (m + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hupper
    exact le_of_tendsto_of_tendsto hJ_lim hupper (Eventually.of_forall fun k ↦ (hu_lt k).le)
  have huStar_min : ∀ w : W1p volume Omega 2, w - u₀ ∈ w1p0Submodule volume Omega 2 →
      truncAreaEnergy M uStar ≤ truncAreaEnergy M w :=
    fun w hwS ↦ hJ_le_m.trans (hm_le w hwS)
  exact ⟨uStar, ⟨huStarS, huStar_min⟩,
    fun w ⟨hwS, hw_min⟩ ↦ unique_minimizer_truncAreaEnergy M hsub huStarS hwS huStar_min hw_min⟩

private theorem truncAreaEnergy_add_smul_sub_le (M : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (u v : W1p volume Omega 2) {t : ℝ} (ht : 0 ≤ t) :
    truncAreaEnergy M (u + t • v) - truncAreaEnergy M u ≤
      t * ((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
          ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient v x⟫_ℝ) +
        t * ‖W1p.gradient v‖ ^ 2) := by
  have hgrad_tv : (W1p.gradient (u + t • v) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ W1p.gradient u x + t • W1p.gradient v x := by
    have hsmul : W1p.gradient (t • v) = t • W1p.gradient v := by
      rw [map_smul]
    rw [map_add, hsmul]
    filter_upwards [Lp.coeFn_add (W1p.gradient u) (t • W1p.gradient v),
      Lp.coeFn_smul t (W1p.gradient v)] with x h1 h2
    rw [h1, Pi.add_apply, h2, Pi.smul_apply]
  have hint_u := integrableOn_truncAreaIntegrand_gradient M hB u
  have hint_w := integrableOn_truncAreaIntegrand_gradient M hB (u + t • v)
  have hint_in1 := integrable_inner_truncAreaGrad_gradient M u v
  have hint_sq : Integrable (fun x ↦ t * ‖W1p.gradient v x‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient v)).norm.integrable_sq.const_mul t
  have hrhs : t * ((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient v x⟫_ℝ) +
        t * ‖W1p.gradient v‖ ^ 2) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        t * (⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient v x⟫_ℝ +
          t * ‖W1p.gradient v x‖ ^ 2) := by
    rw [norm_lp_two_sq_eq_setIntegral, ← integral_const_mul, ← integral_add hint_in1 hint_sq,
      ← integral_const_mul]
  rw [hrhs]
  unfold truncAreaEnergy
  rw [← integral_sub hint_w hint_u]
  refine integral_mono_ae (hint_w.sub hint_u) ((hint_in1.add hint_sq).const_mul t) ?_
  filter_upwards [hgrad_tv] with x hx
  rw [hx]
  exact truncAreaIntegrand_add_smul_sub_le M (W1p.gradient u x) (W1p.gradient v x) ht

private theorem nonneg_firstVariation_of_isMinimizer (M : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume Omega 2}
    (hmin : ∀ v : W1p0 volume Omega 2,
      truncAreaEnergy M u ≤ truncAreaEnergy M (u + (v : W1p volume Omega 2)))
    (v : W1p0 volume Omega 2) :
    0 ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (W1p.gradient u x),
        W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ := by
  by_contra hlt
  push Not at hlt
  set I : ℝ := ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
    ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ
  set N : ℝ := ‖W1p.gradient (v : W1p volume Omega 2)‖ ^ 2
  have hI : 0 < -I := neg_pos.2 hlt
  have hN : 0 ≤ N := sq_nonneg _
  set t : ℝ := (-I) / (2 * (N + 1))
  have ht : 0 < t := by positivity
  have hm : truncAreaEnergy M u ≤ truncAreaEnergy M (u + t • (v : W1p volume Omega 2)) := by
    simpa [Submodule.coe_smul_of_tower] using hmin (t • v)
  have hdiff := truncAreaEnergy_add_smul_sub_le M hB u (v : W1p volume Omega 2) ht.le
  have h0le : 0 ≤ t * (I + t * N) := (sub_nonneg.2 hm).trans hdiff
  have h0 : 0 ≤ I + t * N := nonneg_of_mul_nonneg_right h0le ht
  have h1 : t * (N + 1) = (-I) / 2 := by
    dsimp only [t]; field_simp [show N + 1 ≠ 0 by positivity]
  nlinarith

/-- First variation: every minimizer of `truncAreaEnergy M` with respect to `H¹₀(Ω)` perturbations
satisfies the weak Euler–Lagrange equation `IsTruncAreaWeakSol M u`. -/
public theorem isTruncAreaWeakSol_of_isMinimizer (M : ℝ)
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume Omega 2}
    (hmin : ∀ v : W1p0 volume Omega 2,
      truncAreaEnergy M u ≤ truncAreaEnergy M (u + (v : W1p volume Omega 2))) :
    IsTruncAreaWeakSol M u := by
  rw [isTruncAreaWeakSol_iff]
  intro v
  have h1 := nonneg_firstVariation_of_isMinimizer M hB hmin v
  have h2 := nonneg_firstVariation_of_isMinimizer M hB hmin (-v)
  have hgn : W1p.gradient ((-v : W1p0 volume Omega 2) : W1p volume Omega 2) =
      -W1p.gradient (v : W1p volume Omega 2) := by
    rw [Submodule.coe_neg, map_neg]
  rw [hgn] at h2
  have hneg : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (W1p.gradient u x), (-W1p.gradient (v : W1p volume Omega 2)) x⟫_ℝ =
      -(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M (W1p.gradient u x), W1p.gradient (v : W1p volume Omega 2) x⟫_ℝ) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (W1p.gradient (v : W1p volume Omega 2))] with x hx
    rw [hx, Pi.neg_apply, inner_neg_right]
  linarith

/-! ### Part 2: Weak comparison principle and invariance of `IsTruncAreaWeakSol` -/

/-- **Weak comparison principle** for `M`-truncated area weak solutions on a bounded open set
`D ⊆ ℝⁿ` (`n ≥ 1`): if `(u - w)⁺ ∈ H¹₀(D)`, then `u ≤ w` a.e. on `D`. -/
public theorem ae_le_of_isTruncAreaWeakSol_of_posPart_mem_w1p0 [NeZero n] {M : ℝ}
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n))))
    {u w : W1p volume D 2}
    (hu : IsTruncAreaWeakSol M u) (hw : IsTruncAreaWeakSol M w)
    (hpos : W1p.posPart (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (u - w) ∈
      w1p0Submodule volume D 2) :
    ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value u x ≤ W1p.value w x := by
  let η : W1p volume D 2 := W1p.posPart (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (u - w)
  have h0u := (isTruncAreaWeakSol_iff M u).1 hu ⟨η, hpos⟩
  have h0w := (isTruncAreaWeakSol_iff M w).1 hw ⟨η, hpos⟩
  have hdiff0 : ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (W1p.gradient u x) - truncAreaGrad M (W1p.gradient w x),
        W1p.gradient η x⟫_ℝ = 0 := by
    have h1 := integrable_inner_truncAreaGrad_gradient M u η
    have h2 := integrable_inner_truncAreaGrad_gradient M w η
    have hsub := integral_sub h1 h2
    rw [h0u, h0w, sub_self] at hsub
    rw [← hsub]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_sub_left]
  have hgrad_sub : (W1p.gradient (u - w) :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ W1p.gradient u x - W1p.gradient w x := by
    rw [map_sub]
    exact Lp.coeFn_sub (W1p.gradient u) (W1p.gradient w)
  have hval_sub : (W1p.value (u - w) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ W1p.value u x - W1p.value w x :=
    W1p.value_sub_ae u w
  have hlam : 0 < truncEllipticityConst M := truncEllipticityConst_pos M
  have hlb : truncEllipticityConst M * ‖W1p.gradient η‖ ^ 2 ≤ 0 := by
    rw [norm_lp_two_sq_eq_setIntegral, ← integral_const_mul, ← hdiff0]
    refine integral_mono_ae
      ((Lp.memLp (W1p.gradient η)).norm.integrable_sq.const_mul _)
      ((integrable_inner_truncAreaGrad_gradient M u η).sub
        (integrable_inner_truncAreaGrad_gradient M w η) |>.congr
        (Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm)) ?_
    filter_upwards [W1p.gradient_posPart_ae (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (u - w),
      hgrad_sub] with x hη hgs
    rw [hη]
    by_cases hgt : 0 < W1p.value (u - w) x
    · rw [Set.indicator_of_mem hgt, hgs]
      exact truncAreaGrad_strong_monotone M (W1p.gradient u x) (W1p.gradient w x)
    · rw [Set.indicator_of_notMem hgt, norm_zero, zero_pow two_ne_zero, mul_zero,
        inner_zero_right]
  have hgrad0 : ‖W1p.gradient η‖ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _))
  obtain ⟨R, hR⟩ := hD.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  have hval0 : ‖W1p.value η‖ = 0 := by
    have hpoinc := norm_value_le_mul_norm_gradient_of_subset_ball_neZero hR hpos
    rw [hgrad0, mul_zero] at hpoinc
    exact le_antisymm hpoinc (norm_nonneg _)
  have hη0 : W1p.value η = 0 := norm_eq_zero.1 hval0
  filter_upwards [Lp.coeFn_posPart (W1p.value (u - w)), hval_sub,
    show (W1p.value η : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] 0 by
      rw [hη0]; exact Lp.coeFn_zero ℝ 2 _] with x h1 h2 h3
  have hpos0 : max (W1p.value (u - w) x) 0 = 0 := by
    have h4 : W1p.value η = Lp.posPart (W1p.value (u - w)) := W1p.value_posPart _ _
    rw [h4] at h3
    rw [← h1]
    exact h3
  have : W1p.value u x - W1p.value w x ≤ 0 := by
    rw [← h2]
    exact le_trans (le_max_left _ 0) hpos0.le
  linarith

/-- If `u - φ ∈ H¹₀(D)` and `φ ≤ w` a.e. on `D`, then `(u - w)⁺ ∈ H¹₀(D)`. -/
public theorem posPart_sub_mem_w1p0_of_ae_le {D : Opens (EuclideanSpace ℝ (Fin n))}
    {u φ w : W1p volume D 2}
    (huφ : u - φ ∈ w1p0Submodule volume D 2)
    (hφw : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value φ x ≤ W1p.value w x) :
    W1p.posPart (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (u - w) ∈ w1p0Submodule volume D 2 := by
  have hwφ : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ W1p.value (w - φ) x := by
    filter_upwards [W1p.value_sub_ae w φ, hφw] with x hx hle
    rw [hx, Pi.sub_apply]
    exact sub_nonneg.2 hle
  rw [show u - w = (u - φ) - (w - φ) by abel]
  exact W1p.posPart_sub_mem_w1p0Submodule (by simp : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) huφ hwφ

/-- Every affine function `x ↦ c + ⟨v, x⟩` is a weak solution of the `M`-truncated area PDE. -/
public theorem isTruncAreaWeakSol_of_affine (M : ℝ) {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : Bornology.IsBounded (D : Set (EuclideanSpace ℝ (Fin n))))
    (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ L : W1p volume D 2,
      (W1p.value L : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] (fun x ↦ c + ⟪v, x⟫_ℝ) ∧
      (W1p.gradient L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
        volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] (fun _ ↦ v) ∧
      IsTruncAreaWeakSol M L := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c + ⟪v, x⟫_ℝ
  have hf_cd : ContDiff ℝ ∞ f := contDiff_const.add (innerSL ℝ v).contDiff
  have hgrad_f : ∀ x, ∇ f x = v := fun x ↦ by
    have hfd : HasFDerivAt f (innerSL ℝ v) x :=
      (hasFDerivAt_const c x).add (innerSL ℝ v).hasFDerivAt |>.congr_fderiv (zero_add _)
    unfold gradient
    rw [hfd.fderiv]
    exact (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply v
  obtain ⟨L, hLv, hLg⟩ :=
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := D)
      (p := 2) isOpen_univ ((hf_cd.of_le (by simp)).contDiffOn) hD.isCompact_closure
      subset_closure (Set.subset_univ _)
  have hLg_v : (W1p.gradient L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[
      volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ v := by
    filter_upwards [hLg] with x hx
    rw [hx, hgrad_f x]
  refine ⟨L, hLv, hLg_v, ?_⟩
  have hconst_zero : ∀ w : W1p0 volume D 2,
      ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M v, W1p.gradient (w : W1p volume D 2) x⟫_ℝ = 0 := by
    let p0 : EuclideanSpace ℝ (Fin n) := truncAreaGrad M v
    let S : Set (W1p volume D 2) :=
      {w | ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), ⟪p0, W1p.gradient w x⟫_ℝ = 0}
    let _ : IsFiniteMeasure (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) :=
      isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
    have hcont : Continuous fun w : W1p volume D 2 ↦
        ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), ⟪p0, W1p.gradient w x⟫_ℝ := by
      have hp0_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦ p0) 2
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) := memLp_const p0
      have heq : (fun w : W1p volume D 2 ↦
            ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))), ⟪p0, W1p.gradient w x⟫_ℝ) =
          fun w ↦ ⟪hp0_mem.toLp (fun _ ↦ p0), W1p.gradient w⟫_ℝ := by
        ext w
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hp0_mem.coeFn_toLp] with x hx
        rw [hx, real_inner_comm]
      rw [heq]
      exact (innerSL ℝ (hp0_mem.toLp (fun _ ↦ p0))).continuous.comp
        (W1p.gradient (mu := volume) (Omega := D) (p := 2)).continuous
    have hclosed : IsClosed S := isClosed_eq hcont continuous_const
    intro w
    refine w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ ?_) w.property
    change ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      ⟪p0, W1p.gradient (W1p.ofTestFunctionₗ volume D 2 ψ) x⟫_ℝ = 0
    have h1 : ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          ⟪p0, W1p.gradient (W1p.ofTestFunctionₗ volume D 2 ψ) x⟫_ℝ =
        ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x p0 := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ] with x hx
      rw [W1p.gradient_ofTestFunctionₗ, hx, real_inner_comm, inner_gradient_left,
        (ψ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    rw [h1]
    have hconst_w : HasWeakLineDerivOn volume D
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) p0 := by
      let hc1 : W1p volume D 2 := W1p.const (mu := volume) (Omega := D) (p := 2) (1 : ℝ)
      have hln := (W1p.hasWeakFDerivOn hc1).hasWeakLineDerivOn p0
      have hv1 : (W1p.value hc1 : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ (1 : ℝ) := by
        dsimp only [hc1]
        rw [W1p.value_const]
        exact Lp.coeFn_const 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) (1 : ℝ)
      have hg0 : (fun x ↦ innerSL ℝ (W1p.gradient hc1 x) p0) =ᵐ[
          volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ (0 : ℝ) := by
        dsimp only [hc1]
        rw [W1p.gradient_const]
        filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))] with x hx
        rw [hx, Pi.zero_apply, map_zero, zero_apply]
      exact (hln.congr_ae hv1).congr_ae_deriv hg0
    have h2 := hconst_w.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    simp only [smul_eq_mul, mul_one, mul_zero, integral_zero, neg_zero] at h2
    have h3 : ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
          lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x p0 =
        ∫ x, lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x p0 := by
      simpa using setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume)
        (w := fun _ ↦ (1 : ℝ)) ψ p0
    rw [h3, h2]
  rw [isTruncAreaWeakSol_iff]
  intro w
  rw [← hconst_zero w]
  refine integral_congr_ae ?_
  filter_upwards [hLg_v] with x hx
  rw [hx]

/-- Precomposition by an affine isometry preserves `IsTruncAreaWeakSol`. -/
public theorem isTruncAreaWeakSol_compAffineIsometry {M : ℝ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin n))) = g ⁻¹' (V : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p volume V 2} (hu : IsTruncAreaWeakSol M u) :
    IsTruncAreaWeakSol M (W1p.compAffineIsometryEquivL g hUV u) := by
  rw [isTruncAreaWeakSol_iff]
  intro v
  have hVU : (V : Set (EuclideanSpace ℝ (Fin n))) =
      g.symm ⁻¹' (U : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [hUV, ← Set.preimage_comp]; ext x; simp
  let w : W1p volume V 2 := W1p.compAffineIsometryEquivL g.symm hVU v
  have hw0 : w ∈ w1p0Submodule volume V 2 :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule g.symm hVU v.property
  have h0 := (isTruncAreaWeakSol_iff M u).1 hu ⟨w, hw0⟩
  have hmp : MeasurePreserving g
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))
      (volume.restrict (V : Set (EuclideanSpace ℝ (Fin n)))) := by
    have h1 := g.measurePreserving.restrict_preimage V.isOpen.measurableSet
    rwa [← hUV] at h1
  have hcomp := hmp.integral_comp g.toHomeomorph.measurableEmbedding
    (fun y ↦ ⟪truncAreaGrad M (W1p.gradient u y), W1p.gradient w y⟫_ℝ)
  have hsame : ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (W1p.gradient (W1p.compAffineIsometryEquivL g hUV u) x),
        W1p.gradient (v : W1p volume U 2) x⟫_ℝ =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M (W1p.gradient u (g x)), W1p.gradient w (g x)⟫_ℝ := by
    refine integral_congr_ae ?_
    have hg_ae := W1p.gradient_compAffineIsometryEquivL_ae g hUV u
    have hw_ae := hmp.quasiMeasurePreserving.ae
      (W1p.gradient_compAffineIsometryEquivL_ae g.symm hVU (v : W1p volume U 2))
    filter_upwards [hg_ae, hw_ae] with x hx1 hx2
    rw [hx1, hx2, AffineIsometryEquiv.symm_apply_apply,
      truncAreaGrad_comp_linearIsometryEquiv M g.linearIsometryEquiv.symm]
    have hsymm : g.symm.linearIsometryEquiv.symm = g.linearIsometryEquiv := rfl
    rw [hsymm, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  rw [hsame, hcomp, h0]

/-- Adding a constant preserves `IsTruncAreaWeakSol`. -/
public theorem isTruncAreaWeakSol_add_const {M : ℝ} {D : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))]
    {u : W1p volume D 2} (hu : IsTruncAreaWeakSol M u) (c : ℝ) :
    IsTruncAreaWeakSol M (u + W1p.const (mu := volume) (Omega := D) (p := 2) c) := by
  rw [isTruncAreaWeakSol_iff]
  intro v
  rw [← (isTruncAreaWeakSol_iff M u).1 hu v, W1p.gradient_add_const]

/-- Negation preserves `IsTruncAreaWeakSol`. -/
public theorem isTruncAreaWeakSol_neg {M : ℝ} {D : Opens (EuclideanSpace ℝ (Fin n))}
    {u : W1p volume D 2} (hu : IsTruncAreaWeakSol M u) : IsTruncAreaWeakSol M (-u) := by
  rw [isTruncAreaWeakSol_iff]
  intro v
  have h0 := (isTruncAreaWeakSol_iff M u).1 hu (-v)
  have hvn : W1p.gradient ((-v : W1p0 volume D 2) : W1p volume D 2) =
      -W1p.gradient (v : W1p volume D 2) := by
    rw [Submodule.coe_neg, map_neg]
  rw [hvn] at h0
  have heq : ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
      ⟪truncAreaGrad M (W1p.gradient (-u) x), W1p.gradient (v : W1p volume D 2) x⟫_ℝ =
      ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        ⟪truncAreaGrad M (W1p.gradient u x), (-W1p.gradient (v : W1p volume D 2)) x⟫_ℝ := by
    rw [map_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (W1p.gradient u),
      Lp.coeFn_neg (W1p.gradient (v : W1p volume D 2))] with x h1 h2
    rw [h1, h2, Pi.neg_apply, Pi.neg_apply, truncAreaGrad_neg, inner_neg_left, inner_neg_right]
  rw [heq, h0]

/-! ### Part 3: Classical interior maximum principle for graphical mean curvature -/

/-- **Classical interior comparison principle for minimal graphs:** on a bounded open set `D ⊆ ℝⁿ`,
if `f, g` are `C²` on `D`, continuous on `closure D`, satisfy `f ≤ g` on `frontier D`, and
`graphMeanCurvature g z < graphMeanCurvature f z` everywhere on `D`, then `f ≤ g` on `closure D`. -/
public theorem le_of_graphMeanCurvature_lt {D : Set (EuclideanSpace ℝ (Fin n))} (hDo : IsOpen D)
    (hDb : Bornology.IsBounded D) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf2 : ContDiffOn ℝ 2 f D) (hg2 : ContDiffOn ℝ 2 g D)
    (hfc : ContinuousOn f (closure D)) (hgc : ContinuousOn g (closure D))
    (hbdry : ∀ z ∈ frontier D, f z ≤ g z)
    (hH : ∀ z ∈ D, graphMeanCurvature g z < graphMeanCurvature f z) :
    ∀ z ∈ closure D, f z ≤ g z := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z₁, hz₁, hlt₁⟩ := hnot
  have hne : (closure D).Nonempty := ⟨z₁, hz₁⟩
  obtain ⟨z₀, hz₀_cl, hz₀_max⟩ :=
    hDb.isCompact_closure.exists_isMaxOn hne (hfc.sub hgc)
  have hpos : 0 < f z₀ - g z₀ := lt_of_lt_of_le (sub_pos.2 hlt₁) (hz₀_max hz₁)
  have hz₀_D : z₀ ∈ D := by
    by_contra hnotD
    have hz₀_fr : z₀ ∈ frontier D := ⟨hz₀_cl, fun h ↦ hnotD (interior_subset h)⟩
    linarith [hbdry z₀ hz₀_fr]
  have hlocmax : IsLocalMax (fun z ↦ f z - g z) z₀ := by
    refine Filter.eventually_of_mem (hDo.mem_nhds hz₀_D) fun z hz ↦ ?_
    exact hz₀_max (subset_closure hz)
  have hf_at : ContDiffAt ℝ 2 f z₀ := hf2.contDiffAt (hDo.mem_nhds hz₀_D)
  have hg_at : ContDiffAt ℝ 2 g z₀ := hg2.contDiffAt (hDo.mem_nhds hz₀_D)
  have hfg_at : ContDiffAt ℝ 2 (fun z ↦ f z - g z) z₀ := hf_at.sub hg_at
  have hfd0 : fderiv ℝ (fun z ↦ f z - g z) z₀ = 0 := hlocmax.fderiv_eq_zero
  have hfd_eq : fderiv ℝ f z₀ = fderiv ℝ g z₀ := by
    have hsub := fderiv_fun_sub (hf_at.differentiableAt (by norm_num))
      (hg_at.differentiableAt (by norm_num))
    rw [hfd0] at hsub
    exact sub_eq_zero.1 hsub.symm
  have hgrad_eq : ∇ f z₀ = ∇ g z₀ := by
    unfold gradient; rw [hfd_eq]
  have harea_eq : graphAreaElement f z₀ = graphAreaElement g z₀ := by
    rw [graphAreaElement_apply, graphAreaElement_apply, hgrad_eq]
  have hquad : ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ (invGraphMetricMatrix (∇ f z₀)).toQuadraticForm' ξ := fun ξ ↦ by
    rw [Matrix.toQuadraticForm'_apply]
    simpa [star_trivial] using
      (invGraphMetricMatrix_posDef (∇ f z₀)).posSemidef.dotProduct_mulVec_nonneg ξ
  have hnonpos := PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax hquad hfg_at hlocmax
  have hfd2_sub : fderiv ℝ (fderiv ℝ (fun z ↦ f z - g z)) z₀ =
      fderiv ℝ (fderiv ℝ f) z₀ - fderiv ℝ (fderiv ℝ g) z₀ := by
    have hev : fderiv ℝ (fun z ↦ f z - g z) =ᶠ[𝓝 z₀] fun z ↦ fderiv ℝ f z - fderiv ℝ g z := by
      filter_upwards [hDo.mem_nhds hz₀_D] with z hz
      exact fderiv_fun_sub ((hf2.differentiableOn (by norm_num)).differentiableAt
        (hDo.mem_nhds hz)) ((hg2.differentiableOn (by norm_num)).differentiableAt
        (hDo.mem_nhds hz))
    rw [hev.fderiv_eq]
    exact fderiv_fun_sub
      ((hf2.fderiv_of_isOpen hDo (m := 1) (by norm_num)).differentiableOn one_ne_zero
        |>.differentiableAt (hDo.mem_nhds hz₀_D))
      ((hg2.fderiv_of_isOpen hDo (m := 1) (by norm_num)).differentiableOn one_ne_zero
        |>.differentiableAt (hDo.mem_nhds hz₀_D))
  have hH_sub : graphMeanCurvature f z₀ - graphMeanCurvature g z₀ =
      (graphAreaElement f z₀)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ f z₀) i j *
          fderiv ℝ (fderiv ℝ (fun z ↦ f z - g z)) z₀
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [graphMeanCurvature_eq_sum hf_at, graphMeanCurvature_eq_sum hg_at, harea_eq, hgrad_eq,
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hfd2_sub, sub_apply, sub_apply, mul_sub]
  have harea_pos : 0 < graphAreaElement f z₀ := graphAreaElement_pos f z₀
  have hH_le : graphMeanCurvature f z₀ - graphMeanCurvature g z₀ ≤ 0 := by
    rw [hH_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 harea_pos.le) hnonpos
  linarith [hH z₀ hz₀_D]

end PaperLib.Geometry.MeanCurvatureBernstein
