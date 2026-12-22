module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.FractionalPolarMoments
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Pointwise Fractional `p`-Laplacian Symmetrization, Hessian Identities, and Witnesses

This module establishes the symmetrization and exterior-tail cancellation identities for
`negFracPLaplacianPV` and `\mathcal{M}_r^{s,p}`, proves the general-space spherical, ball, and
nonlocal Hessian-weighted `p`-Laplace integral identities yielding `\Delta_p`, proves the full
Step-4 cancellation splitting, and provides non-vacuity witnesses in dimensions `1` and `2`.

## Main declarations

* `PDE.asympExpPLapSphere_eq_half_symm`, `PDE.asympExpPLapBall_eq_half_symm`,
  `PDE.tendsto_setIntegral_compl_ball_eq_half_symm_add`,
  `PDE.negFracPLaplacianPV_eq_half_symm_add_compl`,
  `PDE.negFracPLaplacianPV_sub_asympExpFracPLap`,
  `PDE.negFracPLaplacianPV_sub_asympExpFracPLap_eq_asympExpPLapBall`.
* `PDE.setAverage_ball_abs_inner_gradient_direction_rpow`,
  `PDE.integral_ball_abs_inner_gradient_direction_rpow_div_norm`,
  `PDE.asympExpPLapConst_mul_integral_uniformSphereMeasure_hessian`,
  `PDE.asympExpPLapConst_mul_integral_uniformSphereMeasure_hessian_eq_classicalPLaplacian`,
  `PDE.integrableOn_ball_pLaplace_hessian`,
  `PDE.asympExpPLapBall_hessian_eq`,
  `PDE.asympExpPLapBall_hessian_eq_classicalPLaplacian`,
  `PDE.integrableOn_ball_pLaplace_hessian_div_norm`,
  `PDE.asympExpFracPLapConst_mul_integral_ball_hessian`,
  `PDE.tendsto_asympExpFracPLapConst_mul_integral_ball_hessian`,
  `PDE.asympExpFracPLapConst_mul_integral_ball_hessian_eq_classicalPLaplacian`,
  `PDE.tendsto_asympExpFracPLapConst_mul_integral_annulus_hessian_eq_classicalPLaplacian`,
  `PDE.negFracPLaplacianPV_sub_asympExpFracPLap_sub_classicalPLaplacian`.

## Formalization notes

None.

## References

* Félix del Teso, María Medina, Pablo Ochoa, *Higher-order asymptotic expansions and finite
  difference schemes for the fractional p-Laplacian*, arXiv:2303.02502 (2023) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Gradient InnerProductSpace Real Topology

namespace PDE

open TauCeti TauCeti.PDE

/-! ### Symmetrization and exterior-tail cancellation identities -/

section Symmetrization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrableOn_ball_neg_iff (p : ℝ) (φ : E → ℝ) (x : E) (r : ℝ)
    (hint : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x)) (Metric.ball (0 : E) r)) :
    IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x - y) - φ x)) (Metric.ball (0 : E) r) := by
  have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun y : E ↦ -y) ⁻¹' Metric.ball (0 : E) r = Metric.ball (0 : E) r := by
    ext y; simp
  have h := hmp.integrableOn_comp_preimage (MeasurableEquiv.neg E).measurableEmbedding |>.mpr hint
  rw [hpre] at h
  simpa [Function.comp_def, sub_eq_add_neg] using h

private lemma integral_ball_J_eq_half_symm (p : ℝ) (φ : E → ℝ) (x : E) (r : ℝ)
    (hint : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x)) (Metric.ball (0 : E) r)) :
    ∫ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x) =
      (1 / 2) * ∫ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y := by
  have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (fun y : E ↦ -y) ⁻¹' Metric.ball (0 : E) r = Metric.ball (0 : E) r := by
    ext y; simp
  have heq_neg : ∫ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x + y) - φ x) =
      ∫ y in Metric.ball (0 : E) r, pLaplaceVec p (φ (x - y) - φ x) := by
    have h := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg E).measurableEmbedding
      (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x)) (Metric.ball (0 : E) r)
    rw [hpre] at h
    simpa [sub_eq_add_neg] using h.symm
  have hpt : (fun y : E ↦ ‖y‖ ^ p * symmSecondDiffPLap p φ x y) =
      fun y ↦ pLaplaceVec p (φ (x + y) - φ x) + pLaplaceVec p (φ (x - y) - φ x) := by
    ext y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [symmSecondDiffPLap_def,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) p).ne']
  rw [hpt, integral_add hint (integrableOn_ball_neg_iff p φ x r hint), ← heq_neg]
  ring

/-- Symmetrization of `\mathcal{M}_{r,1}^p[\varphi](x)` in terms of `symmSecondDiffPLap`. -/
theorem asympExpPLapSphere_eq_half_symm {p : ℝ} {φ : E → ℝ} {r : ℝ} (hr : 0 < r) (x : E)
    (hint : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
      pLaplaceVec p (φ (x + r • (u : E)) - φ x)) (uniformSphereMeasure E)) :
    asympExpPLapSphere p φ r x = asympExpPLapConst p E *
      ∫ u : Metric.sphere (0 : E) 1,
        symmSecondDiffPLap p φ x (r • (u : E)) ∂uniformSphereMeasure E := by
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) fun u hu ↦ by simpa using hu
  have hg : Measurable g := (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure E).map g = uniformSphereMeasure E :=
    (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
  have hg_val : ∀ u : Metric.sphere (0 : E) 1, (g u : E) = -(u : E) := fun _ ↦ rfl
  have hint_neg : Integrable (fun u : Metric.sphere (0 : E) 1 ↦
      pLaplaceVec p (φ (x - r • (u : E)) - φ x)) (uniformSphereMeasure E) := by
    have hcomp := (integrable_map_measure (by rw [hmap]; exact hint.aestronglyMeasurable)
      hg.aemeasurable).mp (hmap ▸ hint)
    refine hcomp.congr (ae_of_all _ fun u ↦ ?_)
    simp only [Function.comp_apply, hg_val, smul_neg, ← sub_eq_add_neg]
  have heq_neg : ∫ u : Metric.sphere (0 : E) 1,
      pLaplaceVec p (φ (x + r • (u : E)) - φ x) ∂uniformSphereMeasure E =
      ∫ u : Metric.sphere (0 : E) 1,
        pLaplaceVec p (φ (x - r • (u : E)) - φ x) ∂uniformSphereMeasure E := by
    conv_lhs => rw [← hmap]
    rw [integral_map hg.aemeasurable (by rw [hmap]; exact hint.aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp only [hg_val, smul_neg, ← sub_eq_add_neg]
  have hsum : ∫ u : Metric.sphere (0 : E) 1,
      pLaplaceVec p (φ (x + r • (u : E)) - φ x) ∂uniformSphereMeasure E =
      (1 / 2) * ∫ u : Metric.sphere (0 : E) 1,
        r ^ p * symmSecondDiffPLap p φ x (r • (u : E)) ∂uniformSphereMeasure E := by
    have hpt : (fun u : Metric.sphere (0 : E) 1 ↦
          r ^ p * symmSecondDiffPLap p φ x (r • (u : E))) =
        fun u : Metric.sphere (0 : E) 1 ↦ pLaplaceVec p (φ (x + r • (u : E)) - φ x) +
          pLaplaceVec p (φ (x - r • (u : E)) - φ x) := by
      ext u
      have hnorm : ‖r • (u : E)‖ ^ p = r ^ p := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.le]
      rw [symmSecondDiffPLap_def, hnorm, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hr p).ne']
    rw [hpt, integral_add hint hint_neg, ← heq_neg]
    ring
  rw [asympExpPLapSphere_def, hsum, integral_const_mul, kappaPLap_eq_two_mul_asympExpPLapConst]
  have hrp : r ^ p ≠ 0 := (Real.rpow_pos_of_pos hr p).ne'
  field_simp [hrp]

/-- Symmetrization of `\mathcal{M}_{r,2}^p[\varphi](x)` in terms of
`\|y\|^p D_y[\varphi](x)`. -/
theorem asympExpPLapBall_eq_half_symm {p : ℝ} {φ : E → ℝ} {r : ℝ} (x : E)
    (hint : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x)) (Metric.ball (0 : E) r)) :
    asympExpPLapBall p φ r x =
      (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) /
          ((Module.finrank ℝ E : ℝ) * r ^ p)) *
        ⨍ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y := by
  rw [asympExpPLapBall_def, setAverage_eq, integral_ball_J_eq_half_symm p φ x r hint,
    ← smul_eq_mul, smul_eq_mul, setAverage_eq, smul_eq_mul,
    kappaPLap_eq_two_mul_asympExpPLapConst]
  ring

/-- Convergence of the truncated exterior integrals `(B_\varepsilon)^c` to the symmetrized local
integral plus exterior integral on `(B_r)^c`. -/
theorem tendsto_setIntegral_compl_ball_eq_half_symm_add {s p : ℝ} {φ : E → ℝ} {r : ℝ}
    (hr : 0 < r) (x : E)
    (hint_compl : IntegrableOn (fun y : E ↦
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball (0 : E) r)ᶜ)
    (hint_ball_symm : IntegrableOn (fun y : E ↦
      symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (Metric.ball (0 : E) r))
    (hint_ball_J : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x))
      (Metric.ball (0 : E) r)) :
    Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : E) ε)ᶜ,
        pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0)
      (𝓝 ((1 / 2) * (∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) +
        ∫ y in (Metric.ball (0 : E) r)ᶜ,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + s * p
  set β : ℝ := (Module.finrank ℝ E : ℝ) - (1 - s) * p
  let f : E → ℝ := fun y ↦ pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ α
  let g : E → ℝ := fun y ↦ symmSecondDiffPLap p φ x y / ‖y‖ ^ β
  have heq_ann : ∀ ε ∈ Ioo (0 : ℝ) r, ∫ y in (Metric.ball (0 : E) ε)ᶜ, f y =
      (1 / 2) * (∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε, g y) +
        ∫ y in (Metric.ball (0 : E) r)ᶜ, f y := by
    intro ε hε
    let A : Set E := Metric.ball (0 : E) r \ Metric.ball (0 : E) ε
    have hA_meas : MeasurableSet A := isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    have hint_A : IntegrableOn f A := by
      have hJ_A : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x)) A :=
        hint_ball_J.mono_set Set.sdiff_subset
      have hbd : ∀ y ∈ A, ‖(‖y‖ ^ α)⁻¹‖ ≤ max (ε ^ (-α)) (r ^ (-α)) := fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)),
          ← Real.rpow_neg (norm_nonneg y)]
        have hy_ge : ε ≤ ‖y‖ := not_lt.mp (by simpa using hy.2)
        have hy_lt : ‖y‖ < r := by simpa using hy.1
        by_cases hα0 : 0 ≤ α
        · exact (Real.rpow_le_rpow_of_nonpos hε.1 hy_ge (neg_nonpos.mpr hα0)).trans
            (le_max_left _ _)
        · exact (Real.rpow_le_rpow (norm_nonneg y) hy_lt.le (by linarith)).trans (le_max_right _ _)
      refine (hJ_A.norm.const_mul (max (ε ^ (-α)) (r ^ (-α)))).mono'
        (((hint_ball_J.aestronglyMeasurable.mono_set Set.sdiff_subset).mul
          (measurable_norm.pow_const α).inv.aestronglyMeasurable).congr
          (ae_of_all _ fun y ↦ (div_eq_mul_inv _ _).symm))
        (ae_restrict_of_forall_mem hA_meas fun y hy ↦ ?_)
      dsimp only [f]; rw [div_eq_mul_inv, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd y hy) (norm_nonneg _)
    have hsplit : (Metric.ball (0 : E) ε)ᶜ = A ∪ (Metric.ball (0 : E) r)ᶜ := by
      ext y; simp only [A, Set.mem_sdiff, mem_compl_iff, mem_ball, dist_zero_right, mem_union,
        not_lt]
      exact ⟨fun hy ↦ (lt_or_ge ‖y‖ r).elim (fun h ↦ Or.inl ⟨h, hy⟩) Or.inr,
        fun h ↦ h.elim (fun h' ↦ h'.2) (le_trans hε.2.le)⟩
    have hdisj : Disjoint A (Metric.ball (0 : E) r)ᶜ :=
      Set.disjoint_iff.mpr fun _ hy ↦ hy.2 hy.1.1
    rw [hsplit, setIntegral_union hdisj isOpen_ball.measurableSet.compl hint_A hint_compl]
    have hmp : MeasurePreserving (fun y : E ↦ -y) volume volume := Measure.measurePreserving_neg _
    have hpreA : (fun y : E ↦ -y) ⁻¹' A = A := by ext y; simp [A]
    have hint_A_neg : IntegrableOn (fun y : E ↦ f (-y)) A := by
      have h := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg E).measurableEmbedding).mpr
        hint_A
      rwa [hpreA] at h
    have heq_neg : ∫ y in A, f y = ∫ y in A, f (-y) := by
      have h := (hmp.setIntegral_preimage_emb (MeasurableEquiv.neg E).measurableEmbedding f A).symm
      rwa [hpreA] at h
    have hsum_A : ∫ y in A, g y = (∫ y in A, f y) + ∫ y in A, f (-y) := by
      rw [← integral_add hint_A hint_A_neg]
      refine setIntegral_congr_fun hA_meas fun y hy ↦ ?_
      have hy0 : 0 < ‖y‖ := lt_of_lt_of_le hε.1 (not_lt.mp (by simpa using hy.2))
      have hpow : ‖y‖ ^ p * ‖y‖ ^ β = ‖y‖ ^ α := by
        rw [← Real.rpow_add hy0, show p + β = α by simp only [α, β]; ring]
      simp only [g, f, symmSecondDiffPLap_def, norm_neg, ← sub_eq_add_neg, div_div, hpow]; ring
    rw [← heq_neg] at hsum_A; linarith
  have htend_ann : Tendsto (fun ε : ℝ ↦ ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε, g y)
      (𝓝[>] 0) (𝓝 (∫ y in Metric.ball (0 : E) r, g y)) := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · have hg0 : g = 0 := by ext y; simp [g, Subsingleton.elim y 0]
      simp [hg0]
    · exact tendsto_integral_annulus_of_integrableOn hint_ball_symm
  exact ((htend_ann.const_mul (1 / 2)).add tendsto_const_nhds).congr'
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr) fun ε hε ↦ (heq_ann ε hε).symm)

/-- Exact symmetrized decomposition of `negFracPLaplacianPV` inside and outside `B_r`. -/
theorem negFracPLaplacianPV_eq_half_symm_add_compl {s p : ℝ} {φ : E → ℝ} {r : ℝ}
    (hr : 0 < r) (x : E)
    (hint_compl : IntegrableOn (fun y : E ↦
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball (0 : E) r)ᶜ)
    (hint_ball_symm : IntegrableOn (fun y : E ↦
      symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (Metric.ball (0 : E) r))
    (hint_ball_J : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x))
      (Metric.ball (0 : E) r)) :
    negFracPLaplacianPV s p φ x =
      (1 / 2) * (∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) +
        ∫ y in (Metric.ball (0 : E) r)ᶜ,
          pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) := by
  rw [negFracPLaplacianPV_def]
  exact (tendsto_setIntegral_compl_ball_eq_half_symm_add hr x hint_compl hint_ball_symm
    hint_ball_J).limUnder_eq

/-- Exterior-tail cancellation: subtracting `\mathcal{M}_r^{s,p}[\varphi](x)` from
`-(-\Delta)_p^s \varphi(x)` eliminates the exterior integral on `(B_r)^c` identically. -/
theorem negFracPLaplacianPV_sub_asympExpFracPLap {s p : ℝ} {φ : E → ℝ} {r : ℝ}
    (hr : 0 < r) (x : E)
    (hint_compl : IntegrableOn (fun y : E ↦
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball (0 : E) r)ᶜ)
    (hint_ball_symm : IntegrableOn (fun y : E ↦
      symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (Metric.ball (0 : E) r))
    (hint_ball_J : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x))
      (Metric.ball (0 : E) r)) :
    negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x =
      (1 / 2) * (∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
        ((p + (Module.finrank ℝ E : ℝ)) /
          (2 * p * (1 - s) * r ^ ((Module.finrank ℝ E : ℝ) + s * p))) *
          ∫ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y := by
  rw [negFracPLaplacianPV_eq_half_symm_add_compl hr x hint_compl hint_ball_symm hint_ball_J,
    asympExpFracPLap_def, integral_ball_J_eq_half_symm p φ x r hint_ball_J]
  set I_ball := ∫ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y
  set I_symm := ∫ y in Metric.ball (0 : E) r,
    symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)
  set I_tail := ∫ y in (Metric.ball (0 : E) r)ᶜ,
    pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Rewriting the ball error term of `negFracPLaplacianPV_sub_asympExpFracPLap` directly in
terms of `\mathcal{M}_{r,2}^p[\varphi](x)`. -/
theorem negFracPLaplacianPV_sub_asympExpFracPLap_eq_asympExpPLapBall (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s ≠ 1) (hp0 : p ≠ 0) (hp1 : -1 < p) {φ : E → ℝ} {r : ℝ} (hr : 0 < r) (x : E)
    (hint_compl : IntegrableOn (fun y : E ↦
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball (0 : E) r)ᶜ)
    (hint_ball_symm : IntegrableOn (fun y : E ↦
      symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (Metric.ball (0 : E) r))
    (hint_ball_J : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x))
      (Metric.ball (0 : E) r)) :
    negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x =
      (1 / 2) * (∫ y in Metric.ball (0 : E) r,
          symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
        (2 * asympExpFracPLapConst s p E)⁻¹ *
          asympExpPLapBall p φ r x * r ^ (p * (1 - s)) := by
  rw [negFracPLaplacianPV_sub_asympExpFracPLap hr x hint_compl hint_ball_symm hint_ball_J,
    asympExpPLapBall_eq_half_symm x hint_ball_J]
  set d : ℕ := Module.finrank ℝ E
  set σ : ℝ := (volume : Measure E).toSphere.real Set.univ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hvol : (volume : Measure E).real (Metric.ball (0 : E) r) = (r ^ (d : ℝ) / d) * σ :=
    volume_real_ball_eq_toSphere_mul_rpow hd hr
  have hint_avg : ∫ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y =
      ((r ^ (d : ℝ) / d) * σ) *
        ⨍ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y := by
    have h := MeasureTheory.setAverage_eq (volume : Measure E)
      (fun y ↦ ‖y‖ ^ p * symmSecondDiffPLap p φ x y) (Metric.ball (0 : E) r)
    have hvol_ne : (volume : Measure E).real (Metric.ball (0 : E) r) ≠ 0 := by
      rw [hvol]; exact mul_ne_zero (div_ne_zero (Real.rpow_pos_of_pos hr d).ne' hd_pos.ne')
        (toSphere_real_univ_pos hd).ne'
    rw [h, ← hvol, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvol_ne, one_mul]
  rw [hint_avg, asympExpFracPLapConst_def, asympExpPLapConst_def]
  have hμ_ne : unitSphereProjMoment E p ≠ 0 := unitSphereProjMoment_ne_zero hd hp1
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs₁.symm
  have hr_pow : r ^ (d : ℝ) / r ^ ((d : ℝ) + s * p) = r ^ (p * (1 - s)) / r ^ p := by
    rw [Real.rpow_add hr, show p * (1 - s) = p + -(s * p) by ring, Real.rpow_add hr,
      Real.rpow_neg hr.le]
    field_simp [(Real.rpow_pos_of_pos hr d).ne', (Real.rpow_pos_of_pos hr (s * p)).ne',
      (Real.rpow_pos_of_pos hr p).ne']
  have hsig : σ ≠ 0 := (toSphere_real_univ_pos hd).ne'
  have hterm : ((p + (d : ℝ)) / (2 * p * (1 - s) * r ^ ((d : ℝ) + s * p))) *
        (((r ^ (d : ℝ) / d) * σ) *
          ⨍ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y) =
      (2 * (1 / (p * (1 - s)) * (σ * unitSphereProjMoment E p))⁻¹)⁻¹ *
        (((p + (d : ℝ)) * (unitSphereProjMoment E p)⁻¹ / ((d : ℝ) * r ^ p)) *
          ⨍ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y) *
        r ^ (p * (1 - s)) := by
    calc ((p + (d : ℝ)) / (2 * p * (1 - s) * r ^ ((d : ℝ) + s * p))) *
          (((r ^ (d : ℝ) / d) * σ) *
            ⨍ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y)
        = ((p + (d : ℝ)) * σ / (2 * p * (1 - s) * d)) *
            (r ^ (d : ℝ) / r ^ ((d : ℝ) + s * p)) *
            ⨍ y in Metric.ball (0 : E) r, ‖y‖ ^ p * symmSecondDiffPLap p φ x y := by
          field_simp [hd_pos.ne', h1s, hp0, (Real.rpow_pos_of_pos hr ((d : ℝ) + s * p)).ne']
      _ = _ := by
        rw [hr_pow]; field_simp [hd_pos.ne', hμ_ne, h1s, hp0, hsig, (Real.rpow_pos_of_pos hr p).ne']
  rw [hterm]

end Symmetrization

/-! ### Hessian weighted integral identities for `\Delta_p` -/

section HessianIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Gradient specialization of `setAverage_ball_abs_inner_direction_rpow`. -/
theorem setAverage_ball_abs_inner_gradient_direction_rpow (hd : 1 ≤ Module.finrank ℝ E)
    (φ : E → ℝ) {x : E} {α r : ℝ} (hα : -1 < α) (hgrad : α ≤ 0 → ∇ φ x ≠ 0) (hr : 0 < r) :
    ⨍ y in Metric.ball (0 : E) r, |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α =
      unitSphereProjMoment E α * ‖∇ φ x‖ ^ α :=
  setAverage_ball_abs_inner_direction_rpow hd hα hgrad hr

/-- Gradient specialization of `integral_ball_abs_inner_direction_rpow_div_norm`. -/
theorem integral_ball_abs_inner_gradient_direction_rpow_div_norm (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 0 < p) (φ : E → ℝ) {x : E} {α r : ℝ} (hα : -1 < α)
    (hgrad : α ≤ 0 → ∇ φ x ≠ 0) (hr : 0 < r) :
    ∫ y in Metric.ball (0 : E) r,
        |⟪∇ φ x, ‖y‖⁻¹ • y⟫_ℝ| ^ α / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p) =
      (((volume : Measure E).toSphere.real Set.univ * unitSphereProjMoment E α) /
          ((1 - s) * p)) * ‖∇ φ x‖ ^ α * r ^ ((1 - s) * p) :=
  integral_ball_abs_inner_direction_rpow_div_norm hd hs₁ hp hα hgrad hr

omit [MeasurableSpace E] [BorelSpace E] in
private lemma trace_eq_sum_single_inner_conj {d : ℕ} (f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (H : E →L[ℝ] E) :
    LinearMap.trace ℝ E H.toLinearMap =
      ∑ i : Fin d, ⟪(f.toContinuousLinearMap ∘L H ∘L f.symm.toContinuousLinearMap)
        (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
  let H' := f.toContinuousLinearMap ∘L H ∘L f.symm.toContinuousLinearMap
  have hconj : H'.toLinearMap = f.toLinearEquiv.conj H.toLinearMap := by ext x; rfl
  rw [← LinearMap.trace_conj' H.toLinearMap f.toLinearEquiv, ← hconj,
    LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_comm]; simp [H', EuclideanSpace.basisFun_apply]

private lemma unitSphereProjMoment_eq_euclidean {d : ℕ}
    (f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (hd : 1 ≤ d) (α : ℝ) :
    unitSphereProjMoment E α = unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) α := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hfe₀ : ‖f.symm e₀‖ = 1 := by simpa using he₀
  rw [unitSphereProjMoment_eq_integral hfe₀ α, unitSphereProjMoment_eq_integral he₀ α]
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  have hmap : (uniformSphereMeasure E).map g = uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
    f.map_uniformSphereMeasure
  have hm : AEStronglyMeasurable
      (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        |⟪e₀, (w : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ α)
      ((uniformSphereMeasure E).map g) :=
    ((continuous_const.inner continuous_subtypeVal).abs.measurable.pow_const
      α).aestronglyMeasurable
  rw [← hmap, integral_map hg.aemeasurable hm]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  change |⟪f.symm e₀, (u : E)⟫_ℝ| ^ α = |⟪e₀, f (u : E)⟫_ℝ| ^ α
  rw [← f.inner_map_map (f.symm e₀) (u : E)]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
private lemma trace_eq_inner_of_finrank_eq_one (hd : Module.finrank ℝ E = 1) {e : E}
    (he : ‖e‖ = 1) (H : E →L[ℝ] E) :
    LinearMap.trace ℝ E H.toLinearMap = ⟪H e, e⟫_ℝ := by
  obtain ⟨f, hf⟩ :=
    TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval (𝕜 := ℝ) e ⟨0, by omega⟩
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hf
  have hfe : f e = EuclideanSpace.single ⟨0, by omega⟩ 1 := by
    refine ext_inner_right ℝ fun y ↦ ?_
    calc ⟪f e, y⟫_ℝ = ⟪e, f.symm y⟫_ℝ := by rw [← f.inner_map_map, f.apply_symm_apply]
      _ = ‖e‖ * f (f.symm y) ⟨0, by omega⟩ := hf _
      _ = y ⟨0, by omega⟩ := by rw [he, one_mul, f.apply_symm_apply]
      _ = ⟪EuclideanSpace.single ⟨0, by omega⟩ 1, y⟫_ℝ := by
        simp [EuclideanSpace.inner_single_left]
  rw [trace_eq_sum_single_inner_conj f H]
  have hfin : (Finset.univ : Finset (Fin (Module.finrank ℝ E))) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, true_iff]; omega
  rw [hfin, Finset.sum_singleton]
  simp only [ContinuousLinearMap.comp_apply, ← hfe]
  change ⟪f (H (f.symm (f e))), f e⟫_ℝ = ⟪H e, e⟫_ℝ
  rw [f.symm_apply_apply, f.inner_map_map]

private lemma integral_uniformSphereMeasure_hessian_one_zero (hd : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (H : E →L[ℝ] E) (hv : p < 2 → (0 : E) ≠ 0) :
    asympExpPLapConst p E * ∫ u : Metric.sphere (0 : E) 1,
        (p - 1) * |⟪(0 : E), (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ
      ∂uniformSphereMeasure E =
      ‖(0 : E)‖ ^ (p - 2) * LinearMap.trace ℝ E H.toLinearMap +
        (p - 2) * ‖(0 : E)‖ ^ (p - 4) * ⟪H 0, 0⟫_ℝ := by
  have hp2 : 2 ≤ p := not_lt.mp fun h ↦ hv h rfl
  rcases eq_or_lt_of_le hp2 with rfl | hp2'
  · rcases lt_or_eq_of_le hd with hd2 | hd1
    · set d : ℕ := Module.finrank ℝ E
      obtain ⟨f, _⟩ :=
        TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval (𝕜 := ℝ) (0 : E) ⟨0, by omega⟩
      let H' := f.toContinuousLinearMap ∘L H ∘L f.symm.toContinuousLinearMap
      let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
        Subtype.map f fun x hx ↦ by simpa using hx
      have hg : Measurable g := f.continuous.measurable.subtype_map _
      have hmap := f.map_uniformSphereMeasure
      have hm : AEStronglyMeasurable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            ⟪H' (w : EuclideanSpace ℝ (Fin d)), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ)
          ((uniformSphereMeasure E).map g) :=
        ((H'.continuous.comp continuous_subtypeVal).inner
          continuous_subtypeVal).measurable.aestronglyMeasurable
      have hpull : ∫ u : Metric.sphere (0 : E) 1, ⟪H (u : E), (u : E)⟫_ℝ ∂uniformSphereMeasure E =
          ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            ⟪H' (w : EuclideanSpace ℝ (Fin d)), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ
            ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
        rw [← hmap, integral_map hg.aemeasurable hm]
        exact integral_congr_ae (ae_of_all _ fun u ↦ by
          change ⟪H (u : E), (u : E)⟫_ℝ = ⟪H' (f (u : E)), f (u : E)⟫_ℝ; simp [H', f.inner_map_map])
      have hquad := integral_euclidean_rpow_mul_quad (d := d) hd2 (by norm_num : (1 : ℝ) < 2) H'
      simp only [sub_self, Real.rpow_zero, one_mul, zero_mul, add_zero] at hquad; norm_num at hquad
      have hmom := unitSphereProjMoment_eq_euclidean f hd 2
      have hmom_ne : unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) 2 ≠ 0 := by
        rw [← hmom]; exact unitSphereProjMoment_ne_zero hd (by norm_num)
      simp only [inner_zero_left, abs_zero, sub_self, Real.rpow_zero, mul_one, one_mul,
        norm_zero, map_zero, inner_zero_right, mul_zero, add_zero]; norm_num
      rw [hpull, hquad, ← trace_eq_sum_single_inner_conj f H, asympExpPLapConst_def, hmom,
        ← mul_assoc, inv_mul_cancel₀ hmom_ne, one_mul]
    · have hd1' : Module.finrank ℝ E = 1 := hd1.symm
      have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
      obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
      have hconst : (fun u : Metric.sphere (0 : E) 1 ↦ ⟪H (u : E), (u : E)⟫_ℝ) =
          fun _ ↦ ⟪H e, e⟫_ℝ := by
        ext u; rcases sphere_eq_pair_of_finrank_eq_one hd1' he u with h | h <;>
          simp [h, map_neg, inner_neg_left, inner_neg_right]
      simp only [inner_zero_left, abs_zero, sub_self, Real.rpow_zero, mul_one, one_mul,
        norm_zero, map_zero, inner_zero_right, mul_zero, add_zero]; norm_num
      rw [hconst, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
        one_mul, asympExpPLapConst_eq_one_of_finrank_eq_one hd1' 2, one_mul,
        trace_eq_inner_of_finrank_eq_one hd1' he H]
  · simp [Real.zero_rpow (sub_pos.mpr hp2').ne']

private lemma integral_uniformSphereMeasure_hessian_one_ne_zero (hd : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 1 < p) {v : E} (hv0 : v ≠ 0) (H : E →L[ℝ] E) :
    asympExpPLapConst p E * ∫ u : Metric.sphere (0 : E) 1,
        (p - 1) * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ
      ∂uniformSphereMeasure E =
      ‖v‖ ^ (p - 2) * LinearMap.trace ℝ E H.toLinearMap +
        (p - 2) * ‖v‖ ^ (p - 4) * ⟪H v, v⟫_ℝ := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hpow4 : ‖v‖ ^ (p - 4) * ‖v‖ ^ 2 = ‖v‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_add hvn]; congr 1; push_cast; ring
  rcases lt_or_eq_of_le hd with hd2 | hd1
  · set d : ℕ := Module.finrank ℝ E
    let i₀ : Fin d := ⟨0, by omega⟩
    obtain ⟨f, hf⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval (𝕜 := ℝ) v i₀
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hf
    have hfv : f v = ‖v‖ • EuclideanSpace.single i₀ 1 := ext_inner_right ℝ fun y ↦ by
      calc ⟪f v, y⟫_ℝ = ⟪v, f.symm y⟫_ℝ := by rw [← f.inner_map_map, f.apply_symm_apply]
        _ = ‖v‖ * y i₀ := by rw [hf, f.apply_symm_apply]
        _ = ⟪‖v‖ • EuclideanSpace.single i₀ 1, y⟫_ℝ := by
          simp [real_inner_smul_left, EuclideanSpace.inner_single_left]
    let H' : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      f.toContinuousLinearMap ∘L H ∘L f.symm.toContinuousLinearMap
    let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Subtype.map f fun x hx ↦ by simpa using hx
    have hg : Measurable g := f.continuous.measurable.subtype_map _
    have hmap : (uniformSphereMeasure E).map g =
        uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := f.map_uniformSphereMeasure
    have hm : AEStronglyMeasurable (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ‖v‖ ^ (p - 2) * ((p - 1) * (|(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            ⟪H' (w : EuclideanSpace ℝ (Fin d)), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ)))
        ((uniformSphereMeasure E).map g) :=
      (((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i₀).comp
        continuous_subtypeVal).abs.measurable.pow_const _ |>.mul
        ((H'.continuous.comp continuous_subtypeVal).inner
          continuous_subtypeVal).measurable).const_mul _).const_mul _).aestronglyMeasurable
    have hpull : ∫ u : Metric.sphere (0 : E) 1,
          (p - 1) * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ
        ∂uniformSphereMeasure E =
        ‖v‖ ^ (p - 2) * ((p - 1) * ∫ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          |(w : EuclideanSpace ℝ (Fin d)) i₀| ^ (p - 2) *
            ⟪H' (w : EuclideanSpace ℝ (Fin d)), (w : EuclideanSpace ℝ (Fin d))⟫_ℝ
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
      rw [← integral_const_mul, ← integral_const_mul, ← hmap, integral_map hg.aemeasurable hm]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      change (p - 1) * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ =
        ‖v‖ ^ (p - 2) * ((p - 1) * (|(f (u : E)) i₀| ^ (p - 2) * ⟪H' (f (u : E)), f (u : E)⟫_ℝ))
      have hH : ⟪H' (f (u : E)), f (u : E)⟫_ℝ = ⟪H (u : E), (u : E)⟫_ℝ := by
        simp [H', f.inner_map_map]
      rw [hf (u : E), abs_mul, abs_of_nonneg hvn.le, Real.mul_rpow hvn.le (abs_nonneg _), hH]; ring
    have hHv : ⟪H v, v⟫_ℝ = ‖v‖ ^ 2 *
        ⟪H' (EuclideanSpace.single i₀ 1), EuclideanSpace.single i₀ 1⟫_ℝ := by
      have h1 : ⟪H v, v⟫_ℝ = ⟪H' (f v), f v⟫_ℝ := by simp [H', f.inner_map_map]
      rw [h1, hfv, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hmom : unitSphereProjMoment E p = unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p :=
      unitSphereProjMoment_eq_euclidean f hd p
    have hmom_ne : unitSphereProjMoment (EuclideanSpace ℝ (Fin d)) p ≠ 0 := by
      rw [← hmom]; exact unitSphereProjMoment_ne_zero hd (by linarith)
    rw [hpull, integral_euclidean_rpow_mul_quad (d := d) hd2 hp H',
      ← trace_eq_sum_single_inner_conj f H, asympExpPLapConst_def, hmom, hHv, ← hpow4]
    field_simp [hmom_ne]; ring
  · have hd1' : Module.finrank ℝ E = 1 := hd1.symm
    let e : E := ‖v‖⁻¹ • v
    have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hvn.ne']
    have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hvn.ne']
    have hconst : (fun u : Metric.sphere (0 : E) 1 ↦
          (p - 1) * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ) =
        fun _ ↦ (p - 1) * ‖v‖ ^ (p - 2) * ⟪H e, e⟫_ℝ := by
      ext u; rcases sphere_eq_pair_of_finrank_eq_one hd1' he u with h | h <;> conv_lhs =>
        rw [h, hv_eq]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
          abs_of_nonneg hvn.le]
      · rw [inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
          mul_one, abs_neg, abs_of_nonneg hvn.le, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
    rw [hconst, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul, asympExpPLapConst_eq_one_of_finrank_eq_one hd1' p, one_mul,
      trace_eq_inner_of_finrank_eq_one hd1' he H]
    have hHv : ⟪H v, v⟫_ℝ = ‖v‖ ^ 2 * ⟪H e, e⟫_ℝ := by
      conv_lhs => rw [hv_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hHv, ← hpow4]; ring

private lemma integral_uniformSphereMeasure_hessian_one (hd : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 1 < p) (v : E) (H : E →L[ℝ] E) (hv : p < 2 → v ≠ 0) :
    asympExpPLapConst p E * ∫ u : Metric.sphere (0 : E) 1,
        (p - 1) * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ
      ∂uniformSphereMeasure E =
      ‖v‖ ^ (p - 2) * LinearMap.trace ℝ E H.toLinearMap +
        (p - 2) * ‖v‖ ^ (p - 4) * ⟪H v, v⟫_ℝ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact integral_uniformSphereMeasure_hessian_one_zero hd H hv
  · exact integral_uniformSphereMeasure_hessian_one_ne_zero hd hp hv0 H

/-- Exact spherical Hessian identity for arbitrary `v : E`, `H : E →L[ℝ] E`, and `0 \le r`. -/
theorem asympExpPLapConst_mul_integral_uniformSphereMeasure_hessian
    (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 1 < p) (v : E) (H : E →L[ℝ] E)
    (hv : p < 2 → v ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    asympExpPLapConst p E * ∫ u : Metric.sphere (0 : E) 1,
        (p - 1) * |⟪v, r • (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (r • (u : E)), r • (u : E)⟫_ℝ
      ∂uniformSphereMeasure E =
      (‖v‖ ^ (p - 2) * LinearMap.trace ℝ E H.toLinearMap +
        (p - 2) * ‖v‖ ^ (p - 4) * ⟪H v, v⟫_ℝ) * r ^ p := by
  rcases eq_or_lt_of_le hr with rfl | hr0
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hrp : r ^ (p - 2) * r ^ 2 = r ^ p := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]; congr 1; push_cast; ring
    have heq : (fun u : Metric.sphere (0 : E) 1 ↦
          (p - 1) * |⟪v, r • (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (r • (u : E)), r • (u : E)⟫_ℝ) =
        fun u : Metric.sphere (0 : E) 1 ↦
          r ^ p * ((p - 1) * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ) := by
      ext u; rw [real_inner_smul_right, abs_mul, abs_of_nonneg hr0.le,
        Real.mul_rpow hr0.le (abs_nonneg _), map_smul, real_inner_smul_left,
        real_inner_smul_right, ← hrp]; ring
    rw [heq, integral_const_mul, mul_left_comm,
      integral_uniformSphereMeasure_hessian_one hd hp v H hv, mul_comm]

/-- Specialization of `asympExpPLapConst_mul_integral_uniformSphereMeasure_hessian` to
`v = \nabla\varphi(x)` and `H = \mathrm{hessianOperator}\,\varphi\,x`, yielding
`\Delta_p \varphi(x) r^p`. -/
theorem asympExpPLapConst_mul_integral_uniformSphereMeasure_hessian_eq_classicalPLaplacian
    (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 1 < p) (φ : E → ℝ) (x : E)
    (hgrad : p < 2 → ∇ φ x ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    asympExpPLapConst p E * ∫ u : Metric.sphere (0 : E) 1,
        (p - 1) * |⟪∇ φ x, r • (u : E)⟫_ℝ| ^ (p - 2) *
          ⟪hessianOperator φ x (r • (u : E)), r • (u : E)⟫_ℝ
      ∂uniformSphereMeasure E = classicalPLaplacian p φ x * r ^ p := by
  rw [asympExpPLapConst_mul_integral_uniformSphereMeasure_hessian hd hp _ _ hgrad hr,
    classicalPLaplacian_eq_trace_add, infinityLaplacian_def]

private lemma pLaplace_hessian_ae_polar [Nontrivial E] (p : ℝ) (v : E) (H : E →L[ℝ] E) (q : ℝ) :
    (fun y : E ↦ ((p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ) * ‖y‖ ^ q) =ᵐ[volume]
      fun y ↦ ((p - 1) * |⟪v, ‖y‖⁻¹ • y⟫_ℝ| ^ (p - 2) * ⟪H (‖y‖⁻¹ • y), ‖y‖⁻¹ • y⟫_ℝ) *
        ‖y‖ ^ (p + q) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hpow : ‖y‖ ^ (p + q) = ‖y‖ ^ (p - 2) * ‖y‖ ^ 2 * ‖y‖ ^ q := by
    rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hyn, ← Real.rpow_add hyn]
    congr 1; push_cast; ring
  simp only [real_inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr hyn.le),
    Real.mul_rpow (inv_nonneg.mpr hyn.le) (abs_nonneg _), map_smul, real_inner_smul_left,
    Real.inv_rpow hyn.le, hpow]
  field_simp [(Real.rpow_pos_of_pos hyn (p - 2)).ne', hyn.ne']

omit [FiniteDimensional ℝ E] in
private lemma measurable_pLaplace_hessian_unit (p : ℝ) (v : E) (H : E →L[ℝ] E) :
    Measurable fun w : E ↦ (p - 1) * |⟪v, w⟫_ℝ| ^ (p - 2) * ⟪H w, w⟫_ℝ :=
  (measurable_const.mul ((continuous_const.inner continuous_id).abs.measurable.pow_const _)).mul
    (H.continuous.inner continuous_id).measurable

private lemma integrableOn_ball_pLaplace_hessian_rpow (hd : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 1 < p) (v : E) (H : E →L[ℝ] E) (hv : p < 2 → v ≠ 0) {r : ℝ} (hr : 0 < r)
    {q : ℝ} (hq : -(Module.finrank ℝ E : ℝ) < p + q) :
    IntegrableOn (fun y : E ↦ ((p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ) * ‖y‖ ^ q)
      (Metric.ball (0 : E) r) volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  exact (integrableOn_ball_radial_mul_unit hd (measurable_pLaplace_hessian_unit p v H)
    (integrable_pLaplace_hessian_uniformSphereMeasure hd hp v H hv) hr hq).congr
    (ae_restrict_of_ae (pLaplace_hessian_ae_polar p v H q).symm)

private lemma integral_ball_pLaplace_hessian_rpow (hd : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 1 < p) (v : E) (H : E →L[ℝ] E) (hv : p < 2 → v ≠ 0) {r : ℝ} (hr : 0 < r)
    {q : ℝ} (hq : -(Module.finrank ℝ E : ℝ) < p + q) :
    ∫ y in Metric.ball (0 : E) r, ((p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ) * ‖y‖ ^ q =
      (volume : Measure E).toSphere.real Set.univ *
        (r ^ ((Module.finrank ℝ E : ℝ) + (p + q)) / ((Module.finrank ℝ E : ℝ) + (p + q))) *
        ∫ u : Metric.sphere (0 : E) 1,
          (p - 1) * |⟪v, (u : E)⟫_ℝ| ^ (p - 2) * ⟪H (u : E), (u : E)⟫_ℝ
          ∂uniformSphereMeasure E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  rw [setIntegral_congr_ae isOpen_ball.measurableSet
      ((pLaplace_hessian_ae_polar p v H q).mono fun y hy _ ↦ hy),
    integral_ball_radial_mul_unit hd (measurable_pLaplace_hessian_unit p v H)
      (integrable_pLaplace_hessian_uniformSphereMeasure hd hp v H hv) hr hq]

/-- Integrability of `y \mapsto (p - 1) |\langle v, y \rangle|^{p - 2} \langle H y, y \rangle`
on `B_r`. -/
theorem integrableOn_ball_pLaplace_hessian (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 1 < p)
    (v : E) (H : E →L[ℝ] E) (hv : p < 2 → v ≠ 0) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : E ↦ (p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ)
      (Metric.ball (0 : E) r) volume := by
  simpa [Real.rpow_zero] using integrableOn_ball_pLaplace_hessian_rpow hd hp v H hv hr (q := 0)
    (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg _)) (by linarith : (0 : ℝ) < p + 0))

/-- Exact ball-average Hessian identity for arbitrary `v : E`, `H : E →L[ℝ] E`, and `0 < r`. -/
theorem asympExpPLapBall_hessian_eq (hd : 1 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 1 < p)
    (v : E) (H : E →L[ℝ] E) (hv : p < 2 → v ≠ 0) {r : ℝ} (hr : 0 < r) :
    (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) / (Module.finrank ℝ E : ℝ)) *
        ⨍ y in Metric.ball (0 : E) r, (p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ =
      (‖v‖ ^ (p - 2) * LinearMap.trace ℝ E H.toLinearMap +
        (p - 2) * ‖v‖ ^ (p - 4) * ⟪H v, v⟫_ℝ) * r ^ p := by
  have hint_eq := integral_ball_pLaplace_hessian_rpow hd hp v H hv hr (q := 0)
    (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg _)) (by linarith : (0 : ℝ) < p + 0))
  simp only [Real.rpow_zero, mul_one, add_zero] at hint_eq
  rw [setAverage_eq, hint_eq, volume_real_ball_eq_toSphere_mul_rpow hd hr, smul_eq_mul,
    Real.rpow_add hr, ← integral_uniformSphereMeasure_hessian_one hd hp v H hv]
  have hd_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr hd
  have hsig : (volume : Measure E).toSphere.real Set.univ ≠ 0 := (toSphere_real_univ_pos hd).ne'
  have hrd : r ^ (Module.finrank ℝ E : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hpd : p + (Module.finrank ℝ E : ℝ) ≠ 0 := by positivity
  field_simp [hd_pos.ne', hsig, hrd, hpd]; ring

/-- Gradient specialization of `asympExpPLapBall_hessian_eq`. -/
theorem asympExpPLapBall_hessian_eq_classicalPLaplacian (hd : 1 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : 1 < p) (φ : E → ℝ) (x : E) (hgrad : p < 2 → ∇ φ x ≠ 0) {r : ℝ} (hr : 0 < r) :
    (((p + (Module.finrank ℝ E : ℝ)) * asympExpPLapConst p E) / (Module.finrank ℝ E : ℝ)) *
        ⨍ y in Metric.ball (0 : E) r,
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ =
      classicalPLaplacian p φ x * r ^ p := by
  rw [asympExpPLapBall_hessian_eq hd hp _ _ hgrad hr, classicalPLaplacian_eq_trace_add,
    infinityLaplacian_def]

/-- Integrability of
`y \mapsto (p - 1) |\langle v, y \rangle|^{p - 2} \langle H y, y \rangle / \|y\|^{d + sp}`
on `B_r` for `0 < s < 1`, `1 < p`. -/
theorem integrableOn_ball_pLaplace_hessian_div_norm (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p) (v : E) (H : E →L[ℝ] E) (hv : p < 2 → v ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y : E ↦
        (p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball (0 : E) r) volume := by
  have hβ : -(Module.finrank ℝ E : ℝ) < p + -((Module.finrank ℝ E : ℝ) + s * p) := by
    have : 0 < p * (1 - s) := mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hs₁); linarith
  exact (integrableOn_ball_pLaplace_hessian_rpow hd hp v H hv hr hβ).congr
    (ae_of_all _ fun y ↦ by dsimp only; rw [Real.rpow_neg (norm_nonneg y), ← div_eq_mul_inv])

/-- Exact nonlocal Hessian identity for arbitrary `v : E`, `H : E →L[ℝ] E`, `s < 1`,
`1 < p`, and `0 < r`. -/
theorem asympExpFracPLapConst_mul_integral_ball_hessian (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p) (v : E) (H : E →L[ℝ] E) (hv : p < 2 → v ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    asympExpFracPLapConst s p E * ∫ y in Metric.ball (0 : E) r,
        (p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) =
      (‖v‖ ^ (p - 2) * LinearMap.trace ℝ E H.toLinearMap +
        (p - 2) * ‖v‖ ^ (p - 4) * ⟪H v, v⟫_ℝ) * r ^ (p * (1 - s)) := by
  have hβ : -(Module.finrank ℝ E : ℝ) < p + -((Module.finrank ℝ E : ℝ) + s * p) := by
    have : 0 < p * (1 - s) := mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hs₁); linarith
  have heq : (fun y : E ↦
        (p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p)) =
      fun y : E ↦ ((p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ) *
        ‖y‖ ^ (-((Module.finrank ℝ E : ℝ) + s * p)) := by
    ext y; rw [div_eq_mul_inv, Real.rpow_neg (norm_nonneg y)]
  rw [heq, integral_ball_pLaplace_hessian_rpow hd hp v H hv hr hβ,
    show (Module.finrank ℝ E : ℝ) + (p + -((Module.finrank ℝ E : ℝ) + s * p)) = p * (1 - s)
      by ring,
    ← integral_uniformSphereMeasure_hessian_one hd hp v H hv, asympExpFracPLapConst_def,
    asympExpPLapConst_def]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs₁.ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hsig : (volume : Measure E).toSphere.real Set.univ ≠ 0 := (toSphere_real_univ_pos hd).ne'
  have hμ : unitSphereProjMoment E p ≠ 0 := unitSphereProjMoment_ne_zero hd (by linarith)
  field_simp [h1s, hp0, hsig, hμ]

/-- Principal-value annulus limit for `asympExpFracPLapConst_mul_integral_ball_hessian`. -/
theorem tendsto_asympExpFracPLapConst_mul_integral_ball_hessian (hd : 1 ≤ Module.finrank ℝ E)
    {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p) (v : E) (H : E →L[ℝ] E) (hv : p < 2 → v ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ asympExpFracPLapConst s p E *
        ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          (p - 1) * |⟪v, y⟫_ℝ| ^ (p - 2) * ⟪H y, y⟫_ℝ /
            ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0)
      (𝓝 ((‖v‖ ^ (p - 2) * LinearMap.trace ℝ E H.toLinearMap +
        (p - 2) * ‖v‖ ^ (p - 4) * ⟪H v, v⟫_ℝ) * r ^ (p * (1 - s)))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have ht := (tendsto_integral_annulus_of_integrableOn
    (integrableOn_ball_pLaplace_hessian_div_norm hd hs₁ hp v H hv hr)).const_mul
    (asympExpFracPLapConst s p E)
  rwa [asympExpFracPLapConst_mul_integral_ball_hessian hd hs₁ hp v H hv hr] at ht

/-- Gradient/Hessian specialization of `asympExpFracPLapConst_mul_integral_ball_hessian`, yielding
`\Delta_p \varphi(x) r^{p(1-s)}`. -/
theorem asympExpFracPLapConst_mul_integral_ball_hessian_eq_classicalPLaplacian
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p) (φ : E → ℝ) (x : E)
    (hgrad : p < 2 → ∇ φ x ≠ 0) {r : ℝ} (hr : 0 < r) :
    asympExpFracPLapConst s p E * ∫ y in Metric.ball (0 : E) r,
        (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) =
      classicalPLaplacian p φ x * r ^ (p * (1 - s)) := by
  rw [asympExpFracPLapConst_mul_integral_ball_hessian hd hs₁ hp _ _ hgrad hr,
    classicalPLaplacian_eq_trace_add, infinityLaplacian_def]

/-- Principal-value annulus limit specialization for `\Delta_p \varphi(x) r^{p(1-s)}`. -/
theorem tendsto_asympExpFracPLapConst_mul_integral_annulus_hessian_eq_classicalPLaplacian
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p) (φ : E → ℝ) (x : E)
    (hgrad : p < 2 → ∇ φ x ≠ 0) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ asympExpFracPLapConst s p E *
        ∫ y in Metric.ball (0 : E) r \ Metric.ball (0 : E) ε,
          (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ /
            ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 (classicalPLaplacian p φ x * r ^ (p * (1 - s)))) := by
  have ht := tendsto_asympExpFracPLapConst_mul_integral_ball_hessian hd hs₁ hp
    (∇ φ x) (hessianOperator φ x) hgrad hr
  rwa [← infinityLaplacian_def, ← classicalPLaplacian_eq_trace_add] at ht

/-- Complete cancellation splitting of
`negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x` into the interior Taylor-remainder
integral and the ball expansion error `\mathcal{M}_{r,2}^p[\varphi](x) - \Delta_p \varphi(x)`. -/
theorem negFracPLaplacianPV_sub_asympExpFracPLap_sub_classicalPLaplacian
    (hd : 1 ≤ Module.finrank ℝ E) {s p : ℝ} (hs₁ : s < 1) (hp : 1 < p)
    {φ : E → ℝ} {r : ℝ} (hr : 0 < r) (x : E) (hgrad : p < 2 → ∇ φ x ≠ 0)
    (hint_compl : IntegrableOn (fun y : E ↦
      pLaplaceVec p (φ (x + y) - φ x) / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p))
      (Metric.ball (0 : E) r)ᶜ)
    (hint_ball_symm : IntegrableOn (fun y : E ↦
      symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (Metric.ball (0 : E) r))
    (hint_ball_J : IntegrableOn (fun y : E ↦ pLaplaceVec p (φ (x + y) - φ x))
      (Metric.ball (0 : E) r)) :
    negFracPLaplacianPV s p φ x - asympExpFracPLap s p φ r x =
      (1 / 2) * (∫ y in Metric.ball (0 : E) r,
          (symmSecondDiffPLap p φ x y -
            (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p) /
            ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) -
        (2 * asympExpFracPLapConst s p E)⁻¹ *
          (asympExpPLapBall p φ r x - classicalPLaplacian p φ x) * r ^ (p * (1 - s)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : -1 < p := by linarith
  rw [negFracPLaplacianPV_sub_asympExpFracPLap_eq_asympExpPLapBall hd hs₁.ne hp0 hp1 hr x
    hint_compl hint_ball_symm hint_ball_J]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hd
  have hpow_ae : ∀ᵐ y ∂(volume : Measure E),
      ‖y‖ ^ p * ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p) =
        ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with y hy
    rw [← Real.rpow_add (norm_pos_iff.mpr hy)]; congr 1; ring
  have hint_hess : IntegrableOn (fun y : E ↦
      ((p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p) /
        ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p))
      (Metric.ball (0 : E) r) := by
    refine (integrableOn_ball_pLaplace_hessian_div_norm hd hs₁ hp (∇ φ x)
      (hessianOperator φ x) hgrad hr).congr (ae_restrict_of_ae ?_)
    filter_upwards [hpow_ae] with y hy; rw [div_div, hy]
  have hhess_val : (1 / 2) * (∫ y in Metric.ball (0 : E) r,
        ((p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p) /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) =
      (2 * asympExpFracPLapConst s p E)⁻¹ * classicalPLaplacian p φ x * r ^ (p * (1 - s)) := by
    have heq : ∫ y in Metric.ball (0 : E) r,
          ((p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p) /
            ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p) =
        ∫ y in Metric.ball (0 : E) r, (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) *
          ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) + s * p) :=
      setIntegral_congr_ae isOpen_ball.measurableSet
        (hpow_ae.mono fun y hy _ ↦ by rw [div_div, hy])
    have ha_ne : asympExpFracPLapConst s p E ≠ 0 :=
      (asympExpFracPLapConst_pos hd hs₁ (zero_lt_one.trans hp)).ne'
    have hnice := asympExpFracPLapConst_mul_integral_ball_hessian_eq_classicalPLaplacian
      hd hs₁ hp φ x hgrad hr
    rw [heq, show (1 / 2 : ℝ) = (2 * asympExpFracPLapConst s p E)⁻¹ * asympExpFracPLapConst s p E
      by field_simp [ha_ne], mul_assoc, hnice]; ring
  have hfn : (fun y : E ↦ (symmSecondDiffPLap p φ x y -
        (p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p) /
        ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p)) =
      fun y ↦ symmSecondDiffPLap p φ x y / ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p) -
        ((p - 1) * |⟪∇ φ x, y⟫_ℝ| ^ (p - 2) * ⟪hessianOperator φ x y, y⟫_ℝ / ‖y‖ ^ p) /
          ‖y‖ ^ ((Module.finrank ℝ E : ℝ) - (1 - s) * p) := funext fun y ↦ sub_div _ _ _
  rw [hfn, integral_sub hint_ball_symm hint_hess]; linarith [hhess_val]

end HessianIdentities

/-! ### Non-vacuity `[Nontrivial]` witnesses in dimensions 1 and 2 -/

section Witnesses

/-- Positive witness in dimension `1`: for `φ(x) = x^2` at `x = 1` and `p = 2`,
`\mathcal{M}_{r,1}^2[\varphi](1) = 2 = \Delta_2 \varphi(1)` for every `r > 0`. -/
theorem witness_asympExpPLapSphere_sq_real (r : ℝ) (hr : 0 < r) :
    asympExpPLapSphere 2 (fun x : ℝ ↦ x ^ 2) r 1 = 2 := by
  rw [asympExpPLapSphere_eq_real]
  simp only [pLaplaceVec_two, Real.rpow_two]
  have hr2 : r ^ 2 ≠ 0 := (pow_pos hr 2).ne'
  field_simp [hr2]; ring

/-- Positive witness in dimension `2`: `unitSphereProjMoment (EuclideanSpace ℝ (Fin 2)) 2 = 1 / 2`
and `\kappa_{2,2} = 4`. -/
theorem witness_kappaPLap_two_euclideanFinTwo :
    unitSphereProjMoment (EuclideanSpace ℝ (Fin 2)) 2 = 1 / 2 ∧
      kappaPLap 2 (EuclideanSpace ℝ (Fin 2)) = 4 := by
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by rw [finrank_euclideanSpace_fin]
  have hmom : unitSphereProjMoment (EuclideanSpace ℝ (Fin 2)) 2 = 1 / 2 := by
    rw [unitSphereProjMoment_eq_beta_div hd (by norm_num), finrank_euclideanSpace_fin]
    have hstep := ProbabilityTheory.beta_add_one_left (by norm_num : (1 : ℝ) / 2 ≠ 0)
      (by norm_num : (1 : ℝ) / 2 + (1 : ℝ) / 2 ≠ 0)
    have h1 : (1 + (2 : ℝ)) / 2 = 1 / 2 + 1 := by norm_num
    have h2 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
    rw [h1, h2, hstep]
    have hpos : beta (1 / 2) (1 / 2) ≠ 0 := (beta_pos (by norm_num) (by norm_num)).ne'
    field_simp [hpos]; norm_num
  exact ⟨hmom, by rw [kappaPLap_def, hmom]; norm_num⟩

/-- Negative witness: for `φ(x) = x^2` at `x = 1`, `\mathcal{M}_{1,1}^2[\varphi](1) \neq 0`. -/
theorem witness_asympExpPLapSphere_sq_real_ne_zero :
    asympExpPLapSphere 2 (fun x : ℝ ↦ x ^ 2) 1 1 ≠ 0 := by
  rw [witness_asympExpPLapSphere_sq_real 1 one_pos]; norm_num

/-- Negative witness for `negFracPLaplacianPV` in dimension `1`: at `s = 1/2`, `p = 2`,
`φ(y) = (1 + y^2)⁻¹` at `x = 0` satisfies `-(-\Delta)_2^{1/2}\varphi(0) \neq 0`. -/
theorem witness_negFracPLaplacianPV_ne_zero :
    negFracPLaplacianPV (1 / 2) 2 (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) 0 ≠ 0 := by
  let φ : ℝ → ℝ := fun y ↦ (1 + y ^ 2)⁻¹
  have hd_eq : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hφ_sub (y : ℝ) : φ y - φ 0 = -(y ^ 2 / (1 + y ^ 2)) := by
    have h1 : 0 < 1 + y ^ 2 := by positivity
    simp only [φ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, inv_one]
    field_simp [h1.ne']; ring
  have hsymm_eq (y : ℝ) (hy : y ≠ 0) :
      symmSecondDiffPLap 2 φ 0 y = -2 / (1 + y ^ 2) := by
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    simp only [symmSecondDiffPLap_def, pLaplaceVec_two, zero_sub, zero_add, hφ_sub,
      Real.norm_eq_abs, Real.rpow_two, sq_abs, neg_sq]
    field_simp [hy2, (by positivity : (0 : ℝ) < 1 + y ^ 2).ne']; ring
  have hcont_J : Continuous fun y : ℝ ↦ pLaplaceVec 2 (φ (0 + y) - φ 0) := by
    have hfn : (fun y : ℝ ↦ pLaplaceVec 2 (φ (0 + y) - φ 0)) =
        fun y : ℝ ↦ -(y ^ 2 / (1 + y ^ 2)) := by
      ext y; simp [pLaplaceVec_two, hφ_sub]
    rw [hfn]
    exact (Continuous.div (continuous_id.pow 2) (continuous_const.add (continuous_id.pow 2))
      fun y ↦ (by positivity : (0 : ℝ) < 1 + y ^ 2).ne').neg
  have hint_compl : IntegrableOn (fun y : ℝ ↦
      pLaplaceVec 2 (φ (0 + y) - φ 0) / ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + (1 / 2) * 2))
      (Metric.ball (0 : ℝ) 1)ᶜ := by
    have hrpow : IntegrableOn (fun y : ℝ ↦ ‖y‖ ^ (-((Module.finrank ℝ ℝ : ℝ) + 1)))
        (Metric.closedBall (0 : ℝ) (1 / 2))ᶜ :=
      (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := ℝ) (mu := volume)
        (by norm_num)).mpr (by rw [hd_eq]; norm_num)
    have hmeas : Measurable fun y : ℝ ↦
        pLaplaceVec 2 (φ (0 + y) - φ 0) / ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + (1 / 2) * 2) :=
      hcont_J.measurable.div (measurable_norm.pow_const _)
    refine (hrpow.mono_set fun y hy ↦ by
      simp only [mem_compl_iff, mem_closedBall, mem_ball, dist_zero_right, not_le, not_lt] at hy ⊢
      linarith).mono' hmeas.aestronglyMeasurable.restrict (ae_of_all _ fun y ↦ ?_)
    have hbd : |-(y ^ 2 / (1 + y ^ 2))| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hexp : (Module.finrank ℝ ℝ : ℝ) + (1 / 2) * 2 =
        (Module.finrank ℝ ℝ : ℝ) + 1 := by norm_num
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
      div_eq_mul_inv, hexp, ← Real.rpow_neg (norm_nonneg y)]
    simpa [pLaplaceVec_two, hφ_sub] using
      (mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (norm_nonneg y) _)).trans_eq (one_mul _)
  have hint_symm : IntegrableOn (fun y : ℝ ↦
      symmSecondDiffPLap 2 φ 0 y / ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) - (1 - 1 / 2) * 2))
      (Metric.ball (0 : ℝ) 1) := by
    have hcongr : (fun y : ℝ ↦ -2 / (1 + y ^ 2)) =ᵐ[volume.restrict (ball (0 : ℝ) 1)]
        fun y ↦ symmSecondDiffPLap 2 φ 0 y /
          ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) - (1 - 1 / 2) * 2) := by
      filter_upwards [ae_restrict_of_ae
        (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hy
      have hexp : (Module.finrank ℝ ℝ : ℝ) - (1 - 1 / 2) * 2 = 0 := by rw [hd_eq]; norm_num
      rw [hsymm_eq y hy, hexp, Real.rpow_zero, div_one]
    have hcont_s : Continuous fun y : ℝ ↦ -2 / (1 + y ^ 2) :=
      Continuous.div continuous_const (continuous_const.add (continuous_id.pow 2))
        fun y ↦ (by positivity : (0 : ℝ) < 1 + y ^ 2).ne'
    exact (hcont_s.continuousOn.integrableOn_Icc (a := -1) (b := 1) |>.mono_set fun y hy ↦ by
      simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hy
      exact ⟨hy.1.le, hy.2.le⟩).congr hcongr
  have hint_J : IntegrableOn (fun y : ℝ ↦ pLaplaceVec 2 (φ (0 + y) - φ 0)) (ball (0 : ℝ) 1) :=
    hcont_J.continuousOn.integrableOn_Icc (a := -1) (b := 1) |>.mono_set fun y hy ↦ by
      simp only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hy
      exact ⟨hy.1.le, hy.2.le⟩
  rw [negFracPLaplacianPV_eq_half_symm_add_compl one_pos 0 hint_compl hint_symm hint_J]
  have h1 : ∫ y in ball (0 : ℝ) 1, symmSecondDiffPLap 2 φ 0 y /
      ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) - (1 - 1 / 2) * 2) ≤ ∫ _ in ball (0 : ℝ) 1, (-1 : ℝ) := by
    have hnz : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
    refine setIntegral_mono_ae_restrict hint_symm
      (integrableOn_const isBounded_ball.measure_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae hnz] with y hyb hy0
    have hexp : (Module.finrank ℝ ℝ : ℝ) - (1 - 1 / 2) * 2 = 0 := by rw [hd_eq]; norm_num
    rw [hsymm_eq y hy0, hexp, Real.rpow_zero, div_one, div_le_iff₀ (by positivity)]
    have hy_abs : |y| < 1 := by simpa [mem_ball, dist_zero_right] using hyb
    have hy1 : y ^ 2 < 1 := by nlinarith [abs_lt.mp hy_abs]
    linarith
  have h2 : ∫ y in (ball (0 : ℝ) 1)ᶜ, pLaplaceVec 2 (φ (0 + y) - φ 0) /
      ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + (1 / 2) * 2) ≤ 0 := by
    refine setIntegral_nonpos isOpen_ball.measurableSet.compl fun y _ ↦ ?_
    simp only [pLaplaceVec_two, zero_add, hφ_sub]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (Real.rpow_nonneg (norm_nonneg y) _)
  have hvol : ∫ _ in ball (0 : ℝ) 1, (-1 : ℝ) = -2 := by
    rw [setIntegral_const, Real.volume_real_ball zero_le_one, smul_eq_mul]; norm_num
  linarith

end Witnesses

end PDE
