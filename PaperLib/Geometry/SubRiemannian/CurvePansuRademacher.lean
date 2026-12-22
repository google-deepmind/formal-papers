module

public import PaperLib.Analysis.HeisenbergHeat.Group
public import PaperLib.Geometry.SubRiemannian.CarnotDrift
public import Mathlib.Topology.MetricSpace.Holder

import PaperLib.Geometry.SubRiemannian.HorizontalODE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monti's One-Dimensional Pansu Rademacher Theorem for Lipschitz Curves

This module proves Monti's almost-everywhere curve Pansu differentiability theorem for Lipschitz
curves into arbitrary stratified Carnot groups (`CarnotGroup`), together with the sharp
`(1/2)`-Hölder vertical curve witness in the first Heisenberg group, under standard Lean axioms.

## Main declarations

- `CarnotGroup.ae_hasCurvePansuDerivAt_of_lipschitzOnWith`
- `CarnotGroup.ae_hasCurvePansuDerivAt_of_lipschitzWith`
- `CarnotGroup.verticalCurveHeisenbergOne`, `CarnotGroup.holderWith_verticalCurveHeisenbergOne`,
  `CarnotGroup.not_curvePansuDifferentiableWithinAt_vertical_heisenbergOne`

## References

* Gareth Speight, Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin
  Approximation for Curves in Carnot Groups*, arXiv:2505.14678 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace CarnotGroup

section CurvePansuRademacher

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- **Monti's 1D Lipschitz curve Pansu differentiability theorem on `Icc a b`**: any curve
`φ : ℝ → G` Lipschitz on `Icc a b` (`a ≤ b`) is Pansu differentiable within `Icc a b` at almost
every `t ∈ Icc a b`, with curve Pansu derivative `deriv (piOne ∘ φ) t`. -/
theorem ae_hasCurvePansuDerivAt_of_lipschitzOnWith
    {a b : ℝ} (hab : a ≤ b) {K : ℝ≥0} {φ : ℝ → G} (hφ : LipschitzOnWith K φ (Icc a b)) :
    ∀ᵐ t ∂volume, t ∈ Icc a b →
      HasCurvePansuDerivWithinAt φ (deriv (piOne ∘ φ) t) (Icc a b) t := by
  by_cases heq : a = b
  · subst heq
    have hne : ∀ᵐ t ∂volume, t ∉ Icc a a := by
      simp [ae_iff, Icc_self, measure_singleton]
    filter_upwards [hne] with t ht hmem
    exact (ht hmem).elim
  have hlt : a < b := lt_of_le_of_ne hab heq
  let R : ℝ := homNorm (φ a) + (K : ℝ) * (b - a) + 1
  obtain ⟨K_c, _, hLip_c⟩ := exists_lipschitzOnWith_coords_closedBall (G := G) R
  have hφ_ball : ∀ t ∈ Icc a b, φ t ∈ closedBall (1 : G) R := fun t ht ↦ by
    rw [mem_closedBall, dist_one_right]
    calc homNorm (φ t) ≤ homNorm (φ a) + dist (φ t) (φ a) := by
          rw [homNorm_def, homNorm_def, dist_comm 1 (φ t), dist_comm 1 (φ a)]
          exact (dist_triangle (φ t) (φ a) 1).trans_eq (add_comm _ _)
      _ ≤ homNorm (φ a) + (K : ℝ) * dist t a :=
          add_le_add_right (hφ.dist_le_mul t ht a (left_mem_Icc.mpr hab)) _
      _ ≤ R := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          dsimp [R]
          nlinarith [ht.2, K.coe_nonneg]
  have hcoords_lip : LipschitzOnWith (K_c * K) (HomogeneousGroup.coords ∘ φ) (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ by
      calc dist (HomogeneousGroup.coords (φ t₁)) (HomogeneousGroup.coords (φ t₂))
        _ ≤ (K_c : ℝ) * dist (φ t₁) (φ t₂) := hLip_c.dist_le_mul (φ t₁) (hφ_ball t₁ ht₁)
            (φ t₂) (hφ_ball t₂ ht₂)
        _ ≤ (K_c : ℝ) * ((K : ℝ) * dist t₁ t₂) :=
            mul_le_mul_of_nonneg_left (hφ.dist_le_mul t₁ ht₁ t₂ ht₂) K_c.coe_nonneg
        _ = ((K_c * K : ℝ≥0) : ℝ) * dist t₁ t₂ := by rw [NNReal.coe_mul, mul_assoc]
  have hpi_lip : LipschitzOnWith K (piOne ∘ φ) (Icc a b) :=
    by simpa using lipschitzWith_piOne.comp_lipschitzOnWith hφ
  have hcoords_diff : ∀ᵐ t ∂volume, t ∈ Icc a b →
      DifferentiableAt ℝ (HomogeneousGroup.coords ∘ φ) t := by
    have hext_i : ∀ i : Fin (HomogeneousGroup.dim G),
        ∃ g : ℝ → ℝ, LipschitzWith (K_c * K) g ∧ EqOn (fun t ↦ HomogeneousGroup.coords (φ t) i) g
          (Icc a b) := fun i ↦ by
      refine (LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_).extend_real
      have hi : |HomogeneousGroup.coords (φ t₁) i - HomogeneousGroup.coords (φ t₂) i| ≤
          ‖HomogeneousGroup.coords (φ t₁) - HomogeneousGroup.coords (φ t₂)‖ :=
        norm_le_pi_norm (HomogeneousGroup.coords (φ t₁) - HomogeneousGroup.coords (φ t₂)) i
      rw [← Real.dist_eq, ← dist_eq_norm] at hi
      exact hi.trans (hcoords_lip.dist_le_mul t₁ ht₁ t₂ ht₂)
    choose g hg_lip hg_eq using hext_i
    have hae_i : ∀ i, ∀ᵐ t ∂volume, DifferentiableAt ℝ (g i) t := fun i ↦
      (hg_lip i).ae_differentiableAt (μ := volume)
    have hne_a : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_all_iff.2 hae_i, hne_a, hne_b] with t ht hna hnb ht_mem
    have hIoo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht_mem.1 hna.symm, lt_of_le_of_ne ht_mem.2 hnb⟩
    rw [differentiableAt_pi]
    intro i
    exact (ht i).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hIoo.1 hIoo.2)
      fun s hs ↦ hg_eq i (Ioo_subset_Icc_self hs))
  have hpi_diff : ∀ᵐ t ∂volume, t ∈ Icc a b → DifferentiableAt ℝ (piOne ∘ φ) t := by
    have hext_j : ∀ j : Fin (horDim G),
        ∃ g : ℝ → ℝ, LipschitzWith K g ∧ EqOn (fun t ↦ (piOne (φ t)).ofLp j) g (Icc a b) :=
      fun j ↦ by
      refine (LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_).extend_real
      have hj : |(piOne (φ t₁)).ofLp j - (piOne (φ t₂)).ofLp j| ≤
          ‖piOne (φ t₁) - piOne (φ t₂)‖ :=
        PiLp.norm_apply_le (piOne (φ t₁) - piOne (φ t₂)) j
      rw [← Real.dist_eq, ← dist_eq_norm] at hj
      exact hj.trans (hpi_lip.dist_le_mul t₁ ht₁ t₂ ht₂)
    choose g hg_lip hg_eq using hext_j
    have hae_j : ∀ j, ∀ᵐ t ∂volume, DifferentiableAt ℝ (g j) t := fun j ↦
      (hg_lip j).ae_differentiableAt (μ := volume)
    have hne_a : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_all_iff.2 hae_j, hne_a, hne_b] with t ht hna hnb ht_mem
    have hIoo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht_mem.1 hna.symm, lt_of_le_of_ne ht_mem.2 hnb⟩
    let e_hor : EuclideanSpace ℝ (Fin (horDim G)) ≃L[ℝ] (Fin (horDim G) → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (horDim G) ↦ ℝ)
    have hpi_d : DifferentiableAt ℝ (fun s ↦ fun j ↦ g j s) t :=
      differentiableAt_pi.mpr fun j ↦ ht j
    have he_d : DifferentiableAt ℝ (fun s ↦ e_hor.symm (fun j ↦ g j s)) t :=
      e_hor.symm.differentiableAt.comp t hpi_d
    exact he_d.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hIoo.1 hIoo.2)
      fun s hs ↦ by
        ext j
        change (piOne (φ s)).ofLp j = g j s
        exact hg_eq j (Ioo_subset_Icc_self hs))
  have hderiv_eq : ∀ᵐ t₀ ∂volume, t₀ ∈ Icc a b →
      deriv (HomogeneousGroup.coords ∘ φ) t₀ =
        leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) (deriv (piOne ∘ φ) t₀) := by
    have hne_a : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hcoords_diff, hpi_diff, hne_a, hne_b] with t₀ hcd hpd hna hnb ht₀
    have hIoo : t₀ ∈ Ioo a b := ⟨lt_of_le_of_ne ht₀.1 hna.symm, lt_of_le_of_ne ht₀.2 hnb⟩
    have hc_d := hcd ht₀
    have hp_d := hpd ht₀
    let v := deriv (piOne ∘ φ) t₀
    let ray : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
      fun t ↦ HomogeneousGroup.coords (φ t₀ * horizontalEmbed ((t - t₀) • v))
    have hray_d :
        HasDerivAt ray (leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v) t₀ := by
      have h0 := hasDerivAt_coords_mul_horizontalEmbed (φ t₀) v
      have hshift : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := by
        simpa using (hasDerivAt_id t₀).sub_const t₀
      have h0' : HasDerivAt (fun τ ↦ HomogeneousGroup.coords (φ t₀ * horizontalEmbed (τ • v)))
          (leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v) (t₀ - t₀) := by
        simpa [sub_self] using h0
      have hc := h0'.scomp (h := fun t : ℝ ↦ t - t₀) t₀ hshift
      simpa [Function.comp_def, one_smul] using hc
    let r : ℝ → G := fun t ↦ φ t₀ * horizontalEmbed ((t - t₀) • v)
    let z : ℝ → G := fun t ↦ (r t)⁻¹ * φ t
    have hz_t₀ : z t₀ = 1 := by simp [z, r]
    have hz_norm_le : ∀ᶠ t in 𝓝 t₀, homNorm (z t) ≤ (K + ‖v‖) * |t - t₀| := by
      filter_upwards [Icc_mem_nhds hIoo.1 hIoo.2] with t ht
      have h1 : homNorm ((r t)⁻¹ * φ t) = dist (r t) (φ t) := by
        rw [dist_eq_homNorm]
      rw [show z t = (r t)⁻¹ * φ t from rfl, h1]
      calc dist (r t) (φ t)
        _ ≤ dist (r t) (φ t₀) + dist (φ t₀) (φ t) := dist_triangle _ _ _
        _ = ‖v‖ * |t - t₀| + dist (φ t₀) (φ t) := by
            congr 1
            rw [show r t = φ t₀ * horizontalEmbed ((t - t₀) • v) from rfl,
              show dist (φ t₀ * horizontalEmbed ((t - t₀) • v)) (φ t₀) =
                dist (φ t₀ * horizontalEmbed ((t - t₀) • v)) (φ t₀ * 1) by rw [mul_one],
              ← dist_mul_left (φ t₀)⁻¹ (φ t₀ * horizontalEmbed ((t - t₀) • v)) (φ t₀ * 1),
              inv_mul_cancel_left, inv_mul_cancel_left, dist_one_right,
              homNorm_horizontalEmbed, norm_smul, Real.norm_eq_abs, mul_comm]
        _ ≤ ‖v‖ * |t - t₀| + (K : ℝ) * |t - t₀| := by
            have hd := hφ.dist_le_mul t₀ ht₀ t ht
            rw [Real.dist_eq, abs_sub_comm] at hd
            exact add_le_add_right hd _
        _ = (K + ‖v‖) * |t - t₀| := by ring
    have hz_pi_littleo : (fun t ↦ piOne (z t)) =o[𝓝 t₀] fun t ↦ t - t₀ := by
      have hp_slope : HasDerivAt (fun t ↦ piOne (φ t) - piOne (r t)) 0 t₀ := by
        have h1 : HasDerivAt (fun t ↦ piOne (φ t)) v t₀ := hp_d.hasDerivAt
        have h2 : HasDerivAt (fun t ↦ piOne (r t)) v t₀ := by
          have heq : (fun t ↦ piOne (r t)) = fun t ↦ piOne (φ t₀) + (t - t₀) • v := by
            ext t; simp [r, piOne_mul, piOne_horizontalEmbed]
          rw [heq]
          simpa using ((hasDerivAt_id t₀).sub_const t₀).smul_const v |>.const_add (piOne (φ t₀))
        have hsub : HasDerivAt (fun t ↦ piOne (φ t) - piOne (r t)) (v - v) t₀ := h1.sub h2
        simpa [sub_self] using hsub
      have ho := hp_slope.isLittleO
      refine ho.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      simp [z, r, piOne_mul, piOne_inv, add_comm, sub_eq_add_neg]
    have hz_coords_deriv0 : HasDerivAt (HomogeneousGroup.coords ∘ z) 0 t₀ := by
      rw [hasDerivAt_pi]
      intro i
      rcases Nat.eq_or_lt_of_le (one_le_natWeight (G := G) i) with hw1 | hw2
      · have hi_hom : ∀ x y : G,
            HomogeneousGroup.coords (x * y) i =
              HomogeneousGroup.coords x i + HomogeneousGroup.coords y i := fun x y ↦ by
          rw [← HomogeneousGroup.mulCoords_coords]
          exact mulCoords_eq_add_of_natWeight_eq_one _ _ hw1.symm
        let ψ_i : G →* Multiplicative ℝ :=
          { toFun := fun x ↦ Multiplicative.ofAdd (HomogeneousGroup.coords x i)
            map_one' := by simp
            map_mul' := fun x y ↦ by simp [hi_hom] }
        have hker : ∀ x : G, piOne x = 0 → HomogeneousGroup.coords x i = 0 := fun x hx ↦ by
          have hmem : x ∈ commutator G := ker_piOne_le_commutator hx
          have hsub : commutator G ≤ ψ_i.ker := by
            rw [commutator_eq_closure, Subgroup.closure_le]
            rintro _ ⟨a, b, rfl⟩
            rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul,
              map_mul, map_inv, map_inv, mul_right_comm (ψ_i a) (ψ_i b) (ψ_i a)⁻¹,
              mul_inv_cancel, one_mul, mul_inv_cancel]
          have hm := hsub hmem
          rw [MonoidHom.mem_ker] at hm
          exact congrArg Multiplicative.toAdd hm
        have hlin : ∃ L_i : EuclideanSpace ℝ (Fin (horDim G)) →L[ℝ] ℝ,
            ∀ x : G, HomogeneousGroup.coords x i = L_i (piOne x) := by
          let f_lin : EuclideanSpace ℝ (Fin (horDim G)) →ₗ[ℝ] ℝ :=
            { toFun := fun w ↦ HomogeneousGroup.coords (horizontalEmbed w) i
              map_add' := fun u w ↦ by
                have hpi : piOne (horizontalEmbed (u + w) *
                    (horizontalEmbed u * horizontalEmbed w)⁻¹) = 0 := by
                  simp [piOne_mul, piOne_inv, piOne_horizontalEmbed]
                have h0 := hker _ hpi
                rw [hi_hom, show HomogeneousGroup.coords (horizontalEmbed u *
                    horizontalEmbed w)⁻¹ i = -(HomogeneousGroup.coords (horizontalEmbed u) i +
                    HomogeneousGroup.coords (horizontalEmbed w) i) by
                  have hc : HomogeneousGroup.coords ((horizontalEmbed u * horizontalEmbed w) *
                      (horizontalEmbed u * horizontalEmbed w)⁻¹) i = 0 := by simp
                  rw [hi_hom, hi_hom] at hc
                  linarith] at h0
                linarith
              map_smul' := fun c w ↦ by
                dsimp
                rcases le_or_gt 0 c with hc | hc
                · rw [horizontalEmbed_smul hc, ← HomogeneousGroup.dilationCLM_coords,
                    HomogeneousGroup.dilationCLM_apply, weights_eq_natWeight, ← hw1]
                  norm_num
                · have hneg : 0 ≤ -c := by linarith
                  have h1 : c • w = -((-c) • w) := by simp
                  rw [h1, horizontalEmbed_neg, horizontalEmbed_smul hneg,
                    show ∀ x : G, HomogeneousGroup.coords x⁻¹ i = -HomogeneousGroup.coords x i by
                      intro x
                      have hc0 : HomogeneousGroup.coords (x * x⁻¹) i = 0 := by simp
                      rw [hi_hom] at hc0; linarith,
                    ← HomogeneousGroup.dilationCLM_coords, HomogeneousGroup.dilationCLM_apply,
                    weights_eq_natWeight, ← hw1]
                  norm_num }
          refine ⟨f_lin.toContinuousLinearMap, fun x ↦ ?_⟩
          have hpi : piOne (x * (horizontalEmbed (piOne x))⁻¹) = 0 := by
            simp [piOne_mul, piOne_inv, piOne_horizontalEmbed]
          have h0 := hker _ hpi
          have hinv : HomogeneousGroup.coords (horizontalEmbed (piOne x))⁻¹ i =
              -HomogeneousGroup.coords (horizontalEmbed (piOne x)) i := by
            have hc0 : HomogeneousGroup.coords (horizontalEmbed (piOne x) *
                (horizontalEmbed (piOne x))⁻¹) i = 0 := by simp
            rw [hi_hom] at hc0; linarith
          rw [hi_hom, hinv] at h0
          change HomogeneousGroup.coords x i = HomogeneousGroup.coords (horizontalEmbed (piOne x)) i
          linarith
        obtain ⟨L_i, hL_i⟩ := hlin
        have hcomp : (fun t ↦ L_i (piOne (z t))) =o[𝓝 t₀] fun t ↦ t - t₀ :=
          (L_i.isBigO_comp (fun t ↦ piOne (z t)) (𝓝 t₀)).trans_isLittleO hz_pi_littleo
        have hcomp' := hcomp.congr' (Eventually.of_forall fun t ↦ (hL_i (z t)).symm)
          (Eventually.of_forall fun _ ↦ rfl)
        exact hasDerivAt_iff_isLittleO.mpr (by simpa [hz_t₀] using hcomp')
      · obtain ⟨C_eq, C_ub, hC_pos, _, hC_bd⟩ := exists_biLipschitz_homNorm (G := G)
        have hbig : (fun t ↦ HomogeneousGroup.coords (z t) i) =o[𝓝 t₀] fun t ↦ t - t₀ := by
          rw [Asymptotics.isLittleO_iff]
          intro c hc
          have hw_ge2 : (2 : ℝ) ≤ HomogeneousGroup.weights (G := G) i := by
            rw [weights_eq_natWeight]; exact_mod_cast hw2
          let M_eq : ℝ := 2 * C_eq⁻¹ * (K + ‖v‖) + 1
          have hpos_M : 0 < M_eq := by positivity
          have hε_t : ∀ᶠ t in 𝓝 t₀, |t - t₀| ≤ 1 / M_eq ∧ M_eq ^ 2 * |t - t₀| ≤ c := by
            have h1 : Tendsto (fun t : ℝ ↦ |t - t₀|) (𝓝 t₀) (𝓝 0) := by
              have hc : Continuous (fun t : ℝ ↦ |t - t₀|) :=
                continuous_abs.comp (continuous_id.sub continuous_const)
              simpa [sub_self] using hc.tendsto t₀
            exact (h1.eventually (Iic_mem_nhds (by positivity))).and
              ((h1.const_mul (M_eq ^ 2)).eventually (Iic_mem_nhds (by simpa using hc)))
          filter_upwards [hz_norm_le, hε_t] with t hzt ⟨ht1, htc⟩
          have habs : |HomogeneousGroup.coords (z t) i| ≤
              (2 * HomogeneousGroup.homNorm (z t)) ^ HomogeneousGroup.weights (G := G) i :=
            HomogeneousGroup.abs_coords_le_rpow_homNorm (z t) i
          have hhom_le : HomogeneousGroup.homNorm (z t) ≤ C_eq⁻¹ * homNorm (z t) := by
            rw [le_inv_mul_iff₀ hC_pos]
            exact (hC_bd (z t)).1
          have h2z_le_M : 2 * HomogeneousGroup.homNorm (z t) ≤ M_eq * |t - t₀| := by
            calc 2 * HomogeneousGroup.homNorm (z t) ≤ 2 * (C_eq⁻¹ * homNorm (z t)) :=
                  mul_le_mul_of_nonneg_left hhom_le zero_le_two
              _ ≤ 2 * (C_eq⁻¹ * ((K + ‖v‖) * |t - t₀|)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hzt (inv_pos.mpr hC_pos).le) zero_le_two
              _ ≤ M_eq * |t - t₀| := by
                  dsimp [M_eq]; nlinarith [abs_nonneg (t - t₀)]
          have h2z_le1 : 2 * HomogeneousGroup.homNorm (z t) ≤ 1 := by
            calc 2 * HomogeneousGroup.homNorm (z t) ≤ M_eq * |t - t₀| := h2z_le_M
              _ ≤ 1 := by rwa [← le_div_iff₀' hpos_M]
          have hpow_le :
              (2 * HomogeneousGroup.homNorm (z t)) ^ HomogeneousGroup.weights (G := G) i ≤
                (2 * HomogeneousGroup.homNorm (z t)) ^ (2 : ℝ) := by
            rcases (mul_nonneg zero_le_two (HomogeneousGroup.homNorm_nonneg (z t))).eq_or_lt with
              h0 | hpos
            · rw [← h0, Real.zero_rpow (HomogeneousGroup.weights_pos i).ne',
                Real.zero_rpow two_ne_zero]
            · exact Real.rpow_le_rpow_of_exponent_ge hpos h2z_le1 hw_ge2
          have hsq : (2 * HomogeneousGroup.homNorm (z t)) ^ (2 : ℝ) ≤
              M_eq ^ 2 * |t - t₀| ^ 2 := by
            rw [Real.rpow_two]
            have h1 : 0 ≤ 2 * HomogeneousGroup.homNorm (z t) :=
              mul_nonneg zero_le_two (HomogeneousGroup.homNorm_nonneg _)
            nlinarith [mul_self_le_mul_self h1 h2z_le_M]
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          calc |HomogeneousGroup.coords (z t) i|
            _ ≤ M_eq ^ 2 * |t - t₀| ^ 2 := (habs.trans hpow_le).trans hsq
            _ = (M_eq ^ 2 * |t - t₀|) * |t - t₀| := by ring
            _ ≤ c * |t - t₀| := mul_le_mul_of_nonneg_right htc (abs_nonneg _)
        exact hasDerivAt_iff_isLittleO.mpr (by simpa [hz_t₀] using hbig)
    have hmul_eq : (fun t ↦ HomogeneousGroup.coords (φ t)) =
        fun t ↦ HomogeneousGroup.mulCoords (G := G) (ray t) (HomogeneousGroup.coords (z t)) := by
      ext t i
      rw [HomogeneousGroup.mulCoords_coords]
      simp [z, r, mul_assoc]
    have hmul_d : HasDerivAt (HomogeneousGroup.coords ∘ φ)
        (leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v) t₀ := by
      have hfd : HasFDerivAt
          (fun p : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
            HomogeneousGroup.mulCoords (G := G) p.1 p.2)
          (fderiv ℝ
            (fun p : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
              HomogeneousGroup.mulCoords (G := G) p.1 p.2)
            (ray t₀, HomogeneousGroup.coords (z t₀)))
          (ray t₀, HomogeneousGroup.coords (z t₀)) :=
        ((HomogeneousGroup.contDiff_mulCoords (G := G)).differentiable (by simp)
          (ray t₀, HomogeneousGroup.coords (z t₀))).hasFDerivAt
      have hpair : HasDerivAt (fun t : ℝ ↦ (ray t, HomogeneousGroup.coords (z t)))
          (leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v, 0) t₀ :=
        hray_d.prodMk hz_coords_deriv0
      have hcomp := hfd.comp_hasDerivAt t₀ hpair
      have hfd0 : fderiv ℝ
          (fun p : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
            HomogeneousGroup.mulCoords (G := G) p.1 p.2) (HomogeneousGroup.coords (φ t₀), 0)
            (leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v, 0) =
          leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v := by
        have hlin1 : HasDerivAt (fun s : ℝ ↦
            HomogeneousGroup.coords (φ t₀) +
              s • leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v)
            (leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v)).const_add
            (HomogeneousGroup.coords (φ t₀))
        have hlin2 : HasDerivAt (fun _ : ℝ ↦ (0 : Fin (HomogeneousGroup.dim G) → ℝ))
            (0 : Fin (HomogeneousGroup.dim G) → ℝ) 0 :=
          hasDerivAt_const 0 (0 : Fin (HomogeneousGroup.dim G) → ℝ)
        have hlin : HasDerivAt (fun s : ℝ ↦
            (HomogeneousGroup.coords (φ t₀) +
              s • leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v,
              (0 : Fin (HomogeneousGroup.dim G) → ℝ)))
            (leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v, 0) 0 :=
          HasDerivAt.prodMk hlin1 hlin2
        have hfd' := ((HomogeneousGroup.contDiff_mulCoords (G := G)).differentiable (by simp)
          (HomogeneousGroup.coords (φ t₀), 0)).hasFDerivAt
        have hfd'' : HasFDerivAt
            (fun p : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
              HomogeneousGroup.mulCoords (G := G) p.1 p.2)
            (fderiv ℝ
              (fun p : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
                HomogeneousGroup.mulCoords (G := G) p.1 p.2) (HomogeneousGroup.coords (φ t₀), 0))
            (HomogeneousGroup.coords (φ t₀) +
              (0 : ℝ) • leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v, 0) := by
          simpa using hfd'
        have hd1 := hfd''.comp_hasDerivAt (0 : ℝ) hlin
        have hd2 : HasDerivAt (fun s : ℝ ↦ HomogeneousGroup.coords (φ t₀) +
            s • leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v)
            (leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v) 0 := hlin1
        have heq_s :
            (fun p : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
              HomogeneousGroup.mulCoords (G := G) p.1 p.2) ∘
            (fun s : ℝ ↦ (HomogeneousGroup.coords (φ t₀) +
              s • leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v,
              (0 : Fin (HomogeneousGroup.dim G) → ℝ))) =
            fun s ↦ HomogeneousGroup.coords (φ t₀) +
              s • leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v := by
          ext s i; simp
        change HasDerivAt
            ((fun p : (Fin (HomogeneousGroup.dim G) → ℝ) × (Fin (HomogeneousGroup.dim G) → ℝ) ↦
              HomogeneousGroup.mulCoords (G := G) p.1 p.2) ∘
            (fun s : ℝ ↦ (HomogeneousGroup.coords (φ t₀) +
              s • leftTransDiff (G := G) (HomogeneousGroup.coords (φ t₀)) v,
              (0 : Fin (HomogeneousGroup.dim G) → ℝ))))
            ((fderiv ℝ (fun p : (Fin (HomogeneousGroup.dim G) → ℝ) ×
              (Fin (HomogeneousGroup.dim G) → ℝ) ↦ HomogeneousGroup.mulCoords (G := G) p.1 p.2)
              (HomogeneousGroup.coords (φ t₀), 0))
              ((leftTransDiff (HomogeneousGroup.coords (φ t₀))) v, 0)) 0 at hd1
        rw [heq_s] at hd1
        exact hd1.unique hd2
      have hrt₀ : ray t₀ = HomogeneousGroup.coords (φ t₀) := by simp [ray]
      rw [hz_t₀, HomogeneousGroup.coords_one, hrt₀, hfd0] at hcomp
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ congrArg
        (fun f : Fin (HomogeneousGroup.dim G) → ℝ ↦ f) (by
          change HomogeneousGroup.coords (φ t) =
            HomogeneousGroup.mulCoords (G := G) (ray t) (HomogeneousGroup.coords (z t))
          ext i; exact congrFun (congrFun hmul_eq t) i))
    exact hc_d.hasDerivAt.unique hmul_d
  let u : ℝ → EuclideanSpace ℝ (Fin (horDim G)) := fun t ↦ deriv (piOne ∘ φ) t
  have hu_bdd : ∀ t ∈ Icc a b, ‖u t‖ ≤ (K : ℝ) := fun t ht ↦ by
    by_cases hdiff : DifferentiableAt ℝ (piOne ∘ φ) t
    · have hlim := (continuous_norm.tendsto _).comp
        (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt)
      have hnb : (𝓝[Icc a b \ {t}] t).NeBot := by
        have hIcc_acc : AccPt t (𝓟 (Icc a b)) := by
          rw [accPt_principal_iff_clusterPt]
          rcases lt_or_eq_of_le ht.1 with hlt_a | rfl
          · have : (𝓝[Ioo a t] t).NeBot := right_nhdsWithin_Ioo_neBot hlt_a
            exact this.mono (nhdsWithin_mono t
              fun x hx ↦ ⟨⟨hx.1.le, hx.2.le.trans ht.2⟩, hx.2.ne⟩)
          · have : (𝓝[Ioo a b] a).NeBot := left_nhdsWithin_Ioo_neBot hlt
            exact this.mono (nhdsWithin_mono a fun x hx ↦ ⟨Ioo_subset_Icc_self hx, hx.1.ne'⟩)
        exact accPt_principal_iff_clusterPt.mp hIcc_acc
      refine le_of_tendsto (hlim.mono_left (nhdsWithin_mono t
        (show Icc a b \ {t} ⊆ {t}ᶜ from fun _ h ↦ h.2))) ?_
      filter_upwards [self_mem_nhdsWithin] with s ⟨hsIcc, hs_ne⟩
      rw [Function.comp_apply, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
      have hd := hpi_lip.dist_le_mul s hsIcc t ht
      rw [dist_eq_norm, Real.dist_eq] at hd
      calc |s - t|⁻¹ * ‖piOne (φ s) - piOne (φ t)‖
        _ ≤ |s - t|⁻¹ * ((K : ℝ) * |s - t|) := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr
            (abs_nonneg _))
        _ = (K : ℝ) := by field_simp [sub_ne_zero.mpr hs_ne]
    · change ‖deriv (piOne ∘ φ) t‖ ≤ (K : ℝ)
      rw [deriv_zero_of_not_differentiableAt hdiff, norm_zero]; exact K.coe_nonneg
  have hu_int : IntegrableOn u (Icc a b) volume := by
    have hpi_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)) := by
      have hlim : ∀ᵐ t ∂(volume.restrict (Icc a b)),
          Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) •
            (piOne (φ (min b (t + ((n : ℝ) + 1)⁻¹))) - piOne (φ t)))
            atTop (𝓝 (u t)) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hpi_diff, hne_b] with t htd hnb htIcc
        have hlt_b : t < b := lt_of_le_of_ne htIcc.2 hnb
        have hder := (htd htIcc).hasDerivAt
        have hslope := hasDerivAt_iff_tendsto_slope.mp hder
        have htend : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] t) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa [one_div] using
              tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)),
            Eventually.of_forall fun n ↦ ne_of_gt (by
              have hinv : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ :=
                inv_pos.mpr (by positivity)
              linarith)⟩
        have hev_n : ∀ᶠ n : ℕ in atTop, t + ((n : ℝ) + 1)⁻¹ ≤ b := by
          have h0 : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
            simpa [one_div] using
              tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          exact h0.eventually (Iic_mem_nhds hlt_b)
        refine (hslope.comp htend).congr' ?_
        filter_upwards [hev_n] with n hn
        simp [slope_def_module, min_eq_right hn]
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ?_) hlim
      have hcont : ContinuousOn (fun t ↦ ((n : ℝ) + 1) •
          (piOne (φ (min b (t + ((n : ℝ) + 1)⁻¹))) - piOne (φ t))) (Icc a b) := by
        have hmin_cont : ContinuousOn (fun t : ℝ ↦ min b (t + ((n : ℝ) + 1)⁻¹)) (Icc a b) :=
          (continuous_const.min (continuous_id.add continuous_const)).continuousOn
        have hpi_cont : ContinuousOn (fun t ↦ piOne (φ t)) (Icc a b) :=
          lipschitzWith_piOne.continuous.comp_continuousOn hφ.continuousOn
        have hpi_min_cont : ContinuousOn
            (fun t ↦ piOne (φ (min b (t + ((n : ℝ) + 1)⁻¹)))) (Icc a b) := by
          refine lipschitzWith_piOne.continuous.comp_continuousOn
            (hφ.continuousOn.comp hmin_cont fun t ht ↦ ?_)
          have hinv_nn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by positivity)
          exact ⟨le_min hlt.le (ht.1.trans (le_add_of_nonneg_right hinv_nn)), min_le_left _ _⟩
        exact ContinuousOn.const_smul (hpi_min_cont.sub hpi_cont) ((n : ℝ) + 1)
      exact hcont.aestronglyMeasurable measurableSet_Icc
    refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (K : ℝ)))
      hpi_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg] using hu_bdd t ht
  have hode : ∀ t ∈ Icc a b, HomogeneousGroup.coords (φ t) =
      HomogeneousGroup.coords (φ a) +
        ∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (φ τ)) (u τ) := by
    intro t ht
    have hφ_ac : ∀ i : Fin (HomogeneousGroup.dim G),
        AbsolutelyContinuousOnInterval (fun s ↦ HomogeneousGroup.coords (φ s) i) a t := fun i ↦
      (LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ by
        have hsub : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
        have hi : |HomogeneousGroup.coords (φ s₁) i - HomogeneousGroup.coords (φ s₂) i| ≤
            ‖HomogeneousGroup.coords (φ s₁) - HomogeneousGroup.coords (φ s₂)‖ :=
          norm_le_pi_norm (HomogeneousGroup.coords (φ s₁) - HomogeneousGroup.coords (φ s₂)) i
        rw [← Real.dist_eq, ← dist_eq_norm] at hi
        exact hi.trans (hcoords_lip.dist_le_mul s₁ (hsub hs₁)
          s₂ (hsub hs₂))).absolutelyContinuousOnInterval
    have hF_ivl : IntervalIntegrable
        (fun τ ↦ leftTransDiff (G := G) (HomogeneousGroup.coords (φ τ)) (u τ)) volume a t := by
      have hcont : ContinuousOn
          (fun τ ↦ leftTransDiff (G := G) (HomogeneousGroup.coords (φ τ))) (Icc a b) :=
        (contDiff_leftTransDiff (G := G)).continuous.continuousOn.comp
          (HomogeneousGroup.coords.continuous.continuousOn.comp hφ.continuousOn (mapsTo_univ _ _))
          (mapsTo_univ _ _)
      obtain ⟨C_L, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      have hF_on : IntegrableOn
          (fun τ ↦ leftTransDiff (G := G) (HomogeneousGroup.coords (φ τ)) (u τ)) (Icc a b)
          volume := by
        refine Integrable.mono' (hu_int.norm.const_mul C_L)
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (horDim G)) →L[ℝ]
              Fin (HomogeneousGroup.dim G) → ℝ)).aestronglyMeasurable_comp₂
            (hcont.aestronglyMeasurable measurableSet_Icc) hu_int.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hCL τ hτ)
          (norm_nonneg _))
      exact (hF_on.mono_set (uIcc_of_le ht.1 ▸ Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    ext i
    let proj_i : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    have hcomm := proj_i.intervalIntegral_comp_comm hF_ivl
    have hcomm' : proj_i
        (∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (φ τ)) (u τ)) =
        ∫ τ in a..t, (leftTransDiff (G := G) (HomogeneousGroup.coords (φ τ)) (u τ)) i :=
      hcomm.symm
    change HomogeneousGroup.coords (φ t) i =
      HomogeneousGroup.coords (φ a) i +
        proj_i (∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (φ τ)) (u τ))
    rw [hcomm']
    have hftc := (hφ_ac i).integral_deriv_eq_sub
    have hae_i : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc a t →
        deriv (fun s ↦ HomogeneousGroup.coords (φ s) i) τ =
          (leftTransDiff (G := G) (HomogeneousGroup.coords (φ τ)) (u τ)) i := by
      filter_upwards [hcoords_diff, hderiv_eq] with τ hcd hdeq hτ
      have hτIcc : τ ∈ Icc a b := (Icc_subset_Icc (le_refl a) ht.2) (uIoc_subset_uIcc hτ |> fun hm ↦
        (uIcc_of_le ht.1).symm ▸ hm)
      have hdc := (proj_i.hasFDerivAt.comp_hasDerivAt τ (hcd hτIcc).hasDerivAt).deriv
      have hfn : (fun s ↦ HomogeneousGroup.coords (φ s) i) =
          (proj_i ∘ (HomogeneousGroup.coords ∘ φ)) := rfl
      change deriv (proj_i ∘ (HomogeneousGroup.coords ∘ φ)) τ =
        proj_i (deriv (HomogeneousGroup.coords ∘ φ) τ) at hdc
      change deriv (fun s ↦ HomogeneousGroup.coords (φ s) i) τ = _
      rw [hfn, hdc]
      exact congrFun (hdeq hτIcc) i
    rw [← intervalIntegral.integral_congr_ae hae_i, hftc]
    ring
  have hae := ae_hasCurvePansuDerivWithinAt_of_horizontal_ode hlt hφ.continuousOn hu_int hode
  have hne_a : ∀ᵐ t ∂volume, t ≠ a := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ t ∂volume, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [hae, hne_a, hne_b] with t ht hna hnb ht_mem
  have hIoo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht_mem.1 hna.symm, lt_of_le_of_ne ht_mem.2 hnb⟩
  have heq_nhds : 𝓝[Icc a b \ {t}] t = 𝓝[Set.univ \ {t}] t := by
    rw [nhdsWithin_eq_iff_eventuallyEqSet]
    filter_upwards [Icc_mem_nhds hIoo.1 hIoo.2] with s hs
    simp [hs]
  have hw := ht hIoo
  rwa [hasCurvePansuDerivWithinAt_def, ← heq_nhds] at hw

/-- **Monti's 1D global Lipschitz curve Pansu differentiability theorem**: any globally Lipschitz
curve `φ : ℝ → G` is Pansu differentiable almost everywhere on `ℝ` with derivative
`deriv (piOne ∘ φ) t`. -/
theorem ae_hasCurvePansuDerivAt_of_lipschitzWith
    {K : ℝ≥0} {φ : ℝ → G} (hφ : LipschitzWith K φ) :
    ∀ᵐ t ∂volume, HasCurvePansuDerivWithinAt φ (deriv (piOne ∘ φ) t) Set.univ t := by
  have hN : ∀ N : ℕ, ∀ᵐ t ∂volume, t ∈ Ioo (-(N : ℝ) - 1) ((N : ℝ) + 1) →
      HasCurvePansuDerivWithinAt φ (deriv (piOne ∘ φ) t) Set.univ t := fun N ↦ by
    have hloc := ae_hasCurvePansuDerivAt_of_lipschitzOnWith (a := -(N : ℝ) - 1) (b := (N : ℝ) + 1)
      (by linarith) (hφ.lipschitzOnWith)
    filter_upwards [hloc] with t ht hIoo
    have hw := ht (Ioo_subset_Icc_self hIoo)
    rw [hasCurvePansuDerivWithinAt_def] at hw ⊢
    have heq : 𝓝[Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) \ {t}] t = 𝓝[Set.univ \ {t}] t := by
      rw [nhdsWithin_eq_iff_eventuallyEqSet]
      filter_upwards [Icc_mem_nhds hIoo.1 hIoo.2] with s hs
      simp [hs]
    rwa [← heq]
  filter_upwards [ae_all_iff.2 hN] with t ht
  obtain ⟨N, hN_gt⟩ := exists_nat_gt |t|
  have hIoo : t ∈ Ioo (-(N : ℝ) - 1) ((N : ℝ) + 1) := by
    rw [abs_lt] at hN_gt; exact ⟨by linarith, by linarith⟩
  exact ht N hIoo

end CurvePansuRademacher

section VerticalSharpness

/-- Canonical vertical curve `t ↦ ⟨0, 0, t⟩` in the first Heisenberg group `HeisenbergGroupN 1`. -/
def verticalCurveHeisenbergOne (t : ℝ) : HeisenbergGroupN 1 := ⟨0, 0, t⟩

/-- The vertical curve `t ↦ ⟨0, 0, t⟩` is globally `(1/2)`-Hölder continuous on `ℝ`. -/
theorem holderWith_verticalCurveHeisenbergOne :
    HolderWith 1 (1 / 2 : ℝ≥0) verticalCurveHeisenbergOne := by
  intro t₁ t₂
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  have hdist : dist (verticalCurveHeisenbergOne t₁) (verticalCurveHeisenbergOne t₂) =
      Real.sqrt |t₂ - t₁| := by
    rw [HeisenbergGroupN.dist_eq, HeisenbergGroupN.koranyiNorm_def]
    have hinv : (verticalCurveHeisenbergOne t₂)⁻¹ * verticalCurveHeisenbergOne t₁ =
        ⟨0, 0, t₁ - t₂⟩ := by
      ext <;> simp [verticalCurveHeisenbergOne, sub_eq_add_neg, add_comm]
    rw [hinv]
    simp only [norm_zero, zero_pow two_ne_zero, add_zero, zero_add]
    rw [Real.sqrt_sq_eq_abs, abs_sub_comm]
  rw [hdist]
  have hle : Real.sqrt |t₂ - t₁| ≤ (dist t₁ t₂) ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [Real.dist_eq, abs_sub_comm, Real.sqrt_eq_rpow]
    rfl
  calc ENNReal.ofReal (Real.sqrt |t₂ - t₁|)
    _ ≤ ENNReal.ofReal ((dist t₁ t₂) ^ ((1 / 2 : ℝ≥0) : ℝ)) := ENNReal.ofReal_le_ofReal hle
    _ = (ENNReal.ofReal (dist t₁ t₂)) ^ ((1 / 2 : ℝ≥0) : ℝ) :=
        (ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num)).symm

/-- Negative / Sharpness Witness 2: the `(1/2)`-Hölder vertical curve `t ↦ ⟨0, 0, t⟩` fails to be
Lipschitz and is nowhere Pansu differentiable on `ℝ`. -/
theorem not_curvePansuDifferentiableWithinAt_vertical_heisenbergOne (t₀ : ℝ) :
    ¬ CurvePansuDifferentiableWithinAt verticalCurveHeisenbergOne Set.univ t₀ := by
  intro ⟨v, hv⟩
  have hpi := hv.hasDerivWithinAt_piOne
  have hpi_zero : (CarnotGroup.piOne ∘ verticalCurveHeisenbergOne : ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun _ ↦ 0 := by
    ext t j
    fin_cases j <;> simp [verticalCurveHeisenbergOne, CarnotGroup.piOne]
  rw [hpi_zero] at hpi
  have hv0 : v = 0 := by
    have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0 Set.univ t₀ :=
      (hasDerivAt_const t₀ 0).hasDerivWithinAt
    exact (hpi.hasDerivAt univ_mem).unique (h0.hasDerivAt univ_mem)
  rw [hv0] at hv
  rw [hasCurvePansuDerivWithinAt_def, Metric.tendsto_nhds] at hv
  have hmem : ∀ᶠ t in 𝓝[>] t₀,
      dist (dist ((verticalCurveHeisenbergOne t₀)⁻¹ * verticalCurveHeisenbergOne t)
        (CarnotGroup.horizontalEmbed ((t - t₀) • (0 : EuclideanSpace ℝ (Fin 2)))) / |t - t₀|) 0 <
        1 / 2 ∧ t ∈ Ioo t₀ (t₀ + 1) := by
    have hle_nhds : 𝓝[>] t₀ ≤ 𝓝[Set.univ \ {t₀}] t₀ :=
      nhdsWithin_mono t₀ fun t (ht : t₀ < t) ↦ ⟨trivial, ht.ne'⟩
    refine ((hv (1 / 2) (by norm_num)).filter_mono hle_nhds).and ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds t₀ zero_lt_one)] with
      t (ht : t₀ < t) hball
    rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht)] at hball
    exact ⟨ht, by linarith⟩
  obtain ⟨t, ht_lt, ht_Ioo⟩ := hmem.exists
  have hpos : 0 < t - t₀ := sub_pos.mpr ht_Ioo.1
  have hlt1 : t - t₀ < 1 := by linarith [ht_Ioo.2]
  have hdist : dist ((verticalCurveHeisenbergOne t₀)⁻¹ * verticalCurveHeisenbergOne t)
      (CarnotGroup.horizontalEmbed ((t - t₀) • (0 : EuclideanSpace ℝ (Fin 2)))) =
      Real.sqrt (t - t₀) := by
    simp only [smul_zero, CarnotGroup.horizontalEmbed_zero]
    rw [HeisenbergGroupN.dist_eq, HeisenbergGroupN.koranyiNorm_def]
    have hinv : (1 : HeisenbergGroupN 1)⁻¹ *
        ((verticalCurveHeisenbergOne t₀)⁻¹ * verticalCurveHeisenbergOne t) =
        ⟨0, 0, t - t₀⟩ := by
      ext <;> simp [verticalCurveHeisenbergOne, sub_eq_add_neg, add_comm]
    rw [hinv]
    simp only [norm_zero, zero_pow two_ne_zero, add_zero, zero_add]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hpos]
  rw [hdist, abs_of_pos hpos, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hpos.le)] at ht_lt
  have hsq : 1 < Real.sqrt (t - t₀) / (t - t₀) := by
    have hrt_pos : 0 < Real.sqrt (t - t₀) := Real.sqrt_pos.mpr hpos
    have hrt_lt1 : Real.sqrt (t - t₀) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hpos.le hlt1
    have hmul : Real.sqrt (t - t₀) * Real.sqrt (t - t₀) = t - t₀ := Real.mul_self_sqrt hpos.le
    calc 1 < (Real.sqrt (t - t₀))⁻¹ := by rwa [one_lt_inv₀ hrt_pos]
      _ = Real.sqrt (t - t₀) / (Real.sqrt (t - t₀) * Real.sqrt (t - t₀)) := by
          field_simp [hrt_pos.ne']
      _ = Real.sqrt (t - t₀) / (t - t₀) := by rw [hmul]
  linarith


end VerticalSharpness

end CarnotGroup
