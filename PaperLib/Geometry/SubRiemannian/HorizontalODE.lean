module

public import PaperLib.Geometry.SubRiemannian.CarnotNilpotency

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Horizontal Coordinate ODEs and Curve Pansu Differentiability

This module proves Pansu differentiability along horizontal coordinate ODE trajectories in
arbitrary stratified Carnot groups (`CarnotGroup`), under standard Lean axioms:

1. Dilation equivariance `CarnotGroup.dilationCLM_leftTransDiff`.
2. Curve Pansu differentiability at Lebesgue points, continuity points, and almost everywhere
   along horizontal ODE trajectories (`CarnotGroup.hasCurvePansuDerivWithinAt_of_lebesgue_point`,
   `CarnotGroup.hasCurvePansuDerivWithinAt_of_continuousWithinAt`,
   `CarnotGroup.hasCurvePansuDerivWithinAt_of_continuousAt`,
   `CarnotGroup.ae_hasCurvePansuDerivWithinAt_of_horizontal_ode`).

3. Strict upper-triangularity of `leftTransDiff` with respect to `natWeight` and explicit global
   quadrature solving the horizontal ODE for arbitrary continuous horizontal controls
   (`CarnotGroup.leftTransDiff_congr_of_lt_natWeight`,
   `CarnotGroup.exists_curve_of_continuous_control`).

## Main declarations

- `CarnotGroup.dilationCLM_leftTransDiff`
- `CarnotGroup.hasCurvePansuDerivWithinAt_of_lebesgue_point`
- `CarnotGroup.hasCurvePansuDerivWithinAt_of_continuousWithinAt`
- `CarnotGroup.hasCurvePansuDerivWithinAt_of_continuousAt`
- `CarnotGroup.ae_hasCurvePansuDerivWithinAt_of_horizontal_ode`
- `CarnotGroup.leftTransDiff_congr_of_lt_natWeight`
- `CarnotGroup.exists_curve_of_continuous_control`

## References

* Gareth Speight, Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin
  Approximation for Curves in Carnot Groups*, arXiv:2505.14678 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace CarnotGroup

/-! ### 3. 1D Horizontal Coordinate ODEs and Lipschitz Curve Pansu Differentiability -/

section HorizontalODEAndCurvePansu

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private theorem dilation_horizontalEmbed_real {r : ℝ} (hr : 0 < r) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin (horDim G))) :
    HomogeneousGroup.dilation r (horizontalEmbed (τ • v)) = horizontalEmbed ((r * τ) • v) := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [mul_smul, horizontalEmbed_smul hr.le]
  · have hneg : 0 ≤ -τ := by linarith
    have h1 : τ • v = -((-τ) • v) := by simp
    have h2 : (r * τ) • v = -(r • ((-τ) • v)) := by rw [mul_smul]; simp
    rw [h1, h2, horizontalEmbed_neg, horizontalEmbed_neg, HomogeneousGroup.dilation_inv hr,
      horizontalEmbed_smul hr.le]

/-- **Dilation homogeneity of `leftTransDiff`**: for `r > 0`,
`dilationCLM r (leftTransDiff u v) = r • leftTransDiff (polyDil r u) v`. -/
theorem dilationCLM_leftTransDiff {r : ℝ} (hr : 0 < r)
    (u : Fin (HomogeneousGroup.dim G) → ℝ) (v : EuclideanSpace ℝ (Fin (horDim G))) :
    HomogeneousGroup.dilationCLM r (leftTransDiff (G := G) u v) =
      r • leftTransDiff (G := G) (polyDil r u) v := by
  let x : G := HomogeneousGroup.coords.symm u
  have hx : HomogeneousGroup.coords x = u := HomogeneousGroup.coords.apply_symm_apply u
  have hrx : HomogeneousGroup.coords (HomogeneousGroup.dilation r x) = polyDil (G := G) r u := by
    rw [← HomogeneousGroup.dilationCLM_coords, hx, polyDil_eq_dilationCLM hr]
  have hd₁ : HasDerivAt
      (fun τ : ℝ ↦ HomogeneousGroup.dilationCLM r
        (HomogeneousGroup.coords (x * horizontalEmbed (τ • v))))
      (HomogeneousGroup.dilationCLM r (leftTransDiff (G := G) u v)) 0 := by
    have hc := hasDerivAt_coords_mul_horizontalEmbed x v
    rw [hx] at hc
    exact (HomogeneousGroup.dilationCLM (G := G) r).hasFDerivAt.comp_hasDerivAt 0 hc
  have hd₂ : HasDerivAt
      (fun τ : ℝ ↦ HomogeneousGroup.coords
        (HomogeneousGroup.dilation r x * horizontalEmbed ((r * τ) • v)))
      (r • leftTransDiff (G := G) (polyDil r u) v) 0 := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ r * τ) r (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    have hbase := hasDerivAt_coords_mul_horizontalEmbed (HomogeneousGroup.dilation r x) v
    rw [hrx] at hbase
    have hbase' : HasDerivAt
        (fun τ : ℝ ↦ HomogeneousGroup.coords
          (HomogeneousGroup.dilation r x * horizontalEmbed (τ • v)))
        (leftTransDiff (G := G) (polyDil r u) v) (r * (0 : ℝ)) := by
      simpa [mul_zero] using hbase
    exact hbase'.scomp (0 : ℝ) hlin
  have heq : (fun τ : ℝ ↦ HomogeneousGroup.dilationCLM r
        (HomogeneousGroup.coords (x * horizontalEmbed (τ • v)))) =
      fun τ : ℝ ↦ HomogeneousGroup.coords
        (HomogeneousGroup.dilation r x * horizontalEmbed ((r * τ) • v)) := by
    ext τ
    rw [HomogeneousGroup.dilationCLM_coords, HomogeneousGroup.dilation_mul hr,
      dilation_horizontalEmbed_real hr]
  rw [heq] at hd₁
  exact hd₁.unique hd₂

/-- Left-translated integral equation deduced from a horizontal coordinate ODE on `Icc a b`. -/
private theorem coords_inv_mul_eq_integral_of_horizontal_ode
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → G} (hγ : ContinuousOn γ (Icc a b))
    {u : ℝ → EuclideanSpace ℝ (Fin (horDim G))} (hu : IntegrableOn u (Icc a b) volume)
    (hode : ∀ t ∈ Icc a b, HomogeneousGroup.coords (γ t) =
      HomogeneousGroup.coords (γ a) +
        ∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ)) (u τ))
    {t₀ s : ℝ} (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Icc a b) :
    HomogeneousGroup.coords ((γ t₀)⁻¹ * γ s) =
      ∫ τ in t₀..s, leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ τ)) (u τ) := by
  let F : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun τ ↦ leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ)) (u τ)
  have hF_int : IntegrableOn F (Icc a b) volume := by
    have hcont : ContinuousOn
        (fun τ ↦ leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ))) (Icc a b) :=
      (contDiff_leftTransDiff (G := G)).continuous.continuousOn.comp
        (HomogeneousGroup.coords.continuous.continuousOn.comp hγ (mapsTo_univ _ _))
        (mapsTo_univ _ _)
    obtain ⟨C_L, hCL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine Integrable.mono' (hu.norm.const_mul C_L)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (horDim G)) →L[ℝ]
          Fin (HomogeneousGroup.dim G) → ℝ)).aestronglyMeasurable_comp₂
        (hcont.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hCL τ hτ)
      (norm_nonneg _))
  have hF_ivl : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, IntervalIntegrable F volume x y := fun x hx y hy ↦ by
    exact (hF_int.mono_set (uIcc_subset_Icc hx hy)).intervalIntegrable
  let x₀ := γ t₀
  let u₀ := HomogeneousGroup.coords x₀⁻¹
  let L_inv : (Fin (HomogeneousGroup.dim G) → ℝ) → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun w ↦ HomogeneousGroup.mulCoords (G := G) u₀ w
  let G_rel : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun τ ↦ leftTransDiff (G := G) (HomogeneousGroup.coords (x₀⁻¹ * γ τ)) (u τ)
  have hrel_eq : ∀ τ, G_rel τ = (fderiv ℝ L_inv (HomogeneousGroup.coords (γ τ))) (F τ) := fun τ ↦ by
    symm
    simpa [L_inv, u₀, F, HomogeneousGroup.mulCoords_coords] using
      fderiv_mulCoords_left_leftTransDiff u₀ (HomogeneousGroup.coords (γ τ)) (u τ)
  have hfd_cont : ContinuousOn (fun τ ↦ fderiv ℝ L_inv (HomogeneousGroup.coords (γ τ)))
      (Icc a b) :=
    (((contDiff_mulCoords_left (G := G) u₀).continuous_fderiv (by simp)).continuousOn).comp
      (HomogeneousGroup.coords.continuous.continuousOn.comp hγ (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  have hG_int : IntegrableOn G_rel (Icc a b) volume := by
    have hrel_on : IntegrableOn (fun τ ↦ fderiv ℝ L_inv (HomogeneousGroup.coords (γ τ)) (F τ))
        (Icc a b) volume := by
      obtain ⟨C_D, hCD⟩ := isCompact_Icc.exists_bound_of_continuousOn hfd_cont
      refine Integrable.mono' (hF_int.norm.const_mul C_D)
        ((ContinuousLinearMap.id ℝ ((Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ]
            Fin (HomogeneousGroup.dim G) → ℝ)).aestronglyMeasurable_comp₂
          (hfd_cont.aestronglyMeasurable measurableSet_Icc) hF_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hCD τ hτ)
        (norm_nonneg _))
    exact hrel_on.congr_fun (fun τ _ ↦ (hrel_eq τ).symm) measurableSet_Icc
  have hG_ivl : IntervalIntegrable G_rel volume t₀ s :=
    (hG_int.mono_set (uIcc_subset_Icc ht₀ hs)).intervalIntegrable
  let ψ : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) :=
    fun t ↦ HomogeneousGroup.coords (γ a) + ∫ τ in a..t, F τ
  have hψ_eq : EqOn (HomogeneousGroup.coords ∘ γ) ψ (Icc a b) := fun t ht ↦ hode t ht
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a) (b := b)).image_of_continuousOn
    (HomogeneousGroup.coords.continuous.continuousOn.comp hγ (mapsTo_univ _ _))).isBounded
    |>.subset_closedBall 0
  let M' : ℝ := max M 1
  have hψ_mem : ∀ t ∈ Icc a b, ψ t ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M' :=
    fun t ht ↦ closedBall_subset_closedBall (le_max_left M 1)
      (by
        have h1 : HomogeneousGroup.coords (γ t) = ψ t := hψ_eq ht
        rw [← h1]; exact hM ⟨t, ht, rfl⟩)
  obtain ⟨K_L, hLip_L⟩ := (contDiff_mulCoords_left (G := G) u₀).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall 0 M') (isCompact_closedBall 0 M')
  have hcoord_ac : ∀ i : Fin (HomogeneousGroup.dim G),
      AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (γ t) i) t₀ s := fun i ↦ by
    let proj_i : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    let f_i : ℝ → ℝ := fun τ ↦ if τ ∈ Icc a b then (F τ) i else 0
    have hf_i_int : IntervalIntegrable f_i volume a b := by
      have hf_on : IntegrableOn f_i (Icc a b) volume := by
        have hcomp : IntegrableOn (fun τ ↦ proj_i (F τ)) (Icc a b) volume :=
          ContinuousLinearMap.integrable_comp proj_i hF_int
        exact hcomp.congr_fun (fun τ hτ ↦ by
          dsimp [f_i, proj_i]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hτ).elim)]) measurableSet_Icc
      exact (uIcc_of_le hab ▸ hf_on).intervalIntegrable
    have h_ac_int : AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (γ a) i +
        ∫ τ in a..t, f_i τ) a b := by
      have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ HomogeneousGroup.coords (γ a) i) a b :=
        (LipschitzWith.const' (HomogeneousGroup.coords (γ a) i)
          (K := 0)).lipschitzOnWith.absolutelyContinuousOnInterval
      have h1 := hf_i_int.absolutelyContinuousOnInterval_intervalIntegral
        (c := a) (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
      exact h0.add h1
    have heq_on : EqOn (fun t ↦ HomogeneousGroup.coords (γ a) i + ∫ τ in a..t, f_i τ)
        (fun t ↦ HomogeneousGroup.coords (γ t) i) (uIcc a b) := fun t ht ↦ by
      rw [uIcc_of_le hab] at ht
      have hint_eq : ∫ τ in a..t, f_i τ = proj_i (∫ τ in a..t, F τ) := by
        rw [← proj_i.intervalIntegral_comp_comm (hF_ivl a (left_mem_Icc.mpr hab) t ht)]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
        have hτ' : τ ∈ Icc a b :=
          (uIcc_subset_Icc (left_mem_Icc.mpr hab) ht) (uIoc_subset_uIcc hτ)
        dsimp [f_i, proj_i]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hτ').elim)]
      change HomogeneousGroup.coords (γ a) i + ∫ τ in a..t, f_i τ =
        HomogeneousGroup.coords (γ t) i
      rw [hint_eq, hode t ht]; rfl
    exact (h_ac_int.congr heq_on).mono (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc ht₀ hs)
  have hcomp_ac : ∀ i : Fin (HomogeneousGroup.dim G),
      AbsolutelyContinuousOnInterval (fun t ↦ HomogeneousGroup.coords (x₀⁻¹ * γ t) i) t₀ s :=
    fun i ↦ by
    have hγ_ac : AbsolutelyContinuousOnInterval (HomogeneousGroup.coords ∘ γ) t₀ s := by
      rw [absolutelyContinuousOnInterval_iff]
      intro ε hε
      have hdpos : (0 : ℝ) < HomogeneousGroup.dim G := by
        exact_mod_cast HomogeneousGroup.dim_pos (G := G)
      have hi_ε : ∀ j : Fin (HomogeneousGroup.dim G), ∃ δ > 0,
          ∀ E ∈ AbsolutelyContinuousOnInterval.disjWithin t₀ s,
          ∑ k ∈ Finset.range E.1, dist (E.2 k).1 (E.2 k).2 < δ →
          ∑ k ∈ Finset.range E.1,
            dist (HomogeneousGroup.coords (γ (E.2 k).1) j)
              (HomogeneousGroup.coords (γ (E.2 k).2) j) < ε / (HomogeneousGroup.dim G + 1) :=
        fun j ↦ (absolutelyContinuousOnInterval_iff _ t₀ s).mp (hcoord_ac j)
          (ε / (HomogeneousGroup.dim G + 1)) (by positivity)
      choose δ_j hδ_pos hδ_bd using hi_ε
      let j₀ : Fin (HomogeneousGroup.dim G) := ⟨0, HomogeneousGroup.dim_pos (G := G)⟩
      let δ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ δ_j
      have hδ : 0 < δ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j
      refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
      have hterm : ∀ k ∈ Finset.range E.1,
          dist (HomogeneousGroup.coords (γ (E.2 k).1)) (HomogeneousGroup.coords (γ (E.2 k).2)) ≤
            ∑ j : Fin (HomogeneousGroup.dim G),
              dist (HomogeneousGroup.coords (γ (E.2 k).1) j)
                (HomogeneousGroup.coords (γ (E.2 k).2) j) := fun k _ ↦ by
        rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)]
        intro j
        exact Finset.single_le_sum (f := fun l ↦
          dist (HomogeneousGroup.coords (γ (E.2 k).1) l)
            (HomogeneousGroup.coords (γ (E.2 k).2) l)) (fun _ _ ↦ dist_nonneg) (Finset.mem_univ j)
      calc ∑ k ∈ Finset.range E.1,
            dist (HomogeneousGroup.coords (γ (E.2 k).1)) (HomogeneousGroup.coords (γ (E.2 k).2))
        _ ≤ ∑ k ∈ Finset.range E.1, ∑ j : Fin (HomogeneousGroup.dim G),
              dist (HomogeneousGroup.coords (γ (E.2 k).1) j)
                (HomogeneousGroup.coords (γ (E.2 k).2) j) := Finset.sum_le_sum hterm
        _ = ∑ j : Fin (HomogeneousGroup.dim G), ∑ k ∈ Finset.range E.1,
              dist (HomogeneousGroup.coords (γ (E.2 k).1) j)
                (HomogeneousGroup.coords (γ (E.2 k).2) j) := Finset.sum_comm
        _ < ∑ _j : Fin (HomogeneousGroup.dim G), ε / (HomogeneousGroup.dim G + 1) :=
            Finset.sum_lt_sum_of_nonempty ⟨j₀, Finset.mem_univ j₀⟩ fun j _ ↦
              hδ_bd j E hE (hlen.trans_le (Finset.inf'_le _ (Finset.mem_univ j)))
        _ ≤ ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
    have hL_ac : AbsolutelyContinuousOnInterval
        (fun t ↦ L_inv (HomogeneousGroup.coords (γ t))) t₀ s :=
      hLip_L.comp_absolutelyContinuousOnInterval (fun t ht ↦ by
        have ht' : t ∈ Icc a b := uIcc_subset_Icc ht₀ hs ht
        have h1 : HomogeneousGroup.coords (γ t) = ψ t := hψ_eq ht'
        rw [h1]; exact hψ_mem t ht') hγ_ac
    have hpi_i := (LipschitzWith.eval (ι := Fin (HomogeneousGroup.dim G))
      (α := fun _ ↦ ℝ) i).comp_absolutelyContinuousOnInterval hL_ac
    refine hpi_i.congr fun t _ ↦ ?_
    change HomogeneousGroup.mulCoords (G := G) (HomogeneousGroup.coords x₀⁻¹)
      (HomogeneousGroup.coords (γ t)) i = HomogeneousGroup.coords (x₀⁻¹ * γ t) i
    rw [HomogeneousGroup.mulCoords_coords]
  have hae_F_deriv : ∀ᵐ τ ∂volume, τ ∈ Ioo a b →
      HasDerivAt (fun t ↦ HomogeneousGroup.coords (γ t)) (F τ) τ := by
    have hF_ivl_ab : IntervalIntegrable F volume a b := hF_ivl a (left_mem_Icc.mpr hab) b
      (right_mem_Icc.mpr hab)
    filter_upwards [hF_ivl_ab.ae_hasDerivAt_integral] with τ hτ hmem
    have hda := hτ (Ioo_subset_Icc_self hmem |> fun h ↦ (uIcc_of_le hab).symm ▸ h)
      a (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
    have hda' := hda.const_add (HomogeneousGroup.coords (γ a))
    exact hda'.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hmem.1 hmem.2)
      fun t ht ↦ hode t (Ioo_subset_Icc_self ht))
  have hae_G_deriv : ∀ᵐ τ ∂volume, τ ∈ uIcc t₀ s →
      HasDerivAt (fun t ↦ HomogeneousGroup.coords (x₀⁻¹ * γ t)) (G_rel τ) τ := by
    have hne_a : ∀ᵐ τ ∂volume, τ ≠ a := by simp [ae_iff, measure_singleton]
    have hne_b : ∀ᵐ τ ∂volume, τ ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hae_F_deriv, hne_a, hne_b] with τ hτ hna hnb hmem
    have hIcc : τ ∈ Icc a b := uIcc_subset_Icc ht₀ hs hmem
    have hIoo : τ ∈ Ioo a b :=
      ⟨lt_of_le_of_ne hIcc.1 hna.symm, lt_of_le_of_ne hIcc.2 hnb⟩
    have hF_d := hτ hIoo
    have hL_d := ((contDiff_mulCoords_left (G := G) u₀).differentiable (by simp)
      (HomogeneousGroup.coords (γ τ))).hasFDerivAt
    have heq_f : (fun t ↦ HomogeneousGroup.coords (x₀⁻¹ * γ t)) =
        (L_inv ∘ (HomogeneousGroup.coords ∘ γ)) := by
      ext t i
      dsimp [L_inv, u₀, Function.comp_apply]
      rw [HomogeneousGroup.mulCoords_coords]
    have hcomp' : HasDerivAt (fun t ↦ HomogeneousGroup.coords (x₀⁻¹ * γ t))
        ((fderiv ℝ L_inv (HomogeneousGroup.coords (γ τ))) (F τ)) τ := by
      rw [heq_f]
      exact hL_d.comp_hasDerivAt τ hF_d
    rw [hrel_eq τ]; exact hcomp'
  ext i
  let proj_i : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcomp_int := proj_i.intervalIntegral_comp_comm hG_ivl
  have hftc := (hcomp_ac i).integral_deriv_eq_sub
  have hae_deriv_i : ∀ᵐ τ ∂volume, τ ∈ Set.uIoc t₀ s →
      deriv (fun t ↦ HomogeneousGroup.coords (x₀⁻¹ * γ t) i) τ = (G_rel τ) i := by
    filter_upwards [hae_G_deriv] with τ hτ hmem
    exact ((proj_i.hasFDerivAt.comp_hasDerivAt τ (hτ (uIoc_subset_uIcc hmem))).deriv)
  have hzero : HomogeneousGroup.coords (x₀⁻¹ * γ t₀) i = 0 := by
    simp [x₀]
  have heq_proj : (∫ τ in t₀..s, G_rel τ) i = ∫ τ in t₀..s, (G_rel τ) i := by
    change proj_i (∫ τ in t₀..s, G_rel τ) = ∫ τ in t₀..s, proj_i (G_rel τ)
    exact hcomp_int.symm
  change HomogeneousGroup.coords ((γ t₀)⁻¹ * γ s) i = (∫ τ in t₀..s, G_rel τ) i
  rw [heq_proj, intervalIntegral.integral_congr_ae (by
    filter_upwards [hae_deriv_i] with τ hτ hmem; exact (hτ hmem).symm), hftc, hzero, sub_zero]

/-- **Curve Pansu differentiability at a Lebesgue point of a horizontal ODE**: if `γ : ℝ → G` is
continuous on `Icc a b` (`a ≤ b`), `u : ℝ → EuclideanSpace ℝ (Fin (horDim G))` is integrable on
`Icc a b`, `γ` satisfies the coordinate ODE
`coords (γ t) = coords (γ a) + ∫ τ in a..t, leftTransDiff (coords (γ τ)) (u τ)` on `Icc a b`, and
`t₀ ∈ Icc a b` is a Lebesgue continuity point of `u` within `Icc a b`
(`∫ τ in t₀..(t₀ + h), ‖u τ - u t₀‖ / |h| → 0` as `t₀ + h → t₀` in `Icc a b \ {t₀}`), then
`HasCurvePansuDerivWithinAt γ (u t₀) (Icc a b) t₀`. -/
theorem hasCurvePansuDerivWithinAt_of_lebesgue_point
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → G} (hγ : ContinuousOn γ (Icc a b))
    {u : ℝ → EuclideanSpace ℝ (Fin (horDim G))} (hu : IntegrableOn u (Icc a b) volume)
    (hode : ∀ t ∈ Icc a b, HomogeneousGroup.coords (γ t) =
      HomogeneousGroup.coords (γ a) +
        ∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ)) (u τ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hleb : Tendsto (fun t ↦ (|t - t₀|)⁻¹ * |∫ τ in t₀..t, ‖u τ - u t₀‖|)
      (𝓝[Icc a b \ {t₀}] t₀) (𝓝 0)) :
    HasCurvePansuDerivWithinAt γ (u t₀) (Icc a b) t₀ := by
  rw [hasCurvePansuDerivWithinAt_def, Metric.tendsto_nhds]
  intro ε hε
  let v₀ := u t₀
  let R_emb : ℝ := ‖v₀‖ + 1
  obtain ⟨K_c, hKc_pos, hLip_c⟩ := exists_lipschitzOnWith_coords_closedBall (G := G) R_emb
  let B_coord : ℝ := ‖HomogeneousGroup.coords (1 : G)‖ + (K_c : ℝ) * R_emb + 2
  have hBc_pos : 0 < B_coord := by positivity
  obtain ⟨L_tr, hLtr_lip⟩ := (contDiff_leftTransDiff (G := G)).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_coord)
    (isCompact_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_coord)
  obtain ⟨C_tr₀, hCtr₀⟩ := (isCompact_closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ)
    B_coord).bddAbove_image (contDiff_leftTransDiff (G := G)).continuous.norm.continuousOn
  let C_tr : ℝ := max C_tr₀ 1
  have hCtr_pos : 0 < C_tr := lt_of_lt_of_le zero_lt_one (le_max_right C_tr₀ 1)
  let B_lip : ℝ := (L_tr : ℝ) * (‖v₀‖ + 1) + 1
  have hB_pos : 0 < B_lip := by positivity
  let C_ode : ℝ := C_tr * (1 + B_lip * Real.exp B_lip)
  have hCode_pos : 0 < C_ode := by positivity
  have hcoords_ball : ∀ w ∈ closedBall (1 : G) R_emb,
      HomogeneousGroup.coords w ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_coord :=
    fun w hw ↦ by
      have hd := hLip_c.dist_le_mul w hw 1 (mem_closedBall_self (by positivity))
      rw [dist_eq_norm, dist_one_right] at hd
      rw [mem_closedBall, dist_zero_right]
      calc ‖HomogeneousGroup.coords w‖
        _ ≤ ‖HomogeneousGroup.coords w - HomogeneousGroup.coords (1 : G)‖ +
              ‖HomogeneousGroup.coords (1 : G)‖ := norm_le_norm_sub_add _ _
        _ ≤ (K_c : ℝ) * homNorm w + ‖HomogeneousGroup.coords (1 : G)‖ :=
            add_le_add_left hd _
        _ ≤ B_coord := by
            have hnw : homNorm w ≤ R_emb := by
              rw [← dist_one_right]; exact mem_closedBall.mp hw
            dsimp [B_coord]
            nlinarith [K_c.coe_nonneg]
  have hemb_ball : ∀ θ ∈ Icc (-1 : ℝ) 1, horizontalEmbed (θ • v₀) ∈ closedBall (1 : G) R_emb :=
    fun θ hθ ↦ by
      rw [mem_closedBall, dist_one_right, homNorm_horizontalEmbed, norm_smul, Real.norm_eq_abs]
      have h1 : |θ| ≤ 1 := abs_le.mpr ⟨hθ.1, hθ.2⟩
      dsimp [R_emb]
      nlinarith [norm_nonneg v₀]
  have hcont_symm : ContinuousAt (HomogeneousGroup.coords (G := G)).symm
      (HomogeneousGroup.coords (horizontalEmbed v₀)) :=
    HomogeneousGroup.coords.symm.continuous.continuousAt
  have hsymm_unif : ∃ δ₀ > 0, ∀ z₁ z₂ : Fin (HomogeneousGroup.dim G) → ℝ,
      z₁ ∈ closedBall 0 B_coord → z₂ ∈ closedBall 0 B_coord →
      ‖z₁ - z₂‖ < δ₀ →
      dist ((HomogeneousGroup.coords (G := G)).symm z₁)
        ((HomogeneousGroup.coords (G := G)).symm z₂) < ε := by
    have hunif : UniformContinuousOn (HomogeneousGroup.coords (G := G)).symm
        (closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) B_coord) :=
      (isCompact_closedBall 0 B_coord).uniformContinuousOn_of_continuous
        HomogeneousGroup.coords.symm.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ₀, hδ₀, hfun⟩ := hunif ε hε
    exact ⟨δ₀, hδ₀, fun z₁ z₂ hz₁ hz₂ hdist ↦ hfun z₁ hz₁ z₂ hz₂ (by rwa [dist_eq_norm])⟩
  obtain ⟨δ₀, hδ₀_pos, hsymm_δ⟩ := hsymm_unif
  let δ₁ := min δ₀ 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos zero_lt_one
  have hev_cont : ∀ᶠ t in 𝓝[Icc a b \ {t₀}] t₀,
      C_ode * ((|t - t₀|)⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) <
        min (1 / (4 * (1 + B_lip * Real.exp B_lip))) δ₁ := by
    have hmul := hleb.const_mul C_ode
    rw [mul_zero] at hmul
    exact hmul.eventually (Iio_mem_nhds (lt_min (by positivity) hδ₁_pos))
  have hgron_loc : ∀ t ∈ Icc a b \ {t₀},
      C_ode * ((|t - t₀|)⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) <
        min (1 / (4 * (1 + B_lip * Real.exp B_lip))) δ₁ →
      dist ((γ t₀)⁻¹ * γ t) (horizontalEmbed ((t - t₀) • v₀)) / |t - t₀| < ε := by
    intro t ⟨ht_Icc, ht_ne⟩ hsmall
    let h := t - t₀
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr ht_ne
    let r := |h|
    have hr_pos : 0 < r := abs_pos.mpr hh_ne
    let sgn : ℝ := if 0 < h then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_h : sgn * r = h := by
      dsimp [sgn, r]
      rcases lt_or_gt_of_ne hh_ne with hlt | hgt
      · rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim ((not_lt.mpr hlt.le) hc)), abs_of_neg hlt]
        ring
      · rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hgt)), abs_of_pos hgt]
        ring
    let α : ℝ → G := fun θ ↦ HomogeneousGroup.dilation r⁻¹ ((γ t₀)⁻¹ * γ (t₀ + θ * h))
    let β : ℝ → G := fun θ ↦ horizontalEmbed ((θ * sgn) • v₀)
    let xα : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) := fun θ ↦ HomogeneousGroup.coords (α θ)
    let xβ : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) := fun θ ↦ HomogeneousGroup.coords (β θ)
    have hxα0 : xα 0 = 0 := by simp [xα, α]
    have hxβ0 : xβ 0 = 0 := by simp [xβ, β]
    have htθ_mem : ∀ θ ∈ Icc (0 : ℝ) 1, t₀ + θ * h ∈ Icc a b := fun θ hθ ↦ by
      have hconv : t₀ + θ * h = (1 - θ) * t₀ + θ * t := by dsimp [h]; ring
      rw [hconv]
      exact (convex_Icc a b) ht₀ ht_Icc (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    have hα_ode : ∀ θ ∈ Icc (0 : ℝ) 1,
        xα θ = ∫ s in (0 : ℝ)..θ,
          leftTransDiff (G := G) (xα s) (sgn • u (t₀ + s * h)) := fun θ hθ ↦ by
      have hinv := coords_inv_mul_eq_integral_of_horizontal_ode hab hγ hu hode ht₀
        (htθ_mem θ hθ)
      have hscale : xα θ = HomogeneousGroup.dilationCLM r⁻¹
          (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ (t₀ + θ * h))) := by
        dsimp [xα, α]; rw [← HomogeneousGroup.dilationCLM_coords]
      rw [hscale, hinv]
      have hF_rel_int : IntervalIntegrable
          (fun τ ↦ leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ τ)) (u τ))
          volume t₀ (t₀ + θ * h) := by
        have hrel_cont : ContinuousOn
            (fun τ ↦ leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ τ)))
            (Icc a b) :=
          (contDiff_leftTransDiff (G := G)).continuous.continuousOn.comp
            (HomogeneousGroup.coords.continuous.continuousOn.comp
              ((continuous_const_mul _).continuousOn.comp hγ (mapsTo_univ _ _))
              (mapsTo_univ _ _)) (mapsTo_univ _ _)
        obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hrel_cont
        have hint : IntegrableOn
            (fun τ ↦ leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ τ)) (u τ))
            (Icc a b) volume := by
          refine Integrable.mono' (hu.norm.const_mul C₀)
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (horDim G)) →L[ℝ]
                Fin (HomogeneousGroup.dim G) → ℝ)).aestronglyMeasurable_comp₂
              (hrel_cont.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC₀ τ hτ)
            (norm_nonneg _))
        exact (hint.mono_set (uIcc_subset_Icc ht₀ (htθ_mem θ hθ))).intervalIntegrable
      rw [← (HomogeneousGroup.dilationCLM (G := G) r⁻¹).intervalIntegral_comp_comm hF_rel_int]
      have hcov' : ∫ τ in t₀..(t₀ + θ * h),
          HomogeneousGroup.dilationCLM r⁻¹
            (leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ τ)) (u τ)) =
        h • ∫ s in (0 : ℝ)..θ,
          HomogeneousGroup.dilationCLM r⁻¹
            (leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ (t₀ + s * h)))
              (u (t₀ + s * h))) := by
        have hcomp := intervalIntegral.smul_integral_comp_add_mul
          (fun τ ↦ HomogeneousGroup.dilationCLM r⁻¹
            (leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ τ)) (u τ))) h t₀
          (a := 0) (b := θ)
        simp only [mul_zero, add_zero] at hcomp
        have hswap : (∫ s in (0 : ℝ)..θ,
            HomogeneousGroup.dilationCLM r⁻¹
              (leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ (t₀ + s * h)))
                (u (t₀ + s * h)))) =
            ∫ x in (0 : ℝ)..θ,
              HomogeneousGroup.dilationCLM r⁻¹
                (leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ (t₀ + h * x)))
                  (u (t₀ + h * x))) :=
          intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ by
            rw [mul_comm s h])
        rw [hswap, mul_comm θ h, hcomp]
      rw [hcov', ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
      have hu_s : HomogeneousGroup.coords ((γ t₀)⁻¹ * γ (t₀ + s * h)) =
          polyDil (G := G) r (xα s) := by
        dsimp [xα, α]
        rw [polyDil_eq_dilationCLM hr_pos, HomogeneousGroup.dilationCLM_coords,
          HomogeneousGroup.dilation_dilation_inv hr_pos]
      have hstep_eq : HomogeneousGroup.dilationCLM r⁻¹
          (leftTransDiff (G := G) (HomogeneousGroup.coords ((γ t₀)⁻¹ * γ (t₀ + s * h)))
            (u (t₀ + s * h))) =
          r⁻¹ • leftTransDiff (G := G) (xα s) (u (t₀ + s * h)) := by
        have hdil := dilationCLM_leftTransDiff (G := G) hr_pos (xα s) (u (t₀ + s * h))
        rw [← hu_s] at hdil
        have happly := (congrArg (HomogeneousGroup.dilationCLM (G := G) r⁻¹) hdil).symm
        have hcomp_id : ∀ z, HomogeneousGroup.dilationCLM (G := G) r⁻¹
            (HomogeneousGroup.dilationCLM (G := G) r z) = z := fun z ↦ by
          ext i
          simp only [HomogeneousGroup.dilationCLM_apply]
          rw [← mul_assoc, ← Real.mul_rpow (inv_pos.mpr hr_pos).le hr_pos.le,
            inv_mul_cancel₀ hr_pos.ne', Real.one_rpow, one_mul]
        rw [hcomp_id, map_smul] at happly
        have happly' := congrArg (r⁻¹ • ·) happly
        rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul] at happly'
        exact happly'
      rw [hstep_eq, smul_smul, show h * r⁻¹ = sgn by
        dsimp [sgn, r]; rcases lt_or_gt_of_ne hh_ne with hlt | hgt
        · rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim ((not_lt.mpr hlt.le) hc)), abs_of_neg hlt]
          field_simp [hlt.ne]
        · rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hgt)), abs_of_pos hgt]
          field_simp [hgt.ne'], ← map_smul]
    have hxβ_ode : ∀ θ ∈ Icc (0 : ℝ) 1,
        xβ θ = ∫ s in (0 : ℝ)..θ, leftTransDiff (G := G) (xβ s) (sgn • v₀) := fun θ _ ↦ by
      have hderiv : ∀ s : ℝ, HasDerivAt xβ (leftTransDiff (G := G) (xβ s) (sgn • v₀)) s :=
        fun s ↦ by
        have hray0 := hasDerivAt_coords_mul_horizontalEmbed (β s) (sgn • v₀)
        have heq_f' :
            (fun τ : ℝ ↦ HomogeneousGroup.coords (β s * horizontalEmbed (τ • (sgn • v₀)))) =
              fun τ ↦ xβ (s + τ) := by
          ext τ
          dsimp [xβ, β]
          have hsm : s • (sgn • v₀) + τ • (sgn • v₀) = ((s + τ) * sgn) • v₀ := by
            rw [smul_smul, smul_smul, ← add_smul, add_mul]
          have hemb := (horizontalEmbed_add_smul s τ (sgn • v₀)).symm
          rw [add_smul, hsm] at hemb
          rw [smul_smul s sgn v₀] at hemb
          rw [hemb]
        rw [heq_f'] at hray0
        have hshift : HasDerivAt (fun t : ℝ ↦ t - s) 1 s := by
          simpa using (hasDerivAt_id s).sub_const s
        have hray0' : HasDerivAt (fun τ ↦ xβ (s + τ))
            (leftTransDiff (G := G) (HomogeneousGroup.coords (β s)) (sgn • v₀)) (s - s) := by
          simpa [sub_self] using hray0
        have hcomp := hray0'.scomp (h := fun t : ℝ ↦ t - s) s hshift
        exact (by simpa [Function.comp_def, one_smul] using hcomp :
          HasDerivAt (fun t ↦ xβ (s + (t - s)))
            (leftTransDiff (G := G) (xβ s) (sgn • v₀)) s).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp)
      have hcont : Continuous (fun s ↦ leftTransDiff (G := G) (xβ s) (sgn • v₀)) :=
        ((contDiff_leftTransDiff (G := G)).continuous.clm_apply continuous_const).comp
          (HomogeneousGroup.coords.continuous.comp
            (continuous_horizontalEmbed.comp ((continuous_id.mul continuous_const).smul
              continuous_const)))
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
        (fun s _ ↦ hderiv s) (hcont.intervalIntegrable 0 θ)
      rw [hxβ0, sub_zero] at hint
      exact hint.symm
    have hα_cont : ContinuousOn xα (Icc 0 1) :=
      HomogeneousGroup.coords.continuous.continuousOn.comp
        ((HomogeneousGroup.continuous_dilation r⁻¹).continuousOn.comp
          ((continuous_const_mul _).continuousOn.comp
            (hγ.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
              fun θ hθ ↦ htθ_mem θ hθ) (mapsTo_univ _ _)) (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have hxβ_mem : ∀ θ ∈ Icc (0 : ℝ) 1,
        xβ θ ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) (B_coord - 1) := fun θ hθ ↦ by
      have hbd : β θ ∈ closedBall (1 : G) R_emb := hemb_ball (θ * sgn) (by
        have h1 : |θ * sgn| ≤ 1 := by
          rw [abs_mul, hsgn_abs, mul_one, abs_of_nonneg hθ.1]; exact hθ.2
        exact abs_le.mp h1)
      have hd := hLip_c.dist_le_mul (β θ) hbd 1 (mem_closedBall_self (by positivity))
      rw [dist_eq_norm, dist_one_right] at hd
      rw [mem_closedBall, dist_zero_right]
      calc ‖xβ θ‖
        _ ≤ ‖HomogeneousGroup.coords (β θ) - HomogeneousGroup.coords (1 : G)‖ +
              ‖HomogeneousGroup.coords (1 : G)‖ := norm_le_norm_sub_add _ _
        _ ≤ (K_c : ℝ) * homNorm (β θ) + ‖HomogeneousGroup.coords (1 : G)‖ := add_le_add_left hd _
        _ ≤ B_coord - 1 := by
            have hnb : homNorm (β θ) ≤ R_emb := by
              rw [← dist_one_right]; exact mem_closedBall.mp hbd
            dsimp [B_coord]; nlinarith [K_c.coe_nonneg]
    let η_avg : ℝ → ℝ := fun θ ↦ C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|)
    have hdiff_bound : ∀ θ ∈ Icc (0 : ℝ) 1,
        (∀ s ∈ Icc (0 : ℝ) θ, ‖xα s‖ ≤ B_coord) →
        ‖xα θ - xβ θ‖ ≤ C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) +
          B_lip * ∫ s in (0 : ℝ)..θ, ‖xα s - xβ s‖ := fun θ hθ hxα_bd ↦ by
      rw [hα_ode θ hθ, hxβ_ode θ hθ]
      have hu_int_01 : IntervalIntegrable (fun s ↦ u (t₀ + s * h)) volume 0 1 := by
        have hu_ivl : IntervalIntegrable u volume t₀ t :=
          (hu.mono_set (uIcc_subset_Icc ht₀ ht_Icc)).intervalIntegrable
        have hu_sh : IntervalIntegrable (fun τ ↦ u (t₀ + τ)) volume 0 h := by
          have h1 : IntervalIntegrable (fun τ ↦ u (τ + t₀)) volume 0 h :=
            (IntervalIntegrable.comp_add_right_iff (a := 0) (b := h) (c := t₀)).2
              (by simpa [h] using hu_ivl)
          exact h1.congr fun τ _ ↦ by rw [add_comm t₀ τ]
        have hcomp_ivl : IntervalIntegrable (fun s ↦ u (t₀ + h * s)) volume 0 1 := by
          have h1 : IntervalIntegrable (fun s ↦ u (t₀ + h * s)) volume (0 / h) (h / h) :=
            (IntervalIntegrable.comp_mul_left_iff
              (f := fun τ ↦ u (t₀ + τ)) (a := 0) (b := h) hh_ne).2 hu_sh
          simpa [zero_div, div_self hh_ne] using h1
        exact hcomp_ivl.congr fun s _ ↦ by rw [mul_comm h s]
      have hα_int_s : IntervalIntegrable
          (fun s ↦ leftTransDiff (G := G) (xα s) (sgn • u (t₀ + s * h))) volume 0 θ := by
        have hcont_l : ContinuousOn (fun s ↦ leftTransDiff (G := G) (xα s)) (Icc 0 1) :=
          (contDiff_leftTransDiff (G := G)).continuous.continuousOn.comp hα_cont (mapsTo_univ _ _)
        obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_l
        have hint_on : IntegrableOn
            (fun s ↦ leftTransDiff (G := G) (xα s) (sgn • u (t₀ + s * h))) (Icc 0 1) volume := by
          have hu_on : IntegrableOn (fun s ↦ sgn • u (t₀ + s * h)) (Icc 0 1) volume :=
            ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hu_int_01).smul sgn
          refine Integrable.mono' (hu_on.norm.const_mul C₀)
            ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (horDim G)) →L[ℝ]
                Fin (HomogeneousGroup.dim G) → ℝ)).aestronglyMeasurable_comp₂
              (hcont_l.aestronglyMeasurable measurableSet_Icc) hu_on.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC₀ s hs)
            (norm_nonneg _))
        exact (hint_on.mono_set (Icc_subset_Icc le_rfl hθ.2 |> fun hsub ↦
          uIcc_of_le hθ.1 ▸ hsub)).intervalIntegrable
      have hβ_int_s : IntervalIntegrable
          (fun s ↦ leftTransDiff (G := G) (xβ s) (sgn • v₀)) volume 0 θ := by
        have hcont : Continuous (fun s ↦ leftTransDiff (G := G) (xβ s) (sgn • v₀)) :=
          ((contDiff_leftTransDiff (G := G)).continuous.clm_apply continuous_const).comp
            (HomogeneousGroup.coords.continuous.comp
              (continuous_horizontalEmbed.comp ((continuous_id.mul continuous_const).smul
                continuous_const)))
        exact hcont.intervalIntegrable 0 θ
      rw [← intervalIntegral.integral_sub hα_int_s hβ_int_s]
      have hsplit_eq : ∀ s : ℝ,
          leftTransDiff (G := G) (xα s) (sgn • u (t₀ + s * h)) -
            leftTransDiff (G := G) (xβ s) (sgn • v₀) =
          leftTransDiff (G := G) (xα s) (sgn • (u (t₀ + s * h) - v₀)) +
            (leftTransDiff (G := G) (xα s) - leftTransDiff (G := G) (xβ s)) (sgn • v₀) :=
        fun s ↦ by
        rw [smul_sub, map_sub, sub_apply]
        abel
      have hmaj_int : IntervalIntegrable
          (fun s ↦ C_tr * ‖u (t₀ + s * h) - v₀‖ + B_lip * ‖xα s - xβ s‖) volume 0 θ := by
        have hu_sub_int : IntervalIntegrable (fun s ↦ ‖u (t₀ + s * h) - v₀‖) volume 0 1 :=
          (hu_int_01.sub intervalIntegrable_const).norm
        have hxβ_cont : ContinuousOn xβ (Icc 0 1) :=
          (HomogeneousGroup.coords.continuous.comp (continuous_horizontalEmbed.comp
            ((continuous_id.mul continuous_const).smul continuous_const))).continuousOn
        have hdiff_cont : ContinuousOn (fun s ↦ ‖xα s - xβ s‖) (Icc 0 θ) :=
          ((hα_cont.sub hxβ_cont).mono (Icc_subset_Icc (le_refl 0) hθ.2)).norm
        exact ((hu_sub_int.mono_set (by
          rw [uIcc_of_le hθ.1, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc (le_refl (0 : ℝ)) hθ.2)).const_mul C_tr).add
          ((hdiff_cont.intervalIntegrable_of_Icc hθ.1).const_mul B_lip)
      have hpt_le : ∀ s ∈ Ioc (0 : ℝ) θ,
          ‖leftTransDiff (G := G) (xα s) (sgn • u (t₀ + s * h)) -
              leftTransDiff (G := G) (xβ s) (sgn • v₀)‖ ≤
            C_tr * ‖u (t₀ + s * h) - v₀‖ + B_lip * ‖xα s - xβ s‖ := fun s hs ↦ by
        have hsIcc : s ∈ Icc 0 θ := Ioc_subset_Icc_self hs
        have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hsIcc.1, hsIcc.2.trans hθ.2⟩
        rw [hsplit_eq s]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have htr_bd : ‖leftTransDiff (G := G) (xα s)‖ ≤ C_tr := by
            have hm := hCtr₀ ⟨xα s, by rw [mem_closedBall, dist_zero_right]; exact hxα_bd s hsIcc,
              rfl⟩
            exact hm.trans (le_max_left C_tr₀ 1)
          calc ‖leftTransDiff (G := G) (xα s) (sgn • (u (t₀ + s * h) - v₀))‖
            _ ≤ ‖leftTransDiff (G := G) (xα s)‖ * ‖sgn • (u (t₀ + s * h) - v₀)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ C_tr * ‖u (t₀ + s * h) - v₀‖ := by
                rw [norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
                exact mul_le_mul_of_nonneg_right htr_bd (norm_nonneg _)
        · have hα_b : xα s ∈ closedBall 0 B_coord := by
            rw [mem_closedBall, dist_zero_right]; exact hxα_bd s hsIcc
          have hβ_b : xβ s ∈ closedBall 0 B_coord :=
            closedBall_subset_closedBall (by linarith) (hxβ_mem s hs01)
          have hlip_app := hLtr_lip.dist_le_mul (xα s) hα_b (xβ s) hβ_b
          rw [dist_eq_norm, dist_eq_norm] at hlip_app
          calc ‖(leftTransDiff (G := G) (xα s) - leftTransDiff (G := G) (xβ s)) (sgn • v₀)‖
            _ ≤ ‖leftTransDiff (G := G) (xα s) - leftTransDiff (G := G) (xβ s)‖ * ‖sgn • v₀‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ ((L_tr : ℝ) * ‖xα s - xβ s‖) * ‖v₀‖ := by
                rw [norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul]
                exact mul_le_mul_of_nonneg_right hlip_app (norm_nonneg _)
            _ ≤ B_lip * ‖xα s - xβ s‖ := by
                have h1 : (L_tr : ℝ) * ‖v₀‖ ≤ B_lip := by
                  dsimp [B_lip]; linarith [L_tr.coe_nonneg]
                calc ((L_tr : ℝ) * ‖xα s - xβ s‖) * ‖v₀‖
                  _ = ((L_tr : ℝ) * ‖v₀‖) * ‖xα s - xβ s‖ := by ring
                  _ ≤ B_lip * ‖xα s - xβ s‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      have hnorm_int : IntervalIntegrable (fun s ↦
          ‖leftTransDiff (G := G) (xα s) (sgn • u (t₀ + s * h)) -
            leftTransDiff (G := G) (xβ s) (sgn • v₀)‖) volume 0 θ :=
        (hα_int_s.sub hβ_int_s).norm
      have hnorm_le := (intervalIntegral.norm_integral_le_integral_norm hθ.1).trans
        (intervalIntegral.integral_mono_on_of_le_Ioo hθ.1 hnorm_int hmaj_int fun s hs ↦
          hpt_le s ⟨hs.1, hs.2.le⟩)
      have hmaj_split : ∫ s in (0 : ℝ)..θ, (C_tr * ‖u (t₀ + s * h) - v₀‖ + B_lip * ‖xα s - xβ s‖) =
          C_tr * (∫ s in (0 : ℝ)..θ, ‖u (t₀ + s * h) - v₀‖) +
            B_lip * (∫ s in (0 : ℝ)..θ, ‖xα s - xβ s‖) := by
        have h1 : IntervalIntegrable (fun s ↦ ‖u (t₀ + s * h) - v₀‖) volume 0 θ :=
          ((hu_int_01.sub intervalIntegrable_const).norm).mono_set
            (by rw [uIcc_of_le hθ.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hθ.2)
        have hxβ_cont : ContinuousOn xβ (Icc 0 1) :=
          (HomogeneousGroup.coords.continuous.comp (continuous_horizontalEmbed.comp
            ((continuous_id.mul continuous_const).smul continuous_const))).continuousOn
        have h2 : IntervalIntegrable (fun s ↦ ‖xα s - xβ s‖) volume 0 θ :=
          ((hα_cont.sub hxβ_cont).mono (Icc_subset_Icc le_rfl hθ.2)).norm.intervalIntegrable_of_Icc
            hθ.1
        rw [intervalIntegral.integral_add (h1.const_mul C_tr) (h2.const_mul B_lip),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have havg_bound : ∫ s in (0 : ℝ)..θ, ‖u (t₀ + s * h) - v₀‖ ≤
          |h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖| := by
        have hle_01 : ∫ s in (0 : ℝ)..θ, ‖u (t₀ + s * h) - v₀‖ ≤
            ∫ s in (0 : ℝ)..1, ‖u (t₀ + s * h) - v₀‖ :=
          intervalIntegral.integral_mono_interval (le_refl 0) hθ.1 hθ.2
            (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
            ((hu_int_01.sub intervalIntegrable_const).norm)
        have hcov_norm : ∫ s in (0 : ℝ)..1, ‖u (t₀ + s * h) - v₀‖ =
            |h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖| := by
          have hc := intervalIntegral.smul_integral_comp_add_mul
            (fun τ ↦ ‖u τ - v₀‖) h t₀ (a := 0) (b := 1)
          simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at hc
          have hsub : ∫ s in (0 : ℝ)..1, ‖u (t₀ + s * h) - v₀‖ =
              ∫ x in (0 : ℝ)..1, ‖u (t₀ + h * x) - v₀‖ :=
            intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ by
              rw [mul_comm s h])
          rw [hsub]
          have hc_abs : |h| * ∫ x in (0 : ℝ)..1, ‖u (t₀ + h * x) - v₀‖ =
              |∫ τ in t₀..t, ‖u τ - v₀‖| := by
            have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, ‖u (t₀ + h * x) - v₀‖ :=
              intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
            have hc' : h * ∫ x in (0 : ℝ)..1, ‖u (t₀ + h * x) - v₀‖ =
                ∫ τ in t₀..t, ‖u τ - v₀‖ := by
              have ht_eq : t₀ + h = t := by dsimp [h]; ring
              calc h * ∫ x in (0 : ℝ)..1, ‖u (t₀ + h * x) - v₀‖
                _ = ∫ x in t₀..t₀ + h, ‖u x - v₀‖ := hc
                _ = ∫ τ in t₀..t, ‖u τ - v₀‖ := by rw [ht_eq]
            rw [← hc', abs_mul, abs_of_nonneg hnonneg]
          rw [← hc_abs, inv_mul_cancel_left₀ (abs_pos.mpr hh_ne).ne']
        exact hle_01.trans_eq hcov_norm
      refine hnorm_le.trans ?_
      have hctr_le : C_tr * (∫ s in (0 : ℝ)..θ, ‖u (t₀ + s * h) - v₀‖) ≤
          C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) :=
        mul_le_mul_of_nonneg_left havg_bound hCtr_pos.le
      calc ∫ s in (0 : ℝ)..θ, (C_tr * ‖u (t₀ + s * h) - v₀‖ + B_lip * ‖xα s - xβ s‖)
        _ = C_tr * (∫ s in (0 : ℝ)..θ, ‖u (t₀ + s * h) - v₀‖) +
              B_lip * (∫ s in (0 : ℝ)..θ, ‖xα s - xβ s‖) := hmaj_split
        _ ≤ C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) +
              B_lip * (∫ s in (0 : ℝ)..θ, ‖xα s - xβ s‖) :=
            add_le_add_left hctr_le _
    have hgron_step : ∀ θ_end ∈ Icc (0 : ℝ) 1,
        (∀ s ∈ Icc (0 : ℝ) θ_end, ‖xα s‖ ≤ B_coord) →
        ∀ θ ∈ Icc (0 : ℝ) θ_end,
          ‖xα θ - xβ θ‖ ≤ (1 + B_lip * Real.exp B_lip) *
            (C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|)) := fun θ_end hθend hxα_bd ↦ by
      let A := C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|)
      let G : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, ‖xα s - xβ s‖
      have hxβ_cont : ContinuousOn xβ (Icc 0 1) :=
        (HomogeneousGroup.coords.continuous.comp (continuous_horizontalEmbed.comp
          ((continuous_id.mul continuous_const).smul continuous_const))).continuousOn
      have hdiff_cont : ContinuousOn (fun s ↦ ‖xα s - xβ s‖) (Icc 0 1) :=
        (hα_cont.sub hxβ_cont).norm
      have hG_cont : ContinuousOn G (Icc 0 θ_end) := by
        have hint0 : IntervalIntegrable (fun s ↦ ‖xα s - xβ s‖) volume 0 θ_end :=
          (hdiff_cont.mono (Icc_subset_Icc le_rfl hθend.2)).intervalIntegrable_of_Icc hθend.1
        exact (intervalIntegral.continuousOn_primitive_interval' hint0
          (by rw [uIcc_of_le hθend.1]; exact left_mem_Icc.mpr hθend.1)).mono
          (by rw [uIcc_of_le hθend.1])
      have hG_deriv : ∀ θ ∈ Ico (0 : ℝ) θ_end, HasDerivWithinAt G ‖xα θ - xβ θ‖ (Ici θ) θ :=
        fun θ hθ ↦ by
        have hint_θ : IntervalIntegrable (fun s ↦ ‖xα s - xβ s‖) volume 0 θ :=
          (hdiff_cont.mono
            (Icc_subset_Icc le_rfl (hθ.2.le.trans hθend.2))).intervalIntegrable_of_Icc hθ.1
        have hIoc_nhds : Ioc θ θ_end ∈ 𝓝[>] θ := Ioc_mem_nhdsGT hθ.2
        have hIcc_nhds : Icc 0 θ_end ∈ 𝓝[>] θ :=
          Filter.mem_of_superset hIoc_nhds fun s hs ↦ ⟨hθ.1.trans hs.1.le, hs.2⟩
        have hcont_w : ContinuousWithinAt (fun s ↦ ‖xα s - xβ s‖) (Ioi θ) θ :=
          ((hdiff_cont.mono (Icc_subset_Icc le_rfl hθend.2)).continuousWithinAt
            ⟨hθ.1, hθ.2.le⟩).mono_of_mem_nhdsWithin hIcc_nhds
        have hsm_w : StronglyMeasurableAtFilter (fun s ↦ ‖xα s - xβ s‖) (𝓝[>] θ) volume :=
          ⟨Icc 0 θ_end, hIcc_nhds,
            ((hdiff_cont.mono (Icc_subset_Icc le_rfl hθend.2)).aestronglyMeasurable
              measurableSet_Icc).mono_set le_rfl⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hint_θ hsm_w hcont_w
      have hG_nn : ∀ θ ∈ Icc 0 θ_end, 0 ≤ G θ := fun θ hθ ↦
        intervalIntegral.integral_nonneg hθ.1 fun _ _ ↦ norm_nonneg _
      have hG0 : ‖G 0‖ ≤ (0 : ℝ) := by simp [G]
      have hG_ode : ∀ θ ∈ Ico 0 θ_end, ‖‖xα θ - xβ θ‖‖ ≤ B_lip * ‖G θ‖ + A := fun θ hθ ↦ by
        have hθIcc : θ ∈ Icc 0 θ_end := Ico_subset_Icc_self hθ
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hG_nn θ hθIcc), add_comm]
        exact hdiff_bound θ ⟨hθ.1, hθ.2.le.trans hθend.2⟩
          (fun s hs ↦ hxα_bd s ⟨hs.1, hs.2.trans hθ.2.le⟩)
      intro θ hθ
      have hG_bd := norm_le_gronwallBound_of_norm_deriv_right_le hG_cont hG_deriv hG0 hG_ode θ hθ
      rw [sub_zero, Real.norm_of_nonneg (hG_nn θ hθ), gronwallBound_of_K_ne_0 hB_pos.ne'] at hG_bd
      simp only [zero_mul, zero_add] at hG_bd
      have hexp_le : Real.exp (B_lip * θ) ≤ Real.exp B_lip :=
        Real.exp_le_exp.mpr (by nlinarith [hθ.1, hθ.2.trans hθend.2])
      have hG_le : G θ ≤ A / B_lip * Real.exp B_lip := by
        calc G θ ≤ A / B_lip * (Real.exp (B_lip * θ) - 1) := hG_bd
          _ ≤ A / B_lip * Real.exp (B_lip * θ) := by
              have hA_nn : 0 ≤ A :=
                mul_nonneg hCtr_pos.le (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _))
              nlinarith [div_nonneg hA_nn hB_pos.le]
          _ ≤ A / B_lip * Real.exp B_lip := by
              have hA_nn : 0 ≤ A :=
                mul_nonneg hCtr_pos.le (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _))
              exact mul_le_mul_of_nonneg_left hexp_le (div_nonneg hA_nn hB_pos.le)
      have hdiff_θ := hdiff_bound θ ⟨hθ.1, hθ.2.trans hθend.2⟩
        (fun s hs ↦ hxα_bd s ⟨hs.1, hs.2.trans hθ.2⟩)
      calc ‖xα θ - xβ θ‖ ≤ A + B_lip * G θ := hdiff_θ
        _ ≤ A + B_lip * (A / B_lip * Real.exp B_lip) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hG_le hB_pos.le) A
        _ = (1 + Real.exp B_lip) * A := by
            have hB_ne : B_lip ≠ 0 := hB_pos.ne'
            rw [← mul_assoc, mul_div_cancel₀ _ hB_ne]; ring
        _ ≤ (1 + B_lip * Real.exp B_lip) * A := by
            have hA_nn : 0 ≤ A := mul_nonneg hCtr_pos.le (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
              (abs_nonneg _))
            have hB_ge1 : 1 ≤ B_lip := by
              have : 0 ≤ (L_tr : ℝ) * (‖v₀‖ + 1) := mul_nonneg L_tr.coe_nonneg (by positivity)
              change 1 ≤ (L_tr : ℝ) * (‖v₀‖ + 1) + 1; linarith
            have hexp_nn : 0 ≤ Real.exp B_lip := (Real.exp_pos B_lip).le
            have h1 : Real.exp B_lip ≤ B_lip * Real.exp B_lip :=
              le_mul_of_one_le_left hexp_nn hB_ge1
            exact mul_le_mul_of_nonneg_right (by linarith) hA_nn
    have hboot : ∀ θ ∈ Icc (0 : ℝ) 1, ‖xα θ - xβ θ‖ ≤ (1 + B_lip * Real.exp B_lip) *
        (C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|)) := by
      let A := C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|)
      let M_b := (1 + B_lip * Real.exp B_lip) * A
      have hM_lt : M_b < 1 / 4 := by
        have h1 : C_ode * (|t - t₀|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) <
            min (1 / (4 * (1 + B_lip * Real.exp B_lip))) δ₁ := hsmall
        have h2 := h1.trans_le (min_le_left _ _)
        have hM_le : M_b ≤ C_ode * (|t - t₀|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) := by
          dsimp [M_b, A, C_ode, h]; linarith
        have hpos1 : (0 : ℝ) < 1 + B_lip * Real.exp B_lip := by positivity
        have hlt_14 : 1 / (4 * (1 + B_lip * Real.exp B_lip)) ≤ 1 / 4 := by
          gcongr; linarith [mul_nonneg hB_pos.le (Real.exp_pos B_lip).le]
        exact (hM_le.trans_lt h2).trans_le hlt_14
      let S_bad : Set ℝ := {θ ∈ Icc (0 : ℝ) 1 | 1 / 2 ≤ ‖xα θ - xβ θ‖}
      have hxβ_cont : ContinuousOn xβ (Icc 0 1) :=
        (HomogeneousGroup.coords.continuous.comp (continuous_horizontalEmbed.comp
          ((continuous_id.mul continuous_const).smul continuous_const))).continuousOn
      have hdiff_cont : ContinuousOn (fun θ ↦ ‖xα θ - xβ θ‖) (Icc 0 1) :=
        (hα_cont.sub hxβ_cont).norm
      have hS_empty : S_bad = ∅ := by
        by_contra hne
        have hS_comp : IsCompact S_bad :=
          isCompact_Icc.of_isClosed_subset
            (hdiff_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
            (fun _ hx ↦ hx.1)
        obtain ⟨θ₀, hθ₀_S, hθ₀_min⟩ := hS_comp.exists_isMinOn
          (Set.ne_empty_iff_nonempty.mp hne) continuousOn_id
        have hθ₀_pos : 0 < θ₀ := by
          by_contra hle
          have h0 : θ₀ = 0 := le_antisymm (not_lt.mp hle) hθ₀_S.1.1
          have h12 := hθ₀_S.2
          rw [h0, hxα0, hxβ0, sub_self, norm_zero] at h12
          norm_num at h12
        have h_lt_34 : ∃ δ_s > 0, ∀ s ∈ Icc (0 : ℝ) θ₀, ‖xα s - xβ s‖ ≤ 3 / 4 := by
          have h_below : ∀ s ∈ Ico 0 θ₀, ‖xα s - xβ s‖ < 1 / 2 := fun s hs ↦ by
            by_contra hge; push Not at hge
            have hs_bad : s ∈ S_bad := ⟨⟨hs.1, hs.2.le.trans hθ₀_S.1.2⟩, hge⟩
            exact hs.2.not_ge (hθ₀_min hs_bad)
          have hθ₀_le_12 : ‖xα θ₀ - xβ θ₀‖ ≤ 1 / 2 := by
            have hcont_at : ContinuousWithinAt (fun s ↦ ‖xα s - xβ s‖) (Ico 0 θ₀) θ₀ :=
              (hdiff_cont.continuousWithinAt hθ₀_S.1).mono
                (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hθ₀_S.1.2))
            have hnb : (𝓝[Ico (0 : ℝ) θ₀] θ₀).NeBot := by
              rw [nhdsWithin_Ico_eq_nhdsLT hθ₀_pos]; infer_instance
            exact le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun s hs ↦
              (h_below s hs).le)
          refine ⟨1, zero_lt_one, fun s hs ↦ ?_⟩
          rcases eq_or_lt_of_le hs.2 with rfl | hslt
          · linarith
          · exact (h_below s ⟨hs.1, hslt⟩).le.trans (by norm_num)
        obtain ⟨_, _, h_le34⟩ := h_lt_34
        have hxα_bd0 : ∀ s ∈ Icc (0 : ℝ) θ₀, ‖xα s‖ ≤ B_coord := fun s hs ↦ by
          have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hθ₀_S.1.2⟩
          have hβs := hxβ_mem s hs01
          rw [mem_closedBall, dist_zero_right] at hβs
          calc ‖xα s‖ ≤ ‖xα s - xβ s‖ + ‖xβ s‖ := norm_le_norm_sub_add _ _
            _ ≤ B_coord := by linarith [h_le34 s hs]
        have hbd_θ₀ := hgron_step θ₀ hθ₀_S.1 hxα_bd0 θ₀ (right_mem_Icc.mpr hθ₀_pos.le)
        have h12 := hθ₀_S.2
        linarith
      have hxα_all : ∀ s ∈ Icc (0 : ℝ) 1, ‖xα s‖ ≤ B_coord := fun s hs ↦ by
        have hnot : s ∉ S_bad := fun hm ↦ by rw [hS_empty] at hm; exact hm
        have hlt : ‖xα s - xβ s‖ < 1 / 2 := by by_contra hge; push Not at hge; exact hnot ⟨hs, hge⟩
        have hβs := hxβ_mem s hs
        rw [mem_closedBall, dist_zero_right] at hβs
        calc ‖xα s‖ ≤ ‖xα s - xβ s‖ + ‖xβ s‖ := norm_le_norm_sub_add _ _
          _ ≤ B_coord := by linarith
      exact hgron_step 1 (right_mem_Icc.mpr zero_le_one) hxα_all
    have hxα1_ball : xα 1 ∈ closedBall 0 B_coord := by
      have hxβ1 := hxβ_mem 1 (right_mem_Icc.mpr zero_le_one)
      have h12 := hboot 1 (right_mem_Icc.mpr zero_le_one)
      have hM_lt : (1 + B_lip * Real.exp B_lip) *
          (C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|)) < 1 / 4 := by
        have h1 : C_ode * (|t - t₀|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) <
            min (1 / (4 * (1 + B_lip * Real.exp B_lip))) δ₁ := hsmall
        have h2 := h1.trans_le (min_le_left _ _)
        have hpos1 : (0 : ℝ) < 1 + B_lip * Real.exp B_lip := by positivity
        have hlt_14 : 1 / (4 * (1 + B_lip * Real.exp B_lip)) ≤ 1 / 4 := by
          gcongr; linarith [mul_nonneg hB_pos.le (Real.exp_pos B_lip).le]
        have heq_ode : (1 + B_lip * Real.exp B_lip) *
            (C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|)) =
            C_ode * (|t - t₀|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) := by
          dsimp [C_ode, h]; ring
        linarith
      rw [mem_closedBall, dist_zero_right] at hxβ1 ⊢
      calc ‖xα 1‖ ≤ ‖xα 1 - xβ 1‖ + ‖xβ 1‖ := norm_le_norm_sub_add _ _
        _ ≤ B_coord := by linarith
    have hxβ1_ball : xβ 1 ∈ closedBall 0 B_coord := by
      have hxβ1 := hxβ_mem 1 (right_mem_Icc.mpr zero_le_one)
      rw [mem_closedBall, dist_zero_right] at hxβ1 ⊢; linarith
    have hnorm1_lt : ‖xα 1 - xβ 1‖ < δ₀ := by
      have h12 := hboot 1 (right_mem_Icc.mpr zero_le_one)
      have h1 : C_ode * (|t - t₀|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) <
          min (1 / (4 * (1 + B_lip * Real.exp B_lip))) δ₁ := hsmall
      have h2 : C_ode * ((|t - t₀|)⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) < δ₀ :=
        (h1.trans_le (min_le_right _ _)).trans_le (min_le_left δ₀ 1)
      have heq_ode : (1 + B_lip * Real.exp B_lip) * (C_tr * (|h|⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|)) =
          C_ode * ((|t - t₀|)⁻¹ * |∫ τ in t₀..t, ‖u τ - v₀‖|) := by
        dsimp [C_ode, h]; ring
      linarith
    have hdist_symm := hsymm_δ (xα 1) (xβ 1) hxα1_ball hxβ1_ball hnorm1_lt
    have hα1_eq : HomogeneousGroup.coords.symm (xα 1) = α 1 := by simp [xα]
    have hβ1_eq : HomogeneousGroup.coords.symm (xβ 1) = β 1 := by simp [xβ]
    rw [hα1_eq, hβ1_eq] at hdist_symm
    have hdist_sc : dist (α 1) (β 1) =
        dist ((γ t₀)⁻¹ * γ t) (horizontalEmbed ((t - t₀) • v₀)) / |t - t₀| := by
      dsimp [α, β]
      have h1 : t₀ + 1 * h = t := by dsimp [h]; ring
      have h2 : 1 * sgn = h * r⁻¹ := by
        rw [one_mul]; dsimp [sgn, r]; rcases lt_or_gt_of_ne hh_ne with hlt | hgt
        · rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim ((not_lt.mpr hlt.le) hc)), abs_of_neg hlt]
          field_simp [hlt.ne]
        · rw [ite_eq_left_iff.mpr (fun hc ↦ False.elim (hc hgt)), abs_of_pos hgt]
          field_simp [hgt.ne']
      have hrhs : horizontalEmbed ((1 * sgn) • v₀) =
          HomogeneousGroup.dilation r⁻¹ (horizontalEmbed (h • v₀)) := by
        have hsm : 1 * sgn = r⁻¹ * h := by
          rw [h2, mul_comm h r⁻¹]
        rw [hsm, ← smul_smul r⁻¹ h v₀]
        have hdil := (dilation_horizontalEmbed_real (inv_pos.mpr hr_pos) h v₀).symm
        rwa [mul_smul] at hdil
      rw [h1, hrhs, dist_dilation (inv_pos.mpr hr_pos).le, div_eq_inv_mul]
    rwa [← hdist_sc]
  filter_upwards [self_mem_nhdsWithin, hev_cont] with t ht hsmall
  have hres := hgron_loc t ht hsmall
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg (abs_nonneg _))]
  exact hres

/-- Curve Pansu differentiability within `Icc a b` at every point `t₀ ∈ Icc a b` where the
horizontal ODE control `u` is continuous within `Icc a b` (including endpoints `a` and `b`). -/
theorem hasCurvePansuDerivWithinAt_of_continuousWithinAt
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → G} (hγ : ContinuousOn γ (Icc a b))
    {u : ℝ → EuclideanSpace ℝ (Fin (horDim G))} (hu : IntegrableOn u (Icc a b) volume)
    (hode : ∀ t ∈ Icc a b, HomogeneousGroup.coords (γ t) =
      HomogeneousGroup.coords (γ a) +
        ∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ)) (u τ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hu_cont : ContinuousWithinAt u (Icc a b) t₀) :
    HasCurvePansuDerivWithinAt γ (u t₀) (Icc a b) t₀ := by
  refine hasCurvePansuDerivWithinAt_of_lebesgue_point hab hγ hu hode ht₀ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu_eps := Metric.continuousWithinAt_iff.mp hu_cont (ε / 2) (half_pos hε)
  have hev_ball : ∀ᶠ t in 𝓝[Icc a b \ {t₀}] t₀,
      ∀ τ ∈ uIcc t₀ t, dist (u τ) (u t₀) < ε / 2 := by
    obtain ⟨δ, hδ_pos, hδ⟩ := hu_eps
    have hnhds : Icc a b ∩ ball t₀ δ ∈ 𝓝[Icc a b \ {t₀}] t₀ :=
      nhdsWithin_mono t₀ Set.sdiff_subset (inter_mem_nhdsWithin (Icc a b) (ball_mem_nhds t₀ hδ_pos))
    filter_upwards [hnhds] with t ⟨htIcc, ht_ball⟩ τ hτ
    have hτIcc : τ ∈ Icc a b := uIcc_subset_Icc ht₀ htIcc hτ
    have hτ_ball : dist τ t₀ < δ := by
      have htb : dist t t₀ < δ := by rwa [mem_ball] at ht_ball
      rcases le_total t₀ t with hle | hge
      · rw [uIcc_of_le hle] at hτ
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at htb
        linarith [hτ.2]
      · rw [uIcc_of_ge hge] at hτ
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)] at htb
        linarith [hτ.1]
    exact hδ hτIcc hτ_ball
  filter_upwards [self_mem_nhdsWithin, hev_ball] with t ⟨htIcc, ht_ne⟩ hbd
  have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht_ne)
  have hint : IntervalIntegrable (fun τ ↦ ‖u τ - u t₀‖) volume t₀ t :=
    ((hu.mono_set (uIcc_subset_Icc ht₀ htIcc)).intervalIntegrable.sub intervalIntegrable_const).norm
  have hle : |∫ τ in t₀..t, ‖u τ - u t₀‖| ≤ (ε / 2) * |t - t₀| := by
    have hpt : ∀ τ ∈ uIoc t₀ t, |‖u τ - u t₀‖| ≤ ε / 2 := fun τ hτ ↦ by
      rw [abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
      exact (hbd τ (uIoc_subset_uIcc hτ)).le
    rcases le_total t₀ t with hle_t | hge_t
    · have h1 : |∫ τ in t₀..t, ‖u τ - u t₀‖| ≤ ∫ τ in t₀..t, |‖u τ - u t₀‖| ∂volume :=
        intervalIntegral.abs_integral_le_integral_abs hle_t
      have hbound : ∫ τ in t₀..t, |‖u τ - u t₀‖| ∂volume ≤ ∫ _ in t₀..t, (ε / 2 : ℝ) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hle_t hint.abs intervalIntegrable_const
          fun τ hτ ↦ hpt τ (uIoc_of_le hle_t ▸ Ioo_subset_Ioc_self hτ)
      have hint_const : ∫ _ in t₀..t, (ε / 2 : ℝ) = (ε / 2) * |t - t₀| := by
        rw [intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hle_t),
          mul_comm]
      exact h1.trans (hbound.trans_eq hint_const)
    · have h1 : |∫ τ in t₀..t, ‖u τ - u t₀‖| = |∫ τ in t..t₀, ‖u τ - u t₀‖| := by
        rw [intervalIntegral.integral_symm, abs_neg]
      have h2 : |∫ τ in t..t₀, ‖u τ - u t₀‖| ≤ ∫ τ in t..t₀, |‖u τ - u t₀‖| ∂volume :=
        intervalIntegral.abs_integral_le_integral_abs hge_t
      have h3 : ∫ τ in t..t₀, |‖u τ - u t₀‖| ∂volume ≤ ∫ _ in t..t₀, (ε / 2 : ℝ) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hge_t hint.abs.symm intervalIntegrable_const
          fun τ hτ ↦ hpt τ (by rw [uIoc_comm, uIoc_of_le hge_t]; exact Ioo_subset_Ioc_self hτ)
      have hint_const : ∫ _ in t..t₀, (ε / 2 : ℝ) = (ε / 2) * |t - t₀| := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          abs_of_nonpos (sub_nonpos.mpr hge_t), neg_sub, mul_comm]
      rw [h1]
      exact h2.trans (h3.trans_eq hint_const)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (abs_nonneg _))]
  calc |t - t₀|⁻¹ * |∫ τ in t₀..t, ‖u τ - u t₀‖|
    _ ≤ |t - t₀|⁻¹ * ((ε / 2) * |t - t₀|) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
    _ = ε / 2 := by field_simp [hpos.ne']
    _ < ε := half_lt_self hε

/-- **Curve Pansu differentiability at an interior continuity point** of a horizontal ODE:
if `t₀ ∈ Ioo a b` and `ContinuousAt u t₀`, then
`HasCurvePansuDerivWithinAt γ (u t₀) Set.univ t₀`. -/
theorem hasCurvePansuDerivWithinAt_of_continuousAt
    {a b : ℝ} (hab : a < b) {γ : ℝ → G} (hγ : ContinuousOn γ (Icc a b))
    {u : ℝ → EuclideanSpace ℝ (Fin (horDim G))} (hu : IntegrableOn u (Icc a b) volume)
    (hode : ∀ t ∈ Icc a b, HomogeneousGroup.coords (γ t) =
      HomogeneousGroup.coords (γ a) +
        ∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ)) (u τ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hu_cont : ContinuousAt u t₀) :
    HasCurvePansuDerivWithinAt γ (u t₀) Set.univ t₀ := by
  have hw := hasCurvePansuDerivWithinAt_of_continuousWithinAt hab.le hγ hu hode
    (Ioo_subset_Icc_self ht₀) hu_cont.continuousWithinAt
  rw [hasCurvePansuDerivWithinAt_def] at hw ⊢
  have heq : 𝓝[Icc a b \ {t₀}] t₀ = 𝓝[Set.univ \ {t₀}] t₀ := by
    rw [nhdsWithin_eq_iff_eventuallyEqSet]
    filter_upwards [Icc_mem_nhds ht₀.1 ht₀.2] with t ht
    simp [ht]
  rwa [← heq]

/-- **Almost-everywhere Pansu differentiability of horizontal ODE trajectories**: if `γ` satisfies
`coords (γ t) = coords (γ a) + ∫ τ in a..t, leftTransDiff (coords (γ τ)) (u τ)` on `Icc a b`, then
for a.e. `t₀ ∈ Ioo a b`, `HasCurvePansuDerivWithinAt γ (u t₀) Set.univ t₀`. -/
theorem ae_hasCurvePansuDerivWithinAt_of_horizontal_ode
    {a b : ℝ} (hab : a < b) {γ : ℝ → G} (hγ : ContinuousOn γ (Icc a b))
    {u : ℝ → EuclideanSpace ℝ (Fin (horDim G))} (hu : IntegrableOn u (Icc a b) volume)
    (hode : ∀ t ∈ Icc a b, HomogeneousGroup.coords (γ t) =
      HomogeneousGroup.coords (γ a) +
        ∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ)) (u τ)) :
    ∀ᵐ t₀ ∂volume, t₀ ∈ Ioo a b → HasCurvePansuDerivWithinAt γ (u t₀) Set.univ t₀ := by
  let v : ℝ → EuclideanSpace ℝ (Fin (horDim G)) := (Icc a b).indicator u
  have hv_int : Integrable v volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact hu
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := (volume : Measure ℝ))
    hv_int.locallyIntegrable (1 : ℝ)
  filter_upwards [hleb] with t₀ ht₀ hIoo
  have hv_t₀ : v t₀ = u t₀ := indicator_of_mem (Ioo_subset_Icc_self hIoo) u
  have hw : HasCurvePansuDerivWithinAt γ (u t₀) (Icc a b) t₀ := by
    refine hasCurvePansuDerivWithinAt_of_lebesgue_point hab.le hγ hu hode (Ioo_subset_Icc_self hIoo)
      ?_
    have hpos_tend : Tendsto (fun t ↦ ⨍ y in closedBall ((t₀ + t) / 2) (|t - t₀| / 2),
        ‖v y - v t₀‖ ∂volume) (𝓝[Icc a b \ {t₀}] t₀) (𝓝 0) := by
      refine ht₀ (l := 𝓝[Icc a b \ {t₀}] t₀) (fun t ↦ (t₀ + t) / 2)
        (fun t ↦ |t - t₀| / 2) ?_ ?_
      · rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun t : ℝ ↦ |t - t₀| / 2) (𝓝 t₀) (𝓝 0) := by
            have hc : Continuous (fun t : ℝ ↦ |t - t₀| / 2) :=
              (continuous_abs.comp (continuous_id.sub continuous_const)).div_const (2 : ℝ)
            simpa [sub_self] using hc.tendsto t₀
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ⟨_, ht_ne⟩
          exact div_pos (abs_pos.mpr (sub_ne_zero.mpr ht_ne)) zero_lt_two
      · filter_upwards [self_mem_nhdsWithin] with t _
        rw [one_mul, mem_closedBall, Real.dist_eq]
        have h1 : t₀ - (t₀ + t) / 2 = (t₀ - t) / 2 := by ring
        rw [h1, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_sub_comm]
    have hpos_m := Metric.tendsto_nhds.mp hpos_tend
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hpos_m (ε / 2) (half_pos hε)))
    have hev : ∀ᶠ t in 𝓝[Icc a b \ {t₀}] t₀,
        dist t t₀ < δ ∧ t ∈ Icc a b ∧ t ≠ t₀ := by
      have hm1 : Metric.ball t₀ δ ∈ 𝓝[Icc a b \ {t₀}] t₀ :=
        nhdsWithin_le_nhds (ball_mem_nhds t₀ hδ_pos)
      filter_upwards [self_mem_nhdsWithin, hm1] with t ⟨htI, hne⟩ hball
      exact ⟨hball, htI, hne⟩
    filter_upwards [hev] with t ⟨ht_ball, htI, hne⟩
    have havg_lt : ⨍ y in closedBall ((t₀ + t) / 2) (|t - t₀| / 2),
        ‖v y - v t₀‖ ∂volume < ε / 2 := by
      have h1 := hδ ht_ball ⟨htI, hne⟩
      have havg_nn : 0 ≤ ⨍ y in closedBall ((t₀ + t) / 2) (|t - t₀| / 2),
          ‖v y - v t₀‖ ∂volume :=
        average_nonneg (fun _ ↦ norm_nonneg _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn] at h1
    have hvol_eq : (volume.restrict (closedBall ((t₀ + t) / 2) (|t - t₀| / 2))).real univ =
        |t - t₀| := by
      have hnn : 0 ≤ |t - t₀| / 2 := by positivity
      rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
        Real.volume_real_closedBall hnn]
      ring
    have hball_eq : closedBall ((t₀ + t) / 2) (|t - t₀| / 2) = uIcc t₀ t := by
      rw [Real.closedBall_eq_Icc]
      ext y
      rcases le_total t₀ t with hle | hge
      · rw [uIcc_of_le hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      · rw [uIcc_of_ge hge, abs_of_nonpos (sub_nonpos.mpr hge)]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hint_eq : |∫ τ in t₀..t, ‖u τ - u t₀‖| =
        ∫ y in closedBall ((t₀ + t) / 2) (|t - t₀| / 2), ‖v y - v t₀‖ ∂volume := by
      have hsub_ab : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc (Ioo_subset_Icc_self hIoo) htI
      have hcongr : ∫ y in uIcc t₀ t, ‖v y - v t₀‖ ∂volume =
          ∫ y in uIcc t₀ t, ‖u y - u t₀‖ ∂volume :=
        setIntegral_congr_fun measurableSet_uIcc fun y hy ↦ by
          dsimp [v]; rw [indicator_of_mem (Ioo_subset_Icc_self hIoo), indicator_of_mem (hsub_ab hy)]
      rw [hball_eq, hcongr]
      rcases le_total t₀ t with hle | hge
      · rw [uIcc_of_le hle, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
          abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _)]
      · rw [uIcc_of_ge hge, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hge,
          intervalIntegral.integral_symm t t₀, abs_neg,
          abs_of_nonneg (intervalIntegral.integral_nonneg hge fun _ _ ↦ norm_nonneg _)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (abs_nonneg _))]
    rw [average_eq, smul_eq_mul, hvol_eq] at havg_lt
    rw [hint_eq]
    rw [inv_mul_eq_div] at havg_lt ⊢
    exact havg_lt.trans (half_lt_self hε)
  rw [hasCurvePansuDerivWithinAt_def] at hw ⊢
  have heq : 𝓝[Icc a b \ {t₀}] t₀ = 𝓝[Set.univ \ {t₀}] t₀ := by
    rw [nhdsWithin_eq_iff_eventuallyEqSet]
    filter_upwards [Icc_mem_nhds hIoo.1 hIoo.2] with t ht
    simp [ht]
  rwa [← heq]

/-- Strict upper-triangularity of `leftTransDiff`: `(leftTransDiff y v) i` depends only on
coordinates `y j` of weight strictly less than `natWeight i`. -/
theorem leftTransDiff_congr_of_lt_natWeight
    {y₁ y₂ : Fin (HomogeneousGroup.dim G) → ℝ}
    (v : EuclideanSpace ℝ (Fin (horDim G)))
    (i : Fin (HomogeneousGroup.dim G))
    (h : ∀ j : Fin (HomogeneousGroup.dim G),
      natWeight (G := G) j < natWeight (G := G) i → y₁ j = y₂ j) :
    leftTransDiff (G := G) y₁ v i = leftTransDiff (G := G) y₂ v i := by
  let F : (Fin (HomogeneousGroup.dim G) → ℝ) → ℝ :=
    fun u ↦ leftTransDiff (G := G) u v i
  have hF_smooth : ContDiff ℝ ⊤ F :=
    contDiff_pi.mp ((contDiff_leftTransDiff (G := G)).clm_apply contDiff_const) i
  have hscale : ∀ {r : ℝ}, 0 < r → ∀ u,
      F (polyDil (G := G) r u) = r ^ (natWeight (G := G) i - 1) * F u := by
    intro r hr u
    have hd := congrFun (dilationCLM_leftTransDiff hr u v) i
    simp only [HomogeneousGroup.dilationCLM_apply, weights_eq_natWeight, Real.rpow_natCast,
      Pi.smul_apply, smul_eq_mul] at hd
    have hwi := one_le_natWeight (G := G) i
    have hpow : r ^ natWeight (G := G) i = r * r ^ (natWeight (G := G) i - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hwi, pow_succ']
    rw [hpow, mul_assoc] at hd
    exact (mul_right_inj' hr.ne').mp hd.symm
  have hpoly_zero : ∀ u : Fin (HomogeneousGroup.dim G) → ℝ,
      Tendsto (fun r : ℝ ↦ polyDil (G := G) r u) (𝓝[>] 0) (𝓝 0) := fun u ↦ by
    refine (tendsto_pi_nhds.mpr fun j ↦ ?_).mono_left nhdsWithin_le_nhds
    have hw : natWeight (G := G) j ≠ 0 := by have := one_le_natWeight (G := G) j; omega
    have ht : Tendsto (fun r : ℝ ↦ r ^ natWeight (G := G) j * u j) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ natWeight (G := G) j * u j)) :=
      ((continuous_pow (natWeight (G := G) j)).mul_const (u j)).tendsto (0 : ℝ)
    simpa [polyDil_apply, zero_pow hw] using ht
  have hfderiv_zero : ∀ (u : Fin (HomogeneousGroup.dim G) → ℝ)
      (k : Fin (HomogeneousGroup.dim G)),
      natWeight (G := G) i ≤ natWeight (G := G) k →
      fderiv ℝ F u (Pi.single k 1) = 0 := by
    intro u k hle
    let ek : Fin (HomogeneousGroup.dim G) → ℝ := Pi.single k 1
    have hident : ∀ {r : ℝ}, 0 < r →
        fderiv ℝ F u ek =
          r ^ (natWeight (G := G) k - (natWeight (G := G) i - 1)) *
            fderiv ℝ F (polyDil (G := G) r u) ek := by
      intro r hr
      let γ₁ : ℝ → Fin (HomogeneousGroup.dim G) → ℝ := fun t ↦ u + t • ek
      have hγ₁ : HasDerivAt γ₁ ek 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const ek).congr_deriv (one_smul _ _)).const_add u
      have hd_rhs : HasDerivAt (fun t ↦ r ^ (natWeight (G := G) i - 1) * F (γ₁ t))
          (r ^ (natWeight (G := G) i - 1) * fderiv ℝ F u ek) 0 := by
        have hF_at : HasFDerivAt F (fderiv ℝ F u) (γ₁ 0) := by
          simp only [γ₁, zero_smul, add_zero]
          exact (hF_smooth.differentiable (by simp) u).hasFDerivAt
        exact (hF_at.comp_hasDerivAt 0 hγ₁).const_mul _
      have hdil_add : ∀ t : ℝ, polyDil (G := G) r (γ₁ t) =
          polyDil (G := G) r u + t • ((r ^ natWeight (G := G) k) • ek) := fun t ↦ by
        ext j
        simp only [γ₁, polyDil_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ek]
        by_cases hjk : j = k
        · subst hjk; simp; ring
        · simp [hjk]
      have hγ₂ : HasDerivAt (fun t ↦ polyDil (G := G) r (γ₁ t))
          ((r ^ natWeight (G := G) k) • ek) 0 := by
        have h := (((hasDerivAt_id (0 : ℝ)).smul_const
          ((r ^ natWeight (G := G) k) • ek)).congr_deriv (one_smul _ _)).const_add
            (polyDil (G := G) r u)
        exact h.congr_of_eventuallyEq (Eventually.of_forall hdil_add)
      have hd_lhs : HasDerivAt (fun t ↦ F (polyDil (G := G) r (γ₁ t)))
          (r ^ natWeight (G := G) k * fderiv ℝ F (polyDil (G := G) r u) ek) 0 := by
        have hF_at : HasFDerivAt F (fderiv ℝ F (polyDil (G := G) r u))
            (polyDil (G := G) r (γ₁ 0)) := by
          have h0 : polyDil (G := G) r (γ₁ 0) = polyDil (G := G) r u := by
            simp [γ₁]
          rw [h0]
          exact (hF_smooth.differentiable (by simp) _).hasFDerivAt
        have hc := hF_at.comp_hasDerivAt 0 hγ₂
        rwa [map_smul, smul_eq_mul] at hc
      have heq_fn : (fun t ↦ F (polyDil (G := G) r (γ₁ t))) =
          fun t ↦ r ^ (natWeight (G := G) i - 1) * F (γ₁ t) :=
        funext fun t ↦ hscale hr (γ₁ t)
      rw [heq_fn] at hd_lhs
      have heq_d := hd_rhs.unique hd_lhs
      have hwi := one_le_natWeight (G := G) i
      have hexp : natWeight (G := G) k =
          (natWeight (G := G) i - 1) + (natWeight (G := G) k - (natWeight (G := G) i - 1)) := by
        omega
      rw [hexp, pow_add, mul_assoc] at heq_d
      exact (mul_right_inj' (pow_ne_zero _ hr.ne')).mp heq_d
    have hm_pos : natWeight (G := G) k - (natWeight (G := G) i - 1) ≠ 0 := by
      have := one_le_natWeight (G := G) i; omega
    have hpow_lim : Tendsto
        (fun r : ℝ ↦ r ^ (natWeight (G := G) k - (natWeight (G := G) i - 1)))
        (𝓝[>] 0) (𝓝 0) := by
      have ht :=
        (continuous_pow (natWeight (G := G) k - (natWeight (G := G) i - 1))).tendsto (0 : ℝ)
      simpa [zero_pow hm_pos] using ht.mono_left nhdsWithin_le_nhds
    have hfd_cont : Continuous (fun w ↦ fderiv ℝ F w ek) :=
      (hF_smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
    have hfd_lim : Tendsto (fun r : ℝ ↦ fderiv ℝ F (polyDil (G := G) r u) ek)
        (𝓝[>] 0) (𝓝 (fderiv ℝ F 0 ek)) :=
      (hfd_cont.tendsto 0).comp (hpoly_zero u)
    have hprod_lim : Tendsto (fun _ : ℝ ↦ fderiv ℝ F u ek) (𝓝[>] 0) (𝓝 0) := by
      have hmul := hpow_lim.mul hfd_lim
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact (hident hr).symm
    exact tendsto_nhds_unique tendsto_const_nhds hprod_lim
  let φ : ℝ → Fin (HomogeneousGroup.dim G) → ℝ := fun t ↦ y₁ + t • (y₂ - y₁)
  have hderiv0 : ∀ t : ℝ, HasDerivAt (F ∘ φ) 0 t := fun t ↦ by
    have hφ_d : HasDerivAt φ (y₂ - y₁) t :=
      (((hasDerivAt_id t).smul_const (y₂ - y₁)).congr_deriv (one_smul _ _)).const_add y₁
    have hF_d : HasFDerivAt F (fderiv ℝ F (φ t)) (φ t) :=
      (hF_smooth.differentiable (by simp) (φ t)).hasFDerivAt
    have hc := hF_d.comp_hasDerivAt t hφ_d
    have hz : fderiv ℝ F (φ t) (y₂ - y₁) = 0 := by
      have hexp : y₂ - y₁ =
          ∑ k : Fin (HomogeneousGroup.dim G), (y₂ k - y₁ k) • Pi.single k (1 : ℝ) := by
        ext m
        rw [Finset.sum_apply, Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [hkm.symm]
        · simp
      rw [hexp, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      by_cases hlt : natWeight (G := G) k < natWeight (G := G) i
      · rw [h k hlt, sub_self, zero_mul]
      · rw [hfderiv_zero (φ t) k (Nat.le_of_not_lt hlt), mul_zero]
    rwa [hz] at hc
  have hconst : (F ∘ φ) 1 = (F ∘ φ) 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hderiv0 t).differentiableAt)
      (fun t ↦ (hderiv0 t).deriv) 1 0
  simpa [φ] using hconst.symm

private noncomputable def odeStage
    (u : ℝ → EuclideanSpace ℝ (Fin (horDim G))) :
    ℕ → ℝ → (Fin (HomogeneousGroup.dim G) → ℝ)
  | 0, _ => 0
  | k + 1, t => fun i ↦
      ∫ s in (0 : ℝ)..t, leftTransDiff (G := G) (odeStage u k s) (u s) i

private theorem continuous_odeStage
    {u : ℝ → EuclideanSpace ℝ (Fin (horDim G))} (hu : Continuous u) :
    ∀ k : ℕ, Continuous (odeStage (G := G) u k)
  | 0 => continuous_const
  | k + 1 => by
      have ih := continuous_odeStage hu k
      refine continuous_pi fun i ↦ ?_
      let g : ℝ → ℝ := fun s ↦ leftTransDiff (G := G) (odeStage u k s) (u s) i
      have hg : Continuous g :=
        (ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
          (((contDiff_leftTransDiff (G := G)).continuous.comp ih).clm_apply hu)
      have hdiff : Differentiable ℝ (fun t ↦ ∫ s in (0 : ℝ)..t, g s) := fun t ↦
        (intervalIntegral.integral_hasStrictDerivAt_right
          (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter volume (𝓝 t))
          hg.continuousAt).hasDerivAt.differentiableAt
      exact hdiff.continuous

private theorem odeStage_stabilize
    {u : ℝ → EuclideanSpace ℝ (Fin (horDim G))} :
    ∀ (m k : ℕ), m ≤ k → ∀ (i : Fin (HomogeneousGroup.dim G)),
      natWeight (G := G) i ≤ m → ∀ t : ℝ,
      odeStage (G := G) u k t i = odeStage (G := G) u m t i
  | 0, _, _, i, hi, _ => absurd hi (by have := one_le_natWeight (G := G) i; omega)
  | m + 1, k, hmk, i, hi, t => by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hmk' : m ≤ k' := by omega
      dsimp [odeStage]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      exact leftTransDiff_congr_of_lt_natWeight (u s) i fun j hj ↦
        odeStage_stabilize m k' hmk' j (by omega) s

/-- **Global horizontal ODE solution by explicit quadrature**: for any continuous horizontal
control `u : ℝ → 𝔤_1`, there exists a global curve `γ : ℝ → G` starting at `γ 0 = 1` whose curve
Pansu derivative is `u t` everywhere on `ℝ`. -/
theorem exists_curve_of_continuous_control
    {u : ℝ → EuclideanSpace ℝ (Fin (horDim G))} (hu : Continuous u) :
    ∃ γ : ℝ → G, γ 0 = 1 ∧ ∀ t : ℝ, HasCurvePansuDerivWithinAt γ (u t) Set.univ t := by
  let y := odeStage (G := G) u (step G)
  have hy_cont : Continuous y := continuous_odeStage hu (step G)
  have hy_eq : ∀ (i : Fin (HomogeneousGroup.dim G)) (t : ℝ),
      y t i = ∫ s in (0 : ℝ)..t, leftTransDiff (G := G) (y s) (u s) i := fun i t ↦ by
    let w := natWeight (G := G) i
    have hw1 : 1 ≤ w := one_le_natWeight (G := G) i
    have hws : w ≤ step G := natWeight_le_step (G := G) i
    have h1 : y t i = odeStage (G := G) u w t i :=
      odeStage_stabilize w (step G) hws i le_rfl t
    obtain ⟨m, hm⟩ : ∃ m, w = m + 1 := ⟨w - 1, (Nat.sub_add_cancel hw1).symm⟩
    rw [h1, hm]
    dsimp [odeStage]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact leftTransDiff_congr_of_lt_natWeight (u s) i fun j hj ↦
      (odeStage_stabilize m (step G) (by omega) j (by omega) s).symm
  let γ : ℝ → G := fun t ↦ HomogeneousGroup.coords.symm (y t)
  have hγ_cont : Continuous γ := HomogeneousGroup.coords.symm.continuous.comp hy_cont
  have hγ0 : γ 0 = 1 := by
    have hy0 : y 0 = 0 := by ext i; rw [hy_eq i 0, intervalIntegral.integral_same]; rfl
    simp [γ, hy0]
  refine ⟨γ, hγ0, fun t₀ ↦ ?_⟩
  let a := t₀ - 1
  let b := t₀ + 1
  have hF_cont :
      Continuous (fun s ↦ leftTransDiff (G := G) (HomogeneousGroup.coords (γ s)) (u s)) :=
    ((contDiff_leftTransDiff (G := G)).continuous.comp
      (HomogeneousGroup.coords.continuous.comp hγ_cont)).clm_apply hu
  have hode : ∀ t ∈ Icc a b, HomogeneousGroup.coords (γ t) =
      HomogeneousGroup.coords (γ a) +
        ∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ)) (u τ) := by
    intro t _
    ext i
    have hproj := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ) i).intervalIntegral_comp_comm
      (hF_cont.intervalIntegrable (μ := volume) a t)
    change (HomogeneousGroup.coords (γ t)) i =
      (HomogeneousGroup.coords (γ a)) i +
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ) i)
          (∫ τ in a..t, leftTransDiff (G := G) (HomogeneousGroup.coords (γ τ)) (u τ))
    rw [← hproj]
    have hcoords_eq : ∀ s, HomogeneousGroup.coords (γ s) = y s := fun s ↦ by
      dsimp [γ]; simp
    simp_rw [ContinuousLinearMap.proj_apply, hcoords_eq, hy_eq i]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
        (((contDiff_leftTransDiff (G := G)).continuous.comp hy_cont).clm_apply
          hu)).intervalIntegrable (μ := volume) 0 a)
      (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp
        (((contDiff_leftTransDiff (G := G)).continuous.comp hy_cont).clm_apply
          hu)).intervalIntegrable (μ := volume) a t)
    exact hadd.symm
  exact hasCurvePansuDerivWithinAt_of_continuousAt (by dsimp [a, b]; linarith)
    hγ_cont.continuousOn hu.continuousOn.integrableOn_Icc hode
    ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩ hu.continuousAt

end HorizontalODEAndCurvePansu

end CarnotGroup
