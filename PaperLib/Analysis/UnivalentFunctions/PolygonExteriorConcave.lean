module

public import PaperLib.Analysis.UnivalentFunctions.ConvexPolygonApprox
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
import TauCeti.Analysis.Complex.Conformal.Reflection.Basic
import TauCeti.Analysis.Complex.Conformal.Reflection.Infinity
import TauCeti.Analysis.Complex.Conformal.Reflection.Line
import TauCeti.Analysis.Complex.Conformal.Reflection.LogDeriv
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Prevertex
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Contour.PolarPart.PartialFraction

/-!
# Exterior Conformal Maps of Convex Polygons and Analytic Concavity

This module proves that for any non-degenerate compact convex polygon
`P : Complex.ConvexHalfPlanePolygon` and any interior point `a ∈ P.openSet`, the inverted exterior
`insert 0 ((fun w ↦ (w - a)⁻¹) '' P.polySetᶜ)` is a Jordan domain
(`Complex.isJordanDomain_inv_compl_of_convexHalfPlanePolygon`) and admits a normalized Riemann map
`g : ℂ → ℂ` on `Metric.ball 0 1` whose associated exterior conformal map `w ↦ a + (g w)⁻¹` satisfies
the strict analytic concavity inequality `0 < (-(1 + ζ * F''(ζ) / F'(ζ))).re` throughout
`Metric.ball 0 1 \ {0}` (`Complex.exists_exterior_concave_map_of_convexHalfPlanePolygon`).

All proofs use standard Lean axioms only.
-/

public section

namespace Complex

open Filter Topology UpperHalfPlane

/-! ### Jordan Domain of the Inverted Exterior -/

private lemma filledHull_frontier_openSet (P : ConvexHalfPlanePolygon) {a : ℂ}
    (ha : a ∈ P.openSet) :
    TauCeti.IsJordanCurve (frontier P.openSet) ∧
      TauCeti.filledHull (frontier P.openSet) = P.polySet ∧
      a ∈ TauCeti.filledHull (frontier P.openSet) \ frontier P.openSet := by
  have hsub : P.openSet ⊆ P.polySet := fun w hw ↦
    (P.mem_polySet w).mpr fun k ↦ le_of_lt ((P.mem_openSet w).mp hw k)
  have hC := (TauCeti.isJordanDomain_of_convex P.isConvex_openSet P.isOpen_openSet ⟨a, ha⟩
    (P.isBounded_polySet.subset hsub)).isJordanCurve_frontier
  have hopen := hC.eq_filledHull_sdiff_of_isOpen_of_isBounded P.isOpen_openSet
    (P.isBounded_polySet.subset hsub)
  exact ⟨hC, by rw [← hC.closure_filledHull_sdiff, ← hopen, P.closure_openSet], hopen ▸ ha⟩

/-- The inverted exterior of a compact convex polygon about an interior point, completed by `0`,
is a Jordan domain. -/
theorem isJordanDomain_inv_compl_of_convexHalfPlanePolygon
    (P : ConvexHalfPlanePolygon) {a : ℂ} (ha : a ∈ P.openSet) :
    TauCeti.IsJordanDomain (insert 0 ((fun w : ℂ ↦ (w - a)⁻¹) '' P.polySetᶜ)) := by
  obtain ⟨hC, hfh, ha_fh⟩ := filledHull_frontier_openSet P ha
  simpa only [hfh] using hC.isJordanDomain_insert_zero_image_inv_sub_compl_filledHull ha_fh

/-! ### Rotation and Scaling Invariance of the Concavity Functional -/

/-- The analytic concavity functional `-(1 + ζ F''(ζ) / F'(ζ))` is invariant under precomposition
by nonzero scalar multiplication `w ↦ u * w`. -/
theorem neg_one_add_mul_deriv_div_comp_mul {F : ℂ → ℂ} {U : Set ℂ} {u ζ : ℂ}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hu : u ≠ 0) (hζ : u * ζ ∈ U)
    (hF' : deriv F (u * ζ) ≠ 0) :
    -(1 + ζ * deriv (deriv (fun w ↦ F (u * w))) ζ / deriv (fun w ↦ F (u * w)) ζ) =
      -(1 + (u * ζ) * deriv (deriv F) (u * ζ) / deriv F (u * ζ)) := by
  have hVopen := hU.preimage (continuous_const.mul continuous_id : Continuous fun w : ℂ ↦ u * w)
  have hderiv1 : ∀ w ∈ (fun w : ℂ ↦ u * w) ⁻¹' U,
      deriv (fun z ↦ F (u * z)) w = u * deriv F (u * w) := fun w hw ↦ by
    have hFw := (hF.differentiableAt (hU.mem_nhds hw)).hasDerivAt
    have hlin : HasDerivAt (fun z : ℂ ↦ u * z) u w := by simpa using (hasDerivAt_id w).const_mul u
    rw [(show HasDerivAt (fun z ↦ F (u * z)) (deriv F (u * w) * u) w from hFw.comp w hlin).deriv,
      mul_comm]
  have hderiv2 : deriv (deriv (fun z ↦ F (u * z))) ζ = u * (u * deriv (deriv F) (u * ζ)) := by
    rw [(Filter.eventuallyEq_of_mem (hVopen.mem_nhds hζ) hderiv1).deriv_eq]
    have hF'd := ((hF.deriv hU).differentiableAt (hU.mem_nhds hζ)).hasDerivAt
    have hlin : HasDerivAt (fun z : ℂ ↦ u * z) u ζ := by simpa using (hasDerivAt_id ζ).const_mul u
    rw [(show HasDerivAt (fun w ↦ u * deriv F (u * w))
      (u * (deriv (deriv F) (u * ζ) * u)) ζ from (hF'd.comp ζ hlin).const_mul u).deriv]; ring
  rw [hderiv2, hderiv1 ζ hζ]; congr 2
  rw [div_eq_div_iff (mul_ne_zero hu hF') hF']; ring

/-! ### Möbius and Geometric Helpers -/

private noncomputable def mobInf (w : ℂ) : ℂ := (1 + Complex.I * w) / (1 - Complex.I * w)

private lemma cay_neg_inv {w : ℂ} (hw : w ≠ 0) :
    (-w⁻¹ - Complex.I) / (-w⁻¹ + Complex.I) = mobInf w := by
  rw [mobInf, ← show (-w) * (-w⁻¹ - Complex.I) = 1 + Complex.I * w by field_simp [hw]; ring,
    ← show (-w) * (-w⁻¹ + Complex.I) = 1 - Complex.I * w by field_simp [hw]; ring,
    mul_div_mul_left _ _ (neg_ne_zero.mpr hw)]

private lemma one_sub_I_mul_ne_zero {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - Complex.I * w ≠ 0 := fun h ↦ by
  have := congrArg norm (show Complex.I * w = 1 by linear_combination -h)
  simp only [norm_mul, Complex.norm_I, one_mul, norm_one] at this
  rw [Metric.mem_ball, dist_zero_right] at hw; linarith

private lemma mobInf_ne_zero {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : mobInf w ≠ 0 :=
  div_ne_zero (fun h ↦ by
    have := congrArg norm (show Complex.I * w = -1 by linear_combination h)
    simp only [norm_mul, Complex.norm_I, one_mul, norm_neg, norm_one] at this
    rw [Metric.mem_ball, dist_zero_right] at hw; linarith) (one_sub_I_mul_ne_zero hw)

private lemma mobInf_norm_sq_diff (w : ℂ) :
    ‖1 - Complex.I * w‖ ^ 2 - ‖1 + Complex.I * w‖ ^ 2 = 4 * w.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; simp; ring

private lemma mobInf_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (him : 0 < w.im) :
    mobInf w ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, mobInf, norm_div,
    div_lt_one (norm_pos_iff.mpr (one_sub_I_mul_ne_zero hw))]
  nlinarith [mobInf_norm_sq_diff w, norm_nonneg (1 + Complex.I * w),
    norm_nonneg (1 - Complex.I * w)]

private lemma mobInf_mem_sphere {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (him : w.im = 0) :
    mobInf w ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, mobInf, norm_div,
    div_eq_one_iff_eq (norm_pos_iff.mpr (one_sub_I_mul_ne_zero hw)).ne']
  nlinarith [mobInf_norm_sq_diff w, norm_nonneg (1 + Complex.I * w),
    norm_nonneg (1 - Complex.I * w)]

private lemma mobInf_mem_closedBall {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (him : 0 ≤ w.im) :
    mobInf w ∈ Metric.closedBall (0 : ℂ) 1 :=
  him.eq_or_lt.elim (fun h ↦ Metric.sphere_subset_closedBall (mobInf_mem_sphere hw h.symm))
    (fun h ↦ Metric.ball_subset_closedBall (mobInf_mem_ball hw h))

private lemma mobInf_injOn : Set.InjOn mobInf (Metric.ball (0 : ℂ) 1) := fun z hz w hw hzw ↦ by
  rw [mobInf, mobInf, div_eq_div_iff (one_sub_I_mul_ne_zero hz) (one_sub_I_mul_ne_zero hw)] at hzw
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show 2 * Complex.I * (z - w) = 0 by
    linear_combination hzw)).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))

private lemma ball_notMem_I {z : ℂ} {r : ℝ} (hz : z.im = 0) (hr : r ≤ 1 / 2) :
    ∀ w ∈ Metric.ball z r, w ≠ Complex.I := fun w hw hI ↦ by
  rw [hI, Metric.mem_ball, Complex.dist_eq] at hw
  have := Complex.abs_im_le_norm (Complex.I - z); simp [hz] at this; linarith

private lemma mapsTo_conj_ball {z : ℂ} {r : ℝ} (hz : z.im = 0) :
    Set.MapsTo (starRingEnd ℂ) (Metric.ball z r) (Metric.ball z r) := fun w hw ↦ by
  rw [Metric.mem_ball, ← Complex.conj_eq_iff_im.mpr hz, Complex.dist_conj_conj]; exact hw

/-! ### Angle-Gap Sum, Simple-Pole Residue, and Poisson Kernel Positivity -/

private lemma sum_angleGap_div_pi (P : ConvexHalfPlanePolygon) :
    ∑ k : Fin P.numSides, P.angleGap k / Real.pi = 2 := by
  have hm : 1 ≤ P.numSides := by have := P.three_le; omega
  let f : ℕ → ℝ := fun i ↦ if hi : i < P.numSides then P.angle ⟨i, hi⟩ else 0
  let g : ℕ → ℝ := fun i ↦ if hi : i < P.numSides then P.angleGap ⟨i, hi⟩ else 0
  have hsum : ∑ k : Fin P.numSides, P.angleGap k = 2 * Real.pi := by
    rw [show ∑ k : Fin P.numSides, P.angleGap k = ∑ i ∈ Finset.range P.numSides, g i by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by simp [g, k.isLt]]
    conv_lhs => rw [show P.numSides = (P.numSides - 1) + 1 by omega]
    rw [Finset.sum_range_succ', show ∑ i ∈ Finset.range (P.numSides - 1), g (i + 1) =
      f (P.numSides - 1) - f 0 from (Finset.sum_congr rfl fun i hi ↦ by
        have hi' : i < P.numSides - 1 := Finset.mem_range.mp hi
        simp only [g, f, show i + 1 < P.numSides by omega, show i < P.numSides by omega,
          ↓reduceDIte, P.angleGap_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]).trans (Finset.sum_range_sub _ _),
      show g 0 = f 0 + 2 * Real.pi - f (P.numSides - 1) by
        simp only [g, f, show 0 < P.numSides by omega, show P.numSides - 1 < P.numSides by omega,
          ↓reduceDIte, P.angleGap_def, ↓reduceIte]]; ring
  rw [← Finset.sum_div, hsum]; field_simp [Real.pi_pos.ne']

private lemma tendsto_sub_mul_logDeriv_deriv_inv_comp {h : ℂ → ℂ} {a p : ℂ}
    (hh : AnalyticAt ℂ h p) (hhp : h p = 0) (hdh : deriv h p ≠ 0) :
    Tendsto (fun z ↦ (z - p) * logDeriv (deriv (fun w ↦ a + (h w)⁻¹)) z) (𝓝[≠] p) (𝓝 (-2)) := by
  have hhd_cont : ContinuousAt (deriv h) p := hh.deriv.continuousAt
  have hslope : Tendsto (fun z ↦ (h z - h p) / (z - p)) (𝓝[≠] p) (𝓝 (deriv h p)) :=
    (hasDerivAt_iff_tendsto_slope.mp hh.differentiableAt.hasDerivAt).congr fun z ↦ by
      simp [slope_def_field]
  have hh_ne : ∀ᶠ z in 𝓝[≠] p, h z ≠ 0 := by
    filter_upwards [hslope.eventually (isOpen_ne.mem_nhds hdh)] with z hz h0
    rw [h0, hhp, sub_self, zero_div] at hz; exact hz rfl
  have heq : (fun z ↦ (z - p) * logDeriv (deriv (fun w ↦ a + (h w)⁻¹)) z) =ᶠ[𝓝[≠] p]
      fun z ↦ (z - p) * logDeriv (deriv h) z - 2 * (deriv h z / ((h z - h p) / (z - p))) := by
    filter_upwards [nhdsWithin_le_nhds (hh.eventually_analyticAt.and
      (hhd_cont.eventually (isOpen_ne.mem_nhds hdh))), hh_ne, self_mem_nhdsWithin]
      with z ⟨hz_ana, hz_dh⟩ hz_h hzp
    have hd_ev : deriv (fun w ↦ a + (h w)⁻¹) =ᶠ[𝓝 z] fun w ↦ -(deriv h w / (h w) ^ 2) := by
      filter_upwards [hz_ana.eventually_analyticAt,
        hz_ana.continuousAt.eventually (isOpen_ne.mem_nhds hz_h)] with w hw_ana hw_ne
      exact (show HasDerivAt (fun u ↦ a + (h u)⁻¹) (-(deriv h w / (h w) ^ 2)) w by
        convert (hasDerivAt_const w a).add (hw_ana.differentiableAt.hasDerivAt.inv hw_ne) using 1
        ring).deriv
    have hsq : HasDerivAt (fun w ↦ (h w) ^ 2) (2 * h z * deriv h z) z := by
      convert hz_ana.differentiableAt.hasDerivAt.fun_pow 2 using 1; ring
    have hd2 : HasDerivAt (fun w ↦ -(deriv h w / (h w) ^ 2))
        (-((deriv (deriv h) z * (h z) ^ 2 - deriv h z * (2 * h z * deriv h z)) /
          ((h z) ^ 2) ^ 2)) z :=
      (hz_ana.deriv.differentiableAt.hasDerivAt.div hsq (pow_ne_zero 2 hz_h)).neg
    have hlog : logDeriv (deriv (fun w ↦ a + (h w)⁻¹)) z =
        logDeriv (deriv h) z - 2 * (deriv h z / h z) := by
      rw [(logDeriv_congr_nhds hd_ev).eq_of_nhds, logDeriv_apply, hd2.deriv, logDeriv_apply]
      field_simp [hz_h, hz_dh]
    rw [hlog, hhp, sub_zero]; field_simp [hz_h, sub_ne_zero.mpr hzp]
  have hld_cont : ContinuousAt (logDeriv (deriv h)) p := by
    rw [show logDeriv (deriv h) = fun z ↦ deriv (deriv h) z / deriv h z from
      funext fun z ↦ logDeriv_apply _ _]
    exact hh.deriv.deriv.continuousAt.div hhd_cont hdh
  have h1 : Tendsto (fun z ↦ (z - p) * logDeriv (deriv h) z) (𝓝[≠] p) (𝓝 0) := by
    simpa using (show Tendsto (fun z ↦ (z - p) * logDeriv (deriv h) z) (𝓝 p)
      (𝓝 ((p - p) * logDeriv (deriv h) p)) from
      ((continuous_id.sub continuous_const).continuousAt.mul hld_cont).tendsto).mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun z ↦ 2 * (deriv h z / ((h z - h p) / (z - p)))) (𝓝[≠] p) (𝓝 2) := by
    simpa [div_self hdh] using
      ((hhd_cont.tendsto.mono_left nhdsWithin_le_nhds).div hslope hdh).const_mul (2 : ℂ)
  simpa using (h1.sub h2).congr' heq.symm

private lemma re_add_div_sub_pos {ζ₀ ζ : ℂ} (h0 : ‖ζ₀‖ = 1) (hζ : ‖ζ‖ < 1) :
    0 < ((ζ₀ + ζ) / (ζ₀ - ζ)).re := by
  have hne : ζ₀ - ζ ≠ 0 := fun h ↦ by rw [sub_eq_zero.mp h] at h0; linarith
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
  have h0' : ζ₀.re ^ 2 + ζ₀.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) h0; rw [Complex.sq_norm, Complex.normSq_apply] at this
    simpa [sq] using this
  have hζ' : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [show (ζ₀ + ζ).re * (ζ₀ - ζ).re + (ζ₀ + ζ).im * (ζ₀ - ζ).im = 1 - ‖ζ‖ ^ 2 by
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; linarith]
  exact div_pos (by nlinarith [norm_nonneg ζ]) (sq_pos_of_pos (norm_pos_iff.mpr hne))

private lemma exists_unit_avoid_vertices (P : ConvexHalfPlanePolygon) {a : ℂ}
    {g₀ : ℂ → ℂ} (hgi : Set.InjOn g₀ (Metric.closedBall 0 1)) :
    ∃ u₁ ∈ Metric.sphere (0 : ℂ) 1, a + (g₀ u₁)⁻¹ ∉ Set.range P.vertex := by
  have hSfin : {ζ ∈ Metric.sphere (0 : ℂ) 1 | a + (g₀ ζ)⁻¹ ∈ Set.range P.vertex}.Finite :=
    Set.Finite.of_finite_image (f := fun ζ ↦ a + (g₀ ζ)⁻¹)
      ((Set.finite_range P.vertex).subset fun _ ⟨_, hz, hzw⟩ ↦ hzw ▸ hz.2)
      fun z hz w hw hzw ↦ hgi (Metric.sphere_subset_closedBall hz.1)
        (Metric.sphere_subset_closedBall hw.1) (inv_injective (add_left_cancel hzw))
  have hinf : (Metric.sphere (0 : ℂ) 1).Infinite := Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n : ℂ) - Complex.I) / ((n : ℂ) + Complex.I))
    (fun m n hmn ↦ Nat.cast_injective <| TauCeti.injOn_sub_I_div_add_I
      (TauCeti.add_I_ne_zero_of_im_nonneg (by simp))
      (TauCeti.add_I_ne_zero_of_im_nonneg (by simp)) hmn)
    fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_div]
      exact TauCeti.norm_sub_I_div_norm_add_I_ofReal (n : ℝ)
  obtain ⟨u₁, hu₁, hu₁S⟩ := (hinf.sdiff hSfin).nonempty
  exact ⟨u₁, hu₁, fun h ↦ hu₁S ⟨hu₁, h⟩⟩

/-! ### Partial-Fraction-to-Herglotz Reduction -/

private lemma re_concavity_pos_of_partial_fraction (P : ConvexHalfPlanePolygon)
    {F : ℂ → ℂ} {x : Fin P.numSides → ℝ} {ζ : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1 \ {0})
    (hF_ld : logDeriv (deriv F) ζ =
      (-2 / (Complex.I * (1 + ζ) / (1 - ζ) - Complex.I) +
        -2 / (Complex.I * (1 + ζ) / (1 - ζ) + Complex.I) +
        ∑ k : Fin P.numSides, ((P.angleGap k / Real.pi : ℝ) : ℂ) /
          (Complex.I * (1 + ζ) / (1 - ζ) - (x k : ℂ))) * (2 * Complex.I / (1 - ζ) ^ 2) +
        2 / (1 - ζ)) :
    0 < (-(1 + ζ * deriv (deriv F) ζ / deriv F ζ)).re := by
  have hζ_lt : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ.1
  have hζ0 : ζ ≠ 0 := hζ.2
  have hζ_ne1 : ζ ≠ 1 := fun h ↦ by rw [h, norm_one] at hζ_lt; exact lt_irrefl 1 hζ_lt
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ_ne1.symm
  let z : ℂ := Complex.I * (1 + ζ) / (1 - ζ)
  let α : Fin P.numSides → ℂ := fun k ↦ ((P.angleGap k / Real.pi : ℝ) : ℂ)
  let ζk : Fin P.numSides → ℂ := fun k ↦ ((x k : ℂ) - Complex.I) / ((x k : ℂ) + Complex.I)
  have hζk_sph : ∀ k, ‖ζk k‖ = 1 := fun k ↦ by
    rw [show ‖ζk k‖ = ‖(x k : ℂ) - Complex.I‖ / ‖(x k : ℂ) + Complex.I‖ from norm_div _ _]
    exact TauCeti.norm_sub_I_div_norm_add_I_ofReal (x k)
  have hζk_sub : ∀ k, ζk k - ζ ≠ 0 := fun k h ↦ by
    have hk := hζk_sph k; rw [sub_eq_zero.mp h] at hk; linarith
  have hsum_pi : ∑ k : Fin P.numSides, α k = 2 := by dsimp [α]; exact_mod_cast sum_angleGap_div_pi P
  have hpoles : (-2 / (z - Complex.I) + -2 / (z + Complex.I)) * (2 * Complex.I / (1 - ζ) ^ 2) +
      2 / (1 - ζ) = -2 / ζ - 2 / (1 - ζ) := by
    rw [show z - Complex.I = 2 * Complex.I * ζ / (1 - ζ) by dsimp [z]; field_simp [h1ζ]; ring,
      show z + Complex.I = 2 * Complex.I / (1 - ζ) by dsimp [z]; field_simp [h1ζ]; ring]
    field_simp [h1ζ, mul_ne_zero two_ne_zero Complex.I_ne_zero, hζ0]; ring
  have hsum_simp : (∑ k : Fin P.numSides, α k / (z - (x k : ℂ))) * (2 * Complex.I / (1 - ζ) ^ 2) =
      (∑ k : Fin P.numSides, α k / (ζ - ζk k)) + 2 / (1 - ζ) := by
    rw [Finset.sum_mul, show (2 : ℂ) / (1 - ζ) = ∑ k : Fin P.numSides, α k * (1 / (1 - ζ)) by
        rw [← Finset.sum_mul, hsum_pi]; ring, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show α k / (z - (x k : ℂ)) * (2 * Complex.I / (1 - ζ) ^ 2) =
      α k * (1 / (z - (x k : ℂ)) * (2 * Complex.I / (1 - ζ) ^ 2)) by ring,
      TauCeti.cayley_simple_fraction (x k) hζ_ne1 (fun h ↦ hζk_sub k (by linear_combination -h))]
    ring
  have hherglotz : -(1 + ζ * logDeriv (deriv F) ζ) = ∑ k : Fin P.numSides,
      (α k / 2) * ((ζk k + ζ) / (ζk k - ζ)) := by
    rw [show logDeriv (deriv F) ζ = -2 / ζ + ∑ k : Fin P.numSides, α k / (ζ - ζk k) by
        rw [hF_ld, add_mul, add_right_comm, hpoles, hsum_simp]; ring,
      mul_add, show ζ * (-2 / ζ) = -2 by field_simp [hζ0], Finset.mul_sum,
      show -(1 + (-2 + ∑ k : Fin P.numSides, ζ * (α k / (ζ - ζk k)))) =
        (∑ k : Fin P.numSides, α k / 2) - ∑ k : Fin P.numSides, ζ * (α k / (ζ - ζk k)) by
        rw [← Finset.sum_div, hsum_pi]; ring, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hζk_sub k, show ζ - ζk k ≠ 0 from fun h ↦ hζk_sub k (by linear_combination -h)]
    ring
  rw [mul_div_assoc, ← logDeriv_apply, hherglotz, Complex.re_sum]
  refine Finset.sum_pos (fun k _ ↦ ?_) ⟨⟨0, by have := P.three_le; omega⟩, Finset.mem_univ _⟩
  rw [show α k / 2 = ((P.angleGap k / (2 * Real.pi) : ℝ) : ℂ) by dsimp [α]; push_cast; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (div_pos (P.angleGap_mem k).1 (by positivity))
    (re_add_div_sub_pos (hζk_sph k) hζ_lt)

/-! ### Schwarz Reflection and Infinity Decay of the Pre-Schwarzian -/

private lemma exists_preSchwarzian_continuation (P : ConvexHalfPlanePolygon)
    {f : ℂ → ℂ} {x : Fin P.numSides → ℝ}
    (hf_cont : ContinuousOn f ({z : ℂ | 0 ≤ z.im} \ {Complex.I}))
    (hf_diff : DifferentiableOn ℂ f (upperHalfPlaneSet \ {Complex.I}))
    (hf_inj : Set.InjOn f ({z : ℂ | 0 ≤ z.im} \ {Complex.I}))
    (hf_compl : ∀ z ∈ upperHalfPlaneSet \ {Complex.I}, f z ∈ P.polySetᶜ)
    (hf_fr : ∀ z : ℂ, z.im = 0 → f z ∈ frontier P.openSet)
    (hx : ∀ k : Fin P.numSides, f (x k : ℂ) = P.vertex k) :
    let S : Finset ℂ := insert Complex.I (insert (-Complex.I)
      (Finset.univ.image fun k : Fin P.numSides ↦ (x k : ℂ)))
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (↑S : Set ℂ)ᶜ ∧
      Set.EqOn φ (logDeriv (deriv f)) upperHalfPlaneSet ∧
      ∀ z : ℂ, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z) := by
  intro S
  let ψ : ℂ → ℂ := logDeriv (deriv f)
  let ψu : ℂ → ℂ := fun z ↦ if 0 < z.im then ψ z
    else ((limUnder (𝓝[{w : ℂ | 0 < w.im}] z) ψ).re : ℂ)
  let φ : ℂ → ℂ := TauCeti.schwarzReflection ψu
  have hφ_eq : Set.EqOn φ ψ upperHalfPlaneSet := fun z (hz : 0 < z.im) ↦ by
    simp [φ, TauCeti.schwarzReflection_of_im_nonneg hz.le, ψu, hz]
  have hψ_diff : ∀ z ∈ upperHalfPlaneSet \ {Complex.I}, DifferentiableAt ℂ ψ z := fun z hz ↦ by
    have hopen : IsOpen (upperHalfPlaneSet \ {Complex.I}) :=
      isOpen_upperHalfPlaneSet.sdiff isClosed_singleton
    have hd1 := hf_diff.deriv hopen
    have hne := TauCeti.deriv_ne_zero_of_injOn hf_diff hopen
      (fun u hu v hv h ↦ hf_inj ⟨le_of_lt (show 0 < u.im from hu.1), hu.2⟩
        ⟨le_of_lt (show 0 < v.im from hv.1), hv.2⟩ h) hz
    exact (((hd1.deriv hopen).differentiableAt (hopen.mem_nhds hz)).div
      (hd1.differentiableAt (hopen.mem_nhds hz)) hne).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ logDeriv_apply _ _)
  refine ⟨φ, ?_, hφ_eq, fun z ↦ TauCeti.schwarzReflection_conj z fun h ↦ by simp [ψu, h]⟩
  intro z hz; refine DifferentiableAt.differentiableWithinAt ?_
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · have hc : (starRingEnd ℂ z) ∈ upperHalfPlaneSet \ {Complex.I} := ⟨by simpa using hneg, fun h ↦
      hz (by have hzI : z = -Complex.I := by have := congrArg (starRingEnd ℂ) h; simpa using this
             simp [S, hzI])⟩
    have hmir := (hψ_diff _ hc).conj_conj; rw [Complex.conj_conj] at hmir
    refine hmir.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hneg] with w hw
    simp [φ, ψu, hw]
  · have hz_neI : z ≠ Complex.I := fun h ↦ by rw [h] at hzero; simp at hzero
    obtain ⟨δ, hδ, b, hb, hball_edge⟩ := P.exists_ball_edge_halfPlane (hf_fr z hzero) fun k hk ↦
      hz (by have hzk : z = (x k : ℂ) := hf_inj ⟨hzero.ge, hz_neI⟩
               ⟨by simp, fun h ↦ by have := congrArg Complex.im h; simp at this⟩
               (hk.trans (hx k).symm)
             simp [S, hzk])
    obtain ⟨r₁, hr₁, hr₁_maps⟩ := Metric.continuousWithinAt_iff.mp
      (hf_cont z ⟨hzero.ge, hz_neI⟩) δ hδ
    let r : ℝ := min r₁ (1 / 2)
    have hr : 0 < r := lt_min hr₁ (by norm_num)
    have hnoI := ball_notMem_I hzero (min_le_right r₁ (1 / 2))
    set G := logDeriv (deriv (TauCeti.lineSchwarzReflection 0 1 (f z) b f))
    have hG := TauCeti.differentiableOn_logDeriv_deriv_lineSchwarzReflection Metric.isOpen_ball
      (mapsTo_conj_ball hzero)
      (hf_cont.mono fun w (hw : w ∈ Metric.ball z r ∩ {w | 0 ≤ w.im}) ↦ ⟨hw.2, hnoI w hw.1⟩)
      (hf_diff.mono fun w (hw : w ∈ Metric.ball z r ∩ {w | 0 < w.im}) ↦ ⟨hw.2, hnoI w hw.1⟩)
      (fun w hw hw0 ↦ (hball_edge (f w) (hr₁_maps ⟨hw0.ge, hnoI w hw⟩
        (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)))).1 (hf_fr w hw0))
      (fun w hw hwpos ↦ (hball_edge (f w) (hr₁_maps ⟨hwpos.le, hnoI w hw⟩
        (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)))).2
        (hf_compl w ⟨hwpos, hnoI w hw⟩))
      (fun u hu v hv h ↦ hf_inj ⟨hu.2, hnoI u hu.1⟩ ⟨hv.2, hnoI v hv.1⟩ h)
    have hGψ : Set.EqOn G ψ {w : ℂ | 0 < w.im} :=
      TauCeti.eqOn_logDeriv_deriv_lineSchwarzReflection hb
    have hGconj : ∀ w, G (starRingEnd ℂ w) = starRingEnd ℂ (G w) :=
      TauCeti.logDeriv_deriv_lineSchwarzReflection_conj
    refine (hG.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hc : 0 < (starRingEnd ℂ w).im := by simpa using h
      simp only [φ, TauCeti.schwarzReflection_of_im_neg h, ψu, hc, ↓reduceIte]
      rw [← hGψ hc, hGconj w, Complex.conj_conj]
    · have hlim : Tendsto ψ (𝓝[{u : ℂ | 0 < u.im}] w) (𝓝 (G w)) :=
        ((hG.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hw)).tendsto.mono_left
          nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun u hu ↦ hGψ hu)
      have : (𝓝[{u : ℂ | 0 < u.im}] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by simp [h])
      have hGre : ((G w).re : ℂ) = G w := Complex.conj_eq_iff_re.mp <| by
        simpa [Complex.conj_eq_iff_im.mpr h] using (hGconj w).symm
      simp only [φ, TauCeti.schwarzReflection_of_im_zero h, ψu, h, lt_irrefl, ↓reduceIte]
      rw [hlim.limUnder_eq, hGre]
    · simp only [φ, TauCeti.schwarzReflection_of_im_nonneg h.le, ψu, h, ↓reduceIte]
      exact (hGψ h).symm
  · refine (hψ_diff z ⟨hpos, fun h ↦ hz (by rw [Set.mem_singleton_iff.mp h]; simp [S])⟩)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hpos] with w hw; exact hφ_eq hw

private lemma tendsto_zero_preSchwarzian_cobounded (P : ConvexHalfPlanePolygon)
    {F φ : ℂ → ℂ} {S : Finset ℂ}
    (hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) 1 \ {0}))
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1 \ {0}))
    (hF_inj : Set.InjOn F (Metric.closedBall (0 : ℂ) 1 \ {0}))
    (hF_compl : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, F ζ ∈ P.polySetᶜ)
    (hF_fr : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, F ζ ∈ frontier P.openSet)
    (h1vert : ∀ k : Fin P.numSides, F 1 ≠ P.vertex k)
    (hφ_diff : DifferentiableOn ℂ φ (↑S : Set ℂ)ᶜ)
    (hφ_conj : ∀ z : ℂ, φ (starRingEnd ℂ z) = starRingEnd ℂ (φ z))
    (hφ_eq : Set.EqOn φ (logDeriv (deriv (fun z ↦ F ((z - Complex.I) / (z + Complex.I)))))
      upperHalfPlaneSet) :
    Tendsto φ (Bornology.cobounded ℂ) (𝓝 0) := by
  obtain ⟨δ, hδ, b, hb, hball_edge⟩ := P.exists_ball_edge_halfPlane (hF_fr 1 (by simp)) h1vert
  let gInf : ℂ → ℂ := fun w ↦ (F (mobInf w) - F 1) / b
  have hmob_diff : DifferentiableOn ℂ mobInf (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).add ((differentiableOn_const Complex.I).mul
      differentiableOn_id)).div
      ((differentiableOn_const 1).sub ((differentiableOn_const Complex.I).mul
        differentiableOn_id)) fun w hw ↦ one_sub_I_mul_ne_zero hw
  have hFm_cont : ContinuousOn (fun w ↦ F (mobInf w))
      (Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | 0 ≤ w.im}) :=
    hF_cont.comp (hmob_diff.continuousOn.mono Set.inter_subset_left) fun w hw ↦
      ⟨mobInf_mem_closedBall hw.1 hw.2, mobInf_ne_zero hw.1⟩
  obtain ⟨r₁, hr₁, hr₁_maps⟩ := Metric.continuousWithinAt_iff.mp (hFm_cont 0 (by simp)) δ hδ
  let r : ℝ := min r₁ (1 / 2)
  have hr : 0 < r := lt_min hr₁ (by norm_num)
  have hsub1 : Metric.ball (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (le_trans (min_le_right _ _) (by norm_num))
  have hmaps_inf : ∀ w ∈ Metric.ball (0 : ℂ) r, 0 ≤ w.im → F (mobInf w) ∈ Metric.ball (F 1) δ :=
    fun w hw hwim ↦ by
      simpa [mobInf] using hr₁_maps ⟨hsub1 hw, hwim⟩
        (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _))
  have hmul_inf := TauCeti.tendsto_mul_logDeriv_deriv_upperHalfPlaneSet_of_eqOn_neg_inv
    (f := fun z ↦ F ((z - Complex.I) / (z + Complex.I))) (g := gInf) (q := F 1) (b := b) hr
    (fun w hw ↦ by
      have hw0 : w ≠ 0 := fun h ↦ by simp [h, upperHalfPlaneSet] at hw
      dsimp only [gInf]; rw [cay_neg_inv hw0])
    (((hFm_cont.mono (Set.inter_subset_inter_left _ hsub1)).sub continuousOn_const).div_const b)
    (((hF_diff.comp (hmob_diff.mono (Set.inter_subset_left.trans hsub1))
      fun w hw ↦ ⟨mobInf_mem_ball (hsub1 hw.1) hw.2, mobInf_ne_zero (hsub1 hw.1)⟩).sub_const _)
      |>.div_const b)
    (fun w hw hw0 ↦ (hball_edge (F (mobInf w)) (hmaps_inf w hw hw0.ge)).1
      (hF_fr (mobInf w) (mobInf_mem_sphere (hsub1 hw) hw0)))
    (fun w hw ↦ (hball_edge (F (mobInf w)) (hmaps_inf w hw.1 hw.2.le)).2
      (hF_compl (mobInf w) ⟨mobInf_mem_ball (hsub1 hw.1) hw.2, mobInf_ne_zero (hsub1 hw.1)⟩))
    (fun z hz w hw hzw ↦ mobInf_injOn (hsub1 hz.1) (hsub1 hw.1)
      (hF_inj ⟨mobInf_mem_closedBall (hsub1 hz.1) hz.2, mobInf_ne_zero (hsub1 hz.1)⟩
        ⟨mobInf_mem_closedBall (hsub1 hw.1) hw.2, mobInf_ne_zero (hsub1 hw.1)⟩
        (sub_left_inj.mp ((div_left_inj₀ hb).mp hzw))))
  refine TauCeti.tendsto_zero_cobounded_of_tendsto_mul_upperHalfPlaneSet hmul_inf ?_
    (Filter.Eventually.of_forall hφ_conj) hφ_eq
  filter_upwards [Bornology.isBounded_def.mp S.finite_toSet.isBounded] with z hz _
  exact (hφ_diff.differentiableAt (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz))
    |>.continuousAt.continuousWithinAt

/-! ### Concavity for an Exterior Conformal Map Avoiding Vertices at `1` -/

private lemma concavity_of_avoid_vertices (P : ConvexHalfPlanePolygon) {a : ℂ} (ha : a ∈ P.openSet)
    {g₁ : ℂ → ℂ} (hgc : ContinuousOn g₁ (Metric.closedBall 0 1))
    (hgd : DifferentiableOn ℂ g₁ (Metric.ball 0 1))
    (hgbij : Set.BijOn g₁ (Metric.ball 0 1)
      (insert 0 ((fun w : ℂ ↦ (w - a)⁻¹) '' P.polySetᶜ)))
    (hgi : Set.InjOn g₁ (Metric.closedBall 0 1)) (hg0 : g₁ 0 = 0)
    (h1vert : ∀ k : Fin P.numSides, a + (g₁ 1)⁻¹ ≠ P.vertex k) :
    ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0},
      0 < (-(1 + ζ * deriv (deriv (fun w ↦ a + (g₁ w)⁻¹)) ζ /
        deriv (fun w ↦ a + (g₁ w)⁻¹) ζ)).re := by
  let Ω : Set ℂ := insert 0 ((fun w : ℂ ↦ (w - a)⁻¹) '' P.polySetᶜ)
  let F : ℂ → ℂ := fun ζ ↦ a + (g₁ ζ)⁻¹
  let f : ℂ → ℂ := fun z ↦ F ((z - Complex.I) / (z + Complex.I))
  have hgsph := TauCeti.bijOn_sphere_frontier hgc hgd (hgi.mono Metric.sphere_subset_closedBall)
    hgbij
  have hfrΩ : frontier Ω = (fun w : ℂ ↦ (w - a)⁻¹) '' frontier P.openSet := by
    obtain ⟨hC, hfh, ha_fh⟩ := filledHull_frontier_openSet P ha
    simpa only [hfh] using hC.frontier_insert_zero_image_inv_sub_compl_filledHull ha_fh
  have hg_ne : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1 \ {0}, g₁ ζ ≠ 0 := fun ζ hζ h0 ↦
    hζ.2 (hgi hζ.1 (Metric.mem_closedBall_self zero_le_one) (h0.trans hg0.symm))
  have hF_compl : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, F ζ ∈ P.polySetᶜ := fun ζ hζ ↦ by
    rcases Set.mem_insert_iff.mp (hgbij.mapsTo hζ.1) with h0 | ⟨w, hw, hwg⟩
    · exact absurd h0 (hg_ne ζ ⟨Metric.ball_subset_closedBall hζ.1, hζ.2⟩)
    · dsimp only at hwg; rwa [show F ζ = w by simp [F, ← hwg]]
  have hF_fr : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, F ζ ∈ frontier P.openSet := fun ζ hζ ↦ by
    obtain ⟨w, hw, hwg⟩ := hfrΩ ▸ hgsph.mapsTo hζ; dsimp only at hwg
    rwa [show F ζ = w by simp [F, ← hwg]]
  have hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) 1 \ {0}) :=
    continuousOn_const.add ((hgc.mono Set.sdiff_subset).inv₀ hg_ne)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1 \ {0}) :=
    (differentiableOn_const a).add ((hgd.mono Set.sdiff_subset).inv fun ζ hζ ↦
      hg_ne ζ ⟨Metric.ball_subset_closedBall hζ.1, hζ.2⟩)
  have hF_inj : Set.InjOn F (Metric.closedBall (0 : ℂ) 1 \ {0}) := fun z hz w hw hzw ↦
    hgi hz.1 hw.1 (inv_injective (add_left_cancel hzw))
  have hx_ex : ∀ k : Fin P.numSides, ∃ t : ℝ, f (t : ℂ) = P.vertex k := fun k ↦ by
    obtain ⟨ζ, hζ, hζg⟩ := hgsph.surjOn (hfrΩ ▸ ⟨P.vertex k, P.vertex_mem_frontier k, rfl⟩ :
      (P.vertex k - a)⁻¹ ∈ frontier Ω)
    have hζF : F ζ = P.vertex k := by simp [F, hζg]
    obtain ⟨z, hz0, hz_cay⟩ := TauCeti.bijOn_sub_I_div_add_I_im_nonneg.surjOn
      ⟨Metric.sphere_subset_closedBall hζ, fun h ↦
        h1vert k (by rw [Set.mem_singleton_iff.mp h] at hζF; exact hζF)⟩
    dsimp only at hz_cay
    have hz_im : z.im = 0 := by
      by_contra hne
      have hlt := (TauCeti.norm_sub_I_div_add_I_lt_one_iff
        (TauCeti.add_I_ne_zero_of_im_nonneg hz0)).mpr (lt_of_le_of_ne hz0 (Ne.symm hne))
      rw [hz_cay] at hlt; rw [Metric.mem_sphere, dist_zero_right] at hζ; linarith
    refine ⟨z.re, ?_⟩
    rw [show (z.re : ℂ) =
      z from Complex.ext (by simp) (by simp [hz_im])]; simpa [f, hz_cay] using hζF
  choose x hx using hx_ex
  have hx_inj : Function.Injective x :=
    fun i j hij ↦ P.vertex_injective (by rw [← hx i, ← hx j, hij])
  have hcay_ne0 : ∀ z : ℂ, 0 ≤ z.im → z ≠ Complex.I → (z - Complex.I) / (z + Complex.I) ≠ 0 :=
    fun z hz hI h0 ↦ hI (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right
      (TauCeti.add_I_ne_zero_of_im_nonneg hz)))
  have hf_cont : ContinuousOn f ({z : ℂ | 0 ≤ z.im} \ {Complex.I}) :=
    hF_cont.comp (TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.continuousOn.mono
      Set.sdiff_subset) fun z hz ↦
        ⟨(TauCeti.bijOn_sub_I_div_add_I_im_nonneg.mapsTo hz.1).1, hcay_ne0 z hz.1 hz.2⟩
  have hf_diff : DifferentiableOn ℂ f (upperHalfPlaneSet \ {Complex.I}) :=
    hF_diff.comp (TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono
      fun z (hz : z ∈ upperHalfPlaneSet \ {Complex.I}) ↦ le_of_lt (show 0 < z.im from hz.1))
      fun z hz ↦ ⟨TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz.1,
        hcay_ne0 z hz.1.le hz.2⟩
  have hf_inj : Set.InjOn f ({z : ℂ | 0 ≤ z.im} \ {Complex.I}) := fun z hz w hw hzw ↦
    TauCeti.injOn_sub_I_div_add_I (TauCeti.add_I_ne_zero_of_im_nonneg hz.1)
      (TauCeti.add_I_ne_zero_of_im_nonneg hw.1)
      (hF_inj ⟨(TauCeti.bijOn_sub_I_div_add_I_im_nonneg.mapsTo hz.1).1, hcay_ne0 z hz.1 hz.2⟩
        ⟨(TauCeti.bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw.1).1, hcay_ne0 w hw.1 hw.2⟩ hzw)
  have hf_compl : ∀ z ∈ upperHalfPlaneSet \ {Complex.I}, f z ∈ P.polySetᶜ := fun z hz ↦
    hF_compl _ ⟨TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz.1,
      hcay_ne0 z hz.1.le hz.2⟩
  have hf_fr : ∀ z : ℂ, z.im = 0 → f z ∈ frontier P.openSet := fun z hz ↦ hF_fr _ <| by
    rw [← show ((z.re : ℝ) : ℂ) = z from Complex.ext (by simp) (by simp [hz]), Metric.mem_sphere,
      dist_zero_right, norm_div]
    exact TauCeti.norm_sub_I_div_norm_add_I_ofReal z.re
  let S : Finset ℂ := insert Complex.I (insert (-Complex.I)
    (Finset.univ.image fun k : Fin P.numSides ↦ (x k : ℂ)))
  obtain ⟨φ, hφ_diff, hφ_eq_uhp, hφ_conj⟩ :=
    exists_preSchwarzian_continuation P hf_cont hf_diff hf_inj hf_compl hf_fr hx
  have hres_I : Tendsto (fun z ↦ (z - Complex.I) * φ z) (𝓝[≠] Complex.I) (𝓝 (-2)) := by
    let h : ℂ → ℂ := fun w ↦ g₁ ((w - Complex.I) / (w + Complex.I))
    have hhd : DifferentiableOn ℂ h upperHalfPlaneSet :=
      hgd.comp (TauCeti.differentiableOn_sub_I_div_add_I_im_nonneg.mono
        fun w (hw : w ∈ upperHalfPlaneSet) ↦ le_of_lt (show 0 < w.im from hw))
        TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo
    have hhi : Set.InjOn h upperHalfPlaneSet := fun z hz w hw hzw ↦
      TauCeti.injOn_sub_I_div_add_I (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hz))
        (TauCeti.add_I_ne_zero_of_im_nonneg (le_of_lt hw))
        (hgbij.injOn (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz)
          (TauCeti.bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hw) hzw)
    have hI_mem : Complex.I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    refine (tendsto_sub_mul_logDeriv_deriv_inv_comp (a := a)
      (hhd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hI_mem)) (by simp [h, hg0])
      (TauCeti.deriv_ne_zero_of_injOn hhd isOpen_upperHalfPlaneSet hhi hI_mem)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hI_mem)] with z hz
    rw [hφ_eq_uhp hz]
  have hres_negI : Tendsto (fun z ↦ (z - (-Complex.I)) * φ z) (𝓝[≠] (-Complex.I)) (𝓝 (-2)) := by
    have hmap : Tendsto (starRingEnd ℂ) (𝓝[≠] (-Complex.I)) (𝓝[≠] Complex.I) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (Complex.continuous_conj.continuousAt
        (x := -Complex.I)).tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with z hz h
           exact hz (by have := congrArg (starRingEnd ℂ) h; simpa using this)⟩
    convert Complex.continuous_conj.continuousAt.tendsto.comp (hres_I.comp hmap) using 1
    · ext z; simp [map_sub, map_mul, hφ_conj]
    · simp only [map_neg, map_ofNat]
  have hres_vert : ∀ k : Fin P.numSides,
      Tendsto (fun z ↦ (z - (x k : ℂ)) * φ z) (𝓝[≠] (x k : ℂ))
        (𝓝 ((P.angleGap k / Real.pi : ℝ) : ℂ)) := fun k ↦ by
    obtain ⟨hβ12, δ, hδ, b, _, hsec⟩ := P.exists_ball_vertex_sector k
    let β : ℝ := 1 + P.angleGap k / Real.pi
    obtain ⟨r₁, hr₁, hr₁_maps⟩ := Metric.continuousWithinAt_iff.mp
      (hf_cont (x k : ℂ) ⟨by simp, fun h ↦ by have := congrArg Complex.im h; simp at this⟩) δ hδ
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp
      (S.erase (x k : ℂ)).finite_toSet.isClosed.isOpen_compl (x k : ℂ) (by simp)
    let r : ℝ := min (min r₁ r₂) (1 / 2)
    have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (by norm_num)
    have hnoI := ball_notMem_I (z := (x k : ℂ)) (by simp) (min_le_right (min r₁ r₂) (1 / 2))
    have hmaps_v : ∀ w ∈ Metric.ball (x k : ℂ) r, 0 ≤ w.im → f w ∈ Metric.ball (P.vertex k) δ :=
      fun w hw hwim ↦ by
        rw [← hx k]; exact hr₁_maps ⟨hwim, hnoI w hw⟩
          (lt_of_lt_of_le (Metric.mem_ball.mp hw) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hlim := TauCeti.tendsto_sub_mul_nhdsNE_of_sector
      (φ := φ) (f := f) (x := x k) (r := r) (β := β) (Ω := Metric.ball (x k : ℂ) r) (b := b) hr
      (hφ_diff.mono fun w hw hmem ↦ hr₂_sub (Metric.ball_subset_ball
        (le_trans (min_le_left _ _) (min_le_right _ _)) hw.1) (Finset.mem_erase.mpr ⟨hw.2, hmem⟩))
      (fun z _ ↦ hφ_conj z) (hφ_eq_uhp.mono Set.inter_subset_left) ⟨by linarith [hβ12.1], hβ12.2⟩
      Metric.isOpen_ball (mapsTo_conj_ball (by simp)) (Metric.mem_ball_self hr)
      (hf_cont.mono fun w (hw : w ∈ Metric.ball (x k : ℂ) r ∩ {w | 0 ≤ w.im}) ↦ ⟨hw.2, hnoI w hw.1⟩)
      (hf_diff.mono fun w (hw : w ∈ Metric.ball (x k : ℂ) r ∩ {w | 0 < w.im}) ↦ ⟨hw.2, hnoI w hw.1⟩)
      (fun u hu v hv h ↦ hf_inj ⟨hu.2, hnoI u hu.1⟩ ⟨hv.2, hnoI v hv.1⟩ h)
      (fun w hw hwpos ↦ by
        rw [hx k]; exact (hsec (f w) (hmaps_v w hw hwpos.le)).1 (hf_compl w ⟨hwpos, hnoI w hw⟩))
      (fun w hw hw0 hne ↦ by
        rw [hx k] at hne ⊢; exact (hsec (f w) (hmaps_v w hw hw0.ge)).2 (hf_fr w hw0) hne)
    rwa [show ((β : ℂ) - 1) = ((P.angleGap k / Real.pi : ℝ) : ℂ) by dsimp [β]; push_cast; ring]
      at hlim
  have hne_im : ∀ u v : ℂ, u.im ≠ v.im → u ≠ v := fun _ _ h he ↦ h (congrArg Complex.im he)
  let c : ℂ → ℂ := fun s ↦
    if s = Complex.I then -2 else if s = -Complex.I then -2
    else if h : ∃ k : Fin P.numSides, (x k : ℂ) = s then
      ((P.angleGap h.choose / Real.pi : ℝ) : ℂ) else 0
  have hc_vert : ∀ k : Fin P.numSides, c (x k : ℂ) = ((P.angleGap k / Real.pi : ℝ) : ℂ) :=
    fun k ↦ by
    have hex : ∃ j : Fin P.numSides, (x j : ℂ) = (x k : ℂ) := ⟨k, rfl⟩
    have hch : hex.choose = k := hx_inj (Complex.ofReal_injective hex.choose_spec)
    simp only [c, hne_im _ _ (by simp : ((x k : ℂ)).im ≠ Complex.I.im),
      hne_im _ _ (by simp : ((x k : ℂ)).im ≠ (-Complex.I).im), ↓reduceIte, hex, ↓reduceDIte, hch]
  have hnegI_ne : (-Complex.I : ℂ) ≠ Complex.I := hne_im _ _ (by norm_num)
  have hpf := TauCeti.Contour.eqOn_sum_div_sub_of_tendsto (c := c) hφ_diff (fun s hs ↦ by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with rfl | rfl | ⟨k, rfl⟩
    · simpa [c] using hres_I
    · simpa [c, hnegI_ne] using hres_negI
    · rw [hc_vert k]; exact hres_vert k)
    (tendsto_zero_preSchwarzian_cobounded P hF_cont hF_diff hF_inj hF_compl hF_fr h1vert hφ_diff
      hφ_conj hφ_eq_uhp)
  intro ζ hζ
  have hζ_ne1 : ζ ≠ 1 := fun h ↦ by
    have h1 := hζ.1; rw [h, Metric.mem_ball, dist_zero_right, norm_one] at h1; exact lt_irrefl 1 h1
  let z : ℂ := Complex.I * (1 + ζ) / (1 - ζ)
  have hz_im : 0 < z.im := TauCeti.bijOn_I_mul_one_add_div_one_sub_ball.mapsTo hζ.1
  have hz_cay : (z - Complex.I) / (z + Complex.I) = ζ := by
    have h1 : 1 - ζ ≠ 0 := sub_ne_zero.mpr hζ_ne1.symm
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    dsimp [z]; field_simp [h1, h2I]; ring
  have hz_notS : z ∉ (↑S : Set ℂ) := by
    simp only [S, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range, not_or, not_exists]
    exact ⟨fun h ↦ hζ.2 (by rw [← hz_cay, h]; simp), hne_im _ _ (by simp; linarith),
      fun k ↦ (hne_im _ _ (by simp; linarith)).symm⟩
  have hpf_z : φ z = -2 / (z - Complex.I) + -2 / (z + Complex.I) +
      ∑ k : Fin P.numSides, ((P.angleGap k / Real.pi : ℝ) : ℂ) / (z - (x k : ℂ)) := by
    rw [hpf hz_notS]; dsimp only
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
          not_exists]
        exact ⟨hnegI_ne.symm, fun k ↦ hne_im _ _ (by simp)⟩),
      Finset.sum_insert (by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun k ↦ hne_im _ _ (by simp)),
      Finset.sum_image (fun i _ j _ hij ↦ hx_inj (Complex.ofReal_injective hij)),
      show c Complex.I = -2 by simp [c], show c (-Complex.I) = -2 by simp [c, hnegI_ne],
      sub_neg_eq_add, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [hc_vert k]
  have hF_eq : F =ᶠ[𝓝 ζ] f ∘ fun ξ : ℂ ↦ Complex.I * (1 + ξ) / (1 - ξ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hζ.1] with ξ hξ
    have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, Metric.mem_ball, dist_zero_right, norm_one] at hξ; exact lt_irrefl 1 hξ
    dsimp [Function.comp, f]; congr 1
    field_simp [h1ξ, mul_ne_zero two_ne_zero Complex.I_ne_zero]; ring
  have hz_mem : z ∈ upperHalfPlaneSet \ {Complex.I} :=
    ⟨hz_im, fun h ↦ hζ.2 (by rw [← hz_cay, h]; simp)⟩
  have hci_ana : AnalyticAt ℂ (fun ξ : ℂ ↦ Complex.I * (1 + ξ) / (1 - ξ)) ζ :=
    (((differentiableOn_const Complex.I).mul ((differentiableOn_const 1).add
      differentiableOn_id)).div ((differentiableOn_const 1).sub differentiableOn_id)
      fun w hw ↦ sub_ne_zero.mpr (Ne.symm hw)).analyticAt (isOpen_ne.mem_nhds hζ_ne1)
  have hf'_ne : deriv f z ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf_diff (isOpen_upperHalfPlaneSet.sdiff isClosed_singleton)
      (fun u hu v hv h ↦ hf_inj ⟨le_of_lt (show 0 < u.im from hu.1), hu.2⟩
        ⟨le_of_lt (show 0 < v.im from hv.1), hv.2⟩ h) hz_mem
  have hF_ld : logDeriv (deriv F) ζ = φ z * (2 * Complex.I / (1 - ζ) ^ 2) + 2 / (1 - ζ) := by
    rw [(logDeriv_congr_nhds hF_eq.deriv).eq_of_nhds,
      TauCeti.logDeriv_deriv_comp (f := f) (g := fun ξ : ℂ ↦ Complex.I * (1 + ξ) / (1 - ξ))
        (hf_diff.analyticAt ((isOpen_upperHalfPlaneSet.sdiff isClosed_singleton).mem_nhds hz_mem))
        hci_ana hf'_ne, hφ_eq_uhp hz_im,
      (TauCeti.hasDerivAt_I_mul_one_add_div_one_sub hζ_ne1).deriv,
      TauCeti.logDeriv_deriv_I_mul_one_add_div_one_sub]
  exact re_concavity_pos_of_partial_fraction P hζ (by rw [hF_ld, hpf_z])

/-! ### Main Theorem -/

/-- For any compact convex polygon `P` and interior point `a ∈ P.openSet`, there exists a
normalized Riemann map `g : ℂ → ℂ` of `Metric.ball 0 1` onto the inverted exterior
`insert 0 ((fun w ↦ (w - a)⁻¹) '' P.polySetᶜ)` with `g 0 = 0`, `0 < (deriv g 0).re`, and
`(deriv g 0).im = 0`, such that the exterior conformal map `w ↦ a + (g w)⁻¹` satisfies the strict
analytic concavity inequality on `Metric.ball 0 1 \ {0}`. -/
theorem exists_exterior_concave_map_of_convexHalfPlanePolygon
    (P : ConvexHalfPlanePolygon) {a : ℂ} (ha : a ∈ P.openSet) :
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      Set.BijOn g (Metric.ball 0 1) (insert 0 ((fun w : ℂ ↦ (w - a)⁻¹) '' P.polySetᶜ)) ∧
      g 0 = 0 ∧
      0 < (deriv g 0).re ∧ (deriv g 0).im = 0 ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0},
        0 < (-(1 + ζ * deriv (deriv (fun w ↦ a + (g w)⁻¹)) ζ /
          deriv (fun w ↦ a + (g w)⁻¹) ζ)).re := by
  have hJD := isJordanDomain_inv_compl_of_convexHalfPlanePolygon P ha
  obtain ⟨g₀, hg₀c, hg₀d, hg₀bij, hg₀0, e, he⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem
      hJD.isOpen hJD.isConnected hJD.isBounded hJD.isJordanCurve_frontier (Set.mem_insert 0 _)
  have hg₀i : Set.InjOn g₀ (Metric.closedBall 0 1) := fun z hz w hw hzw ↦
    congrArg Subtype.val (e.injective (Subtype.ext (by simpa [he] using hzw) :
      e ⟨z, hz⟩ = e ⟨w, hw⟩))
  have hrot_cl : ∀ u : ℂ, ‖u‖ = 1 →
      Set.MapsTo (fun ζ ↦ u * ζ) (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
    fun u hu ζ hζ ↦ by simpa [Metric.mem_closedBall, dist_zero_right, hu] using hζ
  have hrot_bij : ∀ u : ℂ, ‖u‖ = 1 →
      Set.BijOn (fun ζ ↦ u * ζ) (Metric.ball 0 1) (Metric.ball 0 1) := fun u hu ↦ by
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    exact ⟨fun ζ hζ ↦ by simpa [Metric.mem_ball, dist_zero_right, hu] using hζ,
      fun _ _ _ _ h ↦ mul_left_cancel₀ hu_ne h,
      fun w hw ↦ ⟨u⁻¹ * w, by simpa [Metric.mem_ball, dist_zero_right, hu] using hw,
        mul_inv_cancel_left₀ hu_ne w⟩⟩
  obtain ⟨u₁, hu₁_sph, hu₁_vert⟩ := exists_unit_avoid_vertices P (a := a) hg₀i
  have hu₁_norm : ‖u₁‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₁_sph
  have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁_norm]; exact one_ne_zero)
  let g₁ : ℂ → ℂ := fun ζ ↦ g₀ (u₁ * ζ)
  have hg₁d := hg₀d.comp ((differentiableOn_const u₁).mul differentiableOn_id)
    (hrot_bij u₁ hu₁_norm).mapsTo
  have hg₁_conc := concavity_of_avoid_vertices P ha
    (hg₀c.comp (continuous_const.mul continuous_id).continuousOn (hrot_cl u₁ hu₁_norm)) hg₁d
    (hg₀bij.comp (hrot_bij u₁ hu₁_norm))
    (hg₀i.comp (fun _ _ _ _ h ↦ mul_left_cancel₀ hu₁_ne h) (hrot_cl u₁ hu₁_norm))
    (by simp [hg₀0]) (fun k hk ↦ hu₁_vert ⟨k, by simpa [g₁] using hk.symm⟩)
  have hd₀_ne := TauCeti.deriv_ne_zero_of_injOn hg₀d Metric.isOpen_ball hg₀bij.injOn
    (Metric.mem_ball_self one_pos)
  let d : ℂ := deriv g₀ 0
  let u₀ : ℂ := starRingEnd ℂ d / (‖d‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg d),
      div_self (norm_ne_zero_iff.mpr hd₀_ne)]
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₀_norm]; exact one_ne_zero)
  let g : ℂ → ℂ := fun ζ ↦ g₀ (u₀ * ζ)
  have hdg0 : deriv g 0 = (‖d‖ : ℂ) := by
    have hg₀_hd : HasDerivAt g₀ d (u₀ * 0) := by
      simpa [d] using (hg₀d.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).hasDerivAt
    rw [(show HasDerivAt g (d * u₀) 0 from hg₀_hd.comp 0
      (by simpa using (hasDerivAt_id (0 : ℂ)).const_mul u₀)).deriv]
    have hdn : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd₀_ne)
    rw [show d * u₀ = (d * starRingEnd ℂ d) / (‖d‖ : ℂ) by dsimp [u₀]; ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; field_simp [hdn]
  refine ⟨g, hg₀d.comp ((differentiableOn_const u₀).mul differentiableOn_id)
      (hrot_bij u₀ hu₀_norm).mapsTo, hg₀bij.comp (hrot_bij u₀ hu₀_norm), by simp [g, hg₀0],
    by rw [hdg0]; simpa using norm_pos_iff.mpr hd₀_ne, by rw [hdg0]; simp, fun ζ hζ ↦ ?_⟩
  let v : ℂ := u₁⁻¹ * u₀
  have hv_ne : v ≠ 0 := mul_ne_zero (inv_ne_zero hu₁_ne) hu₀_ne
  have hg_eq : (fun w ↦ a + (g w)⁻¹) = fun w ↦ (fun z ↦ a + (g₁ z)⁻¹) (v * w) := by
    ext w; simp only [g, g₁, v, ← mul_assoc, mul_inv_cancel₀ hu₁_ne, one_mul]
  have hF₁_diff : DifferentiableOn ℂ (fun z ↦ a + (g₁ z)⁻¹) (Metric.ball (0 : ℂ) 1 \ {0}) :=
    (differentiableOn_const a).add ((hg₁d.mono Set.sdiff_subset).inv fun z hz h0 ↦
      hz.2 ((mul_eq_zero.mp (hg₀i (Metric.ball_subset_closedBall
        ((hrot_bij u₁ hu₁_norm).mapsTo hz.1)) (Metric.mem_closedBall_self zero_le_one)
        (h0.trans hg₀0.symm))).resolve_left hu₁_ne))
  have hF₁_inj : Set.InjOn (fun z ↦ a + (g₁ z)⁻¹) (Metric.ball (0 : ℂ) 1 \ {0}) :=
    fun z₁ hz₁ z₂ hz₂ h ↦ mul_left_cancel₀ hu₁_ne <| hg₀i
      (Metric.ball_subset_closedBall ((hrot_bij u₁ hu₁_norm).mapsTo hz₁.1))
      (Metric.ball_subset_closedBall ((hrot_bij u₁ hu₁_norm).mapsTo hz₂.1))
      (inv_injective (add_left_cancel h))
  have hvζ : v * ζ ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
    ⟨(hrot_bij v (by simp [v, hu₁_norm, hu₀_norm])).mapsTo hζ.1, mul_ne_zero hv_ne hζ.2⟩
  rw [hg_eq, neg_one_add_mul_deriv_div_comp_mul (Metric.isOpen_ball.sdiff isClosed_singleton)
    hF₁_diff hv_ne hvζ
    (TauCeti.deriv_ne_zero_of_injOn hF₁_diff (Metric.isOpen_ball.sdiff isClosed_singleton)
      hF₁_inj hvζ)]
  exact hg₁_conc (v * ζ) hvζ

end Complex
