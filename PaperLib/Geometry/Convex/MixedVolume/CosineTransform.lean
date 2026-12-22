module

public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
public import PaperLib.Geometry.Convex.ProjectionBody

import PaperLib.Geometry.Convex.SmoothBody
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Cosine Transform of Projection Areas and Spherical Injectivity

This module establishes the cosine-transform representation of hyperplane projection areas,
antipodal invariance of area measures for origin-symmetric convex bodies, and uniqueness of even
finite Borel measures on $S^{n-1}$ from their spherical cosine transforms:

1. **Cosine-transform representation of projection areas**:
   `ConvexBody.projVol_orthHyperplaneProj_eq_projArea` identifies the $(n - 1)$-dimensional
   projection volume `K.projVol (orthHyperplaneProj hv)` with `K.projArea v` for `‖v‖ = 1`, and
   `ConvexBody.two_mul_projArea_eq_integral_abs_inner_areaMeasure` establishes
   `2 * K.projArea v = ∫ u : S^{n-1}, |⟪v, u⟫| dS_{n-1}(K, u)` for all $v \in \mathbb{R}^n$.
2. **Antipodal invariance of area measures**:
   `ConvexBody.areaMeasure_map_neg_of_isOriginSymmetric` shows that if `K` is origin-symmetric,
   then `areaMeasure k K` is invariant under the antipodal map `u ↦ -u` on $S^{n-1}$.
3. **Cosine-transform injectivity**
   (`MeasureTheory.eq_of_map_neg_eq_of_forall_integral_abs_inner_eq`):
   if two even finite Borel measures $\mu, \nu$ on $S^{n-1}$ satisfy
   $\int_{S^{n-1}} |\langle v, u \rangle|\, d\mu(u) =
   \int_{S^{n-1}} |\langle v, u \rangle|\, d\nu(u)$
   for all $v \in S^{n-1}$, then $\mu = \nu$ (proved via equal total mass, Gaussian slice
   convolution, second-order differentiation under the integral, Stone–Weierstrass moment
   recovery, odd-moment cancellation, exponential series summation, and Stone–Weierstrass on
   $S^{n-1}$).

## Main declarations

- `ConvexBody.projVol_orthHyperplaneProj_eq_projArea`,
  `ConvexBody.two_mul_projArea_eq_integral_abs_inner_areaMeasure`: bridge between `projVol`,
  `projArea`, and the spherical cosine transform of `areaMeasure (n - 1) K`.
- `ConvexBody.areaMeasure_map_neg_of_isOriginSymmetric`: antipodal invariance of `areaMeasure k K`
  when `K.IsOriginSymmetric`.
- `MeasureTheory.eq_of_map_neg_eq_of_forall_integral_abs_inner_eq`: injectivity of the cosine
  transform on even finite Borel measures on $S^{n-1}$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Section 1: Cosine-Transform Bridge and Antipodal Invariance -/

namespace ConvexBody

section CosineBridgeAndSymmetry

/-- For a unit vector `v`, the hyperplane projection volume `K.projVol (orthHyperplaneProj hv)`
equals `K.projArea v`. -/
theorem projVol_orthHyperplaneProj_eq_projArea {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    K.projVol (orthHyperplaneProj hv) = K.projArea v := by
  let E := EuclideanSpace ℝ (Fin n)
  let P := orthHyperplaneProj hv
  have hrange : LinearMap.range P.val.toLinearMap = (ℝ ∙ v)ᗮ := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨y, hy⟩ ↦ by
        rw [← hy]
        change (ℝ ∙ v)ᗮ.starProjection y ∈ (ℝ ∙ v)ᗮ
        exact Submodule.starProjection_apply_mem _ y,
      fun hx ↦ ⟨x, by
        rw [coe_orthHyperplaneProj, Submodule.starProjection_eq_self_iff.mpr hx]⟩⟩
  let e : LinearMap.range P.val.toLinearMap ≃ₗᵢ[ℝ] (ℝ ∙ v)ᗮ :=
    LinearIsometryEquiv.ofEq _ _ hrange
  have hpre :
      e.toMeasurableEquiv ⁻¹'
          (Subtype.val ⁻¹' ((ℝ ∙ v)ᗮ.starProjection '' (K : Set E)) : Set (ℝ ∙ v)ᗮ) =
        (Subtype.val ⁻¹' (P.val '' (K : Set E)) : Set (LinearMap.range P.val.toLinearMap)) := by
    ext y
    simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv, Set.mem_image, P,
      coe_orthHyperplaneProj]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [e] using hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simpa [e] using hxy⟩⟩
  rw [projVol_def, projArea_def, hv, one_mul, ← hpre, Measure.real, Measure.real,
    e.measurePreserving.measure_preimage_equiv (f := e.toMeasurableEquiv)]

/-- **Cosine-transform representation of hyperplane projection area**: for every convex body `K`
in `ℝ^n` and every vector `v ∈ ℝ^n`,
`2 * K.projArea v = ∫ u : S^{n-1}, |⟪v, u⟫| dS_{n-1}(K, u)`. -/
theorem two_mul_projArea_eq_integral_abs_inner_areaMeasure {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    2 * K.projArea v =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |⟪v, u.val⟫| ∂areaMeasure (n - 1) K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun u ↦ by
        have h := mem_sphere_zero_iff_norm.mp u.property
        simp [Subsingleton.elim u.val 0] at h⟩
    simp [Subsingleton.elim v 0]
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let v₀ : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hv₀ : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hv_eq : v = ‖v‖ • v₀ := by simp [v₀, smul_smul, mul_inv_cancel₀ hv_pos.ne']
  have hscale : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ |⟪v, u.val⟫|) =
      fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ‖v‖ * |⟪v₀, u.val⟫| :=
    funext fun u ↦ by
      calc |⟪v, u.val⟫| = |⟪‖v‖ • v₀, u.val⟫| := by rw [← hv_eq]
        _ = ‖v‖ * |⟪v₀, u.val⟫| := by rw [real_inner_smul_left, abs_mul, abs_of_pos hv_pos]
  rw [hscale, integral_const_mul]
  have hv_proj : K.projArea v = ‖v‖ * K.projArea v₀ := by
    conv_lhs => rw [hv_eq, K.projArea_smul, abs_of_pos hv_pos]
  rw [hv_proj, mul_left_comm]
  congr 1
  have hcauchy := cauchy_projection_formula K hv₀ (orthHyperplaneProj_apply_self hv₀)
  rw [projVol_orthHyperplaneProj_eq_projArea K hv₀] at hcauchy
  have hperm : mixedVolume (fun r : Fin n ↦ if r.val < n - 1 then K else symmSegment v₀) =
      mixedVolume (consBody (symmSegment v₀) (fun _ : Fin (n - 1) ↦ K)) := by
    let last : Fin n := ⟨n - 1, by omega⟩
    rw [← mixedVolume_comp_perm (consBody (symmSegment v₀) (fun _ : Fin (n - 1) ↦ K))
      (Equiv.swap ⟨0, hn⟩ last)]
    congr 1; funext r; simp only [Function.comp_apply]
    by_cases hr : r = last
    · subst hr; rw [Equiv.swap_apply_right, consBody_zero hn]; simp [last]
    · have hlt : r.val < n - 1 := by
        have : r.val ≠ n - 1 := fun h ↦ hr (Fin.ext h); omega
      by_cases hr0 : r = ⟨0, hn⟩
      · subst hr0
        have hlast0 : last.val ≠ 0 := by dsimp [last]; omega
        rw [Equiv.swap_apply_left]; simp [hlt, consBody_def, hlast0]
      · rw [Equiv.swap_apply_of_ne_of_ne hr0 hr]
        have hr0' : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
        simp [hlt, consBody_def, hr0']
  have harea : mixedAreaMeasure (fun _ : Fin (n - 1) ↦ K) = areaMeasure (n - 1) K := by
    rw [areaMeasure_def]; congr 1; funext i; simp [i.isLt]
  rw [hperm, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn, harea,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))] at hcauchy
  simpa only [innerSupportFun_symmSegment] using hcauchy.symm

private lemma isOriginSymmetric_closedUnitBall (n : ℕ) :
    (closedUnitBall (EuclideanSpace ℝ (Fin n))).IsOriginSymmetric := by
  rw [isOriginSymmetric_iff]; intro x hx
  rw [mem_closedUnitBall, norm_neg]; exact mem_closedUnitBall.mp hx

private lemma map_neg_eq_of_isOriginSymmetric {n : ℕ}
    {B : ConvexBody (EuclideanSpace ℝ (Fin n))} (hB : B.IsOriginSymmetric) :
    B.map (LinearIsometryEquiv.neg ℝ).toLinearIsometry.toContinuousLinearMap = B := by
  apply SetLike.coe_injective; rw [coe_map]
  have himg : ((LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) '' (B : Set _)) =
      -(B : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [show -x = y by rw [← hyx]; exact neg_neg y],
      fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
  exact himg.trans hB.neg_coe

/-- For every origin-symmetric convex body `K` and every `k : ℕ`, the $k$-th area measure
`areaMeasure k K` is invariant under the antipodal map `u ↦ -u` on `S^{n-1}`. -/
theorem areaMeasure_map_neg_of_isOriginSymmetric {n : ℕ} (k : ℕ)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsOriginSymmetric) :
    Measure.map (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ -u)
        (areaMeasure k K) =
      areaMeasure k K := by
  rw [areaMeasure_def]
  have hmap := mixedAreaMeasure_map_linearIsometryEquiv
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n)))
    (fun i : Fin (n - 1) ↦ if i.val < k then K else closedUnitBall (EuclideanSpace ℝ (Fin n)))
  have hfn :
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (⟨(LinearIsometryEquiv.neg ℝ) u.val, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
            mem_sphere_zero_iff_norm.mp u.property]⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) =
        fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ -u :=
    funext fun u ↦ Subtype.ext rfl
  rw [hfn] at hmap
  rw [hmap]
  congr 1; funext i
  by_cases hi : i.val < k
  · simp only [hi, ite_true]; exact map_neg_eq_of_isOriginSymmetric hK
  · simp only [hi, ite_false]
    exact map_neg_eq_of_isOriginSymmetric (isOriginSymmetric_closedUnitBall n)

end CosineBridgeAndSymmetry

end ConvexBody

/-! ### Section 2: Cosine-Transform Injectivity for Even Finite Borel Measures -/

namespace MeasureTheory

section CosineInjectivity

private lemma sphere_abs_inner_eq_of_all_vec {n : ℕ}
    {μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (heq : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ u, |⟪v.val, u.val⟫| ∂μ = ∫ u, |⟪v.val, u.val⟫| ∂ν)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |⟪x, u.val⟫| ∂μ =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, |⟪x, u.val⟫| ∂ν := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
        inv_mul_cancel₀ hx_pos.ne']⟩
  have hx_eq : x = ‖x‖ • v.val := by simp [v, smul_smul, mul_inv_cancel₀ hx_pos.ne']
  have hscale (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      |⟪x, u.val⟫| = ‖x‖ * |⟪v.val, u.val⟫| := by
    calc |⟪x, u.val⟫| = |⟪‖x‖ • v.val, u.val⟫| := by rw [← hx_eq]
      _ = ‖x‖ * |⟪v.val, u.val⟫| := by rw [real_inner_smul_left, abs_mul, abs_of_pos hx_pos]
  simp_rw [hscale, integral_const_mul, heq v]

private lemma measureReal_univ_eq_of_forall_integral_abs_inner_eq {n : ℕ}
    {μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ u, |⟪v.val, u.val⟫| ∂μ = ∫ u, |⟪v.val, u.val⟫| ∂ν) :
    μ.real Set.univ = ν.real Set.univ := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := (volume : Measure E).toSphere
  have hCompactS : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hCompactProd : CompactSpace (S × S) := inferInstance
  have hint (ρ : Measure S) [IsFiniteMeasure ρ] :
      Integrable (Function.uncurry fun x u : S ↦ |⟪x.val, u.val⟫|) (σ.prod ρ) :=
    ((continuous_subtypeVal.comp continuous_fst).inner
      (continuous_subtypeVal.comp continuous_snd)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hswap := calc
    ∫ u : S, (∫ x : S, |⟪x.val, u.val⟫| ∂σ) ∂μ
        = ∫ x : S, (∫ u : S, |⟪x.val, u.val⟫| ∂μ) ∂σ := (integral_integral_swap (hint μ)).symm
    _ = ∫ x : S, (∫ u : S, |⟪x.val, u.val⟫| ∂ν) ∂σ :=
        integral_congr_ae (ae_of_all _ fun x ↦ heq x)
    _ = ∫ u : S, (∫ x : S, |⟪x.val, u.val⟫| ∂σ) ∂ν := integral_integral_swap (hint ν)
  have hconst (u : S) :
      ∫ x : S, |⟪x.val, u.val⟫| ∂σ = 2 * ConvexBody.unitBallVol (n - 1) := by
    have h := ConvexBody.integral_abs_inner_toSphere u.val
    rw [norm_eq_of_mem_sphere u, mul_one] at h; exact h
  have heval (ρ : Measure S) :
      ∫ u : S, (∫ x : S, |⟪x.val, u.val⟫| ∂σ) ∂ρ =
        ρ.real Set.univ * (2 * ConvexBody.unitBallVol (n - 1)) := by
    rw [integral_congr_ae (ae_of_all _ hconst), integral_const, smul_eq_mul]
  rw [heval μ, heval ν] at hswap
  have hpos : 0 < 2 * ConvexBody.unitBallVol (n - 1) := by
    have := ConvexBody.unitBallVol_pos (n - 1); positivity
  exact mul_right_cancel₀ hpos.ne' hswap

private lemma integrable_exp_neg_half_sq_euclidean {n : ℕ} :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖z‖ ^ 2 / 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hprod :
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖z‖ ^ 2 / 2)) ∘
          (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) =
        fun x : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2) := by
    ext x; rw [Function.comp_apply, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 1; ring
  rw [hprod]
  exact Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by norm_num)

private lemma integrable_norm_sq_mul_exp_neg_half_sq_euclidean {n : ℕ} :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / 2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  have hsum :
      ((fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / 2)) ∘
          (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))) =
        fun x : Fin n → ℝ ↦
          ∑ i : Fin n, ∏ j : Fin n,
            (if j = i then (x j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x j) ^ 2)
              else Real.exp (-(1 / 2 : ℝ) * (x j) ^ 2)) := by
    ext x; simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
    have hprod_split (i : Fin n) :
        (∏ j : Fin n, (if j = i then (x j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x j) ^ 2)
            else Real.exp (-(1 / 2 : ℝ) * (x j) ^ 2))) =
          (x i) ^ 2 * ∏ j : Fin n, Real.exp (-(1 / 2 : ℝ) * (x j) ^ 2) := by
      have h1 :
          (fun j : Fin n ↦ if j = i then (x j) ^ 2 * Real.exp (-(1 / 2 : ℝ) * (x j) ^ 2)
              else Real.exp (-(1 / 2 : ℝ) * (x j) ^ 2)) =
            fun j : Fin n ↦
              (if j = i then (x j) ^ 2 else 1) * Real.exp (-(1 / 2 : ℝ) * (x j) ^ 2) := by
        ext j; split_ifs <;> simp
      rw [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    simp_rw [hprod_split, ← Finset.sum_mul]; congr 1
    rw [← Real.exp_sum]; congr 1
    simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [hsum]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  let fi (j : Fin n) (t : ℝ) : ℝ :=
    if j = i then t ^ 2 * Real.exp (-(1 / 2 : ℝ) * t ^ 2) else Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  exact Integrable.fintype_prod (f := fi) fun j ↦ by
    dsimp only [fi]
    by_cases hji : j = i
    · subst hji; simpa using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (-1 : ℝ) < 2)
    · simpa [hji] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma integral_exp_neg_half_sq_orth_eq {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫ w : (ℝ ∙ u.val)ᗮ, Real.exp (-‖w‖ ^ 2 / 2) =
      ∫ w : EuclideanSpace ℝ (Fin (n - 1)), Real.exp (-‖w‖ ^ 2 / 2) := by
  have hu0 : u.val ≠ 0 := fun h ↦ by
    have := mem_sphere_zero_iff_norm.mp u.property; simp [h] at this
  have hdim : Module.finrank ℝ (ℝ ∙ u.val)ᗮ = n - 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u.val)
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hu0] at h; omega
  let e : (ℝ ∙ u.val)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ u.val)ᗮ).reindex (finCongr hdim)).repr
  let g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y ↦ Real.exp (-‖y‖ ^ 2 / 2)
  calc ∫ w : (ℝ ∙ u.val)ᗮ, Real.exp (-‖w‖ ^ 2 / 2)
      = ∫ w : (ℝ ∙ u.val)ᗮ, g (e w) := by
        congr 1; ext w; simp [g, e.norm_map]
    _ = ∫ y : EuclideanSpace ℝ (Fin (n - 1)), g y :=
        e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g

private lemma integral_exp_neg_half_sq_euclidean_pos (m : ℕ) :
    0 < ∫ w : EuclideanSpace ℝ (Fin m), Real.exp (-‖w‖ ^ 2 / 2) := by
  rw [← (PiLp.volume_preserving_toLp (Fin m)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-‖w‖ ^ 2 / 2))]
  have hprod :
      ((fun w : EuclideanSpace ℝ (Fin m) ↦ Real.exp (-‖w‖ ^ 2 / 2)) ∘
          ⇑(MeasurableEquiv.toLp 2 (Fin m → ℝ))) =
        fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2) := by
    ext x; rw [Function.comp_apply, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
    simp only [MeasurableEquiv.coe_toLp, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 1; ring
  rw [show (fun x : Fin m → ℝ ↦ Real.exp (-‖WithLp.toLp 2 x‖ ^ 2 / 2)) =
      fun x : Fin m → ℝ ↦ ∏ i : Fin m, Real.exp (-(1 / 2 : ℝ) * (x i) ^ 2) from hprod,
    integral_fintype_prod_volume_eq_pow (fun r : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * r ^ 2)),
    integral_gaussian]
  positivity

private noncomputable def gaussianCosKernel (a : ℝ) : ℝ :=
  ∫ s : ℝ, |s| * Real.exp (-(s - a) ^ 2 / 2)

private lemma integrable_abs_add_mul_exp_neg_half_sq (a : ℝ) :
    Integrable (fun r : ℝ ↦ |r + a| * Real.exp (-r ^ 2 / 2)) := by
  have hbd : Integrable (fun r : ℝ ↦ (|r| + |a|) * Real.exp (-r ^ 2 / 2)) := by
    have h1 : Integrable (fun r : ℝ ↦ |r| * Real.exp (-r ^ 2 / 2)) := by
      refine (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.congr
        (ae_of_all _ fun r ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]; ring_nf
    have h2 : Integrable (fun r : ℝ ↦ |a| * Real.exp (-r ^ 2 / 2)) := by
      simpa [neg_mul, div_eq_inv_mul] using
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul |a|
    exact (h1.add h2).congr (ae_of_all _ fun r ↦ by dsimp; ring)
  refine hbd.mono' (by fun_prop) (ae_of_all _ fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_add_le r a) (Real.exp_pos _).le

private lemma integral_Ioi_mul_exp_neg_half_sq (b : ℝ) :
    ∫ r in Ioi b, r * Real.exp (-r ^ 2 / 2) = Real.exp (-b ^ 2 / 2) := by
  have h1 : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2)) (Ioi b) := by
    simpa [neg_mul, div_eq_inv_mul] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have hderiv : ∀ r ∈ Ici b,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2)) (r * Real.exp (-r ^ 2 / 2)) r := by
    intro r _
    have hinner : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-r) r := by
      convert (((hasDerivAt_pow 2 r).neg).div_const 2) using 1; ring
    convert hinner.exp.neg using 1; ring
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num))
    simpa [neg_zero, neg_mul, div_eq_inv_mul] using hlim.neg
  simpa [sub_neg_eq_add] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv h1 htend

private lemma gaussianCosKernel_eq (a : ℝ) :
    gaussianCosKernel a =
      2 * Real.exp (-a ^ 2 / 2) + 2 * a * ∫ r in (0 : ℝ)..a, Real.exp (-r ^ 2 / 2) := by
  have hshift : gaussianCosKernel a = ∫ r : ℝ, |r + a| * Real.exp (-r ^ 2 / 2) := by
    rw [gaussianCosKernel, ← integral_add_right_eq_self _ a]
    congr 1; ext r; simp only [add_sub_cancel_right]
  rw [hshift]
  have hint := integrable_abs_add_mul_exp_neg_half_sq a
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := -a) hint.integrableOn hint.integrableOn]
  have h1 (b : ℝ) : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r ^ 2 / 2)) (Ioi b) := by
    simpa [neg_mul, div_eq_inv_mul] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
  have h2 (b : ℝ) : IntegrableOn (fun r : ℝ ↦ a * Real.exp (-r ^ 2 / 2)) (Ioi b) := by
    simpa [neg_mul, div_eq_inv_mul] using
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul a).integrableOn
  have hIoi :
      (∫ r in Ioi (-a), |r + a| * Real.exp (-r ^ 2 / 2)) =
        Real.exp (-a ^ 2 / 2) + a * ∫ r in Ioi (-a), Real.exp (-r ^ 2 / 2) := by
    have hcongr :
        (∫ r in Ioi (-a), |r + a| * Real.exp (-r ^ 2 / 2)) =
          ∫ r in Ioi (-a), (r * Real.exp (-r ^ 2 / 2) + a * Real.exp (-r ^ 2 / 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [mem_Ioi] at hr; rw [abs_of_pos (by linarith), add_mul]
    rw [hcongr, integral_add (h1 _) (h2 _), integral_const_mul,
      integral_Ioi_mul_exp_neg_half_sq (-a), neg_sq]
  have hIic :
      (∫ r in Iic (-a), |r + a| * Real.exp (-r ^ 2 / 2)) =
        Real.exp (-a ^ 2 / 2) - a * ∫ r in Ioi a, Real.exp (-r ^ 2 / 2) := by
    have hcongr :
        (∫ r in Iic (-a), |r + a| * Real.exp (-r ^ 2 / 2)) =
          ∫ r in Iic (-a), (-r - a) * Real.exp (-r ^ 2 / 2) :=
      setIntegral_congr_fun measurableSet_Iic fun r hr ↦ by
        rw [mem_Iic] at hr; rw [abs_of_nonpos (by linarith)]; ring
    have hpre : ((fun r : ℝ ↦ -r) ⁻¹' Iic (-a)) = Ici a := by ext u; simp
    have hneg_set :
        (∫ r in Iic (-a), (-r - a) * Real.exp (-r ^ 2 / 2)) =
          ∫ u in Ici a, (u - a) * Real.exp (-u ^ 2 / 2) := by
      rw [← hpre]
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding
        (fun r : ℝ ↦ (-r - a) * Real.exp (-r ^ 2 / 2)) (Iic (-a))
      simpa [neg_neg, neg_sq] using hmp.symm
    have hcongr2 :
        (∫ u in Ioi a, (u - a) * Real.exp (-u ^ 2 / 2)) =
          ∫ u in Ioi a, (u * Real.exp (-u ^ 2 / 2) - a * Real.exp (-u ^ 2 / 2)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [hcongr, hneg_set, integral_Ici_eq_integral_Ioi, hcongr2, integral_sub (h1 a) (h2 a),
      integral_const_mul, integral_Ioi_mul_exp_neg_half_sq a]
  have hphi_int : Integrable (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2)) := by
    simpa [neg_mul, div_eq_inv_mul] using
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have hIio (b : ℝ) :
      (∫ r in Ioi (-b), Real.exp (-r ^ 2 / 2)) = ∫ u in Iio b, Real.exp (-u ^ 2 / 2) := by
    have hpre : ((fun r : ℝ ↦ -r) ⁻¹' Ioi (-b)) = Iio b := by ext u; simp
    rw [← hpre]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2)) (Ioi (-b))
    simpa [neg_sq] using hmp.symm
  have hIio_0 :
      (∫ u in Iio (0 : ℝ), Real.exp (-u ^ 2 / 2)) = ∫ r in Ici (0 : ℝ), Real.exp (-r ^ 2 / 2) := by
    have h := hIio 0; rw [neg_zero, ← integral_Ici_eq_integral_Ioi] at h; exact h.symm
  have htot_0 :
      (∫ u : ℝ, Real.exp (-u ^ 2 / 2)) = 2 * ∫ r in Ici (0 : ℝ), Real.exp (-r ^ 2 / 2) := by
    rw [← intervalIntegral.integral_Iio_add_Ici (b := (0 : ℝ))
      hphi_int.integrableOn hphi_int.integrableOn, hIio_0, two_mul]
  have htot_a :
      (∫ u in Iio a, Real.exp (-u ^ 2 / 2)) =
        (∫ u : ℝ, Real.exp (-u ^ 2 / 2)) - ∫ u in Ici a, Real.exp (-u ^ 2 / 2) := by
    have h := intervalIntegral.integral_Iio_add_Ici (b := a)
      hphi_int.integrableOn hphi_int.integrableOn
    linarith
  have hIoi_a :
      (∫ r in Ioi a, Real.exp (-r ^ 2 / 2)) = ∫ r in Ici a, Real.exp (-r ^ 2 / 2) :=
    integral_Ici_eq_integral_Ioi.symm
  have hdiff_Ioi :
      (∫ r in Ioi (-a), Real.exp (-r ^ 2 / 2)) - (∫ r in Ioi a, Real.exp (-r ^ 2 / 2)) =
        2 * ∫ r in (0 : ℝ)..a, Real.exp (-r ^ 2 / 2) := by
    have hsub := intervalIntegral.integral_Ici_sub_Ici' (a := (0 : ℝ)) (b := a)
      hphi_int.integrableOn hphi_int.integrableOn
    rw [hIio a, htot_a, htot_0, hIoi_a]; linarith
  rw [hIic, hIoi]
  linear_combination a * hdiff_Ioi

private lemma hasDerivAt_gaussianCosKernel (a : ℝ) :
    HasDerivAt gaussianCosKernel (2 * ∫ r in (0 : ℝ)..a, Real.exp (-r ^ 2 / 2)) a := by
  have heq : gaussianCosKernel =
      fun x : ℝ ↦ 2 * Real.exp (-x ^ 2 / 2) + 2 * x * ∫ r in (0 : ℝ)..x, Real.exp (-r ^ 2 / 2) :=
    funext gaussianCosKernel_eq
  rw [heq]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp (-x ^ 2 / 2))
      (-2 * a * Real.exp (-a ^ 2 / 2)) a := by
    have hinner : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-a) a := by
      convert (((hasDerivAt_pow 2 a).neg).div_const 2) using 1; ring
    convert hinner.exp.const_mul 2 using 1; ring
  have hint_deriv :
      HasDerivAt (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, Real.exp (-r ^ 2 / 2))
        (Real.exp (-a ^ 2 / 2)) a := by
    have hcont : Continuous (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2)) := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 a)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have h2 :
      HasDerivAt (fun x : ℝ ↦ 2 * x * ∫ r in (0 : ℝ)..x, Real.exp (-r ^ 2 / 2))
        (2 * (∫ r in (0 : ℝ)..a, Real.exp (-r ^ 2 / 2)) + 2 * a * Real.exp (-a ^ 2 / 2)) a := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 a := by
      simpa using (hasDerivAt_id' a).const_mul 2
    convert hlin.mul hint_deriv using 1
  convert h1.add h2 using 1; ring

private lemma gaussian_slice_eq {n : ℕ}
    {μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ u, |⟪v.val, u.val⟫| ∂μ = ∫ u, |⟪v.val, u.val⟫| ∂ν)
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        gaussianCosKernel (t * ⟪v, u.val⟫) ∂μ =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        gaussianCosKernel (t * ⟪v, u.val⟫) ∂ν := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty S := ⟨fun u ↦ by
      have h := mem_sphere_zero_iff_norm.mp u.property
      simp [Subsingleton.elim u.val 0] at h⟩
    rw [integral_of_isEmpty, integral_of_isEmpty]
  let y₀ : E := t • v
  have hint_prod (ρ : Measure S) [IsFiniteMeasure ρ] :
      Integrable (Function.uncurry fun (x : E) (u : S) ↦ |⟪x, u.val⟫| * Real.exp (-‖x -
          y₀‖ ^ 2 / 2))
        (volume.prod ρ) := by
    let g₀ : E → ℝ := fun x ↦ (1 + ‖y₀‖ + ‖x - y₀‖ ^ 2) * Real.exp (-‖x - y₀‖ ^ 2 / 2)
    have hg₀ : Integrable g₀ volume := by
      rw [← (measurePreserving_add_right (volume : Measure E) y₀).integrable_comp_emb
        (Homeomorph.addRight y₀).measurableEmbedding]
      have hcomp : g₀ ∘ (fun z : E ↦ z + y₀) =
          fun z : E ↦ (1 + ‖y₀‖) * Real.exp (-‖z‖ ^ 2 / 2) +
            ‖z‖ ^ 2 * Real.exp (-‖z‖ ^ 2 / 2) := by
        ext z; simp only [Function.comp_apply, g₀, add_sub_cancel_right]; ring
      rw [hcomp]
      exact (integrable_exp_neg_half_sq_euclidean.const_mul (1 + ‖y₀‖)).add
        integrable_norm_sq_mul_exp_neg_half_sq_euclidean
    refine (hg₀.comp_fst ρ).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_abs,
      abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hcs : |⟪p.1, p.2.val⟫| ≤ ‖p.1 - y₀‖ + ‖y₀‖ := by
      calc |⟪p.1, p.2.val⟫| ≤ ‖p.1‖ * ‖p.2.val‖ := abs_real_inner_le_norm _ _
        _ = ‖p.1‖ := by rw [norm_eq_of_mem_sphere p.2, mul_one]
        _ = ‖(p.1 - y₀) + y₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖p.1 - y₀‖ + ‖y₀‖ := norm_add_le _ _
    have hsq : ‖p.1 - y₀‖ ≤ 1 + ‖p.1 - y₀‖ ^ 2 := by nlinarith [norm_nonneg (p.1 - y₀)]
    change |⟪p.1, p.2.val⟫| ≤ (1 + ‖y₀‖ + ‖p.1 - y₀‖ ^ 2)
    linarith
  have heq_x (x : E) :
      (∫ u : S, |⟪x, u.val⟫| * Real.exp (-‖x - y₀‖ ^ 2 / 2) ∂μ) =
        ∫ u : S, |⟪x, u.val⟫| * Real.exp (-‖x - y₀‖ ^ 2 / 2) ∂ν := by
    rw [integral_mul_const, integral_mul_const, sphere_abs_inner_eq_of_all_vec heq x]
  have hfubini := calc
    ∫ u : S, (∫ x : E, |⟪x, u.val⟫| * Real.exp (-‖x - y₀‖ ^ 2 / 2)) ∂μ
        = ∫ x : E, (∫ u : S, |⟪x, u.val⟫| * Real.exp (-‖x - y₀‖ ^ 2 / 2) ∂μ) :=
          (integral_integral_swap (hint_prod μ)).symm
    _ = ∫ x : E, (∫ u : S, |⟪x, u.val⟫| * Real.exp (-‖x - y₀‖ ^ 2 / 2) ∂ν) :=
          integral_congr_ae (ae_of_all _ heq_x)
    _ = ∫ u : S, (∫ x : E, |⟪x, u.val⟫| * Real.exp (-‖x - y₀‖ ^ 2 / 2)) ∂ν :=
          integral_integral_swap (hint_prod ν)
  let C : ℝ := ∫ w : EuclideanSpace ℝ (Fin (n - 1)), Real.exp (-‖w‖ ^ 2 / 2)
  have hC_pos : 0 < C := integral_exp_neg_half_sq_euclidean_pos (n - 1)
  have hinner_eval (u : S) :
      (∫ x : E, |⟪x, u.val⟫| * Real.exp (-‖x - y₀‖ ^ 2 / 2)) =
        C * gaussianCosKernel (t * ⟪v, u.val⟫) := by
    have hshift :
        (∫ x : E, |⟪x, u.val⟫| * Real.exp (-‖x - y₀‖ ^ 2 / 2)) =
          ∫ z : E, |⟪z + y₀, u.val⟫| * Real.exp (-‖z‖ ^ 2 / 2) := by
      rw [← integral_add_right_eq_self _ y₀]
      congr 1; ext z; simp only [add_sub_cancel_right]
    rw [hshift]
    have hu : ‖u.val‖ = 1 := norm_eq_of_mem_sphere u
    let eu := TauCeti.orthogonalLineEquiv u.val hu
    have hmp := TauCeti.measurePreserving_orthogonalLineEquiv u.val hu
    rw [← hmp.integral_comp eu.toHomeomorph.measurableEmbedding
      (fun z : E ↦ |⟪z + y₀, u.val⟫| * Real.exp (-‖z‖ ^ 2 / 2))]
    have heu_val (p : (ℝ ∙ u.val)ᗮ × ℝ) :
        |⟪eu p + y₀, u.val⟫| * Real.exp (-‖eu p‖ ^ 2 / 2) =
          Real.exp (-‖p.1‖ ^ 2 / 2) *
            (|p.2 + t * ⟪v, u.val⟫| * Real.exp (-p.2 ^ 2 / 2)) := by
      have heu_eq : eu p = (p.1 : E) + p.2 • u.val :=
          TauCeti.orthogonalLineEquiv_apply u.val hu p.1 p.2
      have hdot : ⟪eu p + y₀, u.val⟫ = p.2 + t * ⟪v, u.val⟫ := by
        rw [heu_eq, inner_add_left, real_inner_comm u.val ((p.1 : E) + p.2 • u.val),
          TauCeti.inner_add_smul u.val hu p.1 p.2]
        dsimp only [y₀]; rw [real_inner_smul_left]
      have hnorm_sq : ‖eu p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
        rw [heu_eq, TauCeti.norm_add_smul_sq u.val hu p.1 p.2]
      rw [hdot, hnorm_sq,
        show -(‖p.1‖ ^ 2 + p.2 ^ 2) / 2 = -‖p.1‖ ^ 2 / 2 + -p.2 ^ 2 / 2 by ring, Real.exp_add]
      ring
    have heu_fn :
        (fun p : (ℝ ∙ u.val)ᗮ × ℝ ↦ |⟪eu p + y₀, u.val⟫| * Real.exp (-‖eu p‖ ^ 2 / 2)) =
          fun p ↦ Real.exp (-‖p.1‖ ^ 2 / 2) *
            (|p.2 + t * ⟪v, u.val⟫| * Real.exp (-p.2 ^ 2 / 2)) := funext heu_val
    rw [heu_fn, integral_prod_mul (f := fun w : (ℝ ∙ u.val)ᗮ ↦ Real.exp (-‖w‖ ^ 2 / 2))
        (g := fun r : ℝ ↦ |r + t * ⟪v, u.val⟫| * Real.exp (-r ^ 2 / 2)),
      integral_exp_neg_half_sq_orth_eq u]
    congr 1
    rw [gaussianCosKernel, ← integral_sub_right_eq_self _ (t * ⟪v, u.val⟫)]
    congr 1; ext r; rw [sub_add_cancel]
  rw [integral_congr_ae (ae_of_all _ hinner_eval), integral_congr_ae (ae_of_all _ hinner_eval),
    integral_const_mul, integral_const_mul] at hfubini
  exact mul_left_cancel₀ hC_pos.ne' hfubini

private lemma gaussian_exp_eq {n : ℕ}
    {μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ u, |⟪v.val, u.val⟫| ∂μ = ∫ u, |⟪v.val, u.val⟫| ∂ν)
    (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) (hc : 0 ≤ c) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪v, u.val⟫ ^ 2 * Real.exp (-c * ⟪v, u.val⟫ ^ 2) ∂μ =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪v, u.val⟫ ^ 2 * Real.exp (-c * ⟪v, u.val⟫ ^ 2) ∂ν := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have hCompactS : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let F₁ : ℝ → S → ℝ := fun t u ↦ gaussianCosKernel (t * ⟪v, u.val⟫)
  let F₁' : ℝ → S → ℝ :=
    fun t u ↦ ⟪v, u.val⟫ * (2 * ∫ r in (0 : ℝ)..(t * ⟪v, u.val⟫), Real.exp (-r ^ 2 / 2))
  let F₂' : ℝ → S → ℝ :=
    fun t u ↦ ⟪v, u.val⟫ ^ 2 * (2 * Real.exp (-(t * ⟪v, u.val⟫) ^ 2 / 2))
  have hg_cont : Continuous gaussianCosKernel :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_gaussianCosKernel a).continuousAt
  have hcont_int_exp : Continuous fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, Real.exp (-r ^ 2 / 2) := by
    have h0 : Continuous (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2)) := by fun_prop
    exact continuous_iff_continuousAt.mpr fun a ↦
      (intervalIntegral.integral_hasDerivAt_right (h0.intervalIntegrable 0 a)
        (h0.stronglyMeasurableAtFilter _ _) h0.continuousAt).continuousAt
  have hint_cont (f : S → ℝ) (hf : Continuous f) (ρ : Measure S) [IsFiniteMeasure ρ] :
      Integrable f ρ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_F₁' (t : ℝ) : Continuous (F₁' t) :=
    (continuous_const.inner continuous_subtypeVal).mul
      (continuous_const.mul (hcont_int_exp.comp (continuous_const.mul
        (continuous_const.inner continuous_subtypeVal))))
  have hF₁'_eq (t₀ : ℝ) :
      ∫ u : S, F₁' t₀ u ∂μ = ∫ u : S, F₁' t₀ u ∂ν := by
    have hderiv (ρ : Measure S) [IsFiniteMeasure ρ] :
        HasDerivAt (fun t ↦ ∫ u : S, F₁ t u ∂ρ) (∫ u : S, F₁' t₀ u ∂ρ) t₀ := by
      let B₁ : ℝ := ‖v‖ * (2 * ((|t₀| + 1) * ‖v‖))
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t₀ 1)
        (Metric.ball_mem_nhds t₀ one_pos)
        (Eventually.of_forall fun t ↦ (hint_cont (F₁ t) (by fun_prop) ρ).1)
        (hint_cont (F₁ t₀) (by fun_prop) ρ) (hint_cont (F₁' t₀) (hcont_F₁' t₀) ρ).1
        (ae_of_all _ fun u t ht ↦ ?_) (integrable_const B₁) (ae_of_all _ fun u t _ ↦ ?_)).2
      · have hdot : |⟪v, u.val⟫| ≤ ‖v‖ := by
          simpa [norm_eq_of_mem_sphere u] using abs_real_inner_le_norm v u.val
        have ht_abs : |t| ≤ |t₀| + 1 := by
          rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
        have hint_bd :
            |∫ r in (0 : ℝ)..(t * ⟪v, u.val⟫), Real.exp (-r ^ 2 / 2)| ≤ |t * ⟪v, u.val⟫| := by
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
            (a := (0 : ℝ)) (b := t * ⟪v, u.val⟫) (f := fun r : ℝ ↦ Real.exp (-r ^ 2 / 2))
            fun r _ ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
              nlinarith [sq_nonneg r]
          simpa [Real.norm_eq_abs, sub_zero, one_mul] using hle
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc |⟪v, u.val⟫| * (2 * |∫ r in (0 : ℝ)..(t * ⟪v, u.val⟫), Real.exp (-r ^ 2 / 2)|)
            ≤ ‖v‖ * (2 * |t * ⟪v, u.val⟫|) := by gcongr
          _ = ‖v‖ * (2 * (|t| * |⟪v, u.val⟫|)) := by rw [abs_mul]
          _ ≤ ‖v‖ * (2 * ((|t₀| + 1) * ‖v‖)) := by gcongr
      · have hlin : HasDerivAt (fun x : ℝ ↦ x * ⟪v, u.val⟫) ⟪v, u.val⟫ t := by
          simpa using (hasDerivAt_id' t).mul_const ⟪v, u.val⟫
        refine ((hasDerivAt_gaussianCosKernel (t * ⟪v, u.val⟫)).comp t hlin).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
        dsimp only [F₁']; ring
    have hfun : (fun t ↦ ∫ u : S, F₁ t u ∂μ) = (fun t ↦ ∫ u : S, F₁ t u ∂ν) :=
      funext fun t ↦ gaussian_slice_eq heq v t
    have hμd := hderiv μ; rw [hfun] at hμd; exact hμd.unique (hderiv ν)
  have hF₂'_eq (t₀ : ℝ) :
      ∫ u : S, F₂' t₀ u ∂μ = ∫ u : S, F₂' t₀ u ∂ν := by
    have hderiv (ρ : Measure S) [IsFiniteMeasure ρ] :
        HasDerivAt (fun t ↦ ∫ u : S, F₁' t u ∂ρ) (∫ u : S, F₂' t₀ u ∂ρ) t₀ := by
      let B₂ : ℝ := ‖v‖ ^ 2 * 2
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball t₀ 1)
        (Metric.ball_mem_nhds t₀ one_pos)
        (Eventually.of_forall fun t ↦ (hint_cont (F₁' t) (hcont_F₁' t) ρ).1)
        (hint_cont (F₁' t₀) (hcont_F₁' t₀) ρ) (hint_cont (F₂' t₀) (by fun_prop) ρ).1
        (ae_of_all _ fun u t _ ↦ ?_) (integrable_const B₂) (ae_of_all _ fun u t _ ↦ ?_)).2
      · have hsq : ⟪v, u.val⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
          have hdot : |⟪v, u.val⟫| ≤ ‖v‖ := by
            simpa [norm_eq_of_mem_sphere u] using abs_real_inner_le_norm v u.val
          rw [← sq_abs ⟪v, u.val⟫]
          exact pow_le_pow_left₀ (abs_nonneg _) hdot 2
        have hexp : Real.exp (-(t * ⟪v, u.val⟫) ^ 2 / 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (t * ⟪v, u.val⟫)]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (Real.exp_pos _)]
        calc ⟪v, u.val⟫ ^ 2 * (2 * Real.exp (-(t * ⟪v, u.val⟫) ^ 2 / 2))
            ≤ ‖v‖ ^ 2 * (2 * 1) := by gcongr
          _ = B₂ := by ring
      · have h0 : Continuous (fun r : ℝ ↦ Real.exp (-r ^ 2 / 2)) := by fun_prop
        have hlin : HasDerivAt (fun x : ℝ ↦ x * ⟪v, u.val⟫) ⟪v, u.val⟫ t := by
          simpa using (hasDerivAt_id' t).mul_const ⟪v, u.val⟫
        have hint_d :
            HasDerivAt (fun x : ℝ ↦ ∫ r in (0 : ℝ)..x, Real.exp (-r ^ 2 / 2))
              (Real.exp (-(t * ⟪v, u.val⟫) ^ 2 / 2)) (t * ⟪v, u.val⟫) :=
          intervalIntegral.integral_hasDerivAt_right (h0.intervalIntegrable 0 _)
            (h0.stronglyMeasurableAtFilter _ _) h0.continuousAt
        have hfull := ((hint_d.comp t hlin).const_mul 2).const_mul ⟪v, u.val⟫
        exact (hfull.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by dsimp only [F₂']; ring)
    have hfun : (fun t ↦ ∫ u : S, F₁' t u ∂μ) = (fun t ↦ ∫ u : S, F₁' t u ∂ν) :=
      funext hF₁'_eq
    have hμd := hderiv μ; rw [hfun] at hμd; exact hμd.unique (hderiv ν)
  have hspec := hF₂'_eq (Real.sqrt (2 * c))
  have hsq (u : S) : -(Real.sqrt (2 * c) * ⟪v, u.val⟫) ^ 2 / 2 = -c * ⟪v, u.val⟫ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hF₂'_simp (ρ : Measure S) :
      (∫ u : S, F₂' (Real.sqrt (2 * c)) u ∂ρ) =
        2 * ∫ u : S, ⟪v, u.val⟫ ^ 2 * Real.exp (-c * ⟪v, u.val⟫ ^ 2) ∂ρ := by
    rw [← integral_const_mul]
    congr 1; ext u; dsimp only [F₂']; rw [hsq u]; ring
  rw [hF₂'_simp μ, hF₂'_simp ν] at hspec
  exact mul_left_cancel₀ two_ne_zero hspec

private lemma continuous_integral_continuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] :
    Continuous fun f : C(X, ℝ) ↦ ∫ x : X, f x ∂ρ := by
  rw [continuous_iff_continuousAt]; intro f; rw [Metric.continuousAt_iff]; intro ε hε
  let M : ℝ := ρ.real Set.univ + 1
  have hM : 0 < M := by have := measureReal_nonneg (μ := ρ) (s := Set.univ); positivity
  have hint (h : C(X, ℝ)) : Integrable h ρ :=
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨ε / M, div_pos hε hM, fun {g} hg ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hint g) (hint f)]
  have hle : |∫ x : X, (g x - f x) ∂ρ| ≤ ρ.real Set.univ * dist g f := by
    calc |∫ x : X, (g x - f x) ∂ρ|
        = ‖∫ x : X, (g x - f x) ∂ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : X, ‖g x - f x‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X, dist g f ∂ρ :=
          integral_mono ((hint g).sub (hint f)).norm (integrable_const _) fun x ↦ by
            simpa [Real.norm_eq_abs, Real.dist_eq] using
              ContinuousMap.dist_apply_le_dist (f := g) (g := f) x
      _ = ρ.real Set.univ * dist g f := by rw [integral_const, smul_eq_mul]
  calc |∫ x : X, (g x - f x) ∂ρ| ≤ ρ.real Set.univ * dist g f := hle
    _ ≤ ρ.real Set.univ * (ε / M) := mul_le_mul_of_nonneg_left hg.le measureReal_nonneg
    _ < M * (ε / M) := by gcongr; linarith [measureReal_nonneg (μ := ρ) (s := Set.univ)]
    _ = ε := mul_div_cancel₀ ε hM.ne'

private def spanSubalgebra {X : Type*} [TopologicalSpace X] {ι : Type*} [AddZeroClass ι]
    (g : ι → C(X, ℝ)) (hg0 : g 0 = 1) (hg_add : ∀ a b, g a * g b = g (a + b)) :
    Subalgebra ℝ C(X, ℝ) where
  carrier := (Submodule.span ℝ (Set.range g) : Set C(X, ℝ))
  add_mem' ha hb := (Submodule.span ℝ (Set.range g)).add_mem ha hb
  zero_mem' := (Submodule.span ℝ (Set.range g)).zero_mem
  one_mem' := Submodule.subset_span ⟨0, hg0⟩
  mul_mem' {f₁ f₂} hf₁ hf₂ := by
    refine Submodule.span_induction (p := fun f _ ↦ f * f₂ ∈ Submodule.span ℝ (Set.range g))
      (fun _ hx ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [add_mul]; exact (Submodule.span ℝ _).add_mem ha hb)
      (fun r _ _ ha ↦ by rw [smul_mul_assoc]; exact (Submodule.span ℝ _).smul_mem r ha) hf₁
    rcases hx with ⟨a, rfl⟩
    refine Submodule.span_induction (p := fun f _ ↦ g a * f ∈ Submodule.span ℝ (Set.range g))
      (fun _ hy ↦ by rcases hy with ⟨b, rfl⟩; rw [hg_add]; exact Submodule.subset_span ⟨a + b, rfl⟩)
      (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact (Submodule.span ℝ _).add_mem ha hb)
      (fun r _ _ ha ↦ by rw [mul_smul_comm]; exact (Submodule.span ℝ _).smul_mem r ha) hf₂
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Submodule.span ℝ (Set.range g)).smul_mem r (Submodule.subset_span ⟨0, hg0⟩)

private lemma integral_inner_pow_even_eq {n : ℕ}
    {μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ u, |⟪v.val, u.val⟫| ∂μ = ∫ u, |⟪v.val, u.val⟫| ∂ν)
    (v : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪v, u.val⟫ ^ (2 * m) ∂μ =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪v, u.val⟫ ^ (2 * m) ∂ν := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  rcases m with _ | k
  · simp only [mul_zero, pow_zero, integral_const, smul_eq_mul, mul_one]
    exact measureReal_univ_eq_of_forall_integral_abs_inner_eq heq
  suffices hunit : ∀ w : E, ‖w‖ ≤ 1 →
      ∫ u : S, ⟪w, u.val⟫ ^ (2 * (k + 1)) ∂μ = ∫ u : S, ⟪w, u.val⟫ ^ (2 * (k + 1)) ∂ν by
    by_cases hv : v = 0
    · subst hv; simp
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : E := ‖v‖⁻¹ • v
    have hw : ‖w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hv_pos.ne']
    have hpow (u : S) :
        ⟪v, u.val⟫ ^ (2 * (k + 1)) = ‖v‖ ^ (2 * (k + 1)) * ⟪w, u.val⟫ ^ (2 * (k + 1)) := by
      conv_lhs => rw [hv_eq, real_inner_smul_left, mul_pow]
    have hpow_int (ρ : Measure S) :
        ∫ u : S, ⟪v, u.val⟫ ^ (2 * (k + 1)) ∂ρ =
          ‖v‖ ^ (2 * (k + 1)) * ∫ u : S, ⟪w, u.val⟫ ^ (2 * (k + 1)) ∂ρ := by
      rw [integral_congr_ae (ae_of_all _ hpow), integral_const_mul]
    rw [hpow_int μ, hpow_int ν, hunit w hw]
  intro w hw
  let K₀ := Set.Icc (0 : ℝ) 1
  have hCompactK₀ : CompactSpace K₀ := isCompact_iff_compactSpace.mp isCompact_Icc
  have hCompactS : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let expMap (c : ℝ≥0) : C(K₀, ℝ) := ⟨fun x ↦ Real.exp (-(c : ℝ) * x.val), by fun_prop⟩
  let A : Subalgebra ℝ C(K₀, ℝ) := spanSubalgebra expMap (by ext x; simp [expMap]) fun c₁ c₂ ↦ by
    ext x
    simp only [mul_apply, expMap, ContinuousMap.coe_mk, NNReal.coe_add,
      ← Real.exp_add]
    congr 1; ring
  have hsep : A.SeparatesPoints := fun x y hxy ↦
    ⟨(expMap 1 : K₀ → ℝ), ⟨expMap 1,
      show expMap 1 ∈ A from Submodule.subset_span ⟨1, rfl⟩, rfl⟩, fun h ↦ hxy <| Subtype.ext <| by
        simpa [expMap] using h⟩
  have hdense : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hsq_mem (u : S) : ⟪w, u.val⟫ ^ 2 ∈ K₀ := by
    refine ⟨sq_nonneg _, ?_⟩
    have hcs : |⟪w, u.val⟫| ≤ 1 := by
      calc |⟪w, u.val⟫| ≤ ‖w‖ * ‖u.val‖ := abs_real_inner_le_norm w u.val
        _ ≤ 1 * 1 := mul_le_mul hw (norm_eq_of_mem_sphere u).le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    rw [← sq_abs ⟪w, u.val⟫]; nlinarith [abs_nonneg ⟪w, u.val⟫]
  let liftFn (f : C(K₀, ℝ)) : C(S, ℝ) :=
    ⟨fun u ↦ ⟪w, u.val⟫ ^ 2 * f ⟨⟪w, u.val⟫ ^ 2, hsq_mem u⟩,
      ((continuous_const.inner continuous_subtypeVal).pow 2).mul
        (f.continuous.comp (((continuous_const.inner continuous_subtypeVal).pow 2).subtype_mk _))⟩
  have hcont_lift : Continuous liftFn := by
    rw [continuous_iff_continuousAt]; intro f; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε, hε, fun {g} hg ↦ lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).2
      fun u ↦ ?_) hg⟩
    rw [Real.dist_eq]; dsimp only [liftFn, ContinuousMap.coe_mk]
    rw [← mul_sub, abs_mul, abs_sq]
    have h2 : |g ⟨⟪w, u.val⟫ ^ 2, hsq_mem u⟩ - f ⟨⟪w, u.val⟫ ^ 2, hsq_mem u⟩| ≤ dist g f := by
      simpa [Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := g) (g := f) ⟨⟪w, u.val⟫ ^ 2, hsq_mem u⟩
    simpa using mul_le_mul (hsq_mem u).2 h2 (abs_nonneg _) zero_le_one
  have hint_fn (ρ : Measure S) [IsFiniteMeasure ρ] (f : C(K₀, ℝ)) : Integrable (liftFn f) ρ :=
    (liftFn f).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA_eq : ∀ f ∈ A, ∫ u : S, liftFn f u ∂μ = ∫ u : S, liftFn f u ∂ν := by
    intro f hf; change f ∈ Submodule.span ℝ (Set.range expMap) at hf
    refine Submodule.span_induction
      (p := fun f _ ↦ ∫ u : S, liftFn f u ∂μ = ∫ u : S, liftFn f u ∂ν)
      (fun _ hx ↦ by
        rcases hx with ⟨c, rfl⟩
        simpa [liftFn, expMap] using gaussian_exp_eq heq w (c : ℝ) c.val_nonneg)
      (by
        rw [show (fun u ↦ liftFn 0 u) = fun _ ↦ (0 : ℝ) from funext fun u ↦ by simp [liftFn],
          integral_zero, integral_zero])
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by
        rw [show (fun u ↦ liftFn (f₁ + f₂) u) = fun u ↦ liftFn f₁ u + liftFn f₂ u from
            funext fun u ↦ by simp [liftFn, mul_add],
          integral_add (hint_fn μ f₁) (hint_fn μ f₂),
          integral_add (hint_fn ν f₁) (hint_fn ν f₂), h₁, h₂])
      (fun r f₁ _ h₁ ↦ by
        rw [show (fun u ↦ liftFn (r • f₁) u) = fun u ↦ r * liftFn f₁ u from
            funext fun u ↦ by simp [liftFn]; ring,
          integral_const_mul, integral_const_mul, h₁]) hf
  have hall : ∀ f : C(K₀, ℝ), ∫ u : S, liftFn f u ∂μ = ∫ u : S, liftFn f u ∂ν := fun f ↦
    ((isClosed_eq ((continuous_integral_continuousMap μ).comp hcont_lift)
      ((continuous_integral_continuousMap ν).comp hcont_lift)).closure_subset_iff.mpr
      fun g hg ↦ hA_eq g hg) (by simp [← Subalgebra.topologicalClosure_coe, hdense])
  let pk : C(K₀, ℝ) := ⟨fun x ↦ x.val ^ k, by fun_prop⟩
  have hpk := hall pk
  dsimp only [liftFn, pk, ContinuousMap.coe_mk] at hpk
  rw [show (fun u : S ↦ ⟪w, u.val⟫ ^ (2 * (k + 1))) =
      fun u : S ↦ ⟪w, u.val⟫ ^ 2 * (⟪w, u.val⟫ ^ 2) ^ k
    from funext fun u ↦ by ring]
  exact hpk

private lemma integral_inner_pow_odd_eq_zero {n : ℕ}
    {ρ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hρ : Measure.map (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ -u) ρ = ρ)
    (v : EuclideanSpace ℝ (Fin n)) (m : ℕ) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪v, u.val⟫ ^ (2 * m + 1) ∂ρ = 0 := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have h1 : (∫ u : S, ⟪v, u.val⟫ ^ (2 * m + 1) ∂ρ) = ∫ u : S, ⟪v, (-u).val⟫ ^ (2 * m + 1) ∂ρ := by
    conv_lhs => rw [← hρ]
    exact integral_map continuous_neg.aemeasurable
      (((continuous_const.inner continuous_subtypeVal).pow _).aestronglyMeasurable)
  have h2 : (∫ u : S, ⟪v, (-u).val⟫ ^ (2 * m + 1) ∂ρ) = -∫ u : S, ⟪v, u.val⟫ ^ (2 * m + 1) ∂ρ := by
    rw [← integral_neg]; congr 1; ext u
    rw [coe_neg_sphere, inner_neg_right, Odd.neg_pow (⟨m, rfl⟩ : Odd (2 * m + 1))]
  linarith

/-- **Cosine-transform injectivity for even finite Borel measures on `S^{n-1}`**: if two finite
Borel measures `μ, ν` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` are invariant under the
antipodal map `u ↦ -u` and have equal spherical cosine transforms
`∫ u, |⟪v, u⟫| ∂μ = ∫ u, |⟪v, u⟫| ∂ν` for all `v ∈ S^{n-1}`, then `μ = ν`. -/
theorem eq_of_map_neg_eq_of_forall_integral_abs_inner_eq {n : ℕ}
    {μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Measure.map (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ -u) μ = μ)
    (hν : Measure.map (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ -u) ν = ν)
    (heq : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫ u, |⟪v.val, u.val⟫| ∂μ = ∫ u, |⟪v.val, u.val⟫| ∂ν) :
    μ = ν := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty S := ⟨fun u ↦ by
      have h := mem_sphere_zero_iff_norm.mp u.property
      simp [Subsingleton.elim u.val 0] at h⟩
    ext s; simp [Set.eq_empty_of_isEmpty s]
  have hCompactS : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hpow (v : E) (k : ℕ) :
      ∫ u : S, ⟪v, u.val⟫ ^ k ∂μ = ∫ u : S, ⟪v, u.val⟫ ^ k ∂ν := by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact integral_inner_pow_even_eq heq v m
    · rw [integral_inner_pow_odd_eq_zero hμ v m, integral_inner_pow_odd_eq_zero hν v m]
  have hexp (v : E) :
      ∫ u : S, Real.exp ⟪v, u.val⟫ ∂μ = ∫ u : S, Real.exp ⟪v, u.val⟫ ∂ν := by
    have hseries (x : ℝ) : Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hterm_int (ρ : Measure S) [IsFiniteMeasure ρ] (k : ℕ) :
        Integrable (fun u : S ↦ ⟪v, u.val⟫ ^ k / (k.factorial : ℝ)) ρ :=
      (((continuous_const.inner continuous_subtypeVal).pow k).div_const
        _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum_norm (ρ : Measure S) [IsFiniteMeasure ρ] :
        Summable fun k : ℕ ↦ ∫ u : S, ‖⟪v, u.val⟫ ^ k / (k.factorial : ℝ)‖ ∂ρ := by
      refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) ((Real.summable_pow_div_factorial ‖v‖).mul_left (ρ.real Set.univ))
      calc ∫ u : S, ‖⟪v, u.val⟫ ^ k / (k.factorial : ℝ)‖ ∂ρ
          ≤ ∫ _ : S, ‖v‖ ^ k / (k.factorial : ℝ) ∂ρ := by
            refine integral_mono (hterm_int ρ k).norm (integrable_const _) fun u ↦ ?_
            have hdot : |⟪v, u.val⟫| ≤ ‖v‖ := by
              simpa [norm_eq_of_mem_sphere u] using abs_real_inner_le_norm v u.val
            rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdot k)
              (Nat.cast_nonneg _)
        _ = ρ.real Set.univ * (‖v‖ ^ k / (k.factorial : ℝ)) := by
            rw [integral_const, smul_eq_mul]
    have hswap_exp (ρ : Measure S) [IsFiniteMeasure ρ] :
        (∫ u : S, Real.exp ⟪v, u.val⟫ ∂ρ) =
          ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ∫ u : S, ⟪v, u.val⟫ ^ k ∂ρ := by
      simp_rw [hseries, ← integral_tsum_of_summable_integral_norm (hterm_int ρ) (hsum_norm ρ),
        div_eq_inv_mul, integral_const_mul]
    rw [hswap_exp μ, hswap_exp ν]
    congr 1; funext k; rw [hpow v k]
  let expSphere (v : E) : C(S, ℝ) := ⟨fun u ↦ Real.exp ⟪v, u.val⟫, by fun_prop⟩
  let B : Subalgebra ℝ C(S, ℝ) := spanSubalgebra expSphere (by ext u; simp [expSphere])
    fun v₁ v₂ ↦ by
      ext u; simp [expSphere, inner_add_left, Real.exp_add]
  have hsep : B.SeparatesPoints := by
    intro x y hxy
    refine ⟨(expSphere (x.val - y.val) : S → ℝ), ⟨expSphere (x.val - y.val),
      show expSphere (x.val - y.val) ∈ B from Submodule.subset_span ⟨x.val - y.val, rfl⟩, rfl⟩,
      fun h ↦ hxy ?_⟩
    simp only [expSphere, ContinuousMap.coe_mk, Real.exp_eq_exp] at h
    have hzero : ⟪x.val - y.val, x.val - y.val⟫ = 0 := by rw [inner_sub_right, h, sub_self]
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hzero))
  have hdense : B.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep
  have hint_S (ρ : Measure S) [IsFiniteMeasure ρ] (f : C(S, ℝ)) : Integrable f ρ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB_eq : ∀ f ∈ B, ∫ u : S, f u ∂μ = ∫ u : S, f u ∂ν := by
    intro f hf; change f ∈ Submodule.span ℝ (Set.range expSphere) at hf
    refine Submodule.span_induction
      (p := fun f _ ↦ ∫ u : S, f u ∂μ = ∫ u : S, f u ∂ν)
      (fun _ hx ↦ by rcases hx with ⟨v, rfl⟩; exact hexp v)
      (by simp only [FunLike.coe_zero, Pi.zero_apply]; rw [integral_zero, integral_zero])
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by
        simp only [FunLike.coe_add, Pi.add_apply]
        rw [integral_add (hint_S μ f₁) (hint_S μ f₂),
          integral_add (hint_S ν f₁) (hint_S ν f₂), h₁, h₂])
      (fun r f₁ _ h₁ ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [integral_const_mul, integral_const_mul, h₁]) hf
  have hall : ∀ f : C(S, ℝ), ∫ u : S, f u ∂μ = ∫ u : S, f u ∂ν := fun f ↦
    ((isClosed_eq (continuous_integral_continuousMap μ)
      (continuous_integral_continuousMap ν)).closure_subset_iff.mpr fun g hg ↦ hB_eq g hg)
      (by simp [← Subalgebra.topologicalClosure_coe, hdense])
  have hRegMu : μ.Regular := inferInstance
  have hRegNu : ν.Regular := inferInstance
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ hall f.toContinuousMap

end CosineInjectivity

end MeasureTheory
