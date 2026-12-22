module

public import PaperLib.Geometry.Convex.RadialArea
public import Mathlib.Analysis.Calculus.Deriv.Basic

import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet.Compression
import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
import TauCeti.Analysis.InnerProductSpace.NormDet.Hyperplane
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Conformal Hausdorff Measure and Weighted Radial Integrals

Shared measure-theoretic and geometric-measure-theoretic infrastructure for radial volume and
surface area formulas in constant-curvature space forms:

* **Conformal Hausdorff measure change-of-variables**: exact `k`-dimensional Euclidean Hausdorff
  measure of the image `φ '' S` under a locally conformal injective continuous map `φ : X → Y`
  on a compact set `S ⊆ X` with continuous positive local dilation factor `lam : X → ℝ`.
* **Weighted polar-coordinate volume integral**: `n`-dimensional Euclidean Hausdorff lintegral
  of a radial weight `w ‖x‖ ^ n` over a measurable star-shaped set `S ⊆ ℝⁿ` in terms of its
  radial function `ρ` on the unit sphere.
* **Weighted radial frontier area integral**: `(n - 1)`-dimensional Euclidean Hausdorff lintegral
  of a radial weight `w ‖y‖ ^ (n - 1)` over the `C¹`-radially-rescaled boundary
  `u ↦ h (Convex.radialFun K' u) • u` of a compact convex body `K' ⊆ ℝⁿ` with `0 ∈ interior K'`.

## Main declarations

* `SpaceForm.euclideanHausdorffMeasure_conformal_eq_lintegral`
* `SpaceForm.weighted_radial_volume_lintegral`
* `SpaceForm.weighted_radial_frontier_lintegral`

## References

* Yunhi Cho, Hyounggyu Choi, *Uniqueness of non-Euclidean Mass Center System and Generalized
  Pappus' Centroid Theorems in Three Geometries*, arXiv:2412.03080 (2024) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace SpaceForm

private lemma ne_zero_of_mem_unit_sphere {n : ℕ}
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

/-- **Conformal Hausdorff measure change-of-variables**: if `φ : X → Y` is injective and continuous
on a compact set `S ⊆ X` (with `X` and `Y` Borel metric spaces) and `lam : X → ℝ` is continuous
and strictly positive on `S` such that locally on `S`,
`dist (φ x) (φ y) / dist x y → lam p` uniformly near every `p ∈ S` (for every `ε > 0` and
`p ∈ S`, there is `δ > 0` such that `(lam p - ε) * dist x y ≤ dist (φ x) (φ y)` and
`dist (φ x) (φ y) ≤ (lam p + ε) * dist x y` on `S ∩ Metric.ball p δ`), then for every `k : ℕ`,
`μHE[k] (φ '' S) = ∫⁻ x in S, ENNReal.ofReal (lam x ^ k) ∂μHE[k]`. -/
theorem euclideanHausdorffMeasure_conformal_eq_lintegral {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {φ : X → Y} {S : Set X} {lam : X → ℝ} (k : ℕ)
    (hS_cpt : IsCompact S) (hφ_inj : InjOn φ S) (hφ_cont : ContinuousOn φ S)
    (hlam_cont : ContinuousOn lam S) (hlam_pos : ∀ x ∈ S, 0 < lam x)
    (hloc : ∀ ε > 0, ∀ p ∈ S, ∃ δ > 0, ∀ x ∈ S ∩ Metric.ball p δ, ∀ y ∈ S ∩ Metric.ball p δ,
      (lam p - ε) * dist x y ≤ dist (φ x) (φ y) ∧ dist (φ x) (φ y) ≤ (lam p + ε) * dist x y) :
    μHE[k] (φ '' S) = ∫⁻ x in S, ENNReal.ofReal (lam x ^ k) ∂μHE[k] := by
  classical
  have hS_meas : MeasurableSet S := hS_cpt.isClosed.measurableSet
  -- For any `η ∈ (0, 1)`, partition `S` into finitely many disjoint Borel pieces on which
  -- `(1 - η) lam p ≤ lam x ≤ (1 + η) lam p` and
  -- `(1 - η) lam p * d(x, y) ≤ d(φ x, φ y) ≤ (1 + η) lam p * d(x, y)`:
  have happrox : ∀ η ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal ((1 - η) / (1 + η)) ^ k * ∫⁻ x in S, ENNReal.ofReal (lam x ^ k) ∂μHE[k] ≤
        μHE[k] (φ '' S) ∧
      μHE[k] (φ '' S) ≤
        ENNReal.ofReal ((1 + η) / (1 - η)) ^ k * ∫⁻ x in S, ENNReal.ofReal (lam x ^ k) ∂μHE[k] := by
    intro η hη
    have h1m : 0 < 1 - η := sub_pos.mpr hη.2
    have h1p : 0 < 1 + η := by linarith [hη.1]
    have hcov : ∀ p ∈ S, ∃ δ > 0,
        (∀ x ∈ S ∩ Metric.ball p δ, (1 - η) * lam p ≤ lam x ∧ lam x ≤ (1 + η) * lam p) ∧
        (∀ x ∈ S ∩ Metric.ball p δ, ∀ y ∈ S ∩ Metric.ball p δ,
          (1 - η) * lam p * dist x y ≤ dist (φ x) (φ y) ∧
          dist (φ x) (φ y) ≤ (1 + η) * lam p * dist x y) := by
      intro p hp
      have hlp := hlam_pos p hp
      obtain ⟨δ₁, hδ₁, hloc₁⟩ := hloc (η * lam p) (mul_pos hη.1 hlp) p hp
      obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousWithinAt_iff.mp (hlam_cont p hp)
        (η * lam p) (mul_pos hη.1 hlp)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
      · have hdist := hcont₂ hx.1 (lt_of_lt_of_le (mem_ball.mp hx.2) (min_le_right _ _))
        rw [Real.dist_eq, abs_lt] at hdist; constructor <;> linarith
      · have h := hloc₁ x ⟨hx.1, mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hx.2) (min_le_left _ _))⟩
          y ⟨hy.1, mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy.2) (min_le_left _ _))⟩
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
    choose δ hδ_pos hδ_lam hδ_lip using fun p (hp : p ∈ S) ↦ hcov p hp
    obtain ⟨F, hF⟩ := hS_cpt.elim_nhds_subcover' (fun p hp ↦ Metric.ball p (δ p hp))
      (fun p hp ↦ Metric.ball_mem_nhds p (hδ_pos p hp))
    let B : ℕ → Set X := fun i ↦ if hi : i < F.card then
      let p : S := (F.equivFin.symm ⟨i, hi⟩).val
      S ∩ Metric.ball p.val (δ p.val p.property) else ∅
    have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
      dsimp only [B]; split_ifs; exacts [hS_meas.inter measurableSet_ball, MeasurableSet.empty]
    let U := disjointed B
    have hU_meas : ∀ i, MeasurableSet (U i) := MeasurableSet.disjointed hB_meas
    have hU_sub : ∀ i, U i ⊆ B i := disjointed_subset B
    have hU_cov : S = ⋃ i ∈ Finset.range F.card, U i := by
      ext x; constructor
      · intro hx
        rcases mem_iUnion₂.mp (hF hx) with ⟨p, hp, hxp⟩
        have hmem : x ∈ ⋃ i, U i := by
          rw [iUnion_disjointed]; refine mem_iUnion.mpr ⟨(F.equivFin ⟨p, hp⟩).val, ?_⟩
          dsimp only [B]; rw [dite_eq_left (F.equivFin ⟨p, hp⟩).isLt]
          exact ⟨hx, by simpa using hxp⟩
        rcases mem_iUnion.mp hmem with ⟨i, hxi⟩
        refine mem_biUnion (Finset.mem_range.mpr (by_contra fun h ↦ ?_)) hxi
        have hsub := hU_sub i hxi; dsimp only [B] at hsub; rwa [dite_eq_right h] at hsub
      · intro hx; rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
        have hsub := hU_sub i hxi; dsimp only [B] at hsub
        rw [dite_eq_left (Finset.mem_range.mp hi)] at hsub; exact hsub.1
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS_cpt
    have hφ_meas_img : ∀ i, MeasurableSet (φ '' U i) := fun i ↦ by
      have hsubS : U i ⊆ S := fun x hx ↦ by
        have h := hU_sub i hx; dsimp only [B] at h; split_ifs at h; exacts [h.1, False.elim h]
      let hhe : S ≃ₜ φ '' S :=
        Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn φ S hφ_inj)
          ((continuousOn_iff_continuous_domRestrict.mp hφ_cont).codRestrict fun x ↦
            mem_image_of_mem φ x.property)
      have hhe_coe : ∀ x : S, (hhe x : Y) = φ x.val := fun x ↦ by
        simp [hhe, Continuous.homeoOfEquivCompactToT2, Equiv.Set.imageOfInjOn]
      have hcl : IsClosed (φ '' S) := (hS_cpt.image_of_continuousOn hφ_cont).isClosed
      have h1 : φ '' U i = ((↑) : φ '' S → Y) '' (hhe '' (((↑) : S → X) ⁻¹' U i)) := by
        ext y; constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hhe ⟨x, hsubS hx⟩, mem_image_of_mem _ hx, hhe_coe ⟨x, hsubS hx⟩⟩
        · rintro ⟨_, ⟨⟨x, hxS⟩, hxU, rfl⟩, rfl⟩; exact ⟨x, hxU, (hhe_coe ⟨x, hxS⟩).symm⟩
      rw [h1]
      exact (MeasurableEmbedding.subtypeVal hcl.measurableSet).measurableSet_image.mpr
        (hhe.toMeasurableEquiv.measurableSet_image.mpr
          ((hU_meas i).preimage measurable_subtypeVal))
    have hdisj_img : PairwiseDisjoint (↑(Finset.range F.card) : Set ℕ) (fun i ↦ φ '' U i) := by
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      have hxS : x ∈ S := by
        have h := hU_sub i hx; dsimp only [B] at h
        rw [dite_eq_left (Finset.mem_range.mp hi)] at h; exact h.1
      have hyS : y ∈ S := by
        have h := hU_sub j hy; dsimp only [B] at h
        rw [dite_eq_left (Finset.mem_range.mp hj)] at h; exact h.1
      exact Set.disjoint_left.mp (disjoint_disjointed B hij) hx (hφ_inj hyS hxS hyx ▸ hy)
    have hsum_L : μHE[k] (φ '' S) = ∑ i ∈ Finset.range F.card, μHE[k] (φ '' U i) := by
      conv_lhs => rw [hU_cov, image_iUnion₂]
      exact measure_biUnion_finset hdisj_img (fun i _ ↦ hφ_meas_img i)
    have hsum_R : ∫⁻ x in S, ENNReal.ofReal (lam x ^ k) ∂μHE[k] =
        ∑ i ∈ Finset.range F.card, ∫⁻ x in U i, ENNReal.ofReal (lam x ^ k) ∂μHE[k] := by
      conv_lhs => rw [hU_cov]
      exact lintegral_biUnion_finset (fun i _ j _ hij ↦ disjoint_disjointed B hij)
        (fun i _ ↦ hU_meas i) _
    rw [hsum_L, hsum_R, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i hi ↦ ?_, Finset.sum_le_sum fun i hi ↦ ?_⟩
    · have hi' := Finset.mem_range.mp hi
      set p : S := (F.equivFin.symm ⟨i, hi'⟩).val
      have hlp := hlam_pos p.val p.property
      have hsubB : U i ⊆ S ∩ Metric.ball p.val (δ p.val p.property) := fun x hx ↦ by
        have h := hU_sub i hx; dsimp only [B] at h; rwa [dite_eq_left hi'] at h
      have hUB : ∫⁻ x in U i, ENNReal.ofReal (lam x ^ k) ∂μHE[k] ≤
          ENNReal.ofReal (((1 + η) * lam p.val) ^ k) * μHE[k] (U i) := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (hU_meas i) fun x hx ↦
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hlam_pos x (hsubB hx).1).le
            (hδ_lam p.val p.property x (hsubB hx)).2 k)
      have hlow_lip : ENNReal.ofReal (((1 - η) * lam p.val) ^ k) * μHE[k] (U i) ≤
          μHE[k] (φ '' U i) := by
        have : Nonempty X := ⟨p.val⟩
        let K : NNReal := ⟨((1 - η) * lam p.val)⁻¹, by positivity⟩
        have hanti : ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ (K : ℝ) * dist (φ x) (φ y) :=
          fun x hx y hy ↦ by
            change dist x y ≤ ((1 - η) * lam p.val)⁻¹ * dist (φ x) (φ y)
            rw [inv_mul_eq_div, le_div_iff₀ (mul_pos h1m hlp), mul_comm]
            exact (hδ_lip p.val p.property x (hsubB hx) y (hsubB hy)).1
        let ψ : Y → X := Function.invFunOn φ (U i)
        have hψ_left : ∀ x ∈ U i, ψ (φ x) = x := fun x hx ↦
          hφ_inj (hsubB (Function.invFunOn_mem ⟨x, hx, rfl⟩)).1 (hsubB hx).1
            (Function.invFunOn_eq ⟨x, hx, rfl⟩)
        have hψ_lip : LipschitzOnWith K ψ (φ '' U i) :=
          LipschitzOnWith.of_dist_le_mul fun _ ⟨x, hx, hxe⟩ _ ⟨y, hy, hye⟩ ↦ by
            rw [← hxe, ← hye, hψ_left x hx, hψ_left y hy]; exact hanti x hx y hy
        have hψ_img : ψ '' (φ '' U i) = U i := by
          ext x; constructor
          · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact Function.invFunOn_mem ⟨z, hz, rfl⟩
          · intro hx; exact ⟨φ x, mem_image_of_mem _ hx, hψ_left x hx⟩
        have hstep := hψ_lip.euclideanHausdorffMeasure_image_le k
        rw [hψ_img] at hstep
        refine (mul_le_mul_right hstep _).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow K.coe_nonneg,
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        change ENNReal.ofReal (((1 - η) * lam p.val * ((1 - η) * lam p.val)⁻¹) ^ k) * _ = _
        rw [mul_inv_cancel₀ (mul_pos h1m hlp).ne', one_pow, ENNReal.ofReal_one, one_mul]
      calc ENNReal.ofReal ((1 - η) / (1 + η)) ^ k * ∫⁻ x in U i, ENNReal.ofReal (lam x ^ k) ∂μHE[k]
          ≤ ENNReal.ofReal ((1 - η) / (1 + η)) ^ k *
              (ENNReal.ofReal (((1 + η) * lam p.val) ^ k) * μHE[k] (U i)) :=
              mul_le_mul_right hUB _
        _ = ENNReal.ofReal (((1 - η) * lam p.val) ^ k) * μHE[k] (U i) := by
              rw [← mul_assoc, ← ENNReal.ofReal_pow (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
              congr 2; field_simp [h1p.ne']
        _ ≤ μHE[k] (φ '' U i) := hlow_lip
    · have hi' := Finset.mem_range.mp hi
      set p : S := (F.equivFin.symm ⟨i, hi'⟩).val
      have hlp := hlam_pos p.val p.property
      have hsubB : U i ⊆ S ∩ Metric.ball p.val (δ p.val p.property) := fun x hx ↦ by
        have h := hU_sub i hx; dsimp only [B] at h; rwa [dite_eq_left hi'] at h
      have hLB : ENNReal.ofReal (((1 - η) * lam p.val) ^ k) * μHE[k] (U i) ≤
          ∫⁻ x in U i, ENNReal.ofReal (lam x ^ k) ∂μHE[k] := by
        rw [← setLIntegral_const]
        exact setLIntegral_mono' (hU_meas i) fun x hx ↦
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_pos h1m hlp).le
            (hδ_lam p.val p.property x (hsubB hx)).1 k)
      have hup_lip : μHE[k] (φ '' U i) ≤
          ENNReal.ofReal (((1 + η) * lam p.val) ^ k) * μHE[k] (U i) := by
        let K : NNReal := ⟨(1 + η) * lam p.val, by positivity⟩
        have hlip : LipschitzOnWith K φ (U i) :=
          LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦
            (hδ_lip p.val p.property x (hsubB hx) y (hsubB hy)).2
        have hstep := hlip.euclideanHausdorffMeasure_image_le k
        rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow K.coe_nonneg] at hstep
      calc μHE[k] (φ '' U i)
          ≤ ENNReal.ofReal (((1 + η) * lam p.val) ^ k) * μHE[k] (U i) := hup_lip
        _ = ENNReal.ofReal ((1 + η) / (1 - η)) ^ k *
              (ENNReal.ofReal (((1 - η) * lam p.val) ^ k) * μHE[k] (U i)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_pow (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
              congr 2; field_simp [h1m.ne']
        _ ≤ ENNReal.ofReal ((1 + η) / (1 - η)) ^ k *
              ∫⁻ x in U i, ENNReal.ofReal (lam x ^ k) ∂μHE[k] :=
              mul_le_mul_right hLB _
  set I := ∫⁻ x in S, ENNReal.ofReal (lam x ^ k) ∂μHE[k]
  by_cases hI : I = ∞
  · rw [hI]; refine top_unique ?_
    have h := (happrox (1 / 2) (by norm_num)).1; rw [hI] at h
    have hpos : ENNReal.ofReal ((1 - (1 / 2 : ℝ)) / (1 + 1 / 2)) ^ k ≠ 0 :=
      pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    rw [ENNReal.mul_top hpos] at h; exact h
  · refine le_antisymm ?_ ?_
    · have htend : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 + η) / (1 - η)) ^ k * I)
          (𝓝[>] 0) (𝓝 I) := by
        have h1 : Tendsto (fun η : ℝ ↦ (1 + η) / (1 - η)) (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun η : ℝ ↦ (1 + η) / (1 - η)) 0 :=
            (continuous_const.add continuous_id).continuousAt.div
              (continuous_const.sub continuous_id).continuousAt (by norm_num)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 + η) / (1 - η)) ^ k)
            (𝓝[>] 0) (𝓝 1) := by
          simpa [comp_def] using
            ((ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal |>.tendsto 1).comp h1
        simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hI)
      exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun η hη ↦ (happrox η hη).2)
    · have htend : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 - η) / (1 + η)) ^ k * I)
          (𝓝[>] 0) (𝓝 I) := by
        have h1 : Tendsto (fun η : ℝ ↦ (1 - η) / (1 + η)) (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun η : ℝ ↦ (1 - η) / (1 + η)) 0 :=
            (continuous_const.sub continuous_id).continuousAt.div
              (continuous_const.add continuous_id).continuousAt (by norm_num)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 - η) / (1 + η)) ^ k)
            (𝓝[>] 0) (𝓝 1) := by
          simpa [comp_def] using
            ((ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal |>.tendsto 1).comp h1
        simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hI)
      exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun η hη ↦ (happrox η hη).1)

/-- Linear algebra core for the radial Jacobian: if `T : W →ₗ[ℝ] E` has range orthogonal to
unit `u`, `1 ≤ finrank ℝ W`, `finrank ℝ W + 1 = finrank ℝ E`, `g ⊥ u`, and `ρ > 0`, then
`w ↦ ⟪g, T w⟫ • u + ρ • T w` has `normDet = ρ ^ (finrank ℝ W - 1) * √(ρ^2 + ‖g‖^2) * T.normDet`. -/
private lemma normDet_radial_tangent {W E : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u g : E} (hu : ‖u‖ = 1) (hgu : ⟪g, u⟫ = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (T : W →ₗ[ℝ] E) (hT_orth : ∀ w, ⟪u, T w⟫ = 0)
    (hW1 : 1 ≤ finrank ℝ W) (hdim : finrank ℝ W + 1 = finrank ℝ E) :
    (LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp T) u + ρ • T).normDet =
      ρ ^ (finrank ℝ W - 1) * Real.sqrt (ρ ^ 2 + ‖g‖ ^ 2) * T.normDet := by
  let U : Submodule ℝ E := (ℝ ∙ u)ᗮ
  let T₀ : W →ₗ[ℝ] U := T.codRestrict U fun w ↦
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hT_orth w)
  have hU_dim : finrank ℝ U = finrank ℝ W := by
    have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (by rintro rfl; simp at hu), ← hdim] at h
    exact Nat.add_right_cancel (by rw [add_comm] at h; exact h)
  let S : U →ₗ[ℝ] E :=
    LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp U.subtype) u + ρ • U.subtype
  have hcomp : LinearMap.smulRight ((innerSL ℝ g).toLinearMap.comp T) u + ρ • T = S ∘ₗ T₀ := by
    ext w; simp [S, T₀]
  rw [hcomp, LinearMap.normDet_comp_of_finrank_eq T₀ S hU_dim.symm, LinearMap.normDet_codRestrict]
  congr 1
  let A : U →L[ℝ] ℝ := (ρ⁻¹ • innerSL ℝ g).comp U.subtypeL
  let P : WithLp 2 (ℝ × U) →ₗᵢ[ℝ] E :=
    { toLinearMap := (LinearMap.toSpanSingleton ℝ E u).coprod U.subtype ∘ₗ
        (WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
      norm_map' := fun p ↦ by
        rcases p with ⟨⟨t, v⟩⟩
        have hvu := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        change ‖t • u + (v : E)‖ ^ 2 = ‖WithLp.toLp 2 (t, v)‖ ^ 2
        rw [@norm_add_sq_real, inner_smul_left, hvu, mul_zero, mul_zero, add_zero, norm_smul, hu,
          mul_one, WithLp.prod_norm_sq_eq_of_L2]; rfl }
  have hS_eq : S = ρ • (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap) := by
    ext v
    have h1 : S v = ⟪g, (v : E)⟫ • u + ρ • (v : E) := rfl
    have h2 : (ρ • (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap)) v =
        ρ • (A v • u + (v : E)) := by
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        A.coe_normalGraphL, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
        Submodule.coe_subtype, P]
      have hfst : ((WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
          (TauCeti.normalGraphEmbedding A v)).1 = A v :=
        TauCeti.normalGraphEmbedding_fst A v
      have hsnd : ((WithLp.linearEquiv 2 ℝ (ℝ × U)).toLinearMap
          (TauCeti.normalGraphEmbedding A v)).2 = v :=
        TauCeti.normalGraphEmbedding_snd A v
      rw [hfst, hsnd]
    rw [h1, h2, smul_add, smul_smul]; congr 1
    exact congrArg (· • u) (mul_inv_cancel_left₀ hρ.ne' ⟪g, (v : E)⟫).symm
  have hS_normDet : S.normDet = ρ ^ finrank ℝ U * Real.sqrt (1 + ‖A‖ ^ 2) := by
    have hP_comp : (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap).normDet =
        A.normalGraphL.toLinearMap.normDet := by
      refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (LinearMap.normDet_nonneg _)).mp ?_
      have h1 := LinearMap.normDet_sq_eq_det_gram (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap)
        (stdOrthonormalBasis ℝ U)
      have h2 := LinearMap.normDet_sq_eq_det_gram A.normalGraphL.toLinearMap
        (stdOrthonormalBasis ℝ U)
      have hgram : (Matrix.gram ℝ fun x ↦ (P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap)
          (stdOrthonormalBasis ℝ U x)).det =
          (Matrix.gram ℝ fun x ↦ A.normalGraphL.toLinearMap (stdOrthonormalBasis ℝ U x)).det := by
        congr 1; ext i j; simp [Matrix.gram_apply, P.inner_map_map]
      have hsq : ((P.toLinearMap ∘ₗ A.normalGraphL.toLinearMap).normDet ^ 2 : ℝ) =
          (A.normalGraphL.toLinearMap.normDet ^ 2 : ℝ) := by
        simpa [hgram] using h1.trans (hgram ▸ h2.symm)
      exact hsq
    rw [hS_eq, LinearMap.normDet_smul, Real.norm_of_nonneg hρ.le, hP_comp,
      ContinuousLinearMap.normDet_normalGraphL]
  have hA_norm : ‖A‖ = ρ⁻¹ * ‖g‖ := by
    let gU : U := ⟨g, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hgu⟩
    have hA_eq : A = innerSL ℝ (ρ⁻¹ • gU) := by
      ext v; change ρ⁻¹ * ⟪g, (v : E)⟫ = ⟪ρ⁻¹ • gU, v⟫; rw [inner_smul_left]; rfl
    rw [hA_eq, innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]; rfl
  rw [hS_normDet, hU_dim, hA_norm]
  have hpow : ρ ^ finrank ℝ W = ρ ^ (finrank ℝ W - 1) * ρ := by
    conv_lhs => rw [← Nat.sub_add_cancel hW1, pow_succ]
  rw [hpow, mul_assoc]; congr 1
  rw [← Real.sqrt_sq hρ.le, ← Real.sqrt_mul (sq_nonneg ρ)]; congr 1
  field_simp [hρ.ne']; rw [Real.sq_sqrt (sq_nonneg ρ)]

/-- `stereoInvFunAux v` is globally `1`-Lipschitz on `(ℝ ∙ v)ᗮ`. -/
private lemma lipschitzWith_stereoInvFunAux_comp_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : ‖v‖ = 1) :
    LipschitzWith 1 (stereoInvFunAux v ∘ ((↑) : (ℝ ∙ v)ᗮ → E)) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  set p₁ := stereoInvFunAux v (w₁ : E); set p₂ := stereoInvFunAux v (w₂ : E)
  have hnorm₁ : ‖p₁‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w₁.property)
  have hnorm₂ : ‖p₂‖ = 1 := mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv w₂.property)
  have hw₁v : ⟪(w₁ : E), v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w₁.property
  have hvw₂ : ⟪v, (w₂ : E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₂.property
  set a₁ := ‖(w₁ : E)‖ ^ 2 + 4; set a₂ := ‖(w₂ : E)‖ ^ 2 + 4
  have ha₁ : 0 < a₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hinner : ⟪p₁, p₂⟫ = (a₁ * a₂)⁻¹ *
      (16 * ⟪(w₁ : E), (w₂ : E)⟫ + (‖(w₁ : E)‖ ^ 2 - 4) * (‖(w₂ : E)‖ ^ 2 - 4)) := by
    rw [show p₁ = a₁⁻¹ • ((4 : ℝ) • (w₁ : E) + (‖(w₁ : E)‖ ^ 2 - 4) • v) from
        stereoInvFunAux_apply (w₁ : E),
      show p₂ = a₂⁻¹ • ((4 : ℝ) • (w₂ : E) + (‖(w₂ : E)‖ ^ 2 - 4) • v) from
        stereoInvFunAux_apply (w₂ : E),
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hw₁v, hvw₂,
      real_inner_self_eq_norm_sq, hv]
    simp only [RCLike.conj_to_real]; field_simp [ha₁.ne', ha₂.ne']; ring
  have hdist_sq : ‖p₁ - p₂‖ ^ 2 = (16 / (a₁ * a₂)) * ‖(w₁ : E) - (w₂ : E)‖ ^ 2 := by
    rw [@norm_sub_sq_real, @norm_sub_sq_real, hnorm₁, hnorm₂, hinner]
    dsimp only [a₁, a₂]; field_simp [ha₁.ne', ha₂.ne']; ring
  have hle_sq : ‖p₁ - p₂‖ ^ 2 ≤ ‖(w₁ : E) - (w₂ : E)‖ ^ 2 := by
    rw [hdist_sq]
    refine mul_le_of_le_one_left (sq_nonneg _) ((div_le_one (mul_pos ha₁ ha₂)).mpr ?_)
    have h1 : 4 ≤ a₁ := by dsimp only [a₁]; linarith [sq_nonneg ‖(w₁ : E)‖]
    have h2 : 4 ≤ a₂ := by dsimp only [a₂]; linarith [sq_nonneg ‖(w₂ : E)‖]
    nlinarith
  exact le_of_sq_le_sq hle_sq (norm_nonneg _)

/-- **Weighted polar-coordinate volume integral**: for `n ≥ 1`, a measurable set
`S ⊆ EuclideanSpace ℝ (Fin n)` characterized on positive rays by `r • u ∈ S ↔ r ≤ ρ u`, and a
measurable radial weight `w : ℝ → ℝ`, the `n`-dimensional Euclidean Hausdorff lintegral of
`ENNReal.ofReal (w ‖x‖ ^ n)` over `S` equals the iterated spherical-radial lintegral
`∫⁻ u, ∫⁻ r in Ioc 0 (ρ u), ENNReal.ofReal (r ^ (n - 1) * w r ^ n) ∂volume.toSphere`. -/
theorem weighted_radial_volume_lintegral {n : ℕ} (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_meas : MeasurableSet S)
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hS_iff : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ r : ℝ, 0 < r →
      (r • (u : EuclideanSpace ℝ (Fin n)) ∈ S ↔ r ≤ ρ u))
    {w : ℝ → ℝ} (hw_meas : Measurable w) :
    ∫⁻ x in S, ENNReal.ofReal (w ‖x‖ ^ n) ∂μHE[n] =
      ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫⁻ r in Ioc (0 : ℝ) (ρ u), ENNReal.ofReal (r ^ (n - 1) * w r ^ n))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
    have := congrArg (fun v : E ↦ v ⟨0, by omega⟩) h; simp at this⟩
  have hvol : (μHE[n] : Measure E) = volume := by
    simpa [finrank_euclideanSpace_fin] using
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d := n)
  have hmeas : Measurable (S.indicator fun x : E ↦ ENNReal.ofReal (w ‖x‖ ^ n)) :=
    ((hw_meas.comp continuous_norm.measurable).pow_const n).ennreal_ofReal.indicator hS_meas
  rw [hvol, ← lintegral_indicator hS_meas,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure E)) hmeas]
  refine lintegral_congr fun u ↦ ?_
  rw [finrank_euclideanSpace_fin]
  have hsub_eq : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) *
      S.indicator (fun x : E ↦ ENNReal.ofReal (w ‖x‖ ^ n)) (r • (u : E)) =
      ∫⁻ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) (ρ u)).indicator
        (fun r ↦ ENNReal.ofReal (r ^ (n - 1) * w r ^ n)) r := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hnorm : ‖r • (u : E)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u, mul_one]
    by_cases hmem : r ≤ ρ u
    · have hxS : r • (u : E) ∈ S := (hS_iff u r hr).mpr hmem
      simp only [indicator_of_mem hxS, indicator_of_mem (show r ∈ Ioc 0 (ρ u) from ⟨hr, hmem⟩),
        hnorm, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    · have hxS : r • (u : E) ∉ S := fun h ↦ hmem ((hS_iff u r hr).mp h)
      simp only [indicator_of_notMem hxS,
        indicator_of_notMem (show r ∉ Ioc 0 (ρ u) from fun h ↦ hmem h.2), mul_zero]
  rw [hsub_eq, setLIntegral_indicator measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self]

/-- **Weighted radial frontier area integral**: for `n ≥ 2`, a compact convex body
`K' ⊆ EuclideanSpace ℝ (Fin n)` with `0 ∈ interior K'` and `K' ⊆ Metric.closedBall 0 R`, a
`C¹` positive radial rescaling `h : ℝ → ℝ` with continuous derivative `h'` on `Ioc 0 R`, and any
radial weight `w : ℝ → ℝ`, the `(n - 1)`-dimensional Euclidean Hausdorff lintegral of
`ENNReal.ofReal (w ‖y‖ ^ (n - 1))` over the rescaled boundary
`range (fun u ↦ h (Convex.radialFun K' u) • u)` equals the spherical lintegral of
`ENNReal.ofReal (w (h ρ) ^ (n - 1) * h ρ ^ (n - 2) *`
`√(h ρ ^ 2 + h' ρ ^ 2 * ‖D(radialExt K')(u)‖ ^ 2))`
with respect to `volume.toSphere`. -/
theorem weighted_radial_frontier_lintegral {n : ℕ} (hn : 2 ≤ n)
    {K' : Set (EuclideanSpace ℝ (Fin n))} (hK' : IsCompact K') (hconv' : Convex ℝ K')
    (h0' : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K')
    {h h' w : ℝ → ℝ} {R : ℝ} (hKR : K' ⊆ Metric.closedBall 0 R)
    (hh_pos : ∀ r ∈ Ioc 0 R, 0 < h r)
    (hh_deriv : ∀ r ∈ Ioc 0 R, HasDerivAt h (h' r) r)
    (hh'_cont : ContinuousOn h' (Ioc 0 R)) :
    ∫⁻ y in range (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        h (Convex.radialFun K' (u : EuclideanSpace ℝ (Fin n))) • (u : EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (w ‖y‖ ^ (n - 1)) ∂μHE[n - 1] =
      ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ENNReal.ofReal (w (h (Convex.radialFun K' (u : EuclideanSpace ℝ (Fin n)))) ^ (n - 1) *
          h (Convex.radialFun K' (u : EuclideanSpace ℝ (Fin n))) ^ (n - 2) *
          Real.sqrt (h (Convex.radialFun K' (u : EuclideanSpace ℝ (Fin n))) ^ 2 +
            h' (Convex.radialFun K' (u : EuclideanSpace ℝ (Fin n))) ^ 2 *
              ‖fderiv ℝ (Convex.radialExt K') (u : EuclideanSpace ℝ (Fin n))‖ ^ 2))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  set Φ : Metric.sphere (0 : E) 1 → E := fun u ↦ h (Convex.radialFun K' (u : E)) • (u : E)
  obtain ⟨r₀, hr₀_pos, hr₀K⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0')
  have hρ_bounds : ∀ u : Metric.sphere (0 : E) 1,
      Convex.radialFun K' (u : E) ∈ Icc r₀ R := fun u ↦ by
    refine ⟨le_csSup (Convex.bddAbove_radialSet hK' (ne_zero_of_mem_unit_sphere u))
      ⟨hr₀_pos.le, hr₀K (by rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg hr₀_pos.le, norm_eq_of_mem_sphere u, mul_one])⟩, ?_⟩
    have hmem := hKR (Convex.radialFun_smul_mem hK' (interior_subset h0')
      (ne_zero_of_mem_unit_sphere u))
    rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (Convex.radialFun_nonneg _ _),
      norm_eq_of_mem_sphere u, mul_one] at hmem
  have hIcc_sub : Icc r₀ R ⊆ Ioc 0 R := fun r hr ↦ ⟨hr₀_pos.trans_le hr.1, hr.2⟩
  have hh_cont : ContinuousOn h (Icc r₀ R) :=
    fun r hr ↦ (hh_deriv r (hIcc_sub hr)).continuousAt.continuousWithinAt
  obtain ⟨Mh', hMh'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh'_cont.mono hIcc_sub)
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  let Lh : ℝ≥0 := ⟨max Mh' 0, le_max_right _ _⟩
  let Bh : ℝ≥0 := ⟨max Mh 0, le_max_right _ _⟩
  have hh_lip : LipschitzOnWith Lh h (Icc r₀ R) :=
    (convex_Icc r₀ R).lipschitzOnWith_of_nnNorm_deriv_le
      (fun r hr ↦ (hh_deriv r (hIcc_sub hr)).differentiableAt)
      (fun r hr ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, (hh_deriv r (hIcc_sub hr)).deriv]
        exact (hMh' r hr).trans (le_max_left _ _))
  obtain ⟨C₀, hC₀⟩ := Convex.lipschitzWith_radialFun_on_sphere hK' hconv' h0'
  have hΦ_lip : LipschitzWith (Lh * C₀ + Bh) Φ := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm]
    have hsplit : Φ u - Φ v =
        (h (Convex.radialFun K' (u : E)) - h (Convex.radialFun K' (v : E))) • (u : E) +
        h (Convex.radialFun K' (v : E)) • ((u : E) - (v : E)) := by
      dsimp only [Φ]; rw [sub_smul, smul_sub]; abel
    have h1 : ‖(h (Convex.radialFun K' (u : E)) - h (Convex.radialFun K' (v : E))) • (u : E)‖ ≤
        (Lh : ℝ) * ((C₀ : ℝ) * dist u v) := by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, ← dist_eq_norm]
      exact (hh_lip.dist_le_mul _ (hρ_bounds u) _ (hρ_bounds v)).trans
        (mul_le_mul_of_nonneg_left (hC₀.dist_le_mul u v) Lh.coe_nonneg)
    have h2 : ‖h (Convex.radialFun K' (v : E)) • ((u : E) - (v : E))‖ ≤ (Bh : ℝ) * dist u v := by
      rw [norm_smul, ← dist_eq_norm, ← Subtype.dist_eq]
      exact mul_le_mul_of_nonneg_right
        ((hMh _ (hρ_bounds v)).trans (le_max_left _ _)) dist_nonneg
    calc ‖Φ u - Φ v‖ ≤ _ := by rw [hsplit]; exact norm_add_le _ _
      _ ≤ (Lh : ℝ) * ((C₀ : ℝ) * dist u v) + (Bh : ℝ) * dist u v := add_le_add h1 h2
      _ = ((Lh * C₀ + Bh : ℝ≥0) : ℝ) * dist u v := by push_cast; ring
  have hΦ_inj : Injective Φ := fun u v huv ↦ by
    have hpos_u := hh_pos _ (hIcc_sub (hρ_bounds u))
    have hpos_v := hh_pos _ (hIcc_sub (hρ_bounds v))
    have hnorm := congrArg norm huv
    simp only [Φ, norm_smul, Real.norm_of_nonneg hpos_u.le, Real.norm_of_nonneg hpos_v.le,
      norm_eq_of_mem_sphere, mul_one] at hnorm
    exact Subtype.ext (smul_right_injective E hpos_u.ne' (by simpa only [Φ, hnorm] using huv))
  have hchart : ∀ {v : E} (hv : ‖v‖ = 1) {s : Set (Metric.sphere (0 : E) 1)}
      (hs : MeasurableSet s) (hvs : ∀ u ∈ s, (u : E) ≠ v),
      ∫⁻ y in Φ '' s, ENNReal.ofReal (w ‖y‖ ^ (n - 1)) ∂μHE[n - 1] =
        ∫⁻ u in s, ENNReal.ofReal (w (h (Convex.radialFun K' (u : E))) ^ (n - 1) *
          h (Convex.radialFun K' (u : E)) ^ (n - 2) *
          Real.sqrt (h (Convex.radialFun K' (u : E)) ^ 2 +
            h' (Convex.radialFun K' (u : E)) ^ 2 *
              ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2))
          ∂(volume : Measure E).toSphere := by
    intro v hv s hs hvs
    let W := (ℝ ∙ v)ᗮ
    set ψ : W → E := stereoInvFunAux v ∘ ((↑) : W → E)
    set ψS : W → Metric.sphere (0 : E) 1 := fun y ↦ ⟨ψ y, stereoInvFunAux_mem hv y.property⟩
    set φ : W → E := Φ ∘ ψS
    have hW_dim : finrank ℝ W = n - 1 := by
      have h := (ℝ ∙ v).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (by rintro rfl; simp at hv), finrank_euclideanSpace_fin] at h
      exact Nat.eq_sub_of_add_eq' h
    have hW_pos : 1 ≤ finrank ℝ W := by omega
    have hdim_sum : finrank ℝ W + 1 = finrank ℝ E := by
      rw [hW_dim, finrank_euclideanSpace_fin]; omega
    have hψ_diff : Differentiable ℝ ψ :=
      (contDiff_stereoInvFunAux.comp (ℝ ∙ v)ᗮ.subtypeL.contDiff).differentiable one_ne_zero
    have hψ_inj : Injective ψ := Function.LeftInverse.injective (stereo_right_inv hv)
    have hψS_inj : Injective ψS := fun y₁ y₂ hy ↦ hψ_inj (congrArg Subtype.val hy)
    have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_stereoInvFunAux_comp_coe hv
    have hφ_lip : LipschitzWith ((Lh * C₀ + Bh) * 1) φ :=
      hΦ_lip.comp (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        rw [Subtype.dist_eq]; exact hψ_lip.dist_le_mul y₁ y₂)
    have hψ_norm : ∀ y : W, ‖ψ y‖ = 1 := fun y ↦
      mem_sphere_zero_iff_norm.mp (stereoInvFunAux_mem hv y.property)
    have hψ_orth : ∀ y : W, ∀ ξ : W, ⟪ψ y, fderiv ℝ ψ y ξ⟫ = 0 := fun y ξ ↦
      IsLocalExtr.inner_fderiv_eq_zero (by simpa only [hψ_norm] using isLocalExtr_const) ξ
    set t : Set W := ψS ⁻¹' s
    have hψS_cont : Continuous ψS := hψ_diff.continuous.subtype_mk _
    have ht_meas : MeasurableSet t := hs.preimage hψS_cont.measurable
    have hψS_img : ψS '' t = s := image_preimage_eq_of_subset fun u hu ↦
      ⟨stereoToFun v (u : E), Subtype.ext (congrArg Subtype.val (stereo_left_inv hv (hvs u hu)))⟩
    have hφ_img : φ '' t = Φ '' s := by rw [show φ = Φ ∘ ψS from rfl, image_comp, hψS_img]
    have harea_φ := hφ_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul ht_meas
      (hΦ_inj.comp hψS_inj).injOn (fun x : E ↦ ENNReal.ofReal (w ‖x‖ ^ (n - 1)))
    rw [hW_dim, hφ_img] at harea_φ
    let G : E → ℝ≥0∞ := fun x ↦
      if hx : x ∈ Metric.sphere (0 : E) 1 then
        ENNReal.ofReal (w (h (Convex.radialFun K' x)) ^ (n - 1) *
          h (Convex.radialFun K' x) ^ (n - 2) *
          Real.sqrt (h (Convex.radialFun K' x) ^ 2 +
            h' (Convex.radialFun K' x) ^ 2 * ‖fderiv ℝ (Convex.radialExt K') x‖ ^ 2))
      else 0
    have hψ_img_coe : ψ '' t = ((↑) : Metric.sphere (0 : E) 1 → E) '' s := by
      rw [show ψ = ((↑) : Metric.sphere (0 : E) 1 → E) ∘ ψS from rfl, image_comp, hψS_img]
    have harea_ψ := hψ_lip.lintegral_image_eq_lintegral_normDet_fderiv_mul ht_meas hψ_inj.injOn G
    rw [hW_dim, hψ_img_coe] at harea_ψ
    have hRHS_eq : ∫⁻ y in ((↑) : Metric.sphere (0 : E) 1 → E) '' s, G y ∂μHE[n - 1] =
        ∫⁻ u in s, ENNReal.ofReal (w (h (Convex.radialFun K' (u : E))) ^ (n - 1) *
          h (Convex.radialFun K' (u : E)) ^ (n - 2) *
          Real.sqrt (h (Convex.radialFun K' (u : E)) ^ 2 +
            h' (Convex.radialFun K' (u : E)) ^ 2 *
              ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2))
          ∂(volume : Measure E).toSphere := by
      have hrest := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
      rw [finrank_euclideanSpace_fin] at hrest
      have hemb : MeasurableEmbedding ((↑) : Metric.sphere (0 : E) 1 → E) :=
        MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
      have h1 : (μHE[n - 1] : Measure E).restrict (((↑) : Metric.sphere (0 : E) 1 → E) '' s) =
          ((volume : Measure E).toSphere.restrict s).map ((↑) : Metric.sphere (0 : E) 1 → E) := by
        rw [← Measure.restrict_restrict_of_subset
            (by rintro _ ⟨u, _, rfl⟩; exact u.property), hrest]
        ext A hA
        rw [Measure.restrict_apply hA, Measure.map_apply hemb.measurable hA,
          Measure.map_apply hemb.measurable (hA.inter (hemb.measurableSet_image.mpr hs)),
          Measure.restrict_apply (hA.preimage hemb.measurable)]
        congr 1; ext u; simp
      rw [h1, hemb.lintegral_map]
      refine setLIntegral_congr_fun hs fun u _ ↦ ?_; simp only [G, u.property, ↓reduceDIte]
    rw [← hRHS_eq, harea_ψ, harea_φ]
    have hae_diff : ∀ᵐ y ∂(volume.restrict t), DifferentiableAt ℝ (Convex.radialExt K') (ψ y) := by
      set N : Set (Metric.sphere (0 : E) 1) :=
        {u | ¬ DifferentiableAt ℝ (Convex.radialExt K') (u : E)}
      have hN_meas : MeasurableSet N :=
        ((measurableSet_of_differentiableAt ℝ (Convex.radialExt K')).preimage
          measurable_subtypeVal).compl
      have hN_haus : μHE[n - 1] (((↑) : Metric.sphere (0 : E) 1 → E) '' N) = 0 := by
        have hrest := TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
        rw [finrank_euclideanSpace_fin] at hrest
        have hemb := MeasurableEmbedding.subtypeVal
          (isClosed_sphere (x := (0 : E)) (ε := 1)).measurableSet
        have hmeas_img := hemb.measurableSet_image.mpr hN_meas
        calc μHE[n - 1] (((↑) : Metric.sphere (0 : E) 1 → E) '' N)
            = (μHE[n - 1] : Measure E).restrict (Metric.sphere (0 : E) 1)
                (((↑) : Metric.sphere (0 : E) 1 → E) '' N) := by
              rw [Measure.restrict_apply hmeas_img,
                inter_eq_left.mpr (by rintro _ ⟨u, _, rfl⟩; exact u.property)]
          _ = (volume : Measure E).toSphere N := by
              rw [hrest, Measure.map_apply measurable_subtypeVal hmeas_img,
                preimage_image_eq _ Subtype.val_injective]
          _ = 0 := ae_iff.mp (Convex.ae_differentiableAt_radialExt hK' hconv' h0')
      set B : Set W := ψS ⁻¹' N
      have hB_meas : MeasurableSet B := hN_meas.preimage hψS_cont.measurable
      have hB_area := hψ_lip.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hB_meas
        hψ_inj.injOn
      rw [hW_dim] at hB_area
      have hB_int_zero : ∫⁻ y in B, ENNReal.ofReal (fderiv ℝ ψ y).normDet = 0 := by
        rw [hB_area]
        exact measure_mono_null (by rintro _ ⟨y, hy, rfl⟩; exact ⟨ψS y, hy, rfl⟩) hN_haus
      have hB_ae := (setLIntegral_eq_zero_iff' hB_meas
        ((ContinuousLinearMap.continuous_normDet.measurable.comp
          (measurable_fderiv ℝ ψ)).ennreal_ofReal.aemeasurable)).mp hB_int_zero
      refine ae_restrict_of_ae (hB_ae.mono fun y hy ↦ by_contra fun hnd ↦ ?_)
      have hpos_y : 0 < (fderiv ℝ ψ y).normDet := lt_of_le_of_ne (fderiv ℝ ψ y).normDet_nonneg
        (Ne.symm fun h0 ↦ (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h0)
          (LinearMap.ker_eq_bot.mpr (injective_fderiv_stereoInvFunAux_comp_coe hv y)))
      exact (ENNReal.ofReal_pos.mpr hpos_y).ne' (hy hnd)
    refine setLIntegral_congr_fun_ae ht_meas ?_
    filter_upwards [(ae_restrict_iff' ht_meas).mp hae_diff] with y hdy hy_mem
    have hd : DifferentiableAt ℝ (Convex.radialExt K') (ψ y) := hdy hy_mem
    set u : Metric.sphere (0 : E) 1 := ψS y
    set r : ℝ := Convex.radialFun K' (u : E)
    have hr_pos : 0 < h r := hh_pos r (hIcc_sub (hρ_bounds u))
    set g : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (Convex.radialExt K') (u : E))
    have hgu : ⟪h' r • g, (u : E)⟫ = 0 := by
      rw [inner_smul_left, Convex.inner_fderiv_radialExt_self, mul_zero]
    have hφ_eq_ext : φ = fun z ↦ h (Convex.radialExt K' (ψ z)) • ψ z := funext fun z ↦ by
      simp only [φ, Φ, ψS, Function.comp_apply, Convex.radialExt_of_mem_sphere K' (hψ_norm z)]
    have hφ_fderiv : fderiv ℝ φ y =
        (h' r • (fderiv ℝ (Convex.radialExt K') (ψ y)).comp (fderiv ℝ ψ y)).smulRight (ψ y) +
          h r • fderiv ℝ ψ y := by
      have h1 : HasFDerivAt (fun z ↦ Convex.radialExt K' (ψ z))
          ((fderiv ℝ (Convex.radialExt K') (ψ y)).comp (fderiv ℝ ψ y)) y :=
        hd.hasFDerivAt.comp y (hψ_diff y).hasFDerivAt
      have heq : Convex.radialExt K' (ψ y) = r := Convex.radialExt_of_mem_sphere K' (hψ_norm y)
      have h2 : HasFDerivAt (fun z ↦ h (Convex.radialExt K' (ψ z)))
          (h' r • (fderiv ℝ (Convex.radialExt K') (ψ y)).comp (fderiv ℝ ψ y)) y := by
        have hhd : HasDerivAt h (h' r) (Convex.radialExt K' (ψ y)) := by
          rw [heq]; exact hh_deriv r (hIcc_sub (hρ_bounds u))
        exact hhd.comp_hasFDerivAt y h1
      have h3 : HasFDerivAt (fun z ↦ h (Convex.radialExt K' (ψ z)) • ψ z)
          (h (Convex.radialExt K' (ψ y)) • fderiv ℝ ψ y +
            (h' r • (fderiv ℝ (Convex.radialExt K') (ψ y)).comp (fderiv ℝ ψ y)).smulRight (ψ y))
          y :=
        h2.smul (hψ_diff y).hasFDerivAt
      rw [hφ_eq_ext, h3.fderiv, heq, add_comm]
    have hφ_lin : (fderiv ℝ φ y : W →ₗ[ℝ] E) =
        LinearMap.smulRight
            ((innerSL ℝ (h' r • g)).toLinearMap.comp (fderiv ℝ ψ y : W →ₗ[ℝ] E)) (u : E) +
          h r • (fderiv ℝ ψ y : W →ₗ[ℝ] E) := by
      rw [hφ_fderiv]; apply LinearMap.ext; intro ξ
      change (h' r * fderiv ℝ (Convex.radialExt K') (ψ y) (fderiv ℝ ψ y ξ)) • ψ y +
        h r • fderiv ℝ ψ y ξ = ⟪h' r • g, fderiv ℝ ψ y ξ⟫ • (u : E) + h r • fderiv ℝ ψ y ξ
      rw [inner_smul_left, ← InnerProductSpace.toDual_symm_apply]; rfl
    have hnormDet_φ : (fderiv ℝ φ y).normDet =
        h r ^ (n - 2) *
          Real.sqrt (h r ^ 2 + h' r ^ 2 * ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2) *
          (fderiv ℝ ψ y).normDet := by
      have h1 := normDet_radial_tangent (u := (u : E)) (g := h' r • g) (hψ_norm y) hgu hr_pos
        (fderiv ℝ ψ y : W →ₗ[ℝ] E) (hψ_orth y) hW_pos hdim_sum
      rw [← hφ_lin, hW_dim, show n - 1 - 1 = n - 2 by omega, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs, LinearIsometryEquiv.norm_map] at h1
      exact h1
    have hnorm_φ : ‖φ y‖ = h r := by
      change ‖h r • ψ y‖ = h r
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hψ_norm y, mul_one]
    have hG_val : G (ψ y) = ENNReal.ofReal (w (h r) ^ (n - 1) * h r ^ (n - 2) *
        Real.sqrt (h r ^ 2 + h' r ^ 2 * ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2)) := by
      have hmem : ψ y ∈ Metric.sphere (0 : E) 1 := stereoInvFunAux_mem hv y.property
      simp only [G, hmem, ↓reduceDIte]; rfl
    have hfac_nn : 0 ≤ h r ^ (n - 2) *
        Real.sqrt (h r ^ 2 + h' r ^ 2 * ‖fderiv ℝ (Convex.radialExt K') (u : E)‖ ^ 2) *
        (fderiv ℝ ψ y).normDet :=
      mul_nonneg (mul_nonneg (pow_nonneg hr_pos.le _) (Real.sqrt_nonneg _))
        (fderiv ℝ ψ y).normDet_nonneg
    rw [hnormDet_φ, hnorm_φ, hG_val,
      ← ENNReal.ofReal_mul (fderiv ℝ ψ y).normDet_nonneg,
      ← ENNReal.ofReal_mul hfac_nn]
    congr 1; ring
  let v : E := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv : ‖v‖ = 1 := by rw [PiLp.norm_single]; simp
  have hvneg : v ≠ -v := fun h ↦ by
    have h2 := congrArg (‖· + v‖) h
    simp only [neg_add_cancel, norm_zero, ← two_smul ℝ v, norm_smul, hv] at h2; norm_num at h2
  let t : Set (Metric.sphere (0 : E) 1) := {u | (u : E) = v}
  have ht : MeasurableSet t := measurableSet_eq_fun measurable_subtypeVal measurable_const
  have hunion : range Φ = Φ '' t ∪ Φ '' tᶜ := by
    rw [← image_union, union_compl_self, image_univ]
  have hdisj : Disjoint (Φ '' t) (Φ '' tᶜ) :=
    disjoint_image_of_injective hΦ_inj disjoint_compl_right
  have hmeas_tc : MeasurableSet (Φ '' tᶜ) := by
    have hclosed_t : IsClosed (Φ '' t) :=
      ((isClosed_eq continuous_subtypeVal continuous_const).isCompact.image
        hΦ_lip.continuous).isClosed
    have hclosed_r : IsClosed (range Φ) := by
      rw [← image_univ]
      exact (isCompact_univ.image hΦ_lip.continuous).isClosed
    have hdiff : Φ '' tᶜ = range Φ \ Φ '' t := by
      rw [hunion, union_sdiff_left, sdiff_eq_left.mpr hdisj.symm]
    rw [hdiff]; exact hclosed_r.measurableSet.diff hclosed_t.measurableSet
  rw [hunion, lintegral_union hmeas_tc hdisj,
    hchart (v := -v) (by simpa using hv) ht (fun u hu ↦ hu.symm ▸ hvneg),
    hchart hv ht.compl (fun u hu ↦ hu), lintegral_add_compl _ ht]

end SpaceForm
