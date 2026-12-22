/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Bilinear Extensions on Completed Projective Tensor Products

This module establishes seminorm boundedness for jointly continuous bilinear maps between
polynormable locally convex spaces, continuous right bilinear parameter maps on
`LocallyConvex.CompletedProjectiveTensor`, and universal continuous linear extensions
`CompletedProjectiveTensor.liftOfBound` and `CompletedProjectiveTensor.liftContinuous`.

## Main declarations

- `LocallyConvex.bilinear_seminorm_bound_of_continuous`: every continuous seminorm of a jointly
  continuous bilinear map between polynormable spaces is bounded by a product of continuous
  seminorms.
- `LocallyConvex.CompletedProjectiveTensor.continuous_map_right_bilinear`: joint continuity of
  `(z, y) ↦ CompletedProjectiveTensor.map id (B y) z` for a jointly continuous family `B`.
- `LocallyConvex.CompletedProjectiveTensor.liftOfBound`: universal continuous linear extension of
  a seminorm-bounded bilinear map.
- `LocallyConvex.CompletedProjectiveTensor.liftContinuous`: universal continuous linear extension
  of a jointly continuous bilinear map between polynormable spaces.

## References

* Anar Dosi, *Taylor spectrum of a Banach module over the quantum plane*, arXiv:2412.04824
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology UniformSpace
open scoped NNReal TensorProduct

namespace LocallyConvex

section

private lemma exists_seminorm_scale_lt_one {𝕜 : Type*} [NormedField 𝕜] {c : 𝕜}
    (hc : 1 < ‖c‖) {t : ℝ} (ht : 0 < t) :
    ∃ s : 𝕜, s ≠ 0 ∧ ‖s‖ * t < 1 ∧ ‖s‖⁻¹ ≤ ‖c‖ * t := by
  classical
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hc_pos : 0 < ‖c‖ := by linarith
  by_cases ht1 : 1 ≤ t
  · have hex : ∃ k : ℕ, t < ‖c‖ ^ k := pow_unbounded_of_one_lt t hc
    let k := Nat.find hex
    have hk : t < ‖c‖ ^ k := Nat.find_spec hex
    have hk_ne : k ≠ 0 := fun h0 ↦ by simp [h0] at hk; linarith
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hj_le : ‖c‖ ^ j ≤ t := not_lt.mp (Nat.find_min hex (show j < k by omega))
    refine ⟨(c ^ k)⁻¹, inv_ne_zero (pow_ne_zero k hc0), ?_, ?_⟩
    · rw [norm_inv, norm_pow, inv_mul_lt_iff₀ (pow_pos hc_pos k)]
      simpa using hk
    · rw [norm_inv, inv_inv, norm_pow, hj, pow_succ']
      exact mul_le_mul_of_nonneg_left hj_le hc_pos.le
  · have ht_lt : t < 1 := not_le.mp ht1
    have hex : ∃ k : ℕ, t⁻¹ ≤ ‖c‖ ^ k := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt t⁻¹ hc
      exact ⟨k, hk.le⟩
    let k := Nat.find hex
    have hk : t⁻¹ ≤ ‖c‖ ^ k := Nat.find_spec hex
    have hk_ne : k ≠ 0 := fun h0 ↦ by
      rw [h0, pow_zero] at hk
      exact absurd ((one_lt_inv₀ ht).mpr ht_lt) (not_lt.mpr hk)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have hj_lt : ‖c‖ ^ j < t⁻¹ := lt_of_not_ge (Nat.find_min hex (show j < k by omega))
    refine ⟨c ^ j, pow_ne_zero j hc0, ?_, ?_⟩
    · rw [norm_pow]
      exact (mul_lt_mul_of_pos_right hj_lt ht).trans_eq (inv_mul_cancel₀ ht.ne')
    · rw [norm_pow, inv_le_iff_one_le_mul₀ (pow_pos hc_pos j)]
      calc 1 = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
        _ ≤ ‖c‖ ^ k * t := mul_le_mul_of_nonneg_right hk ht.le
        _ = ‖c‖ * t * ‖c‖ ^ j := by rw [hj, pow_succ']; ring

/-- Every continuous seminorm `r` of a jointly continuous bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G`
between polynormable locally convex spaces is bounded by `C * p x * q y` for continuous seminorms
`p` on `E` and `q` on `F`. -/
theorem bilinear_seminorm_bound_of_continuous {𝕜 E F G : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (hB : Continuous (fun z : E × F ↦ B z.1 z.2))
    {r : Seminorm 𝕜 G} (hr : Continuous r) :
    ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (C : ℝ),
      Continuous p ∧ Continuous q ∧ 0 ≤ C ∧ ∀ x y, r (B x y) ≤ C * p x * q y := by
  have hB0 : ContinuousAt (fun z : E × F ↦ B z.1 z.2) ((0 : E), (0 : F)) := hB.continuousAt
  have hpre : (fun z : E × F ↦ B z.1 z.2) ⁻¹' (r.ball 0 1) ∈ 𝓝 ((0 : E), (0 : F)) := by
    refine hB0.preimage_mem_nhds ?_
    have hr0 : B 0 0 = 0 := by simp
    have hball : r.ball 0 1 = r ⁻¹' Metric.ball 0 1 := by
      ext g; simp [Real.norm_of_nonneg (apply_nonneg r g)]
    rw [hball]
    refine (hr.continuousAt.preimage_mem_nhds ?_)
    simpa [hr0] using Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨U, hU, V, hV, hUV⟩ := hpre
  obtain ⟨p, hp, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hU
  obtain ⟨q, hq, hqV⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 F).mem_iff.mp hV
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hunit : ∀ x y, p x < 1 → q y < 1 → r (B x y) < 1 := fun x y hx hy ↦
    (Seminorm.mem_ball_zero r).mp
      (hUV (Set.mk_mem_prod (hpU ((Seminorm.mem_ball_zero p).mpr hx))
        (hqV ((Seminorm.mem_ball_zero q).mpr hy))))
  have hzero_left : ∀ x y, p x = 0 → q y < 1 → r (B x y) = 0 := fun x y hpx hqy ↦ by
    refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (apply_nonneg r _)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r (B x y))⁻¹ hc
    have hlt := hunit (c ^ n • x) y (by simp [map_smul_eq_mul, hpx]) hqy
    rw [map_smul, LinearMap.smul_apply, map_smul_eq_mul, norm_pow] at hlt
    have h1 : 1 < ‖c‖ ^ n * r (B x y) := by
      rwa [inv_lt_iff_one_lt_mul₀ hpos] at hn
    linarith
  have hzero_right : ∀ x y, p x < 1 → q y = 0 → r (B x y) = 0 := fun x y hpx hqy ↦ by
    refine le_antisymm (le_of_not_gt fun hpos ↦ ?_) (apply_nonneg r _)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r (B x y))⁻¹ hc
    have hlt := hunit x (c ^ n • y) hpx (by simp [map_smul_eq_mul, hqy])
    rw [map_smul, map_smul_eq_mul, norm_pow] at hlt
    have h1 : 1 < ‖c‖ ^ n * r (B x y) := by
      rwa [inv_lt_iff_one_lt_mul₀ hpos] at hn
    linarith
  refine ⟨p, q, ‖c‖ ^ 2, hp, hq, by positivity, fun x y ↦ ?_⟩
  rcases eq_or_lt_of_le (apply_nonneg p x) with hpx | hpx <;>
    rcases eq_or_lt_of_le (apply_nonneg q y) with hqy | hqy
  · have h1 := hzero_left x y hpx.symm (by rw [← hqy]; exact zero_lt_one)
    rw [h1, ← hpx, ← hqy]; simp
  · obtain ⟨s, hs0, hsy, _⟩ := exists_seminorm_scale_lt_one hc hqy
    have h1 : r (B x (s • y)) = 0 := hzero_left x (s • y) hpx.symm
      (by simpa [map_smul_eq_mul] using hsy)
    rw [map_smul, map_smul_eq_mul, mul_eq_zero, norm_eq_zero] at h1
    rw [h1.resolve_left hs0, ← hpx]; simp
  · obtain ⟨s, hs0, hsx, _⟩ := exists_seminorm_scale_lt_one hc hpx
    have h1 : r (B (s • x) y) = 0 := hzero_right (s • x) y
      (by simpa [map_smul_eq_mul] using hsx) hqy.symm
    rw [map_smul, LinearMap.smul_apply, map_smul_eq_mul, mul_eq_zero, norm_eq_zero] at h1
    rw [h1.resolve_left hs0, ← hqy]; simp
  · obtain ⟨s₁, hs₁0, hs₁x, hs₁le⟩ := exists_seminorm_scale_lt_one hc hpx
    obtain ⟨s₂, hs₂0, hs₂y, hs₂le⟩ := exists_seminorm_scale_lt_one hc hqy
    have hlt := hunit (s₁ • x) (s₂ • y) (by simpa [map_smul_eq_mul] using hs₁x)
      (by simpa [map_smul_eq_mul] using hs₂y)
    simp only [map_smul, LinearMap.smul_apply, map_smul_eq_mul] at hlt
    have hs₁_pos : 0 < ‖s₁‖ := norm_pos_iff.mpr hs₁0
    have hs₂_pos : 0 < ‖s₂‖ := norm_pos_iff.mpr hs₂0
    calc r (B x y) = (‖s₁‖ * ‖s₂‖)⁻¹ * (‖s₂‖ * (‖s₁‖ * r (B x y))) := by
          field_simp [hs₁_pos.ne', hs₂_pos.ne']
      _ ≤ (‖s₁‖ * ‖s₂‖)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr (mul_nonneg hs₁_pos.le hs₂_pos.le))
      _ = ‖s₁‖⁻¹ * ‖s₂‖⁻¹ := by rw [mul_one, mul_inv]
      _ ≤ (‖c‖ * p x) * (‖c‖ * q y) :=
          mul_le_mul hs₁le hs₂le (inv_nonneg.mpr hs₂_pos.le) (by positivity)
      _ = ‖c‖ ^ 2 * p x * q y := by ring

end

namespace CompletedProjectiveTensor

section

/-- Joint continuity of `(z, y) ↦ CompletedProjectiveTensor.map id (B y) z` for a jointly
continuous family of continuous linear maps `B : Y →ₗ[𝕜] F →L[𝕜] G`. -/
theorem continuous_map_right_bilinear
    {𝕜 E F G Y : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousConstSMul 𝕜 G]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [PolynormableSpace 𝕜 Y]
    [IsTopologicalAddGroup Y]
    (B : Y →ₗ[𝕜] F →L[𝕜] G)
    (hB_cont : Continuous (fun z : Y × F ↦ B z.1 z.2)) :
    Continuous (fun p : CompletedProjectiveTensor 𝕜 E F × Y ↦
      map (ContinuousLinearMap.id 𝕜 E) (B p.2) p.1) := by
  let Blin : Y →ₗ[𝕜] F →ₗ[𝕜] G :=
    { toFun := fun y ↦ (B y).toLinearMap
      map_add' := fun y₁ y₂ ↦ by ext x; simp
      map_smul' := fun c y ↦ by ext x; simp }
  rw [continuous_iff_continuousAt]
  intro ⟨z₀, y₀⟩
  have hws : WithSeminorms (fun pq : {p : Seminorm 𝕜 E // Continuous p} ×
      {q : Seminorm 𝕜 G // Continuous q} ↦ seminorm pq.1.property pq.2.property) :=
    ProjectiveTensor.withSeminorms.completion
  rw [ContinuousAt, hws.tendsto_nhds]
  intro ⟨⟨p, hp⟩, ⟨r, hr⟩⟩ ε hε
  obtain ⟨q₁, q₂, C, hq₁, hq₂, _, hB_le⟩ :=
    bilinear_seminorm_bound_of_continuous Blin hB_cont hr
  have hmap_le : ∀ y : Y, ∀ z : CompletedProjectiveTensor 𝕜 E F,
      seminorm hp hr (map (ContinuousLinearMap.id 𝕜 E) (B y) z) ≤
      (C * q₁ y) * seminorm hp hq₂ z := fun y z ↦ by
    induction z using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_le ((continuous_seminorm hp hr).comp (map _ _).continuous)
        (continuous_const.mul (continuous_seminorm hp hq₂))
    | ih u =>
      rw [map_coe, seminorm_coe, seminorm_coe, ProjectiveTensor.map_apply]
      simpa only [mul_one, one_mul] using
        Seminorm.projectiveTensor_map_le (p₁ := p) (p₂ := p) (q₁ := q₂) (q₂ := r)
          (f := (ContinuousLinearMap.id 𝕜 E).toLinearMap) (g := (B y).toLinearMap)
          (C₁ := 1) (C₂ := C * q₁ y) (fun _ ↦ by simp)
          (fun x ↦ (hB_le y x).trans (by ring_nf; rfl)) u.toTensorProduct
  have htend_y : Tendsto (fun p : CompletedProjectiveTensor 𝕜 E F × Y ↦ q₁ (p.2 - y₀))
      (𝓝 (z₀, y₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : CompletedProjectiveTensor 𝕜 E F × Y ↦ q₁ (p.2 - y₀)) :=
      hq₁.comp (continuous_snd.sub continuous_const)
    simpa using hcont.tendsto (z₀, y₀)
  have htend_z : Tendsto (fun p : CompletedProjectiveTensor 𝕜 E F × Y ↦
      seminorm hp hq₂ (p.1 - z₀)) (𝓝 (z₀, y₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : CompletedProjectiveTensor 𝕜 E F × Y ↦
        seminorm hp hq₂ (p.1 - z₀)) :=
      (continuous_seminorm hp hq₂).comp (continuous_fst.sub continuous_const)
    simpa using hcont.tendsto (z₀, y₀)
  have htend_fix : Tendsto (fun p : CompletedProjectiveTensor 𝕜 E F × Y ↦
      seminorm hp hr (map (ContinuousLinearMap.id 𝕜 E) (B y₀) (p.1 - z₀)))
      (𝓝 (z₀, y₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : CompletedProjectiveTensor 𝕜 E F × Y ↦
        seminorm hp hr (map (ContinuousLinearMap.id 𝕜 E) (B y₀) (p.1 - z₀))) :=
      (continuous_seminorm hp hr).comp
        ((map (ContinuousLinearMap.id 𝕜 E) (B y₀)).continuous.comp
          (continuous_fst.sub continuous_const))
    simpa using hcont.tendsto (z₀, y₀)
  have hsum : Tendsto (fun p : CompletedProjectiveTensor 𝕜 E F × Y ↦
      (C * q₁ (p.2 - y₀)) * seminorm hp hq₂ (p.1 - z₀) +
      seminorm hp hr (map (ContinuousLinearMap.id 𝕜 E) (B y₀) (p.1 - z₀)) +
      (C * q₁ (p.2 - y₀)) * seminorm hp hq₂ z₀)
      (𝓝 (z₀, y₀)) (𝓝 0) := by
    simpa using (((tendsto_const_nhds.mul htend_y).mul htend_z).add htend_fix).add
      ((tendsto_const_nhds.mul htend_y).mul tendsto_const_nhds)
  filter_upwards [hsum.eventually_lt_const hε] with p' hp'
  have hmap_sub :
      map (ContinuousLinearMap.id 𝕜 E) (B (p'.2 - y₀)) =
        map (ContinuousLinearMap.id 𝕜 E) (B p'.2) -
          map (ContinuousLinearMap.id 𝕜 E) (B y₀) :=
    continuousLinearMap_ext fun x y ↦ by
      simp only [map_tmul, ContinuousLinearMap.id_apply, map_sub, sub_apply]
  have hdecomp :
      map (ContinuousLinearMap.id 𝕜 E) (B p'.2) p'.1 -
        map (ContinuousLinearMap.id 𝕜 E) (B y₀) z₀ =
      map (ContinuousLinearMap.id 𝕜 E) (B (p'.2 - y₀)) (p'.1 - z₀) +
      map (ContinuousLinearMap.id 𝕜 E) (B y₀) (p'.1 - z₀) +
      map (ContinuousLinearMap.id 𝕜 E) (B (p'.2 - y₀)) z₀ := by
    rw [hmap_sub]
    simp only [map_sub, sub_apply]
    abel
  change seminorm hp hr _ < ε
  rw [hdecomp]
  have h1 := map_add_le_add (seminorm hp hr)
    (map (ContinuousLinearMap.id 𝕜 E) (B (p'.2 - y₀)) (p'.1 - z₀) +
      map (ContinuousLinearMap.id 𝕜 E) (B y₀) (p'.1 - z₀))
    (map (ContinuousLinearMap.id 𝕜 E) (B (p'.2 - y₀)) z₀)
  have h2 := map_add_le_add (seminorm hp hr)
    (map (ContinuousLinearMap.id 𝕜 E) (B (p'.2 - y₀)) (p'.1 - z₀))
    (map (ContinuousLinearMap.id 𝕜 E) (B y₀) (p'.1 - z₀))
  have h3 := hmap_le (p'.2 - y₀) (p'.1 - z₀)
  have h4 := hmap_le (p'.2 - y₀) z₀
  linarith

end

section

variable {𝕜 E F G : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G] [T2Space G]
  [CompleteSpace G] [PolynormableSpace 𝕜 G]

private noncomputable def preLiftOfBound (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : ∀ r : Seminorm 𝕜 G, Continuous r →
      ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (C : ℝ),
        Continuous p ∧ Continuous q ∧ ∀ x y, r (B x y) ≤ C * p x * q y) :
    ProjectiveTensor 𝕜 E F →L[𝕜] G where
  toLinearMap := (TensorProduct.lift B).comp (ProjectiveTensor.equiv 𝕜 E F).toLinearMap
  cont := by
    refine WithSeminorms.continuous_of_isBounded ProjectiveTensor.withSeminorms
      (PolynormableSpace.withSeminorms 𝕜 G) _ fun ⟨r, hr⟩ ↦ ?_
    obtain ⟨p, q, C, hp, hq, hC⟩ := hB r hr
    let Cnn : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
    refine ⟨{(⟨p, hp⟩, ⟨q, hq⟩)}, Cnn, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul]
    have hB' : ∀ x y, r (B x y) ≤ (Cnn : ℝ) * p x * q y := fun x y ↦
      (hC x y).trans (by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left C 0)
          (mul_nonneg (apply_nonneg p x) (apply_nonneg q y)))
    simpa [Cnn, ProjectiveTensor.seminormFamily_apply] using
      Seminorm.apply_lift_le_mul_projectiveTensor p q r B hB' u.toTensorProduct

/-- Universal continuous linear extension of a `𝕜`-bilinear map `B : E →ₗ[𝕜] F →ₗ[𝕜] G`
bounded in every continuous seminorm on `G`, to `CompletedProjectiveTensor 𝕜 E F →L[𝕜] G`. -/
noncomputable def liftOfBound (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : ∀ r : Seminorm 𝕜 G, Continuous r →
      ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (C : ℝ),
        Continuous p ∧ Continuous q ∧ ∀ x y, r (B x y) ≤ C * p x * q y) :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] G :=
  let _ : ContinuousSMul 𝕜 G := (PolynormableSpace.withSeminorms 𝕜 G).continuousSMul
  have _ : UniformContinuousConstSMul 𝕜 G := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  (preLiftOfBound B hB).fromCompletion

/-- Evaluation of `CompletedProjectiveTensor.liftOfBound B hB` on pure tensors. -/
@[grind =] theorem liftOfBound_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : ∀ r : Seminorm 𝕜 G, Continuous r →
      ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (C : ℝ),
        Continuous p ∧ Continuous q ∧ ∀ x y, r (B x y) ≤ C * p x * q y)
    (x : E) (y : F) :
    liftOfBound B hB (tmul 𝕜 E F x y) = B x y := by
  let _ : ContinuousSMul 𝕜 G := (PolynormableSpace.withSeminorms 𝕜 G).continuousSMul
  have _ : UniformContinuousConstSMul 𝕜 G := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  change (preLiftOfBound B hB).fromCompletion (ProjectiveTensor.tmul 𝕜 E F x y :
    CompletedProjectiveTensor 𝕜 E F) = B x y
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  simp [preLiftOfBound]

/-- Uniqueness of continuous linear extensions from pure tensors in
`CompletedProjectiveTensor 𝕜 E F`. -/
theorem liftOfBound_unique (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : ∀ r : Seminorm 𝕜 G, Continuous r →
      ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (C : ℝ),
        Continuous p ∧ Continuous q ∧ ∀ x y, r (B x y) ≤ C * p x * q y)
    {g : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G}
    (hg : ∀ x y, g (tmul 𝕜 E F x y) = B x y) :
    g = liftOfBound B hB :=
  continuousLinearMap_ext fun x y ↦ by rw [hg, liftOfBound_tmul]

end

section

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G] [T2Space G]
  [CompleteSpace G] [PolynormableSpace 𝕜 G]

/-- Universal continuous linear extension of a jointly continuous `𝕜`-bilinear map
`B : E →ₗ[𝕜] F →ₗ[𝕜] G` between polynormable spaces to `CompletedProjectiveTensor 𝕜 E F →L[𝕜] G`.
-/
noncomputable def liftContinuous (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun z : E × F ↦ B z.1 z.2)) :
    CompletedProjectiveTensor 𝕜 E F →L[𝕜] G :=
  liftOfBound B fun _ hr ↦
    let ⟨p, q, C, hp, hq, _, hle⟩ := bilinear_seminorm_bound_of_continuous B hB hr
    ⟨p, q, C, hp, hq, hle⟩

/-- Evaluation of `CompletedProjectiveTensor.liftContinuous B hB` on pure tensors. -/
@[grind =] theorem liftContinuous_tmul (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun z : E × F ↦ B z.1 z.2)) (x : E) (y : F) :
    liftContinuous B hB (tmul 𝕜 E F x y) = B x y :=
  liftOfBound_tmul B _ x y

/-- Uniqueness of `CompletedProjectiveTensor.liftContinuous`. -/
theorem liftContinuous_unique (B : E →ₗ[𝕜] F →ₗ[𝕜] G)
    (hB : Continuous (fun z : E × F ↦ B z.1 z.2))
    {g : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G}
    (hg : ∀ x y, g (tmul 𝕜 E F x y) = B x y) :
    g = liftContinuous B hB :=
  liftOfBound_unique B _ hg

end

end CompletedProjectiveTensor

end LocallyConvex
