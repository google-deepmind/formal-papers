module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.InnerParallel.Basic
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Zonoid.AffineZonoid
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
import PaperLib.Geometry.Convex.Tomography.CauchySurfaceArea
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.ParallelVolume
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Planar Cauchy Perimeter, Steiner Formulas, Inner-Parallel Concavity, and Bonnesen's Inequality

Planar Cauchy perimeter `ConvexBody.planarCauchyPerimeter` and its Minkowski linearity, homogeneity,
monotonicity, Hausdorff Lipschitz bound, and evaluation on singletons, segments
(`ConvexBody.segment`), and closed disks; planar Steiner perimeter and area formulas for outer
parallel bodies; strict decrease and concavity of planar inner-parallel boundary lengths together
with continuity, strict decrease, and convexity of planar inner-parallel areas; and Bonnesen's
planar inradius inequality with closed-disk isoperimetric equality rigidity.

## Main declarations

- `ConvexBody.planarCauchyPerimeter`: planar Cauchy support-function perimeter, with
  `ConvexBody.planarCauchyPerimeter_eq_half_integral_width`,
  `ConvexBody.planarCauchyPerimeter_nonneg`, `ConvexBody.planarCauchyPerimeter_add`,
  `ConvexBody.planarCauchyPerimeter_smul`, `ConvexBody.planarCauchyPerimeter_mono`,
  `ConvexBody.abs_planarCauchyPerimeter_sub_le`,
  `ConvexBody.abs_planarCauchyPerimeter_sub_le_hausdorffDist`,
  `ConvexBody.planarCauchyPerimeter_singleton`, `ConvexBody.planarCauchyPerimeter_segment`,
  `ConvexBody.planarCauchyPerimeter_closedBall`,
  `ConvexBody.planarCauchyPerimeter_eq_perimeter_toReal_of_nonempty_interior`,
  `ConvexBody.planarCauchyPerimeter_eq_frontier_of_nonempty_interior`,
  `ConvexBody.frontier_le_planarCauchyPerimeter`.
- Planar Steiner perimeter and area formulas:
  `ConvexBody.planarCauchyPerimeter_add_smul_unitClosedBall`,
  `ConvexBody.frontier_add_smul_closedBall_planar`,
  `ConvexBody.volume_real_add_smul_closedBall_planar`.
- Planar inner-parallel perimeter and area profiles:
  `Convex.planarCauchyPerimeter_innerParallel_add_two_pi_le`,
  `Convex.frontier_innerParallel_add_two_pi_le_planar`,
  `Convex.strictAntiOn_frontier_innerParallel_planar`,
  `Convex.antitoneOn_frontier_innerParallel_planar`,
  `Convex.concaveOn_frontier_innerParallel_planar`,
  `Convex.continuousOn_volume_real_innerParallel_planar`,
  `Convex.strictAntiOn_volume_real_innerParallel_planar`,
  `Convex.convexOn_volume_real_innerParallel_planar`.
- Bonnesen's planar inradius inequality, deficit bound, disk rigidity, and witnesses:
  `Convex.planar_bonnesen_inradius_le`, `Convex.planar_bonnesen_deficit_le`,
  `Convex.planar_isoperimetric_eq_iff_exists_closedBall`,
  `Convex.bonnesen_unitDisk_witness_planar`, `Convex.bonnesen_square_strict_witness_planar`,
  `ConvexBody.frontier_lt_planarCauchyPerimeter_segment_witness`.

## References

* Kostiantyn Drach, Kateryna Tatarko, *Stability of reverse isoperimetric inequalities in the
  plane: Area, Cheeger, and inradius*, arXiv:2410.06096 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Planar Cauchy Perimeter Linearity and Steiner Formulas -/

namespace ConvexBody

section SegmentModule
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma image_affine_Icc_eq_segment {a b : ℝ} (hab : a ≤ b) (p ξ : V) :
    (fun t : ℝ ↦ p + t • ξ) '' Set.Icc a b = _root_.segment ℝ (p + a • ξ) (p + b • ξ) := by
  rw [segment_eq_image ℝ]; ext z; simp only [mem_image]; constructor
  · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm htb hta]⟩
    · have hba : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      refine ⟨(t - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have h1 : 1 - (t - a) / (b - a) = (b - t) / (b - a) := by field_simp [hba]; ring
      have h2 : ((b - t) / (b - a)) * a + ((t - a) / (b - a)) * b = t := by field_simp [hba]; ring
      have hs1 : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp [hba]; ring
      rw [h1, smul_add, smul_add, smul_smul, smul_smul]
      calc ((b - t) / (b - a)) • p + (((b - t) / (b - a)) * a) • ξ +
            (((t - a) / (b - a)) • p + (((t - a) / (b - a)) * b) • ξ)
          = ((b - t) / (b - a) + (t - a) / (b - a)) • p +
              (((b - t) / (b - a)) * a + ((t - a) / (b - a)) * b) • ξ := by
            rw [add_smul, add_smul]; abel
        _ = p + t • ξ := by rw [hs1, one_smul, h2]
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    refine ⟨(1 - θ) * a + θ * b, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [smul_add, smul_add, smul_smul, smul_smul]
    exact (calc ((1 - θ) • p + ((1 - θ) * a) • ξ) + (θ • p + (θ * b) • ξ)
        = ((1 - θ) + θ) • p + ((1 - θ) * a + θ * b) • ξ := by rw [add_smul, add_smul]; abel
      _ = p + ((1 - θ) * a + θ * b) • ξ := by rw [sub_add_cancel, one_smul]).symm
end SegmentModule

section PlanarSteiner
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private lemma volume_real_unitBall_finTwo : volume.real (Metric.ball (0 : E₂) 1) = Real.pi := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; simp

private lemma toSphere_real_univ_finTwo :
    (volume : Measure E₂).toSphere.real Set.univ = 2 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, volume_real_unitBall_finTwo]
  norm_num

private lemma integral_zero_linear (a b t : ℝ) :
    ∫ s in (0 : ℝ)..t, (a + b * s) = t * a + b / 2 * t ^ 2 := by
  have hcont : Continuous (fun s : ℝ ↦ a + b * s) :=
    continuous_const.add (continuous_const.mul continuous_id)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ s * a + b / 2 * s ^ 2)
    (fun s _ ↦ ?_) (hcont.intervalIntegrable 0 t)).trans (by ring)
  exact (((hasDerivAt_id s).mul_const a).add
    ((hasDerivAt_pow 2 s).const_mul (b / 2))).congr_deriv (by push_cast; ring)

private lemma continuous_innerSupportFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : ConvexBody E) : Continuous A.innerSupportFun := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (A : Set E)), A.sSup_norm_image_nonneg⟩
      A.supportFun := LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact A.abs_supportFun_sub_le f g
  exact (funext A.innerSupportFun_eq_supportFun_toDual) ▸
    hlip.continuous.comp (InnerProductSpace.toDual ℝ E).continuous

private lemma integrable_sphere_of_continuous {f : E₂ → ℝ} (hf : Continuous f) :
    Integrable (fun u : S₁ ↦ f (u : E₂)) (volume : Measure E₂).toSphere := by
  have : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E₂) 1)
  exact (hf.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_toSphere_comp_linearIsometryEquiv (T : E₂ ≃ₗᵢ[ℝ] E₂) (f : E₂ → ℝ) :
    ∫ u : S₁, f (T (u : E₂)) ∂(volume : Measure E₂).toSphere =
      ∫ u : S₁, f (u : E₂) ∂(volume : Measure E₂).toSphere := by
  let g : S₁ → S₁ := Subtype.map T fun _ hx ↦ by simpa using hx
  have hg_mp : MeasurePreserving g (volume : Measure E₂).toSphere (volume : Measure E₂).toSphere :=
    ⟨T.continuous.measurable.subtype_map _,
      by rw [T.map_toSphere volume, T.measurePreserving.map_eq]⟩
  let gH : S₁ ≃ₜ S₁ :=
    ⟨⟨g, Subtype.map T.symm fun _ hx ↦ by simpa using hx,
      fun u ↦ Subtype.ext (T.symm_apply_apply u.val), fun u ↦ Subtype.ext
          (T.apply_symm_apply u.val)⟩,
      (T.continuous.comp continuous_subtypeVal).subtype_mk _,
      (T.symm.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  exact hg_mp.integral_comp gH.measurableEmbedding (fun u : S₁ ↦ f (u : E₂))

/-- The planar Cauchy perimeter $P_{\mathrm{C}}(A) = \int_{\mathbb{S}^1} h_A(u)\,d\sigma(u)$. -/
@[expose] def planarCauchyPerimeter (A : ConvexBody E₂) : ℝ :=
  ∫ u : S₁, A.innerSupportFun (u : E₂) ∂(volume : Measure E₂).toSphere

/-- Definitional unfolding of `ConvexBody.planarCauchyPerimeter`. -/
theorem planarCauchyPerimeter_def (A : ConvexBody E₂) : A.planarCauchyPerimeter =
    ∫ u : S₁, A.innerSupportFun (u : E₂) ∂(volume : Measure E₂).toSphere := rfl

/-- Width integral formula $P_{\mathrm{C}}(A) = \frac{1}{2}\int_{\mathbb{S}^1} w_A(u)\,d\sigma$. -/
theorem planarCauchyPerimeter_eq_half_integral_width (A : ConvexBody E₂) :
    A.planarCauchyPerimeter =
      (1 / 2 : ℝ) * ∫ u : S₁, A.width (InnerProductSpace.toDual ℝ E₂ (u : E₂))
        ∂(volume : Measure E₂).toSphere := by
  have hneg : ∫ u : S₁, A.innerSupportFun (-(u : E₂)) ∂(volume : Measure E₂).toSphere =
      A.planarCauchyPerimeter :=
    integral_toSphere_comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ) A.innerSupportFun
  have hw : (fun u : S₁ ↦ A.width (InnerProductSpace.toDual ℝ E₂ (u : E₂))) =
      fun u : S₁ ↦ A.innerSupportFun (u : E₂) + A.innerSupportFun (-(u : E₂)) := by
    ext u; rw [width_def, ← map_neg, ← A.innerSupportFun_eq_supportFun_toDual,
      ← A.innerSupportFun_eq_supportFun_toDual]
  have h1 : Integrable (fun u : S₁ ↦ A.innerSupportFun (u : E₂)) (volume : Measure E₂).toSphere :=
    integrable_sphere_of_continuous (continuous_innerSupportFun A)
  have h2 : Integrable (fun u : S₁ ↦ A.innerSupportFun (-(u : E₂)))
      (volume : Measure E₂).toSphere :=
    integrable_sphere_of_continuous ((continuous_innerSupportFun A).comp continuous_neg)
  rw [hw, integral_add h1 h2, hneg, ← planarCauchyPerimeter_def]; ring

/-- Planar Cauchy perimeter is nonnegative for every `A : ConvexBody ℝ²`. -/
theorem planarCauchyPerimeter_nonneg (A : ConvexBody E₂) : 0 ≤ A.planarCauchyPerimeter := by
  rw [planarCauchyPerimeter_eq_half_integral_width]
  exact mul_nonneg (by positivity) (integral_nonneg fun u ↦ A.width_nonneg _)

/-- Minkowski additivity of `planarCauchyPerimeter`. -/
@[simp, grind =] theorem planarCauchyPerimeter_add (A B : ConvexBody E₂) :
    (A + B).planarCauchyPerimeter = A.planarCauchyPerimeter + B.planarCauchyPerimeter := by
  rw [planarCauchyPerimeter_def, planarCauchyPerimeter_def, planarCauchyPerimeter_def]
  have hadd : (fun u : S₁ ↦ (A + B).innerSupportFun (u : E₂)) =
      fun u : S₁ ↦ A.innerSupportFun (u : E₂) + B.innerSupportFun (u : E₂) := by
    ext u; simp only [innerSupportFun_eq_supportFun_toDual, supportFun_add]
  have h1 : Integrable (fun u : S₁ ↦ A.innerSupportFun (u : E₂)) (volume : Measure E₂).toSphere :=
    integrable_sphere_of_continuous (continuous_innerSupportFun A)
  have h2 : Integrable (fun u : S₁ ↦ B.innerSupportFun (u : E₂)) (volume : Measure E₂).toSphere :=
    integrable_sphere_of_continuous (continuous_innerSupportFun B)
  rw [hadd, integral_add h1 h2]

/-- Nonnegative scalar homogeneity of `planarCauchyPerimeter` (`0 ≤ c`). -/
theorem planarCauchyPerimeter_smul {c : ℝ} (hc : 0 ≤ c) (A : ConvexBody E₂) :
    (c • A).planarCauchyPerimeter = c * A.planarCauchyPerimeter := by
  rw [planarCauchyPerimeter_def, planarCauchyPerimeter_def]
  have hsmul : (fun u : S₁ ↦ (c • A).innerSupportFun (u : E₂)) =
      fun u : S₁ ↦ c * A.innerSupportFun (u : E₂) := by
    ext u; rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg hc,
      ← innerSupportFun_eq_supportFun_toDual]
  rw [hsmul, integral_const_mul]

/-- Inclusion monotonicity of `planarCauchyPerimeter`. -/
theorem planarCauchyPerimeter_mono {A B : ConvexBody E₂} (hAB : (A : Set E₂) ⊆ B) :
    A.planarCauchyPerimeter ≤ B.planarCauchyPerimeter := by
  rw [planarCauchyPerimeter_def, planarCauchyPerimeter_def]
  refine integral_mono (integrable_sphere_of_continuous (continuous_innerSupportFun A))
    (integrable_sphere_of_continuous (continuous_innerSupportFun B)) fun u ↦ ?_
  rw [innerSupportFun_eq_supportFun_toDual, innerSupportFun_eq_supportFun_toDual]
  exact (coe_subset_iff_forall_supportFun_le.mp hAB) _

/-- Hausdorff Lipschitz continuity:
`|A.planarCauchyPerimeter - B.planarCauchyPerimeter| ≤ 2 * π * dist A B`. -/
theorem abs_planarCauchyPerimeter_sub_le (A B : ConvexBody E₂) :
    |A.planarCauchyPerimeter - B.planarCauchyPerimeter| ≤ 2 * Real.pi * dist A B := by
  have hA := integrable_sphere_of_continuous (continuous_innerSupportFun A)
  have hB := integrable_sphere_of_continuous (continuous_innerSupportFun B)
  have hpt : ∀ u : S₁, |A.innerSupportFun (u : E₂) - B.innerSupportFun (u : E₂)| ≤ dist A B := by
    intro u
    rw [innerSupportFun_eq_supportFun_toDual, innerSupportFun_eq_supportFun_toDual,
      dist_eq_sSup_closedBall_abs_supportFun_sub]
    have hmem : InnerProductSpace.toDual ℝ E₂ (u : E₂) ∈
        Metric.closedBall (0 : StrongDual ℝ E₂) 1 := by
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere u]
    have hcpt : IsCompact ((fun f : Metric.closedBall (0 : StrongDual ℝ E₂) 1 ↦
        |A.supportFun f.val - B.supportFun f.val|) '' Set.univ) :=
      isCompact_univ.image ((A.continuous_supportFun_closedBall.sub
        B.continuous_supportFun_closedBall).abs)
    have hsub : ((fun f : StrongDual ℝ E₂ ↦ |A.supportFun f - B.supportFun f|) ''
        Metric.closedBall 0 1) ⊆
        (fun f : Metric.closedBall (0 : StrongDual ℝ E₂) 1 ↦
          |A.supportFun f.val - B.supportFun f.val|) '' Set.univ :=
      fun _ ⟨f, hf, hEq⟩ ↦ ⟨⟨f, hf⟩, trivial, hEq⟩
    exact le_csSup (hcpt.bddAbove.mono hsub) ⟨_, hmem, rfl⟩
  calc |A.planarCauchyPerimeter - B.planarCauchyPerimeter|
      = |∫ u : S₁, (A.innerSupportFun (u : E₂) - B.innerSupportFun (u : E₂))
          ∂(volume : Measure E₂).toSphere| := by
        rw [planarCauchyPerimeter_def, planarCauchyPerimeter_def, ← integral_sub hA hB]
    _ ≤ ∫ u : S₁, |A.innerSupportFun (u : E₂) - B.innerSupportFun (u : E₂)|
          ∂(volume : Measure E₂).toSphere := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun u : S₁ ↦ A.innerSupportFun (u : E₂) - B.innerSupportFun (u : E₂))
    _ ≤ ∫ _ : S₁, dist A B ∂(volume : Measure E₂).toSphere :=
        integral_mono (hA.sub hB).abs (integrable_const (dist A B)) hpt
    _ = 2 * Real.pi * dist A B := by rw [integral_const, smul_eq_mul, toSphere_real_univ_finTwo]

/-- Set-level `Metric.hausdorffDist` form of `abs_planarCauchyPerimeter_sub_le`. -/
theorem abs_planarCauchyPerimeter_sub_le_hausdorffDist (A B : ConvexBody E₂) :
    |A.planarCauchyPerimeter - B.planarCauchyPerimeter| ≤
      2 * Real.pi * Metric.hausdorffDist (A : Set E₂) (B : Set E₂) := by
  rw [hausdorffDist_coe]; exact abs_planarCauchyPerimeter_sub_le A B

/-- A singleton `{p}` in `ℝ²` has zero planar Cauchy perimeter. -/
@[simp, grind =] theorem planarCauchyPerimeter_singleton (p : E₂) :
    (singleton p).planarCauchyPerimeter = 0 := by
  rw [planarCauchyPerimeter_eq_half_integral_width]
  have hw0 : ∀ u : S₁, (singleton p).width (InnerProductSpace.toDual ℝ E₂ (u : E₂)) = 0 :=
    fun u ↦ by
      have hsup : ∀ f : StrongDual ℝ E₂, (singleton p).supportFun f = f p := fun f ↦ by
        rw [supportFun_def, coe_singleton, image_singleton, csSup_singleton]
      rw [width_def, hsup, hsup, neg_apply, add_neg_cancel]
  simp [hw0]

private lemma planarCauchyPerimeter_symmSegment (v : E₂) :
    (symmSegment v).planarCauchyPerimeter = 4 * ‖v‖ := by
  have hfn : (fun u : S₁ ↦ (symmSegment v).innerSupportFun (u : E₂)) =
      fun u : S₁ ↦ |⟪(u : E₂), v⟫| := funext fun u ↦ by
    rw [innerSupportFun_symmSegment, real_inner_comm]
  rw [planarCauchyPerimeter_def, hfn, integral_abs_inner_toSphere v,
    show (2 : ℕ) - 1 = 1 by rfl, unitBallVol_one]; ring

/-- A line segment `[x, y]` in `ℝ²` has planar Cauchy perimeter `2 * dist x y`. -/
@[simp, grind =] theorem planarCauchyPerimeter_segment (x y : E₂) :
    (segment x y).planarCauchyPerimeter = 2 * dist x y := by
  set m : E₂ := (1 / 2 : ℝ) • (x + y); set v : E₂ := (1 / 2 : ℝ) • (y - x)
  have hdecomp : segment x y = singleton m + symmSegment v := ConvexBody.ext <| by
    rw [coe_segment, coe_add, coe_singleton, coe_symmSegment]
    have himg : ({m} : Set E₂) + (fun t : ℝ ↦ t • v) '' Set.Icc (-1 : ℝ) 1 =
        (fun t : ℝ ↦ m + t • v) '' Set.Icc (-1 : ℝ) 1 := by
      ext z; simp only [Set.mem_add, mem_singleton_iff, mem_image]; constructor
      · rintro ⟨_, rfl, _, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨m, rfl, t • v, ⟨t, ht, rfl⟩, rfl⟩
    rw [himg, image_affine_Icc_eq_segment (by norm_num : (-1 : ℝ) ≤ 1) m v]
    have hx : m + (-1 : ℝ) • v = x := by ext i; fin_cases i <;> simp [m, v] <;> ring
    have hy : m + (1 : ℝ) • v = y := by ext i; fin_cases i <;> simp [m, v] <;> ring
    rw [hx, hy]
  rw [hdecomp, planarCauchyPerimeter_add, planarCauchyPerimeter_singleton, zero_add,
    planarCauchyPerimeter_symmSegment]; dsimp only [v]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm y x]; ring

/-- A closed disk `closedBall x₀ hr` (`r ≥ 0`) in `ℝ²` has planar Cauchy perimeter `2 * π * r`. -/
@[simp, grind =] theorem planarCauchyPerimeter_closedBall (x₀ : E₂) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x₀ _ hr).planarCauchyPerimeter = 2 * Real.pi * r := by
  rw [planarCauchyPerimeter_eq_half_integral_width]
  have hw : (fun u : S₁ ↦ (closedBall x₀ _ hr).width (InnerProductSpace.toDual ℝ E₂ (u : E₂))) =
      fun _ ↦ 2 * r := by
    ext u; rw [width_closedBall, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere u, mul_one]
  rw [hw, integral_const, smul_eq_mul, toSphere_real_univ_finTwo]; ring

private lemma image_inner_eq_Icc (A : ConvexBody E₂) (w : E₂) :
    (fun x : E₂ ↦ ⟪x, w⟫) '' (A : Set E₂) =
      Set.Icc (-A.innerSupportFun (-w)) (A.innerSupportFun w) := by
  obtain ⟨x_min, hx_min, hmin_eq⟩ := A.exists_mem_inner_eq_innerSupportFun (-w)
  obtain ⟨x_max, hx_max, hmax_eq⟩ := A.exists_mem_inner_eq_innerSupportFun w
  have hconn : Convex ℝ ((fun x : E₂ ↦ ⟪x, w⟫) '' (A : Set E₂)) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, A.convex hx hy ha hb hab, by simp [inner_add_left, real_inner_smul_left]⟩
  refine Subset.antisymm (fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ ⟨?_, A.inner_le_innerSupportFun w hx⟩) ?_
  · have h := A.inner_le_innerSupportFun (-w) hx; rw [inner_neg_right] at h; linarith
  · refine hconn.ordConnected.out ⟨x_min, hx_min, ?_⟩ ⟨x_max, hx_max, hmax_eq⟩
    rw [inner_neg_right] at hmin_eq; linarith

/-- When `A : ConvexBody ℝ²` has nonempty interior, its planar Cauchy perimeter coincides with its
De Giorgi perimeter `(TauCeti.perimeter volume ⊤ A).toReal`. -/
theorem planarCauchyPerimeter_eq_perimeter_toReal_of_nonempty_interior (A : ConvexBody E₂)
    (hAi : (interior (A : Set E₂)).Nonempty) :
    A.planarCauchyPerimeter = (TauCeti.perimeter volume ⊤ (A : Set E₂)).toReal := by
  have hcsa := A.cauchySurfaceAreaFormula hAi
  rw [finrank_euclideanSpace_fin, show 2 - 1 = 1 by rfl, ← unitBallVol_def, unitBallVol_one] at hcsa
  have hfn : (fun u : S₁ ↦ A.projArea (u : E₂)) =
      fun u : S₁ ↦ A.width (InnerProductSpace.toDual ℝ E₂ (planarRot90 (u : E₂))) := by
    ext u; rw [A.projArea_eq_innerWidth_planarRot90, innerWidth_def,
      A.innerSupportFun_eq_supportFun_toDual, A.innerSupportFun_eq_supportFun_toDual,
      map_neg, ← width_def]
  rw [hcsa, hfn, integral_toSphere_comp_linearIsometryEquiv planarRot90
      (fun w ↦ A.width (InnerProductSpace.toDual ℝ E₂ w)),
    planarCauchyPerimeter_eq_half_integral_width]; ring

/-- When `A : ConvexBody ℝ²` has nonempty interior, its planar Cauchy perimeter equals
`(μHE[1] (frontier A)).toReal`. -/
theorem planarCauchyPerimeter_eq_frontier_of_nonempty_interior (A : ConvexBody E₂)
    (hAi : (interior (A : Set E₂)).Nonempty) :
    A.planarCauchyPerimeter = (μHE[1] (frontier (A : Set E₂))).toReal := by
  rw [planarCauchyPerimeter_eq_perimeter_toReal_of_nonempty_interior A hAi,
    A.convex.perimeter_eq_euclideanHausdorffMeasure_frontier_of_nonempty_interior hAi,
    finrank_euclideanSpace_fin]

/-- For every `A : ConvexBody ℝ²`, `(μHE[1] (frontier A)).toReal ≤ A.planarCauchyPerimeter`. -/
theorem frontier_le_planarCauchyPerimeter (A : ConvexBody E₂) :
    (μHE[1] (frontier (A : Set E₂))).toReal ≤ A.planarCauchyPerimeter := by
  rcases (interior (A : Set E₂)).eq_empty_or_nonempty with hempty | hAi
  · obtain ⟨ξ, hξ_mem, hproj0⟩ :=
      A.exists_projArea_eq_zero_of_interior_eq_empty (by rw [finrank_euclideanSpace_fin]) hempty
    have hξ : ‖ξ‖ = 1 := norm_eq_of_mem_sphere ⟨ξ, hξ_mem⟩
    have hξ_sq : ξ 0 ^ 2 + ξ 1 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq ξ; rw [hξ, one_pow, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h.symm
    set v : E₂ := planarRot90 ξ; set c : ℝ := A.innerSupportFun v
    have hwidth0 : c + A.innerSupportFun (-v) = 0 := by
      have hw := A.projArea_eq_innerWidth_planarRot90 ξ
      rwa [hproj0, innerWidth_def, eq_comm] at hw
    have hc_eq : ∀ x ∈ A, ⟪x, v⟫ = c := fun x hx ↦ by
      have h2 := A.inner_le_innerSupportFun (-v) hx
      rw [inner_neg_right] at h2; linarith [A.inner_le_innerSupportFun v hx]
    have hexpand : ∀ x : E₂, ⟪x, ξ⟫ • ξ + ⟪x, v⟫ • v = x := fun x ↦ by
      have hi1 : ⟪x, ξ⟫ = x 0 * ξ 0 + x 1 * ξ 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
      have hi2 : ⟪x, v⟫ = -(x 0 * ξ 1) + x 1 * ξ 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [v, mul_comm]
      rw [hi1, hi2]; ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v,
          planarRot90_apply_zero]; linear_combination x 0 * hξ_sq
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, v,
          planarRot90_apply_one]; linear_combination x 1 * hξ_sq
    set a : ℝ := -A.innerSupportFun (-ξ); set b : ℝ := A.innerSupportFun ξ
    have hab : a ≤ b := by
      have h0 := A.innerWidth_nonneg ξ; rw [innerWidth_def] at h0; dsimp only [a, b]; linarith
    let φ : ℝ → E₂ := fun t ↦ c • v + t • ξ
    have hiso : Isometry φ := Isometry.of_dist_eq fun s t ↦ by
      dsimp only [φ]; rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hξ, mul_one,
        Real.norm_eq_abs, Real.dist_eq]
    have hA_img : (A : Set E₂) = φ '' Set.Icc a b := by
      have hIcc := image_inner_eq_Icc A ξ
      ext x; refine ⟨fun hx ↦ ⟨⟪x, ξ⟫, hIcc ▸ ⟨x, hx, rfl⟩, ?_⟩, ?_⟩
      · dsimp only [φ]; rw [← hc_eq x hx, add_comm]; exact hexpand x
      · rintro ⟨t, ht, rfl⟩; rcases hIcc.symm ▸ ht with ⟨y, hy, rfl⟩
        have hyx : φ ⟪y, ξ⟫ = y := by dsimp only [φ]; rw [← hc_eq y hy, add_comm]; exact hexpand y
        rwa [hyx]
    have hA_seg : A = segment (φ a) (φ b) :=
      ConvexBody.ext ((hA_img.trans (image_affine_Icc_eq_segment hab (c • v) ξ)).trans
        (coe_segment _ _).symm)
    have hmu : (μHE[1] (frontier (A : Set E₂))).toReal = b - a := by
      rw [frontier, A.isClosed.closure_eq, hempty, sdiff_empty, hA_img,
        hiso.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
        hausdorffMeasure_real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hdist : dist (φ a) (φ b) = b - a := by
      rw [hiso.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [hmu, hA_seg, planarCauchyPerimeter_segment, hdist]; linarith
  · exact (planarCauchyPerimeter_eq_frontier_of_nonempty_interior A hAi).symm.le

private lemma interior_add_smul_closedBall_nonempty (A : ConvexBody E₂) {s : ℝ} (hs : 0 < s) :
    (interior ((A + s • closedBall (0 : E₂) 1 zero_le_one : ConvexBody E₂) : Set E₂)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := A.nonempty
  refine ⟨x₀, mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (Metric.ball_mem_nhds x₀ hs) fun y hy ↦ ?_⟩
  rw [coe_add, coe_smul, coe_closedBall]
  refine ⟨x₀, hx₀, y - x₀, ⟨s⁻¹ • (y - x₀), ?_, smul_inv_smul₀ hs.ne' _⟩, add_sub_cancel _ _⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    inv_mul_le_iff₀ hs, mul_one, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le

/-- **Planar Steiner Cauchy Perimeter Formula** (`0 ≤ t`). -/
theorem planarCauchyPerimeter_add_smul_unitClosedBall (A : ConvexBody E₂) {t : ℝ} (ht : 0 ≤ t) :
    (A + t • closedBall (0 : E₂) 1 zero_le_one).planarCauchyPerimeter =
      A.planarCauchyPerimeter + 2 * Real.pi * t := by
  rw [planarCauchyPerimeter_add, planarCauchyPerimeter_smul ht, planarCauchyPerimeter_closedBall]
  ring

/-- **Planar Steiner Boundary Length Formula (`t > 0`)**. -/
theorem frontier_add_smul_closedBall_planar (A : ConvexBody E₂) {t : ℝ} (ht : 0 < t) :
    (μHE[1] (frontier ((A : Set E₂) + t • Metric.closedBall (0 : E₂) 1))).toReal =
      A.planarCauchyPerimeter + 2 * Real.pi * t := by
  let B : ConvexBody E₂ := A + t • closedBall (0 : E₂) 1 zero_le_one
  have hcoe : (B : Set E₂) = (A : Set E₂) + t • Metric.closedBall (0 : E₂) 1 := by
    change ((A + t • closedBall (0 : E₂) 1 zero_le_one : ConvexBody E₂) : Set E₂) = _
    rw [coe_add, coe_smul, coe_closedBall]
  rw [← hcoe, ← B.planarCauchyPerimeter_eq_frontier_of_nonempty_interior
    (interior_add_smul_closedBall_nonempty A ht),
    planarCauchyPerimeter_add_smul_unitClosedBall A ht.le]

/-- **Planar Steiner Area Formula** (`0 ≤ t`). -/
theorem volume_real_add_smul_closedBall_planar (A : ConvexBody E₂) {t : ℝ} (ht : 0 ≤ t) :
    volume.real ((A : Set E₂) + t • Metric.closedBall (0 : E₂) 1) =
      volume.real (A : Set E₂) + t * A.planarCauchyPerimeter + Real.pi * t ^ 2 := by
  have hcthick : ∀ s : ℝ, 0 ≤ s →
      (A : Set E₂) + s • Metric.closedBall (0 : E₂) 1 = Metric.cthickening s (A : Set E₂) :=
    fun s hs ↦ A.isCompact.add_smul_closedBall_eq_cthickening hs
  have hsdiff := TauCeti.measure_cthickening_sdiff_closure_eq_setLIntegral_perimeter
    (μ := volume) A.isBounded t
  rw [A.isClosed.closure_eq] at hsdiff
  have hper_eq : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      TauCeti.perimeter volume ⊤ (Metric.cthickening s (A : Set E₂)) =
        ENNReal.ofReal (A.planarCauchyPerimeter + 2 * Real.pi * s) := fun s hs ↦ by
    let B : ConvexBody E₂ := A + s • closedBall (0 : E₂) 1 zero_le_one
    have hcoe : (B : Set E₂) = Metric.cthickening s (A : Set E₂) := by
      rw [← hcthick s hs.1.le]
      change ((A + s • closedBall (0 : E₂) 1 zero_le_one : ConvexBody E₂) : Set E₂) = _
      rw [coe_add, coe_smul, coe_closedBall]
    rw [← hcoe, ← ENNReal.ofReal_toReal (B.convex.perimeter_lt_top B.isBounded).ne,
      ← B.planarCauchyPerimeter_eq_perimeter_toReal_of_nonempty_interior
          (interior_add_smul_closedBall_nonempty A hs.1),
      planarCauchyPerimeter_add_smul_unitClosedBall A hs.1.le]
  have hcont : Continuous (fun s : ℝ ↦ A.planarCauchyPerimeter + 2 * Real.pi * s) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hnonneg : ∀ s ∈ Set.Ioo (0 : ℝ) t, 0 ≤ A.planarCauchyPerimeter + 2 * Real.pi * s :=
    fun s hs ↦ add_nonneg A.planarCauchyPerimeter_nonneg (mul_nonneg (by positivity) hs.1.le)
  have hlint_eq : ∫⁻ s in Set.Ioo (0 : ℝ) t,
      TauCeti.perimeter volume ⊤ (Metric.cthickening s (A : Set E₂)) =
      ENNReal.ofReal (t * A.planarCauchyPerimeter + Real.pi * t ^ 2) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hper_eq,
      ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioo).mono hnonneg),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
      integral_zero_linear]
    congr 1; ring
  have hsub := self_subset_cthickening (δ := t) (A : Set E₂)
  have hvol_add : volume (Metric.cthickening t (A : Set E₂)) =
      volume (A : Set E₂) + ENNReal.ofReal (t * A.planarCauchyPerimeter + Real.pi * t ^ 2) := by
    conv_lhs => rw [← Set.union_sdiff_cancel hsub]
    rw [measure_union disjoint_sdiff_self_right
      (isClosed_cthickening.measurableSet.diff A.isClosed.measurableSet), hsdiff, hlint_eq]
  have hrhs_nn : 0 ≤ t * A.planarCauchyPerimeter + Real.pi * t ^ 2 :=
    add_nonneg (mul_nonneg ht A.planarCauchyPerimeter_nonneg)
      (mul_nonneg Real.pi_pos.le (sq_nonneg t))
  rw [hcthick t ht, Measure.real, hvol_add,
    ENNReal.toReal_add A.isCompact.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hrhs_nn, ← Measure.real, add_assoc]
end PlanarSteiner
end ConvexBody

/-! ### 2. Strict Decrease and Concavity of Planar Inner-Parallel Perimeter -/

namespace Convex
section PlanarInnerParallel
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- Step bound for planar Cauchy perimeters of inner parallel bodies (`0 ≤ s ≤ t ≤ r(A)`). -/
theorem planarCauchyPerimeter_innerParallel_add_two_pi_le {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAne : A.Nonempty) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (SpaceForm.inradius A)) (ht : t ∈ Set.Icc 0 (SpaceForm.inradius A))
    (hst : s ≤ t) :
    (innerParallelBody hAc hA hAne ht).planarCauchyPerimeter + 2 * Real.pi * (t - s) ≤
      (innerParallelBody hAc hA hAne hs).planarCauchyPerimeter := by
  have hsub : ((innerParallelBody hAc hA hAne ht +
      (t - s) • ConvexBody.closedBall (0 : E₂) 1 zero_le_one : ConvexBody E₂) : Set E₂) ⊆
      innerParallelBody hAc hA hAne hs := by
    rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_closedBall,
      coe_innerParallelBody, coe_innerParallelBody]
    have heq : innerParallel t A = innerParallel (t - s) (innerParallel s A) := by
      rw [innerParallel_innerParallel (sub_nonneg.mpr hst) hs.1 A, add_sub_cancel]
    exact heq ▸ innerParallel_add_smul_closedBall_subset (sub_nonneg.mpr hst) (innerParallel s A)
  calc (innerParallelBody hAc hA hAne ht).planarCauchyPerimeter + 2 * Real.pi * (t - s)
      = (innerParallelBody hAc hA hAne ht +
          (t - s) • ConvexBody.closedBall (0 : E₂) 1 zero_le_one).planarCauchyPerimeter :=
        ((innerParallelBody hAc hA hAne ht).planarCauchyPerimeter_add_smul_unitClosedBall
          (sub_nonneg.mpr hst)).symm
    _ ≤ (innerParallelBody hAc hA hAne hs).planarCauchyPerimeter :=
        ConvexBody.planarCauchyPerimeter_mono hsub

/-- Planar inner-parallel boundary length bound (`t ∈ Set.Icc 0 (SpaceForm.inradius A)`). -/
theorem frontier_innerParallel_add_two_pi_le_planar {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (SpaceForm.inradius A)) :
    (μHE[1] (frontier (innerParallel t A))).toReal ≤
      (μHE[1] (frontier A)).toReal - 2 * Real.pi * t := by
  have hAne : A.Nonempty := hAi.mono interior_subset
  have hs0 : (0 : ℝ) ∈ Set.Icc 0 (SpaceForm.inradius A) := ⟨le_rfl, SpaceForm.inradius_nonneg A⟩
  have hstep := planarCauchyPerimeter_innerParallel_add_two_pi_le hAc hA hAne hs0 ht ht.1
  have h0_eq : (innerParallelBody hAc hA hAne hs0).planarCauchyPerimeter =
      (μHE[1] (frontier A)).toReal := by
    have hAi' : (interior (innerParallelBody hAc hA hAne hs0 : Set E₂)).Nonempty := by
      simpa using hAi
    simpa using
      (innerParallelBody hAc hA hAne hs0).planarCauchyPerimeter_eq_frontier_of_nonempty_interior
        hAi'
  have htle := (innerParallelBody hAc hA hAne ht).frontier_le_planarCauchyPerimeter
  rw [coe_innerParallelBody] at htle; linarith

/-- Strict decrease of `t ↦ (μHE[1] (frontier (innerParallel t A))).toReal` on
`Set.Icc 0 (SpaceForm.inradius A)`. -/
theorem strictAntiOn_frontier_innerParallel_planar {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) :
    StrictAntiOn (fun t ↦ (μHE[1] (frontier (innerParallel t A))).toReal)
      (Set.Icc 0 (SpaceForm.inradius A)) := by
  have hAne : A.Nonempty := hAi.mono interior_subset
  intro s hs t ht hst
  have hstep := planarCauchyPerimeter_innerParallel_add_two_pi_le hAc hA hAne hs ht hst.le
  have hsi : (interior (innerParallelBody hAc hA hAne hs : Set E₂)).Nonempty :=
    interior_innerParallel_nonempty_of_lt_inradius hAc hs.1 (hst.trans_le ht.2)
  have hs_eq :=
    (innerParallelBody hAc hA hAne hs).planarCauchyPerimeter_eq_frontier_of_nonempty_interior hsi
  have ht_le := (innerParallelBody hAc hA hAne ht).frontier_le_planarCauchyPerimeter
  rw [coe_innerParallelBody] at hs_eq ht_le
  have hpos : 0 < 2 * Real.pi * (t - s) := mul_pos (by positivity) (sub_pos.mpr hst)
  dsimp only; linarith

/-- Antitonicity of planar inner-parallel boundary length on `Set.Icc 0 (SpaceForm.inradius A)`. -/
theorem antitoneOn_frontier_innerParallel_planar {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) :
    AntitoneOn (fun t ↦ (μHE[1] (frontier (innerParallel t A))).toReal)
      (Set.Icc 0 (SpaceForm.inradius A)) :=
  (strictAntiOn_frontier_innerParallel_planar hAc hA hAi).antitoneOn

/-- **Concavity of Planar Inner-Parallel Perimeter** on `Set.Icc 0 (SpaceForm.inradius A)`. -/
theorem concaveOn_frontier_innerParallel_planar {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) :
    ConcaveOn ℝ (Set.Icc 0 (SpaceForm.inradius A))
      (fun t ↦ (μHE[1] (frontier (innerParallel t A))).toReal) := by
  have hAne : A.Nonempty := hAi.mono interior_subset
  refine ⟨convex_Icc 0 (SpaceForm.inradius A), fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simp
  by_cases hxy : x = y
  · subst hxy; rw [← add_mul, hab, one_mul, ← add_mul, hab, one_mul]
  · set z : ℝ := a * x + b * y
    have hz_mem : z ∈ Set.Icc 0 (SpaceForm.inradius A) :=
      (convex_Icc 0 (SpaceForm.inradius A)) hx hy ha hb hab
    have hz_lt : z < SpaceForm.inradius A := by
      rcases hx.2.eq_or_lt with hxr | hxr
      · have hy_lt : y < SpaceForm.inradius A := lt_of_le_of_ne hy.2 (hxr ▸ Ne.symm hxy)
        calc a * x + b * y < a * SpaceForm.inradius A + b * SpaceForm.inradius A := by
              rw [hxr]; nlinarith
          _ = SpaceForm.inradius A := by rw [← add_mul, hab, one_mul]
      · calc a * x + b * y < a * SpaceForm.inradius A + b * SpaceForm.inradius A := by
              nlinarith [hy.2]
          _ = SpaceForm.inradius A := by rw [← add_mul, hab, one_mul]
    have hsub : ((a • innerParallelBody hAc hA hAne hx +
        b • innerParallelBody hAc hA hAne hy : ConvexBody E₂) : Set E₂) ⊆
        innerParallelBody hAc hA hAne hz_mem := by
      rw [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_smul, coe_innerParallelBody,
        coe_innerParallelBody, coe_innerParallelBody]
      dsimp only [z]; rw [eq_sub_of_add_eq hab]
      exact smul_innerParallel_add_smul_innerParallel_subset hA hy.1 hx.1 ⟨hb, by linarith⟩
    have hF_conc : a * (innerParallelBody hAc hA hAne hx).planarCauchyPerimeter +
        b * (innerParallelBody hAc hA hAne hy).planarCauchyPerimeter ≤
        (innerParallelBody hAc hA hAne hz_mem).planarCauchyPerimeter := by
      rw [← ConvexBody.planarCauchyPerimeter_smul ha, ← ConvexBody.planarCauchyPerimeter_smul hb,
        ← ConvexBody.planarCauchyPerimeter_add]
      exact ConvexBody.planarCauchyPerimeter_mono hsub
    have hzi : (interior (innerParallelBody hAc hA hAne hz_mem : Set E₂)).Nonempty :=
      interior_innerParallel_nonempty_of_lt_inradius hAc hz_mem.1 hz_lt
    have hz_eq :=
      (innerParallelBody hAc hA hAne hz_mem).planarCauchyPerimeter_eq_frontier_of_nonempty_interior
        hzi
    have hx_le := (innerParallelBody hAc hA hAne hx).frontier_le_planarCauchyPerimeter
    have hy_le := (innerParallelBody hAc hA hAne hy).frontier_le_planarCauchyPerimeter
    rw [coe_innerParallelBody] at hz_eq hx_le hy_le; nlinarith

private lemma intervalIntegrable_frontier_innerParallel_planar {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 (SpaceForm.inradius A)) (hv : v ∈ Set.Icc 0 (SpaceForm.inradius A)) :
    IntervalIntegrable (fun s ↦ (μHE[1] (frontier (innerParallel s A))).toReal) volume u v := by
  have hanti := antitoneOn_frontier_innerParallel_planar hAc hA hAi
  have hmono : MonotoneOn (fun s ↦ -(μHE[1] (frontier (innerParallel s A))).toReal)
      (Set.Icc 0 (SpaceForm.inradius A)) := fun x hx y hy hxy ↦ neg_le_neg (hanti hx hy hxy)
  have hint_neg : IntegrableOn (fun s ↦ -(μHE[1] (frontier (innerParallel s A))).toReal)
      (Set.Icc 0 (SpaceForm.inradius A)) volume := hmono.integrableOn_isCompact isCompact_Icc
  have hint := hint_neg.neg.congr_fun (fun s _ ↦ neg_neg _) measurableSet_Icc
  exact (hint.mono_set
    ((convex_Icc 0 (SpaceForm.inradius A)).ordConnected.uIcc_subset hu hv)).intervalIntegrable

private lemma volume_real_innerParallel_sub_eq_integral {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) {u v : ℝ}
    (hu : u ∈ Set.Icc 0 (SpaceForm.inradius A)) (hv : v ∈ Set.Icc 0 (SpaceForm.inradius A)) :
    volume.real (innerParallel u A) - volume.real (innerParallel v A) =
      ∫ s in u..v, (μHE[1] (frontier (innerParallel s A))).toReal := by
  have hu_eq := volume_real_innerParallel_eq_integral_frontier (by decide : 1 ≤ 2) hAc hA hu
  have hv_eq := volume_real_innerParallel_eq_integral_frontier (by decide : 1 ≤ 2) hAc hA hv
  rw [show (2 : ℕ) - 1 = 1 by rfl] at hu_eq hv_eq
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_frontier_innerParallel_planar hAc hA hAi hu hv)
    (intervalIntegrable_frontier_innerParallel_planar hAc hA hAi hv
      ⟨SpaceForm.inradius_nonneg A, le_rfl⟩)
  rw [hu_eq, hv_eq, ← hsplit]; ring

/-- Continuity of `t ↦ volume.real (innerParallel t A)` on `Set.Icc 0 (SpaceForm.inradius A)`. -/
theorem continuousOn_volume_real_innerParallel_planar {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) :
    ContinuousOn (fun t ↦ volume.real (innerParallel t A)) (Set.Icc 0 (SpaceForm.inradius A)) := by
  set r := SpaceForm.inradius A; set M : ℝ := (μHE[1] (frontier (innerParallel 0 A))).toReal
  have hanti := antitoneOn_frontier_innerParallel_planar hAc hA hAi
  have hstep : ∀ {u v : ℝ}, u ∈ Set.Icc 0 r → v ∈ Set.Icc 0 r → u ≤ v →
      |volume.real (innerParallel u A) - volume.real (innerParallel v A)| ≤ M * (v - u) := by
    intro u v hu hv huv
    rw [volume_real_innerParallel_sub_eq_integral hAc hA hAi hu hv,
      abs_of_nonneg (intervalIntegral.integral_nonneg huv fun _ _ ↦ ENNReal.toReal_nonneg)]
    calc ∫ s in u..v, (μHE[1] (frontier (innerParallel s A))).toReal ≤ ∫ _ in u..v, M :=
          intervalIntegral.integral_mono_on huv
            (intervalIntegrable_frontier_innerParallel_planar hAc hA hAi hu hv)
            intervalIntegrable_const fun s hs ↦
              hanti ⟨le_rfl, SpaceForm.inradius_nonneg A⟩ ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
                (hu.1.trans hs.1)
      _ = M * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨M, ENNReal.toReal_nonneg⟩) fun x hx y hy ↦ ?_
    ).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  change |volume.real (innerParallel x A) - volume.real (innerParallel y A)| ≤ M * |x - y|
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hstep hx hy hxy
  · rw [abs_sub_comm (volume.real (innerParallel x A)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hstep hy hx hyx

/-- Strict decrease of `t ↦ volume.real (innerParallel t A)` on
`Set.Icc 0 (SpaceForm.inradius A)`. -/
theorem strictAntiOn_volume_real_innerParallel_planar {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) :
    StrictAntiOn (fun t ↦ volume.real (innerParallel t A)) (Set.Icc 0 (SpaceForm.inradius A)) := by
  have hAne : A.Nonempty := hAi.mono interior_subset; intro u hu v hv huv
  let B : ConvexBody E₂ := innerParallelBody hAc hA hAne hv
  have hsub : (B : Set E₂) + (v - u) • Metric.closedBall (0 : E₂) 1 ⊆ innerParallel u A := by
    rw [coe_innerParallelBody]
    have heq : innerParallel v A = innerParallel (v - u) (innerParallel u A) := by
      rw [innerParallel_innerParallel (sub_pos.mpr huv).le hu.1 A, add_sub_cancel]
    exact heq ▸ innerParallel_add_smul_closedBall_subset (sub_pos.mpr huv).le (innerParallel u A)
  have hle : volume.real ((B : Set E₂) + (v - u) • Metric.closedBall (0 : E₂) 1) ≤
      volume.real (innerParallel u A) :=
    ENNReal.toReal_mono (isCompact_innerParallel hAc hu.1).measure_lt_top.ne (measure_mono hsub)
  rw [B.volume_real_add_smul_closedBall_planar (sub_pos.mpr huv).le, coe_innerParallelBody] at hle
  have h1 : 0 ≤ (v - u) * B.planarCauchyPerimeter :=
    mul_nonneg (sub_pos.mpr huv).le B.planarCauchyPerimeter_nonneg
  have h2 : 0 < Real.pi * (v - u) ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos (sub_pos.mpr huv))
  dsimp only; linarith

/-- Convexity of `t ↦ volume.real (innerParallel t A)` on `Set.Icc 0 (SpaceForm.inradius A)`. -/
theorem convexOn_volume_real_innerParallel_planar {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) :
    ConvexOn ℝ (Set.Icc 0 (SpaceForm.inradius A)) (fun t ↦ volume.real (innerParallel t A)) := by
  set r := SpaceForm.inradius A
  set f : ℝ → ℝ := fun s ↦ (μHE[1] (frontier (innerParallel s A))).toReal
  set g : ℝ → ℝ := fun t ↦ volume.real (innerParallel t A)
  have hanti := antitoneOn_frontier_innerParallel_planar hAc hA hAi
  have hcore : ∀ {x y a b : ℝ}, x ∈ Set.Icc 0 r → y ∈ Set.Icc 0 r → x ≤ y →
      0 ≤ a → 0 ≤ b → a + b = 1 → g (a * x + b * y) ≤ a * g x + b * g y := by
    intro x y a b hx hy hxy ha hb hab; set z : ℝ := a * x + b * y
    have hz : z ∈ Set.Icc 0 r := (convex_Icc 0 r) hx hy ha hb hab
    have hxz : x ≤ z := by
      calc x = a * x + b * x := by rw [← add_mul, hab, one_mul]
        _ ≤ a * x + b * y := by gcongr
    have hzy : z ≤ y := by
      calc a * x + b * y ≤ a * y + b * y := by gcongr
        _ = y := by rw [← add_mul, hab, one_mul]
    have hlow : (z - x) * f z ≤ ∫ s in x..z, f s := by
      rw [← show ∫ _ in x..z, f z = (z - x) * f z by
        rw [intervalIntegral.integral_const, smul_eq_mul]]
      exact intervalIntegral.integral_mono_on hxz intervalIntegrable_const
        (intervalIntegrable_frontier_innerParallel_planar hAc hA hAi hx hz) fun s hs ↦
          hanti ⟨hx.1.trans hs.1, hs.2.trans hz.2⟩ hz hs.2
    have hhigh : ∫ s in z..y, f s ≤ (y - z) * f z := by
      rw [← show ∫ _ in z..y, f z = (y - z) * f z by
        rw [intervalIntegral.integral_const, smul_eq_mul]]
      exact intervalIntegral.integral_mono_on hzy
        (intervalIntegrable_frontier_innerParallel_planar hAc hA hAi hz hy)
        intervalIntegrable_const fun s hs ↦ hanti hz ⟨hz.1.trans hs.1, hs.2.trans hy.2⟩ hs.1
    have hid : a * g x + b * g y - g z = a * (g x - g z) - b * (g z - g y) := by
      have : g z = (a + b) * g z := by rw [hab, one_mul]
      linarith
    have hdiff : 0 ≤ a * g x + b * g y - g z := by
      rw [hid, volume_real_innerParallel_sub_eq_integral hAc hA hAi hx hz,
        volume_real_innerParallel_sub_eq_integral hAc hA hAi hz hy]
      have h1 : a * ((z - x) * f z) = b * ((y - z) * f z) := by
        dsimp only [z]; rw [eq_sub_of_add_eq' hab]; ring
      change 0 ≤ a * (∫ s in x..z, f s) - b * (∫ s in z..y, f s); nlinarith
    linarith
  refine ⟨convex_Icc 0 r, fun x hx y hy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hcore hx hy hxy ha hb hab
  · rw [add_comm (a * x), add_comm (a * g x)]; exact hcore hy hx hyx hb ha (add_comm a b ▸ hab)
end PlanarInnerParallel

/-! ### 3. Bonnesen's Planar Inradius Inequality and Isoperimetric Rigidity -/

section PlanarBonnesen
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-- **Bonnesen's Planar Inradius Inequality**: `volume.real A ≤ r * P - π * r ^ 2`. -/
theorem planar_bonnesen_inradius_le {A : Set E₂} (hAc : IsCompact A) (hA : Convex ℝ A)
    (hAi : (interior A).Nonempty) :
    volume.real A ≤
      SpaceForm.inradius A * (μHE[1] (frontier A)).toReal -
        Real.pi * SpaceForm.inradius A ^ 2 := by
  set r := SpaceForm.inradius A; set P := (μHE[1] (frontier A)).toReal
  have hr0 : 0 ≤ r := SpaceForm.inradius_nonneg A
  have hcoarea := volume_real_eq_integral_frontier_innerParallel (by decide : 1 ≤ 2) hAc hA
  rw [show (2 : ℕ) - 1 = 1 by rfl] at hcoarea
  have hcont : Continuous (fun t : ℝ ↦ P + (-2 * Real.pi) * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hftc : ∫ t in (0 : ℝ)..r, (P + (-2 * Real.pi) * t) = r * P - Real.pi * r ^ 2 := by
    rw [ConvexBody.integral_zero_linear]; ring
  rw [hcoarea, ← hftc]
  exact intervalIntegral.integral_mono_on hr0
    (intervalIntegrable_frontier_innerParallel_planar hAc hA hAi ⟨le_rfl, hr0⟩ ⟨hr0, le_rfl⟩)
    (hcont.intervalIntegrable 0 r) fun t ht ↦ by
      linarith [frontier_innerParallel_add_two_pi_le_planar hAc hA hAi ht]

/-- **Bonnesen's Planar Isoperimetric Deficit Bound**:
`volume.real A + π * (P / (2 * π) - r) ^ 2 ≤ P ^ 2 / (4 * π)`. -/
theorem planar_bonnesen_deficit_le {A : Set E₂} (hAc : IsCompact A) (hA : Convex ℝ A)
    (hAi : (interior A).Nonempty) :
    volume.real A +
        Real.pi * ((μHE[1] (frontier A)).toReal / (2 * Real.pi) - SpaceForm.inradius A) ^ 2 ≤
      (μHE[1] (frontier A)).toReal ^ 2 / (4 * Real.pi) := by
  have hbon := planar_bonnesen_inradius_le hAc hA hAi
  set r := SpaceForm.inradius A; set P := (μHE[1] (frontier A)).toReal
  have hid : (r * P - Real.pi * r ^ 2) + Real.pi * (P / (2 * Real.pi) - r) ^ 2 =
      P ^ 2 / (4 * Real.pi) := by field_simp [Real.pi_pos.ne']; ring
  linarith

private lemma volume_real_closedBall_finTwo (o : E₂) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.closedBall o R) = Real.pi * R ^ 2 := by
  rw [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball, Measure.addHaar_ball volume o hR,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR 2),
    ← Measure.real, ConvexBody.volume_real_unitBall_finTwo, mul_comm]

/-- **Planar Isoperimetric Equality Rigidity**: `volume.real A = P ^ 2 / (4 * π)` holds if and
only if `A` is a closed Euclidean disk `Metric.closedBall o R` with `R > 0`. -/
theorem planar_isoperimetric_eq_iff_exists_closedBall {A : Set E₂} (hAc : IsCompact A)
    (hA : Convex ℝ A) (hAi : (interior A).Nonempty) :
    volume.real A = (μHE[1] (frontier A)).toReal ^ 2 / (4 * Real.pi) ↔
      ∃ o : E₂, ∃ R > 0, A = Metric.closedBall o R := by
  constructor
  · intro heq
    have hdef := planar_bonnesen_deficit_le hAc hA hAi
    set r := SpaceForm.inradius A; set P := (μHE[1] (frontier A)).toReal
    have hr_pos : 0 < r := inradius_pos_of_isCompact_convex_nonempty_interior hAc hAi
    have hsq_le : Real.pi * (P / (2 * Real.pi) - r) ^ 2 ≤ 0 := by linarith
    have hPr : P / (2 * Real.pi) = r := by
      linarith [sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hsq_le Real.pi_pos) (sq_nonneg _))]
    obtain ⟨o, _, hball⟩ := exists_closedBall_inradius_subset hAc (hAi.mono interior_subset)
    have hvol_eq : volume.real A = volume.real (Metric.closedBall o r) := by
      rw [heq, volume_real_closedBall_finTwo o hr_pos.le, ← hPr]; field_simp [Real.pi_pos.ne']; ring
    have hcb_fin : volume (Metric.closedBall o r) ≠ ∞ :=
      (isCompact_closedBall o r).measure_lt_top.ne
    have hvol_sdiff : volume (A \ Metric.closedBall o r) = 0 := by
      have hsdiff := measure_sdiff hball isClosed_closedBall.measurableSet.nullMeasurableSet hcb_fin
      have hvol_same : volume A = volume (Metric.closedBall o r) := by
        rw [← ENNReal.ofReal_toReal hAc.measure_lt_top.ne, ← ENNReal.ofReal_toReal hcb_fin]
        exact congrArg ENNReal.ofReal hvol_eq
      rw [hsdiff, hvol_same, tsub_self]
    have hsub_int : interior A \ Metric.closedBall o r ⊆ A \ Metric.closedBall o r :=
      fun x hx ↦ ⟨interior_subset hx.1, hx.2⟩
    have hopen_empty : interior A \ Metric.closedBall o r = ∅ :=
      (isOpen_interior.sdiff isClosed_closedBall).measure_eq_zero_iff volume |>.mp
        (measure_mono_null hsub_int hvol_sdiff)
    have hA_sub : A ⊆ Metric.closedBall o r := by
      rw [← hAc.isClosed.closure_eq, ← hA.closure_interior_eq_closure_of_nonempty_interior hAi]
      exact closure_minimal (Set.sdiff_eq_empty.mp hopen_empty) isClosed_closedBall
    exact ⟨o, r, hr_pos, Subset.antisymm hA_sub hball⟩
  · rintro ⟨o, R, hR, rfl⟩
    let B : ConvexBody E₂ := ConvexBody.closedBall o _ hR.le
    have hBi : (interior (B : Set E₂)).Nonempty := by
      rw [ConvexBody.coe_closedBall]
      exact ⟨o, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds o hR)⟩
    have hper : (μHE[1] (frontier (Metric.closedBall o R))).toReal = 2 * Real.pi * R := by
      rw [← ConvexBody.coe_closedBall o _ hR.le,
        ← B.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hBi,
        ConvexBody.planarCauchyPerimeter_closedBall o hR.le]
    rw [volume_real_closedBall_finTwo o hR.le, hper]; field_simp [Real.pi_pos.ne']; ring
end PlanarBonnesen

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

private lemma bddAbove_inradius_of_isBounded {A : Set E₂} (hAb : Bornology.IsBounded A) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ x : E₂, Metric.closedBall x r ⊆ A} := by
  obtain ⟨R, hR⟩ := hAb.subset_closedBall (0 : E₂)
  obtain ⟨z₀, hz₀⟩ := exists_norm_eq E₂ (add_nonneg (le_max_right R 0) zero_le_one)
  exact SpaceForm.bddAbove_inradius_set_of_ne_univ hAb fun hmem ↦ by
    linarith [mem_closedBall_zero_iff.mp (hR hmem), le_max_left R 0]

/-- Positive equality witness on the closed unit disk `D = Metric.closedBall 0 1` in `ℝ²`. -/
theorem bonnesen_unitDisk_witness_planar :
    let D : Set E₂ := Metric.closedBall (0 : E₂) 1
    IsCompact D ∧ Convex ℝ D ∧ (interior D).Nonempty ∧ SpaceForm.inradius D = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, innerParallel t D = Metric.closedBall (0 : E₂) (1 - t)) ∧
      (μHE[1] (frontier D)).toReal = 2 * Real.pi ∧ volume.real D = Real.pi ∧
      volume.real D = SpaceForm.inradius D * (μHE[1] (frontier D)).toReal -
        Real.pi * SpaceForm.inradius D ^ 2 ∧
      volume.real D = (μHE[1] (frontier D)).toReal ^ 2 / (4 * Real.pi) := by
  intro D
  have hDc : IsCompact D := isCompact_closedBall 0 1
  have hD : Convex ℝ D := convex_closedBall 0 1
  have hDi : (interior D).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 one_pos)⟩
  have hinr : SpaceForm.inradius D = 1 := by
    refine le_antisymm ?_ (SpaceForm.le_inradius_of_closedBall_subset zero_le_one Subset.rfl
      (bddAbove_inradius_of_isBounded hDc.isBounded))
    rw [SpaceForm.inradius_def]; refine Real.sSup_le (fun r ⟨hr0, x, hx⟩ ↦ ?_) zero_le_one
    linarith [(TauCeti.closedBall_subset_closedBall_iff hr0).mp hx, dist_nonneg (x := x) (y := 0)]
  have hip : ∀ t ∈ Set.Icc (0 : ℝ) 1, innerParallel t D = Metric.closedBall (0 : E₂) (1 - t) :=
    fun t ht ↦ by
      ext x; rw [mem_innerParallel, TauCeti.closedBall_subset_closedBall_iff ht.1, mem_closedBall]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let B : ConvexBody E₂ := ConvexBody.closedBall (0 : E₂) 1 zero_le_one
  have hBi : (interior (B : Set E₂)).Nonempty := by rw [ConvexBody.coe_closedBall]; exact hDi
  have hper : (μHE[1] (frontier D)).toReal = 2 * Real.pi := by
    rw [show D = (B : Set E₂) from (ConvexBody.coe_closedBall 0 1 zero_le_one).symm,
      ← B.planarCauchyPerimeter_eq_frontier_of_nonempty_interior hBi,
      ConvexBody.planarCauchyPerimeter_closedBall 0 zero_le_one, mul_one]
  have hvol : volume.real D = Real.pi := by
    simpa [D] using volume_real_closedBall_finTwo 0 zero_le_one
  refine ⟨hDc, hD, hDi, hinr, hip, hper, hvol, by rw [hvol, hinr, hper]; ring, ?_⟩
  rw [hvol, hper]; field_simp [Real.pi_pos.ne']; ring

/-- Strict-inequality witness on `Q = [-1, 1]²` in `ℝ²`: `4 < 8 - π < 16 / π`. -/
theorem bonnesen_square_strict_witness_planar :
    let Q : Set E₂ := {x : E₂ | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1}
    IsCompact Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧ SpaceForm.inradius Q = 1 ∧
      (μHE[1] (frontier Q)).toReal = 8 ∧ volume.real Q = 4 ∧
      volume.real Q < SpaceForm.inradius Q * (μHE[1] (frontier Q)).toReal -
        Real.pi * SpaceForm.inradius Q ^ 2 ∧
      SpaceForm.inradius Q * (μHE[1] (frontier Q)).toReal -
          Real.pi * SpaceForm.inradius Q ^ 2 <
        (μHE[1] (frontier Q)).toReal ^ 2 / (4 * Real.pi) := by
  intro Q
  let e₀ : E₂ := EuclideanSpace.single 0 1; let e₁ : E₂ := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let K : ConvexBody E₂ := ConvexBody.symmSegment e₀ + ConvexBody.symmSegment e₁
  have hKQ : (K : Set E₂) = Q := by
    ext x; simp only [K, ConvexBody.coe_add, ConvexBody.coe_symmSegment, Set.mem_add, Set.mem_image,
      Q, mem_ofPred_eq]
    refine ⟨?_, fun ⟨hx0, hx1⟩ ↦ ⟨x 0 • e₀, ⟨x 0, hx0, rfl⟩, x 1 • e₁, ⟨x 1, hx1, rfl⟩, ?_⟩⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨by simpa [e₀, e₁] using hs, by simpa [e₀, e₁] using ht⟩
    · ext i; fin_cases i <;> simp [e₀, e₁]
  have hQc : IsCompact Q := hKQ ▸ K.isCompact
  have hQ : Convex ℝ Q := hKQ ▸ K.convex
  have hball_sub : Metric.closedBall (0 : E₂) 1 ⊆ Q := fun x hx ↦ by
    have hnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    exact ⟨abs_le.mp ((Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x 0).trans hnorm),
      abs_le.mp ((Real.norm_eq_abs (x 1) ▸ PiLp.norm_apply_le x 1).trans hnorm)⟩
  have hQi : (interior Q).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset (closedBall_mem_nhds 0 one_pos) hball_sub)⟩
  have hinr : SpaceForm.inradius Q = 1 := by
    refine le_antisymm ?_ (SpaceForm.le_inradius_of_closedBall_subset zero_le_one hball_sub
      (bddAbove_inradius_of_isBounded hQc.isBounded))
    rw [SpaceForm.inradius_def]; refine Real.sSup_le (fun r ⟨hr0, c, hc⟩ ↦ ?_) zero_le_one
    have hplus : c + r • e₀ ∈ Q := hc <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr0, he₀, mul_one]
    have hminus : c + (-r) • e₀ ∈ Q := hc <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_nonneg hr0, he₀, mul_one]
    linarith [show c 0 + r ≤ 1 by simpa [e₀] using hplus.1.2,
      show -1 ≤ c 0 - r by simpa [e₀, sub_eq_add_neg] using hminus.1.1]
  have hper : (μHE[1] (frontier Q)).toReal = 8 := by
    rw [← hKQ, ← K.planarCauchyPerimeter_eq_frontier_of_nonempty_interior (hKQ.symm ▸ hQi),
      ConvexBody.planarCauchyPerimeter_add, ConvexBody.planarCauchyPerimeter_symmSegment,
      ConvexBody.planarCauchyPerimeter_symmSegment, he₀, he₁]; norm_num
  have hvol : volume.real Q = 4 := by
    have hmp := PiLp.volume_preserving_ofLp (Fin 2)
    have hpre : (WithLp.ofLp (p := 2) (V := Fin 2 → ℝ)) ⁻¹'
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) = Q := by
      ext x; simp only [mem_preimage, mem_univ_pi, Q, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i; exacts [h.1, h.2]⟩
    have hvolQ : volume Q = 4 := by
      rw [← hpre,
        hmp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
        volume_pi, Measure.pi_pi, Fin.prod_univ_two, Real.volume_Icc]; norm_num
    simp [Measure.real, hvolQ]
  refine ⟨hQc, hQ, hQi, hinr, hper, hvol, by rw [hvol, hinr, hper]; linarith [Real.pi_lt_four],
    ?_⟩
  rw [hinr, hper, lt_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
  nlinarith [Real.pi_pos, sq_pos_of_pos (sub_pos.mpr Real.pi_lt_four)]
end Witnesses
end Convex

namespace ConvexBody

/-- Sharpness witness for `frontier_le_planarCauchyPerimeter` on `S = segment (-e₀) e₀` in `ℝ²`. -/
theorem frontier_lt_planarCauchyPerimeter_segment_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let S : ConvexBody (EuclideanSpace ℝ (Fin 2)) := segment (-e₀) e₀
    (μHE[1] (frontier (S : Set (EuclideanSpace ℝ (Fin 2))))).toReal = 2 ∧
      S.planarCauchyPerimeter = 4 ∧
      (μHE[1] (frontier (S : Set (EuclideanSpace ℝ (Fin 2))))).toReal <
        S.planarCauchyPerimeter := by
  intro e₀ S
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have h2e₀ : -e₀ - e₀ = (-2 : ℝ) • e₀ := by
    ext i; fin_cases i
    · simp [e₀]; ring
    · simp [e₀]
  have hper : S.planarCauchyPerimeter = 4 := by
    rw [planarCauchyPerimeter_segment, dist_eq_norm, h2e₀, norm_smul, he₀]; norm_num
  have hS_img : (S : Set (EuclideanSpace ℝ (Fin 2))) = (· • e₀) '' Set.Icc (-1 : ℝ) 1 := by
    simpa [S, coe_segment] using
      (image_affine_Icc_eq_segment (by norm_num : (-1 : ℝ) ≤ 1) 0 e₀).symm
  have hiso : Isometry (fun t : ℝ ↦ t • e₀) := Isometry.of_dist_eq fun s t ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, he₀, mul_one, Real.norm_eq_abs, Real.dist_eq]
  have hS_mu : μHE[1] (S : Set (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [hS_img, hiso.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
      hausdorffMeasure_real, Real.volume_Icc]; norm_num
  have hint : interior (S : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
    by_contra hne
    have heq := S.planarCauchyPerimeter_eq_frontier_of_nonempty_interior
      (Set.ne_empty_iff_nonempty.mp hne)
    have hsub : frontier (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ S :=
      frontier_subset_iff_isClosed.mpr S.isClosed
    have hle := ENNReal.toReal_mono (by rw [hS_mu]; exact ENNReal.ofNat_ne_top)
      (measure_mono (μ := μHE[1]) hsub)
    rw [hS_mu, ENNReal.toReal_ofNat] at hle; linarith
  have hmu : (μHE[1] (frontier (S : Set (EuclideanSpace ℝ (Fin 2))))).toReal = 2 := by
    rw [frontier, S.isClosed.closure_eq, hint, sdiff_empty, hS_mu]; norm_num
  exact ⟨hmu, hper, by rw [hmu, hper]; norm_num⟩
end ConvexBody

end
end
